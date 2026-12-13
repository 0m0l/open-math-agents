import OMAStatements.S_mo_370310
import Mathlib

namespace OMA.P370310

open OMA.S_mo_370310

theorem cut_lemma {α : Type*} (S : α → Prop) :
    ∀ (p : List α) (a : α), p.head? = some a → S a → ∀ l, p.getLast? = some l → ¬ S l →
      ∃ e ∈ p.zip p.tail, S e.1 ∧ ¬ S e.2
  | [], a, h, _, _, _, _ => by simp at h
  | [x], a, h, ha, l, hl, hnl => by
    simp at h hl
    subst h hl
    exact absurd ha hnl
  | x :: y :: t, a, h, ha, l, hl, hnl => by
    simp at h
    subst h
    by_cases hy : S y
    · obtain ⟨e, he, h1, h2⟩ := cut_lemma S (y :: t) y rfl hy l (by simpa using hl) hnl
      exact ⟨e, by simp [List.zip] at he ⊢; exact Or.inr he, h1, h2⟩
    · exact ⟨(x, y), by simp, ha, hy⟩

theorem K1 {α β : Type*} [LinearOrder β] (κ : α → β) :
    ∀ (L : List α), L.Pairwise (fun a b => κ a < κ b) → ∀ x y,
      ((x, y) ∈ L.zip L.tail ↔ x ∈ L ∧ y ∈ L ∧ κ x < κ y ∧ ∀ z ∈ L, κ x < κ z → κ y ≤ κ z)
  | [], _, x, y => by simp
  | [a], _, x, y => by
    simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff, List.mem_singleton]
    rintro ⟨rfl, rfl, h, -⟩
    exact lt_irrefl _ h
  | a :: b :: t, hP, x, y => by
    have ih := K1 κ (b :: t) hP.of_cons x y
    have hA : ∀ z ∈ b :: t, κ a < κ z := fun z hz => List.rel_of_pairwise_cons hP hz
    have hB : ∀ z ∈ t, κ b < κ z := fun z hz => List.rel_of_pairwise_cons hP.of_cons hz
    have hz : (a :: b :: t).zip (a :: b :: t).tail = (a, b) :: (b :: t).zip (b :: t).tail := by
      simp [List.zip]
    rw [hz, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨hx, hy, hxy, hmin⟩)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, by simp, hA _ (by simp), ?_⟩
        intro z hz hlt
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact absurd hlt (lt_irrefl _)
        · exact le_rfl
        · exact (hB z hz).le
      · refine ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, ?_⟩
        intro z hz hlt
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd (lt_trans (hA x hx) hlt) (lt_irrefl _)
        · exact hmin z hz hlt
    · rintro ⟨hx, hy, hxy, hmin⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · left
        have hyb : y ∈ b :: t := by
          rcases List.mem_cons.1 hy with rfl | h
          · exact absurd hxy (lt_irrefl _)
          · exact h
        have h1 := hmin b (by simp) (hA b (by simp))
        rcases List.mem_cons.1 hyb with rfl | h
        · rfl
        · exact absurd (lt_of_lt_of_le (hB y h) h1) (lt_irrefl _)
      · right
        have hy' : y ∈ b :: t := by
          rcases List.mem_cons.1 hy with rfl | h
          · exact absurd (lt_trans (hA x hx') hxy) (lt_irrefl _)
          · exact h
        exact ⟨hx', hy', hxy, fun z hz hlt => hmin z (List.mem_cons_of_mem _ hz) hlt⟩

theorem mem_of_zip_left {α : Type*} {L : List α} {x y : α} (h : (x, y) ∈ L.zip L.tail) : x ∈ L :=
  (List.of_mem_zip h).1

theorem mem_of_zip_right {α : Type*} {L : List α} {x y : α} (h : (x, y) ∈ L.zip L.tail) : y ∈ L :=
  List.mem_of_mem_tail (List.of_mem_zip h).2

theorem mem_of_hasEdge {α : Type*} {L : List α} {x y : α} (h : HasEdge L x y) : x ∈ L ∧ y ∈ L := by
  rcases h.2 with h | h
  · exact ⟨mem_of_zip_left h, mem_of_zip_right h⟩
  · exact ⟨mem_of_zip_right h, mem_of_zip_left h⟩

/-- key for the variable period -/
def kv {v c : ℕ} (F : Formula v c) : Vertex v c → ℕ ×ₗ ℕ
  | .start => toLex (0, 0)
  | .finish => toLex (v + 1, 0)
  | .variable m => toLex (m.val, 1)
  | .clause _ => toLex (0, 0)
  | .occurrence j k => toLex ((F j k).1.val, 2 + 3 * j.val + k.val)

theorem mem_variableChain {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (u : Vertex v c) :
    u ∈ variableChain F i b ↔ u = .variable i.castSucc ∨ u = .variable i.succ ∨
      ∃ j k, u = .occurrence j k ∧ F j k = (i, b) := by
  simp only [variableChain, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ((h | ⟨j, k, hk, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨j, k, h.symm, hk⟩)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨j, k, h, hk⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨j, k, hk, h.symm⟩)

theorem kv_occ_of {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (j : Fin c) (k : Fin 3)
    (hk : F j k = (i, b)) : kv F (.occurrence j k) = toLex (i.val, 2 + 3 * j.val + k.val) := by
  simp [kv, hk]

theorem sorted_variableChain {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) :
    (variableChain F i b).Pairwise (fun a b => kv F a < kv F b) := by
  have hocc : ((List.finRange c).flatMap (fun j =>
      ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j))).Pairwise
      (fun a b => kv F a < kv F b) := by
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map, List.pairwise_filter]
      refine (List.pairwise_lt_finRange 3).imp ?_
      intro k k' hkk' hk hk'
      simp only [beq_iff_eq] at hk hk'
      rw [kv_occ_of F i b j k hk, kv_occ_of F i b j k' hk', Prod.Lex.toLex_lt_toLex]
      right
      exact ⟨rfl, by have : k.val < k'.val := hkk'; omega⟩
    · refine (List.pairwise_lt_finRange c).imp ?_
      intro j j' hjj' x hx y hy
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hx hy
      obtain ⟨k, ⟨-, hk⟩, rfl⟩ := hx
      obtain ⟨k', ⟨-, hk'⟩, rfl⟩ := hy
      rw [kv_occ_of F i b j k hk, kv_occ_of F i b j' k' hk', Prod.Lex.toLex_lt_toLex]
      right
      exact ⟨rfl, by have : j.val < j'.val := hjj'; omega⟩
  have hmem : ∀ u ∈ (List.finRange c).flatMap (fun j =>
      ((List.finRange 3).filter fun k => F j k == (i, b)).map (Vertex.occurrence j)),
      ∃ r, kv F u = toLex (i.val, r) ∧ 2 ≤ r := by
    intro u hu
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      beq_iff_eq] at hu
    obtain ⟨j, k, hk, rfl⟩ := hu
    exact ⟨_, kv_occ_of F i b j k hk, by omega⟩
  unfold variableChain
  simp only [List.singleton_append, List.pairwise_cons, List.pairwise_append,
    List.pairwise_singleton, List.not_mem_nil, List.mem_cons, or_false]
  refine ⟨⟨?_, hocc⟩, ⟨fun _ h => h.elim, List.Pairwise.nil⟩, ?_⟩
  · intro y hy
    obtain ⟨r, h1, h2⟩ := hmem y hy
    rw [h1]
    show toLex ((i.castSucc : Fin (v + 1)).val, 1) < toLex (i.val, r)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨by simp, by omega⟩
  · intro x hx y hy
    subst hy
    rcases hx with rfl | hx
    · simp [kv, Prod.Lex.toLex_lt_toLex]
    · obtain ⟨r, h1, -⟩ := hmem x hx
      rw [h1]
      simp [kv, Prod.Lex.toLex_lt_toLex]

theorem head_of_min {α : Type*} (R : α → α → Prop) :
    ∀ (L : List α), L.Pairwise R → ∀ m ∈ L, (∀ u ∈ L, u ≠ m → ¬ R u m) → L.head? = some m
  | [], _, m, hm, _ => by simp at hm
  | h :: t, hP, m, hm, hmin => by
    simp only [List.head?_cons, Option.some.injEq]
    by_contra hne
    rcases List.mem_cons.1 hm with h1 | h1
    · exact hne h1.symm
    · exact hmin h (by simp) hne (List.rel_of_pairwise_cons hP h1)

theorem last_of_max {α : Type*} (R : α → α → Prop) (L : List α) (hP : L.Pairwise R) (m : α)
    (hm : m ∈ L) (hmax : ∀ u ∈ L, u ≠ m → ¬ R m u) : L.getLast? = some m := by
  rw [← List.head?_reverse]
  refine head_of_min (fun a b => R b a) L.reverse (List.pairwise_reverse.2 hP) m
    (List.mem_reverse.2 hm) ?_
  intro u hu hne
  exact hmax u (List.mem_reverse.1 hu) hne

theorem sort_spec {α β : Type*} [DecidableEq α] [LinearOrder β] (κ : α → β) (L : List α)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, κ x = κ y → x = y) :
    (L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b))).Pairwise (fun a b => κ a < κ b) ∧
      ∀ u, u ∈ L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b)) ↔ u ∈ L := by
  have hmem : ∀ u, u ∈ L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b)) ↔ u ∈ L := by
    intro u; simp
  refine ⟨?_, hmem⟩
  have h1 := List.pairwise_mergeSort (le := fun a b => decide (κ a ≤ κ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by simpa using le_total (κ a) (κ b)) L.dedup
  have h2 : (L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b))).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup L)
  have h3 := h1.and h2
  refine h3.imp_of_mem ?_
  intro a b ha hb ⟨hab, hne⟩
  simp only [decide_eq_true_eq] at hab
  rcases lt_or_eq_of_le hab with h | h
  · exact h
  · exact absurd (hinj a ((hmem a).1 ha) b ((hmem b).1 hb) h) hne

theorem hasEdge_pair {α : Type*} (a b x y : α) :
    HasEdge [a, b] x y ↔ x ≠ y ∧ ((x = a ∧ y = b) ∨ (y = a ∧ x = b)) := by
  simp [HasEdge]

theorem hasEdge_triple {α : Type*} (a b d x y : α) :
    HasEdge [a, b, d] x y ↔ x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = d) ∨
      (y = a ∧ x = b) ∨ (y = b ∧ x = d)) := by
  simp [HasEdge, List.zip]
  tauto

theorem avail_true_start {v c : ℕ} (F : Formula v c) (y : Vertex v c)
    (h : available F true Vertex.start y) : y = Vertex.clause 0 := by
  simp only [available, if_true] at h
  rcases h with h | h | ⟨j, k, h⟩
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact absurd h (by simp)
  · have := (mem_of_hasEdge h).1
    simp at this
  · have := (mem_of_hasEdge h).1
    simp [clauseChain] at this

theorem avail_false_start {v c : ℕ} (F : Formula v c) (y : Vertex v c)
    (h : available F false Vertex.start y) : y = Vertex.variable 0 := by
  simp only [available, Bool.false_eq_true, if_false] at h
  rcases h with h | h | ⟨i, b, h⟩
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact absurd h (by simp)
  · have := (mem_of_hasEdge h).1
    simp at this
  · have := (mem_of_hasEdge h).1
    rw [mem_variableChain] at this
    simp at this

theorem part1 {v c : ℕ} (F : Formula v c) : ¬ ∃ p, ∀ period : Bool, Valid F period p := by
  rintro ⟨p, hp⟩
  obtain ⟨-, h1, h2, h3⟩ := hp true
  obtain ⟨-, -, -, h4⟩ := hp false
  match p, h1, h2, h3, h4 with
  | [x], h1, h2, _, _ =>
    simp at h1 h2
    rw [h1] at h2
    exact absurd h2 (by simp)
  | x :: y :: t, h1, _, h3, h4 =>
    simp at h1
    subst h1
    have e1 := avail_true_start F y (h3 (Vertex.start, y) (by simp))
    have e2 := avail_false_start F y (h4 (Vertex.start, y) (by simp))
    rw [e1] at e2
    exact absurd e2 (by simp)

theorem kv_chain_bounds {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (u : Vertex v c)
    (hu : u ∈ variableChain F i b) :
    toLex (i.val, 1) ≤ kv F u ∧ kv F u ≤ toLex (i.val + 1, 1) := by
  rw [mem_variableChain] at hu
  rcases hu with rfl | rfl | ⟨j, k, rfl, hk⟩
  · simp [kv, Prod.Lex.toLex_le_toLex]
  · simp [kv, Prod.Lex.toLex_le_toLex]
  · rw [kv_occ_of F i b j k hk]
    constructor <;> rw [Prod.Lex.toLex_le_toLex] <;> omega

theorem kv_chain_inj {v c : ℕ} (F : Formula v c) (i : Fin v) (b : Bool) (u : Vertex v c)
    (hu : u ∈ variableChain F i b) (j : Fin c) (k : Fin 3) (hk : F j k = (i, b))
    (h : kv F u = kv F (.occurrence j k)) : u = .occurrence j k := by
  rw [kv_occ_of F i b j k hk] at h
  rw [mem_variableChain] at hu
  rcases hu with rfl | rfl | ⟨j', k', rfl, hk'⟩
  · simp [kv] at h; omega
  · simp [kv] at h
  · rw [kv_occ_of F i b j' k' hk'] at h
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    have h2 := h.2
    have hj : j' = j := Fin.ext (by omega)
    have hk2 : k' = k := Fin.ext (by omega)
    rw [hj, hk2]

/-- the clause path meets every clause -/
theorem clause_hit {v c : ℕ} (F : Formula v c) (q : List (Vertex v c)) (hq : Valid F true q)
    (j : Fin c) : ∃ k, Vertex.occurrence j k ∈ q := by
  obtain ⟨-, h1, h2, h3⟩ := hq
  let S : Vertex v c → Prop := fun u => match u with
    | .start => True
    | .finish => False
    | .variable _ => True
    | .clause j' => j'.val ≤ j.val
    | .occurrence j' _ => j'.val < j.val
  obtain ⟨⟨x, y⟩, he, hx, hy⟩ := cut_lemma S q _ h1 trivial _ h2 (fun h => h)
  have hyq : y ∈ q := mem_of_zip_right he
  have hav := h3 _ he
  simp only [available, if_true] at hav
  rcases hav with h | h | ⟨j', k, h⟩
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd (Nat.zero_le _) hy
    · exact absurd trivial hy
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd hx (by simp [S] <;> omega)
    · exact absurd hx (by simp [S])
  · simp only [clauseChain] at h
    rw [hasEdge_triple] at h
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [S, Fin.val_castSucc] at hx hy
      have : j' = j := Fin.ext (by omega)
      subst this
      exact ⟨k, hyq⟩
    · simp only [S, Fin.val_succ] at hx hy
      omega
    · simp only [S, Fin.val_castSucc] at hx hy
      omega
    · simp only [S, Fin.val_succ] at hx hy
      omega

/-- the variable path traverses a whole chain for every variable -/
theorem var_full {v c : ℕ} (F : Formula v c) (p : List (Vertex v c)) (hp : Valid F false p)
    (i : Fin v) : ∃ b : Bool, ∀ j k, F j k = (i, b) → Vertex.occurrence j k ∈ p := by
  by_contra hcon
  push Not at hcon
  choose jb kb hb using hcon
  obtain ⟨-, h1, h2, h3⟩ := hp
  let θ : Bool → ℕ ×ₗ ℕ := fun b => toLex (i.val, 2 + 3 * (jb b).val + (kb b).val)
  have hθ : ∀ b, kv F (.occurrence (jb b) (kb b)) = θ b := fun b => kv_occ_of F i b _ _ (hb b).1
  let lab : Vertex v c → Bool := fun u => match u with
    | .occurrence j k => (F j k).2
    | _ => true
  let S : Vertex v c → Prop := fun u => kv F u < θ (lab u)
  have hSchain : ∀ i' b' u, u ∈ variableChain F i' b' → (S u ↔ kv F u < θ b') := by
    intro i' b' u hu
    rw [mem_variableChain] at hu
    rcases hu with rfl | rfl | ⟨j, k, rfl, hk⟩
    · simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex]
      omega
    · simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex]
      omega
    · simp only [S, lab, hk]
  have hstart : S .start := by
    simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex]
    omega
  have hfin : ¬ S .finish := by
    simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex]
    omega
  obtain ⟨⟨x, y⟩, he, hx, hy⟩ := cut_lemma S p _ h1 hstart _ h2 hfin
  have hyp : y ∈ p := mem_of_zip_right he
  have hav := h3 _ he
  simp only [available, Bool.false_eq_true, if_false] at hav
  rcases hav with h | h | ⟨i', b', h⟩
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · apply hy
      simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex, Fin.val_zero]
      omega
    · exact hy hstart
  · rw [hasEdge_pair] at h
    rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · apply hfin
      exact absurd hx (by simp only [S, lab, θ, kv, Prod.Lex.toLex_lt_toLex]; simp; omega)
    · exact hfin hx
  · obtain ⟨hxc, hyc⟩ := mem_of_hasEdge h
    have hSx := (hSchain i' b' x hxc).1 hx
    have hSy : ¬ kv F y < θ b' := fun h' => hy ((hSchain i' b' y hyc).2 h')
    have hsort := sorted_variableChain F i' b'
    rcases h.2 with hz | hz
    · obtain ⟨-, -, hxy, hmin⟩ := (K1 (kv F) _ hsort x y).1 hz
      obtain ⟨bx1, bx2⟩ := kv_chain_bounds F i' b' x hxc
      obtain ⟨by1, by2⟩ := kv_chain_bounds F i' b' y hyc
      rcases lt_trichotomy i'.val i.val with hlt | heq | hgt
      · apply hSy
        refine lt_of_le_of_lt by2 ?_
        simp only [θ, Prod.Lex.toLex_lt_toLex]
        omega
      · have hii : i' = i := Fin.ext heq
        subst hii
        have hz' : Vertex.occurrence (jb b') (kb b') ∈ variableChain F i' b' := by
          rw [mem_variableChain]
          exact Or.inr (Or.inr ⟨_, _, rfl, (hb b').1⟩)
        have hle := hmin _ hz' (by rw [hθ]; exact hSx)
        rw [hθ] at hle
        have heqy : kv F y = kv F (.occurrence (jb b') (kb b')) := by
          rw [hθ]; exact le_antisymm hle (not_lt.1 hSy)
        have := kv_chain_inj F i' b' y hyc _ _ (hb b').1 heqy
        rw [this] at hyp
        exact (hb b').2 hyp
      · have h4 : θ b' < toLex (i'.val, 1) := by
          simp only [θ, Prod.Lex.toLex_lt_toLex]
          omega
        exact absurd (lt_trans (lt_of_le_of_lt bx1 hSx) h4) (lt_irrefl _)
    · obtain ⟨-, -, hyx, -⟩ := (K1 (kv F) _ hsort y x).1 hz
      exact hSy (lt_trans hyx hSx)

theorem back {v c : ℕ} (F : Formula v c) (p q : List (Vertex v c)) (hp : Valid F false p)
    (hq : Valid F true q) (hd : ∀ x ∈ p, x ∈ q → x = Vertex.start ∨ x = Vertex.finish) :
    Satisfiable F := by
  choose bsel hbsel using var_full F p hp
  refine ⟨fun i => !bsel i, fun j => ?_⟩
  obtain ⟨k, hk⟩ := clause_hit F q hq j
  refine ⟨k, ?_⟩
  by_contra hne
  have h2 : (F j k).2 = bsel (F j k).1 := by
    cases hb : bsel (F j k).1 <;> cases h2 : (F j k).2 <;> simp_all
  have hmem := hbsel (F j k).1 j k (Prod.ext rfl h2)
  rcases hd _ hmem hk with h | h <;> simp at h

def allV (v c : ℕ) : List (Vertex v c) :=
  [Vertex.start, Vertex.finish] ++ (List.finRange (v + 1)).map Vertex.variable ++
    (List.finRange (c + 1)).map Vertex.clause ++
    (List.finRange c).flatMap (fun j => (List.finRange 3).map (Vertex.occurrence j))

theorem mem_allV {v c : ℕ} (u : Vertex v c) : u ∈ allV v c := by
  cases u <;> simp [allV]

def memVb {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) : Vertex v c → Bool
  | .clause _ => false
  | .occurrence j k => (F j k).2 == !(a (F j k).1)
  | _ => true

def memCb {v c : ℕ} (kj : Fin c → Fin 3) : Vertex v c → Bool
  | .variable _ => false
  | .occurrence j k => decide (k = kj j)
  | _ => true

def kc {v c : ℕ} : Vertex v c → ℕ ×ₗ ℕ
  | .start => toLex (0, 0)
  | .finish => toLex (c + 1, 0)
  | .variable _ => toLex (0, 0)
  | .clause j => toLex (j.val, 1)
  | .occurrence j _ => toLex (j.val, 2)

def sortL {α β : Type*} [DecidableEq α] [LinearOrder β] (κ : α → β) (L : List α) : List α :=
  L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b))

theorem kv_inj {v c : ℕ} (F : Formula v c) (x y : Vertex v c) (hx : ∀ j, x ≠ .clause j)
    (hy : ∀ j, y ≠ .clause j) (h : kv F x = kv F y) : x = y := by
  rcases x with _ | _ | m | j | ⟨j, k⟩ <;> rcases y with _ | _ | m' | j' | ⟨j', k'⟩ <;>
    simp [kv] at h hx hy ⊢ <;> (try simp only [Fin.ext_iff] at *) <;> omega

theorem kv_not_lt_start {v c : ℕ} (F : Formula v c) (u : Vertex v c) :
    ¬ kv F u < kv F .start := by
  cases u <;> simp [kv, Prod.Lex.toLex_lt_toLex]

theorem kv_not_finish_lt {v c : ℕ} (F : Formula v c) (u : Vertex v c) :
    ¬ kv F .finish < kv F u := by
  rcases u with _ | _ | m | j | ⟨j, k⟩ <;> simp only [kv, Prod.Lex.toLex_lt_toLex] <;> omega

theorem kc_not_lt_start {v c : ℕ} (u : Vertex v c) : ¬ kc u < kc (Vertex.start : Vertex v c) := by
  cases u <;> simp [kc, Prod.Lex.toLex_lt_toLex]

theorem kc_not_finish_lt {v c : ℕ} (u : Vertex v c) : ¬ kc (Vertex.finish : Vertex v c) < kc u := by
  rcases u with _ | _ | m | j | ⟨j, k⟩ <;> simp only [kc, Prod.Lex.toLex_lt_toLex] <;> omega

theorem step_v {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (i : Fin v) (x y : Vertex v c)
    (hx : x ∈ variableChain F i (!a i)) (hxne : x ≠ .variable i.succ)
    (hy : memVb F a y = true)
    (hxy : kv F x < kv F y) (hyz : kv F y ≤ kv F (.variable i.succ)) :
    y ∈ variableChain F i (!a i) := by
  have hb := kv_chain_bounds F i (!a i) x hx
  have h1 : toLex (i.val, 1) < kv F y := lt_of_le_of_lt hb.1 hxy
  rw [mem_variableChain]
  rcases y with _ | _ | m | j | ⟨j, k⟩
  · exact absurd hxy (kv_not_lt_start F x)
  · simp only [kv, Fin.val_succ, Prod.Lex.toLex_le_toLex] at hyz
    omega
  · simp only [kv, Fin.val_succ, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hyz h1
    right; left
    congr 1
    exact Fin.ext (by simp only [Fin.val_succ]; omega)
  · simp [memVb] at hy
  · simp only [memVb, beq_iff_eq] at hy
    simp only [kv, Fin.val_succ, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hyz h1
    have hi : (F j k).1 = i := Fin.ext (by omega)
    right; right
    refine ⟨j, k, rfl, ?_⟩
    rw [← hi]
    exact Prod.ext rfl hy

theorem chain_sub {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) (i : Fin v) (u : Vertex v c)
    (hu : u ∈ variableChain F i (!a i)) : memVb F a u = true := by
  rw [mem_variableChain] at hu
  rcases hu with rfl | rfl | ⟨j, k, rfl, hk⟩
  · rfl
  · rfl
  · simp [memVb, hk]

theorem valid_var {v c : ℕ} (F : Formula v c) (a : Fin v → Bool) :
    Valid F false (sortL (kv F) ((allV v c).filter (memVb F a))) := by
  have hmemL : ∀ u, u ∈ (allV v c).filter (memVb F a) ↔ memVb F a u = true := by
    intro u; simp [mem_allV]
  have hnc : ∀ u, memVb F a u = true → ∀ j, u ≠ .clause j := by
    rintro u hu j rfl; simp [memVb] at hu
  obtain ⟨hs, hm⟩ := sort_spec (kv F) ((allV v c).filter (memVb F a)) (by
    intro x hx y hy h
    exact kv_inj F x y (hnc x ((hmemL x).1 hx)) (hnc y ((hmemL y).1 hy)) h)
  have hm' : ∀ u, u ∈ sortL (kv F) ((allV v c).filter (memVb F a)) ↔ memVb F a u = true := by
    intro u; rw [sortL, hm, hmemL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hs.imp (fun h => fun e => (ne_of_lt h) (congrArg (kv F) e))
  · exact head_of_min _ _ hs _ ((hm' _).2 rfl) (fun u _ _ => kv_not_lt_start F u)
  · exact last_of_max _ _ hs _ ((hm' _).2 rfl) (fun u _ _ => kv_not_finish_lt F u)
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hxy, hmin⟩ := (K1 (kv F) _ hs x y).1 he
    have hx' := (hm' x).1 hx
    have hy' := (hm' y).1 hy
    have hstep : ∀ i : Fin v, x ∈ variableChain F i (!a i) → x ≠ .variable i.succ →
        available F false x y := by
      intro i hxc hxne
      have hz : Vertex.variable i.succ ∈ sortL (kv F) ((allV v c).filter (memVb F a)) :=
        (hm' _).2 rfl
      have hxz : kv F x < kv F (.variable i.succ) := by
        rcases lt_or_eq_of_le (kv_chain_bounds F i (!a i) x hxc).2 with h | h
        · exact h
        · exfalso; apply hxne
          exact kv_inj F _ _ (hnc x hx') (by intro j; simp) (by rw [h]; rfl)
      have hyc := step_v F a i x y hxc hxne hy' hxy (hmin _ hz hxz)
      have hcon : (x, y) ∈ (variableChain F i (!a i)).zip (variableChain F i (!a i)).tail := by
        rw [K1 (kv F) _ (sorted_variableChain F i (!a i))]
        exact ⟨hxc, hyc, hxy, fun z hz' hlt => hmin z ((hm' z).2 (chain_sub F a i z hz')) hlt⟩
      simp only [available, Bool.false_eq_true, if_false]
      exact Or.inr (Or.inr ⟨i, !a i, fun e => (ne_of_lt hxy) (congrArg (kv F) e), Or.inl hcon⟩)
    rcases x with _ | _ | m | j | ⟨j, k⟩
    · have hz : Vertex.variable 0 ∈ sortL (kv F) ((allV v c).filter (memVb F a)) := (hm' _).2 rfl
      have hle := hmin _ hz (by simp [kv, Prod.Lex.toLex_lt_toLex])
      have hy0 : y = Vertex.variable 0 := by
        rcases y with _ | _ | m' | j' | ⟨j', k'⟩
        · exact absurd hxy (lt_irrefl _)
        · simp only [kv, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle; omega
        · simp only [kv, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle
          congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        · simp [memVb] at hy'
        · simp only [kv, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle; omega
      subst hy0
      simp only [available, Bool.false_eq_true, if_false]
      left
      rw [hasEdge_pair]
      exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd hxy (kv_not_finish_lt F y)
    · by_cases hmv : m.val < v
      · have hxe : Vertex.variable m = (Vertex.variable (⟨m.val, hmv⟩ : Fin v).castSucc : Vertex v c) := by
          congr 1
        exact hstep ⟨m.val, hmv⟩ (by rw [mem_variableChain]; exact Or.inl hxe)
          (by rw [hxe]; intro h; simp [Fin.ext_iff] at h)
      · have hml : m = Fin.last v := Fin.ext (by simp; omega)
        subst hml
        have hz : Vertex.finish ∈ sortL (kv F) ((allV v c).filter (memVb F a)) := (hm' _).2 rfl
        have hle := hmin _ hz (by simp [kv, Prod.Lex.toLex_lt_toLex])
        have hyf : y = Vertex.finish := by
          rcases y with _ | _ | m' | j' | ⟨j', k'⟩
          · exact absurd hxy (kv_not_lt_start F _)
          · rfl
          · simp only [kv, Fin.val_last, Prod.Lex.toLex_lt_toLex] at hxy; omega
          · simp [memVb] at hy'
          · simp only [kv, Fin.val_last, Prod.Lex.toLex_lt_toLex] at hxy; omega
        subst hyf
        simp only [available, Bool.false_eq_true, if_false]
        right; left
        rw [hasEdge_pair]
        exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    · simp [memVb] at hx'
    · simp only [memVb, beq_iff_eq] at hx'
      exact hstep (F j k).1 (by rw [mem_variableChain]; exact Or.inr (Or.inr ⟨j, k, rfl, Prod.ext rfl hx'⟩))
        (by simp)

theorem kc_inj {v c : ℕ} (kj : Fin c → Fin 3) (x y : Vertex v c) (hx : memCb kj x = true)
    (hy : memCb kj y = true) (h : kc x = kc y) : x = y := by
  rcases x with _ | _ | m | j | ⟨j, k⟩ <;> rcases y with _ | _ | m' | j' | ⟨j', k'⟩ <;>
    simp [kc, memCb] at h hx hy ⊢ <;> subst_vars <;>
    first | rfl | exact Fin.ext h | (have e : j = j' := Fin.ext h; subst e; exact ⟨rfl, rfl⟩) | skip

theorem valid_clause {v c : ℕ} (F : Formula v c) (kj : Fin c → Fin 3) :
    Valid F true (sortL kc ((allV v c).filter (memCb kj))) := by
  have hmemL : ∀ u, u ∈ (allV v c).filter (memCb kj) ↔ memCb kj u = true := by
    intro u; simp [mem_allV]
  obtain ⟨hs, hm⟩ := sort_spec kc ((allV v c).filter (memCb kj)) (by
    intro x hx y hy h
    exact kc_inj kj x y ((hmemL x).1 hx) ((hmemL y).1 hy) h)
  have hm' : ∀ u, u ∈ sortL kc ((allV v c).filter (memCb kj)) ↔ memCb kj u = true := by
    intro u; rw [sortL, hm, hmemL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hs.imp (fun h => fun e => (ne_of_lt h) (congrArg kc e))
  · exact head_of_min _ _ hs _ ((hm' _).2 rfl) (fun u _ _ => kc_not_lt_start u)
  · exact last_of_max _ _ hs _ ((hm' _).2 rfl) (fun u _ _ => kc_not_finish_lt u)
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hxy, hmin⟩ := (K1 kc _ hs x y).1 he
    have hx' := (hm' x).1 hx
    have hy' := (hm' y).1 hy
    have hne : x ≠ y := fun e => (ne_of_lt hxy) (congrArg kc e)
    simp only [available, if_true]
    rcases x with _ | _ | m | j | ⟨j, k⟩
    · have hz : (Vertex.clause 0 : Vertex v c) ∈ sortL kc ((allV v c).filter (memCb kj)) :=
        (hm' _).2 rfl
      have hle := hmin _ hz (by simp [kc, Prod.Lex.toLex_lt_toLex])
      have hy0 : y = Vertex.clause 0 := by
        rcases y with _ | _ | m' | j' | ⟨j', k'⟩
        · exact absurd hxy (lt_irrefl _)
        · simp only [kc, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle; omega
        · simp [memCb] at hy'
        · simp only [kc, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle
          congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        · simp only [kc, Fin.val_zero, Prod.Lex.toLex_le_toLex] at hle; omega
      subst hy0
      left
      rw [hasEdge_pair]
      exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd hxy (kc_not_finish_lt y)
    · simp [memCb] at hx'
    · by_cases hmc : j.val < c
      · set jj : Fin c := ⟨j.val, hmc⟩ with hjj
        have hxe : j = jj.castSucc := Fin.ext (by simp [hjj])
        have hz : (Vertex.occurrence jj (kj jj) : Vertex v c) ∈
            sortL kc ((allV v c).filter (memCb kj)) := (hm' _).2 (by simp [memCb])
        have hle := hmin _ hz (by simp [kc, Prod.Lex.toLex_lt_toLex, hjj])
        have hye : y = Vertex.occurrence jj (kj jj) := by
          rcases y with _ | _ | m' | j' | ⟨j', k'⟩
          · exact absurd hxy (kc_not_lt_start _)
          · simp only [kc, hjj, Prod.Lex.toLex_le_toLex] at hle; omega
          · simp [memCb] at hy'
          · simp only [kc, hjj, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hle hxy
            omega
          · simp only [kc, hjj, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hle hxy
            simp only [memCb, decide_eq_true_eq] at hy'
            have : j' = jj := Fin.ext (by simp only [hjj]; omega)
            subst this
            rw [hy']
        subst hye
        right; right
        refine ⟨jj, kj jj, ?_⟩
        simp only [clauseChain]
        rw [hasEdge_triple]
        exact ⟨hne, Or.inl ⟨by rw [hxe], rfl⟩⟩
      · have hml : j = Fin.last c := Fin.ext (by simp; omega)
        subst hml
        have hz : (Vertex.finish : Vertex v c) ∈ sortL kc ((allV v c).filter (memCb kj)) :=
          (hm' _).2 rfl
        have hyf : y = Vertex.finish := by
          rcases y with _ | _ | m' | j' | ⟨j', k'⟩
          · exact absurd hxy (kc_not_lt_start _)
          · rfl
          · simp [memCb] at hy'
          · simp only [kc, Fin.val_last, Prod.Lex.toLex_lt_toLex] at hxy; omega
          · simp only [kc, Fin.val_last, Prod.Lex.toLex_lt_toLex] at hxy; omega
        subst hyf
        right; left
        rw [hasEdge_pair]
        exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
    · have hz : (Vertex.clause j.succ : Vertex v c) ∈ sortL kc ((allV v c).filter (memCb kj)) :=
        (hm' _).2 rfl
      have hle := hmin _ hz (by simp [kc, Prod.Lex.toLex_lt_toLex])
      have hye : y = Vertex.clause j.succ := by
        rcases y with _ | _ | m' | j' | ⟨j', k'⟩
        · exact absurd hxy (kc_not_lt_start _)
        · simp only [kc, Fin.val_succ, Prod.Lex.toLex_le_toLex] at hle; omega
        · simp [memCb] at hy'
        · simp only [kc, Fin.val_succ, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hle hxy
          congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
        · simp only [kc, Fin.val_succ, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at hle hxy
          omega
      subst hye
      right; right
      refine ⟨j, k, ?_⟩
      simp only [clauseChain]
      rw [hasEdge_triple]
      exact ⟨hne, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem forward {v c : ℕ} (F : Formula v c) (hs : Satisfiable F) :
    ∃ p q, DisjointInside p q ∧ ∀ period : Bool, Valid F period p ∨ Valid F period q := by
  obtain ⟨a, ha⟩ := hs
  choose kj hkj using ha
  refine ⟨sortL (kv F) ((allV v c).filter (memVb F a)), sortL kc ((allV v c).filter (memCb kj)),
    ?_, ?_⟩
  · intro x hx hx2
    simp only [sortL, List.mem_mergeSort, List.mem_dedup, List.mem_filter] at hx hx2
    rcases x with _ | _ | m | j | ⟨j, k⟩
    · left; rfl
    · right; rfl
    · simp [memCb] at hx2
    · simp [memVb] at hx
    · simp only [memVb, beq_iff_eq] at hx
      simp only [memCb, decide_eq_true_eq] at hx2
      obtain ⟨-, hx2⟩ := hx2
      subst hx2
      have := hkj j
      rw [hx.2] at this
      cases h : a (F j (kj j)).1 <;> simp [h] at this
  · intro period
    cases period
    · exact Or.inl (valid_var F a)
    · exact Or.inr (valid_clause F kj)

end OMA.P370310

open OMA.P370310 in
theorem OMA.solution : type_of% @OMA.S_mo_370310.main := by
  intro v c F
  refine ⟨part1 F, forward F, ?_⟩
  rintro ⟨p, q, hd, hv⟩
  have hpq := part1 F
  rcases hv false with h0 | h0 <;> rcases hv true with h1 | h1
  · exact absurd ⟨p, fun b => by cases b; exact h0; exact h1⟩ hpq
  · exact back F p q h0 h1 hd
  · exact back F q p h0 h1 (fun x hq hp => hd x hp hq)
  · exact absurd ⟨q, fun b => by cases b; exact h0; exact h1⟩ hpq
