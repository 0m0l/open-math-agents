import OMAStatements.S_mo_237695
import Mathlib
namespace OMA.S_mo_237695
theorem Q2i {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (s t : V) (hs : Odd (H.degree s))
    (h : ∀ v, v ≠ s → Odd (H.degree v) → v = t) : H.Reachable s t := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun a b => H.Adj a b ∧ H.Reachable s a
      symm := ⟨fun a b hab => ⟨hab.1.symm, hab.2.trans hab.1.reachable⟩⟩
      loopless := ⟨fun a ha => H.loopless.irrefl a ha.1⟩ }
  have hK : ∀ w, K.degree w = if H.Reachable s w then H.degree w else 0 := by
    intro w
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hw
    · congr 1; ext x; simp [K, hw]
    · rw [Finset.card_eq_zero]; ext x; simp [K]; exact fun hx hx' => hw hx'
  obtain ⟨w, hw, hodd⟩ := K.exists_ne_odd_degree_of_exists_odd_degree s
    (by rw [hK]; simpa using hs)
  by_cases hr : H.Reachable s w
  · rw [hK, if_pos hr] at hodd
    exact (h w hw hodd) ▸ hr
  · rw [hK, if_neg hr] at hodd
    exact absurd hodd (by decide)
theorem Qf {n : ℕ} (C : Configuration n) (v : StringVertex n C.crossings)
  (e : C.Segment) : C.graph.Adj (Sum.inl v) (Sum.inr e) ↔ C.incident v e := by
 simp [Configuration.graph, SimpleGraph.fromRel_adj]
theorem Q12 {n : ℕ} (C : Configuration n) (v w : StringVertex n C.crossings) :
  ¬ C.graph.Adj (Sum.inl v) (Sum.inl w) := by
 simp [Configuration.graph, SimpleGraph.fromRel_adj]
theorem Q13 {n : ℕ} (C : Configuration n) (e f : C.Segment) :
    ¬ C.graph.Adj (Sum.inr e) (Sum.inr f) := by
  simp [Configuration.graph, SimpleGraph.fromRel_adj]
theorem Q0i {n : ℕ} (C : Configuration n)
    (col : C.Segment → Option (Fin n)) (i : Fin n)
    (hseg : ∀ e : C.Segment, e.val.2.1 ≠ e.val.2.2)
    (hstart : Odd (Set.ncard {e : C.Segment |
      C.incident (Sum.inr (some i, false)) e ∧ col e = some i}))
    (hdeg : ∀ v : StringVertex n C.crossings,
      Odd (Set.ncard {e : C.Segment | C.incident v e ∧ col e = some i}) →
        v = Sum.inr (some i, false) ∨ v = Sum.inr (some i, true)) :
    ∃ p : C.EndWalk i, p.IsPath ∧ ∀ e : C.Segment, C.usesSegment p e → col e = some i := by
  classical
  let X : StringVertex n C.crossings ⊕ C.Segment → Prop :=
    fun a => ∀ e, a = Sum.inr e → col e = some i
  let H : SimpleGraph (StringVertex n C.crossings ⊕ C.Segment) :=
    { Adj := fun a b => C.graph.Adj a b ∧ X a ∧ X b
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => C.graph.loopless.irrefl a h.1⟩ }
  have hXl : ∀ v, X (Sum.inl v) := fun v e h => by cases h
  have D1 : ∀ v : StringVertex n C.crossings, H.degree (Sum.inl v) =
      Set.ncard {e : C.Segment | C.incident v e ∧ col e = some i} := by
    intro v
    have hN : H.neighborSet (Sum.inl v) =
        Sum.inr '' {e : C.Segment | C.incident v e ∧ col e = some i} := by
      ext b
      rcases b with w | e
      · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq,
          and_false, exists_false, iff_false]
        exact fun h => Q12 C v w h.1
      · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq,
          Sum.inr.injEq, exists_eq_right]
        constructor
        · exact fun h => ⟨(Qf C v e).1 h.1, h.2.2 e rfl⟩
        · exact fun h => ⟨(Qf C v e).2 h.1, hXl v,
            fun e' he' => by cases he'; exact h.2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_image_of_injective _
      Sum.inr_injective, ← hN, Set.ncard_eq_toFinset_card']
    rfl
  have D2 : ∀ e : C.Segment, ¬ Odd (H.degree (Sum.inr e)) := by
    intro e
    by_cases hc : col e = some i
    · have hN : H.neighborFinset (Sum.inr e) =
          {Sum.inl e.val.2.1, Sum.inl e.val.2.2} := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases b with w | f
        · constructor
          · intro h
            have := (Qf C w e).1 h.1.symm
            rcases this with h1 | h1
            · left; rw [h1]
            · right; rw [h1]
          · intro h
            have hw : C.incident w e := by
              rcases h with h | h
              · left; exact Sum.inl_injective h
              · right; exact Sum.inl_injective h
            exact ⟨((Qf C w e).2 hw).symm,
              fun e' he' => by cases he'; exact hc, hXl w⟩
        · simp only [reduceCtorEq, or_self, iff_false]
          exact fun h => Q13 C e f h.1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_pair (fun h => hseg e (Sum.inl_injective h))]
      decide
    · have hN : H.neighborFinset (Sum.inr e) = ∅ := by
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun h => hc (h.2.1 e rfl)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]
      simp
  have hreach : H.Reachable (Sum.inl (Sum.inr (some i, false)))
      (Sum.inl (Sum.inr (some i, true))) := by
    apply Q2i
    · rw [D1]; exact hstart
    · intro v hv hodd
      rcases v with v | e
      · rw [D1] at hodd
        rcases hdeg v hodd with h | h
        · exact absurd (by rw [h]) hv
        · rw [h]
      · exact absurd hodd (D2 e)
  obtain ⟨w⟩ := hreach
  have key : ∀ {u v} (p : H.Walk u v), X u → ∀ a ∈ p.support, X a := by
    intro u v p
    induction p with
    | nil => intro hu a ha; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha; exact ha ▸ hu
    | cons h p ih =>
      intro hu a ha
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      rcases ha with ha | ha
      · exact ha ▸ hu
      · exact ih h.2.2 a ha
  have hle : H ≤ C.graph := fun a b h => h.1
  refine ⟨(w.mapLe hle).bypass, SimpleGraph.Walk.bypass_isPath _, ?_⟩
  intro e he
  have h1 : Sum.inr e ∈ (w.mapLe hle).support := SimpleGraph.Walk.support_bypass_subset_support _ he
  have h2 : Sum.inr e ∈ w.support := by simpa using h1
  exact key w (hXl _) _ h2 e rfl
def Solvable {n : ℕ} (C : Configuration n) : Prop :=
  ∃ P : ∀ i, C.EndWalk i,
    (∀ i, (P i).IsPath) ∧
    (∀ i j, (i ≠ j → ∀ e : C.Segment,
      ¬ (C.usesSegment (P i) e ∧ C.usesSegment (P j) e))) ∧
    (∀ i j, (i ≠ j → ∀ c : Fin C.crossings,
      ¬ (C.goesStraight (P i) c ∧ C.goesStraight (P j) c))) ∧
    ¬ (∀ i (e : C.Segment), (C.usesSegment (P i) e ↔ e.val.1 = some i))
def RankFn {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < C.crossings → ∃ h : rank c < (C.originalOrder (strand c)).length,
    ((C.originalOrder (strand c))[rank c]).val = c
theorem Q1b {n : ℕ} (C : Configuration n)
  (col : C.Segment → Option (Fin n))
  (hseg : ∀ e : C.Segment, e.val.2.1 ≠ e.val.2.2)
  (hstart : ∀ i : Fin n, Odd (Set.ncard {e : C.Segment |
   C.incident (Sum.inr (some i, false)) e ∧ col e = some i}))
  (hdeg : ∀ (i : Fin n) (v : StringVertex n C.crossings),
   Odd (Set.ncard {e : C.Segment | C.incident v e ∧ col e = some i}) →
    v = Sum.inr (some i, false) ∨ v = Sum.inr (some i, true))
  (hstr : ∀ i j : Fin n, i ≠ j → ∀ c : Fin C.crossings,
   ¬ ((∃ e f : C.Segment, e ≠ f ∧ e.val.1 = f.val.1 ∧ C.incident (.inl c) e ∧
      C.incident (.inl c) f ∧ col e = some i ∧ col f = some i) ∧
     (∃ e f : C.Segment, e ≠ f ∧ e.val.1 = f.val.1 ∧ C.incident (.inl c) e ∧
      C.incident (.inl c) f ∧ col e = some j ∧ col f = some j)))
  (hne : ∃ (i : Fin n) (e : C.Segment), e.val.1 = some i ∧ col e ≠ some i) :
  Solvable C := by
 unfold Solvable
 choose P hP using fun i => Q0i C col i hseg (hstart i) (hdeg i)
 refine ⟨P, fun i => (hP i).1, ?_, ?_, ?_⟩
 ·intro i j hij e ⟨hi, hj⟩
  have h1 := (hP i).2 e hi
  have h2 := (hP j).2 e hj
  rw [h1] at h2
  exact hij (Option.some.inj h2)
 ·intro i j hij c ⟨hi, hj⟩
  apply hstr i j hij c
  obtain ⟨e, f, hef, hs, he, hf, hue, huf⟩ := hi
  obtain ⟨e', f', hef', hs', he', hf', hue', huf'⟩ := hj
  exact ⟨⟨e, f, hef, hs, he, hf, (hP i).2 e hue, (hP i).2 f huf⟩,
   ⟨e', f', hef', hs', he', hf', (hP j).2 e' hue', (hP j).2 f' huf'⟩⟩
 ·intro hall
  obtain ⟨i, e, he, hc⟩ := hne
  exact hc ((hP i).2 e ((hall i e).2 he))
theorem Qg {α β : Type*} [DecidableEq β] (l : List α) (hl : l.Nodup)
  (f : α → β) (b : β) : Set.ncard {e : α | e ∈ l ∧ f e = b} = (l.map f).count b := by
 induction l with
 | nil => simp
 | cons a l ih =>
  have hfin : {e : α | e ∈ l ∧ f e = b}.Finite :=
   Set.Finite.subset l.finite_toSet (fun e he => he.1)
  rw [List.nodup_cons] at hl
  by_cases hab : f a = b
  ·have hset : {e : α | e ∈ a :: l ∧ f e = b} = insert a {e : α | e ∈ l ∧ f e = b} := by
    ext e; simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]; grind
   rw [hset, Set.ncard_insert_of_notMem (fun h => hl.1 h.1) hfin, ih hl.2]
   simp [hab]
  ·have hset : {e : α | e ∈ a :: l ∧ f e = b} = {e : α | e ∈ l ∧ f e = b} := by
    ext e; simp only [List.mem_cons, Set.mem_ofPred_eq]; grind
   rw [hset, ih hl.2]
   simp [hab]
theorem Q3x {α : Type*} (l : List α) (p : α × α) (hp : p ∈ l.zip l.tail) :
  ∃ (k : ℕ) (h : k + 1 < l.length), p = (l[k], l[k + 1]) := by
 obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
 simp only [List.length_zip, List.length_tail] at hk
 exact ⟨k, by omega, by simp⟩
theorem Q18 {α : Type*} (l : List α) (k : ℕ) (h : k + 1 < l.length) :
  (l[k], l[k + 1]) ∈ l.zip l.tail := by
 refine List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
@[simp] theorem Q1e {n : ℕ} (C : Configuration n) :
  (C.vertices none).length = C.crossings + 2 := by
 simp [Configuration.vertices]
@[simp] theorem Qj {n : ℕ} (C : Configuration n) (i : Fin n) :
  (C.vertices (some i)).length = (C.originalOrder i).length + 2 := by
 simp [Configuration.vertices]
theorem Q7 {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (s : Option (Fin n)) : (C.vertices s).Nodup := by
 cases s with
 | none =>
  simp [Configuration.vertices, List.nodup_append, List.nodup_map_iff Sum.inl_injective,
   List.nodup_finRange]
 | some i =>
  simp [Configuration.vertices, List.nodup_append, List.nodup_map_iff Sum.inl_injective,
   hW.1 i]
theorem Q1k {n : ℕ} (C : Configuration n) (s : Option (Fin n))
  (h : 0 < (C.vertices s).length) : (C.vertices s)[0] = Sum.inr (s, false) := by
 simp [Configuration.vertices]
theorem Q1j {n : ℕ} (C : Configuration n) (s : Option (Fin n))
  (h : (C.vertices s).length - 2 + 1 < (C.vertices s).length) :
  (C.vertices s)[(C.vertices s).length - 2 + 1] = Sum.inr (s, true) := by
 cases s <;> simp [Configuration.vertices]
theorem Qm {n : ℕ} (C : Configuration n) (c : Fin C.crossings)
  (h : c.val + 1 < (C.vertices none).length) :
  (C.vertices none)[c.val + 1] = Sum.inl c := by
 simp [Configuration.vertices, List.getElem_append_left]
theorem Qn {n : ℕ} (C : Configuration n) (i : Fin n) (r : ℕ)
  (hr : r < (C.originalOrder i).length) (h : r + 1 < (C.vertices (some i)).length) :
  (C.vertices (some i))[r + 1] = Sum.inl (C.originalOrder i)[r] := by
 simp [Configuration.vertices, List.getElem_append_left, hr]
theorem Q0l {n : ℕ} (C : Configuration n) (s s' : Option (Fin n)) (b : Bool)
  (h : Sum.inr (s', b) ∈ C.vertices s) : s = s' := by
 simp [Configuration.vertices] at h
 rcases h with h | h <;> exact h.1.symm
theorem Q14 {n : ℕ} (C : Configuration n) (i : Fin n) (c : Fin C.crossings)
  (h : Sum.inl c ∈ C.vertices (some i)) : c ∈ C.originalOrder i := by
 simpa [Configuration.vertices] using h
def mkSeg {n : ℕ} (C : Configuration n) (s : Option (Fin n)) (k : ℕ)
    (hk : k + 1 < (C.vertices s).length) : C.Segment :=
  ⟨(s, ((C.vertices s)[k], (C.vertices s)[k + 1])), Q18 _ k hk⟩
theorem Qw {n : ℕ} (C : Configuration n) (e : C.Segment) :
  ∃ (s : Option (Fin n)) (k : ℕ) (hk : k + 1 < (C.vertices s).length), e = mkSeg C s k hk := by
 obtain ⟨⟨s, p⟩, hp⟩ := e
 obtain ⟨k, hk, rfl⟩ := Q3x (C.vertices s) p hp
 exact ⟨s, k, hk, rfl⟩
theorem Q0n {n : ℕ} (C : Configuration n) (hW : C.WellFormed) (s s' : Option (Fin n))
  (k k' : ℕ) (hk : k + 1 < (C.vertices s).length) (hk' : k' + 1 < (C.vertices s').length) :
  mkSeg C s k hk = mkSeg C s' k' hk' ↔ s = s' ∧ k = k' := by
 constructor
 ·intro h
  have h1 : s = s' := congrArg (fun e : C.Segment => e.val.1) h
  subst h1
  have h2 : (C.vertices s)[k] = (C.vertices s)[k'] :=
   congrArg (fun e : C.Segment => e.val.2.1) h
  exact ⟨rfl, ((Q7 C hW s).getElem_inj_iff).1 h2⟩
 ·rintro ⟨rfl, rfl⟩
  rfl
theorem Qd {n : ℕ} (C : Configuration n) (v : StringVertex n C.crossings)
  (s : Option (Fin n)) (k : ℕ) (hk : k + 1 < (C.vertices s).length) :
  C.incident v (mkSeg C s k hk) ↔ (C.vertices s)[k] = v ∨ (C.vertices s)[k + 1] = v := by
 simp only [Configuration.incident, mkSeg, eq_comm]
theorem Q09 {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (k : ℕ)
  (hk : k < l.length) : @List.idxOf _ instBEqOfDecidableEq l[k] l = k :=
 hl.idxOf_getElem k hk
def colOf {n : ℕ} (C : Configuration n) (cS : Fin n → ℕ → Option (Fin n))
    (cL : ℕ → Option (Fin n)) (e : C.Segment) : Option (Fin n) :=
  match e.val.1 with
  | some i => cS i (@List.idxOf _ instBEqOfDecidableEq e.val.2.1 (C.vertices e.val.1))
  | none => cL (@List.idxOf _ instBEqOfDecidableEq e.val.2.1 (C.vertices e.val.1))
theorem Qa {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (cS : Fin n → ℕ → Option (Fin n)) (cL : ℕ → Option (Fin n)) (i : Fin n) (k : ℕ)
  (hk : k + 1 < (C.vertices (some i)).length) :
  colOf C cS cL (mkSeg C (some i) k hk) = cS i k := by
 simp only [colOf, mkSeg]
 rw [Q09 _ (Q7 C hW (some i))]
theorem Qk {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (cS : Fin n → ℕ → Option (Fin n)) (cL : ℕ → Option (Fin n)) (k : ℕ)
  (hk : k + 1 < (C.vertices none).length) :
  colOf C cS cL (mkSeg C none k hk) = cL k := by
 simp only [colOf, mkSeg]
 rw [Q09 _ (Q7 C hW none)]
theorem Q02 {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (s : Option (Fin n)) (h : 0 + 1 < (C.vertices s).length) (e : C.Segment) :
  C.incident (Sum.inr (s, false)) e ↔ e ∈ [mkSeg C s 0 h] := by
 rw [List.mem_singleton]
 constructor
 ·intro he
  obtain ⟨s', k, hk, rfl⟩ := Qw C e
  rw [Qd] at he
  have hs : s' = s := by
   rcases he with he | he <;> exact Q0l C s' s false (he ▸ List.getElem_mem _)
  subst hs
  rw [← Q1k C s' (by omega), (Q7 C hW s').getElem_inj_iff,
   (Q7 C hW s').getElem_inj_iff] at he
  simp only [Q0n C hW, true_and]
  omega
 ·rintro rfl
  rw [Qd]
  exact Or.inl (Q1k C s _)
theorem Q1z {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (s : Option (Fin n)) (h : (C.vertices s).length - 2 + 1 < (C.vertices s).length)
  (e : C.Segment) :
  C.incident (Sum.inr (s, true)) e ↔ e ∈ [mkSeg C s ((C.vertices s).length - 2) h] := by
 rw [List.mem_singleton]
 constructor
 ·intro he
  obtain ⟨s', k, hk, rfl⟩ := Qw C e
  rw [Qd] at he
  have hs : s' = s := by
   rcases he with he | he <;> exact Q0l C s' s true (he ▸ List.getElem_mem _)
  subst hs
  rw [← Q1j C s' h, (Q7 C hW s').getElem_inj_iff,
   (Q7 C hW s').getElem_inj_iff] at he
  simp only [Q0n C hW, true_and]
  omega
 ·rintro rfl
  rw [Qd]
  exact Or.inr (Q1j C s _)
theorem Q0a {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length)
  (h1 : ((C.originalOrder i)[r]).val + 1 < (C.vertices none).length)
  (h2 : ((C.originalOrder i)[r]).val + 1 + 1 < (C.vertices none).length)
  (h3 : r + 1 < (C.vertices (some i)).length)
  (h4 : r + 1 + 1 < (C.vertices (some i)).length) (e : C.Segment) :
  C.incident (Sum.inl (C.originalOrder i)[r]) e ↔
   e ∈ [mkSeg C none ((C.originalOrder i)[r]).val h1,
    mkSeg C none (((C.originalOrder i)[r]).val + 1) h2,
    mkSeg C (some i) r h3, mkSeg C (some i) (r + 1) h4] := by
 simp only [List.mem_cons, List.not_mem_nil, or_false]
 constructor
 ·intro he
  obtain ⟨s', k, hk, rfl⟩ := Qw C e
  rw [Qd] at he
  cases s' with
  | none =>
   rw [← Qm C (C.originalOrder i)[r] h1,
    (Q7 C hW none).getElem_inj_iff,
    (Q7 C hW none).getElem_inj_iff] at he
   simp only [Q0n C hW, true_and, reduceCtorEq, false_and, or_false]
   omega
  | some i' =>
   have hi : i' = i := by
    obtain ⟨i0, _, hu⟩ := hW.2 (C.originalOrder i)[r]
    have ha : (C.originalOrder i)[r] ∈ C.originalOrder i' := by
     rcases he with he | he <;> exact Q14 C i' _ (he ▸ List.getElem_mem _)
    rw [hu i' ha, hu i (List.getElem_mem _)]
   subst hi
   rw [← Qn C i' r hr h3,
    (Q7 C hW (some i')).getElem_inj_iff,
    (Q7 C hW (some i')).getElem_inj_iff] at he
   simp only [Q0n C hW, true_and, reduceCtorEq, false_and, false_or]
   omega
 ·rintro (rfl | rfl | rfl | rfl) <;> rw [Qd]
  ·exact Or.inr (Qm C _ _)
  ·exact Or.inl (Qm C _ _)
  ·exact Or.inr (Qn C i r hr _)
  ·exact Or.inl (Qn C i r hr _)
theorem Q23 {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (cS : Fin n → ℕ → Option (Fin n)) (cL : ℕ → Option (Fin n))
  (hS0 : ∀ i, cS i 0 = some i)
  (hS1 : ∀ i, cS i (C.originalOrder i).length = some i)
  (hL0 : cL 0 = none) (hL1 : cL C.crossings = none)
  (hpar : ∀ (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length) (j : Fin n),
   Even ([cL ((C.originalOrder i)[r]).val, cL (((C.originalOrder i)[r]).val + 1),
    cS i r, cS i (r + 1)].count (some j)))
  (hstr : ∀ (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length) (a b : Fin n), a ≠ b →
   ¬ (cS i r = some a ∧ cS i (r + 1) = some a ∧ cL ((C.originalOrder i)[r]).val = some b ∧
    cL (((C.originalOrder i)[r]).val + 1) = some b))
  (hne : ∃ (i : Fin n) (k : ℕ), k ≤ (C.originalOrder i).length ∧ cS i k ≠ some i) :
  Solvable C := by
 unfold Solvable
 have hcross : ∀ c : Fin C.crossings, ∃ (i : Fin n) (r : ℕ)
   (hr : r < (C.originalOrder i).length), (C.originalOrder i)[r] = c := by
  intro c
  obtain ⟨i, hi, _⟩ := hW.2 c
  obtain ⟨r, hr, h⟩ := List.mem_iff_getElem.1 hi
  exact ⟨i, r, hr, h⟩
 have hb : ∀ (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length),
   ((C.originalOrder i)[r]).val + 1 < (C.vertices none).length ∧
   ((C.originalOrder i)[r]).val + 1 + 1 < (C.vertices none).length ∧
   r + 1 < (C.vertices (some i)).length ∧ r + 1 + 1 < (C.vertices (some i)).length := by
  intro i r hr
  have := ((C.originalOrder i)[r]).isLt
  rw [Q1e, Qj]
  omega
 have hcnt : ∀ (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length) (j : Fin n),
   Set.ncard {e : C.Segment | C.incident (Sum.inl (C.originalOrder i)[r]) e ∧
    colOf C cS cL e = some j} =
   [cL ((C.originalOrder i)[r]).val, cL (((C.originalOrder i)[r]).val + 1),
    cS i r, cS i (r + 1)].count (some j) := by
  intro i r hr j
  obtain ⟨h1, h2, h3, h4⟩ := hb i r hr
  simp only [Q0a C hW i r hr h1 h2 h3 h4]
  rw [Qg _ (by simp [Q0n C hW])]
  simp only [List.map_cons, List.map_nil, Qa C hW, Qk C hW]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
 refine Q1b C (colOf C cS cL) ?_ ?_ ?_ ?_ ?_
 ·intro e
  obtain ⟨s, k, hk, rfl⟩ := Qw C e
  intro h
  have := ((Q7 C hW s).getElem_inj_iff).1 h
  omega
 ·intro i
  simp only [Q02 C hW (some i) (by simp)]
  rw [Qg _ (List.nodup_singleton _)]
  simp [Qa C hW, hS0]
 ·intro i v hodd
  rcases v with c | ⟨s, b⟩
  ·obtain ⟨i0, r, hr, rfl⟩ := hcross c
   rw [hcnt i0 r hr i] at hodd
   exact absurd (hpar i0 r hr i) (Nat.not_even_iff_odd.2 hodd)
  ·cases b
   ·simp only [Q02 C hW s (by cases s <;> simp)] at hodd
    rw [Qg _ (List.nodup_singleton _)] at hodd
    cases s with
    | none => simp [Qk C hW, hL0] at hodd
    | some i' =>
     simp only [List.map_cons, List.map_nil, Qa C hW, hS0] at hodd
     by_cases h : i' = i
     ·left; rw [h]
     ·simp [h] at hodd
   ·simp only [Q1z C hW s (by cases s <;> simp)] at hodd
    rw [Qg _ (List.nodup_singleton _)] at hodd
    cases s with
    | none => simp [Qk C hW, hL1] at hodd
    | some i' =>
     simp only [List.map_cons, List.map_nil, Qa C hW, Qj,
      Nat.add_sub_cancel, hS1] at hodd
     by_cases h : i' = i
     ·right; rw [h]
     ·simp [h] at hodd
 ·intro i j hij c
  obtain ⟨i0, r, hr, rfl⟩ := hcross c
  obtain ⟨h1, h2, h3, h4⟩ := hb i0 r hr
  have key : ∀ a : Fin n,
    (∃ e f : C.Segment, e ≠ f ∧ e.val.1 = f.val.1 ∧
     C.incident (Sum.inl (C.originalOrder i0)[r]) e ∧
     C.incident (Sum.inl (C.originalOrder i0)[r]) f ∧
     colOf C cS cL e = some a ∧ colOf C cS cL f = some a) →
    (cL ((C.originalOrder i0)[r]).val = some a ∧
     cL (((C.originalOrder i0)[r]).val + 1) = some a) ∨
    (cS i0 r = some a ∧ cS i0 (r + 1) = some a) := by
   rintro a ⟨e, f, hef, hs, he, hf, hce, hcf⟩
   rw [Q0a C hW i0 r hr h1 h2 h3 h4] at he hf
   simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
   rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    simp only [Qa C hW, Qk C hW] at hce hcf <;>
    first
     | exact absurd rfl hef
     | exact Or.inl ⟨hce, hcf⟩
     | exact Or.inl ⟨hcf, hce⟩
     | exact Or.inr ⟨hce, hcf⟩
     | exact Or.inr ⟨hcf, hce⟩
     | exact absurd hs (by simp [mkSeg])
  rintro ⟨hi, hj⟩
  rcases key i hi with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases key j hj with ⟨b1, b2⟩ | ⟨b1, b2⟩
  ·exact hij (Option.some.inj (a1.symm.trans b1))
  ·exact hstr i0 r hr j i (Ne.symm hij) ⟨b1, b2, a1, a2⟩
  ·exact hstr i0 r hr i j hij ⟨a1, a2, b1, b2⟩
  ·exact hij (Option.some.inj (a1.symm.trans b1))
 ·obtain ⟨i, k, hk, hc⟩ := hne
  exact ⟨i, mkSeg C (some i) k (by rw [Qj]; omega), rfl,
   by rw [Qa C hW]; exact hc⟩
theorem Q01 {n : ℕ} (f b v : Option (Fin n)) :
  Even ([f, b, b, f].count v) ∧ Even ([f, b, f, b].count v) ∧ Even ([f, f, b, b].count v) := by
 simp only [List.count_cons, List.count_nil]
 refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> decide
theorem Q5q {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (strand : ℕ → Fin n) (rank : ℕ → ℕ)
  (hsr : RankFn C strand rank)
  (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length) :
  strand ((C.originalOrder i)[r]).val = i ∧ rank ((C.originalOrder i)[r]).val = r := by
 have aux : ∀ (s : Fin n) (k : ℕ) (h : k < (C.originalOrder s).length),
   ((C.originalOrder s)[k]).val = ((C.originalOrder i)[r]).val → s = i ∧ k = r := by
  intro s k h he
  have he' : (C.originalOrder s)[k] = (C.originalOrder i)[r] := Fin.ext he
  obtain ⟨i0, _, huniq⟩ := hW.2 ((C.originalOrder i)[r])
  have h1 : i = i0 := huniq i (List.getElem_mem hr)
  have h2 : s = i0 := huniq s (by rw [← he']; exact List.getElem_mem h)
  have h3 : s = i := h2.trans h1.symm
  subst h3
  exact ⟨rfl, ((hW.1 s).getElem_inj_iff).1 he'⟩
 obtain ⟨h, he⟩ := hsr _ ((C.originalOrder i)[r]).isLt
 exact aux _ _ h he
theorem Q1p {n : ℕ} {C : Configuration n} {strand : ℕ → Fin n} {rank : ℕ → ℕ}
  (hsr : RankFn C strand rank) {c c' : ℕ} (hc : c < C.crossings) (hc' : c' < C.crossings)
  (hs : strand c = strand c') (hr : rank c = rank c') : c = c' := by
 obtain ⟨h, e⟩ := hsr c hc
 obtain ⟨h', e'⟩ := hsr c' hc'
 have key : ∀ (s : Fin n) (r : ℕ), s = strand c' → r = rank c' →
   ∀ h : r < (C.originalOrder s).length, ((C.originalOrder s)[r]).val = c' := by
  intro s r hs hr h
  subst hs hr
  exact e'
 exact e.symm.trans (key _ _ hs hr h)
theorem Q0h {ι : Type} (Q : ι → Prop) (f : ι → ℕ) : ∀ k : ℕ,
  (∃ a, Q a ∧ f a < k) → ∃ a, Q a ∧ f a < k ∧ ∀ a', Q a' → f a' < k → f a' ≤ f a := by
 intro k
 induction k with
 | zero => rintro ⟨a, _, h⟩; omega
 | succ k ih =>
  rintro ⟨a, hq, hlt⟩
  by_cases h : ∃ a, Q a ∧ f a = k
  ·obtain ⟨m, hm, hk⟩ := h
   exact ⟨m, hm, by omega, fun a' _ h' => by omega⟩
  ·have hno : ∀ a', Q a' → f a' ≠ k := fun a' hq' he => h ⟨a', hq', he⟩
   obtain ⟨m, hm, hk, hmax⟩ := ih ⟨a, hq, by have := hno a hq; omega⟩
   exact ⟨m, hm, by omega, fun a' hq' h' => hmax a' hq' (by have := hno a' hq'; omega)⟩
def MPred {n : ℕ} {ι : Type} (valid : ι → Prop) (e : ι → ℕ) (strand : ℕ → Fin n) (rank : ℕ → ℕ)
    (i : Fin n) (k : ℕ) (a : ι) : Prop :=
  valid a ∧ strand (e a) = i ∧ rank (e a) < k ∧
    ∀ a', valid a' → strand (e a') = i → rank (e a') < k → rank (e a') ≤ rank (e a)
def MSucc {n : ℕ} {ι : Type} (valid : ι → Prop) (e : ι → ℕ) (strand : ℕ → Fin n) (rank : ℕ → ℕ)
    (i : Fin n) (k : ℕ) (a : ι) : Prop :=
  valid a ∧ strand (e a) = i ∧ k ≤ rank (e a) ∧
    ∀ a', valid a' → strand (e a') = i → k ≤ rank (e a') → rank (e a) ≤ rank (e a')
theorem Q0d {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (strand : ℕ → Fin n) (rank : ℕ → ℕ) (hsr : RankFn C strand rank)
  {ι : Type} (valid : ι → Prop) (e : ι → ℕ)
  (up dn : ι → Option (Fin n)) (cL : ℕ → Option (Fin n))
  (hc : ∀ a, valid a → e a < C.crossings)
  (hinj : ∀ a a', valid a → valid a' → e a = e a' → a = a')
  (hfirst : ∀ a, valid a → (∀ a', valid a' → strand (e a') = strand (e a) →
   ¬ rank (e a') < rank (e a)) → dn a = some (strand (e a)))
  (hlast : ∀ a, valid a → (∀ a', valid a' → strand (e a') = strand (e a) →
   ¬ rank (e a) < rank (e a')) → up a = some (strand (e a)))
  (hlink : ∀ a a', valid a → valid a' → strand (e a') = strand (e a) →
   rank (e a) < rank (e a') →
   (∀ z, valid z → strand (e z) = strand (e a) →
    ¬ (rank (e a) < rank (e z) ∧ rank (e z) < rank (e a'))) → up a = dn a')
  (hL0 : cL 0 = none) (hL1 : cL C.crossings = none)
  (hLu : ∀ c, c < C.crossings → (∀ a, valid a → e a ≠ c) → cL c = none ∧ cL (c + 1) = none)
  (hpar : ∀ a, valid a → ∀ v : Fin n,
   Even ([cL (e a), cL (e a + 1), dn a, up a].count (some v)))
  (hstr : ∀ a, valid a → ∀ p q : Fin n, p ≠ q →
   ¬ (dn a = some p ∧ up a = some p ∧ cL (e a) = some q ∧ cL (e a + 1) = some q))
  (hne : ∃ a, valid a ∧ (up a ≠ some (strand (e a)) ∨ dn a ≠ some (strand (e a)))) :
  Solvable C := by
 have G : ∀ a, valid a → ∃ h : rank (e a) < (C.originalOrder (strand (e a))).length,
   ((C.originalOrder (strand (e a)))[rank (e a)]).val = e a := fun a ha => hsr _ (hc a ha)
 have rinj : ∀ a a', valid a → valid a' → strand (e a) = strand (e a') →
   rank (e a) = rank (e a') → a = a' := fun a a' ha ha' hs hr =>
  hinj a a' ha ha' (Q1p hsr (hc a ha) (hc a' ha') hs hr)
 obtain ⟨cS, hcS1, hcS2, hcS3⟩ : ∃ cS : Fin n → ℕ → Option (Fin n),
   (∀ i k a, MPred valid e strand rank i k a → cS i k = up a) ∧
   (∀ i k a, (¬ ∃ a', MPred valid e strand rank i k a') →
    MSucc valid e strand rank i k a → cS i k = dn a) ∧
   (∀ i k, (¬ ∃ a, MPred valid e strand rank i k a) →
    (¬ ∃ a, MSucc valid e strand rank i k a) → cS i k = some i) := by
  classical
  refine ⟨fun i k => if h : ∃ a, MPred valid e strand rank i k a then up h.choose
   else if h' : ∃ a, MSucc valid e strand rank i k a then dn h'.choose else some i,
   ?_, ?_, ?_⟩
  ·intro i k a hP
   have h : ∃ a, MPred valid e strand rank i k a := ⟨a, hP⟩
   dsimp only
   rw [dif_pos h]
   obtain ⟨v1, s1, l1, m1⟩ := h.choose_spec
   obtain ⟨v2, s2, l2, m2⟩ := hP
   have := m1 a v2 s2 l2
   have := m2 _ v1 s1 l1
   exact congrArg up (rinj _ _ v1 v2 (s1.trans s2.symm) (by omega))
  ·intro i k a hn hP
   have h : ∃ a, MSucc valid e strand rank i k a := ⟨a, hP⟩
   dsimp only
   rw [dif_neg hn, dif_pos h]
   obtain ⟨v1, s1, l1, m1⟩ := h.choose_spec
   obtain ⟨v2, s2, l2, m2⟩ := hP
   have := m1 a v2 s2 l2
   have := m2 _ v1 s1 l1
   exact congrArg dn (rinj _ _ v1 v2 (s1.trans s2.symm) (by omega))
  ·intro i k h1 h2
   dsimp only
   rw [dif_neg h1, dif_neg h2]
 have F1 : ∀ a, valid a → cS (strand (e a)) (rank (e a)) = dn a := by
  intro a ha
  by_cases hb : ∃ a', (valid a' ∧ strand (e a') = strand (e a)) ∧ rank (e a') < rank (e a)
  ·obtain ⟨m, ⟨vm, sm⟩, lm, hmax⟩ := Q0h
    (fun a' => valid a' ∧ strand (e a') = strand (e a)) (fun a' => rank (e a')) _ hb
   rw [hcS1 _ _ m ⟨vm, sm, lm, fun a' v' s' l' => hmax a' ⟨v', s'⟩ l'⟩]
   exact hlink m a vm ha sm.symm lm (fun z vz sz hz => by
    have := hmax z ⟨vz, sz.trans sm⟩ hz.2
    omega)
  ·apply hcS2
   ·rintro ⟨a', v', s', l', _⟩
    exact hb ⟨a', ⟨v', s'⟩, l'⟩
   ·exact ⟨ha, rfl, le_refl _, fun a' _ _ h => h⟩
 have F2 : ∀ a, valid a → cS (strand (e a)) (rank (e a) + 1) = up a := by
  intro a ha
  exact hcS1 _ _ a ⟨ha, rfl, Nat.lt_succ_self _, fun a' _ _ h => by omega⟩
 have key : ∀ (i : Fin n) (r : ℕ) (hr : r < (C.originalOrder i).length),
   (∃ a, valid a ∧ e a = ((C.originalOrder i)[r]).val ∧
    cS i r = dn a ∧ cS i (r + 1) = up a) ∨
   (cL ((C.originalOrder i)[r]).val = none ∧ cL (((C.originalOrder i)[r]).val + 1) = none ∧
    cS i (r + 1) = cS i r) := by
  intro i r hr
  obtain ⟨hs, hrk⟩ := Q5q C hW strand rank hsr i r hr
  by_cases hm : ∃ a, valid a ∧ e a = ((C.originalOrder i)[r]).val
  ·left
   obtain ⟨a, ha, he⟩ := hm
   have f1 := F1 a ha
   have f2 := F2 a ha
   rw [he, hs, hrk] at f1 f2
   exact ⟨a, ha, he, f1, f2⟩
  ·right
   have hnot : ∀ a, valid a → strand (e a) = i → rank (e a) ≠ r := by
    intro a ha hst hrk'
    apply hm
    exact ⟨a, ha, Q1p hsr (hc a ha) ((C.originalOrder i)[r]).isLt
     (hst.trans hs.symm) (hrk'.trans hrk.symm)⟩
   obtain ⟨l1, l2⟩ := hLu _ ((C.originalOrder i)[r]).isLt (fun a ha he => hm ⟨a, ha, he⟩)
   have hP : ∀ a, MPred valid e strand rank i r a ↔ MPred valid e strand rank i (r + 1) a :=
    fun a => ⟨fun ⟨v, s, l, m⟩ => ⟨v, s, by omega, fun a' v' s' l' =>
      m a' v' s' (by have := hnot a' v' s'; omega)⟩,
     fun ⟨v, s, l, m⟩ => ⟨v, s, by have := hnot a v s; omega, fun a' v' s' l' =>
      m a' v' s' (by omega)⟩⟩
   have hS : ∀ a, MSucc valid e strand rank i r a ↔ MSucc valid e strand rank i (r + 1) a :=
    fun a => ⟨fun ⟨v, s, l, m⟩ => ⟨v, s, by have := hnot a v s; omega, fun a' v' s' l' =>
      m a' v' s' (by omega)⟩,
     fun ⟨v, s, l, m⟩ => ⟨v, s, by omega, fun a' v' s' l' =>
      m a' v' s' (by have := hnot a' v' s'; omega)⟩⟩
   refine ⟨l1, l2, ?_⟩
   by_cases h : ∃ a, MPred valid e strand rank i r a
   ·obtain ⟨a, hp⟩ := h
    rw [hcS1 _ _ _ hp, hcS1 _ _ _ ((hP a).1 hp)]
   ·have h' : ¬ ∃ a, MPred valid e strand rank i (r + 1) a :=
     fun ⟨a, hp⟩ => h ⟨a, (hP a).2 hp⟩
    by_cases g : ∃ a, MSucc valid e strand rank i r a
    ·obtain ⟨a, hp⟩ := g
     rw [hcS2 _ _ _ h hp, hcS2 _ _ _ h' ((hS a).1 hp)]
    ·rw [hcS3 _ _ h g, hcS3 _ _ h' (fun ⟨a, hp⟩ => g ⟨a, (hS a).2 hp⟩)]
 unfold Solvable
 refine Q23 C hW cS cL ?_ ?_ hL0 hL1 ?_ ?_ ?_
 ·intro i
  have h : ¬ ∃ a, MPred valid e strand rank i 0 a := by
   rintro ⟨a, _, _, l, _⟩
   omega
  by_cases g : ∃ a, MSucc valid e strand rank i 0 a
  ·obtain ⟨a, hp⟩ := g
   rw [hcS2 _ _ _ h hp]
   obtain ⟨v, s, l, m⟩ := hp
   rw [← s]
   exact hfirst a v (fun a' v' s' hlt => by
    have := m a' v' (s'.trans s) (Nat.zero_le _)
    omega)
  ·exact hcS3 _ _ h g
 ·intro i
  by_cases hb : ∃ a, (valid a ∧ strand (e a) = i) ∧ rank (e a) < (C.originalOrder i).length
  ·obtain ⟨m, ⟨vm, sm⟩, lm, hmax⟩ := Q0h
    (fun a' => valid a' ∧ strand (e a') = i) (fun a' => rank (e a')) _ hb
   rw [hcS1 _ _ m ⟨vm, sm, lm, fun a' v' s' l' => hmax a' ⟨v', s'⟩ l'⟩]
   have hl := hlast m vm (fun a' v' s' hlt => by
    obtain ⟨hh, _⟩ := G a' v'
    rw [s', sm] at hh
    have := hmax a' ⟨v', s'.trans sm⟩ hh
    omega)
   rw [hl, sm]
  ·have hall : ∀ a, valid a → strand (e a) = i → False := by
    intro a v s
    obtain ⟨hh, _⟩ := G a v
    rw [s] at hh
    exact hb ⟨a, ⟨v, s⟩, hh⟩
   exact hcS3 _ _ (fun ⟨a, v, s, _⟩ => hall a v s) (fun ⟨a, v, s, _⟩ => hall a v s)
 ·intro i r hr v
  rcases key i r hr with ⟨a, ha, he, f1, f2⟩ | ⟨l1, l2, heq⟩
  ·rw [← he, f1, f2]; exact hpar a ha v
  ·rw [l1, l2, heq]; exact (Q01 _ _ _).2.2
 ·intro i r hr p q hpq
  rcases key i r hr with ⟨a, ha, he, f1, f2⟩ | ⟨l1, l2, heq⟩
  ·rw [← he, f1, f2]; exact hstr a ha p q hpq
  ·rw [l1]
   rintro ⟨_, _, h, _⟩
   exact absurd h (by simp)
 ·obtain ⟨a, ha, hu | hd⟩ := hne
  ·obtain ⟨h, _⟩ := G a ha
   exact ⟨strand (e a), rank (e a) + 1, by omega, by rw [F2 a ha]; exact hu⟩
  ·obtain ⟨h, _⟩ := G a ha
   exact ⟨strand (e a), rank (e a), by omega, by rw [F1 a ha]; exact hd⟩
theorem Q1q {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (strand : ℕ → Fin n) (rank : ℕ → ℕ)
  (hsr : RankFn C strand rank)
  (K : ℕ) (len : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (st : ℕ → Fin n)
  (up dn : ℕ → ℕ → Option (Fin n)) (cL : ℕ → Option (Fin n))
  (hc : ∀ x j, x < K → j < len x → e x j < C.crossings ∧ strand (e x j) = st x)
  (hmono : ∀ x j, x < K → j + 1 < len x → rank (e x j) < rank (e x (j + 1)))
  (hclean : ∀ x y j, x < K → y < K → j < len y → st y = st x →
   rank (e x 0) ≤ rank (e y j) → rank (e y j) ≤ rank (e x (len x - 1)) → y = x)
  (hdn0 : ∀ x, x < K → dn x 0 = some (st x))
  (hup1 : ∀ x, x < K → up x (len x - 1) = some (st x))
  (hlink : ∀ x j, x < K → j + 1 < len x → up x j = dn x (j + 1))
  (hL0 : cL 0 = none) (hL1 : cL C.crossings = none)
  (hLu : ∀ c, c < C.crossings → (∀ x j, x < K → j < len x → e x j ≠ c) →
   cL c = none ∧ cL (c + 1) = none)
  (hpar : ∀ x j, x < K → j < len x → ∀ v : Fin n,
   Even ([cL (e x j), cL (e x j + 1), dn x j, up x j].count (some v)))
  (hstr : ∀ x j, x < K → j < len x → ∀ a b : Fin n, a ≠ b →
   ¬ (dn x j = some a ∧ up x j = some a ∧ cL (e x j) = some b ∧ cL (e x j + 1) = some b))
  (hne : ∃ x j, x < K ∧ j < len x ∧ up x j ≠ some (st x)) :
  Solvable C := by
 have sm : ∀ x j j', x < K → j < j' → j' < len x → rank (e x j) < rank (e x j') := by
  intro x j j' hx hj hj'
  induction j' with
  | zero => omega
  | succ m ih =>
   have := hmono x m hx hj'
   rcases Nat.lt_or_ge j m with h | h
   ·have := ih h (by omega); omega
   ·obtain rfl : j = m := by omega
    exact this
 have hs : ∀ x j, x < K → j < len x → strand (e x j) = st x := fun x j hx hj => (hc x j hx hj).2
 have bd : ∀ x j, x < K → j < len x →
   rank (e x 0) ≤ rank (e x j) ∧ rank (e x j) ≤ rank (e x (len x - 1)) := by
  intro x j hx hj
  constructor
  ·rcases Nat.eq_zero_or_pos j with rfl | h
   ·exact le_rfl
   ·exact (sm x 0 j hx h hj).le
  ·rcases Nat.lt_or_ge j (len x - 1) with h | h
   ·exact (sm x j _ hx h (by omega)).le
   ·obtain rfl : j = len x - 1 := by omega
    exact le_rfl
 refine Q0d C hW strand rank hsr (ι := ℕ × ℕ) (fun a => a.1 < K ∧ a.2 < len a.1)
  (fun a => e a.1 a.2) (fun a => up a.1 a.2) (fun a => dn a.1 a.2) cL
  ?_ ?_ ?_ ?_ ?_ hL0 hL1 ?_ ?_ ?_ ?_
 ·rintro ⟨x, j⟩ ⟨hx, hj⟩
  exact (hc x j hx hj).1
 ·rintro ⟨x, j⟩ ⟨y, j'⟩ ⟨hx, hj⟩ ⟨hy, hj'⟩ h
  dsimp only at h
  have hr := congrArg rank h
  obtain rfl : y = x := hclean x y j' hx hy hj' (by rw [← hs y j' hy hj', ← h, hs x j hx hj])
   (hr ▸ (bd x j hx hj).1) (hr ▸ (bd x j hx hj).2)
  obtain rfl : j = j' := by
   by_contra hne
   rcases Nat.lt_or_gt_of_ne hne with l | l
   ·have := sm y j j' hx l hj'; omega
   ·have := sm y j' j hx l hj; omega
  rfl
 ·rintro ⟨x, j⟩ ⟨hx, hj⟩ hm
  dsimp only at hj hm ⊢
  obtain rfl : j = 0 := by
   by_contra h
   exact hm (x, j - 1) ⟨hx, by show j - 1 < len x; omega⟩ (by dsimp only; rw [hs x _ hx (by omega), hs x j hx hj])
    (sm x (j - 1) j hx (by omega) hj)
  rw [hs x 0 hx hj]
  exact hdn0 x hx
 ·rintro ⟨x, j⟩ ⟨hx, hj⟩ hm
  dsimp only at hj hm ⊢
  obtain rfl : j = len x - 1 := by
   by_contra h
   exact hm (x, j + 1) ⟨hx, by show j + 1 < len x; omega⟩ (by dsimp only; rw [hs x _ hx (by omega), hs x j hx hj])
    (sm x j (j + 1) hx (by omega) (by omega))
  rw [hs x _ hx hj]
  exact hup1 x hx
 ·rintro ⟨x, j⟩ ⟨y, j'⟩ ⟨hx, hj⟩ ⟨hy, hj'⟩ hst hlt hbet
  dsimp only at hj hj' hst hlt hbet ⊢
  have hst' : st y = st x := by rw [← hs y j' hy hj', ← hs x j hx hj]; exact hst
  have bx := bd x j hx hj
  have by' := bd y j' hy hj'
  by_cases hA : j + 1 < len x
  ·have b1 := hbet (x, j + 1) ⟨hx, hA⟩ (by dsimp only; rw [hs x _ hx hA, hs x j hx hj])
   dsimp only at b1
   have := hmono x j hx hA
   have := bd x (j + 1) hx hA
   obtain rfl : y = x := hclean x y j' hx hy hj' hst' (by omega) (by omega)
   obtain rfl : j' = j + 1 := by
    by_contra hne
    rcases Nat.lt_trichotomy j' j with l | rfl | l
    ·have := sm y j' j hx l hj; omega
    ·omega
    ·have := sm y (j + 1) j' hx (by omega) hj'; omega
   exact hlink y j hx hA
  ·obtain rfl : j = len x - 1 := by omega
   rw [hup1 x hx]
   obtain rfl : j' = 0 := by
    by_contra h
    have b1 := hbet (y, j' - 1) ⟨hy, by show j' - 1 < len y; omega⟩ (by dsimp only; rw [hs y _ hy (by omega), hs x _ hx hj]; exact hst')
    dsimp only at b1
    have := sm y (j' - 1) j' hy (by omega) hj'
    have := bd y (j' - 1) hy (by omega)
    obtain rfl : x = y := hclean y x _ hy hx hj hst'.symm (by omega) (by omega)
    omega
   rw [hdn0 y hy, hst']
 ·intro c hc' hno
  exact hLu c hc' fun x j hx hj => hno (x, j) ⟨hx, hj⟩
 ·rintro ⟨x, j⟩ ⟨hx, hj⟩ v
  exact hpar x j hx hj v
 ·rintro ⟨x, j⟩ ⟨hx, hj⟩ p q hpq
  exact hstr x j hx hj p q hpq
 ·obtain ⟨x, j, hx, hj, hu⟩ := hne
  exact ⟨(x, j), ⟨hx, hj⟩, Or.inl (by dsimp only; rw [hs x j hx hj]; exact hu)⟩
def gI (T : ℕ) (d : ℕ → Bool) (x j : ℕ) : ℕ :=
  if x = 0 then (if d 0 = true then j / 2 else (2 * T - 1 - j) / 2)
  else (if d x = true then j else T - 1 - j)
def gX (T : ℕ) (d : ℕ → Bool) (x j : ℕ) : ℕ :=
  if x = 0 then
    (if d 0 = true then (if j % 2 = 0 then 0 else T) else (if j % 2 = 0 then T else 0))
  else x
def gLen (T x : ℕ) : ℕ := if x = 0 then 2 * T else T
def gE (a : ℕ → ℕ) (T : ℕ) (d : ℕ → Bool) (x j : ℕ) : ℕ := a (gI T d x j) + gX T d x j
def gF {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i x : ℕ) : Option (Fin n) :=
  if x = 0 then none else some (u ((x + T - 1 - i) % T))
def gB {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i x : ℕ) : Option (Fin n) :=
  if x = T then none else some (u ((x + T - i) % T))
def gUp {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) : Option (Fin n) :=
  if d x = true then gF T u (gI T d x j) (gX T d x j) else gB T u (gI T d x j) (gX T d x j)
def gDn {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) : Option (Fin n) :=
  if d x = true then gB T u (gI T d x j) (gX T d x j) else gF T u (gI T d x j) (gX T d x j)
theorem Qz (T : ℕ) (d : ℕ → Bool) (j : ℕ) (hd : d 0 = true) : gI T d 0 j = j / 2 := by
 simp [gI, hd]
theorem Qy (T : ℕ) (d : ℕ → Bool) (j : ℕ) (hd : d 0 = false) :
  gI T d 0 j = (2 * T - 1 - j) / 2 := by
 simp [gI, hd]
theorem Qt (T : ℕ) (d : ℕ → Bool) (j : ℕ) (hd : d 0 = true) :
  gX T d 0 j = if j % 2 = 0 then 0 else T := by
 simp [gX, hd]
theorem Qs (T : ℕ) (d : ℕ → Bool) (j : ℕ) (hd : d 0 = false) :
  gX T d 0 j = if j % 2 = 0 then T else 0 := by
 simp [gX, hd]
theorem Q0k (T : ℕ) (d : ℕ → Bool) (x j : ℕ) (h0 : x ≠ 0) (hd : d x = true) :
  gI T d x j = j := by
 simp [gI, hd, h0]
theorem Q0j (T : ℕ) (d : ℕ → Bool) (x j : ℕ) (h0 : x ≠ 0) (hd : d x = false) :
  gI T d x j = T - 1 - j := by
 simp [gI, hd, h0]
theorem Q0u (T : ℕ) (d : ℕ → Bool) (x j : ℕ) (h0 : x ≠ 0) : gX T d x j = x := by
 simp [gX, h0]
theorem Qo (T : ℕ) : gLen T 0 = 2 * T := by simp [gLen]
theorem Q17 (T x : ℕ) (h0 : x ≠ 0) : gLen T x = T := by simp [gLen, h0]
theorem Q3h (a : ℕ → ℕ) (T : ℕ) (d : ℕ → Bool) (x j i z : ℕ) (h1 : gI T d x j = i)
  (h2 : gX T d x j = z) : gE a T d x j = a i + z := by
 subst h1; subst h2; rfl
theorem Q3j {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) (hd : d x = true) :
 gUp T u d x j = gF T u (gI T d x j) (gX T d x j) := by simp [gUp, hd]
theorem Q3i {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) (hd : d x = false) :
 gUp T u d x j = gB T u (gI T d x j) (gX T d x j) := by simp [gUp, hd]
theorem Q3g {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) (hd : d x = true) :
 gDn T u d x j = gB T u (gI T d x j) (gX T d x j) := by simp [gDn, hd]
theorem Q3f {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (x j : ℕ) (hd : d x = false) :
 gDn T u d x j = gF T u (gI T d x j) (gX T d x j) := by simp [gDn, hd]
theorem Q5d {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i x m : ℕ) (hx : x ≠ 0)
  (h : x + T - 1 - i = m ∨ x + T - 1 - i = m + T) (hm : m < T) :
  gF T u i x = some (u m) := by
 unfold gF
 rw [if_neg hx]
 congr 2
 rcases h with h | h
 ·rw [h, Nat.mod_eq_of_lt hm]
 ·rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
theorem Q5c {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i x m : ℕ) (hx : x ≠ T)
  (h : x + T - i = m ∨ x + T - i = m + T) (hm : m < T) :
  gB T u i x = some (u m) := by
 unfold gB
 rw [if_neg hx]
 congr 2
 rcases h with h | h
 ·rw [h, Nat.mod_eq_of_lt hm]
 ·rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
theorem gFB {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i x i' x' : ℕ) (hx : x ≠ 0) (hx' : x' ≠ T)
  (h : x + T - 1 - i = x' + T - i' ∨ x + T - 1 - i = x' + T - i' + T ∨
   x + T - 1 - i + T = x' + T - i') :
  gF T u i x = gB T u i' x' := by
 unfold gF gB
 rw [if_neg hx, if_neg hx']
 congr 2
 rcases h with h | h | h
 ·rw [h]
 ·rw [h, Nat.add_mod_right]
 ·rw [← h, Nat.add_mod_right]
theorem Q3v {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i : ℕ) : gF T u i 0 = none := by simp [gF]
theorem gB_T {n : ℕ} (T : ℕ) (u : ℕ → Fin n) (i : ℕ) : gB T u i T = none := by simp [gB]
theorem Q4a (T : ℕ) (d : ℕ → Bool) (x j : ℕ) (hx : x < T) (hj : j < gLen T x) :
  gI T d x j < T ∧ gX T d x j ≤ T ∧ (gX T d x j = x ∨ (x = 0 ∧ gX T d x j = T)) := by
 unfold gI gX
 unfold gLen at hj
 split_ifs at * <;> omega
theorem Q63 (a : ℕ → ℕ) (T : ℕ) (d : ℕ → Bool) (i z : ℕ) (hi : i < T) (hz : z ≤ T) :
    ∃ x j, x < T ∧ j < gLen T x ∧ gE a T d x j = a i + z := by
  by_cases h0 : z = 0
  · subst h0
    cases hd : d 0
    · exact ⟨0, 2 * T - 1 - 2 * i, by omega, by rw [Qo]; omega,
        Q3h _ _ _ _ _ _ _ (by rw [Qy _ _ _ hd]; omega)
          (by rw [Qs _ _ _ hd]; split_ifs <;> omega)⟩
    · exact ⟨0, 2 * i, by omega, by rw [Qo]; omega,
        Q3h _ _ _ _ _ _ _ (by rw [Qz _ _ _ hd]; omega)
          (by rw [Qt _ _ _ hd]; split_ifs <;> omega)⟩
  by_cases h1 : z = T
  · subst h1
    cases hd : d 0
    · exact ⟨0, 2 * z - 2 - 2 * i, by omega, by rw [Qo]; omega,
        Q3h _ _ _ _ _ _ _ (by rw [Qy _ _ _ hd]; omega)
          (by rw [Qs _ _ _ hd]; split_ifs <;> omega)⟩
    · exact ⟨0, 2 * i + 1, by omega, by rw [Qo]; omega,
        Q3h _ _ _ _ _ _ _ (by rw [Qz _ _ _ hd]; omega)
          (by rw [Qt _ _ _ hd]; split_ifs <;> omega)⟩
  cases hd : d z
  · exact ⟨z, T - 1 - i, by omega, by rw [Q17 _ _ h0]; omega,
      Q3h _ _ _ _ _ _ _ (by rw [Q0j _ _ _ _ h0 hd]; omega) (Q0u _ _ _ _ h0)⟩
  · exact ⟨z, i, by omega, by rw [Q17 _ _ h0]; omega,
      Q3h _ _ _ _ _ _ _ (Q0k _ _ _ _ h0 hd) (Q0u _ _ _ _ h0)⟩
theorem Q1r {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
    (strand : ℕ → Fin n) (rank : ℕ → ℕ)
    (hsr : RankFn C strand rank)
    (T : ℕ) (hT : 0 < T) (a : ℕ → ℕ) (u : ℕ → Fin n) (d : ℕ → Bool)
    (ha : ∀ i, i < T → a i + T < C.crossings)
    (hinj : ∀ i i' x x', i < T → i' < T → x ≤ T → x' ≤ T → a i + x = a i' + x' →
      i = i' ∧ x = x')
    (hu : ∀ i x, i < T → x ≤ T → strand (a i + x) = u x) (hu0 : u 0 = u T)
    (hint : ∀ x i, 0 < x → x < T → i + 1 < T →
      if d x then rank (a i + x) < rank (a (i + 1) + x)
      else rank (a (i + 1) + x) < rank (a i + x))
    (hg : ∀ i, i < T →
      if d 0 then rank (a i) < rank (a i + T) else rank (a i + T) < rank (a i))
    (hg' : ∀ i, i + 1 < T →
      if d 0 then rank (a i + T) < rank (a (i + 1)) else rank (a (i + 1)) < rank (a i + T))
    (hclean : ∀ x j y, 0 < x → x < T → j < T → y ≤ T → u y = u x →
      min (rank (a 0 + x)) (rank (a (T - 1) + x)) ≤ rank (a j + y) →
      rank (a j + y) ≤ max (rank (a 0 + x)) (rank (a (T - 1) + x)) → y = x)
    (hcleang : ∀ j y, j < T → y ≤ T → u y = u 0 →
      min (rank (a 0)) (rank (a (T - 1) + T)) ≤ rank (a j + y) →
      rank (a j + y) ≤ max (rank (a 0)) (rank (a (T - 1) + T)) → y = 0 ∨ y = T) :
    Solvable C := by
  unfold Solvable
  have hux : ∀ x j, x < T → j < gLen T x → u (gX T d x j) = u x := by
    intro x j hx hj
    rcases (Q4a T d x j hx hj).2.2 with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h2, h1]; exact hu0.symm
  obtain ⟨cL, hc1, hc2⟩ : ∃ cL : ℕ → Option (Fin n),
      (∀ j y, j < T → y < T → cL (a j + y + 1) = some (u ((y + T - j) % T))) ∧
      (∀ c, (∀ j y, j < T → y < T → c ≠ a j + y + 1) → cL c = none) := by
    classical
    refine ⟨fun k => if h : ∃ p : ℕ × ℕ, p.1 < T ∧ p.2 < T ∧ k = a p.1 + p.2 + 1 then
      some (u ((h.choose.2 + T - h.choose.1) % T)) else none, ?_, ?_⟩
    · intro j y hj hy
      have h : ∃ p : ℕ × ℕ, p.1 < T ∧ p.2 < T ∧ a j + y + 1 = a p.1 + p.2 + 1 :=
        ⟨(j, y), hj, hy, rfl⟩
      dsimp only
      rw [dif_pos h]
      obtain ⟨q1, q2, q3⟩ := h.choose_spec
      obtain ⟨e1, e2⟩ := hinj j h.choose.1 y h.choose.2 hj q1 (by omega) (by omega) (by omega)
      rw [← e1, ← e2]
    · intro c hc
      dsimp only
      rw [dif_neg]
      rintro ⟨p, p1, p2, p3⟩
      exact hc p.1 p.2 p1 p2 p3
  have hcLf : ∀ i x, i < T → x ≤ T → cL (a i + x) = gF T u i x := by
    intro i x hi hx
    unfold gF
    split_ifs with h0
    · apply hc2
      intro j y hj hy heq
      have := hinj i j x (y + 1) hi hj hx (by omega) (by omega)
      omega
    · have := hc1 i (x - 1) hi (by omega)
      rw [show a i + (x - 1) + 1 = a i + x by omega] at this
      rw [this, show x - 1 + T - i = x + T - 1 - i by omega]
  have hcLb : ∀ i x, i < T → x ≤ T → cL (a i + x + 1) = gB T u i x := by
    intro i x hi hx
    unfold gB
    split_ifs with h0
    · apply hc2
      intro j y hj hy heq
      have := hinj i j x y hi hj hx (by omega) (by omega)
      omega
    · exact hc1 i x hi (by omega)
  have hint2 : ∀ x i i', 0 < x → x < T → i + 1 < T → i' = i + 1 →
      if d x = true then rank (a i + x) < rank (a i' + x)
      else rank (a i' + x) < rank (a i + x) := by
    intro x i i' h1 h2 h3 h4
    subst h4
    exact hint x i h1 h2 h3
  have hgg : ∀ i i' z z', (i < T ∧ i' = i ∧ z = 0 ∧ z' = T) ∨ (i + 1 < T ∧ i' = i + 1 ∧ z = T ∧ z' = 0) →
      if d 0 = true then rank (a i + z) < rank (a i' + z')
      else rank (a i' + z') < rank (a i + z) := by
    rintro i i' z z' (⟨h1, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩)
    exacts [hg _ h1, hg' _ h1]
  refine Q1q C hW strand rank hsr T (gLen T) (gE a T d) u (gUp T u d) (gDn T u d) cL
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x j hx hj
    obtain ⟨p1, p2, _⟩ := Q4a T d x j hx hj
    have := ha _ p1
    refine ⟨by unfold gE; omega, ?_⟩
    unfold gE
    rw [hu _ _ p1 p2]
    exact hux x j hx hj
  · intro x j hx hj
    unfold gE
    by_cases h0 : x = 0
    · subst h0
      rw [Qo] at hj
      cases hd : d 0
      · simpa [hd] using hgg (gI T d 0 (j + 1)) (gI T d 0 j) (gX T d 0 (j + 1)) (gX T d 0 j)
          (by simp only [Qy _ _ _ hd, Qs _ _ _ hd]; split_ifs <;> omega)
      · simpa [hd] using hgg (gI T d 0 j) (gI T d 0 (j + 1)) (gX T d 0 j) (gX T d 0 (j + 1))
          (by simp only [Qz _ _ _ hd, Qt _ _ _ hd]; split_ifs <;> omega)
    · rw [Q17 _ _ h0] at hj
      simp only [Q0u _ _ _ _ h0]
      cases hd : d x
      · simpa [hd] using hint2 x (gI T d x (j + 1)) (gI T d x j) (by omega) hx
          (by simp only [Q0j _ _ _ _ h0 hd]; omega) (by simp only [Q0j _ _ _ _ h0 hd]; omega)
      · simpa [hd] using hint2 x (gI T d x j) (gI T d x (j + 1)) (by omega) hx
          (by simp only [Q0k _ _ _ _ h0 hd]; omega) (by simp only [Q0k _ _ _ _ h0 hd])
  · intro x y j hx hy hj huy h1 h2
    obtain ⟨p1, p2, p3⟩ := Q4a T d y j hy hj
    have hs : u (gX T d y j) = u x := (hux y j hy hj).trans huy
    by_cases h0 : x = 0
    · subst h0
      have ea : (gE a T d 0 0 = a 0 ∧ gE a T d 0 (gLen T 0 - 1) = a (T - 1) + T) ∨
          (gE a T d 0 0 = a (T - 1) + T ∧ gE a T d 0 (gLen T 0 - 1) = a 0) := by
        simp only [gE, gI, gX, gLen]
        have e : (2 * T - 1) / 2 = T - 1 := by omega
        have e2 : (2 * T - 1) % 2 = 1 := by omega
        cases hd : d 0 <;> simp [hd, e, e2]
      rcases ea with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2 <;> unfold gE at h1 h2 <;>
        (have := hcleang _ _ p1 p2 hs (by omega) (by omega); rcases p3 with p | ⟨p, _⟩ <;> omega)
    · have ea : (gE a T d x 0 = a 0 + x ∧ gE a T d x (gLen T x - 1) = a (T - 1) + x) ∨
          (gE a T d x 0 = a (T - 1) + x ∧ gE a T d x (gLen T x - 1) = a 0 + x) := by
        simp only [gE, gI, gX, gLen, if_neg h0]
        cases hd : d x <;> simp [hd]
      rcases ea with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2 <;> unfold gE at h1 h2 <;>
        (have := hclean x (gI T d y j) (gX T d y j) (by omega) hx p1 p2 hs (by omega) (by omega)
         rcases p3 with p | ⟨p, q⟩ <;> omega)
  · intro x hx
    by_cases h0 : x = 0
    · subst h0
      cases hd : d 0
      · rw [Q3f _ _ _ _ _ hd, Qy _ _ _ hd, Qs _ _ _ hd,
          if_pos (show 0 % 2 = 0 from rfl)]
        exact Q5d _ _ _ _ _ (by omega) (by omega) hT
      · rw [Q3g _ _ _ _ _ hd, Qz _ _ _ hd, Qt _ _ _ hd,
          if_pos (show 0 % 2 = 0 from rfl)]
        exact Q5c _ _ _ _ _ (by omega) (by omega) hT
    · cases hd : d x
      · rw [Q3f _ _ _ _ _ hd, Q0j _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact Q5d _ _ _ _ _ h0 (by omega) hx
      · rw [Q3g _ _ _ _ _ hd, Q0k _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact Q5c _ _ _ _ _ (by omega) (by omega) hx
  · intro x hx
    by_cases h0 : x = 0
    · subst h0
      rw [Qo]
      cases hd : d 0
      · rw [Q3i _ _ _ _ _ hd, Qy _ _ _ hd, Qs _ _ _ hd,
          if_neg (show ¬ (2 * T - 1) % 2 = 0 by omega)]
        exact Q5c _ _ _ _ _ (by omega) (by omega) hT
      · rw [Q3j _ _ _ _ _ hd, Qz _ _ _ hd, Qt _ _ _ hd,
          if_neg (show ¬ (2 * T - 1) % 2 = 0 by omega)]
        exact Q5d _ _ _ _ _ (by omega) (by omega) hT
    · rw [Q17 _ _ h0]
      cases hd : d x
      · rw [Q3i _ _ _ _ _ hd, Q0j _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact Q5c _ _ _ _ _ (by omega) (by omega) hx
      · rw [Q3j _ _ _ _ _ hd, Q0k _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact Q5d _ _ _ _ _ h0 (by omega) hx
  · intro x j hx hj
    by_cases h0 : x = 0
    · subst h0
      rw [Qo] at hj
      cases hd : d 0
      · rw [Q3i _ _ _ _ _ hd, Q3f _ _ _ _ _ hd]
        simp only [Qy _ _ _ hd, Qs _ _ _ hd]
        by_cases hp : j % 2 = 0
        · rw [if_pos hp, if_neg (show ¬ (j + 1) % 2 = 0 by omega), gB_T, Q3v]
        · rw [if_neg hp, if_pos (show (j + 1) % 2 = 0 by omega)]
          exact (gFB _ _ _ _ _ _ (by omega) (by omega) (by omega)).symm
      · rw [Q3j _ _ _ _ _ hd, Q3g _ _ _ _ _ hd]
        simp only [Qz _ _ _ hd, Qt _ _ _ hd]
        by_cases hp : j % 2 = 0
        · rw [if_pos hp, if_neg (show ¬ (j + 1) % 2 = 0 by omega), Q3v, gB_T]
        · rw [if_neg hp, if_pos (show (j + 1) % 2 = 0 by omega)]
          exact gFB _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · rw [Q17 _ _ h0] at hj
      cases hd : d x
      · rw [Q3i _ _ _ _ _ hd, Q3f _ _ _ _ _ hd]
        simp only [Q0j _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact (gFB _ _ _ _ _ _ h0 (by omega) (by omega)).symm
      · rw [Q3j _ _ _ _ _ hd, Q3g _ _ _ _ _ hd]
        simp only [Q0k _ _ _ _ h0 hd, Q0u _ _ _ _ h0]
        exact gFB _ _ _ _ _ _ h0 (by omega) (by omega)
  · exact hc2 0 (fun j y _ _ h => by omega)
  · exact hc2 _ (fun j y hj hy h => by have := ha j hj; omega)
  · intro c hc hun
    constructor
    · apply hc2
      intro j y hj hy heq
      obtain ⟨x, j', hx, hj', he⟩ := Q63 a T d j (y + 1) hj (by omega)
      exact hun x j' hx hj' (by rw [he]; omega)
    · apply hc2
      intro j y hj hy heq
      obtain ⟨x, j', hx, hj', he⟩ := Q63 a T d j y hj (by omega)
      exact hun x j' hx hj' (by rw [he]; omega)
  · intro x j hx hj v
    obtain ⟨p1, p2, _⟩ := Q4a T d x j hx hj
    unfold gE
    rw [hcLf _ _ p1 p2, hcLb _ _ p1 p2]
    cases hd : d x
    · rw [Q3f _ _ _ _ _ hd, Q3i _ _ _ _ _ hd]
      exact (Q01 _ _ _).2.1
    · rw [Q3g _ _ _ _ _ hd, Q3j _ _ _ _ _ hd]
      exact (Q01 _ _ _).1
  · intro x j hx hj a' b' hab
    obtain ⟨p1, p2, _⟩ := Q4a T d x j hx hj
    unfold gE
    rw [hcLf _ _ p1 p2, hcLb _ _ p1 p2]
    rintro ⟨h1, h2, h3, h4⟩
    cases hd : d x
    · rw [Q3f _ _ _ _ _ hd] at h1
      exact hab (Option.some.inj (h1.symm.trans h3))
    · rw [Q3g _ _ _ _ _ hd] at h1
      exact hab (Option.some.inj (h1.symm.trans h4))
  · refine ⟨0, 0, hT, by rw [Qo]; omega, ?_⟩
    cases hd : d 0
    · rw [Q3i _ _ _ _ _ hd, Qs _ _ _ hd, if_pos (show 0 % 2 = 0 from rfl), gB_T]
      simp
    · rw [Q3j _ _ _ _ _ hd, Qt _ _ _ hd, if_pos (show 0 % 2 = 0 from rfl), Q3v]
      simp
def M (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => K * M K L + 1
lemma Q6u {κ : Type*} [Fintype κ] [DecidableEq κ] (L : ℕ) :
  ∀ (c : ℕ → ℕ → κ) (S : Finset ℕ), M (Fintype.card κ) L ≤ S.card →
  ∃ (x : ℕ → ℕ) (γ : ℕ → κ), (∀ i j, i < j → j < L → x i < x j) ∧ (∀ i, i < L → x i ∈ S) ∧
   ∀ i j, i < j → j < L → c (x i) (x j) = γ i := by
 induction L with
 | zero =>
  intro c S _
  exact ⟨fun _ => 0, fun _ => c 0 0, by omega, by omega, by omega⟩
 | succ L ih =>
  intro c S hS
  have hne : S.Nonempty := by
   rw [← Finset.card_pos]; simp only [M] at hS; omega
  set x0 := S.min' hne with hx0
  have hcard : (S.erase x0).card = S.card - 1 := Finset.card_erase_of_mem (S.min'_mem hne)
  have hK : (Finset.univ : Finset κ).Nonempty := ⟨c 0 0, Finset.mem_univ _⟩
  obtain ⟨γ, -, hγ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
   (s := S.erase x0) (t := Finset.univ) (f := fun y => c x0 y) (n := M (Fintype.card κ) L)
   (fun _ _ => Finset.mem_univ _) hK (by
    rw [Finset.card_univ, hcard]; simp only [M] at hS; omega)
  obtain ⟨x, g, h1, h2, h3⟩ := ih c _ hγ
  refine ⟨fun i => match i with | 0 => x0 | i+1 => x i,
   fun i => match i with | 0 => γ | i+1 => g i, ?_, ?_, ?_⟩
  ·intro i j hij hj
   match i, j, hij, hj with
   | 0, j+1, _, hj' =>
    have := h2 j (by omega)
    simp only [Finset.mem_filter, Finset.mem_erase] at this
    exact lt_of_le_of_ne (S.min'_le _ this.1.2) (Ne.symm this.1.1)
   | i+1, j+1, hij', hj' => exact h1 i j (by omega) (by omega)
  ·intro i hi
   match i, hi with
   | 0, _ => exact S.min'_mem hne
   | i+1, hi' =>
    have := h2 i (by omega)
    simp only [Finset.mem_filter, Finset.mem_erase] at this
    exact this.1.2
  ·intro i j hij hj
   match i, j, hij, hj with
   | 0, j+1, _, hj' =>
    have := h2 j (by omega)
    simp only [Finset.mem_filter] at this
    exact this.2
   | i+1, j+1, hij', hj' => exact h3 i j (by omega) (by omega)
lemma pick {κ : Type*} [Fintype κ] [DecidableEq κ] (t : ℕ) (g : ℕ → κ) (L : ℕ)
  (hL : Fintype.card κ * t < L) :
  ∃ (k : κ) (i : ℕ → ℕ), (∀ a b, a < b → b < t → i a < i b) ∧ (∀ a, a < t → i a < L) ∧
   ∀ a, a < t → g (i a) = k := by
 obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (s := Finset.range L) (t := Finset.univ) (f := g) (n := t)
  (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_univ, Finset.card_range]; exact hL)
 set F := Finset.filter (fun x => g x = k) (Finset.range L) with hF
 refine ⟨k, fun m => if h : m < F.card then (F.orderEmbOfFin rfl ⟨m, h⟩) else 0, ?_, ?_, ?_⟩
 ·intro a b hab hb
  have ha' : a < F.card := by omega
  have hb' : b < F.card := by omega
  simp only [ha', hb', dite_true]
  exact (F.orderEmbOfFin rfl).strictMono (show (⟨a, ha'⟩ : Fin F.card) < ⟨b, hb'⟩ from hab)
 ·intro a ha
  have ha' : a < F.card := by omega
  simp only [ha', dite_true]
  have := F.orderEmbOfFin_mem rfl ⟨a, ha'⟩
  simp only [hF, Finset.mem_filter, Finset.mem_range] at this
  exact this.1
 ·intro a ha
  have ha' : a < F.card := by omega
  simp only [ha', dite_true]
  have := F.orderEmbOfFin_mem rfl ⟨a, ha'⟩
  simp only [hF, Finset.mem_filter, Finset.mem_range] at this
  exact this.2
theorem Qr {κ : Type*} [Finite κ] (t : ℕ) : ∃ N : ℕ, ∀ c : ℕ → ℕ → κ,
  ∃ f : ℕ → ℕ, (∀ i j, i < j → j < t → f i < f j) ∧ (∀ i, i < t → f i < N) ∧
   ∃ k : κ, ∀ i j, i < j → j < t → c (f i) (f j) = k := by
 classical
 cases nonempty_fintype κ
 refine ⟨M (Fintype.card κ) (Fintype.card κ * t + 1), fun c => ?_⟩
 obtain ⟨x, γ, h1, h2, h3⟩ := Q6u (Fintype.card κ * t + 1) c
  (Finset.range (M (Fintype.card κ) (Fintype.card κ * t + 1))) (by simp)
 obtain ⟨k, i, hi1, hi2, hi3⟩ := pick t γ (Fintype.card κ * t + 1) (by omega)
 refine ⟨fun m => x (i m), ?_, ?_, k, ?_⟩
 ·intro a b hab hb
  exact h1 _ _ (hi1 a b hab hb) (hi2 b hb)
 ·intro a ha
  have := h2 _ (hi2 a ha)
  simpa using this
 ·intro a b hab hb
  rw [h3 _ _ (hi1 a b hab hb) (hi2 b hb)]
  exact hi3 a (by omega)
def Gadget {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ) : Prop :=
  ∃ (T : ℕ) (a : ℕ → ℕ) (u : ℕ → Fin n) (d : ℕ → Bool), 0 < T ∧
    (∀ i, i < T → a i + T < C.crossings) ∧
    (∀ i i' x x', i < T → i' < T → x ≤ T → x' ≤ T → a i + x = a i' + x' →
      i = i' ∧ x = x') ∧
    (∀ i x, i < T → x ≤ T → strand (a i + x) = u x) ∧ u 0 = u T ∧
    (∀ x i, 0 < x → x < T → i + 1 < T →
      if d x then rank (a i + x) < rank (a (i + 1) + x)
      else rank (a (i + 1) + x) < rank (a i + x)) ∧
    (∀ i, i < T →
      if d 0 then rank (a i) < rank (a i + T) else rank (a i + T) < rank (a i)) ∧
    (∀ i, i + 1 < T →
      if d 0 then rank (a i + T) < rank (a (i + 1)) else rank (a (i + 1)) < rank (a i + T)) ∧
    (∀ x j y, 0 < x → x < T → j < T → y ≤ T → u y = u x →
      min (rank (a 0 + x)) (rank (a (T - 1) + x)) ≤ rank (a j + y) →
      rank (a j + y) ≤ max (rank (a 0 + x)) (rank (a (T - 1) + x)) → y = x) ∧
    (∀ j y, j < T → y ≤ T → u y = u 0 →
      min (rank (a 0)) (rank (a (T - 1) + T)) ≤ rank (a j + y) →
      rank (a j + y) ≤ max (rank (a 0)) (rank (a (T - 1) + T)) → y = 0 ∨ y = T)
def Grid {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ) (w t : ℕ) : Prop :=
  ∃ (b : ℕ → ℕ) (u : ℕ → Fin n) (d : ℕ → Bool),
    (∀ i, i < t → b i + w ≤ C.crossings) ∧
    (∀ i, i + 1 < t → b i + w ≤ b (i + 1)) ∧
    (∀ i x, i < t → x < w → strand (b i + x) = u x) ∧
    (∀ x i j, x < w → i < j → j < t →
      if d x then rank (b i + x) < rank (b j + x) else rank (b j + x) < rank (b i + x)) ∧
    (∀ x y, x < w → y < w → x ≠ y → u x = u y →
      (∀ i j, i < t → j < t → rank (b i + x) < rank (b j + y)) ∨
      (∀ i j, i < t → j < t → rank (b j + y) < rank (b i + x)))
theorem Q35 {n : ℕ} (C : Configuration n) (hW : C.WellFormed) (hn : 0 < n) :
  ∃ (strand : ℕ → Fin n) (rank : ℕ → ℕ), RankFn C strand rank := by
 have hx : ∀ c : Fin C.crossings, ∃ (i : Fin n) (r : ℕ) (h : r < (C.originalOrder i).length),
   (C.originalOrder i)[r] = c := by
  intro c
  obtain ⟨i, hi⟩ := (hW.2 c).exists
  obtain ⟨r, h, e⟩ := List.mem_iff_getElem.1 hi
  exact ⟨i, r, h, e⟩
 choose s r h e using hx
 refine ⟨fun c => if hc : c < C.crossings then s ⟨c, hc⟩ else ⟨0, hn⟩,
  fun c => if hc : c < C.crossings then r ⟨c, hc⟩ else 0, ?_⟩
 intro c hc
 have key : ∀ (s' : Fin n) (r' : ℕ), s' = s ⟨c, hc⟩ → r' = r ⟨c, hc⟩ →
   ∃ h : r' < (C.originalOrder s').length, ((C.originalOrder s')[r']).val = c := by
  intro s' r' hs hr
  subst hs hr
  exact ⟨h _, by rw [e]⟩
 exact key (if hc : c < C.crossings then s ⟨c, hc⟩ else ⟨0, hn⟩)
  (if hc : c < C.crossings then r ⟨c, hc⟩ else 0) (dif_pos hc) (dif_pos hc)
theorem Q1s {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (strand : ℕ → Fin n) (rank : ℕ → ℕ) (hsr : RankFn C strand rank)
  (hG : Gadget C strand rank) : Solvable C := by
 obtain ⟨T, a, u, d, hT, ha, hinj, hu, hu0, hint, hg, hg', hclean, hcleang⟩ := hG
 exact Q1r C hW strand rank hsr T hT a u d ha hinj hu hu0 hint hg hg'
  hclean hcleang
theorem Q5n {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ)
  (w t t' : ℕ) (h : t ≤ t') (hG : Grid C strand rank w t') : Grid C strand rank w t := by
 obtain ⟨b, u, d, h1, h2, h3, h4, h5⟩ := hG
 refine ⟨b, u, d, fun i hi => h1 i (by omega), fun i hi => h2 i (by omega),
  fun i x hi hx => h3 i x (by omega) hx, fun x i j hx hij hj => h4 x i j hx hij (by omega),
  fun x y hx hy hxy hu => ?_⟩
 rcases h5 x y hx hy hxy hu with h' | h'
 ·exact Or.inl fun i j hi hj => h' i j (by omega) (by omega)
 ·exact Or.inr fun i j hi hj => h' i j (by omega) (by omega)
theorem Qc {P : Prop} [Decidable P] {X Y : Prop} (h1 : P → X) (h2 : ¬ P → Y) :
  if decide P = true then X else Y := by
 by_cases h : P
 ·rw [if_pos (decide_eq_true h)]; exact h1 h
 ·rw [if_neg (fun hd => h (of_decide_eq_true hd))]; exact h2 h
structure Hom {α : Type} (R : ℕ → ℕ → ℕ) (U : ℕ → α) (A B B' : ℕ → ℕ → Prop) (w t : ℕ) :
    Prop where
  ht : 3 ≤ t
  hA : ∀ i x y, i < t → x < w → y < w → (R i x < R i y ↔ A x y)
  hB : ∀ i j x y, i < j → j < t → x < w → y < w → (R i x < R j y ↔ B x y)
  hB' : ∀ i j x y, i < j → j < t → x < w → y < w → (R j x < R i y ↔ B' x y)
  hne : ∀ i j x y, i < t → j < t → x < w → y < w → U x = U y → (i ≠ j ∨ x ≠ y) →
    R i x ≠ R j y
def Paired (B B' : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  (B x x ∧ B x y ∧ B y x ∧ B y y) ∨ (B' x x ∧ B' x y ∧ B' y x ∧ B' y y)
def PairAt {α : Type} (U : ℕ → α) (B B' : ℕ → ℕ → Prop) (w T : ℕ) : Prop :=
  0 < T ∧ ∃ p, p + T < w ∧ U p = U (p + T) ∧ Paired B B' p (p + T)
def RGadget {α : Type} (R : ℕ → ℕ → ℕ) (U : ℕ → α) (p T : ℕ) : Prop :=
  ∃ d : ℕ → Bool,
    (∀ x i, 0 < x → x < T → i + 1 < T →
      if d x then R i (p + x) < R (i + 1) (p + x) else R (i + 1) (p + x) < R i (p + x)) ∧
    (∀ i, i < T → if d 0 then R i p < R i (p + T) else R i (p + T) < R i p) ∧
    (∀ i, i + 1 < T → if d 0 then R i (p + T) < R (i + 1) p else R (i + 1) p < R i (p + T)) ∧
    (∀ x j y, 0 < x → x < T → j < T → y ≤ T → U (p + y) = U (p + x) →
      min (R 0 (p + x)) (R (T - 1) (p + x)) ≤ R j (p + y) →
      R j (p + y) ≤ max (R 0 (p + x)) (R (T - 1) (p + x)) → y = x) ∧
    (∀ j y, j < T → y ≤ T → U (p + y) = U p →
      min (R 0 p) (R (T - 1) (p + T)) ≤ R j (p + y) →
      R j (p + y) ≤ max (R 0 p) (R (T - 1) (p + T)) → y = 0 ∨ y = T)
section Red
variable {α : Type} {R : ℕ → ℕ → ℕ} {U : ℕ → α} {A B B' : ℕ → ℕ → Prop} {w t : ℕ}
theorem Paired.symm {x y : ℕ} (h : Paired B B' y x) : Paired B B' x y := by
 rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
 ·exact Or.inl ⟨d, c, b, a⟩
 ·exact Or.inr ⟨d, c, b, a⟩
theorem Paired.swap {x y : ℕ} (h : Paired B' B x y) : Paired B B' x y := by
 unfold Paired at *
 exact Or.symm h
theorem Qx {x y : ℕ} (hxy : x < y) (hy : y < w) (hU : U x = U y)
  (hp : Paired B B' x y) : PairAt U B B' w (y - x) := by
 have e : x + (y - x) = y := by omega
 exact ⟨by omega, x, by omega, by rw [e]; exact hU, by rw [e]; exact hp⟩
theorem Hom.rev (H : Hom R U A B B' w t) : Hom (fun i x => R (t - 1 - i) x) U A B' B w t where
 ht := H.ht
 hA := fun i x y hi hx hy => H.hA (t - 1 - i) x y (by omega) hx hy
 hB := fun i j x y hij hj hx hy =>
  H.hB' (t - 1 - j) (t - 1 - i) x y (by omega) (by omega) hx hy
 hB' := fun i j x y hij hj hx hy =>
  H.hB (t - 1 - j) (t - 1 - i) x y (by omega) (by omega) hx hy
 hne := fun i j x y hi hj hx hy hU h =>
  H.hne (t - 1 - i) (t - 1 - j) x y (by omega) (by omega) hx hy hU (by omega)
theorem Hom.sep_aux (H : Hom R U A B B' w t) {x y : ℕ} (hx : x < w) (hy : y < w) (hxy : x ≠ y)
  (hU : U x = U y) (hnp : ¬ Paired B B' x y) (hA : A x y) :
  ∀ i j, i < t → j < t → R i x < R j y := by
 have ht := H.ht
 have h00 := (H.hA 0 x y (by omega) hx hy).2 hA
 have h11 := (H.hA 1 x y (by omega) hx hy).2 hA
 have n1 := H.hne 0 1 x y (by omega) (by omega) hx hy hU (Or.inr hxy)
 have n2 := H.hne 1 0 x y (by omega) (by omega) hx hy hU (Or.inr hxy)
 have b1 := H.hB 0 1 x y (by omega) (by omega) hx hy
 have b2 := H.hB' 0 1 x y (by omega) (by omega) hx hy
 have hBxy : B x y := by
  by_contra hb
  have h1 : ¬ R 0 x < R 1 y := fun h => hb (b1.1 h)
  exact hnp (Or.inr ⟨(H.hB' 0 1 x x (by omega) (by omega) hx hx).1 (by omega),
   (H.hB' 0 1 x y (by omega) (by omega) hx hy).1 (by omega),
   (H.hB' 0 1 y x (by omega) (by omega) hy hx).1 (by omega),
   (H.hB' 0 1 y y (by omega) (by omega) hy hy).1 (by omega)⟩)
 have hB'xy : B' x y := by
  by_contra hb
  have h1 : ¬ R 1 x < R 0 y := fun h => hb (b2.1 h)
  exact hnp (Or.inl ⟨(H.hB 0 1 x x (by omega) (by omega) hx hx).1 (by omega),
   (H.hB 0 1 x y (by omega) (by omega) hx hy).1 (by omega),
   (H.hB 0 1 y x (by omega) (by omega) hy hx).1 (by omega),
   (H.hB 0 1 y y (by omega) (by omega) hy hy).1 (by omega)⟩)
 intro i j hi hj
 rcases lt_trichotomy i j with h | h | h
 ·exact (H.hB i j x y h hj hx hy).2 hBxy
 ·subst h; exact (H.hA i x y hi hx hy).2 hA
 ·exact (H.hB' j i x y h hi hx hy).2 hB'xy
theorem Hom.sep (H : Hom R U A B B' w t) {x y : ℕ} (hx : x < w) (hy : y < w) (hxy : x ≠ y)
  (hU : U x = U y) (hnp : ¬ Paired B B' x y) :
  (∀ i j, i < t → j < t → R i x < R j y) ∨ (∀ i j, i < t → j < t → R j y < R i x) := by
 have ht := H.ht
 by_cases hA : A x y
 ·exact Or.inl (H.sep_aux hx hy hxy hU hnp hA)
 ·have h0 := H.hA 0 x y (by omega) hx hy
  have n0 := H.hne 0 0 x y (by omega) (by omega) hx hy hU (Or.inr hxy)
  have hlt : ¬ R 0 x < R 0 y := fun h => hA (h0.1 h)
  have hA' : A y x := (H.hA 0 y x (by omega) hy hx).1 (by omega)
  exact Or.inr fun i j hi hj =>
   H.sep_aux hy hx (Ne.symm hxy) hU.symm (fun h => hnp h.symm) hA' j i hj hi
theorem Hom.col (H : Hom R U A B B' w t) {x i j : ℕ} (hx : x < w) (hij : i < j) (hj : j < t) :
  (B x x → R i x < R j x) ∧ (¬ B x x → R j x < R i x) := by
 have h := H.hB i j x x hij hj hx hx
 have n := H.hne i j x x (by omega) hj hx hx rfl (Or.inl (by omega))
 refine ⟨h.2, fun hb => ?_⟩
 have : ¬ R i x < R j x := fun h' => hb (h.1 h')
 omega
theorem Hom.clean (H : Hom R U A B B' w t) {p T : ℕ} (hq : p + T < w) (hTt : T ≤ t)
  (hmin : ∀ x y, x ≤ T → y ≤ T → x ≠ y → ¬ (x = 0 ∧ y = T) → ¬ (x = T ∧ y = 0) →
   U (p + x) = U (p + y) → ¬ Paired B B' (p + x) (p + y)) :
  ∀ x j y, 0 < x → x < T → j < T → y ≤ T → U (p + y) = U (p + x) →
   min (R 0 (p + x)) (R (T - 1) (p + x)) ≤ R j (p + y) →
   R j (p + y) ≤ max (R 0 (p + x)) (R (T - 1) (p + x)) → y = x := by
 intro x j y hx0 hxT hj hy hU h1 h2
 by_contra hyx
 rcases H.sep (by omega) (by omega) (by omega) hU
  (hmin y x hy (by omega) hyx (by omega) (by omega) hU) with h | h <;>
  have a := h j 0 (by omega) (by omega) <;> have b := h j (T - 1) (by omega) (by omega) <;> omega
theorem Hom.rgadget_one (H : Hom R U A B B' w t) {p T : ℕ} (hT : 0 < T) (hq : p + T < w)
  (hTt : T ≤ t) (hU : U p = U (p + T))
  (hmin : ∀ x y, x ≤ T → y ≤ T → x ≠ y → ¬ (x = 0 ∧ y = T) → ¬ (x = T ∧ y = 0) →
   U (p + x) = U (p + y) → ¬ Paired B B' (p + x) (p + y))
  (h1 : B p p ∧ B p (p + T) ∧ B (p + T) p ∧ B (p + T) (p + T)) (hA : A p (p + T)) :
  RGadget R U p T := by
 classical
 have ht := H.ht
 refine ⟨fun x => decide (x = 0 ∨ B (p + x) (p + x)), ?_, ?_, ?_, H.clean hq hTt hmin, ?_⟩
 ·intro x i hx0 hxT hi
  have c := H.col (x := p + x) (i := i) (j := i + 1) (by omega) (by omega) (by omega)
  exact Qc (fun h => c.1 (h.resolve_left (by omega)))
   (fun h => c.2 (fun hb => h (Or.inr hb)))
 ·intro i hi
  exact Qc (fun _ => (H.hA i p (p + T) (by omega) (by omega) hq).2 hA)
   (fun h => absurd (Or.inl rfl) h)
 ·intro i hi
  exact Qc
   (fun _ => (H.hB i (i + 1) (p + T) p (by omega) (by omega) hq (by omega)).2 h1.2.2.1)
   (fun h => absurd (Or.inl rfl) h)
 ·intro j y hj hy hUy h3 h4
  by_contra hc
  have hy0 : y ≠ 0 := fun h => hc (Or.inl h)
  have hyT : y ≠ T := fun h => hc (Or.inr h)
  have s0 := H.sep (x := p + y) (y := p) (by omega) (by omega) (by omega) hUy
   (hmin y 0 hy (by omega) hy0 (by omega) (by omega) hUy)
  have sT := H.sep (x := p + y) (y := p + T) (by omega) hq (by omega) (hUy.trans hU)
   (hmin y T hy le_rfl hyT (by omega) (by omega) (hUy.trans hU))
  have c2 := (H.hB 0 (T - 1) p (p + T) (by omega) (by omega) (by omega) hq).2 h1.2.1
  have c3 := (H.hB 0 (T - 1) (p + T) p (by omega) (by omega) hq (by omega)).2 h1.2.2.1
  rcases s0 with s0 | s0 <;> rcases sT with sT | sT <;>
   have := s0 j 0 (by omega) (by omega) <;> have := s0 j (T - 1) (by omega) (by omega) <;>
   have := sT j 0 (by omega) (by omega) <;> have := sT j (T - 1) (by omega) (by omega) <;> omega
theorem Hom.rgadget_two (H : Hom R U A B B' w t) {p T : ℕ} (hT : 0 < T) (hq : p + T < w)
  (hTt : T ≤ t) (hU : U p = U (p + T))
  (hmin : ∀ x y, x ≤ T → y ≤ T → x ≠ y → ¬ (x = 0 ∧ y = T) → ¬ (x = T ∧ y = 0) →
   U (p + x) = U (p + y) → ¬ Paired B B' (p + x) (p + y))
  (h2 : B' p p ∧ B' p (p + T) ∧ B' (p + T) p ∧ B' (p + T) (p + T)) (hA : A (p + T) p) :
  RGadget R U p T := by
 classical
 have ht := H.ht
 refine ⟨fun x => decide (x ≠ 0 ∧ B (p + x) (p + x)), ?_, ?_, ?_, H.clean hq hTt hmin, ?_⟩
 ·intro x i hx0 hxT hi
  have c := H.col (x := p + x) (i := i) (j := i + 1) (by omega) (by omega) (by omega)
  exact Qc (fun h => c.1 h.2)
   (fun h => c.2 (fun hb => h ⟨by omega, hb⟩))
 ·intro i hi
  exact Qc (fun h => absurd rfl h.1)
   (fun _ => (H.hA i (p + T) p (by omega) hq (by omega)).2 hA)
 ·intro i hi
  exact Qc (fun h => absurd rfl h.1)
   (fun _ => (H.hB' i (i + 1) p (p + T) (by omega) (by omega) (by omega) hq).2 h2.2.1)
 ·intro j y hj hy hUy h3 h4
  by_contra hc
  have hy0 : y ≠ 0 := fun h => hc (Or.inl h)
  have hyT : y ≠ T := fun h => hc (Or.inr h)
  have s0 := H.sep (x := p + y) (y := p) (by omega) (by omega) (by omega) hUy
   (hmin y 0 hy (by omega) hy0 (by omega) (by omega) hUy)
  have sT := H.sep (x := p + y) (y := p + T) (by omega) hq (by omega) (hUy.trans hU)
   (hmin y T hy le_rfl hyT (by omega) (by omega) (hUy.trans hU))
  have c2 := (H.hB' 0 (T - 1) (p + T) p (by omega) (by omega) hq (by omega)).2 h2.2.2.1
  have c3 := (H.hB' 0 (T - 1) p (p + T) (by omega) (by omega) (by omega) hq).2 h2.2.1
  rcases s0 with s0 | s0 <;> rcases sT with sT | sT <;>
   have := s0 j 0 (by omega) (by omega) <;> have := s0 j (T - 1) (by omega) (by omega) <;>
   have := sT j 0 (by omega) (by omega) <;> have := sT j (T - 1) (by omega) (by omega) <;> omega
end Red
theorem Q08 {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ)
  (b : ℕ → ℕ) (U : ℕ → Fin n) (w p T : ℕ) (hT : 0 < T) (hq : p + T < w)
  (hbc : ∀ i, i < T → b i + w ≤ C.crossings)
  (hinj : ∀ i j, i < T → j < T → i ≠ j → b i + w ≤ b j ∨ b j + w ≤ b i)
  (hs : ∀ i x, i < T → x < w → strand (b i + x) = U x)
  (hU : U p = U (p + T))
  (hR : RGadget (fun i x => rank (b i + x)) U p T) : Gadget C strand rank := by
 obtain ⟨d, h1, h2, h3, h4, h5⟩ := hR
 refine ⟨T, fun i => b i + p, fun x => U (p + x), d, hT, ?_, ?_, ?_, hU, ?_, ?_, ?_, ?_, ?_⟩
 ·intro i hi
  have := hbc i hi
  beta_reduce
  omega
 ·intro i i' x x' hi hi' hx hx' he
  beta_reduce at he
  by_cases hii : i = i'
  ·subst hii
   exact ⟨rfl, by omega⟩
  ·have := hinj i i' hi hi' hii
   omega
 ·intro i x hi hx
  rw [Nat.add_assoc]
  exact hs i (p + x) hi (by omega)
 ·simpa only [Nat.add_assoc] using h1
 ·simpa only [Nat.add_assoc] using h2
 ·simpa only [Nat.add_assoc] using h3
 ·simpa only [Nat.add_assoc] using h4
 ·simpa only [Nat.add_assoc, Nat.add_zero] using h5
theorem Q68 {n : ℕ} (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ)
  (b : ℕ → ℕ) (U : ℕ → Fin n) (A B B' : ℕ → ℕ → Prop) (w t : ℕ) (hwt : w ≤ t)
  (H : Hom (fun i x => rank (b i + x)) U A B B' w t)
  (hbc : ∀ i, i < t → b i + w ≤ C.crossings)
  (hbm : ∀ i j, i < j → j < t → b i + w ≤ b j)
  (hs : ∀ i x, i < t → x < w → strand (b i + x) = U x) :
  Gadget C strand rank ∨ Grid C strand rank w t := by
 classical
 have ht := H.ht
 by_cases hex : ∃ T, PairAt U B B' w T
 ·left
  have hspec := Nat.find_spec hex
  have hfmin : ∀ m, m < Nat.find hex → ¬ PairAt U B B' w m := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = T at hspec hfmin
  obtain ⟨hT, p, hq, hU, hP⟩ := hspec
  have hTt : T ≤ t := by omega
  have hmin : ∀ x y, x ≤ T → y ≤ T → x ≠ y → ¬ (x = 0 ∧ y = T) → ¬ (x = T ∧ y = 0) →
    U (p + x) = U (p + y) → ¬ Paired B B' (p + x) (p + y) := by
   intro x y hx hy hxy h1 h2 hUxy hp
   rcases Nat.lt_or_gt_of_ne hxy with h | h
   ·exact hfmin _ (by omega)
     (Qx (show p + x < p + y by omega) (by omega) hUxy hp)
   ·exact hfmin _ (by omega)
     (Qx (show p + y < p + x by omega) (by omega) hUxy.symm hp.symm)
  have hmin' : ∀ x y, x ≤ T → y ≤ T → x ≠ y → ¬ (x = 0 ∧ y = T) → ¬ (x = T ∧ y = 0) →
    U (p + x) = U (p + y) → ¬ Paired B' B (p + x) (p + y) :=
   fun x y a b c d e f g => hmin x y a b c d e f g.swap
  have hA' : ¬ A p (p + T) → A (p + T) p := by
   intro h
   have h0 := H.hA 0 p (p + T) (by omega) (by omega) hq
   have n0 := H.hne 0 0 p (p + T) (by omega) (by omega) (by omega) hq hU (Or.inr (by omega))
   have hlt : ¬ rank (b 0 + p) < rank (b 0 + (p + T)) := fun h' => h (h0.1 h')
   exact (H.hA 0 (p + T) p (by omega) hq (by omega)).1 (by omega)
  have direct : RGadget (fun i x => rank (b i + x)) U p T → Gadget C strand rank :=
   fun hR => Q08 C strand rank b U w p T hT hq (fun i hi => hbc i (by omega))
    (fun i j hi hj hij => by
     rcases Nat.lt_or_gt_of_ne hij with h | h
     ·exact Or.inl (hbm i j h (by omega))
     ·exact Or.inr (hbm j i h (by omega)))
    (fun i x hi hx => hs i x (by omega) hx) hU hR
  have revd : RGadget (fun i x => rank (b (t - 1 - i) + x)) U p T → Gadget C strand rank :=
   fun hR => Q08 C strand rank (fun i => b (t - 1 - i)) U w p T hT hq
    (fun i hi => hbc (t - 1 - i) (by omega))
    (fun i j hi hj hij => by
     rcases Nat.lt_or_gt_of_ne hij with h | h
     ·exact Or.inr (hbm (t - 1 - j) (t - 1 - i) (by omega) (by omega))
     ·exact Or.inl (hbm (t - 1 - i) (t - 1 - j) (by omega) (by omega)))
    (fun i x hi hx => hs (t - 1 - i) x (by omega) hx) hU hR
  rcases hP with h1 | h2
  ·by_cases hA : A p (p + T)
   ·exact direct (H.rgadget_one hT hq hTt hU hmin h1 hA)
   ·exact revd (H.rev.rgadget_two hT hq hTt hU hmin' h1 (hA' hA))
  ·by_cases hA : A p (p + T)
   ·exact revd (H.rev.rgadget_one hT hq hTt hU hmin' h2 hA)
   ·exact direct (H.rgadget_two hT hq hTt hU hmin h2 (hA' hA))
 ·right
  refine ⟨b, U, fun x => decide (B x x), hbc, fun i hi => hbm i (i + 1) (by omega) hi, hs,
   ?_, ?_⟩
  ·intro x i j hx hij hj
   have c := H.col (x := x) hx hij hj
   exact Qc c.1 c.2
  ·intro x y hx hy hxy hU
   refine H.sep hx hy hxy hU ?_
   intro hp
   rcases Nat.lt_or_gt_of_ne hxy with h | h
   ·exact hex ⟨_, Qx h hy hU hp⟩
   ·exact hex ⟨_, Qx h hx hU.symm hp.symm⟩
def wdat {n : ℕ} (strand : ℕ → Fin n) (rank : ℕ → ℕ) (w i : ℕ) :
    (Fin w → Fin n) × (Fin w → Fin w → Bool) :=
  (fun x => strand (w * i + x.val),
    fun x y => decide (rank (w * i + x.val) < rank (w * i + y.val)))
def cdat (rank : ℕ → ℕ) (w i j : ℕ) : (Fin w → Fin w → Bool) × (Fin w → Fin w → Bool) :=
  (fun x y => decide (rank (w * i + x.val) < rank (w * j + y.val)),
    fun x y => decide (rank (w * j + x.val) < rank (w * i + y.val)))
theorem Q36 (n w t : ℕ) (hwt : w ≤ t) (ht : 3 ≤ t) : ∃ N : ℕ,
  ∀ (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ), C.WellFormed →
   RankFn C strand rank → N < C.crossings →
   Gadget C strand rank ∨ Grid C strand rank w t := by
 obtain ⟨Nr, hNr⟩ := Qr
  (κ := ((Fin w → Fin n) × (Fin w → Fin w → Bool)) ×
   ((Fin w → Fin n) × (Fin w → Fin w → Bool)) ×
   ((Fin w → Fin w → Bool) × (Fin w → Fin w → Bool))) t
 refine ⟨w * Nr, fun C strand rank _ hsr hN => ?_⟩
 obtain ⟨f, hf, hfN, k, hk⟩ := hNr (fun i j =>
  (wdat strand rank w i, wdat strand rank w j, cdat rank w i j))
 have e1 : ∀ i j, i < j → j < t → wdat strand rank w (f i) = k.1 :=
  fun i j hij hj => congrArg (fun q => q.1) (hk i j hij hj)
 have e2 : ∀ i j, i < j → j < t → wdat strand rank w (f j) = k.2.1 :=
  fun i j hij hj => congrArg (fun q => q.2.1) (hk i j hij hj)
 have e3 : ∀ i j, i < j → j < t → cdat rank w (f i) (f j) = k.2.2 :=
  fun i j hij hj => congrArg (fun q => q.2.2) (hk i j hij hj)
 have hk21 : k.2.1 = k.1 := (e2 0 1 (by omega) (by omega)).symm.trans (e1 1 2 (by omega) (by omega))
 have hwd : ∀ i, i < t → wdat strand rank w (f i) = wdat strand rank w (f 0) := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with h | h
  ·rw [h]
  ·rw [e2 0 i h hi, hk21, e1 0 1 (by omega) (by omega)]
 have hcd : ∀ i j, i < j → j < t → cdat rank w (f i) (f j) = cdat rank w (f 0) (f 1) :=
  fun i j hij hj => (e3 i j hij hj).trans (e3 0 1 (by omega) (by omega)).symm
 have hS : ∀ i x, i < t → x < w → strand (w * f i + x) = strand (w * f 0 + x) :=
  fun i x hi hx => congrArg (fun q => q.1 ⟨x, hx⟩) (hwd i hi)
 have hAA : ∀ i x y, i < t → x < w → y < w →
   (rank (w * f i + x) < rank (w * f i + y) ↔ rank (w * f 0 + x) < rank (w * f 0 + y)) := by
  intro i x y hi hx hy
  exact decide_eq_decide.1 (congrArg (fun q => q.2 ⟨x, hx⟩ ⟨y, hy⟩) (hwd i hi))
 have hBB : ∀ i j x y, i < j → j < t → x < w → y < w →
   (rank (w * f i + x) < rank (w * f j + y) ↔ rank (w * f 0 + x) < rank (w * f 1 + y)) := by
  intro i j x y hij hj hx hy
  exact decide_eq_decide.1 (congrArg (fun q => q.1 ⟨x, hx⟩ ⟨y, hy⟩) (hcd i j hij hj))
 have hBB' : ∀ i j x y, i < j → j < t → x < w → y < w →
   (rank (w * f j + x) < rank (w * f i + y) ↔ rank (w * f 1 + x) < rank (w * f 0 + y)) := by
  intro i j x y hij hj hx hy
  exact decide_eq_decide.1 (congrArg (fun q => q.2 ⟨x, hx⟩ ⟨y, hy⟩) (hcd i j hij hj))
 have hbm : ∀ i j, i < j → j < t → w * f i + w ≤ w * f j := fun i j hij hj => by
  nlinarith [Nat.mul_le_mul_left w (hf i j hij hj)]
 have hbc : ∀ i, i < t → w * f i + w ≤ C.crossings := fun i hi => by
  nlinarith [Nat.mul_le_mul_left w (hfN i hi)]
 refine Q68 C strand rank (fun i => w * f i) (fun x => strand (w * f 0 + x))
  (fun x y => rank (w * f 0 + x) < rank (w * f 0 + y))
  (fun x y => rank (w * f 0 + x) < rank (w * f 1 + y))
  (fun x y => rank (w * f 1 + x) < rank (w * f 0 + y)) w t hwt
  ⟨ht, fun i x y hi hx hy => hAA i x y hi hx hy,
   fun i j x y hij hj hx hy => hBB i j x y hij hj hx hy,
   fun i j x y hij hj hx hy => hBB' i j x y hij hj hx hy, ?_⟩ hbc hbm hS
 intro i j x y hi hj hx hy hU hor he
 have hci := hbc i hi
 have hcj := hbc j hj
 have key := Q1p hsr (c := w * f i + x) (c' := w * f j + y) (by omega) (by omega)
  ((hS i x hi hx).trans (hU.trans (hS j y hj hy).symm)) he
 rcases lt_trichotomy i j with h | h | h
 ·have := hbm i j h hj
  omega
 ·subst h
  omega
 ·have := hbm j i h hi
  omega
theorem Q3w
  (Hgrid : ∀ n : ℕ, ∃ w t : ℕ, ∀ (C : Configuration n) (strand : ℕ → Fin n) (rank : ℕ → ℕ),
   C.WellFormed → RankFn C strand rank → Grid C strand rank w t → Solvable C) :
  ∀ n : ℕ, ∃ N : ℕ, ∀ C : Configuration n,
  ((C.WellFormed ∧ N < C.crossings) → Solvable C) := by
 intro n
 obtain ⟨w, t, H⟩ := Hgrid n
 obtain ⟨N, hN⟩ := Q36 n w (max t (max w 3)) (by omega) (by omega)
 refine ⟨N, fun C ⟨hW, hm⟩ => ?_⟩
 have hn : 0 < n := by
  obtain ⟨i, -⟩ := (hW.2 ⟨0, by omega⟩).exists
  exact i.pos
 obtain ⟨strand, rank, hsr⟩ := Q35 C hW hn
 rcases hN C strand rank hW hsr hm with hG | hG
 ·exact Q1s C hW strand rank hsr hG
 ·exact H C strand rank hW hsr (Q5n C strand rank w t _ (by omega) hG)
theorem Q06 {n : ℕ} (C : Configuration n) (hW : C.WellFormed)
  (strand : ℕ → Fin n) (rank : ℕ → ℕ) (hsr : RankFn C strand rank)
  (w t : ℕ) (ht : 0 < t) (b : ℕ → ℕ) (u : ℕ → Fin n) (d : ℕ → Bool)
  (h1 : ∀ i, i < t → b i + w ≤ C.crossings)
  (h2 : ∀ i, i + 1 < t → b i + w ≤ b (i + 1))
  (h3 : ∀ i x, i < t → x < w → strand (b i + x) = u x)
  (h4 : ∀ x i j, x < w → i < j → j < t →
   if d x then rank (b i + x) < rank (b j + x) else rank (b j + x) < rank (b i + x))
  (h5 : ∀ x y, x < w → y < w → x ≠ y → u x = u y →
   (∀ i j, i < t → j < t → rank (b i + x) < rank (b j + y)) ∨
   (∀ i j, i < t → j < t → rank (b j + y) < rank (b i + x)))
  (V Hc : ℕ → ℕ → Option (Fin n))
  (hpar : ∀ i x, i < t → x < w → ∀ v : Fin n,
   Even ([if x = 0 then none else Hc i (x - 1), if x + 1 = w then none else Hc i x,
    V i x, V (i + 1) x].count (some v)))
  (hstr : ∀ i x, i < t → x < w → ∀ a c : Fin n, a ≠ c →
   ¬ (V i x = some a ∧ V (i + 1) x = some a ∧
    (if x = 0 then none else Hc i (x - 1)) = some c ∧
    (if x + 1 = w then none else Hc i x) = some c))
  (hchord : ∀ x y, x < w → y < w → u x = u y → rank (b 0 + x) < rank (b 0 + y) →
   (∀ z, z < w → u z = u x → ¬ (rank (b 0 + x) < rank (b 0 + z) ∧
    rank (b 0 + z) < rank (b 0 + y))) →
   (if d x then V t x else V 0 x) = (if d y then V 0 y else V t y))
  (hfirst : ∀ x, x < w → (∀ z, z < w → u z = u x → ¬ rank (b 0 + z) < rank (b 0 + x)) →
   (if d x then V 0 x else V t x) = some (u x))
  (hlast : ∀ x, x < w → (∀ z, z < w → u z = u x → ¬ rank (b 0 + x) < rank (b 0 + z)) →
   (if d x then V t x else V 0 x) = some (u x))
  (hne : ∃ i x, i ≤ t ∧ x < w ∧ V i x ≠ some (u x)) : Solvable C := by
 have hb : ∀ j i, i < j → j < t → b i + w ≤ b j := by
  intro j
  induction j with
  | zero => omega
  | succ m ih =>
   intro i hi hm
   have := h2 m hm
   rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
   ·have := ih i h (by omega); omega
   ·exact this
 have binj : ∀ i i' x x', i < t → i' < t → x < w → x' < w → b i + x = b i' + x' →
   i = i' ∧ x = x' := by
  intro i i' x x' hi hi' hx hx' he
  rcases Nat.lt_trichotomy i i' with h | h | h
  ·have := hb i' i h hi'; omega
  ·subst h; exact ⟨rfl, by omega⟩
  ·have := hb i i' h hi; omega
 obtain ⟨cL, hcL1, hcL2⟩ : ∃ cL : ℕ → Option (Fin n),
   (∀ i x, i < t → x + 1 < w → cL (b i + x + 1) = Hc i x) ∧
   (∀ k, (¬ ∃ i x, i < t ∧ x + 1 < w ∧ k = b i + x + 1) → cL k = none) := by
  classical
  refine ⟨fun k => if h : ∃ p : ℕ × ℕ, p.1 < t ∧ p.2 + 1 < w ∧ k = b p.1 + p.2 + 1 then
   Hc h.choose.1 h.choose.2 else none, ?_, ?_⟩
  ·intro i x hi hx
   have h : ∃ p : ℕ × ℕ, p.1 < t ∧ p.2 + 1 < w ∧ b i + x + 1 = b p.1 + p.2 + 1 :=
    ⟨(i, x), hi, hx, rfl⟩
   dsimp only
   rw [dif_pos h]
   obtain ⟨q1, q2, q3⟩ := h.choose_spec
   obtain ⟨e1, e2⟩ := binj i h.choose.1 (x + 1) (h.choose.2 + 1) hi q1 hx q2 (by omega)
   have e3 : h.choose.2 = x := by omega
   rw [← e1, e3]
  ·intro k hn
   dsimp only
   rw [dif_neg]
   rintro ⟨p, hp⟩
   exact hn ⟨p.1, p.2, hp⟩
 have hLl : ∀ i x, i < t → x < w →
   cL (b i + x) = if x = 0 then none else Hc i (x - 1) := by
  intro i x hi hx
  by_cases hx0 : x = 0
  ·subst hx0
   rw [if_pos rfl]
   apply hcL2
   rintro ⟨i', x', hi', hx', he⟩
   have := binj i i' 0 (x' + 1) hi hi' hx hx' (by omega)
   omega
  ·rw [if_neg hx0]
   have := hcL1 i (x - 1) hi (by omega)
   rwa [show b i + (x - 1) + 1 = b i + x by omega] at this
 have hLr : ∀ i x, i < t → x < w →
   cL (b i + x + 1) = if x + 1 = w then none else Hc i x := by
  intro i x hi hx
  by_cases hxw : x + 1 = w
  ·rw [if_pos hxw]
   apply hcL2
   rintro ⟨i', x', hi', hx', he⟩
   rcases Nat.lt_trichotomy i i' with h | h | h
   ·have := hb i' i h hi'; omega
   ·subst h; omega
   ·have := hb i i' h hi; omega
  ·rw [if_neg hxw]
   exact hcL1 i x hi (by omega)
 have colT : ∀ x i j, x < w → d x = true → i < j → j < t →
   rank (b i + x) < rank (b j + x) := by
  intro x i j hx hd hij hj
  have := h4 x i j hx hij hj
  rw [hd] at this
  simpa using this
 have colF : ∀ x i j, x < w → d x = false → i < j → j < t →
   rank (b j + x) < rank (b i + x) := by
  intro x i j hx hd hij hj
  have := h4 x i j hx hij hj
  rw [hd] at this
  simpa using this
 have sep : ∀ x y i j, x < w → y < w → x ≠ y → u x = u y → i < t → j < t →
   rank (b i + x) < rank (b j + y) →
   ∀ i' j', i' < t → j' < t → rank (b i' + x) < rank (b j' + y) := by
  intro x y i j hx hy hxy hu hi hj hlt
  rcases h5 x y hx hy hxy hu with h | h
  ·exact h
  ·have := h i j hi hj; omega
 have swap : ∀ p q r s o : Option (Fin n), [p, q, r, s].count o = [p, q, s, r].count o := by
  intro p q r s o
  simp only [List.count_cons, List.count_nil]
  omega
 refine Q0d C hW strand rank hsr (ι := ℕ × ℕ)
  (fun a => a.1 < t ∧ a.2 < w) (fun a => b a.1 + a.2)
  (fun a => if d a.2 then V (a.1 + 1) a.2 else V a.1 a.2)
  (fun a => if d a.2 then V a.1 a.2 else V (a.1 + 1) a.2) cL
  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·rintro ⟨i, x⟩ ⟨hi, hx⟩
  have := h1 i hi
  dsimp only at hx ⊢
  omega
 ·rintro ⟨i, x⟩ ⟨i', x'⟩ ⟨hi, hx⟩ ⟨hi', hx'⟩ he
  obtain ⟨e1, e2⟩ := binj i i' x x' hi hi' hx hx' he
  rw [e1, e2]
 ·rintro ⟨i, x⟩ ⟨hi, hx⟩ hmin
  dsimp only at hi hx hmin ⊢
  rw [h3 i x hi hx]
  have hm' : ∀ i' x', i' < t → x' < w → u x' = u x →
    ¬ rank (b i' + x') < rank (b i + x) := fun i' x' hi' hx' hu =>
   hmin (i', x') ⟨hi', hx'⟩ ((h3 i' x' hi' hx').trans (hu.trans (h3 i x hi hx).symm))
  have hF := hfirst x hx (fun z hz huz hlt => by
   have hzx : z ≠ x := by rintro rfl; omega
   exact hm' 0 z ht hz huz (sep z x 0 0 hz hx hzx huz ht ht hlt 0 i ht hi))
  rcases Bool.eq_false_or_eq_true (d x) with hd | hd
  ·have hi0 : i = 0 := by
    by_contra hne'
    exact hm' 0 x ht hx rfl (colT x 0 i hx hd (by omega) hi)
   subst hi0
   simp only [hd, ↓reduceIte] at hF ⊢
   exact hF
  ·have hit : i + 1 = t := by
    by_contra hne'
    exact hm' (t - 1) x (by omega) hx rfl (colF x i (t - 1) hx hd (by omega) (by omega))
   simp only [hd, ↓reduceIte, Bool.false_eq_true] at hF ⊢
   rw [hit]
   exact hF
 ·rintro ⟨i, x⟩ ⟨hi, hx⟩ hmax
  dsimp only at hi hx hmax ⊢
  rw [h3 i x hi hx]
  have hm' : ∀ i' x', i' < t → x' < w → u x' = u x →
    ¬ rank (b i + x) < rank (b i' + x') := fun i' x' hi' hx' hu =>
   hmax (i', x') ⟨hi', hx'⟩ ((h3 i' x' hi' hx').trans (hu.trans (h3 i x hi hx).symm))
  have hF := hlast x hx (fun z hz huz hlt => by
   have hzx : x ≠ z := by rintro rfl; omega
   exact hm' 0 z ht hz huz (sep x z 0 0 hx hz hzx huz.symm ht ht hlt i 0 hi ht))
  rcases Bool.eq_false_or_eq_true (d x) with hd | hd
  ·have hit : i + 1 = t := by
    by_contra hne'
    exact hm' (t - 1) x (by omega) hx rfl (colT x i (t - 1) hx hd (by omega) (by omega))
   simp only [hd, ↓reduceIte] at hF ⊢
   rw [hit]
   exact hF
  ·have hi0 : i = 0 := by
    by_contra hne'
    exact hm' 0 x ht hx rfl (colF x 0 i hx hd (by omega) hi)
   subst hi0
   simp only [hd, ↓reduceIte, Bool.false_eq_true] at hF ⊢
   exact hF
 ·rintro ⟨i, x⟩ ⟨i', x'⟩ ⟨hi, hx⟩ ⟨hi', hx'⟩ hs hlt hbet
  dsimp only at hi hx hi' hx' hs hlt hbet ⊢
  have hu : u x' = u x := by rw [← h3 i' x' hi' hx', ← h3 i x hi hx]; exact hs
  have hb' : ∀ i'' z, i'' < t → z < w → u z = u x →
    ¬ (rank (b i + x) < rank (b i'' + z) ∧ rank (b i'' + z) < rank (b i' + x')) :=
   fun i'' z hi'' hz huz =>
    hbet (i'', z) ⟨hi'', hz⟩ ((h3 i'' z hi'' hz).trans (huz.trans (h3 i x hi hx).symm))
  by_cases hxx : x = x'
  ·subst hxx
   rcases Bool.eq_false_or_eq_true (d x) with hd | hd
   ·have h1' : i < i' := by
     by_contra hcon
     rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hcon) with h | h
     ·subst h; omega
     ·have := colT x i' i hx hd h hi; omega
    have h2' : i' = i + 1 := by
     by_contra hcon
     exact hb' (i + 1) x (by omega) hx rfl
      ⟨colT x i (i + 1) hx hd (by omega) (by omega),
      colT x (i + 1) i' hx hd (by omega) hi'⟩
    subst h2'
    simp only [hd, ↓reduceIte]
   ·have h1' : i' < i := by
     by_contra hcon
     rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hcon) with h | h
     ·subst h; omega
     ·have := colF x i i' hx hd h hi'; omega
    have h2' : i = i' + 1 := by
     by_contra hcon
     exact hb' (i' + 1) x (by omega) hx rfl
      ⟨colF x (i' + 1) i hx hd (by omega) hi,
      colF x i' (i' + 1) hx hd (by omega) (by omega)⟩
    subst h2'
    simp only [hd, ↓reduceIte, Bool.false_eq_true]
  ·have S := sep x x' i i' hx hx' hxx hu.symm hi hi' hlt
   have hC := hchord x x' hx hx' hu.symm (S 0 0 ht ht) (fun z hz huz hz12 => by
    obtain ⟨z1, z2⟩ := hz12
    have hxz : x ≠ z := by rintro rfl; omega
    have hzx' : z ≠ x' := by rintro rfl; omega
    exact hb' 0 z ht hz huz
     ⟨sep x z 0 0 hx hz hxz huz.symm ht ht z1 i 0 hi ht,
     sep z x' 0 0 hz hx' hzx' (huz.trans hu.symm) ht ht z2 0 i' ht hi'⟩)
   have e1 : (if d x then V (i + 1) x else V i x) = (if d x then V t x else V 0 x) := by
    rcases Bool.eq_false_or_eq_true (d x) with hd | hd
    ·have hit : i + 1 = t := by
      by_contra hcon
      exact hb' (i + 1) x (by omega) hx rfl
       ⟨colT x i (i + 1) hx hd (by omega) (by omega), S (i + 1) i' (by omega) hi'⟩
     simp only [hd, ↓reduceIte, hit]
    ·have hi0 : i = 0 := by
      by_contra hcon
      exact hb' (i - 1) x (by omega) hx rfl
       ⟨by have := colF x (i - 1) i hx hd (by omega) hi; exact this,
       S (i - 1) i' (by omega) hi'⟩
     simp only [hd, ↓reduceIte, Bool.false_eq_true, hi0]
   have e2 : (if d x' then V i' x' else V (i' + 1) x') =
     (if d x' then V 0 x' else V t x') := by
    rcases Bool.eq_false_or_eq_true (d x') with hd | hd
    ·have hi0 : i' = 0 := by
      by_contra hcon
      exact hb' (i' - 1) x' (by omega) hx' hu
       ⟨S i (i' - 1) hi (by omega), colT x' (i' - 1) i' hx' hd (by omega) hi'⟩
     simp only [hd, ↓reduceIte, hi0]
    ·have hit : i' + 1 = t := by
      by_contra hcon
      exact hb' (i' + 1) x' (by omega) hx' hu
       ⟨S i (i' + 1) hi (by omega), colF x' i' (i' + 1) hx' hd (by omega) (by omega)⟩
     simp only [hd, ↓reduceIte, Bool.false_eq_true, hit]
   rw [e1, e2]
   exact hC
 ·exact hcL2 0 (by rintro ⟨i, x, _, _, h⟩; omega)
 ·exact hcL2 _ (by rintro ⟨i, x, hi, hx, h⟩; have := h1 i hi; omega)
 ·intro c hc hno
  constructor
  ·apply hcL2
   rintro ⟨i, x, hi, hx, he⟩
   exact hno (i, x + 1) ⟨hi, hx⟩ (by dsimp only; omega)
  ·apply hcL2
   rintro ⟨i, x, hi, hx, he⟩
   exact hno (i, x) ⟨hi, by dsimp only; omega⟩ (by dsimp only; omega)
 ·rintro ⟨i, x⟩ ⟨hi, hx⟩ v
  dsimp only at hi hx ⊢
  rw [hLl i x hi hx, hLr i x hi hx]
  have := hpar i x hi hx v
  rcases Bool.eq_false_or_eq_true (d x) with hd | hd
  ·simp only [hd, ↓reduceIte]
   exact this
  ·simp only [hd, ↓reduceIte, Bool.false_eq_true]
   rw [swap]
   exact this
 ·rintro ⟨i, x⟩ ⟨hi, hx⟩ p q hpq
  dsimp only at hi hx ⊢
  rw [hLl i x hi hx, hLr i x hi hx]
  have := hstr i x hi hx p q hpq
  rcases Bool.eq_false_or_eq_true (d x) with hd | hd
  ·simp only [hd, ↓reduceIte]
   exact this
  ·simp only [hd, ↓reduceIte, Bool.false_eq_true]
   rintro ⟨a1, a2, a3, a4⟩
   exact this ⟨a2, a1, a3, a4⟩
 ·obtain ⟨i, x, hi, hx, hv⟩ := hne
  by_cases hit : i < t
  ·refine ⟨(i, x), ⟨hit, hx⟩, ?_⟩
   dsimp only
   rw [h3 i x hit hx]
   rcases Bool.eq_false_or_eq_true (d x) with hd | hd
   ·right
    simp only [hd, ↓reduceIte]
    exact hv
   ·left
    simp only [hd, ↓reduceIte, Bool.false_eq_true]
    exact hv
  ·have hit' : i = t := by omega
   subst hit'
   refine ⟨(i - 1, x), ⟨by omega, hx⟩, ?_⟩
   dsimp only
   rw [h3 (i - 1) x (by omega) hx, show i - 1 + 1 = i by omega]
   rcases Bool.eq_false_or_eq_true (d x) with hd | hd
   ·left
    simp only [hd, ↓reduceIte]
    exact hv
   ·right
    simp only [hd, ↓reduceIte, Bool.false_eq_true]
    exact hv
def GridColorable (n w t : ℕ) : Prop :=
  ∀ (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
    (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) →
    ∃ V Hc : ℕ → ℕ → Option (Fin n),
      (∀ i x, i < t → x < w → ∀ v : Fin n,
        Even ([if x = 0 then none else Hc i (x - 1), if x + 1 = w then none else Hc i x,
          V i x, V (i + 1) x].count (some v))) ∧
      (∀ i x, i < t → x < w → ∀ a c : Fin n, a ≠ c →
        ¬ (V i x = some a ∧ V (i + 1) x = some a ∧
          (if x = 0 then none else Hc i (x - 1)) = some c ∧
          (if x + 1 = w then none else Hc i x) = some c)) ∧
      (∀ x y, x < w → y < w → u x = u y → r x < r y →
        (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
        (if d x then V t x else V 0 x) = (if d y then V 0 y else V t y)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
        (if d x then V 0 x else V t x) = some (u x)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
        (if d x then V t x else V 0 x) = some (u x)) ∧
      (∃ i x, i ≤ t ∧ x < w ∧ V i x ≠ some (u x))
theorem Q20
  (H : ∀ n : ℕ, ∃ w t : ℕ, 0 < t ∧ GridColorable n w t) :
  ∀ n : ℕ, ∃ N : ℕ, ∀ C : Configuration n,
  ((C.WellFormed ∧ N < C.crossings) → Solvable C) := by
 apply Q3w
 intro n
 obtain ⟨w, t, ht, hc⟩ := H n
 refine ⟨w, t, fun C strand rank hW hsr hG => ?_⟩
 obtain ⟨b, u, d, h1, h2, h3, h4, h5⟩ := hG
 have hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → rank (b 0 + x) ≠ rank (b 0 + y) := by
  intro x y hx hy hxy huxy
  rcases h5 x y hx hy hxy huxy with h | h
  ·exact Nat.ne_of_lt (h 0 0 ht ht)
  ·exact Nat.ne_of_gt (h 0 0 ht ht)
 obtain ⟨V, Hc, hpar, hstr, hchord, hfirst, hlast, hne⟩ := hc u d (fun x => rank (b 0 + x)) hinj
 exact Q06 C hW strand rank hsr w t ht b u d h1 h2 h3 h4 h5 V Hc
  hpar hstr hchord hfirst hlast hne
def tpos (w : ℕ) (p : ℕ × Bool) : ℕ := if p.2 then p.1 else 2 * w - 1 - p.1
def TypeSolvable (n w : ℕ) : Prop :=
  ∀ (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
    (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) →
    ∃ (cB cT : ℕ → Option (Fin n)) (pB pT : ℕ → ℕ × Bool),
      let col : ℕ × Bool → Option (Fin n) := fun p => if p.2 then cT p.1 else cB p.1
      let par : ℕ × Bool → ℕ × Bool := fun p => if p.2 then pT p.1 else pB p.1
      (∀ p : ℕ × Bool, p.1 < w → col p ≠ none →
        (par p).1 < w ∧ par p ≠ p ∧ par (par p) = p ∧ col (par p) = col p) ∧
      (∀ p q : ℕ × Bool, p.1 < w → q.1 < w → col p ≠ none → col q ≠ none →
        tpos w p < tpos w q → tpos w q < tpos w (par p) → tpos w (par p) < tpos w (par q) → False) ∧
      (∀ x y, x < w → y < w → u x = u y → r x < r y →
        (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
        (if d x then cT x else cB x) = (if d y then cB y else cT y)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
        (if d x then cB x else cT x) = some (u x)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
        (if d x then cT x else cB x) = some (u x)) ∧
      (∃ x, x < w ∧ ¬ (cB x = some (u x) ∧ pB x = (x, true)))
def cpos (w π : ℕ) : ℕ := if π < w then π else 2*w-1-π
def rho (w lo hi : ℕ) : ℕ :=
  if hi < w then 3*w - (hi-lo) else if w ≤ lo then hi-lo-1 else if 2*w ≤ lo+hi then hi else 3*w-1-hi
def legE (w ρ π i x : ℕ) : Prop := cpos w π = x ∧ ((π < w ∧ ρ < i ∧ i ≤ 3*w) ∨ (w ≤ π ∧ i ≤ ρ))
def VE (w lo hi i x : ℕ) : Prop := legE w (rho w lo hi) lo i x ∨ legE w (rho w lo hi) hi i x
def HE (w lo hi i z : ℕ) : Prop := i = rho w lo hi ∧ min (cpos w lo) (cpos w hi) ≤ z ∧ z < max (cpos w lo) (cpos w hi)
def TC (w lo hi i x : ℕ) : Prop :=
  (0 < x ∧ HE w lo hi i (x-1)) ∨ (x+1 ≠ w ∧ HE w lo hi i x) ∨ VE w lo hi i x ∨ VE w lo hi (i+1) x
theorem nf (w lo hi i x : ℕ) (h1 : lo < hi) (h2 : hi < 2*w) (h3 : i < 3*w) (hx : x < w)
  (t : TC w lo hi i x) :
  if hi < w then (i+hi = 3*w+lo ∧ lo ≤ x ∧ x ≤ hi) ∨ ((x = lo ∨ x = hi) ∧ 3*w+lo ≤ i+hi)
  else if w ≤ lo then (i+lo+1 = hi ∧ 2*w ≤ x+hi+1 ∧ x+lo+1 ≤ 2*w) ∨
   ((x+lo+1 = 2*w ∨ x+hi+1 = 2*w) ∧ i+lo+1 ≤ hi)
  else if 2*w ≤ lo+hi then (i = hi ∧ 2*w ≤ x+hi+1 ∧ x ≤ lo) ∨ (x = lo ∧ hi ≤ i) ∨
   (x+hi+1 = 2*w ∧ i ≤ hi)
  else (i+hi+1 = 3*w ∧ lo ≤ x ∧ x+hi+1 ≤ 2*w) ∨ (x = lo ∧ 3*w ≤ i+hi+1) ∨
   (x+hi+1 = 2*w ∧ i+hi+1 ≤ 3*w) := by
 simp only [TC, VE, HE, legE, cpos, rho] at t
 split_ifs at t ⊢ <;> omega
theorem chD (w lo hi lo' hi' i x : ℕ) (hw : 0 < w) (h1 : lo < hi) (h1' : hi < 2*w) (h2 : lo' < hi')
  (h2' : hi' < 2*w) (hi3 : i < 3*w) (hx : x < w) (hnc1 : ¬ (lo < lo' ∧ lo' < hi ∧ hi < hi'))
  (hnc2 : ¬ (lo' < lo ∧ lo < hi' ∧ hi' < hi))
  (hd : (lo = lo' ∧ hi = hi') ∨ (lo ≠ lo' ∧ lo ≠ hi' ∧ hi ≠ lo' ∧ hi ≠ hi'))
  (t1 : TC w lo hi i x) (t2 : TC w lo' hi' i x) : lo = lo' ∧ hi = hi' := by
 have a := nf _ _ _ _ _ h1 h1' hi3 hx t1
 have b := nf _ _ _ _ _ h2 h2' hi3 hx t2
 split_ifs at a b <;> omega
theorem chL (w lo hi i x : ℕ) (hw : 0 < w) (h1 : lo < hi) (h1' : hi < 2*w) (hi3 : i < 3*w) (hx : x < w) :
  ((0 < x ∧ HE w lo hi i (x-1)) ↔ (x+1 ≠ w ∧ HE w lo hi i x)) ↔ (VE w lo hi i x ↔ VE w lo hi (i+1) x) := by
 simp only [VE, HE, legE, cpos, rho]
 split_ifs <;> omega
structure Good (n w : ℕ) (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool) : Prop where
  pw : ∀ p : ℕ × Bool, p.1 < w → col p ≠ none → (par p).1 < w
  ne : ∀ p : ℕ × Bool, p.1 < w → col p ≠ none → par p ≠ p
  inv : ∀ p : ℕ × Bool, p.1 < w → col p ≠ none → par (par p) = p
  colp : ∀ p : ℕ × Bool, p.1 < w → col p ≠ none → col (par p) = col p
  nc : ∀ p q : ℕ × Bool, p.1 < w → q.1 < w → col p ≠ none → col q ≠ none →
        tpos w p < tpos w q → tpos w q < tpos w (par p) → tpos w (par p) < tpos w (par q) → False
theorem Q05 {w : ℕ} {p : ℕ × Bool} (hp : p.1 < w) : tpos w p < 2 * w := by
 unfold tpos; split_ifs <;> omega
theorem Q28 {w : ℕ} {p : ℕ × Bool} (hp : p.1 < w) : cpos w (tpos w p) = p.1 := by
 unfold cpos tpos; split_ifs <;> omega
theorem Q8 {w : ℕ} {p q : ℕ × Bool} (hp : p.1 < w) (hq : q.1 < w) (h : tpos w p = tpos w q) :
  p = q := by
 obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
 simp only at hp hq
 cases b <;> cases d <;> simp [tpos] at h ⊢ <;> omega
def clo (w : ℕ) (par : ℕ × Bool → ℕ × Bool) (p : ℕ × Bool) : ℕ := min (tpos w p) (tpos w (par p))
def chi (w : ℕ) (par : ℕ × Bool → ℕ × Bool) (p : ℕ × Bool) : ℕ := max (tpos w p) (tpos w (par p))
section
variable {n w : ℕ} {col : ℕ × Bool → Option (Fin n)} {par : ℕ × Bool → ℕ × Bool}
theorem Good.clpar (G : Good n w col par) {p : ℕ × Bool} (hp : p.1 < w) (hc : col p ≠ none) :
 (par p).1 < w ∧ col (par p) ≠ none := ⟨G.pw p hp hc, by rw [G.colp p hp hc]; exact hc⟩
theorem Good.basic (G : Good n w col par) {p : ℕ × Bool} (hp : p.1 < w) (hc : col p ≠ none) :
  clo w par p < chi w par p ∧ chi w par p < 2 * w := by
 have h1 := Q05 hp
 have h2 := Q05 (G.pw p hp hc)
 have h3 : tpos w p ≠ tpos w (par p) := fun h => G.ne p hp hc (Q8 (G.pw p hp hc) hp h.symm)
 unfold clo chi; omega
theorem Good.same (G : Good n w col par) {p q : ℕ × Bool} (hp : p.1 < w) (hc : col p ≠ none)
  (hq : q.1 < w) (h1 : clo w par p = clo w par q)
  (h2 : chi w par p = chi w par q) : q = p ∨ q = par p := by
 have hq' := Q05 hq
 simp only [clo, chi] at h1 h2
 have : tpos w q = tpos w p ∨ tpos w q = tpos w (par p) := by omega
 rcases this with h | h
 ·exact Or.inl (Q8 hq hp h)
 ·exact Or.inr (Q8 hq (G.pw p hp hc) h)
theorem Good.dist (G : Good n w col par) {p q : ℕ × Bool} (hp : p.1 < w) (hc : col p ≠ none)
  (hq : q.1 < w) (hd : col q ≠ none) :
  (clo w par p = clo w par q ∧ chi w par p = chi w par q) ∨
  (clo w par p ≠ clo w par q ∧ clo w par p ≠ chi w par q ∧
  chi w par p ≠ clo w par q ∧ chi w par p ≠ chi w par q) := by
 by_cases hqp : q = p ∨ q = par p
 ·left
  unfold clo chi
  rcases hqp with h | h
  ·subst h; exact ⟨rfl, rfl⟩
  ·have hi := G.inv p hp hc
   subst h
   simp only [hi]
   omega
 ·right
  push_neg at hqp
  have hpp := G.pw p hp hc
  have hqq := G.pw q hq hd
  have a1 : tpos w p ≠ tpos w q := fun h => hqp.1 (Q8 hp hq h).symm
  have a2 : tpos w p ≠ tpos w (par q) := fun h => by
   have := Q8 hp hqq h
   apply hqp.2
   rw [this, G.inv q hq hd]
  have a3 : tpos w (par p) ≠ tpos w q := fun h => hqp.2 (Q8 hpp hq h).symm
  have a4 : tpos w (par p) ≠ tpos w (par q) := fun h => by
   have := Q8 hpp hqq h
   apply hqp.1
   have h5 := congrArg par this
   rw [G.inv p hp hc, G.inv q hq hd] at h5
   exact h5.symm
  unfold clo chi; omega
theorem Good.ncm (G : Good n w col par) {p q : ℕ × Bool} (hp : p.1 < w) (hc : col p ≠ none)
  (hq : q.1 < w) (hd : col q ≠ none) :
  ¬ (clo w par p < clo w par q ∧ clo w par q < chi w par p ∧
   chi w par p < chi w par q) := by
 have hpp := G.clpar hp hc
 have hqq := G.clpar hq hd
 have n1 := fun a b c => G.nc p q hp hq hc hd a b c
 have n2 := fun a b c => G.nc p (par q) hp hqq.1 hc hqq.2 a b c
 have n3 := fun a b c => G.nc (par p) q hpp.1 hq hpp.2 hd a b c
 have n4 := fun a b c => G.nc (par p) (par q) hpp.1 hqq.1 hpp.2 hqq.2 a b c
 rw [G.inv q hq hd] at n2 n4
 rw [G.inv p hp hc] at n3 n4
 have n1 := not_and.2 fun a => not_and.2 fun b c => n1 a b c
 have n2 := not_and.2 fun a => not_and.2 fun b c => n2 a b c
 have n3 := not_and.2 fun a => not_and.2 fun b c => n3 a b c
 have n4 := not_and.2 fun a => not_and.2 fun b c => n4 a b c
 unfold clo chi
 omega
end
open Classical in
noncomputable def Fsel {n : ℕ} (col : ℕ × Bool → Option (Fin n)) (mem : ℕ × Bool → Prop) : Option (Fin n) :=
  if h : ∃ p, mem p then col (Classical.choose h) else none
theorem Q1f {n : ℕ} (col : ℕ × Bool → Option (Fin n)) (mem : ℕ × Bool → Prop)
  (h : ∀ p, ¬ mem p) : Fsel col mem = none := by
 classical
 unfold Fsel
 rw [dif_neg (fun ⟨p, hp⟩ => h p hp)]
theorem Q3b {n : ℕ} (col : ℕ × Bool → Option (Fin n)) (mem T : ℕ × Bool → Prop)
  (hT : ∀ Q, mem Q → T Q) (hU : ∀ P Q, T P → T Q → col P = col Q ∧ (mem P ↔ mem Q)) :
  (∀ P, T P → (mem P → Fsel col mem = col P) ∧ (¬ mem P → Fsel col mem = none)) ∧
   ((∀ P, ¬ T P) → Fsel col mem = none) := by
 classical
 constructor
 ·intro P hP
  constructor
  ·intro hm
   have hex : ∃ p, mem p := ⟨P, hm⟩
   have hs := Classical.choose_spec hex
   have : Fsel col mem = col (Classical.choose hex) := by
    unfold Fsel; rw [dif_pos hex]
   rw [this]
   exact (hU P _ hP (hT _ hs)).1.symm
  ·intro hm
   apply Q1f
   intro Q hQ
   exact hm ((hU P Q hP (hT Q hQ)).2.2 hQ)
 ·intro h
  exact Q1f col mem fun p hp => h p (hT p hp)
noncomputable def GV {n : ℕ} (w : ℕ) (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool)
    (i x : ℕ) : Option (Fin n) :=
  Fsel col (fun P => P.1 < w ∧ col P ≠ none ∧ VE w (clo w par P) (chi w par P) i x)
noncomputable def GH {n : ℕ} (w : ℕ) (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool)
    (i x : ℕ) : Option (Fin n) :=
  Fsel col (fun P => P.1 < w ∧ col P ≠ none ∧ HE w (clo w par P) (chi w par P) i x)
def TN {n : ℕ} (w : ℕ) (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool)
    (i x : ℕ) (P : ℕ × Bool) : Prop :=
  P.1 < w ∧ col P ≠ none ∧ TC w (clo w par P) (chi w par P) i x
section
variable {n w : ℕ} {col : ℕ × Bool → Option (Fin n)} {par : ℕ × Bool → ℕ × Bool}
theorem Good.uniq (G : Good n w col par) (hw : 0 < w) {i x : ℕ} (hi : i < 3 * w) (hx : x < w)
  {P Q : ℕ × Bool} (hP : TN w col par i x P) (hQ : TN w col par i x Q) :
  clo w par P = clo w par Q ∧ chi w par P = chi w par Q ∧ col P = col Q := by
 obtain ⟨hp, hc, tp⟩ := hP
 obtain ⟨hq, hd, tq⟩ := hQ
 have b1 := G.basic hp hc
 have b2 := G.basic hq hd
 have := chD w _ _ _ _ i x hw b1.1 b1.2 b2.1 b2.2 hi hx (G.ncm hp hc hq hd) (G.ncm hq hd hp hc)
  (G.dist hp hc hq hd) tp tq
 obtain ⟨e1, e2⟩ := this
 refine ⟨e1, e2, ?_⟩
 rcases G.same hp hc hq e1 e2 with h | h
 ·rw [h]
 ·rw [h, G.colp P hp hc]
theorem Good.GVspec (G : Good n w col par) (hw : 0 < w) {i x j : ℕ} (hi : i < 3 * w) (hx : x < w)
  (hj : j = i ∨ j = i + 1) :
  (∀ P, TN w col par i x P →
   ((P.1 < w ∧ col P ≠ none ∧ VE w (clo w par P) (chi w par P) j x) → GV w col par j x = col P) ∧
   (¬ (P.1 < w ∧ col P ≠ none ∧ VE w (clo w par P) (chi w par P) j x) → GV w col par j x = none)) ∧
  ((∀ P, ¬ TN w col par i x P) → GV w col par j x = none) := by
 apply Q3b col _ (TN w col par i x)
 ·rintro Q ⟨hq, hc, hv⟩
  refine ⟨hq, hc, ?_⟩
  unfold TC
  rcases hj with rfl | rfl
  ·exact Or.inr (Or.inr (Or.inl hv))
  ·exact Or.inr (Or.inr (Or.inr hv))
 ·intro P Q hP hQ
  obtain ⟨e1, e2, e3⟩ := G.uniq hw hi hx hP hQ
  refine ⟨e3, ?_⟩
  rw [e1, e2]
  exact ⟨fun ⟨_, _, h⟩ => ⟨hQ.1, hQ.2.1, h⟩, fun ⟨_, _, h⟩ => ⟨hP.1, hP.2.1, h⟩⟩
theorem Good.GHspec (G : Good n w col par) (hw : 0 < w) {i x z : ℕ} (hi : i < 3 * w) (hx : x < w)
  (hz : (0 < x ∧ z = x - 1) ∨ (x + 1 ≠ w ∧ z = x)) :
  (∀ P, TN w col par i x P →
   ((P.1 < w ∧ col P ≠ none ∧ HE w (clo w par P) (chi w par P) i z) → GH w col par i z = col P) ∧
   (¬ (P.1 < w ∧ col P ≠ none ∧ HE w (clo w par P) (chi w par P) i z) → GH w col par i z = none)) ∧
  ((∀ P, ¬ TN w col par i x P) → GH w col par i z = none) := by
 apply Q3b col _ (TN w col par i x)
 ·rintro Q ⟨hq, hc, hv⟩
  refine ⟨hq, hc, ?_⟩
  unfold TC
  rcases hz with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  ·exact Or.inl ⟨h1, hv⟩
  ·exact Or.inr (Or.inl ⟨h1, hv⟩)
 ·intro P Q hP hQ
  obtain ⟨e1, e2, e3⟩ := G.uniq hw hi hx hP hQ
  refine ⟨e3, ?_⟩
  rw [e1, e2]
  exact ⟨fun ⟨_, _, h⟩ => ⟨hQ.1, hQ.2.1, h⟩, fun ⟨_, _, h⟩ => ⟨hP.1, hP.2.1, h⟩⟩
theorem cnt4 {α : Type*} [DecidableEq α] (o : Option α) (A B C D : Prop) [Decidable A] [Decidable B]
  [Decidable C] [Decidable D] (h : (A ↔ B) ↔ (C ↔ D)) (v : α) :
  Even ([if A then o else none, if B then o else none, if C then o else none,
   if D then o else none].count (some v)) := by
 by_cases ho : o = some v <;> (try subst ho) <;>
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
   simp_all [List.count_cons] <;> decide
theorem Q0b {α : Type*} {g o : Option α} {A M : Prop} {_ : Decidable A} (h : M ↔ A)
  (h1 : M → g = o) (h2 : ¬ M → g = none) : g = if A then o else none := by
 by_cases hA : A
 ·rw [if_pos hA]; exact h1 (h.2 hA)
 ·rw [if_neg hA]; exact h2 fun m => hA (h.1 m)
open Classical in
theorem Good.node (G : Good n w col par) (hw : 0 < w) {i x : ℕ} (hi : i < 3 * w) (hx : x < w) :
  ∃ (o : Option (Fin n)) (A B C D : Prop), ((A ↔ B) ↔ (C ↔ D)) ∧
   (if x = 0 then none else GH w col par i (x - 1)) = (if A then o else none) ∧
   (if x + 1 = w then none else GH w col par i x) = (if B then o else none) ∧
   GV w col par i x = (if C then o else none) ∧
   GV w col par (i + 1) x = (if D then o else none) := by
 by_cases hex : ∃ P, TN w col par i x P
 ·obtain ⟨P, hP⟩ := hex
  obtain ⟨hp, hc, tp⟩ := hP
  have hP : TN w col par i x P := ⟨hp, hc, tp⟩
  have b := G.basic hp hc
  refine ⟨col P, 0 < x ∧ HE w (clo w par P) (chi w par P) i (x - 1),
   x + 1 ≠ w ∧ HE w (clo w par P) (chi w par P) i x,
   VE w (clo w par P) (chi w par P) i x, VE w (clo w par P) (chi w par P) (i + 1) x,
   chL w _ _ i x hw b.1 b.2 hi hx, ?_, ?_, ?_, ?_⟩
  ·by_cases h0 : x = 0
   ·simp [h0]
   ·have := (G.GHspec hw (z := x - 1) hi hx (Or.inl ⟨by omega, rfl⟩)).1 P hP
    rw [if_neg h0]
    exact Q0b ⟨fun h => ⟨by omega, h.2.2⟩, fun h => ⟨hp, hc, h.2⟩⟩ this.1 this.2
  ·by_cases h0 : x + 1 = w
   ·simp [h0]
   ·have := (G.GHspec hw (z := x) hi hx (Or.inr ⟨h0, rfl⟩)).1 P hP
    rw [if_neg h0]
    exact Q0b ⟨fun h => ⟨h0, h.2.2⟩, fun h => ⟨hp, hc, h.2⟩⟩ this.1 this.2
  ·have := (G.GVspec hw (j := i) hi hx (Or.inl rfl)).1 P hP
   exact Q0b ⟨fun h => h.2.2, fun h => ⟨hp, hc, h⟩⟩ this.1 this.2
  ·have := (G.GVspec hw (j := i + 1) hi hx (Or.inr rfl)).1 P hP
   exact Q0b ⟨fun h => h.2.2, fun h => ⟨hp, hc, h⟩⟩ this.1 this.2
 ·have hno : ∀ P, ¬ TN w col par i x P := fun P h => hex ⟨P, h⟩
  refine ⟨none, False, False, False, False, by tauto, ?_, ?_, ?_, ?_⟩
  ·by_cases h0 : x = 0
   ·simp [h0]
   ·rw [if_neg h0, (G.GHspec hw (z := x - 1) hi hx (Or.inl ⟨by omega, rfl⟩)).2 hno]; simp
  ·by_cases h0 : x + 1 = w
   ·simp [h0]
   ·rw [if_neg h0, (G.GHspec hw (z := x) hi hx (Or.inr ⟨h0, rfl⟩)).2 hno]; simp
  ·rw [(G.GVspec hw (j := i) hi hx (Or.inl rfl)).2 hno]; simp
  ·rw [(G.GVspec hw (j := i + 1) hi hx (Or.inr rfl)).2 hno]; simp
theorem Q57 {w lo hi : ℕ} (hw : 0 < w) (h1 : lo < hi) (h2 : hi < 2 * w) : rho w lo hi < 3 * w := by
 unfold rho; split_ifs <;> omega
theorem Good.legpt (G : Good n w col par) {Q : ℕ × Bool} (hp : Q.1 < w) (hc : col Q ≠ none)
  {π : ℕ} (hπ : π = clo w par Q ∨ π = chi w par Q) {q : ℕ × Bool} (hq : q.1 < w)
  (hqπ : tpos w q = π) : col q ≠ none := by
 have hpp := G.clpar hp hc
 have h1 := Q05 hp
 have h2 := Q05 hpp.1
 have : π = tpos w Q ∨ π = tpos w (par Q) := by unfold clo chi at hπ; omega
 rcases this with h | h
 ·rw [Q8 hq hp (hqπ.trans h)]; exact hc
 ·rw [Q8 hq hpp.1 (hqπ.trans h)]; exact hpp.2
theorem Q5u {w lo hi π : ℕ} (hπ : π = lo ∨ π = hi) {i x : ℕ} (hcp : cpos w π = x)
  (hcond : (π < w ∧ rho w lo hi < i ∧ i ≤ 3 * w) ∨ (w ≤ π ∧ i ≤ rho w lo hi)) : VE w lo hi i x := by
 unfold VE legE
 rcases hπ with rfl | rfl
 ·exact Or.inl ⟨hcp, hcond⟩
 ·exact Or.inr ⟨hcp, hcond⟩
theorem Q2q {w lo hi i x : ℕ} (h : VE w lo hi i x) : ∃ π, (π = lo ∨ π = hi) ∧ cpos w π = x ∧
  ((π < w ∧ rho w lo hi < i ∧ i ≤ 3 * w) ∨ (w ≤ π ∧ i ≤ rho w lo hi)) := by
 unfold VE legE at h
 rcases h with h | h
 ·exact ⟨lo, Or.inl rfl, h⟩
 ·exact ⟨hi, Or.inr rfl, h⟩
theorem Q0x {w x : ℕ} : tpos w ((x, false) : ℕ × Bool) = 2 * w - 1 - x := by simp [tpos]
theorem Q2b {w x : ℕ} : tpos w ((x, true) : ℕ × Bool) = x := by simp [tpos]
theorem Good.bnd0 (G : Good n w col par) (hw : 0 < w) {x : ℕ} (hx : x < w) :
  GV w col par 0 x = col (x, false) := by
 have hx' : ((x, false) : ℕ × Bool).1 < w := hx
 by_cases hc : col (x, false) = none
 ·rw [hc]
  apply Q1f
  rintro Q ⟨hq, hcq, hv⟩
  obtain ⟨π, hπ, hcp, hcond⟩ := Q2q hv
  have b := G.basic hq hcq
  refine G.legpt hq hcq hπ hx' ?_ hc
  rw [Q0x]; unfold cpos at hcp; split_ifs at hcp <;> omega
 ·have hVE : VE w (clo w par (x, false)) (chi w par (x, false)) 0 x := by
   refine Q5u (π := tpos w ((x, false) : ℕ × Bool)) (by unfold clo chi; omega) ?_ ?_
   ·rw [Q28 hx']
   ·right; rw [Q0x]; omega
  have hTN : TN w col par 0 x (x, false) :=
   ⟨hx', hc, Or.inr (Or.inr (Or.inl hVE))⟩
  exact ((G.GVspec hw (i := 0) (j := 0) (by omega) hx (Or.inl rfl)).1 _ hTN).1 ⟨hx', hc, hVE⟩
theorem Good.bndT (G : Good n w col par) (hw : 0 < w) {x : ℕ} (hx : x < w) :
  GV w col par (3 * w) x = col (x, true) := by
 have hx' : ((x, true) : ℕ × Bool).1 < w := hx
 by_cases hc : col (x, true) = none
 ·rw [hc]
  apply Q1f
  rintro Q ⟨hq, hcq, hv⟩
  obtain ⟨π, hπ, hcp, hcond⟩ := Q2q hv
  have b := G.basic hq hcq
  have := Q57 hw b.1 b.2
  refine G.legpt hq hcq hπ hx' ?_ hc
  rw [Q2b]; unfold cpos at hcp; split_ifs at hcp <;> omega
 ·have b := G.basic hx' hc
  have hVE : VE w (clo w par (x, true)) (chi w par (x, true)) (3 * w) x := by
   refine Q5u (π := tpos w ((x, true) : ℕ × Bool)) (by unfold clo chi; omega) ?_ ?_
   ·rw [Q28 hx']
   ·left; rw [Q2b]; have := Q57 hw b.1 b.2; exact ⟨hx, this, le_refl _⟩
  have hTN : TN w col par (3 * w - 1) x (x, true) :=
   ⟨hx', hc, Or.inr (Or.inr (Or.inr (by rwa [show 3 * w - 1 + 1 = 3 * w by omega])))⟩
  exact ((G.GVspec hw (i := 3 * w - 1) (j := 3 * w) (by omega) hx (Or.inr (by omega))).1 _ hTN).1
   ⟨hx', hc, hVE⟩
theorem Good.nontriv (G : Good n w col par) (hw : 0 < w) {x : ℕ} (hx : x < w)
  (hc : col (x, false) ≠ none) (hne : par (x, false) ≠ (x, true)) :
  ∃ i, i ≤ 3 * w ∧ GV w col par i x = none := by
 have hx' : ((x, false) : ℕ × Bool).1 < w := hx
 have b := G.basic hx' hc
 have hr := Q57 hw b.1 b.2
 have hpp := G.clpar hx' hc
 have hVE : VE w (clo w par (x, false)) (chi w par (x, false)) (rho w (clo w par (x, false)) (chi w par (x, false))) x := by
  refine Q5u (π := tpos w ((x, false) : ℕ × Bool)) (by unfold clo chi; omega) ?_ ?_
  ·rw [Q28 hx']
  ·right; rw [Q0x]; omega
 have hTN : TN w col par (rho w (clo w par (x, false)) (chi w par (x, false))) x (x, false) :=
  ⟨hx', hc, Or.inr (Or.inr (Or.inl hVE))⟩
 refine ⟨rho w (clo w par (x, false)) (chi w par (x, false)) + 1, by omega, ?_⟩
 refine ((G.GVspec hw (j := rho w (clo w par (x, false)) (chi w par (x, false)) + 1) hr hx
  (Or.inr rfl)).1 _ hTN).2 ?_
 rintro ⟨_, _, hv⟩
 obtain ⟨π, hπ, hcp, hcond⟩ := Q2q hv
 have h1 := Q05 hx'
 have h2 := Q05 hpp.1
 have ht : tpos w ((x, false) : ℕ × Bool) = 2 * w - 1 - x := Q0x
 have hpar : tpos w (par (x, false)) = x := by
  have b' := b
  unfold clo chi at hπ b'
  unfold cpos at hcp
  split_ifs at hcp <;> omega
 apply hne
 have := Q8 hpp.1 (show ((x, true) : ℕ × Bool).1 < w from hx) (hpar.trans Q2b.symm)
 exact this
open Classical in
theorem core (n w : ℕ) (hw : 0 < w) (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool)
  (G : Good n w col par) :
  ∃ V Hc : ℕ → ℕ → Option (Fin n),
   (∀ i x, i < 3 * w → x < w → ∀ v : Fin n,
    Even ([if x = 0 then none else Hc i (x - 1), if x + 1 = w then none else Hc i x,
     V i x, V (i + 1) x].count (some v))) ∧
   (∀ i x, i < 3 * w → x < w → ∀ a c : Fin n, a ≠ c →
    ¬ (V i x = some a ∧ V (i + 1) x = some a ∧
     (if x = 0 then none else Hc i (x - 1)) = some c ∧
     (if x + 1 = w then none else Hc i x) = some c)) ∧
   (∀ x, x < w → V 0 x = col (x, false) ∧ V (3 * w) x = col (x, true)) ∧
   (∀ x, x < w → col (x, false) ≠ none → par (x, false) ≠ (x, true) →
    ∃ i, i ≤ 3 * w ∧ V i x = none) := by
 refine ⟨GV w col par, GH w col par, ?_, ?_, ?_, ?_⟩
 ·intro i x hi hx v
  obtain ⟨o, A, B, C, D, hp, e1, e2, e3, e4⟩ := G.node hw hi hx
  rw [e1, e2, e3, e4]
  exact cnt4 o A B C D hp v
 ·intro i x hi hx a c hac
  obtain ⟨o, A, B, C, D, hp, e1, e2, e3, e4⟩ := G.node hw hi hx
  rw [e1, e2, e3, e4]
  have key : ∀ (P : Prop) [Decidable P] (z : Fin n), (if P then o else none) = some z → o = some z := by
   intro P _ z h
   by_cases hP : P <;> simp [hP] at h
   exact h
  rintro ⟨h1, _, h3, _⟩
  exact hac (Option.some.inj ((key _ _ h1).symm.trans (key _ _ h3)))
 ·exact fun x hx => ⟨G.bnd0 hw hx, G.bndT hw hx⟩
 ·exact fun x hx hc hne => G.nontriv hw hx hc hne
end
def TypeSol (n w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) : Prop :=
    ∃ (cB cT : ℕ → Option (Fin n)) (pB pT : ℕ → ℕ × Bool),
      let col : ℕ × Bool → Option (Fin n) := fun p => if p.2 then cT p.1 else cB p.1
      let par : ℕ × Bool → ℕ × Bool := fun p => if p.2 then pT p.1 else pB p.1
      (∀ p : ℕ × Bool, p.1 < w → col p ≠ none →
        (par p).1 < w ∧ par p ≠ p ∧ par (par p) = p ∧ col (par p) = col p) ∧
      (∀ p q : ℕ × Bool, p.1 < w → q.1 < w → col p ≠ none → col q ≠ none →
        tpos w p < tpos w q → tpos w q < tpos w (par p) → tpos w (par p) < tpos w (par q) → False) ∧
      (∀ x y, x < w → y < w → u x = u y → r x < r y →
        (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
        (if d x then cT x else cB x) = (if d y then cB y else cT y)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
        (if d x then cB x else cT x) = some (u x)) ∧
      (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
        (if d x then cT x else cB x) = some (u x)) ∧
      (∃ x, x < w ∧ ¬ (cB x = some (u x) ∧ pB x = (x, true)))
def SolP (n w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
    (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool) : Prop :=
  (∀ p : ℕ × Bool, p.1 < w → col p ≠ none →
        (par p).1 < w ∧ par p ≠ p ∧ par (par p) = p ∧ col (par p) = col p) ∧
  (∀ p q : ℕ × Bool, p.1 < w → q.1 < w → col p ≠ none → col q ≠ none →
        tpos w p < tpos w q → tpos w q < tpos w (par p) → tpos w (par p) < tpos w (par q) → False) ∧
  (∀ x y, x < w → y < w → u x = u y → r x < r y →
        (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
        (if d x then col (x, true) else col (x, false)) = (if d y then col (y, false) else col (y, true))) ∧
  (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
        (if d x then col (x, false) else col (x, true)) = some (u x)) ∧
  (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
        (if d x then col (x, true) else col (x, false)) = some (u x)) ∧
  (∃ x, x < w ∧ ¬ (col (x, false) = some (u x) ∧ par (x, false) = (x, true)))
def ReachIn {V : Type*} (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ U ∧ y ∈ U) a b
def PreconnOn {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ReachIn G U a b
def GridCol (n w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) : Prop :=
  ∃ V Hc : ℕ → ℕ → Option (Fin n),
    (∀ i x, i < t → x < w → ∀ v : Fin n,
      Even ([if x = 0 then none else Hc i (x - 1), if x + 1 = w then none else Hc i x,
        V i x, V (i + 1) x].count (some v))) ∧
    (∀ i x, i < t → x < w → ∀ a c : Fin n, a ≠ c →
      ¬ (V i x = some a ∧ V (i + 1) x = some a ∧
        (if x = 0 then none else Hc i (x - 1)) = some c ∧
        (if x + 1 = w then none else Hc i x) = some c)) ∧
    (∀ x y, x < w → y < w → u x = u y → r x < r y →
      (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
      (if d x then V t x else V 0 x) = (if d y then V 0 y else V t y)) ∧
    (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
      (if d x then V 0 x else V t x) = some (u x)) ∧
    (∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
      (if d x then V t x else V 0 x) = some (u x)) ∧
    (∃ i x, i ≤ t ∧ x < w ∧ V i x ≠ some (u x))
def entryV (t : ℕ) (d : ℕ → Bool) (x : ℕ) : ℕ × ℕ := (if d x then 0 else t - 1, x)
def exitV (t : ℕ) (d : ℕ → Bool) (x : ℕ) : ℕ × ℕ := (if d x then t - 1 else 0, x)
def Nxt {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) (x y : ℕ) : Prop :=
  x < w ∧ y < w ∧ u x = u y ∧ r x < r y ∧ ∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)
def GTrel {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.2 = b.2 ∧ a.1 + 1 = b.1) ∨
    ∃ x y, Nxt w u r x y ∧ a = exitV t d x ∧ b = entryV t d y
def GT {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) : SimpleGraph (Fin t × Fin w) where
  Adj a b := a ≠ b ∧ (GTrel w t u d r (a.1.1, a.2.1) (b.1.1, b.2.1) ∨ GTrel w t u d r (b.1.1, b.2.1) (a.1.1, a.2.1))
  symm := by
    first
      | exact ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
      | exact fun a b h => ⟨h.1.symm, h.2.symm⟩
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl
def ChordP {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∃ x y, Nxt w u r x y ∧
    ((p = tpos w (x, d x) ∧ q = tpos w (y, !d y)) ∨ (q = tpos w (x, d x) ∧ p = tpos w (y, !d y)))
def Smooth {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ p' q', ChordP w u d r p p' ∧ ChordP w u d r ((p + 1) % (2 * w)) q' ∧ p' ≠ (p + 1) % (2 * w) ∧
    (q' = (p' + 1) % (2 * w) ∨ p' = (q' + 1) % (2 * w))
def rot (N c x : ℕ) : ℕ := (x + c) % N
def PatV {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (a b : ℕ → ℕ),
    (∀ i, i < t → a i < 2 * w ∧ b i < 2 * w ∧ ChordP w u d r (a i) (b i) ∧
      rot (2 * w) c (a i) + 1 < rot (2 * w) c (b i)) ∧
    (∀ i, i + 1 < t → rot (2 * w) c (b i) < rot (2 * w) c (a (i + 1))) ∧
    (∀ i, i < t → ∀ z, z < 2 * w → rot (2 * w) c (a i) < rot (2 * w) c z → rot (2 * w) c z < rot (2 * w) c (b i) →
      ∃ z', ChordP w u d r z z' ∧
        (rot (2 * w) c z' < rot (2 * w) c (a i) ∨ rot (2 * w) c (b i) < rot (2 * w) c z'))
def PatNC {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (x x' y y' : ℕ → ℕ),
    (∀ k, k < t → x k < 2 * w ∧ x' k < 2 * w ∧ y k < 2 * w ∧ y' k < 2 * w ∧
      ChordP w u d r (x k) (y k) ∧ ChordP w u d r (x' k) (y' k) ∧
      rot (2 * w) c (x k) < rot (2 * w) c (x' k) ∧ rot (2 * w) c (x' k) < rot (2 * w) c (y k) ∧
      rot (2 * w) c (y k) < rot (2 * w) c (y' k)) ∧
    (∀ k, k + 1 < t → rot (2 * w) c (x' k) < rot (2 * w) c (x (k + 1)) ∧
      rot (2 * w) c (y' (k + 1)) < rot (2 * w) c (y k))
def PatTNC {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (x x' y y' : ℕ → ℕ),
    (∀ k, k < t → x k < 2 * w ∧ x' k < 2 * w ∧ y k < 2 * w ∧ y' k < 2 * w ∧
      ChordP w u d r (x k) (y k) ∧ ChordP w u d r (x' k) (y' k) ∧
      rot (2 * w) c (x k) < rot (2 * w) c (x' k) ∧ rot (2 * w) c (y' k) < rot (2 * w) c (y k)) ∧
    (∀ k, k + 1 < t → rot (2 * w) c (x' k) < rot (2 * w) c (x (k + 1)) ∧
      rot (2 * w) c (y k) < rot (2 * w) c (y' (k + 1))) ∧
    (∀ k l, k < t → l < t → rot (2 * w) c (x' k) < rot (2 * w) c (y' l))
def PatZ {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ (c h1 g2 h2 g3 h3 : ℕ) (a z b e : ℕ → ℕ),
    h1 < g2 ∧ h1 < g3 ∧ (h2 < g3 ∨ h3 < g2) ∧
    (∀ i, i < t → a i < 2 * w ∧ z i < 2 * w ∧ b i < 2 * w ∧ e i < 2 * w ∧
      ChordP w u d r (a i) (b i) ∧ ChordP w u d r (z i) (e i) ∧
      rot (2 * w) c (a i) < rot (2 * w) c (z i) ∧ rot (2 * w) c (z i) ≤ h1 ∧
      g2 ≤ rot (2 * w) c (b i) ∧ rot (2 * w) c (b i) ≤ h2 ∧
      g3 ≤ rot (2 * w) c (e i) ∧ rot (2 * w) c (e i) ≤ h3) ∧
    (∀ i, i + 1 < t → rot (2 * w) c (z i) < rot (2 * w) c (a (i + 1))) ∧
    ((∀ i, i + 1 < t → rot (2 * w) c (b i) < rot (2 * w) c (b (i + 1))) ∨
      (∀ i, i + 1 < t → rot (2 * w) c (b (i + 1)) < rot (2 * w) c (b i))) ∧
    ((∀ i, i + 1 < t → rot (2 * w) c (e i) < rot (2 * w) c (e (i + 1))) ∨
      (∀ i, i + 1 < t → rot (2 * w) c (e (i + 1)) < rot (2 * w) c (e i)))
def KModel {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ X : Fin m → Finset (Fin t × Fin w),
    (∀ a, (X a).Nonempty) ∧ (∀ a b, a ≠ b → Disjoint (X a) (X b)) ∧
    (∀ a, PreconnOn (GT w t u d r) (X a)) ∧
    (∀ a b, a ≠ b → ∃ x ∈ X a, ∃ y ∈ X b, (GT w t u d r).Adj x y)
def PatVS {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t s : ℕ) : Prop :=
  ∃ (c : ℕ) (a b : ℕ → ℕ),
    (∀ i, i < t → a i < 2 * w ∧ b i < 2 * w ∧ ChordP w u d r (a i) (b i) ∧
      rot (2 * w) c (a i) + 1 < rot (2 * w) c (b i) ∧ rot (2 * w) c (b i) ≤ rot (2 * w) c (a i) + s + 1) ∧
    (∀ i, i + 1 < t → rot (2 * w) c (b i) < rot (2 * w) c (a (i + 1))) ∧
    (∀ i, i < t → ∀ z, z < 2 * w → rot (2 * w) c (a i) < rot (2 * w) c z → rot (2 * w) c z < rot (2 * w) c (b i) →
      ∃ z', ChordP w u d r z z' ∧
        (rot (2 * w) c z' < rot (2 * w) c (a i) ∨ rot (2 * w) c (b i) < rot (2 * w) c z'))
namespace PClique
open Finset
section ListMenger
variable {V : Type*}
abbrev R (E : Finset (V × V)) : V → V → Prop := fun a b => (a, b) ∈ E
def IsW (E : Finset (V × V)) (A B : Finset V) (l : List V) : Prop :=
  l.IsChain (R E) ∧ ∃ a ∈ A, ∃ b ∈ B, l.head? = some a ∧ l.getLast? = some b
def Sep (E : Finset (V × V)) (A B S : Finset V) : Prop :=
  ∀ l, IsW E A B l → ∃ v ∈ l, v ∈ S
def Fam (E : Finset (V × V)) (A B : Finset V) (k : ℕ) : Prop :=
  ∃ (I : Finset V) (f : V → List V), I.card = k ∧ (∀ i ∈ I, IsW E A B (f i)) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ f i, v ∉ f j
lemma IsW.mono {E E' : Finset (V × V)} (h : E' ⊆ E) {A B : Finset V} {l : List V}
  (hw : IsW E' A B l) : IsW E A B l :=
 ⟨hw.1.imp (fun _ _ hab => h hab), hw.2⟩
lemma Q19 (l1 : List V) (c : V) (l2 : List V) :
  (l1 ++ c :: l2).head? = (l1 ++ [c]).head? := by
 cases l1 <;> simp
lemma Q0m (l1 : List V) (c : V) (l2 : List V) :
  (l1 ++ c :: l2).getLast? = (c :: l2).getLast? := by
 simp [List.getLast?_append, List.getLast?_cons]
lemma pre {r : V → V → Prop} {P : List V} {s v : V} (hc : (P ++ [s]).IsChain r)
  (hv : v ∈ P ++ [s]) :
  ∃ l1, (l1 ++ [v]).IsChain r ∧ (l1 ++ [v]).head? = (P ++ [s]).head? ∧
   (∀ w ∈ l1, w ∈ P) ∧ (v = s ∨ v ∈ P) := by
 rcases List.mem_append.1 hv with hv | hv
 ·obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
  refine ⟨a, ?_, ?_, ?_, Or.inr hv⟩
  ·rw [List.append_assoc, List.cons_append] at hc
   exact (List.isChain_split.1 hc).1
  ·cases a <;> simp
  ·intro w hw
   simp [hw]
 ·grind
lemma Q25 (G : SimpleGraph V) :
  ∀ (l : List V) (a b : V), l.head? = some a → l.getLast? = some b → l.IsChain G.Adj →
   ∃ p : G.Walk a b, p.support = l
 | [], _, _, h, _, _ => by simp at h
 | [c], a, b, h, h', _ => by
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
  subst h
  subst h'
  exact ⟨SimpleGraph.Walk.nil, rfl⟩
 | c :: d :: t, a, b, h, h', hc => by
  simp only [List.head?_cons, Option.some.injEq] at h
  subst h
  rw [List.isChain_cons_cons] at hc
  rw [List.getLast?_cons_cons] at h'
  obtain ⟨q, hq⟩ := Q25 G (d :: t) d b rfl h' hc.2
  exact ⟨SimpleGraph.Walk.cons hc.1 q, by simp [hq]⟩
lemma suf {r : V → V → Prop} {Q : List V} {t v : V} (hc : (t :: Q).IsChain r)
  (hv : v ∈ t :: Q) :
  ∃ m2, (v :: m2).IsChain r ∧ (v :: m2).getLast? = (t :: Q).getLast? ∧
   (∀ w ∈ m2, w ∈ Q) ∧ (v = t ∨ v ∈ Q) := by
 rcases List.mem_cons.1 hv with rfl | hv
 ·grind
 ·obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
  refine ⟨b, ?_, ?_, ?_, Or.inr hv⟩
  ·rw [← List.cons_append] at hc
   exact (List.isChain_split.1 hc).2
  ·rw [← List.cons_append, Q0m]
  ·intro w hw
   simp [hw]
variable [DecidableEq V]
lemma Q1c (X : Finset V) (l : List V) (h : ∃ v ∈ l, v ∈ X) :
  ∃ l1 s l2, l = l1 ++ s :: l2 ∧ s ∈ X ∧ ∀ v ∈ l1, v ∉ X := by
 induction l with
 | nil => simp at h
 | cons a t ih =>
  by_cases ha : a ∈ X
  ·exact ⟨[], a, t, rfl, ha, by simp⟩
  ·have h' : ∃ v ∈ t, v ∈ X := by
    obtain ⟨v, hv, hvX⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv
    ·exact absurd hvX ha
    ·exact ⟨v, hv, hvX⟩
   obtain ⟨l1, s, l2, rfl, hs, h1⟩ := ih h'
   refine ⟨a :: l1, s, l2, rfl, hs, ?_⟩
   intro v hv
   rcases List.mem_cons.1 hv with rfl | hv
   ·exact ha
   ·exact h1 v hv
lemma Q2x (X : Finset V) (l : List V) (h : ∃ v ∈ l, v ∈ X) :
  ∃ l1 s l2, l = l1 ++ s :: l2 ∧ s ∈ X ∧ ∀ v ∈ l2, v ∉ X := by
 obtain ⟨l1, s, l2, h1, hs, h2⟩ := Q1c X l.reverse (by simpa using h)
 refine ⟨l2.reverse, s, l1.reverse, ?_, hs, by simpa using h2⟩
 have h3 := congrArg List.reverse h1
 simpa using h3
lemma Q00 {E : Finset (V × V)} {x y : V} :
  ∀ l : List V, l.IsChain (R (insert (x, y) E)) → x ∉ l.dropLast → l.IsChain (R E)
 | [], _, _ => List.IsChain.nil
 | [a], _, _ => List.isChain_singleton a
 | a :: b :: t, h, hx => by
  rw [List.isChain_cons_cons] at h ⊢
  have e : (a :: b :: t).dropLast = a :: (b :: t).dropLast := rfl
  rw [e, List.mem_cons, not_or] at hx
  refine ⟨?_, Q00 (b :: t) h.2 hx.2⟩
  have h1 := h.1
  simp only [R, mem_insert, Prod.mk.injEq] at h1
  rcases h1 with ⟨h2, -⟩ | h'
  ·grind
  ·exact h'
lemma Q1l {E : Finset (V × V)} {x y : V} :
  ∀ l : List V, l.IsChain (R (insert (x, y) E)) → y ∉ l.tail → l.IsChain (R E)
 | [], _, _ => List.IsChain.nil
 | [a], _, _ => List.isChain_singleton a
 | a :: b :: t, h, hy => by
  rw [List.isChain_cons_cons] at h ⊢
  rw [List.tail_cons, List.mem_cons, not_or] at hy
  refine ⟨?_, Q1l (b :: t) h.2 hy.2⟩
  have h1 := h.1
  simp only [R, mem_insert, Prod.mk.injEq] at h1
  rcases h1 with ⟨-, h2⟩ | h'
  ·grind
  ·exact h'
lemma Q5f (I X : Finset V) (hc : X.card = I.card) (f g : V → List V) (e : V → V)
  (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v ∈ f i, v ∉ f j)
  (h : ∀ i ∈ I, e i ∈ X ∧ e i ∈ g i ∧ ∀ v ∈ g i, v ∈ f i) :
  ∃ inv : V → V, (∀ s ∈ X, inv s ∈ I ∧ e (inv s) = s) ∧
   (∀ s ∈ X, ∀ t ∈ X, s ≠ t → ∀ v ∈ g (inv s), v ∉ g (inv t)) := by
 have hb : Set.InjOn e I := by
  intro i hi j hj hij
  by_contra hne
  have h2 := (h j hj).2.2 _ (h j hj).2.1
  rw [← hij] at h2
  exact hd i hi j hj hne (e i) ((h i hi).2.2 _ (h i hi).2.1) h2
 have he : I.image e = X := by
  apply eq_of_subset_of_card_le
  ·grind
  ·grind
 have hex : ∀ s : V, ∃ i, s ∈ X → i ∈ I ∧ e i = s := by
  intro s
  by_cases hs : s ∈ X
  ·grind
  ·exact ⟨s, fun h => absurd h hs⟩
 choose inv ha using hex
 refine ⟨inv, ha, ?_⟩
 intro s hs t ht hst v hv hv'
 have hne : inv s ≠ inv t := by
  grind
 exact hd _ (ha s hs).1 _ (ha t ht).1 hne v ((h _ (ha s hs).1).2.2 v hv)
  ((h _ (ha t ht).1).2.2 v hv')
lemma Q79 {E : Finset (V × V)} {A X : Finset V} {k : ℕ} (hF : Fam E A X k)
  (hX : X.card = k) :
  ∃ P : V → List V,
   (∀ s ∈ X, (P s ++ [s]).IsChain (R E) ∧ (∃ a ∈ A, (P s ++ [s]).head? = some a) ∧
    ∀ v ∈ P s, v ∉ X) ∧
   (∀ s ∈ X, ∀ t ∈ X, s ≠ t → ∀ v ∈ P s ++ [s], v ∉ P t ++ [t]) := by
 obtain ⟨I, f, hI, hW, hd⟩ := hF
 have hex : ∀ i : V, ∃ (l1 : List V) (s : V), i ∈ I →
   (s ∈ X ∧ (∀ v ∈ l1, v ∉ X) ∧ (l1 ++ [s]).IsChain (R E) ∧
    (∃ a ∈ A, (l1 ++ [s]).head? = some a) ∧ ∀ v ∈ l1 ++ [s], v ∈ f i) := by
  intro i
  by_cases hi : i ∈ I
  ·obtain ⟨hch, a, ha, b, hb, hha, hlb⟩ := hW i hi
   obtain ⟨l1, s, l2, hl, hs, h1⟩ :=
    Q1c X (f i) ⟨b, List.mem_of_getLast? hlb, hb⟩
   refine ⟨l1, s, fun _ => ⟨hs, h1, ?_, ⟨a, ha, ?_⟩, ?_⟩⟩
   ·rw [hl] at hch
    exact (List.isChain_split.1 hch).1
   ·rw [hl, Q19] at hha
    exact hha
   ·intro v hv
    rw [hl]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  ·exact ⟨[], i, fun h => absurd h hi⟩
 choose l1 e hl using hex
 obtain ⟨inv, hc, he⟩ := Q5f I X (hX.trans hI.symm) f (fun i => l1 i ++ [e i]) e hd
  (fun i hi => ⟨(hl i hi).1, by simp, (hl i hi).2.2.2.2⟩)
 refine ⟨fun s => l1 (inv s), ?_, ?_⟩
 ·grind
 ·grind
lemma Q7a {E : Finset (V × V)} {Y B : Finset V} {k : ℕ} (hF : Fam E Y B k)
  (hY : Y.card = k) :
  ∃ Q : V → List V,
   (∀ t ∈ Y, (t :: Q t).IsChain (R E) ∧ (∃ b ∈ B, (t :: Q t).getLast? = some b) ∧
    ∀ v ∈ Q t, v ∉ Y) ∧
   (∀ s ∈ Y, ∀ t ∈ Y, s ≠ t → ∀ v ∈ s :: Q s, v ∉ t :: Q t) := by
 obtain ⟨I, f, hI, hW, hd⟩ := hF
 have hex : ∀ i : V, ∃ (l2 : List V) (s : V), i ∈ I →
   (s ∈ Y ∧ (∀ v ∈ l2, v ∉ Y) ∧ (s :: l2).IsChain (R E) ∧
    (∃ b ∈ B, (s :: l2).getLast? = some b) ∧ ∀ v ∈ s :: l2, v ∈ f i) := by
  intro i
  by_cases hi : i ∈ I
  ·obtain ⟨hch, a, ha, b, hb, hha, hlb⟩ := hW i hi
   obtain ⟨l1, s, l2, hl, hs, h1⟩ :=
    Q2x Y (f i) ⟨a, List.mem_of_head? hha, ha⟩
   refine ⟨l2, s, fun _ => ⟨hs, h1, ?_, ⟨b, hb, ?_⟩, ?_⟩⟩
   ·rw [hl] at hch
    exact (List.isChain_split.1 hch).2
   ·rw [hl, Q0m] at hlb
    exact hlb
   ·intro v hv
    rw [hl]
    simp only [List.mem_append, List.mem_cons] at hv ⊢
    tauto
  ·exact ⟨[], i, fun h => absurd h hi⟩
 choose l2 e hl using hex
 obtain ⟨inv, hc, he⟩ := Q5f I Y (hY.trans hI.symm) f (fun i => e i :: l2 i) e hd
  (fun i hi => ⟨(hl i hi).1, by simp, (hl i hi).2.2.2.2⟩)
 refine ⟨fun s => l2 (inv s), ?_, ?_⟩
 ·grind
 ·grind
theorem Q4e (E : Finset (V × V)) :
  ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep E A B S → k ≤ S.card) → Fam E A B k := by
 induction E using Finset.induction_on with
 | empty =>
  intro A B k hc
  have h1 : Sep (∅ : Finset (V × V)) A B (A ∩ B) := by
   rintro l ⟨hch, a, ha, b, hb, hh, hl⟩
   match l, hch, hh, hl with
   | [], _, hh, _ => simp at hh
   | [c], _, hh, hl =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh
    subst hl
    exact ⟨c, by simp, mem_inter.2 ⟨ha, hb⟩⟩
   | c :: d :: t, hch, _, _ =>
    rw [List.isChain_cons_cons] at hch
    exact absurd hch.1 (by simp [R])
  obtain ⟨I, hI, hk⟩ := exists_subset_card_eq (hc _ h1)
  refine ⟨I, fun v => [v], hk, ?_, ?_⟩
  ·intro i hi
   have h2 := mem_inter.1 (hI hi)
   exact ⟨List.isChain_singleton i, i, h2.1, i, h2.2, rfl, rfl⟩
  ·grind
 | insert e E' _ ih =>
  obtain ⟨x, y⟩ := e
  intro A B k hc
  have hg : E' ⊆ insert (x, y) E' := subset_insert _ _
  by_cases h : ∀ S, Sep E' A B S → k ≤ S.card
  ·obtain ⟨I, f, hI, hW, hd⟩ := ih A B k h
   exact ⟨I, f, hI, fun i hi => (hW i hi).mono hg, hd⟩
  ·push Not at h
   obtain ⟨S, hS, hlt⟩ := h
   have c1 : Sep (insert (x, y) E') A B (insert x S) := by
    rintro l ⟨hch, hab⟩
    by_cases hx : x ∈ l
    ·exact ⟨x, hx, mem_insert_self _ _⟩
    ·obtain ⟨v, hv, hvS⟩ :=
      hS l ⟨Q00 l hch (fun h => hx (List.dropLast_subset l h)), hab⟩
     exact ⟨v, hv, mem_insert_of_mem hvS⟩
   have c2 : Sep (insert (x, y) E') A B (insert y S) := by
    rintro l ⟨hch, hab⟩
    by_cases hy : y ∈ l
    ·exact ⟨y, hy, mem_insert_self _ _⟩
    ·obtain ⟨v, hv, hvS⟩ :=
      hS l ⟨Q1l l hch (fun h => hy (List.mem_of_mem_tail h)), hab⟩
     exact ⟨v, hv, mem_insert_of_mem hvS⟩
   have hxS : x ∉ S := by
    grind
   have hyS : y ∉ S := by
    grind
   have hkS : S.card + 1 = k := by
    grind
   have hX : (insert x S).card = k := by
    grind
   have hY : (insert y S).card = k := by
    grind
   have c3 : ∀ T, Sep E' A (insert x S) T → Sep (insert (x, y) E') A B T := by
    rintro T hT l ⟨hch, a, ha, b, hb, hh, hl⟩
    obtain ⟨l1, s, l2, rfl, hs, h1⟩ :=
     Q1c _ l (c1 l ⟨hch, a, ha, b, hb, hh, hl⟩)
    have hj := (List.isChain_split.1 hch).1
    have hdl : (l1 ++ [s]).dropLast = l1 := by simp
    have he := Q00 _ hj
     (by rw [hdl]; exact fun h => h1 x h (mem_insert_self _ _))
    rw [Q19] at hh
    obtain ⟨v, hv, hvT⟩ := hT (l1 ++ [s]) ⟨he, a, ha, s, hs, hh, by simp⟩
    refine ⟨v, ?_, hvT⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
   have c4 : ∀ T, Sep E' (insert y S) B T → Sep (insert (x, y) E') A B T := by
    rintro T hT l ⟨hch, a, ha, b, hb, hh, hl⟩
    obtain ⟨l1, s, l2, rfl, hs, h1⟩ :=
     Q2x _ l (c2 l ⟨hch, a, ha, b, hb, hh, hl⟩)
    have hj := (List.isChain_split.1 hch).2
    have he := Q1l _ hj
     (by rw [List.tail_cons]; exact fun h => h1 y h (mem_insert_self _ _))
    rw [Q0m] at hl
    obtain ⟨v, hv, hvT⟩ := hT (s :: l2) ⟨he, s, hs, b, hb, rfl, hl⟩
    refine ⟨v, ?_, hvT⟩
    simp only [List.mem_append, List.mem_cons] at hv ⊢
    tauto
   obtain ⟨P, hP, hPd⟩ := Q79 (ih A _ k (fun T hT => hc T (c3 T hT))) hX
   obtain ⟨Q, hQ, hQd⟩ := Q7a (ih _ B k (fun T hT => hc T (c4 T hT))) hY
   have D3 : ∀ s ∈ insert x S, ∀ t ∈ insert y S, ∀ v, v ∈ P s ++ [s] → v ∈ t :: Q t →
     v = s ∧ v = t := by
    intro s hs t ht v hv hv'
    obtain ⟨hPc, ⟨a, ha, hPh⟩, hPX⟩ := hP s hs
    obtain ⟨hQc, ⟨b, hb, hQl⟩, hQY⟩ := hQ t ht
    obtain ⟨l1, ho, hp, hq, hr⟩ := pre hPc hv
    obtain ⟨m2, hu, hz, haa, hac⟩ := suf hQc hv'
    have key : IsW E' A B (l1 ++ v :: m2) :=
     ⟨List.isChain_split.2 ⟨ho, hu⟩, a, ha, b, hb,
      by rw [Q19, hp, hPh], by rw [Q0m, hz, hQl]⟩
    obtain ⟨w, hw, hwS⟩ := hS _ key
    have hwv : w = v := by
     rcases List.mem_append.1 hw with h | h
     ·exact absurd (mem_insert_of_mem hwS) (hPX w (hq w h))
     ·rcases List.mem_cons.1 h with h | h
      ·exact h
      ·exact absurd (mem_insert_of_mem hwS) (hQY w (haa w h))
    rw [hwv] at hwS
    constructor
    ·rcases hr with h | h
     ·exact h
     ·exact absurd (mem_insert_of_mem hwS) (hPX v h)
    ·rcases hac with h | h
     ·exact h
     ·exact absurd (mem_insert_of_mem hwS) (hQY v h)
   let σ : V → V := fun s => if s = x then y else s
   let F : V → List V := fun s => P s ++ (if s = x then x :: y :: Q y else s :: Q s)
   have hσ : ∀ s ∈ insert x S, σ s ∈ insert y S := by
    grind
   have hF : ∀ s, ∀ v ∈ F s, v ∈ P s ++ [s] ∨ v ∈ σ s :: Q (σ s) := by
    grind
   have hn : ∀ s ∈ insert x S, ∀ t ∈ insert x S, s ≠ t → σ s ≠ σ t := by
    grind
   have hσP : ∀ s ∈ insert x S, ∀ t ∈ insert x S, s ≠ t → s ≠ σ t := by
    grind
   refine ⟨insert x S, F, hX, ?_, ?_⟩
   ·intro s hs
    obtain ⟨hPc, ⟨a, ha, hPh⟩, -⟩ := hP s hs
    obtain ⟨hQc, ⟨b, hb, hQl⟩, -⟩ := hQ (σ s) (hσ s hs)
    have hm := hPc.imp (fun u v (hab : R E' u v) => (hg hab : R (insert (x, y) E') u v))
    have hf := hQc.imp (fun u v (hab : R E' u v) => (hg hab : R (insert (x, y) E') u v))
    by_cases h : s = x
    ·have h1 : σ s = y := if_pos h
     have h2 : F s = P s ++ x :: y :: Q y := by simp only [F, h, if_true]
     rw [h1] at hf hQl
     rw [h] at hm hPh
     rw [h2, h]
     refine ⟨List.isChain_split.2 ⟨hm, List.isChain_cons_cons.2
      ⟨mem_insert_self _ _, hf⟩⟩, a, ha, b, hb, ?_, ?_⟩
     ·rw [Q19, hPh]
     ·rw [Q0m, ← hQl]
      simp [List.getLast?_cons_cons]
    ·have h1 : σ s = s := if_neg h
     have h2 : F s = P s ++ s :: Q s := by simp only [F, h, if_false]
     rw [h1] at hf hQl
     rw [h2]
     exact ⟨List.isChain_split.2 ⟨hm, hf⟩, a, ha, b, hb,
      by rw [Q19, hPh], by rw [Q0m, hQl]⟩
   ·intro s hs t ht hst v hv hv'
    rcases hF s v hv with h1 | h1 <;> rcases hF t v hv' with h2 | h2
    ·exact hPd s hs t ht hst v h1 h2
    ·have h3 := D3 s hs (σ t) (hσ t ht) v h1 h2
     exact hσP s hs t ht hst (h3.1.symm.trans h3.2)
    ·have h3 := D3 t ht (σ s) (hσ s hs) v h2 h1
     exact hσP t ht s hs hst.symm (h3.1.symm.trans h3.2)
    ·exact hQd _ (hσ s hs) _ (hσ t ht) (hn s hs t ht hst) v h1 h2
end ListMenger
section LemmaL
variable {V : Type*}
def RIn (adj : V → V → Prop) (U : Finset V) (a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => adj x y ∧ x ∈ U ∧ y ∈ U) a b
def POn (adj : V → V → Prop) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, RIn adj U a b
lemma RIn.mono {adj : V → V → Prop} {U W : Finset V} (h : U ⊆ W) {a b : V}
  (hab : RIn adj U a b) : RIn adj W a b := by
 induction hab with
 | refl => exact Relation.ReflTransGen.refl
 | tail _ hxy ih => exact ih.tail ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩
lemma RIn.symm {adj : V → V → Prop} (hsym : ∀ x y, adj x y → adj y x) {U : Finset V} {a b : V}
  (hab : RIn adj U a b) : RIn adj U b a := by
 induction hab with
 | refl => exact Relation.ReflTransGen.refl
 | tail _ hxy ih => exact Relation.ReflTransGen.head ⟨hsym _ _ hxy.1, hxy.2.2, hxy.2.1⟩ ih
lemma RIn.trans {adj : V → V → Prop} {U : Finset V} {a b c : V}
  (hab : RIn adj U a b) (hbc : RIn adj U b c) : RIn adj U a c :=
 Relation.ReflTransGen.trans hab hbc
lemma RIn.step {adj : V → V → Prop} {U : Finset V} {a b : V}
  (h : adj a b) (ha : a ∈ U) (hb : b ∈ U) : RIn adj U a b :=
 Relation.ReflTransGen.single ⟨h, ha, hb⟩
lemma RIn.rfl' {adj : V → V → Prop} {U : Finset V} {a : V} : RIn adj U a a :=
 Relation.ReflTransGen.refl
lemma Q3m {r : V → V → Prop} {a b : V} (h : ∀ c, r a c → c = a)
  (hab : Relation.ReflTransGen r a b) : b = a := by
 induction hab with
 | refl => rfl
 | tail _ hbc ih =>
  subst ih
  exact h _ hbc
lemma POn.of_hub {adj : V → V → Prop} (hsym : ∀ x y, adj x y → adj y x) {W : Finset V} (c : V)
  (h : ∀ x ∈ W, RIn adj W x c) : POn adj W :=
 fun x hx y hy => (h x hx).trans ((h y hy).symm hsym)
lemma Q3e {r : V → V → Prop} {P : V → Prop} (hr : ∀ x y, r x y → P y) :
  ∀ (l : List V), l.IsChain r → (∀ a, l.head? = some a → P a) → ∀ v ∈ l, P v := by
 intro l
 induction l with
 | nil => simp
 | cons a l ih =>
  intro hc hh v hv
  rcases List.mem_cons.1 hv with rfl | hv
  ·grind
  ·refine ih hc.tail ?_ v hv
   intro b hb
   exact hr a b ((List.isChain_cons.1 hc).1 b hb)
variable [DecidableEq V]
lemma Q5i {adj r : V → V → Prop} (hsym : ∀ x y, adj x y → adj y x) (hE : ∀ x y, r x y → adj x y) :
  ∀ (l : List V), l.IsChain r → POn adj l.toFinset := by
 intro l
 induction l with
 | nil => intro _ a ha; simp at ha
 | cons a l ih =>
  intro hc
  cases l with
  | nil =>
   intro x hx y hy
   simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty,
    or_false] at hx hy
   subst hx; subst hy
   exact RIn.rfl'
  | cons b l =>
   have hab : adj a b := hE _ _ (List.isChain_cons_cons.1 hc).1
   have ih' := ih hc.tail
   have hd : (b :: l).toFinset ⊆ (a :: b :: l).toFinset := by
    aesop
   have hb : b ∈ (b :: l).toFinset := by simp
   apply POn.of_hub hsym b
   intro x hx
   rw [List.toFinset_cons, mem_insert] at hx
   rcases hx with rfl | hx
   ·exact RIn.step hab (by simp) (hd hb)
   ·exact (ih' x hx b hb).mono hd
set_option maxHeartbeats 400000 in
lemma Q77 (adj : V → V → Prop) (hsym : ∀ x y, adj x y → adj y x) (A S S' : Finset V) (hS : S ⊆ A)
  (hS' : S' ⊆ A) (hcard : S'.card = S.card)
  (hno : ∀ A1 A2 : Finset V, A1 ∪ A2 = A → (∀ a ∈ A1 \ A2, ∀ b ∈ A2 \ A1, ¬ adj a b) →
   S ⊆ A1 → S' ⊆ A2 → S.card ≤ (A1 ∩ A2).card) :
  ∃ (R : V → Finset V) (e : V → V),
   (∀ z ∈ S, R z ⊆ A ∧ z ∈ R z ∧ e z ∈ R z ∧ e z ∈ S' ∧ POn adj (R z)) ∧
   (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → Disjoint (R z) (R z')) := by
 classical
 let E : Finset (V × V) := (A ×ˢ A).filter (fun p => adj p.1 p.2)
 have hE : ∀ a b, R E a b ↔ (adj a b ∧ a ∈ A ∧ b ∈ A) := by
  grind
 have hf : Fam E S S' S.card := by
  apply Q4e
  intro Sp hSp
  let C : Finset V := A.filter (fun v => v ∉ Sp ∧ ∃ s ∈ S, s ∉ Sp ∧ RIn adj (A \ Sp) s v)
  have hC : ∀ v, v ∈ C ↔ v ∈ A ∧ v ∉ Sp ∧ ∃ s ∈ S, s ∉ Sp ∧ RIn adj (A \ Sp) s v := by
   intro v; simp [C]
  have h1 := hno (C ∪ (Sp ∩ A)) (A \ C) ?_ ?_ ?_ ?_
  ·refine h1.trans (card_le_card ?_)
   intro x hx
   simp only [mem_inter, mem_union, mem_sdiff] at hx
   rcases hx with ⟨h | h, _, h'⟩
   ·exact absurd h h'
   ·exact h.1
  ·grind
  ·intro a ha b hb hk
   simp only [mem_inter, mem_union, mem_sdiff] at ha hb
   have haC : a ∈ C := by tauto
   have hbA : b ∈ A := hb.1.1
   have hbS : b ∉ Sp := by tauto
   apply hb.1.2
   obtain ⟨haA, haS, s, hs, hsS, hr⟩ := (hC a).1 haC
   refine (hC b).2 ⟨hbA, hbS, s, hs, hsS, hr.trans (RIn.step hk ?_ ?_)⟩ <;>
    simp [*]
  ·intro s hs
   by_cases h : s ∈ Sp
   ·simp [h, hS hs]
   ·have : s ∈ C := (hC s).2 ⟨hS hs, h, s, hs, h, RIn.rfl'⟩
    simp [this]
  ·intro t ht
   rw [mem_sdiff]
   refine ⟨hS' ht, fun htC => ?_⟩
   obtain ⟨_, _, s, hs, hsS, hr⟩ := (hC t).1 htC
   obtain ⟨l, hl, he⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
   have hw : IsW E S S' (s :: l) := by
    refine ⟨hl.imp (fun x y hxy => (hE x y).2 ⟨hxy.1, ?_, ?_⟩), s, hs, t, ht, rfl, ?_⟩
    ·exact (mem_sdiff.1 hxy.2.1).1
    ·exact (mem_sdiff.1 hxy.2.2).1
    ·rw [List.getLast?_eq_some_getLast (by simp), he]
   obtain ⟨v, hv, hvS⟩ := hSp _ hw
   have := Q3e (P := fun v => v ∉ Sp)
    (fun x y hxy => (mem_sdiff.1 hxy.2.2).2) (s :: l) hl
    (fun a ha => by simp at ha; subst ha; exact hsS) v hv
   exact this hvS
 obtain ⟨I, f, hI, hW, hd⟩ := hf
 have hex : ∀ i ∈ I, ∃ a ∈ S, ∃ b ∈ S', (f i).head? = some a ∧ (f i).getLast? = some b :=
  fun i hi => (hW i hi).2
 choose! a ha b hb hh hl using hex
 have hm : Set.InjOn a I := by
  intro i hi j hj hij
  by_contra hne
  exact hd i hi j hj hne (a i) (List.mem_of_mem_head? (hh i hi))
   (hij ▸ List.mem_of_mem_head? (hh j hj))
 have hn : I.image a = S := by
  apply eq_of_subset_of_card_le
  ·grind
  ·grind
 have hg : ∀ z ∈ S, ∃ i ∈ I, a i = z := by
  grind
 choose! g hgI hga using hg
 refine ⟨fun z => (f (g z)).toFinset, fun z => b (g z), ?_, ?_⟩
 ·intro z hz
  have hi := hgI z hz
  have hc := (hW _ hi).1
  refine ⟨?_, ?_, ?_, hb _ hi, ?_⟩
  ·intro v hv
   rw [List.mem_toFinset] at hv
   refine Q3e (P := fun v => v ∈ A) (fun x y hxy => ((hE x y).1 hxy).2.2) _ hc ?_ v hv
   intro a' ha'
   rw [hh _ hi] at ha'
   cases ha'
   exact hS (ha _ hi)
  ·have := List.mem_of_mem_head? (hh _ hi)
   rw [hga z hz] at this
   exact List.mem_toFinset.2 this
  ·rw [List.mem_toFinset]
   exact List.mem_of_getLast? (hl _ hi)
  ·exact Q5i hsym (fun x y hxy => ((hE x y).1 hxy).1) _ hc
 ·intro z hz z' hz' hne
  rw [disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset] at hv hv'
  refine hd _ (hgI z hz) _ (hgI z' hz') (fun h => hne ?_) v hv hv'
  rw [← hga z hz, ← hga z' hz', h]
structure Swarm (adj : V → V → Prop) (U S : Finset V) {q : ℕ} (X : Fin q → Finset V) : Prop where
  sym : ∀ x y, adj x y → adj y x
  SU : S ⊆ U
  XU : ∀ i, X i ⊆ U
  ne : ∀ i, (X i).Nonempty
  dis : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  C1 : ∀ i, POn adj (X i) ∨ ∀ v ∈ X i, ∃ s ∈ X i ∩ S, RIn adj (X i) v s
  C2 : ∀ i j, i ≠ j → (∃ a ∈ X i, ∃ b ∈ X j, adj a b) ∨
    ((X i ∩ S).Nonempty ∧ (X j ∩ S).Nonempty)
def Star (adj : V → V → Prop) (U S : Finset V) {q : ℕ} (X : Fin q → Finset V) : Prop :=
  ∀ A B : Finset V, A ∪ B = U → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b) → S ⊆ A →
    ∀ i, X i ⊆ B \ A → S.card ≤ (A ∩ B).card
def Concl (adj : V → V → Prop) (U S : Finset V) {r : ℕ} (Z : Fin r → Finset V) : Prop :=
  ∃ T : Fin r → Finset V, (∀ j, T j ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ j, POn adj (T j)) ∧ (∀ j, T j ∩ S = Z j) ∧ ∃ x ∈ U, ∀ j, x ∉ T j
set_option maxHeartbeats 400000 in
lemma Q6s {adj : V → V → Prop} {U S : Finset V} {q r : ℕ} {X : Fin q → Finset V}
  (hsw : Swarm adj U S X) (hstar : Star adj U S X) (hq : 2 * S.card + 1 ≤ q)
  (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → adj u v → v ∉ S →
   ¬ ((∃ i, u ∈ X i ∧ v ∈ X i) ∨ (∀ i, u ∉ X i) ∨ (∀ i, v ∉ X i)))
  (Z : Fin r → Finset V) (hZdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
  (hZ : ∀ s, s ∈ S ↔ ∃ j, s ∈ Z j) : Concl adj U S Z := by
 classical
 have hl : ∀ k, ∀ x ∈ X k, x ∉ S → X k = {x} := by
  intro k x hx hxS
  have hh : ∀ c, (adj x c ∧ x ∈ X k ∧ c ∈ X k) → c = x := by
   intro c hc
   by_contra hne
   exact hnc c (hsw.XU k hc.2.2) x (hsw.XU k hx) hne (hsw.sym _ _ hc.1) hxS
    (Or.inl ⟨k, hc.2.2, hx⟩)
  rcases hsw.C1 k with h | h
  ·ext y
   rw [mem_singleton]
   exact ⟨fun hy => Q3m hh (h x hx y hy), fun hy => hy ▸ hx⟩
  ·obtain ⟨s, hs, hr⟩ := h x hx
   have := Q3m hh hr
   subst this
   exact absurd (mem_inter.1 hs).2 hxS
 choose κ hκ using hsw.ne
 have hag : ∀ i j, κ i = κ j → i = j := by
  intro i j h
  by_contra hne
  exact disjoint_left.1 (hsw.dis i j hne) (hκ i) (h ▸ hκ j)
 let F : Finset (Fin q) := univ.filter (fun i => X i ∩ S = ∅)
 have hF : ∀ i, i ∈ F ↔ X i ∩ S = ∅ := by intro i; simp [F]
 have hFS : ∀ i ∈ F, κ i ∉ S := fun i hi hs => by
  have h2 : κ i ∈ X i ∩ S := mem_inter.2 ⟨hκ i, hs⟩
  rw [(hF i).1 hi] at h2
  simp at h2
 have hFX : ∀ i ∈ F, X i = {κ i} := fun i hi => hl i _ (hκ i) (hFS i hi)
 have hae : S.card + 1 ≤ F.card := by
  have hex : ∀ i, ∃ s, i ∉ F → s ∈ X i ∩ S := by
   intro i
   by_cases hi : i ∈ F
   ·exact ⟨κ i, fun h => absurd hi h⟩
   ·grind
  choose σ hσ using hex
  have h1 : Fᶜ.card ≤ S.card := by
   apply card_le_card_of_injOn σ
   ·intro i hi
    have hi : i ∉ F := by simpa using hi
    exact (mem_inter.1 (hσ i hi)).2
   ·intro i hi j hj hij
    have hi : i ∉ F := by simpa using hi
    have hj : j ∉ F := by simpa using hj
    by_contra hne
    have hi' := (mem_inter.1 (hσ i hi)).1
    have hj' := (mem_inter.1 (hσ j hj)).1
    exact disjoint_left.1 (hsw.dis i j hne) hi' (hij ▸ hj')
  have h2 := card_add_card_compl F
  rw [Fintype.card_fin] at h2
  omega
 have hai : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → adj (κ i) (κ j) := by
  intro i hi j hj hne
  rcases hsw.C2 i j hne with ⟨a, ha, b, hb, hab⟩ | ⟨h, _⟩
  ·grind
  ·grind
 let t : S → Finset (Fin q) := fun z => F.filter (fun i => adj z.1 (κ i))
 have hw : ∀ Y : Finset S, Y.card ≤ (Y.biUnion t).card := by
  intro Y
  by_cases hN : F ⊆ Y.biUnion t
  ·have h1 := card_le_card hN
   have h2 := card_le_univ Y
   rw [Fintype.card_coe] at h2
   omega
  ·obtain ⟨i₁, hi₁, ho⟩ := not_subset.1 hN
   obtain ⟨N, hn⟩ : ∃ N, N = Y.biUnion t := ⟨_, rfl⟩
   rw [← hn] at ho ⊢
   let Y' : Finset V := Y.image Subtype.val
   have had : Y'.card = Y.card :=
    card_image_of_injective _ Subtype.val_injective
   have haa : Y' ⊆ S := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.1 hx
    exact z.2
   let KN : Finset V := (F \ N).image κ
   let Kall : Finset V := F.image κ
   have hKN : ∀ x, x ∈ KN ↔ ∃ i, i ∈ F ∧ i ∉ N ∧ κ i = x := by
    intro x
    simp [KN, and_assoc]
   have hf : ∀ x, x ∈ Kall ↔ ∃ i, i ∈ F ∧ κ i = x := by
    intro x
    simp [Kall]
   have haf := hstar (U \ KN) ((S \ Y') ∪ Kall) ?_ ?_ ?_ i₁ ?_
   ·have hg : (U \ KN) ∩ ((S \ Y') ∪ Kall) ⊆ (S \ Y') ∪ N.image κ := by
     intro x hx
     simp only [mem_inter, mem_union, mem_sdiff, hKN, hf,
      mem_image] at hx ⊢
     rcases hx with ⟨⟨_, hx1⟩, hx2 | ⟨i, hi, rfl⟩⟩
     ·exact Or.inl hx2
     ·right
      refine ⟨i, ?_, rfl⟩
      by_contra hiN
      exact hx1 ⟨i, hi, hiN, rfl⟩
    have h1 := card_le_card hg
    have h2 := card_union_le (S \ Y') (N.image κ)
    have h3 : (N.image κ).card ≤ N.card := card_image_le
    have h4 := card_sdiff_add_card_eq_card haa
    omega
   ·ext x
    simp only [mem_union, mem_sdiff, hKN, hf]
    constructor
    ·rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨i, hi, rfl⟩)
     ·exact h
     ·exact hsw.SU h
     ·exact hsw.XU i (hκ i)
    ·intro hx
     by_cases h : ∃ i, i ∈ F ∧ i ∉ N ∧ κ i = x
     ·obtain ⟨i, hi, _, rfl⟩ := h
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
     ·exact Or.inl ⟨hx, h⟩
   ·intro a ha b hb hab
    simp only [mem_union, mem_sdiff, hKN, hf] at ha hb
    obtain ⟨⟨haU, _⟩, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have hbU : b ∈ U := by
     rcases hb1 with h | ⟨i, _, rfl⟩
     ·exact hsw.SU h.1
     ·exact hsw.XU i (hκ i)
    have hac : ∃ i, i ∈ F ∧ i ∉ N ∧ κ i = b := by
     by_contra h
     exact hb2 ⟨hbU, h⟩
    obtain ⟨i, hi, hiN, rfl⟩ := hac
    by_cases haY : a ∈ Y'
    ·obtain ⟨z, hz, rfl⟩ := mem_image.1 haY
     apply hiN
     rw [hn, mem_biUnion]
     exact ⟨z, hz, mem_filter.2 ⟨hi, hab⟩⟩
    ·have haS : a ∉ S := fun h => ha2 (Or.inl ⟨h, haY⟩)
     have hne : κ i ≠ a := fun h => ha2 (Or.inr ⟨i, hi, h⟩)
     have h3 := hnc (κ i) (hsw.XU i (hκ i)) a haU hne (hsw.sym _ _ hab) haS
     have h4 : ∃ k, a ∈ X k := by
      by_contra h
      exact h3 (Or.inr (Or.inr (fun k hk => h ⟨k, hk⟩)))
     obtain ⟨k, hk⟩ := h4
     have hXk := hl k a hk haS
     have hkF : k ∈ F := by
      rw [hF, hXk]
      ext y
      simp only [mem_inter, mem_singleton, notMem_empty, iff_false,
       not_and]
      rintro rfl
      exact haS
     have hka : κ k = a := by
      have := hκ k
      rw [hXk] at this
      simpa using this
     exact ha2 (Or.inr ⟨k, hkF, hka⟩)
   ·intro s hs
    simp only [mem_sdiff, hKN]
    refine ⟨hsw.SU hs, ?_⟩
    rintro ⟨i, hi, _, rfl⟩
    exact hFS i hi hs
   ·rw [hFX i₁ hi₁]
    intro x hx
    rw [mem_singleton] at hx
    subst hx
    simp only [mem_union, mem_sdiff, hKN, hf]
    exact ⟨Or.inr ⟨i₁, hi₁, rfl⟩, fun h => h.2 ⟨i₁, hi₁, ho, rfl⟩⟩
 obtain ⟨μ, hah, hμ⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hw
 have hμF : ∀ z, μ z ∈ F := fun z => (mem_filter.1 (hμ z)).1
 have hp : ∀ z : S, adj z.1 (κ (μ z)) := fun z => (mem_filter.1 (hμ z)).2
 let m : V → V := fun z => if h : z ∈ S then κ (μ ⟨z, h⟩) else z
 have hm : ∀ z (h : z ∈ S), m z = κ (μ ⟨z, h⟩) := fun z h => by simp [m, h]
 have hmS : ∀ z ∈ S, m z ∉ S := fun z h => by rw [hm z h]; exact hFS _ (hμF _)
 have hmU : ∀ z ∈ S, m z ∈ U := fun z h => by rw [hm z h]; exact hsw.XU _ (hκ _)
 have ht : ∀ z ∈ S, adj z (m z) := fun z h => by rw [hm z h]; exact hp ⟨z, h⟩
 have hu : ∀ z ∈ S, ∀ z' ∈ S, m z = m z' → z = z' := by
  grind
 have hv : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → adj (m z) (m z') := by
  grind
 have hZS : ∀ j, Z j ⊆ S := fun j s hs => (hZ s).2 ⟨j, hs⟩
 obtain ⟨i₀, hi₀, haj⟩ : ∃ i ∈ F, ∀ z, μ z ≠ i := by
  by_contra h
  push_neg at h
  have h1 : F ⊆ univ.image μ := by
   intro i hi
   obtain ⟨z, hz⟩ := h i hi
   exact mem_image.2 ⟨z, mem_univ _, hz⟩
  have h2 := card_le_card h1
  have h3 : (univ.image μ).card ≤ (univ : Finset S).card :=
   card_image_le
  rw [card_univ, Fintype.card_coe] at h3
  omega
 refine ⟨fun j => Z j ∪ (Z j).image m, ?_, ?_, ?_, ?_, κ i₀, hsw.XU _ (hκ _), ?_⟩
 ·intro j x hx
  rcases mem_union.1 hx with h | h
  ·exact hsw.SU (hZS j h)
  ·obtain ⟨z, hz, rfl⟩ := mem_image.1 h
   exact hmU z (hZS j hz)
 ·intro i j hij
  rw [disjoint_left]
  intro x hx hx'
  have hd := disjoint_left.1 (hZdis i j hij)
  rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hx' with h' | h'
  ·exact hd h h'
  ·obtain ⟨z, hz, rfl⟩ := mem_image.1 h'
   exact hmS z (hZS j hz) (hZS i h)
  ·obtain ⟨z, hz, rfl⟩ := mem_image.1 h
   exact hmS z (hZS i hz) (hZS j h')
  ·obtain ⟨z, hz, rfl⟩ := mem_image.1 h
   obtain ⟨z', hz', he⟩ := mem_image.1 h'
   have := hu z' (hZS j hz') z (hZS i hz) he
   subst this
   exact hd hz hz'
 ·intro j
  rcases (Z j).eq_empty_or_nonempty with h | ⟨z0, hz0⟩
  ·intro a ha
   simp [h] at ha
  ·have hg : ∀ z ∈ Z j, m z ∈ Z j ∪ (Z j).image m := fun z hz =>
    mem_union.2 (Or.inr (mem_image.2 ⟨z, hz, rfl⟩))
   have hmm : ∀ z ∈ Z j, RIn adj (Z j ∪ (Z j).image m) (m z) (m z0) := by
    intro z hz
    by_cases he : z = z0
    ·subst he
     exact RIn.rfl'
    ·exact RIn.step (hv z (hZS j hz) z0 (hZS j hz0) he) (hg z hz) (hg z0 hz0)
   apply POn.of_hub hsw.sym (m z0)
   intro x hx
   rcases mem_union.1 hx with h | h
   ·exact (RIn.step (ht x (hZS j h)) hx (hg x h)).trans (hmm x h)
   ·obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    exact hmm z hz
 ·grind
 ·grind
set_option maxHeartbeats 400000 in
lemma Q6r {adj : V → V → Prop} {U S : Finset V} {q r : ℕ} {X : Fin q → Finset V}
  (hsw : Swarm adj U S X)
  (hss : ∀ A B : Finset V, A ∪ B = U → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b) → S ⊆ A →
   ∀ i, X i ⊆ B \ A → (A ∩ B).card ≤ S.card → A ⊆ B)
  (u v : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (hadj : adj u v) (hvS : v ∉ S)
  (hc : (∃ i, u ∈ X i ∧ v ∈ X i) ∨ (∀ i, u ∉ X i) ∨ (∀ i, v ∉ X i))
  (Z : Fin r → Finset V)
  (IH : ∀ (adj' : V → V → Prop) (X' : Fin q → Finset V), Swarm adj' (U.erase v) S X' →
   Star adj' (U.erase v) S X' → Concl adj' (U.erase v) S Z) : Concl adj U S Z := by
 classical
 let π : V → V := fun x => if x = v then u else x
 have hπv : π v = u := by simp [π]
 have hπ : ∀ x, x ≠ v → π x = x := fun x hx => by simp [π, hx]
 have hah : ∀ x, π x ≠ v := by
  grind
 have hπU : ∀ x ∈ U, π x ∈ U.erase v := by
  grind
 have hπS : ∀ s ∈ S, π s = s := fun s hs => hπ s (fun h => hvS (h ▸ hs))
 have hm : ∀ y w, π y = w → w ∈ U.erase v → y ∈ U ∧ (y = w ∨ (y = v ∧ w = u)) := by
  grind
 let adj' : V → V → Prop := fun a b => ∃ a' b', π a' = a ∧ π b' = b ∧ adj a' b'
 have hg : ∀ a b, adj a b → adj' (π a) (π b) := fun a b h => ⟨a, b, rfl, rfl, h⟩
 have he : ∀ (W : Finset V) a b, RIn adj W a b → RIn adj' (W.image π) (π a) (π b) := by
  intro W a b hab
  induction hab with
  | refl => exact RIn.rfl'
  | tail _ hxy ih =>
   exact ih.tail ⟨hg _ _ hxy.1, mem_image_of_mem _ hxy.2.1,
    mem_image_of_mem _ hxy.2.2⟩
 have hh : ∀ x i j, x ∈ X i → x ∈ X j → i = j := by
  intro x i j hi hj
  by_contra hne
  exact disjoint_left.1 (hsw.dis i j hne) hi hj
 have hk : ∀ i j, v ∈ X i → u ∈ X j → i = j := by
  grind
 have hac : Swarm adj' (U.erase v) S (fun i => (X i).image π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·rintro x y ⟨a, b, rfl, rfl, h⟩
   exact ⟨b, a, rfl, rfl, hsw.sym _ _ h⟩
  ·intro s hs
   exact mem_erase.2 ⟨fun h => hvS (h ▸ hs), hsw.SU hs⟩
  ·intro i x hx
   obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
   exact hπU y (hsw.XU i hy)
  ·intro i
   exact (hsw.ne i).image π
  ·intro i j hij
   rw [disjoint_left]
   intro w hw hw'
   obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
   obtain ⟨b, hb, hab⟩ := mem_image.1 hw'
   by_cases hav : a = v
   ·by_cases hbv : b = v
    ·exact hij (hh v i j (hav ▸ ha) (hbv ▸ hb))
    ·rw [hav, hπv, hπ b hbv] at hab
     exact hij (hk i j (hav ▸ ha) (hab ▸ hb))
   ·by_cases hbv : b = v
    ·rw [hbv, hπv, hπ a hav] at hab
     exact hij (hk j i (hbv ▸ hb) (hab ▸ ha)).symm
    ·rw [hπ a hav, hπ b hbv] at hab
     exact hij (hh a i j ha (hab ▸ hb))
  ·intro i
   rcases hsw.C1 i with h | h
   ·left
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact he _ _ _ (h a ha b hb)
   ·right
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨s, hs, hr⟩ := h a ha
    have hs' := mem_inter.1 hs
    refine ⟨s, mem_inter.2 ⟨?_, hs'.2⟩, ?_⟩
    ·exact mem_image.2 ⟨s, hs'.1, hπS s hs'.2⟩
    ·have := he _ _ _ hr
     rwa [hπS s hs'.2] at this
  ·intro i j hij
   rcases hsw.C2 i j hij with ⟨a, ha, b, hb, hab⟩ | ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
   ·exact Or.inl ⟨π a, mem_image_of_mem _ ha, π b, mem_image_of_mem _ hb,
     hg a b hab⟩
   ·right
    have h1 := mem_inter.1 hs
    have h2 := mem_inter.1 hs'
    exact ⟨⟨s, mem_inter.2 ⟨mem_image.2 ⟨s, h1.1, hπS s h1.2⟩, h1.2⟩⟩,
     ⟨s', mem_inter.2 ⟨mem_image.2 ⟨s', h2.1, hπS s' h2.2⟩, h2.2⟩⟩⟩
 have hn : Star adj' (U.erase v) S (fun i => (X i).image π) := by
  intro A' B' had hai hae i hXi
  by_contra hlt
  rw [not_le] at hlt
  let A : Finset V := U.filter (fun y => π y ∈ A')
  let B : Finset V := U.filter (fun y => π y ∈ B')
  have hA : ∀ y, y ∈ A ↔ y ∈ U ∧ π y ∈ A' := by intro y; simp [A]
  have hB : ∀ y, y ∈ B ↔ y ∈ U ∧ π y ∈ B' := by intro y; simp [B]
  have hz : A ∩ B ⊆ insert v (A' ∩ B') := by
   intro y hy
   rw [mem_inter, hA, hB] at hy
   rw [mem_insert]
   by_cases hyv : y = v
   ·grind
   ·grind
  have hf : (A ∩ B).card ≤ S.card := by
   have h1 := card_le_card hz
   have h2 := card_insert_le v (A' ∩ B')
   omega
  have hSA : S ⊆ A := by
   intro s hs
   rw [hA, hπS s hs]
   exact ⟨hsw.SU hs, hae hs⟩
  have haf := hss A B ?_ ?_ hSA i ?_ hf
  ·have hSI : S ⊆ A ∩ B := fun s hs => mem_inter.2 ⟨hSA hs, haf (hSA hs)⟩
   have hEq : S = A ∩ B := eq_of_subset_of_card_le hSI hf
   have h3 : S ⊆ A' ∩ B' := by
    intro s hs
    have h4 := hs
    rw [hEq, mem_inter, hA, hB, hπS s hs] at h4
    exact mem_inter.2 ⟨h4.1.2, h4.2.2⟩
   have := card_le_card h3
   omega
  ·ext y
   rw [mem_union, hA, hB]
   constructor
   ·rintro (h | h) <;> exact h.1
   ·intro hy
    have := hπU y hy
    rw [← had, mem_union] at this
    rcases this with h | h
    ·exact Or.inl ⟨hy, h⟩
    ·exact Or.inr ⟨hy, h⟩
  ·grind
  ·intro y hy
   have h1 := mem_sdiff.1 (hXi (mem_image_of_mem π hy))
   rw [mem_sdiff, hA, hB]
   exact ⟨⟨hsw.XU i hy, h1.1⟩, fun h => h1.2 h.2⟩
 obtain ⟨T', ho, hp, hl, haj, x, hxU, hx⟩ := IH adj' _ hac hn
 have hxv : x ≠ v := (mem_erase.1 hxU).1
 refine ⟨fun j => U.filter (fun y => π y ∈ T' j), ?_, ?_, ?_, ?_, x, (mem_erase.1 hxU).2,
  ?_⟩
 ·grind
 ·intro i j hij
  rw [disjoint_left]
  intro y hy hy'
  exact disjoint_left.1 (hp i j hij) (mem_filter.1 hy).2
   (mem_filter.1 hy').2
 ·intro j
  have hT : ∀ y, y ∈ U.filter (fun y => π y ∈ T' j) ↔ y ∈ U ∧ π y ∈ T' j := by
   grind
  have hd : ∀ y, y ∈ U.filter (fun y => π y ∈ T' j) →
    RIn adj (U.filter (fun y => π y ∈ T' j)) y (π y) := by
   intro y hy
   by_cases hyv : y = v
   ·subst hyv
    rw [hπv]
    have h1 := (hT y).1 hy
    rw [hπv] at h1
    refine RIn.step (hsw.sym _ _ hadj) hy ((hT u).2 ⟨hu, ?_⟩)
    rw [hπ u huv]
    exact h1.2
   ·rw [hπ y hyv]
    exact RIn.rfl'
  have haa : ∀ a b, RIn adj' (T' j) a b →
    RIn adj (U.filter (fun y => π y ∈ T' j)) a b := by
   intro a b hab
   induction hab with
   | refl => exact RIn.rfl'
   | tail _ hbc ih =>
    obtain ⟨⟨b', c', hb', hc', hag⟩, hbT, hcT⟩ := hbc
    have h1 := hm b' _ hb' (ho j hbT)
    have h2 := hm c' _ hc' (ho j hcT)
    have hq : b' ∈ U.filter (fun y => π y ∈ T' j) := (hT b').2 ⟨h1.1, hb' ▸ hbT⟩
    have ht : c' ∈ U.filter (fun y => π y ∈ T' j) := (hT c').2 ⟨h2.1, hc' ▸ hcT⟩
    have h3 := (hd b' hq).symm hsw.sym
    have h4 := hd c' ht
    rw [hb'] at h3
    rw [hc'] at h4
    exact (ih.trans h3).trans ((RIn.step hag hq ht).trans h4)
  intro a ha b hb
  exact ((hd a ha).trans (haa _ _ (hl j _ ((hT a).1 ha).2 _ ((hT b).1 hb).2))).trans
   ((hd b hb).symm hsw.sym)
 ·grind
 ·grind
set_option maxHeartbeats 400000 in
lemma Q70 {adj : V → V → Prop} {U S : Finset V} {q r : ℕ} {X : Fin q → Finset V}
  (hsw : Swarm adj U S X) (hstar : Star adj U S X)
  (A B : Finset V) (hAB : A ∪ B = U) (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b) (hSA : S ⊆ A)
  (hcard : (A ∩ B).card = S.card) (i₀ : Fin q) (hi₀ : X i₀ ⊆ B \ A)
  (Z : Fin r → Finset V) (hZdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
  (hZ : ∀ s, s ∈ S ↔ ∃ j, s ∈ Z j)
  (IH : ∀ (X' : Fin q → Finset V) (Z' : Fin r → Finset V), Swarm adj B (A ∩ B) X' →
   Star adj B (A ∩ B) X' → (∀ i j, i ≠ j → Disjoint (Z' i) (Z' j)) →
   (∀ s, s ∈ A ∩ B ↔ ∃ j, s ∈ Z' j) → Concl adj B (A ∩ B) Z') : Concl adj U S Z := by
 classical
 have hAU : A ⊆ U := hAB ▸ subset_union_left
 have hBU : B ⊆ U := hAB ▸ subset_union_right
 have hn : ∀ x ∈ U, x ∈ A ∨ x ∈ B := fun x hx => by
  rw [← hAB] at hx
  exact mem_union.1 hx
 have ho : ∀ a b, a ∈ A → a ∉ B → b ∈ B → b ∉ A → ¬ adj a b := fun a b h1 h2 h3 h4 =>
  hno a (mem_sdiff.2 ⟨h1, h2⟩) b (mem_sdiff.2 ⟨h3, h4⟩)
 have hp : ∀ x y, x ∈ B → y ∈ U → y ∉ B → adj x y → x ∈ A := by
  intro x y hx hy hyB hxy
  by_contra hxA
  have hyA : y ∈ A := (hn y hy).resolve_right hyB
  exact ho y x hyA hyB hx hxA (hsw.sym _ _ hxy)
 obtain ⟨R, e, hR, hc⟩ := Q77 adj hsw.sym A S (A ∩ B) hSA inter_subset_left hcard
  (by
   intro A1 A2 hq haj hS1 hS2
   have hA1 : A1 ⊆ A := hq ▸ subset_union_left
   have h := hstar A1 (A2 ∪ B) (by rw [← union_assoc, hq, hAB]) ?_ hS1 i₀ ?_
   ·refine h.trans (card_le_card ?_)
    intro x hx
    rw [mem_inter, mem_union] at hx
    rcases hx with ⟨h1, h2 | h2⟩
    ·exact mem_inter.2 ⟨h1, h2⟩
    ·exact mem_inter.2 ⟨h1, hS2 (mem_inter.2 ⟨hA1 h1, h2⟩)⟩
   ·grind
   ·intro x hx
    have := mem_sdiff.1 (hi₀ hx)
    exact mem_sdiff.2 ⟨mem_union.2 (Or.inr this.1), fun h => this.2 (hA1 h)⟩)
 have hRS : ∀ z ∈ S, ∀ s ∈ S, s ∈ R z → s = z := by
  intro z hz s hs hsz
  by_contra hne
  exact disjoint_left.1 (hc s hs z hz hne) (hR s hs).2.1 hsz
 have hl : ∀ z ∈ S, ∀ z' ∈ S, e z = e z' → z = z' := by
  intro z hz z' hz' he
  by_contra hne
  exact disjoint_left.1 (hc z hz z' hz' hne) (hR z hz).2.2.1 (he ▸ (hR z' hz').2.2.1)
 have hak : S.image e = A ∩ B := by
  apply eq_of_subset_of_card_le
  ·grind
  ·rw [card_image_of_injOn (fun z hz z' hz' he => hl z hz z' hz' he), hcard]
 have hu : ∀ t ∈ A ∩ B, ∃ z ∈ S, e z = t := by
  grind
 have hal : ∀ z ∈ S, ∀ t ∈ A ∩ B, t ∈ R z → t = e z := by
  intro z hz t ht htz
  obtain ⟨z', hz', rfl⟩ := hu t ht
  by_contra hne
  have hzz : z' ≠ z := fun h => hne (h ▸ rfl)
  exact disjoint_left.1 (hc z' hz' z hz hzz) (hR z' hz').2.2.1 htz
 have key : ∀ i, ∀ v ∈ X i, v ∈ B →
   (∀ s, s ∈ X i → s ∈ A → s ∈ B → ¬ RIn adj (X i ∩ B) v s) →
   X i ⊆ B ∧ ∀ w ∈ X i, RIn adj (X i ∩ B) v w := by
  intro i v hv hvB hns
  have P : ∀ w, RIn adj (X i) v w → w ∈ B ∧ RIn adj (X i ∩ B) v w := by
   intro w hw
   induction hw with
   | refl => exact ⟨hvB, RIn.rfl'⟩
   | @tail b c _ hbc ih =>
    obtain ⟨hbB, hr⟩ := ih
    by_cases hcB : c ∈ B
    ·exact ⟨hcB, hr.trans (RIn.step hbc.1 (mem_inter.2 ⟨hbc.2.1, hbB⟩)
      (mem_inter.2 ⟨hbc.2.2, hcB⟩))⟩
    ·exact absurd hr (hns b hbc.2.1 (hp b c hbB (hsw.XU i hbc.2.2) hcB hbc.1) hbB)
  rcases hsw.C1 i with h | h
  ·exact ⟨fun w hw => (P w (h v hv w hw)).1, fun w hw => (P w (h v hv w hw)).2⟩
  ·obtain ⟨s, hs, hr⟩ := h v hv
   have hs' := mem_inter.1 hs
   have := P s hr
   exact absurd this.2 (hns s hs'.1 (hSA hs'.2) this.1)
 have hf : ∀ i, (∀ s, s ∈ X i → s ∈ A → s ∈ B → False) → ∀ v ∈ X i, v ∈ B →
   X i ⊆ B \ A := by
  grind
 have hg : ∀ i, X i ⊆ B \ A → ∀ j, j ≠ i → ∃ a ∈ X i, ∃ b ∈ X j ∩ B, adj a b := by
  intro i hi j hji
  rcases hsw.C2 i j (Ne.symm hji) with ⟨a, ha, b, hb, hab⟩ | ⟨⟨s, hs⟩, _⟩
  ·have ha' := mem_sdiff.1 (hi ha)
   refine ⟨a, ha, b, mem_inter.2 ⟨hb, ?_⟩, hab⟩
   by_contra hbB
   have hbA : b ∈ A := (hn b (hsw.XU j hb)).resolve_right hbB
   exact ho b a hbA hbB ha'.1 ha'.2 (hsw.sym _ _ hab)
  ·grind
 have hh : ∀ i, (X i ∩ B).Nonempty := by
  intro i
  by_cases hi : i = i₀
  ·obtain ⟨x, hx⟩ := hsw.ne i
   refine ⟨x, mem_inter.2 ⟨hx, ?_⟩⟩
   rw [hi] at hx
   exact (mem_sdiff.1 (hi₀ hx)).1
  ·obtain ⟨a, _, b, hb, _⟩ := hg i₀ hi₀ i hi
   exact ⟨b, hb⟩
 have haf : Swarm adj B (A ∩ B) (fun i => X i ∩ B) := by
  refine ⟨hsw.sym, inter_subset_right, fun i => inter_subset_right, hh, ?_, ?_,
   ?_⟩
  ·intro i j hij
   exact (hsw.dis i j hij).mono inter_subset_left inter_subset_left
  ·intro i
   by_cases h : ∀ v ∈ X i ∩ B, ∃ s ∈ (X i ∩ B) ∩ (A ∩ B), RIn adj (X i ∩ B) v s
   ·exact Or.inr h
   ·left
    push_neg at h
    obtain ⟨v, hv, hvs⟩ := h
    have hv' := mem_inter.1 hv
    have h2 := (key i v hv'.1 hv'.2 (fun s h1 h2 h3 =>
     hvs s (mem_inter.2 ⟨mem_inter.2 ⟨h1, h3⟩, mem_inter.2 ⟨h2, h3⟩⟩))).2
    intro a ha b hb
    exact ((h2 a (mem_inter.1 ha).1).symm hsw.sym).trans (h2 b (mem_inter.1 hb).1)
  ·intro i j hij
   by_cases hi : ∃ s, s ∈ X i ∧ s ∈ A ∧ s ∈ B
   ·by_cases hj : ∃ s, s ∈ X j ∧ s ∈ A ∧ s ∈ B
    ·obtain ⟨s, h1, h2, h3⟩ := hi
     obtain ⟨s', h1', h2', h3'⟩ := hj
     exact Or.inr ⟨⟨s, mem_inter.2 ⟨mem_inter.2 ⟨h1, h3⟩,
      mem_inter.2 ⟨h2, h3⟩⟩⟩, ⟨s', mem_inter.2 ⟨mem_inter.2 ⟨h1', h3'⟩,
      mem_inter.2 ⟨h2', h3'⟩⟩⟩⟩
    ·left
     obtain ⟨v, hv⟩ := hh j
     have hv' := mem_inter.1 hv
     have hjf := hf j (fun s h1 h2 h3 => hj ⟨s, h1, h2, h3⟩) v hv'.1 hv'.2
     obtain ⟨a, ha, b, hb, hab⟩ := hg j hjf i hij
     exact ⟨b, hb, a, mem_inter.2 ⟨ha, (mem_sdiff.1 (hjf ha)).1⟩,
      hsw.sym _ _ hab⟩
   ·left
    obtain ⟨v, hv⟩ := hh i
    have hv' := mem_inter.1 hv
    have hif := hf i (fun s h1 h2 h3 => hi ⟨s, h1, h2, h3⟩) v hv'.1 hv'.2
    obtain ⟨a, ha, b, hb, hab⟩ := hg i hif j (Ne.symm hij)
    exact ⟨a, mem_inter.2 ⟨ha, (mem_sdiff.1 (hif ha)).1⟩, b, hb, hab⟩
 have haa : Star adj B (A ∩ B) (fun i => X i ∩ B) := by
  intro A' B' hk hai hS' i hXi
  have ham : A' ⊆ B := hk ▸ subset_union_left
  have hag : B' ⊆ B := hk ▸ subset_union_right
  obtain ⟨v, hv⟩ := hh i
  have hv' := mem_inter.1 hv
  have hif : X i ⊆ B \ A := by
   refine hf i ?_ v hv'.1 hv'.2
   intro s h1 h2 h3
   exact (mem_sdiff.1 (hXi (mem_inter.2 ⟨h1, h3⟩))).2
    (hS' (mem_inter.2 ⟨h2, h3⟩))
  have h := hstar (A ∪ A') B' (by rw [union_assoc, hk, hAB]) ?_
   (hSA.trans subset_union_left) i ?_
  ·rw [hcard]
   refine h.trans (card_le_card ?_)
   intro x hx
   rw [mem_inter, mem_union] at hx
   rcases hx with ⟨h1 | h1, h2⟩
   ·exact mem_inter.2 ⟨hS' (mem_inter.2 ⟨h1, hag h2⟩), h2⟩
   ·exact mem_inter.2 ⟨h1, h2⟩
  ·grind
  ·grind
 have hZS : ∀ j, Z j ⊆ S := fun j s hs => (hZ s).2 ⟨j, hs⟩
 obtain ⟨T', hac, hd, hm, had, x, hxB, hx⟩ :=
  IH (fun i => X i ∩ B) (fun j => (Z j).image e) haf haa
   (by
    intro i j hij
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ht
    obtain ⟨z', hz', he⟩ := mem_image.1 ht'
    have := hl z' (hZS j hz') z (hZS i hz) he
    subst this
    exact disjoint_left.1 (hZdis i j hij) hz hz')
   (by
    intro t
    constructor
    ·grind
    ·rintro ⟨j, hj⟩
     obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
     exact (hR z (hZS j hz)).2.2.2.1)
 have heT : ∀ j, ∀ z ∈ Z j, e z ∈ T' j := by
  intro j z hz
  have : e z ∈ T' j ∩ (A ∩ B) := by
   rw [had j]
   exact mem_image_of_mem e hz
  exact (mem_inter.1 this).1
 have hRT : ∀ j, ∀ z ∈ S, ∀ w, w ∈ R z → w ∈ T' j → w = e z := by
  grind
 refine ⟨fun j => T' j ∪ (Z j).biUnion R, ?_, ?_, ?_, ?_, x, hBU hxB, ?_⟩
 ·intro j w hw
  rcases mem_union.1 hw with h | h
  ·exact hBU (hac j h)
  ·obtain ⟨z, hz, hwz⟩ := mem_biUnion.1 h
   exact hAU ((hR z (hZS j hz)).1 hwz)
 ·intro i j hij
  rw [disjoint_left]
  intro w hw hw'
  rcases mem_union.1 hw with h | h <;> rcases mem_union.1 hw' with h' | h'
  ·exact disjoint_left.1 (hd i j hij) h h'
  ·obtain ⟨z, hz, hwz⟩ := mem_biUnion.1 h'
   have := hRT i z (hZS j hz) w hwz h
   rw [this] at h
   exact disjoint_left.1 (hd i j hij) h (heT j z hz)
  ·obtain ⟨z, hz, hwz⟩ := mem_biUnion.1 h
   have := hRT j z (hZS i hz) w hwz h'
   rw [this] at h'
   exact disjoint_left.1 (hd i j hij) (heT i z hz) h'
  ·obtain ⟨z, hz, hwz⟩ := mem_biUnion.1 h
   obtain ⟨z', hz', hah⟩ := mem_biUnion.1 h'
   have hne : z ≠ z' := by
    rintro rfl
    exact disjoint_left.1 (hZdis i j hij) hz hz'
   exact disjoint_left.1 (hc z (hZS i hz) z' (hZS j hz') hne) hwz hah
 ·intro j
  have hae : T' j ⊆ T' j ∪ (Z j).biUnion R := subset_union_left
  have hto : ∀ a ∈ T' j ∪ (Z j).biUnion R, ∃ t ∈ T' j,
    RIn adj (T' j ∪ (Z j).biUnion R) a t := by
   intro a ha
   rcases mem_union.1 ha with h | h
   ·exact ⟨a, h, RIn.rfl'⟩
   ·obtain ⟨z, hz, haz⟩ := mem_biUnion.1 h
    have hRz := hR z (hZS j hz)
    refine ⟨e z, heT j z hz, (hRz.2.2.2.2 a haz (e z) hRz.2.2.1).mono ?_⟩
    intro w hw
    exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨z, hz, hw⟩))
  intro a ha b hb
  obtain ⟨t, ht, hat⟩ := hto a ha
  obtain ⟨t', ht', hbt⟩ := hto b hb
  exact (hat.trans ((hm j t ht t' ht').mono hae)).trans (hbt.symm hsw.sym)
 ·intro j
  ext s
  rw [mem_inter, mem_union]
  constructor
  ·rintro ⟨h | h, hsS⟩
   ·have h1 : s ∈ T' j ∩ (A ∩ B) :=
     mem_inter.2 ⟨h, mem_inter.2 ⟨hSA hsS, hac j h⟩⟩
    rw [had j] at h1
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
    have := hRS z (hZS j hz) _ hsS (hR z (hZS j hz)).2.2.1
    rw [this]
    exact hz
   ·obtain ⟨z, hz, hsz⟩ := mem_biUnion.1 h
    have := hRS z (hZS j hz) s hsS hsz
    rw [this]
    exact hz
  ·intro hs
   exact ⟨Or.inr (mem_biUnion.2 ⟨s, hs, (hR s (hZS j hs)).2.1⟩), hZS j hs⟩
 ·grind
theorem Q52 {q r : ℕ} : ∀ (n : ℕ) (adj : V → V → Prop) (U S : Finset V)
  (X : Fin q → Finset V) (Z : Fin r → Finset V), U.card = n → Swarm adj U S X →
  Star adj U S X → 2 * S.card + 1 ≤ q → (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) →
  (∀ s, s ∈ S ↔ ∃ j, s ∈ Z j) → Concl adj U S Z := by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
 intro adj U S X Z hn hsw hb hq hd hZ
 by_cases h1 : ∃ A B : Finset V, A ∪ B = U ∧ (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b) ∧ S ⊆ A ∧
   (A ∩ B).card = S.card ∧ (∃ i, X i ⊆ B \ A) ∧ (A \ B).Nonempty
 ·obtain ⟨A, B, hAB, hno, hSA, hg, ⟨i₀, hi₀⟩, ⟨y, hy⟩⟩ := h1
  refine Q70 hsw hb A B hAB hno hSA hg i₀ hi₀ Z hd hZ ?_
  intro X' Z' he ha hh hZ'
  refine ih B.card ?_ adj B (A ∩ B) X' Z' rfl he ha (by rw [hg]; exact hq) hh hZ'
  rw [← hn]
  apply card_lt_card
  rw [ssubset_iff_of_subset (hAB ▸ subset_union_right)]
  have hy' := mem_sdiff.1 hy
  exact ⟨y, hAB ▸ mem_union_left _ hy'.1, hy'.2⟩
 ·have hss : ∀ A B : Finset V, A ∪ B = U → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b) → S ⊆ A →
    ∀ i, X i ⊆ B \ A → (A ∩ B).card ≤ S.card → A ⊆ B := by
   intro A B hAB hno hSA i hXi hle
   by_contra hi
   apply h1
   refine ⟨A, B, hAB, hno, hSA, le_antisymm hle (hb A B hAB hno hSA i hXi), ⟨i, hXi⟩, ?_⟩
   obtain ⟨x, hx, hx'⟩ := not_subset.1 hi
   exact ⟨x, mem_sdiff.2 ⟨hx, hx'⟩⟩
  by_cases h2 : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ adj u v ∧ v ∉ S ∧
    ((∃ i, u ∈ X i ∧ v ∈ X i) ∨ (∀ i, u ∉ X i) ∨ (∀ i, v ∉ X i))
  ·obtain ⟨u, hu, v, hv, huv, hf, hvS, hc⟩ := h2
   refine Q6r hsw hss u v hu hv huv hf hvS hc Z ?_
   intro adj' X' he ha
   exact ih (U.erase v).card (by rw [← hn]; exact card_erase_lt_of_mem hv) adj' _ S X' Z
    rfl he ha hq hd hZ
  ·refine Q6s hsw hb hq ?_ Z hd hZ
   intro u hu v hv huv hf hvS hc
   exact h2 ⟨u, hu, v, hv, huv, hf, hvS, hc⟩
end LemmaL
lemma Q49 {V : Type*} [DecidableEq V] {adj : V → V → Prop} {A B U : Finset V}
  (hAB : ∀ v, v ∈ A ∨ v ∈ B) (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ adj a b)
  (hsym : ∀ x y, adj x y → adj y x) {v w : V} (h : RIn adj U v w) :
  v ∈ B → v ∈ U → w ∉ B → ∃ s ∈ (U ∩ B) ∩ (A ∩ B), RIn adj (U ∩ B) v s := by
 unfold RIn at h
 induction h using Relation.ReflTransGen.head_induction_on with
 | refl => intro hv _ hw; exact absurd hv hw
 | @head x y hxy _ ih =>
  intro hv hvU hw
  by_cases hxA : x ∈ A
  ·exact ⟨x, by simp [hv, hvU, hxA], RIn.rfl'⟩
  ·have hyB : y ∈ B := by
    rcases hAB y with hy | hy
    ·by_contra hyB
     exact hno y (by simp [hy, hyB]) x (by simp [hv, hxA]) (hsym _ _ hxy.1)
    ·exact hy
   obtain ⟨s, hs, hr⟩ := ih hyB hxy.2.2 hw
   exact ⟨s, hs, (RIn.step hxy.1 (by simp [hv, hvU]) (by simp [hyB, hxy.2.2])).trans hr⟩
lemma Q3a {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) {a b : V}
  (ha : a ∈ U) (h : ReachIn G U a b) : ∃ w : G.Walk a b, ∀ v ∈ w.support, v ∈ U := by
 unfold ReachIn at h
 induction h with
 | refl => exact ⟨SimpleGraph.Walk.nil, by simp [ha]⟩
 | tail _ hxy ih =>
  obtain ⟨w, hw⟩ := ih
  refine ⟨w.concat hxy.1, ?_⟩
  intro v hv
  simp only [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.mem_append,
   List.mem_singleton] at hv
  rcases hv with h | rfl
  ·grind
  ·grind
lemma Q4l {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B Pi T Γ : Finset V)
  (hAB : ∀ v, v ∈ A ∨ v ∈ B) (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
  (hT : PreconnOn G T) (hTΓ : T ⊆ Γ) (hPΓ : ∀ v ∈ Pi, v ∈ A → v ∈ Γ)
  (hST : ∀ v ∈ Pi, v ∈ A → v ∈ B → v ∈ T) :
  ∀ {a b : V} (w : G.Walk a b), (∀ v ∈ w.support, v ∈ Pi) → b ∈ A →
   (a ∈ A → ReachIn G Γ a b) ∧ (a ∉ A → ∃ u ∈ T, ReachIn G Γ u b) := by
 intro a b w
 induction w with
 | nil => intro _ hb; exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd hb h⟩
 | @cons a c b hac w ih =>
  intro hd hb
  have haP : a ∈ Pi := hd a (by simp)
  have hcP : c ∈ Pi := hd c (by simp)
  obtain ⟨ih1, ih2⟩ := ih (fun v hv => hd v (by simp [hv])) hb
  by_cases hc : c ∈ A
  ·constructor
   ·intro ha
    exact Relation.ReflTransGen.head ⟨hac, hPΓ a haP ha, hPΓ c hcP hc⟩ (ih1 hc)
   ·intro ha
    have haB : a ∈ B := (hAB a).resolve_left ha
    have hcB : c ∈ B := by
     by_contra hcB
     exact hno c (by simp [hc, hcB]) a (by simp [ha, haB]) hac.symm
    exact ⟨c, hST c hcP hc hcB, ih1 hc⟩
  ·obtain ⟨u, hu, hr⟩ := ih2 hc
   constructor
   ·intro ha
    have hcB : c ∈ B := (hAB c).resolve_left hc
    have haB : a ∈ B := by
     grind
    have haT := hST a haP ha haB
    have h1 : ReachIn G Γ a u := RIn.mono (adj := G.Adj) hTΓ (hT a haT u hu)
    exact Relation.ReflTransGen.trans h1 hr
   ·intro _
    exact ⟨u, hu, hr⟩
def SepP {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Zt : Finset V) {m : ℕ}
    (X : Fin m → Finset V) (A B : Finset V) : Prop :=
  (∀ v, v ∈ A ∨ v ∈ B) ∧ (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) ∧ Zt ⊆ A ∧ ∃ i, X i ⊆ B \ A
set_option maxHeartbeats 400000 in
theorem Q7d {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  {ι : Type} [Fintype ι] (s e : ι → V) (p : ∀ i, G.Walk (s i) (e i))
  (hp : ∀ i, (p i).IsPath) (hse : ∀ i, s i ≠ e i)
  (hdis : ∀ i j, i ≠ j → ∀ v, v ∈ (p i).support → v ∉ (p j).support)
  (hcov : ∀ v, ∃ i, v ∈ (p i).support)
  (m : ℕ) (hm : 4 * Fintype.card ι + 1 ≤ m) (X : Fin m → Finset V)
  (hXne : ∀ a, (X a).Nonempty) (hXdis : ∀ a b, a ≠ b → Disjoint (X a) (X b))
  (hXconn : ∀ a, PreconnOn G (X a))
  (hXadj : ∀ a b, a ≠ b → ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y) :
  ∃ (x0 : V) (p' : ∀ i, G.Walk (s i) (e i)), (∀ i, (p' i).IsPath) ∧
   (∀ i j, i ≠ j → ∀ v, v ∈ (p' i).support → v ∉ (p' j).support) ∧ ∀ i, x0 ∉ (p' i).support := by
 classical
 obtain ⟨Zt, hZt, hsZ, heZ⟩ : ∃ Zt : Finset V, Zt.card ≤ 2 * Fintype.card ι ∧ (∀ i, s i ∈ Zt) ∧
   ∀ i, e i ∈ Zt := by
  refine ⟨univ.image s ∪ univ.image e, ?_, fun i => by simp, fun i => by simp⟩
  calc (univ.image s ∪ univ.image e).card
    ≤ (univ.image s).card + (univ.image e).card := card_union_le _ _
   _ ≤ Fintype.card ι + Fintype.card ι :=
    Nat.add_le_add card_image_le card_image_le
   _ = 2 * Fintype.card ι := by ring
 have hP0 : SepP G Zt X Zt univ := by
  have h0 : ∃ i0, Disjoint (X i0) Zt := by
   by_contra hs
   have hf : ∀ a, ∃ z, z ∈ X a ∧ z ∈ Zt := fun a => by
    have h := not_exists.1 hs a
    rw [not_disjoint_iff] at h
    exact h
   choose f hfX hfZ using hf
   have ht : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact disjoint_left.1 (hXdis a b hne) (hfX a) (hab ▸ hfX b)
   have h := card_le_card_of_injOn (s := (univ : Finset (Fin m))) (t := Zt) f
    (fun a _ => hfZ a) ht.injOn
   simp only [card_univ, Fintype.card_fin] at h
   omega
  obtain ⟨i0, hi0⟩ := h0
  exact ⟨fun v => Or.inr (mem_univ _), by simp, subset_rfl, i0,
   fun x hx => by simp [disjoint_left.1 hi0 hx]⟩
 have hex : ∃ n, ∃ A B, SepP G Zt X A B ∧ (A ∩ B).card = n := ⟨_, _, _, hP0, rfl⟩
 obtain ⟨A, B, ⟨hAB, hno, hZA, i0, hi0⟩, hn⟩ := Nat.find_spec hex
 have hh : ∀ A' B', SepP G Zt X A' B' → (A ∩ B).card ≤ (A' ∩ B').card := fun A' B' h => by
  rw [hn]
  exact Nat.find_min' hex ⟨A', B', h, rfl⟩
 have had : (A ∩ B).card ≤ 2 * Fintype.card ι :=
  ((hh _ _ hP0).trans (card_le_card inter_subset_left)).trans hZt
 have he : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
 have hnb : ∀ x y, G.Adj x y → y ∈ B → y ∉ A → x ∈ B := by
  grind
 have hXB : ∀ i, (X i ∩ B).Nonempty := by
  intro i
  by_cases hi : i = i0
  ·subst hi
   obtain ⟨x, hx⟩ := hXne i
   exact ⟨x, mem_inter.2 ⟨hx, (mem_sdiff.1 (hi0 hx)).1⟩⟩
  ·obtain ⟨x, hx, y, hy, hxy⟩ := hXadj i i0 hi
   have h := mem_sdiff.1 (hi0 hy)
   exact ⟨x, mem_inter.2 ⟨hx, hnb x y hxy h.1 h.2⟩⟩
 have hg : ∀ i, X i ∩ (A ∩ B) = ∅ → X i ⊆ B \ A := by
  intro i hi
  obtain ⟨v, hv⟩ := hXB i
  rw [mem_inter] at hv
  have hc : X i ⊆ B := by
   intro w hw
   by_contra hwB
   obtain ⟨z, hz, _⟩ := Q49 (adj := G.Adj) hAB hno he (hXconn i v hv.1 w hw) hv.2 hv.1 hwB
   have h : z ∈ X i ∩ (A ∩ B) := by
    simp only [mem_inter] at hz ⊢
    tauto
   rw [hi] at h
   simp at h
  intro w hw
  refine mem_sdiff.2 ⟨hc hw, fun hwA => ?_⟩
  have h : w ∈ X i ∩ (A ∩ B) := by simp [hw, hwA, hc hw]
  rw [hi] at h
  simp at h
 have hsw : Swarm G.Adj B (A ∩ B) (fun i => X i ∩ B) := by
  refine ⟨he, inter_subset_right, fun i => inter_subset_right, hXB, ?_, ?_, ?_⟩
  ·intro i j hij
   exact (hXdis i j hij).mono inter_subset_left inter_subset_left
  ·intro i
   by_cases hi : X i ⊆ B
   ·left
    show POn G.Adj (X i ∩ B)
    rw [inter_eq_left.2 hi]
    exact hXconn i
   ·right
    obtain ⟨w, hw, hwB⟩ := not_subset.1 hi
    intro v hv
    rw [mem_inter] at hv
    exact Q49 (adj := G.Adj) hAB hno he (hXconn i v hv.1 w hw) hv.2 hv.1 hwB
  ·have key : ∀ i j, i ≠ j → X i ∩ (A ∩ B) = ∅ → ∃ a ∈ X i ∩ B, ∃ b ∈ X j ∩ B, G.Adj a b := by
    intro i j hij hi
    obtain ⟨x, hx, y, hy, hxy⟩ := hXadj i j hij
    have hxx := mem_sdiff.1 (hg i hi hx)
    exact ⟨x, mem_inter.2 ⟨hx, hxx.1⟩, y,
     mem_inter.2 ⟨hy, hnb y x hxy.symm hxx.1 hxx.2⟩, hxy⟩
   have ne' : ∀ i, X i ∩ (A ∩ B) ≠ ∅ → (X i ∩ B ∩ (A ∩ B)).Nonempty := by
    intro i hi
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hi
    refine ⟨z, ?_⟩
    simp only [mem_inter] at hz ⊢
    tauto
   intro i j hij
   by_cases hi : X i ∩ (A ∩ B) = ∅
   ·exact Or.inl (key i j hij hi)
   ·by_cases hj : X j ∩ (A ∩ B) = ∅
    ·obtain ⟨b, hb, a, ha, hba⟩ := key j i (Ne.symm hij) hj
     exact Or.inl ⟨a, ha, b, hb, hba.symm⟩
    ·exact Or.inr ⟨ne' i hi, ne' j hj⟩
 have hst : Star G.Adj B (A ∩ B) (fun i => X i ∩ B) := by
  intro A' B' hu hae haa i hXi
  have haf : B' ⊆ B := hu ▸ subset_union_right
  have hag : X i ⊆ B \ A := by
   apply hg
   rw [eq_empty_iff_forall_notMem]
   intro v hv
   simp only [mem_inter] at hv
   have h1 := mem_sdiff.1 (hXi (mem_inter.2 ⟨hv.1, hv.2.2⟩))
   exact h1.2 (haa (mem_inter.2 hv.2))
  have hP : SepP G Zt X (A ∪ A') B' := by
   refine ⟨?_, ?_, hZA.trans subset_union_left, i, ?_⟩
   ·grind
   ·grind
   ·grind
  refine (hh _ _ hP).trans (card_le_card ?_)
  intro v hv
  simp only [mem_inter, mem_union] at hv ⊢
  rcases hv.1 with h | h
  ·grind
  ·grind
 let eq := Fintype.equivFin ι
 have hes : ∀ i, eq.symm (eq i) = i := fun i => Equiv.symm_apply_apply _ _
 obtain ⟨Z, hd⟩ : ∃ Z : Fin (Fintype.card ι) → Finset V,
   ∀ j v, v ∈ Z j ↔ v ∈ (p (eq.symm j)).support ∧ v ∈ A ∧ v ∈ B :=
  ⟨fun j => (p (eq.symm j)).support.toFinset ∩ (A ∩ B), by simp⟩
 have ho : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
  intro i j hij
  rw [disjoint_left]
  intro v hv hv'
  exact hdis (eq.symm i) (eq.symm j) (fun h => hij (eq.symm.injective h)) v
   ((hd i v).1 hv).1 ((hd j v).1 hv').1
 have hZ : ∀ z, z ∈ A ∩ B ↔ ∃ j, z ∈ Z j := by
  intro z
  constructor
  ·intro hz
   obtain ⟨i, hi⟩ := hcov z
   rw [mem_inter] at hz
   exact ⟨eq i, (hd _ z).2 ⟨by rw [hes]; exact hi, hz.1, hz.2⟩⟩
  ·grind
 obtain ⟨T, hTB, hq, hk, hTS, x0, hah, hx0⟩ :=
  Q52 B.card G.Adj B (A ∩ B) (fun i => X i ∩ B) Z rfl hsw hst (by omega) ho hZ
 have hST : ∀ i, ∀ v ∈ (p i).support.toFinset, v ∈ A → v ∈ B → v ∈ T (eq i) := by
  intro i v hv hvA hvB
  have h : v ∈ Z (eq i) := (hd _ v).2 ⟨by rw [hes]; exact List.mem_toFinset.1 hv, hvA, hvB⟩
  rw [← hTS] at h
  exact (mem_inter.1 h).1
 have hTP : ∀ i v, v ∈ T (eq i) → v ∈ A → v ∈ (p i).support := by
  grind
 obtain ⟨Γ, hΓ⟩ : ∃ Γ : ι → Finset V,
   ∀ i v, v ∈ Γ i ↔ (v ∈ (p i).support ∧ v ∈ A) ∨ v ∈ T (eq i) :=
  ⟨fun i => ((p i).support.toFinset ∩ A) ∪ T (eq i), by simp⟩
 have hsΓ : ∀ i, s i ∈ Γ i := fun i => (hΓ i _).2 (Or.inl ⟨by simp, hZA (hsZ i)⟩)
 have hl : ∀ i, ReachIn G (Γ i) (s i) (e i) := fun i =>
  (Q4l G A B (p i).support.toFinset (T (eq i)) (Γ i) hAB hno (hk _)
   (fun v hv => (hΓ i v).2 (Or.inr hv))
   (fun v hv hA => (hΓ i v).2 (Or.inl ⟨List.mem_toFinset.1 hv, hA⟩)) (hST i) (p i)
   (fun v hv => List.mem_toFinset.2 hv) (hZA (heZ i))).1 (hZA (hsZ i))
 have hr : ∀ i j, i ≠ j → ∀ v, v ∈ Γ i → v ∉ Γ j := by
  intro i j hij v hvi hvj
  rcases (hΓ i v).1 hvi with h | h <;> rcases (hΓ j v).1 hvj with h' | h'
  ·grind
  ·grind
  ·grind
  ·exact disjoint_left.1 (hq (eq i) (eq j) (fun h => hij (eq.injective h))) h h'
 have hac : ∀ i, x0 ∉ Γ i := by
  grind
 choose w hw using fun i => Q3a G (Γ i) (hsΓ i) (hl i)
 have hc : ∀ i v, v ∈ ((w i).bypass).support → v ∈ Γ i := fun i v hv =>
  hw i v ((w i).support_bypass_subset_support hv)
 exact ⟨x0, fun i => (w i).bypass, fun i => (w i).bypass_isPath,
  fun i j hij v hv hv' => hr i j hij v (hc i v hv) (hc j v hv'),
  fun i hi => hac i (hc i x0 hi)⟩
theorem Q4k {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s e : V} (q : G.Walk s e)
  (hq : q.IsPath) (a : V) :
  Even ((univ.filter (fun b => s(a,b) ∈ q.edges)).card + (if a = s then 1 else 0) +
   (if a = e then 1 else 0)) := by
 induction q with
 | @nil u =>
  by_cases h : a = u <;> simp [h]
 | @cons u v e' h q ih =>
  rw [SimpleGraph.Walk.cons_isPath_iff] at hq
  have ih := ih hq.1
  have hu := hq.2
  have hnb : ∀ b, s(a,b) ∈ q.edges → a ∈ q.support := fun b hb =>
   q.fst_mem_support_of_mem_edges hb
  by_cases hau : a = u
  ·subst hau
   have hT : (univ.filter (fun b => s(a,b) ∈ (SimpleGraph.Walk.cons h q).edges)) = {v} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.Walk.edges_cons,
     List.mem_cons, mem_singleton]
    constructor
    ·rintro (hb | hb)
     ·rcases Sym2.eq_iff.mp hb with ⟨_, rfl⟩ | ⟨h1, _⟩
      ·rfl
      ·exact absurd (h1 ▸ h.ne) (by simp)
     ·exact absurd (hnb b hb) hu
    ·rintro rfl; simp
   have hne : a ≠ e' := fun h' => hu (h' ▸ q.end_mem_support)
   rw [hT]; simp [hne]
  ·by_cases hav : a = v
   ·subst hav
    have hT : (univ.filter (fun b => s(a,b) ∈ (SimpleGraph.Walk.cons h q).edges)) =
      insert u (univ.filter (fun b => s(a,b) ∈ q.edges)) := by
     aesop
    have hn : u ∉ (univ.filter (fun b => s(a,b) ∈ q.edges)) := by
     simp only [mem_filter, mem_univ, true_and]
     intro hb
     exact hu (q.snd_mem_support_of_mem_edges hb)
    rw [hT, card_insert_of_notMem hn]
    simp only [hau, if_false] at *
    simp at ih ⊢
    rw [add_comm] at ih ⊢
    convert ih using 2 <;> omega
   ·have hT : (univ.filter (fun b => s(a,b) ∈ (SimpleGraph.Walk.cons h q).edges)) =
      (univ.filter (fun b => s(a,b) ∈ q.edges)) := by
     ext b
     simp only [mem_filter, mem_univ, true_and, SimpleGraph.Walk.edges_cons,
      List.mem_cons]
     constructor
     ·rintro (hb | hb)
      ·rcases Sym2.eq_iff.mp hb with ⟨h1, _⟩ | ⟨h1, _⟩
       ·exact absurd h1 hau
       ·exact absurd h1 hav
      ·exact hb
     ·exact Or.inr
    rw [hT]
    simpa [hau, hav] using ih
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
def isL (a b : Fin t × Fin w) : Prop := b.1.1 = a.1.1 ∧ b.2.1 + 1 = a.2.1
def isR (a b : Fin t × Fin w) : Prop := b.1.1 = a.1.1 ∧ a.2.1 + 1 = b.2.1
def isU (a b : Fin t × Fin w) : Prop := b.2.1 = a.2.1 ∧ b.1.1 + 1 = a.1.1
def isD (a b : Fin t × Fin w) : Prop := b.2.1 = a.2.1 ∧ a.1.1 + 1 = b.1.1
def Ch (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (a b : Fin t × Fin w) : Prop :=
  ∃ x y, Nxt w u r x y ∧ (a.1.1, a.2.1) = exitV t d x ∧ (b.1.1, b.2.1) = entryV t d y
def ChS (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (a b : Fin t × Fin w) : Prop :=
  Ch u d r a b ∨ Ch u d r b a
theorem Q5h {a b : Fin t × Fin w} (h : (GT w t u d r).Adj a b) :
  isL a b ∨ isR a b ∨ isU a b ∨ isD a b ∨ ChS u d r a b := by
 obtain ⟨_, h | h⟩ := h
 ·rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  ·exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
  ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
 ·rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  ·exact Or.inl ⟨h1, h2⟩
  ·exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
theorem Q9 (ht : 2 ≤ t) (x y : ℕ) : exitV t d x ≠ entryV t d y := by
 intro h
 simp only [exitV, entryV, Prod.mk.injEq] at h
 obtain ⟨h1, h2⟩ := h
 subst h2
 split_ifs at h1 <;> omega
theorem Q10 (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  {x y y' : ℕ} (h : Nxt w u r x y) (h' : Nxt w u r x y') : y = y' := by
 by_contra hne
 obtain ⟨hx, hy, hu, hr, hz⟩ := h
 obtain ⟨_, hy', hu', hr', hz'⟩ := h'
 have := hinj y y' hy hy' hne (hu.symm.trans hu')
 rcases lt_or_gt_of_ne this with hl | hl
 ·grind
 ·grind
theorem Q0z (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  {x x' y : ℕ} (h : Nxt w u r x y) (h' : Nxt w u r x' y) : x = x' := by
 by_contra hne
 obtain ⟨hx, hy, hu, hr, hz⟩ := h
 obtain ⟨hx', _, hu', hr', hz'⟩ := h'
 have := hinj x x' hx hx' hne (hu.trans hu'.symm)
 rcases lt_or_gt_of_ne this with hl | hl
 ·grind
 ·grind
theorem Q5y (hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1)) {a b : Fin t × Fin w}
  (h : Ch u d r a b) :
  a.2.1 ≠ b.2.1 ∧ a.2.1 + 1 ≠ b.2.1 ∧ b.2.1 + 1 ≠ a.2.1 := by
 obtain ⟨x, y, ⟨hx, hy, hu, hr, _⟩, ha, hb⟩ := h
 simp only [exitV, entryV, Prod.mk.injEq] at ha hb
 have h1 : a.2.1 = x := ha.2
 have h2 : b.2.1 = y := hb.2
 rw [h1, h2]
 refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
 ·grind
 ·grind
 ·grind
theorem Qv (hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1)) {a b : Fin t × Fin w}
  (h : ChS u d r a b) : ¬ (isL a b ∨ isR a b ∨ isU a b ∨ isD a b) := by
 have : a.2.1 ≠ b.2.1 ∧ a.2.1 + 1 ≠ b.2.1 ∧ b.2.1 + 1 ≠ a.2.1 := by
  rcases h with h | h
  ·exact Q5y hnadj h
  ·have := Q5y hnadj h
   exact ⟨fun e => this.1 e.symm, this.2.2, this.2.1⟩
 unfold isL isR isU isD
 omega
theorem Q4v (ht : 2 ≤ t) (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  {a b b' : Fin t × Fin w} (h : ChS u d r a b) (h' : ChS u d r a b') : b = b' := by
 rcases h with ⟨x, y, hxy, ha, hb⟩ | ⟨x, y, hxy, hb, ha⟩ <;>
 rcases h' with ⟨x', y', hc, ha', hb'⟩ | ⟨x', y', hc, hb', ha'⟩
 ·have hx : x = x' := by
   have := ha.symm.trans ha'
   simp only [exitV, Prod.mk.injEq] at this; exact this.2
  subst hx
  have := Q10 hinj hxy hc
  subst this
  have := hb.trans hb'.symm
  exact Prod.ext (Fin.ext (by simpa using congrArg Prod.fst this))
   (Fin.ext (by simpa using congrArg Prod.snd this))
 ·exact absurd (ha.symm.trans ha') (Q9 ht _ _)
 ·exact absurd (ha'.symm.trans ha) (Q9 ht _ _)
 ·have hy : y = y' := by
   have := ha.symm.trans ha'
   simp only [entryV, Prod.mk.injEq] at this; exact this.2
  subst hy
  have := Q0z hinj hxy hc
  subst this
  have := hb.trans hb'.symm
  exact Prod.ext (Fin.ext (by simpa using congrArg Prod.fst this))
   (Fin.ext (by simpa using congrArg Prod.snd this))
end
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
def nd (x0 : Fin t × Fin w) (i x : ℕ) : Fin t × Fin w :=
  if h : i < t ∧ x < w then (⟨i, h.1⟩, ⟨x, h.2⟩) else x0
theorem Q04 {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w) :
 nd x0 i x = (⟨i, hi⟩, ⟨x, hx⟩) := by simp [nd, hi, hx]
theorem Q0o {a b : Fin t × Fin w} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) : a = b :=
 Prod.ext (Fin.ext h1) (Fin.ext h2)
def First (w : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ z, z < w → u z = u x → ¬ r z < r x
def Last (w : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ z, z < w → u z = u x → ¬ r x < r z
structure Setup (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) {ι : Type}
    (s e : ι → Fin t × Fin w) (p : ∀ i, (GT w t u d r).Walk (s i) (e i)) : Prop where
  ht : 2 ≤ t
  hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y
  hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1)
  hp : ∀ i, (p i).IsPath
  hdis : ∀ i j, i ≠ j → ∀ v, v ∈ (p i).support → v ∉ (p j).support
  hterm : ∀ x y, x < w → y < w → u x = u y →
      (∀ z, z < w → u z = u x → ¬ r z < r x) → (∀ z, z < w → u z = u x → ¬ r y < r z) →
      ∃ i, ((s i).1.1, (s i).2.1) = entryV t d x ∧ ((e i).1.1, (e i).2.1) = exitV t d y
theorem Q1x (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  {x x' : ℕ} (hx : x < w) (hx' : x' < w) (h : First w u r x) (h' : First w u r x')
  (hu : u x = u x') : x = x' := by
 by_contra hne
 rcases lt_or_gt_of_ne (hinj x x' hx hx' hne hu) with hl | hl
 ·tauto
 ·tauto
theorem Q4c (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  {x x' : ℕ} (hx : x < w) (hx' : x' < w) (h : Last w u r x) (h' : Last w u r x')
  (hu : u x = u x') : x = x' := by
 by_contra hne
 rcases lt_or_gt_of_ne (hinj x x' hx hx' hne hu) with hl | hl
 ·tauto
 ·tauto
theorem Q3u {c : Fin n} (h : ∃ z, z < w ∧ u z = c) :
  ∃ x, x < w ∧ u x = c ∧ First w u r x := by
 classical
 obtain ⟨z, hz, hzc⟩ := h
 have hne : ((range w).filter (fun z => u z = c)).Nonempty :=
  ⟨z, by simp [hz, hzc]⟩
 obtain ⟨x, hxS, ha⟩ := exists_min_image _ r hne
 simp only [mem_filter, mem_range] at hxS
 refine ⟨x, hxS.1, hxS.2, fun z' hz' hzu hlt => ?_⟩
 have := ha z' (by simp [hz', hzu.trans hxS.2])
 omega
theorem Q48 {c : Fin n} (h : ∃ z, z < w ∧ u z = c) :
  ∃ x, x < w ∧ u x = c ∧ Last w u r x := by
 classical
 obtain ⟨z, hz, hzc⟩ := h
 have hne : ((range w).filter (fun z => u z = c)).Nonempty :=
  ⟨z, by simp [hz, hzc]⟩
 obtain ⟨x, hxS, ha⟩ := exists_max_image _ r hne
 simp only [mem_filter, mem_range] at hxS
 refine ⟨x, hxS.1, hxS.2, fun z' hz' hzu hlt => ?_⟩
 have := ha z' (by simp [hz', hzu.trans hxS.2])
 omega
variable {ι : Type} {s e : ι → Fin t × Fin w}
def Chosen (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (s e : ι → Fin t × Fin w)
    (c : Fin n) (i : ι) : Prop :=
  ∃ x y, x < w ∧ y < w ∧ u x = c ∧ u y = c ∧ First w u r x ∧ Last w u r y ∧
    ((s i).1.1, (s i).2.1) = entryV t d x ∧ ((e i).1.1, (e i).2.1) = exitV t d y
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
theorem Q1m {c c' : Fin n} {i : ι} (h : Chosen u d r s e c i) (h' : Chosen u d r s e c' i) :
  c = c' := by
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 obtain ⟨x', y', hx', hy', ha, hb, hf', hl', hs', he'⟩ := h'
 have := hs.symm.trans hs'
 simp only [entryV, Prod.mk.injEq] at this
 rw [← hxc, ← ha, this.2]
theorem Q2d (S : Setup w t u d r s e p) {c : Fin n} {i i' : ι}
  (h : Chosen u d r s e c i) (h' : Chosen u d r s e c i') : i = i' := by
 by_contra hne
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 obtain ⟨x', y', hx', hy', ha, hb, hf', hl', hs', he'⟩ := h'
 have hxx : x = x' := Q1x S.hinj hx hx' hf hf' (hxc.trans ha.symm)
 subst hxx
 have : s i = s i' := Q0o (by simpa using congrArg Prod.fst (hs.trans hs'.symm))
  (by simpa using congrArg Prod.snd (hs.trans hs'.symm))
 exact S.hdis i i' hne (s i) (p i).start_mem_support (by rw [this]; exact (p i').start_mem_support)
theorem Q1h (S : Setup w t u d r s e p) {c : Fin n} (h : ∃ z, z < w ∧ u z = c) :
  ∃ i, Chosen u d r s e c i := by
 obtain ⟨x, hx, hxc, hf⟩ := Q3u (r := r) h
 obtain ⟨y, hy, hyc, hl⟩ := Q48 (r := r) h
 obtain ⟨i, hi1, hi2⟩ := S.hterm x y hx hy (hxc.trans hyc.symm) hf
  (fun z hz hzu => hl z hz (hzu.trans (hxc.trans hyc.symm)))
 exact ⟨i, x, y, hx, hy, hxc, hyc, hf, hl, hi1, hi2⟩
def Used (c : Fin n) (ee : Sym2 (Fin t × Fin w)) : Prop :=
  ∃ i, Chosen u d r s e c i ∧ ee ∈ (p i).edges
theorem Q4r (S : Setup w t u d r s e p) {c c' : Fin n} {ee : Sym2 (Fin t × Fin w)}
    (h : Used p c ee) (h' : Used p c' ee) : c = c' := by
  obtain ⟨i, hi, hm⟩ := h
  obtain ⟨i', hi', hm'⟩ := h'
  induction ee using Sym2.ind with
  | _ a b =>
    by_cases hii : i = i'
    · subst hii; exact Q1m hi hi'
    · exact absurd ((p i').fst_mem_support_of_mem_edges hm')
        (S.hdis i i' hii a ((p i).fst_mem_support_of_mem_edges hm))
open Classical in
noncomputable def colE (ee : Sym2 (Fin t × Fin w)) : Option (Fin n) :=
  if h : ∃ c, Used p c ee then some h.choose else none
theorem Q1w (S : Setup w t u d r s e p) {ee : Sym2 (Fin t × Fin w)} {v : Fin n} :
  colE p ee = some v ↔ Used p v ee := by
 classical
 unfold colE
 split_ifs with h
 ·simp only [Option.some.injEq]
  exact ⟨fun hv => hv ▸ h.choose_spec, fun hv => Q4r p S h.choose_spec hv⟩
 ·grind
def StubUsed (v : Fin n) (a : Fin t × Fin w) : Prop :=
  ∃ i, Chosen u d r s e v i ∧ (a = s i ∨ a = e i ∨ ∃ b, ChS u d r a b ∧ s(a,b) ∈ (p i).edges)
theorem Qe {v : Fin n} {a : Fin t × Fin w} (h : StubUsed p v a) :
  ∃ i, Chosen u d r s e v i ∧ a ∈ (p i).support := by
 obtain ⟨i, hi, h | h | ⟨b, _, hb⟩⟩ := h
 ·exact ⟨i, hi, h ▸ (p i).start_mem_support⟩
 ·exact ⟨i, hi, h ▸ (p i).end_mem_support⟩
 ·exact ⟨i, hi, (p i).fst_mem_support_of_mem_edges hb⟩
theorem Q4p (S : Setup w t u d r s e p) {v v' : Fin n} {a : Fin t × Fin w}
  (h : StubUsed p v a) (h' : StubUsed p v' a) : v = v' := by
 obtain ⟨i, hi, hm⟩ := Qe p h
 obtain ⟨i', hi', hm'⟩ := Qe p h'
 by_cases hii : i = i'
 ·subst hii; exact Q1m hi hi'
 ·exact absurd hm' (S.hdis i i' hii a hm)
open Classical in
noncomputable def stubCol (a : Fin t × Fin w) : Option (Fin n) :=
  if h : ∃ v, StubUsed p v a then some h.choose else none
theorem Qh (S : Setup w t u d r s e p) {a : Fin t × Fin w} {v : Fin n} :
  stubCol p a = some v ↔ StubUsed p v a := by
 classical
 unfold stubCol
 split_ifs with h
 ·simp only [Option.some.injEq]
  exact ⟨fun hv => hv ▸ h.choose_spec, fun hv => Q4p p S h.choose_spec hv⟩
 ·grind
end
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
variable {ι : Type} {s e : ι → Fin t × Fin w}
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
theorem Q2h {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w) :
  ((nd x0 i x).1.1, (nd x0 i x).2.1) = (i, x) := by
 rw [Q04 hi hx]
noncomputable def HcD (x0 : Fin t × Fin w) (i x : ℕ) : Option (Fin n) :=
  colE p s(nd x0 i x, nd x0 i (x + 1))
noncomputable def VD (x0 : Fin t × Fin w) (i x : ℕ) : Option (Fin n) :=
  if i = 0 then stubCol p (nd x0 0 x) else if i = t then stubCol p (nd x0 (t - 1) x)
  else colE p s(nd x0 (i - 1) x, nd x0 i x)
theorem Q2l (x0 : Fin t × Fin w) (x : ℕ) : VD p x0 0 x = stubCol p (nd x0 0 x) := by
 simp [VD]
theorem VD_t (ht : 2 ≤ t) (x0 : Fin t × Fin w) (x : ℕ) :
  VD p x0 t x = stubCol p (nd x0 (t - 1) x) := by
 have : t ≠ 0 := by omega
 simp [VD, this]
theorem Q4t (x0 : Fin t × Fin w) {i : ℕ} (x : ℕ) (h0 : i ≠ 0) (ht : i ≠ t) :
  VD p x0 i x = colE p s(nd x0 (i - 1) x, nd x0 i x) := by
 simp [VD, h0, ht]
theorem Q59 (ht : 2 ≤ t) (x0 : Fin t × Fin w) (x : ℕ) :
  (if d x then VD p x0 t x else VD p x0 0 x) =
   stubCol p (nd x0 (if d x then t - 1 else 0) x) := by
 by_cases h : d x <;> simp [h, VD_t p ht, Q2l]
theorem Q44 (ht : 2 ≤ t) (x0 : Fin t × Fin w) (x : ℕ) :
  (if d x then VD p x0 0 x else VD p x0 t x) =
   stubCol p (nd x0 (if d x then 0 else t - 1) x) := by
 by_cases h : d x <;> simp [h, VD_t p ht, Q2l]
theorem Q1o (ht : 2 ≤ t) {x0 : Fin t × Fin w} {x : ℕ} (hx : x < w) :
  ((nd x0 (if d x then t - 1 else 0) x).1.1, (nd x0 (if d x then t - 1 else 0) x).2.1) =
   exitV t d x := by
 by_cases h : d x
 ·simp only [h, if_true, exitV]; exact Q2h (by omega) hx
 ·simp only [h, if_false, Bool.false_eq_true, exitV]; exact Q2h (by omega) hx
theorem Q1a (ht : 2 ≤ t) {x0 : Fin t × Fin w} {x : ℕ} (hx : x < w) :
  ((nd x0 (if d x then 0 else t - 1) x).1.1, (nd x0 (if d x then 0 else t - 1) x).2.1) =
   entryV t d x := by
 by_cases h : d x
 ·simp only [h, if_true, entryV]; exact Q2h (by omega) hx
 ·simp only [h, if_false, Bool.false_eq_true, entryV]; exact Q2h (by omega) hx
theorem Q5a (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) {i x : ℕ} {v : Fin n} (hi : i < t)
  (h : VD p x0 i x = some v) : ∃ j, Chosen u d r s e v j ∧ nd x0 i x ∈ (p j).support := by
 by_cases h0 : i = 0
 ·subst h0
  rw [Q2l, Qh p S] at h
  exact Qe p h
 ·rw [Q4t p x0 x h0 (by omega), Q1w p S] at h
  obtain ⟨j, hj, hm⟩ := h
  exact ⟨j, hj, (p j).snd_mem_support_of_mem_edges hm⟩
theorem Q5t (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) {i x : ℕ} {v : Fin n}
  (hx : x ≠ 0) (h : HcD p x0 i (x - 1) = some v) :
  ∃ j, Chosen u d r s e v j ∧ nd x0 i x ∈ (p j).support := by
 unfold HcD at h
 rw [Q1w p S] at h
 obtain ⟨j, hj, hm⟩ := h
 have : x - 1 + 1 = x := by omega
 rw [this] at hm
 exact ⟨j, hj, (p j).snd_mem_support_of_mem_edges hm⟩
theorem Q72 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) :
  ∀ i x, i < t → x < w → ∀ a c : Fin n, a ≠ c →
   ¬ (VD p x0 i x = some a ∧ VD p x0 (i + 1) x = some a ∧
    (if x = 0 then none else HcD p x0 i (x - 1)) = some c ∧
    (if x + 1 = w then none else HcD p x0 i x) = some c) := by
 rintro i x hi hx a c hac ⟨h1, _, h3, _⟩
 have hx0 : x ≠ 0 := by
  grind
 rw [if_neg hx0] at h3
 obtain ⟨j, hj, hjm⟩ := Q5a p S x0 hi h1
 obtain ⟨j', hj', ha⟩ := Q5t p S x0 hx0 h3
 by_cases hjj : j = j'
 ·subst hjj; exact hac (Q1m hj hj')
 ·exact S.hdis j j' hjj _ hjm ha
theorem Q76 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w)
  (hx0 : ∀ i, x0 ∉ (p i).support) :
  ∃ i x, i ≤ t ∧ x < w ∧ VD p x0 i x ≠ some (u x) := by
 refine ⟨x0.1.1, x0.2.1, x0.1.2.le, x0.2.2, fun h => ?_⟩
 obtain ⟨j, _, hj⟩ := Q5a p S x0 x0.1.2 h
 rw [Q04 x0.1.2 x0.2.2] at hj
 exact hx0 j hj
end
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
variable {ι : Type} {s e : ι → Fin t × Fin w}
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
theorem Q16 {a b : Fin t × Fin w} (h : (a.1.1, a.2.1) = (b.1.1, b.2.1)) : a = b := by
 simp only [Prod.mk.injEq] at h
 exact Q0o h.1 h.2
theorem Q5k (S : Setup w t u d r s e p) {v : Fin n} {j : ι} (h : Chosen u d r s e v j)
  {b : Fin t × Fin w} : ¬ ChS u d r (s j) b := by
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 rintro (⟨x1, y1, hn, ha, hb⟩ | ⟨x1, y1, hn, hb, ha⟩)
 ·exact Q9 S.ht _ _ (ha.symm.trans hs)
 ·have : y1 = x := by
   have := ha.symm.trans hs
   simp only [entryV, Prod.mk.injEq] at this; exact this.2
  subst this
  exact hf x1 hn.1 hn.2.2.1 hn.2.2.2.1
theorem Q5j (S : Setup w t u d r s e p) {v : Fin n} {j : ι} (h : Chosen u d r s e v j)
  {b : Fin t × Fin w} : ¬ ChS u d r (e j) b := by
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 rintro (⟨x1, y1, hn, ha, hb⟩ | ⟨x1, y1, hn, hb, ha⟩)
 ·have : y = x1 := by
   have := he.symm.trans ha
   simp only [exitV, Prod.mk.injEq] at this; exact this.2
  subst this
  exact hl y1 hn.2.1 hn.2.2.1.symm hn.2.2.2.1
 ·exact Q9 S.ht _ _ (he.symm.trans ha)
theorem Q6v (S : Setup w t u d r s e p) {v : Fin n} {j : ι} (h : Chosen u d r s e v j) :
  s j ≠ e j := by
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 intro h
 rw [h] at hs
 exact Q9 S.ht _ _ (he.symm.trans hs)
theorem Q2s {v : Fin n} {j : ι} (h : Chosen u d r s e v j) :
  ((s j).1.1 = 0 ∨ (s j).1.1 + 1 = t) ∧ ((e j).1.1 = 0 ∨ (e j).1.1 + 1 = t) := by
 obtain ⟨x, y, hx, hy, hxc, hyc, hf, hl, hs, he⟩ := h
 have h1 := (s j).1.2
 have h2 := (e j).1.2
 have hs' : (s j).1.1 = if d x then 0 else t - 1 := by
  simpa [entryV] using congrArg Prod.fst hs
 have he' : (e j).1.1 = if d y then t - 1 else 0 := by
  simpa [exitV] using congrArg Prod.fst he
 constructor
 ·grind
 ·grind
theorem Q6f {a b : Fin t × Fin w} (ht : 2 ≤ t) (h : ChS u d r a b) :
  a.1.1 = 0 ∨ a.1.1 + 1 = t := by
 have h2 := a.1.2
 rcases h with ⟨x, y, hn, ha, hb⟩ | ⟨x, y, hn, hb, ha⟩
 ·have : a.1.1 = if d x then t - 1 else 0 := by
   simpa [exitV] using congrArg Prod.fst ha
  split_ifs at this <;> omega
 ·have : a.1.1 = if d y then 0 else t - 1 := by
   simpa [entryV] using congrArg Prod.fst ha
  split_ifs at this <;> omega
theorem Q38 (S : Setup w t u d r s e p) {v : Fin n} {x y : ℕ} (hn : Nxt w u r x y)
  {a a' : Fin t × Fin w} (ha : (a.1.1, a.2.1) = exitV t d x)
  (ha' : (a'.1.1, a'.2.1) = entryV t d y) :
  StubUsed p v a ↔ ∃ j, Chosen u d r s e v j ∧ s(a, a') ∈ (p j).edges := by
 constructor
 ·rintro ⟨j, hj, h | h | ⟨b, hb, hm⟩⟩
  ·subst h
   obtain ⟨x', y', _, _, _, _, _, _, hs, _⟩ := hj
   exact absurd (ha.symm.trans hs) (Q9 S.ht _ _)
  ·subst h
   obtain ⟨x', y', _, _, _, _, _, hl, _, he⟩ := hj
   have : x = y' := by
    have := ha.symm.trans he
    simp only [exitV, Prod.mk.injEq] at this; exact this.2
   subst this
   exact absurd hn.2.2.2.1 (hl y hn.2.1 hn.2.2.1.symm)
  ·rcases hb with ⟨x1, y1, hn1, ha1, hb1⟩ | ⟨x1, y1, hn1, hb1, ha1⟩
   ·have hx1 : x = x1 := by
     have := ha.symm.trans ha1
     simp only [exitV, Prod.mk.injEq] at this; exact this.2
    subst hx1
    have := Q10 S.hinj hn hn1
    subst this
    have hb' : b = a' := Q16 (hb1.trans ha'.symm)
    subst hb'
    exact ⟨j, hj, hm⟩
   ·exact absurd (ha.symm.trans ha1) (Q9 S.ht _ _)
 ·rintro ⟨j, hj, hm⟩
  exact ⟨j, hj, Or.inr (Or.inr ⟨a', Or.inl ⟨x, y, hn, ha, ha'⟩, hm⟩)⟩
theorem Q2y (S : Setup w t u d r s e p) {v : Fin n} {x y : ℕ} (hn : Nxt w u r x y)
  {a a' : Fin t × Fin w} (ha : (a.1.1, a.2.1) = exitV t d x)
  (ha' : (a'.1.1, a'.2.1) = entryV t d y) :
  StubUsed p v a' ↔ ∃ j, Chosen u d r s e v j ∧ s(a, a') ∈ (p j).edges := by
 constructor
 ·rintro ⟨j, hj, h | h | ⟨b, hb, hm⟩⟩
  ·subst h
   obtain ⟨x', y', _, _, _, _, hf, _, hs, _⟩ := hj
   have : y = x' := by
    have := ha'.symm.trans hs
    simp only [entryV, Prod.mk.injEq] at this; exact this.2
   subst this
   exact absurd hn.2.2.2.1 (hf x hn.1 hn.2.2.1)
  ·subst h
   obtain ⟨x', y', _, _, _, _, _, _, _, he⟩ := hj
   exact absurd (he.symm.trans ha') (Q9 S.ht _ _)
  ·rcases hb with ⟨x1, y1, hn1, ha1, hb1⟩ | ⟨x1, y1, hn1, hb1, ha1⟩
   ·exact absurd (ha1.symm.trans ha') (Q9 S.ht _ _)
   ·have hy1 : y = y1 := by
     have := ha'.symm.trans ha1
     simp only [entryV, Prod.mk.injEq] at this; exact this.2
    subst hy1
    have := Q0z S.hinj hn hn1
    subst this
    have hb' : b = a := Q16 (hb1.trans ha.symm)
    subst hb'
    exact ⟨j, hj, by rw [Sym2.eq_swap]; exact hm⟩
 ·rintro ⟨j, hj, hm⟩
  exact ⟨j, hj, Or.inr (Or.inr ⟨a, Or.inr ⟨x, y, hn, ha, ha'⟩, by rw [Sym2.eq_swap]; exact hm⟩)⟩
theorem Q37 (S : Setup w t u d r s e p) {a a' : Fin t × Fin w}
  (h : ∀ v, StubUsed p v a ↔ StubUsed p v a') : stubCol p a = stubCol p a' :=
 Option.ext (fun v => by rw [Qh p S, Qh p S]; exact h v)
theorem Q73 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) :
  ∀ x y, x < w → y < w → u x = u y → r x < r y →
   (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
   (if d x then VD p x0 t x else VD p x0 0 x) = (if d y then VD p x0 0 y else VD p x0 t y) := by
 intro x y hx hy hu hr hz
 have hn : Nxt w u r x y := ⟨hx, hy, hu, hr, hz⟩
 rw [Q59 p S.ht, Q44 p S.ht]
 apply Q37 p S
 intro v
 rw [Q38 p S hn (Q1o S.ht hx) (Q1a S.ht hy),
  Q2y p S hn (Q1o S.ht hx) (Q1a S.ht hy)]
theorem Q74 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) :
  ∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r z < r x) →
   (if d x then VD p x0 0 x else VD p x0 t x) = some (u x) := by
 intro x hx hfx
 rw [Q44 p S.ht, Qh p S]
 obtain ⟨j, hj⟩ := Q1h p S (c := u x) ⟨x, hx, rfl⟩
 obtain ⟨x', y', hx', hy', hxc, hyc, hf, hl, hs, he⟩ := hj
 have hxx : x' = x := Q1x S.hinj hx' hx hf hfx hxc
 subst hxx
 refine ⟨j, ⟨x', y', hx', hy', hxc, hyc, hf, hl, hs, he⟩, Or.inl ?_⟩
 exact Q16 ((Q1a S.ht hx').trans hs.symm)
theorem Q75 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) :
  ∀ x, x < w → (∀ z, z < w → u z = u x → ¬ r x < r z) →
   (if d x then VD p x0 t x else VD p x0 0 x) = some (u x) := by
 intro x hx hlx
 rw [Q59 p S.ht, Qh p S]
 obtain ⟨j, hj⟩ := Q1h p S (c := u x) ⟨x, hx, rfl⟩
 obtain ⟨x', y', hx', hy', hxc, hyc, hf, hl, hs, he⟩ := hj
 have hxx : y' = x := Q4c S.hinj hy' hx hl hlx hyc
 subst hxx
 refine ⟨j, ⟨x', y', hx', hy', hxc, hyc, hf, hl, hs, he⟩, Or.inr (Or.inl ?_)⟩
 exact Q16 ((Q1o S.ht hy').trans he.symm)
end
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
variable {ι : Type} {s e : ι → Fin t × Fin w}
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
theorem Q4y {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w)
  (Q : Fin t × Fin w → Prop) :
  (∃ b, isL (nd x0 i x) b ∧ Q b) ↔ (x ≠ 0 ∧ Q (nd x0 i (x - 1))) := by
 rw [Q04 hi hx]
 constructor
 ·rintro ⟨b, ⟨h1, h2⟩, hq⟩
  dsimp only at h1 h2
  have hb : b = nd x0 i (x - 1) := by
   apply Q16
   rw [Q2h hi (by omega)]
   simp only [Prod.mk.injEq]
   omega
  subst hb
  exact ⟨by omega, hq⟩
 ·rintro ⟨h1, hq⟩
  refine ⟨_, ⟨?_, ?_⟩, hq⟩
  ·rw [Q04 hi (by omega)]
  ·rw [Q04 hi (by omega)]; simp; omega
theorem Q4z {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w)
  (Q : Fin t × Fin w → Prop) :
  (∃ b, isR (nd x0 i x) b ∧ Q b) ↔ (x + 1 < w ∧ Q (nd x0 i (x + 1))) := by
 rw [Q04 hi hx]
 constructor
 ·rintro ⟨b, ⟨h1, h2⟩, hq⟩
  dsimp only at h1 h2
  have hb' := b.2.2
  have hb : b = nd x0 i (x + 1) := by
   apply Q16
   rw [Q2h hi (by omega)]
   simp only [Prod.mk.injEq]
   omega
  subst hb
  exact ⟨by omega, hq⟩
 ·rintro ⟨h1, hq⟩
  refine ⟨_, ⟨?_, ?_⟩, hq⟩
  ·rw [Q04 hi h1]
  ·rw [Q04 hi h1]
theorem Q50 {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w)
  (Q : Fin t × Fin w → Prop) :
  (∃ b, isU (nd x0 i x) b ∧ Q b) ↔ (i ≠ 0 ∧ Q (nd x0 (i - 1) x)) := by
 rw [Q04 hi hx]
 constructor
 ·rintro ⟨b, ⟨h1, h2⟩, hq⟩
  dsimp only at h1 h2
  have hb : b = nd x0 (i - 1) x := by
   apply Q16
   rw [Q2h (by omega) hx]
   simp only [Prod.mk.injEq]
   omega
  subst hb
  exact ⟨by omega, hq⟩
 ·rintro ⟨h1, hq⟩
  refine ⟨_, ⟨?_, ?_⟩, hq⟩
  ·rw [Q04 (by omega) hx]
  ·rw [Q04 (by omega) hx]; simp; omega
theorem Q4x {x0 : Fin t × Fin w} {i x : ℕ} (hi : i < t) (hx : x < w)
  (Q : Fin t × Fin w → Prop) :
  (∃ b, isD (nd x0 i x) b ∧ Q b) ↔ (i + 1 < t ∧ Q (nd x0 (i + 1) x)) := by
 rw [Q04 hi hx]
 constructor
 ·rintro ⟨b, ⟨h1, h2⟩, hq⟩
  dsimp only at h1 h2
  have hb' := b.1.2
  have hb : b = nd x0 (i + 1) x := by
   apply Q16
   rw [Q2h (by omega) hx]
   simp only [Prod.mk.injEq]
   omega
  subst hb
  exact ⟨by omega, hq⟩
 ·rintro ⟨h1, hq⟩
  refine ⟨_, ⟨?_, ?_⟩, hq⟩
  ·rw [Q04 h1 hx]
  ·rw [Q04 h1 hx]
theorem Qi {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
  [Decidable (∃ b, P b)]
  (h : ∀ b b', P b → P b' → b = b') :
  (∑ b, if P b then 1 else 0 : ℕ) = if ∃ b, P b then 1 else 0 := by
 by_cases he : ∃ b, P b
 ·obtain ⟨b0, hb0⟩ := id he
  rw [sum_eq_single b0]
  ·simp [he, hb0]
  ·intro b _ hne
   have : ¬ P b := fun hb => hne (h b b0 hb hb0)
   simp [this]
  ·simp
 ·simp_all
theorem Q64 (P Q1 Q2 Q3 Q4 Q5 : Prop) [Decidable P] [Decidable Q1] [Decidable Q2]
  [Decidable Q3] [Decidable Q4] [Decidable Q5]
  (h : P → Q1 ∨ Q2 ∨ Q3 ∨ Q4 ∨ Q5)
  (e12 : ¬(Q1 ∧ Q2)) (e13 : ¬(Q1 ∧ Q3)) (e14 : ¬(Q1 ∧ Q4)) (e15 : ¬(Q1 ∧ Q5))
  (e23 : ¬(Q2 ∧ Q3)) (e24 : ¬(Q2 ∧ Q4)) (e25 : ¬(Q2 ∧ Q5))
  (e34 : ¬(Q3 ∧ Q4)) (e35 : ¬(Q3 ∧ Q5)) (e45 : ¬(Q4 ∧ Q5)) :
  (if P then 1 else 0 : ℕ) = (if Q1 ∧ P then 1 else 0) + (if Q2 ∧ P then 1 else 0) +
   (if Q3 ∧ P then 1 else 0) + (if Q4 ∧ P then 1 else 0) + (if Q5 ∧ P then 1 else 0) := by
 by_cases hP : P <;> by_cases h1 : Q1 <;> by_cases h2 : Q2 <;> by_cases h3 : Q3 <;>
  by_cases h4 : Q4 <;> by_cases h5 : Q5 <;> simp_all
theorem Q3c (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) {i x : ℕ} {v : Fin n}
  (h : VD p x0 i x = some v) : ∃ j, Chosen u d r s e v j := by
 unfold VD at h
 split_ifs at h
 ·obtain ⟨j, hj, _⟩ := Qe p ((Qh p S).1 h)
  exact ⟨j, hj⟩
 ·obtain ⟨j, hj, _⟩ := Qe p ((Qh p S).1 h)
  exact ⟨j, hj⟩
 ·obtain ⟨j, hj, _⟩ := (Q1w p S).1 h
  exact ⟨j, hj⟩
theorem Q2p (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) {i x : ℕ} {v : Fin n}
  (h : HcD p x0 i x = some v) : ∃ j, Chosen u d r s e v j := by
 obtain ⟨j, hj, _⟩ := (Q1w p S).1 h
 exact ⟨j, hj⟩
end
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
variable {ι : Type} {s e : ι → Fin t × Fin w}
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
open Classical in
theorem Q5x (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) {i x : ℕ} (hi : i < t)
  (hx : x < w) (j : ι) :
  (univ.filter (fun b => s(nd x0 i x, b) ∈ (p j).edges)).card =
   (if x ≠ 0 ∧ s(nd x0 i x, nd x0 i (x - 1)) ∈ (p j).edges then 1 else 0) +
   (if x + 1 < w ∧ s(nd x0 i x, nd x0 i (x + 1)) ∈ (p j).edges then 1 else 0) +
   (if i ≠ 0 ∧ s(nd x0 i x, nd x0 (i - 1) x) ∈ (p j).edges then 1 else 0) +
   (if i + 1 < t ∧ s(nd x0 i x, nd x0 (i + 1) x) ∈ (p j).edges then 1 else 0) +
   (if ∃ b, ChS u d r (nd x0 i x) b ∧ s(nd x0 i x, b) ∈ (p j).edges then 1 else 0) := by
 classical
 generalize hA : nd x0 i x = A
 rw [card_filter]
 have hpt : ∀ b : Fin t × Fin w, (if s(A, b) ∈ (p j).edges then 1 else 0 : ℕ) =
   (if isL A b ∧ s(A, b) ∈ (p j).edges then 1 else 0) +
   (if isR A b ∧ s(A, b) ∈ (p j).edges then 1 else 0) +
   (if isU A b ∧ s(A, b) ∈ (p j).edges then 1 else 0) +
   (if isD A b ∧ s(A, b) ∈ (p j).edges then 1 else 0) +
   (if ChS u d r A b ∧ s(A, b) ∈ (p j).edges then 1 else 0) := by
  intro b
  apply Q64
  ·intro hm
   exact Q5h ((p j).adj_of_mem_edges hm)
  ·exact fun h => by unfold isL isR at h; omega
  ·exact fun h => by unfold isL isU at h; omega
  ·exact fun h => by unfold isL isD at h; omega
  ·exact fun h => Qv S.hnadj h.2 (Or.inl h.1)
  ·exact fun h => by unfold isR isU at h; omega
  ·exact fun h => by unfold isR isD at h; omega
  ·exact fun h => Qv S.hnadj h.2 (Or.inr (Or.inl h.1))
  ·exact fun h => by unfold isU isD at h; omega
  ·exact fun h => Qv S.hnadj h.2 (Or.inr (Or.inr (Or.inl h.1)))
  ·exact fun h => Qv S.hnadj h.2 (Or.inr (Or.inr (Or.inr h.1)))
 rw [sum_congr rfl (fun b _ => hpt b)]
 simp only [sum_add_distrib]
 have hL := Qi (fun b : Fin t × Fin w => isL A b ∧ s(A, b) ∈ (p j).edges)
  (fun b b' h h' => Q0o (by have := h.1; have := h'.1; unfold isL at *; omega)
   (by have := h.1; have := h'.1; unfold isL at *; omega))
 have hR := Qi (fun b : Fin t × Fin w => isR A b ∧ s(A, b) ∈ (p j).edges)
  (fun b b' h h' => Q0o (by have := h.1; have := h'.1; unfold isR at *; omega)
   (by have := h.1; have := h'.1; unfold isR at *; omega))
 have hU := Qi (fun b : Fin t × Fin w => isU A b ∧ s(A, b) ∈ (p j).edges)
  (fun b b' h h' => Q0o (by have := h.1; have := h'.1; unfold isU at *; omega)
   (by have := h.1; have := h'.1; unfold isU at *; omega))
 have hD := Qi (fun b : Fin t × Fin w => isD A b ∧ s(A, b) ∈ (p j).edges)
  (fun b b' h h' => Q0o (by have := h.1; have := h'.1; unfold isD at *; omega)
   (by have := h.1; have := h'.1; unfold isD at *; omega))
 have hC := Qi (fun b : Fin t × Fin w => ChS u d r A b ∧ s(A, b) ∈ (p j).edges)
  (fun b b' h h' => Q4v S.ht S.hinj h.1 h'.1)
 rw [hL, hR, hU, hD, hC]
 subst hA
 simp only [Q4y hi hx (fun b => s(nd x0 i x, b) ∈ (p j).edges),
  Q4z hi hx (fun b => s(nd x0 i x, b) ∈ (p j).edges),
  Q50 hi hx (fun b => s(nd x0 i x, b) ∈ (p j).edges),
  Q4x hi hx (fun b => s(nd x0 i x, b) ∈ (p j).edges)]
end
set_option maxHeartbeats 400000 in
section
variable {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
variable {ι : Type} {s e : ι → Fin t × Fin w}
variable (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
set_option maxHeartbeats 400000 in
open Classical in
theorem Q71 (S : Setup w t u d r s e p) (x0 : Fin t × Fin w) :
  ∀ i x, i < t → x < w → ∀ v : Fin n,
   Even ([if x = 0 then none else HcD p x0 i (x - 1), if x + 1 = w then none else HcD p x0 i x,
    VD p x0 i x, VD p x0 (i + 1) x].count (some v)) := by
 intro i x hi hx v
 by_cases hex : ∃ j, Chosen u d r s e v j
 swap
 ·have h0 : ([if x = 0 then none else HcD p x0 i (x - 1), if x + 1 = w then none else HcD p x0 i x,
    VD p x0 i x, VD p x0 (i + 1) x].count (some v)) = 0 := by
   rw [List.count_eq_zero]
   simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
   refine ⟨?_, ?_, ?_, ?_⟩
   ·split_ifs
    ·simp
    ·exact fun h => hex (Q2p p S x0 h.symm)
   ·split_ifs
    ·simp
    ·exact fun h => hex (Q2p p S x0 h.symm)
   ·exact fun h => hex (Q3c p S x0 h.symm)
   ·exact fun h => hex (Q3c p S x0 h.symm)
  rw [h0]; exact ⟨0, rfl⟩
 obtain ⟨j, hj⟩ := hex
 have hd : ∀ ee, colE p ee = some v ↔ ee ∈ (p j).edges := by
  intro ee
  rw [Q1w p S]
  constructor
  ·rintro ⟨j', hj', hm⟩
   obtain rfl := Q2d p S hj hj'
   exact hm
  ·tauto
 have hg : ∀ b, stubCol p b = some v ↔
   (b = s j ∨ b = e j ∨ ∃ b', ChS u d r b b' ∧ s(b, b') ∈ (p j).edges) := by
  intro b
  rw [Qh p S]
  constructor
  ·rintro ⟨j', hj', hm⟩
   obtain rfl := Q2d p S hj hj'
   exact hm
  ·intro hm; exact ⟨j, hj, hm⟩
 have hA : (if x = 0 then none else HcD p x0 i (x - 1)) = some v ↔
   (x ≠ 0 ∧ s(nd x0 i x, nd x0 i (x - 1)) ∈ (p j).edges) := by
  by_cases hx0 : x = 0
  ·simp [hx0]
  ·have h1 : x - 1 + 1 = x := by omega
   rw [if_neg hx0, HcD, hd, h1, Sym2.eq_swap]
   simp [hx0]
 have hB : (if x + 1 = w then none else HcD p x0 i x) = some v ↔
   (x + 1 < w ∧ s(nd x0 i x, nd x0 i (x + 1)) ∈ (p j).edges) := by
  by_cases h : x + 1 = w
  ·simp [h]
  ·have h1 : x + 1 < w := by omega
   rw [if_neg h, HcD, hd]
   simp [h1]
 have hC : VD p x0 i x = some v ↔
   (if i = 0 then (nd x0 i x = s j ∨ nd x0 i x = e j ∨
    ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges)
    else s(nd x0 i x, nd x0 (i - 1) x) ∈ (p j).edges) := by
  by_cases h0 : i = 0
  ·subst h0
   rw [Q2l, hg]
   simp
  ·rw [Q4t p x0 x h0 (by omega), hd, if_neg h0, Sym2.eq_swap]
 have hD : VD p x0 (i + 1) x = some v ↔
   (if i + 1 = t then (nd x0 i x = s j ∨ nd x0 i x = e j ∨
    ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges)
    else s(nd x0 i x, nd x0 (i + 1) x) ∈ (p j).edges) := by
  by_cases h : i + 1 = t
  ·have h1 : t - 1 = i := by omega
   rw [if_pos h, h, VD_t p S.ht, h1, hg]
  ·rw [Q4t p x0 x (by omega) h, hd, if_neg h]
   simp
 have he := Q4k (p j) (S.hp j) (nd x0 i x)
 rw [Q5x p S x0 hi hx j] at he
 have hf : (nd x0 i x).1.1 = i := by rw [Q04 hi hx]
 have hF3 : (if (nd x0 i x = s j ∨ nd x0 i x = e j ∨
    ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges) then 1 else 0 : ℕ) =
   (if ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges then 1 else 0) +
   (if nd x0 i x = s j then 1 else 0) + (if nd x0 i x = e j then 1 else 0) := by
  have hse := Q6v p S hj
  by_cases ha : nd x0 i x = s j
  ·have hc : ¬ ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges :=
    fun ⟨b, hb, _⟩ => Q5k p S hj (ha ▸ hb)
   have hne : nd x0 i x ≠ e j := fun h => hse (ha.symm.trans h)
   rw [if_pos (Or.inl ha), if_pos ha, if_neg hc, if_neg hne]
  ·by_cases hb : nd x0 i x = e j
   ·have hc : ¬ ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges :=
     fun ⟨b, hb', _⟩ => Q5j p S hj (hb ▸ hb')
    rw [if_pos (Or.inr (Or.inl hb)), if_pos hb, if_neg hc, if_neg ha]
   ·by_cases hc : ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges
    ·rw [if_pos (Or.inr (Or.inr hc)), if_pos hc, if_neg ha, if_neg hb]
    ·rw [if_neg (by rintro (h | h | h) <;> simp_all), if_neg hc, if_neg ha, if_neg hb]
 have hF4 : ¬ (i = 0 ∨ i + 1 = t) →
   (¬ ∃ b', ChS u d r (nd x0 i x) b' ∧ s(nd x0 i x, b') ∈ (p j).edges) ∧
   nd x0 i x ≠ s j ∧ nd x0 i x ≠ e j := by
  intro hn
  refine ⟨fun ⟨b, hb, _⟩ => hn ?_, fun h => hn ?_, fun h => hn ?_⟩
  ·have := Q6f S.ht hb; rwa [hf] at this
  ·have := (Q2s hj).1; rw [← h, hf] at this; exact this
  ·have := (Q2s hj).2; rw [← h, hf] at this; exact this
 rw [List.count_cons, List.count_cons, List.count_cons, List.count_cons, List.count_nil]
 simp only [beq_iff_eq, hA, hB, hC, hD]
 by_cases hi0 : i = 0
 ·have hit : ¬ i + 1 = t := by have := S.ht; omega
  have hlt : i + 1 < t := by have := S.ht; omega
  have hU0 : ¬ (i ≠ 0 ∧ s(nd x0 i x, nd x0 (i - 1) x) ∈ (p j).edges) := fun h => h.1 hi0
  rw [if_neg hU0] at he
  simp only [if_pos hi0, if_neg hit, hlt, true_and] at he ⊢
  rw [hF3]
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by omega⟩
 ·grind
end
theorem Q1n (n w t : ℕ) (ht : 2 ≤ t) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  (hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1))
  {ι : Type} [Fintype ι] (s e : ι → Fin t × Fin w) (p : ∀ i, (GT w t u d r).Walk (s i) (e i))
  (hp : ∀ i, (p i).IsPath)
  (hdis : ∀ i j, i ≠ j → ∀ v, v ∈ (p i).support → v ∉ (p j).support)
  (hterm : ∀ x y, x < w → y < w → u x = u y →
   (∀ z, z < w → u z = u x → ¬ r z < r x) → (∀ z, z < w → u z = u x → ¬ r y < r z) →
   ∃ i, ((s i).1.1, (s i).2.1) = entryV t d x ∧ ((e i).1.1, (e i).2.1) = exitV t d y)
  (x0 : Fin t × Fin w) (hx0 : ∀ i, x0 ∉ (p i).support) :
  GridCol n w t u d r := by
 have S : Setup w t u d r s e p := ⟨ht, hinj, hnadj, hp, hdis, hterm⟩
 exact ⟨VD p x0, HcD p x0, Q71 p S x0, Q72 p S x0, Q73 p S x0, Q74 p S x0,
  Q75 p S x0, Q76 p S x0 hx0⟩
lemma Q5z (n w t : ℕ) (ht : 2 ≤ t) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (x : ℕ) (hx : x < w) :
  ∃ (l : List (Fin t × Fin w)) (a b : Fin t × Fin w), l.IsChain (GT w t u d r).Adj ∧ l.Nodup ∧
   (∀ v, v ∈ l ↔ v.2.1 = x) ∧ l.head? = some a ∧ l.getLast? = some b ∧
   (a.1.1, a.2.1) = entryV t d x ∧ (b.1.1, b.2.1) = exitV t d x := by
 obtain ⟨t, rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
 set l0 : List (Fin (t + 2) × Fin w) := (List.finRange (t + 2)).map (fun i => (i, ⟨x, hx⟩)) with hl0
 have hch : l0.IsChain (fun a b => a.2 = b.2 ∧ a.1.1 + 1 = b.1.1) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [hl0]
 have ha : ∀ a b : Fin (t + 2) × Fin w, (a.2 = b.2 ∧ a.1.1 + 1 = b.1.1) →
   (GT w (t + 2) u d r).Adj a b := by
  intro a b h
  refine ⟨fun hab => ?_, Or.inl (Or.inr (Or.inl ⟨by rw [h.1], h.2⟩))⟩
  rw [hab] at h
  omega
 have hnd : l0.Nodup := (List.nodup_finRange _).map (fun i j h => (Prod.mk.inj h).1)
 have hb : ∀ v, v ∈ l0 ↔ v.2.1 = x := by
  aesop
 have hh : l0.head? = some (0, ⟨x, hx⟩) := by simp [hl0, List.finRange_succ]
 have hl : l0.getLast? = some (Fin.last _, ⟨x, hx⟩) := by simp [hl0, List.finRange_succ_last]
 by_cases hd : d x = true
 ·exact ⟨l0, _, _, hch.imp (fun {a b} h => ha a b h), hnd, hb, hh, hl, by simp [entryV, hd],
   by simp [exitV, hd]⟩
 ·refine ⟨l0.reverse, _, _, ?_, List.nodup_reverse.2 hnd, by simpa using hb, by simpa using hl,
   by simpa using hh, by simp [entryV, hd], by simp [exitV, hd]⟩
  rw [List.isChain_reverse]
  exact hch.imp (fun {a b} h => (ha a b h).symm)
lemma Q4o (n w t : ℕ) (ht : 2 ≤ t) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) :
  ∀ (k : ℕ) (S : Finset ℕ), S.card = k → S.Nonempty → (∀ x ∈ S, x < w) →
   (∀ x ∈ S, ∀ y ∈ S, u x = u y) →
   (∀ x ∈ S, ∀ z, z < w → u z = u x → r x < r z → z ∈ S) →
   ∃ (x y : ℕ) (l : List (Fin t × Fin w)) (a b : Fin t × Fin w), x ∈ S ∧ y ∈ S ∧
    (∀ z ∈ S, r x ≤ r z) ∧ (∀ z ∈ S, r z ≤ r y) ∧ l.IsChain (GT w t u d r).Adj ∧ l.Nodup ∧
    (∀ v, v ∈ l ↔ v.2.1 ∈ S) ∧ l.head? = some a ∧ l.getLast? = some b ∧
    (a.1.1, a.2.1) = entryV t d x ∧ (b.1.1, b.2.1) = exitV t d y := by
 intro k
 induction k with
 | zero =>
  intro S hc hne
  rw [card_eq_zero] at hc
  rw [hc] at hne
  exact absurd hne not_nonempty_empty
 | succ k ih =>
  intro S hc hne hw hu hf
  obtain ⟨x, hxS, ha⟩ := exists_min_image S r hne
  obtain ⟨l1, a1, b1, hg, hh, hd, hh1, hl1, ha1, hb1⟩ := Q5z n w t ht u d r x (hw x hxS)
  by_cases hS' : (S.erase x).Nonempty
  ·obtain ⟨x', y', l2, a2, b2, hx', hy', hj, hk, hl, hm, he, hh2, hl2, ha2, hb2⟩ :=
    ih (S.erase x) (by rw [card_erase_of_mem hxS, hc]; rfl) hS'
     (fun z hz => hw z (mem_of_mem_erase hz))
     (fun y hy z hz => hu y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))
     (fun y hy z hz huz hrz => by
      have hyS := mem_of_mem_erase hy
      refine mem_erase.2 ⟨fun h => ?_, hf y hyS z hz huz hrz⟩
      have := ha y hyS
      rw [h] at hrz
      omega)
   have hb := mem_of_mem_erase hx'
   have hi : x' ≠ x := (mem_erase.1 hx').1
   have hn : Nxt w u r x x' := by
    refine ⟨hw x hxS, hw x' hb, hu x hxS x' hb, ?_, ?_⟩
    ·have h1 := ha x' hb
     have h2 := hinj x x' (hw x hxS) (hw x' hb) (Ne.symm hi) (hu x hxS x' hb)
     omega
    ·rintro z hz huz ⟨hz1, hz2⟩
     have hzS := hf x hxS z hz huz hz1
     have := hj z (mem_erase.2 ⟨fun h => by rw [h] at hz1; omega, hzS⟩)
     omega
   refine ⟨x, y', l1 ++ l2, a1, b2, hxS, mem_of_mem_erase hy', ha, ?_, ?_, ?_, ?_, ?_, ?_,
    ha1, hb2⟩
   ·intro z hz
    by_cases hzx : z = x
    ·rw [hzx]
     exact ha y' (mem_of_mem_erase hy')
    ·exact hk z (mem_erase.2 ⟨hzx, hz⟩)
   ·refine hg.append hl ?_
    intro p hp q hq
    rw [hl1] at hp
    rw [hh2] at hq
    obtain rfl : b1 = p := by simpa using hp
    obtain rfl : a2 = q := by simpa using hq
    have e1 : b1.2.1 = x := by
     grind
    have e2 : a2.2.1 = x' := by
     have := congrArg Prod.snd ha2
     simpa [entryV] using this
    refine ⟨fun h => hi ?_, Or.inl (Or.inr (Or.inr ⟨x, x', hn, hb1, ha2⟩))⟩
    rw [← e1, ← e2, h]
   ·rw [List.nodup_append]
    refine ⟨hh, hm, ?_⟩
    intro p hp q hq hpq
    have h1 := (hd p).1 hp
    have h2 := (he q).1 hq
    rw [← hpq, h1] at h2
    exact (mem_erase.1 h2).1 rfl
   ·intro v
    rw [List.mem_append, hd, he, mem_erase]
    constructor
    ·rintro (h | h)
     ·rw [h]
      exact hxS
     ·exact h.2
    ·intro h
     by_cases hv : v.2.1 = x
     ·exact Or.inl hv
     ·exact Or.inr ⟨hv, h⟩
   ·rw [List.head?_append, hh1]
    rfl
   ·rw [List.getLast?_append, hl2]
    rfl
  ·have hS : ∀ z ∈ S, z = x := by
    intro z hz
    by_contra hzx
    exact hS' ⟨z, mem_erase.2 ⟨hzx, hz⟩⟩
   refine ⟨x, x, l1, a1, b1, hxS, hxS, ha, fun z hz => by rw [hS z hz], hg, hh, ?_, hh1, hl1,
    ha1, hb1⟩
   intro v
   rw [hd]
   exact ⟨fun h => by rw [h]; exact hxS, fun h => hS _ h⟩
theorem Q29 (n w t : ℕ) (ht : 2 ≤ t) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  (hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1))
  (m : ℕ) (hm : 4 * n + 1 ≤ m) (X : Fin m → Finset (Fin t × Fin w))
  (hXne : ∀ a, (X a).Nonempty) (hXdis : ∀ a b, a ≠ b → Disjoint (X a) (X b))
  (hXconn : ∀ a, PreconnOn (GT w t u d r) (X a))
  (hXadj : ∀ a b, a ≠ b → ∃ x ∈ X a, ∃ y ∈ X b, (GT w t u d r).Adj x y) :
  GridCol n w t u d r := by
 classical
 have key : ∀ c : {c : Fin n // ∃ x, x < w ∧ u x = c},
   ∃ (x y : ℕ) (l : List (Fin t × Fin w)) (a b : Fin t × Fin w), x < w ∧ y < w ∧ u x = c.1 ∧
    u y = c.1 ∧ (∀ z, z < w → u z = c.1 → r x ≤ r z) ∧ (∀ z, z < w → u z = c.1 → r z ≤ r y) ∧
    l.IsChain (GT w t u d r).Adj ∧ l.Nodup ∧ (∀ v : Fin t × Fin w, v ∈ l ↔ u v.2.1 = c.1) ∧
    l.head? = some a ∧ l.getLast? = some b ∧
    (a.1.1, a.2.1) = entryV t d x ∧ (b.1.1, b.2.1) = exitV t d y := by
  rintro ⟨c, x0, hx0, ho⟩
  have hc : ∀ z, z ∈ (range w).filter (fun z => u z = c) ↔ z < w ∧ u z = c := by
   grind
  obtain ⟨x, y, l, a, b, hx, hy, hf, hg, hch, hnd, hd, hh, hl, ha, hb⟩ :=
   Q4o n w t ht u d r hinj _ ((range w).filter (fun z => u z = c)) rfl
    ⟨x0, (hc x0).2 ⟨hx0, ho⟩⟩ (fun z hz => ((hc z).1 hz).1)
    (fun y hy z hz => by rw [((hc y).1 hy).2, ((hc z).1 hz).2])
    (fun y hy z hz huz _ => (hc z).2 ⟨hz, by rw [huz, ((hc y).1 hy).2]⟩)
  rw [hc] at hx hy
  refine ⟨x, y, l, a, b, hx.1, hy.1, hx.2, hy.2, fun z hz huz => hf z ((hc z).2 ⟨hz, huz⟩),
   fun z hz huz => hg z ((hc z).2 ⟨hz, huz⟩), hch, hnd, ?_, hh, hl, ha, hb⟩
  intro v
  rw [hd, hc]
  exact ⟨fun h => h.2, fun h => ⟨v.2.2, h⟩⟩
 choose fx fy fl s e hfx hfy hux huy hf hg hch hnd hd hh hl hs he using key
 have hj : ∀ c, ∃ p : (GT w t u d r).Walk (s c) (e c), p.support = fl c := fun c =>
  Q25 _ (fl c) (s c) (e c) (hh c) (hl c) (hch c)
 choose p hp using hj
 have hr : Fintype.card {c : Fin n // ∃ x, x < w ∧ u x = c} ≤ n := by
  have := Fintype.card_subtype_le (fun c : Fin n => ∃ x, x < w ∧ u x = c)
  simpa using this
 have hse : ∀ c, s c ≠ e c := by
  intro c h
  have h1 := hs c
  rw [h, he c] at h1
  simp only [entryV, exitV, Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  rw [h3] at h2
  split_ifs at h2 <;> omega
 obtain ⟨x0, p', hp', hk, hx0⟩ := Q7d (GT w t u d r) s e p
  (fun c => by rw [SimpleGraph.Walk.isPath_def, hp c]; exact hnd c) hse
  (fun i j hij v hv hv' => by
   rw [hp, hd] at hv hv'
   exact hij (Subtype.ext (hv.symm.trans hv')))
  (fun v => ⟨⟨u v.2.1, v.2.1, v.2.2, rfl⟩, by rw [hp, hd]⟩)
  m (by omega) X hXne hXdis hXconn hXadj
 refine Q1n n w t ht u d r hinj hnadj s e p' hp' hk ?_ x0 hx0
 intro x y hx hy hq hi hn
 refine ⟨⟨u x, x, hx, rfl⟩, ?_, ?_⟩
 ·have h1 := hf ⟨u x, x, hx, rfl⟩ x hx rfl
  have h2 := hi _ (hfx ⟨u x, x, hx, rfl⟩) (hux ⟨u x, x, hx, rfl⟩)
  have h3 : fx ⟨u x, x, hx, rfl⟩ = x := by
   grind
  rw [hs, h3]
 ·have h1 := hg ⟨u x, x, hx, rfl⟩ y hy hq.symm
  have h2 := hn _ (hfy ⟨u x, x, hx, rfl⟩) (huy ⟨u x, x, hx, rfl⟩)
  have h3 : fy ⟨u x, x, hx, rfl⟩ = y := by
   grind
  rw [he, h3]
end PClique
namespace PHer
theorem Qb (n w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) :
  TypeSol n w u d r ↔ ∃ col par, SolP n w u d r col par := by
 constructor
 ·rintro ⟨cB, cT, pB, pT, h⟩
  exact ⟨fun p => if p.2 then cT p.1 else cB p.1, fun p => if p.2 then pT p.1 else pB p.1, h⟩
 ·rintro ⟨col, par, h⟩
  refine ⟨fun x => col (x, false), fun x => col (x, true), fun x => par (x, false),
   fun x => par (x, true), ?_⟩
  have hcol : ∀ p : ℕ × Bool, (if p.2 then col (p.1, true) else col (p.1, false)) = col p := by
   rintro ⟨a, b⟩; cases b <;> rfl
  have hpar : ∀ p : ℕ × Bool, (if p.2 then par (p.1, true) else par (p.1, false)) = par p := by
   rintro ⟨a, b⟩; cases b <;> rfl
  simp only [hcol, hpar]
  exact h
theorem Q2j (m n l : ℕ) (ι : Fin m → Fin n) (hι : Function.Injective ι)
  (u' : ℕ → Fin m) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hu : ∀ x, x < l → u x = ι (u' x)) (h : TypeSol m l u' d r) : TypeSol n l u d r := by
 obtain ⟨col, par, h1, h2, h3, h4, h5, h6⟩ := (Qb m l u' d r).1 h
 have hne : ∀ p : ℕ × Bool, Option.map ι (col p) ≠ none ↔ col p ≠ none := by
  intro p; simp
 have e : ∀ (b : Bool) (f g : Option (Fin m)),
   (if b then Option.map ι f else Option.map ι g) = Option.map ι (if b then f else g) := by
  intro b f g; cases b <;> rfl
 refine (Qb n l u d r).2 ⟨fun p => Option.map ι (col p), par, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·intro p hp hc
  have hc' : col p ≠ none := (hne p).1 hc
  obtain ⟨a1, a2, a3, a4⟩ := h1 p hp hc'
  exact ⟨a1, a2, a3, by simp only [a4]⟩
 ·intro p q hp hq hc hd
  exact h2 p q hp hq ((hne p).1 hc) ((hne q).1 hd)
 ·intro x y hx hy hxy hr hz
  have hu1 : u' x = u' y := hι (by rw [← hu x hx, ← hu y hy]; exact hxy)
  have hz' : ∀ z, z < l → u' z = u' x → ¬ (r x < r z ∧ r z < r y) := by
   intro z hz1 hz2
   exact hz z hz1 (by rw [hu z hz1, hu x hx, hz2])
  have := h3 x y hx hy hu1 hr hz'
  dsimp only
  simp only [e]
  rw [this]
 ·intro x hx hmin
  have hmin' : ∀ z, z < l → u' z = u' x → ¬ r z < r x := by
   intro z hz1 hz2
   exact hmin z hz1 (by rw [hu z hz1, hu x hx, hz2])
  have := h4 x hx hmin'
  dsimp only
  simp only [e]
  rw [this, hu x hx]
  rfl
 ·intro x hx hmax
  have hmax' : ∀ z, z < l → u' z = u' x → ¬ r x < r z := by
   intro z hz1 hz2
   exact hmax z hz1 (by rw [hu z hz1, hu x hx, hz2])
  have := h5 x hx hmax'
  dsimp only
  simp only [e]
  rw [this, hu x hx]
  rfl
 ·obtain ⟨x, hx, hn⟩ := h6
  refine ⟨x, hx, ?_⟩
  rintro ⟨e1, e2⟩
  apply hn
  refine ⟨?_, e2⟩
  dsimp only at e1
  rw [hu x hx] at e1
  cases hc : col (x, false) with
  | none => rw [hc] at e1; simp at e1
  | some v =>
   rw [hc] at e1
   have := Option.some.inj e1
   rw [hι this]
def colS {α : Type} (a : ℕ) (col : ℕ × Bool → α) : ℕ × Bool → α := fun p => col (p.1 - a, p.2)
def parS (a : ℕ) (par : ℕ × Bool → ℕ × Bool) : ℕ × Bool → ℕ × Bool :=
  fun p => (a + (par (p.1 - a, p.2)).1, (par (p.1 - a, p.2)).2)
theorem Q1t (w a l : ℕ) (hal : a + l ≤ w) (x y : ℕ × Bool) (hx : x.1 < l) (hy : y.1 < l) :
  tpos l x < tpos l y ↔ tpos w (a + x.1, x.2) < tpos w (a + y.1, y.2) := by
 rcases x with ⟨x1, x2⟩
 rcases y with ⟨y1, y2⟩
 simp only at hx hy
 cases x2 <;> cases y2 <;> simp [tpos] <;> omega
theorem Q34 (w a l : ℕ) (hal : a + l ≤ w) (g e y : ℕ) (k f b : Bool)
  (hg1 : a ≤ g) (hg2 : g < a + l) (he1 : a ≤ e) (he2 : e < a + l) (hy : y < w)
  (hn : ¬ (a ≤ y ∧ y < a + l)) :
  tpos w (g, k) < tpos w (y, b) → tpos w (y, b) < tpos w (e, f) →
   tpos w (e, f) < tpos w (y, !b) → False := by
 cases k <;> cases f <;> cases b <;> simp [tpos] <;> omega
theorem Q33 (w a l : ℕ) (hal : a + l ≤ w) (g e y : ℕ) (k f b : Bool)
  (hg1 : a ≤ g) (hg2 : g < a + l) (he1 : a ≤ e) (he2 : e < a + l) (hy : y < w)
  (hn : ¬ (a ≤ y ∧ y < a + l)) :
  tpos w (y, b) < tpos w (g, k) → tpos w (g, k) < tpos w (y, !b) →
   tpos w (y, !b) < tpos w (e, f) → False := by
 cases k <;> cases f <;> cases b <;> simp [tpos] <;> omega
theorem Q32 (w y y' : ℕ) (b b' : Bool) (hy : y < w) (hy' : y' < w) :
  tpos w (y, b) < tpos w (y', b') → tpos w (y', b') < tpos w (y, !b) →
   tpos w (y, !b) < tpos w (y', !b') → False := by
 cases b <;> cases b' <;> simp [tpos] <;> omega
theorem Q2k (n w a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (hal : a + l ≤ w)
  (col : ℕ × Bool → Option (Fin n)) (par : ℕ × Bool → ℕ × Bool)
  (h : SolP n l (fun x => u (a + x)) (fun x => d (a + x)) (fun x => r (a + x)) col par) :
  (∀ p : ℕ × Bool, a ≤ p.1 → p.1 < a + l → colS a col p ≠ none →
   a ≤ (parS a par p).1 ∧ (parS a par p).1 < a + l ∧ parS a par p ≠ p ∧
   parS a par (parS a par p) = p ∧ colS a col (parS a par p) = colS a col p) ∧
  (∀ p q : ℕ × Bool, a ≤ p.1 → p.1 < a + l → a ≤ q.1 → q.1 < a + l →
   colS a col p ≠ none → colS a col q ≠ none →
   tpos w p < tpos w q → tpos w q < tpos w (parS a par p) →
   tpos w (parS a par p) < tpos w (parS a par q) → False) ∧
  (∀ x y, a ≤ x → x < a + l → a ≤ y → y < a + l → u x = u y → r x < r y →
   (∀ z, a ≤ z → z < a + l → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
   (if d x then colS a col (x, true) else colS a col (x, false)) =
    (if d y then colS a col (y, false) else colS a col (y, true))) ∧
  (∀ x, a ≤ x → x < a + l → (∀ z, a ≤ z → z < a + l → u z = u x → ¬ r z < r x) →
   (if d x then colS a col (x, false) else colS a col (x, true)) = some (u x)) ∧
  (∀ x, a ≤ x → x < a + l → (∀ z, a ≤ z → z < a + l → u z = u x → ¬ r x < r z) →
   (if d x then colS a col (x, true) else colS a col (x, false)) = some (u x)) ∧
  (∃ x, a ≤ x ∧ x < a + l ∧
   ¬ (colS a col (x, false) = some (u x) ∧ parS a par (x, false) = (x, true))) := by
 obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 ·rintro ⟨y, b⟩ hy1 hy2 hc
  simp only at hy1 hy2
  have hc' : col (y - a, b) ≠ none := hc
  obtain ⟨b1, b2, b3, b4⟩ := h1 (y - a, b) (by simp only; omega) hc'
  obtain ⟨⟨e, f⟩, hq⟩ : ∃ z, par (y - a, b) = z := ⟨_, rfl⟩
  rw [hq] at b1 b2 b3 b4
  simp only at b1
  have hya : a + (y - a) = y := by omega
  have hpp : parS a par (y, b) = (a + e, f) := by simp [parS, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·rw [hpp]; simp only; omega
  ·rw [hpp]; simp only; omega
  ·rw [hpp]
   intro hh
   have hh1 : a + e = y := congrArg Prod.fst hh
   have hh2 : f = b := congrArg Prod.snd hh
   exact b2 (Prod.ext (by show e = y - a; omega) hh2)
  ·rw [hpp]
   simp [parS, b3, hya]
  ·rw [hpp]
   simp [colS, b4]
 ·rintro ⟨y1, b1⟩ ⟨y2, b2⟩ hy1 hy2 hz1 hz2 hc hd t1 t2 t3
  simp only at hy1 hy2 hz1 hz2
  have hc' : col (y1 - a, b1) ≠ none := hc
  have hd' : col (y2 - a, b2) ≠ none := hd
  obtain ⟨c1, c2, c3, c4⟩ := h1 (y1 - a, b1) (by simp only; omega) hc'
  obtain ⟨d1, d2, d3, d4⟩ := h1 (y2 - a, b2) (by simp only; omega) hd'
  obtain ⟨⟨e1, f1⟩, hq1⟩ : ∃ z, par (y1 - a, b1) = z := ⟨_, rfl⟩
  obtain ⟨⟨e2, f2⟩, hq2⟩ : ∃ z, par (y2 - a, b2) = z := ⟨_, rfl⟩
  rw [hq1] at c1
  rw [hq2] at d1
  simp only at c1 d1
  have pp1 : parS a par (y1, b1) = (a + e1, f1) := by simp [parS, hq1]
  have pp2 : parS a par (y2, b2) = (a + e2, f2) := by simp [parS, hq2]
  rw [pp1] at t2 t3
  rw [pp2] at t3
  have ha1 : a + (y1 - a) = y1 := by omega
  have ha2 : a + (y2 - a) = y2 := by omega
  have s1 := (Q1t w a l hal (y1 - a, b1) (y2 - a, b2) (by simp only; omega)
   (by simp only; omega)).2 (by simpa [ha1, ha2] using t1)
  have s2 := (Q1t w a l hal (y2 - a, b2) (e1, f1) (by simp only; omega)
   (by simp only; omega)).2 (by simpa [ha2] using t2)
  have s3 := (Q1t w a l hal (e1, f1) (e2, f2) (by simp only; omega)
   (by simp only; omega)).2 (by simpa using t3)
  exact h2 (y1 - a, b1) (y2 - a, b2) (by simp only; omega) (by simp only; omega) hc' hd'
   s1 (by rw [hq1]; exact s2) (by rw [hq1, hq2]; exact s3)
 ·intro x y hx1 hx2 hy1 hy2 hu hr hz
  have ex : a + (x - a) = x := by omega
  have ey : a + (y - a) = y := by omega
  have := h3 (x - a) (y - a) (by omega) (by omega) (by simpa [ex, ey] using hu)
   (by simpa [ex, ey] using hr) (by
    intro z hz1 hz2
    have := hz (a + z) (by omega) (by omega) (by simpa [ex] using hz2)
    simpa [ex, ey] using this)
  simpa [colS, ex, ey] using this
 ·intro x hx1 hx2 hz
  have ex : a + (x - a) = x := by omega
  have := h4 (x - a) (by omega) (by
    intro z hz1 hz2
    have := hz (a + z) (by omega) (by omega) (by simpa [ex] using hz2)
    simpa [ex] using this)
  simpa [colS, ex] using this
 ·intro x hx1 hx2 hz
  have ex : a + (x - a) = x := by omega
  have := h5 (x - a) (by omega) (by
    intro z hz1 hz2
    have := hz (a + z) (by omega) (by omega) (by simpa [ex] using hz2)
    simpa [ex] using this)
  simpa [colS, ex] using this
 ·obtain ⟨x, hx, hn⟩ := h6
  refine ⟨a + x, by omega, by omega, ?_⟩
  have ha : a + x - a = x := by omega
  rintro ⟨e1, e2⟩
  apply hn
  refine ⟨by simpa [colS, ha] using e1, ?_⟩
  have e2' := congrArg Prod.fst e2
  have e2'' := congrArg Prod.snd e2
  simp [parS, ha] at e2' e2''
  exact Prod.ext e2' e2''
def MaxB (a l : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) (x y : ℕ) : Prop :=
  a ≤ x ∧ x < a + l ∧ u x = u y ∧ r x < r y ∧
    ∀ z, a ≤ z → z < a + l → u z = u y → r z < r y → r z ≤ r x
open Classical in
noncomputable def cOut (n a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
    (col0 : ℕ × Bool → Option (Fin n)) (y : ℕ) : Option (Fin n) :=
  if h : ∃ x, MaxB a l u r x y then
    (if d h.choose then col0 (h.choose, true) else col0 (h.choose, false))
  else some (u y)
theorem Q2m (n w a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (hal : a + l ≤ w)
  (col0 : ℕ × Bool → Option (Fin n)) {x y : ℕ} (hx : MaxB a l u r x y) :
  cOut n a l u d r col0 y = if d x then col0 (x, true) else col0 (x, false) := by
 have h : ∃ x, MaxB a l u r x y := ⟨x, hx⟩
 unfold cOut
 rw [dif_pos h]
 have hs := h.choose_spec
 have : h.choose = x := by
  have h1 := hs.2.2.2.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
  have h2 := hx.2.2.2.2 _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  by_contra hne
  have := hs.2.1
  have := hx.2.1
  exact hinj _ _ (by omega) (by omega) hne (hs.2.2.1.trans hx.2.2.1.symm) (by omega)
 rw [this]
theorem Q1g (n a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (col0 : ℕ × Bool → Option (Fin n)) {y : ℕ}
  (hno : ¬ ∃ x, a ≤ x ∧ x < a + l ∧ u x = u y ∧ r x < r y) :
  cOut n a l u d r col0 y = some (u y) := by
 unfold cOut
 rw [dif_neg]
 rintro ⟨x, hx⟩
 exact hno ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
theorem Q2g (n a l : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) {y : ℕ}
  (h : ∃ x, a ≤ x ∧ x < a + l ∧ u x = u y ∧ r x < r y) : ∃ x, MaxB a l u r x y := by
 classical
 obtain ⟨x0, h1, h2, h3, h4⟩ := h
 have hne : ((Finset.Ico a (a + l)).filter (fun x => u x = u y ∧ r x < r y)).Nonempty :=
  ⟨x0, by simp [Finset.mem_filter, h1, h2, h3, h4]⟩
 obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image _ r hne
 simp only [Finset.mem_filter, Finset.mem_Ico] at hxS
 refine ⟨x, hxS.1.1, hxS.1.2, hxS.2.1, hxS.2.2, ?_⟩
 intro z hz1 hz2 hz3 hz4
 exact hmax z (by simp [Finset.mem_filter, hz1, hz2, hz3, hz4])
theorem Q4s (n w a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (hal : a + l ≤ w)
  (col0 : ℕ × Bool → Option (Fin n)) (par0 : ℕ × Bool → ℕ × Bool)
  (T1 : ∀ p : ℕ × Bool, a ≤ p.1 → p.1 < a + l → col0 p ≠ none →
   a ≤ (par0 p).1 ∧ (par0 p).1 < a + l ∧ par0 p ≠ p ∧
   par0 (par0 p) = p ∧ col0 (par0 p) = col0 p)
  (T2 : ∀ p q : ℕ × Bool, a ≤ p.1 → p.1 < a + l → a ≤ q.1 → q.1 < a + l →
   col0 p ≠ none → col0 q ≠ none →
   tpos w p < tpos w q → tpos w q < tpos w (par0 p) →
   tpos w (par0 p) < tpos w (par0 q) → False)
  (W3 : ∀ x y, a ≤ x → x < a + l → a ≤ y → y < a + l → u x = u y → r x < r y →
   (∀ z, a ≤ z → z < a + l → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
   (if d x then col0 (x, true) else col0 (x, false)) =
    (if d y then col0 (y, false) else col0 (y, true)))
  (W4 : ∀ x, a ≤ x → x < a + l → (∀ z, a ≤ z → z < a + l → u z = u x → ¬ r z < r x) →
   (if d x then col0 (x, false) else col0 (x, true)) = some (u x))
  (W5 : ∀ x, a ≤ x → x < a + l → (∀ z, a ≤ z → z < a + l → u z = u x → ¬ r x < r z) →
   (if d x then col0 (x, true) else col0 (x, false)) = some (u x))
  (W6 : ∃ x, a ≤ x ∧ x < a + l ∧ ¬ (col0 (x, false) = some (u x) ∧ par0 (x, false) = (x, true))) :
  ∃ col par, SolP n w u d r col par := by
 classical
 obtain ⟨col', hcol'⟩ : ∃ col' : ℕ × Bool → Option (Fin n), ∀ p, col' p =
   if a ≤ p.1 ∧ p.1 < a + l then col0 p else cOut n a l u d r col0 p.1 := ⟨_, fun _ => rfl⟩
 obtain ⟨par', hpar'⟩ : ∃ par' : ℕ × Bool → ℕ × Bool, ∀ p, par' p =
   if a ≤ p.1 ∧ p.1 < a + l then par0 p else (p.1, !p.2) := ⟨_, fun _ => rfl⟩
 have hcW : ∀ p : ℕ × Bool, a ≤ p.1 → p.1 < a + l → col' p = col0 p := by
  intro p h1 h2; rw [hcol', if_pos ⟨h1, h2⟩]
 have hcO : ∀ p : ℕ × Bool, ¬ (a ≤ p.1 ∧ p.1 < a + l) →
   col' p = cOut n a l u d r col0 p.1 := by
  intro p h; rw [hcol', if_neg h]
 have hpW : ∀ p : ℕ × Bool, a ≤ p.1 → p.1 < a + l → par' p = par0 p := by
  intro p h1 h2; rw [hpar', if_pos ⟨h1, h2⟩]
 have hpO : ∀ p : ℕ × Bool, ¬ (a ≤ p.1 ∧ p.1 < a + l) → par' p = (p.1, !p.2) := by
  intro p h; rw [hpar', if_neg h]
 have hoO : ∀ x : ℕ, ¬ (a ≤ x ∧ x < a + l) →
   (if d x then col' (x, true) else col' (x, false)) = cOut n a l u d r col0 x := by
  intro x hx
  rw [hcO (x, true) hx, hcO (x, false) hx]
  simp
 have hiO : ∀ x : ℕ, ¬ (a ≤ x ∧ x < a + l) →
   (if d x then col' (x, false) else col' (x, true)) = cOut n a l u d r col0 x := by
  intro x hx
  rw [hcO (x, true) hx, hcO (x, false) hx]
  simp
 have hnb : ∀ x y, x < w → y < w → ¬ (a ≤ x ∧ x < a + l) → u x = u y → r x < r y →
   (∀ z, z < w → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
   ∀ z, a ≤ z → z < a + l → u z = u y → r z < r y → r z < r x := by
  intro x y hx hy hxn hu hr hz z hz1 hz2 hzu hzr
  have hne : r z ≠ r x := hinj z x (by omega) hx
   (by intro h; subst h; exact hxn ⟨hz1, hz2⟩) (hzu.trans hu.symm)
  by_contra hge
  have hlt : r x < r z := by omega
  exact hz z (by omega) (hzu.trans hu.symm) ⟨hlt, hzr⟩
 refine ⟨col', par', ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·
  rintro ⟨y, b⟩ hp hc
  simp only at hp
  by_cases hin : a ≤ y ∧ y < a + l
  ·rw [hcW (y, b) hin.1 hin.2] at hc
   obtain ⟨t1, t2, t3, t4, t5⟩ := T1 (y, b) hin.1 hin.2 hc
   rw [hpW (y, b) hin.1 hin.2, hpW _ t1 t2, hcW _ t1 t2, hcW (y, b) hin.1 hin.2]
   exact ⟨by omega, t3, t4, t5⟩
  ·rw [hpO (y, b) hin, hpO (y, !b) hin, hcO (y, !b) hin, hcO (y, b) hin]
   refine ⟨hp, ?_, ?_, rfl⟩
   ·intro hh
    have := congrArg Prod.snd hh
    simp at this
   ·simp
 ·
  rintro ⟨y1, b1⟩ ⟨y2, b2⟩ hp hq hcp hcq h1 h2 h3
  simp only at hp hq
  by_cases hpi : a ≤ y1 ∧ y1 < a + l
  ·rw [hcW (y1, b1) hpi.1 hpi.2] at hcp
   obtain ⟨t1, t2, t3, t4, t5⟩ := T1 (y1, b1) hpi.1 hpi.2 hcp
   rw [hpW (y1, b1) hpi.1 hpi.2] at h2 h3
   by_cases hqi : a ≤ y2 ∧ y2 < a + l
   ·rw [hcW (y2, b2) hqi.1 hqi.2] at hcq
    rw [hpW (y2, b2) hqi.1 hqi.2] at h3
    exact T2 (y1, b1) (y2, b2) hpi.1 hpi.2 hqi.1 hqi.2 hcp hcq h1 h2 h3
   ·rw [hpO (y2, b2) hqi] at h3
    exact Q34 w a l hal y1 (par0 (y1, b1)).1 y2 b1 (par0 (y1, b1)).2 b2
     hpi.1 hpi.2 t1 t2 hq hqi h1 h2 h3
  ·by_cases hqi : a ≤ y2 ∧ y2 < a + l
   ·rw [hcW (y2, b2) hqi.1 hqi.2] at hcq
    obtain ⟨s1, s2, s3, s4, s5⟩ := T1 (y2, b2) hqi.1 hqi.2 hcq
    rw [hpO (y1, b1) hpi] at h2 h3
    rw [hpW (y2, b2) hqi.1 hqi.2] at h3
    exact Q33 w a l hal y2 (par0 (y2, b2)).1 y1 b2 (par0 (y2, b2)).2 b1
     hqi.1 hqi.2 s1 s2 hp hpi h1 h2 h3
   ·rw [hpO (y1, b1) hpi] at h2 h3
    rw [hpO (y2, b2) hqi] at h3
    exact Q32 w y1 y2 b1 b2 hp hq h1 h2 h3
 ·
  intro x y hx hy hu hr hz
  by_cases hxi : a ≤ x ∧ x < a + l
  ·by_cases hyi : a ≤ y ∧ y < a + l
   ·rw [hcW (x, true) hxi.1 hxi.2, hcW (x, false) hxi.1 hxi.2,
     hcW (y, true) hyi.1 hyi.2, hcW (y, false) hyi.1 hyi.2]
    exact W3 x y hxi.1 hxi.2 hyi.1 hyi.2 hu hr
     (fun z hz1 hz2 hzu => hz z (by omega) hzu)
   ·rw [hcW (x, true) hxi.1 hxi.2, hcW (x, false) hxi.1 hxi.2]
    have e : (if d y then col' (y, false) else col' (y, true)) =
      cOut n a l u d r col0 y := hiO y hyi
    rw [e, Q2m n w a l u d r hinj hal col0 (x := x)]
    refine ⟨hxi.1, hxi.2, hu, hr, ?_⟩
    intro z hz1 hz2 hzu hzr
    by_contra hgt
    exact hz z (by omega) (hzu.trans hu.symm) ⟨by omega, hzr⟩
  ·have e : (if d x then col' (x, true) else col' (x, false)) =
     cOut n a l u d r col0 x := hoO x hxi
   rw [e]
   by_cases hex : ∃ z, a ≤ z ∧ z < a + l ∧ u z = u x ∧ r z < r x
   ·obtain ⟨xs, hM⟩ := Q2g n a l u r hex
    rw [Q2m n w a l u d r hinj hal col0 hM]
    by_cases hyi : a ≤ y ∧ y < a + l
    ·rw [hcW (y, true) hyi.1 hyi.2, hcW (y, false) hyi.1 hyi.2]
     refine W3 xs y hM.1 hM.2.1 hyi.1 hyi.2 (hM.2.2.1.trans hu) (by have := hM.2.2.2.1; omega) ?_
     intro z hz1 hz2 hzu ⟨hzr1, hzr2⟩
     have hzx : u z = u x := hzu.trans hM.2.2.1
     have hne : r z ≠ r x := hinj z x (by omega) hx
      (by intro h; subst h; exact hxi ⟨hz1, hz2⟩) hzx
     by_cases hlt : r z < r x
     ·have := hM.2.2.2.2 z hz1 hz2 hzx hlt
      omega
     ·have hgt : r x < r z := by omega
      exact hz z (by omega) hzx ⟨hgt, hzr2⟩
    ·rw [hiO y hyi]
     have hM' : MaxB a l u r xs y := by
      refine ⟨hM.1, hM.2.1, hM.2.2.1.trans hu, by have := hM.2.2.2.1; omega, ?_⟩
      intro z hz1 hz2 hzu hzr
      have := hnb x y hx hy hxi hu hr hz z hz1 hz2 hzu hzr
      exact hM.2.2.2.2 z hz1 hz2 (hzu.trans hu.symm) this
     rw [Q2m n w a l u d r hinj hal col0 hM']
   ·rw [Q1g n a l u d r col0 hex]
    by_cases hyi : a ≤ y ∧ y < a + l
    ·rw [hcW (y, true) hyi.1 hyi.2, hcW (y, false) hyi.1 hyi.2]
     rw [hu]
     refine Eq.symm (W4 y hyi.1 hyi.2 ?_)
     intro z hz1 hz2 hzu hzr
     have hzx : u z = u x := hzu.trans hu.symm
     have hne : r z ≠ r x := hinj z x (by omega) hx
      (by intro h; subst h; exact hxi ⟨hz1, hz2⟩) hzx
     by_cases hlt : r z < r x
     ·exact hex ⟨z, hz1, hz2, hzx, hlt⟩
     ·have hgt : r x < r z := by omega
      exact hz z (by omega) hzx ⟨hgt, hzr⟩
    ·rw [hiO y hyi, Q1g n a l u d r col0, hu]
     rintro ⟨z, hz1, hz2, hzu, hzr⟩
     have := hnb x y hx hy hxi hu hr hz z hz1 hz2 hzu hzr
     exact hex ⟨z, hz1, hz2, hzu.trans hu.symm, this⟩
 ·
  intro x hx hmin
  by_cases hxi : a ≤ x ∧ x < a + l
  ·rw [hcW (x, true) hxi.1 hxi.2, hcW (x, false) hxi.1 hxi.2]
   exact W4 x hxi.1 hxi.2 (fun z hz1 hz2 hzu => hmin z (by omega) hzu)
  ·rw [hiO x hxi]
   apply Q1g
   rintro ⟨z, hz1, hz2, hzu, hzr⟩
   exact hmin z (by omega) hzu hzr
 ·
  intro x hx hmax
  by_cases hxi : a ≤ x ∧ x < a + l
  ·rw [hcW (x, true) hxi.1 hxi.2, hcW (x, false) hxi.1 hxi.2]
   exact W5 x hxi.1 hxi.2 (fun z hz1 hz2 hzu => hmax z (by omega) hzu)
  ·rw [hoO x hxi]
   by_cases hex : ∃ z, a ≤ z ∧ z < a + l ∧ u z = u x ∧ r z < r x
   ·obtain ⟨xs, hM⟩ := Q2g n a l u r hex
    rw [Q2m n w a l u d r hinj hal col0 hM, ← hM.2.2.1]
    apply W5 xs hM.1 hM.2.1
    intro z hz1 hz2 hzu hzr
    have hzx : u z = u x := hzu.trans hM.2.2.1
    have hne : r z ≠ r x := hinj z x (by omega) hx
     (by intro h; subst h; exact hxi ⟨hz1, hz2⟩) hzx
    by_cases hlt : r z < r x
    ·have := hM.2.2.2.2 z hz1 hz2 hzx hlt
     omega
    ·have hgt : r x < r z := by omega
     exact hmax z (by omega) hzx hgt
   ·exact Q1g n a l u d r col0 hex
 ·obtain ⟨x, hx1, hx2, hn⟩ := W6
  refine ⟨x, by omega, ?_⟩
  rw [hcW (x, false) hx1 hx2, hpW (x, false) hx1 hx2]
  exact hn
theorem Q2z (n w a l : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (hal : a + l ≤ w)
  (h : TypeSol n l (fun x => u (a + x)) (fun x => d (a + x)) (fun x => r (a + x))) :
  TypeSol n w u d r := by
 obtain ⟨col, par, hS⟩ := (Qb n l _ _ _).1 h
 obtain ⟨T1, T2, W3, W4, W5, W6⟩ := Q2k n w a l u d r hal col par hS
 obtain ⟨col', par', hS'⟩ := Q4s n w a l u d r hinj hal (colS a col) (parS a par)
  T1 T2 W3 W4 W5 W6
 exact (Qb n w u d r).2 ⟨col', par', hS'⟩
def N1pc (P Q : ℕ × Bool) (p : ℕ × Bool) : Option (Fin 1) := if p = P ∨ p = Q then some 0 else none
def N1pp (P Q : ℕ × Bool) (p : ℕ × Bool) : ℕ × Bool := if p = P then Q else if p = Q then P else p
lemma N1c1 (P Q : ℕ × Bool) (hP : P.1 < 2) (hQ : Q.1 < 2) (hne : P.1 ≠ Q.1) (p : ℕ × Bool)
  (hp : p.1 < 2) (hc : N1pc P Q p ≠ none) :
  (N1pp P Q p).1 < 2 ∧ N1pp P Q p ≠ p ∧ N1pp P Q (N1pp P Q p) = p ∧
   N1pc P Q (N1pp P Q p) = N1pc P Q p := by
 have hPQ : P ≠ Q := fun h => hne (by rw [h])
 have hQP : Q ≠ P := hPQ.symm
 have hc' : p = P ∨ p = Q := by
  by_contra hh
  exact hc (by simp [N1pc, hh])
 rcases hc' with rfl | rfl
 ·simp [N1pp, N1pc, hPQ, hQP, hQ]
 ·simp [N1pp, N1pc, hPQ, hQP, hP]
lemma N1c2 (P Q : ℕ × Bool) (hne : P.1 ≠ Q.1) (p q : ℕ × Bool)
  (hc : N1pc P Q p ≠ none) (hd : N1pc P Q q ≠ none)
  (h1 : tpos 2 p < tpos 2 q) (h2 : tpos 2 q < tpos 2 (N1pp P Q p))
  (h3 : tpos 2 (N1pp P Q p) < tpos 2 (N1pp P Q q)) : False := by
 have hPQ : P ≠ Q := fun h => hne (by rw [h])
 have hQP : Q ≠ P := hPQ.symm
 have hp : p = P ∨ p = Q := by
  by_contra hh
  exact hc (by simp [N1pc, hh])
 have hq : q = P ∨ q = Q := by
  by_contra hh
  exact hd (by simp [N1pc, hh])
 rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
  simp [N1pp, hPQ, hQP] at h1 h2 h3 <;> omega
lemma N1c6 (P Q : ℕ × Bool) (hne : P.1 ≠ Q.1) :
  ¬ (N1pc P Q (0, false) = some 0 ∧ N1pp P Q (0, false) = (0, true)) := by
 have hPQ : P ≠ Q := fun h => hne (by rw [h])
 rintro ⟨h1, h2⟩
 by_cases hP : (0, false) = P
 ·subst hP
  simp [N1pp, hPQ] at h2
  exact hne (by rw [h2])
 ·by_cases hQ : (0, false) = Q
  ·subst hQ
   simp [N1pp, hP] at h2
   exact hne (by rw [h2])
  ·simp [N1pc, hP, hQ] at h1
theorem Q1d : TypeSolvable 1 2 := by
 intro u d r h
 have hu : ∀ x y, u x = u y := fun x y => Subsingleton.elim _ _
 have h01 : r 0 ≠ r 1 := h 0 1 (by norm_num) (by norm_num) (by norm_num) (hu 0 1)
 have gen : ∀ P Q : ℕ × Bool, P.1 < 2 → Q.1 < 2 → P.1 ≠ Q.1 →
   (∀ x y, x < 2 → y < 2 → u x = u y → r x < r y →
    (∀ z, z < 2 → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
    (if d x then N1pc P Q (x, true) else N1pc P Q (x, false)) =
     (if d y then N1pc P Q (y, false) else N1pc P Q (y, true))) →
   (∀ x, x < 2 → (∀ z, z < 2 → u z = u x → ¬ r z < r x) →
    (if d x then N1pc P Q (x, false) else N1pc P Q (x, true)) = some (u x)) →
   (∀ x, x < 2 → (∀ z, z < 2 → u z = u x → ¬ r x < r z) →
    (if d x then N1pc P Q (x, true) else N1pc P Q (x, false)) = some (u x)) →
   ∃ (cB cT : ℕ → Option (Fin 1)) (pB pT : ℕ → ℕ × Bool),
  let col : ℕ × Bool → Option (Fin 1) := fun p => if p.2 then cT p.1 else cB p.1
  let par : ℕ × Bool → ℕ × Bool := fun p => if p.2 then pT p.1 else pB p.1
  (∀ p : ℕ × Bool, p.1 < 2 → col p ≠ none →
    (par p).1 < 2 ∧ par p ≠ p ∧ par (par p) = p ∧ col (par p) = col p) ∧
   (∀ p q : ℕ × Bool, p.1 < 2 → q.1 < 2 → col p ≠ none → col q ≠ none →
    tpos 2 p < tpos 2 q → tpos 2 q < tpos 2 (par p) → tpos 2 (par p) < tpos 2 (par q) → False) ∧
   (∀ x y, x < 2 → y < 2 → u x = u y → r x < r y →
    (∀ z, z < 2 → u z = u x → ¬ (r x < r z ∧ r z < r y)) →
    (if d x then cT x else cB x) = (if d y then cB y else cT y)) ∧
   (∀ x, x < 2 → (∀ z, z < 2 → u z = u x → ¬ r z < r x) →
    (if d x then cB x else cT x) = some (u x)) ∧
   (∀ x, x < 2 → (∀ z, z < 2 → u z = u x → ¬ r x < r z) →
    (if d x then cT x else cB x) = some (u x)) ∧
   (∃ x, x < 2 ∧ ¬ (cB x = some (u x) ∧ pB x = (x, true))) := by
  intro P Q hP hQ hne h3 h4 h5
  refine ⟨fun x => N1pc P Q (x, false), fun x => N1pc P Q (x, true),
   fun x => N1pp P Q (x, false), fun x => N1pp P Q (x, true), ?_⟩
  have hcol : ∀ p : ℕ × Bool, (if p.2 then N1pc P Q (p.1, true) else N1pc P Q (p.1, false))
    = N1pc P Q p := by
   rintro ⟨a, b⟩; cases b <;> rfl
  have hpar : ∀ p : ℕ × Bool, (if p.2 then N1pp P Q (p.1, true) else N1pp P Q (p.1, false))
    = N1pp P Q p := by
   rintro ⟨a, b⟩; cases b <;> rfl
  simp only [hcol, hpar]
  refine ⟨fun p hp hc => N1c1 P Q hP hQ hne p hp hc, ?_, h3, h4, h5, ⟨0, by norm_num, ?_⟩⟩
  ·intro p q _ _ hc hd h1 h2 h3
   exact N1c2 P Q hne p q hc hd h1 h2 h3
  ·have := N1c6 P Q hne
   have h0 : u 0 = 0 := Subsingleton.elim _ _
   rw [h0]
   simpa using this
 have hsw : ∀ x y, u x = u y → r x < r y → x < 2 → y < 2 → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  intro x y _ hr hx hy
  interval_cases x <;> interval_cases y <;> omega
 rcases lt_or_gt_of_ne h01 with hlt | hgt
 ·refine gen (if d 0 then (0, false) else (0, true)) (if d 1 then (1, true) else (1, false))
   (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ?_ ?_ ?_
  ·intro x y hx hy _ hr _
   rcases hsw x y (hu x y) hr hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
   ·omega
  ·intro x hx hmin
   have hux : u x = 0 := Subsingleton.elim _ _
   rw [hux]
   interval_cases x
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
   ·exact ((hmin 0 (by norm_num) (hu 0 1)) hlt).elim
  ·intro x hx hmax
   have hux : u x = 0 := Subsingleton.elim _ _
   rw [hux]
   interval_cases x
   ·exact ((hmax 1 (by norm_num) (hu 1 0)) hlt).elim
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
 ·refine gen (if d 1 then (1, false) else (1, true)) (if d 0 then (0, true) else (0, false))
   (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ?_ ?_ ?_
  ·intro x y hx hy _ hr _
   rcases hsw x y (hu x y) hr hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   ·omega
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
  ·intro x hx hmin
   have hux : u x = 0 := Subsingleton.elim _ _
   rw [hux]
   interval_cases x
   ·exact ((hmin 1 (by norm_num) (hu 1 0)) hgt).elim
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
  ·intro x hx hmax
   have hux : u x = 0 := Subsingleton.elim _ _
   rw [hux]
   interval_cases x
   ·cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp [N1pc, hd0, hd1]
   ·exact ((hmax 0 (by norm_num) (hu 0 1)) hgt).elim
theorem Qu (n w x : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (hx : x + 1 < w)
  (hxx : u x = u (x + 1)) : TypeSol n w u d r := by
 have hux : ∀ i, i < 2 → u (x + i) = (fun _ : Fin 1 => u x) ((fun _ : ℕ => (0 : Fin 1)) i) := by
  intro i hi
  interval_cases i
  ·rfl
  ·exact hxx.symm
 have h1 : TypeSol 1 2 (fun _ => (0 : Fin 1)) (fun i => d (x + i)) (fun i => r (x + i)) :=
  Q1d _ _ _ (fun i j hi hj hij _ =>
   hinj (x + i) (x + j) (by omega) (by omega) (by omega)
    ((hux i hi).trans (hux j hj).symm))
 have h2 := Q2j 1 n 2 (fun _ => u x) (fun a b _ => Subsingleton.elim a b)
  (fun _ => (0 : Fin 1)) (fun i => u (x + i)) (fun i => d (x + i)) (fun i => r (x + i))
  hux h1
 exact Q2z n w x 2 u d r hinj (by omega) h2
end PHer
namespace PZ1
open PHer
structure Sys (n : ℕ) (P : Type) where
  dom : P → Prop
  lt : P → P → Prop
  ch : P → P → Prop
  term : P → Prop
  tc : P → Fin n
def Sys.CP {n : ℕ} {P : Type} (S : Sys n P) (col : P → Option (Fin n)) (par : P → P) : Prop :=
  (∀ p, S.dom p → col p ≠ none → S.dom (par p) ∧ par p ≠ p ∧ par (par p) = p ∧ col (par p) = col p) ∧
  (∀ p q, S.dom p → S.dom q → col p ≠ none → col q ≠ none →
    S.lt p q → S.lt q (par p) → S.lt (par p) (par q) → False) ∧
  (∀ p q, S.dom p → S.ch p q → col p = col q) ∧
  (∀ p, S.dom p → S.term p → col p = some (S.tc p))
def Sys.Conn {n : ℕ} {P : Type} (S : Sys n P) : Prop := ∃ col par, S.CP col par
def Sys.Sol {n : ℕ} {P : Type} (S : Sys n P) : Prop := ∃ col par, S.CP col par ∧ ∃ p, S.dom p ∧ col p = none
open Classical in
theorem Sys.pull {n : ℕ} {P P' : Type} (S : Sys n P) (S' : Sys n P') (I : P → Prop) (f : P → P') (g : P' → P)
  (h1 : ∀ p, I p → S.dom p ∧ S'.dom (f p) ∧ g (f p) = p)
  (h2 : ∀ p', S'.dom p' → I (g p') ∧ f (g p') = p')
  (h3 : ∀ p q, I p → I q → S.lt p q → S'.lt (f p) (f q))
  (h4 : ∀ p q, S.dom p → S.ch p q → (I p → I q ∧ S'.ch (f p) (f q)) ∧ (¬ I p → ¬ I q))
  (h5 : ∀ p, S.dom p → S.term p → I p ∧ S'.term (f p) ∧ S.tc p = S'.tc (f p))
  (col' : P' → Option (Fin n)) (par' : P' → P') (h : S'.CP col' par') :
  S.CP (fun p => if I p then col' (f p) else none) (fun p => g (par' (f p))) := by
 obtain ⟨c1, c2, c3, c4⟩ := h
 have key : ∀ p, S.dom p → (if I p then col' (f p) else none) ≠ none →
   I p ∧ col' (f p) ≠ none ∧ I (g (par' (f p))) ∧ f (g (par' (f p))) = par' (f p) := by
  intro p hp hc
  by_cases hI : I p
  ·rw [if_pos hI] at hc
   have := c1 (f p) (h1 p hI).2.1 hc
   exact ⟨hI, hc, h2 _ this.1⟩
  ·rw [if_neg hI] at hc; exact absurd rfl hc
 refine ⟨?_, ?_, ?_, ?_⟩
 ·intro p hp hc
  obtain ⟨hI, hc', hI2, hf2⟩ := key p hp hc
  obtain ⟨d1, d2, d3, d4⟩ := c1 (f p) (h1 p hI).2.1 hc'
  refine ⟨(h1 _ hI2).1, ?_, ?_, ?_⟩
  ·intro e; apply d2; rw [← hf2]; exact congrArg f e
  ·show g (par' (f (g (par' (f p))))) = p
   rw [hf2, d3]; exact (h1 p hI).2.2
  ·show (if I (g (par' (f p))) then col' (f (g (par' (f p)))) else none) = (if I p then col' (f p) else none)
   rw [if_pos hI2, if_pos hI, hf2, d4]
 ·intro p q hp hq hcp hcq l1 l2 l3
  obtain ⟨hI, hc', hI2, hf2⟩ := key p hp hcp
  obtain ⟨hJ, hd', hJ2, hg2⟩ := key q hq hcq
  refine c2 (f p) (f q) (h1 p hI).2.1 (h1 q hJ).2.1 hc' hd' (h3 _ _ hI hJ l1) ?_ ?_
  ·have := h3 _ _ hJ hI2 l2; rwa [hf2] at this
  ·have := h3 _ _ hI2 hJ2 l3; rwa [hf2, hg2] at this
 ·intro p q hp hch
  have := h4 p q hp hch
  show (if I p then col' (f p) else none) = (if I q then col' (f q) else none)
  by_cases hI : I p
  ·rw [if_pos hI, if_pos (this.1 hI).1]; exact c3 _ _ (h1 p hI).2.1 (this.1 hI).2
  ·rw [if_neg hI, if_neg (this.2 hI)]
 ·intro p hp ht
  obtain ⟨hI, ht', htc⟩ := h5 p hp ht
  show (if I p then col' (f p) else none) = some (S.tc p)
  rw [if_pos hI, htc]; exact c4 _ (h1 p hI).2.1 ht'
theorem Sys.pull_all {n : ℕ} {P P' : Type} (S : Sys n P) (S' : Sys n P') (I : P → Prop) (f : P → P') (g : P' → P)
  (h1 : ∀ p, I p → S.dom p ∧ S'.dom (f p) ∧ g (f p) = p)
  (h2 : ∀ p', S'.dom p' → I (g p') ∧ f (g p') = p')
  (h3 : ∀ p q, I p → I q → S.lt p q → S'.lt (f p) (f q))
  (h4 : ∀ p q, S.dom p → S.ch p q → (I p → I q ∧ S'.ch (f p) (f q)) ∧ (¬ I p → ¬ I q))
  (h5 : ∀ p, S.dom p → S.term p → I p ∧ S'.term (f p) ∧ S.tc p = S'.tc (f p)) :
  (S'.Conn → S.Conn) ∧ (S'.Conn → (∃ p, S.dom p ∧ ¬ I p) → S.Sol) ∧ (S'.Sol → S.Sol) := by
 classical
 refine ⟨?_, ?_, ?_⟩
 ·rintro ⟨col', par', h⟩
  exact ⟨_, _, Sys.pull S S' I f g h1 h2 h3 h4 h5 col' par' h⟩
 ·rintro ⟨col', par', h⟩ ⟨p, hp, hI⟩
  exact ⟨_, _, Sys.pull S S' I f g h1 h2 h3 h4 h5 col' par' h, p, hp, if_neg hI⟩
 ·rintro ⟨col', par', h, p', hp', hn⟩
  refine ⟨_, _, Sys.pull S S' I f g h1 h2 h3 h4 h5 col' par' h, g p', (h1 _ (h2 p' hp').1).1, ?_⟩
  show (if I (g p') then col' (f (g p')) else none) = none
  rw [if_pos (h2 p' hp').1, (h2 p' hp').2, hn]
structure CS (n : ℕ) where
  B : ℕ
  m : ℕ → ℕ
  tm : ℕ → Bool
  τ : ℕ → ℕ
  ε : ℕ → Bool
  tc : ℕ → ℕ → Fin n
def CS.sys {n : ℕ} (S : CS n) : Sys n (ℕ × ℕ) where
  dom p := p.1 < S.B ∧ p.2 < S.m p.1
  lt p q := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  ch p q := S.tm p.1 = false ∧ q = (S.τ p.1, if S.ε p.1 then p.2 else S.m p.1 - 1 - p.2)
  term p := S.tm p.1 = true
  tc p := S.tc p.1 p.2
def CS.WF {n : ℕ} (S : CS n) : Prop :=
  ∀ b, b < S.B → S.tm b = false →
    S.τ b < S.B ∧ S.τ b ≠ b ∧ S.τ (S.τ b) = b ∧ S.tm (S.τ b) = false ∧ S.m (S.τ b) = S.m b ∧
      S.ε (S.τ b) = S.ε b
def CS.AG {n : ℕ} (S' S : CS n) : Prop :=
  S'.B = S.B ∧ ∀ b, b < S.B → S'.tm b = S.tm b ∧
    (S.tm b = false → S'.τ b = S.τ b ∧ S'.ε b = S.ε b ∧ S'.m b ≤ S.m b) ∧
    (S.tm b = true → S'.m b = S.m b ∧ ∀ j, j < S.m b → S'.tc b j = S.tc b j)
def CS.sh {n : ℕ} (S' S : CS n) (b : ℕ) : ℕ :=
  if S.tm b = false ∧ S.ε b = false ∧ S.τ b < b then S.m b - S'.m b else 0
theorem CS.mono_aux {n : ℕ} (S' S : CS n) (hW : S.WF) (hW' : S'.WF) (hA : S'.AG S)
  (b j : ℕ) (hb : b < S.B) (ht : S.tm b = false) (hj : j < S.m b)
  (hI : S'.sh S b ≤ j ∧ j < S'.sh S b + S'.m b) :
  S'.sh S (S.τ b) ≤ (if S.ε b then j else S.m b - 1 - j) ∧
  (if S.ε b then j else S.m b - 1 - j) < S'.sh S (S.τ b) + S'.m (S.τ b) ∧
  (if S.ε b then j else S.m b - 1 - j) - S'.sh S (S.τ b) =
   (if S.ε b then j - S'.sh S b else S'.m b - 1 - (j - S'.sh S b)) := by
 obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW b hb ht
 obtain ⟨a1, a2, -⟩ := hA.2 b hb
 obtain ⟨a3, a4, a5⟩ := a2 ht
 have hb' : b < S'.B := hA.1 ▸ hb
 obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hW' b hb' (a1.trans ht)
 rw [a3] at v5
 have s0 : ∀ c, ¬ (S.tm c = false ∧ S.ε c = false ∧ S.τ c < c) → S'.sh S c = 0 := fun c h => if_neg h
 have s1 : ∀ c, (S.tm c = false ∧ S.ε c = false ∧ S.τ c < c) → S'.sh S c = S.m c - S'.m c := fun c h => if_pos h
 cases hε : S.ε b
 ·simp only [Bool.false_eq_true, if_false] at hI ⊢
  rcases Nat.lt_or_gt_of_ne w2 with hlt | hgt
  ·rw [s1 b ⟨ht, hε, hlt⟩] at hI ⊢
   rw [s0 (S.τ b) (fun h => by have := h.2.2; rw [w3] at this; omega)]
   omega
  ·rw [s0 b (fun h => by have := h.2.2; omega)] at hI ⊢
   rw [s1 (S.τ b) ⟨w4, by rw [w6, hε], by rw [w3]; exact hgt⟩]
   omega
 ·simp only [if_true] at hI ⊢
  rw [s0 b (fun h => by rw [hε] at h; exact absurd h.2.1 (by simp))] at hI ⊢
  rw [s0 (S.τ b) (fun h => by rw [w6, hε] at h; exact absurd h.2.1 (by simp))]
  omega
theorem CS.mono {n : ℕ} (S' S : CS n) (hW : S.WF) (hW' : S'.WF) (hA : S'.AG S) :
  (S'.sys.Conn → S.sys.Conn) ∧
  (S'.sys.Conn → (∃ b, b < S.B ∧ S.tm b = false ∧ S'.m b < S.m b) → S.sys.Sol) := by
 have hsh : ∀ b, b < S.B → S'.sh S b + S'.m b ≤ S.m b := by
  intro b hb
  obtain ⟨a1, a2, a3⟩ := hA.2 b hb
  unfold CS.sh
  cases ht : S.tm b
  ·have := (a2 ht).2.2; split_ifs <;> omega
  ·have := (a3 ht).1; simp; omega
 have hp := Sys.pull_all S.sys S'.sys
  (fun p => p.1 < S.B ∧ S'.sh S p.1 ≤ p.2 ∧ p.2 < S'.sh S p.1 + S'.m p.1)
  (fun p => (p.1, p.2 - S'.sh S p.1)) (fun p => (p.1, p.2 + S'.sh S p.1)) ?_ ?_ ?_ ?_ ?_
 ·refine ⟨hp.1, fun hC hex => hp.2.1 hC ?_⟩
  obtain ⟨b, hb, ht, hlt⟩ := hex
  by_cases h0 : S'.sh S b = 0
  ·exact ⟨(b, S'.m b), ⟨hb, hlt⟩, fun h => by simp only [h0] at h; omega⟩
  ·have := hsh b hb
   exact ⟨(b, 0), ⟨hb, by show 0 < S.m b; omega⟩, fun h => by simp only at h; omega⟩
 ·rintro ⟨b, j⟩ ⟨hb, h1, h2⟩
  simp only at hb h1 h2
  have := hsh b hb
  refine ⟨⟨hb, by simp only; omega⟩, ⟨hA.1 ▸ hb, by simp only; omega⟩, ?_⟩
  simp only [Prod.mk.injEq, true_and]; omega
 ·rintro ⟨b, j⟩ ⟨hb, hj⟩
  simp only at hb hj
  refine ⟨⟨hA.1 ▸ hb, by simp only; omega, by simp only; omega⟩, ?_⟩
  simp only [Prod.mk.injEq, true_and]; omega
 ·rintro ⟨b, j⟩ ⟨b', j'⟩ ⟨hb, h1, h2⟩ ⟨hb', h1', h2'⟩ hl
  simp only [CS.sys] at h1 h2 h1' h2' hl ⊢
  rcases hl with hl | ⟨rfl, hl⟩
  ·exact Or.inl hl
  ·exact Or.inr ⟨rfl, by omega⟩
 ·rintro ⟨b, j⟩ q ⟨hb, hj⟩ ⟨ht, rfl⟩
  simp only at hb hj ht
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW b hb ht
  obtain ⟨a1, a2, -⟩ := hA.2 b hb
  obtain ⟨a3, a4, a5⟩ := a2 ht
  refine ⟨?_, ?_⟩
  ·rintro ⟨-, hI⟩
   obtain ⟨m1, m2, m3⟩ := CS.mono_aux S' S hW hW' hA b j hb ht hj hI
   refine ⟨⟨w1, m1, m2⟩, a1.trans ht, ?_⟩
   simp only [a3, a4, m3]
  ·rintro hnI ⟨-, hI⟩
   apply hnI
   have hj2 : (if S.ε b then j else S.m b - 1 - j) < S.m (S.τ b) := by rw [w5]; split_ifs <;> omega
   obtain ⟨m1, m2, -⟩ := CS.mono_aux S' S hW hW' hA _ _ w1 w4 hj2 hI
   have e : (if S.ε (S.τ b) then (if S.ε b then j else S.m b - 1 - j)
     else S.m (S.τ b) - 1 - (if S.ε b then j else S.m b - 1 - j)) = j := by
    rw [w6, w5]; split_ifs <;> omega
   rw [w3, e] at m1 m2
   exact ⟨hb, m1, m2⟩
 ·rintro ⟨b, j⟩ ⟨hb, hj⟩ ht
  simp only [CS.sys] at hb hj ht ⊢
  obtain ⟨a1, -, a3⟩ := hA.2 b hb
  obtain ⟨a4, a5⟩ := a3 ht
  have h0 : S'.sh S b = 0 := by simp [CS.sh, ht]
  refine ⟨⟨hb, by omega, by omega⟩, a1.trans ht, ?_⟩
  rw [h0]; exact (a5 j hj).symm
def cl (K x : ℕ) : Fin (K+1) := ⟨min x K, by omega⟩
theorem Q4w {K x y : ℕ} (h : cl K x = cl K y) (hx : x ≤ K) (hy : y ≤ K) : x = y := by
 have := congrArg Fin.val h; simp only [cl] at this; omega
def CS.key {n : ℕ} (K T : ℕ) (S : CS n) :
    Fin (K+1) × (Fin K → Bool × Fin (K+1) × Bool × Fin (T+1) × (Fin T → Fin n)) :=
  (cl K S.B, fun b => (S.tm b, cl K (S.τ b), S.ε b, cl T (if S.tm b then S.m b else 0), fun j => S.tc b j))
def CS.Bd {n : ℕ} (K T : ℕ) (S : CS n) : Prop :=
  S.WF ∧ S.B ≤ K ∧ ∀ b, b < S.B → S.tm b = true → S.m b ≤ T
theorem CS.key_AG {n : ℕ} (K T : ℕ) (S' S : CS n) (hB' : S'.Bd K T) (hB : S.Bd K T)
  (hk : S'.key K T = S.key K T) (hm : ∀ b, b < S.B → S.tm b = false → S'.m b ≤ S.m b) : S'.AG S := by
 obtain ⟨k1, k2⟩ := Prod.mk.inj hk
 have hBB : S'.B = S.B := Q4w k1 hB'.2.1 hB.2.1
 refine ⟨hBB, fun b hb => ?_⟩
 have hbK : b < K := lt_of_lt_of_le hb hB.2.1
 have k3 := congrFun k2 ⟨b, hbK⟩
 simp only [Prod.mk.injEq] at k3
 obtain ⟨e1, e2, e3, e4, e5⟩ := k3
 refine ⟨e1, fun ht => ⟨?_, e3, hm b hb ht⟩, fun ht => ?_⟩
 ·exact Q4w e2 (le_trans (le_of_lt (hB'.1 b (hBB ▸ hb) (e1.trans ht)).1) hB'.2.1)
   (le_trans (le_of_lt (hB.1 b hb ht).1) hB.2.1)
 ·rw [e1, ht] at e4
  simp only [if_true] at e4
  have hmm := Q4w e4 (hB'.2.2 b (hBB ▸ hb) (e1.trans ht)) (hB.2.2 b hb ht)
  exact ⟨hmm, fun j hj => congrFun e5 ⟨j, lt_of_lt_of_le hj (hB.2.2 b hb ht)⟩⟩
theorem CS.fin (n K T : ℕ) : ∃ F, ∀ S : CS n, S.Bd K T →
  (∀ b, b < S.B → S.tm b = false → F < S.m b) → (∃ b, b < S.B ∧ S.tm b = false) →
  S.sys.Conn → S.sys.Sol := by
 classical
 let G : (Fin (K+1) × (Fin K → Bool × Fin (K+1) × Bool × Fin (T+1) × (Fin T → Fin n))) → ℕ := fun k =>
  if h : ∃ S' : CS n, S'.Bd K T ∧ S'.key K T = k ∧ S'.sys.Conn then
   (Finset.range K).sup (Classical.choose h).m else 0
 refine ⟨Finset.univ.sup G, ?_⟩
 rintro S hB hbig ⟨b0, hb0, ht0⟩ hC
 have h : ∃ S' : CS n, S'.Bd K T ∧ S'.key K T = S.key K T ∧ S'.sys.Conn := ⟨S, hB, rfl, hC⟩
 obtain ⟨hB', hk', hC'⟩ := Classical.choose_spec h
 have hG : G (S.key K T) = (Finset.range K).sup (Classical.choose h).m := dif_pos h
 have hle : ∀ b, b < S.B → (Classical.choose h).m b ≤ Finset.univ.sup G := by
  intro b hb
  have h1 : (Classical.choose h).m b ≤ (Finset.range K).sup (Classical.choose h).m :=
   Finset.le_sup (f := (Classical.choose h).m) (Finset.mem_range.2 (lt_of_lt_of_le hb hB.2.1))
  have h2 : G (S.key K T) ≤ Finset.univ.sup G := Finset.le_sup (Finset.mem_univ _)
  omega
 have hA := CS.key_AG K T _ S hB' hB hk' (fun b hb ht => le_of_lt (lt_of_le_of_lt (hle b hb) (hbig b hb ht)))
 exact (CS.mono _ S hB.1 hB'.1 hA).2 hC' ⟨b0, hb0, ht0, lt_of_le_of_lt (hle b0 hb0) (hbig b0 hb0 ht0)⟩
def CS.cut {n : ℕ} (S : CS n) (b0 : ℕ) (c : ℕ × ℕ → Fin n) : CS n :=
  { S with tm := fun b => S.tm b || decide (b = b0) || decide (b = S.τ b0),
           tc := fun b j => if S.tm b then S.tc b j else c (b, j) }
def CS.nb {n : ℕ} (S : CS n) : ℕ := ((Finset.range S.B).filter (fun b => S.tm b = false)).card
theorem CS.cut_tm {n : ℕ} (S : CS n) (b0 : ℕ) (c : ℕ × ℕ → Fin n) (b : ℕ) :
  (S.cut b0 c).tm b = false ↔ S.tm b = false ∧ b ≠ b0 ∧ b ≠ S.τ b0 := by
 simp only [CS.cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, and_assoc]
theorem CS.cut_WF {n : ℕ} (S : CS n) (hW : S.WF) (b0 : ℕ) (c : ℕ × ℕ → Fin n) (hb0 : b0 < S.B)
  (ht0 : S.tm b0 = false) : (S.cut b0 c).WF := by
 intro b hb ht
 obtain ⟨ht, h1, h2⟩ := (S.cut_tm b0 c b).1 ht
 obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW b hb ht
 obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hW b0 hb0 ht0
 refine ⟨w1, w2, w3, (S.cut_tm b0 c _).2 ⟨w4, ?_, ?_⟩, w5, w6⟩
 ·intro e; apply h2; rw [← e]; exact w3.symm
 ·intro e; apply h1; rw [← w3, ← z3]; exact congrArg S.τ e
theorem CS.cut_nb {n : ℕ} (S : CS n) (b0 : ℕ) (c : ℕ × ℕ → Fin n) (hb0 : b0 < S.B)
  (ht0 : S.tm b0 = false) : (S.cut b0 c).nb < S.nb := by
 apply Finset.card_lt_card
 rw [Finset.ssubset_iff_of_subset]
 ·refine ⟨b0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hb0, ht0⟩, fun h => ?_⟩
  exact ((S.cut_tm b0 c b0).1 (Finset.mem_filter.1 h).2).2.1 rfl
 ·intro b hb
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨h1, ((S.cut_tm b0 c b).1 h2).1⟩
theorem CS.cut_conn {n : ℕ} (S : CS n) (b0 : ℕ) (x0 : Fin n) (col : ℕ × ℕ → Option (Fin n))
  (par : ℕ × ℕ → ℕ × ℕ) (hC : S.sys.CP col par) (hall : ∀ p, S.sys.dom p → col p ≠ none) :
  (S.cut b0 (fun p => (col p).getD x0)).sys.CP col par := by
 refine ⟨hC.1, hC.2.1, fun p q hp hch => hC.2.2.1 p q hp ⟨((S.cut_tm _ _ _).1 hch.1).1, hch.2⟩,
  fun p hp ht => ?_⟩
 show col p = some (if S.tm p.1 then S.tc p.1 p.2 else (col p).getD x0)
 cases h : S.tm p.1
 ·have := hall p hp
  cases hc : col p
  ·exact absurd hc this
  ·simp
 ·rw [if_pos rfl]; exact hC.2.2.2 p hp h
theorem CS.cut_sol {n : ℕ} (S : CS n) (hW : S.WF) (b0 : ℕ) (hb0 : b0 < S.B) (ht0 : S.tm b0 = false)
  (x0 : Fin n) (col0 : ℕ × ℕ → Option (Fin n)) (par0 : ℕ × ℕ → ℕ × ℕ) (hC0 : S.sys.CP col0 par0)
  (hS : (S.cut b0 (fun p => (col0 p).getD x0)).sys.Sol) : S.sys.Sol := by
 obtain ⟨col, par, hC, p, hp, hn⟩ := hS
 have hterm : ∀ p : ℕ × ℕ, S.sys.dom p → S.tm p.1 = false → (p.1 = b0 ∨ p.1 = S.τ b0) →
   col p = some ((col0 p).getD x0) := by
  intro p hp ht h
  have h1 : (S.cut b0 (fun p => (col0 p).getD x0)).tm p.1 = true := by
   by_contra h2
   have := (S.cut_tm b0 _ p.1).1 (by simpa using h2)
   tauto
  have := hC.2.2.2 p hp h1
  simpa [CS.cut, CS.sys, ht] using this
 refine ⟨col, par, ⟨hC.1, hC.2.1, fun p q hp hch => ?_, fun p hp ht => ?_⟩, p, hp, hn⟩
 ·obtain ⟨ht, hq⟩ := hch
  by_cases h : p.1 = b0 ∨ p.1 = S.τ b0
  ·obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hW p.1 hp.1 ht
   obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hW b0 hb0 ht0
   have hdq : S.sys.dom q := by
    rw [hq]; refine ⟨w1, ?_⟩
    show (if S.ε p.1 then p.2 else S.m p.1 - 1 - p.2) < S.m (S.τ p.1)
    have := hp.2
    rw [w5]; split_ifs <;> omega
   have hq1 : q.1 = S.τ p.1 := by rw [hq]
   have h' : q.1 = b0 ∨ q.1 = S.τ b0 := by
    rcases h with h | h
    ·right; rw [hq1, h]
    ·left; rw [hq1, h, z3]
   rw [hterm p hp ht h, hterm q hdq (by rw [hq1]; exact w4) h', hC0.2.2.1 p q hp ⟨ht, hq⟩]
  ·exact hC.2.2.1 p q hp ⟨(S.cut_tm _ _ _).2 ⟨ht, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩, hq⟩
 ·have h1 : (S.cut b0 (fun p => (col0 p).getD x0)).tm p.1 = true := by
   show (S.tm p.1 || decide (p.1 = b0) || decide (p.1 = S.τ b0)) = true
   have : S.tm p.1 = true := ht
   rw [this]; rfl
  have := hC.2.2.2 p hp h1
  have ht' : S.tm p.1 = true := ht
  simpa [CS.cut, CS.sys, ht'] using this
theorem CS.ind (n K : ℕ) : ∀ k T, ∃ W, ∀ S : CS n, S.Bd K T → S.nb ≤ k →
  (∃ b, b < S.B ∧ W < S.m b) → S.sys.Conn → S.sys.Sol := by
 intro k
 induction k with
 | zero =>
  intro T
  refine ⟨T, ?_⟩
  rintro S hB hk ⟨b, hb, hm⟩ -
  exfalso
  cases ht : S.tm b
  ·have : b ∈ (Finset.range S.B).filter (fun b => S.tm b = false) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, ht⟩
   have := Finset.card_pos.2 ⟨b, this⟩
   unfold CS.nb at hk; omega
  ·have := hB.2.2 b hb ht; omega
 | succ k ih =>
  intro T
  obtain ⟨F, hF⟩ := CS.fin n K T
  obtain ⟨W', hW'⟩ := ih (max T F)
  refine ⟨max T (max F W'), ?_⟩
  rintro S hB hk ⟨b1, hb1, hm1⟩ hC
  by_contra hS
  obtain ⟨col0, par0, hC0⟩ := hC
  have hall : ∀ p, S.sys.dom p → col0 p ≠ none := fun p hp hn => hS ⟨col0, par0, hC0, p, hp, hn⟩
  have ht1 : S.tm b1 = false := by
   cases h : S.tm b1
   ·rfl
   ·have := hB.2.2 b1 hb1 h; omega
  by_cases hbig : ∀ b, b < S.B → S.tm b = false → F < S.m b
  ·exact hS (hF S hB hbig ⟨b1, hb1, ht1⟩ ⟨col0, par0, hC0⟩)
  ·push Not at hbig
   obtain ⟨b0, hb0, ht0, hm0⟩ := hbig
   have hd1 : S.sys.dom (b1, 0) := ⟨hb1, by show 0 < S.m b1; omega⟩
   obtain ⟨x0, hx0⟩ := Option.ne_none_iff_exists'.1 (hall _ hd1)
   apply hS
   apply CS.cut_sol S hB.1 b0 hb0 ht0 x0 col0 par0 hC0
   refine hW' (S.cut b0 _) ⟨CS.cut_WF S hB.1 b0 _ hb0 ht0, hB.2.1, fun b hb ht => ?_⟩ ?_
    ⟨b1, hb1, by show W' < S.m b1; omega⟩ ⟨col0, par0, CS.cut_conn S b0 x0 col0 par0 hC0 hall⟩
   ·show S.m b ≤ max T F
    cases h : S.tm b
    ·have h2 : ¬ (S.tm b = false ∧ b ≠ b0 ∧ b ≠ S.τ b0) := fun h3 => by
      have := (S.cut_tm b0 (fun p => (col0 p).getD x0) b).2 h3; rw [ht] at this; exact absurd this (by simp)
     have : b = b0 ∨ b = S.τ b0 := by tauto
     rcases this with e | e
     ·rw [e]; omega
     ·rw [e, (hB.1 b0 hb0 ht0).2.2.2.2.1]; omega
    ·have := hB.2.2 b hb h; omega
   ·have := CS.cut_nb S b0 (fun p => (col0 p).getD x0) hb0 ht0; omega
def bi (a : ℕ → Bool) (p : ℕ) : ℕ := Nat.count (fun i => a i = true) p
def bs (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p+1 => if a p then p+1 else bs a p
noncomputable def st (a : ℕ → Bool) (k : ℕ) : ℕ := sInf {p | k ≤ bi a p}
theorem Q07 (a : ℕ → Bool) (p : ℕ) : bi a (p+1) = bi a p + if a p = true then 1 else 0 := by
 simp only [bi, Nat.count_succ]
theorem Q0s (a : ℕ → Bool) {p q : ℕ} (h : p ≤ q) : bi a p ≤ bi a q := Nat.count_monotone _ h
theorem Q5w (a : ℕ → Bool) (p : ℕ) : bs a p ≤ p := by
 induction p with
 | zero => exact le_rfl
 | succ p ih => simp only [bs]; split_ifs <;> omega
theorem Q46 (a : ℕ → Bool) (p : ℕ) : bs a p = 0 ∨ (1 ≤ bs a p ∧ a (bs a p - 1) = true) := by
 induction p with
 | zero => left; rfl
 | succ p ih =>
  simp only [bs]; split_ifs with h
  ·right; exact ⟨by omega, by simpa using h⟩
  ·exact ih
theorem Q6q (a : ℕ → Bool) (p : ℕ) : ∀ j, bs a p ≤ j → j < p → a j = false := by
 induction p with
 | zero => intro j _ h; omega
 | succ p ih =>
  intro j h1 h2; simp only [bs] at h1; split_ifs at h1 with h
  ·omega
  ·rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
   ·exact ih j h1 h3
   ·simpa using h
theorem Q6l (a : ℕ → Bool) (p : ℕ) : bi a (bs a p) = bi a p := by
 induction p with
 | zero => rfl
 | succ p ih =>
  simp only [bs]; split_ifs with h
  ·rfl
  ·rw [ih, Q07, if_neg h]; rfl
theorem Q6y (a : ℕ → Bool) (s p : ℕ) (hs : s = 0 ∨ (1 ≤ s ∧ a (s-1) = true)) (hsp : s ≤ p)
  (hg : ∀ j, s ≤ j → j < p → a j = false) : bs a p = s := by
 induction p with
 | zero => simp only [bs]; omega
 | succ p ih =>
  simp only [bs]
  rcases Nat.eq_or_lt_of_le hsp with e | hlt
  ·rcases hs with h | ⟨h1, h2⟩
   ·omega
   ·rw [e] at h2; simp only [Nat.add_sub_cancel] at h2; rw [if_pos h2]; exact e.symm
  ·have := hg p (by omega) (by omega)
   rw [if_neg (by simp [this])]; exact ih (by omega) (fun j h1 h2 => hg j h1 (by omega))
theorem Q0w (a : ℕ → Bool) {k N : ℕ} (h : k ≤ bi a N) : k ≤ bi a (st a k) ∧ st a k ≤ N :=
 ⟨Nat.sInf_mem (s := {p | k ≤ bi a p}) ⟨N, h⟩, Nat.sInf_le (s := {p | k ≤ bi a p}) h⟩
theorem Q69 (a : ℕ → Bool) {k p : ℕ} (h : p < st a k) : bi a p < k := by
 by_contra h2; exact Nat.notMem_of_lt_sInf h (not_lt.1 h2)
theorem Q6m (a : ℕ → Bool) {k N : ℕ} (h : k ≤ bi a N) : bi a (st a k) = k := by
 obtain ⟨h1, _⟩ := Q0w a h
 rcases Nat.eq_zero_or_pos (st a k) with e | e
 ·rw [e] at h1 ⊢; have : bi a 0 = 0 := rfl; omega
 ·have h2 := Q69 a (show st a k - 1 < st a k by omega)
  have h3 := Q07 a (st a k - 1)
  rw [show st a k - 1 + 1 = st a k by omega] at h3
  split_ifs at h3 <;> omega
theorem Q3n (a : ℕ → Bool) (p : ℕ) : st a (bi a p) = bs a p := by
 have h1 : st a (bi a p) ≤ bs a p :=
  Nat.sInf_le (s := {q | bi a p ≤ bi a q}) (le_of_eq (Q6l a p).symm)
 by_contra hne
 rcases Q46 a p with h | ⟨h2, h3⟩
 ·omega
 ·have h4 := Q07 a (bs a p - 1)
  rw [show bs a p - 1 + 1 = bs a p by omega, if_pos h3, Q6l] at h4
  have h5 := Q0s a (show st a (bi a p) ≤ bs a p - 1 by omega)
  have h6 := (Q0w a (le_refl (bi a p))).1
  omega
theorem blk (a : ℕ → Bool) {k N : ℕ} (hk : k < bi a N) :
  st a k < st a (k+1) ∧ st a (k+1) ≤ N ∧
  (∀ p, st a k ≤ p → p < st a (k+1) → bi a p = k ∧ bs a p = st a k) ∧
  (∀ j, st a k ≤ j → j + 1 < st a (k+1) → a j = false) ∧
  a (st a (k+1) - 1) = true ∧
  (st a k = 0 ∨ (1 ≤ st a k ∧ a (st a k - 1) = true)) := by
 have e1 := Q6m a (le_of_lt hk)
 have e2 := Q6m a (show k+1 ≤ bi a N from hk)
 have hlt : st a k < st a (k+1) := by
  by_contra h; have := Q0s a (not_lt.1 h); omega
 have hint : ∀ p, st a k ≤ p → p < st a (k+1) → bi a p = k ∧ bs a p = st a k := by
  intro p h1 h2
  have h3 := Q0s a h1
  have h4 := Q69 a h2
  have h5 : bi a p = k := by omega
  exact ⟨h5, by rw [← Q3n, h5]⟩
 refine ⟨hlt, (Q0w a (show k+1 ≤ bi a N from hk)).2, hint, ?_, ?_, ?_⟩
 ·intro j h1 h2
  have h3 := Q07 a j
  have h4 := (hint j h1 (by omega)).1
  have h5 := (hint (j+1) (by omega) h2).1
  cases h : a j
  ·rfl
  ·rw [if_pos h] at h3; omega
 ·have h3 := Q07 a (st a (k+1) - 1)
  rw [show st a (k+1) - 1 + 1 = st a (k+1) by omega] at h3
  have h4 := (hint (st a (k+1) - 1) (by omega) (by omega)).1
  cases h : a (st a (k+1) - 1)
  ·rw [if_neg (by simp [h])] at h3; omega
  ·rfl
 ·have := Q46 a (st a k); rwa [(hint (st a k) le_rfl hlt).2] at this
theorem Q45 (a : ℕ → Bool) (s m : ℕ) (hs : s = 0 ∨ (1 ≤ s ∧ a (s-1) = true)) (hm : 1 ≤ m)
  (hg : ∀ j, j + 1 < m → a (s + j) = false) (he : a (s + m - 1) = true) :
  (∀ j, j < m → bi a (s + j) = bi a s ∧ bs a (s + j) = s) ∧ st a (bi a s) = s ∧
   st a (bi a s + 1) = s + m := by
 have h1 : ∀ j, j < m → bi a (s + j) = bi a s := by
  intro j; induction j with
  | zero => intro _; rfl
  | succ j ih => intro hj; rw [← Nat.add_assoc, Q07, hg j hj, ih (by omega)]; simp
 have h2 : ∀ j, j < m → bs a (s + j) = s := fun j hj =>
  Q6y a s (s + j) hs (by omega) (fun i hi1 hi2 => by
   have := hg (i - s) (by omega); rwa [show s + (i - s) = i by omega] at this)
 have h3 : st a (bi a s) = s := by rw [Q3n]; exact h2 0 (by omega)
 refine ⟨fun j hj => ⟨h1 j hj, h2 j hj⟩, h3, ?_⟩
 have h4 : bi a (s + m) = bi a s + 1 := by
  have := Q07 a (s + m - 1)
  rw [show s + m - 1 + 1 = s + m by omega, if_pos he, show s + m - 1 = s + (m - 1) by omega,
   h1 (m-1) (by omega)] at this
  exact this
 have h5 : st a (bi a s + 1) ≤ s + m :=
  Nat.sInf_le (s := {q | bi a s + 1 ≤ bi a q}) (le_of_eq h4.symm)
 by_contra hne
 have h6 := (Q0w a (le_of_eq h4.symm)).1
 have h7 := Q0s a (show st a (bi a s + 1) ≤ s + (m - 1) by omega)
 rw [h1 (m-1) (by omega)] at h7
 omega
structure EX (N : ℕ) (mate : ℕ → ℕ) (a : ℕ → Bool) : Prop where
  inv : ∀ p, p < N → mate p < N ∧ mate (mate p) = p
  last : ∀ p, p + 1 = N → a p = true
  sm : ∀ p, p + 1 < N → a p = false → mate p ≠ p ∧ mate (p+1) ≠ p+1 ∧ mate p ≠ p+1 ∧
     ((mate (p+1) = mate p + 1 ∧ a (mate p) = false) ∨ (mate p = mate (p+1) + 1 ∧ a (mate (p+1)) = false))
theorem EX.bi_lt {N : ℕ} {mate : ℕ → ℕ} {a : ℕ → Bool} (H : EX N mate a) {p : ℕ} (hp : p < N) :
    bi a p < bi a N := by
  have h1 := Q0s a (show p ≤ N-1 by omega)
  have h2 := Q07 a (N-1)
  rw [show N-1+1 = N by omega, if_pos (H.last (N-1) (by omega))] at h2; omega
theorem EX.run {N : ℕ} {mate : ℕ → ℕ} {a : ℕ → Bool} (H : EX N mate a) (p : ℕ) :
    ∀ i, p + i < N → (∀ j, j < i → a (p+j) = false) →
   ((∀ j, j ≤ i → mate (p+j) = mate p + j) ∧ (∀ j, j < i → a (mate p + j) = false)) ∨
   ((∀ j, j ≤ i → mate (p+j) + j = mate p) ∧ (∀ j, j < i → a (mate p - j - 1) = false)) := by
  intro i
  induction i with
  | zero =>
    intro _ _; left
    exact ⟨fun j hj => by obtain rfl : j = 0 := by omega
                          rfl, fun j hj => by omega⟩
  | succ i ih =>
    intro hN hg
    obtain ⟨-, -, -, adj⟩ := H.sm (p+i) (by omega) (hg i (by omega))
    have hprev : 1 ≤ i → mate (p + i + 1) ≠ mate (p + (i - 1)) := by
      intro hi e
      have h1 := (H.inv (p+i+1) (by omega)).2
      have h2 := (H.inv (p+(i-1)) (by omega)).2
      rw [e, h2] at h1; omega
    rcases ih (by omega) (fun j hj => hg j (by omega)) with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
      rcases adj with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · left
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with h | rfl
        · exact t1 j (by omega)
        · have := t1 i le_rfl; rw [← Nat.add_assoc, c1, this]; omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h | rfl
        · exact t2 j h
        · rw [← t1 j le_rfl]; exact c2
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · right
        simp only [Nat.add_zero] at c1 c2
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl
          · rfl
          · omega
        · obtain rfl : j = 0 := by omega
          rw [c1]; simpa using c2
      · exfalso; apply hprev hi
        have h1 := t1 i le_rfl; have h2 := t1 (i-1) (by omega); omega
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · left
        simp only [Nat.add_zero] at c1 c2
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl
          · rfl
          · omega
        · obtain rfl : j = 0 := by omega
          simpa using c2
      · exfalso; apply hprev hi
        have h1 := t1 i le_rfl; have h2 := t1 (i-1) (by omega); omega
    · right
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with h | rfl
        · exact t1 j (by omega)
        · have := t1 i le_rfl; show mate (p + i + 1) + (i + 1) = mate p; omega
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h | rfl
        · exact t2 j h
        · have h1 := t1 j le_rfl
          have : mate p - j - 1 = mate (p + j + 1) := by omega
          rw [this]; exact c2
theorem EX.pz {N : ℕ} {mate : ℕ → ℕ} {a : ℕ → Bool} (H : EX N mate a) {s m : ℕ} (hm2 : 2 ≤ m)
  (hN : s + m ≤ N) (hg : ∀ j, s ≤ j → j + 1 < s + m → a j = false)
  (P1 : ∀ j, j < m → mate (s + j) + j = mate s) (h0 : s + (m - 1) = mate s) : False := by
 by_cases hpar : 2 * ((m - 1) / 2) + 1 = m
 ·have h1 := P1 ((m-1)/2) (by omega)
  have h2 := (H.sm (s + ((m-1)/2 - 1)) (by omega) (hg _ (by omega) (by omega))).2.1
  rw [show s + ((m-1)/2 - 1) + 1 = s + (m-1)/2 by omega] at h2; omega
 ·have h1 := P1 ((m-1)/2) (by omega)
  have h2 := (H.sm (s + (m-1)/2) (by omega) (hg _ (by omega) (by omega))).2.2.1
  omega
set_option maxHeartbeats 1000000 in
theorem EX.blk_main {N : ℕ} {mate : ℕ → ℕ} {a : ℕ → Bool} (H : EX N mate a) (k : ℕ) (hk : k < bi a N)
    (hm : mate (st a k) ≠ st a k) :
    ∃ k' e, k' < bi a N ∧ k' ≠ k ∧ st a (k'+1) - st a k' = st a (k+1) - st a k ∧
      bi a (mate (st a k)) = k' ∧ bi a (mate (st a k')) = k ∧ mate (st a k') ≠ st a k' ∧
      (bs a (mate (st a k)) = mate (st a k) ↔ e = true) ∧
      (bs a (mate (st a k')) = mate (st a k') ↔ e = true) ∧
      ∀ j, j < st a (k+1) - st a k →
        mate (st a k + j) = st a k' + (if e = true then j else st a (k+1) - st a k - 1 - j) := by
  obtain ⟨hlt, hN, hint, hgap, hend, F1⟩ := blk a hk
  obtain ⟨m, hm1, hmm⟩ : ∃ m, 1 ≤ m ∧ st a (k+1) = st a k + m := ⟨st a (k+1) - st a k, by omega, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, st a k = s := ⟨_, rfl⟩
  rw [hmm, hs] at hint hgap hend hN
  rw [hs] at hm F1
  rw [hmm, hs, show s + m - s = m by omega]
  clear hlt
  obtain ⟨hs'N, hms'⟩ := H.inv s (by omega)
  have F0 := hint s le_rfl (by omega)
  have hrun := H.run s (m-1) (by omega) (fun j hj => hgap (s+j) (by omega) (by omega))
  have htp : ((∀ j, j < m → mate (s+j) = mate s + j) ∧ (∀ j, j + 1 < m → a (mate s + j) = false)) ∨
      (2 ≤ m ∧ (∀ j, j < m → mate (s+j) + j = mate s) ∧ (∀ j, j + 1 < m → a (mate s - j - 1) = false)) := by
    rcases hrun with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · exact Or.inl ⟨fun j hj => t1 j (by omega), fun j hj => t2 j (by omega)⟩
    · by_cases h2 : 2 ≤ m
      · exact Or.inr ⟨h2, fun j hj => t1 j (by omega), fun j hj => t2 j (by omega)⟩
      · exact Or.inl ⟨fun j hj => by obtain rfl : j = 0 := by omega
                                     rfl, fun j hj => by omega⟩
  rcases htp with ⟨T1, T2⟩ | ⟨hm2, P1, P2⟩
  ·
    have A1 : mate s = 0 ∨ (1 ≤ mate s ∧ a (mate s - 1) = true) := by
      rcases Nat.eq_zero_or_pos (mate s) with h | h
      · exact Or.inl h
      · right; refine ⟨h, ?_⟩
        by_contra hc
        have hf : a (mate s - 1) = false := by simpa using hc
        obtain ⟨-, -, -, adj⟩ := H.sm (mate s - 1) (by omega) hf
        rw [show mate s - 1 + 1 = mate s by omega, hms'] at adj
        have hinv := (H.inv (mate s - 1) (by omega)).2
        rcases adj with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · rcases F1 with h1 | ⟨h1, h2⟩
          · omega
          · rw [show mate (mate s - 1) = s - 1 by omega] at c2; rw [c2] at h2; exact absurd h2 (by simp)
        · have h2m : 2 ≤ m := by
            by_contra h3
            obtain rfl : m = 1 := by omega
            rw [show s + 1 - 1 = s by omega, c2] at hend; exact absurd hend (by simp)
          have := T1 1 (by omega); rw [← c1, hinv] at this; omega
    have hlastN : mate s + (m - 1) < N := by
      have := T1 (m-1) (by omega); rw [← this]; exact (H.inv _ (by omega)).1
    have hinvE := (H.inv (s + (m-1)) (by omega)).2
    rw [T1 (m-1) (by omega)] at hinvE
    have A2 : a (mate s + m - 1) = true := by
      by_contra hc
      have hf : a (mate s + (m - 1)) = false := by
        rw [show mate s + (m-1) = mate s + m - 1 by omega]; simpa using hc
      by_cases hl : mate s + (m - 1) + 1 = N
      · rw [H.last _ hl] at hf; exact absurd hf (by simp)
      · obtain ⟨-, -, -, adj⟩ := H.sm (mate s + (m - 1)) (by omega) hf
        rw [hinvE] at adj
        rcases adj with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · rw [show s + (m - 1) = s + m - 1 by omega, hend] at c2; exact absurd c2 (by simp)
        · have hinv := (H.inv (mate s + (m - 1) + 1) (by omega)).2
          by_cases h2m : 2 ≤ m
          · have := T1 (m-2) (by omega)
            rw [show s + (m - 2) = mate (mate s + (m - 1) + 1) by omega, hinv] at this; omega
          · rcases F1 with h1 | ⟨h1, h2⟩
            · omega
            · rw [show mate (mate s + (m - 1) + 1) = s - 1 by omega] at c2
              rw [c2] at h2; exact absurd h2 (by simp)
    obtain ⟨C1, C2, C3⟩ := Q45 a (mate s) m A1 hm1 T2 A2
    refine ⟨bi a (mate s), true, H.bi_lt hs'N, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; rw [e, hs] at C2; exact hm C2.symm
    · rw [C2, C3]; omega
    · rw [C2, hms']; exact F0.1
    · rw [C2, hms']; exact fun e => hm e.symm
    · simpa using (C1 0 hm1).2
    · rw [C2, hms']; simpa using F0.2
    · intro j hj; rw [C2, if_pos rfl]; exact T1 j hj
  ·
    have hE := P1 (m-1) (by omega)
    have hinvE := (H.inv (s + (m-1)) (by omega)).2
    have hEN := (H.inv (s + (m-1)) (by omega)).1
    have B1 : a (mate s - (m - 1) + m - 1) = true := by
      rw [show mate s - (m - 1) + m - 1 = mate s by omega]
      by_contra hc
      have hf : a (mate s) = false := by simpa using hc
      by_cases hl : mate s + 1 = N
      · rw [H.last _ hl] at hf; exact absurd hf (by simp)
      · obtain ⟨-, -, -, adj⟩ := H.sm (mate s) (by omega) hf
        rw [hms'] at adj
        have hinv := (H.inv (mate s + 1) (by omega)).2
        rcases adj with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have := P1 1 (by omega); rw [← c1, hinv] at this; omega
        · rcases F1 with h1 | ⟨h1, h2⟩
          · omega
          · rw [show mate (mate s + 1) = s - 1 by omega] at c2
            rw [c2] at h2; exact absurd h2 (by simp)
    have hs'e : mate s - (m - 1) = mate (s + (m - 1)) := by omega
    have B2 : mate s - (m - 1) = 0 ∨ (1 ≤ mate s - (m - 1) ∧ a (mate s - (m - 1) - 1) = true) := by
      rcases Nat.eq_zero_or_pos (mate s - (m - 1)) with h | h
      · exact Or.inl h
      · right; refine ⟨h, ?_⟩
        by_contra hc
        have hf : a (mate s - (m - 1) - 1) = false := by simpa using hc
        obtain ⟨-, -, -, adj⟩ := H.sm (mate s - (m - 1) - 1) (by omega) hf
        rw [show mate s - (m - 1) - 1 + 1 = mate (s + (m - 1)) by omega, hinvE] at adj
        have hinv := (H.inv (mate s - (m - 1) - 1) (by omega)).2
        rcases adj with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have := P1 (m-2) (by omega)
          rw [show s + (m - 2) = mate (mate s - (m - 1) - 1) by omega, hinv] at this; omega
        · rw [show s + (m - 1) = s + m - 1 by omega, hend] at c2; exact absurd c2 (by simp)
    have B3 : ∀ j, j + 1 < m → a (mate s - (m - 1) + j) = false := by
      intro j hj
      have := P2 (m - 2 - j) (by omega)
      rwa [show mate s - (m - 2 - j) - 1 = mate s - (m - 1) + j by omega] at this
    obtain ⟨C1, C2, C3⟩ := Q45 a (mate s - (m - 1)) m B2 hm1 B3 B1
    have hms : mate s = mate s - (m - 1) + (m - 1) := by omega
    have hbm : bi a (mate s) = bi a (mate s - (m - 1)) := by
      have := (C1 (m-1) (by omega)).1; rwa [← hms] at this
    clear B1 B2 B3 hE hEN F1
    generalize mate s - (m - 1) = q at *
    refine ⟨bi a q, false, H.bi_lt (by omega), ?_, ?_, hbm, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; rw [e, hs] at C2
      exact H.pz hm2 hN hgap P1 (by omega)
    · rw [C2, C3]; omega
    · rw [C2, hs'e, hinvE]; exact (hint (s + (m - 1)) (by omega) (by omega)).1
    · rw [C2, hs'e, hinvE]
      have hsm := (H.sm (s + (m - 2)) (by omega) (hgap _ (by omega) (by omega))).2.1
      rw [show s + (m - 2) + 1 = s + (m - 1) by omega] at hsm
      exact fun e => hsm e.symm
    · have := (C1 (m-1) (by omega)).2; rw [← hms] at this; rw [this]
      constructor
      · intro e; omega
      · intro e; cases e
    · rw [C2, hs'e, hinvE, (hint (s + (m - 1)) (by omega) (by omega)).2]
      constructor
      · intro e; omega
      · intro e; cases e
    · intro j hj; rw [C2, if_neg (by simp)]; have := P1 j hj; clear * - this hms hj; omega
noncomputable def exCS {n : ℕ} (N : ℕ) (mate : ℕ → ℕ) (a : ℕ → Bool) (tc0 : ℕ → Fin n) : CS n where
  B := bi a N
  m k := st a (k+1) - st a k
  tm k := decide (mate (st a k) = st a k)
  τ k := bi a (mate (st a k))
  ε k := decide (bs a (mate (st a k)) = mate (st a k))
  tc k j := tc0 (st a k + j)
def lsys {n : ℕ} (N : ℕ) (mate : ℕ → ℕ) (tc0 : ℕ → Fin n) : Sys n ℕ where
  dom p := p < N
  lt p q := p < q
  ch p q := mate p = q ∧ mate p ≠ p
  term p := mate p = p
  tc := tc0
section Ex
variable {n N : ℕ} {mate : ℕ → ℕ} {a : ℕ → Bool}
theorem EX.wf (H : EX N mate a) (tc0 : ℕ → Fin n) : (exCS N mate a tc0).WF := by
 intro k hk ht
 have hm : mate (st a k) ≠ st a k := by simpa [exCS] using ht
 obtain ⟨k', e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H.blk_main k hk hm
 simp only [exCS]
 rw [h4]
 refine ⟨h1, h2, h5, by simpa using h6, h3, ?_⟩
 simp only [decide_eq_decide]; rw [h7, h8]
theorem EX.phi (H : EX N mate a) {p : ℕ} (hp : p < N) :
  bi a p < bi a N ∧ p - bs a p < st a (bi a p + 1) - st a (bi a p) ∧ st a (bi a p) + (p - bs a p) = p := by
 have h1 := H.bi_lt hp
 have h2 := Q3n a p
 have h3 := Q5w a p
 have h4 : p < st a (bi a p + 1) := by
  by_contra h
  have := Q0s a (not_lt.1 h)
  have := (Q0w a (show bi a p + 1 ≤ bi a N from h1)).1
  omega
 exact ⟨h1, by omega, by omega⟩
theorem psi (a : ℕ → Bool) {k N j : ℕ} (hk : k < bi a N) (hj : j < st a (k+1) - st a k) :
  st a k + j < N ∧ bi a (st a k + j) = k ∧ bs a (st a k + j) = st a k := by
 obtain ⟨h1, h2, h3, -⟩ := blk a hk
 exact ⟨by omega, h3 _ (by omega) (by omega)⟩
theorem EX.tm1 (H : EX N mate a) {k : ℕ} (hk : k < bi a N) (ht : mate (st a k) = st a k) :
  st a (k+1) - st a k = 1 := by
 obtain ⟨h1, h2, h3, h4, h5, h6⟩ := blk a hk
 by_contra hne
 exact (H.sm (st a k) (by omega) (h4 _ le_rfl (by omega))).1 ht
theorem EX.chord (H : EX N mate a) (tc0 : ℕ → Fin n) {k j : ℕ} (hk : k < bi a N)
  (hj : j < st a (k+1) - st a k) (hm : mate (st a k) ≠ st a k) :
  (exCS N mate a tc0).tm k = false ∧
  (exCS N mate a tc0).sys.dom ((exCS N mate a tc0).τ k,
   if (exCS N mate a tc0).ε k then j else (exCS N mate a tc0).m k - 1 - j) ∧
  mate (st a k + j) = st a ((exCS N mate a tc0).τ k) +
   (if (exCS N mate a tc0).ε k then j else (exCS N mate a tc0).m k - 1 - j) ∧
  mate (st a k + j) ≠ st a k + j := by
 obtain ⟨k', e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H.blk_main k hk hm
 have hε : (exCS N mate a tc0).ε k = e := by
  show decide (bs a (mate (st a k)) = mate (st a k)) = e
  cases e
  ·simpa using h7
  ·simpa using h7
 have hτ : (exCS N mate a tc0).τ k = k' := h4
 have hmm : (exCS N mate a tc0).m k = st a (k+1) - st a k := rfl
 have hjj : (if e = true then j else st a (k+1) - st a k - 1 - j) < st a (k'+1) - st a k' := by
  rw [h3]; split_ifs <;> omega
 rw [hε, hτ, hmm]
 refine ⟨by simpa [exCS] using hm, ⟨h1, hjj⟩, h9 j hj, ?_⟩
 rw [h9 j hj]
 intro e2
 have := (psi a h1 hjj).2.1
 rw [e2, (psi a hk hj).2.1] at this
 exact h2 this.symm
theorem EX.conn (H : EX N mate a) (tc0 : ℕ → Fin n) (hC : (lsys N mate tc0).Conn) :
  (exCS N mate a tc0).sys.Conn := by
 refine (Sys.pull_all (exCS N mate a tc0).sys (lsys N mate tc0)
  (fun p => (exCS N mate a tc0).sys.dom p) (fun p => st a p.1 + p.2)
  (fun p => (bi a p, p - bs a p)) ?_ ?_ ?_ ?_ ?_).1 hC
 ·rintro ⟨k, j⟩ ⟨hk, hj⟩
  obtain ⟨h1, h2, h3⟩ := psi a hk hj
  exact ⟨⟨hk, hj⟩, h1, Prod.ext h2 (by simp only [h3]; omega)⟩
 ·intro p hp
  obtain ⟨h1, h2, h3⟩ := H.phi hp
  exact ⟨⟨h1, h2⟩, h3⟩
 ·rintro ⟨k, j⟩ ⟨k', j'⟩ ⟨hk, hj⟩ ⟨hk', hj'⟩ hl
  show st a k + j < st a k' + j'
  rcases hl with hl | ⟨rfl, hl⟩
  ·have h1 : st a (k+1) ≤ st a k' := by
    apply Nat.sInf_le (s := {p | k + 1 ≤ bi a p})
    have := (Q0w a (le_of_lt hk')).1
    exact le_trans hl this
   have h2 : j < st a (k+1) - st a k := hj
   omega
  ·exact Nat.add_lt_add_left hl _
 ·rintro ⟨k, j⟩ q ⟨hk, hj⟩ ⟨ht, rfl⟩
  have hm : mate (st a k) ≠ st a k := by simpa [exCS] using ht
  obtain ⟨c1, c2, c3, c4⟩ := H.chord tc0 hk hj hm
  exact ⟨fun _ => ⟨c2, c3, c4⟩, fun h => absurd ⟨hk, hj⟩ h⟩
 ·rintro ⟨k, j⟩ ⟨hk, hj⟩ ht
  have hm : mate (st a k) = st a k := by simpa [exCS, CS.sys] using ht
  have h1 := H.tm1 (k := k) hk hm
  have hj' : j < st a (k+1) - st a k := hj
  obtain rfl : j = 0 := by omega
  exact ⟨⟨hk, hj⟩, hm, rfl⟩
theorem EX.sol (H : EX N mate a) (tc0 : ℕ → Fin n) (hS : (exCS N mate a tc0).sys.Sol) :
  (lsys N mate tc0).Sol := by
 refine (Sys.pull_all (lsys N mate tc0) (exCS N mate a tc0).sys (fun p => p < N)
  (fun p => (bi a p, p - bs a p)) (fun p => st a p.1 + p.2) ?_ ?_ ?_ ?_ ?_).2.2 hS
 ·intro p hp
  obtain ⟨h1, h2, h3⟩ := H.phi hp
  exact ⟨hp, ⟨h1, h2⟩, h3⟩
 ·rintro ⟨k, j⟩ ⟨hk, hj⟩
  obtain ⟨h1, h2, h3⟩ := psi a hk hj
  exact ⟨h1, Prod.ext h2 (by simp only [h3]; omega)⟩
 ·intro p q hp hq hl
  have hl' : p < q := hl
  have h1 := Q0s a (le_of_lt hl')
  rcases Nat.lt_or_eq_of_le h1 with h | h
  ·exact Or.inl h
  ·refine Or.inr ⟨h, ?_⟩
   have h2 := Q3n a p
   have h3 := Q3n a q
   rw [h] at h2
   have := Q5w a p
   show p - bs a p < q - bs a q
   omega
 ·rintro p q hp ⟨rfl, hne⟩
  refine ⟨fun _ => ?_, fun h => absurd hp h⟩
  obtain ⟨h1, h2, h3⟩ := H.phi hp
  have hm : mate (st a (bi a p)) ≠ st a (bi a p) := by
   intro e
   have := H.tm1 h1 e
   apply hne
   rw [show p = st a (bi a p) by omega]; exact e
  obtain ⟨c1, c2, c3, c4⟩ := H.chord tc0 h1 h2 hm
  rw [h3] at c3
  refine ⟨(H.inv p hp).1, c1, ?_⟩
  obtain ⟨d1, d2, d3⟩ := psi a c2.1 c2.2
  rw [c3]
  exact Prod.ext d2 (by simp only [d3]; omega)
 ·intro p hp ht
  have ht' : mate p = p := ht
  have hp : p < N := hp
  obtain ⟨h1, h2, h3⟩ := H.phi hp
  have hb : bs a p = p := by
   by_contra hne
   have := Q5w a p
   have h4 := (H.sm (p - 1) (by omega) (Q6q a p (p-1) (by omega) (by omega))).2.1
   rw [show p - 1 + 1 = p by omega] at h4
   exact h4 ht'
  have h5 := Q3n a p
  refine ⟨hp, ?_, ?_⟩
  ·show decide (mate (st a (bi a p)) = st a (bi a p)) = true
   rw [h5, hb]; simpa using ht'
  ·show tc0 p = tc0 (st a (bi a p) + (p - bs a p))
   rw [h3]
theorem EX.big (H : EX N mate a) (W : ℕ) (h : ∀ k, k < bi a N → st a (k+1) - st a k ≤ W) :
  N ≤ bi a N * W := by
 have h0 : st a 0 = 0 := Nat.le_zero.1 (Nat.sInf_le (s := {p | 0 ≤ bi a p}) (Nat.zero_le _))
 have h1 : ∀ k, k ≤ bi a N → st a k ≤ k * W := by
  intro k
  induction k with
  | zero => intro _; omega
  | succ k ih =>
   intro hk
   have := ih (by omega)
   have := h k (by omega)
   have := (blk a (show k < bi a N by omega)).1
   rw [Nat.succ_mul]; omega
 have h2 := h1 _ le_rfl
 have h3 : N ≤ st a (bi a N) := by
  by_contra hc
  have := H.bi_lt (not_le.1 hc)
  have := (Q0w a (le_refl (bi a N))).1
  omega
 omega
end Ex
section TypeSide
variable {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
theorem Q0e {w x : ℕ} (hx : x < w) (b : Bool) : tpos w (x, b) < 2 * w := by
 cases b <;> simp only [tpos] <;> simp <;> omega
theorem Q8 {w x y : ℕ} {b c : Bool} (hx : x < w) (hy : y < w) (h : tpos w (x, b) = tpos w (y, c)) :
  x = y ∧ b = c := by
 cases b <;> cases c <;> simp [tpos] at h ⊢ <;> omega
def tcT (w : ℕ) (u : ℕ → Fin n) (p : ℕ) : Fin n := u (if p < w then p else 2 * w - 1 - p)
theorem Q0q (u : ℕ → Fin n) {x : ℕ} (hx : x < w) (b : Bool) : tcT w u (tpos w (x, b)) = u x := by
 unfold tcT; congr 1
 cases b
 ·have : tpos w (x, false) = 2*w-1-x := by simp [tpos]
  rw [this, if_neg (by omega)]; omega
 ·have : tpos w (x, true) = x := by simp [tpos]
  rw [this, if_pos hx]
open Classical in
noncomputable def mateT (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p : ℕ) : ℕ :=
  if h : ∃ q, ChordP w u d r p q then Classical.choose h else p
theorem Q6 {p q : ℕ} (h : ChordP w u d r p q) : ChordP w u d r q p := by
 obtain ⟨x, y, hn, h⟩ := h; exact ⟨x, y, hn, h.symm⟩
theorem Qq {p q : ℕ} (h : ChordP w u d r p q) :
  p < 2*w ∧ q < 2*w ∧ p ≠ q ∧ tcT w u p = tcT w u q := by
 obtain ⟨x, y, ⟨hx, hy, hu, hr, -⟩, h⟩ := h
 have hxy : x ≠ y := by rintro rfl; omega
 have hne : tpos w (x, d x) ≠ tpos w (y, !d y) := fun e => hxy (Q8 hx hy e).1
 rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 ·exact ⟨Q0e hx _, Q0e hy _, hne, by rw [Q0q u hx, Q0q u hy, hu]⟩
 ·exact ⟨Q0e hy _, Q0e hx _, hne.symm, by rw [Q0q u hx, Q0q u hy, hu]⟩
theorem Q2c (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) {p q q' : ℕ}
  (h : ChordP w u d r p q) (h' : ChordP w u d r p q') : q = q' := by
 obtain ⟨x, y, hn, h⟩ := h
 obtain ⟨x', y', hn', h'⟩ := h'
 obtain ⟨hx, hy, hu, hr, hb⟩ := hn
 obtain ⟨hx', hy', hu', hr', hb'⟩ := hn'
 have hbool : ∀ b : Bool, b ≠ !b := by decide
 rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨e, rfl⟩ | ⟨rfl, e⟩
 ·obtain ⟨rfl, -⟩ := Q8 hx hx' e
  by_contra hne
  have hyy : y ≠ y' := fun e => hne (by rw [e])
  rcases Nat.lt_or_gt_of_ne (hinj y y' hy hy' hyy (hu.symm.trans hu')) with h1 | h1
  ·exact hb' y hy hu.symm ⟨hr, h1⟩
  ·exact hb y' hy' hu'.symm ⟨hr', h1⟩
 ·obtain ⟨rfl, hd⟩ := Q8 hx hy' e
  exact absurd hd (hbool _)
 ·obtain ⟨rfl, hd⟩ := Q8 hy hx' e
  exact absurd hd.symm (hbool _)
 ·obtain ⟨rfl, -⟩ := Q8 hy hy' e
  by_contra hne
  have hxx : x ≠ x' := fun e => hne (by rw [e])
  rcases Nat.lt_or_gt_of_ne (hinj x x' hx hx' hxx (hu.trans hu'.symm)) with h1 | h1
  ·exact hb x' hx' (hu'.trans hu.symm) ⟨h1, hr'⟩
  ·exact hb' x hx (hu.trans hu'.symm) ⟨h1, hr⟩
theorem Q03 (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) {p q : ℕ}
  (h : ChordP w u d r p q) : mateT w u d r p = q := by
 have hex : ∃ q, ChordP w u d r p q := ⟨q, h⟩
 unfold mateT; rw [dif_pos hex]; exact Q2c hinj (Classical.choose_spec hex) h
theorem Q4d {p : ℕ} (h : mateT w u d r p ≠ p) : ChordP w u d r p (mateT w u d r p) := by
 unfold mateT at h ⊢
 split_ifs at h ⊢ with hex
 ·exact Classical.choose_spec hex
 ·exact absurd rfl h
theorem Q3k (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) {p : ℕ}
  (hp : p < 2*w) : mateT w u d r p < 2*w ∧ mateT w u d r (mateT w u d r p) = p := by
 by_cases h : mateT w u d r p = p
 ·simp only [h]; exact ⟨hp, trivial⟩
 ·have hc := Q4d h
  exact ⟨(Qq hc).2.1, Q03 hinj (Q6 hc)⟩
theorem Q5s (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) :
  (lsys (2*w) (mateT w u d r) (tcT w u)).Conn := by
 refine ⟨fun p => some (tcT w u p), fun p => 2*w - 1 - p, ?_, ?_, ?_, ?_⟩
 ·intro p hp _
  have hp' : p < 2*w := hp
  refine ⟨show 2*w-1-p < 2*w by omega, show 2*w-1-p ≠ p by omega,
   show 2*w-1-(2*w-1-p) = p by omega, ?_⟩
  show some (tcT w u (2*w-1-p)) = some (tcT w u p)
  congr 1; unfold tcT; congr 1; split_ifs <;> omega
 ·intro p q hp hq _ _ h1 h2 h3
  have : p < q := h1
  have : q < 2*w-1-p := h2
  have : 2*w-1-p < 2*w-1-q := h3
  omega
 ·rintro p q hp ⟨rfl, hne⟩
  exact congrArg some (Qq (Q4d hne)).2.2.2
 ·intro p hp ht; rfl
def tinv (w : ℕ) (q : ℕ) : ℕ × Bool := if q < w then (q, true) else (2*w-1-q, false)
theorem Q0r {q : ℕ} (hq : q < 2*w) : tpos w (tinv w q) = q ∧ (tinv w q).1 < w := by
 unfold tinv; split_ifs <;> simp [tpos] <;> omega
theorem Q5r {p : ℕ × Bool} (hp : p.1 < w) : tinv w (tpos w p) = p := by
 obtain ⟨x, b⟩ := p
 have hp' : x < w := hp
 cases b
 ·simp only [tinv, tpos]; simp only [Bool.false_eq_true, if_false]
  rw [if_neg (by omega)]; congr 1; omega
 ·simp only [tinv, tpos]; simp only [if_true]; rw [if_pos hp']
theorem Q6d (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  (hS : (lsys (2*w) (mateT w u d r) (tcT w u)).Sol) : TypeSol n w u d r := by
 obtain ⟨col, par, ⟨c1, c2, c3, c4⟩, P0, hP0, hn0⟩ := hS
 rw [Qb]
 have hdom : ∀ p : ℕ × Bool, p.1 < w → tpos w p < 2*w := fun p hp => Q0e hp p.2
 have hbool : ∀ b : Bool, b ≠ !b := by decide
 refine ⟨fun x => col (tpos w x), fun x => tinv w (par (tpos w x)), ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·intro p hp hc
  obtain ⟨d1, d2, d3, d4⟩ := c1 (tpos w p) (hdom p hp) hc
  obtain ⟨e1, e2⟩ := Q0r (w := w) d1
  refine ⟨e2, ?_, ?_, ?_⟩
  ·intro e; exact d2 (e1.symm.trans (congrArg (tpos w) e))
  ·show tinv w (par (tpos w (tinv w (par (tpos w p))))) = p
   rw [e1, d3]; exact Q5r hp
  ·show col (tpos w (tinv w (par (tpos w p)))) = col (tpos w p)
   rw [e1, d4]
 ·intro p q hp hq hcp hcq l1 l2 l3
  have e1 := (Q0r (w := w) (c1 _ (hdom p hp) hcp).1).1
  have e2 := (Q0r (w := w) (c1 _ (hdom q hq) hcq).1).1
  simp only [e1, e2] at l2 l3
  exact c2 _ _ (hdom p hp) (hdom q hq) hcp hcq l1 l2 l3
 ·intro x y hx hy hu hr hb
  have hch : ChordP w u d r (tpos w (x, d x)) (tpos w (y, !d y)) :=
   ⟨x, y, ⟨hx, hy, hu, hr, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hbb := Qq hch
  have := c3 _ _ hbb.1 ⟨Q03 hinj hch, by rw [Q03 hinj hch]; exact hbb.2.2.1.symm⟩
  cases hdx : d x <;> cases hdy : d y <;> simpa [hdx, hdy] using this
 ·intro x hx hfirst
  have hnc : ¬ ∃ q, ChordP w u d r (tpos w (x, !d x)) q := by
   rintro ⟨q, x', y', hn, h⟩
   rcases h with ⟨e, -⟩ | ⟨-, e⟩
   ·obtain ⟨rfl, hd⟩ := Q8 hx hn.1 e
    exact absurd hd.symm (hbool _)
   ·obtain ⟨rfl, -⟩ := Q8 hx hn.2.1 e
    exact hfirst x' hn.1 hn.2.2.1 hn.2.2.2.1
  have hm : mateT w u d r (tpos w (x, !d x)) = tpos w (x, !d x) := dif_neg hnc
  have := c4 _ (Q0e hx _) hm
  have h2 : col (tpos w (x, !d x)) = some (u x) := by rw [this]; exact congrArg some (Q0q u hx _)
  cases hdx : d x <;> simpa [hdx] using h2
 ·intro x hx hlast
  have hnc : ¬ ∃ q, ChordP w u d r (tpos w (x, d x)) q := by
   rintro ⟨q, x', y', hn, h⟩
   rcases h with ⟨e, -⟩ | ⟨-, e⟩
   ·obtain ⟨rfl, -⟩ := Q8 hx hn.1 e
    exact hlast y' hn.2.1 hn.2.2.1.symm hn.2.2.2.1
   ·obtain ⟨rfl, hd⟩ := Q8 hx hn.2.1 e
    exact absurd hd (hbool _)
  have hm : mateT w u d r (tpos w (x, d x)) = tpos w (x, d x) := dif_neg hnc
  have := c4 _ (Q0e hx _) hm
  have h2 : col (tpos w (x, d x)) = some (u x) := by rw [this]; exact congrArg some (Q0q u hx _)
  cases hdx : d x <;> simpa [hdx] using h2
 ·have hP0' : P0 < 2*w := hP0
  obtain ⟨e1, e2⟩ := Q0r hP0'
  refine ⟨(tinv w P0).1, e2, ?_⟩
  rintro ⟨h1, h2⟩
  simp only at h1 h2
  by_cases hlt : P0 < w
  ·have ht : tinv w P0 = (P0, true) := if_pos hlt
   rw [ht] at h1 h2; simp only at h1 h2
   have hc : col (tpos w (P0, false)) ≠ none := by rw [h1]; simp
   obtain ⟨d1, d2, d3, d4⟩ := c1 _ (Q0e hlt false) hc
   have e3 := (Q0r (w := w) d1).1
   rw [h2] at e3
   have e4 : tpos w (P0, true) = P0 := by simp [tpos]
   rw [← e3, e4, hn0] at d4; exact hc d4.symm
  ·have ht : tinv w P0 = (2*w-1-P0, false) := if_neg hlt
   rw [ht] at h1 e1; simp only at h1; rw [e1, hn0] at h1; cases h1
noncomputable def aT (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p : ℕ) : Bool :=
  @decide (p + 1 = 2 * w ∨ ¬ Smooth w u d r p ∨ (mateT w u d r p = 0 ∧ mateT w u d r (p+1) = 2*w-1) ∨
    (mateT w u d r p = 2*w-1 ∧ mateT w u d r (p+1) = 0)) (Classical.propDecidable _)
theorem Q2r {p : ℕ} : aT w u d r p = true ↔ (p + 1 = 2 * w ∨ ¬ Smooth w u d r p ∨
  (mateT w u d r p = 0 ∧ mateT w u d r (p+1) = 2*w-1) ∨
  (mateT w u d r p = 2*w-1 ∧ mateT w u d r (p+1) = 0)) :=
 @decide_eq_true_iff _ (Classical.propDecidable _)
theorem Q6i (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) :
  EX (2*w) (mateT w u d r) (aT w u d r) where
 inv := fun p hp => Q3k hinj hp
 last := fun p hp => Q2r.2 (Or.inl hp)
 sm := by
  intro p hp ha
  have ha' := fun h => Bool.eq_false_iff.1 ha (Q2r.2 h)
  have hsm : Smooth w u d r p := by_contra fun e => ha' (Or.inr (Or.inl e))
  have hw1 := fun e => ha' (Or.inr (Or.inr (Or.inl e)))
  have hw2 := fun e => ha' (Or.inr (Or.inr (Or.inr e)))
  obtain ⟨p', q', hc1, hc2, hne, hadj⟩ := hsm
  rw [Nat.mod_eq_of_lt hp] at hc2 hne
  have m1 := Q03 hinj hc1
  have m2 := Q03 hinj hc2
  have b1 := Qq hc1
  have b2 := Qq hc2
  have hqp : q' ≠ p := by
   rintro rfl; exact hne (Q2c hinj hc1 (Q6 hc2))
  have m1' := Q03 hinj (Q6 hc1)
  have m2' := Q03 hinj (Q6 hc2)
  rw [m1, m2] at hw1 hw2 ⊢
  refine ⟨b1.2.2.1.symm, b2.2.2.1.symm, hne, ?_⟩
  rcases hadj with e | e
  ·by_cases hlt : p' + 1 < 2*w
   ·rw [Nat.mod_eq_of_lt hlt] at e
    left; refine ⟨e, Bool.eq_false_iff.2 fun hh => ?_⟩
    rcases Q2r.1 hh with h | h | h | h
    ·omega
    ·apply h; refine ⟨p, p+1, Q6 hc1, ?_, ?_, Or.inl ?_⟩
     ·rw [Nat.mod_eq_of_lt hlt, ← e]; exact Q6 hc2
     ·rw [Nat.mod_eq_of_lt hlt, ← e]; exact hqp.symm
     ·exact (Nat.mod_eq_of_lt hp).symm
    ·rw [m1', ← e, m2'] at h; omega
    ·rw [m1'] at h; omega
   ·exfalso
    have : p' + 1 = 2*w := by omega
    rw [this, Nat.mod_self] at e; exact hw2 ⟨by omega, e⟩
  ·by_cases hlt : q' + 1 < 2*w
   ·rw [Nat.mod_eq_of_lt hlt] at e
    right; refine ⟨e, Bool.eq_false_iff.2 fun hh => ?_⟩
    rcases Q2r.1 hh with h | h | h | h
    ·omega
    ·apply h; refine ⟨p+1, p, Q6 hc2, ?_, ?_, Or.inr ?_⟩
     ·rw [Nat.mod_eq_of_lt hlt, ← e]; exact Q6 hc1
     ·rw [Nat.mod_eq_of_lt hlt, ← e]; exact hne.symm
     ·exact (Nat.mod_eq_of_lt hp).symm
    ·rw [m2'] at h; omega
    ·rw [m2', ← e, m1'] at h; omega
   ·exfalso
    have : q' + 1 = 2*w := by omega
    rw [this, Nat.mod_self] at e; exact hw1 ⟨e, by omega⟩
theorem Q58 (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (A : Finset ℕ)
  (hA : ∀ p, p < 2*w → p ∉ A → Smooth w u d r p) : bi (aT w u d r) (2*w) ≤ A.card + 3 := by
 unfold bi; rw [Nat.count_eq_card_filter_range]
 refine le_trans (Finset.card_le_card (t := A ∪ {2*w-1, mateT w u d r 0, mateT w u d r (2*w-1)}) ?_)
  (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_le_three _))
 intro p hp
 obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
 have hp1 := Finset.mem_range.1 hp1
 have hi := (Q3k (d := d) hinj hp1).2
 rcases Q2r.1 hp2 with h | h | h | h
 ·exact Finset.mem_union_right _ (by simp; omega)
 ·exact Finset.mem_union_left _ (by_contra fun hn => h (hA p hp1 hn))
 ·rw [h.1] at hi; exact Finset.mem_union_right _ (by simp [hi])
 ·rw [h.1] at hi; exact Finset.mem_union_right _ (by simp [hi])
end TypeSide
theorem Q0y (n q : ℕ) :
  ∃ W : ℕ, ∀ w, W < w → ∀ (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
   (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) →
   (∃ A : Finset ℕ, A.card ≤ q ∧ ∀ p, p < 2 * w → p ∉ A → Smooth w u d r p) →
   TypeSol n w u d r := by
 obtain ⟨W0, hW0⟩ := CS.ind n (q+3) (q+3) 1
 refine ⟨(q+3) * W0, ?_⟩
 rintro w hw u d r hinj ⟨A, hA1, hA2⟩
 have H := Q6i (d := d) hinj
 have hB := Q58 hinj A hA2
 have hBd : (exCS (2*w) (mateT w u d r) (aT w u d r) (tcT w u)).Bd (q+3) 1 :=
  ⟨H.wf _, by show bi _ _ ≤ q+3; omega,
   fun b hb ht => le_of_eq (H.tm1 hb (by simpa [exCS] using ht))⟩
 refine Q6d hinj (H.sol _ (hW0 _ hBd ?_ ?_ (H.conn _ (Q5s w u d r))))
 ·exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]; exact hBd.2.1)
 ·by_contra hc
  push Not at hc
  have h1 := H.big W0 (fun k hk => hc k hk)
  have h2 : bi (aT w u d r) (2*w) * W0 ≤ (q+3) * W0 := Nat.mul_le_mul_right _ (by omega)
  omega
end PZ1
namespace PCaps
open PHer
def swc {α : Type} (a1 a2 : ℕ) (A B : α) (ex : Bool) (t : ℕ) : α :=
  if (if ex then a1 ≤ t ∧ t < a2 else a1 < t ∧ t ≤ a2) then B else A
lemma Q6h {α : Type} (A B : α) (rp rq rp' rq' : ℕ) (dp dp' b : Bool) (h1 : rp ≠ rq)
  (h2 : rp' ≠ rq') (H : dp = dp' ↔ ¬ (rp < rq ↔ rp' < rq')) :
  swc (min rp rq) (max rp rq) A B (b == dp) rp
   = swc (min rp' rq') (max rp' rq') B A (b == dp') rp' ∧
  swc (min rp rq) (max rp rq) A B (b == dp) rq
   = swc (min rp' rq') (max rp' rq') B A (b == dp') rq' := by
 cases b <;> cases dp <;> cases dp' <;> simp only [swc] <;> simp at H ⊢ <;>
  constructor <;> split_ifs <;> first | rfl | omega
lemma Q6b {α : Type} (A B : α) (rp rq t : ℕ) (e e' : Bool) (h1 : t ≠ rp) (h2 : t ≠ rq) :
  swc (min rp rq) (max rp rq) A B e t = swc (min rp rq) (max rp rq) A B e' t := by
 cases e <;> cases e' <;> simp only [swc] <;> simp <;> split_ifs <;> first | rfl | omega
lemma Q3o {α : Type} (A B : α) (rp rq x y : ℕ) (h : x < y) (h1 : ¬ (x < rp ∧ rp < y))
  (h2 : ¬ (x < rq ∧ rq < y)) :
  swc (min rp rq) (max rp rq) A B true x = swc (min rp rq) (max rp rq) A B false y := by
 simp only [swc]; simp; split_ifs <;> first | rfl | omega
lemma Q3p {α : Type} (A B : α) (rp rq x : ℕ) (h1 : ¬ rp < x) (h2 : ¬ rq < x) :
  swc (min rp rq) (max rp rq) A B false x = A := by
 simp only [swc]; simp; omega
lemma Q4q {α : Type} (A B : α) (rp rq x : ℕ) (h1 : ¬ x < rp) (h2 : ¬ x < rq) :
  swc (min rp rq) (max rp rq) A B true x = A := by
 simp only [swc]; simp; omega
def dsC {n : ℕ} (u : ℕ → Fin n) (r : ℕ → ℕ) (p q z : ℕ) (ex : Bool) : Fin n :=
  if u z = u p then swc (min (r p) (r q)) (max (r p) (r q)) (u p) (u (p + 1)) ex (r z)
  else if u z = u (p + 1) then
    swc (min (r (p + 1)) (r (q + 1))) (max (r (p + 1)) (r (q + 1))) (u (p + 1)) (u p) ex (r z)
  else u z
def dsCol {n : ℕ} (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p q : ℕ) (z : ℕ × Bool) :
    Option (Fin n) := some (dsC u r p q z.1 (z.2 == d z.1))
def dsPar (p q : ℕ) (z : ℕ × Bool) : ℕ × Bool :=
  if z.1 = p then (p + 1, z.2) else if z.1 = p + 1 then (p, z.2) else if z.1 = q then (q + 1, z.2)
  else if z.1 = q + 1 then (q, z.2) else (z.1, !z.2)
lemma Q0t (p q : ℕ) (hpq : p + 1 < q) (b : Bool) :
  dsPar p q (p, b) = (p + 1, b) ∧ dsPar p q (p + 1, b) = (p, b) ∧
  dsPar p q (q, b) = (q + 1, b) ∧ dsPar p q (q + 1, b) = (q, b) ∧
  ∀ x, x ≠ p → x ≠ p + 1 → x ≠ q → x ≠ q + 1 → dsPar p q (x, b) = (x, !b) := by
 have n1 : ¬ q = p := by omega
 have n2 : ¬ q = p + 1 := by omega
 have n3 : ¬ q + 1 = p := by omega
 refine ⟨by simp [dsPar], by simp [dsPar], by simp [dsPar, n1, n2], by simp [dsPar, n1, n3], ?_⟩
 intro x h1 h2 h3 h4
 simp [dsPar, h1, h2, h3, h4]
lemma Q5m (w p q x : ℕ) (b : Bool) (hpq : p + 1 < q) (hq : q + 1 < w) (hx : x < w) :
  (dsPar p q (x, b)).1 < w ∧ dsPar p q (x, b) ≠ (x, b) ∧ dsPar p q (dsPar p q (x, b)) = (x, b) := by
 obtain ⟨v1, v2, v3, v4, v5⟩ := Q0t p q hpq b
 by_cases h1 : x = p
 ·subst h1; rw [v1, v2]; simp; omega
 by_cases h2 : x = p + 1
 ·subst h2; rw [v2, v1]; simp; omega
 by_cases h3 : x = q
 ·subst h3; rw [v3, v4]; simp; omega
 by_cases h4 : x = q + 1
 ·subst h4; rw [v4, v3]; simp; omega
 rw [v5 x h1 h2 h3 h4, (Q0t p q hpq (!b)).2.2.2.2 x h1 h2 h3 h4]; simp; omega
lemma Q47 (w p q x : ℕ) (b : Bool) (hpq : p + 1 < q) (hq : q + 1 < w) (hx : x < w) :
  tpos w (dsPar p q (x, b)) = tpos w (x, b) + 1 ∨ tpos w (x, b) = tpos w (dsPar p q (x, b)) + 1 ∨
   tpos w (dsPar p q (x, b)) + tpos w (x, b) = 2 * w - 1 := by
 obtain ⟨v1, v2, v3, v4, v5⟩ := Q0t p q hpq b
 by_cases h1 : x = p
 ·subst h1; rw [v1]; cases b <;> simp [tpos] <;> omega
 by_cases h2 : x = p + 1
 ·subst h2; rw [v2]; cases b <;> simp [tpos] <;> omega
 by_cases h3 : x = q
 ·subst h3; rw [v3]; cases b <;> simp [tpos] <;> omega
 by_cases h4 : x = q + 1
 ·subst h4; rw [v4]; cases b <;> simp [tpos] <;> omega
 rw [v5 x h1 h2 h3 h4]; cases b <;> simp [tpos] <;> omega
lemma Q62 (w p q : ℕ) (hpq : p + 1 < q) (hq : q + 1 < w) (P Q : ℕ × Bool) (hP : P.1 < w)
  (hQ : Q.1 < w) (h1 : tpos w P < tpos w Q) (h2 : tpos w Q < tpos w (dsPar p q P))
  (h3 : tpos w (dsPar p q P) < tpos w (dsPar p q Q)) : False := by
 obtain ⟨x, b⟩ := P
 obtain ⟨y, c⟩ := Q
 have := Q47 w p q x b hpq hq hP
 have := Q47 w p q y c hpq hq hQ
 omega
lemma Q2u {n : ℕ} (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p q x : ℕ) :
  (if d x then dsCol u d r p q (x, true) else dsCol u d r p q (x, false))
   = some (dsC u r p q x true) := by
 cases h : d x <;> simp [dsCol, h]
lemma Q2f {n : ℕ} (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (p q x : ℕ) :
  (if d x then dsCol u d r p q (x, false) else dsCol u d r p q (x, true))
   = some (dsC u r p q x false) := by
 cases h : d x <;> simp [dsCol, h]
theorem Q39 (n w p q : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (hpq : p + 1 < q)
  (hq : q + 1 < w) (hA : u q = u p) (hB : u (q + 1) = u (p + 1)) (hAB : u p ≠ u (p + 1))
  (hdA : d q = d p) (hdB : d (q + 1) = d (p + 1))
  (H : d p = d (p + 1) ↔ ¬ (r p < r q ↔ r (p + 1) < r (q + 1))) : TypeSol n w u d r := by
 have e1 : r p ≠ r q := hinj p q (by omega) (by omega) (by omega) hA.symm
 have e2 : r (p + 1) ≠ r (q + 1) := hinj _ _ (by omega) (by omega) (by omega) hB.symm
 have hCp : ∀ ex, dsC u r p q p ex
   = swc (min (r p) (r q)) (max (r p) (r q)) (u p) (u (p + 1)) ex (r p) := by simp [dsC]
 have hCq : ∀ ex, dsC u r p q q ex
   = swc (min (r p) (r q)) (max (r p) (r q)) (u p) (u (p + 1)) ex (r q) := by simp [dsC, hA]
 have hCp1 : ∀ ex, dsC u r p q (p + 1) ex = swc (min (r (p + 1)) (r (q + 1)))
   (max (r (p + 1)) (r (q + 1))) (u (p + 1)) (u p) ex (r (p + 1)) := by simp [dsC, hAB.symm]
 have hCq1 : ∀ ex, dsC u r p q (q + 1) ex = swc (min (r (p + 1)) (r (q + 1)))
   (max (r (p + 1)) (r (q + 1))) (u (p + 1)) (u p) ex (r (q + 1)) := by
  simp [dsC, hB, hAB.symm]
 refine (Qb n w u d r).2 ⟨dsCol u d r p q, dsPar p q, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·rintro ⟨x, b⟩ hx -
  obtain ⟨i1, i2, i3⟩ := Q5m w p q x b hpq hq hx
  refine ⟨i1, i2, i3, ?_⟩
  obtain ⟨g1, g2⟩ := Q6h (u p) (u (p + 1)) _ _ _ _ (d p) (d (p + 1)) b e1 e2 H
  obtain ⟨v1, v2, v3, v4, v5⟩ := Q0t p q hpq b
  by_cases h1 : x = p
  ·subst h1; rw [v1]; simp only [dsCol]; rw [hCp, hCp1, g1]
  by_cases h2 : x = p + 1
  ·subst h2; rw [v2]; simp only [dsCol]; rw [hCp, hCp1, g1]
  by_cases h3 : x = q
  ·subst h3; rw [v3]; simp only [dsCol]; rw [hCq, hCq1, hdA, hdB, g2]
  by_cases h4 : x = q + 1
  ·subst h4; rw [v4]; simp only [dsCol]; rw [hCq, hCq1, hdA, hdB, g2]
  rw [v5 x h1 h2 h3 h4]
  simp only [dsCol, dsC]
  congr 1
  split_ifs with ha hb
  ·exact Q6b _ _ _ _ _ _ _ (hinj x p hx (by omega) h1 ha) (hinj x q hx (by omega) h3 (ha.trans hA.symm))
  ·exact Q6b _ _ _ _ _ _ _ (hinj x _ hx (by omega) h2 hb) (hinj x _ hx (by omega) h4 (hb.trans hB.symm))
  ·rfl
 ·intro P Q hP hQ _ _ a1 a2 a3
  exact Q62 w p q hpq hq P Q hP hQ a1 a2 a3
 ·intro x y hx hy hxy hr hz
  rw [Q2u, Q2f]
  congr 1
  simp only [dsC, ← hxy]
  split_ifs with ha hb
  ·exact Q3o _ _ _ _ _ _ hr (hz p (by omega) ha.symm) (hz q (by omega) (hA.trans ha.symm))
  ·exact Q3o _ _ _ _ _ _ hr (hz _ (by omega) hb.symm) (hz _ (by omega) (hB.trans hb.symm))
  ·rfl
 ·intro x hx hz
  rw [Q2f]
  congr 1
  simp only [dsC]
  split_ifs with ha hb
  ·rw [Q3p _ _ _ _ _ (hz p (by omega) ha.symm) (hz q (by omega) (hA.trans ha.symm)), ha]
  ·rw [Q3p _ _ _ _ _ (hz _ (by omega) hb.symm) (hz _ (by omega) (hB.trans hb.symm)), hb]
  ·rfl
 ·intro x hx hz
  rw [Q2u]
  congr 1
  simp only [dsC]
  split_ifs with ha hb
  ·rw [Q4q _ _ _ _ _ (hz p (by omega) ha.symm) (hz q (by omega) (hA.trans ha.symm)), ha]
  ·rw [Q4q _ _ _ _ _ (hz _ (by omega) hb.symm) (hz _ (by omega) (hB.trans hb.symm)), hb]
  ·rfl
 ·exact ⟨p, by omega, fun h => by simpa [dsPar] using h.2⟩
lemma Q5v (f : ℕ → Bool) (m : ℕ) (h : f 0 ≠ f m) : ∃ c, c < m ∧ f c ≠ f (c + 1) := by
 induction m with
 | zero => exact absurd rfl h
 | succ k ih =>
  by_cases hk : f k = f (k + 1)
  ·obtain ⟨c, hc, h'⟩ := ih (hk ▸ h)
   exact ⟨c, by omega, h'⟩
  ·exact ⟨k, by omega, hk⟩
lemma Q5e {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (r : ℕ → ℕ) (x y : ℕ)
  (h : Nxt w u r x y ∨ Nxt w u r y x) : u x = u y ∧ r x ≠ r y ∧
   ∀ z, z < w → u z = u x → ¬ (min (r x) (r y) < r z ∧ r z < max (r x) (r y)) := by
 rcases h with ⟨_, _, h3, h4, h5⟩ | ⟨_, _, h3, h4, h5⟩
 ·exact ⟨h3, by omega, fun z hz hu => by have := h5 z hz hu; omega⟩
 ·exact ⟨h3.symm, by omega, fun z hz hu => by have := h5 z hz (hu.trans h3.symm); omega⟩
theorem Q0f (n w p p' m : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) (h1 : p + m < p')
  (h2 : p' + m < w) (hs : ∀ c, c ≤ m → u (p' + c) = u (p + c) ∧ d (p' + c) = d (p + c))
  (hN : Nxt w u r p (p + m) ∨ Nxt w u r (p + m) p)
  (hN' : Nxt w u r p' (p' + m) ∨ Nxt w u r (p' + m) p') (hd : d p ≠ d (p + m)) :
  TypeSol n w u d r := by
 obtain ⟨a1, a2, a3⟩ := Q5e w u r _ _ hN
 obtain ⟨b1, b2, b3⟩ := Q5e w u r _ _ hN'
 have s0 := (hs 0 (by omega)).1
 have sm := (hs m le_rfl).1
 have key : (r p < r p') ↔ (r (p + m) < r (p' + m)) := by
  have c1 := a3 p' (by omega) s0
  have c2 := a3 (p' + m) (by omega) (sm.trans a1.symm)
  have c3 := b3 p (by omega) s0.symm
  have c4 := b3 (p + m) (by omega) (a1.symm.trans s0.symm)
  have i1 := hinj p p' (by omega) (by omega) (by omega) s0.symm
  have i2 := hinj p (p' + m) (by omega) (by omega) (by omega) (a1.trans sm.symm)
  have i3 := hinj (p + m) p' (by omega) (by omega) (by omega) (a1.symm.trans s0.symm)
  have i4 := hinj (p + m) (p' + m) (by omega) (by omega) (by omega) sm.symm
  omega
 obtain ⟨c, hc, he⟩ := Q5v (fun c => xor (d (p + c)) (decide (r (p + c) < r (p' + c)))) m
  (by simp only [Nat.add_zero]; revert hd; cases d p <;> cases d (p + m) <;> simp [key])
 have gen : ∀ (a b : Bool) (P Q : Prop) [Decidable P] [Decidable Q],
   xor a (decide P) ≠ xor b (decide Q) → (a = b ↔ ¬ (P ↔ Q)) := by
  intro a b P Q _ _; cases a <;> cases b <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
 by_cases hu : u (p + c) = u (p + c + 1)
 ·exact Qu n w (p + c) u d r hinj (by omega) hu
 ·exact Q39 n w (p + c) (p' + c) u d r hinj (by omega) (by omega) (hs c (by omega)).1
   (hs (c + 1) hc).1 hu (hs c (by omega)).2 (hs (c + 1) hc).2 (gen _ _ _ _ he)
lemma Q41 (M c x : ℕ) (hx : x < M) :
  rot M c x = if x + c % M < M then x + c % M else x + c % M - M := by
 have hc : c % M < M := Nat.mod_lt _ (by omega)
 unfold rot
 rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
 split_ifs with h
 ·exact Nat.mod_eq_of_lt h
 ·rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
def capL (w a b : ℕ) : ℕ := if a < w then a else 2 * w - 1 - b
lemma Q3d {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (a b m : ℕ)
    (hc : ChordP w u d r a b) (hab : a < b) (hside : b < w ∨ w ≤ a) (hm : m = b - a) :
    (Nxt w u r (capL w a b) (capL w a b + m) ∨ Nxt w u r (capL w a b + m) (capL w a b)) ∧
      d (capL w a b) ≠ d (capL w a b + m) ∧ capL w a b + m < w := by
  obtain ⟨x, y, hN, h⟩ := hc
  have hx := hN.1
  have hy := hN.2.1
  have e1 : a < w → capL w a b = a := fun h => if_pos h
  have e2 : w ≤ a → capL w a b = 2 * w - 1 - b := fun h => if_neg (by omega)
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases hdx : d x <;> cases hdy : d y <;>
    simp only [tpos, hdx, hdy] at ha hb <;> simp at ha hb <;>
    first
    | omega
    | (have f1 : capL w a b = x ∧ capL w a b + m = y := by omega
       rw [f1.2, f1.1]; exact ⟨Or.inl hN, by simp [hdx, hdy], hy⟩)
    | (have f1 : capL w a b = y ∧ capL w a b + m = x := by omega
       rw [f1.2, f1.1]; exact ⟨Or.inr hN, by simp [hdx, hdy], hx⟩)
theorem Q15 (n s : ℕ) : ∃ N : ℕ, ∀ (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) →
  PatVS w u d r N s → TypeSol n w u d r := by
 refine ⟨Fintype.card (Bool × Bool × Bool × Fin (s + 2) × (Fin (s + 2) → Fin n × Bool)) + 1, ?_⟩
 rintro w u d r hinj ⟨c, a, b, h1, h2, -⟩
 generalize hN : Fintype.card (Bool × Bool × Bool × Fin (s + 2) × (Fin (s + 2) → Fin n × Bool)) + 1
  = N at h1 h2
 have hch : ∀ j, j < N → ∀ i, i < j → rot (2 * w) c (b i) < rot (2 * w) c (a j) := by
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ k ih =>
   intro hk i hi
   have := h2 k hk
   rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
   ·have := ih (by omega) i h
    have := (h1 k (by omega)).2.2.2.1
    omega
   ·exact this
 let f : Fin N → Bool × Bool × Bool × Fin (s + 2) × (Fin (s + 2) → Fin n × Bool) := fun i =>
  (decide (a i < w), decide (b i < w), decide (a i < b i), ⟨min (b i - a i) (s + 1), by omega⟩,
   fun k => (u (capL w (a i) (b i) + k), d (capL w (a i) (b i) + k)))
 obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
  (by rw [Fintype.card_fin, ← hN]; exact Nat.lt_succ_self _)
 wlog hlt : i < j generalizing i j
 ·exact this j i hij.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
 simp only [f, Prod.mk.injEq, decide_eq_decide, Fin.mk.injEq] at hf
 obtain ⟨e1, e2, e3, e4, e5⟩ := hf
 obtain ⟨ia, ib, ic, i1, i2⟩ := h1 i i.2
 obtain ⟨ja, jb, jc, j1, j2⟩ := h1 j j.2
 have hB := hch j j.2 i hlt
 have hc' : c % (2 * w) < 2 * w := Nat.mod_lt _ (by omega)
 simp only [Q41 _ _ _ ia, Q41 _ _ _ ib, Q41 _ _ _ ja, Q41 _ _ _ jb] at i1 i2 j1 j2 hB
 have p1 : a i < w → capL w (a i) (b i) = a i := fun h => if_pos h
 have p2 : w ≤ a i → capL w (a i) (b i) = 2 * w - 1 - b i := fun h => if_neg (by omega)
 have q1 : a j < w → capL w (a j) (b j) = a j := fun h => if_pos h
 have q2 : w ≤ a j → capL w (a j) (b j) = 2 * w - 1 - b j := fun h => if_neg (by omega)
 obtain ⟨g1, g2, g3, g4, g5, g6⟩ : a i < b i ∧ (b i < w ∨ w ≤ a i) ∧ a j < b j ∧ (b j < w ∨ w ≤ a j) ∧
   b j - a j = b i - a i ∧ b i - a i ≤ s + 1 := by
  clear * - ia ib ja jb i1 i2 j1 j2 hB hc' e1 e2 e3 e4
  split_ifs at i1 i2 j1 j2 hB <;> omega
 have g7 : capL w (a i) (b i) + (b i - a i) < capL w (a j) (b j) ∨
    capL w (a j) (b j) + (b i - a i) < capL w (a i) (b i) := by
  clear * - g1 g2 g3 g4 g5 g6 ia ib ja jb i1 i2 j1 j2 hB hc' e1 e2 e3 p1 p2 q1 q2
  split_ifs at i1 i2 j1 j2 hB <;> omega
 obtain ⟨x1, x2, x3⟩ := Q3d w u d r (a i) (b i) (b i - a i) ic g1 g2 rfl
 obtain ⟨y1, y2, y3⟩ := Q3d w u d r (a j) (b j) (b i - a i) jc g3 g4 g5.symm
 have hs : ∀ k, k ≤ b i - a i → u (capL w (a j) (b j) + k) = u (capL w (a i) (b i) + k) ∧
   d (capL w (a j) (b j) + k) = d (capL w (a i) (b i) + k) := by
  intro k hk
  have := congrFun e5 ⟨k, by omega⟩
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩
 rcases g7 with g7 | g7
 ·exact Q0f n w _ _ _ u d r hinj g7 y3 hs x1 y1 x2
 ·exact Q0f n w _ _ _ u d r hinj g7 x3 (fun k hk => ⟨(hs k hk).1.symm, (hs k hk).2.symm⟩)
   y1 x1 y2
end PCaps
namespace PZ3
structure Mat (N : ℕ) (C : ℕ → ℕ → Prop) (m : ℕ) : Prop where
  sy : ∀ {p q}, C p q → C q p
  un : ∀ {p q q'}, C p q → C p q' → q = q'
  lt : ∀ {p q}, C p q → p < N
  ne : ∀ {p q}, C p q → p ≠ q
  na : ∀ {p q}, C p q → q ≠ (p + 1) % N
  tm : ∀ s : ℕ → ℕ, (∀ i j, i < j → j ≤ m → s i ≠ s j) → (∀ i, i ≤ m → s i < N) →
    ∃ i, i ≤ m ∧ ∃ y, C (s i) y
def PV (N : ℕ) (C : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (a b : ℕ → ℕ),
    (∀ i, i < t → a i < N ∧ b i < N ∧ C (a i) (b i) ∧ rot N c (a i) + 1 < rot N c (b i)) ∧
    (∀ i, i + 1 < t → rot N c (b i) < rot N c (a (i + 1))) ∧
    (∀ i, i < t → ∀ z, z < N → rot N c (a i) < rot N c z → rot N c z < rot N c (b i) →
      ∃ z', C z z' ∧ (rot N c z' < rot N c (a i) ∨ rot N c (b i) < rot N c z'))
def PN (N : ℕ) (C : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (x x' y y' : ℕ → ℕ),
    (∀ k, k < t → x k < N ∧ x' k < N ∧ y k < N ∧ y' k < N ∧ C (x k) (y k) ∧ C (x' k) (y' k) ∧
      rot N c (x k) < rot N c (x' k) ∧ rot N c (x' k) < rot N c (y k) ∧
      rot N c (y k) < rot N c (y' k)) ∧
    (∀ k, k + 1 < t → rot N c (x' k) < rot N c (x (k + 1)) ∧
      rot N c (y' (k + 1)) < rot N c (y k))
def PT (N : ℕ) (C : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∃ (c : ℕ) (x x' y y' : ℕ → ℕ),
    (∀ k, k < t → x k < N ∧ x' k < N ∧ y k < N ∧ y' k < N ∧ C (x k) (y k) ∧ C (x' k) (y' k) ∧
      rot N c (x k) < rot N c (x' k) ∧ rot N c (y' k) < rot N c (y k)) ∧
    (∀ k, k + 1 < t → rot N c (x' k) < rot N c (x (k + 1)) ∧
      rot N c (y k) < rot N c (y' (k + 1))) ∧
    (∀ k l, k < t → l < t → rot N c (x' k) < rot N c (y' l))
def PZ (N : ℕ) (C : ℕ → ℕ → Prop) (t : ℕ) : Prop :=
  ∃ (c h1 g2 h2 g3 h3 : ℕ) (a z b e : ℕ → ℕ),
    h1 < g2 ∧ h1 < g3 ∧ (h2 < g3 ∨ h3 < g2) ∧
    (∀ i, i < t → a i < N ∧ z i < N ∧ b i < N ∧ e i < N ∧ C (a i) (b i) ∧ C (z i) (e i) ∧
      rot N c (a i) < rot N c (z i) ∧ rot N c (z i) ≤ h1 ∧
      g2 ≤ rot N c (b i) ∧ rot N c (b i) ≤ h2 ∧ g3 ≤ rot N c (e i) ∧ rot N c (e i) ≤ h3) ∧
    (∀ i, i + 1 < t → rot N c (z i) < rot N c (a (i + 1))) ∧
    ((∀ i, i + 1 < t → rot N c (b i) < rot N c (b (i + 1))) ∨
      (∀ i, i + 1 < t → rot N c (b (i + 1)) < rot N c (b i))) ∧
    ((∀ i, i + 1 < t → rot N c (e i) < rot N c (e (i + 1))) ∨
      (∀ i, i + 1 < t → rot N c (e (i + 1)) < rot N c (e i)))
abbrev Lt (T : ℕ) (F G : ℕ → ℕ) : Prop := ∀ i j, i < T → j < T → i < j → F i < G j
abbrev Gt (T : ℕ) (F G : ℕ → ℕ) : Prop := ∀ i j, i < T → j < T → i < j → G j < F i
abbrev Al (T : ℕ) (F G : ℕ → ℕ) : Prop := ∀ i j, i < T → j < T → F i < G j
abbrev Ls (T : ℕ) (F G : ℕ → ℕ) : Prop := ∀ i, i < T → F i < G i
abbrev Ge (T : ℕ) (F G : ℕ → ℕ) : Prop := ∀ i, i < T → G i ≤ F i
abbrev Zn (T : ℕ) (F A1 A2 : ℕ → ℕ) : Prop :=
  Al T F A1 ∨ Al T A2 F ∨ (Lt T A2 A1 ∧ Lt T F A1 ∧ Lt T A2 F) ∨ (Gt T A1 A2 ∧ Gt T F A2 ∧ Gt T A1 F)
section comb
variable {A A' : ℕ → ℕ → Prop} {B B' : ℕ → Prop} {T t : ℕ}
lemma kc (K : ∀ i j, i < T → j < T → i < j → A i j) (h : ∀ i j, i < T → j < T → i < j → A' i j) :
 ∀ i j, i < T → j < T → i < j → A i j ∧ A' i j := fun i j a b c => ⟨K i j a b c, h i j a b c⟩
lemma sc (S : ∀ i, i < T → B i) (h : ∀ i, i < T → B' i) : ∀ i, i < T → B i ∧ B' i :=
 fun i a => ⟨S i a, h i a⟩
lemma alk {F G : ℕ → ℕ} (h : Al T F G) : ∀ i j, i < T → j < T → i < j → F i < G j ∧ F j < G i :=
 fun i j a b _ => ⟨h i j a b, h j i b a⟩
lemma als {F G : ℕ → ℕ} (h : Al T F G) : ∀ i, i < T → F i < G i := fun i a => h i i a a
lemma i3 (K : ∀ i j, i < T → j < T → i < j → A i j) (S : ∀ i, i < T → B i) (h3 : 3 ≤ T) :
  A 0 1 ∧ A 0 2 ∧ A 1 2 ∧ B 0 ∧ B 1 ∧ B 2 := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact K _ _ (by omega) (by omega) (by omega) | exact S _ (by omega)
lemma ob {G : ℕ → ℕ → Prop} (P : Fin 6 → ℕ → ℕ) (K : ∀ i j, i < T → j < T → i < j → A i j)
  (S : ∀ i, i < T → B i) (hT : t + 2 ≤ T)
  (imp : ∀ i j, i < t → j < t → A 0 (i + 1) → A 0 (j + 1) → A (i + 1) (T - 1) → A (j + 1) (T - 1) →
   B 0 → B (i + 1) → B (j + 1) → B (T - 1) → (i < j → A (i + 1) (j + 1)) →
   (j < i → A (j + 1) (i + 1)) → (i = j → P 0 (i + 1) = P 0 (j + 1) ∧ P 1 (i + 1) = P 1 (j + 1) ∧
    P 2 (i + 1) = P 2 (j + 1) ∧ P 3 (i + 1) = P 3 (j + 1) ∧ P 4 (i + 1) = P 4 (j + 1) ∧
    P 5 (i + 1) = P 5 (j + 1)) → G i j) : ∀ i j, i < t → j < t → G i j :=
 fun i j a b => by
  apply imp i j a b <;> intros <;>
   first | exact K _ _ (by omega) (by omega) (by omega) | exact S _ (by omega) | (subst ‹i = j›; simp)
end comb
lemma rv {N c v : ℕ} (hc : c ≤ N) (hv : v < N) : v < N ∧
  ((v + c < N ∧ rot N c v = v + c) ∨ (N ≤ v + c ∧ rot N c v = v + c - N)) := by
 unfold rot
 by_cases h : v + c < N
 ·exact ⟨hv, .inl ⟨h, Nat.mod_eq_of_lt h⟩⟩
 ·exact ⟨hv, .inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩⟩
lemma hom (k T : ℕ) (hT : 2 ≤ T) : ∃ R, ∀ P : Fin k → ℕ → ℕ,
  (∀ α i j, i < R → j < R → P α i = P α j → i = j) →
  ∃ f : ℕ → ℕ, (∀ i j, i < j → j < T → f i < f j) ∧ (∀ i, i < T → f i < R) ∧
   (∀ α β, Lt T (fun i => P α (f i)) (fun i => P β (f i)) ∨
    Gt T (fun i => P α (f i)) (fun i => P β (f i))) ∧
   (∀ α β, Ls T (fun i => P α (f i)) (fun i => P β (f i)) ∨
    Ge T (fun i => P α (f i)) (fun i => P β (f i))) := by
 classical
 obtain ⟨R, hR⟩ := Qr (κ := Fin k → Fin k → Bool × Bool × Bool) (T + 1)
 refine ⟨R, fun P hP => ?_⟩
 obtain ⟨f, hf, hfR, c, hc⟩ := hR (fun i j α β =>
  (decide (P α i < P β j), decide (P β j < P α i), decide (P α i < P β i)))
 have e : ∀ α β i j, i < j → j < T + 1 → ((P α (f i) < P β (f j) ↔ (c α β).1 = true) ∧
   (P β (f j) < P α (f i) ↔ (c α β).2.1 = true) ∧
   (P α (f i) < P β (f i) ↔ (c α β).2.2 = true)) := fun α β i j a b => by
  have := congrFun (congrFun (hc i j a b) α) β
  simp [← this]
 refine ⟨f, fun i j a b => hf i j a (by omega), fun i a => hfR i (by omega), fun α β => ?_,
  fun α β => ?_⟩
 ·cases h1 : (c α β).1
  ·cases h2 : (c α β).2.1
   ·exfalso
    have a1 := e α β 0 1 (by omega) (by omega)
    have a2 := e α β 0 2 (by omega) (by omega)
    have := hP β (f 1) (f 2) (hfR 1 (by omega)) (hfR 2 (by omega)) (by
     simp [h1, h2] at a1 a2; omega)
    have := hf 1 2 (by omega) (by omega)
    omega
   ·exact Or.inr fun i j a b ab => ((e α β i j ab (by omega)).2.1).2 h2
  ·exact Or.inl fun i j a b ab => ((e α β i j ab (by omega)).1).2 h1
 ·cases h : (c α β).2.2
  ·refine Or.inr fun i a => ?_
   have := (e α β i T a (by omega)).2.2
   simp only [h] at this
   exact Nat.le_of_not_lt (by simpa using this)
  ·exact Or.inl fun i a => ((e α β i T a (by omega)).2.2).2 h
lemma zone {k : ℕ} {P : Fin k → ℕ → ℕ} {T : ℕ} (h3 : 3 ≤ T)
  (H : ∀ α β, Lt T (P α) (P β) ∨ Gt T (P α) (P β))
  (Hs : ∀ α β, Ls T (P α) (P β) ∨ Ge T (P α) (P β))
  (f a1 a2 : Fin k) (hA : ∀ i, i < T → P a1 i ≤ P a2 i)
  (ho : Lt T (P a2) (P a1) ∨ Gt T (P a1) (P a2)) : Zn T (P f) (P a1) (P a2) := by
 rcases H f a1 with l1 | g1 <;> rcases H a2 f with l4 | g4
 ·rcases ho with ho | ho
  ·exact .inr (.inr (.inl ⟨ho, l1, l4⟩))
  ·have := i3 (kc (kc l1 l4) ho) hA h3; omega
 ·rcases H a1 f with l2 | g2
  ·have := i3 (kc (kc l1 g4) l2) hA h3
   rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
  ·rcases Hs f a1 with s | s
   ·exact .inl fun i j a b => by
     rcases lt_trichotomy i j with c | c | c
     ·exact l1 i j a b c
     ·subst c; exact s i a
     ·exact g2 j i b a c
   ·have := i3 (kc l1 g2) (sc hA s) h3
    rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
 ·rcases H f a2 with l3 | g3
  ·have := i3 (kc (kc g1 l4) l3) hA h3
   rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
  ·rcases Hs a2 f with s | s
   ·exact .inr (.inl fun i j a b => by
     rcases lt_trichotomy i j with c | c | c
     ·exact l4 i j a b c
     ·subst c; exact s i a
     ·exact g3 j i b a c)
   ·have := i3 (kc (kc g1 l4) g3) (sc hA s) h3
    rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
 ·rcases H f a2 with l3 | g3
  ·have := i3 (kc (kc g1 g4) l3) hA h3
   rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
  ·rcases H a1 f with l2 | g2
   ·have := i3 (kc (kc (kc g1 g4) g3) l2) hA h3
    rcases ho with ho | ho <;> · have := i3 ho hA h3; omega
   ·rcases ho with ho | ho
    ·have := i3 (kc (kc (kc (kc g1 g4) g3) g2) ho) hA h3; omega
    ·exact .inr (.inr (.inr ⟨ho, g3, g2⟩))
section build
variable {N m : ℕ} {C : ℕ → ℕ → Prop}
lemma Q6t (hC : Mat N C m) : ∀ n l r, r - l ≤ n → C l r → l < r →
  ∃ a b, l ≤ a ∧ b ≤ r ∧ a + 1 < b ∧ C a b ∧
   ∀ z z', a < z → z < b → C z z' → z' < a ∨ b < z' := by
 intro n
 induction n with
 | zero => intro l r h _ h'; omega
 | succ n ih =>
  intro l r h hc hl
  by_cases hz : ∃ z z', l < z ∧ z < r ∧ C z z' ∧ l ≤ z' ∧ z' ≤ r
  ·obtain ⟨z, z', h1, h2, h3, h4, h5⟩ := hz
   have e1 : z' ≠ l := fun e => by subst e; have := hC.un hc (hC.sy h3); omega
   have e2 : z' ≠ r := fun e => by subst e; have := hC.un (hC.sy hc) (hC.sy h3); omega
   rcases Nat.lt_or_gt_of_ne (hC.ne h3) with e | e
   ·obtain ⟨a, b, h⟩ := ih z z' (by omega) h3 e
    exact ⟨a, b, by omega, by omega, h.2.2⟩
   ·obtain ⟨a, b, h⟩ := ih z' z (by omega) (hC.sy h3) e
    exact ⟨a, b, by omega, by omega, h.2.2⟩
  ·refine ⟨l, r, le_rfl, le_rfl, ?_, hc, fun z z' a b c => ?_⟩
   ·by_contra h'
    have := hC.lt (hC.sy hc)
    exact hC.na hc (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
   ·by_contra h'; exact hz ⟨z, z', a, b, c, by omega, by omega⟩
lemma Q6z (m t : ℕ) : ∃ T, ∀ {N : ℕ} {C : ℕ → ℕ → Prop}, Mat N C m → ∀ l r : ℕ → ℕ,
  (∀ i, i < T → C (l i) (r i) ∧ l i < r i) → Lt T r l → PV N C t := by
 classical
 obtain ⟨T, hT⟩ := Qr (κ := Bool) (t + m + 2)
 refine ⟨T, fun {N C} hC l r h hl => ?_⟩
 have h' := fun i (hi : i < T) => Q6t hC _ _ _ le_rfl (h i hi).1 (h i hi).2
 choose! a b hab using h'
 obtain ⟨f, hf, hfT, k, hk⟩ := hT (fun i _ => decide (∀ z, a i < z → z < b i → ∃ z', C z z'))
 have hlt : ∀ i, i < T → b i < N := fun i hi => by
  have := hC.lt (hC.sy (h i hi).1); have := hab i hi; omega
 have hmono : ∀ i j, i < j → j < t + m + 2 → b (f i) < a (f j) := fun i j ij hj => by
  have := hl _ _ (hfT i (by omega)) (hfT j hj) (hf i j ij hj)
  have := hab _ (hfT i (by omega)); have := hab _ (hfT j hj); omega
 cases k
 ·exfalso
  have hb : ∀ i, i ≤ m → ∃ z, a (f i) < z ∧ z < b (f i) ∧ ¬ ∃ z', C z z' := fun i hi => by
   have := hk i (i + 1) (by omega) (by omega)
   simpa using this
  choose! z hz using hb
  obtain ⟨i, hi, y, hy⟩ := hC.tm z (fun i j ij hj e => by
    have := hz i (by omega); have := hz j hj; have := hmono i j ij (by omega); omega)
   (fun i hi => by have := hz i hi; have := hlt _ (hfT i (by omega)); omega)
  exact (hz i hi).2.2 ⟨y, hy⟩
 ·have r0 : ∀ v, v < N → rot N 0 v = v := fun v hv => Nat.mod_eq_of_lt hv
  refine ⟨0, fun i => a (f i), fun i => b (f i), fun i hi => ?_, fun i hi => ?_,
   fun i hi z hz h1 h2 => ?_⟩ <;> beta_reduce at *
  ·have h4 := hab _ (hfT i (by omega)); have := hlt _ (hfT i (by omega))
   rw [r0 _ (by omega), r0 _ (by omega)]; exact ⟨by omega, by omega, h4.2.2.2.1, by omega⟩
  ·have := hab _ (hfT i (by omega)); have := hlt _ (hfT i (by omega))
   have := hlt _ (hfT (i + 1) (by omega)); have := hab _ (hfT (i + 1) (by omega))
   rw [r0 _ (by omega), r0 _ (by omega)]; exact hmono i (i + 1) (by omega) (by omega)
  ·have h4 := hab _ (hfT i (by omega)); have := hlt _ (hfT i (by omega))
   rw [r0 _ (by omega), r0 _ hz] at h1; rw [r0 _ hz, r0 _ (by omega)] at h2
   have hg := hk i (i + 1) (by omega) (by omega)
   simp only [decide_eq_true_eq] at hg
   obtain ⟨z', hz'⟩ := hg z h1 h2
   have := hC.lt (hC.sy hz')
   refine ⟨z', hz', ?_⟩
   rw [r0 _ (by omega), r0 _ (by omega), r0 _ (by omega)]
   exact h4.2.2.2.2 z z' h1 h2 hz'
lemma bVn (m t : ℕ) : ∃ T0, ∀ {N : ℕ} {C : ℕ → ℕ → Prop}, Mat N C m → ∀ T, T0 ≤ T →
  ∀ u v A1 A2 : ℕ → ℕ, (∀ i, i < T → C (u i) (v i) ∧ A1 i ≤ u i ∧ u i ≤ A2 i) →
  ((Lt T A2 A1 ∧ Lt T v A1 ∧ Lt T A2 v) ∨ (Gt T A1 A2 ∧ Gt T v A2 ∧ Gt T A1 v)) →
  PV N C t := by
 obtain ⟨T0, h0⟩ := Q6z m t
 refine ⟨2 * T0 + 2, fun {N C} hC T hT u v A1 A2 h hn => ?_⟩
 have key : ∀ g : ℕ → ℕ, (∀ i, i < T0 → g i < T) → (∀ i j, i < T0 → j < T0 → i < j →
   max (u (g i)) (v (g i)) < min (u (g j)) (v (g j))) → PV N C t := fun g hg hgl => by
  refine h0 hC (fun i => min (u (g i)) (v (g i))) (fun i => max (u (g i)) (v (g i)))
   (fun i hi => ?_) hgl
  have := h _ (hg i hi)
  rcases Nat.lt_or_gt_of_ne (hC.ne this.1) with e | e
  ·rw [min_eq_left e.le, max_eq_right e.le]; exact ⟨this.1, e⟩
  ·rw [min_eq_right e.le, max_eq_left e.le]; exact ⟨hC.sy this.1, e⟩
 rcases hn with ⟨a, b, c⟩ | ⟨a, b, c⟩
 ·refine key (fun i => 2 * i + 1) (fun i hi => by omega) (fun i j hi hj ij => ?_)
  have := h (2 * i + 1) (by omega); have := h (2 * i + 2) (by omega)
  have := h (2 * j + 1) (by omega)
  have := a (2 * i + 1) (2 * i + 2) (by omega) (by omega) (by omega)
  have := a (2 * i + 2) (2 * j + 1) (by omega) (by omega) (by omega)
  have := b (2 * i + 1) (2 * i + 2) (by omega) (by omega) (by omega)
  have := c (2 * i + 2) (2 * j + 1) (by omega) (by omega) (by omega)
  omega
 ·refine key (fun i => 2 * T0 - 1 - 2 * i) (fun i hi => by omega) (fun i j hi hj ij => ?_)
  have := h (2 * T0 - 1 - 2 * i) (by omega); have := h (2 * T0 - 2 * j) (by omega)
  have := h (2 * T0 - 1 - 2 * j) (by omega)
  have := a (2 * T0 - 2 * j) (2 * T0 - 1 - 2 * i) (by omega) (by omega) (by omega)
  have := a (2 * T0 - 1 - 2 * j) (2 * T0 - 2 * j) (by omega) (by omega) (by omega)
  have := c (2 * T0 - 2 * j) (2 * T0 - 1 - 2 * i) (by omega) (by omega) (by omega)
  have := b (2 * T0 - 1 - 2 * j) (2 * T0 - 2 * j) (by omega) (by omega) (by omega)
  omega
lemma sh {t N : ℕ} {x x' y y' : ℕ → ℕ} (h0 : ∀ i, 0 < i → i < t → x 0 < x i)
  (hN : ∀ i, i < t → x i < N) (sd : Al t x' y ∨ Al t y' x) : ∃ s, (∀ i, i < t → s ≤ x i) ∧
   ((∀ i j, i < t → j < t → x' i < y j ∧ s ≤ y j) ∨ ∀ j, j < t → y' j < s) := by
 rcases sd with sd | sd
 ·exact ⟨0, fun i a => by omega, .inl fun i j a b => ⟨sd i j a b, by omega⟩⟩
 ·refine ⟨min (x 0) N, fun i a => ?_, .inr fun j b => ?_⟩
  ·rcases Nat.eq_zero_or_pos i with rfl | e
   ·omega
   ·have := h0 i e a; omega
  ·have := sd j 0 b (by omega); have := hN 0 (by omega); omega
lemma bN (hC : Mat N C m) {t : ℕ} (x x' y y' : ℕ → ℕ)
  (hc : ∀ i, i < t → C (x i) (y i) ∧ C (x' i) (y' i))
  (ho : ∀ i j, i < t → j < t → x i < x' i ∧ y i < y' i ∧ (i < j → x' i < x j ∧ y' j < y i))
  (sd : Al t x' y ∨ Al t y' x) : PN N C t := by
 obtain ⟨s, h0, h⟩ := sh (fun i e a => by have := ho 0 i (by omega) a; omega)
  (fun i a => hC.lt (hc i a).1) sd
 have hr := fun i (hi : i < t) => (⟨rv (c := N - s) (by omega) (hC.lt (hc i hi).1),
  rv (c := N - s) (by omega) (hC.lt (hc i hi).2),
  rv (c := N - s) (by omega) (hC.lt (hC.sy (hc i hi).1)),
  rv (c := N - s) (by omega) (hC.lt (hC.sy (hc i hi).2))⟩ : _ ∧ _ ∧ _ ∧ _)
 refine ⟨N - s, x, x', y, y', fun k hk => ?_, fun k hk => ?_⟩
 ·have := hr k hk; have := h0 k hk; have := ho k k hk hk
  have := h.imp (fun h => h k k hk hk) (fun h => h k hk)
  refine ⟨?_, ?_, ?_, ?_, (hc k hk).1, (hc k hk).2, ?_, ?_, ?_⟩ <;> omega
 ·obtain ⟨-, _, _, -⟩ := hr k (by omega); obtain ⟨_, -, -, _⟩ := hr (k + 1) hk
  have := h0 k (by omega); have := h0 (k + 1) hk
  have := h.imp (fun h => And.intro (h k k (by omega) (by omega)) (h k (k + 1) (by omega) hk))
   (fun h => And.intro (h k (by omega)) (h (k + 1) hk))
  have := ho k (k + 1) (by omega) hk; have := ho (k + 1) k hk (by omega)
  omega
lemma bT (hC : Mat N C m) {t : ℕ} (x x' y y' : ℕ → ℕ)
  (hc : ∀ i, i < t → C (x i) (y i) ∧ C (x' i) (y' i))
  (ho : ∀ i j, i < t → j < t → x i < x' i ∧ y' i < y i ∧ (i < j → x' i < x j ∧ y i < y' j))
  (sd : Al t x' y' ∨ Al t y x) : PT N C t := by
 obtain ⟨s, h0, h⟩ := sh (fun i e a => by have := ho 0 i (by omega) a; omega)
  (fun i a => hC.lt (hc i a).1) sd
 have hr := fun i (hi : i < t) => (⟨rv (c := N - s) (by omega) (hC.lt (hc i hi).1),
  rv (c := N - s) (by omega) (hC.lt (hc i hi).2),
  rv (c := N - s) (by omega) (hC.lt (hC.sy (hc i hi).1)),
  rv (c := N - s) (by omega) (hC.lt (hC.sy (hc i hi).2))⟩ : _ ∧ _ ∧ _ ∧ _)
 refine ⟨N - s, x, x', y, y', fun k hk => ?_, fun k hk => ?_, fun k l hk hl' => ?_⟩
 ·have := hr k hk; have := h0 k hk; have := ho k k hk hk
  have := h.imp (fun h => h k k hk hk) (fun h => h k hk)
  refine ⟨?_, ?_, ?_, ?_, (hc k hk).1, (hc k hk).2, ?_, ?_⟩ <;> omega
 ·obtain ⟨-, _, _, -⟩ := hr k (by omega); obtain ⟨_, -, -, _⟩ := hr (k + 1) hk
  have := h0 k (by omega); have := h0 (k + 1) hk
  have := h.imp (fun h => And.intro (h k k (by omega) (by omega)) (h k (k + 1) (by omega) hk))
   (fun h => And.intro (h k (by omega)) (h (k + 1) hk))
  have := ho k (k + 1) (by omega) hk; have := ho (k + 1) k hk (by omega)
  omega
 ·obtain ⟨-, _, -, -⟩ := hr k hk; obtain ⟨-, -, -, _⟩ := hr l hl'; have := h0 k hk
  have := ho k k hk hk; have := ho l l hl' hl'
  have := h.imp (fun h => h k l hk hl') (fun h => And.intro (h l hl') (h k hk))
  omega
lemma rng {t : ℕ} (ht : 1 ≤ t) (F : ℕ → ℕ) (hF : Lt t F F ∨ Gt t F F) :
  ∃ i0 j0, i0 < t ∧ j0 < t ∧ ∀ i, i < t → F i0 ≤ F i ∧ F i ≤ F j0 := by
 rcases hF with h | h
 ·exact ⟨0, t - 1, by omega, by omega, fun i hi => by have := h 0 i; have := h i (t - 1); grind⟩
 ·exact ⟨t - 1, 0, by omega, by omega, fun i hi => by have := h 0 i; have := h i (t - 1); grind⟩
lemma bZi (hC : Mat N C m) {t : ℕ} (ht : 1 ≤ t) (a z b e : ℕ → ℕ)
  (h : ∀ i, i < t → C (a i) (b i) ∧ C (z i) (e i) ∧ a i < z i) (ho : Lt t z a)
  (sb : Al t b a ∨ Al t z b) (se : Al t e a ∨ Al t z e) (sp : Al t b e ∨ Al t e b)
  (mb : Lt t b b ∨ Gt t b b) (me : Lt t e e ∨ Gt t e e) : PZ N C t := by
 have hl : ∀ i, i < t → a i < N ∧ z i < N ∧ b i < N ∧ e i < N ∧ a 0 ≤ a i ∧ a i < z i :=
  fun i hi => ⟨hC.lt (h i hi).1, hC.lt (h i hi).2.1, hC.lt (hC.sy (h i hi).1),
   hC.lt (hC.sy (h i hi).2.1), by
    rcases Nat.eq_zero_or_pos i with e | e
    ·subst e; exact le_rfl
    ·have := ho 0 i (by omega) hi e; have := (h 0 (by omega)).2.2; omega, (h i hi).2.2⟩
 have hr := fun i (hi : i < t) => (⟨rv (c := N - a 0) (by omega) (hl i hi).1,
  rv (c := N - a 0) (by omega) (hl i hi).2.1, rv (c := N - a 0) (by omega) (hl i hi).2.2.1,
  rv (c := N - a 0) (by omega) (hl i hi).2.2.2.1⟩ : _ ∧ _ ∧ _ ∧ _)
 have hm : ∀ g : ℕ → ℕ, (∀ i, i < t → g i < N) → (Al t g a ∨ Al t z g) → (Lt t g g ∨ Gt t g g) →
   Lt t (fun i => rot N (N - a 0) (g i)) (fun i => rot N (N - a 0) (g i)) ∨
   Gt t (fun i => rot N (N - a 0) (g i)) (fun i => rot N (N - a 0) (g i)) := fun g hg sb mb => by
  rcases sb with sb | sb <;> refine mb.imp (fun k i j hi hj ij => ?_) (fun k i j hi hj ij => ?_) <;>
  ·have := k i j hi hj ij; have := hl i hi; have := hl j hj
   have := rv (c := N - a 0) (by omega) (hg i hi); have := rv (c := N - a 0) (by omega) (hg j hj)
   have := sb i 0 hi ht; have := sb j 0 hj ht
   have := sb i i hi hi; have := sb j j hj hj; beta_reduce; omega
 have hb := hm b (fun i hi => (hl i hi).2.2.1) sb mb
 have he := hm e (fun i hi => (hl i hi).2.2.2.1) se me
 have hz : ∀ i j, i < t → j < t → rot N (N - a 0) (z i) < rot N (N - a 0) (b j) ∧
   rot N (N - a 0) (z i) < rot N (N - a 0) (e j) := fun i j hi hj => by
  have := hl i hi; have := hl j hj; obtain ⟨-, _, -, -⟩ := hr i hi; obtain ⟨-, -, _, _⟩ := hr j hj
  rcases sb with sb | sb <;> rcases se with se | se <;>
  ·have := sb j 0 hj ht; have := se j 0 hj ht
   have := sb j i hj hi; have := se j i hj hi; have := sb i j hi hj; have := se i j hi hj
   omega
 have hsp : (∀ i j, i < t → j < t → rot N (N - a 0) (b i) < rot N (N - a 0) (e j)) ∨
   (∀ i j, i < t → j < t → rot N (N - a 0) (e i) < rot N (N - a 0) (b j)) := by
  rcases sb with sb | sb <;> rcases se with se | se
  ·refine sp.imp (fun k i j hi hj => ?_) (fun k i j hi hj => ?_) <;>
   ·have := k i j hi hj; obtain ⟨-, -, _, _⟩ := hr i hi; obtain ⟨-, -, _, _⟩ := hr j hj
    have := sb i 0 hi ht; have := se j 0 hj ht
    have := sb j 0 hj ht; have := se i 0 hi ht; omega
  ·refine .inr fun i j hi hj => ?_
   have := hl i hi; have := hl j hj; obtain ⟨-, -, _, -⟩ := hr j hj; obtain ⟨-, -, -, _⟩ := hr i hi
   have := sb j 0 hj ht; have := se i i hi hi; omega
  ·refine .inl fun i j hi hj => ?_
   have := hl i hi; have := hl j hj; obtain ⟨-, -, _, -⟩ := hr i hi; obtain ⟨-, -, -, _⟩ := hr j hj
   have := se j 0 hj ht; have := sb i i hi hi; omega
  ·refine sp.imp (fun k i j hi hj => ?_) (fun k i j hi hj => ?_) <;>
   ·have := k i j hi hj; have := hl i hi; have := hl j hj
    obtain ⟨-, -, _, _⟩ := hr i hi; obtain ⟨-, -, _, _⟩ := hr j hj
    have := sb i i hi hi; have := se j j hj hj
    have := sb j j hj hj; have := se i i hi hi; omega
 obtain ⟨i2, j2, hi2, hj2, h2⟩ := rng ht _ hb
 obtain ⟨i3, j3, hi3, hj3, h3⟩ := rng ht _ he
 refine ⟨N - a 0, rot N (N - a 0) (z (t - 1)), _, _, _, _, a, z, b, e, (hz _ _ (by omega) hi2).1,
  (hz _ _ (by omega) hi3).2, hsp.imp (fun k => k _ _ hj2 hi3) (fun k => k _ _ hj3 hi2),
  fun i hi => ?_, fun i hi => ?_,
  hb.imp (fun k i hi => k i (i + 1) (by omega) hi (by omega))
   (fun k i hi => k i (i + 1) (by omega) hi (by omega)),
  he.imp (fun k i hi => k i (i + 1) (by omega) hi (by omega))
   (fun k i hi => k i (i + 1) (by omega) hi (by omega))⟩
 ·have := hl i hi; have := hl (t - 1) (by omega); obtain ⟨_, _, -, -⟩ := hr i hi
  obtain ⟨-, _, -, -⟩ := hr (t - 1) (by omega)
  have : z i ≤ z (t - 1) := by
   rcases (by omega : i < t - 1 ∨ i = t - 1) with e | rfl
   ·have := ho i (t - 1) hi (by omega) e; omega
   ·exact le_rfl
  refine ⟨?_, ?_, ?_, ?_, (h i hi).1, (h i hi).2.1, ?_, ?_, (h2 i hi).1, (h2 i hi).2,
   (h3 i hi).1, (h3 i hi).2⟩ <;> omega
 ·have := hl i (by omega); have := hl (i + 1) hi; obtain ⟨-, _, -, -⟩ := hr i (by omega)
  obtain ⟨_, -, -, -⟩ := hr (i + 1) hi; have := ho i (i + 1) (by omega) hi (by omega)
  omega
lemma rs {t T : ℕ} {R : ℕ → ℕ → Prop} (h : t ≤ T) (k : ∀ i j, i < T → j < T → R i j) :
 ∀ i j, i < t → j < t → R i j := fun i j _ _ => k i j (by omega) (by omega)
lemma rr {t T : ℕ} {R : ℕ → ℕ → Prop} (h : t ≤ T) (k : ∀ i j, i < T → j < T → R i j) :
 ∀ i j, i < t → j < t → R (t - 1 - i) (t - 1 - j) := fun _ _ _ _ => k _ _ (by omega) (by omega)
lemma rf {t T : ℕ} {R : ℕ → ℕ → Prop} (h : t ≤ T) (k : ∀ i j, i < T → j < T → i < j → R i j) :
  ∀ i j, i < t → j < t → i < j → R (t - 1 - j) (t - 1 - i) :=
 fun _ _ _ _ _ => k _ _ (by omega) (by omega) (by omega)
lemma bZ (hC : Mat N C m) {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (a z b e : ℕ → ℕ)
  (h : ∀ i, i < T → C (a i) (b i) ∧ C (z i) (e i) ∧ a i < z i) (ho : Lt T z a ∨ Gt T a z)
  (sb : Al T b a ∨ Al T z b) (se : Al T e a ∨ Al T z e) (sp : Al T b e ∨ Al T e b)
  (mb : Lt T b b ∨ Gt T b b) (me : Lt T e e ∨ Gt T e e) : PZ N C t := by
 rcases ho with ho | ho
 ·exact bZi hC ht a z b e (fun i hi => h i (by omega)) (rs htT ho) (sb.imp (rs htT) (rs htT))
   (se.imp (rs htT) (rs htT)) (sp.imp (rs htT) (rs htT)) (mb.imp (rs htT) (rs htT))
   (me.imp (rs htT) (rs htT))
 ·exact bZi hC ht (fun i => a (t - 1 - i)) (fun i => z (t - 1 - i)) (fun i => b (t - 1 - i))
   (fun i => e (t - 1 - i)) (fun i hi => h _ (by omega)) (rf htT ho)
   (sb.imp (rr htT) (rr htT)) (se.imp (rr htT) (rr htT)) (sp.imp (rr htT) (rr htT))
   (mb.symm.imp (rf htT) (rf htT)) (me.symm.imp (rf htT) (rf htT))
lemma core (hC : Mat N C m) {t T T0 : ℕ} (ht : 1 ≤ t)
  (hV : ∀ T, T0 ≤ T → ∀ u v A1 A2 : ℕ → ℕ,
   (∀ i, i < T → C (u i) (v i) ∧ A1 i ≤ u i ∧ u i ≤ A2 i) →
   ((Lt T A2 A1 ∧ Lt T v A1 ∧ Lt T A2 v) ∨ (Gt T A1 A2 ∧ Gt T v A2 ∧ Gt T A1 v)) → PV N C t)
  (hT : T0 ≤ T ∧ t + 2 ≤ T ∧ m + 1 ≤ T ∧ 3 ≤ T) (P : Fin 6 → ℕ → ℕ)
  (H : ∀ α β, Lt T (P α) (P β) ∨ Gt T (P α) (P β))
  (Hs : ∀ α β, Ls T (P α) (P β) ∨ Ge T (P α) (P β))
  (h0 : ∀ i, i < T → P 1 i = P 0 i + 1 ∧ P 4 i = min (P 2 i) (P 3 i) + 1 ∧
   P 2 i + 1 ≠ P 3 i ∧ P 3 i + 1 ≠ P 2 i ∧ P 2 i ≠ P 3 i)
  (hc : ∀ i, i < T → C (P 0 i) (P 2 i) ∧ C (P 1 i) (P 3 i))
  (hy : ∀ i, i < T → C (P 4 i) (P 5 i) ∨ (P 5 i = P 4 i ∧ ∀ z, ¬ C (P 4 i) z))
  (hp : Lt T (P 1) (P 0)) : PV N C t ∨ PN N C t ∨ PT N C t ∨ PZ N C t := by
 obtain ⟨hT0, hT2, hTm, h3⟩ := hT
 have S : ∀ i, i < T → P 1 i = P 0 i + 1 := fun i a => (h0 i a).1
 have hyC : ∀ i, i < T → C (P 4 i) (P 5 i) := by
  rcases Hs 4 5 with s | s
  ·exact fun i a => (hy i a).resolve_right fun e => by have := s i a; omega
  rcases Hs 5 4 with s' | s'
  ·exact fun i a => (hy i a).resolve_right fun e => by have := s' i a; omega
  exfalso
  obtain ⟨i, hi, y, hyy⟩ := hC.tm (P 4) (fun i j ij hj => by
    rcases H 4 4 with k | k <;> · have := k i j (by omega) (by omega) ij; omega)
   (fun i hi => by
    have := h0 i (by omega); have := hC.lt (hC.sy (hc i (by omega)).1)
    have := hC.lt (hC.sy (hc i (by omega)).2); omega)
  rcases hy i (by omega) with e | e
  ·have := hC.ne e; have := s i (by omega); have := s' i (by omega); omega
  ·exact e.2 y hyy
 have hyp : ∀ i, i < T → P 5 i ≠ P 0 i ∧ P 5 i ≠ P 1 i := fun i a =>
  ⟨fun e => by have := hC.un (hc i a).1 (e ▸ hC.sy (hyC i a)); have := h0 i a; omega,
   fun e => by have := hC.un (hc i a).2 (e ▸ hC.sy (hyC i a)); have := h0 i a; omega⟩
 have kz : ∀ (f a1 a2 : Fin 6) (U : ℕ → ℕ), (∀ i, i < T → P a1 i ≤ P a2 i) →
   (Lt T (P a2) (P a1) ∨ Gt T (P a1) (P a2)) →
   (∀ i, i < T → C (U i) (P f i) ∧ P a1 i ≤ U i ∧ U i ≤ P a2 i) →
   (Al T (P f) (P a1) ∨ Al T (P a2) (P f)) ∨ PV N C t := fun f a1 a2 U hA ho hU => by
  rcases zone h3 H Hs f a1 a2 hA ho with a | a | a | a
  exacts [.inl (.inl a), .inl (.inr a), .inr (hV T hT0 U _ _ _ hU (.inl a)),
   .inr (hV T hT0 U _ _ _ hU (.inr a))]
 have hA : ∀ i, i < T → P 0 i ≤ P 1 i := fun i a => by have := S i a; omega
 refine (kz 2 0 1 (P 0) hA (.inl hp)
  fun i hi => ⟨(hc i hi).1, le_rfl, by have := S i hi; omega⟩).elim (fun hq => ?_) .inl
 refine (kz 3 0 1 (P 1) hA (.inl hp)
  fun i hi => ⟨(hc i hi).2, by have := S i hi; omega, le_rfl⟩).elim (fun hq' => ?_) .inl
 have bz : Al T (P 2) (P 3) ∨ Al T (P 3) (P 2) → PV N C t ∨ PN N C t ∨ PT N C t ∨ PZ N C t := fun sp =>
  .inr (.inr (.inr (bZ hC ht (by omega) (P 0) (P 1) (P 2) (P 3)
   (fun i hi => ⟨(hc i hi).1, (hc i hi).2, by have := S i hi; omega⟩) (.inl hp) hq hq' sp
   (H 2 2) (H 3 3))))
 rcases zone h3 H Hs 2 3 3 (fun _ _ => le_rfl) (H 3 3) with a | a | ⟨o, a, b⟩ | ⟨o, a, b⟩
 ·exact bz (.inl a)
 ·exact bz (.inr a)
 all_goals
  have lay : (Lt T (P 2) (P 3) ∧ Lt T (P 3) (P 2) ∨ Gt T (P 2) (P 3) ∧ Gt T (P 3) (P 2)) →
    (Al T (P 2) (P 0) ∧ Al T (P 3) (P 0)) ∨ (Al T (P 1) (P 2) ∧ Al T (P 1) (P 3)) := fun x => by
   rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;>
    first | exact .inl ⟨hq, hq'⟩ | exact .inr ⟨hq, hq'⟩ |
     (rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;>
      have := i3 (kc (kc (kc a b) (alk hq)) (alk hq')) (sc (sc S (als hq)) (als hq')) h3 <;> omega)
  have K := kc (kc (kc hp a) b) o
 ·have lay := lay (.inl ⟨a, b⟩)
  rcases Hs 2 3 with s | s
  ·have S4 : ∀ i, i < T → P 1 i = P 0 i + 1 ∧ P 4 i = P 2 i + 1 ∧ P 4 i < P 3 i := fun i hi => by
    have := h0 i hi; have := s i hi; omega
   have hxq : Lt T (P 4) (P 2) := fun i j hi hj ij => by
    have := b i j hi hj ij; have := S4 i hi; omega
   refine (kz 5 2 4 (P 4) (fun i a => by have := S4 i a; omega) (.inl hxq)
    fun i hi => ⟨hyC i hi, by have := S4 i hi; omega, le_rfl⟩).elim (fun se => ?_) .inl
   have zl : (Al T (P 0) (P 5) ∨ Al T (P 5) (P 0)) → PZ N C t := fun sp =>
    bZ hC ht (by omega) (P 2) (P 4) (P 0) (P 5)
     (fun i hi => ⟨hC.sy (hc i hi).1, hyC i hi, by have := S4 i hi; omega⟩) (.inl hxq)
     (lay.symm.imp (fun l i j hi hj => by have := l.1 i j hi hj; have := S4 i hi; omega)
      (fun l i j hi hj => by have := l.2 i j hi hj; have := S4 i hi; omega))
     se sp (H 0 0) (H 5 5)
   rcases zone h3 H Hs 5 0 1 (fun i a => by have := S i a; omega) (.inl hp) with
    c | c | ⟨_, c, d⟩ | ⟨c, _, _⟩
   ·exact .inr (.inr (.inr (zl (.inr c))))
   ·exact .inr (.inr (.inr (zl (.inl fun i j hi hj => by
     have := c i j hi hj; have := S i hi; omega))))
   ·have K5 := kc (kc K c) d
    rcases Hs 5 0 with s5 | s5
    ·refine .inr (.inr (.inl (bT hC (fun i => P 5 (i + 1)) (fun i => P 0 (i + 1))
      (fun i => P 4 (i + 1)) (fun i => P 2 (i + 1))
      (fun i hi => ⟨hC.sy (hyC _ (by omega)), (hc _ (by omega)).1⟩)
      (ob P K5 (sc S4 s5) hT2 (by intros; omega)) ?_)))
     refine lay.symm.imp ?_ ?_ <;> exact fun l =>
      ob P (kc K5 (kc (alk l.1) (alk l.2))) (sc (sc S4 s5) (sc (als l.1) (als l.2)))
       hT2 (by intros; beta_reduce; omega)
    ·have s6 : ∀ i, i < T → P 1 i < P 5 i := fun i hi => by
      have := s5 i hi; have := hyp i hi; have := S i hi; omega
     refine .inr (.inr (.inl (bT hC (fun i => P 1 (i + 1)) (fun i => P 5 (i + 1))
      (fun i => P 3 (i + 1)) (fun i => P 4 (i + 1))
      (fun i hi => ⟨(hc _ (by omega)).2, hC.sy (hyC _ (by omega))⟩)
      (ob P K5 (sc S4 s6) hT2 (by intros; omega)) ?_)))
     refine lay.symm.imp ?_ ?_ <;> exact fun l =>
      ob P (kc K5 (kc (alk l.1) (alk l.2))) (sc (sc S4 s6) (sc (als l.1) (als l.2)))
       hT2 (by intros; beta_reduce; omega)
   ·have := i3 (kc hp c) S h3; omega
  ·have S2 := sc (sc S s) fun i hi => (h0 i hi).2.2.2.2
   refine .inr (.inr (.inl (bT hC (fun i => P 0 (i + 1)) (fun i => P 1 (i + 1))
    (fun i => P 2 (i + 1)) (fun i => P 3 (i + 1)) (fun i hi => hc _ (by omega))
    (ob P K S2 hT2 (by intros; omega)) ?_)))
   refine lay.symm.imp ?_ ?_ <;> exact fun l =>
    ob P (kc K (kc (alk l.1) (alk l.2))) (sc S2 (sc (als l.1) (als l.2)))
     hT2 (by intros; beta_reduce; omega)
 ·have lay := lay (.inr ⟨a, b⟩)
  rcases Hs 2 3 with s | s
  ·have S2 := sc S s
   refine .inr (.inl (bN hC (fun i => P 0 (i + 1)) (fun i => P 1 (i + 1))
    (fun i => P 2 (i + 1)) (fun i => P 3 (i + 1)) (fun i hi => hc _ (by omega))
    (ob P K S2 hT2 (by intros; omega)) ?_))
   refine lay.symm.imp ?_ ?_ <;> exact fun l =>
    ob P (kc K (kc (alk l.1) (alk l.2))) (sc S2 (sc (als l.1) (als l.2)))
     hT2 (by intros; beta_reduce; omega)
  ·have S4 : ∀ i, i < T → P 1 i = P 0 i + 1 ∧ P 4 i = P 3 i + 1 ∧ P 4 i < P 2 i := fun i hi => by
    have := h0 i hi; have := s i hi; omega
   have hxq : Gt T (P 3) (P 4) := fun i j hi hj ij => by
    have := b i j hi hj ij; have := S4 j hj; omega
   refine (kz 5 3 4 (P 4) (fun i a => by have := S4 i a; omega) (.inr hxq)
    fun i hi => ⟨hyC i hi, by have := S4 i hi; omega, le_rfl⟩).elim (fun se => ?_) .inl
   have zl : (Al T (P 1) (P 5) ∨ Al T (P 5) (P 1)) → PZ N C t := fun sp =>
    bZ hC ht (by omega) (P 3) (P 4) (P 1) (P 5)
     (fun i hi => ⟨hC.sy (hc i hi).2, hyC i hi, by have := S4 i hi; omega⟩) (.inr hxq)
     (lay.symm.imp (fun l => l.2)
      (fun l i j hi hj => by have := l.1 i j hi hj; have := S4 i hi; have := S4 j hj; omega))
     se sp (H 1 1) (H 5 5)
   rcases zone h3 H Hs 5 0 1 (fun i a => by have := S i a; omega) (.inl hp) with
    c | c | ⟨_, c, d⟩ | ⟨c, _, _⟩
   ·exact .inr (.inr (.inr (zl (.inr fun i j hi hj => by
     have := c i j hi hj; have := S j hj; omega))))
   ·exact .inr (.inr (.inr (zl (.inl c))))
   ·have K5 := kc (kc K c) d
    rcases Hs 5 0 with s5 | s5
    ·refine .inr (.inl (bN hC (fun i => P 5 (i + 1)) (fun i => P 0 (i + 1))
      (fun i => P 4 (i + 1)) (fun i => P 2 (i + 1))
      (fun i hi => ⟨hC.sy (hyC _ (by omega)), (hc _ (by omega)).1⟩)
      (ob P K5 (sc S4 s5) hT2 (by intros; omega)) ?_))
     refine lay.symm.imp ?_ ?_ <;> exact fun l =>
      ob P (kc K5 (kc (alk l.1) (alk l.2))) (sc (sc S4 s5) (sc (als l.1) (als l.2)))
       hT2 (by intros; beta_reduce; omega)
    ·have s6 : ∀ i, i < T → P 1 i < P 5 i := fun i hi => by
      have := s5 i hi; have := hyp i hi; have := S i hi; omega
     refine .inr (.inl (bN hC (fun i => P 1 (i + 1)) (fun i => P 5 (i + 1))
      (fun i => P 3 (i + 1)) (fun i => P 4 (i + 1))
      (fun i hi => ⟨(hc _ (by omega)).2, hC.sy (hyC _ (by omega))⟩)
      (ob P K5 (sc S4 s6) hT2 (by intros; omega)) ?_))
     refine lay.symm.imp ?_ ?_ <;> exact fun l =>
      ob P (kc K5 (kc (alk l.1) (alk l.2))) (sc (sc S4 s6) (sc (als l.1) (als l.2)))
       hT2 (by intros; beta_reduce; omega)
   ·have := i3 (kc hp c) S h3; omega
end build
lemma Q6e (m t : ℕ) (ht : 1 ≤ t) : ∃ G, ∀ (N : ℕ) (C : ℕ → ℕ → Prop), Mat N C m →
  ∀ a : ℕ → ℕ, (∀ i j, i < j → j < G → a i < a j) →
  (∀ i, i < G → a i < N ∧ ¬ ∃ p' q', C (a i) p' ∧ C ((a i + 1) % N) q' ∧ p' ≠ (a i + 1) % N ∧
   (q' = (p' + 1) % N ∨ p' = (q' + 1) % N)) → PV N C t ∨ PN N C t ∨ PT N C t ∨ PZ N C t := by
 classical
 obtain ⟨T0, hV⟩ := bVn m t
 obtain ⟨R, hR⟩ := hom 6 (T0 + t + m + 3) (by omega)
 obtain ⟨G, hG⟩ := Qr (κ := Bool × Bool) (2 * R + m + 2)
 refine ⟨G, fun N C hC a ha hns => ?_⟩
 obtain ⟨f1, hf1, hf1G, k, hk⟩ := hG (fun i _ =>
  (decide (∃ z, C (a i) z), decide (∃ z, C (a i + 1) z)))
 have hinc : ∀ i j, i < j → j < 2 * R + m + 2 → a (f1 i) < a (f1 j) := fun i j ij hj =>
  ha _ _ (hf1 i j ij hj) (hf1G j hj)
 have hN : ∀ i, i < 2 * R + m + 1 → a (f1 i) + 1 < N := fun i hi => by
  have := hinc i (i + 1) (by omega) (by omega); have := (hns _ (hf1G (i + 1) (by omega))).1; omega
 have hm : ∀ (g : ℕ → ℕ) (b : Bool), (∀ i, i < 2 * R + m + 1 → decide (∃ z, C (g i) z) = b) →
   (∀ i j, i < j → j ≤ m → g i ≠ g j) → (∀ i, i ≤ m → g i < N) →
   ∀ i, i < 2 * R + m + 1 → ∃ z, C (g i) z := fun g b hb hne hN => by
  by_contra! h
  obtain ⟨i0, hi0, h0⟩ := h
  obtain ⟨i, hi, y, hy⟩ := hC.tm g hne hN
  have := (hb i0 hi0).trans (hb i (by omega)).symm
  simp [h0] at this
  exact this y hy
 have hm1 := hm (fun i => a (f1 i)) k.1
  (fun i hi => by rw [← hk i (i + 1) (by omega) (by omega)])
  (fun i j ij hj => (hinc i j ij (by omega)).ne) (fun i hi => (hns _ (hf1G i (by omega))).1)
 have hm2 := hm (fun i => a (f1 i) + 1) k.2
  (fun i hi => by rw [← hk i (i + 1) (by omega) (by omega)])
  (fun i j ij hj => by have := hinc i j ij (by omega); omega)
  (fun i hi => by have := hN i (by omega); omega)
 choose! q0 hq0 using hm1
 choose! q0' hq0' using hm2
 obtain ⟨p, q, q', hp, hq, hq'⟩ : ∃ p q q' : ℕ → ℕ, (∀ i, p i = a (f1 (2 * i))) ∧
   (∀ i, q i = q0 (2 * i)) ∧ ∀ i, q' i = q0' (2 * i) :=
  ⟨_, _, _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
 obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ i, x i = min (q i) (q' i) + 1 := ⟨_, fun _ => rfl⟩
 obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, ∀ i, C (x i) (y i) ∨ (y i = x i ∧ ∀ z, ¬ C (x i) z) :=
  ⟨fun i => if h : ∃ z, C (x i) z then h.choose else x i, fun i => by
   by_cases h : ∃ z, C (x i) z
   ·left; simp only [dif_pos h]; exact h.choose_spec
   ·right; simp only [dif_neg h]; exact ⟨trivial, fun z hz => h ⟨z, hz⟩⟩⟩
 have hc : ∀ i, i < R → C (p i) (q i) ∧ C (p i + 1) (q' i) := fun i hi => by
  rw [hp, hq, hq']; exact ⟨hq0 _ (by omega), hq0' _ (by omega)⟩
 have hp2 : ∀ i j, i < j → j < R → p i + 1 < p j := fun i j ij hj => by
  have := hinc (2 * i) (2 * i + 1) (by omega) (by omega)
  have := hinc (2 * i + 1) (2 * j) (by omega) (by omega); rw [hp, hp]; omega
 have hpi : ∀ i j, i < R → j < R → i ≠ j → p i ≠ p j ∧ p i ≠ p j + 1 := fun i j hi hj ij => by
  have := hp2 i j; have := hp2 j i; omega
 have hna : ∀ i, i < R → q i + 1 ≠ q' i ∧ q' i + 1 ≠ q i ∧ q i ≠ q' i := fun i hi => by
  have hn := (hns _ (hf1G (2 * i) (by omega))).2
  have hl := hN (2 * i) (by omega)
  rw [Nat.mod_eq_of_lt hl, ← hp] at hn
  have h1 := (hc i hi).1; have h2 := (hc i hi).2
  have := hC.lt (hC.sy h1); have := hC.lt (hC.sy h2)
  have e0 : q i ≠ p i + 1 := by have := hC.na h1; rwa [hp, Nat.mod_eq_of_lt hl, ← hp] at this
  refine ⟨fun e => hn ⟨_, _, h1, h2, e0, .inl ?_⟩, fun e => hn ⟨_, _, h1, h2, e0, .inr ?_⟩,
   fun e => ?_⟩
  ·rw [Nat.mod_eq_of_lt (by omega)]; omega
  ·rw [Nat.mod_eq_of_lt (by omega)]; omega
  ·have := hC.un (hC.sy h1) (e ▸ hC.sy h2); omega
 have hqi : ∀ i j, i < R → j < R → i ≠ j → q i ≠ q j ∧ q' i ≠ q' j ∧ q i ≠ q' j := fun i j hi hj ij =>
  ⟨fun e => (hpi i j hi hj ij).1 (hC.un (hC.sy (hc i hi).1) (e ▸ hC.sy (hc j hj).1)),
   fun e => (hpi i j hi hj ij).1 (by
    have := hC.un (hC.sy (hc i hi).2) (e ▸ hC.sy (hc j hj).2); omega),
   fun e => (hpi i j hi hj ij).2 (hC.un (hC.sy (hc i hi).1) (e ▸ hC.sy (hc j hj).2))⟩
 have hxi : ∀ i j, i < R → j < R → x i = x j → i = j := fun i j hi hj e => by
  by_contra ij
  have := hqi i j hi hj ij; have := hqi j i hj hi (Ne.symm ij); have := hx i; have := hx j; omega
 have inj : ∀ α i j, i < R → j < R → ![p, fun i => p i + 1, q, q', x, y] α i =
   ![p, fun i => p i + 1, q, q', x, y] α j → i = j := by
  intro α i j hi hj
  have := hpi i j hi hj; have := hqi i j hi hj; have := hxi i j hi hj
  fin_cases α <;> simp <;> try omega
  ·intro e
   rcases hy i with a1 | a1 <;> rcases hy j with a2 | a2
   ·exact hxi i j hi hj (hC.un (hC.sy a1) (e ▸ hC.sy a2))
   ·exact absurd (hC.sy (a2.1 ▸ e ▸ a1)) (a2.2 _)
   ·exact absurd (hC.sy (a1.1 ▸ e.symm ▸ a2)) (a1.2 _)
   ·exact hxi i j hi hj (by rw [← a1.1, ← a2.1, e])
 obtain ⟨f, hf, hfR, H, Hs⟩ := hR _ inj
 exact core hC ht (hV hC) ⟨by omega, by omega, by omega, by omega⟩
  (fun α i => ![p, fun i => p i + 1, q, q', x, y] α (f i)) H Hs
  (fun i hi => ⟨rfl, hx _, (hna _ (hfR i hi)).1, (hna _ (hfR i hi)).2.1, (hna _ (hfR i hi)).2.2⟩)
  (fun i hi => hc _ (hfR i hi)) (fun i hi => hy _)
  (fun i j hi hj ij => hp2 _ _ (hf i j ij hj) (hfR j hj))
section tr
variable {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
lemma Q2a {x x' : ℕ} {b b' : Bool} (hx : x < w) (hx' : x' < w)
  (h : tpos w (x, b) = tpos w (x', b')) : x = x' ∧ b = b' := by
 unfold tpos at h; cases b <;> cases b' <;> simp at h ⊢ <;> omega
lemma Q6p {x : ℕ} {b : Bool} (hx : x < w) : tpos w (x, b) < 2 * w := by
 unfold tpos; cases b <;> simp <;> omega
lemma Q7b (x : ℕ) (hx : x < w) (h : ∃ z, z < w ∧ u z = u x ∧ r x < r z) : ∃ y, Nxt w u r x y := by
 obtain ⟨z, hz⟩ := h
 obtain ⟨y, hy, hm⟩ := Finset.exists_min_image
  ((Finset.range w).filter fun z => u z = u x ∧ r x < r z) r ⟨z, by simpa using hz⟩
 simp at hy
 exact ⟨y, hx, hy.1, hy.2.1.symm, hy.2.2, fun z hz hu hr => by
  have := hm z (by simp [hz, hu, hr.1]); omega⟩
lemma Q7c (y : ℕ) (hy : y < w) (h : ∃ z, z < w ∧ u z = u y ∧ r z < r y) : ∃ x, Nxt w u r x y := by
 obtain ⟨z, hz⟩ := h
 obtain ⟨x, hx, hm⟩ := Finset.exists_max_image
  ((Finset.range w).filter fun z => u z = u y ∧ r z < r y) r ⟨z, by simpa using hz⟩
 simp at hx
 exact ⟨x, hx.1, hy, hx.2.1, hx.2.2, fun z hz hu hr => by
  have := hm z (by simp [hz, hu.trans hx.2.1, hr.2]); omega⟩
lemma Q78 (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y)
  (hP : ¬ ∃ p, p < 2 * w ∧ ChordP w u d r p ((p + 1) % (2 * w))) :
  Mat (2 * w) (ChordP w u d r) (2 * n) := by
 have lt : ∀ {p q}, ChordP w u d r p q → p < 2 * w := by
  rintro p q ⟨x, y, h, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
  exacts [Q6p h.1, Q6p h.2.1]
 have sy : ∀ {p q}, ChordP w u d r p q → ChordP w u d r q p := fun ⟨x, y, h, o⟩ => ⟨x, y, h, o.symm⟩
 have su : ∀ {x y y'}, Nxt w u r x y → Nxt w u r x y' → y = y' :=
  fun {x y y'} ⟨_, hy, hu, hr, hn⟩ ⟨_, hy', hu', hr', hn'⟩ => by
  by_contra e
  have := hinj y y' hy hy' e (hu.symm.trans hu'); have := hn y' hy' hu'.symm
  have := hn' y hy hu.symm; omega
 have pu : ∀ {x x' y}, Nxt w u r x y → Nxt w u r x' y → x = x' :=
  fun {x x' y} ⟨hx, _, hu, hr, hn⟩ ⟨hx', _, hu', hr', hn'⟩ => by
  by_contra e
  have := hinj x x' hx hx' e (hu.trans hu'.symm); have := hn x' hx' (hu'.trans hu.symm)
  have := hn' x hx (hu.trans hu'.symm); omega
 refine ⟨sy, ?_, lt, ?_, fun {p q} h e => hP ⟨p, lt h, e ▸ h⟩, ?_⟩
 ·rintro p q q' ⟨x, y, h, o⟩ ⟨x', y', h', o'⟩
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o' with ⟨e, rfl⟩ | ⟨rfl, e⟩
  ·obtain ⟨rfl, -⟩ := Q2a h.1 h'.1 e
   rw [su h h']
  ·obtain ⟨rfl, e'⟩ := Q2a h.1 h'.2.1 e
   simp at e'
  ·obtain ⟨rfl, e'⟩ := Q2a h.2.1 h'.1 e
   simp at e'
  ·obtain ⟨rfl, -⟩ := Q2a h.2.1 h'.2.1 e
   rw [pu h h']
 ·rintro p q ⟨x, y, h, o⟩ e
  have : x = y := by
   rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   ·exact (Q2a h.1 h.2.1 e).1
   ·exact (Q2a h.1 h.2.1 e.symm).1
  subst this; have := h.2.2.2.1; omega
 ·intro s hs hsl
  by_contra! hcon
  have hW : ∀ p, p < 2 * w → ∃ x b, x < w ∧ p = tpos w (x, b) := fun p hp => by
   rcases Nat.lt_or_ge p w with e | e
   ·exact ⟨p, true, e, by simp [tpos]⟩
   ·exact ⟨2 * w - 1 - p, false, by omega, by simp [tpos]; omega⟩
  choose! W B hW using hW
  obtain ⟨i, hi, j, hj, ij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
   (s := Finset.range (2 * n + 1)) (t := (Finset.univ : Finset (Fin n × Bool)))
   (f := fun i => (u (W (s i)), decide (B (s i) = d (W (s i))))) (by simp; omega)
   (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_range] at hi hj
  have hi' := hW _ (hsl i (by omega)); have hj' := hW _ (hsl j (by omega))
  simp only [Prod.mk.injEq, decide_eq_decide] at e
  have sij : s i ≠ s j := by
   rcases Nat.lt_or_gt_of_ne ij with c | c
   ·exact hs i j c (by omega)
   ·exact (hs j i c (by omega)).symm
  have b1 : ∀ a b c : Bool, (a = c ↔ b = c) → a = b := by decide
  have b2 : ∀ a c : Bool, ¬ a = c → a = !c := by decide
  have xx : W (s i) ≠ W (s j) := fun ex => sij (hi'.2.trans (by
   have := e.2; rw [ex] at this
   rw [ex, b1 _ _ _ this]; exact hj'.2.symm))
  have hr := hinj _ _ hi'.1 hj'.1 xx e.1
  have key : ∀ i j, i ≤ 2 * n → j ≤ 2 * n → W (s i) < w → W (s j) < w →
    s i = tpos w (W (s i), B (s i)) → s j = tpos w (W (s j), B (s j)) →
    u (W (s i)) = u (W (s j)) → (B (s i) = d (W (s i)) ↔ B (s j) = d (W (s j))) →
    r (W (s i)) < r (W (s j)) → False := fun i j hi hj wi wj ei ej eu eb er => by
   by_cases hb : B (s i) = d (W (s i))
   ·obtain ⟨y, hy⟩ := Q7b (u := u) (r := r) _ wi ⟨_, wj, eu.symm, er⟩
    exact hcon i hi _ ⟨_, y, hy, .inl ⟨by rw [← hb]; exact ei, rfl⟩⟩
   ·obtain ⟨x, hx⟩ := Q7c (u := u) (r := r) _ wj ⟨_, wi, eu, er⟩
    have hb' := b2 _ _ (eb.not.1 hb)
    exact hcon j hj _ ⟨x, _, hx, .inr ⟨rfl, by rw [← hb']; exact ej⟩⟩
  rcases Nat.lt_or_gt_of_ne hr with c | c
  ·exact key i j (by omega) (by omega) hi'.1 hj'.1 hi'.2 hj'.2 e.1 e.2 c
  ·exact key j i (by omega) (by omega) hj'.1 hi'.1 hj'.2 hi'.2 e.1.symm e.2.symm c
end tr
theorem Q5l (n t : ℕ) (ht : 1 ≤ t) :
  ∃ g : ℕ, ∀ (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
   (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) →
   (∃ A : Finset ℕ, A.card ≤ g ∧ ∀ p, p < 2 * w → p ∉ A → Smooth w u d r p) ∨
   (∃ p, p < 2 * w ∧ ChordP w u d r p ((p + 1) % (2 * w))) ∨
   PatV w u d r t ∨ PatNC w u d r t ∨ PatTNC w u d r t ∨ PatZ w u d r t := by
 classical
 obtain ⟨G, hG⟩ := Q6e (2 * n) t ht
 refine ⟨G, fun w u d r hinj => ?_⟩
 by_cases hP : ∃ p, p < 2 * w ∧ ChordP w u d r p ((p + 1) % (2 * w))
 ·exact .inr (.inl hP)
 by_cases hA : ((Finset.range (2 * w)).filter fun p => ¬ Smooth w u d r p).card ≤ G
 ·exact .inl ⟨_, hA, fun p hp hpA => by
   by_contra h; exact hpA (Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, h⟩)⟩
 ·refine .inr (.inr ?_)
  set A := (Finset.range (2 * w)).filter fun p => ¬ Smooth w u d r p
  have hk : ∀ i, i < G → i < A.card := fun i h => by omega
  refine hG (2 * w) _ (Q78 hinj hP)
   (fun i => if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0) (fun i j ij hj => ?_)
   fun i hi => ?_
  ·simp only [hk i (by omega), hk j hj, dite_true]
   exact (A.orderEmbOfFin rfl).strictMono
    (show (⟨i, hk i (by omega)⟩ : Fin A.card) < ⟨j, hk j hj⟩ from ij)
  ·simp only [hk i hi, dite_true]
   exact (Finset.mem_filter.1 (A.orderEmbOfFin_mem rfl ⟨i, hk i hi⟩)).imp_left Finset.mem_range.1
end PZ3
namespace PPat
def KM {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ X : Fin m → Finset V, (∀ a, (X a).Nonempty) ∧ (∀ a b, a ≠ b → Disjoint (X a) (X b)) ∧
    (∀ a, PreconnOn G (X a)) ∧ (∀ a b, a ≠ b → ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y)
theorem Q1v {V : Type*} {G : SimpleGraph V} {m m' : ℕ} (h : m ≤ m') (H : KM G m') : KM G m := by
 obtain ⟨X, h1, h2, h3, h4⟩ := H
 have hc : ∀ a b : Fin m, a ≠ b → Fin.castLE h a ≠ Fin.castLE h b :=
  fun a b hab e => hab (Fin.castLE_injective h e)
 exact ⟨fun a => X (Fin.castLE h a), fun a => h1 _, fun a b hab => h2 _ _ (hc a b hab), fun a => h3 _,
  fun a b hab => h4 _ _ (hc a b hab)⟩
theorem Q4m {α : Type*} {r r' : α → α → Prop} (hr : ∀ a b, r a b → r' a b) {a b : α}
  (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r' a b := by
 induction h with
 | refl => exact Relation.ReflTransGen.refl
 | tail _ hbc ih => exact ih.tail (hr _ _ hbc)
theorem Q4n {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
  (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
 induction h with
 | refl => exact Relation.ReflTransGen.refl
 | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih
theorem Q21 {V : Type*} {G : SimpleGraph V} {U U' : Finset V} (h : U ⊆ U') {a b : V}
  (H : ReachIn G U a b) : ReachIn G U' a b :=
 Q4m (fun _ _ e => ⟨e.1, h e.2.1, h e.2.2⟩) H
theorem Q22 {V : Type*} {G : SimpleGraph V} {U : Finset V} {a b : V}
  (H : ReachIn G U a b) : ReachIn G U b a :=
 Q4n (fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩) H
theorem Q11 {V ι : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset ι) (P : ι → Finset V)
  (hP : ∀ a ∈ S, PreconnOn G (P a))
  (hS : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen
   (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ x ∈ P a, ∃ y ∈ P b, G.Adj x y) a b) :
  PreconnOn G (S.biUnion P) := by
 intro x hx y hy
 obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
 obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
 have key : ∀ b, Relation.ReflTransGen
   (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ x ∈ P a, ∃ y ∈ P b, G.Adj x y) a b →
   ∀ y ∈ P b, ReachIn G (S.biUnion P) x y := by
  intro b h
  induction h with
  | refl => exact fun y hy => Q21 (Finset.subset_biUnion_of_mem P ha) (hP a ha x hxa y hy)
  | tail _ hbc ih =>
   obtain ⟨hb, hc, p, hp, q, hq, hpq⟩ := hbc
   intro y hy
   exact ((ih p hp).tail ⟨hpq, Finset.mem_biUnion.2 ⟨_, hb, hp⟩, Finset.mem_biUnion.2 ⟨_, hc, hq⟩⟩).trans
    (Q21 (Finset.subset_biUnion_of_mem P hc) (hP _ hc q hq y hy))
 exact key b (hS a ha b hb) y hyb
theorem Q3s {V W : Type*} [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W) (B : W → Finset V) (m : ℕ)
  (hne : ∀ a, (B a).Nonempty) (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
  (hconn : ∀ a, PreconnOn G (B a)) (hadj : ∀ a b, H.Adj a b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y) :
  KM H m → KM G m := by
 rintro ⟨Y, h1, h2, h3, h4⟩
 refine ⟨fun i => (Y i).biUnion B, ?_, ?_, ?_, ?_⟩
 ·intro i
  obtain ⟨a, ha⟩ := h1 i
  obtain ⟨x, hx⟩ := hne a
  exact ⟨x, Finset.mem_biUnion.2 ⟨a, ha, hx⟩⟩
 ·intro i j hij
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  exact hdisj a b (fun e => Finset.disjoint_left.1 (h2 i j hij) ha (e ▸ hb))
 ·intro i
  apply Q11 _ _ _ (fun a _ => hconn a)
  intro a ha b hb
  exact Q4m (fun c c' h => ⟨h.2.1, h.2.2, hadj _ _ h.1⟩) (h3 i a ha b hb)
 ·intro i j hij
  obtain ⟨a, ha, b, hb, hab⟩ := h4 i j hij
  obtain ⟨x, hx, y, hy, hxy⟩ := hadj a b hab
  exact ⟨x, Finset.mem_biUnion.2 ⟨a, ha, hx⟩, y, Finset.mem_biUnion.2 ⟨b, hb, hy⟩, hxy⟩
theorem Q5g {V ι : Type*} [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V) (S : Finset ι)
  (P : ι → Finset V) (col τ : ι → ℕ) (m : ℕ)
  (hP : ∀ a ∈ S, PreconnOn G (P a) ∧ (P a).Nonempty)
  (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (P a) (P b))
  (hroot : ∀ i, i < m → ∃ a ∈ S, col a = i)
  (hru : ∀ a ∈ S, ∀ b ∈ S, τ a = 0 → τ b = 0 → col a = col b → a = b)
  (hconn : ∀ a ∈ S, τ a = 0 ∨ ∃ c ∈ S, τ c < τ a ∧ col c = col a ∧ ∃ x ∈ P c, ∃ y ∈ P a, G.Adj x y)
  (htouch : ∀ i j, i < m → j < m → i ≠ j →
   ∃ a ∈ S, ∃ b ∈ S, col a = i ∧ col b = j ∧ ∃ x ∈ P a, ∃ y ∈ P b, G.Adj x y) : KM G m := by
 have key : ∀ n, ∀ a ∈ S, τ a = n → ∃ r ∈ S, τ r = 0 ∧ col r = col a ∧ Relation.ReflTransGen
   (fun a b => a ∈ S.filter (fun c => col c = col r) ∧ b ∈ S.filter (fun c => col c = col r) ∧
    ∃ x ∈ P a, ∃ y ∈ P b, G.Adj x y) a r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro a ha hn
   rcases hconn a ha with h0 | ⟨c, hc, hlt, hcol, x, hx, y, hy, hxy⟩
   ·exact ⟨a, ha, h0, rfl, Relation.ReflTransGen.refl⟩
   ·obtain ⟨r, hr, hr0, hrc, hrt⟩ := ih (τ c) (hn ▸ hlt) c hc rfl
    exact ⟨r, hr, hr0, hrc.trans hcol, Relation.ReflTransGen.head
     ⟨Finset.mem_filter.2 ⟨ha, (hrc.trans hcol).symm⟩, Finset.mem_filter.2 ⟨hc, hrc.symm⟩,
      y, hy, x, hx, hxy.symm⟩ hrt⟩
 refine ⟨fun i => (S.filter (fun c => col c = i.1)).biUnion P, ?_, ?_, ?_, ?_⟩
 ·intro i
  obtain ⟨a, ha, hc⟩ := hroot i.1 i.2
  obtain ⟨x, hx⟩ := (hP a ha).2
  exact ⟨x, Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, hc⟩, hx⟩⟩
 ·intro i j hij
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  rw [Finset.mem_filter] at ha hb
  exact hdisj a ha.1 b hb.1 (fun e => hij (Fin.ext (by rw [← ha.2, ← hb.2, e])))
 ·intro i
  apply Q11 _ _ _ (fun a ha => (hP a (Finset.mem_filter.1 ha).1).1)
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  obtain ⟨r, hr, hr0, hrc, hrt⟩ := key _ a ha.1 rfl
  obtain ⟨r', hr', hr0', hrc', hrt'⟩ := key _ b hb.1 rfl
  have e : r' = r := hru r' hr' r hr hr0' hr0 (by rw [hrc', hrc, ha.2, hb.2])
  subst e
  have ei : col r' = i.1 := by rw [hrc, ha.2]
  rw [ei] at hrt hrt'
  exact hrt.trans (Q4n
   (fun _ _ h => ⟨h.2.1, h.1, let ⟨x, hx, y, hy, e⟩ := h.2.2; ⟨y, hy, x, hx, e.symm⟩⟩) hrt')
 ·intro i j hij
  obtain ⟨a, ha, b, hb, hca, hcb, x, hx, y, hy, hxy⟩ := htouch i.1 j.1 i.2 j.2 (fun e => hij (Fin.ext e))
  exact ⟨x, Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, hca⟩, hx⟩,
   y, Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, hcb⟩, hy⟩, hxy⟩
def IsGrid {a b : ℕ} (G : SimpleGraph (Fin a × Fin b)) : Prop :=
  ∀ x y : Fin a × Fin b, (x.1.1 = y.1.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1)) ∨
    (x.2.1 = y.2.1 ∧ (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1)) → G.Adj x y
theorem Q0v {a b : ℕ} {G : SimpleGraph (Fin a × Fin b)} (hG : IsGrid G) (S : Finset (Fin a × Fin b))
  (p : ℕ → ℕ → Prop) (hS : ∀ x, x ∈ S ↔ p x.1.1 x.2.1) (μ : ℕ → ℕ → ℕ) (R0 C0 : ℕ)
  (h : ∀ R C, R < a → C < b → p R C → (R = R0 ∧ C = C0) ∨ ∃ R' C', R' < a ∧ C' < b ∧ p R' C' ∧
   μ R' C' < μ R C ∧ ((R = R' ∧ (C + 1 = C' ∨ C' + 1 = C)) ∨ (C = C' ∧ (R + 1 = R' ∨ R' + 1 = R)))) :
  PreconnOn G S := by
 have key : ∀ n, ∀ x : Fin a × Fin b, x ∈ S → μ x.1.1 x.2.1 = n →
   ∃ y : Fin a × Fin b, y.1.1 = R0 ∧ y.2.1 = C0 ∧ ReachIn G S x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro x hx hn
   rcases h _ _ x.1.2 x.2.2 ((hS x).1 hx) with ⟨h1, h2⟩ | ⟨R', C', hR, hC, hp, hμ, hadj⟩
   ·exact ⟨x, h1, h2, Relation.ReflTransGen.refl⟩
   ·have hx' : ((⟨R', hR⟩, ⟨C', hC⟩) : Fin a × Fin b) ∈ S := (hS _).2 hp
    obtain ⟨y, hy1, hy2, hy⟩ := ih _ (hn ▸ hμ) (⟨R', hR⟩, ⟨C', hC⟩) hx' rfl
    exact ⟨y, hy1, hy2, Relation.ReflTransGen.head ⟨hG _ _ hadj, hx, hx'⟩ hy⟩
 intro x hx y hy
 obtain ⟨x', h1, h2, hx'⟩ := key _ x hx rfl
 obtain ⟨y', h3, h4, hy'⟩ := key _ y hy rfl
 have e : x' = y' := Prod.ext (Fin.ext (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))
 exact hx'.trans (Q22 (e ▸ hy'))
theorem Q2v {a b : ℕ} {G : SimpleGraph (Fin a × Fin b)} (hG : IsGrid G) (S S' : Finset (Fin a × Fin b))
  (p q : ℕ → ℕ → Prop) (hS : ∀ x, x ∈ S ↔ p x.1.1 x.2.1) (hS' : ∀ x, x ∈ S' ↔ q x.1.1 x.2.1)
  (h : ∃ R C R' C', R < a ∧ C < b ∧ R' < a ∧ C' < b ∧ p R C ∧ q R' C' ∧
   ((R = R' ∧ (C + 1 = C' ∨ C' + 1 = C)) ∨ (C = C' ∧ (R + 1 = R' ∨ R' + 1 = R)))) :
  ∃ x ∈ S, ∃ y ∈ S', G.Adj x y := by
 obtain ⟨R, C, R', C', hR, hC, hR', hC', hp, hq, hadj⟩ := h
 exact ⟨(⟨R, hR⟩, ⟨C, hC⟩), (hS _).2 hp, (⟨R', hR'⟩, ⟨C', hC'⟩), (hS' _).2 hq, hG _ _ hadj⟩
theorem Q2n {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) : IsGrid (GT w t u d r) := by
 intro x y h
 refine ⟨fun e => by subst e; omega, ?_⟩
 rcases h with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩
 ·exact Or.inl (Or.inl ⟨e, e'⟩)
 ·exact Or.inr (Or.inl ⟨e.symm, e'⟩)
 ·exact Or.inl (Or.inr (Or.inl ⟨e, e'⟩))
 ·exact Or.inr (Or.inr (Or.inl ⟨e.symm, e'⟩))
theorem Q4u {n : ℕ} {w t : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {p q : ℕ}
  (h : ChordP w u d r p q) : p < 2 * w ∧ q < 2 * w ∧ p ≠ q ∧ ∀ a b : Fin t × Fin w,
   (p < w ∧ a.1.1 + 1 = t ∧ a.2.1 = p ∨ w ≤ p ∧ a.1.1 = 0 ∧ a.2.1 + p + 1 = 2 * w) →
   (q < w ∧ b.1.1 + 1 = t ∧ b.2.1 = q ∨ w ≤ q ∧ b.1.1 = 0 ∧ b.2.1 + q + 1 = 2 * w) →
   (GT w t u d r).Adj a b := by
 have key : ∀ x y, Nxt w u r x y → tpos w (x, d x) < 2 * w ∧ tpos w (y, !d y) < 2 * w ∧
   tpos w (x, d x) ≠ tpos w (y, !d y) ∧ ∀ a b : Fin t × Fin w,
   (tpos w (x, d x) < w ∧ a.1.1 + 1 = t ∧ a.2.1 = tpos w (x, d x) ∨
    w ≤ tpos w (x, d x) ∧ a.1.1 = 0 ∧ a.2.1 + tpos w (x, d x) + 1 = 2 * w) →
   (tpos w (y, !d y) < w ∧ b.1.1 + 1 = t ∧ b.2.1 = tpos w (y, !d y) ∨
    w ≤ tpos w (y, !d y) ∧ b.1.1 = 0 ∧ b.2.1 + tpos w (y, !d y) + 1 = 2 * w) →
   (GT w t u d r).Adj a b := by
  intro x y hN
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ hN.2.2.2.1
  have hx := hN.1
  have hy := hN.2.1
  refine ⟨by simp only [tpos]; split_ifs <;> omega, by simp only [tpos]; split_ifs <;> omega,
   by simp only [tpos]; split_ifs <;> omega, ?_⟩
  intro a b ha hb
  have hab : a ≠ b := by
   rintro rfl
   simp only [tpos] at ha hb
   split_ifs at ha hb <;> omega
  refine ⟨hab, Or.inl (Or.inr (Or.inr ⟨x, y, hN, ?_, ?_⟩))⟩
  ·cases hd : d x <;> simp [tpos, hd, exitV] at ha ⊢ <;> omega
  ·cases hd : d y <;> simp [tpos, hd, entryV] at hb ⊢ <;> omega
 obtain ⟨x, y, hN, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
 ·exact key x y hN
 ·obtain ⟨h1, h2, h3, h4⟩ := key x y hN
  exact ⟨h2, h1, h3.symm, fun a b ha hb => (h4 b a hb ha).symm⟩
def CombRel (ch : ℕ → ℕ → Prop) (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.2 = b.2 ∧ a.1 + 1 = b.1) ∨ (a.1 = 0 ∧ b.1 = 0 ∧ ch a.2 b.2)
def Comb (D N : ℕ) (ch : ℕ → ℕ → Prop) : SimpleGraph (Fin D × Fin N) where
  Adj a b := a ≠ b ∧ (CombRel ch (a.1.1, a.2.1) (b.1.1, b.2.1) ∨ CombRel ch (b.1.1, b.2.1) (a.1.1, a.2.1))
  symm := by
    first
      | exact ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
      | exact fun a b h => ⟨h.1.symm, h.2.symm⟩
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl
theorem Q27 (D N : ℕ) (ch : ℕ → ℕ → Prop) : IsGrid (Comb D N ch) := by
 intro x y h
 refine ⟨fun e => by subst e; omega, ?_⟩
 rcases h with ⟨e, e' | e'⟩ | ⟨e, e' | e'⟩
 ·exact Or.inl (Or.inl ⟨e, e'⟩)
 ·exact Or.inr (Or.inl ⟨e.symm, e'⟩)
 ·exact Or.inl (Or.inr (Or.inl ⟨e, e'⟩))
 ·exact Or.inr (Or.inr (Or.inl ⟨e.symm, e'⟩))
def InB (w t N : ℕ) (z : ℕ → ℕ) (ρ j R C : ℕ) : Prop :=
  (z j < w ∧ ((R + ρ + 1 = t ∧ z j ≤ C ∧ C + ρ < w ∧ (N ≤ j + 1 ∨ C < z (j + 1))) ∨
    (j + 1 < N ∧ w ≤ z (j + 1) ∧ ((C + ρ + 1 = w ∧ ρ ≤ R ∧ R + ρ < t) ∨
      (R = ρ ∧ 2 * w ≤ C + z (j + 1) ∧ C + ρ < w))))) ∨
  (w ≤ z j ∧ R = ρ ∧ C + z j < 2 * w ∧ (N ≤ j + 1 ∨ 2 * w ≤ C + z (j + 1)))
theorem Q2t {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (D N m : ℕ)
  (ch : ℕ → ℕ → Prop) (z : ℕ → ℕ) (ht : 2 * D ≤ t) (hz : ∀ j, j + 1 < N → z j < z (j + 1))
  (hzw : ∀ j, j < N → z j < 2 * w) (hgood : ∀ j, j < N → z j + D < w ∨ w + D ≤ z j)
  (hch : ∀ j j', j < N → j' < N → ch j j' → ChordP w u d r (z j) (z j')) :
  KM (Comb D N ch) m → KModel w t u d r m := by
 classical
 have hmono : ∀ k i, i + k + 1 < N → z i < z (i + k + 1) := by
  intro k
  induction k with
  | zero => exact fun i h => hz i h
  | succ k ih => exact fun i h => (ih i (by omega)).trans (hz (i + k + 1) (by omega))
 have hm : ∀ i j, i < j → j < N → z i < z j ∧ z (i + 1) ≤ z j := by
  intro i j hij hj
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  refine ⟨hmono k i hj, ?_⟩
  rcases k with _ | k
  ·exact le_rfl
  ·have h := hmono k (i + 1) (by omega)
   rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega] at h
   exact h.le
 obtain ⟨B, hB⟩ : ∃ B : Fin D × Fin N → Finset (Fin t × Fin w),
   ∀ a x, x ∈ B a ↔ InB w t N z a.1.1 a.2.1 x.1.1 x.2.1 :=
  ⟨fun a => Finset.univ.filter fun x => InB w t N z a.1.1 a.2.1 x.1.1 x.2.1, fun a x => by simp⟩
 have hport : ∀ ρ j, ρ < D → j < N → ∃ x : Fin t × Fin w, InB w t N z ρ j x.1.1 x.2.1 ∧
   (ρ = 0 → (z j < w ∧ x.1.1 + 1 = t ∧ x.2.1 = z j ∨ w ≤ z j ∧ x.1.1 = 0 ∧ x.2.1 + z j + 1 = 2 * w)) := by
  intro ρ j hρ hj
  have h1 := hgood j hj
  have h2 := hzw j hj
  have h3 := hz j
  by_cases hc : z j < w
  ·exact ⟨(⟨t - 1 - ρ, by omega⟩, ⟨z j, hc⟩), by simp only [InB, and_true, true_and]; omega, fun h0 => by simp only [and_true, true_and]; omega⟩
  ·exact ⟨(⟨ρ, by omega⟩, ⟨2 * w - 1 - z j, by omega⟩), by simp only [InB, and_true, true_and]; omega, fun h0 => by simp only [and_true, true_and]; omega⟩
 refine Q3s (GT w t u d r) (Comb D N ch) B m ?_ ?_ ?_ ?_
 ·intro a
  obtain ⟨x, hx, -⟩ := hport a.1.1 a.2.1 a.1.2 a.2.2
  exact ⟨x, (hB a x).2 hx⟩
 ·intro a b hab
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [hB] at hx hx'
  simp only [InB, and_true, true_and] at hx hx'
  have hne : a.1.1 ≠ b.1.1 ∨ a.2.1 ≠ b.2.1 := by
   by_contra hc
   exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have h1 := hgood a.2.1 a.2.2
  have h2 := hgood b.2.1 b.2.2
  have h3 := hm a.2.1 b.2.1
  have h4 := hm b.2.1 a.2.1
  have h5 := hz a.2.1
  have h6 := hz b.2.1
  have h7 : a.2.1 = b.2.1 → z a.2.1 = z b.2.1 ∧ z (a.2.1 + 1) = z (b.2.1 + 1) := fun e => by rw [e]; simp
  have := a.1.2
  have := b.1.2
  have := a.2.2
  have := b.2.2
  omega
 ·intro a
  have h1 := hgood a.2.1 a.2.2
  have h2 := hzw a.2.1 a.2.2
  have h3 := hz a.2.1
  have hρ := a.1.2
  by_cases hc : z a.2.1 < w
  ·refine Q0v (Q2n w t u d r) (B a) _ (hB a)
    (fun R C => if R + a.1.1 + 1 = t then C else if C + a.1.1 + 1 = w then (t - R) + w else (w - C) + t + w)
    (t - 1 - a.1.1) (z a.2.1) ?_
   intro R C hR hC hp
   simp only [InB, and_true, true_and] at hp ⊢
   by_cases c2 : R + a.1.1 + 1 = t
   ·by_cases c3 : C = z a.2.1
    ·exact Or.inl (by omega)
    ·refine Or.inr ⟨R, C - 1, ?_⟩
     split_ifs <;> omega
   ·by_cases c4 : C + a.1.1 + 1 = w
    ·refine Or.inr ⟨R + 1, C, ?_⟩
     split_ifs <;> omega
    ·refine Or.inr ⟨R, C + 1, ?_⟩
     split_ifs <;> omega
  ·refine Q0v (Q2n w t u d r) (B a) _ (hB a) (fun R C => w - C) a.1.1 (2 * w - 1 - z a.2.1) ?_
   intro R C hR hC hp
   simp only [InB, and_true, true_and] at hp ⊢
   by_cases c3 : C + z a.2.1 + 1 = 2 * w
   ·exact Or.inl (by omega)
   ·exact Or.inr ⟨R, C + 1, by omega⟩
 ·have H : ∀ a b : Fin D × Fin N, CombRel ch (a.1.1, a.2.1) (b.1.1, b.2.1) →
    ∃ x ∈ B a, ∃ y ∈ B b, (GT w t u d r).Adj x y := by
   intro a b h
   have h1 := hgood a.2.1 a.2.2
   have h2 := hgood b.2.1 b.2.2
   have h3 := hz a.2.1
   have h4 := hz b.2.1
   have h5 := hzw a.2.1 a.2.2
   have h6 := hzw b.2.1 b.2.2
   have := a.1.2
   have := b.1.2
   have := a.2.2
   have := b.2.2
   rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
   ·simp only at e1 e2
    have e : z (a.2.1 + 1) = z b.2.1 := by rw [e2]
    refine Q2v (Q2n w t u d r) _ _ _ _ (hB a) (hB b) ?_
    by_cases hc : z b.2.1 < w
    ·refine ⟨t - 1 - a.1.1, z b.2.1 - 1, t - 1 - a.1.1, z b.2.1, ?_⟩
     simp only [InB, and_true, true_and]; omega
    ·refine ⟨a.1.1, 2 * w - z b.2.1, a.1.1, 2 * w - 1 - z b.2.1, ?_⟩
     simp only [InB, and_true, true_and]; omega
   ·simp only at e1 e2
    have e : z a.2.1 = z b.2.1 ∧ z (a.2.1 + 1) = z (b.2.1 + 1) := by rw [e1]; simp
    refine Q2v (Q2n w t u d r) _ _ _ _ (hB a) (hB b) ?_
    by_cases hc : z b.2.1 < w
    ·refine ⟨t - 1 - a.1.1, z b.2.1, t - 1 - b.1.1, z b.2.1, ?_⟩
     simp only [InB, and_true, true_and]; omega
    ·refine ⟨a.1.1, 2 * w - 1 - z b.2.1, b.1.1, 2 * w - 1 - z b.2.1, ?_⟩
     simp only [InB, and_true, true_and]; omega
   ·simp only at e1 e2 e3
    obtain ⟨-, -, -, hA⟩ := Q4u (t := t) (hch _ _ a.2.2 b.2.2 e3)
    obtain ⟨x, hx1, hx2⟩ := hport a.1.1 a.2.1 a.1.2 a.2.2
    obtain ⟨y, hy1, hy2⟩ := hport b.1.1 b.2.1 b.1.2 b.2.2
    exact ⟨x, (hB a x).2 hx1, y, (hB b y).2 hy1, hA x y (hx2 e1) (hy2 e2)⟩
  intro a b hab
  rcases hab.2 with h | h
  ·exact H a b h
  ·obtain ⟨y, hy, x, hx, e⟩ := H b a h
   exact ⟨x, hx, y, hy, e.symm⟩
def InU (u v δ ρ j : ℕ) : Prop := (j = u ∧ ρ ≤ δ) ∨ (ρ = δ ∧ u ≤ j ∧ j ≤ v) ∨ (j = v ∧ ρ ≤ δ)
theorem Q2e {ι : Type*} (D N m : ℕ) (ch : ℕ → ℕ → Prop) (S : Finset ι) (u v dep τ col : ι → ℕ)
  (hdep : ∀ a ∈ S, dep a < D) (hv : ∀ a ∈ S, u a < v a ∧ v a < N)
  (hnest : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (dep b < dep a ∧ u a < u b ∧ v b < v a) ∨
   (dep a < dep b ∧ u b < u a ∧ v a < v b) ∨ v a < u b ∨ v b < u a)
  (hroot : ∀ i, i < m → ∃ a ∈ S, col a = i)
  (hru : ∀ a ∈ S, ∀ b ∈ S, τ a = 0 → τ b = 0 → col a = col b → a = b)
  (hconn : ∀ a ∈ S, τ a = 0 ∨ ∃ c ∈ S, τ c < τ a ∧ col c = col a ∧
   ∃ e e', (e = u c ∨ e = v c) ∧ (e' = u a ∨ e' = v a) ∧ (ch e e' ∨ ch e' e))
  (htouch : ∀ i j, i < m → j < m → i ≠ j → ∃ a ∈ S, ∃ b ∈ S,
   (col a = i ∧ col b = j ∨ col a = j ∧ col b = i) ∧ dep a = dep b + 1 ∧ u a ≤ u b ∧ u b ≤ v a) :
  KM (Comb D N ch) m := by
 classical
 obtain ⟨P, hP⟩ : ∃ P : ι → Finset (Fin D × Fin N), ∀ a x, x ∈ P a ↔ InU (u a) (v a) (dep a) x.1.1 x.2.1 :=
  ⟨fun a => Finset.univ.filter fun x => InU (u a) (v a) (dep a) x.1.1 x.2.1, fun a x => by simp⟩
 have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (P a) (P b) := by
  intro a ha b hb hab
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [hP] at hx hx'
  simp only [InU, and_true, true_and] at hx hx'
  have := hnest a ha b hb hab
  have := hv a ha
  have := hv b hb
  omega
 have hend : ∀ a ∈ S, ∀ e, e = u a ∨ e = v a → ∃ x ∈ P a, x.1.1 = 0 ∧ x.2.1 = e := by
  intro a ha e he
  have := hv a ha
  have := hdep a ha
  exact ⟨(⟨0, by omega⟩, ⟨e, by omega⟩), (hP a _).2 (by simp only [InU, and_true, true_and]; omega), rfl, rfl⟩
 refine Q5g (Comb D N ch) S P col τ m ?_ hdisj hroot hru ?_ ?_
 ·intro a ha
  have h1 := hv a ha
  have h2 := hdep a ha
  refine ⟨Q0v (Q27 D N ch) (P a) _ (hP a) (fun R C => (dep a - R) + (C - u a))
   (dep a) (u a) ?_, ?_⟩
  ·intro R C hR hC hp
   simp only [InU, and_true, true_and] at hp ⊢
   by_cases c1 : R = dep a
   ·by_cases c2 : C = u a
    ·exact Or.inl ⟨c1, c2⟩
    ·exact Or.inr ⟨R, C - 1, by omega⟩
   ·exact Or.inr ⟨R + 1, C, by omega⟩
  ·obtain ⟨x, hx, -⟩ := hend a ha (u a) (Or.inl rfl)
   exact ⟨x, hx⟩
 ·intro a ha
  rcases hconn a ha with h | ⟨c, hc, hlt, hcol, e, e', he, he', hch⟩
  ·exact Or.inl h
  ·obtain ⟨x, hx, hx1, hx2⟩ := hend c hc e he
   obtain ⟨y, hy, hy1, hy2⟩ := hend a ha e' he'
   have hxy : x ≠ y := fun e =>
    Finset.disjoint_left.1 (hdisj c hc a ha (fun e => by subst e; omega)) hx (e ▸ hy)
   refine Or.inr ⟨c, hc, hlt, hcol, x, hx, y, hy, hxy, ?_⟩
   rcases hch with h | h
   ·exact Or.inl (Or.inr (Or.inr ⟨hx1, hy1, by rw [hx2, hy2]; exact h⟩))
   ·exact Or.inr (Or.inr (Or.inr ⟨hy1, hx1, by rw [hx2, hy2]; exact h⟩))
 ·intro i j hi hj hij
  obtain ⟨a, ha, b, hb, hc, hd, h1, h2⟩ := htouch i j hi hj hij
  have h3 := hv a ha
  have h4 := hv b hb
  have h5 := hdep a ha
  have h6 := hdep b hb
  have hab : ∃ x ∈ P a, ∃ y ∈ P b, (Comb D N ch).Adj x y := by
   refine Q2v (Q27 D N ch) _ _ _ _ (hP a) (hP b) ⟨dep a, u b, dep b, u b, ?_⟩
   simp only [InU, and_true, true_and]; omega
  rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  ·exact ⟨a, ha, b, hb, hc1, hc2, hab⟩
  ·obtain ⟨x, hx, y, hy, e⟩ := hab
   exact ⟨b, hb, a, ha, hc2, hc1, y, hy, x, hx, e.symm⟩
def wst (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | β + 1 => if (wst m β).2 + 2 < m then ((wst m β).1, (wst m β).2 + 1) else ((wst m β).1 + 1, 0)
def wF (m a s p : ℕ) : ℕ := (if p < s then a + p + 1 else if p = s then a else a + p) % m
def sw (s p : ℕ) : ℕ := if p = s then s + 1 else if p = s + 1 then s else p
theorem Q6o (s p : ℕ) : sw s (sw s p) = p := by
 simp only [sw]; split_ifs <;> omega
theorem Q6a (s p m : ℕ) (hs : s + 1 < m) (hp : p < m) : sw s p < m := by
 simp only [sw]; split_ifs <;> omega
theorem Q42 (m : ℕ) (hm : 2 ≤ m) (β : ℕ) : (wst m β).2 + 1 < m := by
 induction β with
 | zero => simp only [wst]; omega
 | succ β ih => simp only [wst]; split_ifs <;> simp only <;> omega
theorem Qp {m x y : ℕ} (h : x = y ∨ x = y + m) : x % m = y % m := by
 rcases h with rfl | rfl
 ·rfl
 ·exact Nat.add_mod_right y m
theorem Q6k (m : ℕ) (hm : 2 ≤ m) (β p : ℕ) (hp : p < m) :
  wF m (wst m (β + 1)).1 (wst m (β + 1)).2 p = wF m (wst m β).1 (wst m β).2 (sw (wst m β).2 p) := by
 have h := Q42 m hm β
 simp only [wst]
 generalize (wst m β).1 = a at *
 generalize (wst m β).2 = s at *
 by_cases h1 : s + 2 < m
 ·simp only [if_pos h1, wF, sw]
  split_ifs <;> first | (exfalso; omega) | exact Qp (by omega)
 ·simp only [if_neg h1, wF, sw]
  split_ifs <;> first | (exfalso; omega) | exact Qp (by omega)
theorem Q1u (m : ℕ) (a s : ℕ) (hs : s + 1 < m) : wst m (a * (m - 1) + s) = (a, s) := by
 have step : ∀ β a s, wst m β = (a, s) → (s + 2 < m → wst m (β + 1) = (a, s + 1)) ∧
   (¬ s + 2 < m → wst m (β + 1) = (a + 1, 0)) := by
  intro β a s h
  simp only [wst, h]
  exact ⟨fun h1 => by rw [if_pos h1], fun h1 => by rw [if_neg h1]⟩
 induction a generalizing s with
 | zero =>
  induction s with
  | zero => simp [wst]
  | succ s ih => exact (step _ _ _ (ih (by omega))).1 (by omega)
 | succ a iha =>
  induction s with
  | zero =>
   have h := (step _ _ _ (iha (m - 2) (by omega))).2 (by omega)
   rw [show (a + 1) * (m - 1) + 0 = a * (m - 1) + (m - 2) + 1 by rw [Nat.add_one_mul]; omega]
   exact h
  | succ s ih => exact (step _ _ _ (ih (by omega))).1 (by omega)
theorem Q6w (m : ℕ) (i j : ℕ) (hi : i < m) (hj : j < m) (hij : i ≠ j) :
  ∃ β, β < m * m ∧ ∃ p, p + 1 < m ∧ wF m (wst m β).1 (wst m β).2 p = i ∧
   wF m (wst m β).1 (wst m β).2 (p + 1) = j := by
 obtain ⟨s, hs, hs'⟩ : ∃ s, s + 1 < m ∧ (i + (s + 1) = j ∨ i + (s + 1) = j + m) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  ·exact ⟨j - i - 1, by omega⟩
  ·exact ⟨j + m - i - 1, by omega⟩
 refine ⟨i * (m - 1) + s, ?_, s, hs, ?_, ?_⟩
 ·have h1 : i * (m - 1) ≤ (m - 1) * m := Nat.mul_le_mul (by omega) (by omega)
  have h2 := Nat.add_one_mul (m - 1) m
  rw [show m - 1 + 1 = m by omega] at h2
  omega
 ·rw [Q1u m i s hs]
  simp [wF, Nat.mod_eq_of_lt hi]
 ·rw [Q1u m i s hs]
  simp only [wF]
  rw [if_neg (by omega), if_neg (by omega), Qp hs']
  exact Nat.mod_eq_of_lt hj
def gsp (m β : ℕ) : ℕ := if β % 2 = 0 then (wst m (β - 1)).2 else m - 2 - (wst m (β - 1)).2
def colS (m : ℕ) (a : ℕ × ℕ) : ℕ :=
  wF m (wst m a.1).1 (wst m a.1).2 (if a.1 % 2 = 0 then a.2 else m - 1 - a.2)
theorem Q51 (m : ℕ) (hm : 2 ≤ m) (β : ℕ) : gsp m β + 1 < m := by
 have := Q42 m hm (β - 1)
 simp only [gsp]; split_ifs <;> omega
theorem Q26 (m p : ℕ) (hp : p < m) : colS m (0, p) = p := by
 simp only [colS, wst, wF]
 rw [Qp (y := p) (Or.inl (by split_ifs <;> omega))]
 exact Nat.mod_eq_of_lt hp
theorem Q60 (m : ℕ) (hm : 2 ≤ m) (β p : ℕ) (hp : p < m) :
  colS m (β, m - 1 - sw (gsp m (β + 1)) p) = colS m (β + 1, p) := by
 have h := Q42 m hm β
 simp only [colS, gsp, Nat.add_sub_cancel]
 rw [Q6k m hm β _ (by split_ifs <;> omega)]
 generalize (wst m β).2 = s at *
 congr 1
 rcases Nat.mod_two_eq_zero_or_one β with e | e
 ·have e' : ¬ (β + 1) % 2 = 0 := by omega
  simp only [if_pos e, if_neg e', sw]
  split_ifs <;> omega
 ·have e0 : ¬ β % 2 = 0 := by omega
  have e' : (β + 1) % 2 = 0 := by omega
  simp only [if_neg e0, if_pos e', sw]
  split_ifs <;> omega
def pE (h b i : ℕ) : ℕ := 2 * (b + i) - (if i = h + 1 then 1 else 0)
def pXT (M h b i : ℕ) : ℕ :=
  2 * M + 2 * (b + i) + 1 - (if i = h then 1 else 0) - (if i = h + 1 then 2 else 0)
def pXN (M h b q : ℕ) : ℕ :=
  4 * M - 2 - 2 * (b + q) + (if q = h then 1 else 0) + (if q = h + 1 then 2 else 0)
theorem Q4g (h b i i' : ℕ) (hi : i < i') : pE h b i < pE h b i' := by
 simp only [pE]; split_ifs <;> omega
theorem Q2w (h b i : ℕ) : 2 * b ≤ pE h b i ∧ pE h b i ≤ 2 * (b + i) := by
 simp only [pE]; split_ifs <;> omega
theorem Q67 (M h b i i' : ℕ) (hi : i < i') : pXT M h b i < pXT M h b i' := by
 simp only [pXT]; split_ifs <;> omega
theorem Q3z (M h b i : ℕ) : 2 * M + 2 * b ≤ pXT M h b i ∧ pXT M h b i ≤ 2 * M + 2 * (b + i) + 1 := by
 simp only [pXT]; split_ifs <;> omega
theorem Q66 (M h b q q' : ℕ) (hq : q < q' ∧ b + q' < M) : pXN M h b q' < pXN M h b q := by
 simp only [pXN]; split_ifs <;> omega
theorem Q3y (M h b q : ℕ) (hq : b + q < M) :
  4 * M ≤ pXN M h b q + 2 * (b + q) + 2 ∧ pXN M h b q + 2 * b < 4 * M := by
 simp only [pXN]; split_ifs <;> omega
def chNC (M j j' : ℕ) : Prop :=
  ∃ k, k < M ∧ ((j = 2 * k ∧ j' + 2 * k + 2 = 4 * M) ∨ (j = 2 * k + 1 ∧ j' + 2 * k + 1 = 4 * M))
def chTNC (M j j' : ℕ) : Prop :=
  ∃ k, k < M ∧ ((j = 2 * k ∧ j' = 2 * M + 2 * k + 1) ∨ (j = 2 * k + 1 ∧ j' = 2 * M + 2 * k))
theorem chT (M h b i : ℕ) (hb : b + i < M) (hh : b + h < M) : chTNC M (pE h b (sw h i)) (pXT M h b i) := by
 rcases (by omega : i = h ∨ i = h + 1 ∨ (i ≠ h ∧ i ≠ h + 1)) with rfl | rfl | ⟨h1, h2⟩
 ·exact ⟨b + i, hb, Or.inr (by simp [sw, pE, pXT] <;> omega)⟩
 ·exact ⟨b + h, hh, Or.inl (by simp [sw, pE, pXT] <;> omega)⟩
 ·exact ⟨b + i, hb, Or.inl (by simp [sw, pE, pXT, h1, h2] <;> omega)⟩
theorem chN (M h b i : ℕ) (hb : b + i < M) (hh : b + h < M) : chNC M (pE h b (sw h i)) (pXN M h b i) := by
 rcases (by omega : i = h ∨ i = h + 1 ∨ (i ≠ h ∧ i ≠ h + 1)) with rfl | rfl | ⟨h1, h2⟩
 ·exact ⟨b + i, hb, Or.inr (by simp [sw, pE, pXN] <;> omega)⟩
 ·exact ⟨b + h, hh, Or.inl (by simp [sw, pE, pXN] <;> omega)⟩
 ·exact ⟨b + i, hb, Or.inl (by simp [sw, pE, pXN, h1, h2] <;> omega)⟩
theorem Q0g (m β : ℕ) (hβ : β < m * m) : β * m + 2 * m ≤ (m * m + 1) * m := by
 have h := Nat.mul_le_mul_right m (show β + 1 ≤ m * m by omega)
 rw [Nat.add_one_mul] at h
 rw [Nat.add_one_mul (m * m) m]; omega
theorem Q3r (m M : ℕ) (hm : 2 ≤ m) (hM : M = (m * m + 1) * m) (ch : ℕ → ℕ → Prop) (uR vR : ℕ → ℕ → ℕ)
  (hR1 : ∀ β p, β < m * m → p < m → 2 * M ≤ uR β p ∧ uR β p < vR β p ∧ vR β p < 4 * M)
  (hR2 : ∀ β p p', β < m * m → p < p' ∧ p' < m → uR β p < uR β p' ∧ vR β p' < vR β p)
  (hR3 : ∀ β β' p p', β + 2 ≤ β' ∧ β' < m * m ∧ p < m ∧ p' < m →
   vR β p < uR β' p' ∨ vR β' p' < uR β p)
  (hR4 : ∀ β p, β < m * m → p < m → β % 2 = 0 → ∃ e,
   (e = uR β (m - 1 - sw (gsp m (β + 1)) p) ∨ e = vR β (m - 1 - sw (gsp m (β + 1)) p)) ∧
   ch (pE (gsp m (β + 1)) (β * m + m) p) e)
  (hR5 : ∀ β p, β + 1 < m * m → p < m → (β + 1) % 2 = 0 → ∃ e, (e = uR (β + 1) p ∨ e = vR (β + 1) p) ∧
   ch (pE (gsp m (β + 1)) (β * m + m) (sw (gsp m (β + 1)) p)) e) :
  KM (Comb m (4 * M) ch) m := by
 classical
 have hbm : ∀ β, β < m * m → β * m + 2 * m ≤ M := fun β hβ => hM ▸ Q0g m β hβ
 have hmul : ∀ β β', β + 2 ≤ β' → β * m + 2 * m ≤ β' * m := fun β β' h => by
  have := Nat.mul_le_mul_right m h
  rwa [Nat.add_mul] at this
 refine Q2e m (4 * M) m ch (Finset.range (m * m) ×ˢ Finset.range m)
  (fun a => if a.1 % 2 = 0 then uR a.1 a.2 else pE (gsp m a.1) (a.1 * m) a.2)
  (fun a => if a.1 % 2 = 0 then vR a.1 a.2 else pE (gsp m (a.1 + 1)) (a.1 * m + m) (m - 1 - a.2))
  (fun a => m - 1 - a.2) (fun a => a.1) (colS m) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·rintro ⟨β, p⟩ ha
  simp only [Finset.mem_product, Finset.mem_range] at ha
  simp only; omega
 ·rintro ⟨β, p⟩ ha
  simp only [Finset.mem_product, Finset.mem_range] at ha
  have := hbm β ha.1
  have := hR1 β p ha.1 ha.2
  have := Q2w (gsp m β) (β * m) p
  have := Q2w (gsp m (β + 1)) (β * m + m) (m - 1 - p)
  simp only; split_ifs <;> omega
 ·have key : ∀ β p β' p', β < β' → β' < m * m → p < m → p' < m →
    (if β % 2 = 0 then vR β p else pE (gsp m (β + 1)) (β * m + m) (m - 1 - p)) <
     (if β' % 2 = 0 then uR β' p' else pE (gsp m β') (β' * m) p') ∨
    (if β' % 2 = 0 then vR β' p' else pE (gsp m (β' + 1)) (β' * m + m) (m - 1 - p')) <
     (if β % 2 = 0 then uR β p else pE (gsp m β) (β * m) p) := by
   intro β p β' p' hlt hβ' hp hp'
   have h1 := hbm β (by omega)
   have h2 := hbm β' hβ'
   have h6 := Q2w (gsp m (β + 1)) (β * m + m) (m - 1 - p)
   rcases Nat.mod_two_eq_zero_or_one β with e | e <;> rcases Nat.mod_two_eq_zero_or_one β' with e' | e'
   ·simp only [if_pos e, if_pos e']
    exact hR3 β β' p p' ⟨by omega, hβ', hp, hp'⟩
   ·have h3 := hR1 β p (by omega) hp
    have h8 := Q2w (gsp m (β' + 1)) (β' * m + m) (m - 1 - p')
    simp only [if_pos e, if_neg (show ¬ β' % 2 = 0 by omega)]
    omega
   ·have h4 := hR1 β' p' hβ' hp'
    simp only [if_pos e', if_neg (show ¬ β % 2 = 0 by omega)]
    omega
   ·have h7 := Q2w (gsp m β') (β' * m) p'
    have h9 := hmul β β' (by omega)
    simp only [if_neg (show ¬ β % 2 = 0 by omega), if_neg (show ¬ β' % 2 = 0 by omega)]
    omega
  rintro ⟨β, p⟩ ha ⟨β', p'⟩ hb hab
  simp only [Finset.mem_product, Finset.mem_range] at ha hb
  simp only
  rcases Nat.lt_trichotomy β β' with hlt | rfl | hlt
  ·exact Or.inr (Or.inr (key β p β' p' hlt hb.1 ha.2 hb.2))
  ·have hp : p ≠ p' := fun e => hab (by rw [e])
   rcases Nat.mod_two_eq_zero_or_one β with e | e
   ·simp only [if_pos e]
    rcases Nat.lt_or_gt_of_ne hp with h | h
    ·have := hR2 β p p' ha.1 ⟨h, hb.2⟩; omega
    ·have := hR2 β p' p ha.1 ⟨h, ha.2⟩; omega
   ·simp only [if_neg (show ¬ β % 2 = 0 by omega)]
    rcases Nat.lt_or_gt_of_ne hp with h | h
    ·have := Q4g (gsp m β) (β * m) p p' h
     have := Q4g (gsp m (β + 1)) (β * m + m) (m - 1 - p') (m - 1 - p) (by omega)
     omega
    ·have := Q4g (gsp m β) (β * m) p' p h
     have := Q4g (gsp m (β + 1)) (β * m + m) (m - 1 - p) (m - 1 - p') (by omega)
     omega
  ·exact Or.inr (Or.inr (key β' p' β p hlt ha.1 hb.2 ha.2).symm)
 ·intro i hi
  exact ⟨(0, i), by simp only [Finset.mem_product, Finset.mem_range]; exact ⟨by nlinarith, hi⟩, Q26 m i hi⟩
 ·rintro ⟨β, p⟩ ha ⟨β', p'⟩ hb h0 h0' hc
  simp only [Finset.mem_product, Finset.mem_range] at ha hb h0 h0'
  subst h0 h0'
  rw [Q26 m p ha.2, Q26 m p' hb.2] at hc
  rw [hc]
 ·rintro ⟨β, p⟩ ha
  simp only [Finset.mem_product, Finset.mem_range] at ha
  rcases β with _ | β
  ·exact Or.inl rfl
  ·have hg := Q51 m hm (β + 1)
   have hsw := Q6a (gsp m (β + 1)) p m hg ha.2
   refine Or.inr ⟨(β, m - 1 - sw (gsp m (β + 1)) p), ?_, Nat.lt_succ_self β, Q60 m hm β p ha.2, ?_⟩
   ·simp only [Finset.mem_product, Finset.mem_range]; omega
   simp only
   rcases Nat.mod_two_eq_zero_or_one β with e | e
   ·obtain ⟨e1, he1, hch⟩ := hR4 β p (by omega) ha.2 e
    refine ⟨e1, pE (gsp m (β + 1)) ((β + 1) * m) p, ?_, ?_, ?_⟩
    ·simp only [if_pos e]; exact he1
    ·exact Or.inl (by rw [if_neg (by omega)])
    ·exact Or.inr (by rw [Nat.add_one_mul β m]; exact hch)
   ·obtain ⟨e1, he1, hch⟩ := hR5 β p ha.1 ha.2 (by omega)
    refine ⟨pE (gsp m (β + 1)) (β * m + m) (sw (gsp m (β + 1)) p), e1, ?_, ?_, Or.inl hch⟩
    ·exact Or.inr (by rw [if_neg (by omega), show m - 1 - (m - 1 - sw (gsp m (β + 1)) p) =
      sw (gsp m (β + 1)) p by omega])
    ·simp only [if_pos (show (β + 1) % 2 = 0 by omega)]; exact he1
 ·intro i j hi hj hij
  obtain ⟨β, hβ, q, hq, h1, h2⟩ := Q6w m i j hi hj hij
  rcases Nat.mod_two_eq_zero_or_one β with e | e
  ·have := hR2 β q (q + 1) hβ ⟨by omega, hq⟩
   have := hR1 β (q + 1) hβ hq
   refine ⟨(β, q), ?_, (β, q + 1), ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
   ·simp only [Finset.mem_product, Finset.mem_range]; omega
   ·simp only [Finset.mem_product, Finset.mem_range]; omega
   ·simp only [colS, if_pos e]; exact h1
   ·simp only [colS, if_pos e]; exact h2
   ·simp only [if_pos e]; omega
  ·have e0 : ¬ β % 2 = 0 := by omega
   have := Q4g (gsp m β) (β * m) (m - 2 - q) (m - 1 - q) (by omega)
   have := Q2w (gsp m β) (β * m) (m - 1 - q)
   have := Q2w (gsp m (β + 1)) (β * m + m) (m - 1 - (m - 2 - q))
   refine ⟨(β, m - 2 - q), ?_, (β, m - 1 - q), ?_, Or.inr ⟨?_, ?_⟩, ?_⟩
   ·simp only [Finset.mem_product, Finset.mem_range]; omega
   ·simp only [Finset.mem_product, Finset.mem_range]; omega
   ·simp only [colS, if_neg e0]
    rw [show m - 1 - (m - 2 - q) = q + 1 by omega]; exact h2
   ·simp only [colS, if_neg e0]
    rw [show m - 1 - (m - 1 - q) = q by omega]; exact h1
   ·simp only [if_neg e0]; omega
theorem Q3q (m : ℕ) (hm : 2 ≤ m) : KM (Comb m (4 * ((m * m + 1) * m)) (chTNC ((m * m + 1) * m))) m := by
 have hg := Q51 m hm
 refine Q3r m _ hm rfl _ (fun β p => pXT ((m * m + 1) * m) (gsp m β) (β * m) p)
  (fun β p => pXT ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p)) ?_ ?_ ?_ ?_ ?_
 ·intro β p hβ hp
  have := Q0g m β hβ
  have := Q3z ((m * m + 1) * m) (gsp m β) (β * m) p
  have := Q3z ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p)
  omega
 ·intro β p p' hβ hp
  exact ⟨Q67 _ _ _ _ _ hp.1, Q67 _ _ _ _ _ (by omega)⟩
 ·intro β β' p p' h
  have := Nat.mul_le_mul_right m h.1
  rw [Nat.add_mul] at this
  have := Q3z ((m * m + 1) * m) (gsp m β') (β' * m) p'
  have := Q3z ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p)
  omega
 ·intro β p hβ hp e
  have := Q0g m β hβ
  have h1 := Q6a _ p m (hg (β + 1)) hp
  have h2 := chT ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (sw (gsp m (β + 1)) p) (by omega)
   (by have := hg (β + 1); omega)
  rw [Q6o] at h2
  exact ⟨_, Or.inr rfl, by rwa [show m - 1 - (m - 1 - sw (gsp m (β + 1)) p) =
   sw (gsp m (β + 1)) p by omega]⟩
 ·intro β p hβ hp e
  have := Q0g m β (by omega)
  have h2 := chT ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) p (by omega) (by have := hg (β + 1); omega)
  exact ⟨_, Or.inl rfl, by rwa [Nat.add_one_mul β m]⟩
theorem Q4f (m : ℕ) (hm : 2 ≤ m) : KM (Comb m (4 * ((m * m + 1) * m)) (chNC ((m * m + 1) * m))) m := by
 have hg := Q51 m hm
 refine Q3r m _ hm rfl _ (fun β p => pXN ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p))
  (fun β p => pXN ((m * m + 1) * m) (gsp m β) (β * m) p) ?_ ?_ ?_ ?_ ?_
 ·intro β p hβ hp
  have := Q0g m β hβ
  have := Q3y ((m * m + 1) * m) (gsp m β) (β * m) p (by omega)
  have := Q3y ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p) (by omega)
  omega
 ·intro β p p' hβ hp
  have := Q0g m β hβ
  exact ⟨Q66 _ _ _ _ _ ⟨by omega, by omega⟩, Q66 _ _ _ _ _ ⟨hp.1, by omega⟩⟩
 ·intro β β' p p' h
  have := Nat.mul_le_mul_right m h.1
  rw [Nat.add_mul] at this
  have := Q0g m β (by omega)
  have := Q0g m β' h.2.1
  have := Q3y ((m * m + 1) * m) (gsp m β') (β' * m) p' (by omega)
  have := Q3y ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (m - 1 - p) (by omega)
  omega
 ·intro β p hβ hp e
  have := Q0g m β hβ
  have h1 := Q6a _ p m (hg (β + 1)) hp
  have h2 := chN ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) (sw (gsp m (β + 1)) p) (by omega)
   (by have := hg (β + 1); omega)
  rw [Q6o] at h2
  exact ⟨_, Or.inl rfl, by rwa [show m - 1 - (m - 1 - sw (gsp m (β + 1)) p) =
   sw (gsp m (β + 1)) p by omega]⟩
 ·intro β p hβ hp e
  have := Q0g m β (by omega)
  have h2 := chN ((m * m + 1) * m) (gsp m (β + 1)) (β * m + m) p (by omega) (by have := hg (β + 1); omega)
  exact ⟨_, Or.inr rfl, by rwa [Nat.add_one_mul β m]⟩
theorem Q3l (w c p : ℕ) (hp : p < 2 * w) :
  (p + c % (2 * w) < 2 * w ∧ rot (2 * w) c p = p + c % (2 * w)) ∨
  (2 * w ≤ p + c % (2 * w) ∧ rot (2 * w) c p + 2 * w = p + c % (2 * w)) := by
 have hc := Nat.mod_lt c (show 0 < 2 * w by omega)
 have e : rot (2 * w) c p = (p + c % (2 * w)) % (2 * w) := by
  simp only [rot]; rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
 rcases Nat.lt_or_ge (p + c % (2 * w)) (2 * w) with h | h
 ·exact Or.inl ⟨h, by rw [e, Nat.mod_eq_of_lt h]⟩
 ·refine Or.inr ⟨h, ?_⟩
  rw [e, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
theorem thin {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → α) (M : ℕ) :
  ∃ g : ℕ → ℕ, (∀ i j, i < j → j < M → g i < g j) ∧ (∀ i, i < M → g i < Fintype.card α * M) ∧
   ∃ c, ∀ i, i < M → f (g i) = c := by
 rcases Nat.eq_zero_or_pos M with rfl | hM
 ·exact ⟨id, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), f 0,
   fun _ h => absurd h (Nat.not_lt_zero _)⟩
 have hc : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨f 0⟩
 obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (s := Finset.range (Fintype.card α * M)) (t := Finset.univ) (f := f) (n := M - 1)
  (fun _ _ => Finset.mem_univ _)
  (by rw [Finset.card_univ, Finset.card_range]; exact Nat.mul_lt_mul_of_pos_left (by omega) hc)
 generalize hF : (Finset.range (Fintype.card α * M)).filter (fun x => f x = y) = F at hy
 have hmem : ∀ i (h : i < F.card), f (F.orderEmbOfFin rfl ⟨i, h⟩) = y ∧
   F.orderEmbOfFin rfl ⟨i, h⟩ < Fintype.card α * M := fun i h => by
  have h1 : ∀ x, x ∈ F → f x = y ∧ x < Fintype.card α * M := fun x hx => by
   rw [← hF, Finset.mem_filter, Finset.mem_range] at hx
   exact ⟨hx.2, hx.1⟩
  exact h1 _ (Finset.orderEmbOfFin_mem F rfl ⟨i, h⟩)
 refine ⟨fun i => if h : i < F.card then F.orderEmbOfFin rfl ⟨i, h⟩ else 0, ?_, ?_, y, ?_⟩
 ·intro i j hij hj
  simp only
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact (F.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
 ·intro i hi
  simp only
  rw [dif_pos (by omega)]
  exact (hmem i _).2
 ·intro i hi
  simp only
  rw [dif_pos (by omega)]
  exact (hmem i _).1
def RN (w c D e p : ℕ) : Prop :=
  (p + c % (2 * w) = rot (2 * w) c p + e ∧ rot (2 * w) c p < 2 * w ∧ p < 2 * w) ∧
    (e = 0 ∧ c % (2 * w) ≤ rot (2 * w) c p ∨ e = 2 * w ∧ rot (2 * w) c p < c % (2 * w)) ∧
    (p + D < w ∨ w + D ≤ p)
theorem Q0p (w c D M : ℕ) (φ : ℕ → ℕ) (h2w : ∀ i, i < M → φ i < 2 * w)
  (hinj : ∀ i j, i < j → j < M → φ i ≠ φ j) (hM : 2 * D < M)
  (hb1 : ∀ i, i < M → (φ i + c % (2 * w) < 2 * w ↔ φ 0 + c % (2 * w) < 2 * w))
  (hb2 : ∀ i, i < M → ((w ≤ φ i + D ∧ φ i < w + D) ↔ (w ≤ φ 0 + D ∧ φ 0 < w + D))) :
  ∃ e, ∀ i, i < M → RN w c D e (φ i) := by
 have hgood : ∀ i, i < M → (φ i + D < w ∨ w + D ≤ φ i) := by
  by_contra hcon
  obtain ⟨i0, hcon⟩ := not_forall.1 hcon
  obtain ⟨hi0, hb⟩ := Classical.not_imp.1 hcon
  have hall : ∀ i, i < M → w ≤ φ i + D ∧ φ i < w + D := fun i hi =>
   (hb2 i hi).2 ((hb2 i0 hi0).1 (by omega))
  have hsub : (Finset.range M).image φ ⊆ Finset.Ico (w - D) (w + D) := by
   intro p hp
   obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
   have := hall i (Finset.mem_range.1 hi)
   exact Finset.mem_Ico.2 (by omega)
  have hio : Set.InjOn φ (Finset.range M : Set ℕ) := by
   intro i hi j hj e
   have hi' := Finset.mem_range.1 hi
   have hj' := Finset.mem_range.1 hj
   by_contra hne
   rcases Nat.lt_or_gt_of_ne hne with h | h
   ·exact hinj i j h hj' e
   ·exact hinj j i h hi' e.symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hio, Finset.card_range, Nat.card_Ico] at hc
  omega
 refine ⟨if φ 0 + c % (2 * w) < 2 * w then 0 else 2 * w, fun i hi => ?_⟩
 have h1 := Q3l w c (φ i) (h2w i hi)
 have h2 := hb1 i hi
 have h3 := hgood i hi
 have h4 := h2w i hi
 have h5 := Nat.mod_lt c (show 0 < 2 * w by omega)
 simp only [RN]
 split_ifs <;> omega
theorem Q65 (w c D M T : ℕ) (x x' y y' : ℕ → ℕ)
  (hT : Fintype.card ((Bool × Bool × Bool × Bool) × Bool × Bool × Bool × Bool) * M ≤ T)
  (h2w : ∀ k, k < T → x k < 2 * w ∧ x' k < 2 * w ∧ y k < 2 * w ∧ y' k < 2 * w)
  (hinj : ∀ k l, k < l → l < T → x k ≠ x l ∧ x' k ≠ x' l ∧ y k ≠ y l ∧ y' k ≠ y' l) (hM : 2 * D < M) :
  ∃ g : ℕ → ℕ, (∀ i j, i < j → j < M → g i < g j) ∧ (∀ i, i < M → g i < T) ∧ ∃ e1 e2 e3 e4, ∀ i, i < M →
   RN w c D e1 (x (g i)) ∧ RN w c D e2 (x' (g i)) ∧ RN w c D e3 (y (g i)) ∧ RN w c D e4 (y' (g i)) := by
 obtain ⟨g, hg1, hg2, col, hg3⟩ := thin (fun k =>
  ((decide (x k + c % (2 * w) < 2 * w), decide (x' k + c % (2 * w) < 2 * w),
   decide (y k + c % (2 * w) < 2 * w), decide (y' k + c % (2 * w) < 2 * w)),
  decide (w ≤ x k + D ∧ x k < w + D), decide (w ≤ x' k + D ∧ x' k < w + D),
   decide (w ≤ y k + D ∧ y k < w + D), decide (w ≤ y' k + D ∧ y' k < w + D))) M
 have hg2' : ∀ i, i < M → g i < T := fun i hi => lt_of_lt_of_le (hg2 i hi) hT
 have hb : ∀ i, i < M → _ := fun i hi => (hg3 i hi).trans (hg3 0 (by omega)).symm
 simp only [Prod.mk.injEq, decide_eq_decide] at hb
 have hi4 := fun i j (hij : i < j) (hj : j < M) => hinj (g i) (g j) (hg1 i j hij hj) (hg2' j hj)
 obtain ⟨e1, h1⟩ := Q0p w c D M (fun i => x (g i)) (fun i hi => (h2w _ (hg2' i hi)).1)
  (fun i j hij hj => (hi4 i j hij hj).1) hM (fun i hi => (hb i hi).1.1) (fun i hi => (hb i hi).2.1)
 obtain ⟨e2, h2⟩ := Q0p w c D M (fun i => x' (g i)) (fun i hi => (h2w _ (hg2' i hi)).2.1)
  (fun i j hij hj => (hi4 i j hij hj).2.1) hM (fun i hi => (hb i hi).1.2.1) (fun i hi => (hb i hi).2.2.1)
 obtain ⟨e3, h3⟩ := Q0p w c D M (fun i => y (g i)) (fun i hi => (h2w _ (hg2' i hi)).2.2.1)
  (fun i j hij hj => (hi4 i j hij hj).2.2.1) hM (fun i hi => (hb i hi).1.2.2.1) (fun i hi => (hb i hi).2.2.2.1)
 obtain ⟨e4, h4⟩ := Q0p w c D M (fun i => y' (g i)) (fun i hi => (h2w _ (hg2' i hi)).2.2.2)
  (fun i j hij hj => (hi4 i j hij hj).2.2.2) hM (fun i hi => (hb i hi).1.2.2.2) (fun i hi => (hb i hi).2.2.2.2)
 exact ⟨g, hg1, hg2', e1, e2, e3, e4, fun i hi => ⟨h1 i hi, h2 i hi, h3 i hi, h4 i hi⟩⟩
def zz (M : ℕ) (X X' F F' : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < 2 * M then (if j % 2 = 0 then X (j / 2) else X' (j / 2))
  else (if j % 2 = 0 then F ((j - 2 * M) / 2) else F' ((j - 2 * M) / 2))
theorem Q0 (M : ℕ) (X X' F F' : ℕ → ℕ) (k : ℕ) (hk : k < M) :
  zz M X X' F F' (2 * k) = X k ∧ zz M X X' F F' (2 * k + 1) = X' k ∧
  zz M X X' F F' (2 * M + 2 * k) = F k ∧ zz M X X' F F' (2 * M + 2 * k + 1) = F' k := by
 simp only [zz]
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rw [if_pos (by omega), if_pos (by omega), show 2 * k / 2 = k by omega]
 ·rw [if_pos (by omega), if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
 ·rw [if_neg (by omega), if_pos (by omega), show (2 * M + 2 * k - 2 * M) / 2 = k by omega]
 ·rw [if_neg (by omega), if_neg (by omega), show (2 * M + 2 * k + 1 - 2 * M) / 2 = k by omega]
theorem lin4 {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (m M : ℕ) (X X' F F' : ℕ → ℕ)
  (ch : ℕ → ℕ → Prop) (ht : 2 * m ≤ t) (hKM : KM (Comb m (4 * M) ch) m)
  (h1 : ∀ k, k < M → X k < X' k ∧ X' k < 2 * w ∧ F k < F' k ∧ F' k < 2 * w ∧ (X k + m < w ∨ w + m ≤ X k) ∧
   (X' k + m < w ∨ w + m ≤ X' k) ∧ (F k + m < w ∨ w + m ≤ F k) ∧ (F' k + m < w ∨ w + m ≤ F' k))
  (h2 : ∀ k, k + 1 < M → X' k < X (k + 1) ∧ F' k < F (k + 1)) (h3 : X' (M - 1) < F 0)
  (hch : ∀ j j', ch j j' → ChordP w u d r (zz M X X' F F' j) (zz M X X' F F' j')) :
  KModel w t u d r m := by
 have hcl : ∀ j, j < 4 * M → ∃ k, k < M ∧ (j = 2 * k ∨ j = 2 * k + 1 ∨ j = 2 * M + 2 * k ∨
   j = 2 * M + 2 * k + 1) := by
  intro j hj
  by_cases h : j < 2 * M
  ·exact ⟨j / 2, by omega, by omega⟩
  ·exact ⟨(j - 2 * M) / 2, by omega, by omega⟩
 refine Q2t w t u d r m (4 * M) m ch (zz M X X' F F') ht ?_ ?_ ?_ (fun j j' _ _ h => hch j j' h) hKM
 ·intro j hj
  obtain ⟨k, hk, rfl | rfl | rfl | rfl⟩ := hcl j (by omega)
  ·rw [(Q0 M X X' F F' k hk).1, (Q0 M X X' F F' k hk).2.1]; exact (h1 k hk).1
  ·rw [(Q0 M X X' F F' k hk).2.1]
   by_cases hk' : k + 1 < M
   ·rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, (Q0 M X X' F F' (k + 1) hk').1]
    exact (h2 k hk').1
   ·obtain rfl : k = M - 1 := by omega
    rw [show 2 * (M - 1) + 1 + 1 = 2 * M + 2 * 0 by omega, (Q0 M X X' F F' 0 (by omega)).2.2.1]
    exact h3
  ·rw [(Q0 M X X' F F' k hk).2.2.1, (Q0 M X X' F F' k hk).2.2.2]; exact (h1 k hk).2.2.1
  ·rw [(Q0 M X X' F F' k hk).2.2.2, show 2 * M + 2 * k + 1 + 1 = 2 * M + 2 * (k + 1) by omega,
    (Q0 M X X' F F' (k + 1) (by omega)).2.2.1]
   exact (h2 k (by omega)).2
 ·intro j hj
  obtain ⟨k, hk, rfl | rfl | rfl | rfl⟩ := hcl j hj
  ·rw [(Q0 M X X' F F' k hk).1]; have := h1 k hk; omega
  ·rw [(Q0 M X X' F F' k hk).2.1]; exact (h1 k hk).2.1
  ·rw [(Q0 M X X' F F' k hk).2.2.1]; have := h1 k hk; omega
  ·rw [(Q0 M X X' F F' k hk).2.2.2]; exact (h1 k hk).2.2.2.1
 ·intro j hj
  obtain ⟨k, hk, rfl | rfl | rfl | rfl⟩ := hcl j hj
  ·rw [(Q0 M X X' F F' k hk).1]; exact (h1 k hk).2.2.2.2.1
  ·rw [(Q0 M X X' F F' k hk).2.1]; exact (h1 k hk).2.2.2.2.2.1
  ·rw [(Q0 M X X' F F' k hk).2.2.1]; exact (h1 k hk).2.2.2.2.2.2.1
  ·rw [(Q0 M X X' F F' k hk).2.2.2]; exact (h1 k hk).2.2.2.2.2.2.2
theorem Q6 {n : ℕ} {w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {p q : ℕ}
  (h : ChordP w u d r p q) : ChordP w u d r q p := by
 obtain ⟨x, y, hN, h⟩ := h
 exact ⟨x, y, hN, h.symm⟩
theorem Q6g {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (m M T : ℕ) (ht : 2 * m ≤ t)
  (hKM : KM (Comb m (4 * M) (chNC M)) m) (hM : 0 < M)
  (hT : Fintype.card ((Bool × Bool × Bool × Bool) × Bool × Bool × Bool × Bool) * (M + 2 * m + 2) ≤ T)
  (hpat : PatNC w u d r T) : KModel w t u d r m := by
 obtain ⟨c, x, x', y, y', hA, hB⟩ := hpat
 have hBB : ∀ l k, k < l → l < T → rot (2 * w) c (x' k) < rot (2 * w) c (x l) ∧
   rot (2 * w) c (y' l) < rot (2 * w) c (y k) := by
  intro l
  induction l with
  | zero => exact fun k h => absurd h (Nat.not_lt_zero k)
  | succ l ih =>
   intro k hk hl
   rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
   ·have := ih k h (by omega)
    have := hA l (by omega)
    have := hB l hl
    omega
   ·exact hB k hl
 obtain ⟨g, hg1, hg2, e1, e2, e3, e4, hN⟩ := Q65 w c m (M + 2 * m + 2) T x x' y y' hT
  (fun k hk => ⟨(hA k hk).1, (hA k hk).2.1, (hA k hk).2.2.1, (hA k hk).2.2.2.1⟩)
  (fun k l hkl hl => by
   have := hBB l k hkl hl
   have := hA k (by omega)
   have := hA l hl
   refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg (rot (2 * w) c) e; omega)) (by omega)
 simp only [RN] at hN
 have E := fun i (hi : i < M + 2 * m + 2) =>
  And.intro (hN i hi).1.1 (And.intro (hN i hi).2.1.1 (And.intro (hN i hi).2.2.1.1 (hN i hi).2.2.2.1))
 have F1 := fun i (hi : i < M + 2 * m + 2) => (hA (g i) (hg2 i hi)).2.2.2.2
 have F2 := fun i j (hij : i < j) (hj : j < M + 2 * m + 2) => hBB (g j) (g i) (hg1 i j hij hj) (hg2 j hj)
 have E0 := E 0 (by omega)
 have E1 := E 1 (by omega)
 have G0 := (F1 0 (by omega)).2.2
 have G1 := (F1 1 (by omega)).2.2
 have G01 := F2 0 1 (by omega) (by omega)
 obtain rfl : e1 = e2 := by
  have := (hN 0 (by omega)).1.2.1
  have := (hN 0 (by omega)).2.1.2.1
  have := (hN 1 (by omega)).1.2.1
  omega
 obtain rfl : e3 = e4 := by
  have := (hN 0 (by omega)).2.2.1.2.1
  have := (hN 1 (by omega)).2.2.2.2.1
  have := (hN 1 (by omega)).2.2.1.2.1
  omega
 have he31 : e1 = e3 ∨ (e1 = 2 * w ∧ e3 = 0) := by
  have := (hN 0 (by omega)).1.2.1
  have := (hN 0 (by omega)).2.2.1.2.1
  omega
 clear E0 E1 G0 G1 G01
 rcases he31 with rfl | ⟨rfl, rfl⟩
 ·refine lin4 w t u d r m M (fun i => x (g i)) (fun i => x' (g i)) (fun i => y (g (M - 1 - i)))
   (fun i => y' (g (M - 1 - i))) (chNC M) ht hKM ?_ ?_ ?_ ?_
  ·intro k hk
   have h1 := E k (by omega)
   have h2 := E (M - 1 - k) (by omega)
   have h3 := (F1 k (by omega)).2.2
   have h4 := (F1 (M - 1 - k) (by omega)).2.2
   exact ⟨by omega, by omega, by omega, by omega, (hN k (by omega)).1.2.2, (hN k (by omega)).2.1.2.2,
    (hN (M - 1 - k) (by omega)).2.2.1.2.2, (hN (M - 1 - k) (by omega)).2.2.2.2.2⟩
  ·intro k hk
   refine ⟨?_, ?_⟩
   ·have := E k (by omega)
    have := E (k + 1) (by omega)
    have := F2 k (k + 1) (by omega) (by omega)
    omega
   ·have := E (M - 1 - k) (by omega)
    have := E (M - 1 - (k + 1)) (by omega)
    have := F2 (M - 1 - (k + 1)) (M - 1 - k) (by omega) (by omega)
    omega
  ·have := E (M - 1) (by omega)
   have := (F1 (M - 1) (by omega)).2.2
   simp only [Nat.sub_zero]; omega
  ·rintro j j' ⟨k, hk, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
   ·obtain rfl : j' = 2 * M + 2 * (M - 1 - k) := by omega
    rw [(Q0 M _ _ _ _ k hk).1, (Q0 M _ _ _ _ (M - 1 - k) (by omega)).2.2.1,
     show M - 1 - (M - 1 - k) = k by omega]
    exact (F1 k (by omega)).1
   ·obtain rfl : j' = 2 * M + 2 * (M - 1 - k) + 1 := by omega
    rw [(Q0 M _ _ _ _ k hk).2.1, (Q0 M _ _ _ _ (M - 1 - k) (by omega)).2.2.2,
     show M - 1 - (M - 1 - k) = k by omega]
    exact (F1 k (by omega)).2.1
 ·refine lin4 w t u d r m M (fun i => y (g (M - 1 - i))) (fun i => y' (g (M - 1 - i))) (fun i => x (g i))
   (fun i => x' (g i)) (chNC M) ht hKM ?_ ?_ ?_ ?_
  ·intro k hk
   have h1 := E k (by omega)
   have h2 := E (M - 1 - k) (by omega)
   have h3 := (F1 k (by omega)).2.2
   have h4 := (F1 (M - 1 - k) (by omega)).2.2
   exact ⟨by omega, by omega, by omega, by omega, (hN (M - 1 - k) (by omega)).2.2.1.2.2,
    (hN (M - 1 - k) (by omega)).2.2.2.2.2, (hN k (by omega)).1.2.2, (hN k (by omega)).2.1.2.2⟩
  ·intro k hk
   refine ⟨?_, ?_⟩
   ·have := E (M - 1 - k) (by omega)
    have := E (M - 1 - (k + 1)) (by omega)
    have := F2 (M - 1 - (k + 1)) (M - 1 - k) (by omega) (by omega)
    omega
   ·have := E k (by omega)
    have := E (k + 1) (by omega)
    have := F2 k (k + 1) (by omega) (by omega)
    omega
  ·have := E 0 (by omega)
   simp only [show M - 1 - (M - 1) = 0 by omega]; omega
  ·rintro j j' ⟨k, hk, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
   ·obtain rfl : j' = 2 * M + 2 * (M - 1 - k) := by omega
    rw [(Q0 M _ _ _ _ k hk).1, (Q0 M _ _ _ _ (M - 1 - k) (by omega)).2.2.1]
    exact Q6 (F1 (M - 1 - k) (by omega)).1
   ·obtain rfl : j' = 2 * M + 2 * (M - 1 - k) + 1 := by omega
    rw [(Q0 M _ _ _ _ k hk).2.1, (Q0 M _ _ _ _ (M - 1 - k) (by omega)).2.2.2]
    exact Q6 (F1 (M - 1 - k) (by omega)).2.1
theorem Q6c {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (m M T : ℕ) (ht : 2 * m ≤ t)
  (hKM : KM (Comb m (4 * M) (chTNC M)) m) (hM : 0 < M)
  (hT : Fintype.card ((Bool × Bool × Bool × Bool) × Bool × Bool × Bool × Bool) * (M + 2 * m + 2) ≤ T)
  (hpat : PatTNC w u d r T) : KModel w t u d r m := by
 obtain ⟨c, x, x', y, y', hA, hB, hC⟩ := hpat
 have hBB : ∀ l k, k < l → l < T → rot (2 * w) c (x' k) < rot (2 * w) c (x l) ∧
   rot (2 * w) c (y k) < rot (2 * w) c (y' l) := by
  intro l
  induction l with
  | zero => exact fun k h => absurd h (Nat.not_lt_zero k)
  | succ l ih =>
   intro k hk hl
   rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
   ·have := ih k h (by omega)
    have := hA l (by omega)
    have := hB l hl
    omega
   ·exact hB k hl
 obtain ⟨g, hg1, hg2, e1, e2, e3, e4, hN⟩ := Q65 w c m (M + 2 * m + 2) T x x' y y' hT
  (fun k hk => ⟨(hA k hk).1, (hA k hk).2.1, (hA k hk).2.2.1, (hA k hk).2.2.2.1⟩)
  (fun k l hkl hl => by
   have := hBB l k hkl hl
   have := hA k (by omega)
   have := hA l hl
   refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (have := congrArg (rot (2 * w) c) e; omega)) (by omega)
 simp only [RN] at hN
 have E := fun i (hi : i < M + 2 * m + 2) =>
  And.intro (hN i hi).1.1 (And.intro (hN i hi).2.1.1 (And.intro (hN i hi).2.2.1.1 (hN i hi).2.2.2.1))
 have F1 := fun i (hi : i < M + 2 * m + 2) => (hA (g i) (hg2 i hi)).2.2.2.2
 have F2 := fun i j (hij : i < j) (hj : j < M + 2 * m + 2) => hBB (g j) (g i) (hg1 i j hij hj) (hg2 j hj)
 have F3 := fun i j (hi : i < M + 2 * m + 2) (hj : j < M + 2 * m + 2) => hC (g i) (g j) (hg2 i hi) (hg2 j hj)
 have E0 := E 0 (by omega)
 have E1 := E 1 (by omega)
 have G0 := (F1 0 (by omega)).2.2
 have G01 := F2 0 1 (by omega) (by omega)
 have G00 := F3 0 0 (by omega) (by omega)
 obtain rfl : e1 = e2 := by
  have := (hN 0 (by omega)).1.2.1
  have := (hN 0 (by omega)).2.1.2.1
  have := (hN 1 (by omega)).1.2.1
  omega
 obtain rfl : e3 = e4 := by
  have := (hN 0 (by omega)).2.2.1.2.1
  have := (hN 0 (by omega)).2.2.2.2.1
  have := (hN 1 (by omega)).2.2.2.2.1
  omega
 have he31 : e1 = e3 ∨ (e1 = 2 * w ∧ e3 = 0) := by
  have := (hN 0 (by omega)).2.1.2.1
  have := (hN 0 (by omega)).2.2.2.2.1
  omega
 clear E0 E1 G0 G01 G00
 rcases he31 with rfl | ⟨rfl, rfl⟩
 ·refine lin4 w t u d r m M (fun i => x (g i)) (fun i => x' (g i)) (fun i => y' (g i))
   (fun i => y (g i)) (chTNC M) ht hKM ?_ ?_ ?_ ?_
  ·intro k hk
   have h1 := E k (by omega)
   have h3 := (F1 k (by omega)).2.2
   exact ⟨by omega, by omega, by omega, by omega, (hN k (by omega)).1.2.2, (hN k (by omega)).2.1.2.2,
    (hN k (by omega)).2.2.2.2.2, (hN k (by omega)).2.2.1.2.2⟩
  ·intro k hk
   have := E k (by omega)
   have := E (k + 1) (by omega)
   have := F2 k (k + 1) (by omega) (by omega)
   exact ⟨by omega, by omega⟩
  ·have := E (M - 1) (by omega)
   have := E 0 (by omega)
   have := F3 (M - 1) 0 (by omega) (by omega)
   show x' (g (M - 1)) < y' (g 0)
   omega
  ·rintro j j' ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
   ·rw [(Q0 M _ _ _ _ k hk).1, (Q0 M _ _ _ _ k hk).2.2.2]
    exact (F1 k (by omega)).1
   ·rw [(Q0 M _ _ _ _ k hk).2.1, (Q0 M _ _ _ _ k hk).2.2.1]
    exact (F1 k (by omega)).2.1
 ·refine lin4 w t u d r m M (fun i => y' (g i)) (fun i => y (g i)) (fun i => x (g i))
   (fun i => x' (g i)) (chTNC M) ht hKM ?_ ?_ ?_ ?_
  ·intro k hk
   have h1 := E k (by omega)
   have h3 := (F1 k (by omega)).2.2
   exact ⟨by omega, by omega, by omega, by omega, (hN k (by omega)).2.2.2.2.2, (hN k (by omega)).2.2.1.2.2,
    (hN k (by omega)).1.2.2, (hN k (by omega)).2.1.2.2⟩
  ·intro k hk
   have := E k (by omega)
   have := E (k + 1) (by omega)
   have := F2 k (k + 1) (by omega) (by omega)
   exact ⟨by omega, by omega⟩
  ·have := E (M - 1) (by omega)
   have := E 0 (by omega)
   show y (g (M - 1)) < x (g 0)
   omega
  ·rintro j j' ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
   ·rw [(Q0 M _ _ _ _ k hk).1, (Q0 M _ _ _ _ k hk).2.2.2]
    exact Q6 (F1 k (by omega)).2.1
   ·rw [(Q0 M _ _ _ _ k hk).2.1, (Q0 M _ _ _ _ k hk).2.2.1]
    exact Q6 (F1 k (by omega)).1
theorem Q30 {n : ℕ} {w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
  (hinj : ∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) {p q q' : ℕ}
  (h : ChordP w u d r p q) (h' : ChordP w u d r p q') : q = q' := by
 have hs : ∀ x y y', Nxt w u r x y → Nxt w u r x y' → y = y' := by
  intro x y y' h1 h2
  by_contra hne
  have := hinj y y' h1.2.1 h2.2.1 hne (h1.2.2.1.symm.trans h2.2.2.1)
  have := h1.2.2.2.2 y' h2.2.1 h2.2.2.1.symm
  have := h2.2.2.2.2 y h1.2.1 h1.2.2.1.symm
  have := h1.2.2.2.1
  have := h2.2.2.2.1
  omega
 have hp : ∀ x x' y, Nxt w u r x y → Nxt w u r x' y → x = x' := by
  intro x x' y h1 h2
  by_contra hne
  have := hinj x x' h1.1 h2.1 hne (h1.2.2.1.trans h2.2.2.1.symm)
  have := h1.2.2.2.2 x' h2.1 (h2.2.2.1.trans h1.2.2.1.symm)
  have := h2.2.2.2.2 x h1.1 (h1.2.2.1.trans h2.2.2.1.symm)
  have := h1.2.2.2.1
  have := h2.2.2.2.1
  omega
 obtain ⟨x, y, hN, hc⟩ := h
 obtain ⟨x', y', hN', hc'⟩ := h'
 have hx := hN.1
 have hy := hN.2.1
 have hx' := hN'.1
 have hy' := hN'.2.1
 simp only [tpos] at hc hc'
 rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc' with ⟨e, rfl⟩ | ⟨rfl, e⟩
 ·have e1 : x = x' := by
   cases hd : d x <;> cases hd' : d x' <;> simp [hd, hd'] at e <;> omega
  subst e1
  rw [hs x y y' hN hN']
 ·exfalso
  have e1 : x = y' ∧ d x = !d y' := by
   cases hd : d x <;> cases hd' : d y' <;> simp [hd, hd'] at e ⊢ <;> omega
  obtain ⟨rfl, e2⟩ := e1
  cases hd : d x <;> simp [hd] at e2
 ·exfalso
  have e1 : y = x' ∧ d x' = !d y := by
   cases hd : d y <;> cases hd' : d x' <;> simp [hd, hd'] at e ⊢ <;> omega
  obtain ⟨rfl, e2⟩ := e1
  cases hd : d y <;> simp [hd] at e2
 ·have e1 : y = y' := by
   cases hd : d y <;> cases hd' : d y' <;> simp [hd, hd'] at e <;> omega
  subst e1
  rw [hp x x' y hN hN']
theorem Q4h (n m : ℕ) : ∃ T R : ℕ, ∀ (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → (∀ x, x + 1 < w → u x ≠ u (x + 1)) →
  R ≤ t → PatNC w u d r T → KModel w t u d r m :=
 ⟨_, 2 * (m + 2), fun w t u d r _ _ ht hpat => Q1v (Nat.le_add_right m 2)
  (Q6g w t u d r (m + 2) _ _ ht (Q4f (m + 2) (by omega)) (by positivity) le_rfl hpat)⟩
theorem Q40 (n m : ℕ) : ∃ T R : ℕ, ∀ (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → (∀ x, x + 1 < w → u x ≠ u (x + 1)) →
  R ≤ t → PatTNC w u d r T → KModel w t u d r m :=
 ⟨_, 2 * (m + 2), fun w t u d r _ _ ht hpat => Q1v (Nat.le_add_right m 2)
  (Q6c w t u d r (m + 2) _ _ ht (Q3q (m + 2) (by omega)) (by positivity) le_rfl hpat)⟩
theorem Q24 {α : Type*} (r : α → α → Prop) (htr : ∀ a b c, r a b → r b c → r a c) (f : ℕ → α) (T : ℕ)
  (h : ∀ i, i + 1 < T → r (f i) (f (i + 1))) : ∀ j i, i < j → j < T → r (f i) (f j) := by
 intro j
 induction j with
 | zero => exact fun i h => absurd h (Nat.not_lt_zero i)
 | succ j ih =>
  intro i hi hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
  ·exact htr _ _ _ (ih i h1 (by omega)) (h j hj)
  ·exact h i hj
theorem Q0c (f : ℕ → ℕ) (T : ℕ) (h : ∀ i, i + 1 < T → f i < f (i + 1)) :
  ∀ j i, i < j → j < T → f i < f j :=
 Q24 (· < ·) (fun _ _ _ => lt_trans) f T h
theorem Q2o (f : ℕ → ℕ) (T : ℕ) (h : ∀ i, i + 1 < T → f i < f (i + 1)) (i j : ℕ) (hij : i ≤ j)
  (hj : j < T) : f i ≤ f j := by
 rcases Nat.lt_or_eq_of_le hij with h1 | rfl
 ·exact (Q0c f T h j i h1 hj).le
 ·exact le_rfl
theorem Q56 {V : Type*} (G : SimpleGraph V) (U : Finset V) (μ : V → ℕ) (x0 : V)
  (h : ∀ x ∈ U, x = x0 ∨ ∃ y ∈ U, μ y < μ x ∧ G.Adj x y) : PreconnOn G U := by
 have key : ∀ n, ∀ x ∈ U, μ x = n → ReachIn G U x x0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro x hx hn
   rcases h x hx with rfl | ⟨y, hy, hlt, hadj⟩
   ·exact Relation.ReflTransGen.refl
   ·exact Relation.ReflTransGen.head ⟨hadj, hx, hy⟩ (ih _ (hn ▸ hlt) y hy rfl)
 exact fun a ha b hb => (key _ a ha rfl).trans (Q22 (key _ b hb rfl))
def Can (Ch : ℕ → ℕ → Prop) (G : ℕ → Prop) (D m : ℕ) : Prop :=
  ∃ (N : ℕ) (z : ℕ → ℕ), (∀ j, j + 1 < N → z j < z (j + 1)) ∧ (∀ j, j < N → G (z j)) ∧
    KM (Comb D N fun j j' => Ch (z j) (z j')) m
theorem Q3t {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (D m : ℕ) (ht : 2 * D ≤ t)
  (h : Can (ChordP w u d r) (fun p => p < 2 * w ∧ (p + D < w ∨ w + D ≤ p)) D m) : KModel w t u d r m := by
 obtain ⟨N, z, h1, h2, h3⟩ := h
 exact Q2t w t u d r D N m _ z ht h1 (fun j hj => (h2 j hj).1) (fun j hj => (h2 j hj).2)
  (fun _ _ _ _ h => h) h3
theorem Q61 (D N N' m : ℕ) (ch ch' : ℕ → ℕ → Prop) (f : ℕ → ℕ) (hf : ∀ j, j < N → f j < N')
  (hinj : ∀ i j, i < N → j < N → f i = f j → i = j)
  (hs : ∀ j, j + 1 < N → f j + 1 = f (j + 1) ∨ f (j + 1) + 1 = f j)
  (hc : ∀ i j, i < N → j < N → ch i j → ch' (f i) (f j) ∨ ch' (f j) (f i)) :
  KM (Comb D N ch) m → KM (Comb D N' ch') m := by
 classical
 have key : ∀ a b : Fin D × Fin N, CombRel ch (a.1.1, a.2.1) (b.1.1, b.2.1) →
   CombRel ch' (a.1.1, f a.2.1) (b.1.1, f b.2.1) ∨ CombRel ch' (b.1.1, f b.2.1) (a.1.1, f a.2.1) := by
  rintro a b (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩)
  ·simp only at e1 e2
   have := hs a.2.1 (by have := b.2.2; omega)
   rw [e2] at this
   rcases this with h | h
   ·exact Or.inl (Or.inl ⟨e1, h⟩)
   ·exact Or.inr (Or.inl ⟨e1.symm, h⟩)
  ·simp only at e1 e2
   exact Or.inl (Or.inr (Or.inl ⟨by rw [e1], e2⟩))
  ·rcases hc _ _ a.2.2 b.2.2 e3 with h | h
   ·exact Or.inl (Or.inr (Or.inr ⟨e1, e2, h⟩))
   ·exact Or.inr (Or.inr (Or.inr ⟨e2, e1, h⟩))
 have hne : ∀ a b : Fin D × Fin N, a ≠ b →
   ((a.1, (⟨f a.2.1, hf _ a.2.2⟩ : Fin N')) : Fin D × Fin N') ≠ (b.1, ⟨f b.2.1, hf _ b.2.2⟩) := by
  intro a b hab e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  exact hab (Prod.ext e.1 (Fin.ext (hinj _ _ a.2.2 b.2.2 e.2)))
 refine Q3s _ _ (fun a => {(a.1, ⟨f a.2.1, hf _ a.2.2⟩)}) m (fun a => Finset.singleton_nonempty _) ?_ ?_ ?_
 ·intro a b hab
  rw [Finset.disjoint_singleton]
  exact hne a b hab
 ·intro a x hx y hy
  rw [Finset.mem_singleton] at hx hy
  rw [hx, hy]; exact Relation.ReflTransGen.refl
 ·intro a b hab
  refine ⟨_, Finset.mem_singleton_self _, _, Finset.mem_singleton_self _, hne a b hab.1, ?_⟩
  rcases hab.2 with h | h
  ·exact key a b h
  ·exact (key b a h).symm
theorem Q5b (Ch : ℕ → ℕ → Prop) (G : ℕ → Prop) (D m L : ℕ)
  (h : Can (fun p q => Ch (L - p) (L - q)) (fun p => p ≤ L ∧ G (L - p)) D m) : Can Ch G D m := by
 obtain ⟨N, z, h1, h2, h3⟩ := h
 have hz := Q0c z N h1
 refine ⟨N, fun j => L - z (N - 1 - j), fun j hj => ?_, fun j hj => (h2 _ (by omega)).2, ?_⟩
 ·have := hz (N - 1 - j) (N - 1 - (j + 1)) (by omega) (by omega)
  have := (h2 (N - 1 - j) (by omega)).1
  simp only; omega
 ·refine Q61 D N N m _ _ (fun j => N - 1 - j) (fun j hj => by omega) (fun i j hi hj e => by omega)
   (fun j hj => by omega) (fun i j hi hj e => Or.inl ?_) h3
  simp only
  rw [show N - 1 - (N - 1 - i) = i by omega, show N - 1 - (N - 1 - j) = j by omega]
  exact e
theorem enum (P : Finset ℕ) : ∃ z : ℕ → ℕ, (∀ j, j + 1 < P.card → z j < z (j + 1)) ∧
  (∀ j, j < P.card → z j ∈ P) ∧ ∀ p ∈ P, ∃ j, j < P.card ∧ z j = p := by
 refine ⟨fun j => if h : j < P.card then P.orderEmbOfFin rfl ⟨j, h⟩ else 0, ?_, ?_, ?_⟩
 ·intro j hj
  simp only [dif_pos hj, dif_pos (show j < P.card by omega)]
  exact (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
 ·intro j hj
  simp only [dif_pos hj]
  exact P.orderEmbOfFin_mem rfl _
 ·intro p hp
  have : p ∈ Set.range (P.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨⟨j, hj⟩, rfl⟩ := this
  exact ⟨j, hj, by simp only [dif_pos hj]⟩
theorem vlin {ι : Type*} (Ch : ℕ → ℕ → Prop) (G : ℕ → Prop) (m N' : ℕ) (Z' : ℕ → ℕ)
  (ch' : ℕ → ℕ → Prop) (S : Finset ι) (pos own ν : ι → ℕ) (hKM : KM (Comb m N' ch') m)
  (hZ' : ∀ J, J + 1 < N' → Z' J < Z' (J + 1)) (hG : ∀ a ∈ S, G (pos a))
  (hinj : ∀ a ∈ S, ∀ b ∈ S, pos a = pos b → a = b)
  (hZ : ∀ J, J < N' → ∃ a ∈ S, pos a = Z' J ∧ own a = J)
  (hc : ∀ a ∈ S, pos a = Z' (own a) ∨ ∃ b ∈ S, own b = own a ∧ ν b < ν a ∧ (Ch (pos a) (pos b) ∨
   ∀ c ∈ S, ¬ (pos a < pos c ∧ pos c < pos b) ∧ ¬ (pos b < pos c ∧ pos c < pos a)))
  (hch : ∀ J J', J < N' → J' < N' → ch' J J' →
   ∃ a ∈ S, ∃ b ∈ S, own a = J ∧ own b = J' ∧ Ch (pos a) (pos b)) :
  Can Ch G (m + 1) m := by
 classical
 obtain ⟨z, hz1, hz2, hz3⟩ := enum (S.image pos)
 generalize (S.image pos).card = N at hz1 hz2 hz3
 refine ⟨N, z, hz1, fun j hj => ?_, ?_⟩
 ·obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (hz2 j hj); exact e ▸ hG a ha
 have hzle := Q2o z N hz1
 have hZle := Q2o Z' N' hZ'
 have hzlt : ∀ i j, i < N → j < N → z i < z j → i < j := fun i j hi hj h => by
  by_contra hc
  have := hzle j i (by omega) hi
  omega
 have hzinj : ∀ i j, i < N → j < N → z i = z j → i = j := fun i j hi hj e => by
  rcases Nat.lt_trichotomy i j with h | h | h
  ·exact absurd e (Q0c z N hz1 j i h hj).ne
  ·exact h
  ·exact absurd e (Q0c z N hz1 i j h hi).ne'
 have hrep : ∀ j : Fin N, ∃ a, a ∈ S ∧ pos a = z j := fun j => by
  obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (hz2 j j.2); exact ⟨a, ha, e⟩
 choose rep hrep1 hrep2 using hrep
 have hidx : ∀ a ∈ S, ∃ j : Fin N, z j = pos a ∧ rep j = a := fun a ha => by
  obtain ⟨j, hj, e⟩ := hz3 _ (Finset.mem_image_of_mem pos ha)
  exact ⟨⟨j, hj⟩, e, hinj _ (hrep1 _) _ ha ((hrep2 ⟨j, hj⟩).trans e)⟩
 have hport : ∀ J : Fin N', ∃ j : Fin N, z j = Z' J ∧ own (rep j) = J := fun J => by
  obtain ⟨a, ha, e1, e2⟩ := hZ J J.2
  obtain ⟨j, e3, e4⟩ := hidx a ha
  exact ⟨j, e3.trans e1, by rw [e4, e2]⟩
 let Q : Fin m × Fin N' → Fin (m + 1) × Fin N → Prop := fun a x =>
  (x.1.1 = a.1.1 + 1 ∧ Z' a.2.1 ≤ z x.2.1 ∧ (a.2.1 + 1 < N' → z x.2.1 < Z' (a.2.1 + 1))) ∨
   (a.1.1 = 0 ∧ x.1.1 = 0 ∧ own (rep x.2) = a.2.1)
 obtain ⟨B, hB⟩ : ∃ B : Fin m × Fin N' → Finset (Fin (m + 1) × Fin N), ∀ a x, x ∈ B a ↔ Q a x :=
  ⟨fun a => Finset.univ.filter (Q a), fun a x => by simp⟩
 have hgr := Q27 (m + 1) N fun j j' => Ch (z j) (z j')
 refine Q3s _ _ B m ?_ ?_ ?_ ?_ hKM
 ·intro a
  obtain ⟨j, e1, -⟩ := hport a.2
  exact ⟨(⟨a.1.1 + 1, by have := a.1.2; omega⟩, j),
   (hB a _).2 (Or.inl ⟨rfl, e1.ge, fun h => e1 ▸ hZ' _ h⟩)⟩
 ·intro a b hab
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [hB] at hx hx'
  apply hab
  have hJ : a.2.1 = b.2.1 → a.1.1 = b.1.1 → a = b := fun h1 h2 => Prod.ext (Fin.ext h2) (Fin.ext h1)
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hx' with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
  ·refine hJ ?_ (by omega)
   by_contra hne
   rcases Nat.lt_or_gt_of_ne hne with h | h
   ·have := h3 (by have := b.2.2; omega)
    have := hZle (a.2.1 + 1) b.2.1 (by omega) b.2.2
    omega
   ·have := h6 (by have := a.2.2; omega)
    have := hZle (b.2.1 + 1) a.2.1 (by omega) a.2.2
    omega
  ·omega
  ·omega
  ·exact hJ (h3.symm.trans h6) (by omega)
 ·intro a
  obtain ⟨j0, e1, e2⟩ := hport a.2
  have ha1 := a.1.2
  refine Q56 _ _ (fun x => if x.1.1 = 0 then N + 1 + ν (rep x.2) else x.2.1)
   (⟨a.1.1 + 1, by omega⟩, j0) ?_
  intro x hx
  rw [hB] at hx
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  ·by_cases hj : x.2 = j0
   ·exact Or.inl (Prod.ext (Fin.ext h1) hj)
   ·have hlt : j0.1 < x.2.1 := hzlt _ _ j0.2 x.2.2 (by
     have : z x.2.1 ≠ z j0.1 := fun e => hj (Fin.ext (hzinj _ _ x.2.2 j0.2 e))
     omega)
    have := hzle j0.1 (x.2.1 - 1) (by omega) (by omega)
    have := hz1 (x.2.1 - 1) (by have := x.2.2; omega)
    rw [show x.2.1 - 1 + 1 = x.2.1 by omega] at this
    refine Or.inr ⟨(x.1, ⟨x.2.1 - 1, by omega⟩), (hB a _).2 (Or.inl ⟨h1, by simp only; omega, fun h => by
     have := h3 h; simp only; omega⟩), ?_, hgr _ _ (Or.inl ⟨rfl, Or.inr (by simp only; omega)⟩)⟩
    simp only [show x.1.1 ≠ 0 by omega, if_false]; omega
  ·rcases hc _ (hrep1 x.2) with h | ⟨b, hb, hb1, hb2, hb3⟩
   ·have hj : x.2 = j0 := Fin.ext (hzinj _ _ x.2.2 j0.2 (by rw [← hrep2, h, h3, e1]))
    refine Or.inr ⟨(⟨1, by omega⟩, j0), (hB a _).2 (Or.inl ⟨by simp only; omega, e1.ge,
     fun h => e1 ▸ hZ' _ h⟩), ?_, hgr _ _ (Or.inr ⟨by rw [hj], Or.inl (by simp only; omega)⟩)⟩
    simp only [h2, if_true]; have := j0.2; simp; omega
   ·obtain ⟨jb, e3, e4⟩ := hidx b hb
    have hne : jb.1 ≠ x.2.1 := fun e => by
     rw [show jb = x.2 from Fin.ext e] at e4; rw [e4] at hb2; omega
    refine Or.inr ⟨(x.1, jb), (hB a _).2 (Or.inr ⟨h1, h2, by rw [e4, hb1, h3]⟩), ?_, ?_⟩
    ·simp only [h2, if_true, e4]; omega
    ·rcases hb3 with h | h
     ·exact ⟨fun e => hne (by rw [e]), Or.inl (Or.inr (Or.inr ⟨h2, h2, by
       simp only; rw [← hrep2, e3]; exact h⟩))⟩
     ·refine hgr _ _ (Or.inl ⟨rfl, ?_⟩)
      simp only
      have hlt1 := hzlt x.2.1 jb.1 x.2.2 jb.2
      have hlt2 := hzlt jb.1 x.2.1 jb.2 x.2.2
      have hle1 := hzle x.2.1 jb.1
      have hle2 := hzle jb.1 x.2.1
      have hjb := jb.2
      have hx2 := x.2.2
      by_contra hcon
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      ·have h5 := (h _ (hrep1 ⟨jb.1 + 1, by omega⟩)).2
       rw [hrep2, hrep2, ← e3] at h5
       have := hz1 jb.1 (by omega)
       have := Q0c z N hz1 x.2.1 (jb.1 + 1) (by omega) (by omega)
       exact h5 ⟨by assumption, by assumption⟩
      ·have h5 := (h _ (hrep1 ⟨x.2.1 + 1, by omega⟩)).1
       rw [hrep2, hrep2, ← e3] at h5
       have := hz1 x.2.1 (by omega)
       have := Q0c z N hz1 jb.1 (x.2.1 + 1) (by omega) (by omega)
       exact h5 ⟨by assumption, by assumption⟩
 ·have H : ∀ a b : Fin m × Fin N', a ≠ b → CombRel ch' (a.1.1, a.2.1) (b.1.1, b.2.1) →
    ∃ x ∈ B a, ∃ y ∈ B b, (Comb (m + 1) N fun j j' => Ch (z j) (z j')).Adj x y := by
   rintro a b hab (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩)
   ·simp only at e1 e2
    obtain ⟨j, f1, -⟩ := hport a.2
    obtain ⟨j', f2, -⟩ := hport b.2
    have ha1 := a.1.2
    have hb2 := b.2.2
    have := hZ' a.2.1 (by omega)
    have := hzlt j.1 j'.1 j.2 j'.2 (by rw [f1, f2, ← e2]; exact this)
    have := hzle j.1 (j'.1 - 1) (by omega) (by omega)
    have := hz1 (j'.1 - 1) (by omega)
    rw [show j'.1 - 1 + 1 = j'.1 by omega] at this
    refine ⟨(⟨a.1.1 + 1, by omega⟩, ⟨j'.1 - 1, by omega⟩), (hB a _).2 (Or.inl ⟨rfl, by simp only; omega,
     fun _ => by simp only; rw [e2]; omega⟩), (⟨b.1.1 + 1, by omega⟩, j'),
     (hB b _).2 (Or.inl ⟨rfl, f2.ge, fun h => f2 ▸ hZ' _ h⟩),
     hgr _ _ (Or.inl ⟨by simp only; omega, Or.inl (by simp only; omega)⟩)⟩
   ·simp only at e1 e2
    obtain ⟨j, f1, -⟩ := hport a.2
    have hb1 := b.1.2
    refine ⟨(⟨a.1.1 + 1, by omega⟩, j), (hB a _).2 (Or.inl ⟨rfl, f1.ge, fun h => f1 ▸ hZ' _ h⟩),
     (⟨b.1.1 + 1, by omega⟩, j), (hB b _).2 (Or.inl ⟨rfl, by rw [← e1]; exact f1.ge,
      fun h => by rw [← e1] at h ⊢; exact f1 ▸ hZ' _ h⟩),
     hgr _ _ (Or.inr ⟨rfl, Or.inl (by simp only; omega)⟩)⟩
   ·simp only at e1 e2 e3
    obtain ⟨a', ha', b', hb', f1, f2, f3⟩ := hch _ _ a.2.2 b.2.2 e3
    obtain ⟨j, g1, g2⟩ := hidx a' ha'
    obtain ⟨j', g3, g4⟩ := hidx b' hb'
    refine ⟨(⟨0, by omega⟩, j), (hB a _).2 (Or.inr ⟨e1, rfl, by rw [g2, f1]⟩), (⟨0, by omega⟩, j'),
     (hB b _).2 (Or.inr ⟨e2, rfl, by rw [g4, f2]⟩), fun e => hab ?_,
     Or.inl (Or.inr (Or.inr ⟨rfl, rfl, by simp only; rw [g1, g3]; exact f3⟩))⟩
    simp only [Prod.mk.injEq, true_and] at e
    rw [e, g4] at g2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by rw [← f1, ← f2, g2]))
  intro a b hab
  rcases hab.2 with h | h
  ·exact H a b hab.1 h
  ·obtain ⟨y, hy, x, hx, e⟩ := H b a hab.1.symm h
   exact ⟨x, hx, y, hy, e.symm⟩
theorem Q43 (M : ℕ) (A A' B B' : ℕ → ℕ) (h1 : ∀ k, k < M → A k < A' k ∧ B k < B' k)
  (h2 : ∀ k, k + 1 < M → A' k < A (k + 1) ∧ B' k < B (k + 1)) (h3 : A' (M - 1) < B 0) :
  ∀ j, j + 1 < 4 * M → zz M A A' B B' j < zz M A A' B B' (j + 1) := by
 intro j hj
 obtain ⟨k, hk, rfl | rfl | rfl | rfl⟩ : ∃ k, k < M ∧ (j = 2 * k ∨ j = 2 * k + 1 ∨ j = 2 * M + 2 * k ∨
   j = 2 * M + 2 * k + 1) := by
  by_cases h : j < 2 * M
  ·exact ⟨j / 2, by omega, by omega⟩
  ·exact ⟨(j - 2 * M) / 2, by omega, by omega⟩
 ·rw [(Q0 M A A' B B' k hk).1, (Q0 M A A' B B' k hk).2.1]; exact (h1 k hk).1
 ·rw [(Q0 M A A' B B' k hk).2.1]
  by_cases hk' : k + 1 < M
  ·rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, (Q0 M A A' B B' (k + 1) hk').1]
   exact (h2 k hk').1
  ·obtain rfl : k = M - 1 := by omega
   rw [show 2 * (M - 1) + 1 + 1 = 2 * M + 2 * 0 by omega, (Q0 M A A' B B' 0 (by omega)).2.2.1]
   exact h3
 ·rw [(Q0 M A A' B B' k hk).2.2.1, (Q0 M A A' B B' k hk).2.2.2]; exact (h1 k hk).2
 ·rw [(Q0 M A A' B B' k hk).2.2.2, show 2 * M + 2 * k + 1 + 1 = 2 * M + 2 * (k + 1) by omega,
   (Q0 M A A' B B' (k + 1) (by omega)).2.2.1]
  exact (h2 k (by omega)).2
theorem Q6n {ι : Type*} (Ch : ℕ → ℕ → Prop) (G : ℕ → Prop) (m M : ℕ) (hm : 2 ≤ m) (hM : M = (m * m + 1) * m)
  (X X' Y Y' : ℕ → ℕ) (S : Finset ι) (pos kk rl ν : ι → ℕ) (R : ℕ → ℕ → ι) (hs : ∀ p q, Ch p q → Ch q p)
  (hG : ∀ a ∈ S, G (pos a)) (hinj : ∀ a ∈ S, ∀ b ∈ S, pos a = pos b → a = b)
  (hX : ∀ k, k < M → X k < X' k) (hX2 : ∀ k, k + 1 < M → X' k < X (k + 1))
  (hside : (∀ k l, k < M → l < M → X' k < Y l ∧ X' k < Y' l) ∨
   (∀ k l, k < M → l < M → Y l < X k ∧ Y' l < X k))
  (hmono : ((∀ k, k < M → Y' k < Y k) ∧ ∀ k, k + 1 < M → Y k < Y' (k + 1)) ∨
   ((∀ k, k < M → Y k < Y' k) ∧ ∀ k, k + 1 < M → Y' (k + 1) < Y k))
  (hR : ∀ k, k < M → (∀ ρ, ρ < 4 → R k ρ ∈ S ∧ kk (R k ρ) = k ∧ rl (R k ρ) = ρ) ∧ pos (R k 0) = X k ∧
   pos (R k 1) = X' k ∧ pos (R k 2) = Y k ∧ pos (R k 3) = Y' k)
  (hc : ∀ a ∈ S, kk a < M ∧ ((rl a = 0 ∧ (pos a = X (kk a) ∨ ∃ b ∈ S, kk b = kk a ∧ rl b = 0 ∧ ν b < ν a ∧
   (Ch (pos a) (pos b) ∨ ∀ c ∈ S, ¬ (pos a < pos c ∧ pos c < pos b) ∧ ¬ (pos b < pos c ∧ pos c < pos a)))) ∨
   (rl a = 1 ∧ pos a = X' (kk a)) ∨ (rl a = 2 ∧ pos a = Y (kk a)) ∨ (rl a = 3 ∧ pos a = Y' (kk a))))
  (hch : ∀ k, k < M → (∃ a ∈ S, kk a = k ∧ rl a = 0 ∧ Ch (pos a) (Y k)) ∧ Ch (X' k) (Y' k)) :
  Can Ch G (m + 1) m := by
 have core : ∀ (Z' i0 i1 i2 i3 : ℕ → ℕ) (ch' : ℕ → ℕ → Prop), KM (Comb m (4 * M) ch') m →
   (∀ J, J + 1 < 4 * M → Z' J < Z' (J + 1)) →
   (∀ k, k < M → Z' (i0 k) = X k ∧ Z' (i1 k) = X' k ∧ Z' (i2 k) = Y k ∧ Z' (i3 k) = Y' k) →
   (∀ J, J < 4 * M → ∃ k, k < M ∧ (J = i0 k ∨ J = i1 k ∨ J = i2 k ∨ J = i3 k)) →
   (∀ J J', ch' J J' → ∃ k, k < M ∧ ((J = i0 k ∧ J' = i2 k) ∨ (J = i1 k ∧ J' = i3 k) ∨
    (J = i2 k ∧ J' = i0 k) ∨ (J = i3 k ∧ J' = i1 k))) → Can Ch G (m + 1) m := by
  intro Z' i0 i1 i2 i3 ch' hKM hZ' hev hsur hdec
  refine vlin Ch G m (4 * M) Z' ch' S pos (fun a => if rl a = 0 then i0 (kk a) else if rl a = 1 then i1 (kk a)
   else if rl a = 2 then i2 (kk a) else i3 (kk a)) ν hKM hZ' hG hinj ?_ ?_ ?_
  ·intro J hJ
   obtain ⟨k, hk, h⟩ := hsur J hJ
   obtain ⟨h1, h2, h3, h4, h5⟩ := hR k hk
   have e := hev k hk
   rcases h with rfl | rfl | rfl | rfl
   ·exact ⟨_, (h1 0 (by omega)).1, by rw [h2, e.1], by simp [(h1 0 (by omega)).2]⟩
   ·exact ⟨_, (h1 1 (by omega)).1, by rw [h3, e.2.1], by simp [(h1 1 (by omega)).2]⟩
   ·exact ⟨_, (h1 2 (by omega)).1, by rw [h4, e.2.2.1], by simp [(h1 2 (by omega)).2]⟩
   ·exact ⟨_, (h1 3 (by omega)).1, by rw [h5, e.2.2.2], by simp [(h1 3 (by omega)).2]⟩
  ·intro a ha
   obtain ⟨hk, h⟩ := hc a ha
   have e := hev _ hk
   rcases h with ⟨h0, h | ⟨b, hb, h1, h2, h3, h4⟩⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
   ·exact Or.inl (by simp only [h0, if_true]; rw [e.1, h])
   ·exact Or.inr ⟨b, hb, by simp only [h0, h2, h1], h3, h4⟩
   ·exact Or.inl (by simp [h0]; rw [e.2.1, h])
   ·exact Or.inl (by simp [h0]; rw [e.2.2.1, h])
   ·exact Or.inl (by simp [h0]; rw [e.2.2.2, h])
  ·intro J J' _ _ h
   obtain ⟨k, hk, h⟩ := hdec J J' h
   obtain ⟨h1, h2, h3, h4, h5⟩ := hR k hk
   obtain ⟨⟨a, ha, f1, f2, f3⟩, f4⟩ := hch k hk
   rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   ·exact ⟨a, ha, _, (h1 2 (by omega)).1, by simp [f1, f2], by simp [(h1 2 (by omega)).2], h4 ▸ f3⟩
   ·exact ⟨_, (h1 1 (by omega)).1, _, (h1 3 (by omega)).1, by simp [(h1 1 (by omega)).2],
     by simp [(h1 3 (by omega)).2], by rw [h3, h5]; exact f4⟩
   ·exact ⟨_, (h1 2 (by omega)).1, a, ha, by simp [(h1 2 (by omega)).2], by simp [f1, f2], hs _ _ (h4 ▸ f3)⟩
   ·exact ⟨_, (h1 3 (by omega)).1, _, (h1 1 (by omega)).1, by simp [(h1 3 (by omega)).2],
     by simp [(h1 1 (by omega)).2], by rw [h3, h5]; exact hs _ _ f4⟩
 have hMp : 0 < M := by subst hM; positivity
 have sur : ∀ J, J < 4 * M → ∃ k, k < M ∧ (J = 2 * k ∨ J = 2 * k + 1 ∨ J = 2 * M + 2 * k ∨
   J = 2 * M + 2 * k + 1) := by
  intro j hj
  by_cases h : j < 2 * M
  ·exact ⟨j / 2, by omega, by omega⟩
  ·exact ⟨(j - 2 * M) / 2, by omega, by omega⟩
 have hT := hM ▸ Q3q m hm
 have hN := hM ▸ Q4f m hm
 rcases hside with hsd | hsd <;> rcases hmono with ⟨m1, m2⟩ | ⟨m1, m2⟩
 ·refine core (zz M X X' Y' Y) (fun k => 2 * k) (fun k => 2 * k + 1) (fun k => 2 * M + 2 * k + 1)
   (fun k => 2 * M + 2 * k) _ hT (Q43 M X X' Y' Y (fun k hk => ⟨hX k hk, m1 k hk⟩)
    (fun k hk => ⟨hX2 k hk, m2 k hk⟩) (hsd _ _ (by omega) hMp).2) (fun k hk => ?_) (fun J hJ => ?_) ?_
  ·have := Q0 M X X' Y' Y k hk; exact ⟨this.1, this.2.1, this.2.2.2, this.2.2.1⟩
  ·obtain ⟨k, hk, h⟩ := sur J hJ; exact ⟨k, hk, by omega⟩
  ·rintro J J' ⟨k, hk, h⟩; exact ⟨k, hk, by omega⟩
 ·refine core (zz M X X' (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i))) (fun k => 2 * k)
   (fun k => 2 * k + 1) (fun k => 2 * M + 2 * (M - 1 - k)) (fun k => 2 * M + 2 * (M - 1 - k) + 1) _ hN
   (Q43 M X X' _ _ (fun k hk => ⟨hX k hk, m1 _ (by omega)⟩) (fun k hk => ⟨hX2 k hk, by
    have := m2 (M - 1 - (k + 1)) (by omega)
    rwa [show M - 1 - (k + 1) + 1 = M - 1 - k by omega] at this⟩) (hsd _ _ (by omega) (by omega)).1)
   (fun k hk => ?_) (fun J hJ => ?_) ?_
  ·have h1 := Q0 M X X' (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i)) k hk
   have h2 := Q0 M X X' (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i)) (M - 1 - k) (by omega)
   simp only [show M - 1 - (M - 1 - k) = k by omega] at h2
   exact ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩
  ·obtain ⟨k, hk, h⟩ := sur J hJ
   rcases h with h | h | h | h
   ·exact ⟨k, hk, by omega⟩
   ·exact ⟨k, hk, by omega⟩
   ·exact ⟨M - 1 - k, by omega, by omega⟩
   ·exact ⟨M - 1 - k, by omega, by omega⟩
  ·rintro J J' ⟨k, hk, h⟩; exact ⟨k, hk, by omega⟩
 ·refine core (zz M Y' Y X X') (fun k => 2 * M + 2 * k) (fun k => 2 * M + 2 * k + 1) (fun k => 2 * k + 1)
   (fun k => 2 * k) _ hT (Q43 M Y' Y X X' (fun k hk => ⟨m1 k hk, hX k hk⟩)
    (fun k hk => ⟨m2 k hk, hX2 k hk⟩) (hsd _ _ hMp (by omega)).1) (fun k hk => ?_) (fun J hJ => ?_) ?_
  ·have := Q0 M Y' Y X X' k hk; exact ⟨this.2.2.1, this.2.2.2, this.2.1, this.1⟩
  ·obtain ⟨k, hk, h⟩ := sur J hJ; exact ⟨k, hk, by omega⟩
  ·rintro J J' ⟨k, hk, h⟩; exact ⟨k, hk, by omega⟩
 ·refine core (zz M (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i)) X X') (fun k => 2 * M + 2 * k)
   (fun k => 2 * M + 2 * k + 1) (fun k => 2 * (M - 1 - k)) (fun k => 2 * (M - 1 - k) + 1) _ hN
   (Q43 M _ _ X X' (fun k hk => ⟨m1 _ (by omega), hX k hk⟩) (fun k hk => ⟨by
    have := m2 (M - 1 - (k + 1)) (by omega)
    rwa [show M - 1 - (k + 1) + 1 = M - 1 - k by omega] at this, hX2 k hk⟩)
    (by have := (hsd 0 0 hMp hMp).2; simpa using this))
   (fun k hk => ?_) (fun J hJ => ?_) ?_
  ·have h1 := Q0 M (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i)) X X' k hk
   have h2 := Q0 M (fun i => Y (M - 1 - i)) (fun i => Y' (M - 1 - i)) X X' (M - 1 - k) (by omega)
   simp only [show M - 1 - (M - 1 - k) = k by omega] at h2
   exact ⟨h1.2.2.1, h1.2.2.2, h2.1, h2.2.1⟩
  ·obtain ⟨k, hk, h⟩ := sur J hJ
   rcases h with h | h | h | h
   ·exact ⟨M - 1 - k, by omega, by omega⟩
   ·exact ⟨M - 1 - k, by omega, by omega⟩
   ·exact ⟨k, hk, by omega⟩
   ·exact ⟨k, hk, by omega⟩
  ·rintro J J' ⟨k, hk, h⟩; exact ⟨M - 1 - k, by omega, by omega⟩
theorem Q7f (Ch : ℕ → ℕ → Prop) (G : ℕ → Prop) (m M : ℕ) (hm : 2 ≤ m) (hM : M = (m * m + 1) * m)
  (P : ℕ → ℕ → ℕ) (hs : ∀ p q, Ch p q → Ch q p) (PG : ∀ r i, r < 4 → i < 3 * M → G (P r i))
  (Pinj : ∀ r r' i i', r < 4 → r' < 4 → i < 3 * M → i' < 3 * M → P r i = P r' i' → r = r' ∧ i = i')
  (B1 : ∀ i, i < 3 * M → P 0 i < P 1 i) (B2 : ∀ i j, i < j → j < 3 * M → P 1 i < P 0 j)
  (NBL : ∀ i r j, r < 4 → i + 1 < 3 * M → j < 3 * M → ¬ (P 1 i < P r j ∧ P r j < P 0 (i + 1)))
  (NBE : ∀ i r j, r < 4 → i + 1 < 3 * M → j < 3 * M → ¬ (P 3 i < P r j ∧ P r j < P 3 (i + 1)) ∧
   ¬ (P 3 (i + 1) < P r j ∧ P r j < P 3 i))
  (hC : ∀ i, i < 3 * M → Ch (P 0 i) (P 2 i) ∧ Ch (P 1 i) (P 3 i))
  (hbm : (∀ i j, i < j → j < 3 * M → P 2 i < P 2 j) ∨ (∀ i j, i < j → j < 3 * M → P 2 j < P 2 i))
  (hsd : (∀ i j, i < 3 * M → j < 3 * M → P 1 i < P 2 j) ∨ (∀ i j, i < 3 * M → j < 3 * M → P 2 j < P 0 i)) :
  Can Ch G (m + 1) m := by
 obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ × ℕ), ∀ x, x ∈ S ↔ (x.1 < 4 ∧ x.2.1 < M ∧ x.2.2 < 3) ∧
   (x.1 % 2 = 1 ∧ x.2.2 ≤ 1 ∨ x.1 % 2 = 0 ∧ 1 ≤ x.2.2) :=
  ⟨(Finset.range 4 ×ˢ Finset.range M ×ˢ Finset.range 3).filter fun x =>
   x.1 % 2 = 1 ∧ x.2.2 ≤ 1 ∨ x.1 % 2 = 0 ∧ 1 ≤ x.2.2, fun x => by
   simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]⟩
 have hS' : ∀ x ∈ S, x.1 < 4 ∧ 3 * x.2.1 + x.2.2 < 3 * M := fun x hx => by
  have := (hS x).1 hx; omega
 refine Q6n Ch G m M hm hM (fun k => P 1 (3 * k)) (fun k => P 0 (3 * k + 1)) (fun k => P 2 (3 * k + 2))
  (fun k => P 2 (3 * k + 1)) S (fun x => P x.1 (3 * x.2.1 + x.2.2)) (fun x => x.2.1)
  (fun x => if x.1 = 0 ∧ x.2.2 = 1 then 1 else if x.1 = 2 then (if x.2.2 = 2 then 2 else 3) else 0)
  (fun x => if x.1 = 1 then 3 * x.2.2 else if x.1 = 3 then 1 + x.2.2 else 4)
  (fun k ρ => (if ρ = 0 then 1 else if ρ = 1 then 0 else 2, k, if ρ = 0 then 0 else if ρ = 2 then 2 else 1))
  hs (fun x hx => PG _ _ (hS' x hx).1 (hS' x hx).2) ?_
  (fun k hk => B2 (3 * k) (3 * k + 1) (by omega) (by omega))
  (fun k hk => (B1 _ (by omega)).trans ((B2 (3 * k + 1) (3 * (k + 1)) (by omega) (by omega)).trans
   (B1 _ (by omega))))
  (hsd.imp (fun h k l hk hl => ⟨(B1 _ (by omega)).trans (h (3 * k + 1) (3 * l + 2) (by omega) (by omega)),
   (B1 _ (by omega)).trans (h (3 * k + 1) (3 * l + 1) (by omega) (by omega))⟩)
   (fun h k l hk hl => ⟨(h (3 * k) (3 * l + 2) (by omega) (by omega)).trans (B1 _ (by omega)),
    (h (3 * k) (3 * l + 1) (by omega) (by omega)).trans (B1 _ (by omega))⟩))
  (hbm.imp (fun h => ⟨fun k hk => h (3 * k + 1) (3 * k + 2) (by omega) (by omega),
   fun k hk => h (3 * k + 2) (3 * (k + 1) + 1) (by omega) (by omega)⟩)
   (fun h => ⟨fun k hk => h (3 * k + 1) (3 * k + 2) (by omega) (by omega),
    fun k hk => h (3 * k + 2) (3 * (k + 1) + 1) (by omega) (by omega)⟩)) ?_ ?_
  (fun k hk => ⟨⟨(0, k, 2), by simp [hS, hk], rfl, rfl, (hC (3 * k + 2) (by omega)).1⟩,
   (hC (3 * k + 1) (by omega)).1⟩)
 ·rintro ⟨r, k, j⟩ hx ⟨r', k', j'⟩ hy h
  have h1 := (hS _).1 hx
  have h2 := (hS _).1 hy
  obtain ⟨rfl, h3⟩ := Pinj r r' _ _ h1.1.1 h2.1.1 (hS' _ hx).2 (hS' _ hy).2 h
  simp only at h1 h2 h3
  obtain ⟨rfl, rfl⟩ : k = k' ∧ j = j' := by omega
  rfl
 ·intro k hk
  refine ⟨fun ρ hρ => ?_, rfl, rfl, rfl, rfl⟩
  interval_cases ρ <;> simp [hS, hk]
 ·rintro ⟨r, k, j⟩ hx
  obtain ⟨⟨hr, hk, hj⟩, hU⟩ := (hS _).1 hx
  simp only at hr hk hj hU
  refine ⟨hk, ?_⟩
  interval_cases r <;> interval_cases j <;> try omega
  ·exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  ·exact Or.inl ⟨rfl, Or.inr ⟨(1, k, 1), by simp [hS, hk], rfl, rfl, by simp, Or.inr fun c hc =>
    ⟨fun h => absurd (B2 (3 * k + 1) (3 * k + 2) (by omega) (by omega)) (by simp only at h; omega),
     NBL (3 * k + 1) _ _ (hS' c hc).1 (by omega) (hS' c hc).2⟩⟩⟩
  ·exact Or.inl ⟨rfl, Or.inl rfl⟩
  ·exact Or.inl ⟨rfl, Or.inr ⟨(3, k, 1), by simp [hS, hk], rfl, rfl, by simp,
    Or.inl (hC (3 * k + 1) (by omega)).2⟩⟩
  ·exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  ·exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  ·exact Or.inl ⟨rfl, Or.inr ⟨(1, k, 0), by simp [hS, hk], rfl, rfl, by simp,
    Or.inl (hs _ _ (hC (3 * k) (by omega)).2)⟩⟩
  ·exact Or.inl ⟨rfl, Or.inr ⟨(3, k, 0), by simp [hS, hk], rfl, rfl, by simp, Or.inr fun c hc =>
    (NBE (3 * k) _ _ (hS' c hc).1 (by omega) (hS' c hc).2).symm⟩⟩
theorem sep {w c' eA eB x y q Rx Ry Rq lo hi : ℕ} (hx : x + c' = Rx + eA ∧ Rx < 2 * w ∧ x < 2 * w)
  (hy : y + c' = Ry + eA ∧ Ry < 2 * w ∧ y < 2 * w) (hq : q + c' = Rq + eB ∧ Rq < 2 * w ∧ q < 2 * w)
  (hr : lo ≤ Rx ∧ Rx ≤ hi ∧ lo ≤ Ry ∧ Ry ≤ hi ∧ (Rq < lo ∨ hi < Rq))
  (ho : (eA = 0 ∨ eA = 2 * w) ∧ (eB = 0 ∨ eB = 2 * w)) : ¬ (x < q ∧ q < y) ∧ q ≠ x := by
 omega
set_option maxHeartbeats 800000 in
theorem Q6x {n : ℕ} (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (m M M' T : ℕ) (ht : 2 * (m + 1) ≤ t)
  (hm : 2 ≤ m) (hM : M = (m * m + 1) * m)
  (hT : Fintype.card ((Bool × Bool × Bool × Bool) × Bool × Bool × Bool × Bool) * M' ≤ T) (hM' : 3 * M + 2 * m + 3 ≤ M')
  (hpat : PatZ w u d r T) : KModel w t u d r m := by
 obtain ⟨c, h1, g2, h2, g3, h3, a, z, b, e, hg2, hg3, hd, hA, hz, hbe⟩ := hpat
 replace hbe := fun (_ : Unit) => hbe
 have hMp : 0 < M := by subst hM; positivity
 have hza : ∀ i j, i < j → j < T → rot (2 * w) c (z i) < rot (2 * w) c (a j) := fun i j hij hj => by
  have := Q2o (fun i => rot (2 * w) c (a i)) T (fun i hi => by
   have := (hA i (by omega)).2.2.2.2.2.2.1; have := hz i hi; omega) (i + 1) j hij hj
  have := hz i (by omega)
  omega
 have hbR := fun (_ : Unit) => (hbe ()).1.imp
  (Q24 (· < ·) (fun _ _ _ => lt_trans) (fun i => rot (2 * w) c (b i)) T)
  (Q24 (fun x y => y < x) (fun _ _ _ h1 h2 => lt_trans h2 h1) (fun i => rot (2 * w) c (b i)) T)
 have heR := fun (_ : Unit) => (hbe ()).2.imp
  (Q24 (· < ·) (fun _ _ _ => lt_trans) (fun i => rot (2 * w) c (e i)) T)
  (Q24 (fun x y => y < x) (fun _ _ _ h1 h2 => lt_trans h2 h1) (fun i => rot (2 * w) c (e i)) T)
 obtain ⟨g, hg1, hg2', e1, e2, e3, e4, hN⟩ := Q65 w c (m + 1) M' T a z b e hT
  (fun k hk => ⟨(hA k hk).1, (hA k hk).2.1, (hA k hk).2.2.1, (hA k hk).2.2.2.1⟩)
  (fun k l hkl hl => by
   have := hza k l hkl hl
   have := (hA k (by omega)).2.2.2.2.2.2.1
   have := (hA l hl).2.2.2.2.2.2.1
   have : rot (2 * w) c (b k) ≠ rot (2 * w) c (b l) := by
    rcases hbR () with h | h <;> have := h l k hkl hl <;> omega
   have : rot (2 * w) c (e k) ≠ rot (2 * w) c (e l) := by
    rcases heR () with h | h <;> have := h l k hkl hl <;> omega
   refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;>
    (have := congrArg (rot (2 * w) c) q; omega)) (by omega)
 simp only [RN] at hN
 replace hA := fun i (hi : i < T) => (hA i hi).2.2.2.2
 generalize rot (2 * w) c = R at *
 generalize c % (2 * w) = c' at *
 clear hT
 have hQ := fun i (hi : i < M') => (hA (g i) (hg2' i hi)).2.2
 obtain rfl : e1 = e2 := by
  have := (hN 0 (by omega)).1.2.1
  have := (hN 0 (by omega)).2.1.2.1
  have := (hN 1 (by omega)).1.2.1
  have := hQ 0 (by omega)
  have := hQ 1 (by omega)
  have := hza (g 0) (g 1) (hg1 0 1 (by omega) (by omega)) (hg2' 1 (by omega))
  omega
 have hO : e1 = e3 ∨ e1 = 2 * w ∧ e3 = 0 := by
  have f1 := (hN 0 (by omega)).2.1.2.1
  have f2 := (hN 0 (by omega)).2.2.1.2.1
  have := hQ 0 (by omega)
  omega
 have ho := fun (_ : Unit) => And.intro ((hN 0 (by omega)).1.2.1.imp And.left And.left)
  (And.intro ((hN 0 (by omega)).2.2.1.2.1.imp And.left And.left)
   ((hN 0 (by omega)).2.2.2.2.1.imp And.left And.left))
 have hE := fun i (hi : i < M') => And.intro (hN i hi).1.1 (And.intro (hN i hi).2.1.1
  (And.intro (hN i hi).2.2.1.1 (hN i hi).2.2.2.1))
 have B1 : ∀ i, i < M' → a (g i) < z (g i) := fun i hi => by
  have := hE i hi; have := hQ i hi; omega
 have B2 : ∀ i j, i < j → j < M' → z (g i) < a (g j) := fun i j hij hj => by
  have := hE i (by omega); have := hE j hj
  have := hza (g i) (g j) (hg1 i j hij hj) (hg2' j hj); omega
 have B6 : ∀ i j l, i < M' → j < M' → l < M' → ¬ (e (g i) < a (g l) ∧ a (g l) < e (g j)) ∧
   ¬ (e (g i) < z (g l) ∧ z (g l) < e (g j)) ∧ ¬ (e (g i) < b (g l) ∧ b (g l) < e (g j)) ∧
   a (g l) ≠ e (g i) ∧ z (g l) ≠ e (g i) ∧ b (g l) ≠ e (g i) ∧
   ¬ (z (g i) < e (g l) ∧ e (g l) < a (g j)) := fun i j l hi hj hl => by
  have q1 := hQ i hi; have q2 := hQ j hj; have q3 := hQ l hl
  have s1 := sep (hE i hi).2.2.2 (hE j hj).2.2.2 (hE l hl).1 (lo := g3) (hi := h3) (by omega)
   ⟨(ho ()).2.2, (ho ()).1⟩
  have s2 := sep (hE i hi).2.2.2 (hE j hj).2.2.2 (hE l hl).2.1 (lo := g3) (hi := h3) (by omega)
   ⟨(ho ()).2.2, (ho ()).1⟩
  have s3 := sep (hE i hi).2.2.2 (hE j hj).2.2.2 (hE l hl).2.2.1 (lo := g3) (hi := h3) (by omega)
   ⟨(ho ()).2.2, (ho ()).2.1⟩
  have s4 := sep (hE i hi).2.1 (hE j hj).1 (hE l hl).2.2.2 (lo := 0) (hi := h1) (by omega)
   ⟨(ho ()).1, (ho ()).2.2⟩
  exact ⟨s1.1, s2.1, s3.1, s1.2, s2.2, s3.2, s4.1⟩
 have hbm : (∀ i j, i < j → j < M' → b (g i) < b (g j)) ∨ (∀ i j, i < j → j < M' → b (g j) < b (g i)) :=
  (hbR ()).imp (fun h i j hij hj => by
   have := h (g j) (g i) (hg1 i j hij hj) (hg2' j hj); have := hE i (by omega); have := hE j hj
   omega) (fun h i j hij hj => by
   have := h (g j) (g i) (hg1 i j hij hj) (hg2' j hj); have := hE i (by omega); have := hE j hj
   omega)
 have hem : (∀ i j, i < j → j < M' → e (g i) < e (g j)) ∨ (∀ i j, i < j → j < M' → e (g j) < e (g i)) :=
  (heR ()).imp (fun h i j hij hj => by
   have := h (g j) (g i) (hg1 i j hij hj) (hg2' j hj); have := hE i (by omega); have := hE j hj
   omega) (fun h i j hij hj => by
   have := h (g j) (g i) (hg1 i j hij hj) (hg2' j hj); have := hE i (by omega); have := hE j hj
   omega)
 have hsd : (∀ i j, i < M' → j < M' → z (g i) < b (g j)) ∨ (∀ i j, i < M' → j < M' → b (g j) < a (g i)) := by
  rcases hO with h | h
  ·exact Or.inl fun i j hi hj => by
    have := (hE i hi).2.1; have := (hE j hj).2.2.1; have := hQ i hi; have := hQ j hj; omega
  ·exact Or.inr fun i j hi hj => by
    have := (hE i hi).1; have := (hE j hj).2.2.1; have := hQ i hi; have := hQ j hj; omega
 have hC := fun i (hi : i < M') => And.intro (hA (g i) (hg2' i hi)).1 (hA (g i) (hg2' i hi)).2.1
 have pg := fun i (hi : i < M') => And.intro (And.intro (hN i hi).1.1.2.2 (hN i hi).1.2.2)
  (And.intro (And.intro (hN i hi).2.1.1.2.2 (hN i hi).2.1.2.2) (And.intro
   (And.intro (hN i hi).2.2.1.1.2.2 (hN i hi).2.2.1.2.2) (And.intro (hN i hi).2.2.2.1.2.2 (hN i hi).2.2.2.2.2)))
 clear * - ht hm hM hM' B1 B2 B6 hbm hem hsd pg hC
 have ia : ∀ i j, i < M' → j < M' → (a (g i) = a (g j) → i = j) ∧ (z (g i) = z (g j) → i = j) ∧
   (b (g i) = b (g j) → i = j) ∧ (e (g i) = e (g j) → i = j) ∧ a (g i) ≠ z (g j) ∧ a (g i) ≠ b (g j) ∧
   a (g i) ≠ e (g j) ∧ z (g i) ≠ b (g j) ∧ z (g i) ≠ e (g j) ∧ b (g i) ≠ e (g j) := by
  intro i j hi hj
  have f6 : b (g i) = b (g j) → i = j := fun q => by
   by_contra hne
   rcases hbm with h | h <;> rcases Nat.lt_or_gt_of_ne hne with h' | h' <;>
    first | (have := h i j h' hj; omega) | (have := h j i h' hi; omega)
  have f7 : e (g i) = e (g j) → i = j := fun q => by
   by_contra hne
   rcases hem with h | h <;> rcases Nat.lt_or_gt_of_ne hne with h' | h' <;>
    first | (have := h i j h' hj; omega) | (have := h j i h' hi; omega)
  have f8 : a (g i) ≠ b (g j) ∧ z (g i) ≠ b (g j) := by
   have := B1 i hi
   rcases hsd with h | h <;> have := h i j hi hj <;> omega
  have f5 := (B6 j j i hj hj hi).2.2.2
  have f1 := B1 i hi
  have f2 := B1 j hj
  have f3 : i < j → z (g i) < a (g j) := fun h => B2 i j h hj
  have f4 : j < i → z (g j) < a (g i) := fun h => B2 j i h hi
  have f9 : i = j → a (g i) = a (g j) ∧ z (g i) = z (g j) := fun h => by rw [h]; exact ⟨rfl, rfl⟩
  clear hbm hem hsd
  exact ⟨by omega, by omega, f6, f7, by omega, f8.1, f5.1, f8.2, f5.2.1, f5.2.2.1⟩
 have hbL : ∀ i i' j, i < M' → i' < M' → j < M' → ¬ (z (g i) < b (g j) ∧ b (g j) < a (g i')) := by
  intro i i' j hi hi' hj
  have := B1 i hi
  have := B1 i' hi'
  rcases hsd with h | h
  ·have := h i' j hi' hj; omega
  ·have := h i j hi hj; omega
 have heb : ∀ i j, i + 1 < M' → j < M' → ¬ (e (g i) < e (g j) ∧ e (g j) < e (g (i + 1))) ∧
   ¬ (e (g (i + 1)) < e (g j) ∧ e (g j) < e (g i)) := by
  intro i j hi hj
  rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h' | rfl | rfl | h'
  ·rcases hem with h | h <;> have := h j i h' (by omega) <;> have := h i (i + 1) (by omega) hi <;> omega
  ·omega
  ·omega
  ·rcases hem with h | h <;> have := h (i + 1) j h' hj <;> have := h i (i + 1) (by omega) hi <;> omega
 obtain ⟨P, hP0, hP1, hP2, hP3⟩ : ∃ P : ℕ → ℕ → ℕ, (∀ i, P 0 i = a (g i)) ∧ (∀ i, P 1 i = z (g i)) ∧
   (∀ i, P 2 i = b (g i)) ∧ (∀ i, P 3 i = e (g i)) :=
  ⟨fun r i => if r = 0 then a (g i) else if r = 1 then z (g i) else if r = 2 then b (g i) else e (g i),
   by simp⟩
 have Pinj : ∀ r r' i i', r < 4 → r' < 4 → i < M' → i' < M' → P r i = P r' i' → r = r' ∧ i = i' := by
  intro r r' i i' hr hr' hi hi' h
  have T1 := ia i i' hi hi'
  have T2 := ia i' i hi' hi
  clear * - T1 T2 h hP0 hP1 hP2 hP3 hr hr'
  interval_cases r <;> interval_cases r' <;> simp only [hP0, hP1, hP2, hP3] at h <;>
   first | exact ⟨rfl, T1.1 h⟩ | exact ⟨rfl, T1.2.1 h⟩ | exact ⟨rfl, T1.2.2.1 h⟩ | exact ⟨rfl, T1.2.2.2.1 h⟩ | exact absurd h T1.2.2.2.2.1 | exact absurd h T1.2.2.2.2.2.1 | exact absurd h T1.2.2.2.2.2.2.1 | exact absurd h T1.2.2.2.2.2.2.2.1 | exact absurd h T1.2.2.2.2.2.2.2.2.1 | exact absurd h T1.2.2.2.2.2.2.2.2.2 | exact absurd h.symm T2.2.2.2.2.1 | exact absurd h.symm T2.2.2.2.2.2.1 | exact absurd h.symm T2.2.2.2.2.2.2.1 | exact absurd h.symm T2.2.2.2.2.2.2.2.1 | exact absurd h.symm T2.2.2.2.2.2.2.2.2.1 | exact absurd h.symm T2.2.2.2.2.2.2.2.2.2
 refine Q3t w t u d r (m + 1) m ht (Q7f (ChordP w u d r) _ m M hm hM P (fun _ _ => Q6) ?_
  (fun r r' i i' hr hr' hi hi' => Pinj r r' i i' hr hr' (by omega) (by omega))
  (fun i hi => by rw [hP0, hP1]; exact B1 i (by omega))
  (fun i j hij hj => by rw [hP0, hP1]; exact B2 i j hij (by omega)) ?_ ?_
  (fun i hi => by rw [hP0, hP1, hP2, hP3]; exact hC i (by omega))
  (by
   simp only [hP2]
   exact hbm.imp (fun h i j hij hj => h i j hij (by omega)) (fun h i j hij hj => h i j hij (by omega)))
  (by
   simp only [hP0, hP1, hP2]
   exact hsd.imp (fun h i j hi hj => h i j (by omega) (by omega))
    (fun h i j hi hj => h i j (by omega) (by omega))))
 ·intro r i hr hi
  have := pg i (by omega)
  interval_cases r <;> simp only [hP0, hP1, hP2, hP3]
  exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
 ·intro i r j hr hi hj
  have hi' : i + 1 < M' := by omega
  have hj' : j < M' := by omega
  interval_cases r <;> simp only [hP0, hP1, hP2, hP3]
  iterate 2
   rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h' | rfl | rfl | h'
   ·have := B1 j hj'; have := B1 i (by omega); have := B2 j i h' (by omega); omega
   ·have := B1 j hj'; have := B2 j (j + 1) (by omega) hi'; omega
   ·have := B1 (i + 1) hj'; omega
   ·have := B1 j hj'; have := B1 (i + 1) hi'; have := B2 (i + 1) j h' hj'; omega
  exacts [hbL i (i + 1) j (by omega) hi' hj', (B6 i (i + 1) j (by omega) hi' hj').2.2.2.2.2.2]
 ·intro i r j hr hi hj
  have hi' : i + 1 < M' := by omega
  have hj' : j < M' := by omega
  have h1 := B6 i (i + 1) j (by omega) hi' hj'
  have h2 := B6 (i + 1) i j hi' (by omega) hj'
  interval_cases r <;> simp only [hP0, hP1, hP2, hP3]
  exacts [⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2.1, h2.2.2.1⟩, heb i j hi' hj']
theorem Q55 (n m : ℕ) : ∃ T R : ℕ, ∀ (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → (∀ x, x + 1 < w → u x ≠ u (x + 1)) →
  R ≤ t → PatZ w u d r T → KModel w t u d r m :=
 ⟨_, 2 * (m + 2 + 1), fun w t u d r _ _ ht hp => Q1v (Nat.le_add_right m 2)
  (Q6x w t u d r (m + 2) _ _ _ ht (by omega) rfl le_rfl le_rfl hp)⟩
def PatVL {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (t s : ℕ) : Prop :=
  ∃ (c : ℕ) (a b : ℕ → ℕ),
    (∀ i, i < t → a i < 2 * w ∧ b i < 2 * w ∧ ChordP w u d r (a i) (b i) ∧
      rot (2 * w) c (a i) + s + 1 < rot (2 * w) c (b i)) ∧
    (∀ i, i + 1 < t → rot (2 * w) c (b i) < rot (2 * w) c (a (i + 1))) ∧
    (∀ i, i < t → ∀ z, z < 2 * w → rot (2 * w) c (a i) < rot (2 * w) c z → rot (2 * w) c z < rot (2 * w) c (b i) →
      ∃ z', ChordP w u d r z z' ∧
        (rot (2 * w) c z' < rot (2 * w) c (a i) ∨ rot (2 * w) c (b i) < rot (2 * w) c z'))
theorem Q6j {n : ℕ} (w : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ) (K N s : ℕ)
  (h : PatV w u d r (K + N)) : PatVL w u d r K s ∨ PatVS w u d r N s := by
 obtain ⟨c, a, b, hA, hB, hI⟩ := h
 have hord : ∀ i j, i < j → j < K + N → rot (2 * w) c (b i) < rot (2 * w) c (a j) := fun i j hij hj =>
  lt_of_lt_of_le (hB i (by omega)) (Q2o (fun i => rot (2 * w) c (a i)) (K + N) (fun i hi => by
   have := (hA i (by omega)).2.2.2; have := hB i hi; omega) (i + 1) j hij hj)
 have key : ∀ (P : Finset ℕ) (M : ℕ), M ≤ P.card → (∀ i ∈ P, i < K + N) → ∃ z : ℕ → ℕ,
   (∀ j, j < M → z j ∈ P ∧ z j < K + N) ∧
   ∀ j, j + 1 < M → rot (2 * w) c (b (z j)) < rot (2 * w) c (a (z (j + 1))) := fun P M hM hP => by
  obtain ⟨z, h1, h2, -⟩ := enum P
  exact ⟨z, fun j hj => ⟨h2 j (by omega), hP _ (h2 j (by omega))⟩,
   fun j hj => hord _ _ (h1 j (by omega)) (hP _ (h2 _ (by omega)))⟩
 have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (K + N))
  (fun i => rot (2 * w) c (b i) ≤ rot (2 * w) c (a i) + s + 1)
 rw [Finset.card_range] at hc
 rcases (by omega : N ≤ ((Finset.range (K + N)).filter
  fun i => rot (2 * w) c (b i) ≤ rot (2 * w) c (a i) + s + 1).card ∨ K ≤ ((Finset.range (K + N)).filter
  fun i => ¬ rot (2 * w) c (b i) ≤ rot (2 * w) c (a i) + s + 1).card) with h | h
 ·obtain ⟨z, h1, h2⟩ := key _ N h (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
  exact Or.inr ⟨c, fun i => a (z i), fun i => b (z i), fun i hi => by
   have := hA _ (h1 i hi).2
   exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, (Finset.mem_filter.1 (h1 i hi).1).2⟩, h2,
   fun i hi => hI _ (h1 i hi).2⟩
 ·obtain ⟨z, h1, h2⟩ := key _ K h (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
  exact Or.inl ⟨c, fun i => a (z i), fun i => b (z i), fun i hi => by
   have := hA _ (h1 i hi).2
   exact ⟨this.1, this.2.1, this.2.2.1, not_le.1 (Finset.mem_filter.1 (h1 i hi).1).2⟩, h2,
   fun i hi => hI _ (h1 i hi).2⟩
def vst (m a k p:ℕ):ℕ :=
 (if p=0 then a else if p+ k< m then a+2* m- p- k else a+2* m- p- k-1) % m
theorem vmod {m x y:ℕ} (hy:y< m) (h:x= y\/ x= y+ m\/ x= y+2* m):x % m= y:=by
 rcases h with rfl|rfl|rfl
 · exact Nat.mod_eq_of_lt hy
 · rw [Nat.add_mod_right];exact Nat.mod_eq_of_lt hy
 · rw [Nat.add_mul_mod_self_right];exact Nat.mod_eq_of_lt hy
theorem vsch (m:ℕ) (hm:3<= m):∃ (s:ℕ-> ℕ-> ℕ) (k:ℕ-> ℕ),
   (∀ p,p< m-> s 0 p= if p=0 then 0 else if p+1< m then m- p-1 else m-1) /\
   (∀ t p,p< m-> s (t+1) (if p=0 then m-1 else p-1) =
     s t (if k t+2< m-1 then sw 0 p else p)) /\
   ∀ i j,i< m-> j< m-> i≠ j-> ∃ t,t< m* m/\(s t 0= i/\ s t 1= j\/ s t 0= j/\ s t 1= i):=by
 refine ⟨fun t=>vst m (wst (m-1) t).1 ((wst (m-1) t).2+1),fun t=>(wst (m-1) t).2,
   fun p hp=>?_,fun t p hp=>?_,fun i j hi hj hij=>?_⟩
 · simp only [vst,wst,Nat.zero_add];split_ifs<;>exact vmod (by omega) (by omega)
 · have h:=Q42 (m-1) (by omega) t;rcases hw:wst (m-1) t with ⟨a,s⟩;rw [hw] at h;simp only [wst,hw]
   by_cases h1:s+2< m-1
   · simp only [if_pos h1,vst,sw]
     split_ifs<;>first|(exfalso;omega)|exact Qp (by omega)|exact (Qp (by omega)).symm
   · simp only [if_neg h1,vst,sw]
     split_ifs<;>first|(exfalso;omega)|exact Qp (by omega)|exact (Qp (by omega)).symm
 · have key:∀ i j s,i< m-> j< m-> s+2< m->(j+ s+2= i\/ j+ s+2= i+ m) ->
       ∃ t,t< m* m/\ vst m (wst (m-1) t).1 ((wst (m-1) t).2+1) 0= i /\
         vst m (wst (m-1) t).1 ((wst (m-1) t).2+1) 1= j:=by
     intro i j s hi hj hs h;refine ⟨i*(m-1-1)+ s,?_,?_⟩
     · have h1:i*(m-1-1)<=(m-1)* m:=Nat.mul_le_mul (by omega) (by omega);have h2:=Nat.add_one_mul (m-1) m;rw [show m-1+1= m by omega] at h2;omega
     · rw [Q1u (m-1) i s (by omega)];simp only [vst,if_true,one_ne_zero,if_false];rw [if_pos (by omega)];exact ⟨Nat.mod_eq_of_lt hi,vmod hj (by omega)⟩
   rcases (by omega:j+1< i\/ i+1< j\/ j+1= i\/ i+1= j) with h|h|h|h
   · obtain ⟨t,h1,h2⟩:=key i j (i- j-2) hi hj (by omega) (by omega);exact ⟨t,h1,Or.inl h2⟩
   · obtain ⟨t,h1,h2⟩:=key j i (j- i-2) hj hi (by omega) (by omega);exact ⟨t,h1,Or.inr h2⟩
   · obtain ⟨t,h1,h2⟩:=key j i (m-3) hj hi (by omega) (by omega);exact ⟨t,h1,Or.inr h2⟩
   · obtain ⟨t,h1,h2⟩:=key i j (m-3) hi hj (by omega) (by omega);exact ⟨t,h1,Or.inl h2⟩
def vJ (m c o:ℕ):ℕ:=if o=1 then m-1 else if o=2 then (if c+2< m-1 then 2 else 0) else m
def vnx (m c o q:ℕ):ℕ :=
 if o=0 then (if q+1< m then 1 else 3) else if o=1 then (if q<2 then (if c+2< m-1 then 2 else 3) else 3) else 3
def vie (f o p:ℕ):ℕ:=if o=1 then p+1 else if o=2 then (if p=0 then 0 else f) else p
def vix (m o q:ℕ):ℕ:=if o=2 then (if q=0 then 0 else m-1) else q
theorem vF1 (m c f o q:ℕ) (hm:3<= m) (hf:1<= f/\ f< m) (ho:o<3) (hq:q< vJ m c o) :
 q< m/\ vix m o q< m/\ o< vnx m c o q/\ vnx m c o q<=3/\ q< vJ m c (vnx m c o q) /\
 vie f (vnx m c o q) q< m/\ ∀ o',o< o'-> o'< vnx m c o q-> vJ m c o'<= q:=by
 generalize hy:vnx m c o q= y;simp only [vnx] at hy;simp only [vJ,vie,vix] at hq ⊢;split_ifs at hy hq ⊢<;>subst hy <;>
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,fun o' a b=>?_⟩ <;>
  split_ifs<;>omega
theorem vF2 (m c f o p p':ℕ) (hm:3<= m) (hf:1<= f/\ f< m) (ho:o<=3) (hp:p< p') (hp':p'< vJ m c o):vie f o p< vie f o p' /\
     vie f o p'< m/\ vix m o p< vix m o p'/\ vix m o p'< m:=by
   simp only [vJ,vie,vix] at hp' ⊢;split_ifs at hp' ⊢<;>omega
set_option maxHeartbeats 1600000 in
theorem vser (Ch:ℕ-> ℕ-> Prop) (G:ℕ-> Prop) (m L:ℕ) (hm:3<= m) (hL:3*(m* m)+6<= L)
   (En Ex:ℕ-> ℕ-> ℕ) (w:ℕ-> ℕ)
   (h1:∀ g p p',g<= L-> p< p'-> p'< m-> En g p< En g p'/\ Ex g p'< Ex g p)
   (h2:∀ g p q,g<= L-> p< m-> q< m-> En g p< Ex g q/\(g< L-> Ex g q< En (g+1) p))
   (h3:∀ g q,g<= L-> q< m-> Ch (En g (w q)) (Ex g q))
   (h4:w (m-1)=0/\ ∀ q,q+1< m->1<= w q/\ w q< m/\ w (w q-1)= q+1)
   (hG:∀ p,En 0 0<= p-> p<= Ex L 0-> G p):Can Ch G m m:=by
 classical
 obtain ⟨s,k,hs0,hsS,hsT⟩:=vsch m hm;have MB:∀ g' g q p,g< g'-> g'<= L-> q< m-> p< m-> Ex g q< En g' p:=by
   intro g'
   induction g' with
   | zero=>exact fun g q p h=>absurd h (Nat.not_lt_zero g)
   | succ n ih =>
     intro g q p hg hn hq hp;rcases Nat.lt_succ_iff_lt_or_eq.1 hg with h|rfl
     · exact (ih g q 0 h (by omega) hq (by omega)).trans (((h2 n 0 0 (by omega) (by omega) (by omega)).1).trans
         ((h2 n p 0 (by omega) hp (by omega)).2 (by omega)))
     · exact (h2 g p q (by omega) hp hq).2 (by omega)
 have MA:∀ g g' p q,g<= g'-> g'<= L-> p< m-> q< m-> En g p< Ex g' q:=by
   intro g g' p q hg hg' hp hq;rcases Nat.lt_or_eq_of_le hg with h|rfl
   · exact ((h2 g p 0 (by omega) hp (by omega)).1.trans (MB g' g 0 0 h hg' (by omega) (by omega))).trans
       (h2 g' 0 q hg' (by omega) hq).1
   · exact (h2 g p q hg' hp hq).1
 have hw0:=h4.2 0 (by omega);have hwm:∀ q,q< m-> w q< m:=fun q hq=>by
   rcases Nat.lt_or_ge (q+1) m with a|a
   · exact (h4.2 q a).2.1
   · rw [show q= m-1 by omega,h4.1];omega
 have hwi:∀ q q',q< m-> q'< m-> w q= w q'-> q= q':=by
   intro q q' hq hq' e;rcases Nat.lt_or_ge (q+1) m with a|a<;>rcases Nat.lt_or_ge (q'+1) m with b|b
   · have x:=(h4.2 q a).2.2;rw [e,(h4.2 q' b).2.2] at x;omega
   · have:=(h4.2 q a).1
     rw [e,show q'= m-1 by omega,h4.1] at this;omega
   · have:=(h4.2 q' b).1
     rw [← e,show q= m-1 by omega,h4.1] at this;omega
   · omega
 have F1:=fun t o q=>vF1 m (k t) (w 0) o q hm ⟨hw0.1,hw0.2.1⟩;have F2:=fun c o p p'=>vF2 m c (w 0) o p p' hm ⟨hw0.1,hw0.2.1⟩;obtain ⟨U,hU⟩:∃ U:ℕ-> ℕ-> ℕ-> ℕ,∀ t o q,U t o q= Ex (3* t+ o) (vix m o q):=⟨_,fun _ _ _=>rfl⟩;obtain ⟨V,hV⟩:∃ V:ℕ-> ℕ-> ℕ-> ℕ,∀ t o q,V t o q =
     En (3* t+ vnx m (k t) o q) (vie (w 0) (vnx m (k t) o q) q):=⟨_,fun _ _ _=>rfl⟩
 have hb:∀ t o q,t<= m* m-> o<3-> q< vJ m (k t) o ->
     En 0 0< U t o q/\ U t o q< V t o q/\ V t o q< Ex L 0:=by
   intro t o q ht ho hq;obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩:=F1 t o q ho hq;rw [hU,hV];exact ⟨MA _ _ _ _ (Nat.zero_le _) (by omega) (by omega) a2,MB _ _ _ _ (by omega) (by omega) a2 a6,
     MA _ _ _ _ (by omega) le_rfl a6 (by omega)⟩
 have hVV:∀ t o q o' q',t<= m* m-> o<3-> o'<3-> q< vJ m (k t) o-> q'< vJ m (k t) o' ->
     o'< vnx m (k t) o q-> q'< q-> V t o' q'< V t o q:=by
   intro t o q o' q' ht ho ho' hq hq' hlt hqq;obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩:=F1 t o q ho hq;obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩:=F1 t o' q' ho' hq';have hle:vnx m (k t) o' q'<= vnx m (k t) o q:=by
     by_contra hc
     have:=b7 _ hlt (by omega)
     omega
   rw [hV,hV];rcases Nat.lt_or_eq_of_le hle with h|h
   · exact (MA _ _ _ 0 le_rfl (by omega) b6 (by omega)).trans (MB _ _ _ _ (by omega) (by omega) (by omega) a6)
   · rw [h];exact (h1 _ _ _ (by omega) (F2 _ _ q' q a4 hqq a5).1 a6).1
 have keyS:∀ t o q q',t<= m* m-> o<3-> q< vJ m (k t) o-> q'< q ->
     U t o q< U t o q'/\ V t o q'< V t o q:=by
   intro t o q q' ht ho hq hc;obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩:=F1 t o q ho hq;refine ⟨?_,hVV t o q o q' ht ho ho hq (by omega) a3 hc⟩;rw [hU,hU];exact (h1 _ _ _ (by omega) (F2 _ _ q' q (by omega) hc hq).2.2.1 a2).2
 have key:∀ t o q t' o' q',t<= m* m-> t'<= m* m-> o<3-> o'<3-> q< vJ m (k t) o ->
     q'< vJ m (k t') o'->3* t+ o<3* t'+ o' ->
     (q'< q/\ U t o q< U t' o' q'/\ V t' o' q'< V t o q)\/ V t o q< U t' o' q':=by
   intro t o q t' o' q' ht ht' ho ho' hq hq' hc;obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩:=F1 t o q ho hq;obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩:=F1 t' o' q' ho' hq'
   by_cases hd:3* t+ vnx m (k t) o q<=3* t'+ o'
   · right;rw [hU,hV];exact MA _ _ _ _ hd (by omega) a6 b2
   · obtain rfl:t= t':=by omega
     have:=a7 o' (by omega) (by omega)
     refine Or.inl ⟨by omega,?_,hVV t o q o' q' ht ho ho' hq hq' (by omega) (by omega)⟩;rw [hU,hU];exact (MB _ _ _ 0 (by omega) (by omega) a2 (by omega)).trans (MA _ _ _ _ le_rfl (by omega) (by omega) b2)
 have hJ0:∀ c,vJ m c 0= m:=fun c=>by simp [vJ]
 have hJ1:∀ c,vJ m c 1= m-1:=fun c=>by simp [vJ]
 have hC:∀ t o q t' o' q' g r,t<= m* m-> o<3-> q< vJ m (k t) o-> t'<= m* m-> o'<3 ->
     q'< vJ m (k t') o'-> g<= L-> r< m-> V t o q= En g (w r)-> U t' o' q'= Ex g r ->
     Ch (En 0 0+(V t o q- En 0 0)) (En 0 0+(U t' o' q'- En 0 0)):=by
   intro t o q t' o' q' g r x1 x2 x3 y1 y2 y3 hg hr e1 e2
   have:=hb _ _ _ x1 x2 x3
   have:=hb _ _ _ y1 y2 y3
   rw [Nat.add_sub_cancel' (by omega),Nat.add_sub_cancel' (by omega),e1,e2];exact h3 g r hg hr
 have h00:=MA 0 L 0 0 (Nat.zero_le _) le_rfl (by omega) (by omega);refine ⟨Ex L 0- En 0 0+1,fun j=>En 0 0+ j,fun j _=>by simp only;omega,
   fun j hj=>hG (En 0 0+ j) (by omega) (by omega),?_⟩
 obtain ⟨S,hS⟩:∃ S:Finset (ℕ × ℕ × ℕ),∀ a,a ∈ S ↔
     a.1<= m* m/\ a.2.1<3/\ a.2.2< vJ m (k a.1) a.2.1 :=
   ⟨((Finset.range (m* m+1)) ×ˢ Finset.range 3 ×ˢ Finset.range m).filter
     (fun a=>a.2.2< vJ m (k a.1) a.2.1),fun a=>by
     simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
     have:=fun h1 h2=>(F1 a.1 a.2.1 a.2.2 h1 h2).1
     omega⟩
 have hS':∀ t o q,t<= m* m-> o<3-> q< vJ m (k t) o->(t,o,q) ∈ S:=fun t o q a b c=>(hS _).2 ⟨a,b,c⟩;refine Q2e m _ m _ S (fun a=>U a.1 a.2.1 a.2.2- En 0 0) (fun a=>V a.1 a.2.1 a.2.2- En 0 0)
   (fun a=>a.2.2) (fun a=>3* a.1+ a.2.1) (fun a=>s a.1 (if a.2.1=0 then
     (if w a.2.2=0 then m-1 else w a.2.2-1) else if a.2.1=1 then a.2.2 else 1- a.2.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · intro a ha;exact (F1 _ _ _ ((hS a).1 ha).2.1 ((hS a).1 ha).2.2).1
 · intro a ha
   have:=hb _ _ _ ((hS a).1 ha).1 ((hS a).1 ha).2.1 ((hS a).1 ha).2.2
   omega
 · rintro ⟨t,o,q⟩ ha ⟨t',o',q'⟩ ha' hne;obtain ⟨x1,x2,x3⟩:=(hS _).1 ha;obtain ⟨y1,y2,y3⟩:=(hS _).1 ha';simp only at x1 x2 x3 y1 y2 y3 ⊢
   have:=hb _ _ _ x1 x2 x3
   have:=hb _ _ _ y1 y2 y3
   rcases (by omega:3* t+ o<3* t'+ o'\/3* t'+ o'<3* t+ o\/(t= t'/\ o= o'/\ q'< q) \/
     (t'= t/\ o'= o/\ q< q')\/(t= t'/\ o= o'/\ q= q')) with h|h|h|h|h
   · have:=key _ _ _ _ _ _ x1 y1 x2 y2 x3 y3 h;omega
   · have:=key _ _ _ _ _ _ y1 x1 y2 x2 y3 x3 h;omega
   · obtain ⟨rfl,rfl,h⟩:=h
     have:=keyS _ _ _ _ x1 x2 x3 h;omega
   · obtain ⟨rfl,rfl,h⟩:=h
     have:=keyS _ _ _ _ y1 y2 y3 h;omega
   · exact absurd (by rw [h.1,h.2.1,h.2.2]) hne
 · intro i hi;obtain ⟨t,ht,h⟩:=hsT i (if i=0 then 1 else 0) hi (by split_ifs<;>omega) (by split_ifs<;>omega);rcases h with h|h
   · exact ⟨(t,1,0),hS' _ _ _ (by omega) (by omega) (by rw [hJ1];omega),h.1⟩
   · exact ⟨(t,1,1),hS' _ _ _ (by omega) (by omega) (by rw [hJ1];omega),h.2⟩
 · rintro ⟨t,o,q⟩ ha ⟨t',o',q'⟩ ha' h0 h0' e;obtain ⟨x1,x2,x3⟩:=(hS _).1 ha;obtain ⟨y1,y2,y3⟩:=(hS _).1 ha';simp only at x1 x2 x3 y1 y2 y3 h0 h0' e;obtain ⟨rfl,rfl⟩:t=0/\ o=0:=by omega
   obtain ⟨rfl,rfl⟩:t'=0/\ o'=0:=by omega
   rw [hJ0] at x3 y3
   have:=hwm q x3
   have:=hwm q' y3
   rw [if_pos rfl,if_pos rfl,hs0 _ (by split_ifs<;>omega),hs0 _ (by split_ifs<;>omega)] at e;rw [hwi q q' x3 y3 (by split_ifs at e<;>omega)]
 · rintro ⟨t,o,q⟩ ha;obtain ⟨x1,x2,x3⟩:=(hS _).1 ha;simp only at x1 x2 x3 ⊢;interval_cases o
   · rcases Nat.eq_zero_or_pos t with rfl|ht0
     · exact Or.inl rfl
     · obtain ⟨b,rfl⟩:∃ b,t= b+1:=⟨t-1,by omega⟩;have hq:q< m:=by rwa [hJ0] at x3
       have hp:=hwm q hq;have hcol:=hsS b (w q) hp;right;rcases (by omega:w q+1= m\/(w q<2/\ k b+2< m-1) \/
         (w q+1< m/\(2<= w q\/ m-1<= k b+2))) with h|h|h
       · have y3:m-1< vJ m (k b) 0:=by rw [hJ0];omega
         refine ⟨(b,0,m-1),hS' _ _ _ (by omega) (by omega) y3,by simp only;omega,?_,
           _,_,Or.inr rfl,Or.inl rfl,Or.inl (hC b 0 (m-1) _ _ _ (3*(b+1)+0) q (by omega) (by omega) y3
             x1 x2 x3 (by omega) hq ?_ ?_)⟩
         · show s b _= s (b+1) (if w q=0 then m-1 else w q-1);rw [hcol];congr 1;simp only [sw,h4.1]
           split_ifs<;>omega
         · rw [hV];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
         · rw [hU];congr 1
       · have y3:w q< vJ m (k b) 2:=by simp only [vJ];split_ifs<;>omega
         refine ⟨(b,2,w q),hS' _ _ _ (by omega) (by omega) y3,by simp only;omega,?_,
           _,_,Or.inr rfl,Or.inl rfl,Or.inl (hC b 2 (w q) _ _ _ (3*(b+1)+0) q (by omega) (by omega) y3
             x1 x2 x3 (by omega) hq ?_ ?_)⟩
         · show s b (1- w q)= s (b+1) (if w q=0 then m-1 else w q-1);rw [hcol];congr 1;simp only [sw]
           split_ifs<;>omega
         · rw [hV];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
         · rw [hU];congr 1
       · have y3:w q< vJ m (k b) 1:=by rw [hJ1];omega
         refine ⟨(b,1,w q),hS' _ _ _ (by omega) (by omega) y3,by simp only;omega,?_,
           _,_,Or.inr rfl,Or.inl rfl,Or.inl (hC b 1 (w q) _ _ _ (3*(b+1)+0) q (by omega) (by omega) y3
             x1 x2 x3 (by omega) hq ?_ ?_)⟩
         · show s b (w q)= s (b+1) (if w q=0 then m-1 else w q-1);rw [hcol];congr 1;simp only [sw]
           split_ifs<;>omega
         · rw [hV];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
         · rw [hU];congr 1
   · have hq:q+1< m:=by rw [hJ1] at x3;omega
     have h5:=h4.2 q hq;have y3:w q-1< vJ m (k t) 0:=by rw [hJ0];omega
     refine Or.inr ⟨(t,0,w q-1),hS' _ _ _ x1 (by omega) y3,by simp only;omega,?_,
       _,_,Or.inr rfl,Or.inl rfl,Or.inl (hC t 0 (w q-1) _ _ _ (3* t+1) q x1 (by omega) y3
         x1 x2 x3 (by omega) (by omega) ?_ ?_)⟩
     · show s t (if w (w q-1)=0 then m-1 else w (w q-1)-1)= s t q;rw [h5.2.2];rfl
     · rw [hV];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
     · rw [hU];congr 1
   · have hx:q<2/\ k t+2< m-1:=by simp only [vJ] at x3;split_ifs at x3<;>omega
     have y3:1- q< vJ m (k t) 1:=by rw [hJ1];omega
     refine Or.inr ⟨(t,1,1- q),hS' _ _ _ x1 (by omega) y3,by simp only;omega,rfl,
       _,_,Or.inr rfl,Or.inl rfl,Or.inl ?_⟩
     rcases (by omega:q=0\/ q=1) with rfl|rfl
     · refine hC t 1 (1-0) _ _ _ (3* t+2) 0 x1 (by omega) y3 x1 x2 x3 (by omega) (by omega) ?_ ?_
       · rw [hV];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
       · rw [hU];congr 1
     · refine hC t 1 (1-1) _ _ _ (3* t+2) (m-1) x1 (by omega) y3 x1 x2 x3 (by omega) (by omega) ?_ ?_
       · rw [hV,h4.1];congr 1<;>simp only [vnx,vie]<;>split_ifs<;>first|omega|contradiction
       · rw [hU];congr 1
 · intro i j hi hj hij;obtain ⟨t,ht,h⟩:=hsT i j hi hj hij;have y3:1< vJ m (k t) 1:=by rw [hJ1];omega
   have:=keyS t 1 1 0 (by omega) (by omega) y3 (by omega)
   have:=hb t 1 0 (by omega) (by omega) (by omega)
   have:=hb t 1 1 (by omega) (by omega) (by omega)
   refine ⟨(t,1,1),hS' _ _ _ (by omega) (by omega) y3,
     (t,1,0),hS' _ _ _ (by omega) (by omega) (by omega),?_,rfl,by simp only;omega,by simp only;omega⟩
   rcases h with h|h
   · exact Or.inr ⟨h.2,h.1⟩
   · exact Or.inl ⟨h.2,h.1⟩
theorem vL (Ch:ℕ-> ℕ-> Prop) (G:ℕ-> Prop) (m M:ℕ) (hm:2<= m) (hM:M=(m* m+1)* m)
   (hs:∀ p q,Ch p q-> Ch q p) (A B C D:ℕ-> ℕ)
   (h1:∀ i,i<2* M-> A i< C i/\ C i< B i/\ Ch (A i) (B i)/\ Ch (C i) (D i)/\ G (A i)/\ G (B i) /\
     G (C i)/\ G (D i))
   (h2:∀ i j,i< j-> j<2* M-> B i< A j) (h3:∀ i j,i<2* M-> j<2* M-> B j< D i)
   (h4:(∀ i j,i< j-> j<2* M-> D i< D j)\/(∀ i j,i< j-> j<2* M-> D j< D i)) :
   Can Ch G (m+1) m:=by
 obtain ⟨P,p0,p1,p2,p3⟩:∃ P:ℕ-> ℕ-> ℕ,(∀ i,P 0 i= A i)/\(∀ i,P 1 i= B i)/\(∀ i,P 2 i= C i) /\
     ∀ i,P 3 i= D i :=
   ⟨fun r i=>if r=0 then A i else if r=1 then B i else if r=2 then C i else D i,
     fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
 have hreg:∀ r i i',r<4-> i<2* M-> i'<2* M->(r=3-> B i'< P r i)/\(r<3 ->
     (i< i'-> P r i< A i')/\(i'< i-> B i'< P r i)/\(i= i'-> P r i= A i'\/ P r i= C i'\/ P r i= B i')):=by
   intro r i i' hr hi hi'
   have:=h1 i hi
   have:=h2 i i'
   have:=h2 i' i
   have:=h3 i i' hi hi'
   interval_cases r<;>simp only [p0,p1,p2,p3]<;>refine ⟨by omega,fun _=>⟨by omega,by omega,?_⟩⟩ <;>
     rintro rfl<;>omega
 have hS:∀ x:ℕ × ℕ × ℕ,x ∈ Finset.range 4 ×ˢ Finset.range M ×ˢ Finset.range 2 ↔
     x.1<4/\ x.2.1< M/\ x.2.2<2:=fun x=>by
   simp only [Finset.mem_product,Finset.mem_range]
 have hadj:∀ i r i',i+1<2* M-> r<4-> i'<2* M ->
     (¬ (A (i+1)< P r i'/\ P r i'< B i)/\ ¬ (B i< P r i'/\ P r i'< A (i+1))) /\
     (¬ (C (i+1)< P r i'/\ P r i'< A (i+1))/\ ¬ (A (i+1)< P r i'/\ P r i'< C (i+1))):=by
   intro i r i' hi hr hi'
   have:=hreg r i' i hr hi' (by omega)
   have:=hreg r i' (i+1) hr hi' hi
   have:=h1 i (by omega)
   have:=h1 (i+1) hi
   have:=h2 i (i+1) (by omega) hi
   rcases (by omega:r=3\/ r<3) with h|h<;>omega
 refine Q6n Ch G m M hm hM (fun k=>A (2* k)) (fun k=>C (2* k)) (fun k=>D (2* k+1))
   (fun k=>D (2* k)) (Finset.range 4 ×ˢ Finset.range M ×ˢ Finset.range 2)
   (fun x=>P x.1 (2* x.2.1+ x.2.2)) (fun x=>x.2.1)
   (fun x=>if x.1=2/\ x.2.2=0 then 1 else if x.1=3 then (if x.2.2=1 then 2 else 3) else 0)
   (fun x=>2* x.2.2+(if x.1=0 then 0 else 1))
   (fun k t=>(if t=0 then 0 else if t=1 then 2 else 3,k,if t=2 then 1 else 0)) hs ?_ ?_
   (fun k hk=>(h1 _ (by omega)).1)
   (fun k hk=>(h1 _ (by omega)).2.1.trans (h2 _ _ (by omega) (by omega)))
   (Or.inl fun k l hk hl=>⟨(h1 _ (by omega)).2.1.trans (h3 _ _ (by omega) (by omega)),
     (h1 _ (by omega)).2.1.trans (h3 _ _ (by omega) (by omega))⟩)
   (h4.imp (fun h=>⟨fun k hk=>h _ _ (by omega) (by omega),fun k hk=>h _ _ (by omega) (by omega)⟩)
     (fun h=>⟨fun k hk=>h _ _ (by omega) (by omega),fun k hk=>h _ _ (by omega) (by omega)⟩)) ?_ ?_
   (fun k hk=>⟨⟨(2,k,1),by simp [hS,hk],rfl,rfl,by simp only [p2];exact (h1 _ (by omega)).2.2.2.1⟩,
     (h1 _ (by omega)).2.2.2.1⟩)
 · rintro ⟨r,k,j⟩ hx;obtain ⟨hr,hk,hj⟩:=(hS _).1 hx;simp only at hr hk hj ⊢
   have:=h1 (2* k+ j) (by omega)
   interval_cases r<;>simp only [p0,p1,p2,p3]<;>tauto
 · rintro ⟨r,k,j⟩ hx ⟨r',k',j'⟩ hy h;obtain ⟨hr,hk,hj⟩:=(hS _).1 hx;obtain ⟨hr',hk',hj'⟩:=(hS _).1 hy;simp only at hr hk hj hr' hk' hj' h;have e1:=hreg r (2* k+ j) (2* k'+ j') hr (by omega) (by omega);have e2:=hreg r' (2* k'+ j') (2* k+ j) hr' (by omega) (by omega)
   have:=h1 (2* k+ j) (by omega)
   have:=h1 (2* k'+ j') (by omega)
   have a1:(2* k+ j<2* k'+ j'-> D (2* k+ j)≠ D (2* k'+ j')) /\
       (2* k'+ j'<2* k+ j-> D (2* k+ j)≠ D (2* k'+ j')):=by
     rcases h4 with h4|h4<;>exact ⟨fun a=>by have:=h4 _ _ a (by omega);omega,
       fun a=>by have:=h4 _ _ a (by omega);omega⟩
   interval_cases r<;>interval_cases r'<;>simp only [p0,p1,p2,p3,true_imp_iff] at e1 e2 h <;>
     (obtain ⟨rfl,rfl⟩:k= k'/\ j= j':=by omega)<;>first|rfl|(exfalso;omega)
 · intro k hk;refine ⟨fun t ht=>?_,by simp [p0],by simp [p2],by simp [p3],by simp [p3]⟩;interval_cases t<;>simp [hS,hk]
 · rintro ⟨r,k,j⟩ hx;obtain ⟨hr,hk,hj⟩:=(hS _).1 hx;simp only at hr hk hj;refine ⟨hk,?_⟩;have a1:=h1 (2* k+ j) (by omega);interval_cases r<;>interval_cases j
   · exact Or.inl ⟨rfl,Or.inl (by simp [p0])⟩
   · exact Or.inl ⟨rfl,Or.inr ⟨(1,k,0),by simp [hS,hk],rfl,rfl,by simp,Or.inr fun c hc=>by
       simp only [p0,p1];exact (hadj (2* k) _ _ (by omega) ((hS c).1 hc).1 (by have:=(hS c).1 hc;omega)).1⟩⟩
   · exact Or.inl ⟨rfl,Or.inr ⟨(0,k,0),by simp [hS,hk],rfl,rfl,by simp,Or.inl (by
       simp only [p0,p1];exact hs _ _ a1.2.2.1)⟩⟩
   · exact Or.inl ⟨rfl,Or.inr ⟨(0,k,1),by simp [hS,hk],rfl,rfl,by simp,Or.inl (by
       simp only [p0,p1];exact hs _ _ a1.2.2.1)⟩⟩
   · exact Or.inr (Or.inl ⟨rfl,by simp [p2]⟩)
   · exact Or.inl ⟨rfl,Or.inr ⟨(0,k,1),by simp [hS,hk],rfl,rfl,by simp,Or.inr fun c hc=>by
       simp only [p0,p2];exact (hadj (2* k) _ _ (by omega) ((hS c).1 hc).1 (by have:=(hS c).1 hc;omega)).2⟩⟩
   · exact Or.inr (Or.inr (Or.inr ⟨rfl,by simp [p3]⟩))
   · exact Or.inr (Or.inr (Or.inl ⟨rfl,by simp [p3]⟩))
theorem Q1i {κ : Type*} [Finite κ] (t : ℕ) : ∃ N : ℕ, ∀ c : ℕ → ℕ → κ,
    ∃ f : ℕ → ℕ, (∀ i j, i < j → j < t → f i < f j) ∧ (∀ i, i < t → f i < N) ∧
      ∃ k : κ, ∀ i j, i < j → j < t → c (f i) (f j) = k := Qr t
theorem Q7e (m:ℕ) (hm:3<= m):∃ K R:ℕ,∀ (Ch:ℕ-> ℕ-> Prop) (G:ℕ-> Prop) (A B:ℕ-> ℕ)
   (c e:ℕ-> ℕ-> ℕ),(∀ p q,Ch p q-> Ch q p) ->
   (∀ i,i< K-> A i< B i/\ Ch (A i) (B i)/\ ∀ j,j< R-> A i< c i j/\ c i j< B i/\ B i< e i j /\
     Ch (c i j) (e i j)/\ G (e i j)/\(j+1< R-> c i j< c i (j+1))) ->
   (∀ i j,i< j-> j< K-> B i< A j)->(∀ i j p,i< K-> j< K-> A i<= p-> p<= B j-> G p) ->
   (∀ i j i' j',i< K-> j< R-> i'< K-> j'< R-> e i j= e i' j'-> c i j= c i' j') ->
   Can Ch G (m+1) m\/ Can Ch G m m:=by
 obtain ⟨R,hR⟩:=Q1i (κ:=Bool) (m-1);obtain ⟨K,hK⟩:=Q1i (κ:=Bool × Bool × Bool) (2*((m* m+1)* m)+(3*(m* m)+8));refine ⟨K,R,fun Ch G A B c e hs hA hBA hG he=>?_⟩;choose o g1 g2 bb g3 using fun i=>hR (fun j j'=>decide (e i j< e i j'));have hR0:0< R:=by have:=g2 0 0 (by omega);omega
 have hmx:∀ i,∃ j,j< R/\ ∀ j',j'< R-> e i j'<= e i j:=fun i=>by
   obtain ⟨j,hj,h⟩:=Finset.exists_max_image (Finset.range R) (e i) ⟨0,Finset.mem_range.2 hR0⟩;exact ⟨j,Finset.mem_range.1 hj,fun j' hj'=>h j' (Finset.mem_range.2 hj')⟩
 choose jm j1 j2 using hmx;obtain ⟨f,f1,f2,⟨k1,k2,k3⟩,hk⟩:=hK (fun i j =>
   (decide (A j<= e i (jm i)),bb i,decide (e i (jm i)< e j (jm j))))
 generalize hT:3*(m* m)+8= T at *;generalize hM:(m* m+1)* m= M at *;have hM0:0< M:=by rw [← hM];positivity
 have hk':∀ i j,i< j-> j<2* M+ T->(A (f j)<= e (f i) (jm (f i))↔ k1= true)/\ bb (f i)= k2 /\
     (e (f i) (jm (f i))< e (f j) (jm (f j))↔ k3= true):=fun i j a b=>by
   have:=hk i j a b
   simp only [Prod.mk.injEq] at this;obtain ⟨x,y,z⟩:=this;exact ⟨by rw [← x];simp,y,by rw [← z];simp⟩
 have hc:∀ i j j',i< K-> j< j'-> j'< R-> c i j< c i j':=fun i j j' hi a b =>
   Q0c (c i) R (fun x hx=>((hA i hi).2.2 x (by omega)).2.2.2.2.2 hx) j' j a b
 have hf:∀ i,i<2* M+ T-> f i< K:=f2
 cases k1
 · have hlt:∀ i j,i< j-> j<2* M+ T-> e (f i) (jm (f i))< A (f j):=fun i j a b=>by
     have:=(hk' i j a b).1
     simp only [Bool.false_eq_true,iff_false] at this;omega
   obtain ⟨c',hc'⟩:∃ c':ℕ-> ℕ-> ℕ,c'= fun g j=>c (f g) (o (f g) j):=⟨_,rfl⟩;obtain ⟨e',he'⟩:∃ e':ℕ-> ℕ-> ℕ,e'= fun g j=>e (f g) (o (f g) j):=⟨_,rfl⟩;have hW:∀ g j,g+1<2* M+ T-> j< m-1->(A (f g)< c' g j/\ c' g j< B (f g)/\ B (f g)< e' g j /\
       e' g j< A (f (g+1)))/\ Ch (c' g j) (e' g j)/\ ∀ j',j< j'-> j'< m-1 ->
         c' g j< c' g j'/\(if k2 then e' g j< e' g j' else e' g j'< e' g j):=by
     intro g j hg hj;subst hc' he';beta_reduce;have h:=(hA (f g) (hf g (by omega))).2.2 _ (g2 (f g) j hj)
     have:=j2 (f g) _ (g2 (f g) j hj)
     have:=hlt g (g+1) (by omega) hg
     refine ⟨⟨h.1,h.2.1,h.2.2.1,by omega⟩,h.2.2.2.1,fun j' a b=>?_⟩;refine ⟨hc (f g) _ _ (hf g (by omega)) (g1 (f g) j j' a b) (g2 (f g) j' b),?_⟩;have h3:=g3 (f g) j j' a b;rw [(hk' g (g+1) (by omega) hg).2.1] at h3;have h':=(hA (f g) (hf g (by omega))).2.2 _ (g2 (f g) j' b)
     cases k2
     · simp only [decide_eq_false_iff_not] at h3
       have:e (f g) (o (f g) j)≠ e (f g) (o (f g) j'):=fun x=>by
         have:=he _ _ _ _ (hf g (by omega)) (g2 (f g) j hj) (hf g (by omega)) (g2 (f g) j' b) x
         have:=hc (f g) _ _ (hf g (by omega)) (g1 (f g) j j' a b) (g2 (f g) j' b)
         omega
       simp only [Bool.false_eq_true,if_false];omega
     · simpa using h3
   have hv:∀ q,q+1< m->(if k2= true then m-2- q else q)< m-1:=fun q hq=>by
     split_ifs<;>omega
   refine Or.inr (vser Ch G m (3*(m* m)+6) hm le_rfl
     (fun g p=>if p=0 then A (f g) else c' g (p-1))
     (fun g q=>if q+1= m then B (f g) else e' g (if k2= true then m-2- q else q))
     (fun q=>if q+1= m then 0 else (if k2= true then m-2- q else q)+1) ?_ ?_ ?_ ?_ ?_)
   · intro g p p' hg a b;refine ⟨?_,?_⟩
     · have:=(hW g (p'-1) (by omega) (by omega)).1
       have:=((hW g (p-1) (by omega) (by omega)).2.2 (p'-1))
       split_ifs<;>omega
     · rw [if_neg (show ¬ p+1= m by omega)]
       have:=(hW g _ (by omega) (hv p (by omega))).1
       by_cases x:p'+1= m
       · rw [if_pos x];omega
       · rw [if_neg x]
         cases k2
         · simpa using ((hW g p (by omega) (by omega)).2.2 p' a (by omega)).2
         · simpa using ((hW g (m-2- p') (by omega) (by omega)).2.2 (m-2- p) (by omega) (by omega)).2
   · intro g p q hg hp hq;have a1:=(hA (f g) (hf g (by omega))).1;have a2:=(hW g (p-1) (by omega) (by omega)).1;have a3:=(hW (g+1) (p-1) (by omega) (by omega)).1
     by_cases x:q+1= m
     · simp only [if_pos x]
       by_cases y:p=0<;>simp only [y,if_true,if_false]<;>omega
     · simp only [if_neg x]
       have:=(hW g _ (by omega) (hv q (by omega))).1
       by_cases y:p=0<;>simp only [y,if_true,if_false]<;>omega
   · intro g q hg hq
     by_cases x:q+1= m
     · simp only [x,if_true];exact (hA (f g) (hf g (by omega))).2.1
     · simp only [if_neg x,Nat.add_sub_cancel,Nat.succ_ne_zero,if_false];exact (hW g _ (by omega) (hv q (by omega))).2.1
   · refine ⟨if_pos (by omega),fun q hq=>?_⟩
     cases k2<;>simp only [Bool.false_eq_true,if_false,if_true]<;>split_ifs<;>omega
   · intro p a b;beta_reduce at a b;rw [if_neg (by omega)] at b;rw [if_pos rfl] at a
     have:=(hW (3*(m* m)+6) _ (by omega) (hv 0 (by omega))).1
     have:=(hA (f (3*(m* m)+6+1)) (hf _ (by omega))).1
     refine hG (f 0) (f (3*(m* m)+6+1)) p (hf _ (by omega)) (hf _ (by omega)) a ?_;omega
 · refine Or.inl (vL Ch G m M (by omega) hM.symm hs (fun i=>A (f i)) (fun i=>B (f i))
     (fun i=>c (f i) (jm (f i))) (fun i=>e (f i) (jm (f i))) (fun i hi=>?_)
     (fun i j a b=>hBA _ _ (f1 i j a (by omega)) (hf j (by omega))) (fun i j hi hj=>?_) ?_)
   · have h:=hA (f i) (hf i (by omega));have h':=h.2.2 _ (j1 (f i));exact ⟨h'.1,h'.2.1,h.2.1,h'.2.2.2.1,hG _ _ _ (hf i (by omega)) (hf i (by omega)) le_rfl h.1.le,
       hG _ _ _ (hf i (by omega)) (hf i (by omega)) h.1.le le_rfl,
       hG _ _ _ (hf i (by omega)) (hf i (by omega)) h'.1.le h'.2.1.le,h'.2.2.2.2.1⟩
   · have:=(hk' i (2* M) (by omega) (by omega)).1.2 rfl
     have:=hBA _ _ (f1 j (2* M) (by omega) (by omega)) (hf _ (by omega))
     omega
   · have hne:∀ i j,i< j-> j<2* M-> e (f i) (jm (f i))≠ e (f j) (jm (f j)):=fun i j a b h=>by
       have h1:=((hA (f i) (hf i (by omega))).2.2 _ (j1 (f i)));have h2:=((hA (f j) (hf j (by omega))).2.2 _ (j1 (f j)))
       have:=he _ _ _ _ (hf i (by omega)) (j1 (f i)) (hf j (by omega)) (j1 (f j)) h
       have:=hBA _ _ (f1 i j a (by omega)) (hf j (by omega))
       omega
     cases k3
     · exact Or.inr fun i j a b=>by
         have:=(hk' i j a (by omega)).2.2
         have:=hne i j a b
         simp only [Bool.false_eq_true,iff_false] at *;omega
     · exact Or.inl fun i j a b=>(hk' i j a (by omega)).2.2.2 rfl
theorem vcr (m:ℕ) (hm:3<= m):∃ K R:ℕ,∀ (Ch:ℕ-> ℕ-> Prop) (G:ℕ-> Prop) (A B:ℕ-> ℕ)
   (c e:ℕ-> ℕ-> ℕ) (L:ℕ),(∀ p q,Ch p q-> Ch q p) ->
   (∀ i,i< K-> A i< B i/\ B i<= L/\ Ch (A i) (B i)/\ ∀ j,j< R-> A i< c i j/\ c i j< B i /\
     Ch (c i j) (e i j)/\ G (e i j)/\ e i j<= L/\(j+1< R-> c i j< c i (j+1))) ->
   (∀ i j,i< j-> j< K-> B i< A j)->(∀ i j p,i< K-> j< K-> A i<= p-> p<= B j-> G p) ->
   (∀ i j i' j',i< K-> j< R-> i'< K-> j'< R-> e i j= e i' j'-> c i j= c i' j') ->
   ((∀ i j,i< K-> j< R-> B i< e i j)\/(∀ i j,i< K-> j< R-> e i j< A i)) ->
   Can Ch G (m+1) m\/ Can Ch G m m:=by
 obtain ⟨K,R,h⟩:=Q7e m hm;refine ⟨K,R,fun Ch G A B c e L hs hA hBA hG he hd=>?_⟩;rcases hd with hd|hd
 · exact h Ch G A B c e hs (fun i hi=>⟨(hA i hi).1,(hA i hi).2.2.1,fun j hj=>by
     have x:=(hA i hi).2.2.2 j hj;exact ⟨x.1,x.2.1,hd i j hi hj,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2⟩⟩) hBA hG he
 · have hL:∀ x,x<= L-> L-(L- x)= x:=fun x hx=>by omega
   refine (h (fun p q=>Ch (L- p) (L- q)) (fun p=>p<= L/\ G (L- p)) (fun i=>L- B (K-1- i))
     (fun i=>L- A (K-1- i)) (fun i j=>L- c (K-1- i) (R-1- j))
     (fun i j=>L- e (K-1- i) (R-1- j)) (fun p q x=>hs _ _ x) (fun i hi=>?_) (fun i j a b=>?_)
     (fun i j p hi hj a b=>?_) (fun i j i' j' hi hj hi' hj' x=>?_)).imp (Q5b Ch G _ m L)
       (Q5b Ch G _ m L)
   · have x:=hA (K-1- i) (by omega);refine ⟨by omega,?_,fun j hj=>?_⟩
     · show Ch (L-(L- B _)) (L-(L- A _));rw [hL _ x.2.1,hL _ (by omega)];exact hs _ _ x.2.2.1
     · have y:=x.2.2.2 (R-1- j) (by omega)
       have:=hd (K-1- i) (R-1- j) (by omega) (by omega)
       refine ⟨by omega,by omega,by omega,?_,⟨by omega,?_⟩,fun hj'=>?_⟩
       · show Ch (L-(L- c _ _)) (L-(L- e _ _));rw [hL _ (by omega),hL _ y.2.2.2.2.1];exact y.2.2.1
       · show G (L-(L- e _ _));rw [hL _ y.2.2.2.2.1];exact y.2.2.2.1
       · have z:=(x.2.2.2 (R-1-(j+1)) (by omega)).2.2.2.2.2 (by omega);rw [show R-1-(j+1)+1= R-1- j by omega] at z;omega
   · have:=hBA (K-1- j) (K-1- i) (by omega) (by omega)
     have:=hA (K-1- i) (by omega)
     omega
   · have:=hA (K-1- i) (by omega)
     have:=hA (K-1- j) (by omega)
     exact ⟨by omega,hG (K-1- j) (K-1- i) _ (by omega) (by omega) (by omega) (by omega)⟩
   · have y:=((hA (K-1- i) (by omega)).2.2.2 (R-1- j) (by omega)).2.2.2.2.1;have y':=((hA (K-1- i') (by omega)).2.2.2 (R-1- j') (by omega)).2.2.2.2.1;exact congrArg (L- ·) (he (K-1- i) (R-1- j) (K-1- i') (R-1- j') (by omega) (by omega)
       (by omega) (by omega) (by omega))
theorem vlt {n:ℕ} {w:ℕ} {u:ℕ-> Fin n} {d:ℕ-> Bool} {r:ℕ-> ℕ} {p q:ℕ}
   (h:ChordP w u d r p q):p<2* w/\ q<2* w:=by
 obtain ⟨x,y,⟨hx,hy,-⟩,h⟩:=h;simp only [tpos] at h;rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>constructor<;>split_ifs<;>omega
theorem Q4j (n m : ℕ) : ∃ K s R : ℕ, ∀ (w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
    (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → (∀ x, x + 1 < w → u x ≠ u (x + 1)) →
    R ≤ t → PatVL w u d r K s → KModel w t u d r m := by
 obtain ⟨K0,R0,hc⟩:=vcr (m+3) (by omega);obtain ⟨D,hD⟩:∃ D,D= m+4:=⟨_,rfl⟩;obtain ⟨M1,hM1⟩:∃ M,M= Fintype.card Bool* K0+3:=⟨_,rfl⟩;obtain ⟨M2,hM2⟩:∃ M,M= R0+2* D+1:=⟨_,rfl⟩;obtain ⟨S,hS⟩:∃ S,S= Fintype.card (Bool × Bool)* M2:=⟨_,rfl⟩;obtain ⟨K,hK⟩:∃ K,K= Fintype.card (Bool × Bool × Bool × Bool)* M1:=⟨_,rfl⟩;refine ⟨K,S+2* D,2* D,fun w t u d r h1 h2 ht ⟨c,a,b,p1,p2,p3⟩=>?_⟩;obtain ⟨g,g1,g2,col,g3⟩:=thin (fun i=>(decide (a i+ c % (2* w)<2* w),
   decide (b i+ c % (2* w)<2* w),decide (b i+ D< w),decide (w+ D<= a i))) M1
 have rc:=Q3l w c;have q1:∀ j i,i< j-> j< K-> rot (2* w) c (a i)< rot (2* w) c (a j) :=
   Q0c (fun i=>rot (2* w) c (a i)) K (fun i hi=>by
     have:=p1 i (by omega)
     have:=p2 i hi
     show rot (2* w) c (a i)< rot (2* w) c (a (i+1))
     omega)
 have q2:∀ i j,i< j-> j< K-> rot (2* w) c (b i)< rot (2* w) c (a j):=fun i j x y=>by
   have:=p2 i (by omega)
   rcases (by omega:i+1= j\/ i+1< j) with rfl|z
   · exact this
   · exact this.trans (q1 _ _ z y)
 have F:∀ i,i< M1-> g i< K/\ a (g i)<2* w/\ b (g i)<2* w /\
     rot (2* w) c (a (g i))+(S+2* D)+1< rot (2* w) c (b (g i)) /\
     (a (g i)+ c % (2* w)<2* w↔ a (g 0)+ c % (2* w)<2* w) /\
     (b (g i)+ c % (2* w)<2* w↔ b (g 0)+ c % (2* w)<2* w) /\
     (b (g i)+ D< w↔ b (g 0)+ D< w)/\(w+ D<= a (g i)↔ w+ D<= a (g 0)):=fun i hi=>by
   have x:=g2 i hi;have y:=p1 (g i) (by omega);have z:=(g3 i hi).trans (g3 0 (by omega)).symm;simp only [Prod.mk.injEq,decide_eq_decide] at z;exact ⟨by omega,y.1,y.2.1,y.2.2.2,z⟩
 have e0:(a (g 0)+ c % (2* w)<2* w↔ b (g 0)+ c % (2* w)<2* w):=by
   have f0:=F 0 (by omega);have f1:=F 1 (by omega)
   have:=q2 _ _ (g1 0 1 (by omega) (by omega)) f1.1
   have:=rc _ f0.2.1
   have:=rc _ f0.2.2.1
   have:=rc _ f1.2.1
   have:=rc _ f1.2.2.1
   omega
 have O:∀ i,i< M1-> a (g i)+(S+2* D)+1< b (g i)/\ ∀ j,i< j-> j< M1-> b (g i)< a (g j) :=
   fun i hi=>by
     have f:=F i hi
     have:=rc _ f.2.1
     have:=rc _ f.2.2.1
     refine ⟨by omega,fun j x y=>?_⟩;have f':=F j y
     have:=rc _ f'.2.1
     have:=q2 _ _ (g1 i j x y) f'.1
     omega
 have Z:(∀ i,i< M1-> b (g i)+ D< w)\/(∀ i,i< M1-> w+ D<= a (g i)):=by
   by_cases x:b (g 0)+ D< w
   · exact Or.inl fun i hi=>(F i hi).2.2.2.2.2.2.1.2 x
   · by_cases y:w+ D<= a (g 0)
     · exact Or.inr fun i hi=>(F i hi).2.2.2.2.2.2.2.2 y
     · exfalso
       have:=F 1 (by omega)
       have:=F 2 (by omega)
       have:=O 0 (by omega)
       have:=O 1 (by omega)
       have:=(O 0 (by omega)).2 1 (by omega) (by omega)
       have:=(O 1 (by omega)).2 2 (by omega) (by omega)
       omega
 have I:∀ i,i< M1-> ∀ z,a (g i)< z-> z< b (g i)-> ∃ z',ChordP w u d r z z'/\ z'<2* w /\
     (z'< a (g i)\/ b (g i)< z'):=fun i hi z x y=>by
   have f:=F i hi
   have:=rc _ f.2.1
   have:=rc _ f.2.2.1
   have:=rc z (by omega)
   obtain ⟨z',k1,k2⟩:=p3 (g i) (by omega) z (by omega) (by omega) (by omega)
   have:=rc z' (vlt k1).2
   exact ⟨z',k1,(vlt k1).2,by omega⟩
 choose! v hv using I
 choose l l1 l2 cl l3 using fun i=>thin (fun x=>(decide (w<= v i (a (g i)+1+ x)+ D /\
   v i (a (g i)+1+ x)< w+ D),decide (b (g i)< v i (a (g i)+1+ x)))) M2
 obtain ⟨h,E1,E2,X,E3⟩:=thin (fun i=>(cl i).2) K0;have hq:∀ p p' q,ChordP w u d r p q-> ChordP w u d r p' q-> p= p':=fun p p' q x y =>
   Q30 h1 (Q6 x) (Q6 y)
 have U:∀ i j,i< M1-> j< M2-> a (g i)< a (g i)+1+ l i j/\ a (g i)+1+ l i j< b (g i) /\
     ChordP w u d r (a (g i)+1+ l i j) (v i (a (g i)+1+ l i j))/\ v i (a (g i)+1+ l i j)<2* w /\
     (v i (a (g i)+1+ l i j)< a (g i)\/ b (g i)< v i (a (g i)+1+ l i j)):=fun i j hi hj=>by
   have x:=l2 i j hj;have y:=(O i hi).1;exact ⟨by omega,by omega,hv i hi _ (by omega) (by omega)⟩
 have V:∀ i j,i< M1-> j< M2->(v i (a (g i)+1+ l i j)+ D< w\/ w+ D<= v i (a (g i)+1+ l i j)) :=
   fun i j hi hj=>by
     obtain ⟨e',he'⟩:=Q0p w 0 D M2 (fun j=>v i (a (g i)+1+ l i j))
       (fun j hj=>(U i j hi hj).2.2.2.1)
       (fun j j' x y (z:v i _= v i _)=>by
         have:=hq _ _ _ (U i j hi (by omega)).2.2.1 (by rw [z];exact (U i j' hi y).2.2.1)
         have:=l1 i j j' x y
         omega) (by omega)
       (fun j hj=>by
         simp only [Nat.zero_mod,Nat.add_zero];exact iff_of_true (U i j hi hj).2.2.2.1 (U i 0 hi (by omega)).2.2.2.1)
       (fun j hj=>decide_eq_decide.1 (congrArg Prod.fst ((l3 i j hj).trans (l3 i 0 (by omega)).symm)))
     exact (he' j hj).2.2
 have W:∀ i j,j< M2->(b (g i)< v i (a (g i)+1+ l i j)↔(cl i).2= true):=fun i j hj=>by
   have s:decide (b (g i)< v i (a (g i)+1+ l i j))=(cl i).2:=congrArg Prod.snd (l3 i j hj);rw [← s,decide_eq_true_iff]
 have E2':∀ i,i< K0-> h i< M1:=fun i hi=>by
   have:=E2 i hi
   omega
 have fin:=hc (ChordP w u d r) (fun p=>p<2* w/\(p+ D< w\/ w+ D<= p)) (fun i=>a (g (h i)))
   (fun i=>b (g (h i))) (fun i j=>a (g (h i))+1+ l (h i) j)
   (fun i j=>v (h i) (a (g (h i))+1+ l (h i) j)) (2* w-1) (fun _ _=>Q6)
   (fun i hi=>by
     have f:=F (h i) (E2' i hi);have o:=O (h i) (E2' i hi);exact ⟨by omega,by omega,(p1 (g (h i)) (by omega)).2.2.1,fun j hj=>by
       have u:=U (h i) j (E2' i hi) (by omega);exact ⟨u.1,u.2.1,u.2.2.1,⟨u.2.2.2.1,V (h i) j (E2' i hi) (by omega)⟩,by omega,fun hj'=>by
         have:=l1 (h i) j (j+1) (by omega) (by omega)
         omega⟩⟩)
   (fun i j x y=>(O (h i) (E2' i (by omega))).2 (h j) (E1 i j x y) (E2' j y))
   (fun i j p hi hj x y=>by
     have:=F (h j) (E2' j hj)
     have:=Z.imp (fun z=>z (h j) (E2' j hj)) (fun z=>z (h i) (E2' i hi))
     exact ⟨by omega,by omega⟩)
   (fun i j i' j' hi hj hi' hj' x=>hq _ _ _ (U (h i) j (E2' i hi) (by omega)).2.2.1 (by
     rw [x];exact (U (h i') j' (E2' i' hi') (by omega)).2.2.1))
   (by
     cases X
     · exact Or.inr fun i j hi hj=>(U (h i) j (E2' i hi) (by omega)).2.2.2.2.resolve_right fun x=>by
         have:=(W (h i) j (by omega)).1 x
         have:=E3 i hi
         simp_all
     · exact Or.inl fun i j hi hj=>(W (h i) j (by omega)).2 (E3 i hi))
 subst hD;rcases fin with ⟨N,z,x1,x2,x3⟩|⟨N,z,x1,x2,x3⟩
 · exact Q3t w t u d r (m+4) m (by omega) ⟨N,z,x1,x2,Q1v (by omega) x3⟩
 · exact Q3t w t u d r (m+3) m (by omega) ⟨N,z,x1,fun j hj=>⟨(x2 j hj).1,by
     have:=(x2 j hj).2
     omega⟩,Q1v (by omega) x3⟩
theorem Q54 (n m : ℕ) : ∃ k s R : ℕ, ∀ (N w t : ℕ) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → (∀ x, x + 1 < w → u x ≠ u (x + 1)) →
  R ≤ t → PatV w u d r (k + N) → KModel w t u d r m ∨ PatVS w u d r N s := by
 obtain ⟨K, s, R, h⟩ := Q4j n m
 exact ⟨K, s, R, fun N w t u d r h1 h2 ht hp => (Q6j w u d r K N s hp).imp (h w t u d r h1 h2 ht) id⟩
end PPat
theorem Ql (n w : ℕ) (hw : 0 < w) (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ)
  (h : TypeSol n w u d r) : GridCol n w (3 * w) u d r := by
 unfold GridCol
 obtain ⟨cB, cT, pB, pT, hc⟩ := h
 obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
 let col : ℕ × Bool → Option (Fin n) := fun p => if p.2 then cT p.1 else cB p.1
 let par : ℕ × Bool → ℕ × Bool := fun p => if p.2 then pT p.1 else pB p.1
 have G : Good n w col par :=
  ⟨fun p hp hc => (h1 p hp hc).1, fun p hp hc => (h1 p hp hc).2.1,
   fun p hp hc => (h1 p hp hc).2.2.1, fun p hp hc => (h1 p hp hc).2.2.2, h2⟩
 obtain ⟨V, Hc, e1, e2, e3, e4⟩ := core n w hw col par G
 have hB : ∀ x, x < w → V 0 x = cB x := fun x hx => by simpa [col] using (e3 x hx).1
 have hT : ∀ x, x < w → V (3 * w) x = cT x := fun x hx => by simpa [col] using (e3 x hx).2
 refine ⟨V, Hc, e1, e2, ?_, ?_, ?_, ?_⟩
 ·intro x y hx hy hr' hmin
  have := h3 x y hx hy hr' hmin
  simp only [hB x hx, hT x hx, hB y hy, hT y hy]
  exact this
 ·intro x hx hmin
  have := h4 x hx hmin
  simp only [hB x hx, hT x hx]
  exact this
 ·intro x hx hmax
  have := h5 x hx hmax
  simp only [hB x hx, hT x hx]
  exact this
 ·obtain ⟨x, hx, hn⟩ := h6
  by_cases hb : cB x = some (u x)
  ·have hne : pB x ≠ (x, true) := fun h => hn ⟨hb, h⟩
   obtain ⟨i, hi, hv⟩ := e4 x hx (by simp [col, hb]) (by simpa [par] using hne)
   exact ⟨i, x, hi, hx, by rw [hv]; simp⟩
  ·exact ⟨0, x, by omega, hx, by rw [hB x hx]; exact hb⟩
lemma Q53 {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {T T' : ℕ} (h : T ≤ T')
  (hp : PatNC w u d r T') : PatNC w u d r T := by
 obtain ⟨c, x, x', y, y', h1, h2⟩ := hp
 exact ⟨c, x, x', y, y', fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩
lemma Q4i {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {T T' : ℕ} (h : T ≤ T')
  (hp : PatTNC w u d r T') : PatTNC w u d r T := by
 obtain ⟨c, x, x', y, y', h1, h2, h3⟩ := hp
 exact ⟨c, x, x', y, y', fun k hk => h1 k (by omega), fun k hk => h2 k (by omega),
  fun k l hk hl => h3 k l (by omega) (by omega)⟩
lemma Q5p {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {T T' : ℕ} (h : T ≤ T')
  (hp : PatZ w u d r T') : PatZ w u d r T := by
 obtain ⟨c, h1, g2, h2, g3, h3, a, z, b, e, q1, q2, q3, q4, q5, q6, q7⟩ := hp
 refine ⟨c, h1, g2, h2, g3, h3, a, z, b, e, q1, q2, q3, fun i hi => q4 i (by omega), fun i hi => q5 i (by omega), ?_, ?_⟩
 ·rcases q6 with q | q
  ·exact Or.inl fun i hi => q i (by omega)
  ·exact Or.inr fun i hi => q i (by omega)
 ·rcases q7 with q | q
  ·exact Or.inl fun i hi => q i (by omega)
  ·exact Or.inr fun i hi => q i (by omega)
lemma Q5o {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ} {T T' : ℕ} (h : T ≤ T')
  (hp : PatV w u d r T') : PatV w u d r T := by
 obtain ⟨c, a, b, h1, h2, h3⟩ := hp
 exact ⟨c, a, b, fun i hi => h1 i (by omega), fun i hi => h2 i (by omega),
  fun i hi => h3 i (by omega)⟩
lemma Q31 {n w : ℕ} {u : ℕ → Fin n} {d : ℕ → Bool} {r : ℕ → ℕ}
  (hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1)) {p q : ℕ} (hc : ChordP w u d r p q)
  (hq : q = p + 1 ∨ p = q + 1 ∨ (p + 1 = 2 * w ∧ q = 0) ∨ (q + 1 = 2 * w ∧ p = 0)) : False := by
 obtain ⟨x, y, ⟨hx, hy, hu, hr, _⟩, h⟩ := hc
 have hxy : x ≠ y := by rintro rfl; omega
 rcases h with ⟨hp, hq'⟩ | ⟨hq', hp⟩ <;>
 ·cases hdx : d x <;> cases hdy : d y <;> simp [tpos, hdx, hdy] at hp hq' <;>
  ·have : x + 1 = y ∨ y + 1 = x := by omega
   rcases this with e | e
   ·exact hnadj x (by omega) (by rw [e]; exact hu)
   ·exact hnadj y (by omega) (by rw [e]; exact hu.symm)
open PHer PZ1 PCaps PZ3 PPat PClique in
theorem Q4b (n : ℕ) : ∃ w t : ℕ, 0 < t ∧ ∀ (u : ℕ → Fin n) (d : ℕ → Bool) (r : ℕ → ℕ),
  (∀ x y, x < w → y < w → x ≠ y → u x = u y → r x ≠ r y) → GridCol n w t u d r := by
 obtain ⟨T₁, R₁, h₁⟩ := Q4h n (4 * n + 1)
 obtain ⟨T₂, R₂, h₂⟩ := Q40 n (4 * n + 1)
 obtain ⟨T₃, R₃, h₃⟩ := Q55 n (4 * n + 1)
 obtain ⟨k, s, R₄, h₄⟩ := Q54 n (4 * n + 1)
 obtain ⟨N, hN⟩ := Q15 n s
 obtain ⟨g, hg⟩ := Q5l n (max (max T₁ T₂) (max (max T₃ (k + N)) 1)) (le_max_of_le_right (le_max_of_le_right le_rfl))
 obtain ⟨W, hW⟩ := Q0y n g
 set w := max (max (W + 1) (max R₁ R₂)) (max R₃ (max R₄ 1)) with hw
 have hw1 : W < w := by omega
 have hwR1 : R₁ ≤ 3 * w := by omega
 have hwR2 : R₂ ≤ 3 * w := by omega
 have hwR3 : R₃ ≤ 3 * w := by omega
 have hwR4 : R₄ ≤ 3 * w := by omega
 have hw0 : 0 < w := by omega
 refine ⟨w, 3 * w, by omega, fun u d r hinj => ?_⟩
 have ht2 : 2 ≤ 3 * w := by omega
 by_cases hA : ∃ x, x + 1 < w ∧ u x = u (x + 1)
 ·obtain ⟨x, hx, hxx⟩ := hA
  exact Ql n w hw0 u d r (Qu n w x u d r hinj hx hxx)
 ·push_neg at hA
  have hnadj : ∀ x, x + 1 < w → u x ≠ u (x + 1) := hA
  have hK : ∀ m, 4 * n + 1 ≤ m → KModel w (3 * w) u d r m → GridCol n w (3 * w) u d r := by
   intro m hm ⟨X, a, b, c, e⟩
   exact Q29 n w (3 * w) ht2 u d r hinj hnadj m hm X a b c e
  have hK' : KModel w (3 * w) u d r (4 * n + 1) → GridCol n w (3 * w) u d r := hK _ le_rfl
  rcases hg w u d r hinj with hb | ⟨p, hp, hch⟩ | hV | hNC | hTNC | hZ
  ·exact Ql n w hw0 u d r (hW w hw1 u d r hinj hb)
  ·exfalso
   refine Q31 hnadj hch ?_
   by_cases hpw : p + 1 = 2 * w
   ·right; right; left
    refine ⟨hpw, ?_⟩
    rw [hpw, Nat.mod_self]
   ·left
    rw [Nat.mod_eq_of_lt (by omega)]
  ·have hV1 := Q5o (T := k + N) (by omega) hV
   rcases h₄ N w (3 * w) u d r hinj hnadj hwR4 hV1 with hk | hvs
   ·exact hK' hk
   ·exact Ql n w hw0 u d r (hN w u d r hinj hvs)
  ·exact hK' (h₁ w (3 * w) u d r hinj hnadj hwR1 (Q53 (by omega) hNC))
  ·exact hK' (h₂ w (3 * w) u d r hinj hnadj hwR2 (Q4i (by omega) hTNC))
  ·exact hK' (h₃ w (3 * w) u d r hinj hnadj hwR3 (Q5p (by omega) hZ))
theorem Q1y : ∀ n : ℕ, ∃ w t : ℕ, 0 < t ∧ GridColorable n w t := by
 intro n
 obtain ⟨w, t, ht, h⟩ := Q4b n
 exact ⟨w, t, ht, fun u d r hinj => h u d r hinj⟩
theorem main_proved : ∀ n : ℕ, ∃ N : ℕ, ∀ C : Configuration n,
  ((C.WellFormed ∧ N < C.crossings) → Solvable C) :=
 Q20 Q1y
end OMA.S_mo_237695
theorem OMA.solution : type_of% @OMA.S_mo_237695.main := by
  intro n
  exact OMA.S_mo_237695.main_proved n
