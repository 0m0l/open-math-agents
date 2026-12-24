import OMAStatements.S_mo_104833
import Mathlib

namespace OMA.S_mo_104833.Helper

private instance pathDec (k : Nat) (i j : Fin k) : Decidable ((pathGraph k).adj i j) :=
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private instance cycleDec (k : Nat) (i j : Fin k) : Decidable ((cycleGraph k).adj i j) :=
  inferInstanceAs (Decidable (3 ≤ k ∧
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k))))

private instance antiDec (k : Nat) (i j : Fin k) : Decidable ((antiholeGraph k).adj i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (cycleGraph k).adj i j))

private lemma antiAdj {k : Nat} (i j : Fin k) :
    (antiholeGraph k).adj i j ↔ i.val ≠ j.val ∧ ¬ (cycleGraph k).adj i j := by
  change (i ≠ j ∧ ¬ (cycleGraph k).adj i j) ↔ _
  simp only [ne_eq, Fin.ext_iff]

private lemma inducedRefl {n : Nat} (G : SimpleGraph n) : HasInduced G G :=
  ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩

private lemma inducedTrans {n m k : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    {K : SimpleGraph k} (h : HasInduced G H) (h' : HasInduced H K) : HasInduced G K := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, he'⟩ := h'
  exact ⟨f ∘ g, fun _ _ h => hg _ _ (hf _ _ h), fun i j => (he _ _).trans (he' i j)⟩

private lemma inducedCompl {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (h : HasInduced G H) : HasInduced (complGraph G) (complGraph H) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun i j => ?_⟩
  change (f i ≠ f j ∧ ¬ G.adj (f i) (f j)) ↔ (i ≠ j ∧ ¬ H.adj i j)
  rw [he]
  exact and_congr (not_congr ⟨hf i j, congrArg f⟩) Iff.rfl

private lemma inducedOfCompl {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (h : HasInduced (complGraph G) (complGraph H)) : HasInduced G H := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp [G.loopless, H.loopless]
  · have hh := he i j
    change (f i ≠ f j ∧ ¬ G.adj (f i) (f j)) ↔ (i ≠ j ∧ ¬ H.adj i j) at hh
    have hne : f i ≠ f j := fun h => hij (hf _ _ h)
    tauto

private lemma tooSmall {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m)
    (hlt : n < m) : ¬ HasInduced G H := by
  rintro ⟨f, hf, _⟩
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at h
  omega

private lemma initialPath {m k : Nat} (hm : m < k) (hk : 3 ≤ k) :
    HasInduced (cycleGraph k) (pathGraph m) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j e => Fin.ext (congrArg (fun x : Fin k => x.val) e),
    fun i j => ?_⟩
  simp only [cycleGraph, pathGraph]
  omega

private lemma fiveCompl : HasInduced (cycleGraph 5) (antiholeGraph 5) := by
  let f : Fin 5 → Fin 5 := fun i => ⟨(2 * i.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hi : ∀ i j, f i = f j → i = j := by dsimp only [f]; decide
  have he : ∀ i j, (cycleGraph 5).adj (f i) (f j) ↔ (antiholeGraph 5).adj i j := by
    dsimp only [f]; decide
  exact ⟨f, hi, he⟩

private lemma complFive : HasInduced (antiholeGraph 5) (cycleGraph 5) := by
  let f : Fin 5 → Fin 5 := fun i => ⟨(2 * i.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hi : ∀ i j, f i = f j → i = j := by dsimp only [f]; decide
  have he : ∀ i j, (antiholeGraph 5).adj (f i) (f j) ↔ (cycleGraph 5).adj i j := by
    dsimp only [f]; decide
  exact ⟨f, hi, he⟩

private lemma characterization {n : Nat} (G : SimpleGraph n) :
    IsMO104833 G ↔
      ¬ HasInduced G (pathGraph 6) ∧
      ¬ HasInduced G (cycleGraph 5) ∧
      (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k)) := by
  constructor
  · rintro ⟨hb, h6, he, hp⟩
    refine ⟨hp, (hb 5 (by omega) (by decide)).1, ?_⟩
    intro k hk
    by_cases h : k = 6
    · subst k
      exact h6
    · by_cases ho : k % 2 = 1
      · exact (hb k (by omega) ho).2
      · exact (he k (by omega) (by omega)).2
  · rintro ⟨hp, h5, ha⟩
    refine ⟨?_, ha 6 (by omega), ?_, hp⟩
    · intro k hk ho
      by_cases h : k = 5
      · subst k
        exact ⟨h5, fun e => h5 (inducedTrans e complFive)⟩
      · exact ⟨fun e => hp (inducedTrans e (initialPath (by omega) (by omega))),
          ha k (by omega)⟩
    · intro k hk _
      exact ⟨fun e => hp (inducedTrans e (initialPath (by omega) (by omega))),
        ha k (by omega)⟩

private lemma hereditary {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m)
    (hg : IsMO104833 G) (e : HasInduced G H) : IsMO104833 H := by
  rw [characterization] at hg ⊢
  exact ⟨fun h => hg.1 (inducedTrans e h), fun h => hg.2.1 (inducedTrans e h),
    fun k hk h => hg.2.2 k hk (inducedTrans e h)⟩

private def Connected {k : Nat} (K : SimpleGraph k) (root : Fin k) : Prop :=
  ∀ p : Fin k → Prop, (∀ i j, K.adj i j → (p i ↔ p j)) → ∀ i, p i ↔ p root

private lemma chainConnected {k : Nat} {K : SimpleGraph k} (hk : 0 < k)
    (h : ∀ t (ht : t + 1 < k), K.adj ⟨t, by omega⟩ ⟨t + 1, ht⟩) :
    Connected K ⟨0, hk⟩ := by
  intro p hp
  suffices hh : ∀ t (ht : t < k), p ⟨t, ht⟩ ↔ p ⟨0, hk⟩ from fun i => hh i.val i.isLt
  intro t
  induction t with
  | zero => intro ht; rfl
  | succ t ih =>
    intro ht
    exact (hp _ _ (h t ht)).symm.trans (ih (by omega))

private lemma antiConnected {k : Nat} (hk : 6 ≤ k) :
    Connected (antiholeGraph k) ⟨0, by omega⟩ := by
  intro p hp i
  by_cases hi : i.val = 0
  · have e : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [e]
  · by_cases hn : i.val ≠ 1 ∧ i.val + 1 ≠ k
    · apply (hp _ _ ?_).symm
      simp only [antiAdj, cycleGraph]
      omega
    · have h03 : (antiholeGraph k).adj ⟨0, by omega⟩ ⟨3, by omega⟩ := by
        simp only [antiAdj, cycleGraph]
        omega
      have h3i : (antiholeGraph k).adj ⟨3, by omega⟩ i := by
        simp only [antiAdj, cycleGraph]
        omega
      exact (hp _ _ h3i).symm.trans (hp _ _ h03).symm

private lemma inducedUnion {n m k : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    {K : SimpleGraph k} {root : Fin k} (hc : Connected K root)
    (e : HasInduced (disjointUnion G H) K) : HasInduced G K ∨ HasInduced H K := by
  obtain ⟨f, hf, he⟩ := e
  have side := hc (fun i => (f i).val < n) (by
    intro i j h
    have ha := (he i j).mpr h
    rcases ha with ⟨hi, hj, _⟩ | ⟨hi, hj, _⟩ <;> omega)
  by_cases hr : (f root).val < n
  · left
    have hl i := (side i).mpr hr
    refine ⟨fun i => ⟨(f i).val, hl i⟩,
      fun i j e => hf i j (Fin.ext (congrArg (fun x : Fin n => x.val) e)),
      fun i j => ?_⟩
    rw [← he i j]
    change _ ↔ (∃ (hi : (f i).val < n) (hj : (f j).val < n),
        G.adj ⟨(f i).val, hi⟩ ⟨(f j).val, hj⟩) ∨ _
    constructor
    · exact fun h => Or.inl ⟨hl i, hl j, h⟩
    · rintro (⟨_, _, h⟩ | ⟨hi, _, _⟩)
      · exact h
      · exact (Nat.not_lt_of_ge hi (hl i)).elim
  · right
    have hl (i : Fin k) : n ≤ (f i).val := Nat.le_of_not_gt fun h => hr ((side i).mp h)
    let g (i : Fin k) : Fin m := ⟨(f i).val - n, by have := (f i).isLt; omega⟩
    refine ⟨g, fun i j e => hf i j (Fin.ext ?_), fun i j => ?_⟩
    · have hh := congrArg Fin.val e
      change (f i).val - n = (f j).val - n at hh
      have hi := hl i
      have hj := hl j
      omega
    · rw [← he i j]
      constructor
      · exact fun h => Or.inr ⟨hl i, hl j, h⟩
      · rintro (⟨hi, _, _⟩ | ⟨_, _, h⟩)
        · exact (Nat.not_lt_of_ge (hl i) hi).elim
        · exact h

private lemma unionClosed {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m)
    (hg : IsMO104833 G) (hh : IsMO104833 H) : IsMO104833 (disjointUnion G H) := by
  rw [characterization] at hg hh ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have hc : Connected (pathGraph 6) 0 :=
      chainConnected (by omega) (fun _ _ => Or.inl rfl)
    exact (inducedUnion hc e).elim hg.1 hh.1
  · intro e
    have hc : Connected (cycleGraph 5) 0 :=
      chainConnected (by omega) (fun _ _ => ⟨by omega, Or.inl rfl⟩)
    exact (inducedUnion hc e).elim hg.2.1 hh.2.1
  · intro k hk e
    exact (inducedUnion (antiConnected hk) e).elim (hg.2.2 k hk) (hh.2.2 k hk)

private lemma twoNeighbors {k : Nat} (hk : 3 ≤ k) (i : Fin k) :
    ∃ a b : Fin k, a ≠ b ∧ (cycleGraph k).adj i a ∧ (cycleGraph k).adj i b := by
  let a : Fin k := ⟨if i.val + 1 < k then i.val + 1 else 0, by split <;> omega⟩
  let b : Fin k := ⟨if i.val = 0 then k - 1 else i.val - 1, by split <;> omega⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · simp only [ne_eq, Fin.ext_iff, a, b]
    split <;> split <;> omega
  · simp only [cycleGraph, a]
    split <;> omega
  · simp only [cycleGraph, b]
    split <;> omega

private def NoUniversal {k : Nat} (K : SimpleGraph k) : Prop :=
  ∀ i, ∃ j, i ≠ j ∧ ¬ K.adj i j

private lemma pathNoUniversal : NoUniversal (pathGraph 6) := by
  unfold NoUniversal
  decide

private lemma fiveNoUniversal : NoUniversal (cycleGraph 5) := by
  unfold NoUniversal
  decide

private lemma antiNoUniversal {k : Nat} (hk : 6 ≤ k) : NoUniversal (antiholeGraph k) := by
  intro i
  obtain ⟨j, _, _, h, _⟩ := twoNeighbors (by omega) i
  have hne : i ≠ j := by
    rintro rfl
    exact (cycleGraph k).loopless i h
  exact ⟨j, hne, fun ha => ha.2 h⟩

private lemma avoidsLast {n k : Nat} {G : SimpleGraph (n + 1)} {K : SimpleGraph k}
    (hub : ∀ u v, u.val = n → v.val < n → G.adj u v) (hn : NoUniversal K)
    {f : Fin k → Fin (n + 1)} (hf : Function.Injective f)
    (he : ∀ i j, G.adj (f i) (f j) ↔ K.adj i j) (i : Fin k) : (f i).val < n := by
  by_contra! hi
  obtain ⟨j, hij, hj⟩ := hn i
  have hne : (f i).val ≠ (f j).val := fun e => hij (hf (Fin.ext e))
  have hi' := (f i).isLt
  have hj' := (f j).isLt
  exact hj ((he i j).mp (hub _ _ (by omega) (by omega)))

private lemma inducedApex {n k : Nat} {G : SimpleGraph n} {K : SimpleGraph k}
    (hn : NoUniversal K) (e : HasInduced (addUniversal G) K) : HasInduced G K := by
  obtain ⟨f, hf, he⟩ := e
  have hl := avoidsLast (G := addUniversal G) (fun _ _ hi hj => Or.inr (Or.inl ⟨hi, hj⟩)) hn hf he
  refine ⟨fun i => ⟨(f i).val, hl i⟩,
    fun i j e => hf i j (Fin.ext (congrArg (fun x : Fin n => x.val) e)),
    fun i j => ?_⟩
  rw [← he i j]
  constructor
  · exact fun h => Or.inl ⟨hl i, hl j, h⟩
  · rintro (⟨_, _, h⟩ | ⟨hi, _⟩ | ⟨hj, _⟩)
    · exact h
    · exact ((Nat.ne_of_lt (hl i)) hi).elim
    · exact ((Nat.ne_of_lt (hl j)) hj).elim

private lemma apexClosed {n : Nat} (G : SimpleGraph n) (hg : IsMO104833 G) :
    IsMO104833 (addUniversal G) := by
  rw [characterization] at hg ⊢
  exact ⟨fun e => hg.1 (inducedApex pathNoUniversal e),
    fun e => hg.2.1 (inducedApex fiveNoUniversal e),
    fun k hk e => hg.2.2 k hk (inducedApex (antiNoUniversal hk) e)⟩

private lemma noFriendship {m k : Nat} {K : SimpleGraph k} (hn : NoUniversal K)
    (a b c : Fin k) (hbc : b ≠ c) (hab : K.adj a b) (hac : K.adj a c) :
    ¬ HasInduced (friendshipGraph m) K := by
  rintro ⟨f, hf, he⟩
  have hl := avoidsLast (G := friendshipGraph m) (fun _ _ hi hj => Or.inl ⟨hi, hj⟩) hn hf he
  have ha := hl a
  have hb := hl b
  have hc := hl c
  have e₁ := (he a b).mpr hab
  have e₂ := (he a c).mpr hac
  simp only [friendshipGraph] at e₁ e₂
  exact hbc (hf b c (Fin.ext (by omega)))

private lemma friendship (m : Nat) : IsMO104833 (friendshipGraph m) := by
  rw [characterization]
  refine ⟨noFriendship pathNoUniversal 1 0 2 (by decide) (by decide) (by decide),
    noFriendship fiveNoUniversal 1 0 2 (by decide) (by decide) (by decide), ?_⟩
  intro k hk
  apply noFriendship (antiNoUniversal hk) ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
  · intro e
    have h := congrArg Fin.val e
    change 2 = 3 at h
    omega
  · simp only [antiAdj, cycleGraph]
    omega
  · simp only [antiAdj, cycleGraph]
    omega

private lemma compPathFour : HasInduced (complGraph (pathGraph 4)) (pathGraph 4) := by
  let f (i : Fin 4) : Fin 4 := if i.val = 0 then 2 else if i.val = 1 then 0
    else if i.val = 2 then 3 else 1
  have hi : ∀ i j, f i = f j → i = j := by dsimp only [f]; decide
  have he : ∀ i j, (f i ≠ f j ∧ ¬ (pathGraph 4).adj (f i) (f j)) ↔
      (pathGraph 4).adj i j := by dsimp only [f]; decide
  exact ⟨f, hi, he⟩

private lemma cograph {n : Nat} (G : SimpleGraph n) (h : ¬ HasInduced G (pathGraph 4)) :
    IsMO104833 G := by
  rw [characterization]
  have hp : HasInduced (pathGraph 6) (pathGraph 4) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ e => Fin.ext (congrArg (fun x : Fin 6 => x.val) e),
      fun _ _ => Iff.rfl⟩
  exact ⟨fun e => h (inducedTrans e hp),
    fun e => h (inducedTrans e (initialPath (by omega) (by omega))),
    fun k hk e => h (inducedTrans e (inducedTrans
      (inducedCompl (initialPath (by omega) (by omega))) compPathFour))⟩

private lemma splitInduced {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (hs : IsSplit G) (e : HasInduced G H) : IsSplit H := by
  obtain ⟨p, hc, hi⟩ := hs
  obtain ⟨f, hf, he⟩ := e
  exact ⟨p ∘ f, fun i j hn hp hq => (he i j).mp (hc _ _ (fun h => hn (hf _ _ h)) hp hq),
    fun i j hp hq h => hi _ _ hp hq ((he i j).mpr h)⟩

private lemma splitOfCompl {n : Nat} {G : SimpleGraph n} (hs : IsSplit (complGraph G)) :
    IsSplit G := by
  obtain ⟨p, hc, hi⟩ := hs
  refine ⟨fun i => ¬ p i, ?_, ?_⟩
  · intro i j hn hp hq
    by_contra h
    exact hi i j hp hq ⟨hn, h⟩
  · intro i j hp hq h
    have hn : i ≠ j := by
      rintro rfl
      exact G.loopless i h
    exact (hc i j hn (Classical.not_not.mp hp) (Classical.not_not.mp hq)).2 h

private lemma splitEdge {n : Nat} {G : SimpleGraph n} {p : Fin n → Prop}
    (hi : ∀ i j, ¬ p i → ¬ p j → ¬ G.adj i j)
    {i j : Fin n} (h : G.adj i j) : p i ∨ p j := by
  by_contra! hh
  exact hi i j hh.1 hh.2 h

private lemma splitNonedge {n : Nat} {G : SimpleGraph n} {p : Fin n → Prop}
    (hc : ∀ i j, i ≠ j → p i → p j → G.adj i j)
    {i j : Fin n} (hn : i ≠ j) (h : ¬ G.adj i j) : ¬ (p i ∧ p j) :=
  fun hp => h (hc i j hn hp.1 hp.2)

private lemma noSplitTwoEdges {n : Nat} {G : SimpleGraph n} (a b c d : Fin n)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (eab : G.adj a b) (ecd : G.adj c d)
    (nac : ¬ G.adj a c) (nad : ¬ G.adj a d) (nbc : ¬ G.adj b c) (nbd : ¬ G.adj b d) :
    ¬ IsSplit G := by
  rintro ⟨p, hc, hi⟩
  have he₁ := splitEdge hi eab
  have he₂ := splitEdge hi ecd
  have hn₁ := splitNonedge hc hac nac
  have hn₂ := splitNonedge hc had nad
  have hn₃ := splitNonedge hc hbc nbc
  have hn₄ := splitNonedge hc hbd nbd
  tauto

private lemma fiveNotSplit : ¬ IsSplit (cycleGraph 5) := by
  rintro ⟨p, hc, hi⟩
  have he₁ := splitEdge hi (i := 0) (j := 1) (by decide)
  have he₂ := splitEdge hi (i := 2) (j := 3) (by decide)
  have he₃ := splitEdge hi (i := 3) (j := 4) (by decide)
  have hn₁ := splitNonedge hc (i := 0) (j := 2) (by decide) (by decide)
  have hn₂ := splitNonedge hc (i := 0) (j := 3) (by decide) (by decide)
  have hn₃ := splitNonedge hc (i := 1) (j := 3) (by decide) (by decide)
  have hn₄ := splitNonedge hc (i := 1) (j := 4) (by decide) (by decide)
  tauto

private lemma splitMem {n : Nat} (G : SimpleGraph n) (hs : IsSplit G) : IsMO104833 G := by
  rw [characterization]
  refine ⟨?_, fun e => fiveNotSplit (splitInduced hs e), ?_⟩
  · intro e
    exact noSplitTwoEdges (G := pathGraph 6) 0 1 4 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (splitInduced hs e)
  · intro k hk e
    have h := splitOfCompl (G := cycleGraph k) (splitInduced hs e)
    refine noSplitTwoEdges (G := cycleGraph k) ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨3, by omega⟩ ⟨4, by omega⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals first
      | exact ⟨by omega, Or.inl rfl⟩
      | solve
        | simp only [ne_eq, Fin.ext_iff, cycleGraph] <;> omega
      | trace_state

private lemma cycleDegree {k : Nat} {u a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (cycleGraph k).adj u a) (hb : (cycleGraph k).adj u b)
    (hc : (cycleGraph k).adj u c) : False := by
  simp only [ne_eq, Fin.ext_iff] at hab hac hbc
  simp only [cycleGraph] at ha hb hc
  omega

private lemma smallerCycle {m n : Nat} (hm : 3 ≤ m) (hmn : m < n) :
    ¬ HasInduced (cycleGraph n) (cycleGraph m) := by
  rintro ⟨f, hf, he⟩
  have closed (i : Fin m) (v : Fin n) (h : (cycleGraph n).adj (f i) v) :
      ∃ j, f j = v := by
    obtain ⟨a, b, hab, ha, hb⟩ := twoNeighbors hm i
    by_cases h₁ : f a = v
    · exact ⟨a, h₁⟩
    by_cases h₂ : f b = v
    · exact ⟨b, h₂⟩
    have hinj : f a ≠ f b := fun e => hab (hf a b e)
    exact (cycleDegree hinj h₁ h₂ ((he i a).mpr ha) ((he i b).mpr hb) h).elim
  have hconn : Connected (cycleGraph n) ⟨0, by omega⟩ :=
    chainConnected (by omega) (fun _ _ => ⟨by omega, Or.inl rfl⟩)
  have same := hconn (fun v => ∃ j, f j = v) (by
    intro i j hij
    constructor
    · rintro ⟨a, rfl⟩
      exact closed a j hij
    · rintro ⟨a, rfl⟩
      exact closed a i ((cycleGraph n).symm _ _ hij))
  let a : Fin m := ⟨0, by omega⟩
  have atZero := (same (f a)).mp ⟨a, rfl⟩
  have hcard := Fintype.card_le_of_surjective f (fun v => (same v).mpr atZero)
  simp only [Fintype.card_fin] at hcard
  omega

private def TwoColorable {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ p : Fin n → Prop, ∀ i j, G.adj i j → (p i ↔ ¬ p j)

private lemma pathTwoColor : TwoColorable (pathGraph 6) := by
  refine ⟨fun i => i.val % 2 = 0, fun i j h => ?_⟩
  simp only [pathGraph] at h
  omega

private lemma sixTwoColor : TwoColorable (cycleGraph 6) := by
  refine ⟨fun i => i.val % 2 = 0, fun i j h => ?_⟩
  simp only [cycleGraph] at h
  omega

private lemma coloredNoFive {n : Nat} {G : SimpleGraph n} (hc : TwoColorable G) :
    ¬ HasInduced G (cycleGraph 5) := by
  obtain ⟨p, hp⟩ := hc
  rintro ⟨f, _, he⟩
  have h01 := hp _ _ ((he 0 1).mpr (by decide))
  have h12 := hp _ _ ((he 1 2).mpr (by decide))
  have h23 := hp _ _ ((he 2 3).mpr (by decide))
  have h34 := hp _ _ ((he 3 4).mpr (by decide))
  have h40 := hp _ _ ((he 4 0).mpr (by decide))
  tauto

private lemma coloredNoAntiSix {n : Nat} {G : SimpleGraph n} (hc : TwoColorable G) :
    ¬ HasInduced G (antiholeGraph 6) := by
  obtain ⟨p, hp⟩ := hc
  rintro ⟨f, _, he⟩
  have h02 := hp _ _ ((he 0 2).mpr (by decide))
  have h24 := hp _ _ ((he 2 4).mpr (by decide))
  have h40 := hp _ _ ((he 4 0).mpr (by decide))
  tauto

private lemma fourMem : IsMO104833 (cycleGraph 4) := by
  rw [characterization]
  exact ⟨tooSmall _ _ (by omega), tooSmall _ _ (by omega), fun k hk => tooSmall _ _ (by omega)⟩

private lemma sixMem : IsMO104833 (cycleGraph 6) := by
  rw [characterization]
  refine ⟨?_, coloredNoFive sixTwoColor, ?_⟩
  · rintro ⟨f, hf, he⟩
    have hs : Function.Surjective f := Finite.injective_iff_surjective.mp hf
    obtain ⟨a, b, hab, ha, hb⟩ := twoNeighbors (by omega) (f 0)
    obtain ⟨i, rfl⟩ := hs a
    obtain ⟨j, rfl⟩ := hs b
    have endpoint : ∀ t : Fin 6, (pathGraph 6).adj 0 t → t = 1 := by decide
    exact hab (congrArg f ((endpoint _ ((he 0 i).mp ha)).trans
      (endpoint _ ((he 0 j).mp hb)).symm))
  · intro k hk
    by_cases h : k = 6
    · subst k
      exact coloredNoAntiSix sixTwoColor
    · exact tooSmall _ _ (by omega)

private lemma pathSeparation :
    IsBerge (pathGraph 6) ∧ (∀ k, k ≥ 5 → ¬ HasInduced (pathGraph 6) (antiholeGraph k)) ∧
      ¬ IsMO104833 (pathGraph 6) := by
  have h5 := coloredNoFive pathTwoColor
  have ha : ∀ k, k ≥ 5 → ¬ HasInduced (pathGraph 6) (antiholeGraph k) := by
    intro k hk
    by_cases h : k = 5
    · subst k
      exact fun e => h5 (inducedTrans e complFive)
    · by_cases h' : k = 6
      · subst k
        exact coloredNoAntiSix pathTwoColor
      · exact tooSmall _ _ (by omega)
  refine ⟨?_, ha, fun h => h.2.2.2 (inducedRefl _)⟩
  intro k hk ho
  refine ⟨?_, ha k hk⟩
  by_cases h : k = 5
  · subst k
    exact h5
  · exact tooSmall _ _ (by omega)

private lemma fiveSeparation :
    ¬ HasInduced (cycleGraph 5) (pathGraph 6) ∧
    (∀ k, k ≥ 6 → ¬ HasInduced (cycleGraph 5) (antiholeGraph k)) ∧
    ¬ IsMO104833 (cycleGraph 5) :=
  ⟨tooSmall _ _ (by omega), fun k hk => tooSmall _ _ (by omega),
    fun h => (h.1 5 (by omega) (by decide)).1 (inducedRefl _)⟩

private lemma antiNoThreeNonedges {n m : Nat} {K : SimpleGraph m} (u a b c : Fin m)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ¬ K.adj u a) (hb : ¬ K.adj u b) (hc : ¬ K.adj u c) :
    ¬ HasInduced (antiholeGraph n) K := by
  rintro ⟨f, hf, he⟩
  have edge (v : Fin m) (hn : u ≠ v) (hv : ¬ K.adj u v) :
      (cycleGraph n).adj (f u) (f v) := by
    by_contra h
    exact hv ((he u v).mp ⟨fun e => hn (hf u v e), h⟩)
  exact cycleDegree (fun e => hab (hf a b e)) (fun e => hac (hf a c e))
    (fun e => hbc (hf b c e)) (edge a hua ha) (edge b hub hb) (edge c huc hc)

private lemma antiNoPath (n : Nat) : ¬ HasInduced (antiholeGraph n) (pathGraph 6) :=
  antiNoThreeNonedges (K := pathGraph 6) 0 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma antiBerge {n : Nat} (hn : n = 6 ∨ n = 8) : IsBerge (antiholeGraph n) := by
  intro k hk ho
  by_cases h5 : k = 5
  · subst k
    have ha : ¬ HasInduced (antiholeGraph n) (antiholeGraph 5) :=
      fun e => smallerCycle (by omega) (by omega) (inducedOfCompl e)
    exact ⟨fun e => ha (inducedTrans e fiveCompl), ha⟩
  · by_cases h7 : n = 8 ∧ k = 7
    · obtain ⟨rfl, rfl⟩ := h7
      exact ⟨antiNoThreeNonedges (K := cycleGraph 7) 0 2 3 4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        fun e => smallerCycle (by omega) (by omega) (inducedOfCompl e)⟩
    · exact ⟨tooSmall _ _ (by omega), tooSmall _ _ (by omega)⟩

private lemma sixSeparation :
    IsBerge (antiholeGraph 6) ∧ ¬ HasInduced (antiholeGraph 6) (pathGraph 6) ∧
      ¬ IsMO104833 (antiholeGraph 6) :=
  ⟨antiBerge (Or.inl rfl), antiNoPath 6, fun h => h.2.1 (inducedRefl _)⟩

private lemma eightSeparation :
    IsBerge (antiholeGraph 8) ∧ ¬ HasInduced (antiholeGraph 8) (pathGraph 6) ∧
    ¬ HasInduced (antiholeGraph 8) (antiholeGraph 6) ∧ ¬ IsMO104833 (antiholeGraph 8) :=
  ⟨antiBerge (Or.inr rfl), antiNoPath 8,
    fun e => smallerCycle (by omega) (by omega) (inducedOfCompl e),
    fun h => (h.2.2.1 8 (by omega) (by decide)).2 (inducedRefl _)⟩

end OMA.S_mo_104833.Helper

open OMA.S_mo_104833.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_104833.main := by
  exact ⟨characterization, hereditary, unionClosed, apexClosed, friendship, cograph, splitMem,
    ⟨fourMem, sixMem⟩, pathSeparation, fiveSeparation, sixSeparation, eightSeparation⟩
