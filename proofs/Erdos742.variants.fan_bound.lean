import FormalConjectures.ErdosProblems.«742»

/-!
# Proof of the Murty--Simon conjecture (`Erdos742.variants.fan_bound`)

Formalizes the proof of the `⌊n^2 / 4⌋` edge bound for every diameter-2-critical graph
from Sanjana Das and Jacob Fox, *A proof of the Murty--Simon conjecture on diameter-2-critical
graphs* (arXiv:2610.39032, 2026), Section 2.

Credit: @skhakim.
-/

namespace OMA.MurtySimon

open SimpleGraph Finset
open scoped Classical

section Basic

variable {V : Type*}

private lemma q86 (G : SimpleGraph V) : G.diam = 2 ↔ G.ediam = 2 := by
  rw [SimpleGraph.diam, ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)]
  rfl

/-- A non-edge `f` is critical if it has a unique common neighbor. -/
private def q15 (G : SimpleGraph V) (f : Sym2 V) : Prop :=
  ¬ f.IsDiag ∧ f ∉ G.edgeSet ∧ ∃! u : V, ∀ w ∈ f, G.Adj u w

private lemma q18 (G : SimpleGraph V) (x y : V) :
    q15 G s(x, y) ↔ x ≠ y ∧ ¬ G.Adj x y ∧ ∃! u : V, G.Adj u x ∧ G.Adj u y := by
  simp only [q15, Sym2.mk_isDiag_iff, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]

/-- Edge `e` lies on the critical 2-path of critical non-edge `f`. -/
private def q22 (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ q15 G f ∧
    ∃ x y u : V, f = s(x, y) ∧ G.Adj u x ∧ G.Adj u y ∧ (e = s(u, x) ∨ e = s(u, y))

private lemma q21 (G : SimpleGraph V) {f : Sym2 V} (hf : q15 G f) :
    ∃ x y u : V, f = s(x, y) ∧ x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj u x ∧ G.Adj u y ∧
      (∀ w : V, G.Adj w x → G.Adj w y → w = u) ∧
      ∀ e : Sym2 V, q22 G e f ↔ e = s(u, x) ∨ e = s(u, y) := by
  induction f using Sym2.ind with
  | _ x y =>
    obtain ⟨hxy, hna, u, ⟨hux, huy⟩, q49⟩ := (q18 G x y).mp hf
    refine ⟨x, y, u, rfl, hxy, hna, hux, huy, fun w hwx hwy => q49 w ⟨hwx, hwy⟩, fun e => ?_⟩
    constructor
    · rintro ⟨_, _, x', y', u', q164, hu'x, hu'y, hor⟩
      rw [Sym2.eq_iff] at q164
      rcases q164 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : u' = u := q49 u' ⟨hu'x, hu'y⟩
        subst this; exact hor
      · have : u' = u := q49 u' ⟨hu'y, hu'x⟩
        subst this; exact hor.symm
    · rintro (rfl | rfl)
      · exact ⟨hux, hf, x, y, u, rfl, hux, huy, Or.inl rfl⟩
      · exact ⟨huy, hf, x, y, u, rfl, hux, huy, Or.inr rfl⟩

end Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Lemma 2.1 (Das--Fox): every edge in a triangle lies on a critical 2-path. -/
private lemma q42 (G : SimpleGraph V) (hG : Erdos742.IsDiameter2Critical G)
    {v x y : V} (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y) :
    (∃ z : V, q15 G s(x, z) ∧ G.Adj y x ∧ G.Adj y z) ∨
    (∃ z : V, q15 G s(y, z) ∧ G.Adj x y ∧ G.Adj x z) := by
  let D := G.deleteEdges {s(x, y)}
  have less := SimpleGraph.ediam_anti (G.deleteEdges_le {s(x, y)})
  have base := (q86 G).mp hG.1
  change G.ediam ≤ D.ediam at less
  rw [base] at less
  have large : ¬ D.ediam ≤ 2 := by
    intro h
    exact hG.2 _ xy ((q86 D).mpr (le_antisymm h less))
  rw [SimpleGraph.ediam_le_iff] at large
  push Not at large
  obtain ⟨a, b, far⟩ := large
  obtain ⟨ne, non, empty⟩ := D.two_lt_edist_iff.mp far
  have good (p q : V) : D.Adj p q ↔ G.Adj p q ∧ ¬ ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) := by
    change (G.deleteEdges {s(x, y)}).Adj p q ↔ _
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have bad (t : V) (ha : D.Adj a t) (hb : D.Adj b t) : False := by
    have h := D.mem_commonNeighbors.mpr ⟨ha, hb⟩
    rw [empty] at h
    exact h
  have d1 : D.Adj x v := (good x v).mpr ⟨vx.symm, by
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact vy.ne h2
    · exact xy.ne h1⟩
  have d2 : D.Adj y v := (good y v).mpr ⟨vy.symm, by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact xy.ne h1.symm
    · exact vx.ne h2⟩
  have uncut (p q : V) (h : G.Adj p q) (no : ¬ D.Adj p q) :
      (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
    by_contra miss
    exact no ((good _ _).mpr ⟨h, miss⟩)
  have ab : ¬ G.Adj a b := by
    intro e
    rcases uncut a b e non with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bad v d1 d2
    · exact bad v d2 d1
  have common : (G.commonNeighbors a b).Nonempty := by
    by_contra! e
    have gt := G.two_lt_edist_iff.mpr ⟨ne, ab, e⟩
    have le : G.edist a b ≤ 2 := G.edist_le_ediam.trans_eq base
    exact (not_lt_of_ge le) gt
  obtain ⟨t, ht⟩ := common
  obtain ⟨at', bt'⟩ := G.mem_commonNeighbors.mp ht
  have broken (q : V) (qa : G.Adj a q) (qb : G.Adj b q) :
      ((a = x ∧ q = y) ∨ (a = y ∧ q = x)) ∨ ((b = x ∧ q = y) ∨ (b = y ∧ q = x)) := by
    by_cases left : (a = x ∧ q = y) ∨ (a = y ∧ q = x)
    · exact Or.inl left
    · right
      by_contra right
      exact bad q ((good _ _).mpr ⟨qa, left⟩) ((good _ _).mpr ⟨qb, right⟩)
  have na : ¬ G.Adj b a := fun h => ab h.symm
  rcases broken t at' bt' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · left
    refine ⟨b, (q18 G a b).mpr ⟨ne, ab, t, ⟨xy.symm, bt'.symm⟩, ?_⟩, xy.symm, bt'.symm⟩
    intro w ⟨hwx, hwb⟩
    rcases broken w hwx.symm hwb.symm with (⟨_, rfl⟩ | ⟨hxy, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · rfl
    · exact (xy.ne hxy).elim
    · exact (ne rfl).elim
    · exact (ab xy).elim
  · right
    refine ⟨b, (q18 G a b).mpr ⟨ne, ab, t, ⟨xy, bt'.symm⟩, ?_⟩, xy, bt'.symm⟩
    intro w ⟨hwy, hwb⟩
    rcases broken w hwy.symm hwb.symm with (⟨hxy, _⟩ | ⟨_, rfl⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact (xy.ne hxy.symm).elim
    · rfl
    · exact (ab xy.symm).elim
    · exact (ne rfl).elim
  · left
    refine ⟨a, (q18 G b a).mpr ⟨ne.symm, na, t, ⟨xy.symm, at'.symm⟩, ?_⟩, xy.symm, at'.symm⟩
    intro w ⟨hwx, hwa⟩
    rcases broken w hwa.symm hwx.symm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨_, rfl⟩ | ⟨hxy, _⟩)
    · exact (ne rfl).elim
    · exact (na xy).elim
    · rfl
    · exact (xy.ne hxy).elim
  · right
    refine ⟨a, (q18 G b a).mpr ⟨ne.symm, na, t, ⟨xy, at'.symm⟩, ?_⟩, xy, at'.symm⟩
    intro w ⟨hwy, hwa⟩
    rcases broken w hwa.symm hwy.symm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨hxy, _⟩ | ⟨_, rfl⟩)
    · exact (na xy.symm).elim
    · exact (ne rfl).elim
    · exact (xy.ne hxy.symm).elim
    · rfl

/-- A matching is a finset of pairwise vertex-disjoint edges of `G`. -/
private def q14 (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

private lemma q41 (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), q14 G M ∧
      ∀ e ∈ G.edgeSet, e ∉ M → ∃ e' ∈ M, ∃ v : V, v ∈ e ∧ v ∈ e' := by
  let S : Finset (Finset (Sym2 V)) := Finset.univ.filter (q14 G)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q14]⟩⟩
  obtain ⟨M, hMS, q78⟩ := Finset.exists_max_image S Finset.card hS
  have hM : q14 G M := (Finset.mem_filter.mp hMS).2
  refine ⟨M, hM, fun e he heM => ?_⟩
  by_contra q31
  push Not at q31
  have q208 : q14 G (insert e M) := by
    refine ⟨?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'M
      · exact he
      · exact hM.1 e' he'M
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      rcases Finset.mem_insert.mp he₁ with rfl | q165 <;>
      rcases Finset.mem_insert.mp he₂ with rfl | q166
      · exact hne rfl
      · exact q31 e₂ q166 v hv₁ hv₂
      · exact q31 e₁ q165 v hv₂ hv₁
      · exact hM.2 e₁ q165 e₂ q166 hne v hv₁ hv₂
  have q32 : insert e M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q208⟩
  have hle := q78 (insert e M) q32
  rw [Finset.card_insert_of_notMem heM] at hle
  omega

private lemma q48 (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : q14 G M) :
    2 * M.card ≤ Fintype.card V := by
  let VM : Finset V := M.biUnion Sym2.toFinset
  have q31 : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  have q167 : VM.card = ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion q31
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    have q168 := hM.1 e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj q168
      have : (s(a, b) : Sym2 V).toFinset = {a, b} := by ext x; simp
      rw [this, Finset.card_pair hab]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at q167
  have hle : VM.card ≤ Fintype.card V := Finset.card_le_univ VM
  omega

/-- Vertices covered by a matching `M`. -/
private def q3 (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ M, v ∈ e)

/-- The q6 of `v` in a matching `M` (or `v` if uncovered). -/
private noncomputable def q6 (M : Finset (Sym2 V)) (v : V) : V :=
  if h : ∃ w : V, s(v, w) ∈ M then h.choose else v

private lemma q23 (M : Finset (Sym2 V)) (v : V) :
    v ∈ q3 M ↔ ∃ w : V, s(v, w) ∈ M := by
  simp only [q3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, heM, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, heM⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨w, hw⟩
    exact ⟨s(v, w), hw, Sym2.mem_mk_left v w⟩

private lemma q11 {M : Finset (Sym2 V)}
    {v : V} (hv : v ∈ q3 M) : s(v, q6 M v) ∈ M := by
  have hex : ∃ w : V, s(v, w) ∈ M := (q23 M v).mp hv
  dsimp only [q6]
  rw [dif_pos hex]
  exact hex.choose_spec

private lemma q44 {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : q14 G M)
    {v : V} (hv : v ∈ q3 M) : G.Adj v (q6 M v) :=
  hM.1 _ (q11 hv)

private lemma q76 {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : q14 G M)
    {v : V} (hv : v ∈ q3 M) : q6 M v ≠ v :=
  (q44 hM hv).ne.symm

private lemma q26 {M : Finset (Sym2 V)}
    {v : V} (hv : v ∈ q3 M) : q6 M v ∈ q3 M :=
  (q23 M _).mpr ⟨v, by rw [Sym2.eq_swap]; exact q11 hv⟩

private lemma q64 {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : q14 G M)
    {v w : V} (h : s(v, w) ∈ M) : q6 M v = w := by
  have hv : v ∈ q3 M := (q23 M v).mpr ⟨w, h⟩
  have h1 := q11 hv
  by_cases heq : s(v, q6 M v) = s(v, w)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact (q76 hM hv h2).elim
  · exact (hM.2 _ h1 _ h heq v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)).elim

private lemma q19 {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : q14 G M)
    {v : V} (hv : v ∈ q3 M) : q6 M (q6 M v) = v :=
  q64 hM (by rw [Sym2.eq_swap]; exact q11 hv)

private lemma q57 {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : q14 G M)
    {u v : V} (hu : u ∈ q3 M) (hv : v ∈ q3 M) (h : q6 M u = q6 M v) :
    u = v := by
  have := congrArg (q6 M) h
  rwa [q19 hM hu, q19 hM hv] at this

/-- Every connected component of a finite graph on `k ≥ 1` vertices has at least `k - 1` edges
(counted as ordered adjacent pairs, at least `2 * (k - 1)`). -/
private lemma q30 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (C : Finset W) (q144 : C.Nonempty)
    (q66 : ∀ u ∈ C, ∀ v ∈ C, H.Reachable u v)
    (q132 : ∀ u ∈ C, ∀ v : W, H.Adj u v → v ∈ C) :
    2 * (C.card - 1) ≤ ∑ u ∈ C, (C.filter (fun v => H.Adj u v)).card := by
  have q169 : ∀ m : ℕ, m ≤ C.card → 1 ≤ m →
      ∃ S : Finset W, S ⊆ C ∧ S.card = m ∧
        2 * (m - 1) ≤ ∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hle _
      cases m with
      | zero =>
        obtain ⟨v₀, hv₀⟩ := q144
        refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
      | succ k =>
        obtain ⟨S, hSC, q102, q93⟩ := ih (by omega) (by omega)
        have q103 : (C \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have q50 : C ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hem
          have := Finset.card_le_card q50
          omega
        have q170 : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u₀, q171⟩ := q170
        obtain ⟨w₀, q172⟩ := q103
        obtain ⟨q209, q173⟩ := Finset.mem_sdiff.mp q172
        obtain ⟨p⟩ := q66 u₀ (hSC q171) w₀ q209
        have q104 : ∃ x ∈ S, ∃ y ∈ C, y ∉ S ∧ H.Adj x y := by
          have q174 : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∉ S →
              ∃ x ∈ S, ∃ y, y ∉ S ∧ H.Adj x y := by
            intro a b q
            induction q with
            | nil => intro ha hna; exact (hna ha).elim
            | @cons a c b hac q' ihq =>
              intro ha hnb
              by_cases hc : c ∈ S
              · exact ihq hc hnb
              · exact ⟨a, ha, c, hc, hac⟩
          obtain ⟨x, hxS, y, q105, hxy⟩ := q174 p q171 q173
          exact ⟨x, hxS, y, q132 x (hSC hxS) y hxy, q105, hxy⟩
        obtain ⟨x, hxS, y, hyC, q105, hxy⟩ := q104
        let S' := insert y S
        refine ⟨S', Finset.insert_subset_iff.mpr ⟨hyC, hSC⟩,
          by rw [Finset.card_insert_of_notMem q105, q102], ?_⟩
        have q148 : ∑ u ∈ S', (S'.filter (fun v => H.Adj u v)).card =
            (S'.filter (fun v => H.Adj y v)).card +
            ∑ u ∈ S, (S'.filter (fun v => H.Adj u v)).card :=
          Finset.sum_insert q105
        have q210 : 1 ≤ (S'.filter (fun v => H.Adj y v)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hxS, hxy.symm⟩⟩
        have q211 : (S.filter (fun v => H.Adj x v)).card + 1 ≤
            (S'.filter (fun v => H.Adj x v)).card := by
          have q50 : insert y (S.filter (fun v => H.Adj x v)) ⊆ S'.filter (fun v => H.Adj x v) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvy | hvS
            · rw [hvy]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self y S, hxy⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hvS).1,
                (Finset.mem_filter.mp hvS).2⟩
          have q212 : y ∉ S.filter (fun v => H.Adj x v) := fun h => q105 (Finset.mem_filter.mp h).1
          have := Finset.card_le_card q50
          rwa [Finset.card_insert_of_notMem q212] at this
        have q98 : ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card ≤
            (S'.filter (fun v => H.Adj u v)).card := fun u _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert y S))
        have q213 : (∑ u ∈ S, (S.filter (fun v => H.Adj u v)).card) + 1 ≤
            ∑ u ∈ S, (S'.filter (fun v => H.Adj u v)).card := by
          rw [← Finset.add_sum_erase _ _ hxS, ← Finset.add_sum_erase _ _ hxS]
          have q175 : ∑ u ∈ S.erase x, (S.filter (fun v => H.Adj u v)).card ≤
              ∑ u ∈ S.erase x, (S'.filter (fun v => H.Adj u v)).card :=
            Finset.sum_le_sum fun u hu => q98 u (Finset.mem_of_mem_erase hu)
          omega
        omega
  obtain ⟨S, hSC, q102, q93⟩ := q169 C.card le_rfl (Finset.card_pos.mpr q144)
  have q214 : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
  rwa [q214] at q93

/- ### Auxiliary bipartite graph `I'` and its components -/

private noncomputable def q20 (G : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e ∈ G.edgeSet)

private noncomputable def q17 (G : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun f => ¬ f.IsDiag ∧ f ∉ G.edgeSet)

private noncomputable def q9 (G : SimpleGraph V) (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  q20 G \ M

private noncomputable def q4 (G : SimpleGraph V) : Finset (Sym2 V) :=
  (q17 G).filter (q15 G)

private noncomputable def q8 (G : SimpleGraph V) : Finset (Sym2 V) :=
  (q17 G).filter (fun f => ¬ q15 G f)

private abbrev q12 (G : SimpleGraph V) (M : Finset (Sym2 V)) :=
  {p : Sym2 V // p ∈ q9 G M ∪ q4 G}

/-- The auxiliary bipartite graph `I'` on `(E \ M) ∪ Fc`. -/
private noncomputable def q1 (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    SimpleGraph (q12 G M) where
  Adj p q :=
    (p.1 ∈ q9 G M ∧ q.1 ∈ q4 G ∧ q22 G p.1 q.1) ∨
    (q.1 ∈ q9 G M ∧ p.1 ∈ q4 G ∧ q22 G q.1 p.1)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun p hp => by
    rcases hp with ⟨_, _, he, hf, _⟩ | ⟨_, _, he, hf, _⟩
    · exact hf.2.1 he
    · exact hf.2.1 he⟩

private noncomputable def q10 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) : Finset (q12 G M) :=
  Finset.univ.filter (fun p => (q1 G M).connectedComponentMk p = c)

private noncomputable def q16 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) : Finset (q12 G M) :=
  (q10 G M c).filter (fun p => p.1 ∈ q9 G M)

private noncomputable def q13 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) : Finset (q12 G M) :=
  (q10 G M c).filter (fun p => p.1 ∈ q4 G)

private noncomputable def q5 (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    Finset (q1 G M).ConnectedComponent :=
  Finset.univ.filter (fun c => (q16 G M c).card = (q13 G M c).card + 1)

private def q7 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) (p : V × V) : Prop :=
  s(p.1, p.2) ∈ q8 G ∧ p.1 ∈ q3 M ∧
    ∃ h : s(q6 M p.1, p.2) ∈ q9 G M ∪ q4 G,
      (q1 G M).connectedComponentMk ⟨s(q6 M p.1, p.2), h⟩ = c

private lemma q24 (G : SimpleGraph V) (M : Finset (Sym2 V)) (p : q12 G M) :
    ¬ (p.1 ∈ q9 G M ∧ p.1 ∈ q4 G) := by
  rintro ⟨h1, h2⟩
  have he : p.1 ∈ G.edgeSet := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
  have hf : p.1 ∉ G.edgeSet := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
  exact hf he

private lemma q29 (G : SimpleGraph V) (M : Finset (Sym2 V)) {p q : q12 G M}
    (h : (q1 G M).Adj p q) :
    (p.1 ∈ q9 G M ∧ q.1 ∈ q4 G) ∨
    (p.1 ∈ q4 G ∧ q.1 ∈ q9 G M) := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩

private lemma q27 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (q : q12 G M) (q51 : q.1 ∈ q4 G) :
    (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card ≤ 2 := by
  have q70 : q15 G q.1 := (Finset.mem_filter.mp q51).2
  obtain ⟨x, y, u, _, _, _, _, _, _, q71⟩ := q21 G q70
  have q50 : (Finset.univ.filter (fun p => (q1 G M).Adj q p)).image Subtype.val ⊆
      {s(u, x), s(u, y)} := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have q60 : (q1 G M).Adj q p := (Finset.mem_filter.mp hp).2
    rcases q60 with ⟨hqE', _, _⟩ | ⟨_, _, hon⟩
    · exact (q24 G M q ⟨hqE', q51⟩).elim
    · simpa using (q71 p.1).mp hon
  calc (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card
      = ((Finset.univ.filter (fun p => (q1 G M).Adj q p)).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ({s(u, x), s(u, y)} : Finset (Sym2 V)).card := Finset.card_le_card q50
    _ ≤ 2 := Finset.card_le_two

private lemma q25 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent)
    {u : q12 G M} (hu : u ∈ q10 G M c) {v : q12 G M}
    (huv : (q1 G M).Adj u v) : v ∈ q10 G M c := by
  simp only [q10, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [← hu]
  exact (ConnectedComponent.eq.mpr huv.reachable).symm

private lemma q69 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) :
    (q10 G M c).card = (q16 G M c).card + (q13 G M c).card := by
  have q31 : Disjoint (q16 G M c) (q13 G M c) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact q24 G M p ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have q38 : q16 G M c ∪ q13 G M c = q10 G M c := by
    ext p
    simp only [q16, q13, Finset.mem_union, Finset.mem_filter]
    have hp := Finset.mem_union.mp p.2
    tauto
  rw [← q38, Finset.card_union_of_disjoint q31]

private lemma q43 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) :
    ∑ p ∈ q16 G M c, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card =
      ∑ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card := by
  have hL : ∀ p ∈ q16 G M c, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card =
      ((q13 G M c).filter (fun q => (q1 G M).Adj p q)).card := by
    intro p hp; congr 1; ext q
    simp only [q13, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro q60
      have hqV := q25 G M c (Finset.mem_filter.mp hp).1 q60
      rcases q29 G M q60 with ⟨_, q51⟩ | ⟨q215, _⟩
      · exact ⟨⟨hqV, q51⟩, q60⟩
      · exact (q24 G M p ⟨(Finset.mem_filter.mp hp).2, q215⟩).elim
    · exact fun h => h.2
  have hR : ∀ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card =
      ((q16 G M c).filter (fun p => (q1 G M).Adj q p)).card := by
    intro q hq; congr 1; ext p
    simp only [q16, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro q60
      have hpV := q25 G M c (Finset.mem_filter.mp hq).1 q60
      rcases q29 G M q60 with ⟨hqE', _⟩ | ⟨_, hpE'⟩
      · exact (q24 G M q ⟨hqE', (Finset.mem_filter.mp hq).2⟩).elim
      · exact ⟨⟨hpV, hpE'⟩, q60⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  simp [adj_comm]

private lemma q35 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) :
    ∑ u ∈ q10 G M c, ((q10 G M c).filter (fun v => (q1 G M).Adj u v)).card =
      2 * ∑ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card := by
  have q31 : Disjoint (q16 G M c) (q13 G M c) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact q24 G M p ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have q38 : q16 G M c ∪ q13 G M c = q10 G M c := by
    ext p; simp only [q16, q13, Finset.mem_union, Finset.mem_filter]
    have hp := Finset.mem_union.mp p.2; tauto
  have q133 : ∀ u ∈ q10 G M c,
      ((q10 G M c).filter (fun v => (q1 G M).Adj u v)).card =
        (Finset.univ.filter (fun v => (q1 G M).Adj u v)).card := by
    intro u hu; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨q25 G M c hu h, h⟩⟩
  rw [Finset.sum_congr rfl q133, ← q38, Finset.sum_union q31, q43]
  ring

/-- Lemma 2.2 (part 1): every component satisfies `|L(c)| ≤ |R(c)| + 1`. -/
private lemma q77 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) :
    (q16 G M c).card ≤ (q13 G M c).card + 1 := by
  have hne : (q10 G M c).Nonempty := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have q66 : ∀ u ∈ q10 G M c, ∀ v ∈ q10 G M c, (q1 G M).Reachable u v := by
    intro u hu v hv
    simp only [q10, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact ConnectedComponent.eq.mp (hu.trans hv.symm)
  have hge := q30 (q1 G M) (q10 G M c) hne q66
    (fun u hu v huv => q25 G M c hu huv)
  rw [q35, q69] at hge
  have hle : ∑ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card ≤
      2 * (q13 G M c).card := by
    calc ∑ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card
        ≤ ∑ _q ∈ q13 G M c, 2 :=
          Finset.sum_le_sum fun q hq => q27 G M q (Finset.mem_filter.mp hq).2
      _ = 2 * (q13 G M c).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Lemma 2.2 (part 2): in a left-lopsided component, every right vertex has degree 2,
and if `|L| ≥ 2` then `L` has at least two degree-1 leaves. -/
private lemma q36 (G : SimpleGraph V) (M : Finset (Sym2 V))
    (c : (q1 G M).ConnectedComponent) (q47 : c ∈ q5 G M) :
    (∀ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card = 2) ∧
    (2 ≤ (q16 G M c).card →
      ∃ e₁ ∈ q16 G M c, ∃ e₂ ∈ q16 G M c, e₁ ≠ e₂ ∧
        (Finset.univ.filter (fun q => (q1 G M).Adj e₁ q)).card = 1 ∧
        (Finset.univ.filter (fun q => (q1 G M).Adj e₂ q)).card = 1) := by
  have heq : (q16 G M c).card = (q13 G M c).card + 1 := (Finset.mem_filter.mp q47).2
  have hne : (q10 G M c).Nonempty := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have q66 : ∀ u ∈ q10 G M c, ∀ v ∈ q10 G M c, (q1 G M).Reachable u v := by
    intro u hu v hv
    simp only [q10, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact ConnectedComponent.eq.mp (hu.trans hv.symm)
  have hge := q30 (q1 G M) (q10 G M c) hne q66
    (fun u hu v huv => q25 G M c hu huv)
  rw [q35, q69] at hge
  have q163 : 2 * (q13 G M c).card ≤
      ∑ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card := by
    omega
  have q79 : ∀ q ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card = 2 := by
    intro q hq
    have q231 := q27 G M q (Finset.mem_filter.mp hq).2
    by_contra q233
    have q232 : (Finset.univ.filter (fun p => (q1 G M).Adj q p)).card < 2 := by omega
    have q200 : ∑ r ∈ q13 G M c, (Finset.univ.filter (fun p => (q1 G M).Adj r p)).card <
        2 * (q13 G M c).card := by
      rw [← Finset.add_sum_erase _ _ hq]
      have q175 : ∑ r ∈ (q13 G M c).erase q, (Finset.univ.filter (fun p => (q1 G M).Adj r p)).card ≤
          2 * ((q13 G M c).card - 1) := by
        calc ∑ r ∈ (q13 G M c).erase q, (Finset.univ.filter (fun p => (q1 G M).Adj r p)).card
            ≤ ∑ _r ∈ (q13 G M c).erase q, 2 :=
              Finset.sum_le_sum fun r hr =>
                q27 G M r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
          _ = 2 * ((q13 G M c).erase q).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 2 * ((q13 G M c).card - 1) := by rw [Finset.card_erase_of_mem hq]
      have q234 : 1 ≤ (q13 G M c).card := Finset.card_pos.mpr ⟨q, hq⟩
      omega
    omega
  refine ⟨q79, fun hL2 => ?_⟩
  have q216 : ∑ p ∈ q16 G M c, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card =
      2 * (q13 G M c).card := by
    rw [q43, Finset.sum_congr rfl q79, Finset.sum_const, smul_eq_mul, mul_comm]
  have q106 : ∀ p ∈ q16 G M c, 1 ≤ (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (q16 G M c).card)
    have hex : ∃ p' ∈ q16 G M c, p' ≠ p := by
      by_cases hpa : a = p
      · exact ⟨b, hb, fun h => hab (hpa.trans h.symm)⟩
      · exact ⟨a, ha, hpa⟩
    obtain ⟨p', hp', hne⟩ := hex
    obtain ⟨walk⟩ := q66 p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1
    cases walk with
    | nil => exact (hne rfl).elim
    | @cons _ q _ hpq _ =>
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩
  let L1 := (q16 G M c).filter (fun p => (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card = 1)
  let L2 := (q16 G M c).filter (fun p => (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card ≠ 1)
  have q201 : 2 ≤ L1.card := by
    have q31 : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have q38 : L1 ∪ L2 = q16 G M c := by
      ext p; simp only [L1, L2, Finset.mem_union, Finset.mem_filter]; tauto
    have q202 : L1.card + L2.card = (q16 G M c).card := by
      rw [← Finset.card_union_of_disjoint q31, q38]
    have q203 : L1.card + 2 * L2.card ≤
        ∑ p ∈ q16 G M c, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card := by
      rw [← q38, Finset.sum_union q31]
      have h1 : ∑ p ∈ L1, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card = L1.card := by
        rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : 2 * L2.card ≤ ∑ p ∈ L2, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card := by
        calc 2 * L2.card = ∑ _p ∈ L2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ L2, (Finset.univ.filter (fun q => (q1 G M).Adj p q)).card := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 := q106 p (Finset.mem_filter.mp hp).1
            have q235 := (Finset.mem_filter.mp hp).2
            omega
      omega
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L1.card)
  exact ⟨e₁, (Finset.mem_filter.mp he₁).1, e₂, (Finset.mem_filter.mp he₂).1, hne,
    (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩

/-- Lemma 2.5 (Das--Fox): a non-edge obtained by switching an edge of a left-lopsided component
across a matching edge is automatically noncritical. -/
private lemma q33 (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : q14 G M)
    (c : (q1 G M).ConnectedComponent) (q47 : c ∈ q5 G M)
    (x y : V) (hxy : x ≠ y) (hna : ¬ G.Adj x y) (hxM : x ∈ q3 M)
    (q32 : s(q6 M x, y) ∈ q9 G M)
    (q176 : (q1 G M).connectedComponentMk ⟨s(q6 M x, y), Finset.mem_union_left _ q32⟩ = c) :
    s(x, y) ∈ q8 G := by
  have q52 : s(x, y) ∈ q17 G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxy], hna⟩
  rw [q8, Finset.mem_filter]
  refine ⟨q52, fun q34 => ?_⟩
  have q59 : s(x, y) ∈ q4 G := Finset.mem_filter.mpr ⟨q52, q34⟩
  let q : q12 G M := ⟨s(x, y), Finset.mem_union_right _ q59⟩
  let p : q12 G M := ⟨s(q6 M x, y), Finset.mem_union_left _ q32⟩
  have q46 : G.Adj (q6 M x) y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp q32).1).2
  have q55 : G.Adj x (q6 M x) := q44 hM hxM
  have hon : q22 G p.1 q.1 :=
    ⟨q46, q34, x, y, q6 M x, rfl, q55.symm, q46, Or.inr rfl⟩
  have hpq : (q1 G M).Adj p q := Or.inl ⟨q32, q59, hon⟩
  have q134 : q ∈ q13 G M c := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, q59⟩
    rw [← q176]
    exact (ConnectedComponent.eq.mpr hpq.reachable).symm
  have q79 := (q36 G M c q47).1 q q134
  obtain ⟨x', y', u', q135, _, _, hu'x', hu'y', q49, q71⟩ := q21 G q34
  have hu'_eq : u' = q6 M x := by
    rw [Sym2.eq_iff] at q135
    rcases q135 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (q49 (q6 M x) q55.symm q46).symm
    · exact (q49 (q6 M x) q46 q55.symm).symm
  have hnotE' : s(q6 M x, x) ∉ q9 G M := by
    intro hE'
    exact (Finset.mem_sdiff.mp hE').2 (by rw [Sym2.eq_swap]; exact q11 hxM)
  have q50 : (Finset.univ.filter (fun r => (q1 G M).Adj q r)).image Subtype.val ⊆
      {s(q6 M x, y)} := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
    have hrq : (q1 G M).Adj q r := (Finset.mem_filter.mp hr).2
    rcases hrq with ⟨hqE', _, _⟩ | ⟨hrE', _, q149⟩
    · exact (q24 G M q ⟨hqE', q59⟩).elim
    · have h2 := (q71 r.1).mp q149
      rw [hu'_eq] at h2
      rw [Sym2.eq_iff] at q135
      rcases q135 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h2 with h2 | h2
        · rw [h2] at hrE'; exact (hnotE' hrE').elim
        · simp [h2]
      · rcases h2 with h2 | h2
        · simp [h2]
        · rw [h2] at hrE'; exact (hnotE' hrE').elim
  have q217 : (Finset.univ.filter (fun r => (q1 G M).Adj q r)).card ≤ 1 := by
    calc (Finset.univ.filter (fun r => (q1 G M).Adj q r)).card
        = ((Finset.univ.filter (fun r => (q1 G M).Adj q r)).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ({s(q6 M x, y)} : Finset (Sym2 V)).card := Finset.card_le_card q50
      _ = 1 := Finset.card_singleton _
  omega

/-- Lemma 2.6 (Das--Fox): every single-vertex left-lopsided component has a safe switch exit
or two distinct ordered switch exits. -/
private lemma q54 (G : SimpleGraph V) (hG : Erdos742.IsDiameter2Critical G)
    (M : Finset (Sym2 V)) (hM : q14 G M)
    (q28 : ∀ x y : V, G.Adj x y → x ∈ q3 M ∨ y ∈ q3 M)
    (c : (q1 G M).ConnectedComponent) (q47 : c ∈ q5 G M)
    (h1 : (q16 G M c).card = 1) :
    (∃ p : V × V, q7 G M c p ∧ p.2 ∉ q3 M) ∨
    (∃ p₁ p₂ : V × V, p₁ ≠ p₂ ∧ q7 G M c p₁ ∧ q7 G M c p₂) := by
  have hce : (q16 G M c).card = (q13 G M c).card + 1 := (Finset.mem_filter.mp q47).2
  have hR0 : (q13 G M c).card = 0 := by omega
  obtain ⟨e, heL⟩ := Finset.card_eq_one.mp h1
  have q88 : e ∈ q16 G M c := by rw [heL]; exact Finset.mem_singleton_self e
  have heE' : e.1 ∈ q9 G M := (Finset.mem_filter.mp q88).2
  have q89 : (q1 G M).connectedComponentMk e = c :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp q88).1).2
  have q80 : e.1 ∈ G.edgeSet := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heE').1).2
  have q150 : e.1 ∉ M := (Finset.mem_sdiff.mp heE').2
  have q67 : ∀ q : q12 G M, ¬ (q1 G M).Adj e q := by
    intro q hq
    have hqV := q25 G M c (Finset.mem_filter.mp q88).1 hq
    rcases q29 G M hq with ⟨_, q51⟩ | ⟨q151, _⟩
    · have hqR : q ∈ q13 G M c := Finset.mem_filter.mpr ⟨hqV, q51⟩
      have := Finset.card_pos.mpr ⟨q, hqR⟩
      omega
    · exact q24 G M e ⟨heE', q151⟩
  obtain ⟨x, y, q90⟩ : ∃ x y : V, e.1 = s(x, y) := by
    rcases e with ⟨val, _⟩
    induction val using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  have hxy : G.Adj x y := by rw [q90] at q80; exact q80
  have q40 : ∀ a b : V, s(a, b) = e.1 → a ∈ q3 M →
      q7 G M c (q6 M a, b) := by
    intro a b hab haM
    have q72 : G.Adj a b := by rw [← SimpleGraph.mem_edgeSet, hab]; exact q80
    have q107 : q6 M a ≠ b := by
      intro heq
      have : s(a, b) ∈ M := heq ▸ q11 haM
      rw [hab] at this; exact q150 this
    have q65 : ¬ G.Adj (q6 M a) b := by
      intro q218
      have q99 : G.Adj (q6 M a) a := (q44 hM haM).symm
      rcases q42 G hG q99 q218 q72 with
        ⟨z, q34, _, hyz⟩ | ⟨z, q34, _, hxz⟩
      · have q52 : s(a, z) ∈ q17 G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q34.1, q34.2.1⟩
        have q61 : s(a, z) ∈ q4 G := Finset.mem_filter.mpr ⟨q52, q34⟩
        have hon : q22 G e.1 s(a, z) :=
          ⟨q80, q34, a, z, b, rfl, q72.symm, hyz, Or.inl (by rw [← hab, Sym2.eq_swap])⟩
        exact q67 ⟨s(a, z), Finset.mem_union_right _ q61⟩ (Or.inl ⟨heE', q61, hon⟩)
      · have q52 : s(b, z) ∈ q17 G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q34.1, q34.2.1⟩
        have q61 : s(b, z) ∈ q4 G := Finset.mem_filter.mpr ⟨q52, q34⟩
        have hon : q22 G e.1 s(b, z) :=
          ⟨q80, q34, b, z, a, rfl, q72, hxz, Or.inl (by rw [← hab])⟩
        exact q67 ⟨s(b, z), Finset.mem_union_right _ q61⟩ (Or.inl ⟨heE', q61, hon⟩)
    have q177 : q6 M a ∈ q3 M := q26 haM
    have q73 : s(q6 M (q6 M a), b) ∈ q9 G M := by
      rw [q19 hM haM, hab]; exact heE'
    have q94 : (q1 G M).connectedComponentMk
        ⟨s(q6 M (q6 M a), b), Finset.mem_union_left _ q73⟩ = c := by
      have : (⟨s(q6 M (q6 M a), b), Finset.mem_union_left _ q73⟩ : q12 G M) = e := by
        apply Subtype.ext; simp [q19 hM haM, hab]
      rw [this]; exact q89
    have q108 := q33 G M hM c q47 (q6 M a) b q107 q65 q177 q73 q94
    exact ⟨q108, q177, Finset.mem_union_left _ q73, q94⟩
  rcases q28 x y hxy with hxM | hyM
  · by_cases hyM' : y ∈ q3 M
    · right
      refine ⟨(q6 M x, y), (q6 M y, x), ?_,
        q40 x y q90.symm hxM, q40 y x (by rw [Sym2.eq_swap]; exact q90.symm) hyM'⟩
      intro h; exact hxy.ne (congrArg Prod.snd h).symm
    · exact Or.inl ⟨(q6 M x, y), q40 x y q90.symm hxM, hyM'⟩
  · by_cases hxM' : x ∈ q3 M
    · right
      refine ⟨(q6 M x, y), (q6 M y, x), ?_,
        q40 x y q90.symm hxM', q40 y x (by rw [Sym2.eq_swap]; exact q90.symm) hyM⟩
      intro h; exact hxy.ne (congrArg Prod.snd h).symm
    · exact Or.inl ⟨(q6 M y, x), q40 y x (by rw [Sym2.eq_swap]; exact q90.symm) hyM, hxM'⟩

/-- Leaf classification for Lemma 2.7 (Das--Fox). -/
private lemma q39 (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : q14 G M)
    (q28 : ∀ x y : V, G.Adj x y → x ∈ q3 M ∨ y ∈ q3 M)
    (c : (q1 G M).ConnectedComponent) (q47 : c ∈ q5 G M)
    (e : q12 G M) (heL : e ∈ q16 G M c)
    (q178 : (Finset.univ.filter (fun q => (q1 G M).Adj e q)).card = 1) :
    (∃ p : V × V, q7 G M c p ∧ p.2 ∉ q3 M) ∨
    (∃ p₁ p₂ : V × V, p₁ ≠ p₂ ∧ q7 G M c p₁ ∧ q7 G M c p₂) ∨
    (∃ p : V × V, q7 G M c p ∧ s(q6 M p.1, p.2) = e.1) ∨
    (∃ p : V × V, q7 G M c p ∧ s(q6 M p.1, p.2) ∈ q4 G ∧
      ∃ u : V, (∀ w : V, G.Adj w (q6 M p.1) → G.Adj w p.2 → w = u) ∧ e.1 = s(u, p.2)) := by
  have q79 := (q36 G M c q47).1
  have heE' : e.1 ∈ q9 G M := (Finset.mem_filter.mp heL).2
  have q89 : (q1 G M).connectedComponentMk e = c :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp heL).1).2
  obtain ⟨q, q145⟩ := Finset.card_eq_one.mp q178
  have q74 : (q1 G M).Adj e q := by
    have : q ∈ Finset.univ.filter (fun r => (q1 G M).Adj e r) := by
      rw [q145]; exact Finset.mem_singleton_self q
    exact (Finset.mem_filter.mp this).2
  have hqV : q ∈ q10 G M c := q25 G M c (Finset.mem_filter.mp heL).1 q74
  have q51 : q.1 ∈ q4 G := by
    rcases q29 G M q74 with ⟨_, q51⟩ | ⟨q151, _⟩
    · exact q51
    · exact (q24 G M e ⟨heE', q151⟩).elim
  have hqR : q ∈ q13 G M c := Finset.mem_filter.mpr ⟨hqV, q51⟩
  have q109 : (q1 G M).connectedComponentMk q = c := (Finset.mem_filter.mp hqV).2
  have q70 : q15 G q.1 := (Finset.mem_filter.mp q51).2
  obtain ⟨x₀, y₀, u, q95, q96, q179, q152, q153, q110, q62⟩ := q21 G q70
  have q146 : q22 G e.1 q.1 := by
    rcases q74 with ⟨_, _, hon⟩ | ⟨hqE', _, _⟩
    · exact hon
    · exact (q24 G M q ⟨hqE', q51⟩).elim
  obtain ⟨x, y, q68, q111, q154, hux, huy, q49, q53⟩ :
      ∃ x y : V, q.1 = s(x, y) ∧ x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj u x ∧ G.Adj u y ∧
        (∀ w : V, G.Adj w x → G.Adj w y → w = u) ∧ e.1 = s(u, y) := by
    rcases (q62 e.1).mp q146 with q136 | q137
    · exact ⟨y₀, x₀, by rw [q95, Sym2.eq_swap], q96.symm, fun h => q179 h.symm,
        q153, q152, fun w hwy hwx => q110 w hwx hwy, q136⟩
    · exact ⟨x₀, y₀, q95, q96, q179, q152, q153, q110, q137⟩
  have hux_E' : s(u, x) ∈ q9 G M := by
    by_contra hnotE'
    have q50 : (Finset.univ.filter (fun r => (q1 G M).Adj q r)).image Subtype.val ⊆ {e.1} := by
      intro rval q180
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp q180
      have hqr : (q1 G M).Adj q r := (Finset.mem_filter.mp hr).2
      rcases hqr with ⟨hqE', _, _⟩ | ⟨hrE', _, q149⟩
      · exact (q24 G M q ⟨hqE', q51⟩).elim
      · have h2 := (q62 r.1).mp q149
        rcases (q62 e.1).mp q146 with q136 | q137
        · rcases h2 with h2 | h2
          · simp [q136, h2]
          · exfalso
            have q91 : s(u, y₀) = s(u, x) := by
              have h1 : s(x, y) = s(x₀, y₀) := by rw [← q68, q95]
              rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨hx0, hy0⟩ | ⟨hx0, _⟩
              · have : s(u, x₀) = s(u, y₀) := by rw [← q136, q53, hy0]
                rw [Sym2.eq_iff] at this
                rcases this with ⟨_, h⟩ | ⟨h, _⟩
                · exact (q96 h).elim
                · exact (q153.ne h).elim
              · rw [hx0]
            rw [h2, q91] at hrE'
            exact hnotE' hrE'
        · rcases h2 with h2 | h2
          · exfalso
            have q91 : s(u, x₀) = s(u, x) := by
              have h1 : s(x, y) = s(x₀, y₀) := by rw [← q68, q95]
              rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨hx0, _⟩ | ⟨hx0, hy0⟩
              · rw [hx0]
              · have : s(u, y₀) = s(u, x₀) := by rw [← q137, q53, hy0]
                rw [Sym2.eq_iff] at this
                rcases this with ⟨_, h⟩ | ⟨h, _⟩
                · exact (q96 h.symm).elim
                · exact (q152.ne h).elim
            rw [h2, q91] at hrE'
            exact hnotE' hrE'
          · simp [q137, h2]
    have q217 : (Finset.univ.filter (fun r => (q1 G M).Adj q r)).card ≤ 1 := by
      calc (Finset.univ.filter (fun r => (q1 G M).Adj q r)).card
          = ((Finset.univ.filter (fun r => (q1 G M).Adj q r)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ({e.1} : Finset (Sym2 V)).card := Finset.card_le_card q50
        _ = 1 := Finset.card_singleton _
    have := q79 q hqR
    omega
  have q81 : s(u, x) ∉ M := (Finset.mem_sdiff.mp hux_E').2
  have q112 : s(u, y) ∉ M := by rw [← q53]; exact (Finset.mem_sdiff.mp heE').2
  have q82 : (q1 G M).connectedComponentMk ⟨s(u, x), Finset.mem_union_left _ hux_E'⟩ = c := by
    have hon : q22 G s(u, x) q.1 := ⟨hux, q70, x, y, u, q68, hux, huy, Or.inl rfl⟩
    have q60 : (q1 G M).Adj ⟨s(u, x), Finset.mem_union_left _ hux_E'⟩ q := Or.inl ⟨hux_E', q51, hon⟩
    rw [← q109]
    exact ConnectedComponent.eq.mpr q60.reachable
  have case1 : u ∈ q3 M →
      q7 G M c (q6 M u, x) ∨
      (q7 G M c (q6 M u, y) ∧ s(q6 M (q6 M u), y) = e.1) := by
    intro huM
    have q113 : q6 M u ≠ u := q76 hM huM
    have q114 : ¬ (G.Adj (q6 M u) x ∧ G.Adj (q6 M u) y) := fun ⟨h1, h2⟩ =>
      q113 (q49 (q6 M u) h1 h2)
    by_cases q181 : G.Adj (q6 M u) x
    · right
      have q219 : ¬ G.Adj (q6 M u) y := fun h => q114 ⟨q181, h⟩
      have q115 : q6 M u ≠ y := fun h => q112 (h ▸ q11 huM)
      have q116 : q6 M u ∈ q3 M := q26 huM
      have q32 : s(q6 M (q6 M u), y) ∈ q9 G M := by
        rw [q19 hM huM, ← q53]; exact heE'
      have q83 : (q1 G M).connectedComponentMk
          ⟨s(q6 M (q6 M u), y), Finset.mem_union_left _ q32⟩ = c := by
        have : (⟨s(q6 M (q6 M u), y), Finset.mem_union_left _ q32⟩ : q12 G M) = e := by
          apply Subtype.ext; simp [q19 hM huM, q53]
        rw [this]; exact q89
      have q117 := q33 G M hM c q47 (q6 M u) y q115 q219 q116 q32 q83
      exact ⟨⟨q117, q116, Finset.mem_union_left _ q32, q83⟩, by rw [q19 hM huM, q53]⟩
    · left
      have q118 : q6 M u ≠ x := fun h => q81 (h ▸ q11 huM)
      have q116 : q6 M u ∈ q3 M := q26 huM
      have q32 : s(q6 M (q6 M u), x) ∈ q9 G M := by rw [q19 hM huM]; exact hux_E'
      have q83 : (q1 G M).connectedComponentMk
          ⟨s(q6 M (q6 M u), x), Finset.mem_union_left _ q32⟩ = c := by
        have : (⟨s(q6 M (q6 M u), x), Finset.mem_union_left _ q32⟩ : q12 G M) =
            ⟨s(u, x), Finset.mem_union_left _ hux_E'⟩ := by
          apply Subtype.ext; simp [q19 hM huM]
        rw [this]; exact q82
      have q117 := q33 G M hM c q47 (q6 M u) x q118 q181 q116 q32 q83
      exact ⟨q117, q116, Finset.mem_union_left _ q32, q83⟩
  have case2 : x ∈ q3 M →
      q7 G M c (q6 M x, u) ∨
      (q7 G M c (q6 M x, y) ∧ s(q6 M (q6 M x), y) ∈ q4 G ∧
        (∀ w : V, G.Adj w (q6 M (q6 M x)) → G.Adj w y → w = u) ∧ e.1 = s(u, y)) := by
    intro hxM
    have q119 : q6 M x ≠ x := q76 hM hxM
    have q84 : q6 M x ≠ u := fun h =>
      q81 (by rw [Sym2.eq_swap]; exact h ▸ q11 hxM)
    have q155 : q6 M x ∈ q3 M := q26 hxM
    by_cases q182 : G.Adj (q6 M x) u
    · right
      have q120 : q6 M x ≠ y := fun h => q154 (h ▸ q44 hM hxM)
      have q121 : ¬ G.Adj (q6 M x) y := fun h =>
        q84 (q49 (q6 M x) (q44 hM hxM).symm h)
      have q52 : s(q6 M x, y) ∈ q17 G :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q120], q121⟩
      have q122 : ¬ q15 G s(q6 M x, y) := by
        intro q123
        have q183 : s(q6 M x, y) ∈ q4 G := Finset.mem_filter.mpr ⟨q52, q123⟩
        let q2 : q12 G M := ⟨s(q6 M x, y), Finset.mem_union_right _ q183⟩
        have q220 : q22 G e.1 q2.1 :=
          ⟨by rw [q53]; exact huy, q123, q6 M x, y, u, rfl, q182.symm, huy, Or.inr q53⟩
        have q156 : (q1 G M).Adj e q2 := Or.inl ⟨heE', q183, q220⟩
        have q124 : q2 = q := by
          have q32 : q2 ∈ Finset.univ.filter (fun r => (q1 G M).Adj e r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, q156⟩
          rw [q145, Finset.mem_singleton] at q32
          exact q32
        have q184 : s(q6 M x, y) = s(x, y) := by
          have := congrArg Subtype.val q124
          simpa [q2, q68] using this
        rw [Sym2.eq_iff] at q184
        rcases q184 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact q119 h1
        · exact q111 h2.symm
      have q185 : s(q6 M x, y) ∈ q8 G := Finset.mem_filter.mpr ⟨q52, q122⟩
      have q75 : s(q6 M (q6 M x), y) ∈ q4 G := by
        rw [q19 hM hxM, ← q68]; exact q51
      have q157 : (q1 G M).connectedComponentMk
          ⟨s(q6 M (q6 M x), y), Finset.mem_union_right _ q75⟩ = c := by
        have : (⟨s(q6 M (q6 M x), y), Finset.mem_union_right _ q75⟩ : q12 G M) = q := by
          apply Subtype.ext; simp [q19 hM hxM, q68]
        rw [this]; exact q109
      refine ⟨⟨q185, q155, Finset.mem_union_right _ q75, q157⟩, q75, ?_, q53⟩
      rw [q19 hM hxM]
      exact q49
    · left
      have q32 : s(q6 M (q6 M x), u) ∈ q9 G M := by
        rw [q19 hM hxM, Sym2.eq_swap]; exact hux_E'
      have q83 : (q1 G M).connectedComponentMk
          ⟨s(q6 M (q6 M x), u), Finset.mem_union_left _ q32⟩ = c := by
        have : (⟨s(q6 M (q6 M x), u), Finset.mem_union_left _ q32⟩ : q12 G M) =
            ⟨s(u, x), Finset.mem_union_left _ hux_E'⟩ := by
          apply Subtype.ext; simp [q19 hM hxM, Sym2.eq_swap]
        rw [this]; exact q82
      have q117 := q33 G M hM c q47 (q6 M x) u q84 q182 q155 q32 q83
      exact ⟨q117, q155, Finset.mem_union_left _ q32, q83⟩
  rcases q28 u x hux with huM | hxM
  · rcases case1 huM with h1a | ⟨h1b, q221⟩
    · by_cases hxM' : x ∈ q3 M
      · rcases case2 hxM' with h2a | ⟨h2b, _⟩
        · right; left
          refine ⟨(q6 M u, x), (q6 M x, u), ?_, h1a, h2a⟩
          intro heq
          exact hux.ne (q57 hM huM hxM' (congrArg Prod.fst heq))
        · right; left
          refine ⟨(q6 M u, x), (q6 M x, y), ?_, h1a, h2b⟩
          intro heq
          exact q111 (congrArg Prod.snd heq)
      · exact Or.inl ⟨(q6 M u, x), h1a, hxM'⟩
    · exact Or.inr (Or.inr (Or.inl ⟨(q6 M u, y), h1b, q221⟩))
  · rcases case2 hxM with h2a | ⟨h2b, q186, q138, q222⟩
    · by_cases huM' : u ∈ q3 M
      · rcases case1 huM' with h1a | ⟨h1b, _⟩
        · right; left
          refine ⟨(q6 M x, u), (q6 M u, x), ?_, h2a, h1a⟩
          intro heq
          exact hux.ne.symm (q57 hM hxM huM' (congrArg Prod.fst heq))
        · right; left
          refine ⟨(q6 M x, u), (q6 M u, y), ?_, h2a, h1b⟩
          intro heq
          exact huy.ne (congrArg Prod.snd heq)
      · exact Or.inl ⟨(q6 M x, u), h2a, huM'⟩
    · exact Or.inr (Or.inr (Or.inr ⟨(q6 M x, y), h2b, q186, u, q138, q222⟩))

/-- Lemma 2.7 (Das--Fox): every multi-vertex left-lopsided component has a safe switch exit
or two distinct ordered switch exits. -/
private lemma q56 (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : q14 G M)
    (q28 : ∀ x y : V, G.Adj x y → x ∈ q3 M ∨ y ∈ q3 M)
    (c : (q1 G M).ConnectedComponent) (q47 : c ∈ q5 G M)
    (hL2 : 2 ≤ (q16 G M c).card) :
    (∃ p : V × V, q7 G M c p ∧ p.2 ∉ q3 M) ∨
    (∃ p₁ p₂ : V × V, p₁ ≠ p₂ ∧ q7 G M c p₁ ∧ q7 G M c p₂) := by
  obtain ⟨e₁, q187, e₂, q158, q188, q139, q97⟩ := (q36 G M c q47).2 hL2
  rcases q39 G M hM q28 c q47 e₁ q187 q139 with
      q63 | q125 | ⟨p₁, hp₁, q147⟩ | ⟨p₁, hp₁, q189, u₁, q126, q223⟩
  · exact Or.inl q63
  · exact Or.inr q125
  · rcases q39 G M hM q28 c q47 e₂ q158 q97 with
        q63 | q125 | ⟨p₂, hp₂, q127⟩ | ⟨p₂, hp₂, q224, _, _, _⟩
    · exact Or.inl q63
    · exact Or.inr q125
    · right
      refine ⟨p₁, p₂, ?_, hp₁, hp₂⟩
      intro h; subst h
      exact q188 (Subtype.ext (q147.symm.trans q127))
    · right
      refine ⟨p₁, p₂, ?_, hp₁, hp₂⟩
      intro h; subst h
      have he₁E' : e₁.1 ∈ q9 G M := (Finset.mem_filter.mp q187).2
      rw [← q147] at he₁E'
      exact q24 G M ⟨s(q6 M p₁.1, p₁.2), Finset.mem_union_left _ he₁E'⟩ ⟨he₁E', q224⟩
  · rcases q39 G M hM q28 c q47 e₂ q158 q97 with
        q63 | q125 | ⟨p₂, hp₂, q127⟩ | ⟨p₂, hp₂, _, u₂, q128, q225⟩
    · exact Or.inl q63
    · exact Or.inr q125
    · right
      refine ⟨p₁, p₂, ?_, hp₁, hp₂⟩
      intro h; subst h
      have he₂E' : e₂.1 ∈ q9 G M := (Finset.mem_filter.mp q158).2
      rw [← q127] at he₂E'
      exact q24 G M ⟨s(q6 M p₁.1, p₁.2), Finset.mem_union_left _ he₂E'⟩ ⟨he₂E', q189⟩
    · right
      refine ⟨p₁, p₂, ?_, hp₁, hp₂⟩
      intro h; subst h
      have q190 : u₁ = u₂ := by
        have q34 := (Finset.mem_filter.mp q189).2
        obtain ⟨x', y', u', hmk', _, _, hu'x', hu'y', _, _⟩ := q21 G q34
        rw [Sym2.eq_iff] at hmk'
        rcases hmk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (q126 u' hu'x' hu'y').symm.trans (q128 u' hu'x' hu'y')
        · exact (q126 u' hu'y' hu'x').symm.trans (q128 u' hu'y' hu'x')
      exact q188 (Subtype.ext (by rw [q223, q225, q190]))

/-- Lemma 1.1 (Das--Fox): for every diameter-2-critical graph `G` and maximal matching `M`,
`|E(G) \ M| ≤ |E^c(G)|`. -/
private lemma q37 (G : SimpleGraph V)
    (hG : Erdos742.IsDiameter2Critical G)
    (M : Finset (Sym2 V)) (hM : q14 G M)
    (q78 : ∀ e ∈ G.edgeSet, e ∉ M → ∃ e' ∈ M, ∃ v : V, v ∈ e ∧ v ∈ e') :
    (q9 G M).card ≤ (q17 G).card := by
  have q191 : (q17 G).card = (q4 G).card + (q8 G).card := by
    have q31 : Disjoint (q4 G) (q8 G) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have q38 : q4 G ∪ q8 G = q17 G := by
      ext f; simp only [q4, q8, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← q38, Finset.card_union_of_disjoint q31]
  have q28 : ∀ x y : V, G.Adj x y → x ∈ q3 M ∨ y ∈ q3 M := by
    intro x y hxy
    by_cases hm : s(x, y) ∈ M
    · exact Or.inl ((q23 M x).mpr ⟨y, hm⟩)
    · obtain ⟨e', he'M, v, q226, hve'⟩ := q78 s(x, y) hxy hm
      rcases Sym2.mem_iff.mp q226 with rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'M, hve'⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he'M, hve'⟩)
  -- Lemma 2.3: |q9| ≤ |q4| + |q5|
  have hE'_le : (q9 G M).card ≤ (q4 G).card + (q5 G M).card := by
    have hE'_sum : (q9 G M).card = ∑ c, (q16 G M c).card := by
      have q159 : (q9 G M).card =
          (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q9 G M)).card := by
        have q129 : (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q9 G M)).image Subtype.val =
            q9 G M := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨p, hp, hpe⟩ => hpe ▸ hp, fun he => ⟨⟨e, Finset.mem_union_left _ he⟩, he, rfl⟩⟩
        calc (q9 G M).card
            = ((Finset.univ.filter (fun p : q12 G M => p.1 ∈ q9 G M)).image Subtype.val).card :=
              congrArg Finset.card q129.symm
          _ = (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q9 G M)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
      rw [q159]
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun p : q12 G M => p.1 ∈ q9 G M))
        (t := (Finset.univ : Finset (q1 G M).ConnectedComponent))
        (f := (q1 G M).connectedComponentMk) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext p; simp [q16, q10, and_comm]
    have q140 : (q4 G).card = ∑ c, (q13 G M c).card := by
      have q159 : (q4 G).card =
          (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q4 G)).card := by
        have q129 : (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q4 G)).image Subtype.val =
            q4 G := by
          ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨p, hp, hpf⟩ => hpf ▸ hp, fun hf => ⟨⟨f, Finset.mem_union_right _ hf⟩, hf, rfl⟩⟩
        calc (q4 G).card
            = ((Finset.univ.filter (fun p : q12 G M => p.1 ∈ q4 G)).image Subtype.val).card :=
              congrArg Finset.card q129.symm
          _ = (Finset.univ.filter (fun p : q12 G M => p.1 ∈ q4 G)).card :=
              Finset.card_image_of_injective _ Subtype.val_injective
      rw [q159]
      rw [Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun p : q12 G M => p.1 ∈ q4 G))
        (t := (Finset.univ : Finset (q1 G M).ConnectedComponent))
        (f := (q1 G M).connectedComponentMk) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext p; simp [q13, q10, and_comm]
    rw [hE'_sum, q140]
    have q192 : ∀ c : (q1 G M).ConnectedComponent,
        (q16 G M c).card ≤ (q13 G M c).card + (if c ∈ q5 G M then 1 else 0) := by
      intro c
      have hle := q77 G M c
      by_cases hc : c ∈ q5 G M
      · rw [if_pos hc]; omega
      · rw [if_neg hc]
        have hne : (q16 G M c).card ≠ (q13 G M c).card + 1 :=
          fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
    calc ∑ c, (q16 G M c).card
        ≤ ∑ c, ((q13 G M c).card + if c ∈ q5 G M then 1 else 0) :=
          Finset.sum_le_sum fun c _ => q192 c
      _ = (∑ c, (q13 G M c).card) + ∑ c, (if c ∈ q5 G M then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ c, (q13 G M c).card) + (q5 G M).card := by simp
  -- Double counting weights on q5 × FncPairs
  let FncPairs : Finset (V × V) := Finset.univ.filter (fun p : V × V => s(p.1, p.2) ∈ q8 G)
  let wt (c : (q1 G M).ConnectedComponent) (p : V × V) : ℕ :=
    if q7 G M c p then (if p.2 ∉ q3 M then 2 else 1) else 0
  have q100 : 2 * (q5 G M).card ≤ ∑ c ∈ q5 G M, ∑ p ∈ FncPairs, wt c p := by
    calc 2 * (q5 G M).card = ∑ _c ∈ q5 G M, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ q5 G M, ∑ p ∈ FncPairs, wt c p := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hce : (q16 G M c).card = (q13 G M c).card + 1 := (Finset.mem_filter.mp hc).2
        have hex : (∃ p : V × V, q7 G M c p ∧ p.2 ∉ q3 M) ∨
            (∃ p₁ p₂ : V × V, p₁ ≠ p₂ ∧ q7 G M c p₁ ∧ q7 G M c p₂) := by
          by_cases h1 : (q16 G M c).card = 1
          · exact q54 G hG M hM q28 c hc h1
          · exact q56 G M hM q28 c hc (by omega)
        rcases hex with ⟨p, hp, q63⟩ | ⟨p₁, p₂, hne, hp₁, hp₂⟩
        · have q160 : p ∈ FncPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
          calc 2 = wt c p := by simp [wt, hp, q63]
            _ ≤ ∑ q ∈ FncPairs, wt c q :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) q160
        · have q204 : p₁ ∈ FncPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁.1⟩
          have q205 : p₂ ∈ FncPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.1⟩
          have q50 : ({p₁, p₂} : Finset (V × V)) ⊆ FncPairs := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have q193 : ∀ p, q7 G M c p → 1 ≤ wt c p := fun p hp => by
            dsimp only [wt]; rw [if_pos hp]; split_ifs <;> omega
          calc 2 ≤ wt c p₁ + wt c p₂ := by have := q193 p₁ hp₁; have := q193 p₂ hp₂; omega
            _ = ∑ q ∈ ({p₁, p₂} : Finset (V × V)), wt c q := (Finset.sum_pair hne).symm
            _ ≤ ∑ q ∈ FncPairs, wt c q := Finset.sum_le_sum_of_subset q50
  have q141 : ∀ p ∈ FncPairs,
      ∑ c ∈ q5 G M, wt c p ≤
        if p.1 ∈ q3 M then (if p.2 ∉ q3 M then 2 else 1) else 0 := by
    intro p _
    by_cases hex : ∃ c ∈ q5 G M, q7 G M c p
    · obtain ⟨c₀, hc₀, hp₀⟩ := hex
      have q142 : ∀ c ∈ q5 G M, q7 G M c p → c = c₀ := by
        intro c _ hpc
        obtain ⟨_, _, _, q227⟩ := hpc
        obtain ⟨_, _, _, q156⟩ := hp₀
        rw [← q227, ← q156]
      have q85 : ∑ c ∈ q5 G M, wt c p = wt c₀ p := by
        rw [Finset.sum_eq_single c₀]
        · intro c hc hne
          dsimp only [wt]
          rw [if_neg (fun h => hne (q142 c hc h))]
        · intro h; exact (h hc₀).elim
      rw [q85]
      dsimp only [wt]
      rw [if_pos hp₀, if_pos hp₀.2.1]
    · push Not at hex
      have h0 : ∑ c ∈ q5 G M, wt c p = 0 := Finset.sum_eq_zero fun c hc => by
        dsimp only [wt]; rw [if_neg (hex c hc)]
      rw [h0]
      exact Nat.zero_le _
  have q101 : ∑ p ∈ FncPairs,
      (if p.1 ∈ q3 M then (if p.2 ∉ q3 M then 2 else 1) else 0) ≤
        2 * (q8 G).card := by
    have q161 := Finset.sum_fiberwise_of_maps_to (s := FncPairs) (t := q8 G)
      (g := fun p : V × V => s(p.1, p.2))
      (f := fun p : V × V => if p.1 ∈ q3 M then (if p.2 ∉ q3 M then 2 else 1) else 0)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [← q161]
    calc ∑ f ∈ q8 G, ∑ p ∈ FncPairs.filter (fun p => s(p.1, p.2) = f),
            (if p.1 ∈ q3 M then (if p.2 ∉ q3 M then 2 else 1) else 0)
        ≤ ∑ _f ∈ q8 G, 2 := by
          refine Finset.sum_le_sum fun f hf => ?_
          have q194 : ¬ f.IsDiag := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
          induction f using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using q194
            have q143 : FncPairs.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩
              simp only [FncPairs, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · exact fun h => h.2
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨hf, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨rfl, rfl⟩⟩
            have q130 : (x, y) ≠ (y, x) := fun h => hxy (congrArg Prod.fst h)
            rw [q143, Finset.sum_pair q130]
            by_cases hx : x ∈ q3 M <;> by_cases hy : y ∈ q3 M <;>
              simp [hx, hy]
      _ = 2 * (q8 G).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have q162 : (q5 G M).card ≤ (q8 G).card := by
    have hsw : ∑ c ∈ q5 G M, ∑ p ∈ FncPairs, wt c p =
        ∑ p ∈ FncPairs, ∑ c ∈ q5 G M, wt c p := Finset.sum_comm
    have q236 := le_trans (le_trans q100 (hsw ▸ Finset.sum_le_sum q141)) q101
    omega
  omega

/-- Main theorem (Das--Fox, arXiv:2610.39032): every diameter-2-critical graph on `n` vertices
has at most `⌊n^2 / 4⌋` edges. -/
private theorem q58 (G : SimpleGraph V)
    (hG : Erdos742.IsDiameter2Critical G) :
    (q20 G).card ≤ (Fintype.card V) ^ 2 / 4 := by
  obtain ⟨M, hM, q78⟩ := q41 G
  have q228 := q37 G hG M hM q78
  have q131 : M ⊆ q20 G := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 e he⟩
  have q195 : (q9 G M).card = (q20 G).card - M.card := by
    rw [q9, Finset.card_sdiff, Finset.inter_eq_left.mpr q131]
  have q206 : M.card ≤ (q20 G).card := Finset.card_le_card q131
  have q196 : (q20 G).card + (q17 G).card =
      Fintype.card V * (Fintype.card V - 1) / 2 := by
    have q31 : Disjoint (q20 G) (q17 G) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have q38 : q20 G ∪ q17 G = Finset.univ.filter (fun f : Sym2 V => ¬ f.IsDiag) := by
      ext f
      simp only [q20, q17, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (he | ⟨hnd, _⟩)
        · exact G.not_isDiag_of_mem_edgeSet he
        · exact hnd
      · intro hnd
        by_cases he : f ∈ G.edgeSet
        · exact Or.inl he
        · exact Or.inr ⟨hnd, he⟩
    rw [← Finset.card_union_of_disjoint q31, q38]
    have q92 : (Finset.univ.filter (fun f : Sym2 V => f.IsDiag)).card = Fintype.card V := by
      have q129 : Finset.univ.filter (fun f : Sym2 V => f.IsDiag) =
          Finset.univ.image (fun v : V => s(v, v)) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        induction f using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mk_isDiag_iff, Sym2.eq_iff]
          constructor
          · rintro rfl; exact ⟨a, Or.inl ⟨rfl, rfl⟩⟩
          · rintro ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl
      rw [q129, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have q197 : (Finset.univ.filter (fun f : Sym2 V => f.IsDiag)).card +
        (Finset.univ.filter (fun f : Sym2 V => ¬ f.IsDiag)).card = Fintype.card (Sym2 V) := by
      rw [← Finset.card_union_of_disjoint]
      · rw [show Finset.univ.filter (fun f : Sym2 V => f.IsDiag) ∪
              Finset.univ.filter (fun f : Sym2 V => ¬ f.IsDiag) = Finset.univ by
            ext f; simp [em], Finset.card_univ]
      · rw [Finset.disjoint_left]; intro f h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [q92, Sym2.card] at q197
    have q207 : (Fintype.card V + 1).choose 2 =
        Fintype.card V + Fintype.card V * (Fintype.card V - 1) / 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_two_right, add_comm]
    omega
  have q198 : 2 * M.card ≤ Fintype.card V := q48 G M hM
  have q229 : Fintype.card V * (Fintype.card V - 1) / 2 + Fintype.card V / 2 =
      2 * ((Fintype.card V) ^ 2 / 4) := by
    rcases Nat.even_or_odd' (Fintype.card V) with ⟨k, hk | hk⟩
    · rw [hk]
      cases k with
      | zero => simp
      | succ k' =>
        have h1 : 2 * (k' + 1) * (2 * (k' + 1) - 1) / 2 = (k' + 1) * (2 * k' + 1) := by
          have q50 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
          rw [q50, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        have h2 : (2 * (k' + 1)) ^ 2 / 4 = (k' + 1) ^ 2 := by
          have hsq : (2 * (k' + 1)) ^ 2 = 4 * (k' + 1) ^ 2 := by ring
          rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
        have h3 : 2 * (k' + 1) / 2 = k' + 1 := Nat.mul_div_cancel_left _ (by norm_num)
        rw [h1, h2, h3]; ring
    · rw [hk]
      have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
        have q50 : 2 * k + 1 - 1 = 2 * k := by omega
        have q230 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
        rw [q50, q230, Nat.mul_div_cancel_left _ (by norm_num)]
      have h2 : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
        have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        rw [hsq]; omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, h3]; ring
  omega

omit [DecidableEq V] in
private lemma q45 (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ q20 G ↔ e ∈ G.edgeSet := by
  simp [q20]

private theorem q87 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Erdos742.IsDiameter2Critical G) :
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 / 4 := by
  have q199 : G.edgeFinset.card = (q20 G).card := by
    apply Finset.card_bij (fun e _ => e)
    · intro e he; exact (q45 G e).mpr (G.mem_edgeFinset.mp he)
    · intro _ _ _ _ h; exact h
    · intro e he; exact ⟨e, G.mem_edgeFinset.mpr ((q45 G e).mp he), rfl⟩
  rw [q199]
  exact q58 G hG

end OMA.MurtySimon

theorem OMA.solution : type_of% @Erdos742.variants.fan_bound := by
  intro V _ _ G _ _ hG
  exact OMA.MurtySimon.q87 G hG
