import OMAStatements.S_mo_318879

/-!
Construct the outer domain using well-founded countably branching
trees. Close the inner domain under members and witnesses. Every
subset of the resulting inner domain is itself hereditarily countable.
-/

open OMA.S_mo_318879

namespace ReflectiveSets

inductive Tree where
  | empty : Tree
  | branch : (ℕ → Tree) → Tree

noncomputable def val : Tree → U
  | .empty => ∅
  | .branch f => ZFSet.range (fun n => val (f n))

noncomputable def H : U := ZFSet.range val

theorem empty : (∅ : U) ∈ H :=
  ZFSet.mem_range.mpr ⟨Tree.empty, rfl⟩

theorem trans : H.IsTransitive := by
  intro x hx y hy
  obtain ⟨t, rfl⟩ := ZFSet.mem_range.mp hx
  cases t with
  | empty => exact (ZFSet.notMem_empty y hy).elim
  | branch f =>
    rw [val, ZFSet.mem_range] at hy
    obtain ⟨n, rfl⟩ := hy
    exact ZFSet.mem_range_self (f := val) (f n)

theorem cnt (x : U) (hx : x ∈ H) : (x : Set U).Countable := by
  obtain ⟨t, rfl⟩ := ZFSet.mem_range.mp hx
  cases t with
  | empty => simp [val]
  | branch f =>
    rw [val, ZFSet.coe_range]
    exact Set.countable_range _

theorem build (S : Set U) (hc : S.Countable) (h : ∀ x ∈ S, x ∈ H) :
    ∃ c ∈ H, ∀ x, x ∈ c ↔ x ∈ S := by
  by_cases hn : S.Nonempty
  · have : Nonempty S := hn.to_subtype
    have : Countable S := hc
    obtain ⟨g, hg⟩ := exists_surjective_nat S
    choose t ht using fun n => ZFSet.mem_range.mp (h _ (g n).property)
    refine ⟨val (.branch t), ZFSet.mem_range_self (f := val) _, fun x => ?_⟩
    rw [val, ZFSet.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      rw [ht]
      exact (g n).property
    · intro hx
      obtain ⟨n, he⟩ := hg ⟨x, hx⟩
      exact ⟨n, (ht n).trans (congrArg Subtype.val he)⟩
  · refine ⟨∅, empty, fun x => iff_of_false (ZFSet.notMem_empty x) ?_⟩
    exact fun hx => hn ⟨x, hx⟩

def chain : ℕ → Tree
  | 0 => .empty
  | n+1 => .branch (fun _ => chain n)

noncomputable def code (n : ℕ) : U := val (chain n)

theorem code_zero : code 0 = ∅ := rfl

theorem code_succ (n : ℕ) : code (n+1) = {code n} := by
  apply ZFSet.ext
  intro x
  simp [code, chain, val, eq_comm]

theorem code_inj : Function.Injective code := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      have hn : code n ∈ code (n+1) := by simp [code_succ]
      rw [← h, code_zero] at hn
      exact (ZFSet.notMem_empty _ hn).elim
  | succ m ih =>
    intro n h
    cases n with
    | zero =>
      have hm : code m ∈ code (m+1) := by simp [code_succ]
      rw [h, code_zero] at hm
      exact (ZFSet.notMem_empty _ hm).elim
    | succ n =>
      apply congrArg Nat.succ
      apply ih
      have hm : code m ∈ code (m+1) := by simp [code_succ]
      rw [h, code_succ] at hm
      exact ZFSet.mem_singleton.mp hm

noncomputable def w : U := ZFSet.range code

theorem wh : w ∈ H := ZFSet.mem_range.mpr ⟨Tree.branch chain, rfl⟩

theorem diagonal (b : U) (hb : b ∈ H) : ∃ t ∈ H, t ⊆ w ∧ t ∉ b := by
  have : Countable ↥b := cnt b hb
  obtain ⟨f, hf⟩ := exists_injective_nat ↥b
  let S : Set U := {x | x ∈ w ∧ ∃ u : ↥b, x = code (f u) ∧ x ∉ u.val}
  obtain ⟨t, ht, he⟩ := build S ((cnt w wh).mono fun _ h => h.1)
    (fun _ hx => trans w wh hx.1)
  refine ⟨t, ht, fun x hx => ((he x).mp hx).1, ?_⟩
  intro htb
  let u : ↥b := ⟨t, htb⟩
  have hn : code (f u) ∉ t := by
    intro hy
    obtain ⟨_, v, hv, hn⟩ := (he _).mp hy
    have eq : u = v := hf (code_inj hv)
    rw [← eq] at hn
    exact hn hy
  exact hn ((he _).mpr ⟨ZFSet.mem_range_self (f := code) _, u, rfl, hn⟩)

noncomputable def pick (p : Form) (a : List U) : U :=
  open Classical in
  if ∃ y ∈ H, holds H p (y :: a) then
    Classical.epsilon (fun y => y ∈ H ∧ holds H p (y :: a))
  else ∅

theorem picked (p : Form) (a : List U) :
    pick p a ∈ H ∧ ((∃ y ∈ H, holds H p (y :: a)) → holds H p (pick p a :: a)) := by
  unfold pick
  split
  · rename_i h
    exact ⟨(Classical.epsilon_spec h).1, fun _ => (Classical.epsilon_spec h).2⟩
  · rename_i h
    exact ⟨empty, fun he => (h he).elim⟩

noncomputable def step (S : Set U) : Set U :=
  S ∪ (⋃ x : S, (x.val : Set U)) ∪
    Set.range (fun z : Form × List S => pick z.1 (z.2.map Subtype.val))

noncomputable def stage : ℕ → Set U
  | 0 => {∅, w}
  | n + 1 => step (stage n)

theorem invariant (n : ℕ) :
    (stage n).Countable ∧ ∀ x ∈ stage n, x ∈ H := by
  induction n with
  | zero =>
    refine ⟨(Set.countable_singleton w).insert ∅, ?_⟩
    intro x hx
    simp [stage] at hx
    rcases hx with rfl | rfl
    · exact empty
    · exact wh
  | succ n ih =>
    have : Countable (stage n) := ih.1
    constructor
    · exact (ih.1.union (Set.countable_iUnion fun x => cnt _ (ih.2 _ x.property))).union
        (Set.countable_range _)
    · intro x hx
      rcases hx with (h | h) | ⟨⟨p, a⟩, rfl⟩
      · exact ih.2 x h
      · obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
        exact trans _ (ih.2 _ y.property) hy
      · exact (picked _ _).1

def D : Set U := ⋃ n, stage n

theorem dc : D.Countable := Set.countable_iUnion (fun n => (invariant n).1)

theorem sub (x : U) (hx : x ∈ D) : x ∈ H := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact (invariant n).2 x hn

theorem increasing : Monotone stage :=
  monotone_nat_of_le_succ (fun _ _ h => Or.inl (Or.inl h))

theorem common (a : List U) (ha : ∀ x ∈ a, x ∈ D) :
    ∃ n, ∀ x ∈ a, x ∈ stage n := by
  induction a with
  | nil => exact ⟨0, by simp⟩
  | cons x a ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ha x (by simp))
    obtain ⟨m, hm⟩ := ih (fun y hy => ha y (by simp [hy]))
    refine ⟨max n m, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact increasing (le_max_left n m) hn
    · exact increasing (le_max_right n m) (hm y hy)

theorem closed (p : Form) (a : List U) (ha : ∀ x ∈ a, x ∈ D) : pick p a ∈ D := by
  obtain ⟨n, hn⟩ := common a ha
  apply Set.mem_iUnion.mpr
  refine ⟨n + 1, Or.inr ?_⟩
  refine ⟨(p, a.attachWith (· ∈ stage n) hn), ?_⟩
  simp

theorem extensional (a : U) (ha : a ∈ H) (b : U) (hb : b ∈ H)
    (he : ∀ x ∈ H, x ∈ a ↔ x ∈ b) : a = b := by
  apply ZFSet.ext
  exact fun x => ⟨fun h => (he x (trans a ha h)).mp h, fun h => (he x (trans b hb h)).mpr h⟩

theorem foundation (a : U) (ha : a ∈ H) (hn : ∃ x ∈ H, x ∈ a) :
    ∃ y ∈ H, y ∈ a ∧ ∀ z ∈ H, z ∈ a → z ∉ y := by
  obtain ⟨x, _, hx⟩ := hn
  obtain ⟨y, hy, hm⟩ := ZFSet.mem_wf.has_min (a : Set U) ⟨x, hx⟩
  exact ⟨y, trans a ha hy, hy, fun z _ hz => hm z hz⟩

def escape : Form :=
  .and (.neg (.ex (.and (.mem 0 1) (.neg (.mem 0 2))))) (.neg (.mem 0 2))

theorem escape_iff (t b : U) (ht : t ∈ H) :
    holds H escape [t, w, b] ↔ t ⊆ w ∧ t ∉ b := by
  change (¬ (∃ x ∈ H, x ∈ t ∧ x ∉ w)) ∧ t ∉ b ↔ _
  constructor
  · intro h
    refine ⟨fun x hx => ?_, h.2⟩
    by_contra hn
    exact h.1 ⟨x, trans t ht hx, hx, hn⟩
  · intro h
    exact ⟨fun ⟨x, _, hx, hn⟩ => hn (h.1 hx), h.2⟩

theorem unbounded (d : U) (hd : d ∈ H) (he : ∀ x, x ∈ d ↔ x ∈ D) :
    ∃ a ∈ d, ∀ b ∈ d, ∃ t ∈ d, t ⊆ a ∧ t ∉ b := by
  have hw : w ∈ D := Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  refine ⟨w, (he _).mpr hw, ?_⟩
  intro b hb
  obtain ⟨t, ht, ht1⟩ := diagonal b (trans d hd hb)
  have hc : ∀ x ∈ [w, b], x ∈ D := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact hw
    · exact (he _).mp hb
  have hp := picked escape [w, b]
  exact ⟨_, (he _).mpr (closed escape [w, b] hc), (escape_iff _ _ hp.1).mp
    (hp.2 ⟨t, ht, (escape_iff _ _ ht).mpr ht1⟩)⟩

end ReflectiveSets

open ReflectiveSets

theorem OMA.solution : type_of% @OMA.S_mo_318879.main := by
  obtain ⟨d, hd, he⟩ := build D dc sub
  refine ⟨H, d, trans, cnt, (he _).mpr (Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩),
    ⟨extensional, foundation, hd, ?_, ?_, ?_⟩, unbounded d hd he⟩
  · intro x hx y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((he _).mp hx)
    apply (he y).mpr
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hn⟩, hy⟩))⟩
  · intro P
    obtain ⟨c, hc, h⟩ := build {x | x ∈ D ∧ P x} (dc.mono fun _ hx => hx.1)
      (fun x hx => sub x hx.1)
    exact ⟨c, hc, fun x => (h x).trans (and_congr (he x).symm Iff.rfl)⟩
  · intro p a ha hw
    exact ⟨pick p a, (he _).mpr (closed p a fun x hx => (he x).mp (ha x hx)),
      (picked p a).2 hw⟩
