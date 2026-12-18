import OMAStatements.S_mo_278607

/-!
The domain is the rank segment below omega plus omega. Membership in a set
is read after applying a permutation of the segment to its container. The
permutation exchanges the ordinal omega plus n with the singleton of the
ordinal omega plus n plus d, where d is zero or one. Both the permutation
and its inverse preserve boundedness in the finite rank stages. This makes
it possible to code arbitrary bounded subcollections and all the operations
of Zermelo set theory.

For d equal to one, ordinary rank decreases when following membership away
from an ordinal label. From a label, membership follows its unique successor
in the infinite chain. An internal set cannot contain a tail of the chain,
because its members have bounded ordinary rank. Thus every nonempty internal
set still has a membership-minimal element.
-/

namespace OMA.S_mo_278607

open scoped Ordinal

private noncomputable def level (n : ℕ) : Ordinal.{0} := Ordinal.omega0 + n

private theorem level_lt {m n : ℕ} : level m < level n ↔ m < n := by
  simp [level]

private def Bounded (x : ZFSet.{0}) : Prop :=
  ∃ n, x.rank < level n

private abbrev Domain := {x : ZFSet.{0} // Bounded x}

private noncomputable def label (n : ℕ) : ZFSet.{0} := (level n).toZFSet

private noncomputable def mate (d n : ℕ) : ZFSet.{0} := {label (n + d)}

private theorem rank_label (n : ℕ) : (label n).rank = level n := by
  simp [label]

private theorem rank_mate (d n : ℕ) : (mate d n).rank = level (n + d + 1) := by
  simp [mate, ZFSet.rank_singleton, rank_label, level, add_assoc]

private theorem label_injective : Function.Injective label := by
  intro m n h
  have hr : level m = level n := by simpa only [rank_label] using congrArg ZFSet.rank h
  have hlevel : StrictMono level := fun _ _ hlt => level_lt.mpr hlt
  exact hlevel.injective hr

private theorem mate_injective (d : ℕ) : Function.Injective (mate d) := by
  intro m n h
  have hm : m + d = n + d := label_injective (ZFSet.singleton_inj.mp h)
  omega

private theorem empty_mem_label (n : ℕ) : (∅ : ZFSet) ∈ label n := by
  rw [label, ← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
  have h : (0 : Ordinal) < Ordinal.omega0 := Ordinal.omega0_pos
  exact h.trans_le (by simp [level])

private theorem label_ne_empty (n : ℕ) : label n ≠ ∅ := by
  intro h
  simpa [h] using empty_mem_label n

private theorem label_ne_mate (d m n : ℕ) : label m ≠ mate d n := by
  intro h
  have hm : (∅ : ZFSet) ∈ mate d n := h ▸ empty_mem_label m
  exact label_ne_empty (n + d) (ZFSet.mem_singleton.mp hm).symm

/-- Exchange each ordinal label with the singleton of its designated successor. -/
private noncomputable def twist (d : ℕ) (x : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ n, label n = x then mate d h.choose
    else if h : ∃ n, mate d n = x then label h.choose else x

private theorem twist_label (d n : ℕ) : twist d (label n) = mate d n := by
  classical
  let h : ∃ i, label i = label n := ⟨n, rfl⟩
  rw [twist, dif_pos h, label_injective h.choose_spec]

private theorem twist_mate (d n : ℕ) : twist d (mate d n) = label n := by
  classical
  let h : ∃ i, mate d i = mate d n := ⟨n, rfl⟩
  rw [twist, dif_neg (fun ⟨i, hi⟩ => label_ne_mate d i n hi), dif_pos h,
    mate_injective d h.choose_spec]

private theorem twist_fixed {d : ℕ} {x : ZFSet.{0}}
    (ha : ¬∃ n, label n = x) (hb : ¬∃ n, mate d n = x) : twist d x = x := by
  classical
  simp [twist, ha, hb]

private theorem twist_involutive (d : ℕ) : Function.Involutive (twist d) := by
  intro x
  by_cases ha : ∃ n, label n = x
  · obtain ⟨n, rfl⟩ := ha
    rw [twist_label, twist_mate]
  by_cases hb : ∃ n, mate d n = x
  · obtain ⟨n, rfl⟩ := hb
    rw [twist_mate, twist_label]
  rw [twist_fixed ha hb, twist_fixed ha hb]

private theorem twist_small {x : ZFSet.{0}} {d n : ℕ}
    (hd : d ≤ 1) (hx : x.rank < level n) : (twist d x).rank < level (n + 2) := by
  by_cases ha : ∃ i, label i = x
  · obtain ⟨i, rfl⟩ := ha
    rw [rank_label, level_lt] at hx
    rw [twist_label, rank_mate, level_lt]
    omega
  by_cases hb : ∃ i, mate d i = x
  · obtain ⟨i, rfl⟩ := hb
    rw [rank_mate, level_lt] at hx
    rw [twist_mate, rank_label, level_lt]
    omega
  rw [twist_fixed ha hb]
  exact hx.trans (level_lt.mpr (by omega))

private theorem twist_bounded {d : ℕ} (hd : d ≤ 1) {x : ZFSet.{0}} :
    Bounded x → Bounded (twist d x) :=
  fun ⟨n, hn⟩ => ⟨n + 2, twist_small hd hn⟩

private theorem twist_low {d : ℕ} {x : ZFSet.{0}} (hx : x.rank < Ordinal.omega0) :
    twist d x = x := by
  have large (n : ℕ) : Ordinal.omega0 ≤ level n := by simp [level]
  apply twist_fixed
  · rintro ⟨n, rfl⟩
    exact (not_lt_of_ge (large n)) (by simpa [rank_label] using hx)
  · rintro ⟨n, rfl⟩
    exact (not_lt_of_ge (large (n + d + 1))) (by simpa [rank_mate] using hx)

private theorem twist_rank_le {d : ℕ} {x : ZFSet.{0}} (ha : ¬∃ n, label n = x) :
    (twist d x).rank ≤ x.rank := by
  by_cases hb : ∃ n, mate d n = x
  · obtain ⟨n, rfl⟩ := hb
    rw [twist_mate, rank_label, rank_mate]
    exact (level_lt.mpr (by omega)).le
  rw [twist_fixed ha hb]

private def Member (d : ℕ) (x y : Domain) : Prop := x.val ∈ twist d y.val

private theorem bounded_member {x y : ZFSet.{0}} (hy : Bounded y) (h : x ∈ y) :
    Bounded x :=
  ⟨hy.choose, (ZFSet.rank_lt_of_mem h).trans hy.choose_spec⟩

private theorem rank_bound_member {d : ℕ} (hd : d ≤ 1) (x : Domain) :
    ∃ n, ∀ z, Member d z x → z.val.rank < level n := by
  obtain ⟨n, hn⟩ := twist_bounded hd x.property
  exact ⟨n, fun z hz => (ZFSet.rank_lt_of_mem hz).trans hn⟩

/-- Every externally given predicate bounded by a finite stage has an internal code. -/
private theorem code {d : ℕ} (hd : d ≤ 1) (P : Domain → Prop)
    (n : ℕ) (hP : ∀ x, P x → x.val.rank < level n) :
    ∃ y, ∀ x, Member d x y ↔ P x := by
  let X := (ZFSet.vonNeumann (level n)).sep (fun x => ∃ h : Bounded x, P ⟨x, h⟩)
  have hX : Bounded X := by
    refine ⟨n + 1, lt_of_le_of_lt ?_ (level_lt.mpr (Nat.lt_succ_self n))⟩
    rw [← ZFSet.rank_vonNeumann (level n)]
    exact ZFSet.rank_mono (fun _ hx => (ZFSet.mem_sep.mp hx).1)
  refine ⟨⟨twist d X, twist_bounded hd hX⟩, fun x => ?_⟩
  change x.val ∈ twist d (twist d X) ↔ P x
  rw [twist_involutive]
  change x.val ∈ (ZFSet.vonNeumann (level n)).sep _ ↔ P x
  rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann]
  exact ⟨fun ⟨_, ⟨_, h⟩⟩ => h, fun h => ⟨hP _ h, x.property, h⟩⟩

private theorem choose_disjoint {d : ℕ} (hd : d ≤ 1) (x : Domain)
    (hne : ∀ y, Member d y x → ∃ z, Member d z y)
    (hdis : ∀ y z, Member d y x → Member d z x → y ≠ z →
      ∀ a, Member d a y → ¬Member d a z) :
    ∃ c, ∀ y, Member d y x → ∃ a, (Member d a y ∧ Member d a c) ∧
      ∀ b, Member d b y ∧ Member d b c → b = a := by
  classical
  choose f hf using hne
  obtain ⟨n, hn⟩ := twist_bounded hd x.property
  obtain ⟨c, hc⟩ := code hd (fun a => ∃ y h, f y h = a) (n + 2) (by
    rintro a ⟨y, hy, rfl⟩
    have hr : y.val.rank < level n := (ZFSet.rank_lt_of_mem hy).trans hn
    exact (ZFSet.rank_lt_of_mem (hf y hy)).trans (twist_small hd hr))
  refine ⟨c, fun y hy => ⟨f y hy, ⟨hf y hy, (hc _).mpr ⟨y, hy, rfl⟩⟩, ?_⟩⟩
  rintro b ⟨hby, hbc⟩
  obtain ⟨z, hz, rfl⟩ := (hc b).mp hbc
  by_cases heq : z = y
  · subst z
    rfl
  exact False.elim (hdis z y hz hy heq _ (hf z hz) hby)

private theorem standard_nat_bounded {o : Ordinal.{0}} (h : o < Ordinal.omega0) :
    Bounded o.toZFSet := by
  refine ⟨0, ?_⟩
  simpa [level] using h

private theorem infinity {d : ℕ} (hd : d ≤ 1) :
    ∃ i e : Domain, (∀ z, ¬Member d z e) ∧ Member d e i ∧
      ∀ x, Member d x i → ∃ s, Member d s i ∧
        ∀ z, Member d z s ↔ z = x ∨ Member d z x := by
  have hω : Bounded (Ordinal.omega0.{0}).toZFSet := by
    refine ⟨1, ?_⟩
    rw [Ordinal.rank_toZFSet, ← show level 0 = Ordinal.omega0 by simp [level]]
    exact level_lt.mpr Nat.zero_lt_one
  let i : Domain := ⟨twist d Ordinal.omega0.toZFSet, twist_bounded hd hω⟩
  have hi (z : Domain) : Member d z i ↔ z.val ∈ Ordinal.omega0.toZFSet := by
    change z.val ∈ twist d (twist d _) ↔ _
    rw [twist_involutive]
  let e : Domain := ⟨(0 : Ordinal).toZFSet, standard_nat_bounded Ordinal.omega0_pos⟩
  have he : twist d e.val = ∅ := by
    have hre : e.val.rank < Ordinal.omega0 := by simp [e]
    rw [twist_low hre, show e.val = ∅ by simp [e]]
  refine ⟨i, e, fun z hz => ?_, (hi e).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    Ordinal.omega0_pos), ?_⟩
  · simp [Member, he] at hz
  intro x hx
  obtain ⟨o, ho, ox⟩ := Ordinal.mem_toZFSet_iff.mp ((hi x).mp hx)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  let s : Domain := ⟨(↑(n + 1) : Ordinal).toZFSet,
    standard_nat_bounded (Ordinal.natCast_lt_omega0 (n + 1))⟩
  have hs : twist d s.val = s.val := twist_low (by
    change ((↑(n + 1) : Ordinal).toZFSet).rank < Ordinal.omega0
    rw [Ordinal.rank_toZFSet]
    exact Ordinal.natCast_lt_omega0 (n + 1))
  have hx' : twist d x.val = x.val := twist_low (by rw [← ox]; simp)
  refine ⟨s, (hi s).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.natCast_lt_omega0 (n + 1))), fun z => ?_⟩
  have hsucc : s.val = insert x.val x.val := by
    simp [s, Nat.cast_add, ← ox]
  change z.val ∈ twist d s.val ↔ z = x ∨ z.val ∈ twist d x.val
  rw [hs, hx', hsucc, ZFSet.mem_insert_iff, Subtype.ext_iff]

private theorem model {d : ℕ} (hd : d ≤ 1) : SecondOrderZermelo Domain (Member d) := by
  classical
  constructor
  · intro x y h
    apply Subtype.ext
    apply (twist_involutive d).injective
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let w : Domain := ⟨z, bounded_member (twist_bounded hd x.property) hz⟩
      exact (h w).mp hz
    · intro hz
      let w : Domain := ⟨z, bounded_member (twist_bounded hd y.property) hz⟩
      exact (h w).mpr hz
  · obtain ⟨e, he⟩ := code hd (fun _ => False) 0 (fun _ h => h.elim)
    exact ⟨e, fun z hz => (he z).mp hz⟩
  · intro x y
    obtain ⟨m, hm⟩ := x.property
    obtain ⟨n, hn⟩ := y.property
    apply code hd _ (max m n)
    rintro _ (rfl | rfl)
    · exact hm.trans_le (le_of_not_gt fun h => (not_lt_of_ge (le_max_left m n)) (level_lt.mp h))
    · exact hn.trans_le (le_of_not_gt fun h => (not_lt_of_ge (le_max_right m n)) (level_lt.mp h))
  · intro x
    obtain ⟨n, hn⟩ := rank_bound_member hd x
    apply code hd _ (n + 2)
    rintro z ⟨y, hy, hz⟩
    exact (ZFSet.rank_lt_of_mem hz).trans (twist_small hd (hn y hy))
  · intro x
    obtain ⟨n, hn⟩ := twist_bounded hd x.property
    apply code hd _ (n + 2)
    intro y hy
    have hsubset : twist d y.val ⊆ twist d x.val := by
      intro z hz
      let w : Domain := ⟨z, bounded_member (twist_bounded hd y.property) hz⟩
      exact hy w hz
    have hr := (ZFSet.rank_mono hsubset).trans_lt hn
    have h := twist_small hd hr
    rwa [twist_involutive] at h
  · exact infinity hd
  · intro x P
    obtain ⟨n, hn⟩ := rank_bound_member hd x
    exact code hd (fun z => Member d z x ∧ P z) n (fun z hz => hn z hz.1)
  · exact choose_disjoint hd

private noncomputable def chain (n : ℕ) : Domain :=
  ⟨label n, ⟨n + 1, by rw [rank_label, level_lt]; omega⟩⟩

private theorem member_chain (d n : ℕ) (z : Domain) :
    Member d z (chain n) ↔ z = chain (n + d) := by
  change z.val ∈ twist d (label n) ↔ _
  rw [twist_label, mate, ZFSet.mem_singleton]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem foundation : Foundation Domain (Member 1) := by
  classical
  intro x hx
  obtain ⟨N, hN⟩ := rank_bound_member (le_refl 1) x
  by_cases hchain : ∃ n, Member 1 (chain n) x
  · obtain ⟨n, hn⟩ := hchain
    by_contra hmin
    have hstep (k : ℕ) (hk : Member 1 (chain k) x) : Member 1 (chain (k + 1)) x := by
      by_contra hnext
      refine hmin ⟨chain k, hk, fun z hz hm => ?_⟩
      rw [(member_chain 1 k z).mp hm] at hz
      exact hnext hz
    have hall : ∀ k, Member 1 (chain (n + k)) x := by
      intro k
      induction k with
      | zero => exact hn
      | succ k ih => exact hstep (n + k) ih
    have h := hN _ (hall N)
    change (label (n + N)).rank < level N at h
    rw [rank_label, level_lt] at h
    omega
  · let R (x y : Domain) := x.val.rank < y.val.rank
    have hw : WellFounded R := InvImage.wf (fun z : Domain => z.val.rank) wellFounded_lt
    obtain ⟨y, hy, hmin⟩ := hw.has_min {y | Member 1 y x} hx
    refine ⟨y, hy, fun z hz hm => hmin z hz ?_⟩
    have hlabel : ¬∃ n, label n = y.val := by
      rintro ⟨n, hn⟩
      have hEq : chain n = y := Subtype.ext hn
      exact hchain ⟨n, hEq ▸ hy⟩
    exact (ZFSet.rank_lt_of_mem hm).trans_le (twist_rank_le hlabel)

private theorem local_foundation (D : Type 1) (E : D → D → Prop)
    (h : SecondOrderZermelo D E) :
    Foundation D E ↔ ∀ x : D, WellFounded (fun y z : {y : D // E y x} => E y.val z.val) := by
  classical
  constructor
  · intro hf x
    let r (y z : {y : D // E y x}) := E y.val z.val
    refine ⟨fun a => ?_⟩
    change Acc r a
    by_contra ha
    let S : Set {y : D // E y x} := {y | ¬Acc r y}
    let P (y : D) := ∃ hy : E y x, (⟨y, hy⟩ : {y : D // E y x}) ∈ S
    obtain ⟨p, hp⟩ := h.separation x P
    obtain ⟨m, hm, hmin⟩ := hf p ⟨a.val, (hp _).mpr ⟨a.property, a.property, ha⟩⟩
    obtain ⟨hmx, hms⟩ := (hp m).mp hm
    obtain ⟨_, hmS⟩ := hms
    change ¬Acc r (⟨m, hmx⟩ : {y : D // E y x}) at hmS
    apply hmS
    refine Acc.intro _ (fun z hz => ?_)
    by_contra hnz
    exact hmin z.val ((hp _).mpr ⟨z.property, z.property, hnz⟩) hz
  · intro hW x hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨m, _, hm⟩ := (hW x).has_min Set.univ ⟨⟨y, hy⟩, Set.mem_univ _⟩
    exact ⟨m.val, m.property, fun z hz => hm ⟨z, hz⟩ (Set.mem_univ _)⟩

end OMA.S_mo_278607

open OMA.S_mo_278607

theorem OMA.solution : type_of% @OMA.S_mo_278607.main := by
  refine ⟨local_foundation,
    ⟨Domain, Member 1, model (le_refl 1), foundation, ?_, chain, ?_, member_chain 1⟩,
    ⟨Domain, Member 0, model (Nat.zero_le 1), ?_, chain 0, member_chain 0 0⟩⟩
  · intro hw
    obtain ⟨m, hm, hmin⟩ := hw.has_min (Set.range chain) ⟨chain 0, 0, rfl⟩
    obtain ⟨n, rfl⟩ := hm
    exact hmin (chain (n + 1)) ⟨n + 1, rfl⟩ ((member_chain 1 n _).mpr rfl)
  · intro n k h
    exact label_injective (congrArg Subtype.val h)
  · intro hf
    have hself : Member 0 (chain 0) (chain 0) := (member_chain 0 0 _).mpr rfl
    obtain ⟨y, hy, hmin⟩ := hf (chain 0) ⟨chain 0, hself⟩
    have hy' := (member_chain 0 0 y).mp hy
    exact hmin (chain 0) hself (hy'.symm ▸ hself)
