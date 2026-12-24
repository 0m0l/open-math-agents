import OMAStatements.S_mo_382205
import Mathlib

namespace OMA.W382205
open OMA.S_mo_382205

variable {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L]

theorem ext_le (x y : L) (h : ∀ p : {p : L // SupIrred p}, (p : L) ≤ x → (p : L) ≤ y) : x ≤ y := by
  classical
  cases nonempty_fintype L
  rw [← (OrderIso.lowerSetSupIrred (α := L)).le_iff_le]
  intro p hp
  exact h p hp

theorem exists_of_lower (S : Set {p : L // SupIrred p}) (hS : IsLowerSet S) :
    ∃ y : L, ∀ p : {p : L // SupIrred p}, (p : L) ≤ y ↔ p ∈ S := by
  classical
  cases nonempty_fintype L
  refine ⟨(OrderIso.lowerSetSupIrred (α := L)).symm ⟨S, hS⟩, fun p => ?_⟩
  have h : (OrderIso.lowerSetSupIrred (α := L)) ((OrderIso.lowerSetSupIrred (α := L)).symm ⟨S, hS⟩) = ⟨S, hS⟩ :=
    OrderIso.apply_symm_apply _ _
  constructor
  · intro hp
    have : p ∈ (OrderIso.lowerSetSupIrred (α := L)) ((OrderIso.lowerSetSupIrred (α := L)).symm ⟨S, hS⟩) := hp
    rw [h] at this
    exact this
  · intro hp
    have : p ∈ (OrderIso.lowerSetSupIrred (α := L)) ((OrderIso.lowerSetSupIrred (α := L)).symm ⟨S, hS⟩) := by
      rw [h]; exact hp
    exact this

omit [BoundedOrder L] [Finite L] in
theorem prime (p : {p : L // SupIrred p}) (x y : L) (h : (p : L) ≤ x ⊔ y) :
    (p : L) ≤ x ∨ (p : L) ≤ y := p.2.supPrime.2 h

omit [BoundedOrder L] [Finite L] in
theorem anti {lo hi : L} (hB : BooleanInterval lo hi) (p q : {p : L // SupIrred p})
    (hp : (p : L) ≤ hi) (hp' : ¬ (p : L) ≤ lo) (hq : (q : L) ≤ hi) (hq' : ¬ (q : L) ≤ lo)
    (hpq : (p : L) ≤ q) : (q : L) ≤ p := by
  obtain ⟨y, hy1, hy2⟩ := hB.2 (lo ⊔ p) le_sup_left (sup_le hB.1 hp)
  rw [← hy2] at hq
  rcases prime q _ _ hq with h | h
  · rcases prime q _ _ h with h | h
    · exact absurd h hq'
    · exact h
  · exfalso
    apply hp'
    rw [← hy1]
    exact le_inf le_sup_right (hpq.trans h)

theorem bool {lo hi : L} (hle : lo ≤ hi)
    (hA : ∀ p q : {p : L // SupIrred p}, (p : L) ≤ hi → ¬ (p : L) ≤ lo → (q : L) ≤ hi →
      ¬ (q : L) ≤ lo → (p : L) ≤ q → (q : L) ≤ p) : BooleanInterval lo hi := by
  refine ⟨hle, fun x hx1 hx2 => ?_⟩
  obtain ⟨y, hy⟩ := exists_of_lower (L := L)
    {r | (r : L) ≤ lo ∨ ((r : L) ≤ hi ∧ ¬ (r : L) ≤ x)} (by
      intro r r' hr' hr
      have hr'' : (r' : L) ≤ r := hr'
      rcases hr with hr | ⟨hr1, hr2⟩
      · exact Or.inl (hr''.trans hr)
      · by_cases h : (r' : L) ≤ lo
        · exact Or.inl h
        · refine Or.inr ⟨hr''.trans hr1, fun h2 => hr2 ?_⟩
          exact (hA r' r (hr''.trans hr1) h hr1 (fun h3 => hr2 (h3.trans hx1)) hr'').trans h2)
  refine ⟨y, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · apply ext_le
    intro p hp
    rcases (hy p).1 (hp.trans inf_le_right) with h | ⟨_, h⟩
    · exact h
    · exact absurd (hp.trans inf_le_left) h
  · refine le_inf hx1 (ext_le _ _ fun p hp => (hy p).2 (Or.inl hp))
  · refine sup_le hx2 (ext_le _ _ fun p hp => ?_)
    rcases (hy p).1 hp with h | ⟨h, _⟩
    · exact h.trans hle
    · exact h
  · apply ext_le
    intro p hp
    by_cases h : (p : L) ≤ x
    · exact h.trans le_sup_left
    · exact ((hy p).2 (Or.inr ⟨hp, h⟩)).trans le_sup_right

/-- the canonical lower endpoint -/
theorem exists_lo (a : L) : ∃ lo : L, lo ≤ a ∧ ∀ p : {p : L // SupIrred p}, (p : L) ≤ lo ↔
    ((p : L) ≤ a ∧ ¬ Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) p) := by
  obtain ⟨y, hy⟩ := exists_of_lower (L := L)
    {r | (r : L) ≤ a ∧ ¬ Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) r} (by
      intro r r' hr' hr
      have hr'' : (r' : L) ≤ r := hr'
      refine ⟨hr''.trans hr.1, fun hm => hr.2 ?_⟩
      have h1 : r ≤ r' := hm.2 hr.1 hr'
      have : r = r' := le_antisymm h1 hr'
      rw [this]; exact hm)
  exact ⟨y, ext_le _ _ fun p hp => ((hy p).1 hp).1, hy⟩

omit [BoundedOrder L] [Finite L] in
theorem max_of (a lo : L) (hlo : ∀ p : {p : L // SupIrred p}, (p : L) ≤ lo ↔
    ((p : L) ≤ a ∧ ¬ Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) p))
    (p : {p : L // SupIrred p}) (hp : (p : L) ≤ a) (hp' : ¬ (p : L) ≤ lo) :
    Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) p := by
  by_contra h
  exact hp' ((hlo p).2 ⟨hp, h⟩)

theorem bool_lo (a lo : L) (hle : lo ≤ a) (hlo : ∀ p : {p : L // SupIrred p}, (p : L) ≤ lo ↔
    ((p : L) ≤ a ∧ ¬ Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) p)) :
    BooleanInterval lo a := by
  apply bool hle
  intro p q hp hp' hq hq' hpq
  exact (max_of a lo hlo p hp hp').2 hq hpq

omit [BoundedOrder L] [Finite L] in
theorem exists_gt (a : L) (p : {p : L // SupIrred p}) (hp : (p : L) ≤ a)
    (h : ¬ Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) p) :
    ∃ r : {r : L // SupIrred r}, (r : L) ≤ a ∧ (p : L) ≤ r ∧ ¬ (r : L) ≤ p := by
  by_contra hcon
  apply h
  refine ⟨hp, fun y hy hpy => ?_⟩
  by_contra hn
  exact hcon ⟨y, hy, hpy, hn⟩

end OMA.W382205

open OMA.S_mo_382205 OMA.W382205 in
theorem OMA.solution : type_of% @OMA.S_mo_382205.main := by
  intro L _ _ _ a
  obtain ⟨lo0, hle0, hlo0⟩ := exists_lo a
  have hB0 := bool_lo a lo0 hle0 hlo0
  constructor
  · intro hL
    refine ⟨lo0, hB0, ?_⟩
    intro lo' hi' hB' h1 h2
    have e1 : lo' = lo0 := by
      refine le_antisymm h1 (ext_le _ _ fun p hp => ?_)
      obtain ⟨hpa, hpm⟩ := (hlo0 p).1 hp
      obtain ⟨r, hra, hpr, hrp⟩ := exists_gt a p hpa hpm
      by_contra hpl
      exact hrp (anti hB' p r (hpa.trans h2) hpl (hra.trans h2) (fun h => hpl (hpr.trans h)) hpr)
    refine ⟨e1, le_antisymm (ext_le _ _ fun p hp => ?_) h2⟩
    obtain ⟨q, hqm, hpq | hqp⟩ := hL p
    · have : (p : L) ≤ q := hpq
      exact this.trans hqm.1
    · have hqp' : (q : L) ≤ p := hqp
      have hql : ¬ (q : L) ≤ lo' := by
        rw [e1]; intro h; exact ((hlo0 q).1 h).2 hqm
      have := anti hB' q p (hqm.1.trans h2) hql hp (fun h => hql (hqp'.trans h)) hqp'
      exact this.trans hqm.1
  · rintro ⟨lo, hB, hmax⟩ p
    have e1 : lo0 = lo := by
      refine (hmax lo0 a hB0 (ext_le _ _ fun q hq => ?_) le_rfl).1
      obtain ⟨hqa, hqm⟩ := (hlo0 q).1 hq
      obtain ⟨r, hra, hqr, hrq⟩ := exists_gt a q hqa hqm
      by_contra hql
      exact hrq (anti hB q r hqa hql hra (fun h => hql (hqr.trans h)) hqr)
    subst e1
    by_contra hcon
    have hinc : ∀ q : {q : L // SupIrred q},
        Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) q → ¬ (p : L) ≤ q ∧ ¬ (q : L) ≤ p := by
      intro q hq
      exact ⟨fun h => hcon ⟨q, hq, Or.inl h⟩, fun h => hcon ⟨q, hq, Or.inr h⟩⟩
    have hpa : ¬ (p : L) ≤ a := by
      intro h
      obtain ⟨q, hpq, hq⟩ := Finite.exists_le_maximal (p := fun r : {r : L // SupIrred r} => (r : L) ≤ a) h
      exact (hinc q hq).1 hpq
    obtain ⟨x, hxp, hx⟩ := Finite.exists_le_minimal
      (p := fun r : {r : L // SupIrred r} => (r : L) ≤ p ∧ ¬ (r : L) ≤ a) (a := p) ⟨le_rfl, hpa⟩
    have hBig : BooleanInterval lo0 (a ⊔ x) := by
      apply bool (hle0.trans le_sup_left)
      have key : ∀ r : {r : L // SupIrred r}, (r : L) ≤ a ⊔ x → ¬ (r : L) ≤ lo0 →
          Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) r ∨ r = x := by
        intro r hr hr'
        rcases prime r _ _ hr with h | h
        · exact Or.inl (max_of a lo0 hlo0 r h hr')
        · by_cases hra : (r : L) ≤ a
          · exact Or.inl (max_of a lo0 hlo0 r hra hr')
          · right
            have h3 : x ≤ r := hx.2 ⟨h.trans hx.1.1, hra⟩ h
            exact le_antisymm h h3
      intro r s hr hr' hs hs' hrs
      rcases key r hr hr' with h1 | h1 <;> rcases key s hs hs' with h2 | h2
      · exact h1.2 h2.1 hrs
      · subst h2
        exact absurd (hrs.trans hx.1.1) (hinc r h1).2
      · subst h1
        exact absurd (hrs.trans h2.1) hx.1.2
      · exact (congrArg Subtype.val h2).le.trans (congrArg Subtype.val h1).ge
    have := (hmax lo0 (a ⊔ x) hBig le_rfl le_sup_left).2
    exact hx.1.2 (this ▸ le_sup_right)
