import OMAStatements.S_mo_361038
import Mathlib

-- Problem: mo-361038
-- Upstream: https://mathoverflow.net/questions/361038
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361038
open OMA.S_mo_361038
universe v
variable {E : Type v} {φ : (E → Prop) → E → Prop}

lemma zero (h : IsSurjectiveCech φ) : φ emptySet = emptySet := by
  obtain ⟨X, hx⟩ := h.2.2 emptySet
  have he : X = emptySet := by
    funext a
    apply propext
    exact ⟨fun ha => hx ▸ h.1 X a ha, fun ha => False.elim ha⟩
  exact he ▸ hx

lemma mono (h : IsSurjectiveCech φ) (X Y : E → Prop) (s : SubSet X Y) :
    SubSet (φ X) (φ Y) := by
  have e : unionSet X Y = Y := by
    funext a
    exact propext ⟨fun ha => ha.elim (s a) id, Or.inr⟩
  have t := h.2.1 X Y
  rw [e] at t
  intro a ha
  rw [t]
  exact Or.inl ha

lemma single (em : LEM) (h : IsSurjectiveCech φ) (a : E) :
    φ (fun x => x = a) = (fun x => x = a) := by
  obtain ⟨X, hx⟩ := h.2.2 (fun x => x = a)
  have s := h.1 X
  rw [hx] at s
  rcases em (X a) with ha | ha
  · have e : X = (fun x => x = a) := by
      funext x
      exact propext ⟨s x, fun he => he.symm ▸ ha⟩
    rw [← e] at hx ⊢
    exact hx
  · have e : X = emptySet := by
      funext x
      apply propext
      exact ⟨fun ht => ha ((show x = a from s x ht) ▸ ht), fun ht => False.elim ht⟩
    rw [e, zero h] at hx
    exact False.elim (show emptySet a from hx.symm ▸ (show (fun x => x = a) a from rfl))

lemma fixed (em : LEM) (h : IsSurjectiveCech φ) (F : E → Prop) (hf : IsFiniteSet F) :
    φ F = F := by
  obtain ⟨L, hl⟩ := hf
  have e : F = fun a => a ∈ L := funext fun a => propext (hl a)
  rw [e]
  clear e hl
  induction L with
  | nil =>
    have t : (fun a : E => a ∈ ([] : List E)) = emptySet := by
      funext a
      simp [emptySet]
    rw [t, zero h]
  | cons a L ih =>
    have t : (fun x => x ∈ a :: L) = unionSet (fun x => x = a) (fun x => x ∈ L) :=
      funext fun _ => propext List.mem_cons
    rw [t, h.2.1, single em h, ih]

lemma restrictList (em : LEM) (X : E → Prop) (L : List E) :
    ∃ K : List E, ∀ x, (X x ∧ x ∈ L) ↔ x ∈ K := by
  induction L with
  | nil => exact ⟨[], fun _ => by simp⟩
  | cons a L ih =>
    obtain ⟨K, hk⟩ := ih
    rcases em (X a) with ha | ha
    · refine ⟨a :: K, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, ← hk]
      constructor
      · rintro ⟨hx, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hm⟩
      · rintro (rfl | hm)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hm.1, Or.inr hm.2⟩
    · refine ⟨K, fun x => ?_⟩
      rw [List.mem_cons, ← hk]
      exact ⟨fun ⟨hx, hm⟩ => ⟨hx, hm.resolve_left (fun e => ha (e ▸ hx))⟩,
        fun ⟨hx, hm⟩ => ⟨hx, Or.inr hm⟩⟩

lemma added (em : LEM) (h : IsSurjectiveCech φ) (X : E → Prop) (ne : φ X ≠ X) :
    ∃ a, φ X a ∧ ¬ X a := by
  rcases em (∃ a, φ X a ∧ ¬ X a) with he | he
  · exact he
  exfalso
  apply ne
  funext a
  exact propext ⟨fun ha => (em (X a)).resolve_right (fun hn => he ⟨a, ha, hn⟩), h.1 X a⟩

def bounded (X : Nat → Prop) := ∃ k : Nat, ∀ n, X n → n ≤ k

def close (X : Nat → Prop) (n : Nat) := X n ∨ ¬ bounded X

lemma exampleClosure (em : LEM) : IsCechClosure close ∧ IsNontrivial close ∧
    ∀ X, close (close X) = close X := by
  refine ⟨⟨fun _ _ => Or.inl, ?_, ?_⟩, ?_, ?_⟩
  · funext n
    exact propext ⟨fun h => h.elim id (fun hn => hn ⟨0, fun _ ht => False.elim ht⟩), Or.inl⟩
  · intro X Y
    funext n
    apply propext
    constructor
    · rintro ((hx | hy) | hu)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hy)
      rcases em (bounded X) with ⟨k, hk⟩ | hn
      · right
        right
        rintro ⟨l, hl⟩
        exact hu ⟨max k l, fun i hi => hi.elim
          (fun hx => le_trans (hk i hx) (le_max_left _ _))
          (fun hy => le_trans (hl i hy) (le_max_right _ _))⟩
      · exact Or.inl (Or.inr hn)
    · rintro ((hx | hx) | (hy | hy))
      · exact Or.inl (Or.inl hx)
      · exact Or.inr fun ⟨k, hk⟩ => hx ⟨k, fun i hi => hk i (Or.inl hi)⟩
      · exact Or.inl (Or.inr hy)
      · exact Or.inr fun ⟨k, hk⟩ => hy ⟨k, fun i hi => hk i (Or.inr hi)⟩
  · let X := fun n : Nat => 0 < n
    refine ⟨X, fun e => ?_⟩
    have h : close X 0 := Or.inr fun ⟨k, hk⟩ =>
      Nat.not_succ_le_self k (hk (k+1) (Nat.succ_pos k))
    rw [e] at h
    exact Nat.lt_irrefl 0 h
  · intro X
    funext n
    apply propext
    refine ⟨fun h => h.elim id (fun hn => Or.inr ?_), Or.inl⟩
    rintro ⟨k, hk⟩
    exact hn ⟨k, fun i hi => hk i (hi.resolve_right fun hu => hu ⟨k, hk⟩)⟩

end OMA.Aux_mo_361038

open OMA.S_mo_361038 OMA.Aux_mo_361038

theorem OMA.solution : type_of% @OMA.S_mo_361038.main := by
  refine ⟨?_, ?_, ?_, ?_, fun em => ⟨close, exampleClosure em⟩⟩
  · intro em E φ h
    refine ⟨⟨h.1, zero h, h.2.1⟩, mono h, fixed em h, ?_⟩
    rintro ⟨L, hl⟩ ⟨X, hn⟩
    obtain ⟨K, hk⟩ := restrictList em X L
    exact hn (fixed em h X ⟨K, fun x => by simpa only [hl x, and_true] using hk x⟩)
  · rintro em E φ h ⟨X, hn⟩
    constructor
    · intro hi
      obtain ⟨Y, hy⟩ := h.2.2 X
      apply hn
      rw [← hy, hi]
    · intro hi
      obtain ⟨a, ha, na⟩ := added em h X hn
      have e : unionSet X (fun x => x = a) = X := by
        apply hi
        rw [h.2.1, single em h]
        funext x
        exact propext ⟨fun hx => hx.elim id (fun he => he.symm ▸ ha), Or.inl⟩
      have t : unionSet X (fun x => x = a) a := Or.inr rfl
      rw [e] at t
      exact na t
  · rintro em φ h ⟨X, hn⟩
    obtain ⟨a, ha, na⟩ := added em h X hn
    let C := fun Y : Nat → Prop => fun n => ¬ Y n
    let D := fun Y => fun i => C Y i ∧ i ≠ a
    let F := fun Y => ¬ φ (D Y) a
    refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro hf
      exact hf (mono h X (D emptySet) (fun i hi => ⟨id, fun e => na (e ▸ hi)⟩) a ha)
    · have e : D univSet = emptySet := by
        funext n
        simp [D, C, univSet, emptySet]
      unfold F
      rw [e, zero h]
      exact id
    · intro Y Z s hy hz
      exact hy (mono h (D Z) (D Y) (fun i hi => ⟨fun yi => hi.1 (s i yi), hi.2⟩) a hz)
    · intro Y Z hy hz ht
      have s : SubSet (D (interSet Y Z)) (unionSet (D Y) (D Z)) := by
        intro i hi
        rcases em (Y i) with yi | yi
        · exact Or.inr ⟨fun zi => hi.1 ⟨yi, zi⟩, hi.2⟩
        · exact Or.inl ⟨yi, hi.2⟩
      have t := mono h _ _ s a ht
      rw [h.2.1] at t
      exact t.elim hy hz
    · rintro Y ⟨L, hl⟩
      obtain ⟨K, hk⟩ := restrictList em (fun i => i ≠ a) L
      have fin : IsFiniteSet (D Y) := by
        refine ⟨K, fun i => ?_⟩
        rw [← hk, ← hl]
        exact and_comm
      unfold F
      rw [fixed em h _ fin]
      exact fun t => t.2 rfl
    · obtain ⟨Y, hy⟩ := h.2.2 X
      refine ⟨C Y, ?_, ?_⟩
      · intro t
        have s : SubSet (D (C Y)) Y := fun i hi => (em (Y i)).resolve_right hi.1
        have ht := mono h _ _ s a t
        rw [hy] at ht
        exact na ht
      · intro fin
        have e : C (C Y) = Y := by
          funext i
          exact propext ⟨fun hi => (em (Y i)).resolve_right hi, fun yi ni => ni yi⟩
        have fy : IsFiniteSet (C (C Y)) := fin
        rw [e] at fy
        have eq := (fixed em h Y fy).symm.trans hy
        exact hn (by rw [← eq]; exact fixed em h Y fy)
  · intro dc em φ h X hn
    obtain ⟨f, hf, step⟩ := dc (Nat → Prop) (fun Y Z => φ Z = Y) h.2.2 X
    have nf : ∀ n, φ (f n) ≠ f n := by
      intro n
      induction n with
      | zero => rwa [hf]
      | succ n ih =>
        intro e
        have eq := e.symm.trans (step n)
        exact ih (by rw [← eq, e])
    refine ⟨f, hf, step, fun n => ⟨?_, ?_⟩, fun n fin => nf n (fixed em h _ fin)⟩
    · have t := h.1 (f (n+1))
      rwa [step n] at t
    · exact fun e => nf n (by rw [← e]; exact (step n).trans e.symm)
