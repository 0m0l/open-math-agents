import OMAStatements.S_mo_277239
import Mathlib

namespace OMA.MO277239

open OMA.S_mo_277239

instance (x y : P) : Decidable (P.le x y) := by unfold P.le; infer_instance

def hmap : P → P
  | .p0 => .p2
  | .p1 => .p2
  | .p2 => .p2
  | .p3 => .p3
  | .p4 => .p4

theorem le_hmap (x : P) : P.le x (hmap x) := by cases x <;> decide

theorem hmap_mono (x y : P) : P.le x y → P.le (hmap x) (hmap y) := by
  cases x <;> cases y <;> decide

theorem p2_le_hmap (x : P) : P.le P.p2 (hmap x) := by cases x <;> decide

theorem hmap_cont : Continuous hmap := by
  rw [continuous_def]
  intro s hs x hx y hxy
  exact hs (hmap x) hx (hmap y) (hmap_mono x y hxy)

def hmapC : C(P, P) := ⟨hmap, hmap_cont⟩

theorem one_ne_zero' : (1 : unitInterval) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val h)

noncomputable def H1 : ContinuousMap.Homotopy (ContinuousMap.id P) hmapC where
  toFun := fun q => if q.1 = 0 then q.2 else hmap q.2
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    have e : (fun q : unitInterval × P => if q.1 = 0 then q.2 else hmap q.2) ⁻¹' s =
        (Set.univ ×ˢ s) ∪ ({t : unitInterval | t ≠ 0} ×ˢ (hmap ⁻¹' s)) := by
      ext ⟨t, x⟩
      by_cases ht : t = 0
      · constructor
        · intro h
          have h' : x ∈ s := by
            have h2 : (if t = 0 then x else hmap x) ∈ s := h
            rw [if_pos ht] at h2
            exact h2
          exact Or.inl ⟨Set.mem_univ _, h'⟩
        · rintro (h | h)
          · show (if t = 0 then x else hmap x) ∈ s
            rw [if_pos ht]
            exact h.2
          · exact absurd ht h.1
      · constructor
        · intro h
          have h2 : (if t = 0 then x else hmap x) ∈ s := h
          rw [if_neg ht] at h2
          exact Or.inr ⟨ht, h2⟩
        · rintro (h | h)
          · show (if t = 0 then x else hmap x) ∈ s
            rw [if_neg ht]
            exact hs x h.2 (hmap x) (le_hmap x)
          · show (if t = 0 then x else hmap x) ∈ s
            rw [if_neg ht]
            exact h.2
    rw [e]
    exact (isOpen_univ.prod hs).union (isOpen_ne.prod (hmap_cont.isOpen_preimage s hs))
  map_zero_left := fun x => if_pos rfl
  map_one_left := fun x => if_neg one_ne_zero'

noncomputable def H2 : ContinuousMap.Homotopy hmapC (ContinuousMap.const P P.p2) where
  toFun := fun q => if q.1 = 1 then P.p2 else hmap q.2
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    by_cases h2 : P.p2 ∈ s
    · have e : (fun q : unitInterval × P => if q.1 = 1 then P.p2 else hmap q.2) ⁻¹' s =
          Set.univ := by
        ext ⟨t, x⟩
        constructor
        · intro _
          exact Set.mem_univ _
        · intro _
          show (if t = 1 then P.p2 else hmap x) ∈ s
          split_ifs
          · exact h2
          · exact hs P.p2 h2 (hmap x) (p2_le_hmap x)
      rw [e]
      exact isOpen_univ
    · have e : (fun q : unitInterval × P => if q.1 = 1 then P.p2 else hmap q.2) ⁻¹' s =
          {t : unitInterval | t ≠ 1} ×ˢ (hmap ⁻¹' s) := by
        ext ⟨t, x⟩
        by_cases ht : t = 1
        · constructor
          · intro h
            have h3 : (if t = 1 then P.p2 else hmap x) ∈ s := h
            rw [if_pos ht] at h3
            exact absurd h3 h2
          · intro h
            exact absurd ht h.1
        · constructor
          · intro h
            have h3 : (if t = 1 then P.p2 else hmap x) ∈ s := h
            rw [if_neg ht] at h3
            exact ⟨ht, h3⟩
          · intro h
            show (if t = 1 then P.p2 else hmap x) ∈ s
            rw [if_neg ht]
            exact h.2
      rw [e]
      exact isOpen_ne.prod (hmap_cont.isOpen_preimage s hs)
  map_zero_left := fun x => if_neg (fun h => one_ne_zero' h.symm)
  map_one_left := fun x => if_pos rfl

theorem contractible : ContractibleSpace P :=
  (contractible_iff_id_nullhomotopic P).mpr ⟨P.p2, ⟨H1.trans H2⟩⟩

theorem open4 : IsOpen ({P.p4} : Set P) := by
  intro x hx y hxy
  rw [Set.mem_singleton_iff] at hx ⊢
  subst hx
  revert hxy
  cases y <;> decide

theorem open3 : IsOpen ({P.p3} : Set P) := by
  intro x hx y hxy
  rw [Set.mem_singleton_iff] at hx ⊢
  subst hx
  revert hxy
  cases y <;> decide

theorem open1 : IsOpen ({P.p1}ᶜ : Set P) := by
  intro x hx y hxy hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  apply hx
  show x = P.p1
  revert hxy
  cases x <;> decide

theorem open0 : IsOpen ({P.p0}ᶜ : Set P) := by
  intro x hx y hxy hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  apply hx
  show x = P.p0
  revert hxy
  cases x <;> decide

theorem no_unit (m : P → P → P) (hm : Continuous (fun p : P × P => m p.1 p.2)) (e : P)
    (he : ∀ x : P, m e x = x ∧ m x e = x) : False := by
  have key : ∀ (U : Set P), IsOpen U → ∀ x y x' y' : P, P.le x x' → P.le y y' →
      m x y ∈ U → m x' y' ∈ U := by
    intro U hU x y x' y' hx hy hxy
    have hop : IsOpen ((fun p : P × P => m p.1 p.2) ⁻¹' U) := hU.preimage hm
    rw [isOpen_prod_iff] at hop
    obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := hop x y hxy
    exact hVW (Set.mk_mem_prod (hV x hxV x' hx) (hW y hyW y' hy))
  by_cases c : P.le e P.p3 ∧ P.le e P.p4
  · have a4 : m P.p3 P.p4 ∈ ({P.p4} : Set P) :=
      key _ open4 e P.p4 P.p3 P.p4 c.1 (Or.inl rfl) (he P.p4).1
    have a3 : m P.p3 P.p4 ∈ ({P.p3} : Set P) :=
      key _ open3 P.p3 e P.p3 P.p4 (Or.inl rfl) c.2 (he P.p3).2
    have e34 : P.p3 = P.p4 := (Set.mem_singleton_iff.mp a3).symm.trans (Set.mem_singleton_iff.mp a4)
    exact absurd e34 (by decide)
  · have c' : P.le P.p0 e ∧ P.le P.p1 e := by
      revert c
      cases e <;> decide
    have b1 : m P.p0 P.p1 = P.p1 := by
      by_contra hne
      have h1 : m e P.p1 ∈ ({P.p1}ᶜ : Set P) := key _ open1 P.p0 P.p1 e P.p1 c'.1 (Or.inl rfl) hne
      exact h1 (he P.p1).1
    have b0 : m P.p0 P.p1 = P.p0 := by
      by_contra hne
      have h1 : m P.p0 e ∈ ({P.p0}ᶜ : Set P) := key _ open0 P.p0 P.p1 P.p0 e (Or.inl rfl) c'.2 hne
      exact h1 (he P.p0).2
    exact absurd (b0.symm.trans b1) (by decide)

end OMA.MO277239

theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  refine ⟨OMA.MO277239.contractible, ?_⟩
  intro m hm e he
  exact OMA.MO277239.no_unit m hm e he
