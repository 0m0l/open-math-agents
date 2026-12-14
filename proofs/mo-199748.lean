import OMAStatements.S_mo_199748
import Mathlib

/-!
If s is a bisimulation equivalence, use its blocks as letters, a letter being true exactly on its
block: by induction on sentences related worlds satisfy the same sentences, and the letter of
the block of u separates u from every world outside the block. Conversely, if s is the modal
equivalence of some valuation and u s v, u R u', but no successor of v is equivalent to u', then
every successor w of v is separated from u' by a sentence true at u' and false at w; the finite
conjunction of these sentences is possible at u and not at v, a contradiction.
-/

open OMA.S_mo_199748 in
theorem OMA.solution : type_of% @OMA.S_mo_199748.main := by
  intro K _ R _ s
  constructor
  · rintro ⟨P, _, V, hV⟩ u v u' huv hR
    by_contra hno
    have htrue : ∀ x : K, Sat R V (Form.neg Form.fls) x :=
      fun x (h : Sat R V Form.fls x) => h
    have h1 : ∀ w : K, ∃ ψ : Form P, Sat R V ψ u' ∧ (R v w → ¬ Sat R V ψ w) := by
      intro w
      by_cases hw : R v w
      · have hns : ¬ s.r u' w := fun h => hno ⟨w, hw, h⟩
        rw [hV] at hns
        obtain ⟨φ, hφ⟩ := not_forall.mp hns
        by_cases h2 : Sat R V φ u'
        · exact ⟨φ, h2, fun _ h3 => hφ ⟨fun _ => h3, fun _ => h2⟩⟩
        · have h2' : Sat R V (Form.neg φ) u' := h2
          refine ⟨Form.neg φ, h2', fun _ h3 => ?_⟩
          have h3' : ¬ Sat R V φ w := h3
          exact hφ ⟨fun h4 => absurd h4 h2, fun h4 => absurd h4 h3'⟩
      · exact ⟨Form.neg Form.fls, htrue u', fun h => absurd h hw⟩
    choose ψ hψ using h1
    obtain ⟨L, hL⟩ : ∃ L : List K, ∀ w : K, w ∈ L :=
      ⟨(Set.finite_univ (α := K)).toFinset.toList, fun w => by simp⟩
    have conj : ∀ l : List K, ∃ Ψ : Form P,
        ∀ x : K, Sat R V Ψ x ↔ ∀ w ∈ l, Sat R V (ψ w) x := by
      intro l
      induction l with
      | nil =>
        exact ⟨Form.neg Form.fls, fun x => ⟨fun _ w hw => by simp at hw, fun _ => htrue x⟩⟩
      | cons a l ih =>
        obtain ⟨Ψ, hΨ⟩ := ih
        refine ⟨Form.and (ψ a) Ψ, fun x => ?_⟩
        show (Sat R V (ψ a) x ∧ Sat R V Ψ x) ↔ ∀ w ∈ a :: l, Sat R V (ψ w) x
        rw [hΨ x, List.forall_mem_cons]
    obtain ⟨Ψ, hΨ⟩ := conj L
    have hu : Sat R V (Form.neg (Form.box (Form.neg Ψ))) u := by
      show ¬ ∀ w', R u w' → ¬ Sat R V Ψ w'
      intro h
      exact h u' hR ((hΨ u').mpr (fun w _ => (hψ w).1))
    have hv : ¬ ∀ w', R v w' → ¬ Sat R V Ψ w' := ((hV u v).mp huv _).mp hu
    apply hv
    intro w' hw' hΨw'
    exact (hψ w').2 hw' ((hΨ w').mp hΨw' w' (hL w'))
  · intro hbis
    have key : ∀ φ : Form (Quotient s), ∀ u v : K, s.r u v →
        (Sat R (fun p w => Quotient.mk s w = p) φ u ↔
          Sat R (fun p w => Quotient.mk s w = p) φ v) := by
      intro φ
      induction φ with
      | var p =>
        intro u v huv
        have e : Quotient.mk s u = Quotient.mk s v := Quotient.sound huv
        show (Quotient.mk s u = p) ↔ (Quotient.mk s v = p)
        rw [e]
      | fls =>
        intro u v _
        exact Iff.rfl
      | neg φ ih =>
        intro u v huv
        exact not_congr (ih u v huv)
      | and φ ψ ih1 ih2 =>
        intro u v huv
        exact and_congr (ih1 u v huv) (ih2 u v huv)
      | box φ ih =>
        intro u v huv
        show (∀ w', R u w' → Sat R (fun p w => Quotient.mk s w = p) φ w') ↔
          (∀ w', R v w' → Sat R (fun p w => Quotient.mk s w = p) φ w')
        constructor
        · intro h w' hw'
          obtain ⟨u', hu', hs⟩ := hbis v u w' (s.iseqv.symm huv) hw'
          exact (ih w' u' hs).mpr (h u' hu')
        · intro h w' hw'
          obtain ⟨v', hv', hs⟩ := hbis u v w' huv hw'
          exact (ih w' v' hs).mpr (h v' hv')
    refine ⟨Quotient s, inferInstance, fun p w => Quotient.mk s w = p, fun u v =>
      ⟨fun huv φ => key φ u v huv, fun h => ?_⟩⟩
    have h1 : Quotient.mk s v = Quotient.mk s u := (h (Form.var (Quotient.mk s u))).mp rfl
    exact s.iseqv.symm (Quotient.exact h1)
