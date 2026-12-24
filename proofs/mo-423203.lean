import OMAStatements.S_mo_423203
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_423203 in
open scoped ZeroObject in
/-- Induct on length: add a dead summand T mapping onto the last term (coordinates), making the last differential epi, then truncate at its kernel, which lies one level up; at length one the row is single K. -/
theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct hdir X p hlen hval
  have mono : ∀ (V W : C → Prop), (∀ Z, V Z → W Z) → ∀ {Z : C} (p : Row C Z),
      valid V p → valid W p := by
    intro V W h Z p
    induction p with
    | nil => intro _; trivial
    | snoc p d ih =>
      intro hv
      obtain ⟨h1, h2, h3⟩ := hv
      exact ⟨ih h1, h _ h2, h3⟩
  have fitsc : ∀ {L M N : C} (p : Row C L) (x : L ⟶ M) (y : L ⟶ N),
      (∀ (W : C) (a : W ⟶ L), a ≫ x = 0 → a ≫ y = 0) → fits p x → fits p y := by
    intro L M N p x y h hf
    cases p with
    | nil => trivial
    | snoc q a => exact h _ a hf
  have key : ∀ j i : ℕ, i + j = n → ∀ (Z : C) (p : Row C Z), length p = j + 1 →
      valid (G.V i) p → ∃ K, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
    intro j
    induction j with
    | zero =>
      intro i hi Z p hl hv
      cases p with
      | nil => simp [length] at hl
      | snoc q d =>
        cases q with
        | snoc q' d' => simp [length] at hl
        | nil =>
          obtain ⟨-, hZ, -⟩ := hv
          have hin : i = n := by omega
          subst hin
          refine ⟨Z, hZ, ⟨eqToIso ?_⟩⟩
          have : d = 0 := (isZero_zero C).eq_of_src d 0
          rw [this]
          rfl
    | succ j ih =>
      intro i hi Z p hl hv
      cases p with
      | nil => simp [length] at hl
      | snoc q e =>
        cases q with
        | nil => simp [length] at hl
        | snoc p' d =>
          obtain ⟨⟨hp', hA, hfit⟩, hB, hde⟩ := hv
          have hde' : d ≫ e = 0 := hde
          obtain ⟨T, hT, hdead, u, hu⟩ := G.coordinates i (by omega) Z hB
          have hE : Epi (biprod.desc e u) := epi_of_epi_fac (biprod.inr_desc e u)
          have hcomp : (d ≫ biprod.inl) ≫ biprod.desc e u = 0 := by simp [hde']
          let k := kernel.lift (biprod.desc e u) (d ≫ biprod.inl) hcomp
          have hk : k ≫ kernel.ι _ = d ≫ biprod.inl := kernel.lift_ι _ _ _
          have vT : valid (fun _ => True) ((p'.snoc d).snoc e) :=
            mono _ _ (fun _ _ => trivial) _ ⟨⟨hp', hA, hfit⟩, hB, hde⟩
          obtain ⟨φ1⟩ := G.add p' d e u hdead vT
          have vT2 : valid (fun _ => True) ((p'.snoc (d ≫ biprod.inl)).snoc (biprod.desc e u)) := by
            refine ⟨⟨mono _ _ (fun _ _ => trivial) _ hp', trivial, ?_⟩, trivial, hcomp⟩
            exact fitsc p' d _ (fun W a ha => by rw [← Category.assoc, ha, zero_comp]) hfit
          obtain ⟨φ2⟩ := G.truncate p' (d ≫ biprod.inl) (biprod.desc e u) k hE vT2 hk
          have hv' : valid (G.V (i+1)) (p'.snoc k) := by
            refine ⟨mono _ _ (G.next i) _ hp',
              G.ker (i+1) _ _ _ (G.sum (i+1) _ _ (G.next i _ hA) hT) (G.next i _ hB) hE, ?_⟩
            refine fitsc p' d k (fun W a ha => ?_) hfit
            rw [← cancel_mono (kernel.ι (biprod.desc e u)), Category.assoc, hk, zero_comp,
              ← Category.assoc, ha, zero_comp]
          obtain ⟨K, hK, ⟨ψ⟩⟩ := ih (i+1) (by omega) _ (p'.snoc k)
            (by simp only [length] at hl ⊢; omega) hv'
          exact ⟨K, hK, ⟨φ1 ≪≫ φ2 ≪≫ ψ⟩⟩
  obtain ⟨K, hK, ⟨φ⟩⟩ := key n 0 (by simp) X p hlen hval
  obtain ⟨l, ⟨ψ⟩⟩ := hdir K hK
  exact ⟨K, l, hK, ⟨φ⟩, ⟨φ ≪≫ ψ⟩⟩
