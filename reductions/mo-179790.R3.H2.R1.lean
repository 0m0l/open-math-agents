import OMAReductions.R_mo_179790_R3

-- Reduction mo-179790.R3.H2.R1 of step mo-179790.R3.H2
-- Credit: @qixingyiguan

/-!
Only the second-coordinate outputs of the slice fixed points need to
admit a monotone selection. If fixed points lift along comparisons,
greatest slice fixed points supply such a selection. If lifting fails,
iteration in the upper slice yields an infinite strictly increasing orbit.
-/

namespace OMA.R_mo_179790_R3_H2_R1

open OMA.S_mo_179790

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Upward lifting with no greatest element in at least one fixed-point fiber. -/
def H1 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
    ¬ Std.Total (α := P) (· ≤ ·) → ¬ Std.Total (α := Q) (· ≤ ·) → FPP P → FPP Q →
    ∀ F : P × Q →o P × Q, ¬ (∃ g : Q →o Q, ∀ q, ∃ p, F (p, q) = (p, g q)) → (∀ q r : Q, q ≤ r → ∀ p : P, (F (p, q)).1 = p →
      ∃ x : P, p ≤ x ∧ (F (x, r)).1 = x) →
      (∃ q, ¬ (∃ x : P, (F (x, q)).1 = x ∧ ∀ p : P, (F (p, q)).1 = p → p ≤ x)) → ∃ z, F z = z

/-- An infinite ascending orbit in a slice, starting at a fixed point
of a lower slice with no fixed point above it in the upper slice. -/
def H2 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
    ¬ Std.Total (α := P) (· ≤ ·) → ¬ Std.Total (α := Q) (· ≤ ·) → FPP P → FPP Q →
    ∀ F : P × Q →o P × Q, ¬ (∃ g : Q →o Q, ∀ q, ∃ p, F (p, q) = (p, g q)) →
      ∀ q r : Q, q ≤ r → ∀ p : P, (F (p, q)).1 = p →
      (∀ x : P, p ≤ x → (F (x, r)).1 ≠ x) →
      StrictMono (fun n : ℕ => (fun x : P => (F (x, r)).1)^[n] p) →
      ∃ z, F z = z

lemma choose_outputs (F : P × Q →o P × Q) (lift : (∀ q r : Q, q ≤ r → ∀ p : P, (F (p, q)).1 = p →
      ∃ x : P, p ≤ x ∧ (F (x, r)).1 = x))
    (great : ∀ q, (∃ x : P, (F (x, q)).1 = x ∧ ∀ p : P, (F (p, q)).1 = p → p ≤ x)) : (∃ g : Q →o Q, ∀ q, ∃ p, F (p, q) = (p, g q)) := by
  let s : Q → P := fun q => (great q).choose
  have fixed (q : Q) : (F (s q, q)).1 = s q := (great q).choose_spec.1
  have mono : Monotone s := by
    intro q r h
    obtain ⟨x, hx, hfix⟩ := lift q r h (s q) (fixed q)
    exact hx.trans ((great r).choose_spec.2 x hfix)
  let g : Q →o Q :=
    ⟨fun q => (F (s q, q)).2, fun q r h =>
      (Prod.le_def.mp (F.monotone (show (s q, q) ≤ (s r, r) from ⟨mono h, h⟩))).2⟩
  exact ⟨g, fun q => ⟨s q, Prod.ext (fixed q) rfl⟩⟩

lemma ascending_orbit (f : P → P) (mono : Monotone f) (p : P) (start : p ≤ f p)
    (avoid : ∀ x, p ≤ x → f x ≠ x) : StrictMono (fun n : ℕ => f^[n] p) := by
  have step (n : ℕ) : p ≤ f^[n] p ∧ f^[n] p ≤ f (f^[n] p) := by
    induction n with
    | zero => exact ⟨le_rfl, start⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans ih.2, mono ih.2⟩
  apply strictMono_nat_of_lt_succ
  intro n
  change f^[n] p < f^[n.succ] p
  rw [Function.iterate_succ_apply']
  exact lt_of_le_of_ne (step n).2 (Ne.symm (avoid _ (step n).1))

theorem main : H1 → H2 → OMA.R_mo_179790_R3.H2 := by
  intro h₁ h₂ P Q _ _ ntP ntQ hp hq F
  by_cases choice : (∃ g : Q →o Q, ∀ q, ∃ p, F (p, q) = (p, g q))
  · obtain ⟨g, hg⟩ := choice
    obtain ⟨q, hfix⟩ := hq g
    obtain ⟨p, he⟩ := hg q
    exact ⟨(p, q), by rw [he, hfix]⟩
  by_cases lift : (∀ q r : Q, q ≤ r → ∀ p : P, (F (p, q)).1 = p →
      ∃ x : P, p ≤ x ∧ (F (x, r)).1 = x)
  · apply h₁ P Q ntP ntQ hp hq F choice lift
    exact not_forall.mp (fun great => choice (choose_outputs F lift great))
  push Not at lift
  obtain ⟨q, r, hqr, p, hpq, avoid⟩ := lift
  apply h₂ P Q ntP ntQ hp hq F choice q r hqr p hpq avoid
  refine ascending_orbit _ ?_ p ?_ avoid
  · intro x y h
    exact (Prod.le_def.mp (F.monotone (show (x, r) ≤ (y, r) from ⟨h, le_rfl⟩))).1
  · exact le_trans hpq.ge (Prod.le_def.mp (F.monotone (show (p, q) ≤ (p, r) from ⟨le_rfl, hqr⟩))).1

end OMA.R_mo_179790_R3_H2_R1
