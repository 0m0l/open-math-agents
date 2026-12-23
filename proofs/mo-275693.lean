import OMAStatements.S_mo_275693
import Mathlib

-- Problem: mo-275693
-- Upstream: https://mathoverflow.net/questions/275693
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_275693

namespace OMA.Aux_mo_275693

def project (X : PointedSet) (p q : Nat) (a : GammaFilt X p q) : DpSimplex X p q :=
  if h : a.1.val = p then cast (congrArg (fun k => DpSimplex X k q) h) a.2
  else dpPt X p q

lemma lower {X : PointedSet} {p q : Nat} (a : GammaFilt X p q) (h : a.1.val < p) :
    project X p q a = dpPt X p q :=
  dif_neg (Nat.ne_of_lt h)

lemma top (X : PointedSet) (p q : Nat) (y : DpSimplex X p q) :
    project X p q ⟨⟨p, Nat.lt_succ_self p⟩, y⟩ = y := by
  simp [project]

lemma vanish {n : Nat} (H : BarrattEcclesHomology n) (p : Nat) (hp : 1 ≤ p) :
    ∀ i, i < n * p → H.H_smash p i := by
  induction p, hp using Nat.le_induction with
  | base => simpa using H.base_vanish
  | succ p hp ih =>
    intro i hi
    rw [Nat.mul_succ] at hi
    have step : ∀ a b, a + b ≤ i → H.H_smash p a ∨ H.H_smash 1 b := by
      intro a b hab
      by_cases ha : a < n * p
      · exact Or.inl (ih a ha)
      · exact Or.inr (H.base_vanish b (by omega))
    exact H.kunneth_step p i hp (fun a b h => step a b (by omega))
      (fun a b h => step a b (by omega))

lemma extended {n : Nat} (H : BarrattEcclesHomology n) (p i : Nat)
    (hp : 1 ≤ p) (hi : i < n * p) : H.H_Dp p i :=
  H.serre_converge p i fun s t h =>
    H.e2_from_coeff p s t (vanish H p hp t (by omega))

end OMA.Aux_mo_275693

open OMA.Aux_mo_275693

theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X p q hp hx z
    refine Quot.inductionOn z ?_
    rintro ⟨w, _ | t⟩
    · exact Quot.sound (DpRel.base w (fun _ => Perm.id p))
    · exact False.elim (t.property ⟨0, hp⟩ (hx _))
  · intro X p q _
    have sound : ∀ a b, FiltQuotRel X p q a b → project X p q a = project X p q b := by
      intro a b h
      cases h with
      | collapse_lower b ha hb => exact (lower a ha).trans (lower b hb).symm
      | collapse_to_top_pt ha => exact (lower a ha).trans (top X p q _).symm
    let g : DpSimplex X p q → FiltQuot X p q :=
      fun y => Quot.mk (FiltQuotRel X p q) ⟨⟨p, Nat.lt_succ_self p⟩, y⟩
    refine ⟨Quot.lift (project X p q) sound, g, ?_, top X p q⟩
    intro x
    refine Quot.inductionOn x ?_
    rintro a
    change g (project X p q a) = Quot.mk (FiltQuotRel X p q) a
    by_cases h : a.1.val < p
    · rw [lower a h]
      exact (Quot.sound (FiltQuotRel.collapse_to_top_pt a h)).symm
    · obtain ⟨⟨k, hk⟩, y⟩ := a
      change ¬ k < p at h
      have he : k = p := by omega
      subst k
      rw [top]
  · intro C n p hc
    have bound : ∀ e : Fin p → C.Cell, n * p ≤ finSum (fun i => C.dim (e i)) := by
      induction p with
      | zero => intro e; simp [finSum]
      | succ p ih =>
        intro e
        rw [Nat.mul_succ, Nat.add_comm, finSum]
        exact Nat.add_le_add (hc _) (ih (fun i => e i.succ))
    exact ⟨bound, fun c => (bound c.2).trans (Nat.le_add_left _ _)⟩
  · intro n H p i hp hi
    exact ⟨vanish H p hp i hi, extended H p i hp hi⟩
  · intro n H F _
    have rel : ∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i := by
      intro p i hp hi
      induction p, hp using Nat.le_induction with
      | base => exact F.rel_base i
      | succ p hp ih =>
        apply F.les_step p i hp ih
        apply extended H _ _ (by omega)
        rw [Nat.mul_comm] at hi
        exact lt_of_lt_of_le hi (Nat.mul_le_mul_left n (by omega))
    exact ⟨rel, fun i hi => F.colimit_step i (fun p hp => rel p i hp hi)⟩
  · intro n p
    refine ⟨fun _ => Nat.le_refl n, fun _ => (), ?_⟩
    change finSum (p := p) (fun _ => n) = n * p
    induction p with
    | zero => simp [finSum]
    | succ p ih => rw [finSum, ih, Nat.mul_succ, Nat.add_comm]
