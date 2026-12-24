import OMAStatements.S_mo_389731
import Mathlib.Tactic.Abel

open OMA.S_mo_389731

namespace OperadAux

lemma preserveNeg {M : Type} [AddCommGroup M] (F : M → M)
    (h : ∀ a b, F (a + b) = F a + F b) (x : M) : F (-x) = -F x := by
  have hz : F 0 = 0 := by
    apply add_left_cancel (a := F 0)
    rw [← h, zero_add, add_zero]
  apply add_left_cancel (a := F x)
  rw [← h, add_neg_cancel, hz, add_neg_cancel]

end OperadAux

theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M _ _ HO e c HM L R op bim
  obtain ⟨_, he, _, _, hc, ca, ce, ec⟩ := op
  obtain ⟨hm, _, la, ra, _, hl, hr, ll, rl, rr, le, re⟩ := bim
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k l i j f g hf hg hi hj
    exact ⟨hc k l i f g hf hg hi, Nat.add_le_add hi hj⟩
  · intro k l i j r f g h hf hg hi hj
    rw [ca k l i j f g h hf hg hi hj, Nat.add_assoc]
  · intro i f
    rw [ce, Nat.zero_add]
  · intro k i f hf hi
    rw [ec k i f hf hi, Nat.add_zero]
  · intro k l i j r f g x hf hg hi hj
    rw [ll k l i j f g x hf hg hi hj, Nat.add_assoc]
  · intro k l i j r f x g hf hx hi hj
    rw [rl k l i j f x g hf hx hi hj, Nat.add_assoc]
  · intro k l i j r x g h hx hg hi hj
    rw [rr k l i j x g h hx hg hi hj, Nat.add_assoc]
  · intro i x
    rw [le, Nat.zero_add]
  · intro k i x hx hi
    rw [re k i x hx hi, Nat.add_zero]
  · intro D hd
    have H := hd.2 0 0 0 e e he he (Nat.le_refl 0)
    rw [ce, re 0 0 _ (hd.1 0 e he) (Nat.le_refl 0), le] at H
    apply add_left_cancel (a := D e)
    rw [add_zero]
    exact H.symm
  · intro μ hμ k l m i j f g h hf hg hh hi hj
    have H := hμ.2 k l m i j f g h hf hg hh hi hj
    calc
      _ = (μ i f (c j g h) + L i f (μ j g h)) +
          -(μ (i + j) (c i f g) h + R (i + j) (μ i f g) h) := by abel
      _ = 0 := by rw [H, add_neg_cancel]
  · intro η hη
    constructor
    · intro k l i f g hf hg hi
      exact (hm (k + l)).2.1 _ _
        ((hm (k + l)).2.1 _ _ (hl k l i f _ hf (hη l g hg) hi)
          ((hm (k + l)).2.2 _ (hη _ _ (hc k l i f g hf hg hi))))
        (hr k l i _ g (hη k f hf) hg hi)
    · intro k l m i j f g h hf hg hh hi hj
      unfold operadCoboundary
      have rn := OperadAux.preserveNeg (fun x => R (i + j) x h)
        (fun a b => ra (i + j) a b h) (η (c i f g))
      rw [ra, ra, rn, la, la, OperadAux.preserveNeg (L i f) (la i f),
        ca k l i j f g h hf hg hi hj, ll k l i j f g _ hf hg hi hj,
        rl k l i j f _ h hf (hη l g hg) hi hj,
        rr k l i j _ g h (hη k f hf) hg hi hj]
      abel
  · intro η hη
    constructor
    · intro H
      refine ⟨hη, ?_⟩
      intro k l i f g hf hg hi
      calc
        _ = operadCoboundary c L R η i f g + η (c i f g) := by
          rw [H k l i f g hf hg hi, zero_add]
        _ = _ := by unfold operadCoboundary; abel
    · intro H k l i f g hf hg hi
      unfold operadCoboundary
      rw [H.2 k l i f g hf hg hi]
      abel
