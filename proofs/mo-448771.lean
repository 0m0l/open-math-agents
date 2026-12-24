import OMAStatements.S_mo_448771

open OMA.S_mo_448771
open scoped BigOperators

namespace OMA.P_mo_448771

lemma weight_zero (G : Net) (d : Flow G) (e : Fin G.m) : (d.val e).2 = 0 := by
  have aux : ∀ n : ℕ, ∀ a : Fin G.m, (G.source a).val = n → (d.val a).2 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      have hbal := congrArg Prod.snd (d.property (G.source a))
      simp only [Prod.snd_sum] at hbal
      have hin : (∑ b ∈ incoming G (G.source a), (d.val b).2) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hb' : G.target b = G.source a := by
          simpa [incoming] using hb
        have hlt : (G.source b).val < n := by
          have hf := G.forward b
          rw [hb'] at hf
          exact ha ▸ hf
        exact ih _ hlt b rfl
      have hout : (∑ b ∈ outgoing G (G.source a), (d.val b).2) = 0 :=
        hbal.symm.trans hin
      have hm : a ∈ outgoing G (G.source a) := by simp [outgoing]
      have hle := Finset.single_le_sum (f := fun b => (d.val b).2)
        (fun b _ => Nat.zero_le _) hm
      rw [hout] at hle
      exact Nat.eq_zero_of_le_zero hle
  exact aux _ e rfl

end OMA.P_mo_448771

theorem OMA.solution : type_of% @OMA.S_mo_448771.main := by
  constructor
  · refine ⟨AddMonoidHom.id Color, eraseWeight, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun f : Color →+ Color => (f (0, 1)).2) h
      change (1 : ℕ) = 0 at h'
      omega
    · intro G
      funext d
      apply Subtype.ext
      funext e
      change d.val e = ((d.val e).1, 0)
      exact Prod.ext rfl (OMA.P_mo_448771.weight_zero G d e)
  · refine ⟨fun G _ => (unitDiagram G).toOpenData, ?_, ?_, ?_⟩
    · intro G H f d
      simp [CauMap.openAction, CauMap.edgeAction, unitDiagram]
      funext e
      simp [CauMap.edgeAction]
    · intros
      rfl
    · intro a h
      have hh := congrArg (fun d : OpenData witness => d.flag ⟨0, by decide⟩) h
      change true = false at hh
      contradiction
