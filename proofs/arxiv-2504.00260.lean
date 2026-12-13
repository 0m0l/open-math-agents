import OMAStatements.S_arxiv_2504_00260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hinj T A
  set B := T.toAddMonoidHom.comp A with hB
  have hBinj : Function.Injective B := T.injective.comp hinj
  refine ⟨{ le := OMA.S_arxiv_2504_00260.Precedes B
            lt := fun a b => OMA.S_arxiv_2504_00260.Precedes B a b ∧ ¬ OMA.S_arxiv_2504_00260.Precedes B b a
            lt_iff_le_not_ge := fun _ _ => Iff.rfl
            le_refl := fun x => ⟨0, fun _ => le_rfl, by simp⟩
            le_trans := fun x y z ⟨c, hc, h1⟩ ⟨c', hc', h2⟩ =>
              ⟨c + c', fun i => by simpa using add_nonpos (hc i) (hc' i),
                by rw [map_add, ← h1, ← h2]; abel⟩
            le_antisymm := fun x y ⟨c, hc, h1⟩ ⟨c', hc', h2⟩ => by
              have h0 : B (c + c') = 0 := by rw [map_add, ← h1, ← h2]; abel
              have hcc : c + c' = 0 := hBinj (by rw [h0, map_zero])
              have hc0 : c = 0 := by
                ext i
                have := congrArg (fun f => f i) hcc
                simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
                have := hc i; have := hc' i; omega
              rw [hc0, map_zero, sub_eq_zero] at h1
              exact h1.symm }, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [← map_sub, h]; simp [hB]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have := congrArg T h
    rw [map_sub] at this; simpa [hB] using this
