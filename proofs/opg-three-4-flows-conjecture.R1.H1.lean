import OMAReductions.R_opg_three_4_flows_conjecture_R1
import Mathlib

/-!
# opg-three-4-flows-conjecture.R1.H1: a nowhere-zero Z2 × Z2 flow gives the three subgraphs

Colour each edge by its (nonzero) flow value. For each colour i there is an additive map
φ_i : Z2 × Z2 → Z2 vanishing exactly on that value among the nonzero ones; then e ↦ (φ_i (f e), 0) is a
flow (φ_i commutes with the vertex sums) and it is nowhere zero off colour i.
-/

namespace OPG34F

def phi (i : Fin 3) (x : ZMod 2 × ZMod 2) : ZMod 2 :=
  if i = 0 then x.2 else if i = 1 then x.1 else x.1 + x.2

def code (x : ZMod 2 × ZMod 2) : Fin 3 :=
  if x = (1, 0) then 0 else if x = (0, 1) then 1 else 2

def Phi (i : Fin 3) : (ZMod 2 × ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk' (phi i) (by fin_cases i <;> decide)

lemma Phi_apply (i : Fin 3) (x : ZMod 2 × ZMod 2) : Phi i x = phi i x := rfl

lemma key : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → ∀ i : Fin 3,
    (code x ≠ i → phi i x ≠ 0) ∧ (code x = i → phi i x = 0) := by decide

end OPG34F

open OMA.S_opg_three_4_flows_conjecture in
theorem OMA.solution : OMA.R_opg_three_4_flows_conjecture_R1.H1 := by
  intro V E _ _ _ ends hflow
  obtain ⟨f, hf0, hfs⟩ := hflow
  refine ⟨fun e => OPG34F.code (f e), fun i => ?_⟩
  refine ⟨fun e => (OPG34F.phi i (f e), 0), ?_, ?_⟩
  · intro e he
    have := (OPG34F.key (f e) (hf0 e trivial) i).1 he
    intro h0
    exact this (congrArg Prod.fst h0)
  · intro v
    have h := hfs v
    simp only [Set.mem_univ, if_true] at h
    beta_reduce
    trans ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), ((OPG34F.Phi i (f e), 0) : ZMod 2 × ZMod 2)
    · apply Finset.sum_congr rfl
      intro e _
      rw [OPG34F.Phi_apply]
      split_ifs with hh
      · rfl
      · have he : OPG34F.code (f e) = i := by simpa using hh
        rw [(OPG34F.key (f e) (hf0 e trivial) i).2 he]
        rfl
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.fst_zero]
      have h2 := congrArg (OPG34F.Phi i) h
      rw [map_sum, map_zero] at h2
      exact h2
    · simp only [Prod.snd_sum, Prod.snd_zero, Finset.sum_const_zero]
