import OMAReductions.R_arxiv_2309_16252_R1

-- Reduction arxiv-2309.16252.R1.H1.R3 of step arxiv-2309.16252.R1.H1
-- Credit: @para1lel

namespace OMA.R_arxiv_2309_16252_R1_H1_R3

/-- Choose markings of a common rank. Each prime character must be detected by a finite
set of relators meeting every chosen kernel. The set may depend on the character. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (m : ℕ) (S : Set (Subgroup (FreeGroup (Fin m)))),
  (∀ N ∈ S, N.Normal) ∧
  (∀ p : ℕ, p.Prime → ∀ χ : FreeGroup (Fin m) →* Multiplicative (ZMod p),
    Function.Surjective χ → ∃ B : Finset (FreeGroup (Fin m)), (∀ r ∈ B, χ r ≠ 1) ∧
      ∀ N ∈ S, ∃ r ∈ B, r ∈ N) ∧
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ f : FreeGroup (Fin m) →* H, Function.Surjective f ∧ f.ker ∈ S

/-- Finite detection for individual prime characters forces a single finite commutator
dictionary for all normal subgroups in the family. -/
def H2 : Prop := ∀ (m : ℕ) (S : Set (Subgroup (FreeGroup (Fin m)))), (∀ N ∈ S, N.Normal) →
  (∀ p : ℕ, p.Prime → ∀ χ : FreeGroup (Fin m) →* Multiplicative (ZMod p),
    Function.Surjective χ → ∃ B : Finset (FreeGroup (Fin m)), (∀ r ∈ B, χ r ≠ 1) ∧
      ∀ N ∈ S, ∃ r ∈ B, r ∈ N) →
  ∃ W : Finset (commutator (FreeGroup (Fin m))), ∀ N ∈ S, ∀ i : Fin m,
    ∃ w ∈ W, FreeGroup.of i * w.val⁻¹ ∈ N

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1.H1 := by
  intro h test d hd
  obtain ⟨m,S,hn,hχ,hs⟩ := h d hd
  obtain ⟨W,hW⟩ := test m S hn hχ
  refine ⟨m,W,?_⟩
  intro H _ _ hH hgen
  obtain ⟨f,hf,hS⟩ := hs H hH hgen
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨w,hw,hr⟩ := hW f.ker hS i
  exact ⟨w,hw,mul_inv_eq_one.mp (by simpa only [MonoidHom.mem_ker,map_mul,map_inv] using hr)⟩

end OMA.R_arxiv_2309_16252_R1_H1_R3
