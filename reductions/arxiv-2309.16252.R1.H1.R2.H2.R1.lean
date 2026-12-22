import OMAReductions.R_arxiv_2309_16252_R1_H1_R2

/-!
# Reduction arxiv-2309.16252.R1.H1.R2.H2.R1 of step arxiv-2309.16252.R1.H1.R2.H2

Credit: @El-Mallakh

The leaf asks for ONE system of commutator words working at arbitrarily late stages
of every quotient tower of finite perfect d-generated groups. The wiki known_barrier
report: the pigeonhole fails without a uniform bound, since the sets of dictionaries
working at a stage form a family of proper initial segments whose common refinement
can be empty.

This reduction isolates exactly that gap. H1 (uniform finite dictionary set): for
every d >= 2 there is a FINITE set of dictionaries (ordered systems of commutator
words) realizing every finite perfect d-generated group. Given H1, each dictionary's
realization set along a tower is an initial segment (realizations descend along the
tower surjections, via the merged `towerCover`), a finite family of proper initial
segments cannot cover all stages (`Finset.exists_max_image`), and one member then
realizes every stage - the leaf's conclusion with m = k. H2 (per-group
realizability) is the weaker companion child: true unconditionally, since each
generator of a perfect group is a product of commutators, hence the evaluation of a
derived-subgroup word.

Per the reduction lint, H1 and H2 are stated fully inline (no auxiliary top-level
definitions); the proof uses local aliases only.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

/-- H1 (uniform finite dictionary set): for every `d >= 2`, finitely many
dictionaries realize ALL finite perfect `d`-generated groups. This is the uniform
boundedness the pigeonhole needs; the leaf itself only produces one dictionary per
stage. A dictionary is a pair `(n, w)` with `w : Fin n -> commutator (FreeGroup (Fin n))`
an ordered system of commutator words, and it realizes `H` when some surjective
homomorphism from the free group maps the generators along `x_i = w_i(x)`. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d →
  ∃ S : Finset (Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))),
    ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ w ∈ S, ∃ f : FreeGroup (Fin w.1) →* H, Function.Surjective f ∧
        ∀ i, f (FreeGroup.of i) = f (w.2 i).val

/-- H2 (per-group realizability): every finite perfect `d`-generated group is
realized by SOME dictionary (same inline meaning as in H1). Implied by H1; true
unconditionally, since each generator of a perfect group is a product of
commutators. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d →
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
      ∃ f : FreeGroup (Fin n) →* H, Function.Surjective f ∧
        ∀ i, f (FreeGroup.of i) = f (w i).val

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  classical
  intro h1 _h2 d hd T eligible step
  obtain ⟨S, hS⟩ := h1 d hd
  -- local alias for the inline realization predicate (lint: no auxiliary top-level defs)
  let realizes (w : Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))) (G : FiniteGrp.{0}) : Prop :=
    ∃ f : FreeGroup (Fin w.1) →* G, Function.Surjective f ∧
      ∀ i, f (FreeGroup.of i) = f (w.2 i).val
  -- realizations descend along the tower surjections
  have desc : ∀ {w : Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))} {m k : ℕ},
      k ≤ m → realizes w (T m) → realizes w (T k) := by
    intro w m k hkm h
    obtain ⟨q, hq⟩ := OMA.R_arxiv_2309_16252_R1_H1_R2.towerCover step hkm
    obtain ⟨f, hf, heq⟩ := h
    exact ⟨q.comp f, hq.comp hf, fun i => congrArg q (heq i)⟩
  -- S realizes T 0, hence is nonempty
  obtain ⟨w0, hw0, _⟩ := hS (T 0) (eligible 0).1 (eligible 0).2
  have hS0 : S.Nonempty := ⟨w0, hw0⟩
  -- one member of S realizes every stage
  have key : ∃ w ∈ S, ∀ k, realizes w (T k) := by
    by_contra hnone
    push Not at hnone
    choose f hf using hnone
    let g : (Σ n : ℕ, Fin n → commutator (FreeGroup (Fin n))) → ℕ :=
      fun w => if hw : w ∈ S then f w hw else 0
    have hg : ∀ w ∈ S, ¬ realizes w (T (g w)) := by
      intro w hw
      have hgw : g w = f w hw := dif_pos hw
      rw [hgw]
      exact hf w hw
    obtain ⟨w1, _hw1, hw1max⟩ := Finset.exists_max_image S g hS0
    obtain ⟨w2, hw2, hw2r⟩ :=
      hS (T (g w1 + 1)) (eligible (g w1 + 1)).1 (eligible (g w1 + 1)).2
    have hle : g w2 ≤ g w1 := hw1max w2 hw2
    have hcon : realizes w2 (T (g w2)) := desc (by omega) hw2r
    exact hg w2 hw2 hcon
  obtain ⟨w, _hwS, hw⟩ := key
  exact ⟨w.1, w.2, fun k => ⟨k, le_rfl, hw k⟩⟩

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1
