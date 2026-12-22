import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1

-- Reduction Erdos61.erdos_61.R1.H2.R1.H2.R1.H1.R1 of step Erdos61.erdos_61.R1.H2.R1.H2.R1.H1
-- Credit: @MBimrose

/-!
# The small (4- and 5-vertex) prime case of Erdős–Hajnal, split by content

Step `H1` of `Erdos61.erdos_61.R1.H2.R1.H2.R1` asks for the Erdős–Hajnal property, in
reciprocal-integer form, for every module-prime forbidden graph on `m` vertices with
`4 ≤ m ≤ 5`.  That step is the conjunction of two genuinely different pieces:

* `H1` — **the finite classification**: up to relabelling there are only five module-prime
  graphs with `4 ≤ m ≤ 5`, namely `P₄`, `C₅`, `P₅`, the bull and the house `P₅ᶜ`.  This is a
  finite statement (64 graphs on four vertices, 1024 on five) and can be settled by an
  exhaustion; it carries no asymptotics.
* `H2` — **the three cheap bounds**: Erdős–Hajnal for `P₄` (cographs satisfy `n ≤ α·ω`, so
  `c = 1/2`), for `C₅` (Chudnovsky–Scott–Seymour–Spirkl 2023) and for `P₅`
  (Nguyen–Scott–Seymour 2023).  The latter two are already merged in this repository as
  independent kernel-checked proofs; `P₄` is classical.
* `H3` — **the bull**: Erdős–Hajnal for the bull (Chudnovsky–Seymour 2008), the one case that
  needs a structure theorem of its own.

`main` is fully proved: relabelling invariance (`eh_comap_perm`) transports each bound back
along the permutation produced by `H1`, and the house follows from `P₅` by complement symmetry
(`eh_compl`), which is why it is not a separate hypothesis.  Each of `H1`, `H2`, `H3` is
strictly weaker than the parent step and none of them restates it.
-/

open SimpleGraph Filter

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

/-- `H1`: the finite classification of the module-prime graphs on four and five vertices.
(The bull is the triangle `0-1-2` with pendant edges `0-3`, `1-4`; the house is `P₅ᶜ`.) -/
def H1 : Prop :=
  (∀ (H : SimpleGraph (Fin 4)),
      (∀ S : Finset (Fin 4), 2 ≤ S.card → S.card < 4 →
        ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
      ∃ σ : Equiv.Perm (Fin 4), H = (pathGraph 4).comap σ) ∧
  (∀ (H : SimpleGraph (Fin 5)),
      (∀ S : Finset (Fin 5), 2 ≤ S.card → S.card < 5 →
        ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
      (∃ σ : Equiv.Perm (Fin 5), H = (cycleGraph 5).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H = (pathGraph 5).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H =
        (SimpleGraph.fromRel fun u v : Fin 5 =>
          (u.val, v.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ))).comap σ) ∨
      (∃ σ : Equiv.Perm (Fin 5), H = ((pathGraph 5)ᶜ).comap σ))

/-- `H2`: Erdős–Hajnal for `P₄`, `C₅` and `P₅` in reciprocal-integer form. -/
def H2 : Prop :=
  (∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound (pathGraph 4)
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) ∧
  (∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound (cycleGraph 5)
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) ∧
  (∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound (pathGraph 5)
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1))))

/-- `H3`: Erdős–Hajnal for the bull in reciprocal-integer form. -/
def H3 : Prop :=
  ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound
    (SimpleGraph.fromRel fun u v : Fin 5 =>
      (u.val, v.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ)))
    (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/- ## Generic transport lemmas (proved here; problem independent) -/

/-- Taking the complement commutes with `comap` along an embedding. -/
private lemma compl_comap {α β : Type*} (G : SimpleGraph β) (f : α ↪ β) :
    (Gᶜ).comap f = (G.comap f)ᶜ := by
  ext a b
  simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
  rw [f.injective.ne_iff]

/-- Complement symmetry: a reciprocal-integer bound for `H` gives the same bound for `Hᶜ`. -/
private lemma eh_compl {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (h : ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) :
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound Hᶜ
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [hk] with n hn G hG
  have hc : ¬ ∃ g : α ↪ Fin n, H = (Gᶜ).comap g := by
    rintro ⟨g, hg⟩
    refine hG ⟨g, ?_⟩
    rw [hg, compl_comap (G := G) (f := g), compl_compl]
  have h := hn (Gᶜ) hc
  rw [indepNum_compl, cliqueNum_compl] at h
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Relabelling invariance: a reciprocal-integer bound for `H` gives the same bound for a
permuted copy `H.comap σ`. -/
private lemma eh_comap_perm {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    (σ : Equiv.Perm α)
    (h : ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) :
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound (H.comap σ)
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1))) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [hk] with n hn G hG
  apply hn G
  rintro ⟨g, hg⟩
  refine hG ⟨σ.toEmbedding.trans g, ?_⟩
  ext a b
  change H.Adj (σ a) (σ b) ↔ (G.comap g).Adj (σ a) (σ b)
  rw [← hg]

/- ## The reduction -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨hfour, hfive⟩ ⟨hP4, hC5, hP5⟩ hbull
  intro m H h4 h5 hprime
  have hhouse := eh_compl (pathGraph 5) hP5
  interval_cases m
  · obtain ⟨σ, rfl⟩ := hfour H hprime
    exact eh_comap_perm _ σ hP4
  · rcases hfive H hprime with ⟨σ, rfl⟩ | ⟨σ, rfl⟩ | ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · exact eh_comap_perm _ σ hC5
    · exact eh_comap_perm _ σ hP5
    · exact eh_comap_perm _ σ hbull
    · exact eh_comap_perm _ σ hhouse

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1
