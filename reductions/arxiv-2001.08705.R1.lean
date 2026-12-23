import OMAStatements.S_arxiv_2001_08705
import Mathlib

namespace OMA.R_arxiv_2001_08705_R1

open Filter Topology Finset OMA.S_arxiv_2001_08705

private def stock {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Position n k)
    (r : ℕ) (T C : Finset (Fin n)) : Prop :=
  p.moved = ∅ ∧ 4*r < C.card ∧ Disjoint C T ∧
  (∀ v, v ∉ T → ∃ D : Finset (Fin k), 2*r < D.card ∧
    ∀ c ∈ D, LegalColor G p v c) ∧
  ∃ f : Fin n → Fin k, Set.InjOn f C ∧ ∀ x ∈ C, ∀ v ∈ T,
      ∀ y, y ≠ x → (v = y ∨ G.Adj v y) → p.color y ≠ some (f x)

private def clean {n k : ℕ} (p q : Position n k) (s : Finset (Fin n)) : Prop :=
  q.moved ⊆ (s : Set (Fin n)) ∧ ∀ y, y ∉ s → q.color y = p.color y

private def covers {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Position n k)
    (I : Set (Position n k)) : Prop :=
  ∃ (x : Fin n) (c : Fin k), x ∉ p.moved ∧ LegalColor G p x c ∧
    ∀ y, y ∉ (OMA.S_arxiv_2001_08705.next p x c).moved →
      (∃ d, LegalColor G (OMA.S_arxiv_2001_08705.next p x c) y d) ∧
      ∀ d, LegalColor G (OMA.S_arxiv_2001_08705.next p x c) y d →
        OMA.S_arxiv_2001_08705.next (OMA.S_arxiv_2001_08705.next p x c) y d ∈ I

private def follow {n k : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ)
    (C : Finset (Fin n)) (Q : ℕ → Set (Position n k)) : Prop :=
  ∀ i < r, ∀ q ∈ Q i, ∀ x ∈ C, x ∉ q.moved →
                ∀ c, LegalColor G q x c →
                ∀ y, y ∉ (OMA.S_arxiv_2001_08705.next q x c).moved →
                ∀ d, LegalColor G (OMA.S_arxiv_2001_08705.next q x c) y d →
                  OMA.S_arxiv_2001_08705.next (OMA.S_arxiv_2001_08705.next q x c) y d ∈ Q (i+1)

/-- A common set of unique occurrences protects every Bob choice even after
both players may have disturbed almost twice the number of opening pairs. -/
def H1 : Prop :=
  ∀ (n k r : ℕ) (G : SimpleGraph (Fin n)) (p q : Position n k)
    (T C s : Finset (Fin n)), stock G p r T C → clean p q s → s.card < 2*r →
    ∃ (x : Fin n) (c : Fin k), x ∈ C ∧ x ∉ q.moved ∧ LegalColor G q x c ∧
      ∀ y, ∃ d, LegalColor G (OMA.S_arxiv_2001_08705.next q x c) y d

/-- Combining the two alternating moves into a single invariant. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), AliceWins G k ↔
    ∃ I : Set (Position n k), ⟨fun _ => none, ∅⟩ ∈ I ∧
      ∀ p ∈ I, covers G p I

/-- The outstanding part of the strategy after a protected opening. Each round
must rebuild the stock. For the opening only legal trajectories need be tracked. -/
def H3 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → (∀ j : ℕ, 2 ≤ j → p ≠ 1 / (j : ℝ)) →
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun m : ℕ =>
        let n := 2 * (m + 1)
        probability n p fun G =>
          ∃ k : ℕ, (k : ℝ) ≤ (1 - ε) * (p * n / 2) ∧
          ∃ (r : ℕ) (I : Set (Position n k)), 0 < r ∧ ⟨fun _ => none, ∅⟩ ∈ I ∧
          ∀ u ∈ I, covers G u I ∧ u.moved ≠ ∅ ∨
            ∃ (T C : Finset (Fin n)) (Q : ℕ → Set (Position n k)),
              stock G u r T C ∧ u ∈ Q 0 ∧ Q r ⊆ I ∧
              follow G r C Q)
        atTop (𝓝 1)

/-- Event monotonicity and the total mass bound for independent edges. -/
def H4 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
    ∀ A B : SimpleGraph (Fin n) → Prop, (∀ G, A G → B G) →
      probability n p A ≤ probability n p B ∧ probability n p B ≤ 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2001_08705.main := by
  classical
  intro protect merge rebuild mono p hp hq hs
  obtain ⟨ε,he,lim⟩ := rebuild p hp hq hs
  refine ⟨ε,he,?_⟩
  suffices H : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      (∃ (r : ℕ) (I : Set (Position n k)), 0 < r ∧ ⟨fun _ => none, ∅⟩ ∈ I ∧
        ∀ u ∈ I, covers G u I ∧ u.moved ≠ ∅ ∨
          ∃ (T C : Finset (Fin n)) (Q : ℕ → Set (Position n k)),
            stock G u r T C ∧ u ∈ Q 0 ∧ Q r ⊆ I ∧ follow G r C Q) →
      AliceWins G k by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    · intro m
      apply (mono _ p hp hq _ _ ?_).1
      rintro G ⟨k,hk,h⟩
      exact ⟨k,hk,H _ _ _ h⟩
    · intro m
      exact (mono _ p hp hq _ _ (fun _ h => h)).2
  rintro n k G ⟨r,I,hr,init,rule⟩
  let J : Set (Position n k) := {q | ∃ u ∈ I,
    ∃ (T C : Finset (Fin n)) (Q : ℕ → Set (Position n k)) (i : ℕ) (s : Finset (Fin n)),
      stock G u r T C ∧ Q r ⊆ I ∧ follow G r C Q ∧ i < r ∧
      q ∈ Q i ∧ s.card ≤ 2*i ∧ clean u q s}
  apply (merge n k G).mpr
  refine ⟨I ∪ J,Or.inl init,?_⟩
  have add (u q : Position n k) (s : Finset (Fin n)) (x c) (h : clean u q s) :
      clean u (OMA.S_arxiv_2001_08705.next q x c) (insert x s) := by
    constructor
    · simp only [OMA.S_arxiv_2001_08705.next,coe_insert]
      split
      · exact Set.empty_subset _
      · exact Set.insert_subset_insert h.1
    · intro y hy
      simp only [mem_insert,not_or] at hy
      simpa [OMA.S_arxiv_2001_08705.next,hy.1] using h.2 y hy.2
  intro q hq'
  have step : covers G q I ∨ q ∈ J := by
    rcases hq' with h|h
    · rcases rule q h with a|⟨T,C,Q,b,z,finish,f⟩
      · exact Or.inl a.1
      · exact Or.inr ⟨q,h,T,C,Q,0,∅,b,finish,f,hr,z,by simp,
          by rw [b.1]; exact Set.empty_subset _,by simp⟩
    · exact Or.inr h
  rcases step with ⟨x,c,hx,hc,rest⟩|⟨u,hu,T,C,Q,i,s,b,finish,f,hi,hQi,hs',cl⟩
  · exact ⟨x,c,hx,hc,fun y hy => ⟨(rest y hy).1,fun d hd => Or.inl ((rest y hy).2 d hd)⟩⟩
  · obtain ⟨x,c,hx,free,legal,ok⟩ := protect n k r G u q T C s b cl (by omega)
    refine ⟨x,c,free,legal,fun y hy => ⟨ok y,fun d hd => ?_⟩⟩
    have H := f i hi q hQi x hx free c legal y hy d hd
    by_cases h : i+1 = r
    · rw [h] at H
      exact Or.inl (finish H)
    · exact Or.inr ⟨u,hu,T,C,Q,i+1,insert y (insert x s),b,finish,f,
        by omega,H,by have := card_insert_le y (insert x s); have := card_insert_le x s; omega,
        add _ _ _ y d (add _ _ _ x c cl)⟩

end OMA.R_arxiv_2001_08705_R1
