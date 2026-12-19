import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1

-- Reduction Erdos567.erdos_567.parts.ii.R1.H2.R1 of step Erdos567.erdos_567.parts.ii.R1.H2
-- Credit: @EN1AK

/-!
Separate the finite initial segment of graphs from the eventual linear Ramsey estimate.
The lemma below shows how to combine the two constants by restricting a coloring to an
initial segment of its vertices.
-/

namespace OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1

open scoped Classical

/-- A uniform linear bound for the finitely many graphs with at most six vertices. -/
def H1 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ), n ≤ 6 → ∀ (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
      (∃ a b : Fin 3 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

/-- The eventual linear Ramsey bound, with no condition on the finitely many exceptional sizes. -/
def H2 : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)),
    (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
    ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),
      (∃ a b : Fin 3 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

/-- Transport either Ramsey alternative along an embedding of the vertex sets. -/
lemma lift {n N M : ℕ} (H : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin M)) (D : SimpleGraph (Fin N))
    (f : Fin N → Fin M) (hf : Function.Injective f)
    (hAdj : ∀ u v, D.Adj u v ↔ C.Adj (f u) (f v))
    (h : (∃ a b : Fin 3 → Fin N,
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
          ∀ i j, D.Adj (a i) (b j)) ∨
      (∃ g : Fin n → Fin N,
        Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ D.Adj (g u) (g v))) :
    (∃ a b : Fin 3 → Fin M,
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        ∀ i j, C.Adj (a i) (b j)) ∨
    (∃ g : Fin n → Fin M,
      Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)) := by
  rcases h with ⟨a, b, ha, hb, hab, hD⟩ | ⟨g, hg, hD⟩
  · left
    refine ⟨f ∘ a, f ∘ b, hf.comp ha, hf.comp hb, ?_, ?_⟩
    · intro i j hij
      exact hab i j (hf hij)
    · intro i j
      exact (hAdj _ _).mp (hD i j)
  · right
    refine ⟨f ∘ g, hf.comp hg, ?_⟩
    intro u v huv hC
    exact hD u v huv ((hAdj _ _).mpr hC)

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_ii_R1.H2 := by
  rintro ⟨c, hc, hsmall⟩ ⟨d, hd, hlarge⟩
  refine ⟨c + d, by omega, ?_⟩
  intro n H hn C
  let m := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  by_cases hnsmall : n ≤ 6
  · have hcm : c * m ≤ (c + d) * m := Nat.mul_le_mul_right m (by omega)
    let f : Fin (c * m) → Fin ((c + d) * m) := Fin.castLE hcm
    have hf : Function.Injective f := Fin.castLE_injective hcm
    apply lift H C (C.comap f) f hf (fun _ _ => Iff.rfl)
    exact hsmall n hnsmall H hn (C.comap f)
  · have hnlarge : 6 < n := by omega
    have hdm : d * m ≤ (c + d) * m := Nat.mul_le_mul_right m (by omega)
    let f : Fin (d * m) → Fin ((c + d) * m) := Fin.castLE hdm
    have hf : Function.Injective f := Fin.castLE_injective hdm
    apply lift H C (C.comap f) f hf (fun _ _ => Iff.rfl)
    exact hlarge n hnlarge H hn (C.comap f)

end OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1
