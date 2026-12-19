import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1
import Mathlib

-- Credit: @edjez
/-! The five cells have orders 1, 3, 7, 7 and 15. Each base edge joins the
specified ports of two disjoint embedded cells. Their slack contributions are
-3, -3, 3, 1 and 17. Connected bridgeless cubic expansions force a dyadic
cycle whenever their total slack exceeds -12. The other step excludes every
such configuration at every base order. -/
namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R3
open SimpleGraph

/-- Lift a dyadic cycle through a sufficiently dense collection of cells. -/
def H1 : Prop :=
  let edges : Array (List (ℕ × ℕ)) := #[[],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)],[(0,1),(0,2),(1,2),(1,3),(2,4),(3,6),(4,5),(4,6),(5,6)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(4,7),(5,8),(6,7),(7,10),(8,11),(8,12),(9,11),(9,13),(10,13),(10,14),(11,12),(12,14),(13,14)]]
  let pins : Array (Array ℕ) := #[#[0,0,0],#[0,1,2],#[3,4,5],#[0,3,5],#[3,5,9]]
  ∀ (V : Type) (G : SimpleGraph V), ∀ (n : ℕ) (B : SimpleGraph (Fin n)) (kind : Fin n → Fin 5)
      (idx : ∀ i, B.neighborSet i ≃ Fin 3) (f : Fin n → ℕ → V),
    B.Connected → (∀ ⦃a b⦄, B.Adj a b → ¬ B.IsBridge s(a,b)) →
    (∀ i, Set.InjOn (f i) (Set.Iio (![1,3,7,7,15] (kind i) : ℕ))) →
    (∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) →
    (∀ i a b, (a,b) ∈ edges[(kind i).val]! → G.Adj (f i a) (f i b)) →
    (∀ i j (h : B.Adj i j), G.Adj
      (f i ((pins[(kind i).val]!)[(idx i ⟨j,h⟩).val]!))
      (f j ((pins[(kind j).val]!)[(idx j ⟨i,h.symm⟩).val]!))) →
    -11 ≤ (∑ i, (![-3,-3,3,1,17] (kind i) : ℤ)) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ G

/-- Every counterexample must satisfy the sparse bound on every placement. -/
def H2 : Prop :=
  let edges : Array (List (ℕ × ℕ)) := #[[],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)],[(0,1),(0,2),(1,2),(1,3),(2,4),(3,6),(4,5),(4,6),(5,6)],[(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(4,7),(5,8),(6,7),(7,10),(8,11),(8,12),(9,11),(9,13),(10,13),(10,14),(11,12),(12,14),(13,14)]]
  let pins : Array (Array ℕ) := #[#[0,0,0],#[0,1,2],#[3,4,5],#[0,3,5],#[3,5,9]]
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (∀ (n : ℕ) (B : SimpleGraph (Fin n)) (kind : Fin n → Fin 5)
      (idx : ∀ i, B.neighborSet i ≃ Fin 3) (f : Fin n → ℕ → V),
    B.Connected → (∀ ⦃a b⦄, B.Adj a b → ¬ B.IsBridge s(a,b)) →
    (∀ i, Set.InjOn (f i) (Set.Iio (![1,3,7,7,15] (kind i) : ℕ))) →
    (∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j))) →
    (∀ i a b, (a,b) ∈ edges[(kind i).val]! → G.Adj (f i a) (f i b)) →
    (∀ i j (h : B.Adj i j), G.Adj
      (f i ((pins[(kind i).val]!)[(idx i ⟨j,h⟩).val]!))
      (f j ((pins[(kind j).val]!)[(idx j ⟨i,h.symm⟩).val]!))) →
      (∑ i, (![-3,-3,3,1,17] (kind i) : ℤ)) ≤ -12) → ∃ k ≥ 2, cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1.H1 := by
  intro h₁ h₂ V G _ _ conn cubic bridges
  classical
  have found : ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
    by_contra missing
    apply missing
    apply h₂ V G conn cubic bridges
    intro n B kind idx f hc hb inj disjoint adj link
    by_contra! pos
    exact missing (h₁ V G n B kind idx f hc hb inj disjoint adj link (by omega))
  obtain ⟨k,hk,sub⟩ := found
  have large : 2 < 2^k := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v,p,hp,hl⟩ := (cycleGraph_isContained_iff large).mp sub
  exact ⟨k,v,p,hk,hp,hl⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R3
