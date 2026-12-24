import OMAStatements.S_wp_goldberg_seymour_conjecture
import Mathlib

-- Reduction along the extended Tashkinov construction of Guangming Jing, arXiv:2308.15588v7.
-- Let C be the missing-color closure, A the extension by two-color ears, and T the iterated stages.
-- This split isolates elementarity from the argument that a maximal stage gives the density bound.
namespace OMA.R_wp_goldberg_seymour_conjecture_R2

open scoped Sym2

/-- In a critical extension, each admissible positive stage is elementary. -/
def H1 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    let B :=
      ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
        ∀ c a d n, P s c → 1 ≤ n →
        (M s c (p e).1 a ∨ M s c (p e).2 a) → 7 ≤ (T s c e a d 0).card →
        ∀ x ∈ T s c e a d n, ∀ y ∈ T s c e a d n, x ≠ y → ∀ b, M s c x b → ¬ M s c y b
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    B

/-- Elementarity of admissible stages gives the chromatic index bound by stage growth and counting. -/
def H2 : Prop := by
  classical
  exact
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (p : E → V × V)
      (k : ℕ),
    let I := fun e x => (p e).1 = x ∨ (p e).2 = x
    let J := fun e x y => ((p e).1 = x ∧ (p e).2 = y) ∨ ((p e).1 = y ∧ (p e).2 = x)
    let P := fun (s : Finset E) (c : E → Fin k) =>
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ x, I i x ∧ I j x) → c i ≠ c j
    let M := fun (s : Finset E) (c : E → Fin k) x a =>
      ∀ i ∈ s, I i x → c i ≠ a
    let C := fun (s : Finset E) (c : E → Fin k) (U : Finset V) =>
      @Nat.rec (fun _ => Finset V) U (fun _ X => X ∪ Finset.univ.filter fun v =>
        ∃ i ∈ s, ∃ u ∈ X, J i v u ∧ ∃ w ∈ X, M s c w (c i)) (Fintype.card V)
    let A := fun (s : Finset E) (c : E → Fin k) a b (X : Finset V) =>
      X ∪ Finset.univ.filter fun v =>
        ∃ (x : ℕ → V) (g : ℕ → E) (m : ℕ),
          (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧
          (∀ l, 1 ≤ l → l ≤ m → g l ∈ s ∧ (c (g l) = a ∨ c (g l) = b) ∧ J (g l) (x l) (x (l-1))) ∧
          x 0 ∈ X ∧ x m ∈ X ∧ (∀ l, 0 < l → l < m → x l ∉ X) ∧
          ∃ l, 0 < l ∧ l < m ∧ x l = v
    let T := fun (s : Finset E) (c : E → Fin k) e a (d : ℕ → Fin k) =>
      @Nat.rec (fun _ => Finset V) (C s c {(p e).1, (p e).2}) (fun n X => C s c (A s c a (d n) X))
    let B :=
      ∀ (s : Finset E) e, e ∉ s → (¬ ∃ c, P (insert e s) c) →
        ∀ c a d n, P s c → 1 ≤ n →
        (M s c (p e).1 a ∨ M s c (p e).2 a) → 7 ≤ (T s c e a d 0).card →
        ∀ x ∈ T s c e a d n, ∀ y ∈ T s c e a d n, x ≠ y → ∀ b, M s c x b → ¬ M s c y b
    (∀ e, (p e).1 ≠ (p e).2) →
    (∀ x, (Finset.univ.filter fun e => I e x).card + 1 ≤ k) →
    (∀ S : Finset V, Odd S.card → 3 ≤ S.card →
      2 * (Finset.univ.filter fun e => (p e).1 ∈ S ∧ (p e).2 ∈ S).card ≤ k * (S.card - 1)) →
    B → ∃ c, P Finset.univ c

theorem main : H1 → H2 → type_of% @OMA.S_wp_goldberg_seymour_conjecture.main := by
  intro h1 h2 G k hd ho
  classical
  let p (e : Fin G.numEdges) := (G.u e, G.v e)
  have hρ (S : Finset (Fin G.numVertices)) (hodd : Odd S.card) (hs : 3 ≤ S.card) :
      2 * (Finset.univ.filter fun e => (p e).1 ∈ S ∧ (p e).2 ∈ S).card ≤ k * (S.card - 1) := by
    exact ho S (by omega) hodd
  obtain ⟨c, hc⟩ := h2 (Fin G.numVertices) (Fin G.numEdges) p k G.loopless hd hρ
    (h1 (Fin G.numVertices) (Fin G.numEdges) p k G.loopless hd)
  exact ⟨c, fun x a b ha hb hn => hc a (Finset.mem_univ _) b (Finset.mem_univ _) hn ⟨x, ha, hb⟩⟩

end OMA.R_wp_goldberg_seymour_conjecture_R2
