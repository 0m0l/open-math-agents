import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1

/-!
Reduction Erdos128.erdos_128.R3.H2.R1.H1.R1 of step Erdos128.erdos_128.R3.H2.R1.H1
Credit: @silvermpx

The branch of triangle-free graphs that are not 3-colourable and have minimum degree above n/3.
  H1: the structure theorem of Brandt and Thomasse: such a graph has a homomorphism onto a Vega
      graph (inner Andrasfai part on 3q+2 points, a hexagon, one or two apex vertices; the second
      apex and one inner vertex may be absent), q at least 1.
  H2: a graph with minimum degree at least n/3 mapping onto a Vega graph with q = 1 has a set of
      half of the vertices spanning at most n^2/50 edges.
  H3: the same for q at least 2.
The Vega graph is written inline in each statement: Sum.inl k is an inner vertex, Sum.inr (Sum.inl
(side, colour)) a hexagon vertex, Sum.inr (Sum.inr b) an apex.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R1_H1_R1

def H1 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  G.CliqueFree 3 → ¬ G.Colorable 3 →
  (∀ v : V, Fintype.card V < 3 * (G.neighborSet v).ncard) →
  ∃ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
    1 ≤ q ∧
    (∀ u v, G.Adj u v →
      match φ u, φ v with
      | Sum.inl k, Sum.inl l =>
          q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
      | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
          (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
      | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
      | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
      | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
      | _, _ => False) ∧
    (∀ t, (match t with
      | Sum.inr (Sum.inr true) => delY = false
      | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
      | _ => True) ↔ ∃ v, φ v = t)

def H2 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  2 ∣ Fintype.card V →
  (∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) →
  ∀ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
    q = 1 →
    (∀ u v, G.Adj u v →
      match φ u, φ v with
      | Sum.inl k, Sum.inl l =>
          q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
      | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
          (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
      | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
      | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
      | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
      | _, _ => False) →
    (∀ t, (match t with
      | Sum.inr (Sum.inr true) => delY = false
      | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
      | _ => True) ↔ ∃ v, φ v = t) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H3 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  G.CliqueFree 3 → 2 ∣ Fintype.card V →
  (∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) →
  ∀ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
    2 ≤ q →
    (∀ u v, G.Adj u v →
      match φ u, φ v with
      | Sum.inl k, Sum.inl l =>
          q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
      | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
          (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
      | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
      | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
      | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
      | _, _ => False) →
    (∀ t, (match t with
      | Sum.inr (Sum.inr true) => delY = false
      | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
      | _ => True) ↔ ∃ v, φ v = t) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R3_H2_R1.H1 := by
  intro h1 h2 h3 V _ G hTF h4 hnc hdeg _ _ _ _ _
  have h2div : 2 ∣ Fintype.card V := dvd_trans ⟨2, rfl⟩ h4
  have hdeg_le : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard :=
    fun v => Nat.le_of_lt (hdeg v)
  rcases h1 V G hTF hnc hdeg with ⟨q, delY, delG, φ, hq1, hAdj, hPresSurj⟩
  rcases Nat.eq_or_lt_of_le hq1 with hq_eq | hq_gt
  · exact h2 V G h2div hdeg_le q delY delG φ hq_eq.symm hAdj hPresSurj
  · exact h3 V G hTF h2div hdeg_le q delY delG φ hq_gt hAdj hPresSurj

end OMA.R_Erdos128_erdos_128_R3_H2_R1_H1_R1
