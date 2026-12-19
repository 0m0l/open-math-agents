import OMAReductions.R_wp_gnrs_conjecture_R1

/-! Reduce integer edge lengths, including zero, to the graph distance of an unweighted
simple graph. The local upper bound on each cut sum propagates along shortest walks.
The map from the old vertices to the unweighted graph may identify vertices. -/

namespace OMA.R_wp_gnrs_conjecture_R1_H1_R1

open OMA.S_wp_gnrs_conjecture

-- The analytic input only involves unweighted graphs and the ordinary graph distance.
def H1 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ c : ℝ, 1 ≤ c ∧ ∀ (m : ℕ) (Q : SimpleGraph (Fin m)),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) Q → Q.Connected →
      ∃ (S : Finset ℕ) (cut : ℕ → Fin m → Bool) (a : ℕ → ℝ),
        (∀ i ∈ S, 0 ≤ a i) ∧
        (∀ u v, (Q.dist u v : ℝ) ≤ ∑ i ∈ S, if cut i u = cut i v then 0 else a i) ∧
        (∀ u v, Q.Adj u v → (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c)

-- Contract connected components of zero-length edges, retain the least-length
-- edge between each pair, and replace positive length l by a path of l unit edges.
-- Subdivision reflects clique minors of order at least four, even though
-- subdivision need not reflect arbitrary minors.
def H2 : Prop :=
  ∀ (t n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected →
    ∀ z : Sym2 (Fin n) → ℕ,
      ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (j : Fin n → Fin m),
        Q.Connected ∧ ¬ IsMinor (⊤ : SimpleGraph (Fin (max t 4))) Q ∧
          ∀ u v, (Q.dist (j u) (j v) : ℝ) = weightedDist G (fun e => (z e : ℝ)) u v

lemma cut_triangle {V : Type*} (S : Finset ℕ) (cut : ℕ → V → Bool) (a : ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (u v w : V) :
    (∑ i ∈ S, if cut i u = cut i w then 0 else a i) ≤
    (∑ i ∈ S, if cut i u = cut i v then 0 else a i) +
    (∑ i ∈ S, if cut i v = cut i w then 0 else a i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := ha i hi
  cases hu : cut i u <;> cases hv : cut i v <;> cases hw : cut i w <;>
    simp_all <;> linarith

lemma cut_bound_on_walk {V : Type*} {Q : SimpleGraph V} (S : Finset ℕ)
    (cut : ℕ → V → Bool) (a : ℕ → ℝ) (c : ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hedge : ∀ u v, Q.Adj u v → (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c)
    {u w : V} (p : Q.Walk u w) :
    (∑ i ∈ S, if cut i u = cut i w then 0 else a i) ≤ c * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    apply (cut_triangle S cut a ha u v w).trans
    calc
      _ ≤ c + c * (q.length : ℝ) := add_le_add (hedge u v huv) ih
      _ = c * ((SimpleGraph.Walk.cons huv q).length : ℝ) := by
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        ring

lemma unit_walk_cost {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (p.edges.map (fun _ => (1 : ℝ))).sum = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

lemma unit_distance {m : ℕ} (Q : SimpleGraph (Fin m)) (hq : Q.Connected) (u v : Fin m) :
    weightedDist Q (fun _ => (1 : ℝ)) u v = (Q.dist u v : ℝ) := by
  let _ : Nonempty (Q.Walk u v) := hq u v
  obtain ⟨p, hp⟩ := hq.exists_walk_length_eq_dist u v
  apply le_antisymm
  · have h := OMA.R_wp_gnrs_conjecture_R1.walk_cost_le (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) p
    rwa [unit_walk_cost, hp] at h
  · apply le_ciInf
    intro q
    rw [unit_walk_cost]
    exact_mod_cast SimpleGraph.dist_le q

-- Conversely, the unweighted analytic hypothesis is necessary with the same distortion.
lemma unweighted_of_integer (h : OMA.R_wp_gnrs_conjecture_R1.H1) : H1 := by
  intro t _ht
  obtain ⟨c, hc, pack⟩ := h t
  refine ⟨c, hc, ?_⟩
  intro m Q hfree hconn
  obtain ⟨S, cut, a, ha, lower, edge⟩ := pack m Q hfree hconn (fun _ => 1)
  refine ⟨S, cut, a, ha, ?_, ?_⟩
  · intro u v
    simpa only [Nat.cast_one, unit_distance Q hconn] using lower u v
  · intro u v huv
    simpa only [Nat.cast_one, mul_one] using edge u v huv

theorem main : H1 → H2 → OMA.R_wp_gnrs_conjecture_R1.H1 := by
  intro unweighted realize t
  obtain ⟨c, hc, pack⟩ := unweighted (max t 4) (le_max_right _ _)
  refine ⟨c, hc, ?_⟩
  intro n G free conn z
  obtain ⟨m, Q, j, hconn, hfree, hdist⟩ := realize t n G free conn z
  obtain ⟨S, cut, a, ha, lower, edge⟩ := pack m Q hfree hconn
  refine ⟨S, fun i u => cut i (j u), a, ha, ?_, ?_⟩
  · intro u v
    rw [← hdist u v]
    exact lower (j u) (j v)
  · intro u v huv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (j u) (j v)
    have upper := cut_bound_on_walk S cut a c ha edge p
    rw [hp, hdist] at upper
    apply upper.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have one := OMA.R_wp_gnrs_conjecture_R1.walk_cost_le (fun e => (z e : ℝ))
      (fun _ _ => Nat.cast_nonneg _) huv.toWalk
    simpa [huv.edges_toWalk] using one

end OMA.R_wp_gnrs_conjecture_R1_H1_R1
