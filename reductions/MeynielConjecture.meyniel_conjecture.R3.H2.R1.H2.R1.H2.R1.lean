import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1
import Mathlib

-- Reduction MeynielConjecture.meyniel_conjecture.R3.H2.R1.H2.R1.H2.R1 of step MeynielConjecture.meyniel_conjecture.R3.H2.R1.H2.R1.H2

/-!
# Graphs of diameter two (Lu–Peng 2012) in Meyniel `R3.H2.R1.H2.R1.H2`

Lu and Peng proved that every graph of diameter at most two has cop number at most
`2 √n - 1`. We prove the bound `copNumber G ^ 2 ≤ 4 n` for these graphs with their strategy.
It needs `|S| + d` cops, where `d = ⌊√n⌋`.

* **Guards.** Greedily choose vertices `s` that still have at least `d` unguarded neighbours,
  and station one cop on each. Each pick guards at least `d + 1` new vertices, so
  `|S| (d + 1) ≤ n` and `|S| ≤ d`.
* **Free cops.** If the robber sits on a guarded vertex, a guard captures them at once.
  Otherwise the robber's unguarded closed neighbourhood has at most `d` vertices. Assign one
  free cop to each of them. Since the diameter is two, each free cop can step next to its
  assigned vertex in one move. Wherever the robber moves next, a guard or the assigned free
  cop captures them on the following move.

The capture takes two rounds from any initial cop placement. The remaining graphs have
diameter at least three; they are split at diameter three, the frontier Lu and Peng reach
for bipartite graphs:
* `H1`: diameter exactly three;
* `H2`: diameter at least four.
-/

open SimpleGraph MeynielConjecture Finset

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1

/-- One cop next to the robber captures in the next round. -/
theorem catch_next {V : Type} {G : SimpleGraph V} {k m : ℕ} {c : Fin k → V} {r : V}
    (h : ∃ i, Step G (c i) r) : CopsCatchWithin G k (m + 1) c r := by
  classical
  obtain ⟨i, hi⟩ := h
  refine Or.inr ⟨Function.update c i r, fun j => ?_, Or.inl ⟨i, by simp⟩⟩
  by_cases hj : j = i
  · subst hj; simpa using hi
  · simp [hj, Step]

open scoped Classical in
/-- Greedy guards: a set `S` with `|S| (d + 1) ≤ n` such that every vertex outside `N[S]` has
fewer than `d` neighbours outside `N[S]`. -/
theorem greedy_guards {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) :
    ∃ S : Finset V, S.card * (d + 1) ≤ Fintype.card V ∧
      ∀ v, (∀ s ∈ S, ¬ Step G s v) →
        (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w)).card < d := by
  classical
  suffices h : ∀ k (S : Finset V),
      Fintype.card V - (univ.filter (fun v => ∃ s ∈ S, Step G s v)).card = k →
      S.card * (d + 1) ≤ (univ.filter (fun v => ∃ s ∈ S, Step G s v)).card →
      ∃ S : Finset V, S.card * (d + 1) ≤ Fintype.card V ∧
        ∀ v, (∀ s ∈ S, ¬ Step G s v) →
          (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w)).card < d from
    h _ ∅ rfl (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS
  by_cases hv : ∃ v, (∀ s ∈ S, ¬ Step G s v) ∧
      d ≤ (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w)).card
  · obtain ⟨v, hvS, hvd⟩ := hv
    have hvnS : v ∉ S := fun h => hvS v h (Or.inl rfl)
    have hvO : v ∉ univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w) :=
      fun h => G.irrefl (mem_filter.mp h).2.1
    have hsub : univ.filter (fun v => ∃ s ∈ S, Step G s v) ∪
        insert v (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w)) ⊆
        univ.filter (fun x => ∃ s ∈ insert v S, Step G s x) := by
      intro x hx
      simp only [mem_union, mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hx with ⟨s, hs, hsx⟩ | rfl | ⟨hvx, -⟩
      · exact ⟨s, Or.inr hs, hsx⟩
      · exact ⟨x, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨v, Or.inl rfl, Or.inr hvx⟩
    have hdisj : Disjoint (univ.filter (fun v => ∃ s ∈ S, Step G s v))
        (insert v (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨s, hs, hsx⟩ := (mem_filter.mp hx).2
      rcases mem_insert.mp hx' with rfl | hxO
      · exact hvS s hs hsx
      · exact (mem_filter.mp hxO).2.2 s hs hsx
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hvO] at hcard
    have hle : (univ.filter (fun x => ∃ s ∈ insert v S, Step G s x)).card ≤ Fintype.card V :=
      card_le_univ _
    refine ih _ (by omega) (insert v S) rfl ?_
    rw [card_insert_of_notMem hvnS, add_mul, one_mul]
    omega
  · push Not at hv
    exact ⟨S, hS.trans (card_le_univ _), hv⟩

open scoped Classical in
/-- With guards `S` as above, `|S| + d` cops capture within two rounds on a graph of
diameter at most two. -/
theorem diam_two_win {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (hdiam : ∀ u v : V, ∃ w, Step G u w ∧ Step G w v) (d : ℕ) (S : Finset V)
    (hS : ∀ v, (∀ s ∈ S, ¬ Step G s v) →
      (univ.filter (fun w => G.Adj v w ∧ ∀ s ∈ S, ¬ Step G s w)).card < d) :
    CopsWin G (S.card + d) := by
  classical
  let guard : Fin S.card → V := fun j => (S.equivFin.symm j).val
  let x₀ : V := Classical.arbitrary V
  refine ⟨Fin.append guard (fun _ => x₀), fun r => ⟨2, ?_⟩⟩
  by_cases hr : ∃ s ∈ S, Step G s r
  · obtain ⟨s, hs, hsr⟩ := hr
    refine catch_next ⟨Fin.castAdd d (S.equivFin ⟨s, hs⟩), ?_⟩
    simpa [guard] using hsr
  · push Not at hr
    -- the robber's unguarded closed neighbourhood
    let N := univ.filter (fun x => Step G r x ∧ ∀ s ∈ S, ¬ Step G s x)
    have hNsub : N ⊆ insert r (univ.filter (fun w => G.Adj r w ∧ ∀ s ∈ S, ¬ Step G s w)) := by
      intro x hx
      obtain ⟨hrx, hxS⟩ := (mem_filter.mp hx).2
      rcases hrx with rfl | hadj
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hadj, hxS⟩)
    have hNd : N.card ≤ d := by
      have := (card_le_card hNsub).trans (card_insert_le _ _)
      have := hS r hr
      omega
    let e : Fin d → V := fun i =>
      if h : i.val < N.card then (N.equivFin.symm ⟨i.val, h⟩).val else r
    have he : ∀ x ∈ N, ∃ i, e i = x := by
      intro x hx
      refine ⟨Fin.castLE hNd (N.equivFin ⟨x, hx⟩), ?_⟩
      simp [e]
    let y : Fin d → V := fun i => Classical.choose (hdiam x₀ (e i))
    have hy : ∀ i, Step G x₀ (y i) ∧ Step G (y i) (e i) := fun i =>
      Classical.choose_spec (hdiam x₀ (e i))
    refine Or.inr ⟨Fin.append guard y, ?_, Or.inr fun r' hrr' => catch_next ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Step]
      · simpa using (hy j).1
    · by_cases hg : ∃ s ∈ S, Step G s r'
      · obtain ⟨s, hs, hsr⟩ := hg
        refine ⟨Fin.castAdd d (S.equivFin ⟨s, hs⟩), ?_⟩
        simpa [guard] using hsr
      · push Not at hg
        obtain ⟨i, hi⟩ := he r' (mem_filter.mpr ⟨mem_univ _, hrr', hg⟩)
        refine ⟨Fin.natAdd S.card i, ?_⟩
        simpa [hi] using (hy i).2

/-- Lu–Peng bound in square form: diameter at most two gives `copNumber G ^ 2 ≤ 4 n`. -/
theorem diam_two_cop_sq {n : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n))
    (hdiam : ∀ u v : Fin n, ∃ w, Step G u w ∧ Step G w v) :
    copNumber G ^ 2 ≤ 4 * n := by
  classical
  obtain ⟨S, hScard, hS⟩ := greedy_guards G (Nat.sqrt n)
  have hwin := diam_two_win G hdiam (Nat.sqrt n) S hS
  have hcop : copNumber G ≤ S.card + Nat.sqrt n := Nat.sInf_le hwin
  rw [Fintype.card_fin] at hScard
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hSle : S.card ≤ Nat.sqrt n := by
    by_contra h
    push Not at h
    have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ S.card * (Nat.sqrt n + 1) :=
      Nat.mul_le_mul_right _ h
    omega
  have h2 : copNumber G ≤ 2 * Nat.sqrt n := by omega
  calc copNumber G ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 hsq

/-- Diameter exactly three. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      ¬ G.CliqueFree 3 → 
      (¬ ∀ u v : Fin n, ∃ w : Fin n, Step G u w ∧ Step G w v) →
      (∀ u v : Fin n, ∃ w x : Fin n, Step G u w ∧ Step G w x ∧ Step G x v) →
      copNumber G ^ 2 ≤ C * n

/-- Diameter at least four. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n), d ^ 2 ≤ n ∧ ∀ v, ∃ i, Step G (g i) v) →
      (¬ ∃ (d : ℕ) (g : Fin d → Fin n) (S : Finset (Fin n)), (d + 1) ^ 2 ≤ n ∧
        (G.induce (S : Set (Fin n))).IsTree ∧ ∀ v, v ∉ S → ∃ i, Step G (g i) v) →
      ¬ G.CliqueFree 3 → 
      (¬ ∀ u v : Fin n, ∃ w : Fin n, Step G u w ∧ Step G w v) →
      (¬ ∀ u v : Fin n, ∃ w x : Fin n, Step G u w ∧ Step G w x ∧ Step G x v) →
      copNumber G ^ 2 ≤ C * n

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1.H2 := by
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  refine ⟨max 4 (max C₁ C₂), le_max_of_le_left (by norm_num), fun n G p0 p1 p2 p3 p4 p5 => ?_⟩
  by_cases hd2 : ∀ u v : Fin n, ∃ w : Fin n, Step G u w ∧ Step G w v
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact (diam_two_cop_sq G hd2).trans (Nat.mul_le_mul_right n (le_max_left _ _))
  · by_cases hd3 : ∀ u v : Fin n, ∃ w x : Fin n, Step G u w ∧ Step G w x ∧ Step G x v
    · exact (h₁ n G p0 p1 p2 p3 p4 p5 hd2 hd3).trans
        (Nat.mul_le_mul_right n ((le_max_left C₁ C₂).trans (le_max_right _ _)))
    · exact (h₂ n G p0 p1 p2 p3 p4 p5 hd2 hd3).trans
        (Nat.mul_le_mul_right n ((le_max_right C₁ C₂).trans (le_max_right _ _)))

end OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1_H2_R1_H2_R1
