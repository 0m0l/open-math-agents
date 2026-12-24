import OMAReductions.R_opg_domination_in_cubic_graphs_R3
import Mathlib

/-!
A spanning cycle decomposition whose cycle lengths are multiples of three
gives the desired bound by selecting every third vertex. The unresolved
hypotheses below concern only graphs that have no such decomposition;
we separate the girth-at-least-six case from graphs with a four-cycle.
-/
namespace OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1
open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

/-- On a cycle of length 3k, pick the vertices with labels 0 mod 3:
each vertex is picked, or has a picked cyclic neighbor. -/
private theorem cycle_three_cover (k : ℕ) :
    ∃ D : Finset (Fin (3 * k)), D.card = k ∧
      ∀ v : Fin (3*k), v ∈ D ∨ ∃ w ∈ D,
        (v.val + 1) % (3*k) = w.val ∨ (w.val + 1) % (3*k) = v.val := by
  let emb : Fin k ↪ Fin (3*k) :=
    ⟨fun i => ⟨3 * i.val, by have := i.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      change 3 * i.val = 3 * j.val at he
      omega⟩
  let D := Finset.univ.map emb
  refine ⟨D, by simp [D], ?_⟩
  intro v
  have hv := v.isLt
  have hk : 0 < k := by omega
  have hr : v.val % 3 < 3 := Nat.mod_lt _ (by decide)
  have qlt : v.val / 3 < k := by omega
  let q : Fin k := ⟨v.val / 3, qlt⟩
  have inD (i : Fin k) : emb i ∈ D := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  by_cases h0 : v.val % 3 = 0
  · left
    have he : emb q = v := Fin.ext (by change 3 * (v.val / 3) = v.val; omega)
    rw [← he]
    exact inD _
  right
  by_cases h1 : v.val % 3 = 1
  · refine ⟨emb q, inD _, Or.inr ?_⟩
    change (3 * (v.val / 3) + 1) % (3*k) = v.val
    rw [show 3 * (v.val / 3) + 1 = v.val by omega, Nat.mod_eq_of_lt hv]
  · by_cases hlast : v.val + 1 = 3*k
    · refine ⟨emb ⟨0,hk⟩,inD _,Or.inl ?_⟩
      change (v.val + 1) % (3*k) = 0
      simp [hlast]
    · let nxt : Fin k := ⟨v.val / 3 + 1, by omega⟩
      refine ⟨emb nxt,inD _,Or.inl ?_⟩
      change (v.val + 1) % (3*k) = 3 * (v.val / 3 + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega


/-- A compatible spanning decomposition into cycles with lengths divisible
by three suffices for the cubic-domination bound. The ambient graph may have
additional edges. This lemma does not assert existence of the decomposition. -/
private theorem spanning_cycle_three_cover {I V : Type} [Fintype I] [Fintype V]
    (k : I → ℕ) (G : SimpleGraph V)
    (e : (Σ i, Fin (3 * k i)) ≃ V)
    (adj : ∀ (i : I) (a b : Fin (3*k i)),
      ((a.val + 1) % (3*k i) = b.val ∨ (b.val + 1) % (3*k i) = a.val) →
      G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)) :
    ∃ D : Finset V, D.card ≤ Fintype.card V / 3 ∧
      ∀ v : V, v ∈ D ∨ ∃ w ∈ D, G.Adj v w := by
  classical
  choose cover hcard hdom using fun i : I => cycle_three_cover (k i)
  let coverTotal := (Finset.univ : Finset I).sigma cover
  let D := coverTotal.map e.toEmbedding
  have ha : D.card = ∑ i : I, k i := by
    simp [D,coverTotal,Finset.card_sigma,hcard]
  have hv : Fintype.card V = 3 * ∑ i : I, k i := by
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    simp [Finset.mul_sum]
  refine ⟨D,by rw [ha,hv]; omega,?_⟩
  intro v
  rcases h : e.symm v with ⟨i,a⟩
  have ev : e ⟨i,a⟩ = v := by rw [← h, e.apply_symm_apply]
  have mem_cover (j : Fin (3*k i)) (hj : j ∈ cover i) : e ⟨i,j⟩ ∈ D :=
    Finset.mem_map.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  rcases hdom i a with h | ⟨w,hw,he⟩
  · left
    rw [← ev]
    exact mem_cover a h
  · right
    exact ⟨e ⟨i,w⟩,mem_cover w hw,ev ▸ adj i a w he⟩


/-- Without a suitable cycle decomposition, and without a four-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → G.Colorable 2 →
    (¬ ∃ (I : Type) (_ : Fintype I) (k : I → ℕ) (e : (Σ i, Fin (3*k i)) ≃ V),
      ∀ (i : I) (a b : Fin (3*k i)),
        ((a.val+1) % (3*k i) = b.val ∨ (b.val+1) % (3*k i) = a.val) →
        G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)) →
    (¬ ∃ f : Fin 4 ↪ V, ∀ a : Fin 4, G.Adj (f a) (f (a+1))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Without a suitable cycle decomposition, but with a four-cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → G.Colorable 2 →
    (¬ ∃ (I : Type) (_ : Fintype I) (k : I → ℕ) (e : (Σ i, Fin (3*k i)) ≃ V),
      ∀ (i : I) (a b : Fin (3*k i)),
        ((a.val+1) % (3*k i) = b.val ∨ (b.val+1) % (3*k i) = a.val) →
        G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)) →
    (∃ f : Fin 4 ↪ V, ∀ a : Fin 4, G.Adj (f a) (f (a+1))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3.H1 := by
  intro no_square has_square V _ _ G _ hreg hconn hcard hcolor
  by_cases fac : ∃ (I : Type) (_ : Fintype I) (k : I → ℕ) (e : (Σ i, Fin (3*k i)) ≃ V),
      ∀ (i : I) (a b : Fin (3*k i)),
        ((a.val+1) % (3*k i) = b.val ∨ (b.val+1) % (3*k i) = a.val) →
        G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)
  · obtain ⟨I, hI, k, e, hE⟩ := fac
    let _ := hI
    obtain ⟨D,hD,hdom⟩ := spanning_cycle_three_cover k G e hE
    exact ⟨D,hdom,by omega⟩
  by_cases sq : ∃ f : Fin 4 ↪ V, ∀ a : Fin 4, G.Adj (f a) (f (a+1))
  · exact has_square V G hreg hconn hcard hcolor fac sq
  · exact no_square V G hreg hconn hcard hcolor fac sq

end OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1

