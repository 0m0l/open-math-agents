-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«813»
import Mathlib

/-!
# Reduction Erdos813.erdos_813.R4

A reduction of Erdős Problem 813 to three separate statements: H1 (a finite
seven-vertex obstruction), H2 (the forbidden-subgraph graph construction on all
sizes), and H3 (the already proved lower bound). The main theorem converts an H2
graph on Fin N into the complement-wise EverySevenHasTriangle property via H1,
bounds h(N) by its independence number, and finishes with elementary real-power
arithmetic.
-/

open SimpleGraph Filter Asymptotics

namespace OMA.R_Erdos813_erdos_813_R4

/- ### The seven-vertex obstruction and the three hypotheses -/

/-- Edge set of the seven-vertex Moser spindle used in the finite local obstruction. -/
private def spindleEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}

/-- The seven-vertex Moser spindle. -/
private def M : SimpleGraph (Fin 7) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ spindleEdges ∨ (b, a) ∈ spindleEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Finite local obstruction: every `K₄`-free graph on seven vertices without an
independent triple contains `M`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 7 →
    ∀ G : SimpleGraph V, G.CliqueFree 4 →
      (∀ t : Finset V, t.card = 3 → ¬ G.IsIndepSet (t : Set V)) →
      SimpleGraph.IsContained M G

/-- The upper-bound graph construction: for every `n ≥ N₀` a `K₄`-free `M`-free graph
on `Fin n` with independence number at most `k`, where `k^(2q) ≤ C n^(q-2)`. -/
def H2 : Prop :=
  ∃ q : ℕ, 3 ≤ q ∧ ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ H : SimpleGraph (Fin n),
      H.CliqueFree 4 ∧ ¬ SimpleGraph.IsContained M H ∧
      ∃ k : ℕ, k ^ (2 * q) ≤ C * n ^ (q - 2) ∧ H.indepNum ≤ k

/-- The already-proved lower half of Erdős 813. -/
def H3 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ (fun n : ℕ => (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop]
    (fun n : ℕ => (Erdos813.h n : ℝ))

/- ### Elementary helper lemmas -/

lemma isIndepSet_map_of_isIndepSet_comap {α β : Type*} (f : α ↪ β)
    {G : SimpleGraph β} {s : Finset α}
    (hs : (G.comap f).IsIndepSet (s : Set α)) :
    G.IsIndepSet (s.map f : Finset β) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hs ha hb (fun h => hxy (congrArg f h))

lemma cliqueNum_compl_le_of_indepNum_le {n : ℕ} {H : SimpleGraph (Fin n)} {k : ℕ}
    (h : H.indepNum ≤ k) : Hᶜ.cliqueNum ≤ k := by
  rw [SimpleGraph.cliqueNum_compl]
  exact h

lemma everySevenHasTriangle_of_local {n : ℕ} {H : SimpleGraph (Fin n)}
    (hfree : H.CliqueFree 4) (hnot : ¬ SimpleGraph.IsContained M H)
    (hloc : H1) : Erdos813.EverySevenHasTriangle Hᶜ := by
  intro S hS
  by_contra hno
  push Not at hno
  let emb : S ↪ Fin n := Function.Embedding.subtype (fun x : Fin n => x ∈ S)
  let G : SimpleGraph S := H.comap emb
  have hcard : Fintype.card S = 7 := by simpa using hS
  have hGle : SimpleGraph.IsContained G H := (SimpleGraph.Embedding.comap emb H).isContained
  have hGfree : G.CliqueFree 4 := SimpleGraph.CliqueFree.comap hGle hfree
  have hnoind : ∀ t : Finset S, t.card = 3 → ¬ G.IsIndepSet (t : Set S) := by
    intro t ht hti
    have hti' : G.IsIndepSet (t : Set S) := hti
    have hHindep : H.IsIndepSet (t.map emb : Finset (Fin n)) := by
      -- map `t` along the subtype embedding
      have himg : H.IsIndepSet (t.map emb : Finset (Fin n)) :=
        isIndepSet_map_of_isIndepSet_comap emb hti'
      exact himg
    have hcard3 : (t.map emb : Finset (Fin n)).card = 3 := by
      rw [Finset.card_map, ht]
    have hsub : (t.map emb : Finset (Fin n)) ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    have hcl : Hᶜ.IsNClique 3 (t.map emb : Finset (Fin n)) :=
      (SimpleGraph.isNClique_compl (G := H)).mpr ⟨hHindep, hcard3⟩
    exact hno (t.map emb : Finset (Fin n)) hsub hcl
  exact hnot (SimpleGraph.IsContained.trans (hloc S hcard G hGfree hnoind) hGle)


/- ### Arithmetic and main assembly -/

lemma real_k_bound {q C k n : ℕ} (hq : 3 ≤ q) (_hC : 0 < C)
    (hk : k ^ (2 * q) ≤ C * n ^ (q - 2)) :
    (k : ℝ) ≤ (C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ)) *
      ((n : ℝ) ^ (1 / 2 - 1 / (q : ℝ))) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h2qR : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * q by omega)
  have hkR : (k : ℝ) ^ ((2 * q : ℕ) : ℝ) ≤
      (C : ℝ) * (n : ℝ) ^ ((q - 2 : ℕ) : ℝ) := by
    simp only [Real.rpow_natCast]
    exact_mod_cast hk
  have hbound := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) hkR
    (le_of_lt (one_div_pos.mpr h2qR))
  have hL : ((k : ℝ) ^ ((2 * q : ℕ) : ℝ)) ^ (1 / ((2 * q : ℕ) : ℝ)) = (k : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg k)]
    have hmul : ((2 * q : ℕ) : ℝ) * (1 / ((2 * q : ℕ) : ℝ)) = 1 := by
      rw [one_div]
      exact mul_inv_cancel₀ (ne_of_gt h2qR)
    rw [hmul, Real.rpow_one]
  have hR : ((C : ℝ) * (n : ℝ) ^ ((q - 2 : ℕ) : ℝ)) ^
      (1 / ((2 * q : ℕ) : ℝ)) =
      (C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ)) *
      ((n : ℝ) ^ (1 / 2 - 1 / (q : ℝ))) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    congr 1
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [hL, hR] at hbound
  exact hbound

theorem main : H1 → H2 → H3 → type_of% @Erdos813.erdos_813 := by
  intro hloc hsq hlow
  obtain ⟨c1, hc1, hbig1⟩ := hlow
  obtain ⟨q, hq, C, N0, hC, hforall⟩ := hsq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨c1, hc1, 1 / (q : ℝ), one_div_pos.mpr hqR, hbig1, ?_⟩
  refine Asymptotics.isBigO_iff.mpr
    ⟨(C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ)), ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨N0, fun N hN => hN⟩] with N hN
  obtain ⟨H, hHfree, hHnot, k, hkpow, hHalpha⟩ := hforall N hN
  have htri : Erdos813.EverySevenHasTriangle Hᶜ :=
    everySevenHasTriangle_of_local hHfree hHnot hloc
  have hhmem : Hᶜ.cliqueNum ∈
      {k : ℕ | ∃ G : SimpleGraph (Fin N), Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k} :=
    ⟨Hᶜ, htri, rfl⟩
  have hhN : Erdos813.h N ≤ k :=
    (Nat.sInf_le hhmem).trans (cliqueNum_compl_le_of_indepNum_le hHalpha)
  have hkreal := real_k_bound hq hC hkpow
  have hhle : (Erdos813.h N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhN
  have hnorm : ‖(Erdos813.h N : ℝ)‖ ≤
      ((C : ℝ) ^ (1 / ((2 * q : ℕ) : ℝ))) *
        ‖(N : ℝ) ^ (1 / 2 - 1 / (q : ℝ) : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact le_trans hhle hkreal
  exact hnorm

end OMA.R_Erdos813_erdos_813_R4
