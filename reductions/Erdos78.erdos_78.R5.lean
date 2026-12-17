import FormalConjectures.ErdosProblems.«78»
import Mathlib

/-!
# Dyadic Power-of-Two Reduction (`Erdos78.erdos_78.R5`) via Induced Subgraph Embedding

Reduces the weakly explicit Ramsey graph conjecture (`Erdos78.erdos_78`) to power-of-two vertex
counts `n = 2 ^ m` (`H1`) together with polynomial-time stability under unary padding to the
next power of two `2 ^ (Nat.log2 n + 1)` (`H2`). Proves unconditionally that:
1. Embedding `Fin n ↪ Fin (2 ^ (Nat.log2 n + 1))` via `Fin.castLE` reflects cliques and
   independent sets, transferring `NoHomogeneousSet` from `2 ^ (Nat.log2 n + 1)` to `n`;
2. For every `n ≥ 4` and `c > 0`, `c * (Nat.log2 n + 1) ≤ (2 * c / Real.log 2) * Real.log n`,
   preserving the logarithmic homogeneous-set bound up to the explicit constant `2 / log 2`.
-/

open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_R5

private lemma noHomogeneousSet_mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : NoHomogeneousSet G k₁) (hle : k₁ ≤ k₂) : NoHomogeneousSet G k₂ :=
  ⟨h.1.mono hle, h.2.mono hle⟩

private lemma noHomogeneousSet_of_castLE {n N k : ℕ} (hle : n ≤ N)
    (adj' : List Bool × ℕ × ℕ → Bool) (adj : List Bool × ℕ × ℕ → Bool)
    (hagree : ∀ u v : Fin n,
      adj' (List.replicate n true, u, v) = adj (List.replicate N true, u, v))
    (hN : NoHomogeneousSet (explicitGraph adj N) k) :
    NoHomogeneousSet (explicitGraph adj' n) k := by
  let f : Fin n ↪ Fin N := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  have hiff : ∀ u v : Fin n,
      (explicitGraph adj' n).Adj u v ↔ (explicitGraph adj N).Adj (f u) (f v) := by
    intro u v
    simp only [explicitGraph, SimpleGraph.fromRel_adj, f, Function.Embedding.coeFn_mk,
      Fin.val_castLE]
    have hne : u ≠ v ↔ Fin.castLE hle u ≠ Fin.castLE hle v :=
      ⟨fun h h' => h (Fin.castLE_injective hle h'), fun h h' => h (congrArg _ h')⟩
    rw [hagree u v, hagree v u, hne]
  constructor
  · intro s hs
    apply hN.1 (s.map f)
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
    exact (hiff u v).mp (hs.1 hu hv (fun huv => hab (congrArg f huv)))
  · intro s hs
    apply hN.2 (s.map f)
    refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hab (congrArg f h)
    have hnot : ¬ (explicitGraph adj' n).Adj u v := (hs.1 hu hv huv).2
    exact ⟨hab, fun h => hnot ((hiff u v).mpr h)⟩

private lemma log2_add_one_le {n : ℕ} (hn : 4 ≤ n) :
    ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log n := by
  have hlog2_ge : 2 ≤ Nat.log2 n := by
    rw [Nat.le_log2 (by omega)]
    omega
  have hpow_le : (2 : ℕ) ^ (Nat.log2 n) ≤ n := (Nat.le_log2 (by omega)).mp le_rfl
  have hpow_le_r : ((2 : ℝ) ^ (Nat.log2 n)) ≤ (n : ℝ) := by exact_mod_cast hpow_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log2 n) := by positivity
  have hlog_le : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log hpow_pos hpow_le_r
    rwa [Real.log_pow] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log2 n : ℝ) := by
    have hge : (2 : ℝ) ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hlog2_ge
    push_cast
    linarith
  calc ((Nat.log2 n + 1 : ℕ) : ℝ)
      ≤ 2 * (Nat.log2 n : ℝ) := hstep
    _ = (2 / Real.log 2) * ((Nat.log2 n : ℝ) * Real.log 2) := by
        field_simp [hlog2_pos.ne']
    _ ≤ (2 / Real.log 2) * Real.log n := by
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- Power-of-two weakly explicit Ramsey graph family: for all sufficiently large `m`, the graph
on `2 ^ m` vertices has no clique or independent set of size `⌈c * m⌉₊`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ m : ℕ in atTop, NoHomogeneousSet (explicitGraph adj (2 ^ m)) ⌈c * (m : ℝ)⌉₊

/-- Polynomial-time closure under unary padding to the next power of two `2 ^ (Nat.log2 |xs| + 1)`. -/
def H2 : Prop :=
  ∀ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj →
    IsPolyTime (fun p : List Bool × ℕ × ℕ =>
      adj (List.replicate (2 ^ (Nat.log2 p.1.length + 1)) true, p.2.1, p.2.2))

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78 := by
  rintro ⟨c, hc, adj, hadj, hev⟩ hpad
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * c / Real.log 2, by positivity,
    fun p => adj (List.replicate (2 ^ (Nat.log2 p.1.length + 1)) true, p.2.1, p.2.2),
    hpad adj hadj, ?_⟩
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨M, hM⟩ := hev
  refine ⟨max 4 (2 ^ M), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
  have hlogM : M ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hnM
  have hm : M ≤ Nat.log2 n + 1 := by omega
  have hbase := hM (Nat.log2 n + 1) hm
  have hlt : n < 2 ^ (Nat.log2 n + 1) := by
    have h := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self (Nat.log2 n))
    exact h
  have hsub := noHomogeneousSet_of_castLE (le_of_lt hlt)
    (fun p => adj (List.replicate (2 ^ (Nat.log2 p.1.length + 1)) true, p.2.1, p.2.2))
    adj
    (fun u v => by simp [List.length_replicate])
    hbase
  have hceil : ⌈c * ((Nat.log2 n + 1 : ℕ) : ℝ)⌉₊ ≤ ⌈(2 * c / Real.log 2) * Real.log n⌉₊ := by
    apply Nat.ceil_mono
    have hle := log2_add_one_le hn4
    calc c * ((Nat.log2 n + 1 : ℕ) : ℝ)
        ≤ c * ((2 / Real.log 2) * Real.log n) := mul_le_mul_of_nonneg_left hle hc.le
      _ = (2 * c / Real.log 2) * Real.log n := by ring
  exact noHomogeneousSet_mono hsub hceil

end OMA.R_Erdos78_erdos_78_R5
