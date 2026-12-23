import OMAReductions.R_mse_23945_R1
import Mathlib

/-!
# Reduction of Math.SE 23945.R1.H2 (reconstruction of partial 2-trees / K_4-minor-free graphs)

We reduce the open non-regular `K_4`-minor-free reconstruction problem `OMA.R_mse_23945_R1.H2`
unconditionally to four disjoint structural branches (`H1`, `H2`, `H3`, `H4`) on connected
`K_4`-minor-free graphs of order `|V| ≥ 5` satisfying both a degree-association obstruction
and a full-length walk-profile collision obstruction:

1. **Full-length spectral walk equality** (`theory_diag`, `theory_walks`, `theory_walks_full`):
   Using card-to-trace equality for both `A = G.adjMatrix ℚ` and `A + J` via the idempotent
   row-deletion projection `P_v = 1 - single v v 1`, we prove that for any deck bijection `σ`,
   the walk totals `w_k(v) = ∑ u, (A ^ k) v u` agree with `w_k^H(σ v)` for all `k < |V|`
   (including `k = |V| - 1`), hence `deg_G(v) = deg_H(σ v)` pointwise and any pair `(G, H)`
   where `G` admits no walk-profile collision `(v, S, T)` through `k + 1 < |V|` satisfies
   `σ : G ≃g H` directly.
2. **Degree-forced neighborhood reconstruction** (`theory_degree_forced_iso`, crediting
   LDJAI desk note #934055; cf. #2388196): whenever some vertex `v` has no non-neighbor `w ≠ v`
   with `deg(w) + 1 = deg(u)` for any neighbor `u` of `v`, cumulative degree counts force the
   card isomorphism `G - v ≃g H - σ v` to extend by `v ↦ σ v` to `G ≃g H`. This subsumes
   regular graphs, isolated vertices, and universal vertices.
3. **Kelly's induced subgraph lemma and disconnected reconstruction** (`kelly_induced_count`,
   `connected_iff_of_sameDeck`, `disconnected_iso_of_sameDeck`): connectedness is deck-recognizable
   via having at least two connected cards, and all disconnected graphs are unconditionally
   reconstructed by downward induction on connected-component order.
4. **Small order elimination** (`small_order_iso`): all connected non-degree-forced graphs with
   `3 ≤ |V| ≤ 4` reduce uniquely to the path `P_4` and are reconstructed unconditionally.
5. **Dirac minimum-degree theorem** (`dirac_min_deg_le_two`): every `K_4`-minor-free graph on
   `|V| ≥ 3` vertices has a vertex of degree at most `2` (proved via elementary cycle and
   2-cut induction without Menger's theorem), forcing `δ(G) ∈ {1, 2}` on all remaining
   connected graphs.

The four disjoint leaves (equivalent to `OMA.R_mse_23945_R1.H2` by `exact_equivalence`) are:
* `H1`: Trees (`G.IsAcyclic`, classical Kelly 1957 target);
* `H2`: Connected cyclic `K_4`-minor-free graphs with a leaf (`δ(G) = 1`);
* `H3`: Separable `K_4`-minor-free graphs with minimum degree `2` (classical Bondy 1969 target);
* `H4`: 2-connected `K_4`-minor-free graphs with minimum degree `2`, no degree-forced vertex,
  and a walk-profile collision through all `k + 1 < |V|` (the core open partial-2-tree case).
-/

namespace OMA.R_mse_23945_R1_H2_R1

open Finset OMA.S_mse_23945

section SpectralWalks
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem theory_one_entry (A B : Matrix V V ℚ) (v : V) :
    (A * Matrix.single v v (1 : ℚ) * B) v v = A v v * B v v := by
  simp [Matrix.mul_apply, Matrix.single, ite_and]

private theorem theory_mix (A B : Matrix V V ℚ) (v w : V) (i j : ℕ)
    (h : ∀ k : ℕ, k ≤ i + j → (A ^ k) v v = (B ^ k) w w) :
    (A * (((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * A) ^ i * A ^ j) v v -
    (B * (((1 : Matrix V V ℚ) - Matrix.single w w (1 : ℚ)) * B) ^ i * B ^ j) w w =
    (A ^ (i + j + 1)) v v - (B ^ (i + j + 1)) w w := by
  induction i generalizing j with
  | zero => simp [pow_succ']
  | succ i ih =>
    have r := ih (j+1) (fun k hk => h k (by omega))
    have s := ih 0 (fun k hk => h k (by omega))
    rw [h _ (by omega)] at s
    simp only [pow_zero, mul_one, sub_self, sub_eq_zero] at s
    have step (M : Matrix V V ℚ) (u : V) :
        let E := ((1 : Matrix V V ℚ) - Matrix.single u u (1 : ℚ)) * M
        (M * E ^ (i+1) * M ^ j) u u = (M * E ^ i * M ^ (j+1)) u u -
          (M * E ^ i) u u * (M ^ (j+1)) u u := by
      intro E
      rw [pow_succ, ← mul_assoc, mul_assoc (M * E ^ i)]
      have ht : E * M ^ j = M ^ (j+1) - Matrix.single u u (1 : ℚ) * M ^ (j+1) := by
        dsimp [E]
        rw [mul_assoc, ← pow_succ', sub_mul, one_mul]
      rw [ht, mul_sub, ← mul_assoc (M * E ^ i) (Matrix.single u u (1 : ℚ)),
          Matrix.sub_apply, theory_one_entry]
    rw [step A v, step B w, s, h (j+1) (by omega),
        show i.succ + j + 1 = i + (j+1) + 1 by omega, ← r]
    ring

private theorem theory_trace_step (A B : Matrix V V ℚ) (v w : V) (k : ℕ)
    (h : ∀ j : ℕ, j < k → (A ^ j) v v = (B ^ j) w w)
    (hc : Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * A) ^ k) =
        Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single w w (1 : ℚ)) * B) ^ k)) :
    Matrix.trace (A^k) - Matrix.trace (B^k) =
       (k : ℚ) * ((A ^ k) v v - (B ^ k) w w) := by
  let C := ((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * A
  let D := ((1 : Matrix V V ℚ) - Matrix.single w w (1 : ℚ)) * B
  have step (M : Matrix V V ℚ) (u : V) (i j : ℕ) :
      let E := ((1 : Matrix V V ℚ) - Matrix.single u u (1 : ℚ)) * M
      (E^i * M^(j+1)).trace - (E^(i+1) * M^j).trace =
       (M * E^i * M^j) u u := by
    intro E
    rw [pow_succ' E, mul_assoc E, Matrix.trace_mul_comm E, pow_succ M,
        ← mul_assoc, ← Matrix.trace_sub, ← mul_sub]
    have hl : M - E = Matrix.single u u (1 : ℚ) * M := by
      dsimp [E]
      rw [sub_mul, one_mul, sub_sub_cancel]
    rw [hl, ← mul_assoc, Matrix.trace_mul_comm _ M, ← mul_assoc, ← mul_assoc,
        Matrix.trace_mul_single]
    simp
  have aux (i j : ℕ) (hij : i+j=k) :
      (A^k).trace - (B^k).trace -
        ((C^i * A^j).trace - (D^i * B^j).trace) =
        (i : ℚ) * ((A^k) v v - (B^k) w w) := by
    induction i generalizing j with
    | zero =>
      rw [Nat.zero_add] at hij
      subst j
      simp
    | succ i ih =>
      have s := theory_mix A B v w i j (fun l hl => h l (by omega))
      rw [show i+j+1=k by omega] at s
      have l := step A v i j
      have r := step B w i j
      have e := ih (j+1) (by omega)
      push_cast
      dsimp [C,D] at e ⊢
      dsimp only at l r
      linarith
  have a := aux k 0 (by omega)
  simpa only [C,D,pow_zero,mul_one,hc,sub_self,sub_zero] using a

private theorem theory_diag (A B : Matrix V V ℚ) (σ : V ≃ V)
    (hcard : ∀ v : V, ∀ k : ℕ,
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * A) ^ k) =
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) (1 : ℚ)) * B) ^ k)) :
    ∀ k : ℕ, k < Fintype.card V → ∀ v : V, (A ^ k) v v = (B ^ k) (σ v) (σ v)

 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk v
    by_cases hz : k = 0
    · simp [hz]
    have eq (w : V) := theory_trace_step A B w (σ w) k
      (fun j hj => ih j hj (by omega) w) (hcard w k)
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => eq w)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, σ.sum_comp (fun i => (B^k) i i)] at hsum
    change (Fintype.card V : ℚ) * ((A^k).trace - (B^k).trace) =
        (k : ℚ) * ((A^k).trace - (B^k).trace) at hsum
    have hc : (k : ℚ) < Fintype.card V := by exact_mod_cast hk
    have he := (mul_eq_zero.mp (show ((Fintype.card V : ℚ) - k) *
        ((A^k).trace - (B^k).trace) = 0 by rw [sub_mul, hsum, sub_self])).resolve_left
          (sub_ne_zero.mpr hc.ne')
    have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq v).symm.trans he)).resolve_left hn)
private theorem theory_walk_step (A E : Matrix V V ℚ)
    (h : E = A + Matrix.of fun _ _ => (1 : ℚ)) (i j : ℕ) (v w : V) :
    (E^(i+1) * A^j) v w = (E^i * A^(j+1)) v w +
      (∑ u, (E^i) v u) * (∑ u, (A^j) u w) := by
  have hs : (E^i * E) * A^j = E^i * A^(j+1) +
      (E^i * (Matrix.of fun _ _ : V => (1 : ℚ))) * A^j := by
    conv_lhs => lhs; rhs; rw [h]
    rw [mul_add,add_mul,mul_assoc,pow_succ']
  rw [pow_succ,hs,Matrix.add_apply]
  congr 1
  simp [Matrix.mul_apply, Finset.mul_sum]

private theorem theory_shift_walk (A B E F : Matrix V V ℚ) (σ : V ≃ V)
    (h : E = A + Matrix.of fun _ _ => (1 : ℚ))
    (h' : F = B + Matrix.of fun _ _ => (1 : ℚ))
    (k : ℕ) (low : ∀ i : ℕ, i < k → ∀ v : V,
        (∑ u, (A ^ i) v u) = ∑ u, (B ^ i) (σ v) u) :
    ∀ i : ℕ, i ≤ k → ∀ v : V,
      (∑ u, (E^i) v u) - (∑ u, (F^i) (σ v) u) =
      (∑ u, (A^i) v u) - (∑ u, (B^i) (σ v) u) := by
  have aux (i j : ℕ) (hij : i+j ≤ k) (v : V) :
      (∑ u, (E^i * A^j) v u) - (∑ u, (F^i * B^j) (σ v) u) =
      (∑ u, (A^(i+j)) v u) - (∑ u, (B^(i+j)) (σ v) u) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      have t := ih 0 (by omega)
      simp only [pow_zero,mul_one,Nat.add_zero, low i (by omega), sub_self, sub_eq_zero] at t
      have s : (∑ w, ∑ u, (A^j) u w) = ∑ w, ∑ u, (B^j) u w := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun w u => (B^j) u w)]
        simp_rw [low j (by omega)]
        exact σ.sum_comp (fun i => ∑ w, (B^j) i w)
      simp_rw [theory_walk_step A E h, theory_walk_step B F h', Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [s,t,show i.succ+j=i+(j+1) by omega, ← ih (j+1) (by omega)]
      ring
  intro i hi v
  simpa using aux i 0 (by omega) v

private theorem theory_walk_twice (A B E F : Matrix V V ℚ) (σ : V ≃ V)
    (ha : A.IsSymm) (hb : B.IsSymm)
    (h : E = A + Matrix.of fun _ _ => (1 : ℚ))
    (h' : F = B + Matrix.of fun _ _ => (1 : ℚ))
    (k : ℕ) (low : ∀ i : ℕ, i < k → ∀ v : V,
        (∑ u, (A ^ i) v u) = ∑ u, (B ^ i) (σ v) u) (v : V) :
    (E^(k+1)) v v - (F^(k+1)) (σ v) (σ v) =
    ((A^(k+1)) v v - (B^(k+1)) (σ v) (σ v)) +
      2 * ((∑ u, (A^k) v u) - (∑ u, (B^k) (σ v) u)) := by
  by_cases hk : k = 0
  · subst k
    simp [h,h',Matrix.one_apply]
  have lift := theory_shift_walk A B E F σ h h' k low
  have aux (i j : ℕ) (he : i+j=k) :
      (E^(i+1) * A^j) v v - (F^(i+1) * B^j) (σ v) (σ v) =
      ((A^(k+1)) v v - (B^(k+1)) (σ v) (σ v)) +
        (∑ u, (A^k) v u) - (∑ u, (B^k) (σ v) u) +
        (if j=0 then (∑ u, (A^k) v u) - (∑ u, (B^k) (σ v) u) else 0) := by
    induction i generalizing j with
    | zero =>
      rw [Nat.zero_add] at he
      subst j
      rw [theory_walk_step A E h, theory_walk_step B F h',if_neg hk]
      simp only [pow_zero, one_mul, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      have ea (u : V) := (ha.pow k).apply v u
      have eb (u : V) := (hb.pow k).apply (σ v) u
      simp_rw [ea,eb]
      ring
    | succ i ih =>
      have t := ih (j+1) (by omega)
      rw [if_neg (by omega : j+1 ≠ 0)] at t
      rw [theory_walk_step A E h, theory_walk_step B F h']
      by_cases hj : j=0
      · subst j
        rw [Nat.add_zero] at he
        rw [if_pos rfl]
        have e := lift (i+1) (by omega) v
        rw [← he]
        simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ,
          if_true,mul_one]
        rw [← he] at t
        linarith
      · rw [if_neg hj]
        have e := lift (i+1) (by omega) v
        rw [low (i+1) (by omega),sub_self,sub_eq_zero] at e
        have s : (∑ u, (A^j) u v) = ∑ u, (B^j) u (σ v) := by
          have ea (u : V) := (ha.pow j).apply v u
          have eb (u : V) := (hb.pow j).apply (σ v) u
          simp_rw [ea,eb]
          exact low j (by omega) v
        rw [e,s]
        linarith
  have e := aux k 0 (by omega)
  simp only [pow_zero,mul_one,if_true] at e
  linarith
private theorem theory_walks (A B : Matrix V V ℚ) (σ : V ≃ V)
    (ha : A.IsSymm) (hb : B.IsSymm)
    (hd : ∀ k : ℕ, k < Fintype.card V → ∀ v : V, (A ^ k) v v = (B ^ k) (σ v) (σ v))
    (he : ∀ k : ℕ, k < Fintype.card V → ∀ v : V,
       ((A + Matrix.of fun _ _ : V => (1 : ℚ)) ^ k) v v =
       ((B + Matrix.of fun _ _ : V => (1 : ℚ)) ^ k) (σ v) (σ v)) :
    ∀ k : ℕ, k + 1 < Fintype.card V → ∀ v : V,
      (∑ u, (A ^ k) v u) = ∑ u, (B ^ k) (σ v) u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk v
    have e := theory_walk_twice A B _ _ σ ha hb rfl rfl k
      (fun i hi => ih i hi (by omega)) v
    rw [hd _ hk v,he _ hk v] at e
    linarith

private theorem theory_walk_total (A : Matrix V V ℚ) (ha : A.IsSymm) (m : ℕ) :
    (∑ v, ∑ u, (A^(m+1)) v u) =
    ∑ i, (∑ v, (A^1) i v) * (∑ u, (A^m) i u) := by
  rw [pow_succ' A m]
  simp only [pow_one, Matrix.mul_apply]
  have e (v i : V) : A v i = A i v := ha.apply i v
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun v i => A v i * (A ^ m) i _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact congrArg (fun x => x * (∑ u, (A ^ m) i u)) (Finset.sum_congr rfl (fun v _ => e v i))


private theorem theory_walks_full (A B : Matrix V V ℚ) (σ : V ≃ V)
    (ha : A.IsSymm) (hb : B.IsSymm) (hn : 3 ≤ Fintype.card V)
    (hcard : ∀ v : V, ∀ k : ℕ,
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * A) ^ k) =
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) (1 : ℚ)) * B) ^ k))
    (hplus : ∀ v : V, ∀ k : ℕ,
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) *
        (A + Matrix.of fun _ _ : V => (1 : ℚ))) ^ k) =
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) (1 : ℚ)) *
        (B + Matrix.of fun _ _ : V => (1 : ℚ))) ^ k)) :
    ∀ k : ℕ, k < Fintype.card V → ∀ v : V,
      (∑ u, (A ^ k) v u) = ∑ u, (B ^ k) (σ v) u := by
  let E := A + Matrix.of fun _ _ : V => (1 : ℚ)
  let F := B + Matrix.of fun _ _ : V => (1 : ℚ)
  have hd := theory_diag A B σ hcard
  have he := theory_diag E F σ hplus
  have low := theory_walks A B σ ha hb hd he
  intro k hk v
  by_cases hh : k+1 < Fintype.card V
  · exact low k hh v
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let L := fun w => (∑ u, (A ^ (m+1)) w u) - ∑ u, (B ^ (m+1)) (σ w) u
  have const (w : V) :
      (E^(m+2)).trace - (F^(m+2)).trace - ((A^(m+2)).trace - (B^(m+2)).trace) =
        ((m+2 : ℕ) : ℚ) * (2 * L w) := by
    have d := theory_trace_step A B w (σ w) (m+2)
      (fun i hi => hd i (by omega) w) (hcard w _)
    have e := theory_trace_step E F w (σ w) (m+2)
      (fun i hi => he i (by omega) w) (hplus w _)
    have t := theory_walk_twice A B E F σ ha hb rfl rfl (m+1)
      (fun i hi => low i (by omega)) w
    rw [d,e,t]
    dsimp [L]
    ring
  have allv (w : V) : L w = L v := by
    have hc := (const w).symm.trans (const v)
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
      (mul_left_cancel₀ (by positivity : ((m+2 : ℕ) : ℚ) ≠ 0) hc)
  have hs : ∑ w, L w = 0 := by
    dsimp [L]
    rw [Finset.sum_sub_distrib, σ.sum_comp (fun i => ∑ u, (B^(m+1)) i u),
        theory_walk_total A ha, theory_walk_total B hb, sub_eq_zero]
    simp_rw [low 1 (by omega), low m (by omega)]
    exact σ.sum_comp (fun i => (∑ u, (B^1) i u) * (∑ u, (B^m) i u))
  rw [Finset.sum_congr rfl (fun w _ => allv w), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hs
  have hn' : 0 < Fintype.card V := by omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by positivity))

end SpectralWalks

open Classical in
private lemma theory_card_ncard_induce {V : Type} [Finite V] (G : SimpleGraph V) (v : V)
    (u : {u : V | u ≠ v}) :
    ((G.induce {u : V | u ≠ v}).neighborSet u).ncard + (if G.Adj u v then 1 else 0) =
      (G.neighborSet u).ncard := by
  have himg : Subtype.val '' ((G.induce {u : V | u ≠ v}).neighborSet u) =
      G.neighborSet u \ {v} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hy, hyv⟩
      exact ⟨⟨y, hyv⟩, hy, rfl⟩
  have h1 := Set.ncard_image_of_injective ((G.induce {u : V | u ≠ v}).neighborSet u)
    Subtype.val_injective
  rw [himg] at h1
  rw [← h1]
  split_ifs with h
  · exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)
  · simp [Set.sdiff_singleton_eq_self (show v ∉ G.neighborSet u from h)]

private lemma theory_card_ncard_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H)
    (u : α) : (H.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  have : φ '' G.neighborSet u = H.neighborSet (φ u) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (φ.map_adj_iff).2 hw
    · intro hy
      refine ⟨φ.symm y, ?_, by simp⟩
      have : H.Adj (φ u) (φ (φ.symm y)) := by simpa using hy
      exact (φ.map_adj_iff).1 this
  rw [← this, Set.ncard_image_of_injective _ φ.injective]

-- Degree criterion from LDJAI, desk note 934055. Compare cumulative
-- degree counts at just the threshold where the extension would fail.
private theorem theory_degree_forced_iso {V : Type} [Fintype V] (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard)
    (hv : ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨v,hv⟩ := hv
  obtain ⟨φ⟩ := hσ v
  let f : V → V := fun x => if h : x = v then σ v else (φ ⟨x, h⟩).1
  let g : V → V := fun y => if h : y = σ v then v else (φ.symm ⟨y, h⟩).1
  have fne : ∀ x (h : x ≠ v), f x = (φ ⟨x, h⟩).1 := fun x h => dif_neg h
  have gne : ∀ y (h : y ≠ σ v), g y = (φ.symm ⟨y, h⟩).1 := fun y h => dif_neg h
  have fv : f v = σ v := dif_pos rfl
  have gv : g (σ v) = v := dif_pos rfl
  have hl : Function.LeftInverse g f := by
    intro x
    by_cases hx : x = v
    · subst hx
      rw [fv, gv]
    · rw [fne x hx, gne _ (φ ⟨x, hx⟩).2]
      simp
  have hr : Function.RightInverse g f := by
    intro y
    by_cases hy : y = σ v
    · subst hy
      rw [gv, fv]
    · rw [gne y hy, fne _ (φ.symm ⟨y, hy⟩).2]
      simp
  let e : V ≃ V := ⟨f,g,hl,hr⟩
  let D := fun x => (G.neighborSet x).ncard
  let E := fun x => (H.neighborSet (f x)).ncard
  have bal (x : V) :
      D x + (if H.Adj (f x) (σ v) then 1 else 0) =
      E x + (if G.Adj x v then 1 else 0) := by
    by_cases h : x = v
    · subst x
      simp [D,E,fv,hdeg]
    let y : {u : V | u ≠ v} := ⟨x,h⟩
    have a := theory_card_ncard_induce G v y
    have b := theory_card_ncard_induce H (σ v) (φ y)
    rw [theory_card_ncard_iso φ y] at b
    dsimp [E,D]
    rw [fne x h]
    dsimp [y] at a b
    omega
  have count (P : ℕ → ℕ) : ∑ x, P (D x) = ∑ x, P (E x) := by
    simp only [D,E,hdeg]
    exact (σ.sum_comp (fun i => P (H.neighborSet i).ncard)).trans
      (e.sum_comp (fun i => P (H.neighborSet i).ncard)).symm
  have ne (x : V) (hx : G.Adj x v) : H.Adj (f x) (σ v) := by
    by_contra hb
    let P : ℕ → ℕ := fun t => if D x ≤ t then 1 else 0
    have strict : ∑ w, P (E w) < ∑ w, P (D w) := by
      apply Finset.sum_lt_sum
      · intro w _
        have step := bal w
        by_cases hw : w = v
        · subst w
          simp [P,E,D,fv,hdeg]
        by_cases ha : G.Adj w v
        · simp only [if_pos ha] at step
          dsimp [P]
          split_ifs at step ⊢ <;> omega
        · have hs : D w + 1 ≠ D x := hv x hx.symm w hw (fun h => ha h.symm)
          dsimp [P]
          split_ifs at step ⊢ <;> omega
      · refine ⟨x, Finset.mem_univ _, ?_⟩
        have h := bal x
        simp only [if_pos hx, if_neg hb] at h
        simp [P,show ¬ D x ≤ E x by omega]
    exact strict.ne (count P).symm
  have upper (x : V) : D x ≤ E x := by
    have h := bal x
    by_cases ha : G.Adj x v
    · rw [if_pos ha,if_pos (ne x ha)] at h
      omega
    · rw [if_neg ha] at h
      omega
  have key : ∀ u : {u : V | u ≠ v}, G.Adj u v ↔ H.Adj (φ u) (σ v) := by
    intro u
    have he : D u = E u := by
      by_contra hn
      have h : ∑ x, D x < ∑ x, E x := Finset.sum_lt_sum (fun x _ => upper x)
        ⟨u, Finset.mem_univ _, lt_of_le_of_ne (upper u) hn⟩
      exact h.ne (count id)
    have h := bal u
    rw [he, fne _ u.2] at h
    split_ifs at h <;> first | omega | tauto
  refine ⟨⟨⟨f, g, hl, hr⟩, ?_⟩⟩
  intro a b
  show H.Adj (f a) (f b) ↔ G.Adj a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    simp
  · subst ha
    rw [fv, fne b hb, H.adj_comm, ← key ⟨b, hb⟩, G.adj_comm]
  · subst hb
    rw [fv, fne a ha, ← key ⟨a, ha⟩]
  · rw [fne a ha, fne b hb]
    have := φ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
    simpa using this

private theorem idemp_mul_pow {V : Type} [Fintype V] [DecidableEq V]
    (P M : Matrix V V ℚ) (hP : P * P = P) :
    ∀ m : ℕ, (P * M) ^ (m + 1) * P = (P * M * P) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
      have ih := idemp_mul_pow P M hP m
      calc
        (P * M) ^ (m + 2) * P
            = (P * M) ^ (m + 1) * (P * M) * P := by rw [pow_succ]
        _ = (P * M) ^ (m + 1) * (P * P * M * P) := by rw [hP]; simp only [Matrix.mul_assoc]
        _ = ((P * M) ^ (m + 1) * P) * (P * M * P) := by simp only [Matrix.mul_assoc]
        _ = (P * M * P) ^ (m + 1) * (P * M * P) := by rw [ih]
        _ = (P * M * P) ^ (m + 2) := by rw [← pow_succ]

private theorem trace_idemp_mul_pow {V : Type} [Fintype V] [DecidableEq V]
    (P M : Matrix V V ℚ) (hP : P * P = P) (m : ℕ) :
    Matrix.trace ((P * M) ^ (m + 1)) = Matrix.trace ((P * M * P) ^ (m + 1)) := by
  have hleft : P * (P * M) ^ (m + 1) = (P * M) ^ (m + 1) := by
    rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  calc
    Matrix.trace ((P * M) ^ (m + 1))
        = Matrix.trace (P * (P * M) ^ (m + 1)) := by rw [hleft]
    _ = Matrix.trace ((P * M) ^ (m + 1) * P) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((P * M * P) ^ (m + 1)) := by rw [idemp_mul_pow P M hP m]

private theorem proj_idemp {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    ((1 : Matrix V V ℚ) - Matrix.single v v 1) *
      ((1 : Matrix V V ℚ) - Matrix.single v v 1) =
    (1 : Matrix V V ℚ) - Matrix.single v v 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hi : i = v
  · rw [hi]
    simp
  · by_cases hj : j = v
    · rw [hj]
      have hvi : v ≠ i := Ne.symm hi
      simp only [hi, hvi, false_and, ↓reduceIte, sub_zero]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxv : x = v
      · simp [hxv]
      · have hvx : v ≠ x := Ne.symm hxv
        simp [hxv, hvx]
    · have hvi : v ≠ i := Ne.symm hi
      have hvj : v ≠ j := Ne.symm hj
      have hsum : ∑ x : V,
          ((if i = x then (1 : ℚ) else 0) - if v = i ∧ v = x then 1 else 0) *
            ((if x = j then 1 else 0) - if v = x ∧ v = j then 1 else 0) =
          if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [hvi, hvj]
        · intro x _ hxi
          have hix : i ≠ x := hxi.symm
          simp [hvi, hix]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      simp [hvi, hvj]

private theorem proj_sandwich_apply {V : Type} [Fintype V] [DecidableEq V]
    (v : V) (M : Matrix V V ℚ) (i j : V) :
    ((((1 : Matrix V V ℚ) - Matrix.single v v 1) * M *
      ((1 : Matrix V V ℚ) - Matrix.single v v 1) : Matrix V V ℚ)) i j =
    if i = v ∨ j = v then 0 else M i j := by
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hi : i = v
  · rw [hi]
    simp only [true_or, ↓reduceIte, true_and]
    apply Finset.sum_eq_zero
    intro x _
    have h0 : (∑ y : V, ((if v = y then (1 : ℚ) else 0) - if v = y then 1 else 0) * M y x) = 0 := by
      apply Finset.sum_eq_zero; intro y _; ring
    rw [h0, zero_mul]
  · by_cases hj : j = v
    · rw [hj]
      simp only [or_true, ↓reduceIte, and_true]
      apply Finset.sum_eq_zero
      intro x _
      have h0 : ((if x = v then (1 : ℚ) else 0) - if v = x then 1 else 0) = 0 := by
        by_cases hxv : x = v
        · simp [hxv]
        · have hvx : v ≠ x := Ne.symm hxv; simp [hxv, hvx]
      rw [h0, mul_zero]
    · have hvi : v ≠ i := Ne.symm hi
      have hvj : v ≠ j := Ne.symm hj
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [hi, hj, hvi, hvj]
        · intro y _ hyi
          have hiy : i ≠ y := hyi.symm
          simp [hvi, hiy]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      · intro x _ hxj
        simp [hvj, hxj]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'

private theorem pow_conj_entry {V : Type} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Matrix V V ℚ) (π : V ≃ V)
    (hM : ∀ i j : V, M₁ i j = M₂ (π i) (π j)) :
    ∀ k : ℕ, ∀ i j : V, (M₁ ^ k) i j = (M₂ ^ k) (π i) (π j)
  | 0, i, j => by
      simp [Matrix.one_apply, π.injective.eq_iff]
  | k + 1, i, j => by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp π (fun s => (M₂ ^ k) (π i) s * M₂ s (π j))]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_conj_entry M₁ M₂ π hM k i r, hM r j]

private theorem card_trace_eq {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (c : ℚ) :
    ∀ v : V, ∀ k : ℕ,
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v 1) *
        (G.adjMatrix ℚ + Matrix.of fun _ _ => c)) ^ k) =
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) 1) *
        (H.adjMatrix ℚ + Matrix.of fun _ _ => c)) ^ k) := by
  intro v k
  cases k with
  | zero => simp
  | succ m =>
      rw [trace_idemp_mul_pow _ _ (proj_idemp v) m,
          trace_idemp_mul_pow _ _ (proj_idemp (σ v)) m]
      obtain ⟨φ⟩ := hσ v
      let π : V ≃ V :=
        { toFun := fun x => if hx : x = v then σ v else (φ ⟨x, hx⟩).1
          invFun := fun y => if hy : y = σ v then v else (φ.symm ⟨y, hy⟩).1
          left_inv := fun x => by
            by_cases hx : x = v
            · subst hx; simp
            · simp only [dif_neg hx]
              have hne : (φ ⟨x, hx⟩).1 ≠ σ v := (φ ⟨x, hx⟩).2
              simp [dif_neg hne]
          right_inv := fun y => by
            by_cases hy : y = σ v
            · subst hy; simp
            · simp only [dif_neg hy]
              have hne : (φ.symm ⟨y, hy⟩).1 ≠ v := (φ.symm ⟨y, hy⟩).2
              simp [dif_neg hne] }
      have hπv : π v = σ v := dif_pos rfl
      have hM : ∀ i j : V,
          ((((1 : Matrix V V ℚ) - Matrix.single v v 1) *
            (G.adjMatrix ℚ + Matrix.of fun _ _ => c) *
            ((1 : Matrix V V ℚ) - Matrix.single v v 1) : Matrix V V ℚ)) i j =
          ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) 1) *
            (H.adjMatrix ℚ + Matrix.of fun _ _ => c) *
            ((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) 1) : Matrix V V ℚ)) (π i) (π j) := by
        intro i j
        rw [proj_sandwich_apply, proj_sandwich_apply]
        have hi_iff : π i = σ v ↔ i = v := by
          rw [← hπv, π.injective.eq_iff]
        have hj_iff : π j = σ v ↔ j = v := by
          rw [← hπv, π.injective.eq_iff]
        by_cases h : i = v ∨ j = v
        · have h' : π i = σ v ∨ π j = σ v := by
            rcases h with rfl | rfl
            · left; exact hπv
            · right; exact hπv
          simp [h, h']
        · push Not at h
          have hi : i ≠ v := h.1
          have hj : j ≠ v := h.2
          have hpi : π i ≠ σ v := mt hi_iff.mp hi
          have hpj : π j ≠ σ v := mt hj_iff.mp hj
          simp only [hi, hj, hpi, hpj, or_self, ↓reduceIte, Matrix.add_apply,
            SimpleGraph.adjMatrix_apply, Matrix.of_apply]
          have h1 : π i = (φ ⟨i, hi⟩).1 := dif_neg hi
          have h2 : π j = (φ ⟨j, hj⟩).1 := dif_neg hj
          have hadj : G.Adj i j ↔ H.Adj (π i) (π j) := by
            rw [h1, h2]
            exact (φ.map_adj_iff (v := ⟨i, hi⟩) (w := ⟨j, hj⟩)).symm
          simp [hadj]
      simp only [Matrix.trace, Matrix.diag]
      rw [← Equiv.sum_comp π (fun j =>
        ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) 1) *
          (H.adjMatrix ℚ + Matrix.of fun _ _ => c) *
          ((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) 1) : Matrix V V ℚ) ^ (m + 1)) j j)]
      apply Finset.sum_congr rfl
      intro i _
      exact pow_conj_entry _ _ π hM (m + 1) i i

private theorem deg_eq_of_walk1 {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V)
    (hw1 : ∀ v : V, (∑ u : V, (G.adjMatrix ℚ ^ 1) v u) =
      ∑ u : V, (H.adjMatrix ℚ ^ 1) (σ v) u) :
    ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
  intro v
  have hG : (∑ u : V, (G.adjMatrix ℚ ^ 1) v u) = ((G.neighborSet v).ncard : ℚ) := by
    simp only [pow_one, SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter fun u : V => G.Adj v u) = G.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hset]
    have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
      have hcoe := SimpleGraph.coe_neighborFinset G v
      simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
    rw [hnc]
  have hH : (∑ u : V, (H.adjMatrix ℚ ^ 1) (σ v) u) = ((H.neighborSet (σ v)).ncard : ℚ) := by
    simp only [pow_one, SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter fun u : V => H.Adj (σ v) u) = H.neighborFinset (σ v) := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hset]
    have hnc : (H.neighborSet (σ v)).ncard = (H.neighborFinset (σ v)).card := by
      have hcoe := SimpleGraph.coe_neighborFinset H (σ v)
      simpa [hcoe] using Set.ncard_coe_finset (H.neighborFinset (σ v))
    rw [hnc]
  have hq : ((G.neighborSet v).ncard : ℚ) = ((H.neighborSet (σ v)).ncard : ℚ) := by
    rw [← hG, ← hH, hw1 v]
  exact_mod_cast hq

private theorem walk_collision_or_iso {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (m : ℕ) (hm : 2 ≤ m)
    (hwalk : ∀ k : ℕ, k < m → ∀ v : V,
      (∑ u : V, (G.adjMatrix ℚ ^ k) v u) = ∑ u : V, (H.adjMatrix ℚ ^ k) (σ v) u)
    (hno : ¬ ∃ v : V, ∃ S T : Finset V,
      S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
      ∀ k : ℕ, k + 1 < m →
        (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
        ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) :
    Nonempty (G ≃g H) := by
  refine ⟨⟨σ, ?_⟩⟩
  intro v w
  show H.Adj (σ v) (σ w) ↔ G.Adj v w
  by_contra hne
  let S : Finset V := Finset.univ.filter fun u : V => G.Adj v u ∧ ¬ H.Adj (σ v) (σ u)
  let T : Finset V := Finset.univ.filter fun u : V => ¬ G.Adj v u ∧ H.Adj (σ v) (σ u)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u huS huT
    exact ((Finset.mem_filter.mp huT).2.1) ((Finset.mem_filter.mp huS).2.1)
  have hsum : ∀ k : ℕ, k + 1 < m →
      (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
      ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x := by
    intro k hk
    let f : V → ℚ := fun u => ∑ x : V, (G.adjMatrix ℚ ^ k) u x
    have hG_step : (∑ u ∈ Finset.univ.filter (fun u => G.Adj v u), f u) =
        ∑ x : V, (G.adjMatrix ℚ ^ (k + 1)) v x := by
      calc
        ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u), f u
            = ∑ u : V, (G.adjMatrix ℚ v u) * f u := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro u _
              by_cases h : G.Adj v u <;> simp [SimpleGraph.adjMatrix_apply, h]
        _ = ∑ u : V, ∑ x : V, G.adjMatrix ℚ v u * (G.adjMatrix ℚ ^ k) u x := by
              apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
        _ = ∑ x : V, ∑ u : V, G.adjMatrix ℚ v u * (G.adjMatrix ℚ ^ k) u x :=
              Finset.sum_comm
        _ = ∑ x : V, (G.adjMatrix ℚ ^ (k + 1)) v x := by
              apply Finset.sum_congr rfl; intro x _
              rw [pow_succ', Matrix.mul_apply]
    have hH_step : (∑ u ∈ Finset.univ.filter (fun u => H.Adj (σ v) (σ u)), f u) =
        ∑ y : V, (H.adjMatrix ℚ ^ (k + 1)) (σ v) y := by
      have hf_eq : ∀ u : V, f u = ∑ y : V, (H.adjMatrix ℚ ^ k) (σ u) y :=
        fun u => hwalk k (by omega) u
      calc
        ∑ u ∈ Finset.univ.filter (fun u => H.Adj (σ v) (σ u)), f u
            = ∑ u : V, (H.adjMatrix ℚ (σ v) (σ u)) * ∑ y : V, (H.adjMatrix ℚ ^ k) (σ u) y := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro u _
              rw [hf_eq u]
              by_cases h : H.Adj (σ v) (σ u) <;> simp [SimpleGraph.adjMatrix_apply, h]
        _ = ∑ z : V, (H.adjMatrix ℚ (σ v) z) * ∑ y : V, (H.adjMatrix ℚ ^ k) z y :=
              Equiv.sum_comp σ (fun z => H.adjMatrix ℚ (σ v) z * ∑ y : V, (H.adjMatrix ℚ ^ k) z y)
        _ = ∑ z : V, ∑ y : V, H.adjMatrix ℚ (σ v) z * (H.adjMatrix ℚ ^ k) z y := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.mul_sum]
        _ = ∑ y : V, ∑ z : V, H.adjMatrix ℚ (σ v) z * (H.adjMatrix ℚ ^ k) z y :=
              Finset.sum_comm
        _ = ∑ y : V, (H.adjMatrix ℚ ^ (k + 1)) (σ v) y := by
              apply Finset.sum_congr rfl; intro y _
              rw [pow_succ', Matrix.mul_apply]
    have heq_both : (∑ u ∈ Finset.univ.filter (fun u => G.Adj v u), f u) =
        ∑ u ∈ Finset.univ.filter (fun u => H.Adj (σ v) (σ u)), f u := by
      rw [hG_step, hH_step, hwalk (k + 1) hk v]
    let C : Finset V := Finset.univ.filter fun u : V => G.Adj v u ∧ H.Adj (σ v) (σ u)
    have hG_split : Finset.univ.filter (fun u => G.Adj v u) = S ∪ C := by
      ext u; simp [S, C]; tauto
    have hH_split : Finset.univ.filter (fun u => H.Adj (σ v) (σ u)) = T ∪ C := by
      ext u; simp [T, C]; tauto
    have hSC : Disjoint S C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hTC : Disjoint T C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [hG_split, hH_split, Finset.sum_union hSC, Finset.sum_union hTC] at heq_both
    exact add_right_cancel heq_both
  have hcard_eq : (S.card : ℚ) = (T.card : ℚ) := by
    have h0 := hsum 0 (by omega)
    simpa [pow_zero, Matrix.one_apply] using h0
  have hcard : S.card = T.card := by exact_mod_cast hcard_eq
  have hSne : S.Nonempty := by
    by_cases hwG : G.Adj v w
    · have hwH : ¬ H.Adj (σ v) (σ w) := fun h => hne ⟨fun _ => hwG, fun _ => h⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwG, hwH⟩⟩
    · have hwH : H.Adj (σ v) (σ w) := by
        by_contra h
        exact hne ⟨fun h' => absurd h' h, fun h' => absurd h' hwG⟩
      have hTne : T.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwG, hwH⟩⟩
      exact Finset.card_pos.mp (hcard ▸ hTne.card_pos)
  have hTne : T.Nonempty := Finset.card_pos.mp (hcard ▸ hSne.card_pos)
  apply hno
  refine ⟨v, S, T, hSne, hTne, hdisj, ?_, ?_, hsum⟩
  · intro u hu; exact (Finset.mem_filter.mp hu).2.1
  · intro u hu
    have hmem := (Finset.mem_filter.mp hu).2
    refine ⟨?_, hmem.1⟩
    intro huv
    subst huv
    exact H.ne_of_adj hmem.2 rfl

private theorem walk_crosses {V : Type} {G : SimpleGraph V} (S : Finset V) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S → ∃ s ∈ S, ∃ w : V, w ∉ S ∧ G.Adj s w
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, ha, hb => by
      classical
      by_cases hmem : v' ∈ S
      · exact walk_crosses S p hmem hb
      · exact ⟨a, ha, v', hmem, h⟩

private theorem connected_exists_non_cut_ne {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (v₀ : V) :
    ∃ u : V, u ≠ v₀ ∧ (G.induce {x : V | x ≠ u}).Connected := by
  classical
  let C : Finset (Finset V) := Finset.univ.filter fun S : Finset V =>
    v₀ ∈ S ∧ S.card < Fintype.card V ∧ (G.induce (S : Set V)).Connected
  have hCne : C.Nonempty := by
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [Finset.card_singleton]; omega
    · have : Nonempty (({v₀} : Finset V) : Set V) := ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
      refine ⟨fun x y => ?_⟩
      have hx : x.1 = v₀ := Finset.mem_singleton.mp x.2
      have hy : y.1 = v₀ := Finset.mem_singleton.mp y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy; exact SimpleGraph.Reachable.refl _
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Finset.card hCne
  have hSprop := (Finset.mem_filter.mp hSC).2
  have hv₀S : v₀ ∈ S := hSprop.1
  have hSlt : S.card < Fintype.card V := hSprop.2.1
  have hSconn : (G.induce (S : Set V)).Connected := hSprop.2.2
  have hScard : S.card + 1 = Fintype.card V := by
    by_contra hne
    have hlt2 : S.card + 1 < Fintype.card V := by omega
    have hcomp_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      simp at this; omega
    obtain ⟨y, hy⟩ := hcomp_ne
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    obtain ⟨p⟩ := hconn.preconnected v₀ y
    obtain ⟨s, hsS, w, hwS, hadj⟩ := walk_crosses S p hv₀S hyS
    have hS'conn : (G.induce ((insert w S : Finset V) : Set V)).Connected := by
      have : Nonempty ((insert w S : Finset V) : Set V) := ⟨⟨s, Finset.mem_insert_of_mem hsS⟩⟩
      refine ⟨fun x y => ?_⟩
      have hto_s : ∀ z : ((insert w S : Finset V) : Set V),
          (G.induce ((insert w S : Finset V) : Set V)).Reachable z
            ⟨s, Finset.mem_insert_of_mem hsS⟩ := by
        intro ⟨z, hz⟩
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact SimpleGraph.Adj.reachable (show G.Adj z s from hadj.symm)
        · obtain ⟨q⟩ := hSconn.preconnected ⟨z, hzS⟩ ⟨s, hsS⟩
          let emb : (G.induce (S : Set V)) →g (G.induce ((insert w S : Finset V) : Set V)) :=
            ⟨fun t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩, fun h => h⟩
          exact ⟨q.map emb⟩
      exact (hto_s x).trans (hto_s y).symm
    have hS'mem : insert w S ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hv₀S, ?_, hS'conn⟩
      rw [Finset.card_insert_of_notMem hwS]; omega
    have hle := hSmax (insert w S) hS'mem
    rw [Finset.card_insert_of_notMem hwS] at hle
    omega
  have hcomp_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcomp_card
  have hu_not_S : u ∉ S := by
    have : u ∈ Finset.univ \ S := hu ▸ Finset.mem_singleton_self u
    exact (Finset.mem_sdiff.mp this).2
  have huv₀ : u ≠ v₀ := fun h => hu_not_S (h ▸ hv₀S)
  have hSeq : (S : Set V) = {x : V | x ≠ u} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hxS hxu; exact hu_not_S (hxu ▸ hxS)
    · intro hxu
      by_contra hxS
      have hx : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
      rw [hu, Finset.mem_singleton] at hx
      exact hxu hx
  refine ⟨u, huv₀, ?_⟩
  rw [← hSeq]
  exact hSconn

private theorem connected_iff_two_connected_cards {V : Type} [Fintype V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V) :
    G.Connected ↔
      ∃ u w : V, u ≠ w ∧ (G.induce {x : V | x ≠ u}).Connected ∧
        (G.induce {x : V | x ≠ w}).Connected := by
  classical
  constructor
  · intro hconn
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v₀ : V := Classical.arbitrary V
    obtain ⟨u, _, hu⟩ := connected_exists_non_cut_ne hconn (by omega) v₀
    obtain ⟨w, hwu, hw⟩ := connected_exists_non_cut_ne hconn (by omega) u
    exact ⟨u, w, hwu.symm, hu, hw⟩
  · rintro ⟨u, w, huw, hu, hw⟩
    have hne_z : (Finset.univ \ ({u, w} : Finset V)).Nonempty := by
      have hcard : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
      have hpos : 0 < (Finset.univ \ ({u, w} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨z, hz⟩ := hne_z
    have hz_not : z ∉ ({u, w} : Finset V) := (Finset.mem_sdiff.mp hz).2
    have hzu : z ≠ u := fun h => hz_not (Finset.mem_insert.mpr (Or.inl h))
    have hzw : z ≠ w := fun h => hz_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have : Nonempty V := ⟨z⟩
    refine ⟨fun a b => ?_⟩
    have hto_z : ∀ x : V, G.Reachable x z := by
      intro x
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨p⟩ := hw.preconnected ⟨x, huw⟩ ⟨z, hzw⟩
        exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
      · obtain ⟨p⟩ := hu.preconnected ⟨x, hxu⟩ ⟨z, hzu⟩
        exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    exact (hto_z a).trans (hto_z b).symm

private theorem connected_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty β := ⟨φ (Classical.choice hG.nonempty)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := hG.preconnected (φ.symm a) (φ.symm b)
  have h1 : φ (φ.symm a) = a := φ.apply_symm_apply a
  have h2 : φ (φ.symm b) = b := φ.apply_symm_apply b
  have q : H.Walk (φ (φ.symm a)) (φ (φ.symm b)) := p.map φ.toHom
  rw [h1, h2] at q
  exact ⟨q⟩

private theorem connected_iff_of_sameDeck {V : Type} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G H : SimpleGraph V) (hD : SameDeck G H) :
    G.Connected ↔ H.Connected := by
  obtain ⟨σ, hσ⟩ := hD
  rw [connected_iff_two_connected_cards G hV, connected_iff_two_connected_cards H hV]
  constructor
  · rintro ⟨u, w, huw, hu, hw⟩
    obtain ⟨φu⟩ := hσ u
    obtain ⟨φw⟩ := hσ w
    exact ⟨σ u, σ w, fun h => huw (σ.injective h), connected_of_iso φu hu, connected_of_iso φw hw⟩
  · rintro ⟨u, w, huw, hu, hw⟩
    obtain ⟨φu⟩ := hσ (σ.symm u)
    obtain ⟨φw⟩ := hσ (σ.symm w)
    rw [σ.apply_symm_apply] at φu φw
    exact ⟨σ.symm u, σ.symm w, fun h => huw (σ.symm.injective h),
      connected_of_iso φu.symm hu, connected_of_iso φw.symm hw⟩

private theorem induce_iso_card_eq {V U : Type} [Fintype U]
    {G : SimpleGraph V} {F : SimpleGraph U} {S : Finset V}
    (h : Nonempty ((G.induce (S : Set V)) ≃g F)) : S.card = Fintype.card U := by
  obtain ⟨e⟩ := h
  have h1 : Fintype.card (S : Set V) = Fintype.card U := Fintype.card_congr e.toEquiv
  simpa using h1

open Classical in
private theorem kelly_induced_count {V U : Type} [Fintype V] [Fintype U]
    (G H : SimpleGraph V) (hD : SameDeck G H) (F : SimpleGraph U)
    (hU : Fintype.card U < Fintype.card V) :
    (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
    (Finset.univ.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
  obtain ⟨σ, hσ⟩ := hD
  have hcount : ∀ (K : SimpleGraph V),
      (Fintype.card V - Fintype.card U) *
        (Finset.univ.filter fun S : Finset V => Nonempty ((K.induce (S : Set V)) ≃g F)).card =
      ∑ v : V, (Finset.univ.filter fun S : Finset V =>
        v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F)).card := by
    intro K
    let A := Finset.univ.filter fun S : Finset V => Nonempty ((K.induce (S : Set V)) ≃g F)
    calc
      (Fintype.card V - Fintype.card U) * A.card
          = ∑ _S ∈ A, (Fintype.card V - Fintype.card U) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ S ∈ A, (Finset.univ.filter fun v : V => v ∉ S).card := by
            apply Finset.sum_congr rfl
            intro S hS
            have hSc : S.card = Fintype.card U := induce_iso_card_eq (Finset.mem_filter.mp hS).2
            have heq : Finset.univ.filter (fun v : V => v ∉ S) = Finset.univ \ S := by
              ext v; simp
            rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hSc]
      _ = ∑ S ∈ A, ∑ v : V, if v ∉ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro S _; rw [Finset.card_filter]
      _ = ∑ S : Finset V, ∑ v : V,
            if v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F) then 1 else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : Nonempty ((K.induce (S : Set V)) ≃g F) <;> simp [hS]
      _ = ∑ v : V, ∑ S : Finset V,
            if v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F) then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (Finset.univ.filter fun S : Finset V =>
            v ∉ S ∧ Nonempty ((K.induce (S : Set V)) ≃g F)).card := by
            apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
  have hterm : ∀ v : V,
      (Finset.univ.filter fun S : Finset V =>
        v ∉ S ∧ Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      (Finset.univ.filter fun T : Finset V =>
        σ v ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card := by
    intro v
    obtain ⟨φ⟩ := hσ v
    let π : V ≃ V :=
      { toFun := fun x => if hx : x = v then σ v else (φ ⟨x, hx⟩).1
        invFun := fun y => if hy : y = σ v then v else (φ.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x = v
          · subst hx; simp
          · simp only [dif_neg hx]
            have hne : (φ ⟨x, hx⟩).1 ≠ σ v := (φ ⟨x, hx⟩).2
            simp [dif_neg hne]
        right_inv := fun y => by
          by_cases hy : y = σ v
          · subst hy; simp
          · simp only [dif_neg hy]
            have hne : (φ.symm ⟨y, hy⟩).1 ≠ v := (φ.symm ⟨y, hy⟩).2
            simp [dif_neg hne] }
    have hπv : π v = σ v := dif_pos rfl
    have hπ_adj : ∀ x y : V, x ≠ v → y ≠ v → (G.Adj x y ↔ H.Adj (π x) (π y)) := by
      intro x y hx hy
      have hx1 : π x = (φ ⟨x, hx⟩).1 := dif_neg hx
      have hy1 : π y = (φ ⟨y, hy⟩).1 := dif_neg hy
      rw [hx1, hy1]
      exact (φ.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)).symm
    apply Finset.card_bij (fun S _ => S.image π)
    · intro S hS
      rcases (Finset.mem_filter.mp hS).2 with ⟨hvS, ⟨e⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hmem
        obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hmem
        have : x = v := π.injective (hx.trans hπv.symm)
        exact hvS (this ▸ hxS)
      · refine ⟨?_⟩
        let eS : (H.induce ((S.image π : Finset V) : Set V)) ≃g (G.induce (S : Set V)) :=
          { toFun := fun y => ⟨π.symm y.1, by
              obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp y.2
              rw [← hx, π.symm_apply_apply]; exact hxS⟩
            invFun := fun x => ⟨π x.1, Finset.mem_image_of_mem π x.2⟩
            left_inv := fun y => Subtype.ext (π.apply_symm_apply y.1)
            right_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
            map_rel_iff' := by
              intro a b
              show G.Adj (π.symm a.1) (π.symm b.1) ↔ H.Adj a.1 b.1
              have haS : π.symm a.1 ∈ S := by
                obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp a.2
                rw [← hx, π.symm_apply_apply]; exact hxS
              have hbS : π.symm b.1 ∈ S := by
                obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp b.2
                rw [← hx, π.symm_apply_apply]; exact hxS
              have hav : π.symm a.1 ≠ v := fun h => hvS (h ▸ haS)
              have hbv : π.symm b.1 ≠ v := fun h => hvS (h ▸ hbS)
              have h := hπ_adj (π.symm a.1) (π.symm b.1) hav hbv
              rwa [π.apply_symm_apply, π.apply_symm_apply] at h }
        exact eS.trans e
    · intro S₁ _ S₂ _ h
      ext x
      constructor
      · intro hx
        have : π x ∈ S₂.image π := h ▸ Finset.mem_image_of_mem π hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact π.injective hyx ▸ hy
      · intro hx
        have : π x ∈ S₁.image π := h.symm ▸ Finset.mem_image_of_mem π hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        exact π.injective hyx ▸ hy
    · intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨hσT, ⟨e⟩⟩
      refine ⟨T.image π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hmem
        have : y = σ v := by
          have := congrArg π hy
          rwa [π.apply_symm_apply, hπv] at this
        exact hσT (this ▸ hyT)
      · refine ⟨?_⟩
        let eT : (G.induce ((T.image π.symm : Finset V) : Set V)) ≃g (H.induce (T : Set V)) :=
          { toFun := fun x => ⟨π x.1, by
              obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp x.2
              rw [← hy, π.apply_symm_apply]; exact hyT⟩
            invFun := fun y => ⟨π.symm y.1, Finset.mem_image_of_mem π.symm y.2⟩
            left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1)
            map_rel_iff' := by
              intro a b
              show H.Adj (π a.1) (π b.1) ↔ G.Adj a.1 b.1
              have haT : π a.1 ∈ T := by
                obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp a.2
                rw [← hy, π.apply_symm_apply]; exact hyT
              have hbT : π b.1 ∈ T := by
                obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp b.2
                rw [← hy, π.apply_symm_apply]; exact hyT
              have hav : a.1 ≠ v := fun h => hσT (by rw [← hπv, ← h]; exact haT)
              have hbv : b.1 ≠ v := fun h => hσT (by rw [← hπv, ← h]; exact hbT)
              exact (hπ_adj a.1 b.1 hav hbv).symm }
        exact eT.trans e
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨π.symm y, ⟨y, hy, rfl⟩, π.apply_symm_apply y⟩
  have hmul : (Fintype.card V - Fintype.card U) *
      (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      (Fintype.card V - Fintype.card U) *
      (Finset.univ.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card := by
    rw [hcount G, hcount H]
    calc
      ∑ v : V, (Finset.univ.filter fun S : Finset V =>
          v ∉ S ∧ Nonempty ((G.induce (S : Set V)) ≃g F)).card
          = ∑ v : V, (Finset.univ.filter fun T : Finset V =>
              σ v ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card :=
            Finset.sum_congr rfl (fun v _ => hterm v)
      _ = ∑ w : V, (Finset.univ.filter fun T : Finset V =>
            w ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card :=
            Equiv.sum_comp σ (fun w => (Finset.univ.filter fun T : Finset V =>
              w ∉ T ∧ Nonempty ((H.induce (T : Set V)) ≃g F)).card)
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

open Classical in
private theorem exists_iso_equiv_finset {V : Type} [DecidableEq V]
    (G H : SimpleGraph V) :
    ∀ n : ℕ, ∀ (P Q : Finset (Finset V)), P.card = n →
      (∀ C₀ ∈ P, (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₀ : Set V)))).card =
        (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card) →
      (∀ D₀ ∈ Q, (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₀ : Set V)))).card =
        (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card) →
      ∃ e : {C : Finset V // C ∈ P} ≃ {D : Finset V // D ∈ Q},
        ∀ C, Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
  | 0, P, Q, hP0, _, hQ => by
      have hPe : P = ∅ := Finset.card_eq_zero.mp hP0
      have hQe : Q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro D₀ hD₀
        have h1 := hQ D₀ hD₀
        rw [hPe, Finset.filter_empty, Finset.card_empty] at h1
        have hpos : 0 < (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₀ : Set V)))).card :=
          Finset.card_pos.mpr ⟨D₀, Finset.mem_filter.mpr ⟨hD₀, ⟨SimpleGraph.Iso.refl⟩⟩⟩
        omega
      subst hPe hQe
      refine ⟨⟨fun C => absurd C.2 (Finset.notMem_empty _),
               fun D => absurd D.2 (Finset.notMem_empty _),
               fun C => absurd C.2 (Finset.notMem_empty _),
               fun D => absurd D.2 (Finset.notMem_empty _)⟩,
              fun C => absurd C.2 (Finset.notMem_empty _)⟩
  | n + 1, P, Q, hPn, hP, hQ => by
      obtain ⟨C₀, hC₀P⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
      have hposQ : 0 < (Q.filter fun D : Finset V =>
          Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₀ : Set V)))).card := by
        rw [← hP C₀ hC₀P]
        exact Finset.card_pos.mpr ⟨C₀, Finset.mem_filter.mpr ⟨hC₀P, ⟨SimpleGraph.Iso.refl⟩⟩⟩
      obtain ⟨D₀, hD₀f⟩ := Finset.card_pos.mp hposQ
      have hD₀Q : D₀ ∈ Q := (Finset.mem_filter.mp hD₀f).1
      obtain ⟨e₀⟩ := (Finset.mem_filter.mp hD₀f).2
      have hP'card : (P.erase C₀).card = n := by rw [Finset.card_erase_of_mem hC₀P]; omega
      have hP' : ∀ C₁ ∈ P.erase C₀,
          ((P.erase C₀).filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))).card =
          ((Q.erase D₀).filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))).card := by
        intro C₁ hC₁
        have hC₁P : C₁ ∈ P := Finset.mem_of_mem_erase hC₁
        have heq := hP C₁ hC₁P
        by_cases hiso : Nonempty ((G.induce (C₀ : Set V)) ≃g (G.induce (C₁ : Set V)))
        · obtain ⟨e1⟩ := hiso
          have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))).erase C₀ := by
            ext C; simp; tauto
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))).erase D₀ := by
            ext D; simp; tauto
          rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hC₀P, ⟨e1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hD₀Q, ⟨e₀.trans e1⟩⟩), heq]
        · have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              P.filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (G.induce (C₁ : Set V)))) := by
            ext C; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hCP⟩, h⟩; exact ⟨hCP, h⟩
            · rintro ⟨hCP, h⟩
              exact ⟨⟨fun hC => hiso (hC ▸ h), hCP⟩, h⟩
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) =
              Q.filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (G.induce (C₁ : Set V)))) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hDQ⟩, h⟩; exact ⟨hDQ, h⟩
            · rintro ⟨hDQ, ⟨eD⟩⟩
              refine ⟨⟨fun hD => hiso ⟨e₀.symm.trans (hD ▸ eD)⟩, hDQ⟩, ⟨eD⟩⟩
          rw [h1, h2, heq]
      have hQ' : ∀ D₁ ∈ Q.erase D₀,
          ((P.erase C₀).filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))).card =
          ((Q.erase D₀).filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))).card := by
        intro D₁ hD₁
        have hD₁Q : D₁ ∈ Q := Finset.mem_of_mem_erase hD₁
        have heq := hQ D₁ hD₁Q
        by_cases hiso : Nonempty ((H.induce (D₀ : Set V)) ≃g (H.induce (D₁ : Set V)))
        · obtain ⟨e1⟩ := hiso
          have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))).erase C₀ := by
            ext C; simp; tauto
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))).erase D₀ := by
            ext D; simp; tauto
          rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hC₀P, ⟨e₀.symm.trans e1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hD₀Q, ⟨e1⟩⟩), heq]
        · have h1 : (P.erase C₀).filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              P.filter (fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g (H.induce (D₁ : Set V)))) := by
            ext C; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hCP⟩, h⟩; exact ⟨hCP, h⟩
            · rintro ⟨hCP, ⟨eC⟩⟩
              refine ⟨⟨fun hC => hiso ⟨e₀.trans (hC ▸ eC)⟩, hCP⟩, ⟨eC⟩⟩
          have h2 : (Q.erase D₀).filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) =
              Q.filter (fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g (H.induce (D₁ : Set V)))) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hDQ⟩, h⟩; exact ⟨hDQ, h⟩
            · rintro ⟨hDQ, h⟩
              exact ⟨⟨fun hD => hiso (hD ▸ h), hDQ⟩, h⟩
          rw [h1, h2, heq]
      obtain ⟨e', he'⟩ := exists_iso_equiv_finset G H n (P.erase C₀) (Q.erase D₀) hP'card hP' hQ'
      let e : {C : Finset V // C ∈ P} ≃ {D : Finset V // D ∈ Q} :=
        { toFun := fun C =>
            if hC : C.1 = C₀ then ⟨D₀, hD₀Q⟩
            else ⟨(e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1,
                  Finset.mem_of_mem_erase (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2⟩
          invFun := fun D =>
            if hD : D.1 = D₀ then ⟨C₀, hC₀P⟩
            else ⟨(e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1,
                  Finset.mem_of_mem_erase (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2⟩
          left_inv := fun C => by
            by_cases hC : C.1 = C₀
            · exact Subtype.ext (by simp [hC])
            · simp only [dif_neg hC]
              have hne : (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1 ≠ D₀ :=
                (Finset.mem_erase.mp (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2).1
              simp only [dif_neg hne]
              apply Subtype.ext
              dsimp only
              have hsub : (⟨(e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1,
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).2⟩⟩ :
                  {D : Finset V // D ∈ Q.erase D₀}) = e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩ := Subtype.ext rfl
              rw [hsub]
              exact congrArg Subtype.val (e'.symm_apply_apply ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩)
          right_inv := fun D => by
            by_cases hD : D.1 = D₀
            · exact Subtype.ext (by simp [hD])
            · simp only [dif_neg hD]
              have hne : (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1 ≠ C₀ :=
                (Finset.mem_erase.mp (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2).1
              simp only [dif_neg hne]
              apply Subtype.ext
              dsimp only
              have hsub : (⟨(e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).1,
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩).2⟩⟩ :
                  {C : Finset V // C ∈ P.erase C₀}) = e'.symm ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩ := Subtype.ext rfl
              rw [hsub]
              exact congrArg Subtype.val (e'.apply_symm_apply ⟨D.1, Finset.mem_erase.mpr ⟨hD, D.2⟩⟩) }
      refine ⟨e, fun C => ?_⟩
      by_cases hC : C.1 = C₀
      · show Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
        have heC : (e C).1 = D₀ := by simp [e, hC]
        rw [hC, heC]; exact ⟨e₀.symm⟩
      · show Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V)))
        have heC : (e C).1 = (e' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩).1 := by simp [e, hC]
        rw [heC]
        exact he' ⟨C.1, Finset.mem_erase.mpr ⟨hC, C.2⟩⟩

open Classical in
private theorem induced_count_eq_of_iso {V U : Type} [DecidableEq V] [Fintype U]
    {G H : SimpleGraph V} {F : SimpleGraph U} {C D : Finset V}
    (φ : (G.induce (C : Set V)) ≃g (H.induce (D : Set V))) :
    (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
    (D.powerset.filter fun T : Finset V => Nonempty ((H.induce (T : Set V)) ≃g F)).card := by
  apply Finset.card_bij (fun S hS =>
    (S.attach.image fun x => (φ ⟨x.1, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 x.2⟩).1))
  · intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    obtain ⟨e⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact (φ ⟨x.1, hSC x.2⟩).2
    · refine ⟨?_⟩
      let T : Finset V := S.attach.image fun x => (φ ⟨x.1, hSC x.2⟩).1
      have hTD : T ⊆ D := by
        intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact (φ ⟨x.1, hSC x.2⟩).2
      have hinvS : ∀ y : (T : Set V), (φ.symm ⟨y.1, hTD y.2⟩).1 ∈ S := by
        intro y
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
        have heq : (⟨y.1, hTD y.2⟩ : (D : Set V)) = φ ⟨x.1, hSC x.2⟩ := Subtype.ext hx.symm
        rw [heq, φ.symm_apply_apply]; exact x.2
      let eST : (G.induce (S : Set V)) ≃g (H.induce (T : Set V)) :=
        { toFun := fun x => ⟨(φ ⟨x.1, hSC x.2⟩).1,
            Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun y => ⟨(φ.symm ⟨y.1, hTD y.2⟩).1, hinvS y⟩
          left_inv := fun x => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ ⟨x.1, hSC x.2⟩).1,
                hTD (Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)⟩ : (D : Set V)) =
                φ ⟨x.1, hSC x.2⟩ := Subtype.ext rfl
            rw [h1]
            exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, hSC x.2⟩))
          right_inv := fun y => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ.symm ⟨y.1, hTD y.2⟩).1, hSC (hinvS y)⟩ : (C : Set V)) =
                φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext rfl
            rw [h1]
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hTD y.2⟩))
          map_rel_iff' := fun {a b} =>
            φ.map_adj_iff (v := ⟨a.1, hSC a.2⟩) (w := ⟨b.1, hSC b.2⟩) }
      exact eST.symm.trans e
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁C : S₁ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hS₂C : S₂ ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    ext x
    constructor
    · intro hx
      have hmem : (φ ⟨x, hS₁C hx⟩).1 ∈
          S₂.attach.image (fun y => (φ ⟨y.1, hS₂C y.2⟩).1) :=
        heq ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      have hsub : (⟨y.1, hS₂C y.2⟩ : (C : Set V)) = ⟨x, hS₁C hx⟩ :=
        φ.injective (Subtype.ext hy)
      have hval : y.1 = x := congrArg Subtype.val hsub
      exact hval ▸ y.2
    · intro hx
      have hmem : (φ ⟨x, hS₂C hx⟩).1 ∈
          S₁.attach.image (fun y => (φ ⟨y.1, hS₁C y.2⟩).1) :=
        heq.symm ▸ Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      have hsub : (⟨y.1, hS₁C y.2⟩ : (C : Set V)) = ⟨x, hS₂C hx⟩ :=
        φ.injective (Subtype.ext hy)
      have hval : y.1 = x := congrArg Subtype.val hsub
      exact hval ▸ y.2
  · intro T hT
    have hTD : T ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
    let S : Finset V := T.attach.image fun y => (φ.symm ⟨y.1, hTD y.2⟩).1
    have hSC : S ⊆ C := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (φ.symm ⟨y.1, hTD y.2⟩).2
    have hinvT : ∀ x : (S : Set V), (φ ⟨x.1, hSC x.2⟩).1 ∈ T := by
      intro x
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp x.2
      have heq : (⟨x.1, hSC x.2⟩ : (C : Set V)) = φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext hy.symm
      rw [heq, φ.apply_symm_apply]; exact y.2
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, ?_⟩, ?_⟩
    · refine ⟨?_⟩
      let eTS : (H.induce (T : Set V)) ≃g (G.induce (S : Set V)) :=
        { toFun := fun y => ⟨(φ.symm ⟨y.1, hTD y.2⟩).1,
            Finset.mem_image.mpr ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun x => ⟨(φ ⟨x.1, hSC x.2⟩).1, hinvT x⟩
          left_inv := fun y => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ.symm ⟨y.1, hTD y.2⟩).1,
                hSC (Finset.mem_image.mpr ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩)⟩ : (C : Set V)) =
                φ.symm ⟨y.1, hTD y.2⟩ := Subtype.ext rfl
            rw [h1]
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hTD y.2⟩))
          right_inv := fun x => Subtype.ext (by
            dsimp only
            have h1 : (⟨(φ ⟨x.1, hSC x.2⟩).1, hTD (hinvT x)⟩ : (D : Set V)) = φ ⟨x.1, hSC x.2⟩ := Subtype.ext rfl
            rw [h1]
            exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, hSC x.2⟩))
          map_rel_iff' := fun {a b} =>
            φ.symm.map_adj_iff (v := ⟨a.1, hTD a.2⟩) (w := ⟨b.1, hTD b.2⟩) }
      exact eTS.symm.trans e
    · ext y
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        obtain ⟨z, hzT, hzx⟩ := Finset.mem_image.mp hxS
        have heq : (⟨x, hSC hxS⟩ : (C : Set V)) = φ.symm ⟨z.1, hTD z.2⟩ :=
          Subtype.ext hzx.symm
        rw [heq, φ.apply_symm_apply]; exact z.2
      · intro hyT
        refine ⟨(φ.symm ⟨y, hTD hyT⟩).1,
          Finset.mem_image.mpr ⟨⟨y, hyT⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        have h1 : (⟨(φ.symm ⟨y, hTD hyT⟩).1, _⟩ : (C : Set V)) = φ.symm ⟨y, hTD hyT⟩ :=
          Subtype.ext rfl
        rw [h1, φ.apply_symm_apply]

open Classical in
private theorem induced_count_decomp_comps {V U : Type} [Fintype V] [DecidableEq V] [Fintype U]
    (G : SimpleGraph V) (F : SimpleGraph U) (hFc : F.Connected) (m : ℕ) (hm : Fintype.card U = m) :
    let compsG : Finset (Finset V) :=
      Finset.univ.image fun x : V => Finset.univ.filter fun y : V => G.Reachable x y
    (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
      (compsG.filter fun C : Finset V => C.card = m ∧ Nonempty ((G.induce (C : Set V)) ≃g F)).card +
      ∑ C ∈ compsG.filter (fun C => m < C.card),
        (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card := by
  intro compsG
  have hdisj_comp : ∀ C₁ ∈ compsG, ∀ C₂ ∈ compsG, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hr1 : G.Reachable x₁ z := (Finset.mem_filter.mp hz₁).2
    have hr2 : G.Reachable x₂ z := (Finset.mem_filter.mp hz₂).2
    apply hne
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (hr2.trans hr1.symm).trans h, fun h => (hr1.trans hr2.symm).trans h⟩
  have hpart :
      (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)) =
      (compsG.filter fun C : Finset V => m ≤ C.card).biUnion fun C =>
        C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset]
    constructor
    · intro hS
      obtain ⟨e⟩ := hS
      have hSc : S.card = m := (induce_iso_card_eq ⟨e⟩).trans hm
      have hSne : S.Nonempty := by
        obtain ⟨u⟩ := hFc.nonempty
        exact ⟨(e.symm u).1, (e.symm u).2⟩
      obtain ⟨x₀, hx₀⟩ := hSne
      let C := Finset.univ.filter fun y : V => G.Reachable x₀ y
      have hSC : S ⊆ C := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨p⟩ := hFc.preconnected (e ⟨x₀, hx₀⟩) (e ⟨y, hy⟩)
        have q := p.map e.symm.toHom
        have h1 : e.symm (e ⟨x₀, hx₀⟩) = ⟨x₀, hx₀⟩ := e.symm_apply_apply _
        have h2 : e.symm (e ⟨y, hy⟩) = ⟨y, hy⟩ := e.symm_apply_apply _
        have hr : (G.induce (S : Set V)).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ := by
          rw [← h1, ← h2]; exact ⟨q⟩
        obtain ⟨r⟩ := hr
        exact ⟨r.map (SimpleGraph.Embedding.induce _).toHom⟩
      refine ⟨C, ⟨Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩, ?_⟩, hSC, ⟨e⟩⟩
      rw [← hSc]; exact Finset.card_le_card hSC
    · rintro ⟨_, _, _, hS⟩; exact hS
  rw [hpart, Finset.card_biUnion]
  · have hsplit : compsG.filter (fun C : Finset V => m ≤ C.card) =
        compsG.filter (fun C : Finset V => C.card = m) ∪ compsG.filter (fun C : Finset V => m < C.card) := by
      ext C; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hC, hmC⟩
        rcases eq_or_lt_of_le hmC with rfl | hlt
        · exact Or.inl ⟨hC, rfl⟩
        · exact Or.inr ⟨hC, hlt⟩
      · rintro (⟨hC, rfl⟩ | ⟨hC, hlt⟩)
        · exact ⟨hC, le_rfl⟩
        · exact ⟨hC, le_of_lt hlt⟩
    have hdisj_split : Disjoint (compsG.filter fun C : Finset V => C.card = m)
        (compsG.filter fun C : Finset V => m < C.card) := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hsplit, Finset.sum_union hdisj_split]
    congr 1
    calc
      ∑ C ∈ compsG.filter (fun C : Finset V => C.card = m),
          (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card
          = ∑ C ∈ compsG.filter (fun C : Finset V => C.card = m),
              if Nonempty ((G.induce (C : Set V)) ≃g F) then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro C hC
            have hCm : C.card = m := (Finset.mem_filter.mp hC).2
            by_cases hCF : Nonempty ((G.induce (C : Set V)) ≃g F)
            · rw [if_pos hCF]
              have hsing : (C.powerset.filter fun S : Finset V =>
                  Nonempty ((G.induce (S : Set V)) ≃g F)) = {C} := by
                ext S
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
                constructor
                · rintro ⟨hSC, hSF⟩
                  have hSm : S.card = m := (induce_iso_card_eq hSF).trans hm
                  exact Finset.eq_of_subset_of_card_le hSC (by omega)
                · rintro rfl; exact ⟨Subset.rfl, hCF⟩
              rw [hsing, Finset.card_singleton]
            · rw [if_neg hCF]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro S hSC hSF
              have hSm : S.card = m := (induce_iso_card_eq hSF).trans hm
              have heq : S = C := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hSC) (by omega)
              exact hCF (heq ▸ hSF)
      _ = ((compsG.filter fun C : Finset V => C.card = m).filter fun C : Finset V =>
            Nonempty ((G.induce (C : Set V)) ≃g F)).card := by rw [← Finset.card_filter]
      _ = (compsG.filter fun C : Finset V => C.card = m ∧ Nonempty ((G.induce (C : Set V)) ≃g F)).card := by
            rw [Finset.filter_filter]
  · intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have hSC₁ : S ⊆ C₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
    have hSC₂ : S ⊆ C₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
    obtain ⟨e⟩ := (Finset.mem_filter.mp hS₁).2
    obtain ⟨u⟩ := hFc.nonempty
    exact Finset.disjoint_left.mp
      (hdisj_comp C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hne)
      (hSC₁ (e.symm u).2) (hSC₂ (e.symm u).2)

private theorem disconnected_iso_of_sameDeck {V : Type} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G H : SimpleGraph V) (hD : SameDeck G H)
    (hGdisc : ¬ G.Connected) : Nonempty (G ≃g H) := by
  classical
  have hHdisc : ¬ H.Connected := mt (connected_iff_of_sameDeck hV G H hD).mpr hGdisc
  let compsG : Finset (Finset V) :=
    Finset.univ.image fun x : V => Finset.univ.filter fun y : V => G.Reachable x y
  let compsH : Finset (Finset V) :=
    Finset.univ.image fun x : V => Finset.univ.filter fun y : V => H.Reachable x y
  have hlt_G : ∀ C ∈ compsG, C.card < Fintype.card V := by
    intro C hC
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    by_contra hge
    have heq : (Finset.univ.filter fun y : V => G.Reachable x y) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hge))
    have : Nonempty V := ⟨x⟩
    apply hGdisc
    refine ⟨fun a b => ?_⟩
    have ha : G.Reachable x a := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ a)).2
    have hb : G.Reachable x b := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ b)).2
    exact ha.symm.trans hb
  have hlt_H : ∀ D ∈ compsH, D.card < Fintype.card V := by
    intro D hD'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD'
    by_contra hge
    have heq : (Finset.univ.filter fun y : V => H.Reachable x y) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hge))
    have : Nonempty V := ⟨x⟩
    apply hHdisc
    refine ⟨fun a b => ?_⟩
    have ha : H.Reachable x a := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ a)).2
    have hb : H.Reachable x b := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ b)).2
    exact ha.symm.trans hb
  have hcomp_conn_G : ∀ C ∈ compsG, (G.induce (C : Set V)).Connected := by
    intro C hC
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    have hx : x ∈ Finset.univ.filter fun y : V => G.Reachable x y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x⟩
    have : Nonempty ((Finset.univ.filter fun y : V => G.Reachable x y : Finset V) : Set V) :=
      ⟨⟨x, hx⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : G.Reachable x a.1 := (Finset.mem_filter.mp a.2).2
    have hb : G.Reachable x b.1 := (Finset.mem_filter.mp b.2).2
    obtain ⟨p⟩ := ha.symm.trans hb
    refine ⟨p.induce _ fun z hz => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans ⟨p.takeUntil z hz⟩⟩
  have hcomp_conn_H : ∀ D ∈ compsH, (H.induce (D : Set V)).Connected := by
    intro D hD'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD'
    have hx : x ∈ Finset.univ.filter fun y : V => H.Reachable x y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x⟩
    have : Nonempty ((Finset.univ.filter fun y : V => H.Reachable x y : Finset V) : Set V) :=
      ⟨⟨x, hx⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : H.Reachable x a.1 := (Finset.mem_filter.mp a.2).2
    have hb : H.Reachable x b.1 := (Finset.mem_filter.mp b.2).2
    obtain ⟨p⟩ := ha.symm.trans hb
    refine ⟨p.induce _ fun z hz => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans ⟨p.takeUntil z hz⟩⟩
  have hdown : ∀ d : ℕ, d ≤ Fintype.card V →
      ∃ e : {C : Finset V // C ∈ compsG.filter (fun C : Finset V => Fintype.card V - d ≤ C.card)} ≃
            {D : Finset V // D ∈ compsH.filter (fun D : Finset V => Fintype.card V - d ≤ D.card)},
        ∀ C, Nonempty ((G.induce (C.1 : Set V)) ≃g (H.induce ((e C).1 : Set V))) := by
    intro d
    induction d with
    | zero =>
        intro _
        have hGe : ∀ C : Finset V, C ∉ compsG.filter (fun C : Finset V => Fintype.card V - 0 ≤ C.card) := by
          intro C hC; have h1 := hlt_G C (Finset.mem_filter.mp hC).1; have h2 := (Finset.mem_filter.mp hC).2; omega
        have hHe : ∀ D : Finset V, D ∉ compsH.filter (fun D : Finset V => Fintype.card V - 0 ≤ D.card) := by
          intro D hD'; have h1 := hlt_H D (Finset.mem_filter.mp hD').1; have h2 := (Finset.mem_filter.mp hD').2; omega
        refine ⟨⟨fun C => absurd C.2 (hGe C.1),
                 fun D => absurd D.2 (hHe D.1),
                 fun C => absurd C.2 (hGe C.1),
                 fun D => absurd D.2 (hHe D.1)⟩,
                fun C => absurd C.2 (hGe C.1)⟩
    | succ d ih =>
        intro hd
        obtain ⟨e_gt, he_gt⟩ := ih (by omega)
        let m := Fintype.card V - (d + 1)
        let P := compsG.filter fun C : Finset V => C.card = m
        let Q := compsH.filter fun D : Finset V => D.card = m
        have hcnt : ∀ (U : Type) [Fintype U] (F : SimpleGraph U),
            F.Connected → Fintype.card U = m →
            (P.filter fun C : Finset V => Nonempty ((G.induce (C : Set V)) ≃g F)).card =
            (Q.filter fun D : Finset V => Nonempty ((H.induce (D : Set V)) ≃g F)).card := by
          intro U _ F hFc hUm
          have hlt : Fintype.card U < Fintype.card V := by omega
          have hkelly := kelly_induced_count G H hD F hlt
          have hdecG := induced_count_decomp_comps G F hFc m hUm
          have hdecH := induced_count_decomp_comps H F hFc m hUm
          dsimp only at hdecG hdecH
          have hsum_gt :
              ∑ C ∈ compsG.filter (fun C : Finset V => m < C.card),
                (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
              ∑ D ∈ compsH.filter (fun D : Finset V => m < D.card),
                (D.powerset.filter fun T : Finset V => Nonempty ((H.induce (T : Set V)) ≃g F)).card := by
            have hGeq : compsG.filter (fun C : Finset V => m < C.card) =
                compsG.filter (fun C : Finset V => Fintype.card V - d ≤ C.card) := by
              ext C; simp only [Finset.mem_filter, m]
              exact and_congr_right fun _ => by omega
            have hHeq : compsH.filter (fun D : Finset V => m < D.card) =
                compsH.filter (fun D : Finset V => Fintype.card V - d ≤ D.card) := by
              ext D; simp only [Finset.mem_filter, m]
              exact and_congr_right fun _ => by omega
            rw [hGeq, hHeq]
            rw [← Finset.sum_coe_sort (compsG.filter fun C : Finset V => Fintype.card V - d ≤ C.card),
                ← Finset.sum_coe_sort (compsH.filter fun D : Finset V => Fintype.card V - d ≤ D.card)]
            rw [← Equiv.sum_comp e_gt.symm (fun C =>
              (C.1.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card)]
            apply Finset.sum_congr rfl
            intro D _
            obtain ⟨φ⟩ := he_gt (e_gt.symm D)
            have hinv := induced_count_eq_of_iso (F := F) φ
            simpa [e_gt.apply_symm_apply] using hinv
          have h1 : (compsG.filter fun C : Finset V => C.card = m ∧ Nonempty ((G.induce (C : Set V)) ≃g F)).card =
              (compsH.filter fun D : Finset V => D.card = m ∧ Nonempty ((H.induce (D : Set V)) ≃g F)).card := by
            have hdecG' : (Finset.univ.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card =
                (compsG.filter fun C : Finset V => C.card = m ∧ Nonempty ((G.induce (C : Set V)) ≃g F)).card +
                ∑ C ∈ compsG.filter (fun C : Finset V => m < C.card),
                  (C.powerset.filter fun S : Finset V => Nonempty ((G.induce (S : Set V)) ≃g F)).card := hdecG
            have hdecH' : (Finset.univ.filter fun S : Finset V => Nonempty ((H.induce (S : Set V)) ≃g F)).card =
                (compsH.filter fun D : Finset V => D.card = m ∧ Nonempty ((H.induce (D : Set V)) ≃g F)).card +
                ∑ D ∈ compsH.filter (fun D : Finset V => m < D.card),
                  (D.powerset.filter fun T : Finset V => Nonempty ((H.induce (T : Set V)) ≃g F)).card := hdecH
            omega
          simpa [P, Q, Finset.filter_filter] using h1
        obtain ⟨e_eq, he_eq⟩ := exists_iso_equiv_finset G H P.card P Q rfl
          (fun C₀ hC₀ => hcnt (C₀ : Set V) (G.induce (C₀ : Set V))
            (hcomp_conn_G C₀ (Finset.mem_filter.mp hC₀).1)
            (by simpa using (Finset.mem_filter.mp hC₀).2))
          (fun D₀ hD₀ => hcnt (D₀ : Set V) (H.induce (D₀ : Set V))
            (hcomp_conn_H D₀ (Finset.mem_filter.mp hD₀).1)
            (by simpa using (Finset.mem_filter.mp hD₀).2))
        let PG := compsG.filter fun C : Finset V => m ≤ C.card
        let QH := compsH.filter fun D : Finset V => m ≤ D.card
        let e_all : {C : Finset V // C ∈ PG} ≃ {D : Finset V // D ∈ QH} :=
          { toFun := fun C =>
              if hCm : C.1.card = m then
                let r := e_eq ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, hCm⟩⟩
                ⟨r.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp r.2).1, by
                  have := (Finset.mem_filter.mp r.2).2; omega⟩⟩
              else
                let r := e_gt ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, by
                  have := (Finset.mem_filter.mp C.2).2; omega⟩⟩
                ⟨r.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp r.2).1, by
                  have := (Finset.mem_filter.mp r.2).2; omega⟩⟩
            invFun := fun D =>
              if hDm : D.1.card = m then
                let r := e_eq.symm ⟨D.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp D.2).1, hDm⟩⟩
                ⟨r.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp r.2).1, by
                  have := (Finset.mem_filter.mp r.2).2; omega⟩⟩
              else
                let r := e_gt.symm ⟨D.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp D.2).1, by
                  have := (Finset.mem_filter.mp D.2).2; omega⟩⟩
                ⟨r.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp r.2).1, by
                  have := (Finset.mem_filter.mp r.2).2; omega⟩⟩
            left_inv := fun C => by
              by_cases hCm : C.1.card = m
              · let x : {C : Finset V // C ∈ P} := ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, hCm⟩⟩
                have hr : (e_eq x).1.card = m := (Finset.mem_filter.mp (e_eq x).2).2
                dsimp only
                rw [dif_pos hCm]
                dsimp only
                rw [dif_pos hr]
                apply Subtype.ext
                dsimp only
                have hsub : (⟨(e_eq x).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e_eq x).2).1, hr⟩⟩ :
                    {D : Finset V // D ∈ Q}) = e_eq x := Subtype.ext rfl
                rw [hsub]
                exact congrArg Subtype.val (e_eq.symm_apply_apply x)
              · let x : {C : Finset V // C ∈ compsG.filter (fun C : Finset V => Fintype.card V - d ≤ C.card)} :=
                  ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, by
                    have := (Finset.mem_filter.mp C.2).2; omega⟩⟩
                have hr : (e_gt x).1.card ≠ m := by
                  have := (Finset.mem_filter.mp (e_gt x).2).2; omega
                dsimp only
                rw [dif_neg hCm]
                dsimp only
                rw [dif_neg hr]
                apply Subtype.ext
                dsimp only
                have hsub : (⟨(e_gt x).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e_gt x).2).1, by
                    have := (Finset.mem_filter.mp (e_gt x).2).2; omega⟩⟩ :
                    {D : Finset V // D ∈ compsH.filter (fun D : Finset V => Fintype.card V - d ≤ D.card)}) =
                    e_gt x := Subtype.ext rfl
                rw [hsub]
                exact congrArg Subtype.val (e_gt.symm_apply_apply x)
            right_inv := fun D => by
              by_cases hDm : D.1.card = m
              · let y : {D : Finset V // D ∈ Q} := ⟨D.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp D.2).1, hDm⟩⟩
                have hr : (e_eq.symm y).1.card = m := (Finset.mem_filter.mp (e_eq.symm y).2).2
                dsimp only
                rw [dif_pos hDm]
                dsimp only
                rw [dif_pos hr]
                apply Subtype.ext
                dsimp only
                have hsub : (⟨(e_eq.symm y).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e_eq.symm y).2).1, hr⟩⟩ :
                    {C : Finset V // C ∈ P}) = e_eq.symm y := Subtype.ext rfl
                rw [hsub]
                exact congrArg Subtype.val (e_eq.apply_symm_apply y)
              · let y : {D : Finset V // D ∈ compsH.filter (fun D : Finset V => Fintype.card V - d ≤ D.card)} :=
                  ⟨D.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp D.2).1, by
                    have := (Finset.mem_filter.mp D.2).2; omega⟩⟩
                have hr : (e_gt.symm y).1.card ≠ m := by
                  have := (Finset.mem_filter.mp (e_gt.symm y).2).2; omega
                dsimp only
                rw [dif_neg hDm]
                dsimp only
                rw [dif_neg hr]
                apply Subtype.ext
                dsimp only
                have hsub : (⟨(e_gt.symm y).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e_gt.symm y).2).1, by
                    have := (Finset.mem_filter.mp (e_gt.symm y).2).2; omega⟩⟩ :
                    {C : Finset V // C ∈ compsG.filter (fun C : Finset V => Fintype.card V - d ≤ C.card)}) =
                    e_gt.symm y := Subtype.ext rfl
                rw [hsub]
                exact congrArg Subtype.val (e_gt.apply_symm_apply y) }
        refine ⟨e_all, fun C => ?_⟩
        by_cases hCm : C.1.card = m
        · have heC : (e_all C).1 = (e_eq ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, hCm⟩⟩).1 := by
            have h1 : e_all C = ⟨(e_eq ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, hCm⟩⟩).1, _⟩ := dif_pos hCm
            exact congrArg Subtype.val h1
          rw [heC]
          exact he_eq ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, hCm⟩⟩
        · have heC : (e_all C).1 = (e_gt ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, by
              have := (Finset.mem_filter.mp C.2).2; omega⟩⟩).1 := by
            have h1 : e_all C = ⟨(e_gt ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, by
              have := (Finset.mem_filter.mp C.2).2; omega⟩⟩).1, _⟩ := dif_neg hCm
            exact congrArg Subtype.val h1
          rw [heC]
          exact he_gt ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1, by
            have := (Finset.mem_filter.mp C.2).2; omega⟩⟩
  obtain ⟨e0, he0⟩ := hdown (Fintype.card V) le_rfl
  let cG : V → {C : Finset V // C ∈ compsG.filter (fun C : Finset V => Fintype.card V - Fintype.card V ≤ C.card)} :=
    fun x => ⟨Finset.univ.filter fun y : V => G.Reachable x y,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by omega⟩⟩
  let cH : V → {D : Finset V // D ∈ compsH.filter (fun D : Finset V => Fintype.card V - Fintype.card V ≤ D.card)} :=
    fun y => ⟨Finset.univ.filter fun z : V => H.Reachable y z,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩, by omega⟩⟩
  have hmem_cG : ∀ x : V, x ∈ (cG x).1 := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x⟩
  have hmem_cH : ∀ y : V, y ∈ (cH y).1 := fun y =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl y⟩
  have hcG_eq : ∀ {x z : V}, z ∈ (cG x).1 → cG z = cG x := by
    intro x z hz
    have hxz : G.Reachable x z := (Finset.mem_filter.mp hz).2
    ext y
    simp only [cG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hxz.trans h, fun h => hxz.symm.trans h⟩
  have hcH_eq : ∀ {y z : V}, z ∈ (cH y).1 → cH z = cH y := by
    intro y z hz
    have hyz : H.Reachable y z := (Finset.mem_filter.mp hz).2
    ext w
    simp only [cH, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hyz.trans h, fun h => hyz.symm.trans h⟩
  have hchoice : ∀ C, (G.induce (C.1 : Set V)) ≃g (H.induce ((e0 C).1 : Set V)) :=
    fun C => Classical.choice (he0 C)
  have hmem_of_e0 : ∀ C (y : (e0 C).1), cH y.1 = e0 C := by
    intro C y
    have hDmem : (e0 C).1 ∈ compsH := (Finset.mem_filter.mp (e0 C).2).1
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hDmem
    have hyw : H.Reachable w y.1 := by
      have hy2 : y.1 ∈ (e0 C).1 := y.2
      have hy3 : y.1 ∈ Finset.univ.filter fun z : V => H.Reachable w z := by
        simp [hw, hy2]
      exact (Finset.mem_filter.mp hy3).2
    apply Subtype.ext
    ext z
    have hmem_rhs : z ∈ (e0 C).1 ↔ H.Reachable w z := by
      rw [← hw]; simp
    rw [hmem_rhs]
    simp only [cH, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hyw.trans h, fun h => hyw.symm.trans h⟩
  have hmem_of_e0_symm : ∀ D (x : (e0.symm D).1), cG x.1 = e0.symm D := by
    intro D x
    have hCmem : (e0.symm D).1 ∈ compsG := (Finset.mem_filter.mp (e0.symm D).2).1
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hCmem
    have hxw : G.Reachable w x.1 := by
      have hx2 : x.1 ∈ (e0.symm D).1 := x.2
      have hx3 : x.1 ∈ Finset.univ.filter fun z : V => G.Reachable w z := by
        simp [hw, hx2]
      exact (Finset.mem_filter.mp hx3).2
    apply Subtype.ext
    ext z
    have hmem_rhs : z ∈ (e0.symm D).1 ↔ G.Reachable w z := by
      rw [← hw]; simp
    rw [hmem_rhs]
    simp only [cG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hxw.trans h, fun h => hxw.symm.trans h⟩
  have hch_congr : ∀ {C₁ C₂} (h : C₁ = C₂) (x : V) (hx₁ : x ∈ C₁.1) (hx₂ : x ∈ C₂.1),
      (hchoice C₁ ⟨x, hx₁⟩).1 = (hchoice C₂ ⟨x, hx₂⟩).1 := by
    intro C₁ C₂ h x hx₁ hx₂; subst h; rfl
  have hch_symm_congr : ∀ {C₁ C₂} (h : C₁ = C₂) (y : V) (hy₁ : y ∈ (e0 C₁).1) (hy₂ : y ∈ (e0 C₂).1),
      ((hchoice C₁).symm ⟨y, hy₁⟩).1 = ((hchoice C₂).symm ⟨y, hy₂⟩).1 := by
    intro C₁ C₂ h y hy₁ hy₂; subst h; rfl
  let f : V → V := fun x => (hchoice (cG x) ⟨x, hmem_cG x⟩).1
  let g : V → V := fun y => ((hchoice (e0.symm (cH y))).symm ⟨y, by
    rw [e0.apply_symm_apply]; exact hmem_cH y⟩).1
  have hleft : Function.LeftInverse g f := by
    intro x
    have hcf : cH (f x) = e0 (cG x) := hmem_of_e0 (cG x) (hchoice (cG x) ⟨x, hmem_cG x⟩)
    have h1 : e0.symm (cH (f x)) = cG x := by rw [hcf, e0.symm_apply_apply]
    dsimp only [g]
    rw [hch_symm_congr h1 (f x) _ (hchoice (cG x) ⟨x, hmem_cG x⟩).2]
    exact congrArg Subtype.val ((hchoice (cG x)).symm_apply_apply ⟨x, hmem_cG x⟩)
  have hright : Function.RightInverse g f := by
    intro y
    have hcg : cG (g y) = e0.symm (cH y) := hmem_of_e0_symm (cH y)
      ((hchoice (e0.symm (cH y))).symm ⟨y, by rw [e0.apply_symm_apply]; exact hmem_cH y⟩)
    dsimp only [f]
    rw [hch_congr hcg (g y) _ ((hchoice (e0.symm (cH y))).symm ⟨y, by rw [e0.apply_symm_apply]; exact hmem_cH y⟩).2]
    exact congrArg Subtype.val ((hchoice (e0.symm (cH y))).apply_symm_apply ⟨y, by rw [e0.apply_symm_apply]; exact hmem_cH y⟩)
  refine ⟨⟨⟨f, g, hleft, hright⟩, ?_⟩⟩
  intro a b
  show H.Adj (f a) (f b) ↔ G.Adj a b
  by_cases hcab : cG a = cG b
  · have hba : b ∈ (cG a).1 := by rw [hcab]; exact hmem_cG b
    have hfb : f b = (hchoice (cG a) ⟨b, hba⟩).1 := hch_congr hcab.symm b (hmem_cG b) hba
    rw [hfb]
    exact (hchoice (cG a)).map_adj_iff (v := ⟨a, hmem_cG a⟩) (w := ⟨b, hba⟩)
  · constructor
    · intro hadjH
      have hreach : H.Reachable (f a) (f b) := hadjH.reachable
      have hch_eq : cH (f a) = cH (f b) := by
        apply hcH_eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.symm⟩
      have h1 : e0 (cG a) = e0 (cG b) := by
        rw [← hmem_of_e0 (cG a) (hchoice (cG a) ⟨a, hmem_cG a⟩),
            ← hmem_of_e0 (cG b) (hchoice (cG b) ⟨b, hmem_cG b⟩)]
        exact hch_eq
      exact absurd (e0.injective h1) hcab
    · intro hadjG
      have hca : cG a = cG b := hcG_eq (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hadjG.symm.reachable⟩)
      exact absurd hca hcab

private theorem degree_forced_of_universal {V : Type} [Fintype V] (G : SimpleGraph V)
    (v : V) (h : (G.neighborSet v).ncard + 1 = Fintype.card V) :
    ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard := by
  classical
  intro u _ w hwv hvw
  exfalso
  have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hvnot : v ∉ G.neighborFinset v := by
    intro hm; exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
  have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
    have hcoe := SimpleGraph.coe_neighborFinset G v
    simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
  have hcard : (insert v (G.neighborFinset v)).card = Fintype.card V := by
    rw [Finset.card_insert_of_notMem hvnot]; omega
  have heq : insert v (G.neighborFinset v) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hwmem : w ∈ insert v (G.neighborFinset v) := heq ▸ Finset.mem_univ w
  rcases Finset.mem_insert.mp hwmem with rfl | hw
  · exact hwv rfl
  · exact hvw ((SimpleGraph.mem_neighborFinset G v w).mp hw)

private theorem path4_of_connected_card4 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 4) (hconn : G.Connected)
    (hmax : ∀ v : V, (G.neighborSet v).ncard ≤ 2)
    (hleaf : ∃ a : V, (G.neighborSet a).ncard = 1) :
    ∃ a c d b : V, a ≠ c ∧ a ≠ d ∧ a ≠ b ∧ c ≠ d ∧ c ≠ b ∧ d ≠ b ∧
      (∀ x : V, x = a ∨ x = c ∨ x = d ∨ x = b) ∧
      (∀ x y : V, G.Adj x y ↔
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = c ∧ y = d) ∨ (x = d ∧ y = c) ∨
        (x = d ∧ y = b) ∨ (x = b ∧ y = d)) := by
  classical
  have hnc : ∀ v : V, (G.neighborSet v).ncard = (G.neighborFinset v).card := fun v => by
    have hcoe := SimpleGraph.coe_neighborFinset G v
    simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
  obtain ⟨a, ha1⟩ := hleaf
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by rw [← hnc a]; exact ha1)
  have hac : G.Adj a c := (SimpleGraph.mem_neighborFinset G a c).mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have ha_nb : ∀ x : V, G.Adj a x ↔ x = c := fun x => by
    rw [← SimpleGraph.mem_neighborFinset, hc_eq, Finset.mem_singleton]
  have hc_ge2 : 2 ≤ (G.neighborFinset c).card := by
    by_contra hlt
    have hle1 : (G.neighborFinset c).card ≤ 1 := by omega
    have ha_in_c : a ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c a).mpr hac.symm
    have hc_sing : G.neighborFinset c = {a} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_in_c, fun x hx => by
        by_contra hxa
        have hsub : ({a, x} : Finset V) ⊆ G.neighborFinset c := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl; exact ha_in_c; exact hx
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hxa)] at this; omega⟩)
    have hpos : 0 < (Finset.univ \ ({a, c} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hne_ac]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwn := (Finset.mem_sdiff.mp hw).2
    have hwa : w ≠ a := fun h => hwn (by simp [h])
    have hwc : w ≠ c := fun h => hwn (by simp [h])
    obtain ⟨p⟩ := hconn.preconnected a w
    have hstay : ∀ {u v : V}, G.Walk u v → (u = a ∨ u = c) → (v = a ∨ v = c) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u x v hux _ ih =>
          intro hu
          apply ih
          rcases hu with hu | hu
          · right; rw [hu] at hux; exact (ha_nb x).mp hux
          · left
            rw [hu] at hux
            have : x ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c x).mpr hux
            rw [hc_sing, Finset.mem_singleton] at this; exact this
    rcases hstay p (Or.inl rfl) with h1 | h2
    · exact hwa h1
    · exact hwc h2
  have hc_card2 : (G.neighborFinset c).card = 2 := by have := hmax c; rw [hnc c] at this; omega
  obtain ⟨u₁, u₂, hu12, hc_pair⟩ := Finset.card_eq_two.mp hc_card2
  have ha_in_c : a ∈ ({u₁, u₂} : Finset V) := hc_pair ▸ (SimpleGraph.mem_neighborFinset G c a).mpr hac.symm
  have hex_d : ∃ d : V, d ≠ a ∧ G.neighborFinset c = {a, d} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_c
    rcases ha_in_c with rfl | rfl
    · exact ⟨u₂, hu12.symm, hc_pair⟩
    · exact ⟨u₁, hu12, by rw [hc_pair, Finset.pair_comm]⟩
  obtain ⟨d, hda, hc_nb_set⟩ := hex_d
  have hcd : G.Adj c d := (SimpleGraph.mem_neighborFinset G c d).mp (hc_nb_set ▸ by simp)
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hc_nb : ∀ x : V, G.Adj c x ↔ x = a ∨ x = d := fun x => by
    rw [← SimpleGraph.mem_neighborFinset, hc_nb_set, Finset.mem_insert, Finset.mem_singleton]
  have h3card : ({a, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ac, hda.symm]), Finset.card_pair hne_cd]
  have hrem : (Finset.univ \ ({a, c, d} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3card]; omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem
  have hb_not : b ∉ ({a, c, d} : Finset V) :=
    (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
  have hne_ab : a ≠ b := fun h => hb_not (by simp [h])
  have hne_cb : c ≠ b := fun h => hb_not (by simp [h])
  have hne_db : d ≠ b := fun h => hb_not (by simp [h])
  have hall : ∀ x : V, x = a ∨ x = c ∨ x = d ∨ x = b := by
    intro x
    by_cases hx : x ∈ ({a, c, d} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto
    · have : x ∈ Finset.univ \ ({a, c, d} : Finset V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hb_eq, Finset.mem_singleton] at this; tauto
  have hdb : G.Adj d b := by
    obtain ⟨p⟩ := hconn.preconnected b a
    cases p with
    | nil => exact absurd rfl hne_ab.symm
    | @cons _ w _ hbw _ =>
        rcases hall w with hw | hw | hw | hw
        · rw [hw] at hbw; exact absurd ((ha_nb b).mp hbw.symm) hne_cb.symm
        · rw [hw] at hbw
          rcases (hc_nb b).mp hbw.symm with h1 | h2
          · exact absurd h1 hne_ab.symm
          · exact absurd h2 hne_db.symm
        · rw [hw] at hbw; exact hbw.symm
        · rw [hw] at hbw; exact absurd hbw (G.loopless.irrefl b)
  refine ⟨a, c, d, b, hne_ac, hda.symm, hne_ab, hne_cd, hne_cb, hne_db, hall, ?_⟩
  intro x y
  constructor
  · intro hxy
    rcases hall x with hx | hx | hx | hx
    · rw [hx] at hxy ⊢
      have hy := (ha_nb y).mp hxy
      exact Or.inl ⟨rfl, hy⟩
    · rw [hx] at hxy ⊢
      rcases (hc_nb y).mp hxy with hy | hy
      · exact Or.inr (Or.inl ⟨rfl, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))
    · rw [hx] at hxy ⊢
      rcases hall y with hy | hy | hy | hy
      · rw [hy] at hxy; exact absurd ((ha_nb d).mp hxy.symm) hne_cd.symm
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩)))
      · rw [hy] at hxy; exact absurd hxy (G.loopless.irrefl d)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))))
    · rw [hx] at hxy ⊢
      rcases hall y with hy | hy | hy | hy
      · rw [hy] at hxy; exact absurd ((ha_nb b).mp hxy.symm) hne_cb.symm
      · rw [hy] at hxy
        rcases (hc_nb b).mp hxy.symm with h1 | h2
        · exact absurd h1 hne_ab.symm
        · exact absurd h2 hne_db.symm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩))))
      · rw [hy] at hxy; exact absurd hxy (G.loopless.irrefl b)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hac
    · exact hac.symm
    · exact hcd
    · exact hcd.symm
    · exact hdb
    · exact hdb.symm

private theorem small_order_iso {V : Type} [Fintype V] (hV3 : 3 ≤ Fintype.card V)
    (hV4 : Fintype.card V ≤ 4) (G H : SimpleGraph V) (hGc : G.Connected) (hHc : H.Connected)
    (σ : V ≃ V) (hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard)
    (hno_df : ¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) :
    Nonempty (G ≃g H) := by
  classical
  have hpos_deg : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      have hpos : 0 < (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos; exact ⟨w, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨w, hwv⟩ := hex
    obtain ⟨p⟩ := hGc.preconnected v w
    cases p with
    | nil => exact absurd rfl hwv.symm
    | @cons _ u _ hvu _ =>
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hvu⟩
  have hlt_univ : ∀ v : V, (G.neighborSet v).ncard + 1 < Fintype.card V := by
    intro v
    have hle : (G.neighborSet v).ncard + 1 ≤ Fintype.card V := by
      have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
        have hcoe := SimpleGraph.coe_neighborFinset G v
        simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
      have hvnot : v ∉ G.neighborFinset v := fun hm =>
        G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
      have hc := Finset.card_le_univ (insert v (G.neighborFinset v))
      rw [Finset.card_insert_of_notMem hvnot] at hc; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd ⟨v, degree_forced_of_universal G v heq⟩ hno_df
  by_cases h3 : Fintype.card V = 3
  · exfalso
    have h1 : ∀ v : V, (G.neighborSet v).ncard = 1 := fun v => by
      have := hpos_deg v; have := hlt_univ v; omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    exact hno_df ⟨v₀, fun u _ w _ _ => by rw [h1 w, h1 u]; omega⟩
  · have h4 : Fintype.card V = 4 := by omega
    have hmaxG : ∀ v : V, (G.neighborSet v).ncard ≤ 2 := fun v => by have := hlt_univ v; omega
    have hmaxH : ∀ v : V, (H.neighborSet v).ncard ≤ 2 := fun v => by
      have := hmaxG (σ.symm v); rw [hdeg (σ.symm v), σ.apply_symm_apply] at this; exact this
    have hleafG : ∃ a : V, (G.neighborSet a).ncard = 1 := by
      by_contra hno
      push Not at hno
      have hall2 : ∀ v : V, (G.neighborSet v).ncard = 2 := fun v => by
        have := hpos_deg v; have := hmaxG v; have := hno v; omega
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := hne
      exact hno_df ⟨v₀, fun u _ w _ _ => by rw [hall2 w, hall2 u]; omega⟩
    obtain ⟨a, ha1⟩ := hleafG
    have hleafH : ∃ a' : V, (H.neighborSet a').ncard = 1 := ⟨σ a, (hdeg a).symm.trans ha1⟩
    obtain ⟨a1, c1, d1, b1, hac1, had1, hab1, hcd1, hcb1, hdb1, hall1, hadj1⟩ :=
      path4_of_connected_card4 G h4 hGc hmaxG ⟨a, ha1⟩
    obtain ⟨a2, c2, d2, b2, hac2, had2, hab2, hcd2, hcb2, hdb2, hall2, hadj2⟩ :=
      path4_of_connected_card4 H h4 hHc hmaxH hleafH
    let f : V → V := fun x =>
      if x = a1 then a2 else if x = c1 then c2 else if x = d1 then d2 else b2
    let g : V → V := fun y =>
      if y = a2 then a1 else if y = c2 then c1 else if y = d2 then d1 else b1
    have hleft : Function.LeftInverse g f := by
      intro x
      rcases hall1 x with rfl | rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hac1.symm, hac2.symm]
      · simp [f, g, had1.symm, hcd1.symm, had2.symm, hcd2.symm]
      · simp [f, g, hab1.symm, hcb1.symm, hdb1.symm, hab2.symm, hcb2.symm, hdb2.symm]
    have hright : Function.RightInverse g f := by
      intro y
      rcases hall2 y with rfl | rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hac1.symm, hac2.symm]
      · simp [f, g, had1.symm, hcd1.symm, had2.symm, hcd2.symm]
      · simp [f, g, hab1.symm, hcb1.symm, hdb1.symm, hab2.symm, hcb2.symm, hdb2.symm]
    refine ⟨⟨⟨f, g, hleft, hright⟩, ?_⟩⟩
    intro x y
    show H.Adj (f x) (f y) ↔ G.Adj x y
    rw [hadj2, hadj1]
    rcases hall1 x with rfl | rfl | rfl | rfl <;> rcases hall1 y with rfl | rfl | rfl | rfl <;>
      simp [f, hac1, had1, hab1, hcd1, hcb1, hdb1, hac2, had2, hab2, hcd2, hcb2, hdb2,
        hac1.symm, had1.symm, hab1.symm, hcd1.symm, hcb1.symm, hdb1.symm,
        hac2.symm, had2.symm, hab2.symm, hcd2.symm, hcb2.symm, hdb2.symm]

private theorem walk_crosses_set {V : Type} {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S → ∃ s ∈ S, ∃ w : V, w ∉ S ∧ G.Adj s w
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, ha, hb => by
      classical
      by_cases hmem : v' ∈ S
      · exact walk_crosses_set S p hmem hb
      · exact ⟨a, ha, v', hmem, h⟩

private theorem hasK4Minor_of_induce {V : Type} {G : SimpleGraph V} {S : Set V}
    (h : HasK4Minor (G.induce S)) : HasK4Minor G := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := h
  refine ⟨fun i => Subtype.val '' B i, ?_, ?_, ?_, ?_⟩
  · intro i; exact (hne i).image _
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have heq : a = b := Subtype.ext hba.symm
    exact Set.disjoint_left.mp (hdisj i j hij) ha (heq ▸ hb)
  · intro i
    obtain ⟨a₀, ha₀⟩ := hne i
    have : Nonempty (Subtype.val '' B i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨ax, hax, hx⟩ := x.2
    obtain ⟨ay, hay, hy⟩ := y.2
    obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
    have q := p.map (⟨fun t => ⟨t.1.1, t.1, t.2, rfl⟩, fun h => h⟩ :
      ((G.induce S).induce (B i)) →g (G.induce (Subtype.val '' B i)))
    have hx' : (⟨ax.1, ax, hax, rfl⟩ : Subtype.val '' B i) = x := Subtype.ext hx
    have hy' : (⟨ay.1, ay, hay, rfl⟩ : Subtype.val '' B i) = y := Subtype.ext hy
    rw [← hx', ← hy']
    exact ⟨q⟩
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
    exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩

private theorem hasK4Minor_of_add_edge_via_comp {V : Type} {G : SimpleGraph V}
    (U : Set V) (u v : V) (_hu : u ∈ U) (_hv : v ∈ U) (huv : u ≠ v)
    (C : Set V) (hCdisj : Disjoint U C) (hCconn : (G.induce C).Connected)
    (c₁ c₂ : V) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (huc₁ : G.Adj u c₁) (hvc₂ : G.Adj v c₂)
    (hK4 : HasK4Minor ({
      Adj := fun a b : U => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
      symm := ⟨fun (a b : U) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun (a : U) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.loopless.irrefl a.1 h
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)⟩ } : SimpleGraph U)) :
    HasK4Minor G := by
  classical
  let G' : SimpleGraph U := {
    Adj := fun a b : U => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
    symm := ⟨fun (a b : U) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨fun (a : U) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless.irrefl a.1 h
      · exact huv (h1.symm.trans h2)
      · exact huv (h2.symm.trans h1)⟩ }
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := hK4
  let A : Fin 4 → Set V := fun i => Subtype.val '' B i
  have hAU : ∀ i, A i ⊆ U := by
    intro i x hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
  have hAdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact Set.disjoint_left.mp (hdisj i j hij) ha (Subtype.ext hba.symm ▸ hb)
  by_cases huB : ∃ i₀ : Fin 4, u ∈ A i₀
  · obtain ⟨i₀, hui₀⟩ := huB
    let A' : Fin 4 → Set V := fun i => if i = i₀ then A i ∪ C else A i
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨a, ha⟩ := hne i
      by_cases hi : i = i₀
      · subst hi; simp only [A', ↓reduceIte]; exact ⟨a.1, Or.inl ⟨a, ha, rfl⟩⟩
      · simp only [A', if_neg hi]; exact ⟨a.1, ⟨a, ha, rfl⟩⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ i := hij.symm
        simp only [A', if_pos rfl, if_neg hj] at hxi hxj
        rcases hxi with hxi | hxi
        · exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
        · exact Set.disjoint_left.mp hCdisj (hAU j hxj) hxi
      · by_cases hj : j = i₀
        · subst hj
          simp only [A', if_neg hi, if_pos rfl] at hxi hxj
          rcases hxj with hxj | hxj
          · exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
          · exact Set.disjoint_left.mp hCdisj (hAU i hxi) hxj
        · simp only [A', if_neg hi, if_neg hj] at hxi hxj
          exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
    · intro i
      by_cases hi : i = i₀
      · subst hi
        change (G.induce (if i = i then A i ∪ C else A i)).Connected
        rw [if_pos rfl]
        have : Nonempty ((A i ∪ C : Set V)) := ⟨⟨u, Or.inl hui₀⟩⟩
        let embC : (G.induce C) →g (G.induce (A i ∪ C)) :=
          ⟨fun t => ⟨t.1, Or.inr t.2⟩, fun h => h⟩
        have hstep : ∀ {a b : B i}, (G'.induce (B i)).Adj a b →
            (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩
              ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ := by
          intro a b hab
          rcases hab with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact SimpleGraph.Adj.reachable hG
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨c₁, Or.inr hc₁⟩ ⟨c₂, Or.inr hc₂⟩ :=
              ⟨pc.map embC⟩
            have ha' : a.1.1 = u := ha
            have hb' : b.1.1 = v := hb
            have r1 : (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩ ⟨c₁, Or.inr hc₁⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj a.1.1 c₁ by rw [ha']; exact huc₁)
            have r2 : (G.induce (A i ∪ C)).Reachable ⟨c₂, Or.inr hc₂⟩ ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj c₂ b.1.1 by rw [hb']; exact hvc₂.symm)
            exact (r1.trans pc').trans r2
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨c₂, hc₂⟩ ⟨c₁, hc₁⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨c₂, Or.inr hc₂⟩ ⟨c₁, Or.inr hc₁⟩ :=
              ⟨pc.map embC⟩
            have ha' : a.1.1 = v := ha
            have hb' : b.1.1 = u := hb
            have r1 : (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩ ⟨c₂, Or.inr hc₂⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj a.1.1 c₂ by rw [ha']; exact hvc₂)
            have r2 : (G.induce (A i ∪ C)).Reachable ⟨c₁, Or.inr hc₁⟩ ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj c₁ b.1.1 by rw [hb']; exact huc₁.symm)
            exact (r1.trans pc').trans r2
        have hwalk : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
            (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩
              ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih => exact (hstep h).trans ih
        have hto_u : ∀ x : (A i ∪ C : Set V),
            (G.induce (A i ∪ C)).Reachable x ⟨u, Or.inl hui₀⟩ := by
          intro ⟨x, hx⟩
          rcases hx with ⟨ax, hax, rfl⟩ | hxC
          · have ⟨au, hau, hu_eq⟩ := hui₀
            obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨au, hau⟩
            have hr := hwalk p
            have hu' : (⟨au.1, Or.inl ⟨au, hau, rfl⟩⟩ : (A i ∪ C : Set V)) = ⟨u, Or.inl hui₀⟩ :=
              Subtype.ext hu_eq
            exact hu' ▸ hr
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨x, hxC⟩ ⟨c₁, hc₁⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨x, Or.inr hxC⟩ ⟨c₁, Or.inr hc₁⟩ :=
              ⟨pc.map embC⟩
            exact pc'.trans (SimpleGraph.Adj.reachable huc₁.symm)
        exact ⟨fun x y => (hto_u x).trans (hto_u y).symm⟩
      · change (G.induce (if i = i₀ then A i ∪ C else A i)).Connected
        rw [if_neg hi]
        have hu_not : u ∉ A i := fun h => Set.disjoint_left.mp (hAdisj i i₀ hi) h hui₀
        obtain ⟨a₀, ha₀⟩ := hne i
        have : Nonempty (A i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨ax, hax, hx⟩ := x.2
        obtain ⟨ay, hay, hy⟩ := y.2
        obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
        have hlift : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
            (G.induce (A i)).Reachable ⟨a.1.1, a.1, a.2, rfl⟩ ⟨b.1.1, b.1, b.2, rfl⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a' m' b' h _ ih =>
              have hG : (G.induce (A i)).Adj ⟨a'.1.1, a'.1, a'.2, rfl⟩ ⟨m'.1.1, m'.1, m'.2, rfl⟩ := by
                rcases h with h | ⟨h1, _⟩ | ⟨_, h2⟩
                · exact h
                · exact absurd ⟨a'.1, a'.2, h1⟩ hu_not
                · exact absurd ⟨m'.1, m'.2, h2⟩ hu_not
              exact (SimpleGraph.Adj.reachable hG).trans ih
        have hx' : (⟨ax.1, ax, hax, rfl⟩ : A i) = x := Subtype.ext hx
        have hy' : (⟨ay.1, ay, hay, rfl⟩ : A i) = y := Subtype.ext hy
        rw [← hx', ← hy']
        exact hlift p
    · intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
      rcases hab with hG | ⟨ha_u, hb_v⟩ | ⟨ha_v, hb_u⟩
      · refine ⟨a.1, ?_, b.1, ?_, hG⟩
        · by_cases hi : i = i₀
          · simp only [A', if_pos hi]; exact Or.inl ⟨a, ha, rfl⟩
          · simp only [A', if_neg hi]; exact ⟨a, ha, rfl⟩
        · by_cases hj : j = i₀
          · simp only [A', if_pos hj]; exact Or.inl ⟨b, hb, rfl⟩
          · simp only [A', if_neg hj]; exact ⟨b, hb, rfl⟩
      · have hi : i = i₀ := by
          by_contra hne'
          exact Set.disjoint_left.mp (hAdisj i i₀ hne') ⟨a, ha, ha_u⟩ hui₀
        subst hi
        have hj : j ≠ i := hij.symm
        refine ⟨c₂, by simp [A', hc₂], b.1, by simp [A', hj]; exact ⟨b, hb, rfl⟩, ?_⟩
        rw [hb_v]; exact hvc₂.symm
      · have hj : j = i₀ := by
          by_contra hne'
          exact Set.disjoint_left.mp (hAdisj j i₀ hne') ⟨b, hb, hb_u⟩ hui₀
        subst hj
        refine ⟨a.1, by simp [A', hij]; exact ⟨a, ha, rfl⟩, c₂, by simp [A', hc₂], ?_⟩
        rw [ha_v]; exact hvc₂
  · push Not at huB
    refine ⟨A, fun i => (hne i).image _, hAdisj, ?_, ?_⟩
    · intro i
      obtain ⟨a₀, ha₀⟩ := hne i
      have : Nonempty (A i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨ax, hax, hx⟩ := x.2
      obtain ⟨ay, hay, hy⟩ := y.2
      obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
      have hlift : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
          (G.induce (A i)).Reachable ⟨a.1.1, a.1, a.2, rfl⟩ ⟨b.1.1, b.1, b.2, rfl⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a' m' b' h _ ih =>
            have hG : (G.induce (A i)).Adj ⟨a'.1.1, a'.1, a'.2, rfl⟩ ⟨m'.1.1, m'.1, m'.2, rfl⟩ := by
              rcases h with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd ⟨a'.1, a'.2, h1⟩ (huB i)
              · exact absurd ⟨m'.1, m'.2, h2⟩ (huB i)
            exact (SimpleGraph.Adj.reachable hG).trans ih
      have hx' : (⟨ax.1, ax, hax, rfl⟩ : A i) = x := Subtype.ext hx
      have hy' : (⟨ay.1, ay, hay, rfl⟩ : A i) = y := Subtype.ext hy
      rw [← hx', ← hy']
      exact hlift p
    · intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
      have hG : G.Adj a.1 b.1 := by
        rcases hab with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd ⟨a, ha, h1⟩ (huB i)
        · exact absurd ⟨b, hb, h2⟩ (huB j)
      exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hG⟩

private theorem exists_cycle_of_min_deg_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hne : Nonempty V) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ∃ L : ℕ, ∃ hL : 3 ≤ L, ∃ c : Fin L → V, Function.Injective c ∧
      ∀ i : Fin L, G.Adj (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hnodup_le : ∀ l : List V, l.Nodup → l.length ≤ Fintype.card V := by
    intro l hnd
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  have hex : ∃ l : List V, l.Nodup ∧ l ≠ [] ∧ l.IsChain G.Adj ∧
      (∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length) := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
      ∃ l : List V, l.Nodup ∧ l ≠ [] ∧ l.IsChain G.Adj ∧ l.length = k
    have hSne : S.Nonempty := by
      obtain ⟨v₀⟩ := hne
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v₀], List.nodup_singleton v₀, List.cons_ne_nil _ _, List.isChain_singleton _, rfl⟩⟩
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id hSne
    obtain ⟨l, hnd, hlne, hch, hlen⟩ := (Finset.mem_filter.mp hkS).2
    refine ⟨l, hnd, hlne, hch, fun l' hnd' hch' => ?_⟩
    by_cases hl'e : l' = []
    · subst hl'e; simp
    · have hmem : l'.length ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hnodup_le l' hnd')),
         l', hnd', hl'e, hch', rfl⟩
      have := hkmax l'.length hmem
      simpa [hlen] using this
  obtain ⟨l, hnd, hlne, hch, hmax⟩ := hex
  let v := l.getLast hlne
  have hnb_mem : ∀ w : V, G.Adj v w → w ∈ l := by
    intro w hvw
    by_contra hwn
    let l' := l ++ [w]
    have hnd' : l'.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton w, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro h; exact hwn (h ▸ ha)⟩
    have hch' : l'.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton w, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hlne] at hx
      have hx' : x = v := Option.some.inj hx.symm
      rw [List.head?_cons, Option.mem_some_iff] at hy
      rw [hx', ← hy]; exact hvw
    have hle := hmax l' hnd' hch'
    simp [l'] at hle
  have hlen2 : 2 ≤ l.length := by
    have hpos : 0 < (G.neighborSet v).ncard := by have := hdeg v; omega
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v).ncard ≠ 0)
    have hwl : w ∈ l := hnb_mem w hw
    have hvl : v ∈ l := List.getLast_mem hlne
    have hvw : v ≠ w := G.ne_of_adj hw
    have hsub : ({v, w} : Finset V) ⊆ l.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hvw, List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  let prev := l[l.length - 2]'(by omega)
  have hex_w : ∃ w : V, G.Adj v w ∧ w ≠ prev := by
    by_contra hno
    push Not at hno
    have hsub : G.neighborSet v ⊆ {prev} := fun w hw => Set.mem_singleton_iff.mpr (hno w hw)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    have := hdeg v
    omega
  obtain ⟨w, hvw, hwprev⟩ := hex_w
  have hwl : w ∈ l := hnb_mem w hvw
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwl
  have hidx_ne_last : idx ≠ l.length - 1 := by
    intro heq
    have h1 : l[idx]'hidx_lt = l[l.length - 1]'(by omega) := by congr 1
    have hwv : w = v := hidx_eq.symm.trans (h1.trans (List.getLast_eq_getElem hlne).symm)
    exact G.ne_of_adj hvw hwv.symm
  have hidx_ne_prev : idx ≠ l.length - 2 := by
    intro heq
    have h1 : l[idx]'hidx_lt = prev := by dsimp only [prev]; congr 1
    exact hwprev (hidx_eq.symm.trans h1)
  have hL : 3 ≤ l.length - idx := by omega
  let L := l.length - idx
  refine ⟨L, hL, fun i => l[idx + i.1]'(by omega), ?_, ?_⟩
  · intro i j hij
    have hinj_get := List.nodup_iff_injective_getElem.mp hnd
    have h := @hinj_get ⟨idx + i.1, by omega⟩ ⟨idx + j.1, by omega⟩ hij
    ext; simp only [Fin.mk.injEq] at h; omega
  · intro i
    by_cases hlast : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have hrel := (List.isChain_iff_getElem.mp hch) (idx + i.1) (by omega)
      simpa [Nat.add_assoc] using hrel
    · have hi : i.1 = L - 1 := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [hi, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, Nat.add_zero]
      have h1 : l[idx + i.1]'(by omega) = v := by
        have heq : idx + i.1 = l.length - 1 := by omega
        simp only [heq, ← List.getLast_eq_getElem hlne, v]
      rw [h1, hidx_eq]
      exact hvw

private theorem cycle_arc_connected {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (c : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (a b : ℕ) (ha : a ≤ b) (hb : b < L) :
    (G.induce {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}).Connected := by
  have : Nonempty {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x} :=
    ⟨⟨c ⟨a, by omega⟩, ⟨a, by omega⟩, le_rfl, ha, rfl⟩⟩
  have hreach : ∀ k : ℕ, ∀ (hk1 : a ≤ k) (hk2 : k ≤ b),
      (G.induce {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}).Reachable
        ⟨c ⟨a, by omega⟩, ⟨a, by omega⟩, le_rfl, ha, rfl⟩
        ⟨c ⟨k, by omega⟩, ⟨k, by omega⟩, hk1, hk2, rfl⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk1 hk2
        have ha0 : a = 0 := by omega
        subst ha0; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
        intro hk1 hk2
        by_cases hka : k + 1 = a
        · subst hka; exact SimpleGraph.Reachable.refl _
        · have hk1' : a ≤ k := by omega
          have hprev := ih hk1' (by omega)
          have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : G.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩) := by
            have := hadj ⟨k, by omega⟩
            simpa [hmod] using this
          exact hprev.trans (SimpleGraph.Adj.reachable hstep)
  refine ⟨fun x y => ?_⟩
  obtain ⟨ix, hix1, hix2, hx⟩ := x.2
  obtain ⟨iy, hiy1, hiy2, hy⟩ := y.2
  have rx := hreach ix.1 hix1 hix2
  have ry := hreach iy.1 hiy1 hiy2
  have hx' : (⟨c ix, ix, hix1, hix2, rfl⟩ : {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}) = x :=
    Subtype.ext hx
  have hy' : (⟨c iy, iy, hiy1, hiy2, rfl⟩ : {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}) = y :=
    Subtype.ext hy
  exact (hx' ▸ rx).symm.trans (hy' ▸ ry)

private theorem hasK4Minor_of_three_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 4 ≤ Fintype.card V)
    (h3 : ∀ a b : V, (G.induce {x : V | x ≠ a ∧ x ≠ b}).Connected) :
    HasK4Minor G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg3 : ∀ v : V, 3 ≤ (G.neighborSet v).ncard := by
    intro v
    by_contra hlt
    have hle : (G.neighborSet v).ncard ≤ 2 := by omega
    have hcard_nb : (G.neighborFinset v).card ≤ 2 := by
      have hcoe := SimpleGraph.coe_neighborFinset G v
      have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
        simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
      omega
    have hex_ab : ∃ a b : V, a ≠ v ∧ b ≠ v ∧ G.neighborFinset v ⊆ {a, b} := by
      have hne_other : (Finset.univ.erase v).Nonempty := by
        have h1 : 0 < (Finset.univ.erase v).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        exact Finset.card_pos.mp h1
      obtain ⟨w₀, hw₀⟩ := hne_other
      have hw₀v : w₀ ≠ v := (Finset.mem_erase.mp hw₀).1
      rcases Nat.lt_or_eq_of_le hcard_nb with hlt2 | heq2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
        · have hemp : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by omega)
          exact ⟨w₀, w₀, hw₀v, hw₀v, by simp [hemp]⟩
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
          have hav : a ≠ v := by
            have : a ∈ G.neighborFinset v := ha ▸ Finset.mem_singleton_self a
            exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v a).mp this)).symm
          exact ⟨a, a, hav, hav, by rw [ha]; intro x hx; simp [Finset.mem_singleton.mp hx]⟩
      · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp heq2
        have hav : a ≠ v := by
          have : a ∈ G.neighborFinset v := hpair ▸ Finset.mem_insert_self a {b}
          exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v a).mp this)).symm
        have hbv : b ≠ v := by
          have : b ∈ G.neighborFinset v := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v b).mp this)).symm
        exact ⟨a, b, hav, hbv, hpair ▸ Subset.rfl⟩
    obtain ⟨a, b, hav, hbv, hsub⟩ := hex_ab
    have hex_z : ∃ z : V, z ≠ v ∧ z ≠ a ∧ z ≠ b := by
      have hc : ({v, a, b} : Finset V).card ≤ 3 := by
        calc ({v, a, b} : Finset V).card ≤ ({a, b} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      have hpos : 0 < (Finset.univ \ ({v, a, b} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzn := (Finset.mem_sdiff.mp hz).2
      exact ⟨z, fun h => hzn (by simp [h]), fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩
    obtain ⟨z, hzv, hza, hzb⟩ := hex_z
    obtain ⟨p⟩ := (h3 a b).preconnected ⟨v, hav.symm, hbv.symm⟩ ⟨z, hza, hzb⟩
    cases p with
    | nil => exact hzv rfl
    | @cons _ w _ hadj _ =>
        have hw_nb : w.1 ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w.1).mpr hadj
        have hw_ab := hsub hw_nb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_ab
        rcases hw_ab with h1 | h2
        · exact w.2.1 h1
        · exact w.2.2 h2
  obtain ⟨L, hL, c, hinj, hadj⟩ := exists_cycle_of_min_deg_ge_two G hneV (fun v => by have := hdeg3 v; omega)
  let Cset : Finset V := Finset.univ.image c
  by_cases hall : Cset = Finset.univ
  · have hLcard : L = Fintype.card V := by
      have h1 : Cset.card = L := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [hall, Finset.card_univ] at h1; exact h1.symm
    have hL4 : 4 ≤ L := by omega
    let v0 := c ⟨0, by omega⟩
    let v1 := c ⟨1, by omega⟩
    let vL := c ⟨L - 1, by omega⟩
    have hex_k : ∃ k : Fin L, 2 ≤ k.1 ∧ k.1 ≤ L - 2 ∧ G.Adj v0 (c k) := by
      have hnb_card : 3 ≤ (G.neighborFinset v0).card := by
        have hcoe := SimpleGraph.coe_neighborFinset G v0
        have hnc : (G.neighborSet v0).ncard = (G.neighborFinset v0).card := by
          simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v0)
        have := hdeg3 v0; omega
      have hpos : 0 < (G.neighborFinset v0 \ ({v1, vL} : Finset V)).card := by
        have hle : ({v1, vL} : Finset V).card ≤ 2 := Finset.card_le_two
        have hs : (G.neighborFinset v0).card ≤ (G.neighborFinset v0 \ {v1, vL}).card + ({v1, vL} : Finset V).card :=
          Finset.card_le_card_sdiff_add_card
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwnb : G.Adj v0 w := (SimpleGraph.mem_neighborFinset G v0 w).mp (Finset.mem_sdiff.mp hw).1
      have hwnot : w ∉ ({v1, vL} : Finset V) := (Finset.mem_sdiff.mp hw).2
      have hwC : w ∈ Cset := hall ▸ Finset.mem_univ w
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwC
      have hk0 : k.1 ≠ 0 := fun h => G.ne_of_adj hwnb (by
        have hk' : (⟨0, by omega⟩ : Fin L) = k := Fin.ext h.symm
        exact congrArg c hk')
      have hk1 : k.1 ≠ 1 := fun h => hwnot (by simp [v1, show k = ⟨1, by omega⟩ from Fin.ext h])
      have hkL : k.1 ≠ L - 1 := fun h => hwnot (by simp [vL, show k = ⟨L - 1, by omega⟩ from Fin.ext h])
      exact ⟨k, by omega, by omega, hwnb⟩
    obtain ⟨k, hk2, hkL, hchord⟩ := hex_k
    let A : Set V := {x : V | ∃ i : Fin L, 1 ≤ i.1 ∧ i.1 ≤ k.1 - 1 ∧ c i = x}
    let B : Set V := {x : V | ∃ i : Fin L, k.1 + 1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}
    have hAconn : (G.induce A).Connected := cycle_arc_connected hL c hadj 1 (k.1 - 1) (by omega) (by omega)
    have hBconn : (G.induce B).Connected := cycle_arc_connected hL c hadj (k.1 + 1) (L - 1) (by omega) (by omega)
    have hAB_edge : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
      have ha1 : c ⟨1, by omega⟩ ∈ A := ⟨⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have hb1 : c ⟨L - 1, by omega⟩ ∈ B := ⟨⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hne01 : c ⟨1, by omega⟩ ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); simp at this
      have hnek1 : c ⟨1, by omega⟩ ≠ c k := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      have hne0L : c ⟨L - 1, by omega⟩ ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      have hnekL : c ⟨L - 1, by omega⟩ ≠ c k := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      obtain ⟨p⟩ := (h3 v0 (c k)).preconnected ⟨c ⟨1, by omega⟩, hne01, hnek1⟩ ⟨c ⟨L - 1, by omega⟩, hne0L, hnekL⟩
      let S : Set {x : V | x ≠ v0 ∧ x ≠ c k} := {x | x.1 ∈ A}
      have hbnot : (⟨c ⟨L - 1, by omega⟩, hne0L, hnekL⟩ : {x : V | x ≠ v0 ∧ x ≠ c k}) ∉ S := by
        rintro ⟨i, hi1, hi2, hci⟩
        have := congrArg Fin.val (hinj hci); simp at this; omega
      obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set S p ha1 hbnot
      have htB : t.1 ∈ B := by
        have htC : t.1 ∈ Cset := hall ▸ Finset.mem_univ t.1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp htC
        have hi0 : i.1 ≠ 0 := fun h => t.2.1 (by rw [← hi]; exact congrArg c (Fin.ext h))
        have hik : i.1 ≠ k.1 := fun h => t.2.2 (by rw [← hi]; exact congrArg c (Fin.ext h))
        have hinotA : ¬ (1 ≤ i.1 ∧ i.1 ≤ k.1 - 1) := fun h => ht ⟨i, h.1, h.2, hi⟩
        exact ⟨i, by omega, by omega, hi⟩
      exact ⟨s.1, hs, t.1, htB, hst⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hAB_edge
    let br : Fin 4 → Set V := ![{v0}, {c k}, A, B]
    refine ⟨br, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨v0, rfl⟩
      · exact ⟨c k, rfl⟩
      · exact ⟨c ⟨1, by omega⟩, ⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      · exact ⟨c ⟨L - 1, by omega⟩, ⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        rw [Set.disjoint_left]
        intro x h1 h2
      · have h1' : x = v0 := h1; have h2' : x = c k := h2
        have := congrArg Fin.val (hinj (h1'.symm.trans h2')); simp at this; omega
      · have h1' : x = v0 := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); simp at this; omega
      · have h1' : x = v0 := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); simp at this; omega
      · have h1' : x = c k := h1; have h2' : x = v0 := h2
        have := congrArg Fin.val (hinj (h1'.symm.trans h2')); simp at this; omega
      · have h1' : x = c k := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); omega
      · have h1' : x = c k := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); omega
      · have h2' : x = v0 := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); simp at this; omega
      · have h2' : x = c k := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); omega
      · obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci1.trans hci2.symm)); omega
      · have h2' : x = v0 := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); simp at this; omega
      · have h2' : x = c k := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); omega
      · obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci1.trans hci2.symm)); omega
    · intro i
      fin_cases i
      · change (G.induce ({v0} : Set V)).Connected
        have : Nonempty ({v0} : Set V) := ⟨⟨v0, rfl⟩⟩
        exact ⟨fun x y => by rw [Subtype.ext (x.2.trans y.2.symm)]⟩
      · change (G.induce ({c k} : Set V)).Connected
        have : Nonempty ({c k} : Set V) := ⟨⟨c k, rfl⟩⟩
        exact ⟨fun x y => by rw [Subtype.ext (x.2.trans y.2.symm)]⟩
      · exact hAconn
      · exact hBconn
    · intro i j hij
      have h01 : G.Adj v0 (c k) := hchord
      have h02 : G.Adj v0 (c ⟨1, by omega⟩) := by
        have := hadj ⟨0, by omega⟩; simpa [Nat.mod_eq_of_lt (by omega : 1 < L)] using this
      have h03 : G.Adj v0 (c ⟨L - 1, by omega⟩) := by
        have := hadj ⟨L - 1, by omega⟩
        have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simpa [hm] using this.symm
      have h12 : G.Adj (c k) (c ⟨k.1 - 1, by omega⟩) := by
        have := hadj ⟨k.1 - 1, by omega⟩
        have hm : (k.1 - 1 + 1) % L = k.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2]
        simpa [hm] using this.symm
      have h13 : G.Adj (c k) (c ⟨k.1 + 1, by omega⟩) := by
        have := hadj k
        have hm : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hm] using this
      have ha1 : c ⟨1, by omega⟩ ∈ A := ⟨⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have ha_k : c ⟨k.1 - 1, by omega⟩ ∈ A := ⟨⟨k.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hb_k : c ⟨k.1 + 1, by omega⟩ ∈ B := ⟨⟨k.1 + 1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have hb_L : c ⟨L - 1, by omega⟩ ∈ B := ⟨⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨v0, rfl, c k, rfl, h01⟩
      · exact ⟨v0, rfl, c ⟨1, by omega⟩, ha1, h02⟩
      · exact ⟨v0, rfl, c ⟨L - 1, by omega⟩, hb_L, h03⟩
      · exact ⟨c k, rfl, v0, rfl, h01.symm⟩
      · exact ⟨c k, rfl, c ⟨k.1 - 1, by omega⟩, ha_k, h12⟩
      · exact ⟨c k, rfl, c ⟨k.1 + 1, by omega⟩, hb_k, h13⟩
      · exact ⟨c ⟨1, by omega⟩, ha1, v0, rfl, h02.symm⟩
      · exact ⟨c ⟨k.1 - 1, by omega⟩, ha_k, c k, rfl, h12.symm⟩
      · exact ⟨a₀, ha₀, b₀, hb₀, hab₀⟩
      · exact ⟨c ⟨L - 1, by omega⟩, hb_L, v0, rfl, h03.symm⟩
      · exact ⟨c ⟨k.1 + 1, by omega⟩, hb_k, c k, rfl, h13.symm⟩
      · exact ⟨b₀, hb₀, a₀, ha₀, hab₀.symm⟩
  · have hex_w : ∃ w : V, w ∉ Cset := by
      by_contra hno; push Not at hno; exact hall (Finset.eq_univ_iff_forall.mpr hno)
    obtain ⟨w, hw⟩ := hex_w
    let Out : Set V := {x : V | x ∉ Cset}
    let D : Set V := {x : V | ∃ hx : x ∈ Out, (G.induce Out).Reachable ⟨w, hw⟩ ⟨x, hx⟩}
    have hwD : w ∈ D := ⟨hw, SimpleGraph.Reachable.refl _⟩
    have hDconn : (G.induce D).Connected := by
      have : Nonempty D := ⟨⟨w, hwD⟩⟩
      have hto : ∀ x : D, (G.induce D).Reachable ⟨w, hwD⟩ x := by
        intro ⟨x, hxOut, hr⟩
        obtain ⟨p⟩ := hr
        have hlift : ∀ {a b : Out} (q : (G.induce Out).Walk a b)
            (hra : (G.induce Out).Reachable ⟨w, hw⟩ a),
            (G.induce D).Reachable ⟨a.1, a.2, hra⟩ ⟨b.1, b.2, hra.trans ⟨q⟩⟩ := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a m b ham q ih =>
              intro hra
              have hadj' : (G.induce D).Adj ⟨a.1, a.2, hra⟩
                  ⟨m.1, m.2, hra.trans (SimpleGraph.Adj.reachable ham)⟩ := ham
              exact (SimpleGraph.Adj.reachable hadj').trans
                (ih (hra.trans (SimpleGraph.Adj.reachable ham)))
        exact hlift p (SimpleGraph.Reachable.refl _)
      exact ⟨fun x y => (hto x).symm.trans (hto y)⟩
    let NC : Finset (Fin L) := Finset.univ.filter fun i : Fin L => ∃ d ∈ D, G.Adj (c i) d
    have hNC3 : 3 ≤ NC.card := by
      by_contra hlt
      have hle : NC.card ≤ 2 := by omega
      have hex_ab : ∃ a b : Fin L, NC ⊆ {a, b} := by
        let i0 : Fin L := ⟨0, by omega⟩
        rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
          · have hemp : NC = ∅ := Finset.card_eq_zero.mp (by omega)
            exact ⟨i0, i0, hemp ▸ Finset.empty_subset _⟩
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
            exact ⟨a, a, by rw [ha]; intro x hx; simp [Finset.mem_singleton.mp hx]⟩
        · obtain ⟨a, b, _, hpair⟩ := Finset.card_eq_two.mp heq2
          exact ⟨a, b, hpair ▸ Subset.rfl⟩
      obtain ⟨a, b, hNCsub⟩ := hex_ab
      have hex_y : ∃ y : Fin L, y ≠ a ∧ y ≠ b := by
        have hpos : 0 < (Finset.univ \ ({a, b} : Finset (Fin L))).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_two (a := a) (b := b); omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        have hyn := (Finset.mem_sdiff.mp hy).2
        exact ⟨y, fun h => hyn (by simp [h]), fun h => hyn (by simp [h])⟩
      obtain ⟨y, hya, hyb⟩ := hex_y
      have hwa : w ≠ c a := fun h => hw (h ▸ Finset.mem_image_of_mem c (Finset.mem_univ a))
      have hwb : w ≠ c b := fun h => hw (h ▸ Finset.mem_image_of_mem c (Finset.mem_univ b))
      have hyca : c y ≠ c a := fun h => hya (hinj h)
      have hycb : c y ≠ c b := fun h => hyb (hinj h)
      obtain ⟨p⟩ := (h3 (c a) (c b)).preconnected ⟨w, hwa, hwb⟩ ⟨c y, hyca, hycb⟩
      let SD : Set {x : V | x ≠ c a ∧ x ≠ c b} := {x | x.1 ∈ D}
      have hynotD : (⟨c y, hyca, hycb⟩ : {x : V | x ≠ c a ∧ x ≠ c b}) ∉ SD := by
        rintro ⟨hyOut, _⟩; exact hyOut (Finset.mem_image_of_mem c (Finset.mem_univ y))
      obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SD p hwD hynotD
      by_cases htC : t.1 ∈ Cset
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp htC
        have hiNC : i ∈ NC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.1, hs, by rw [hi]; exact hst.symm⟩
        have hmem := hNCsub hiNC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact t.2.1 hi.symm
        · exact t.2.2 hi.symm
      · apply ht
        obtain ⟨hsOut, hsReach⟩ := hs
        exact ⟨htC, hsReach.trans (SimpleGraph.Adj.reachable hst)⟩
    obtain ⟨i0, hi0NC, hi0min⟩ := Finset.exists_min_image NC (fun i : Fin L => i.1) (Finset.card_pos.mp (by omega))
    have hNC1_ne : (NC.erase i0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi0NC]; omega
    obtain ⟨i1, hi1E, hi1min⟩ := Finset.exists_min_image (NC.erase i0) (fun i : Fin L => i.1) hNC1_ne
    have hi1NC : i1 ∈ NC := Finset.mem_of_mem_erase hi1E
    have hi1ne0 : i1 ≠ i0 := (Finset.mem_erase.mp hi1E).1
    have hNC2_ne : ((NC.erase i0).erase i1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi1E, Finset.card_erase_of_mem hi0NC]; omega
    obtain ⟨i2, hi2E⟩ := hNC2_ne
    have hi2E1 : i2 ∈ NC.erase i0 := Finset.mem_of_mem_erase hi2E
    have hi2NC : i2 ∈ NC := Finset.mem_of_mem_erase hi2E1
    have hi2ne1 : i2 ≠ i1 := (Finset.mem_erase.mp hi2E).1
    have hi2ne0 : i2 ≠ i0 := (Finset.mem_erase.mp hi2E1).1
    have h01 : i0.1 < i1.1 := lt_of_le_of_ne (hi0min i1 hi1NC) (fun h => hi1ne0 (Fin.ext h.symm))
    have h12 : i1.1 < i2.1 := lt_of_le_of_ne (hi1min i2 hi2E1) (fun h => hi2ne1 (Fin.ext h.symm))
    obtain ⟨d0, hd0D, hd0adj⟩ := (Finset.mem_filter.mp hi0NC).2
    obtain ⟨d1, hd1D, hd1adj⟩ := (Finset.mem_filter.mp hi1NC).2
    obtain ⟨d2, hd2D, hd2adj⟩ := (Finset.mem_filter.mp hi2NC).2
    let A0 : Set V := {x : V | ∃ i : Fin L, i0.1 ≤ i.1 ∧ i.1 ≤ i1.1 - 1 ∧ c i = x}
    let A1 : Set V := {x : V | ∃ i : Fin L, i1.1 ≤ i.1 ∧ i.1 ≤ i2.1 - 1 ∧ c i = x}
    let A2 : Set V := {x : V | ∃ i : Fin L, (i2.1 ≤ i.1 ∨ i.1 < i0.1) ∧ c i = x}
    have hA0conn : (G.induce A0).Connected := cycle_arc_connected hL c hadj i0.1 (i1.1 - 1) (by omega) (by omega)
    have hA1conn : (G.induce A1).Connected := cycle_arc_connected hL c hadj i1.1 (i2.1 - 1) (by omega) (by omega)
    have hA2conn : (G.induce A2).Connected := by
      have : Nonempty A2 := ⟨⟨c i2, i2, Or.inl le_rfl, rfl⟩⟩
      have hhi : (G.induce {x : V | ∃ i : Fin L, i2.1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}).Connected :=
        cycle_arc_connected hL c hadj i2.1 (L - 1) (by omega) (by omega)
      have hlastA2 : c ⟨L - 1, by omega⟩ ∈ A2 :=
        ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩
      let embHi : (G.induce {x : V | ∃ i : Fin L, i2.1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}) →g (G.induce A2) :=
        ⟨fun t => ⟨t.1, by obtain ⟨j, hj1, _, hj⟩ := t.2; exact ⟨j, Or.inl hj1, hj⟩⟩, fun h => h⟩
      have hto_last : ∀ x : A2,
          (G.induce A2).Reachable x ⟨c ⟨L - 1, by omega⟩, hlastA2⟩ := by
        intro ⟨x, ix, hix, hcx⟩
        subst hcx
        rcases hix with hge | hlt
        · obtain ⟨p⟩ := hhi.preconnected ⟨c ix, ix, hge, by omega, rfl⟩
            ⟨c ⟨L - 1, by omega⟩, ⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
          exact ⟨p.map embHi⟩
        · have hlo : (G.induce {x : V | ∃ i : Fin L, 0 ≤ i.1 ∧ i.1 ≤ i0.1 - 1 ∧ c i = x}).Connected :=
            cycle_arc_connected hL c hadj 0 (i0.1 - 1) (by omega) (by omega)
          let embLo : (G.induce {x : V | ∃ i : Fin L, 0 ≤ i.1 ∧ i.1 ≤ i0.1 - 1 ∧ c i = x}) →g (G.induce A2) :=
            ⟨fun t => ⟨t.1, by obtain ⟨j, _, hj2, hj⟩ := t.2; exact ⟨j, Or.inr (by omega), hj⟩⟩, fun h => h⟩
          obtain ⟨p⟩ := hlo.preconnected ⟨c ix, ix, Nat.zero_le _, by omega, rfl⟩
            ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
          have r1 : (G.induce A2).Reachable ⟨c ix, ix, Or.inr hlt, rfl⟩
              ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩ :=
            ⟨p.map embLo⟩
          have hadjL0 : G.Adj (c ⟨0, by omega⟩) (c ⟨L - 1, by omega⟩) := by
            have := hadj ⟨L - 1, by omega⟩
            have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            simpa [hm] using this.symm
          exact r1.trans (SimpleGraph.Adj.reachable hadjL0)
      exact ⟨fun x y => (hto_last x).trans (hto_last y).symm⟩
    let br : Fin 4 → Set V := ![A0, A1, A2, D]
    refine ⟨br, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨c i0, i0, le_rfl, by omega, rfl⟩
      · exact ⟨c i1, i1, le_rfl, by omega, rfl⟩
      · exact ⟨c i2, i2, Or.inl le_rfl, rfl⟩
      · exact ⟨w, hwD⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        rw [Set.disjoint_left]
        intro x h1 h2
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); omega
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk2 with hk2 | hk2 <;> omega
      · obtain ⟨k1, _, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); omega
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk2 with hk2 | hk2 <;> omega
      · obtain ⟨k1, _, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k1, hk1, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk1 with hk1 | hk1 <;> omega
      · obtain ⟨k1, hk1, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk1 with hk1 | hk1 <;> omega
      · obtain ⟨k1, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k2, _, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
      · obtain ⟨k2, _, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
      · obtain ⟨k2, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
    · intro i
      fin_cases i
      · exact hA0conn
      · exact hA1conn
      · exact hA2conn
      · exact hDconn
    · intro i j hij
      have h01e : G.Adj (c ⟨i1.1 - 1, by omega⟩) (c i1) := by
        have := hadj ⟨i1.1 - 1, by omega⟩
        have hm : (i1.1 - 1 + 1) % L = i1.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i1.2]
        simpa [hm] using this
      have h12e : G.Adj (c ⟨i2.1 - 1, by omega⟩) (c i2) := by
        have := hadj ⟨i2.1 - 1, by omega⟩
        have hm : (i2.1 - 1 + 1) % L = i2.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i2.2]
        simpa [hm] using this
      have h20e : ∃ x ∈ A2, G.Adj x (c i0) := by
        by_cases h0 : i0.1 = 0
        · refine ⟨c ⟨L - 1, by omega⟩, ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩, ?_⟩
          have := hadj ⟨L - 1, by omega⟩
          have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have h0eq : (⟨0, by omega⟩ : Fin L) = i0 := Fin.ext h0.symm
          simpa [hm, h0eq] using this
        · refine ⟨c ⟨i0.1 - 1, by omega⟩, ⟨⟨i0.1 - 1, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩, ?_⟩
          have := hadj ⟨i0.1 - 1, by omega⟩
          have hm : (i0.1 - 1 + 1) % L = i0.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i0.2]
          simpa [hm] using this
      obtain ⟨x20, hx20, h20adj⟩ := h20e
      have hA0_i1 : c ⟨i1.1 - 1, by omega⟩ ∈ A0 :=
        ⟨⟨i1.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hA1_i2 : c ⟨i2.1 - 1, by omega⟩ ∈ A1 :=
        ⟨⟨i2.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨c ⟨i1.1 - 1, by omega⟩, hA0_i1, c i1, ⟨i1, le_rfl, by omega, rfl⟩, h01e⟩
      · exact ⟨c i0, ⟨i0, le_rfl, by omega, rfl⟩, x20, hx20, h20adj.symm⟩
      · exact ⟨c i0, ⟨i0, le_rfl, by omega, rfl⟩, d0, hd0D, hd0adj⟩
      · exact ⟨c i1, ⟨i1, le_rfl, by omega, rfl⟩, c ⟨i1.1 - 1, by omega⟩, hA0_i1, h01e.symm⟩
      · exact ⟨c ⟨i2.1 - 1, by omega⟩, hA1_i2, c i2, ⟨i2, Or.inl le_rfl, rfl⟩, h12e⟩
      · exact ⟨c i1, ⟨i1, le_rfl, by omega, rfl⟩, d1, hd1D, hd1adj⟩
      · exact ⟨x20, hx20, c i0, ⟨i0, le_rfl, by omega, rfl⟩, h20adj⟩
      · exact ⟨c i2, ⟨i2, Or.inl le_rfl, rfl⟩, c ⟨i2.1 - 1, by omega⟩, hA1_i2, h12e.symm⟩
      · exact ⟨c i2, ⟨i2, Or.inl le_rfl, rfl⟩, d2, hd2D, hd2adj⟩
      · exact ⟨d0, hd0D, c i0, ⟨i0, le_rfl, by omega, rfl⟩, hd0adj.symm⟩
      · exact ⟨d1, hd1D, c i1, ⟨i1, le_rfl, by omega, rfl⟩, hd1adj.symm⟩
      · exact ⟨d2, hd2D, c i2, ⟨i2, Or.inl le_rfl, rfl⟩, hd2adj.symm⟩

private theorem dirac_aux :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n → 3 ≤ n →
      ∀ G : SimpleGraph V, ¬ HasK4Minor G → ∀ x y : V, G.Adj x y →
        ∃ z : V, z ≠ x ∧ z ≠ y ∧ (G.neighborSet z).ncard ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ hVn hn3 G hK4 x y hxy
    by_cases hn4 : n = 3
    · have hpos : 0 < (Finset.univ \ ({x, y} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair (G.ne_of_adj hxy)]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzn := (Finset.mem_sdiff.mp hz).2
      have hzx : z ≠ x := fun h => hzn (by simp [h])
      have hzy : z ≠ y := fun h => hzn (by simp [h])
      refine ⟨z, hzx, hzy, ?_⟩
      have hsub : G.neighborSet z ⊆ ({x, y} : Set V) := by
        intro w hw
        have hwz : w ≠ z := (G.ne_of_adj hw).symm
        by_contra hnot
        have hwx : w ≠ x := fun h => hnot (Or.inl h)
        have hwy : w ≠ y := fun h => hnot (Or.inr h)
        have hsub3 : ({z, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hsub4 : ({w, z, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hc4 : ({w, z, x, y} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hwz, hwx, hwy]),
              Finset.card_insert_of_notMem (by simp [hzx, hzy]),
              Finset.card_pair (G.ne_of_adj hxy)]
        have := Finset.card_le_card hsub4
        rw [Finset.card_univ, hc4] at this; omega
      calc (G.neighborSet z).ncard ≤ (({x, y} : Finset V) : Set V).ncard := by
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              intro w hw; simpa using hsub hw
        _ = ({x, y} : Finset V).card := Set.ncard_coe_finset _
        _ ≤ 2 := Finset.card_le_two
    · have hn4' : 4 ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases h2 : ∀ c : V, (G.induce {u : V | u ≠ c}).Connected
        · by_cases h3 : ∀ a b : V, (G.induce {u : V | u ≠ a ∧ u ≠ b}).Connected
          · exact absurd (hasK4Minor_of_three_connected G (by omega) h3) hK4
          · push Not at h3
            obtain ⟨u, v, huv_disc⟩ := h3
            have huv : u ≠ v := by
              rintro rfl
              apply huv_disc
              have hset : ({t : V | t ≠ u ∧ t ≠ u} : Set V) = {t : V | t ≠ u} := by ext t; simp
              rw [hset]; exact h2 u
            let R : Set V := {t : V | t ≠ u ∧ t ≠ v}
            have hR_exists : ∃ D : Finset V, D.Nonempty ∧ (∀ t ∈ D, t ≠ u ∧ t ≠ v) ∧
                (∀ t ∈ D, t ≠ x ∧ t ≠ y) ∧
                (G.induce (D : Set V)).Connected ∧
                (∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = u ∨ b = v) ∧
                ∃ C : Finset V, C.Nonempty ∧ Disjoint D C ∧ (∀ t ∈ C, t ≠ u ∧ t ≠ v) ∧
                  (G.induce (C : Set V)).Connected ∧
                  (∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C ∨ b = u ∨ b = v) := by
              have hRne : Nonempty R := by
                have hpos : 0 < (Finset.univ \ ({u, v} : Finset V)).card := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]; omega
                obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
                have htn := (Finset.mem_sdiff.mp ht).2
                exact ⟨⟨t, fun h => htn (by simp [h]), fun h => htn (by simp [h])⟩⟩
              have hex_pair : ∃ p q : R, ¬ (G.induce R).Reachable p q := by
                by_contra hall; push Not at hall; exact huv_disc ⟨hall⟩
              obtain ⟨p₀, q₀, hpq⟩ := hex_pair
              have hcomp_props : ∀ r : R,
                  let K : Finset V := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r ⟨t, ht⟩
                  K.Nonempty ∧ (∀ t ∈ K, t ≠ u ∧ t ≠ v) ∧ (G.induce (K : Set V)).Connected ∧
                  (∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K ∨ b = u ∨ b = v) := by
                intro r K
                have hrK : r.1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2, SimpleGraph.Reachable.refl r⟩
                refine ⟨⟨r.1, hrK⟩, fun t ht => (Finset.mem_filter.mp ht).2.1, ?_, ?_⟩
                · have : Nonempty (K : Set V) := ⟨⟨r.1, hrK⟩⟩
                  have hto : ∀ t : (K : Set V), (G.induce (K : Set V)).Reachable ⟨r.1, hrK⟩ t := by
                    intro ⟨t, ht⟩
                    obtain ⟨htR, ⟨w⟩⟩ := (Finset.mem_filter.mp ht).2
                    have hlift : ∀ {a b : R} (q : (G.induce R).Walk a b)
                        (hra : (G.induce R).Reachable r a),
                        (G.induce (K : Set V)).Reachable
                          ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hra⟩⟩
                          ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, hra.trans ⟨q⟩⟩⟩ := by
                      intro a b q
                      induction q with
                      | nil => intro _; exact SimpleGraph.Reachable.refl _
                      | @cons a m b ham q ih =>
                          intro hra
                          have hadj' : (G.induce (K : Set V)).Adj
                              ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hra⟩⟩
                              ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2,
                                hra.trans (SimpleGraph.Adj.reachable ham)⟩⟩ := ham
                          exact (SimpleGraph.Adj.reachable hadj').trans
                            (ih (hra.trans (SimpleGraph.Adj.reachable ham)))
                    exact hlift w (SimpleGraph.Reachable.refl r)
                  exact ⟨fun a b => (hto a).symm.trans (hto b)⟩
                · intro a ha b hab
                  by_cases hbu : b = u
                  · exact Or.inr (Or.inl hbu)
                  · by_cases hbv : b = v
                    · exact Or.inr (Or.inr hbv)
                    · left
                      obtain ⟨haR, haReach⟩ := (Finset.mem_filter.mp ha).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbu, hbv⟩,
                        haReach.trans (SimpleGraph.Adj.reachable hab)⟩
              -- pick C containing {x, y} \ {u, v} if nonempty, else p₀'s component
              by_cases hxR : x ∈ R
              · let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable ⟨x, hxR⟩ ⟨t, ht⟩
                have hC := hcomp_props ⟨x, hxR⟩
                have hq : ∃ q : R, ¬ (G.induce R).Reachable ⟨x, hxR⟩ q := by
                  by_cases h1 : (G.induce R).Reachable ⟨x, hxR⟩ p₀
                  · exact ⟨q₀, fun h2 => hpq (h1.symm.trans h2)⟩
                  · exact ⟨p₀, h1⟩
                obtain ⟨q, hqnot⟩ := hq
                let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q ⟨t, ht⟩
                have hD := hcomp_props q
                refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                · intro t ht
                  obtain ⟨htR, htReach⟩ := (Finset.mem_filter.mp ht).2
                  refine ⟨fun htx => ?_, fun hty => ?_⟩
                  · subst htx; exact hqnot htReach.symm
                  · subst hty
                    exact hqnot ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxR⟩ ⟨t, htR⟩ from hxy)).trans htReach.symm)
                · rw [Finset.disjoint_left]; intro t htD htC
                  obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                  obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                  exact hqnot (h2.trans h1.symm)
              · by_cases hyR : y ∈ R
                · let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable ⟨y, hyR⟩ ⟨t, ht⟩
                  have hC := hcomp_props ⟨y, hyR⟩
                  have hq : ∃ q : R, ¬ (G.induce R).Reachable ⟨y, hyR⟩ q := by
                    by_cases h1 : (G.induce R).Reachable ⟨y, hyR⟩ p₀
                    · exact ⟨q₀, fun h2 => hpq (h1.symm.trans h2)⟩
                    · exact ⟨p₀, h1⟩
                  obtain ⟨q, hqnot⟩ := hq
                  let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q ⟨t, ht⟩
                  have hD := hcomp_props q
                  refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                  · intro t ht
                    obtain ⟨htR, htReach⟩ := (Finset.mem_filter.mp ht).2
                    refine ⟨fun htx => hxR (htx ▸ htR), fun hty => ?_⟩
                    subst hty; exact hqnot htReach.symm
                  · rw [Finset.disjoint_left]; intro t htD htC
                    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                    exact hqnot (h2.trans h1.symm)
                · let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable p₀ ⟨t, ht⟩
                  let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q₀ ⟨t, ht⟩
                  have hD := hcomp_props p₀; have hC := hcomp_props q₀
                  refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                  · intro t ht
                    have htR := (Finset.mem_filter.mp ht).2.1
                    exact ⟨fun htx => hxR (htx ▸ htR), fun hty => hyR (hty ▸ htR)⟩
                  · rw [Finset.disjoint_left]; intro t htD htC
                    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                    exact hpq (h1.trans h2.symm)
            obtain ⟨D, hDne, hDuv, hDxy, _, hDclosed, C, hCne, hDC, hCuv, hCconn, hCclosed⟩ := hR_exists
            have hu_nb_C : ∃ c₁ ∈ C, G.Adj u c₁ := by
              obtain ⟨c₀, hc₀⟩ := hCne
              obtain ⟨p⟩ := (h2 v).preconnected ⟨u, huv⟩ ⟨c₀, (hCuv c₀ hc₀).2⟩
              let SC : Set {t : V | t ≠ v} := {t | t.1 ∈ C}
              have hunot : (⟨u, huv⟩ : {t : V | t ≠ v}) ∉ SC := fun h => (hCuv u h).1 rfl
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SC p.reverse hc₀ hunot
              rcases hCclosed s.1 hs t.1 hst with h1 | h2' | h3'
              · exact absurd h1 ht
              · exact ⟨s.1, hs, h2' ▸ hst.symm⟩
              · exact absurd h3' t.2
            have hv_nb_C : ∃ c₂ ∈ C, G.Adj v c₂ := by
              obtain ⟨c₀, hc₀⟩ := hCne
              obtain ⟨p⟩ := (h2 u).preconnected ⟨v, huv.symm⟩ ⟨c₀, (hCuv c₀ hc₀).1⟩
              let SC : Set {t : V | t ≠ u} := {t | t.1 ∈ C}
              have hvnot : (⟨v, huv.symm⟩ : {t : V | t ≠ u}) ∉ SC := fun h => (hCuv v h).2 rfl
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SC p.reverse hc₀ hvnot
              rcases hCclosed s.1 hs t.1 hst with h1 | h2' | h3'
              · exact absurd h1 ht
              · exact absurd h2' t.2
              · exact ⟨s.1, hs, h3' ▸ hst.symm⟩
            obtain ⟨c₁, hc₁, huc₁⟩ := hu_nb_C
            obtain ⟨c₂, hc₂, hvc₂⟩ := hv_nb_C
            let U : Finset V := insert u (insert v D)
            have huU : u ∈ U := Finset.mem_insert_self _ _
            have hvU : v ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hUCdisj : Disjoint (U : Set V) (C : Set V) := by
              rw [Set.disjoint_left]
              intro t htU htC
              have htU' : t ∈ U := htU
              simp only [U, Finset.mem_insert] at htU'
              rcases htU' with rfl | rfl | htD
              · exact (hCuv t htC).1 rfl
              · exact (hCuv t htC).2 rfl
              · exact Finset.disjoint_left.mp hDC htD htC
            have hUcard_ge : 3 ≤ U.card := by
              obtain ⟨d₀, hd₀⟩ := hDne
              have huD : u ∉ D := fun h => (hDuv u h).1 rfl
              have hvD : v ∉ D := fun h => (hDuv v h).2 rfl
              have hu_ins : u ∉ insert v D := fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2'
                · exact huv h1
                · exact huD h2'
              rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvD]
              have hposD : 0 < D.card := Finset.card_pos.mpr ⟨d₀, hd₀⟩
              omega
            have hUcard_lt : U.card < n := by
              obtain ⟨c₀, hc₀⟩ := hCne
              have hc₀notU : c₀ ∉ U := fun h => Set.disjoint_left.mp hUCdisj h hc₀
              have hsub : insert c₀ U ⊆ Finset.univ := Finset.subset_univ _
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hc₀notU, Finset.card_univ, hVn] at hc
              omega
            let G' : SimpleGraph (U : Set V) := {
              Adj := fun a b => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
              symm := ⟨fun (a b : (U : Set V)) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
                rcases h with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · exact Or.inl h.symm
                · exact Or.inr (Or.inr ⟨h2', h1⟩)
                · exact Or.inr (Or.inl ⟨h2', h1⟩)⟩
              loopless := ⟨fun (a : (U : Set V)) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
                rcases h with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · exact G.loopless.irrefl a.1 h
                · exact huv (h1.symm.trans h2')
                · exact huv (h2'.symm.trans h1)⟩ }
            have hK4' : ¬ HasK4Minor G' := fun h => hK4
              (hasK4Minor_of_add_edge_via_comp (U : Set V) u v huU hvU huv (C : Set V) hUCdisj hCconn c₁ c₂ hc₁ hc₂ huc₁ hvc₂ h)
            have hcardU : Fintype.card (U : Set V) = U.card := by simp
            obtain ⟨z, hzu, hzv, hzdeg⟩ := ih U.card hUcard_lt (U : Set V) hcardU hUcard_ge G' hK4'
              ⟨u, huU⟩ ⟨v, hvU⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have hzD : z.1 ∈ D := by
              have hzU : z.1 ∈ U := z.2
              simp only [U, Finset.mem_insert] at hzU
              rcases hzU with h1 | h2' | h3'
              · exact absurd (Subtype.ext h1) hzu
              · exact absurd (Subtype.ext h2') hzv
              · exact h3'
            refine ⟨z.1, (hDxy z.1 hzD).1, (hDxy z.1 hzD).2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' G'.neighborSet z := by
              intro b hzb
              have hbU : b ∈ U := by
                rcases hDclosed z.1 hzD b hzb with h1 | rfl | rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)
                · exact huU
                · exact hvU
              exact ⟨⟨b, hbU⟩, Or.inl hzb, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' G'.neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = (G'.neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
        · push Not at h2
          obtain ⟨c, hc_disc⟩ := h2
          let R : Set V := {t : V | t ≠ c}
          have hex_D : ∃ D : Finset V, D.Nonempty ∧ (∀ t ∈ D, t ≠ c ∧ t ≠ x ∧ t ≠ y) ∧
              (∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = c) ∧ D.card + 1 < n := by
            have hcomp : ∀ r : R,
                let K : Finset V := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r ⟨t, ht⟩
                K.Nonempty ∧ (∀ t ∈ K, t ≠ c) ∧ (∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K ∨ b = c) := by
              intro r K
              refine ⟨⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2, SimpleGraph.Reachable.refl r⟩⟩,
                fun t ht => (Finset.mem_filter.mp ht).2.1, fun a ha b hab => ?_⟩
              by_cases hbc : b = c
              · exact Or.inr hbc
              · left; obtain ⟨_, hr⟩ := (Finset.mem_filter.mp ha).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hr.trans (SimpleGraph.Adj.reachable hab)⟩
            have hex_pq : ∃ p q : R, ¬ (G.induce R).Reachable p q := by
              by_contra hall; push Not at hall
              have : Nonempty R := by
                have hpos : 0 < (Finset.univ.erase c).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
                obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos; exact ⟨⟨t, (Finset.mem_erase.mp ht).1⟩⟩
              exact hc_disc ⟨hall⟩
            obtain ⟨p₀, q₀, hpq⟩ := hex_pq
            have hpick : ∃ r₀ : R, (∀ hx : x ≠ c, ¬ (G.induce R).Reachable r₀ ⟨x, hx⟩) ∧
                (∀ hy : y ≠ c, ¬ (G.induce R).Reachable r₀ ⟨y, hy⟩) ∧
                ∃ s₀ : R, ¬ (G.induce R).Reachable r₀ s₀ := by
              by_cases hxc : x = c
              · by_cases hyc : y = c
                · exact absurd (hxc.trans hyc.symm) (G.ne_of_adj hxy)
                · by_cases h1 : (G.induce R).Reachable ⟨y, hyc⟩ p₀
                  · exact ⟨q₀, fun h => absurd hxc h, fun _ h2 => hpq (h1.symm.trans h2.symm), ⟨y, hyc⟩, fun h2 => hpq (h1.symm.trans h2.symm)⟩
                  · exact ⟨p₀, fun h => absurd hxc h, fun _ h2 => h1 h2.symm, ⟨y, hyc⟩, fun h2 => h1 h2.symm⟩
              · by_cases h1 : (G.induce R).Reachable ⟨x, hxc⟩ p₀
                · refine ⟨q₀, fun _ h2 => hpq (h1.symm.trans h2.symm), fun hyc h2 => ?_, ⟨x, hxc⟩, fun h2 => hpq (h1.symm.trans h2.symm)⟩
                  exact hpq (h1.symm.trans ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy)).trans h2.symm))
                · refine ⟨p₀, fun _ h2 => h1 h2.symm, fun hyc h2 => ?_, ⟨x, hxc⟩, fun h2 => h1 h2.symm⟩
                  exact h1 ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy)).trans h2.symm)
            obtain ⟨r₀, hrx, hry, s₀, hrs⟩ := hpick
            let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r₀ ⟨t, ht⟩
            have hD := hcomp r₀
            refine ⟨D, hD.1, ?_, hD.2.2, ?_⟩
            · intro t ht
              obtain ⟨htc, htr⟩ := (Finset.mem_filter.mp ht).2
              refine ⟨htc, fun htx => ?_, fun hty => ?_⟩
              · subst htx; exact hrx htc htr
              · subst hty; exact hry htc htr
            · have hsnot : s₀.1 ∉ D := fun h => hrs (Finset.mem_filter.mp h).2.2
              have hcnot : c ∉ D := fun h => hD.2.1 c h rfl
              have hsne : s₀.1 ≠ c := s₀.2
              have hsub : insert s₀.1 (insert c D) ⊆ Finset.univ := Finset.subset_univ _
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hsne, hsnot]),
                  Finset.card_insert_of_notMem hcnot, Finset.card_univ, hVn] at hc
              omega
          obtain ⟨D, hDne, hDcxy, hDclosed, hDlt⟩ := hex_D
          by_cases hD1 : D.card = 1
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hD1
            have hzD : z ∈ D := hz ▸ Finset.mem_singleton_self z
            refine ⟨z, (hDcxy z hzD).2.1, (hDcxy z hzD).2.2, ?_⟩
            have hsub : G.neighborSet z ⊆ {c} := by
              intro b hzb
              rcases hDclosed z hzD b hzb with hbD | hbc
              · rw [hz, Finset.mem_singleton] at hbD
                exact absurd hbD.symm (G.ne_of_adj hzb)
              · exact Set.mem_singleton_iff.mpr hbc
            calc (G.neighborSet z).ncard ≤ ({c} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = 1 := Set.ncard_singleton c
              _ ≤ 2 := by omega
          · have hD2 : 2 ≤ D.card := by have := hDne.card_pos; omega
            let U : Finset V := insert c D
            have hcnotD : c ∉ D := fun h => (hDcxy c h).1 rfl
            have hUcard : U.card = D.card + 1 := Finset.card_insert_of_notMem hcnotD
            obtain ⟨d₀, hd₀⟩ := hDne
            have hex_cd : ∃ d ∈ D, G.Adj c d := by
              obtain ⟨p⟩ := hconn.preconnected c d₀
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set (D : Set V) p.reverse hd₀ hcnotD
              rcases hDclosed s hs t hst with h1 | rfl
              · exact absurd h1 ht
              · exact ⟨s, hs, hst.symm⟩
            obtain ⟨d, hdD, hcd⟩ := hex_cd
            have hK4U : ¬ HasK4Minor (G.induce (U : Set V)) := fun h => hK4 (hasK4Minor_of_induce h)
            obtain ⟨z, hzc, _, hzdeg⟩ := ih U.card (by omega) (U : Set V) (by simp) (by omega)
              (G.induce (U : Set V)) hK4U ⟨c, Finset.mem_insert_self _ _⟩
              ⟨d, Finset.mem_insert_of_mem hdD⟩ hcd
            have hzD : z.1 ∈ D := by
              rcases Finset.mem_insert.mp z.2 with h1 | h2'
              · exact absurd (Subtype.ext h1) hzc
              · exact h2'
            refine ⟨z.1, (hDcxy z.1 hzD).2.1, (hDcxy z.1 hzD).2.2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' (G.induce (U : Set V)).neighborSet z := by
              intro b hzb
              have hbU : b ∈ U := by
                rcases hDclosed z.1 hzD b hzb with h1 | rfl
                · exact Finset.mem_insert_of_mem h1
                · exact Finset.mem_insert_self _ _
              exact ⟨⟨b, hbU⟩, hzb, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' (G.induce (U : Set V)).neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = ((G.induce (U : Set V)).neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
      · -- G is disconnected
        let Cx := Finset.univ.filter fun t : V => G.Reachable x t
        have hex_w : ∃ w : V, w ∉ Cx := by
          by_contra hall; push Not at hall
          have : Nonempty V := ⟨x⟩
          apply hconn
          refine ⟨fun a b => ?_⟩
          have ha : G.Reachable x a := (Finset.mem_filter.mp (hall a)).2
          have hb : G.Reachable x b := (Finset.mem_filter.mp (hall b)).2
          exact ha.symm.trans hb
        obtain ⟨w, hw⟩ := hex_w
        let D := Finset.univ.filter fun t : V => G.Reachable w t
        have hwD : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl w⟩
        have hDxy : ∀ t ∈ D, t ≠ x ∧ t ≠ y := by
          intro t ht
          have hwt : G.Reachable w t := (Finset.mem_filter.mp ht).2
          refine ⟨fun htx => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx ▸ hwt.symm⟩),
            fun hty => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.Adj.reachable hxy).trans (hty ▸ hwt.symm)⟩)⟩
        have hDclosed : ∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D := fun a ha b hab =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hab.reachable⟩
        by_cases hD2 : D.card ≤ 2
        · refine ⟨w, (hDxy w hwD).1, (hDxy w hwD).2, ?_⟩
          have hsub : G.neighborSet w ⊆ (D : Set V) := fun b hb => hDclosed w hwD b hb
          calc (G.neighborSet w).ncard ≤ (D : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = D.card := Set.ncard_coe_finset D
            _ ≤ 2 := hD2
        · have hD3 : 3 ≤ D.card := by omega
          have hDlt : D.card < n := by
            have hxnotD : x ∉ D := fun h => (hDxy x h).1 rfl
            have hsub : insert x D ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hxnotD, Finset.card_univ, hVn] at hc; omega
          by_cases hE : ∃ a ∈ D, ∃ b ∈ D, G.Adj a b
          · obtain ⟨a, haD, b, hbD, hab⟩ := hE
            have hK4D : ¬ HasK4Minor (G.induce (D : Set V)) := fun h => hK4 (hasK4Minor_of_induce h)
            obtain ⟨z, _, _, hzdeg⟩ := ih D.card hDlt (D : Set V) (by simp) hD3
              (G.induce (D : Set V)) hK4D ⟨a, haD⟩ ⟨b, hbD⟩ hab
            refine ⟨z.1, (hDxy z.1 z.2).1, (hDxy z.1 z.2).2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' (G.induce (D : Set V)).neighborSet z :=
              fun u hu => ⟨⟨u, hDclosed z.1 z.2 u hu⟩, hu, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' (G.induce (D : Set V)).neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = ((G.induce (D : Set V)).neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
          · push Not at hE
            refine ⟨w, (hDxy w hwD).1, (hDxy w hwD).2, ?_⟩
            have hemp : G.neighborSet w = ∅ := by
              ext b; simp only [Set.mem_empty_iff_false, iff_false]
              intro hwb; exact hE w hwD b (hDclosed w hwD b hwb) hwb
            simp [hemp]

private theorem dirac_min_deg_le_two {V : Type} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (hK4 : ¬ HasK4Minor G) :
    ∃ v : V, (G.neighborSet v).ncard ≤ 2 := by
  by_cases hE : ∃ x y : V, G.Adj x y
  · obtain ⟨x, y, hxy⟩ := hE
    obtain ⟨z, _, _, hz⟩ := dirac_aux (Fintype.card V) V rfl hV G hK4 x y hxy
    exact ⟨z, hz⟩
  · push Not at hE
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    refine ⟨v, ?_⟩
    have hemp : G.neighborSet v = ∅ := by ext b; simp [SimpleGraph.mem_neighborSet, hE v b]
    simp [hemp]


private theorem walks_of_sameDeck {V : Type} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    ∀ k : ℕ, k < Fintype.card V → ∀ v : V,
      (∑ u : V, (G.adjMatrix ℚ ^ k) v u) = ∑ u : V, (H.adjMatrix ℚ ^ k) (σ v) u := by
  have hA0 : G.adjMatrix ℚ + Matrix.of (fun _ _ : V => (0 : ℚ)) = G.adjMatrix ℚ := by
    ext i j; simp
  have hB0 : H.adjMatrix ℚ + Matrix.of (fun _ _ : V => (0 : ℚ)) = H.adjMatrix ℚ := by
    ext i j; simp
  have hc0 : ∀ v : V, ∀ k : ℕ,
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single v v (1 : ℚ)) * G.adjMatrix ℚ) ^ k) =
      Matrix.trace ((((1 : Matrix V V ℚ) - Matrix.single (σ v) (σ v) (1 : ℚ)) * H.adjMatrix ℚ) ^ k) := by
    intro v k
    have h := card_trace_eq G H σ hσ 0 v k
    simpa only [hA0, hB0] using h
  have hc1 := card_trace_eq G H σ hσ 1
  exact theory_walks_full (G.adjMatrix ℚ) (H.adjMatrix ℚ) σ
    (SimpleGraph.isSymm_adjMatrix G) (SimpleGraph.isSymm_adjMatrix H) hV hc0 hc1

private theorem not_regular_of_no_deg_forced {V : Type} [Fintype V] (hV : 5 ≤ Fintype.card V)
    (G H : SimpleGraph V)
    (hdf : ¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) :
    ¬ ∃ r : ℕ, (∀ x : V, (G.neighborSet x).ncard = r) ∧
      (∀ x : V, (H.neighborSet x).ncard = r) := by
  rintro ⟨r, hGr, _⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  exact hdf ⟨v₀, fun u _ w _ _ => by rw [hGr w, hGr u]; omega⟩

/-- Branch 1 (trees): connected acyclic graphs on at least five vertices with no degree-forced
vertex and a walk-profile collision through all `k + 1 < |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      G.IsAcyclic → Nonempty (G ≃g H)

/-- Branch 2 (cyclic with a leaf): connected non-acyclic `K_4`-minor-free graphs on at least
five vertices with minimum degree `1`, no degree-forced vertex, and a walk-profile collision. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      ¬ G.IsAcyclic → (∃ v : V, (G.neighborSet v).ncard = 1) → Nonempty (G ≃g H)

/-- Branch 3 (separable with minimum degree `2`): connected `K_4`-minor-free graphs on at least
five vertices with minimum degree `2`, a cut-vertex, no degree-forced vertex, and a
walk-profile collision. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 2) →
      (∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected) → Nonempty (G ≃g H)

/-- Branch 4 (2-connected core): 2-connected `K_4`-minor-free graphs on at least five vertices
with minimum degree `2`, no degree-forced vertex, and a walk-profile collision through all
`k + 1 < |V|`. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) →
      (∀ [DecidableEq V] [DecidableRel G.Adj],
        ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
          (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
          ∀ k : ℕ, k + 1 < Fintype.card V →
            (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
            ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 2) →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) → Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_23945_R1.H2 := by
  intro h1 h2 h3 h4 V _ hV G H _hnonreg hK4G hK4H hD
  by_cases hGc : G.Connected
  · have hHc : H.Connected := (connected_iff_of_sameDeck hV G H hD).mp hGc
    obtain ⟨σ, hσ⟩ := hD
    have hD' : SameDeck G H := ⟨σ, hσ⟩
    have hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
      classical
      have hw := walks_of_sameDeck hV G H σ hσ
      exact deg_eq_of_walk1 G H σ (hw 1 (by omega))
    by_cases hdf : ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
        (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard
    · exact theory_degree_forced_iso G H σ hσ hdeg hdf
    · by_cases hsmall : Fintype.card V ≤ 4
      · exact small_order_iso hV hsmall G H hGc hHc σ hdeg hdf
      · have hV5 : 5 ≤ Fintype.card V := by omega
        by_cases hwc : ∀ [DecidableEq V] [DecidableRel G.Adj],
            ∃ v : V, ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
              (∀ u ∈ S, G.Adj v u) ∧ (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) ∧
              ∀ k : ℕ, k + 1 < Fintype.card V →
                (∑ u ∈ S, ∑ x : V, (G.adjMatrix ℚ ^ k) u x) =
                ∑ u ∈ T, ∑ x : V, (G.adjMatrix ℚ ^ k) u x
        · by_cases hacyc : G.IsAcyclic
          · exact h1 V hV5 G H hK4G hK4H hD' hGc hHc hdf hwc hacyc
          · by_cases hleaf : ∃ v : V, (G.neighborSet v).ncard = 1
            · exact h2 V hV5 G H hK4G hK4H hD' hGc hHc hdf hwc hacyc hleaf
            · have hpos_deg : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := by
                classical
                intro v
                have hpos : 0 < (Finset.univ.erase v).card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
                obtain ⟨p⟩ := hGc.preconnected v w
                cases p with
                | nil => exact absurd rfl (Finset.mem_erase.mp hw).1.symm
                | @cons _ u _ hvu _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hvu⟩
              have hge2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard := by
                intro v
                have h1' := hpos_deg v
                have hne1 : (G.neighborSet v).ncard ≠ 1 := fun h => hleaf ⟨v, h⟩
                omega
              obtain ⟨v2, hv2le⟩ := dirac_min_deg_le_two hV G hK4G
              have hex2 : ∃ v : V, (G.neighborSet v).ncard = 2 := ⟨v2, le_antisymm hv2le (hge2 v2)⟩
              by_cases hcut : ∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected
              · exact h3 V hV5 G H hK4G hK4H hD' hGc hHc hdf hwc hge2 hex2 hcut
              · push Not at hcut
                exact h4 V hV5 G H hK4G hK4H hD' hGc hHc hdf hwc hge2 hex2 hcut
        · simp only [not_forall] at hwc
          obtain ⟨instEq, instAdj, hno⟩ := hwc
          let : DecidableEq V := instEq
          let : DecidableRel G.Adj := instAdj
          let : DecidableRel H.Adj := Classical.decRel H.Adj
          have hw := walks_of_sameDeck hV G H σ hσ
          exact walk_collision_or_iso G H σ (Fintype.card V) (by omega) hw hno
  · exact disconnected_iso_of_sameDeck hV G H hD hGc

theorem exact_equivalence : (H1 ∧ H2 ∧ H3 ∧ H4) ↔ OMA.R_mse_23945_R1.H2 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact main h1 h2 h3 h4
  · intro hbase
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V _ hV G H hK4G hK4H hD _ _ hdf _ _
      exact hbase V (by omega) G H (not_regular_of_no_deg_forced hV G H hdf) hK4G hK4H hD
    · intro V _ hV G H hK4G hK4H hD _ _ hdf _ _ _
      exact hbase V (by omega) G H (not_regular_of_no_deg_forced hV G H hdf) hK4G hK4H hD
    · intro V _ hV G H hK4G hK4H hD _ _ hdf _ _ _ _
      exact hbase V (by omega) G H (not_regular_of_no_deg_forced hV G H hdf) hK4G hK4H hD
    · intro V _ hV G H hK4G hK4H hD _ _ hdf _ _ _ _
      exact hbase V (by omega) G H (not_regular_of_no_deg_forced hV G H hdf) hK4G hK4H hD

end OMA.R_mse_23945_R1_H2_R1
