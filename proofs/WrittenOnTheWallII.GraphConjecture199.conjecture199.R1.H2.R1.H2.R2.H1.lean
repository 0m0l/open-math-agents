import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2
import Mathlib

/- ===== OursBJBase ===== -/
/-!
# BJ 형식화 기반: 최장 순환 표현과 재배선 (OMA.BondyK 재사용)

아래 보조정리는 형제 증명에서 바꾸지 않고 필요한 것만 복사했다(각 선언 위 `-- Source` 줄).
-/

namespace OMA.BondyK
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {c : ℕ} {f : ℕ → V} {H : Finset V} {X : List V} [DecidableRel G.Adj]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def CL (G : SimpleGraph V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma walk_of_chain : ∀ (l : List V) (x : V), (x :: l).IsChain G.Adj →
    ∃ y, ∃ p : G.Walk x y, p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, Walk.nil, rfl, rfl⟩
  | z :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hl⟩ := walk_of_chain l z h.2
    exact ⟨y, Walk.cons h.1 p, by simp [hp], by simpa using hl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma start_edge {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(u, w) ∈ p.edges) :
    w = p.getVert 1 := by
  cases p with
  | nil => simp at h
  | @cons _ x _ hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.cons_isPath_iff] at hp
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · simp [h2]
      · exact absurd h1 (G.ne_of_adj hadj)
    · exact absurd (q.fst_mem_support_of_mem_edges h) hp.2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma cycle_of_CL (l : List V) (hnd : l.Nodup) (hc : CL G l) (h3 : 3 ≤ l.length) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = l.length := by
  obtain _ | ⟨x, t⟩ := l
  · simp at h3
  obtain ⟨y, p, hp, hl⟩ := walk_of_chain t x hc.1
  have hyx : G.Adj y x := hc.2 y hl x rfl
  have hpath : p.IsPath := Walk.IsPath.mk' (by rw [hp]; exact hnd)
  have hlen : p.length + 1 = (x :: t).length := by
    rw [← hp, Walk.length_support]
  refine ⟨y, Walk.cons hyx p, ?_, by simp [hlen]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, fun he => ?_⟩
  rw [Sym2.eq_swap] at he
  have h1 := start_edge p hpath he
  have hy : p.getVert p.length = y := p.getVert_length
  have := hpath.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy, ← h1])
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma cycle_length_le {a : V} (w : G.Walk a a) (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have h1 := hw.support_nodup
  have h2 : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; simp
  rw [← h2]
  exact h1.length_le_card
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma le_circumference [DecidableRel G.Adj] {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    w.length ≤ G.circumference := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro m ⟨b, w', hw', rfl⟩; exact cycle_length_le w' hw'⟩
  · exact ⟨a, w, hw, rfl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
structure Cy (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) : Prop where
  three : 3 ≤ c
  per : ∀ t, f (t + c) = f t
  adj : ∀ t, G.Adj (f t) (f (t + 1))
  inj : ∀ i j, i < c → j < c → f i = f j → i = j
  long : ∀ l : List V, l.Nodup → CL G l → l.length ≤ c
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.mod (hD : Cy G c f) (t : ℕ) : f t = f (t % c) := by
  conv_lhs => rw [← Nat.mod_add_div t c]
  induction t / c with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hD.per, ih]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.per' (hD : Cy G c f) (t k : ℕ) : f (t + c * k) = f t := by
  rw [hD.mod, Nat.add_mul_mod_self_left, ← hD.mod]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.eq_iff (hD : Cy G c f) (i j : ℕ) : f i = f j ↔ i % c = j % c := by
  have hc : 0 < c := by have := hD.three; omega
  constructor
  · intro h
    rw [hD.mod i, hD.mod j] at h
    exact hD.inj _ _ (Nat.mod_lt _ hc) (Nat.mod_lt _ hc) h
  · intro h
    rw [hD.mod i, hD.mod j, h]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.ne_of_window (hD : Cy G c f) {b i j : ℕ} (hi1 : b ≤ i) (hi2 : i < b + c) (hj1 : b ≤ j)
    (hj2 : j < b + c) (hij : i ≠ j) : f i ≠ f j := by
  intro h
  rw [hD.eq_iff] at h
  have hc : 0 < c := by have := hD.three; omega
  rcases Nat.lt_or_ge i j with hl | hl
  · have : (j - i) % c = 0 := by
      have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
      exact this
    have h1 : 0 < j - i := by omega
    have h2 : j - i < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega
  · have : (i - j) % c = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h1 : 0 < i - j := by omega
    have h2 : i - j < c := by omega
    rw [Nat.mod_eq_of_lt h2] at this
    omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def up (f : ℕ → V) (s k : ℕ) : List V := (List.range' s k).map f
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def dn (f : ℕ → V) (s k : ℕ) : List V := ((List.range' s k).map f).reverse
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma chain_up (hD : Cy G c f) (s k : ℕ) : (up f s k).IsChain G.Adj := by
  induction k generalizing s with
  | zero => simp [up]
  | succ k ih =>
    cases k with
    | zero => simp [up]
    | succ k =>
      have := ih (s + 1)
      simp only [up, List.range'_succ, List.map_cons] at this ⊢
      exact List.IsChain.cons_cons (hD.adj s) this
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma chain_dn (hD : Cy G c f) (s k : ℕ) : (dn f s k).IsChain G.Adj := by
  unfold dn
  rw [List.isChain_reverse]
  exact (chain_up hD s k).imp (fun _ _ h => h.symm)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma up_head (s k : ℕ) : (up f s (k + 1)).head? = some (f s) := by
  simp [up, List.range'_succ]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma up_last (s k : ℕ) : (up f s (k + 1)).getLast? = some (f (s + k)) := by
  simp [up, List.getLast?_map, List.getLast?_range']
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma dn_head (s k : ℕ) : (dn f s (k + 1)).head? = some (f (s + k)) := by
  simp [dn, List.head?_reverse, List.getLast?_map, List.getLast?_range']
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma dn_last (s k : ℕ) : (dn f s (k + 1)).getLast? = some (f s) := by
  simp [dn, List.getLast?_reverse, List.range'_succ]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma nodup_map_window (hD : Cy G c f) (I : List ℕ) (b : ℕ) (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c)
    (hnd : I.Nodup) : (I.map f).Nodup := by
  rw [List.nodup_map_iff_inj_on hnd]
  intro i hi j hj hij
  by_contra hne
  exact hD.ne_of_window (hI i hi).1 (hI i hi).2 (hI j hj).1 (hI j hj).2 hne hij
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma reroute (hD : Cy G c f) (l O : List V) (I : List ℕ) (b : ℕ) (hperm : l.Perm (O ++ I.map f))
    (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : ∀ i ∈ I, b ≤ i ∧ i < b + c) (hInd : I.Nodup) : O.length + I.length ≤ c := by
  have hnd : l.Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hO, nodup_map_window hD I b hI hInd, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact hOff x hx i hxy.symm
  have := hD.long l hnd hcl
  rw [hperm.length_eq, List.length_append, List.length_map] at this
  exact this
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
structure OffL (G : SimpleGraph V) (f : ℕ → V) (X : List V) : Prop where
  ne : X ≠ []
  nd : X.Nodup
  ch : X.IsChain G.Adj
  off : ∀ x ∈ X, ∀ t, f t ≠ x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma R1 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j))) :
    X.length + 1 ≤ j := by
  obtain ⟨k, hk⟩ : ∃ k, c - j = k := ⟨_, rfl⟩
  have key := reroute hD (X ++ up f (b + j) (k + 1)) X (List.range' (b + j) (k + 1)) (b + 1)
    (by simp [up]) ?_ hX.nd hX.off ?_ List.nodup_range'
  · simp at key; omega
  · refine ⟨List.IsChain.append hX.ch (chain_up hD _ _) ?_, ?_⟩
    · intro x hx y hy
      rw [up_head] at hy; cases hy; exact h2 x hx
    · intro x hx y hy
      rw [List.getLast?_append, up_last] at hx
      simp at hx; subst hx
      have hb : f (b + j + k) = f b := by
        rw [show b + j + k = b + c by omega, hD.per]
      rw [hb]
      rw [List.head?_append] at hy
      obtain ⟨x0, l0, hx0⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
      rw [hx0] at hy h1; simp at hy h1; subst hy; exact h1
  · intro i hi; simp at hi; omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma OffL.head (hX : OffL G f X) : ∃ x0, X.head? = some x0 := by
  obtain ⟨x0, l0, rfl⟩ := List.ne_nil_iff_exists_cons.mp hX.ne
  exact ⟨x0, rfl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma closing_aux {l : List V} {X : List V} (hX : OffL G f X) {v : V}
    (hl : l.getLast? = some v) (h1 : ∀ z ∈ X.head?, G.Adj v z) :
    ∀ x ∈ (X ++ l).getLast?, ∀ y ∈ (X ++ l).head?, G.Adj x y := by
  intro x hx y hy
  rw [List.getLast?_append, hl] at hx
  simp at hx; subst hx
  obtain ⟨x0, hx0⟩ := hX.head
  rw [List.head?_append, hx0] at hy
  simp at hy; subst hy
  exact h1 _ hx0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma R3 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {b j p q : ℕ} (hj : 1 ≤ j)
    (hjp : j + 1 ≤ p) (hpq : p < q) (hqc : q ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) (f (b + p))) (h4 : G.Adj (f (b + j + 1)) (f (b + q))) :
    X.length + p + 1 ≤ q := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, p - (j' + 1) = d + 1 := ⟨p - j' - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - q = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (dn f (b + j' + 1 + 1) (d + 1) ++ up f (b + q) (k + 1)))) X
    ((List.range' (b + 1) (j' + 1)).reverse ++ ((List.range' (b + j' + 1 + 1) (d + 1)).reverse
      ++ List.range' (b + q) (k + 1))) (b + 1)
    (by simp [up, dn, List.map_reverse]) ?_ hX.nd hX.off ?_ ?_
  · simp at key; omega
  · have hbc : f (b + q + k) = f b := by rw [show b + q + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · refine List.IsChain.append (chain_dn hD _ _) (chain_up hD _ _) ?_
        intro x hx y hy
        rw [dn_last] at hx; rw [up_head] at hy; cases hx; cases hy
        exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx
        rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
        rw [show b + j' + 1 + 1 + d = b + p by omega]; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1,
      List.mem_append]
    refine ⟨List.nodup_range', ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩
    · intro a ha b' hb'; omega
    · intro a ha b' hb'; omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma R22 (hD : Cy G c f) {X : List V} (hX : OffL G f X) {r : V} (hr : ∀ t, f t ≠ r)
    (hrX : r ∉ X) {b j : ℕ} (hj : 1 ≤ j) (hjc : j + 1 ≤ c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (h3 : G.Adj (f (b + 1)) r) (h4 : G.Adj r (f (b + j + 1))) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - (j' + 1) - 1 = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (r :: up f (b + j' + 1 + 1) (k + 1)))) (X ++ [r])
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + j' + 1 + 1) (k + 1)) (b + 1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp at key; omega
  · simp only [up, dn, List.map_append, List.map_reverse, List.append_assoc]
    refine List.Perm.append_left X ?_
    simp only [List.singleton_append]
    exact List.perm_middle
  · have hbc : f (b + j' + 1 + 1 + k) = f b := by
      rw [show b + j' + 1 + 1 + k = b + c by omega, hD.per]
    have hl : (r :: up f (b + j' + 1 + 1) (k + 1)).getLast? = some (f b) := by
      rw [List.getLast?_cons, up_last]; simp [hbc]
    refine ⟨?_, closing_aux hX (by rw [List.getLast?_append, hl]; simp) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · refine List.IsChain.append (chain_dn hD _ _) ?_ ?_
      · rw [List.isChain_cons]
        refine ⟨?_, chain_up hD _ _⟩
        intro y hy; rw [up_head] at hy; cases hy; exact h4
      · intro x hx y hy
        rw [dn_last] at hx; cases hx; simp at hy; subst hy; exact h3
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · rw [List.nodup_append]
    refine ⟨hX.nd, List.nodup_singleton r, ?_⟩
    intro x hx y hy hxy; simp at hy; subst hy; subst hxy; exact hrX hx
  · intro x hx t; simp at hx; rcases hx with hx | rfl
    · exact hX.off x hx t
    · exact hr t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def PH (G : SimpleGraph V) (f : ℕ → V) (x y : V) (K : ℕ) : Prop :=
  ∃ X : List V, OffL G f X ∧ K ≤ X.length ∧ (∀ z ∈ X.head?, G.Adj x z) ∧
    (∀ z ∈ X.getLast?, G.Adj z y)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma PH.symm {x y : V} {K : ℕ} (h : PH G f x y K) : PH G f y x K := by
  obtain ⟨X, hX, hK, h1, h2⟩ := h
  refine ⟨X.reverse, ⟨by simpa using hX.ne, List.nodup_reverse.mpr hX.nd, ?_, ?_⟩, by simpa, ?_, ?_⟩
  · rw [List.isChain_reverse]; exact hX.ch.imp (fun _ _ h => h.symm)
  · intro x hx; exact hX.off x (List.mem_reverse.mp hx)
  · intro z hz; rw [List.head?_reverse] at hz; exact (h2 z hz).symm
  · intro z hz; rw [List.getLast?_reverse] at hz; exact (h1 z hz).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma PH.mono {x y : V} {K K' : ℕ} (h : PH G f x y K) (hK : K' ≤ K) : PH G f x y K' := by
  obtain ⟨X, hX, hk, h1, h2⟩ := h; exact ⟨X, hX, by omega, h1, h2⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.shift (hD : Cy G c f) {s t : ℕ} (h : s = t + c) : f s = f t := by
  rw [h, hD.per]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def HP (G : SimpleGraph V) (H : Finset V) (x y : V) (X : List V) : Prop :=
  X.Nodup ∧ X.IsChain G.Adj ∧ (∀ z ∈ X, z ∈ H) ∧ X.head? = some x ∧ X.getLast? = some y
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
structure Comp (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) : Prop where
  off : ∀ x ∈ H, ∀ t, f t ≠ x
  cl : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H ∨ ∃ t, f t = y
  conn : ∀ x ∈ H, ∀ y ∈ H, ∃ X, HP G H x y X
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma HP.offL (hC : Comp G f H) {x y : V} {X : List V} (h : HP G H x y X) : OffL G f X :=
  ⟨by rintro rfl; simp [HP] at h, h.1, h.2.1, fun z hz => hC.off z (h.2.2.1 z hz)⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma ph_of (hC : Comp G f H) {a b z z' : V} (hz : z ∈ H) (hz' : z' ∈ H) (ha : G.Adj a z)
    (hb : G.Adj b z') : PH G f a b 1 := by
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, hX.offL hC, by have := (hX.offL hC).ne; exact List.length_pos_iff.mpr this,
    by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact ha,
    by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hb.symm⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def Att (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (s : ℕ) : Prop := ∃ z ∈ H, G.Adj (f s) z
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma G1 (hD : Cy G c f) (hC : Comp G f H) {s : ℕ} (hs : Att G f H s) :
    ∀ z ∈ H, ¬ G.Adj (f (s + 1)) z := by
  intro z hz hadj
  obtain ⟨z0, hz0, ha⟩ := hs
  obtain ⟨X, hX, hK, h1, h2⟩ := ph_of hC hz0 hz ha hadj
  have := R1 hD hX (b := s) (j := 1) le_rfl (by have := hD.three; omega) h1 h2
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma G3 (hD : Cy G c f) (hC : Comp G f H) {s j : ℕ} (hs : Att G f H s)
    (hsj : Att G f H (s + j)) (hj : 1 ≤ j) (hjc : j < c) {r : V} (hrH : r ∉ H)
    (hrC : ∀ t, f t ≠ r) (h3 : G.Adj (f (s + 1)) r) (h4 : G.Adj r (f (s + j + 1))) : False := by
  obtain ⟨z, hz, hsz⟩ := hs
  obtain ⟨z', hz', hsz'⟩ := hsj
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact R22 hD (hX.offL hC) hrC (fun h => hrH (hX.2.2.1 r h)) (b := s) (j := j) hj (by omega)
    (by intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact hsz)
    (by intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hsz'.symm) h3 h4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.exists_window (hD : Cy G c f) (b t : ℕ) : ∃ t', b < t' ∧ t' ≤ b + c ∧ f t' = f t := by
  have hc : 0 < c := by have := hD.three; omega
  set m := t + c * (b + 1) - (b + 1)
  have hm : b + 1 ≤ t + c * (b + 1) := by nlinarith
  refine ⟨b + 1 + m % c, by omega, by have := Nat.mod_lt m hc; omega, ?_⟩
  have e1 : f (b + 1 + m % c + c * (m / c)) = f (b + 1 + m % c) := hD.per' _ _
  have e2 : b + 1 + m % c + c * (m / c) = t + c * (b + 1) := by
    have := Nat.mod_add_div m c; omega
  rw [← e1, e2, hD.per']
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma Cy.mem_cset (hD : Cy G c f) (t : ℕ) : f t ∈ (Finset.range c).image f := by
  obtain ⟨t', h1, h2, h3⟩ := hD.exists_window 0 t
  rw [Finset.mem_image]
  refine ⟨t' % c, Finset.mem_range.mpr (Nat.mod_lt _ (by have := hD.three; omega)), ?_⟩
  rw [← hD.mod, h3]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma card_cset (hD : Cy G c f) : ((Finset.range c).image f).card = c := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hD.inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def KSep (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card + 1 ≤ k → ∀ X : Finset V, (∀ a ∈ X, a ∉ S) →
    (∀ a ∈ X, ∀ b, G.Adj a b → b ∉ S → b ∈ X) → X.Nonempty → ∀ y, y ∉ S → y ∉ X → False
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma mem_cset_iff (hD : Cy G c f) (y : V) : y ∈ (Finset.range c).image f ↔ ∃ t, f t = y := by
  constructor
  · intro h; obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h; exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩; exact hD.mem_cset t
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma k_le_c (hD : Cy G c f) (hC : Comp G f H) {k : ℕ} (hK : KSep G k) (hH : H.Nonempty) :
    k ≤ c := by
  set A := ((Finset.range c).image f).filter (fun y => ∃ z ∈ H, G.Adj y z) with hA
  by_contra hlt
  push_neg at hlt
  have hAc : A.card ≤ c := (Finset.card_filter_le _ _).trans (card_cset hD).le
  have hclos : ∀ a ∈ H, ∀ b, G.Adj a b → b ∉ A → b ∈ H := by
    intro a ha b hab hbA
    rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
    · exact h
    · exact absurd (Finset.mem_filter.mpr ⟨hD.mem_cset t, a, ha, hab.symm⟩) hbA
  have hHA : ∀ a ∈ H, a ∉ A := by
    intro a ha haA
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_filter.mp haA).1
    exact hC.off a ha t ht
  by_cases hne : A.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨hyC, z, hz, hyz⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hyC
    refine hK A (by omega) H hHA hclos hH (f (t + 1)) ?_ ?_
    · intro h
      obtain ⟨-, z', hz', h'⟩ := Finset.mem_filter.mp h
      exact G1 hD hC ⟨z, hz, hyz⟩ z' hz' h'
    · intro h; exact hC.off _ h (t + 1) rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine hK A (by rw [hne]; simp; omega) H hHA hclos hH (f 0) ?_ ?_
    · rw [hne]; simp
    · intro h; exact hC.off _ h 0 rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma chain_in_H (hC : Comp G f H) : ∀ l : List V, l.IsChain G.Adj → (∀ x ∈ l.head?, x ∈ H) →
    (∀ x ∈ l, ∀ t, f t ≠ x) → ∀ x ∈ l, x ∈ H
  | [], _, _, _ => by simp
  | [a], _, h1, _ => by simpa using h1
  | a :: b :: l, hch, h1, hoff => by
    have ha : a ∈ H := h1 a rfl
    rw [List.isChain_cons_cons] at hch
    have hb : b ∈ H := by
      rcases hC.cl a ha b hch.1 with h | ⟨t, ht⟩
      · exact h
      · exact absurd ht (hoff b (by simp) t)
    have := chain_in_H hC (b :: l) hch.2 (by simpa using hb)
      (fun x hx => hoff x (List.mem_cons_of_mem a hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact this x hx
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma sort_pos {q c : ℕ} (hq : 1 ≤ q) (t : Fin q → ℕ) (ht : Function.Injective t)
    (htc : ∀ i, t i < c) :
    ∃ s : ℕ → ℕ, (∀ i j, i < j → j ≤ q → s i < s j) ∧ s q = s 0 + c ∧
      (∀ j < q, ∃ i, s j = t i) ∧ ∀ i, ∃ j < q, s j = t i := by
  set T := Finset.univ.image t with hT
  have hTc : T.card = q := by rw [hT, Finset.card_image_of_injective _ ht]; simp
  set τ := T.orderEmbOfFin hTc
  refine ⟨fun j => if h : j < q then τ ⟨j, h⟩ else τ ⟨0, hq⟩ + c, ?_,
    by simp only []; rw [dif_neg (lt_irrefl q), dif_pos (show 0 < q by omega)], ?_, ?_⟩
  · intro i j hij hj
    have hi : i < q := by omega
    simp only [dif_pos hi]
    by_cases hjq : j < q
    · simp only [dif_pos hjq]; exact τ.lt_iff_lt.mpr (by simp [Fin.lt_def]; omega)
    · simp only [dif_neg hjq]
      have hm : τ ⟨i, hi⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨i, hi⟩
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
      have := htc a; rw [ha] at this; omega
  · intro j hj
    simp only [dif_pos hj]
    have hm : τ ⟨j, hj⟩ ∈ T := T.orderEmbOfFin_mem hTc ⟨j, hj⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
    exact ⟨a, ha.symm⟩
  · intro i
    have : t i ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))
    obtain ⟨⟨j, hj⟩, hji⟩ := this
    exact ⟨j, hj, by simp only [dif_pos hj]; exact hji⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
def cyc {a : V} (C : G.Walk a a) : ℕ → V := fun t => C.getVert (t % C.length)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma cy_of {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference) :
    Cy G C.length (cyc C) := by
  have hc := hC.three_le_length
  refine ⟨hc, fun t => by simp [cyc], fun t => ?_, fun i j hi hj h => ?_, fun l hnd hcl => ?_⟩
  · simp only [cyc]
    have hlt : t % C.length < C.length := Nat.mod_lt _ (by omega)
    have hm : (t + 1) % C.length = (t % C.length + 1) % C.length := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < C.length by omega)]
    rw [hm]
    by_cases h : t % C.length + 1 < C.length
    · rw [Nat.mod_eq_of_lt h]; exact C.adj_getVert_succ hlt
    · have h' : t % C.length + 1 = C.length := by omega
      rw [h', Nat.mod_self, Walk.getVert_zero]
      have := C.adj_getVert_succ hlt
      rwa [h', Walk.getVert_length] at this
  · simp only [cyc, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact hC.getVert_injOn' (by simp; omega) (by simp; omega) h
  · by_cases h3 : l.length < 3
    · omega
    · obtain ⟨b, w, hw, hwl⟩ := cycle_of_CL l hnd hcl (by omega)
      rw [← hwl, hlong]; exact le_circumference w hw
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma mem_support_cyc {a : V} (C : G.Walk a a) (hC : C.IsCycle) (y : V) :
    y ∈ C.support ↔ ∃ t, cyc C t = y := by
  have hc := hC.three_le_length
  constructor
  · intro hy
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    rcases Nat.lt_or_ge n C.length with h | h
    · exact ⟨n, by simp [cyc, Nat.mod_eq_of_lt h, hn]⟩
    · refine ⟨0, ?_⟩
      have : n = C.length := by omega
      subst this
      simp [cyc, ← hn, Walk.getVert_length]
  · rintro ⟨t, rfl⟩; exact Walk.getVert_mem_support _ _
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.lean (via LTS Wiki)
lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩
end OMA.BondyK

/- ===== OursBJ1 ===== -/
/-!
# BJ 1: 호(Bogen)와 L1

호 = 순환 밖·H 밖 꼭짓점만 내부로 갖는 경로(빈 내부면 변). L1: 성분 H 의 두 부착점의
후속점 사이에는 호가 없다 (Chvátal–Erdős 재배선).
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}

/-- 내부 목록 `A` 를 갖는 x–y 호. -/
def ArcL (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (x y : V) (A : List V) : Prop :=
  A.Nodup ∧ (∀ z ∈ A, (∀ t, f t ≠ z) ∧ z ∉ H) ∧ (x :: (A ++ [y])).IsChain G.Adj

def Arc (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (x y : V) : Prop :=
  ∃ A, ArcL G f H x y A

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- 공유 끝점으로 조각 잇기: `P` 가 x 로 끝나고 `y :: Q'` 가 y 로 시작하면 P ++ A ++ (y :: Q'). -/
lemma arc_glue {x y : V} {A P Q' : List V} (hA : (x :: (A ++ [y])).IsChain G.Adj)
    (hP : P.IsChain G.Adj) (hPl : P.getLast? = some x) (hQ : (y :: Q').IsChain G.Adj) :
    (P ++ (A ++ (y :: Q'))).IsChain G.Adj := by
  have h1 : (P ++ (A ++ [y])).IsChain G.Adj := by
    refine hP.append hA.tail ?_
    intro a ha b hb
    rw [hPl] at ha; cases ha
    exact hA.rel_head? hb
  have := List.IsChain.append_overlap (l₁ := P ++ A) (l₂ := [y]) (l₃ := Q')
    (by simpa [List.append_assoc] using h1) (by simpa using hQ) (by simp)
  simpa [List.append_assoc] using this

omit [DecidableRel G.Adj] in
lemma up_cons (s k : ℕ) : up f s (k + 1) = f s :: up f (s + 1) k := by
  simp [up, List.range'_succ]

omit [DecidableRel G.Adj] in
lemma dn_getLast (s k : ℕ) : (dn f s (k + 1)).getLast? = some (f s) := dn_last s k

/-- 핵심 재배선 (L1 의 U 쪽): 순환 밖 경로 X 가 f b 와 f (b+j) 를 잇고 X 와 서로소인 호가
f (b+1) 과 f (b+j+1) 을 이으면 더 긴 순환. -/
lemma no_arc_succ (hD : Cy G c f) {X A : List V} (hX : OffL G f X) {b j : ℕ}
    (hj : 1 ≤ j) (hjc : j < c)
    (h1 : ∀ z ∈ X.head?, G.Adj (f b) z) (h2 : ∀ z ∈ X.getLast?, G.Adj z (f (b + j)))
    (hA : ArcL G f H (f (b + 1)) (f (b + j + 1)) A) (hXA : ∀ z ∈ A, z ∉ X) : False := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, c - (j' + 1) - 1 = k := ⟨_, rfl⟩
  have key := reroute hD
    (X ++ (dn f (b + 1) (j' + 1) ++ (A ++ up f (b + j' + 1 + 1) (k + 1)))) (X ++ A)
    ((List.range' (b + 1) (j' + 1)).reverse ++ List.range' (b + j' + 1 + 1) (k + 1)) (b + 1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · have := List.length_pos_iff.mpr hX.ne
    simp at key; omega
  · simp only [up, dn, List.map_append, List.map_reverse, List.append_assoc]
    refine List.Perm.append_left X ?_
    rw [← List.append_assoc, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    exact List.perm_append_comm
  · have hbc : f (b + j' + 1 + 1 + k) = f b := by
      rw [show b + j' + 1 + 1 + k = b + c by omega, hD.per]
    refine ⟨?_, closing_aux hX (by simp [List.getLast?_append, up_last, hbc]) h1⟩
    refine List.IsChain.append hX.ch ?_ ?_
    · rw [up_cons]
      refine arc_glue (x := f (b + 1)) ?_ (chain_dn hD _ _) (dn_getLast _ _) ?_
      · simpa [show b + j' + 1 + 1 = b + (j' + 1) + 1 by omega] using hA.2.2
      · rw [← up_cons]; exact chain_up hD _ _
    · intro x hx y hy
      rw [List.head?_append, dn_head] at hy; simp at hy; subst hy
      rw [show b + 1 + j' = b + (j' + 1) by omega]; exact h2 x hx
  · rw [List.nodup_append]
    exact ⟨hX.nd, hA.1, fun x hx y hy hxy => hXA y hy (hxy ▸ hx)⟩
  · intro x hx t; simp only [List.mem_append] at hx; rcases hx with hx | hx
    · exact hX.off x hx t
    · exact (hA.2.1 x hx).1 t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b' hb'; omega

/-- **L1 (U 쪽)**: H 의 두 부착 위치 b, b+j 의 후속점 사이에 호가 없다. -/
theorem L1_succ (hD : Cy G c f) (hC : Comp G f H) {b j : ℕ} (hj : 1 ≤ j) (hjc : j < c)
    (hb : Att G f H b) (hbj : Att G f H (b + j)) :
    ¬ Arc G f H (f (b + 1)) (f (b + j + 1)) := by
  rintro ⟨A, hA⟩
  obtain ⟨z, hz, hbz⟩ := hb
  obtain ⟨z', hz', hbz'⟩ := hbj
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  refine no_arc_succ hD (hX.offL hC) hj hjc ?_ ?_ hA ?_
  · intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact hbz
  · intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact hbz'.symm
  · intro w hw hwX; exact (hA.2.1 w hw).2 (hX.2.2.1 w hwX)

/-! ## 방향 뒤집기: 모든 대칭판(W 쪽, L6′ 등)을 한 번에 -/

/-- 뒤집은 순환: 첨자 −t 에 해당하는 꼭짓점 (mod 없이). -/
def rv (c : ℕ) (f : ℕ → V) : ℕ → V := fun t => f (c * (t + 1) - t)

lemma rv_eq (hD : Cy G c f) {t k : ℕ} (htk : t ≤ c * k) : rv c f t = f (c * k - t) := by
  have hc : 1 ≤ c := by have := hD.three; omega
  have e1 : c * (t + 1) = c * t + c := by ring
  have hct : t ≤ c * t := Nat.le_mul_of_pos_left t hc
  unfold rv
  rcases le_or_gt k (t + 1) with hk | hk
  · have hm : c * (t + 1) = c * k + c * (t + 1 - k) := by
      rw [← Nat.mul_add]; congr 1; omega
    have : c * (t + 1) - t = (c * k - t) + c * (t + 1 - k) := by omega
    rw [this, hD.per']
  · have hm : c * k = c * (t + 1) + c * (k - (t + 1)) := by
      rw [← Nat.mul_add]; congr 1; omega
    have : c * k - t = (c * (t + 1) - t) + c * (k - (t + 1)) := by omega
    rw [this, hD.per']

lemma _root_.OMA.BondyK.Cy.rev (hD : Cy G c f) : Cy G c (rv c f) where
  three := hD.three
  per t := by
    rw [rv_eq hD (k := t + 1 + 1) (by nlinarith [hD.three]),
      rv_eq hD (k := t + 1 + 1) (by nlinarith [hD.three])]
    have : c * (t + 1 + 1) - t = c * (t + 1 + 1) - (t + c) + c := by
      have : t + c ≤ c * (t + 1 + 1) := by nlinarith [hD.three]
      omega
    rw [this, hD.per]
  adj t := by
    have h1 : t + 1 ≤ c * (t + 1) := Nat.le_mul_of_pos_left _ (by have := hD.three; omega)
    rw [rv_eq hD (k := t + 1) (by omega), rv_eq hD (k := t + 1) h1]
    have := hD.adj (c * (t + 1) - (t + 1))
    rw [show c * (t + 1) - (t + 1) + 1 = c * (t + 1) - t by omega] at this
    exact this.symm
  inj i j hi hj h := by
    have hc := hD.three
    rw [rv_eq hD (k := 1) (by omega), rv_eq hD (k := 1) (by omega), hD.eq_iff] at h
    simp only [mul_one] at h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  long := hD.long

lemma _root_.OMA.BondyK.Comp.rev (hD : Cy G c f) (hC : Comp G f H) : Comp G (rv c f) H where
  off x hx t := hC.off x hx _
  cl x hx y hxy := by
    rcases hC.cl x hx y hxy with h | ⟨t, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨c * t - t, ?_⟩
      have : c * t - t ≤ c * t := Nat.sub_le _ _
      rw [rv_eq hD this, show c * t - (c * t - t) = t by
        have : t ≤ c * t := Nat.le_mul_of_pos_left t (by have := hD.three; omega)
        omega]
  conn := hC.conn

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma ArcL.symm {x y : V} {A : List V} (h : ArcL G f H x y A) : ArcL G f H y x A.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, fun z hz => h.2.1 z (List.mem_reverse.mp hz), ?_⟩
  have := h.2.2
  have h' := (List.isChain_reverse.mpr (this.imp (fun _ _ e => e.symm)))
  simpa using h'

lemma ArcL.rv {x y : V} {A : List V} (hD : Cy G c f) (h : ArcL G f H x y A) :
    ArcL G (rv c f) H x y A :=
  ⟨h.1, fun z hz => ⟨fun t => (h.2.1 z hz).1 _, (h.2.1 z hz).2⟩, h.2.2⟩

/-- **L1 (W 쪽)**: H 의 두 부착 위치 b+1, b+j+1 의 선행점 사이에 호가 없다. -/
theorem L1_pred (hD : Cy G c f) (hC : Comp G f H) {b j : ℕ} (hj : 1 ≤ j) (hjc : j < c)
    (hb : Att G f H (b + 1)) (hbj : Att G f H (b + j + 1)) :
    ¬ Arc G f H (f b) (f (b + j)) := by
  rintro ⟨A, hA⟩
  set N := c * (b + j + 1) with hN
  have hN1 : b + j + 1 ≤ N := Nat.le_mul_of_pos_left _ (by have := hD.three; omega)
  set P := N - (b + j + 1)
  have e : ∀ t, t ≤ N → rv c f t = f (N - t) := fun t ht => rv_eq hD ht
  refine L1_succ hD.rev (hC.rev hD) (b := P) hj hjc ?_ ?_ ⟨A.reverse, ?_⟩
  · obtain ⟨z, hz, h⟩ := hbj
    exact ⟨z, hz, by rw [e P (by omega), show N - P = b + j + 1 by omega]; exact h⟩
  · obtain ⟨z, hz, h⟩ := hb
    exact ⟨z, hz, by rw [e (P + j) (by omega), show N - (P + j) = b + 1 by omega]; exact h⟩
  · rw [e (P + 1) (by omega), e (P + j + 1) (by omega), show N - (P + 1) = b + j by omega,
      show N - (P + j + 1) = b by omega]
    exact (hA.rv hD).symm

end OMA.BJ

/- ===== OursBJ2 ===== -/
/-!
# BJ 2: 호 기본 성질, 만나는 호, L2 (교차 금지)
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}

section arcbasics

lemma ArcL.chain {x y : V} {A : List V} (h : ArcL G f H x y A) : A.IsChain G.Adj :=
  chain_sub h.2.2 ⟨[x], [y], by simp⟩

lemma ArcL.head {x y : V} {A : List V} (h : ArcL G f H x y A) :
    ∀ z ∈ A.head?, G.Adj x z := by
  intro z hz
  apply h.2.2.rel_head?
  cases A with
  | nil => simp at hz
  | cons a t => simpa using hz

lemma ArcL.last {x y : V} {A : List V} (h : ArcL G f H x y A) :
    ∀ z ∈ A.getLast?, G.Adj z y := by
  intro z hz
  have := (List.isChain_append.mp (by simpa using h.2.2 : ((x :: A) ++ [y]).IsChain G.Adj)).2.2
  refine this z ?_ y (by simp)
  cases A with
  | nil => simp at hz
  | cons a t => rw [List.getLast?_cons_cons]; exact hz

/-- 호 끝맺기: P 가 x 로 끝나면 P ++ A 의 마지막은 y 와 이웃. -/
lemma ArcL.closing {x y : V} {A P : List V} (h : ArcL G f H x y A) (hP : P.getLast? = some x) :
    ∀ z ∈ (P ++ A).getLast?, G.Adj z y := by
  intro z hz
  cases hA : A.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hA; subst hA
    simp [hP] at hz; subst hz
    simpa using h.2.2
  | some a =>
    rw [List.getLast?_append, hA] at hz; simp at hz; subst hz
    exact h.last _ hA

end arcbasics

lemma dn_cons (s k : ℕ) : dn f s (k + 1) = f (s + k) :: dn f s k := by
  simp [dn, List.range'_concat]

lemma ArcL.offL {x y : V} {A : List V} (h : ArcL G f H x y A) (hne : A ≠ []) : OffL G f A :=
  ⟨hne, h.1, h.chain, fun z hz => (h.2.1 z hz).1⟩

/-- 두 호가 내부에서 만나면 첫 끝점끼리 잇는 (내부가 빈 것이 아닌) 호가 있다. -/
lemma arc_meet {x y x' y' : V} {A A' : List V} (hA : ArcL G f H x y A)
    (hA' : ArcL G f H x' y' A') (hm : ∃ z ∈ A, z ∈ A') :
    ∃ B, ArcL G f H x x' B ∧ B ≠ [] := by
  obtain ⟨p, z, q, rfl, hzA', hp⟩ := exists_first (· ∈ A') A hm
  obtain ⟨p', q', rfl⟩ := List.append_of_mem hzA'
  have nd1 := hA.1
  have nd2 := hA'.1
  refine ⟨p ++ z :: p'.reverse, ⟨?_, ?_, ?_⟩, by simp⟩
  · rw [List.nodup_append]
    refine ⟨(List.nodup_append.mp nd1).1, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_reverse, List.mem_reverse]
      exact ⟨(List.nodup_middle.mp nd2 |> List.nodup_cons.mp).1 ∘ List.mem_append_left _,
        (List.nodup_append.mp nd2).1⟩
    · intro a ha b hb hab
      subst hab
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (List.nodup_middle.mp nd1 |> List.nodup_cons.mp).1 (List.mem_append_left _ ha)
      · exact hp a ha (List.mem_append_left _ (List.mem_reverse.mp hb))
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hw
    rcases hw with hw | rfl | hw
    · exact hA.2.1 w (by simp [hw])
    · exact hA.2.1 w (by simp)
    · exact hA'.2.1 w (by simp [hw])
  · have c1 : (x :: (p ++ [z])).IsChain G.Adj :=
      chain_pre hA.2.2 ⟨q ++ [y], by simp⟩
    have c2 : (x' :: (p' ++ [z])).IsChain G.Adj :=
      chain_pre hA'.2.2 ⟨q' ++ [y'], by simp⟩
    have c3 : ([z] ++ (p'.reverse ++ [x'])).IsChain G.Adj := by
      have := List.isChain_reverse.mpr (c2.imp (fun _ _ e => e.symm))
      simpa using this
    have := List.IsChain.append_overlap (l₁ := x :: p) (l₂ := [z]) (l₃ := p'.reverse ++ [x'])
      (by simpa using c1) c3 (by simp)
    simpa using this

/-- 이웃한 순환 꼭짓점 사이에 내부가 있는 호는 없다. -/
lemma arc_consec (hD : Cy G c f) {a : ℕ} {B : List V} (hB : ArcL G f H (f a) (f (a + 1)) B)
    (hne : B ≠ []) : False := by
  have := R1 hD (hB.offL hne) (b := a) (j := 1) le_rfl (by have := hD.three; omega)
    hB.head hB.last
  have := List.length_pos_iff.mpr hne
  omega

lemma comp_path (hC : Comp G f H) {s t : ℕ} (hs : Att G f H s) (ht : Att G f H t) :
    ∃ X, OffL G f X ∧ (∀ z ∈ X, z ∈ H) ∧ (∀ z ∈ X.head?, G.Adj (f s) z) ∧
      (∀ z ∈ X.getLast?, G.Adj z (f t)) := by
  obtain ⟨z, hz, h1⟩ := hs
  obtain ⟨z', hz', h2⟩ := ht
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  refine ⟨X, hX.offL hC, hX.2.2.1, ?_, ?_⟩
  · intro w hw; rw [hX.2.2.2.1] at hw; cases hw; exact h1
  · intro w hw; rw [hX.2.2.2.2] at hw; cases hw; exact h2.symm

/-- **L2 (1), U–U**: x₂ = f(a+1), x₁ = f a, y₁ = u = f(p+1), y₂ = u' = f(q+1) 가
나쁜 순서 x₂ … y₁ … y₂ … x₁ 이면 모순. -/
theorem L2_UU (hD : Cy G c f) (hC : Comp G f H) {a p q : ℕ} (hap : a + 1 ≤ p) (hpq : p + 1 ≤ q)
    (hqa : q + 2 ≤ a + c) (hp : Att G f H p) (hq : Att G f H q)
    (h1 : Arc G f H (f (p + 1)) (f a)) (h2 : Arc G f H (f (q + 1)) (f (a + 1))) : False := by
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  by_cases hm : ∃ z ∈ A1, z ∈ A2
  · obtain ⟨B, hB, -⟩ := arc_meet hA1 hA2 hm
    refine L1_succ hD hC (b := p) (j := q - p) (by omega) (by omega) hp
      (by rw [show p + (q - p) = q by omega]; exact hq) ⟨B, ?_⟩
    rw [show p + (q - p) + 1 = q + 1 by omega]; exact hB
  push_neg at hm
  obtain ⟨X, hX, hXH, hXh, hXl⟩ := comp_path hC hp hq
  obtain ⟨m, hm'⟩ : ∃ m, p - a = m + 1 := ⟨p - a - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, q - p = n + 1 := ⟨q - p - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, a + c - q = k + 1 := ⟨a + c - q - 1, by omega⟩
  have key := reroute hD
    (up f (a + 1) (m + 1) ++ (X ++ (dn f (p + 1) (n + 1) ++ (A1 ++ (dn f (q + 1) (k + 1) ++ A2)))))
    (X ++ (A1 ++ A2))
    (List.range' (a + 1) (m + 1) ++ ((List.range' (p + 1) (n + 1)).reverse ++
      (List.range' (q + 1) (k + 1)).reverse)) (a + 1) ?_ ?_ ?_ ?_ ?_ ?_
  · have := List.length_pos_iff.mpr hX.ne
    simp at key; omega
  · simp only [up, dn, List.map_append, List.map_reverse]
    refine List.perm_iff_count.mpr (fun w => ?_)
    simp only [List.count_append]; omega
  · have hqk : f (q + 1 + k) = f a := by
      rw [show q + 1 + k = a + c by omega, hD.per]
    have hpn : p + 1 + n = q := by omega
    have ham : a + 1 + m = p := by omega
    refine ⟨?_, ?_⟩
    · refine List.IsChain.append (chain_up hD _ _) ?_ ?_
      · refine List.IsChain.append hX.ch ?_ ?_
        · have D2 : (dn f (q + 1) (k + 1) ++ A2).IsChain G.Adj := by
            refine List.IsChain.append (chain_dn hD _ _) hA2.chain ?_
            intro x hx y hy; rw [dn_last] at hx; cases hx; exact hA2.head y hy
          rw [dn_cons (s := q + 1), hqk]
          refine arc_glue hA1.2.2 (chain_dn hD _ _) (dn_getLast _ _) ?_
          rw [dn_cons, hqk] at D2; simpa using D2
        · intro x hx y hy
          rw [List.head?_append, dn_head, hpn] at hy; simp at hy; subst hy; exact hXl x hx
      · intro x hx y hy
        rw [up_last, ham] at hx; cases hx
        rw [List.head?_append] at hy
        obtain ⟨x0, hx0⟩ := hX.head
        rw [hx0] at hy; simp at hy; subst hy; exact hXh _ hx0
    · intro x hx y hy
      rw [List.head?_append, up_head] at hy; simp at hy; subst hy
      have hl : ∀ z ∈ (dn f (q + 1) (k + 1) ++ A2).getLast?, G.Adj z (f (a + 1)) :=
        hA2.closing (dn_last _ _)
      apply hl
      simp only [List.getLast?_append] at hx ⊢
      rcases hA2l : A2.getLast? with _ | w
      · simp [hA2l, dn_last] at hx ⊢; exact hx
      · simp [hA2l] at hx ⊢; exact hx
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨hX.nd, ⟨hA1.1, hA2.1, fun x hx y hy hxy => hm x hx (hxy ▸ hy)⟩, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_append.mp hy with hy | hy
    · exact (hA1.2.1 x hy).2 (hXH x hx)
    · exact (hA2.2.1 x hy).2 (hXH x hx)
  · intro x hx t
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact hX.off x hx t
    · exact (hA1.2.1 x hx).1 t
    · exact (hA2.2.1 x hx).1 t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse, List.mem_range'_1,
      List.mem_append]
    refine ⟨List.nodup_range', ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩
    · intro x hx y hy; omega
    · intro x hx y hy; omega

/-- L2 (2)(3) 공통 틀: C[x₂, v] · H(v→v') · C[v', x₁] · 호(x₁→y) · M(y→z) · 호(z→x₂).
M 은 첨자 p+1 … q−1 의 꼭짓점을 어떤 순서로 잇는 사슬. -/
lemma two_arc_cycle (hD : Cy G c f) (hC : Comp G f H) {a p q : ℕ} (hap : a + 1 ≤ p)
    (hpq : p + 2 ≤ q) (hqa : q ≤ a + c) (hp : Att G f H p) (hq : Att G f H q)
    {y z : V} {A1 A2 M : List V} (hA1 : ArcL G f H (f a) y A1) (hA2 : ArcL G f H z (f (a + 1)) A2)
    (hdisj : ∀ w ∈ A1, w ∉ A2) (hM : M.Perm ((List.range' (p + 1) (q - 1 - p)).map f))
    (hMc : M.IsChain G.Adj) (hMh : M.head? = some y) (hMl : M.getLast? = some z) : False := by
  obtain ⟨X, hX, hXH, hXh, hXl⟩ := comp_path hC hp hq
  obtain ⟨m, hm'⟩ : ∃ m, p - a = m + 1 := ⟨p - a - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, a + c - q = k := ⟨_, rfl⟩
  obtain ⟨y0, M', rfl⟩ : ∃ y0 M', M = y0 :: M' := by
    cases M with
    | nil => simp at hMh
    | cons y0 M' => exact ⟨y0, M', rfl⟩
  simp at hMh; subst hMh
  have key := reroute hD
    (up f (a + 1) (m + 1) ++ (X ++ (up f q (k + 1) ++ (A1 ++ ((y0 :: M') ++ A2)))))
    (X ++ (A1 ++ A2))
    (List.range' (a + 1) (m + 1) ++ (List.range' q (k + 1) ++ List.range' (p + 1) (q - 1 - p)))
    (a + 1) ?_ ?_ ?_ ?_ ?_ ?_
  · have := List.length_pos_iff.mpr hX.ne
    simp at key; omega
  · simp only [up, List.map_append]
    have h1 := hM.append_left (List.map f (List.range' (a + 1) (m + 1)) ++ (X ++
      (List.map f (List.range' q (k + 1)) ++ A1)))
    refine List.perm_iff_count.mpr (fun w => ?_)
    have h2 := List.perm_iff_count.mp hM w
    simp only [List.count_append, List.count_cons] at h2 ⊢; omega
  · have hqk : f (q + k) = f a := by rw [show q + k = a + c by omega, hD.per]
    have ham : a + 1 + m = p := by omega
    refine ⟨?_, ?_⟩
    · refine List.IsChain.append (chain_up hD _ _) ?_ ?_
      · refine List.IsChain.append hX.ch ?_ ?_
        · have MA : ((y0 :: M') ++ A2).IsChain G.Adj := by
            refine List.IsChain.append hMc hA2.chain ?_
            intro x hx w hw; rw [hMl] at hx; cases hx; exact hA2.head w hw
          refine arc_glue hA1.2.2 (chain_up hD _ _) (by rw [up_last, hqk]) ?_
          simpa using MA
        · intro x hx w hw
          rw [List.head?_append, up_head] at hw; simp at hw; subst hw; exact hXl x hx
      · intro x hx w hw
        rw [up_last, ham] at hx; cases hx
        rw [List.head?_append] at hw
        obtain ⟨x0, hx0⟩ := hX.head
        rw [hx0] at hw; simp at hw; subst hw; exact hXh _ hx0
    · intro x hx w hw
      rw [List.head?_append, up_head] at hw; simp at hw; subst hw
      have hl := hA2.closing (P := y0 :: M') hMl
      apply hl
      simp only [List.getLast?_append] at hx ⊢
      rcases hA2l : A2.getLast? with _ | w
      · simp [hA2l] at hx ⊢; exact hx
      · simp [hA2l] at hx ⊢; exact hx
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨hX.nd, ⟨hA1.1, hA2.1, fun x hx w hw hxw => hdisj x hx (hxw ▸ hw)⟩, ?_⟩
    intro x hx w hw hxw; subst hxw
    rcases List.mem_append.mp hw with hw | hw
    · exact (hA1.2.1 x hw).2 (hXH x hx)
    · exact (hA2.2.1 x hw).2 (hXH x hx)
  · intro x hx t
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact hX.off x hx t
    · exact (hA1.2.1 x hx).1 t
    · exact (hA2.2.1 x hx).1 t
  · intro i hi; simp at hi; omega
  · simp only [List.nodup_append, List.mem_range'_1, List.mem_append]
    refine ⟨List.nodup_range', ⟨List.nodup_range', List.nodup_range', ?_⟩, ?_⟩
    · intro x hx w hw; omega
    · intro x hx w hw; omega

/-- **L2 (2)**: y₁ = u = f(p+1) ∈ U, y₂ = w = f(q−1) ∈ W, 나쁜 순서 x₂ … y₁ … y₂ … x₁ 이면 모순
(y₁ = y₂ 허용). -/
theorem L2_UW (hD : Cy G c f) (hC : Comp G f H) {a p q : ℕ} (hap : a + 1 ≤ p) (hpq : p + 2 ≤ q)
    (hqa : q ≤ a + c) (hp : Att G f H p) (hq : Att G f H q)
    (h1 : Arc G f H (f (p + 1)) (f a)) (h2 : Arc G f H (f (q - 1)) (f (a + 1))) : False := by
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  by_cases hm : ∃ w ∈ A1.reverse, w ∈ A2.reverse
  · obtain ⟨B, hB, hne⟩ := arc_meet hA1.symm hA2.symm hm
    exact arc_consec hD hB hne
  push_neg at hm
  obtain ⟨d, hd⟩ : ∃ d, q - 1 - p = d + 1 := ⟨q - 2 - p, by omega⟩
  refine two_arc_cycle hD hC hap hpq hqa hp hq hA1.symm hA2
    (fun w hw hw2 => hm w hw (List.mem_reverse.mpr hw2)) (M := up f (p + 1) (q - 1 - p))
    (by simp [up]) (chain_up hD _ _) (by rw [hd, up_head]) ?_
  rw [hd, up_last, show p + 1 + d = q - 1 by omega]

/-- **L2 (3)**: y₁ = w = f(q−1) ∈ W, y₂ = u = f(p+1) ∈ U, 나쁜 순서 x₂ … y₂ … y₁ … x₁ 이면 모순. -/
theorem L2_WU (hD : Cy G c f) (hC : Comp G f H) {a p q : ℕ} (hap : a + 1 ≤ p) (hpq : p + 2 ≤ q)
    (hqa : q ≤ a + c) (hp : Att G f H p) (hq : Att G f H q)
    (h1 : Arc G f H (f (q - 1)) (f a)) (h2 : Arc G f H (f (p + 1)) (f (a + 1))) : False := by
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  by_cases hm : ∃ w ∈ A1.reverse, w ∈ A2.reverse
  · obtain ⟨B, hB, hne⟩ := arc_meet hA1.symm hA2.symm hm
    exact arc_consec hD hB hne
  push_neg at hm
  obtain ⟨d, hd⟩ : ∃ d, q - 1 - p = d + 1 := ⟨q - 2 - p, by omega⟩
  refine two_arc_cycle hD hC hap hpq hqa hp hq hA1.symm hA2
    (fun w hw hw2 => hm w hw (List.mem_reverse.mpr hw2)) (M := dn f (p + 1) (q - 1 - p))
    (by simp [dn]) (chain_dn hD _ _) ?_ (by rw [hd, dn_last])
  rw [hd, dn_head, show p + 1 + d = q - 1 by omega]

/-- **L2 (1), W–W** (방향 뒤집기로 U–U 에서): y₁ = f(p−1), y₂ = f(q−1) (부착 p < q),
나쁜 순서 x₂ … y₁ … y₂ … x₁ 이면 모순. 첨자는 p = p'+1 꼴로. -/
theorem L2_WW (hD : Cy G c f) (hC : Comp G f H) {a p q : ℕ} (hap : a + 2 ≤ p) (hpq : p + 1 ≤ q)
    (hqa : q + 1 ≤ a + c) (hp : Att G f H (p + 1)) (hq : Att G f H (q + 1))
    (h1 : Arc G f H (f p) (f a)) (h2 : Arc G f H (f q) (f (a + 1))) : False := by
  set N := c * (a + c + 1) with hN
  have hN1 : a + c + 1 ≤ N := Nat.le_mul_of_pos_left _ (by have := hD.three; omega)
  have e : ∀ t, t ≤ N → rv c f t = f (N - t) := fun t ht => rv_eq hD ht
  have per1 : f (a + c + 1) = f (a + 1) := by rw [show a + c + 1 = a + 1 + c by omega, hD.per]
  have per0 : f (a + c) = f a := hD.per a
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine L2_UU hD.rev (hC.rev hD) (a := N - (a + c + 1)) (p := N - (q + 1)) (q := N - (p + 1))
    (by omega) (by omega) (by omega) ?_ ?_ ⟨A2, ?_⟩ ⟨A1, ?_⟩
  · obtain ⟨z, hz, h⟩ := hq
    exact ⟨z, hz, by rw [e _ (by omega), show N - (N - (q + 1)) = q + 1 by omega]; exact h⟩
  · obtain ⟨z, hz, h⟩ := hp
    exact ⟨z, hz, by rw [e _ (by omega), show N - (N - (p + 1)) = p + 1 by omega]; exact h⟩
  · rw [e _ (by omega), e _ (by omega), show N - (N - (q + 1) + 1) = q by omega,
      show N - (N - (a + c + 1)) = a + c + 1 by omega, per1]
    exact hA2.rv hD
  · rw [e _ (by omega), e _ (by omega), show N - (N - (p + 1) + 1) = p by omega,
      show N - (N - (a + c + 1) + 1) = a + c by omega, per0]
    exact hA1.rv hD

end OMA.BJ

/- ===== OursBJ3 ===== -/
/-!
# BJ 3: 부착 첨자 구조, W ∪ {h} 독립, L4 (4) w 쪽

부착 위치를 순환 순서로 s 0 < s 1 < … (주기 s (i+r) = s i + c) 로 둔다.
u_i = f (s i + 1), w_i = f (s (i+1) − 1).
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}

/-- H 의 부착 위치 전부를 순환 순서로 (주기적으로) 나열. -/
structure PAttSeq (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (c r : ℕ) (s : ℕ → ℕ) : Prop where
  r1 : 1 ≤ r
  mono : ∀ i, s i < s (i + 1)
  per : ∀ i, s (i + r) = s i + c
  att : ∀ i, Att G f H (s i)
  free : ∀ i t, s i < t → t < s (i + 1) → ¬ Att G f H t

variable {r : ℕ} {s : ℕ → ℕ}

lemma PAttSeq.lt (hS : PAttSeq G f H c r s) {i j : ℕ} (h : i < j) : s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (ih h).trans (hS.mono j)
    · exact hS.mono i

lemma PAttSeq.le (hS : PAttSeq G f H c r s) {i j : ℕ} (h : i ≤ j) : s i ≤ s j := by
  rcases h.lt_or_eq with h | rfl
  · exact (hS.lt h).le
  · rfl

lemma PAttSeq.add (hS : PAttSeq G f H c r s) (i : ℕ) : i + 1 + s i ≤ s (i + 1) + i := by
  have := hS.mono i; omega

/-- 이웃한 부착 위치 사이 간격은 2 이상 (G1). -/
lemma PAttSeq.gap (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s) (i : ℕ) :
    s i + 2 ≤ s (i + 1) := by
  by_contra h
  have he : s (i + 1) = s i + 1 := by have := hS.mono i; omega
  obtain ⟨z, hz, hadj⟩ := hS.att (i + 1)
  rw [he] at hadj
  exact G1 hD hC (hS.att i) z hz hadj

/-- w 는 H 와 이웃하지 않는다. -/
lemma PAttSeq.w_not_adj (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s) (i : ℕ)
    {z : V} (hz : z ∈ H) : ¬ G.Adj (f (s (i + 1) - 1)) z := by
  intro h
  have hg := hS.gap hD hC i
  obtain ⟨z', hz', h'⟩ := hS.att (i + 1)
  have := G1 hD hC (s := s (i + 1) - 1) ⟨z, hz, h⟩ z' hz'
  rw [show s (i + 1) - 1 + 1 = s (i + 1) by omega] at this
  exact this h'

lemma arc_of_adj {x y : V} (h : G.Adj x y) : Arc G f H x y :=
  ⟨[], by simp, by simp, by simpa using h⟩

/-- 서로 다른 두 w 는 이웃하지 않는다 (L1 W 쪽). i < j < i + r. -/
lemma PAttSeq.w_w (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s) {i j : ℕ}
    (hij : i < j) (hjr : j < i + r) : ¬ G.Adj (f (s (i + 1) - 1)) (f (s (j + 1) - 1)) := by
  intro h
  have hg := hS.gap hD hC i
  have hlt : s (i + 1) < s (j + 1) := hS.lt (by omega)
  have hle : s (j + 1) ≤ s (i + r) := hS.le (by omega)
  have hper := hS.per i
  refine L1_pred hD hC (b := s (i + 1) - 1) (j := s (j + 1) - s (i + 1)) (by omega) ?_ ?_ ?_
    (arc_of_adj ?_)
  · have := hS.mono i; omega
  · rw [show s (i + 1) - 1 + 1 = s (i + 1) by omega]; exact hS.att _
  · rw [show s (i + 1) - 1 + (s (j + 1) - s (i + 1)) + 1 = s (j + 1) by omega]; exact hS.att _
  · rwa [show s (i + 1) - 1 + (s (j + 1) - s (i + 1)) = s (j + 1) - 1 by omega]

lemma Arc.symm {x y : V} (h : Arc G f H x y) : Arc G f H y x :=
  let ⟨A, hA⟩ := h; ⟨A.reverse, hA.symm⟩

/-- 두 이웃 부착 위치 사이(내부)는 부착이 아니다. -/
lemma PAttSeq.not_att (hD : Cy G c f) (hS : PAttSeq G f H c r s) {i t : ℕ}
    (h1 : s i < t) (h2 : t < s (i + 1)) : ¬ Att G f H t := hS.free i t h1 h2

lemma PAttSeq.add_mul (hS : PAttSeq G f H c r s) (m n : ℕ) : s (m + r * n) = s m + c * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, hS.per, ih, Nat.mul_succ, Nat.add_assoc]

/-- **L4 (4) 한 걸음 (w 쪽)**: α ≤ r+1, x = f t ∈ [u_i, w_i) 가 w_i 와 호로 이어지고
x⁺ ≠ w_i 이면 x⁺ 는 w_i 와 이웃. -/
lemma L4_step (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    {i t : ℕ} (ht1 : s i + 1 ≤ t) (ht2 : t + 2 < s (i + 1))
    (harc : Arc G f H (f t) (f (s (i + 1) - 1))) : G.Adj (f (t + 1)) (f (s (i + 1) - 1)) := by
  by_contra hno
  have hper := hS.per i
  have hc3 := hD.three
  -- x⁺ 는 어떤 w_{i+j} 와도 이웃하지 않는다
  have claim : ∀ j < r, ¬ G.Adj (f (t + 1)) (f (s (i + j + 1) - 1)) := by
    intro j hj hadj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hno (by simpa using hadj)
    have hlt : s (i + 1) < s (i + j + 1) := hS.lt (by omega)
    have hle : s (i + j + 1) ≤ s (i + r) := hS.le (by omega)
    exact L2_WW hD hC (a := t) (p := s (i + 1) - 1) (q := s (i + j + 1) - 1) (by omega)
      (by omega) (by omega)
      (by rw [show s (i + 1) - 1 + 1 = s (i + 1) by omega]; exact hS.att _)
      (by rw [show s (i + j + 1) - 1 + 1 = s (i + j + 1) by omega]; exact hS.att _)
      harc.symm (arc_of_adj hadj.symm)
  obtain ⟨h0, hh0, -⟩ := hS.att i
  let W := (Finset.range r).image (fun j => f (s (i + j + 1) - 1))
  have posW : ∀ j < r, s (i + 1) - 1 ≤ s (i + j + 1) - 1 ∧ s (i + j + 1) - 1 < s i + c := by
    intro j hj
    have := hS.le (show i + 1 ≤ i + j + 1 by omega)
    have := hS.le (show i + j + 1 ≤ i + r by omega)
    have := hS.gap hD hC i
    omega
  have hWinj : Set.InjOn (fun j => f (s (i + j + 1) - 1)) (Finset.range r : Set ℕ) := by
    intro j hj j' hj' he
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    by_contra hne
    have p1 := posW j hj
    have p2 := posW j' hj'
    have hs : s (i + j + 1) - 1 ≠ s (i + j' + 1) - 1 := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hS.lt (show i + j + 1 < i + j' + 1 by omega); have := hS.gap hD hC i; omega
      · have := hS.lt (show i + j' + 1 < i + j + 1 by omega); have := hS.gap hD hC i; omega
    exact hD.ne_of_window (b := s (i + 1) - 1) p1.1 (by have := hS.mono i; omega) p2.1
      (by have := hS.mono i; omega) hs he
  have hWcard : W.card = r := by
    rw [Finset.card_image_of_injOn hWinj, Finset.card_range]
  have hx_notin : f (t + 1) ∉ W := by
    intro hx
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range] at hj
    have p1 := posW j hj
    have hs : s (i + j + 1) - 1 ≠ t + 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp; omega
      · have := hS.lt (show i + 1 < i + j + 1 by omega); omega
    exact hD.ne_of_window (b := s i + 1) (by have := hS.gap hD hC i; omega) (by omega)
      (by omega) (by omega) hs he
  have hh_notin : h0 ∉ insert (f (t + 1)) W := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hC.off h0 hh0 _ h.symm
    · obtain ⟨j, -, he⟩ := Finset.mem_image.mp h
      exact hC.off h0 hh0 _ he
  have hI := hα (insert h0 (insert (f (t + 1)) W)) ?_
  · rw [Finset.card_insert_of_notMem hh_notin, Finset.card_insert_of_notMem hx_notin, hWcard] at hI
    omega
  -- 독립성
  have xh : ¬ G.Adj (f (t + 1)) h0 := fun h =>
    hS.not_att hD (i := i) (by omega) (by omega) ⟨h0, hh0, h⟩
  have Wmem : ∀ y ∈ W, ∃ j < r, y = f (s (i + j + 1) - 1) := by
    intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  have WW : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' → ¬ G.Adj y y' := by
    intro y hy y' hy' hne
    obtain ⟨j, hj, rfl⟩ := Wmem y hy
    obtain ⟨j', hj', rfl⟩ := Wmem y' hy'
    rcases lt_trichotomy j j' with h | rfl | h
    · have := hS.w_w hD hC (i := i + j) (j := i + j') (by omega) (by omega)
      simpa [show i + j' = i + j' by rfl] using this
    · exact absurd rfl hne
    · have := hS.w_w hD hC (i := i + j') (j := i + j) (by omega) (by omega)
      exact fun e => this e.symm
  intro x hx y hy hxy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · exact absurd rfl hxy
  · exact fun e => xh e.symm
  · obtain ⟨j, -, rfl⟩ := Wmem y hy; exact fun e => hS.w_not_adj hD hC (i + j) hh0 e.symm
  · exact xh
  · exact absurd rfl hxy
  · obtain ⟨j, hj, rfl⟩ := Wmem y hy; exact claim j hj
  · obtain ⟨j, -, rfl⟩ := Wmem x hx; exact hS.w_not_adj hD hC (i + j) hh0
  · obtain ⟨j, hj, rfl⟩ := Wmem x hx; exact fun e => claim j hj e.symm
  · exact WW x hx y hy hxy

/-! ## 부착 첨자의 방향 뒤집기 -/

/-- 뒤집힌 순환의 부착 첨자: −s(−j) 에 해당 (mod c 로 맞춘 자연수판). -/
def sr (c r : ℕ) (s : ℕ → ℕ) (j : ℕ) : ℕ := c * (j + 1) + c * s 0 - s (r * (j + 1) - j)

lemma PAttSeq.sr_facts (hD : Cy G c f) (hS : PAttSeq G f H c r s) (j : ℕ) :
    j + 1 ≤ r * (j + 1) ∧ r * (j + 1 + 1) = r * (j + 1) + r ∧
    c * (j + 1 + 1) = c * (j + 1) + c ∧
    s (r * (j + 1) - j) ≤ c * (j + 1) + c * s 0 ∧
    s (r * (j + 1) - j) < s (r * (j + 1) - j + r - 1) + c - (c - 1) + (c - 1) - c + c ∧
    s (r * (j + 1) - j + r - 1) < s (r * (j + 1) - j) + c := by
  have hr := hS.r1
  have hc : 1 ≤ c := by have := hD.three; omega
  have h1 : j + 1 ≤ r * (j + 1) := Nat.le_mul_of_pos_left _ hr
  refine ⟨h1, by ring, by ring, ?_, ?_, ?_⟩
  · have e := hS.add_mul 0 (j + 1)
    simp only [Nat.zero_add] at e
    have := hS.le (show r * (j + 1) - j ≤ r * (j + 1) by omega)
    have : s 0 ≤ c * s 0 := Nat.le_mul_of_pos_left _ hc
    rw [e] at *; nlinarith
  · have := hS.lt (show r * (j + 1) - j < r * (j + 1) - j + r - 1 + 1 by omega)
    have := hS.per (r * (j + 1) - j)
    have := hS.le (show r * (j + 1) - j ≤ r * (j + 1) - j + r - 1 by omega)
    omega
  · have := hS.lt (show r * (j + 1) - j + r - 1 < r * (j + 1) - j + r by omega)
    rw [hS.per] at this; exact this

lemma rv_sr (hD : Cy G c f) (hS : PAttSeq G f H c r s) (j : ℕ) :
    rv c f (sr c r s j) = f (s (r * (j + 1) - j)) := by
  obtain ⟨-, -, -, hb, -, -⟩ := hS.sr_facts hD j
  have e : c * (j + 1 + s 0) = c * (j + 1) + c * s 0 := by ring
  rw [rv_eq hD (k := j + 1 + s 0) (by unfold sr; omega)]
  congr 1; unfold sr; omega

lemma PAttSeq.rev (hD : Cy G c f) (hS : PAttSeq G f H c r s) :
    PAttSeq G (rv c f) H c r (sr c r s) where
  r1 := hS.r1
  mono j := by
    obtain ⟨h1, h2, h3, hb, -, h6⟩ := hS.sr_facts hD j
    obtain ⟨-, -, -, hb', -, -⟩ := hS.sr_facts hD (j + 1)
    have em : r * (j + 1 + 1) - (j + 1) = r * (j + 1) - j + r - 1 := by omega
    unfold sr; rw [em] at hb' ⊢; omega
  per j := by
    have hr := hS.r1
    obtain ⟨h1, -, -, hb, -, -⟩ := hS.sr_facts hD j
    obtain ⟨-, -, -, hb', -, -⟩ := hS.sr_facts hD (j + r)
    have e1 : r * (j + r + 1) = r * (j + 1) + r * r := by ring
    have e2 : c * (j + r + 1) = c * (j + 1) + c * r := by ring
    have hrr : r ≤ r * r := Nat.le_mul_of_pos_left _ hr
    have em : r * (j + r + 1) - (j + r) = (r * (j + 1) - j) + r * (r - 1) := by
      rw [e1, Nat.mul_sub, Nat.mul_one]; omega
    have hs := hS.add_mul (r * (j + 1) - j) (r - 1)
    have ecr : c * (r - 1) + c = c * r := by
      rw [← Nat.mul_succ]; congr 1; omega
    unfold sr
    rw [em, hs] at *
    omega
  att j := by
    obtain ⟨z, hz, h⟩ := hS.att (r * (j + 1) - j)
    exact ⟨z, hz, by rw [rv_sr hD hS]; exact h⟩
  free i t h1 h2 := by
    obtain ⟨-, -, -, hb, -, h6⟩ := hS.sr_facts hD i
    obtain ⟨-, -, -, hb', -, -⟩ := hS.sr_facts hD (i + 1)
    have em : r * (i + 1 + 1) - (i + 1) = r * (i + 1) - i + r - 1 := by
      have := (hS.sr_facts hD i).2.1; have := (hS.sr_facts hD i).1; omega
    have ec : c * (i + 2 + s 0) = c * (i + 1) + c + c * s 0 := by ring
    have ec' : c * (i + 1 + 1) = c * (i + 1) + c := by ring
    rw [em] at hb'
    unfold sr at h1 h2
    rw [em, ec'] at h2
    rintro ⟨z, hz, hadj⟩
    rw [rv_eq hD (k := i + 2 + s 0) (by omega)] at hadj
    have hper := hS.per (r * (i + 1) - i)
    refine hS.free (r * (i + 1) - i + r - 1) (c * (i + 2 + s 0) - t) ?_ ?_ ⟨z, hz, hadj⟩
    · omega
    · rw [show r * (i + 1) - i + r - 1 + 1 = r * (i + 1) - i + r by have := hS.r1; omega, hper]
      omega

lemma PAttSeq.shift (hS : PAttSeq G f H c r s) (i : ℕ) : PAttSeq G f H c r (fun k => s (i + k)) where
  r1 := hS.r1
  mono k := hS.mono (i + k)
  per k := by rw [← Nat.add_assoc, hS.per]
  att k := hS.att (i + k)
  free k t h1 h2 := hS.free (i + k) t h1 h2

/-- 뒤집기 묶음 (첨자 0 기준): 뒤집힌 순환의 L_0 은 원래 L_0 을 거꾸로 읽은 것. -/
lemma PAttSeq.rev0 (hD : Cy G c f) (hS : PAttSeq G f H c r s) :
    ∃ s' : ℕ → ℕ, PAttSeq G (rv c f) H c r s' ∧ s' 1 - s' 0 = s 1 - s 0 ∧
      (∀ d, d ≤ s 1 - s 0 → rv c f (s' 0 + d) = f (s 1 - d)) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := hS.r1; omega⟩
  have hS2 := (hS.rev hD).shift q
  refine ⟨fun k => sr c (q + 1) s (q + k), hS2, ?_, ?_⟩ <;>
    simp only [Nat.add_zero]
  all_goals
    have hm0 : (q + 1) * (q + 1) - q = 1 + (q + 1) * q := by
      have : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
      omega
    have hm1 : (q + 1) * (q + 1 + 1) - (q + 1) = (q + 1) * (q + 1) := by
      have : (q + 1) * (q + 1 + 1) = (q + 1) * (q + 1) + (q + 1) := by ring
      omega
    have e0 := hS.add_mul 1 q
    have e1 := hS.add_mul 0 (q + 1)
    simp only [Nat.zero_add] at e1
    have hc1 : 1 ≤ c := by have := hD.three; omega
    have hs0 : s 0 ≤ c * s 0 := Nat.le_mul_of_pos_left _ hc1
    have hs1 : s 1 ≤ s (q + 1) := hS.le (by omega)
    have hper := hS.per 0
    simp only [Nat.zero_add] at hper
    have hm := hS.mono 0
    simp only [Nat.zero_add] at hm
    have ec1 : c * (q + 1) = c * q + c := by ring
    have ec2 : c * (q + 1 + 1) = c * q + c + c := by ring
    unfold sr
  · rw [hm0, hm1, e0, e1, ec1, ec2]
    omega
  · intro d hd
    have ek : c * (q + 1 + s 0) = c * q + c + c * s 0 := by ring
    rw [rv_eq hD (k := q + 1 + s 0) (by rw [hm0, e0, ek]; omega), hm0, e0, ek]
    have := hD.per' (s 1 - d) q
    rw [← this]
    congr 1
    omega

/-- **L4 (4) w 쪽** (첨자 0): 호 u₀–w₀ 이면 w₀ 는 C(u₀, w₀) 의 모든 꼭짓점과 이웃. -/
theorem L4_w (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    (harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) :
    ∀ t, s 0 + 2 ≤ t → t + 2 ≤ s 1 → G.Adj (f t) (f (s 1 - 1)) := by
  have key : ∀ d, s 0 + 1 + d + 2 < s 1 → Arc G f H (f (s 0 + 1 + d)) (f (s 1 - 1)) ∧
      G.Adj (f (s 0 + 1 + d + 1)) (f (s 1 - 1)) := by
    intro d
    induction d with
    | zero =>
      intro hd
      exact ⟨by simpa using harc, L4_step hD hC hS hα (i := 0) le_rfl (by simpa using hd)
        (by simpa using harc)⟩
    | succ d ih =>
      intro hd
      have h' := (ih (by omega)).2
      have ha : Arc G f H (f (s 0 + 1 + (d + 1))) (f (s 1 - 1)) := by
        rw [show s 0 + 1 + (d + 1) = s 0 + 1 + d + 1 by omega]; exact arc_of_adj h'
      exact ⟨ha, L4_step hD hC hS hα (i := 0) (by omega) (by simp only [Nat.zero_add]; omega) ha⟩
  intro t ht1 ht2
  have := (key (t - s 0 - 2) (by omega)).2
  rwa [show s 0 + 1 + (t - s 0 - 2) + 1 = t by omega] at this

/-- **L4 (4) u 쪽** (뒤집기로): 호 u₀–w₀ 이면 u₀ 는 C(u₀, w₀) 의 모든 꼭짓점과 이웃. -/
theorem L4_u (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    (harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) :
    ∀ t, s 0 + 2 ≤ t → t + 2 ≤ s 1 → G.Adj (f t) (f (s 0 + 1)) := by
  obtain ⟨s', hS', hlen, hmap⟩ := hS.rev0 hD
  have hg := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg
  have m1 := hmap 1 (by omega)
  have m2 := hmap (s 1 - s 0 - 1) (by omega)
  rw [show s 1 - (s 1 - s 0 - 1) = s 0 + 1 by omega] at m2
  have hg' := hS'.gap hD.rev (hC.rev hD) 0
  simp only [Nat.zero_add] at hg'
  have harc' : Arc G (rv c f) H (rv c f (s' 0 + 1)) (rv c f (s' 1 - 1)) := by
    rw [m1, show s' 1 - 1 = s' 0 + (s 1 - s 0 - 1) by omega, m2]
    obtain ⟨A, hA⟩ := harc.symm
    exact ⟨A, hA.rv hD⟩
  have L := L4_w hD.rev (hC.rev hD) hS' hα harc'
  intro t ht1 ht2
  have := L (s' 0 + (s 1 - t)) (by omega) (by omega)
  rwa [hmap _ (by omega), show s 1 - (s 1 - t) = t by omega,
    show s' 1 - 1 = s' 0 + (s 1 - s 0 - 1) by omega, m2] at this

end OMA.BJ

/- ===== OursBJSep ===== -/
/-!
# BJ 분리집합 모순 (L8, L9 공용)

C 위 첨자 구간 `[lo, hi]` (부착점 없음) 를 떠나는 모든 호가 `Z` 에서 끝나고 `|Z| < k` 이면,
k-연결성 (`KSep G k`) 에 모순. 원문의 "jeder aus … hinausführende Bogen endet in Z" 논법.
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma walk_support_snoc {a b : V} (p : G.Walk a b) : ∃ B, p.support = B ++ [b] := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons u v w h p ih => obtain ⟨B, hB⟩ := ih; exact ⟨u :: B, by simp [hB]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Arc.of_adj {x y : V} (h : G.Adj x y) : Arc G f H x y :=
  ⟨[], List.nodup_nil, by simp, by simp [h]⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- 내부 꼭짓점이 모두 순환·H 밖인 걷기에서 호를 얻는다. -/
lemma arc_of_walk {x y : V} (p : G.Walk x y) (hxy : x ≠ y)
    (hoff : ∀ z ∈ p.support, z ≠ x → z ≠ y → (∀ t, f t ≠ z) ∧ z ∉ H) : Arc G f H x y := by
  classical
  set q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hsub : q.support ⊆ p.support := p.support_bypass_subset_support
  cases hqc : q with
  | nil => exact absurd rfl hxy
  | cons h q' =>
    obtain ⟨A, hA⟩ := walk_support_snoc q'
    have hsupp : q.support = x :: (A ++ [y]) := by rw [hqc]; simp [hA]
    have hnd : (x :: (A ++ [y])).Nodup := hsupp ▸ hq.support_nodup
    refine ⟨A, ?_, ?_, ?_⟩
    · exact ((List.nodup_cons.mp hnd).2).sublist (List.sublist_append_left _ _)
    · intro z hz
      have hzx : z ≠ x := fun e => (List.nodup_cons.mp hnd).1 (by simp [e ▸ hz])
      have hzy : z ≠ y := by
        intro e; subst e
        have := (List.nodup_cons.mp hnd).2
        rw [List.nodup_append] at this
        exact this.2.2 z hz z (by simp) rfl
      exact hoff z (hsub (by rw [hsupp]; simp [hz])) hzx hzy
    · rw [← hsupp]; exact q.isChain_adj_support

/-- 순환·H 밖. -/
def Off (f : ℕ → V) (H : Finset V) (z : V) : Prop := (∀ t, f t ≠ z) ∧ z ∉ H

/-- 구간 꼭짓점. -/
def IV (f : ℕ → V) (lo hi : ℕ) (y : V) : Prop := ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = y

/-- 구간에서 `Z` 를 피해 도달하는 꼭짓점. -/
def Reach (G : SimpleGraph V) (f : ℕ → V) (Z : Finset V) (lo hi : ℕ) (y : V) : Prop :=
  ∃ t, lo ≤ t ∧ t ≤ hi ∧ ∃ w : G.Walk (f t) y, ∀ v ∈ w.support, v ∉ Z

/-- 좋은 꼭짓점: 구간 위이거나, 구간에서 (시작점 외) Off 꼭짓점만 지나는 걷기의 끝. -/
def Good (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (lo hi : ℕ) (y : V) : Prop :=
  IV f lo hi y ∨ (Off f H y ∧ ∃ t, lo ≤ t ∧ t ≤ hi ∧
    ∃ p : G.Walk (f t) y, ∀ z ∈ p.support, z ≠ f t → Off f H z)

omit [DecidableRel G.Adj] in
/-- 구간을 떠나는 호가 모두 `Z` 에서 끝나면, `Z` 를 피해 도달하는 꼭짓점은 좋은 꼭짓점이다. -/
theorem reach_good (hC : Comp G f H) {lo hi : ℕ} (Z : Finset V)
    (hnoatt : ∀ t, lo ≤ t → t ≤ hi → ¬ Att G f H t)
    (hZ : ∀ t, lo ≤ t → t ≤ hi → ∀ y, (∃ t', f t' = y) → ¬ IV f lo hi y →
      Arc G f H (f t) y → y ∈ Z) {y : V} (hy : Reach G f Z lo hi y) : Good G f H lo hi y := by
  classical
  have step : ∀ y y', Good G f H lo hi y → G.Adj y y' → y' ∉ Z → Good G f H lo hi y' := by
    intro y y' hy hadj hy'Z
    by_cases hC' : ∃ t', f t' = y'
    · by_cases hIV : IV f lo hi y'
      · exact Or.inl hIV
      · exfalso
        rcases hy with ⟨t, ht1, ht2, rfl⟩ | ⟨hoff, t, ht1, ht2, p, hp⟩
        · exact hy'Z (hZ t ht1 ht2 y' hC' hIV (Arc.of_adj hadj))
        · have hne : f t ≠ y' := fun e => hIV ⟨t, ht1, ht2, e⟩
          refine hy'Z (hZ t ht1 ht2 y' hC' hIV (arc_of_walk (p.concat hadj) hne ?_))
          intro z hz hz1 hz2
          simp only [Walk.support_concat, List.mem_append] at hz
          rcases hz with hz | hz
          · exact hp z hz hz1
          · simp at hz; exact absurd hz hz2
    · by_cases hH' : y' ∈ H
      · exfalso
        rcases hy with ⟨t, ht1, ht2, rfl⟩ | ⟨hoff, -⟩
        · exact hnoatt t ht1 ht2 ⟨y', hH', hadj⟩
        · rcases hC.cl y' hH' y hadj.symm with h | ⟨t, ht⟩
          · exact hoff.2 h
          · exact hoff.1 t ht
      · have hoff' : Off f H y' := ⟨fun t e => hC' ⟨t, e⟩, hH'⟩
        right
        refine ⟨hoff', ?_⟩
        rcases hy with ⟨t, ht1, ht2, rfl⟩ | ⟨hoff, t, ht1, ht2, p, hp⟩
        · refine ⟨t, ht1, ht2, Walk.cons hadj Walk.nil, ?_⟩
          intro z hz hz1; simp at hz; rcases hz with rfl | rfl
          · exact absurd rfl hz1
          · exact hoff'
        · refine ⟨t, ht1, ht2, p.concat hadj, ?_⟩
          intro z hz hz1
          simp only [Walk.support_concat, List.mem_append] at hz
          rcases hz with hz | hz
          · exact hp z hz hz1
          · simp at hz; subst hz; exact hoff'
  have walk_good : ∀ {a b : V} (w : G.Walk a b), Good G f H lo hi a →
      (∀ v ∈ w.support, v ∉ Z) → Good G f H lo hi b := by
    intro a b w
    induction w with
    | nil => intro h _; exact h
    | cons hadj p ih =>
      intro ha hw
      exact ih (step _ _ ha hadj (hw _ (by simp))) (fun v hv => hw v (by simp [hv]))
  obtain ⟨t, ht1, ht2, w, hw⟩ := hy
  exact walk_good w (Or.inl ⟨t, ht1, ht2, rfl⟩) hw

omit [DecidableRel G.Adj] in
lemma Good.not_mem_H (hC : Comp G f H) {lo hi : ℕ} {y : V} (hy : Good G f H lo hi y) : y ∉ H := by
  rcases hy with ⟨t', -, -, e⟩ | ⟨hoff, -⟩
  · exact fun h => hC.off y h t' e
  · exact hoff.2

/-- 구간에서 `Z` 를 피해 닿는 꼭짓점들의 Finset. -/
noncomputable def ReachSet (G : SimpleGraph V) (f : ℕ → V) (Z : Finset V) (lo hi : ℕ) :
    Finset V := by
  classical exact Finset.univ.filter (fun y => y ∉ Z ∧ Reach G f Z lo hi y)

omit [DecidableRel G.Adj] in
lemma mem_ReachSet {Z : Finset V} {lo hi : ℕ} {y : V} :
    y ∈ ReachSet G f Z lo hi ↔ y ∉ Z ∧ Reach G f Z lo hi y := by
  classical
  unfold ReachSet; simp

omit [DecidableRel G.Adj] in
lemma ReachSet.closed {Z : Finset V} {lo hi : ℕ} :
    ∀ a ∈ ReachSet G f Z lo hi, ∀ b, G.Adj a b → b ∉ Z → b ∈ ReachSet G f Z lo hi := by
  intro a ha b hab hbZ
  obtain ⟨haZ, t, ht1, ht2, w, hw⟩ := mem_ReachSet.mp ha
  refine mem_ReachSet.mpr ⟨hbZ, t, ht1, ht2, w.concat hab, ?_⟩
  intro v hv
  simp only [Walk.support_concat, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hw v hv
  · simp at hv; subst hv; exact hbZ

omit [DecidableRel G.Adj] in
lemma ReachSet.start {Z : Finset V} {lo hi : ℕ} (hlohi : lo ≤ hi) (hloZ : f lo ∉ Z) :
    f lo ∈ ReachSet G f Z lo hi := by
  refine mem_ReachSet.mpr ⟨hloZ, lo, le_rfl, hlohi, Walk.nil, ?_⟩
  intro v hv; simp at hv; subst hv; exact hloZ

omit [DecidableRel G.Adj] in
/-- 분리집합 모순. -/
theorem sep_contra (hC : Comp G f H) {k lo hi : ℕ} (hK : KSep G k) (Z : Finset V)
    (hcard : Z.card + 1 ≤ k) {z0 : V} (hz0 : z0 ∈ H) (hZH : ∀ y ∈ Z, y ∉ H)
    (hlohi : lo ≤ hi) (hloZ : f lo ∉ Z)
    (hnoatt : ∀ t, lo ≤ t → t ≤ hi → ¬ Att G f H t)
    (hZ : ∀ t, lo ≤ t → t ≤ hi → ∀ y, (∃ t', f t' = y) → ¬ IV f lo hi y →
      Arc G f H (f t) y → y ∈ Z) : False := by
  refine hK Z hcard (ReachSet G f Z lo hi) ?_ ReachSet.closed ⟨f lo, ReachSet.start hlohi hloZ⟩
    z0 (fun h => hZH z0 h hz0) ?_
  · intro a ha; exact (mem_ReachSet.mp ha).1
  · intro hX
    exact (reach_good hC Z hnoatt hZ (mem_ReachSet.mp hX).2).not_mem_H hC hz0

end OMA.BJ

/- ===== OursBJDefs ===== -/
/-!
# BJ 정의: 부착 첨자열, 확장 첨자, 독립수·1-강인, 1-강인 단계

Bigalke–Jung, Monatsh. Math. 88 (1979) 195–210, §4 의 Lemma 8～14 를
`OursBJBase`/`OursBJ1` 의 표현(`Cy`, `Comp`, `Arc`) 위에 옮긴다.

첨자 규약 (노트 `2026-12-09(14)-199-AFGH.md` §12～13):
* 부착 첨자 `s 0 < s 1 < … < s r = s 0 + c`, 확장 첨자 `S i = s (i % r) + c * (i / r)`.
* `v i = f (S i)`, `u i = f (S i + 1)`, `w i = f (S (i+1) - 1)`, `len i = S (i+1) - S i - 1`.
* 원문의 첨자 1 은 여기서 `a`, 원문의 첨자 `k` (≠ 1) 는 `a + d` (`1 ≤ d < r`) 로 쓴다.

원문 보완 (노트 §13 ⚠):
* (b) L5 는 `u a = w a ∨ Arc (u a) (w a)` 형으로 일반화 (`UW`).
* (c) L9(II) 의 분리집합은 `{u₁, w₁}` 판으로 (증명 안에서).
* (d) L12 는 `G.Adj` (변) 기준으로 진술하고, 증명에서 다른 성분 쪽 이웃을 따로 처리.
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}

/-- 성분 `H` 의 부착 첨자 열. -/
structure AttSeq (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (c : ℕ) (s : ℕ → ℕ)
    (r : ℕ) : Prop where
  two : 2 ≤ r
  gap : ∀ i < r, s i + 2 ≤ s (i + 1)
  wrap : s r = s 0 + c
  att : ∀ i < r, Att G f H (s i)
  only : ∀ t, s 0 ≤ t → t < s 0 + c → Att G f H t → ∃ i < r, s i = t

/-- 확장 첨자. -/
def SS (c : ℕ) (s : ℕ → ℕ) (r : ℕ) (i : ℕ) : ℕ := s (i % r) + c * (i / r)

section defs
variable (c : ℕ) (f : ℕ → V) (s : ℕ → ℕ) (r : ℕ)
def vv (i : ℕ) : V := f (SS c s r i)
def uu (i : ℕ) : V := f (SS c s r i + 1)
def ww (i : ℕ) : V := f (SS c s r (i + 1) - 1)
/-- `p_i`: `u_i` 의 후속점. -/
def pp (i : ℕ) : V := f (SS c s r i + 2)
/-- `q_i`: `w_i` 의 선행점. -/
def qq (i : ℕ) : V := f (SS c s r (i + 1) - 2)
def len (i : ℕ) : ℕ := SS c s r (i + 1) - SS c s r i - 1
end defs

/-- 독립수 상한. -/
def AlphaLe (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ m

/-- 1-강인: 비지 않은 `T` 를 빼서 `|T|+1` 개의 (닫힌, 서로소, 비지 않은) 덩어리가 생기지 않는다. -/
def Tough1 (G : SimpleGraph V) : Prop :=
  ∀ T : Finset V, T.Nonempty → ∀ Xs : Fin (T.card + 1) → Finset V,
    (∀ i, (Xs i).Nonempty) → (∀ i, Disjoint (Xs i) T) →
    (∀ i j, i ≠ j → Disjoint (Xs i) (Xs j)) →
    (∀ i, ∀ a ∈ Xs i, ∀ b, G.Adj a b → b ∉ T → b ∈ Xs i) → False

/-- `x` 에서 구간 `L_i` 의 어떤 점으로 가는 호. -/
def ArcSeg (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (c : ℕ) (s : ℕ → ℕ) (r : ℕ)
    (x : V) (i : ℕ) : Prop :=
  ∃ t, SS c s r i < t ∧ t < SS c s r (i + 1) ∧ Arc G f H x (f t)

/-- 보완 (b): `u a = w a` 또는 호 `u a – w a`. -/
def UW (G : SimpleGraph V) (f : ℕ → V) (H : Finset V) (c : ℕ) (s : ℕ → ℕ) (r a : ℕ) : Prop :=
  uu c f s r a = ww c f s r a ∨ Arc G f H (uu c f s r a) (ww c f s r a)

variable {s : ℕ → ℕ} {r : ℕ}

/-! ## 첨자 산술 -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AttSeq.SS_succ (hS : AttSeq G f H c s r) (i : ℕ) : SS c s r i + 2 ≤ SS c s r (i + 1) := by
  have hr : 0 < r := by have := hS.two; omega
  unfold SS
  have hlt : i % r < r := Nat.mod_lt _ hr
  rcases Nat.lt_or_ge (i % r + 1) r with h | h
  · have h1 : (i + 1) % r = i % r + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < r by have := hS.two; omega)]
      exact Nat.mod_eq_of_lt h
    have h2 : (i + 1) / r = i / r := by
      have := Nat.div_add_mod (i + 1) r; have := Nat.div_add_mod i r
      nlinarith [h1]
    rw [h1, h2]; have := hS.gap (i % r) hlt; omega
  · have he : i % r + 1 = r := by omega
    have h1 : (i + 1) % r = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < r by have := hS.two; omega), he, Nat.mod_self]
    have h2 : (i + 1) / r = i / r + 1 := by
      have := Nat.div_add_mod (i + 1) r; have := Nat.div_add_mod i r
      rw [h1] at *; nlinarith [he]
    rw [h1, h2, Nat.mul_succ]
    have := hS.gap (i % r) hlt; rw [he, hS.wrap] at this; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AttSeq.SS_mono (hS : AttSeq G f H c s r) {i j : ℕ} (h : i ≤ j) :
    SS c s r i + 2 * (j - i) ≤ SS c s r j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih => have := hS.SS_succ j; rw [show j + 1 - i = (j - i) + 1 by omega]; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AttSeq.SS_add_r (hS : AttSeq G f H c s r) (i : ℕ) : SS c s r (i + r) = SS c s r i + c := by
  have hr : 0 < r := by have := hS.two; omega
  unfold SS
  rw [Nat.add_mod_right, Nat.add_div_right _ hr, Nat.mul_succ]; omega



/-! ## 1-강인성 단계 (L8 단계 1 의 핵심) -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AttSeq.s_mono (hS : AttSeq G f H c s r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) :
    s i + 2 * (j - i) ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := hS.gap j (by omega); have := ih (by omega)
    rw [show j + 1 - i = (j - i) + 1 by omega]; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- 창 안의 첨자는 어떤 `[s i, s (i+1))` 에 든다. -/
lemma AttSeq.locate (hS : AttSeq G f H c s r) {t : ℕ} (h1 : s 0 ≤ t) (h2 : t < s 0 + c) :
    ∃ i < r, s i ≤ t ∧ t < s (i + 1) := by
  classical
  have hr : r ≤ r := le_rfl
  -- 마지막으로 s i ≤ t 인 i
  have hex : ∃ i, i < r ∧ s i ≤ t := ⟨0, by have := hS.two; omega, h1⟩
  set i := Nat.findGreatest (fun i => i < r ∧ s i ≤ t) r with hidef
  have hi : i < r ∧ s i ≤ t := by
    obtain ⟨i0, hi0, hi0t⟩ := hex
    exact Nat.findGreatest_spec (P := fun i => i < r ∧ s i ≤ t) (m := i0) (by omega) ⟨hi0, hi0t⟩
  refine ⟨i, hi.1, hi.2, ?_⟩
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_ge (i + 1) r with h | h
  · have := Nat.le_findGreatest (P := fun i => i < r ∧ s i ≤ t) (m := i + 1) (Nat.le_of_lt h) ⟨h, hle⟩
    rw [← hidef] at this; omega
  · have : i + 1 = r := by omega
    rw [this, hS.wrap] at hle; omega

omit [DecidableRel G.Adj] in
/-- **1-강인성 단계.** 서로 다른 구간 사이에 호가 없으면 `G − V` 가 `r+1` 덩어리가 되어 모순. -/
theorem tough_step (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hT : Tough1 G)
    (hH : H.Nonempty)
    (hsep : ∀ i < r, ∀ j < r, i ≠ j → ∀ t t', s i < t → t < s (i + 1) → s j < t' →
      t' < s (j + 1) → ¬ Arc G f H (f t) (f t')) : False := by
  classical
  have hr2 := hS.two
  have hsr : ∀ i ≤ r, s 0 + 2 * i ≤ s i := fun i hi => by simpa using hS.s_mono (Nat.zero_le i) hi
  have hsle : ∀ i ≤ r, s i ≤ s 0 + c := fun i hi => by
    have := hS.s_mono hi le_rfl; rw [hS.wrap] at this; omega
  let Vs : Finset V := (Finset.range r).image (fun i => f (s i))
  -- 창 안의 서로 다른 첨자는 서로 다른 꼭짓점
  have win : ∀ x y, s 0 ≤ x → x < s 0 + c → s 0 ≤ y → y < s 0 + c → x ≠ y → f x ≠ f y :=
    fun x y h1 h2 h3 h4 hne => hD.ne_of_window h1 h2 h3 h4 hne
  have hVcard : Vs.card = r := by
    rw [Finset.card_image_of_injOn]; · simp
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    have := hS.s_mono (show min i j ≤ max i j by omega) (by omega)
    exact win (s i) (s j) (by have := hsr i (by omega); omega) (by
      have := hS.s_mono (show i ≤ r - 1 by omega) (by omega)
      have := hsle r le_rfl; have := hS.gap (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega, hS.wrap] at this; omega)
      (by have := hsr j (by omega); omega) (by
      have := hS.s_mono (show j ≤ r - 1 by omega) (by omega)
      have := hS.gap (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega, hS.wrap] at this; omega)
      (by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := hS.s_mono h.le (show j ≤ r by omega)
          omega
        · have := hS.s_mono h.le (show i ≤ r by omega)
          omega) hij
  -- 창 사실
  have hsw : ∀ j < r, s 0 ≤ s j ∧ s j + 2 ≤ s 0 + c := by
    intro j hj
    have := hS.s_mono (show 0 ≤ j by omega) (show j ≤ r by omega)
    have := hS.s_mono (show j + 1 ≤ r by omega) le_rfl
    have := hS.gap j hj; rw [hS.wrap] at *; omega
  have hlt : ∀ i j, i < j → j ≤ r → s i + 2 ≤ s j := by
    intro i j hij hj; have := hS.s_mono hij.le hj; omega
  have mem_Vs : ∀ y, y ∈ Vs ↔ ∃ j < r, f (s j) = y := by
    intro y; simp [Vs]
  -- 순환 위 꼭짓점을 창 안 첨자로
  have toWin : ∀ t', ∃ t'', s 0 ≤ t'' ∧ t'' < s 0 + c ∧ f t'' = f t' := by
    intro t'
    obtain ⟨t1, h1, h2, h3⟩ := hD.exists_window (s 0 + c - 1) t'
    have hc3 := hD.three
    refine ⟨t1 - c, by omega, by omega, ?_⟩
    rw [← h3, hD.shift (show t1 = t1 - c + c by omega)]
  -- (a) 구간 안에는 부착점이 없다
  have noatt : ∀ i < r, ∀ t, s i < t → t < s (i + 1) → ¬ Att G f H t := by
    intro i hi t h1 h2 hatt
    have hw := hsw i hi
    have h3 : t < s 0 + c := by
      have := hS.s_mono (show i + 1 ≤ r by omega) le_rfl; rw [hS.wrap] at this; omega
    obtain ⟨j, hj, rfl⟩ := hS.only t (by omega) h3 hatt
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · rcases Nat.lt_or_ge j i with h' | h'
      · have := hlt j i h' (by omega); omega
      · have : j = i := by omega
        subst this; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := hlt (i + 1) j h' (by omega); omega
  -- (c) 구간 i 를 떠나는 호는 Vs 에서 끝난다
  have hZ : ∀ i < r, ∀ t, s i + 1 ≤ t → t ≤ s (i + 1) - 1 → ∀ y, (∃ t', f t' = y) →
      ¬ IV f (s i + 1) (s (i + 1) - 1) y → Arc G f H (f t) y → y ∈ Vs := by
    intro i hi t h1 h2 y ⟨t', ht'⟩ hIV harc
    obtain ⟨t'', w1, w2, hft⟩ := toWin t'
    rw [ht'] at hft
    obtain ⟨j, hj, hj1, hj2⟩ := hS.locate w1 w2
    rcases Nat.eq_or_lt_of_le hj1 with e | hlt'
    · exact (mem_Vs y).mpr ⟨j, hj, by rw [e]; exact hft⟩
    · by_cases hji : j = i
      · subst hji; exact absurd ⟨t'', by omega, by omega, hft⟩ hIV
      · have hgi := hS.gap i hi
        exact absurd (hft ▸ harc) (hsep i hi j hj (Ne.symm hji) t t'' (by omega) (by omega) hlt' hj2)
  -- 덩어리
  let X : ℕ → Finset V := fun i => ReachSet G f Vs (s i + 1) (s (i + 1) - 1)
  have goodX : ∀ i < r, ∀ y ∈ X i, Good G f H (s i + 1) (s (i + 1) - 1) y := by
    intro i hi y hy
    exact reach_good hC Vs (fun t h1 h2 => noatt i hi t (by omega)
      (by have := hS.gap i hi; omega)) (hZ i hi) (mem_ReachSet.mp hy).2
  have disjXX : ∀ i < r, ∀ j < r, i < j → Disjoint (X i) (X j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have gi := goodX i hi y hyi
    have gj := goodX j hj y hyj
    have hgi := hS.gap i hi; have hgj := hS.gap j hj
    have hij2 : s (i + 1) ≤ s j := by
      rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with e | h
      · rw [e]
      · have := hlt _ _ h (by omega); omega
    have hwi := hsw i hi; have hwj := hsw j hj
    have hj1 : s (j + 1) ≤ s 0 + c := by
      have := hS.s_mono (show j + 1 ≤ r by omega) le_rfl; rw [hS.wrap] at this; omega
    rcases gi with ⟨t1, a1, a2, e1⟩ | ⟨off1, t1, a1, a2, p1, hp1⟩ <;>
      rcases gj with ⟨t2, b1, b2, e2⟩ | ⟨off2, t2, b1, b2, p2, hp2⟩
    · exact win t1 t2 (by omega) (by omega) (by omega) (by omega) (by omega) (e1.trans e2.symm)
    · exact off2.1 t1 e1
    · exact off1.1 t2 e2
    · have hne : f t1 ≠ f t2 := win t1 t2 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine hsep i hi j hj (by omega) t1 t2 (by omega) (by omega) (by omega) (by omega)
        (arc_of_walk (p1.append p2.reverse) hne ?_)
      intro z hz hz1 hz2
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz | hz
      · exact hp1 z hz hz1
      · exact hp2 z hz hz2
  have hVne : Vs.Nonempty := ⟨f (s 0), (mem_Vs _).mpr ⟨0, by omega, rfl⟩⟩
  let Xs : Fin (Vs.card + 1) → Finset V := fun k => if k.val < r then X k.val else H
  refine hT Vs hVne Xs ?_ ?_ ?_ ?_
  · -- 비지 않음
    intro k
    by_cases hk : k.val < r
    · simp only [Xs, hk, if_true]
      have hg := hS.gap k.val hk
      refine ⟨_, ReachSet.start (by omega) ?_⟩
      intro hmem
      obtain ⟨j, hj, e⟩ := (mem_Vs _).mp hmem
      have hwk := hsw k.val hk; have hwj := hsw j hj
      have hk1 : s (k.val + 1) ≤ s 0 + c := by
        have := hS.s_mono (show k.val + 1 ≤ r by omega) le_rfl; rw [hS.wrap] at this; omega
      refine win (s j) (s k.val + 1) (by omega) (by omega) (by omega) (by omega) ?_ e
      intro e'
      rcases Nat.lt_or_ge j (k.val + 1) with h | h
      · rcases Nat.lt_or_ge j k.val with h' | h'
        · have := hlt j k.val h' (by omega); omega
        · have : j = k.val := by omega
          rw [this] at e'; omega
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · rw [← h'] at e'; omega
        · have := hlt (k.val + 1) j h' (by omega); omega
    · simp only [Xs, hk, if_false]; exact hH
  · -- T 와 서로소
    intro k
    by_cases hk : k.val < r
    · simp only [Xs, hk, if_true]
      rw [Finset.disjoint_left]; intro y hy; exact (mem_ReachSet.mp hy).1
    · simp only [Xs, hk, if_false]
      rw [Finset.disjoint_left]; intro y hy hyV
      obtain ⟨j, -, e⟩ := (mem_Vs _).mp hyV
      exact hC.off y hy (s j) e
  · -- 쌍마다 서로소
    intro k k' hkk'
    have hkv : k.val ≠ k'.val := fun e => hkk' (Fin.ext e)
    by_cases hk : k.val < r <;> by_cases hk' : k'.val < r
    · simp only [Xs, hk, hk', if_true]
      rcases Nat.lt_or_gt_of_ne hkv with h | h
      · exact disjXX _ hk _ hk' h
      · exact (disjXX _ hk' _ hk h).symm
    · simp only [Xs, hk, hk', if_true, if_false]
      rw [Finset.disjoint_left]; intro y hy hyH
      exact (goodX _ hk y hy).not_mem_H hC hyH
    · simp only [Xs, hk, hk', if_true, if_false]
      rw [Finset.disjoint_left]; intro y hyH hy
      exact (goodX _ hk' y hy).not_mem_H hC hyH
    · exfalso
      have h1 : k.val < Vs.card + 1 := k.isLt
      have h2 : k'.val < Vs.card + 1 := k'.isLt
      omega
  · -- 닫힘
    intro k
    by_cases hk : k.val < r
    · simp only [Xs, hk, if_true]; exact ReachSet.closed
    · simp only [Xs, hk, if_false]
      intro a ha b hab hbV
      rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
      · exact h
      · exfalso
        obtain ⟨t'', w1, w2, e⟩ := toWin t
        obtain ⟨j, hj, hjt⟩ := hS.only t'' w1 w2 ⟨a, ha, by rw [e]; exact hab.symm⟩
        exact hbV ((mem_Vs _).mpr ⟨j, hj, by rw [hjt, e]⟩)

end OMA.BJ

/- ===== OursBJ4567 ===== -/
/-!
# BJ 4～7 (leanprep 담당): OursBJ8 진술을 OursBJ1～3 결과로 채운다

다리: `AttSeq` (유한 첨자 s 0 … s r, 확장 첨자 `SS`) ⇒ `PAttSeq c r (SS c s r)` (주기형).
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

lemma att_add_mul (hD : Cy G c f) {t : ℕ} (h : Att G f H t) (k : ℕ) : Att G f H (t + c * k) := by
  obtain ⟨z, hz, hadj⟩ := h
  exact ⟨z, hz, by rw [hD.per']; exact hadj⟩

lemma att_sub_mul (hD : Cy G c f) {t k : ℕ} (hk : c * k ≤ t) (h : Att G f H t) :
    Att G f H (t - c * k) := by
  obtain ⟨z, hz, hadj⟩ := h
  exact ⟨z, hz, by rw [← hD.per' (t - c * k) k, Nat.sub_add_cancel hk]; exact hadj⟩

/-- SS 의 한 걸음: i = q r + m 이면 SS i = s m + c q, SS (i+1) = s (m+1) + c q. -/
lemma SS_split (hS : AttSeq G f H c s r) (i : ℕ) :
    SS c s r i = s (i % r) + c * (i / r) ∧ SS c s r (i + 1) = s (i % r + 1) + c * (i / r) := by
  have hr : 0 < r := by have := hS.two; omega
  have hr2 := hS.two
  refine ⟨rfl, ?_⟩
  unfold SS
  have hm := Nat.mod_lt i hr
  rcases Nat.lt_or_ge (i % r + 1) r with h | h
  · have e1 : (i + 1) % r = i % r + 1 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt h]
    have e2 : (i + 1) / r = i / r := by
      have := Nat.div_add_mod (i + 1) r
      have := Nat.div_add_mod i r
      rw [e1] at *
      have : r * ((i + 1) / r) = r * (i / r) := by omega
      exact Nat.eq_of_mul_eq_mul_left hr this
    rw [e1, e2]
  · have hmr : i % r + 1 = r := by omega
    have e1 : (i + 1) % r = 0 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), hmr, Nat.mod_self]
    have e2 : (i + 1) / r = i / r + 1 := by
      have := Nat.div_add_mod (i + 1) r
      have := Nat.div_add_mod i r
      rw [e1] at *
      have : r * ((i + 1) / r) = r * (i / r + 1) := by rw [Nat.mul_succ]; omega
      exact Nat.eq_of_mul_eq_mul_left hr this
    rw [e1, e2, hmr, hS.wrap, Nat.mul_succ]
    omega

/-- **다리**: 유한 부착 첨자열의 확장 첨자는 주기형 부착 첨자열. -/
lemma AttSeq.toP (hD : Cy G c f) (hS : AttSeq G f H c s r) : PAttSeq G f H c r (SS c s r) where
  r1 := by have := hS.two; omega
  mono i := by have := hS.SS_succ i; omega
  per i := hS.SS_add_r i
  att i := by
    have hr : 0 < r := by have := hS.two; omega
    exact att_add_mul hD (hS.att _ (Nat.mod_lt i hr)) _
  free i t h1 h2 hatt := by
    have hr : 0 < r := by have := hS.two; omega
    obtain ⟨e1, e2⟩ := SS_split hS i
    rw [e1] at h1; rw [e2] at h2
    have hm := Nat.mod_lt i hr
    have hatt' := att_sub_mul hD (k := i / r) (by omega) hatt
    have lo := hS.s_mono (Nat.zero_le (i % r)) hm.le
    have hi := hS.s_mono (show i % r + 1 ≤ r by omega) le_rfl
    rw [hS.wrap] at hi
    obtain ⟨j, hj, hjt⟩ := hS.only (t - c * (i / r)) (by omega) (by omega) hatt'
    rcases lt_trichotomy j (i % r) with h | rfl | h
    · have := hS.s_mono h.le hm.le; omega
    · omega
    · have := hS.s_mono (show i % r + 1 ≤ j by omega) hj.le; omega

lemma AlphaLe.toP (hα : AlphaLe G (r + 1)) :
    ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1 := by
  intro I hI
  apply hα I
  intro x hx y hy hxy
  by_cases h : x = y
  · subst h; exact G.loopless.irrefl x hxy
  · exact hI x hx y hy h hxy

/-! ## L4 (5): 독립집합 셈 -/

section L4P
variable {s : ℕ → ℕ}

/-- L4_step 의 claim 을 밖으로: 호 f t – w₀ 이면 f (t+1) 은 다른 w_j 와 이웃하지 않는다. -/
lemma wplus_not_w (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    {t : ℕ} (ht1 : s 0 + 1 ≤ t) (ht2 : t + 2 < s 1)
    (harc : Arc G f H (f t) (f (s 1 - 1))) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < r) :
    ¬ G.Adj (f (t + 1)) (f (s (j + 1) - 1)) := by
  intro hadj
  have hper := hS.per 0
  have hlt : s 1 < s (j + 1) := hS.lt (by omega)
  have hle : s (j + 1) ≤ s (0 + r) := hS.le (by omega)
  have hg := hS.gap hD hC 0
  simp only [Nat.zero_add] at hper hle hg
  exact L2_WW hD hC (a := t) (p := s 1 - 1) (q := s (j + 1) - 1) (by omega)
    (by omega) (by omega)
    (by rw [show s 1 - 1 + 1 = s 1 by omega]; exact hS.att _)
    (by rw [show s (j + 1) - 1 + 1 = s (j + 1) by omega]; exact hS.att _)
    harc.symm (arc_of_adj hadj.symm)

/-- 셈: 순환 위 독립집합 X 가 h 와 w₁ … w_{r-1} 모두와 이웃하지 않으면 |X| ≤ 1. -/
lemma indep_with_W (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    {h0 : V} (hh0 : h0 ∈ H) (X : Finset V) (hXc : ∀ x ∈ X, ∃ t, f t = x)
    (hXi : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ G.Adj x y) (hXh : ∀ x ∈ X, ¬ G.Adj x h0)
    (hXW : ∀ x ∈ X, ∀ j, 1 ≤ j → j < r → x ≠ f (s (j + 1) - 1) ∧ ¬ G.Adj x (f (s (j + 1) - 1))) :
    X.card ≤ 1 := by
  let W := (Finset.Ico 1 r).image (fun j => f (s (j + 1) - 1))
  have hg := hS.gap hD hC 0
  have hper := hS.per 0
  simp only [Nat.zero_add] at hg hper
  have posW : ∀ j < r, s 1 - 1 ≤ s (j + 1) - 1 ∧ s (j + 1) - 1 < s 0 + c := by
    intro j hj
    have := hS.le (show 1 ≤ j + 1 by omega)
    have := hS.le (show j + 1 ≤ r by omega)
    rw [← hper]; omega
  have hWinj : Set.InjOn (fun j => f (s (j + 1) - 1)) (Finset.Ico 1 r : Set ℕ) := by
    intro j hj j' hj' he
    simp only [Finset.coe_Ico, Set.mem_Ico] at hj hj'
    by_contra hne
    have p1 := posW j hj.2
    have p2 := posW j' hj'.2
    have hs : s (j + 1) - 1 ≠ s (j' + 1) - 1 := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hS.lt (show j + 1 < j' + 1 by omega); have := hS.gap hD hC j; omega
      · have := hS.lt (show j' + 1 < j + 1 by omega); have := hS.gap hD hC j'; omega
    exact hD.ne_of_window (b := s 1 - 1) p1.1 (by omega) p2.1 (by omega) hs he
  have hWcard : W.card = r - 1 := by
    rw [Finset.card_image_of_injOn hWinj, Nat.card_Ico]
  have hdisj : Disjoint X W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hxW
    simp only [Finset.mem_Ico] at hj
    exact (hXW x hx j hj.1 hj.2).1 he.symm
  have hh_notin : h0 ∉ X ∪ W := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨t, ht⟩ := hXc h0 h; exact hC.off h0 hh0 t ht
    · obtain ⟨j, -, he⟩ := Finset.mem_image.mp h; exact hC.off h0 hh0 _ he
  have Wmem : ∀ y ∈ W, ∃ j, 1 ≤ j ∧ j < r ∧ y = f (s (j + 1) - 1) := by
    intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_Ico] at hj
    exact ⟨j, hj.1, hj.2, rfl⟩
  have WW : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' → ¬ G.Adj y y' := by
    intro y hy y' hy' hne
    obtain ⟨j, -, hj, rfl⟩ := Wmem y hy
    obtain ⟨j', -, hj', rfl⟩ := Wmem y' hy'
    rcases lt_trichotomy j j' with h | rfl | h
    · exact hS.w_w hD hC (i := j) (j := j') h (by omega)
    · exact absurd rfl hne
    · exact fun e => hS.w_w hD hC (i := j') (j := j) h (by omega) e.symm
  have hI := hα (insert h0 (X ∪ W)) ?_
  · rw [Finset.card_insert_of_notMem hh_notin, Finset.card_union_of_disjoint hdisj, hWcard] at hI
    have := hS.r1
    omega
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_union] at hx hy
  rcases hx with rfl | hx | hx <;> rcases hy with rfl | hy | hy
  · exact absurd rfl hxy
  · exact fun e => hXh y hy e.symm
  · obtain ⟨j, -, -, rfl⟩ := Wmem y hy; exact fun e => hS.w_not_adj hD hC j hh0 e.symm
  · exact hXh x hx
  · exact hXi x hx y hy hxy
  · obtain ⟨j, hj1, hj, rfl⟩ := Wmem y hy; exact (hXW x hx j hj1 hj).2
  · obtain ⟨j, -, -, rfl⟩ := Wmem x hx; exact hS.w_not_adj hD hC j hh0
  · obtain ⟨j, hj1, hj, rfl⟩ := Wmem x hx; exact fun e => (hXW y hy j hj1 hj).2 e.symm
  · exact WW x hx y hy hxy

/-- 내부 꼭짓점 f t 의 앞 꼭짓점은 w₀ 와 호로 이어진다 (호 A 또는 (4)). -/
lemma pred_arc_w (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    (harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) {t : ℕ} (ht1 : s 0 + 2 ≤ t) (ht2 : t + 2 ≤ s 1) :
    Arc G f H (f (t - 1)) (f (s 1 - 1)) := by
  rcases Nat.eq_or_lt_of_le ht1 with e | h
  · rw [← e, show s 0 + 2 - 1 = s 0 + 1 by omega]; exact harc
  · exact arc_of_adj (L4_w hD hC hS hα harc (t - 1) (by omega) (by omega))

/-- **L4 (5)** (첨자 0): C(u₀, w₀) 는 클리크. -/
theorem L4_clique (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    (harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) {t t' : ℕ}
    (ht1 : s 0 + 2 ≤ t) (ht2 : t + 2 ≤ s 1) (ht1' : s 0 + 2 ≤ t') (ht2' : t' + 2 ≤ s 1)
    (hne : t ≠ t') : G.Adj (f t) (f t') := by
  by_contra hno
  obtain ⟨h0, hh0, -⟩ := hS.att 0
  have hg := hS.gap hD hC 0
  have hper := hS.per 0
  simp only [Nat.zero_add] at hg hper
  have hc := hD.three
  have h1r := hS.le (show 1 ≤ r from hS.r1)
  have hft : f t ≠ f t' := hD.ne_of_window (b := s 0) (by omega) (by omega) (by omega) (by omega) hne
  -- 내부 점 성질
  have inner : ∀ u, s 0 + 2 ≤ u → u + 2 ≤ s 1 → ¬ G.Adj (f u) h0 ∧
      ∀ j, 1 ≤ j → j < r → f u ≠ f (s (j + 1) - 1) ∧ ¬ G.Adj (f u) (f (s (j + 1) - 1)) := by
    intro u hu1 hu2
    refine ⟨fun e => hS.not_att hD (i := 0) (by omega) (by simpa using (by omega : u < s 1))
      ⟨h0, hh0, e⟩, fun j hj1 hj => ⟨?_, ?_⟩⟩
    · have := hS.lt (show 1 < j + 1 by omega)
      have := hS.le (show j + 1 ≤ r by omega)
      exact hD.ne_of_window (b := s 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have := wplus_not_w hD hC hS (t := u - 1) (by omega) (by omega)
        (pred_arc_w hD hC hS hα harc hu1 hu2) hj1 hj
      have e : u - 1 + 1 = u := by omega
      rw [e] at this; exact this
  have := indep_with_W hD hC hS hα hh0 {f t, f t'} (by simp)
    (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hno
      · exact fun e => hno e.symm
      · exact absurd rfl hxy)
    (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (inner t ht1 ht2).1
      · exact (inner t' ht1' ht2').1)
    (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (inner t ht1 ht2).2
      · exact (inner t' ht1' ht2').2)
  rw [Finset.card_pair hft] at this
  omega

end L4P

end OMA.BJ

/- ===== OursBJ6 ===== -/
/-!
# BJ 6 (leanprep): 경로 조립 API 와 L4 (6)

* `PathL G l a b`: l 은 G 의 사슬이고 머리 a, 꼬리 b.
* L_0 해밀턴 경로 `ham_to_w`, `ham_to_u`: 내부 x 에서 w₀ / u₀ 까지 C[u₀, w₀] 를 모두 지나는 경로
  (내부가 한 점이면 호 A 를 지나므로 순환 밖 꼭짓점 Q 를 더 쓴다).
* `L4_noarc`: L4 (6), 첨자 0 판.
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-! ## 경로 조립 -/

def PathL (G : SimpleGraph V) (l : List V) (a b : V) : Prop :=
  l.IsChain G.Adj ∧ l.head? = some a ∧ l.getLast? = some b

lemma PathL.single (a : V) : PathL G [a] a a := ⟨List.isChain_singleton _, rfl, rfl⟩

lemma PathL.app {l m : List V} {a b x d : V} (p : PathL G l a b) (q : PathL G m x d)
    (h : G.Adj b x) : PathL G (l ++ m) a d := by
  refine ⟨List.IsChain.append p.1 q.1 ?_, ?_, ?_⟩
  · intro u hu w hw; rw [p.2.2] at hu; rw [q.2.1] at hw; cases hu; cases hw; exact h
  · simp [List.head?_append, p.2.1]
  · simp [List.getLast?_append, q.2.2]

lemma PathL.arc {l m A : List V} {a b x d : V} (p : PathL G l a b) (hA : ArcL G f H b x A)
    (q : PathL G m x d) : PathL G (l ++ (A ++ m)) a d := by
  cases A with
  | nil => simpa using p.app q (by simpa using hA.2.2)
  | cons a0 A' =>
    obtain ⟨aL, haL⟩ : ∃ aL, (a0 :: A').getLast? = some aL :=
      ⟨_, List.getLast?_eq_getLast (by simp)⟩
    have pA : PathL G (a0 :: A') a0 aL := ⟨hA.chain, rfl, haL⟩
    exact p.app (pA.app q (hA.last aL haL)) (hA.head a0 rfl)

lemma PathL.up0 (hD : Cy G c f) (t k : ℕ) : PathL G (up f t (k + 1)) (f t) (f (t + k)) :=
  ⟨chain_up hD _ _, up_head _ _, up_last _ _⟩

lemma PathL.dn0 (hD : Cy G c f) (t k : ℕ) : PathL G (dn f t (k + 1)) (f (t + k)) (f t) :=
  ⟨chain_dn hD _ _, dn_head _ _, dn_last _ _⟩

lemma PathL.close_arc {l B : List V} {x y : V} (p : PathL G l x y) (hB : ArcL G f H x y B) :
    CL G (l ++ B.reverse) := by
  have hB' := hB.symm
  refine ⟨?_, ?_⟩
  · cases B with
    | nil => simpa using p.1
    | cons b0 B' =>
      refine List.IsChain.append p.1 hB'.chain ?_
      intro u hu w hw; rw [p.2.2] at hu; cases hu; exact hB'.head w hw
  · intro u hu w hw
    have hh : (l ++ B.reverse).head? = some x := by simp [List.head?_append, p.2.1]
    rw [hh] at hw; cases hw
    exact hB'.closing p.2.2 u hu

lemma PathL.ne_nil {l : List V} {a b : V} (p : PathL G l a b) : l ≠ [] := by
  intro h; subst h; simp [PathL] at p

lemma PathL.ofUp (hD : Cy G c f) {t k e : ℕ} (hk : 1 ≤ k) (he : e = t + k - 1) :
    PathL G (up f t k) (f t) (f e) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [he, show t + (k + 1) - 1 = t + k by omega]; exact PathL.up0 hD t k

lemma PathL.ofDn (hD : Cy G c f) {t k e : ℕ} (hk : 1 ≤ k) (he : e = t + k - 1) :
    PathL G (dn f t k) (f e) (f t) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [he, show t + (k + 1) - 1 = t + k by omega]; exact PathL.dn0 hD t k

lemma rsplit {a n m b : ℕ} (k : ℕ) (h1 : n = k + m) (h2 : b = a + k) :
    List.range' a n = List.range' a k ++ List.range' b m := by
  subst h1 h2; exact List.range'_append_1.symm

lemma range'_cat4 {a b2 b3 b4 n n1 n2 n3 n4 : ℕ} (h2 : b2 = a + n1) (h3 : b3 = b2 + n2)
    (h4 : b4 = b3 + n3) (hn : n = n1 + n2 + n3 + n4) :
    List.range' a n = List.range' a n1 ++ (List.range' b2 n2 ++ (List.range' b3 n3 ++
      List.range' b4 n4)) := by
  subst h2 h3 h4 hn
  rw [Nat.add_assoc, Nat.add_assoc, ← List.range'_append_1, ← List.range'_append_1,
    ← List.range'_append_1]
  try simp [Nat.add_assoc]

lemma count_dn (w : V) (a k : ℕ) : (dn f a k).count w = ((List.range' a k).map f).count w := by
  simp [dn, List.count_reverse]

lemma count_up (w : V) (a k : ℕ) : (up f a k).count w = ((List.range' a k).map f).count w := rfl

lemma single_eq (t : ℕ) : [f t] = (List.range' t 1).map f := by simp

/-! ## 재배선 마무리 도구 -/

/-- H 를 지나는 경로: 부착 위치 p 에서 q 로. -/
lemma hpath (hC : Comp G f H) {p q : ℕ} (hp : Att G f H p) (hq : Att G f H q) :
    ∃ X x0 xL, PathL G X x0 xL ∧ G.Adj (f p) x0 ∧ G.Adj xL (f q) ∧ X.Nodup ∧
      (∀ z ∈ X, z ∈ H) ∧ X ≠ [] := by
  obtain ⟨z, hz, h1⟩ := hp
  obtain ⟨z', hz', h2⟩ := hq
  obtain ⟨X, hX⟩ := hC.conn z hz z' hz'
  exact ⟨X, z, z', ⟨hX.2.1, hX.2.2.2.1, hX.2.2.2.2⟩, h1, h2.symm, hX.1, hX.2.2.1,
    by rintro rfl; simp [HP] at hX⟩

/-- 재배선 모순: 첨자가 창 하나를 정확히 덮고 순환 밖 꼭짓점이 하나 이상이면 더 긴 순환. -/
lemma finish (hD : Cy G c f) {l O : List V} {I : List ℕ} (b : ℕ) (hperm : l.Perm (O ++ I.map f))
    (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : I.Perm (List.range' b c)) (hne : O ≠ []) : False := by
  have := reroute hD l O I b hperm hcl hO hOff
    (fun i hi => by have := hI.mem_iff.mp hi; simp at this; omega)
    (hI.nodup_iff.mpr List.nodup_range')
  rw [hI.length_eq, List.length_range'] at this
  have := List.length_pos_iff.mpr hne
  omega

/-- 재배선 모순 (일반형): 첨자 n 개 (n ≤ c) 와 순환 밖 꼭짓점 합이 c 를 넘으면 모순. -/
lemma finish' (hD : Cy G c f) {l O : List V} {I : List ℕ} (b n : ℕ)
    (hperm : l.Perm (O ++ I.map f)) (hcl : CL G l) (hO : O.Nodup) (hOff : ∀ x ∈ O, ∀ t, f t ≠ x)
    (hI : I.Perm (List.range' b n)) (hn : n ≤ c) (hlen : c < O.length + n) : False := by
  have := reroute hD l O I b hperm hcl hO hOff
    (fun i hi => by have := hI.mem_iff.mp hi; simp at this; omega)
    (hI.nodup_iff.mpr List.nodup_range')
  rw [hI.length_eq, List.length_range'] at this
  omega

/-- 세 순환 밖 목록 Q, X (⊆ H), B 를 이은 것의 중복 없음과 순환 밖. -/
lemma O_ok {Q X B : List V} (hC : Comp G f H) (hQ : Q.Nodup) (hX : X.Nodup) (hB : B.Nodup)
    (hQo : ∀ z ∈ Q, (∀ t, f t ≠ z) ∧ z ∉ H) (hXH : ∀ z ∈ X, z ∈ H)
    (hBo : ∀ z ∈ B, (∀ t, f t ≠ z) ∧ z ∉ H) (hQB : ∀ z ∈ Q, z ∉ B) :
    (Q ++ (X ++ B)).Nodup ∧ ∀ x ∈ Q ++ (X ++ B), ∀ t, f t ≠ x := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨hQ, ⟨hX, hB, fun a ha b hb hab => (hBo b hb).2 (hab ▸ hXH a ha)⟩, ?_⟩
    intro a ha b hb hab; subst hab
    rcases List.mem_append.mp hb with hb | hb
    · exact (hQo a ha).2 (hXH a hb)
    · exact hQB a ha hb
  · intro x hx t
    rcases List.mem_append.mp hx with hx | hx
    · exact (hQo x hx).1 t
    rcases List.mem_append.mp hx with hx | hx
    · exact hC.off x (hXH x hx) t
    · exact (hBo x hx).1 t

/-- U 쪽 셈: f m 이 h 와 이웃하지 않고 u₁ … u_r 가 아니면 어떤 u_j 와 이웃. -/
lemma exists_u_adj (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    {h0 : V} (hh0 : h0 ∈ H) {m : ℕ} (hmh : ¬ G.Adj (f m) h0)
    (hmU : ∀ j, 1 ≤ j → j ≤ r → f m ≠ f (s j + 1)) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ G.Adj (f m) (f (s j + 1)) := by
  by_contra hno
  push_neg at hno
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hc := hD.three
  have hr := hS.r1
  have pos : ∀ j, 1 ≤ j → j ≤ r → s 1 + 1 ≤ s j + 1 ∧ s j + 1 < s 1 + 1 + c := by
    intro j h1 h2
    have := hS.le h1; have := hS.le h2; have := hS.lt (show 0 < 1 by omega); omega
  let U := (Finset.Icc 1 r).image (fun j => f (s j + 1))
  have hUinj : Set.InjOn (fun j => f (s j + 1)) (Finset.Icc 1 r : Set ℕ) := by
    intro j hj j' hj' he
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj hj'
    by_contra hne
    have p1 := pos j hj.1 hj.2
    have p2 := pos j' hj'.1 hj'.2
    have hs : s j + 1 ≠ s j' + 1 := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hS.lt h; omega
      · have := hS.lt h; omega
    exact hD.ne_of_window (b := s 1 + 1) p1.1 p1.2 p2.1 p2.2 hs he
  have hUcard : U.card = r := by
    rw [Finset.card_image_of_injOn hUinj, Nat.card_Icc]; omega
  have hm_notin : f m ∉ U := by
    intro h; obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_Icc] at hj
    exact hmU j hj.1 hj.2 he.symm
  have hh_notin : h0 ∉ insert (f m) U := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hC.off h0 hh0 _ h.symm
    · obtain ⟨j, -, he⟩ := Finset.mem_image.mp h; exact hC.off h0 hh0 _ he
  have Umem : ∀ y ∈ U, ∃ j, 1 ≤ j ∧ j ≤ r ∧ y = f (s j + 1) := by
    intro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_Icc] at hj
    exact ⟨j, hj.1, hj.2, rfl⟩
  have UU : ∀ j j', 1 ≤ j → j < j' → j' ≤ r → ¬ G.Adj (f (s j + 1)) (f (s j' + 1)) := by
    intro j j' h1 h2 h3 hadj
    have hlt := hS.lt h2
    have := hS.le h3; have := hS.le h1; have := hS.lt (show 0 < 1 by omega)
    refine L1_succ hD hC (b := s j) (j := s j' - s j) (by omega) (by omega) (hS.att j) ?_ ?_
    · rw [show s j + (s j' - s j) = s j' by omega]; exact hS.att j'
    · rw [show s j + (s j' - s j) + 1 = s j' + 1 by omega]; exact arc_of_adj hadj
  have UH : ∀ j, ¬ G.Adj (f (s j + 1)) h0 := fun j => G1 hD hC (hS.att j) h0 hh0
  have hI := hα (insert h0 (insert (f m) U)) ?_
  · rw [Finset.card_insert_of_notMem hh_notin, Finset.card_insert_of_notMem hm_notin, hUcard] at hI
    omega
  intro x hx y hy hxy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · exact absurd rfl hxy
  · exact fun e => hmh e.symm
  · obtain ⟨j, -, -, rfl⟩ := Umem y hy; exact fun e => UH j e.symm
  · exact hmh
  · exact absurd rfl hxy
  · obtain ⟨j, h1, h2, rfl⟩ := Umem y hy; exact hno j h1 h2
  · obtain ⟨j, -, -, rfl⟩ := Umem x hx; exact UH j
  · obtain ⟨j, h1, h2, rfl⟩ := Umem x hx; exact fun e => hno j h1 h2 e.symm
  · obtain ⟨j, h1, h2, rfl⟩ := Umem x hx
    obtain ⟨j', h1', h2', rfl⟩ := Umem y hy
    rcases lt_trichotomy j j' with h | rfl | h
    · exact UU j j' h1 h h2'
    · exact absurd rfl hxy
    · exact fun e => UU j' j h1' h h2 e.symm

/-! ## L_0 의 해밀턴 경로 (첨자 0) -/

section ham
variable (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
  (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
  (harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1)))
include hD hC hS hα harc

/-- 단일 내부점이면 호 A 는 B 와 만나지 않는다. -/
lemma single_disj {t : ℕ} (ht : t = s 0 + 2) {y : V} {A B : List V}
    (hA : ArcL G f H (f (s 0 + 1)) (f (s 1 - 1)) A) (hB : ArcL G f H (f t) y B) :
    ∀ z ∈ A, z ∉ B := by
  intro z hzA hzB
  obtain ⟨B', hB', hne⟩ := arc_meet hB hA ⟨z, hzB, hzA⟩
  have := hB'.symm
  rw [ht, show s 0 + 2 = s 0 + 1 + 1 by omega] at this
  exact arc_consec hD this (by simpa using hne)

/-- 내부 x = f t 에서 w₀ 까지, C[u₀, w₀] 를 모두 지나는 경로. -/
lemma ham_to_w {t : ℕ} (ht1 : s 0 + 2 ≤ t) (ht2 : t + 2 ≤ s 1) {y : V} {B : List V}
    (hB : ArcL G f H (f t) y B) {A1 : List V} (hA1 : ArcL G f H (f (s 0 + 1)) (f (s 1 - 1)) A1) :
    ∃ P Q : List V, PathL G P (f t) (f (s 1 - 1)) ∧
      P.Perm (Q ++ (List.range' (s 0 + 1) (s 1 - 1 - s 0)).map f) ∧ Q.Nodup ∧
      (∀ z ∈ Q, (∀ t, f t ≠ z) ∧ z ∉ H) ∧ (∀ z ∈ Q, z ∉ B) ∧ (∀ z ∈ Q, z ∈ A1) ∧
      (Q ≠ [] → t = s 0 + 2 ∧ t + 2 = s 1) := by
  have Lw := L4_w hD hC hS hα harc
  have Lu := L4_u hD hC hS hα harc
  rcases Nat.lt_or_ge (t + 2) (s 1) with h | h
  · -- x⁺ 가 내부
    refine ⟨dn f (s 0 + 1) (t - s 0) ++ up f (t + 1) (s 1 - 1 - t), [], ?_, ?_, by simp,
      by simp, by simp, by simp, by simp⟩
    · exact (PathL.ofDn hD (by omega) (by omega)).app (PathL.ofUp hD (by omega) (by omega))
        (Lu (t + 1) (by omega) (by omega)).symm
    · rw [rsplit (m := s 1 - 1 - t) (t - s 0) (by omega) (show t + 1 = s 0 + 1 + (t - s 0) by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.nil_append, List.map_append, List.count_append, count_dn, count_up]
  rcases Nat.lt_or_ge (s 0 + 2) t with h' | h'
  · -- x⁺ = w₀, x⁻ 내부
    refine ⟨[f t] ++ up f (s 0 + 1) (t - 1 - s 0) ++ [f (t + 1)], [], ?_, ?_, by simp,
      by simp, by simp, by simp, by simp⟩
    · rw [show s 1 - 1 = t + 1 by omega]
      exact ((PathL.single _).app (PathL.ofUp hD (by omega) rfl) (Lu t ht1 ht2)).app
        (PathL.single _) (by
          rw [show s 0 + 1 + (t - 1 - s 0) - 1 = t - 1 by omega, show t + 1 = s 1 - 1 by omega]
          exact Lw (t - 1) (by omega) (by omega))
    · rw [rsplit (t - 1 - s 0) (show s 1 - 1 - s 0 = t - 1 - s 0 + 2 by omega)
        (show t = s 0 + 1 + (t - 1 - s 0) by omega)]
      rw [rsplit (m := 1) 1 rfl (show t + 1 = t + 1 by rfl)]
      rw [List.perm_iff_count]; intro w
      rw [single_eq t, single_eq (t + 1)]
      simp only [List.nil_append, List.map_append, List.count_append, count_up]
      omega
  · -- 내부가 한 점: 호 A 사용
    have hA := hA1
    have ht : t = s 0 + 2 := by omega
    refine ⟨[f t, f (s 0 + 1)] ++ (A1 ++ [f (s 1 - 1)]), A1, ?_, ?_, hA.1,
      fun z hz => hA.2.1 z hz, single_disj hD hC hS hα harc ht hA hB, fun z hz => hz, fun _ => ⟨ht, by omega⟩⟩
    · exact ((PathL.single _).app (PathL.single _) (Lu t ht1 ht2)).arc hA (PathL.single _)
    · rw [show s 1 - 1 - s 0 = 3 by omega, List.perm_iff_count]; intro w
      have e1 : f (s 1 - 1) = f (s 0 + 3) := by congr 1; omega
      rw [e1, ht]
      simp [List.range'_succ, List.count_cons, List.count_append, Nat.add_assoc]
      omega

/-- 내부 x = f t 에서 u₀ 까지, C[u₀, w₀] 를 모두 지나는 경로. -/
lemma ham_to_u {t : ℕ} (ht1 : s 0 + 2 ≤ t) (ht2 : t + 2 ≤ s 1) {y : V} {B : List V}
    (hB : ArcL G f H (f t) y B) {A1 : List V} (hA1 : ArcL G f H (f (s 0 + 1)) (f (s 1 - 1)) A1) :
    ∃ P Q : List V, PathL G P (f t) (f (s 0 + 1)) ∧
      P.Perm (Q ++ (List.range' (s 0 + 1) (s 1 - 1 - s 0)).map f) ∧ Q.Nodup ∧
      (∀ z ∈ Q, (∀ t, f t ≠ z) ∧ z ∉ H) ∧ (∀ z ∈ Q, z ∉ B) ∧ (∀ z ∈ Q, z ∈ A1) ∧
      (Q ≠ [] → t = s 0 + 2 ∧ t + 2 = s 1) := by
  have Lw := L4_w hD hC hS hα harc
  have Lu := L4_u hD hC hS hα harc
  rcases Nat.lt_or_ge (s 0 + 2) t with h | h
  · -- x⁻ 가 내부
    refine ⟨up f t (s 1 - t) ++ dn f (s 0 + 1) (t - 1 - s 0), [], ?_, ?_, by simp,
      by simp, by simp, by simp, by simp⟩
    · exact (PathL.ofUp hD (e := s 1 - 1) (by omega) (by omega)).app
        (PathL.ofDn hD (e := t - 1) (by omega) (by omega)) (Lw (t - 1) (by omega) (by omega)).symm
    · rw [rsplit (m := s 1 - t) (t - 1 - s 0) (by omega) (show t = s 0 + 1 + (t - 1 - s 0) by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.nil_append, List.map_append, List.count_append, count_dn, count_up]
      omega
  rcases Nat.lt_or_ge (t + 2) (s 1) with h' | h'
  · -- x⁻ = u₀, x⁺ 내부
    refine ⟨[f t] ++ dn f (t + 1) (s 1 - 1 - t) ++ [f (s 0 + 1)], [], ?_, ?_, by simp,
      by simp, by simp, by simp, by simp⟩
    · exact ((PathL.single _).app (PathL.ofDn hD (e := s 1 - 1) (by omega) (by omega))
        (Lw t ht1 ht2)).app (PathL.single _) (Lu (t + 1) (by omega) (by omega))
    · rw [rsplit (m := s 1 - t) 1 (by omega) (show t = s 0 + 1 + 1 by omega)]
      rw [rsplit (a := t) (m := s 1 - 1 - t) 1 (by omega) rfl]
      rw [List.perm_iff_count]; intro w
      rw [single_eq t, single_eq (s 0 + 1)]
      simp only [List.nil_append, List.map_append, List.count_append, count_dn, count_up]
      omega
  · have hA := hA1
    have ht : t = s 0 + 2 := by omega
    have hdis := single_disj hD hC hS hα harc ht hA hB
    refine ⟨[f t, f (s 1 - 1)] ++ (A1.reverse ++ [f (s 0 + 1)]), A1.reverse, ?_, ?_,
      List.nodup_reverse.mpr hA.1, fun z hz => hA.2.1 z (List.mem_reverse.mp hz),
      fun z hz => hdis z (List.mem_reverse.mp hz), fun z hz => List.mem_reverse.mp hz,
      fun _ => ⟨ht, by omega⟩⟩
    · exact ((PathL.single _).app (PathL.single _) (Lw t ht1 ht2)).arc hA.symm (PathL.single _)
    · rw [show s 1 - 1 - s 0 = 3 by omega, List.perm_iff_count]; intro w
      have e1 : f (s 1 - 1) = f (s 0 + 3) := by congr 1; omega
      rw [e1, ht]
      simp [List.range'_succ, List.count_cons, List.count_append, Nat.add_assoc, List.count_reverse]
      omega

/-- **L4 (6)** (첨자 0): C(u₀, w₀) 의 내부 점에서 다른 L_d 의 점으로 가는 호는 없다
(여기서는 L_d 의 열린 구간 (s d, s (d+1)) 안의 점; 양 끝 v 는 L7 쪽에서 다룬다). -/
theorem L4_noarc {t : ℕ} (ht1 : s 0 + 2 ≤ t) (ht2 : t + 2 ≤ s 1) {d m : ℕ} (hd1 : 1 ≤ d)
    (hdr : d < r) (hm1 : s d < m) (hm2 : m < s (d + 1)) : ¬ Arc G f H (f t) (f m) := by
  rintro ⟨B, hB⟩
  have Lw := L4_w hD hC hS hα harc
  have Lu := L4_u hD hC hS hα harc
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgd := hS.gap hD hC d
  have hsd : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  -- x⁺ 는 u₀ 와 호로 이어진다
  have arc_up : Arc G f H (f (s 0 + 1)) (f (t + 1)) := by
    rcases Nat.lt_or_ge (t + 3) (s 1 + 1) with h | h
    · exact arc_of_adj (Lu (t + 1) (by omega) (by omega)).symm
    · rw [show t + 1 = s 1 - 1 by omega]; exact harc
  -- 1단계: y ≠ u_d, y ≠ w_d
  have hmu : m ≠ s d + 1 := by
    rintro rfl
    refine L2_UU hD hC (a := t) (p := s d) (q := s 0 + c) (by omega) (by omega) (by omega)
      (hS.att d) (by rw [← hper]; exact hS.att r) ⟨B.reverse, hB.symm⟩ ?_
    rw [show s 0 + c + 1 = s 0 + 1 + c by omega, hD.per]; exact arc_up
  have hmw : m ≠ s (d + 1) - 1 := by
    rintro rfl
    refine L2_WW hD hC (a := t - 1) (p := s 1 - 1) (q := s (d + 1) - 1) (by omega) (by omega)
      (by omega) (by rw [show s 1 - 1 + 1 = s 1 by omega]; exact hS.att 1)
      (by rw [show s (d + 1) - 1 + 1 = s (d + 1) by omega]; exact hS.att (d + 1))
      (pred_arc_w hD hC hS hα harc ht1 ht2).symm ?_
    rw [show t - 1 + 1 = t by omega]; exact ⟨B.reverse, hB.symm⟩
  -- 2단계: y⁺ 는 어떤 u_j 와 이웃
  obtain ⟨h0, hh0, -⟩ := hS.att 0
  obtain ⟨j, hj1, hjr, hadj⟩ := exists_u_adj hD hC hS hα hh0 (m := m + 1)
    (fun e => hS.free d (m + 1) (by omega) (by omega) ⟨h0, hh0, e⟩)
    (by
      intro j h1 h2 he
      have hsj : s j ≠ m := by
        rcases Nat.lt_or_ge d j with h | h
        · have := hS.le (show d + 1 ≤ j by omega); omega
        · have := hS.le h; omega
      have := hS.le h1; have := hS.le h2
      exact hD.ne_of_window (b := s 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) he)
  have hsj1 := hS.le hj1
  have hsjr := hS.le hjr
  rcases Nat.lt_or_ge d j with hjd | hjd
  · ---- 경우 B: u_j 가 y 뒤 (m < s j ≤ s 0 + c)
    have hsj : s (d + 1) ≤ s j := hS.le hjd
    obtain ⟨A1, hA1⟩ := harc
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, -, -⟩ := ham_to_u hD hC hS hα ⟨A1, hA1⟩ ht1 ht2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att j) (hS.att 1)
    -- P ++ dn 의 경로
    have hPD : PathL G (P ++ dn f (s j + 1) (s 0 + c - s j)) (f t) (f (s j + 1)) := by
      rcases Nat.eq_or_lt_of_le (show s j ≤ s 0 + c by omega) with e | e
      · rw [e, Nat.sub_self]; simp only [dn, List.range'_zero, List.map_nil, List.reverse_nil,
          List.append_nil]
        rw [show s 0 + c + 1 = s 0 + 1 + c by omega, hD.per]; exact hP
      · refine hP.app (PathL.ofDn hD (e := s 0 + c) (by omega) (by omega)) ?_
        rw [show s 0 + c = s 0 + c * 1 by ring, hD.per']; exact (hD.adj (s 0)).symm
    have hpath_all : PathL G (P ++ dn f (s j + 1) (s 0 + c - s j) ++ (up f (m + 1) (s j - m) ++
        (X ++ up f (s 1) (m - s 1 + 1)))) (f t) (f m) := by
      refine hPD.app ((PathL.ofUp hD (e := s j) (by omega) (by omega)).app
        (hX.app (PathL.ofUp hD (e := m) (by omega) (by omega)) hXL) hX0) hadj.symm
    have hcl := hpath_all.close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok hC hQn hXn hB.1 hQo hXH hB.2.1 hQB
    refine finish hD (O := Q ++ (X ++ B)) (s 0 + 1)
      (I := List.range' (s 0 + 1) (s 1 - 1 - s 0) ++ (List.range' (s j + 1) (s 0 + c - s j) ++
        (List.range' (m + 1) (s j - m) ++ List.range' (s 1) (m - s 1 + 1)))) ?_ hcl hOn hOo ?_
      (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      have h1 := List.perm_iff_count.mp hPp w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse] at h1 ⊢
      omega
    · rw [range'_cat4 (a := s 0 + 1) (n := c) (b2 := s 1) (b3 := m + 1) (b4 := s j + 1) (n1 := s 1 - 1 - s 0)
        (n2 := m - s 1 + 1) (n3 := s j - m) (n4 := s 0 + c - s j) (by omega) (by omega)
        (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.count_append]
      omega
  · ---- 경우 A: u_j 가 y 앞 (s 1 ≤ s j, s j + 1 < m)
    have hsj : s j ≤ s d := hS.le hjd
    obtain ⟨A1, hA1⟩ := harc
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, -, -⟩ := ham_to_w hD hC hS hα ⟨A1, hA1⟩ ht1 ht2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att j) (hS.att 0)
    have hpath_all : PathL G (P ++ (up f (s 1) (s j - s 1 + 1) ++ (X ++
        (dn f (m + 1) (s 0 + c - m) ++ up f (s j + 1) (m - s j))))) (f t) (f m) := by
      refine hP.app ((PathL.ofUp hD (e := s j) (by omega) (by omega)).app
        (hX.app ((PathL.ofDn hD (e := s 0 + c) (by omega) (by omega)).app
          (PathL.ofUp hD (e := m) (by omega) (by omega)) hadj) ?_) hX0) ?_
      · rw [show s 0 + c = s 0 + c * 1 by ring, hD.per']; exact hXL
      · have := hD.adj (s 1 - 1); rwa [show s 1 - 1 + 1 = s 1 by omega] at this
    have hcl := hpath_all.close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok hC hQn hXn hB.1 hQo hXH hB.2.1 hQB
    refine finish hD (O := Q ++ (X ++ B)) (s 0 + 1)
      (I := List.range' (s 0 + 1) (s 1 - 1 - s 0) ++ (List.range' (s 1) (s j - s 1 + 1) ++
        (List.range' (m + 1) (s 0 + c - m) ++ List.range' (s j + 1) (m - s j)))) ?_ hcl hOn hOo ?_
      (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      have h1 := List.perm_iff_count.mp hPp w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse] at h1 ⊢
      omega
    · rw [range'_cat4 (a := s 0 + 1) (n := c) (b2 := s 1) (b3 := s j + 1) (b4 := m + 1) (n1 := s 1 - 1 - s 0)
        (n2 := s j - s 1 + 1) (n3 := m - s j) (n4 := s 0 + c - m) (by omega) (by omega)
        (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.count_append]
      omega

end ham

/-! ## OursBJ8 진술 형태 (일반 첨자 a) -/

/-- **L4 묶음** (OursBJ8 의 `L4` 와 같은 진술). -/
theorem L4_full (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    (hα : AlphaLe G (r + 1)) {a : ℕ} (hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) :
    (∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      G.Adj (uu c f s r a) (f t) ∧ G.Adj (ww c f s r a) (f t)) ∧
    (∀ t t', SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      SS c s r a + 1 < t' → t' < SS c s r (a + 1) - 1 → t ≠ t' → G.Adj (f t) (f t')) ∧
    (∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (f t) (a + d)) := by
  have hP := (hS.toP hD).shift a
  have hα' := AlphaLe.toP hα
  have e0 : (fun k => SS c s r (a + k)) 0 = SS c s r a := by simp
  have e1 : (fun k => SS c s r (a + k)) 1 = SS c s r (a + 1) := rfl
  have harc' : Arc G f H (f ((fun k => SS c s r (a + k)) 0 + 1))
      (f ((fun k => SS c s r (a + k)) 1 - 1)) := by rw [e0, e1]; exact harc
  have Lw := L4_w hD hC hP hα' harc'
  have Lu := L4_u hD hC hP hα' harc'
  simp only [Nat.add_zero] at Lw Lu
  refine ⟨fun t h1 h2 => ⟨(Lu t (by omega) (by omega)).symm, (Lw t (by omega) (by omega)).symm⟩,
    fun t t' h1 h2 h1' h2' hne' => ?_, fun t h1 h2 d hd1 hdr => ?_⟩
  · have := L4_clique hD hC hP hα' harc' (t := t) (t' := t') (by simp only [Nat.add_zero]; omega) (by omega)
      (by simp only [Nat.add_zero]; omega) (by omega) hne'
    exact this
  · rintro ⟨m, hm1, hm2, hB⟩
    exact L4_noarc hD hC hP hα' harc' (t := t) (d := d) (m := m) (by simp only [Nat.add_zero]; omega)
      (by omega) hd1 hdr (by simpa using hm1)
      (by simpa [Nat.add_assoc] using hm2) hB

end OMA.BJ

/- ===== OursBJ7 ===== -/
/-!
# BJ 7 (leanprep): L2 (3) 첨자형, L6, L6′
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-- **L2 (3)** (OursBJ8 `L2_3` 진술). -/
theorem L2_3_full (hD : Cy G c f) (hC : Comp G f H) (_hS : AttSeq G f H c s r)
    (_hα : AlphaLe G (r + 1)) {t p q : ℕ} (hp : Att G f H (p + 1)) (hq1 : 1 ≤ q)
    (hq : Att G f H (q - 1)) (h1 : t + 1 < q) (h2 : q ≤ p) (h3 : p < t + c)
    (a1 : Arc G f H (f t) (f p)) (a2 : Arc G f H (f (t + 1)) (f q)) : False := by
  refine L2_WU hD hC (a := t) (p := q - 1) (q := p + 1) (by omega) (by omega) (by omega) hq hp
    ?_ ?_
  · rw [show p + 1 - 1 = p by omega]; exact a1.symm
  · rw [show q - 1 + 1 = q by omega]; exact a2.symm

section L6sec
variable (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
  (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
include hD hC hS hα

/-- y = f m ∈ L_d 내부, y⁺ 도 L_d 안이면 y⁺ 는 어떤 u_l 과 이웃. -/
lemma succ_u_adj {d m : ℕ} (hd1 : 1 ≤ d) (hdr : d < r) (hm1 : s d < m) (hm2 : m + 1 < s (d + 1)) :
    ∃ l, 1 ≤ l ∧ l ≤ r ∧ G.Adj (f (m + 1)) (f (s l + 1)) := by
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hsd : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  have hs01 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hs01
  obtain ⟨h0, hh0, -⟩ := hS.att 0
  refine exists_u_adj hD hC hS hα hh0 (m := m + 1)
    (fun e => hS.free d (m + 1) (by omega) (by omega) ⟨h0, hh0, e⟩) ?_
  intro j h1 h2 he
  have hsj : s j ≠ m := by
    rcases Nat.lt_or_ge d j with h | h
    · have := hS.le (show d + 1 ≤ j by omega); omega
    · have := hS.le h; omega
  have := hS.le h1; have := hS.le h2
  exact hD.ne_of_window (b := s 1) (by omega) (by omega) (by omega) (by omega) (by omega) he

/-- L6 한 걸음: y = f m (L_d 안, u_d 아님) 이 u_k (k > d) 와 호로 이어지면,
y⁺ 의 U-이웃 u_l 도 l > d. -/
lemma L6_step {d m k : ℕ} (hd1 : 1 ≤ d) (hdr : d < r) (hm1 : s d + 1 < m)
    (hm2 : m + 1 < s (d + 1)) (hk1 : d < k) (hkr : k ≤ r) (hB : Arc G f H (f m) (f (s k + 1))) :
    ∃ l, d < l ∧ l ≤ r ∧ G.Adj (f (m + 1)) (f (s l + 1)) := by
  obtain ⟨l, hl1, hlr, hadj⟩ := succ_u_adj hD hC hS hα hd1 hdr (by omega) hm2
  refine ⟨l, ?_, hlr, hadj⟩
  by_contra hld
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hsk : s (d + 1) ≤ s k := hS.le hk1
  have hskr : s k ≤ s r := hS.le hkr
  have hsl : s l ≤ s d := hS.le (by omega)
  have hsl1 : s 1 ≤ s l := hS.le hl1
  have hs01 := hS.lt (show 0 < 1 by omega)
  refine L2_UU hD hC (a := m) (p := s k) (q := s l + c) (by omega) (by omega) (by omega)
    (hS.att k) (by rw [← hS.per]; exact hS.att _) hB.symm ?_
  rw [show s l + c + 1 = s l + 1 + c * 1 by ring, hD.per']
  exact arc_of_adj hadj.symm

/-- **L6 반복**: u_k (k > d) 와 호로 이어진 L_d 의 점이 있으면 w_d 도 어떤 u_e (e > d) 와 호. -/
lemma L6_iter {d : ℕ} (hd1 : 1 ≤ d) (hdr : d < r) :
    ∀ n m, s (d + 1) - 1 - m = n → s d + 1 < m → m < s (d + 1) →
      (∃ k, d < k ∧ k ≤ r ∧ Arc G f H (f m) (f (s k + 1))) →
      ∃ e, d < e ∧ e ≤ r ∧ Arc G f H (f (s (d + 1) - 1)) (f (s e + 1)) := by
  intro n
  induction n with
  | zero =>
    intro m hn _ hm2 hk
    rwa [show s (d + 1) - 1 = m by omega]
  | succ n ih =>
    intro m hn hm1 hm2 ⟨k, hk1, hkr, hB⟩
    obtain ⟨l, hl1, hlr, hadj⟩ := L6_step hD hC hS hα hd1 hdr hm1 (by omega) hk1 hkr hB
    exact ih (m + 1) (by omega) (by omega) (by omega) ⟨l, hl1, hlr, arc_of_adj hadj⟩

/-- **L6** (첨자 0): u₀ 에서 L_d 내부 점 y = f m 으로 호가 있으면 u₀ ≠ w₀ 이고 w_d 는 어떤
u_e (d < e ≤ r) 와 호로 이어진다. -/
theorem L6_0 {d m : ℕ} (hd1 : 1 ≤ d) (hdr : d < r) (hm1 : s d < m) (hm2 : m < s (d + 1))
    (hB : Arc G f H (f (s 0 + 1)) (f m)) :
    s 1 ≠ s 0 + 2 ∧ ∃ e, d < e ∧ e ≤ r ∧ Arc G f H (f (s (d + 1) - 1)) (f (s e + 1)) := by
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgd := hS.gap hD hC d
  have hsd : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  have hs01 := hS.lt (show 0 < 1 by omega)
  -- u_r = u_0
  have hur : f (s r + 1) = f (s 0 + 1) := by
    rw [hper, show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  -- y ≠ u_d (L1, U 쪽)
  have hmu : m ≠ s d + 1 := by
    rintro rfl
    exact L1_succ hD hC (b := s 0) (j := s d - s 0) (by omega) (by omega) (hS.att 0)
      (by rw [show s 0 + (s d - s 0) = s d by omega]; exact hS.att d)
      (by rw [show s 0 + (s d - s 0) + 1 = s d + 1 by omega]; exact hB)
  refine ⟨?_, L6_iter hD hC hS hα hd1 hdr _ m rfl (by omega) hm2 ⟨r, hdr, le_rfl, by
    rw [hur]; exact hB.symm⟩⟩
  intro h02
  -- u₀ = w₀
  have huw : f (s 0 + 1) = f (s 1 - 1) := by congr 1; omega
  rcases Nat.lt_or_ge (m + 1) (s (d + 1)) with hlt | hge
  · -- 첫 걸음의 u_l 은 l > d (L2 (1)), 그런데 L2 (3) 로 모순
    obtain ⟨l, hl1, hlr, hadj⟩ := L6_step hD hC hS hα hd1 hdr (by omega) hlt hdr le_rfl
      (by rw [hur]; exact hB.symm)
    have hsl : s (d + 1) ≤ s l := hS.le hl1
    have hslr : s l ≤ s r := hS.le hlr
    refine L2_WU hD hC (a := m) (p := s l) (q := s 1 + c) (by omega) (by omega) (by omega)
      (hS.att l) (by rw [← hS.per]; exact hS.att _) ?_ ?_
    · rw [show s 1 + c - 1 = s 1 - 1 + c * 1 by
        have := Nat.mul_one c; omega, hD.per', ← huw]; exact hB
    · exact arc_of_adj hadj.symm
  · -- y = w_d: L1 (W 쪽)
    have hm : m = s (d + 1) - 1 := by omega
    refine L1_pred hD hC (b := s 1 - 1) (j := s (d + 1) - s 1) (by omega) (by omega)
      (by rw [show s 1 - 1 + 1 = s 1 by omega]; exact hS.att 1)
      (by rw [show s 1 - 1 + (s (d + 1) - s 1) + 1 = s (d + 1) by omega]; exact hS.att (d + 1)) ?_
    rw [show s 1 - 1 + (s (d + 1) - s 1) = m by omega, ← huw]; exact hB

end L6sec

/-! ## 방향 뒤집기 대응 (L6′, L7′ 용) -/

lemma rv_K (hD : Cy G c f) {y k : ℕ} (hy : y ≤ c * k) : rv c f (c * k - y) = f y := by
  rw [rv_eq hD (k := k) (by omega)]; congr 1; omega

lemma rv_K' (hD : Cy G c f) {y k K : ℕ} (hK : K = c * k) (hy : y ≤ K) : rv c f (K - y) = f y := by
  subst hK; exact rv_K hD hy

lemma arc_of_rv (hD : Cy G c f) {x y : V} (h : Arc G (rv c f) H x y) : Arc G f H x y := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, h1, fun z hz => ⟨fun t e => (h2 z hz).1 (c * t - t) ?_, (h2 z hz).2⟩, h3⟩
  have hc := hD.three
  have : t ≤ c * t := Nat.le_mul_of_pos_left _ (by omega)
  rw [rv_K hD this]; exact e

lemma arc_to_rv (hD : Cy G c f) {x y : V} (h : Arc G f H x y) : Arc G (rv c f) H x y :=
  let ⟨A, hA⟩ := h; ⟨A, hA.rv hD⟩

lemma sr_shift1 (hD : Cy G c f) (hS : PAttSeq G f H c r s) {j : ℕ} (hj : j ≤ r) :
    sr c r (fun k => s (1 + k)) j = c * (1 + s 1) - s (r + 1 - j) ∧
      s (r + 1 - j) ≤ c * (1 + s 1) := by
  have hc := hD.three
  have hr := hS.r1
  have e1 : r * (j + 1) - j = (r - j) + r * j := by
    have : r * (j + 1) = r * j + r := by ring
    omega
  have e2 : s (1 + (r * (j + 1) - j)) = s (r + 1 - j) + c * j := by
    rw [e1, show 1 + (r - j + r * j) = (r + 1 - j) + r * j by omega, hS.add_mul]
  have h3 : s (r + 1 - j) ≤ s (r + 1) := hS.le (by omega)
  have h4 : s (r + 1) = s 1 + c := by rw [show r + 1 = 1 + r by omega, hS.per]
  have h5 : s 1 ≤ c * s 1 := Nat.le_mul_of_pos_left _ (by omega)
  unfold sr
  simp only [Nat.add_zero]
  rw [e2]
  constructor
  · have : c * (j + 1) = c * j + c := by ring
    have : c * (1 + s 1) = c + c * s 1 := by ring
    omega
  · have : c * (1 + s 1) = c + c * s 1 := by ring
    omega

/-- **L6′** (첨자 0): w₀ 에서 L_d 내부 점으로 호가 있으면 u₀ ≠ w₀ 이고 u_d 는 어떤 w_e (e < d) 와 호. -/
theorem L6'_0 (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
    (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
    {d m : ℕ} (hd1 : 1 ≤ d) (hdr : d < r) (hm1 : s d < m) (hm2 : m < s (d + 1))
    (hB : Arc G f H (f (s 1 - 1)) (f m)) :
    s 1 ≠ s 0 + 2 ∧ ∃ e, e < d ∧ Arc G f H (f (s d + 1)) (f (s (e + 1) - 1)) := by
  have hc := hD.three
  have hr := hS.r1
  obtain ⟨K, hK⟩ : ∃ K, K = c * (1 + s 1) := ⟨_, rfl⟩
  have hS' := (hS.shift 1).rev hD
  have hg := fun i => hS.gap hD hC i
  have hg0 : s 0 + 2 ≤ s 1 := by have := hg 0; rwa [Nat.zero_add] at this
  have hsd : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  have hr1 : s (r + 1) = s 1 + c := by rw [show r + 1 = 1 + r by omega, hS.per]
  have hs1K : s 1 ≤ c * s 1 := Nat.le_mul_of_pos_left _ (by omega)
  have hKe : c * (1 + s 1) = c + c * s 1 := by ring
  have hKr : s (r + 1) ≤ K := by omega
  obtain ⟨q0, hq0⟩ := sr_shift1 hD hS (j := 0) (by omega)
  obtain ⟨q1, hq1⟩ := sr_shift1 hD hS (j := 1) (by omega)
  obtain ⟨qa, hqa⟩ := sr_shift1 hD hS (j := r - d) (by omega)
  obtain ⟨qb, hqb⟩ := sr_shift1 hD hS (j := r - d + 1) (by omega)
  rw [show r + 1 - 0 = r + 1 by omega] at q0 hq0
  rw [show r + 1 - 1 = r by omega] at q1 hq1
  rw [show r + 1 - (r - d) = d + 1 by omega] at qa hqa
  rw [show r + 1 - (r - d + 1) = d by omega] at qb hqb
  rw [← hK] at q0 hq0 q1 hq1 qa hqa qb hqb
  have hsr : s r ≤ s (r + 1) := hS.le (by omega)
  have hsdd : s d < s (d + 1) := hS.lt (by omega)
  have hB' : Arc G (rv c f) H (rv c f (sr c r (fun k => s (1 + k)) 0 + 1))
      (rv c f (K - m)) := by
    rw [q0, show K - s (r + 1) + 1 = K - (s (r + 1) - 1) by omega,
      rv_K' hD hK (by omega), rv_K' hD hK (by omega)]
    rw [show s (r + 1) - 1 = s 1 - 1 + c * 1 by omega, hD.per']
    exact arc_to_rv hD hB
  have hmK : m < K := by omega
  have f1 : sr c r (fun k => s (1 + k)) (r - d) < K - m := by rw [qa]; omega
  have f2 : K - m < sr c r (fun k => s (1 + k)) (r - d + 1) := by rw [qb]; omega
  obtain ⟨hne, e', he1, he2, harc⟩ := L6_0 hD.rev (hC.rev hD) hS' hα (d := r - d) (m := K - m)
    (by omega) (by omega) f1 f2 hB'
  refine ⟨?_, r - e', by omega, ?_⟩
  · intro h; apply hne; rw [q0, q1]
    have hp0 : s r = s 0 + c := by have := hS.per 0; rwa [Nat.zero_add] at this
    have hg0 : s 0 + 2 ≤ s 1 := by have := hg 0; rwa [Nat.zero_add] at this
    omega
  · obtain ⟨qe, hqe⟩ := sr_shift1 hD hS (j := e') he2
    rw [← hK] at qe hqe
    rw [qb, qe] at harc
    have hle' : s (r + 1 - e') ≤ s (r + 1) := hS.le (by omega)
    have hlt' : s 1 ≤ s (r + 1 - e') := hS.le (by omega)
    have hdK : s d + 1 ≤ K := by omega
    have heK : s (r + 1 - e') - 1 ≤ K := by omega
    rw [show K - s d - 1 = K - (s d + 1) by omega, rv_K' hD hK hdK,
      show K - s (r + 1 - e') + 1 = K - (s (r + 1 - e') - 1) by omega,
      rv_K' hD hK heK] at harc
    rw [show r - e' + 1 = r + 1 - e' by omega]
    exact arc_of_rv hD harc

/-! ## OursBJ8 진술 형태 -/

lemma uw_ne_of (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s) (h : s 1 ≠ s 0 + 2) :
    f (s 0 + 1) ≠ f (s 1 - 1) := by
  have hg := hS.gap hD hC 0
  have hp := hS.per 0
  have := hS.le (show 1 ≤ 0 + r from by have := hS.r1; omega)
  simp only [Nat.zero_add] at hg hp this
  exact hD.ne_of_window (b := s 0) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **L6** (OursBJ8 진술). -/
theorem L6_full (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    (hα : AlphaLe G (r + 1)) {a d : ℕ} (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (uu c f s r a) (a + d)) :
    uu c f s r a ≠ ww c f s r a ∧
      ∃ e, d < e ∧ e ≤ r ∧ Arc G f H (ww c f s r (a + d)) (uu c f s r (a + e)) := by
  have hP := (hS.toP hD).shift a
  obtain ⟨m, hm1, hm2, hB⟩ := h
  have := L6_0 hD hC hP (AlphaLe.toP hα) (d := d) (m := m) hd hdr hm1
    (by simpa [Nat.add_assoc] using hm2) (by simpa [uu] using hB)
  obtain ⟨hne, e, he1, he2, harc⟩ := this
  refine ⟨?_, e, he1, he2, ?_⟩
  · have := uw_ne_of hD hC hP hne
    simpa [uu, ww] using this
  · simpa [uu, ww, Nat.add_assoc] using harc

/-- **L6′** (OursBJ8 진술). -/
theorem L6'_full (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    (hα : AlphaLe G (r + 1)) {a d : ℕ} (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (ww c f s r a) (a + d)) :
    uu c f s r a ≠ ww c f s r a ∧
      ∃ e, e < d ∧ Arc G f H (uu c f s r (a + d)) (ww c f s r (a + e)) := by
  have hP := (hS.toP hD).shift a
  obtain ⟨m, hm1, hm2, hB⟩ := h
  have := L6'_0 hD hC hP (AlphaLe.toP hα) (d := d) (m := m) hd hdr hm1
    (by simpa [Nat.add_assoc] using hm2) (by simpa [ww] using hB)
  obtain ⟨hne, e, he1, harc⟩ := this
  refine ⟨?_, e, he1, ?_⟩
  · have := uw_ne_of hD hC hP hne
    simpa [uu, ww] using this
  · simpa [uu, ww, Nat.add_assoc] using harc

end OMA.BJ

/- ===== OursBJ5 ===== -/
/-!
# BJ 5 (leanprep): L5 (7)(8)(9)

원문 첨자 (1, i, j) 를 (0, i, j) 로 (첨자 0 판) 옮겨 증명하고, OursBJ8 진술은 shift 로 얻는다.
(9) 는 (8) 의 방향 뒤집기.
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

lemma range'_cat3 {a b2 b3 n n1 n2 n3 : ℕ} (h2 : b2 = a + n1) (h3 : b3 = b2 + n2)
    (hn : n = n1 + n2 + n3) :
    List.range' a n = List.range' a n1 ++ (List.range' b2 n2 ++ List.range' b3 n3) := by
  subst h2 h3 hn
  rw [Nat.add_assoc, ← List.range'_append_1, ← List.range'_append_1]
  try simp [Nat.add_assoc]

/-- 순환 밖 목록 넷 (Q, X ⊆ H, A, B) 의 중복 없음과 순환 밖. -/
lemma O_ok4 {Q X A B : List V} (hC : Comp G f H) (hQ : Q.Nodup) (hX : X.Nodup) (hA : A.Nodup)
    (hB : B.Nodup) (hQo : ∀ z ∈ Q, (∀ t, f t ≠ z) ∧ z ∉ H) (hXH : ∀ z ∈ X, z ∈ H)
    (hAo : ∀ z ∈ A, (∀ t, f t ≠ z) ∧ z ∉ H) (hBo : ∀ z ∈ B, (∀ t, f t ≠ z) ∧ z ∉ H)
    (hQA : ∀ z ∈ Q, z ∉ A) (hQB : ∀ z ∈ Q, z ∉ B) (hAB : ∀ z ∈ A, z ∉ B) :
    (Q ++ (X ++ (A ++ B))).Nodup ∧ ∀ x ∈ Q ++ (X ++ (A ++ B)), ∀ t, f t ≠ x := by
  have hAB' : (A ++ B).Nodup := List.nodup_append.mpr ⟨hA, hB, fun a ha b hb e => hAB a ha (e ▸ hb)⟩
  have h := O_ok (Q := Q) (X := X) (B := A ++ B) (f := f) hC hQ hX hAB' hQo hXH
    (fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact hAo z h
      · exact hBo z h)
    (fun z hz hz' => by
      rcases List.mem_append.mp hz' with h | h
      · exact hQA z hz h
      · exact hQB z hz h)
  exact h

section L5sec
variable (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
  (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
include hD hC hS hα

/-- u₀ = w₀ 이면 L_0 에 내부가 없다. -/
lemma uw_eq_pos (h : f (s 0 + 1) = f (s 1 - 1)) : s 1 = s 0 + 2 := by
  have hg := hS.gap hD hC 0
  have hp := hS.per 0
  have := hS.le (show 1 ≤ 0 + r from by have := hS.r1; omega)
  simp only [Nat.zero_add] at hg hp this
  by_contra hne
  exact hD.ne_of_window (b := s 0) (by omega) (by omega) (by omega) (by omega) (by omega) h

/-- **L5 (8)** (첨자 0): 호 u₀–w_j (1 ≤ j < r) 이면 C(u₀, w₀] 에서 {v_{j+1}, v₀} 로 가는 호가 없다. -/
theorem L5_8_0 (hUW : f (s 0 + 1) = f (s 1 - 1) ∨ Arc G f H (f (s 0 + 1)) (f (s 1 - 1)))
    {j : ℕ} (hj : 1 ≤ j) (hjr : j < r) (hA2 : Arc G f H (f (s 0 + 1)) (f (s (j + 1) - 1))) :
    ∀ t, s 0 + 1 < t → t < s 1 →
      ¬ Arc G f H (f t) (f (s (j + 1))) ∧ ¬ Arc G f H (f t) (f (s 0)) := by
  intro t ht1 ht2
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hper1 : s (1 + r) = s 1 + c := hS.per 1
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgj := hS.gap hD hC j
  have hs1j : s 1 ≤ s j := hS.le hj
  have hsjr : s (j + 1) ≤ s r := hS.le (by omega)
  have attS : Att G f H (s 0 + c) := by rw [← hper]; exact hS.att r
  have attT : Att G f H (s 1 + c) := by rw [← hper1]; exact hS.att _
  have hu0 : f (s 0 + c + 1) = f (s 0 + 1) := by
    rw [show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  have hv0 : f (s 0 + c) = f (s 0) := by rw [show s 0 + c = s 0 + c * 1 by ring, hD.per']
  -- 내부가 있으므로 호 A₁
  have harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1)) := by
    rcases hUW with h | h
    · have := uw_eq_pos hD hC hS hα h; omega
    · exact h
  rcases Nat.lt_or_ge (t + 1) (s 1) with hti | hte
  swap
  · ---- x = w₀
    have ht : t = s 1 - 1 := by omega
    subst ht
    constructor
    · intro hB
      refine L2_UW hD hC (a := s (j + 1) - 1) (p := s 0 + c) (q := s 1 + c) (by omega) (by omega)
        (by omega) attS attT (by rw [hu0]; exact hA2) ?_
      rw [show s 1 + c - 1 = s 1 - 1 + c * 1 by ring_nf; omega, hD.per',
        show s (j + 1) - 1 + 1 = s (j + 1) by omega]
      exact hB
    · intro hB
      refine L2_WW hD hC (a := s 0) (p := s 1 - 1) (q := s (j + 1) - 1) (by omega) (by omega)
        (by omega) (by rw [show s 1 - 1 + 1 = s 1 by omega]; exact hS.att 1)
        (by rw [show s (j + 1) - 1 + 1 = s (j + 1) by omega]; exact hS.att _) hB hA2.symm
  ---- 내부 x
  obtain ⟨A1, hA1⟩ := harc
  obtain ⟨A2, hA2L⟩ := hA2
  have hT2 : t + 2 ≤ s 1 := by omega
  have ht2' : s 0 + 2 ≤ t := by omega
  -- 공통 서로소성
  have dQA : ∀ Q : List V, (∀ z ∈ Q, z ∈ A1) → ∀ z ∈ Q, z ∉ A2 := by
    intro Q hQ z hzQ hzA
    obtain ⟨B', hB', hne⟩ := arc_meet hA1.symm hA2L.symm
      ⟨z, List.mem_reverse.mpr (hQ z hzQ), List.mem_reverse.mpr hzA⟩
    refine L1_pred hD hC (b := s 1 - 1) (j := s (j + 1) - s 1) (by omega) (by omega)
      (by rw [show s 1 - 1 + 1 = s 1 by omega]; exact hS.att 1)
      (by rw [show s 1 - 1 + (s (j + 1) - s 1) + 1 = s (j + 1) by omega]; exact hS.att _)
      ⟨B', ?_⟩
    rwa [show s 1 - 1 + (s (j + 1) - s 1) = s (j + 1) - 1 by omega]
  have dAB : ∀ {y : V} {B : List V}, ArcL G f H (f t) y B → ∀ z ∈ A2, z ∉ B := by
    intro y B hB z hzA hzB
    obtain ⟨B', hB', hne⟩ := arc_meet hB hA2L.symm ⟨z, hzB, List.mem_reverse.mpr hzA⟩
    exact L4_noarc hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 (d := j) (m := s (j + 1) - 1) hj hjr
      (by omega) (by omega) ⟨B', hB'⟩
  have dnT := PathL.ofDn hD (f := f) (G := G) (t := s 1) (k := s (j + 1) - s 1)
    (e := s (j + 1) - 1) (by omega) (by omega)
  have hI : (List.range' (s 0 + 1) (s 1 - 1 - s 0) ++ (List.range' (s 1) (s (j + 1) - s 1) ++
      List.range' (s (j + 1)) (s 0 + c - s (j + 1) + 1))).Perm (List.range' (s 0 + 1) c) := by
    rw [range'_cat3 (a := s 0 + 1) (n := c) (b2 := s 1) (b3 := s (j + 1)) (n1 := s 1 - 1 - s 0)
      (n2 := s (j + 1) - s 1) (n3 := s 0 + c - s (j + 1) + 1) (by omega) (by omega) (by omega)]
  constructor
  · ---- v_{j+1}
    rintro ⟨B, hB⟩
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, hQA1, -⟩ :=
      ham_to_u hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att 1) (hS.att 0)
    have dnJ := PathL.ofDn hD (f := f) (G := G) (t := s (j + 1)) (k := s 0 + c - s (j + 1) + 1)
      (e := s 0 + c) (by omega) (by omega)
    have full := hP.arc hA2L (dnT.app (hX.app dnJ (by rw [hv0]; exact hXL)) hX0)
    have hcl := full.close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok4 hC hQn hXn hA2L.1 hB.1 hQo hXH hA2L.2.1 hB.2.1
      (dQA Q hQA1) hQB (dAB hB)
    refine finish hD (s 0 + 1) ?_ hcl hOn hOo hI (by simp [hXne])
    rw [List.perm_iff_count]; intro w
    have h1 := List.perm_iff_count.mp hPp w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse] at h1 ⊢
    omega
  · ---- v₀
    rintro ⟨B, hB⟩
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, hQA1, -⟩ :=
      ham_to_u hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att 1) (hS.att (j + 1))
    have upJ := PathL.ofUp hD (f := f) (G := G) (t := s (j + 1)) (k := s 0 + c - s (j + 1) + 1)
      (e := s 0 + c) (by omega) (by omega)
    have hB' : ArcL G f H (f t) (f (s 0 + c)) B := by rw [hv0]; exact hB
    have full := hP.arc hA2L (dnT.app (hX.app upJ hXL) hX0)
    have hcl := full.close_arc hB'
    obtain ⟨hOn, hOo⟩ := O_ok4 hC hQn hXn hA2L.1 hB.1 hQo hXH hA2L.2.1 hB.2.1
      (dQA Q hQA1) hQB (dAB hB)
    refine finish hD (s 0 + 1) ?_ hcl hOn hOo hI (by simp [hXne])
    rw [List.perm_iff_count]; intro w
    have h1 := List.perm_iff_count.mp hPp w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse] at h1 ⊢
    omega

/-- **L5 (7)** (첨자 0): 호 u_i–w_j (1 ≤ j < i < r) 이면 C[u₀, w₀] 에서 {v_{j+1}, v_i} 로 가는
호가 없다. -/
theorem L5_7_0 (hUW : f (s 0 + 1) = f (s 1 - 1) ∨ Arc G f H (f (s 0 + 1)) (f (s 1 - 1)))
    {i j : ℕ} (hj : 1 ≤ j) (hji : j < i) (hir : i < r)
    (hA2 : Arc G f H (f (s i + 1)) (f (s (j + 1) - 1))) :
    ∀ t, s 0 < t → t < s 1 →
      ¬ Arc G f H (f t) (f (s (j + 1))) ∧ ¬ Arc G f H (f t) (f (s i)) := by
  intro t ht1 ht2
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hper1 : s (1 + r) = s 1 + c := hS.per 1
  have hperj : s (j + 1 + r) = s (j + 1) + c := hS.per (j + 1)
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgj := hS.gap hD hC j
  have hgi := hS.gap hD hC i
  have hs1j : s 1 ≤ s j := hS.le hj
  have hsji : s (j + 1) ≤ s i := hS.le hji
  have hsir : s (i + 1) ≤ s r := hS.le (by omega)
  have attS : Att G f H (s 0 + c) := by rw [← hper]; exact hS.att r
  have attT : Att G f H (s 1 + c) := by rw [← hper1]; exact hS.att _
  have attJ : Att G f H (s (j + 1) + c) := by rw [← hperj]; exact hS.att _
  have hu0 : f (s 0 + c + 1) = f (s 0 + 1) := by
    rw [show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  have hv0 : f (s 0 + c) = f (s 0) := by rw [show s 0 + c = s 0 + c * 1 by ring, hD.per']
  have hw0 : f (s 1 + c - 1) = f (s 1 - 1) := by
    rw [show s 1 + c - 1 = s 1 - 1 + c * 1 by omega, hD.per']
  have hwj : f (s (j + 1) + c - 1) = f (s (j + 1) - 1) := by
    rw [show s (j + 1) + c - 1 = s (j + 1) - 1 + c * 1 by omega, hD.per']
  rcases Nat.eq_or_lt_of_le (show s 0 + 1 ≤ t by omega) with htu | htu
  · ---- x = u₀
    subst htu
    constructor
    · intro hB
      refine L2_UU hD hC (a := s (j + 1) - 1) (p := s i) (q := s 0 + c) (by omega) (by omega)
        (by omega) (hS.att i) attS hA2 ?_
      rw [hu0, show s (j + 1) - 1 + 1 = s (j + 1) by omega]; exact hB
    · intro hB
      refine L2_UW hD hC (a := s i) (p := s 0 + c) (q := s (j + 1) + c) (by omega) (by omega)
        (by omega) attS attJ (by rw [hu0]; exact hB) (by rw [hwj]; exact hA2.symm)
  rcases Nat.lt_or_ge (t + 1) (s 1) with hti | hte
  swap
  · ---- x = w₀
    have ht : t = s 1 - 1 := by omega
    subst ht
    constructor
    · intro hB
      refine L2_UW hD hC (a := s (j + 1) - 1) (p := s i) (q := s 1 + c) (by omega) (by omega)
        (by omega) (hS.att i) attT hA2 ?_
      rw [hw0, show s (j + 1) - 1 + 1 = s (j + 1) by omega]; exact hB
    · intro hB
      refine L2_WW hD hC (a := s i) (p := s 1 - 1 + c) (q := s (j + 1) - 1 + c) (by omega)
        (by omega) (by omega) (by rw [show s 1 - 1 + c + 1 = s 1 + c by omega]; exact attT)
        (by rw [show s (j + 1) - 1 + c + 1 = s (j + 1) + c by omega]; exact attJ) ?_ ?_
      · rw [show s 1 - 1 + c = s 1 - 1 + c * 1 by ring, hD.per']; exact hB
      · rw [show s (j + 1) - 1 + c = s (j + 1) - 1 + c * 1 by ring, hD.per']; exact hA2.symm
  ---- 내부 x
  have harc : Arc G f H (f (s 0 + 1)) (f (s 1 - 1)) := by
    rcases hUW with h | h
    · have := uw_eq_pos hD hC hS hα h; omega
    · exact h
  obtain ⟨A1, hA1⟩ := harc
  obtain ⟨A2, hA2L⟩ := hA2
  have hT2 : t + 2 ≤ s 1 := by omega
  have ht2' : s 0 + 2 ≤ t := by omega
  have dQA : ∀ Q : List V, (∀ z ∈ Q, z ∈ A1) → ∀ z ∈ Q, z ∉ A2.reverse := by
    intro Q hQ z hzQ hzA
    obtain ⟨B', hB', hne⟩ := arc_meet hA1 hA2L ⟨z, hQ z hzQ, List.mem_reverse.mp hzA⟩
    refine L1_succ hD hC (b := s 0) (j := s i - s 0) (by omega) (by omega) (hS.att 0)
      (by rw [show s 0 + (s i - s 0) = s i by omega]; exact hS.att i) ⟨B', ?_⟩
    rwa [show s 0 + (s i - s 0) + 1 = s i + 1 by omega]
  have dAB : ∀ {y : V} {B : List V}, ArcL G f H (f t) y B → ∀ z ∈ A2.reverse, z ∉ B := by
    intro y B hB z hzA hzB
    obtain ⟨B', hB', hne⟩ := arc_meet hB hA2L ⟨z, hzB, List.mem_reverse.mp hzA⟩
    exact L4_noarc hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 (d := i) (m := s i + 1) (by omega) hir
      (by omega) (by omega) ⟨B', hB'⟩
  have hA2s := hA2L.symm
  have upT := PathL.ofUp hD (f := f) (G := G) (t := s 1) (k := s (j + 1) - s 1)
    (e := s (j + 1) - 1) (by omega) (by omega)
  have upI := PathL.ofUp hD (f := f) (G := G) (t := s i + 1) (k := s 0 + c - s i)
    (e := s 0 + c) (by omega) (by omega)
  have hI : (List.range' (s 0 + 1) (s 1 - 1 - s 0) ++ (List.range' (s 1) (s (j + 1) - s 1) ++
      (List.range' (s i + 1) (s 0 + c - s i) ++ List.range' (s (j + 1)) (s i - s (j + 1) + 1)))).Perm
      (List.range' (s 0 + 1) c) := by
    rw [range'_cat4 (a := s 0 + 1) (n := c) (b2 := s 1) (b3 := s (j + 1)) (b4 := s i + 1)
      (n1 := s 1 - 1 - s 0) (n2 := s (j + 1) - s 1) (n3 := s i - s (j + 1) + 1)
      (n4 := s 0 + c - s i) (by omega) (by omega) (by omega) (by omega)]
    rw [List.perm_iff_count]; intro w
    simp only [List.count_append]; omega
  have edge01 : G.Adj (f (s 1 - 1)) (f (s 1)) := by
    have := hD.adj (s 1 - 1); rwa [show s 1 - 1 + 1 = s 1 by omega] at this
  constructor
  · ---- v_{j+1}
    rintro ⟨B, hB⟩
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, hQA1, -⟩ :=
      ham_to_w hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att 0) (hS.att i)
    have dnJ := PathL.ofDn hD (f := f) (G := G) (t := s (j + 1)) (k := s i - s (j + 1) + 1)
      (e := s i) (by omega) (by omega)
    have full := hP.app (upT.arc hA2s (upI.app (hX.app dnJ hXL) (by rw [hv0]; exact hX0)))
      edge01
    have hcl := full.close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok4 hC hQn hXn (List.nodup_reverse.mpr hA2L.1) hB.1 hQo hXH
      hA2s.2.1 hB.2.1 (dQA Q hQA1) hQB (dAB hB)
    refine finish hD (s 0 + 1) ?_ hcl hOn hOo hI (by simp [hXne])
    rw [List.perm_iff_count]; intro w
    have h1 := List.perm_iff_count.mp hPp w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse] at h1 ⊢
    omega
  · ---- v_i
    rintro ⟨B, hB⟩
    obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB, hQA1, -⟩ :=
      ham_to_w hD hC hS hα ⟨A1, hA1⟩ ht2' hT2 hB hA1
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att 0) (hS.att (j + 1))
    have upJ := PathL.ofUp hD (f := f) (G := G) (t := s (j + 1)) (k := s i - s (j + 1) + 1)
      (e := s i) (by omega) (by omega)
    have full := hP.app (upT.arc hA2s (upI.app (hX.app upJ hXL) (by rw [hv0]; exact hX0)))
      edge01
    have hcl := full.close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok4 hC hQn hXn (List.nodup_reverse.mpr hA2L.1) hB.1 hQo hXH
      hA2s.2.1 hB.2.1 (dQA Q hQA1) hQB (dAB hB)
    refine finish hD (s 0 + 1) ?_ hcl hOn hOo hI (by simp [hXne])
    rw [List.perm_iff_count]; intro w
    have h1 := List.perm_iff_count.mp hPp w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse] at h1 ⊢
    omega

/-- **L5 (9)** (첨자 0): 호 u_i–w₀ (1 ≤ i < r) 이면 C[u₀, w₀) 에서 {v₁, v_i} 로 가는 호가 없다.
(8) 의 방향 뒤집기. -/
theorem L5_9_0 (hUW : f (s 0 + 1) = f (s 1 - 1) ∨ Arc G f H (f (s 0 + 1)) (f (s 1 - 1)))
    {i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hA : Arc G f H (f (s i + 1)) (f (s 1 - 1))) :
    ∀ t, s 0 < t → t + 1 < s 1 →
      ¬ Arc G f H (f t) (f (s 1)) ∧ ¬ Arc G f H (f t) (f (s i)) := by
  intro t ht1 ht2
  have hc := hD.three
  have hr := hS.r1
  obtain ⟨K, hK⟩ : ∃ K, K = c * (1 + s 1) := ⟨_, rfl⟩
  have hS' := (hS.shift 1).rev hD
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hr1 : s (r + 1) = s 1 + c := by rw [show r + 1 = 1 + r by omega, hS.per]
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgi := hS.gap hD hC i
  have hs1i : s 1 ≤ s i := hS.le hi
  have hsir : s (i + 1) ≤ s r := hS.le (by omega)
  have hs1K : s 1 ≤ c * s 1 := Nat.le_mul_of_pos_left _ (by omega)
  have hKe : c * (1 + s 1) = c + c * s 1 := by ring
  have hKr : s (r + 1) ≤ K := by omega
  obtain ⟨q0, -⟩ := sr_shift1 hD hS (j := 0) (by omega)
  obtain ⟨q1, -⟩ := sr_shift1 hD hS (j := 1) (by omega)
  obtain ⟨qa, -⟩ := sr_shift1 hD hS (j := r - i) (by omega)
  obtain ⟨qb, -⟩ := sr_shift1 hD hS (j := r - i + 1) (by omega)
  rw [show r + 1 - 0 = r + 1 by omega] at q0
  rw [show r + 1 - 1 = r by omega] at q1
  rw [show r + 1 - (r - i) = i + 1 by omega] at qa
  rw [show r + 1 - (r - i + 1) = i by omega] at qb
  rw [← hK] at q0 q1 qa qb
  have hsr : s r ≤ s (r + 1) := hS.le (by omega)
  have e_u0 : f (s r + 1) = f (s 0 + 1) := by
    rw [hper, show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  have e_w0 : f (s (r + 1) - 1) = f (s 1 - 1) := by
    rw [hr1, show s 1 + c - 1 = s 1 - 1 + c * 1 by omega, hD.per']
  -- 뒤집힌 순환의 u'₀, w'₀, w'_{r-i}, v'_{r-i+1}, v'₀
  have r_u0 : rv c f (sr c r (fun k => s (1 + k)) 0 + 1) = f (s 1 - 1) := by
    rw [q0, show K - s (r + 1) + 1 = K - (s (r + 1) - 1) by omega, rv_K' hD hK (by omega), e_w0]
  have r_w0 : rv c f (sr c r (fun k => s (1 + k)) 1 - 1) = f (s 0 + 1) := by
    rw [q1, show K - s r - 1 = K - (s r + 1) by omega, rv_K' hD hK (by omega), e_u0]
  have r_wj : rv c f (sr c r (fun k => s (1 + k)) (r - i + 1) - 1) = f (s i + 1) := by
    rw [qb, show K - s i - 1 = K - (s i + 1) by omega, rv_K' hD hK (by omega)]
  have r_vj : rv c f (sr c r (fun k => s (1 + k)) (r - i + 1)) = f (s i) := by
    rw [qb, rv_K' hD hK (by omega)]
  have r_v0 : rv c f (sr c r (fun k => s (1 + k)) 0) = f (s 1) := by
    rw [q0, rv_K' hD hK (by omega), hr1, show s 1 + c = s 1 + c * 1 by ring, hD.per']
  have hUW' : rv c f (sr c r (fun k => s (1 + k)) 0 + 1) =
      rv c f (sr c r (fun k => s (1 + k)) 1 - 1) ∨
      Arc G (rv c f) H (rv c f (sr c r (fun k => s (1 + k)) 0 + 1))
        (rv c f (sr c r (fun k => s (1 + k)) 1 - 1)) := by
    rw [r_u0, r_w0]
    rcases hUW with h | h
    · exact Or.inl h.symm
    · exact Or.inr (arc_to_rv hD h.symm)
  have hA' : Arc G (rv c f) H (rv c f (sr c r (fun k => s (1 + k)) 0 + 1))
      (rv c f (sr c r (fun k => s (1 + k)) (r - i + 1) - 1)) := by
    rw [r_u0, r_wj]; exact arc_to_rv hD hA.symm
  have L := L5_8_0 hD.rev (hC.rev hD) hS' hα hUW' (j := r - i) (by omega) (by omega) hA'
    (K - (t + c)) (by rw [q0]; omega) (by rw [q1]; omega)
  rw [rv_K' hD hK (by omega), show t + c = t + c * 1 by ring, hD.per', r_vj, r_v0] at L
  exact ⟨fun h => L.2 (arc_to_rv hD h), fun h => L.1 (arc_to_rv hD h)⟩

end L5sec

/-! ## OursBJ8 진술 형태 -/

section wrap
variable (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hα : AlphaLe G (r + 1))
include hD hC hS hα

lemma UW.toP {a : ℕ} (hUW : UW G f H c s r a) :
    f ((fun k => SS c s r (a + k)) 0 + 1) = f ((fun k => SS c s r (a + k)) 1 - 1) ∨
    Arc G f H (f ((fun k => SS c s r (a + k)) 0 + 1)) (f ((fun k => SS c s r (a + k)) 1 - 1)) := by
  simpa [UW, uu, ww] using hUW

theorem L5_7_full {a i j : ℕ} (hUW : UW G f H c s r a) (hj : 1 ≤ j) (hji : j < i) (hir : i < r)
    (harc : Arc G f H (uu c f s r (a + i)) (ww c f s r (a + j))) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + j + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + i)) := by
  intro t h1 h2
  have := L5_7_0 hD hC ((hS.toP hD).shift a) (AlphaLe.toP hα) (UW.toP hD hC hS hα hUW) hj hji hir
    (by simpa [uu, ww, Nat.add_assoc] using harc) t (by simpa using h1) h2
  simpa [vv, Nat.add_assoc] using this

theorem L5_8_full {a j : ℕ} (hUW : UW G f H c s r a) (hj : 1 ≤ j) (hjr : j < r)
    (harc : Arc G f H (uu c f s r a) (ww c f s r (a + j))) :
    ∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + j + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r a) := by
  intro t h1 h2
  have := L5_8_0 hD hC ((hS.toP hD).shift a) (AlphaLe.toP hα) (UW.toP hD hC hS hα hUW) hj hjr
    (by simpa [uu, ww, Nat.add_assoc] using harc) t (by simpa using h1) h2
  simpa [vv, Nat.add_assoc] using this

theorem L5_9_full {a i : ℕ} (hUW : UW G f H c s r a) (hi : 1 ≤ i) (hir : i < r)
    (harc : Arc G f H (uu c f s r (a + i)) (ww c f s r a)) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r (a + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + i)) := by
  intro t h1 h2
  have := L5_9_0 hD hC ((hS.toP hD).shift a) (AlphaLe.toP hα) (UW.toP hD hC hS hα hUW) hi hir
    (by simpa [uu, ww, Nat.add_assoc] using harc) t (by simpa using h1) (by omega)
  simpa [vv, Nat.add_assoc] using this

end wrap

end OMA.BJ

/- ===== OursBJL7 ===== -/
/-!
# BJ L7, L7′ (leanprep)

L7 (첨자 0): 호 A = u₀–w₀ 와 u₀ 에서 L_d (1 ≤ d < r) 내부로 가는 호가 있으면
C(u₀, w₀] 에서 {v_{d+1}, v₀} 로 가는 호가 없다.
* v_{d+1} 쪽: L6 → L5 (7)/(8).
* v₀ 쪽: y 를 u₀ 와 호로 이어진 L_d 의 마지막 점으로 잡고 (내림 귀납), y⁺–u_l (d < l < r) 로
  새 순환을 만든다. 내부가 한 점이고 호 A 가 B 와 만나면 u₀ 를 건너뛰는 순환을 쓴다.
L7′ 은 방향 뒤집기.
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

section L7sec
variable (hD : Cy G c f) (hC : Comp G f H) (hS : PAttSeq G f H c r s)
  (hα : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) → I.card ≤ r + 1)
include hD hC hS hα

/-- L7 의 새 순환. -/
lemma L7_cycle (hA1 : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) {d m l : ℕ} (hd1 : 1 ≤ d)
    (hdr : d < r) (hm1 : s d + 1 < m) (hm2 : m + 1 < s (d + 1))
    (hB : Arc G f H (f (s 0 + 1)) (f m)) (hl1 : d < l) (hlr : l < r)
    (hadj : G.Adj (f (m + 1)) (f (s l + 1))) {t : ℕ} (ht1 : s 0 + 1 < t) (ht2 : t < s 1)
    (hB' : Arc G f H (f t) (f (s 0))) : False := by
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgd := hS.gap hD hC d
  have hs1d : s 1 ≤ s d := hS.le hd1
  have hsdl : s (d + 1) ≤ s l := hS.le hl1
  have hgl := hS.gap hD hC l
  have hslr : s (l + 1) ≤ s r := hS.le (by omega)
  have hv0 : f (s 0 + c) = f (s 0) := by rw [show s 0 + c = s 0 + c * 1 by ring, hD.per']
  obtain ⟨A1, hA1L⟩ := hA1
  obtain ⟨Bl, hBL⟩ := hB
  obtain ⟨B'l, hB'L⟩ := hB'
  have hB'c : ArcL G f H (f t) (f (s 0 + c)) B'l := by rw [hv0]; exact hB'L
  -- 공통 조각
  obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att 1) (hS.att l)
  have dnY := PathL.ofDn hD (f := f) (G := G) (t := s 1) (k := m - s 1 + 1) (e := m)
    (by omega) (by omega)
  have dnL := PathL.ofDn hD (f := f) (G := G) (t := m + 1) (k := s l - m) (e := s l)
    (by omega) (by omega)
  have upL := PathL.ofUp hD (f := f) (G := G) (t := s l + 1) (k := s 0 + c - s l)
    (e := s 0 + c) (by omega) (by omega)
  have rest := dnY.app (hX.app (dnL.app upL hadj) hXL) hX0
  -- B 와 B' 는 만나지 않는다 (v₀, u₀ 이웃)
  have dBB' : ∀ z ∈ Bl, z ∉ B'l := by
    intro z hz hz'
    obtain ⟨E, hE, hne⟩ := arc_meet hB'L.symm hBL ⟨z, List.mem_reverse.mpr hz', hz⟩
    exact arc_consec hD hE (by simpa using hne)
  have hI4 : (List.range' (s 0 + 1) (s 1 - 1 - s 0) ++ (List.range' (s 1) (m - s 1 + 1) ++
      (List.range' (m + 1) (s l - m) ++ List.range' (s l + 1) (s 0 + c - s l)))).Perm
      (List.range' (s 0 + 1) c) := by
    rw [range'_cat4 (a := s 0 + 1) (n := c) (b2 := s 1) (b3 := m + 1) (b4 := s l + 1)
      (n1 := s 1 - 1 - s 0) (n2 := m - s 1 + 1) (n3 := s l - m) (n4 := s 0 + c - s l)
      (by omega) (by omega) (by omega) (by omega)]
  -- 주 순환: L_0 경로 P (f t → u₀) 와 순환 밖 Q
  have main : ∀ P Q : List V, PathL G P (f t) (f (s 0 + 1)) →
      P.Perm (Q ++ (List.range' (s 0 + 1) (s 1 - 1 - s 0)).map f) → Q.Nodup →
      (∀ z ∈ Q, (∀ t, f t ≠ z) ∧ z ∉ H) → (∀ z ∈ Q, z ∉ B'l) → (∀ z ∈ Q, z ∉ Bl) → False := by
    intro P Q hP hPp hQn hQo hQB' hQB
    have full := hP.arc hBL rest
    have hcl := full.close_arc hB'c
    obtain ⟨hOn, hOo⟩ := O_ok4 hC hQn hXn hBL.1 hB'L.1 hQo hXH hBL.2.1 hB'L.2.1 hQB hQB' dBB'
    refine finish hD (s 0 + 1) ?_ hcl hOn hOo hI4 (by simp [hXne])
    rw [List.perm_iff_count]; intro w
    have h1 := List.perm_iff_count.mp hPp w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse] at h1 ⊢
    omega
  rcases Nat.lt_or_ge (t + 1) (s 1) with hti | hte
  swap
  · ---- x = w₀: P = C⁻[w₀, u₀]
    have ht : t = s 1 - 1 := by omega
    subst ht
    refine main (dn f (s 0 + 1) (s 1 - 1 - s 0)) [] (PathL.ofDn hD (by omega) (by omega)) ?_
      (by simp) (by simp) (by simp) (by simp)
    simp [dn, List.reverse_perm]
  ---- 내부 x
  obtain ⟨P, Q, hP, hPp, hQn, hQo, hQB', hQA, hQs⟩ :=
    ham_to_u hD hC hS hα ⟨A1, hA1L⟩ (by omega) (by omega) hB'L hA1L
  by_cases hQB : ∀ z ∈ Q, z ∉ Bl
  · exact main P Q hP hPp hQn hQo hQB' hQB
  ---- 내부 한 점이고 A 가 B 와 만남: u₀ 를 건너뛰는 순환
  push_neg at hQB
  obtain ⟨z, hzQ, hzB⟩ := hQB
  obtain ⟨ht, hT⟩ := hQs (List.ne_nil_of_mem hzQ)
  obtain ⟨E, hE, hEne⟩ := arc_meet hA1L.symm hBL.symm
    ⟨z, List.mem_reverse.mpr (hQA z hzQ), List.mem_reverse.mpr hzB⟩
  have hw : G.Adj (f t) (f (s 1 - 1)) :=
    L4_w hD hC hS hα ⟨A1, hA1L⟩ t (by omega) (by omega)
  have full := ((PathL.single (G := G) (f t)).app (PathL.single _) hw).arc hE rest
  have hcl := full.close_arc hB'c
  have dEB' : ∀ z ∈ E, z ∉ B'l := by
    intro z hz hz'
    obtain ⟨E2, hE2, -⟩ := arc_meet hB'L hE.symm ⟨z, hz', List.mem_reverse.mpr hz⟩
    exact L4_noarc hD hC hS hα ⟨A1, hA1L⟩ (t := t) (by omega) (by omega) (d := d) (m := m) hd1 hdr
      (by omega) (by omega) ⟨E2, hE2⟩
  have hEo : ∀ z ∈ E, (∀ t, f t ≠ z) ∧ z ∉ H := hE.2.1
  obtain ⟨hOn, hOo⟩ := O_ok4 (Q := []) hC (by simp) hXn hE.1 hB'L.1 (by simp) hXH hEo hB'L.2.1
    (by simp) (by simp) dEB'
  refine finish' hD (s 0 + 2) (c - 1) (I := List.range' (s 0 + 2) 2 ++ (List.range' (s 1) (m - s 1 + 1) ++
      (List.range' (m + 1) (s l - m) ++ List.range' (s l + 1) (s 0 + c - s l)))) ?_ hcl hOn hOo ?_
    (by omega) ?_
  · rw [List.perm_iff_count]; intro w
    rw [show [f t] = (List.range' t 1).map f by simp,
      show [f (s 1 - 1)] = (List.range' (s 1 - 1) 1).map f by simp,
      show List.range' (s 0 + 2) 2 = List.range' t 1 ++ List.range' (s 1 - 1) 1 by
        rw [ht, show s 1 - 1 = s 0 + 2 + 1 by omega]; simp [List.range'_succ]]
    simp only [List.nil_append, List.append_assoc, List.map_append, List.count_append, count_dn,
      count_up, List.count_reverse]
    omega
  · rw [range'_cat4 (a := s 0 + 2) (n := c - 1) (b2 := s 1) (b3 := m + 1) (b4 := s l + 1)
      (n1 := 2) (n2 := m - s 1 + 1) (n3 := s l - m) (n4 := s 0 + c - s l)
      (by omega) (by omega) (by omega) (by omega)]
  · have := List.length_pos_iff.mpr hXne
    have := List.length_pos_iff.mpr hEne
    simp only [List.nil_append, List.length_append]
    omega

/-- **L7** (첨자 0). -/
theorem L7_0 (hA1 : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) {d m : ℕ} (hd1 : 1 ≤ d) (hdr : d < r)
    (hm1 : s d < m) (hm2 : m < s (d + 1)) (hB : Arc G f H (f (s 0 + 1)) (f m)) :
    ∀ t, s 0 + 1 < t → t < s 1 →
      ¬ Arc G f H (f t) (f (s (d + 1))) ∧ ¬ Arc G f H (f t) (f (s 0)) := by
  intro t ht1 ht2
  have hc := hD.three
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgd := hS.gap hD hC d
  have hs1d : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  have hur : f (s r + 1) = f (s 0 + 1) := by
    rw [hper, show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  have hUW : f (s 0 + 1) = f (s 1 - 1) ∨ Arc G f H (f (s 0 + 1)) (f (s 1 - 1)) := Or.inr hA1
  -- y ≠ u_d (L1)
  have notU : ∀ m', m' = s d + 1 → ¬ Arc G f H (f (s 0 + 1)) (f m') := by
    rintro m' rfl hB
    exact L1_succ hD hC (b := s 0) (j := s d - s 0) (by omega) (by omega) (hS.att 0)
      (by rw [show s 0 + (s d - s 0) = s d by omega]; exact hS.att d)
      (by rw [show s 0 + (s d - s 0) + 1 = s d + 1 by omega]; exact hB)
  -- 호 u₀–w_d 이면 L5 (8)
  have viaW : Arc G f H (f (s 0 + 1)) (f (s (d + 1) - 1)) →
      ¬ Arc G f H (f t) (f (s (d + 1))) ∧ ¬ Arc G f H (f t) (f (s 0)) :=
    fun h => L5_8_0 hD hC hS hα hUW hd1 hdr h t ht1 ht2
  refine ⟨?_, ?_⟩
  · ---- v_{d+1}: L6 → L5
    obtain ⟨-, e, he1, he2, hwe⟩ := L6_0 hD hC hS hα hd1 hdr hm1 hm2 hB
    rcases Nat.lt_or_ge e r with her | her
    · exact (L5_7_0 hD hC hS hα hUW (i := e) (j := d) hd1 he1 her hwe.symm t (by omega) ht2).1
    · have : e = r := by omega
      subst this
      rw [hur] at hwe
      exact (viaW hwe.symm).1
  · ---- v₀: 내림 귀납
    have key : ∀ n m, s (d + 1) - m = n → s d < m → m < s (d + 1) →
        Arc G f H (f (s 0 + 1)) (f m) → ¬ Arc G f H (f t) (f (s 0)) := by
      intro n
      induction n with
      | zero => intro m hn h1 h2; omega
      | succ n ih =>
        intro m hn h1 h2 hBm
        rcases Nat.lt_or_ge (m + 1) (s (d + 1)) with hlt | hge
        · have hm1' : s d + 1 < m := by
            rcases Nat.lt_or_ge (s d + 1) m with h | h
            · exact h
            · exact absurd hBm (notU m (by omega))
          obtain ⟨l, hl1, hlr, hadj⟩ := L6_step hD hC hS hα hd1 hdr hm1' hlt hdr le_rfl
            (by rw [hur]; exact hBm.symm)
          rcases Nat.lt_or_ge l r with hl | hl
          · exact fun hB' => L7_cycle hD hC hS hα hA1 hd1 hdr hm1' hlt hBm hl1 hl hadj ht1 ht2 hB'
          · have : l = r := by omega
            subst this
            rw [hur] at hadj
            exact ih (m + 1) (by omega) (by omega) hlt (arc_of_adj hadj.symm)
        · have : m = s (d + 1) - 1 := by omega
          subst this
          exact (viaW hBm).2
    exact key _ m rfl hm1 hm2 hB

/-- **L7′** (첨자 0, L7 의 방향 뒤집기): 호 A = u₀–w₀ 와 w₀ 에서 L_d 내부로 가는 호가 있으면
C[u₀, w₀) 에서 {v_d, v₁} 로 가는 호가 없다. -/
theorem L7'_0 (hA1 : Arc G f H (f (s 0 + 1)) (f (s 1 - 1))) {d m : ℕ} (hd1 : 1 ≤ d) (hdr : d < r)
    (hm1 : s d < m) (hm2 : m < s (d + 1)) (hB : Arc G f H (f (s 1 - 1)) (f m)) :
    ∀ t, s 0 < t → t + 1 < s 1 →
      ¬ Arc G f H (f t) (f (s d)) ∧ ¬ Arc G f H (f t) (f (s 1)) := by
  intro t ht1 ht2
  have hc := hD.three
  have hr := hS.r1
  obtain ⟨K, hK⟩ : ∃ K, K = c * (1 + s 1) := ⟨_, rfl⟩
  have hS' := (hS.shift 1).rev hD
  have hper := hS.per 0
  simp only [Nat.zero_add] at hper
  have hr1 : s (r + 1) = s 1 + c := by rw [show r + 1 = 1 + r by omega, hS.per]
  have hg0 := hS.gap hD hC 0
  simp only [Nat.zero_add] at hg0
  have hgd := hS.gap hD hC d
  have hs1d : s 1 ≤ s d := hS.le hd1
  have hsd1 : s (d + 1) ≤ s r := hS.le (by omega)
  have hs1K : s 1 ≤ c * s 1 := Nat.le_mul_of_pos_left _ (by omega)
  have hKe : c * (1 + s 1) = c + c * s 1 := by ring
  have hKr : s (r + 1) ≤ K := by omega
  obtain ⟨q0, -⟩ := sr_shift1 hD hS (j := 0) (by omega)
  obtain ⟨q1, -⟩ := sr_shift1 hD hS (j := 1) (by omega)
  obtain ⟨qa, -⟩ := sr_shift1 hD hS (j := r - d) (by omega)
  obtain ⟨qb, -⟩ := sr_shift1 hD hS (j := r - d + 1) (by omega)
  rw [show r + 1 - 0 = r + 1 by omega] at q0
  rw [show r + 1 - 1 = r by omega] at q1
  rw [show r + 1 - (r - d) = d + 1 by omega] at qa
  rw [show r + 1 - (r - d + 1) = d by omega] at qb
  rw [← hK] at q0 q1 qa qb
  have hsr : s r ≤ s (r + 1) := hS.le (by omega)
  have hsdd := hS.lt (show d < d + 1 by omega)
  have e_u0 : f (s r + 1) = f (s 0 + 1) := by
    rw [hper, show s 0 + c + 1 = s 0 + 1 + c * 1 by ring, hD.per']
  have e_w0 : f (s (r + 1) - 1) = f (s 1 - 1) := by
    rw [hr1, show s 1 + c - 1 = s 1 - 1 + c * 1 by omega, hD.per']
  have r_u0 : rv c f (sr c r (fun k => s (1 + k)) 0 + 1) = f (s 1 - 1) := by
    rw [q0, show K - s (r + 1) + 1 = K - (s (r + 1) - 1) by omega, rv_K' hD hK (by omega), e_w0]
  have r_w0 : rv c f (sr c r (fun k => s (1 + k)) 1 - 1) = f (s 0 + 1) := by
    rw [q1, show K - s r - 1 = K - (s r + 1) by omega, rv_K' hD hK (by omega), e_u0]
  have r_vd : rv c f (sr c r (fun k => s (1 + k)) (r - d + 1)) = f (s d) := by
    rw [qb, rv_K' hD hK (by omega)]
  have r_v0 : rv c f (sr c r (fun k => s (1 + k)) 0) = f (s 1) := by
    rw [q0, rv_K' hD hK (by omega), hr1, show s 1 + c = s 1 + c * 1 by ring, hD.per']
  have hA1' : Arc G (rv c f) H (rv c f (sr c r (fun k => s (1 + k)) 0 + 1))
      (rv c f (sr c r (fun k => s (1 + k)) 1 - 1)) := by
    rw [r_u0, r_w0]; exact arc_to_rv hD hA1.symm
  have hB' : Arc G (rv c f) H (rv c f (sr c r (fun k => s (1 + k)) 0 + 1)) (rv c f (K - m)) := by
    rw [r_u0, rv_K' hD hK (by omega)]; exact arc_to_rv hD hB
  have f1 : sr c r (fun k => s (1 + k)) (r - d) < K - m := by rw [qa]; omega
  have f2 : K - m < sr c r (fun k => s (1 + k)) (r - d + 1) := by rw [qb]; omega
  have L := L7_0 hD.rev (hC.rev hD) hS' hα hA1' (d := r - d) (m := K - m) (by omega) (by omega)
    f1 f2 hB' (K - (t + c)) (by rw [q0]; omega) (by rw [q1]; omega)
  rw [rv_K' hD hK (by omega), show t + c = t + c * 1 by ring, hD.per', r_vd, r_v0] at L
  exact ⟨fun h => L.1 (arc_to_rv hD h), fun h => L.2 (arc_to_rv hD h)⟩

end L7sec

/-! ## OursBJ8 진술 형태 -/

section wrap
variable (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hα : AlphaLe G (r + 1))
include hD hC hS hα

theorem L7_full {a d : ℕ} (_hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (uu c f s r a) (a + d)) :
    ∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + d + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r a) := by
  intro t h1 h2
  obtain ⟨m, hm1, hm2, hB⟩ := h
  have := L7_0 hD hC ((hS.toP hD).shift a) (AlphaLe.toP hα) (by simpa [uu, ww] using harc)
    (d := d) (m := m) hd hdr hm1 (by simpa [Nat.add_assoc] using hm2) (by simpa [uu] using hB)
    t (by simpa using h1) h2
  simpa [vv, Nat.add_assoc] using this

theorem L7'_full {a d : ℕ} (_hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (ww c f s r a) (a + d)) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r (a + d)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + 1)) := by
  intro t h1 h2
  obtain ⟨m, hm1, hm2, hB⟩ := h
  have := L7'_0 hD hC ((hS.toP hD).shift a) (AlphaLe.toP hα) (by simpa [uu, ww] using harc)
    (d := d) (m := m) hd hdr hm1 (by simpa [Nat.add_assoc] using hm2) (by simpa [ww] using hB)
    t (by simpa using h1) (by omega)
  simpa [vv, Nat.add_assoc] using this

end wrap

end OMA.BJ

/- ===== OursBJLP ===== -/
/-!
# leanprep 내보내기 묶음 (L1～L7). OursBJAux 는 이 파일을 import 한다.
-/

/- ===== OursBJRot ===== -/
/-!
# BJ 회전: 부착 첨자 `a` 를 `0` 으로
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-- 순환을 `b` 만큼 돌린 것. -/
def rotf (f : ℕ → V) (b : ℕ) : ℕ → V := fun t => f (t + b)

/-- 부착 첨자 `a` 를 0 으로 옮긴 첨자열. -/
def rots (c : ℕ) (s : ℕ → ℕ) (r a : ℕ) : ℕ → ℕ := fun i => SS c s r (a + i) - SS c s r a

lemma _root_.OMA.BondyK.Cy.rot (hD : Cy G c f) (b : ℕ) : Cy G c (rotf f b) where
  three := hD.three
  per t := by simp only [rotf]; rw [show t + c + b = t + b + c by omega, hD.per]
  adj t := by simp only [rotf]; rw [show t + 1 + b = t + b + 1 by omega]; exact hD.adj _
  inj i j hi hj h := by
    by_contra hne
    exact hD.ne_of_window (b := b) (by omega) (by omega) (by omega) (by omega)
      (by omega) h
  long := hD.long

lemma _root_.OMA.BondyK.Cy.exists_eq_rot (hD : Cy G c f) (b t : ℕ) : ∃ t', f (t' + b) = f t := by
  have hc := hD.three
  refine ⟨t + c * b - b, ?_⟩
  have : b ≤ t + c * b := by nlinarith
  rw [show t + c * b - b + b = t + c * b by omega, hD.per']

lemma Comp.rot (hD : Cy G c f) (hC : Comp G f H) (b : ℕ) : Comp G (rotf f b) H where
  off x hx t := hC.off x hx _
  cl x hx y hxy := by
    rcases hC.cl x hx y hxy with h | ⟨t, rfl⟩
    · exact Or.inl h
    · obtain ⟨t', e⟩ := hD.exists_eq_rot b t
      exact Or.inr ⟨t', e⟩
  conn := hC.conn

lemma Arc.rot_iff (hD : Cy G c f) (b : ℕ) {x y : V} :
    Arc G (rotf f b) H x y ↔ Arc G f H x y := by
  constructor
  · rintro ⟨A, h1, h2, h3⟩
    refine ⟨A, h1, fun z hz => ⟨fun t e => ?_, (h2 z hz).2⟩, h3⟩
    obtain ⟨t', e'⟩ := hD.exists_eq_rot b t
    exact (h2 z hz).1 t' (by simp only [rotf]; rw [e', e])
  · rintro ⟨A, h1, h2, h3⟩
    exact ⟨A, h1, fun z hz => ⟨fun t e => (h2 z hz).1 _ e, (h2 z hz).2⟩, h3⟩

/-! ### 확장 첨자의 성질 -/

lemma AttSeq.SS_add_rm (hS : AttSeq G f H c s r) (i m : ℕ) :
    SS c s r (i + r * m) = SS c s r i + c * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + r * (m + 1) = (i + r * m) + r by ring, hS.SS_add_r, ih]; ring

lemma AttSeq.SS_lt (hS : AttSeq G f H c s r) {i j : ℕ} (h : i < j) :
    SS c s r i + 2 ≤ SS c s r j := by
  have := hS.SS_mono h.le; omega

lemma AttSeq.SS_lt_iff (hS : AttSeq G f H c s r) {i j : ℕ} :
    SS c s r i < SS c s r j ↔ i < j := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have := hS.SS_mono h'; omega
  · intro h; have := hS.SS_lt h; omega

lemma AttSeq.SS_zero (hS : AttSeq G f H c s r) : SS c s r 0 = s 0 := by simp [SS]

lemma AttSeq.att_SS (hD : Cy G c f) (hS : AttSeq G f H c s r) (i : ℕ) :
    Att G f H (SS c s r i) := by
  have hr0 : 0 < r := by have := hS.two; omega
  obtain ⟨z, hz, hzz⟩ := hS.att (i % r) (Nat.mod_lt _ hr0)
  exact ⟨z, hz, by unfold SS; rw [hD.per']; exact hzz⟩

lemma AttSeq.exists_SS (hD : Cy G c f) (hS : AttSeq G f H c s r) {t : ℕ} (ht : s 0 ≤ t)
    (hA : Att G f H t) : ∃ i, SS c s r i = t := by
  have hc := hD.three
  have hr0 : 0 < r := by have := hS.two; omega
  set m := (t - s 0) / c
  set t0 := s 0 + (t - s 0) % c
  have ht0 : t = t0 + c * m := by
    have := Nat.div_add_mod (t - s 0) c; simp only [t0, m]; omega
  have hw : t0 < s 0 + c := by simp only [t0]; have := Nat.mod_lt (t - s 0) (by omega : c > 0); omega
  have hA0 : Att G f H t0 := by
    obtain ⟨z, hz, hzz⟩ := hA; refine ⟨z, hz, ?_⟩; rw [ht0, hD.per'] at hzz; exact hzz
  obtain ⟨j, hj, hjt⟩ := hS.only t0 (by simp [t0]) hw hA0
  refine ⟨j + r * m, ?_⟩
  unfold SS
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ hr0,
    Nat.div_eq_of_lt hj, hjt, ht0]; ring

/-! ### 회전한 첨자열 -/

lemma AttSeq.SS_rot (hS : AttSeq G f H c s r) (a i : ℕ) :
    SS c (rots c s r a) r i = SS c s r (a + i) - SS c s r a := by
  have hr0 : 0 < r := by have := hS.two; omega
  have e1 : SS c s r (a + i) = SS c s r (a + i % r) + c * (i / r) := by
    rw [← hS.SS_add_rm]; congr 1; have := Nat.mod_add_div i r; omega
  have e2 := hS.SS_mono (show a ≤ a + i % r by omega)
  simp only [SS, rots] at *
  omega

lemma AttSeq.rot (hD : Cy G c f) (hS : AttSeq G f H c s r) (a : ℕ) :
    AttSeq G (rotf f (SS c s r a)) H c (rots c s r a) r where
  two := hS.two
  gap i hi := by
    simp only [rots]
    have := hS.SS_succ (a + i); have := hS.SS_mono (show a ≤ a + i by omega)
    rw [show a + (i + 1) = a + i + 1 by omega]; omega
  wrap := by simp only [rots]; rw [hS.SS_add_r]; simp
  att i hi := by
    have := hS.att_SS hD (a + i)
    have hle := hS.SS_mono (show a ≤ a + i by omega)
    obtain ⟨z, hz, hzz⟩ := this
    exact ⟨z, hz, by simp only [rotf, rots]; rw [show SS c s r (a + i) - SS c s r a + SS c s r a
      = SS c s r (a + i) by omega]; exact hzz⟩
  only t h1 h2 hA := by
    simp only [rots, add_zero, Nat.sub_self, zero_add] at h1 h2
    have hA' : Att G f H (t + SS c s r a) := hA
    have hs0 : s 0 ≤ t + SS c s r a := by
      have := hS.SS_mono (Nat.zero_le a); rw [hS.SS_zero] at this; omega
    obtain ⟨i', hi'⟩ := hS.exists_SS hD hs0 hA'
    have hlo : a ≤ i' := by
      by_contra h; push Not at h; have := hS.SS_lt h; omega
    have hhi : i' < a + r := by
      by_contra h; push Not at h; have := hS.SS_mono h; rw [hS.SS_add_r] at this
      omega
    refine ⟨i' - a, by omega, ?_⟩
    simp only [rots]; rw [show a + (i' - a) = i' by omega, hi']; omega

/-! ### 꼭짓점 이름의 이동 -/

variable (hS : AttSeq G f H c s r) (a : ℕ)
include hS

lemma uu_rot (i : ℕ) : uu c (rotf f (SS c s r a)) (rots c s r a) r i = uu c f s r (a + i) := by
  unfold uu rotf; rw [hS.SS_rot]
  have := hS.SS_mono (show a ≤ a + i by omega); congr 1; omega

lemma vv_rot (i : ℕ) : vv c (rotf f (SS c s r a)) (rots c s r a) r i = vv c f s r (a + i) := by
  unfold vv rotf; rw [hS.SS_rot]
  have := hS.SS_mono (show a ≤ a + i by omega); congr 1; omega

lemma ww_rot (i : ℕ) : ww c (rotf f (SS c s r a)) (rots c s r a) r i = ww c f s r (a + i) := by
  unfold ww rotf; rw [hS.SS_rot]
  have := hS.SS_lt (show a < a + (i + 1) by omega)
  rw [show a + (i + 1) = a + i + 1 by omega] at *; congr 1; omega

lemma pp_rot (i : ℕ) : pp c (rotf f (SS c s r a)) (rots c s r a) r i = pp c f s r (a + i) := by
  unfold pp rotf; rw [hS.SS_rot]
  have := hS.SS_mono (show a ≤ a + i by omega); congr 1; omega

lemma qq_rot (i : ℕ) : qq c (rotf f (SS c s r a)) (rots c s r a) r i = qq c f s r (a + i) := by
  unfold qq rotf; rw [hS.SS_rot]
  have := hS.SS_lt (show a < a + (i + 1) by omega)
  rw [show a + (i + 1) = a + i + 1 by omega] at *; congr 1; omega

lemma len_rot (i : ℕ) : len c (rots c s r a) r i = len c s r (a + i) := by
  unfold len; rw [hS.SS_rot, hS.SS_rot]
  have := hS.SS_mono (show a ≤ a + i by omega)
  rw [show a + (i + 1) = a + i + 1 by omega]; omega

end OMA.BJ

/- ===== OursBJAux ===== -/
/-!
# BJ 보조: 확장 첨자의 위치 찾기, 주기성, U·W 셈
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

lemma _root_.OMA.BondyK.Cy.win (hD : Cy G c f) (b t : ℕ) :
    ∃ t', b ≤ t' ∧ t' < b + c ∧ f t' = f t := by
  have hc := hD.three
  obtain ⟨t1, h1, h2, h3⟩ := hD.exists_window (b + c - 1) t
  exact ⟨t1 - c, by omega, by omega, by rw [← h3, hD.shift (show t1 = t1 - c + c by omega)]⟩

section
variable (hS : AttSeq G f H c s r)
include hS

lemma AttSeq.locSS {a t : ℕ} (h1 : SS c s r a ≤ t) (h2 : t < SS c s r a + c) :
    ∃ d < r, SS c s r (a + d) ≤ t ∧ t < SS c s r (a + d + 1) := by
  classical
  have hr := hS.two
  set d := Nat.findGreatest (fun d => d < r ∧ SS c s r (a + d) ≤ t) r with hdef
  have hd : d < r ∧ SS c s r (a + d) ≤ t :=
    Nat.findGreatest_spec (P := fun d => d < r ∧ SS c s r (a + d) ≤ t) (m := 0) (by omega)
      ⟨by omega, by simpa using h1⟩
  refine ⟨d, hd.1, hd.2, ?_⟩
  by_contra hle; push Not at hle
  rcases Nat.lt_or_ge (d + 1) r with h | h
  · have := Nat.le_findGreatest (P := fun d => d < r ∧ SS c s r (a + d) ≤ t) (m := d + 1)
      (Nat.le_of_lt h) ⟨h, hle⟩
    rw [← hdef] at this; omega
  · have e : a + d + 1 = a + r := by omega
    rw [e, hS.SS_add_r] at hle; omega

lemma AttSeq.SS_lt_r {i : ℕ} (hi : i < r) : SS c s r i = s i := by
  simp [SS, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]

lemma AttSeq.SS_r : SS c s r r = s 0 + c := by
  have := hS.SS_add_r 0; simpa [hS.SS_zero] using this

lemma AttSeq.SS_mod (i : ℕ) : SS c s r i = SS c s r (i % r) + c * (i / r) := by
  have := hS.SS_add_rm (i % r) (i / r); rw [Nat.mod_add_div] at this; exact this

variable (hD : Cy G c f)
include hD

lemma uu_mod (i : ℕ) : uu c f s r i = uu c f s r (i % r) := by
  unfold uu; rw [hS.SS_mod i, show SS c s r (i % r) + c * (i / r) + 1 = SS c s r (i % r) + 1
    + c * (i / r) by ring, hD.per']

lemma vv_mod (i : ℕ) : vv c f s r i = vv c f s r (i % r) := by
  unfold vv; rw [hS.SS_mod i, hD.per']

lemma ww_mod (i : ℕ) : ww c f s r i = ww c f s r (i % r) := by
  unfold ww
  have e1 := hS.SS_add_rm (i % r + 1) (i / r)
  rw [show i % r + 1 + r * (i / r) = i + 1 by have := Nat.mod_add_div i r; omega] at e1
  have := hS.SS_succ (i % r)
  rw [e1, show SS c s r (i % r + 1) + c * (i / r) - 1 = SS c s r (i % r + 1) - 1 + c * (i / r) by
    omega, hD.per']

lemma uu_add_r (i : ℕ) : uu c f s r (i + r) = uu c f s r i := by
  rw [uu_mod hS hD, uu_mod hS hD i]; simp

lemma ww_add_r (i : ℕ) : ww c f s r (i + r) = ww c f s r i := by
  rw [ww_mod hS hD, ww_mod hS hD i]; simp

lemma vv_add_r (i : ℕ) : vv c f s r (i + r) = vv c f s r i := by
  rw [vv_mod hS hD, vv_mod hS hD i]; simp

/-- 구간 안 (양끝 제외) 은 부착점이 아니다. -/
lemma AttSeq.free {i t : ℕ} (h1 : SS c s r i < t) (h2 : t < SS c s r (i + 1)) :
    ¬ Att G f H t := (hS.toP hD).free i t h1 h2

lemma uu_not_adjH {i : ℕ} {z : V} (hz : z ∈ H) : ¬ G.Adj (uu c f s r i) z := by
  intro h; have := hS.SS_succ i
  exact hS.free hD (i := i) (t := SS c s r i + 1) (by omega) (by omega) ⟨z, hz, h⟩

lemma ww_not_adjH {i : ℕ} {z : V} (hz : z ∈ H) : ¬ G.Adj (ww c f s r i) z := by
  intro h; have := hS.SS_succ i
  exact hS.free hD (i := i) (t := SS c s r (i + 1) - 1) (by omega) (by omega) ⟨z, hz, h⟩

/-- 순환 위 꼭짓점의 위치: 기준 `a` 에서 `d` 번째 구간 `[SS (a+d), SS (a+d+1))`. -/
lemma AttSeq.place (a t : ℕ) : ∃ d < r, ∃ t', SS c s r (a + d) ≤ t' ∧
    t' < SS c s r (a + d + 1) ∧ f t' = f t := by
  obtain ⟨t', h1, h2, h3⟩ := hD.win (SS c s r a) t
  obtain ⟨d, hd, e1, e2⟩ := hS.locSS h1 h2
  exact ⟨d, hd, t', e1, e2, h3⟩

/-- 창 안 단사. -/
lemma AttSeq.inj_win {a t t' : ℕ} (h1 : SS c s r a ≤ t) (h2 : t < SS c s r a + c)
    (h3 : SS c s r a ≤ t') (h4 : t' < SS c s r a + c) (he : f t = f t') : t = t' := by
  by_contra hne; exact hD.ne_of_window h1 h2 h3 h4 hne he

variable (hC : Comp G f H)
include hC

/-- L1 (U): 서로 다른 (법 r) 두 u 사이에는 호가 없다. -/
lemma uu_uu {m n : ℕ} (h : m < n) (h2 : n < m + r) :
    ¬ Arc G f H (uu c f s r m) (uu c f s r n) := by
  have e1 := hS.SS_lt h
  have e2 := hS.SS_lt h2; rw [hS.SS_add_r] at e2
  have := L1_succ hD hC (b := SS c s r m) (j := SS c s r n - SS c s r m) (by omega) (by omega)
    (hS.att_SS hD m) (by
      rw [show SS c s r m + (SS c s r n - SS c s r m) = SS c s r n by omega]
      exact hS.att_SS hD n)
  unfold uu; rwa [show SS c s r m + (SS c s r n - SS c s r m) + 1 = SS c s r n + 1 by omega] at this

/-- L1 (W). -/
lemma ww_ww {m n : ℕ} (h : m < n) (h2 : n < m + r) :
    ¬ Arc G f H (ww c f s r m) (ww c f s r n) := by
  have e1 := hS.SS_lt (show m + 1 < n + 1 by omega)
  have e2 := hS.SS_lt (show n + 1 < m + 1 + r by omega); rw [hS.SS_add_r] at e2
  have e0 := hS.SS_succ m
  have := L1_pred hD hC (b := SS c s r (m + 1) - 1) (j := SS c s r (n + 1) - SS c s r (m + 1))
    (by omega) (by omega)
    (by
      rw [show SS c s r (m + 1) - 1 + 1 = SS c s r (m + 1) by omega]
      exact hS.att_SS hD _)
    (by
      rw [show SS c s r (m + 1) - 1 + (SS c s r (n + 1) - SS c s r (m + 1)) + 1
        = SS c s r (n + 1) by omega]
      exact hS.att_SS hD _)
  unfold ww; rwa [show SS c s r (m + 1) - 1 + (SS c s r (n + 1) - SS c s r (m + 1))
    = SS c s r (n + 1) - 1 by omega] at this

lemma uu_uu' {m n : ℕ} (h : m % r ≠ n % r) : ¬ Arc G f H (uu c f s r m) (uu c f s r n) := by
  have hr : 0 < r := by have := hS.two; omega
  rw [uu_mod hS hD m, uu_mod hS hD n]
  have := Nat.mod_lt m hr; have := Nat.mod_lt n hr
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact uu_uu hS hD hC h' (by omega)
  · intro a; exact uu_uu hS hD hC h' (by omega) (Arc.symm a)

lemma ww_ww' {m n : ℕ} (h : m % r ≠ n % r) : ¬ Arc G f H (ww c f s r m) (ww c f s r n) := by
  have hr : 0 < r := by have := hS.two; omega
  rw [ww_mod hS hD m, ww_mod hS hD n]
  have := Nat.mod_lt m hr; have := Nat.mod_lt n hr
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact ww_ww hS hD hC h' (by omega)
  · intro a; exact ww_ww hS hD hC h' (by omega) (Arc.symm a)

end

/-! ### 독립집합 셈 -/

lemma count_core (hα : AlphaLe G (r + 1)) (hC : Comp G f H) {h0 : V} (hh0 : h0 ∈ H)
    (I : Finset V) (hIc : ∀ x ∈ I, ∃ t, f t = x) (hIi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hIh : ∀ x ∈ I, ¬ G.Adj x h0) : I.card ≤ r := by
  have hn : h0 ∉ I := fun h => by obtain ⟨t, ht⟩ := hIc h0 h; exact hC.off h0 hh0 t ht
  have := hα (insert h0 I) (by
    intro x hx y hy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.loopless.irrefl _
    · exact fun e => hIh y hy e.symm
    · exact hIh x hx
    · exact hIi x hx y hy)
  rw [Finset.card_insert_of_notMem hn] at this; omega

section
variable (hS : AttSeq G f H c s r) (hD : Cy G c f) (hC : Comp G f H)
include hS hD hC

lemma Wall_card : ((Finset.range r).image (fun j => ww c f s r j)).card = r := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' he
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  by_contra hne
  have h0 := hS.SS_succ 0
  simp only [Nat.zero_add] at h0
  have hr := hS.SS_r
  have a1 := hS.SS_mono (show 1 ≤ j + 1 by omega)
  have a2 := hS.SS_mono (show 1 ≤ j' + 1 by omega)
  have b1 := hS.SS_mono (show j + 1 ≤ r by omega)
  have b2 := hS.SS_mono (show j' + 1 ≤ r by omega)
  have hz := hS.SS_zero
  refine hD.ne_of_window (b := SS c s r 1 - 1) (i := SS c s r (j + 1) - 1)
    (j := SS c s r (j' + 1) - 1) (by omega) (by omega) (by omega) (by omega) ?_ he
  intro e
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hS.SS_lt (show j + 1 < j' + 1 by omega); omega
  · have := hS.SS_lt (show j' + 1 < j + 1 by omega); omega

lemma Uall_card : ((Finset.range r).image (fun j => uu c f s r j)).card = r := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' hj' he
  simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
  by_contra hne
  have hr := hS.SS_r
  have a1 := hS.SS_mono (show 0 ≤ j by omega)
  have a2 := hS.SS_mono (show 0 ≤ j' by omega)
  have b1 := hS.SS_lt (show j < r by omega)
  have b2 := hS.SS_lt (show j' < r by omega)
  have hz := hS.SS_zero
  refine hD.ne_of_window (b := SS c s r 0 + 1) (i := SS c s r j + 1)
    (j := SS c s r j' + 1) (by omega) (by omega) (by omega) (by omega) ?_ he
  intro e
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hS.SS_lt h; omega
  · have := hS.SS_lt h; omega

/-- W 셈: 순환 위의 `x` 가 H 와도, 모든 `w_j` 와도 이웃하지 않고 `W` 밖이면 모순. -/
lemma cnt_W (hα : AlphaLe G (r + 1)) (hH : H.Nonempty) {x : V} (hxc : ∃ t, f t = x)
    (hxH : ∀ z ∈ H, ¬ G.Adj x z) (hx : ∀ j < r, x ≠ ww c f s r j ∧ ¬ G.Adj x (ww c f s r j)) :
    False := by
  obtain ⟨h0, hh0⟩ := hH
  set Wa := (Finset.range r).image (fun j => ww c f s r j)
  have hxW : x ∉ Wa := by
    intro h; obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h
    exact (hx j (Finset.mem_range.mp hj)).1 e.symm
  have := count_core hα hC hh0 (insert x Wa) ?_ ?_ ?_
  · rw [Finset.card_insert_of_notMem hxW, Wall_card hS hD hC] at this; omega
  · intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hxc
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨_, rfl⟩
  · intro y hy y' hy'
    rw [Finset.mem_insert] at hy hy'
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · exact G.loopless.irrefl _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'; exact (hx j (Finset.mem_range.mp hj)).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact fun e => (hx j (Finset.mem_range.mp hj)).2 e.symm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy'
      simp only [Finset.mem_range] at hj hj'
      by_cases e : j = j'
      · subst e; exact G.loopless.irrefl _
      · intro hadj
        exact ww_ww' hS hD hC (by rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'])
          (Arc.of_adj hadj)
  · intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hxH h0 hh0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact ww_not_adjH hS hD hh0

/-- U 셈. -/
lemma cnt_U (hα : AlphaLe G (r + 1)) (hH : H.Nonempty) {x : V} (hxc : ∃ t, f t = x)
    (hxH : ∀ z ∈ H, ¬ G.Adj x z) (hx : ∀ j < r, x ≠ uu c f s r j ∧ ¬ G.Adj x (uu c f s r j)) :
    False := by
  obtain ⟨h0, hh0⟩ := hH
  set Ua := (Finset.range r).image (fun j => uu c f s r j)
  have hxU : x ∉ Ua := by
    intro h; obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h
    exact (hx j (Finset.mem_range.mp hj)).1 e.symm
  have := count_core hα hC hh0 (insert x Ua) ?_ ?_ ?_
  · rw [Finset.card_insert_of_notMem hxU, Uall_card hS hD hC] at this; omega
  · intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hxc
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨_, rfl⟩
  · intro y hy y' hy'
    rw [Finset.mem_insert] at hy hy'
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · exact G.loopless.irrefl _
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'; exact (hx j (Finset.mem_range.mp hj)).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact fun e => (hx j (Finset.mem_range.mp hj)).2 e.symm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy'
      simp only [Finset.mem_range] at hj hj'
      by_cases e : j = j'
      · subst e; exact G.loopless.irrefl _
      · intro hadj
        exact uu_uu' hS hD hC (by rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'])
          (Arc.of_adj hadj)
  · intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hxH h0 hh0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact uu_not_adjH hS hD hh0

end

/-! ### 구간 유일성 -/

lemma mod_ne_of {r i d e : ℕ} (h1 : d < e) (h2 : e < d + r) : (i + d) % r ≠ (i + e) % r := by
  intro h
  have : (i + d) ≡ (i + e) [MOD r] := h
  have h' := (Nat.modEq_iff_dvd' (by omega)).mp this
  rw [show i + e - (i + d) = e - d by omega] at h'
  have := Nat.le_of_dvd (by omega) h'; omega

section
variable (hS : AttSeq G f H c s r) (hD : Cy G c f)
include hS hD

lemma AttSeq.SS_succ_mod (m : ℕ) : SS c s r (m + 1) = SS c s r (m % r + 1) + c * (m / r) := by
  have := hS.SS_add_rm (m % r + 1) (m / r)
  rwa [show m % r + 1 + r * (m / r) = m + 1 by have := Nat.mod_add_div m r; omega] at this

lemma win_seg {k k' t t' : ℕ} (hk : k < r) (hk' : k' < r) (h1 : SS c s r k ≤ t)
    (h2 : t < SS c s r (k + 1)) (h3 : SS c s r k' ≤ t') (h4 : t' < SS c s r (k' + 1))
    (he : f t = f t') : k = k' ∧ t = t' := by
  have a1 := hS.SS_mono (Nat.zero_le k); have a2 := hS.SS_mono (Nat.zero_le k')
  have b1 := hS.SS_mono (show k + 1 ≤ r by omega); have b2 := hS.SS_mono (show k' + 1 ≤ r by omega)
  have hr := hS.SS_r; have hz := hS.SS_zero
  have ht : t = t' := hS.inj_win hD (a := 0) (by omega) (by omega) (by omega) (by omega) he
  subst ht
  refine ⟨?_, rfl⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hS.SS_mono (show k + 1 ≤ k' by omega); omega
  · have := hS.SS_mono (show k' + 1 ≤ k by omega); omega

lemma seg_unique {m n t t' : ℕ} (h1 : SS c s r m ≤ t) (h2 : t < SS c s r (m + 1))
    (h3 : SS c s r n ≤ t') (h4 : t' < SS c s r (n + 1)) (he : f t = f t') :
    m % r = n % r ∧ t - SS c s r m = t' - SS c s r n := by
  have hr0 : 0 < r := by have := hS.two; omega
  have e1 := hS.SS_mod m; have e2 := hS.SS_succ_mod hD m
  have e3 := hS.SS_mod n; have e4 := hS.SS_succ_mod hD n
  have f1 : f (t - c * (m / r)) = f t := by
    rw [← hD.per' (t - c * (m / r)) (m / r), Nat.sub_add_cancel (by omega)]
  have f2 : f (t' - c * (n / r)) = f t' := by
    rw [← hD.per' (t' - c * (n / r)) (n / r), Nat.sub_add_cancel (by omega)]
  have := win_seg hS hD (Nat.mod_lt m hr0) (Nat.mod_lt n hr0) (t := t - c * (m / r))
    (t' := t' - c * (n / r)) (by omega) (by omega) (by omega) (by omega) (by rw [f1, f2, he])
  obtain ⟨hk, ht⟩ := this
  refine ⟨hk, ?_⟩
  rw [hk] at e1; omega

lemma toArcSeg {x : V} (m n t'' : ℕ) (h1 : SS c s r n < t'') (h2 : t'' < SS c s r (n + 1))
    (hmn : n % r ≠ m % r) (harc : Arc G f H x (f t'')) :
    ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r x (m + d) := by
  obtain ⟨d, hd, t', e1, e2, e3⟩ := hS.place hD m t''
  have := seg_unique hS hD e1 e2 h1.le h2 e3
  have hd0 : d ≠ 0 := by rintro rfl; simp at this; exact hmn this.1.symm
  exact ⟨d, by omega, hd, t', by omega, e2, e3 ▸ harc⟩

end

lemma ArcSeg_rot (hD : Cy G c f) (hS : AttSeq G f H c s r) (a : ℕ) {x : V} (i : ℕ) :
    ArcSeg G (rotf f (SS c s r a)) H c (rots c s r a) r x i ↔ ArcSeg G f H c s r x (a + i) := by
  have e1 := hS.SS_rot a i
  have e2 := hS.SS_rot a (i + 1)
  have m1 := hS.SS_mono (show a ≤ a + i by omega)
  have m2 := hS.SS_succ (a + i)
  rw [show a + (i + 1) = a + i + 1 by omega] at e2
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    rw [e1] at h1; rw [e2] at h2
    exact ⟨t + SS c s r a, by omega, by omega, (Arc.rot_iff hD _).mp h3⟩
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨t - SS c s r a, by rw [e1]; omega, by rw [e2]; omega, ?_⟩
    refine (Arc.rot_iff hD (SS c s r a)).mpr ?_
    simp only [rotf]; rw [Nat.sub_add_cancel (by omega)]; exact h3

end OMA.BJ

/- ===== OursBJRev ===== -/
/-!
# BJ 뒤집기 (AttSeq 수준, 기준 첨자 0)

`f' t := f (SS 1 + c (t+1) − t)` (즉 `f (SS 1 − t)` 를 법 `c` 로), `s' i := SS 1 + c − SS (1 + r − i)`.
그러면 `u' i = w (r − i)`, `w' i = u (r − i)`, `v' i = v (1 + r − i)`, `ArcSeg' x d ↔ ArcSeg x (r − d)`.
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-- 뒤집은 순환 (`b` 에서 거꾸로). -/
def revf (c : ℕ) (f : ℕ → V) (b : ℕ) : ℕ → V := fun t => f (b + c * (t + 1) - t)

lemma revf_eq (hD : Cy G c f) (b t k : ℕ) (h : t ≤ b + c * k) :
    revf c f b t = f (b + c * k - t) := by
  unfold revf
  have hc : 1 ≤ c := by have := hD.three; omega
  have ht : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
  rcases le_total k (t + 1) with hk | hk
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, Nat.mul_add, show b + (c * k + c * m) - t = (b + c * k - t) + c * m by omega, hD.per']
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    have e : c * (t + 1) = c * t + c := by ring
    have e2 : c * (t + 1 + m) = c * (t + 1) + c * m := by ring
    rw [hm, e2, show b + (c * (t + 1) + c * m) - t = (b + c * (t + 1) - t) + c * m by
      omega, hD.per']

lemma Cy.revf (hD : Cy G c f) (b : ℕ) : Cy G c (revf c f b) where
  three := hD.three
  per t := by
    have hc : 1 ≤ c := by have := hD.three; omega
    have h1 : t + c ≤ c * (t + c + 1) := by
      have : c * (t + c + 1) = c * t + c * c + c := by ring
      have := Nat.le_mul_of_pos_left t hc; omega
    rw [revf_eq hD b (t + c) (t + c + 1) (by omega), revf_eq hD b t (t + c + 1) (by omega),
      ← hD.per (b + c * (t + c + 1) - (t + c))]
    congr 1; omega
  adj t := by
    have hc : 1 ≤ c := by have := hD.three; omega
    have h1 : t + 1 < c * (t + 2) := by
      have : c * (t + 2) = c * t + 2 * c := by ring
      have := Nat.le_mul_of_pos_left t hc; omega
    rw [revf_eq hD b (t + 1) (t + 2) (by omega), revf_eq hD b t (t + 2) (by omega)]
    have := hD.adj (b + c * (t + 2) - (t + 1))
    rw [show b + c * (t + 2) - (t + 1) + 1 = b + c * (t + 2) - t by omega] at this
    exact this.symm
  inj i j hi hj h := by
    have hcc : c ≤ c * c := Nat.le_mul_self c
    rw [revf_eq hD b i c (by omega), revf_eq hD b j c (by omega)] at h
    by_contra hne
    exact hD.ne_of_window (b := b + c * c - c + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) h
  long := hD.long

lemma revf_range (hD : Cy G c f) (b t : ℕ) : ∃ t', revf c f b t' = f t := by
  have hc : 1 ≤ c := by have := hD.three; omega
  have ht : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
  refine ⟨b + c * t - t, ?_⟩
  rw [revf_eq hD b _ (b + t + 1) (by
    have : c * (b + t + 1) = c * b + c * t + c := by ring
    omega)]
  have e1 : c * (b + t + 1) = c * b + c * t + c := by ring
  have e2 : c * (b + 1) = c * b + c := by ring
  rw [show b + c * (b + t + 1) - (b + c * t - t) = t + c * (b + 1) by omega, hD.per']

lemma off_revf_iff (hD : Cy G c f) (b : ℕ) (z : V) :
    (∀ t, revf c f b t ≠ z) ↔ (∀ t, f t ≠ z) := by
  constructor
  · intro h t e; obtain ⟨t', ht'⟩ := revf_range hD b t; exact h t' (ht'.trans e)
  · intro h t e; exact h _ e

lemma Arc.revf_iff (hD : Cy G c f) (b : ℕ) {x y : V} :
    Arc G (revf c f b) H x y ↔ Arc G f H x y := by
  constructor
  · rintro ⟨A, h1, h2, h3⟩
    exact ⟨A, h1, fun z hz => ⟨(off_revf_iff hD b z).mp (h2 z hz).1, (h2 z hz).2⟩, h3⟩
  · rintro ⟨A, h1, h2, h3⟩
    exact ⟨A, h1, fun z hz => ⟨(off_revf_iff hD b z).mpr (h2 z hz).1, (h2 z hz).2⟩, h3⟩

lemma Comp.revf (hD : Cy G c f) (hC : Comp G f H) (b : ℕ) : Comp G (revf c f b) H where
  off x hx t := by
    have := (off_revf_iff hD b x).mpr (hC.off x hx); exact this t
  cl x hx y hxy := by
    rcases hC.cl x hx y hxy with h | ⟨t, rfl⟩
    · exact Or.inl h
    · obtain ⟨t', e⟩ := revf_range hD b t; exact Or.inr ⟨t', e⟩
  conn := hC.conn

/-! ### 뒤집은 부착 첨자열 -/

/-- 뒤집은 첨자. -/
def revs (c : ℕ) (s : ℕ → ℕ) (r : ℕ) : ℕ → ℕ := fun i => SS c s r 1 + c - SS c s r (1 + r - i)

section
variable (hS : AttSeq G f H c s r) (hD : Cy G c f)
include hS hD

lemma revs_facts {i : ℕ} (hi : i ≤ r) :
    SS c s r (1 + r - i) ≤ SS c s r 1 + c ∧ SS c s r 1 ≤ SS c s r (1 + r - i) := by
  have := hS.SS_mono (show 1 + r - i ≤ 1 + r by omega)
  have h2 := hS.SS_mono (show 1 ≤ 1 + r - i by omega)
  rw [hS.SS_add_r 1] at this
  constructor <;> omega

lemma revs_zero : revs c s r 0 = 0 := by
  unfold revs; rw [show 1 + r - 0 = 1 + r by omega, hS.SS_add_r 1]; omega

lemma revs_r : revs c s r r = c := by
  unfold revs; rw [show 1 + r - r = 1 by omega]; omega

lemma AttSeq.revf : AttSeq G (revf c f (SS c s r 1)) H c (revs c s r) r where
  two := hS.two
  gap i hi := by
    have a := revs_facts hS hD (show i ≤ r by omega)
    have b := revs_facts hS hD (show i + 1 ≤ r by omega)
    have e := hS.SS_succ (r - i)
    rw [show r - i + 1 = 1 + r - i by omega] at e
    unfold revs; rw [show 1 + r - (i + 1) = r - i by omega]
    rw [show 1 + r - (i + 1) = r - i by omega] at b
    omega
  wrap := by rw [revs_r hS hD, revs_zero hS hD]; omega
  att i hi := by
    have a := revs_facts hS hD (show i ≤ r by omega)
    obtain ⟨z, hz, h⟩ := hS.att_SS hD (1 + r - i)
    refine ⟨z, hz, ?_⟩
    rw [revf_eq hD _ _ 1 (by unfold revs; omega)]
    unfold revs; rw [show SS c s r 1 + c * 1 - (SS c s r 1 + c - SS c s r (1 + r - i))
      = SS c s r (1 + r - i) by omega]
    exact h
  only t h1 h2 hA := by
    rw [revs_zero hS hD] at h1 h2
    have hs1 := hS.SS_succ 0
    have hz := hS.SS_zero
    simp only [Nat.zero_add] at hs1
    obtain ⟨z, hz', hadj⟩ := hA
    rw [revf_eq hD _ _ 1 (by omega)] at hadj
    set p := SS c s r 1 + c * 1 - t with hp
    obtain ⟨j, hj⟩ := hS.exists_SS hD (t := p) (by omega) ⟨z, hz', hadj⟩
    have hr1 : SS c s r (1 + r) = SS c s r 1 + c := hS.SS_add_r 1
    have hj1 : 1 < j := by
      by_contra h; push Not at h
      have := hS.SS_mono h; omega
    have hj2 : j ≤ 1 + r := by
      by_contra h; push Not at h
      have := hS.SS_lt h; omega
    refine ⟨1 + r - j, by omega, ?_⟩
    unfold revs; rw [show 1 + r - (1 + r - j) = j by omega, hj]; omega

end

/-! ### 꼭짓점 이름의 대응 -/

section
variable (hS : AttSeq G f H c s r) (hD : Cy G c f)
include hS hD

lemma SS_revs {i : ℕ} (hi : i ≤ r) : SS c (revs c s r) r i = revs c s r i := by
  have hS' := hS.revf hD
  rcases Nat.lt_or_ge i r with h | h
  · exact hS'.SS_lt_r h
  · have : i = r := by omega
    subst this; rw [hS'.SS_r, revs_zero hS hD, revs_r hS hD]; simp

lemma uu_revf {i : ℕ} (hi : i < r) :
    uu c (revf c f (SS c s r 1)) (revs c s r) r i = ww c f s r (r - i) := by
  have a := revs_facts hS hD (show i ≤ r by omega)
  have e := hS.SS_succ (r - i)
  rw [show r - i + 1 = 1 + r - i by omega] at e
  unfold uu ww
  rw [SS_revs hS hD hi.le, revf_eq hD _ _ 1 (by unfold revs; omega),
    show r - i + 1 = 1 + r - i by omega]
  unfold revs; congr 1; omega

lemma ww_revf {i : ℕ} (hi : i < r) :
    ww c (revf c f (SS c s r 1)) (revs c s r) r i = uu c f s r (r - i) := by
  have a := revs_facts hS hD (show i + 1 ≤ r by omega)
  have e := hS.SS_succ (r - (i + 1))
  rw [show r - (i + 1) + 1 = 1 + r - (i + 1) by omega] at e
  have g := (hS.revf hD).gap i hi
  unfold uu ww
  rw [SS_revs hS hD (show i + 1 ≤ r by omega), revf_eq hD _ _ 1 (by unfold revs; omega)]
  unfold revs; rw [show 1 + r - (i + 1) = r - i by omega]
  rw [show 1 + r - (i + 1) = r - i by omega] at a e
  have m1 := hS.SS_mono (show r - i ≤ r by omega)
  have m2 := hS.SS_r; have m3 := hS.SS_zero; have m4 := hS.SS_succ 0
  simp only [Nat.zero_add] at m4
  congr 1; omega

lemma vv_revf {i : ℕ} (hi : i ≤ r) :
    vv c (revf c f (SS c s r 1)) (revs c s r) r i = vv c f s r (1 + r - i) := by
  have a := revs_facts hS hD hi
  unfold vv
  rw [SS_revs hS hD hi, revf_eq hD _ _ 1 (by unfold revs; omega)]
  unfold revs; congr 1; omega

lemma ArcSeg_revf {x : V} {d : ℕ} (hd : d < r) :
    ArcSeg G (revf c f (SS c s r 1)) H c (revs c s r) r x d ↔ ArcSeg G f H c s r x (r - d) := by
  have a := revs_facts hS hD (show d ≤ r by omega)
  have b := revs_facts hS hD (show d + 1 ≤ r by omega)
  rw [show 1 + r - (d + 1) = r - d by omega] at b
  have e := hS.SS_succ (r - d)
  rw [show r - d + 1 = 1 + r - d by omega] at e
  unfold ArcSeg
  rw [SS_revs hS hD hd.le, SS_revs hS hD (show d + 1 ≤ r by omega)]
  unfold revs
  rw [show 1 + r - (d + 1) = r - d by omega, show r - d + 1 = 1 + r - d by omega]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    rw [revf_eq hD _ _ 1 (by omega), Arc.revf_iff hD] at h3
    exact ⟨SS c s r 1 + c * 1 - t, by omega, by omega, h3⟩
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨SS c s r 1 + c - t, by omega, by omega, ?_⟩
    rw [revf_eq hD _ _ 1 (by omega), Arc.revf_iff hD,
      show SS c s r 1 + c * 1 - (SS c s r 1 + c - t) = t by omega]
    exact h3

end

end OMA.BJ

/- ===== OursBJ8 ===== -/
/-!
# BJ 8～14: 분리집합·성분 셈 쪽 보조정리

정의·첨자 규약은 `OursBJDefs`. 회전(`OursBJRot`)으로 일반 첨자 `a` 를 `0` 으로 옮긴다.
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V}
variable {s : ℕ → ℕ} {r : ℕ}

/-! ## 앞 보조정리 (leanprep 쪽, 여기서는 가정으로 둔다) -/

section prev
variable (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hα : AlphaLe G (r + 1))
include hD hC hS hα

/-- L4 (4)(5)(6) 묶음. -/
lemma L4 {a : ℕ} (hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) :
    (∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      G.Adj (uu c f s r a) (f t) ∧ G.Adj (ww c f s r a) (f t)) ∧
    (∀ t t', SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      SS c s r a + 1 < t' → t' < SS c s r (a + 1) - 1 → t ≠ t' → G.Adj (f t) (f t')) ∧
    (∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) - 1 →
      ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (f t) (a + d)) := by
  exact L4_full hD hC hS hα hne harc

/-- L5 (7)(8)(9), 보완 (b) 판. 원문 첨자 (1, i, j) = (a, a+i, a+j) 의 오프셋. -/
lemma L5_7 {a i j : ℕ} (hUW : UW G f H c s r a) (hj : 1 ≤ j) (hji : j < i) (hir : i < r)
    (harc : Arc G f H (uu c f s r (a + i)) (ww c f s r (a + j))) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + j + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + i)) := by
  exact L5_7_full hD hC hS hα hUW hj hji hir harc

lemma L5_8 {a j : ℕ} (hUW : UW G f H c s r a) (hj : 1 ≤ j) (hjr : j < r)
    (harc : Arc G f H (uu c f s r a) (ww c f s r (a + j))) :
    ∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + j + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r a) := by
  exact L5_8_full hD hC hS hα hUW hj hjr harc

lemma L5_9 {a i : ℕ} (hUW : UW G f H c s r a) (hi : 1 ≤ i) (hir : i < r)
    (harc : Arc G f H (uu c f s r (a + i)) (ww c f s r a)) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r (a + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + i)) := by
  exact L5_9_full hD hC hS hα hUW hi hir harc

/-- L6. -/
lemma L6 {a d : ℕ} (hd : 1 ≤ d) (hdr : d < r) (h : ArcSeg G f H c s r (uu c f s r a) (a + d)) :
    uu c f s r a ≠ ww c f s r a ∧
      ∃ e, d < e ∧ e ≤ r ∧ Arc G f H (ww c f s r (a + d)) (uu c f s r (a + e)) := by
  exact L6_full hD hC hS hα hd hdr h

/-- L6′ (뒤집은 판). -/
lemma L6' {a d : ℕ} (hd : 1 ≤ d) (hdr : d < r) (h : ArcSeg G f H c s r (ww c f s r a) (a + d)) :
    uu c f s r a ≠ ww c f s r a ∧
      ∃ e, e < d ∧ Arc G f H (uu c f s r (a + d)) (ww c f s r (a + e)) := by
  exact L6'_full hD hC hS hα hd hdr h

/-- L7. -/
lemma L7 {a d : ℕ} (hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (uu c f s r a) (a + d)) :
    ∀ t, SS c s r a + 1 < t → t < SS c s r (a + 1) →
      ¬ Arc G f H (f t) (vv c f s r (a + d + 1)) ∧ ¬ Arc G f H (f t) (vv c f s r a) := by
  exact L7_full hD hC hS hα hne harc hd hdr h

/-- L7′. -/
lemma L7' {a d : ℕ} (hne : uu c f s r a ≠ ww c f s r a)
    (harc : Arc G f H (uu c f s r a) (ww c f s r a)) (hd : 1 ≤ d) (hdr : d < r)
    (h : ArcSeg G f H c s r (ww c f s r a) (a + d)) :
    ∀ t, SS c s r a < t → t < SS c s r (a + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r (a + d)) ∧ ¬ Arc G f H (f t) (vv c f s r (a + 1)) := by
  exact L7'_full hD hC hS hα hne harc hd hdr h


/-- L2 (3), 첨자형: `x₁ = f t`, `x₂ = f (t+1)`, `y₁ = f p ∈ W`, `y₂ = f q ∈ U`, 나쁜 순서
`t+1 < q ≤ p < t+c` 이면 모순. -/
lemma L2_3 {t p q : ℕ} (hp : Att G f H (p + 1)) (hq1 : 1 ≤ q) (hq : Att G f H (q - 1))
    (h1 : t + 1 < q) (h2 : q ≤ p) (h3 : p < t + c)
    (a1 : Arc G f H (f t) (f p)) (a2 : Arc G f H (f (t + 1)) (f q)) : False := by
  exact L2_3_full hD hC hS hα hp hq1 hq h1 h2 h3 a1 a2



end prev

/-! ## L8 증명 재료 -/

lemma mod_val {m r : ℕ} (h : m < 2 * r) : m % r = if m < r then m else m - r := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

section L8pf
variable (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hα : AlphaLe G (r + 1))
include hD hC hS hα

lemma uu_ne_ww {i j : ℕ} (h : i % r ≠ j % r) : uu c f s r i ≠ ww c f s r j := by
  intro he
  have a := hS.SS_succ i; have b := hS.SS_succ j
  exact h (seg_unique hS hD (m := i) (n := j) (t := SS c s r i + 1)
    (t' := SS c s r (j + 1) - 1) (by omega) (by omega) (by omega) (by omega) he).1

/-- `u i = w i` 이면 위치도 같다. -/
lemma uw_pos {i : ℕ} (h : uu c f s r i = ww c f s r i) :
    SS c s r i + 1 = SS c s r (i + 1) - 1 := by
  have a := hS.SS_succ i
  have b := hS.SS_mono (show i + 1 ≤ i + r by have := hS.two; omega)
  rw [hS.SS_add_r] at b
  exact hS.inj_win hD (a := i) (by omega) (by omega) (by omega) (by omega) h

lemma s_eq_SS {i : ℕ} (hi : i ≤ r) : s i = SS c s r i := by
  rcases Nat.lt_or_ge i r with h | h
  · exact (hS.SS_lt_r h).symm
  · have : i = r := by omega
    subst this; rw [hS.SS_r, hS.wrap]

lemma H_nonempty : H.Nonempty := by
  obtain ⟨z, hz, -⟩ := hS.att 0 (by have := hS.two; omega); exact ⟨z, hz⟩

/-- 교차 호 없음 가정 아래 각 구간에서 다른 구간으로 가는 호가 없다. -/
lemma noSeg_of_noCross
    (P' : ∀ m n, m % r ≠ n % r → ¬ Arc G f H (uu c f s r m) (ww c f s r n))
    (hUW : ∀ i, UW G f H c s r i) {i t : ℕ} (h1 : SS c s r i < t) (h2 : t < SS c s r (i + 1))
    {d : ℕ} (hd : 1 ≤ d) (hdr : d < r) : ¬ ArcSeg G f H c s r (f t) (i + d) := by
  intro hA
  by_cases ht1 : t = SS c s r i + 1
  · subst ht1
    obtain ⟨-, e, he1, he2, harc⟩ := L6 hD hC hS hα hd hdr hA
    exact P' (i + e) (i + d) (Ne.symm (mod_ne_of he1 (by omega))) harc.symm
  by_cases ht2 : t = SS c s r (i + 1) - 1
  · subst ht2
    obtain ⟨-, e, he1, harc⟩ := L6' hD hC hS hα hd hdr hA
    exact P' (i + d) (i + e) (Ne.symm (mod_ne_of he1 (by omega))) harc
  by_cases heq : uu c f s r i = ww c f s r i
  · have := uw_pos hD hC hS hα heq; omega
  · rcases hUW i with he | harc
    · exact heq he
    · exact (L4 hD hC hS hα heq harc).2.2 t (by omega) (by omega) d hd hdr hA

/-- **L8 단계 1.** 어떤 `i ≠ j` 에 대해 호 `u_i – w_j` 가 있다 (1-강인성 사용). -/
lemma cross_exists (hT : Tough1 G) :
    ∃ i < r, ∃ j < r, i ≠ j ∧ Arc G f H (uu c f s r i) (ww c f s r j) := by
  by_contra hP
  push Not at hP
  have hr2 := hS.two
  have hr0 : 0 < r := by omega
  have P' : ∀ m n, m % r ≠ n % r → ¬ Arc G f H (uu c f s r m) (ww c f s r n) := by
    intro m n h
    rw [uu_mod hS hD m, ww_mod hS hD n]
    exact hP _ (Nat.mod_lt _ hr0) _ (Nat.mod_lt _ hr0) h
  have hH := H_nonempty hD hC hS hα
  have hUW : ∀ i, UW G f H c s r i := by
    intro i
    by_contra hU
    unfold UW at hU; push Not at hU
    refine cnt_W hS hD hC hα hH (x := uu c f s r i) ⟨_, rfl⟩
      (fun z hz => uu_not_adjH hS hD hz) ?_
    intro j hj
    by_cases hji : j % r = i % r
    · rw [ww_mod hS hD j, hji, ← ww_mod hS hD i]
      exact ⟨hU.1, fun h => hU.2 (Arc.of_adj h)⟩
    · exact ⟨uu_ne_ww hD hC hS hα (Ne.symm hji), fun h => P' i j (Ne.symm hji) (Arc.of_adj h)⟩
  refine tough_step hD hC hS hT hH ?_
  intro i hi j hj hij t t' h1 h2 h3 h4 harc
  rw [s_eq_SS hD hC hS hα (by omega)] at h1 h3
  rw [s_eq_SS hD hC hS hα (by omega)] at h2 h4
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine noSeg_of_noCross hD hC hS hα P' hUW h1 h2 (d := j - i) (by omega) (by omega) ⟨t', ?_⟩
    rw [show i + (j - i) = j by omega]; exact ⟨h3, h4, harc⟩
  · refine noSeg_of_noCross hD hC hS hα P' hUW h1 h2 (d := j + r - i) (by omega) (by omega)
      ⟨t' + c, ?_⟩
    rw [show i + (j + r - i) = j + r by omega, hS.SS_add_r,
      show j + r + 1 = (j + 1) + r by omega, hS.SS_add_r, hD.per]
    exact ⟨by omega, by omega, harc⟩

/-- **L8 단계 2** (첨자 0): `u 0` 에서 다른 구간 `L_d` 로 호가 있는 경우. -/
lemma L8z_A (hK : KSep G r)
    (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d))
    {d : ℕ} (hd : 1 ≤ d) (hdr : d < r) (hA : ArcSeg G f H c s r (uu c f s r 0) (0 + d)) :
    uu c f s r 0 ≠ ww c f s r 0 ∧ Arc G f H (uu c f s r 0) (ww c f s r (0 + r - 1)) := by
  have hr2 := hS.two
  have hH := H_nonempty hD hC hS hα
  obtain ⟨hne, e, he1, he2, harcL6⟩ := L6 hD hC hS hα hd hdr hA
  refine ⟨hne, ?_⟩
  have s01 := hS.SS_succ 0
  have hpos : SS c s r 0 + 3 ≤ SS c s r (0 + 1) := by
    by_contra h; exact hne (by unfold uu ww; congr 1; omega)
  -- 호 u0 – w0 (U 셈)
  have harc : Arc G f H (uu c f s r 0) (ww c f s r 0) := by
    by_contra hna
    refine cnt_U hS hD hC hα hH (x := ww c f s r 0) ⟨_, rfl⟩
      (fun z hz => ww_not_adjH hS hD hz) ?_
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨Ne.symm hne, fun h => hna (Arc.of_adj h.symm)⟩
    · have hjm : j % r ≠ 0 % r := by rw [Nat.mod_eq_of_lt hj, Nat.zero_mod]; exact hj0
      refine ⟨Ne.symm (uu_ne_ww hD hC hS hα hjm), fun h => ?_⟩
      have := hS.SS_succ j
      obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := ww c f s r 0) 0 j (SS c s r j + 1)
        (by omega) (by omega) hjm (Arc.of_adj h)
      exact hno d' hd1 hd2 hseg
  by_cases hdl : d = r - 1
  · have he : e = r := by omega
    rw [he] at harcL6
    have := harcL6.symm
    rw [uu_add_r hS hD 0, show 0 + d = 0 + r - 1 by omega] at this
    exact this
  exfalso
  obtain ⟨z0, hz0⟩ := hH
  have L7a := L7 hD hC hS hα hne harc hd hdr hA
  set E := (Finset.range r).filter (fun e => e ≠ 0 ∧ e ≠ d + 1) with hE
  set Z : Finset V := insert (uu c f s r 0) (E.image (fun e => vv c f s r e)) with hZdef
  have hEcard : E.card ≤ r - 2 := by
    have hsub : E ⊆ ((Finset.range r).erase 0).erase (d + 1) := by
      intro e he
      simp only [hE, Finset.mem_filter, Finset.mem_range] at he
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
      Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega), Finset.card_range] at this
    omega
  have hZcard : Z.card + 1 ≤ r := by
    have h1 := Finset.card_insert_le (uu c f s r 0) (E.image (fun e => vv c f s r e))
    have h2 := Finset.card_image_le (s := E) (f := fun e => vv c f s r e)
    rw [← hZdef] at h1
    omega
  refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r 0 + 2) (hi := SS c s r (0 + 1) - 1)
    (by omega) ?_ ?_ ?_
  · intro y hy hyH
    rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨e, -, rfl⟩
    · exact hC.off _ hyH _ rfl
    · exact hC.off _ hyH _ rfl
  · intro hy
    rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with h | ⟨e, -, h⟩
    · have := seg_unique hS hD (m := 0) (n := 0) (t := SS c s r 0 + 2) (t' := SS c s r 0 + 1)
        (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := hS.SS_succ e
      have := seg_unique hS hD (m := 0) (n := e) (t := SS c s r 0 + 2) (t' := SS c s r e)
        (by omega) (by omega) le_rfl (by omega) h.symm
      omega
  · intro t ht1 ht2; exact hS.free hD (i := 0) (by omega) (by omega)
  · intro t ht1 ht2 y ⟨t', hy⟩ hIV harc'
    subst hy
    obtain ⟨d', hd', t'', e1, e2, e3⟩ := hS.place hD 0 t'
    rw [← e3] at harc' hIV ⊢
    simp only [Nat.zero_add] at e1 e2
    by_cases hv : t'' = SS c s r d'
    · subst hv
      by_cases h0 : d' = 0
      · subst h0; exact absurd harc' (L7a t (by omega) (by omega)).2
      by_cases h1 : d' = d + 1
      · subst h1
        have := (L7a t (by omega) (by omega)).1
        rw [Nat.zero_add] at this
        exact absurd harc' this
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨d', by simp only [hE, Finset.mem_filter, Finset.mem_range]; omega,
          rfl⟩
    · have hint : SS c s r d' < t'' := by omega
      by_cases h0 : d' = 0
      · subst h0
        by_cases hu : t'' = SS c s r 0 + 1
        · subst hu; exact Finset.mem_insert_self _ _
        · exact absurd ⟨t'', by omega, by omega, rfl⟩ hIV
      · exfalso
        have hseg : ArcSeg G f H c s r (f t) (0 + d') :=
          ⟨t'', by rw [Nat.zero_add]; exact hint, by rw [Nat.zero_add]; exact e2, harc'⟩
        by_cases hw : t = SS c s r (0 + 1) - 1
        · subst hw; exact hno d' (by omega) hd' hseg
        · exact (L4 hD hC hS hα hne harc).2.2 t (by omega) (by omega) d' (by omega) hd' hseg


/-- **L8 단계 3** (첨자 0): `u 0`, `w 0` 모두에서 다른 구간으로 호가 없으면 모순. -/
lemma L8z_B (hT : Tough1 G) (hK : KSep G r)
    (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d))
    (hnoU : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (uu c f s r 0) (0 + d)) : False := by
  have hr2 := hS.two
  have hr0 : 0 < r := by omega
  have hH := H_nonempty hD hC hS hα
  obtain ⟨z0, hz0⟩ := hH
  have s01 := hS.SS_succ 0
  -- 교차 호의 두 첨자는 0 이 아니다
  have cross1 : ∀ i < r, ∀ j < r, i ≠ j → Arc G f H (uu c f s r i) (ww c f s r j) →
      1 ≤ i ∧ 1 ≤ j := by
    intro i hi j hj hij harc
    constructor
    · by_contra h
      have : i = 0 := by omega
      subst this
      have hjm : j % r ≠ 0 % r := by rw [Nat.mod_eq_of_lt hj, Nat.zero_mod]; omega
      have := hS.SS_succ j
      obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := uu c f s r 0) 0 j
        (SS c s r (j + 1) - 1) (by omega) (by omega) hjm harc
      exact hnoU d' hd1 hd2 hseg
    · by_contra h
      have : j = 0 := by omega
      subst this
      have him : i % r ≠ 0 % r := by rw [Nat.mod_eq_of_lt hi, Nat.zero_mod]; omega
      have := hS.SS_succ i
      obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := ww c f s r 0) 0 i
        (SS c s r i + 1) (by omega) (by omega) him harc.symm
      exact hno d' hd1 hd2 hseg
  -- UW 0
  have hUW0 : UW G f H c s r 0 := by
    by_contra hU
    unfold UW at hU; push Not at hU
    refine cnt_W hS hD hC hα ⟨z0, hz0⟩ (x := uu c f s r 0) ⟨_, rfl⟩
      (fun z hz => uu_not_adjH hS hD hz) ?_
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨hU.1, fun h => hU.2 (Arc.of_adj h)⟩
    · have hjm : j % r ≠ 0 % r := by rw [Nat.mod_eq_of_lt hj, Nat.zero_mod]; exact hj0
      refine ⟨uu_ne_ww hD hC hS hα (Ne.symm hjm), fun h => ?_⟩
      have := hS.SS_succ j
      obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := uu c f s r 0) 0 j
        (SS c s r (j + 1) - 1) (by omega) (by omega) hjm (Arc.of_adj h)
      exact hnoU d' hd1 hd2 hseg
  -- L_0 의 어느 점에서도 다른 구간으로 호가 없다
  have noSeg0 : ∀ t, SS c s r 0 < t → t < SS c s r (0 + 1) → ∀ d, 1 ≤ d → d < r →
      ¬ ArcSeg G f H c s r (f t) (0 + d) := by
    intro t h1 h2 d hd hdr hA
    by_cases ht1 : t = SS c s r 0 + 1
    · subst ht1; exact hnoU d hd hdr hA
    by_cases ht2 : t = SS c s r (0 + 1) - 1
    · subst ht2; exact hno d hd hdr hA
    by_cases heq : uu c f s r 0 = ww c f s r 0
    · have := uw_pos hD hC hS hα heq; omega
    rcases hUW0 with he | harc
    · exact heq he
    · exact (L4 hD hC hS hα heq harc).2.2 t (by omega) (by omega) d hd hdr hA
  obtain ⟨i0, hi0, j0, hj0, hij0, harc0⟩ := cross_exists hD hC hS hα hT
  by_cases hbad : ∃ i < r, ∃ j < r, j < i ∧ Arc G f H (uu c f s r i) (ww c f s r j)
  · -- (7) 로 분리집합 V − {v_{j+1}, v_i}
    obtain ⟨i, hi, j, hj, hji, harc⟩ := hbad
    obtain ⟨-, hj1⟩ := cross1 i hi j hj (by omega) harc
    have L5a := L5_7 hD hC hS hα (a := 0) (i := i) (j := j) hUW0 hj1 hji hi
      (by rw [Nat.zero_add, Nat.zero_add]; exact harc)
    set E := (Finset.range r).filter (fun e => e ≠ j + 1 ∧ e ≠ i) with hE
    set Z : Finset V := E.image (fun e => vv c f s r e) with hZdef
    have hZcard : Z.card + 1 ≤ r := by
      have hsub : E ⊆ (Finset.range r).erase i := by
        intro e he
        simp only [hE, Finset.mem_filter, Finset.mem_range] at he
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega),
        Finset.card_range] at this
      have h2 := Finset.card_image_le (s := E) (f := fun e => vv c f s r e)
      rw [← hZdef] at h2
      omega
    refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r 0 + 1) (hi := SS c s r (0 + 1) - 1)
      (by omega) ?_ ?_ ?_
    · intro y hy hyH
      rw [hZdef, Finset.mem_image] at hy
      obtain ⟨e, -, rfl⟩ := hy
      exact hC.off _ hyH _ rfl
    · intro hy
      rw [hZdef, Finset.mem_image] at hy
      obtain ⟨e, -, h⟩ := hy
      have := hS.SS_succ e
      have := seg_unique hS hD (m := 0) (n := e) (t := SS c s r 0 + 1) (t' := SS c s r e)
        (by omega) (by omega) le_rfl (by omega) h.symm
      omega
    · intro t ht1 ht2; exact hS.free hD (i := 0) (by omega) (by omega)
    · intro t ht1 ht2 y ⟨t', hy⟩ hIV harc'
      subst hy
      obtain ⟨d', hd', t'', e1, e2, e3⟩ := hS.place hD 0 t'
      rw [← e3] at harc' hIV ⊢
      simp only [Nat.zero_add] at e1 e2
      by_cases hv : t'' = SS c s r d'
      · subst hv
        have L5t := L5a t (by omega) (by omega)
        simp only [Nat.zero_add] at L5t
        by_cases h1 : d' = j + 1
        · subst h1; exact absurd harc' L5t.1
        by_cases h2 : d' = i
        · subst h2; exact absurd harc' L5t.2
        exact Finset.mem_image.mpr ⟨d', by simp only [hE, Finset.mem_filter, Finset.mem_range]; omega,
          rfl⟩
      · exfalso
        have hint : SS c s r d' < t'' := by omega
        by_cases h0 : d' = 0
        · subst h0; exact hIV ⟨t'', by omega, by omega, rfl⟩
        · exact noSeg0 t (by omega) (by omega) d' (by omega) hd'
            ⟨t'', by rw [Nat.zero_add]; exact hint, by rw [Nat.zero_add]; exact e2, harc'⟩
  · push Not at hbad
    classical
    let P : ℕ → Prop := fun k => k < r ∧ ∃ i < r, i ≠ k ∧ Arc G f H (uu c f s r i) (ww c f s r k)
    set k := Nat.findGreatest P r with hk
    have hPk : P k := Nat.findGreatest_spec (P := P) (m := j0) (by omega)
      ⟨hj0, i0, hi0, hij0, harc0⟩
    have hmax : ∀ k', k < k' → k' < r → ¬ ∃ i < r, i ≠ k' ∧
        Arc G f H (uu c f s r i) (ww c f s r k') := by
      intro k' h1 h2 hk'
      have := Nat.le_findGreatest (P := P) (n := r) (m := k') (by omega) ⟨h2, hk'⟩
      rw [← hk] at this; omega
    obtain ⟨hkr, i, hi, hik, harck⟩ := hPk
    have hik' : i < k := by
      rcases Nat.lt_or_gt_of_ne hik with h | h
      · exact h
      · exact absurd harck (hbad i hi k hkr h)
    obtain ⟨hi1, hk1⟩ := cross1 i hi k hkr hik harck
    -- u_k 에서 다른 구간으로 호가 없다
    have noUk : ∀ m, 1 ≤ m → m < r → ¬ ArcSeg G f H c s r (uu c f s r k) (k + m) := by
      intro m hm hmr hA
      obtain ⟨-, e, he1, he2, harc⟩ := L6 hD hC hS hα hm hmr hA
      have hn : (k + e) % r ≠ (k + m) % r := Ne.symm (mod_ne_of he1 (by omega))
      have harc' : Arc G f H (uu c f s r ((k + e) % r)) (ww c f s r ((k + m) % r)) := by
        rw [← uu_mod hS hD, ← ww_mod hS hD]; exact harc.symm
      have hn1 := Nat.mod_lt (k + m) hr0
      have hn2 := Nat.mod_lt (k + e) hr0
      have hle : (k + m) % r ≤ k := by
        by_contra h
        exact hmax _ (by omega) hn1 ⟨_, hn2, hn, harc'⟩
      have hlt : (k + e) % r < (k + m) % r := by
        rcases Nat.lt_or_gt_of_ne hn with h | h
        · exact h
        · exact absurd harc' (hbad _ hn2 _ hn1 h)
      rw [mod_val (show k + m < 2 * r by omega)] at hle hlt
      rw [mod_val (show k + e < 2 * r by omega)] at hlt
      split_ifs at hle hlt <;> omega
    have hnek : uu c f s r k ≠ ww c f s r k := by
      intro he
      rw [← he] at harck
      exact uu_uu' hS hD hC (by rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hkr]; omega) harck
    have harcK : Arc G f H (uu c f s r k) (ww c f s r k) := by
      by_contra hna
      refine cnt_W hS hD hC hα ⟨z0, hz0⟩ (x := uu c f s r k) ⟨_, rfl⟩
        (fun z hz => uu_not_adjH hS hD hz) ?_
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact ⟨hnek, fun h => hna (Arc.of_adj h)⟩
      · have hjm : j % r ≠ k % r := by rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hkr]; exact hjk
        refine ⟨uu_ne_ww hD hC hS hα (Ne.symm hjm), fun h => ?_⟩
        have := hS.SS_succ j
        obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := uu c f s r k) k j
          (SS c s r (j + 1) - 1) (by omega) (by omega) hjm (Arc.of_adj h)
        exact noUk d' hd1 hd2 hseg
    set d := i + r - k with hd
    have hd2 : 2 ≤ d := by omega
    have hdr : d < r := by omega
    have hsi := hS.SS_succ i
    have hseg : ArcSeg G f H c s r (ww c f s r k) (k + d) := by
      refine ⟨SS c s r i + 1 + c, ?_, ?_, ?_⟩
      · rw [show k + d = i + r by omega, hS.SS_add_r]; omega
      · rw [show k + d + 1 = (i + 1) + r by omega, hS.SS_add_r]; omega
      · rw [hD.per]; exact harck.symm
    have L7k := L7' hD hC hS hα hnek harcK (by omega) hdr hseg
    have skk := hS.SS_succ k
    have hposk : SS c s r k + 3 ≤ SS c s r (k + 1) := by
      by_contra h; exact hnek (by unfold uu ww; congr 1; omega)
    set E := (Finset.range r).filter (fun e => e ≠ 1 ∧ e ≠ d) with hE
    set Z : Finset V := insert (ww c f s r k) (E.image (fun e => vv c f s r (k + e))) with hZdef
    have hZcard : Z.card + 1 ≤ r := by
      have hsub : E ⊆ ((Finset.range r).erase 1).erase d := by
        intro e he
        simp only [hE, Finset.mem_filter, Finset.mem_range] at he
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
        Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega),
        Finset.card_range] at this
      have h1 := Finset.card_insert_le (ww c f s r k) (E.image (fun e => vv c f s r (k + e)))
      have h2 := Finset.card_image_le (s := E) (f := fun e => vv c f s r (k + e))
      rw [← hZdef] at h1
      omega
    refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r k + 1) (hi := SS c s r (k + 1) - 2)
      (by omega) ?_ ?_ ?_
    · intro y hy hyH
      rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨e, -, rfl⟩
      · exact hC.off _ hyH _ rfl
      · exact hC.off _ hyH _ rfl
    · intro hy
      rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with h | ⟨e, -, h⟩
      · have := seg_unique hS hD (m := k) (n := k) (t := SS c s r k + 1)
          (t' := SS c s r (k + 1) - 1) (by omega) (by omega) (by omega) (by omega) h
        omega
      · have := hS.SS_succ (k + e)
        have := seg_unique hS hD (m := k) (n := k + e) (t := SS c s r k + 1)
          (t' := SS c s r (k + e)) (by omega) (by omega) le_rfl (by omega) h.symm
        omega
    · intro t ht1 ht2; exact hS.free hD (i := k) (by omega) (by omega)
    · intro t ht1 ht2 y ⟨t', hy⟩ hIV harc'
      subst hy
      obtain ⟨d', hd', t'', e1, e2, e3⟩ := hS.place hD k t'
      rw [← e3] at harc' hIV ⊢
      by_cases hv : t'' = SS c s r (k + d')
      · subst hv
        have L7t := L7k t (by omega) (by omega)
        by_cases h1 : d' = 1
        · subst h1; exact absurd harc' L7t.2
        by_cases h2 : d' = d
        · rw [h2] at harc'; exact absurd harc' L7t.1
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨d', by simp only [hE, Finset.mem_filter, Finset.mem_range]; omega,
          rfl⟩
      · have hint : SS c s r (k + d') < t'' := by omega
        by_cases h0 : d' = 0
        · subst h0
          simp only [Nat.add_zero] at e1 e2 hint
          by_cases hw : t'' = SS c s r (k + 1) - 1
          · subst hw; exact Finset.mem_insert_self _ _
          · exact absurd ⟨t'', by omega, by omega, rfl⟩ hIV
        · exfalso
          have hseg' : ArcSeg G f H c s r (f t) (k + d') := ⟨t'', hint, e2, harc'⟩
          by_cases hu : t = SS c s r k + 1
          · subst hu; exact noUk d' (by omega) hd' hseg'
          · exact (L4 hD hC hS hα hnek harcK).2.2 t (by omega) (by omega) d' (by omega) hd' hseg'

/-- **L8** 첨자 0 판. -/
lemma L8z (hT : Tough1 G) (hK : KSep G r)
    (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d)) :
    uu c f s r 0 ≠ ww c f s r 0 ∧ Arc G f H (uu c f s r 0) (ww c f s r (0 + r - 1)) := by
  by_cases hA : ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (uu c f s r 0) (0 + d)
  · obtain ⟨d, hd, hdr, hA⟩ := hA
    exact L8z_A hD hC hS hα hK hno hd hdr hA
  · push Not at hA
    exact (L8z_B hD hC hS hα hT hK hno hA).elim

end L8pf

/-! ## L8～L14 -/

section main
variable (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r) (hα : AlphaLe G (r + 1))

include hD hC hS hα

/-- **L8.** `w a` 에서 다른 구간으로 가는 호가 없으면 `u a ≠ w a` 이고 호 `u a – w (a-1)` 이 있다. -/
lemma L8 (hT : Tough1 G) (hK : KSep G r) {a : ℕ}
    (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r a) (a + d)) :
    uu c f s r a ≠ ww c f s r a ∧ Arc G f H (uu c f s r a) (ww c f s r (a + r - 1)) := by
  have hD' := hD.rot (SS c s r a)
  have hC' := Comp.rot hD hC (SS c s r a)
  have hS' := hS.rot hD a
  have hr := hS.two
  have := L8z hD' hC' hS' hα hT hK (by
    intro d hd hdr hA
    rw [ArcSeg_rot hD hS a, ww_rot hS a 0, Nat.add_zero, Nat.zero_add] at hA
    exact hno d hd hdr hA)
  rw [uu_rot hS a 0, ww_rot hS a 0, ww_rot hS a, Nat.add_zero,
    show a + (0 + r - 1) = a + r - 1 by omega, Arc.rot_iff hD] at this
  exact this


/-- `w 0` 에서 다른 구간으로 호가 없고 `u 0 ≠ w 0` 이면 호 `u 0 – w 0` (U 셈). -/
lemma harc_of_noW (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d))
    (hne : uu c f s r 0 ≠ ww c f s r 0) : Arc G f H (uu c f s r 0) (ww c f s r 0) := by
  have hr2 := hS.two
  have hH := H_nonempty hD hC hS hα
  by_contra hna
  refine cnt_U hS hD hC hα hH (x := ww c f s r 0) ⟨_, rfl⟩
    (fun z hz => ww_not_adjH hS hD hz) ?_
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨Ne.symm hne, fun h => hna (Arc.of_adj h.symm)⟩
  · have hjm : j % r ≠ 0 % r := by rw [Nat.mod_eq_of_lt hj, Nat.zero_mod]; exact hj0
    refine ⟨Ne.symm (uu_ne_ww hD hC hS hα hjm), fun h => ?_⟩
    have := hS.SS_succ j
    obtain ⟨d', hd1, hd2, hseg⟩ := toArcSeg hS hD (x := ww c f s r 0) 0 j (SS c s r j + 1)
      (by omega) (by omega) hjm (Arc.of_adj h)
    exact hno d' hd1 hd2 hseg

/-- 분리집합 `X = C(u₀, w₀]`, `Z = (V − {v_{b1}, v_{b2}}) ∪ {u₀}`. -/
lemma sep_uw0 (hK : KSep G r)
    (hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d))
    (hne : uu c f s r 0 ≠ ww c f s r 0) (harc : Arc G f H (uu c f s r 0) (ww c f s r 0))
    {b1 b2 : ℕ} (hb1 : b1 < r) (hb2 : b2 < r) (hb : b1 ≠ b2)
    (hbl : ∀ t, SS c s r 0 + 1 < t → t < SS c s r (0 + 1) →
      ¬ Arc G f H (f t) (vv c f s r b1) ∧ ¬ Arc G f H (f t) (vv c f s r b2)) : False := by
  have hr2 := hS.two
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have s01 := hS.SS_succ 0
  have hpos : SS c s r 0 + 3 ≤ SS c s r (0 + 1) := by
    by_contra h; exact hne (by unfold uu ww; congr 1; omega)
  set E := (Finset.range r).filter (fun e => e ≠ b1 ∧ e ≠ b2) with hE
  set Z : Finset V := insert (uu c f s r 0) (E.image (fun e => vv c f s r e)) with hZdef
  have hZcard : Z.card + 1 ≤ r := by
    have hsub : E ⊆ ((Finset.range r).erase b1).erase b2 := by
      intro e he
      simp only [hE, Finset.mem_filter, Finset.mem_range] at he
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
      Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega), Finset.card_range] at this
    have h1 := Finset.card_insert_le (uu c f s r 0) (E.image (fun e => vv c f s r e))
    have h2 := Finset.card_image_le (s := E) (f := fun e => vv c f s r e)
    rw [← hZdef] at h1
    omega
  refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r 0 + 2) (hi := SS c s r (0 + 1) - 1)
    (by omega) ?_ ?_ ?_
  · intro y hy hyH
    rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨e, -, rfl⟩
    · exact hC.off _ hyH _ rfl
    · exact hC.off _ hyH _ rfl
  · intro hy
    rw [hZdef, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with h | ⟨e, -, h⟩
    · have := seg_unique hS hD (m := 0) (n := 0) (t := SS c s r 0 + 2) (t' := SS c s r 0 + 1)
        (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := hS.SS_succ e
      have := seg_unique hS hD (m := 0) (n := e) (t := SS c s r 0 + 2) (t' := SS c s r e)
        (by omega) (by omega) le_rfl (by omega) h.symm
      omega
  · intro t ht1 ht2; exact hS.free hD (i := 0) (by omega) (by omega)
  · intro t ht1 ht2 y ⟨t', hy⟩ hIV harc'
    subst hy
    obtain ⟨d', hd', t'', e1, e2, e3⟩ := hS.place hD 0 t'
    rw [← e3] at harc' hIV ⊢
    simp only [Nat.zero_add] at e1 e2
    by_cases hv : t'' = SS c s r d'
    · subst hv
      have hb := hbl t (by omega) (by omega)
      by_cases h1 : d' = b1
      · subst h1; exact absurd harc' hb.1
      by_cases h2 : d' = b2
      · subst h2; exact absurd harc' hb.2
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨d', by simp only [hE, Finset.mem_filter, Finset.mem_range]; omega,
        rfl⟩
    · have hint : SS c s r d' < t'' := by omega
      by_cases h0 : d' = 0
      · subst h0
        by_cases hu : t'' = SS c s r 0 + 1
        · subst hu; exact Finset.mem_insert_self _ _
        · exact absurd ⟨t'', by omega, by omega, rfl⟩ hIV
      · exfalso
        have hseg : ArcSeg G f H c s r (f t) (0 + d') :=
          ⟨t'', by rw [Nat.zero_add]; exact hint, by rw [Nat.zero_add]; exact e2, harc'⟩
        by_cases hw : t = SS c s r (0 + 1) - 1
        · subst hw; exact hno d' (by omega) hd' hseg
        · exact (L4 hD hC hS hα hne harc).2.2 t (by omega) (by omega) d' (by omega) hd' hseg

/-- **L9 (I), w 쪽** (첨자 0). -/
lemma L9w0 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) :
    ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (ww c f s r 0) (0 + d) := by
  by_contra hno'
  have hno : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 0) (0 + d) :=
    fun d h1 h2 h => hno' ⟨d, h1, h2, h⟩
  obtain ⟨hne, hL8⟩ := L8 hD hC hS hα hT hK (a := 0) hno
  have harc := harc_of_noW hD hC hS hα hno hne
  have e01 : SS c s r (0 + 1) = SS c s r 1 := by rw [Nat.zero_add]
  have s01 := hS.SS_succ 0
  have s11 := hS.SS_succ 1
  have hsegU : ArcSeg G f H c s r (uu c f s r 0) (0 + (r - 1)) := by
    have := hS.SS_succ (0 + (r - 1))
    refine ⟨SS c s r (0 + (r - 1) + 1) - 1, by omega, by omega, ?_⟩
    rw [show 0 + r - 1 = 0 + (r - 1) by omega] at hL8; exact hL8
  have L7u := L7 hD hC hS hα hne harc (d := r - 1) (by omega) (by omega) hsegU
  have hw1 : ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (ww c f s r 1) (1 + d) := by
    by_contra hno1
    have h1 : ∀ d, 1 ≤ d → d < r → ¬ ArcSeg G f H c s r (ww c f s r 1) (1 + d) :=
      fun d a b h => hno1 ⟨d, a, b, h⟩
    obtain ⟨-, harc1⟩ := L8 hD hC hS hα hT hK (a := 1) h1
    rw [show 1 + r - 1 = 0 + r by omega, ww_add_r hS hD 0] at harc1
    exact hno 1 le_rfl (by omega) ⟨SS c s r 1 + 1, by simp only [Nat.zero_add]; omega,
      by simp only [Nat.zero_add]; omega, harc1.symm⟩
  obtain ⟨d, hd, hdr, t, ht1, ht2, harcw⟩ := hw1
  by_cases hdl : d = r - 1
  · rw [show 1 + d = 0 + r by omega, hS.SS_add_r 0] at ht1
    rw [show 1 + d + 1 = 1 + r by omega, hS.SS_add_r 1] at ht2
    have hft : f (t - c) = f t := by rw [← hD.per (t - c), Nat.sub_add_cancel (by omega)]
    rw [← hft] at harcw
    simp only [Nat.zero_add] at s01
    by_cases hu : t - c = SS c s r 0 + 1
    · rw [hu] at harcw
      have hsegU1 : ArcSeg G f H c s r (uu c f s r 0) (0 + 1) :=
        ⟨SS c s r (1 + 1) - 1, by simp only [Nat.zero_add]; omega,
          by simp only [Nat.zero_add]; omega, harcw.symm⟩
      have L7b := L7 hD hC hS hα hne harc (d := 1) le_rfl (by omega) hsegU1
      refine sep_uw0 hD hC hS hα hK hno hne harc (b1 := 0) (b2 := 2) (by omega) (by omega)
        (by omega) (fun t h1 h2 => ⟨(L7u t h1 h2).2, ?_⟩)
      have := (L7b t h1 h2).1
      rwa [show 0 + 1 + 1 = 2 by omega] at this
    · have hseg : ArcSeg G f H c s r (f (t - c)) (0 + 1) :=
        ⟨SS c s r (1 + 1) - 1, by simp only [Nat.zero_add]; omega,
          by simp only [Nat.zero_add]; omega, harcw.symm⟩
      by_cases hw : t - c = SS c s r (0 + 1) - 1
      · rw [hw] at hseg; exact hno 1 le_rfl (by omega) hseg
      · exact (L4 hD hC hS hα hne harc).2.2 (t - c) (by omega) (by simp only [Nat.zero_add]; omega)
          1 le_rfl (by omega) hseg
  · obtain ⟨-, e, he, harc2⟩ := L6' hD hC hS hα (a := 1) hd hdr ⟨t, ht1, ht2, harcw⟩
    have L5a := L5_7 hD hC hS hα (a := 0) (i := 1 + d) (j := 1 + e) (Or.inr harc) (by omega)
      (by omega) (by omega) (by rw [Nat.zero_add, Nat.zero_add]; exact harc2)
    refine sep_uw0 hD hC hS hα hK hno hne harc (b1 := 0) (b2 := e + 2) (by omega) (by omega)
      (by omega) (fun t h1 h2 => ⟨(L7u t h1 h2).2, ?_⟩)
    have := (L5a t (by omega) h2).1
    rwa [show 0 + (1 + e) + 1 = e + 2 by omega] at this

/-- **L9 (I), w 쪽** (일반 첨자, 회전). -/
lemma L9w (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (a : ℕ) :
    ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (ww c f s r a) (a + d) := by
  obtain ⟨d, hd, hdr, h⟩ := L9w0 (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a)
    hα hT hK hr
  rw [ArcSeg_rot hD hS a, ww_rot hS a 0, Nat.add_zero, Nat.zero_add] at h
  exact ⟨d, hd, hdr, h⟩

/-- **L9 (I), u 쪽** (첨자 0, 뒤집기). -/
lemma L9u0 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) :
    ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (uu c f s r 0) (0 + d) := by
  obtain ⟨d, hd, hdr, h⟩ := L9w0 (Cy.revf hD (SS c s r 1)) (Comp.revf hD hC (SS c s r 1))
    (hS.revf hD) hα hT hK hr
  rw [Nat.zero_add, ArcSeg_revf hS hD hdr, ww_revf hS hD (by omega), Nat.sub_zero] at h
  have e : uu c f s r r = uu c f s r 0 := by
    have := uu_add_r hS hD 0; rwa [Nat.zero_add] at this
  rw [e] at h
  exact ⟨r - d, by omega, by omega, by rw [Nat.zero_add]; exact h⟩

/-- **L9 (I), u 쪽** (일반 첨자). -/
lemma L9u (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (a : ℕ) :
    ∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (uu c f s r a) (a + d) := by
  obtain ⟨d, hd, hdr, h⟩ := L9u0 (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a)
    hα hT hK hr
  rw [ArcSeg_rot hD hS a, uu_rot hS a 0, Nat.add_zero, Nat.zero_add] at h
  exact ⟨d, hd, hdr, h⟩


/-- 분리집합 `X = C(u₀, w₀)`, `Z = (V ∪ {u₀, w₀}) − {v_{b1}, v_{b2}, v_{b3}}`. -/
lemma sep_int0 (hK : KSep G r)
    (hne : uu c f s r 0 ≠ ww c f s r 0) (harc : Arc G f H (uu c f s r 0) (ww c f s r 0))
    (hl : SS c s r 0 + 4 ≤ SS c s r (0 + 1))
    {b1 b2 b3 : ℕ} (hb1 : b1 < r) (hb2 : b2 < r) (hb3 : b3 < r)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (hbl : ∀ t, SS c s r 0 + 1 < t → t < SS c s r (0 + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r b1) ∧ ¬ Arc G f H (f t) (vv c f s r b2) ∧
      ¬ Arc G f H (f t) (vv c f s r b3)) : False := by
  have hr2 := hS.two
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  set E := (Finset.range r).filter (fun e => e ≠ b1 ∧ e ≠ b2 ∧ e ≠ b3) with hE
  set Z : Finset V := insert (uu c f s r 0) (insert (ww c f s r 0)
    (E.image (fun e => vv c f s r e))) with hZdef
  have hZcard : Z.card + 1 ≤ r := by
    have hsub : E ⊆ (((Finset.range r).erase b1).erase b2).erase b3 := by
      intro e he
      simp only [hE, Finset.mem_filter, Finset.mem_range] at he
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
      Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
      Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega), Finset.card_range] at this
    have h1 := Finset.card_insert_le (uu c f s r 0) (insert (ww c f s r 0)
      (E.image (fun e => vv c f s r e)))
    have h2 := Finset.card_insert_le (ww c f s r 0) (E.image (fun e => vv c f s r e))
    have h3 := Finset.card_image_le (s := E) (f := fun e => vv c f s r e)
    rw [← hZdef] at h1
    omega
  refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r 0 + 2) (hi := SS c s r (0 + 1) - 2)
    (by omega) ?_ ?_ ?_
  · intro y hy hyH
    rw [hZdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | rfl | ⟨e, -, rfl⟩
    · exact hC.off _ hyH _ rfl
    · exact hC.off _ hyH _ rfl
    · exact hC.off _ hyH _ rfl
  · intro hy
    rw [hZdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with h | h | ⟨e, -, h⟩
    · have := seg_unique hS hD (m := 0) (n := 0) (t := SS c s r 0 + 2) (t' := SS c s r 0 + 1)
        (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := seg_unique hS hD (m := 0) (n := 0) (t := SS c s r 0 + 2)
        (t' := SS c s r (0 + 1) - 1) (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := hS.SS_succ e
      have := seg_unique hS hD (m := 0) (n := e) (t := SS c s r 0 + 2) (t' := SS c s r e)
        (by omega) (by omega) le_rfl (by omega) h.symm
      omega
  · intro t ht1 ht2; exact hS.free hD (i := 0) (by omega) (by omega)
  · intro t ht1 ht2 y ⟨t', hy⟩ hIV harc'
    subst hy
    obtain ⟨d', hd', t'', e1, e2, e3⟩ := hS.place hD 0 t'
    rw [← e3] at harc' hIV ⊢
    simp only [Nat.zero_add] at e1 e2
    by_cases hv : t'' = SS c s r d'
    · subst hv
      have hb := hbl t (by omega) (by omega)
      by_cases h1 : d' = b1
      · subst h1; exact absurd harc' hb.1
      by_cases h2 : d' = b2
      · subst h2; exact absurd harc' hb.2.1
      by_cases h3 : d' = b3
      · subst h3; exact absurd harc' hb.2.2
      apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨d', by simp only [hE, Finset.mem_filter, Finset.mem_range]; omega,
        rfl⟩
    · have hint : SS c s r d' < t'' := by omega
      by_cases h0 : d' = 0
      · subst h0
        by_cases hu : t'' = SS c s r 0 + 1
        · subst hu; exact Finset.mem_insert_self _ _
        by_cases hw : t'' = SS c s r (0 + 1) - 1
        · subst hw; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        exact absurd ⟨t'', by omega, by omega, rfl⟩ hIV
      · exfalso
        have hseg : ArcSeg G f H c s r (f t) (0 + d') :=
          ⟨t'', by rw [Nat.zero_add]; exact hint, by rw [Nat.zero_add]; exact e2, harc'⟩
        exact (L4 hD hC hS hα hne harc).2.2 t (by omega) (by omega) d' (by omega) hd' hseg

/-- **L9 (II)** (첨자 0): `len 0 ≥ 3` 이면 호 `u 0 – w 0` 은 없다. -/
lemma L9c0 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (hl : 3 ≤ len c s r 0)
    (harc : Arc G f H (uu c f s r 0) (ww c f s r 0)) : False := by
  unfold len at hl
  have e01 : SS c s r (0 + 1) = SS c s r 1 := by rw [Nat.zero_add]
  have e011 : SS c s r (0 + 1 + 1) = SS c s r (1 + 1) := by rw [Nat.zero_add]
  have s01 := hS.SS_succ 0
  have s11 := hS.SS_succ 1
  have hne : uu c f s r 0 ≠ ww c f s r 0 := fun h => by
    have := uw_pos hD hC hS hα h; omega
  obtain ⟨du, hdu, hdur, hsu⟩ := L9u0 hD hC hS hα hT hK hr
  obtain ⟨dw, hdw, hdwr, hsw⟩ := L9w0 hD hC hS hα hT hK hr
  have L7u := L7 hD hC hS hα hne harc hdu hdur hsu
  have L7w := L7' hD hC hS hα hne harc hdw hdwr hsw
  have bl01 : ∀ t, SS c s r 0 + 1 < t → t < SS c s r (0 + 1) - 1 →
      ¬ Arc G f H (f t) (vv c f s r 0) ∧ ¬ Arc G f H (f t) (vv c f s r 1) := by
    intro t h1 h2
    refine ⟨(L7u t h1 (by omega)).2, ?_⟩
    have := (L7w t (by omega) h2).2; rwa [Nat.zero_add] at this
  obtain ⟨d, hd, hdr, t, ht1, ht2, harcw⟩ := L9w hD hC hS hα hT hK hr 1
  by_cases hdl : d = r - 1
  · rw [show 1 + d = 0 + r by omega, hS.SS_add_r 0] at ht1
    rw [show 1 + d + 1 = 1 + r by omega, hS.SS_add_r 1] at ht2
    have hft : f (t - c) = f t := by rw [← hD.per (t - c), Nat.sub_add_cancel (by omega)]
    rw [← hft] at harcw
    by_cases hu : t - c = SS c s r 0 + 1
    · rw [hu] at harcw
      have hsegU1 : ArcSeg G f H c s r (uu c f s r 0) (0 + 1) :=
        ⟨SS c s r (1 + 1) - 1, by omega, by omega, harcw.symm⟩
      have L7b := L7 hD hC hS hα hne harc (d := 1) le_rfl (by omega) hsegU1
      refine sep_int0 hD hC hS hα hK hne harc (by omega) (b1 := 0) (b2 := 1) (b3 := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t h1 h2 => ⟨(bl01 t h1 h2).1, (bl01 t h1 h2).2, ?_⟩)
      have := (L7b t h1 (by omega)).1
      rwa [show 0 + 1 + 1 = 2 by omega] at this
    by_cases hw : t - c = SS c s r (0 + 1) - 1
    · rw [hw] at harcw
      exact ww_ww' hS hD hC (m := 1) (n := 0)
        (by rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod]; omega) harcw
    · have hseg : ArcSeg G f H c s r (f (t - c)) (0 + 1) :=
        ⟨SS c s r (1 + 1) - 1, by omega, by omega, harcw.symm⟩
      exact (L4 hD hC hS hα hne harc).2.2 (t - c) (by omega) (by omega) 1 le_rfl (by omega) hseg
  · obtain ⟨-, e, he, harc2⟩ := L6' hD hC hS hα (a := 1) hd hdr ⟨t, ht1, ht2, harcw⟩
    have L5a := L5_7 hD hC hS hα (a := 0) (i := 1 + d) (j := 1 + e) (Or.inr harc) (by omega)
      (by omega) (by omega) (by rw [Nat.zero_add, Nat.zero_add]; exact harc2)
    refine sep_int0 hD hC hS hα hK hne harc (by omega) (b1 := 0) (b2 := 1) (b3 := 1 + d)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t h1 h2 => ⟨(bl01 t h1 h2).1, (bl01 t h1 h2).2, ?_⟩)
    have := (L5a t (by omega) (by omega)).2
    rwa [Nat.zero_add] at this

/-- **L9.** -/
lemma L9 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (a : ℕ) :
    (∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (uu c f s r a) (a + d)) ∧
    (∃ d, 1 ≤ d ∧ d < r ∧ ArcSeg G f H c s r (ww c f s r a) (a + d)) ∧
    (3 ≤ len c s r a → ¬ Arc G f H (uu c f s r a) (ww c f s r a)) := by
  refine ⟨L9u hD hC hS hα hT hK hr a, L9w hD hC hS hα hT hK hr a, fun hl harc => ?_⟩
  refine L9c0 (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hT hK hr
    (by rw [len_rot hS a 0, Nat.add_zero]; exact hl) ?_
  rw [uu_rot hS a 0, ww_rot hS a 0, Nat.add_zero, Arc.rot_iff hD]
  exact harc

/-- **L10 (11)** (첨자 0): `u₀` 가 `C(v_j, v_{j+1}]` 의 `y = f t`, `y' = f t'` 와 호로 이어지면
`t' = t + 1` 이다. (원문: `C(y,y')` 의 점은 `U` 중 `u₀` 하고만 이웃, `q` 셈, 순환 두 가지) -/
lemma L10_11z {j t t' : ℕ} (hj : 1 ≤ j) (hjr : j < r) (ht : SS c s r j < t) (htt : t + 1 < t')
    (ht' : t' ≤ SS c s r (j + 1)) (h1 : Arc G f H (uu c f s r 0) (f t))
    (h2 : Arc G f H (uu c f s r 0) (f t')) : False := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have e01 : SS c s r (0 + 1) = SS c s r 1 := rfl
  have uuc : ∀ j, f (SS c s r j + c + 1) = uu c f s r j := by
    intro j; unfold uu; rw [show SS c s r j + c + 1 = SS c s r j + 1 + c by omega, hD.per]
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  have gj := hS.SS_succ j
  have g0 := hS.SS_succ 0; rw [e01] at g0
  have m1j := hS.SS_mono hj
  have mjr := hS.SS_mono (show j + 1 ≤ r by omega); rw [hSr] at mjr
  have hty : SS c s r j + 1 < t := by
    by_contra hc
    have e : t = SS c s r j + 1 := by omega
    rw [e] at h1
    exact uu_uu' hS hD hC (m := 0) (n := j) (by rw [Nat.zero_mod, Nat.mod_eq_of_lt hjr]; omega) h1
  have hasU : ∀ b, SS c s r j + 1 < b → b < SS c s r (j + 1) →
      ∃ l < r, G.Adj (f b) (uu c f s r l) := by
    intro b hb1 hb2
    by_contra hno; push Not at hno
    refine cnt_U hS hD hC hα ⟨z0, hz0⟩ (x := f b) ⟨_, rfl⟩
      (fun z hz hadj => hS.free hD (i := j) (t := b) (by omega) (by omega) ⟨z, hz, hadj⟩) ?_
    intro l hl
    refine ⟨fun e => ?_, hno l hl⟩
    have := hS.SS_succ l
    have := seg_unique hS hD (m := j) (n := l) (t := b) (t' := SS c s r l + 1)
      (by omega) (by omega) (by omega) (by omega) e
    omega
  have fwd : ∀ a0 m l, SS c s r j + 1 < a0 → a0 + 1 ≤ SS c s r (j + 1) → m < r →
      (m = 0 ∨ j < m) → Arc G f H (f a0) (uu c f s r m) → l < r →
      G.Adj (f (a0 + 1)) (uu c f s r l) → l = 0 ∨ j < l := by
    intro a0 m l h1' h2' hm hm' harc hl hadj
    by_contra hc; push Not at hc
    have hl1 := hS.SS_lt (show 0 < l by omega)
    have hlj := hS.SS_mono (show l ≤ j by omega)
    rcases hm' with rfl | hjm
    · refine L2_UU hD hC (a := a0) (p := SS c s r 0 + c) (q := SS c s r l + c) (by omega)
        (by omega) (by omega) (attc 0) (attc l) ?_ ?_
      · rw [uuc]; exact harc.symm
      · rw [uuc]; exact Arc.of_adj hadj.symm
    · have hjm1 := hS.SS_mono (show j + 1 ≤ m by omega)
      have hmr := hS.SS_lt hm; rw [hSr] at hmr
      refine L2_UU hD hC (a := a0) (p := SS c s r m) (q := SS c s r l + c) (by omega)
        (by omega) (by omega) (hS.att_SS hD m) (attc l) harc.symm ?_
      rw [uuc]; exact Arc.of_adj hadj.symm
  have bwd : ∀ a0 m l, SS c s r j + 1 < a0 → a0 + 1 ≤ SS c s r (j + 1) → m ≤ j →
      Arc G f H (f (a0 + 1)) (uu c f s r m) → l < r → G.Adj (f a0) (uu c f s r l) → l ≤ j := by
    intro a0 m l h1' h2' hm harc hl hadj
    by_contra hc; push Not at hc
    have hjl := hS.SS_mono (show j + 1 ≤ l by omega)
    have hlr := hS.SS_lt hl; rw [hSr] at hlr
    have hm0 := hS.SS_mono (Nat.zero_le m)
    have hmj := hS.SS_mono hm
    refine L2_UU hD hC (a := a0) (p := SS c s r l) (q := SS c s r m + c) (by omega)
      (by omega) (by omega) (hS.att_SS hD l) (attc m) (Arc.of_adj hadj.symm) ?_
    rw [uuc]; exact harc.symm
  have fch : ∀ k, t + 1 + k < t' → ∀ l < r, G.Adj (f (t + 1 + k)) (uu c f s r l) →
      l = 0 ∨ j < l := by
    intro k
    induction k with
    | zero =>
      intro hk l hl hadj
      simp only [Nat.add_zero] at hadj
      exact fwd t 0 l (by omega) (by omega) hr0 (Or.inl rfl) h1.symm hl hadj
    | succ k ih =>
      intro hk l hl hadj
      obtain ⟨m, hm, hadjm⟩ := hasU (t + 1 + k) (by omega) (by omega)
      have := ih (by omega) m hm hadjm
      rw [show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega] at hadj
      exact fwd (t + 1 + k) m l (by omega) (by omega) hm this (Arc.of_adj hadjm) hl hadj
  have bch : ∀ k, t + 1 + k < t' → ∀ l < r, G.Adj (f (t' - 1 - k)) (uu c f s r l) → l ≤ j := by
    intro k
    induction k with
    | zero =>
      intro hk l hl hadj
      simp only [Nat.sub_zero] at hadj
      exact bwd (t' - 1) 0 l (by omega) (by omega) (Nat.zero_le _)
        (by rw [show t' - 1 + 1 = t' by omega]; exact h2.symm) hl hadj
    | succ k ih =>
      intro hk l hl hadj
      obtain ⟨m, hm, hadjm⟩ := hasU (t' - 1 - k) (by omega) (by omega)
      have := ih (by omega) m hm hadjm
      exact bwd (t' - 1 - (k + 1)) m l (by omega) (by omega) this
        (by rw [show t' - 1 - (k + 1) + 1 = t' - 1 - k by omega]; exact Arc.of_adj hadjm) hl hadj
  have yU : ∀ l < r, G.Adj (f (t + 1)) (uu c f s r l) → l = 0 := by
    intro l hl hadj
    have a := fch 0 (by omega) l hl (by simpa using hadj)
    have b := bch (t' - 2 - t) (by omega) l hl
      (by rwa [show t' - 1 - (t' - 2 - t) = t + 1 by omega])
    omega
  have yu0 : G.Adj (f (t + 1)) (uu c f s r 0) := by
    obtain ⟨l, hl, hadj⟩ := hasU (t + 1) (by omega) (by omega)
    have := yU l hl hadj; subst this; exact hadj
  have wy : ¬ G.Adj (ww c f s r 0) (f (t + 1)) := by
    intro hadj
    refine L2_UW hD hC (a := t) (p := SS c s r 0 + c) (q := SS c s r 1 + c) (by omega)
      (by omega) (by omega) (attc 0) (attc 1) ?_ ?_
    · rw [uuc]; exact h1
    · rw [show SS c s r 1 + c - 1 = SS c s r 1 - 1 + c by omega, hD.per]; exact Arc.of_adj hadj
  have hex : ∃ k, SS c s r 0 + 1 + k ≤ SS c s r 1 - 1 ∧
      ¬ G.Adj (f (SS c s r 0 + 1 + k)) (f (t + 1)) :=
    ⟨SS c s r 1 - 1 - (SS c s r 0 + 1), by omega, by
      rw [show SS c s r 0 + 1 + (SS c s r 1 - 1 - (SS c s r 0 + 1)) = SS c s r 1 - 1 by omega]
      exact wy⟩
  set k0 := Nat.find hex with hk0
  obtain ⟨hk0a, hk0b⟩ := Nat.find_spec hex
  rw [← hk0] at hk0a hk0b
  have hk0pos : k0 ≠ 0 := by
    intro e; rw [e] at hk0b; exact hk0b yu0.symm
  set q := SS c s r 0 + 1 + k0 with hq
  have prevq : G.Adj (f (q - 1)) (f (t + 1)) := by
    have := Nat.find_min hex (m := k0 - 1) (by omega)
    push Not at this
    have h' := this (by omega)
    rwa [show SS c s r 0 + 1 + (k0 - 1) = q - 1 by omega] at h'
  by_cases hqi : ∃ i < r, i ≠ 0 ∧ G.Adj (f q) (uu c f s r i)
  swap
  · push Not at hqi
    have hinj : Set.InjOn (fun j => uu c f s r j) (Finset.range r : Set ℕ) := by
      have := Uall_card hS hD hC
      exact Finset.card_image_iff.mp (by rw [this, Finset.card_range])
    set Ui := ((Finset.range r).erase 0).image (fun j => uu c f s r j) with hUi
    have hUicard : Ui.card = r - 1 := by
      rw [hUi, Finset.card_image_of_injOn (hinj.mono (by simp)), Finset.card_erase_of_mem
        (by simp; omega), Finset.card_range]
    have memUi : ∀ y ∈ Ui, ∃ l < r, l ≠ 0 ∧ y = uu c f s r l := by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_erase, Finset.mem_range] at hl
      exact ⟨l, hl.2, hl.1, rfl⟩
    have hyq : f (t + 1) ≠ f q := by
      intro e
      have := seg_unique hS hD (m := j) (n := 0) (t := t + 1) (t' := q)
        (by omega) (by omega) (by omega) (by rw [e01]; omega) e
      rw [Nat.mod_eq_of_lt hjr, Nat.zero_mod] at this
      omega
    have hqnot : f q ∉ insert (f (t + 1)) Ui := by
      rw [Finset.mem_insert]
      rintro (e | hU)
      · exact hyq e.symm
      · obtain ⟨l, hl, -, e⟩ := memUi _ hU
        have := hS.SS_succ l
        have := seg_unique hS hD (m := 0) (n := l) (t := q) (t' := SS c s r l + 1)
          (by omega) (by rw [e01]; omega) (by omega) (by omega) e
        omega
    have hynot : f (t + 1) ∉ Ui := by
      intro hU
      obtain ⟨l, hl, -, e⟩ := memUi _ hU
      have := hS.SS_succ l
      have := seg_unique hS hD (m := j) (n := l) (t := t + 1) (t' := SS c s r l + 1)
        (by omega) (by omega) (by omega) (by omega) e
      omega
    have := count_core hα hC hz0 (insert (f q) (insert (f (t + 1)) Ui)) ?_ ?_ ?_
    · rw [Finset.card_insert_of_notMem hqnot, Finset.card_insert_of_notMem hynot, hUicard] at this
      omega
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨l, -, -, rfl⟩ := memUi _ hy; exact ⟨_, rfl⟩
    · intro y hy y' hy'
      rw [Finset.mem_insert, Finset.mem_insert] at hy hy'
      rcases hy with rfl | rfl | hy <;> rcases hy' with rfl | rfl | hy'
      · exact G.loopless.irrefl _
      · exact hk0b
      · obtain ⟨l, hl, hl0, rfl⟩ := memUi _ hy'; exact hqi l hl hl0
      · exact fun h => hk0b h.symm
      · exact G.loopless.irrefl _
      · obtain ⟨l, hl, hl0, rfl⟩ := memUi _ hy'; exact fun h => hl0 (yU l hl h)
      · obtain ⟨l, hl, hl0, rfl⟩ := memUi _ hy; exact fun h => hqi l hl hl0 h.symm
      · obtain ⟨l, hl, hl0, rfl⟩ := memUi _ hy; exact fun h => hl0 (yU l hl h.symm)
      · obtain ⟨l, hl, -, rfl⟩ := memUi _ hy
        obtain ⟨l', hl', -, rfl⟩ := memUi _ hy'
        by_cases e : l = l'
        · subst e; exact G.loopless.irrefl _
        · intro hadj
          exact uu_uu' hS hD hC (by rwa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'])
            (Arc.of_adj hadj)
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact fun h => hS.free hD (i := 0) (t := q) (by omega) (by rw [e01]; omega) ⟨z0, hz0, h⟩
      · exact fun h => hS.free hD (i := j) (t := t + 1) (by omega) (by omega) ⟨z0, hz0, h⟩
      · obtain ⟨l, -, -, rfl⟩ := memUi _ hy; exact uu_not_adjH hS hD hz0
  obtain ⟨i, hi, hi0, hqadj⟩ := hqi
  obtain ⟨Bl, hB⟩ := h1
  have p1 : PathL G (up f (SS c s r 0 + 1) (q - 1 - SS c s r 0)) (uu c f s r 0) (f (q - 1)) :=
    PathL.ofUp hD (by omega) (by omega)
  rcases Nat.lt_or_ge j i with hji | hij
  · -- u_i 가 y 뒤: C[u₀,q⁻] y⁺… v_i W v₀ C⁻[v₀,u_i] q… y
    have mji := hS.SS_mono (show j + 1 ≤ i by omega)
    have hir := hS.SS_lt hi; rw [hSr] at hir
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att_SS hD i) (attc 0)
    have p2 : PathL G (up f (t + 1) (SS c s r i - t)) (f (t + 1)) (f (SS c s r i)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p3 : PathL G (dn f (SS c s r i + 1) (SS c s r 0 + c - SS c s r i))
        (f (SS c s r 0 + c)) (uu c f s r i) := PathL.ofDn hD (by omega) (by omega)
    have p4 : PathL G (up f q (t - q + 1)) (f q) (f t) := PathL.ofUp hD (by omega) (by omega)
    have hcl := (p1.app (p2.app (hX.app (p3.app p4 hqadj.symm) hXL) hX0) prevq).close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok (Q := Bl.reverse) (X := X) (B := []) (f := f) hC
      (List.nodup_reverse.mpr hB.1) hXn List.nodup_nil
      (fun z hz => hB.2.1 z (List.mem_reverse.mp hz)) hXH (by simp) (by simp)
    refine finish hD (O := Bl.reverse ++ (X ++ [])) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 1) (q - 1 - SS c s r 0) ++
        (List.range' (t + 1) (SS c s r i - t) ++
        (List.range' (SS c s r i + 1) (SS c s r 0 + c - SS c s r i) ++
          List.range' q (t - q + 1)))) ?_ hcl hOn hOo ?_ (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse, List.append_nil]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := q) (b3 := t + 1)
        (b4 := SS c s r i + 1) (n1 := q - 1 - SS c s r 0) (n2 := t - q + 1)
        (n3 := SS c s r i - t) (n4 := SS c s r 0 + c - SS c s r i)
        (by omega) (by omega) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega
  · -- u_i 가 y 앞: C[u₀,q⁻] y⁺… v₀ W v_i C⁻[v_i,q] u_i… y
    have mi := hS.SS_mono (show 1 ≤ i by omega)
    have mij := hS.SS_mono hij
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (attc 0) (hS.att_SS hD i)
    have p2 : PathL G (up f (t + 1) (SS c s r 0 + c - t)) (f (t + 1)) (f (SS c s r 0 + c)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p3 : PathL G (dn f q (SS c s r i - q + 1)) (f (SS c s r i)) (f q) :=
      PathL.ofDn hD (by omega) (by omega)
    have p4 : PathL G (up f (SS c s r i + 1) (t - SS c s r i)) (uu c f s r i) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have hcl := (p1.app (p2.app (hX.app (p3.app p4 hqadj) hXL) hX0) prevq).close_arc hB
    obtain ⟨hOn, hOo⟩ := O_ok (Q := Bl.reverse) (X := X) (B := []) (f := f) hC
      (List.nodup_reverse.mpr hB.1) hXn List.nodup_nil
      (fun z hz => hB.2.1 z (List.mem_reverse.mp hz)) hXH (by simp) (by simp)
    refine finish hD (O := Bl.reverse ++ (X ++ [])) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 1) (q - 1 - SS c s r 0) ++
        (List.range' (t + 1) (SS c s r 0 + c - t) ++
        (List.range' q (SS c s r i - q + 1) ++
          List.range' (SS c s r i + 1) (t - SS c s r i)))) ?_ hcl hOn hOo ?_ (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse, List.append_nil]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := q) (b3 := SS c s r i + 1)
        (b4 := t + 1) (n1 := q - 1 - SS c s r 0) (n2 := SS c s r i - q + 1)
        (n3 := t - SS c s r i) (n4 := SS c s r 0 + c - t)
        (by omega) (by omega) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega

/-- **L11 (I)** (첨자 0, 원문 새 순환): 호 `u₀ – v_{r-1}` 은 없다.
L9 로 `u_{r-1}` 에서 `L_k` 로 가는 호, 그 마지막 점 `y`, `y⁺ ~ u_l` (`k < l ≤ r-2`) 를 잡고
`C[u₀,y] · B′ · C[u_{r-1},v₀] · W[v₀,H,v_l] · C⁻[v_l,y⁺] · C[u_l,v_{r-1}] · B` 로 더 긴 순환. -/
lemma L11_I (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r)
    (h : Arc G f H (uu c f s r 0) (vv c f s r (r - 1))) : False := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have en : SS c s r (r - 1 + 1) = SS c s r r := by rw [show r - 1 + 1 = r by omega]
  have gn := hS.SS_succ (r - 1); rw [en] at gn
  have uuc : ∀ j, f (SS c s r j + c + 1) = uu c f s r j := by
    intro j; unfold uu; rw [show SS c s r j + c + 1 = SS c s r j + 1 + c by omega, hD.per]
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  -- u_{r-1} 에서 L_k 로 가는 호 (L9)
  obtain ⟨d, hd, hdr, t1, ht1a, ht1b, ht1c⟩ := L9u hD hC hS hα hT hK hr (r - 1)
  set k := d - 1 with hk
  have ek1 : SS c s r (r - 1 + d) = SS c s r k + c := by
    rw [show r - 1 + d = k + r by omega, hS.SS_add_r]
  have ek2 : SS c s r (r - 1 + d + 1) = SS c s r (k + 1) + c := by
    rw [show r - 1 + d + 1 = (k + 1) + r by omega, hS.SS_add_r]
  rw [ek1] at ht1a; rw [ek2] at ht1b
  have hft1 : f (t1 - c) = f t1 := by rw [← hD.per (t1 - c), Nat.sub_add_cancel (by omega)]
  have gk := hS.SS_succ k
  have mk1 := hS.SS_mono (show k + 1 ≤ r - 1 by omega)
  -- y: L_k 에서 u_{r-1} 과 호로 이어진 마지막 점
  let P : ℕ → Prop := fun t => SS c s r k < t ∧ Arc G f H (uu c f s r (r - 1)) (f t)
  set m := Nat.findGreatest P (SS c s r (k + 1) - 1) with hm
  have hPm : P m := Nat.findGreatest_spec (P := P) (m := t1 - c) (by omega)
    ⟨by omega, by rw [hft1]; exact ht1c⟩
  have hmle : m ≤ SS c s r (k + 1) - 1 := Nat.findGreatest_le _
  obtain ⟨hm1, harcy⟩ := hPm
  have hlast : ∀ t', m < t' → t' ≤ SS c s r (k + 1) - 1 →
      ¬ Arc G f H (uu c f s r (r - 1)) (f t') := by
    intro t' a1 a2 a3
    have := Nat.le_findGreatest (P := P) a2 ⟨by omega, a3⟩
    rw [← hm] at this; omega
  -- y ≠ u_k (L1)
  have hmu : m ≠ SS c s r k + 1 := by
    intro e
    rw [e] at harcy
    exact uu_uu' hS hD hC (m := r - 1) (n := k)
      (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) harcy
  -- y ≠ w_k (L2 (2))
  have hmw : m ≠ SS c s r (k + 1) - 1 := by
    intro e
    have := hS.SS_mono (Nat.zero_le k)
    refine L2_UW hD hC (a := SS c s r (r - 1)) (p := SS c s r r) (q := SS c s r (k + 1) + c)
      (by omega) (by omega) (by omega) (hS.att_SS hD r) (attc (k + 1)) ?_ ?_
    · rw [hSr, show SS c s r 0 + c + 1 = SS c s r 0 + 1 + c by omega, hD.per]
      exact h
    · rw [show SS c s r (k + 1) + c - 1 = SS c s r (k + 1) - 1 + c by omega, hD.per, ← e]
      exact harcy.symm
  -- y⁺ ~ u_l, k < l ≤ r-2
  have hex : ∃ l < r, G.Adj (f (m + 1)) (uu c f s r l) := by
    by_contra hno; push Not at hno
    refine cnt_U hS hD hC hα ⟨z0, hz0⟩ (x := f (m + 1)) ⟨_, rfl⟩
      (fun z hz hadj => hS.free hD (i := k) (t := m + 1) (by omega) (by omega) ⟨z, hz, hadj⟩) ?_
    intro j hj
    refine ⟨fun e => ?_, hno j hj⟩
    have := hS.SS_succ j
    have := seg_unique hS hD (m := k) (n := j) (t := m + 1) (t' := SS c s r j + 1)
      (by omega) (by omega) (by omega) (by omega) e
    omega
  obtain ⟨l, hl, hadjl⟩ := hex
  have hlr : l ≠ r - 1 := by
    rintro rfl
    exact hlast (m + 1) (by omega) (by omega) (Arc.of_adj hadjl.symm)
  have hlk : k < l := by
    by_contra hlk; push Not at hlk
    have := hS.SS_mono hlk
    refine L2_UU hD hC (a := m) (p := SS c s r (r - 1)) (q := SS c s r l + c) (by omega)
      (by have := hS.SS_mono (Nat.zero_le l); omega) (by omega) (hS.att_SS hD _) (attc l)
      harcy ?_
    rw [uuc]; exact Arc.of_adj hadjl.symm
  have ml := hS.SS_mono (show k + 1 ≤ l by omega)
  have ml2 := hS.SS_lt (show l < r - 1 by omega)
  -- 호 목록과 H 경로
  obtain ⟨Bl, hB⟩ := h
  obtain ⟨Al, hA⟩ := harcy
  have hAr := hA.symm
  have hdisj : ∀ z ∈ Al.reverse, z ∉ Bl := by
    intro z hz hzB
    obtain ⟨E, hE, -⟩ := arc_meet hB hA ⟨z, hzB, List.mem_reverse.mp hz⟩
    exact uu_uu' hS hD hC (m := 0) (n := r - 1)
      (by rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; omega) ⟨E, hE⟩
  obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att_SS hD r) (hS.att_SS hD l)
  -- 경로 조립
  have p1 : PathL G (up f (SS c s r 0 + 1) (m - SS c s r 0)) (uu c f s r 0) (f m) :=
    PathL.ofUp hD (by have := hS.SS_mono (Nat.zero_le k); omega)
      (by have := hS.SS_mono (Nat.zero_le k); omega)
  have p2 : PathL G (up f (SS c s r (r - 1) + 1) (SS c s r r - SS c s r (r - 1)))
      (uu c f s r (r - 1)) (f (SS c s r r)) := PathL.ofUp hD (by omega) (by omega)
  have p3 : PathL G (dn f (m + 1) (SS c s r l - m)) (f (SS c s r l)) (f (m + 1)) :=
    PathL.ofDn hD (by omega) (by omega)
  have p4 : PathL G (up f (SS c s r l + 1) (SS c s r (r - 1) - SS c s r l)) (uu c f s r l)
      (vv c f s r (r - 1)) := PathL.ofUp hD (e := SS c s r (r - 1)) (by omega) (by omega)
  have hall : PathL G (up f (SS c s r 0 + 1) (m - SS c s r 0) ++
      (Al.reverse ++ (up f (SS c s r (r - 1) + 1) (SS c s r r - SS c s r (r - 1)) ++
      (X ++ (dn f (m + 1) (SS c s r l - m) ++
        up f (SS c s r l + 1) (SS c s r (r - 1) - SS c s r l))))))
      (uu c f s r 0) (vv c f s r (r - 1)) :=
    p1.arc hAr (p2.app (hX.app (p3.app p4 hadjl) hXL) hX0)
  have hcl := hall.close_arc hB
  obtain ⟨hOn, hOo⟩ := O_ok hC (List.nodup_reverse.mpr hA.1) hXn hB.1
    (fun z hz => hA.2.1 z (List.mem_reverse.mp hz)) hXH hB.2.1 hdisj
  refine finish hD (O := Al.reverse ++ (X ++ Bl)) (SS c s r 0 + 1)
    (I := List.range' (SS c s r 0 + 1) (m - SS c s r 0) ++
      (List.range' (SS c s r (r - 1) + 1) (SS c s r r - SS c s r (r - 1)) ++
      (List.range' (m + 1) (SS c s r l - m) ++
        List.range' (SS c s r l + 1) (SS c s r (r - 1) - SS c s r l)))) ?_ hcl hOn hOo ?_
    (by simp [hXne])
  · rw [List.perm_iff_count]; intro w
    simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
      List.count_reverse]
    omega
  · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := m + 1) (b3 := SS c s r l + 1)
      (b4 := SS c s r (r - 1) + 1) (n1 := m - SS c s r 0) (n2 := SS c s r l - m)
      (n3 := SS c s r (r - 1) - SS c s r l) (n4 := SS c s r r - SS c s r (r - 1))
      (by have := hS.SS_mono (Nat.zero_le k); omega) (by omega) (by omega)
      (by have := hS.SS_mono (Nat.zero_le k); omega)]
    rw [List.perm_iff_count]; intro w
    simp only [List.append_assoc, List.count_append]
    omega

/-- **L11 (II)** (첨자 0, 셈): `C(v_{r-2}, v_{r-1}]` 에서 `u₀` 와 호로 이어진 마지막 점이
`L_{r-2}` 의 엄밀한 내부 점일 수는 없다. -/
lemma L11_II (hr : 3 ≤ r) {t : ℕ} (ht1 : SS c s r (r - 2) + 1 < t)
    (ht2 : t + 1 < SS c s r (r - 1)) (harc : Arc G f H (uu c f s r 0) (f t))
    (hlast : ∀ t', t < t' → t' ≤ SS c s r (r - 1) → ¬ Arc G f H (uu c f s r 0) (f t')) :
    False := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have em : SS c s r (r - 2 + 1) = SS c s r (r - 1) := by rw [show r - 2 + 1 = r - 1 by omega]
  have en : SS c s r (r - 1 + 1) = SS c s r r := by rw [show r - 1 + 1 = r by omega]
  have gm := hS.SS_succ (r - 2); rw [em] at gm
  have gn := hS.SS_succ (r - 1); rw [en] at gn
  have uuc : ∀ j, f (SS c s r j + c + 1) = uu c f s r j := by
    intro j; unfold uu; rw [show SS c s r j + c + 1 = SS c s r j + 1 + c by omega, hD.per]
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  have monoj : ∀ j, j ≤ r - 2 → SS c s r j ≤ SS c s r (r - 2) := fun j hj => by
    have := hS.SS_mono hj; omega
  -- (1) 한 걸음: 앞 점이 x 이거나 u_{r-1} 과 이웃이면, 다음 점의 U-이웃은 u_{r-1} 뿐
  have uniq : ∀ a0, t ≤ a0 → a0 + 1 ≤ SS c s r (r - 1) - 1 →
      (a0 = t ∨ G.Adj (f a0) (uu c f s r (r - 1))) →
      ∀ j < r, G.Adj (f (a0 + 1)) (uu c f s r j) → j = r - 1 := by
    intro a0 h1 h2 hcase j hj hadj
    by_contra hjn
    have hjm : j ≤ r - 2 := by omega
    have := monoj j hjm
    rcases hcase with rfl | hprev
    · by_cases hj0 : j = 0
      · subst hj0
        exact hlast (a0 + 1) (by omega) (by omega) (Arc.of_adj hadj.symm)
      · have hj1 := hS.SS_lt (show 0 < j by omega)
        refine L2_UU hD hC (a := a0) (p := SS c s r r) (q := SS c s r j + c) (by omega) (by omega)
          (by omega) (hS.att_SS hD r) (attc j) ?_ ?_
        · rw [hSr, show SS c s r 0 + c + 1 = SS c s r 0 + 1 + c by omega, hD.per]; exact harc
        · rw [uuc]; exact Arc.of_adj hadj.symm
    · have hjr := hS.SS_lt (show r - 1 < j + r by omega)
      rw [hS.SS_add_r] at hjr
      refine L2_UU hD hC (a := a0) (p := SS c s r (r - 1)) (q := SS c s r j + c) (by omega)
        (by omega) (by omega) (hS.att_SS hD _) (attc j) (Arc.of_adj hprev.symm) ?_
      rw [uuc]; exact Arc.of_adj hadj.symm
  have adjn : ∀ a0, t ≤ a0 → a0 + 1 ≤ SS c s r (r - 1) - 1 →
      (a0 = t ∨ G.Adj (f a0) (uu c f s r (r - 1))) → G.Adj (f (a0 + 1)) (uu c f s r (r - 1)) := by
    intro a0 h1 h2 hcase
    by_contra hna
    refine cnt_U hS hD hC hα ⟨z0, hz0⟩ (x := f (a0 + 1)) ⟨_, rfl⟩
      (fun z hz hadj => hS.free hD (i := r - 2) (t := a0 + 1) (by omega) (by rw [em]; omega)
        ⟨z, hz, hadj⟩) ?_
    intro j hj
    refine ⟨fun e => ?_, fun hadj => hna (by
      have := uniq a0 h1 h2 hcase j hj hadj; subst this; exact hadj)⟩
    have := hS.SS_succ j
    have := seg_unique hS hD (m := r - 2) (n := j) (t := a0 + 1) (t' := SS c s r j + 1)
      (by omega) (by rw [em]; omega) (by omega) (by omega) e
    omega
  have chain : ∀ k, t + 1 + k ≤ SS c s r (r - 1) - 1 →
      G.Adj (f (t + 1 + k)) (uu c f s r (r - 1)) := by
    intro k
    induction k with
    | zero => intro h; exact adjn t le_rfl (by omega) (Or.inl rfl)
    | succ k ih =>
      intro h
      have := ih (by omega)
      rw [show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega]
      exact adjn (t + 1 + k) (by omega) (by omega) (Or.inr this)
  have hwpos : ww c f s r (r - 2) = f (SS c s r (r - 1) - 1) := by unfold ww; rw [em]
  have hwU : ∀ j < r, G.Adj (ww c f s r (r - 2)) (uu c f s r j) → j = r - 1 := by
    intro j hj hadj
    rw [hwpos] at hadj
    refine uniq (SS c s r (r - 1) - 2) (by omega) (by omega) ?_ j hj
      (by rwa [show SS c s r (r - 1) - 2 + 1 = SS c s r (r - 1) - 1 by omega])
    by_cases he : SS c s r (r - 1) - 2 = t
    · exact Or.inl he
    · right
      have := chain (SS c s r (r - 1) - 2 - t - 1) (by omega)
      rwa [show t + 1 + (SS c s r (r - 1) - 2 - t - 1) = SS c s r (r - 1) - 2 by omega] at this
  have hwn : G.Adj (ww c f s r (r - 2)) (uu c f s r (r - 1)) := by
    have := chain (SS c s r (r - 1) - 1 - t - 1) (by omega)
    rw [show t + 1 + (SS c s r (r - 1) - 1 - t - 1) = SS c s r (r - 1) - 1 by omega] at this
    rw [hwpos]; exact this
  -- q: L_{r-1} 에서 w_{r-2} 와 이웃하지 않는 첫 점
  have hex : ∃ k, SS c s r (r - 1) + 1 + k ≤ SS c s r r - 1 ∧
      ¬ G.Adj (ww c f s r (r - 2)) (f (SS c s r (r - 1) + 1 + k)) := by
    refine ⟨SS c s r r - 1 - (SS c s r (r - 1) + 1), by omega, ?_⟩
    rw [show SS c s r (r - 1) + 1 + (SS c s r r - 1 - (SS c s r (r - 1) + 1)) = SS c s r r - 1 by
      omega]
    intro hadj
    have hww : ww c f s r (r - 1) = f (SS c s r r - 1) := by unfold ww; rw [en]
    rw [← hww] at hadj
    exact ww_ww hS hD hC (m := r - 2) (n := r - 1) (by omega) (by omega) (Arc.of_adj hadj)
  set k0 := Nat.find hex with hk0
  obtain ⟨hk0a, hk0b⟩ := Nat.find_spec hex
  rw [← hk0] at hk0a hk0b
  have hk0pos : k0 ≠ 0 := by
    intro e; rw [e] at hk0b; exact hk0b hwn
  set q := SS c s r (r - 1) + 1 + k0 with hq
  have prevq : G.Adj (ww c f s r (r - 2)) (f (q - 1)) := by
    have := Nat.find_min hex (m := k0 - 1) (by omega)
    push Not at this
    have h' := this (by omega)
    rwa [show SS c s r (r - 1) + 1 + (k0 - 1) = q - 1 by omega] at h'
  have hqU : ∀ j < r, j ≠ r - 1 → ¬ G.Adj (f q) (uu c f s r j) := by
    intro j hj hjn hadj
    have := monoj j (by omega)
    have hj2 := hS.SS_lt (show j < r - 1 by omega)
    have h0j := hS.SS_mono (Nat.zero_le j)
    refine L2_WU hD hC (a := q - 1) (p := SS c s r j + c) (q := SS c s r (r - 1) + c) (by omega)
      (by omega) (by omega) (attc j) (attc (r - 1)) ?_ ?_
    · rw [show SS c s r (r - 1) + c - 1 = SS c s r (r - 1) - 1 + c by omega, hD.per, ← hwpos]
      exact Arc.of_adj prevq
    · rw [uuc, show q - 1 + 1 = q by omega]; exact Arc.of_adj hadj.symm
  -- 독립집합 {q, w_{r-2}} ∪ (U − {u_{r-1}}) ∪ {h}
  have hinj : Set.InjOn (fun j => uu c f s r j) (Finset.range r : Set ℕ) := by
    have := Uall_card hS hD hC
    exact Finset.card_image_iff.mp (by rw [this, Finset.card_range])
  set Ui := ((Finset.range r).erase (r - 1)).image (fun j => uu c f s r j) with hUi
  have hUicard : Ui.card = r - 1 := by
    rw [hUi, Finset.card_image_of_injOn (hinj.mono (by simp)), Finset.card_erase_of_mem
      (by simp; omega), Finset.card_range]
  have memUi : ∀ y ∈ Ui, ∃ j < r, j ≠ r - 1 ∧ y = uu c f s r j := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_erase, Finset.mem_range] at hj
    exact ⟨j, hj.2, hj.1, rfl⟩
  have hwq : ww c f s r (r - 2) ≠ f q := by
    intro e; rw [hwpos] at e
    have := seg_unique hS hD (m := r - 2) (n := r - 1) (t := SS c s r (r - 1) - 1) (t' := q)
      (by omega) (by rw [em]; omega) (by omega) (by rw [en]; omega) e
    rw [Nat.mod_eq_of_lt (show r - 2 < r by omega), Nat.mod_eq_of_lt (show r - 1 < r by omega)]
      at this
    omega
  have hqnot : f q ∉ insert (ww c f s r (r - 2)) Ui := by
    rw [Finset.mem_insert]
    rintro (e | hU)
    · exact hwq e.symm
    · obtain ⟨j, hj, -, e⟩ := memUi _ hU
      have := hS.SS_succ j
      have := seg_unique hS hD (m := r - 1) (n := j) (t := q) (t' := SS c s r j + 1)
        (by omega) (by rw [en]; omega) (by omega) (by omega) e
      omega
  have hwnot : ww c f s r (r - 2) ∉ Ui := by
    intro hU
    obtain ⟨j, hj, -, e⟩ := memUi _ hU
    rw [hwpos] at e
    have := hS.SS_succ j
    have := seg_unique hS hD (m := r - 2) (n := j) (t := SS c s r (r - 1) - 1)
      (t' := SS c s r j + 1) (by omega) (by rw [em]; omega) (by omega) (by omega) e
    omega
  have := count_core hα hC hz0 (insert (f q) (insert (ww c f s r (r - 2)) Ui)) ?_ ?_ ?_
  · rw [Finset.card_insert_of_notMem hqnot, Finset.card_insert_of_notMem hwnot, hUicard] at this
    omega
  · intro y hy
    rw [Finset.mem_insert, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨j, -, -, rfl⟩ := memUi _ hy; exact ⟨_, rfl⟩
  · intro y hy y' hy'
    rw [Finset.mem_insert, Finset.mem_insert] at hy hy'
    have ww_u : ∀ j < r, j ≠ r - 1 → ¬ G.Adj (ww c f s r (r - 2)) (uu c f s r j) :=
      fun j hj hjn h => hjn (hwU j hj h)
    rcases hy with rfl | rfl | hy <;> rcases hy' with rfl | rfl | hy'
    · exact G.loopless.irrefl _
    · exact fun h => (by rw [hq] at hk0b; exact hk0b h.symm)
    · obtain ⟨j, hj, hjn, rfl⟩ := memUi _ hy'; exact hqU j hj hjn
    · exact fun h => (by rw [hq] at hk0b; exact hk0b h)
    · exact G.loopless.irrefl _
    · obtain ⟨j, hj, hjn, rfl⟩ := memUi _ hy'; exact ww_u j hj hjn
    · obtain ⟨j, hj, hjn, rfl⟩ := memUi _ hy; exact fun h => hqU j hj hjn h.symm
    · obtain ⟨j, hj, hjn, rfl⟩ := memUi _ hy; exact fun h => ww_u j hj hjn h.symm
    · obtain ⟨j, hj, -, rfl⟩ := memUi _ hy
      obtain ⟨j', hj', -, rfl⟩ := memUi _ hy'
      by_cases e : j = j'
      · subst e; exact G.loopless.irrefl _
      · intro hadj
        exact uu_uu' hS hD hC (by rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'])
          (Arc.of_adj hadj)
  · intro y hy
    rw [Finset.mem_insert, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | hy
    · exact fun h => hS.free hD (i := r - 1) (t := q) (by omega) (by rw [en]; omega) ⟨z0, hz0, h⟩
    · exact ww_not_adjH hS hD hz0
    · obtain ⟨j, -, -, rfl⟩ := memUi _ hy; exact uu_not_adjH hS hD hz0

/-- **L11** 첨자 0 판. -/
lemma L11z (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r)
    (h : ∃ t, SS c s r (r - 2) < t ∧ t ≤ SS c s r (r - 1) ∧ Arc G f H (uu c f s r 0) (f t)) :
    Arc G f H (uu c f s r 0) (ww c f s r (r - 2)) := by
  classical
  obtain ⟨t0, h1, h2, h3⟩ := h
  have em : SS c s r (r - 2 + 1) = SS c s r (r - 1) := by rw [show r - 2 + 1 = r - 1 by omega]
  have gm := hS.SS_succ (r - 2); rw [em] at gm
  let P : ℕ → Prop := fun t => SS c s r (r - 2) < t ∧ Arc G f H (uu c f s r 0) (f t)
  set tm := Nat.findGreatest P (SS c s r (r - 1)) with htm
  have hP : P tm := Nat.findGreatest_spec (P := P) (m := t0) h2 ⟨h1, h3⟩
  have hle : tm ≤ SS c s r (r - 1) := Nat.findGreatest_le _
  have hlast : ∀ t', tm < t' → t' ≤ SS c s r (r - 1) → ¬ Arc G f H (uu c f s r 0) (f t') := by
    intro t' a1 a2 a3
    have := Nat.le_findGreatest (P := P) a2 ⟨by have := hP.1; omega, a3⟩
    rw [← htm] at this; omega
  obtain ⟨hP1, hP2⟩ := hP
  by_cases hv : tm = SS c s r (r - 1)
  · exact (L11_I hD hC hS hα hT hK hr (by rw [hv] at hP2; exact hP2)).elim
  by_cases hw : tm = SS c s r (r - 1) - 1
  · unfold ww; rw [em, ← hw]; exact hP2
  by_cases hu : tm = SS c s r (r - 2) + 1
  · exfalso
    rw [hu] at hP2
    exact uu_uu' hS hD hC (m := 0) (n := r - 2)
      (by rw [Nat.zero_mod, Nat.mod_eq_of_lt (show r - 2 < r by omega)]; omega) hP2
  exact (L11_II hD hC hS hα hr (t := tm) (by omega) (by omega) hP2 hlast).elim

/-- **L11.** -/
lemma L11 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) {a : ℕ}
    (h : ∃ t, SS c s r (a + r - 2) < t ∧ t ≤ SS c s r (a + r - 1) ∧
      Arc G f H (uu c f s r a) (f t)) :
    Arc G f H (uu c f s r a) (ww c f s r (a + r - 2)) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have m1 := hS.SS_mono (show a ≤ a + r - 2 by omega)
  have := L11z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hT hK hr
    ⟨t - SS c s r a, by rw [hS.SS_rot, show a + (r - 2) = a + r - 2 by omega]; omega,
      by rw [hS.SS_rot, show a + (r - 1) = a + r - 1 by omega]; omega, by
      rw [uu_rot hS a 0, Nat.add_zero, Arc.rot_iff hD]
      simp only [rotf]; rw [Nat.sub_add_cancel (by omega)]; exact h3⟩
  rw [uu_rot hS a 0, ww_rot hS a (r - 2), Nat.add_zero, Arc.rot_iff hD,
    show a + (r - 2) = a + r - 2 by omega] at this
  exact this

/-- **L11′** 첨자 0 판 (L11 을 뒤집은 순환에 적용). -/
lemma L11'z (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r)
    (h : ∃ t, SS c s r 2 ≤ t ∧ t < SS c s r 3 ∧ Arc G f H (ww c f s r 0) (f t)) :
    Arc G f H (ww c f s r 0) (uu c f s r 2) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have hS' := hS.revf hD
  have a1 := revs_facts hS hD (show r - 2 ≤ r by omega)
  rw [show 1 + r - (r - 2) = 3 by omega] at a1
  have ew : ww c f s r r = ww c f s r 0 := by
    have := ww_add_r hS hD 0; rwa [Nat.zero_add] at this
  have := L11 (Cy.revf hD (SS c s r 1)) (Comp.revf hD hC (SS c s r 1)) hS' hα hT hK hr (a := 0)
    ⟨SS c s r 1 + c - t, ?_, ?_, ?_⟩
  · rw [show 0 + r - 2 = r - 2 by omega, uu_revf hS hD (by omega), ww_revf hS hD (by omega),
      Nat.sub_zero, ew, show r - (r - 2) = 2 by omega, Arc.revf_iff hD] at this
    exact this
  · rw [show 0 + r - 2 = r - 2 by omega, SS_revs hS hD (by omega)]
    unfold revs; rw [show 1 + r - (r - 2) = 3 by omega]; omega
  · rw [show 0 + r - 1 = r - 1 by omega, SS_revs hS hD (by omega)]
    unfold revs; rw [show 1 + r - (r - 1) = 2 by omega]; omega
  · rw [uu_revf hS hD (by omega), Nat.sub_zero, ew, revf_eq hD _ _ 1 (by omega),
      Arc.revf_iff hD, show SS c s r 1 + c * 1 - (SS c s r 1 + c - t) = t by omega]
    exact h3

/-- **L11′.** -/
lemma L11' (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) {a : ℕ}
    (h : ∃ t, SS c s r (a + 2) ≤ t ∧ t < SS c s r (a + 3) ∧
      Arc G f H (ww c f s r a) (f t)) :
    Arc G f H (ww c f s r a) (uu c f s r (a + 2)) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have m1 := hS.SS_mono (show a ≤ a + 2 by omega)
  have := L11'z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hT hK hr
    ⟨t - SS c s r a, by rw [hS.SS_rot]; omega, by rw [hS.SS_rot]; omega, by
      rw [ww_rot hS a 0, Nat.add_zero, Arc.rot_iff hD]
      simp only [rotf]; rw [Nat.sub_add_cancel (by omega)]; exact h3⟩
  rw [ww_rot hS a 0, uu_rot hS a 2, Nat.add_zero, Arc.rot_iff hD] at this
  exact this

/-- 이웃한 두 순환 점에서 나가는 두 호는 내부를 공유하지 않는다. -/
lemma arc_disj_consec {a : ℕ} {X Y : V} {A1 A2 : List V} (h1 : ArcL G f H (f a) X A1)
    (h2 : ArcL G f H (f (a + 1)) Y A2) : ∀ z ∈ A1, z ∉ A2 := by
  intro z hz hz'
  obtain ⟨E, hE, hne⟩ := arc_meet h1 h2 ⟨z, hz, hz'⟩
  exact arc_consec hD hE hne

/-- **L10 (12)** (첨자 0): `u₀` 가 `C(v_j, v_{j+1}]` 의 이웃한 두 점 `f t`, `f (t+1)` 과 호로
이어지면 `p₀` 에서 다른 `u_i` 로 가는 호는 없다. -/
lemma L10_12z {j t i : ℕ} (hj : 1 ≤ j) (hjr : j < r) (ht : SS c s r j < t)
    (ht' : t + 1 ≤ SS c s r (j + 1)) (h1 : Arc G f H (uu c f s r 0) (f t))
    (h2 : Arc G f H (uu c f s r 0) (f (t + 1))) (hi : 1 ≤ i) (hir : i < r)
    (h3 : Arc G f H (pp c f s r 0) (uu c f s r i)) : False := by
  classical
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  have gj := hS.SS_succ j
  have m1j := hS.SS_lt (show 0 < j by omega)
  have mjr := hS.SS_mono (show j + 1 ≤ r by omega); rw [hSr] at mjr
  have m0i := hS.SS_lt (show 0 < i by omega)
  have mir := hS.SS_lt hir; rw [hSr] at mir
  obtain ⟨Bx, hBx⟩ := h1
  obtain ⟨Bx', hBx'⟩ := h2
  obtain ⟨B', hB'⟩ := h3
  have d1 : ∀ z ∈ Bx.reverse, z ∉ Bx' := fun z hz hz' =>
    arc_disj_consec hD hC hS hα hBx.symm hBx'.symm z hz (List.mem_reverse.mpr hz')
  have d2 : ∀ z ∈ Bx.reverse, z ∉ B' := fun z hz =>
    arc_disj_consec hD hC hS hα (a := SS c s r 0 + 1) hBx hB' z (List.mem_reverse.mp hz)
  have d3 : ∀ z ∈ Bx', z ∉ B' := arc_disj_consec hD hC hS hα (a := SS c s r 0 + 1) hBx' hB'
  obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx.reverse) (X := []) (A := Bx') (B := B') (f := f) hC
    (List.nodup_reverse.mpr hBx.1) List.nodup_nil hBx'.1 hB'.1
    (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) (by simp) hBx'.2.1 hB'.2.1 d1 d2 d3
  clear hOn hOo
  have p0 : PathL G (up f (SS c s r 0 + 1) 1) (uu c f s r 0) (uu c f s r 0) :=
    PathL.ofUp hD le_rfl (by omega)
  rcases Nat.lt_or_ge j i with hji | hij
  · -- p₀ … x B u₀ B x' … v_i W v₀ C⁻ u_i B' p₀
    have mji := hS.SS_mono (show j + 1 ≤ i by omega)
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att_SS hD i) (attc 0)
    obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx.reverse) (X := X) (A := Bx') (B := B') (f := f) hC
      (List.nodup_reverse.mpr hBx.1) hXn hBx'.1 hB'.1
      (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) hXH hBx'.2.1 hB'.2.1 d1 d2 d3
    have p1 : PathL G (up f (SS c s r 0 + 2) (t - SS c s r 0 - 1)) (pp c f s r 0) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have p3 : PathL G (up f (t + 1) (SS c s r i - t)) (f (t + 1)) (f (SS c s r i)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p4 : PathL G (dn f (SS c s r i + 1) (SS c s r 0 + c - SS c s r i))
        (f (SS c s r 0 + c)) (uu c f s r i) := PathL.ofDn hD (by omega) (by omega)
    have hcl := (p1.arc hBx.symm (p0.arc hBx' (p3.app (hX.app p4 hXL) hX0))).close_arc hB'
    refine finish hD (O := Bx.reverse ++ (X ++ (Bx' ++ B'))) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 2) (t - SS c s r 0 - 1) ++
        (List.range' (SS c s r 0 + 1) 1 ++ (List.range' (t + 1) (SS c s r i - t) ++
          List.range' (SS c s r i + 1) (SS c s r 0 + c - SS c s r i)))) ?_ hcl hOn hOo ?_
      (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := SS c s r 0 + 2) (b3 := t + 1)
        (b4 := SS c s r i + 1) (n1 := 1) (n2 := t - SS c s r 0 - 1) (n3 := SS c s r i - t)
        (n4 := SS c s r 0 + c - SS c s r i) (by omega) (by omega) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega
  · -- u_i … x B u₀ B x' … v₀ W v_i C⁻ p₀ B' u_i
    have mij := hS.SS_mono hij
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (attc 0) (hS.att_SS hD i)
    obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx.reverse) (X := X) (A := Bx') (B := B') (f := f) hC
      (List.nodup_reverse.mpr hBx.1) hXn hBx'.1 hB'.1
      (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) hXH hBx'.2.1 hB'.2.1 d1 d2 d3
    have p1 : PathL G (up f (SS c s r i + 1) (t - SS c s r i)) (uu c f s r i) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have p3 : PathL G (up f (t + 1) (SS c s r 0 + c - t)) (f (t + 1)) (f (SS c s r 0 + c)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p4 : PathL G (dn f (SS c s r 0 + 2) (SS c s r i - SS c s r 0 - 1))
        (f (SS c s r i)) (pp c f s r 0) := PathL.ofDn hD (by omega) (by omega)
    have hcl := (p1.arc hBx.symm (p0.arc hBx' (p3.app (hX.app p4 hXL) hX0))).close_arc hB'.symm
    refine finish hD (O := Bx.reverse ++ (X ++ (Bx' ++ B'))) (SS c s r 0 + 1)
      (I := List.range' (SS c s r i + 1) (t - SS c s r i) ++
        (List.range' (SS c s r 0 + 1) 1 ++ (List.range' (t + 1) (SS c s r 0 + c - t) ++
          List.range' (SS c s r 0 + 2) (SS c s r i - SS c s r 0 - 1)))) ?_ hcl hOn hOo ?_
      (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := SS c s r 0 + 2)
        (b3 := SS c s r i + 1) (b4 := t + 1) (n1 := 1) (n2 := SS c s r i - SS c s r 0 - 1)
        (n3 := t - SS c s r i) (n4 := SS c s r 0 + c - t) (by omega) (by omega) (by omega)
        (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega

/-- **L12 (a)** 첨자 0 판: `n(L₀) ≤ 2` 이고 `u₀` 가 `C(v_j, v_{j+1}]` 의 이웃한 두 점과 호로
이어지면 모순 (L9 의 `w₀` 호, `y⁺ ~ u_l`, 경로 `P` + `W[v₀,H,v_l]`). -/
lemma L12a0 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (hl : len c s r 0 ≤ 2) {j t : ℕ}
    (hj : 1 ≤ j) (hjr : j < r) (ht : SS c s r j < t) (ht' : t + 1 ≤ SS c s r (j + 1))
    (h1 : Arc G f H (uu c f s r 0) (f t)) (h2 : Arc G f H (uu c f s r 0) (f (t + 1))) :
    False := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have e01 : SS c s r (0 + 1) = SS c s r 1 := rfl
  have uuc : ∀ j, f (SS c s r j + c + 1) = uu c f s r j := by
    intro j; unfold uu; rw [show SS c s r j + c + 1 = SS c s r j + 1 + c by omega, hD.per]
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  have gj := hS.SS_succ j
  have g0 := hS.SS_succ 0; rw [e01] at g0
  have m1j := hS.SS_mono hj
  have mjr := hS.SS_mono (show j + 1 ≤ r by omega); rw [hSr] at mjr
  unfold len at hl; rw [e01] at hl
  -- u₀ ≠ w₀, 따라서 SS 1 = SS 0 + 3
  have h3 : SS c s r 1 = SS c s r 0 + 3 := by
    by_contra hne
    have e : SS c s r 1 = SS c s r 0 + 2 := by omega
    refine L2_UW hD hC (a := t) (p := SS c s r 0 + c) (q := SS c s r 1 + c) (by omega)
      (by omega) (by omega) (attc 0) (attc 1) ?_ ?_
    · rw [uuc]; exact h1
    · rw [show SS c s r 1 + c - 1 = SS c s r 0 + 1 + c by omega, hD.per]; exact h2
  have hw0 : ww c f s r 0 = f (SS c s r 0 + 2) := by
    unfold ww; rw [e01, show SS c s r 1 - 1 = SS c s r 0 + 2 by omega]
  -- L9: w₀ 에서 L_k 로 가는 호
  obtain ⟨k, hk1, hkr, m, hm1, hm2, harc⟩ := L9w hD hC hS hα hT hK hr 0
  simp only [Nat.zero_add] at hm1 hm2
  have gk := hS.SS_succ k
  have m1k := hS.SS_mono hk1
  have mkr := hS.SS_mono (show k + 1 ≤ r by omega); rw [hSr] at mkr
  -- y ≠ u_k (L10 (12)), y ≠ w_k (L1), y ≠ x (L2)
  have hmu : m ≠ SS c s r k + 1 := by
    intro e
    refine L10_12z hD hC hS hα hj hjr ht ht' h1 h2 hk1 hkr ?_
    have : pp c f s r 0 = ww c f s r 0 := by rw [hw0]; rfl
    rw [this]; rw [e] at harc; exact harc
  have hmw : m ≠ SS c s r (k + 1) - 1 := by
    intro e
    rw [e] at harc
    exact ww_ww' hS hD hC (m := 0) (n := k)
      (by rw [Nat.zero_mod, Nat.mod_eq_of_lt hkr]; omega) harc
  have hmx : m ≠ t := by
    intro e
    refine L2_WU hD hC (a := t) (p := SS c s r 0 + c) (q := SS c s r 1 + c) (by omega)
      (by omega) (by omega) (attc 0) (attc 1) ?_ ?_
    · rw [show SS c s r 1 + c - 1 = SS c s r 1 - 1 + c by omega, hD.per, ← e]; exact harc
    · rw [uuc]; exact h2
  -- y⁺ ~ u_l, 1 ≤ l ≤ k
  have hex : ∃ l < r, G.Adj (f (m + 1)) (uu c f s r l) := by
    by_contra hno; push Not at hno
    refine cnt_U hS hD hC hα ⟨z0, hz0⟩ (x := f (m + 1)) ⟨_, rfl⟩
      (fun z hz hadj => hS.free hD (i := k) (t := m + 1) (by omega) (by omega) ⟨z, hz, hadj⟩) ?_
    intro l hl
    refine ⟨fun e => ?_, hno l hl⟩
    have := hS.SS_succ l
    have := seg_unique hS hD (m := k) (n := l) (t := m + 1) (t' := SS c s r l + 1)
      (by omega) (by omega) (by omega) (by omega) e
    omega
  obtain ⟨l, hlr, hadjl⟩ := hex
  have hl1 : 1 ≤ l ∧ l ≤ k := by
    by_contra hc
    have hlk : l = 0 ∨ k < l := by omega
    have hp : m + 1 ≤ (if l = 0 then SS c s r 0 + c else SS c s r l) ∧
        (if l = 0 then SS c s r 0 + c else SS c s r l) + 2 ≤ SS c s r 1 + c := by
      rcases hlk with rfl | hkl
      · simp only [if_true]; omega
      · have := hS.SS_mono (show k + 1 ≤ l by omega)
        have := hS.SS_lt hlr; rw [hSr] at this
        simp only [show l ≠ 0 by omega, if_false]; omega
    refine L2_WU hD hC (a := m) (p := if l = 0 then SS c s r 0 + c else SS c s r l)
      (q := SS c s r 1 + c) hp.1 hp.2 (by omega) ?_ (attc 1) ?_ ?_
    · split_ifs
      · exact attc 0
      · exact hS.att_SS hD l
    · rw [show SS c s r 1 + c - 1 = SS c s r 0 + 2 + c by omega, hD.per, ← hw0]; exact harc
    · rcases hlk with rfl | hkl
      · simp only [if_true]; rw [uuc]; exact Arc.of_adj hadjl.symm
      · simp only [show l ≠ 0 by omega, if_false]; exact Arc.of_adj hadjl.symm
  obtain ⟨hl1, hlk⟩ := hl1
  have m1l := hS.SS_lt (show 0 < l by omega)
  have mlk := hS.SS_mono hlk
  have hts : t ≠ SS c s r l := by
    intro e
    rcases Nat.lt_or_ge j l with h | h
    · have := hS.SS_mono (show j + 1 ≤ l by omega); omega
    · have := hS.SS_mono h; omega
  -- 호 목록
  obtain ⟨Bx, hBx⟩ := h1
  obtain ⟨Bx', hBx'⟩ := h2
  obtain ⟨B2, hB2⟩ := harc
  rw [hw0] at hB2
  have d1 : ∀ z ∈ Bx', z ∉ Bx.reverse := fun z hz hz' =>
    arc_disj_consec hD hC hS hα hBx.symm hBx'.symm z hz' (List.mem_reverse.mpr hz)
  have d2 : ∀ z ∈ Bx', z ∉ B2 := arc_disj_consec hD hC hS hα (a := SS c s r 0 + 1) hBx' hB2
  have d2' : ∀ z ∈ Bx', z ∉ B2.reverse := fun z hz hz' => d2 z hz (List.mem_reverse.mp hz')
  have d3 : ∀ z ∈ B2, z ∉ Bx.reverse := fun z hz hz' =>
    arc_disj_consec hD hC hS hα (a := SS c s r 0 + 1) hBx hB2 z (List.mem_reverse.mp hz') hz
  have d3' : ∀ z ∈ B2.reverse, z ∉ Bx.reverse := fun z hz => d3 z (List.mem_reverse.mp hz)
  have p0 : PathL G (up f (SS c s r 0 + 1) 1) (uu c f s r 0) (uu c f s r 0) :=
    PathL.ofUp hD le_rfl (by omega)
  rcases Nat.lt_or_ge m t with hC3 | hmt
  · -- (C3) x ∈ (y, v₀]: x' … v₀ W v_l C⁻ w₀ B'' y C⁻ u_l y⁺ … x
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (attc 0) (hS.att_SS hD l)
    obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx') (X := X) (A := B2) (B := Bx.reverse) (f := f) hC
      hBx'.1 hXn hB2.1 (List.nodup_reverse.mpr hBx.1) hBx'.2.1 hXH hB2.2.1
      (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) d2 d1 d3
    have p1 : PathL G (up f (t + 1) (SS c s r 0 + c - t)) (f (t + 1)) (f (SS c s r 0 + c)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p2 : PathL G (dn f (SS c s r 0 + 2) (SS c s r l - SS c s r 0 - 1)) (f (SS c s r l))
        (f (SS c s r 0 + 2)) := PathL.ofDn hD (by omega) (by omega)
    have p3 : PathL G (dn f (SS c s r l + 1) (m - SS c s r l)) (f m) (uu c f s r l) :=
      PathL.ofDn hD (by omega) (by omega)
    have p4 : PathL G (up f (m + 1) (t - m)) (f (m + 1)) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have hcl := (p0.arc hBx' (p1.app (hX.app (p2.arc hB2 (p3.app p4 hadjl.symm)) hXL)
      hX0)).close_arc hBx
    refine finish hD (O := Bx' ++ (X ++ (B2 ++ Bx.reverse))) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 1) 1 ++ (List.range' (t + 1) (SS c s r 0 + c - t) ++
        (List.range' (SS c s r 0 + 2) (SS c s r l - SS c s r 0 - 1) ++
        (List.range' (SS c s r l + 1) (m - SS c s r l) ++ List.range' (m + 1) (t - m)))))
      ?_ hcl hOn hOo ?_ (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := SS c s r 0 + 2)
        (b3 := SS c s r l + 1) (b4 := m + 1) (n1 := 1) (n2 := SS c s r l - SS c s r 0 - 1)
        (n3 := m - SS c s r l) (n4 := SS c s r 0 + c - m) (by omega) (by omega) (by omega)
        (by omega), rsplit (a := m + 1) (n := SS c s r 0 + c - m) (m := SS c s r 0 + c - t)
        (b := t + 1) (t - m) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega
  rcases Nat.lt_or_ge (SS c s r l) t with hC2 | hC1
  · -- (C2) x ∈ (u_l, y): x' … y B''⁻ w₀ … v_l W v₀ C⁻ y⁺ u_l … x
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att_SS hD l) (attc 0)
    obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx') (X := X) (A := B2.reverse) (B := Bx.reverse) (f := f)
      hC hBx'.1 hXn (List.nodup_reverse.mpr hB2.1) (List.nodup_reverse.mpr hBx.1) hBx'.2.1 hXH
      (fun z hz => hB2.2.1 z (List.mem_reverse.mp hz))
      (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) d2' d1 d3'
    have p1 : PathL G (up f (t + 1) (m - t)) (f (t + 1)) (f m) :=
      PathL.ofUp hD (by omega) (by omega)
    have p2 : PathL G (up f (SS c s r 0 + 2) (SS c s r l - SS c s r 0 - 1))
        (f (SS c s r 0 + 2)) (f (SS c s r l)) := PathL.ofUp hD (by omega) (by omega)
    have p3 : PathL G (dn f (m + 1) (SS c s r 0 + c - m)) (f (SS c s r 0 + c)) (f (m + 1)) :=
      PathL.ofDn hD (by omega) (by omega)
    have p4 : PathL G (up f (SS c s r l + 1) (t - SS c s r l)) (uu c f s r l) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have hcl := (p0.arc hBx' (p1.arc hB2.symm (p2.app (hX.app (p3.app p4 hadjl) hXL)
      hX0))).close_arc hBx
    refine finish hD (O := Bx' ++ (X ++ (B2.reverse ++ Bx.reverse))) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 1) 1 ++ (List.range' (t + 1) (m - t) ++
        (List.range' (SS c s r 0 + 2) (SS c s r l - SS c s r 0 - 1) ++
        (List.range' (m + 1) (SS c s r 0 + c - m) ++
          List.range' (SS c s r l + 1) (t - SS c s r l)))))
      ?_ hcl hOn hOo ?_ (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := SS c s r 0 + 2)
        (b3 := SS c s r l + 1) (b4 := m + 1) (n1 := 1) (n2 := SS c s r l - SS c s r 0 - 1)
        (n3 := m - SS c s r l) (n4 := SS c s r 0 + c - m) (by omega) (by omega) (by omega)
        (by omega), rsplit (a := SS c s r l + 1) (n := m - SS c s r l) (m := m - t)
        (b := t + 1) (t - SS c s r l) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega
  · -- (C1) x ∈ [w₀, v_l): x' … v_l W v₀ C⁻ y⁺ u_l … y B''⁻ w₀ … x
    have hC1' : t + 1 ≤ SS c s r l := by omega
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ := hpath hC (hS.att_SS hD l) (attc 0)
    obtain ⟨hOn, hOo⟩ := O_ok4 (Q := Bx') (X := X) (A := B2.reverse) (B := Bx.reverse) (f := f)
      hC hBx'.1 hXn (List.nodup_reverse.mpr hB2.1) (List.nodup_reverse.mpr hBx.1) hBx'.2.1 hXH
      (fun z hz => hB2.2.1 z (List.mem_reverse.mp hz))
      (fun z hz => hBx.2.1 z (List.mem_reverse.mp hz)) d2' d1 d3'
    have p1 : PathL G (up f (t + 1) (SS c s r l - t)) (f (t + 1)) (f (SS c s r l)) :=
      PathL.ofUp hD (by omega) (by omega)
    have p2 : PathL G (dn f (m + 1) (SS c s r 0 + c - m)) (f (SS c s r 0 + c)) (f (m + 1)) :=
      PathL.ofDn hD (by omega) (by omega)
    have p3 : PathL G (up f (SS c s r l + 1) (m - SS c s r l)) (uu c f s r l) (f m) :=
      PathL.ofUp hD (by omega) (by omega)
    have p4 : PathL G (up f (SS c s r 0 + 2) (t - SS c s r 0 - 1)) (f (SS c s r 0 + 2)) (f t) :=
      PathL.ofUp hD (by omega) (by omega)
    have hcl := (p0.arc hBx' (p1.app (hX.app (p2.app (p3.arc hB2.symm p4) hadjl) hXL)
      hX0)).close_arc hBx
    refine finish hD (O := Bx' ++ (X ++ (B2.reverse ++ Bx.reverse))) (SS c s r 0 + 1)
      (I := List.range' (SS c s r 0 + 1) 1 ++ (List.range' (t + 1) (SS c s r l - t) ++
        (List.range' (m + 1) (SS c s r 0 + c - m) ++
        (List.range' (SS c s r l + 1) (m - SS c s r l) ++
          List.range' (SS c s r 0 + 2) (t - SS c s r 0 - 1)))))
      ?_ hcl hOn hOo ?_ (by simp [hXne])
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.count_reverse]
      omega
    · rw [range'_cat4 (a := SS c s r 0 + 1) (n := c) (b2 := SS c s r 0 + 2)
        (b3 := SS c s r l + 1) (b4 := m + 1) (n1 := 1) (n2 := SS c s r l - SS c s r 0 - 1)
        (n3 := m - SS c s r l) (n4 := SS c s r 0 + c - m) (by omega) (by omega) (by omega)
        (by omega), rsplit (a := SS c s r 0 + 2) (n := SS c s r l - SS c s r 0 - 1)
        (m := SS c s r l - t) (b := t + 1) (t - SS c s r 0 - 1) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega

/-- **L12 (a)** (원문 L12 증명 첫 부분, 새 순환 구성): 다른 구간 `C(v_{a+j}, v_{a+j+1}]` 의 서로 다른
두 점이 모두 `u a` 와 호로 이어질 수는 없다. (원문은 `w_a = p_a` 를 쓰므로 `n(L_a) ≤ 2` 가정 추가.) -/
lemma L12a (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) {a : ℕ} (hl : len c s r a ≤ 2) {j t t' : ℕ}
    (hj : 1 ≤ j) (hjr : j < r)
    (ht : SS c s r (a + j) < t) (htt : t < t') (ht' : t' ≤ SS c s r (a + j + 1))
    (h1 : Arc G f H (uu c f s r a) (f t)) (h2 : Arc G f H (uu c f s r a) (f t')) : False := by
  have m1 := hS.SS_mono (show a ≤ a + j by omega)
  have ej : a + (j + 1) = a + j + 1 := by omega
  have hu : uu c (rotf f (SS c s r a)) (rots c s r a) r 0 = uu c f s r a := by
    rw [uu_rot hS a 0, Nat.add_zero]
  have tr : ∀ u, SS c s r a ≤ u → Arc G f H (uu c f s r a) (f u) →
      Arc G (rotf f (SS c s r a)) H (uu c (rotf f (SS c s r a)) (rots c s r a) r 0)
        (rotf f (SS c s r a) (u - SS c s r a)) := by
    intro u hu' h
    rw [hu, Arc.rot_iff hD]; simp only [rotf]; rw [Nat.sub_add_cancel hu']; exact h
  have r1 : SS c (rots c s r a) r j < t - SS c s r a := by rw [hS.SS_rot]; omega
  have r2 : ∀ u, u ≤ SS c s r (a + j + 1) →
      u - SS c s r a ≤ SS c (rots c s r a) r (j + 1) := by
    intro u hu'; rw [hS.SS_rot, ej]; omega
  by_cases e : t' = t + 1
  · subst e
    refine L12a0 (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hT hK hr
      (by rw [len_rot hS a 0, Nat.add_zero]; exact hl) hj hjr r1
      (by have := r2 _ ht'; omega) (tr t (by omega) h1) ?_
    have := tr (t + 1) (by omega) h2
    rwa [show t + 1 - SS c s r a = t - SS c s r a + 1 by omega] at this
  · exact L10_11z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hj hjr r1
      (t' := t' - SS c s r a) (by omega) (r2 _ ht') (tr t (by omega) h1) (tr t' (by omega) h2)

/-- **L10.** `u a` 가 `C(v_{a+j}, v_{a+j+1}]` 의 두 점과 호로 이어지면 두 점은 이웃하고,
`p a` 에서 다른 `u` 로 가는 호는 없다. -/
lemma L10 {a j t t' : ℕ} (hj : 1 ≤ j) (hjr : j < r)
    (ht : SS c s r (a + j) < t) (htt : t < t') (ht' : t' ≤ SS c s r (a + j + 1))
    (h1 : Arc G f H (uu c f s r a) (f t)) (h2 : Arc G f H (uu c f s r a) (f t')) :
    t' = t + 1 ∧ ∀ e, 1 ≤ e → e < r → ¬ Arc G f H (pp c f s r a) (uu c f s r (a + e)) := by
  have m1 := hS.SS_mono (show a ≤ a + j by omega)
  have ej : a + (j + 1) = a + j + 1 := by omega
  have hu : uu c (rotf f (SS c s r a)) (rots c s r a) r 0 = uu c f s r a := by
    rw [uu_rot hS a 0, Nat.add_zero]
  have tr : ∀ u, SS c s r a ≤ u → Arc G f H (uu c f s r a) (f u) →
      Arc G (rotf f (SS c s r a)) H (uu c (rotf f (SS c s r a)) (rots c s r a) r 0)
        (rotf f (SS c s r a) (u - SS c s r a)) := by
    intro u hu' h
    rw [hu, Arc.rot_iff hD]; simp only [rotf]; rw [Nat.sub_add_cancel hu']; exact h
  have r1 : SS c (rots c s r a) r j < t - SS c s r a := by rw [hS.SS_rot]; omega
  have r2 : ∀ u, u ≤ SS c s r (a + j + 1) →
      u - SS c s r a ≤ SS c (rots c s r a) r (j + 1) := by
    intro u hu'; rw [hS.SS_rot, ej]; omega
  have e11 : t' = t + 1 := by
    by_contra e
    exact L10_11z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hj hjr r1
      (t' := t' - SS c s r a) (by omega) (r2 _ ht') (tr t (by omega) h1) (tr t' (by omega) h2)
  refine ⟨e11, fun e he1 her h3 => ?_⟩
  subst e11
  refine L10_12z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a)) (hS.rot hD a) hα hj hjr r1
    (by have := r2 _ ht'; omega) (tr t (by omega) h1) ?_ he1 her ?_
  · have := tr (t + 1) (by omega) h2
    rwa [show t + 1 - SS c s r a = t - SS c s r a + 1 by omega] at this
  · rw [pp_rot hS a 0, uu_rot hS a e, Nat.add_zero, Arc.rot_iff hD]; exact h3

/-- **L12** (호 판). 원문은 "정확히 한 점과 이웃(변)" 이지만, L13 에 필요한 것은 각 구간
`C(v_{a+j}, v_{a+j+1}]` 에 `u a` 와 호로 이어진 점이 있다는 것뿐이다. 호 판은 차수 대신
분리집합 셈(`X = {u a}`)으로 증명하므로 보완 (d)(다른 성분 쪽 이웃)가 필요 없다. -/
lemma L12 (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) {a : ℕ} (hl : len c s r a ≤ 2) :
    ∀ j, 1 ≤ j → j < r → ∃ t, SS c s r (a + j) < t ∧ t ≤ SS c s r (a + j + 1) ∧
      Arc G f H (uu c f s r a) (f t) := by
  classical
  intro j0 hj0 hj0r
  by_contra hno
  push Not at hno
  have hr2 := hS.two
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have sa := hS.SS_succ a
  unfold len at hl
  -- 자기 구간: v_{a+1} 와는 호가 없다 (len = 2 일 때 L7′)
  have own : SS c s r a + 3 = SS c s r (a + 1) → ¬ Arc G f H (uu c f s r a) (vv c f s r (a + 1)) := by
    intro h3
    have hne : uu c f s r a ≠ ww c f s r a := fun e => by
      have := uw_pos hD hC hS hα e; omega
    have harc : Arc G f H (uu c f s r a) (ww c f s r a) := by
      apply Arc.of_adj
      have := hD.adj (SS c s r a + 1)
      unfold uu ww; rwa [show SS c s r (a + 1) - 1 = SS c s r a + 1 + 1 by omega]
    obtain ⟨d, hd, hdr, hsw⟩ := L9w hD hC hS hα hT hK hr a
    exact (L7' hD hC hS hα hne harc hd hdr hsw (SS c s r a + 1) (by omega) (by omega)).2
  -- 창 j 의 하한
  let lb : ℕ → ℕ := fun j => if j = 0 then SS c s r a + 1 else SS c s r (a + j)
  let P : ℕ → ℕ → Prop := fun j t => lb j < t ∧ t ≤ SS c s r (a + j + 1) ∧
    Arc G f H (uu c f s r a) (f t)
  have uniq : ∀ j < r, ∀ t t', P j t → P j t' → t = t' := by
    intro j hj t t' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    by_contra hne
    by_cases hj0 : j = 0
    · subst hj0
      simp only [lb, if_true, Nat.add_zero] at a1 b1 a2 b2
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have e3 : t' = SS c s r (a + 1) := by omega
        exact own (by omega) (by rw [e3] at b3; exact b3)
      · have e3 : t = SS c s r (a + 1) := by omega
        exact own (by omega) (by rw [e3] at a3; exact a3)
    · simp only [lb, hj0, if_false] at a1 b1
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact L12a hD hC hS hα hT hK hr hl (by omega) hj a1 h b2 a3 b3
      · exact L12a hD hC hS hα hT hK hr hl (by omega) hj b1 h a2 b3 a3
  let g : ℕ → V := fun j => if h : ∃ t, P j t then f (Classical.choose h) else uu c f s r a
  let Z : Finset V := Finset.univ.filter (fun y => y ≠ uu c f s r a ∧ (∃ t, f t = y) ∧
    Arc G f H (uu c f s r a) y)
  have hsub : Z ⊆ ((Finset.range r).erase j0).image g := by
    intro y hy
    obtain ⟨hyu, ⟨t0, rfl⟩, harc⟩ := by simpa [Z] using hy
    obtain ⟨d, hd, t'', e1, e2, e3⟩ := hS.place hD a t0
    rw [← e3] at harc hyu ⊢
    -- 창 첨자 j 와 위치 t 를 고른다
    have key : ∃ j < r, j ≠ j0 ∧ ∃ t, P j t ∧ f t = f t'' := by
      by_cases hv : t'' = SS c s r (a + d)
      · by_cases hd0 : d = 0
        · subst hd0
          simp only [Nat.add_zero] at e1 e2 hv
          refine ⟨r - 1, by omega, ?_, t'' + c, ?_, by rw [hD.per]⟩
          · intro e
            have m := hS.SS_add_r a
            have m2 := hS.SS_succ (a + (r - 1))
            have er : a + (r - 1) + 1 = a + r := by omega
            rw [er] at m2
            exact hno (t'' + c) (by rw [← e]; omega) (by rw [← e, er]; omega)
              (by rw [hD.per]; exact harc)
          · have m := hS.SS_add_r a
            have m2 := hS.SS_succ (a + (r - 1))
            rw [show a + (r - 1) + 1 = a + r by omega] at m2
            refine ⟨?_, ?_, by rw [hD.per]; exact harc⟩
            · simp only [lb, show r - 1 ≠ 0 by omega, if_false]; omega
            · rw [show a + (r - 1) + 1 = a + r by omega]; omega
        · refine ⟨d - 1, by omega, ?_, t'', ?_, rfl⟩
          · intro e
            have m2 := hS.SS_succ (a + (d - 1))
            have ed : a + (d - 1) + 1 = a + d := by omega
            rw [ed] at m2
            exact hno t'' (by rw [← e]; omega) (by rw [← e, ed]; omega) harc
          · have m2 := hS.SS_succ (a + (d - 1))
            rw [show a + (d - 1) + 1 = a + d by omega] at m2
            refine ⟨?_, by rw [show a + (d - 1) + 1 = a + d by omega]; omega, harc⟩
            by_cases hd1 : d - 1 = 0
            · simp only [lb, hd1, if_true]
              rw [show d = 1 by omega] at hv; omega
            · simp only [lb, hd1, if_false]; omega
      · refine ⟨d, hd, ?_, t'', ?_, rfl⟩
        · intro e; subst e
          exact hno t'' (by omega) (by omega) harc
        · refine ⟨?_, by omega, harc⟩
          by_cases hd0 : d = 0
          · subst hd0
            simp only [lb, if_true]
            simp only [Nat.add_zero] at hv e1
            refine lt_of_le_of_ne (by omega) ?_
            intro e; exact hyu (by rw [← e]; rfl)
          · simp only [lb, hd0, if_false]; omega
    obtain ⟨j, hj, hjj0, t, hPt, hft⟩ := key
    refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjj0, Finset.mem_range.mpr hj⟩, ?_⟩
    have hex : ∃ t, P j t := ⟨t, hPt⟩
    simp only [g, hex, dif_pos]
    rw [uniq j hj _ _ (Classical.choose_spec hex) hPt, hft]
  have hZcard : Z.card + 1 ≤ r := by
    have := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Finset.range r).erase j0) (f := g)
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj0r), Finset.card_range] at h2
    omega
  refine sep_contra hC hK Z hZcard hz0 ?_ (lo := SS c s r a + 1) (hi := SS c s r a + 1) le_rfl
    ?_ ?_ ?_
  · intro y hy hyH
    obtain ⟨-, ⟨t, rfl⟩, -⟩ := by simpa [Z] using hy
    exact hC.off _ hyH _ rfl
  · intro hy
    exact (Finset.mem_filter.mp hy).2.1 rfl
  · intro t ht1 ht2; exact hS.free hD (i := a) (by omega) (by omega)
  · intro t ht1 ht2 y hyC hIV harc
    have ht : t = SS c s r a + 1 := by omega
    subst ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hyC, harc⟩
    intro e; exact hIV ⟨SS c s r a + 1, le_rfl, le_rfl, e.symm⟩

/-- **L12′** 첨자 0 판 (L12 를 뒤집은 순환에 적용). -/
lemma L12'z (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) (hl : len c s r 0 ≤ 2) :
    ∀ j, 1 ≤ j → j < r → ∃ t, SS c s r j ≤ t ∧ t < SS c s r (j + 1) ∧
      Arc G f H (ww c f s r 0) (f t) := by
  intro j hj hjr
  have hS' := hS.revf hD
  have hr2 := hS.two
  have s01 := hS.SS_succ 0
  have e01 : SS c s r (0 + 1) = SS c s r 1 := by rw [Nat.zero_add]
  have hSr := hS.SS_r; have hS0 := hS.SS_zero
  have hl' : len c (revs c s r) r 0 ≤ 2 := by
    unfold len at hl ⊢
    rw [SS_revs hS hD (by omega), SS_revs hS hD (by omega)]
    unfold revs
    rw [show 1 + r - (0 + 1) = r by omega, show 1 + r - 0 = 1 + r by omega, hS.SS_add_r 1]
    omega
  obtain ⟨t, h1, h2, h3⟩ := L12 (Cy.revf hD (SS c s r 1)) (Comp.revf hD hC (SS c s r 1)) hS' hα
    hT hK hr hl' (r - j) (by omega) (by omega)
  rw [Nat.zero_add] at h1 h2
  rw [SS_revs hS hD (by omega)] at h1
  rw [SS_revs hS hD (by omega)] at h2
  unfold revs at h1 h2
  rw [show 1 + r - (r - j) = 1 + j by omega] at h1
  rw [show 1 + r - (r - j + 1) = j by omega] at h2
  have a1 := revs_facts hS hD (show r - j ≤ r by omega)
  rw [show 1 + r - (r - j) = 1 + j by omega] at a1
  have a2 := hS.SS_succ j
  have e0 : uu c f s r r = uu c f s r 0 := by
    have := uu_add_r hS hD 0; rwa [Nat.zero_add] at this
  have ew : ww c f s r r = ww c f s r 0 := by
    have := ww_add_r hS hD 0; rwa [Nat.zero_add] at this
  rw [uu_revf hS hD (by omega), Nat.sub_zero, ew, revf_eq hD _ _ 1 (by omega),
    Arc.revf_iff hD] at h3
  have ej : SS c s r (1 + j) = SS c s r (j + 1) := by rw [Nat.add_comm]
  exact ⟨SS c s r 1 + c * 1 - t, by omega, by omega, h3⟩

/-- **L12′** (뒤집은 판, 호 판). -/
lemma L12' (hT : Tough1 G) (hK : KSep G r) (hr : 3 ≤ r) {a : ℕ} (hl : len c s r a ≤ 2) :
    ∀ j, 1 ≤ j → j < r → ∃ t, SS c s r (a + j) ≤ t ∧ t < SS c s r (a + j + 1) ∧
      Arc G f H (ww c f s r a) (f t) := by
  intro j hj hjr
  obtain ⟨t, h1, h2, h3⟩ := L12'z (hD.rot (SS c s r a)) (Comp.rot hD hC (SS c s r a))
    (hS.rot hD a) hα hT hK hr (by rw [len_rot hS a 0, Nat.add_zero]; exact hl) j hj hjr
  rw [hS.SS_rot] at h1 h2
  rw [ww_rot hS a 0, Nat.add_zero, Arc.rot_iff hD] at h3
  have m1 := hS.SS_mono (show a ≤ a + j by omega)
  refine ⟨t + SS c s r a, by omega, by rw [show a + j + 1 = a + (j + 1) by omega]; omega, ?_⟩
  exact h3

/-- **L13** (κ ≥ 4 판: 페테르센 식별 대신 `r ≤ 3` 모순). -/
lemma L13 (hT : Tough1 G) (hK : KSep G r) (hr : 4 ≤ r) (a : ℕ) : 3 ≤ len c s r a := by
  by_contra hlt
  have hl : len c s r a ≤ 2 := by omega
  have g0 := hS.SS_succ a
  have e1 : SS c s r (a + 1) + 2 ≤ SS c s r (a + 2) := by
    have := hS.SS_succ (a + 1); rwa [show a + 1 + 1 = a + 2 by omega] at this
  have e2 : SS c s r (a + 2) + 2 ≤ SS c s r (a + r - 1) := by
    have := hS.SS_mono (show a + 2 ≤ a + r - 1 by omega)
    have : 1 ≤ a + r - 1 - (a + 2) := by omega
    omega
  have e3 : SS c s r (a + r - 1) + 2 ≤ SS c s r (a + r) := by
    have := hS.SS_succ (a + r - 1); rwa [show a + r - 1 + 1 = a + r by omega] at this
  have e4 : SS c s r (a + r) = SS c s r a + c := hS.SS_add_r a
  have hatt : ∀ i, Att G f H (SS c s r i) := by
    intro i; unfold SS
    have hr0 : 0 < r := by omega
    obtain ⟨z, hz, hzz⟩ := hS.att (i % r) (Nat.mod_lt _ hr0)
    exact ⟨z, hz, by rw [hD.per']; exact hzz⟩
  -- w a 에서 u (a+2) 로 가는 호 (L12′ j=2, L11′)
  obtain ⟨t2, ht2a, ht2b, ht2adj⟩ := L12' hD hC hS hα hT hK (by omega) hl 2 (by omega) (by omega)
  have hW : Arc G f H (ww c f s r a) (uu c f s r (a + 2)) :=
    L11' hD hC hS hα hT hK (by omega) ⟨t2, ht2a, by simpa using ht2b, ht2adj⟩
  -- u a 에서 w (a+r-2) 로 가는 호 (L12 j=r-2, L11)
  obtain ⟨t1, ht1a, ht1b, ht1adj⟩ := L12 hD hC hS hα hT hK (by omega) hl (r - 2) (by omega) (by omega)
  have hU : Arc G f H (uu c f s r a) (ww c f s r (a + r - 2)) :=
    L11 hD hC hS hα hT hK (by omega)
      ⟨t1, by simpa [show a + (r - 2) = a + r - 2 by omega] using ht1a,
        by simpa [show a + (r - 2) + 1 = a + r - 1 by omega] using ht1b, ht1adj⟩
  have hU' : Arc G f H (f (SS c s r a + 1)) (f (SS c s r (a + r - 1) - 1)) := by
    have := hU; unfold uu ww at this
    rwa [show a + r - 2 + 1 = a + r - 1 by omega] at this
  rcases (show len c s r a = 1 ∨ len c s r a = 2 by unfold len at *; omega) with h1 | h2
  · -- u a = w a: 호 u a – u (a+2) 는 L1 에 모순
    have heq : uu c f s r a = ww c f s r a := by
      unfold uu ww; unfold len at h1; congr 1; omega
    rw [← heq] at hW
    refine L1_succ hD hC (b := SS c s r a) (j := SS c s r (a + 2) - SS c s r a) (by omega)
      (by omega) (hatt a) ?_ ?_
    · rw [show SS c s r a + (SS c s r (a + 2) - SS c s r a) = SS c s r (a + 2) by omega]
      exact hatt (a + 2)
    · unfold uu at hW
      rwa [show SS c s r a + (SS c s r (a + 2) - SS c s r a) + 1 = SS c s r (a + 2) + 1 by omega]
  · -- len 2: L2 (3) 로 r ≤ 3 이 되어 모순
    unfold len at h2
    refine L2_3 hD hC hS hα (t := SS c s r a + 1) (p := SS c s r (a + r - 1) - 1)
      (q := SS c s r (a + 2) + 1) ?_ (by omega) ?_ (by omega) (by omega) (by omega) hU' ?_
    · rw [show SS c s r (a + r - 1) - 1 + 1 = SS c s r (a + r - 1) by omega]
      exact hatt _
    · simpa using hatt (a + 2)
    · have : SS c s r a + 1 + 1 = SS c s r (a + 1) - 1 := by omega
      rw [this]; simpa [uu, ww] using hW

/-- 예외점. -/
def ExcU (i : ℕ) : Prop :=
  ∃ j < r, j ≠ i % r ∧ G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (uu c f s r i) (qq c f s r j)
def ExcW (j : ℕ) : Prop :=
  ∃ i < r, i ≠ j % r ∧ G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (ww c f s r j) (pp c f s r i)

lemma pp_mod (i : ℕ) : pp c f s r i = pp c f s r (i % r) := by
  unfold pp
  rw [hS.SS_mod i, show SS c s r (i % r) + c * (i / r) + 2 = SS c s r (i % r) + 2 + c * (i / r) by
    ring, hD.per']

lemma qq_mod (i : ℕ) : qq c f s r i = qq c f s r (i % r) := by
  unfold qq
  have e1 := hS.SS_add_rm (i % r + 1) (i / r)
  rw [show i % r + 1 + r * (i / r) = i + 1 by have := Nat.mod_add_div i r; omega] at e1
  have := hS.SS_succ (i % r)
  rw [e1, show SS c s r (i % r + 1) + c * (i / r) - 2 = SS c s r (i % r + 1) - 2 + c * (i / r) by
    omega, hD.per']

/-- **L14** 첨자 0 판: 최소 예외 경로 `C[w₀, u_d]` 에서 모순. -/
lemma L14z {d : ℕ} (hd1 : 1 ≤ d) (hdr : d < r)
    (hU : ∀ i, ∃ k, k % r ≠ i % r ∧ G.Adj (uu c f s r i) (ww c f s r k) ∧
      G.Adj (uu c f s r i) (qq c f s r k))
    (hW : ∀ j, ∃ k, k % r ≠ j % r ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
      G.Adj (ww c f s r j) (pp c f s r k))
    (hP : G.Adj (uu c f s r d) (ww c f s r 0) ∧
      (G.Adj (uu c f s r d) (qq c f s r 0) ∨ G.Adj (ww c f s r 0) (pp c f s r d)))
    (hmin : ∀ j d', 1 ≤ d' → d' < d → ¬ (G.Adj (uu c f s r (j + d')) (ww c f s r j) ∧
      (G.Adj (uu c f s r (j + d')) (qq c f s r j) ∨ G.Adj (ww c f s r j) (pp c f s r (j + d'))))) :
    False := by
  classical
  have hr2 := hS.two
  have hr0 : 0 < r := by omega
  obtain ⟨z0, hz0⟩ := H_nonempty hD hC hS hα
  have hSr : SS c s r r = SS c s r 0 + c := by rw [hS.SS_r, hS.SS_zero]
  have e01 : SS c s r (0 + 1) = SS c s r 1 := rfl
  have e12 : SS c s r (1 + 1) = SS c s r 2 := rfl
  have attc : ∀ j, Att G f H (SS c s r j + c) := by
    intro j; rw [← hS.SS_add_r]; exact hS.att_SS hD _
  have g0 := hS.SS_succ 0; rw [e01] at g0
  have g1 := hS.SS_succ 1; rw [e12] at g1
  have gd := hS.SS_succ d
  have m1d := hS.SS_mono hd1
  have mdr := hS.SS_lt hdr; rw [hSr] at mdr
  obtain ⟨hud, hor⟩ := hP
  have redU : ∀ i, i < r → ∃ k < r, k ≠ i ∧ G.Adj (uu c f s r i) (ww c f s r k) ∧
      G.Adj (uu c f s r i) (qq c f s r k) := by
    intro i hi
    obtain ⟨k, hk, h1, h2⟩ := hU i
    refine ⟨k % r, Nat.mod_lt _ hr0, by rwa [Nat.mod_eq_of_lt hi] at hk, ?_, ?_⟩
    · rwa [ww_mod hS hD] at h1
    · rwa [qq_mod hD hC hS hα] at h2
  have redW : ∀ j, j < r → ∃ k < r, k ≠ j ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
      G.Adj (ww c f s r j) (pp c f s r k) := by
    intro j hj
    obtain ⟨k, hk, h1, h2⟩ := hW j
    refine ⟨k % r, Nat.mod_lt _ hr0, by rwa [Nat.mod_eq_of_lt hj] at hk, ?_, ?_⟩
    · rwa [uu_mod hS hD] at h1
    · rwa [pp_mod hD hC hS hα] at h2
  -- F1: w₀ ~ p_d, u_d ~ w_k ⇒ k < d  (L2 (W,W))
  have F1 : G.Adj (ww c f s r 0) (pp c f s r d) → ∀ k < r, G.Adj (uu c f s r d) (ww c f s r k) →
      k ≠ d → k < d := by
    intro hB k hk hadj hkd
    by_contra hc; push Not at hc
    have hk1 := hS.SS_mono (show d + 2 ≤ k + 1 by omega)
    have gd1 := hS.SS_succ (d + 1); rw [show d + 1 + 1 = d + 2 by omega] at gd1
    have hkr := hS.SS_mono (show k + 1 ≤ r by omega); rw [hSr] at hkr
    refine L2_WW hD hC (a := SS c s r d + 1) (p := SS c s r (k + 1) - 1)
      (q := SS c s r 1 - 1 + c) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [show SS c s r (k + 1) - 1 + 1 = SS c s r (k + 1) by omega]; exact hS.att_SS hD _
    · rw [show SS c s r 1 - 1 + c + 1 = SS c s r 1 + c by omega]; exact attc 1
    · exact Arc.of_adj hadj.symm
    · rw [hD.per]; exact Arc.of_adj hB
  -- F1′: u_d ~ q₀, u_k ~ w₀ (k ≠ 0) ⇒ k ≤ d  (L2 (U,U))
  have F1' : G.Adj (uu c f s r d) (qq c f s r 0) → ∀ k < r, k ≠ 0 →
      G.Adj (uu c f s r k) (ww c f s r 0) → k ≤ d := by
    intro hA k hk hk0 hadj
    by_contra hc; push Not at hc
    have hkd := hS.SS_lt hc
    have hkr := hS.SS_lt hk; rw [hSr] at hkr
    refine L2_UU hD hC (a := SS c s r 1 - 2) (p := SS c s r d) (q := SS c s r k) (by omega)
      (by omega) (by omega) (hS.att_SS hD d) (hS.att_SS hD k) (Arc.of_adj hA) ?_
    rw [show SS c s r 1 - 2 + 1 = SS c s r 1 - 1 by omega]; exact Arc.of_adj hadj
  have hA : G.Adj (uu c f s r d) (qq c f s r 0) := by
    rcases hor with h | hB
    · exact h
    · obtain ⟨k, hk, hkd, h1, h2⟩ := redU d hdr
      have := F1 hB k hk h1 hkd
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact h2
      · exfalso
        refine hmin k (d - k) (by omega) (by omega) ⟨?_, Or.inl ?_⟩
        · rw [show k + (d - k) = d by omega]; exact h1
        · rw [show k + (d - k) = d by omega]; exact h2
  have hB : G.Adj (ww c f s r 0) (pp c f s r d) := by
    rcases hor with h | hB
    · obtain ⟨k, hk, hk0, h1, h2⟩ := redW 0 hr0
      have := F1' hA k hk hk0 h1
      rcases Nat.lt_or_ge k d with hkd | hkd
      · exfalso
        refine hmin 0 k (by omega) hkd ⟨?_, Or.inr ?_⟩
        · rw [Nat.zero_add]; exact h1
        · rw [Nat.zero_add]; exact h2
      · have : k = d := by omega
        subst this; exact h2
    · exact hB
  have huw : ∀ k < r, k ≠ 0 → ¬ G.Adj (ww c f s r k) (ww c f s r 0) := fun k hk hk0 h =>
    ww_ww' hS hD hC (m := k) (n := 0) (by rw [Nat.mod_eq_of_lt hk, Nat.zero_mod]; exact hk0)
      (Arc.of_adj h)
  have h03 : SS c s r 0 + 3 ≤ SS c s r 1 := by
    by_contra hc
    have e : SS c s r 1 = SS c s r 0 + 2 := by omega
    have : uu c f s r 0 = ww c f s r 0 := by unfold uu ww; rw [e01, e]; congr 1
    rw [← this] at hud
    exact uu_uu' hS hD hC (m := d) (n := 0) (by rw [Nat.mod_eq_of_lt hdr, Nat.zero_mod]; omega)
      (Arc.of_adj hud)
  rcases Nat.lt_or_ge d 2 with hd | hd2
  · ---- d = 1: 셈
    have hd : d = 1 := by omega
    subst hd
    have u1w : ∀ l < r, l ≠ 0 → ¬ G.Adj (uu c f s r 1) (ww c f s r l) := by
      intro l hl hl0 hadj
      by_cases hl1 : l = 1
      · subst hl1
        rcases (show SS c s r 2 = SS c s r 1 + 2 ∨ SS c s r 2 = SS c s r 1 + 3 ∨
            SS c s r 1 + 4 ≤ SS c s r 2 by omega) with e | e | e
        · have : uu c f s r 1 = ww c f s r 1 := by unfold uu ww; rw [e12, e]; congr 1
          rw [this] at hud; exact huw 1 hl one_ne_zero hud
        · have : pp c f s r 1 = ww c f s r 1 := by unfold pp ww; rw [e12, e]; congr 1
          rw [this] at hB; exact huw 1 hl one_ne_zero hB.symm
        · have hkr := hS.SS_mono (show 2 ≤ r by omega); rw [hSr] at hkr
          refine L2_WW hD hC (a := SS c s r 1 + 1) (p := SS c s r 2 - 1)
            (q := SS c s r 1 - 1 + c) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
          · rw [show SS c s r 2 - 1 + 1 = SS c s r 2 by omega]; exact hS.att_SS hD _
          · rw [show SS c s r 1 - 1 + c + 1 = SS c s r 1 + c by omega]; exact attc 1
          · exact Arc.of_adj hadj.symm
          · rw [hD.per]; exact Arc.of_adj hB
      · have := F1 hB l hl hadj hl1; omega
    have ex0 : ¬ G.Adj (f (SS c s r 0 + 1)) (uu c f s r 1) := fun h =>
      uu_uu' hS hD hC (m := 0) (n := 1)
        (by rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < r)]; omega) (Arc.of_adj h)
    let P : ℕ → Prop := fun t => SS c s r 0 < t ∧ ¬ G.Adj (f t) (uu c f s r 1)
    set ty := Nat.findGreatest P (SS c s r 1 - 2) with hty
    have hPy : P ty := Nat.findGreatest_spec (P := P) (m := SS c s r 0 + 1) (by omega)
      ⟨by omega, ex0⟩
    have hyle : ty ≤ SS c s r 1 - 2 := Nat.findGreatest_le _
    obtain ⟨hy1, hy2⟩ := hPy
    have hynext : G.Adj (f (ty + 1)) (uu c f s r 1) := by
      by_contra hc
      rcases Nat.lt_or_ge (ty + 1) (SS c s r 1 - 1) with h | h
      · have := Nat.le_findGreatest (P := P) (show ty + 1 ≤ SS c s r 1 - 2 by omega)
          ⟨by omega, hc⟩
        rw [← hty] at this; omega
      · have e : ty + 1 = SS c s r 1 - 1 := by omega
        rw [e] at hc; exact hc hud.symm
    have yw : ∀ l < r, l ≠ 0 → ¬ G.Adj (f ty) (ww c f s r l) := by
      intro l hl hl0 hadj
      have hl1 := hS.SS_mono (show 2 ≤ l + 1 by omega)
      have hlr := hS.SS_mono (show l + 1 ≤ r by omega); rw [hSr] at hlr
      exact L2_WU hD hC (a := ty) (p := SS c s r 1) (q := SS c s r (l + 1)) (by omega)
        (by omega) (by omega) (hS.att_SS hD 1) (hS.att_SS hD _) (Arc.of_adj hadj.symm)
        (Arc.of_adj hynext.symm)
    have hinj : Set.InjOn (fun j => ww c f s r j) (Finset.range r : Set ℕ) := by
      have := Wall_card hS hD hC
      exact Finset.card_image_iff.mp (by rw [this, Finset.card_range])
    set Wi := ((Finset.range r).erase 0).image (fun j => ww c f s r j) with hWi
    have hWicard : Wi.card = r - 1 := by
      rw [hWi, Finset.card_image_of_injOn (hinj.mono (by simp)), Finset.card_erase_of_mem
        (by simp; omega), Finset.card_range]
    have memWi : ∀ y ∈ Wi, ∃ l < r, l ≠ 0 ∧ y = ww c f s r l := by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_erase, Finset.mem_range] at hl
      exact ⟨l, hl.2, hl.1, rfl⟩
    have hyu : f ty ≠ uu c f s r 1 := by
      intro e
      have := seg_unique hS hD (m := 0) (n := 1) (t := ty) (t' := SS c s r 1 + 1)
        (by omega) (by rw [e01]; omega) (by omega) (by rw [e12]; omega) e
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < r)] at this
      omega
    have hynot : f ty ∉ insert (uu c f s r 1) Wi := by
      rw [Finset.mem_insert]
      rintro (e | hW')
      · exact hyu e
      · obtain ⟨l, hl, hl0, e⟩ := memWi _ hW'
        have := hS.SS_succ l
        have := seg_unique hS hD (m := 0) (n := l) (t := ty) (t' := SS c s r (l + 1) - 1)
          (by omega) (by rw [e01]; omega) (by omega) (by omega) e
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hl] at this
        omega
    have hunot : uu c f s r 1 ∉ Wi := by
      intro hW'
      obtain ⟨l, hl, hl0, e⟩ := memWi _ hW'
      rw [e] at hud; exact huw l hl hl0 hud
    have := count_core hα hC hz0 (insert (f ty) (insert (uu c f s r 1) Wi)) ?_ ?_ ?_
    · rw [Finset.card_insert_of_notMem hynot, Finset.card_insert_of_notMem hunot, hWicard] at this
      omega
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨l, -, -, rfl⟩ := memWi _ hy; exact ⟨_, rfl⟩
    · intro y hy y' hy'
      rw [Finset.mem_insert, Finset.mem_insert] at hy hy'
      rcases hy with rfl | rfl | hy <;> rcases hy' with rfl | rfl | hy'
      · exact G.loopless.irrefl _
      · exact hy2
      · obtain ⟨l, hl, hl0, rfl⟩ := memWi _ hy'; exact yw l hl hl0
      · exact fun h => hy2 h.symm
      · exact G.loopless.irrefl _
      · obtain ⟨l, hl, hl0, rfl⟩ := memWi _ hy'; exact u1w l hl hl0
      · obtain ⟨l, hl, hl0, rfl⟩ := memWi _ hy; exact fun h => yw l hl hl0 h.symm
      · obtain ⟨l, hl, hl0, rfl⟩ := memWi _ hy; exact fun h => u1w l hl hl0 h.symm
      · obtain ⟨l, hl, -, rfl⟩ := memWi _ hy
        obtain ⟨l', hl', -, rfl⟩ := memWi _ hy'
        by_cases e : l = l'
        · subst e; exact G.loopless.irrefl _
        · intro hadj
          exact ww_ww' hS hD hC (by rwa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'])
            (Arc.of_adj hadj)
    · intro y hy
      rw [Finset.mem_insert, Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact fun h => hS.free hD (i := 0) (t := ty) (by omega) (by rw [e01]; omega) ⟨z0, hz0, h⟩
      · exact uu_not_adjH hS hD hz0
      · obtain ⟨l, -, -, rfl⟩ := memWi _ hy; exact ww_not_adjH hS hD hz0
  · ---- d ≥ 2: w₁ 의 예외성 + 새 순환
    obtain ⟨k, hk, hk1, h1, h2⟩ := redW 1 (by omega)
    rcases (show (2 ≤ k ∧ k ≤ d) ∨ (k = 0 ∨ d < k) by omega) with hkd | hkd
    · exact hmin 1 (k - 1) (by omega) (by omega)
        ⟨by rw [show 1 + (k - 1) = k by omega]; exact h1,
          Or.inr (by rw [show 1 + (k - 1) = k by omega]; exact h2)⟩
    obtain ⟨k', hk'1, hk'2, hadjk⟩ : ∃ k', d < k' ∧ k' ≤ r ∧
        G.Adj (ww c f s r 1) (uu c f s r k') := by
      rcases hkd with rfl | hdk
      · have := uu_add_r hS hD 0; rw [Nat.zero_add] at this
        exact ⟨r, hdr, le_rfl, by rw [this]; exact h1.symm⟩
      · exact ⟨k, hdk, hk.le, h1.symm⟩
    have mk := hS.SS_lt hk'1
    have mkr := hS.SS_mono hk'2; rw [hSr] at mkr
    have m2d := hS.SS_mono hd2
    obtain ⟨X, x0, xL, hX, hX0, hXL, hXn, hXH, hXne⟩ :=
      hpath hC (hS.att_SS hD 2) (hS.att_SS hD k')
    have p1 : PathL G (dn f (SS c s r d + 2) (SS c s r k' - SS c s r d - 1)) (f (SS c s r k'))
        (pp c f s r d) := PathL.ofDn hD (e := SS c s r k') (by omega) (by omega)
    have p2 : PathL G (up f (SS c s r 1 - 1) (SS c s r 2 - SS c s r 1 + 1)) (ww c f s r 0)
        (ww c f s r 1) := PathL.ofUp hD (e := SS c s r 2 - 1) (by omega) (by omega)
    have p3 : PathL G (up f (SS c s r k' + 1) (SS c s r 1 - 2 + c - SS c s r k'))
        (uu c f s r k') (f (SS c s r 1 - 2 + c)) := PathL.ofUp hD (by omega) (by omega)
    have p4 : PathL G (dn f (SS c s r 2) (SS c s r d + 2 - SS c s r 2)) (uu c f s r d)
        (f (SS c s r 2)) := PathL.ofDn hD (e := SS c s r d + 1) (by omega) (by omega)
    have hqd : G.Adj (f (SS c s r 1 - 2 + c)) (uu c f s r d) := by
      rw [hD.per]; exact hA.symm
    have hall := p1.app (p2.app (p3.app (p4.app hX hX0) hqd) hadjk) hB.symm
    have hcl := hall.close_arc (f := f) (H := H) (B := []) ⟨List.nodup_nil, by simp, by simpa using hXL.symm⟩
    refine finish hD (O := X) (SS c s r 1 - 1)
      (I := List.range' (SS c s r d + 2) (SS c s r k' - SS c s r d - 1) ++
        (List.range' (SS c s r 1 - 1) (SS c s r 2 - SS c s r 1 + 1) ++
        (List.range' (SS c s r k' + 1) (SS c s r 1 - 2 + c - SS c s r k') ++
          List.range' (SS c s r 2) (SS c s r d + 2 - SS c s r 2)))) ?_ hcl hXn
      (fun x hx t ht => hC.off x (hXH x hx) t ht) ?_ hXne
    · rw [List.perm_iff_count]; intro w
      simp only [List.append_assoc, List.map_append, List.count_append, count_dn, count_up,
        List.reverse_nil, List.append_nil]
      omega
    · rw [range'_cat4 (a := SS c s r 1 - 1) (n := c) (b2 := SS c s r 2) (b3 := SS c s r d + 2)
        (b4 := SS c s r k' + 1) (n1 := SS c s r 2 - SS c s r 1 + 1)
        (n2 := SS c s r d + 2 - SS c s r 2) (n3 := SS c s r k' - SS c s r d - 1)
        (n4 := SS c s r 1 - 2 + c - SS c s r k') (by omega) (by omega) (by omega) (by omega)]
      rw [List.perm_iff_count]; intro w
      simp only [List.count_append]
      omega

/-- **L14.** `U ∪ W` 에 예외점이 아닌 원소가 있다. -/
lemma L14 : ∃ i < r, ¬ ExcU (G := G) (c := c) (f := f) (s := s) (r := r) i ∨
    ¬ ExcW (G := G) (c := c) (f := f) (s := s) (r := r) i := by
  classical
  by_contra hno
  push Not at hno
  have hr0 : 0 < r := by have := hS.two; omega
  have hU : ∀ i, ∃ k, k % r ≠ i % r ∧ G.Adj (uu c f s r i) (ww c f s r k) ∧
      G.Adj (uu c f s r i) (qq c f s r k) := by
    intro i
    obtain ⟨k, hk, hki, h1, h2⟩ := (hno (i % r) (Nat.mod_lt _ hr0)).1
    rw [Nat.mod_mod] at hki
    refine ⟨k, by rwa [Nat.mod_eq_of_lt hk], ?_, ?_⟩
    · rw [uu_mod hS hD i]; exact h1
    · rw [uu_mod hS hD i]; exact h2
  have hW : ∀ j, ∃ k, k % r ≠ j % r ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
      G.Adj (ww c f s r j) (pp c f s r k) := by
    intro j
    obtain ⟨k, hk, hkj, h1, h2⟩ := (hno (j % r) (Nat.mod_lt _ hr0)).2
    rw [Nat.mod_mod] at hkj
    refine ⟨k, by rwa [Nat.mod_eq_of_lt hk], ?_, ?_⟩
    · rw [ww_mod hS hD j]; exact h1
    · rw [ww_mod hS hD j]; exact h2
  let Pr : ℕ → ℕ → Prop := fun j d => G.Adj (uu c f s r (j + d)) (ww c f s r j) ∧
    (G.Adj (uu c f s r (j + d)) (qq c f s r j) ∨ G.Adj (ww c f s r j) (pp c f s r (j + d)))
  have hex : ∃ d, 1 ≤ d ∧ d < r ∧ ∃ j, Pr j d := by
    obtain ⟨k, hk, hk0, h1, h2⟩ := (hno 0 hr0).2
    rw [Nat.zero_mod] at hk0
    refine ⟨k, by omega, hk, 0, ?_⟩
    simp only [Pr, Nat.zero_add]; exact ⟨h1, Or.inr h2⟩
  obtain ⟨hd1, hdr, j0, hP⟩ := Nat.find_spec hex
  have hmin : ∀ j d', 1 ≤ d' → d' < Nat.find hex → ¬ Pr j d' :=
    fun j d' h1 h2 hp => Nat.find_min hex h2 ⟨h1, by omega, j, hp⟩
  have lift : ∀ k, j0 + (k + r * (j0 + 1) - j0) = k + r * (j0 + 1) := by
    intro k; have : j0 + 1 ≤ r * (j0 + 1) := Nat.le_mul_of_pos_left _ hr0; omega
  have modl : ∀ k i, k % r ≠ (j0 + i) % r → (k + r * (j0 + 1) - j0) % r ≠ i % r := by
    intro k i hk e; apply hk
    have : (j0 + (k + r * (j0 + 1) - j0)) % r = (j0 + i) % r := by
      rw [Nat.add_mod, e, ← Nat.add_mod]
    rwa [lift, Nat.add_mul_mod_self_left] at this
  refine L14z (hD.rot (SS c s r j0)) (Comp.rot hD hC (SS c s r j0)) (hS.rot hD j0) hα
    (d := Nat.find hex) hd1 hdr ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨k, hk, h1, h2⟩ := hU (j0 + i)
    refine ⟨k + r * (j0 + 1) - j0, modl k i hk, ?_, ?_⟩
    · rw [uu_rot hS j0 i, ww_rot hS j0, lift, ww_mod hS hD (k + r * (j0 + 1)),
        Nat.add_mul_mod_self_left, ← ww_mod hS hD k]; exact h1
    · rw [uu_rot hS j0 i, qq_rot hS j0, lift, qq_mod hD hC hS hα (k + r * (j0 + 1)),
        Nat.add_mul_mod_self_left, ← qq_mod hD hC hS hα k]; exact h2
  · intro j
    obtain ⟨k, hk, h1, h2⟩ := hW (j0 + j)
    refine ⟨k + r * (j0 + 1) - j0, modl k j hk, ?_, ?_⟩
    · rw [uu_rot hS j0, ww_rot hS j0 j, lift, uu_mod hS hD (k + r * (j0 + 1)),
        Nat.add_mul_mod_self_left, ← uu_mod hS hD k]; exact h1
    · rw [pp_rot hS j0, ww_rot hS j0 j, lift, pp_mod hD hC hS hα (k + r * (j0 + 1)),
        Nat.add_mul_mod_self_left, ← pp_mod hD hC hS hα k]; exact h2
  · rw [uu_rot hS j0, ww_rot hS j0 0, qq_rot hS j0 0, pp_rot hS j0, Nat.add_zero]; exact hP
  · intro j d' h1 h2 hp
    rw [uu_rot hS j0, ww_rot hS j0 j, qq_rot hS j0 j, pp_rot hS j0,
      show j0 + (j + d') = j0 + j + d' by omega] at hp
    exact hmin (j0 + j) d' h1 h2 hp

end main

end OMA.BJ

/- ===== OursBJMain ===== -/
/-!
# BJ 본정리 조립과 잎 진술 변환 (leaf189 담당, 골격)

잎 `199 R1.H2.R1.H2.R2.H1`:
`4 ≤ κ → α ≤ κ+1 → (1-강인, Nat.card 성분 형) → 해밀턴 순환`.

구성
* (A) 목록에서 주기 함수: `cycF`, `cy_ofList`.
* (B) 순환 밖 꼭짓점의 성분: `compSet`, `comp_of`.
* (C) 부착 첨자 정렬: `attSeq_exists` (부착점 수 ≥ k, KSep 에서).
* (D) L1 에서 `U ∪ {h}` 독립 ⇒ `r + 1 ≤ α`.
* (E) 구조 정리 `structure_of_longest`: 전역 가정 아래 모든 최장 순환·성분에서 `r = k`, 모든 `len ≥ 3`.
* (F) 본정리 `core`: 원문 208～210쪽 (U*, P*, 경우 (α)(β), C').
* (G) 잎 변환: κ → KSep, Nat.card 성분 → Tough1, indepNum → AlphaLe, 최장 순환 → Cy.
-/

namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-- 전역 가정 묶음. -/
structure Glob (G : SimpleGraph V) (k : ℕ) : Prop where
  four : 4 ≤ k
  sep : KSep G k
  alpha : AlphaLe G (k + 1)
  tough : Tough1 G

/- ## (A) 목록에서 순환 함수 -/

/-- 목록 `l` 을 주기적으로 읽는 함수. -/
def cycF (l : List V) (x0 : V) : ℕ → V := fun t => l.getD (t % l.length) x0

lemma cy_ofList (l : List V) (x0 : V) (hnd : l.Nodup) (hcl : CL G l) (h3 : 3 ≤ l.length)
    (hlong : ∀ l' : List V, l'.Nodup → CL G l' → l'.length ≤ l.length) :
    Cy G l.length (cycF l x0) := by
  set n := l.length with hn
  have hn0 : 0 < n := by omega
  have gd : ∀ t, cycF l x0 t = l[t % n]'(Nat.mod_lt _ hn0) := fun t =>
    List.getD_eq_getElem _ _ _
  refine ⟨h3, fun t => ?_, fun t => ?_, fun i j hi hj h => ?_, fun l' hnd' hcl' => hlong l' hnd' hcl'⟩
  · simp [cycF, Nat.add_mod_right, ← hn]
  · rw [gd, gd]
    have hi : t % n < n := Nat.mod_lt _ hn0
    by_cases hlt : t % n + 1 < n
    · have e : (t + 1) % n = t % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hlt]
      simp only [e]
      exact List.isChain_iff_getElem.mp hcl.1 _ hlt
    · have e1 : t % n = n - 1 := by omega
      have e : (t + 1) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), e1,
          show n - 1 + 1 = n by omega, Nat.mod_self]
      simp only [e, e1]
      refine hcl.2 _ ?_ _ ?_
      · rw [List.getLast?_eq_getElem?]; simp [← hn]
      · rw [List.head?_eq_getElem?]; simp
  · rw [gd, gd] at h
    have := (hnd.getElem_inj_iff).mp h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

lemma cycF_mem (l : List V) (x0 : V) (h : 0 < l.length) (y : V) :
    (∃ t, cycF l x0 t = y) ↔ y ∈ l := by
  constructor
  · rintro ⟨t, rfl⟩
    unfold cycF
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ h)]
    exact List.getElem_mem _
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨i, ?_⟩
    unfold cycF
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ h)]
    simp [Nat.mod_eq_of_lt hi]

/- ## (B) 성분 -/

open Classical in
/-- 순환 밖 꼭짓점만 지나는 걸음으로 `x` 에서 닿는 꼭짓점. -/
noncomputable def compSet (G : SimpleGraph V) (f : ℕ → V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => ∃ p : G.Walk x y, ∀ z ∈ p.support, ∀ t, f t ≠ z)

omit [DecidableRel G.Adj] in
lemma mem_compSet {x y : V} :
    y ∈ compSet G f x ↔ ∃ p : G.Walk x y, ∀ z ∈ p.support, ∀ t, f t ≠ z := by
  classical
  unfold compSet; simp

omit [DecidableRel G.Adj] in
lemma comp_of {x : V} (hx : ∀ t, f t ≠ x) : Comp G f (compSet G f x) ∧ x ∈ compSet G f x := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, mem_compSet.mpr ⟨Walk.nil, by simpa using hx⟩⟩
  · intro y hy t
    obtain ⟨p, hp⟩ := mem_compSet.mp hy
    exact hp y p.end_mem_support t
  · intro y hy z hyz
    by_cases hz : ∃ t, f t = z
    · exact Or.inr hz
    · left
      push Not at hz
      obtain ⟨p, hp⟩ := mem_compSet.mp hy
      refine mem_compSet.mpr ⟨p.concat hyz, fun w hw => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hp w hw
      · exact hz
  · intro a ha b hb
    obtain ⟨pa, hpa⟩ := mem_compSet.mp ha
    obtain ⟨pb, hpb⟩ := mem_compSet.mp hb
    set q := pa.reverse.append pb with hq
    have hqoff : ∀ z ∈ q.support, ∀ t, f t ≠ z := by
      intro z hz t
      rw [hq, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz | hz
      · exact hpa z hz t
      · exact hpb z hz t
    set r := q.bypass with hr
    have hrsub : r.support ⊆ q.support := Walk.support_bypass_subset_support q
    refine ⟨r.support, (Walk.bypass_isPath q).support_nodup, r.isChain_adj_support, ?_, ?_, ?_⟩
    · intro z hz
      have hzq := hrsub hz
      refine mem_compSet.mpr ⟨pa.append (q.takeUntil z hzq), fun w hw t => ?_⟩
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact hpa w hw t
      · exact hqoff w (Walk.support_takeUntil_subset_support q hzq hw) t
    · rw [← Walk.cons_tail_support]; rfl
    · rw [List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _), Walk.getLast_support]

/- ## (C) 부착 첨자 -/

lemma attSeq_exists (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty) {k : ℕ}
    (hK : KSep G k) (hk : 2 ≤ k) : ∃ s r, AttSeq G f H c s r ∧ k ≤ r := by
  classical
  have hc0 : 0 < c := by have := hD.three; omega
  have attmod : ∀ t, Att G f H t ↔ Att G f H (t % c) := fun t => by
    unfold Att; rw [← hD.mod]
  set T := (Finset.range c).filter (fun t => Att G f H t) with hT
  set A := T.image f with hA
  have hAT : A.card = T.card := by
    rw [hA, Finset.card_image_of_injOn]
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).1; have hj' := (Finset.mem_filter.mp hj).1
    exact hD.inj i j (Finset.mem_range.mp hi') (Finset.mem_range.mp hj') hij
  have memA : ∀ t, f t ∈ A ↔ Att G f H t := by
    intro t
    constructor
    · intro hy
      obtain ⟨t', ht', he⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, hzz⟩ := (Finset.mem_filter.mp ht').2
      exact ⟨z, hz, he ▸ hzz⟩
    · intro ha
      refine Finset.mem_image.mpr ⟨t % c, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hc0), (attmod t).mp ha⟩, ?_⟩
      rw [← hD.mod]
  have hcl : ∀ a ∈ H, ∀ b, G.Adj a b → b ∉ A → b ∈ H := by
    intro a ha b hab hbA
    rcases hC.cl a ha b hab with h | ⟨t, rfl⟩
    · exact h
    · exact absurd ((memA t).mpr ⟨a, ha, hab.symm⟩) hbA
  have hHA : ∀ a ∈ H, a ∉ A := by
    intro a ha haA
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp haA
    exact hC.off a ha t ht
  have hkT : k ≤ T.card := by
    by_contra hlt
    push Not at hlt
    by_cases hne : T.Nonempty
    · obtain ⟨t, ht⟩ := hne
      have hat := (Finset.mem_filter.mp ht).2
      refine hK A (by omega) H hHA hcl hH (f (t + 1)) ?_ (hC.off _ · (t + 1) rfl)
      intro h
      obtain ⟨z, hz, hzz⟩ := (memA (t + 1)).mp h
      exact G1 hD hC hat z hz hzz
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hA0 : A = ∅ := by rw [hA, hne, Finset.image_empty]
      refine hK A (by rw [hA0]; simp; omega) H hHA hcl hH (f 0) (by rw [hA0]; simp)
        (hC.off _ · 0 rfl)
  set q := T.card with hq
  have hq1 : 1 ≤ q := by omega
  let tt : Fin q → ℕ := fun i => T.orderEmbOfFin hq.symm i
  have htt_inj : Function.Injective tt := (T.orderEmbOfFin hq.symm).injective
  have htt_mem : ∀ i, tt i ∈ T := fun i => T.orderEmbOfFin_mem hq.symm i
  have htt_lt : ∀ i, tt i < c := fun i =>
    Finset.mem_range.mp (Finset.mem_filter.mp (htt_mem i)).1
  obtain ⟨s, hmono, hwrap, hin, hcov⟩ := sort_pos hq1 tt htt_inj htt_lt
  have sT : ∀ j < q, s j ∈ T := fun j hj => by
    obtain ⟨i, hi⟩ := hin j hj; rw [hi]; exact htt_mem i
  have s0le : ∀ j < q, s 0 ≤ s j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact le_rfl
    · exact (hmono 0 j h hj.le).le
  have attS : ∀ j ≤ q, Att G f H (s j) := by
    intro j hj
    rcases Nat.lt_or_ge j q with h | h
    · exact (Finset.mem_filter.mp (sT j h)).2
    · have : j = q := by omega
      subst this
      rw [hwrap]
      have h0 := (Finset.mem_filter.mp (sT 0 (by omega))).2
      obtain ⟨z, hz, hzz⟩ := h0
      exact ⟨z, hz, by rw [hD.per]; exact hzz⟩
  refine ⟨s, q, ⟨by omega, ?_, hwrap, fun i hi => attS i hi.le, ?_⟩, hkT⟩
  · intro i hi
    have hlt := hmono i (i + 1) (by omega) (by omega)
    by_contra hne
    have he : s (i + 1) = s i + 1 := by omega
    obtain ⟨z, hz, hzz⟩ := attS (i + 1) (by omega)
    rw [he] at hzz
    exact G1 hD hC (attS i hi.le) z hz hzz
  · intro t h1 h2 hat
    have hTm : t % c ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hc0), (attmod t).mp hat⟩
    have hr : t % c ∈ Set.range (T.orderEmbOfFin hq.symm) := by
      rw [Finset.range_orderEmbOfFin]; exact hTm
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj, hsj⟩ := hcov i
    have hsj' : s j = t % c := by rw [hsj]; exact hi
    refine ⟨j, hj, ?_⟩
    have hs0j := s0le j hj
    have hsjc : s j < c := Finset.mem_range.mp (Finset.mem_filter.mp (sT j hj)).1
    rcases Nat.lt_or_ge t c with htc | htc
    · rw [Nat.mod_eq_of_lt htc] at hsj'; exact hsj'
    · have : t % c = t - c := by
        rw [Nat.mod_eq_sub_mod htc, Nat.mod_eq_of_lt (by omega)]
      omega

/- ## (D) L1 ⇒ `r + 1 ≤ α` -/

lemma r_succ_le_alpha (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {m : ℕ} (hα : AlphaLe G m) : r + 1 ≤ m := by
  classical
  have hP := hS.toP hD
  obtain ⟨h, hh⟩ := hH
  have hr := hS.two
  set w : ℕ → V := fun i => f (SS c s r (i + 1) - 1) with hw
  set I : Finset V := insert h ((Finset.range r).image w) with hI
  -- w 첨자는 창 [s 0 + 1, s 0 + 1 + c) 안에서 증가
  have hidx : ∀ i < r, s 0 + 1 ≤ SS c s r (i + 1) - 1 ∧ SS c s r (i + 1) - 1 < s 0 + 1 + c := by
    intro i hi
    have a1 := hS.SS_mono (show 1 ≤ i + 1 by omega)
    have a2 := hS.SS_mono (show i + 1 ≤ r by omega)
    have a3 := hS.SS_succ 0
    have e0 : SS c s r 0 = s 0 := hS.SS_zero
    have er : SS c s r r = s 0 + c := by
      have := hS.SS_add_r 0; rw [Nat.zero_add] at this; rw [this, e0]
    rw [e0] at a3
    rw [er] at a2
    rw [Nat.zero_add] at a3
    omega
  have hinj : ∀ i < r, ∀ j < r, w i = w j → i = j := by
    intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := hP.lt (show i + 1 < j + 1 by omega)
      exact hD.ne_of_window (hidx i hi).1 (hidx i hi).2 (hidx j hj).1 (hidx j hj).2
        (by have := hS.SS_succ i; omega) hij
    · have := hP.lt (show j + 1 < i + 1 by omega)
      exact hD.ne_of_window (hidx i hi).1 (hidx i hi).2 (hidx j hj).1 (hidx j hj).2
        (by have := hS.SS_succ j; omega) hij
  have hhw : h ∉ (Finset.range r).image w := by
    intro hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    exact hC.off h hh _ hi
  have hcard : I.card = r + 1 := by
    rw [hI, Finset.card_insert_of_notMem hhw, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj; exact hinj i (by simpa using hi) j (by simpa using hj)
  have hwh : ∀ i, ¬ G.Adj (w i) h := fun i => hP.w_not_adj hD hC i hh
  have hww : ∀ i < r, ∀ j < r, i < j → ¬ G.Adj (w i) (w j) := fun i _ j hj hij =>
    hP.w_w hD hC hij (by omega)
  rw [← hcard]
  refine hα I ?_
  intro x hx y hy hxy
  rw [hI, Finset.mem_insert, Finset.mem_image] at hx hy
  rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
  · exact G.loopless.irrefl _ hxy
  · exact hwh j hxy.symm
  · exact hwh i hxy
  · simp only [Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact hww i hi j hj h' hxy
    · exact G.loopless.irrefl _ hxy
    · exact hww j hj i hi h' hxy.symm

/- ## (E) 구조 정리 -/

theorem structure_of_longest {k : ℕ} (hG : Glob G k) (hD : Cy G c f) (hC : Comp G f H)
    (hH : H.Nonempty) : ∃ s r, AttSeq G f H c s r ∧ r = k ∧ ∀ a, 3 ≤ len c s r a := by
  obtain ⟨s, r, hS, hkr⟩ := attSeq_exists hD hC hH hG.sep (by have := hG.four; omega)
  have hrk : r + 1 ≤ k + 1 := r_succ_le_alpha hD hC hH hS hG.alpha
  have hr : r = k := by omega
  subst hr
  exact ⟨s, r, hS, rfl, fun a => L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a⟩

/- ## (F) 본정리 -/

/- (F1) 쌍 고르기: 예외 아닌 w_j 에서 원문 (α)/(β). -/
lemma pick_pair (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {j : ℕ} (hj : j < r)
    (hW : ¬ ExcW (G := G) (c := c) (f := f) (s := s) (r := r) j) :
    (∃ i k, i < r ∧ k < r ∧ i ≠ k ∧ i ≠ j ∧ k ≠ j ∧
      G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
      G.Adj (pp c f s r i) (pp c f s r k)) ∨
    (∃ i k, i < r ∧ k < r ∧ i ≠ k ∧ k ≠ j ∧
      ¬ G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
      G.Adj (uu c f s r i) (pp c f s r k)) := by
  classical
  have hr4 : 4 ≤ r := hG.four
  have hP := hS.toP hD
  have hlen : ∀ a, 3 ≤ len c s r a := fun a =>
    L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a
  have gap4 : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b h => by
    have := hS.SS_mono h; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b h => by
    have := gap4 a; have := smono (a + 1) b h; omega
  have e0 : SS c s r 0 = s 0 := hS.SS_zero
  have er : SS c s r r = s 0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; rw [this, e0]
  obtain ⟨h0, hh0⟩ := hH
  have hjU : ¬ G.Adj (uu c f s r j) (ww c f s r j) := fun hadj =>
    (L9 hD hC hS hG.alpha hG.tough hG.sep (by omega) j).2.2 (hlen j) (Arc.of_adj hadj)
  let e : ℕ → ℕ := fun a => if a < r then
    (if G.Adj (uu c f s r a) (ww c f s r j) then SS c s r a + 2 else SS c s r a + 1)
    else SS c s r (j + 1) - 1
  have eU : ∀ a < r, ¬ G.Adj (uu c f s r a) (ww c f s r j) → f (e a) = uu c f s r a := by
    intro a ha hn; dsimp only [e]; rw [if_pos ha, if_neg hn]; rfl
  have eP : ∀ a < r, G.Adj (uu c f s r a) (ww c f s r j) → f (e a) = pp c f s r a := by
    intro a ha hn; dsimp only [e]; rw [if_pos ha, if_pos hn]; rfl
  have eW : f (e r) = ww c f s r j := by dsimp only [e]; rw [if_neg (lt_irrefl r)]; rfl
  have ebd : ∀ a < r, SS c s r a + 1 ≤ e a ∧ e a ≤ SS c s r a + 2 := by
    intro a ha; dsimp only [e]; rw [if_pos ha]; split_ifs <;> omega
  have eRv : e r = SS c s r (j + 1) - 1 := by dsimp only [e]; rw [if_neg (lt_irrefl r)]
  have win : ∀ a ≤ r, s 0 + 1 ≤ e a ∧ e a < s 0 + 1 + c := by
    intro a ha
    rcases Nat.lt_or_ge a r with h | h
    · have b := ebd a h
      have := smono 0 a (Nat.zero_le _)
      have := slt a r h
      omega
    · rw [show a = r by omega, eRv]
      have := slt 0 (j + 1) (by omega)
      have := smono (j + 1) r (by omega)
      omega
  have einj : ∀ a ≤ r, ∀ b ≤ r, e a = e b → a = b := by
    intro a ha b hb hab
    by_contra hne
    rcases Nat.lt_or_ge a r with h1 | h1 <;> rcases Nat.lt_or_ge b r with h2 | h2
    · have := ebd a h1; have := ebd b h2
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := slt a b h; omega
      · have := slt b a h; omega
    · rw [show b = r by omega, eRv] at hab
      have := ebd a h1
      rcases Nat.lt_or_ge j a with h | h
      · have := smono (j + 1) a h; omega
      · have := smono a j h; have := gap4 j; omega
    · rw [show a = r by omega, eRv] at hab
      have := ebd b h2
      rcases Nat.lt_or_ge j b with h | h
      · have := smono (j + 1) b h; omega
      · have := smono b j h; have := gap4 j; omega
    · omega
  have finj : ∀ a ≤ r, ∀ b ≤ r, f (e a) = f (e b) → a = b := by
    intro a ha b hb hab
    by_contra hne
    exact hD.ne_of_window (win a ha).1 (win a ha).2 (win b hb).1 (win b hb).2
      (fun h => hne (einj a ha b hb h)) hab
  have hnh : ∀ a ≤ r, ¬ G.Adj (f (e a)) h0 := by
    intro a ha hadj
    rcases Nat.lt_or_ge a r with h | h
    · by_cases hU : G.Adj (uu c f s r a) (ww c f s r j)
      · rw [eP a h hU] at hadj
        have := gap4 a
        exact hP.free a (SS c s r a + 2) (by omega) (by omega) ⟨h0, hh0, hadj⟩
      · rw [eU a h hU] at hadj
        exact G1 hD hC (hS.att_SS hD a) h0 hh0 hadj
    · rw [show a = r by omega, eW] at hadj
      exact hP.w_not_adj hD hC j hh0 hadj
  have uuuu : ∀ a < r, ∀ b < r, a < b → ¬ G.Adj (uu c f s r a) (uu c f s r b) := by
    intro a ha b hb hab hadj
    have h1 := slt a b hab
    have h2 := smono 0 a (Nat.zero_le _)
    have h3 := slt b r hb
    refine L1_succ hD hC (b := SS c s r a) (j := SS c s r b - SS c s r a) (by omega) (by omega)
      (hS.att_SS hD a) ?_ ?_
    · rw [show SS c s r a + (SS c s r b - SS c s r a) = SS c s r b by omega]
      exact hS.att_SS hD b
    · rw [show SS c s r a + (SS c s r b - SS c s r a) = SS c s r b by omega]
      exact Arc.of_adj hadj
  set I : Finset V := insert h0 ((Finset.range (r + 1)).image (fun a => f (e a))) with hI
  have hh0I : h0 ∉ (Finset.range (r + 1)).image (fun a => f (e a)) := by
    intro hm
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
    exact hC.off h0 hh0 _ ha
  have hIcard : I.card = r + 2 := by
    rw [hI, Finset.card_insert_of_notMem hh0I, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact finj a (by simpa [Nat.lt_succ_iff] using ha) b (by simpa [Nat.lt_succ_iff] using hb) hab
  have hex : ∃ x ∈ I, ∃ y ∈ I, G.Adj x y := by
    by_contra hno
    push Not at hno
    have := hG.alpha I hno
    omega
  -- 쌍의 경우 나누기
  have pairs : ∀ a ≤ r, ∀ b ≤ r, G.Adj (f (e a)) (f (e b)) →
      (∃ i k, i < r ∧ k < r ∧ i ≠ k ∧ i ≠ j ∧ k ≠ j ∧
        G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
        G.Adj (pp c f s r i) (pp c f s r k)) ∨
      (∃ i k, i < r ∧ k < r ∧ i ≠ k ∧ k ≠ j ∧
        ¬ G.Adj (uu c f s r i) (ww c f s r j) ∧ G.Adj (uu c f s r k) (ww c f s r j) ∧
        G.Adj (uu c f s r i) (pp c f s r k)) := by
    -- w 쪽 한 끝
    have wcase : ∀ b < r, G.Adj (ww c f s r j) (f (e b)) → False := by
      intro b hb hadj
      by_cases hU : G.Adj (uu c f s r b) (ww c f s r j)
      · rw [eP b hb hU] at hadj
        exact hW ⟨b, hb, by rw [Nat.mod_eq_of_lt hj]; rintro rfl; exact hjU hU, hU, hadj⟩
      · rw [eU b hb hU] at hadj
        exact hU hadj.symm
    intro a ha b hb hab
    rcases Nat.lt_or_ge a r with h1 | h1
    · rcases Nat.lt_or_ge b r with h2 | h2
      · have hne : a ≠ b := by rintro rfl; exact G.loopless.irrefl _ hab
        by_cases hUa : G.Adj (uu c f s r a) (ww c f s r j) <;>
          by_cases hUb : G.Adj (uu c f s r b) (ww c f s r j)
        · left
          rw [eP a h1 hUa, eP b h2 hUb] at hab
          exact ⟨a, b, h1, h2, hne, fun h => hjU (h ▸ hUa), fun h => hjU (h ▸ hUb), hUa, hUb, hab⟩
        · right
          rw [eP a h1 hUa, eU b h2 hUb] at hab
          exact ⟨b, a, h2, h1, hne.symm, fun h => hjU (h ▸ hUa), hUb, hUa, hab.symm⟩
        · right
          rw [eU a h1 hUa, eP b h2 hUb] at hab
          exact ⟨a, b, h1, h2, hne, fun h => hjU (h ▸ hUb), hUa, hUb, hab⟩
        · exfalso
          rw [eU a h1 hUa, eU b h2 hUb] at hab
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact uuuu a h1 b h2 h hab
          · exact uuuu b h2 a h1 h hab.symm
      · rw [show b = r by omega, eW] at hab
        exact (wcase a h1 hab.symm).elim
    · rw [show a = r by omega, eW] at hab
      rcases Nat.lt_or_ge b r with h2 | h2
      · exact (wcase b h2 hab).elim
      · rw [show b = r by omega, eW] at hab
        exact (G.loopless.irrefl _ hab).elim
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  rw [hI, Finset.mem_insert, Finset.mem_image] at hx hy
  rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
  · exact (G.loopless.irrefl _ hxy).elim
  · exact (hnh b (by simpa [Nat.lt_succ_iff] using hb) hxy.symm).elim
  · exact (hnh a (by simpa [Nat.lt_succ_iff] using ha) hxy).elim
  · exact pairs a (by simpa [Nat.lt_succ_iff] using ha) b (by simpa [Nat.lt_succ_iff] using hb) hxy

/- (F4) 회전으로 일반 첨자를 고정판에 넘김. -/
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma names_add_r (hD : Cy G c f) (hS : AttSeq G f H c s r) (x : ℕ) :
    uu c f s r (x + r) = uu c f s r x ∧ ww c f s r (x + r) = ww c f s r x ∧
      pp c f s r (x + r) = pp c f s r x := by
  have e1 := hS.SS_add_r x
  have e2 := hS.SS_add_r (x + 1)
  have hpos := hS.SS_succ x
  refine ⟨?_, ?_, ?_⟩
  · unfold uu; rw [e1, show SS c s r x + c + 1 = SS c s r x + 1 + c by omega, hD.per]
  · unfold ww; rw [show x + r + 1 = x + 1 + r by omega, e2,
      show SS c s r (x + 1) + c - 1 = SS c s r (x + 1) - 1 + c by omega, hD.per]
  · unfold pp; rw [e1, show SS c s r x + c + 2 = SS c s r x + 2 + c by omega, hD.per]

lemma names_rot (hD : Cy G c f) (hS : AttSeq G f H c s r) {a x m : ℕ}
    (hm : a + m = x ∨ a + m = x + r) :
    uu c (rotf f (SS c s r a)) (rots c s r a) r m = uu c f s r x ∧
    ww c (rotf f (SS c s r a)) (rots c s r a) r m = ww c f s r x ∧
    pp c (rotf f (SS c s r a)) (rots c s r a) r m = pp c f s r x := by
  rw [uu_rot hS, ww_rot hS, pp_rot hS]
  rcases hm with h | h
  · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rw [h]; exact names_add_r hD hS x

/- ## (G) 잎 변환 -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H1.R1.H4.lean (via LTS Wiki)
theorem exists_longest_cycle {W : Type*} [Fintype W] (K : SimpleGraph W)
    (has : ∃ a, ∃ C : K.Walk a a, C.IsCycle) :
    ∃ a, ∃ C : K.Walk a a, C.IsCycle ∧ ∀ b (Q : K.Walk b b), Q.IsCycle → Q.length ≤ C.length := by
  classical
  have bounded {b} (Q : K.Walk b b) (hQ : Q.IsCycle) : Q.length ≤ Fintype.card W := by
    have h := hQ.support_nodup.length_le_card
    rw [List.length_tail, Q.length_support] at h
    omega
  let Good (m : ℕ) := ∃ a, ∃ C : K.Walk a a, C.IsCycle ∧ C.length = m
  obtain ⟨b, Q, hQ⟩ := has
  have init : Good Q.length := ⟨b, Q, hQ, rfl⟩
  obtain ⟨a, C, hC, sz⟩ := Nat.findGreatest_spec (bounded Q hQ) init
  refine ⟨a, C, hC, ?_⟩
  intro u p hp
  rw [sz]
  exact Nat.le_findGreatest (bounded p hp) (show Good p.length from ⟨u, p, hp, rfl⟩)

section leafconv
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1

omit [DecidableRel G.Adj] in
/-- κ 이하 삭제 연결성에서 `KSep`. -/
lemma ksep_of_vc : KSep G (vertexConnectivity G) := by
  intro S hS X hXS hXcl hXne y hyS hyX
  obtain ⟨x, hx⟩ := hXne
  have hconn := connected_of_card_lt_vertexConnectivity (G := G) S (by omega)
  obtain ⟨w⟩ := hconn.preconnected ⟨x, hXS x hx⟩ ⟨y, hyS⟩
  have key : ∀ (p q : ((S : Set V)ᶜ : Set V)) (w : (G.induce ((S : Set V)ᶜ)).Walk p q),
      p.1 ∈ X → q.1 ∈ X := by
    intro p q w
    induction w with
    | nil => exact id
    | @cons p0 p1 q h w ih =>
      intro hp
      exact ih (hXcl _ hp _ h (fun h' => p1.2 h'))
  exact hyX (key _ _ w hx)

omit [DecidableRel G.Adj] in
lemma vc_le_card : vertexConnectivity G + 1 ≤ Fintype.card V ∨ vertexConnectivity G = 0 := by
  classical
  unfold vertexConnectivity
  split_ifs with h
  · right; rfl
  · left
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := Fintype.card V - 1) (by simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (b := Fintype.card V - 1)
      (csInf_le' ⟨S, hS, Or.inr hS⟩) (by omega))

omit [DecidableRel G.Adj] in
lemma alphaLe_of_indepNum {m : ℕ} (h : G.indepNum ≤ m) : AlphaLe G m := by
  intro I hI
  refine le_trans (SimpleGraph.IsIndepSet.card_le_indepNum ?_) h
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy _
  exact hI x hx y hy

omit [DecidableRel G.Adj] in
lemma tough1_of_card
    (ht : ∀ U : Finset V, 2 ≤ Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) : Tough1 G := by
  intro T hT Xs hne hdT hdis hcl
  classical
  have pick : ∀ i, ∃ x, x ∈ Xs i := fun i => hne i
  choose x hx using pick
  have hxT : ∀ i, x i ∉ T := fun i h => Finset.disjoint_left.mp (hdT i) (hx i) h
  let F : Fin (T.card + 1) → (G.induce ((T : Set V)ᶜ)).ConnectedComponent :=
    fun i => (G.induce ((T : Set V)ᶜ)).connectedComponentMk ⟨x i, hxT i⟩
  have key : ∀ (i : Fin (T.card + 1)) (p q : ((T : Set V)ᶜ : Set V))
      (w : (G.induce ((T : Set V)ᶜ)).Walk p q), p.1 ∈ Xs i → q.1 ∈ Xs i := by
    intro i p q w
    induction w with
    | nil => exact id
    | @cons p0 p1 q h w ih =>
      intro hp
      exact ih (hcl i _ hp _ h (fun h' => p1.2 h'))
  have hF : Function.Injective F := by
    intro i j hij
    by_contra hne'
    have hr := SimpleGraph.ConnectedComponent.exact hij
    obtain ⟨w⟩ := hr
    have := key i _ _ w (hx i)
    exact Finset.disjoint_left.mp (hdis i j hne') this (hx j)
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have h2 : 2 ≤ T.card + 1 := by have := hT.card_pos; omega
  have := ht T (le_trans h2 hcard)
  omega

omit [DecidableRel G.Adj] in
lemma exists_cycle (hk : 2 ≤ vertexConnectivity G) (hn : 4 ≤ Fintype.card V) :
    ∃ a, ∃ C : G.Walk a a, C.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hconn : G.Connected := by
    have h : (G.induce (((∅ : Finset V) : Set V)ᶜ)).Connected :=
      connected_of_card_lt_vertexConnectivity (G := G) ∅ (by rw [Finset.card_empty]; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h
    exact (G.induceUnivIso.connected_iff).mp h
  have hacyc : G.IsAcyclic := fun v c hc => hno v c hc
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := (SimpleGraph.IsTree.mk hconn hacyc).exists_vert_degree_one_of_nontrivial
  set S := G.neighborFinset v with hS
  have hScard : S.card = 1 := by rw [hS, SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hcon := connected_of_card_lt_vertexConnectivity (G := G) S (by omega)
  have hvS : v ∉ S := by rw [hS, SimpleGraph.mem_neighborFinset]; exact G.loopless.irrefl v
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert v S := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset V) ⊆ insert v S := fun z _ => hall z
    have := Finset.card_le_card this
    rw [Finset.card_univ, Finset.card_insert_of_notMem hvS, hScard] at this
    omega
  rw [Finset.mem_insert, not_or] at hw
  obtain ⟨p⟩ := hcon.preconnected ⟨v, by simpa using hvS⟩ ⟨w, by simpa using hw.2⟩
  cases p with
  | nil => exact hw.1 rfl
  | @cons _ u _ h _ =>
    have hu := u.2
    have : u.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v u.1).mpr h
    exact hu (Finset.mem_coe.mpr this)

end leafconv

end OMA.BJ

/- ===== OursBJCore ===== -/
/-!
# BJ 본정리 (I): 새 최장 순환 C' 위의 성분 H' (leaf189)

C' 는 C 에서 u₀ 만 빼고 H 의 한 점 h 를 더한 최장 순환(함수 g 로 표현).
H' = u₀ 를 포함하는 G − C' 의 성분. H' 의 C'-이웃은 r − 1 개 이하라는 셈에서
(κ = r 에 모순) 호 B : u₀ → w_{r−2} 를 얻는다 (L11).
-/


namespace OMA.BJ
open SimpleGraph OMA.BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : ℕ} {f : ℕ → V} {H : Finset V} {s : ℕ → ℕ} {r : ℕ}

/-! ## 목록 조각 도구 -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma at_of_split (x0 : V) {l L1 L2 : List V} {x : V} (h : l = L1 ++ x :: L2) :
    cycF l x0 L1.length = x := by
  subst h
  unfold cycF
  have hl : L1.length < (L1 ++ x :: L2).length := by simp
  rw [Nat.mod_eq_of_lt hl, List.getD_eq_getElem _ _ hl, List.getElem_append_right (by omega)]
  simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma consec_of_split (x0 : V) {l L1 L2 : List V} {x y : V} (h : l = L1 ++ x :: y :: L2) :
    cycF l x0 L1.length = x ∧ cycF l x0 (L1.length + 1) = y := by
  refine ⟨at_of_split x0 h, ?_⟩
  have h' : l = (L1 ++ [x]) ++ y :: L2 := by rw [h]; simp
  have := at_of_split x0 h'
  simpa using this

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma up_split (a k t : ℕ) (h1 : a ≤ t) (h2 : t + 2 ≤ a + k) :
    up f a k = up f a (t - a) ++ f t :: f (t + 1) :: up f (t + 2) (a + k - t - 2) := by
  unfold up
  rw [rsplit (t - a) (show k = (t - a) + (a + k - t) by omega) (show t = a + (t - a) by omega),
    List.map_append]
  congr 1
  rw [show a + k - t = (a + k - t - 2) + 1 + 1 by omega, List.range'_succ, List.range'_succ]
  simp [Nat.add_assoc]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma dn_split (a k t : ℕ) (h1 : a ≤ t) (h2 : t + 2 ≤ a + k) :
    dn f a k = dn f (t + 2) (a + k - t - 2) ++ f (t + 1) :: f t :: dn f a (t - a) := by
  have := up_split (f := f) a k t h1 h2
  unfold dn
  change (up f a k).reverse = (up f (t + 2) (a + k - t - 2)).reverse ++ f (t + 1) :: f t ::
    (up f a (t - a)).reverse
  rw [this]
  simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_up {a k : ℕ} {y : V} : y ∈ up f a k ↔ ∃ t, a ≤ t ∧ t < a + k ∧ f t = y := by
  unfold up; simp [List.mem_map, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨a + i, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_dn {a k : ℕ} {y : V} : y ∈ dn f a k ↔ ∃ t, a ≤ t ∧ t < a + k ∧ f t = y := by
  unfold dn; rw [List.mem_reverse]; exact mem_up

omit [DecidableRel G.Adj] in
/-- 호의 내부가 C' 밖이면 그 내부는 u₀ 의 성분 안이고, 끝점은 성분과 이웃한다. -/
lemma arc_att {g : ℕ → V} {u y : V} {A : List V} (hu : ∀ n, g n ≠ u) (hA : ArcL G f H u y A)
    (hoff : ∀ z ∈ A, ∀ n, g n ≠ z) : ∃ z ∈ compSet G g u, G.Adj y z := by
  classical
  obtain ⟨hC', hu'⟩ := comp_of (G := G) (f := g) hu
  -- 사슬을 따라 성분 안
  have key : ∀ (B : List V) (x : V), x ∈ compSet G g u → (x :: (B ++ [y])).IsChain G.Adj →
      (∀ z ∈ B, ∀ n, g n ≠ z) → ∃ z ∈ compSet G g u, G.Adj y z := by
    intro B
    induction B with
    | nil =>
      intro x hx hch _
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton] at hch
      exact ⟨x, hx, hch.1.symm⟩
    | cons b B ih =>
      intro x hx hch hoff'
      rw [List.cons_append, List.isChain_cons_cons] at hch
      have hb : b ∈ compSet G g u := by
        rcases hC'.cl x hx b hch.1 with h | ⟨n, hn⟩
        · exact h
        · exact absurd hn (hoff' b (by simp) n)
      exact ih b hb hch.2 (fun z hz => hoff' z (by simp [hz]))
  exact key A u hu' hA.2.2 hoff

/-- 최장 순환의 두 부착 위치는 4 이상 떨어진다 (L13 의 결과). -/
lemma gap4 {k : ℕ} (hG : Glob G k) {g : ℕ → V} {K : Finset V} (hD : Cy G c g)
    (hC : Comp G g K) (hK : K.Nonempty) {t d : ℕ} (ht : Att G g K t) (htd : Att G g K (t + d))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : False := by
  obtain ⟨s', r', hS, -, hlen⟩ := structure_of_longest hG hD hC hK
  have hc := hD.three
  have ht' := att_add_mul hD ht (s' 0)
  have htd' := att_add_mul hD htd (s' 0)
  have hge : s' 0 ≤ t + c * s' 0 := by nlinarith
  obtain ⟨a, ha⟩ := hS.exists_SS hD hge ht'
  obtain ⟨b, hb⟩ := hS.exists_SS hD (by omega) htd'
  have hab : a < b := by
    by_contra h; push Not at h
    have := hS.SS_mono h; omega
  have g4 : SS c s' r' a + 4 ≤ SS c s' r' (a + 1) := by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have := hS.SS_mono (show a + 1 ≤ b by omega)
  omega

/-- H' 의 점에서 C' 의 점 y 로 가는 변이 있으면, y 는 H 밖이고 u₀ 에서 y 로 가는 호가 있다. -/
lemma comp_arc (hD : Cy G c f) (hC : Comp G f H) {S0 : ℕ} (hS0 : Att G f H S0) {g : ℕ → V}
    (hgC : ∀ t, f t ≠ f (S0 + 1) → ∃ n, g n = f t)
    {z y : V} (hz : z ∈ compSet G g (f (S0 + 1))) (hzy : G.Adj z y) :
    y ∉ H ∧ Arc G f H (f (S0 + 1)) y := by
  classical
  set u0 := f (S0 + 1) with hu0
  obtain ⟨p, hp⟩ := mem_compSet.mp hz
  -- C' 밖이면서 C 위에 있으면 u₀
  have offC : ∀ w, (∀ n, g n ≠ w) → ∀ t, f t = w → w = u0 := by
    intro w hw t ht
    by_contra hne
    obtain ⟨n, hn⟩ := hgC t (by rw [ht]; exact hne)
    exact hw n (hn.trans ht)
  have u0H : ∀ x ∈ H, ¬ G.Adj u0 x := fun x hx h => G1 hD hC hS0 x hx h
  -- 걸음 전체가 H 밖
  have walkOff : ∀ (a b : V) (w : G.Walk a b), a ∉ H → (∀ v ∈ w.support, ∀ n, g n ≠ v) →
      ∀ v ∈ w.support, v ∉ H := by
    intro a b w
    induction w with
    | nil => intro ha _ v hv; simp at hv; subst hv; exact ha
    | @cons a a' b hadj w ih =>
      intro ha hoff v hv
      have ha' : a' ∉ H := by
        intro ha'H
        rcases hC.cl a' ha'H a hadj.symm with h | ⟨t, ht⟩
        · exact ha h
        · have := offC a (hoff a (by simp)) t ht
          rw [this] at hadj
          exact u0H a' ha'H hadj
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ha
      · exact ih ha' (fun v hv => hoff v (by simp [hv])) v hv
  have u0notH : u0 ∉ H := fun h => hC.off u0 h (S0 + 1) rfl
  have pOff := walkOff _ _ p u0notH hp
  have hzH : z ∉ H := pOff z p.end_mem_support
  have hzC : ∀ n, g n ≠ z := hp z p.end_mem_support
  have yH : y ∈ H → False := by
    intro hyH
    rcases hC.cl y hyH z hzy.symm with h | ⟨t, ht⟩
    · exact hzH h
    · have := offC z hzC t ht
      rw [this] at hzy
      exact u0H y hyH hzy
  refine ⟨fun h => yH h, ?_⟩
  -- 경로로 바꿔 호를 만든다
  set q := p.bypass with hq
  have hqsub : q.support ⊆ p.support := Walk.support_bypass_subset_support p
  have hqnd : q.support.Nodup := (Walk.bypass_isPath p).support_nodup
  refine ⟨q.support.tail, hqnd.sublist (List.tail_sublist _), ?_, ?_⟩
  · intro w hw
    have hwq : w ∈ q.support := List.mem_of_mem_tail hw
    refine ⟨fun t ht => ?_, pOff w (hqsub hwq)⟩
    have := offC w (hp w (hqsub hwq)) t ht
    -- w = u₀ 는 꼬리에 없다
    rw [← q.cons_tail_support] at hqnd
    exact (List.nodup_cons.mp hqnd).1 (this ▸ hw)
  · have hch : q.support.IsChain G.Adj := q.isChain_adj_support
    rw [← q.cons_tail_support] at hch
    have : (u0 :: (q.support.tail ++ [y])) = (u0 :: q.support.tail) ++ [y] := rfl
    rw [this]
    refine List.IsChain.append hch (List.isChain_singleton y) ?_
    intro a ha b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    rw [q.cons_tail_support, List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
      Walk.getLast_support] at ha
    simp only [Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact hzy

/-- 새 순환 C' 의 기본 사실: 첨자 목록 I 가 [S0+2, S0+c] 를 정확히 덮으면 H 경로 X 는 한 점이고
C' 는 최장 순환이며 C 에서 u₀ 만 빼고 그 점을 더한 것이다. -/
lemma cprime_facts (hD : Cy G c f) (hC : Comp G f H) {S0 : ℕ} {l X : List V} {I : List ℕ}
    (hperm : l.Perm (X ++ I.map f)) (hcl : CL G l) (hXnd : X.Nodup) (hXH : ∀ x ∈ X, x ∈ H)
    (hXne : X ≠ []) (hIw : ∀ i ∈ I, S0 + 2 ≤ i ∧ i ≤ S0 + c) (hInd : I.Nodup)
    (hIcov : ∀ t, S0 + 2 ≤ t → t ≤ S0 + c → t ∈ I) (x0 : V) :
    ∃ h ∈ H, X = [h] ∧ l.length = c ∧ Cy G c (cycF l x0) ∧
      (∀ t, f t ≠ f (S0 + 1) → ∃ n, cycF l x0 n = f t) ∧ (∀ n, cycF l x0 n ≠ f (S0 + 1)) ∧
      (∀ n, cycF l x0 n = h ∨ ∃ t, f t = cycF l x0 n) ∧ (∃ n, cycF l x0 n = h) := by
  classical
  have hc := hD.three
  have hXoff : ∀ x ∈ X, ∀ t, f t ≠ x := fun x hx t ht => hC.off x (hXH x hx) t ht
  have hIw' : ∀ i ∈ I, S0 + 2 ≤ i ∧ i < S0 + 2 + c := fun i hi => by
    have := hIw i hi; omega
  -- I 의 길이
  have hIlen : I.length = c - 1 := by
    have e : I.toFinset = Finset.Icc (S0 + 2) (S0 + c) := by
      ext t; simp only [List.mem_toFinset, Finset.mem_Icc]
      exact ⟨fun h => hIw t h, fun h => hIcov t h.1 h.2⟩
    have := List.toFinset_card_of_nodup hInd
    rw [e, Nat.card_Icc] at this
    omega
  have hnd : l.Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hXnd, nodup_map_window hD I (S0 + 2) hIw' hInd, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact hXoff x hx i hxy.symm
  have hrr := reroute hD l X I (S0 + 2) hperm hcl hXnd hXoff hIw' hInd
  have hXlen : X.length = 1 := by
    have := List.length_pos_iff.mpr hXne; omega
  obtain ⟨h, hX⟩ : ∃ h, X = [h] := by
    match X, hXlen with
    | [h], _ => exact ⟨h, rfl⟩
  have hh : h ∈ H := hXH h (by simp [hX])
  have hllen : l.length = c := by
    rw [hperm.length_eq, List.length_append, List.length_map, hIlen, hXlen]; omega
  have hmem : ∀ y, y ∈ l ↔ y = h ∨ ∃ t, S0 + 2 ≤ t ∧ t ≤ S0 + c ∧ f t = y := by
    intro y
    rw [hperm.mem_iff, List.mem_append, hX, List.mem_singleton, List.mem_map]
    constructor
    · rintro (h' | ⟨t, ht, rfl⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨t, (hIw t ht).1, (hIw t ht).2, rfl⟩
    · rintro (h' | ⟨t, h1, h2, rfl⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨t, hIcov t h1 h2, rfl⟩
  have hpos : 0 < l.length := by omega
  have hg : Cy G c (cycF l x0) := by
    have := cy_ofList l x0 hnd hcl (by omega) (fun l' hnd' hcl' => by
      rw [hllen]; exact hD.long l' hnd' hcl')
    rwa [hllen] at this
  have gmem : ∀ n, cycF l x0 n ∈ l := fun n => (cycF_mem l x0 hpos _).mp ⟨n, rfl⟩
  refine ⟨h, hh, hX, hllen, hg, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t', h1, h2, h3⟩ := hD.exists_window S0 t
    have : t' ≠ S0 + 1 := by rintro rfl; exact ht h3.symm
    exact (cycF_mem l x0 hpos _).mpr ((hmem _).mpr (Or.inr ⟨t', by omega, h2, h3⟩))
  · intro n hn
    rcases (hmem _).mp (gmem n) with h' | ⟨t, h1, h2, h3⟩
    · rw [h'] at hn; exact hC.off h hh (S0 + 1) hn.symm
    · rw [← h3] at hn
      exact hD.ne_of_window (b := S0 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) hn
  · intro n
    rcases (hmem _).mp (gmem n) with h' | ⟨t, -, -, h3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨t, h3⟩
  · exact (cycF_mem l x0 hpos h).mpr ((hmem h).mpr (Or.inl rfl))

/-- **원문 (I).** C' (함수 g) 가 C 에서 u₀ 만 빼고 h 하나를 더한 최장 순환이고, C 의 이웃 쌍 중
`kept` 인 것은 C' 에서도 이웃이면, 호 B : u₀ → w_{r−2} 가 있다. -/
theorem partI (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    {h : V} (hh : h ∈ H) {g : ℕ → V} (hg : Cy G c g)
    (hgC : ∀ t, f t ≠ uu c f s r 0 → ∃ n, g n = f t)
    (hgu : ∀ n, g n ≠ uu c f s r 0)
    (hgsub : ∀ n, g n = h ∨ ∃ t, f t = g n)
    (hgh : ∃ n, g n = h)
    (kept : ℕ → Prop)
    (hcons : ∀ t, SS c s r 0 + 2 ≤ t → t + 1 ≤ SS c s r 0 + c → kept t →
      ∃ n, (g n = f t ∧ g (n + 1) = f (t + 1)) ∨ (g n = f (t + 1) ∧ g (n + 1) = f t))
    (hk0 : ∀ t, SS c s r 0 + 2 ≤ t → t < SS c s r 1 → kept t)
    (hkr : kept (SS c s r r - 1))
    (hkm : ∀ m, 1 ≤ m → m + 3 ≤ r → ∀ t, SS c s r m < t → t + 1 ≤ SS c s r (m + 1) →
      ¬ kept t → ¬ Arc G f H (uu c f s r 0) (f t) ∨ ¬ Arc G f H (uu c f s r 0) (f (t + 1))) :
    Arc G f H (uu c f s r 0) (ww c f s r (r - 2)) := by
  classical
  have hr4 : 4 ≤ r := hG.four
  have hP := hS.toP hD
  have hlen : ∀ a, 3 ≤ len c s r a := fun a =>
    L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  have hu0 : uu c f s r 0 = f (S0 + 1) := rfl
  have att0 : Att G f H S0 := hS.att_SS hD 0
  have hgC' : ∀ t, f t ≠ f (S0 + 1) → ∃ n, g n = f t := fun t ht => hgC t (by rw [hu0]; exact ht)
  rw [hu0] at hgu hkm ⊢
  obtain ⟨hC', hu'⟩ := comp_of (G := G) (f := g) (x := f (S0 + 1)) hgu
  set H' := compSet G g (f (S0 + 1)) with hH'
  let A : V → Prop := fun y => ∃ z ∈ H', G.Adj y z
  have G1' : ∀ n, A (g n) → A (g (n + 1)) → False := by
    rintro n ⟨z, hz, hnz⟩ ⟨z', hz', hnz'⟩
    exact G1 hg hC' ⟨z, hz, hnz⟩ z' hz' hnz'
  have consec : ∀ t, S0 + 2 ≤ t → t + 1 ≤ S0 + c → kept t → A (f t) → A (f (t + 1)) → False := by
    intro t ht1 ht2 hk ha hb
    obtain ⟨n, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hcons t ht1 ht2 hk
    · exact G1' n (e1 ▸ ha) (e2 ▸ hb)
    · exact G1' n (e1 ▸ hb) (e2 ▸ ha)
  have S1 : ∀ y, A y → y ∉ H ∧ Arc G f H (f (S0 + 1)) y := by
    rintro y ⟨z, hz, hyz⟩
    exact comp_arc hD hC att0 hgC' hz hyz.symm
  have adj0 : G.Adj (f (S0 + c)) (f (S0 + 1)) := by
    have := hD.adj (S0 + c); rwa [show S0 + c + 1 = S0 + 1 + c by omega, hD.per (S0 + 1)] at this
  have Av0 : A (f (S0 + c)) := ⟨f (S0 + 1), hu', adj0⟩
  by_contra hB
  have hnoArc : ∀ t, SS c s r (r - 2) < t → t ≤ SS c s r (r - 1) →
      ¬ Arc G f H (f (S0 + 1)) (f t) := by
    intro t h1 h2 ha
    apply hB
    have := L11 hD hC hS hG.alpha hG.tough hG.sep (by omega) (a := 0)
      ⟨t, by rw [Nat.zero_add]; exact h1, by rw [Nat.zero_add]; exact h2, ha⟩
    rw [Nat.zero_add] at this
    exact this
  -- 구간 번호
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ, φ = fun t => Nat.findGreatest (fun m => SS c s r m < t) (r - 1) :=
    ⟨_, rfl⟩
  have hφ : ∀ t, S0 < t → t ≤ S0 + c →
      φ t ≤ r - 1 ∧ SS c s r (φ t) < t ∧ t ≤ SS c s r (φ t + 1) := by
    intro t h1 h2
    obtain ⟨F, hF⟩ : ∃ F, F = Nat.findGreatest (fun m => SS c s r m < t) (r - 1) := ⟨_, rfl⟩
    have e : φ t = F := by rw [hφdef, hF]
    rw [e]
    have hle : F ≤ r - 1 := hF ▸ Nat.findGreatest_le _
    have hspec : SS c s r F < t :=
      hF ▸ Nat.findGreatest_spec (P := fun m => SS c s r m < t) (m := 0) (Nat.zero_le _) h1
    have hmax : ∀ m, m ≤ r - 1 → SS c s r m < t → m ≤ F := fun m hm hp =>
      hF ▸ Nat.le_findGreatest (P := fun m => SS c s r m < t) hm hp
    refine ⟨hle, hspec, ?_⟩
    by_contra hlt; push Not at hlt
    rcases Nat.lt_or_ge (F + 1) r with hh1 | hh1
    · have := hmax (F + 1) (by omega) hlt
      omega
    · have e2 : F + 1 = r := by omega
      rw [e2, er] at hlt; omega
  let T : Finset ℕ := (Finset.Ioc S0 (S0 + c)).filter (fun t => A (f t) ∧ f t ≠ f (S0 + 1))
  have memT : ∀ t ∈ T, S0 < t ∧ t ≤ S0 + c ∧ A (f t) ∧ f t ≠ f (S0 + 1) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨h3, h4⟩ := Finset.mem_Ioc.mp h1
    exact ⟨h3, h4, h2⟩
  have tne1 : ∀ t ∈ T, t ≠ S0 + 1 := by
    intro t ht he; exact (memT t ht).2.2.2 (by rw [he])
  have arcT : ∀ t ∈ T, Arc G f H (f (S0 + 1)) (f t) := fun t ht => (S1 _ (memT t ht).2.2.1).2
  -- 구간 0: 오직 p₀
  have c1 : ∀ t ∈ T, φ t = 0 → t = S0 + 2 := by
    intro t ht h0
    obtain ⟨h1, h2, hA, -⟩ := memT t ht
    obtain ⟨-, -, h3⟩ := hφ t h1 h2
    rw [h0, Nat.zero_add] at h3
    have h1' := tne1 t ht
    by_contra hne
    have ht3 : S0 + 3 ≤ t := by omega
    have g01 := gap 0
    rw [Nat.zero_add] at g01
    have hmh : ¬ G.Adj (f (t - 1)) h := fun hadj =>
      hP.free 0 (t - 1) (by omega) (by simp only [Nat.zero_add]; omega) ⟨h, hh, hadj⟩
    have hmU : ∀ j, 1 ≤ j → j ≤ r → f (t - 1) ≠ f (SS c s r j + 1) := by
      intro j hj1 hjr
      have a1 := smono 1 j hj1
      have a2 := smono j r hjr
      exact hD.ne_of_window (b := S0 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨j, hj1, hjr, hadj⟩ :=
      exists_u_adj hD hC hP (AlphaLe.toP hG.alpha) hh hmh hmU
    rcases Nat.lt_or_ge j r with hjr' | hjr'
    · have a1 := smono 1 j hj1
      have a2 := slt j r hjr'
      refine L2_UU hD hC (a := t - 1) (p := SS c s r j) (q := SS c s r r) (by omega) (by omega)
        (by omega) (hS.att_SS hD j) (hS.att_SS hD r) (Arc.of_adj hadj.symm) ?_
      rw [er, show S0 + c + 1 = S0 + 1 + c by omega, hD.per, show t - 1 + 1 = t by omega]
      exact arcT t ht
    · have hj : j = r := by omega
      rw [hj, er, show S0 + c + 1 = S0 + 1 + c by omega, hD.per] at hadj
      have hk := hk0 (t - 1) (by omega) (by omega)
      have := consec (t - 1) (by omega) (by omega) hk ⟨f (S0 + 1), hu', hadj⟩
      rw [show t - 1 + 1 = t by omega] at this
      exact this hA
  -- 구간 r-1: 오직 v₀
  have c2 : ∀ t ∈ T, φ t = r - 1 → t = S0 + c := by
    intro t ht hr1
    obtain ⟨h1, h2, hA, -⟩ := memT t ht
    obtain ⟨-, h3, -⟩ := hφ t h1 h2
    rw [hr1] at h3
    by_contra hne
    have hlt : t < S0 + c := by omega
    have := L10 hD hC hS hG.alpha (a := 0) (j := r - 1) (t := t) (t' := S0 + c) (by omega)
      (by omega) (by rw [Nat.zero_add]; exact h3) hlt
      (by rw [Nat.zero_add, show r - 1 + 1 = r by omega, er]) (arcT t ht) (Arc.of_adj adj0.symm)
    have e := this.1
    have hk : kept t := by
      have := hkr; rw [er, show S0 + c - 1 = t by omega] at this; exact this
    have hS1 := hS.SS_succ (r - 1)
    rw [show r - 1 + 1 = r by omega, er] at hS1
    have hS0r := slt 0 (r - 1) (by omega)
    exact consec t (by omega) (by omega) hk hA (by rw [← e]; exact Av0)
  -- 단사
  have inj : Set.InjOn φ T := by
    intro t1 ht1 t2 ht2 he
    by_contra hne
    have key : ∀ t1 ∈ T, ∀ t2 ∈ T, φ t1 = φ t2 → t1 < t2 → False := by
      intro t1 ht1 t2 ht2 he hlt
      obtain ⟨a1, a2, hA1, -⟩ := memT t1 ht1
      obtain ⟨b1, b2, hA2, -⟩ := memT t2 ht2
      obtain ⟨p1, p2, p3⟩ := hφ t1 a1 a2
      obtain ⟨q1, q2, q3⟩ := hφ t2 b1 b2
      set m := φ t1 with hm
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · have e1 := c1 t1 ht1 (by rw [← hm]; exact hm0)
        have e2 := c1 t2 ht2 (by rw [← he]; exact hm0)
        omega
      rcases Nat.lt_or_ge m (r - 2) with hmr | hmr
      · -- 1 ≤ m ≤ r-3
        rw [← he] at q2 q3
        have := L10 hD hC hS hG.alpha (a := 0) (j := m) (t := t1) (t' := t2) (by omega)
          (by omega) (by rw [Nat.zero_add]; exact p2) hlt (by rw [Nat.zero_add]; exact q3)
          (arcT t1 ht1) (arcT t2 ht2)
        have e := this.1
        by_cases hk : kept t1
        · have := smono 1 m hm0
          have := gap 0
          have := smono (m + 1) r (by omega)
          rw [Nat.zero_add] at *
          exact consec t1 (by omega) (by omega) hk hA1 (by rw [← e]; exact hA2)
        · rcases hkm m hm0 (by omega) t1 p2 (by omega) hk with h | h
          · exact h (arcT t1 ht1)
          · exact h (by rw [← e]; exact arcT t2 ht2)
      rcases Nat.lt_or_ge m (r - 1) with hmr' | hmr'
      · -- m = r-2: 호 없음
        have hm2 : m = r - 2 := by omega
        rw [hm2] at p2 p3
        exact hnoArc t1 p2 (by rw [show r - 2 + 1 = r - 1 by omega] at p3; exact p3) (arcT t1 ht1)
      · have e1 := c2 t1 ht1 (by rw [← hm]; omega)
        have e2 := c2 t2 ht2 (by rw [← he]; omega)
        omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key t1 ht1 t2 ht2 he hlt
    · exact key t2 ht2 t1 ht1 he.symm hlt
  have maps : Set.MapsTo φ T ((Finset.range r).erase (r - 2)) := by
    intro t ht
    obtain ⟨h1, h2, -, -⟩ := memT t ht
    obtain ⟨p1, p2, p3⟩ := hφ t h1 h2
    simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
      Set.mem_singleton_iff]
    refine ⟨by omega, fun he => ?_⟩
    rw [he] at p2 p3
    exact hnoArc t p2 (by rw [show r - 2 + 1 = r - 1 by omega] at p3; exact p3) (arcT t ht)
  have hTcard : T.card ≤ r - 1 := by
    have := Finset.card_le_card_of_injOn φ maps inj
    rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range] at this
    exact this
  -- 분리집합
  let Sset : Finset V := Finset.univ.filter (fun y => (∃ n, g n = y) ∧ A y)
  have hSsub : Sset ⊆ T.image f := by
    intro y hy
    obtain ⟨⟨n, hn⟩, hA⟩ := (Finset.mem_filter.mp hy).2
    rcases hgsub n with he | ⟨t, ht⟩
    · exact absurd (by rw [← hn, he]; exact hh) (S1 y hA).1
    · obtain ⟨t', h1, h2, h3⟩ := hD.exists_window S0 t
      refine Finset.mem_image.mpr ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, ?_, ?_⟩, ?_⟩
      · rw [h3, ht, hn]; exact hA
      · rw [h3, ht, hn, ← hn]; exact hgu n
      · rw [h3, ht, hn]
  have hScard : Sset.card ≤ r - 1 :=
    (Finset.card_le_card hSsub).trans (Finset.card_image_le.trans hTcard)
  obtain ⟨nh, hnh⟩ := hgh
  refine hG.sep Sset (by omega) H' ?_ ?_ ⟨_, hu'⟩ h ?_ ?_
  · intro a ha haS
    obtain ⟨⟨n, hn⟩, -⟩ := (Finset.mem_filter.mp haS).2
    exact hC'.off a ha n hn
  · intro a ha b hab hbS
    rcases hC'.cl a ha b hab with hb | ⟨n, hn⟩
    · exact hb
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n, hn⟩, a, ha, hab.symm⟩) hbS
  · intro hS'
    exact (S1 h (Finset.mem_filter.mp hS').2.2).1 hh
  · intro hH''
    exact hC'.off h hH'' nh hnh

/-- 원문 (III) 첫 경우 (i ≤ r−2): C[v_{r−1}, u₀] · B · C⁻[w_{r−2}, p_i] · C[p₀, w_j] ·
C⁻[u_i, v_{j+1}] · H(v_{j+1} → v_{r−1}) 이 C 보다 길다. -/
lemma long1 (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    (hlen : ∀ a, 3 ≤ len c s r a) {i j : ℕ} (hj0 : 0 < j) (hji : j < i) (hir : i + 2 ≤ r)
    (h2 : G.Adj (uu c f s r i) (ww c f s r j)) (h3 : G.Adj (pp c f s r i) (pp c f s r 0))
    (hB : Arc G f H (uu c f s r 0) (ww c f s r (r - 2))) : False := by
  classical
  have hc := hD.three
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  set Si := SS c s r i with hSi
  set Sj := SS c s r (j + 1) with hSj
  set Sr := SS c s r (r - 1) with hSr
  have a1 := slt 0 (j + 1) (by omega)
  have a2 := smono (j + 1) i (by omega)
  have a3 := slt i (r - 1) (by omega)
  have a4 := slt (r - 1) r (by omega)
  rw [er] at a4
  obtain ⟨Bint, hBint⟩ := hB
  have hB' : ArcL G f H (f (S0 + 1)) (f (Sr - 1)) Bint := by
    have e : ww c f s r (r - 2) = f (Sr - 1) := by
      unfold ww; rw [show r - 2 + 1 = r - 1 by omega]
    rw [← e]; exact hBint
  obtain ⟨X, x0, xL, pX, hx0, hxL, hXnd, hXH, hXne⟩ :=
    hpath hC (hS.att_SS hD (j + 1)) (hS.att_SS hD (r - 1))
  have P1 : PathL G (up f Sr (S0 + c + 2 - Sr)) (f Sr) (f (S0 + 1)) := by
    have := PathL.ofUp (f := f) (G := G) hD (t := Sr) (k := S0 + c + 2 - Sr) (e := S0 + c + 1)
      (by omega) (by omega)
    rwa [show S0 + c + 1 = S0 + 1 + c by omega, hD.per] at this
  have P2 : PathL G (dn f (Si + 2) (Sr - Si - 2)) (f (Sr - 1)) (f (Si + 2)) :=
    PathL.ofDn hD (by omega) (by omega)
  have P3 : PathL G (up f (S0 + 2) (Sj - S0 - 2)) (f (S0 + 2)) (f (Sj - 1)) :=
    PathL.ofUp hD (by omega) (by omega)
  have P4 : PathL G (dn f Sj (Si + 2 - Sj)) (f (Si + 1)) (f Sj) :=
    PathL.ofDn hD (by omega) (by omega)
  have pl := (((P1.arc hB' P2).app P3 h3).app P4 h2.symm).app pX hx0
  have hcl := pl.close_arc (B := []) (f := f) (H := H)
    ⟨List.nodup_nil, by simp, by simpa using hxL.symm⟩
  simp only [List.reverse_nil, List.append_nil] at hcl
  refine finish hD (O := Bint ++ X)
    (I := List.range' Sr (S0 + c + 2 - Sr) ++ List.range' (Si + 2) (Sr - Si - 2) ++
      List.range' (S0 + 2) (Sj - S0 - 2) ++ List.range' Sj (Si + 2 - Sj)) (S0 + 2) ?_ hcl ?_ ?_ ?_ ?_
  · rw [List.perm_iff_count]; intro a
    simp only [up, dn, List.count_append, List.count_reverse, List.map_append]
    omega
  · rw [List.nodup_append]
    refine ⟨hB'.1, hXnd, ?_⟩
    intro a ha b hb hab; subst hab
    exact (hB'.2.1 a ha).2 (hXH a hb)
  · intro x hx t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact (hB'.2.1 x hx).1 t ht
    · exact hC.off x (hXH x hx) t ht
  · rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_range_1']
    split_ifs <;> omega
  · intro h
    exact hXne (List.append_eq_nil_iff.mp h).2

/-- 원문 (III) 둘째 경우 (i = r−1, t ≤ r−3, u_{r−1} ~ w_t): C[v_{t+1}, w_{r−2}] · B⁻ ·
C⁻[u₀, p_{r−1}] · C[p₀, w_t] · u_{r−1} v_{r−1} · H(v_{r−1} → v_{t+1}) 이 C 보다 길다. -/
lemma long2 (hD : Cy G c f) (hC : Comp G f H) (hS : AttSeq G f H c s r)
    (hlen : ∀ a, 3 ≤ len c s r a) (hr4 : 4 ≤ r) {t : ℕ} (ht : t + 3 ≤ r)
    (hA : G.Adj (uu c f s r (r - 1)) (ww c f s r t))
    (h3 : G.Adj (pp c f s r (r - 1)) (pp c f s r 0))
    (hB : Arc G f H (uu c f s r 0) (ww c f s r (r - 2))) : False := by
  classical
  have hc := hD.three
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  set St := SS c s r (t + 1) with hSt
  set Sr := SS c s r (r - 1) with hSr
  have a1 := slt 0 (t + 1) (by omega)
  have a2 := slt (t + 1) (r - 1) (by omega)
  have a4 := slt (r - 1) r (by omega)
  rw [er] at a4
  obtain ⟨Bint, hBint⟩ := hB
  have hB' : ArcL G f H (f (Sr - 1)) (f (S0 + 1)) Bint.reverse := by
    have e : ww c f s r (r - 2) = f (Sr - 1) := by
      unfold ww; rw [show r - 2 + 1 = r - 1 by omega]
    rw [← e]; exact hBint.symm
  obtain ⟨X, x0, xL, pX, hx0, hxL, hXnd, hXH, hXne⟩ :=
    hpath hC (hS.att_SS hD (r - 1)) (hS.att_SS hD (t + 1))
  have P1 : PathL G (up f St (Sr - St)) (f St) (f (Sr - 1)) := PathL.ofUp hD (by omega) (by omega)
  have P2 : PathL G (dn f (Sr + 2) (S0 + c - Sr)) (f (S0 + 1)) (f (Sr + 2)) := by
    have := PathL.ofDn (f := f) (G := G) hD (t := Sr + 2) (k := S0 + c - Sr) (e := S0 + c + 1)
      (by omega) (by omega)
    rwa [show S0 + c + 1 = S0 + 1 + c by omega, hD.per] at this
  have P3 : PathL G (up f (S0 + 2) (St - S0 - 2)) (f (S0 + 2)) (f (St - 1)) :=
    PathL.ofUp hD (by omega) (by omega)
  have P4 : PathL G (dn f Sr 2) (f (Sr + 1)) (f Sr) := PathL.ofDn hD (by omega) (by omega)
  have pl := (((P1.arc hB' P2).app P3 h3).app P4 hA.symm).app pX hx0
  have hcl := pl.close_arc (B := []) (f := f) (H := H)
    ⟨List.nodup_nil, by simp, by simpa using hxL.symm⟩
  simp only [List.reverse_nil, List.append_nil] at hcl
  refine finish hD (O := Bint.reverse ++ X)
    (I := List.range' St (Sr - St) ++ List.range' (Sr + 2) (S0 + c - Sr) ++
      List.range' (S0 + 2) (St - S0 - 2) ++ List.range' Sr 2) (S0 + 2) ?_ hcl ?_ ?_ ?_ ?_
  · rw [List.perm_iff_count]; intro a
    simp only [up, dn, List.count_append, List.count_reverse, List.map_append]
    omega
  · rw [List.nodup_append]
    refine ⟨hB'.1, hXnd, ?_⟩
    intro a ha b hb hab; subst hab
    exact (hB'.2.1 a ha).2 (hXH a hb)
  · intro x hx t ht
    rcases List.mem_append.mp hx with hx | hx
    · exact (hB'.2.1 x hx).1 t ht
    · exact hC.off x (hXH x hx) t ht
  · rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_range_1']
    split_ifs <;> omega
  · intro h
    exact hXne (List.append_eq_nil_iff.mp h).2

/-- 원문 (III) j+1 = r 경우: {u_{r−1}, h, q_{r−2}} ∪ W − {w_{r−2}} 가 독립이 아니므로
u_{r−1} 은 어떤 w_t (t ≤ r−3) 와 이웃. -/
lemma pick_t (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r)
    (h1 : G.Adj (uu c f s r 0) (ww c f s r (r - 2)))
    (h2 : G.Adj (uu c f s r (r - 1)) (ww c f s r (r - 2))) :
    ∃ t, t + 3 ≤ r ∧ G.Adj (uu c f s r (r - 1)) (ww c f s r t) := by
  classical
  have hr4 : 4 ≤ r := hG.four
  have hc := hD.three
  have hP := hS.toP hD
  have hlen : ∀ a, 3 ≤ len c s r a := fun a =>
    L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  set Sr := SS c s r (r - 1) with hSr
  have b1 := slt 0 (r - 1) (by omega)
  have b2 := slt (r - 1) r (by omega)
  rw [er] at b2
  have b3 := slt (r - 2) (r - 1) (by omega)
  obtain ⟨h0, hh0⟩ := hH
  have hw : ∀ t, ww c f s r t = f (SS c s r (t + 1) - 1) := fun t => rfl
  have hu : uu c f s r (r - 1) = f (Sr + 1) := rfl
  have hw2 : ww c f s r (r - 2) = f (Sr - 1) := by
    rw [hw, show r - 2 + 1 = r - 1 by omega]
  have hu0 : uu c f s r 0 = f (S0 + c + 1) := by
    show f (S0 + 1) = _; rw [show S0 + c + 1 = S0 + 1 + c by omega, hD.per]
  rw [hu, hw2] at h2
  rw [hu0, hw2] at h1
  -- 위치
  have wwin : ∀ t < r, S0 + 3 ≤ SS c s r (t + 1) - 1 ∧ SS c s r (t + 1) - 1 ≤ S0 + c - 1 := by
    intro t ht
    have := slt 0 (t + 1) (by omega); have := smono (t + 1) r (by omega)
    rw [er] at this; omega
  have wne : ∀ t1 < r, ∀ t2 < r, f (SS c s r (t1 + 1) - 1) = f (SS c s r (t2 + 1) - 1) →
      t1 = t2 := by
    intro t1 h1' t2 h2' he
    by_contra hne
    have w1 := wwin t1 h1'; have w2 := wwin t2 h2'
    refine hD.ne_of_window (b := S0 + 1) (by omega) (by omega) (by omega) (by omega) ?_ he
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := slt (t1 + 1) (t2 + 1) (by omega); omega
    · have := slt (t2 + 1) (t1 + 1) (by omega); omega
  -- 비인접 사실들
  have nh_u : ¬ G.Adj (f (Sr + 1)) h0 := fun h => G1 hD hC (hS.att_SS hD (r - 1)) h0 hh0 h
  have nh_q : ¬ G.Adj (f (Sr - 2)) h0 := fun h =>
    hP.free (r - 2) (Sr - 2) (by omega) (by rw [show r - 2 + 1 = r - 1 by omega]; omega)
      ⟨h0, hh0, h⟩
  have nh_w : ∀ t, ¬ G.Adj (f (SS c s r (t + 1) - 1)) h0 := fun t h =>
    hP.w_not_adj hD hC t hh0 h
  have n_uq : ¬ G.Adj (f (Sr + 1)) (f (Sr - 2)) := by
    intro h
    refine L2_UU hD hC (a := Sr - 2) (p := Sr) (q := SS c s r r) (by omega) (by omega)
      (by omega) (hS.att_SS hD (r - 1)) (hS.att_SS hD r) (Arc.of_adj h) ?_
    rw [er, show Sr - 2 + 1 = Sr - 1 by omega]
    exact Arc.of_adj h1
  have n_qw : ∀ t < r, t ≠ r - 2 → ¬ G.Adj (f (Sr - 2)) (f (SS c s r (t + 1) - 1)) := by
    intro t ht htne h
    rcases Nat.lt_or_ge (t + 1) (r - 1) with htr | htr
    · -- (3), y₂ = u₀
      have a5 := slt (t + 1) (r - 1) htr
      have a6 := slt 0 (t + 1) (by omega)
      have e := hS.SS_add_r (t + 1)
      refine L2_WU hD hC (a := Sr - 2) (p := SS c s r r) (q := SS c s r (t + 1 + r))
        (by omega) (by omega) (by omega) (hS.att_SS hD r) (hS.att_SS hD (t + 1 + r)) ?_ ?_
      · rw [e, show SS c s r (t + 1) + c - 1 = SS c s r (t + 1) - 1 + c by omega, hD.per]
        exact Arc.of_adj h.symm
      · rw [er, show Sr - 2 + 1 = Sr - 1 by omega]
        exact Arc.of_adj h1
    · -- t = r - 1, (3), y₂ = u_{r-1}
      have htr1 : t = r - 1 := by omega
      rw [htr1, show r - 1 + 1 = r by omega, er] at h
      refine L2_WU hD hC (a := Sr - 2) (p := Sr) (q := SS c s r r)
        (by omega) (by omega) (by omega) (hS.att_SS hD (r - 1)) (hS.att_SS hD r) ?_ ?_
      · rw [er]; exact Arc.of_adj h.symm
      · rw [show Sr - 2 + 1 = Sr - 1 by omega]; exact Arc.of_adj h2
  have n_ww : ∀ t1 < r, ∀ t2 < r, t1 < t2 →
      ¬ G.Adj (f (SS c s r (t1 + 1) - 1)) (f (SS c s r (t2 + 1) - 1)) := fun t1 _ t2 h2' h12 =>
    hP.w_w hD hC h12 (by omega)
  have n_uw : ∀ t < r, t ≠ r - 2 → G.Adj (f (Sr + 1)) (f (SS c s r (t + 1) - 1)) →
      t + 3 ≤ r := by
    intro t ht htne h
    by_contra hlt
    have htr1 : t = r - 1 := by omega
    subst htr1
    exact (L9 hD hC hS hG.alpha hG.tough hG.sep (by omega) (r - 1)).2.2 (hlen (r - 1))
      (Arc.of_adj h)
  -- 집합과 크기
  set W : Finset V := ((Finset.range r).erase (r - 2)).image (fun t => f (SS c s r (t + 1) - 1))
    with hW
  have hWcard : W.card = r - 1 := by
    rw [hW, Finset.card_image_of_injOn, Finset.card_erase_of_mem (by simp; omega),
      Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio] at ha hb
    exact wne a ha.1 b hb.1 hab
  have memW : ∀ y, y ∈ W ↔ ∃ t, t < r ∧ t ≠ r - 2 ∧ f (SS c s r (t + 1) - 1) = y := by
    intro y; rw [hW, Finset.mem_image]
    simp only [Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨t, ⟨h1', h2'⟩, rfl⟩; exact ⟨t, h2', h1', rfl⟩
    · rintro ⟨t, h1', h2', rfl⟩; exact ⟨t, ⟨h2', h1'⟩, rfl⟩
  have qW : f (Sr - 2) ∉ W := by
    intro hm
    obtain ⟨t, ht, htne, he⟩ := (memW _).mp hm
    have w1 := wwin t ht
    refine hD.ne_of_window (b := S0 + 1) (by omega) (by omega) (by omega) (by omega) ?_ he.symm
    rcases Nat.lt_or_ge (t + 1) (r - 1) with h | h
    · have := smono (t + 1) (r - 2) (by omega)
      omega
    · have : t = r - 1 := by omega
      subst this; rw [show r - 1 + 1 = r by omega, er]; omega
  have uW : f (Sr + 1) ∉ insert (f (Sr - 2)) W := by
    rw [Finset.mem_insert]
    rintro (he | hm)
    · exact hD.ne_of_window (b := S0 + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) he
    · obtain ⟨t, ht, htne, he⟩ := (memW _).mp hm
      have w1 := wwin t ht
      refine hD.ne_of_window (b := S0 + 1) (by omega) (by omega) (by omega) (by omega) ?_ he.symm
      rcases Nat.lt_or_ge (t + 1) (r - 1) with h | h
      · have := smono (t + 1) (r - 1) h.le; omega
      · have : t = r - 1 := by omega
        subst this; rw [show r - 1 + 1 = r by omega, er]; omega
  have hW0 : h0 ∉ insert (f (Sr + 1)) (insert (f (Sr - 2)) W) := by
    simp only [Finset.mem_insert]
    rintro (he | he | hm)
    · exact hC.off h0 hh0 _ he.symm
    · exact hC.off h0 hh0 _ he.symm
    · obtain ⟨t, -, -, he⟩ := (memW _).mp hm
      exact hC.off h0 hh0 _ he
  set I := insert h0 (insert (f (Sr + 1)) (insert (f (Sr - 2)) W)) with hI
  have hIcard : I.card = r + 2 := by
    rw [hI, Finset.card_insert_of_notMem hW0, Finset.card_insert_of_notMem uW,
      Finset.card_insert_of_notMem qW, hWcard]
    omega
  by_contra hno
  push Not at hno
  have hno' : ∀ t < r, t ≠ r - 2 → ¬ G.Adj (f (Sr + 1)) (f (SS c s r (t + 1) - 1)) :=
    fun t ht htne h => by
      have := n_uw t ht htne h
      exact hno t this h
  have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    -- 분류: 0 = h, 1 = u, 2 = q, 3 = w
    have cls : ∀ x ∈ I, x = h0 ∨ x = f (Sr + 1) ∨ x = f (Sr - 2) ∨
        ∃ t, t < r ∧ t ≠ r - 2 ∧ f (SS c s r (t + 1) - 1) = x := by
      intro x hx
      simp only [hI, Finset.mem_insert] at hx
      rcases hx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ((memW x).mp h)))
    intro x hx y hy hxy
    rcases cls x hx with rfl | rfl | rfl | ⟨t1, ht1, hn1, rfl⟩ <;>
      rcases cls y hy with rfl | rfl | rfl | ⟨t2, ht2, hn2, rfl⟩
    · exact G.loopless.irrefl _ hxy
    · exact nh_u hxy.symm
    · exact nh_q hxy.symm
    · exact nh_w t2 hxy.symm
    · exact nh_u hxy
    · exact G.loopless.irrefl _ hxy
    · exact n_uq hxy
    · exact hno' t2 ht2 hn2 hxy
    · exact nh_q hxy
    · exact n_uq hxy.symm
    · exact G.loopless.irrefl _ hxy
    · exact n_qw t2 ht2 hn2 hxy
    · exact nh_w t1 hxy
    · exact hno' t1 ht1 hn1 hxy.symm
    · exact n_qw t1 ht1 hn1 hxy.symm
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · exact n_ww t1 ht1 t2 ht2 h hxy
      · exact G.loopless.irrefl _ hxy
      · exact n_ww t2 ht2 t1 ht1 h hxy.symm
  have := hG.alpha I hind
  omega

/-- **경우 (β)** 고정판의 증명. -/
theorem caseB0_pf (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {i j : ℕ} (hi0 : 0 < i) (hir : i < r) (hj0 : 0 < j) (hjr : j < r)
    (h1 : G.Adj (uu c f s r 0) (ww c f s r j))
    (h2 : ¬ G.Adj (uu c f s r i) (ww c f s r j)) (h3 : G.Adj (uu c f s r i) (pp c f s r 0)) :
    False := by
  classical
  have hr4 : 4 ≤ r := hG.four
  have hc := hD.three
  have hlen : ∀ a, 3 ≤ len c s r a := fun a =>
    L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  set Si := SS c s r i with hSi
  have a1 := slt 0 i hi0
  have a2 := slt i r hir
  have a3 := smono 1 i hi0
  -- H 경로
  obtain ⟨X, x0, xL, pX, hx0, hxL, hXnd, hXH, hXne⟩ :=
    hpath hC (hS.att_SS hD i) (hS.att_SS hD r)
  rw [er] at hxL
  set D := dn f (Si + 1) (S0 + c - Si) with hDdef
  set U := up f (S0 + 2) (Si - S0 - 1) with hUdef
  have pD : PathL G D (f (S0 + c)) (f (Si + 1)) := PathL.ofDn hD (by omega) (by omega)
  have pU : PathL G U (f (S0 + 2)) (f Si) := PathL.ofUp hD (by omega) (by omega)
  have pl := (pD.app pU h3).app pX hx0
  set l := D ++ U ++ X with hl
  have hcl : CL G l := by
    refine ⟨pl.1, ?_⟩
    intro a ha b hb
    rw [pl.2.2] at ha; rw [pl.2.1] at hb
    cases ha; cases hb; exact hxL
  set I := List.range' (Si + 1) (S0 + c - Si) ++ List.range' (S0 + 2) (Si - S0 - 1) with hI
  have hperm : l.Perm (X ++ I.map f) := by
    rw [hl, hI, List.map_append]
    refine (List.perm_append_comm).trans ?_
    refine List.Perm.append_left X ?_
    exact List.Perm.append_right _ (List.reverse_perm _)
  have hIw : ∀ t ∈ I, S0 + 2 ≤ t ∧ t ≤ S0 + c := by
    intro t ht
    rw [hI, List.mem_append, List.mem_range'_1, List.mem_range'_1] at ht
    omega
  have hInd : I.Nodup := by
    rw [hI, List.nodup_append]
    refine ⟨List.nodup_range', List.nodup_range', ?_⟩
    intro a ha b hb hab
    rw [List.mem_range'_1] at ha hb; omega
  have hIcov : ∀ t, S0 + 2 ≤ t → t ≤ S0 + c → t ∈ I := by
    intro t h1 h2
    rw [hI, List.mem_append, List.mem_range'_1, List.mem_range'_1]
    omega
  obtain ⟨h, hh, hX, hllen, hg, hgC, hgu, hgsub, hgh⟩ :=
    cprime_facts hD hC (S0 := S0) hperm hcl hXnd hXH hXne hIw hInd hIcov (f 0)
  set g := cycF l (f 0) with hgdef
  -- partI 의 가정
  have hcons : ∀ t, S0 + 2 ≤ t → t + 1 ≤ S0 + c → t ≠ Si →
      ∃ n, (g n = f t ∧ g (n + 1) = f (t + 1)) ∨ (g n = f (t + 1) ∧ g (n + 1) = f t) := by
    intro t ht1 ht2 hk
    rcases Nat.lt_or_ge t Si with htS | htS
    · have e := up_split (f := f) (S0 + 2) (Si - S0 - 1) t ht1 (by omega)
      have hsplit : l = (D ++ up f (S0 + 2) (t - (S0 + 2))) ++ f t :: f (t + 1) ::
          (up f (t + 2) (S0 + 2 + (Si - S0 - 1) - t - 2) ++ X) := by
        rw [hl, hUdef, e]; simp
      obtain ⟨e1, e2⟩ := consec_of_split (f 0) hsplit
      exact ⟨_, Or.inl ⟨e1, e2⟩⟩
    · have e := dn_split (f := f) (Si + 1) (S0 + c - Si) t (by omega) (by omega)
      have hsplit : l = dn f (t + 2) (Si + 1 + (S0 + c - Si) - t - 2) ++ f (t + 1) :: f t ::
          (dn f (Si + 1) (t - (Si + 1)) ++ U ++ X) := by
        rw [hl, hDdef, e]; simp
      obtain ⟨e1, e2⟩ := consec_of_split (f 0) hsplit
      exact ⟨_, Or.inr ⟨e1, e2⟩⟩
  have hB := partI hG hD hC hS hh hg hgC hgu hgsub hgh (fun t => t ≠ Si) hcons
    (fun t _ h2 => by have := smono 1 i hi0; omega)
    (by rw [er]; omega)
    (fun m hm1 hm2 t ht1 ht2 hk => by
      exfalso
      simp only [ne_eq, not_not] at hk
      subst hk
      have := (hS.SS_lt_iff (i := m) (j := i)).mp ht1
      have := (hS.SS_lt_iff (i := i) (j := m + 1)).mp (by omega)
      omega)
  -- (II): (3) 에서 i = r - 1
  have hir1 : i = r - 1 := by
    by_contra hne
    have hb := slt i (r - 1) (by omega)
    refine L2_WU hD hC (a := S0 + 1) (p := Si) (q := SS c s r (r - 1)) (by omega) (by omega)
      (by have := smono (r - 1) r (by omega); omega) (hS.att_SS hD i) (hS.att_SS hD (r - 1))
      ?_ (Arc.of_adj h3)
    have e : ww c f s r (r - 2) = f (SS c s r (r - 1) - 1) := by
      unfold ww; rw [show r - 2 + 1 = r - 1 by omega]
    rw [← e]
    obtain ⟨A, hA⟩ := hB
    exact ⟨A.reverse, hA.symm⟩
  -- C' 위에서 w_{r-2}, v_{r-1}, h, v₀ 가 연달아: gap4 모순
  subst hir1
  obtain ⟨hC', hu'⟩ := comp_of (G := G) (f := g) (x := f (S0 + 1)) hgu
  have hw : ∃ z ∈ compSet G g (f (S0 + 1)), G.Adj (ww c f s r (r - 2)) z := by
    obtain ⟨A, hA⟩ := hB
    refine arc_att hgu hA ?_
    intro z hz n hn
    obtain ⟨hzC, hzH⟩ := hA.2.1 z hz
    rcases hgsub n with e | ⟨t, ht⟩
    · rw [hn] at e; rw [e] at hzH; exact hzH hh
    · exact hzC t (ht.trans hn)
  have hwpos : ∃ L1 L2, l = L1 ++ ww c f s r (r - 2) :: L2 ∧ L1.length = c - 3 := by
    have e := up_split (f := f) (S0 + 2) (Si - S0 - 1) (Si - 1) (by omega) (by omega)
    refine ⟨D ++ up f (S0 + 2) (Si - 1 - (S0 + 2)), f (Si - 1 + 1) ::
      (up f (Si - 1 + 2) (S0 + 2 + (Si - S0 - 1) - (Si - 1) - 2) ++ X), ?_, ?_⟩
    · have ew : ww c f s r (r - 1 - 1) = f (Si - 1) := by
        unfold ww; rw [show r - 1 - 1 + 1 = r - 1 by omega]
      rw [show r - 2 = r - 1 - 1 by omega, ew, hl, hUdef, e]; simp
    · simp only [List.length_append, hDdef, hUdef, dn, up, List.length_reverse, List.length_map,
        List.length_range']
      omega
  obtain ⟨L1, L2, hsplit, hL1⟩ := hwpos
  have gw := at_of_split (f 0) hsplit
  rw [hL1] at gw
  have g0 : g 0 = f (S0 + c) := by
    have := at_of_split (f 0) (l := l) (L1 := []) (L2 := (D.tail ++ U ++ X)) (x := f (S0 + c)) (by
      have hD' : D = f (S0 + c) :: D.tail := by
        have := pD.2.1
        cases hD2 : D with
        | nil => rw [hD2] at this; simp at this
        | cons a D' => rw [hD2] at this; simp at this; rw [this]; rfl
      rw [hl]; conv_lhs => rw [hD']
      simp)
    simpa using this
  obtain ⟨z, hz, hwz⟩ := hw
  have adj0 : G.Adj (f (S0 + c)) (f (S0 + 1)) := by
    have := hD.adj (S0 + c); rwa [show S0 + c + 1 = S0 + 1 + c by omega, hD.per (S0 + 1)] at this
  refine gap4 hG hg hC' ⟨_, hu'⟩ (t := c - 3) (d := 3)
    ⟨z, hz, by show G.Adj (cycF l (f 0) (c - 3)) z; rw [gw]; exact hwz⟩ ?_
    (by norm_num) le_rfl
  refine ⟨f (S0 + 1), hu', ?_⟩
  have hp : g (0 + c) = g 0 := hg.per 0
  show G.Adj (g (c - 3 + 3)) _
  rw [show c - 3 + 3 = 0 + c by omega, hp, g0]
  exact adj0

/-- **경우 (α)** 고정판의 증명. -/
theorem caseA0_pf (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {i j : ℕ} (hj0 : 0 < j) (hji : j < i) (hir : i < r)
    (h1 : G.Adj (uu c f s r 0) (ww c f s r j)) (h2 : G.Adj (uu c f s r i) (ww c f s r j))
    (h3 : G.Adj (pp c f s r i) (pp c f s r 0)) : False := by
  classical
  have hr4 : 4 ≤ r := hG.four
  have hc := hD.three
  have hlen : ∀ a, 3 ≤ len c s r a := fun a =>
    L13 hD hC hS hG.alpha hG.tough hG.sep hG.four a
  have gap : ∀ a, SS c s r a + 4 ≤ SS c s r (a + 1) := fun a => by
    have := hlen a; have := hS.SS_succ a; unfold len at *; omega
  have smono : ∀ a b, a ≤ b → SS c s r a ≤ SS c s r b := fun a b hab => by
    have := hS.SS_mono hab; omega
  have slt : ∀ a b, a < b → SS c s r a + 4 ≤ SS c s r b := fun a b hab => by
    have := gap a; have := smono (a + 1) b hab; omega
  set S0 := SS c s r 0 with hS0
  have er : SS c s r r = S0 + c := by
    have := hS.SS_add_r 0; rw [Nat.zero_add] at this; exact this
  set Si := SS c s r i with hSi
  set Sj := SS c s r (j + 1) with hSj
  have a1 := slt 0 (j + 1) (by omega)
  have a1' := slt 1 (j + 1) (by omega)
  have a1'' := slt 0 1 (by omega)
  have a2 := smono (j + 1) i (by omega)
  have a3 := slt i r hir
  rw [er] at a3
  -- H 경로와 C'
  obtain ⟨X, x0, xL, pX, hx0, hxL, hXnd, hXH, hXne⟩ :=
    hpath hC (hS.att_SS hD (j + 1)) (hS.att_SS hD r)
  rw [er] at hxL
  set D1 := dn f (Si + 2) (S0 + c - Si - 1) with hD1
  set U := up f (S0 + 2) (Sj - S0 - 2) with hU
  set D2 := dn f Sj (Si + 2 - Sj) with hD2
  have pD1 : PathL G D1 (f (S0 + c)) (f (Si + 2)) := PathL.ofDn hD (by omega) (by omega)
  have pU : PathL G U (f (S0 + 2)) (f (Sj - 1)) := PathL.ofUp hD (by omega) (by omega)
  have pD2 : PathL G D2 (f (Si + 1)) (f Sj) := PathL.ofDn hD (by omega) (by omega)
  have pl := ((pD1.app pU h3).app pD2 h2.symm).app pX hx0
  set l := D1 ++ U ++ D2 ++ X with hl
  have hcl : CL G l := by
    refine ⟨pl.1, ?_⟩
    intro a ha b hb
    rw [pl.2.2] at ha; rw [pl.2.1] at hb
    cases ha; cases hb; exact hxL
  set I := List.range' (Si + 2) (S0 + c - Si - 1) ++ List.range' (S0 + 2) (Sj - S0 - 2) ++
    List.range' Sj (Si + 2 - Sj) with hI
  have hperm : l.Perm (X ++ I.map f) := by
    rw [List.perm_iff_count]; intro a
    simp only [hl, hI, hD1, hU, hD2, up, dn, List.count_append, List.count_reverse, List.map_append]
    omega
  have hIw : ∀ t ∈ I, S0 + 2 ≤ t ∧ t ≤ S0 + c := by
    intro t ht
    simp only [hI, List.mem_append, List.mem_range'_1] at ht
    omega
  have hInd : I.Nodup := by
    rw [List.nodup_iff_count_le_one]; intro a
    simp only [hI, List.count_append, List.count_range_1']
    split_ifs <;> omega
  have hIcov : ∀ t, S0 + 2 ≤ t → t ≤ S0 + c → t ∈ I := by
    intro t h1' h2'
    simp only [hI, List.mem_append, List.mem_range'_1]
    omega
  obtain ⟨h, hh, hX, hllen, hg, hgC, hgu, hgsub, hgh⟩ :=
    cprime_facts hD hC (S0 := S0) hperm hcl hXnd hXH hXne hIw hInd hIcov (f 0)
  set g := cycF l (f 0) with hgdef
  have hcons : ∀ t, S0 + 2 ≤ t → t + 1 ≤ S0 + c → (t ≠ Sj - 1 ∧ t ≠ Si + 1) →
      ∃ n, (g n = f t ∧ g (n + 1) = f (t + 1)) ∨ (g n = f (t + 1) ∧ g (n + 1) = f t) := by
    intro t ht1 ht2 ⟨hk1, hk2⟩
    rcases Nat.lt_or_ge t (Sj - 1) with hA | hA
    · have e := up_split (f := f) (S0 + 2) (Sj - S0 - 2) t ht1 (by omega)
      have hsplit : l = (D1 ++ up f (S0 + 2) (t - (S0 + 2))) ++ f t :: f (t + 1) ::
          (up f (t + 2) (S0 + 2 + (Sj - S0 - 2) - t - 2) ++ D2 ++ X) := by
        rw [hl, hU, e]; simp
      obtain ⟨e1, e2⟩ := consec_of_split (f 0) hsplit
      exact ⟨_, Or.inl ⟨e1, e2⟩⟩
    rcases Nat.lt_or_ge t (Si + 1) with hB | hB
    · have e := dn_split (f := f) Sj (Si + 2 - Sj) t (by omega) (by omega)
      have hsplit : l = (D1 ++ U ++ dn f (t + 2) (Sj + (Si + 2 - Sj) - t - 2)) ++ f (t + 1) ::
          f t :: (dn f Sj (t - Sj) ++ X) := by
        rw [hl, hD2, e]; simp
      obtain ⟨e1, e2⟩ := consec_of_split (f 0) hsplit
      exact ⟨_, Or.inr ⟨e1, e2⟩⟩
    · have e := dn_split (f := f) (Si + 2) (S0 + c - Si - 1) t (by omega) (by omega)
      have hsplit : l = dn f (t + 2) (Si + 2 + (S0 + c - Si - 1) - t - 2) ++ f (t + 1) ::
          f t :: (dn f (Si + 2) (t - (Si + 2)) ++ U ++ D2 ++ X) := by
        rw [hl, hD1, e]; simp
      obtain ⟨e1, e2⟩ := consec_of_split (f 0) hsplit
      exact ⟨_, Or.inr ⟨e1, e2⟩⟩
  have hB := partI hG hD hC hS hh hg hgC hgu hgsub hgh (fun t => t ≠ Sj - 1 ∧ t ≠ Si + 1)
    hcons (fun t _ h2' => ⟨by omega, by omega⟩) (by rw [er]; omega)
    (fun m hm1 hm2 t ht1 ht2 hk => by
      have hk' : t = Sj - 1 ∨ t = Si + 1 := by
        by_contra hn; push Not at hn; exact hk hn
      rcases hk' with rfl | rfl
      · right
        intro harc
        refine L2_UU hD hC (a := Sj - 1) (p := Si) (q := SS c s r r) (by omega) (by omega)
          (by omega) (hS.att_SS hD i) (hS.att_SS hD r) (Arc.of_adj h2) ?_
        rw [er, show S0 + c + 1 = S0 + 1 + c by omega, hD.per]
        exact harc
      · left
        intro harc
        refine L1_succ hD hC (b := S0) (j := Si - S0) (by omega) (by omega) (hS.att_SS hD 0)
          (by rw [show S0 + (Si - S0) = Si by omega]; exact hS.att_SS hD i) ?_
        rw [show S0 + (Si - S0) + 1 = Si + 1 by omega]
        exact harc)
  -- (III)
  rcases Nat.lt_or_ge (i + 2) (r + 1) with hi2 | hi2
  · exact long1 hD hC hS hlen hj0 hji (by omega) h2 h3 hB
  have hir1 : i = r - 1 := by omega
  subst hir1
  rcases Nat.lt_or_ge (j + 3) (r + 1) with hj3 | hj3
  · exact long2 hD hC hS hlen hr4 (by omega) h2 h3 hB
  · have hj2 : j = r - 2 := by omega
    subst hj2
    obtain ⟨t, ht, hA⟩ := pick_t hG hD hC hH hS h1 h2
    exact long2 hD hC hS hlen hr4 ht hA h3 hB

/-! ## 본정리 조립 -/

lemma core_W (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {j : ℕ} (hj : j < r)
    (hW : ¬ ExcW (G := G) (c := c) (f := f) (s := s) (r := r) j) : False := by
  -- 회전 첨자
  let d : ℕ → ℕ → ℕ := fun a x => if a ≤ x then x - a else x + r - a
  have hd : ∀ a < r, ∀ x < r, (a + d a x = x ∨ a + d a x = x + r) ∧ d a x < r ∧
      (d a x = 0 ↔ x = a) := by
    intro a ha x hx
    simp only [d]; split_ifs <;> omega
  have rot : ∀ a, Cy G c (rotf f (SS c s r a)) ∧ Comp G (rotf f (SS c s r a)) H ∧
      AttSeq G (rotf f (SS c s r a)) H c (rots c s r a) r := fun a =>
    ⟨Cy.rot hD (SS c s r a), Comp.rot hD hC (SS c s r a), AttSeq.rot hD hS a⟩
  rcases pick_pair hG hD hC hH hS hj hW with ⟨i, k, hi, hk, hik, hij, hkj, h1, h2, h3⟩ |
    ⟨i, k, hi, hk, hik, hkj, h1, h2, h3⟩
  · -- (α): k 또는 i 를 0 으로
    by_cases hord : d k j < d k i
    · obtain ⟨rD, rC, rS⟩ := rot k
      obtain ⟨ej, ejr, ej0⟩ := hd k hk j hj
      obtain ⟨ei, eir, ei0⟩ := hd k hk i hi
      obtain ⟨ek, -, -⟩ := hd k hk k hk
      have nj := names_rot hD hS ej
      have ni := names_rot hD hS ei
      have nk := names_rot hD hS ek
      have hk0 : d k k = 0 := (hd k hk k hk).2.2.mpr rfl
      rw [hk0] at nk
      refine caseA0_pf hG rD rC (H := H) hH rS (i := d k i) (j := d k j)
        (Nat.pos_of_ne_zero (fun h => hkj (ej0.mp h).symm)) hord eir ?_ ?_ ?_
      · rw [nk.1, nj.2.1]; exact h2
      · rw [ni.1, nj.2.1]; exact h1
      · rw [ni.2.2, nk.2.2]; exact h3
    · have hord' : d i j < d i k := by
        have := (hd k hk j hj).2.2; have := (hd k hk i hi).2.2
        simp only [d] at hord ⊢; split_ifs at hord ⊢ <;> omega
      obtain ⟨rD, rC, rS⟩ := rot i
      obtain ⟨ej, ejr, ej0⟩ := hd i hi j hj
      obtain ⟨ek, ekr, ek0⟩ := hd i hi k hk
      obtain ⟨ei, -, -⟩ := hd i hi i hi
      have nj := names_rot hD hS ej
      have nk := names_rot hD hS ek
      have ni := names_rot hD hS ei
      have hi0 : d i i = 0 := (hd i hi i hi).2.2.mpr rfl
      rw [hi0] at ni
      refine caseA0_pf hG rD rC (H := H) hH rS (i := d i k) (j := d i j)
        (Nat.pos_of_ne_zero (fun h => hij (ej0.mp h).symm)) hord' ekr ?_ ?_ ?_
      · rw [ni.1, nj.2.1]; exact h1
      · rw [nk.1, nj.2.1]; exact h2
      · rw [nk.2.2, ni.2.2]; exact h3.symm
  · -- (β): k 를 0 으로
    obtain ⟨rD, rC, rS⟩ := rot k
    obtain ⟨ej, ejr, ej0⟩ := hd k hk j hj
    obtain ⟨ei, eir, ei0⟩ := hd k hk i hi
    obtain ⟨ek, -, -⟩ := hd k hk k hk
    have nj := names_rot hD hS ej
    have ni := names_rot hD hS ei
    have nk := names_rot hD hS ek
    have hk0 : d k k = 0 := (hd k hk k hk).2.2.mpr rfl
    rw [hk0] at nk
    refine caseB0_pf hG rD rC (H := H) hH rS (i := d k i) (j := d k j)
      (Nat.pos_of_ne_zero (fun h => hik (ei0.mp h))) eir
      (Nat.pos_of_ne_zero (fun h => hkj (ej0.mp h).symm)) ejr ?_ ?_ ?_
    · rw [nk.1, nj.2.1]; exact h2
    · rw [ni.1, nj.2.1]; exact h1
    · rw [ni.1, nk.2.2]; exact h3

/- (F5) 뒤집기로 ¬ExcU 를 ¬ExcW 로 (leanprep 의 AttSeq.rev 대기). -/
lemma core_U (hG : Glob G r) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty)
    (hS : AttSeq G f H c s r) {i : ℕ} (hi : i < r)
    (hU : ¬ ExcU (G := G) (c := c) (f := f) (s := s) (r := r) i) : False := by
  have hr4 : 4 ≤ r := hG.four
  set b := SS c s r 1 with hb
  have hS' := hS.revf hD
  have hD' := OMA.BJ.Cy.revf hD b
  have hC' := Comp.revf hD hC b
  -- 이름 대응: x' < r 의 짝 x
  let m : ℕ → ℕ := fun x => if x = 0 then 0 else r - x
  have hm : ∀ x < r, m x < r ∧ m (m x) = x := by
    intro x hx; simp only [m]; split_ifs <;> omega
  have names : ∀ x < r,
      uu c (revf c f b) (revs c s r) r x = ww c f s r (m x) ∧
      ww c (revf c f b) (revs c s r) r x = uu c f s r (m x) ∧
      pp c (revf c f b) (revs c s r) r x = qq c f s r (m x) := by
    intro x hx
    have mx : ww c f s r (r - x) = ww c f s r (m x) ∧ uu c f s r (r - x) = uu c f s r (m x) ∧
        qq c f s r (r - x) = qq c f s r (m x) := by
      simp only [m]
      split_ifs with h0
      · subst h0
        have n := names_add_r hD hS 0
        rw [Nat.zero_add] at n
        refine ⟨by rw [Nat.sub_zero]; exact n.2.1, by rw [Nat.sub_zero]; exact n.1, ?_⟩
        rw [Nat.sub_zero]; unfold qq
        rw [show r + 1 = 1 + r by omega, hS.SS_add_r 1,
          show SS c s r 1 + c - 2 = SS c s r (0 + 1) - 2 + c by
            have := hS.SS_lt (show 0 < 1 by omega); simp only [Nat.zero_add] at *; omega,
          hD.per]
      · exact ⟨rfl, rfl, rfl⟩
    refine ⟨(uu_revf hS hD hx).trans mx.1, (ww_revf hS hD hx).trans mx.2.1, ?_⟩
    rw [← mx.2.2]
    -- pp' x = qq (r - x)
    have a := revs_facts hS hD (show x ≤ r by omega)
    have g1 := hS.SS_lt (show 1 < 1 + r - x by omega)
    have g0 := hS.SS_lt (show 0 < 1 by omega)
    unfold pp qq
    rw [SS_revs hS hD hx.le, revf_eq hD _ _ 1 (by unfold revs; omega),
      show r - x + 1 = 1 + r - x by omega]
    unfold revs; congr 1; omega
  set i' := m i with hi'
  obtain ⟨hi'r, hii⟩ := hm i hi
  refine core_W hG hD' hC' hH hS' hi'r ?_
  rintro ⟨j', hj'r, hj'ne, ha, hb'⟩
  rw [Nat.mod_eq_of_lt hi'r] at hj'ne
  obtain ⟨hmj, hjj⟩ := hm j' hj'r
  obtain ⟨nu, -, np⟩ := names j' hj'r
  obtain ⟨-, nw, -⟩ := names i' hi'r
  rw [nu, nw, hii] at ha
  rw [nw, np, hii] at hb'
  refine hU ⟨m j', hmj, ?_, ha.symm, hb'⟩
  rw [Nat.mod_eq_of_lt hi]
  intro he; apply hj'ne
  rw [← hjj, he]

/-- 본정리: 전역 가정 아래 해밀턴이 아닌 최장 순환은 없다. -/
theorem core {k : ℕ} (hG : Glob G k) (hD : Cy G c f) (hC : Comp G f H) (hH : H.Nonempty) :
    False := by
  obtain ⟨s, r, hS, hrk, -⟩ := structure_of_longest hG hD hC hH
  subst hrk
  obtain ⟨i, hi, hU | hW⟩ := L14 hD hC hS hG.alpha
  · exact core_U hG hD hC hH hS hi hU
  · exact core_W hG hD hC hH hS hi hW


open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1 in
theorem leaf : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2.H1 := by
  intro V _ _ G hκ hα ht
  classical
  have hn : vertexConnectivity G + 1 ≤ Fintype.card V := by
    rcases vc_le_card (G := G) with h | h
    · exact h
    · omega
  have hG : Glob G (vertexConnectivity G) :=
    ⟨hκ, ksep_of_vc, alphaLe_of_indepNum hα, tough1_of_card ht⟩
  obtain ⟨a, C, hC, hmax⟩ := exists_longest_cycle G (exists_cycle (by omega) (by omega))
  have upper : ∀ m ∈ G.cycleLengths, m ≤ C.length := by
    rintro m ⟨b, q, hq, rfl⟩
    exact hmax b q hq
  have mem : C.length ∈ G.cycleLengths := ⟨a, C, hC, rfl⟩
  have hlong : C.length = G.circumference :=
    (le_csSup ⟨C.length, upper⟩ mem).antisymm (csSup_le ⟨_, mem⟩ upper)
  have hD := cy_of C hC hlong
  refine ⟨a, C, ?_⟩
  by_cases hall : ∀ y, y ∈ C.support
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hC, fun y => List.count_eq_one_of_mem hC.support_nodup ?_⟩
    by_cases hya : y = a
    · subst hya; exact SimpleGraph.Walk.end_mem_tail_support hC.not_nil
    · have := hall y
      rw [← C.cons_tail_support, List.mem_cons] at this
      rcases this with h | h
      · exact absurd h hya
      · exact h
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have hxoff : ∀ t, cyc C t ≠ x := fun t h => hx ((mem_support_cyc C hC x).mpr ⟨t, h⟩)
    obtain ⟨hcomp, hxH⟩ := comp_of (G := G) hxoff
    exact (core hG hD hcomp ⟨x, hxH⟩).elim


end OMA.BJ

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2.H1 := OMA.BJ.leaf
