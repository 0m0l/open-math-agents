import OMAStatements.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
import Mathlib


/-!
# Directed paths in a strongly connected outregular graph

We prove the requested path bound for k ≤ 4. Above this range, select k
outgoing arcs at each vertex and pass to a strongly connected component closed
under all outgoing arcs. Double counting separates the case of indegree k at
every vertex from the case with a vertex of indegree below k.

Bill Jackson, Long paths and cycles in oriented graphs (1981), proves the
balanced case by the minimum semidegree theorem. https://doi.org/10.1002/jgt.3190050204

The degree-four case was previously formalized in Rocq on October 2, 2026.
The Lean proof here uses direct seven- and eight-vertex obstruction certificates.
https://github.com/graph-theory-AI/graph-theory-rocq/blob/7000509641cf48eba1c44fca3c9e60d3d0a45071/digraph-theory/theories/applications/ck_path/ckpath_k4.v

The Rocq project also covers k = 5, 6, 7 in separate formalizations.
https://github.com/graph-theory-AI/graph-theory-rocq/tree/f76aabd6006e123be372321c41d5b6be6764f6da/digraph-theory/theories/applications/ck_path

Credit: @wchen-ai. Team notes #596872, #596905, #597068, #598273, #598327,
#601866, #601901 and #601964 develop the degree bounds and path rotations.
-/

/-! Extending short directed cycles in oriented graphs of minimum outdegree k. -/

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Every nonempty set closed under outgoing arcs contains at least `2*k+1` vertices. -/
theorem closed_set_card {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v)
    (s : Finset V) (hne : s.Nonempty)
    (closed : ∀ v ∈ s, ∀ w, G.Adj v w → w ∈ s) : 2 * k + 1 ≤ s.card := by
  classical
  let outs (v : V) := s.filter (G.Adj v)
  let ins (v : V) := s.filter (fun w => G.Adj w v)
  have bound (v : V) (hv : v ∈ s) : (outs v).card + (ins v).card + 1 ≤ s.card := by
    have dis : Disjoint (outs v) (ins v) := by
      apply Finset.disjoint_left.mpr
      intro w ho hi
      exact hor v w (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
    have sub : outs v ∪ ins v ⊆ s.erase v := by
      intro w hw
      rcases Finset.mem_union.mp hw with ho | hi
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
      · obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => by subst w; exact hor v v ha ha, hs⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at h
    have he := Finset.card_erase_add_one hv
    omega
  have hsum := Finset.sum_le_sum (s := s) (fun v hv => bound v hv)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
  have hio : (∑ v ∈ s, (ins v).card) = ∑ v ∈ s, (outs v).card := by
    simp only [ins, outs, Finset.card_filter]
    exact Finset.sum_comm
  rw [hio] at hsum
  have hlo : s.card * k ≤ ∑ v ∈ s, (outs v).card := by
    calc
      s.card * k = ∑ _v ∈ s, k := by simp [smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        have eq : outs v = Finset.univ.filter (G.Adj v) := by
          ext w
          simp only [outs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨closed v hv w h, h⟩⟩
        simpa only [eq, outdegree] using hk v
  apply Nat.le_of_mul_le_mul_left _ hne.card_pos
  calc
    s.card * (2 * k + 1) = s.card * k + s.card * k + s.card := by ring
    _ ≤ (∑ v ∈ s, (outs v).card) + (∑ v ∈ s, (outs v).card) + s.card := by omega
    _ ≤ s.card * s.card := hsum

/-- Rotate a directed cycle to end at `i`, then append a vertex outside the cycle. -/
theorem rotate_and_extend {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (hinj : Function.Injective p) (cyc : ∀ j, G.Adj (p j) (p (j + 1)))
    (i : Fin (n + 1)) (w : V) (arc : G.Adj (p i) w) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  let q (j : Fin (n + 1)) := p (i - Fin.last n + j)
  have hq : Function.Injective q := fun a b h => add_left_cancel (hinj h)
  have hw : w ∉ Set.range q := fun ⟨j, h⟩ => fresh ⟨_, h⟩
  refine ⟨Fin.snoc q w, Fin.snoc_injective_iff.mpr ⟨hq, hw⟩, ?_⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, q, sub_add_cancel]
    exact arc
  · rw [← Fin.castSucc_succ]
    simp only [Fin.snoc_castSucc, q]
    simpa only [add_assoc, Fin.coeSucc_eq_succ] using cyc (i - Fin.last n + r.castSucc)

/-- A directed cycle on at most `2*k` vertices yields a simple path on one more vertex. -/
theorem short_cycle_extends {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v) {n : ℕ}
    (p : Fin (n + 1) → V) (hinj : Function.Injective p)
    (cyc : ∀ j, G.Adj (p j) (p (j + 1))) (short : n < 2 * k) :
    HasDirectedPathOfLength G (n + 1) := by
  classical
  let s := Finset.univ.image p
  have mem_iff (w : V) : w ∈ s ↔ w ∈ Set.range p := by simp [s, Set.mem_range]
  by_contra noPath
  have closed : ∀ v ∈ s, ∀ w, G.Adj v w → w ∈ s := by
    intro v hv w hw
    obtain ⟨i, rfl⟩ := (mem_iff v).mp hv
    by_contra ho
    exact noPath (rotate_and_extend G p hinj cyc i w hw (fun h => ho ((mem_iff w).mpr h)))
  have hn : s.Nonempty := ⟨p 0, (mem_iff _).mpr ⟨0, rfl⟩⟩
  have bound := closed_set_card G k hor hk s hn closed
  have card : s.card = n + 1 := by
    simp [s, Finset.card_image_of_injective _ hinj]
  omega

/-- A path can be extended at its last vertex whenever an outgoing neighbour is new. -/
private theorem append_path {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (hinj : Function.Injective p) (harcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (w : V) (arc : G.Adj (p (Fin.last n)) w) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  refine ⟨Fin.snoc p w, Fin.snoc_injective_iff.mpr ⟨hinj, fresh⟩, ?_⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using arc
  · rw [← Fin.castSucc_succ]
    simpa only [Fin.snoc_castSucc] using harcs r

/-- A short path with at least two arcs can be lengthened while its length is at most `k+1`. -/
theorem lengthen {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v) (hk2 : 2 ≤ k)
    {m : ℕ} (upper : m + 2 ≤ k + 1) :
    HasDirectedPathOfLength G (m + 2) → HasDirectedPathOfLength G (m + 3) := by
  classical
  rintro ⟨p, hinj, harcs⟩
  let first : Fin (m + 3) := 0
  let prev := (Fin.last (m + 1)).castSucc
  let last := Fin.last (m + 2)
  by_contra no
  by_cases back : G.Adj (p last) (p first)
  · have cyc (j : Fin (m + 3)) : G.Adj (p j) (p (j + 1)) := by
      refine Fin.lastCases ?_ (fun r => ?_) j
      · simpa [first, last] using back
      · simpa only [Fin.coeSucc_eq_succ] using harcs r
    exact no (short_cycle_extends G k hor hk p hinj cyc (by omega))
  · let s := Finset.univ.image p
    let a := Finset.univ.filter (G.Adj (p last))
    let b : Finset V := {p first, p prev, p last}
    have predArc : G.Adj (p prev) (p last) := by
      simpa [prev, last] using harcs (Fin.last (m + 1))
    have dis : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro w hw hb
      have ha := (Finset.mem_filter.mp hw).2
      simp only [b, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact back ha
      · exact hor _ _ predArc ha
      · exact hor _ _ ha ha
    have ub : a ∪ b ⊆ s := by
      intro w hw
      rcases Finset.mem_union.mp hw with ha | hb
      · have arc := (Finset.mem_filter.mp ha).2
        by_contra outside
        apply no (append_path G p hinj harcs w arc ?_)
        rintro ⟨j, rfl⟩
        exact outside (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · simp only [b, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> apply Finset.mem_image.mpr <;> exact ⟨_, Finset.mem_univ _, rfl⟩
    have h01 : first ≠ prev := fun h => by simpa [first, prev] using congrArg Fin.val h
    have h02 : first ≠ last := fun h => by simpa [first, last] using congrArg Fin.val h
    have h12 : prev ≠ last := fun h => by simpa [prev, last] using congrArg Fin.val h
    have cb : b.card = 3 := by simp [b, hinj.ne h01, hinj.ne h02, hinj.ne h12]
    have cs : s.card = m + 3 := by simp [s, Finset.card_image_of_injective _ hinj]
    have count := Finset.card_le_card ub
    rw [Finset.card_union_of_disjoint dis, cb, cs] at count
    have lower : k ≤ a.card := hk (p last)
    omega

/-- Every finite oriented graph of minimum outdegree `k≥2` has a path with `k+2` arcs. -/
theorem outdegree_add_two {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) (hor : IsOriented G) (hk : ∀ v, k ≤ outdegree G v)
    (hk2 : 2 ≤ k) : HasDirectedPathOfLength G (k + 2) := by
  have two : HasDirectedPathOfLength G 2 := by
    obtain ⟨a⟩ := ‹Nonempty V›
    have neighbor (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := hk v; omega)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨b, hab⟩ := neighbor a
    obtain ⟨c, hbc⟩ := neighbor b
    refine ⟨[a,b,c].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simp
      grind [IsOriented]
    · intro i
      fin_cases i <;> assumption
  have aux (j : ℕ) : j ≤ k → HasDirectedPathOfLength G (j + 2) := by
    induction j with
    | zero => exact fun _ => two
    | succ j ih =>
      intro hj
      exact lengthen G k hor hk hk2 (by omega) (ih (by omega))
  exact aux k le_rfl

end DirectedPathBounds

namespace LocalDirectedPath

private theorem degree_conflict {n : ℕ} {R : Fin n → Fin n → Prop} [DecidableRel R]
    (v : Fin n) (allowed : Finset (Fin n)) (hc : allowed.card < 4)
    (hd : 4 ≤ (Finset.univ.filter (R v)).card) (h : ∀ w, R v w → w ∈ allowed) : False :=
  (not_lt_of_ge (hd.trans (Finset.card_le_card (fun _ hw => h _ (Finset.mem_filter.mp hw).2)))) hc


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem no_obstruction_7 (R : Fin 7 → Fin 7 → Prop) [DecidableRel R] : ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin 7, a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin 7) (m : List (Fin 7)),
    (a :: (m ++ [b])).Perm (List.finRange 7) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a) := by
  rintro ⟨orient, spine, path⟩
  let exits (v : Fin 7) := 4 ≤ (Finset.univ.filter (R v)).card
  let enters (v : Fin 7) := ∃ w, R w v
  have c1 : R 0 1 → R 1 0 → False := by
    intro h0 h1
    exact orient 0 1 h0 h1
  have c7 : R 1 2 → R 2 1 → False := by
    intro h0 h1
    exact orient 1 2 h0 h1
  have c11 : R 1 6 → R 6 1 → False := by
    intro h0 h1
    exact orient 1 6 h0 h1
  have c12 : R 2 3 → R 3 2 → False := by
    intro h0 h1
    exact orient 2 3 h0 h1
  have c15 : R 2 6 → R 6 2 → False := by
    intro h0 h1
    exact orient 2 6 h0 h1
  have c16 : R 3 4 → R 4 3 → False := by
    intro h0 h1
    exact orient 3 4 h0 h1
  have c18 : R 3 6 → R 6 3 → False := by
    intro h0 h1
    exact orient 3 6 h0 h1
  have c20 : R 4 6 → R 6 4 → False := by
    intro h0 h1
    exact orient 4 6 h0 h1
  have c21 : R 5 6 → R 6 5 → False := by
    intro h0 h1
    exact orient 5 6 h0 h1
  have c22 : ¬ R 0 1 → False := by
    intro h0
    exact h0 (spine 0 1 (by decide))
  have c23 : ¬ R 1 2 → False := by
    intro h0
    exact h0 (spine 1 2 (by decide))
  have c24 : ¬ R 2 3 → False := by
    intro h0
    exact h0 (spine 2 3 (by decide))
  have c25 : ¬ R 3 4 → False := by
    intro h0
    exact h0 (spine 3 4 (by decide))
  have c26 : ¬ R 4 5 → False := by
    intro h0
    exact h0 (spine 4 5 (by decide))
  have c27 : ¬ R 5 6 → False := by
    intro h0
    exact h0 (spine 5 6 (by decide))
  have c48 : enters 0 → ¬ R 1 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    obtain ⟨w, hw⟩ := h0
    fin_cases w
    · exact orient 0 0 hw hw
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
    · exact h4 hw
    · exact h5 hw
    · exact h6 hw
  have c58 : exits 1 → ¬ R 1 0 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 1 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c85 : exits 2 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 2 {0, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c109 : exits 3 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 3 {0, 1, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
  have c120 : exits 4 → ¬ R 4 0 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 4 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
  have c157 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c160 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c162 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 2, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c163 : exits 6 → ¬ R 6 0 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3
    apply degree_conflict 6 {1, 2, 3} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 6 6 hw hw).elim
  have c175 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c176 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → ¬ enters 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.2
  have c177 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 6 [1, 2, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact hp.1 h6
  have c184 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 3, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c186 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 3, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact hp.1 h6
  have c223 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 2, 5, 6, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c445 : R 0 1 → R 1 5 → R 5 6 → R 6 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 0 4 [1, 5, 6, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c6123 : R 3 4 → R 4 5 → R 5 6 → R 6 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 3 1 [4, 5, 6, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c7843 : R 4 5 → R 5 6 → R 6 3 → R 3 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 4 2 [5, 6, 3, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c9487 : R 5 6 → R 6 4 → R 4 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 5 3 [6, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c10687 : R 6 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have hp := path 6 3 [4, 5, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5])
    exact h6 hp.2.1
  have c10975 : R 1 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    exact c1 u0 h0
  have c10976 : R 2 1 → False := by
    intro h0
    have u0 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    exact c7 u0 h0
  have c10977 : R 3 2 → False := by
    intro h0
    have u0 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c12 u0 h0
  have c10978 : R 4 3 → False := by
    intro h0
    have u0 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c16 u0 h0
  have c10980 : R 6 5 → False := by
    intro h0
    have u0 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c21 u0 h0
  have c10981 : enters 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : ¬ R 1 0 := fun h => c10975 h
    exact c48 h0 u0 h1 h2 h3 h4 h5
  have c10987 : exits 1 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 1 0 := fun h => c10975 h
    exact c58 h0 u0 h1 h2
  have c10993 : exits 2 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 2 1 := fun h => c10976 h
    exact c85 h0 u0 h1 h2
  have c10999 : exits 3 → ¬ R 3 5 → ¬ R 3 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 3 2 := fun h => c10977 h
    exact c109 h0 u0 h1 h2
  have c11002 : exits 4 → ¬ R 4 0 → ¬ R 4 6 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 4 3 := fun h => c10978 h
    exact c120 h0 h1 u0 h2
  have c11012 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c157 h0 h1 h2 u0
  have c11013 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c160 h0 h1 h2 u0
  have c11014 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c162 h0 h1 h2 u0
  have c11015 : exits 6 → ¬ R 6 0 → ¬ R 6 4 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 6 5 := fun h => c10980 h
    exact c163 h0 h1 h2 u0
  have c11022 : ¬ exits 6 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c175 u0 u1 u2 u3 u4 u5 h0
  have c11023 : ¬ enters 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c176 u0 u1 u2 u3 u4 u5 h0
  have c11024 : R 6 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    exact c177 u0 u1 u2 u3 u4 u5 h0
  have c11025 : ¬ R 6 1 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11012 u1 u0 h0
  have c11026 : ¬ R 6 2 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11013 u1 u0 h0
  have c11027 : ¬ R 6 3 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11014 u1 u0 h0
  have c11028 : ¬ R 6 4 → False := by
    intro h0
    have u0 : ¬ R 6 0 := fun h => c11024 h
    have u1 : exits 6 := Classical.byContradiction (fun h => c11022 h)
    exact c11015 u1 u0 h0
  have c11029 : R 1 6 → False := by
    intro h0
    have u0 : R 6 1 := Classical.byContradiction (fun h => c11025 h)
    exact c11 h0 u0
  have c11030 : R 2 6 → False := by
    intro h0
    have u0 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    exact c15 h0 u0
  have c11031 : R 3 6 → False := by
    intro h0
    have u0 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    exact c18 h0 u0
  have c11032 : R 4 6 → False := by
    intro h0
    have u0 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c20 h0 u0
  have c11033 : R 3 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u4 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c184 u0 u1 u2 h0 u3 u4 h1
  have c11034 : R 3 5 → R 4 0 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u4 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    exact c186 u0 u1 u2 h0 u3 u4 h1
  have c11037 : R 2 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u3 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c223 u0 u1 h0 u2 u3 u4 h1
  have c11049 : R 1 5 → ¬ exits 4 → False := by
    intro h0 h1
    have u0 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u2 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    exact c445 u0 h0 u1 u2 u3 u4 h1
  have c11662 : R 2 0 → ¬ exits 1 → False := by
    intro h0 h1
    have u0 : R 3 4 := Classical.byContradiction (fun h => c25 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u3 : R 6 2 := Classical.byContradiction (fun h => c11026 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    exact c6123 u0 u1 u2 u3 h0 u4 h1
  have c11852 : R 3 0 → ¬ exits 2 → False := by
    intro h0 h1
    have u0 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u2 : R 6 3 := Classical.byContradiction (fun h => c11027 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    exact c7843 u0 u1 u2 h0 u3 u4 h1
  have c12000 : R 4 0 → ¬ exits 3 → False := by
    intro h0 h1
    have u0 : R 5 6 := Classical.byContradiction (fun h => c27 h)
    have u1 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c9487 u0 u1 h0 u2 u3 u4 h1
  have c12420 : R 5 0 → ¬ exits 3 → False := by
    intro h0 h1
    have u0 : R 6 4 := Classical.byContradiction (fun h => c11028 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c26 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c22 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c23 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c24 h)
    exact c10687 u0 u1 h0 u2 u3 u4 h1
  have c12442 : R 4 0 → False := by
    intro h0
    have u0 : ¬ R 3 6 := fun h => c11031 h
    have u1 : ¬ R 3 5 := fun h => c11034 h h0
    have u2 : exits 3 := Classical.byContradiction (fun h => c12000 h0 h)
    exact c10999 u2 u1 u0
  have c12443 : exits 4 → False := by
    intro h0
    have u0 : ¬ R 4 0 := fun h => c12442 h
    have u1 : ¬ R 4 6 := fun h => c11032 h
    exact c11002 h0 u0 u1
  have c12444 : R 3 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11033 h0 u0
  have c12445 : R 2 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11037 h0 u0
  have c12446 : R 1 5 → False := by
    intro h0
    have u0 : ¬ exits 4 := fun h => c12443 h
    exact c11049 h0 u0
  have c12448 : exits 3 → False := by
    intro h0
    have u0 : ¬ R 3 5 := fun h => c12444 h
    have u1 : ¬ R 3 6 := fun h => c11031 h
    exact c10999 h0 u0 u1
  have c12449 : exits 2 → False := by
    intro h0
    have u0 : ¬ R 2 5 := fun h => c12445 h
    have u1 : ¬ R 2 6 := fun h => c11030 h
    exact c10993 h0 u0 u1
  have c12450 : exits 1 → False := by
    intro h0
    have u0 : ¬ R 1 5 := fun h => c12446 h
    have u1 : ¬ R 1 6 := fun h => c11029 h
    exact c10987 h0 u0 u1
  have c12454 : R 5 0 → False := by
    intro h0
    have u0 : ¬ exits 3 := fun h => c12448 h
    exact c12420 h0 u0
  have c12457 : R 3 0 → False := by
    intro h0
    have u0 : ¬ exits 2 := fun h => c12449 h
    exact c11852 h0 u0
  have c12459 : R 2 0 → False := by
    intro h0
    have u0 : ¬ exits 1 := fun h => c12450 h
    exact c11662 h0 u0
  have u0 : ¬ R 3 0 := fun h => c12457 h
  have u1 : ¬ R 2 0 := fun h => c12459 h
  have u2 : enters 0 := Classical.byContradiction (fun h => c11023 h)
  have u3 : ¬ R 4 0 := fun h => c12442 h
  have u4 : ¬ R 5 0 := fun h => c12454 h
  have u5 : ¬ R 6 0 := fun h => c11024 h
  exact c10981 u2 u1 u0 u3 u4 u5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem no_obstruction_8 (R : Fin 8 → Fin 8 → Prop) [DecidableRel R] : ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin 8, a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin 8) (m : List (Fin 8)),
    (a :: (m ++ [b])).Perm (List.finRange 8) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a) := by
  rintro ⟨orient, spine, path⟩
  let exits (v : Fin 8) := 4 ≤ (Finset.univ.filter (R v)).card
  let enters (v : Fin 8) := ∃ w, R w v
  have c1 : R 0 1 → R 1 0 → False := by
    intro h0 h1
    exact orient 0 1 h0 h1
  have c2 : R 0 2 → R 2 0 → False := by
    intro h0 h1
    exact orient 0 2 h0 h1
  have c8 : R 1 2 → R 2 1 → False := by
    intro h0 h1
    exact orient 1 2 h0 h1
  have c9 : R 1 3 → R 3 1 → False := by
    intro h0 h1
    exact orient 1 3 h0 h1
  have c10 : R 1 4 → R 4 1 → False := by
    intro h0 h1
    exact orient 1 4 h0 h1
  have c11 : R 1 5 → R 5 1 → False := by
    intro h0 h1
    exact orient 1 5 h0 h1
  have c12 : R 1 6 → R 6 1 → False := by
    intro h0 h1
    exact orient 1 6 h0 h1
  have c13 : R 1 7 → R 7 1 → False := by
    intro h0 h1
    exact orient 1 7 h0 h1
  have c14 : R 2 3 → R 3 2 → False := by
    intro h0 h1
    exact orient 2 3 h0 h1
  have c15 : R 2 4 → R 4 2 → False := by
    intro h0 h1
    exact orient 2 4 h0 h1
  have c16 : R 2 5 → R 5 2 → False := by
    intro h0 h1
    exact orient 2 5 h0 h1
  have c18 : R 2 7 → R 7 2 → False := by
    intro h0 h1
    exact orient 2 7 h0 h1
  have c19 : R 3 4 → R 4 3 → False := by
    intro h0 h1
    exact orient 3 4 h0 h1
  have c20 : R 3 5 → R 5 3 → False := by
    intro h0 h1
    exact orient 3 5 h0 h1
  have c21 : R 3 6 → R 6 3 → False := by
    intro h0 h1
    exact orient 3 6 h0 h1
  have c22 : R 3 7 → R 7 3 → False := by
    intro h0 h1
    exact orient 3 7 h0 h1
  have c23 : R 4 5 → R 5 4 → False := by
    intro h0 h1
    exact orient 4 5 h0 h1
  have c24 : R 4 6 → R 6 4 → False := by
    intro h0 h1
    exact orient 4 6 h0 h1
  have c25 : R 4 7 → R 7 4 → False := by
    intro h0 h1
    exact orient 4 7 h0 h1
  have c26 : R 5 6 → R 6 5 → False := by
    intro h0 h1
    exact orient 5 6 h0 h1
  have c27 : R 5 7 → R 7 5 → False := by
    intro h0 h1
    exact orient 5 7 h0 h1
  have c28 : R 6 7 → R 7 6 → False := by
    intro h0 h1
    exact orient 6 7 h0 h1
  have c29 : ¬ R 0 1 → False := by
    intro h0
    exact h0 (spine 0 1 (by decide))
  have c30 : ¬ R 1 2 → False := by
    intro h0
    exact h0 (spine 1 2 (by decide))
  have c31 : ¬ R 2 3 → False := by
    intro h0
    exact h0 (spine 2 3 (by decide))
  have c32 : ¬ R 3 4 → False := by
    intro h0
    exact h0 (spine 3 4 (by decide))
  have c33 : ¬ R 4 5 → False := by
    intro h0
    exact h0 (spine 4 5 (by decide))
  have c34 : ¬ R 5 6 → False := by
    intro h0
    exact h0 (spine 5 6 (by decide))
  have c35 : ¬ R 6 7 → False := by
    intro h0
    exact h0 (spine 6 7 (by decide))
  have c64 : exits 0 → ¬ R 0 2 → ¬ R 0 4 → ¬ R 0 6 → ¬ R 0 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 0 {1, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (orient 0 0 hw hw).elim
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c66 : exits 0 → ¬ R 0 3 → ¬ R 0 4 → ¬ R 0 5 → ¬ R 0 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 0 {1, 2, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (orient 0 0 hw hw).elim
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c71 : enters 0 → ¬ R 1 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → ¬ R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨w, hw⟩ := h0
    fin_cases w
    · exact orient 0 0 hw hw
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
    · exact h4 hw
    · exact h5 hw
    · exact h6 hw
    · exact h7 hw
  have c82 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 6, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
    · decide
  have c83 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c84 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c85 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c86 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c87 : exits 1 → ¬ R 1 0 → ¬ R 1 3 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c88 : exits 1 → ¬ R 1 0 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c89 : exits 1 → ¬ R 1 0 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c91 : exits 1 → ¬ R 1 0 → ¬ R 1 5 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 1 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (orient 1 1 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c114 : exits 2 → ¬ R 2 0 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {3, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c116 : exits 2 → ¬ R 2 0 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {3, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c134 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · decide
  have c135 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c136 : exits 2 → ¬ R 2 1 → ¬ R 2 4 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c137 : exits 2 → ¬ R 2 1 → ¬ R 2 5 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 2 {0, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (orient 2 2 hw hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c147 : exits 3 → ¬ R 3 0 → ¬ R 3 1 → ¬ R 3 2 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {4, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · decide
    · decide
    · exact (h4 hw).elim
  have c158 : exits 3 → ¬ R 3 0 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {1, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c159 : exits 3 → ¬ R 3 0 → ¬ R 3 2 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {1, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c168 : exits 3 → ¬ R 3 1 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {0, 4, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
  have c177 : exits 3 → ¬ R 3 2 → ¬ R 3 5 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 3 {0, 1, 4} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (orient 3 3 hw hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c185 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {2, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c186 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {2, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c191 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 5, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h4 hw).elim
    · decide
  have c192 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 5, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
  have c198 : exits 4 → ¬ R 4 0 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c208 : exits 4 → ¬ R 4 1 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {0, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c212 : exits 4 → ¬ R 4 2 → ¬ R 4 3 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 4 {0, 1, 5} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (orient 4 4 hw hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
  have c217 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 4 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {3, 6, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · decide
  have c224 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {2, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c230 : exits 5 → ¬ R 5 0 → ¬ R 5 2 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {1, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c233 : exits 5 → ¬ R 5 0 → ¬ R 5 3 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {1, 2, 6} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c240 : exits 5 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {0, 3, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c243 : exits 5 → ¬ R 5 1 → ¬ R 5 3 → ¬ R 5 4 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 5 {0, 2, 6} (by decide) h0
    intro w hw
    fin_cases w
    · decide
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (orient 5 5 hw hw).elim
    · decide
    · exact (h4 hw).elim
  have c254 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 2 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {3, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c257 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {2, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c259 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {2, 3, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c263 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 3 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {1, 4, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c268 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 4 → ¬ R 6 5 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 6 {1, 2, 7} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 6 6 hw hw).elim
    · decide
  have c291 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 2 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {3, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c294 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 3 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c296 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c297 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {2, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · exact (h2 hw).elim
    · decide
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c300 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 3 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 4, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c302 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 3, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c303 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 3, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · exact (h2 hw).elim
    · decide
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c305 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 4 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 5} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · decide
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c306 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 4} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · exact (h2 hw).elim
    · decide
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c307 : exits 7 → ¬ R 7 0 → ¬ R 7 4 → ¬ R 7 5 → ¬ R 7 6 → False := by
    intro h0 h1 h2 h3 h4
    apply degree_conflict 7 {1, 2, 3} (by decide) h0
    intro w hw
    fin_cases w
    · exact (h1 hw).elim
    · decide
    · decide
    · decide
    · exact (h2 hw).elim
    · exact (h3 hw).elim
    · exact (h4 hw).elim
    · exact (orient 7 7 hw hw).elim
  have c324 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → ¬ exits 7 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c325 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → ¬ enters 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.2
  have c326 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 7 [1, 2, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c333 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c335 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c336 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 7 → R 7 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 4, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c338 : R 0 1 → R 1 2 → R 2 3 → R 3 4 → R 4 7 → R 7 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 4, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c351 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 7 → R 7 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 3, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c353 : R 0 1 → R 1 2 → R 2 3 → R 3 5 → R 5 6 → R 6 7 → R 7 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 3, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c372 : R 0 1 → R 1 2 → R 2 3 → R 3 6 → R 6 7 → R 7 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 6, 7, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c374 : R 0 1 → R 1 2 → R 2 3 → R 3 6 → R 6 7 → R 7 4 → R 4 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 3, 6, 7, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c378 : R 0 1 → R 1 2 → R 2 3 → R 3 7 → R 7 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 7, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c380 : R 0 1 → R 1 2 → R 2 3 → R 3 7 → R 7 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 3, 7, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c423 : R 0 1 → R 1 2 → R 2 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c425 : R 0 1 → R 1 2 → R 2 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c516 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 5, 6, 7, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c518 : R 0 1 → R 1 2 → R 2 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 5, 6, 7, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c594 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c596 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 2, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c606 : R 0 1 → R 1 2 → R 2 6 → R 6 7 → R 7 5 → R 5 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 2, 6, 7, 5, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c612 : R 0 1 → R 1 2 → R 2 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c614 : R 0 1 → R 1 2 → R 2 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 2, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c641 : R 0 1 → R 1 2 → R 2 7 → R 7 4 → R 4 5 → R 5 6 → R 6 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 2, 7, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c783 : R 0 1 → R 1 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c785 : R 0 1 → R 1 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c807 : R 0 1 → R 1 3 → R 3 4 → R 4 6 → R 6 7 → R 7 5 → R 5 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 3, 4, 6, 7, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1236 : R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 4, 5, 6, 7, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1238 : R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [1, 4, 5, 6, 7, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1503 : R 0 1 → R 1 5 → R 5 3 → R 3 4 → R 4 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 5, 3, 4, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1674 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 5, 6, 7, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c1676 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 5, 6, 7, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1685 : R 0 1 → R 1 5 → R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 2 → R 2 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 5, 6, 7, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact hp.1 h7
  have c1692 : R 0 1 → R 1 5 → R 5 7 → R 7 2 → R 2 3 → R 3 4 → R 4 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 6 [1, 5, 7, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2052 : R 0 1 → R 1 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [1, 6, 7, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2106 : R 0 1 → R 1 6 → R 6 7 → R 7 5 → R 5 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [1, 6, 7, 5, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c2223 : R 0 1 → R 1 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [1, 7, 3, 4, 5, 6] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c5556 : R 0 3 → R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [3, 4, 5, 6, 7, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c8154 : R 0 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 3 [4, 5, 6, 7, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c8166 : R 0 4 → R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [4, 5, 6, 7, 3, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c10692 : R 0 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 4 [5, 6, 7, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c12486 : R 0 6 → R 6 4 → R 4 5 → R 5 7 → R 7 3 → R 3 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [6, 4, 5, 7, 3, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c12924 : R 0 6 → R 6 7 → R 7 1 → R 1 2 → R 2 3 → R 3 4 → R 4 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 5 [6, 7, 1, 2, 3, 4] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c14196 : R 0 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 0 2 [7, 3, 4, 5, 6, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c25716 : R 2 0 → R 0 1 → R 1 7 → R 7 3 → R 3 4 → R 4 5 → R 5 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 2 6 [0, 1, 7, 3, 4, 5] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c35670 : R 3 0 → R 0 1 → R 1 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 2 [0, 1, 4, 5, 6, 7] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c40830 : R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 1 → R 1 2 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 0 [4, 5, 6, 7, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c40832 : R 3 4 → R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 3 1 [4, 5, 6, 7, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52620 : R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 0 → R 0 1 → R 1 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 3 [5, 6, 7, 2, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52628 : R 4 5 → R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 1 [5, 6, 7, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52632 : R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 2 [5, 6, 7, 3, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c52638 : R 4 5 → R 5 6 → R 6 7 → R 7 3 → R 3 1 → R 1 2 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 4 0 [5, 6, 7, 3, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64292 : R 5 6 → R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 2, 3, 4, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64344 : R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 2 [6, 7, 3, 4, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64352 : R 5 6 → R 6 7 → R 7 3 → R 3 4 → R 4 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 3, 4, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64356 : R 5 6 → R 6 7 → R 7 4 → R 4 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 3 [6, 7, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c64388 : R 5 6 → R 6 7 → R 7 4 → R 4 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 5 1 [6, 7, 4, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75092 : R 6 7 → R 7 2 → R 2 3 → R 3 4 → R 4 5 → R 5 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 2, 3, 4, 5, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75348 : R 6 7 → R 7 3 → R 3 4 → R 4 0 → R 0 1 → R 1 2 → R 2 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 5 [7, 3, 4, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75384 : R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 2 [7, 3, 4, 5, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75392 : R 6 7 → R 7 3 → R 3 4 → R 4 5 → R 5 2 → R 2 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 3, 4, 5, 2, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75636 : R 6 7 → R 7 4 → R 4 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 3 [7, 4, 5, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75668 : R 6 7 → R 7 4 → R 4 5 → R 5 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 4, 5, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75684 : R 6 7 → R 7 5 → R 5 0 → R 0 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 4 [7, 5, 0, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c75812 : R 6 7 → R 7 5 → R 5 2 → R 2 3 → R 3 4 → R 4 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 6 1 [7, 5, 2, 3, 4, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c79412 : R 7 2 → R 2 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 1 [2, 3, 4, 5, 6, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c81144 : R 7 3 → R 3 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 2 [3, 4, 5, 6, 0, 1] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c82836 : R 7 4 → R 4 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → R 2 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 3 [4, 5, 6, 0, 1, 2] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c82868 : R 7 4 → R 4 5 → R 5 6 → R 6 2 → R 2 3 → R 3 0 → R 0 1 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 1 [4, 5, 6, 2, 3, 0] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c84324 : R 7 5 → R 5 6 → R 6 0 → R 0 1 → R 1 2 → R 2 3 → R 3 4 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have hp := path 7 4 [5, 6, 0, 1, 2, 3] (by decide) (by simp [List.isChain_cons_cons, h0, h1, h2, h3, h4, h5, h6])
    exact h7 hp.2.1
  have c86004 : R 1 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c1 u0 h0
  have c86005 : R 2 1 → False := by
    intro h0
    have u0 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c8 u0 h0
  have c86006 : R 3 2 → False := by
    intro h0
    have u0 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c14 u0 h0
  have c86007 : R 4 3 → False := by
    intro h0
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c19 u0 h0
  have c86008 : R 5 4 → False := by
    intro h0
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c23 u0 h0
  have c86009 : R 6 5 → False := by
    intro h0
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c26 u0 h0
  have c86010 : R 7 6 → False := by
    intro h0
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c28 u0 h0
  have c86011 : enters 0 → ¬ R 2 0 → ¬ R 3 0 → ¬ R 4 0 → ¬ R 5 0 → ¬ R 6 0 → ¬ R 7 0 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c71 h0 u0 h1 h2 h3 h4 h5 h6
  have c86012 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c82 h0 u0 h1 h2 h3
  have c86013 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c83 h0 u0 h1 h2 h3
  have c86014 : exits 1 → ¬ R 1 3 → ¬ R 1 4 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c84 h0 u0 h1 h2 h3
  have c86015 : exits 1 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c85 h0 u0 h1 h2 h3
  have c86016 : exits 1 → ¬ R 1 3 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c86 h0 u0 h1 h2 h3
  have c86017 : exits 1 → ¬ R 1 3 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c87 h0 u0 h1 h2 h3
  have c86018 : exits 1 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c88 h0 u0 h1 h2 h3
  have c86019 : exits 1 → ¬ R 1 4 → ¬ R 1 5 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c89 h0 u0 h1 h2 h3
  have c86021 : exits 1 → ¬ R 1 5 → ¬ R 1 6 → ¬ R 1 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 1 0 := fun h => c86004 h
    exact c91 h0 u0 h1 h2 h3
  have c86024 : exits 2 → ¬ R 2 0 → ¬ R 2 4 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c114 h0 h1 u0 h2 h3
  have c86026 : exits 2 → ¬ R 2 0 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c116 h0 h1 u0 h2 h3
  have c86028 : exits 2 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c134 h0 u0 h1 h2 h3
  have c86029 : exits 2 → ¬ R 2 4 → ¬ R 2 5 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c135 h0 u0 h1 h2 h3
  have c86030 : exits 2 → ¬ R 2 4 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c136 h0 u0 h1 h2 h3
  have c86031 : exits 2 → ¬ R 2 5 → ¬ R 2 6 → ¬ R 2 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 1 := fun h => c86005 h
    exact c137 h0 u0 h1 h2 h3
  have c86034 : exits 3 → ¬ R 3 0 → ¬ R 3 1 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c147 h0 h1 h2 u0 h3
  have c86036 : exits 3 → ¬ R 3 0 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c158 h0 h1 u0 h2 h3
  have c86037 : exits 3 → ¬ R 3 0 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c159 h0 h1 u0 h2 h3
  have c86039 : exits 3 → ¬ R 3 1 → ¬ R 3 5 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c168 h0 h1 u0 h2 h3
  have c86041 : exits 3 → ¬ R 3 5 → ¬ R 3 6 → ¬ R 3 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 3 2 := fun h => c86006 h
    exact c177 h0 u0 h1 h2 h3
  have c86043 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c185 h0 h1 h2 u0 h3
  have c86044 : exits 4 → ¬ R 4 0 → ¬ R 4 1 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c186 h0 h1 h2 u0 h3
  have c86045 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c191 h0 h1 h2 u0 h3
  have c86046 : exits 4 → ¬ R 4 0 → ¬ R 4 2 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c192 h0 h1 h2 u0 h3
  have c86047 : exits 4 → ¬ R 4 0 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c198 h0 h1 u0 h2 h3
  have c86050 : exits 4 → ¬ R 4 1 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c208 h0 h1 u0 h2 h3
  have c86051 : exits 4 → ¬ R 4 2 → ¬ R 4 6 → ¬ R 4 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 4 3 := fun h => c86007 h
    exact c212 h0 h1 u0 h2 h3
  have c86052 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c217 h0 h1 h2 h3 u0
  have c86054 : exits 5 → ¬ R 5 0 → ¬ R 5 1 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c224 h0 h1 h2 u0 h3
  have c86056 : exits 5 → ¬ R 5 0 → ¬ R 5 2 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c230 h0 h1 h2 u0 h3
  have c86057 : exits 5 → ¬ R 5 0 → ¬ R 5 3 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c233 h0 h1 h2 u0 h3
  have c86059 : exits 5 → ¬ R 5 1 → ¬ R 5 2 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c240 h0 h1 h2 u0 h3
  have c86060 : exits 5 → ¬ R 5 1 → ¬ R 5 3 → ¬ R 5 7 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 5 4 := fun h => c86008 h
    exact c243 h0 h1 h2 u0 h3
  have c86062 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c254 h0 h1 h2 h3 u0
  have c86063 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c257 h0 h1 h2 h3 u0
  have c86064 : exits 6 → ¬ R 6 0 → ¬ R 6 1 → ¬ R 6 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c259 h0 h1 h2 h3 u0
  have c86065 : exits 6 → ¬ R 6 0 → ¬ R 6 2 → ¬ R 6 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c263 h0 h1 h2 h3 u0
  have c86067 : exits 6 → ¬ R 6 0 → ¬ R 6 3 → ¬ R 6 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 6 5 := fun h => c86009 h
    exact c268 h0 h1 h2 h3 u0
  have c86072 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 2 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c291 h0 h1 h2 h3 u0
  have c86073 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c294 h0 h1 h2 h3 u0
  have c86074 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c296 h0 h1 h2 h3 u0
  have c86075 : exits 7 → ¬ R 7 0 → ¬ R 7 1 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c297 h0 h1 h2 h3 u0
  have c86076 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 3 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c300 h0 h1 h2 h3 u0
  have c86077 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c302 h0 h1 h2 h3 u0
  have c86078 : exits 7 → ¬ R 7 0 → ¬ R 7 2 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c303 h0 h1 h2 h3 u0
  have c86079 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 4 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c305 h0 h1 h2 h3 u0
  have c86080 : exits 7 → ¬ R 7 0 → ¬ R 7 3 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c306 h0 h1 h2 h3 u0
  have c86081 : exits 7 → ¬ R 7 0 → ¬ R 7 4 → ¬ R 7 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 6 := fun h => c86010 h
    exact c307 h0 h1 h2 h3 u0
  have c86092 : ¬ exits 7 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c324 u0 u1 u2 u3 u4 u5 u6 h0
  have c86093 : ¬ enters 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c325 u0 u1 u2 u3 u4 u5 u6 h0
  have c86094 : R 7 0 → False := by
    intro h0
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u5 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u6 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c326 u0 u1 u2 u3 u4 u5 u6 h0
  have c86095 : R 4 6 → R 7 5 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c333 u0 u1 u2 u3 h0 u4 h1 h2
  have c86096 : R 4 6 → R 7 5 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c335 u0 u1 u2 u3 h0 u4 h1 h2
  have c86097 : R 4 7 → R 7 5 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c336 u0 u1 u2 u3 h0 h1 u4 h2
  have c86098 : R 4 7 → R 7 5 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c338 u0 u1 u2 u3 h0 h1 u4 h2
  have c86099 : R 3 5 → R 7 4 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c351 u0 u1 u2 h0 u3 u4 h1 h2
  have c86100 : R 3 5 → R 7 4 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c353 u0 u1 u2 h0 u3 u4 h1 h2
  have c86105 : R 3 6 → R 7 4 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c372 u0 u1 u2 h0 u3 h1 u4 h2
  have c86106 : R 3 6 → R 7 4 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c374 u0 u1 u2 h0 u3 h1 u4 h2
  have c86107 : R 3 7 → R 7 4 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c378 u0 u1 u2 h0 h1 u3 u4 h2
  have c86108 : R 3 7 → R 7 4 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c380 u0 u1 u2 h0 h1 u3 u4 h2
  have c86111 : R 2 4 → R 7 3 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c423 u0 u1 h0 u2 u3 u4 h1 h2
  have c86112 : R 2 4 → R 7 3 → R 3 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c425 u0 u1 h0 u2 u3 u4 h1 h2
  have c86135 : R 2 5 → R 7 3 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c516 u0 u1 h0 u2 u3 h1 u4 h2
  have c86136 : R 2 5 → R 7 3 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c518 u0 u1 h0 u2 u3 h1 u4 h2
  have c86155 : R 2 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c594 u0 u1 h0 u2 h1 u3 u4 h2
  have c86156 : R 2 6 → R 7 3 → R 5 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c596 u0 u1 h0 u2 h1 u3 u4 h2
  have c86159 : R 2 6 → R 7 5 → R 5 3 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c606 u0 u1 h0 u2 h1 h2 u3 h3
  have c86161 : R 2 7 → R 7 3 → ¬ exits 6 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c612 u0 u1 h0 h1 u2 u3 u4 h2
  have c86162 : R 2 7 → R 7 3 → R 6 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c614 u0 u1 h0 h1 u2 u3 u4 h2
  have c86170 : R 2 7 → R 7 4 → R 6 3 → R 3 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c641 u0 u1 h0 h1 u2 u3 h2 h3
  have c86183 : R 1 3 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c783 u0 h0 u1 u2 u3 u4 h1 h2
  have c86184 : R 1 3 → R 7 2 → R 2 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c785 u0 h0 u1 u2 u3 u4 h1 h2
  have c86191 : R 1 3 → R 4 6 → R 7 5 → R 5 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c807 u0 h0 u1 h1 u2 h2 h3 h4
  have c86295 : R 1 4 → R 7 2 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c1236 u0 h0 u1 u2 u3 h1 u4 h2
  have c86296 : R 1 4 → R 7 2 → R 3 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c1238 u0 h0 u1 u2 u3 h1 u4 h2
  have c86367 : R 1 5 → R 5 3 → R 4 6 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c1503 u0 h0 h1 u1 h2 u2 h3 h4
  have c86403 : R 1 5 → R 7 2 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1674 u0 h0 u1 u2 h1 u3 u4 h2
  have c86404 : R 1 5 → R 7 2 → R 4 0 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1676 u0 h0 u1 u2 h1 u3 u4 h2
  have c86406 : R 1 5 → R 7 3 → R 4 2 → R 2 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1685 u0 h0 u1 u2 h1 u3 h2 h3
  have c86409 : R 1 5 → R 5 7 → R 7 2 → R 4 6 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c1692 u0 h0 h1 h2 u1 u2 h3 h4
  have c86497 : R 1 6 → R 7 2 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c2052 u0 h0 u1 h1 u2 u3 u4 h2
  have c86515 : R 1 6 → R 7 5 → R 5 2 → ¬ exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c2106 u0 h0 u1 h1 h2 u2 u3 h3
  have c86545 : R 1 7 → R 7 3 → R 6 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c2223 u0 h0 h1 u1 u2 u3 h2 h3
  have c87031 : R 0 3 → R 7 1 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c5556 h0 u0 u1 u2 u3 h1 u4 h2
  have c87403 : R 0 4 → R 7 1 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c8154 h0 u0 u1 u2 h1 u3 u4 h2
  have c87406 : R 0 4 → R 7 3 → R 3 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c8166 h0 u0 u1 u2 h1 h2 u3 h3
  have c87760 : R 0 5 → R 7 1 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c10692 h0 u0 u1 h1 u2 u3 u4 h2
  have c88063 : R 0 6 → R 6 4 → R 5 7 → R 7 3 → R 3 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c12486 h0 h1 u0 h2 h3 h4 u1 h5
  have c88083 : R 0 6 → R 7 1 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    exact c12924 h0 u0 h1 u1 u2 u3 u4 h2
  have c88367 : R 0 7 → R 7 3 → R 6 1 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c14196 h0 h1 u0 u1 u2 h2 u3 h3
  have c90750 : R 2 0 → R 1 7 → R 7 3 → ¬ exits 6 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    exact c25716 h0 u0 h1 h2 u1 u2 u3 h3
  have c92809 : R 3 0 → R 1 4 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2 h3
    have u0 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    exact c35670 h0 u0 h1 u1 u2 u3 h2 h3
  have c93833 : R 7 1 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c40830 u0 u1 u2 u3 h0 u4 h1 h2
  have c93835 : R 7 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c40832 u0 u1 u2 u3 h0 h1 u4 h2
  have c96282 : R 7 2 → R 2 0 → R 1 3 → ¬ exits 3 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c52620 u0 u1 u2 h0 h1 u3 h2 h3
  have c96286 : R 7 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c52628 u0 u1 u2 h0 u3 h1 u4 h2
  have c96288 : R 7 3 → R 3 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c52632 u0 u1 u2 h0 h1 u3 u4 h2
  have c96290 : R 7 3 → R 3 1 → R 2 0 → ¬ exits 0 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c52638 u0 u1 u2 h0 h1 u3 h2 h3
  have c98743 : R 7 2 → R 4 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64292 u0 u1 h0 u2 u3 h1 u4 h2
  have c98767 : R 7 3 → R 4 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c64344 u0 u1 h0 u2 h1 u3 u4 h2
  have c98771 : R 7 3 → R 4 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64352 u0 u1 h0 u2 h1 h2 u3 h3
  have c98773 : R 7 4 → R 4 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c64356 u0 u1 h0 h1 u2 u3 u4 h2
  have c98789 : R 7 4 → R 4 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c64388 u0 u1 h0 h1 u2 h2 u3 h3
  have c101004 : R 7 2 → R 5 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75092 u0 h0 u1 u2 u3 h1 u4 h2
  have c101118 : R 7 3 → R 4 0 → R 2 5 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c75348 u0 h0 u1 h1 u2 u3 h2 h3
  have c101140 : R 7 3 → R 5 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c75384 u0 h0 u1 u2 h1 u3 u4 h2
  have c101144 : R 7 3 → R 5 2 → R 2 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75392 u0 h0 u1 u2 h1 h2 u3 h3
  have c101252 : R 7 4 → R 5 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c75636 u0 h0 u1 h1 u2 u3 u4 h2
  have c101268 : R 7 4 → R 5 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75668 u0 h0 u1 h1 u2 h2 u3 h3
  have c101274 : R 7 5 → R 5 0 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c75684 u0 h0 h1 u1 u2 u3 u4 h2
  have c101332 : R 7 5 → R 5 2 → R 4 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 6 7 := Classical.byContradiction (fun h => c35 h)
    have u1 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u2 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c75812 u0 h0 h1 u1 u2 h2 u3 h3
  have c101956 : R 7 2 → R 6 0 → ¬ exits 1 → False := by
    intro h0 h1 h2
    have u0 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u1 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u2 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u3 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u4 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c79412 h0 u0 u1 u2 u3 h1 u4 h2
  have c102464 : R 7 3 → R 6 0 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    have u1 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u2 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u4 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    exact c81144 h0 u0 u1 u2 h1 u3 u4 h2
  have c102948 : R 7 4 → R 6 0 → ¬ exits 3 → False := by
    intro h0 h1 h2
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u3 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u4 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    exact c82836 h0 u0 u1 h1 u2 u3 u4 h2
  have c102964 : R 7 4 → R 6 2 → R 3 0 → ¬ exits 1 → False := by
    intro h0 h1 h2 h3
    have u0 : R 4 5 := Classical.byContradiction (fun h => c33 h)
    have u1 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u2 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u3 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    exact c82868 h0 u0 u1 h1 u2 h2 u3 h3
  have c103366 : R 7 5 → R 6 0 → ¬ exits 4 → False := by
    intro h0 h1 h2
    have u0 : R 5 6 := Classical.byContradiction (fun h => c34 h)
    have u1 : R 0 1 := Classical.byContradiction (fun h => c29 h)
    have u2 : R 1 2 := Classical.byContradiction (fun h => c30 h)
    have u3 : R 2 3 := Classical.byContradiction (fun h => c31 h)
    have u4 : R 3 4 := Classical.byContradiction (fun h => c32 h)
    exact c84324 h0 u0 h1 u1 u2 u3 u4 h2
  have c103472 : ¬ R 4 6 → ¬ R 2 7 → R 7 3 → ¬ R 4 7 → exits 2 → exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 0 := Classical.byContradiction (fun h => c86047 h5 h h0 h3)
    have u1 : R 4 2 := Classical.byContradiction (fun h => c86051 h5 h h0 h3)
    have u2 : ¬ R 2 5 := fun h => c86136 h h2 u0
    have u3 : ¬ R 2 4 := fun h => c15 h u1
    exact c86029 h4 u3 u2 h1
  have c103473 : ¬ R 2 7 → R 7 3 → ¬ R 4 7 → R 7 5 → exits 2 → exits 3 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have u0 : ¬ R 3 7 := fun h => c22 h h1
    have u1 : ¬ R 5 7 := fun h => c27 h h3
    have u2 : R 4 6 := Classical.byContradiction (fun h => c103472 h h0 h1 h2 h4 h6)
    have u3 : ¬ R 5 0 := fun h => c86096 u2 h3 h
    have u4 : R 5 2 := Classical.byContradiction (fun h => c86056 h7 u3 h u1)
    have u5 : R 5 3 := Classical.byContradiction (fun h => c86057 h7 u3 h u1)
    have u6 : ¬ R 2 5 := fun h => c16 h u4
    have u7 : ¬ R 3 5 := fun h => c20 h u5
    have u8 : R 2 4 := Classical.byContradiction (fun h => c86029 h4 h u6 h0)
    have u9 : R 3 0 := Classical.byContradiction (fun h => c86036 h5 h u7 u0)
    exact c86112 u8 h1 u9
  have c103474 : R 4 6 → ¬ R 1 7 → ¬ R 6 0 → R 7 5 → exits 1 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 5 7 := fun h => c27 h h3
    have u1 : ¬ R 6 4 := fun h => c24 h0 h
    have u2 : ¬ R 5 0 := fun h => c86096 h0 h3 h
    have u3 : R 6 1 := Classical.byContradiction (fun h => c86064 h6 h2 h u1)
    have u4 : R 5 1 := Classical.byContradiction (fun h => c86054 h5 u2 h u0)
    have u5 : ¬ R 1 6 := fun h => c12 h u3
    have u6 : ¬ R 1 5 := fun h => c11 h u4
    exact c86021 h4 u6 u5 h1
  have c103475 : R 7 3 → R 7 4 → R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7 h8
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 4 7 := fun h => c25 h h1
    have u3 : ¬ R 3 7 := fun h => c22 h h0
    have u4 : R 2 7 := Classical.byContradiction (fun h => c103473 h h0 u2 h2 h4 h5 h6 h7)
    have u5 : ¬ R 7 2 := fun h => c18 u4 h
    have u6 : ¬ R 6 0 := fun h => c86162 u4 h0 h
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86072 u1 u0 h u5)
    have u8 : ¬ R 1 7 := fun h => c13 h u7
    have u9 : ¬ R 4 6 := fun h => c103474 h u8 u6 h2 h3 h7 h8
    have u10 : R 4 0 := Classical.byContradiction (fun h => c86047 h6 h u9 u2)
    have u11 : R 4 1 := Classical.byContradiction (fun h => c86050 h6 h u9 u2)
    have u12 : ¬ R 3 5 := fun h => c86100 h h1 u10
    have u13 : ¬ R 1 4 := fun h => c10 h u11
    have u14 : R 3 1 := Classical.byContradiction (fun h => c86039 h5 h u12 u3)
    have u15 : R 1 3 := Classical.byContradiction (fun h => c86014 h3 h u13 u8)
    exact c9 u15 u14
  have c103476 : ¬ R 4 6 → ¬ R 1 7 → R 7 2 → ¬ R 4 7 → exits 1 → exits 4 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : R 4 0 := Classical.byContradiction (fun h => c86047 h5 h h0 h3)
    have u1 : R 4 1 := Classical.byContradiction (fun h => c86050 h5 h h0 h3)
    have u2 : ¬ R 1 5 := fun h => c86404 h h2 u0
    have u3 : ¬ R 1 4 := fun h => c10 h u1
    exact c86019 h4 u3 u2 h1
  have c103477 : R 7 4 → R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6 h7
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 5 7 := fun h => c27 h h1
    have u3 : ¬ R 4 7 := fun h => c25 h h0
    have u4 : ¬ R 7 3 := fun h => c103475 h h0 h1 h2 h3 h4 h5 h6 h7
    have u5 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u4)
    have u6 : R 7 2 := Classical.byContradiction (fun h => c86076 u1 u0 h u4)
    have u7 : ¬ R 1 7 := fun h => c13 h u5
    have u8 : R 4 6 := Classical.byContradiction (fun h => c103476 h u7 u6 u3 h2 h5)
    have u9 : ¬ R 5 0 := fun h => c86096 u8 h1 h
    have u10 : R 6 0 := Classical.byContradiction (fun h => c103474 u8 u7 h h1 h2 h6 h7)
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86054 h6 u9 h u2)
    have u12 : R 5 3 := Classical.byContradiction (fun h => c86057 h6 u9 h u2)
    have u13 : ¬ R 3 7 := fun h => c86108 h h0 u10
    have u14 : ¬ R 1 5 := fun h => c11 h u11
    have u15 : ¬ R 3 5 := fun h => c20 h u12
    have u16 : R 3 1 := Classical.byContradiction (fun h => c86039 h4 h u15 u13)
    have u17 : R 1 3 := Classical.byContradiction (fun h => c86016 h2 h u14 u7)
    exact c9 u17 u16
  have c103478 : ¬ R 1 5 → ¬ R 7 4 → exits 1 → exits 3 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 3 := Classical.byContradiction (fun h => c86079 u0 u1 h h1)
    have u3 : ¬ R 3 7 := fun h => c22 h u2
    have u4 : R 7 1 := Classical.byContradiction (fun h => c86074 u0 u1 h h1)
    have u5 : ¬ R 1 7 := fun h => c13 h u4
    have u6 : R 7 2 := Classical.byContradiction (fun h => c86077 u0 u1 h h1)
    have u7 : R 1 3 := Classical.byContradiction (fun h => c86016 h2 h h0 u5)
    have u8 : R 1 4 := Classical.byContradiction (fun h => c86019 h2 h h0 u5)
    have u9 : ¬ R 3 1 := fun h => c9 u7 h
    have u10 : ¬ R 3 0 := fun h => c86296 u8 u6 h
    exact c86034 h3 u10 u9 u3
  have c103479 : R 7 5 → exits 1 → exits 2 → exits 3 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4 h5 h6
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 5 7 := fun h => c27 h h0
    have u3 : ¬ R 7 4 := fun h => c103477 h h0 h1 h2 h3 h4 h5 h6
    have u4 : R 7 1 := Classical.byContradiction (fun h => c86074 u1 u0 h u3)
    have u5 : R 7 2 := Classical.byContradiction (fun h => c86077 u1 u0 h u3)
    have u6 : R 7 3 := Classical.byContradiction (fun h => c86079 u1 u0 h u3)
    have u7 : ¬ R 1 7 := fun h => c13 h u4
    have u8 : ¬ R 2 7 := fun h => c18 h u5
    have u9 : R 4 7 := Classical.byContradiction (fun h => c103473 u8 u6 h h0 h2 h3 h4 h5)
    have u10 : ¬ R 6 0 := fun h => c86098 u9 h0 h
    have u11 : ¬ R 4 6 := fun h => c103474 h u7 u10 h0 h1 h5 h6
    have u12 : R 1 5 := Classical.byContradiction (fun h => c103478 h u3 h1 h3)
    have u13 : ¬ R 5 1 := fun h => c11 u12 h
    have u14 : ¬ R 4 0 := fun h => c86404 u12 u5 h
    have u15 : R 5 2 := Classical.byContradiction (fun h => c86059 h5 u13 h u2)
    have u16 : R 4 2 := Classical.byContradiction (fun h => c86045 h4 u14 h u11)
    have u17 : ¬ R 2 5 := fun h => c16 h u15
    have u18 : ¬ R 2 4 := fun h => c15 h u16
    exact c86029 h2 u18 u17 u8
  have c103480 : R 1 5 → ¬ R 7 5 → exits 2 → exits 4 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 4 := Classical.byContradiction (fun h => c86081 u0 u1 h h1)
    have u3 : ¬ R 4 7 := fun h => c25 h u2
    have u4 : R 7 2 := Classical.byContradiction (fun h => c86078 u0 u1 h h1)
    have u5 : ¬ R 2 7 := fun h => c18 h u4
    have u6 : R 7 3 := Classical.byContradiction (fun h => c86080 u0 u1 h h1)
    have u7 : ¬ R 4 0 := fun h => c86404 h0 u4 h
    have u8 : R 4 2 := Classical.byContradiction (fun h => c86046 h3 u7 h u3)
    have u9 : ¬ R 2 4 := fun h => c15 h u8
    have u10 : ¬ R 2 0 := fun h => c86406 h0 u6 u8 h
    exact c86024 h2 u10 u9 u5
  have c103481 : exits 1 → exits 2 → exits 6 → exits 3 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4 h5
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ R 7 5 := fun h => c103479 h h0 h1 h3 h4 h5 h2
    have u3 : R 7 1 := Classical.byContradiction (fun h => c86075 u0 u1 h u2)
    have u4 : R 7 2 := Classical.byContradiction (fun h => c86078 u0 u1 h u2)
    have u5 : R 7 3 := Classical.byContradiction (fun h => c86080 u0 u1 h u2)
    have u6 : ¬ R 1 7 := fun h => c13 h u3
    have u7 : ¬ R 3 7 := fun h => c22 h u5
    have u8 : ¬ R 1 5 := fun h => c103480 h u2 h1 h4
    have u9 : R 1 3 := Classical.byContradiction (fun h => c86016 h0 h u8 u6)
    have u10 : R 1 4 := Classical.byContradiction (fun h => c86019 h0 h u8 u6)
    have u11 : ¬ R 3 1 := fun h => c9 u9 h
    have u12 : ¬ R 3 0 := fun h => c86296 u10 u4 h
    exact c86034 h3 u12 u11 u7
  have c103482 : R 7 2 → ¬ exits 1 → False := by
    intro h0 h1
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ R 2 0 := fun h => c93835 h0 h h1
    have u3 : ¬ R 3 0 := fun h => c96286 h0 h h1
    have u4 : ¬ R 4 0 := fun h => c98743 h0 h h1
    have u5 : ¬ R 5 0 := fun h => c101004 h0 h h1
    have u6 : ¬ R 6 0 := fun h => c101956 h0 h h1
    exact c86011 u0 u2 u3 u4 u5 u6 u1
  have c103483 : ¬ R 3 0 → ¬ R 7 2 → exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 h1 h)
    have u3 : ¬ R 5 7 := fun h => c27 h u2
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 h1 h)
    have u5 : ¬ R 3 7 := fun h => c22 h u4
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 h1 h)
    have u7 : R 3 6 := Classical.byContradiction (fun h => c86037 h2 h0 h u5)
    have u8 : R 3 5 := Classical.byContradiction (fun h => c86036 h2 h0 h u5)
    have u9 : ¬ R 5 0 := fun h => c86106 u7 u6 h
    have u10 : ¬ R 5 3 := fun h => c20 u8 h
    exact c86057 h3 u9 u10 u3
  have c103484 : exits 2 → exits 3 → exits 6 → exits 5 → exits 4 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ exits 1 := fun h => c103481 h h0 h2 h1 h4 h3
    have u3 : ¬ R 7 2 := fun h => c103482 h u2
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 u3 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 u3 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 u3 h)
    have u7 : ¬ R 4 7 := fun h => c25 h u5
    have u8 : R 2 7 := Classical.byContradiction (fun h => c103473 h u4 u7 u6 h0 h1 h4 h3)
    have u9 : ¬ R 6 0 := fun h => c86162 u8 u4 h
    have u10 : R 3 0 := Classical.byContradiction (fun h => c103483 h u3 h1 h3)
    have u11 : ¬ R 6 2 := fun h => c102964 u5 h u10 u2
    have u12 : ¬ R 6 3 := fun h => c86170 u8 u5 h u10
    exact c86065 h2 u9 u11 u12
  have c103485 : ¬ R 7 2 → ¬ exits 2 → exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 3 := Classical.byContradiction (fun h => c86076 u1 u0 h0 h)
    have u3 : R 3 0 := Classical.byContradiction (fun h => c103483 h h0 h2 h3)
    exact c96288 u2 u3 h1
  have c103486 : R 3 0 → R 7 2 → ¬ exits 2 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 1 3 := fun h => c86183 h h1 h2
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 h1 h)
    have u4 : ¬ R 1 4 := fun h => c92809 h0 h h1 h2
    have u5 : ¬ R 7 3 := fun h => c96288 h h0 h2
    have u6 : R 1 7 := Classical.byContradiction (fun h => c86014 u3 u2 u4 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    exact c13 u6 u7
  have c103487 : ¬ R 7 3 → ¬ R 1 3 → R 7 2 → exits 4 → exits 5 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h2 h)
    have u3 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 h0 h)
    have u4 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 h0 h)
    have u5 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h h0)
    have u6 : ¬ R 4 7 := fun h => c25 h u3
    have u7 : ¬ R 5 7 := fun h => c27 h u4
    have u8 : ¬ R 1 7 := fun h => c13 h u5
    have u9 : R 4 6 := Classical.byContradiction (fun h => c103476 h u8 h2 u6 u2 h3)
    have u10 : R 1 5 := Classical.byContradiction (fun h => c86016 u2 h1 h u8)
    have u11 : ¬ R 5 0 := fun h => c86096 u9 u4 h
    have u12 : ¬ R 5 1 := fun h => c11 u10 h
    exact c86054 h4 u11 u12 u7
  have c103488 : exits 3 → exits 4 → exits 6 → exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : ¬ exits 2 := fun h => c103484 h h0 h2 h3 h1
    have u3 : R 7 2 := Classical.byContradiction (fun h => c103485 h u2 h0 h3)
    have u4 : ¬ R 1 3 := fun h => c86183 h u3 u2
    have u5 : ¬ R 3 0 := fun h => c103486 h u3 u2
    have u6 : R 7 3 := Classical.byContradiction (fun h => c103487 h u4 u3 h1 h3)
    have u7 : ¬ R 3 7 := fun h => c22 h u6
    have u8 : ¬ R 4 0 := fun h => c98767 u6 h u2
    have u9 : ¬ R 5 0 := fun h => c101140 u6 h u2
    have u10 : ¬ R 6 0 := fun h => c102464 u6 h u2
    have u11 : R 3 6 := Classical.byContradiction (fun h => c86037 h0 u5 h u7)
    have u12 : R 3 1 := Classical.byContradiction (fun h => c86034 h0 u5 h u7)
    have u13 : R 3 5 := Classical.byContradiction (fun h => c86036 h0 u5 h u7)
    have u14 : R 2 0 := Classical.byContradiction (fun h => c86011 u0 h u5 u8 u9 u10 u1)
    have u15 : ¬ R 6 3 := fun h => c21 u11 h
    have u16 : ¬ R 0 4 := fun h => c87406 h u6 u12 u2
    have u17 : ¬ R 5 3 := fun h => c20 u13 h
    have u18 : ¬ R 0 2 := fun h => c2 h u14
    have u19 : exits 0 := Classical.byContradiction (fun h => c96290 u6 u12 u14 h)
    have u20 : R 6 4 := Classical.byContradiction (fun h => c86067 h2 u10 u15 h)
    have u21 : R 6 1 := Classical.byContradiction (fun h => c86063 h2 u10 h u15)
    have u22 : R 5 7 := Classical.byContradiction (fun h => c86057 h3 u9 u17 h)
    have u23 : ¬ R 0 6 := fun h => c88063 h u20 u22 u6 u12 u2
    have u24 : ¬ R 0 7 := fun h => c88367 h u6 u21 u2
    exact c64 u19 u18 u16 u23 u24
  have c103489 : ¬ exits 2 → R 7 2 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ exits 3 := fun h => c103488 h h2 h4 h3
    have u1 : ¬ R 1 4 := fun h => c86295 h h1 u0
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h1 h)
    have u3 : ¬ R 1 3 := fun h => c86183 h h1 h0
    have u4 : R 7 3 := Classical.byContradiction (fun h => c103487 h u3 h1 h2 h3)
    have u5 : R 1 7 := Classical.byContradiction (fun h => c86014 u2 u3 u1 h)
    have u6 : R 1 6 := Classical.byContradiction (fun h => c86013 u2 u3 u1 h)
    have u7 : ¬ R 6 0 := fun h => c102464 u4 h h0
    have u8 : ¬ R 6 2 := fun h => c86545 u5 u4 h h0
    have u9 : ¬ R 6 1 := fun h => c12 u6 h
    exact c86062 h4 u7 u9 u8
  have c103490 : R 7 3 → exits 2 → R 7 2 → ¬ exits 3 → exits 5 → False := by
    intro h0 h1 h2 h3 h4
    have u0 : ¬ R 1 4 := fun h => c86295 h h2 h3
    have u1 : exits 1 := Classical.byContradiction (fun h => c103482 h2 h)
    have u2 : ¬ R 2 7 := fun h => c18 h h2
    have u3 : ¬ R 2 4 := fun h => c86111 h h0 h3
    have u4 : R 2 0 := Classical.byContradiction (fun h => c86024 h1 h u3 u2)
    have u5 : R 2 5 := Classical.byContradiction (fun h => c86029 h1 u3 h u2)
    have u6 : R 2 6 := Classical.byContradiction (fun h => c86030 h1 u3 h u2)
    have u7 : ¬ R 1 3 := fun h => c96282 h2 u4 h h3
    have u8 : ¬ R 5 2 := fun h => c16 u5 h
    have u9 : ¬ R 5 0 := fun h => c86156 u6 h0 h
    have u10 : R 1 5 := Classical.byContradiction (fun h => c86012 u1 u7 u0 h)
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86052 h4 u9 h u8)
    exact c11 u10 u11
  have c103491 : R 7 2 → exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ exits 3 := fun h => c103488 h h1 h3 h2
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 h0 h)
    have u4 : exits 2 := Classical.byContradiction (fun h => c103489 h h0 h1 h2 h3)
    have u5 : ¬ R 7 3 := fun h => c103490 h u4 h0 u2 h2
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 u5 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 u5 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 6 0 := fun h => c102948 u6 h u2
    have u11 : ¬ R 1 7 := fun h => c13 h u8
    have u12 : R 4 6 := Classical.byContradiction (fun h => c103476 h u11 h0 u9 u3 h1)
    exact c103474 u12 u11 u10 u7 u3 h2 h3
  have c103492 : exits 4 → exits 5 → exits 6 → False := by
    intro h0 h1 h2
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u3 : ¬ exits 3 := fun h => c103488 h h0 h2 h1
    have u4 : ¬ R 7 2 := fun h => c103491 h h0 h1 h2
    have u5 : R 7 3 := Classical.byContradiction (fun h => c86076 u2 u1 u4 h)
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86077 u2 u1 u4 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86078 u2 u1 u4 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86072 u2 u1 h u4)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 4 0 := fun h => c98773 u6 h u3
    have u11 : ¬ R 5 0 := fun h => c101252 u6 h u3
    have u12 : ¬ R 6 0 := fun h => c102948 u6 h u3
    have u13 : ¬ R 1 7 := fun h => c13 h u8
    have u14 : R 4 6 := Classical.byContradiction (fun h => c86047 h0 u10 h u9)
    have u15 : R 4 2 := Classical.byContradiction (fun h => c86046 h0 u10 h u9)
    have u16 : ¬ exits 1 := fun h => c103474 u14 u13 u12 u7 h h1 h2
    have u17 : ¬ R 2 0 := fun h => c98771 u5 u15 h u16
    have u18 : ¬ R 3 0 := fun h => c98789 u6 u15 h u16
    exact c86011 u0 u17 u18 u10 u11 u12 u1
  have c103493 : ¬ R 7 2 → ¬ exits 4 → exits 5 → False := by
    intro h0 h1 h2
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u3 : R 7 3 := Classical.byContradiction (fun h => c86076 u0 u1 h0 h)
    have u4 : R 7 4 := Classical.byContradiction (fun h => c86077 u0 u1 h0 h)
    have u5 : R 7 5 := Classical.byContradiction (fun h => c86078 u0 u1 h0 h)
    have u6 : R 7 1 := Classical.byContradiction (fun h => c86072 u0 u1 h h0)
    have u7 : ¬ R 5 7 := fun h => c27 h u5
    have u8 : ¬ R 5 0 := fun h => c101274 u5 h h1
    have u9 : ¬ R 6 0 := fun h => c103366 u5 h h1
    have u10 : ¬ R 1 7 := fun h => c13 h u6
    have u11 : R 5 1 := Classical.byContradiction (fun h => c86054 h2 u8 h u7)
    have u12 : R 5 2 := Classical.byContradiction (fun h => c86056 h2 u8 h u7)
    have u13 : ¬ R 1 5 := fun h => c11 h u11
    have u14 : ¬ R 1 6 := fun h => c86515 h u5 u12 h1
    have u15 : ¬ exits 1 := fun h => c86021 h u13 u14 u10
    have u16 : ¬ R 2 0 := fun h => c101144 u3 u12 h u15
    have u17 : ¬ R 3 0 := fun h => c101268 u4 u12 h u15
    have u18 : ¬ R 4 0 := fun h => c101332 u5 u12 h u15
    exact c86011 u2 u16 u17 u18 u8 u9 u1
  have c103494 : ¬ R 1 7 → ¬ R 3 7 → ¬ R 1 5 → R 7 2 → False := by
    intro h0 h1 h2 h3
    have u0 : exits 1 := Classical.byContradiction (fun h => c103482 h3 h)
    have u1 : R 1 3 := Classical.byContradiction (fun h => c86016 u0 h h2 h0)
    have u2 : R 1 4 := Classical.byContradiction (fun h => c86019 u0 h h2 h0)
    have u3 : ¬ R 3 1 := fun h => c9 u1 h
    have u4 : exits 3 := Classical.byContradiction (fun h => c86295 u2 h3 h)
    have u5 : ¬ R 3 0 := fun h => c86296 u2 h3 h
    exact c86034 u4 u5 u3 h1
  have c103495 : R 7 3 → ¬ exits 4 → exits 5 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103493 h h1 h2)
    have u3 : ¬ R 1 5 := fun h => c86403 h u2 h1
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u5 : ¬ R 2 7 := fun h => c18 h u2
    have u6 : ¬ R 3 7 := fun h => c22 h h0
    have u7 : ¬ R 2 5 := fun h => c86135 h h0 h1
    have u8 : R 1 7 := Classical.byContradiction (fun h => c103494 h u6 u3 u2)
    have u9 : ¬ R 7 1 := fun h => c13 u8 h
    have u10 : R 7 5 := Classical.byContradiction (fun h => c86075 u1 u0 u9 h)
    have u11 : ¬ R 5 7 := fun h => c27 h u10
    have u12 : ¬ R 5 0 := fun h => c101274 u10 h h1
    have u13 : R 5 2 := Classical.byContradiction (fun h => c86056 h2 u12 h u11)
    have u14 : R 5 3 := Classical.byContradiction (fun h => c86057 h2 u12 h u11)
    have u15 : ¬ R 1 6 := fun h => c86515 h u10 u13 h1
    have u16 : ¬ R 2 6 := fun h => c86159 h u10 u14 h1
    have u17 : R 1 3 := Classical.byContradiction (fun h => c86015 u4 h u3 u15)
    have u18 : ¬ exits 2 := fun h => c86031 h u7 u16 u5
    exact c86183 u17 u2 u18
  have c103496 : ¬ exits 4 → exits 5 → False := by
    intro h0 h1
    have u0 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103493 h h0 h1)
    have u3 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u4 : ¬ R 1 5 := fun h => c86403 h u2 h0
    have u5 : ¬ R 7 3 := fun h => c103495 h h0 h1
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86080 u0 u1 u5 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u0 u1 h u5)
    have u8 : ¬ R 5 7 := fun h => c27 h u6
    have u9 : ¬ R 5 0 := fun h => c101274 u6 h h0
    have u10 : ¬ R 1 7 := fun h => c13 h u7
    have u11 : R 5 2 := Classical.byContradiction (fun h => c86056 h1 u9 h u8)
    have u12 : R 1 6 := Classical.byContradiction (fun h => c86021 u3 u4 h u10)
    exact c86515 u12 u6 u11 h0
  have c103497 : exits 5 → exits 6 → False := by
    intro h0 h1
    have u0 : ¬ exits 4 := fun h => c103492 h h0 h1
    exact c103496 u0 h0
  have c103498 : R 7 2 → ¬ exits 4 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 h0 h)
    have u3 : ¬ R 1 6 := fun h => c86497 h h0 h2
    have u4 : ¬ R 1 5 := fun h => c86403 h h0 h1
    have u5 : R 1 7 := Classical.byContradiction (fun h => c86021 u2 u4 u3 h)
    have u6 : R 1 3 := Classical.byContradiction (fun h => c86015 u2 h u4 u3)
    have u7 : R 1 4 := Classical.byContradiction (fun h => c86018 u2 h u4 u3)
    have u8 : ¬ R 7 1 := fun h => c13 u5 h
    have u9 : ¬ R 3 1 := fun h => c9 u6 h
    have u10 : exits 3 := Classical.byContradiction (fun h => c86295 u7 h0 h)
    have u11 : ¬ R 3 0 := fun h => c86296 u7 h0 h
    have u12 : R 7 3 := Classical.byContradiction (fun h => c86073 u1 u0 u8 h)
    have u13 : R 3 7 := Classical.byContradiction (fun h => c86034 u10 u11 u9 h)
    exact c22 u13 u12
  have c103499 : ¬ exits 4 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u3 : ¬ R 7 2 := fun h => c103498 h h0 h1
    have u4 : R 7 3 := Classical.byContradiction (fun h => c86076 u2 u1 u3 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86077 u2 u1 u3 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86078 u2 u1 u3 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86072 u2 u1 h u3)
    have u8 : ¬ R 3 7 := fun h => c22 h u4
    have u9 : ¬ R 2 6 := fun h => c86155 h u4 h1
    have u10 : ¬ R 2 5 := fun h => c86135 h u4 h0
    have u11 : ¬ R 3 6 := fun h => c86105 h u5 h1
    have u12 : ¬ R 3 5 := fun h => c86099 h u5 h0
    have u13 : ¬ R 5 0 := fun h => c101274 u6 h h0
    have u14 : ¬ R 6 0 := fun h => c103366 u6 h h0
    have u15 : ¬ R 0 5 := fun h => c87760 h u7 h0
    have u16 : ¬ R 0 6 := fun h => c88083 h u7 h1
    have u17 : ¬ exits 3 := fun h => c86041 h u12 u11 u8
    have u18 : ¬ R 2 4 := fun h => c86111 h u4 u17
    have u19 : ¬ R 4 0 := fun h => c98773 u5 h u17
    have u20 : ¬ R 0 4 := fun h => c87403 h u7 u17
    have u21 : ¬ exits 2 := fun h => c86028 h u18 u10 u9
    have u22 : ¬ R 3 0 := fun h => c96288 u4 h u21
    have u23 : ¬ R 0 3 := fun h => c87031 h u7 u21
    have u24 : R 2 0 := Classical.byContradiction (fun h => c86011 u0 h u22 u19 u13 u14 u1)
    have u25 : ¬ exits 0 := fun h => c66 h u23 u20 u15 u16
    exact c93833 u7 u24 u25
  have c103500 : ¬ R 7 2 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103499 h h1)
    have u3 : R 7 3 := Classical.byContradiction (fun h => c86076 u1 u0 h0 h)
    have u4 : R 7 4 := Classical.byContradiction (fun h => c86077 u1 u0 h0 h)
    have u5 : R 7 5 := Classical.byContradiction (fun h => c86078 u1 u0 h0 h)
    have u6 : ¬ R 2 6 := fun h => c86155 h u3 h1
    have u7 : ¬ R 4 7 := fun h => c25 h u4
    have u8 : ¬ R 4 6 := fun h => c86095 h u5 h1
    have u9 : R 4 0 := Classical.byContradiction (fun h => c86047 u2 h u8 u7)
    have u10 : R 4 2 := Classical.byContradiction (fun h => c86051 u2 h u8 u7)
    have u11 : exits 2 := Classical.byContradiction (fun h => c98767 u3 u9 h)
    have u12 : ¬ R 2 5 := fun h => c101118 u3 u9 h h1
    have u13 : ¬ R 2 4 := fun h => c15 h u10
    exact c86028 u11 u13 u12 u6
  have c103501 : exits 2 → ¬ R 4 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2 h3
    have u0 : ¬ R 2 6 := fun h => c86155 h h2 h3
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103500 h h3)
    have u2 : ¬ R 2 7 := fun h => c18 h u1
    have u3 : exits 4 := Classical.byContradiction (fun h => c103499 h h3)
    have u4 : R 2 5 := Classical.byContradiction (fun h => c86031 h0 h u0 u2)
    have u5 : R 2 4 := Classical.byContradiction (fun h => c86030 h0 h u0 u2)
    have u6 : ¬ R 4 0 := fun h => c86136 u4 h2 h
    have u7 : ¬ R 4 2 := fun h => c15 u5 h
    exact c86045 u3 u6 u7 h1
  have c103502 : ¬ R 4 6 → R 7 3 → ¬ exits 5 → False := by
    intro h0 h1 h2
    have u0 : R 7 2 := Classical.byContradiction (fun h => c103500 h h2)
    have u1 : ¬ R 1 6 := fun h => c86497 h u0 h2
    have u2 : exits 1 := Classical.byContradiction (fun h => c103482 u0 h)
    have u3 : exits 4 := Classical.byContradiction (fun h => c103499 h h2)
    have u4 : ¬ exits 2 := fun h => c103501 h h0 h1 h2
    have u5 : ¬ R 1 3 := fun h => c86183 h u0 u4
    have u6 : ¬ R 4 0 := fun h => c98767 h1 h u4
    have u7 : R 1 4 := Classical.byContradiction (fun h => c86013 u2 u5 h u1)
    have u8 : R 4 1 := Classical.byContradiction (fun h => c86043 u3 u6 h h0)
    exact c10 u7 u8
  have c103503 : R 7 3 → ¬ exits 5 → False := by
    intro h0 h1
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103500 h h1)
    have u3 : ¬ R 1 6 := fun h => c86497 h u2 h1
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u2 h)
    have u5 : exits 4 := Classical.byContradiction (fun h => c103499 h h1)
    have u6 : ¬ R 3 7 := fun h => c22 h h0
    have u7 : R 4 6 := Classical.byContradiction (fun h => c103502 h h0 h1)
    have u8 : ¬ R 7 5 := fun h => c86095 u7 h h1
    have u9 : R 7 1 := Classical.byContradiction (fun h => c86075 u1 u0 h u8)
    have u10 : ¬ R 1 7 := fun h => c13 h u9
    have u11 : R 1 5 := Classical.byContradiction (fun h => c103494 u10 u6 h u2)
    have u12 : R 1 3 := Classical.byContradiction (fun h => c86017 u4 h u3 u10)
    have u13 : ¬ exits 2 := fun h => c103480 u11 u8 h u5
    exact c86183 u12 u2 u13
  have c103504 : ¬ exits 5 → False := by
    intro h0
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103499 h h0)
    have u3 : R 7 2 := Classical.byContradiction (fun h => c103500 h h0)
    have u4 : exits 1 := Classical.byContradiction (fun h => c103482 u3 h)
    have u5 : ¬ R 7 3 := fun h => c103503 h h0
    have u6 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 u5 h)
    have u7 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 u5 h)
    have u8 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h u5)
    have u9 : ¬ R 4 7 := fun h => c25 h u6
    have u10 : ¬ R 4 6 := fun h => c86095 h u7 h0
    have u11 : ¬ R 1 7 := fun h => c13 h u8
    exact c103476 u10 u11 u3 u9 u4 u2
  have c103505 : exits 6 → False := by
    intro h0
    have u0 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    exact c103497 u0 h0
  have c103506 : ¬ exits 4 → False := by
    intro h0
    have u0 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    exact c103496 h0 u0
  have c103507 : ¬ R 7 3 → False := by
    intro h0
    have u0 : ¬ R 7 0 := fun h => c86094 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u3 : ¬ exits 6 := fun h => c103505 h
    have u4 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u5 : R 7 4 := Classical.byContradiction (fun h => c86079 u1 u0 h0 h)
    have u6 : R 7 5 := Classical.byContradiction (fun h => c86080 u1 u0 h0 h)
    have u7 : R 7 1 := Classical.byContradiction (fun h => c86073 u1 u0 h h0)
    have u8 : R 7 2 := Classical.byContradiction (fun h => c86076 u1 u0 h h0)
    have u9 : R 1 3 := Classical.byContradiction (fun h => c103487 h0 h u8 u2 u4)
    have u10 : ¬ R 3 7 := fun h => c86107 h u5 u3
    have u11 : ¬ R 5 7 := fun h => c27 h u6
    have u12 : ¬ R 1 7 := fun h => c13 h u7
    have u13 : ¬ R 2 7 := fun h => c18 h u8
    have u14 : exits 2 := Classical.byContradiction (fun h => c86183 u9 u8 h)
    have u15 : ¬ R 2 0 := fun h => c86184 u9 u8 h
    have u16 : R 1 5 := Classical.byContradiction (fun h => c103494 u12 u10 h u8)
    have u17 : R 2 5 := Classical.byContradiction (fun h => c86026 u14 u15 h u13)
    have u18 : ¬ R 5 1 := fun h => c11 u16 h
    have u19 : ¬ R 5 2 := fun h => c16 u17 h
    exact c86059 u4 u18 u19 u11
  have c103508 : R 3 7 → False := by
    intro h0
    have u0 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    exact c22 h0 u0
  have c103509 : R 2 7 → False := by
    intro h0
    have u0 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u1 : ¬ exits 6 := fun h => c103505 h
    exact c86161 h0 u0 u1
  have c103510 : exits 2 → R 7 5 → False := by
    intro h0 h1
    have u0 : ¬ exits 6 := fun h => c103505 h
    have u1 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u2 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u3 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u4 : ¬ R 2 7 := fun h => c103509 h
    have u5 : ¬ R 4 7 := fun h => c86097 h h1 u0
    have u6 : ¬ R 5 7 := fun h => c27 h h1
    have u7 : R 4 6 := Classical.byContradiction (fun h => c103472 h u4 u2 u5 h0 u1)
    have u8 : ¬ exits 3 := fun h => c103473 u4 u2 u5 h1 h0 h u1 u3
    have u9 : ¬ R 5 0 := fun h => c86096 u7 h1 h
    have u10 : ¬ R 2 4 := fun h => c86111 h u2 u8
    have u11 : R 5 2 := Classical.byContradiction (fun h => c86056 u3 u9 h u6)
    have u12 : R 2 5 := Classical.byContradiction (fun h => c86029 h0 u10 h u4)
    exact c16 u12 u11
  have c103511 : R 7 5 → False := by
    intro h0
    have u0 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    have u1 : ¬ R 7 0 := fun h => c86094 h
    have u2 : enters 0 := Classical.byContradiction (fun h => c86093 h)
    have u3 : exits 5 := Classical.byContradiction (fun h => c103504 h)
    have u4 : ¬ exits 6 := fun h => c103505 h
    have u5 : R 7 3 := Classical.byContradiction (fun h => c103507 h)
    have u6 : ¬ R 5 7 := fun h => c27 h h0
    have u7 : ¬ R 4 7 := fun h => c86097 h h0 u4
    have u8 : ¬ exits 2 := fun h => c103510 h h0
    have u9 : ¬ R 3 0 := fun h => c96288 u5 h u8
    have u10 : ¬ R 4 0 := fun h => c98767 u5 h u8
    have u11 : ¬ R 5 0 := fun h => c101140 u5 h u8
    have u12 : ¬ R 6 0 := fun h => c102464 u5 h u8
    have u13 : R 4 6 := Classical.byContradiction (fun h => c86047 u0 u10 h u7)
    have u14 : R 4 1 := Classical.byContradiction (fun h => c86044 u0 u10 h u7)
    have u15 : R 4 2 := Classical.byContradiction (fun h => c86046 u0 u10 h u7)
    have u16 : R 2 0 := Classical.byContradiction (fun h => c86011 u2 h u9 u10 u11 u12 u1)
    have u17 : R 5 2 := Classical.byContradiction (fun h => c86056 u3 u11 h u6)
    have u18 : ¬ R 1 4 := fun h => c10 h u14
    have u19 : ¬ R 1 7 := fun h => c90750 u16 h u5 u4
    have u20 : exits 1 := Classical.byContradiction (fun h => c98771 u5 u15 u16 h)
    have u21 : ¬ R 1 3 := fun h => c86191 h u13 h0 u17 u8
    exact c86014 u20 u21 u18 u19
  have c103512 : ¬ R 7 1 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86075 u1 u2 h0 u0
  have c103513 : ¬ R 7 2 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86078 u1 u2 h0 u0
  have c103514 : ¬ R 7 4 → False := by
    intro h0
    have u0 : ¬ R 7 5 := fun h => c103511 h
    have u1 : exits 7 := Classical.byContradiction (fun h => c86092 h)
    have u2 : ¬ R 7 0 := fun h => c86094 h
    exact c86081 u1 u2 h0 u0
  have c103515 : R 1 7 → False := by
    intro h0
    have u0 : R 7 1 := Classical.byContradiction (fun h => c103512 h)
    exact c13 h0 u0
  have c103517 : ¬ exits 1 → False := by
    intro h0
    have u0 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    exact c103482 u0 h0
  have c103518 : R 4 7 → False := by
    intro h0
    have u0 : R 7 4 := Classical.byContradiction (fun h => c103514 h)
    exact c25 h0 u0
  have c103519 : ¬ R 1 5 → False := by
    intro h0
    have u0 : ¬ R 1 7 := fun h => c103515 h
    have u1 : ¬ R 3 7 := fun h => c103508 h
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    exact c103494 u0 u1 h0 u2
  have c103520 : ¬ R 4 6 → False := by
    intro h0
    have u0 : ¬ R 1 7 := fun h => c103515 h
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u2 : ¬ R 4 7 := fun h => c103518 h
    have u3 : exits 1 := Classical.byContradiction (fun h => c103517 h)
    have u4 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    exact c103476 h0 u0 u1 u2 u3 u4
  have c103521 : R 5 1 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    exact c11 u0 h0
  have c103523 : R 5 7 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u2 : R 4 6 := Classical.byContradiction (fun h => c103520 h)
    have u3 : ¬ exits 6 := fun h => c103505 h
    exact c86409 u0 h0 u1 u2 u3
  have c103524 : exits 2 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : ¬ R 7 5 := fun h => c103511 h
    have u2 : exits 4 := Classical.byContradiction (fun h => c103506 h)
    exact c103480 u0 u1 h0 u2
  have c103525 : R 5 3 → False := by
    intro h0
    have u0 : R 1 5 := Classical.byContradiction (fun h => c103519 h)
    have u1 : R 4 6 := Classical.byContradiction (fun h => c103520 h)
    have u2 : R 7 2 := Classical.byContradiction (fun h => c103513 h)
    have u3 : ¬ exits 2 := fun h => c103524 h
    exact c86367 u0 h0 u1 u2 u3
  have u0 : ¬ R 5 3 := fun h => c103525 h
  have u1 : ¬ R 5 1 := fun h => c103521 h
  have u2 : exits 5 := Classical.byContradiction (fun h => c103504 h)
  have u3 : ¬ R 5 7 := fun h => c103523 h
  exact c86060 u2 u1 u0 u3

end LocalDirectedPath

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- A uniform path bound can be realized using only vertices with a predecessor. -/
theorem path_on_nonsources (n : ℕ)
    (base : ∀ (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) [DecidableRel H.Adj],
      IsOriented H → (∀ w, 4 ≤ outdegree H w) → HasDirectedPathOfLength H n)
    {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) :
    ∃ p : Fin (n + 1) → V, Function.Injective p ∧
      (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) ∧ ∀ i, ∃ u, G.Adj u (p i) := by
  classical
  let U := {w : V // ∃ u, G.Adj u w}
  let : Fintype U := Fintype.ofFinite U
  let : Nonempty U := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := deg v; omega)
    exact ⟨⟨w, v, (Finset.mem_filter.mp hw).2⟩⟩
  let H : Digraph U := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (v : U) : 4 ≤ outdegree H v := by
    have heq : outdegree H v = outdegree G v.val := by
      apply Finset.card_nbij (fun w : U => w.val)
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · exact Subtype.val_injective.injOn
      · intro w hw
        have arc := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, v.val, arc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc⟩, rfl⟩
    exact heq ▸ deg v.val
  obtain ⟨p, inj, arcs⟩ := base U H (fun a b => hor a.val b.val) hdeg
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp inj, arcs, fun i => (p i).property⟩

end DirectedPathBounds

namespace DirectedPathBounds

theorem order_of_chain {n : ℕ} {R : Fin (n + 1) → Fin (n + 1) → Prop}
    (a b : Fin (n + 1)) (m : List (Fin (n + 1)))
    (hperm : (a :: (m ++ [b])).Perm (List.finRange (n + 1)))
    (chain : (a :: (m ++ [b])).IsChain R) :
    ∃ q : Fin (n + 1) → Fin (n + 1), Function.Bijective q ∧ q 0 = a ∧
      q (Fin.last n) = b ∧ ∀ i : Fin n, R (q i.castSucc) (q i.succ) := by
  let l := a :: (m ++ [b])
  have len : l.length = n + 1 := hperm.length_eq.trans List.length_finRange
  have nd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  let q (i : Fin (n + 1)) := l[i.val]'(len.symm ▸ i.isLt)
  have inj : Function.Injective q := by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp h)
  refine ⟨q, ⟨inj, Finite.surjective_of_injective inj⟩, rfl, ?_, ?_⟩
  · have hb : l.getLast (by simp [l]) = b := by
      change ((a :: m) ++ [b]).getLast _ = b
      simp
    have ix : l.length - 1 = n := by omega
    simpa only [List.getLast_eq_getElem, ix, q, Fin.val_last] using hb
  · intro i
    exact (List.isChain_iff_getElem.mp chain) i.val (by change i.val + 1 < l.length; omega)

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

private theorem prepend_path {V : Type} (G : Digraph V) {n : ℕ} (p : Fin (n + 1) → V)
    (inj : Function.Injective p) (arcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (w : V) (arc : G.Adj w (p 0)) (fresh : w ∉ Set.range p) :
    HasDirectedPathOfLength G (n + 1) := by
  refine ⟨Fin.cons w p, Fin.cons_injective_iff.mpr ⟨fresh, inj⟩, ?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using arc
  · rw [Fin.castSucc_succ]
    simpa only [Fin.cons_succ] using arcs i

/-- If a short path cannot be lengthened, restricting the graph to its vertices
gives the finite obstruction ruled out by the exhaustive certificates. -/
private theorem obstruction_of_path {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v)
    {n : ℕ} (short : n < 8) (p : Fin (n+1) → V) (inj : Function.Injective p)
    (arcs : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (predecessors : ∀ i, ∃ v, G.Adj v (p i)) (no : ¬ HasDirectedPathOfLength G (n+1)) :
    ((∀ a b, (fun i j : Fin (n+1) => G.Adj (p i) (p j)) a b → ¬ (fun i j : Fin (n+1) => G.Adj (p i) (p j)) b a) ∧
  (∀ a b : Fin (n+1), a.val + 1 = b.val → (fun i j : Fin (n+1) => G.Adj (p i) (p j)) a b) ∧
  ∀ (a b : Fin (n+1)) (m : List (Fin (n+1))),
    (a :: (m ++ [b])).Perm (List.finRange (n+1)) → (a :: (m ++ [b])).IsChain (fun i j : Fin (n+1) => G.Adj (p i) (p j)) →
    (¬ (fun i j : Fin (n+1) => G.Adj (p i) (p j)) b a) ∧ 4 ≤ (Finset.univ.filter ((fun i j : Fin (n+1) => G.Adj (p i) (p j)) b)).card ∧ ∃ w, (fun i j : Fin (n+1) => G.Adj (p i) (p j)) w a) := by
  classical
  refine ⟨fun i j => hor (p i) (p j), ?_, ?_⟩
  · intro a b h
    let i : Fin n := ⟨a.val, by have := b.isLt; omega⟩
    have ha : i.castSucc = a := Fin.ext rfl
    have hb : i.succ = b := Fin.ext h
    simpa only [ha,hb] using arcs i
  · intro a b m perm chain
    obtain ⟨q,hq,qa,qb,hchain⟩ := order_of_chain a b m perm chain
    let r : Fin (n+1) → V := p ∘ q
    have hr : Function.Injective r := inj.comp hq.1
    have harc (i : Fin n) : G.Adj (r i.castSucc) (r i.succ) := hchain i
    have start : r 0 = p a := congrArg p qa
    have last : r (Fin.last n) = p b := congrArg p qb
    constructor
    · intro back
      have cyc (i : Fin (n+1)) : G.Adj (r i) (r (i+1)) := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.last_add_one, last, start] using back
        · simpa only [Fin.coeSucc_eq_succ] using harc j
      exact no (short_cycle_extends G 4 hor deg r hr cyc short)
    constructor
    · have contained (w : V) (hw : G.Adj (p b) w) : w ∈ Set.range r := by
        by_contra fresh
        exact no (append_path G r hr harc w (last.symm ▸ hw) fresh)
      have eq : (Finset.univ.filter (fun j => G.Adj (p b) (p j))).card = outdegree G (p b) := by
        apply Finset.card_nbij p
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · exact inj.injOn
        · intro w hw
          have arc := (Finset.mem_filter.mp hw).2
          obtain ⟨j,hj⟩ := contained w arc
          have hx : G.Adj (p b) (r j) := hj.symm ▸ arc
          exact ⟨q j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hj⟩
      exact eq.symm ▸ deg (p b)
    · obtain ⟨w, hw⟩ := predecessors a
      have inside : w ∈ Set.range r := by
        by_contra fresh
        exact no (prepend_path G r hr harc w (start.symm ▸ hw) fresh)
      obtain ⟨i,rfl⟩ := inside
      exact ⟨q i,hw⟩

private theorem improve_four {n : ℕ} (short : n < 8)
    (cert : ∀ (R : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel R], ¬ ((∀ a b, R a b → ¬ R b a) ∧
  (∀ a b : Fin (n+1), a.val + 1 = b.val → R a b) ∧
  ∀ (a b : Fin (n+1)) (m : List (Fin (n+1))),
    (a :: (m ++ [b])).Perm (List.finRange (n+1)) → (a :: (m ++ [b])).IsChain R →
    (¬ R b a) ∧ 4 ≤ (Finset.univ.filter (R b)).card ∧ ∃ w, R w a))
    (base : ∀ (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) [DecidableRel H.Adj],
      IsOriented H → (∀ w, 4 ≤ outdegree H w) → HasDirectedPathOfLength H n)
    (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) : HasDirectedPathOfLength G (n+1) := by
  obtain ⟨p, inj, arc, preds⟩ := path_on_nonsources n base G hor deg
  by_contra no
  exact cert _ (obstruction_of_path G hor deg short p inj arc preds no)

/-- Every finite nonempty oriented graph of minimum outdegree at least four has a simple
path of eight edges. -/
theorem outdegree_four {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hor : IsOriented G) (deg : ∀ v, 4 ≤ outdegree G v) :
    HasDirectedPathOfLength G 8 := by
  apply improve_four (n := 7) (by decide) LocalDirectedPath.no_obstruction_8 _ V G hor deg
  apply improve_four (n := 6) (by decide) LocalDirectedPath.no_obstruction_7
  intro W _ _ D _ ho hd
  exact outdegree_add_two D 4 ho hd (by decide)

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- At minimum outdegree three, a five-edge path can be chosen with an incoming
arc at its first vertex by restricting to the vertices that have a predecessor. -/
theorem five_path_with_predecessor {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G) (hk : ∀ v, 3 ≤ outdegree G v) :
    ∃ p : Fin 6 → V, Function.Injective p ∧
      (∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ)) ∧ ∃ u, G.Adj u (p 0) := by
  classical
  let U := {w : V // ∃ u, G.Adj u w}
  let : Fintype U := Fintype.ofFinite U
  let : Nonempty U := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v by have := hk v; omega)
    exact ⟨⟨w, v, (Finset.mem_filter.mp hw).2⟩⟩
  let H : Digraph U := ⟨fun a b => G.Adj a.val b.val⟩
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (v : U) : 3 ≤ outdegree H v := by
    have heq : outdegree H v = outdegree G v.val := by
      apply Finset.card_nbij (fun w : U => w.val)
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · exact Subtype.val_injective.injOn
      · intro w hw
        have arc := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, v.val, arc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc⟩, rfl⟩
    exact heq ▸ hk v.val
  obtain ⟨p, inj, arcs⟩ := outdegree_add_two H 3 (fun a b => hor a.val b.val) hdeg (by decide)
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp inj, arcs, (p 0).property⟩

end DirectedPathBounds

namespace DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

variable {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]

/-- In a putative counterexample, the last vertex of each five-edge path points to
the three middle vertices. -/
private theorem endpoint (hor : IsOriented G) (deg : ∀ v, 3 ≤ outdegree G v)
    (no : ¬ HasDirectedPathOfLength G 6) {a b c d e f : V} (nd : [a,b,c,d,e,f].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) :
    ¬ G.Adj f a ∧ G.Adj f b ∧ G.Adj f c ∧ G.Adj f d := by
  classical
  have back : ¬ G.Adj f a := by
    intro fa
    let p : Fin 6 → V := [a,b,c,d,e,f].get
    have cyc (i : Fin 6) : G.Adj (p i) (p (i+1)) := by fin_cases i <;> assumption
    exact no (short_cycle_extends G 3 hor deg p (List.nodup_iff_injective_get.mp nd) cyc (by decide))
  let A := Finset.univ.filter (G.Adj f)
  have sub : A ⊆ ({b,c,d} : Finset V) := by
    intro w hw
    have fw := (Finset.mem_filter.mp hw).2
    by_contra h
    have outside : w ∉ [a,b,c,d,e,f] := by
      simp at h ⊢
      grind [IsOriented]
    apply no
    refine ⟨[a,b,c,d,e,f,w].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simpa using nd.concat outside
    · intro i
      fin_cases i <;> assumption
  have hsize : ({b,c,d} : Finset V).card ≤ A.card := by
    have hdeg : 3 ≤ A.card := deg f
    calc
      _ ≤ ({c,d} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({d} : Finset V).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ A.card := by simpa using hdeg
  have eq := Finset.eq_of_subset_of_card_le sub hsize
  have mem (v : V) (h : v ∈ ({b,c,d} : Finset V)) : G.Adj f v :=
    (Finset.mem_filter.mp (eq.symm ▸ h : v ∈ A)).2
  exact ⟨back, mem b (by simp), mem c (by simp), mem d (by simp)⟩

/-- A five-edge path starting at a vertex with a predecessor yields a six-edge path. -/
theorem six_of_five {p : Fin 6 → V} (inj : Function.Injective p)
    (chain : ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ)) (pred : ∃ u, G.Adj u (p 0))
    (hor : IsOriented G) (deg : ∀ v, 3 ≤ outdegree G v) : HasDirectedPathOfLength G 6 := by
  classical
  by_contra no
  obtain ⟨u, hu⟩ := pred
  have nd (l : List (Fin 6)) (hl : l.Nodup) : (l.map p).Nodup := hl.map inj
  have nd0 := nd [0,1,2,3,4,5] (by decide)
  have h01 : G.Adj (p 0) (p 1) := chain 0
  have h12 : G.Adj (p 1) (p 2) := chain 1
  have h23 : G.Adj (p 2) (p 3) := chain 2
  have h34 : G.Adj (p 3) (p 4) := chain 3
  have h45 : G.Adj (p 4) (p 5) := chain 4
  obtain ⟨n50,h51,h52,h53⟩ := endpoint hor deg no (a := p 0) (b := p 1) (c := p 2)
    (d := p 3) (e := p 4) (f := p 5) nd0 h01 h12 h23 h34 h45
  have inside : u ∈ [p 0,p 1,p 2,p 3,p 4,p 5] := by
    by_contra fresh
    apply no
    refine ⟨[u,p 0,p 1,p 2,p 3,p 4,p 5].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fresh,nd0⟩
    · intro i
      fin_cases i <;> assumption
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hor _ _ hu hu
  · exact hor _ _ h01 hu
  · have force := endpoint hor deg no (a := p 3) (b := p 4) (c := p 5) (d := p 2)
        (e := p 0) (f := p 1) (nd [3,4,5,2,0,1] (by decide)) h34 h45 h52 hu h01
    exact hor _ _ h51 force.2.2.1
  · have force := endpoint hor deg no (a := p 4) (b := p 5) (c := p 2) (d := p 3)
        (e := p 0) (f := p 1) (nd [4,5,2,3,0,1] (by decide)) h45 h52 h23 hu h01
    exact hor _ _ h51 force.2.1
  · have first := endpoint hor deg no (a := p 5) (b := p 1) (c := p 2) (d := p 3)
        (e := p 4) (f := p 0) (nd [5,1,2,3,4,0] (by decide)) h51 h12 h23 h34 hu
    have second := endpoint hor deg no (a := p 5) (b := p 3) (c := p 4) (d := p 0)
        (e := p 1) (f := p 2) (nd [5,3,4,0,1,2] (by decide)) h53 h34 hu h01 h12
    exact hor _ _ first.2.2.1 second.2.2.2
  · exact n50 hu

end DirectedPathBounds

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree in
theorem DirectedPathBounds.outdegree_three {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hor : IsOriented G)
    (deg : ∀ v, 3 ≤ outdegree G v) : HasDirectedPathOfLength G 6 := by
  obtain ⟨p, inj, arcs, pred⟩ := five_path_with_predecessor G hor deg
  exact six_of_five inj arcs pred hor deg

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Jackson's minimum semidegree theorem restricted to strongly connected regular graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    5 ≤ k → IsOriented G → (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ x, outdegree G x = k) →
    (∀ x, (Finset.univ.filter (fun y => G.Adj y x)).card = k) →
    HasDirectedPathOfLength G (2 * k)

/-- The remaining strongly connected outregular case has a vertex of indegree below k. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    5 ≤ k → IsOriented G → (∀ x y, Relation.ReflTransGen G.Adj x y) →
    (∀ x, outdegree G x = k) →
    (∃ x, (Finset.univ.filter (fun y => G.Adj y x)).card < k) →
    HasDirectedPathOfLength G (2 * k)

/-- A walk starting in a forward-closed set lifts to its induced digraph. -/
theorem reach_inside {V : Type} (A : V → V → Prop) (s : Finset V)
    (closed : ∀ {x y}, x ∈ s → A x y → y ∈ s) {x y : V}
    (hx : x ∈ s) (hxy : Relation.ReflTransGen A x y) :
    ∃ hy : y ∈ s, Relation.ReflTransGen (fun a b : ↥s => A a.val b.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | refl => exact ⟨hx, .refl⟩
  | tail h hstep ih =>
    obtain ⟨hp, path⟩ := ih
    exact ⟨closed hp hstep, path.tail hstep⟩

/-- Minimize the cardinality of a forward reachable set. Every vertex in it reaches the
same set, so it is a nonempty strongly connected component closed under outgoing arcs. -/
theorem sink_component {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop) :
    ∃ s : Finset V, s.Nonempty ∧ (∀ {x y}, x ∈ s → A x y → y ∈ s) ∧
      ∀ x y : ↥s, Relation.ReflTransGen (fun a b : ↥s => A a.val b.val) x y := by
  classical
  let reach (x : V) := Finset.univ.filter (Relation.ReflTransGen A x)
  have mem (x y : V) : y ∈ reach x ↔ Relation.ReflTransGen A x y := by simp [reach]
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ (fun x => (reach x).card)
    Finset.univ_nonempty
  have closed {x y : V} (hx : x ∈ reach z) (hxy : A x y) : y ∈ reach z :=
    (mem z y).2 (((mem z x).1 hx).tail hxy)
  refine ⟨reach z, ⟨z, (mem z z).2 .refl⟩, fun hx hxy => closed hx hxy, ?_⟩
  intro x y
  have sub : reach x.val ⊆ reach z := fun w hw =>
    (mem z w).2 (((mem z x.val).1 x.property).trans ((mem x.val w).1 hw))
  have eq := Finset.eq_of_subset_of_card_le sub (hz x.val (Finset.mem_univ _))
  have hy : y.val ∈ reach x.val := eq.symm ▸ y.property
  exact (reach_inside A (reach z) closed x.property ((mem _ _).1 hy)).choose_spec

/-- Count the same arcs at their head and their tail. -/
theorem balanced {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hout : ∀ v, outdegree G v = k)
    (hin : ∀ v, k ≤ (Finset.univ.filter (fun u => G.Adj u v)).card) :
    ∀ v, (Finset.univ.filter (fun u => G.Adj u v)).card = k := by
  have count : (∑ _v : V, k) = ∑ v : V, (Finset.univ.filter (fun u => G.Adj u v)).card := by
    calc
      (∑ _v : V, k) = ∑ v : V, outdegree G v := by simp [hout]
      _ = _ := by simp only [outdegree, Finset.card_filter]; exact Finset.sum_comm
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => hin u)).mp count v (Finset.mem_univ _)).symm

private theorem large (h1 : H1) (h2 : H2) {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 5 ≤ k) (hor : IsOriented G)
    (hdeg : ∀ v, k ≤ outdegree G v) : HasDirectedPathOfLength G (2 * k) := by
  classical
  choose outgoing included hcard using fun u =>
    Finset.exists_subset_card_eq (s := Finset.univ.filter (G.Adj u)) (hdeg u)
  let K : Digraph V := ⟨fun u v => v ∈ outgoing u⟩
  have lift_arc {u v : V} (h : K.Adj u v) : G.Adj u v := (Finset.mem_filter.mp (included u h)).2
  obtain ⟨s, ⟨v, hv⟩, closed, strong⟩ := sink_component K.Adj
  let : Nonempty ↥s := ⟨⟨v, hv⟩⟩
  let D : Digraph ↥s := ⟨fun x y => K.Adj x.val y.val⟩
  have oriented : IsOriented D := fun x y hxy hyx =>
    hor x.val y.val (lift_arc hxy) (lift_arc hyx)
  have regular (x : ↥s) : outdegree D x = k := by
    rw [← hcard x.val]
    apply Finset.card_bij (fun (y : ↥s) _ => y.val)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      exact ⟨⟨y, closed x.property hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have path : HasDirectedPathOfLength D (2 * k) := by
    by_cases all_in : ∀ x : ↥s, k ≤ (Finset.univ.filter (fun y => D.Adj y x)).card
    · exact h1 _ D k hk oriented strong regular (balanced D k regular all_in)
    · push Not at all_in
      exact h2 _ D k hk oriented strong regular all_in
  obtain ⟨p, injective, arcs⟩ := path
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp injective, fun i => lift_arc (arcs i)⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree.main := by
  intro h1 h2 V _ _ G _ k hor hdeg
  by_cases hk : 5 ≤ k
  · exact large h1 h2 G k hk hor hdeg
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨fun _ => a, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      Fin.elim0⟩
  · have nextVertex (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < outdegree G v from hdeg v)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨b, hab⟩ := nextVertex a
    obtain ⟨c, hbc⟩ := nextVertex b
    refine ⟨[a,b,c].get, List.nodup_iff_injective_get.mp ?_, ?_⟩
    · simp
      grind [IsOriented]
    · intro i
      fin_cases i <;> assumption
  · exact DirectedPathBounds.outdegree_add_two G 2 hor hdeg (by decide)
  · exact DirectedPathBounds.outdegree_three G hor hdeg
  · exact DirectedPathBounds.outdegree_four G hor hdeg

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3


section OpgPartH1

/-! A longest-path proof of the regular case of Jackson's semidegree theorem.
    Bill Jackson, Long paths and cycles in oriented graphs (1981). -/

namespace Jackson

private theorem max_list_length {V : Type} (P : List V → Prop) (bound : ℕ)
    (bound_ok : ∀ l, P l → l.length ≤ bound) (witness : ∃ l, P l) :
    ∃ p, P p ∧ ∀ l, P l → l.length ≤ p.length := by
  classical
  let attainable (n : ℕ) := ∃ l, P l ∧ l.length = n
  obtain ⟨l, hl⟩ := witness
  obtain ⟨p, hp, len⟩ := Nat.findGreatest_spec (P := attainable) (bound_ok l hl) ⟨l, hl, rfl⟩
  refine ⟨p, hp, fun z hz => ?_⟩
  rw [len]
  exact Nat.le_findGreatest (P := attainable) (bound_ok z hz) ⟨z, hz, rfl⟩

/-- Choose a longest path ending at t and a longest chain outside it feeding t. -/
private theorem setup_paths {V : Type} [Fintype V] [Nonempty V] (R : V → V → Prop) [DecidableRel R]
    (k : ℕ) (ori : ∀ x y, R x y → ¬ R y x)
    (outD : ∀ x, (Finset.univ.filter (R x)).card = k)
    (inD : ∀ x, (Finset.univ.filter (fun v => R v x)).card = k)
    (short : ∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ 2 * k) :
    ∃ (p q : List V) (t a : V), p.Nodup ∧ q.Nodup ∧ p.Disjoint q ∧ p.IsChain R ∧
      (q ++ [t]).IsChain R ∧ p.getLast? = some t ∧ q.head? = some a ∧
      (∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ p.length) ∧
      (∀ v, R t v → v ∈ p) ∧ (∀ v, R v a → v ∈ p ∨ v ∈ q) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  obtain ⟨p, ⟨pn, pc⟩, pm⟩ := max_list_length (fun z : List V => z.Nodup ∧ z.IsChain R)
    (2 * k) (fun z hz => short z hz.1 hz.2) ⟨[w], by simp⟩
  have pmax (z : List V) (nz : z.Nodup) (cz : z.IsChain R) : z.length ≤ p.length :=
    pm z ⟨nz,cz⟩
  have pne : p ≠ [] := by
    intro he
    have h := pmax [w] (by simp) (by simp)
    simp [he] at h
  let t := p.getLast pne
  have tlast : p.getLast? = some t := List.getLast?_eq_some_getLast pne
  have hout (v : V) (hv : R t v) : v ∈ p := by
    by_contra h
    have ext : (p ++ [v]).IsChain R := List.isChain_append.mpr
      ⟨pc, by simp, by simpa [tlast] using hv⟩
    have hm := pmax (p ++ [v]) (by simpa using pn.concat h) ext
    simp at hm
  have tin : t ∈ p := List.getLast_mem pne
  have incoming : ∃ v, R v t ∧ v ∉ p := by
    by_contra! hh
    let O := Finset.univ.filter (R t)
    let I := Finset.univ.filter (fun v => R v t)
    have dis : Disjoint O I := Finset.disjoint_left.mpr (by
      intro x ox ix
      exact ori t x (Finset.mem_filter.mp ox).2 (Finset.mem_filter.mp ix).2)
    have sub : O ∪ I ⊆ p.toFinset.erase t := by
      intro x hx
      rcases Finset.mem_union.mp hx with ox | ix
      · have a := (Finset.mem_filter.mp ox).2
        exact Finset.mem_erase.mpr ⟨fun eq => by subst x; exact ori t t a a,
          List.mem_toFinset.mpr (hout x a)⟩
      · have a := (Finset.mem_filter.mp ix).2
        exact Finset.mem_erase.mpr ⟨fun eq => by subst x; exact ori t t a a,
          List.mem_toFinset.mpr (hh x a)⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, show O.card = k from outD t,
      show I.card = k from inD t] at h
    have hc := Finset.card_erase_add_one (List.mem_toFinset.mpr tin)
    have plen := List.toFinset_card_of_nodup pn
    have ps := short p pn pc
    omega
  obtain ⟨v, vst, vp⟩ := incoming
  let Q (z : List V) := z.Nodup ∧ p.Disjoint z ∧ (z ++ [t]).IsChain R
  have qlen (z : List V) (hz : Q z) : z.length ≤ 2 * k :=
    short z hz.1 hz.2.2.left_of_append
  have qone : Q [v] := ⟨by simp, by simpa using vp, by simpa using vst⟩
  obtain ⟨q, hq, qm⟩ := max_list_length Q (2 * k) qlen ⟨[v], qone⟩
  have qne : q ≠ [] := by
    intro he
    have h := qm [v] qone
    simp [he] at h
  let a := q.head qne
  have ahead : q.head? = some a := List.head?_eq_some_head qne
  refine ⟨p,q,t,a,pn,hq.1,hq.2.1,pc,hq.2.2,tlast,ahead,pmax,hout,?_⟩
  intro x xa
  by_contra! hh
  have push : Q (x :: q) := by
    refine ⟨List.nodup_cons.mpr ⟨hh.2,hq.1⟩, ?_, ?_⟩
    · exact List.disjoint_cons_right.mpr ⟨hh.1,hq.2.1⟩
    · obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp ahead
      have old := hq.2.2
      rw [eq] at old ⊢
      exact List.isChain_cons_cons.mpr ⟨xa, old⟩
  have h := qm _ push
  simp at h


/-- Splice the outside chain between two segments of the longest path.
    Its maximality excludes an interval preceding every out-neighbour of t. -/
private theorem splice_bounds {V : Type} {R : V → V → Prop} (p q : List V) (t a : V)
    (hp : p.Nodup) (hq : q.Nodup) (hd : p.Disjoint q)
    (cp : p.IsChain R) (cq : (q ++ [t]).IsChain R)
    (ht : p.getLast? = some t) (ha : q.head? = some a)
    (maxP : ∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ p.length)
    (i : Fin p.length) (hi : R t p[i]) (hne : i.val + 1 < p.length) :
    q.length ≤ i.val ∧ ∀ j : Fin p.length, R p[j] a → j.val < i.val →
      i.val ≤ j.val + q.length → False := by
  let mid := p.dropLast.drop i.val
  let z := (q ++ [t]) ++ mid
  have hlast := List.dropLast_append_getLast? (l := p) t (by simp [ht])
  have hnt : (p.dropLast ++ [t]).Nodup := by rwa [hlast]
  have hdt : p.dropLast.Disjoint [t] := hnt.disjoint
  have tmem : t ∈ p := hlast ▸ (by simp)
  have hms : mid ⊆ p.dropLast := List.drop_subset _ _
  have hmp : mid ⊆ p := fun _ h => List.dropLast_subset p (hms h)
  have hmq : q.Disjoint mid := fun _ hh h => hd (hmp h) hh
  have hmt : [t].Disjoint mid := fun _ hh h => hdt (hms h) hh
  have zn : z.Nodup :=
    (hq.append (by simp) (by simpa using hd tmem)).append
      (hnt.of_append_left.sublist (List.drop_sublist _ _))
      (List.disjoint_append_left.mpr ⟨hmq, hmt⟩)
  have hmhead : mid.head? = some p[i] := by
    simp [mid, List.dropLast_eq_take, List.getElem?_take_of_lt (by omega : i.val < p.length - 1)]
  have zc : z.IsChain R := by
    apply cq.append (cp.dropLast.drop i.val)
    change ∀ x ∈ (q ++ [t]).getLast?, ∀ y ∈ mid.head?, R x y
    rw [hmhead]
    simpa using hi
  have zlen : z.length = q.length + 1 + (p.length - 1 - i.val) := by simp [z, mid]; omega
  constructor
  · have := maxP z zn zc
    omega
  · intro j hj hji hclose
    let pre := p.take (j.val + 1)
    have prelast : pre.getLast? = some p[j] := by
      simp [pre, List.getLast?_take]
    have zhead : z.head? = some a := by simp [z, ha]
    have pres : pre ⊆ p := List.take_subset _ _
    have pre₀ : pre.Disjoint (p.drop i.val) := List.disjoint_take_drop hp hji
    have midsub : mid ⊆ p.drop i.val := by
      simp only [mid, List.dropLast_eq_take, List.drop_take]
      apply List.take_subset
    have prent : pre.Disjoint [t] := by
      have hpre : pre ⊆ p.dropLast := by
        rw [List.dropLast_eq_take]
        apply List.take_subset_take_left
        omega
      exact fun _ h => hdt (hpre h)
    have pren : (pre ++ z).Nodup :=
      (hp.sublist (List.take_sublist _ _)).append zn
        (List.disjoint_append_right.mpr
          ⟨List.disjoint_append_right.mpr ⟨fun _ h => hd (pres h), prent⟩,
           fun _ h h' => pre₀ h (midsub h')⟩)
    have prec : (pre ++ z).IsChain R := by
      apply (cp.take (j.val + 1)).append zc
      change ∀ x ∈ pre.getLast?, ∀ y ∈ z.head?, R x y
      rw [prelast, zhead]
      simpa using hj
    have plen : pre.length = j.val + 1 := by simp [pre]
    have h := maxP (pre ++ z) pren prec
    rw [List.length_append, plen, zlen] at h
    omega


/-- Count forbidden predecessors using shifted indices and one interval at the largest index. -/
private theorem count_indices (I J : Finset ℕ) {m l : ℕ} (hI : I.Nonempty)
    (hIm : ∀ i ∈ I, i < m) (hJm : ∀ j ∈ J, j < m)
    (hl : 0 < l) (hlI : ∀ i ∈ I, l ≤ i) (hend : m - 1 ∉ J)
    (hgap : ∀ j ∈ J, ∀ i ∈ I, j < i → i ≤ j + l → False) :
    J.card + l + I.card ≤ m := by
  classical
  let a := I.max' hI
  have ha : a ∈ I := I.max'_mem hI
  have hla := hlI a ha
  have ham := hIm a ha
  let S := I.image (fun i => i - l)
  let T := Finset.Ico (a - l + 1) a
  have hs (j : ℕ) : j ∈ S ↔ ∃ i ∈ I, i - l = j := Finset.mem_image
  have ht (j : ℕ) : j ∈ T ↔ a - l + 1 ≤ j ∧ j < a := Finset.mem_Ico
  have cs : S.card = I.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hlI x hx
    have hy' := hlI y hy
    dsimp at hxy
    omega
  have ct : T.card = l - 1 := by
    simp only [T, Nat.card_Ico]
    omega
  have dst : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := (hs j).mp hj
    have hm : i ≤ a := I.le_max' i hi
    have := (ht (i-l)).mp h
    omega
  have djs : Disjoint J (S ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := (hs j).mp h
      have := hlI i hi
      exact hgap _ hj i hi (by omega) (by omega)
    · obtain ⟨hlo, hhi⟩ := (ht j).mp h
      exact hgap j hj a ha hhi (by omega)
  have hsub : J ∪ (S ∪ T) ⊆ Finset.range (m-1) := by
    intro j hj
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with hj | hj
    · have := hJm j hj
      have hne : j ≠ m-1 := fun h => hend (h ▸ hj)
      omega
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := (hs j).mp hj
      have := hIm i hi
      have := hlI i hi
      omega
    · have := (ht j).mp hj
      omega
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint djs, Finset.card_union_of_disjoint dst, Finset.card_range,
    cs, ct] at h
  omega


/-- Count the in-neighbours of the first vertex of the outside chain. -/
private theorem degree_contradiction {V : Type} [Fintype V] {R : V → V → Prop}
    [DecidableRel R] {k : ℕ} (hk : 0 < k) (ori : ∀ x y, R x y → ¬ R y x)
    (outD : ∀ x, (Finset.univ.filter (R x)).card = k)
    (inD : ∀ x, (Finset.univ.filter (fun v => R v x)).card = k)
    (p q : List V) (t a : V) (hd : p.Disjoint q)
    (ht : p.getLast? = some t) (ha : q.head? = some a)
    (outP : ∀ v, R t v → v ∈ p) (inPQ : ∀ v, R v a → v ∈ p ∨ v ∈ q)
    (short : p.length ≤ 2 * k)
    (bounds : ∀ (i : Fin p.length), R t p[i] → i.val + 1 < p.length →
      q.length ≤ i.val ∧ ∀ j : Fin p.length, R p[j] a →
        j.val < i.val → i.val ≤ j.val + q.length → False) : False := by
  classical
  let U := Finset.univ.filter (R t)
  let W := Finset.univ.filter (fun v => R v a ∧ v ∈ p)
  let I := U.image (fun x => p.idxOf x)
  let J := W.image (fun x => p.idxOf x)
  have hU : ∀ x ∈ U, R t x := fun x hx => (Finset.mem_filter.mp hx).2
  have hW : ∀ x ∈ W, R x a ∧ x ∈ p := fun x hx => (Finset.mem_filter.mp hx).2
  have cardI : I.card = k := by
    calc
      I.card = U.card := Finset.card_image_of_injOn (fun x hx _ _ =>
        (List.idxOf_inj (outP x (hU x hx))).mp)
      _ = k := outD t
  have cardJ : J.card = W.card := Finset.card_image_of_injOn
    (fun x hx _ _ => (List.idxOf_inj (hW x hx).2).mp)
  have hiM : ∀ i ∈ I, i < p.length := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact List.idxOf_lt_length_of_mem (outP x (hU x hx))
  have hjM : ∀ j ∈ J, j < p.length := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact List.idxOf_lt_length_of_mem (hW x hx).2
  have arcI (i : ℕ) (hi : i ∈ I) : R t (p[i]'(hiM i hi)) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    simpa using hU x hx
  have arcJ (j : ℕ) (hj : j ∈ J) : R (p[j]'(hjM j hj)) a := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    simpa using (hW x hx).1
  have lastVal (j : ℕ) (h : j < p.length) (he : j = p.length - 1) : p[j] = t := by
    subst j
    rw [List.getLast?_eq_getElem?, getElem?_pos p _ h] at ht
    exact Option.some.inj ht
  have earlier (i : ℕ) (hi : i ∈ I) : i + 1 < p.length := by
    have lt := hiM i hi
    by_contra hn
    have h := arcI i hi
    rw [lastVal i lt (by omega)] at h
    exact ori _ _ h h
  have endJ : p.length - 1 ∉ J := by
    intro hj
    have h := arcJ _ hj
    rw [lastVal _ _ rfl] at h
    exact hd (outP a h) (List.mem_of_head? ha)
  have bnd (i : ℕ) (hi : i ∈ I) := bounds ⟨i, hiM i hi⟩ (arcI i hi) (earlier i hi)
  obtain ⟨qs, eq⟩ := List.head?_eq_some_iff.mp ha
  have low : k ≤ W.card + qs.length := by
    let B := Finset.univ.filter (fun v => R v a)
    have sub : B ⊆ W ∪ qs.toFinset := by
      intro x hx
      have arc : R x a := (Finset.mem_filter.mp hx).2
      rcases inPQ x arc with hp | hq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc, hp⟩)
      · rw [eq, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (ori _ _ arc arc).elim
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hq)
    calc
      k = B.card := (inD a).symm
      _ ≤ (W ∪ qs.toFinset).card := Finset.card_le_card sub
      _ ≤ W.card + qs.toFinset.card := Finset.card_union_le _ _
      _ ≤ W.card + qs.length := Nat.add_le_add_left (List.toFinset_card_le _) _
  have len : q.length = qs.length + 1 := by simp [eq]
  have ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have c := count_indices I J ne hiM hjM (show 0 < q.length by omega)
    (fun i hi => (bnd i hi).1) endJ
    (fun j hj i hi => (bnd i hi).2 ⟨j, hjM j hj⟩ (arcJ j hj))
  omega

end Jackson

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
theorem opgR3H1_proof : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3.H1 := by
  intro V _ _ G _ k hk ori _ outD inD
  by_contra noPath
  have short (z : List V) (nd : z.Nodup) (ch : z.IsChain G.Adj) : z.length ≤ 2 * k := by
    by_contra! longer
    apply noPath
    let f (i : Fin (2 * k + 1)) := z[i.val]'(by have := i.isLt; omega)
    refine ⟨f, ?_, ?_⟩
    · intro i j eq
      exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp eq)
    · intro i
      exact (List.isChain_iff_getElem.mp ch) i.val (by have := i.isLt; omega)
  obtain ⟨p, q, t, a, hp, hq, hd, cp, cq, ht, ha, maxP, outP, inPQ⟩ :=
    Jackson.setup_paths G.Adj k ori outD inD short
  exact Jackson.degree_contradiction (by omega : 0 < k) ori outD inD
    p q t a hd ht ha outP inPQ (short p hp cp)
    (Jackson.splice_bounds p q t a hp hq hd cp cq ht ha maxP)

end OpgPartH1

section OpgPartH2

-- Credit: @longvvy
/-!
# A directed path with twice the minimum outdegree

This proof follows the mathematical argument in Jake Brukhman,
*An elementary proof of Thomassé's directed path conjecture*, version 3,
https://github.com/jbrukh/thomasse-path-conjecture/blob/version-3/main.tex
(arXiv:2612.09406). We use a minimal subrelation to freeze the arcs at
vertices which cannot be ends. This permits an endpoint count without
constructing the graph of switches.
-/
open Finset
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
namespace LongRoute
open scoped Classical
variable {V : Type} {r q : V → V → Prop} {x y z h s u v : V} {S T U W : Finset V} {a b d : ℕ}

/-- A path with two named ends and a specified set of vertices. -/
inductive Chain (r : V → V → Prop) : V → V → Finset V → Prop
  | one (x : V) : Chain r x x {x}
  | add {x y h : V} {T : Finset V} : r x y → x ∉ T → Chain r y h T → Chain r x h (insert x T)

def Incl (r q : V → V → Prop) := ∀ ⦃x y⦄, r x y → q x y

lemma Chain.fst (p : Chain r s h S) : s ∈ S := by cases p <;> simp
lemma Chain.lst (p : Chain r s h S) : h ∈ S := by
  induction p with
  | one => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

lemma Chain.pos (p : Chain r s h S) : 0 < S.card := card_pos.mpr ⟨_, p.fst⟩

lemma Chain.map (p : Chain r s h S) (le : ∀ x ∈ S, x ≠ h → ∀ y ∈ S, r x y → q x y) :
    Chain q s h S := by
  induction p with
  | one => exact .one _
  | @add x y h T xy nx p ih =>
    apply Chain.add (le x (by simp) (by rintro rfl; exact nx p.lst)
      y (mem_insert_of_mem p.fst) xy) nx
    exact ih fun _ hx ne _ hy => le _ (mem_insert_of_mem hx) ne _ (mem_insert_of_mem hy)

lemma Chain.mono (p : Chain r s h S) (le : Incl r q) : Chain q s h S :=
  p.map fun _ _ _ _ _ e => le e

lemma Chain.cat (p : Chain r s h S) (e : r h x) (t : Chain r x y T)
    (dj : Disjoint S T) : Chain r s y (S ∪ T) := by
  induction p with
  | one z =>
    rw [singleton_union]
    exact .add e (disjoint_left.mp dj (by simp)) t
  | add ij hi p ih =>
    rw [insert_union]
    rw [disjoint_insert_left] at dj
    exact .add ij (by simp [hi, dj.1]) (ih e dj.2)

lemma Chain.split (p : Chain r s h S) (hy : y ∈ S) (ne : y ≠ s) :
    ∃ x A B, Chain r s x A ∧ r x y ∧ Chain r y h B ∧ Disjoint A B ∧ S = A ∪ B := by
  induction p with
  | one => simp_all
  | @add i j h T ij ni p ih =>
    have yt := (mem_insert.mp hy).resolve_left ne
    by_cases eq : y = j
    · subst j
      exact ⟨i, {i}, T, .one _, ij, p, by simpa, by simp⟩
    obtain ⟨x, A, B, l, e, t, dj, rfl⟩ := ih yt eq
    simp only [mem_union, not_or] at ni
    exact ⟨x, insert i A, B, .add ij ni.1 l, e, t, by simp [ni.2, dj], by simp⟩

lemma Chain.suffix (p : Chain r s h S) (hy : y ∈ S) :
    ∃ B ⊆ S, Chain r y h B := by
  by_cases he : y = s
  · exact ⟨S, Subset.rfl, he.symm ▸ p⟩
  obtain ⟨x,A,B,_,_,t,_,rfl⟩ := p.split hy he
  exact ⟨_,subset_union_right,t⟩

lemma Chain.after (p : Chain r s h S) (hx : x ∈ S) (ne : x ≠ h) :
    ∃ y ∈ S, r x y := by
  induction p with
  | one => simp_all
  | @add i j h T ij ni p ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨j,mem_insert_of_mem p.fst,ij⟩
    obtain ⟨y,hy,e⟩ := ih hx ne
    exact ⟨y,mem_insert_of_mem hy,e⟩

lemma Chain.trim (p : Chain r s h S) {k : ℕ} (hk : 0 < k) (ks : k < S.card) :
    ∃ x y A B, Chain r s x A ∧ r x y ∧ Chain r y h B ∧ Disjoint A B ∧ S = A ∪ B ∧ B.card = k := by
  induction p with
  | one => simp at ks; omega
  | @add i j h T ij ni p ih =>
    rw [card_insert_of_notMem ni] at ks
    by_cases he : T.card = k
    · exact ⟨i,j,{i},T,.one _,ij,p,by simpa,by simp,he⟩
    obtain ⟨x,y,A,B,l,e,t,dj,rfl,hb⟩ := ih (by omega)
    simp only [mem_union,not_or] at ni
    exact ⟨x,y,insert i A,B,.add ij ni.1 l,e,t,by simp [ni.2,dj],by simp,hb⟩

lemma Chain.realize (p : Chain r s h S) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ l.head? = some s ∧ l.IsChain r := by
  induction p with
  | one i => exact ⟨[i], by simp⟩
  | @add i j h T ij ni p ih =>
    obtain ⟨l,nl,rfl,head,hl⟩ := ih
    cases l with
    | nil => simp at head
    | cons z l =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst z
      exact ⟨_, List.nodup_cons.mpr ⟨by simpa using ni,nl⟩, List.toFinset_cons, rfl,
        List.isChain_cons_cons.mpr ⟨ij,hl⟩⟩

lemma Chain.long {G : Digraph V} (p : Chain G.Adj s h S) (hs : d < S.card) :
    HasDirectedPathOfLength G d := by
  obtain ⟨l,nl,rfl,_,hl⟩ := p.realize
  rw [List.toFinset_card_of_nodup nl] at hs
  refine ⟨fun i => l.get ⟨i.val, by omega⟩, ?_, fun i => ?_⟩
  · intro i j he
    have eq := List.nodup_iff_injective_get.mp nl he
    exact Fin.ext (congrArg (fun i : Fin l.length => i.val) eq)
  · exact (List.isChain_iff_getElem.mp hl) i.val (by omega)

section

/-- Each point of the first set sends an arc. Distinct sources have distinct images. -/
structure Wires (r : V → V → Prop) (S T : Finset V) : Prop where
  src : ∀ ⦃i j⦄, r i j → i ∈ S
  dst : ∀ ⦃i j⦄, r i j → j ∈ T
  full : ∀ i ∈ S, ∃ j, r i j
  uniq : ∀ ⦃i j k l⦄, r i j → r k l → (i = k ↔ j = l)

def joinR (r q : V → V → Prop) (i j : V) := r i j ∨ q i j
def atom (x y i j : V) := i = x ∧ j = y

lemma atom_wire (x y : V) : Wires (atom x y) {x} {y} := by
  constructor <;> simp [atom]
  grind

lemma Wires.merge (p : Wires r S T) (t : Wires q U W)
    (hs : Disjoint S U) (ht : Disjoint T W) :
    Wires (joinR r q) (S ∪ U) (T ∪ W) := by
  constructor
  · rintro i j (e|e)
    · exact mem_union_left _ (p.src e)
    · exact mem_union_right _ (t.src e)
  · rintro i j (e|e)
    · exact mem_union_left _ (p.dst e)
    · exact mem_union_right _ (t.dst e)
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,e⟩ := p.full i h
      exact ⟨j,.inl e⟩
    · obtain ⟨j,e⟩ := t.full i h
      exact ⟨j,.inr e⟩
  · rintro i j k l (e|e) (f|f)
    · exact p.uniq e f
    · exact iff_of_false (disjoint_left.mp hs (p.src e) ∘ fun eq => eq.symm ▸ t.src f)
        (disjoint_left.mp ht (p.dst e) ∘ fun eq => eq.symm ▸ t.dst f)
    · exact iff_of_false (fun eq => disjoint_left.mp hs (p.src f) (eq ▸ t.src e))
        (fun eq => disjoint_left.mp ht (p.dst f) (eq ▸ t.dst e))
    · exact t.uniq e f

lemma Chain.wire (p : Chain r s h S) :
    ∃ q, Incl q r ∧ Chain q s h S ∧ Wires q (S.erase h) (S.erase s) := by
  induction p with
  | one z =>
    refine ⟨fun _ _ => False, fun _ _ e => e.elim, .one _, ?_⟩
    constructor <;> simp
  | @add i j h T e ni p ih =>
    obtain ⟨q,le,c,m⟩ := ih
    refine ⟨joinR (atom i j) q, ?_, .add (.inl ⟨rfl,rfl⟩) ni
      (c.mono fun _ _ a => .inr a), ?_⟩
    · rintro x y (⟨rfl,rfl⟩|a)
      · exact e
      · exact le a
    have ne : i ≠ h := fun eq => ni (eq ▸ p.lst)
    have g := (atom_wire i j).merge m (by simp [ni]) (by simp)
    rw [singleton_union, singleton_union, insert_erase p.fst] at g
    rw [erase_insert_of_ne ne, erase_insert ni]
    exact g

/-- Pairwise disjoint circuits, all with more than a vertices. -/
inductive Rings (r : V → V → Prop) (a : ℕ) : Finset V → Prop
  | nil : Rings r a ∅
  | add {s h : V} {S T : Finset V} : Chain r s h S → r h s → a < S.card →
      Disjoint S T → Rings r a T → Rings r a (S ∪ T)

lemma Rings.mono (c : Rings r a U) (le : Incl r q) : Rings q a U := by
  induction c with
  | nil => exact .nil
  | add p e k dj _ ih => exact .add (p.mono le) (le e) k dj ih

lemma Rings.lower (c : Rings r a U) (le : b ≤ a) : Rings r b U := by
  induction c with
  | nil => exact .nil
  | add p e k dj _ ih => exact .add p e (le.trans_lt k) dj ih

lemma Rings.merge (c : Rings r a S) (t : Rings r a T) (dj : Disjoint S T) :
    Rings r a (S ∪ T) := by
  induction c with
  | nil => simpa
  | add p e k ab _ ih =>
    rw [disjoint_union_left] at dj
    rw [union_assoc]
    exact .add p e k (disjoint_union_right.mpr ⟨ab,dj.1⟩) (ih dj.2)

lemma Rings.wire (c : Rings r a U) : ∃ q, Incl q r ∧ Rings q a U ∧ Wires q U U := by
  induction c with
  | nil =>
    refine ⟨fun _ _ => False, fun _ _ e => e.elim, .nil, ?_⟩
    constructor <;> simp
  | @add s h S T p e k dj _ ih =>
    obtain ⟨q,le,c,m⟩ := p.wire
    obtain ⟨t,lt,rings,n⟩ := ih
    have g := (atom_wire h s).merge m (by simp) (by simp)
    rw [singleton_union, singleton_union, insert_erase p.lst, insert_erase p.fst] at g
    refine ⟨_, ?_, ?_, g.merge n dj dj⟩
    · rintro i j ((⟨rfl,rfl⟩|a)|a)
      · exact e
      · exact le a
      · exact lt a
    · exact .add (c.mono fun _ _ u => .inl (.inr u)) (.inl (.inl ⟨rfl,rfl⟩)) k dj
        (rings.mono fun _ _ u => .inr u)

lemma Chain.rotate (p : Chain r s h S) (e : r h s) (hy : y ∈ S) :
    ∃ x, Chain r y x S ∧ r x y := by
  by_cases he : y = s
  · subst y
    exact ⟨_,p,e⟩
  obtain ⟨x,A,B,l,f,t,dj,rfl⟩ := p.split hy he
  exact ⟨x, union_comm B A ▸ t.cat e l dj.symm, f⟩

lemma Rings.cut (c : Rings r a U) (hy : y ∈ U) :
    ∃ x A B, Chain r y x A ∧ r x y ∧ a < A.card ∧ Rings r a B ∧
      Disjoint A B ∧ U = A ∪ B := by
  induction c with
  | nil => simp at hy
  | @add s h S T p e k dj t ih =>
    rcases mem_union.mp hy with ys | yt
    · obtain ⟨x,g,f⟩ := p.rotate e ys
      exact ⟨x,S,T,g,f,k,t,dj,rfl⟩
    obtain ⟨x,A,B,l,f,m,c,ab,rfl⟩ := ih yt
    rw [disjoint_union_right] at dj
    exact ⟨x,A,S ∪ B,l,f,m,.add p e k dj.2 c,
      disjoint_union_right.mpr ⟨dj.1.symm,ab⟩,union_left_comm _ _ _⟩

def Route (r : V → V → Prop) (a : ℕ) (S : Finset V) (s h : V) :=
  ∃ P U, Chain r s h P ∧ Rings r a U ∧ Disjoint P U ∧ S = P ∪ U

lemma Route.mono (c : Route r a S s h) (le : Incl r q) : Route q a S s h := by
  obtain ⟨P,U,p,u,dj,rfl⟩ := c
  exact ⟨P,U,p.mono le,u.mono le,dj,rfl⟩

lemma Route.wire (c : Route r a S s h) :
    ∃ q, Incl q r ∧ Route q a S s h ∧ Wires q (S.erase h) (S.erase s) := by
  obtain ⟨P,U,p,u,dj,rfl⟩ := c
  obtain ⟨q,le,c,m⟩ := p.wire
  obtain ⟨t,lt,w,n⟩ := u.wire
  have g := m.merge n (disjoint_of_subset_left (erase_subset _ _) dj)
    (disjoint_of_subset_left (erase_subset _ _) dj)
  refine ⟨joinR q t,fun _ _ e => Or.elim e (fun e => le e) (fun e => lt e),
    ⟨P,U,c.mono (fun _ _ e => .inl e), w.mono (fun _ _ e => .inr e),dj,rfl⟩,?_⟩
  have eq (x : V) (hx : x ∈ P) : (P ∪ U).erase x = P.erase x ∪ U := by
    have nx := disjoint_left.mp dj hx
    ext; simp; grind
  rw [eq h p.lst, eq s p.fst]
  exact g

end

section

/-- The set D consists of extra ends kept fixed, I of all possible starts. -/
structure Family (E : (V → V → Prop) → V → Prop) (S D I : Finset V) : Prop where
  sub : D ⊆ S
  mem : ∀ {q h}, E q h → h ∈ S \ D
  grow : ∀ {q r h}, E q h → Incl q r → E r h
  wire : ∀ {r h}, E r h → ∃ q, Incl q r ∧ E q h ∧ Wires q ((S \ D).erase h) (S \ I)

variable {E : (V → V → Prop) → V → Prop} {D I R B : Finset V}

/-- Restrict the outgoing arcs at one more vertex whenever it cannot be an end.
Previous restrictions are maintained since possible ends can only disappear. -/
lemma Family.freeze (P : Family E S D I) (init : ∃ h, E r h) :
    ∃ q R B, Incl q r ∧ R.Nonempty ∧ R ⊆ S \ D ∧ B ⊆ S ∧
      B.card = R.card + D.card ∧ (∀ i ∈ I, i ∈ S → i ∈ B) ∧
      (∀ h, h ∈ R ↔ E q h) ∧ (∀ h ∈ R, ∀ y, r h y → q h y) ∧
      ∀ h ∈ R, ∀ w, Incl w q → Wires w ((S \ D).erase h) (S \ I) →
        ∀ i j, w i j → (i ∈ R ↔ j ∈ B) := by
  let M := S \ D
  let ok (F : Finset V) := ∃ q, Incl q r ∧ (∃ h, E q h) ∧ (∀ i ∈ F, ¬ E q i) ∧
      (∀ i ∉ F, ∀ y, r i y → q i y) ∧ ∀ i ∈ F, ∀ j k, q i j → q i k → j = k
  have empty : ok ∅ := by
    exact ⟨r,fun _ _ e => e,init,by simp,fun _ _ _ e => e,by simp⟩
  obtain ⟨F,hF,best⟩ := exists_max_image (M.powerset.filter ok) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  obtain ⟨fsub,q,le,⟨z,hz⟩,off,allq,det⟩ := mem_filter.mp hF
  have fs := mem_powerset.mp fsub
  let R := M \ F
  have ends (i : V) : i ∈ R ↔ E q i := by
    refine ⟨fun hi => ?_, fun e => mem_sdiff.mpr ⟨P.mem e,fun hf => off i hf e⟩⟩
    obtain ⟨im,nf⟩ := mem_sdiff.mp hi
    by_contra no
    obtain ⟨w,wl,ew,ww⟩ := P.wire hz
    let t (j k : V) := q j k ∧ (j = i → w j k)
    have tq : Incl t q := fun _ _ e => e.1
    have bigger : ok (insert i F) := by
      refine ⟨t, fun _ _ e => le e.1, ⟨z,P.grow ew (fun _ _ e => ⟨wl e,fun _ => e⟩)⟩, ?_, ?_, ?_⟩
      · intro j hj e
        rcases mem_insert.mp hj with rfl|fj
        · exact no (P.grow e tq)
        · exact off j fj (P.grow e tq)
      · intro j hj k e
        simp only [mem_insert,not_or] at hj
        exact ⟨allq j hj.2 k e, fun he => (hj.1 he).elim⟩
      · intro j hj x y p u
        rcases mem_insert.mp hj with rfl|fj
        · exact (ww.uniq (p.2 rfl) (u.2 rfl)).mp rfl
        · exact det _ fj _ _ p.1 u.1
    have bb := best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset im fs),bigger⟩)
    rw [card_insert_of_notMem nf] at bb
    omega
  have zr := (ends z).mpr hz
  obtain ⟨w,wl,_,ww⟩ := P.wire hz
  have fm (i) (fi : i ∈ F) : ∃ y, w i y :=
    ww.full i (mem_erase.mpr ⟨by rintro rfl; exact off _ fi hz,fs fi⟩)
  choose! f hf using fm
  have fi : Set.InjOn f (F : Set V) :=
    fun i hi j hj eq => (ww.uniq (hf i hi) (hf j hj)).mpr eq
  have fs' : F.image f ⊆ S \ I := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ww.dst (hf _ hi)
  let B := S \ F.image f
  refine ⟨q,R,B,le,⟨z,zr⟩,sdiff_subset,sdiff_subset,?_,?_,ends,?_,?_⟩
  · have hh := card_le_card fs
    have hh' := card_le_card P.sub
    dsimp [R,M,B] at *
    rw [card_sdiff_of_subset (fs'.trans sdiff_subset), card_image_of_injOn fi,
      card_sdiff_of_subset fs, card_sdiff_of_subset P.sub]
    rw [card_sdiff_of_subset P.sub] at hh
    omega
  · exact fun i hi si => mem_sdiff.mpr ⟨si,fun e => (mem_sdiff.mp (fs' e)).2 hi⟩
  · exact fun i hi => allq i (mem_sdiff.mp hi).2
  intro h hr u ul uu i j e
  have im := (mem_erase.mp (uu.src e)).2
  constructor
  · intro ri
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (uu.dst e)).1,?_⟩
    intro ji
    obtain ⟨k,fk,rfl⟩ := mem_image.mp ji
    obtain ⟨b,vb⟩ := uu.full k (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_sdiff.mp hr).2 fk,fs fk⟩)
    have eq := det k fk _ _ (wl (hf k fk)) (ul vb)
    exact (mem_sdiff.mp ri).2 ((uu.uniq e vb).mpr eq ▸ fk)
  · intro bj
    refine mem_sdiff.mpr ⟨im,fun ff => (mem_sdiff.mp bj).2 ?_⟩
    exact mem_image.mpr ⟨i,ff,det i ff _ _ (wl (hf i ff)) (ul e)⟩

noncomputable def nb (r : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => r x y)

@[simp] lemma mem_nb : y ∈ nb r S x ↔ y ∈ S ∧ r x y := mem_filter

lemma nb_bound (sub : S ⊆ T) : (nb r S x).card ≤ (nb r T x).card :=
  card_le_card (fun _ h => mem_nb.mpr ⟨sub (mem_nb.mp h).1,(mem_nb.mp h).2⟩)

def Oriented (r : V → V → Prop) := ∀ ⦃x y⦄, r x y → ¬ r y x

lemma few (o : Oriented r) (nn : S.Nonempty) :
    ∃ x ∈ S, 2 * (nb r S x).card < S.card := by
  let ins (x : V) := S.filter (fun y => r y x)
  have sw : ∑ x ∈ S, (nb r S x).card = ∑ x ∈ S, (ins x).card := by
    simp only [nb, ins, card_filter]
    rw [sum_comm]
  by_contra! bad
  have lt : ∑ x ∈ S, (ins x).card < ∑ x ∈ S, (nb r S x).card := by
    apply sum_lt_sum_of_nonempty nn
    intro i hi
    have dj : Disjoint (ins i) (nb r S i) := disjoint_left.mpr fun j f g =>
      o (mem_filter.mp f).2 (mem_nb.mp g).2
    have sub : ins i ∪ nb r S i ⊆ S.erase i := by
      intro j hj
      rcases mem_union.mp hj with f|g
      · obtain ⟨sj,ji⟩ := mem_filter.mp f
        exact mem_erase.mpr ⟨by rintro rfl; exact o ji ji,sj⟩
      · obtain ⟨sj,ij⟩ := mem_nb.mp g
        exact mem_erase.mpr ⟨by rintro rfl; exact o ij ij,sj⟩
    have sz := card_le_card sub
    rw [card_union_of_disjoint dj] at sz
    have := card_erase_add_one hi
    specialize bad i hi
    omega
  exact lt.ne sw.symm

end

section

/-- A short final interval. The fixed joining vertex can have a successor
outside the matching in the two-start argument. -/
structure TailBlock (r w : V → V → Prop) (D L : Finset V) (h : V) (a : ℕ) : Prop where
  short : L.card ≤ a
  last : h ∈ L
  pred : 2 ≤ L.card → ∃ z ∈ L, r z h
  next : ∀ z ∈ L, z ≠ h → z ∉ D → ∃ y ∈ L, w z y

variable {R B D L Z : Finset V}

lemma chooseEnd (o : Oriented r) (nn : R.Nonempty) (B : Finset V) :
    ∃ h ∈ R, 2 * (nb r B h).card + (R ∩ B).card ≤ 2 * B.card ∧
      (2 * (nb r B h).card + (R ∩ B).card = 2 * B.card → ∀ y ∈ B, r h y) := by
  by_cases n : (R ∩ B).Nonempty
  · obtain ⟨h,hi,hb⟩ := few o n
    have sub : nb r B h ⊆ nb r (R ∩ B) h ∪ (B \ (R ∩ B)) := by
      intro i
      simp only [mem_nb, mem_union, mem_sdiff, mem_inter]; tauto
    have ct := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset inter_subset_right] at ct
    have := card_le_card (show R ∩ B ⊆ B from inter_subset_right)
    exact ⟨_,(mem_inter.mp hi).1,by omega,fun e => by omega⟩
  obtain ⟨h,hh⟩ := nn
  have sub : nb r B h ⊆ B := filter_subset _ _
  have c := card_le_card sub
  have hz : (R ∩ B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp n)
  refine ⟨_,hh,by omega,fun e y hy => ?_⟩
  exact (mem_nb.mp ((eq_of_subset_of_card_le sub (by omega)).symm ▸ hy :
    y ∈ nb r B h)).2

lemma countMarks (o : Oriented r) (ha : 2 ≤ a) (rb : R ⊆ S \ D) (bs : B ⊆ S)
    (cheap : 2 * (nb r B h).card + (R ∩ B).card ≤ 2 * B.card)
    (tight : 2 * (nb r B h).card + (R ∩ B).card = 2 * B.card → ∀ y ∈ B, r h y)
    (qr : Incl q r) (tail : TailBlock r q D L h a) (sub : nb r S h \ B ⊆ L)
    (succ : ∀ i ∈ R, ∀ j, q i j → j ∈ B)
    (inj : ∀ i j k, q i k → q j k → i = j) :
    2 * (nb r S h).card + R.card + 2 ≤ S.card + a + B.card := by
  let Z := nb r S h \ B
  have nz : h ∉ Z := fun e => o (mem_nb.mp (mem_sdiff.mp e).1).2
    (mem_nb.mp (mem_sdiff.mp e).1).2
  have haveNext (x) (hx : x ∈ Z ∩ R) : ∃ y ∈ L, q x y := by
    obtain ⟨hx,rx⟩ := mem_inter.mp hx
    exact tail.next _ (sub hx) (by rintro rfl; contradiction) (mem_sdiff.mp (rb rx)).2
  let : Nonempty V := ⟨h⟩
  choose! f hf hq using haveNext
  let A := (Z ∩ R).image f
  have ac : A.card = (Z ∩ R).card := card_image_of_injOn fun i hi j hj eq =>
    inj i j _ (hq i hi) (eq.symm ▸ hq j hj)
  have ab : A ⊆ B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact succ _ (mem_inter.mp hi).2 _ (hq _ hi)
  have al : A ⊆ L := image_subset_iff.mpr hf
  have ah : h ∉ A := by
    intro e
    obtain ⟨i,hi,ei⟩ := mem_image.mp e
    have hh := hq i hi
    rw [ei] at hh
    exact o (mem_nb.mp (mem_sdiff.mp (mem_inter.mp hi).1).1).2 (qr hh)
  have dj : Disjoint Z A := disjoint_left.mpr fun _ hz m => (mem_sdiff.mp hz).2 (ab m)
  have mm : Z ∪ A ⊆ L.erase h := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_union.mp hi).elim nz ah,union_subset sub al hi⟩
  have size := card_le_card mm
  rw [card_union_of_disjoint dj,ac] at size
  have last := card_erase_add_one tail.last
  have ll := tail.short
  have key : 2 * (nb r B h).card + (R ∩ B).card + Z.card + (Z ∩ R).card + 2 ≤
      2 * B.card + a := by
    by_cases eq : 2 * (nb r B h).card + (R ∩ B).card = 2 * B.card
    · by_cases lo : 2 ≤ L.card
      · obtain ⟨y,yl,yh⟩ := tail.pred lo
        have yn : y ∉ Z ∪ A := by
          intro ym
          apply o yh
          rcases mem_union.mp ym with zy|ay
          · exact (mem_nb.mp (mem_sdiff.mp zy).1).2
          · exact tight eq _ (ab ay)
        have lt := card_lt_card (show Z ∪ A ⊂ L.erase h from
          ⟨mm,fun e => yn (e (mem_erase.mpr ⟨by rintro rfl; exact o yh yh,yl⟩))⟩)
        rw [card_union_of_disjoint dj,ac] at lt
        omega
      · omega
    · omega
  have zc : Z.card + (nb r B h).card = (nb r S h).card := by
    have ee : nb r S h ∩ B = nb r B h := by
      ext i; simp; exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨bs t.1,t.2⟩,t.1⟩⟩
    rw [← ee]
    exact card_sdiff_add_card_inter _ _
  have sz : Z ∪ (R ∪ B) ⊆ S := union_subset
    (fun _ hz => (mem_nb.mp (mem_sdiff.mp hz).1).1) (union_subset (rb.trans sdiff_subset) bs)
  have zs := card_le_card sz
  have ii : Z ∩ (R ∪ B) = Z ∩ R := by
    ext i; simp [Z]; tauto
  have uc := card_union_add_card_inter Z (R ∪ B)
  rw [ii] at uc
  have := card_union_add_card_inter R B
  omega

end

section

lemma Wires.onto (m : Wires q S T) (same : S.card = T.card) (hy : y ∈ T) :
    ∃ x, q x y := by
  have : Nonempty V := ⟨y⟩
  choose! f hf using m.full
  have sub : S.image f ⊆ T := image_subset_iff.mpr fun _ hi => m.dst (hf _ hi)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn (show Set.InjOn f (S : Set V) from
      fun i hi j hj e => (m.uniq (hf _ hi) (hf _ hj)).mpr e),same])
  rw [← eq] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact ⟨i,hf _ hi⟩

variable {E : (V → V → Prop) → V → Prop} {D I : Finset V}

/-- The one-path and two-path endpoint estimates in a common form.
The optional omitted start set O is missed by all ends. -/
lemma endpoint (family : Family E S D I) (init : ∃ h, E r h)
    (o : Oriented r) (ha : 2 ≤ a) (isub : I ⊆ S) (bal : I.card = D.card + 1)
    (O : Finset V) (oi : O ⊆ I) (miss : ∀ h, E r h → ∀ y ∈ O, ¬ r h y)
    (switching : ∀ q w h, Incl q r → Incl w q → E w h →
      (∀ y, r h y → q h y) → Wires w ((S \ D).erase h) (S \ I) →
      ∃ L, TailBlock r w D L h a ∧ ∀ i y, w i y → r h y → y ∉ L → E q i) :
    ∃ h, E r h ∧ 2 * (nb r S h).card + O.card + 2 ≤ S.card + a + D.card := by
  obtain ⟨q,R,B,le,nn,rb,bs,bc,bi,ends,arcs,link⟩ := family.freeze init
  have ib : I ⊆ B := fun _ e => bi _ e (isub e)
  obtain ⟨h,hr,c,t⟩ := chooseEnd o nn (B \ O)
  have eh := (ends h).mp hr
  have he := family.grow eh le
  obtain ⟨w,wl,ew,m⟩ := family.wire eh
  obtain ⟨L,tl,sw⟩ := switching q w h le wl ew (arcs _ hr) m
  have same : ((S \ D).erase h).card = (S \ I).card := by
    rw [card_erase_of_mem (rb hr),card_sdiff_of_subset family.sub,card_sdiff_of_subset isub]
    omega
  have sub : nb r S h \ (B \ O) ⊆ L := by
    intro y hy
    obtain ⟨ny,no⟩ := mem_sdiff.mp hy
    obtain ⟨sy,ey⟩ := mem_nb.mp ny
    have by' : y ∉ B := fun b => no (mem_sdiff.mpr ⟨b,fun oy => miss _ he y oy ey⟩)
    obtain ⟨i,e⟩ := m.onto same (mem_sdiff.mpr ⟨sy,fun iy => by' (ib iy)⟩)
    by_contra yl
    exact by' ((link _ hr _ wl m _ _ e).mp ((ends _).mpr (sw _ _ e ey yl)))
  have z := countMarks o ha rb (sdiff_subset.trans bs) c t
    (fun _ _ e => le (wl e)) tl sub (fun _ rx _ e =>
      mem_sdiff.mpr ⟨(link _ hr _ wl m _ _ e).mp rx,fun oy => (mem_sdiff.mp (m.dst e)).2 (oi oy)⟩)
      (fun _ _ _ e f => (m.uniq e f).mpr rfl)
  have os := oi.trans ib
  have := card_le_card os
  rw [card_sdiff_of_subset os] at z
  exact ⟨h,he,by omega⟩

lemma Chain.tail (p : Chain q s h S) (ha : 0 < a) :
    ∃ L ⊆ S, L.card ≤ a ∧ h ∈ L ∧ (2 ≤ L.card → ∃ x ∈ L, q x h) ∧
      (∀ x ∈ L, x ≠ h → ∃ y ∈ L, q x y) ∧
      ∀ y ∈ S, y ∉ L → y ≠ s →
        ∃ x A B, Chain q s x A ∧ q x y ∧ Chain q y h B ∧ Disjoint A B ∧ S = A ∪ B ∧ a < B.card := by
  have last {u T} (t : Chain q u h T) (sz : 2 ≤ T.card) : ∃ x ∈ T, q x h := by
    obtain ⟨x,y,A,B,l,e,b,dj,rfl,bc⟩ := t.trim (k := 1) (by omega) (by omega)
    have eq := (card_le_one.mp (by omega : B.card ≤ 1)) _ b.fst _ b.lst
    exact ⟨x,mem_union_left _ l.lst,eq ▸ e⟩
  by_cases small : S.card ≤ a
  · exact ⟨S,Subset.rfl,small,p.lst,last p,fun _ m n => p.after m n,
      fun _ m n => (n m).elim⟩
  obtain ⟨x,y,A,B,l,e,b,dj,rfl,bc⟩ := p.trim ha (lt_of_not_ge small)
  refine ⟨B,subset_union_right,bc.le,b.lst,last b,fun _ m n => b.after m n,?_⟩
  intro z hz zb ne
  obtain ⟨v,M,N,l',f,t,ab,rfl⟩ := l.split ((mem_union.mp hz).resolve_right zb) ne
  rw [disjoint_union_left] at dj
  refine ⟨v,M,N ∪ B,l',f,t.cat e b dj.2,disjoint_union_right.mpr ⟨ab,dj.1⟩,union_assoc _ _ _,?_⟩
  rw [card_union_of_disjoint dj.2]
  have := t.pos
  omega

lemma routeFamily (a : ℕ) (S : Finset V) (s : V) :
    Family (fun r h => Route r a S s h) S ∅ {s} := by
  refine ⟨empty_subset _,?_,fun c le => c.mono le,?_⟩
  · rintro q h ⟨P,U,p,_,_,rfl⟩
    simpa using mem_union_left U p.lst
  · intro r h e
    simpa only [sdiff_empty, sdiff_singleton_eq_erase] using e.wire

lemma endRoute (init : ∃ h, Route r a S s h) (o : Oriented r) (ha : 2 ≤ a)
    (O : Finset V) (oi : O ⊆ {s}) (miss : ∀ h, Route r a S s h → ∀ y ∈ O, ¬ r h y) :
    ∃ h, Route r a S s h ∧ 2 * (nb r S h).card + O.card + 2 ≤ S.card + a := by
  have ss : s ∈ S := by
    obtain ⟨_,P,U,p,_,_,rfl⟩ := init
    exact mem_union_left _ p.fst
  rw [← Nat.add_zero (S.card+a)]
  apply endpoint (routeFamily a S s) init o ha (singleton_subset_iff.mpr ss)
    (by simp) O oi miss
  rintro q w h le wl ⟨P,U,p,u,dj,rfl⟩ arcs m
  obtain ⟨L,_,lc,hl,pr,nx,out⟩ := p.tail (a:=a) (by omega)
  refine ⟨L,⟨lc,hl,?_,fun _ h n _ => nx _ h n⟩,?_⟩
  · intro n
    obtain ⟨x,hx,e⟩ := pr n
    exact ⟨_,hx,le (wl e)⟩
  intro i y e hy yl
  obtain ⟨mem,ns⟩ := mem_sdiff.mp (m.dst e)
  rcases mem_union.mp mem with yp | yu
  · obtain ⟨j,A,B,l,f,b,ab,rfl,sz⟩ := out _ yp yl (by simpa using ns)
    have := (m.uniq e f).mpr rfl
    subst i
    rw [disjoint_union_left] at dj
    exact ⟨A,B ∪ U,l.mono wl,.add (b.mono wl) (arcs _ hy) sz dj.2 (u.mono wl),
      disjoint_union_right.mpr ⟨ab,dj.1⟩,union_assoc _ _ _⟩
  obtain ⟨j,A,B,l,f,sz,c,ab,rfl⟩ := u.cut yu
  have := (m.uniq e f).mpr rfl
  subst i
  rw [disjoint_union_right] at dj
  exact ⟨P ∪ A,B,(p.mono wl).cat (arcs _ hy) (l.mono wl) dj.1,c.mono wl,
    disjoint_union_left.mpr ⟨dj.2,ab⟩,(union_assoc _ _ _).symm⟩

end

section

lemma Route.source (c : Route r a S s h) : s ∈ S := by
  obtain ⟨P,U,p,_,_,rfl⟩ := c
  exact mem_union_left _ p.fst

lemma Route.target (c : Route r a S s h) : h ∈ S := by
  obtain ⟨P,U,p,_,_,rfl⟩ := c
  exact mem_union_left _ p.lst

lemma Route.pre (c : Route r a S s h) (p : Chain r x y T) (e : r y s)
    (dis : Disjoint T S) : Route r a (T ∪ S) x h := by
  obtain ⟨P,U,l,u,dj,rfl⟩ := c
  rw [disjoint_union_right] at dis
  exact ⟨T ∪ P,U,p.cat e l dis.1,u,disjoint_union_left.mpr ⟨dis.2,dj⟩,(union_assoc _ _ _).symm⟩

lemma Route.post (c : Route r a S s h) (p : Chain r x y T) (e : r h x)
    (dis : Disjoint S T) : Route r a (S ∪ T) s y := by
  obtain ⟨P,U,l,u,dj,rfl⟩ := c
  rw [disjoint_union_left] at dis
  exact ⟨P ∪ T,U,l.cat e p dis.1,u,disjoint_union_left.mpr ⟨dj,dis.2.symm⟩,
    union_right_comm _ _ _⟩

lemma Route.after (c : Route r a S s h) (e : r h y) (ny : y ∉ S) :
    Route r a (insert y S) s y := by
  simpa [union_comm] using c.post (.one y) e (by simp [ny])

lemma Chain.close (p : Chain r s h S) (e : r h s) (o : Oriented r) : 2 < S.card := by
  cases p with
  | one => exact (o e e).elim
  | @add i j h T ij ni p =>
    rw [card_insert_of_notMem ni]
    have ne : j ≠ h := by rintro rfl; exact o e ij
    have : ¬ T.card ≤ 1 := fun l => ne (card_le_one.mp l _ p.fst _ p.lst)
    omega

variable [Fintype V]

def Many (r : V → V → Prop) (d a : ℕ) :=
  ∃ S s h, Route r a S s h ∧ 2*d < S.card

def Dense (r : V → V → Prop) (d : ℕ) :=
  ∀ x, d ≤ (nb r univ x).card

lemma Dense.inside (deg : Dense r d) (all : ∀ y, r x y → y ∈ S) :
    d ≤ (nb r S x).card :=
  (deg x).trans (card_le_card fun y hy =>
    mem_nb.mpr ⟨all y (mem_nb.mp hy).2,(mem_nb.mp hy).2⟩)

lemma Dense.escape (deg : Dense r d) (small : (nb r S x).card < d) :
    ∃ y, r x y ∧ y ∉ S := by
  by_contra! no
  exact small.not_ge (deg.inside no)

lemma many_two [Nonempty V] (o : Oriented r) (deg : Dense r d) : Many r d 2 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have base : Route r 2 {i} i i := ⟨_,∅,.one _,.nil,by simp,by simp⟩
  obtain ⟨S,m,best⟩ := exists_max_image (univ.filter fun T => ∃ s h, Route r 2 T s h) card
    ⟨{i},mem_filter.mpr ⟨mem_univ _,i,i,base⟩⟩
  obtain ⟨s,h,p⟩ := (mem_filter.mp m).2
  have hit {x y} (c : Route r 2 S x y) : d ≤ (nb r S y).card := by
    apply deg.inside
    intro z e
    by_contra nz
    have more := best _ (mem_filter.mpr ⟨mem_univ _,_,_,c.after e nz⟩)
    rw [card_insert_of_notMem nz] at more
    omega
  refine ⟨S,_,_,p,?_⟩
  by_cases cov : Rings r 2 S
  · obtain ⟨v,hv,lt⟩ := few o (show S.Nonempty from ⟨_,p.source⟩)
    obtain ⟨w,le,t,m⟩ := cov.wire
    obtain ⟨y,e⟩ := m.full v hv
    obtain ⟨x,A,B,l,f,_,c,ab,eq⟩ := t.cut (m.dst e)
    have := (m.uniq f e).mpr rfl
    subst x
    have := hit (show Route r 2 S y v from ⟨_,_,l.mono le,c.mono le,ab,eq⟩)
    omega
  have miss : ∀ z, Route r 2 S s z → ∀ y ∈ ({s} : Finset V), ¬ r z y := by
    rintro z ⟨A,B,l,b,dj,eq⟩ y hy e
    rw [mem_singleton.mp hy] at e
    exact cov (eq.symm ▸ Rings.add l e (l.close e o) dj b)
  obtain ⟨v,g,lt⟩ := endRoute ⟨h,p⟩ o (by decide) {s} Subset.rfl miss
  rw [card_singleton] at lt
  have := hit g
  omega

/-- At the threshold a the largest admissible support has at most 2d points. -/
def Cap (r : V → V → Prop) (d a : ℕ) :=
  ∀ ⦃S x y⦄, Route r a S x y → S.card ≤ 2*d

lemma threshold [Nonempty V] (o : Oriented r) (deg : Dense r d)
    (bound : ∀ ⦃s h S⦄, Chain r s h S → S.card ≤ 2*d) :
    ∃ i, 2 ≤ i ∧ Many r d i ∧ Cap r d (i+1) := by
  have lt (i) (m : Many r d i) : i < Fintype.card V := by
    obtain ⟨_,s,h,⟨A,B,l,c,_,rfl⟩,sz⟩ := m
    have nn : B.Nonempty := by
      by_contra! he
      rw [he,union_empty] at sz
      exact sz.not_ge (bound l)
    obtain ⟨y,hy⟩ := nn
    obtain ⟨_,P,_,_,_,ip,_⟩ := c.cut hy
    exact ip.trans_le (card_le_univ P)
  have m := many_two o deg
  obtain ⟨i,hi,best⟩ := exists_max_image ((range (Fintype.card V)).filter (Many r d)) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (lt _ m),m⟩⟩
  refine ⟨i,best _ (mem_filter.mpr ⟨mem_range.mpr (lt _ m),m⟩),(mem_filter.mp hi).2,?_⟩
  intro S x y c
  by_contra! n
  have m' : Many r d (i+1) := ⟨_,_,_,c,n⟩
  exact Nat.not_succ_le_self i (best _ (mem_filter.mpr ⟨mem_range.mpr (lt _ m'),m'⟩))

end

section

structure Hub (r : V → V → Prop) (d a : ℕ) (W : Finset V) : Prop where
  start : ∃ s h, Route r a W s h
  shut : ∀ ⦃s h y⦄, Route r a W s h → r h y → y ∈ W
  budget : ∀ ⦃U⦄, U ⊆ W → Rings r a U → U.card + a ≤ 2*d
  reserve : ∃ F, Disjoint F W ∧ a ≤ F.card ∧ ∃ x y, Chain r x y F ∧ r y x

lemma hub [Fintype V] (large : Many r d a) (cap : Cap r d (a+1)) :
    ∃ W, Hub r d (a+1) W := by
  let ok (W : Finset V) := (∃ s h, Route r (a+1) W s h) ∧
    ∃ X, Rings r a X ∧ Disjoint W X ∧ 2*d < W.card + X.card
  obtain ⟨_,s,h,⟨P,U,p,c,dj,rfl⟩,sz⟩ := large
  rw [card_union_of_disjoint dj] at sz
  have first : ok P := ⟨⟨s,h,P,∅,p,.nil,by simp,by simp⟩,U,c,dj,sz⟩
  obtain ⟨W,hw,maxi⟩ := exists_max_image (univ.filter ok) card
    ⟨P,mem_filter.mpr ⟨mem_univ _,first⟩⟩
  obtain ⟨start,X,cx,wx,big⟩ := (mem_filter.mp hw).2
  have best (T) (e : ok T) : T.card ≤ W.card := maxi _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have nn : X.Nonempty := by
    obtain ⟨i,j,t⟩ := start
    have := cap t
    exact card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := nn
  obtain ⟨v,F,B,l,f,af,_,_,eq⟩ := cx.cut hx
  have fw := (disjoint_union_right.mp (eq ▸ wx : Disjoint W (F ∪ B))).1.symm
  refine ⟨W,start,?_,?_,⟨F,fw,af,x,v,l,f⟩⟩
  · intro i j y t e
    by_contra nw
    by_cases yx : y ∈ X
    · obtain ⟨z,A,C,m,_,ak,cc,ac,ee⟩ := cx.cut yx
      rw [ee,card_union_of_disjoint ac] at big
      rw [ee,disjoint_union_right] at wx
      have k := best (W ∪ A) ⟨⟨_,_,t.post m e wx.1⟩,C,cc,
        disjoint_union_left.mpr ⟨wx.2,ac⟩,by rw [card_union_of_disjoint wx.1]; omega⟩
      rw [card_union_of_disjoint wx.1] at k
      omega
    have k := best (insert y W) ⟨⟨_,_,t.after e nw⟩,X,cx,disjoint_insert_left.mpr
      ⟨yx,wx⟩,by rw [card_insert_of_notMem nw]; omega⟩
    rw [card_insert_of_notMem nw] at k
    omega
  · intro Y sub rings
    have dis := disjoint_of_subset_right sub fw
    have k := cap (show Route r (a+1) (F ∪ Y) x v from ⟨_,_,l,rings,dis,rfl⟩)
    rw [card_union_of_disjoint dis] at k
    omega

/-- Reinsert the prefix of a trimmed path. A return into that prefix
gives a large terminal circuit, and every entry into the path can be
continued through at least that many vertices. -/
lemma firstNb (p : Chain r s h S) (z : V) (zs : z ∈ S) (back : r y z) :
    ∃ B ⊆ S, ∃ i, Chain r i h B ∧ r y i ∧ nb r S y ⊆ B := by
  induction p with
  | one i =>
    have := mem_singleton.mp zs
    subst z
    exact ⟨_,Subset.rfl,_,.one _,back,filter_subset _ _⟩
  | @add i j h T e ni t ih =>
    by_cases m : r y i
    · exact ⟨_,Subset.rfl,_,.add e ni t,m,filter_subset _ _⟩
    have zt := (mem_insert.mp zs).resolve_left (by rintro rfl; contradiction)
    obtain ⟨B,bt,k,l,g,sub⟩ := ih zt
    refine ⟨B,bt.trans (subset_insert _ _),k,l,g,?_⟩
    intro u hu
    obtain ⟨v,f⟩ := mem_nb.mp hu
    exact sub (mem_nb.mpr ⟨(mem_insert.mp v).resolve_left (by rintro rfl; contradiction),f⟩)

structure Return (r : V → V → Prop) (d a : ℕ) (W P U : Finset V) (s h : V) : Prop where
  path : Chain r s h P
  rings : Rings r a U
  dj : Disjoint P U
  all : W = P ∪ U
  early : ∃ B ⊆ P, ∃ i, Chain r i h B ∧ r h i ∧ nb r P h ⊆ B ∧ 2*d < a + U.card + B.card
  far : ∀ y ∈ P, ∃ T ⊆ P, ∃ z, Chain r y z T ∧ 2*d < a + U.card + T.card

lemma returnPath
    (p : Chain r s h S) (e : r h x) (m : Chain r x y T)
    (c : Rings r a U) (st : Disjoint S T) (dj : Disjoint (S ∪ T) U)
    (eq : W = S ∪ T ∪ U) (sz : 2*d < a + U.card + T.card)
    (z : V) (zs : z ∈ S) (back : r y z) :
    Return r d a W (S ∪ T) U s y := by
  obtain ⟨B,bs,j,b,bj,sub⟩ := firstNb p z zs back
  have bt := disjoint_of_subset_left bs st
  have loop := b.cat e m bt
  refine ⟨p.cat e m st,c,dj,eq,?_,?_⟩
  · refine ⟨B ∪ T,union_subset_union bs Subset.rfl,j,loop,bj,?_,by rw [card_union_of_disjoint bt]; omega⟩
    intro u hu
    obtain ⟨m,f⟩ := mem_nb.mp hu
    exact mem_union.mpr ((mem_union.mp m).imp (fun h => sub (mem_nb.mpr ⟨h,f⟩)) id)
  intro i hi
  rcases mem_union.mp hi with is'|it
  · obtain ⟨D,ds,l⟩ := p.suffix is'
    have dt := disjoint_of_subset_left ds st
    exact ⟨D ∪ T,union_subset_union ds Subset.rfl,y,l.cat e m dt,
      by rw [card_union_of_disjoint dt]; omega⟩
  obtain ⟨j,g,_⟩ := loop.rotate bj (mem_union_right _ it)
  exact ⟨B ∪ T,union_subset_union bs Subset.rfl,j,g,by rw [card_union_of_disjoint bt]; omega⟩

end

section

lemma getReturn [Fintype V] (o : Oriented r) (deg : Dense r d)
    (ha : 2 ≤ a) (H : Hub r d a W) :
    ∃ P U s h, Return r d a W P U s h := by
  have trim {s : V} {S : Finset V} (p : ∃ h, Route r a S s h) (small : S.card + a ≤ 2*d+1) :
      ∃ h z, Route r a S s h ∧ r h z ∧ z ∉ S := by
    obtain ⟨h,c,sz⟩ := endRoute p o ha ∅ (empty_subset _) (by simp)
    obtain ⟨z,e,ns⟩ := deg.escape (show (nb r S h).card < d by omega)
    exact ⟨_,_,c,e,ns⟩
  obtain ⟨s,h,t⟩ := H.start
  have large : 2*d+1 < W.card + a := by
    by_contra! lo
    obtain ⟨_,_,c,e,ns⟩ := trim ⟨h,t⟩ lo
    exact ns (H.shut c e)
  obtain ⟨P,U,p,c,dj,eq⟩ := t
  have ub := H.budget (show U ⊆ W from eq ▸ subset_union_right) c
  rw [eq,card_union_of_disjoint dj] at large
  let k := 2*d+1-(U.card+a)
  obtain ⟨x,y,A,B,l,e,m,ab,pe,bc⟩ := p.trim (k:=k) (by unfold k; omega) (by unfold k; omega)
  rw [pe,disjoint_union_left] at dj
  have au : Disjoint A (B ∪ U) := disjoint_union_right.mpr ⟨ab,dj.1⟩
  have sz : (B ∪ U).card + a = 2*d+1 := by
    rw [card_union_of_disjoint dj.2]
    unfold k at bc
    omega
  obtain ⟨v,z,g,back,ns⟩ := trim (s:=y) (S:=B ∪ U)
    ⟨h,B,U,m,c,dj.2,rfl⟩ sz.le
  have ew : W = A ∪ (B ∪ U) := by rw [eq,pe,union_assoc]
  have zv := H.shut (ew.symm ▸ g.pre l e au : Route r a W s v) back
  rw [ew] at zv
  have az := (mem_union.mp zv).resolve_right ns
  obtain ⟨T,L,path,ring,tl,ee⟩ := g
  rw [ee,disjoint_union_right] at au
  rw [ee,card_union_of_disjoint tl] at sz
  rw [ee,← union_assoc] at ew
  exact ⟨_,_,_,_,returnPath l e path ring au.1 (disjoint_union_left.mpr ⟨au.2,tl⟩)
    ew (by omega) z az back⟩

variable {P F : Finset V}

lemma Return.ban (g : Return r d a W P U s h) (cap : Cap r d a)
    (xy : Route r a (F ∪ U) x y) (fw : Disjoint F W) {z : V} (zp : z ∈ P)
    (af : a ≤ F.card) (e : r y z) : False := by
  obtain ⟨T,tp,v,c,sz⟩ := g.far z zp
  rw [g.all,disjoint_union_right] at fw
  have cut := cap (xy.post c e (disjoint_union_left.mpr
    ⟨disjoint_of_subset_right tp fw.1,disjoint_of_subset_right tp g.dj.symm⟩))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_of_subset_right tp fw.1,disjoint_of_subset_right tp g.dj.symm⟩),
    card_union_of_disjoint fw.2] at cut
  omega

lemma Return.noJump (g : Return r d a W P U s h) (cap : Cap r d a)
    (p : Chain r x y F) (fw : Disjoint F W) (af : a ≤ F.card)
    {z : V} (zp : z ∈ P) (e : r y z) : False :=
  g.ban cap (show Route r a (F ∪ U) x y from
    ⟨F,U,p,g.rings,disjoint_of_subset_right (by rw [g.all]; exact subset_union_right) fw,rfl⟩)
    fw zp af e

lemma endAt (p : Chain r s h S) (back : r h s) (hy : y ∈ S) :
    ∃ x, Chain r x y S ∧ r y x := by
  by_cases e : y = h
  · subst y; exact ⟨_,p,back⟩
  by_cases ne : y = s
  · subst y
    cases p with
    | one => contradiction
    | @add i j h T ij ni c =>
      have l := c.cat back (.one _) (by simp [ni])
      rw [union_comm,singleton_union] at l
      exact ⟨_,l,ij⟩
  obtain ⟨v,A,B,l,f,b,dj,rfl⟩ := p.split hy ne
  cases b with
  | one => contradiction
  | @add i j h T ij ni c =>
    rw [disjoint_insert_right] at dj
    have q := c.cat back l dj.2.symm
    have k := q.cat f (.one _) (by simp [ni,dj.1])
    exact ⟨_,by convert k using 1; ext; simp; tauto,ij⟩

end

section

lemma Chain.prefixAt (p : Chain r s h S) (hy : y ∈ S) :
    ∃ B ⊆ S, Chain r s y B := by
  induction p with
  | one i =>
    rw [mem_singleton.mp hy]
    exact ⟨_,Subset.rfl,.one _⟩
  | @add i j h T ij ni p ih =>
    rcases mem_insert.mp hy with rfl | yt
    · exact ⟨_,singleton_subset_iff.mpr (mem_insert_self _ _),.one _⟩
    obtain ⟨B,sub,c⟩ := ih yt
    exact ⟨_,insert_subset_insert i sub,.add ij (fun m => ni (sub m)) c⟩

variable {P F : Finset V}

lemma live (strong : ∀ i j, Relation.ReflTransGen r i j)
    (H : Hub r d a W) (g : Return r d a W P U s h) (cap : Cap r d a) :
    a < U.card := by
  suffices U.Nonempty by
    obtain ⟨i,hi⟩ := this
    obtain ⟨_,A,B,_,_,k,_,_,eq⟩ := g.rings.cut hi
    exact k.trans_le (card_le_card (show A ⊆ U by rw [eq]; exact subset_union_left))
  by_contra! hu
  obtain ⟨F,fw,af,x,y,p,back⟩ := H.reserve
  have wp := g.all.trans (by rw [hu,union_empty])
  let X (z : V) := z ∈ F ∨ ∃ i ∈ F, ∃ j B, r i j ∧ Chain r j z B ∧ Disjoint F B ∧ Disjoint B W
  have aux (z) (hz : X z) : ∃ i B, Chain r i z B ∧ Disjoint B W ∧ a ≤ B.card := by
    rcases hz with f | ⟨i,fi,j,B,e,l,fb,bw⟩
    · obtain ⟨k,c,_⟩ := endAt p back f
      exact ⟨k,F,c,fw,af⟩
    obtain ⟨k,c,_⟩ := endAt p back fi
    exact ⟨k,F ∪ B,c.cat e l fb,disjoint_union_left.mpr ⟨fw,bw⟩,
      by rw [card_union_of_disjoint fb]; omega⟩
  have every (v) (hv : Relation.ReflTransGen r x v) : X v := by
    induction hv with
    | refl => exact .inl p.fst
    | @tail z t _ e ih =>
      obtain ⟨k,C,c,cw,ac⟩ := aux z ih
      have nt : t ∉ W := by
        rw [wp]; exact fun m => g.noJump cap c cw ac m e
      by_cases ft : t ∈ F
      · exact .inl ft
      right
      rcases ih with f | ⟨i,fi,j,B,b,l,fb,bw⟩
      · exact ⟨z,f,t,{t},e,.one _,by simp [ft],by simp [nt]⟩
      by_cases mt : t ∈ B
      · obtain ⟨D,db,u⟩ := l.prefixAt mt
        exact ⟨i,fi,j,D,b,u,disjoint_of_subset_right db fb,disjoint_of_subset_left db bw⟩
      exact ⟨i,fi,j,B ∪ {t},b,l.cat e (.one t) (by simp [mt]),
        disjoint_union_right.mpr ⟨fb,by simp [ft]⟩,disjoint_union_left.mpr ⟨bw,by simp [nt]⟩⟩
  obtain ⟨_,_,l,dj,_⟩ := aux s (every _ (strong _ _))
  exact disjoint_left.mp dj l.lst (wp.symm ▸ g.path.fst)

lemma Chain.lastFew (o : Oriented r) (ha : 2 ≤ a) (p : Chain r s h P)
    (no : ∀ y ∈ P, r h y → ∀ T ⊆ P, Chain r y h T → T.card ≤ a) :
    (nb r P h).card + 2 ≤ a := by
  have cut : ∃ L : Finset V, L.card ≤ a ∧ h ∈ L ∧
      (2 ≤ L.card → ∃ z ∈ L, r z h) ∧ nb r P h ⊆ L := by
    by_cases small : P.card ≤ a
    · refine ⟨P,small,p.lst,?_,filter_subset _ _⟩
      intro big
      obtain ⟨i,j,A,B,l,e,b,_,eq,bc⟩ := p.trim (k:=1) (by omega) (by omega)
      have jh : j = h := card_le_one.mp (by omega : B.card ≤ 1) _ b.fst _ b.lst
      exact ⟨i,by rw [eq]; exact mem_union_left _ l.lst,jh ▸ e⟩
    obtain ⟨L,_,sz,hl,pr,_,out⟩ := p.tail (a:=a) (by omega)
    refine ⟨L,sz,hl,pr,?_⟩
    intro i mi
    obtain ⟨m,e⟩ := mem_nb.mp mi
    by_contra ni
    have ne : i ≠ s := by rintro rfl; exact small (no _ m e _ Subset.rfl p)
    obtain ⟨_,A,B,_,_,c,_,ee,k⟩ := out i m ni ne
    exact k.not_ge (no i m e B (by rw [ee]; exact subset_union_right) c)
  obtain ⟨L,sz,hl,pr,nl⟩ := cut
  have sub : nb r P h ⊆ L.erase h := by
    intro i mi
    have e := (mem_nb.mp mi).2
    exact mem_erase.mpr ⟨by rintro rfl; exact o e e,nl mi⟩
  have n := card_le_card sub
  have m := card_erase_add_one hl
  by_cases two : 2 ≤ L.card
  · obtain ⟨x,xl,e⟩ := pr two
    have lt := card_lt_card (show nb r P h ⊂ L.erase h from
      ⟨sub,fun rev => o e (mem_nb.mp (rev (mem_erase.mpr
        ⟨by rintro rfl; exact o e e,xl⟩))).2⟩)
    omega
  omega

end

section

variable {P F : Finset V}

lemma Chain.suffixCount (p : Chain q s h P) (v : V)
    (small : ∀ z ∈ P, r v z → ∀ T ⊆ P, Chain q z h T → T.card ≤ b) :
    (nb r P v).card ≤ b := by
  induction p with
  | one x =>
    by_cases e : r v x
    · exact (card_le_card (filter_subset _ _)).trans
        (small x (by simp) e _ Subset.rfl (.one _))
    rw [show nb r {x} v = ∅ by ext; simp; grind]; simp
  | @add i j h T ij ni p ih =>
    by_cases e : r v i
    · exact (card_le_card (filter_subset _ _)).trans
        (small i (by simp) e _ Subset.rfl (.add ij ni p))
    have eq : nb r (insert i T) v = nb r T v := by ext; simp; grind
    rw [eq]
    exact ih fun z m f B bs => small z (mem_insert_of_mem m) f B
      (bs.trans (subset_insert _ _))

lemma Return.route (g : Return r d a W P U s h) : Route r a W s h :=
  ⟨P,U,g.path,g.rings,g.dj,g.all⟩

lemma Return.sub (g : Return r d a W P U s h) : U ⊆ W := by
  rw [g.all]; exact subset_union_right

lemma secondFew (o : Oriented r) (ha : 2 ≤ a) (cap : Cap r d a)
    (g : Return r d a W P U s h) (p : Chain r x y F) (fw : Disjoint F W) :
    (nb r F y).card + 2 ≤ a := by
  apply p.lastFew o ha
  intro z _ e B bf b
  by_contra! no
  rw [g.all,disjoint_union_right] at fw
  have dj := disjoint_of_subset_left bf fw.2
  have dj' := disjoint_of_subset_left bf fw.1
  have sz := cap (show Route r a (P ∪ (B ∪ U)) s h from
    ⟨_,_,g.path,.add b e no dj g.rings,disjoint_union_right.mpr ⟨dj'.symm,g.dj⟩,rfl⟩)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dj'.symm,g.dj⟩),
    card_union_of_disjoint dj] at sz
  obtain ⟨T,tp,v,l,lt⟩ := g.far _ g.path.fst
  have := card_le_card tp
  omega

lemma outside [Fintype V] (cap : Cap r d a) (H : Hub r d a W)
    (g : Return r d a W P U s h) :
    ∃ F x y, Chain r x y F ∧ a ≤ F.card ∧ Disjoint F W ∧
      ∀ z, r y z → z ∈ F ∪ U := by
  obtain ⟨C,cw,ac,i,j,l,_⟩ := H.reserve
  let ok (F : Finset V) := Disjoint F W ∧ ∃ x y, Chain r x y F
  have base : C ∈ univ.filter ok := mem_filter.mpr ⟨mem_univ _,cw,i,j,l⟩
  obtain ⟨F,m,best⟩ := exists_max_image (univ.filter ok) card ⟨_,base⟩
  obtain ⟨fw,x,y,p⟩ := (mem_filter.mp m).2
  have af := ac.trans (best _ base)
  refine ⟨F,x,y,p,af,fw,?_⟩
  intro z e
  by_cases zw : z ∈ W
  · rw [g.all] at zw
    exact mem_union_right _ ((mem_union.mp zw).resolve_left fun zp => g.noJump cap p fw af zp e)
  apply mem_union_left
  by_contra nf
  have c := p.cat e (.one z) (by simp [nf])
  have k := best (F ∪ {z}) (mem_filter.mpr ⟨mem_univ _,
    disjoint_union_left.mpr ⟨fw,by simp [zw]⟩,x,z,c⟩)
  rw [union_comm,singleton_union,card_insert_of_notMem nf] at k
  omega

lemma degreeSum [Fintype V] (deg : Dense r d) (hit : ∀ z, r v z → z ∈ P ∪ U) :
    d ≤ (nb r P v).card + (nb r U v).card := by
  have sub : nb r (P ∪ U) v ⊆ nb r P v ∪ nb r U v := by intro z; simp; tauto
  exact (deg.inside hit).trans ((card_le_card sub).trans (card_union_le _ _))

lemma common [Fintype V] (cap : Cap r d a) (deg : Dense r d) (H : Hub r d a W)
    (g : Return r d a W P U s h)
    (p : Chain r x y F) (fw : Disjoint F W) (af : a ≤ F.card)
    {i j : V} (ax : r y i) (by' : r h j) (one : Route r a U i v) (two : Route r a U j v) :
    d ≤ (nb r U v).card := by
  apply deg.inside
  intro z e
  have m := H.shut (g.all.symm ▸ two.pre g.path by' g.dj : Route r a W s v) e
  rw [g.all] at m
  exact (mem_union.mp m).resolve_left fun zp =>
    g.ban cap (one.pre p ax (disjoint_of_subset_right g.sub fw)) fw zp af e

lemma homeFew (o : Oriented r) (ha : 2 ≤ a) (H : Hub r d a W)
    (g : Return r d a W P U s h) : (nb r P h).card + 2 ≤ a := by
  obtain ⟨B,bp,i,c,e,n,sz⟩ := g.early
  have dj := disjoint_of_subset_left bp g.dj
  have ba : B.card ≤ a := by
    by_contra! no
    have k := H.budget (show B ∪ U ⊆ W by rw [g.all]; exact union_subset_union bp Subset.rfl)
      (.add c e no dj g.rings)
    rw [card_union_of_disjoint dj] at k
    omega
  have eq : nb r P h = nb r B h := by
    ext v
    exact ⟨fun m => mem_nb.mpr ⟨n m,(mem_nb.mp m).2⟩,
      fun m => mem_nb.mpr ⟨bp (mem_nb.mp m).1,(mem_nb.mp m).2⟩⟩
  rw [eq]
  exact c.lastFew o ha fun _ _ _ _ sub _ => (card_le_card sub).trans ba

end

section

variable {K P C : Finset V} {i j t : V}

/-- Keep one end fixed at v. The path ending there is either long or
has exactly the initial start and support. -/
def Twin (a : ℕ) (U K : Finset V) (s t v : V) (q : V → V → Prop) (h : V) :=
  ∃ i j A B, ((i = s ∧ j = t) ∨ (i = t ∧ j = s)) ∧ Chain q i v A ∧
    Route q a B j h ∧ Disjoint A B ∧ U = A ∪ B ∧
    (a < A.card ∨ (i = s ∧ j = t ∧ A = K))

lemma twinFamily (vu : v ∈ U) (a : ℕ) (K : Finset V) (s t : V) :
    Family (Twin a U K s t v) U {v} {s,t} := by
  refine ⟨singleton_subset_iff.mpr vu,?_,?_,?_⟩
  · rintro q h ⟨i,j,A,B,_,p,c,dj,rfl,_⟩
    exact mem_sdiff.mpr ⟨mem_union_right _ c.target,fun hv =>
      disjoint_left.mp dj p.lst ((mem_singleton.mp hv : h = v) ▸ c.target)⟩
  · rintro q r h ⟨i,j,A,B,e,p,c,dj,rfl,n⟩ le
    exact ⟨i,j,A,B,e,p.mono le,c.mono le,dj,rfl,n⟩
  rintro r h ⟨i,j,A,B,e,p,c,dj,rfl,n⟩
  obtain ⟨w,le,l,m⟩ := p.wire
  obtain ⟨q,lq,b,u⟩ := c.wire
  refine ⟨joinR w q,fun _ _ f => f.elim (fun e => le e) (fun e => lq e),
    ⟨i,j,A,B,e,l.mono (fun _ _ e => .inl e),b.mono (fun _ _ e => .inr e),dj,rfl,n⟩,?_⟩
  have eq (x y : V) (hx : x ∈ A) (hy : y ∈ B) :
      ((A ∪ B).erase x).erase y = A.erase x ∪ B.erase y := by
    have := disjoint_left.mp dj hx
    have := disjoint_left.mp dj.symm hy
    ext; simp; grind
  have g := m.merge u (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
    (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
  have e' : ({s,t} : Finset V) = {i,j} := by ext; simp; grind
  have z : (A ∪ B) \ ({i,j} : Finset V) = ((A ∪ B).erase i).erase j := by
    ext; simp; tauto
  rw [sdiff_singleton_eq_erase,eq _ _ p.lst c.target,e',z,eq _ _ p.fst c.source]
  exact g

/-- The last a vertices can straddle the two paths. The absent joining
arc is used only in the ambient graph, never in the restricted wires. -/
lemma twinTail (k : Chain q i v K) (p : Chain q j h P)
    (e : r v j) (le : Incl q r) (ha : 2 ≤ a) :
    ∃ L, TailBlock r q {v} L h a ∧
      (∀ y ∈ P, y ∉ L → y ≠ j →
        ∃ x A B, Chain q j x A ∧ q x y ∧ Chain q y h B ∧ Disjoint A B ∧
          P = A ∪ B ∧ a < B.card) ∧
      (∀ y ∈ K, y ∉ L → y ≠ i →
        ∃ x A B, Chain q i x A ∧ q x y ∧ Chain q y v B ∧ Disjoint A B ∧
          K = A ∪ B ∧ a < P.card + B.card) := by
  by_cases large : a ≤ P.card
  · obtain ⟨L,_,lc,hl,pr,nx,out⟩ := p.tail (a:=a) (by omega)
    refine ⟨L,⟨lc,hl,?_,fun _ m n _ => nx _ m n⟩,out,?_⟩
    · intro n
      obtain ⟨x,m,f⟩ := pr n
      exact ⟨x,m,le f⟩
    intro y m _ ne
    obtain ⟨x,A,B,l,f,b,dj,eq⟩ := k.split m ne
    have := b.pos
    exact ⟨x,A,B,l,f,b,dj,eq,by omega⟩
  obtain ⟨L,_,lc,vl,_,nx,out⟩ := k.tail (a:=a-P.card) (by omega)
  refine ⟨L ∪ P,⟨(card_union_le _ _).trans (by omega),mem_union_right _ p.lst,?_,?_⟩,
    fun _ m n => (n (mem_union_right _ m)).elim,?_⟩
  · intro _
    by_cases sz : 2 ≤ P.card
    · obtain ⟨x,y,A,B,c,f,b,_,eq,bc⟩ := p.trim (k:=1) (by omega) (by omega)
      have yh := card_le_one.mp bc.le _ b.fst _ b.lst
      exact ⟨x,mem_union_right _ (eq.symm ▸ mem_union_left _ c.lst),yh ▸ le f⟩
    have jh := card_le_one.mp (by omega : P.card ≤ 1) _ p.fst _ p.lst
    exact ⟨v,mem_union_left _ vl,jh ▸ e⟩
  · intro z m n nv
    rcases mem_union.mp m with zl|zp
    · obtain ⟨y,yl,f⟩ := nx _ zl (by simpa using nv)
      exact ⟨y,mem_union_left _ yl,f⟩
    obtain ⟨y,yp,f⟩ := p.after zp n
    exact ⟨y,mem_union_right _ yp,f⟩
  intro y m n ne
  obtain ⟨x,A,B,l,f,b,dj,eq,sz⟩ := out y m (fun yl => n (mem_union_left _ yl)) ne
  exact ⟨x,A,B,l,f,b,dj,eq,by omega⟩

lemma twinEnd (k : Chain r s v K) (c : Route r a T t h) (dj : Disjoint K T)
    (vs : r v s) (vt : r v t) (o : Oriented r) (ha : 2 ≤ a) :
    ∃ z, Twin a (K ∪ T) K s t v r z ∧
      2 * (nb r (K ∪ T) z).card + 2 ≤ (K ∪ T).card + a + 1 := by
  have ne : s ≠ t := fun eq => disjoint_left.mp dj k.fst (eq.symm ▸ c.source)
  have sub : ({s,t} : Finset V) ⊆ K ∪ T :=
    insert_subset (mem_union_left _ k.fst) (singleton_subset_iff.mpr (mem_union_right _ c.source))
  have fam := twinFamily (mem_union_left T k.lst) a K s t
  have init : ∃ z, Twin a (K ∪ T) K s t v r z :=
    ⟨h,s,t,K,T,.inl ⟨rfl,rfl⟩,k,c,dj,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
  suffices ∃ z, Twin a (K ∪ T) K s t v r z ∧
      2 * (nb r (K ∪ T) z).card + (∅ : Finset V).card + 2 ≤
        (K ∪ T).card + a + ({v} : Finset V).card by simpa
  apply endpoint fam init o ha sub (by simp [ne]) ∅ (empty_subset _) (by simp)
  rintro q w z le wl ⟨i,j,M,N,starts,l,⟨P,C,p,u,pc,rfl⟩,mn,un,cond⟩ arcs m
  have vj : r v j := by rcases starts with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  obtain ⟨L,tl,outP,outM⟩ := twinTail l p vj (fun _ _ e => le (wl e)) ha
  refine ⟨L,tl,?_⟩
  intro x y e zy yl
  obtain ⟨mem,ns⟩ := mem_sdiff.mp (m.dst e)
  rw [un] at mem
  simp only [mem_insert,mem_singleton] at ns
  rcases mem_union.mp mem with ym|yn
  · obtain ⟨b,A,B,k',f,t',ab,rfl,sz⟩ := outM _ ym yl (by grind)
    have := (m.uniq e f).mpr rfl
    subst x
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at mn
    refine ⟨j,i,P ∪ B,A ∪ C,by tauto,
      (p.mono wl).cat (arcs _ zy) (t'.mono wl) mn.2.1.symm,
      ⟨A,C,k'.mono wl,u.mono wl,mn.1.2,rfl⟩,?_,?_,.inl ?_⟩
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨mn.1.1.symm,pc⟩,⟨ab.symm,mn.2.2⟩⟩
    · rw [un]; ac_rfl
    · rwa [card_union_of_disjoint mn.2.1.symm]
  refine ⟨i,j,M,P ∪ C,starts,l.mono wl,?_,mn,un,cond⟩
  rcases mem_union.mp yn with yp|yc
  · obtain ⟨b,A,B,k',f,t',ab,rfl,sz⟩ := outP _ yp yl (by grind)
    have := (m.uniq e f).mpr rfl
    subst x
    rw [disjoint_union_left] at pc
    exact ⟨A,B ∪ C,k'.mono wl,.add (t'.mono wl) (arcs _ zy) sz pc.2 (u.mono wl),
      disjoint_union_right.mpr ⟨ab,pc.1⟩,union_assoc _ _ _⟩
  obtain ⟨b,A,B,k',f,sz,t',ab,rfl⟩ := u.cut yc
  have := (m.uniq e f).mpr rfl
  subst x
  rw [disjoint_union_right] at pc
  exact ⟨P ∪ A,B,(p.mono wl).cat (arcs _ zy) (k'.mono wl) pc.1,t'.mono wl,
    disjoint_union_left.mpr ⟨pc.2,ab⟩,(union_assoc _ _ _).symm⟩

def Cross (r : V → V → Prop) (d a : ℕ) (U : Finset V) (s t : V) :=
  ∀ z, Route r a U s z → Route r a U t z → d ≤ (nb r U z).card

lemma Cross.flip (c : Cross r d a U s t) : Cross r d a U t s :=
  fun z l p => c z p l

lemma Cross.short (cross : Cross r d a U s t) (o : Oriented r) (ha : 2 ≤ a)
    (budget : U.card + a ≤ 2*d) (k : Chain r s v K) (c : Route r a T t h)
    (dj : Disjoint K T) (un : U = K ∪ T) (vs : r v s) (vt : r v t) :
    K.card ≤ a ∧ ∃ z N, Route r a N t z ∧ Disjoint K N ∧ U = K ∪ N ∧
      (nb r U z).card < d := by
  subst U
  obtain ⟨z,⟨i,j,A,B,starts,l,p,ab,eq,cond⟩,sz⟩ := twinEnd k c dj vs vt o ha
  have small : A.card ≤ a := by
    by_contra! big
    have vi : r v i := by rcases starts with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
    have vj : r v j := by rcases starts with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
    have one : Route r a (K ∪ T) i z := eq.symm ▸ p.pre l vj ab
    have two : Route r a (K ∪ T) j z := by
      obtain ⟨P,C,b,u,pc,rfl⟩ := p
      rw [disjoint_union_right] at ab
      refine ⟨P,A ∪ C,b,.add l vi big ab.2 u,disjoint_union_right.mpr ⟨ab.1.symm,pc⟩,?_⟩
      rw [eq,union_left_comm]
    have m : d ≤ (nb r (K ∪ T) z).card := by
      rcases starts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact cross _ one two
      · exact cross _ two one
    omega
  obtain ⟨rfl,rfl,rfl⟩ := cond.resolve_left (not_lt.mpr small)
  exact ⟨small,z,B,p,ab,eq,by omega⟩

end

section

variable {P B A Y : Finset V} {i j : V} {f : V → V}

/-- An entry from the home path makes the predecessor on its circuit
a possible new end. A return to the path would close a larger circuit. -/
lemma missed [Fintype V] (deg : Dense r d) (H : Hub r d a W)
    (g : Return r d a W P U s h) (le : Incl q r) (rings : Rings q a U)
    (m : Wires q U U) (ju : j ∈ U) (hj : r h j) (fj : q v j) :
    (U \ nb r U v).card ≤ d - a := by
  obtain ⟨i,B,C,p,e,sz,c,dj,eq⟩ := rings.cut ju
  have := (m.uniq e fj).mpr rfl
  subst i
  have route : Route r a U j v := ⟨B,C,p.mono le,c.mono le,dj,eq⟩
  have reach : Route r a W s v := g.all.symm ▸ route.pre g.path hj g.dj
  have sum := degreeSum deg (v:=v) (P:=P) (U:=U) (fun z vz => g.all ▸ H.shut reach vz)
  have budget := H.budget g.sub g.rings
  have small : (nb r P v).card ≤ 2*d - (a + U.card) := by
    apply g.path.suffixCount
    intro z _ vz T tp b
    have dis := disjoint_of_subset_left tp g.dj
    have sub : T ∪ U ⊆ W := by rw [g.all]; exact union_subset_union tp Subset.rfl
    have cyc : Rings r a (T ∪ U) := by
      rw [eq,← union_assoc]
      rw [eq,disjoint_union_right] at dis
      apply Rings.add (b.cat hj (p.mono le) dis.1) vz _ (disjoint_union_left.mpr ⟨dis.2,dj⟩)
        (c.mono le)
      rw [card_union_of_disjoint dis.1]; omega
    have zc := H.budget sub cyc
    rw [card_union_of_disjoint dis] at zc
    omega
  rw [card_sdiff_of_subset (show nb r U v ⊆ U from filter_subset _ _)]
  omega

lemma distinctStarts (o : Oriented r) (ha : 2 ≤ a) (budget : U.card + a ≤ 2*d)
    (rings : Rings r a U) (iu : i ∈ U) (cross : Cross r d a U i j) : i ≠ j := by
  rintro rfl
  obtain ⟨v,P,C,p,_,_,c,dj,eq⟩ := rings.cut iu
  obtain ⟨z,l,sz⟩ := endRoute (a:=a) (S:=U) (s:=i) ⟨v,P,C,p,c,dj,eq⟩ o ha
    ∅ (empty_subset _) (by simp)
  have := cross _ l l
  omega

/-- For an entry x choose the last eligible second entry in its opened cycle.
No other eligible predecessor can see that second entry. -/
lemma selectEntry (o : Oriented r) (ha : 2 ≤ a) (budget : U.card + a ≤ 2*d)
    (le : Incl q r) (rings : Rings q a U) (m : Wires q U U)
    (pred : ∀ i ∈ U, q (f i) i) (xu : x ∈ U)
    (ys : Y ⊆ U) (nn : Y.Nonempty) (cross : ∀ j ∈ Y, Cross r d a U x j) :
    ∃ j ∈ Y, ∀ i ∈ Y, i ≠ j → r (f i) x → ¬ r (f i) j := by
  have diff (i) (iy : i ∈ Y) := (distinctStarts o ha budget (rings.mono le) xu (cross i iy)).symm
  obtain ⟨z,L,C,l,_,_,c,lc,eq⟩ := rings.cut xu
  have here (i) (iy : i ∈ Y) (e : r (f i) x) : i ∈ L := by
    by_contra no
    have ic := (mem_union.mp (show i ∈ L ∪ C from eq ▸ ys iy)).resolve_left no
    obtain ⟨v,B,D,b,g,sz,u,bd,rfl⟩ := c.cut ic
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    rw [disjoint_union_right] at lc
    have route : Route r a (L ∪ D) x z := ⟨_,_,l.mono le,u.mono le,lc.2,rfl⟩
    have small := ((cross i iy).flip.short o ha budget (b.mono le) route
      (disjoint_union_right.mpr ⟨lc.1.symm,bd⟩) (by rw [eq,union_left_comm]) (le g) e).1
    omega
  by_cases some : ∃ i ∈ Y, r (f i) x
  case neg =>
    obtain ⟨i,iy⟩ := nn
    exact ⟨i,iy,fun j jy _ e => (some ⟨j,jy,e⟩).elim⟩
  let ok (K : Finset V) := ∃ j ∈ Y, r (f j) x ∧ ∃ T, Chain q x (f j) K ∧
    Chain q j z T ∧ Disjoint K T ∧ L = K ∪ T
  have base : (L.powerset.filter ok).Nonempty := by
    obtain ⟨i,iy,e⟩ := some
    obtain ⟨v,K,T,k,g,p,dj,un⟩ := l.split (here i iy e) (diff i iy)
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    exact ⟨K,mem_filter.mpr ⟨mem_powerset.mpr (by rw [un]; exact subset_union_left),
      i,iy,e,T,k,p,dj,un⟩⟩
  obtain ⟨K,mem,best⟩ := exists_max_image _ card base
  obtain ⟨j,jy,back,T,k,p,dj,un⟩ := (mem_filter.mp mem).2
  rw [un,disjoint_union_left] at lc
  have route : Route r a (T ∪ C) j z := ⟨_,_,p.mono le,c.mono le,lc.2,rfl⟩
  have edge := le (pred _ (ys jy))
  obtain ⟨_,h,N,t,kn,cover,small⟩ := (cross j jy).short o ha budget (k.mono le) route
    (disjoint_union_right.mpr ⟨dj,lc.1⟩) (by rw [eq,un,union_assoc]) back edge
  refine ⟨j,jy,?_⟩
  intro i iy ne ix ij
  have ik : i ∈ K := by
    have hi := here i iy ix
    rw [un] at hi
    by_contra no
    obtain ⟨v,M,B,b,g,u,mb,rfl⟩ := p.split ((mem_union.mp hi).resolve_left no) ne
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    rw [disjoint_union_right] at dj
    have un' : L = (K ∪ M) ∪ B := by rw [un,union_assoc]
    have sz := best (K ∪ M) (mem_filter.mpr ⟨mem_powerset.mpr
      (by rw [un']; exact subset_union_left),i,iy,ix,B,k.cat (pred _ (ys jy)) b dj.1,u,
      disjoint_union_left.mpr ⟨dj.2,mb⟩,un'⟩)
    rw [card_union_of_disjoint dj.1] at sz
    have := b.pos
    omega
  have one : Route r a U x h := cover.symm ▸ t.pre (k.mono le) edge kn
  obtain ⟨v,M,B,b,g,u,mb,splitK⟩ := k.split ik (diff i iy)
  have := (m.uniq g (pred _ (ys iy))).mpr rfl
  subst v
  have rot : Chain r i (f i) K := by
    rw [splitK,union_comm]
    exact (u.mono le).cat back (b.mono le) mb.symm
  have two : Route r a U i h := cover.symm ▸ t.pre rot ij kn
  exact (not_lt.mpr (cross i iy h one two)) small

end

section

variable {A Y : Finset V} {f : V → V}

/-- Remove one entry of each kind. Every remaining predecessor misses at
least one of the two removed points, so the strict bound goes down by one. -/
lemma discard (k : ℕ) (au : A ⊆ U) (yu : Y ⊆ U) (dj : Disjoint A Y)
    (ak : k < A.card) (yk : k < Y.card)
    (miss : ∀ i ∈ Y, ∀ T ⊆ U, (∀ z ∈ T, ¬ r (f i) z) → T.card < k)
    (pick : ∀ x ∈ A, ∀ B ⊆ Y, B.Nonempty →
      ∃ j ∈ B, ∀ i ∈ B, i ≠ j → r (f i) x → ¬ r (f i) j) : False := by
  induction k generalizing A Y U with
  | zero =>
    obtain ⟨i,iy⟩ := card_pos.mp yk
    exact Nat.not_lt_zero _ (miss i iy ∅ (empty_subset _) (by simp))
  | succ k ih =>
    obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨j,jy,sel⟩ := pick x xa Y Subset.rfl (card_pos.mp (by omega))
    let R := U \ {x,j}
    have left : A.erase x ⊆ R := by
      intro v m
      obtain ⟨ne,va⟩ := mem_erase.mp m
      have nj : v ≠ j := fun eq => disjoint_left.mp dj va (eq.symm ▸ jy)
      exact mem_sdiff.mpr ⟨au va,by simp [ne,nj]⟩
    have right : Y.erase j ⊆ R := by
      intro v m
      obtain ⟨ne,vy⟩ := mem_erase.mp m
      have nx : v ≠ x := fun eq => disjoint_left.mp dj.symm vy (eq.symm ▸ xa)
      exact mem_sdiff.mpr ⟨yu vy,by simp [ne,nx]⟩
    apply ih left right (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
    · have := card_erase_add_one xa; omega
    · have := card_erase_add_one jy; omega
    · intro i m T sub none
      obtain ⟨ne,iy⟩ := mem_erase.mp m
      have extra : ∃ v ∈ U, v ∉ T ∧ ¬ r (f i) v := by
        by_cases e : r (f i) x
        · exact ⟨j,yu jy,fun jt => (mem_sdiff.mp (sub jt)).2 (by simp),sel i iy ne e⟩
        exact ⟨x,au xa,fun xt => (mem_sdiff.mp (sub xt)).2 (by simp),e⟩
      obtain ⟨v,vu,nv,no⟩ := extra
      have b := miss i iy (insert v T) (insert_subset vu (sub.trans sdiff_subset)) (by
        intro z hz
        rcases mem_insert.mp hz with rfl|m
        · exact no
        exact none z m)
      rw [card_insert_of_notMem nv] at b
      omega
    · exact fun v m B sub => pick v (mem_of_mem_erase m) B (sub.trans (erase_subset _ _))

lemma impossible [Nonempty V] (o : Oriented r) (ha : 2 ≤ a)
    (budget : U.card + a ≤ 2*d) (rings : Rings r a U)
    (au : A ⊆ U) (yu : Y ⊆ U)
    (ac : d-a+2 ≤ A.card) (yc : d-a+2 ≤ Y.card)
    (cross : ∀ x ∈ A, ∀ j ∈ Y, Cross r d a U x j)
    (bound : ∀ q, Incl q r → Rings q a U → Wires q U U →
      ∀ j ∈ Y, ∀ v, q v j → (U \ nb r U v).card ≤ d-a) : False := by
  have dj : Disjoint A Y := disjoint_left.mpr fun x xa xy =>
    distinctStarts o ha budget rings (au xa) (cross x xa x xy) rfl
  obtain ⟨q,le,c,m⟩ := rings.wire
  have onto : ∀ j ∈ U, ∃ v, q v j := fun _ hj => m.onto rfl hj
  choose! f pred using onto
  refine discard (r:=r) (f:=f) (d-a+1) au yu dj (by omega) (by omega) ?_ ?_
  · intro i iy T sub none
    have inc : T ⊆ U \ nb r U (f i) := fun z zt =>
      mem_sdiff.mpr ⟨sub zt,fun e => none z zt (mem_nb.mp e).2⟩
    exact Nat.lt_succ_of_le ((card_le_card inc).trans (bound q le c m i iy _ (pred _ (yu iy))))
  intro x xa B by' nn
  exact selectEntry (f:=f) o ha budget le c m pred (au xa) (by'.trans yu) nn
    fun j jb => cross x xa j (by' jb)

lemma pathBound [Fintype V] [Nonempty V] (o : Oriented r) (deg : Dense r d)
    (strong : ∀ i j, Relation.ReflTransGen r i j)
    (bound : ∀ ⦃s h S⦄, Chain r s h S → S.card ≤ 2*d) : False := by
  obtain ⟨i,hi,large,cap⟩ := threshold o deg bound
  have ha : 2 ≤ i+1 := by omega
  obtain ⟨W,H⟩ := hub large cap
  obtain ⟨P,U,s,h,g⟩ := getReturn o deg ha H
  have size := live strong H g cap
  have budget := H.budget g.sub g.rings
  obtain ⟨F,x,y,p,af,fw,hit⟩ := outside cap H g
  have cy := degreeSum deg hit
  have ch := degreeSum deg (v:=h) (P:=P) (U:=U) (fun _ e => g.all ▸ H.shut g.route e)
  have fy := secondFew o ha cap g p fw
  have fh := homeFew o ha H g
  apply impossible (A:=nb r U y) (Y:=nb r U h) o ha budget g.rings
    (filter_subset _ _) (filter_subset _ _) (by omega) (by omega)
  · intro b by' j jh v one two
    exact common cap deg H g p fw af (mem_nb.mp by').2 (mem_nb.mp jh).2 one two
  intro q le c m j jh v e
  exact missed deg H g le c m (mem_nb.mp jh).1 (mem_nb.mp jh).2 e

end

end LongRoute

open LongRoute

theorem opgR3H2_proof : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3.H2 := by
  intro V _ _ G _ k _ hor strong regular _
  have deg : Dense G.Adj k := by
    intro x
    have eq : nb G.Adj univ x = univ.filter (fun y => G.Adj x y) := by ext; simp
    rw [eq]
    exact (regular x).ge
  by_contra no
  apply pathBound (r:=G.Adj) (fun x y => hor x y) deg strong
  intro s h S p
  exact le_of_not_gt fun hs => no (p.long hs)

end OpgPartH2

theorem OMA.solution : type_of% @OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree.main :=
  OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3.main opgR3H1_proof opgR3H2_proof
