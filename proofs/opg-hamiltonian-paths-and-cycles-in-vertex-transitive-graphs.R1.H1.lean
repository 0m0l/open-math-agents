import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

/-!
# Proof of `opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H1`

A connected vertex-transitive graph with a prime number `p >= 3` of vertices has a Hamiltonian path
(Turner 1967; the graph is a circulant).

The automorphisms form a subgroup of the permutations of the vertices that acts transitively, so `p` divides
its order, and by Cauchy's theorem it contains an element `s` of order `p`. A permutation of order `p` of a
set with `p` elements is a single `p`-cycle. The graph has an edge `u z`, and `z = (s ^ k) u` for some `k`.
Put `t = s ^ k`. Then `t` is again an automorphism of order `p`, hence a `p`-cycle, and the vertices
`u, t u, t^2 u, ..., t^(p-1) u` are distinct, exhaust the graph, and consecutive ones are adjacent.
-/

namespace OMA.LovaszPrime

/-- Automorphisms of `G`, as a subgroup of the permutations of the vertices. -/
def autSubgroup {V : Type} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ a b, G.Adj (σ a) (σ b) ↔ G.Adj a b}
  mul_mem' := by
    intro σ τ hσ hτ a b
    show G.Adj (σ (τ a)) (σ (τ b)) ↔ G.Adj a b
    rw [hσ, hτ]
  one_mem' := by
    intro a b
    exact Iff.rfl
  inv_mem' := by
    intro σ hσ a b
    have e : ∀ x, σ (σ⁻¹ x) = x := by
      intro x
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have h := hσ (σ⁻¹ a) (σ⁻¹ b)
    rw [e a, e b] at h
    exact h.symm

/-- A sequence of vertices in which consecutive terms are adjacent is the support of a walk. -/
theorem exists_walk_of_seq {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (h : ∀ m, G.Adj (f m) (f (m + 1))) (m : ℕ) :
    ∃ p : G.Walk (f 0) (f m), p.support = (List.range (m + 1)).map f := by
  induction m with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat (h m), ?_⟩
    rw [SimpleGraph.Walk.support_concat, hp, List.range_succ (n := m + 1), List.map_append]
    simp

/-- A permutation of a set with a prime number `p` of elements whose order is `p` is a cycle
that moves every element. -/
theorem cycle_of_order {V : Type} [Fintype V] [DecidableEq V] (τ : Equiv.Perm V)
    (hp : (Fintype.card V).Prime) (hord : orderOf τ = Fintype.card V) :
    τ.IsCycle ∧ ∀ x, τ x ≠ x := by
  have hc : τ.IsCycle := Equiv.Perm.isCycle_of_prime_order'' hp hord
  refine ⟨hc, ?_⟩
  have hcard : τ.support.card = Fintype.card V := by
    rw [← hc.orderOf, hord]
  have huniv : τ.support = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp hcard
  intro x
  have hx : x ∈ τ.support := by
    rw [huniv]
    exact Finset.mem_univ x
  exact Equiv.Perm.mem_support.mp hx

/-- Turner's theorem, path form: a vertex-transitive graph with a prime number of vertices and at
least one edge has a Hamiltonian path. -/
theorem prime_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hp : (Fintype.card V).Prime) (hadj : ∃ u z : V, G.Adj u z)
    (hvt : ∀ u v : V, ∃ f : G ≃g G, f u = v) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  classical
  have : Fact (Fintype.card V).Prime := ⟨hp⟩
  obtain ⟨u, z, huz⟩ := hadj
  have htrans : ∀ a b : V, ∃ σ : autSubgroup G, (σ : Equiv.Perm V) a = b := by
    intro a b
    obtain ⟨f, hf⟩ := hvt a b
    refine ⟨⟨f.toEquiv, ?_⟩, hf⟩
    intro x y
    exact f.map_rel_iff
  -- the number of vertices divides the order of the automorphism group
  have hdvd : Fintype.card V ∣ Nat.card (autSubgroup G) := by
    have h1 := MulAction.index_stabilizer (autSubgroup G) u
    have horb : MulAction.orbit (autSubgroup G) u = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨σ, hσ⟩ := htrans u v
      exact ⟨σ, hσ⟩
    rw [horb, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    rw [← h1]
    exact Subgroup.index_dvd_card _
  -- Cauchy: an automorphism of order p
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (Fintype.card V) hdvd
  have hs : orderOf (σ : Equiv.Perm V) = Fintype.card V := by
    rw [Subgroup.orderOf_coe]
    exact hσ
  obtain ⟨hsc, hsm⟩ := cycle_of_order (σ : Equiv.Perm V) hp hs
  obtain ⟨k, hk⟩ := hsc.exists_pow_eq (hsm u) (hsm z)
  -- τ = σ ^ k sends u to its neighbour z
  have hτmem : (σ : Equiv.Perm V) ^ k ∈ autSubgroup G := Subgroup.pow_mem _ σ.2 k
  set τ : Equiv.Perm V := (σ : Equiv.Perm V) ^ k with hτ
  have hne : τ ≠ 1 := by
    intro h1
    rw [h1] at hk
    exact G.ne_of_adj huz hk
  have hpow : τ ^ Fintype.card V = 1 := by
    rw [hτ, ← pow_mul, mul_comm, pow_mul, ← hs, pow_orderOf_eq_one, one_pow]
  have hτord : orderOf τ = Fintype.card V := orderOf_eq_prime hpow hne
  obtain ⟨hτc, hτm⟩ := cycle_of_order τ hp hτord
  -- consecutive powers are adjacent
  have hstep : ∀ m : ℕ, G.Adj ((τ ^ m) u) ((τ ^ (m + 1)) u) := by
    intro m
    have hm : τ ^ m ∈ autSubgroup G := Subgroup.pow_mem _ hτmem m
    have h2 : (τ ^ (m + 1)) u = (τ ^ m) (τ u) := by
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [h2, hk]
    exact (hm u z).mpr huz
  obtain ⟨p, hsupp⟩ := exists_walk_of_seq G (fun m => (τ ^ m) u) hstep (Fintype.card V - 1)
  refine ⟨_, _, p, ?_⟩
  have hpos : 0 < Fintype.card V := hp.pos
  have hlen : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  intro a
  rw [hsupp, hlen]
  apply List.count_eq_one_of_mem
  · -- no repetition
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    have hi' : i < Fintype.card V := List.mem_range.mp hi
    have hj' : j < Fintype.card V := List.mem_range.mp hj
    have key : ∀ i j : ℕ, i ≤ j → j < Fintype.card V → (τ ^ i) u = (τ ^ j) u → i = j := by
      intro i j hle hj hij
      have h3 : (τ ^ (j - i)) u = u := by
        have h4 : (τ ^ j) u = (τ ^ i) ((τ ^ (j - i)) u) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
        rw [h4] at hij
        exact ((τ ^ i).injective hij).symm
      have h5 : τ ^ (j - i) = 1 := (hτc.pow_eq_one_iff' (hτm u)).mpr h3
      have h6 : Fintype.card V ∣ j - i := by
        rw [← hτord]
        exact orderOf_dvd_of_pow_eq_one h5
      have h7 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h6 (by omega)
      omega
    rcases Nat.le_total i j with hle | hle
    · exact key i j hle hj' hij
    · exact (key j i hle hi' hij.symm).symm
  · -- every vertex occurs
    obtain ⟨i, hi⟩ := hτc.exists_pow_eq (hτm u) (hτm a)
    refine List.mem_map.mpr ⟨i % Fintype.card V, List.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
    show (τ ^ (i % Fintype.card V)) u = a
    rw [← hτord, pow_mod_orderOf]
    exact hi

end OMA.LovaszPrime

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H1 := by
  intro V _ _ G h3 hp hc hvt
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hc.preconnected a b
  have hadj : ∃ u z : V, G.Adj u z := by
    cases w with
    | nil => exact absurd rfl hab
    | cons h _ => exact ⟨_, _, h⟩
  exact OMA.LovaszPrime.prime_case G hp hadj hvt
