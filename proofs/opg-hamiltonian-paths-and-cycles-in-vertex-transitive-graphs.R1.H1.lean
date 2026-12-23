import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

-- Step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H1: hypothesis H1 of reduction opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1
-- Credit: @ryanchard
-- Proof: the automorphism group acts transitively on p vertices, so p divides its order and
-- (Cauchy) it contains an automorphism of order p, which is a p-cycle. Some power tau of it
-- maps a vertex u to a neighbour; tau is again a p-cycle, and u, tau u, ..., tau^(p-1) u is a
-- Hamiltonian path.

namespace OMA.OpgVTPrime

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-- The automorphisms of `G`, as a subgroup of the permutations of the vertices. -/
def autSub {V : Type} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ a b, G.Adj (σ a) (σ b) ↔ G.Adj a b}
  one_mem' := by intro a b; simp
  mul_mem' := by
    intro σ τ hσ hτ a b
    simp only [Set.mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply] at *
    rw [hσ, hτ]
  inv_mem' := by
    intro σ hσ a b
    simp only [Set.mem_ofPred_eq] at *
    rw [← hσ]
    simp

lemma pow_mem_adj {V : Type} {G : SimpleGraph V} {τ : Equiv.Perm V} (hτ : τ ∈ autSub G)
    (n : ℕ) (a b : V) : G.Adj ((τ ^ n) a) ((τ ^ n) b) ↔ G.Adj a b :=
  (pow_mem hτ n) a b

/-- The walk `u, τ u, ..., τ^n u`. -/
def orbWalk {V : Type} {G : SimpleGraph V} (τ : Equiv.Perm V) (u : V)
    (h : ∀ n : ℕ, G.Adj ((τ ^ n) u) ((τ ^ (n + 1)) u)) : (n : ℕ) → G.Walk u ((τ ^ n) u)
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (orbWalk τ u h n).concat (h n)

lemma orbWalk_support {V : Type} {G : SimpleGraph V} (τ : Equiv.Perm V) (u : V)
    (h : ∀ n : ℕ, G.Adj ((τ ^ n) u) ((τ ^ (n + 1)) u)) (n : ℕ) :
    (orbWalk τ u h n).support = (List.range (n + 1)).map (fun i => (τ ^ i) u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbWalk, SimpleGraph.Walk.support_concat, ih]
    simp [List.range_succ]

theorem prime_case : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  intro V _ _ G h3 hp hc ht
  set p := Fintype.card V with hpdef
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u⟩ := hc.nonempty
  -- the orbit of `u` is everything
  have horb : MulAction.orbit (autSub G) u = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨f, hf⟩ := ht u v
    refine ⟨⟨f.toEquiv, fun a b => f.map_adj_iff⟩, ?_⟩
    exact hf
  have hdvd : p ∣ Nat.card (autSub G) := by
    have h1 := MulAction.index_stabilizer (autSub G) u
    rw [horb, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    rw [← hpdef] at h1
    rw [← h1]
    exact Subgroup.index_dvd_card _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  set σ : Equiv.Perm V := (x : Equiv.Perm V) with hσdef
  have hσmem : σ ∈ autSub G := x.2
  have hσord : orderOf σ = p := by rw [hσdef, Subgroup.orderOf_coe, hx]
  -- a permutation of order `p` is a cycle with full support
  have cyc : ∀ τ : Equiv.Perm V, orderOf τ = p → τ.IsCycle ∧ ∀ a, τ a ≠ a := by
    intro τ hτ
    have hcy : τ.IsCycle := by
      apply Equiv.Perm.isCycle_of_prime_order'
      · rw [hτ]; exact hp
      · rw [hτ]; have : 0 < p := hp.pos; omega
    refine ⟨hcy, ?_⟩
    have hs : τ.support = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← hcy.orderOf, hτ]
    intro a
    have : a ∈ τ.support := by rw [hs]; exact Finset.mem_univ a
    exact Equiv.Perm.mem_support.mp this
  obtain ⟨hσc, hσs⟩ := cyc σ hσord
  -- a neighbour of `u`
  have hne : ∃ w : V, w ≠ u := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hcon a, hcon b])
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hc.preconnected u w
  obtain ⟨v, huv⟩ : ∃ v, G.Adj u v := by
    cases wk with
    | nil => exact absurd rfl hw
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨k, hk⟩ := hσc.exists_pow_eq (hσs u) (hσs v)
  set τ := σ ^ k with hτdef
  have hτmem : τ ∈ autSub G := pow_mem hσmem k
  have hτu : τ u ≠ u := by rw [hk]; exact (G.ne_of_adj huv).symm
  have hτord : orderOf τ = p := by
    have h1 : orderOf τ ∣ p := by
      rw [← hσord]; exact orderOf_dvd_of_pow_eq_one (by rw [hτdef, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    rcases (Nat.dvd_prime hp).mp h1 with h | h
    · exfalso; rw [orderOf_eq_one_iff] at h; rw [h] at hτu; exact hτu rfl
    · exact h
  obtain ⟨hτc, hτs⟩ := cyc τ hτord
  have hadj : ∀ n : ℕ, G.Adj ((τ ^ n) u) ((τ ^ (n + 1)) u) := by
    intro n
    rw [pow_succ, Equiv.Perm.mul_apply, pow_mem_adj hτmem, hk]
    exact huv
  refine ⟨u, _, orbWalk τ u hadj (p - 1), ?_⟩
  intro a
  rw [orbWalk_support]
  have hp1 : p - 1 + 1 = p := by have := hp.pos; omega
  rw [hp1]
  apply List.count_eq_one_of_mem
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    simp only [List.mem_range] at hi hj
    by_contra hne
    have key : ∀ i j : ℕ, i < p → j < p → i < j → (τ ^ i) u = (τ ^ j) u → False := by
      intro i j hi hj hlt he
      have : (τ ^ (j - i)) u = u := by
        have : τ ^ j = τ ^ i * τ ^ (j - i) := by rw [← pow_add]; congr 1; omega
        rw [this, Equiv.Perm.mul_apply] at he
        exact ((τ ^ i).injective he).symm
      have h1 : τ ^ (j - i) = 1 := (hτc.pow_eq_one_iff).mpr ⟨u, hτs u, this⟩
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [hτord] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j hi hj h hij
    · exact key j i hj hi h hij.symm
  · obtain ⟨i, hi⟩ := hτc.exists_pow_eq (hτs u) (hτs a)
    simp only [List.mem_map, List.mem_range]
    refine ⟨i % p, Nat.mod_lt _ hp.pos, ?_⟩
    rw [← hτord, pow_mod_orderOf, hi]


end OMA.OpgVTPrime

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H1 :=
  OMA.OpgVTPrime.prime_case
