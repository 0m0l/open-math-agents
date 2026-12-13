import OMAReductions.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1
import Mathlib

-- Credit: @chenran818; prime-order orbit argument adapted with thanks to @ryanchard (PR #180657).
-- Structural vertex-transitive quotient decomposition.
namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1
open OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs
open SimpleGraph
open Function

theorem lift_path {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (Q : SimpleGraph W) (π : V → W)
    (hlink : ∀ v w, Q.Adj (π v) w → ∃ u, π u=w ∧ G.Adj v u)
    (hblock : ∀ v : V, ∃ (z : V) (p : G.Walk v z), p.IsPath ∧
      ∀ x, x ∈ p.support ↔ π x = π v)
    {a b : W} (p : Q.Walk a b) (hp : p.IsPath) (v : V) (hv : π v=a) :
    ∃ (z : V) (r : G.Walk v z), r.IsPath ∧ ∀ x, x ∈ r.support ↔ π x ∈ p.support := by
  induction p generalizing v with
  | nil =>
    obtain ⟨z,r,hr,hmem⟩ := hblock v
    exact ⟨z,r,hr,fun x => by simpa [hv] using hmem x⟩
  | @cons a b c hab p ih =>
    obtain ⟨z,r,hr,hrmem⟩ := hblock v
    have hz : π z = a := (hrmem z).mp r.end_mem_support |>.trans hv
    obtain ⟨u,hu,huadj⟩ := hlink z b (by rwa [hz])
    obtain ⟨t,s,hs,hsmem⟩ := ih hp.of_cons u hu
    let R := r.append (Walk.cons huadj s)
    have hsup : R.support = r.support ++ s.support := by
      simp [R,Walk.support_append]
    have hn : a ∉ p.support := (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hp.support_nodup)).1
    have hpath : R.IsPath := by
      apply Walk.IsPath.mk'
      rw [hsup,List.nodup_append]
      refine ⟨hr.support_nodup,hs.support_nodup,?_⟩
      intro x hx y hy hxy
      subst y
      exact hn (by rw [←hv,←(hrmem x).mp hx]; exact (hsmem x).mp hy)
    refine ⟨t,R,hpath,?_⟩
    intro x
    rw [hsup,List.mem_append,hrmem,hsmem,Walk.support_cons,List.mem_cons,hv]

theorem block_from_hamiltonian {V W : Type} [DecidableEq V]
    (G : SimpleGraph V) (π : V → W) (v : V)
    (ht : IsVertexTransitive (G.induce {x | π x = π v}))
    (hh : ∃ a b : {x // π x = π v},
      ∃ p : (G.induce {x | π x = π v}).Walk a b, p.IsHamiltonian) :
    ∃ (z : V) (p : G.Walk v z), p.IsPath ∧ ∀ x, x ∈ p.support ↔ π x = π v := by
  obtain ⟨a,b,p,hp⟩ := hh
  let v' : {x // π x = π v} := ⟨v,rfl⟩
  obtain ⟨e,he⟩ := ht a v'
  let p' := (p.map e.toHom).copy he rfl
  have hp' : p'.IsHamiltonian := by
    have h := hp.map e.toHom e.toEquiv.bijective
    intro x
    simpa [p',Walk.support_copy] using h x
  let f : G.induce {x | π x = π v} →g G := ⟨Subtype.val,fun h => h⟩
  let R := p'.map f
  have hR : R.IsPath := hp'.isPath.map (f := f) Subtype.val_injective
  refine ⟨(e b).val,R,hR,?_⟩
  intro x
  change x ∈ (p'.map f).support ↔ π x = π v
  rw [Walk.support_map,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x,hx⟩,hp'.mem_support ⟨x,hx⟩,rfl⟩

theorem tiny_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hpos : 0 < Fintype.card V) (hc : Fintype.card V ≤ 2) (hcon : G.Preconnected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  by_cases h1 : Fintype.card V ≤ 1
  · have : Subsingleton V := ⟨Fintype.card_le_one_iff.mp h1⟩
    exact ⟨a,a,Walk.nil,Walk.IsHamiltonian.of_subsingleton⟩
  · have h2 : Fintype.card V = 2 := by omega
    obtain ⟨b,hb⟩ : ∃ b : V, b≠a := by
      by_contra! hn
      exact h1 (Fintype.card_le_one_iff.mpr fun u v => (hn u).trans (hn v).symm)
    obtain ⟨p⟩ := hcon a b
    have hadj : ∃ c : V, G.Adj a c := by
      cases p with
      | nil => exact (hb rfl).elim
      | cons h _ => exact ⟨_,h⟩
    obtain ⟨c,hc⟩ := hadj
    let r : G.Walk a c := Walk.cons hc Walk.nil
    have hr : r.IsPath := Walk.IsPath.mk' (by simp [r,hc.ne])
    refine ⟨a,c,r,?_⟩
    apply hr.isHamiltonian_of_mem
    intro x
    have hset : ({a,c} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [hc.ne,h2]
    have hx : x ∈ ({a,c} : Finset V) := by rw [hset]; simp
    simpa [r] using hx

-- Prime-order orbit argument follows @ryanchard's sibling proof PR #180657,
-- with local subgroup and a list-to-walk construction.
theorem prime_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h3 : 3 ≤ Fintype.card V) (hp : (Fintype.card V).Prime)
    (hc : G.Preconnected) (ht : IsVertexTransitive G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {σ | ∀ a b, G.Adj (σ a) (σ b) ↔ G.Adj a b}
      one_mem' := by intro a b; simp
      mul_mem' := by
        intro σ τ hσ hτ a b
        simp only [Set.mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply] at *
        rw [hσ, hτ]
      inv_mem' := by
        intro σ hσ a b
        simp only [Set.mem_ofPred_eq] at *
        rw [← hσ]
        simp }
  set p := Fintype.card V with hpdef
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have horb : MulAction.orbit A u = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨f, hf⟩ := ht u v
    refine ⟨⟨f.toEquiv, fun a b => f.map_adj_iff⟩, ?_⟩
    exact hf
  have hdvd : p ∣ Nat.card A := by
    have h1 := MulAction.index_stabilizer A u
    rw [horb, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    rw [← hpdef] at h1
    rw [← h1]
    exact Subgroup.index_dvd_card _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  set σ : Equiv.Perm V := (x : Equiv.Perm V) with hσdef
  have hσmem : σ ∈ A := x.2
  have hσord : orderOf σ = p := by rw [hσdef, Subgroup.orderOf_coe, hx]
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
  have hne : ∃ w : V, w ≠ u := by
    by_contra hcon
    push Not at hcon
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hcon a, hcon b])
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hc u w
  obtain ⟨v, huv⟩ : ∃ v, G.Adj u v := by
    cases wk with
    | nil => exact absurd rfl hw
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨k, hk⟩ := hσc.exists_pow_eq (hσs u) (hσs v)
  set τ := σ ^ k with hτdef
  have hτmem : τ ∈ A := pow_mem hσmem k
  have hτu : τ u ≠ u := by rw [hk]; exact (G.ne_of_adj huv).symm
  have hτord : orderOf τ = p := by
    have h1 : orderOf τ ∣ p := by
      rw [← hσord]; exact orderOf_dvd_of_pow_eq_one (by rw [hτdef, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    rcases (Nat.dvd_prime hp).mp h1 with h | h
    · exfalso; rw [orderOf_eq_one_iff] at h; rw [h] at hτu; exact hτu rfl
    · exact h
  obtain ⟨hτc, hτs⟩ := cyc τ hτord
  have hadj : ∀ i : ℕ, G.Adj ((τ ^ i) u) ((τ ^ (i + 1)) u) := by
    intro i
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact ((A.pow_mem hτmem i) u (τ u)).mpr (by rwa [hk])
  let l := (List.range p).map (fun i => (τ^i) u)
  have hlne : l ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp [l] at hh
    exact hp.ne_zero hh
  have hlchain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simpa [l] using hadj i
  have hlnodup : l.Nodup := by
    dsimp [l]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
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
  have hlmem : ∀ a : V, a ∈ l := by
    intro a
    obtain ⟨i, hi⟩ := hτc.exists_pow_eq (hτs u) (hτs a)
    simp only [l,List.mem_map,List.mem_range]
    refine ⟨i % p, Nat.mod_lt _ hp.pos, ?_⟩
    rw [← hτord, pow_mod_orderOf, hi]
  let r := Walk.ofSupport l hlne hlchain
  refine ⟨_,_,r,?_⟩
  have hr : r.IsPath := Walk.IsPath.mk' (by simpa [r, Walk.support_ofSupport] using hlnodup)
  exact hr.isHamiltonian_of_mem (fun w => by simpa [r,Walk.support_ofSupport] using hlmem w)

/-- Indecomposable Cayley case (a regular group of automorphisms). The excluded
decompositions have a proper VT quotient, each fiber internally connected and VT,
and each vertex has a neighbor in every adjacent quotient fiber. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Preconnected → IsVertexTransitive G →
    ¬ (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (π : V → W) (Q : SimpleGraph W),
      Surjective π ∧ 1 < Fintype.card W ∧ Fintype.card W < Fintype.card V ∧
      Q.Preconnected ∧ IsVertexTransitive Q ∧
      (∀ w : W, (G.induce {v | π v = w}).Preconnected ∧
        IsVertexTransitive (G.induce {v | π v = w})) ∧
      (∀ v w, Q.Adj (π v) w → ∃ u, π u = w ∧ G.Adj v u)) →
    (∃ A : Subgroup (Equiv.Perm V),
      (∀ σ : A, ∀ v w : V, G.Adj (σ.1 v) (σ.1 w) ↔ G.Adj v w) ∧
      (∀ v w : V, ∃! σ : A, σ.1 v = w)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Indecomposable non-Cayley case. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Preconnected → IsVertexTransitive G →
    ¬ (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (π : V → W) (Q : SimpleGraph W),
      Surjective π ∧ 1 < Fintype.card W ∧ Fintype.card W < Fintype.card V ∧
      Q.Preconnected ∧ IsVertexTransitive Q ∧
      (∀ w : W, (G.induce {v | π v = w}).Preconnected ∧
        IsVertexTransitive (G.induce {v | π v = w})) ∧
      (∀ v w, Q.Adj (π v) w → ∃ u, π u = w ∧ G.Adj v u)) →
    ¬ (∃ A : Subgroup (Equiv.Perm V),
      (∀ σ : A, ∀ v w : V, G.Adj (σ.1 v) (σ.1 w) ↔ G.Adj v w) ∧
      (∀ v w : V, ∃! σ : A, σ.1 v = w)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1.H2 := by
  classical
  intro h1 h2
  have total : ∀ k : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = k → 0 < Fintype.card V →
      G.Preconnected → IsVertexTransitive G → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V _ _ G hk hpos hcon hvt
      by_cases hsmall : Fintype.card V ≤ 2
      · exact tiny_case G hpos hsmall hcon
      have h3 : 3 ≤ Fintype.card V := by omega
      by_cases hprime : (Fintype.card V).Prime
      · exact prime_case G h3 hprime hcon hvt
      by_cases hdec : (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (π : V → W) (Q : SimpleGraph W),
      Surjective π ∧ 1 < Fintype.card W ∧ Fintype.card W < Fintype.card V ∧
      Q.Preconnected ∧ IsVertexTransitive Q ∧
      (∀ w : W, (G.induce {v | π v = w}).Preconnected ∧
        IsVertexTransitive (G.induce {v | π v = w})) ∧
      (∀ v w, Q.Adj (π v) w → ∃ u, π u = w ∧ G.Adj v u))
      · obtain ⟨W,fW,dW,π,Q,hsurj,hW1,hWlt,hQcon,hQvt,hfib,hlink⟩ := hdec
        let : Fintype W := fW
        let : DecidableEq W := dW
        have hWpos : 0 < Fintype.card W := by omega
        obtain ⟨a,b,p,hp⟩ := ih (Fintype.card W) (by omega) Q rfl hWpos hQcon hQvt
        have hblock : ∀ v : V, ∃ (z : V) (r : G.Walk v z), r.IsPath ∧
            ∀ x, x ∈ r.support ↔ π x = π v := by
          intro v
          have hgtr : ∃ w : W, w ≠ π v := by
            by_contra! hh
            have hle : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hh a).trans (hh b).symm
            omega
          obtain ⟨w,hw⟩ := hgtr
          obtain ⟨x,hx⟩ := hsurj w
          have hxne : π x ≠ π v := by rw [hx]; exact hw
          have hsub : Fintype.card {x : V // π x = π v} < Fintype.card V :=
            Fintype.card_subtype_lt (x := x) hxne
          have hsubpos : 0 < Fintype.card {x : V // π x = π v} :=
            Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
          have hpath := ih _ (by omega : Fintype.card {x : V // π x = π v} < k)
            (G.induce {x | π x = π v}) rfl hsubpos (hfib (π v)).1 (hfib (π v)).2
          exact block_from_hamiltonian G π v (hfib (π v)).2 hpath
        obtain ⟨v,hv⟩ := hsurj a
        obtain ⟨z,r,hr,hmem⟩ := lift_path G Q π hlink hblock p hp.isPath v hv
        exact ⟨v,z,r,hr.isHamiltonian_of_mem fun x => (hmem x).mpr (hp.mem_support (π x))⟩
      · by_cases hcay : (∃ A : Subgroup (Equiv.Perm V),
      (∀ σ : A, ∀ v w : V, G.Adj (σ.1 v) (σ.1 w) ↔ G.Adj v w) ∧
      (∀ v w : V, ∃! σ : A, σ.1 v = w))
        · exact h1 G h3 hprime hcon hvt hdec hcay
        · exact h2 G h3 hprime hcon hvt hdec hcay
  intro V _ _ G h3 _ hcon hvt
  exact total (Fintype.card V) G rfl (by omega) hcon hvt


end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1_H2_R1
