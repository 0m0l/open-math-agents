import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
Two further sharp cores: copies of K(3,3) glued along an edge, and the cube minus a vertex.

The edge book. E(s) is made of s copies of K(3,3) sharing one edge and otherwise
disjoint. Its vertices are the two ends of the common edge, inl false and
inl true, and four private vertices inr (i, side, j) for every copy i. H1 is
the bound ex(n, E(s)) ≤ (1+o(1)) n^(5/3)/2: in a host without E(s), after
removing boundedly many vertices the bipartite graph between the two
neighbourhoods of an edge has no four-cycle, which bounds the walks of length
three between the ends of every edge; a weighted count of closed walks of
length four then gives the bound with the sharp constant. With Brown's lower
bound for K(3,3) (On graphs that do not contain a Thomsen graph, Canad. Math.
Bull. 9 (1966)), the first half of H3, every J with K(3,3) ⊑ J ⊑ E(s) has
ex(n,J) asymptotic to n^(5/3)/2.

The cube minus a vertex. L has a root joined to three vertices, and every two
of these three have one private common neighbour; this is the graph L_3 of
Füredi, On a Turán type problem of Erdős, Combinatorica 11 (1991), who proved
ex(n, L) = O(n^(3/2)). H2 is the upper bound (1+o(1)) (sqrt(2)/2) n^(3/2).
The matching lower bound is proved here from the second half of H3, the
classical lower bound ex(n, C4) ≥ (1-o(1)) n^(3/2)/2 for the four-cycle
(Erdős, Rényi and Sós; Brown): double every vertex of a graph without
four-cycles and replace every edge by a four-cycle. A copy of L would project
to three closed walks of length four in a graph without four-cycles, each of
which forces two of the neighbours of the root, or the root and a private
common neighbour, to be doubles of each other, and this is impossible. So
ex(n, L) ≥ 4 ex(n/2, C4). Note that L contains no K(2,3), although its
constant sqrt(2)/2 is that of K(2,3).

H4 is the power law for the cores in none of the classes found so far.
-/

open SimpleGraph Filter Asymptotics Finset
open scoped Topology Classical

namespace E713Cube

/-- A closed walk of length four in a graph without four-cycles is degenerate. -/
theorem bl_c4 {V : Type*} (G : SimpleGraph V)
    (free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) (x p w q : V)
    (h1 : G.Adj x p) (h2 : G.Adj w p) (h3 : G.Adj x q) (h4 : G.Adj w q) : p = q ∨ x = w := by
  classical
  by_contra hc
  push Not at hc
  have h := E713Fat.biclique G x w hc.2 {p,q} (fun z hz => by
    rw [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨h1,h2⟩
    · exact ⟨h3,h4⟩)
  rw [card_pair hc.1] at h
  exact free h

/-- Three distinct vertices of the doubled graph do not lie over one vertex. -/
theorem bl_pig {N : ℕ} (a b c : Fin N × Fin 2) (h1 : a.1 = b.1) (h2 : a.1 = c.1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have e1 : a.2 ≠ b.2 := fun h => ab (Prod.ext h1 h)
  have e2 : a.2 ≠ c.2 := fun h => ac (Prod.ext h2 h)
  have e3 : b.2 ≠ c.2 := fun h => bc (Prod.ext (h1.symm.trans h2) h)
  have f1 := Fin.val_ne_of_ne e1
  have f2 := Fin.val_ne_of_ne e2
  have f3 := Fin.val_ne_of_ne e3
  have g1 := a.2.isLt
  have g2 := b.2.isLt
  have g3 := c.2.isLt
  omega

theorem bl_active (v : Unit ⊕ (Fin 3 ⊕ Fin 3)) : ¬ (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))).IsIsolated v := by
  apply exists_adj_iff_not_isIsolated.mp
  rcases v with ⟨⟩ | i | j
  · exact ⟨Sum.inr (Sum.inl 0),(SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp,Or.inl ⟨0,rfl,Or.inl rfl⟩⟩⟩
  · exact ⟨Sum.inl (),(SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp,Or.inr ⟨i,rfl,Or.inl rfl⟩⟩⟩
  · obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ j := ⟨j+1,by fin_cases j <;> decide⟩
    exact ⟨Sum.inr (Sum.inl i),(SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp,Or.inl ⟨i,rfl,Or.inr ⟨j,rfl,hi⟩⟩⟩⟩

/-- The doubled graph of a graph without four-cycles has no cube minus a vertex. -/
theorem bl_free {N : ℕ} (G : SimpleGraph (Fin N))
    (free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) : (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))).Free (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)) := by
  rintro ⟨f⟩
  have root (i : Fin 3) : G.Adj (f (Sum.inl ())).1 (f (Sum.inr (Sum.inl i))).1 := by
    have h : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).Adj (f (Sum.inl ())) (f (Sum.inr (Sum.inl i))) :=
      f.toHom.map_adj ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp,Or.inl ⟨i,rfl,Or.inl rfl⟩⟩)
    exact h
  have wit (i j : Fin 3) (hij : i ≠ j) :
      G.Adj (f (Sum.inr (Sum.inr j))).1 (f (Sum.inr (Sum.inl i))).1 := by
    have h : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).Adj (f (Sum.inr (Sum.inr j))) (f (Sum.inr (Sum.inl i))) :=
      f.toHom.map_adj ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨by simp,Or.inl ⟨i,rfl,Or.inr ⟨j,rfl,hij⟩⟩⟩)
    exact h
  have key (i i' j : Fin 3) (h1 : i ≠ j) (h2 : i' ≠ j) :
      (f (Sum.inr (Sum.inl i))).1 = (f (Sum.inr (Sum.inl i'))).1 ∨
        (f (Sum.inl ())).1 = (f (Sum.inr (Sum.inr j))).1 :=
    bl_c4 G free _ _ _ _ (root i) (wit i j h1) (root i') (wit i' j h2)
  have uu (i i' : Fin 3) (h : i ≠ i') : f (Sum.inr (Sum.inl i)) ≠ f (Sum.inr (Sum.inl i')) :=
    fun e => h (by simpa using f.injective e)
  have ww (j j' : Fin 3) (h : j ≠ j') : f (Sum.inr (Sum.inr j)) ≠ f (Sum.inr (Sum.inr j')) :=
    fun e => h (by simpa using f.injective e)
  have xw (j : Fin 3) : f (Sum.inl ()) ≠ f (Sum.inr (Sum.inr j)) :=
    fun e => by simpa using f.injective e
  by_cases h01 : (f (Sum.inr (Sum.inl 0))).1 = (f (Sum.inr (Sum.inl 1))).1
  · by_cases h02 : (f (Sum.inr (Sum.inl 0))).1 = (f (Sum.inr (Sum.inl 2))).1
    · exact bl_pig _ _ _ h01 h02 (uu 0 1 (by decide)) (uu 0 2 (by decide)) (uu 1 2 (by decide))
    · have a1 := (key 0 2 1 (by decide) (by decide)).resolve_left h02
      have a0 := (key 1 2 0 (by decide) (by decide)).resolve_left (fun e => h02 (h01.trans e))
      exact bl_pig _ _ _ a0 a1 (xw 0) (xw 1) (ww 0 1 (by decide))
  · have a2 := (key 0 1 2 (by decide) (by decide)).resolve_left h01
    by_cases h02 : (f (Sum.inr (Sum.inl 0))).1 = (f (Sum.inr (Sum.inl 2))).1
    · have a0 := (key 1 2 0 (by decide) (by decide)).resolve_left
        (fun e => h01 (h02.trans e.symm))
      exact bl_pig _ _ _ a0 a2 (xw 0) (xw 2) (ww 0 2 (by decide))
    · have a1 := (key 0 2 1 (by decide) (by decide)).resolve_left h02
      exact bl_pig _ _ _ a1 a2 (xw 1) (xw 2) (ww 1 2 (by decide))

/-- The doubled graph has four times as many edges. -/
theorem bl_edges {N : ℕ} (G : SimpleGraph (Fin N)) :
    (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).edgeFinset.card = 4 * G.edgeFinset.card := by
  have deg (p : Fin N × Fin 2) : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).degree p = 2 * G.degree p.1 := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    have e : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).neighborFinset p = G.neighborFinset p.1 ×ˢ (univ : Finset (Fin 2)) := by
      ext q
      rw [mem_neighborFinset,mem_product,mem_neighborFinset]
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    rw [e,card_product,card_univ,Fintype.card_fin,mul_comm]
  have h1 := (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ p : Fin N × Fin 2, (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).degree p = 4 * ∑ v, G.degree v := by
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    have e : ∀ i : Fin 2, (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).degree (v,i) = 2 * G.degree v := fun i => deg (v,i)
    rw [Fintype.sum_congr _ _ e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  omega

/-- BLOW: doubling every vertex of a graph without four-cycles gives a graph without the cube minus a vertex. -/
theorem blow (N n : ℕ) (h : 2 * N ≤ n) :
    4 * extremalNumber N (completeBipartiteGraph (Fin 2) (Fin 2)) ≤ extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) := by
  have step : extremalNumber (Fintype.card (Fin N)) (completeBipartiteGraph (Fin 2) (Fin 2)) ≤
      extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) / 4 := by
    rw [extremalNumber_le_iff]
    intro G _ free
    have fit : Fintype.card (Fin N × Fin 2) ≤ n := by
      simp only [Fintype.card_prod,Fintype.card_fin]
      omega
    have pad := E713Amplify.padding (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) bl_active (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)) (bl_free G free) n fit
    have cnt := bl_edges G
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).edgeFinset.card = 4 * G.edgeFinset.card := by
      convert cnt
    have pad' : (G.comap (Prod.fst : Fin N × Fin 2 → Fin N)).edgeFinset.card ≤ extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) := by
      convert pad
    omega
  rw [Fintype.card_fin] at step
  have := Nat.div_mul_le_self (extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j)))) 4
  omega

theorem as_power (x : ℝ) (hx : 0 < x) : x^(3/2:ℝ) = x*Real.sqrt x := by
  rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num,Real.rpow_add hx,Real.rpow_one,← Real.sqrt_eq_rpow]

theorem as_arith (e ε n s r Nr q X : ℝ) (he : 0 < e) (he1 : e ≤ 1/3) (heε : 3*e ≤ ε)
    (hs : 0 ≤ s) (hs2 : s^2 = n) (hr : 0 < r) (hr2 : r^2 = 2) (hN : (1-e)*n/2 ≤ Nr)
    (hq : 0 ≤ q) (hq2 : q^2 = Nr) (hX : 2*(1-e)*(Nr*q) ≤ X) :
    (1-ε)*(r/2)*(n*s) ≤ X := by
  have h1e : 0 < 1-e := by linarith
  have hn : 0 ≤ n := by rw [← hs2]; positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1-e)*s/r := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htr : t*r = (1-e)*s := by rw [ht]; field_simp
  have ht2 : t^2 ≤ q^2 := by
    rw [hq2]
    have a1 : t^2*2 = (1-e)^2*n := by rw [← hr2, ← hs2, ← mul_pow, htr]; ring
    have a2 : (1-e)^2*n ≤ (1-e)*n := by
      have a3 : (1-e)^2 ≤ 1-e := by nlinarith
      exact mul_le_mul_of_nonneg_right a3 hn
    linarith
  have htq : t ≤ q := (pow_le_pow_iff_left₀ ht0 hq (by norm_num : (2:ℕ) ≠ 0)).mp ht2
  have hy0 : 0 ≤ (1-e)*n/2 := by positivity
  have h1 : (1-e)*n/2*t ≤ Nr*q := mul_le_mul hN htq ht0 (hy0.trans hN)
  have h2 : 2*(1-e)*((1-e)*n/2*t) ≤ X := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hX
  have ht' : t*2 = (1-e)*s*r := by rw [← hr2, ← htr]; ring
  have hc : 1-ε ≤ (1-e)^3 := by
    have a4 : 0 ≤ e^2*(3-e) := mul_nonneg (sq_nonneg e) (by linarith)
    nlinarith
  have hZ : 0 ≤ n*s*r/2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hc hZ
  calc (1-ε)*(r/2)*(n*s) = (1-ε)*(n*s*r/2) := by ring
    _ ≤ (1-e)^3*(n*s*r/2) := h3
    _ = (1-e)^2*n/2*((1-e)*s*r) := by ring
    _ = (1-e)^2*n/2*(t*2) := by rw [ht']
    _ = 2*(1-e)*((1-e)*n/2*t) := by ring
    _ ≤ X := h2

/-- ASYM: the lower bound for the cube minus a vertex from the lower bound for the four-cycle. -/
theorem cube_lower
    (hc4 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε)*(1/2)*(n:ℝ)^(3/2:ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε)*(Real.sqrt 2/2)*(n:ℝ)^(3/2:ℝ) ≤
      (extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) : ℝ) := by
  intro ε hε
  obtain ⟨e, he, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1/3 ∧ 3*e ≤ ε := by
    have a1 := min_le_right ε 1
    have a2 := min_le_left ε 1
    have a3 : 0 < min ε 1 := lt_min hε one_pos
    exact ⟨min ε 1/3, by positivity, by linarith, by linarith⟩
  have top : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  filter_upwards [top.eventually (hc4 e he), eventually_ge_atTop 2,
    eventually_ge_atTop ⌈1/e⌉₊] with n hN hn2 hne
  have hb := blow (n/2) n (by omega)
  have hbr : 4*(extremalNumber (n/2) (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) ≤
      (extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) => ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) : ℝ) := by exact_mod_cast hb
  have npos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have Npos : (0:ℝ) < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n/2)
  rw [as_power _ Npos] at hN
  rw [as_power _ npos]
  have hne' : 1/e ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hne)
  have hen : 1 ≤ e*n := by
    rw [div_le_iff₀ he] at hne'
    linarith
  have hfl : (n:ℝ) ≤ 2*((n/2 : ℕ) : ℝ)+1 := by exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
  exact as_arith e ε n (Real.sqrt n) (Real.sqrt 2) ((n/2 : ℕ) : ℝ) (Real.sqrt ((n/2 : ℕ) : ℝ)) _
    he he1 heε (Real.sqrt_nonneg _) (Real.sq_sqrt npos.le) (by positivity)
    (Real.sq_sqrt (by norm_num)) (by linarith) (Real.sqrt_nonneg _) (Real.sq_sqrt Npos.le)
    (by linarith)

end E713Cube

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-- Upper bound for s copies of K(3,3) glued along one edge: the extremal number is at most
(1+o(1)) n^(5/3)/2. -/
def H1 : Prop := ∀ s : ℕ, 1 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (u v : Bool ⊕ (Fin s × Bool × Fin 2)) =>
      (u = Sum.inl false ∧ v = Sum.inl true) ∨
      (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
      (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
      (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k)))) : ℝ) ≤
      (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- Upper bound for the cube minus a vertex: the extremal number is at most
(1+o(1)) (sqrt(2)/2) n^(3/2). -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
      ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) : ℝ) ≤
      (1+ε)*(Real.sqrt 2/2)*(n:ℝ)^(3/2:ℝ)

/-- The classical lower bounds: Brown's for K(3,3), and the one for the four-cycle. -/
def H3 : Prop :=
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*(1/2)*(n:ℝ)^(5/3:ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*(1/2)*(n:ℝ)^(3/2:ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ))

/-- The superlinear power law for the remaining cores. -/
def H4 : Prop := ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → 5 ≤ r → 6 ≤ J.edgeFinset.card →
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    (∀ p : ℕ, p.Prime → p ^ 3 ≤ extremalNumber (2 * p ^ 2) J) →
    ¬ (∃ c : Fin r → Bool, (∀ x y, J.Adj x y → c x ≠ c y) ∧ (∀ v, c v = true → J.degree v ≤ 2) ∧
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ c a = false ∧ c b = false ∧
        J.Adj a u ∧ J.Adj b u ∧ J.Adj a v ∧ J.Adj b v) →
    ¬ (∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ completeBipartiteGraph (Fin 2) (Fin (m+1)) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 2 ⊕ Fin m))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) →
    ¬ (∃ s : ℕ, 1 ≤ s ∧ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 3 ⊕ Fin 2))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) →
    ¬ (∃ s : ℕ, 1 ≤ s ∧ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Bool ⊕ (Fin s × Bool × Fin 2)) =>
        (u = Sum.inl false ∧ v = Sum.inl true) ∨
        (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
        (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
        (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k)))) →
    ¬ (SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
        ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j)) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
        ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∃ α c : ℝ, α ∈ Set.Ioo 1 2 ∧ 0<c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c*(n:ℝ)^α)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro edge cube lower rest r J bip conn deg r5 e6 c4 square primes thin tw bk growth
  by_cases ed : ∃ s : ℕ, 1 ≤ s ∧ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Bool ⊕ (Fin s × Bool × Fin 2)) =>
        (u = Sum.inl false ∧ v = Sum.inl true) ∨
        (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
        (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
        (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k)))
  · obtain ⟨s,s1,inner,outer⟩ := ed
    refine ⟨5/3,1/2,by norm_num,by norm_num,E713Twin.squeeze _ _ _ (by norm_num) ?_ ?_⟩
    · intro ε he
      filter_upwards [edge s s1 ε he] with n hn
      exact le_trans (by exact_mod_cast outer.extremalNumber_le) hn
    · intro ε he
      filter_upwards [lower.1 ε he] with n hn
      exact le_trans hn (by exact_mod_cast inner.extremalNumber_le)
  by_cases cb : SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
        ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j)) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
        ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))
  · obtain ⟨inner,outer⟩ := cb
    have cpos : 0 < Real.sqrt 2/2 := by positivity
    refine ⟨3/2,Real.sqrt 2/2,by norm_num,cpos,E713Twin.squeeze _ _ _ cpos ?_ ?_⟩
    · intro ε he
      filter_upwards [cube ε he] with n hn
      exact le_trans (by exact_mod_cast outer.extremalNumber_le) hn
    · intro ε he
      filter_upwards [E713Cube.cube_lower lower.2 ε he] with n hn
      exact le_trans hn (by exact_mod_cast inner.extremalNumber_le)
  exact rest r J bip conn deg r5 e6 c4 square primes thin tw bk ed cb growth

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
