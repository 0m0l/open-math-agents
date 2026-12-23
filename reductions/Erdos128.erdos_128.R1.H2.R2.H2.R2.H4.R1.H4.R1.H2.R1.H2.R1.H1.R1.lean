import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1

/-!
Recolor two nonsmallest classes together with one vertex of the minimum
class. A two-coloring would reduce the minimum class by one vertex.
Split on whether such an induced subgraph contains a five-cycle.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

private lemma recolor_pair {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (i j k : Fin 4) (x : V)
    (hx : c x = i) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hmin : ∀ (a : G.Coloring (Fin 4)) l, (c.colorClass i).ncard ≤ (a.colorClass l).ncard) :
    ¬ (G.induce {y | y = x ∨ c y = j ∨ c y = k}).Colorable 2 := by
  classical
  let S : Set V := {y | y = x ∨ c y = j ∨ c y = k}
  change ¬ (G.induce S).Colorable 2
  rintro ⟨a⟩
  let r : Fin 2 → Fin 4 := fun b => if b = 0 then j else k
  have hr (b : Fin 2) : r b = j ∨ r b = k := by
    fin_cases b <;> simp [r]
  have hri (b : Fin 2) : r b ≠ i := by
    rcases hr b with he | he
    · simpa [he] using hji
    · simpa [he] using hki
  have hrinj : Function.Injective r := by
    intro b d
    fin_cases b <;> fin_cases d <;> simp [r, hjk, hjk.symm]
  let f (y : V) := if hy : y ∈ S then r (a ⟨y, hy⟩) else c y
  let b : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f (by
    intro y z hyz
    have outside (v : V) (hv : v ∉ S) : c v ≠ j ∧ c v ≠ k :=
      ⟨fun he => hv (Or.inr (Or.inl he)), fun he => hv (Or.inr (Or.inr he))⟩
    by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
    · simpa only [f, dif_pos hy, dif_pos hz] using
        (fun he => a.valid (show (G.induce S).Adj ⟨y, hy⟩ ⟨z, hz⟩ from hyz) (hrinj he))
    · rw [show f y = r (a ⟨y, hy⟩) from dif_pos hy, show f z = c z from dif_neg hz]
      rcases hr (a ⟨y, hy⟩) with he | he
      · exact he ▸ (outside z hz).1.symm
      · exact he ▸ (outside z hz).2.symm
    · rw [show f y = c y from dif_neg hy, show f z = r (a ⟨z, hz⟩) from dif_pos hz]
      rcases hr (a ⟨z, hz⟩) with he | he
      · exact he ▸ (outside y hy).1
      · exact he ▸ (outside y hy).2
    · simpa only [f, dif_neg hy, dif_neg hz] using c.valid hyz)
  have heq : b.colorClass i = c.colorClass i \ {x} := by
    ext y
    change f y = i ↔ c y = i ∧ y ≠ x
    by_cases hy : y ∈ S
    · rw [show f y = r (a ⟨y, hy⟩) from dif_pos hy]
      refine iff_of_false (hri _) ?_
      rintro ⟨hyi, hne⟩
      rcases hy with he | he | he
      · exact hne he
      · exact hji (he.symm.trans hyi)
      · exact hki (he.symm.trans hyi)
    · have hne : y ≠ x := fun he => hy (Or.inl he)
      simp [f, hy, hne]
  have hlt : (b.colorClass i).ncard < (c.colorClass i).ncard := by
    rw [heq]
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hx)
  exact (not_lt_of_ge (hmin b i)) hlt

private lemma odd_cycle_of_not_two_colorable {W : Type} (G : SimpleGraph W)
    (hTF : G.CliqueFree 3) (h : ¬ G.Colorable 2) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length ∧ 5 ≤ w.length ∧
      (∀ {b} (p : G.Walk b b), Odd p.length → w.length ≤ p.length) := by
  classical
  have hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨a, w, hw⟩ := h
    exact ⟨w.length, a, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  have hwne3 : w.length ≠ 3 := by
    intro h3
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hwCycle, h3⟩
    exact hTF s hs
  refine ⟨a, w, hwCycle, hwOdd, ?_, hmin⟩
  obtain ⟨k, hk⟩ := hwOdd
  omega

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun j => (c.colorClass j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    G.Adj s t → 2*(d s+d t) < n →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    8*C i ≤ n →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
    (∃ x j k, c x = i ∧ j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      let K := G.induce {y | y = x ∨ c y = j ∨ c y = k}
      ∃ a, ∃ w : K.Walk a a, w.IsCycle ∧ w.length = 5) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v s t : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let C := fun j => (c.colorClass j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E R < 11*n^2 → ¬(G.induce R).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    G.Adj s t → 2*(d s+d t) < n →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    8*C i ≤ n →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n/2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
    (∀ x j k, c x = i → j ≠ i → k ≠ i → j ≠ k →
      let K := G.induce {y | y = x ∨ c y = j ∨ c y = k}
      ∃ a, ∃ w : K.Walk a a, w.IsCycle ∧ Odd w.length ∧ 7 ≤ w.length ∧
        (∀ {b} (p : K.Walk b b), Odd p.length → w.length ≤ p.length)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 V _ G _ u v s t c i
  dsimp only
  intro hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
    huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw
  by_cases hshort : ∃ x j k, c x = i ∧ j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      let K := G.induce {y | y = x ∨ c y = j ∨ c y = k}
      ∃ a, ∃ w : K.Walk a a, w.IsCycle ∧ w.length = 5
  · exact h1 V G u v s t c i hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw hshort
  · have hlong (x : V) (j k : Fin 4) (hx : c x = i) (hj : j ≠ i) (hk : k ≠ i)
        (hjk : j ≠ k) :
        let K := G.induce {y | y = x ∨ c y = j ∨ c y = k}
        ∃ a, ∃ w : K.Walk a a, w.IsCycle ∧ Odd w.length ∧ 7 ≤ w.length ∧
          (∀ {b} (p : K.Walk b b), Odd p.length → w.length ≤ p.length) := by
      dsimp only
      have hb := recolor_pair c i j k x hx hj hk hjk hmin
      obtain ⟨a, w, hwc, hwo, hw5, hwmin⟩ :=
        odd_cycle_of_not_two_colorable _ ((G.cliqueFree_induce_iff _ 3).mpr hTF.cliqueFreeOn) hb
      refine ⟨a, w, hwc, hwo, ?_, hwmin⟩
      have hne : w.length ≠ 5 := fun he => hshort ⟨x, j, k, hx, hj, hk, hjk, a, w, hwc, he⟩
      obtain ⟨l, hl⟩ := hwo
      omega
    exact h2 V G u v s t c i hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlightR htri hcycle hmin hsat hs hset hw hlong

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
