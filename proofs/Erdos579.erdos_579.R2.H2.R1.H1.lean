import OMAReductions.R_Erdos579_erdos_579_R2_H2_R1

/-! Dense cuts by repeated neighborhood averaging. -/

open Filter SimpleGraph Finset
open scoped Classical

namespace DenseLinks

variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def deg (B : Finset (Fin n)) (a : Fin n) :=
  (B.filter (G.Adj a)).card

noncomputable def edges (A B : Finset (Fin n)) := ∑ a ∈ A, deg G B a

lemma flip (A B : Finset (Fin n)) : edges G A B = edges G B A := by
  unfold edges deg
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by simp [adj_comm (G := G) (v := a)]

lemma bound (A : Finset (Fin n)) : A.card ≤ n := by
  simpa using A.card_le_univ

def step (m : ℕ) := 2 * m ^ 2

lemma restrictSide (A B : Finset (Fin n)) (z : Fin n) {m : ℕ}
    (hn : 2 * m ≤ n) (hd : n ^ 2 ≤ m * edges G A B) :
    ∃ x : Fin n, x ≠ z ∧ n ^ 2 ≤ step m * edges G (A.filter (G.Adj x)) B := by
  let E := edges G A B
  let F := fun x => edges G (A.filter (G.Adj x)) B
  have np : 0 < n := Nat.zero_lt_of_lt z.isLt
  have ep : 0 < E := by
    by_contra! h
    change n ^ 2 ≤ m * E at hd
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
    exact (by positivity : 0 < n ^ 2).not_ge hd
  have cs : E ^ 2 ≤ n * ∑ x ∈ B, F x := by
    have he : ∑ x ∈ B, F x = ∑ a ∈ A, deg G B a ^ 2 := by
      simp only [F, edges, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp_rw [show ∀ x, G.Adj x a ↔ G.Adj a x from fun x => G.adj_comm x a]
      rw [← sum_filter, sum_const, smul_eq_mul, sq]
      rfl
    rw [he]
    apply le_trans _ (Nat.mul_le_mul_right _ (bound A))
    simpa [E, edges] using
      (sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) (deg G B))
  have bn : B.Nonempty := by
    by_contra! h
    simp [h, E, edges, deg] at ep
  have av : ∑ _x ∈ B, E ≤ ∑ x ∈ B, 2 * m * (if x = z then 0 else F x) := by
    let S := ∑ x ∈ B, if x = z then 0 else F x
    have loss : ∑ x ∈ B, F x ≤ S + E := by
      have hz : F z ≤ E := sum_le_sum_of_subset (filter_subset _ _)
      calc
        _ ≤ ∑ x ∈ B, ((if x = z then 0 else F x) + if x = z then E else 0) := by
          apply sum_le_sum
          intro x _
          by_cases h : x = z <;> simp [h, hz]
        _ ≤ S + E := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left (by simp; split <;> simp) _
    have aux : n * E ≤ 2 * m * S := by
      have h' : n * E ≤ m * (S + E) := by
        apply Nat.le_of_mul_le_mul_left _ np
        calc
          _ = n ^ 2 * E := by ring
          _ ≤ m * E ^ 2 := by simpa [sq, mul_assoc] using Nat.mul_le_mul_right E hd
          _ ≤ m * (n * (S + E)) := Nat.mul_le_mul_left _ (cs.trans (Nat.mul_le_mul_left n loss))
          _ = _ := by ring
      nlinarith [Nat.mul_le_mul_right E hn]
    rw [sum_const, smul_eq_mul, ← mul_sum]
    exact (Nat.mul_le_mul_right E (bound B)).trans aux
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le bn av
  have ne : x ≠ z := by
    intro h
    simp [h, ep.ne'] at hx
  rw [if_neg ne] at hx
  exact ⟨x, ne, hd.trans ((Nat.mul_le_mul_left m hx).trans_eq (by unfold step F; ring))⟩

lemma cut {m : ℕ} (hm : 0 < m) (hn : 4 * m ≤ n)
    (hd : n ^ 2 ≤ m * G.edgeFinset.card) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧ n ^ 2 ≤ (8 * m) ^ 2 * edges G A B := by
  let t := n / (4 * m)
  have ht : 4 * m * t ≤ n := Nat.mul_div_le _ _
  have hu : n ≤ 8 * m * t := by
    have h : n < (t + 1) * (4 * m) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 * m)).mp (Nat.lt_succ_self t)
    have h1 : 1 ≤ t := Nat.div_pos hn (by positivity)
    nlinarith
  let H := univ.filter fun a => 2 * t ≤ G.degree a
  have hc : t ≤ H.card := by
    by_contra! h
    have hs : 2 * G.edgeFinset.card ≤ n * (2 * t) + H.card * n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        _ ≤ ∑ a, (2 * t + if 2 * t ≤ G.degree a then n else 0) := by
          apply sum_le_sum
          intro a _
          have ha : G.degree a ≤ n := by
            rw [← G.card_neighborFinset_eq_degree]
            exact bound _
          split <;> omega
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          simp [H]
    have hp : 0 < n := by omega
    nlinarith [Nat.mul_le_mul_left m hs, Nat.mul_le_mul_left n ht,
      Nat.mul_le_mul_left (m * n) h.le]
  obtain ⟨A, ha, he⟩ := exists_subset_card_eq hc
  refine ⟨A, univ \ A, disjoint_sdiff_self_right, ?_⟩
  have he' : t ^ 2 ≤ edges G A (univ \ A) := by
    calc
      _ = ∑ _a ∈ A, t := by simp [he, sq]
      _ ≤ _ := by
        apply sum_le_sum
        intro a h
        have hh := (mem_filter.mp (ha h)).2
        have hi : G.neighborFinset a \ A ⊆ (univ \ A).filter (G.Adj a) := by
          intro b hb
          obtain ⟨hb, hab⟩ := mem_sdiff.mp hb
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hab⟩, (G.mem_neighborFinset a b).mp hb⟩
        have hk := (card_le_card_sdiff_add_card (s := G.neighborFinset a) (t := A)).trans
          (Nat.add_le_add_right (card_le_card hi) _)
        rw [G.card_neighborFinset_eq_degree, he] at hk
        unfold deg
        omega
  exact (Nat.pow_le_pow_left hu 2).trans (by rw [mul_pow]; gcongr)

lemma pairSide (A B : Finset (Fin n)) (z : Fin n) {m : ℕ}
    (hn : 2 * m ≤ n) (hn' : 2 * step m ≤ n) (hd : n ^ 2 ≤ m * edges G A B) :
    ∃ C ⊆ A, (∃ x y : Fin n, x ≠ y ∧ ↑C ⊆ G.commonNeighbors x y) ∧
      n ^ 2 ≤ step (step m) * edges G C B := by
  obtain ⟨x, _, hx⟩ := restrictSide G A B z hn hd
  obtain ⟨y, hy, he⟩ := restrictSide G _ B x hn' hx
  refine ⟨_, (filter_subset _ _).trans (filter_subset _ A), ⟨y, x, hy, ?_⟩, he⟩
  intro a ha
  obtain ⟨ha, hy'⟩ := mem_filter.mp ha
  exact G.mem_commonNeighbors.mpr ⟨hy', (mem_filter.mp ha).2⟩

end DenseLinks

open DenseLinks

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2_H2_R1.H1 := by
  intro m hm
  let k := (8 * m) ^ 2
  let l := step (step k)
  refine ⟨step (step l), by simp only [l, k, step]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * m), eventually_ge_atTop (2 * k),
    eventually_ge_atTop (2 * step k), eventually_ge_atTop (2 * l),
    eventually_ge_atTop (2 * step l)] with n hn h₁ h₂ h₃ h₄
  intro G hd
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, hab, he⟩ := cut G hm hn hd
  obtain ⟨C, hc, pc, ec⟩ := pairSide G A B z h₁ h₂ he
  rw [DenseLinks.flip] at ec
  obtain ⟨D, hd', pd, ed⟩ := pairSide G B C z h₃ h₄ ec
  refine ⟨C, D, hab.mono hc hd', pc, pd, ?_⟩
  rw [DenseLinks.flip] at ed
  simpa only [edges, deg, card_filter, sum_product] using ed
