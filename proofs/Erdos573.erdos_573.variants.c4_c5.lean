import FormalConjectures.ErdosProblems.«573»

/- Erdős–Simonovits upper bound ex(n; C4, C5) ≤ (n/2)^(3/2) + 6n.

For each edge uv, let A(u,v) be the neighbors of v other than u and non-adjacent to u,
and let S(u,v) = ⋃_{w ∈ A(u,v)} (N(w) \ {v}). C4-freeness makes these sets pairwise disjoint,
so ∑_{w ∈ A(u,v)} d(w) = #S(u,v) + #A(u,v) ≤ #S(u,v) + d(v). C5-freeness makes S(u,v) and
S(v,u) disjoint, so #S(u,v) + #S(v,u) ≤ n. Splitting N(v) into A(u,v), {u}, and N(u)∩N(v)
and summing over all oriented edges yields W = ∑_{u~v} d(u)d(v) ≤ mn + 6n² via
∑ d² ≤ 2n² and ∑_{u~v} ∑_{w ∈ N(u)∩N(v)} d(w) ≤ ∑ d².
Harmonic-mean double Cauchy–Schwarz gives (2m)⁴ ≤ n²(2m)W, whence m ≤ (n/2)^(3/2) + 6n. -/

open Finset SimpleGraph

namespace Q

theorem c4 {n : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ G :=
  ⟨⟨⟨![a, b, c, d], fun {i j} h => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | simp_all [adj_comm]⟩,
    fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp_all [hab.ne, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, ne_comm]⟩⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem nb_comm {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ u, ∑ v ∈ G.neighborFinset u, f u v) = ∑ v, ∑ u ∈ G.neighborFinset v, f u v :=
  sum_comm' fun _ _ => by simp [adj_comm]

theorem upper (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G) :
    (∑ u, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v) ≤
      #G.edgeFinset * n + 6 * n ^ 2 := by
  let N v := G.neighborFinset v
  let d v := G.degree v
  let C u v := (N v).filter (G.Adj u)
  let P v := ∑ w ∈ N v, d w
  have hC {u v} (huv : u ≠ v) : #(C u v) ≤ 1 :=
    card_le_one.2 fun _ ha _ hb => by
      simp only [C, N, mem_filter, mem_neighborFinset] at ha hb
      by_contra h
      exact h4 (c4 ha.2 ha.1.symm hb.1 hb.2.symm huv h)
  have : ∑ u, d u ^ 2 ≤ 2 * n ^ 2 := by
    calc ∑ u, d u ^ 2 = ∑ u, ∑ _ ∈ N u, d u := by simp [d, N, sq]
      _ = ∑ v, ∑ u ∈ N v, ∑ _ ∈ N u, 1 := by rw [nb_comm]; simp [d, N]
      _ = ∑ v, ∑ w, #(C w v) := sum_congr rfl fun v _ => by
        simp only [card_eq_sum_ones]
        exact sum_comm' fun _ _ => by simp [C, N, adj_comm]
      _ ≤ ∑ v, ∑ w, (1 + if w = v then n else 0) :=
        sum_le_sum fun v _ => sum_le_sum fun w _ => by
          by_cases h : w = v
          · subst h; exact (card_le_univ _).trans (by simp)
          · simpa [h] using hC h
      _ = _ := by simp [sum_add_distrib, two_mul]; ring
  have : (∑ u, ∑ v ∈ N u, ∑ w ∈ C u v, d w) ≤ ∑ w, d w ^ 2 := by
    calc _ = ∑ u, ∑ w ∈ N u, ∑ v ∈ C u w, d w :=
          sum_congr rfl fun u _ => sum_comm' fun _ _ => by
            simp [C, N, adj_comm, and_left_comm, and_comm]
      _ = ∑ w, ∑ u ∈ N w, ∑ v ∈ C u w, d w := nb_comm G _
      _ ≤ ∑ w, ∑ _ ∈ N w, d w :=
          sum_le_sum fun w _ => sum_le_sum fun u hu => by
            simpa using Nat.mul_le_mul_right (d w)
              (hC ((G.mem_neighborFinset _ _).1 hu).ne.symm)
      _ = _ := by simp [d, N, sq]
  let A a b := ((N b).erase a).filter fun w => ¬ G.Adj a w
  let S a b := (A a b).biUnion fun w => (N w).erase b
  have hle a b (hab : G.Adj a b) :
      P b ≤ #(S a b) + d a + d b + ∑ w ∈ C a b, d w := by
    have hS : ∑ w ∈ A a b, d w ≤ #(S a b) + d b := by
      rw [card_biUnion fun w₁ h1 w₂ h2 hne => disjoint_left.2 fun x hx1 hx2 => by
        simp only [A, N, mem_coe, mem_filter, mem_erase, mem_neighborFinset] at h1 h2 hx1 hx2
        exact h4 (c4 h1.1.2 hx1.2 hx2.2.symm h2.1.2.symm (Ne.symm hx1.1) hne)]
      calc ∑ w ∈ A a b, d w = ∑ w ∈ A a b, (#((N w).erase b) + 1) :=
            sum_congr rfl fun w hw =>
              (card_erase_add_one (by simp [A, N] at hw ⊢; exact hw.1.2.symm)).symm
        _ ≤ _ := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
            exact Nat.add_le_add_left ((card_le_card (filter_subset ..)).trans card_erase_le) _
    change ∑ w ∈ N b, d w ≤ _
    rw [← sum_erase_add _ _ ((G.mem_neighborFinset b a).2 hab.symm),
      ← sum_filter_add_sum_filter_not ((N b).erase a) (G.Adj a)]
    exact (Nat.add_le_add_right (Nat.add_le_add
      (sum_le_sum_of_subset (show _ ⊆ C a b from fun w hw => by
        simp [C, N] at hw ⊢; exact ⟨hw.1.2, hw.2⟩))
      (by convert hS)) _).trans_eq (by ring)
  have hpair u v (huv : G.Adj u v) :
      P v + P u ≤ n + 2 * (d u + d v) + 2 * ∑ w ∈ C u v, d w := by
    have hdisj : Disjoint (S u v) (S v u) := disjoint_left.2 fun x h1 h2 => by
      simp only [S, A, N, mem_biUnion, mem_filter, mem_erase, mem_neighborFinset] at h1 h2
      obtain ⟨w₁, ⟨⟨hw1u, hvw1⟩, hno1⟩, hxv, hw1x⟩ := h1
      obtain ⟨w₂, ⟨⟨hw2v, huw2⟩, _⟩, hxu, hw2x⟩ := h2
      exact h5 ⟨⟨⟨![u, v, w₁, x, w₂], fun {i j} h => by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd h (by decide) | simp_all [adj_comm]⟩,
        fun i j => by
          have : w₁ ≠ w₂ := fun h => hno1 (h ▸ huw2)
          fin_cases i <;> fin_cases j <;>
            simp_all [huv.ne, hvw1.ne, hw1x.ne, hw1x.ne.symm, hw2x.ne, hw2x.ne.symm,
              huw2.ne, ne_comm]⟩⟩
    have : #(S u v) + #(S v u) ≤ n := by
      simpa [card_union_of_disjoint hdisj] using card_le_univ (S u v ∪ S v u)
    have := hle u v huv
    have h2 := hle v u huv.symm
    rw [show C v u = C u v by ext; simp [C, N, and_comm]] at h2
    omega
  have : ∑ u, ∑ _ ∈ N u, P u = ∑ u, ∑ v ∈ N u, d u * d v := by simp [P, d, N, mul_sum]
  have := nb_comm G fun _ v => P v
  have : ∑ u, ∑ _ ∈ N u, d u = ∑ u, d u ^ 2 := by simp [d, N, sq]
  have := nb_comm G fun _ v => d v
  have : ∑ u, ∑ _ ∈ N u, n = 2 * #G.edgeFinset * n := by
    simp only [N, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, ← sum_mul,
      sum_degrees_eq_twice_card_edges]
  have := sum_le_sum (s := univ) fun u _ => sum_le_sum fun v hv =>
    hpair u v ((G.mem_neighborFinset u v).1 hv)
  simp only [sum_add_distrib, ← mul_sum] at this
  linarith

theorem lower :
    (2 * (#G.edgeFinset : ℝ)) ^ 4 ≤ (n : ℝ) ^ 2 * (2 * #G.edgeFinset) *
      ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * G.degree v := by
  let N v := G.neighborFinset v
  let d v := (G.degree v : ℝ)
  let z u v := d u * d v / (d u + d v)
  let E := (2 * #G.edgeFinset : ℝ)
  let W := ∑ u, ∑ v ∈ N u, d u * d v
  let R := ∑ u, ∑ _ ∈ N u, (d u)⁻¹
  let Z := ∑ u, ∑ v ∈ N u, z u v
  have hp (x : Σ _ : Fin n, Fin n) (hx : x ∈ univ.sigma N) :
      1 ^ 2 ≤ ((d x.1)⁻¹ + (d x.2)⁻¹) * z x.1 x.2 ∧ z x.1 x.2 ^ 2 ≤ 1 * (d x.1 * d x.2 / 4) := by
    have h : G.Adj x.1 x.2 := by simpa [N] using hx
    have h1 : 0 < d x.1 := Nat.cast_pos.2 h.degree_pos_left
    have h2 : 0 < d x.2 := Nat.cast_pos.2 h.degree_pos_right
    constructor <;> dsimp [z] <;> field_simp <;> nlinarith [mul_pos h1 h2, sq_nonneg (d x.1 - d x.2)]
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) fun x hx => (hp x hx).1
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity) fun x hx => (hp x hx).2
  simp only [sum_sigma, sum_add_distrib, ← sum_div] at h1 h2
  have : R ≤ n :=
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => by simp [d, N, mul_inv_le_one]).trans_eq
      (by simp)
  have hN : ∑ u, ∑ _ ∈ N u, (1 : ℝ) = E := by
    simp [N, E]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hN] at h1 h2
  rw [nb_comm G fun _ v => (d v)⁻¹] at h1
  calc E ^ 4 = (E ^ 2) ^ 2 := by ring
    _ ≤ ((R + R) * Z) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (2 * R) ^ 2 * Z ^ 2 := by ring
    _ ≤ (2 * n) ^ 2 * (E * (W / 4)) := by gcongr
    _ = n ^ 2 * E * W := by ring

end Q

theorem OMA.solution : type_of% @Erdos573.erdos_573.variants.c4_c5 := by
  classical
  refine ⟨6, Filter.eventually_atTop.2 ⟨1, fun n hn =>
    (Nat.le_floor_iff (by positivity)).1 (Finset.sup_le fun G hG => Nat.le_floor ?_)⟩⟩
  have hfree := (mem_filter.1 hG).2
  have hhi := (Nat.cast_le (α := ℝ)).2 (Q.upper G (hfree 4 (by simp)) (hfree 5 (by simp)))
  push_cast at hhi
  have hlo := Q.lower G
  set m := (#G.edgeFinset : ℝ)
  let M := ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
  have hM : M ^ 2 = (n : ℝ) ^ 3 / 8 := by
    dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num; ring
  have : 0 ≤ M := by positivity
  have : (0 : ℝ) < n := by positivity
  by_contra! h
  have hm : 0 < m := by linarith
  have : 8 * m ^ 3 ≤ (m + 6 * n) * (8 * M ^ 2) := by
    rw [hM]; nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * m * n ^ 2)]
  nlinarith [mul_pos (sub_pos.2 h) (by rw [hM]; positivity : 0 < M ^ 2),
    mul_nonneg (by linarith : 0 ≤ m - M) (by nlinarith : 0 ≤ m * (m + M) - M ^ 2)]