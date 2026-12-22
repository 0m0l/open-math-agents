import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

section
open Finset Filter SimpleGraph
open scoped Classical

private abbrev L0 {V : Type} (G : SimpleGraph V) := Σ d : G.Dart, ↥(G.commonNeighbors d.fst d.snd)

private def L1 {V : Type} (G : SimpleGraph V) : L0 G ≃ L0 G where
  toFun p := ⟨⟨(p.1.snd, p.2.val), p.2.property.2⟩, ⟨p.1.fst, p.1.adj.symm, p.2.property.1.symm⟩⟩
  invFun p := ⟨⟨(p.2.val, p.1.fst), p.2.property.1.symm⟩, ⟨p.1.snd, p.2.property.2.symm, p.1.adj⟩⟩
  left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev cm (u v : V) : ℝ := Fintype.card (G.commonNeighbors u v)

private lemma cmI (u v : V) : Fintype.card (G.commonNeighbors u v) = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  rw [← Set.toFinset_card]; congr 1; ext x; simp [G.mem_commonNeighbors]

private lemma L2 (f : V → ℝ) : (∑ d : G.Dart, f d.fst) = ∑ v : V, (G.degree v : ℝ) * f v := by
  let e : (Σ v : V, ↥(G.neighborSet v)) ≃ G.Dart := ⟨fun p => ⟨(p.1, p.2.val), p.2.property⟩, fun d => ⟨d.fst, d.snd, d.adj⟩, by rintro ⟨v, w, _⟩; rfl, by rintro ⟨⟨u, v⟩, _⟩; rfl⟩
  calc _ = ∑ p : Σ v : V, ↥(G.neighborSet v), f p.1 := (e.sum_comp fun d => f d.fst).symm
    _ = _ := by simp [Fintype.sum_sigma, nsmul_eq_mul, G.card_neighborSet_eq_degree]

private lemma L3 (f : V → ℝ) : (∑ d : G.Dart, f d.snd) = ∑ v : V, (G.degree v : ℝ) * f v :=
  ((Equiv.mk Dart.symm Dart.symm Dart.symm_symm Dart.symm_symm).sum_comp fun d => f d.fst).trans (L2 G f)

private lemma L4 (f : G.Dart → ℝ) : (∑ p : L0 G, f p.1) = ∑ d : G.Dart, cm G d.fst d.snd * f d := by
  rw [Fintype.sum_sigma]; simp only [sum_const, card_univ, nsmul_eq_mul, cm]

private lemma L5 (u v : V) : (G.degree u : ℝ) + G.degree v - Fintype.card V ≤ cm G u v := by
  have hcard := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hle := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, ← cmI] at hcard
  exact sub_le_iff_le_add.2 (by exact_mod_cast (show G.degree u + G.degree v ≤ Fintype.card (G.commonNeighbors u v) + Fintype.card V by omega))

private lemma L6 (u v w : V) : (G.degree u : ℝ) + G.degree v + G.degree w ≤ Fintype.card V + (cm G u v + cm G v w + cm G w u) := by
  have hxy := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have h0 := card_union_add_card_inter (G.neighborFinset u ∪ G.neighborFinset v) (G.neighborFinset w)
  have hN := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v ∪ G.neighborFinset w)
  have hle := (card_le_card (show (G.neighborFinset u ∪ G.neighborFinset v) ∩ G.neighborFinset w ⊆ G.neighborFinset v ∩ G.neighborFinset w ∪ G.neighborFinset w ∩ G.neighborFinset u by intro a; simp only [mem_inter, mem_union]; tauto)).trans (card_union_le _ _)
  simp only [card_neighborFinset_eq_degree, ← cmI] at hxy h0 hle
  exact_mod_cast (show G.degree u + G.degree v + G.degree w ≤ Fintype.card V + (Fintype.card (G.commonNeighbors u v) + Fintype.card (G.commonNeighbors v w) + Fintype.card (G.commonNeighbors w u)) by omega)

private lemma elb (hn : 0 < Fintype.card V) (hd : (Fintype.card V : ℝ) ^ 2 / 4 < #G.edgeFinset) : ∃ d : G.Dart, (Fintype.card V : ℝ) < 6 * cm G d.fst d.snd := by
  let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset; let deg (v : V) : ℝ := G.degree v
  let t (d : G.Dart) : ℝ := cm G d.fst d.snd; let q (d : G.Dart) : ℝ := deg d.fst + deg d.snd - n
  let I : ℝ := ∑ d : G.Dart, q d; let J : ℝ := ∑ d : G.Dart, t d; let K : ℝ := ∑ d : G.Dart, t d ^ 2; let L : ℝ := ∑ d : G.Dart, t d * q d
  have hnR : 0 < n := Nat.cast_pos.2 hn; have hm : 0 < m := (by positivity : 0 ≤ n ^ 2 / 4).trans_lt hd
  have h1 : (∑ v : V, deg v) = 2 * m := by change (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ); exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcard : (Fintype.card G.Dart : ℝ) = 2 * m := by change (Fintype.card G.Dart : ℝ) = 2 * (#G.edgeFinset : ℝ); exact_mod_cast G.dart_card_eq_twice_card_edges
  have h2 : (∑ v : V, deg v) ^ 2 ≤ n * ∑ v : V, deg v ^ 2 := by simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := deg))
  have h3 : m * n < ∑ v : V, deg v ^ 2 := by rw [h1] at h2; nlinarith only [h2, hnR, mul_pos hm (sub_pos.2 hd)]
  have hI : 0 < I := by linarith only [show I = 2 * (∑ v : V, deg v ^ 2) - 2 * m * n by simp only [I, q, sum_sub_distrib, sum_add_distrib, L2 G deg, L3 G deg, sum_const, card_univ, nsmul_eq_mul, hcard, pow_two, deg]; ring, h3]
  have hp d : q d ≤ t d := L5 G d.fst d.snd; have hJ : 0 < J := hI.trans_le (sum_le_sum fun d _ => hp d)
  obtain ⟨d₀, _, hd₀⟩ := exists_max_image univ t (card_pos.1 (by rw [card_univ]; exact Nat.cast_pos.1 (by linarith : (0 : ℝ) < Fintype.card G.Dart)))
  let b := t d₀; have h5 d : t d ≤ b := hd₀ d (mem_univ d); have h6 d : 0 ≤ t d := by dsimp [t]; positivity
  have hb : 0 < b := not_le.1 fun h => hJ.not_ge (sum_nonpos fun d _ => (h5 d).trans h)
  let P : ℝ := ∑ p : L0 G, deg p.1.fst
  have h7 : (Fintype.card (L0 G) : ℝ) = J := by unfold J L0; rw [Fintype.card_sigma, Nat.cast_sum]
  have hd2 : (∑ p : L0 G, deg p.1.snd) = P := (L1 G).sum_comp fun p => deg p.1.fst
  have hd3 : (∑ p : L0 G, deg p.2.val) = P := ((L1 G).sum_comp fun p => deg p.1.snd).trans hd2
  have hp1 : (∑ p : L0 G, cm G p.1.fst p.1.snd) = K := by change (∑ p : L0 G, t p.1) = ∑ d : G.Dart, t d ^ 2; simp only [pow_two]; exact L4 G t
  have hp2 : (∑ p : L0 G, cm G p.1.snd p.2.val) = K := ((L1 G).sum_comp fun p => cm G p.1.fst p.1.snd).trans hp1
  have hp3 : (∑ p : L0 G, cm G p.2.val p.1.fst) = K := ((L1 G).sum_comp fun p => cm G p.1.snd p.2.val).trans hp2
  have h8 : P + P + P ≤ J * n + (K + K + K) := by
    simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hd2, hd3, hp1, hp2, hp3, h7, P, deg, n] using sum_le_sum (s := (univ : Finset (L0 G))) fun p _ => L6 G p.1.fst p.1.snd p.2.val
  have hL : P + P - J * n = L := by simpa only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hd2, h7, P, q, deg, n] using L4 G q
  have h9 : b * I - L ≤ b * J - K := by
    simpa only [sub_mul, sum_sub_distrib, ← mul_sum, ← pow_two, I, J, K, L] using sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hp d) (sub_nonneg.2 (h5 d))
  have hK : K ≤ b * J := by rw [show b * J = ∑ d : G.Dart, b * t d from mul_sum ..]; exact sum_le_sum fun d _ => by nlinarith [h5 d, h6 d]
  have hf : 3 * b * I ≤ (6 * b - n) * J := by nlinarith only [h9, h8, hL, hK]
  exact ⟨d₀, not_le.1 fun (h : 6 * b ≤ n) => by linarith [mul_nonneg (sub_nonneg.2 h) hJ.le, mul_pos hb hI]⟩

theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.lower_bound := fun ε hε => by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn G hdensity
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hdensity
  obtain ⟨d, hd⟩ := elb G (by simpa only [Fintype.card_fin] using Nat.lt_of_succ_le hn) (by simpa using hdensity)
  let Y := G.neighborFinset d.fst ∩ G.neighborFinset d.snd
  have hY : (#Y : ℝ) = cm G d.fst d.snd := by rw [cm, cmI]; convert rfl
  have hl : (n : ℝ) < 6 * #Y := by rw [hY]; simpa only [Fintype.card_fin] using hd
  obtain ⟨w, hw⟩ := card_pos.1 (Nat.cast_pos.1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : (0 : ℝ) < #Y))
  have h10 {v : Fin n} (hv : v ∈ Y) : G.Adj d.fst v ∧ G.Adj d.snd v := by simpa [Y] using hv
  exact ⟨{d.fst, d.snd, w}, is3Clique_triple_iff.2 ⟨d.adj, (h10 hw).1, (h10 hw).2⟩, Y,
    fun y hy => ⟨d.fst, by simp, d.snd, by simp, d.fst_ne_snd, (h10 hy).1.symm, (h10 hy).2.symm⟩,
    by linarith [mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

end
