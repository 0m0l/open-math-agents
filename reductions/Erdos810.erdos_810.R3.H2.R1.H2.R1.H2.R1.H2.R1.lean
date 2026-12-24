import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1

-- Credit: @surjray
/-
# Erdős 810 via signed tests on bipartite templates

The two shores are embedded in N vertices, padding with isolated vertices
when constructing witnesses. A template has n = b*m rows and n columns.
The response is a safe matching, scored on a chosen subset and on crossed
matrix entries. The upper bound D on the squared operator norm is tested
on integer vectors. All denominators are cleared.

The zero matrix yields a hitting condition in the same host simultaneously
against all small deletions. Reuse the earlier finite packing and hereditary
projection reductions. This proves the sufficient direction. The new
existence question H2 is left open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph Filter

/-- A dense support meeting each requested mask in a 1/n fraction by some
admissible set survives all small deletion challenges, up to taking subsets. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (N n K : ℕ) (T : Finset V)
      (P : Finset V → Prop),
    0 < N → n ≤ N → N ^ 2 ≤ K * T.card →
    (∀ E : Finset V, E ⊆ T → ∃ S, P S ∧ E.card ≤ n * (S ∩ E).card) →
    ∀ U : Finset V, 2 * K * U.card ≤ N ^ 2 →
      ∃ S Q : Finset V, P S ∧ Q ⊆ S ∧ Disjoint Q U ∧ N ≤ 2 * K * Q.card

/-- At each sufficiently large pair of factors, choose the template before
all challenges. The weight a is charged on E. The signed sum runs over
ordered pairs in the matching, including the diagonal. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ N b m : ℕ, k ≤ b → k ≤ m → 2 * (b * m) ≤ N → N ≤ 4 * (b * m) →
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
      (l r : Fin (b * m) → Fin N)
      (x y : Sym2 (Fin N) → Fin (b * m)),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      (∀ e ∈ T, e = s(l (x e), r (y e))) ∧
      (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet ∧ N ^ 2 ≤ K * T.card ∧
      ∀ E : Finset (Sym2 (Fin N)), E ⊆ T →
        ∀ (a D : ℕ) (X : Fin (b * m) → Fin (b * m) → ℤ),
        (∀ v : Fin (b * m) → ℤ,
          (∑ j, (∑ i, v i * X i j) ^ 2) ≤ (D : ℤ) * ∑ i, (v i) ^ 2) →
        ∃ P : Finset (Sym2 (Fin N)), P ⊆ T ∧
          (∀ i j w, s(i,j) ∈ P → s(i,w) ∈ P → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ P → s(u,v) ∉ P) ∧
          (a : ℤ) * E.card ≤
            ((b * m : ℕ) : ℤ) * a * (P ∩ E).card +
            ((b * m : ℕ) : ℤ) * (∑ e ∈ P, ∑ f ∈ P, X (x e) (y f) * X (x f) (y e)) +
            (m : ℤ) * (∑ i, ∑ j, (X i j) ^ 2) +
            (b : ℤ) * ((b * m : ℕ) : ℤ) * D

theorem hit : H1 := by
  intro V _ N n K T P hN hn hd h U hU
  obtain ⟨S, hs, hg⟩ := h (T \ U) sdiff_subset
  let Q := S ∩ (T \ U)
  refine ⟨S, Q, hs, inter_subset_left, ?_, ?_⟩
  · exact disjoint_left.mpr fun _ he hu => (mem_sdiff.mp (mem_inter.mp he).2).2 hu
  have hT : T.card ≤ N * Q.card + U.card :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_right (hg.trans (Nat.mul_le_mul_right Q.card hn)) _)
  have hsum := hd.trans (Nat.mul_le_mul_left K hT)
  rw [mul_add] at hsum
  rw [mul_assoc] at hU
  have hsq : N ^ 2 ≤ 2 * (K * (N * Q.card)) := by omega
  apply Nat.le_of_mul_le_mul_left _ hN
  exact (show N * N = N ^ 2 by ring).le.trans
    (hsq.trans_eq (by ring))

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro h ⟨K, k, hK, hk, ev⟩
  apply OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1.necessary
  apply OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1.necessary
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k * k), eventually_gt_atTop 0] with N hNk hN
  let m := N / (2 * k)
  have hpos : 0 < 2 * k := by positivity
  have hm : k ≤ m := (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm k]; exact hNk)
  have hu : N < 2 * k * m + 2 * k := by
    have hdv := Nat.mod_add_div N (2 * k)
    have hmod := Nat.mod_lt N hpos
    unfold m
    omega
  have hl : 2 * k * m ≤ N := Nat.mul_div_le N (2 * k)
  have hh : 2 * k ≤ 2 * k * m := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2 * k) (show 1 ≤ m by omega)
  rw [mul_assoc] at hl hh hu
  obtain ⟨G, T, l, r, x, y, _, _, _, _, ht, hd, tests⟩ :=
    ev N k m le_rfl hm hl (by omega)
  let P := fun S : Finset (Sym2 (Fin N)) =>
    S ⊆ T ∧ (∀ i j w, s(i,j) ∈ S → s(i,w) ∈ S → j = w) ∧
    (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ S → s(u,v) ∉ S)
  have responses : ∀ E : Finset (Sym2 (Fin N)), E ⊆ T → ∃ S, P S ∧ E.card ≤ k * m * (S ∩ E).card := by
    intro E hE
    obtain ⟨S, hs, hi, hsaf, hsize⟩ :=
      tests E hE 1 0 (fun _ _ => 0) (by intro v; simp)
    refine ⟨S, ⟨hs, hi, hsaf⟩, ?_⟩
    simp at hsize
    exact_mod_cast hsize
  refine ⟨G, ?_⟩
  intro U hU
  obtain ⟨S, Q, hs, sub, hdis, hsize⟩ :=
    h _ N (k * m) K T P hN (by omega) hd responses U (by omega)
  refine ⟨Q, ⟨fun _ he => ht (hs.1 (sub he)), ?_, ?_⟩, hdis, hsize⟩
  · exact fun i j w he hf => hs.2.1 i j w (sub he) (sub hf)
  · exact fun i j u v hc he hf => hs.2.2 i j u v hc (sub he) (sub hf)

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1
