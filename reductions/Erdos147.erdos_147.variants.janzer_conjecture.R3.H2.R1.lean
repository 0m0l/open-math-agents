import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3
import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
The even-degree and cubic inputs have distinct published constructions
by Janzer. In the remaining odd degrees, deleting a perfect matching
from an (r+1)-regular bipartite graph gives an r-regular spanning
subgraph, so containment transfers the extremal bound. Its exponent is
strictly below the requested one whenever 2*k < r*(r+1). The two power
inequalities are compared entirely in natural numbers.
-/


namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

private theorem neighbor_hall {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : 0 < d) (hr : G.IsRegularOfDegree d) (S : Finset V) :
    S.card ≤ (S.biUnion (fun x => G.neighborFinset x)).card := by
  let T := S.biUnion (fun x => G.neighborFinset x)
  let f := fun x y : V => if G.Adj x y then (1 : ℕ) else 0
  have hleft (x : V) (hx : x ∈ S) : ∑ y ∈ T, f x y = d := by
    have he : T.filter (G.Adj x) = G.neighborFinset x := by
      ext y
      simp only [mem_filter, mem_neighborFinset]
      exact ⟨And.right, fun hy => ⟨mem_biUnion.mpr ⟨x, hx, (mem_neighborFinset _ _ _).mpr hy⟩, hy⟩⟩
    rw [← hr x, ← card_neighborFinset_eq_degree, ← he, card_eq_sum_ones, sum_filter]
  have hright (y : V) : ∑ x ∈ S, f x y ≤ d := by
    have hsub : S.filter (fun x => G.Adj x y) ⊆ G.neighborFinset y := by
      intro x hx
      exact (mem_neighborFinset _ _ _).mpr (G.adj_symm (mem_filter.mp hx).2)
    calc
      _ = (S.filter (fun x => G.Adj x y)).card := by rw [card_eq_sum_ones, sum_filter]
      _ ≤ (G.neighborFinset y).card := card_le_card hsub
      _ = d := (card_neighborFinset_eq_degree _ _).trans (hr y)
  have he : S.card * d ≤ T.card * d := calc
    _ = ∑ x ∈ S, d := by simp
    _ = ∑ x ∈ S, ∑ y ∈ T, f x y := sum_congr rfl fun x hx => (hleft x hx).symm
    _ = ∑ y ∈ T, ∑ x ∈ S, f x y := sum_comm
    _ ≤ ∑ y ∈ T, d := sum_le_sum fun y _ => hright y
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right he hd

private theorem degree_ncard {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard :=
  (Set.ncard_eq_toFinset_card' _).symm

theorem drop_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hr : G.IsRegularOfDegree (d + 1))
    {A B : Set V} (hb : G.IsBipartiteWith A B) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsRegularOfDegree d := by
  have hh (S : Set V) : S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
    have he := neighbor_hall (by omega : 0 < d + 1) hr S.toFinset
    simpa [← Set.ncard_coe_finset, neighborFinset_def] using he
  obtain ⟨M, hM⟩ := SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hb hh
  let H := G \ M.spanningCoe
  refine ⟨H, sdiff_le, ?_⟩
  intro x
  have hMdeg : M.spanningCoe.degree x = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hM) x)
  have hsub : M.spanningCoe.neighborFinset x ⊆ G.neighborFinset x := by
    intro y hy
    exact (mem_neighborFinset _ _ _).mpr (M.spanningCoe_le ((mem_neighborFinset _ _ _).mp hy))
  have he : H.neighborFinset x = G.neighborFinset x \ M.spanningCoe.neighborFinset x := by
    ext y
    simp [H, mem_neighborFinset]
  rw [degree_ncard]
  calc
    _ = (H.neighborFinset x).card := Set.ncard_eq_toFinset_card' _
    _ = d := by rw [he, card_sdiff_of_subset hsub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hr x, hMdeg]; omega

theorem transfer_power {E C n r k l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hi : (r + 1) * r * k + 2 * k * l ≤ r * (r + 1) * l)
    (h : E ^ ((r + 1) * l) * n ^ (2 * l) ≤ C ^ ((r + 1) * l) * n ^ (2 * (r + 1) * l + (r + 1))) :
    E ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r) := by
  have hpos : (r + 1) * l ≠ 0 := (Nat.mul_pos (by omega) hl).ne'
  apply (Nat.pow_le_pow_iff_left hpos).mp
  calc
    (E ^ (r * k) * n ^ (2 * k)) ^ ((r + 1) * l) =
        (E ^ ((r + 1) * l) * n ^ (2 * l)) ^ (r * k) * n ^ (2 * k * l) := by
      simp only [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      congr 1 <;> ring
    _ ≤ (C ^ ((r + 1) * l) * n ^ (2 * (r + 1) * l + (r + 1))) ^ (r * k) * n ^ (2 * k * l) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = C ^ ((r * k) * ((r + 1) * l)) *
        n ^ ((2 * (r + 1) * l + (r + 1)) * (r * k) + 2 * k * l) := by
      simp only [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      congr 1 <;> ring
    _ ≤ C ^ ((r * k) * ((r + 1) * l)) * n ^ ((2 * r * k + r) * ((r + 1) * l)) := by
      apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn ?_)
      have hel : (2 * (r + 1) * l + (r + 1)) * (r * k) + 2 * k * l =
          2 * r * k * ((r + 1) * l) + ((r + 1) * r * k + 2 * k * l) := by ring
      have her : (2 * r * k + r) * ((r + 1) * l) =
          2 * r * k * ((r + 1) * l) + r * (r + 1) * l := by ring
      rw [hel, her]
      simpa only [add_assoc, mul_assoc] using Nat.add_le_add_left hi (2 * r * k * ((r + 1) * l))
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem transfer_from_even {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hsmall : 2 * k < r * (r + 1))
    (h :
      ∃ (q : ℕ) (G : SimpleGraph (Fin q)), 0 < q ∧ G.IsRegularOfDegree (r + 1) ∧
        (∃ A B, G.IsBipartiteWith A B) ∧
        ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
          let l := r * (r + 1) * k
          extremalNumber n G ^ ((r + 1) * l) * n ^ (2 * l) ≤
            C ^ ((r + 1) * l) * n ^ (2 * (r + 1) * l + (r + 1))) :
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r) := by
  obtain ⟨q, G, hq, hG, ⟨A, B, hb⟩, C, N, he⟩ := h
  obtain ⟨H, hsub, hH⟩ := drop_degree hG hb
  refine ⟨q, H, hq, hH, C, max N 1, fun n hn => ?_⟩
  let l := r * (r + 1) * k
  have hl : 0 < l := by dsimp [l]; positivity
  have hi : (r + 1) * r * k + 2 * k * l ≤ r * (r + 1) * l := by
    have hh := Nat.mul_le_mul_right l (show 2 * k + 1 ≤ r * (r + 1) by omega)
    rw [show (r + 1) * r * k + 2 * k * l = (2 * k + 1) * l by dsimp [l]; ring]
    exact hh
  apply transfer_power (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)) hl hi
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((IsContained.of_le hsub).extremalNumber_le (n := n)) _)).trans
    (he n ((le_max_left N 1).trans hn))

theorem real_to_integer {q r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (H : SimpleGraph (Fin q))
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / (k : ℝ))) :
    ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  obtain ⟨C, hC⟩ := exists_nat_gt c
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine ⟨C, max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hnr : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  let a := 2 - 2 / (r : ℝ) + 1 / (k : ℝ)
  have he : (extremalNumber n H : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ a := by
    have hh := hN n hnN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg hnr.le _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hC.le (Real.rpow_nonneg hnr.le _))
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (extremalNumber n H : ℝ)) he (r * k)
  have hscaled := mul_le_mul_of_nonneg_right hp (show 0 ≤ (n : ℝ) ^ (2 * k) by positivity)
  have exp_eq : a * (↑(r * k) : ℝ) + ↑(2 * k) = ↑(2 * r * k + r) := by
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have hk' : (k : ℝ) ≠ 0 := by positivity
    dsimp [a]
    push_cast
    field_simp
    <;> ring
  have hbound :
      (extremalNumber n H : ℝ) ^ (r * k) * (n : ℝ) ^ (2 * k) ≤
        (C : ℝ) ^ (r * k) * (n : ℝ) ^ (2 * r * k + r) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hnr.le, mul_assoc, ← Real.rpow_add_natCast hnr.ne',
        exp_eq, Real.rpow_natCast] at hscaled
    exact hscaled
  exact_mod_cast hbound

/-- The even-degree bipartite construction, as in Janzer's cycle-blow-up theorem. -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → Even r → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      (∃ A B, H.IsBipartiteWith A B) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)

/-- The separate cubic construction of Janzer. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree 3 ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 - 2 / (3 : ℝ) + ε)

/-- Odd degree at or beyond the range of the degree-drop estimate. -/
def H3 : Prop :=
  ∀ r : ℕ, 5 ≤ r → Odd r → ∀ k : ℕ, 0 < k → r * (r + 1) ≤ 2 * k →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r)


theorem main : H1 → H2 → H3 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H2 := by
  intro heven hcubic hodd r hr k hk
  by_cases hr3 : r = 3
  · subst r
    obtain ⟨q, H, hq, hH, hasym⟩ := hcubic (1 / (k : ℝ)) (by positivity)
    exact ⟨q, H, hq, hH, real_to_integer (by decide : 0 < 3) hk H hasym⟩
  have hr0 : 0 < r := by omega
  by_cases hre : Even r
  · obtain ⟨q, H, hq, hH, _, hasym⟩ := heven r (by omega) hre (1 / (k : ℝ)) (by positivity)
    exact ⟨q, H, hq, hH, real_to_integer hr0 hk H hasym⟩
  have hro : Odd r := (Nat.even_or_odd r).resolve_left hre
  by_cases hsmall : 2 * k < r * (r + 1)
  · apply transfer_from_even hr hk hsmall
    let l := r * (r + 1) * k
    have hl : 0 < l := by dsimp [l]; positivity
    have hrNext : Even (r + 1) := by
      obtain ⟨m, hm⟩ := hro
      exact ⟨m + 1, by omega⟩
    obtain ⟨q, G, hq, hG, hb, hasym⟩ :=
      heven (r + 1) (by omega) hrNext (1 / (l : ℝ)) (by positivity)
    exact ⟨q, G, hq, hG, hb, real_to_integer (by omega : 0 < r + 1) hl G hasym⟩
  · have hr5 : 5 ≤ r := by
      have hmod := Nat.odd_iff.mp hro
      omega
    exact hodd r hr5 hro k hk (by omega)


end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1
