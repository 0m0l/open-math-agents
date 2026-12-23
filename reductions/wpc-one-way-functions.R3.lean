import OMAStatements.S_wpc_one_way_functions
import Mathlib

/-!
A length-doubling generator is sparse on uniform challenges. Recompute the
generator on the proposed preimage and compare with the challenge. On a
generated challenge this test measures inversion exactly. On a uniform
challenge the accepted pairs inject into the generator image times the
coin space, even when the proposed preimage has no prescribed length.
-/

namespace OMA.R_wpc_one_way_functions_R3

open OMA.S_wpc_one_way_functions Turing Filter

/-- Computational indistinguishability of a doubling generator from uniform. -/
def H1 : Prop :=
  let accept (D : (ℕ × List Bool × List Bool) → Bool) (F : List Bool → List Bool) (n m r : ℕ) : ℚ :=
    ((Finset.univ.filter (fun s : (Fin m → Bool) × (Fin r → Bool) =>
      D (n, F (List.ofFn s.1), List.ofFn s.2) = true)).card : ℚ) / 2 ^ (m + r)
  ∃ G : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id G) ∧
    (∀ x, (G x).length = 2 * x.length) ∧
    ∀ (D : (ℕ × List Bool × List Bool) → Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime encodeInverterInput (fun b => [b]) D) →
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        |accept D G n n (coins.eval n) - accept D id n (2*n) (coins.eval n)| <
          1 / (n : ℚ) ^ k

/-- Closure under polynomial-time postprocessing of a binary output. -/
def H2 : Prop :=
  ∀ (A : (ℕ × List Bool × List Bool) → List Bool) (B : List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime encodeInverterInput id A) →
    Nonempty (TM2ComputableInPolyTime id id B) →
    Nonempty (TM2ComputableInPolyTime encodeInverterInput id (B ∘ A))

/-- Comparing a computed string with the middle input field. -/
def H3 : Prop :=
  ∀ A : (ℕ × List Bool × List Bool) → List Bool, Nonempty (TM2ComputableInPolyTime encodeInverterInput id A) →
    Nonempty (TM2ComputableInPolyTime encodeInverterInput (fun b : Bool => [b])
      (fun z => decide (A z = z.2.1)))

section

private lemma uniform (G : List Bool → List Bool) (A : (ℕ × List Bool × List Bool) → List Bool)
    (hlen : ∀ x, (G x).length = 2 * x.length) (n r : ℕ) :
    ((Finset.univ.filter (fun s : (Fin (2*n) → Bool) × (Fin r → Bool) =>
      G (A (n, List.ofFn s.1, List.ofFn s.2)) = List.ofFn s.1)).card : ℚ) /
        2 ^ (2*n + r) ≤ 1 / 2 ^ n := by
  let S := Finset.univ.filter (fun s : (Fin (2*n) → Bool) × (Fin r → Bool) =>
    G (A (n, List.ofFn s.1, List.ofFn s.2)) = List.ofFn s.1)
  let I := (Finset.univ : Finset (Fin n → Bool)).image (fun x => G (List.ofFn x))
  have hc : S.card ≤ (I ×ˢ (Finset.univ : Finset (Fin r → Bool))).card := by
    apply Finset.card_le_card_of_injOn (fun s => (List.ofFn s.1, s.2))
    · intro s hs
      have he := (Finset.mem_filter.mp hs).2
      let x := A (n, List.ofFn s.1, List.ofFn s.2)
      have hx : G x = List.ofFn s.1 := he
      have hl : x.length = n := by
        have hh := hlen x
        rw [hx, List.length_ofFn] at hh
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ?_, Finset.mem_univ _⟩
      exact ⟨_, Finset.mem_univ _, (congrArg G ((List.ofFn_congr hl x.get).symm.trans
        (List.ofFn_get x))).trans hx⟩
    · intro a _ b _ h
      obtain ⟨hf, hs⟩ := Prod.mk.inj h
      exact Prod.ext (List.ofFn_injective hf) hs
  rw [Finset.card_product] at hc
  have hb : S.card ≤ 2 ^ n * 2 ^ r := by
    have hi : I.card ≤ 2 ^ n := by
      apply Finset.card_image_le.trans
      simp
    exact hc.trans (Nat.mul_le_mul hi (by simp))
  change (S.card : ℚ) / 2 ^ (2*n+r) ≤ 1 / 2 ^ n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc' : (S.card : ℚ) ≤ 2 ^ n * 2 ^ r := by exact_mod_cast hb
  calc
    _ ≤ (2 ^ n * 2 ^ r : ℚ) * 2 ^ n := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [two_mul, pow_add, pow_add]; ring

private lemma decay (k : ℕ) : ∀ᶠ n : ℕ in atTop, (n : ℚ) ^ (k+1) < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (k+1) (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  have ht : (n : ℝ) ^ (k+1) < 2 ^ n := (div_lt_one (by positivity)).mp hn
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact ht

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_one_way_functions.main := by
  intro prg
  obtain ⟨G, hg, hlen, hprg⟩ := prg
  intro comp compare
  refine ⟨G, hg, ?_⟩
  intro A coins ha k
  obtain ⟨N, hN⟩ := hprg (fun z => decide (G (A z) = z.2.1)) coins (compare _ (comp A G ha hg)) (k+1)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (decay k)
  refine ⟨max 2 (max M N), by omega, ?_⟩
  intro n hn
  have htwo : (2 : ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hp : (0 : ℚ) < n := by linarith
  have h := (le_abs_self _).trans_lt (hN n (by omega))
  simp only [id_eq, decide_eq_true_eq] at h
  unfold inversionProbability
  have hu := (uniform G A hlen n (coins.eval n)).trans
    (one_div_le_one_div_of_le (by positivity) (hM n (by omega)).le)
  have hs : 1 / (n : ℚ) ^ (k+1) + 1 / (n : ℚ) ^ (k+1) ≤ 1 / (n : ℚ) ^ k := by
    rw [← add_div, pow_succ]
    field_simp
    linarith
  exact lt_of_lt_of_le (by linarith only [h, hu]) hs

end OMA.R_wpc_one_way_functions_R3
