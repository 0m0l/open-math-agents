import OMAReductions.R_ComplexityTheory_P_ne_NP_R4

/-!
# Inverting a length-doubling pseudorandom generator distinguishes its output

Reduction of ComplexityTheory.P_ne_NP.R4.H1. Credit: @rara-error.
The two tasks are generator security and TM2 closure under checking a proposed preimage.
Reference: O. Goldreich, A Primer on Pseudorandom Generators, Theorem 2.14.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3

open Turing

/-- A uniform length-doubling generator fools polynomial-time randomized tests.
The bound is one-sided, which suffices for the test used below. -/
def H1 : Prop :=
  let enc := (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
  ∃ g : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id g) ∧
    (∀ x, (g x).length = 2 * x.length) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ((Finset.univ.filter fun s : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          test (n, g (List.ofFn s.1), List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (n + coins.eval n) -
        ((Finset.univ.filter fun s : (Fin (2*n) → Bool) × (Fin (coins.eval n) → Bool) =>
          test (n, List.ofFn s.1, List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (2*n + coins.eval n) < 1 / (2 * (n : ℚ)^k)

/-- Under the specified encodings, an efficient guess can be recomputed and compared. -/
def H2 : Prop :=
  let enc := (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
  ∀ (g : List Bool → List Bool) (guess : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime enc id guess) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p => decide (g (guess p) = p.2.1)))

lemma fixed_length (x : List Bool) (n : ℕ) (h : x.length = n) :
    ∃ v : Fin n → Bool, List.ofFn v = x := by
  subst n
  exact ⟨x.get, List.ofFn_get x⟩

/-- With a uniform challenge, accepting output/coin pairs inject into the image
of seed/coin pairs, even when distinct seeds generate the same output. -/
lemma uniform_count (g : List Bool → List Bool) (stretch : ∀ x, (g x).length = 2*x.length)
    (guess : ℕ × List Bool × List Bool → List Bool) (n m : ℕ) :
    (Finset.univ.filter fun s : (Fin (2*n) → Bool) × (Fin m → Bool) =>
      g (guess (n, List.ofFn s.1, List.ofFn s.2)) = List.ofFn s.1).card ≤ 2^(n+m) := by
  let imageSet := Finset.univ.image (fun s : (Fin n → Bool) × (Fin m → Bool) =>
    (g (List.ofFn s.1), s.2))
  apply le_trans (b := imageSet.card)
  · apply Finset.card_le_card_of_injOn (fun s => (List.ofFn s.1, s.2))
    · intro s hs
      have hit := (Finset.mem_filter.mp hs).2
      let w := guess (n, List.ofFn s.1, List.ofFn s.2)
      have hlen : 2 * w.length = 2 * n := by
        simpa [w, stretch] using congrArg List.length hit
      obtain ⟨seed, hseed⟩ := fixed_length w n (by omega)
      exact Finset.mem_image.mpr ⟨(seed, s.2), Finset.mem_univ _, by
        exact Prod.ext (by simpa [hseed] using hit) rfl⟩
    · intro a _ b _ h
      exact Prod.ext (List.ofFn_injective (congrArg Prod.fst h))
        (congrArg (fun p : List Bool × (Fin m → Bool) => p.2) h)
  · simpa [← pow_add] using (Finset.card_image_le (s := Finset.univ)
      (f := fun s : (Fin n → Bool) × (Fin m → Bool) => (g (List.ofFn s.1), s.2)))

lemma sparse_tail (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, 2 * (n : ℚ)^k < (2 : ℚ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  have h' := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mp (hN n hn)
  have h'' : 2 * (n : ℝ)^k < (2 : ℝ)^n := by linarith
  exact_mod_cast h''

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4.H1 := by
  rintro ⟨g, hg, stretch, secure⟩ checkGuess
  refine ⟨g, hg, ?_⟩
  intro guess coins hguess k
  let test := fun p : ℕ × List Bool × List Bool => decide (g (guess p) = p.2.1)
  obtain ⟨A, hA⟩ := secure test coins (checkGuess g guess hg hguess) k
  obtain ⟨B, hB⟩ := sparse_tail k
  refine ⟨max 1 (max A B), by omega, ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  have gap := hA n (by omega)
  simp only [test, decide_eq_true_eq] at gap
  have count := uniform_count g stretch guess n (coins.eval n)
  have uniformProb :
      ((Finset.univ.filter fun s : (Fin (2*n) → Bool) × (Fin (coins.eval n) → Bool) =>
        g (guess (n, List.ofFn s.1, List.ofFn s.2)) = List.ofFn s.1).card : ℚ) /
        2^(2*n + coins.eval n) ≤ 1 / (2 : ℚ)^n := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, show 2*n + coins.eval n = (n + coins.eval n) + n by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have tail : 1 / (2 : ℚ)^n ≤ 1 / (2 * (n : ℚ)^k) :=
    one_div_le_one_div_of_le (by positivity) (hB n (by omega)).le
  have twice : 1 / (2 * (n : ℚ)^k) + 1 / (2 * (n : ℚ)^k) = 1 / (n : ℚ)^k := by ring
  linarith [uniformProb.trans tail]

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3
