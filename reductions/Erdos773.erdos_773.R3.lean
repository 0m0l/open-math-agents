import FormalConjectures.ErdosProblems.«773»

/-
# Alon–Erdős (1985) Sidon-Coloring and 2,3-Adic Scaling Reduction for Erdős Problem 773 (`R3`)

Reduces Erdős Problem 773 (that the largest Sidon subset of `{1^2, 2^2, ..., N^2}` has size at
least `N^(1 - ε)` for all sufficiently large `N`) to the Alon–Erdős (1985) Sidon-coloring
formulation restricted to integers coprime to `6`, together with a `2,3`-adic scaling lift:

1. `H1`: **2,3-Adic Scaling Lift & Logarithmic Overhead Bound** —
   (a) Any coloring of `{n ∈ [1, N] | Nat.Coprime n 6}` into `K ≥ 1` classes whose square images
       are Sidon sets lifts to a coloring of all of `[1, N]` into
       `K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)` classes whose square images are Sidon sets
       (by partitioning according to `(v_2(n), v_3(n))` and rescaling by `4^(-v_2(n)) * 9^(-v_3(n))`).
   (b) For every `ε > 0`, eventually `((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℝ) ≤ N ^ (ε / 2)`.
2. `H2`: **Alon–Erdős (1985) Coloring Conjecture on 6-Coprime Integers** —
   For every `ε > 0`, eventually there exists `1 ≤ K ≤ N ^ (ε / 2)` and a `K`-coloring of
   `{n ∈ [1, N] | Nat.Coprime n 6}` whose color classes have Sidon images under `n ↦ n ^ 2`.

In `main`, we prove unconditionally via the pigeonhole principle over color fibers and injectivity
of `n ↦ n ^ 2` on `ℕ` that any `K`-coloring of `[1, N]` into square-Sidon classes yields
`N ≤ K * Finset.maxSidonSubsetCard ((Finset.Icc 1 N).image (fun n : ℕ => n ^ 2))`, and combine
`H1` and `H2` on `Filter.atTop` to deduce `Erdos773.erdos_773`.
-/

namespace OMA.R_Erdos773_erdos_773_R3

private lemma sq_injective_nat : Function.Injective (fun n : ℕ => n ^ 2) := by
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · nlinarith
  · rfl
  · nlinarith

private lemma card_le_maxSidonSubsetCard_of_isSidon {A B : Finset ℕ}
    (hBA : B ⊆ A) (hSid : IsSidon (B : Set ℕ)) :
    B.card ≤ Finset.maxSidonSubsetCard A := by
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hSid⟩)

private lemma card_le_mul_maxSidonSubsetCard_of_coloring {N K : ℕ} (col : ℕ → Fin K)
    (hcol : ∀ j : Fin K,
      IsSidon ((((Finset.Icc 1 N).filter (fun n => col n = j)).image (fun n : ℕ => n ^ 2) :
        Finset ℕ) : Set ℕ)) :
    N ≤ K * Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  let S : Finset ℕ := Finset.Icc 1 N
  let M : ℕ := Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) S)
  have hcardS : S.card = N := by
    simp [S]
  have hfib : S.card = ∑ j : Fin K, (S.filter (fun n => col n = j)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := col) (s := S) (t := (Finset.univ : Finset (Fin K)))
      (fun n _ => Finset.mem_univ (col n))
  have hbound : ∀ j : Fin K, (S.filter (fun n => col n = j)).card ≤ M := by
    intro j
    have hinj : (S.filter (fun n => col n = j)).card =
        ((S.filter (fun n => col n = j)).image (fun n : ℕ => n ^ 2)).card :=
      (Finset.card_image_of_injective _ sq_injective_nat).symm
    rw [hinj]
    exact card_le_maxSidonSubsetCard_of_isSidon
      (Finset.image_subset_image (Finset.filter_subset _ S))
      (hcol j)
  calc
    N = S.card := hcardS.symm
    _ = ∑ j : Fin K, (S.filter (fun n => col n = j)).card := hfib
    _ ≤ ∑ _j : Fin K, M := Finset.sum_le_sum (fun j _ => hbound j)
    _ = K * M := by simp

/-- 2,3-adic scaling lift from `6`-coprime square-Sidon colorings to all of `[1, N]`, together
with the subpolynomial bound `((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℝ) ≤ N ^ (ε / 2)`. -/
def H1 : Prop :=
  (∀ N : ℕ, 1 ≤ N → ∀ K : ℕ, 1 ≤ K → ∀ col₀ : ℕ → Fin K,
    (∀ j : Fin K,
      IsSidon ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = j)).image
        (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)) →
    ∃ col : ℕ → Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)),
      ∀ j : Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)),
        IsSidon ((((Finset.Icc 1 N).filter (fun n => col n = j)).image
          (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
    (((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (ε / 2))

/-- Alon–Erdős (1985) coloring conjecture restricted to integers coprime to `6`: for every `ε > 0`,
eventually `{n ∈ [1, N] | Nat.Coprime n 6}` can be colored with `1 ≤ K ≤ N ^ (ε / 2)` colors so
that every color class has a Sidon image under `n ↦ n ^ 2`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
    ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ (N : ℝ) ^ (ε / 2) ∧
      ∃ col₀ : ℕ → Fin K, ∀ j : Fin K,
        IsSidon ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = j)).image
          (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)

theorem main : H1 → H2 → type_of% @Erdos773.erdos_773 := by
  intro h1 h2 ε hε
  rcases h1 with ⟨h1_lift, h1_log⟩
  filter_upwards [Filter.eventually_ge_atTop 1, h1_log ε hε, h2 ε hε] with N hN1 hlog h2N
  rcases h2N with ⟨K, hK1, hK_le, col₀, hcol₀⟩
  obtain ⟨col, hcol⟩ := h1_lift N hN1 K hK1 col₀ hcol₀
  have hN_le :
      N ≤ (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)) *
        Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) :=
    card_le_mul_maxSidonSubsetCard_of_coloring col hcol
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hN_leR :
      (N : ℝ) ≤ ((K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) *
        (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
    exact_mod_cast hN_le
  have hKtot_eq :
      ((K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) =
        (K : ℝ) * (((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  have hKtot_le :
      ((K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    rw [hKtot_eq]
    calc
      (K : ℝ) * (((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) :=
            mul_le_mul hK_le hlog (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add hNpos (ε / 2) (ε / 2)).symm
      _ = (N : ℝ) ^ ε := by rw [add_halves]
  have hM_nonneg :
      (0 : ℝ) ≤ (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) :=
    Nat.cast_nonneg _
  have hprod :
      (N : ℝ) ^ ε * (N : ℝ) ^ (1 - ε) ≤
        (N : ℝ) ^ ε *
          (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
    calc
      (N : ℝ) ^ ε * (N : ℝ) ^ (1 - ε)
          = (N : ℝ) ^ (ε + (1 - ε)) := (Real.rpow_add hNpos ε (1 - ε)).symm
      _ = (N : ℝ) ^ (1 : ℝ) := by ring_nf
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
      _ ≤ ((K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) *
            (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) :=
          hN_leR
      _ ≤ (N : ℝ) ^ ε *
            (Finset.maxSidonSubsetCard (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) :=
          mul_le_mul_of_nonneg_right hKtot_le hM_nonneg
  exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos hNpos ε)

end OMA.R_Erdos773_erdos_773_R3
