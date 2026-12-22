import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2

-- Reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H2.R2 of step
-- Erdos687.erdos_687.variants.maier_pomerance.R2.H2.
-- Credit: @MBimrose

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R2

open Asymptotics Filter Finset

/-- Uniform fibre-maximum sum bound: for every admissible residue assignment
`a`, the survivor set admits uniform upper bounds `M p` on all residue-class
fibre sizes (all `p`, in particular the primes `p ∈ (z, x]`), with
`Σ_{p ∈ P} M p < |S|`. This is the analytic large-sieve/overlap statement
identified as the remaining open core of `R2.H2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
      let y := ⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1
      let z := min x y.sqrt
      let survivors := (Icc 1 y).filter fun m =>
        ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])
      let primes := (Ioc z x).filter Nat.Prime
      ∃ M : ℕ → ℕ,
        (∀ p ∈ primes, 1 ≤ M p) ∧
        (∀ p : ℕ, ∀ r : ℕ, (survivors.filter (fun m => m % p = r)).card ≤ M p) ∧
        (∑ p ∈ primes, M p) < survivors.card

/-- Proved combinatorial transfer (the fibre-maximum criterion):
if every residue-class fibre of `S` is bounded by `M p ≥ 1` and
`Σ_{p ∈ P} M p < |S|`, then every admissible grouping `(U, f)` into `P` with
fibres of size at least two inside single residue classes satisfies the
packing budget `|U| + |P \ f(U)| < |S|`. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (P : Finset ℕ)
    (cls : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (U : Finset ℕ) (f : ℕ → ℕ),
    U ⊆ S → U.image f ⊆ P → (∀ p ∈ P, 1 ≤ M p) →
    (∀ p, ∀ r : ℕ, (S.filter (fun m => cls p m = r)).card ≤ M p) →
    (∑ p ∈ P, M p) < S.card →
    (∀ m ∈ U, ∃ n ∈ U, n ≠ m ∧ f n = f m) →
    (∀ m ∈ U, ∀ n ∈ U, f m = f n → cls (f m) m = cls (f m) n) →
    U.card + (P \ U.image f).card < S.card

lemma fibre_max_criterion
    (S : Finset ℕ) (P : Finset ℕ)
    (cls : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (U : Finset ℕ) (f : ℕ → ℕ)
    (hU : U ⊆ S)
    (hT : U.image f ⊆ P)
    (hMpos : ∀ p ∈ P, 1 ≤ M p)
    (hcls : ∀ p, ∀ r : ℕ, (S.filter (fun m => cls p m = r)).card ≤ M p)
    (hsum : (∑ p ∈ P, M p) < S.card)
    (_hi : ∀ m ∈ U, ∃ n ∈ U, n ≠ m ∧ f n = f m)
    (hii : ∀ m ∈ U, ∀ n ∈ U, f m = f n → cls (f m) m = cls (f m) n) :
    U.card + (P \ U.image f).card < S.card := by
  let T : Finset ℕ := U.image f
  have hTP : T ⊆ P := hT
  -- each fibre of f on U lies in one residue class mod its label
  have hfib_le : ∀ p ∈ T, (U.filter (fun m => f m = p)).card ≤ M p := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨m0, hm0U, rfl⟩ := hp
    have hm0S : m0 ∈ S := hU hm0U
    let r0 : ℕ := cls (f m0) m0
    have hsub : U.filter (fun m => f m = f m0) ⊆
        S.filter (fun m => cls (f m0) m = r0) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hU hm.1, ?_⟩
      exact (hii m0 hm0U m hm.1 hm.2.symm).symm
    exact le_trans (Finset.card_le_card hsub) (hcls (f m0) r0)
  -- each nonempty fibre has at least one point
  have hfib_pos : ∀ p ∈ T, 1 ≤ (U.filter (fun m => f m = p)).card := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨m0, hm0U, rfl⟩ := hp
    have : m0 ∈ U.filter (fun m => f m = f m0) := by
      rw [Finset.mem_filter]
      exact ⟨hm0U, rfl⟩
    exact Finset.card_pos.mpr ⟨m0, this⟩
  -- decomposition of |U| into its fibres
  have hUcard : U.card = ∑ p ∈ T, (U.filter (fun m => f m = p)).card := by
    simpa [T] using (Finset.card_eq_sum_card_image f U)
  -- padding the fibres to all of P, in ℤ
  have hPTcard : (P \ T).card + T.card = P.card := by
    simpa [Finset.card_sdiff_add_card_eq_card] using
      (Finset.card_sdiff_add_card_eq_card hTP)
  have hpad : (∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ) - T.card)
      ≤ (∑ p ∈ P, (M p : ℤ)) - P.card := by
    have h1 : (∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ))
        ≤ ∑ p ∈ T, (M p : ℤ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact_mod_cast hfib_le p hp
    have h2 : (∑ p ∈ T, ((M p : ℤ) - 1))
        ≤ ∑ p ∈ P, ((M p : ℤ) - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTP
      intro p hpP hpT
      have hp1 : (1 : ℤ) ≤ M p := by exact_mod_cast hMpos p hpP
      linarith
    have hTsum : (∑ p ∈ T, ((M p : ℤ) - 1))
        = (∑ p ∈ T, (M p : ℤ)) - T.card := by
      rw [Finset.sum_sub_distrib]
      simp
    have hPsum : (∑ p ∈ P, ((M p : ℤ) - 1))
        = (∑ p ∈ P, (M p : ℤ)) - P.card := by
      rw [Finset.sum_sub_distrib]
      simp
    have hTle : (∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ) - T.card)
        = (∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ)) - T.card := by
      simp
    linarith [h1, h2, hTsum, hPsum]
  -- assemble
  have hmain : (U.card : ℤ) + ((P \ T).card : ℤ)
      = (P.card : ℤ)
        + (∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ) - T.card) := by
    have hUcast : (U.card : ℤ)
        = ∑ p ∈ T, ((U.filter (fun m => f m = p)).card : ℤ) := by
      exact_mod_cast hUcard
    have hTcast : (T.card : ℤ) = ∑ p ∈ T, (1 : ℤ) := by simp
    have hPT : ((P \ T).card : ℤ) = (P.card : ℤ) - (T.card : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hPTcard
      push_cast at this
      linarith
    rw [hUcast, hPT]
    ring
  have hbound : (U.card : ℤ) + ((P \ T).card : ℤ)
      ≤ (∑ p ∈ P, (M p : ℤ)) := by
    have hsumcast : ((∑ p ∈ P, M p : ℕ) : ℤ) = ∑ p ∈ P, (M p : ℤ) := by
      push_cast
      rfl
    have hsumlt : (∑ p ∈ P, (M p : ℤ)) < (S.card : ℤ) := by
      rw [← hsumcast]
      exact_mod_cast hsum
    linarith [hmain, hpad]
  have hgoal : (U.card : ℤ) + ((P \ T).card : ℤ) < (S.card : ℤ) := by
    have hsumcast : ((∑ p ∈ P, M p : ℕ) : ℤ) = ∑ p ∈ P, (M p : ℤ) := by
      push_cast
      rfl
    have hsumlt : (∑ p ∈ P, (M p : ℤ)) < (S.card : ℤ) := by
      rw [← hsumcast]
      exact_mod_cast hsum
    linarith
  exact_mod_cast hgoal

lemma transfer_is_proved : H2 := by
  intro S P cls M U f hU hT hMpos hcls hsum hi hii
  exact fibre_max_criterion S P cls M U f hU hT hMpos hcls hsum hi hii

theorem main : H1 → H2 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2.H2 := by
  intro h1 h2 ε hε
  unfold H1 at h1
  filter_upwards [h1 ε hε] with x hx
  intro a
  dsimp only
  intro U f hUne hU hIm hMult hMod
  obtain ⟨M, hMpos, hMcls, hMsum⟩ := hx a
  unfold H2 at h2
  refine h2 (S := (Icc 1 (⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1)).filter fun m =>
      ∀ p ≤ min x (⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1).sqrt,
        p.Prime → ¬ (m ≡ a p [MOD p]))
    (P := (Ioc (min x (⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1).sqrt) x).filter Nat.Prime)
    (cls := fun p m => m % p) (M := M) (U := U) (f := f) hU hIm hMpos hMcls hMsum hMult ?_
  intro m hm n hn hmn
  simpa [Nat.ModEq] using hMod m hm n hn hmn

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R2
