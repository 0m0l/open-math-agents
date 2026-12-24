import OMAStatements.S_mo_49937

-- Reduction mo-49937.R1 of Fake CM elliptic curves
-- Credit: @qtyan0721
-- AI assistance: Codex (GPT-6).
-- H1 is independent of the interval. H2 is independent of elliptic curves.
-- The congruence in the ring of integers specifies an arithmetic Frobenius
-- at some prime over p. All conjugates are allowed by varying that prime.

namespace OMA.R_mo_49937_R1

open OMA.S_mo_49937
open scoped NumberField

/-- A finite Galois witness from the order spanned over the 2-adic integers
by the image over the Gaussian rationals, reduced modulo twice that order.
The set S records precisely the bad primes. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∃ S : Finset ℕ,
      (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) ∧
      ∃ (L : Type) (_ : Field L) (_ : NumberField L),
        IsGalois ℚ L ∧ Module.finrank ℚ L ≤ 24 ∧
        (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p) ^ 24 ∧
        ∃ σ : L ≃ₐ[ℚ] L, ∀ p : ℕ, p.Prime → 2 < p → p ∉ S →
          (∃ P : Ideal (𝓞 L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
            ∀ z : 𝓞 L, ∃ w ∈ P, (w : L) = σ (z : L) - (z : L) ^ p) →
          p % 4 = 3 ∧ E.LFunction p ≠ 0

/-- A bounded-degree Chebotarev statement for one conjugacy class.
A set of four distinct primes suffices, regardless of the conductor. -/
def H2 : Prop :=
  ∀ x : ℝ, 10 ^ 9 ≤ x →
    ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
      Module.finrank ℚ L ≤ 24 → ((NumberField.discr L).natAbs : ℝ) ≤ x ^ 96 →
      ∀ σ : L ≃ₐ[ℚ] L, ∃ T : Finset ℕ, T.card = 4 ∧
        ∀ p ∈ T, Nat.Prime p ∧ x / 3 < (p : ℝ) ∧ (p : ℝ) < x ∧
          ∃ P : Ideal (𝓞 L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
            ∀ z : 𝓞 L, ∃ w ∈ P, (w : L) = σ (z : L) - (z : L) ^ p

lemma bad_product_le (E : WeierstrassCurve ℚ) (S : Finset ℕ)
    (hS : ∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) :
    (∏ p ∈ S, p) ≤ conductor E := by
  classical
  let F : ℕ → ℕ := fun p => if hp : p.Prime then p ^ @localConductorExponent E p ⟨hp⟩ else 1
  have hs : Function.mulSupport F ⊆ (S : Set ℕ) := by
    intro p h
    change F p ≠ 1 at h
    by_cases hp : p.Prime
    · refine (hS p).mpr ⟨hp, Nat.pos_of_ne_zero ?_⟩
      intro hz
      exact h (by simp only [F, dif_pos hp, hz, pow_zero])
    · exact (h (by simp only [F, dif_neg hp])).elim
  change (∏ p ∈ S, p) ≤ ∏ᶠ p, F p
  rw [finprod_eq_prod_of_mulSupport_subset F hs]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  obtain ⟨hpr, he⟩ := (hS p).mp hp
  simp only [F, dif_pos hpr]
  exact Nat.le_self_pow (Nat.ne_of_gt he) p

lemma discr_window {x : ℝ} {R D : ℕ} (hx : 10 ^ 9 ≤ x)
    (hR : (R : ℝ) < x ^ 3) (hD : D ≤ (48 * R) ^ 24) : (D : ℝ) ≤ x ^ 96 := by
  have h0 : 0 ≤ x := by linarith
  calc
    (D : ℝ) ≤ ((↑(48 * R : ℕ) : ℝ)) ^ 24 := by exact_mod_cast hD
    _ ≤ (x * x ^ 3) ^ 24 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      exact mul_le_mul (by linarith) hR.le (by positivity) h0
    _ = x ^ 96 := by ring

lemma four_escape {x : ℝ} {S T : Finset ℕ} (hx : 10 ^ 9 ≤ x)
    (hs : ∀ p ∈ S, 1 ≤ p) (hR : ((∏ p ∈ S, p : ℕ) : ℝ) < x ^ 3)
    (hc : T.card = 4) (ht : ∀ p ∈ T, x / 3 < (p : ℝ)) :
    ∃ p ∈ T, p ∉ S := by
  have h0 : 0 ≤ x := by linarith
  by_contra! h
  have hsub : T ⊆ S := fun p hp => h p hp
  have hprod : (∏ p ∈ T, p) ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
      (fun p hp _ => hs p hp)
  apply (not_le_of_gt hR)
  calc
    x ^ 3 ≤ (x / 3) ^ 4 := by
      have h81 : 81 ≤ x := by linarith
      linarith only [mul_le_mul_of_nonneg_right h81 (pow_nonneg h0 3)]
    _ = ∏ _p ∈ T, x / 3 := by rw [Finset.prod_const, hc]
    _ ≤ ∏ p ∈ T, (p : ℝ) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (ht p hp).le)
    _ ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) :=
        Nat.cast_le.mpr hprod
      simpa only [Nat.cast_prod] using hcast

theorem main : H1 → H2 → type_of% @OMA.S_mo_49937.main := by
  intro harith hprime
  refine ⟨10 ^ 9, by norm_num, ?_⟩
  intro k hk E hE hN hzero
  by_contra hn
  obtain ⟨S, hS, L, fL, nL, hg, hd, hD, σ, hw⟩ := harith E hn
  have hR : ((∏ p ∈ S, p : ℕ) : ℝ) < k ^ 3 :=
    lt_of_le_of_lt (by exact_mod_cast bad_product_le E S hS) hN
  obtain ⟨T, hc, ht⟩ := hprime k hk L hg hd (discr_window hk hR hD) σ
  have hs : ∀ p ∈ S, 1 ≤ p := by
    intro p hp
    obtain ⟨pr, _⟩ := (hS p).mp hp
    exact pr.one_lt.le
  obtain ⟨p, hpt, hps⟩ := four_escape hk hs hR hc (fun p hp => (ht p hp).2.1)
  obtain ⟨pr, hl, hu, frob⟩ := ht p hpt
  have h2 : 2 < (p : ℝ) := by linarith
  obtain ⟨hmod, hne⟩ := hw p pr (by exact_mod_cast h2) hps frob
  exact hne (hzero p pr hmod hl hu)

end OMA.R_mo_49937_R1
