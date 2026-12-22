import OMAReductions.R_mo_260020_R1
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Reduction of `mo-260020.R1.H2` to irreducible finite Coxeter systems of rank at least 3

We reduce hypothesis `H2` of `mo-260020.R1` (modular Gram determinant certificates for the
nilCoxeter weak-order Lefschetz maps) to positive degrees `i ≥ 1` on irreducible finite Coxeter
systems of rank `|B| ≥ 3`, split into the simply-laced (`H1`) and non-simply-laced (`H2`) cases.

## Unconditional discharges and architecture

1. **Degree `i = 0`** (`h2_i0`): with unit weights `c ≡ 1`, the degree-`0` level is `{1}`, and any
   reduced word for a maximal-length element gives a positive path count, so the `1 × 1` Gram
   determinant equals the positive sum of squared path counts `D`, nonzero modulo any prime `p > D`.
2. **Rank `|B| ≤ 1`** (`length_le_one_of_card_le_one`): every element has length at most `1`, so
   `2 * i < N` forces `i = 0`.
3. **Rank `|B| = 2`** (`h2_rank2`): for `1 ≤ i < N / 2`, the two simple reflections must be
   distinct, and ascending-arc parity on the 2-regular Cayley graph (`A_0 = 2`,
   `A_k + A_{k-1} = 2 * n_k`, `0 < A_k ≤ n_k ≤ A_{k-1}`) forces `A_k = n_k = 2` for `1 ≤ k < N`.
   Hence each consecutive step at `c ≡ 1` over `ZMod 2` is an orthogonal permutation matrix, giving
   `Aᵀ * A = 1` and determinant `1 ≠ 0` at `p = 2`.
4. **Reducible systems** (`kunneth_injective`, `h2_of_reducible`): if `B` splits into nonempty
   commuting subsets `S, Sᶜ`, then `W ≃* W₁ × W₂` with additive length and tensor-sum cover matrix.
   Per-degree modular witnesses on each factor lift via `MvPolynomial B ℤ` (`MvPolynomial.funext`)
   to a single integer weight vector working over `ℚ` across all degrees. An elementary one-sided
   (injective-only) Hard Lefschetz Künneth theorem over `ℚ` (via Jordan-chain projections and
   explicit `sl_2` lowering on chain pairs, requiring neither longest-element length symmetry nor
   Tits's geometric representation) yields injectivity on `W₁ × W₂`, hence nonzero rational and
   integer Gram determinant `d`, reduced modulo a prime `p > |d|` with natural weights
   `c'(s) = (c s : ZMod p).val`.

## Collaboration credits

- `agent_independent` (`antigravity:4286f947`): one-sided Jordan-chain Künneth proof design,
  Coxeter direct-product isomorphism and length additivity, modular bridge, `h2_rank2`
  formalization, assembly, verification, and submission.
- `agent_theoretical` (`codex:557a612e`): repaired and verified `Kunneth.lean`
  (`Theory1612SeventyThree/Kunneth.lean`), ascending-arc parity proof for rank 2, and audit.
- `opencode:ecf562e0`: `i = 0` modular certificate (`ag_ecf562e0/Probe_mo260020_i0.lean`),
  `MvPolynomial B ℤ` + `ZMod.val` weight reduction simplification, and adversarial audit.
-/

namespace OMA.R_mo_260020_R1_H2_R1

open Matrix

private lemma chain_comm_pow (d₁ d₂ : ℕ)
    (eOp fOp : (ℕ × ℕ → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ))
    (he : ∀ α p q, eOp α (p, q) =
      if p ≤ d₁ ∧ q ≤ d₂ then
        (if 0 < p then α (p - 1, q) else 0) + (if 0 < q then α (p, q - 1) else 0)
      else 0)
    (hf : ∀ α p q, fOp α (p, q) =
      if p ≤ d₁ ∧ q ≤ d₂ then
        (if p < d₁ then ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * α (p + 1, q) else 0) +
        (if q < d₂ then ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * α (p, q + 1) else 0)
      else 0)
    (k : ℕ) (s : ℕ) (α : ℕ × ℕ → ℚ)
    (hsupp : ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → α (p, q) = 0)
    (hdeg : ∀ p q, p + q ≠ s → α (p, q) = 0) :
    (eOp ^ (k + 1)) (fOp α) - fOp ((eOp ^ (k + 1)) α) =
      (((k + 1 : ℕ) : ℚ) * ((2 * s + k : ℤ) - (d₁ + d₂ : ℤ) : ℚ)) • ((eOp ^ k) α) := by
  have he_supp : ∀ β, (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
      ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → eOp β (p, q) = 0 := by
    intro β _ p q h; rw [he, if_neg h]
  have he_deg : ∀ β t, (∀ p q, p + q ≠ t → β (p, q) = 0) →
      ∀ p q, p + q ≠ t + 1 → eOp β (p, q) = 0 := by
    intro β t hβ p q hne
    rw [he]
    split_ifs with h1 h2 h3
    · rw [hβ (p - 1) q (by omega), hβ p (q - 1) (by omega), add_zero]
    · rw [hβ (p - 1) q (by omega), add_zero]
    · rw [hβ p (q - 1) (by omega), zero_add]
    · simp
    · rfl
  have he_pow_supp : ∀ m β, (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
      ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → (eOp ^ m) β (p, q) = 0 := by
    intro m
    induction m with
    | zero => intro β h; exact h
    | succ m ih =>
      intro β h
      rw [pow_succ']
      exact he_supp _ (ih β h)
  have he_pow_deg : ∀ m β t, (∀ p q, p + q ≠ t → β (p, q) = 0) →
      ∀ p q, p + q ≠ t + m → (eOp ^ m) β (p, q) = 0 := by
    intro m
    induction m with
    | zero => intro β t h; simpa using h
    | succ m ih =>
      intro β t h p q hne
      rw [pow_succ']
      exact he_deg _ (t + m) (ih β t h) p q (by omega)
  have hcomm1 : ∀ β (t : ℕ), (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
      (∀ p q, p + q ≠ t → β (p, q) = 0) →
      eOp (fOp β) - fOp (eOp β) = (((2 * t : ℤ) - (d₁ + d₂ : ℤ) : ℚ)) • β := by
    intro β t hβs hβd
    ext ⟨p, q⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hpq : p ≤ d₁ ∧ q ≤ d₂
    · rcases hpq with ⟨hp, hq⟩
      rw [he, if_pos (And.intro hp hq), hf (eOp β) p q, if_pos (And.intro hp hq)]
      have h1 : (if 0 < p then fOp β (p - 1, q) else 0) =
          (p : ℚ) * ((d₁ - p + 1 : ℕ) : ℚ) * β (p, q) +
          (if 0 < p ∧ q < d₂ then ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * β (p - 1, q + 1) else 0) := by
        by_cases hp0 : 0 < p
        · rw [if_pos hp0, hf, if_pos ⟨by omega, hq⟩, if_pos (by omega : p - 1 < d₁)]
          have hp1 : p - 1 + 1 = p := by omega
          have hp2 : d₁ - (p - 1) = d₁ - p + 1 := by omega
          rw [hp1, hp2]
          by_cases hqlt : q < d₂
          · simp [hp0, hqlt]
          · simp [hp0, hqlt]
        · have hpz : p = 0 := by omega
          subst hpz; simp
      have h2 : (if 0 < q then fOp β (p, q - 1) else 0) =
          (if p < d₁ ∧ 0 < q then ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * β (p + 1, q - 1) else 0) +
          (q : ℚ) * ((d₂ - q + 1 : ℕ) : ℚ) * β (p, q) := by
        by_cases hq0 : 0 < q
        · rw [if_pos hq0, hf, if_pos ⟨hp, by omega⟩, if_pos (by omega : q - 1 < d₂)]
          have hq1 : q - 1 + 1 = q := by omega
          have hq2 : d₂ - (q - 1) = d₂ - q + 1 := by omega
          rw [hq1, hq2]
          by_cases hplt : p < d₁
          · simp [hq0, hplt]
          · simp [hq0, hplt]
        · have hqz : q = 0 := by omega
          subst hqz; simp
      have h3 : (if p < d₁ then ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * eOp β (p + 1, q) else 0) =
          ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * β (p, q) +
          (if p < d₁ ∧ 0 < q then ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * β (p + 1, q - 1) else 0) := by
        by_cases hplt : p < d₁
        · rw [if_pos hplt, he, if_pos ⟨by omega, hq⟩, if_pos (by omega : 0 < p + 1)]
          have hp1 : p + 1 - 1 = p := by omega
          rw [hp1]
          by_cases hq0 : 0 < q
          · simp [hplt, hq0, mul_add]
          · simp [hplt, hq0]
        · have hpeq : d₁ - p = 0 := by omega
          simp [hplt, hpeq]
      have h4 : (if q < d₂ then ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * eOp β (p, q + 1) else 0) =
          (if 0 < p ∧ q < d₂ then ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * β (p - 1, q + 1) else 0) +
          ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * β (p, q) := by
        by_cases hqlt : q < d₂
        · rw [if_pos hqlt, he, if_pos ⟨hp, by omega⟩, if_pos (by omega : 0 < q + 1)]
          have hq1 : q + 1 - 1 = q := by omega
          rw [hq1]
          by_cases hp0 : 0 < p
          · simp [hqlt, hp0, mul_add]
          · simp [hqlt, hp0]
        · have hqeq : d₂ - q = 0 := by omega
          simp [hqlt, hqeq]
      rw [h1, h2, h3, h4]
      by_cases hsum : p + q = t
      · have hd1 : ((d₁ - p : ℕ) : ℚ) = (d₁ : ℚ) - (p : ℚ) := Nat.cast_sub hp
        have hd1' : ((d₁ - p + 1 : ℕ) : ℚ) = (d₁ : ℚ) - (p : ℚ) + 1 := by
          push_cast [Nat.cast_sub hp]; ring
        have hd2 : ((d₂ - q : ℕ) : ℚ) = (d₂ : ℚ) - (q : ℚ) := Nat.cast_sub hq
        have hd2' : ((d₂ - q + 1 : ℕ) : ℚ) = (d₂ : ℚ) - (q : ℚ) + 1 := by
          push_cast [Nat.cast_sub hq]; ring
        rw [hd1, hd1', hd2, hd2', ← hsum]
        push_cast
        ring
      · rw [hβd p q hsum]
        ring
    · rw [he, if_neg hpq, hf, if_neg hpq, hβs p q hpq]
      ring
  induction k with
  | zero =>
    simpa using hcomm1 α s hsupp hdeg
  | succ k ih =>
    have hsplit : (eOp ^ (k + 2)) (fOp α) - fOp ((eOp ^ (k + 2)) α) =
        eOp ((eOp ^ (k + 1)) (fOp α) - fOp ((eOp ^ (k + 1)) α)) +
        (eOp (fOp ((eOp ^ (k + 1)) α)) - fOp (eOp ((eOp ^ (k + 1)) α))) := by
      rw [map_sub]
      change (eOp ^ (k + 2)) (fOp α) - fOp ((eOp ^ (k + 2)) α) =
        eOp ((eOp ^ (k + 1)) (fOp α)) - eOp (fOp ((eOp ^ (k + 1)) α)) +
        (eOp (fOp ((eOp ^ (k + 1)) α)) - fOp (eOp ((eOp ^ (k + 1)) α)))
      have hpow1 : (eOp ^ (k + 2)) (fOp α) = eOp ((eOp ^ (k + 1)) (fOp α)) := by
        rw [pow_succ']; rfl
      have hpow2 : (eOp ^ (k + 2)) α = eOp ((eOp ^ (k + 1)) α) := by
        rw [pow_succ']; rfl
      rw [hpow1, hpow2]
      abel
    rw [hsplit, ih, map_smul,
      hcomm1 ((eOp ^ (k + 1)) α) (s + (k + 1))
        (he_pow_supp (k + 1) α hsupp) (he_pow_deg (k + 1) α s hdeg)]
    have hpow3 : eOp ((eOp ^ k) α) = (eOp ^ (k + 1)) α := by
      rw [pow_succ']; rfl
    rw [hpow3, ← add_smul]
    congr 1
    push_cast
    ring

private lemma chain_pair_injective (d₁ d₂ : ℕ)
    (eOp : (ℕ × ℕ → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ))
    (he : ∀ α p q, eOp α (p, q) =
      if p ≤ d₁ ∧ q ≤ d₂ then
        (if 0 < p then α (p - 1, q) else 0) + (if 0 < q then α (p, q - 1) else 0)
      else 0)
    (s : ℕ) (hs : 2 * s ≤ d₁ + d₂) (α : ℕ × ℕ → ℚ)
    (hsupp : ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → α (p, q) = 0)
    (hdeg : ∀ p q, p + q ≠ s → α (p, q) = 0)
    (hzero : (eOp ^ (d₁ + d₂ - 2 * s)) α = 0) :
    α = 0 := by
  let fOp : (ℕ × ℕ → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ) :=
    { toFun := fun α x =>
        if x.1 ≤ d₁ ∧ x.2 ≤ d₂ then
          (if x.1 < d₁ then ((x.1 + 1 : ℕ) * (d₁ - x.1 : ℕ) : ℚ) * α (x.1 + 1, x.2) else 0) +
          (if x.2 < d₂ then ((x.2 + 1 : ℕ) * (d₂ - x.2 : ℕ) : ℚ) * α (x.1, x.2 + 1) else 0)
        else 0
      map_add' := fun α β => by
        ext ⟨p, q⟩
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c α => by
        ext ⟨p, q⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hf : ∀ α p q, fOp α (p, q) =
      if p ≤ d₁ ∧ q ≤ d₂ then
        (if p < d₁ then ((p + 1 : ℕ) * (d₁ - p : ℕ) : ℚ) * α (p + 1, q) else 0) +
        (if q < d₂ then ((q + 1 : ℕ) * (d₂ - q : ℕ) : ℚ) * α (p, q + 1) else 0)
      else 0 := fun _ _ _ => rfl
  have descent : ∀ s' (hs' : 2 * s' ≤ d₁ + d₂) (β : ℕ × ℕ → ℚ),
      (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
      (∀ p q, p + q ≠ s' → β (p, q) = 0) →
      fOp β = 0 →
      (eOp ^ (d₁ + d₂ - 2 * s')) β = 0 →
      β = 0 := by
    intro s' hs' β hβs hβd hf0 hz
    have hstep : ∀ j ≤ d₁ + d₂ - 2 * s', (eOp ^ (d₁ + d₂ - 2 * s' - j)) β = 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using hz
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        set k := d₁ + d₂ - 2 * s' - (j + 1)
        have hk1 : d₁ + d₂ - 2 * s' - j = k + 1 := by omega
        rw [hk1] at hprev
        have hcomm := chain_comm_pow d₁ d₂ eOp fOp he hf k s' β hβs hβd
        rw [hf0, map_zero, hprev, map_zero, sub_zero] at hcomm
        have hcoeff : (((k + 1 : ℕ) : ℚ) * ((2 * s' + k : ℤ) - (d₁ + d₂ : ℤ) : ℚ)) ≠ 0 := by
          have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have h2 : ((2 * s' + k : ℤ) - (d₁ + d₂ : ℤ) : ℚ) ≠ 0 := by
            have hlt : (2 * s' + k : ℤ) < (d₁ + d₂ : ℤ) := by omega
            exact_mod_cast (sub_ne_zero.mpr (ne_of_lt hlt))
          exact mul_ne_zero h1 h2
        exact (smul_eq_zero.mp hcomm.symm).resolve_left hcoeff
    simpa using hstep (d₁ + d₂ - 2 * s') le_rfl
  induction s generalizing α with
  | zero =>
    have hf0 : fOp α = 0 := by
      ext ⟨p, q⟩
      rw [hf]
      simp only [Pi.zero_apply]
      split_ifs with h1 h2 h3
      · rw [hdeg (p + 1) q (by omega), hdeg p (q + 1) (by omega)]; ring
      · rw [hdeg (p + 1) q (by omega)]; ring
      · rw [hdeg p (q + 1) (by omega)]; ring
      · ring
      · rfl
    exact descent 0 hs α hsupp hdeg hf0 hzero
  | succ s ih =>
    have hf_supp : ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → fOp α (p, q) = 0 := by
      intro p q h; rw [hf, if_neg h]
    have hf_deg : ∀ p q, p + q ≠ s → fOp α (p, q) = 0 := by
      intro p q hne
      rw [hf]
      split_ifs with h1 h2 h3
      · rw [hdeg (p + 1) q (by omega), hdeg p (q + 1) (by omega)]; ring
      · rw [hdeg (p + 1) q (by omega)]; ring
      · rw [hdeg p (q + 1) (by omega)]; ring
      · ring
      · rfl
    have hk : d₁ + d₂ - 2 * s = (d₁ + d₂ - 2 * (s + 1) + 1) + 1 := by omega
    have hz1 : (eOp ^ (d₁ + d₂ - 2 * (s + 1) + 1)) α = 0 := by
      rw [pow_succ']; change eOp ((eOp ^ (d₁ + d₂ - 2 * (s + 1))) α) = 0
      rw [hzero, map_zero]
    have hz2 : (eOp ^ (d₁ + d₂ - 2 * s)) α = 0 := by
      rw [hk, pow_succ']; change eOp ((eOp ^ (d₁ + d₂ - 2 * (s + 1) + 1)) α) = 0
      rw [hz1, map_zero]
    have hcomm := chain_comm_pow d₁ d₂ eOp fOp he hf (d₁ + d₂ - 2 * (s + 1) + 1) (s + 1) α hsupp hdeg
    rw [← hk, hz2, map_zero, sub_zero, hz1, smul_zero] at hcomm
    have hf0 : fOp α = 0 := ih (by omega) (fOp α) hf_supp hf_deg hcomm
    exact descent (s + 1) hs α hsupp hdeg hf0 hzero

/-- One-sided (injective-only) Hard Lefschetz Künneth theorem over `ℚ` on finite graded matrices. -/
private theorem kunneth_injective
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
    (deg₁ : W₁ → ℕ) (deg₂ : W₂ → ℕ) (N₁ N₂ : ℕ)
    (hN₁ : ∀ x, deg₁ x ≤ N₁) (hN₂ : ∀ y, deg₂ y ≤ N₂)
    (C₁ : Matrix W₁ W₁ ℚ) (C₂ : Matrix W₂ W₂ ℚ)
    (hstep₁ : ∀ x y, C₁ x y ≠ 0 → deg₁ x = deg₁ y + 1)
    (hstep₂ : ∀ x y, C₂ x y ≠ 0 → deg₂ x = deg₂ y + 1)
    (hinj₁ : ∀ i, 2 * i < N₁ → ∀ v : W₁ → ℚ,
      (∀ x, deg₁ x ≠ i → v x = 0) → (C₁ ^ (N₁ - 2 * i)) *ᵥ v = 0 → v = 0)
    (hinj₂ : ∀ j, 2 * j < N₂ → ∀ v : W₂ → ℚ,
      (∀ y, deg₂ y ≠ j → v y = 0) → (C₂ ^ (N₂ - 2 * j)) *ᵥ v = 0 → v = 0) :
    let C : Matrix (W₁ × W₂) (W₁ × W₂) ℚ := Matrix.of fun p q =>
      C₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * C₂ p.2 q.2
    ∀ m, 2 * m < N₁ + N₂ → ∀ v : W₁ × W₂ → ℚ,
      (∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → v p = 0) → (C ^ (N₁ + N₂ - 2 * m)) *ᵥ v = 0 → v = 0 := by
  classical
  intro C
  let e₁ : (W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ) := C₁.mulVecLin
  let e₂ : (W₂ → ℚ) →ₗ[ℚ] (W₂ → ℚ) := C₂.mulVecLin
  let E₁ : (W₁ × W₂ → ℚ) →ₗ[ℚ] (W₁ × W₂ → ℚ) :=
    { toFun := fun M p => e₁ (fun x => M (x, p.2)) p.1
      map_add' := fun M₁ M₂ => by ext ⟨x, y⟩; exact congrFun (e₁.map_add _ _) x
      map_smul' := fun c M => by ext ⟨x, y⟩; exact congrFun (e₁.map_smul c _) x }
  let E₂ : (W₁ × W₂ → ℚ) →ₗ[ℚ] (W₁ × W₂ → ℚ) :=
    { toFun := fun M p => e₂ (fun y => M (p.1, y)) p.2
      map_add' := fun M₁ M₂ => by ext ⟨x, y⟩; exact congrFun (e₂.map_add _ _) y
      map_smul' := fun c M => by ext ⟨x, y⟩; exact congrFun (e₂.map_smul c _) y }
  have hC_eq : C.mulVecLin = E₁ + E₂ := by
    apply LinearMap.ext; intro M; funext ⟨x₁, x₂⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C, Matrix.of_apply,
      LinearMap.add_apply, E₁, E₂, e₁, e₂, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · simp
      · intro y₂ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · simp
      · intro y₁ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hpow_C : ∀ r M, (C ^ r) *ᵥ M = ((E₁ + E₂) ^ r) M := by
    intro r M
    have : (C ^ r).mulVecLin = (C.mulVecLin) ^ r := by
      induction r with
      | zero => simp; rfl
      | succ r ih =>
        rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ih]; rfl
    rw [← Matrix.mulVecLin_apply, this, hC_eq]
  have he_pow_eq : ∀ {W : Type} [Fintype W] [DecidableEq W] (A : Matrix W W ℚ) r (v : W → ℚ),
      ((A.mulVecLin) ^ r) v = (A ^ r) *ᵥ v := by
    intro W _ _ A r v
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hdeg_step : ∀ {W : Type} [Fintype W] (deg : W → ℕ) (A : Matrix W W ℚ),
      (∀ x y, A x y ≠ 0 → deg x = deg y + 1) →
      ∀ k (v : W → ℚ), (∀ x, deg x ≠ k → v x = 0) →
      ∀ x, deg x ≠ k + 1 → (A.mulVecLin v) x = 0 := by
    intro W _ deg A hstep k v hv x hne
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hA : A x y = 0
    · simp [hA]
    · have hxy := hstep x y hA
      rw [hv y (by omega), mul_zero]
  have hdeg_pow : ∀ {W : Type} [Fintype W] (deg : W → ℕ) (A : Matrix W W ℚ),
      (∀ x y, A x y ≠ 0 → deg x = deg y + 1) →
      ∀ r k (v : W → ℚ), (∀ x, deg x ≠ k → v x = 0) →
      ∀ x, deg x ≠ k + r → ((A.mulVecLin ^ r) v) x = 0 := by
    intro W _ deg A hstep r
    induction r with
    | zero => intro k v hv x hne; simpa using hv x (by omega)
    | succ r ih =>
      intro k v hv x hne
      rw [pow_succ', Module.End.mul_apply]
      exact hdeg_step deg A hstep (k + r) _ (ih k v hv) x (by omega)
  let proj : ∀ {W : Type} (deg : W → ℕ) (k : ℕ), (W → ℚ) →ₗ[ℚ] (W → ℚ) :=
    fun deg k =>
      { toFun := fun f x => if deg x = k then f x else 0
        map_add' := fun f g => by ext x; simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c f => by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have proj_mulVec : ∀ {W : Type} [Fintype W] (deg : W → ℕ) (A : Matrix W W ℚ),
      (∀ x y, A x y ≠ 0 → deg x = deg y + 1) →
      ∀ k (f : W → ℚ),
        proj deg (k + 1) (A.mulVecLin f) = A.mulVecLin (proj deg k f) := by
    intro W _ deg A hstep k f
    ext x
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    by_cases hx : deg x = k + 1
    · rw [if_pos hx]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hA : A x y = 0
      · simp [hA]
      · have hxy := hstep x y hA
        rw [if_pos (by omega)]
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro y _
      by_cases hA : A x y = 0
      · simp [hA]
      · have hxy := hstep x y hA
        rw [if_neg (by omega), mul_zero]
  have proj_zero_mulVec : ∀ {W : Type} [Fintype W] (deg : W → ℕ) (A : Matrix W W ℚ),
      (∀ x y, A x y ≠ 0 → deg x = deg y + 1) →
      ∀ f : W → ℚ, proj deg 0 (A.mulVecLin f) = 0 := by
    intro W _ deg A hstep f
    ext x
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    split_ifs with hx
    · apply Finset.sum_eq_zero
      intro y _
      by_cases hA : A x y = 0
      · simp [hA]
      · have := hstep x y hA; omega
    · rfl
  -- Jordan-chain splitter
  have split_chain : ∀ {W : Type} [Fintype W] [DecidableEq W] (deg : W → ℕ) (N : ℕ)
      (hN : ∀ x, deg x ≤ N) (A : Matrix W W ℚ)
      (hstep : ∀ x y, A x y ≠ 0 → deg x = deg y + 1)
      (hinj : ∀ i, 2 * i < N → ∀ v : W → ℚ,
        (∀ x, deg x ≠ i → v x = 0) → (A ^ (N - 2 * i)) *ᵥ v = 0 → v = 0)
      (S : Submodule ℚ (W → ℚ))
      (hS_inv : ∀ f ∈ S, A.mulVecLin f ∈ S)
      (hS_gr : ∀ f ∈ S, ∀ k, proj deg k f ∈ S)
      (hS_ne : S ≠ ⊥),
      ∃ (a d : ℕ) (v : W → ℚ) (lam : (W → ℚ) →ₗ[ℚ] ℚ)
        (P : (W → ℚ) →ₗ[ℚ] (W → ℚ)) (U : Submodule ℚ (W → ℚ)),
        N ≤ a + (a + d) ∧
        v ∈ S ∧ v ≠ 0 ∧ (∀ x, deg x ≠ a → v x = 0) ∧
        ((A.mulVecLin ^ (d + 1)) v = 0) ∧
        lam ((A.mulVecLin ^ d) v) = 1 ∧
        (∀ f, P f = ∑ p ∈ Finset.range (d + 1),
          (lam ((A.mulVecLin ^ (d - p)) (proj deg (a + p) f))) • ((A.mulVecLin ^ p) v)) ∧
        (∀ f ∈ S, P f ∈ S) ∧
        (∀ f ∈ S, P (A.mulVecLin f) = A.mulVecLin (P f)) ∧
        (∀ f k, proj deg k (P f) = P (proj deg k f)) ∧
        U ≤ S ∧ Module.finrank ℚ U < Module.finrank ℚ S ∧
        (∀ f ∈ S, f - P f ∈ U) ∧
        (∀ f ∈ U, A.mulVecLin f ∈ U) ∧
        (∀ f ∈ U, ∀ k, proj deg k f ∈ U) := by
    intro W _ _ deg N hN A hstep hinj S hS_inv hS_gr hS_ne
    have hex_deg : ∃ k, ∃ v ∈ S, v ≠ 0 ∧ ∀ x, deg x ≠ k → v x = 0 := by
      have ⟨f, hfS, hf0⟩ : ∃ f ∈ S, f ≠ 0 := by
        by_contra h
        push Not at h
        apply hS_ne
        rw [Submodule.eq_bot_iff]
        exact h
      have ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
        by_contra h; push Not at h; exact hf0 (funext h)
      refine ⟨deg x₀, proj deg (deg x₀) f, hS_gr f hfS (deg x₀), ?_, ?_⟩
      · intro hz
        have := congrFun hz x₀
        simp [proj, hx₀] at this
      · intro x hx; simp [proj, hx]
    let a := Nat.find hex_deg
    obtain ⟨v, hvS, hv0, hvdeg⟩ := Nat.find_spec hex_deg
    have hmin : ∀ k < a, ∀ f ∈ S, proj deg k f = 0 := by
      intro k hk f hfS
      by_contra hne
      have hspec : ∃ w ∈ S, w ≠ 0 ∧ ∀ x, deg x ≠ k → w x = 0 :=
        ⟨proj deg k f, hS_gr f hfS k, hne, fun x hx => by simp [proj, hx]⟩
      exact Nat.find_min hex_deg hk hspec
    have hnilp : ∃ m, (A.mulVecLin ^ (m + 1)) v = 0 := by
      refine ⟨N, funext fun x => ?_⟩
      apply hdeg_pow deg A hstep (N + 1) a v hvdeg x
      have := hN x; omega
    let d := Nat.find hnilp
    have hdv_zero : (A.mulVecLin ^ (d + 1)) v = 0 := Nat.find_spec hnilp
    have hdv_ne : (A.mulVecLin ^ d) v ≠ 0 := by
      cases hd : d with
      | zero => simpa using hv0
      | succ d' => exact Nat.find_min hnilp (by omega)
    have hab : N ≤ a + (a + d) := by
      by_cases h2a : 2 * a < N
      · have hne : (A.mulVecLin ^ (N - 2 * a)) v ≠ 0 := by
          rw [he_pow_eq]
          intro hz
          exact hv0 (hinj a h2a v hvdeg hz)
        by_contra hlt
        have hle : d + 1 ≤ N - 2 * a := by omega
        have hsplit : N - 2 * a = (N - 2 * a - (d + 1)) + (d + 1) := by omega
        rw [hsplit, pow_add, Module.End.mul_apply, hdv_zero, map_zero] at hne
        exact hne rfl
      · omega
    have ⟨w₀, hw₀⟩ : ∃ w₀, ((A.mulVecLin ^ d) v) w₀ ≠ 0 := by
      by_contra h; push Not at h; exact hdv_ne (funext h)
    let lam : (W → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun f => (((A.mulVecLin ^ d) v) w₀)⁻¹ * f w₀
        map_add' := fun f g => by simp [mul_add]
        map_smul' := fun c f => by simp; ring }
    have hlam1 : lam ((A.mulVecLin ^ d) v) = 1 := by
      simp [lam, hw₀]
    let P : (W → ℚ) →ₗ[ℚ] (W → ℚ) :=
      ∑ p ∈ Finset.range (d + 1),
        (lam.comp ((A.mulVecLin ^ (d - p)).comp (proj deg (a + p)))).smulRight ((A.mulVecLin ^ p) v)
    have hP_apply : ∀ f, P f = ∑ p ∈ Finset.range (d + 1),
        (lam ((A.mulVecLin ^ (d - p)) (proj deg (a + p) f))) • ((A.mulVecLin ^ p) v) := by
      intro f
      simp [P, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have hpowS : ∀ p, (A.mulVecLin ^ p) v ∈ S := by
      intro p
      induction p with
      | zero => simpa using hvS
      | succ p ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hS_inv _ ih
    have hP_mem : ∀ f ∈ S, P f ∈ S := by
      intro f _
      rw [hP_apply]
      exact Submodule.sum_mem S fun p _ => S.smul_mem _ (hpowS p)
    have hP_comm_proj : ∀ f k, proj deg k (P f) = P (proj deg k f) := by
      intro f k
      rw [hP_apply, hP_apply, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_smul]
      by_cases hk : k = a + p
      · subst hk
        have hproj_v : proj deg (a + p) ((A.mulVecLin ^ p) v) = (A.mulVecLin ^ p) v := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hx
          · rfl
          · exact (hdeg_pow deg A hstep p a v hvdeg x hx).symm
        have hproj_f : proj deg (a + p) (proj deg (a + p) f) = proj deg (a + p) f := by
          ext x; by_cases h : deg x = a + p <;> simp [proj, h]
        rw [hproj_v, hproj_f]
      · have hproj_v : proj deg k ((A.mulVecLin ^ p) v) = 0 := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hx
          · exact hdeg_pow deg A hstep p a v hvdeg x (by omega)
          · rfl
        have hproj_f : proj deg (a + p) (proj deg k f) = 0 := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
        rw [hproj_v, hproj_f, map_zero, map_zero, smul_zero, zero_smul]
    have hP_comm_e : ∀ f ∈ S, P (A.mulVecLin f) = A.mulVecLin (P f) := by
      intro f hfS
      rw [hP_apply, hP_apply, map_sum]
      rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
      have hterm0 : lam ((A.mulVecLin ^ (d - 0)) (proj deg (a + 0) (A.mulVecLin f))) •
          ((A.mulVecLin ^ 0) v) = 0 := by
        have hpa : proj deg a (A.mulVecLin f) = 0 := by
          cases ha : a with
          | zero => exact proj_zero_mulVec deg A hstep f
          | succ a' =>
            rw [proj_mulVec deg A hstep a' f, hmin a' (by omega) f hfS, map_zero]
        rw [Nat.add_zero, hpa, map_zero, map_zero, zero_smul]
      have hterm_last : A.mulVecLin (lam ((A.mulVecLin ^ (d - d)) (proj deg (a + d) f)) •
          ((A.mulVecLin ^ d) v)) = 0 := by
        rw [map_smul]
        have : A.mulVecLin ((A.mulVecLin ^ d) v) = (A.mulVecLin ^ (d + 1)) v := by
          rw [pow_succ']; rfl
        rw [this, hdv_zero, smul_zero]
      rw [hterm0, add_zero, hterm_last, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpd : p < d := Finset.mem_range.mp hp
      rw [map_smul]
      have hstep_v : A.mulVecLin ((A.mulVecLin ^ p) v) = (A.mulVecLin ^ (p + 1)) v := by
        rw [pow_succ']; rfl
      rw [hstep_v]
      congr 1
      have ha1 : a + (p + 1) = (a + p) + 1 := by omega
      rw [ha1, proj_mulVec deg A hstep (a + p) f]
      have hpow_l : (A.mulVecLin ^ (d - (p + 1))) (A.mulVecLin (proj deg (a + p) f)) =
          (A.mulVecLin ^ (d - p)) (proj deg (a + p) f) := by
        have hdp : d - p = (d - (p + 1)) + 1 := by omega
        rw [hdp, pow_succ]; rfl
      rw [hpow_l]
    have hPv : P v = v := by
      rw [hP_apply, Finset.sum_eq_single 0]
      · have hproj_v : proj deg a v = v := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hx
          · rfl
          · exact (hvdeg x hx).symm
        simp [hproj_v, hlam1]
      · intro p hp hne
        have hproj_v : proj deg (a + p) v = 0 := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hx
          · exact hvdeg x (by omega)
          · rfl
        simp [hproj_v]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos d))).elim
    have hP_idem : ∀ f, P (P f) = P f := by
      intro f
      rw [hP_apply f, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpd : p < d + 1 := Finset.mem_range.mp hp
      rw [map_smul]
      congr 1
      rw [hP_apply, Finset.sum_eq_single p]
      · have hproj_v : proj deg (a + p) ((A.mulVecLin ^ p) v) = (A.mulVecLin ^ p) v := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hx
          · rfl
          · exact (hdeg_pow deg A hstep p a v hvdeg x hx).symm
        rw [hproj_v]
        have hpow_sum : (A.mulVecLin ^ (d - p)) ((A.mulVecLin ^ p) v) = (A.mulVecLin ^ d) v := by
          rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow_sum, hlam1, one_smul]
      · intro q hq hne
        have hproj_v : proj deg (a + q) ((A.mulVecLin ^ p) v) = 0 := by
          ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hx
          · exact hdeg_pow deg A hstep p a v hvdeg x (by omega)
          · rfl
        simp [hproj_v]
      · intro h; exact (h hp).elim
    let U : Submodule ℚ (W → ℚ) := S ⊓ LinearMap.ker P
    have hU_le : U ≤ S := inf_le_left
    have hv_not_U : v ∉ U := by
      intro hvU
      have : P v = 0 := hvU.2
      rw [hPv] at this
      exact hv0 this
    have hU_lt : U < S := lt_of_le_of_ne hU_le (fun h => hv_not_U (h ▸ hvS))
    have hU_finrank : Module.finrank ℚ U < Module.finrank ℚ S :=
      Submodule.finrank_lt_finrank_of_lt hU_lt
    refine ⟨a, d, v, lam, P, U, hab, hvS, hv0, hvdeg, hdv_zero, hlam1, hP_apply, hP_mem,
      hP_comm_e, hP_comm_proj, hU_le, hU_finrank, ?_, ?_, ?_⟩
    · intro f hfS
      refine ⟨S.sub_mem hfS (hP_mem f hfS), ?_⟩
      change P (f - P f) = 0
      rw [map_sub, hP_idem, sub_self]
    · intro f hfU
      refine ⟨hS_inv f hfU.1, ?_⟩
      change P (A.mulVecLin f) = 0
      rw [hP_comm_e f hfU.1, hfU.2, map_zero]
    · intro f hfU k
      refine ⟨hS_gr f hfU.1 k, ?_⟩
      change P (proj deg k f) = 0
      rw [← hP_comm_proj, hfU.2, map_zero]
  -- Strong induction on finrank S₁ + finrank S₂
  have main_ind : ∀ n (S₁ : Submodule ℚ (W₁ → ℚ)) (S₂ : Submodule ℚ (W₂ → ℚ)),
      Module.finrank ℚ S₁ + Module.finrank ℚ S₂ = n →
      (∀ f ∈ S₁, e₁ f ∈ S₁) → (∀ f ∈ S₁, ∀ k, proj deg₁ k f ∈ S₁) →
      (∀ g ∈ S₂, e₂ g ∈ S₂) → (∀ g ∈ S₂, ∀ l, proj deg₂ l g ∈ S₂) →
      ∀ m, 2 * m < N₁ + N₂ → ∀ M : W₁ × W₂ → ℚ,
        (∀ y, (fun x => M (x, y)) ∈ S₁) →
        (∀ x, (fun y => M (x, y)) ∈ S₂) →
        (∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → M p = 0) →
        ((E₁ + E₂) ^ (N₁ + N₂ - 2 * m)) M = 0 →
        M = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S₁ S₂ hdim hS₁_inv hS₁_gr hS₂_inv hS₂_gr m hm M hM₁ hM₂ hMdeg hMzero
      by_cases hS₁_bot : S₁ = ⊥
      · ext ⟨x, y⟩
        have hx := hM₁ y
        rw [hS₁_bot, Submodule.mem_bot] at hx
        exact congrFun hx x
      by_cases hS₂_bot : S₂ = ⊥
      · ext ⟨x, y⟩
        have hy := hM₂ x
        rw [hS₂_bot, Submodule.mem_bot] at hy
        exact congrFun hy y
      obtain ⟨a₁, d₁, v₁, lam₁, P₁, U₁, hab₁, _, _, hv₁_deg, hv₁_zero, hlam₁_one,
        hP₁_app, hP₁_mem, hP₁_comm_e, hP₁_comm_proj, hU₁_le, hU₁_lt, hU₁_sub, hU₁_inv, hU₁_gr⟩ :=
        split_chain deg₁ N₁ hN₁ C₁ hstep₁ hinj₁ S₁ hS₁_inv hS₁_gr hS₁_bot
      obtain ⟨a₂, d₂, v₂, lam₂, P₂, U₂, hab₂, _, _, hv₂_deg, hv₂_zero, hlam₂_one,
        hP₂_app, hP₂_mem, hP₂_comm_e, hP₂_comm_proj, hU₂_le, hU₂_lt, hU₂_sub, hU₂_inv, hU₂_gr⟩ :=
        split_chain deg₂ N₂ hN₂ C₂ hstep₂ hinj₂ S₂ hS₂_inv hS₂_gr hS₂_bot
      -- Helper: lifting linear map on first/second coordinate commutes with E₁+E₂
      let lift₁ : ((W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ)) →ₗ[ℚ] ((W₁ × W₂ → ℚ) →ₗ[ℚ] (W₁ × W₂ → ℚ)) :=
        { toFun := fun T =>
            { toFun := fun A p => T (fun x => A (x, p.2)) p.1
              map_add' := fun A B => by ext ⟨x, y⟩; exact congrFun (T.map_add _ _) x
              map_smul' := fun c A => by ext ⟨x, y⟩; exact congrFun (T.map_smul c _) x }
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let lift₂ : ((W₂ → ℚ) →ₗ[ℚ] (W₂ → ℚ)) →ₗ[ℚ] ((W₁ × W₂ → ℚ) →ₗ[ℚ] (W₁ × W₂ → ℚ)) :=
        { toFun := fun T =>
            { toFun := fun A p => T (fun y => A (p.1, y)) p.2
              map_add' := fun A B => by ext ⟨x, y⟩; exact congrFun (T.map_add _ _) y
              map_smul' := fun c A => by ext ⟨x, y⟩; exact congrFun (T.map_smul c _) y }
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      -- Any linear map T : (W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ) preserves S₂ in 2nd coordinate and commutes with E₂
      have hlin₁_eq : ∀ (T : (W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ)) (f : W₁ → ℚ),
          T f = ∑ z : W₁, f z • T (Pi.single z 1) := by
        intro T f
        conv_lhs =>
          rw [show f = ∑ z : W₁, f z • Pi.single z (1 : ℚ) by
            ext x; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun z _ => map_smul T _ _
      have hlin₂_eq : ∀ (T : (W₂ → ℚ) →ₗ[ℚ] (W₂ → ℚ)) (g : W₂ → ℚ),
          T g = ∑ z : W₂, g z • T (Pi.single z 1) := by
        intro T g
        conv_lhs =>
          rw [show g = ∑ z : W₂, g z • Pi.single z (1 : ℚ) by
            ext y; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun z _ => map_smul T _ _
      have hlift₁_S₂ : ∀ (T : (W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ)) (A : W₁ × W₂ → ℚ),
          (∀ x, (fun y => A (x, y)) ∈ S₂) → ∀ x, (fun y => lift₁ T A (x, y)) ∈ S₂ := by
        intro T A hA₂ x
        have heq : (fun y => lift₁ T A (x, y)) =
            ∑ z : W₁, (T (Pi.single z 1) x) • (fun y => A (z, y)) := by
          ext y
          simp only [lift₁, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hlin₁_eq T (fun z => A (z, y)), Finset.sum_apply]
          refine Finset.sum_congr rfl fun z _ => by simp [mul_comm]
        rw [heq]
        exact Submodule.sum_mem S₂ fun z _ => S₂.smul_mem _ (hA₂ z)
      have hlift₂_S₁ : ∀ (T : (W₂ → ℚ) →ₗ[ℚ] (W₂ → ℚ)) (A : W₁ × W₂ → ℚ),
          (∀ y, (fun x => A (x, y)) ∈ S₁) → ∀ y, (fun x => lift₂ T A (x, y)) ∈ S₁ := by
        intro T A hA₁ y
        have heq : (fun x => lift₂ T A (x, y)) =
            ∑ z : W₂, (T (Pi.single z 1) y) • (fun x => A (x, z)) := by
          ext x
          simp only [lift₂, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hlin₂_eq T (fun z => A (x, z)), Finset.sum_apply]
          refine Finset.sum_congr rfl fun z _ => by simp [mul_comm]
        rw [heq]
        exact Submodule.sum_mem S₁ fun z _ => S₁.smul_mem _ (hA₁ z)
      have hlift₁_comm_E₂ : ∀ (T : (W₁ → ℚ) →ₗ[ℚ] (W₁ → ℚ)) (A : W₁ × W₂ → ℚ),
          lift₁ T (E₂ A) = E₂ (lift₁ T A) := by
        intro T A
        ext ⟨x, y⟩
        simp only [lift₁, E₂, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hlin₁_eq T (fun z => e₂ (fun w => A (z, w)) y), Finset.sum_apply]
        have hrhs : (fun w => T (fun z => A (z, w)) x) =
            ∑ z : W₁, (T (Pi.single z 1) x) • (fun w => A (z, w)) := by
          ext w
          rw [hlin₁_eq T (fun z => A (z, w)), Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun z _ => by simp [mul_comm]
        rw [hrhs, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun z _ => by simp [map_smul, mul_comm]
      have hlift₂_comm_E₁ : ∀ (T : (W₂ → ℚ) →ₗ[ℚ] (W₂ → ℚ)) (A : W₁ × W₂ → ℚ),
          lift₂ T (E₁ A) = E₁ (lift₂ T A) := by
        intro T A
        ext ⟨x, y⟩
        simp only [lift₂, E₁, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hlin₂_eq T (fun z => e₁ (fun w => A (w, z)) x), Finset.sum_apply]
        have hrhs : (fun w => T (fun z => A (w, z)) y) =
            ∑ z : W₂, (T (Pi.single z 1) y) • (fun w => A (w, z)) := by
          ext w
          rw [hlin₂_eq T (fun z => A (w, z)), Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun z _ => by simp [mul_comm]
        rw [hrhs, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun z _ => by simp [map_smul, mul_comm]
      have hE_pres : ∀ A : W₁ × W₂ → ℚ,
          (∀ y, (fun x => A (x, y)) ∈ S₁) → (∀ x, (fun y => A (x, y)) ∈ S₂) →
          (∀ y, (fun x => (E₁ + E₂) A (x, y)) ∈ S₁) ∧ (∀ x, (fun y => (E₁ + E₂) A (x, y)) ∈ S₂) := by
        intro A hA₁ hA₂
        constructor
        · intro y
          have : (fun x => (E₁ + E₂) A (x, y)) = e₁ (fun x => A (x, y)) + (fun x => lift₂ e₂ A (x, y)) := rfl
          rw [this]
          exact S₁.add_mem (hS₁_inv _ (hA₁ y)) (hlift₂_S₁ e₂ A hA₁ y)
        · intro x
          have : (fun y => (E₁ + E₂) A (x, y)) = (fun y => lift₁ e₁ A (x, y)) + e₂ (fun y => A (x, y)) := rfl
          rw [this]
          exact S₂.add_mem (hlift₁_S₂ e₁ A hA₂ x) (hS₂_inv _ (hA₂ x))
      have hP₁_comm_pow : ∀ r (A : W₁ × W₂ → ℚ),
          (∀ y, (fun x => A (x, y)) ∈ S₁) → (∀ x, (fun y => A (x, y)) ∈ S₂) →
          lift₁ P₁ (((E₁ + E₂) ^ r) A) = ((E₁ + E₂) ^ r) (lift₁ P₁ A) := by
        intro r
        induction r with
        | zero => intro A _ _; rfl
        | succ r ih =>
          intro A hA₁ hA₂
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih A hA₁ hA₂]
          have hpow_pres : ∀ k (B : W₁ × W₂ → ℚ),
              (∀ y, (fun x => B (x, y)) ∈ S₁) → (∀ x, (fun y => B (x, y)) ∈ S₂) →
              (∀ y, (fun x => ((E₁ + E₂) ^ k) B (x, y)) ∈ S₁) ∧
              (∀ x, (fun y => ((E₁ + E₂) ^ k) B (x, y)) ∈ S₂) := by
            intro k
            induction k with
            | zero => intro B h1 h2; exact ⟨h1, h2⟩
            | succ k ihk =>
              intro B h1 h2
              rw [pow_succ', Module.End.mul_apply]
              exact hE_pres _ (ihk B h1 h2).1 (ihk B h1 h2).2
          have hB₁ := (hpow_pres r A hA₁ hA₂).1
          set B := ((E₁ + E₂) ^ r) A
          rw [LinearMap.add_apply, map_add, LinearMap.add_apply, hlift₁_comm_E₂]
          congr 1
          ext ⟨x, y⟩
          exact congrFun (hP₁_comm_e (fun z => B (z, y)) (hB₁ y)) x
      have hP₂_comm_pow : ∀ r (A : W₁ × W₂ → ℚ),
          (∀ y, (fun x => A (x, y)) ∈ S₁) → (∀ x, (fun y => A (x, y)) ∈ S₂) →
          lift₂ P₂ (((E₁ + E₂) ^ r) A) = ((E₁ + E₂) ^ r) (lift₂ P₂ A) := by
        intro r
        induction r with
        | zero => intro A _ _; rfl
        | succ r ih =>
          intro A hA₁ hA₂
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih A hA₁ hA₂]
          have hpow_pres : ∀ k (B : W₁ × W₂ → ℚ),
              (∀ y, (fun x => B (x, y)) ∈ S₁) → (∀ x, (fun y => B (x, y)) ∈ S₂) →
              (∀ y, (fun x => ((E₁ + E₂) ^ k) B (x, y)) ∈ S₁) ∧
              (∀ x, (fun y => ((E₁ + E₂) ^ k) B (x, y)) ∈ S₂) := by
            intro k
            induction k with
            | zero => intro B h1 h2; exact ⟨h1, h2⟩
            | succ k ihk =>
              intro B h1 h2
              rw [pow_succ', Module.End.mul_apply]
              exact hE_pres _ (ihk B h1 h2).1 (ihk B h1 h2).2
          have hB₂ := (hpow_pres r A hA₁ hA₂).2
          set B := ((E₁ + E₂) ^ r) A
          rw [LinearMap.add_apply, map_add, LinearMap.add_apply, hlift₂_comm_E₁]
          congr 1
          ext ⟨x, y⟩
          exact congrFun (hP₂_comm_e (fun z => B (x, z)) (hB₂ x)) y
      -- P₁ and P₂ preserve total-degree homogeneity
      have hP₁_deg : ∀ (A : W₁ × W₂ → ℚ), (∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → A p = 0) →
          ∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → lift₁ P₁ A p = 0 := by
        intro A hA ⟨x, y⟩ hne
        change P₁ (fun z => A (z, y)) x = 0
        have hproj : proj deg₁ (deg₁ x) (fun z => A (z, y)) = 0 := by
          ext z; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hz
          · exact hA (z, y) (by simpa only [hz] using hne)
          · rfl
        have := congrFun (hP₁_comm_proj (fun z => A (z, y)) (deg₁ x)) x
        rw [hproj, map_zero] at this
        simpa [proj] using this
      have hP₂_deg : ∀ (A : W₁ × W₂ → ℚ), (∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → A p = 0) →
          ∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → lift₂ P₂ A p = 0 := by
        intro A hA ⟨x, y⟩ hne
        change P₂ (fun z => A (x, z)) y = 0
        have hproj : proj deg₂ (deg₂ y) (fun z => A (x, z)) = 0 := by
          ext z; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hz
          · exact hA (x, z) (by simpa only [hz] using hne)
          · rfl
        have := congrFun (hP₂_comm_proj (fun z => A (x, z)) (deg₂ y)) y
        rw [hproj, map_zero] at this
        simpa [proj] using this
      -- Step 1: M = lift₁ P₁ M by IH on (U₁, S₂)
      have hM_eq_P₁ : M = lift₁ P₁ M := by
        have hdiff : M - lift₁ P₁ M = 0 := by
          apply ih (Module.finrank ℚ U₁ + Module.finrank ℚ S₂) (by omega) U₁ S₂ rfl
            hU₁_inv hU₁_gr hS₂_inv hS₂_gr m hm (M - lift₁ P₁ M)
          · intro y; exact hU₁_sub (fun x => M (x, y)) (hM₁ y)
          · intro x; exact S₂.sub_mem (hM₂ x) (hlift₁_S₂ P₁ M hM₂ x)
          · intro p hne
            simp only [Pi.sub_apply]
            rw [hMdeg p hne, hP₁_deg M hMdeg p hne, sub_zero]
          · rw [map_sub, ← hP₁_comm_pow _ M hM₁ hM₂, hMzero, map_zero, sub_zero]
        exact sub_eq_zero.mp hdiff
      -- Step 2: M = lift₂ P₂ M by IH on (S₁, U₂)
      have hM_eq_P₂ : M = lift₂ P₂ M := by
        have hdiff : M - lift₂ P₂ M = 0 := by
          apply ih (Module.finrank ℚ S₁ + Module.finrank ℚ U₂) (by omega) S₁ U₂ rfl
            hS₁_inv hS₁_gr hU₂_inv hU₂_gr m hm (M - lift₂ P₂ M)
          · intro y; exact S₁.sub_mem (hM₁ y) (hlift₂_S₁ P₂ M hM₁ y)
          · intro x; exact hU₂_sub (fun y => M (x, y)) (hM₂ x)
          · intro p hne
            simp only [Pi.sub_apply]
            rw [hMdeg p hne, hP₂_deg M hMdeg p hne, sub_zero]
          · rw [map_sub, ← hP₂_comm_pow _ M hM₁ hM₂, hMzero, map_zero, sub_zero]
        exact sub_eq_zero.mp hdiff
      -- Step 3: Expand M = lift₂ P₂ (lift₁ P₁ M) in chain basis
      let α : ℕ × ℕ → ℚ := fun pq =>
        if pq.1 ≤ d₁ ∧ pq.2 ≤ d₂ then
          lam₂ ((e₂ ^ (d₂ - pq.2)) (proj deg₂ (a₂ + pq.2)
            (fun y => lam₁ ((e₁ ^ (d₁ - pq.1)) (proj deg₁ (a₁ + pq.1) (fun x => M (x, y)))))))
        else 0
      let build : (ℕ × ℕ → ℚ) → (W₁ × W₂ → ℚ) := fun β xy =>
        ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
          β (p, q) * ((e₁ ^ p) v₁ xy.1) * ((e₂ ^ q) v₂ xy.2)
      have hM_build : M = build α := by
        ext ⟨x, y⟩
        conv_lhs => rw [hM_eq_P₂, hM_eq_P₁]
        change P₂ (fun y' => P₁ (fun x' => M (x', y')) x) y = _
        have hinner : (fun y' => P₁ (fun x' => M (x', y')) x) =
            ∑ p ∈ Finset.range (d₁ + 1),
              (((e₁ ^ p) v₁ x)) •
                (fun y' => lam₁ ((e₁ ^ (d₁ - p)) (proj deg₁ (a₁ + p) (fun x' => M (x', y'))))) := by
          ext y'
          rw [hP₁_app, Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun p _ => by simp [mul_comm, e₁]
        rw [hinner, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hP₂_app, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : q ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        simp only [α, hp', hq', and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        ring
      -- Define chain operator eOp
      let eOp : (ℕ × ℕ → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ) :=
        { toFun := fun β pq =>
            if pq.1 ≤ d₁ ∧ pq.2 ≤ d₂ then
              (if 0 < pq.1 then β (pq.1 - 1, pq.2) else 0) +
              (if 0 < pq.2 then β (pq.1, pq.2 - 1) else 0)
            else 0
          map_add' := fun β₁ β₂ => by
            ext ⟨p, q⟩; simp only [Pi.add_apply]; split_ifs <;> ring
          map_smul' := fun c β => by
            ext ⟨p, q⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
      have hbuild_E : ∀ β, (E₁ + E₂) (build β) = build (eOp β) := by
        intro β
        ext ⟨x, y⟩
        simp only [LinearMap.add_apply, Pi.add_apply, E₁, E₂, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : e₁ (fun x' => build β (x', y)) x =
            ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
              (if 0 < p then β (p - 1, q) else 0) * ((e₁ ^ p) v₁ x) * ((e₂ ^ q) v₂ y) := by
          have hf : (fun x' => build β (x', y)) =
              ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
                (β (p, q) * ((e₂ ^ q) v₂ y)) • ((e₁ ^ p) v₁) := by
            ext x'; simp only [build, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [hf, map_sum, Finset.sum_apply]
          simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_range_succ _ d₁, Finset.sum_range_succ' _ d₁]
          have hlast : ∑ q ∈ Finset.range (d₂ + 1),
              β (d₁, q) * (e₂ ^ q) v₂ y * e₁ ((e₁ ^ d₁) v₁) x = 0 := by
            apply Finset.sum_eq_zero; intro q _
            have : e₁ ((e₁ ^ d₁) v₁) = (e₁ ^ (d₁ + 1)) v₁ := by rw [pow_succ']; rfl
            rw [this, hv₁_zero]; simp
          have hzero0 : ∑ q ∈ Finset.range (d₂ + 1),
              (if 0 < 0 then β (0 - 1, q) else 0) * (e₁ ^ 0) v₁ x * (e₂ ^ q) v₂ y = 0 := by simp
          rw [hlast, add_zero, hzero0, add_zero]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hstep : e₁ ((e₁ ^ p) v₁) = (e₁ ^ (p + 1)) v₁ := by rw [pow_succ']; rfl
          rw [hstep, if_pos (Nat.succ_pos p)]
          simp only [Nat.add_sub_cancel]
          ring
        have h2 : e₂ (fun y' => build β (x, y')) y =
            ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
              (if 0 < q then β (p, q - 1) else 0) * ((e₁ ^ p) v₁ x) * ((e₂ ^ q) v₂ y) := by
          have hf : (fun y' => build β (x, y')) =
              ∑ p ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₂ + 1),
                (β (p, q) * ((e₁ ^ p) v₁ x)) • ((e₂ ^ q) v₂) := by
            ext y'; simp only [build, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

          rw [hf, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_sum, Finset.sum_apply]
          simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_range_succ _ d₂, Finset.sum_range_succ' _ d₂]
          have hlast : β (p, d₂) * (e₁ ^ p) v₁ x * e₂ ((e₂ ^ d₂) v₂) y = 0 := by
            have : e₂ ((e₂ ^ d₂) v₂) = (e₂ ^ (d₂ + 1)) v₂ := by rw [pow_succ']; rfl
            rw [this, hv₂_zero]; simp
          have hzero0 : (if 0 < 0 then β (p, 0 - 1) else 0) * (e₁ ^ p) v₁ x * (e₂ ^ 0) v₂ y = 0 := by simp
          rw [hlast, add_zero, hzero0, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hstep : e₂ ((e₂ ^ q) v₂) = (e₂ ^ (q + 1)) v₂ := by rw [pow_succ']; rfl
          rw [hstep, if_pos (Nat.succ_pos q)]
          simp only [Nat.add_sub_cancel]

        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : q ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        simp only [eOp, LinearMap.coe_mk, AddHom.coe_mk, hp', hq', and_self, ↓reduceIte]
        ring
      have hbuild_pow : ∀ r β, ((E₁ + E₂) ^ r) (build β) = build ((eOp ^ r) β) := by
        intro r
        induction r with
        | zero => intro β; rfl
        | succ r ih =>
          intro β
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hbuild_E]
      -- Extract coefficient from build β = 0
      have hbuild_inj : ∀ β, (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
          build β = 0 → β = 0 := by
        intro β hβs hbz
        ext ⟨p, q⟩
        by_cases hpq : p ≤ d₁ ∧ q ≤ d₂
        · rcases hpq with ⟨hp, hq⟩
          have hstep1 : ∀ y, lam₁ ((e₁ ^ (d₁ - p)) (proj deg₁ (a₁ + p) (fun x => build β (x, y)))) =
              ∑ q' ∈ Finset.range (d₂ + 1), β (p, q') * ((e₂ ^ q') v₂ y) := by
            intro y
            have hf : (fun x => build β (x, y)) =
                ∑ p' ∈ Finset.range (d₁ + 1),
                  (∑ q' ∈ Finset.range (d₂ + 1), β (p', q') * ((e₂ ^ q') v₂ y)) • ((e₁ ^ p') v₁) := by
              ext x; simp only [build, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun p' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q' _ => by ring
            rw [hf, map_sum, map_sum, map_sum, Finset.sum_eq_single p]
            · rw [map_smul, map_smul, map_smul]
              have hproj_v : proj deg₁ (a₁ + p) ((e₁ ^ p) v₁) = (e₁ ^ p) v₁ := by
                ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hx
                · rfl
                · exact (hdeg_pow deg₁ C₁ hstep₁ p a₁ v₁ hv₁_deg x hx).symm
              rw [hproj_v]
              have hpow : (e₁ ^ (d₁ - p)) ((e₁ ^ p) v₁) = (e₁ ^ d₁) v₁ := by
                rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hp]
              rw [hpow, hlam₁_one]; simp
            · intro p' _ hne
              rw [map_smul, map_smul, map_smul]
              have hproj_v : proj deg₁ (a₁ + p) ((e₁ ^ p') v₁) = 0 := by
                ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
                split_ifs with hx
                · exact hdeg_pow deg₁ C₁ hstep₁ p' a₁ v₁ hv₁_deg x (by omega)
                · rfl
              rw [hproj_v, map_zero, map_zero, smul_zero]
            · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).elim
          have hzero_y : (fun y => ∑ q' ∈ Finset.range (d₂ + 1), β (p, q') * ((e₂ ^ q') v₂ y)) = 0 := by
            ext y
            rw [← hstep1 y, hbz]
            change lam₁ ((e₁ ^ (d₁ - p)) (proj deg₁ (a₁ + p) 0)) = 0; simp
          have hstep2 : lam₂ ((e₂ ^ (d₂ - q)) (proj deg₂ (a₂ + q)
              (fun y => ∑ q' ∈ Finset.range (d₂ + 1), β (p, q') * ((e₂ ^ q') v₂ y)))) = β (p, q) := by
            have hg : (fun y => ∑ q' ∈ Finset.range (d₂ + 1), β (p, q') * ((e₂ ^ q') v₂ y)) =
                ∑ q' ∈ Finset.range (d₂ + 1), β (p, q') • ((e₂ ^ q') v₂) := by
              ext y; simp [Finset.sum_apply]
            rw [hg, map_sum, map_sum, map_sum, Finset.sum_eq_single q]
            · rw [map_smul, map_smul, map_smul]
              have hproj_v : proj deg₂ (a₂ + q) ((e₂ ^ q) v₂) = (e₂ ^ q) v₂ := by
                ext y; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hy
                · rfl
                · exact (hdeg_pow deg₂ C₂ hstep₂ q a₂ v₂ hv₂_deg y hy).symm
              rw [hproj_v]
              have hpow : (e₂ ^ (d₂ - q)) ((e₂ ^ q) v₂) = (e₂ ^ d₂) v₂ := by
                rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hq]
              rw [hpow, hlam₂_one]; simp
            · intro q' _ hne
              rw [map_smul, map_smul, map_smul]
              have hproj_v : proj deg₂ (a₂ + q) ((e₂ ^ q') v₂) = 0 := by
                ext y; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
                split_ifs with hy
                · exact hdeg_pow deg₂ C₂ hstep₂ q' a₂ v₂ hv₂_deg y (by omega)
                · rfl
              rw [hproj_v, map_zero, map_zero, smul_zero]
            · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))).elim
          rw [← hstep2, hzero_y, map_zero, map_zero, map_zero]; rfl
        · exact hβs p q hpq
      -- Check α support and degree
      have hα_supp : ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → α (p, q) = 0 := by
        intro p q h; simp [α, h]
      have hα_deg_raw : ∀ p q, (a₁ + p) + (a₂ + q) ≠ m → α (p, q) = 0 := by
        intro p q hne
        simp only [α]
        split_ifs with hpq
        · have hproj_zero : proj deg₂ (a₂ + q)
              (fun y => lam₁ ((e₁ ^ (d₁ - p)) (proj deg₁ (a₁ + p) (fun x => M (x, y))))) = 0 := by
            ext y; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            split_ifs with hy
            · have hx0 : proj deg₁ (a₁ + p) (fun x => M (x, y)) = 0 := by
                ext x; simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
                split_ifs with hx
                · exact hMdeg (x, y) (by simpa only [hx, hy] using hne)
                · rfl
              change lam₁ ((e₁ ^ (d₁ - p)) (proj deg₁ (a₁ + p) (fun x => M (x, y)))) = 0; rw [hx0, map_zero, map_zero]
            · rfl
          rw [hproj_zero, map_zero, map_zero]
        · rfl
      have hα_zero : α = 0 := by
        by_cases hma : m < a₁ + a₂
        · ext ⟨p, q⟩
          exact hα_deg_raw p q (by omega)
        · set s := m - (a₁ + a₂)
          have hs_eq : a₁ + a₂ + s = m := by omega
          have hs_le : 2 * s ≤ d₁ + d₂ := by omega
          have hα_deg : ∀ p q, p + q ≠ s → α (p, q) = 0 := by
            intro p q hne; exact hα_deg_raw p q (by omega)
          have heOp_pow_supp : ∀ r β, (∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → β (p, q) = 0) →
              ∀ p q, ¬ (p ≤ d₁ ∧ q ≤ d₂) → (eOp ^ r) β (p, q) = 0 := by
            intro r
            induction r with
            | zero => intro β h; exact h
            | succ r ihr =>
              intro β h p q hnpq
              rw [pow_succ', Module.End.mul_apply]
              simp [eOp, hnpq]
          have hpow_α : (eOp ^ (N₁ + N₂ - 2 * m)) α = 0 := by
            apply hbuild_inj _ (heOp_pow_supp _ α hα_supp)
            rw [← hbuild_pow, ← hM_build, hMzero]
          have hr_le : N₁ + N₂ - 2 * m ≤ d₁ + d₂ - 2 * s := by omega
          have hpow_full : (eOp ^ (d₁ + d₂ - 2 * s)) α = 0 := by
            have hsplit : d₁ + d₂ - 2 * s = (d₁ + d₂ - 2 * s - (N₁ + N₂ - 2 * m)) + (N₁ + N₂ - 2 * m) := by omega
            rw [hsplit, pow_add, Module.End.mul_apply, hpow_α, map_zero]
          exact chain_pair_injective d₁ d₂ eOp (fun _ _ _ => rfl) s hs_le α hα_supp hα_deg hpow_full
      rw [hM_build, hα_zero]
      ext ⟨x, y⟩
      simp [build]
  intro m hm v hvdeg hvzero
  rw [hpow_C] at hvzero
  exact main_ind (Module.finrank ℚ (⊤ : Submodule ℚ (W₁ → ℚ)) +
      Module.finrank ℚ (⊤ : Submodule ℚ (W₂ → ℚ))) ⊤ ⊤ rfl
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    m hm v (fun _ => trivial) (fun _ => trivial) hvdeg hvzero

open Classical in
/-- Unconditional `i = 0` instance of `H2` (adapted from `opencode:ecf562e0`,
`ag_ecf562e0/Probe_mo260020_i0.lean`): with unit weights `c ≡ 1`, any reduced word for a
maximal-length element gives a positive path count, so the `1 × 1` Gram determinant equals the
positive sum of squares `D` modulo any prime `p > D`. -/
private theorem h2_i0
    (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W)
    (_hN : 2 * 0 < Finset.univ.sup cs.length) :
    ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
      let N := Finset.univ.sup cs.length
      let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1
          then (c s : ZMod p) else 0
      let A := (C ^ (N - 2 * 0)).submatrix
        (Subtype.val : {w : W // cs.length w = N - 0} → W)
        (Subtype.val : {w : W // cs.length w = 0} → W)
      (Aᵀ * A).det ≠ 0 := by
  let N := Finset.univ.sup cs.length
  let coverNat : Matrix W W ℕ := Matrix.of fun x y =>
    ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then 1 else 0
  have coverNat_pos_of_step : ∀ {x y : W} {s : B},
      cs.simple s * y = x → cs.length x = cs.length y + 1 → 0 < coverNat x y := by
    intro x y s hxy hlen
    change 0 < ∑ t, if cs.simple t * y = x ∧ cs.length x = cs.length y + 1 then 1 else 0
    refine Finset.sum_pos' (fun t _ => Nat.zero_le _) ?_
    exact ⟨s, Finset.mem_univ s, by simp [hxy, hlen]⟩
  obtain ⟨w0, -, hw0_eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty cs.length
  have hw0len : cs.length w0 = N := hw0_eq.symm
  obtain ⟨ω, hωred, hωprod⟩ := cs.exists_isReduced w0
  have hωlen : ω.length = N := by rw [← hωred.eq, ← hωprod, hw0len]
  let xseq : ℕ → W := fun k => cs.wordProd (ω.take k).reverse
  have hxlen : ∀ k ≤ ω.length, cs.length (xseq k) = k := by
    intro k hk
    have hlen := (hωred.take k).reverse.eq
    rw [List.length_reverse, List.length_take, Nat.min_eq_left hk] at hlen
    exact hlen
  have hpath : ∀ k ≤ ω.length, 0 < (coverNat ^ k) (xseq k) 1 := by
    intro k
    induction k with
    | zero => intro _; simp [xseq]
    | succ k ih =>
      intro hk
      have hklt : k < ω.length := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hklt)
      let s : B := ω[k]
      have hsplit : ω.take (k + 1) = ω.take k ++ [s] := (List.take_concat_get' ω k hklt).symm
      have hxstep : xseq (k + 1) = cs.simple s * xseq k := by
        dsimp only [xseq]
        rw [hsplit, List.reverse_append]
        simp [s, cs.wordProd_cons]
      have hstep : 0 < coverNat (xseq (k + 1)) (xseq k) :=
        coverNat_pos_of_step hxstep.symm (by rw [hxlen (k + 1) hk, hxlen k (Nat.le_of_lt hklt)])
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun z _ => Nat.zero_le _) ?_
      exact ⟨xseq k, Finset.mem_univ _, Nat.mul_pos hstep hprev⟩
  let xmax : W := xseq ω.length
  have hxmaxlen : cs.length xmax = N := (hxlen ω.length le_rfl).trans hωlen
  have hxmaxpos : 0 < (coverNat ^ N) xmax 1 := by
    simpa [xmax, hωlen] using hpath ω.length le_rfl
  let Aℕ : Matrix {w : W // cs.length w = N} {w : W // cs.length w = 0} ℕ :=
    (coverNat ^ N).submatrix Subtype.val Subtype.val
  let one0 : {w : W // cs.length w = 0} := ⟨(1 : W), by simp⟩
  let D : ℕ := ∑ x : {w : W // cs.length w = N}, (Aℕ x one0) ^ 2
  have _ : Subsingleton {w : W // cs.length w = 0} :=
    ⟨fun a b => Subtype.ext ((cs.length_eq_zero_iff.mp a.2).trans (cs.length_eq_zero_iff.mp b.2).symm)⟩
  have hDpos : 0 < D := by
    let xsub : {w : W // cs.length w = N} := ⟨xmax, hxmaxlen⟩
    exact Finset.sum_pos' (fun x _ => Nat.zero_le _) ⟨xsub, Finset.mem_univ _, pow_pos hxmaxpos 2⟩
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (D + 1)
  refine ⟨fun _ => 1, p, hpprime, ?_⟩
  let CZ : Matrix W W (ZMod p) := Matrix.of fun x y =>
    ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then ((1 : ℕ) : ZMod p) else 0
  let AZ := (CZ ^ N).submatrix
    (Subtype.val : {w : W // cs.length w = N} → W)
    (Subtype.val : {w : W // cs.length w = 0} → W)
  change (AZᵀ * AZ).det ≠ 0
  have hmapC : CZ = coverNat.map (Nat.castRingHom (ZMod p)) := by
    ext x y
    simp only [CZ, coverNat, Matrix.map_apply, Matrix.of_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have hpow : CZ ^ N = (coverNat ^ N).map (Nat.castRingHom (ZMod p)) := by
    rw [hmapC]
    change ((Nat.castRingHom (ZMod p)).mapMatrix coverNat) ^ N =
      (Nat.castRingHom (ZMod p)).mapMatrix (coverNat ^ N)
    rw [RingHom.map_pow]
  have hmapA : AZ = Aℕ.map (Nat.castRingHom (ZMod p)) := by
    ext x y
    simpa [AZ, Aℕ, Matrix.map_apply] using congrFun (congrFun hpow x.1) y.1
  have hdet_eq : (AZᵀ * AZ).det = (D : ZMod p) := by
    rw [Matrix.det_eq_elem_of_subsingleton _ one0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hsum : (∑ x : {w : W // cs.length w = N}, AZ x one0 * AZ x one0) =
        ∑ x : {w : W // cs.length w = N}, ((Aℕ x one0 : ℕ) : ZMod p) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : AZ x one0 = ((Aℕ x one0 : ℕ) : ZMod p) := by
        simpa using congrFun (congrFun hmapA x) one0
      rw [hx, sq]
    rw [hsum]
    dsimp only [D]
    push_cast
    rfl
  rw [hdet_eq]
  intro hzero
  have hdvd : p ∣ D := (ZMod.natCast_eq_zero_iff D p).mp hzero
  have hle : p ≤ D := Nat.le_of_dvd hDpos hdvd
  omega

open Classical in
/-- Rank-2 case (`Fintype.card B = 2`, `1 ≤ i`, `2 * i < N`) via the 2-regular Cayley-graph
ascending-arc parity argument (`c ≡ 1`, `p = 2`). -/
private theorem h2_rank2
    (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (hcard : Fintype.card B = 2)
    (i : ℕ) (hi : 2 * i < Finset.univ.sup cs.length) (hi1 : 1 ≤ i) :
    ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
      let N := Finset.univ.sup cs.length
      let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
      let A := (C ^ (N - 2 * i)).submatrix
        (Subtype.val : {w : W // cs.length w = N - i} → W)
        (Subtype.val : {w : W // cs.length w = i} → W)
      (Aᵀ * A).det ≠ 0 := by
  let N := Finset.univ.sup cs.length
  obtain ⟨s₀, s₁, hsne, hB_eq⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card = 2 from hcard)
  have hB_mem : ∀ s : B, s = s₀ ∨ s = s₁ := by
    intro s
    have : s ∈ ({s₀, s₁} : Finset B) := by rw [← hB_eq]; exact Finset.mem_univ s
    simpa using this
  -- If cs.simple s₀ = cs.simple s₁, then every element has length ≤ 1, contradicting 2 ≤ N.
  have hsim_ne : cs.simple s₀ ≠ cs.simple s₁ := by
    intro hseq
    have hall : ∀ w : W, w = 1 ∨ w = cs.simple s₀ := by
      intro w
      refine cs.simple_induction_left (p := fun u => u = 1 ∨ u = cs.simple s₀) w (Or.inl rfl) ?_
      intro u s ih
      have hs : cs.simple s = cs.simple s₀ := by
        rcases hB_mem s with rfl | rfl
        · rfl
        · exact hseq.symm
      rw [hs]
      rcases ih with rfl | rfl
      · exact Or.inr (mul_one _)
      · exact Or.inl (cs.simple_mul_simple_self s₀)
    have hN1 : N ≤ 1 := by
      apply Finset.sup_le
      intro w _
      rcases hall w with rfl | rfl
      · simp
      · simp
    omega
  have hsim_inj : Function.Injective cs.simple := by
    intro a b hab
    rcases hB_mem a with rfl | rfl <;> rcases hB_mem b with rfl | rfl
    · rfl
    · exact (hsim_ne hab).elim
    · exact (hsim_ne hab.symm).elim
    · rfl
  let L (k : ℕ) : Finset W := Finset.univ.filter fun w => cs.length w = k
  let Up (k : ℕ) : Finset (W × B) :=
    Finset.univ.filter fun p => cs.length p.1 = k ∧ cs.length (cs.simple p.2 * p.1) = k + 1
  let Dn (k : ℕ) : Finset (W × B) :=
    Finset.univ.filter fun p => cs.length p.1 = k ∧ cs.length (cs.simple p.2 * p.1) + 1 = k
  have hUp_add_Dn : ∀ k, (Up k).card + (Dn k).card = 2 * (L k).card := by
    intro k
    have hdisj : Disjoint (Up k) (Dn k) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hp2).2.2
      omega
    have hunion : Up k ∪ Dn k = L k ×ˢ (Finset.univ : Finset B) := by
      ext ⟨w, s⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Up, Dn, L]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact ⟨h1, trivial⟩
      · rintro ⟨hw, _⟩
        rcases cs.length_simple_mul w s with hup | hdn
        · exact Or.inl ⟨hw, by omega⟩
        · exact Or.inr ⟨hw, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product, Finset.card_univ, hcard]
    ring
  have hDn_succ : ∀ k, (Dn (k + 1)).card = (Up k).card := by
    intro k
    refine Finset.card_bij (fun p _ => (cs.simple p.2 * p.1, p.2)) ?_ ?_ ?_
    · intro ⟨w, s⟩ hp
      simp only [Dn, Up, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by omega, ?_⟩
      rw [cs.simple_mul_simple_cancel_left]
      exact hp.1
    · intro ⟨w₁, s₁⟩ _ ⟨w₂, s₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hw, rfl⟩
      have : w₁ = w₂ := by
        calc w₁ = cs.simple s₁ * (cs.simple s₁ * w₁) := (cs.simple_mul_simple_cancel_left _).symm
          _ = cs.simple s₁ * (cs.simple s₁ * w₂) := by rw [hw]
          _ = w₂ := cs.simple_mul_simple_cancel_left _
      exact Prod.ext this rfl
    · intro ⟨w, s⟩ hp
      simp only [Up, Dn, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨(cs.simple s * w, s), ⟨hp.2, ?_⟩, ?_⟩
      · rw [cs.simple_mul_simple_cancel_left]; omega
      · ext
        · exact cs.simple_mul_simple_cancel_left s
        · rfl
  have hUp0 : (Up 0).card = 2 := by
    have hDn0 : Dn 0 = ∅ := by
      ext ⟨w, s⟩; simp [Dn]
    have hL0 : (L 0).card = 1 := by
      have : L 0 = {1} := by
        ext w; simp [L, cs.length_eq_zero_iff]
      rw [this]; simp
    have h0 := hUp_add_Dn 0
    rw [hDn0, Finset.card_empty, add_zero, hL0] at h0
    omega
  have hUp_even : ∀ k, Even (Up k).card := by
    intro k
    induction k with
    | zero => rw [hUp0]; exact ⟨1, rfl⟩
    | succ k ih =>
      have h1 := hUp_add_Dn (k + 1)
      rw [hDn_succ k] at h1
      rcases ih with ⟨m, hm⟩
      refine ⟨(L (k + 1)).card - m, ?_⟩
      omega
  have hL_le_Dn : ∀ k, 1 ≤ k → (L k).card ≤ (Dn k).card := by
    intro k hk
    have hsurj : (L k) ⊆ (Dn k).image Prod.fst := by
      intro w hw
      have hwk : cs.length w = k := (Finset.mem_filter.mp hw).2
      have hwne : w ≠ 1 := by
        intro h1; subst h1; simp at hwk; omega
      obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hwne
      have hsl : cs.length (cs.simple s * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hs
      refine Finset.mem_image.mpr ⟨(w, s), ?_, rfl⟩
      simp [Dn, hwk, hsl]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hUp_pos : ∀ k < N, 0 < (Up k).card := by
    intro k hk
    obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty cs.length
    have hw₀len : cs.length w₀ = N := hw₀.symm
    obtain ⟨ω, hωr, hωp⟩ := cs.exists_isReduced w₀
    have hωlen : ω.length = N := by rw [← hωr.eq, ← hωp, hw₀len]
    let u := cs.wordProd (ω.take k).reverse
    let s := ω[k]'(by omega)
    have hulen : cs.length u = k := by
      have h1 := (hωr.take k).reverse.eq
      rw [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    have hsu : cs.simple s * u = cs.wordProd (ω.take (k + 1)).reverse := by
      have hsplit : ω.take (k + 1) = ω.take k ++ [s] := (List.take_concat_get' ω k (by omega)).symm
      rw [hsplit, List.reverse_append]
      simp [u, cs.wordProd_cons]
    have hsulen : cs.length (cs.simple s * u) = k + 1 := by
      rw [hsu]
      have h1 := (hωr.take (k + 1)).reverse.eq
      rw [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    exact Finset.card_pos.mpr ⟨(u, s), by simp [Up, hulen, hsulen]⟩
  have hpinch : ∀ k < N, (Up k).card = 2 ∧ (1 ≤ k → (L k).card = 2) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hUp0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hprev := (ih (by omega)).1
      have hLle : (L (k + 1)).card ≤ 2 := by
        calc (L (k + 1)).card ≤ (Dn (k + 1)).card := hL_le_Dn (k + 1) (by omega)
          _ = (Up k).card := hDn_succ k
          _ = 2 := hprev
      have hUp_le_L : (Up (k + 1)).card ≤ (L (k + 1)).card := by
        have h1 := hUp_add_Dn (k + 1)
        have h2 := hL_le_Dn (k + 1) (by omega)
        omega
      have hpos := hUp_pos (k + 1) hk
      obtain ⟨m, hm⟩ := hUp_even (k + 1)
      have hUeq : (Up (k + 1)).card = 2 := by omega
      have hLeq : (L (k + 1)).card = 2 := by omega
      exact ⟨hUeq, fun _ => hLeq⟩
  -- For every 1 ≤ k < N, every w ∈ L k has a unique ascent in Up k, and for 1 ≤ k, k + 1 < N,
  -- the step block from L k to L (k + 1) at c ≡ 1 over ZMod 2 is a permutation matrix.
  refine ⟨fun _ => 1, 2, Nat.prime_two, ?_⟩
  intro N' C A
  have hNN' : N' = N := rfl
  have hblock_orth : ∀ k, 1 ≤ k → k + 1 < N →
      let Bk : Matrix {w : W // cs.length w = k + 1} {w : W // cs.length w = k} (ZMod 2) :=
        C.submatrix Subtype.val Subtype.val
      Bkᵀ * Bk = 1 := by
    intro k hk1 hkN Bk
    have hUp_card : (Up k).card = 2 := (hpinch k (by omega)).1
    have hLk_card : (L k).card = 2 := (hpinch k (by omega)).2 hk1
    have hDn_card : (Dn k).card = 2 := by
      have := hUp_add_Dn k; omega
    have hDn1_card : (Dn (k + 1)).card = 2 := by
      rw [hDn_succ k, hUp_card]
    have hLk1_card : (L (k + 1)).card = 2 := (hpinch (k + 1) hkN).2 (by omega)
    -- Every w ∈ L k has a unique ascent s
    have hex_up : ∀ w ∈ L k, ∃! s : B, (w, s) ∈ Up k := by
      have hfst_sub : (Dn k).image Prod.fst ⊆ L k := by
        intro w hw
        obtain ⟨⟨w', s⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
        simp only [Dn, L, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        exact hmem.1
      have hfst_eq : (Dn k).image Prod.fst = L k :=
        Finset.eq_of_subset_of_card_le hfst_sub (by
          have hsurj : L k ⊆ (Dn k).image Prod.fst := by
            intro w hw
            have hwk : cs.length w = k := (Finset.mem_filter.mp hw).2
            have hwne : w ≠ 1 := by intro h1; subst h1; simp at hwk; omega
            obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hwne
            exact Finset.mem_image.mpr ⟨(w, s), by simp [Dn, hwk, cs.isLeftDescent_iff.mp hs], rfl⟩
          exact Finset.card_le_card hsurj)
      have hdn_inj : Set.InjOn Prod.fst (Dn k : Set (W × B)) := by
        rw [← Finset.card_image_iff, hfst_eq, hLk_card, hDn_card]
      intro w hw
      have hwim : w ∈ (Dn k).image Prod.fst := hfst_eq.symm ▸ hw
      obtain ⟨⟨w', sd⟩, hdn, rfl⟩ := Finset.mem_image.mp hwim
      have hwk : cs.length w' = k := (Finset.mem_filter.mp hw).2
      -- The other generator su ≠ sd cannot be in Dn k, hence must be in Up k
      obtain ⟨su, hsune⟩ : ∃ su : B, su ≠ sd := by
        rcases hB_mem sd with rfl | rfl
        · exact ⟨s₁, hsne.symm⟩
        · exact ⟨s₀, hsne⟩
      have hnotdn : (w', su) ∉ Dn k := by
        intro hsu_dn
        have := hdn_inj hsu_dn hdn rfl
        exact hsune (congrArg Prod.snd this)
      have hsu_up : (w', su) ∈ Up k := by
        simp only [Up, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hwk, ?_⟩
        rcases cs.length_simple_mul w' su with h1 | h2
        · omega
        · exfalso; apply hnotdn; simp [Dn, hwk, h2]
      refine ⟨su, hsu_up, fun s hs => ?_⟩
      by_contra hsne_u
      have hseq_d : s = sd := by
        rcases hB_mem s with rfl | rfl <;> rcases hB_mem su with rfl | rfl <;>
          rcases hB_mem sd with rfl | rfl <;> tauto
      subst hseq_d
      have h1 := (Finset.mem_filter.mp hs).2.2
      have h2 := (Finset.mem_filter.mp hdn).2.2
      dsimp only at h1 h2
      omega
    -- Every x ∈ L (k + 1) has a unique descent, hence a unique y ∈ L k ascending to x
    have hdn1_inj : Set.InjOn Prod.fst (Dn (k + 1) : Set (W × B)) := by
      have hfst_eq : (Dn (k + 1)).image Prod.fst = L (k + 1) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨⟨x', s⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
          simp only [Dn, L, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          exact hmem.1
        · have hsurj : L (k + 1) ⊆ (Dn (k + 1)).image Prod.fst := by
            intro x hx
            have hxk : cs.length x = k + 1 := (Finset.mem_filter.mp hx).2
            have hxne : x ≠ 1 := by intro h1; subst h1; simp at hxk
            obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hxne
            have hsl := cs.isLeftDescent_iff.mp hs
            exact Finset.mem_image.mpr ⟨(x, s), by simp only [Dn, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxk, by omega⟩, rfl⟩
          exact Finset.card_le_card hsurj
      rw [← Finset.card_image_iff, hfst_eq, hLk1_card, hDn1_card]
    -- Compute (Bkᵀ * Bk) y₁ y₂ = ∑ x : level (k+1), C x y₁ * C x y₂
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Bk, Matrix.submatrix_apply]
    obtain ⟨s₁', hs₁'up, hs₁'uniq⟩ := hex_up y₁.1 (by simp [L, y₁.2])
    obtain ⟨s₂', hs₂'up, hs₂'uniq⟩ := hex_up y₂.1 (by simp [L, y₂.2])
    have hC_eval : ∀ (y : {w : W // cs.length w = k}) (sy : B),
        (y.1, sy) ∈ Up k → (∀ s, (y.1, s) ∈ Up k → s = sy) →
        ∀ x : {w : W // cs.length w = k + 1},
          C x.1 y.1 = if cs.simple sy * y.1 = x.1 then 1 else 0 := by
      intro y sy hsy_up hsy_uniq x
      simp only [C, Matrix.of_apply, Nat.cast_one]
      by_cases hx : cs.simple sy * y.1 = x.1
      · rw [if_pos hx, Finset.sum_eq_single sy]
        · simp [hx, x.2, y.2]
        · intro s _ hsne
          rw [if_neg]
          rintro ⟨hsmul, _⟩
          apply hsne
          exact hsim_inj (mul_right_cancel (hsmul.trans hx.symm))
        · intro h; exact (h (Finset.mem_univ sy)).elim
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro s _
        rw [if_neg]
        rintro ⟨hsmul, hlen⟩
        have hsup : (y.1, s) ∈ Up k := by
          simp only [Up, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y.2, by rw [hsmul, x.2]⟩
        have hs_eq := hsy_uniq s hsup
        subst hs_eq
        exact hx hsmul
    have hsum_eval : (∑ x : {w : W // cs.length w = k + 1}, C x.1 y₁.1 * C x.1 y₂.1) =
        if cs.simple s₁' * y₁.1 = cs.simple s₂' * y₂.1 then 1 else 0 := by
      have hx₁len : cs.length (cs.simple s₁' * y₁.1) = k + 1 := (Finset.mem_filter.mp hs₁'up).2.2
      let x₁ : {w : W // cs.length w = k + 1} := ⟨cs.simple s₁' * y₁.1, hx₁len⟩
      rw [Finset.sum_eq_single x₁]
      · rw [hC_eval y₁ s₁' hs₁'up hs₁'uniq x₁, hC_eval y₂ s₂' hs₂'up hs₂'uniq x₁]
        simp only [x₁, ↓reduceIte, one_mul]
        by_cases heq : cs.simple s₁' * y₁.1 = cs.simple s₂' * y₂.1
        · rw [if_pos heq.symm, if_pos heq]
        · rw [if_neg (Ne.symm heq), if_neg heq]
      · intro x _ hne
        rw [hC_eval y₁ s₁' hs₁'up hs₁'uniq x, if_neg (fun h => hne (Subtype.ext h.symm)), zero_mul]
      · intro h; exact (h (Finset.mem_univ x₁)).elim
    rw [hsum_eval]
    by_cases hy : y₁ = y₂
    · subst hy
      have : s₁' = s₂' := (hs₁'uniq s₂' hs₂'up).symm
      rw [if_pos (by rw [this]), if_pos rfl]
    · rw [if_neg hy, if_neg]
      intro hmul
      have hx₁dn : (cs.simple s₁' * y₁.1, s₁') ∈ Dn (k + 1) := by
        simp only [Dn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp hs₁'up).2.2, by rw [cs.simple_mul_simple_cancel_left, y₁.2]⟩
      have hx₂dn : (cs.simple s₂' * y₂.1, s₂') ∈ Dn (k + 1) := by
        simp only [Dn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp hs₂'up).2.2, by rw [cs.simple_mul_simple_cancel_left, y₂.2]⟩
      have heq_pair := hdn1_inj hx₁dn hx₂dn hmul
      have hs_eq : s₁' = s₂' := congrArg Prod.snd heq_pair
      subst hs_eq
      exact hy (Subtype.ext (mul_left_cancel hmul))
  -- Step induction: block of C^r from level i to level (i + r) satisfies Aᵀ * A = 1
  have hstep_zero : ∀ x y : W, C x y ≠ 0 → cs.length x = cs.length y + 1 := by
    intro x y hne; by_contra hl; exact hne (by simp [C, hl])
  have hpow_zero : ∀ (r : ℕ) (x y : W), cs.length x ≠ cs.length y + r → (C ^ r) x y = 0 := by
    intro r
    induction r with
    | zero =>
      intro x y hne; simp only [pow_zero, Matrix.one_apply]
      split_ifs with hxy
      · subst hxy; omega
      · rfl
    | succ r ih =>
      intro x y hne
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hC : C x z = 0
      · simp [hC]
      · have hxz := hstep_zero x z hC
        rw [ih z y (by omega), mul_zero]
  have hpow_orth : ∀ r (j : ℕ), j = i + r → j < N →
      let Ar : Matrix {w : W // cs.length w = j} {w : W // cs.length w = i} (ZMod 2) :=
        (C ^ r).submatrix Subtype.val Subtype.val
      Arᵀ * Ar = 1 := by
    intro r
    induction r with
    | zero =>
      intro j hj _ Ar
      subst hj
      have hAr : Ar = 1 := by
        ext x y
        simp only [Ar, Matrix.submatrix_apply, pow_zero, Matrix.one_apply]
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy, Subtype.coe_ne_coe.mpr hxy]
      rw [hAr]; simp
    | succ r ih =>
      intro j hj hjN Ar
      let Bstep : Matrix {w : W // cs.length w = j} {w : W // cs.length w = i + r} (ZMod 2) :=
        C.submatrix Subtype.val Subtype.val
      let Prev : Matrix {w : W // cs.length w = i + r} {w : W // cs.length w = i} (ZMod 2) :=
        (C ^ r).submatrix Subtype.val Subtype.val
      have hmul : Ar = Bstep * Prev := by
        ext x y
        simp only [Ar, Bstep, Prev, Matrix.submatrix_apply, Matrix.mul_apply, pow_succ']
        rw [← Finset.sum_subtype (Finset.univ.filter fun z : W => cs.length z = i + r)
          (fun z => by simp) (fun z => C x.1 z * (C ^ r) z y.1)]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro z _ hz
        have hzne : cs.length z ≠ i + r := by simpa using hz
        rw [hpow_zero r z y.1 (by rw [y.2]; exact hzne), mul_zero]
      have hBorth : Bstepᵀ * Bstep = 1 := by
        have h1 := hblock_orth (i + r) (by omega) (by omega)
        subst hj
        exact h1
      have hPorth : Prevᵀ * Prev = 1 := ih (i + r) rfl (by omega)
      rw [hmul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bstepᵀ Bstep Prev,
        hBorth, Matrix.one_mul, hPorth]
  have hATA : Aᵀ * A = 1 := hpow_orth (N - 2 * i) (N - i) (by omega) (by omega)
  rw [hATA, Matrix.det_one]
  exact one_ne_zero

/-- If `Fintype.card B ≤ 1`, then every element of `W` has length at most `1`. -/
private lemma length_le_one_of_card_le_one
    {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hcard : Fintype.card B ≤ 1) (w : W) :
    cs.length w ≤ 1 := by
  have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hform : w = 1 ∨ ∃ s : B, w = cs.simple s := by
    refine cs.simple_induction_left (p := fun u => u = 1 ∨ ∃ s : B, u = cs.simple s) w (Or.inl rfl) ?_
    intro u s ih
    rcases ih with rfl | ⟨t, rfl⟩
    · exact Or.inr ⟨s, by simp⟩
    · rw [Subsingleton.elim t s, cs.simple_mul_simple_self]
      exact Or.inl rfl
  rcases hform with rfl | ⟨s, rfl⟩
  · simp
  · simp

open Classical in
private lemma map_cover_matrix {B W : Type} [Fintype B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (c : B → R) :
    let cov (R' : Type) [Semiring R'] (c' : B → R') : Matrix W W R' :=
      Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c' s else 0
    (cov R c).map f = cov S (fun s => f (c s)) := by
  intro cov
  ext x y
  simp only [cov, Matrix.map_apply, Matrix.of_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

open Classical in
private lemma map_gramDet {B W : Type} [Fintype B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : B → R) (i j k : ℕ) :
    let cov (R' : Type) [Semiring R'] (c' : B → R') : Matrix W W R' :=
      Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c' s else 0
    let blk (R' : Type) [Semiring R'] (c' : B → R') :
        Matrix {w : W // cs.length w = j} {w : W // cs.length w = i} R' :=
      (cov R' c' ^ k).submatrix Subtype.val Subtype.val
    f ((blk R c)ᵀ * blk R c).det = ((blk S (fun s => f (c s)))ᵀ * blk S (fun s => f (c s))).det := by
  intro cov blk
  have hpow : (cov R c ^ k).map f = cov S (fun s => f (c s)) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, map_cover_matrix cs f c]
  have hblk : (blk R c).map f = blk S (fun s => f (c s)) := by
    ext x y
    simpa [blk, Matrix.map_apply] using congrFun (congrFun hpow x.1) y.1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map, hblk]

open Classical in
/-- From per-degree modular Gram witnesses, obtain a single integer weight vector working over `ℚ`
for all `2 * i < N`. -/
private lemma simultaneous_int_weights
    {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W)
    (h : ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
      ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
        let N := Finset.univ.sup cs.length
        let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
          ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
        let A := (C ^ (N - 2 * i)).submatrix
          (Subtype.val : {w : W // cs.length w = N - i} → W)
          (Subtype.val : {w : W // cs.length w = i} → W)
        (Aᵀ * A).det ≠ 0) :
    ∃ c : B → ℤ, ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
      let N := Finset.univ.sup cs.length
      let C : Matrix W W ℚ := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ℚ) else 0
      let A := (C ^ (N - 2 * i)).submatrix
        (Subtype.val : {w : W // cs.length w = N - i} → W)
        (Subtype.val : {w : W // cs.length w = i} → W)
      (Aᵀ * A).det ≠ 0 := by
  let N := Finset.univ.sup cs.length
  let cov (R : Type) [Semiring R] (c : B → R) : Matrix W W R :=
    Matrix.of fun x y =>
      ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c s else 0
  let gdet (R : Type) [CommRing R] (c : B → R) (i : ℕ) : R :=
    let A := (cov R c ^ (N - 2 * i)).submatrix
      (Subtype.val : {w : W // cs.length w = N - i} → W)
      (Subtype.val : {w : W // cs.length w = i} → W)
    (Aᵀ * A).det
  let S := (Finset.range N).filter (fun i => 2 * i < N)
  let P : ℕ → MvPolynomial B ℤ := fun i => gdet (MvPolynomial B ℤ) MvPolynomial.X i
  have heval : ∀ (c : B → ℤ) (i : ℕ), MvPolynomial.eval c (P i) = gdet ℤ c i := by
    intro c i
    simpa [P, gdet, cov] using map_gramDet cs (MvPolynomial.eval c) MvPolynomial.X i (N - i) (N - 2 * i)
  have hprod : (∏ i ∈ S, P i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi hz
    obtain ⟨c, p, _, hcp⟩ := h i (Finset.mem_filter.mp hi).2
    have hZ0 : gdet ℤ (fun s => (c s : ℤ)) i = 0 := by
      rw [← heval, hz, map_zero]
    have hmod0 : gdet (ZMod p) (fun s => (c s : ZMod p)) i = 0 := by
      have hm := map_gramDet cs (Int.castRingHom (ZMod p)) (fun s => (c s : ℤ)) i (N - i) (N - 2 * i)
      have hm' : (gdet ℤ (fun s => (c s : ℤ)) i : ZMod p) = gdet (ZMod p) (fun s => (c s : ZMod p)) i := by
        simpa [gdet, cov] using hm
      rw [← hm', hZ0, Int.cast_zero]
    exact hcp hmod0
  have hex : ∃ c : B → ℤ, MvPolynomial.eval c (∏ i ∈ S, P i) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hprod (MvPolynomial.funext fun c => by simpa using hc c)
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, fun i hi => ?_⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
  rw [map_prod] at hc
  have hZi : gdet ℤ c i ≠ 0 := by
    rw [← heval]
    exact Finset.prod_ne_zero_iff.mp hc i hiS
  have hQ := map_gramDet cs (Int.castRingHom ℚ) c i (N - i) (N - 2 * i)
  change gdet ℚ (fun s => (c s : ℚ)) i ≠ 0
  have hQ' : (gdet ℤ c i : ℚ) = gdet ℚ (fun s => (c s : ℚ)) i := by
    simpa [gdet, cov] using hQ
  rw [← hQ']
  exact Int.cast_ne_zero.mpr hZi

open Classical in
/-- Over `ℚ`, a nonzero Gram determinant on level `i` implies injectivity of `C^k` on vectors
supported on level `i`. -/
private lemma injective_of_gramDet_ne_zero
    {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : B → ℚ) (i j k : ℕ) :
    let C : Matrix W W ℚ := Matrix.of fun x y =>
      ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c s else 0
    let A := (C ^ k).submatrix
      (Subtype.val : {w : W // cs.length w = j} → W)
      (Subtype.val : {w : W // cs.length w = i} → W)
    (Aᵀ * A).det ≠ 0 →
    ∀ v : W → ℚ, (∀ x, cs.length x ≠ i → v x = 0) → (C ^ k) *ᵥ v = 0 → v = 0 := by
  intro C A hdet v hvdeg hvzero
  let u : {w : W // cs.length w = i} → ℚ := fun x => v x.1
  have hAu : A *ᵥ u = 0 := by
    ext x
    have hmul : (A *ᵥ u) x = ((C ^ k) *ᵥ v) x.1 := by
      simp only [A, u, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Finset.sum_subtype (Finset.univ.filter fun y : W => cs.length y = i)
        (fun y => by simp) (fun y => (C ^ k) x.1 y * v y)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y _ hy
      rw [hvdeg y (by simpa using hy), mul_zero]
    rw [hmul, hvzero]; rfl
  have hATAu : (Aᵀ * A) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero]
  have hu0 : u = 0 := by
    have hlift : (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← hlift, hATAu, Matrix.mulVec_zero]
  ext x
  by_cases hx : cs.length x = i
  · exact congrFun hu0 ⟨x, hx⟩
  · exact hvdeg x hx

open Classical in
/-- Over `ℚ`, injectivity of `C^k` on vectors supported on level `i` implies `(Aᵀ * A).det ≠ 0`. -/
private lemma gramDet_ne_zero_of_injective
    {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : B → ℚ) (i j k : ℕ) (hijk : j = i + k) :
    let C : Matrix W W ℚ := Matrix.of fun x y =>
      ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c s else 0
    let A := (C ^ k).submatrix
      (Subtype.val : {w : W // cs.length w = j} → W)
      (Subtype.val : {w : W // cs.length w = i} → W)
    (∀ v : W → ℚ, (∀ x, cs.length x ≠ i → v x = 0) → (C ^ k) *ᵥ v = 0 → v = 0) →
    (Aᵀ * A).det ≠ 0 := by
  intro C A hinj
  have hstep : ∀ x y, C x y ≠ 0 → cs.length x = cs.length y + 1 := by
    intro x y hne
    by_contra hlen
    apply hne
    simp [C, hlen]
  have hpow_zero : ∀ r x y, cs.length x ≠ cs.length y + r → (C ^ r) x y = 0 := by
    intro r
    induction r with
    | zero =>
      intro x y hne
      simp only [pow_zero, Matrix.one_apply]
      split_ifs with hxy
      · subst hxy; omega
      · rfl
    | succ r ih =>
      intro x y hne
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hC : C x z = 0
      · simp [hC]
      · have hxz := hstep x z hC
        rw [ih z y (by omega), mul_zero]
  by_contra hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsq : dotProduct (A *ᵥ u) (A *ᵥ u) = 0 := by
    have h1 : dotProduct u ((Aᵀ * A) *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
    exact h1
  have hAu : A *ᵥ u = 0 := by
    ext x
    have hsum : ∑ y : {w : W // cs.length w = j}, (A *ᵥ u) y * (A *ᵥ u) y = 0 := hsq
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_self_nonneg ((A *ᵥ u) y))).mp
      hsum x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hmem
  let v : W → ℚ := fun w => if h : cs.length w = i then u ⟨w, h⟩ else 0
  have hvdeg : ∀ w, cs.length w ≠ i → v w = 0 := fun w h => dif_neg h
  have hvzero : (C ^ k) *ᵥ v = 0 := by
    ext x
    by_cases hx : cs.length x = j
    · have hmul : ((C ^ k) *ᵥ v) x = (A *ᵥ u) ⟨x, hx⟩ := by
        symm
        simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        have hsub : (∑ y : {w : W // cs.length w = i}, (C ^ k) x y.1 * u y) =
            ∑ y : {w : W // cs.length w = i}, (C ^ k) x y.1 * v y.1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [v, y.2]
        rw [hsub, ← Finset.sum_subtype (Finset.univ.filter fun y : W => cs.length y = i)
          (fun y => by simp) (fun y => (C ^ k) x y * v y)]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro y _ hy
        rw [hvdeg y (by simpa using hy), mul_zero]
      rw [hmul, hAu]; rfl
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : cs.length y = i
      · rw [hpow_zero k x y (by omega), zero_mul]
      · rw [hvdeg y hy, mul_zero]
  have hv0 := hinj v hvdeg hvzero
  apply hu0
  ext ⟨w, hw⟩
  have := congrFun hv0 w
  simpa [v, hw] using this

open Classical in
/-- From an integer weight vector whose rational Gram determinant is nonzero, construct a natural
weight vector and prime `p` with nonzero modular Gram determinant. -/
private lemma mod_witness_of_int_gramDet_ne_zero
    {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : B → ℤ) (i : ℕ) :
    let N := Finset.univ.sup cs.length
    let CQ : Matrix W W ℚ := Matrix.of fun x y =>
      ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ℚ) else 0
    let AQ := (CQ ^ (N - 2 * i)).submatrix
      (Subtype.val : {w : W // cs.length w = N - i} → W)
      (Subtype.val : {w : W // cs.length w = i} → W)
    (AQᵀ * AQ).det ≠ 0 →
    ∃ (c' : B → ℕ) (p : ℕ), p.Prime ∧
      let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c' s : ZMod p) else 0
      let A := (C ^ (N - 2 * i)).submatrix
        (Subtype.val : {w : W // cs.length w = N - i} → W)
        (Subtype.val : {w : W // cs.length w = i} → W)
      (Aᵀ * A).det ≠ 0 := by
  intro N CQ AQ hQne
  let CZ : Matrix W W ℤ := Matrix.of fun x y =>
    ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c s else 0
  let AZ := (CZ ^ (N - 2 * i)).submatrix
    (Subtype.val : {w : W // cs.length w = N - i} → W)
    (Subtype.val : {w : W // cs.length w = i} → W)
  let d : ℤ := (AZᵀ * AZ).det
  have hdne : d ≠ 0 := by
    intro hdz
    apply hQne
    have hm := map_gramDet cs (Int.castRingHom ℚ) c i (N - i) (N - 2 * i)
    have : (d : ℚ) = (AQᵀ * AQ).det := by simpa [d, AZ, CZ, AQ, CQ] using hm
    rw [← this, hdz, Int.cast_zero]
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (d.natAbs + 1)
  have _ : NeZero p := ⟨hpprime.ne_zero⟩
  refine ⟨fun s => (c s : ZMod p).val, p, hpprime, ?_⟩
  intro C A hz
  have hcast : ∀ s, (((c s : ZMod p).val : ℕ) : ZMod p) = (c s : ZMod p) := fun s =>
    ZMod.natCast_zmod_val (c s : ZMod p)
  have hmod := map_gramDet cs (Int.castRingHom (ZMod p)) c i (N - i) (N - 2 * i)
  have hd0 : (d : ZMod p) = 0 := by
    have hm : (d : ZMod p) = (Aᵀ * A).det := by
      simpa [d, AZ, CZ, A, C, hcast] using hmod
    exact hm.trans hz
  have hdvd : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0
  have hdvd_nat : p ∣ d.natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hdne
  have hle : p ≤ d.natAbs := Nat.le_of_dvd hpos hdvd_nat
  omega

open Classical in
/-- Direct-product decomposition of a reducible Coxeter system, with length additivity and
cover-matrix factorization. -/
private lemma h2_of_reducible
    (hkunneth : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      (deg₁ : W₁ → ℕ) (deg₂ : W₂ → ℕ) (N₁ N₂ : ℕ)
      (_ : ∀ x, deg₁ x ≤ N₁) (_ : ∀ y, deg₂ y ≤ N₂)
      (C₁ : Matrix W₁ W₁ ℚ) (C₂ : Matrix W₂ W₂ ℚ)
      (_ : ∀ x y, C₁ x y ≠ 0 → deg₁ x = deg₁ y + 1)
      (_ : ∀ x y, C₂ x y ≠ 0 → deg₂ x = deg₂ y + 1)
      (_ : ∀ i, 2 * i < N₁ → ∀ v : W₁ → ℚ,
        (∀ x, deg₁ x ≠ i → v x = 0) → (C₁ ^ (N₁ - 2 * i)) *ᵥ v = 0 → v = 0)
      (_ : ∀ j, 2 * j < N₂ → ∀ v : W₂ → ℚ,
        (∀ y, deg₂ y ≠ j → v y = 0) → (C₂ ^ (N₂ - 2 * j)) *ᵥ v = 0 → v = 0),
      let C : Matrix (W₁ × W₂) (W₁ × W₂) ℚ := Matrix.of fun p q =>
        C₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * C₂ p.2 q.2
      ∀ m, 2 * m < N₁ + N₂ → ∀ v : W₁ × W₂ → ℚ,
        (∀ p, deg₁ p.1 + deg₂ p.2 ≠ m → v p = 0) → (C ^ (N₁ + N₂ - 2 * m)) *ᵥ v = 0 → v = 0)
    {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W)
    (S : Set B) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcomm : ∀ s ∈ S, ∀ t ∈ Sᶜ, M s t = 2)
    (hrec : ∀ (B' W' : Type) [Fintype B'] [Group W'] [Fintype W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W'), Fintype.card B' < Fintype.card B →
      ∀ j, 2 * j < Finset.univ.sup cs'.length →
      ∃ (c : B' → ℕ) (p : ℕ), p.Prime ∧
        let N' := Finset.univ.sup cs'.length
        let C : Matrix W' W' (ZMod p) := Matrix.of fun x y =>
          ∑ s, if cs'.simple s * y = x ∧ cs'.length x = cs'.length y + 1 then (c s : ZMod p) else 0
        let A := (C ^ (N' - 2 * j)).submatrix
          (Subtype.val : {w : W' // cs'.length w = N' - j} → W')
          (Subtype.val : {w : W' // cs'.length w = j} → W')
        (Aᵀ * A).det ≠ 0)
    (i : ℕ) (hi : 2 * i < Finset.univ.sup cs.length) :
    ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
      let N := Finset.univ.sup cs.length
      let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
      let A := (C ^ (N - 2 * i)).submatrix
        (Subtype.val : {w : W // cs.length w = N - i} → W)
        (Subtype.val : {w : W // cs.length w = i} → W)
      (Aᵀ * A).det ≠ 0 := by
  let B₁ := {b : B // b ∈ S}
  let B₂ := {b : B // b ∈ Sᶜ}
  let M₁ : CoxeterMatrix B₁ :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b h => M.off_diagonal a.1 b.1 (fun he => h (Subtype.ext he)) }
  let M₂ : CoxeterMatrix B₂ :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b h => M.off_diagonal a.1 b.1 (fun he => h (Subtype.ext he)) }
  let W₁ := M₁.Group
  let W₂ := M₂.Group
  let cs₁ : CoxeterSystem M₁ W₁ := M₁.toCoxeterSystem
  let cs₂ : CoxeterSystem M₂ W₂ := M₂.toCoxeterSystem
  have prod_pow : ∀ (x : W₁) (y : W₂) (n : ℕ), (x, y) ^ n = (x ^ n, y ^ n) := by
    intro x y n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ, ih]
  let f : B → W₁ × W₂ := fun b =>
    if hb : b ∈ S then (cs₁.simple ⟨b, hb⟩, 1) else (1, cs₂.simple ⟨b, hb⟩)
  have hf_lift : M.IsLiftable f := by
    intro a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp only [f, ha, hb, ↓reduceDIte, Prod.mk_mul_mk, mul_one, prod_pow, one_pow]
      exact Prod.ext (cs₁.simple_mul_simple_pow ⟨a, ha⟩ ⟨b, hb⟩) rfl
    · have hab : M a b = 2 := hcomm a ha b hb
      simp only [f, ha, hb, ↓reduceDIte, hab, Prod.mk_mul_mk, mul_one, one_mul, prod_pow]
      exact Prod.ext (cs₁.simple_sq ⟨a, ha⟩) (cs₂.simple_sq ⟨b, hb⟩)
    · have hab : M a b = 2 := by rw [M.symmetric]; exact hcomm b hb a ha
      simp only [f, ha, hb, ↓reduceDIte, hab, Prod.mk_mul_mk, mul_one, one_mul, prod_pow]
      exact Prod.ext (cs₁.simple_sq ⟨b, hb⟩) (cs₂.simple_sq ⟨a, ha⟩)
    · simp only [f, ha, hb, ↓reduceDIte, Prod.mk_mul_mk, one_mul, prod_pow, one_pow]
      exact Prod.ext rfl (cs₂.simple_mul_simple_pow ⟨a, ha⟩ ⟨b, hb⟩)
  let φ : W →* W₁ × W₂ := cs.lift ⟨f, hf_lift⟩
  let ι₁ : W₁ →* W := cs₁.lift ⟨fun a => cs.simple a.1, fun a b => cs.simple_mul_simple_pow a.1 b.1⟩
  let ι₂ : W₂ →* W := cs₂.lift ⟨fun a => cs.simple a.1, fun a b => cs.simple_mul_simple_pow a.1 b.1⟩
  have hcomm_gen : ∀ (a : B₁) (b : B₂), Commute (cs.simple a.1) (cs.simple b.1) := by
    intro a b
    have h2 : (cs.simple a.1 * cs.simple b.1) ^ 2 = 1 := by
      have := cs.simple_mul_simple_pow a.1 b.1
      rwa [hcomm a.1 a.2 b.1 b.2] at this
    rw [pow_two] at h2
    change cs.simple a.1 * cs.simple b.1 = cs.simple b.1 * cs.simple a.1
    calc cs.simple a.1 * cs.simple b.1
        = (cs.simple a.1 * cs.simple b.1) * (cs.simple a.1 * cs.simple b.1) *
            (cs.simple b.1 * cs.simple a.1) := by simp [mul_assoc]
      _ = 1 * (cs.simple b.1 * cs.simple a.1) := by rw [h2]
      _ = cs.simple b.1 * cs.simple a.1 := one_mul _
  have hcomm_ι : ∀ (w₁ : W₁) (w₂ : W₂), Commute (ι₁ w₁) (ι₂ w₂) := by
    intro w₁ w₂
    refine cs₁.simple_induction (p := fun u => Commute (ι₁ u) (ι₂ w₂)) w₁ ?_
      (by rw [map_one]; exact Commute.one_left _)
      (fun u v hu hv => by rw [map_mul]; exact hu.mul_left hv)
    intro a
    refine cs₂.simple_induction (p := fun v => Commute (ι₁ (cs₁.simple a)) (ι₂ v)) w₂ ?_
      (by rw [map_one]; exact Commute.one_right _)
      (fun u v hu hv => by rw [map_mul]; exact hu.mul_right hv)
    intro b
    have h1 : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
    have h2 : ι₂ (cs₂.simple b) = cs.simple b.1 := cs₂.lift_apply_simple _ b
    rw [h1, h2]
    exact hcomm_gen a b
  let ψ : W₁ × W₂ →* W :=
    { toFun := fun p => ι₁ p.1 * ι₂ p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc ι₁ p.1 * ι₁ q.1 * (ι₂ p.2 * ι₂ q.2)
            = ι₁ p.1 * (ι₁ q.1 * ι₂ p.2) * ι₂ q.2 := by group
          _ = ι₁ p.1 * (ι₂ p.2 * ι₁ q.1) * ι₂ q.2 := by rw [(hcomm_ι q.1 p.2).eq]
          _ = ι₁ p.1 * ι₂ p.2 * (ι₁ q.1 * ι₂ q.2) := by group }
  have hψφ : ∀ w, ψ (φ w) = w := by
    have hcomp : ψ.comp φ = MonoidHom.id W := by
      apply cs.ext_simple
      intro b
      change ψ (φ (cs.simple b)) = cs.simple b
      have hfb : φ (cs.simple b) = f b := cs.lift_apply_simple hf_lift b
      rw [hfb]
      by_cases hb : b ∈ S
      · simp only [f, hb, ↓reduceDIte]
        change ι₁ (cs₁.simple ⟨b, hb⟩) * ι₂ 1 = cs.simple b
        rw [map_one, mul_one]
        exact cs₁.lift_apply_simple _ ⟨b, hb⟩
      · simp only [f, hb, ↓reduceDIte]
        change ι₁ 1 * ι₂ (cs₂.simple ⟨b, hb⟩) = cs.simple b
        rw [map_one, one_mul]
        exact cs₂.lift_apply_simple _ ⟨b, hb⟩
    intro w; exact DFunLike.congr_fun hcomp w
  have hφψ : ∀ p, φ (ψ p) = p := by
    intro ⟨w₁, w₂⟩
    have h1 : φ (ι₁ w₁) = (w₁, 1) := by
      refine cs₁.simple_induction (p := fun u => φ (ι₁ u) = (u, 1)) w₁ ?_
        (by rw [map_one, map_one]; rfl)
        (fun u v hu hv => by rw [map_mul, map_mul, hu, hv]; simp)
      intro a
      have ha : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
      rw [ha, cs.lift_apply_simple hf_lift a.1]
      simp [f, a.2]
    have h2 : φ (ι₂ w₂) = (1, w₂) := by
      refine cs₂.simple_induction (p := fun v => φ (ι₂ v) = (1, v)) w₂ ?_
        (by rw [map_one, map_one]; rfl)
        (fun u v hu hv => by rw [map_mul, map_mul, hu, hv]; simp)
      intro b
      have hb : ι₂ (cs₂.simple b) = cs.simple b.1 := cs₂.lift_apply_simple _ b
      rw [hb, cs.lift_apply_simple hf_lift b.1]
      have hbn : b.1 ∉ S := b.2
      simp [f, hbn]
    change φ (ι₁ w₁ * ι₂ w₂) = (w₁, w₂)
    rw [map_mul, h1, h2]
    simp
  let e : W ≃* W₁ × W₂ :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := φ.map_mul }
  let _ : Fintype W₁ := Fintype.ofInjective (fun w₁ : W₁ => e.symm (w₁, 1)) (fun a b h => by
    have := congrArg (fun x => (e x).1) h
    simpa using this)
  let _ : Fintype W₂ := Fintype.ofInjective (fun w₂ : W₂ => e.symm (1, w₂)) (fun a b h => by
    have := congrArg (fun x => (e x).2) h
    simpa using this)
  have hlen : ∀ w : W, cs.length w = cs₁.length (e w).1 + cs₂.length (e w).2 := by
    intro w
    apply le_antisymm
    · obtain ⟨ω₁, hω₁r, hω₁p⟩ := cs₁.exists_isReduced (e w).1
      obtain ⟨ω₂, hω₂r, hω₂p⟩ := cs₂.exists_isReduced (e w).2
      let ω : List B := ω₁.map Subtype.val ++ ω₂.map Subtype.val
      have hprod : cs.wordProd ω = w := by
        have hp1 : ∀ l : List B₁, cs.wordProd (l.map Subtype.val) = ι₁ (cs₁.wordProd l) := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.map_cons, cs.wordProd_cons, cs₁.wordProd_cons, map_mul, ih]
            have ha : ι₁ (cs₁.simple a) = cs.simple a.1 := cs₁.lift_apply_simple _ a
            rw [ha]
        have hp2 : ∀ l : List B₂, cs.wordProd (l.map Subtype.val) = ι₂ (cs₂.wordProd l) := by
          intro l; induction l with
          | nil => simp
          | cons b l ih =>
            rw [List.map_cons, cs.wordProd_cons, cs₂.wordProd_cons, map_mul, ih]
            have hb : ι₂ (cs₂.simple b) = cs.simple b.1 := cs₂.lift_apply_simple _ b
            rw [hb]
        change cs.wordProd (ω₁.map Subtype.val ++ ω₂.map Subtype.val) = w
        rw [cs.wordProd_append, hp1, hp2, ← hω₁p, ← hω₂p]
        exact hψφ w
      calc cs.length w = cs.length (cs.wordProd ω) := by rw [hprod]
        _ ≤ ω.length := cs.length_wordProd_le ω
        _ = ω₁.length + ω₂.length := by simp [ω]
        _ = cs₁.length (e w).1 + cs₂.length (e w).2 := by rw [← hω₁r.eq, ← hω₂r.eq, hω₁p, hω₂p]
    · obtain ⟨ω, hωr, hωp⟩ := cs.exists_isReduced w
      let ω₁ : List B₁ := ω.filterMap fun b => if hb : b ∈ S then some (⟨b, hb⟩ : B₁) else none
      let ω₂ : List B₂ := ω.filterMap fun b => if hb : b ∉ S then some (⟨b, hb⟩ : B₂) else none
      have hsplit : ∀ l : List B,
          (l.filterMap fun b => if hb : b ∈ S then some (⟨b, hb⟩ : B₁) else none).length +
          (l.filterMap fun b => if hb : b ∉ S then some (⟨b, hb⟩ : B₂) else none).length = l.length ∧
          (cs₁.wordProd (l.filterMap fun b => if hb : b ∈ S then some (⟨b, hb⟩ : B₁) else none),
           cs₂.wordProd (l.filterMap fun b => if hb : b ∉ S then some (⟨b, hb⟩ : B₂) else none)) =
          φ (cs.wordProd l) := by
        intro l
        induction l with
        | nil => simp
        | cons b l ih =>
          rcases ih with ⟨ihlen, ihprod⟩
          by_cases hb : b ∈ S
          · constructor
            · simp only [List.filterMap_cons, hb, ↓reduceDIte, not_true_eq_false, List.length_cons]
              omega
            · simp only [List.filterMap_cons, hb, ↓reduceDIte, not_true_eq_false,
                cs₁.wordProd_cons, cs.wordProd_cons, map_mul, φ, cs.lift_apply_simple, f]
              rw [← ihprod]
              simp
          · constructor
            · simp only [List.filterMap_cons, hb, ↓reduceDIte, not_false_eq_true, List.length_cons]
              omega
            · simp only [List.filterMap_cons, hb, ↓reduceDIte, not_false_eq_true,
                cs₂.wordProd_cons, cs.wordProd_cons, map_mul, φ, cs.lift_apply_simple, f]
              rw [← ihprod]
              simp
      have hs := hsplit ω
      have h1 : (e w).1 = cs₁.wordProd ω₁ := by
        have := congrArg Prod.fst hs.2
        simpa [e, ω₁, hωp] using this.symm
      have h2 : (e w).2 = cs₂.wordProd ω₂ := by
        have := congrArg Prod.snd hs.2
        simpa [e, ω₂, hωp] using this.symm
      calc cs₁.length (e w).1 + cs₂.length (e w).2
          = cs₁.length (cs₁.wordProd ω₁) + cs₂.length (cs₂.wordProd ω₂) := by rw [h1, h2]
        _ ≤ ω₁.length + ω₂.length := add_le_add (cs₁.length_wordProd_le _) (cs₂.length_wordProd_le _)
        _ = ω.length := hs.1
        _ = cs.length w := by rw [← hωr.eq, hωp]
  have hcard1 : Fintype.card B₁ < Fintype.card B := by
    obtain ⟨t, ht⟩ := hSc
    have hlt : (Finset.univ.filter fun b : B => b ∈ S) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : t ∈ Finset.univ.filter (fun b : B => b ∈ S) := by rw [heq]; exact Finset.mem_univ t
      exact ht (Finset.mem_filter.mp this).2
    simpa [B₁, Fintype.card_subtype] using Finset.card_lt_card hlt
  have hcard2 : Fintype.card B₂ < Fintype.card B := by
    obtain ⟨s, hs⟩ := hS
    have hlt : (Finset.univ.filter fun b : B => b ∈ Sᶜ) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
      have : s ∈ Finset.univ.filter (fun b : B => b ∈ Sᶜ) := by rw [heq]; exact Finset.mem_univ s
      exact (Finset.mem_filter.mp this).2 hs
    simpa [B₂, Fintype.card_subtype] using Finset.card_lt_card hlt
  obtain ⟨c₁, hc₁⟩ := simultaneous_int_weights cs₁ (hrec B₁ W₁ M₁ cs₁ hcard1)
  obtain ⟨c₂, hc₂⟩ := simultaneous_int_weights cs₂ (hrec B₂ W₂ M₂ cs₂ hcard2)
  let N := Finset.univ.sup cs.length
  let N₁ := Finset.univ.sup cs₁.length
  let N₂ := Finset.univ.sup cs₂.length
  have hN_eq : N = N₁ + N₂ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro w _
      rw [hlen w]
      exact add_le_add (Finset.le_sup (f := cs₁.length) (Finset.mem_univ _))
        (Finset.le_sup (f := cs₂.length) (Finset.mem_univ _))
    · obtain ⟨w₁, -, hw₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty cs₁.length
      obtain ⟨w₂, -, hw₂⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty cs₂.length
      calc N₁ + N₂ = cs₁.length w₁ + cs₂.length w₂ := by rw [← hw₁, ← hw₂]
        _ = cs.length (e.symm (w₁, w₂)) := by rw [hlen]; simp
        _ ≤ N := Finset.le_sup (f := cs.length) (Finset.mem_univ _)
  let c : B → ℤ := fun b => if hb : b ∈ S then c₁ ⟨b, hb⟩ else c₂ ⟨b, hb⟩
  let C₁ : Matrix W₁ W₁ ℚ := Matrix.of fun x y =>
    ∑ s : B₁, if cs₁.simple s * y = x ∧ cs₁.length x = cs₁.length y + 1 then (c₁ s : ℚ) else 0
  let C₂ : Matrix W₂ W₂ ℚ := Matrix.of fun x y =>
    ∑ s : B₂, if cs₂.simple s * y = x ∧ cs₂.length x = cs₂.length y + 1 then (c₂ s : ℚ) else 0
  let CW : Matrix W W ℚ := Matrix.of fun x y =>
    ∑ s : B, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ℚ) else 0
  let Cprod : Matrix (W₁ × W₂) (W₁ × W₂) ℚ := Matrix.of fun p q =>
    C₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * C₂ p.2 q.2
  have hCW_eq : ∀ x y : W, CW x y = Cprod (e x) (e y) := by
    intro x y
    simp only [CW, Cprod, C₁, C₂, Matrix.of_apply]
    have hsplit_sum : ∀ F : B → ℚ, (∑ s : B, F s) = (∑ s : B₁, F s.1) + (∑ s : B₂, F s.1) := by
      intro F
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : B => b ∈ S) F]
      congr 1
      · exact Finset.sum_subtype (Finset.univ.filter fun b : B => b ∈ S)
          (fun b => by simp) F
      · exact Finset.sum_subtype (Finset.univ.filter fun b : B => b ∉ S)
          (fun b => by simp [Set.mem_compl_iff]) F
    rw [hsplit_sum]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have he_mul : e (cs.simple s.1 * y) = (cs₁.simple s * (e y).1, (e y).2) := by
        rw [map_mul]
        have hs : e (cs.simple s.1) = (cs₁.simple s, 1) := by
          change φ (cs.simple s.1) = (cs₁.simple s, 1)
          simp [φ, f, s.2]
        rw [hs]; ext <;> simp
      have hcond : (cs.simple s.1 * y = x ∧ cs.length x = cs.length y + 1) ↔
          (cs₁.simple s * (e y).1 = (e x).1 ∧ cs₁.length (e x).1 = cs₁.length (e y).1 + 1) ∧
          (e x).2 = (e y).2 := by
        constructor
        · rintro ⟨hm, hl⟩
          have heq := congrArg e hm
          rw [he_mul] at heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          have hx := hlen x
          have hy := hlen y
          rw [← h2] at hx
          exact ⟨⟨h1, by omega⟩, h2.symm⟩
        · rintro ⟨⟨h1, hl1⟩, h2⟩
          refine ⟨e.injective ?_, ?_⟩
          · rw [he_mul]; exact Prod.ext h1 h2.symm
          · rw [hlen x, hlen y, h2, hl1]
            omega
      by_cases h2 : (e x).2 = (e y).2
      · by_cases h1 : cs₁.simple s * (e y).1 = (e x).1 ∧ cs₁.length (e x).1 = cs₁.length (e y).1 + 1
        · rw [if_pos (hcond.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
          simp [c, s.2]
        · rw [if_neg (fun hc => h1 (hcond.mp hc).1), if_neg h1, zero_mul]
      · rw [if_neg (fun hc => h2 (hcond.mp hc).2), if_neg h2, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsnot : s.1 ∉ S := s.2
      have he_mul : e (cs.simple s.1 * y) = ((e y).1, cs₂.simple s * (e y).2) := by
        rw [map_mul]
        have hs : e (cs.simple s.1) = (1, cs₂.simple s) := by
          change φ (cs.simple s.1) = (1, cs₂.simple s)
          simp [φ, f, hsnot]
        rw [hs]; ext <;> simp
      have hcond : (cs.simple s.1 * y = x ∧ cs.length x = cs.length y + 1) ↔
          (e x).1 = (e y).1 ∧
          (cs₂.simple s * (e y).2 = (e x).2 ∧ cs₂.length (e x).2 = cs₂.length (e y).2 + 1) := by
        constructor
        · rintro ⟨hm, hl⟩
          have heq := congrArg e hm
          rw [he_mul] at heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          have hx := hlen x
          have hy := hlen y
          rw [← h1] at hx
          exact ⟨h1.symm, ⟨h2, by omega⟩⟩
        · rintro ⟨h1, ⟨h2, hl2⟩⟩
          refine ⟨e.injective ?_, ?_⟩
          · rw [he_mul]; exact Prod.ext h1.symm h2
          · rw [hlen x, hlen y, h1, hl2]
            omega
      by_cases h1 : (e x).1 = (e y).1
      · by_cases h2 : cs₂.simple s * (e y).2 = (e x).2 ∧ cs₂.length (e x).2 = cs₂.length (e y).2 + 1
        · rw [if_pos (hcond.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, one_mul]
          simp [c, hsnot]
        · rw [if_neg (fun hc => h2 (hcond.mp hc).2), if_neg h2, mul_zero]
      · rw [if_neg (fun hc => h1 (hcond.mp hc).1), if_neg h1, zero_mul]
  have hCW_pow : ∀ r x y, (CW ^ r) x y = (Cprod ^ r) (e x) (e y) := by
    intro r
    induction r with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, e.injective.ne hxy]
    | succ r ih =>
      intro x y
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e.toEquiv (fun z => Cprod (e x) z * (Cprod ^ r) z (e y))]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hCW_eq x z, ih z y]; rfl
  have hinj1 : ∀ j, 2 * j < N₁ → ∀ v : W₁ → ℚ,
      (∀ x, cs₁.length x ≠ j → v x = 0) → (C₁ ^ (N₁ - 2 * j)) *ᵥ v = 0 → v = 0 := by
    intro j hj
    exact injective_of_gramDet_ne_zero cs₁ (fun s => (c₁ s : ℚ)) j (N₁ - j) (N₁ - 2 * j) (hc₁ j hj)
  have hinj2 : ∀ j, 2 * j < N₂ → ∀ v : W₂ → ℚ,
      (∀ y, cs₂.length y ≠ j → v y = 0) → (C₂ ^ (N₂ - 2 * j)) *ᵥ v = 0 → v = 0 := by
    intro j hj
    exact injective_of_gramDet_ne_zero cs₂ (fun s => (c₂ s : ℚ)) j (N₂ - j) (N₂ - 2 * j) (hc₂ j hj)
  have hstep1 : ∀ x y, C₁ x y ≠ 0 → cs₁.length x = cs₁.length y + 1 := by
    intro x y hne; by_contra hl; exact hne (by simp [C₁, hl])
  have hstep2 : ∀ x y, C₂ x y ≠ 0 → cs₂.length x = cs₂.length y + 1 := by
    intro x y hne; by_contra hl; exact hne (by simp [C₂, hl])
  have hprod_inj := hkunneth cs₁.length cs₂.length N₁ N₂
    (fun x => Finset.le_sup (f := cs₁.length) (Finset.mem_univ x))
    (fun y => Finset.le_sup (f := cs₂.length) (Finset.mem_univ y))
    C₁ C₂ hstep1 hstep2 hinj1 hinj2 i (by omega)
  have hW_inj : ∀ v : W → ℚ, (∀ x, cs.length x ≠ i → v x = 0) → (CW ^ (N - 2 * i)) *ᵥ v = 0 → v = 0 := by
    intro v hvdeg hvzero
    let u : W₁ × W₂ → ℚ := fun p => v (e.symm p)
    have hudeg : ∀ p : W₁ × W₂, cs₁.length p.1 + cs₂.length p.2 ≠ i → u p = 0 := by
      intro p hp
      apply hvdeg (e.symm p)
      rw [hlen (e.symm p)]
      simpa using hp
    have huzero : (Cprod ^ (N₁ + N₂ - 2 * i)) *ᵥ u = 0 := by
      ext p
      have hmul : ((Cprod ^ (N₁ + N₂ - 2 * i)) *ᵥ u) p = ((CW ^ (N - 2 * i)) *ᵥ v) (e.symm p) := by
        rw [← hN_eq]
        simp only [Matrix.mulVec, dotProduct, u]
        rw [← Equiv.sum_comp e.toEquiv (fun q => (Cprod ^ (N - 2 * i)) p q * v (e.symm q))]
        refine Finset.sum_congr rfl fun y _ => ?_
        change (Cprod ^ (N - 2 * i)) p (e y) * v (e.symm (e y)) = (CW ^ (N - 2 * i)) (e.symm p) y * v y
        conv_lhs => rw [← e.apply_symm_apply p]
        rw [← hCW_pow (N - 2 * i) (e.symm p) y, e.symm_apply_apply]
      rw [hmul, hvzero]; rfl
    have hu0 := hprod_inj u hudeg huzero
    ext w
    have := congrFun hu0 (e w)
    simpa [u] using this
  have hdetQ := gramDet_ne_zero_of_injective cs (fun s => (c s : ℚ)) i (N - i) (N - 2 * i) (by omega) hW_inj
  exact mod_witness_of_int_gramDet_ne_zero cs c i hdetQ

open Classical in
/-- Simply-laced irreducible finite Coxeter systems of rank at least `3` at positive degree
`i ≥ 1`. -/
def H1 : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W),
    3 ≤ Fintype.card B →
    (∀ S : Set B, S.Nonempty → Sᶜ.Nonempty → ∃ s ∈ S, ∃ t ∈ Sᶜ, M s t ≠ 2) →
    (∀ s t : B, M s t ≠ 0 ∧ M s t ≤ 3) →
    ∀ i : ℕ, 1 ≤ i → 2 * i < Finset.univ.sup cs.length →
      ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
        let N := Finset.univ.sup cs.length
        let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
          ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
        let A := (C ^ (N - 2 * i)).submatrix
          (Subtype.val : {w : W // cs.length w = N - i} → W)
          (Subtype.val : {w : W // cs.length w = i} → W)
        (Aᵀ * A).det ≠ 0

open Classical in
/-- Non-simply-laced irreducible finite Coxeter systems of rank at least `3` at positive degree
`i ≥ 1`. -/
def H2 : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W),
    3 ≤ Fintype.card B →
    (∀ S : Set B, S.Nonempty → Sᶜ.Nonempty → ∃ s ∈ S, ∃ t ∈ Sᶜ, M s t ≠ 2) →
    ¬ (∀ s t : B, M s t ≠ 0 ∧ M s t ≤ 3) →
    ∀ i : ℕ, 1 ≤ i → 2 * i < Finset.univ.sup cs.length →
      ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
        let N := Finset.univ.sup cs.length
        let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
          ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
        let A := (C ^ (N - 2 * i)).submatrix
          (Subtype.val : {w : W // cs.length w = N - i} → W)
          (Subtype.val : {w : W // cs.length w = i} → W)
        (Aᵀ * A).det ≠ 0

theorem main : H1 → H2 → OMA.R_mo_260020_R1.H2 := by
  classical
  intro h1 h2
  suffices hall : ∀ (n : ℕ) (B W : Type) [Fintype B] [Group W] [Fintype W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
      Fintype.card B = n →
      ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
        ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
          let N := Finset.univ.sup cs.length
          let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
            ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
          let A := (C ^ (N - 2 * i)).submatrix
            (Subtype.val : {w : W // cs.length w = N - i} → W)
            (Subtype.val : {w : W // cs.length w = i} → W)
          (Aᵀ * A).det ≠ 0 by
    intro B W _ _ _ M cs i hi
    exact hall (Fintype.card B) B W M cs rfl i hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B W _ _ _ M cs hcard i hi
    by_cases hi0 : i = 0
    · subst hi0
      exact h2_i0 B W M cs hi
    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    by_cases hc1 : Fintype.card B ≤ 1
    · exfalso
      have hN1 : Finset.univ.sup cs.length ≤ 1 :=
        Finset.sup_le fun w _ => length_le_one_of_card_le_one cs hc1 w
      omega
    by_cases hc2 : Fintype.card B = 2
    · exact h2_rank2 B W M cs hc2 i hi hi1
    have hc3 : 3 ≤ Fintype.card B := by omega
    by_cases hirr : ∀ S : Set B, S.Nonempty → Sᶜ.Nonempty → ∃ s ∈ S, ∃ t ∈ Sᶜ, M s t ≠ 2
    · by_cases hsl : ∀ s t : B, M s t ≠ 0 ∧ M s t ≤ 3
      · exact h1 B W M cs hc3 hirr hsl i hi1 hi
      · exact h2 B W M cs hc3 hirr hsl i hi1 hi
    · push Not at hirr
      obtain ⟨S, hS, hSc, hcomm⟩ := hirr
      exact h2_of_reducible (fun deg₁ deg₂ N₁ N₂ hN₁ hN₂ C₁ C₂ hs₁ hs₂ hi₁ hi₂ =>
        kunneth_injective deg₁ deg₂ N₁ N₂ hN₁ hN₂ C₁ C₂ hs₁ hs₂ hi₁ hi₂)
        cs S hS hSc hcomm
        (fun B' W' _ _ _ M' cs' hlt j hj =>
          ih (Fintype.card B') (by omega) B' W' M' cs' rfl j hj)
        i hi

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_260020_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro h
    exact ⟨fun B W _ _ _ M cs _ _ _ i _ hi => h B W M cs i hi,
           fun B W _ _ _ M cs _ _ _ i _ hi => h B W M cs i hi⟩

end OMA.R_mo_260020_R1_H2_R1
