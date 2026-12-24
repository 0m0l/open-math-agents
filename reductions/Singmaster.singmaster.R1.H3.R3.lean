import OMAReductions.R_Singmaster_singmaster_R1

-- Credit: @famininoo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43bdb127d2857c60f54d9f8c662b6d04f05f3b2c/reductions/Singmaster.singmaster.R1.H3.R1.lean (@galkatz373, existing finiteness and reflection code).
-- Source: https://github.com/famininoo/singmaster-lean/releases/tag/v1.0.0 (public outside cutoff).
-- Adapted with GPT-6.2 Astra.

namespace OMA.R_Singmaster_singmaster_R1_H3_R3
open Finset

private theorem choose_strictMono_left {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (hlt : n₁ < n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  induction n₂, hlt using Nat.le_induction with
  | base =>
    have hkeq : (k - 1).succ = k := by omega
    have hpos : 0 < Nat.choose n₁ (k - 1) := Nat.choose_pos (by omega)
    conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
    rw [hkeq]
    omega
  | succ m hm ih =>
    have hstep : Nat.choose m k < Nat.choose (m + 1) k := by
      have hkeq : (k - 1).succ = k := by omega
      have hpos : 0 < Nat.choose m (k - 1) := Nat.choose_pos (by omega)
      conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
      rw [hkeq]
      omega
    exact lt_trans ih hstep

private theorem choose_ge_self {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    by_cases hkm : k = m
    · subst hkm
      rw [← Nat.choose_symm (by omega : k ≤ k + 1), show k + 1 - k = 1 by omega]
      simp
    have hkeq : (k - 1).succ = k := by omega
    have h1 : m ≤ Nat.choose m k := ih hk (by omega)
    have h2 : 1 ≤ Nat.choose m (k - 1) := Nat.choose_pos (by omega)
    conv_rhs => rw [← hkeq, Nat.choose_succ_succ]
    rw [hkeq]
    omega

private theorem solutions_finite (t : ℕ) : (Singmaster.solutions t).Finite := by
  have hsub : Singmaster.solutions t ⊆
      ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨n, k⟩ ⟨hk1, hkn, hch⟩
    have hnt : n ≤ t := hch ▸ choose_ge_self hk1 hkn
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, hnt⟩, ⟨hk1, by omega⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/- These targets mirror the previously published power cut, not the
new sharpened conjecture asking whether eight works everywhere. -/
def H1 : Prop :=
  ∃ m : ℕ, ∀ t : ℕ,
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      m + 2 ≤ p.2 ∧ p.2 ^ (m + 2) < p.1}.ncard ≤ 1

def H2 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ t : ℕ,
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      (p.2 : ℝ) < Real.exp (Real.log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ∧
      p.1 ≤ p.2 ^ d}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1.H3 := by
  rintro ⟨m, hOut⟩ hTrans
  obtain ⟨C, hC⟩ := hTrans (m + 2)
  refine ⟨2 * ((m + 2) + 1 + C), ?_⟩
  intro t _

  let L : ℕ → ℝ := fun n => Real.exp (Real.log (n : ℝ) ^ ((3 : ℝ) / 4))
  let E : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ ¬ (L p.1 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) + L p.1 ≤ (p.1 : ℝ))}
  let EL : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧ (p.2 : ℝ) < L p.1}
  let swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  have hEL_fin : EL.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hE_sub : E ⊆ EL ∪ swap '' EL := by
    rintro ⟨n, k⟩ ⟨hsol, hnot⟩
    rcases hsol with ⟨hk1, hkn, hch⟩
    have hlt_or : (k : ℝ) < L n ∨ ((n - k : ℕ) : ℝ) < L n := by
      have hsubR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkn)]
      rw [hsubR]
      by_contra hboth
      push Not at hboth
      exact hnot ⟨hboth.1, by linarith only [hboth.2]⟩
    by_cases h2k : 2 * k ≤ n
    · left
      refine ⟨⟨hk1, hkn, hch⟩, h2k, ?_⟩
      rcases hlt_or with hkL | hnkL
      · exact hkL
      · have hle : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n - k)
        exact lt_of_le_of_lt hle hnkL
    · right
      refine ⟨(n, n - k), ⟨⟨by omega, by omega, by rw [Nat.choose_symm (le_of_lt hkn)]; exact hch⟩,
        by omega, ?_⟩, ?_⟩
      · rcases hlt_or with hkL | hnkL
        · have hle : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n - k ≤ k)
          exact lt_of_le_of_lt hle hkL
        · exact hnkL
      · dsimp only [swap]; ext <;> simp; omega
  have hE_le : E.ncard ≤ 2 * EL.ncard := by
    have hfin_u : (EL ∪ swap '' EL).Finite := hEL_fin.union (hEL_fin.image swap)
    calc E.ncard ≤ (EL ∪ swap '' EL).ncard := Set.ncard_le_ncard hE_sub hfin_u
      _ ≤ EL.ncard + (swap '' EL).ncard := Set.ncard_union_le EL (swap '' EL)
      _ ≤ EL.ncard + EL.ncard := Nat.add_le_add_left (Set.ncard_image_le hEL_fin) _
      _ = 2 * EL.ncard := by ring
  let S0 : Set (ℕ × ℕ) := {p | p ∈ EL ∧ p.2 < m + 2}
  let S1 : Set (ℕ × ℕ) := {p | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      m + 2 ≤ p.2 ∧ p.2 ^ (m + 2) < p.1}
  let S2 : Set (ℕ × ℕ) := {p | p ∈ Singmaster.solutions t ∧ 2 * p.2 ≤ p.1 ∧
      (p.2 : ℝ) < L p.1 ∧ p.1 ≤ p.2 ^ (m + 2)}
  have hS0_fin : S0.Finite := hEL_fin.subset (fun _ hp => hp.1)
  have hS1_fin : S1.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hS2_fin : S2.Finite := (solutions_finite t).subset (fun _ hp => hp.1)
  have hS0_card : S0.ncard ≤ m + 2 := by
    have hi : Set.InjOn Prod.snd S0 := by
      rintro ⟨a,k⟩ ha ⟨b,l⟩ hb heq
      change k = l at heq
      subst l
      have ha1 := ha.1.1.1
      have ha2 := ha.1.1.2.1
      have ha3 := ha.1.1.2.2
      have hb2 := hb.1.1.2.1
      have hb3 := hb.1.1.2.2
      have hrow : a = b := by
        rcases lt_trichotomy a b with hlt | h | hgt
        · exact False.elim ((choose_strictMono_left ha1 ha2.le hlt).ne (ha3.trans hb3.symm))
        · exact h
        · exact False.elim ((choose_strictMono_left ha1 hb2.le hgt).ne (hb3.trans ha3.symm))
      exact Prod.ext hrow rfl
    have hf : (Finset.range (m + 2) : Set ℕ).Finite := Finset.finite_toSet _
    simpa only [Set.ncard_coe_finset, Finset.card_range] using
      Set.ncard_le_ncard_of_injOn Prod.snd (fun _ h => Finset.mem_range.mpr h.2) hi hf
  have hEL_sub : EL ⊆ (S0 ∪ S1) ∪ S2 := by
    intro p hp
    by_cases small : p.2 < m + 2
    · exact Or.inl (Or.inl ⟨hp, small⟩)
    · by_cases hout : p.2 ^ (m + 2) < p.1
      · exact Or.inl (Or.inr ⟨hp.1, hp.2.1, Nat.le_of_not_lt small, hout⟩)
      · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, Nat.le_of_not_lt hout⟩
  have hEL_card : EL.ncard ≤ (m + 2) + 1 + C := by
    have hu := Set.ncard_le_ncard hEL_sub ((hS0_fin.union hS1_fin).union hS2_fin)
    have hu₁ := Set.ncard_union_le (S0 ∪ S1) S2
    have hu₂ := Set.ncard_union_le S0 S1
    have ha : S1.ncard ≤ 1 := hOut t
    have hb : S2.ncard ≤ C := hC t
    omega
  exact hE_le.trans (Nat.mul_le_mul_left 2 hEL_card)

end OMA.R_Singmaster_singmaster_R1_H3_R3

