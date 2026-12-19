import OMAReductions.R_wp_mckay_conjecture_R1

namespace OMA.R_wp_mckay_conjecture_R1_H2_R1

open CategoryTheory OMA.S_wp_mckay_conjecture

/-- Prime `p = 2` case of the McKay conjecture for finite permutation subgroups with a
non-normal Sylow `2`-subgroup: every such subgroup `H ≤ S_n` (`n ≥ 3`) is non-abelian of
order `≥ 6` with Sylow normalizer index `≥ 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (P : Sylow 2 H),
    3 ≤ n → 6 ≤ Nat.card H → 2 ∣ Nat.card H → ¬ (P : Subgroup H).Normal →
    3 ≤ (Subgroup.normalizer (P : Set H)).index →
    (∃ a b : H, a * b ≠ b * a) →
    p'Count H 2 = p'Count (Subgroup.normalizer (P : Set H)) 2

/-- Odd prime `p ≥ 3` case of the McKay conjecture for finite permutation subgroups with a
non-normal Sylow `p`-subgroup: every such subgroup `H ≤ S_n` satisfies `4 ≤ n`, `3 ≤ p ≤ n`,
`p * (p + 1) ≤ |H|`, Sylow normalizer index `≥ p + 1`, and is non-abelian. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (p : ℕ) [Fact p.Prime] (P : Sylow p H),
    4 ≤ n → 3 ≤ p → p ≤ n → p * (p + 1) ≤ Nat.card H → p ∣ Nat.card H →
    ¬ (P : Subgroup H).Normal →
    p + 1 ≤ (Subgroup.normalizer (P : Set H)).index →
    (∃ a b : H, a * b ≠ b * a) →
    p'Count H p = p'Count (Subgroup.normalizer (P : Set H)) p

section

/-- If a prime `p` divides the order of a subgroup `H ≤ S_n`, then `p ≤ n`. -/
private lemma prime_le_of_dvd_card_perm_subgroup {n p : ℕ} (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin n))) (hdvd : p ∣ Nat.card H) : p ≤ n := by
  have hsub : Nat.card H ∣ Nat.card (Equiv.Perm (Fin n)) :=
    Subgroup.card_subgroup_dvd_card H
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hfac : p ∣ n.factorial := dvd_trans hdvd (hperm ▸ hsub)
  exact hp.dvd_factorial.mp hfac

/-- If `P` is a non-normal Sylow `p`-subgroup of a finite group `G`, then the index of its
normalizer satisfies `p + 1 ≤ [G : N_G(P)]`. -/
private lemma sylow_normalizer_index_ge {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hnn : ¬ (P : Subgroup G).Normal) :
    p + 1 ≤ (Subgroup.normalizer (P : Set G)).index := by
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    exact hnn (Subgroup.normalizer_eq_top_iff.mp htop)
  have hidx_ne1 : N.index ≠ 1 := by
    intro h1
    exact hN_ne_top (Subgroup.index_eq_one.mp h1)
  have hcard_eq : Nat.card (Sylow p G) = N.index := by
    have heq := Nat.card_congr (Sylow.equivQuotientNormalizer P)
    simpa [N, Subgroup.index] using heq
  have hmod : N.index ≡ 1 [MOD p] := by
    rw [← hcard_eq]
    exact card_sylow_modEq_one p G
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hrem : N.index % p = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hmod
  have hdiv : p * (N.index / p) + 1 = N.index := by
    simpa [hrem] using Nat.div_add_mod N.index p
  have hq_pos : 0 < N.index / p := by
    by_contra hq0
    have hq : N.index / p = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq, mul_zero, zero_add] at hdiv
    exact hidx_ne1 hdiv.symm
  have hmul : p ≤ p * (N.index / p) := Nat.le_mul_of_pos_right p hq_pos
  show p + 1 ≤ N.index
  omega

/-- If `p ∣ |G|` and `P` is a non-normal Sylow `p`-subgroup of a finite group `G`, then
`p * (p + 1) ≤ |G|`. -/
private lemma card_ge_mul_succ_of_nonnormal_sylow {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hdvd : p ∣ Nat.card G)
    (hnn : ¬ (P : Subgroup G).Normal) :
    p * (p + 1) ≤ Nat.card G := by
  let N : Subgroup G := Subgroup.normalizer (P : Set G)
  have hp : p.Prime := Fact.out
  have hcardG_ne0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac_pos : 1 ≤ (Nat.card G).factorization p :=
    (hp.dvd_iff_one_le_factorization hcardG_ne0).mp hdvd
  have hp_le_P : p ≤ Nat.card (P : Subgroup G) := by
    rw [Sylow.card_eq_multiplicity P]
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (Nat.card G).factorization p := Nat.pow_le_pow_right hp.pos hfac_pos
  have hP_le_N : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hcardP_le_N : Nat.card (P : Subgroup G) ≤ Nat.card N := by
    have hinj : Function.Injective (Subgroup.inclusion hP_le_N) :=
      Subgroup.inclusion_injective hP_le_N
    exact Nat.card_le_card_of_injective _ hinj
  have hp_le_N : p ≤ Nat.card N := le_trans hp_le_P hcardP_le_N
  have hidx_ge : p + 1 ≤ N.index := sylow_normalizer_index_ge P hnn
  have hlag : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
  calc
    p * (p + 1) ≤ Nat.card N * N.index := Nat.mul_le_mul hp_le_N hidx_ge
    _ = Nat.card G := hlag

/-- Any group containing a non-normal subgroup is non-abelian. -/
private lemma exists_noncomm_of_not_normal {G : Type} [Group G] {K : Subgroup G}
    (hnn : ¬ K.Normal) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  apply hnn
  refine ⟨fun n hn g => ?_⟩
  have hc : g * n * g⁻¹ = n := by
    rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]
  simpa [hc] using hn

end

theorem main : H1 → H2 → OMA.R_wp_mckay_conjecture_R1.H2 := by
  intro h1 h2 n H p hp P hn3 hdvd hnn
  have hp_prime : p.Prime := hp.out
  have hle_n : p ≤ n := prime_le_of_dvd_card_perm_subgroup hp_prime H hdvd
  have hidx : p + 1 ≤ (Subgroup.normalizer (P : Set H)).index :=
    sylow_normalizer_index_ge P hnn
  have hcard : p * (p + 1) ≤ Nat.card H :=
    card_ge_mul_succ_of_nonnormal_sylow P hdvd hnn
  have hnoncomm : ∃ a b : H, a * b ≠ b * a :=
    exists_noncomm_of_not_normal hnn
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 n H P hn3 (by omega) hdvd hnn (by omega) hnoncomm
  · have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hcard12 : 12 ≤ Nat.card H := by nlinarith
    have hcard_le_fac : Nat.card H ≤ n.factorial := by
      have hsub : Nat.card H ∣ Nat.card (Equiv.Perm (Fin n)) :=
        Subgroup.card_subgroup_dvd_card H
      have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rw [hperm] at hsub
      exact Nat.le_of_dvd (Nat.factorial_pos n) hsub
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      have hn_eq3 : n = 3 := by omega
      subst hn_eq3
      have hfac3 : (3 : ℕ).factorial = 6 := by decide
      omega
    exact h2 n H p P hn4 hp3 hle_n hcard hdvd hnn hidx hnoncomm

end OMA.R_wp_mckay_conjecture_R1_H2_R1
