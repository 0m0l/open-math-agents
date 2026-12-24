import OMAStatements.S_mo_92855
import Mathlib
-- Credit: @pankajarm

namespace X117B

open Equiv

lemma conjpow {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    ∀ k : ℕ, k.Coprime (orderOf σ) → IsConj (σ ^ k) σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => intro k _; simp
  | base_cycles σ hσ =>
    intro k hk
    exact (hσ.pow_iff.2 hk).isConj hσ (by rw [Perm.support_pow_coprime hk])
  | induction_disjoint σ τ hd hc ihσ ihτ =>
    intro k hk
    rw [hd.commute.mul_pow]
    rw [hd.orderOf] at hk
    exact Perm.Disjoint.isConj_mul (ihσ k (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) hk))
      (ihτ k (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _) hk))
      (hd.pow_disjoint_pow k k) hd

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma char_isConj (ρ : Representation ℂ G V) {a b : G} (h : IsConj a b) :
    ρ.character a = ρ.character b := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact (ρ.char_conj a c).symm

lemma integ (ρ : Representation ℂ G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  have hm : 0 < orderOf g := orderOf_pos g
  have hf : ρ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  unfold Representation.character
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine Multiset.sum_induction (IsIntegral ℤ) _ (fun a b ha hb => ha.add hb) isIntegral_zero ?_
  intro μ hμ
  have hr : (ρ g).charpoly.IsRoot μ := (Polynomial.mem_roots'.1 hμ).2
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hr
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  have h1 : ∀ j : ℕ, (ρ g ^ j) v = μ ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul, pow_succ]
  have h2 := h1 (orderOf g)
  rw [hf, Module.End.one_apply] at h2
  have h3 : μ ^ orderOf g = 1 := by
    have hv0 := hv.2
    by_contra hne
    have : (μ ^ orderOf g - 1) • v = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hv0 h
  apply IsIntegral.of_pow hm
  rw [h3]; exact isIntegral_one

lemma rat_int (q : ℚ) (h : IsIntegral ℤ (q : ℂ)) : ∃ z : ℤ, (z : ℂ) = q := by
  have h' : IsIntegral ℤ q := by
    have := (isIntegral_algHom_iff (x := q) (algebraMap ℚ ℂ).toIntAlgHom
      (RingHom.injective _)).1 (by simpa using h)
    exact this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  refine ⟨z, ?_⟩
  rw [← hz]; simp

lemma sumpow (ρ : Representation ℂ G V) (g : G) : ∃ N : ℕ,
    ∑ j ∈ Finset.range (orderOf g), ρ.character (g ^ j) = (orderOf g : ℂ) * N := by
  let H := Subgroup.zpowers g
  let ρ' : Representation ℂ H V := ρ.comp H.subtype
  have hne : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.card_zpowers]; exact_mod_cast (orderOf_pos g).ne'
  haveI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hne
  have h := ρ'.card_inv_mul_sum_char_eq_finrank
  refine ⟨Module.finrank ℂ (Representation.invariants ρ'), ?_⟩
  have hs : ∑ h : H, ρ'.character h = ∑ j ∈ Finset.range (orderOf g), ρ.character (g ^ j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ρ.character (g ^ j))]
    exact (Fintype.sum_equiv (finEquivZPowers (isOfFinOrder_of_finite g)) _ _
      (fun j => rfl)).symm
  rw [← hs, ← h, ← Nat.card_zpowers]
  field_simp
  rfl

lemma ratQ {n : ℕ} (ρ : Representation ℂ (Perm (Fin n)) V) :
    ∀ m : ℕ, ∀ g : Perm (Fin n), orderOf g = m → ∃ q : ℚ, (q : ℂ) = ρ.character g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hg
  have hm : 0 < m := hg ▸ orderOf_pos g
  obtain ⟨N, hN⟩ := sumpow ρ g
  rw [hg] at hN
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j => m.Coprime j)] at hN
  have h1 : ∑ j ∈ (Finset.range m).filter (fun j => m.Coprime j), ρ.character (g ^ j) =
      (Nat.totient m : ℂ) * ρ.character g := by
    rw [Finset.sum_congr rfl (g := fun _ => ρ.character g), Finset.sum_const, nsmul_eq_mul,
      Nat.totient]
    intro j hj
    apply char_isConj; apply conjpow; rw [hg]; exact (Finset.mem_filter.1 hj).2.symm
  have h2 : ∃ s : ℚ, (s : ℂ) =
      ∑ j ∈ (Finset.range m).filter (fun j => ¬ m.Coprime j), ρ.character (g ^ j) := by
    apply Finset.sum_induction _ (fun x => ∃ s : ℚ, (s : ℂ) = x)
    · rintro a b ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
    · intro j hj
      obtain ⟨_, hj2⟩ := Finset.mem_filter.1 hj
      by_cases hj0 : j = 0
      · subst hj0
        have : m ≠ 1 := fun h => hj2 (by rw [h]; exact Nat.coprime_one_left 0)
        exact ih 1 (by omega) _ (by simp)
      · refine ih (m / Nat.gcd m j) ?_ _ (by rw [orderOf_pow' g hj0, hg])
        apply Nat.div_lt_self hm
        have : Nat.gcd m j ≠ 0 := (Nat.gcd_pos_of_pos_left j hm).ne'
        have : Nat.gcd m j ≠ 1 := hj2
        omega
  obtain ⟨s, hs⟩ := h2
  refine ⟨((m : ℚ) * N - s) / Nat.totient m, ?_⟩
  have ht : (Nat.totient m : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hm).ne'
  push_cast
  rw [div_eq_iff ht, hs]
  linear_combination h1 - hN

end X117B

theorem OMA.solution : type_of% @OMA.S_mo_92855.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n V _ _ _ ρ _
    have hz : ∀ σ, ∃ z : ℤ, (z : ℂ) = ρ.character σ := fun σ => by
      obtain ⟨q, hq⟩ := X117B.ratQ ρ _ σ rfl
      obtain ⟨z, hz⟩ := X117B.rat_int q (hq ▸ X117B.integ ρ σ)
      exact ⟨z, hz.trans hq⟩
    choose c hc using hz
    exact ⟨c, hc, fun c' hc' => funext fun σ => Int.cast_injective ((hc' σ).trans (hc σ).symm)⟩
  · intro R _ n c A
    simp [OMA.S_mo_92855.immanant, Matrix.map_apply]
  · intro R _ n A
    constructor
    · rw [← Matrix.det_transpose, Matrix.det_apply]
      simp [OMA.S_mo_92855.immanant, Units.smul_def, zsmul_eq_mul]
    · rw [← Matrix.permanent_transpose]
      simp [OMA.S_mo_92855.immanant, Matrix.permanent]
