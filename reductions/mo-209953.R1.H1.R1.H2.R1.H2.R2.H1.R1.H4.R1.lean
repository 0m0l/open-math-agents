import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Simple groups of order 20160: the centralizer of an element of order 5

Let `s` have order 5. Sylow's theorem, the transfer theorem of Burnside and the lower bound 8 for
the index of a proper subgroup leave few orders for the centralizer of `s`. Order 5 is excluded by
assumption. Order 15 is the case of the alternating group of degree 8 (`H1`). A multiple of 7
gives an element of order 35 (`H2`). The other orders are in `H3`.

Proved here: the list of orders (`sylow_data`, `num5`), the index bound (`index_ge`) and the fact
that a simple group of order 20160 with a subgroup of index 8 is alternating
(`alternating_of_index`).

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1

section Kit

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
theorem perm_injective (H : Subgroup G) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]
  rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH

theorem not_comm (hG : Nat.card G = 20160) : ¬ IsMulCommutative G := by
  intro hc
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; norm_num)
  have hn : (zpowers x).Normal := ⟨fun a ha g => by
    rw [hc.is_comm.comm g a, mul_inv_cancel_right]; exact ha⟩
  have h5 : Nat.card (zpowers x) = 5 := by rw [Nat.card_zpowers, hx]
  rcases hn.eq_bot_or_eq_top with h | h
  · rw [h, Subgroup.card_bot] at h5; omega
  · rw [h, Subgroup.card_top, hG] at h5; omega

theorem index_ge (hG : Nat.card G = 20160) (H : Subgroup G) (hH : H ≠ ⊤) : 8 ≤ H.index := by
  by_contra! h
  have h1 := Nat.card_le_card_of_injective _ (perm_injective H hH)
  rw [Nat.card_perm, hG] at h1
  have h2 : (Nat.card (G ⧸ H)).factorial ≤ Nat.factorial 7 :=
    Nat.factorial_le (by have : Nat.card (G ⧸ H) = H.index := rfl
                         omega)
  have h3 : Nat.factorial 7 = 5040 := by decide
  omega

/-- A simple group of order 20160 with a subgroup of index 8 is alternating. -/
theorem alternating_of_index (hG : Nat.card G = 20160) (H : Subgroup G) (hH : H.index = 8) :
    Nonempty (G ≃* alternatingGroup (Fin 8)) := by
  classical
  have hne : H ≠ ⊤ := by rintro rfl; rw [Subgroup.index_top] at hH; omega
  have e : (G ⧸ H) ≃ Fin 8 := Finite.equivFinOfCardEq hH
  let f : G →* Equiv.Perm (Fin 8) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hf : Function.Injective f := e.permCongrHom.injective.comp (perm_injective H hne)
  have hcard : Nat.card f.range = 20160 := by
    rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have h8 : Nat.card (Equiv.Perm (Fin 8)) = 40320 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hi : f.range.index = 2 := by
    have := f.range.card_mul_index
    rw [hcard, h8] at this; omega
  have := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr this)⟩

/-- Sylow data for an element `x` whose order is a prime that divides the group order once. -/
theorem sylow_data (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime) (x : G)
    (hx : orderOf x = p) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    ∃ e : ℕ, e ∣ p - 1 ∧ e ≠ 1 ∧ (normalizer (zpowers x : Set G)).index % p = 1 ∧
      Nat.card (centralizer {x}) * e = Nat.card (normalizer (zpowers x : Set G)) ∧
      normalizer (zpowers x : Set G) ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hd : p ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
    have h3 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2
    omega
  let P : Sylow p G := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup G) = zpowers x := rfl
  have hcent : centralizer ((zpowers x : Subgroup G) : Set G) = centralizer {x} := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (Subgroup.mem_zpowers x)).symm
    · rintro h y ⟨k, rfl⟩
      exact ((show Commute g x from h).zpow_right k).symm
  have hle : centralizer {x} ≤ normalizer (zpowers x : Set G) := by
    rw [← hcent]; exact Subgroup.centralizer_le_normalizer _
  refine ⟨(centralizer {x}).relIndex (normalizer (zpowers x : Set G)), ?_, ?_, ?_, ?_, ?_⟩
  · have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (zpowers x).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcent, IsCyclic.card_mulAut, hcx,
      Nat.totient_prime hp] at key
    exact key
  · intro h
    have hNC : normalizer ((P : Subgroup G) : Set G) ≤ centralizer ((P : Subgroup G) : Set G) := by
      rw [hP, hcent]; exact Subgroup.relIndex_eq_one.mp h
    have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
    rcases (inferInstance : (MonoidHom.transferSylow P hNC).ker.Normal).eq_bot_or_eq_top
      with hb | ht
    · rw [hb, Subgroup.isComplement'_bot_left, hP] at hc
      refine hnc ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc ▸ Subgroup.mem_top a : a ∈ zpowers x)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc ▸ Subgroup.mem_top b : b ∈ zpowers x)
      exact (Commute.refl x).zpow_zpow i j
    · rw [ht, Subgroup.isComplement'_top_left, hP] at hc
      rw [hc, Subgroup.card_bot] at hcx
      exact hp.one_lt.ne hcx
  · have h1 := card_sylow_modEq_one p G
    rw [P.card_eq_index_normalizer] at h1
    have h3 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    exact (show (normalizer (zpowers x : Set G)).index % p = 1 % p from h1).trans h3
  · have := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rwa [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
  · intro h
    have hn : (zpowers x).Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.card_bot] at hcx; exact hp.one_lt.ne hcx
    · refine hnc ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (h ▸ Subgroup.mem_top a : a ∈ zpowers x)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (h ▸ Subgroup.mem_top b : b ∈ zpowers x)
      exact (Commute.refl x).zpow_zpow i j

end Kit

theorem num5 : ∀ m < 505, ∀ e ∈ [2, 4], 4032 % (m * e) = 0 → 4032 / (m * e) % 5 = 1 →
    5 * m ∈ [5, 15, 30, 40, 80, 90, 180, 240, 480] ∨ m % 7 = 0 := by decide +kernel

/-- **The alternating case.** If the centralizer of an element of order 5 has order 15, there is
a subgroup of index 8. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ s : S, orderOf s = 5 → Nat.card (centralizer {s}) = 15 → ∃ H : Subgroup S, H.index = 8

/-- **No element of order 35.** -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ s : S, orderOf s ≠ 35

/-- **Exclusion of the other centralizer orders.** -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ s : S, orderOf s = 5 → Nat.card (centralizer {s}) ∉ [30, 40, 80, 90, 180, 240, 480]

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3 S _ _ _ hG hs
  have hnc := not_comm hG
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := S) 5 (by rw [hG]; norm_num)
  obtain ⟨e, he, he1, hn, hce, hnt⟩ := sylow_data hnc (by norm_num) x hx (by rw [hG]; norm_num)
  have hi := index_ge hG _ hnt
  have hcard := (normalizer (zpowers x : Set S)).card_mul_index
  rw [← hce, hG] at hcard
  have hx5 : 5 ∣ Nat.card (centralizer {x}) := by
    have := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
      centralizer {x})
    rwa [← Subgroup.orderOf_coe, hx] at this
  obtain ⟨m, hm⟩ := hx5
  have he2 : e ∈ [2, 4] := by
    have : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> simp_all
  generalize (normalizer (zpowers x : Set S)).index = n at *
  have hme : m * e * n = 4032 := by rw [hm] at hcard; linarith
  have hnpos : 0 < n := by omega
  have hm5 : m < 505 := by
    have : 2 ≤ e := by simp at he2; omega
    have h16 : m * 2 * 8 ≤ m * e * n := Nat.mul_le_mul (Nat.mul_le_mul_left m this) hi
    omega
  have hpos : 0 < m * e := Nat.pos_of_mul_pos_right (hme ▸ by norm_num : 0 < m * e * n)
  have hdiv : 4032 / (m * e) = n := by rw [← hme]; exact Nat.mul_div_cancel_left n hpos
  rcases num5 m hm5 e he2 (by rw [← hme]; exact Nat.mul_mod_right _ _) (by rw [hdiv]; exact hn)
    with h | h
  · rw [← hm] at h
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (hs x)
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨H, hH⟩ := h1 S hG x hx h
        exact ⟨8, alternating_of_index hG H hH⟩
      · exact absurd h (h3 S hG x hx)
  · exfalso
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 7
      (hm ▸ (Nat.dvd_of_mod_eq_zero h).mul_left 5)
    rw [← Subgroup.orderOf_coe] at hy
    have hc : Commute (y : S) x := Subgroup.mem_centralizer_singleton_iff.mp y.property
    apply h2 S hG (y * x)
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; norm_num), hx, hy]

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1
