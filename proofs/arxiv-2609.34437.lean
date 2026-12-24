import OMAStatements.S_arxiv_2609_34437
import Mathlib

namespace OMA_Helpers

theorem split (K : Type) [Field K] (v : Kˣ →* Multiplicative ℤ) (π : Kˣ)
    (h : v π = Multiplicative.ofAdd (1 : ℤ)) :
    Nonempty (Kˣ ≃* Multiplicative ℤ × v.ker) := by
  have hz : ∀ n : ℤ, v (π ^ n) = Multiplicative.ofAdd n := by
    intro n
    rw [map_zpow, h, ← ofAdd_zsmul]
    simp
  let f : Multiplicative ℤ × v.ker →* Kˣ :=
    { toFun := fun x => π ^ (Multiplicative.toAdd x.1) * (x.2 : Kˣ)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, Subgroup.coe_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hv : ∀ x, v (f x) = x.1 := by
    intro x
    change v (π ^ (Multiplicative.toAdd x.1) * (x.2 : Kˣ)) = x.1
    rw [map_mul, hz, MonoidHom.mem_ker.mp x.2.2, mul_one, ofAdd_toAdd]
  refine ⟨(MulEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro x y hxy
    have h1 : x.1 = y.1 := by rw [← hv x, ← hv y, hxy]
    refine Prod.ext h1 (Subtype.ext ?_)
    change π ^ (Multiplicative.toAdd x.1) * (x.2 : Kˣ)
      = π ^ (Multiplicative.toAdd y.1) * (y.2 : Kˣ) at hxy
    rw [h1] at hxy
    exact mul_left_cancel hxy
  · intro y
    refine ⟨(v y, ⟨(π ^ (Multiplicative.toAdd (v y)))⁻¹ * y, ?_⟩), ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hz, ofAdd_toAdd, inv_mul_cancel]
    · exact mul_inv_cancel_left _ _

theorem sylow_eq (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G)
    [P.Normal] (hP : IsPGroup p P) (hc : Nat.Coprime p (Nat.card (G ⧸ P)))
    (Q : Sylow p G) : Q.toSubgroup = P := by
  have hnd : ¬ p ∣ P.index := ((Fact.out : p.Prime).coprime_iff_not_dvd).mp hc
  have hle : P ≤ Q.toSubgroup := by
    have h := IsPGroup.to_sup_of_normal_right Q.2 hP
    have := Q.is_maximal' h le_sup_left
    rw [← this]
    exact le_sup_right
  exact (hP.toSylow hnd).is_maximal' Q.2 hle

theorem tower (G : Type) [Group G] (p : ℕ) (m : ℕ) (U : ℕ → Subgroup G)
    [∀ i : ℕ, (U i).Normal] (hbot : U (m + 1) = ⊥)
    (hq : ∀ i : ℕ, i < m →
      IsPGroup p ((U (i + 1)) ⧸ (U (i + 2)).subgroupOf (U (i + 1)))) :
    IsPGroup p (U 1) := by
  have key : ∀ j i : ℕ, i + j = m → ∀ x ∈ U (i + 1), ∃ k : ℕ, x ^ p ^ k = 1 := by
    intro j
    induction j with
    | zero =>
      intro i hi x hx
      obtain rfl : i = m := by omega
      rw [hbot, Subgroup.mem_bot] at hx
      exact ⟨0, by simp [hx]⟩
    | succ j ih =>
      intro i hi x hx
      obtain ⟨k, hk⟩ := hq i (by omega) (QuotientGroup.mk ⟨x, hx⟩)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hk
      obtain ⟨l, hl⟩ := ih (i + 1) (by omega) (x ^ p ^ k) hk
      exact ⟨k + l, by rw [pow_add, pow_mul, hl]⟩
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := key m 0 (by omega) x hx
  exact ⟨k, Subtype.ext hk⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34437.main := by
  refine ⟨OMA_Helpers.split, ?_, ?_, ?_⟩
  · intro p _ k _ _ _
    constructor
    · obtain ⟨n, hp, hn⟩ := FiniteField.card k p
      rw [Fintype.card_eq_nat_card, Nat.card_units, ← Fintype.card_eq_nat_card, hn,
        hp.coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
      have h2 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
      have h3 := (Nat.dvd_sub h1 hd)
      rw [Nat.sub_sub_self h2] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    · intro x
      refine ⟨1, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, pow_one, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · intro G _ _ p _ P _ hP hc Q
    rw [Fintype.card_eq_nat_card] at hc
    exact OMA_Helpers.sylow_eq G p P hP hc Q
  · intro G _ _ p _ m U _ _ hbot _ hc hq
    have h1 := OMA_Helpers.tower G p m U hbot hq
    rw [Fintype.card_eq_nat_card] at hc
    exact ⟨h1, OMA_Helpers.sylow_eq G p (U 1) h1 hc⟩
