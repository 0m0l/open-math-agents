import OMAStatements.S_mo_122015
import Mathlib

open OMA.S_mo_122015

lemma oma122015_one {Q : Type*} [Group Q] (x : Q) (m n : ℕ) (hm : x ^ m = 1) (hn : x ^ n = 1)
    (h : Nat.gcd m n = 1) : x = 1 := by
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [h, Nat.dvd_one, orderOf_eq_one_iff] at hd
  exact hd

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ H N _ hN x g hg hgx
  by_contra hg1
  obtain ⟨t, i, k, hk0, hkl, rfl⟩ := H.stabilizer x g hgx hg1
  apply hN
  have hik : H.inertia i ^ k ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ hg t⁻¹
    simpa [mul_assoc] using this
  have key : ∀ j, ((H.inertia j : G) : G ⧸ N) ^ (branchOrder j) = 1 := by
    intro j
    rw [← QuotientGroup.mk_pow, ← H.inertia_order j, pow_orderOf_eq_one, QuotientGroup.mk_one]
  have hi : ((H.inertia i : G) : G ⧸ N) = 1 := by
    have h1 : ((H.inertia i : G) : G ⧸ N) ^ k = 1 := by
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 hik
    apply oma122015_one _ k (branchOrder i) h1 (key i)
    fin_cases i <;> simp [branchOrder] at hkl ⊢ <;> interval_cases k <;> decide
  have k0 : ((H.inertia 0 : G) : G ⧸ N) ^ 2 = 1 := key 0
  have k1 : ((H.inertia 1 : G) : G ⧸ N) ^ 3 = 1 := key 1
  have k2 : ((H.inertia 2 : G) : G ⧸ N) ^ 7 = 1 := key 2
  have hprod : ((H.inertia 0 : G) : G ⧸ N) * ((H.inertia 1 : G) : G ⧸ N) *
      ((H.inertia 2 : G) : G ⧸ N) = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, H.inertia_product, QuotientGroup.mk_one]
  have hor : ((H.inertia 0 : G) : G ⧸ N) = 1 ∨ ((H.inertia 1 : G) : G ⧸ N) = 1 ∨
      ((H.inertia 2 : G) : G ⧸ N) = 1 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  set a := ((H.inertia 0 : G) : G ⧸ N)
  set b := ((H.inertia 1 : G) : G ⧸ N)
  set c := ((H.inertia 2 : G) : G ⧸ N)
  have hall : a = 1 ∧ b = 1 ∧ c = 1 := by
    rcases hor with ha | hb | hc
    · rw [ha, one_mul] at hprod
      have hcb : c = b⁻¹ := eq_inv_of_mul_eq_one_right hprod
      have hb7 : b ^ 7 = 1 := by
        rw [hcb, inv_pow, inv_eq_one] at k2
        exact k2
      have hb1 : b = 1 := oma122015_one b 3 7 k1 hb7 (by norm_num)
      exact ⟨ha, hb1, by rw [hcb, hb1, inv_one]⟩
    · rw [hb, mul_one] at hprod
      have hca : c = a⁻¹ := eq_inv_of_mul_eq_one_right hprod
      have ha7 : a ^ 7 = 1 := by
        rw [hca, inv_pow, inv_eq_one] at k2
        exact k2
      have ha1 : a = 1 := oma122015_one a 2 7 k0 ha7 (by norm_num)
      exact ⟨ha1, hb, by rw [hca, ha1, inv_one]⟩
    · rw [hc, mul_one] at hprod
      have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right hprod
      have ha3 : a ^ 3 = 1 := by
        rw [hba, inv_pow, inv_eq_one] at k1
        exact k1
      have ha1 : a = 1 := oma122015_one a 2 3 k0 ha3 (by norm_num)
      exact ⟨ha1, by rw [hba, ha1, inv_one], hc⟩
  rw [eq_top_iff, ← H.generates, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  apply (QuotientGroup.eq_one_iff _).1
  fin_cases j
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2
