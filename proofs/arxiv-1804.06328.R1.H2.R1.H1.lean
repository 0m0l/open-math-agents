import OMAReductions.R_arxiv_1804_06328_R1_H2_R1
import Mathlib

/-!
# Integral character norms and strict difference counts

A squared character sum of a formally dual set is both rational and
integral over the integers. Clearing its denominator gives the
divisibility claim. If a nonzero difference attains full multiplicity
then every translate by the subgroup it generates preserves the set,
contrary to primitivity.
-/

namespace DualIntegral
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma strict {N : ℕ} [NeZero N] {T : Finset (ZMod N)}
    (ht : IsPrimitive T) (y : ZMod N) (hy : y ≠ 0) : nu T y < T.card := by
  by_contra! h
  have move (t : ZMod N) (e : t ∈ T) : t+y ∈ T := by
    by_contra fail
    have le : nu T y ≤ (T.erase t).card := by
      unfold nu
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hp',v⟩ := Finset.mem_filter.mp hp
        obtain ⟨a,b⟩ := Finset.mem_product.mp hp'
        refine Finset.mem_erase.mpr ⟨?_,b⟩
        intro eq
        apply fail
        rw [← eq,v,add_comm,sub_add_cancel]
        exact a
      · intro p hp q hq eq
        have v := (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
        rw [eq] at v
        exact Prod.ext (sub_left_inj.mp v) eq
    exact (Finset.card_erase_lt_of_mem e).not_ge (h.trans le)
  apply ht.2 (AddSubgroup.zmultiples y) (AddSubgroup.zmultiples_ne_bot.mpr hy)
  intro t et x ex
  obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ex
  have multiple (n : ℕ) : t+n • y ∈ T := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact move _ ih
  simpa only [nsmul_eq_mul,ZMod.natCast_zmod_val,zsmul_eq_mul] using multiple (i : ZMod N).val

private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ)*x=(a : ℂ)) : b ∣ a := by
  let q : ℚ := (a:ℚ)/b
  have ne : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q=x := by
    simp only [q,map_div₀,map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm,h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R:=ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b:ℚ) * (z:ℚ) = (a:ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z,by exact_mod_cast e.symm⟩

theorem solve : ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive T →
    ∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card) := by
  intro N _ S T dual ht y
  refine ⟨?_,strict ht y⟩
  apply integer_test dual.2.1.card_pos (((‖∑ s ∈ S, chi N y s‖ : ℝ) : ℂ)^2)
  · rw [norm_sq_sum_chi_eq]
    refine IsIntegral.sum _ (fun x _ => IsIntegral.mul (isIntegral_natCast _) ?_)
    apply IsIntegral.of_pow (NeZero.pos N)
    rw [← chi_nsmul_right,nsmul_eq_mul,ZMod.natCast_self,zero_mul,chi_zero_right]
    exact isIntegral_one
  · exact_mod_cast dual.2.2 y

end DualIntegral

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1.H1 := DualIntegral.solve
