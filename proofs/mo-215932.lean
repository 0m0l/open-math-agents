import OMAStatements.S_mo_215932

-- Problem: Largest subgroup of Out(F2^) preserving the Nielsen invariant (MathOverflow 215932)
-- Upstream: formal-conjectures statements/mo-215932.lean (declaration OMA.S_mo_215932.main)
-- Credit: @yhay81
-- a = (1 2)(3 4), b = (0 1 3), d = (0 1 3 2 4): [a, b] has order 5 and [a, d] has order 3.
-- Each pair generates A₅: the generated subgroup has elements of orders 2, 3, 5, so its order is
-- divisible by 30, hence its index is 1 or 2, and index 2 is impossible since A₅ is simple.
-- Conjugate subgroups have the same order, and the commutator subgroups have orders 5 and 3.

namespace OMA.P215932

open Equiv

abbrev A5 := alternatingGroup (Fin 5)

def ea : A5 := ⟨swap 1 2 * swap 3 4, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]⟩
def eb : A5 := ⟨swap 0 3 * swap 0 1, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]⟩
def ed : A5 := ⟨swap 0 4 * swap 0 2 * swap 0 3 * swap 0 1, by simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]⟩

theorem gen (H : Subgroup A5) (x y z : A5) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1)
    (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) : H = ⊤ := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have o2 : orderOf x = 2 := orderOf_eq_prime hx2 hx1
  have o3 : orderOf y = 3 := orderOf_eq_prime hy3 hy1
  have o5 : orderOf z = 5 := orderOf_eq_prime hz5 hz1
  have d2 : 2 ∣ Nat.card H := by
    have := orderOf_dvd_natCard (⟨x, hx⟩ : H); rwa [Subgroup.orderOf_mk, o2] at this
  have d3 : 3 ∣ Nat.card H := by
    have := orderOf_dvd_natCard (⟨y, hy⟩ : H); rwa [Subgroup.orderOf_mk, o3] at this
  have d5 : 5 ∣ Nat.card H := by
    have := orderOf_dvd_natCard (⟨z, hz⟩ : H); rwa [Subgroup.orderOf_mk, o5] at this
  have d30 : 30 ∣ Nat.card H := by
    have d6 : 6 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 d5
  have hG : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hci := H.card_mul_index
  rw [hG] at hci
  have hi : H.index ∣ 2 := by
    obtain ⟨k, hk⟩ := d30
    rw [hk] at hci
    have : 30 * (k * H.index) = 30 * 2 := by rw [← mul_assoc]; omega
    exact ⟨k, by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left (by norm_num) this |>.symm⟩
  have hle : H.index ≤ 2 := Nat.le_of_dvd (by norm_num) hi
  have hpos : H.index ≠ 0 := by intro h; rw [h] at hci; omega
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h | h
  · exact Subgroup.index_eq_one.1 h
  · haveI := Subgroup.normal_of_index_eq_two h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H inferInstance with hb | ht
    · exfalso
      rw [hb, Subgroup.index_bot, hG] at h
      omega
    · exact ht

end OMA.P215932

set_option maxRecDepth 100000 in
open OMA.P215932 in
theorem OMA.solution : type_of% @OMA.S_mo_215932.main := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have c1 : (ea * eb * ea⁻¹ * eb⁻¹) ^ 5 = 1 := by decide
  have c1' : (ea * eb * ea⁻¹ * eb⁻¹) ≠ 1 := by decide
  have c2 : (ea * ed * ea⁻¹ * ed⁻¹) ^ 3 = 1 := by decide
  have c2' : (ea * ed * ea⁻¹ * ed⁻¹) ≠ 1 := by decide
  have hcomm : ∀ (H : Subgroup A5) (u v : A5), u ∈ H → v ∈ H → (u * v * u⁻¹ * v⁻¹) ∈ H := by
    intro H u v hu hv
    exact H.mul_mem (H.mul_mem (H.mul_mem hu hv) (H.inv_mem hu)) (H.inv_mem hv)
  refine ⟨ea, eb, ea, ed, ?_, ?_, ?_⟩
  · have ha : ea ∈ Subgroup.closure ({ea, eb} : Set A5) := Subgroup.subset_closure (by simp)
    have hb : eb ∈ Subgroup.closure ({ea, eb} : Set A5) := Subgroup.subset_closure (by simp)
    exact gen _ ea eb (ea * eb * ea⁻¹ * eb⁻¹) ha hb (hcomm _ _ _ ha hb) (by decide) (by decide) (by decide)
      (by decide) c1 c1'
  · have ha : ea ∈ Subgroup.closure ({ea, ed} : Set A5) := Subgroup.subset_closure (by simp)
    have hd : ed ∈ Subgroup.closure ({ea, ed} : Set A5) := Subgroup.subset_closure (by simp)
    exact gen _ ea (ea * ed * ea⁻¹ * ed⁻¹) ed ha (hcomm _ _ _ ha hd) hd (by decide) (by decide) c2 c2'
      (by decide) (by decide)
  · intro g h
    have e := congrArg (fun K : Subgroup A5 => Nat.card K) h
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, Nat.card_zpowers,
      Nat.card_zpowers, orderOf_eq_prime c1 c1', orderOf_eq_prime c2 c2'] at e
    omega
