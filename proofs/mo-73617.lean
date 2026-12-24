import OMAStatements.S_mo_73617
import Mathlib

namespace OMA_H_O

theorem eig {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Module.End K V) (c : K) (v : V) (h : S v = c • v) (n : ℕ) :
    (S ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem p1 (R : Type) [Ring R] (T : R) (m n : ℕ) (hm : 1 ≤ m) (h : (T ^ m - 1) ^ n = 0) :
    T ^ m * (∑ j ∈ Finset.range n, (-1 : R) ^ j * (T ^ m - 1) ^ j) = 1 ∧
    (∑ j ∈ Finset.range n, (-1 : R) ^ j * (T ^ m - 1) ^ j) * T ^ m = 1 ∧ IsUnit T := by
  have e : ∑ j ∈ Finset.range n, (-1 : R) ^ j * (T ^ m - 1) ^ j
      = ∑ j ∈ Finset.range n, (-(T ^ m - 1)) ^ j :=
    Finset.sum_congr rfl fun j _ => (neg_pow _ _).symm
  have h0 : (-(T ^ m - 1)) ^ n = 0 := by rw [neg_pow, h, mul_zero]
  have hT : 1 - (-(T ^ m - 1)) = T ^ m := by abel
  have a := mul_neg_geom_sum (-(T ^ m - 1)) n
  have b := geom_sum_mul_neg (-(T ^ m - 1)) n
  rw [h0, hT, sub_zero] at a b
  rw [e]
  exact ⟨a, b, (isUnit_pow_iff (by omega : m ≠ 0)).1 ⟨⟨T ^ m, _, a, b⟩, rfl⟩⟩

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_73617.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ T m n hm h
    exact OMA_H_O.p1 R T m n hm h
  · intro K V _ _ _ T m n lam v hv h hT
    have h1 := OMA_H_O.eig T lam v hT m
    have h2 : (T ^ m - 1) v = (lam ^ m - 1) • v := by
      rw [LinearMap.sub_apply, h1, sub_smul, one_smul, Module.End.one_apply]
    have h3 := OMA_H_O.eig _ _ v h2 n
    rw [h, LinearMap.zero_apply] at h3
    have h4 := (smul_eq_zero.1 h3.symm).resolve_right hv
    exact sub_eq_zero.1 (by by_contra hc; exact pow_ne_zero n hc h4)
  · intro K A _ _ _ ζ N m n hz h
    rw [smul_pow, hz, one_smul]
    have e := geom_sum_mul (1 + N) m
    rw [add_sub_cancel_left] at e
    have c : Commute (∑ i ∈ Finset.range m, (1 + N) ^ i) N :=
      Commute.sum_left _ _ _ fun i _ =>
        ((Commute.one_left N).add_left (Commute.refl N)).pow_left i
    rw [← e, c.mul_pow, h, mul_zero]
  · intro R _ T m n k h
    have e : T ^ (k * m) = ((T ^ m - 1) + 1) ^ k := by rw [sub_add_cancel, pow_mul']
    rw [e, (Commute.one_right (T ^ m - 1)).add_pow]
    generalize T ^ m - 1 = N at h
    have a : ∑ j ∈ Finset.range (k + 1), N ^ j * 1 ^ (k - j) * (Nat.choose k j : R)
        = ∑ j ∈ Finset.range (k + 1 + n), (Nat.choose k j : R) * N ^ j := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_right (k + 1) n))]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [one_pow, mul_one, (Nat.cast_commute (Nat.choose k j) (N ^ j)).eq]
      · intro j _ hj
        rw [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    rw [a]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.le_add_left n (k + 1)))
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [pow_eq_zero_of_le hj h, mul_zero]
