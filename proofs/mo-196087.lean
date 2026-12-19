import OMAStatements.S_mo_196087
import Mathlib

private def idx (p : ℕ × ℕ) := (2*p.1+1)*2^p.2 - 1

private lemma reprN (n : ℕ) (hn : 0 < n) : ∃ m i : ℕ, (2*m+1)*2^i = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · obtain ⟨m,i,hi⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨m,i+1,?_⟩
      rw [pow_succ, ← Nat.mul_assoc, hi]
      omega
    · exact ⟨n/2,0,by simp; omega⟩

private lemma uniqN (a b i j : ℕ) (h : (2*a+1)*2^i = (2*b+1)*2^j) : a = b ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp at h; omega
    | succ j => rw [pow_succ, ← Nat.mul_assoc] at h; simp at h; omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_succ, ← Nat.mul_assoc] at h; simp at h; omega
    | succ j =>
      rw [pow_succ, pow_succ (2:ℕ) j, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
      obtain ⟨ha,hb⟩ := ih j (by omega)
      exact ⟨ha,by omega⟩

private lemma idxBij : Function.Bijective idx := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    change (2*a+1)*2^i-1 = (2*b+1)*2^j-1 at h
    have h1 : 0 < (2*a+1)*2^i := by positivity
    have h2 : 0 < (2*b+1)*2^j := by positivity
    obtain ⟨rfl,rfl⟩ := uniqN a b i j (by omega)
    rfl
  · intro n
    obtain ⟨m,i,h⟩ := reprN (n+1) (by omega)
    exact ⟨(m,i),by simp [idx,h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hg := hasSum_geometric_of_norm_lt_one (ξ := x) (by simpa [Real.norm_eq_abs] using hx)
  have hs : HasSum (fun n : ℕ => x^(n+1)) (x/(1-x)) := by
    simpa [pow_succ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hg.mul_left x
  let e := Equiv.ofBijective idx idxBij
  have hp : HasSum (fun p : ℕ × ℕ => (x^(2*p.1+1))^(2^p.2)) (x/(1-x)) := by
    convert (e.hasSum_iff.mpr hs) using 1
    funext p
    change (x^(2*p.1+1))^(2^p.2) = x^(idx p+1)
    rw [← pow_mul]
    congr 1
    unfold idx
    have : 0 < (2*p.1+1)*2^p.2 := by positivity
    omega
  have hh := hp.prod_fiberwise (fun b => (hp.summable.prod_factor b).hasSum)
  have hf : Summable (fun i : ℕ => x^(2^i)) := by
    simpa using hp.summable.prod_factor (0 : ℕ)
  refine ⟨hf, ?_, hh.summable, hh.tsum_eq⟩
  have ht := hf.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,pow_zero,pow_one] at ht
  have he (i : ℕ) : (x^2)^(2^i) = x^(2^(i+1)) := by rw [← pow_mul,pow_succ, Nat.mul_comm]
  simp_rw [he]
  linarith
