import OMAStatements.S_oeis_a350877

/-!
Sisyphus and recurrence. H1 is an explicit rigidity bound: if the
backward doubling prediction at time n is below √n, it is exact.
In particular two bounded odd visits have diverging gaps. H2 is
the remaining dynamical question, restricted to odd values.

The reverse implication uses the elementary dyadic descent observed
on the desk. Surjectivity would imply arbitrarily late visits to
every positive integer, even without the quantitative bound.
-/
namespace OMA.R_oeis_a350877_R1
open OMA.S_oeis_a350877

def H1 : Prop :=
  ∀ n d : ℕ, (2^d * sisyphus (n+d))^2 < n →
    sisyphus n = 2^d * sisyphus (n+d)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

theorem even_step (n : ℕ) (h : Even (sisyphus n)) :
    sisyphus (n+1) = sisyphus n / 2 := by
  unfold sisyphus at *
  rw [Function.iterate_succ_apply']
  simp only [step, h, if_true]

theorem descend (m n d : ℕ) (h : sisyphus n = 2^d*m) :
    sisyphus (n+d) = m := by
  induction d generalizing n with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', mul_assoc] at h
    rw [show n+d.succ = n+1+d by omega]
    apply ih
    rw [even_step n (by rw [h]; exact even_two_mul _), h]
    omega

theorem recurrent (all : type_of% @OMA.S_oeis_a350877.main)
    (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ sisyphus n = m := by
  obtain ⟨i,hi⟩ := all (2^N*m) (Nat.mul_pos (by positivity) hm)
  exact ⟨i+N,by omega,descend m i N hi⟩

theorem isolated (h : H1) (n d : ℕ) (ho : Odd (sisyphus n)) (hd : 0 < d) :
    n ≤ (2^d * sisyphus (n+d))^2 := by
  by_contra! hlt
  rw [h n d hlt] at ho
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ',mul_assoc] at ho
  exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350877.main := by
  intro h hits m hm
  obtain ⟨d,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  obtain ⟨i,hi,he⟩ := hits u hu ((2^d*u)^2+1+d)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
  rw [Nat.add_comm] at he
  refine ⟨n, ?_⟩
  rw [h n d (by rw [he]; omega), he]

end OMA.R_oeis_a350877_R1
