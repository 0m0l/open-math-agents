import OMAStatements.S_mo_500533
import Mathlib
open OMA.S_mo_500533 MvPolynomial Finset Equiv
private abbrev w (i : ℕ) := i+1
private lemma hs {ι : Type*} (s : Finset ι) (f : ι → P) (k : ℕ) (t : ∀ i ∈ s, IsWeightedHomogeneous w (f i) k) : IsWeightedHomogeneous w (∑ i ∈ s, f i) k := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [IsWeightedHomogeneous]
 | insert a s h i => rw [sum_insert h]; exact (t a (by simp)).add (i (fun i h => t i (by simp [h])))
private lemma hc (c : ℚ) : IsWeightedHomogeneous w (C c) 0 := isWeightedHomogeneous_monomial _ _ _ (map_zero _)
private lemma hh (k : ℕ) : IsWeightedHomogeneous w (h k) k := by
 induction k using Nat.strong_induction_on with
 | h k j =>
  cases k with
  | zero => simpa [h] using hc 1
  | succ k =>
   rw [h]
   apply (zero_add (k+1)) ▸ (hc _).mul _
   apply hs
   intro i _
   have x := isWeightedHomogeneous_X ℚ w i.val
   have e : 0+w i.val+(k-i.val) = k+1 := by unfold w; omega
   have b := ((hc (i.val+1)).mul x).mul (j (k-i.val) (by omega))
   rw [e] at b
   exact b
private lemma hp {ι : Type*} (s : Finset ι) (f : ι → P) (k : ι → ℕ) (t : ∀ i ∈ s, IsWeightedHomogeneous w (f i) (k i)) : IsWeightedHomogeneous w (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using hc 1
 | insert a s h i => rw [prod_insert h, sum_insert h]; exact (t a (by simp)).mul (i (fun i h => t i (by simp [h])))
private lemma s {r : ℕ} (l : Fin r → ℕ) : IsWeightedHomogeneous w (schur l) (∑ i, l i) := by
 classical
 rw [schur, Matrix.det_apply']
 apply hs
 intro σ _
 by_cases v : ∀ i, (σ i).val ≤ l (σ i) + i.val
 · have e : (∑ i, (l (σ i) + i.val - (σ i).val)) = ∑ i, l i := by
    have g : (∑ i, (l (σ i) + i.val - (σ i).val + (σ i).val)) = ∑ i, (l (σ i) + i.val) := sum_congr rfl (fun i _ => Nat.sub_add_cancel (v i))
    simp only [sum_add_distrib, Equiv.sum_comp] at g
    omega
   have p := hp univ (fun i => entry l (σ i) i) (fun i => l (σ i) + i.val - (σ i).val) (fun i _ => by simpa [entry,v] using hh (l (σ i) + i.val - (σ i).val))
   rw [e] at p
   simpa using (hc (↑(Perm.sign σ) : ℤ)).mul p
 · push Not at v
   obtain ⟨i,hi⟩ := v
   have z : (∏ j, entry l (σ j) j) = 0 := prod_eq_zero (mem_univ i) (by simp [entry,not_le.mpr hi])
   simp [z,IsWeightedHomogeneous]
theorem OMA.solution : type_of% @OMA.S_mo_500533.main := by
 intro r l _ n
 unfold L
 conv_rhs => rw [MvPolynomial.as_sum (schur l)]
 rw [mul_sum]
 apply sum_congr rfl
 intro a h
 rw [show Finsupp.weight (fun i : ℕ => i+1) a = ∑ i, l i from s l (mem_support_iff.mp h), C_mul_monomial]

