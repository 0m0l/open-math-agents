import OMAStatements.S_mo_261315
import Mathlib

/-!
Let `P` be the product of the generators listed in `l`.  A generator `E_j` passes through `P`
with the sign `(-1)^m`, where `m` counts the factors of `P` different from `j`.  If `l` is
nonempty of even length, a generator in `l` anticommutes with `P`; if some generator is
missing from `l` and `l` has odd length, that generator anticommutes with `P`.  In both cases
`tr P = tr (E_j P E_j) = - tr P`, so the trace vanishes.  Otherwise `l` uses every generator
and has odd length, so `P` commutes with every generator; by Schur's lemma (an eigenspace is
invariant) `Γ` is a scalar `μ`, and `Γ^2 = 1` forces `μ = ±1`, so the trace is `±dim`.
-/

namespace OMA.S_mo_261315.Proof

variable {n : ℕ} {S : Type} [AddCommGroup S] [Module ℂ S]

theorem comm_prod (E : Fin n → Module.End ℂ S)
    (hanti : ∀ i j, i ≠ j → E i * E j = -(E j * E i)) (j : Fin n) :
    ∀ l : List (Fin n), E j * (l.map E).prod =
      ((-1 : ℂ) ^ (l.countP (fun a => a ≠ j))) • ((l.map E).prod * E j) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases ha : a = j
    · subst ha
      have hc : (a :: l).countP (fun b => b ≠ a) = l.countP (fun b => b ≠ a) := by
        simp [List.countP_cons]
      rw [hc]
      conv_lhs => rw [ih]
      rw [mul_smul_comm, ← mul_assoc]
    · have hc : (a :: l).countP (fun b => b ≠ j) = l.countP (fun b => b ≠ j) + 1 := by
        simp [List.countP_cons, ha]
      rw [hc, ← mul_assoc, hanti j a (Ne.symm ha), neg_mul, mul_assoc, ih, mul_smul_comm,
        pow_succ, mul_neg_one, neg_smul, ← mul_assoc]

theorem trace_zero (E : Module.End ℂ S) (P : Module.End ℂ S) (hsq : E * E = 1)
    (h : E * P = -(P * E)) : LinearMap.trace ℂ S P = 0 := by
  have h1 : LinearMap.trace ℂ S P = LinearMap.trace ℂ S (E * P * E) := by
    rw [LinearMap.trace_mul_comm ℂ (E * P) E, ← mul_assoc, hsq, one_mul]
  have h2 : E * P * E = -P := by
    rw [h, neg_mul, mul_assoc, hsq, mul_one]
  rw [h2, map_neg] at h1
  have : (2 : ℂ) * LinearMap.trace ℂ S P = 0 := by linear_combination h1
  simpa using this

end OMA.S_mo_261315.Proof

open OMA.S_mo_261315.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_261315.main := by
  intro n S _ _ _ _ E hsq hanti hirr l hnd r Γ hΓ t d
  set P := (l.map E).prod with hP
  have ht : t = Complex.I ^ r * LinearMap.trace ℂ S P := by
    show LinearMap.trace ℂ S (Complex.I ^ r • P) = _
    rw [map_smul, smul_eq_mul]
  split_ifs with h1 h2
  · rw [ht]
    have : P = 1 := by rw [hP, h1]; simp
    rw [this, LinearMap.trace_one]
  · rw [ht]
    suffices hz : LinearMap.trace ℂ S P = 0 by rw [hz, mul_zero]
    rcases h2 with ⟨j, hj⟩ | hev
    · by_cases hev : Even l.length
      · -- use the first element of `l`
        obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h1
        apply trace_zero (E a) P (hsq a)
        rw [comm_prod E hanti a]
        have hcount : (a :: l').countP (fun b => b ≠ a) = l'.length := by
          rw [List.countP_cons]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
            add_zero]
          rw [List.countP_eq_length]
          intro b hb
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          exact (List.nodup_cons.mp hnd).1 hb
        rw [hcount]
        have hodd : Odd l'.length := by
          rw [List.length_cons] at hev
          rcases Nat.even_or_odd l'.length with h | h
          · exact absurd hev (by rw [Nat.even_add_one]; exact not_not.mpr h)
          · exact h
        rw [hodd.neg_one_pow, neg_one_smul]
      · apply trace_zero (E j) P (hsq j)
        rw [comm_prod E hanti j]
        have hcount : l.countP (fun b => b ≠ j) = l.length := by
          rw [List.countP_eq_length]
          intro b hb
          simp only [ne_eq, decide_eq_true_eq]
          rintro rfl
          exact hj hb
        rw [hcount]
        have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
        rw [hodd.neg_one_pow, neg_one_smul]
    · obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h1
      apply trace_zero (E a) P (hsq a)
      rw [comm_prod E hanti a]
      have hcount : (a :: l').countP (fun b => b ≠ a) = l'.length := by
        rw [List.countP_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
          add_zero]
        rw [List.countP_eq_length]
        intro b hb
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        exact (List.nodup_cons.mp hnd).1 hb
      rw [hcount]
      have hodd : Odd l'.length := by
        rw [List.length_cons] at hev
        rcases Nat.even_or_odd l'.length with h | h
        · exact absurd hev (by rw [Nat.even_add_one]; exact not_not.mpr h)
        · exact h
      rw [hodd.neg_one_pow, neg_one_smul]
  · -- every generator occurs and the length is odd: `P` is central
    push Not at h2
    obtain ⟨hall, hodd⟩ := h2
    have hcomm : ∀ i, E i * Γ = Γ * E i := by
      intro i
      have hi : i ∈ l := hall i
      have hcount : l.countP (fun b => b ≠ i) = l.length - 1 := by
        have h3 := List.length_eq_countP_add_countP (fun b => decide (b ≠ i)) (l := l)
        have h4 : l.countP (fun b => ¬ decide (b ≠ i)) = 1 := by
          have := List.count_eq_one_of_mem hnd hi
          rw [List.count_eq_countP] at this
          rw [← this]
          congr 1
          funext b
          by_cases hb : b = i
          · subst hb; simp
          · simp [hb]
        omega
      have hev : Even (l.length - 1) := by
        have hpos : 0 < l.length := List.length_pos_of_mem hi
        rcases Nat.even_or_odd l.length with h | h
        · exact absurd h hodd
        · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
      show E i * (Complex.I ^ r • P) = (Complex.I ^ r • P) * E i
      rw [mul_smul_comm, smul_mul_assoc, comm_prod E hanti i, hcount, hev.neg_one_pow, one_smul]
    haveI : Nontrivial S := inferInstance
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Γ
    have hinv : ∀ i x, x ∈ Module.End.eigenspace Γ μ → E i x ∈ Module.End.eigenspace Γ μ := by
      intro i x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have := congrArg (fun f : Module.End ℂ S => f x) (hcomm i)
      simp only [Module.End.mul_apply] at this
      rw [← this, hx, map_smul]
    have hne : Module.End.eigenspace Γ μ ≠ ⊥ := hμ
    have htop : Module.End.eigenspace Γ μ = ⊤ := by
      rcases hirr _ hinv with h | h
      · exact absurd h hne
      · exact h
    have hscal : Γ = μ • (1 : Module.End ℂ S) := by
      ext x
      have hx : x ∈ Module.End.eigenspace Γ μ := by rw [htop]; trivial
      rw [Module.End.mem_eigenspace_iff] at hx
      rw [hx]
      simp
    have hμ2 : μ ^ 2 = 1 := by
      have h := hΓ
      rw [hscal, smul_pow, one_pow] at h
      have hx := congrArg (fun f : Module.End ℂ S => f) h
      obtain ⟨v, hv⟩ := exists_ne (0 : S)
      have := congrArg (fun f : Module.End ℂ S => f v) h
      simp only [LinearMap.smul_apply, Module.End.one_apply] at this
      have h' : (μ ^ 2 - 1) • v = 0 := by rw [sub_smul, this, one_smul, sub_self]
      rcases smul_eq_zero.mp h' with h'' | h''
      · linear_combination h''
      · exact absurd h'' hv
    have htr : t = μ * d := by
      show LinearMap.trace ℂ S Γ = μ * d
      rw [hscal, map_smul, LinearMap.trace_one, smul_eq_mul]
    have hμ' : μ = 1 ∨ μ = -1 := by
      have : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ2
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hμ' with h | h
    · left; rw [htr, h, one_mul]
    · right; rw [htr, h, neg_one_mul]
