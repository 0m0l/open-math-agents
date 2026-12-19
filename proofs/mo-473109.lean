import OMAStatements.S_mo_473109

open OMA.S_mo_473109
open MvPolynomial

namespace OMA.P_mo_473109

lemma eval_substitution {k : Type} [Field k] {ι κ : Type}
    (x : κ → k) (g : ι → MvPolynomial κ k) (F : MvPolynomial ι k) :
    eval x (aeval g F) = eval (fun i => eval x (g i)) F := by
  exact (eval_assoc g x F).symm

lemma binary_form (k : Type) [Field k] (hk : ¬ IsAlgClosed k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Fin 2) k, 0 < d ∧ Q.IsHomogeneous d ∧
      ∀ x : Fin 2 → k, x ≠ 0 → eval x Q ≠ 0 := by
  classical
  have hex : ∃ p : Polynomial k, p.Monic ∧ Irreducible p ∧ ∀ a : k, p.eval a ≠ 0 := by
    by_contra! h
    exact hk (IsAlgClosed.of_exists_root k h)
  obtain ⟨p, hm, hi, hr⟩ := hex
  let d := p.natDegree
  have hd : 0 < d := by
    by_contra! h
    have hp : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm (by omega)
    exact hi.not_isUnit (hp ▸ isUnit_one)
  let Q : MvPolynomial (Fin 2) k :=
    ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * (X 0 ^ i * X 1 ^ (d-i))
  refine ⟨d, Q, hd, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i hi
    have hle : i ≤ d := by simpa using hi
    have hh := ((isHomogeneous_X_pow (R := k) (0 : Fin 2) i).mul
      (isHomogeneous_X_pow (R := k) (1 : Fin 2) (d-i))).C_mul (p.coeff i)
    rwa [Nat.add_sub_of_le hle] at hh
  · intro x hx
    dsimp [Q]
    rw [eval_sum]
    simp only [map_mul, map_pow, eval_C, eval_X]
    by_cases hy : x 1 = 0
    · rw [Finset.sum_range_succ]
      have hs : (∑ i ∈ Finset.range d, p.coeff i * (x 0 ^ i * x 1 ^ (d-i))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hh : i < d := Finset.mem_range.mp hi
        have hn : d - i ≠ 0 := by omega
        simp [hy, zero_pow hn]
      rw [hs]
      have h0 : x 0 ≠ 0 := by
        intro hz
        apply hx
        funext i
        fin_cases i <;> assumption
      have hl : p.coeff d = 1 := hm.coeff_natDegree
      simpa [hl] using pow_ne_zero d h0
    · have he : (∑ i ∈ Finset.range (d+1), p.coeff i * (x 0 ^ i * x 1 ^ (d-i))) =
          p.eval (x 0 / x 1) * x 1 ^ d := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ d := by simpa using hi
        have hpow : x 1 ^ d = x 1 ^ i * x 1 ^ (d-i) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [div_pow, hpow]
        field_simp
      rw [he]
      exact mul_ne_zero (hr _) (pow_ne_zero _ hy)

lemma many_form {k : Type} [Field k] {d : ℕ} {Q : MvPolynomial (Fin 2) k}
    (hd : 0 < d) (hQ : Q.IsHomogeneous d)
    (ha : ∀ x : Fin 2 → k, x ≠ 0 → eval x Q ≠ 0) (n : ℕ) :
    ∃ e : ℕ, ∃ F : MvPolynomial (Fin (n+1)) k, 0 < e ∧ F.IsHomogeneous e ∧
      ∀ x : Fin (n+1) → k, x ≠ 0 → eval x F ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨1, X 0, by omega, isHomogeneous_X _ _, ?_⟩
    intro x hx
    simp only [eval_X]
    intro hz
    apply hx
    funext i
    fin_cases i
    exact hz
  | succ n ih =>
    obtain ⟨e, F, he, hF, haF⟩ := ih
    let g : Fin 2 → MvPolynomial (Fin (n+1+1)) k :=
      ![rename Fin.succ F, X 0 ^ e]
    refine ⟨e*d, aeval g Q, Nat.mul_pos he hd, hQ.aeval g ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hF.rename_isHomogeneous
      · exact isHomogeneous_X_pow _ _
    · intro x hx
      rw [eval_substitution]
      apply ha
      intro hz
      have h1 := congrFun hz (0 : Fin 2)
      have h2 := congrFun hz (1 : Fin 2)
      change eval x (rename Fin.succ F) = 0 at h1
      change eval x (X 0 ^ e : MvPolynomial (Fin (n+1+1)) k) = 0 at h2
      rw [eval_rename] at h1
      simp only [map_pow, eval_X] at h2
      have htail : x ∘ Fin.succ = 0 := by
        by_contra h
        exact haF _ h h1
      have hhead : x 0 = 0 := by
        by_contra h
        exact pow_ne_zero e h h2
      apply hx
      funext i
      refine Fin.cases hhead (fun j => congrFun htail j) i

lemma finish (k : Type) [Field k] (hk : ¬ IsAlgClosed k) (n : ℕ) :
      ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k),
        0 < d ∧ F.IsHomogeneous d ∧ F ≠ 0 ∧
        (∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) ∧ ContainsNoLine F := by
  obtain ⟨d,Q,hd,hQ,ha⟩ := binary_form k hk
  obtain ⟨e,F,he,hF,h⟩ := many_form hd hQ ha n
  refine ⟨e,F,he,hF,?_,h,?_⟩
  · intro hzero
    have hn : (fun _ : Fin (n+1) => (1 : k)) ≠ 0 := by
      intro hh
      have := congrFun hh 0
      exact one_ne_zero this
    exact h _ hn (by simp [hzero])
  · intro u v huv hz
    have hu : u ≠ 0 := huv.ne_zero (0 : Fin 2)
    apply h u hu
    have hval := congrArg (eval (![1,0] : Fin 2 → k)) hz
    rw [restrictToLine, eval_substitution] at hval
    simpa using hval

end OMA.P_mo_473109

theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  refine ⟨OMA.P_mo_473109.finish, ?_⟩
  intro p hp n
  have hk : ¬ IsAlgClosed (ZMod p) := fun h => by
    letI := h
    exact not_finite (ZMod p)
  obtain ⟨d,F,hd,hh,hne,_,hl⟩ := OMA.P_mo_473109.finish (ZMod p) hk n
  exact ⟨d,F,hd,hh,hne,hl⟩
