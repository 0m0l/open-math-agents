import OMAStatements.S_oeis_a101035

namespace OMA.P101035

open ArithmeticFunction Finset Nat

private def gcdSum : ArithmeticFunction ℚ :=
  ⟨fun n => ∑ k ∈ Icc 1 n, (k.gcd n : ℚ), by simp⟩

private def identity : ArithmeticFunction ℚ := ⟨fun n => n, by simp⟩
private def phi : ArithmeticFunction ℚ := ⟨fun n => n.totient, by simp⟩
private abbrev Z : ArithmeticFunction ℚ := (zeta : ArithmeticFunction ℕ)
private abbrev mu : ArithmeticFunction ℚ := (moebius : ArithmeticFunction ℤ)
private def reciprocal : ArithmeticFunction ℚ := ⟨fun n => (n : ℚ)⁻¹, by simp⟩

private theorem gcdSum_eq : gcdSum = identity * phi := by
  ext n
  rw [mul_apply, sum_divisorsAntidiagonal (f := fun x y => identity x * phi y)]
  change ∑ k ∈ Icc 1 n, (k.gcd n : ℚ) = ∑ d ∈ n.divisors, (d : ℚ) * (n / d).totient
  have h : ∑ k ∈ Icc 1 n, (k.gcd n : ℚ) = ∑ k ∈ range n, (n.gcd k : ℚ) := by
    have h₁ : ∑ k ∈ range (n + 1), (n.gcd k : ℚ) = ∑ k ∈ range n, (n.gcd k : ℚ) + n := by
      rw [sum_range_succ]; simp
    have h₂ : ∑ k ∈ range (n + 1), (n.gcd k : ℚ) = ∑ k ∈ Icc 1 n, (k.gcd n : ℚ) + n := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Nat.gcd_zero_right]
      rw [add_comm]
      congr 1
      exact sum_congr (by ext k; simp) (fun k _ => by rw [gcd_comm])
    linarith
  rw [h, ← sum_fiberwise_of_maps_to (g := fun k => n.gcd k) (t := n.divisors)]
  · refine sum_congr rfl fun d hd => ?_
    rw [sum_congr rfl (g := fun _ => (d : ℚ)), sum_const, totient_div_of_dvd (dvd_of_mem_divisors hd)]
    · simp [mul_comm]
    · intro k hk
      rw [(mem_filter.mp hk).2]
  · intro k hk
    have hn : n ≠ 0 := by have := mem_range.mp hk; omega
    simp [Nat.gcd_dvd_left, hn]

private theorem normalize_mul (f g : ArithmeticFunction ℚ) :
    (f * g).pmul reciprocal = f.pmul reciprocal * g.pmul reciprocal := by
  ext n
  simp only [pmul_apply, mul_apply, sum_mul]
  refine sum_congr rfl fun (i,j) hij => ?_
  have h := (mem_divisorsAntidiagonal.mp hij).1
  change f i * g j * (n : ℚ)⁻¹ = (f i * (i : ℚ)⁻¹) * (g j * (j : ℚ)⁻¹)
  rw [← h, Nat.cast_mul, mul_inv]
  ring

private theorem normalize_identity : identity.pmul reciprocal = Z := by
  ext n
  by_cases h : n = 0
  · simp [h]
  · have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h
    rw [pmul_apply]
    simp [identity, reciprocal, natCoe_apply, h, hn]

end OMA.P101035

open ArithmeticFunction Finset Nat OMA.P101035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101035.main := by
  intro a ha m hm
  let A : ArithmeticFunction ℚ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  have hA : A * gcdSum = 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [mul_apply, sum_divisorsAntidiagonal (f := fun x y => A x * gcdSum y)]
    have h := congrArg (fun x : ℤ => (x : ℚ)) (ha n hn)
    push_cast at h
    rw [one_apply, ← h]
    refine sum_congr rfl fun d hd => ?_
    simp [A, gcdSum, (pos_of_mem_divisors hd).ne']
  have hphi : phi * Z = identity := by
    ext n
    rw [mul_comm, coe_zeta_mul_apply]
    simpa [phi, identity] using congrArg (fun k : ℕ => (k : ℚ)) (sum_totient n)
  have hright : gcdSum.pmul reciprocal * (mu * (mu * reciprocal)) = 1 := by
    have h : phi.pmul reciprocal * reciprocal = Z := by
      have hz : Z.pmul reciprocal = reciprocal := zeta_pmul _
      nth_rw 2 [← hz]
      rw [← normalize_mul, hphi, normalize_identity]
    rw [gcdSum_eq, normalize_mul, normalize_identity]
    calc (Z * phi.pmul reciprocal) * (mu * (mu * reciprocal)) =
        (Z * mu) * ((phi.pmul reciprocal * reciprocal) * mu) := by ring
      _ = 1 := by rw [h, coe_zeta_mul_coe_moebius, one_mul]
  have hleft : A.pmul reciprocal * gcdSum.pmul reciprocal = 1 := by
    rw [← normalize_mul, hA]
    ext n
    rw [pmul_apply]
    by_cases h : n = 1 <;> simp [one_apply, h, reciprocal]
  have h : A.pmul reciprocal = mu * (mu * reciprocal) :=
    left_inv_eq_right_inv hleft hright
  have e := congrArg (fun f : ArithmeticFunction ℚ => f m) h
  rw [mul_apply, sum_divisorsAntidiagonal (f := fun x y => mu x * (mu * reciprocal) y)] at e
  calc
    (a m : ℚ) / m = (A.pmul reciprocal) m := by
      rw [pmul_apply]
      simp [A, reciprocal, Nat.ne_of_gt hm, div_eq_mul_inv]
    _ = _ := e
    _ = _ := by
      refine sum_congr rfl fun n _ => ?_
      rw [mul_apply, sum_divisorsAntidiagonal (f := fun x y => mu x * reciprocal y), mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp [reciprocal, intCoe_apply, div_eq_mul_inv, Nat.div_div_eq_div_mul, mul_assoc]
