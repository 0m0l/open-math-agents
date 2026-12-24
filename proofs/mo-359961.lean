import OMAStatements.S_mo_359961

-- Credit: @mjkang-estrella

namespace OMA.S_mo_359961.Proof

open Polynomial OMA.S_mo_359961

lemma sq_monomial (k n : ℕ) (a : ZMod 2) :
    steenrodSq k (monomial n a) = monomial (n + k) (a * (n.choose k : ZMod 2)) := by
  unfold steenrodSq
  rw [lsum_apply, sum_monomial_index _ _ (by simp)]
  simp [smul_monomial, mul_comm]

lemma sq_X_pow (k n : ℕ) :
    steenrodSq k (X ^ n) = monomial (n + k) ((n.choose k : ZMod 2)) := by
  rw [← monomial_one_right_eq_X_pow, sq_monomial, one_mul]

/-- Lucas-type periodicity: `C(m+8, k) ≡ C(m, k) (mod 2)` for `k < 8`. -/
lemma shift8 (m k : ℕ) (hk : k < 8) :
    (((m + 8).choose k : ℕ) : ZMod 2) = (m.choose k : ZMod 2) := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * Nat.choose 8 j)]
  push_cast
  have h8 : (8 : ZMod 2) = 0 := by decide
  have c2 : ((Nat.choose 8 2 : ℕ) : ZMod 2) = 0 := by decide
  have c3 : ((Nat.choose 8 3 : ℕ) : ZMod 2) = 0 := by decide
  have c4 : ((Nat.choose 8 4 : ℕ) : ZMod 2) = 0 := by decide
  have c5 : ((Nat.choose 8 5 : ℕ) : ZMod 2) = 0 := by decide
  have c6 : ((Nat.choose 8 6 : ℕ) : ZMod 2) = 0 := by decide
  interval_cases k <;> simp [Finset.sum_range_succ, h8, c2, c3, c4, c5, c6]

lemma per8 (r c k q : ℕ) (hk : k < 8) :
    (((r + 8 * q + c).choose k : ℕ) : ZMod 2) = ((r + c).choose k : ZMod 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + 8 * (q + 1) + c = (r + 8 * q + c) + 8 by ring, shift8 _ _ hk, ih]

lemma per8' (r k q : ℕ) (hk : k < 8) :
    (((r + 8 * q).choose k : ℕ) : ZMod 2) = (r.choose k : ZMod 2) := by
  simpa using per8 r 0 k q hk

lemma split8 (n : ℕ) : ∃ r q, r < 8 ∧ n = r + 8 * q :=
  ⟨n % 8, n / 8, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div n 8).symm⟩

lemma ext_mono {f g : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X]}
    (h : ∀ n, f (monomial n 1) = g (monomial n 1)) : f = g :=
  Polynomial.lhom_ext' fun n => LinearMap.ext_ring (h n)

lemma adem12 (n : ℕ) :
    ((n.choose 2 : ZMod 2) * ((n + 2).choose 1 : ℕ) : ZMod 2) = (n.choose 3 : ZMod 2) := by
  obtain ⟨r, q, hr, rfl⟩ := split8 n
  rw [per8 r 2 1 q (by norm_num), per8' r 2 q (by norm_num), per8' r 3 q (by norm_num)]
  interval_cases r <;> decide

lemma adem13 (n : ℕ) :
    ((n.choose 3 : ZMod 2) * ((n + 3).choose 1 : ℕ) : ZMod 2) = 0 := by
  obtain ⟨r, q, hr, rfl⟩ := split8 n
  rw [per8 r 3 1 q (by norm_num), per8' r 3 q (by norm_num)]
  interval_cases r <;> decide

lemma adem22 (n : ℕ) :
    ((n.choose 2 : ZMod 2) * ((n + 2).choose 2 : ℕ) : ZMod 2) =
      (n.choose 1 : ZMod 2) * ((n + 1).choose 3 : ℕ) := by
  obtain ⟨r, q, hr, rfl⟩ := split8 n
  rw [per8 r 2 2 q (by norm_num), per8 r 1 3 q (by norm_num), per8' r 2 q (by norm_num),
    per8' r 1 q (by norm_num)]
  interval_cases r <;> decide

lemma adem23 (n : ℕ) :
    ((n.choose 3 : ZMod 2) * ((n + 3).choose 2 : ℕ) : ZMod 2) =
      (n.choose 5 : ZMod 2) + (n.choose 1 : ZMod 2) * ((n + 1).choose 4 : ℕ) := by
  obtain ⟨r, q, hr, rfl⟩ := split8 n
  rw [per8 r 3 2 q (by norm_num), per8 r 1 4 q (by norm_num), per8' r 3 q (by norm_num),
    per8' r 5 q (by norm_num), per8' r 1 q (by norm_num)]
  interval_cases r <;> decide

lemma cartan_monomial (k a b : ℕ) (r s : ZMod 2) :
    steenrodSq k (monomial a r * monomial b s) =
      ∑ i ∈ Finset.range (k + 1), steenrodSq i (monomial a r) * steenrodSq (k - i) (monomial b s) := by
  rw [monomial_mul_monomial, sq_monomial]
  simp only [sq_monomial, monomial_mul_monomial]
  rw [Finset.sum_congr rfl (g := fun i => monomial (a + b + k)
      (r * (a.choose i : ZMod 2) * (s * (b.choose (k - i) : ZMod 2)))) (fun i hi => by
        have : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show a + i + (b + (k - i)) = a + b + k by omega])]
  rw [← map_sum]
  congr 1
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma cartan (k : ℕ) (p q : (ZMod 2)[X]) :
    steenrodSq k (p * q) =
      ∑ i ∈ Finset.range (k + 1), steenrodSq i p * steenrodSq (k - i) q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [add_mul, Finset.sum_add_distrib, h₁, h₂]
  | monomial a r =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [mul_add, Finset.sum_add_distrib, h₁, h₂]
    | monomial b s => exact cartan_monomial k a b r s

end OMA.S_mo_359961.Proof

open Polynomial OMA.S_mo_359961 OMA.S_mo_359961.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_359961.main := by
  refine ⟨?_, ?_, ?_, cartan, ?_, ?_, ?_, ?_⟩
  · apply ext_mono; intro n
    simp [sq_monomial]
  · simpa [monomial_one_right_eq_X_pow] using sq_X_pow 1 1
  · intro k n h
    rw [sq_X_pow, Nat.choose_eq_zero_of_lt h]
    simp
  · apply ext_mono; intro n
    simp only [LinearMap.comp_apply, sq_monomial, one_mul]
    rw [show n + 2 + 1 = n + 3 by ring, adem12]
  · apply ext_mono; intro n
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, sq_monomial, one_mul]
    rw [adem13, map_zero]
  · apply ext_mono; intro n
    simp only [LinearMap.comp_apply, sq_monomial, one_mul]
    rw [show n + 2 + 2 = n + 4 by ring, show n + 1 + 3 = n + 4 by ring, adem22]
  · apply ext_mono; intro n
    simp only [LinearMap.comp_apply, LinearMap.add_apply, sq_monomial, one_mul]
    rw [show n + 3 + 2 = n + 5 by ring, show n + 1 + 4 = n + 5 by ring, ← map_add, adem23]
