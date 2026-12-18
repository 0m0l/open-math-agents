import OMAStatements.S_mo_499945
import Mathlib

/-!
Credit: @bigdegenenergy.

The distinct-degree case needs no genericity. For the remaining case it suffices to
study one variable: choose a line through the origin on which the inputs stay
nonconstant and pairwise distinct. If the restricted degrees are distinct, use the
first case; otherwise use the one-variable genericity hypothesis.
-/

namespace OMA.R_mo_499945_R2

open Polynomial

/-- Distinct total degrees give independence for every positive-degree outer polynomial. -/
def H1 : Prop :=
  ∀ k d r : ℕ, 1 ≤ r → ∀ a : Fin (r + 1) → ℝ, a (Fin.last r) ≠ 0 →
    ∀ p : Fin k → MvPolynomial (Fin d) ℝ, (∀ i, (p i).totalDegree ≠ 0) →
      Function.Injective (fun i => (p i).totalDegree) →
      LinearIndependent ℝ fun i =>
        aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

/-- The open remainder: in one variable, handle families with a repeated degree. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ p : Fin k → MvPolynomial (Fin 1) ℝ, Function.Injective p →
        (∀ i, (p i).totalDegree ≠ 0) →
        (∃ i j, i ≠ j ∧ (p i).totalDegree = (p j).totalDegree) →
        LinearIndependent ℝ fun i =>
          aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

lemma degree_pow {d : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hp) hp,
      ih, Nat.succ_mul]

private lemma degree_smul {d : ℕ} {p : MvPolynomial (Fin d) ℝ} {c : ℝ}
    (hp : p ≠ 0) (hc : c ≠ 0) : (c • p).totalDegree = p.totalDegree := by
  rw [MvPolynomial.smul_eq_C_mul,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hc) hp,
    MvPolynomial.totalDegree_C, zero_add]

private lemma degree_comp {d r : ℕ} (hr : 1 ≤ r) (a : Fin (r + 1) → ℝ)
    (ha : a (Fin.last r) ≠ 0) (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≠ 0) :
    (aeval p (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))).totalDegree =
      r * p.totalDegree := by
  have hp0 : p ≠ 0 := by
    intro h
    exact hp (by simp [h])
  have hmp : 0 < p.totalDegree := Nat.pos_of_ne_zero hp
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  change (∑ j : Fin (r + 1), MvPolynomial.C (a j) * p ^ (j : ℕ)).totalDegree = _
  rw [Fin.sum_univ_castSucc]
  change ((∑ j : Fin r, MvPolynomial.C (a j.castSucc) * p ^ (j : ℕ)) +
    MvPolynomial.C (a (Fin.last r)) * p ^ r).totalDegree = _
  have htop : (MvPolynomial.C (a (Fin.last r)) * p ^ r).totalDegree =
      r * p.totalDegree := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr ha)
      (pow_ne_zero r hp0), MvPolynomial.totalDegree_C, zero_add, degree_pow hp0]
  have hlow : (∑ j : Fin r, MvPolynomial.C (a j.castSucc) * p ^ (j : ℕ)).totalDegree ≤
      (r - 1) * p.totalDegree := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    calc
      _ ≤ (MvPolynomial.C (a j.castSucc) : MvPolynomial (Fin d) ℝ).totalDegree +
          (p ^ (j : ℕ)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (j : ℕ) * p.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add, degree_pow hp0]
      _ ≤ (r - 1) * p.totalDegree := Nat.mul_le_mul_right _ (by have := j.isLt; omega)
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, htop]
  rw [htop]
  exact hlow.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hmp)

private lemma independent_of_degrees {k d : ℕ} (v : Fin k → MvPolynomial (Fin d) ℝ)
    (hpos : ∀ i, 0 < (v i).totalDegree)
    (hdeg : Function.Injective (fun i => (v i).totalDegree)) : LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => (v i).totalDegree) hs
  let f := fun i => c i • v i
  have hsum : ∑ l ∈ s, f l = 0 := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ l, c l • v l := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : c l = 0 <;> simp [f, hl]
      _ = 0 := hc
  have hv0 : v i ≠ 0 := by
    intro he
    simpa [he] using hpos i
  have hfi : (f i).totalDegree = (v i).totalDegree :=
    degree_smul hv0 (Finset.mem_filter.mp hi).2
  have hrest : (∑ l ∈ s.erase i, f l).totalDegree ≤ (v i).totalDegree - 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l hl
    obtain ⟨hli, hls⟩ := Finset.mem_erase.mp hl
    have hlt : (v l).totalDegree < (v i).totalDegree :=
      lt_of_le_of_ne (hmax l hls) (fun he => hli (hdeg he))
    exact (MvPolynomial.totalDegree_smul_le (c l) (v l)).trans (by omega)
  have hstrict : (∑ l ∈ s.erase i, f l).totalDegree < (f i).totalDegree := by
    rw [hfi]
    exact hrest.trans_lt (by have := hpos i; omega)
  have he := Finset.sum_erase_add s f hi
  rw [hsum] at he
  have hzero := congrArg MvPolynomial.totalDegree he
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hstrict, hfi,
    MvPolynomial.totalDegree_zero] at hzero
  exact (Nat.ne_of_gt (hpos i)) hzero

/-- The closed step, proved by the unique largest degree in the support of a relation. -/
theorem distinct_degree_case : H1 := by
  intro k d r hr a ha p hp hdeg
  let v := fun i => aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))
  have hv (i : Fin k) : (v i).totalDegree = r * (p i).totalDegree :=
    degree_comp hr a ha (p i) (hp i)
  apply independent_of_degrees v
  · intro i
    rw [hv]
    exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (hp i))
  · intro i j hij
    change (v i).totalDegree = (v j).totalDegree at hij
    rw [hv, hv] at hij
    exact hdeg (Nat.eq_of_mul_eq_mul_left (by omega) hij)

private lemma simultaneous_nonvanishing {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ b : Fin d → ℝ, ∀ i ∈ s, MvPolynomial.eval b (f i) ≠ 0 := by
  let P := ∏ i ∈ s, f i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hex : ∃ b : Fin d → ℝ, MvPolynomial.eval b P ≠ 0 := by
    by_contra! hn
    apply hP
    apply MvPolynomial.funext
    intro b
    simpa only [map_zero] using hn b
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, ?_⟩
  exact Finset.prod_ne_zero_iff.mp (by simpa only [P, map_prod] using hb)

private lemma line_specialization {k d : ℕ} (p : Fin k → MvPolynomial (Fin d) ℝ)
    (hp : Function.Injective p) (hd : ∀ i, (p i).totalDegree ≠ 0) :
    ∃ φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ,
      Function.Injective (fun i => φ (p i)) ∧ ∀ i, (φ (p i)).totalDegree ≠ 0 := by
  classical
  let s : Finset (Fin k ⊕ (Fin k × Fin k)) := Finset.univ.filter fun u =>
    Sum.elim (fun _ => True) (fun ij => ij.1 ≠ ij.2) u
  let f : Fin k ⊕ (Fin k × Fin k) → MvPolynomial (Fin d) ℝ :=
    Sum.elim (fun i => p i - MvPolynomial.C (MvPolynomial.eval (fun _ => 0) (p i)))
      (fun ij => p ij.1 - p ij.2)
  have hf : ∀ u ∈ s, f u ≠ 0 := by
    intro u hu
    cases u with
    | inl i =>
      intro hz
      have he := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp hz)
      exact hd i (by simpa [f] using he)
    | inr ij =>
      have hij : ij.1 ≠ ij.2 := by simpa [s] using hu
      exact sub_ne_zero.mpr (fun he => hij (hp he))
  obtain ⟨b, hb⟩ := simultaneous_nonvanishing s f hf
  have hpair (i j : Fin k) (hij : i ≠ j) :
      MvPolynomial.eval b (p i) ≠ MvPolynomial.eval b (p j) := by
    have hh := hb (Sum.inr (i, j)) (by simp [s, hij])
    simpa [f, map_sub, sub_ne_zero] using hh
  have hnotConst (i : Fin k) : MvPolynomial.eval b (p i) ≠
      MvPolynomial.eval (fun _ => 0) (p i) := by
    have hh := hb (Sum.inl i) (by simp [s])
    simpa [f, map_sub, sub_ne_zero] using hh
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.aeval fun i => MvPolynomial.C (b i) * MvPolynomial.X 0
  have hval (t : ℝ) (P : MvPolynomial (Fin d) ℝ) :
      MvPolynomial.eval (fun _ => t) (φ P) = MvPolynomial.eval (fun i => b i * t) P := by
    simp only [← MvPolynomial.aeval_eq_eval, φ, MvPolynomial.comp_aeval_apply,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self_apply]
  have hone (P : MvPolynomial (Fin d) ℝ) :
      MvPolynomial.eval (fun _ => 1) (φ P) = MvPolynomial.eval b P := by
    simpa only [mul_one] using hval 1 P
  have hzero (P : MvPolynomial (Fin d) ℝ) :
      MvPolynomial.eval (fun _ => 0) (φ P) = MvPolynomial.eval (fun _ => 0) P := by
    simpa only [mul_zero] using hval 0 P
  refine ⟨φ, ?_, ?_⟩
  · intro i j he
    by_contra hij
    exact hpair i j hij (by simpa only [hone] using congrArg (MvPolynomial.eval (fun _ => 1)) he)
  · intro i hz
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    apply hnotConst i
    calc
      MvPolynomial.eval b (p i) = MvPolynomial.eval (fun _ => 1) (φ (p i)) := (hone _).symm
      _ = MvPolynomial.eval (fun _ => 0) (φ (p i)) := by rw [he]; simp
      _ = MvPolynomial.eval (fun _ => 0) (p i) := hzero _

/-- The degree split after specializing preserves linear independence in the needed direction. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_499945.main := by
  intro h1 h2 k d hk _
  obtain ⟨r, hr, h, hh, hopen⟩ := h2 k hk
  refine ⟨r, hr, h, hh, ?_⟩
  intro a ha hlead p hp hpos
  obtain ⟨φ, hφ, hφpos⟩ := line_specialization p hp hpos
  let q := fun i => φ (p i)
  let σ : ℝ[X] := ∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ)
  have hq : LinearIndependent ℝ (fun i => aeval (q i) σ) := by
    by_cases hd : Function.Injective (fun i => (q i).totalDegree)
    · exact h1 k 1 r hr a hlead q hφpos hd
    · apply hopen a ha hlead q hφ hφpos
      rw [Function.Injective] at hd
      push_neg at hd
      obtain ⟨i, j, he, hne⟩ := hd
      exact ⟨i, j, hne, he⟩
  apply LinearIndependent.of_comp φ.toLinearMap
  simpa only [q, Function.comp_def, Polynomial.aeval_algHom_apply, AlgHom.toLinearMap_apply] using hq

end OMA.R_mo_499945_R2
