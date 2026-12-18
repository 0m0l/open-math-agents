import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R2

-- Credit: @MBimrose

/-!
# Finite Hölder inequality for the additive energy of `k`-th powers

This file gives a completely finite, fully checked proof of log-convexity of the
additive energy of sums of `k`-th powers.  It is a standalone Mathlib-only
formalization of the analytic reduction of W3 (`REPORT.md`, Lemma 2.1 and
Appendix A) and uses the definitions of W4 (`EnergyLemmas.lean`).

For `m, B, k : Nat`:

* `box m B` is the set of tuples `v : Fin m → Nat` with entries in `[0, B]`;
* `sumk k v` is `∑ i, (v i)^k`;
* `Energy k m B` is the finset of ordered pairs in `box m B × box m B` with
  equal `k`-th power sums.

The main result is

`energy_holder (k m M B : Nat) (hm : 1 ≤ m) (hmM : m ≤ M) :
  (Energy k m B).card ^ M ≤ (Energy k M B).card ^ m`.

The proof is finite: we evaluate the `2m`-th moment of the exponential sum
`F(j) = ∑_{a=0}^B exp(2πi j a^k / N)` over `j ∈ ZMod N` using orthogonality of
additive characters, for any modulus `N > M * B^k`.  Then `∑_j ‖F(j)‖^{2m} =
N * Energy k m B`.  Monotonicity of the finite power means, proved by applying
Jensen's inequality to the probability weights `‖F(j)‖^{2(m+1)} / ∑_j ‖F(j)‖^{2(m+1)}`,
gives the consecutive case, and an algebraic induction gives the general case.

A reduction corollary `energy_bound_of_high` records that a bound
`Energy k M B ≤ C * (B+1)^M` with `C ≥ 1` implies
`Energy k m B ≤ C * (B+1)^m` for every `1 ≤ m ≤ M` with the same constant `C`.
-/

open scoped BigOperators ComplexConjugate

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2_H1_R1

/-! ## Additive energy definitions (copied from W4) -/

/-- Tuples `Fin m → Nat` with all entries `≤ B`. -/
private def box (m B : Nat) : Finset (Fin m → Nat) :=
  Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)

/-- Sum of the `k`-th powers of the entries of `v`. -/
private def sumk (k : Nat) {m : Nat} (v : Fin m → Nat) : Nat := ∑ i, (v i) ^ k

/-- Ordered pairs of box tuples with equal sums of `k`-th powers. -/
private def Energy (k m B : Nat) : Finset ((Fin m → Nat) × (Fin m → Nat)) :=
  (box m B ×ˢ box m B).filter fun p => sumk k p.1 = sumk k p.2

lemma mem_box {m B : Nat} {v : Fin m → Nat} :
    v ∈ box m B ↔ ∀ i, v i ≤ B := by
  unfold box
  simp [Fintype.mem_piFinset, Finset.mem_range]

lemma card_box {m B : Nat} : (box m B).card = (B + 1) ^ m := by
  unfold box
  simp

lemma mem_Energy {k m B : Nat} {p : (Fin m → Nat) × (Fin m → Nat)} :
    p ∈ Energy k m B ↔
      p.1 ∈ box m B ∧ p.2 ∈ box m B ∧ sumk k p.1 = sumk k p.2 := by
  simp [Energy, and_assoc]

lemma sumk_le (k m B : Nat) {v : Fin m → Nat} (hv : v ∈ box m B) :
    sumk k v ≤ m * B ^ k := by
  unfold sumk
  calc ∑ i : Fin m, (v i) ^ k
      ≤ ∑ _i : Fin m, B ^ k := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact Nat.pow_le_pow_left (mem_box.mp hv i) k
    _ = m * B ^ k := by
        simp [Finset.card_univ, Fintype.card_fin]

/-! ## Finite character sums on `ZMod N` -/

section CharacterSum

variable {N : Nat} [NeZero N]

/-- The exponential sum `F(j) = ∑_{a=0}^B exp(2πi j a^k / N)` on `ZMod N`. -/
private noncomputable def energyFourier (k B : Nat) (j : ZMod N) : ℂ :=
  ∑ a ∈ Finset.range (B + 1), ZMod.stdAddChar (j * (a : ZMod N) ^ k)

/-- An additive character maps a finite sum to a finite product. -/
lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

lemma energyFourier_pow (k m B : Nat) (j : ZMod N) :
    (energyFourier k B j) ^ m =
      ∑ v ∈ box m B, ZMod.stdAddChar (j * (sumk k v : ZMod N)) := by
  classical
  unfold energyFourier
  rw [Finset.sum_pow']
  change ∑ p ∈ box m B, (∏ i : Fin m,
      ZMod.stdAddChar (j * (p i : ZMod N) ^ k)) = _
  refine Finset.sum_congr rfl ?_
  intro v hv
  have hcast : j * (sumk k v : ZMod N) = ∑ i : Fin m, j * (v i : ZMod N) ^ k := by
    rw [sumk, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Nat.cast_pow]
  rw [hcast]
  exact (addChar_map_sum ZMod.stdAddChar Finset.univ
    (fun i : Fin m => j * (v i : ZMod N) ^ k)).symm

lemma conj_stdAddChar (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply]
  rw [← Circle.coe_inv_eq_conj]
  congr 1
  exact (AddChar.map_neg_eq_inv ZMod.toCircle x).symm

lemma conj_energyFourier_pow (k m B : Nat) (j : ZMod N) :
    conj ((energyFourier k B j) ^ m) =
      ∑ v ∈ box m B, conj (ZMod.stdAddChar (j * (sumk k v : ZMod N))) := by
  rw [energyFourier_pow k m B j]
  exact map_sum conj (fun v => ZMod.stdAddChar (j * (sumk k v : ZMod N))) (box m B)

lemma energyFourier_mul_conj_pow (k m B : Nat) (j : ZMod N) :
    (energyFourier k B j) ^ m * conj ((energyFourier k B j) ^ m) =
      ∑ v ∈ box m B, ∑ w ∈ box m B,
        ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N))) := by
  rw [conj_energyFourier_pow k m B j, energyFourier_pow k m B j, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  refine Finset.sum_congr rfl ?_
  intro w hw
  rw [conj_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma sum_stdAddChar_mul_eq (t : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (j * t) =
      if t = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) t
    (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  simpa using h

omit [NeZero N] in
lemma natCast_eq_natCast_of_lt {a b : Nat} (ha : a < N) (hb : b < N) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    exact Nat.ModEq.eq_of_lt_of_lt h ha hb
  · intro h
    rw [h]

lemma sum_energyFourier_mul_conj_pow (k m B : Nat) (hN : m * B ^ k < N) :
    ∑ j : ZMod N,
        (energyFourier k B j) ^ m * conj ((energyFourier k B j) ^ m)
      = (N : ℂ) * ((Energy k m B).card : ℂ) := by
  classical
  have hbound : ∀ {v : Fin m → Nat}, v ∈ box m B → sumk k v < N := by
    intro v hv
    exact lt_of_le_of_lt (sumk_le k m B hv) hN
  calc
    ∑ j : ZMod N,
        (energyFourier k B j) ^ m * conj ((energyFourier k B j) ^ m)
        = ∑ j : ZMod N, ∑ v ∈ box m B, ∑ w ∈ box m B,
            ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N))) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact energyFourier_mul_conj_pow k m B j
    _ = ∑ v ∈ box m B, ∑ w ∈ box m B, ∑ j : ZMod N,
            ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N))) := by
          calc ∑ j : ZMod N, ∑ v ∈ box m B, ∑ w ∈ box m B,
                ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N)))
              = ∑ v ∈ box m B, ∑ j : ZMod N, ∑ w ∈ box m B,
                  ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N))) := by
                rw [Finset.sum_comm]
            _ = ∑ v ∈ box m B, ∑ w ∈ box m B, ∑ j : ZMod N,
                  ZMod.stdAddChar (j * ((sumk k v : ZMod N) - (sumk k w : ZMod N))) := by
                refine Finset.sum_congr rfl ?_
                intro v hv
                exact Finset.sum_comm
    _ = ∑ v ∈ box m B, ∑ w ∈ box m B,
          (if sumk k v = sumk k w then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          refine Finset.sum_congr rfl ?_
          intro w hw
          rw [sum_stdAddChar_mul_eq]
          by_cases hvw : sumk k v = sumk k w
          · have hzero : ((sumk k v : ZMod N) - (sumk k w : ZMod N)) = 0 := by
              rw [sub_eq_zero, hvw]
            simp [hvw]
          · have hnz : ((sumk k v : ZMod N) - (sumk k w : ZMod N)) ≠ 0 := by
              intro h
              apply hvw
              exact (natCast_eq_natCast_of_lt (hbound hv) (hbound hw)).mp (sub_eq_zero.mp h)
            simp [hnz, hvw]
    _ = (N : ℂ) * ((Energy k m B).card : ℂ) := by
          calc ∑ v ∈ box m B, ∑ w ∈ box m B,
                (if sumk k v = sumk k w then (N : ℂ) else 0)
              = ∑ p ∈ box m B ×ˢ box m B,
                  (if sumk k p.1 = sumk k p.2 then (N : ℂ) else 0) := by
                rw [Finset.sum_product]
            _ = ∑ p ∈ (box m B ×ˢ box m B).filter
                  (fun p : (Fin m → Nat) × (Fin m → Nat) =>
                    sumk k p.1 = sumk k p.2), (N : ℂ) := by
                rw [Finset.sum_filter]
            _ = ∑ _p ∈ Energy k m B, (N : ℂ) := rfl
            _ = (N : ℂ) * ((Energy k m B).card : ℂ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                ring

lemma sum_norm_pow (k m B : Nat) (hN : m * B ^ k < N) :
    ∑ j : ZMod N, ‖energyFourier k B j‖ ^ (2 * m) =
      (N : ℝ) * ((Energy k m B).card : ℝ) := by
  have h := sum_energyFourier_mul_conj_pow k m B hN
  have hterm : ∀ j : ZMod N,
      ((‖energyFourier k B j‖ ^ (2 * m) : ℝ) : ℂ)
      = (energyFourier k B j) ^ m * conj ((energyFourier k B j) ^ m) := by
    intro j
    have hnorm : Complex.normSq ((energyFourier k B j) ^ m)
        = ‖energyFourier k B j‖ ^ (2 * m) := by
      calc Complex.normSq ((energyFourier k B j) ^ m)
          = ‖(energyFourier k B j) ^ m‖ ^ 2 := Complex.normSq_eq_norm_sq _
        _ = (‖energyFourier k B j‖ ^ m) ^ 2 := by rw [Complex.norm_pow]
        _ = ‖energyFourier k B j‖ ^ (m * 2) := (pow_mul _ _ _).symm
        _ = ‖energyFourier k B j‖ ^ (2 * m) := by rw [Nat.mul_comm m 2]
    rw [← hnorm, ← Complex.mul_conj]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  rw [h]
  push_cast
  ring

end CharacterSum

/-! ## Finite moment inequality (Jensen / Hölder) -/

section Moment

/-- For nonnegative reals `x i` indexed by a finite type, the consecutive power
sums satisfy `(∑ x_i^m)^(m+1) ≤ card * (∑ x_i^(m+1))^m` for `m ≥ 1`. -/
lemma pow_sum_le_card_mul_pow_sum {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (m : Nat) (hm : 1 ≤ m) :
    (∑ i, x i ^ m) ^ (m + 1) ≤
      (Fintype.card ι : ℝ) * (∑ i, x i ^ (m + 1)) ^ m := by
  classical
  let S : ℝ := ∑ i, x i ^ (m + 1)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun i _ => pow_nonneg (hx i) (m + 1))
  by_cases hS0 : S = 0
  · have hsum0 : (∑ j, x j ^ (m + 1)) = 0 := hS0
    have hx0 : ∀ i, x i = 0 := by
      intro i
      have hterm : x i ^ (m + 1) = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => pow_nonneg (hx j) (m + 1))).mp hsum0 i (Finset.mem_univ i)
      exact (pow_eq_zero_iff (Nat.succ_ne_zero m)).mp hterm
    have hsum_m : ∑ i, x i ^ m = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [hx0 i]
      exact zero_pow (by omega : m ≠ 0)
    rw [hsum_m, hsum0]
    simp [zero_pow (Nat.succ_ne_zero m), zero_pow (by omega : m ≠ 0)]
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let w : ι → ℝ := fun i => x i ^ (m + 1) / S
    let z : ι → ℝ := fun i => if x i = 0 then 0 else (x i)⁻¹
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := by
      intro i hi
      dsimp [w]
      exact div_nonneg (pow_nonneg (hx i) (m + 1)) hSpos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
      dsimp [w]
      rw [← Finset.sum_div]
      change S / S = 1
      exact div_self hS0
    have hz_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ z i := by
      intro i hi
      dsimp [z]
      by_cases hi0 : x i = 0
      · simp [hi0]
      · rw [if_neg hi0]
        exact inv_nonneg.mpr (hx i)
    have hjensen := Real.pow_arith_mean_le_arith_mean_pow
      (Finset.univ : Finset ι) w z hw_nonneg hw_sum hz_nonneg (m + 1)
    have hL : ∑ i ∈ (Finset.univ : Finset ι), w i * z i =
        (∑ i, x i ^ m) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [w, z]
      by_cases hi0 : x i = 0
      · rw [hi0]
        simp [zero_pow (by omega : m ≠ 0)]
      · rw [if_neg hi0]
        have hpow : x i ^ (m + 1) = x i ^ m * x i := pow_succ (x i) m
        rw [hpow]
        field_simp [hi0, hS0]
    have hR : ∑ i ∈ (Finset.univ : Finset ι), w i * (z i) ^ (m + 1) ≤
        (Fintype.card ι : ℝ) / S := by
      calc ∑ i ∈ (Finset.univ : Finset ι), w i * (z i) ^ (m + 1)
          ≤ ∑ _i ∈ (Finset.univ : Finset ι), (1 / S) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            dsimp [w, z]
            by_cases hi0 : x i = 0
            · rw [hi0]
              simp
              positivity
            · rw [if_neg hi0]
              have hxpow : (x i ^ (m + 1)) * ((x i)⁻¹) ^ (m + 1) = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hi0, one_pow]
              have heq : x i ^ (m + 1) / S * ((x i)⁻¹) ^ (m + 1) = 1 / S := by
                rw [div_mul_eq_mul_div, hxpow]
              rw [heq]
        _ = (Fintype.card ι : ℝ) / S := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            rw [div_eq_mul_inv]
            ring
    have hjensen' : ((∑ i, x i ^ m) / S) ^ (m + 1) ≤
        (Fintype.card ι : ℝ) / S := by
      rw [← hL]
      exact le_trans hjensen hR
    have hmul := mul_le_mul_of_nonneg_right hjensen' (pow_nonneg hSpos.le (m + 1))
    have hleft : ((∑ i, x i ^ m) / S) ^ (m + 1) * S ^ (m + 1) =
        (∑ i, x i ^ m) ^ (m + 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hS0)]
    have hright : (Fintype.card ι : ℝ) / S * S ^ (m + 1) =
        (Fintype.card ι : ℝ) * S ^ m := by
      rw [pow_succ]
      field_simp [hS0]
    rw [hleft, hright] at hmul
    exact hmul

/-- Algebraic induction: if the consecutive log-convexity inequality holds for
all `p ≥ 1`, then `a m ^ M ≤ a M ^ m` for all `1 ≤ m ≤ M`. -/
lemma logconvex_of_consecutive (a : Nat → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hstep : ∀ p, 1 ≤ p → a p ^ (p + 1) ≤ a (p + 1) ^ p) :
    ∀ m M, 1 ≤ m → m ≤ M → a m ^ M ≤ a M ^ m := by
  intro m M hm hmM
  have key : ∀ k : Nat, a m ^ (m + k) ≤ a (m + k) ^ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep' : a (m + k) ^ (m + k + 1) ≤ a (m + k + 1) ^ (m + k) :=
          hstep (m + k) (by omega)
        have e1 : (a m ^ (m + k)) ^ (m + k + 1) ≤
            (a (m + k) ^ m) ^ (m + k + 1) :=
          pow_le_pow_left₀ (pow_nonneg (ha m) (m + k)) ih (m + k + 1)
        have e2 : (a (m + k) ^ (m + k + 1)) ^ m ≤
            (a (m + k + 1) ^ (m + k)) ^ m :=
          pow_le_pow_left₀ (pow_nonneg (ha (m + k)) (m + k + 1)) hstep' m
        have h1 : a m ^ ((m + k + 1) * (m + k)) ≤
            a (m + k) ^ ((m + k + 1) * m) := by
          have h' := e1
          rw [← pow_mul, ← pow_mul] at h'
          rw [Nat.mul_comm (m + k + 1) (m + k), Nat.mul_comm (m + k + 1) m]
          exact h'
        have h2 : a (m + k) ^ ((m + k + 1) * m) ≤
            a (m + k + 1) ^ (m * (m + k)) := by
          have h' := e2
          rw [← pow_mul, ← pow_mul] at h'
          rw [Nat.mul_comm m (m + k)]
          exact h'
        have hcomb : (a m ^ (m + k + 1)) ^ (m + k) ≤
            (a (m + k + 1) ^ m) ^ (m + k) := by
          rw [← pow_mul, ← pow_mul]
          exact le_trans h1 h2
        exact (pow_le_pow_iff_left₀ (pow_nonneg (ha m) (m + k + 1))
          (pow_nonneg (ha (m + k + 1)) m) (by omega : m + k ≠ 0)).mp hcomb
  have h := key (M - m)
  rwa [Nat.add_sub_of_le hmM] at h

end Moment

/-! ## Consecutive energy inequality and main results -/

/-- The consecutive case `Energy(k,m,B)^(m+1) ≤ Energy(k,m+1,B)^m` in `ℝ`. -/
lemma energy_step (k m B : Nat) (hm : 1 ≤ m) :
    ((Energy k m B).card : ℝ) ^ (m + 1) ≤ ((Energy k (m + 1) B).card : ℝ) ^ m := by
  let N : Nat := (m + 1) * B ^ k + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let x : ZMod N → ℝ := fun j => ‖energyFourier k B j‖ ^ 2
  have hx : ∀ j, 0 ≤ x j := fun j => by positivity
  have hcard : (Fintype.card (ZMod N) : ℝ) = (N : ℝ) := by
    rw [ZMod.card]
  have hmN : m * B ^ k < N := by
    dsimp [N]
    have hle : m * B ^ k ≤ (m + 1) * B ^ k :=
      Nat.mul_le_mul_right (B ^ k) (Nat.le_succ m)
    omega
  have hm1N : (m + 1) * B ^ k < N := by
    dsimp [N]
    omega
  have hSm : ∑ j : ZMod N, x j ^ m = (N : ℝ) * ((Energy k m B).card : ℝ) := by
    rw [← sum_norm_pow k m B hmN]
    refine Finset.sum_congr rfl ?_
    intro j hj
    dsimp [x]
    rw [pow_mul]
  have hSm1 : ∑ j : ZMod N, x j ^ (m + 1) =
      (N : ℝ) * ((Energy k (m + 1) B).card : ℝ) := by
    rw [← sum_norm_pow k (m + 1) B hm1N]
    refine Finset.sum_congr rfl ?_
    intro j hj
    dsimp [x]
    rw [pow_mul]
  have h := pow_sum_le_card_mul_pow_sum x hx m hm
  rw [hSm, hSm1, hcard] at h
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNpowpos : (0 : ℝ) < (N : ℝ) ^ (m + 1) := pow_pos hNposR _
  have hleft : ((N : ℝ) * ((Energy k m B).card : ℝ)) ^ (m + 1) =
      (N : ℝ) ^ (m + 1) * ((Energy k m B).card : ℝ) ^ (m + 1) := by
    rw [mul_pow]
  have hright : (N : ℝ) * ((N : ℝ) * ((Energy k (m + 1) B).card : ℝ)) ^ m =
      (N : ℝ) ^ (m + 1) * ((Energy k (m + 1) B).card : ℝ) ^ m := by
    rw [mul_pow, pow_succ]
    ring
  rw [hleft, hright] at h
  exact le_of_mul_le_mul_left h hNpowpos

/-- **Main theorem.** Log-convexity of the finite additive energy:
`Energy(k,m,B)^M ≤ Energy(k,M,B)^m` for `1 ≤ m ≤ M`. -/
theorem energy_holder (k m M B : Nat) (hm : 1 ≤ m) (hmM : m ≤ M) :
    (Energy k m B).card ^ M ≤ (Energy k M B).card ^ m := by
  have hreal : ((Energy k m B).card : ℝ) ^ M ≤ ((Energy k M B).card : ℝ) ^ m := by
    apply logconvex_of_consecutive (fun p => ((Energy k p B).card : ℝ))
      (fun p => by positivity)
      (fun p hp => energy_step k p B hp) m M hm hmM
  exact_mod_cast hreal

/-- A real-valued version of `energy_holder` for downstream analytic use. -/
theorem energy_holder_real (k m M B : Nat) (hm : 1 ≤ m) (hmM : m ≤ M) :
    ((Energy k m B).card : ℝ) ^ M ≤ ((Energy k M B).card : ℝ) ^ m := by
  exact_mod_cast energy_holder k m M B hm hmM

/-- Reduction corollary: if the energy at a larger exponent `M` is bounded by
`C * (B+1)^M`, then the energy at every `1 ≤ m ≤ M` is bounded by
`C * (B+1)^m` with the same constant `C ≥ 1`. -/
theorem energy_bound_of_high (k m M B C : Nat) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hC : 1 ≤ C) (h : (Energy k M B).card ≤ C * (B + 1) ^ M) :
    (Energy k m B).card ≤ C * (B + 1) ^ m := by
  have h1 : (Energy k m B).card ^ M ≤ (Energy k M B).card ^ m :=
    energy_holder k m M B hm hmM
  have h2 : (Energy k M B).card ^ m ≤ (C * (B + 1) ^ M) ^ m :=
    Nat.pow_le_pow_left h m
  have h3 : (C * (B + 1) ^ M) ^ m ≤ (C * (B + 1) ^ m) ^ M := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm M m]
    have hCm : C ^ m ≤ C ^ M := Nat.pow_le_pow_right (by omega : 0 < C) hmM
    exact Nat.mul_le_mul_right _ hCm
  have h4 : (Energy k m B).card ^ M ≤ (C * (B + 1) ^ m) ^ M :=
    le_trans h1 (le_trans h2 h3)
  exact (Nat.pow_le_pow_iff_left (by omega : M ≠ 0)).mp h4

/-- Real-valued reduction corollary, convenient for `O((B+1)^m)` bounds. -/
theorem energy_bound_of_high_real (k m M B : Nat) (hm : 1 ≤ m) (hmM : m ≤ M)
    (C : ℝ) (hC : 1 ≤ C)
    (h : ((Energy k M B).card : ℝ) ≤ C * ((B + 1 : Nat) : ℝ) ^ M) :
    ((Energy k m B).card : ℝ) ≤ C * ((B + 1 : Nat) : ℝ) ^ m := by
  have h1 : ((Energy k m B).card : ℝ) ^ M ≤ ((Energy k M B).card : ℝ) ^ m :=
    energy_holder_real k m M B hm hmM
  have h2 : ((Energy k M B).card : ℝ) ^ m ≤
      (C * ((B + 1 : Nat) : ℝ) ^ M) ^ m :=
    pow_le_pow_left₀ (by positivity) h m
  have h3 : (C * ((B + 1 : Nat) : ℝ) ^ M) ^ m ≤
      (C * ((B + 1 : Nat) : ℝ) ^ m) ^ M := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm M m]
    have hCm : C ^ m ≤ C ^ M := pow_le_pow_right₀ hC hmM
    exact mul_le_mul_of_nonneg_right hCm (pow_nonneg (by positivity) (m * M))
  have h4 : ((Energy k m B).card : ℝ) ^ M ≤
      (C * ((B + 1 : Nat) : ℝ) ^ m) ^ M :=
    le_trans h1 (le_trans h2 h3)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : M ≠ 0)).mp h4

/-! ## Reduction of the energy leaf to `H_A` and `H_B`

The target `H1` is the assertion that for every `k > m ≥ 3` with `m ≤ 4`,
there is a constant `C ≥ 1` with `Energy k m B ≤ C * (B+1)^m` for all `B`.
It splits into:

* `H_A`: the single case `k = 4, m = 3`;
* `H_B`: the cases `k ≥ 5, m = 4`.

The only remaining family `k ≥ 5, m = 3` follows from `H_B` by the finite
Hölder inequality `Energy(k,3,B)^4 ≤ Energy(k,4,B)^3` (`energy_bound_of_high`).
-/

/-- `H1`: the `k = 4, m = 3` case of the target (the only `m = 3` case not implied by `H2`). -/
def H1 : Prop :=
  ∃ C : Nat, 1 ≤ C ∧ ∀ B, (Energy 4 3 B).card ≤ C * (B + 1) ^ 3

/-- `H2`: the `k ≥ 5, m = 4` cases of the target. -/
def H2 : Prop :=
  ∀ k : Nat, 5 ≤ k →
    ∃ C : Nat, 1 ≤ C ∧ ∀ B, (Energy k 4 B).card ≤ C * (B + 1) ^ 4

/-- The `k ≥ 5, m = 3` step: `H2` implies the `m = 3` bound for every `k ≥ 5`
by Hölder: `Energy(k,3,B)^4 ≤ Energy(k,4,B)^3`. -/
theorem m3_kge5_of_H2 (h2 : H2) :
    ∀ k : Nat, 5 ≤ k →
      ∃ C : Nat, 1 ≤ C ∧ ∀ B, (Energy k 3 B).card ≤ C * (B + 1) ^ 3 := by
  intro k hk
  obtain ⟨C, hC, hbound⟩ := h2 k hk
  refine ⟨C, hC, ?_⟩
  intro B
  exact energy_bound_of_high k 3 4 B C (by norm_num) (by norm_num) hC (hbound B)

/-- **Main reduction theorem.** `H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2.H1 := by
  intro h1 h2 k m hm3 hmk hm4
  have hm_cases : m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl
  · have hk_cases : k = 4 ∨ 5 ≤ k := by omega
    rcases hk_cases with rfl | hk5
    · exact h1
    · exact m3_kge5_of_H2 h2 k hk5
  · exact h2 k (by omega)

end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2_H1_R1
