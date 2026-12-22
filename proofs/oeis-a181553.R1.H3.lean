import OMAReductions.R_oeis_a181553_R1

/- Proof of Zhi-Wei Sun's four conjectures for OEIS A181553.
   Statement credit to Sudharsan Rajendiran. The real and arithmetic
   arguments share a terminating product identity and two cubic maps.

   This proof uses Brafman's generating function and the cubic
   transformation at the second cusp. For earlier work on the real
   series see Chan, Wan and Zudilin (series III3).
   The Lean development builds on the A181553 manuscripts and code
   of @antanairesis's project, including the real normalization,
   finite products and Jacobi-sum midpoint argument developed with
   Claude, Neon and Codex. The trinomial coefficient proof adapts
   MO491655.coeff_trinomial from that project's Quadratic.lean. -/
section

/-! Constant-term projection and polynomial decomposition, A181553, manuscript 02 §§1–2. -/

namespace A181553.Projection

open scoped Polynomial PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {p e : ℕ}

/-! Shared scalar and formal-series algebra. -/

/-- Strip the prime factors of k. Bézout replaces any localization hypothesis. -/
lemma strip (hp : p.Prime) (reg : IsLeftRegular (p : R)) {k : ℕ} {a : R}
    (hk : ¬ p ^ e ∣ k) (h : (p : R) ^ e ∣ k * a) : (p : R) ∣ a := by
  induction e generalizing k with
  | zero => simp at hk
  | succ e ih =>
    by_cases hd : p ∣ k
    · obtain ⟨j, rfl⟩ := hd
      rw [pow_succ', Nat.cast_mul, mul_assoc] at h
      exact ih (fun hj ↦ hk (by rw [pow_succ']; exact mul_dvd_mul_left p hj))
        (reg.dvd_cancel_left.mp h)
    · exact (hp.coprime_iff_not_dvd.mpr hd).cast.dvd_of_dvd_mul_left
        ((dvd_pow_self _ (Nat.succ_ne_zero e)).trans h)

lemma polyReg (reg : IsLeftRegular (p : R)) : IsLeftRegular (p : R[X]) := by
  intro f g h
  ext i
  apply reg
  rw [← map_natCast Polynomial.C] at h
  simpa only [Polynomial.coeff_C_mul] using congrArg (fun t : R[X] ↦ t.coeff i) h

open PowerSeries

lemma coeffNat (n : ℕ) (f : R⟦X⟧) (i : ℕ) :
    coeff i ((n : R⟦X⟧) * f) = (n : R) * coeff i f := by
  rw [← map_natCast C, coeff_C_mul]

lemma seriesReg (reg : IsLeftRegular (p : R)) : IsLeftRegular (p : R⟦X⟧) := by
  intro f g h
  apply PowerSeries.ext
  intro i
  apply reg
  simpa only [coeffNat] using congrArg (coeff i) h

lemma coeNat (n : ℕ) : ((n : R[X]) : R⟦X⟧) = n :=
  map_natCast Polynomial.coeToPowerSeries.ringHom n

/-- The Wronskian is linear in its first argument over the coefficient ring. -/
def wr (a b : R⟦X⟧) := derivative R a * b - a * derivative R b

def Parallel (p e : ℕ) (a b : R⟦X⟧) := (p : R⟦X⟧) ^ e ∣ wr a b

variable {a b g : R⟦X⟧}

lemma wr_mul : wr (a * b) g = a * wr b g + derivative R a * b * g := by
  unfold wr
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma wr_nat (n : ℕ) : wr ((n : R⟦X⟧) * a) b = (n : R⟦X⟧) * wr a b := by
  rw [wr_mul, Derivation.map_natCast, zero_mul, zero_mul, add_zero]

lemma Parallel.through (ha : Parallel p e a g) (hb : Parallel p e b g)
    (hg : IsUnit (constantCoeff g)) : Parallel p e a b := by
  apply (isUnit_iff_constantCoeff.mpr hg).dvd_mul_right.mp
  rw [show wr a b * g = wr a g * b - wr b g * a by unfold wr; ring]
  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

lemma Parallel.times (hb : Parallel p e b g) (ha : (p : R⟦X⟧) ^ e ∣ derivative R a) :
    Parallel p e (a * b) g := by
  unfold Parallel
  rw [wr_mul]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)

lemma Parallel.add (ha : Parallel p e a g) (hb : Parallel p e b g) : Parallel p e (a + b) g := by
  rw [Parallel, show wr (a + b) g = wr a g + wr b g by unfold wr; rw [map_add]; ring]
  exact dvd_add ha hb

lemma Parallel.lift (ha : Parallel p e a g) : Parallel p (e+1) ((p : R⟦X⟧) * a) g := by
  rw [Parallel, wr_nat, pow_succ']
  exact mul_dvd_mul_left _ ha

lemma polyDeriv {f : R[X]} (h : (p : R[X]) ^ e ∣ Polynomial.derivative f) :
    (p : R⟦X⟧) ^ e ∣ derivative R f := by
  obtain ⟨t, ht⟩ := h
  rw [derivative_coe, ht, Polynomial.coe_mul, Polynomial.coe_pow, coeNat]
  exact dvd_mul_right _ _

/-! Laurent algebra. The parameter derivative and the auxiliary Euler operators
all preserve the exponent, so they share a single proof of Leibniz's rule. -/
section Laurent
open AddMonoidAlgebra
variable {ι : Type*}

abbrev LP (R ι : Type*) [CommRing R] := AddMonoidAlgebra R[X] (ι → ℤ)

def ct (F : LP R ι) := F.coeff 0

/-- Index none differentiates in t. Index some j acts by the signed j-th exponent. -/
def op (i : Option ι) (v : ι → ℤ) (a : R[X]) : R[X] :=
  match i with
  | none => Polynomial.derivative a
  | some j => (v j : R[X]) * a

@[simp] lemma op_zero (i : Option ι) (v : ι → ℤ) : op i v (0 : R[X]) = 0 := by
  cases i <;> simp [op]

def diag (i : Option ι) : LP R ι →+ LP R ι where
  toFun F := ofCoeff (Finsupp.onFinset F.coeff.support (fun v ↦ op i v (F.coeff v))
    fun v h ↦ Finsupp.mem_support_iff.mpr fun he ↦ h (by rw [he, op_zero]))
  map_zero' := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    exact op_zero i v
  map_add' F G := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    change op i v (F.coeff v + G.coeff v) = op i v (F.coeff v) + op i v (G.coeff v)
    cases i <;> simp [op, mul_add]

lemma diag_single (i : Option ι) (v : ι → ℤ) (a : R[X]) :
    diag i (single v a) = single v (op i v a) := by
  classical
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  change op i w (Finsupp.single v a w) = Finsupp.single v (op i v a) w
  by_cases h : v = w <;> simp [h]

def D (i : Option ι) : Derivation ℤ (LP R ι) (LP R ι) :=
  Derivation.mk' (diag i).toIntLinearMap (by
    intro F G
    change diag i (F * G) = F * diag i G + G * diag i F
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add F H hf hh => rw [add_mul, map_add, hf, hh, add_mul, map_add, mul_add]; ring
    | single v a =>
      induction G using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add G H hg hh => rw [mul_add, map_add, hg, hh, map_add, mul_add, add_mul]; ring
      | single w b =>
        simp only [single_mul_single, diag_single, add_comm w v, ← single_add]
        apply congrArg (single (v + w))
        cases i <;> simp [op, Polynomial.derivative_mul] <;> ring)

lemma coeffNatLP (F : LP R ι) (n : ℕ) (v : ι → ℤ) :
    ((n : LP R ι) * F).coeff v = (n : R[X]) * F.coeff v := by
  rw [← map_natCast (singleZeroRingHom (R := R[X]) (M := ι → ℤ))]
  exact coeff_single_zero_mul F _ _

lemma dvdLP {F : LP R ι} {n : ℕ} :
    (n : LP R ι) ∣ F ↔ ∀ v, (n : R[X]) ∣ F.coeff v := by
  classical
  constructor
  · rintro ⟨G, rfl⟩ v
    rw [coeffNatLP]
    exact dvd_mul_right _ _
  · intro h
    choose f hf using h
    refine ⟨ofCoeff (Finsupp.onFinset F.coeff.support
      (fun v ↦ if F.coeff v = 0 then 0 else f v) ?_), ?_⟩
    · intro v hv
      exact Finsupp.mem_support_iff.mpr fun he ↦ hv (if_pos he)
    · apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro v
      rw [coeffNatLP]
      change F.coeff v = (n : R[X]) * (if F.coeff v = 0 then 0 else f v)
      split
      · rename_i he
        rw [he, mul_zero]
      · exact hf v

/-- Here q is the modulus itself. Use flat_iff to work coefficientwise. -/
def Flat (q : ℕ) (F : LP R ι) := ∀ i, (q : LP R ι) ∣ D i F

lemma flat_iff {q : ℕ} {F : LP R ι} :
    Flat q F ↔ ∀ i v, (q : R[X]) ∣ op i v (F.coeff v) :=
  forall_congr' fun _ ↦ dvdLP

lemma Flat.mul {q : ℕ} {F G : LP R ι} (h : Flat q F) (k : Flat q G) : Flat q (F * G) := by
  intro i
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right (k i) _) (dvd_mul_of_dvd_right (h i) _)

lemma flat_pow (L : LP R ι) {q d : ℕ} (hd : q ∣ d) : Flat q (L ^ d) := by
  intro i
  rw [Derivation.leibniz_pow, nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast hd) _

/-- Strict bounds on each Laurent coordinate of the support. -/
def Box (q : ℕ) (F : LP R ι) :=
  ∀ v, F.coeff v ≠ 0 → ∀ j, (v j).natAbs < q

def Grid (q : ℕ) (v : ι → ℤ) := ∀ j, q ∣ (v j).natAbs

open Classical in
def project (q : ℕ) (F : LP R ι) : LP R ι := ofCoeff (F.coeff.filter (Grid q))

open Classical in
lemma coeff_project (q : ℕ) (F : LP R ι) (v : ι → ℤ) :
    (project q F).coeff v = if Grid q v then F.coeff v else 0 :=
  Finsupp.filter_apply _ _ _

lemma ct_project {q : ℕ} {F : LP R ι} (hb : Box q F) (G : LP R ι) :
    ct (F * project q G) = ct G * ct F := by
  classical
  unfold ct
  rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single (0 : ι → ℤ)]
  · simp [coeff_project, Grid, mul_comm]
  · intro v hv hn
    have h : ¬ Grid q (-v + 0) := by
      intro hg
      apply hn
      funext j
      have hd := hg j
      simp only [add_zero, Pi.neg_apply, Int.natAbs_neg] at hd
      have lt := hb v (Finsupp.mem_support_iff.mp hv) j
      by_contra ne
      exact (Nat.not_le.mpr lt) (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd)
    rw [coeff_project, if_neg h, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_mul]

lemma Flat.project {q : ℕ} {F : LP R ι} (h : Flat q F) :
    Flat q (Projection.project q F) := by
  apply flat_iff.mpr
  intro i v
  rw [coeff_project]
  split
  · exact flat_iff.mp h i v
  · simp

/-- Divide the discarded terms by p, retaining one less digit in every direction. -/
lemma Flat.split {F : LP R ι} (hp : p.Prime) (reg : IsLeftRegular (p : R))
    (h : Flat (p^(e+1)) F) :
    ∃ G, F = Projection.project (p^(e+1)) F + (p : LP R ι) * G ∧ Flat (p^e) G := by
  classical
  have hd : (p : LP R ι) ∣ F - Projection.project (p^(e+1)) F := by
    apply dvdLP.mpr
    intro v
    change (p : R[X]) ∣ F.coeff v - (Projection.project _ F).coeff v
    rw [coeff_project]
    split
    · simp
    · rename_i hv
      rw [sub_zero]
      obtain ⟨j, hj⟩ := not_forall.mp hv
      apply strip hp (polyReg reg) hj
      have hw : ((p ^ (e+1) : ℕ) : R[X]) ∣ (v j : R[X]) * F.coeff v :=
        flat_iff.mp h (some j) v
      rw [Nat.cast_pow] at hw
      rcases Int.natAbs_eq (v j) with he | he
      · rw [he, Int.cast_natCast] at hw
        exact hw
      · rw [he, Int.cast_neg, Int.cast_natCast, neg_mul, dvd_neg] at hw
        exact hw
  obtain ⟨G, hg⟩ := hd
  refine ⟨G, by rw [← hg, add_sub_cancel], flat_iff.mpr ?_⟩
  intro i v
  have hm := dvd_sub (h i) (h.project i)
  rw [← map_sub, hg, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
    smul_eq_mul] at hm
  have hc := dvdLP.mp hm v
  rw [coeffNatLP, pow_succ', Nat.cast_mul, (polyReg reg).dvd_cancel_left] at hc
  exact hc

/-- Only the selected residues need support and unit certificates. -/
structure Tower (L : LP R ι) (p e : ℕ) (n : ℕ → ℕ) : Prop where
  least : ∀ j ≤ e, n j < p ^ j
  nested : ∀ j < e, n (j+1) % p ^ j = n j
  box : ∀ j ≤ e, 0 < j → Box (p ^ j) (L ^ n j)
  unit : ∀ j ≤ e, 0 < j → IsUnit ((ct (L ^ n j)).coeff 0)

variable {L F : LP R ι} {n : ℕ → ℕ}

lemma Tower.unitAt (h : Tower L p e n) (j : ℕ) (hj : j ≤ e) :
    IsUnit (constantCoeff (ct (L ^ n j) : R⟦X⟧)) := by
  rw [Polynomial.constantCoeff_coe]
  rcases j with _ | j
  · have hn := h.least 0 hj
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn, ct, coeff_one_zero]
  · exact h.unit _ hj (Nat.succ_pos j)

lemma pow_residue (L : LP R ι) {q a b : ℕ} (hr : b % q = a) :
    L ^ b = L ^ a * L ^ (b - a) := by
  rw [← pow_add, Nat.add_sub_of_le (hr ▸ Nat.mod_le b q)]

/-- Constant-term projection at precision e (manuscript 02, §1). -/
theorem projection (hp : p.Prime) (reg : IsLeftRegular (p : R))
    (h : Tower L p e n) (hf : Flat (p ^ e) F) :
    Parallel p e (ct (L ^ n e * F) : R⟦X⟧) (ct (L ^ n e) : R⟦X⟧) := by
  induction e generalizing F with
  | zero => simp [Parallel]
  | succ e ih =>
    have prev : Tower L p e n :=
      ⟨fun j hj ↦ h.least j (by omega), fun j hj ↦ h.nested j (by omega),
       fun j hj ↦ h.box j (by omega), fun j hj ↦ h.unit j (by omega)⟩
    have hr := h.nested e (by omega)
    have hd : p ^ e ∣ n (e+1) - n e := by rw [← hr]; exact Nat.dvd_sub_mod _
    obtain ⟨G, he, hg⟩ := hf.split hp reg
    have low : Parallel p e (ct (L ^ n (e+1) * G) : R⟦X⟧) (ct (L ^ n (e+1)) : R⟦X⟧) := by
      rw [pow_residue L hr, mul_assoc]
      have hk := flat_pow L hd
      exact (ih prev (hk.mul hg)).through (ih prev hk) (prev.unitAt e le_rfl)
    have ht : (p : R[X]) ^ (e+1) ∣ Polynomial.derivative (ct F) := by
      rw [← Nat.cast_pow]
      exact flat_iff.mp hf none 0
    have eq : ct (L ^ n (e+1) * F) =
        ct F * ct (L ^ n (e+1)) + (p : R[X]) * ct (L ^ n (e+1) * G) := by
      have hct := ct_project (h.box (e+1) le_rfl (Nat.succ_pos _)) F
      conv => lhs; rw [he, mul_add, mul_left_comm _ (p : LP R ι) G]
      unfold ct at hct ⊢
      rw [coeff_add, Finsupp.add_apply, hct, coeffNatLP]
    rw [eq, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, coeNat]
    exact Parallel.add (Parallel.times (by simp [Parallel, wr, mul_comm]) (polyDeriv ht)) low.lift

/-- There is no restriction on the quotient of N by p^e. -/
theorem allIndex (hp : p.Prime) (reg : IsLeftRegular (p : R))
    (h : Tower L p e n) {N : ℕ} (hr : N % p ^ e = n e) :
    Parallel p e (ct (L ^ N) : R⟦X⟧) (ct (L ^ n e) : R⟦X⟧) := by
  rw [pow_residue L hr]
  exact projection hp reg h (flat_pow L (by rw [← hr]; exact Nat.dvd_sub_mod _))

end Laurent

/-! Recover a polynomial from a sparse series modulo p. -/

lemma series_dvd {n : ℕ} {s : R⟦X⟧} :
    (n : R⟦X⟧) ∣ s ↔ ∀ k, (n : R) ∣ coeff k s := by
  constructor
  · rintro ⟨t, rfl⟩ k
    rw [coeffNat]
    exact dvd_mul_right _ _
  · intro h
    choose f hf using h
    refine ⟨mk f, PowerSeries.ext fun k ↦ ?_⟩
    rw [coeffNat, coeff_mk, ← hf]

lemma sparse (hp : p.Prime) (reg : IsLeftRegular (p : R)) {s : R⟦X⟧}
    (hs : (p : R⟦X⟧) ^ e ∣ derivative R s) (k : ℕ) (hk : ¬ p ^ e ∣ k) :
    (p : R) ∣ coeff k s := by
  apply strip hp reg hk
  rw [← Nat.cast_pow] at hs
  cases k with
  | zero => simp at hk
  | succ j =>
    have h := series_dvd.mp hs j
    rw [coeff_derivative, Nat.cast_pow, mul_comm] at h
    simpa only [Nat.cast_succ] using h

open Finset

/-- At multiples of q the only possible nonzero term modulo p has P-index zero. -/
lemma recover {A P : R[X]} {s : R⟦X⟧} {q : ℕ}
    (hs : (A : R⟦X⟧) = P * s) (hc : P.coeff 0 = 1) (hd : P.natDegree < q)
    (h : ∀ k, ¬ q ∣ k → (p : R) ∣ coeff k s) :
    (p : R⟦X⟧) ∣ s - (Polynomial.expand R q (Polynomial.contract q A) : R⟦X⟧) := by
  apply series_dvd.mpr
  intro k
  have hq := Nat.zero_lt_of_lt hd
  rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_expand hq]
  split
  · rename_i hk
    rw [Polynomial.coeff_contract hq.ne', Nat.div_mul_cancel hk, ← Polynomial.coeff_coe,
      hs, PowerSeries.coeff_mul, ← sum_erase_add _ _ (show (0, k) ∈ antidiagonal k by simp),
      Polynomial.coeff_coe, hc, one_mul, dvd_sub_comm, add_sub_cancel_right]
    apply dvd_sum
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, hij⟩ := mem_erase.mp hij
    change (p : R) ∣ coeff i (P : R⟦X⟧) * coeff j s
    have he : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hj : q ∣ j
    · have hi : q ∣ i := (Nat.dvd_add_iff_left hj).mpr (he ▸ hk)
      have hne' : i ≠ 0 := by rintro rfl; simp at he; exact hne (by rw [he])
      have lt := hd.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hne') hi)
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt lt, zero_mul]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_right (h j hj) _
  · rename_i hk
    rw [sub_zero]
    exact h k hk

lemma peel (hp : p.Prime) (reg : IsLeftRegular (p : R)) {A P : R[X]}
    (hc : P.coeff 0 = 1) (hd : P.natDegree < p ^ e)
    (ha : Parallel p e (A : R⟦X⟧) (P : R⟦X⟧)) :
    (p : R[X]) ∣ A - P * Polynomial.expand R (p ^ e) (Polynomial.contract (p ^ e) A) := by
  have hu : IsUnit (P : R⟦X⟧) :=
    isUnit_iff_constantCoeff.mpr (by rw [Polynomial.constantCoeff_coe, hc]; exact isUnit_one)
  obtain ⟨s, hs⟩ := hu.dvd (a := (A : R⟦X⟧))
  have ht : (p : R⟦X⟧) ^ e ∣ derivative R s := by
    rw [Parallel, hs, mul_comm, wr_mul,
      show wr (P : R⟦X⟧) P = 0 by unfold wr; ring, mul_zero, zero_add,
      hu.dvd_mul_right, hu.dvd_mul_right] at ha
    exact ha
  have hm := dvd_mul_of_dvd_right (recover hs hc hd (sparse hp reg ht)) (P : R⟦X⟧)
  rw [mul_sub, ← hs, ← Polynomial.coe_mul, ← Polynomial.coe_sub] at hm
  rw [← Polynomial.C_eq_natCast, Polynomial.C_dvd_iff_dvd_coeff]
  intro k
  simpa only [Polynomial.coeff_coe] using series_dvd.mp hm k

/-! Equation (5) and its differentiated form. -/
section Decomposition
open Polynomial (expand contract)

/-- The right side of (5), with expand implementing t ↦ t^(p^i). -/
def block (p e : ℕ) (P B : ℕ → R[X]) :=
  ∑ i ∈ Icc 1 e, (p : R[X]) ^ (e-i) * (P i * expand R (p^i) (B i))

variable {P B : ℕ → R[X]} {Y : R⟦X⟧} {A : R[X]}

lemma block_succ (b : R[X]) :
    block p (e+1) P (Function.update B (e+1) b) =
      (p : R[X]) * block p e P B + P (e+1) * expand R (p^(e+1)) b := by
  unfold block
  rw [sum_Icc_succ_top (Nat.succ_pos e), Finset.mul_sum, Function.update_self,
    Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have le := (mem_Icc.mp hi).2
  rw [Function.update_of_ne (by omega : i ≠ e+1), Nat.succ_sub le, pow_succ', mul_assoc]

lemma expand_dvd (p i : ℕ) (b : R[X]) :
    (p : R[X]) ^ i ∣ Polynomial.derivative (expand R (p ^ i) b) := by
  rw [Polynomial.derivative_expand, Nat.cast_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma parallel_remainder (reg : IsLeftRegular (p : R)) {U V : R[X]}
    (ha : Parallel p (e+1) (A : R⟦X⟧) Y) (hu : Parallel p (e+1) (U : R⟦X⟧) Y)
    (he : A - U = (p : R[X]) * V) : Parallel p e (V : R⟦X⟧) Y := by
  have h := dvd_sub ha hu
  rw [show wr (A : R⟦X⟧) Y - wr (U : R⟦X⟧) Y = wr ((A - U : R[X]) : R⟦X⟧) Y by
    rw [Polynomial.coe_sub]; unfold wr; rw [map_sub]; ring, he, Polynomial.coe_mul,
    coeNat, wr_nat, pow_succ', (seriesReg reg).dvd_cancel_left] at h
  exact h

/-- The common formal series is only used before polynomial evaluation. -/
def Witnesses (p e : ℕ) (Y : R⟦X⟧) (P : ℕ → R[X]) :=
  ∀ i ∈ Icc 1 e, (P i).coeff 0 = 1 ∧ (P i).natDegree < p^i ∧ Parallel p i (P i) Y

theorem decompose (hp : p.Prime) (reg : IsLeftRegular (p : R))
    (hy : IsUnit (constantCoeff Y)) (hw : Witnesses p e Y P)
    (ha : Parallel p e (A : R⟦X⟧) Y) :
    ∃ B, (p : R[X]) ^ e ∣ A - block p e P B := by
  induction e generalizing A with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨hc, hd, ht⟩ := hw (e+1) (by simp)
    let b := contract (p^(e+1)) A
    obtain ⟨V, he⟩ := peel hp reg hc hd (ha.through ht hy)
    have hu : Parallel p (e+1) ((P (e+1) * expand R (p^(e+1)) b : R[X]) : R⟦X⟧) Y := by
      rw [Polynomial.coe_mul, mul_comm]
      exact ht.times (polyDeriv (expand_dvd p _ b))
    have prev : Witnesses p e Y P := fun i hi ↦
      hw i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, Nat.le_succ_of_le (mem_Icc.mp hi).2⟩)
    obtain ⟨B, hB⟩ := ih prev (parallel_remainder reg ha hu he)
    refine ⟨Function.update B (e+1) b, ?_⟩
    rw [block_succ, add_comm ((p : R[X]) * block p e P B), ← sub_sub,
      show A - P (e+1) * expand R (p^(e+1)) b = _ from he, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hB

/-- Differentiate a polynomial congruence, dropping every derivative of a multiplier. -/
theorem differentiate (h : (p : R[X]) ^ e ∣ A - block p e P B) :
    (p : R[X]) ^ e ∣ Polynomial.derivative A -
        block p e (fun i ↦ Polynomial.derivative (P i)) B := by
  have hd : (p : R[X]) ^ e ∣ Polynomial.derivative A - Polynomial.derivative (block p e P B) := by
    obtain ⟨t, ht⟩ := h
    rw [← Polynomial.derivative_sub, ht, ← Nat.cast_pow, Polynomial.derivative_natCast_mul]
    exact dvd_mul_right _ _
  refine (dvd_add hd (show (p : R[X]) ^ e ∣ Polynomial.derivative (block p e P B) -
    block p e (fun i ↦ Polynomial.derivative (P i)) B from ?_)).trans (dvd_of_eq (by ring))
  unfold block
  rw [Polynomial.derivative_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro i hi
  have le := (mem_Icc.mp hi).2
  rw [← Nat.cast_pow p (e-i), Polynomial.derivative_natCast_mul, Polynomial.derivative_mul,
    mul_add, add_sub_cancel_left, Nat.cast_pow]
  have ht := mul_dvd_mul (dvd_refl ((p : R[X]) ^ (e-i)))
    (dvd_mul_of_dvd_right (expand_dvd p i (B i)) (P i))
  rwa [← pow_add, Nat.sub_add_cancel le] at ht

/-- Both congruences use exactly the same multipliers. -/
theorem decomposition (hp : p.Prime) (reg : IsLeftRegular (p : R))
    (hy : IsUnit (constantCoeff Y)) (hw : Witnesses p e Y P)
    (ha : Parallel p e (A : R⟦X⟧) Y) :
    ∃ B, (p : R[X]) ^ e ∣ A - block p e P B ∧
      (p : R[X]) ^ e ∣ Polynomial.derivative A -
        block p e (fun i ↦ Polynomial.derivative (P i)) B := by
  obtain ⟨B, h⟩ := decompose hp reg hy hw ha
  exact ⟨B, h, differentiate h⟩

/-- This applies separately to either output, with no restriction at zeros of P. -/
theorem evaluate {S : Type*} [CommRing S] [Algebra R S] (x : S)
    (h : (p : R[X]) ^ e ∣ A - block p e P B) :
    (p : S) ^ e ∣ Polynomial.aeval x A -
      ∑ i ∈ Icc 1 e, (p : S) ^ (e-i) *
        (Polynomial.aeval x (P i) * Polynomial.aeval (x ^ (p^i)) (B i)) := by
  simpa only [block, map_natCast, map_pow, map_sub, map_sum, map_mul, Polynomial.expand_aeval]
    using map_dvd (Polynomial.aeval x) h

end Decomposition
end
end A181553.Projection

/-! Downstream tests. No application-specific identities are used. -/
namespace A181553.Projection.Tests
open AddMonoidAlgebra
open scoped Polynomial PowerSeries

variable {R ι : Type*} [CommRing R] {p e : ℕ}

/-- A uniform radius suffices for both intended Laurent factors. -/
lemma radius {L : LP R ι} {r : ℕ} (h : Box (r+1) L) (n : ℕ) :
    Box (r*n+1) (L^n) := by
  classical
  induction n with
  | zero =>
    intro v hv j
    by_cases he : v = 0
    · simp [he]
    · simp [one_def, he] at hv
  | succ n ih =>
    intro v hv j
    rw [pow_succ, coeff_mul_apply_left, Finsupp.sum] at hv
    by_contra hbad
    apply hv
    apply Finset.sum_eq_zero
    intro w hw
    have hn := ih w (Finsupp.mem_support_iff.mp hw) j
    suffices L.coeff (-w + v) = 0 by rw [this, mul_zero]
    by_contra he
    have hb := h _ he j
    have ht := Int.natAbs_add_le (w j) ((-w + v) j)
    rw [show w j + (-w + v) j = v j by simp] at ht
    rw [Nat.mul_succ] at hbad
    exact hbad (Nat.lt_succ_of_le (ht.trans (Nat.add_le_add
      (Nat.le_of_lt_succ hn) (Nat.le_of_lt_succ hb))))

/-- Compare two arbitrarily large indices via the tower of the first. -/
lemma compareIndices {L : LP R ι} {r N M : ℕ} (hp : p.Prime)
    (reg : IsLeftRegular (p : R)) (h : Box (r+1) L)
    (hu : ∀ k : ℕ, (ct (L^k)).coeff 0 = 1)
    (bound : ∀ j ≤ e, 0 < j → r * (N % p^j) < p^j)
    (hm : M % p^e = N % p^e) :
    Parallel p e (ct (L^N) : R⟦X⟧) (ct (L^M) : R⟦X⟧) := by
  have ht : Tower L p e (fun j ↦ N % p^j) := by
    refine ⟨fun j _ ↦ Nat.mod_lt _ (pow_pos hp.pos _), fun j _ ↦
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ j)), ?_, ?_⟩
    · intro j hj hj' v hv i
      exact lt_of_lt_of_le (radius h _ v hv i) (bound j hj hj')
    · intro j _ _
      rw [hu]
      exact isUnit_one
  exact (allIndex hp reg ht (N := N) rfl).through (allIndex hp reg ht hm) (ht.unitAt e le_rfl)

theorem oneAxis {L : LP R Unit} {N M : ℕ} (hp : p.Prime)
    (reg : IsLeftRegular (p : R)) (h : Box 2 L)
    (hu : ∀ k : ℕ, (ct (L^k)).coeff 0 = 1) (hm : M % p^e = N % p^e) :
    Parallel p e (ct (L^N) : R⟦X⟧) (ct (L^M) : R⟦X⟧) :=
  compareIndices (r := 1) hp reg h hu
    (fun j _ _ ↦ by rw [one_mul]; exact Nat.mod_lt _ (pow_pos hp.pos _)) hm

theorem twoAxes {L : LP R Bool} {N M : ℕ} (hp : p.Prime)
    (reg : IsLeftRegular (p : R)) (h : Box 3 L)
    (hu : ∀ k : ℕ, (ct (L^k)).coeff 0 = 1)
    (half : ∀ j ≤ e, 0 < j → 2 * (N % p^j) + 1 = p^j)
    (hm : M % p^e = N % p^e) :
    Parallel p e (ct (L^N) : R⟦X⟧) (ct (L^M) : R⟦X⟧) :=
  compareIndices (r := 2) hp reg h hu (fun j hj hj' ↦ (half j hj hj').le) hm

end A181553.Projection.Tests
section

/-!
# Homogeneous Trinomial Legendre Polynomials and Brafman Coefficient Extraction

Defines the integral homogeneous trinomial Legendre polynomial `trinomLeg k U W` over any
commutative ring `R`:
`trinomLeg k U W = ∑ j ∈ range (k / 2 + 1), C(k, 2j) * C(2j, j) * W^j * U^(k - 2j)`.

Proves:
* `trinomLeg_eq_coeff_trinomial`: central trinomial bridge `[X^k](W X² + U X + 1)^k`
  (adapted from `MO491655.coeff_trinomial` in `Quadratic.lean`),
* `trinomLeg_add_mul`: `trinomLeg k (α + β) (α * β) = ∑ i ≤ k, C(k, i)² α^i β^(k - i)`,
* `trinomLeg_diag`: `trinomLeg k (2 * z) (z ^ 2) = C(2k, k) * z^k`,
* `trinomLeg_scale`: weighted homogeneity `trinomLeg k (l * U) (l ^ 2 * W) = l ^ k * trinomLeg k U W`,
* `coeff_brafmanTerm`: exact integer bivariate coefficient extraction
  `[u^r v^s] trinomLeg k (u + v - 2uv) (u(1-u)v(1-v)) = (-1)^(r+s-k) C(k, r) C(k, s) C(r+s, k)`.
-/

open Finset Polynomial

namespace A181553

section TrinomLeg

variable {R : Type*} [CommRing R]

/-- Homogeneous trinomial Legendre polynomial over any commutative ring:
for `U, V` with `W = (U² - V²) / 4`, this equals `L_k(U, V) = V^k P_k(U / V)`. -/
def trinomLeg (k : ℕ) (U W : R) : R :=
  ∑ j ∈ range (k / 2 + 1),
    (k.choose (2 * j) * (2 * j).choose j : R) * W ^ j * U ^ (k - 2 * j)

lemma map_trinomLeg {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (U W : R) :
    f (trinomLeg k U W) = trinomLeg k (f U) (f W) := by
  simp [trinomLeg, map_sum, map_mul, map_pow, map_natCast]

lemma trinomLeg_zero (U W : R) : trinomLeg 0 U W = 1 := by
  simp [trinomLeg]

lemma trinomLeg_scale (k : ℕ) (l U W : R) :
    trinomLeg k (l * U) (l ^ 2 * W) = l ^ k * trinomLeg k U W := by
  rw [trinomLeg, trinomLeg, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h2j : 2 * j ≤ k := by have := mem_range.mp hj; omega
  have hpow : l ^ k = (l ^ 2) ^ j * l ^ (k - 2 * j) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h2j]
  rw [mul_pow, mul_pow, hpow]
  ring

private lemma sum_range_even (n : ℕ) (g : ℕ → R) (hg : ∀ l ≤ n, ¬ Even l → g l = 0) :
    ∑ l ∈ range (n + 1), g l = ∑ j ∈ range (n / 2 + 1), g (2 * j) := by
  symm
  rw [← Finset.sum_image (s := range (n / 2 + 1)) (g := fun j => 2 * j) (f := g)
    (fun _ _ _ _ h => by dsimp at h; omega)]
  refine Finset.sum_subset ?_ ?_
  · intro l hl
    rcases mem_image.mp hl with ⟨j, hj, rfl⟩
    exact mem_range.mpr (by have := mem_range.mp hj; omega)
  · intro l hl hl'
    refine hg l (by have := mem_range.mp hl; omega) ?_
    rintro ⟨j, rfl⟩
    apply hl'
    exact mem_image.mpr ⟨j, mem_range.mpr (by have := mem_range.mp hl; omega), by ring⟩

private lemma coeff_even_part (a c : R) (l : ℕ) :
    ((C a * X ^ 2 + C c) ^ l).coeff l =
      if Even l then (l.choose (l / 2) : R) * (a * c) ^ (l / 2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ range (l + 1),
      ((C a * X ^ 2) ^ i * (C c) ^ (l - i) * (l.choose i : R[X])).coeff l =
        if l = 2 * i then (l.choose i : R) * a ^ i * c ^ (l - i) else 0 := by
    intro i _
    have hpoly : (C a * X ^ 2) ^ i * (C c) ^ (l - i) * (l.choose i : R[X]) =
        C ((l.choose i : R) * a ^ i * c ^ (l - i)) * X ^ (2 * i) := by
      simp only [map_mul, map_pow, map_natCast, mul_pow, ← pow_mul]
      ring
    rw [hpoly, coeff_C_mul_X_pow]
  rw [sum_congr rfl hterm]
  split_ifs with h
  · rcases h with ⟨j, rfl⟩
    rw [sum_eq_single j]
    · simp only [if_pos (show j + j = 2 * j by ring), show (j + j) / 2 = j by omega,
        show j + j - j = j by omega, mul_pow]
      ring
    · intro i _ hi; rw [if_neg]; omega
    · intro hj; simp only [mem_range] at hj; omega
  · refine sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro rfl
    exact h ⟨i, by ring⟩

/-- Central trinomial coefficient identity (adapted from `MO491655.coeff_trinomial`). -/
theorem brafman_coeff_trinomial (a b c : R) (n : ℕ) :
    ((C a * X ^ 2 + C b * X + C c) ^ n).coeff n =
      ∑ j ∈ range (n / 2 + 1),
        (n.choose (2 * j) * (2 * j).choose j : R) * (a * c) ^ j * b ^ (n - 2 * j) := by
  rw [show C a * X ^ 2 + C b * X + C c = C b * X + (C a * X ^ 2 + C c) by ring, add_pow,
    finsetSum_coeff]
  have hterm : ∀ k ∈ range (n + 1),
      ((C b * X) ^ k * (C a * X ^ 2 + C c) ^ (n - k) * (n.choose k : R[X])).coeff n =
        (n.choose k : R) * b ^ k * ((C a * X ^ 2 + C c) ^ (n - k)).coeff (n - k) := by
    intro k hk
    have hpoly : (C b * X) ^ k * (C a * X ^ 2 + C c) ^ (n - k) * (n.choose k : R[X]) =
        X ^ k * (C ((n.choose k : R) * b ^ k) * (C a * X ^ 2 + C c) ^ (n - k)) := by
      simp only [map_mul, map_pow, map_natCast, mul_pow]
      ring
    rw [hpoly, coeff_X_pow_mul', if_pos (by have := mem_range.mp hk; omega), coeff_C_mul]
  rw [sum_congr rfl hterm, ← sum_range_reflect]
  simp only [coeff_even_part, Nat.add_sub_cancel]
  rw [sum_range_even n]
  · refine sum_congr rfl fun j hj => ?_
    have h2j : 2 * j ≤ n := by have := mem_range.mp hj; omega
    have h1 : n - (n - 2 * j) = 2 * j := by omega
    rw [h1, if_pos ⟨j, by ring⟩, show 2 * j / 2 = j by omega, Nat.choose_symm h2j]
    ring
  · intro l hln hl
    rw [show n - (n - l) = l by omega, if_neg hl, mul_zero]

theorem trinomLeg_eq_coeff_trinomial (k : ℕ) (U W : R) :
    trinomLeg k U W = ((C W * X ^ 2 + C U * X + 1) ^ k).coeff k := by
  rw [show (1 : R[X]) = C 1 from map_one C |>.symm, brafman_coeff_trinomial, trinomLeg]
  refine sum_congr rfl fun j _ => ?_
  simp

private lemma coeff_C_mul_X_add_one_pow (a : R) (k i : ℕ) :
    ((C a * X + 1) ^ k).coeff i = (k.choose i : R) * a ^ i := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ j ∈ range (k + 1),
      ((C a * X) ^ j * 1 ^ (k - j) * (k.choose j : R[X])).coeff i =
        if j = i then (k.choose j : R) * a ^ j else 0 := by
    intro j _
    have hpoly : (C a * X) ^ j * 1 ^ (k - j) * (k.choose j : R[X]) =
        C ((k.choose j : R) * a ^ j) * X ^ j := by
      simp only [map_mul, map_pow, map_natCast, mul_pow, one_pow, mul_one]
      ring
    rw [hpoly, coeff_C_mul_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [sum_congr rfl hterm, sum_ite_eq']
  by_cases hik : i ≤ k
  · simp [Nat.lt_succ_of_le hik]
  · simp [show ¬ i < k + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : k < i)]

/-- Homogeneous Legendre binomial-square expansion over any commutative ring:
`trinomLeg k (α + β) (α * β) = ∑ i ≤ k, C(k, i)² α^i β^(k - i)`. -/
theorem trinomLeg_add_mul (k : ℕ) (α β : R) :
    trinomLeg k (α + β) (α * β) =
      ∑ i ∈ range (k + 1), (k.choose i : R) ^ 2 * α ^ i * β ^ (k - i) := by
  rw [trinomLeg_eq_coeff_trinomial]
  have hfac : C (α * β) * X ^ 2 + C (α + β) * X + 1 = (C α * X + 1) * (C β * X + 1) := by
    simp only [map_mul, map_add]
    ring
  rw [hfac, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_C_mul_X_add_one_pow, coeff_C_mul_X_add_one_pow, Nat.choose_symm hik]
  ring

/-- Diagonal specialization: `trinomLeg k (2z) (z²) = C(2k, k) z^k`. -/
theorem trinomLeg_diag (k : ℕ) (z : R) :
    trinomLeg k (2 * z) (z ^ 2) = ((2 * k).choose k : R) * z ^ k := by
  have h := trinomLeg_add_mul k z z
  rw [show z + z = 2 * z by ring, show z * z = z ^ 2 by ring] at h
  rw [h]
  have hterm : ∀ i ∈ range (k + 1),
      (k.choose i : R) ^ 2 * z ^ i * z ^ (k - i) = (k.choose i : R) ^ 2 * z ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hik]
  rw [sum_congr rfl hterm, ← sum_mul]
  congr 1
  have hv := Nat.add_choose_eq k k k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => k.choose i * k.choose j)] at hv
  have hv' : (2 * k).choose k = ∑ i ∈ range (k + 1), k.choose i ^ 2 := by
    rw [two_mul, hv]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hi)), sq]
  simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast (R := R)) hv'.symm

/-- Connection to the A181553 registered sequence `a(k) = ∑ C(k, 2j) C(2j, j) 98^(k - 2j)`. -/
theorem trinomLeg_98_one (k : ℕ) :
    trinomLeg k (98 : R) 1 =
      ((∑ j ∈ range (k / 2 + 1), k.choose (2 * j) * (2 * j).choose j * 98 ^ (k - 2 * j) : ℕ) : R) := by
  simp [trinomLeg, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

end TrinomLeg

section BivariateExtraction

variable {R : Type*} [CommRing R]

/-- The `k`-th bivariate Brafman polynomial term `L_k(u + v - 2uv, v - u)` in `R[X][X]`,
with inner variable `u = C X` and outer variable `v = X`. -/
noncomputable def brafmanTerm (k : ℕ) : R[X][X] :=
  trinomLeg k (C X + X - 2 * C X * X) (C X * (1 - C X) * X * (1 - X))

lemma brafmanTerm_eq_sum (k : ℕ) :
    brafmanTerm (R := R) k =
      ∑ i ∈ range (k + 1),
        C (C ((k.choose i : R) ^ 2) * (X ^ i * (1 - X) ^ (k - i))) *
          ((X ^ (k - i) * (1 - X) ^ i : R[X]).map C) := by
  have h := trinomLeg_add_mul k (C (X : R[X]) * (1 - X)) (X * (1 - C (X : R[X])))
  have h1 : C (X : R[X]) * (1 - X) + X * (1 - C (X : R[X])) = C X + X - 2 * C X * X := by ring
  have h2 : C (X : R[X]) * (1 - X) * (X * (1 - C (X : R[X]))) =
      C X * (1 - C X) * X * (1 - X) := by ring
  rw [h1, h2] at h
  rw [brafmanTerm, h]
  refine sum_congr rfl fun i _ => ?_
  have hmap : ((X ^ (k - i) * (1 - X) ^ i : R[X]).map C) = X ^ (k - i) * (1 - X) ^ i := by
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  rw [hmap]
  simp only [map_mul, map_pow, map_sub, map_one, map_natCast, mul_pow]
  ring

private lemma coeff_C_mul_map_C (p q : R[X]) (r s : ℕ) :
    ((C p * q.map C).coeff s).coeff r = p.coeff r * q.coeff s := by
  rw [coeff_C_mul, coeff_map, coeff_mul_C]

private lemma coeff_X_pow_mul_one_sub_X_pow (i j r : ℕ) :
    ((X : R[X]) ^ i * (1 - X) ^ j).coeff r =
      if i ≤ r then (-1 : R) ^ (r - i) * (j.choose (r - i) : R) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with hir
  · rw [sub_eq_add_neg, add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ t ∈ range (j + 1),
        ((-X : R[X]) ^ t * 1 ^ (j - t) * (j.choose t : R[X])).coeff (r - i) =
          if t = r - i then (-1 : R) ^ t * (j.choose t : R) else 0 := by
      intro t _
      have hpoly : (-X : R[X]) ^ t * 1 ^ (j - t) * (j.choose t : R[X]) =
          C ((-1 : R) ^ t * (j.choose t : R)) * X ^ t := by
        rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one,
          map_natCast]
        ring
      rw [hpoly, coeff_C_mul_X_pow]
      by_cases ht : t = r - i
      · subst ht; simp
      · simp [ht, Ne.symm ht]
    rw [sum_congr rfl hterm, sum_ite_eq']
    by_cases hle : r - i ≤ j
    · simp [Nat.lt_succ_of_le hle]
    · simp [show ¬ r - i < j + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : j < r - i)]
  · rfl

private lemma choose_sq_mul_choose_mul_choose (k r s i : ℕ) (hik : i ≤ k) (hir : i ≤ r)
    (hjs : k - i ≤ s) (hrk : r ≤ k) (hsk : s ≤ k) :
    k.choose i ^ 2 * (k - i).choose (r - i) * i.choose (s - (k - i)) =
      k.choose r * k.choose s * (r.choose i * s.choose (k - i)) := by
  have h1 : k.choose i * i.choose (s - (k - i)) = k.choose s * s.choose (k - i) := by
    have hsub : s - (k - i) = i - (k - s) := by omega
    rw [hsub, Nat.choose_symm (by omega : k - s ≤ i)]
    have hm := Nat.choose_mul (n := k) (k := i) (s := k - s) (by omega)
    rw [Nat.choose_symm hsk, show k - (k - s) = s by omega,
      show i - (k - s) = s - (k - i) by omega, Nat.choose_symm hjs] at hm
    exact hm
  have h2 : k.choose i * (k - i).choose (r - i) = k.choose r * r.choose i := by
    rw [← Nat.choose_symm hik]
    have hsub : r - i = (k - i) - (k - r) := by omega
    rw [hsub, Nat.choose_symm (by omega : k - r ≤ k - i)]
    have hm := Nat.choose_mul (n := k) (k := k - i) (s := k - r) (by omega)
    rw [Nat.choose_symm hrk, show k - (k - r) = r by omega,
      show k - i - (k - r) = r - i by omega, Nat.choose_symm hir] at hm
    exact hm
  calc k.choose i ^ 2 * (k - i).choose (r - i) * i.choose (s - (k - i))
      = (k.choose i * (k - i).choose (r - i)) * (k.choose i * i.choose (s - (k - i))) := by ring
    _ = (k.choose r * r.choose i) * (k.choose s * s.choose (k - i)) := by rw [h1, h2]
    _ = k.choose r * k.choose s * (r.choose i * s.choose (k - i)) := by ring

/-- Exact integer coefficient extraction for the `k`-th Brafman term:
for ALL `k, r, s : ℕ` and any commutative ring `R`,
`[u^r v^s] L_k(u+v-2uv, v-u) = (-1)^(r+s-k) * C(k, r) * C(k, s) * C(r+s, k)`. -/
theorem coeff_brafmanTerm (k r s : ℕ) :
    ((brafmanTerm (R := R) k).coeff s).coeff r =
      (-1 : R) ^ (r + s - k) * (k.choose r : R) * (k.choose s : R) * ((r + s).choose k : R) := by
  rw [brafmanTerm_eq_sum, finsetSum_coeff, finsetSum_coeff]
  simp_rw [coeff_C_mul_map_C, coeff_C_mul, coeff_X_pow_mul_one_sub_X_pow]
  by_cases hbounds : r ≤ k ∧ s ≤ k
  · rcases hbounds with ⟨hrk, hsk⟩
    have hterm : ∀ i ∈ range (k + 1),
        (k.choose i : R) ^ 2 *
          (if i ≤ r then (-1 : R) ^ (r - i) * ((k - i).choose (r - i) : R) else 0) *
          (if k - i ≤ s then (-1 : R) ^ (s - (k - i)) * (i.choose (s - (k - i)) : R) else 0) =
        (-1 : R) ^ (r + s - k) * (k.choose r : R) * (k.choose s : R) *
          ((r.choose i * s.choose (k - i) : ℕ) : R) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      split_ifs with hir hjs
      · have hsign : (-1 : R) ^ (r - i) * (-1 : R) ^ (s - (k - i)) = (-1 : R) ^ (r + s - k) := by
          rw [← pow_add]
          congr 1
          omega
        have hnat := choose_sq_mul_choose_mul_choose k r s i hik hir hjs hrk hsk
        have hcast : ((k.choose i : R) ^ 2 * ((k - i).choose (r - i) : R) *
            (i.choose (s - (k - i)) : R)) =
            (k.choose r : R) * (k.choose s : R) * ((r.choose i * s.choose (k - i) : ℕ) : R) := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast (R := R)) hnat
        calc (k.choose i : R) ^ 2 * ((-1 : R) ^ (r - i) * ((k - i).choose (r - i) : R)) *
              ((-1 : R) ^ (s - (k - i)) * (i.choose (s - (k - i)) : R))
            = ((-1 : R) ^ (r - i) * (-1 : R) ^ (s - (k - i))) *
                ((k.choose i : R) ^ 2 * ((k - i).choose (r - i) : R) *
                  (i.choose (s - (k - i)) : R)) := by ring
          _ = (-1 : R) ^ (r + s - k) *
                ((k.choose r : R) * (k.choose s : R) *
                  ((r.choose i * s.choose (k - i) : ℕ) : R)) := by rw [hsign, hcast]
          _ = _ := by ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : s < k - i)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : r < i)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : r < i)]
        simp
    rw [sum_congr rfl hterm, ← mul_sum]
    have hv := Nat.add_choose_eq r s k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.choose i * s.choose j)] at hv
    have hvcast : (∑ i ∈ range (k + 1), ((r.choose i * s.choose (k - i) : ℕ) : R)) =
        ((r + s).choose k : R) := by
      simpa only [Nat.cast_sum] using congrArg (Nat.cast (R := R)) hv.symm
    rw [hvcast]
  · have hzero : (k.choose r : R) * (k.choose s : R) = 0 := by
      rcases not_and_or.mp hbounds with hkr | hks
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkr)]; simp
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hks)]; simp
    rw [mul_assoc ((-1 : R) ^ (r + s - k)), hzero, mul_zero, zero_mul]
    refine sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    split_ifs with hir hjs
    · rcases not_and_or.mp hbounds with hkr | hks
      · rw [Nat.choose_eq_zero_of_lt (by omega : k - i < r - i)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : i < s - (k - i))]; simp
    · simp
    · simp
    · simp

end BivariateExtraction

end A181553
end

/-! Normalization over any ring equipped with a half. -/
namespace A181553.Finite
open Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {h : R}

def weight (k : ℕ) := (2*k).centralBinom * k.centralBinom

def c (h : R) (k : ℕ) : R := weight k * (h^6)^k

def H (h : R) : R⟦X⟧ := PowerSeries.mk (c h)

@[simp] lemma c_zero (h : R) : c h 0 = 1 := by simp [c, weight, Nat.centralBinom]

lemma weight_step (k : ℕ) :
    (k+1)^2 * weight (k+1) = 4*(4*k+1)*(4*k+3)*weight k := by
  unfold weight
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*(2*k+1) by omega)
  calc
    _ = ((2*k+1) * ((2*k+1+1) * (2*k+1+1).centralBinom)) *
        ((k+1)*(k+1).centralBinom) := by ring
    _ = _ := by
      rw [Nat.succ_mul_centralBinom_succ, Nat.succ_mul_centralBinom_succ k,
        mul_left_comm (2*k+1), Nat.succ_mul_centralBinom_succ (2*k)]
      ring

lemma c_step (hh : 2*h = 1) (k : ℕ) :
    ((k:R)+1)^2 * c h (k+1) = (k*(k+1) + 3*h^4) * c h k := by
  have hw := congrArg (Nat.cast : ℕ → R) (weight_step k)
  push_cast at hw
  unfold c
  rw [← mul_assoc, hw, pow_succ]
  have h4 : 16*h^4 = 1 := by rw [show 16*h^4 = (2*h)^4 by ring, hh, one_pow]
  have he : 4*(4*(k:R)+1)*(4*k+3)*h^6 = k*(k+1)+3*h^4 := by
    calc
      _ = (4*k+1)*(4*k+3)*h^4*(2*h)^2 := by ring
      _ = _ := by rw [hh]; linear_combination ((k:R)^2+k) * h4
  linear_combination (weight k : R) * (h^6)^k * he

lemma choose_down (n k : ℕ) :
    ((k:R)+1) * n.choose (k+1) = ((n:R)-k) * n.choose k := by
  by_cases hk : k ≤ n
  · have e := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_succ] at e
    rw [mul_comm, e, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),
      Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

lemma choose_up (n k : ℕ) :
    ((k:R)+1) * (n+1).choose (k+1) = ((n:R)+1) * n.choose k := by
  have e := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at e
  rw [mul_comm, ← e]

end
end A181553.Finite

/-! A triangular product proof using the integer bivariate coefficients. -/
namespace A181553.Finite
open Finset
variable {R : Type*} [CommRing R] {h : R}

def row (R : Type*) [CommRing R] (r s k : ℕ) : R :=
  (-1:R)^(r+s+k) * k.choose r * k.choose s * (r+s).choose k

lemma bcoeff (r s k : ℕ) :
    ((brafmanTerm (R := R) k).coeff s).coeff r = row R r s k := by
  rw [coeff_brafmanTerm, row]
  by_cases hk : k ≤ r+s
  · have he : r+s+k = (r+s-k)+2*k := by omega
    rw [he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hk)]

lemma lowerTop (n r : ℕ) :
    ((n:R)+1) * n.choose r = ((n:R)+1-r) * (n+1).choose r := by
  by_cases hr : r ≤ n+1
  · have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq n r)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_succ] at h
    rw [mul_comm, h, mul_comm]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < r),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < r)]

lemma pascal (r s k : ℕ) :
    ((r:R)+1) * (r+1+s).choose (k+1) =
      ((k:R)+1+r+1) * (r+s).choose (k+1) + ((k:R)+1-s) * (r+s).choose k := by
  rw [show r+1+s = r+s+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  have hd := choose_down (R := R) (r+s) k
  rw [Nat.cast_add] at hd
  linear_combination -hd

lemma row_step (r s k : ℕ) :
    ((r:R)+1)^2 * row R (r+1) s (k+1) =
      ((r:R)*(r+1)-((k:R)+1)*(k+2)) * row R r s (k+1) +
      ((k:R)+1)^2 * row R r s k := by
  have hr := choose_down (R := R) (k+1) r
  rw [Nat.cast_succ] at hr
  let z := (-1:R)^(r+s+k)
  unfold row
  rw [show r+1+s+(k+1) = r+s+k+2 by omega, show r+s+(k+1) = r+s+k+1 by omega,
    pow_add, neg_one_sq, pow_succ]
  calc
    _ = z * (((r:R)+1)*(k+1).choose (r+1)) * (k+1).choose s *
          (((r:R)+1)*(r+1+s).choose (k+1)) := by dsimp [z]; ring
    _ = _ := by
      rw [hr, pascal]
      have hl := lowerTop (R := R) k r
      have hu := lowerTop (R := R) k s
      rw [show ((k:R)+1)^2 * (z * k.choose r * k.choose s * (r+s).choose k) =
        z * (((k:R)+1)*k.choose r) * (((k:R)+1)*k.choose s) * (r+s).choose k by ring,
        hl, hu]
      dsimp [z]
      ring

def phi (h : R) (r s m : ℕ) := ∑ k ∈ range (m+1), c h k * row R r s k

lemma phi_step (hh : 2*h = 1) (r s m : ℕ) (hm : r+s < m) :
    ((r:R)+1)^2 * phi h (r+1) s m = ((r:R)*(r+1)+3*h^4) * phi h r s m := by
  let f (k : ℕ) := c h k * ((k:R)*(k+1)+3*h^4) * row R r s k
  have hz : f m = 0 := by simp [f, row, Nat.choose_eq_zero_of_lt hm]
  have ht : ∑ k ∈ range (m+1), (f k - (k:R)^2 * c h k * row R r s (k-1)) = 0 := by
    rw [sum_sub_distrib, sum_range_succ, hz, add_zero, sum_range_succ', sub_eq_zero]
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      Nat.add_sub_cancel, Nat.cast_succ, c_step hh, f, mul_comm (c h _)]
  rw [phi, phi, Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  rw [← neg_zero, ← ht, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  cases k with
  | zero =>
    cases r <;> simp [f, row]
  | succ k =>
    simp only [f, Nat.cast_succ, Nat.add_sub_cancel]
    linear_combination c h (k+1) * row_step (R := R) r s k

theorem phi_eq (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (r s m : ℕ) (hm : r+s ≤ m) : phi h r s m = c h r * c h s := by
  induction r with
  | zero =>
    rw [phi, sum_eq_single s]
    · simp [row, ← two_mul, pow_mul]
    · intro k _ hn
      rcases lt_or_gt_of_ne hn with hk | hk
      · simp [row, Nat.choose_eq_zero_of_lt hk]
      · simp [row, Nat.choose_eq_zero_of_lt hk]
    · simp [show s ≤ m by omega]
  | succ r ih =>
    have hr := reg (r+1) (by omega)
    rw [Nat.cast_succ] at hr
    apply hr.pow 2
    dsimp only
    rw [phi_step hh r s m (by omega), ih (by omega), ← mul_assoc, ← c_step hh, mul_assoc]

end A181553.Finite

/-! The formal product along arbitrary polynomial paths through the origin. -/
namespace A181553.Finite
open Polynomial Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {h : R} {u w : R[X]}

def B (k : ℕ) (u w : R) := trinomLeg k (u+w-2*u*w) (u*(1-u)*w*(1-w))

lemma B_sum (k : ℕ) (u w : R) :
    B k u w = ∑ i ∈ range (k+1),
      (k.choose i : R)^2 * (u*(1-w))^i * (w*(1-u))^(k-i) := by
  rw [← trinomLeg_add_mul, B]
  congr 1 <;> ring

lemma B_order (hu : X ∣ u) (hw : X ∣ w) (k : ℕ) : X^k ∣ B k u w := by
  rw [B_sum]
  apply dvd_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := mul_dvd_mul
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hu (1-w)) i)
      ((k.choose i : R[X])^2))
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hw (1-u)) (k-i))
  rwa [← pow_add, Nat.add_sub_of_le hi'] at hd

def along (u w : R[X]) : R[X][X] →+* R[X] := eval₂RingHom (compRingHom u) w

lemma along_C (f : R[X]) : along u w (C f) = f.comp u := eval₂_C _ _
lemma along_X : along u w X = w := eval₂_X _ _

lemma along_map (f : R[X]) : along u w (f.map C) = f.comp w := by
  change eval₂ _ _ _ = _
  rw [eval₂_map]
  have hc : (compRingHom u).comp C = C := by ext; simp
  rw [hc]
  rfl

lemma along_B (k : ℕ) : along u w (brafmanTerm k) = B k u w := by
  rw [brafmanTerm, map_trinomLeg]
  simp only [B, map_mul, map_sub, map_add, map_one, map_ofNat, along_C, along_X, X_comp]

/-- Equality on the triangle r+s ≤ m suffices after composition. -/
lemma along_jet (hu : X ∣ u) (hw : X ∣ w) (m : ℕ) {F G : R[X][X]}
    (hfg : ∀ r s : ℕ, r+s ≤ m → (F.coeff s).coeff r = (G.coeff s).coeff r) :
    (along u w F).coeff m = (along u w G).coeff m := by
  rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
  let D := F-G
  change (along u w D).coeff m = 0
  rw [D.as_sum_range_C_mul_X_pow, map_sum, finsetSum_coeff]
  apply sum_eq_zero
  intro s _
  rw [map_mul, map_pow, along_C, along_X, comp_eq_sum_left, Polynomial.sum, sum_mul,
    finsetSum_coeff]
  apply sum_eq_zero
  intro r hr
  have ht : m < r+s := by
    by_contra! he
    exact (mem_support_iff.mp hr) (by simp only [D, coeff_sub, hfg r s he, sub_self])
  apply (X_pow_dvd_iff.mp _ m ht)
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu _) _)
    (pow_dvd_pow_of_dvd hw _)

lemma product_trunc (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hu : X ∣ u) (hw : X ∣ w) (m : ℕ) :
    let f := PowerSeries.trunc (m+1) (H h)
    (f.comp u * f.comp w).coeff m =
      ∑ k ∈ range (m+1), c h k * (B k u w).coeff m := by
  intro f
  let G : R[X][X] := ∑ k ∈ range (m+1), C (C (c h k)) * brafmanTerm k
  have he : (along u w (C f * f.map C)).coeff m = (along u w G).coeff m := by
    apply along_jet hu hw
    intro r s hrs
    rw [coeff_C_mul, coeff_map, coeff_mul_C]
    simp only [f, PowerSeries.coeff_trunc, if_pos (show s < m+1 by omega),
      if_pos (show r < m+1 by omega), H, PowerSeries.coeff_mk]
    rw [← phi_eq hh reg r s m hrs]
    simp only [G, finsetSum_coeff, coeff_C_mul, bcoeff, phi]
  rw [map_mul, along_C, along_map] at he
  rw [he]
  simp only [G, map_sum, map_mul, along_C, C_comp, along_B, finsetSum_coeff, coeff_C_mul]

def HAt (h : R) (u : R[X]) : R⟦X⟧ := PowerSeries.subst (u : R⟦X⟧) (H h)

lemma canSubst (hu : X ∣ u) : PowerSeries.HasSubst (u : R⟦X⟧) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change PowerSeries.constantCoeff (u : R⟦X⟧) = 0
  rw [constantCoeff_coe, ← X_dvd_iff]
  exact hu

lemma subst_poly (hu : X ∣ u) (f : R[X]) :
    PowerSeries.subst (u : R⟦X⟧) (f : R⟦X⟧) = (f.comp u : R[X]) := by
  rw [PowerSeries.subst_coe (canSubst hu)]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_comp, Polynomial.coe_add, hf, hg]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      mul_comp, C_comp, pow_comp, X_comp, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]
    rfl

lemma subst_jet (hu : X ∣ u) (h : R) {n m : ℕ} (hn : n ≤ m) :
    PowerSeries.coeff n (HAt h u) = ((PowerSeries.trunc (m+1) (H h)).comp u).coeff n := by
  rw [← coeff_coe, ← subst_poly hu, HAt, PowerSeries.coeff_subst' (canSubst hu),
    PowerSeries.coeff_subst' (canSubst hu)]
  apply finsum_congr
  intro d
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i hd
    rw [← Polynomial.coe_pow, coeff_coe,
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hu d) n (by omega), smul_zero, smul_zero]

/-- Coefficient form of the formal identity (2), for every path through zero. -/
theorem formalProduct (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hu : X ∣ u) (hw : X ∣ w) (m : ℕ) :
    PowerSeries.coeff m (HAt h u * HAt h w) =
      ∑ k ∈ range (m+1), c h k * (B k u w).coeff m := by
  rw [← product_trunc hh reg hu hw m, PowerSeries.coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [subst_jet hu h (m := m) (by omega), subst_jet hw h (m := m) (by omega)]

end
end A181553.Finite

/-! One denominator lemma and one passage from finite jets to Wronskians. -/
namespace A181553.Finite
open Finset PowerSeries Projection
variable {R : Type*} [CommRing R] {p e M b k : ℕ}

lemma clear (hp : p.Prime) (reg : IsLeftRegular (p : R)) {x : R}
    (d : ℕ) (hk : k ≤ M) (hb : e + d * padicValNat p M.factorial ≤ b)
    (h : (p:R)^b ∣ (k.factorial:R)^d * x) : (p:R)^e ∣ x := by
  have : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p M.factorial
  obtain ⟨u, hu⟩ : p^v ∣ M.factorial := pow_padicValNat_dvd
  have co : p.Coprime u := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero M)
    change p^(v+1) ∣ M.factorial
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hd
  have ht := (pow_dvd_pow (p:R) hb).trans (h.trans
    (mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.cast_dvd_cast
      (Nat.factorial_dvd_factorial hk)) d) x))
  change (p:R)^(e+d*v) ∣ (M.factorial:R)^d * x at ht
  rw [hu, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_assoc,
    mul_comm d v, pow_add, mul_comm ((p:R)^e), (reg.pow _).dvd_cancel_left] at ht
  have hc : IsCoprime (p:R) u := co.cast
  exact (show IsCoprime ((p:R)^e) ((u:R)^d) from hc.pow_left.pow_right).dvd_of_dvd_mul_left ht

lemma mulDiff {q a b c d : R} (h : q ∣ a - b) (g : q ∣ c - d) :
    q ∣ a*c - b*d := by
  rw [show a*c - b*d = (a-b)*c + b*(c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

lemma sumDiff {ι : Type*} {s : Finset ι} {f g : ι → R} {q : R}
    (h : ∀ i ∈ s, q ∣ f i - g i) : q ∣ ∑ i ∈ s, f i - ∑ i ∈ s, g i := by
  rw [← sum_sub_distrib]
  exact dvd_sum h

/-- To check coefficient n of the Wronskian, only the jet through n+1 is needed. -/
theorem fromJets {A Y : R⟦X⟧}
    (h : ∀ M : ℕ, ∃ F : R⟦X⟧, Parallel p e A F ∧
      ∀ k ≤ M, (p:R)^e ∣ coeff k F - coeff k Y) : Parallel p e A Y := by
  rw [Parallel, ← Nat.cast_pow, series_dvd]
  intro n
  obtain ⟨F, hf, he⟩ := h (n+1)
  rw [Parallel, ← Nat.cast_pow, series_dvd] at hf
  have hw := hf n
  rw [Nat.cast_pow] at hw ⊢
  suffices (p:R)^e ∣ coeff n (wr A F) - coeff n (wr A Y) by
    simpa using dvd_sub hw this
  rw [← map_sub, show wr A F - wr A Y = wr A (F-Y) by unfold wr; rw [map_sub]; ring,
    wr, map_sub, coeff_mul, coeff_mul]
  apply dvd_sub <;> apply dvd_sum
  · intro ij hij
    rw [map_sub]
    exact dvd_mul_of_dvd_right (he _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)) _
  · intro ij hij
    rw [coeff_derivative, map_sub]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (he _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)) _) _

lemma sameResidue {q a d m n : ℕ} (hc : q.Coprime d) (hm : q ∣ d*m+a)
    (hn : q ∣ d*n+a) : m % q = n % q :=
  Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a)
    ((Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hn).symm))

/-- Signed falling factorial, simultaneously the first half of the Legendre pair. -/
lemma falling (n k : ℕ) :
    (k.factorial:R) * ((-1:R)^k * n.choose k) =
      ∏ j ∈ range k, ((j:R)-n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    linear_combination -(k.factorial:R) * (-1:R)^k * choose_down (R := R) n k

lemma prodDiff {q : R} {f g : ℕ → R} (h : ∀ j, q ∣ f j - g j) (k : ℕ) :
    q ∣ (∏ j ∈ range k, f j) - ∏ j ∈ range k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ]
    exact mulDiff ih (h _)

end A181553.Finite

/-! A shifted binomial extracts both the Legendre and the two independent Laurent axes. -/
namespace A181553.Finite
open Finset Projection AddMonoidAlgebra
open scoped Polynomial
noncomputable section
variable {R ι : Type*} [CommRing R]

def mon (v : ι → ℤ) : LP R ι := single v 1
def plus (v : ι → ℤ) : LP R ι := mon v + 1
def pair (v : ι → ℤ) (n k : ℕ) : LP R ι := plus v ^ n * plus (-v) ^ k

def sc : R[X] →+* LP R ι := singleZeroRingHom

lemma sc_eq (a : R[X]) : (sc a : LP R ι) = single 0 a := rfl

lemma ct_sc (a : R[X]) (F : LP R ι) : ct (sc a * F) = a * ct F :=
  coeff_single_zero_mul F a 0

lemma ct_sum {α : Type*} (s : Finset α) (f : α → LP R ι) :
    ct (∑ i ∈ s, f i) = ∑ i ∈ s, ct (f i) := by
  simp only [ct, coeff_sum, Finsupp.finsetSum_apply]

lemma pair_shift (v : ι → ℤ) (n k : ℕ) :
    (pair v n k : LP R ι) = (mon v + 1)^(n+k) * mon (-v)^k := by
  have eq : (plus (-v) : LP R ι) = (mon v + 1) * mon (-v) := by
    rw [add_mul, one_mul, plus, mon, mon, single_mul_single, add_neg_cancel, one_mul,
      ← one_def, add_comm]
  rw [pair, eq, plus, mul_pow, ← mul_assoc, ← pow_add]

/-- The coordinate j of F is identically zero on its support. -/
def off (j : ι) (F : LP R ι) := ∀ v, F.coeff v ≠ 0 → v j = 0

lemma pair_extract {j : ι} {v : ι → ℤ} (hv : v j = 1) {F : LP R ι}
    (hf : off j F) (n k : ℕ) :
    ct (F * pair v n k) = ct F * ((n+k).choose k : R[X]) := by
  classical
  rw [pair_shift, add_pow, sum_mul, Finset.mul_sum, ct_sum, sum_eq_single k]
  · simp only [one_pow, mul_one, mon, single_pow, mul_right_comm (single _ _)
      ((↑((n+k).choose k)) : LP R ι), single_mul_single, smul_neg, add_neg_cancel]
    rw [← one_def, one_mul, mul_comm F, ct, coeffNatLP, mul_comm]
    rfl
  · intro i _ hi
    rw [one_pow, mul_one, mul_right_comm, mon, mon, single_pow, single_pow,
      one_pow, one_pow, single_mul_single, mul_one, ← mul_assoc, mul_comm _ (↑_ : LP R ι),
      ct, coeffNatLP, coeff_mul_single_apply]
    have hz : F.coeff (0 + -(i • v + k • -v)) = 0 := by
      by_contra h
      have he := hf _ h
      simp [hv, nsmul_eq_mul] at he
      omega
    rw [hz, zero_mul, mul_zero]
  · simp

lemma off_one (j : ι) : off j (1 : LP R ι) := by
  classical
  intro v hv
  by_cases he : v = 0
  · simp [he]
  · simp [one_def, he] at hv

lemma pair_ct {j : ι} {v : ι → ℤ} (hv : v j = 1) (n k : ℕ) :
    ct (pair v n k : LP R ι) = ((n+k).choose k : R[X]) := by
  simpa [ct, coeff_one_zero] using pair_extract hv (off_one (R := R) j) n k

lemma off_pair {j : ι} {v : ι → ℤ} (hv : v j = 0) (n k : ℕ) :
    off j (pair v n k : LP R ι) := by
  classical
  intro w hw
  by_contra hn
  apply hw
  rw [pair_shift, add_pow, sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  rw [one_pow, mul_one, mul_right_comm, mon, mon, single_pow, single_pow, single_mul_single,
    mul_comm, coeffNatLP]
  have ne : i • v + k • -v ≠ w := by
    intro he
    apply hn
    rw [← he]
    simp [hv]
  rw [coeff_single, Finsupp.single_eq_of_ne ne.symm, mul_zero]

lemma boxSum {q : ℕ} {F G : LP R ι} (a : Box q F) (b : Box q G) : Box q (F+G) := by
  intro v hv j
  by_cases hf : F.coeff v = 0
  · exact b v (by simpa [hf] using hv) j
  exact a v hf j

lemma boxSc {q : ℕ} (a : R[X]) {F : LP R ι} (h : Box q F) : Box q (sc a * F) := by
  intro v hv
  apply h
  rw [sc_eq, coeff_single_zero_mul] at hv
  exact right_ne_zero_of_mul hv

lemma boxPair {v : ι → ℤ} (hv : ∀ j, (v j).natAbs ≤ 1) {n k q : ℕ}
    (hn : n < q) (hk : k < q) : Box q (pair v n k : LP R ι) := by
  classical
  intro w hw j
  by_contra bad
  apply hw
  rw [pair_shift, add_pow, sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i hi
  rw [one_pow, mul_one, mul_right_comm, mon, mon, single_pow, single_pow, single_mul_single,
    mul_comm, coeffNatLP]
  have ne : i • v + k • -v ≠ w := by
    intro he
    rw [← he, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul,
      nsmul_eq_mul] at bad
    have := hv j
    have := mem_range.mp hi
    have h : v j = -1 ∨ v j = 0 ∨ v j = 1 := by omega
    rcases h with h | h | h <;> rw [h] at bad <;> simp at bad <;> omega
  rw [coeff_single, Finsupp.single_eq_of_ne ne.symm, mul_zero]
end
end A181553.Finite

namespace A181553.Finite
open Projection Finset Polynomial
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {h : R} {n k p i b M a : ℕ}

def legL (R : Type*) [CommRing R] : LP R Unit :=
  plus 1 * (1 - sc X * plus (-1))

def leg (R : Type*) [CommRing R] (n : ℕ) : R[X] := ct (legL R ^ n)

def P (R : Type*) [CommRing R] (p i : ℕ) := leg R (p^i / 4)

lemma legBox : Box 2 (legL R) := by
  have hb : ∀ j : Unit, ((1 : Unit → ℤ) j).natAbs ≤ 1 := fun _ ↦ le_rfl
  rw [show legL R = pair 1 1 0 + sc (-X) * pair 1 1 1 by
    simp only [legL, pair, pow_one, pow_zero, mul_one, map_neg]; ring]
  exact boxSum (boxPair hb (by decide) (by decide))
    (boxSc _ (boxPair hb (by decide) (by decide)))

def Q (R : Type*) [CommRing R] (n k : ℕ) : R :=
  (-1:R)^k * n.choose k * (n+k).choose k

theorem legSum (n : ℕ) :
    leg R n = ∑ k ∈ range (n+1), C (Q R n k) * X^k := by
  rw [leg, legL, mul_pow, sub_eq_neg_add, add_pow, Finset.mul_sum, ct_sum]
  apply sum_congr rfl
  intro k _
  rw [one_pow, mul_one,
    show (plus 1 : LP R Unit)^n * ((-(sc X * plus (-1)))^k * (n.choose k : LP R Unit)) =
      sc ((-X : R[X])^k * (n.choose k : R[X])) * pair 1 n k by
        rw [map_mul, map_pow, map_neg, map_natCast, pair,
          show -(sc X * plus (-1) : LP R Unit) = (-sc X) * plus (-1) by ring, mul_pow]; ring,
    ct_sc, pair_ct (j := ()) (by rfl), Q]
  rw [show (-X : R[X]) = -1 * X by ring, mul_pow]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  ring

theorem legCoeff (n k : ℕ) : (leg R n).coeff k = Q R n k := by
  rw [legSum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rename_i h
    simp [Q, Nat.choose_eq_zero_of_lt (by omega : n < k)]

lemma legZero (n : ℕ) : (leg R n).coeff 0 = 1 := by simp [legCoeff, Q]

lemma legDegree (n : ℕ) : (leg R n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [legCoeff, Q, Nat.choose_eq_zero_of_lt hk]

lemma rising (n k : ℕ) :
    (k.factorial:R) * (n+k).choose k = ∏ j ∈ range k, ((n:R)+j+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      ← Nat.add_assoc, mul_right_comm, mul_comm ((k:R)+1), mul_assoc]
    have he := choose_up (R := R) (n+k) k
    rw [Nat.cast_add] at he
    linear_combination (k.factorial:R) * he

theorem Q_cleared (n k : ℕ) :
    (k.factorial:R)^2 * Q R n k =
      ∏ j ∈ range k, (((j:R)-n) * (n+j+1 : R)) := by
  rw [prod_mul_distrib, ← falling, ← rising, Q]
  ring

lemma c_cleared (hh : 2*h = 1) (k : ℕ) :
    (k.factorial:R)^2 * c h k =
      ∏ j ∈ range k, ((j:R)*(j+1)+3*h^4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (k.factorial:R)^2 * c_step hh k

/-- Choose a representative of -a/4 with the numerator class held fixed. -/
def quarter (a q : ℕ) := if q % 4 = a then q / 4 else (3*q) / 4

lemma quarter_spec (ha : a = 1 ∨ a = 3) {q : ℕ} (hq : Odd q) :
    quarter a q < q ∧ q ∣ 4 * quarter a q + a := by
  rw [Nat.odd_iff] at hq
  unfold quarter
  split
  · exact ⟨by omega, 1, by omega⟩
  · exact ⟨by omega, 3, by omega⟩

lemma quarter_nested (ha : a = 1 ∨ a = 3) (ho : Odd p) (le : i ≤ b) :
    quarter a (p^b) % p^i = quarter a (p^i) := by
  obtain ⟨lt, hd⟩ := quarter_spec ha (show Odd (p^i) from ho.pow)
  have co : (p^i).Coprime 4 :=
    (Nat.coprime_two_left.mpr (show Odd (p^i) from ho.pow)).symm.pow_right 2
  have hb := (quarter_spec ha (show Odd (p^b) from ho.pow)).2
  exact (sameResidue co ((pow_dvd_pow p le).trans hb) hd).trans
    (Nat.mod_eq_of_lt lt)

theorem legFinite (hp : p.Prime) (reg : IsLeftRegular (p:R)) (hh : 2*h = 1)
    (ha : a = 1 ∨ a = 3) (hn : p^b ∣ 4*n+a)
    (hb : i + 2 * padicValNat p M.factorial ≤ b) (hk : k ≤ M) :
    (p:R)^i ∣ (leg R n).coeff k - c h k := by
  apply clear hp reg 2 hk hb
  rw [legCoeff, mul_sub, Q_cleared, c_cleared hh]
  apply prodDiff
  intro j
  have h4 : 16*h^4 = 1 := by rw [show 16*h^4 = (2*h)^4 by ring, hh, one_pow]
  have hd : (p:R)^b ∣ (4*(n:R)+1)*(4*n+3) := by
    have hcast := Nat.cast_dvd_cast (α := R) hn
    rcases ha with rfl | rfl
    · exact dvd_mul_of_dvd_left (by push_cast at hcast; exact hcast) _
    · exact dvd_mul_of_dvd_right (by push_cast at hcast; exact hcast) _
  refine (dvd_mul_of_dvd_left hd (-h^4)).trans (dvd_of_eq ?_)
  linear_combination -((n:R)^2+n) * h4

theorem legParallel (hp : p.Prime) (ho : Odd p) (reg : IsLeftRegular (p:R))
    (hh : 2*h = 1) (i : ℕ) :
    Parallel p i (P R p i : R⟦X⟧) (H h) := by
  let a := p^i % 4
  have ha : a = 1 ∨ a = 3 := by
    have := Nat.odd_iff.mp (show Odd (p^i) from ho.pow)
    unfold a
    omega
  apply fromJets
  intro M
  let b := i + 2 * padicValNat p M.factorial
  let n := quarter a (p^b)
  have hr : n % p^i = (p^i / 4) % p^i := by
    have he : quarter a (p^i) = p^i / 4 := if_pos rfl
    rw [← he, Nat.mod_eq_of_lt (quarter_spec ha (show Odd (p^i) from ho.pow)).1]
    exact quarter_nested ha ho (Nat.le_add_right _ _)
  refine ⟨(leg R n : R⟦X⟧), Tests.oneAxis hp reg legBox legZero hr, ?_⟩
  intro k hk
  rw [Polynomial.coeff_coe, H, PowerSeries.coeff_mk]
  exact legFinite hp reg hh ha (quarter_spec ha (show Odd (p^b) from ho.pow)).2 le_rfl hk

end
end A181553.Finite

namespace A181553.Finite
open Finset Polynomial Projection AddMonoidAlgebra
noncomputable section
variable {R : Type*} [CommRing R] {h : R} {u w : R[X]}

def xDir (j : Bool) : ℤ := if j then 1 else 0
def yDir (j : Bool) : ℤ := if j then 0 else 1

def bracket (u w : R[X]) : LP R Bool :=
  sc (u*(1-w)) * plus yDir + sc (w*(1-u)) * plus (-yDir)

/-- pair xDir 2 2 equals (X+2+X⁻¹)². The parameter is the polynomial variable. -/
def pathL (h : R) (u w : R[X]) : LP R Bool :=
  sc (C (-(h^4))) * (pair xDir 2 2 * bracket u w) + 1

def G (h : R) (u w : R[X]) (n : ℕ) := ct (pathL h u w ^ n)

lemma xFactor :
    (pair xDir 2 2 : LP R Bool) = (mon xDir + 2 + mon (-xDir))^2 := by
  rw [pair, ← mul_pow, plus, plus, add_mul, mul_add, mon, mon, single_mul_single,
    add_neg_cancel, one_mul, ← one_def]
  ring

lemma boxAxes {F J : LP R Bool} (hf : off false F) (hj : off true J)
    (bf : Box 3 F) (bj : Box 3 J) : Box 3 (F*J) := by
  intro v hv i
  by_contra h
  apply hv
  rw [coeff_mul_apply_left, Finsupp.sum]
  apply sum_eq_zero
  intro z hz
  have hz' := Finsupp.mem_support_iff.mp hz
  by_cases hj' : J.coeff (-z+v) = 0
  · rw [hj', mul_zero]
  exfalso
  apply h
  cases i
  · simpa [hf z hz'] using bj _ hj' false
  · have ht := hj _ hj'
    simp only [Pi.add_apply, Pi.neg_apply, neg_add_eq_zero] at ht
    rw [← ht]
    exact bf _ hz' true

lemma pathBox (h : R) (u w : R[X]) : Box 3 (pathL h u w) := by
  have bx : Box 3 (pair xDir 2 2 : LP R Bool) :=
    boxPair (by intro j; cases j <;> decide) (by decide) (by decide)
  have aux (v : Bool → ℤ) (hv : v true = 0) (hv' : ∀ j, (v j).natAbs ≤ 1) (a : R[X]) :
      Box 3 (pair xDir 2 2 * (sc a * plus v)) := by
    rw [mul_left_comm]
    apply boxSc
    have he : (plus v : LP R Bool) = pair v 1 0 := by simp [pair]
    rw [he]
    exact boxAxes (off_pair (v := xDir) (j := false) rfl 2 2) (off_pair hv 1 0) bx
      (boxPair hv' (by decide) (by decide))
  unfold pathL bracket
  rw [mul_add (pair _ _ _)]
  apply boxSum (boxSc _ (boxSum (aux _ rfl (by intro j; cases j <;> decide) _)
    (aux _ rfl (by intro j; cases j <;> decide) _)))
  simpa [pair] using (boxPair (R := R) (v := xDir) (n := 0) (k := 0) (q := 3)
    (by intro j; cases j <;> decide) (by decide) (by decide))

lemma axesCT (k : ℕ) (u w : R[X]) :
    ct ((pair xDir 2 2 * bracket u w)^k) = ((2*k).centralBinom : R[X]) * B k u w := by
  have hp : (pair xDir 2 2 : LP R Bool)^k = pair xDir (2*k) (2*k) := by
    rw [pair, mul_pow, ← pow_mul, ← pow_mul]; rfl
  rw [mul_pow, hp, bracket, add_pow, Finset.mul_sum, ct_sum, B_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  let a := u*(1-w)
  let b := w*(1-u)
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (pair xDir (2*k) (2*k) : LP R Bool) *
      ((sc a * plus yDir)^i * (sc b * plus (-yDir))^(k-i) * (k.choose i : LP R Bool)) =
      sc (a^i * b^(k-i) * (k.choose i : R[X])) *
        (pair xDir (2*k) (2*k) * pair yDir i (k-i)) := by
    simp only [map_mul, map_pow, map_natCast, pair, mul_pow]
    ring
  rw [he, ct_sc, pair_extract (v := yDir) (j := false) rfl
      (off_pair (v := xDir) (j := false) rfl _ _),
    pair_ct (v := xDir) (j := true) rfl, Nat.add_sub_of_le hi', Nat.choose_symm hi',
    ← two_mul (2*k), ← Nat.centralBinom]
  dsimp [a,b]
  ring

def pathWeight (h : R) (n k : ℕ) : R :=
  (-1:R)^k * n.choose k * ((2*k).centralBinom:R) * (h^4)^k

theorem G_sum (h : R) (u w : R[X]) (n : ℕ) :
    G h u w n = ∑ k ∈ range (n+1), C (pathWeight h n k) * B k u w := by
  rw [G, pathL, add_pow, ct_sum]
  apply sum_congr rfl
  intro k _
  rw [one_pow, mul_one, mul_pow, mul_right_comm, ← map_pow,
    ← map_natCast (sc (R := R) (ι := Bool)), ← map_mul, ct_sc, axesCT, pathWeight]
  rw [show -(h^4) = (-1:R)*h^4 by ring]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one, mul_pow]
  ring

theorem G_coeff (h : R) (hu : X ∣ u) (hw : X ∣ w) (n j : ℕ) :
    (G h u w n).coeff j =
      ∑ k ∈ range (j+1), pathWeight h n k * (B k u w).coeff j := by
  rw [G_sum, finsetSum_coeff]
  simp only [coeff_C_mul]
  rcases le_total n j with hnj | hjn
  · apply sum_subset (range_mono (Nat.succ_le_succ hnj))
    intro k _ hk
    simp only [mem_range] at hk
    simp [pathWeight, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ hjn))
    intro k _ hk
    simp only [mem_range] at hk
    rw [X_pow_dvd_iff.mp (B_order hu hw k) j (by omega), mul_zero]

lemma G_zero (h : R) (hu : X ∣ u) (hw : X ∣ w) (n : ℕ) :
    (G h u w n).coeff 0 = 1 := by
  rw [G_coeff h hu hw]
  simp [pathWeight, B, trinomLeg_zero]

end
end A181553.Finite

namespace A181553.Finite
open Finset Polynomial Projection
open scoped PowerSeries
variable {R : Type*} [CommRing R] {h : R} {u w : R[X]} {p b e M j N : ℕ}

/-- The signed binomial at -1/2 after multiplication by k!. -/
lemma half_cleared (hh : 2*h = 1) (k : ℕ) :
    (k.factorial:R) * ((k.centralBinom:R) * (h^2)^k) =
      ∏ i ∈ range k, ((i:R)+h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
    push_cast at he
    rw [prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have ha : 2*(2*(k:R)+1)*h^2 = (k:R)+h := by
      linear_combination ((k:R)*(2*h+1)+h) * hh
    calc
      _ = ((k:R)+1)*(↑(k+1).centralBinom:R) * h^2 * (k.factorial * (h^2)^k) := by ring
      _ = _ := by rw [he, mul_right_comm _ (k.centralBinom:R), ha]; ring

lemma pathTerm (hp : p.Prime) (reg : IsLeftRegular (p:R)) (hh : 2*h = 1)
    (hn : p^b ∣ 2*N+1) (hb : e + padicValNat p M.factorial ≤ b) (hj : j ≤ M) :
    (p:R)^e ∣ pathWeight h N j - c h j := by
  have ha : (p:R)^e ∣ (-1:R)^j * N.choose j - (j.centralBinom:R) * (h^2)^j := by
    apply clear hp reg 1 hj (by simpa using hb)
    rw [pow_one, mul_sub, falling, half_cleared hh]
    apply prodDiff
    intro i
    have hd := Nat.cast_dvd_cast (α := R) hn
    push_cast at hd
    refine (dvd_mul_of_dvd_left hd (-h)).trans (dvd_of_eq ?_)
    linear_combination -(N:R) * hh
  refine (dvd_mul_of_dvd_left ha (((2*j).centralBinom:R)*(h^4)^j)).trans (dvd_of_eq ?_)
  rw [c, weight, Nat.cast_mul, pathWeight, show h^6 = h^2*h^4 by ring, mul_pow]
  ring

/-- At j ≤ M the row has no terms beyond j. Clear each k! separately. -/
theorem pathFinite (hp : p.Prime) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hh : 2*h = 1) (hu : X ∣ u) (hw : X ∣ w) (hn : p^b ∣ 2*N+1)
    (hb : e + padicValNat p M.factorial ≤ b) (hj : j ≤ M) :
    (p:R)^e ∣ (G h u w N).coeff j - PowerSeries.coeff j (HAt h u * HAt h w) := by
  rw [G_coeff h hu hw, formalProduct hh reg hu hw]
  apply sumDiff
  intro k hk
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (pathTerm hp (reg _ hp.ne_zero) hh hn hb
    ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hj)) _

lemma half_spec (ho : Odd p) (j : ℕ) : 2*(p^j/2)+1 = p^j := by
  have := Nat.odd_iff.mp (show Odd (p^j) from ho.pow)
  omega

lemma half_residue (ho : Odd p) (hn : p^e ∣ 2*N+1) {j : ℕ} (hj : j ≤ e) :
    N % p^j = p^j/2 := by
  have he := half_spec ho j
  have hd : p^j ∣ 2*(p^j/2)+1 := dvd_of_eq he.symm
  have hc := (Nat.coprime_two_left.mpr (show Odd (p^j) from ho.pow)).symm
  exact (sameResidue hc ((pow_dvd_pow p hj).trans hn) hd).trans (Nat.mod_eq_of_lt (by omega))

/-- The second comparison is valid along every polynomial path through zero. -/
theorem pathParallel (hp : p.Prime) (ho : Odd p)
    (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hh : 2*h = 1) (hu : X ∣ u) (hw : X ∣ w) (hn : p^e ∣ 2*N+1) :
    Parallel p e (G h u w N : R⟦X⟧) (HAt h u * HAt h w) := by
  apply fromJets
  intro M
  let b := e + padicValNat p M.factorial
  have hd : p^b ∣ 2*(p^b/2)+1 := dvd_of_eq (half_spec ho b).symm
  have hr : (p^b/2) % p^e = N % p^e :=
    (half_residue ho hd (Nat.le_add_right _ _)).trans (half_residue ho hn le_rfl).symm
  refine ⟨(G h u w (p^b/2) : R⟦X⟧), Tests.twoAxes hp (reg _ hp.ne_zero)
    (pathBox h u w) (G_zero h hu hw) ?_ hr, ?_⟩
  · intro j hj _
    rw [half_residue ho hn hj, half_spec ho]
  · intro k hk
    rw [Polynomial.coeff_coe]
    exact pathFinite hp reg hh hu hw hd le_rfl hk

end A181553.Finite

/-! Polynomial witnesses on both quadratic coordinates. -/
namespace A181553.Finite
open Polynomial Projection
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] {p i e : ℕ} {h : R}

def curve (a d : R) : R[X] := X * (C a + C (d-a) * (X-1))

lemma origin (a d : R) : X ∣ curve a d := dvd_mul_right _ _

lemma curve_end (a d : R) :
    (curve a d).eval 1 = a ∧ (derivative (curve a d)).eval 1 = d := by
  simp [curve, derivative_mul]

lemma curve_deg (a d : R) : (curve a d).natDegree ≤ 2 := by
  have ht : (X-1 : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
  apply natDegree_mul_le.trans
  rw [show 2 = 1+1 by rfl]
  refine Nat.add_le_add natDegree_X_le ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
  exact natDegree_mul_le.trans (by simpa using ht)

lemma par_mul {A F B G : R⟦X⟧} (ha : Parallel p i A F) (hb : Parallel p i B G) :
    Parallel p i (A*B) (F*G) := by
  rw [Parallel, show wr (A*B) (F*G) = wr A F * (B*G) + wr B G * (A*F) by
    unfold wr; simp only [Derivation.leibniz, smul_eq_mul]; ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

lemma par_subst {A : R[X]} {Y : R⟦X⟧} (ha : Parallel p i (A : R⟦X⟧) Y)
    {u : R[X]} (hu : X ∣ u) :
    Parallel p i (A.comp u : R⟦X⟧) (PowerSeries.subst (u : R⟦X⟧) Y) := by
  have hs := canSubst hu
  let f : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom hs
  have hm := map_dvd f ha
  rw [map_pow, map_natCast] at hm
  rw [Parallel, ← subst_poly hu]
  refine (dvd_mul_of_dvd_left hm (PowerSeries.derivative R u)).trans (dvd_of_eq ?_)
  unfold f
  rw [PowerSeries.coe_substAlgHom]
  unfold wr
  rw [PowerSeries.subst_sub hs, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
    PowerSeries.derivative_subst hs, PowerSeries.derivative_subst hs]
  ring

def witness (u w : R[X]) (p i : ℕ) := (P R p i).comp u * (P R p i).comp w

lemma witnessFamily (hp : p.Prime) (ho : Odd p) (reg : IsLeftRegular (p:R))
    (hh : 2*h = 1) (a d b f : R) (e : ℕ) :
    Witnesses p e (HAt h (curve a d) * HAt h (curve b f))
      (witness (curve a d) (curve b f) p) := by
  intro i _
  have hP := legParallel hp ho reg hh i
  have hd (x y : R) : ((P R p i).comp (curve x y)).natDegree ≤ p^i/4*2 :=
    natDegree_comp_le.trans (Nat.mul_le_mul (legDegree (R := R) (p^i/4)) (curve_deg x y))
  unfold witness HAt
  refine ⟨?_, ?_, ?_⟩
  · have hz : (P R p i).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero]; exact legZero (p^i/4)
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_comp, eval_comp]
    simp [curve, hz]
  · apply natDegree_mul_le.trans_lt
    apply (Nat.add_le_add (hd a d) (hd b f)).trans_lt
    have := Nat.odd_iff.mp (show Odd (p^i) from ho.pow)
    omega
  · rw [Polynomial.coe_mul]
    exact par_mul (par_subst hP (origin a d)) (par_subst hP (origin b f))

lemma product_unit (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    {u w : R[X]} (hu : X ∣ u) (hw : X ∣ w) :
    IsUnit (PowerSeries.constantCoeff (HAt h u * HAt h w)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalProduct hh reg hu hw]
  simp [B, trinomLeg_zero]

end
end A181553.Finite

/-! Concrete local integers and the free quadratic path of manuscript 02. -/
namespace A181553.Finite
open Polynomial Projection
open scoped PowerSeries
noncomputable section

abbrev Quad (R : Type*) [CommRing R] := QuadraticAlgebra R 6 0

def root6 (R : Type*) [CommRing R] : Quad R := QuadraticAlgebra.omega

lemma root6_sq (R : Type*) [CommRing R] : root6 R ^ 2 = 6 := by
  rw [sq, root6, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp [map_ofNat]

lemma quadRegular {R : Type*} [CommRing R] {n : ℕ} (hn : IsLeftRegular (n:R)) :
    IsLeftRegular (n : Quad R) := by
  intro x y he
  change (n : Quad R)*x = (n : Quad R)*y at he
  apply QuadraticAlgebra.ext <;> apply hn
  · simpa [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      using congrArg QuadraticAlgebra.re he
  · simpa [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      using congrArg QuadraticAlgebra.im he

variable (p : ℕ) [hp : Fact p.Prime]

local instance spanPrime : (Ideal.span {(p:ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp.out)

abbrev LocalBase := Localization.AtPrime (Ideal.span {(p:ℤ)})
abbrev LocalQuad := Quad (LocalBase p)

theorem baseReg (n : ℕ) (hn : n ≠ 0) : IsLeftRegular (n : LocalBase p) := by
  have hi := IsLocalization.injective (LocalBase p)
    (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p:ℤ)}))
  apply IsRegular.left
  apply IsRegular.of_ne_zero
  rw [← map_natCast (algebraMap ℤ (LocalBase p)), ← map_zero (algebraMap ℤ (LocalBase p))]
  exact fun h ↦ hn (Int.natCast_eq_zero.mp (hi h))

theorem quadReg (n : ℕ) (hn : n ≠ 0) : IsLeftRegular (n : LocalQuad p) :=
  quadRegular (baseReg p n hn)

lemma baseUnit {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : IsUnit (q : LocalBase p) := by
  rw [← map_natCast (algebraMap ℤ (LocalBase p)),
    IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p:ℤ)}),
    Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.natCast_dvd_natCast,
    Nat.prime_dvd_prime_iff_eq hp.out hq]
  exact hne

lemma quadUnit {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : IsUnit (q : LocalQuad p) := by
  simpa only [map_natCast] using
    (baseUnit p hq hne).map (algebraMap (LocalBase p) (LocalQuad p))

def half : LocalQuad p := Ring.inverse 2
def seventh : LocalQuad p := Ring.inverse 7
def alpha : LocalQuad p := half p - 10 * root6 (LocalBase p) * seventh p ^ 2
def u := curve (alpha p) 1
def w := curve (half p) 2401

lemma half_eq (h2 : p ≠ 2) : 2 * half p = 1 :=
  Ring.mul_inverse_cancel _ (by simpa using quadUnit p Nat.prime_two h2)

lemma seventh_eq (h7 : p ≠ 7) : 7 * seventh p = 1 :=
  Ring.mul_inverse_cancel _ (by simpa using quadUnit p (by decide : Nat.Prime 7) h7)

lemma alpha_eq (h7 : p ≠ 7) :
    49 * (half p - alpha p) = 10 * root6 (LocalBase p) := by
  unfold alpha
  linear_combination (10 * root6 (LocalBase p) * (7 * seventh p + 1)) * seventh_eq p h7

/-- Legendre comparison over the base, including the prime 3. -/
theorem legendre_local (h2 : p ≠ 2) (i : ℕ) :
    Parallel p i (P (LocalBase p) p i : (LocalBase p)⟦X⟧) (H (Ring.inverse 2)) :=
  legParallel hp.out (hp.out.odd_of_ne_two h2) (baseReg p p hp.out.ne_zero)
    (Ring.mul_inverse_cancel _ (by simpa using baseUnit p Nat.prime_two h2)) i

/-- Path comparison at all indices. The algebraic comparison needs only 2 invertible.
For the intended alpha, seventh_eq and alpha_eq provide its interpretation when p ≠ 7. -/
theorem quadratic (h2 : p ≠ 2) {N e : ℕ} (hn : p^e ∣ 2*N+1) :
    Parallel p e (G (half p) (u p) (w p) N : (LocalQuad p)⟦X⟧)
      (HAt (half p) (u p) * HAt (half p) (w p)) :=
  pathParallel hp.out (hp.out.odd_of_ne_two h2) (quadReg p) (half_eq p h2)
    (origin _ _) (origin _ _) hn

theorem quadraticWitnesses (h2 : p ≠ 2) (e : ℕ) :
    Witnesses p e (HAt (half p) (u p) * HAt (half p) (w p)) (witness (u p) (w p) p) :=
  witnessFamily hp.out (hp.out.odd_of_ne_two h2) (quadReg p p hp.out.ne_zero)
    (half_eq p h2) _ _ _ _ e

/-- Both outputs of (5) instantiated before any specialization. -/
theorem quadraticBlocks (h2 : p ≠ 2) {N e : ℕ} (hn : p^e ∣ 2*N+1) :
    let A := G (half p) (u p) (w p) N
    let W := witness (u p) (w p) p
    ∃ D, (p : (LocalQuad p)[X])^e ∣ A - block p e W D ∧
      (p : (LocalQuad p)[X])^e ∣ derivative A - block p e (fun i ↦ derivative (W i)) D :=
  decomposition hp.out (quadReg p p hp.out.ne_zero)
    (product_unit (half_eq p h2) (quadReg p) (origin _ _) (origin _ _))
    (quadraticWitnesses p h2 e) (quadratic p h2 hn)

end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open PowerSeries Projection
variable {R : Type*} [CommRing R] {h : R}

def flux (f : R⟦X⟧) := X * ((derivative R) f - X * (derivative R) f)

lemma flux_eq (hh : 2*h = 1) : (derivative R) (flux (H h)) = C (3*h^4) * H h := by
  ext n
  rw [coeff_derivative, flux, coeff_succ_X_mul, map_sub, coeff_derivative, coeff_C_mul]
  have t : coeff n (X * (derivative R) (H h)) = c h n * n := by
    cases n with
    | zero => simp
    | succ n => simp [coeff_succ_X_mul, coeff_derivative, H]
  rw [t]
  simp only [H, coeff_mk]
  linear_combination c_step hh n

lemma zeroODE (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    {F a : R⟦X⟧} (init : constantCoeff F = 0) (ode : (derivative R) F = a * F) : F = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [coeff_zero_eq_constantCoeff]
    | succ n =>
      apply reg (n+1) (by omega)
      dsimp only
      rw [mul_zero, Nat.cast_add, Nat.cast_one, mul_comm, ← coeff_derivative, ode, coeff_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      rw [ih ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega), mul_zero]

def pull (h : R) (b : R⟦X⟧) := subst b (H h)

lemma pull_zero {b : R⟦X⟧} (hb : constantCoeff b = 0) (h : R) :
    constantCoeff (pull h b) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero (a := b) hb
  have h0 : constantCoeff (H h - 1) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [H]
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  have he := congrArg (subst b) hu
  rw [subst_sub hs, show subst b (1 : R⟦X⟧) = 1 by simpa only [map_one] using (subst_C (a := b) (1:R)), subst_mul hs, subst_X hs] at he
  exact sub_eq_zero.mp (by simpa [hb, pull] using congrArg constantCoeff he)

def T (D l F : R⟦X⟧) := D * ((derivative R) F - l*F)

lemma systemODE (hh : 2*h = 1) {D Q l b d : R⟦X⟧} {r : ℕ}
    (hb : constantCoeff b = 0) (hd : (derivative R) d = 2*d*l)
    (hc : D * (derivative R) b = r*d*b*(1-b))
    (hq : (derivative R) (D*l) - D*l^2 - C (3*h^4)*(r:R⟦X⟧)*d*(derivative R) b = Q) :
    (derivative R) (T D l (pull h b)) = l * T D l (pull h b) - Q * pull h b := by
  have hs := HasSubst.of_constantCoeff_zero (a := b) hb
  have ht : D * (derivative R) (pull h b) = r*d*subst b (flux (H h)) := by
    rw [pull, derivative_subst hs, flux, subst_mul hs, subst_X hs, subst_sub hs,
      subst_mul hs, subst_X hs]
    linear_combination subst b ((derivative R) (H h)) * hc
  have hj : (derivative R) (subst b (flux (H h))) = C (3*h^4)*pull h b*(derivative R) b := by
    rw [derivative_subst hs, flux_eq hh, subst_mul hs, subst_C]; rfl
  have ht' : T D l (pull h b) = r*d*subst b (flux (H h)) - D*l*pull h b := by
    unfold T
    linear_combination ht
  rw [ht', Derivation.map_sub, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz, hd, hj]
  simp only [smul_eq_mul, Derivation.map_natCast]
  linear_combination -l * ht - pull h b * hq

lemma determinant (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    {D Q l k F G : R⟦X⟧} (hD : constantCoeff D = 0) (rd : IsLeftRegular D)
    (hf : (derivative R) (T D l F) = l * T D l F - Q*F) (hg : (derivative R) (T D k G) = k * T D k G - Q*G) :
    wr F G = (l-k)*F*G := by
  have he : T D l F * G - T D k G * F = 0 := by
    apply zeroODE reg (a := l+k)
    · simp [T, hD]
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hf, hg]
    simp only [smul_eq_mul, T]
    ring
  apply rd
  dsimp only
  unfold T at he
  unfold wr
  linear_combination he
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open PowerSeries Projection
variable {R : Type*} [CommRing R] {h : R}

/-- false is v and true is z. -/
def den (z : Bool) (x : R) := if z then 1+18*x+54*x^2 else 1+6*x+6*x^2
def top (z : Bool) (x : R) := if z then 4*x*(2+9*x)^3 else 4*x^3*(2+9*x)
def lin (z : Bool) (x : R) := if z then 9+54*x else 3+6*x
def num (z : Bool) (x : R) := if z then 8*(2+9*x)^2 else 24*x^2*(1+4*x)^2
def arg (z : Bool) (x : R) := top z x * (Ring.inverse (den z x))^2
def logD (z : Bool) (x : R) := lin z x * Ring.inverse (den z x)
def slope (z : Bool) (x : R) := num z x * Ring.inverse (den z x)^3
def lead (x : R) := x*((1+4*x)*(2+9*x))
def rate (z : Bool) : ℕ := if z then 2 else 6

lemma clearArg {z : Bool} {x : R} (hd : IsUnit (den z x)) :
    den z x ^ 2 * arg z x = top z x := by
  unfold arg
  rw [mul_left_comm, ← mul_pow, Ring.mul_inverse_cancel _ hd, one_pow, mul_one]

lemma clearLog {z : Bool} {x : R} (hd : IsUnit (den z x)) :
    den z x * logD z x = lin z x := by
  rw [logD, mul_left_comm, Ring.mul_inverse_cancel _ hd, mul_one]

lemma clearSlope {z : Bool} {x : R} (hd : IsUnit (den z x)) :
    den z x ^ 3 * slope z x = num z x := by
  unfold slope
  rw [mul_left_comm, ← mul_pow, Ring.mul_inverse_cancel _ hd, one_pow, mul_one]

variable {x : R⟦X⟧} {z : Bool}

@[local simp] lemma derivNumeral (n : ℕ) [n.AtLeastTwo] :
    (derivative R) (ofNat(n) : R⟦X⟧) = 0 := Derivation.map_natCast _ n

lemma denDiff (hx : (derivative R) x = 1) (z : Bool) : (derivative R) (den z x) = 2 * lin z x := by
  cases z <;> simp [den, lin, Derivation.leibniz, pow_two, hx, smul_eq_mul] <;> ring

lemma argDiff (hx : (derivative R) x = 1) (hd : IsUnit (den z x)) :
    (derivative R) (arg z x) = slope z x := by
  have he := congrArg ((derivative R)) (clearArg hd)
  rw [pow_two, Derivation.leibniz, Derivation.leibniz, denDiff hx] at he
  simp only [smul_eq_mul] at he
  have hn : den z x * (derivative R) (top z x) - 4 * lin z x * top z x = num z x := by
    cases z <;> simp [top, den, lin, num, Derivation.leibniz, Derivation.leibniz_pow,
      hx, smul_eq_mul, nsmul_eq_mul] <;> ring
  apply (hd.pow 3).mul_right_inj.mp
  rw [clearSlope hd]
  linear_combination den z x * he + hn - 4 * lin z x * clearArg hd

lemma cubicODE (hh : 2*h = 1) (z : Bool) :
    let F := pull h (arg z X)
    (derivative R) (T (lead X) (logD z X) F) =
      logD z X * T (lead X) (logD z X) F - (6+36*X)*F := by
  have hd : IsUnit (den z (X:R⟦X⟧)) := by
    apply isUnit_iff_constantCoeff.mpr
    cases z <;> simp [den]
  have ha := clearArg hd
  have hl := clearLog hd
  have hc := clearSlope hd
  have hx : (derivative R) (X:R⟦X⟧) = 1 := derivative_X
  apply systemODE hh (r := rate z) (d := den z X)
  · cases z <;> simp [arg, top]
  · rw [denDiff hx, mul_assoc, hl]
  · rw [argDiff hx hd]
    apply (hd.pow 3).mul_right_inj.mp
    calc
      _ = lead X * (den z X ^ 3 * slope z X : R⟦X⟧) := by ring
      _ = (rate z:R⟦X⟧) * top z X * (den z X ^ 2 - top z X) := by
        rw [hc]; cases z <;> norm_num [lead, rate, den, top, num] <;> ring
      _ = _ := by rw [← ha]; ring
  · rw [argDiff hx hd]
    have he := congrArg ((derivative R)) (show den z X * (lead X * logD z X) =
        lead X * lin z (X:R⟦X⟧) by rw [mul_left_comm, hl])
    rw [Derivation.leibniz, denDiff hx] at he
    simp only [smul_eq_mul] at he
    have hk : 16 * (C (3*h^4) : R⟦X⟧) = 3 := by
      have h4 : 16*h^4 = 1 := by rw [show 16*h^4 = (2*h)^4 by ring, hh, one_pow]
      simpa only [map_mul, map_ofNat] using congrArg (C (R := R)) (show 16*(3*h^4) = 3 by linear_combination 3*h4)
    have cert : 16 * (den z X * (derivative R) (lead X * lin z X) - 3 * lead X * lin z X ^ 2)
        - 3 * (rate z:R⟦X⟧) * num z X = 16 * den z X ^ 2 * (6 + 36*(X:R⟦X⟧)) := by
      cases z <;> norm_num [lead, den, rate, lin, num, Derivation.leibniz,
        smul_eq_mul, derivative_X] <;> ring
    have u16 : IsUnit (16 : R⟦X⟧) := by
      have hu : IsUnit (2 : R) := IsUnit.of_mul_eq_one _ hh
      rw [show (16:R⟦X⟧) = 2^4 by norm_num]
      exact (isUnit_iff_constantCoeff.mpr (by simpa [map_ofNat] using hu)).pow 4
    apply (u16.mul (hd.pow 2)).mul_right_inj.mp
    linear_combination 16 * den z X * he + cert -
      16 * lead X * (den z X * logD z X + 3 * lin z X) * hl -
      (rate z:R⟦X⟧) * num z X * hk - 16 * C (3*h^4) * (rate z:R⟦X⟧) * hc

end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open PowerSeries Projection
variable {R : Type*} [CommRing R] {h : R}

lemma arg_zero (z : Bool) : constantCoeff (arg z (X:R⟦X⟧)) = 0 := by
  cases z <;> simp [arg, top]

lemma den_unit (z : Bool) : IsUnit (den z (X:R⟦X⟧)) := by
  apply isUnit_iff_constantCoeff.mpr
  cases z <;> simp [den]

def F (h : R) (z : Bool) := pull h (arg z X)

lemma F_zero (h : R) (z : Bool) : constantCoeff (F h z) = 1 :=
  pull_zero (arg_zero z) _

lemma F_unit (h : R) (z : Bool) : IsUnit (F h z) :=
  isUnit_iff_constantCoeff.mpr (by rw [F_zero]; exact isUnit_one)

theorem cubicWr (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R)) :
    wr (F h true) (F h false) =
      (logD true X - logD false X) * F h true * F h false := by
  apply determinant reg _ _ (cubicODE hh true) (cubicODE hh false)
  · simp [lead]
  · apply IsLeftRegular.mul X_mul_injective
    refine (IsUnit.isRegular ?_).1
    apply isUnit_iff_constantCoeff.mpr
    simpa [map_ofNat] using (IsUnit.of_mul_eq_one _ hh : IsUnit (2:R))

/-- The normalized multiplier, constructed without a square root recursion. -/
theorem cubic (hh : 2*h = 1) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R)) :
    ∃ M : R⟦X⟧, constantCoeff M = 1 ∧ F h true = M * F h false ∧
      (derivative R) M = (logD true X - logD false X)*M ∧ den false X * M^2 = den true X := by
  let M := F h true * Ring.inverse (F h false)
  have he : F h true = M * F h false := by
    rw [show M = _ from rfl, mul_assoc, mul_comm (Ring.inverse _),
      Ring.mul_inverse_cancel _ (F_unit _ _), mul_one]
  have h0 := congrArg constantCoeff he
  rw [map_mul, F_zero, F_zero, mul_one] at h0
  have hm : (derivative R) M = (logD true X - logD false X)*M := by
    have hw := cubicWr hh reg
    rw [he, wr, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hw
    apply ((F_unit h false).pow 2).mul_left_inj.mp
    linear_combination hw
  refine ⟨M, h0.symm, he, hm, sub_eq_zero.mp (zeroODE reg (a := 2*logD true X) ?_ ?_)⟩
  · simp [den, h0.symm]
  rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    denDiff derivative_X, denDiff derivative_X, hm]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination -2*M^2 * clearLog (den_unit (R := R) false) + 2 * clearLog (den_unit (R := R) true)
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open Polynomial Finset Projection
open scoped PowerSeries
variable {R : Type*} [CommRing R] {p i : ℕ} {z : Bool}

def liftP (R : Type*) [CommRing R] (p : ℕ) (z : Bool) (i : ℕ) : R[X] :=
  ∑ k ∈ range ((P R p i).natDegree+1),
    C ((P R p i).coeff k) * top z X ^ k * den z X ^ (p^i/2-2*k)

lemma liftDegree (ho : Odd p) (z : Bool) (i : ℕ) :
    (liftP R p z i).natDegree < p^i := by
  have ht : (top z (X:R[X])).natDegree ≤ 4 := by
    cases z <;> simp only [top, Bool.false_eq_true, ↓reduceIte] <;> compute_degree!
  have hd : (den z (X:R[X])).natDegree ≤ 2 := by
    cases z <;> simp only [den, Bool.false_eq_true, ↓reduceIte] <;> compute_degree!
  apply lt_of_le_of_lt _ (show 2*(p^i/2) < p^i by have := half_spec ho i; omega)
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have h := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (legDegree (R := R) (p^i/4))
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_C _))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left k ht))))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))).trans ?_)
  omega

lemma evalLift {S : Type*} [CommRing S] [Algebra R S] {x : S}
    (hd : IsUnit (den z x)) (p i : ℕ) :
    aeval x (liftP R p z i) = den z x ^ (p^i/2) * aeval (arg z x) (P R p i) := by
  unfold liftP
  rw [map_sum, aeval_eq_sum_range (arg z x), Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have h := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (legDegree (R := R) (p^i/4))
  have hm : aeval x (top z (X:R[X])) = top z x ∧ aeval x (den z (X:R[X])) = den z x := by
    cases z <;> simp [den, top, map_ofNat]
  rw [map_mul, map_mul, aeval_C, map_pow, hm.1, map_pow, hm.2, Algebra.smul_def,
    ← clearArg hd, mul_pow, ← pow_mul]
  have he : den z x ^ (2*k) * den z x ^ (p^i/2 - 2*k) = den z x ^ (p^i/2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  linear_combination (algebraMap R S ((P R p i).coeff k)) * arg z x ^ k * he

lemma atSelf (x : R) (f : R[X]) : aeval x f = f.eval x := by
  rw [aeval_def]; rfl

lemma liftZero (p i : ℕ) (z : Bool) : (liftP R p z i).coeff 0 = 1 := by
  have hd : den z (0:R) = 1 := by cases z <;> simp [den]
  have ha : arg z (0:R) = 0 := by cases z <;> simp [arg, top]
  rw [coeff_zero_eq_eval_zero, ← atSelf, evalLift (by rw [hd]; exact isUnit_one),
    ha, hd, one_pow, one_mul, atSelf, ← coeff_zero_eq_eval_zero]
  exact legZero _

lemma seriesEval (f : R[X]) : aeval (PowerSeries.X : R⟦X⟧) f = (f:R⟦X⟧) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, Polynomial.coe_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    rfl

lemma constEval (x : R⟦X⟧) (f : R[X]) : PowerSeries.constantCoeff (aeval x f) = f.eval (PowerSeries.constantCoeff x) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      map_mul, map_pow, eval_mul, eval_C, eval_pow, eval_X]
    rfl

lemma diffEval (x : R⟦X⟧) (f : R[X]) : (PowerSeries.derivative R) (aeval x f) = (PowerSeries.derivative R) x * aeval x (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, derivative_X_pow]
    simp only [map_mul, map_pow, aeval_X, aeval_C, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    rw [show (PowerSeries.derivative R) (algebraMap R R⟦X⟧ a) = 0 from PowerSeries.derivative_C]
    ring

lemma diffLift {x : R⟦X⟧} (hx : (PowerSeries.derivative R) x = 1) (hd : IsUnit (den z x)) (p i : ℕ) :
    aeval x (derivative (liftP R p z i)) =
    den z x ^ (p^i/2) * (slope z x * aeval (arg z x) (derivative (P R p i)) +
      2*(↑(p^i/2 : ℕ):R⟦X⟧) * logD z x * aeval (arg z x) (P R p i)) := by
  have he := congrArg ((PowerSeries.derivative R)) (evalLift (R := R) hd p i)
  rw [diffEval, hx, one_mul, Derivation.leibniz, diffEval, argDiff hx hd] at he
  have hf (m : ℕ) : (PowerSeries.derivative R) (den z x ^ m) = 2*(m:R⟦X⟧)*logD z x*den z x ^ m := by
    cases m with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow, denDiff hx, ← clearLog hd, Nat.succ_sub_one,
        smul_eq_mul, nsmul_eq_mul, pow_succ]
      ring
  rw [hf, smul_eq_mul, smul_eq_mul] at he
  rw [he]; ring
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open PowerSeries Projection
variable {R : Type*} [CommRing R] {h : R} {p e i : ℕ}

lemma lifted (ho : Odd p) {z : Bool} {x : R⟦X⟧} (hx : (derivative R) x = 1) (hd : IsUnit (den z x))
    (i : ℕ) :
    let A := liftP R p z i
    (p:R⟦X⟧)^i ∣ Polynomial.aeval x (Polynomial.derivative A) +
      logD z x * Polynomial.aeval x A -
      den z x ^ (p^i/2) * slope z x * Polynomial.aeval (arg z x) (Polynomial.derivative (P R p i)) := by
  dsimp only
  rw [diffLift hx hd, evalLift hd]
  refine ⟨den z x ^ (p^i/2) * logD z x * Polynomial.aeval (arg z x) (P R p i), ?_⟩
  have he := congrArg (Nat.cast : ℕ → R⟦X⟧) (half_spec ho i)
  push_cast at he
  linear_combination den z x ^ (p^i/2) * logD z x * Polynomial.aeval (arg z x) (P R p i) * he

def horizont (l A Y : R⟦X⟧) := wr A Y + l * A * Y

lemma liftHoriz (hp : p.Prime) (ho : Odd p) (reg : IsLeftRegular (p:R))
    (hh : 2*h = 1) (z : Bool) (i : ℕ) :
    (p:R⟦X⟧)^i ∣ horizont (logD z X) (liftP R p z i) (F h z) := by
  have hd := den_unit (R := R) z
  have hs := HasSubst.of_constantCoeff_zero (a := arg z X) (arg_zero (R := R) z)
  have he := lifted ho derivative_X hd i
  dsimp only at he
  rw [seriesEval, seriesEval, ← derivative_coe] at he
  let f : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom hs
  have hw := map_dvd f (legParallel hp ho reg hh i)
  rw [map_pow, map_natCast] at hw
  unfold f at hw
  rw [coe_substAlgHom, wr, subst_sub hs, subst_mul hs, subst_mul hs,
    derivative_coe, subst_coe hs, subst_coe hs] at hw
  refine (dvd_add (dvd_mul_of_dvd_left he (F h z))
    (dvd_mul_of_dvd_right hw (den z X ^ (p^i/2) * slope z X))).trans (dvd_of_eq ?_)
  unfold horizont wr F pull
  rw [derivative_subst hs, argDiff derivative_X hd, ← seriesEval (liftP R p z i),
    evalLift hd]
  ring

lemma liftCommon (hp : p.Prime) (ho : Odd p) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hh : 2*h = 1) (z : Bool) (i : ℕ) :
    (p:R⟦X⟧)^i ∣ horizont (logD false X) (liftP R p z i) (F h false) := by
  have ha := liftHoriz hp ho (reg p hp.ne_zero) hh z i
  cases z with
  | false => exact ha
  | true =>
    apply (F_unit h true).dvd_mul_right.mp
    refine (dvd_mul_of_dvd_left ha (F h false)).trans (dvd_of_eq ?_)
    have hw := cubicWr hh reg
    unfold horizont wr
    unfold wr at hw
    linear_combination -(liftP R p true i : R⟦X⟧) * hw

theorem liftParallel (hp : p.Prime) (ho : Odd p) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hh : 2*h = 1) (z : Bool) (hi : i ≤ e) :
    Parallel p i (liftP R p z i : R⟦X⟧) (liftP R p false e) := by
  have ha := liftCommon hp ho reg hh z i
  have hb := (pow_dvd_pow (p:R⟦X⟧) hi).trans (liftCommon hp ho reg hh false e)
  apply (F_unit h false).dvd_mul_right.mp
  refine (dvd_sub (dvd_mul_of_dvd_left ha (liftP R p false e : R⟦X⟧))
    (dvd_mul_of_dvd_left hb (liftP R p z i : R⟦X⟧))).trans (dvd_of_eq ?_)
  unfold horizont wr
  ring

theorem cubicBlocks (hp : p.Prime) (ho : Odd p) (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R))
    (hh : 2*h = 1) (e : ℕ) :
    ∃ B, (p : Polynomial R)^e ∣ liftP R p true e - block p e (liftP R p false) B ∧
      (p : Polynomial R)^e ∣ Polynomial.derivative (liftP R p true e) -
        block p e (fun i ↦ Polynomial.derivative (liftP R p false i)) B := by
  apply decomposition hp (reg p hp.ne_zero) _ _ (liftParallel hp ho reg hh true le_rfl)
  · rw [Polynomial.constantCoeff_coe, liftZero]; exact isUnit_one
  · exact fun i hi => ⟨liftZero _ _ _, liftDegree ho _ _,
      liftParallel hp ho reg hh false (Finset.mem_Icc.mp hi).2⟩
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open Polynomial Finset Projection AddMonoidAlgebra
variable {R : Type*} [CommRing R] {h : R}

lemma legTrinom (n : ℕ) :
    leg R n = trinomLeg n (1-2*X) ((1-X)*(-X)) := by
  have hf : legL R = sc (1-X) * plus 1 + sc (-X) * plus (-1) := by
    have he : (plus 1 * plus (-1) : LP R Unit) = plus 1 + plus (-1) := by
      simp only [plus, mon, add_mul, mul_add, single_mul_single, add_neg_cancel,
        one_mul, mul_one, ← one_def]
      ring
    rw [legL, mul_sub, mul_one, mul_left_comm, he, map_sub, map_one, map_neg]
    ring
  rw [leg, hf, add_pow, ct_sum, show (1-2*X : R[X]) = (1-X)+(-X) by ring,
    trinomLeg_add_mul]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show (sc (1-X) * plus 1 : LP R Unit)^k * (sc (-X) * plus (-1))^(n-k) *
        (n.choose k : LP R Unit) =
      sc ((1-X)^k * (-X)^(n-k) * (n.choose k : R[X])) * pair 1 k (n-k) by
        simp only [map_mul, map_pow, map_natCast, pair, mul_pow]; ring,
    ct_sc, pair_ct (j := ()) (by rfl), Nat.add_sub_of_le hkn, Nat.choose_symm hkn]
  ring

def midE (h : R) (k : ℕ) := (k.centralBinom : R) * ((1-h)*(-h))^k

theorem midpoint (hh : 2*h = 1) (n : ℕ) :
    let k := n/2
    if n = 2*k then (leg R n).eval h = midE h k ∧ (derivative (leg R n)).eval h = 0
    else (leg R n).eval h = 0 ∧ (derivative (leg R n)).eval h = -2*(n:R)*midE h k := by
  let U : R[X] := 1-2*X
  let W : R[X] := (1-X)*(-X)
  have hU : U.eval h = 0 := by simp [U, hh]
  have hD : (derivative U).eval h = -2 := by simp [U, derivative_mul]
  have hW : (derivative W).eval h = 0 := by
    simp [W, derivative_mul]; linear_combination hh
  let g (j : ℕ) := (n.choose (2*j) * (2*j).choose j : R[X]) * W^j * U^(n-2*j)
  have rem : U^2 ∣ ∑ j ∈ range (n/2), g j := by
    apply dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := mem_range.mp hj; omega)) _
  obtain ⟨q,hq⟩ := rem
  have he : leg R n = U^2*q + g (n/2) := by
    rw [legTrinom, trinomLeg, sum_range_succ, ← hq]
  have hw (j : ℕ) : (derivative (W^j)).eval h = 0 := by
    cases j <;> simp [derivative_pow, hW]
  rw [he, eval_add, map_add, eval_add]
  have hd : (derivative (U^2*q)).eval h = 0 := by
    simp [derivative_mul, derivative_pow, hU]
  rw [hd, eval_mul, eval_pow, hU, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, zero_add]
  dsimp only
  split
  · rename_i hn
    simp [g, ← hn, hw, derivative_mul, midE, Nat.centralBinom]
    simp [W]
  · rename_i hn
    have hc : n.choose (2*(n/2)) = n := by
      rw [← Nat.choose_symm (by omega : 2*(n/2) ≤ n), show n-2*(n/2)=1 by omega, Nat.choose_one_right]
    simp [g, show n-2*(n/2)=1 by omega, hc, derivative_mul, hU, hD, midE,
      Nat.centralBinom, W]; ring
end
end A181553.Finite
namespace A181553.Finite
open Finset
variable {p e i : ℕ}

/-- A common Kummer lower bound for the midpoint and the exceptional prime. -/
lemma carries (hp : p.Prime) {k : ℕ} (s : Finset ℕ)
    (hs : ∀ j ∈ s, 0 < j ∧ p^j ≤ k%p^j+k%p^j) :
    p^s.card ∣ k.centralBinom := by
  let b := Nat.log p (2*k) + s.sup id + 1
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero k)).2
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega : k ≤ 2*k)
    (by unfold b; omega : Nat.log p (2*k) < b), show 2*k-k=k by omega]
  apply card_le_card
  intro j hj
  obtain ⟨hj0,hd⟩ := hs j hj
  have hj' : j ≤ s.sup id := le_sup (f := id) hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj0, by unfold b; omega⟩, hd⟩

lemma oddSquare (ho : Odd p) : p^2 % 8 = 1 := by
  rw [pow_two, Nat.mul_mod]
  have := Nat.odd_iff.mp ho
  have hh : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  rcases hh with h|h|h|h <;> rw [h]

lemma oddResidue (ho : Odd p) (i : ℕ) : p^(2*i+1) % 8 = p%8 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, oddSquare ho, one_pow, show 1%8=1 by decide,
    one_mul, Nat.mod_mod]

lemma smallResidue (ho : Odd p) (hs : p%8 < 4) (i : ℕ) : p^i%8 < 4 := by
  rcases Nat.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul, pow_mul, Nat.pow_mod, oddSquare ho, one_pow]; decide
  · rwa [oddResidue ho]

lemma midpointCarry (hp : p.Prime) (ho : Odd p) (hs : 4 ≤ p%8) (e : ℕ) :
    p^(e/2) ∣ (p^e/8).centralBinom := by
  let f (i : ℕ) := e-(2*i+1)
  have hin : Set.InjOn f (range (e/2)) := by
    intro i hi j hj he
    simp only [SetLike.mem_coe, mem_range] at hi hj
    unfold f at he; omega
  have heq : ((range (e/2)).image f).card = e/2 := by rw [card_image_of_injOn hin, card_range]
  refine heq ▸ carries (k := p^e/8) hp ((range (e/2)).image f) ?_
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hi' := mem_range.mp hi
  have hj' : 0 < f i := by unfold f; omega
  have hq : 5 ≤ p^(f i) := by
    have := Nat.odd_iff.mp ho
    exact (show 5 ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
  refine ⟨hj', ?_⟩
  set q := p^(f i)
  have hm : p^e/8 % q = (p%8*q)/8 := by
    have hd := Nat.mod_add_div (p^(2*i+1)) 8
    rw [oddResidue ho] at hd
    have h : p^e = p%8*q + 8*(q*(p^(2*i+1)/8)) := by
      calc
        _ = p^(2*i+1)*q := by unfold q; rw [← pow_add, show 2*i+1+f i=e by unfold f; omega]
        _ = _ := by nth_rw 1 [← hd]; ring
    rw [h, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.div_lt_iff_lt_mul (by decide) |>.mpr ?_)]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt p (by decide : 0 < 8)) (by omega : 0 < q)).trans_eq (mul_comm _ _)
  rw [hm]
  have hh : 5 ≤ p%8 := by have := Nat.odd_iff.mp ho; omega
  have := Nat.mul_le_mul_right q hh
  omega
end A181553.Finite
namespace A181553.Finite
noncomputable section
open Finset Polynomial Projection
open scoped PowerSeries
variable {R : Type*} [CommRing R] {p e i : ℕ} {h : R}

lemma transfer {A : R[X]} {W : ℕ → R[X]}
    (hb : ∃ B, (p:R[X])^e ∣ A - block p e W B ∧
       (p:R[X])^e ∣ derivative A - block p e (fun i ↦ derivative (W i)) B)
    (x a b : R) (hw : ∀ i ≤ e, 1 ≤ i →
      (p:R)^e ∣ (p:R)^(e-i) * (a*(W i).eval x + b*(derivative (W i)).eval x)) :
    (p:R)^e ∣ a*A.eval x + b*(derivative A).eval x := by
  obtain ⟨B,h₁,h₂⟩ := hb
  have h₃ := dvd_add (dvd_mul_of_dvd_right (evaluate x h₁) a)
    (dvd_mul_of_dvd_right (evaluate x h₂) b)
  simp only [atSelf, mul_sub, mul_sum, sub_add_sub_comm, ← sum_add_distrib] at h₃
  refine (dvd_sub_left ?_).mp h₃
  apply dvd_sum
  intro i hi
  have h := mem_Icc.mp hi
  exact (dvd_mul_of_dvd_left (hw i h.2 h.1) ((B i).eval (x^(p^i)))).trans (dvd_of_eq (by ring))

lemma midCross (hp : p.Prime) (ho : Odd p) (hh : 2*h = 1) (hi : i ≤ e) :
    let V := fun j => (P R p j).eval h
    let D := fun j => (derivative (P R p j)).eval h
    (p:R)^e ∣ (p:R)^(e-i) * (V i * D e) ∧
    (p:R)^e ∣ (p:R)^(e-i) * (D i * V e) := by
  dsimp only [P]
  by_cases he : i = e
  · subst i
    have ht := midpoint hh (p^e/4)
    dsimp only at ht
    split at ht
    · simp [ht.2]
    · simp [ht.1]
  by_cases hs : p%8 < 4
  · have hd (j : ℕ) : (derivative (leg R (p^j/4))).eval h = 0 := by
      have ht := midpoint hh (p^j/4)
      dsimp only at ht
      rw [if_pos (by have := smallResidue ho hs j; omega)] at ht
      exact ht.2
    simp [hd]
  have hm (j : ℕ) : (p:R)^(j/2) ∣ (leg R (p^j/4)).eval h ∧
      (p:R)^(j/2) ∣ (derivative (leg R (p^j/4))).eval h := by
    have hc : (p:R)^(j/2) ∣ midE h (p^j/4/2) := by
      rw [Nat.div_div_eq_div_mul, midE]
      apply dvd_mul_of_dvd_left
      simpa using (map_dvd (Nat.castRingHom R) (midpointCarry hp ho (le_of_not_gt hs) j))
    have ht := midpoint hh (p^j/4)
    dsimp only at ht
    split at ht
    · rw [ht.1, ht.2]; exact ⟨hc, dvd_zero _⟩
    · rw [ht.1, ht.2]; exact ⟨dvd_zero _, dvd_mul_of_dvd_right hc _⟩
  have hd : (p:R)^e ∣ (p:R)^(e-i)*((p:R)^(i/2)*(p:R)^(e/2)) := by
    rw [← pow_add, ← pow_add]; exact pow_dvd_pow _ (by omega)
  exact ⟨hd.trans (mul_dvd_mul_left _ (mul_dvd_mul (hm i).1 (hm e).2)),
    hd.trans (mul_dvd_mul_left _ (mul_dvd_mul (hm i).2 (hm e).1))⟩

lemma constInv {a : R⟦X⟧} (ha : IsUnit a) :
    PowerSeries.constantCoeff (Ring.inverse a) = Ring.inverse (PowerSeries.constantCoeff a) := by
  have hu := PowerSeries.isUnit_iff_constantCoeff.mp ha
  apply hu.mul_right_inj.mp
  rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one, Ring.mul_inverse_cancel _ hu]

lemma specLift {z : Bool} {x : R} (ho : Odd p) (hd : IsUnit (den z x)) (i : ℕ) :
    let A := liftP R p z i
    A.eval x = den z x^(p^i/2)*(P R p i).eval (arg z x) ∧
    (p:R)^i ∣ (derivative A).eval x + logD z x * A.eval x -
      den z x^(p^i/2)*slope z x*(derivative (P R p i)).eval (arg z x) := by
  dsimp only
  constructor
  · rw [← atSelf, evalLift hd, atSelf]
  let y := PowerSeries.X + PowerSeries.C x
  have hy : PowerSeries.derivative R y = 1 := by simp [y]
  have hc : PowerSeries.constantCoeff y = x := by simp [y]
  have hd' : PowerSeries.constantCoeff (den z y) = den z x := by
    cases z <;> simp [den, hc, map_ofNat]
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (hd' ▸ hd : IsUnit (PowerSeries.constantCoeff (den z y)))
  have he := map_dvd PowerSeries.constantCoeff (lifted ho hy hu i)
  have hl : PowerSeries.constantCoeff (logD z y) = logD z x := by
    rw [logD, map_mul, constInv hu, hd']; cases z <;> simp [lin, logD, hc, map_ofNat]
  have hs : PowerSeries.constantCoeff (slope z y) = slope z x := by
    rw [slope, map_mul, map_pow, constInv hu, hd']; cases z <;> simp [num, slope, hc, map_ofNat]
  have ha : PowerSeries.constantCoeff (arg z y) = arg z x := by
    rw [arg, map_mul, map_pow, constInv hu, hd']; cases z <;> simp [top, arg, hc, map_ofNat]
  simpa only [map_sub, map_add, map_mul, map_pow, map_natCast, constEval, hl, hs, ha, hd', hc] using he
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
variable {R : Type*} [CommRing R] {h s a x : R}

structure Special (x h s a : R) : Prop where
  dv : IsUnit (den false x)
  dz : IsUnit (den true x)
  sv : arg false x = h
  sz : arg true x = a
  unit : IsUnit (slope true x)
  diff : logD false x - logD true x = 147*s*slope true x
  ratio : den true x = 7*den false x
  chain : slope false x = 1029*slope true x

lemma special (hs : s^2 = 6) (hh : 2*h=1) (hx : 2*x = 2-s)
    (ha : 49*(h-a) = 10*s) (h7 : IsUnit (7:R)) : Special x h s a := by
  have h2 : IsUnit (2:R) := IsUnit.of_mul_eq_one _ hh
  have hx2 : 2*x^2 = 4*x+1 := by apply h2.mul_right_inj.mp; grind
  have tv : den false x = 22-9*s := by unfold den; simp; grind
  have dv : IsUnit (den false x) := by
    rw [tv]; apply IsUnit.of_mul_eq_one (-(22+9*s)*h)
    linear_combination 81*h*hs + hh
  have ratio : den true x = 7*den false x := by simp [den]; grind
  have dz : IsUnit (den true x) := ratio.symm ▸ h7.mul dv
  refine ⟨dv, dz, ?_, ?_, ?_, ?_, ratio, ?_⟩
  · apply (dv.pow 2).mul_right_inj.mp
    rw [clearArg dv]; simp [den, top]; grind
  · apply (dz.pow 2).mul_right_inj.mp
    rw [clearArg dz, ratio, mul_pow, mul_assoc, mul_comm (den false x ^ 2), ← mul_assoc]
    rw [show (7:R)^2*a=49*h-10*s by linear_combination -ha]
    simp [den, top]; grind
  · have hn : IsUnit (num true x) := by
      have hu : IsUnit (2+9*x) := isUnit_of_mul_isUnit_right (x := (2:R))
        (show IsUnit (2*(2+9*x)) by rw [show 2*(2+9*x)=den false x by rw [tv]; grind]; exact dv)
      rw [num, if_pos rfl, show (8:R)=2^3 by ring]
      exact (h2.pow 3).mul (hu.pow 2)
    rw [← clearSlope dz] at hn
    exact isUnit_of_mul_isUnit_right hn
  · apply (dz.pow 3).mul_right_inj.mp
    have hv : den true x * logD false x = 7 * lin false x := by
      rw [ratio, mul_assoc, clearLog dv]
    have he : den true x ^ 2 * (7 * lin false x - lin true x) = 147*s*num true x := by
      clear hv ratio dz dv tv ha h7 h2; simp [den, lin, num]; grind
    linear_combination den true x^2 * hv - den true x^2 * clearLog dz + he -
      147*s * clearSlope dz
  · apply (dz.pow 3).mul_right_inj.mp
    rw [mul_left_comm _ (1029:R), clearSlope dz, ratio, mul_pow, mul_assoc, clearSlope dv]
    simp [num]; grind

end
end A181553.Finite
namespace A181553.Finite
noncomputable section
open Polynomial Projection
variable {R : Type*} [CommRing R] {h s a x : R} {p e N : ℕ}

theorem pairBound (hp : p.Prime) (ho : Odd p)
    (reg : ∀ n : ℕ, n ≠ 0 → IsLeftRegular (n:R)) (hh : 2*h = 1)
    (pt : Special x h s a) (e : ℕ) :
    (p:R)^e ∣ ((derivative (P R p e)).eval a + 147*s*(P R p e).eval a)*(P R p e).eval h +
      2401*(P R p e).eval a * (derivative (P R p e)).eval h := by
  let V := (P R p e).eval h
  let D := (derivative (P R p e)).eval h
  let c := logD false x * V + 2401 * slope true x * D
  have he : (p:R)^e ∣ c * (liftP R p true e).eval x + V * (derivative (liftP R p true e)).eval x := by
    apply transfer (cubicBlocks hp ho reg hh e)
    intro i hi _
    obtain ⟨ha, hb⟩ := specLift ho pt.dv i
    rw [pt.sv] at ha hb
    obtain ⟨hv,hd⟩ := midCross hp ho hh hi
    have hm := mul_dvd_mul_left ((p:R)^(e-i)) hb
    rw [← pow_add, Nat.sub_add_cancel hi] at hm
    refine (dvd_add (dvd_mul_of_dvd_left hm V) (dvd_add
      (dvd_mul_of_dvd_left hv (2401 * slope true x * den false x^(p^i/2)))
      (dvd_mul_of_dvd_left hd (den false x^(p^i/2) * slope false x)))).trans (dvd_of_eq ?_)
    rw [ha]
    unfold c V D
    ring
  obtain ⟨ha, hb⟩ := specLift ho pt.dz e
  rw [pt.sz] at ha hb
  apply ((pt.dz.pow (p^e/2)).mul pt.unit).dvd_mul_left.mp
  refine (dvd_sub he (dvd_mul_of_dvd_left hb V)).trans (dvd_of_eq ?_)
  rw [ha]
  unfold c V D
  linear_combination den true x^(p^e/2) * (P R p e).eval a * (P R p e).eval h * pt.diff

theorem tangent (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h7 : p ≠ 7)
    (hn : p^e ∣ 2*N+1) :
    let A := G (half p) (u p) (w p) N
    (p:LocalQuad p)^e ∣ 147*root6 (LocalBase p)*A.eval 1 + (derivative A).eval 1 := by
  let s := root6 (LocalBase p)
  have hh := half_eq p h2
  have pt := special (root6_sq (LocalBase p)) hh
    (x := 1-s*half p) (by linear_combination -s * hh) (alpha_eq p h7)
    (by simpa using quadUnit p (show Nat.Prime 7 by decide) h7)
  dsimp only
  rw [← one_mul ((derivative _).eval 1)]
  apply transfer (quadraticBlocks p h2 hn)
  intro i hi _
  have he := mul_dvd_mul_left ((p:LocalQuad p)^(e-i))
    (pairBound hp.out (hp.out.odd_of_ne_two h2) (quadReg p) hh pt i)
  rw [← pow_add, Nat.sub_add_cancel hi] at he
  refine he.trans (dvd_of_eq ?_)
  simp only [witness, u, w, derivative_mul, derivative_comp, eval_add, eval_mul, eval_comp,
    (curve_end _ _).1, (curve_end _ _).2]
  ring
end
end A181553.Finite

namespace A181553

open Finset

variable {R : Type*} [CommRing R]

def transform (d : R) (f : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), (n.choose j : R) * d ^ (n - j) * f j

def shift (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => (n+1 : ℕ) * f n

def theta (f : ℕ → R) (n : ℕ) : R := n * f n

theorem transform_add (d : R) (f g : ℕ → R) (n : ℕ) :
    transform d (fun j => f j + g j) n = transform d f n + transform d g n := by
  simp only [transform, mul_add, sum_add_distrib]

theorem transform_smul (d r : R) (f : ℕ → R) (n : ℕ) :
    transform d (fun j => r * f j) n = r * transform d f n := by
  rw [transform, transform, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem transform_shift (d : R) (f : ℕ → R) (n : ℕ) :
    transform d (shift f) n = shift (transform d f) n := by
  cases n with
  | zero => simp [transform, shift]
  | succ n =>
    rw [transform, sum_range_succ', shift]
    simp only [shift, mul_zero, add_zero]
    rw [transform, mul_sum]
    apply sum_congr rfl
    intro j _
    have hc := congrArg (fun a : ℕ => (a : R)) (Nat.add_one_mul_choose_eq n j)
    push_cast at hc
    rw [show n+1-(j+1)=n-j by omega]
    push_cast
    linear_combination -(d ^ (n-j) * f j) * hc

theorem transform_theta (d : R) (f : ℕ → R) (n : ℕ) :
    transform d (theta f) n + d * shift (transform d f) n =
      theta (transform d f) n := by
  cases n with
  | zero => simp [transform, shift, theta]
  | succ n =>
    let g (j : ℕ) := (((n+1).choose j : ℕ) : R) * d^(n+1-j) * f j
    have hsum : transform d (theta f) (n+1) =
        ∑ j ∈ range (n+2), g j * (j : R) := by
      apply sum_congr rfl
      intro j _
      dsimp [theta, g]
      ring
    rw [hsum]
    change (∑ j ∈ range (n+2), g j * (j : R)) +
        d * ((n+1 : ℕ) * ∑ j ∈ range (n+1), (n.choose j : R) * d^(n-j) * f j) =
      (n+1 : ℕ) * ∑ j ∈ range (n+2), g j
    have hs : (∑ j ∈ range (n+1), g j * (j : R)) +
        d * ((n+1 : ℕ) * ∑ j ∈ range (n+1), (n.choose j : R) * d^(n-j) * f j) =
      (n+1 : ℕ) * ∑ j ∈ range (n+1), g j := by
      rw [← mul_assoc, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hc := congrArg (fun a : ℕ => (a : R)) (Nat.choose_mul_succ_eq n j)
      push_cast [Nat.cast_sub (show j ≤ n+1 by omega)] at hc
      dsimp [g]
      rw [show n+1-j = (n-j)+1 by omega, pow_succ]
      push_cast
      linear_combination (d ^ (n-j) * d * f j) * hc
    rw [sum_range_succ (fun j => g j * (j : R)) (n+1), sum_range_succ g (n+1)]
    linear_combination hs

theorem transform_eq_tail (d : R) (f : ℕ → R) (n : ℕ) :
    transform d f n = (∑ j ∈ range n, (n.choose j : R) * d^(n-j) * f j) + f n := by
  rw [transform, sum_range_succ]
  simp

end A181553

namespace A181553
open OMA.S_oeis_a181553 (a)
def moment (n : ℕ) : ℤ := (Nat.centralBinom (2*n) : ℤ) * a n
def catMoment (n : ℕ) : ℤ := (catalan (2*n) : ℤ) * a n
def A (n : ℕ) : ℤ := transform (-3136) moment n
def J (n : ℕ) : ℤ := transform (-3136) catMoment n
theorem A_eq_J (n : ℕ) :
    A n = 2*theta J n + J n + 6272*shift J n := by
  have hc : moment = (fun j => 2*theta catMoment j + catMoment j) := by
    funext j
    have h := congrArg (fun n : ℕ => (n:ℤ)) (succ_mul_catalan_eq_centralBinom (2*j))
    push_cast at h
    simp only [moment, catMoment, theta]
    linear_combination -(OMA.S_oeis_a181553.a j:ℤ)*h
  have ht := transform_theta (-3136 : ℤ) catMoment n
  rw [A, hc, transform_add, transform_smul]
  change _ = 2*theta (transform (-3136) catMoment) n + transform (-3136) catMoment n +
    6272*shift (transform (-3136) catMoment) n
  linear_combination 2*ht

def weighted (n : ℕ) := transform (-3136 : ℤ) (fun k => (40*(k:ℤ)+3)*moment k) n
end A181553
namespace A181553.Finite
noncomputable section
open Finset Polynomial
open OMA.S_oeis_a181553 (a)
variable {R : Type*} [CommRing R] {h s t b : R}

/-- Euler differentiation of a weighted homogeneous polynomial, valid at zeros. -/
lemma eigPow {U : R[X]} (hu : (derivative U).eval 1 = t*U.eval 1) (k : ℕ) :
    (derivative (U^k)).eval 1 = k*t*(U.eval 1)^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.succ_sub_one, eval_mul, eval_mul, eval_C, eval_pow, hu, pow_succ]
    ring

lemma eigTrinom {U W : R[X]} (hu : (derivative U).eval 1 = t*U.eval 1)
    (hw : (derivative W).eval 1 = (2*t)*W.eval 1) (k : ℕ) :
    (derivative (trinomLeg k U W)).eval 1 = k*t*(trinomLeg k U W).eval 1 := by
  unfold trinomLeg
  rw [map_sum, eval_finsetSum, eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : 2*j ≤ k := by have := mem_range.mp hj; omega
  simp only [derivative_mul, derivative_natCast, zero_mul, mul_zero, add_zero, zero_add,
    eval_add, eval_mul, eigPow hu, eigPow hw, eval_pow, Nat.cast_sub h, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

lemma pathEnd (hh : 2*h=1) (hs : s^2=6) (ha : 49*(h-b)=10*s) (k : ℕ) :
    let Y := B k (curve b 1) (curve h 2401)
    (196:R)^k * Y.eval 1 = a k ∧ (derivative Y).eval 1 = k*(1960*s)*Y.eval 1 := by
  let u := curve b 1
  let w := curve h 2401
  let U := u+w-2*u*w
  let W := u*(1-u)*w*(1-w)
  have hb : 98*b = 49-20*s := by linear_combination 49*hh-2*ha
  have hU : 196*U.eval 1 = 98 ∧ (derivative U).eval 1 = 1960*s*U.eval 1 := by
    simp only [U, u, w, derivative_sub, derivative_add, derivative_mul, derivative_ofNat, eval_add, eval_mul,
      eval_sub, eval_zero, eval_ofNat, (curve_end _ _).1, (curve_end _ _).2]
    constructor <;> grind
  have hW : 196^2*W.eval 1 = 1 ∧ (derivative W).eval 1 = (2*(1960*s))*W.eval 1 := by
    simp only [W, u, w, derivative_sub, derivative_mul, derivative_one, eval_add, eval_mul,
      eval_sub, eval_one, eval_zero, (curve_end _ _).1, (curve_end _ _).2]
    constructor
    · grind
    · apply ((IsUnit.of_mul_eq_one _ hh).pow 2).mul_right_inj.mp; grind
  refine ⟨?_, eigTrinom hU.2 hW.2 k⟩
  change (196:R)^k * evalRingHom 1 (trinomLeg k U W) = _
  rw [map_trinomLeg, ← trinomLeg_scale]
  change trinomLeg k (196*U.eval 1) (196^2*W.eval 1) = _
  rw [hU.1, hW.1]; exact trinomLeg_98_one k

lemma pathTermEnd (hh : 2*h=1) (hs : s^2=6) (ha : 49*(h-b)=10*s)
    {n k : ℕ} (hk : k ≤ n) :
    let Y := C (pathWeight h n k) * B k (curve b 1) (curve h 2401)
    (-3136:R)^n * (147*s*Y.eval 1 + (derivative Y).eval 1) =
      49*s*((n.choose k:R)*(-3136)^(n-k)*((40*(k:R)+3)*(moment k:R))) := by
  obtain ⟨hv,hd⟩ := pathEnd hh hs ha k
  have he : (-3136:R)^n * (-1)^k * (h^4)^k = (-3136)^(n-k) * 196^k := by
    have hc : (-3136:R)*(-1)*h^4 = 196 := by
      rw [show (-3136:R)*(-1)*h^4 = 196*(2*h)^4 by ring, hh]; ring
    calc
      _ = (-3136:R)^(n-k)*((-3136)*(-1)*h^4)^k := by
        rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      _ = _ := by rw [hc]
  dsimp only
  simp only [derivative_C_mul, eval_mul, eval_C, hd, pathWeight, moment,
    Int.cast_mul, Int.cast_natCast]
  rw [← hv]
  linear_combination (49*s*(n.choose k:R)*(40*(k:R)+3)*((2*k).centralBinom:R)*
    (B k (curve b 1) (curve h 2401)).eval 1) * he

theorem pathEndSum (hh : 2*h=1) (hs : s^2=6) (ha : 49*(h-b)=10*s) (n : ℕ) :
    let Y := G h (curve b 1) (curve h 2401) n
    (-3136:R)^n * (147*s*Y.eval 1 + (derivative Y).eval 1) = 49*s*(weighted n:R) := by
  dsimp only
  rw [G_sum, map_sum, eval_finsetSum, eval_finsetSum, mul_sum, ← sum_add_distrib,
    mul_sum, weighted, transform, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  push_cast
  exact pathTermEnd hh hs ha (Nat.le_of_lt_succ (mem_range.mp hk))
end
end A181553.Finite
namespace A181553.Finite
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] {e N : ℕ}
local instance : (Ideal.span {(p:ℤ)}).IsPrime := spanPrime p

lemma unlocal {m : ℤ} (hm : (p:LocalBase p)^e ∣ (m:LocalBase p)) : (p:ℤ)^e ∣ m := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (Ideal.span {(p:ℤ)}).primeCompl z
  apply (Nat.prime_iff_prime_int.mp hp.out).pow_dvd_of_dvd_mul_right e
    (show ¬ (p:ℤ) ∣ (b:ℤ) from fun h => b.property (Ideal.mem_span_singleton.mpr h))
  refine ⟨a, ?_⟩
  apply IsLocalization.injective (LocalBase p)
    (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p:ℤ)}))
  simp only [map_mul, map_pow, map_natCast]
  rw [show algebraMap ℤ (LocalBase p) m = (m:LocalBase p) by simp]
  rw [hz, mul_assoc, hab]

lemma scalar (h7 : p ≠ 7) {m : ℤ}
    (hm : (p:LocalQuad p)^e ∣ 49 * root6 (LocalBase p) * (m:LocalQuad p)) :
    (p:ℤ)^e ∣ m := by
  apply unlocal p
  have hu : IsUnit (49:LocalBase p) := by
    rw [show (49:LocalBase p)=7^2 by ring]
    exact (show IsUnit (7:LocalBase p) by simpa using baseUnit p (by decide : Nat.Prime 7) h7).pow 2
  apply hu.dvd_mul_left.mp
  obtain ⟨z,hz⟩ := hm
  refine ⟨z.im, ?_⟩
  rw [← Nat.cast_pow] at hz ⊢
  simpa only [root6, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat] using congrArg QuadraticAlgebra.im hz

theorem weightedDvd (h2 : p ≠ 2) (h7 : p ≠ 7) (hn : p^e ∣ 2*N+1) :
    (p:ℤ)^e ∣ weighted N := by
  apply scalar p h7
  rw [← pathEndSum (half_eq p h2) (root6_sq (LocalBase p)) (alpha_eq p h7)]
  exact dvd_mul_of_dvd_right (tangent p h2 h7 hn) _
end
end A181553.Finite
namespace A181553
open Finset A181553.Finite

theorem choose_next (m : ℕ) :
    (2*m).choose (m+1) + catalan m = m.centralBinom := by
  have h₁ := Nat.choose_succ_right_eq (2*m) m
  rw [show 2*m-m=m by omega, ← Nat.centralBinom] at h₁
  have h₂ := succ_mul_catalan_eq_centralBinom m
  nlinarith

theorem choose_mid_odd (m : ℕ) :
    (2*(m+1)).choose (m+1) + 2*catalan m = 4*m.centralBinom := by
  rw [show 2*(m+1)=(2*m+1)+1 by omega, Nat.choose_succ_succ,
    ← Nat.choose_symm_half, Nat.choose_succ_succ, ← Nat.centralBinom]
  have h := choose_next m
  simp only [Nat.succ_eq_add_one] at *
  omega

lemma sevenDigit {e r d w : ℕ} (hdlo : 0 < d) (hd : d ≤ 2*r+3)
    (hw : 7^e ∣ w+d) : (7:ℤ)^(e-r) ∣ (w.centralBinom:ℤ) := by
  have he : 7^(e-r) ∣ w.centralBinom := by
    rw [← Nat.card_Ioc r e]
    apply carries (by decide)
    intro i hi
    obtain ⟨hi,he⟩ := mem_Ioc.mp hi
    have hpow (j : ℕ) (hj : 0 < j) : 7*j ≤ 7^j := by
      cases j with
      | zero => omega
      | succ j =>
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
    have hq : 2*d ≤ 7^i := by have := hpow i (by omega); omega
    have hm := Nat.dvd_iff_mod_eq_zero.mp ((pow_dvd_pow 7 he).trans hw)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < 7^i by omega)] at hm
    have h := Nat.le_of_dvd (show 0 < w % 7^i + d by omega) (Nat.dvd_of_mod_eq_zero hm)
    exact ⟨by omega, by omega⟩
  exact_mod_cast he

theorem sevenDvd {e n : ℕ} (hn : 7^e ∣ 2*n+3) :
    (7:ℤ)^e ∣ 20*A n-17*J n := by
  rw [A, J, transform, transform, mul_sum, mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro k hk
  have hk' := mem_range.mp hk
  let r := n-k
  have hd : (7:ℤ)^r ∣ (-3136:ℤ)^r := pow_dvd_pow_of_dvd (by decide) _
  have hd' : (7:ℤ)^(e-r) ∣ 20*moment k-17*catMoment k := by
    have h₀ := sevenDigit (show 0 < 2*r+3 by omega) le_rfl (w:=2*k)
      (by rw [show 2*k+(2*r+3) = 2*n+3 by unfold r; omega]; exact hn)
    have h₁ := sevenDigit (show 0 < 2*r+2 by omega) (by omega : 2*r+2 ≤ 2*r+3) (w:=2*k+1)
      (by rw [show 2*k+1+(2*r+2) = 2*n+3 by unfold r; omega]; exact hn)
    have hc : ((2*k+1).centralBinom:ℤ) + 2*(catalan (2*k):ℤ) = 4*((2*k).centralBinom:ℤ) := by
      exact_mod_cast choose_mid_odd (2*k)
    apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).pow_dvd_of_dvd_mul_left
      (e-r) (a := 2) (by decide)
    refine (dvd_sub (dvd_mul_of_dvd_left h₁ (17*(OMA.S_oeis_a181553.a k:ℤ)))
      (dvd_mul_of_dvd_left h₀ (28*(OMA.S_oeis_a181553.a k:ℤ)))).trans (dvd_of_eq ?_)
    unfold moment catMoment
    linear_combination 17*(OMA.S_oeis_a181553.a k:ℤ)*hc
  have he := mul_dvd_mul hd hd'
  rw [← pow_add] at he
  refine ((pow_dvd_pow (7:ℤ) (show e ≤ r+(e-r) by omega)).trans
    (dvd_mul_of_dvd_right he (n.choose k:ℤ))).trans (dvd_of_eq ?_)
  unfold r; ring

end A181553
namespace A181553
open Finset

theorem weighted_eq (n : ℕ) :
    weighted (n+1) + 3136*(20*A n - 17*J n) =
    (2*(n:ℤ)+3)*((40*(n+1:ℤ)+3)*J (n+1) + 3136*((40*(n+1:ℤ)-17)*J n+20*A n)) := by
  have ht : weighted (n+1) = 40*theta A (n+1)+125440*shift A (n+1)+3*A (n+1) := by
    have he : (fun k : ℕ => (40*(k:ℤ)+3)*moment k) =
        (fun k => 40*theta moment k + 3*moment k) := by funext k; unfold theta; ring
    rw [weighted, he, transform_add, transform_smul, transform_smul]
    unfold A
    linear_combination 40 * transform_theta (-3136:ℤ) moment (n+1)
  rw [ht, theta, shift, A_eq_J (n+1), theta, shift]
  push_cast; ring

theorem allIndex (n : ℕ) : (2*(n:ℤ)+3) ∣ 20*A n-17*J n := by
  rw [show 2*(n:ℤ)+3 = ((2*n+3:ℕ):ℤ) by push_cast; rfl, Int.natCast_dvd,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hn
  rw [← Int.natCast_dvd, Nat.cast_pow]
  by_cases he : e = 0
  · simp [he]
  by_cases h7 : p = 7
  · subst p; exact sevenDvd hn
  have h2 : p ≠ 2 := by
    rintro rfl
    have := (dvd_pow_self 2 he).trans hn
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hw := Finite.weightedDvd p h2 h7 (N := n+1) (e := e)
    (by rw [show 2*(n+1)+1=2*n+3 by omega]; exact hn)
  have hd : (p:ℤ)^e ∣ 2*(n:ℤ)+3 := by exact_mod_cast hn
  have hc : ¬ (p:ℤ) ∣ 3136 := by
    have hs : ¬ p ∣ 3136 := by
      rw [show 3136 = 2^6 * 7^2 by decide, hp.dvd_mul]
      rintro (h|h)
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp (hp.dvd_of_dvd_pow h))
    exact_mod_cast hs
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left e hc
  apply (dvd_add_right hw).mp
  rw [weighted_eq]
  exact dvd_mul_of_dvd_left hd _

theorem transformed_dvd (n : ℕ) :
    (2*(n:ℤ)+3) ∣ (40*(n:ℤ)+3)*J n + 125440*shift J n := by
  have h := allIndex n
  rw [A_eq_J, theta] at h
  exact h.trans (dvd_of_eq (by ring))

end A181553

namespace A181553

open Finset
open OMA.S_oeis_a181553 (a c)

def numerator (k : ℕ) : ℕ :=
  ∑ j ∈ range (k+1), (40*j+3) * a j * c j * 112^(2*(k-j))

def divisor (k : ℕ) : ℕ := 2*(k+1)*(2*(k+1)+1)*Nat.centralBinom (k+1)

def oddPart (k : ℕ) : ℕ := (2*k+1)*Nat.centralBinom k

def B (k : ℕ) : ℚ := (numerator k : ℚ) / ((2*k+3) * (oddPart k : ℚ))

theorem divisor_eq (k : ℕ) : divisor k = 4*(2*k+3)*oddPart k := by
  have h := Nat.succ_mul_centralBinom_succ k
  unfold divisor oddPart
  nlinarith only [congrArg (fun n : ℕ => 2*(2*k+3)*n) h]

theorem numerator_succ (k : ℕ) :
    numerator (k+1) = 12544 * numerator k + (40*(k+1)+3)*a (k+1)*c (k+1) := by
  rw [numerator, sum_range_succ]
  simp only [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one]
  congr 1
  rw [numerator, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show 2*(k+1-j)=2*(k-j)+2 by omega, pow_add]
  ring

theorem oddPart_succ (k : ℕ) :
    (k+1)*oddPart (k+1) = 2*(2*k+3)*oddPart k := by
  have h := Nat.succ_mul_centralBinom_succ k
  unfold oddPart
  nlinarith only [congrArg (fun n : ℕ => (2*k+3)*n) h]

theorem B_mul (k : ℕ) :
    (2*(k:ℚ)+3) * (oddPart k:ℚ) * B k = (numerator k:ℚ) := by
  have hp : (0:ℚ) < (oddPart k:ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < 2*k+1) (Nat.centralBinom_pos k)
  rw [B, mul_comm, div_mul_cancel₀ _ (by positivity)]

theorem B_rec (n : ℕ) :
    2*theta B n+3*B n =
      6272*shift B n+40*theta (fun k => (catMoment k:ℚ)) n+3*(catMoment n:ℚ) := by
  cases n with
  | zero => norm_num [theta, shift, B, numerator, oddPart, a, c, catMoment, catalan]
  | succ k =>
    let t := k+1
    have ht : (0:ℚ) < (oddPart t:ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < 2*t+1) (Nat.centralBinom_pos t)
    have h₁ := B_mul (k+1)
    have h₂ := B_mul k
    have h₃ : (↑(k+1) : ℚ) * (oddPart (k+1):ℚ) =
        2*(2*(k:ℚ)+3)*(oddPart k:ℚ) := by exact_mod_cast oddPart_succ k
    have h₄ : (numerator (k+1):ℚ) = 12544*(numerator k:ℚ) +
        (40*((k+1:ℕ):ℚ)+3)*(a (k+1):ℚ)*(c (k+1):ℚ) := by exact_mod_cast numerator_succ k
    have h₅ : (oddPart t:ℚ)*(catMoment t:ℚ) = (a t:ℚ)*(c t:ℚ) := by
      have hc : ((2*t+1:ℕ):ℚ)*(catalan (2*t):ℚ) = (Nat.centralBinom (2*t):ℚ) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom (2*t)
      simp only [oddPart, catMoment, c, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Int.cast_mul, Int.cast_natCast, Nat.centralBinom] at hc ⊢
      rw [show 2*(2*t)=4*t by omega] at hc
      linear_combination ((2*t).choose t : ℚ)*(a t:ℚ)*hc
    apply mul_left_cancel₀ (ne_of_gt ht)
    simp only [theta, shift]
    dsimp only [t] at h₅ ⊢
    linear_combination h₁ + h₄ - 12544*h₂ -
      6272*B k*h₃ - (40*((k+1:ℕ):ℚ)+3)*h₅

end A181553
namespace A181553

open Finset

noncomputable def LB (n : ℕ) : ℚ := transform (-3136) B n

theorem cast_transform (d : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    ((transform d f n : ℤ) : ℚ) = transform (d:ℚ) (fun j => (f j:ℚ)) n := by
  simp [transform, Int.cast_sum]

theorem LB_rec (n : ℕ) :
    (2*(n:ℚ)+3)*LB n =
      ((40*(n:ℤ)+3)*J n +125440*shift J n : ℤ) := by
  let f : ℕ → ℚ := fun j => (catMoment j:ℚ)
  have he := congrArg (fun g : ℕ → ℚ => transform (-3136) g n) (funext B_rec)
  simp only [transform_add, transform_smul, transform_shift] at he
  have hB := transform_theta (-3136 : ℚ) B n
  have hJ := transform_theta (-3136 : ℚ) f n
  have hj : transform (-3136 : ℚ) f = fun k => (J k:ℚ) := by
    funext k
    simpa [J, f] using (cast_transform (-3136) catMoment k).symm
  change 2*transform (-3136) (theta B) n + 3*LB n =
    6272*shift LB n +40*transform (-3136) (theta f) n+3*transform (-3136) f n at he
  change transform (-3136) (theta B) n + (-3136)*shift LB n = theta LB n at hB
  rw [hj] at hJ he
  have hs : shift (fun k => (J k:ℚ)) n = ((shift J n : ℤ):ℚ) := by
    cases n <;> simp [shift]
  rw [hs] at hJ
  simp only [theta] at hB hJ
  push_cast
  linear_combination he - 2*hB + 40*hJ

theorem B_integer (n : ℕ) : ∃ z : ℤ, B n = (z:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, hm⟩ := transformed_dvd n
    have hLB : LB n = (m:ℚ) := by
      have he := LB_rec n
      rw [hm] at he
      push_cast at he
      apply mul_left_cancel₀ (show (2*(n:ℚ)+3) ≠ 0 by positivity)
      exact he
    rw [LB, transform_eq_tail] at hLB
    let t (j : ℕ) (hj : j ∈ range n) : ℤ := Classical.choose (ih j (mem_range.mp hj))
    let z (j : ℕ) : ℤ := if hj : j ∈ range n then t j hj else 0
    have hs : (∑ j ∈ range n, (n.choose j:ℚ)*(-3136)^(n-j)*B j) =
        ((∑ j ∈ range n, (n.choose j:ℤ)*(-3136)^(n-j)*z j : ℤ):ℚ) := by
      push_cast
      apply sum_congr rfl
      intro j hj
      rw [show z j = t j hj by dsimp [z]; rw [dif_pos hj], ← Classical.choose_spec (ih j (mem_range.mp hj))]
    rw [hs] at hLB
    refine ⟨m - ∑ j ∈ range n, (n.choose j:ℤ)*(-3136)^(n-j)*z j, ?_⟩
    rw [Int.cast_sub, eq_sub_iff_add_eq]
    exact add_comm _ _ |>.trans hLB

end A181553
namespace A181553
open Finset
open OMA.S_oeis_a181553 (a)

lemma evenA {k : ℕ} (hk : 0 < k) : 2 ∣ a k := by
  apply dvd_sum
  intro j _
  by_cases hj : j = 0
  · subst j
    simp only [mul_zero, Nat.sub_zero]
    exact dvd_mul_of_dvd_right (dvd_pow (by decide : 2 ∣ 98) hk.ne') _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero hj)) _) _

lemma fourMoment {k : ℕ} (hk : 0 < k) : (4:ℤ) ∣ catMoment k := by
  have ht := Nat.two_dvd_centralBinom_of_one_le (show 0 < 2*k by omega)
  rw [← succ_mul_catalan_eq_centralBinom] at ht
  have hc := (Nat.prime_two.dvd_mul.mp ht).resolve_left (by omega)
  unfold catMoment
  exact_mod_cast mul_dvd_mul hc (evenA hk)

lemma fourB (k : ℕ) : ∃ z : ℤ, B (k+1) = ↑(4*z) := by
  obtain ⟨u,hu⟩ := B_integer (k+1)
  obtain ⟨v,hv⟩ := B_integer k
  have he : (2*((k:ℤ)+1)+3)*u =
      6272*((k:ℤ)+1)*v + (40*((k:ℤ)+1)+3)*catMoment (k+1) := by
    have ht := B_rec (k+1)
    rw [theta, shift, theta, hu, hv] at ht
    push_cast at ht
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination ht
  have h4 : (4:ℤ) ∣ u := by
    apply (Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left 2
      (a := 2*((k:ℤ)+1)+3) (by norm_num)
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
      (dvd_mul_of_dvd_right (fourMoment (by omega)) _)
  obtain ⟨z,hz⟩ := h4
  exact ⟨z, by rw [hu, hz]⟩

theorem divisor_dvd (k : ℕ) (hk : 0 < k) : divisor k ∣ numerator k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨z,hz⟩ := fourB k
  have hm := B_mul (k+1)
  rw [hz] at hm
  rw [divisor_eq, ← Int.natCast_dvd_natCast]
  refine ⟨z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast at hm ⊢
  linear_combination -hm

end A181553

namespace OMA.S_oeis_a181553
theorem H2 :
    ∀ n : ℕ, 2 ≤ n →
      (2 * n * (2 * n + 1) * (2 * n).choose n) ∣
        ∑ k ∈ Finset.range n, (40 * k + 3) * a k * c k * 112 ^ (2 * (n - 1 - k)) := by
  rintro (_|k) hk
  · omega
  exact A181553.divisor_dvd k (by omega)
end OMA.S_oeis_a181553
end
section
namespace A181553
open Finset Polynomial
open scoped Nat
variable {R : Type*} [CommRing R]
lemma ascPochhammer_eval_neg_nat (m k : ℕ) :
    (ascPochhammer R k).eval (-(m : R)) =
      (-1 : R) ^ k * (k ! : R) * (m.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

noncomputable def hyperCoeffMod (p : ℕ) (α : ZMod (p ^ 2)) (k : ℕ) : ZMod (p ^ 2) :=
  (ascPochhammer (ZMod (p ^ 2)) k).eval α *
    (ascPochhammer (ZMod (p ^ 2)) k).eval (1 - α) *
    ((k ! : ZMod (p ^ 2))⁻¹) ^ 2

/-- Truncated hypergeometric polynomial `H_{p, α}(X) = ∑_{k < p} h_k(α) X^k` in `(ZMod (p²))[X]`. -/
noncomputable def hyperPolyMod (p : ℕ) (α : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X] :=
  ∑ k ∈ range p, C (hyperCoeffMod p α k) * X ^ k

lemma hyperPolyMod_coeff (p : ℕ) (α : ZMod (p ^ 2)) (k : ℕ) :
    (hyperPolyMod p α).coeff k = if k < p then hyperCoeffMod p α k else 0 := by
  rw [hyperPolyMod, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

private lemma not_dvd_factorial_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) : ¬ p ∣ k ! := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1
      omega
    · exact ih (by omega) h2

private lemma coprime_factorial_p_sq {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    Nat.Coprime (k !) (p ^ 2) :=
  (hp.coprime_iff_not_dvd.mpr (not_dvd_factorial_of_lt hp hk)).symm.pow_right 2

private lemma factorial_mul_inv_zmod_sq {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (k ! : ZMod (p ^ 2)) * (k ! : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one (k !) (coprime_factorial_p_sq hp hk)

private lemma coprime_pow_two_p_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    Nat.Coprime (2 ^ e) (p ^ 2) :=
  ((hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := hp.two_le
    omega)).symm.pow_left e).pow_right 2

private lemma two_mul_inv_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 (by simpa using coprime_pow_two_p_sq hp hp2 1)

private lemma four_mul_inv_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 4 (by simpa using coprime_pow_two_p_sq hp hp2 2)

private lemma sixtyfour_mul_inv_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (64 : ZMod (p ^ 2)) * (64 : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 64 (by simpa using coprime_pow_two_p_sq hp hp2 6)

private lemma poch_quarter_nat_identity (k : ℕ) :
    (4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2 * (2 * k)! = (4 * k)! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 4 * k by omega)
  rw [show 4 * k - 2 * k = 2 * k by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2
  calc (4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2 * (2 * k)!
      = (4 * k).choose (2 * k) * ((2 * k).choose k * k ! * k !) * (2 * k)! := by ring
    _ = (4 * k).choose (2 * k) * (2 * k)! * (2 * k)! := by rw [h2]
    _ = (4 * k)! := h1

private lemma poch_quarter_step_nat (k : ℕ) :
    4 * (4 * k + 1) * (4 * k + 3) * ((4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2) =
      (4 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) * ((k + 1)!) ^ 2 := by
  have h0 := poch_quarter_nat_identity k
  have h1 := poch_quarter_nat_identity (k + 1)
  have hpos : 0 < (2 * (k + 1))! := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1]
  have h2k : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h4k : (4 * (k + 1))! =
      (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k)! := by
    rw [show 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h2k, h4k]
  calc 4 * (4 * k + 1) * (4 * k + 3) *
        ((4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2) *
        ((2 * k + 2) * (2 * k + 1) * (2 * k)!)
      = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
          ((4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2 * (2 * k)!) := by ring
    _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k)! := by rw [h0]

/-- Exact identification of the `α = 1/4` hypergeometric coefficient in `ZMod (p²)` with
`C(4k, 2k) C(2k, k) / 64^k` for every odd prime `p` and `k < p`. -/
theorem hyperCoeffMod_quarter (p : ℕ) [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k < p) :
    hyperCoeffMod p ((4 : ZMod (p ^ 2))⁻¹) k =
      (((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
        ((64 : ZMod (p ^ 2))⁻¹) ^ k := by
  have hp : p.Prime := hp_fact.out
  have h4 : (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹ = 1 := four_mul_inv_zmod_sq hp hp2
  have h64 : (64 : ZMod (p ^ 2)) * (64 : ZMod (p ^ 2))⁻¹ = 1 := sixtyfour_mul_inv_zmod_sq hp hp2
  have hpoch : ∀ m : ℕ,
      (64 : ZMod (p ^ 2)) ^ m *
        ((ascPochhammer (ZMod (p ^ 2)) m).eval ((4 : ZMod (p ^ 2))⁻¹) *
          (ascPochhammer (ZMod (p ^ 2)) m).eval (1 - (4 : ZMod (p ^ 2))⁻¹)) =
        (((4 * m).choose (2 * m) * (2 * m).choose m * (m !) ^ 2 : ℕ) : ZMod (p ^ 2)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (64 : ZMod (p ^ 2)) m, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hf1 : (4 : ZMod (p ^ 2)) * ((4 : ZMod (p ^ 2))⁻¹ + (m : ZMod (p ^ 2))) =
          4 * (m : ZMod (p ^ 2)) + 1 := by
        linear_combination h4
      have hf2 : (4 : ZMod (p ^ 2)) * ((1 - (4 : ZMod (p ^ 2))⁻¹) + (m : ZMod (p ^ 2))) =
          4 * (m : ZMod (p ^ 2)) + 3 := by
        linear_combination -h4
      have hstep : ((4 * (4 * m + 1) * (4 * m + 3) *
          ((4 * m).choose (2 * m) * (2 * m).choose m * (m !) ^ 2) : ℕ) : ZMod (p ^ 2)) =
          (((4 * (m + 1)).choose (2 * (m + 1)) * (2 * (m + 1)).choose (m + 1) *
            ((m + 1)!) ^ 2 : ℕ) : ZMod (p ^ 2)) :=
        congrArg (Nat.cast (R := ZMod (p ^ 2))) (poch_quarter_step_nat m)
      rw [← hstep]
      calc (64 : ZMod (p ^ 2)) ^ m * 64 *
            ((ascPochhammer (ZMod (p ^ 2)) m).eval (4⁻¹) * (4⁻¹ + (m : ZMod (p ^ 2))) *
              ((ascPochhammer (ZMod (p ^ 2)) m).eval (1 - 4⁻¹) * (1 - 4⁻¹ + (m : ZMod (p ^ 2)))))
          = 4 * ((4 : ZMod (p ^ 2)) * (4⁻¹ + (m : ZMod (p ^ 2)))) *
              ((4 : ZMod (p ^ 2)) * (1 - 4⁻¹ + (m : ZMod (p ^ 2)))) *
              ((64 : ZMod (p ^ 2)) ^ m *
                ((ascPochhammer (ZMod (p ^ 2)) m).eval (4⁻¹) *
                  (ascPochhammer (ZMod (p ^ 2)) m).eval (1 - 4⁻¹))) := by ring
        _ = 4 * (4 * (m : ZMod (p ^ 2)) + 1) * (4 * (m : ZMod (p ^ 2)) + 3) *
              (((4 * m).choose (2 * m) * (2 * m).choose m * (m !) ^ 2 : ℕ) : ZMod (p ^ 2)) := by
            rw [hf1, hf2, ih]
        _ = _ := by push_cast; ring
  have hfact := factorial_mul_inv_zmod_sq hp hk
  have h64k : (64 : ZMod (p ^ 2)) ^ k * ((64 : ZMod (p ^ 2))⁻¹) ^ k = 1 := by
    rw [← mul_pow, h64, one_pow]
  have hfk2 : ((k ! : ZMod (p ^ 2)) ^ 2) * (((k ! : ZMod (p ^ 2))⁻¹) ^ 2) = 1 := by
    rw [← mul_pow, hfact, one_pow]
  unfold hyperCoeffMod
  calc (ascPochhammer (ZMod (p ^ 2)) k).eval (4⁻¹) *
        (ascPochhammer (ZMod (p ^ 2)) k).eval (1 - 4⁻¹) * ((k ! : ZMod (p ^ 2))⁻¹) ^ 2
      = ((64 : ZMod (p ^ 2)) ^ k *
          ((ascPochhammer (ZMod (p ^ 2)) k).eval (4⁻¹) *
            (ascPochhammer (ZMod (p ^ 2)) k).eval (1 - 4⁻¹))) *
          ((k ! : ZMod (p ^ 2))⁻¹) ^ 2 * ((64 : ZMod (p ^ 2))⁻¹) ^ k := by
        calc _ = ((64 : ZMod (p ^ 2)) ^ k * ((64 : ZMod (p ^ 2))⁻¹) ^ k) *
              ((ascPochhammer (ZMod (p ^ 2)) k).eval (4⁻¹) *
                (ascPochhammer (ZMod (p ^ 2)) k).eval (1 - 4⁻¹) *
                ((k ! : ZMod (p ^ 2))⁻¹) ^ 2) := by rw [h64k, one_mul]
          _ = _ := by ring
    _ = (((4 * k).choose (2 * k) * (2 * k).choose k * (k !) ^ 2 : ℕ) : ZMod (p ^ 2)) *
          ((k ! : ZMod (p ^ 2))⁻¹) ^ 2 * ((64 : ZMod (p ^ 2))⁻¹) ^ k := by rw [hpoch k]
    _ = (((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
          (((k ! : ZMod (p ^ 2)) ^ 2) * (((k ! : ZMod (p ^ 2))⁻¹) ^ 2)) *
          ((64 : ZMod (p ^ 2))⁻¹) ^ k := by push_cast; ring
    _ = (((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
          ((64 : ZMod (p ^ 2))⁻¹) ^ k := by rw [hfk2, mul_one]

end A181553
end
section
section
namespace A181553.H4.MidArith

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

/-- Harmonic sum `H_n = ∑_{i=1}^n 1/i` in `ZMod p`. -/
def harm (n : ℕ) : ZMod p := ∑ i ∈ range n, ((i + 1 : ℕ) : ZMod p)⁻¹

lemma harm_succ (n : ℕ) : harm p (n + 1) = harm p n + ((n + 1 : ℕ) : ZMod p)⁻¹ := by
  simp [harm, sum_range_succ]

@[simp] lemma harm_zero : harm p 0 = 0 := by simp [harm]

lemma natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

/-- Harmonic reflection: for `p = 2d+1` and `a ≤ d`,
`2 H_{2a} = H_a + H_{d-a} - H_d` in `ZMod p`. -/
theorem harm_reflection (d : ℕ) (hpd : p = 2 * d + 1) :
    ∀ a, a ≤ d → 2 * harm p (2 * a) = harm p a + harm p (d - a) - harm p d := by
  intro a
  induction a with
  | zero => intro _; simp [harm]
  | succ a ih =>
    intro ha
    have ih' := ih (by omega)
    have hd : (2 : ZMod p) * (d : ZMod p) + 1 = 0 := by
      have : ((2 * d + 1 : ℕ) : ZMod p) = 0 := by rw [← hpd]; exact ZMod.natCast_self p
      push_cast at this; exact this
    have hsplit : d - a = (d - (a + 1)) + 1 := by omega
    have e1 : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
    rw [e1, harm_succ p (2 * a + 1), harm_succ p (2 * a), harm_succ p a]
    rw [hsplit, harm_succ p (d - (a + 1))] at ih'
    have hu : ((2 * a + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by omega) (by omega)
    have hw : ((a + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by omega) (by omega)
    have hz : ((d - (a + 1) + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by omega) (by omega)
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by omega) (by omega)
    have h2' : (2 : ZMod p) ≠ 0 := by exact_mod_cast h2
    have hv' : ((2 * a + 1 + 1 : ℕ) : ZMod p) = 2 * ((a + 1 : ℕ) : ZMod p) := by push_cast; ring
    have hz' : ((d - (a + 1) + 1 : ℕ) : ZMod p) * 2 = -((2 * a + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      linear_combination hd
    have key1 : 2 * ((2 * a + 1 + 1 : ℕ) : ZMod p)⁻¹ = ((a + 1 : ℕ) : ZMod p)⁻¹ := by
      rw [hv', mul_inv, ← mul_assoc, mul_inv_cancel₀ h2', one_mul]
    have key2 : 2 * ((2 * a + 1 : ℕ) : ZMod p)⁻¹ = -((d - (a + 1) + 1 : ℕ) : ZMod p)⁻¹ := by
      set u := ((2 * a + 1 : ℕ) : ZMod p)
      set z := ((d - (a + 1) + 1 : ℕ) : ZMod p)
      calc 2 * u⁻¹ = 2 * u⁻¹ * z * z⁻¹ := (mul_inv_cancel_right₀ hz _).symm
        _ = (z * 2) * u⁻¹ * z⁻¹ := by ring
        _ = -(u * u⁻¹) * z⁻¹ := by rw [hz']; ring
        _ = -z⁻¹ := by rw [mul_inv_cancel₀ hu]; ring
    linear_combination ih' + key1 + key2

/-- First-order expansion for a square-zero perturbation. -/
theorem pow_add_sqzero {R : Type*} [CommRing R] (u w : R) (hw : w ^ 2 = 0) (n : ℕ) :
    (u + w) ^ (n + 1) = u ^ (n + 1) + ((n + 1 : ℕ) : R) * u ^ n * w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n : R) + 1) * u ^ n * hw

omit hp in
/-- Lift independence: in a ring with `p² = 0`, `(u + p v)^p = u^p` (for `p ≥ 1`). -/
theorem pow_p_add_p_mul {R : Type*} [CommRing R] (hp0 : 0 < p) (hpR : (p : R) ^ 2 = 0)
    (u v : R) : (u + (p : R) * v) ^ p = u ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [pow_add_sqzero u _ (by rw [mul_pow, hpR, zero_mul]) n]
  have : ((n + 1 : ℕ) : R) * u ^ n * (((n + 1 : ℕ) : R) * v) =
      ((n + 1 : ℕ) : R) ^ 2 * (u ^ n * v) := by
    ring
  rw [this, hpR, zero_mul, add_zero]

omit hp in
/-- Lift independence for `q = p^r`, `r ≥ 1`. -/
theorem pow_q_add_p_mul {R : Type*} [CommRing R] (hp0 : 0 < p) (hpR : (p : R) ^ 2 = 0)
    (r : ℕ) (u v : R) : (u + (p : R) * v) ^ (p ^ (r + 1)) = u ^ (p ^ (r + 1)) := by
  rw [pow_succ', pow_mul, pow_mul, pow_p_add_p_mul p hp0 hpR u v]

end A181553.H4.MidArith
end
section
namespace A181553.H4.SqZero

open Finset

/-- Exact sign lifting (audit B3). -/
theorem sign_lift {R : Type*} [CommRing R] (u s : R) (hs : s ^ 2 = 1) (he : (u - s) ^ 2 = 0) :
    3 * u - u ^ 3 = 2 * s := by
  linear_combination (-(2 * s + u)) * he + (2 * s - 3 * u) * hs

/-- First-order expansion of a product of perturbed units. -/
theorem prod_add_sqzero {R : Type*} [CommRing R] (ε : R) (hε : ε ^ 2 = 0)
    (x y xi : ℕ → R) (hx : ∀ i, x i * xi i = 1) (n : ℕ) :
    ∏ i ∈ range n, (x i + ε * y i) =
      (∏ i ∈ range n, x i) * (1 + ε * ∑ i ∈ range n, y i * xi i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ, ih]
    linear_combination (-((∏ i ∈ range n, x i) * ε * y n)) * hx n +
      ((∏ i ∈ range n, x i) * (∑ i ∈ range n, y i * xi i) * y n) * hε

/-- Geometric orthogonality with unit cancellation. -/
theorem geom_sum_eq_zero {R : Type*} [CommRing R] (ζ : R) (n : ℕ) (hn : ζ ^ n = 1)
    (hu : IsUnit (1 - ζ)) : ∑ j ∈ range n, ζ ^ j = 0 := by
  have h := mul_neg_geom_sum ζ n
  rw [hn, sub_self] at h
  exact hu.mul_right_eq_zero.mp h

variable (p : ℕ) [hp : Fact p.Prime]

instance neZero_sq : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩

/-- Reduction modulo `p`. -/
def red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

lemma red_val (x : ZMod (p ^ 2)) : red p x = ((x.val : ℕ) : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

omit hp in
lemma p_sq_zero : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

/-- The kernel of reduction is `p · ZMod (p²)`. -/
theorem ker_red (x : ZMod (p ^ 2)) (hx : red p x = 0) : ∃ k : ℕ, x = (p : ZMod (p ^ 2)) * k := by
  rw [red_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]

/-- The kernel of reduction is square-zero. -/
theorem ker_mul (x y : ZMod (p ^ 2)) (hx : red p x = 0) (hy : red p y = 0) : x * y = 0 := by
  obtain ⟨k, rfl⟩ := ker_red p x hx
  obtain ⟨l, rfl⟩ := ker_red p y hy
  linear_combination ((k : ZMod (p ^ 2)) * l) * p_sq_zero p

/-- Residue-unit lifting. -/
theorem isUnit_of_red_ne_zero (x : ZMod (p ^ 2)) (hx : red p x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hd
  apply hx
  rw [red_val, ZMod.natCast_eq_zero_iff]
  exact hd

/-- `τ(u) = u^p` depends only on the residue of `u`. -/
theorem tau_congr (u u' : ZMod (p ^ 2)) (h : red p u = red p u') : u ^ p = u' ^ p := by
  obtain ⟨k, hk⟩ := ker_red p (u' - u) (by rw [map_sub, h, sub_self])
  have hu' : u' = u + (p : ZMod (p ^ 2)) * k := by rw [← hk]; ring
  rw [hu', MidArith.pow_p_add_p_mul p hp.out.pos (p_sq_zero p) u k]

/-- `τ(u)` reduces to the residue of `u`. -/
theorem red_tau (u : ZMod (p ^ 2)) : red p (u ^ p) = red p u := by
  rw [map_pow, ZMod.pow_card]

/-- `τ(u)^(p-1) = 1` for a unit residue. -/
theorem tau_pow_sub_one (u : ZMod (p ^ 2)) (hu : red p u ≠ 0) : (u ^ p) ^ (p - 1) = 1 := by
  have hf : red p (u ^ (p - 1)) = 1 := by rw [map_pow]; exact ZMod.pow_card_sub_one_eq_one hu
  obtain ⟨k, hk⟩ := ker_red p (u ^ (p - 1) - 1) (by rw [map_sub, hf, map_one, sub_self])
  have h1 : u ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * k := by rw [← hk]; ring
  rw [← pow_mul, mul_comm, pow_mul, h1, MidArith.pow_p_add_p_mul p hp.out.pos (p_sq_zero p),
    one_pow]

/-- Sign lifting in `ZMod (p²)`: if `u` reduces to `±1` then `3u - u³ = ±2`. -/
theorem sign_lift_zmod (u s : ZMod (p ^ 2)) (hs : s ^ 2 = 1) (h : red p u = red p s) :
    3 * u - u ^ 3 = 2 * s := by
  have h0 : red p (u - s) = 0 := by rw [map_sub, h, sub_self]
  apply sign_lift u s hs
  rw [sq (u - s)]
  exact ker_mul p _ _ h0 h0

end A181553.H4.SqZero
end
section
namespace A181553.H4.Blocks

open Finset MidArith SqZero

variable (p : ℕ) [hp : Fact p.Prime]

/-- Reciprocal pairing: `H_{p-1} = 0` in `ZMod p` for odd `p`. -/
theorem harm_p_sub_one (hp2 : p ≠ 2) : harm p (p - 1) = 0 := by
  have hrefl := Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ZMod p)⁻¹) (p - 1)
  beta_reduce at hrefl
  have hneg : ∑ j ∈ range (p - 1), ((p - 1 - 1 - j + 1 : ℕ) : ZMod p)⁻¹ = -harm p (p - 1) := by
    rw [harm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : ((p - 1 - 1 - j + 1 : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have e : p - 1 - 1 - j + 1 = p - (j + 1) := by omega
      rw [e, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [this, inv_neg]
  have hself : harm p (p - 1) = -harm p (p - 1) := by rw [← hneg, hrefl, harm]
  have h2 : (2 : ZMod p) * harm p (p - 1) = 0 := by linear_combination hself
  have hp3 : 2 < p := by have := hp.out.two_le; omega
  have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by norm_num) hp3
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast h2ne)

/-- Harmonic sum in `ZMod (p²)`. -/
noncomputable def harm2 (r : ℕ) : ZMod (p ^ 2) := ∑ i ∈ range r, ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹

lemma isUnit_natCast {n : ℕ} (h0 : 0 < n) (hn : n < p) : IsUnit ((n : ℕ) : ZMod (p ^ 2)) := by
  apply isUnit_of_red_ne_zero
  rw [map_natCast]
  exact natCast_ne_zero_of_lt p h0 hn

lemma natCast_mul_inv {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    ((n : ℕ) : ZMod (p ^ 2)) * ((n : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_natCast p h0 hn)

lemma red_natCast_inv {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    red p (((n : ℕ) : ZMod (p ^ 2))⁻¹) = ((n : ℕ) : ZMod p)⁻¹ := by
  have h := congrArg (red p) (natCast_mul_inv p h0 hn)
  rw [map_mul, map_one, map_natCast] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem red_harm2 {r : ℕ} (hr : r < p) : red p (harm2 p r) = harm p r := by
  rw [harm2, harm, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact red_natCast_inv p (by omega) (by omega)

/-- First-order product expansion, with units required only on the range. -/
theorem prod_add_sqzero' {R : Type*} [CommRing R] (ε : R) (hε : ε ^ 2 = 0)
    (x y xi : ℕ → R) (n : ℕ) (hx : ∀ i < n, x i * xi i = 1) :
    ∏ i ∈ range n, (x i + ε * y i) =
      (∏ i ∈ range n, x i) * (1 + ε * ∑ i ∈ range n, y i * xi i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ, ih (fun i hi => hx i (by omega))]
    linear_combination (-((∏ i ∈ range n, x i) * ε * y n)) * hx n (by omega) +
      ((∏ i ∈ range n, x i) * (∑ i ∈ range n, y i * xi i) * y n) * hε

/-- Partial unit block: `∏_{i=1}^r (i + pA) = r! (1 + p A H_r)` in `ZMod (p²)`, `r < p`. -/
theorem unit_block (A : ZMod (p ^ 2)) {r : ℕ} (hr : r < p) :
    ∏ i ∈ range r, (((i + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * A) =
      ((Nat.factorial r : ℕ) : ZMod (p ^ 2)) * (1 + (p : ZMod (p ^ 2)) * A * harm2 p r) := by
  have h := prod_add_sqzero' (p : ZMod (p ^ 2)) (p_sq_zero p)
    (fun i => ((i + 1 : ℕ) : ZMod (p ^ 2))) (fun _ => A)
    (fun i => ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) r
    (fun i hi => natCast_mul_inv p (by omega) (by omega))
  beta_reduce at h
  have hf : (∏ i ∈ range r, ((i + 1 : ℕ) : ZMod (p ^ 2))) = ((Nat.factorial r : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hs : ∑ i ∈ range r, A * ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹ = A * harm2 p r := by
    rw [harm2, Finset.mul_sum]
  rw [h, hf, hs]
  ring

/-- Full unit block: `∏_{i=1}^{p-1} (i + pA) = (p-1)!` in `ZMod (p²)`. -/
theorem full_block (hp2 : p ≠ 2) (A : ZMod (p ^ 2)) :
    ∏ i ∈ range (p - 1), (((i + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * A) =
      ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 2)) := by
  have hlt : p - 1 < p := Nat.sub_lt hp.out.pos one_pos
  rw [unit_block p A hlt]
  have hred : red p (harm2 p (p - 1)) = 0 := by
    rw [red_harm2 p hlt, harm_p_sub_one p hp2]
  obtain ⟨k, hk⟩ := ker_red p _ hred
  rw [hk]
  linear_combination ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 2)) * A * (k : ZMod (p ^ 2)) * p_sq_zero p

end A181553.H4.Blocks
end
section
namespace A181553.H4.NoBorrow

open Finset MidArith SqZero Blocks

variable (p : ℕ)

/-- The `j`-th full unit block `∏_{i=1}^{p-1} (pj + i)`. -/
def block (j : ℕ) : ℕ := ∏ i ∈ range (p - 1), (p * j + i + 1)

/-- The initial unit block `∏_{i=1}^{r} (pA + i)`. -/
def tail (A r : ℕ) : ℕ := ∏ i ∈ range r, (p * A + i + 1)

theorem tail_fact (A r : ℕ) : Nat.factorial (p * A + r) = Nat.factorial (p * A) * tail p A r := by
  induction r with
  | zero => simp [tail]
  | succ r ih =>
    rw [tail, prod_range_succ, ← tail, ← add_assoc, Nat.factorial_succ, ih]
    ring

theorem pA_fact (hp0 : 0 < p) (A : ℕ) :
    Nat.factorial (p * A) = p ^ A * Nat.factorial A * ∏ j ∈ range A, block p j := by
  induction A with
  | zero => simp
  | succ A ih =>
    have e : p * (A + 1) = p * A + (p - 1) + 1 := by
      rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel hp0]
    rw [e, Nat.factorial_succ (p * A + (p - 1)), tail_fact, ih, prod_range_succ, pow_succ,
      Nat.factorial_succ A, ← e]
    have : tail p A (p - 1) = block p A := rfl
    rw [this]
    ring

variable [hp : Fact p.Prime]

lemma isUnit_factorial {n : ℕ} (hn : n < p) : IsUnit ((Nat.factorial n : ℕ) : ZMod (p ^ 2)) := by
  apply isUnit_of_red_ne_zero
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
  omega

lemma block_cast (hp2 : p ≠ 2) (j : ℕ) :
    ((block p j : ℕ) : ZMod (p ^ 2)) = ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 2)) := by
  rw [block, Nat.cast_prod, ← full_block p hp2 (j : ZMod (p ^ 2))]
  refine prod_congr rfl fun i _ => ?_
  push_cast; ring

lemma tail_cast (A : ℕ) {r : ℕ} (hr : r < p) :
    ((tail p A r : ℕ) : ZMod (p ^ 2)) =
      ((Nat.factorial r : ℕ) : ZMod (p ^ 2)) * (1 + (p : ZMod (p ^ 2)) * (A : ZMod (p ^ 2)) * harm2 p r) := by
  rw [tail, Nat.cast_prod, ← unit_block p (A : ZMod (p ^ 2)) hr]
  refine prod_congr rfl fun i _ => ?_
  push_cast; ring

/-- The no-borrow two-digit binomial formula modulo `p²`. -/
theorem no_borrow (hp2 : p ≠ 2) (B c s e : ℕ) (hr : s + e < p) :
    ((Nat.choose (p * (B + c) + (s + e)) (p * B + s) : ℕ) : ZMod (p ^ 2)) *
        ((1 + (p : ZMod (p ^ 2)) * (B : ZMod (p ^ 2)) * harm2 p s) *
          (1 + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) * harm2 p e)) =
      ((Nat.choose (B + c) B : ℕ) : ZMod (p ^ 2)) * ((Nat.choose (s + e) s : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((B + c : ℕ) : ZMod (p ^ 2)) * harm2 p (s + e)) := by
  have hp0 : 0 < p := hp.out.pos
  have hk : p * B + s ≤ p * (B + c) + (s + e) :=
    Nat.add_le_add (Nat.mul_le_mul_left p (Nat.le_add_right B c)) (Nat.le_add_right s e)
  have hsub : p * (B + c) + (s + e) - (p * B + s) = p * c + e := Nat.sub_eq_of_eq_add (by ring)
  have hN := Nat.choose_mul_factorial_mul_factorial hk
  rw [hsub, tail_fact, tail_fact, tail_fact, pA_fact p hp0, pA_fact p hp0, pA_fact p hp0] at hN
  have hBc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right B c)
  rw [Nat.add_sub_cancel_left] at hBc
  have hse := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s e)
  rw [Nat.add_sub_cancel_left] at hse
  -- exact cancellation in `ℤ`
  have hNZ := congrArg (Nat.cast : ℕ → ℤ) hN
  have hBcZ := congrArg (Nat.cast : ℕ → ℤ) hBc
  push_cast at hNZ hBcZ
  have hpz : ((p : ℤ)) ^ (B + c) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have h1 : (p : ℤ) ^ (B + c) * (((Nat.choose (p * (B + c) + (s + e)) (p * B + s) : ℕ) : ℤ) * ((Nat.factorial B : ℕ) : ℤ) * ((Nat.factorial c : ℕ) : ℤ) *
        ((∏ j ∈ range B, ((block p j : ℕ) : ℤ)) * ((tail p B s : ℕ) : ℤ) * ((∏ j ∈ range c, ((block p j : ℕ) : ℤ)) * ((tail p c e : ℕ) : ℤ)))) =
      (p : ℤ) ^ (B + c) * (((Nat.factorial (B + c) : ℕ) : ℤ) * ((∏ j ∈ range (B + c), ((block p j : ℕ) : ℤ)) * ((tail p (B + c) (s + e) : ℕ) : ℤ))) := by
    linear_combination hNZ
  have h1' := mul_left_cancel₀ hpz h1
  have hfz : ((Nat.factorial B : ℕ) : ℤ) * ((Nat.factorial c : ℕ) : ℤ) ≠ 0 := by
    have h1 := Nat.factorial_pos B
    have h2 := Nat.factorial_pos c
    positivity
  have h2 : ((Nat.factorial B : ℕ) : ℤ) * ((Nat.factorial c : ℕ) : ℤ) * (((Nat.choose (p * (B + c) + (s + e)) (p * B + s) : ℕ) : ℤ) * ((∏ j ∈ range B, ((block p j : ℕ) : ℤ)) * ((tail p B s : ℕ) : ℤ) * ((∏ j ∈ range c, ((block p j : ℕ) : ℤ)) * ((tail p c e : ℕ) : ℤ)))) =
      ((Nat.factorial B : ℕ) : ℤ) * ((Nat.factorial c : ℕ) : ℤ) *
        (((Nat.choose (B + c) B : ℕ) : ℤ) * ((∏ j ∈ range (B + c), ((block p j : ℕ) : ℤ)) * ((tail p (B + c) (s + e) : ℕ) : ℤ))) := by
    linear_combination h1' - ((∏ j ∈ range (B + c), ((block p j : ℕ) : ℤ)) * ((tail p (B + c) (s + e) : ℕ) : ℤ)) * hBcZ
  have h3 := mul_left_cancel₀ hfz h2
  have h4 := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h3
  push_cast at h4
  rw [tail_cast p B (by omega), tail_cast p c (by omega), tail_cast p (B + c) hr] at h4
  simp only [block_cast p hp2, prod_const, card_range] at h4
  have hseZ := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hse
  push_cast at hseZ
  have hW : IsUnit (((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 2)) ^ (B + c) *
      ((Nat.factorial s : ℕ) : ZMod (p ^ 2)) * ((Nat.factorial e : ℕ) : ZMod (p ^ 2))) :=
    (((isUnit_factorial p (by omega)).pow _).mul (isUnit_factorial p (by omega))).mul
      (isUnit_factorial p (by omega))
  apply hW.mul_left_cancel
  linear_combination h4 - (((Nat.choose (B + c) B : ℕ) : ZMod (p ^ 2)) *
    ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 2)) ^ (B + c) *
    (1 + (p : ZMod (p ^ 2)) * ((B + c : ℕ) : ZMod (p ^ 2)) * harm2 p (s + e))) * hseZ

end A181553.H4.NoBorrow
end
end
section
/- Shared H4 endpoint definitions only; no theorem or assumption is introduced. -/
namespace A181553.H4
abbrev B (p : ℕ) := ZMod (p ^ 2)
abbrev Q6 (p : ℕ) := Finite.Quad (B p)
noncomputable def F (p : ℕ) := A181553.hyperPolyMod p ((4 : B p)⁻¹)
noncomputable def alpha (p : ℕ) : Q6 p :=
  algebraMap (B p) (Q6 p) ((2 : B p)⁻¹) -
    10 * (⟨0, 1⟩ : Q6 p) * algebraMap (B p) (Q6 p) (((7 : B p)⁻¹) ^ 2)
noncomputable def beta (p : ℕ) : B p := (2 : B p)⁻¹

def TransferClaim (p : ℕ) : Prop :=
  Polynomial.aeval (alpha p) (F p) =
    (jacobiSym 7 p : Q6 p) * Polynomial.aeval (algebraMap (B p) (Q6 p) (beta p)) (F p)

def MidpointClaim (p : ℕ) (x : ℤ) : Prop :=
  ((F p).eval (beta p)) ^ 2 = ((4 * x ^ 2 - 2 * (p : ℤ) : ℤ) : B p)
end A181553.H4
section
namespace A181553.H4.MidBinom

open Finset MidArith SqZero Blocks

/-- `(∏_{i<j} (2i+1)) · 2^j · j! = (2j)!`. -/
theorem odd_prod (j : ℕ) :
    (∏ i ∈ range j, (2 * i + 1)) * 2 ^ j * Nat.factorial j = Nat.factorial (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, pow_succ, show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j, ← ih]
    ring

variable (p : ℕ) [hp : Fact p.Prime]

/-- Odd harmonic sum `O_j = ∑_{i<j} 1/(2i+1)` in `ZMod (p²)`. -/
noncomputable def oddHarm2 (j : ℕ) : ZMod (p ^ 2) :=
  ∑ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod (p ^ 2))⁻¹

/-- Odd harmonic sum in `ZMod p`. -/
def oddHarm (j : ℕ) : ZMod p := ∑ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod p)⁻¹

theorem red_oddHarm2 {j : ℕ} (hj : 2 * j < p + 1) : red p (oddHarm2 p j) = oddHarm p j := by
  rw [oddHarm2, oddHarm, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact red_natCast_inv p (by omega) (by omega)

/-- `2 O_j = 2 H_{2j} - H_j` in `ZMod p`, for `2j < p`. -/
theorem two_oddHarm : ∀ j, 2 * j < p → 2 * oddHarm p j = 2 * harm p (2 * j) - harm p j := by
  intro j
  induction j with
  | zero => intro _; simp [oddHarm, harm]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    rw [oddHarm, sum_range_succ, ← oddHarm, show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
      harm_succ p (2 * j + 1), harm_succ p (2 * j), harm_succ p j]
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt p (by omega) (by omega)
    have h2' : (2 : ZMod p) ≠ 0 := by exact_mod_cast h2
    have hv' : ((2 * j + 1 + 1 : ℕ) : ZMod p) = 2 * ((j + 1 : ℕ) : ZMod p) := by push_cast; ring
    have key1 : 2 * ((2 * j + 1 + 1 : ℕ) : ZMod p)⁻¹ = ((j + 1 : ℕ) : ZMod p)⁻¹ := by
      rw [hv', mul_inv, ← mul_assoc, mul_inv_cancel₀ h2', one_mul]
    linear_combination ih' - key1

/-- Midpoint binomial expansion: `C(d,j) 4^j (j!)² = (-1)^j (2j)! (1 - p O_j)` mod `p²`. -/
theorem choose_half_expansion (d : ℕ) (hpd : p = 2 * d + 1) (j : ℕ) (hj : j ≤ d) :
    ((d.choose j : ℕ) : ZMod (p ^ 2)) * 4 ^ j * ((Nat.factorial j : ℕ) : ZMod (p ^ 2)) ^ 2 =
      (-1) ^ j * ((Nat.factorial (2 * j) : ℕ) : ZMod (p ^ 2)) *
        (1 - (p : ZMod (p ^ 2)) * oddHarm2 p j) := by
  have hpc : ((p : ℕ) : ZMod (p ^ 2)) = ((2 * d + 1 : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hpd
  push_cast at hpc
  have hdesc : ((d.choose j : ℕ) : ZMod (p ^ 2)) * ((Nat.factorial j : ℕ) : ZMod (p ^ 2)) =
      ∏ i ∈ range j, ((d - i : ℕ) : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hfac : ∀ i ∈ range j, (2 : ZMod (p ^ 2)) * ((d - i : ℕ) : ZMod (p ^ 2)) =
      -((2 * i + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination -hpc
  have hprod2 : (2 : ZMod (p ^ 2)) ^ j * ∏ i ∈ range j, ((d - i : ℕ) : ZMod (p ^ 2)) =
      ∏ i ∈ range j, (-((2 * i + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * 1) := by
    rw [show (2 : ZMod (p ^ 2)) ^ j = ∏ _i ∈ range j, (2 : ZMod (p ^ 2)) by
      rw [prod_const, card_range], ← prod_mul_distrib]
    exact prod_congr rfl hfac
  have hfo := prod_add_sqzero' (p : ZMod (p ^ 2)) (p_sq_zero p)
    (fun i => -((2 * i + 1 : ℕ) : ZMod (p ^ 2))) (fun _ => 1)
    (fun i => -((2 * i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) j
    (fun i hi => by
      rw [neg_mul_neg]
      exact natCast_mul_inv p (by omega) (by omega))
  beta_reduce at hfo
  have hneg : ∏ i ∈ range j, -((2 * i + 1 : ℕ) : ZMod (p ^ 2)) =
      (-1) ^ j * ∏ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod (p ^ 2)) := by
    rw [show (∏ i ∈ range j, -((2 * i + 1 : ℕ) : ZMod (p ^ 2))) =
        ∏ i ∈ range j, ((-1) * ((2 * i + 1 : ℕ) : ZMod (p ^ 2))) from
        prod_congr rfl (fun i _ => by ring), prod_mul_distrib, prod_const, card_range]
  have hsum : ∑ i ∈ range j, 1 * -((2 * i + 1 : ℕ) : ZMod (p ^ 2))⁻¹ = -oddHarm2 p j := by
    rw [oddHarm2, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hodd : (∏ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod (p ^ 2))) * 2 ^ j *
      ((Nat.factorial j : ℕ) : ZMod (p ^ 2)) = ((Nat.factorial (2 * j) : ℕ) : ZMod (p ^ 2)) := by
    rw [← odd_prod j]
    push_cast; ring
  have h4 : (4 : ZMod (p ^ 2)) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  rw [h4]
  calc ((d.choose j : ℕ) : ZMod (p ^ 2)) * (2 ^ j * 2 ^ j) *
        ((Nat.factorial j : ℕ) : ZMod (p ^ 2)) ^ 2
      = (2 ^ j * (((d.choose j : ℕ) : ZMod (p ^ 2)) * ((Nat.factorial j : ℕ) : ZMod (p ^ 2)))) *
          (2 ^ j * ((Nat.factorial j : ℕ) : ZMod (p ^ 2))) := by ring
    _ = (∏ i ∈ range j, (-((2 * i + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * 1)) *
          (2 ^ j * ((Nat.factorial j : ℕ) : ZMod (p ^ 2))) := by rw [hdesc, hprod2]
    _ = ((-1) ^ j * ∏ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod (p ^ 2))) *
          (1 + (p : ZMod (p ^ 2)) * -oddHarm2 p j) *
          (2 ^ j * ((Nat.factorial j : ℕ) : ZMod (p ^ 2))) := by rw [hfo, hneg, hsum]
    _ = (-1) ^ j * ((∏ i ∈ range j, ((2 * i + 1 : ℕ) : ZMod (p ^ 2))) * 2 ^ j *
          ((Nat.factorial j : ℕ) : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2)) * oddHarm2 p j) := by
      ring
    _ = _ := by rw [hodd]

end A181553.H4.MidBinom
end
section
namespace A181553.H4.MidInterp

open Finset Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The parameter polynomial `Q`. -/
noncomputable def Q : (ZMod (p ^ 2))[X] :=
  ∑ k ∈ range p, C ((((Nat.factorial k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 * ((2 : ZMod (p ^ 2))⁻¹) ^ k) *
    (ascPochhammer (ZMod (p ^ 2)) k * (ascPochhammer (ZMod (p ^ 2)) k).comp (1 - X))

omit hp in
theorem Q_eval (α : ZMod (p ^ 2)) :
    (Q p).eval α = (A181553.hyperPolyMod p α).eval ((2 : ZMod (p ^ 2))⁻¹) := by
  simp only [Q, A181553.hyperPolyMod, A181553.hyperCoeffMod, eval_finsetSum, eval_mul, eval_C,
    eval_comp, eval_sub, eval_one, eval_X, eval_pow]
  refine sum_congr rfl fun k _ => ?_
  ring

omit hp in
theorem Q_symm (α : ZMod (p ^ 2)) : (Q p).eval (1 - α) = (Q p).eval α := by
  simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X,
    sub_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma four_mul_inv (hp5 : 5 ≤ p) : (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹ = 1 := by
  have h := Blocks.natCast_mul_inv p (n := 4) (by norm_num) (by omega)
  exact_mod_cast h

omit hp in
/-- Two-node first-order interpolation in the parameter. -/
theorem Q_taylor (x : ZMod (p ^ 2)) :
    (Q p).eval (x + (p : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹) =
      (Q p).eval x + (4 : ZMod (p ^ 2))⁻¹ * ((Q p).eval (x + p) - (Q p).eval x) := by
  have hsq : ((p : ZMod (p ^ 2))) ^ 2 = 0 := SqZero.p_sq_zero p
  have h1 := eval_add_of_sq_eq_zero (Q p) x ((p : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹)
    (by rw [mul_pow, hsq, zero_mul])
  have h2 := eval_add_of_sq_eq_zero (Q p) x (p : ZMod (p ^ 2)) hsq
  rw [h1, h2]
  ring

/-- Midpoint interpolation: `4 F(β) = 3 Q(-2a) + Q(-2b)` for `p = 8a+1` or `p = 8a+3`. -/
theorem four_F_beta (hp5 : 5 ≤ p) (a b : ℕ) (hab : p = 2 * (a + b) + 1)
    (h8 : p = 8 * a + 1 ∨ p = 8 * a + 3) :
    4 * (F p).eval (beta p) =
      3 * (Q p).eval (-(2 * (a : ZMod (p ^ 2)))) + (Q p).eval (-(2 * (b : ZMod (p ^ 2)))) := by
  have h4 := four_mul_inv p hp5
  have hpab : (p : ZMod (p ^ 2)) = 2 * ((a : ZMod (p ^ 2)) + b) + 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hab
    push_cast at this; exact this
  have hFQ : (F p).eval (beta p) = (Q p).eval ((4 : ZMod (p ^ 2))⁻¹) := by
    rw [Q_eval]; rfl
  -- the evaluation point is `-2a + p/4` (directly, or after reflection `A ↦ 1 - A`)
  have hpt : (Q p).eval ((4 : ZMod (p ^ 2))⁻¹) =
      (Q p).eval (-(2 * (a : ZMod (p ^ 2))) + (p : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹) := by
    rcases h8 with h8 | h8
    · have hp8 : (p : ZMod (p ^ 2)) = 8 * (a : ZMod (p ^ 2)) + 1 := by
        have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h8
        push_cast at this; exact this
      congr 1
      rw [hp8]
      linear_combination (-2 * (a : ZMod (p ^ 2))) * h4
    · have hp8 : (p : ZMod (p ^ 2)) = 8 * (a : ZMod (p ^ 2)) + 3 := by
        have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h8
        push_cast at this; exact this
      rw [← Q_symm p ((4 : ZMod (p ^ 2))⁻¹)]
      congr 1
      rw [hp8]
      linear_combination (-(1 + 2 * (a : ZMod (p ^ 2)))) * h4
  have hnode : (Q p).eval (-(2 * (a : ZMod (p ^ 2))) + p) = (Q p).eval (-(2 * (b : ZMod (p ^ 2)))) := by
    rw [← Q_symm p (-(2 * (b : ZMod (p ^ 2))))]
    congr 1
    rw [hpab]; ring
  rw [hFQ, hpt, Q_taylor, hnode]
  linear_combination ((Q p).eval (-(2 * (b : ZMod (p ^ 2)))) - (Q p).eval (-(2 * (a : ZMod (p ^ 2))))) * h4

end A181553.H4.MidInterp
end
section
namespace A181553.H4.MidLegendre

open Finset Polynomial
open scoped Nat

private theorem central_sum {R : Type*} [CommRing R] (u : R) (hu : 2 * u = 1) (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), (-u) ^ k * ((2 * j).choose k : R) *
        ((2 * j + k).choose k : R) =
      (-1 : R) ^ j * ((2 * j).choose j : R) * (u * u) ^ j := by
  let n := 2 * j
  let P : R[X] := (1 + X) ^ n * (1 + C (-u) * (1 + X)) ^ n
  have h₁ : P.coeff n = ∑ k ∈ range (n + 1), (-u) ^ k * (n.choose k : R) *
      ((n + k).choose k : R) := by
    dsimp only [P]
    rw [show (1 + C (-u) * (1 + X) : R[X]) = C (-u) * (1 + X) + 1 by ac_rfl,
      add_pow (C (-u) * (1 + X) : R[X]) 1, Finset.mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [one_pow, mul_one, mul_pow, ← C_pow, ← map_natCast (C (R := R))]
    rw [show (1 + X : R[X]) ^ n * (C ((-u) ^ k) * (1 + X) ^ k * C (n.choose k : R)) =
        C ((-u) ^ k * (n.choose k : R)) * (1 + X) ^ (n + k) by
          rw [map_mul, pow_add]; ac_rfl,
      coeff_C_mul, coeff_one_add_X_pow, Nat.choose_symm_add]
  have h₂ : P = C (u ^ n) * (1 + C (-1) * X ^ 2) ^ n := by
    have hC := congrArg (C (R := R)) hu
    simp only [map_mul, map_one, map_ofNat] at hC
    dsimp only [P]
    rw [map_pow, ← mul_pow, ← mul_pow]
    congr 1
    simp only [map_neg, map_one]
    linear_combination (-1 - X) * hC
  have hn : n = 2 * j := rfl
  rw [← h₁, h₂, coeff_C_mul,
    add_comm (1 : R[X]) (C (-1) * X ^ 2), add_pow (C (-1) * X ^ 2 : R[X]) 1, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_pow, ← map_natCast (C (R := R))]
  have ht (k : ℕ) : ((C ((-1 : R) ^ k) * (X : R[X]) ^ (2 * k)) * C (n.choose k : R)).coeff n =
      if k = j then (-1 : R) ^ k * (n.choose k : R) else 0 := by
    rw [mul_right_comm, ← map_mul, coeff_C_mul, coeff_X_pow, hn]
    split_ifs <;> simp_all
  simp_rw [← pow_mul, ht]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, hn, pow_mul]; ring
  · intro k _ hk; rw [if_neg hk]
  · intro hj; exact False.elim (hj (mem_range.mpr (by dsimp [n]; omega)))

theorem midpoint_value (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (j : ℕ)
    (hj : 2 * j < p) :
    (MidInterp.Q p).eval (-(2 * (j : B p))) =
      (-1 : B p) ^ j * ((2 * j).choose j : ℕ) * ((4 : B p)⁻¹) ^ j := by
  let n := 2 * j
  let u : B p := (2 : B p)⁻¹
  have hu : 2 * u = 1 := Blocks.natCast_mul_inv p (n := 2) (by decide) (by omega)
  have hu4 : u * u = (4 : B p)⁻¹ := by
    have hf := MidInterp.four_mul_inv p hp5
    have hh : (4 : B p) * (u * u) = 1 := by linear_combination (2 * u + 1) * hu
    linear_combination ((4 : B p)⁻¹) * hh - (u * u) * hf
  have hcast : (n : B p) = 2 * (j : B p) := by simp [n]
  rw [← hcast]
  have he (k : ℕ) (hk : k < p) :
      (((k ! : ℕ) : B p)⁻¹ ^ 2 * u ^ k) *
        ((ascPochhammer (B p) k).eval (-(n : B p)) *
         (ascPochhammer (B p) k).eval (1 - -(n : B p))) =
        (-u) ^ k * (n.choose k : ℕ) * ((n + k).choose k : ℕ) := by
    have hf : ((k ! : ℕ) : B p) * ((k ! : ℕ) : B p)⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one (k !) ((hp.out.coprime_factorial_of_lt hk).symm.pow_right 2)
    have hn : (ascPochhammer (B p) k).eval (1 - -(n : B p)) =
        ((k ! : ℕ) : B p) * ((n + k).choose k : ℕ) := by
      rw [sub_neg_eq_add, add_comm, ← Nat.cast_succ, ← Nat.cast_ascFactorial,
        Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [A181553.ascPochhammer_eval_neg_nat, hn]
    calc _ = ((((k ! : ℕ) : B p) * ((k ! : ℕ) : B p)⁻¹) ^ 2) *
      ((-u) ^ k * (n.choose k : ℕ) * ((n + k).choose k : ℕ)) := by rw [neg_pow]; ring
         _ = _ := by rw [hf, one_pow, one_mul]
  simp only [MidInterp.Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X]
  calc
    _ = ∑ k ∈ range p, (-u) ^ k * (n.choose k : ℕ) * ((n + k).choose k : ℕ) :=
      sum_congr rfl fun k hk ↦ he k (mem_range.mp hk)
    _ = ∑ k ∈ range (n + 1), (-u) ^ k * (n.choose k : ℕ) * ((n + k).choose k : ℕ) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      simp only [mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, mul_zero, zero_mul]
    _ = _ := by rw [central_sum u hu j, hu4]

end A181553.H4.MidLegendre
end
section
namespace A181553.H4.MidExpansion

open Polynomial MidArith SqZero Blocks MidBinom
open scoped Nat

variable (p : ℕ) [hp : Fact p.Prime]

theorem first_order {u v : B p} (h : red p u = red p v) :
    (p : B p) * u = (p : B p) * v := by
  obtain ⟨k,hk⟩ := ker_red p (u-v) (by rw [map_sub, h, sub_self])
  linear_combination (p : B p) * hk + (k : B p) * p_sq_zero p

theorem choose_unit {d j : ℕ} (hd : d < p) (hj : j ≤ d) :
    IsUnit (d.choose j : B p) := by
  have he := congrArg (Nat.cast : ℕ → B p) (Nat.choose_mul_factorial_mul_factorial hj)
  push_cast at he
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
    (he ▸ NoBorrow.isUnit_factorial p hd))

theorem midpoint_value_eq (hp5 : 5 ≤ p) (d : ℕ) (hd : p = 2*d+1) (j : ℕ)
    (hj : j ≤ d) :
    (MidInterp.Q p).eval (-(2 * (j : B p))) =
      (d.choose j : B p) * (1 + (p : B p) * oddHarm2 p j) := by
  let w : B p := (4 : B p)^j * ((j ! : ℕ) : B p)^2
  have hu : IsUnit w :=
    ((Blocks.isUnit_natCast p (n := 4) (by decide) (by omega)).pow _).mul
      ((NoBorrow.isUnit_factorial p (by omega : j < p)).pow _)
  have h := choose_half_expansion p d hd j hj
  have hfac := congrArg (Nat.cast : ℕ → B p)
    (Nat.choose_mul_factorial_mul_factorial (n := 2*j) (k := j) (by omega))
  rw [show 2*j-j = j by omega] at hfac
  push_cast at hfac
  have h4 : (4 : B p) ^ j * (4 : B p)⁻¹ ^ j = 1 := by
    rw [← mul_pow, MidInterp.four_mul_inv p hp5, one_pow]
  rw [MidLegendre.midpoint_value p hp5 j (by omega)]
  apply hu.mul_left_cancel
  dsimp only [w]
  have he : (4 : B p)^j * ((j ! : ℕ) : B p)^2 *
      ((-1 : B p)^j * ((2*j).choose j : B p) * (4 : B p)⁻¹^j) =
      (-1 : B p)^j * (((2*j)! : ℕ) : B p) := by
    linear_combination (((j ! : ℕ) : B p)^2 * (-1 : B p)^j * ((2*j).choose j : B p)) * h4 +
      (-1 : B p)^j * hfac
  rw [he]
  linear_combination -(1 + (p : B p) * oddHarm2 p j) * h +
    ((-1 : B p)^j * (((2*j)! : ℕ) : B p) * oddHarm2 p j ^ 2) * p_sq_zero p

noncomputable def H (a b d : ℕ) : B p :=
  (harm2 p a + 3 * harm2 p b - 4 * harm2 p d) * (8 : B p)⁻¹

theorem midpoint_expansion (hp11 : 11 ≤ p) (a b : ℕ) (hpd : p = 2*(a+b)+1)
    (h8 : p = 8*a+1 ∨ p = 8*a+3) :
    (F p).eval (beta p) =
      ((a+b).choose a : B p) * (1 + (p : B p) * H p a b (a+b)) := by
  let d := a+b
  let C : B p := (d.choose a : B p)
  have hC : (d.choose b : B p) = C := by
    dsimp [C]
    rw [← Nat.choose_symm (n := d) (k := a) (by omega), show d-a=b by omega]
  have h := MidInterp.four_F_beta p (by omega) a b hpd h8
  rw [midpoint_value_eq p (by omega) d hpd a (by omega),
    midpoint_value_eq p (by omega) d hpd b (by omega), hC] at h
  change 4 * (F p).eval (beta p) =
    3 * (C * (1 + (p : B p) * oddHarm2 p a)) + C * (1 + (p : B p) * oddHarm2 p b) at h
  have ha := two_oddHarm p a (by omega)
  have hb := two_oddHarm p b (by omega)
  have h₁ := harm_reflection p d hpd a (by omega)
  have h₂ := harm_reflection p d hpd b (by omega)
  rw [show d-a=b by omega] at h₁
  rw [show d-b=a by omega] at h₂
  have hu := Blocks.natCast_mul_inv p (n := 8) (by decide) (by omega)
  norm_num at hu
  have hr8 := congrArg (red p) hu
  simp only [map_mul, map_one, map_ofNat] at hr8
  have hr : (p : B p) * (3 * oddHarm2 p a + oddHarm2 p b) =
      (p : B p) * (4 * H p a b d) := by
    apply first_order
    simp only [H, map_add, map_sub, map_mul, map_ofNat, red_harm2 p (show a < p by omega),
      red_harm2 p (show b < p by omega), red_harm2 p (show d < p by omega),
      red_oddHarm2 p (show 2*a < p+1 by omega), red_oddHarm2 p (show 2*b < p+1 by omega)]
    apply mul_left_cancel₀ (show (8 : ZMod p) ≠ 0 from fun h ↦ by rw [h, zero_mul] at hr8; exact zero_ne_one hr8)
    linear_combination 12 * ha + 4 * hb + 12 * h₁ + 4 * h₂ -
      4 * (harm p a + 3*harm p b-4*harm p d) * hr8
  have h4 : IsUnit (4 : B p) := Blocks.isUnit_natCast p (n := 4) (by decide) (by omega)
  apply h4.mul_left_cancel
  change 4 * (F p).eval (beta p) = 4 * (C * (1 + (p : B p) * H p a b d))
  linear_combination h + C * hr

theorem no_borrow_expanded (hp2 : p ≠ 2) (B' c s e : ℕ) (hr : s+e < p) :
    ((p*(B'+c)+(s+e)).choose (p*B'+s) : B p) =
      ((B'+c).choose B' : B p) * ((s+e).choose s : B p) *
        (1 + (p : B p) * ((B'+c : ℕ) * harm2 p (s+e) -
          (B' : B p) * harm2 p s - (c : B p) * harm2 p e)) := by
  have h := NoBorrow.no_borrow p hp2 B' c s e hr
  let v : B p := (B' : B p)*harm2 p s + (c : B p)*harm2 p e
  have he : (1 + (p : B p) * (B' : B p) * harm2 p s) *
        (1 + (p : B p) * (c : B p) * harm2 p e) * (1 - (p : B p) * v) = 1 := by
    dsimp [v]
    ring_nf
    simp [p_sq_zero p, show (p : B p)^3 = 0 by rw [pow_succ, p_sq_zero, zero_mul]]
  have hsq := p_sq_zero p
  linear_combination (1 - (p : B p) * v) * h -
    ((p*(B'+c)+(s+e)).choose (p*B'+s) : B p) * he -
    ((B'+c).choose B' : B p) * ((s+e).choose s : B p) *
      ((B'+c : ℕ) : B p) * harm2 p (s+e) * v * hsq

end A181553.H4.MidExpansion
end
section
namespace A181553.H4.MidComparison

open Polynomial MidArith SqZero Blocks MidExpansion

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
private theorem choose_prev {d k : ℕ} (hd : 0 < d) :
    (d : B p) * ((d-1).choose k : B p) = ((d-k : ℕ) : B p) * (d.choose k : B p) := by
  have h := Nat.choose_mul_succ_eq (d-1) k
  rw [show d-1+1=d by omega] at h
  have h' := congrArg (Nat.cast : ℕ → B p) h
  simpa only [Nat.cast_mul, mul_comm] using h'

private theorem shift_choose (hp2 : p ≠ 2) {r k : ℕ} (hk : k ≤ r) (hr : r < p) :
    ((p+r).choose k : B p) =
      (r.choose k : B p) * (1 + (p : B p) * (harm2 p r - harm2 p (r-k))) := by
  have h := no_borrow_expanded p hp2 0 1 k (r-k) (by omega)
  rw [show k+(r-k)=r by omega] at h
  simpa using h

private theorem weighted_prev {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    (n : ZMod p) * harm p (n-1) = (n : ZMod p) * harm p n - 1 := by
  have h := harm_succ p (n-1)
  rw [show n-1+1=n by omega] at h
  rw [h, mul_add, mul_inv_cancel₀ (natCast_ne_zero_of_lt p h0 hn)]
  ring

private theorem red_H (hp11 : 11 ≤ p) {a b d : ℕ} (ha : a < p) (hb : b < p) (hd : d < p) :
    (8 : ZMod p) * red p (H p a b d) = harm p a + 3*harm p b - 4*harm p d := by
  have h := congrArg (red p) (Blocks.natCast_mul_inv p (n := 8) (by decide) (by omega))
  norm_num at h
  simp only [map_ofNat] at h
  rw [H, map_mul, map_sub, map_add, map_mul, map_mul, map_ofNat, map_ofNat,
    red_harm2 p ha, red_harm2 p hb, red_harm2 p hd]
  linear_combination (harm p a + 3*harm p b - 4*harm p d) * h

theorem comparison_one (hp11 : 11 ≤ p) (a : ℕ) (hp8 : p = 8*a+1) :
    ((8*a : ℕ) : B p) * (-1 : B p)^a *
      (3*((4*a).choose a : B p) - ((12*a).choose a : B p) -
        ((12*a).choose (3*a) : B p)) =
    2 * (-1 : B p)^(a+1) * (F p).eval (beta p) := by
  let b := 3*a
  let d := a+b
  let C : B p := (d.choose a : B p)
  let W : B p := (b : B p) * (harm2 p (d-1) - harm2 p (b-1)) +
    (a : B p) * (harm2 p (d-1) - harm2 p (a-1))
  have hp2 : p ≠ 2 := by omega
  have hd : p = 2*d+1 := by dsimp [d,b]; omega
  have hd4 : d = 4*a := by dsimp [d,b]; omega
  have h12 : 12*a = p+(d-1) := by omega
  have hCab : (d.choose b : B p) = C := by
    dsimp [C]
    rw [← Nat.choose_symm (n := d) (k := a) (by omega), show d-a=b by omega]
  have hF := midpoint_expansion p hp11 a b hd (Or.inl hp8)
  change (F p).eval (beta p) = C * (1 + (p : B p) * H p a b d) at hF
  have hA := choose_prev p (d := d) (k := a) (by omega)
  have hB := choose_prev p (d := d) (k := b) (by omega)
  rw [show d-a=b by omega] at hA
  rw [show d-b=a by omega, hCab] at hB
  change (d : B p) * ((d-1).choose a : B p) = (b : B p)*C at hA
  have hS : (d : B p) * (((12*a).choose a : B p) + ((12*a).choose b : B p)) =
      C * ((d : B p) + (p : B p)*W) := by
    rw [h12, shift_choose p hp2 (k := a) (by omega) (by omega),
      shift_choose p hp2 (k := b) (by omega) (by omega),
      show d-1-a=b-1 by omega, show d-1-b=a-1 by omega]
    have hdC : (d : B p) = (a : B p)+(b : B p) := Nat.cast_add _ _
    dsimp only [W]
    linear_combination (1 + (p : B p)*(harm2 p (d-1)-harm2 p (b-1)))*hA +
      (1 + (p : B p)*(harm2 p (d-1)-harm2 p (a-1)))*hB - C*hdC
  have hW : (p : B p) * (2*(d : B p) + W + 2*(d : B p)*H p a b d) = 0 := by
    rw [← mul_zero (p : B p)]
    apply first_order
    have ha := weighted_prev p (n := a) (by omega) (by omega)
    have hb := weighted_prev p (n := b) (by omega) (by omega)
    have hw := weighted_prev p (n := d) (by omega) (by omega)
    have hh := red_H p hp11 (a := a) (b := b) (d := d) (by omega) (by omega) (by omega)
    have hda : (d : ZMod p) = (a : ZMod p)+(b : ZMod p) := Nat.cast_add _ _
    have hd4' : (d : ZMod p) = 4*(a : ZMod p) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod p) hd4
    have hb3 : (b : ZMod p) = 3*(a : ZMod p) := Nat.cast_mul _ _
    have hp' : 2*(d : ZMod p)+1=0 := by
      have he := congrArg (Nat.cast : ℕ → ZMod p) hd
      simpa using he.symm
    let H' := red p (H p a b d)
    change 8 * H' = _ at hh
    simp only [W, map_add, map_mul, map_sub, map_ofNat, map_natCast, map_zero,
      red_harm2 p (show d-1 < p by omega), red_harm2 p (show a-1 < p by omega),
      red_harm2 p (show b-1 < p by omega)]
    change 2*(d : ZMod p) + ((b : ZMod p)*(harm p (d-1)-harm p (b-1)) +
      (a : ZMod p)*(harm p (d-1)-harm p (a-1))) + 2*(d : ZMod p)*H' = 0
    linear_combination hw-ha-hb+hp' + (a : ZMod p)*hh +
      (2*H'+harm p d)*hd4' - harm p b*hb3 - harm p (d-1)*hda
  have h8c : ((8*a : ℕ) : B p) = (p : B p)-1 := by
    have he := congrArg (Nat.cast : ℕ → B p) hp8
    push_cast at he ⊢
    linear_combination -he
  have hU := Blocks.isUnit_natCast p (n := d) (by omega) (by omega)
  apply hU.mul_left_cancel
  rw [← hd4, h8c, hF, pow_succ (-1 : B p) a]
  change (d : B p) * (((p : B p)-1)*(-1 : B p)^a *
    (3*C - ((12*a).choose a : B p) - ((12*a).choose b : B p))) =
      (d : B p)*(2*((-1 : B p)^a * -1)*(C*(1+(p : B p)*H p a b d)))
  linear_combination -(p-1 : B p)*(-1 : B p)^a*hS +
    C*(-1 : B p)^a*hW - C*(-1 : B p)^a*W*p_sq_zero p

theorem comparison_three (hp11 : 11 ≤ p) (a : ℕ) (hp8 : p = 8*a+3) :
    let b := 3*a+1
    let d := a+b
    let m := p*a+b
    3*((p*d+d).choose m : B p) - ((p*(p+d)+(d-1)).choose m : B p) -
      ((p*(p+d)+(d-1)).choose (p*b+a) : B p) = 2*((F p).eval (beta p))^2 := by
  dsimp only
  let b := 3*a+1
  let d := a+b
  let m := p*a+b
  let C : B p := (d.choose a : B p)
  let U : B p := (d : B p)*harm2 p d - (a : B p)*harm2 p b - (b : B p)*harm2 p a
  let V : B p := harm2 p d-harm2 p b +
    (d : B p)*harm2 p (d-1) - (a : B p)*harm2 p b - (b : B p)*harm2 p (a-1)
  let W : B p := harm2 p d-harm2 p a +
    (d : B p)*harm2 p (d-1) - (b : B p)*harm2 p a - (a : B p)*harm2 p (b-1)
  let Bq : B p := ((p*d+d).choose m : B p)
  let Cq : B p := ((p*(p+d)+(d-1)).choose m : B p)
  let Dq : B p := ((p*(p+d)+(d-1)).choose (p*b+a) : B p)
  change 3*Bq-Cq-Dq = _
  have hp2 : p ≠ 2 := by omega
  have hd : p = 2*d+1 := by dsimp [d,b]; omega
  have hba : b = 3*a+1 := rfl
  have hCab : (d.choose b : B p) = C := by
    dsimp [C]
    rw [← Nat.choose_symm (n := d) (k := a) (by omega), show d-a=b by omega]
  have hF := midpoint_expansion p hp11 a b hd (Or.inr hp8)
  change (F p).eval (beta p) = C * (1 + (p : B p) * H p a b d) at hF
  have hc : ((p : B p)^2) = 0 := p_sq_zero p
  have hB : Bq = C^2*(1+(p : B p)*U) := by
    have h := no_borrow_expanded p hp2 a b b a (by omega)
    rw [show b+a=d by omega, show a+b=d by rfl, hCab] at h
    change Bq = C*C*(1+(p : B p)*U) at h
    simpa only [sq] using h
  have aux (a' b' : ℕ) (hab : a'+b'=d) (ha' : 0<a') (hb' : 0<b') :
      (d : B p) * ((p*(p+d)+(d-1)).choose (p*a'+b') : B p) =
        (a' : B p)*(d.choose a' : B p)*(d.choose b' : B p) *
          (1+(p : B p)*(harm2 p d-harm2 p b' +
            (d : B p)*harm2 p (d-1)-(a' : B p)*harm2 p b'-(b' : B p)*harm2 p (a'-1))) := by
    have h := no_borrow_expanded p hp2 a' (p+b') b' (a'-1) (by omega)
    rw [show a'+(p+b')=p+d by omega, show b'+(a'-1)=d-1 by omega,
      shift_choose p hp2 (r := d) (k := a') (by omega) (by omega), show d-a'=b' by omega] at h
    have he := choose_prev p (d := d) (k := b') (by omega)
    rw [show d-b'=a' by omega] at he
    let S : B p := harm2 p d-harm2 p b'
    let T : B p := (d : B p)*harm2 p (d-1)-(a' : B p)*harm2 p b'-
      (b' : B p)*harm2 p (a'-1)
    let Z : B p := harm2 p (d-1)-harm2 p (a'-1)
    have hprod : (1+(p : B p)*S)*(1+(p : B p)*(T+(p : B p)*Z)) =
        1+(p : B p)*(S+T) := by
      linear_combination (S*T+Z+(p : B p)*S*Z)*hc
    rw [h]
    have hT : ((p+d : ℕ) : B p)*harm2 p (d-1)-(a' : B p)*harm2 p b'-
        ((p+b' : ℕ) : B p)*harm2 p (a'-1) = T+(p : B p)*Z := by
      simp only [Nat.cast_add, T, Z]
      ring
    rw [hT]
    calc
      _ = (d.choose a' : B p)*((d : B p)*((d-1).choose b' : B p))*
          ((1+(p : B p)*S)*(1+(p : B p)*(T+(p : B p)*Z))) := by dsimp [S]; ring
      _ = _ := by rw [he,hprod]; dsimp [S,T]; ring
  have hC : (d : B p)*Cq = (a : B p)*C^2*(1+(p : B p)*V) := by
    have h := aux a b rfl (by omega) (by omega)
    rw [hCab] at h
    simpa only [sq, mul_assoc] using h
  have hD : (d : B p)*Dq = (b : B p)*C^2*(1+(p : B p)*W) := by
    have h := aux b a (by omega) (by omega) (by omega)
    rw [hCab] at h
    simpa only [sq, mul_assoc] using h
  have hUVW : (p : B p)*(3*(d : B p)*U-(a : B p)*V-(b : B p)*W-
      4*(d : B p)*H p a b d)=0 := by
    rw [← mul_zero (p : B p)]
    apply first_order
    have ha := weighted_prev p (n := a) (by omega) (by omega)
    have hb := weighted_prev p (n := b) (by omega) (by omega)
    have hh := red_H p hp11 (a := a) (b := b) (d := d) (by omega) (by omega) (by omega)
    have hw := weighted_prev p (n := d) (by omega) (by omega)
    have hda : (d : ZMod p) = (a : ZMod p)+(b : ZMod p) := Nat.cast_add _ _
    have hp' : 2*(d : ZMod p)+1=0 := by
      have he := congrArg (Nat.cast : ℕ → ZMod p) hd
      simpa using he.symm
    have hb' : 4*(b : ZMod p)=(d : ZMod p) := by
      have h₁ := congrArg (Nat.cast : ℕ → ZMod p) hp8
      have h₂ := congrArg (Nat.cast : ℕ → ZMod p) hba
      have h₃ : (d : ZMod p) = 4*(a : ZMod p)+1 := by
        have : d = 4*a+1 := by dsimp [d,b]; omega
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
          congrArg (Nat.cast : ℕ → ZMod p) this
      push_cast at h₁ h₂
      rw [ZMod.natCast_self] at h₁
      linear_combination -h₁ + 4*h₂ - h₃
    have ha' : 4*(a : ZMod p)=3*(d : ZMod p) := by linear_combination -4*hda-hb'
    simp only [U,V,W,map_sub,map_add,map_mul,map_natCast,map_ofNat,map_zero,
      red_harm2 p (show a < p by omega), red_harm2 p (show b < p by omega),
      red_harm2 p (show d < p by omega), red_harm2 p (show d-1 < p by omega),
      red_harm2 p (show a-1 < p by omega), red_harm2 p (show b-1 < p by omega)]
    apply mul_left_cancel₀ (show (2 : ZMod p) ≠ 0 from by
      exact_mod_cast natCast_ne_zero_of_lt p (n := 2) (by decide) (by omega))
    linear_combination -2*(d : ZMod p)*hw + 2*(b : ZMod p)*ha + 2*(a : ZMod p)*hb +
      2*(harm p d+(d : ZMod p)*harm p (d-1)-
        (a : ZMod p)*harm p b-(b : ZMod p)*harm p a+1)*hda +
      2*((d : ZMod p)*harm p d-(a : ZMod p)*harm p b-(b : ZMod p)*harm p a)*hp' -
      (d : ZMod p)*hh + harm p b*ha' + harm p a*hb'
  have hU := Blocks.isUnit_natCast p (n := d) (by omega) (by omega)
  apply hU.mul_left_cancel
  rw [show (d : B p)*(3*Bq-Cq-Dq)=3*(d : B p)*Bq-(d : B p)*Cq-(d : B p)*Dq by ring,
    hB,hC,hD,hF]
  have hdC : (d : B p) = (a : B p)+(b : B p) := Nat.cast_add _ _
  linear_combination C^2*hUVW + C^2*hdC -
    2*(d : B p)*C^2*(H p a b d)^2*hc

end A181553.H4.MidComparison
end
section
namespace A181553.H4.EighthRoot

open Polynomial Module

noncomputable def f : ℤ[X] := X ^ 4 + 1
abbrev S := AdjoinRoot f

noncomputable def z : S := AdjoinRoot.root f

theorem z4 : z ^ 4 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  change (AdjoinRoot.mk f X) ^ 4 + 1 = 0
  rw [← map_pow, ← map_one (AdjoinRoot.mk f), ← map_add]
  exact AdjoinRoot.mk_self

theorem z8 : z ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by decide, pow_mul, z4]
  ring

noncomputable def eval {R : Type*} [CommRing R] (r : R) (hr : r ^ 4 = -1) : S →+* R :=
  AdjoinRoot.lift (Int.castRingHom R) r (by simp [f, hr])

@[simp] theorem eval_z {R : Type*} [CommRing R] (r : R) (hr : r ^ 4 = -1) :
    eval r hr z = r := AdjoinRoot.lift_root _

noncomputable def δ : S := z + z ^ 3

theorem delta_sq : δ ^ 2 = -2 := by
  unfold δ
  linear_combination (z ^ 2 + 2) * z4

private theorem z3_4 : (z ^ 3) ^ 4 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, z4]
  ring

noncomputable def σ : S →+* S := eval (z ^ 3) z3_4

@[simp] theorem sigma_z : σ z = z ^ 3 := eval_z _ _

private theorem fMonic : f.Monic := by
  unfold f
  simpa only [map_one] using monic_X_pow_add_C (n := 4) (1 : ℤ) (by decide)

private theorem fdegree : f.natDegree = 4 := by
  simpa only [map_one, f] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := 4))

private noncomputable def basis : Basis (Fin 4) ℤ S :=
  (AdjoinRoot.powerBasis' fMonic).basis.reindex (finCongr fdegree)

private theorem basis_eq (i : Fin 4) : basis i = z ^ (i : ℕ) := by
  rw [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem expand (x : S) : ∃ a b c d : ℤ,
    x = a + b * z + c * z ^ 2 + d * z ^ 3 := by
  refine ⟨basis.repr x 0, basis.repr x 1, basis.repr x 2, basis.repr x 3, ?_⟩
  have h := basis.sum_repr x
  rw [Fin.sum_univ_four] at h
  norm_num [basis_eq, zsmul_eq_mul] at h
  exact h.symm

private theorem unique (a b c d : ℤ)
    (h : (a : S) + b * z + c * z ^ 2 + d * z ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let w : Fin 4 → ℤ := ![a,b,c,d]
  have hw : ∑ i, w i • basis i = 0 := by
    rw [Fin.sum_univ_four]
    simpa [w, basis_eq, zsmul_eq_mul] using h
  have hi (i : Fin 4) : w i = 0 := by
    have H := congrArg (fun x ↦ basis.repr x i) hw
    simp only [map_sum, map_smul, Basis.repr_self] at H
    simpa [Finsupp.single_apply, smul_ite, Finsupp.smul_apply,
      Finset.sum_ite_eq, eq_comm] using H
  exact ⟨hi 0, hi 1, hi 2, hi 3⟩

theorem fixed_coordinates (x : S) (h : σ x = x) :
    ∃ A C : ℤ, x = (A : S) + (C : S) * δ := by
  obtain ⟨a,b,c,d,rfl⟩ := expand x
  have he : (z ^ 3) ^ 2 = -(z ^ 2) := by linear_combination (z ^ 2) * z4
  have hf : (z ^ 3) ^ 3 = z := by
    rw [← pow_mul, show 3 * 3 = 8 + 1 by decide, pow_add, z8, one_mul, pow_one]
  simp only [map_add, map_mul, map_pow, map_intCast, sigma_z, he, hf] at h
  have hz : ((0 : ℤ) : S) + ((d-b : ℤ) : S) * z + ((-2*c : ℤ) : S) * z ^ 2 +
      ((b-d : ℤ) : S) * z ^ 3 = 0 := by
    push_cast
    linear_combination h
  obtain ⟨_, hb, hc, _⟩ := unique _ _ _ _ hz
  have hbd : b = d := by omega
  have hcz : c = 0 := by omega
  refine ⟨a,b,?_⟩
  rw [← hbd, hcz]
  simp [δ, mul_add, add_assoc]

end A181553.H4.EighthRoot
end
section
namespace A181553.H4.Jacobi

open EighthRoot Finset MulChar
open Subgroup

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zUnit : Sˣ :=
  ⟨z, z ^ 7, by simpa [pow_succ'] using z8, by simpa [pow_succ] using z8⟩

theorem zUnit_order_dvd : orderOf zUnit ∣ 8 :=
  orderOf_dvd_of_pow_eq_one (Units.ext z8)

variable (g : Kˣ) (hg : ∀ t, t ∈ zpowers g) (h8 : 8 ∣ orderOf g)

noncomputable def χ : MulChar K S :=
  ofUnitHom (monoidHomOfForallMemZpowers hg (zUnit_order_dvd.trans h8))

omit [Fintype K] in
@[simp] theorem chi_gen : χ g hg h8 (g : K) = z := by
  rw [χ, ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]
  rfl

include hg in
omit [Fintype K] in
theorem ext_gen {R : Type*} [CommRing R] {u v : MulChar K R} (h : u (g : K) = v (g : K)) :
    u = v := by
  have hh : u.toUnitHom = v.toUnitHom :=
    (MonoidHom.eq_iff_eq_on_generator hg ..).mpr (Units.ext h)
  exact equivToUnitHom.injective hh

include hg in
theorem gen_order : orderOf g = Fintype.card K - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]

omit [Fintype K] in
theorem chi_pow : χ g hg h8 ^ 8 = 1 :=
  ext_gen g hg (by rw [pow_apply_coe, chi_gen, one_apply_coe, z8])

omit [Fintype K] in
private theorem phi_neg_one (u : MulChar K S) : (u ^ 4) (-1) = 1 := by
  rw [pow_apply' _ (by decide : (4 : ℕ) ≠ 0)]
  have he : u (-1) ^ 2 = 1 := by rw [← map_pow]; norm_num
  rw [show 4 = 2 * 2 by decide, pow_mul, he, one_pow]

noncomputable def J : S := jacobiSum (χ g hg h8) (χ g hg h8 ^ 4)

theorem invariant : σ (J g hg h8) = J g hg h8 := by
  classical
  let u := χ g hg h8
  let v := u ^ 4
  have hχ : u.ringHomComp σ = u ^ 3 := by
    apply ext_gen g hg
    rw [ringHomComp_apply, pow_apply_coe, show u (g : K) = z from chi_gen g hg h8, sigma_z]
  have hσ : v.ringHomComp σ = v := by
    apply ext_gen g hg
    change σ ((u ^ 4) (g : K)) = (u ^ 4) (g : K)
    rw [pow_apply_coe, show u (g : K) = z from chi_gen g hg h8, z4, map_neg, map_one]
  have hv : v (-1) = 1 := phi_neg_one u
  have hprod : u⁻¹ * v⁻¹ = u ^ 3 := by
    apply mul_right_cancel (b := u * v)
    calc
      u⁻¹ * v⁻¹ * (u * v) = 1 := by rw [← mul_inv_rev, mul_comm v u, inv_mul_cancel]
      _ = u ^ 3 * (u * v) := by
        have he : u * v = u ^ 5 := by rw [show v = u ^ 4 from rfl, ← pow_succ']
        rw [he, ← pow_add]
        exact (chi_pow g hg h8).symm
  change σ (jacobiSum u v) = jacobiSum u v
  rw [← jacobiSum_ringHomComp, hχ, hσ, ← hprod]
  symm
  calc
    jacobiSum u v = ∑ t : K, u t⁻¹ * v (1 - t⁻¹) :=
      (Equiv.sum_comp (Equiv.inv K) (fun t : K ↦ u t * v (1 - t))).symm
    _ = jacobiSum (u⁻¹ * v⁻¹) v := by
      unfold jacobiSum
      refine sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t = 0
      · simp [ht]
      · have he : 1 - t⁻¹ = -1 * t⁻¹ * (1 - t) := by field_simp; ring
        rw [he, map_mul, map_mul, hv, one_mul, ← inv_apply', ← inv_apply',
          coeToFun_mul, Pi.mul_apply, mul_assoc]

private abbrev T := CyclotomicField 8 ℚ

theorem coordinates_norm :
    ∃ A C : ℤ, J g hg h8 = (A : S) + (C : S) * δ ∧
      A ^ 2 + 2 * C ^ 2 = (Fintype.card K : ℤ) := by
  obtain ⟨A,C,hAC⟩ := fixed_coordinates _ (invariant g hg h8)
  refine ⟨A,C,hAC,?_⟩
  let : IsCyclotomicExtension ({8} : Set ℕ) ℚ T :=
    CyclotomicField.isCyclotomicExtension (n := 8) (K := ℚ)
  obtain ⟨w, hw⟩ : ∃ w : T, IsPrimitiveRoot w 8 := IsCyclotomicExtension.exists_isPrimitiveRoot (S := ({8} : Set ℕ))
    ℚ T (by simp : 8 ∈ ({8} : Set ℕ)) (by decide : (8 : ℕ) ≠ 0)
  have hw4 : w ^ 4 = -1 := (hw.pow (by decide) (show 8 = 4 * 2 by decide)).eq_neg_one_of_two_right
  have hw8 : w ^ 8 = 1 := hw.pow_eq_one
  have hn4 : (-w ^ 3) ^ 4 = -1 := by
    rw [neg_pow, ← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, hw4]
    norm_num
  let e := EighthRoot.eval w hw4
  let e' := EighthRoot.eval (-w ^ 3) hn4
  let u := χ g hg h8
  let v := u ^ 4
  let uT := u.ringHomComp e
  let vT := v.ringHomComp e
  have hu : uT (g : K) = w := by
    simp [uT, e, u, ringHomComp_apply]
  have hv : vT (g : K) = -1 := by
    simp only [vT, ringHomComp_apply, v, pow_apply_coe, u, chi_gen, z4, map_neg, map_one]
  have hv' : v.ringHomComp e' = vT⁻¹ := by
    apply ext_gen g hg
    rw [inv_apply_eq_inv', hv]
    simp [ringHomComp_apply, v, pow_apply_coe, u, z4]
  have hu' : u.ringHomComp e' = uT⁻¹ := by
    apply ext_gen g hg
    rw [inv_apply_eq_inv', hu]
    simp only [ringHomComp_apply, u, chi_gen, e', eval_z]
    apply eq_inv_of_mul_eq_one_left
    linear_combination -hw4
  have h1 : uT ≠ 1 := by
    intro H
    apply hw.pow_ne_one_of_pos_of_lt (l := 1) (by decide) (by decide)
    rw [pow_one, ← hu, H, one_apply_coe]
  have h2 : vT ≠ 1 := by
    intro H
    rw [H, one_apply_coe] at hv
    norm_num at hv
  have h3 : uT * vT ≠ 1 := by
    intro H
    apply hw.pow_ne_one_of_pos_of_lt (l := 5) (by decide) (by decide)
    have hvv : (uT * vT) (g : K) = w ^ 5 := by
      rw [coeToFun_mul, Pi.mul_apply, hu, hv, pow_succ, hw4, mul_comm]
    rw [← hvv, H, one_apply_coe]
  have hchar : ringChar T ≠ ringChar K := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite K).symm
  have hN := jacobiSum_mul_jacobiSum_inv (F := K) (F' := T) hchar h1 h2 h3
  change jacobiSum (u.ringHomComp e) (v.ringHomComp e) *
    jacobiSum uT⁻¹ vT⁻¹ = _ at hN
  rw [← hu', ← hv', jacobiSum_ringHomComp, jacobiSum_ringHomComp] at hN
  change e (J g hg h8) * e' (J g hg h8) = _ at hN
  have hd : e' δ = -(e δ) := by
    have hw9 : w ^ 9 = w := by rw [show 9 = 8 + 1 by decide, pow_add, hw8, one_mul, pow_one]
    have hn3 : (-w ^ 3) ^ 3 = -(w ^ 9) := by ring
    simp only [e', e, δ, map_add, map_pow, eval_z]
    rw [hn3, hw9]
    ring
  have hd2 : e δ ^ 2 = -2 := by
    rw [← map_pow, delta_sq, map_neg, map_ofNat]
  rw [hAC, map_add, map_mul, map_add, map_mul, map_intCast, map_intCast,
    map_intCast, map_intCast, hd] at hN
  have hcast : ((A : T) ^ 2 + 2 * (C : T) ^ 2) = (Fintype.card K : T) := by
    linear_combination hN + (C : T) ^ 2 * hd2
  exact_mod_cast hcast

end A181553.H4.Jacobi
end
section
namespace A181553.H4.Teichmuller

open Finset

variable {R K : Type*} [CommRing R] [Field K] [Fintype K]

structure Reduction (R K : Type*) [CommRing R] [Field K] [Fintype K] where
  red : R →+* K
  onto : Function.Surjective red
  square_zero : ∀ x, red x = 0 → x ^ 2 = 0
  card_annihilates : ∀ x, red x = 0 → (Fintype.card K : R) * x = 0

namespace Reduction

variable (L : Reduction R K)

theorem unit_of_nonzero (x : R) (hx : L.red x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := L.onto (L.red x)⁻¹
  let e := x * y - 1
  have he : e ^ 2 = 0 := L.square_zero e (by simp [e, hy, hx])
  refine isUnit_iff_exists_inv.mpr ⟨y * (1 - e), ?_⟩
  rw [← mul_assoc, show x * y = 1 + e by simp [e]]
  linear_combination -he

theorem pow_congr (x y : R) (h : L.red x = L.red y) :
    x ^ Fintype.card K = y ^ Fintype.card K := by
  have hz : L.red (x-y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := K))
  have he := L.card_annihilates _ hz
  rw [hk] at he
  rw [hk, show x = y + (x-y) by ring, MidArith.pow_add_sqzero _ _ (L.square_zero _ hz)]
  rw [Nat.succ_eq_add_one, pow_succ]
  linear_combination (y ^ k) * he

noncomputable def tau : K →* R where
  toFun a := (L.onto a).choose ^ Fintype.card K
  map_one' := by
    change (L.onto 1).choose ^ Fintype.card K = 1
    rw [L.pow_congr _ 1 (by rw [(L.onto 1).choose_spec, map_one]), one_pow]
  map_mul' a b := by
    change (L.onto (a*b)).choose ^ Fintype.card K =
      (L.onto a).choose ^ Fintype.card K * (L.onto b).choose ^ Fintype.card K
    rw [← mul_pow]
    apply L.pow_congr
    rw [map_mul, (L.onto (a*b)).choose_spec, (L.onto a).choose_spec, (L.onto b).choose_spec]

@[simp] theorem red_tau (a : K) : L.red (L.tau a) = a := by
  change L.red ((L.onto a).choose ^ Fintype.card K) = a
  rw [map_pow, (L.onto a).choose_spec, FiniteField.pow_card]

@[simp] theorem tau_zero : L.tau 0 = 0 := by
  change (L.onto 0).choose ^ Fintype.card K = 0
  rw [L.pow_congr _ 0 (by rw [(L.onto 0).choose_spec, map_zero]),
    zero_pow Fintype.card_ne_zero]

noncomputable def tauUnit : Kˣ →* Rˣ :=
  (L.tau.comp (Units.coeHom K)).toHomUnits

@[simp] theorem coe_tauUnit (a : Kˣ) : (L.tauUnit a : R) = L.tau (a : K) := rfl

theorem tau_period (a : Kˣ) : L.tau (a : K) ^ (Fintype.card K - 1) = 1 := by
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ a.ne_zero, map_one]

theorem sum_tau_pow [DecidableEq K] (g : Kˣ) (hg : orderOf g = Fintype.card K - 1) (k : ℕ) :
    ∑ t : Kˣ, L.tau (t : K) ^ k =
      if (Fintype.card K - 1) ∣ k then ((Fintype.card K - 1 : ℕ) : R) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    simp [pow_mul, L.tau_period, Fintype.card_units]
  · have he := Equiv.sum_comp (Equiv.mulLeft g) (fun t : Kˣ ↦ L.tau (t : K) ^ k)
    simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, mul_pow, ← mul_sum] at he
    have hu : IsUnit (1 - L.tau (g : K) ^ k) := by
      apply L.unit_of_nonzero
      rw [map_sub, map_one, map_pow, red_tau, sub_ne_zero]
      intro h1
      apply h
      rw [← hg]
      apply orderOf_dvd_of_pow_eq_one
      exact Units.ext (by simpa using h1.symm)
    apply hu.mul_right_eq_zero.mp
    rw [sub_mul, one_mul, he, sub_self]

theorem sign (u : R) (e : R) (he : e ^ 2 = 1) (h : L.red u = L.red e) :
    3 * u - u ^ 3 = 2 * e :=
  SqZero.sign_lift u e he (L.square_zero _ (by rw [map_sub, h, sub_self]))

end Reduction

open SqZero

variable (p : ℕ) [Fact p.Prime]

def prime : Reduction (ZMod (p ^ 2)) (ZMod p) where
  red := SqZero.red p
  onto x := ⟨(x.val : ℕ), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  square_zero x hx := (pow_two x).trans (SqZero.ker_mul p x x hx hx)
  card_annihilates x hx := by
    obtain ⟨k, rfl⟩ := SqZero.ker_red p x hx
    rw [ZMod.card, ← mul_assoc, ← sq, SqZero.p_sq_zero, zero_mul]

abbrev Quad (A : Type*) [Ring A] := QuadraticAlgebra A (-1) 0

theorem neg_one_nonsquare (hp4 : p % 4 = 3) : ¬IsSquare (-1 : ZMod p) :=
  fun h ↦ (FiniteField.isSquare_neg_one_iff.mp h) (by rwa [ZMod.card])

instance quadField [hp4 : Fact (p % 4 = 3)] : Field (Quad (ZMod p)) :=
  letI : Fact (∀ r : ZMod p, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r hr ↦
    neg_one_nonsquare p hp4.out ⟨r, by simpa [sq, eq_comm] using hr⟩⟩
  inferInstanceAs (Field (QuadraticAlgebra (ZMod p) (-1) 0))

instance quadFintype (A : Type*) [Ring A] [Fintype A] : Fintype (Quad A) :=
  Fintype.ofEquiv (A × A) (QuadraticAlgebra.equivProd (-1) 0).symm

@[simp] theorem quadCard : Fintype.card (Quad (ZMod p)) = p ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1) 0), Fintype.card_prod, ZMod.card, sq]

def quadRed : Quad (ZMod (p ^ 2)) →+* Quad (ZMod p) where
  toFun x := ⟨SqZero.red p x.re, SqZero.red p x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def quadratic [Fact (p % 4 = 3)] : Reduction (Quad (ZMod (p ^ 2))) (Quad (ZMod p)) where
  red := quadRed p
  onto x := by
    obtain ⟨r, hr⟩ := (prime p).onto x.re
    obtain ⟨i, hi⟩ := (prime p).onto x.im
    refine ⟨⟨r,i⟩, ?_⟩
    ext <;> assumption
  square_zero x hx := by
    have hr : SqZero.red p x.re = 0 := congrArg QuadraticAlgebra.re hx
    have hi : SqZero.red p x.im = 0 := congrArg QuadraticAlgebra.im hx
    obtain ⟨r, hr'⟩ := SqZero.ker_red p x.re hr
    obtain ⟨i, hi'⟩ := SqZero.ker_red p x.im hi
    have he : x = (p : Quad (ZMod (p ^ 2))) * ⟨r,i⟩ := by ext <;> simp [hr', hi']
    rw [he, mul_pow, ← Nat.cast_pow]
    have hpz : ((p ^ 2 : ℕ) : Quad (ZMod (p ^ 2))) = 0 := by
      rw [← map_natCast (algebraMap (ZMod (p ^ 2)) (Quad (ZMod (p ^ 2)))), ZMod.natCast_self, map_zero]
    rw [hpz, zero_mul]
  card_annihilates x _ := by
    rw [quadCard, ← map_natCast (algebraMap (ZMod (p ^ 2)) (Quad (ZMod (p ^ 2)))),
      ZMod.natCast_self, map_zero, zero_mul]

end A181553.H4.Teichmuller
end
section
namespace A181553.H4.JacobiLift

open Finset MulChar EighthRoot Jacobi Teichmuller
open Subgroup

variable {K R : Type*} [Field K] [Fintype K] [CommRing R]

private theorem pow_period {x : R} {k n l : ℕ} (h : x ^ n = 1) :
    x ^ (n*l+k) = x ^ k := by rw [pow_add, pow_mul, h, one_pow, one_mul]

-- The only two exponents that can survive binomial expansion and orthogonality.
private theorem exponent_cases {m k : ℕ} (hm : 0 < m) (hk : k ≤ 12*m) :
    8*m ∣ 7*m+k ↔ k = m ∨ k = 9*m := by
  constructor
  · rintro ⟨l,hl⟩
    have hl3 : l < 3 := by
      by_contra! h
      have he := Nat.mul_le_mul_left (8*m) h
      omega
    interval_cases l <;> omega
  · rintro (rfl|rfl)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

private noncomputable def moment [DecidableEq K] (L : Reduction R K) (m n : ℕ) : R :=
  ∑ t : Kˣ, L.tau (t : K) ^ (7*m) * (1 - L.tau (t : K)) ^ n

private theorem moment_eq [DecidableEq K] (L : Reduction R K) {m n : ℕ}
    (hm : 0 < m) (hn : n ≤ 12*m) (hmn : m ≤ n)
    (hc : Fintype.card K - 1 = 8*m) (g : Kˣ) (hg : orderOf g = Fintype.card K - 1) :
    moment L m n = ((8*m : ℕ) : R) * (-1 : R)^m *
      ((n.choose m : R) + if 9*m ≤ n then (n.choose (9*m) : R) else 0) := by
  let c (k : ℕ) := (-1 : R)^k * (n.choose k : R)
  have he (t : Kˣ) :
      L.tau (t : K) ^ (7*m) * (1 - L.tau (t : K)) ^ n =
        ∑ k ∈ range (n+1), L.tau (t : K) ^ (7*m+k) * c k := by
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [one_pow, mul_one, neg_pow, pow_add]
    dsimp [c]
    ring
  simp only [moment, he, sum_comm (s := (univ : Finset Kˣ)), ← sum_mul,
    L.sum_tau_pow g hg, hc]
  have hs (k : ℕ) (hk : k ∈ range (n+1)) :
      (if 8*m ∣ 7*m+k then ((8*m : ℕ) : R) else 0) * c k =
        (if k=m then ((8*m : ℕ) : R) * c m else 0) +
        (if k=9*m then ((8*m : ℕ) : R) * c (9*m) else 0) := by
    have hd := exponent_cases hm (k := k) (by have := mem_range.mp hk; omega)
    simp only [hd]
    by_cases h1 : k=m <;> by_cases h2 : k=9*m
    · omega
    · subst k; simp [h2]
    · subst k; simp [h1]
    · simp [h1,h2]
  rw [sum_congr rfl hs, sum_add_distrib]
  simp only [sum_ite_eq', mem_range, show m < n+1 by omega, if_true,
    show 9*m < n+1 ↔ 9*m ≤ n by omega]
  have hsign : (-1 : R)^(9*m) = (-1 : R)^m := by
    rw [show 9*m = 8*m+m by omega, pow_add, pow_mul]
    norm_num
  simp only [c, hsign]
  split_ifs <;> ring

private theorem sum_units [DecidableEq K] (h : K → R) (h0 : h 0 = 0) :
    (∑ x : K, h x) = ∑ x : Kˣ, h (x : K) := by
  have he := Equiv.sum_comp (unitsEquivNeZero (G₀ := K)) (fun x ↦ h x.1)
  change (∑ i : Kˣ, h (i : K)) = ∑ i : {a : K // a ≠ 0}, h (i : K) at he
  rw [he, ← Fintype.sum_subtype_add_sum_subtype (fun a : K ↦ a ≠ 0) h]
  have hz : (∑ x : {a : K // ¬a ≠ 0}, h (x : K)) = 0 := by
    apply sum_eq_zero
    intro x _
    rw [not_ne_iff.mp x.prop, h0]
  rw [hz, add_zero]

theorem root_fourth (L : Reduction R K) {m : ℕ} (hm : 0 < m)
    (hc : Fintype.card K - 1 = 8*m) (g : Kˣ) (hg : orderOf g = Fintype.card K - 1)
    : (L.tau (g : K) ^ (7*m)) ^ 4 = -1 := by
  let r := (L.tau (g : K) ^ (7*m)) ^ 4
  have hg8 : L.tau (g : K) ^ (8*m) = 1 := hc ▸ L.tau_period g
  have hr2 : r ^ 2 = 1 := by
    dsimp [r]
    rw [← pow_mul, ← pow_mul, show 7*m*(4*2) = (8*m)*7 by ring, pow_mul, hg8, one_pow]
  have hne : L.red r ≠ 1 := by
    intro h
    dsimp [r] at h
    rw [map_pow, map_pow, L.red_tau, ← pow_mul] at h
    have hh : orderOf g ∣ 7*m*4 :=
      orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h))
    rw [hg, hc, show 7*m*4= m*28 by ring, mul_comm 8 m] at hh
    exact (by decide : ¬ (8 ∣ 28)) (Nat.dvd_of_mul_dvd_mul_left hm hh)
  have hu : IsUnit (r - 1) := L.unit_of_nonzero _ (by rwa [map_sub, map_one, sub_ne_zero])
  apply eq_neg_of_add_eq_zero_left
  apply hu.mul_right_eq_zero.mp
  linear_combination hr2

theorem evaluation (L : Reduction R K) {m : ℕ} (hm : 0 < m)
    (hc : Fintype.card K - 1 = 8*m) (g : Kˣ) (hg : ∀ t, t ∈ zpowers g)
    (h8 : 8 ∣ orderOf g) (hr : (L.tau (g : K) ^ (7*m)) ^ 4 = -1) :
    2 * EighthRoot.eval (L.tau (g : K) ^ (7*m)) hr (Jacobi.J g hg h8) =
      ((8*m : ℕ) : R) * (-1 : R)^m *
        (3 * ((4*m).choose m : R) - ((12*m).choose m : R) - ((12*m).choose (3*m) : R)) := by
  classical
  let e := EighthRoot.eval (L.tau (g : K) ^ (7*m)) hr
  let u := χ g hg h8
  let v := u ^ 4
  let w := u.ringHomComp e
  let s := v.ringHomComp e
  let tauChar (k : ℕ) := ofUnitHom ((powMonoidHom k).comp L.tauUnit)
  have htau (k : ℕ) (t : Kˣ) : tauChar k (t : K) = L.tau (t : K)^k := by
    rw [show tauChar k = ofUnitHom ((powMonoidHom k).comp L.tauUnit) from rfl, ofUnitHom_coe]
    rfl
  have hgen : orderOf g = Fintype.card K - 1 := Jacobi.gen_order g hg
  have hw : w = tauChar (7*m) := by
    apply ext_gen g hg
    rw [htau]
    simp [w, u, e, ringHomComp_apply]
  have hs : s = tauChar (4*m) := by
    apply ext_gen g hg
    rw [htau]
    change e ((u ^ 4) (g : K)) = _
    rw [pow_apply_coe, show u (g : K) = z from chi_gen g hg h8, map_pow]
    change (EighthRoot.eval _ hr z)^4 = _
    rw [eval_z, ← pow_mul, show 7*m*4 = (8*m)*3+4*m by ring]
    exact pow_period (hc ▸ L.tau_period g)
  have hs_eval (t : K) : 2 * s (1-t) =
      3 * (1-L.tau t)^(4*m) - (1-L.tau t)^(12*m) := by
    by_cases ht : t = 1
    · subst t
      simp [s, zero_pow (by omega : 4*m ≠ 0), zero_pow (by omega : 12*m ≠ 0)]
    · let y := Units.mk0 (1-t) (sub_ne_zero.mpr (Ne.symm ht))
      have hy : s (1-t) = L.tau (1-t)^(4*m) := hs ▸ htau (4*m) y
      have hs2 : (s (1-t))^2 = 1 := by
        rw [hy, ← pow_mul, show 4*m*2 = 8*m by ring, ← hc]
        exact L.tau_period y
      have heq : L.red ((1-L.tau t)^(4*m)) = L.red (s (1-t)) := by
        simp [hy]
      have he := L.sign _ _ hs2 heq
      rwa [← pow_mul, show 4*m*3 = 12*m by ring, eq_comm] at he
  have hJ : e (Jacobi.J g hg h8) = ∑ t : Kˣ, w (t : K) * s (1 - (t : K)) := by
    change e (jacobiSum u v) = _
    rw [← jacobiSum_ringHomComp]
    exact sum_units (fun t ↦ w t * s (1-t)) (by simp)
  have hE : 2 * e (Jacobi.J g hg h8) = 3 * moment L m (4*m) - moment L m (12*m) := by
    rw [hJ, mul_sum]
    simp only [moment, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [show w (t : K) = _ from hw ▸ htau (7*m) t]
    linear_combination (L.tau (t : K) ^ (7*m)) * hs_eval (t : K)
  rw [hE, moment_eq L hm (by omega) (by omega) hc g hgen,
    moment_eq L hm (by omega) (by omega) hc g hgen]
  rw [if_neg (by omega), if_pos (by omega)]
  have hsym : (12*m).choose (9*m) = (12*m).choose (3*m) := by
    rw [← Nat.choose_symm (n := 12*m) (k := 3*m) (by omega), show 12*m-3*m=9*m by omega]
  rw [hsym]
  push_cast
  ring

end A181553.H4.JacobiLift
end
section
namespace A181553.H4.NormDescent

variable (p : ℕ) [hp : Fact p.Prime]

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

lemma D_ne_zero (hp2 : p ≠ 2) {D : ZMod p} (hD : D ^ 2 = -2) : D ≠ 0 := by
  rintro rfl
  have : (-2 : ZMod p) = 0 := by rw [← hD]; ring
  exact two_ne_zero_zmod p hp2 (neg_eq_zero.mp this)

/-- One descent step: divide by `π` using its conjugate and exact integer division by `p`. -/
theorem descent_step (hp2 : p ≠ 2) (x y : ℤ) (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2)
    (D : ZMod p) (hD : D ^ 2 = -2) (hconj : (x : ZMod p) - (y : ZMod p) * D = 0)
    (A C n : ℤ) (hN : A ^ 2 + 2 * C ^ 2 = p * n)
    (hU : (A : ZMod p) + (C : ZMod p) * D ≠ 0) :
    ∃ A' C' : ℤ, A = x * A' - 2 * y * C' ∧ C = y * A' + x * C' ∧
      A' ^ 2 + 2 * C' ^ 2 = n ∧ (A' : ZMod p) + (C' : ZMod p) * D ≠ 0 := by
  have h2 := two_ne_zero_zmod p hp2
  have hD0 := D_ne_zero p hp2 hD
  have hNmod : (A : ZMod p) ^ 2 + 2 * (C : ZMod p) ^ 2 = 0 := by
    have h : ((A ^ 2 + 2 * C ^ 2 : ℤ) : ZMod p) = 0 := by rw [hN]; push_cast; simp
    push_cast at h; exact h
  have hminus : (A : ZMod p) - (C : ZMod p) * D = 0 := by
    have hprod : ((A : ZMod p) + (C : ZMod p) * D) * ((A : ZMod p) - (C : ZMod p) * D) = 0 := by
      linear_combination hNmod - (C : ZMod p) ^ 2 * hD
    exact (mul_eq_zero.mp hprod).resolve_left hU
  have hplusUV : ((A * x + 2 * C * y : ℤ) : ZMod p) + ((C * x - A * y : ℤ) : ZMod p) * D = 0 := by
    push_cast
    linear_combination ((A : ZMod p) + (C : ZMod p) * D) * hconj + ((C : ZMod p) * (y : ZMod p)) * hD
  have hminusUV : ((A * x + 2 * C * y : ℤ) : ZMod p) - ((C * x - A * y : ℤ) : ZMod p) * D = 0 := by
    push_cast
    linear_combination ((x : ZMod p) + (y : ZMod p) * D) * hminus + ((C : ZMod p) * (y : ZMod p)) * hD
  have hUz : ((A * x + 2 * C * y : ℤ) : ZMod p) = 0 := by
    have : (2 : ZMod p) * ((A * x + 2 * C * y : ℤ) : ZMod p) = 0 := by
      linear_combination hplusUV + hminusUV
    exact (mul_eq_zero.mp this).resolve_left h2
  have hVz : ((C * x - A * y : ℤ) : ZMod p) = 0 := by
    have : (2 * D) * ((C * x - A * y : ℤ) : ZMod p) = 0 := by
      linear_combination hplusUV - hminusUV
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hD0)
  obtain ⟨A', hA'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hUz
  obtain ⟨C', hC'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hVz
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hA : A = x * A' - 2 * y * C' := by
    apply mul_left_cancel₀ hp0
    linear_combination A * hrep + x * hA' - 2 * y * hC'
  have hC : C = y * A' + x * C' := by
    apply mul_left_cancel₀ hp0
    linear_combination C * hrep + y * hA' + x * hC'
  refine ⟨A', C', hA, hC, ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    subst hA hC
    linear_combination hN + (A' ^ 2 + 2 * C' ^ 2) * hrep
  · intro h
    apply hU
    subst hA hC
    push_cast
    linear_combination ((x : ZMod p) + (y : ZMod p) * D) * h - ((y : ZMod p) * (C' : ZMod p)) * hD

/-- Norm one forces `±1`. -/
lemma norm_one {A C : ℤ} (h : A ^ 2 + 2 * C ^ 2 = 1) : (A = 1 ∨ A = -1) ∧ C = 0 := by
  have hC : C = 0 := by
    rcases lt_trichotomy C 0 with hc | hc | hc
    · have : C ≤ -1 := by omega
      nlinarith [sq_nonneg A]
    · exact hc
    · have : 1 ≤ C := by omega
      nlinarith [sq_nonneg A]
  subst hC
  refine ⟨?_, rfl⟩
  have h1 : (A - 1) * (A + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h1 | h1
  · left; linarith
  · right; linarith

/-- Norm `p` and unit residue: the element is `±π`. -/
theorem eq_pm_pi (hp2 : p ≠ 2) (x y : ℤ) (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2)
    (D : ZMod p) (hD : D ^ 2 = -2) (hconj : (x : ZMod p) - (y : ZMod p) * D = 0)
    (A C : ℤ) (hN : A ^ 2 + 2 * C ^ 2 = p)
    (hU : (A : ZMod p) + (C : ZMod p) * D ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ A = ε * x ∧ C = ε * y := by
  obtain ⟨A', C', hA, hC, hN', -⟩ :=
    descent_step p hp2 x y hrep D hD hconj A C 1 (by rw [hN]; ring) hU
  obtain ⟨hA1, hC0⟩ := norm_one hN'
  subst hC0
  refine ⟨A', hA1, ?_, ?_⟩
  · rw [hA]; ring
  · rw [hC]; ring

/-- Norm `p²` and unit residue: the element is `±π²`, i.e. coordinates
`±(x² - 2y², 2xy)`. -/
theorem eq_pm_pi_sq (hp2 : p ≠ 2) (x y : ℤ) (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2)
    (D : ZMod p) (hD : D ^ 2 = -2) (hconj : (x : ZMod p) - (y : ZMod p) * D = 0)
    (A C : ℤ) (hN : A ^ 2 + 2 * C ^ 2 = (p : ℤ) ^ 2)
    (hU : (A : ZMod p) + (C : ZMod p) * D ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ A = ε * (x ^ 2 - 2 * y ^ 2) ∧ C = ε * (2 * x * y) := by
  obtain ⟨A₁, C₁, hA, hC, hN₁, hU₁⟩ :=
    descent_step p hp2 x y hrep D hD hconj A C p (by rw [hN]; ring) hU
  obtain ⟨ε, hε, hA₁, hC₁⟩ := eq_pm_pi p hp2 x y hrep D hD hconj A₁ C₁ hN₁ hU₁
  refine ⟨ε, hε, ?_, ?_⟩
  · rw [hA, hA₁, hC₁]; ring
  · rw [hC, hC₁, hA₁]; ring

/-- Sign choice: some `π = x + s y δ` (`s = ±1`) has vanishing conjugate at `D`, and
`x` is a unit modulo `p`. -/
theorem choose_pi (hp2 : p ≠ 2) (x y : ℤ) (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2)
    (D : ZMod p) (hD : D ^ 2 = -2) :
    (x : ZMod p) ≠ 0 ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (x : ZMod p) - ((s * y : ℤ) : ZMod p) * D = 0 := by
  have hrepm : (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 = 0 := by
    have h : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [← hrep]; exact_mod_cast ZMod.natCast_self p
    push_cast at h; exact h
  constructor
  · intro hx
    have hy2 : (2 : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
      linear_combination hrepm - (x : ZMod p) * hx
    have hy : (y : ZMod p) = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hy2).resolve_left (two_ne_zero_zmod p hp2))
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h1 : (p : ℤ) * (k ^ 2 + 2 * l ^ 2) = 1 := by
      apply mul_left_cancel₀ hp0
      rw [hk, hl] at hrep
      linear_combination -hrep
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    have : p = 1 := by exact_mod_cast this
    exact hp.out.one_lt.ne' this
  · have hprod : ((x : ZMod p) - (y : ZMod p) * D) * ((x : ZMod p) + (y : ZMod p) * D) = 0 := by
      linear_combination hrepm - (y : ZMod p) ^ 2 * hD
    rcases mul_eq_zero.mp hprod with h | h
    · exact ⟨1, Or.inl rfl, by push_cast; linear_combination h⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h⟩

omit hp in
/-- In any commutative ring, if `δ² = -2` and the conjugate of `π = x + yδ` squares to
zero, then `π² = 4x² - 2p`. -/
theorem pi_sq_eq {R : Type*} [CommRing R] (x y : ℤ) (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2)
    (δ : R) (hδ : δ ^ 2 = -2) (hc : ((x : R) - (y : R) * δ) ^ 2 = 0) :
    ((x : R) + (y : R) * δ) ^ 2 = ((4 * x ^ 2 - 2 * (p : ℤ) : ℤ) : R) := by
  have := congrArg (fun z : ℤ => (z : R)) hrep
  push_cast at this ⊢
  linear_combination -hc + 2 * (y : R) ^ 2 * hδ + 2 * this

end A181553.H4.NormDescent
end
section
namespace A181553.H4

theorem midpoint_three (x y : ℤ) (hrep : ((3 : ℕ) : ℤ) = x ^ 2 + 2 * y ^ 2) :
    MidpointClaim 3 x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  push_cast at hrep
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hval : (F 3).eval (beta 3) = 4 := by
    simp only [F, beta, A181553.hyperPolyMod, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [A181553.hyperCoeffMod_quarter 3 (by norm_num) (k := 0) (by norm_num),
      A181553.hyperCoeffMod_quarter 3 (by norm_num) (k := 1) (by norm_num),
      A181553.hyperCoeffMod_quarter 3 (by norm_num) (k := 2) (by norm_num)]
    have h64 : (64 : ZMod (3 ^ 2))⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
    have h2 : (2 : ZMod (3 ^ 2))⁻¹ = 5 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
    rw [h64, h2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    decide
  unfold MidpointClaim
  rw [hval]
  interval_cases x <;> interval_cases y <;> first | decide | (norm_num at hrep)

end A181553.H4
end
section
namespace A181553.H4

open Polynomial Teichmuller MidExpansion MidComparison NormDescent

private theorem jacobi_data {R K : Type*} [CommRing R] [Field K] [Fintype K]
    (L : Reduction R K) {m : ℕ} (hm : 0 < m) (hc : Fintype.card K = 8*m+1) :
    ∃ (A C : ℤ) (δ : R), δ^2 = -2 ∧ A^2+2*C^2 = (Fintype.card K : ℤ) ∧
      2*((A : R)+(C : R)*δ) = ((8*m : ℕ) : R)*(-1 : R)^m*
        (3*((4*m).choose m : R)-((12*m).choose m : R)-((12*m).choose (3*m) : R)) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hgen := Jacobi.gen_order g hg
  have hc' : Fintype.card K-1=8*m := by omega
  have h8 : 8 ∣ orderOf g := by rw [hgen,hc']; exact dvd_mul_right _ _
  have hr := JacobiLift.root_fourth L hm hc' g hgen
  let e := EighthRoot.eval (L.tau (g : K)^(7*m)) hr
  obtain ⟨A,C,hJ,hN⟩ := Jacobi.coordinates_norm g hg h8
  have he := JacobiLift.evaluation L hm hc' g hg h8 hr
  rw [hJ, map_add, map_mul, map_intCast, map_intCast] at he
  exact ⟨A,C,e EighthRoot.δ, by rw [← map_pow, EighthRoot.delta_sq, map_neg, map_ofNat],
    hN, he⟩

variable (p : ℕ) [hp : Fact p.Prime]

private theorem midpoint_unit (hp11 : 11 ≤ p) (a b : ℕ)
    (hd : p = 2*(a+b)+1) (h8 : p = 8*a+1 ∨ p = 8*a+3) :
    IsUnit ((F p).eval (beta p)) := by
  rw [midpoint_expansion p hp11 a b hd h8]
  apply (choose_unit p (by omega : a+b < p) (by omega : a ≤ a+b)).mul
  apply SqZero.isUnit_of_red_ne_zero p
  simp only [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  exact one_ne_zero

private theorem mod_rep {x y : ℤ} (hrep : (p : ℤ) = x^2+2*y^2) :
    (x : ZMod p)^2+2*(y : ZMod p)^2 = 0 := by
  have h := congrArg (Int.cast : ℤ → ZMod p) hrep
  push_cast at h
  simpa using h.symm

private theorem y_ne_zero_mod {x y : ℤ} (hrep : (p : ℤ) = x^2+2*y^2) :
    (y : ZMod p) ≠ 0 := by
  intro hy
  have hm := mod_rep p hrep
  rw [hy, zero_pow two_ne_zero, mul_zero, add_zero] at hm
  have hx := (pow_eq_zero_iff two_ne_zero).mp hm
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  have he : (p : ℤ)*(a^2+2*b^2) = 1 := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [ha,hb] at hrep
    linear_combination -hrep
  have h1 : (p : ℤ)=1 := Int.eq_one_of_mul_eq_one_right (by positivity) he
  exact hp.out.ne_one (by exact_mod_cast h1)

private theorem root_in_base {K : Type*} [Field K] (i : ZMod p →+* K)
    {x y : ℤ} (hrep : (p : ℤ)=x^2+2*y^2) (D : K) (hD : D^2 = -2) :
    ∃ d : ZMod p, d^2 = -2 ∧ D = i d := by
  let d := (x : ZMod p)/(y : ZMod p)
  have hy := y_ne_zero_mod p hrep
  have hd : d^2 = -2 := by
    dsimp only [d]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination mod_rep p hrep
  have he : i d ^ 2 = -2 := by rw [← map_pow,hd,map_neg,map_ofNat]
  have hprod : (D-i d)*(D+i d)=0 := by linear_combination hD-he
  rcases mul_eq_zero.mp hprod with h|h
  · exact ⟨d,hd,sub_eq_zero.mp h⟩
  · exact ⟨-d,by rw [neg_sq,hd],by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩

private theorem norm_descent {R K : Type*} [CommRing R] [Field K] [Fintype K]
    (L : Reduction R K) (i : ZMod p →+* K) (hp2 : p ≠ 2)
    (x y : ℤ) (hrep : (p : ℤ) = x^2+2*y^2)
    (A C : ℤ) (δ : R) (hδ : δ^2 = -2) (hU : IsUnit ((A : R)+(C : R)*δ)) :
    (A^2+2*C^2 = p → ((A : R)+(C : R)*δ)^2 = ((4*x^2-2*(p : ℤ) : ℤ) : R)) ∧
    (A^2+2*C^2 = (p : ℤ)^2 → ((A : R)+(C : R)*δ) = ((4*x^2-2*(p : ℤ) : ℤ) : R) ∨
      ((A : R)+(C : R)*δ) = -((4*x^2-2*(p : ℤ) : ℤ) : R)) := by
  have hδred : (L.red δ)^2 = -2 := by rw [← map_pow,hδ,map_neg,map_ofNat]
  obtain ⟨D,hD,hr⟩ := root_in_base p i hrep (L.red δ) hδred
  obtain ⟨_,s,hs,hconj⟩ := choose_pi p hp2 x y hrep D hD
  let t := s*y
  have hrep' : (p : ℤ)=x^2+2*t^2 := by rcases hs with hs|hs <;> simp [t,hs] <;> exact hrep
  have hJ : (A : ZMod p)+(C : ZMod p)*D ≠ 0 := by
    intro hz
    apply (hU.map L.red).ne_zero
    simpa only [map_add,map_intCast,map_mul,hr,map_zero] using congrArg i hz
  have hcz : L.red ((x : R)-(t : R)*δ) = 0 := by
    simpa only [map_sub,map_mul,map_intCast,hr,map_zero] using congrArg i hconj
  have hpi := pi_sq_eq p x t hrep' δ hδ (L.square_zero _ hcz)
  constructor
  · intro hN
    obtain ⟨ε,hε,hA,hC⟩ := eq_pm_pi p hp2 x t hrep' D hD hconj A C hN hJ
    have he : (A : R)+(C : R)*δ = (ε : R)*((x : R)+(t : R)*δ) := by
      rw [hA,hC]; push_cast; ring
    rw [he, mul_pow, hpi]
    rcases hε with h|h <;> simp [h]
  · intro hN
    obtain ⟨ε,hε,hA,hC⟩ := eq_pm_pi_sq p hp2 x t hrep' D hD hconj A C hN hJ
    have he : (A : R)+(C : R)*δ = (ε : R)*((x : R)+(t : R)*δ)^2 := by
      rw [hA,hC]; push_cast
      linear_combination -(ε : R)*(t : R)^2*hδ
    rw [he,hpi]
    rcases hε with h|h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

private theorem case_one (hp11 : 11 ≤ p) (a : ℕ) (h8 : p = 8*a+1)
    (x y : ℤ) (hrep : (p : ℤ)=x^2+2*y^2) : MidpointClaim p x := by
  let b := 3*a
  let f := (F p).eval (beta p)
  obtain ⟨A,C,δ,hδ,hN,hE⟩ := jacobi_data (prime p) (m := a) (by omega) (by rwa [ZMod.card])
  rw [ZMod.card] at hN
  have hF : IsUnit f := midpoint_unit p hp11 a b (by dsimp [b]; omega) (Or.inl h8)
  have h2 : IsUnit (2 : B p) := Blocks.isUnit_natCast p (n := 2) (by decide) (by omega)
  have hJ : (A : B p)+(C : B p)*δ = (-1 : B p)^(a+1)*f := by
    apply h2.mul_left_cancel
    simpa only [mul_assoc] using hE.trans (comparison_one p hp11 a h8)
  have hU : IsUnit ((A : B p)+(C : B p)*δ) := by
    rw [hJ]
    exact (isUnit_one.neg.pow _).mul hF
  have hP := (norm_descent p (prime p) (RingHom.id _) (by omega) x y hrep A C δ hδ hU).1 hN
  rw [hJ, mul_pow, ← pow_mul, show (a+1)*2=2*(a+1) by ring, pow_mul] at hP
  simpa [MidpointClaim, f] using hP

private theorem exclude_negative (hp4 : p % 4 = 3) (x : ℤ) (f : B p) (hf : IsUnit f)
    (h : f^2 = -((4*x^2-2*(p : ℤ) : ℤ) : B p)) : False := by
  have hm := congrArg (SqZero.red p) h
  simp only [map_pow,map_neg,map_intCast] at hm
  push_cast at hm
  simp only [ZMod.natCast_self,mul_zero,sub_zero] at hm
  let u := SqZero.red p f
  let v : ZMod p := 2*(x : ZMod p)
  have hSq : u^2 = -v^2 := by dsimp [u,v]; linear_combination hm
  have hv : v ≠ 0 := by
    intro hv
    rw [hv,zero_pow two_ne_zero,neg_zero] at hSq
    exact (hf.map (SqZero.red p)).ne_zero ((pow_eq_zero_iff two_ne_zero).mp hSq)
  apply neg_one_nonsquare p hp4
  refine ⟨u/v, ?_⟩
  symm
  rw [← sq, div_pow, div_eq_iff (pow_ne_zero _ hv)]
  linear_combination hSq

private theorem case_three (hp11 : 11 ≤ p) (a : ℕ) (h8 : p = 8*a+3)
    (x y : ℤ) (hrep : (p : ℤ)=x^2+2*y^2) : MidpointClaim p x := by
  have hp4 : p % 4 = 3 := by omega
  let : Fact (p % 4 = 3) := ⟨hp4⟩
  let R := Quad (B p)
  let K := Quad (ZMod p)
  let i := algebraMap (ZMod p) K
  let j := algebraMap (B p) R
  let b := 3*a+1
  let d := a+b
  let m := p*a+b
  let f := (F p).eval (beta p)
  have hd : p=2*d+1 := by dsimp [d,b]; omega
  have hcard : p^2=8*m+1 := by
    dsimp [m,b]
    linear_combination (p+3)*h8
  have h4m : 4*m=p*d+d := by
    dsimp [m,d,b]
    zify at h8 ⊢
    linear_combination -h8
  have h3m : 3*m=p*b+a := by
    dsimp [m,b]
    zify at h8 ⊢
    linear_combination -h8
  have h12m : 12*m = p*(p+d)+(d-1) := by
    have he : d-1=4*a := by dsimp [d,b]; omega
    rw [he]
    dsimp [m,d,b]
    zify at h8 ⊢
    linear_combination -(p+4)*h8
  have hFm : IsUnit f := midpoint_unit p hp11 a b hd (Or.inr h8)
  obtain ⟨A,C,δ,hδ,hN,hE⟩ := jacobi_data (quadratic p) (m := m) (by dsimp [m,b]; omega)
    (by rw [quadCard,hcard])
  rw [quadCard, Nat.cast_pow] at hN
  rw [h4m,h12m,h3m] at hE
  have hp' : ((8*m : ℕ) : R) = -1 := by
    have he := congrArg j (ZMod.natCast_self (p^2))
    rw [map_zero, map_natCast] at he
    have hc := congrArg (Nat.cast : ℕ → R) hcard
    rw [Nat.cast_add, Nat.cast_one] at hc
    linear_combination he-hc
  have hm : Odd m := by
    have hpar : m % 2 = 1 := by
      dsimp [m,b]
      rw [Nat.add_mod, Nat.mul_mod, show p % 2=1 by omega]
      omega
    exact Nat.odd_iff.mpr hpar
  have hsign : (-1 : R)^m = -1 := by simpa using hm.neg_pow (1 : R)
  have he := congrArg j (comparison_three p hp11 a h8)
  simp only [map_sub,map_mul,map_ofNat,map_natCast,map_pow] at he
  change 3*((p*d+d).choose m : R)-((p*(p+d)+(d-1)).choose m : R)-
     ((p*(p+d)+(d-1)).choose (p*b+a) : R) = 2*(j f)^2 at he
  rw [hp',hsign,neg_mul_neg,one_mul,he] at hE
  have hu : IsUnit (2 : R) := (Blocks.isUnit_natCast p (n := 2) (by decide) (by omega)).map j
  have hJ : (A : R)+(C : R)*δ = (j f)^2 := hu.mul_left_cancel (by simpa only [one_mul] using hE)
  have hU : IsUnit ((A : R)+(C : R)*δ) := hJ ▸ ((hFm.map j).pow 2)
  have hN' := (norm_descent p (quadratic p) i (by omega) x y hrep A C δ hδ hU).2 hN
  have hinj : Function.Injective j := by
    intro u v huv
    exact congrArg QuadraticAlgebra.re huv
  rw [hJ, ← map_pow] at hN'
  rcases hN' with h|h
  · exact hinj (h.trans (map_intCast j _).symm)
  · have hf : f^2 = -((4*x^2-2*(p : ℤ) : ℤ) : B p) := by
      apply hinj
      simpa only [map_neg,map_intCast] using h
    exact False.elim (exclude_negative p hp4 x f hFm hf)

theorem midpoint_complete (p : ℕ) [Fact p.Prime] (hp11 : 11 ≤ p)
    (h8 : p % 8 = 1 ∨ p % 8 = 3) (x y : ℤ)
    (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2) : MidpointClaim p x := by
  rcases h8 with h|h
  · exact case_one p hp11 (p/8) (by omega) x y hrep
  · exact case_three p hp11 (p/8) (by omega) x y hrep

/-- The midpoint claim for all primes in the two residue classes, including three. -/
theorem midpoint_complete_all (p : ℕ) [hp : Fact p.Prime]
    (h8 : p % 8 = 1 ∨ p % 8 = 3) (x y : ℤ)
    (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2) : MidpointClaim p x := by
  by_cases h : 11 ≤ p
  · exact midpoint_complete p h h8 x y hrep
  · have hp2 : 2 ≤ p := hp.out.two_le
    have hc : p = 3 ∨ p = 9 := by omega
    rcases hc with rfl | rfl
    · exact midpoint_three x y hrep
    · exact False.elim ((by decide : ¬Nat.Prime 9) hp.out)

end A181553.H4
end
end
section
namespace A181553.Cubic
open PowerSeries Finset
noncomputable def HSeries {R : Type*} [CommRing R] (inv64 : R) : R⟦X⟧ :=
  PowerSeries.mk fun k => (((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : R) * inv64 ^ k

lemma HSeries_coeff {R : Type*} [CommRing R] (inv64 : R) (k : ℕ) :
    PowerSeries.coeff k (HSeries inv64) =
      (((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : R) * inv64 ^ k :=
  PowerSeries.coeff_mk k _

lemma HSeries_constantCoeff {R : Type*} [CommRing R] (inv64 : R) :
    PowerSeries.constantCoeff (HSeries inv64) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, HSeries_coeff]
  simp

lemma map_HSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (inv64 : R) :
    PowerSeries.map f (HSeries inv64) = HSeries (f inv64) := by
  ext k
  rw [PowerSeries.coeff_map, HSeries_coeff, HSeries_coeff, map_mul, map_pow, map_natCast]

lemma powerSeries_pow_char_eq_expand (p : ℕ) [hp_fact : Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    f ^ p = f.expand p hp_fact.out.ne_zero := by
  have hp : p.Prime := hp_fact.out
  have : CharP ((ZMod p)⟦X⟧) p := ⟨fun n => by
    have hC : (n : (ZMod p)⟦X⟧) = PowerSeries.C (n : ZMod p) := by simp
    rw [hC, show PowerSeries.C (n : ZMod p) = 0 ↔ (n : ZMod p) = 0 from
      ⟨fun h => by simpa using congrArg PowerSeries.constantCoeff h, fun h => by rw [h, map_zero]⟩]
    exact CharP.cast_eq_zero_iff (ZMod p) p n⟩
  ext n
  set t : (ZMod p)⟦X⟧ := ((PowerSeries.trunc (n + 1) f : Polynomial (ZMod p)) : (ZMod p)⟦X⟧)
  set r : (ZMod p)⟦X⟧ := f - t
  have hf : f = t + r := by ring
  have hr_zero : ∀ j ≤ n, PowerSeries.coeff j r = 0 := by
    intro j hj
    simp only [r, t, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      if_pos (Nat.lt_succ_of_le hj), sub_self]
  have hrp_zero : PowerSeries.coeff n (r ^ p) = 0 := by
    have hp_ge : 1 ≤ p := hp.one_le
    have hrp : r ^ p = r * r ^ (p - 1) := by
      have h := pow_succ' r (p - 1)
      rwa [Nat.sub_add_cancel hp_ge] at h
    rw [hrp, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
    have hin : i ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
    rw [hr_zero i hin, zero_mul]
  have htp : t ^ p = ∑ k ∈ range (n + 1), PowerSeries.C (PowerSeries.coeff k f) * X ^ (p * k) := by
    have ht_sum : t = ∑ k ∈ range (n + 1), PowerSeries.C (PowerSeries.coeff k f) * X ^ k := by
      ext j
      rw [map_sum]
      simp only [t, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [ht_sum, sum_pow_char (R := (ZMod p)⟦X⟧) (p := p)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm k p]
  conv_lhs => rw [hf]
  rw [add_pow_char (R := (ZMod p)⟦X⟧) t r p, map_add, hrp_zero, add_zero, htp, map_sum]
  by_cases hdiv : p ∣ n
  · rcases hdiv with ⟨m, rfl⟩
    rw [PowerSeries.coeff_expand_mul]
    have hm_lt : m < p * m + 1 := by
      have hp_ge2 : 2 ≤ p := hp.two_le
      nlinarith
    rw [Finset.sum_eq_single m]
    · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    · intro k _ hkm
      have hne : p * k ≠ p * m := fun h => hkm (mul_left_cancel₀ hp.ne_zero h)
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr hm_lt) h
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hdiv]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ p * k := fun h => hdiv ⟨k, h⟩
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne]
end A181553.Cubic
namespace A181553.H3A

open scoped PowerSeries
open PowerSeries
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- The Euler derivative (t,d/dt). -/
noncomputable def theta (Y : R⟦X⟧) : R⟦X⟧ := X * d⁄dX R Y

lemma coeff_theta (Y : R⟦X⟧) (n : ℕ) : coeff n (theta Y) = (n : R) * coeff n Y := by
  cases n with
  | zero => simp [theta, coeff_zero_X_mul]
  | succ n => rw [theta, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The signature-four operator with its denominators cleared. -/
noncomputable def ode (Y : R⟦X⟧) : R⟦X⟧ :=
  16 * X * (1 - X) * d⁄dX R (d⁄dX R Y) + 16 * (1 - 2 * X) * d⁄dX R Y - 3 * Y

lemma X_mul_ode (Y : R⟦X⟧) :
    X * ode Y = PowerSeries.C 16 * theta (theta Y) -
      X * (PowerSeries.C 16 * (theta (theta Y) + theta Y) + PowerSeries.C 3 * Y) := by
  have hC16 : PowerSeries.C (R := R) 16 = 16 := map_ofNat _ _
  have hC3 : PowerSeries.C (R := R) 3 = 3 := map_ofNat _ _
  rw [hC16, hC3]
  simp only [ode, theta, Derivation.leibniz, derivative_X, smul_eq_mul]
  ring

lemma coeff_X_mul_ode_zero (Y : R⟦X⟧) : coeff 0 (X * ode Y) = 0 :=
  coeff_zero_X_mul _

lemma coeff_X_mul_ode_succ (Y : R⟦X⟧) (j : ℕ) :
    coeff (j + 1) (X * ode Y) =
      16 * ((j : R) + 1)^2 * coeff (j + 1) Y -
        (4 * (j : R) + 1) * (4 * (j : R) + 3) * coeff j Y := by
  rw [X_mul_ode, map_sub, coeff_succ_X_mul]
  simp only [map_add, coeff_C_mul, coeff_theta, Nat.cast_add, Nat.cast_one]
  ring

/-- Division-free recurrence for the checked cubic hypergeometric series. -/
lemma H_coeff_step (inv64 : R) (h64 : 64 * inv64 = 1) (j : ℕ) :
    16 * ((j : R) + 1)^2 * coeff (j + 1) (Cubic.HSeries inv64) =
      (4 * (j : R) + 1) * (4 * (j : R) + 3) * coeff j (Cubic.HSeries inv64) := by
  have hw := congrArg (Nat.cast : ℕ → R) (Finite.weight_step j)
  simp only [Finite.weight, Nat.centralBinom, show ∀ n, 2*(2*n)=4*n by intro; ring] at hw
  push_cast at hw
  rw [Cubic.HSeries_coeff, Cubic.HSeries_coeff, pow_succ]
  push_cast
  linear_combination 16 * inv64^j * inv64 * hw +
    ((4*(j:R)+1)*(4*j+3)*((4*j).choose (2*j):R)*((2*j).choose j:R)*inv64^j) * h64

/-- The truncation of a homogeneous solution retains only the boundary term. -/
theorem truncated_ode_boundary (Y : R⟦X⟧) (hY : ode Y = 0) (p : ℕ) (hp : 0 < p) :
    X * ode (Y.trunc p : R⟦X⟧) =
      PowerSeries.monomial p (-(16 * (p : R)^2 * coeff p Y)) := by
  have hstep (j : ℕ) := coeff_X_mul_ode_succ Y j
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_monomial, if_neg hp.ne]
  | succ j =>
    rw [coeff_X_mul_ode_succ, Polynomial.coeff_coe, Polynomial.coeff_coe,
      coeff_trunc, coeff_trunc, coeff_monomial]
    by_cases hj : j + 1 < p
    · rw [if_pos hj, if_pos (by omega : j < p), if_neg (by omega : j + 1 ≠ p)]
      have h := hstep j
      rw [hY, mul_zero, map_zero] at h
      exact h.symm
    · by_cases he : j + 1 = p
      · rw [if_neg hj, if_pos (by omega : j < p), if_pos he, mul_zero, zero_sub]
        have h := hstep j
        rw [hY, mul_zero, map_zero] at h
        rw [← sub_eq_zero.mp h.symm, ← he, Nat.cast_add, Nat.cast_one]
      · rw [if_neg hj, if_neg (by omega : ¬j < p), if_neg he, mul_zero, mul_zero, sub_zero]

/-- Homogeneous truncated equation whenever the square of the truncation length vanishes. -/
theorem truncated_ode (Y : R⟦X⟧) (hY : ode Y = 0) (p : ℕ) (hp : 0 < p)
    (hp2 : (p : R)^2 = 0) : ode (Y.trunc p : R⟦X⟧) = 0 := by
  have h := truncated_ode_boundary Y hY p hp
  rw [hp2, mul_zero, zero_mul, neg_zero, map_zero] at h
  ext j
  simpa only [coeff_succ_X_mul, map_zero] using congrArg (coeff (j + 1)) h

/-- The Wronskian in its displayed series variable. -/
noncomputable def wronskian (F H : R⟦X⟧) : R⟦X⟧ := F * d⁄dX R H - d⁄dX R F * H

/-- Abel's identity with the same denominator clearing as the ODE. -/
theorem abel_identity (F H : R⟦X⟧) :
    16 * d⁄dX R (X * (1 - X) * wronskian F H) = F * ode H - H * ode F := by
  simp only [ode, wronskian, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_X,
    smul_eq_mul]
  ring

section Residues

variable (p : ℕ)

abbrev B := ZMod (p ^ 2)
abbrev K := ZMod p

/-- Reduction of coefficients from modulus (p^2) to modulus (p). -/
def reduce : B p →+* K p := ZMod.castHom (dvd_pow_self p two_ne_zero) _

lemma prime_sq_zero : (p : B p)^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

variable [hp : Fact p.Prime]

lemma cast_mul_inv_of_not_dvd {u : ℕ} (hu : ¬ p ∣ u) :
    (u : B p) * (u : B p)⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm]
  exact hp.out.coprime_iff_not_dvd.mpr hu

lemma inv64_spec (hp2 : p ≠ 2) : (64 : B p) * (64 : B p)⁻¹ = 1 := by
  have hn : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  exact cast_mul_inv_of_not_dvd p (u := 64) (by
    intro h
    apply hn
    exact hp.out.dvd_of_dvd_pow (n := 6) h)

lemma inv16_spec (hp2 : p ≠ 2) : (16 : B p) * (16 : B p)⁻¹ = 1 := by
  have hn : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  exact cast_mul_inv_of_not_dvd p (u := 16) (by
    intro h
    apply hn
    exact hp.out.dvd_of_dvd_pow (n := 4) h)

/-- Infinite signature-four series modulo (p^2). -/
noncomputable def H : (B p)⟦X⟧ := Cubic.HSeries (64 : B p)⁻¹

/-- First digit polynomial modulo (p^2). -/
noncomputable def F : (B p)[X] := (H p).trunc p

/-- Reduction of the first digit polynomial. -/
noncomputable def f : (K p)[X] := (F p).map (reduce p)

theorem H_ode (hp2 : p ≠ 2) : ode (H p) = 0 := by
  apply X_mul_injective
  dsimp only
  rw [mul_zero]
  ext j
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul_ode_succ, map_zero, H, H_coeff_step _ (inv64_spec p hp2), sub_self]

/-- Homogeneous equation for (F), the finite part of identity (15). -/
theorem F_ode (hp2 : p ≠ 2) : ode (F p : (B p)⟦X⟧) = 0 :=
  truncated_ode (H p) (H_ode p hp2) p hp.out.pos (prime_sq_zero p)

end Residues

end A181553.H3A
namespace A181553.H3A

open scoped PowerSeries Polynomial
open PowerSeries

variable (p : ℕ)

private noncomputable def digitFactor (j : ℕ) : B p × B p :=
  let a := 4 * (j : B p) + 1
  let b := 4 * (j : B p) + 3
  let u := ((j + 1 : ℕ) : B p)⁻¹
  let v := (16 : B p)⁻¹
  (v * a * b * u^2, v * (4 * (a + b) * u^2 - 2 * a * b * u^3))

/-- Constant and linear coefficients of the normalized digit product, lifted to modulus (p^2). -/
noncomputable def digitProduct : ℕ → B p × B p
  | 0 => (1, 0)
  | j + 1 =>
    let P := digitProduct j
    let Q := digitFactor p j
    (P.1 * Q.1, P.1 * Q.2 + P.2 * Q.1)

/-- The correction polynomial, with coefficients lifted to modulus (p^2). -/
noncomputable def E₂ : (B p)[X] :=
  (PowerSeries.mk fun j ↦ (digitProduct p j).2).trunc p

/-- The correction polynomial over the residue field. -/
noncomputable def E : (K p)[X] := (E₂ p).map (reduce p)

private lemma digitFactor_eval (j : ℕ) (x : B p) (hx : x^2 = 0)
    (hi : ((j + 1 : ℕ) : B p) * ((j + 1 : ℕ) : B p)⁻¹ = 1)
    (h16 : (16 : B p) * (16 : B p)⁻¹ = 1) :
    16 * (((j + 1 : ℕ) : B p) + x)^2 *
      ((digitFactor p j).1 + x * (digitFactor p j).2) =
      (4 * ((j : B p) + x) + 1) * (4 * ((j : B p) + x) + 3) := by
  let a := 4 * (j : B p) + 1
  let b := 4 * (j : B p) + 3
  let i := ((j + 1 : ℕ) : B p)
  let u := i⁻¹
  let v := (16 : B p)⁻¹
  change 16 * (i + x)^2 * (v * a * b * u^2 +
    x * (v * (4 * (a + b) * u^2 - 2 * a * b * u^3))) = _
  rw [show (4 * ((j : B p) + x) + 1) = a + 4*x by dsimp [a]; ring,
    show (4 * ((j : B p) + x) + 3) = b + 4*x by dsimp [b]; ring]
  have hz : (i + x) * (u - x * u^2) = 1 := by
    linear_combination (1 - x*u) * hi - u^2 * hx
  have hN : (a + 4*x) * (b + 4*x) * (u - x*u^2)^2 * v =
      v * a * b * u^2 + x * (v * (4 * (a+b) * u^2 - 2*a*b*u^3)) := by
    calc
      _ = (a*b + 4*(a+b)*x) * (u^2 - 2*u^3*x) * v := by
        have h₁ : (a+4*x)*(b+4*x) = a*b + 4*(a+b)*x := by linear_combination 16 * hx
        have h₂ : (u-x*u^2)^2 = u^2 - 2*u^3*x := by linear_combination u^4 * hx
        rw [h₁, h₂]
      _ = _ := by linear_combination (-8*(a+b)*u^3*v) * hx
  rw [← hN]
  calc
    _ = (16 * v) * ((i + x) * (u - x*u^2))^2 * ((a + 4*x) * (b + 4*x)) := by ring
    _ = _ := by rw [h16, hz]; ring

private lemma digitProduct_eval_succ (j : ℕ) (x : B p) (hx : x^2 = 0) :
    (digitProduct p (j + 1)).1 + x * (digitProduct p (j + 1)).2 =
      ((digitProduct p j).1 + x * (digitProduct p j).2) *
        ((digitFactor p j).1 + x * (digitFactor p j).2) := by
  simp only [digitProduct]
  linear_combination -(digitProduct p j).2 * (digitFactor p j).2 * hx

private lemma block_shift_sq (a : ℕ) : ((p : B p) * (a : B p))^2 = 0 := by
  rw [mul_pow, prime_sq_zero, zero_mul]

variable [hp : Fact p.Prime]

private lemma digit_mul_inv (hp2 : p ≠ 2) {j : ℕ} (hj : j + 1 < p) (a : ℕ) :
    (16 * (((j + 1 : ℕ) : B p) + (p : B p) * (a : B p))^2) *
      ((16 : B p)⁻¹ * ((((j+1 : ℕ) : B p)⁻¹) -
        (p : B p) * (a : B p) * (((j+1 : ℕ) : B p)⁻¹)^2)^2) = 1 := by
  let i := ((j + 1 : ℕ) : B p)
  let x := (p : B p) * (a : B p)
  have hi : i * i⁻¹ = 1 :=
    cast_mul_inv_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (by omega) hj)
  have hz : (i + x) * (i⁻¹ - x * i⁻¹^2) = 1 := by
    linear_combination (1 - x*i⁻¹) * hi - i⁻¹^2 * block_shift_sq p a
  change 16 * (i+x)^2 * ((16 : B p)⁻¹ * (i⁻¹ - x*i⁻¹^2)^2) = 1
  calc
    _ = (16 * (16 : B p)⁻¹) * ((i+x)*(i⁻¹-x*i⁻¹^2))^2 := by ring
    _ = _ := by rw [inv16_spec p hp2, hz, one_pow, one_mul]

private lemma digitProduct_block (hp2 : p ≠ 2) (a j : ℕ) (hj : j < p) :
    coeff (j + p*a) (H p) = coeff (p*a) (H p) *
      ((digitProduct p j).1 + (p : B p)*(a : B p)*(digitProduct p j).2) := by
  induction j with
  | zero => simp [digitProduct]
  | succ j ih =>
    let x := (p : B p) * (a : B p)
    have hi : ((j+1 : ℕ) : B p) * ((j+1 : ℕ) : B p)⁻¹ = 1 :=
      cast_mul_inv_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (by omega) hj)
    have hf := digitFactor_eval p j x (block_shift_sq p a) hi (inv16_spec p hp2)
    have hs := H_coeff_step ((64 : B p)⁻¹) (inv64_spec p hp2) (j + p*a)
    have hindex : j + 1 + p*a = j + p*a + 1 := by omega
    rw [← hindex] at hs
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hs hf ⊢
    change _ * coeff (j+1+p*a) (H p) = _ * coeff (j+p*a) (H p) at hs
    rw [digitProduct_eval_succ p j x (block_shift_sq p a)]
    have hu : IsUnit (16 * ((j : B p) + 1 + x)^2) := by
      simpa only [Nat.cast_add, Nat.cast_one, x] using
        IsUnit.of_mul_eq_one _ (digit_mul_inv p hp2 hj a)
    apply hu.mul_right_cancel
    rw [ih (by omega : j < p)] at hs
    calc
      _ = (4 * ((j : B p) + x) + 1) * (4 * ((j : B p) + x) + 3) *
          (coeff (p*a) (H p) * ((digitProduct p j).1 + x*(digitProduct p j).2)) := by
            convert hs using 1; dsimp [x]; ring
      _ = _ := by rw [← hf]; ring

lemma digitProduct_const (hp2 : p ≠ 2) {j : ℕ} (hj : j < p) :
    (digitProduct p j).1 = coeff j (H p) := by
  have hc : coeff 0 (H p) = 1 := by simp [H, Cubic.HSeries_constantCoeff]
  simpa [hc] using (digitProduct_block p hp2 0 j hj).symm

/-- Identity (12) for an arbitrary upper block, including blocks with a nonunit leading term. -/
theorem digit_block (hp2 : p ≠ 2) (a j : ℕ) (hj : j < p) :
    coeff (j + p*a) (H p) =
      coeff (p*a) (H p) * (coeff j (H p) + (p : B p)*(a : B p)*(E₂ p).coeff j) := by
  rw [E₂, coeff_trunc, if_pos hj, coeff_mk, ← digitProduct_const p hp2 hj]
  exact digitProduct_block p hp2 a j hj

/-- Identification with the finite polynomial in the checked Brafman theorem. -/
theorem F_eq_hyperPolyMod (hp2 : p ≠ 2) :
    F p = hyperPolyMod p ((4 : B p)⁻¹) := by
  ext j
  rw [F, coeff_trunc, hyperPolyMod_coeff]
  by_cases hj : j < p
  · rw [if_pos hj, if_pos hj, hyperCoeffMod_quarter p hp2 hj, H, Cubic.HSeries_coeff]
  · rw [if_neg hj, if_neg hj]

/-- Series whose coefficient at (a) is (c_{pa}) modulo (p^2). -/
noncomputable def S : (B p)⟦X⟧ := PowerSeries.mk fun a ↦ coeff (p*a) (H p)

section Expand

variable {R : Type*} [CommRing R]

omit hp in
private lemma coeff_poly_mul_expand (hp0 : 0 < p) (q : R[X]) (Y : R⟦X⟧)
    (hq : ∀ i, p ≤ i → q.coeff i = 0) (a j : ℕ) (hj : j < p) :
    coeff (j+p*a) ((q : R⟦X⟧) * Y.expand p hp0.ne') = q.coeff j * coeff a Y := by
  rw [coeff_mul, Finset.sum_eq_single (j, p*a)]
  · rw [Polynomial.coeff_coe, coeff_expand_mul]
  · intro ⟨i, k⟩ hik hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hik
    simp only [Polynomial.coeff_coe]
    by_cases hi : i < p
    · by_cases hk : p ∣ k
      · obtain ⟨b, rfl⟩ := hk
        have h₁ := congrArg (· % p) hik
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h₁
        have h₂ : a = b := by
          apply Nat.eq_of_mul_eq_mul_left hp0
          omega
        exact (hne (by simp [h₁, h₂])).elim
      · rw [coeff_expand_of_not_dvd p hp0.ne' _ hk, mul_zero]
    · rw [hq i (by omega), zero_mul]
  · simp

end Expand

/-- The grouped first-order digit expansion, identity (13). -/
theorem digit_series (hp2 : p ≠ 2) :
    H p = (F p : (B p)⟦X⟧) * (S p).expand p hp.out.ne_zero +
      PowerSeries.C (p : B p) * ((E₂ p : (B p)⟦X⟧) * (theta (S p)).expand p hp.out.ne_zero) := by
  ext n
  obtain ⟨a, j, hj, rfl⟩ : ∃ a j, j < p ∧ n = j + p*a :=
    ⟨n/p, n%p, Nat.mod_lt n hp.out.pos, (Nat.mod_add_div n p).symm⟩
  have hF (i : ℕ) (hi : p ≤ i) : (F p).coeff i = 0 := by
    simp [F, coeff_trunc, Nat.not_lt.mpr hi]
  have hE (i : ℕ) (hi : p ≤ i) : (E₂ p).coeff i = 0 := by
    simp [E₂, coeff_trunc, Nat.not_lt.mpr hi]
  rw [map_add, coeff_C_mul, coeff_poly_mul_expand p hp.out.pos _ _ hF a j hj,
    coeff_poly_mul_expand p hp.out.pos _ _ hE a j hj, coeff_theta]
  rw [F, coeff_trunc, if_pos hj, S, coeff_mk, digit_block p hp2 a j hj]
  ring

lemma reduce_inv64 (hp2 : p ≠ 2) : reduce p ((64 : B p)⁻¹) = (64 : K p)⁻¹ := by
  have h := congrArg (reduce p) (inv64_spec p hp2)
  simp only [map_mul, map_ofNat, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

lemma H_reduce (hp2 : p ≠ 2) :
    PowerSeries.map (reduce p) (H p) = Cubic.HSeries (64 : K p)⁻¹ := by
  rw [H, Cubic.map_HSeries, reduce_inv64 p hp2]

/-- The block-leading series reduces to the original series by ordinary Lucas factorization. -/
theorem S_reduce (hp2 : p ≠ 2) :
    PowerSeries.map (reduce p) (S p) = PowerSeries.map (reduce p) (H p) := by
  rw [H_reduce p hp2]
  ext a
  rw [coeff_map, S, coeff_mk, ← coeff_map, H_reduce p hp2]
  have aux (i : ℕ) : ((2*(p*i)).choose (p*i) : K p) = ((2*i).choose i : K p) := by
    have h := congrArg (reduce p) (H4.NoBorrow.no_borrow p hp2 i i 0 0 hp.out.pos)
    simpa [reduce, ← two_mul, mul_left_comm, mul_comm, mul_assoc] using h
  rw [Cubic.HSeries_coeff, Cubic.HSeries_coeff, pow_mul, ZMod.pow_card]
  simp only [Nat.cast_mul]
  rw [show 4*(p*a)=2*(p*(2*a)) by ring, show 2*(p*a)=p*(2*a) by ring,
    aux, show p*(2*a) = 2*(p*a) by ring, aux, show 2*(2*a)=4*a by ring]

private lemma digitProduct_const_zero {r j : ℕ}
    (hr : reduce p (digitFactor p r).1 = 0) (hj : r < j) :
    reduce p (digitProduct p j).1 = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [digitProduct, map_mul]
    by_cases h : r = j
    · rw [← h, hr, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma digitProduct_linear_zero {r s j : ℕ} (hrs : r < s)
    (hr : reduce p (digitFactor p r).1 = 0) (hs : reduce p (digitFactor p s).1 = 0)
    (hj : s < j) : reduce p (digitProduct p j).2 = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [digitProduct, map_add, map_mul]
    rw [digitProduct_const_zero p hr (by omega : r < j), zero_mul, zero_add]
    by_cases h : s = j
    · rw [← h, hs, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma digitFactor_const_zero {r : ℕ} (h : p ∣ 4*r+1 ∨ p ∣ 4*r+3) :
    reduce p (digitFactor p r).1 = 0 := by
  have hcast (m : ℕ) (hm : p ∣ 4*r+m) : 4 * (r : K p) + (m : K p) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (4*r+m) p).mpr hm
  simp only [digitFactor, map_mul, map_add, map_natCast, map_ofNat, map_one, map_pow]
  rcases h with h | h
  · rw [show (4 * (r : K p) + 1) = 0 by simpa only [Nat.cast_one] using hcast 1 h]
    simp
  · rw [show (4 * (r : K p) + 3) = 0 by simpa only [Nat.cast_ofNat] using hcast 3 h]
    simp

private lemma digitFactor_roots (hp2 : p ≠ 2) :
    reduce p (digitFactor p (p/4)).1 = 0 ∧
      reduce p (digitFactor p (p-p/4-1)).1 = 0 := by
  have hodd := hp.out.odd_of_ne_two hp2
  have hm : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hm with hm | hm
  · exact ⟨digitFactor_const_zero p (Or.inl ⟨1, by omega⟩),
      digitFactor_const_zero p (Or.inr ⟨3, by omega⟩)⟩
  · exact ⟨digitFactor_const_zero p (Or.inr ⟨1, by omega⟩),
      digitFactor_const_zero p (Or.inl ⟨3, by omega⟩)⟩

/-- The two degree bounds from identity (14). -/
theorem degree_bounds (hp5 : 5 ≤ p) :
    (f p).natDegree ≤ p/4 ∧ (E p).natDegree ≤ p-p/4-1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hr, hs⟩ := digitFactor_roots p hp2
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [f, Polynomial.coeff_map, F, coeff_trunc]
    by_cases h : j < p
    · rw [if_pos h, ← digitProduct_const p hp2 h]
      exact digitProduct_const_zero p hr hj
    · rw [if_neg h, map_zero]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [E, Polynomial.coeff_map, E₂, coeff_trunc]
    by_cases h : j < p
    · rw [if_pos h, coeff_mk]
      exact digitProduct_linear_zero p (by omega) hr hs hj
    · rw [if_neg h, map_zero]

lemma f_eval_zero : (f p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, f, Polynomial.coeff_map, F, coeff_trunc, if_pos hp.out.pos]
  simp [H, Cubic.HSeries_constantCoeff]

end A181553.H3A
namespace A181553.H3A

open scoped PowerSeries Polynomial
open PowerSeries

variable (p : ℕ)

section Lift

variable [hp : Fact p.Prime]

private def liftCoeff (a : K p) : B p := (p : B p) * (a.val : B p)

private lemma liftCoeff_reduce (a : B p) : liftCoeff p (reduce p a) = (p : B p) * a := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : B p) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
  rw [← hn]
  rw [liftCoeff, map_natCast, ZMod.val_natCast, ← Nat.cast_mul, ← Nat.cast_mul]
  have h : p*n = p*(n%p) + p^2*(n/p) := by
    calc
      p*n = p*(n%p + p*(n/p)) := congrArg (p * ·) (Nat.mod_add_div n p).symm
      _ = _ := by ring
  rw [h, Nat.cast_add, Nat.cast_mul (p^2), ZMod.natCast_self, zero_mul, add_zero]

private lemma liftCoeff_injective : Function.Injective (liftCoeff p) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  intro a b h
  simp only [liftCoeff, ← Nat.cast_mul] at h
  have hlt (x : K p) : p*x.val < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp.out.pos
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.out.pos hv)

/-- The coefficientwise lift from modulus (p) followed by multiplication by (p). -/
noncomputable def pLift (Y : (K p)⟦X⟧) : (B p)⟦X⟧ :=
  PowerSeries.mk fun n ↦ liftCoeff p (coeff n Y)

/-- The multiplication-by-(p) result is independent of the chosen lift. -/
theorem pLift_map (Y : (B p)⟦X⟧) :
    pLift p (PowerSeries.map (reduce p) Y) = PowerSeries.C (p : B p) * Y := by
  ext n
  rw [pLift, coeff_mk, coeff_map, liftCoeff_reduce p, coeff_C_mul]

theorem pLift_injective : Function.Injective (pLift p) := by
  intro A B h
  ext n
  apply liftCoeff_injective p
  simpa only [pLift, coeff_mk] using congrArg (coeff n) h

lemma reduce_series_surjective : Function.Surjective (PowerSeries.map (reduce p)) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  intro Y
  refine ⟨PowerSeries.mk (fun n ↦ ((coeff n Y).val : B p)), ?_⟩
  ext n
  rw [coeff_map, coeff_mk, map_natCast, ZMod.natCast_zmod_val]

theorem pLift_add (A B : (K p)⟦X⟧) : pLift p (A+B) = pLift p A + pLift p B := by
  obtain ⟨a, rfl⟩ := reduce_series_surjective p A
  obtain ⟨b, rfl⟩ := reduce_series_surjective p B
  rw [← map_add, pLift_map, pLift_map, pLift_map, mul_add]

theorem pLift_zero : pLift p 0 = 0 := by
  ext n
  simp [pLift, liftCoeff]

end Lift

section Calculus

variable {R T : Type*} [CommRing R] [CommRing T]

lemma map_derivative (r : R →+* T) (Y : R⟦X⟧) :
    PowerSeries.map r (d⁄dX R Y) = d⁄dX T (PowerSeries.map r Y) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

lemma map_theta (r : R →+* T) (Y : R⟦X⟧) :
    PowerSeries.map r (theta Y) = theta (PowerSeries.map r Y) := by
  rw [theta, map_mul, PowerSeries.map_X, map_derivative, theta]

lemma derivative_expand (Y : R⟦X⟧) (hp0 : p ≠ 0) :
    d⁄dX R (Y.expand p hp0) =
      PowerSeries.C (p : R) * X^(p-1) * (d⁄dX R Y).expand p hp0 := by
  rw [expand_apply, derivative_subst (HasSubst.X_pow hp0), derivative_pow, derivative_X, mul_one,
    expand_apply]
  have h : (p : R⟦X⟧) = PowerSeries.C (p : R) := (map_natCast _ _).symm
  rw [h, mul_comm]

/-- Polynomial occurring in the mixed Wronskian after digit expansion. -/
noncomputable def correction (f e : R[X]) : R[X] :=
  Polynomial.X * (1 - Polynomial.X) * (f * e.derivative - f.derivative * e) +
    (1 - Polynomial.X) * f^2

lemma correction_map (r : R →+* T) (f e : R[X]) :
    (correction f e).map r = correction (f.map r) (e.map r) := by
  simp [correction, Polynomial.derivative_map]

lemma correction_coe (f e : R[X]) :
    (correction f e : R⟦X⟧) =
      X * (1-X) * wronskian (f : R⟦X⟧) (e : R⟦X⟧) + (1-X) * (f : R⟦X⟧)^2 := by
  simp [correction, wronskian, derivative_coe]

end Calculus

variable [hp : Fact p.Prime]

theorem pLift_derivative (Y : (K p)⟦X⟧) :
    d⁄dX (B p) (pLift p Y) = pLift p (d⁄dX (K p) Y) := by
  obtain ⟨a, rfl⟩ := reduce_series_surjective p Y
  rw [pLift_map, ← map_derivative, pLift_map, Derivation.leibniz, derivative_C]
  simp [smul_eq_mul]

/-- The residue-field polynomial (D) of §5. -/
noncomputable def D : (K p)[X] := correction (f p) (E p)

/-- The residue-field series (t^p S'(t^p)) of §5. -/
noncomputable def U : (K p)⟦X⟧ :=
  (theta (PowerSeries.map (reduce p) (S p))).expand p hp.out.ne_zero

/-- The integrated Wronskian before identifying (D). -/
theorem mixed_wronskian_correction (hp2 : p ≠ 2) :
    X * (1-X) * wronskian (F p : (B p)⟦X⟧) (H p) =
      pLift p (U p * (D p : (K p)⟦X⟧)) := by
  let F₀ := (F p : (B p)⟦X⟧)
  let E₀ := (E₂ p : (B p)⟦X⟧)
  let P := PowerSeries.C (p : B p)
  let A := (S p).expand p hp.out.ne_zero
  let T₀ := (theta (S p)).expand p hp.out.ne_zero
  let V := (d⁄dX (B p) (S p)).expand p hp.out.ne_zero
  have hmap : PowerSeries.map (reduce p) (T₀ * (correction (F p) (E₂ p) : (B p)⟦X⟧)) =
      U p * (D p : (K p)⟦X⟧) := by
    rw [map_mul, ← Polynomial.polynomial_map_coe, correction_map]
    simp only [T₀, U, D, f, E, map_expand, map_theta]
  rw [← hmap, pLift_map, correction_coe]
  change X * (1-X) * wronskian F₀ (H p) =
    P * (T₀ * (X * (1-X) * wronskian F₀ E₀ + (1-X) * F₀^2))
  have hH : H p = F₀ * A + P * (E₀ * T₀) := digit_series p hp2
  have hP : P^2 = 0 := by
    change (PowerSeries.C (p : B p))^2 = 0
    rw [← map_pow, prime_sq_zero, map_zero]
  have hdA : d⁄dX (B p) A = P * X^(p-1) * V :=
    derivative_expand p (S p) hp.out.ne_zero
  have hdT : P * d⁄dX (B p) T₀ = 0 := by
    dsimp only [T₀]
    rw [derivative_expand, ← mul_assoc, ← mul_assoc]
    change P*P * X^(p-1) * _ = 0
    rw [← sq, hP, zero_mul, zero_mul]
  have hXV : X * X^(p-1) * V = T₀ := by
    rw [show X * X^(p-1) = (X : (B p)⟦X⟧)^p by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]]
    simp [T₀, theta, map_mul, V]
  rw [hH]
  simp only [wronskian, map_add, Derivation.leibniz, smul_eq_mul,
    show d⁄dX (B p) P = 0 from derivative_C, mul_zero, add_zero, hdA]
  linear_combination (1-X)*P*F₀^2 * hXV + X*(1-X)*F₀*E₀ * hdT

/-- The integrated mixed Wronskian has zero derivative by the two homogeneous ODEs. -/
theorem derivative_mixed_wronskian_zero (hp2 : p ≠ 2) :
    d⁄dX (B p) (X * (1-X) * wronskian (F p : (B p)⟦X⟧) (H p)) = 0 := by
  have h := abel_identity (F p : (B p)⟦X⟧) (H p)
  rw [F_ode p hp2, H_ode p hp2, mul_zero, mul_zero, sub_zero] at h
  have hu : IsUnit (16 : (B p)⟦X⟧) := by
    simpa only [map_ofNat] using
      (IsUnit.of_mul_eq_one _ (inv16_spec p hp2)).map (PowerSeries.C (R := B p))
  exact hu.mul_left_cancel (h.trans (mul_zero _).symm)

private lemma U_ne_zero (hp5 : 5 ≤ p) : U p ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  intro h
  have hz := congrArg (coeff (p*1)) h
  rw [U, coeff_expand_mul, coeff_theta, Nat.cast_one, one_mul, S_reduce p hp2,
    H_reduce p hp2, Cubic.HSeries_coeff, pow_one, map_zero] at hz
  change (12 : K p) * (64 : K p)⁻¹ = 0 at hz
  have h₂ : (2 : K p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₃ : (3 : K p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h₁₂ : (12 : K p) ≠ 0 := by
    rw [show (12 : K p) = 2*2*3 by ring]
    exact mul_ne_zero (mul_ne_zero h₂ h₂) h₃
  have h₆₄ : (64 : K p) ≠ 0 := by
    have h := congrArg (reduce p) (inv64_spec p hp2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  exact (mul_ne_zero h₁₂ (inv_ne_zero h₆₄)) hz

private lemma derivative_U : d⁄dX (K p) (U p) = 0 := by
  rw [U, derivative_expand, ZMod.natCast_self, map_zero, zero_mul, zero_mul]

/-- Abel's equation forces the correction polynomial to have zero derivative. -/
theorem D_derivative_zero (hp5 : 5 ≤ p) : (D p).derivative = 0 := by
  have hab := derivative_mixed_wronskian_zero p (by omega)
  rw [mixed_wronskian_correction p (by omega), pLift_derivative, ← pLift_zero p] at hab
  have hab := pLift_injective p hab
  rw [Derivation.leibniz, derivative_U, smul_zero, add_zero, smul_eq_mul,
    derivative_coe] at hab
  exact Polynomial.coe_eq_zero_iff.mp ((mul_eq_zero.mp hab).resolve_left (U_ne_zero p hp5))

private lemma D_natDegree (hp5 : 5 ≤ p) : (D p).natDegree ≤ p := by
  open Polynomial in
  have h₁ : (1 - (Polynomial.X : (K p)[X])).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  obtain ⟨hf, he⟩ := degree_bounds p hp5
  have hfd := (natDegree_derivative_le (f p)).trans (Nat.sub_le_sub_right hf 1)
  have hed := (natDegree_derivative_le (E p)).trans (Nat.sub_le_sub_right he 1)
  have h₂ : ((Polynomial.X : (K p)[X]) * (1-Polynomial.X)).natDegree ≤ 2 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)
  have h₃ := (natDegree_mul_le (p := f p) (q := (E p).derivative)).trans (Nat.add_le_add hf hed)
  have h₄ := (natDegree_mul_le (p := (f p).derivative) (q := E p)).trans (Nat.add_le_add hfd he)
  have h₅ := (natDegree_pow_le (p := f p) (n := 2)).trans (Nat.mul_le_mul_left 2 hf)
  unfold D correction
  calc
    _ ≤ _ := natDegree_add_le ..
    _ ≤ p := by
      apply max_le
      · refine (natDegree_mul_le ..).trans ?_
        have h := (natDegree_sub_le _ _).trans (max_le_max h₃ h₄)
        omega
      · exact (natDegree_mul_le ..).trans (by omega)

private lemma determine_polynomial (Q : (K p)[X]) (hdeg : Q.natDegree ≤ p)
    (hder : Q.derivative = 0) (h0 : Q.eval 0 = 1) (h1 : Q.eval 1 = 0) :
    Q = 1 - Polynomial.X^p := by
  open Polynomial in
  have hsmall (n : ℕ) (hn : 0 < n) (hnp : n < p) : Q.coeff n = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hc := congrArg (fun q : (K p)[X] ↦ q.coeff j) hder
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ] at hc
    have hz : ((j+1 : ℕ) : K p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff (j+1) p).not.mpr (Nat.not_dvd_of_pos_of_lt hn hnp)
    exact (mul_eq_zero.mp hc).resolve_right hz
  have hform : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff p) * Polynomial.X^p := by
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n = 0
    · subst n
      simp [hp.out.ne_zero.symm]
    · by_cases hnp : n = p
      · subst n
        simp [hp.out.ne_zero]
      · have hz : Q.coeff n = 0 := by
          by_cases h : n < p
          · exact hsmall n (Nat.pos_of_ne_zero hn) h
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hn, hnp, hz]
  have ha : Q.coeff 0 = 1 := (Polynomial.coeff_zero_eq_eval_zero Q).trans h0
  have hb : Q.coeff p = -1 := by
    rw [hform, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ha] at h1
    linear_combination h1
  rw [hform, ha, hb, map_one, map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg]

/-- Identity (16), determined from the homogeneous equations and the two endpoint values. -/
theorem D_eq (hp5 : 5 ≤ p) : D p = 1 - Polynomial.X^p := by
  apply determine_polynomial p _ (D_natDegree p hp5) (D_derivative_zero p hp5)
  · simp [D, correction, f_eval_zero p]
  · simp [D, correction]

/-- Identity (17) in Frobenius form. -/
theorem mixed_finite_infinite_wronskian (hp5 : 5 ≤ p) :
    X * (1-X) * wronskian (F p : (B p)⟦X⟧) (H p) =
      pLift p ((X * (1-X) * d⁄dX (K p) (PowerSeries.map (reduce p) (H p)))^p) := by
  rw [mixed_wronskian_correction p (by omega), D_eq p hp5,
    Cubic.powerSeries_pow_char_eq_expand p, U, S_reduce p (by omega)]
  simp only [theta, map_mul, map_sub, map_one, expand_X,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  congr 1
  ring

end A181553.H3A
end
section
namespace A181553.Finite
noncomputable section
open Polynomial Finset
variable {R : Type*} [CommRing R] {h : R}

lemma finiteStep (hh : 2*h = 1) (r s m : ℕ) (hm : ((m:R)+1)^2 = 0) :
    ((r:R)+1)^2 * phi h (r+1) s m = ((r:R)*(r+1)+3*h^4) * phi h r s m := by
  let f (k : ℕ) := c h k * ((k:R)*(k+1)+3*h^4) * row R r s k
  have hz : f m = 0 := by
    unfold f
    rw [mul_comm (c h m), ← c_step hh, hm, zero_mul, zero_mul]
  have ht : ∑ k ∈ range (m+1), (f k - (k:R)^2 * c h k * row R r s (k-1)) = 0 := by
    rw [sum_sub_distrib, sum_range_succ, hz, add_zero, sum_range_succ', sub_eq_zero]
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      Nat.add_sub_cancel, Nat.cast_succ, c_step hh, f, mul_comm (c h _)]
  rw [phi, phi, Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  rw [← neg_zero, ← ht, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  cases k with
  | zero =>
    cases r <;> simp [f, row]
  | succ k =>
    simp only [f, Nat.cast_succ, Nat.add_sub_cancel]
    linear_combination c h (k+1) * row_step (R := R) r s k

lemma finiteProduct {m : ℕ} (hh : 2*h = 1) (hm : ((m:R)+1)^2 = 0)
    (hu : ∀ j : ℕ, 0 < j → j ≤ m → IsUnit (j:R)) :
    let f := PowerSeries.trunc (m+1) (H h)
    ∑ k ∈ range (m+1), C (C (c h k)) * brafmanTerm k = C f * f.map C := by
  intro f
  ext s r
  rw [coeff_C_mul, coeff_map, coeff_mul_C]
  simp only [f, PowerSeries.coeff_trunc, H, PowerSeries.coeff_mk, finsetSum_coeff,
    coeff_C_mul, bcoeff]
  by_cases hs : s < m+1
  · rw [if_pos hs]
    by_cases hr : r < m+1
    · rw [if_pos hr]
      change phi h r s m = _
      induction r with
      | zero =>
        rw [phi, sum_eq_single s]
        · simp [row, ← two_mul, pow_mul]
        · intro k _ hn
          rcases lt_or_gt_of_ne hn with hk|hk <;> simp [row, Nat.choose_eq_zero_of_lt hk]
        · simp [hs]
      | succ r ih =>
        have u := hu (r+1) (by omega) (by omega)
        rw [Nat.cast_succ] at u
        apply (u.pow 2).mul_right_inj.mp
        rw [finiteStep hh _ _ _ hm, ih (by omega), ← mul_assoc, ← c_step hh, mul_assoc]
    rw [if_neg hr, zero_mul]
    exact sum_eq_zero fun k hk ↦ by
      simp [row, Nat.choose_eq_zero_of_lt (show k < r by have := mem_range.mp hk; omega)]
  rw [if_neg hs, mul_zero]
  exact sum_eq_zero fun k hk ↦ by
    simp [row, Nat.choose_eq_zero_of_lt (show k < s by have := mem_range.mp hk; omega)]

lemma normCoeff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    c ((2:H3A.B p)⁻¹) k = ((((4*k).choose (2*k)*(2*k).choose k:ℕ):H3A.B p) *
      (64:H3A.B p)⁻¹ ^ k) := by
  have hh : 2 * (2:H3A.B p)⁻¹ = 1 := H3A.cast_mul_inv_of_not_dvd p (u := 2)
    (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  have he : (2:H3A.B p)⁻¹^6 = (64:H3A.B p)⁻¹ := by
    apply (IsUnit.of_mul_eq_one _ (H3A.inv64_spec p hp2)).mul_right_inj.mp
    rw [H3A.inv64_spec p hp2, show (64:H3A.B p) = 2^6 by norm_num, ← mul_pow, hh, one_pow]
  rw [c, he, weight, Nat.centralBinom, Nat.centralBinom, show 2*(2*k)=4*k by ring]

end
end A181553.Finite

namespace A181553
open Finset Polynomial
theorem a181553_brafman_mod_p_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {B : Type*} [CommRing B]
    [Algebra (ZMod (p ^ 2)) B] (u v : B) :
    ∑ k ∈ range p,
      algebraMap (ZMod (p ^ 2)) B
        ((((4 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
          ((64 : ZMod (p ^ 2))⁻¹) ^ k) *
        trinomLeg k (u + v - 2 * u * v) (u * (1 - u) * v * (1 - v)) =
      aeval u (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹)) *
        aeval v (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹)) := by
  have hp := Fact.out (p := p.Prime)
  have hh := H3A.cast_mul_inv_of_not_dvd p (u := 2)
    (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  norm_num at hh
  have hm : (((p-1:ℕ):ZMod (p^2))+1)^2 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, H3A.prime_sq_zero]
  have he := Finite.finiteProduct hh hm (fun j hj hj' ↦ H4.Blocks.isUnit_natCast p hj (by omega))
  dsimp only at he
  have heq : Finite.H ((2:ZMod (p^2))⁻¹) = H3A.H p := by
    ext n
    rw [Finite.H, PowerSeries.coeff_mk, Finite.normCoeff p hp2, H3A.H, Cubic.HSeries_coeff]
  rw [Nat.sub_add_cancel hp.one_le, heq, ← H3A.F, H3A.F_eq_hyperPolyMod p hp2] at he
  let g := eval₂RingHom (aeval u : (ZMod (p^2))[X] →ₐ[ZMod (p^2)] B).toRingHom v
  have hC (f : (ZMod (p^2))[X]) : g (C f) = aeval u f := eval₂_C _ _
  have hX : g X = v := eval₂_X _ _
  have hmap (f : (ZMod (p^2))[X]) : g (f.map C) = aeval v f := by
    rw [show g (f.map C) = eval₂ (aeval u).toRingHom v (f.map C) from rfl, eval₂_map]
    have hc : (aeval u : (ZMod (p^2))[X] →ₐ[ZMod (p^2)] B).toRingHom.comp C =
        algebraMap (ZMod (p^2)) B := by ext; simp
    rw [hc]; rfl
  have ht := congrArg g he
  rw [map_sum, map_mul, hC, hmap] at ht
  rw [← ht]
  apply sum_congr rfl
  intro k _
  rw [map_mul g, hC, aeval_C, Finite.normCoeff p hp2, brafmanTerm, map_trinomLeg]
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat, hC, aeval_X, hX]
end A181553
end
section

namespace A181553.H3A
open Polynomial Finset
variable (p : ℕ) [hp : Fact p.Prime]

lemma Fzero : (F p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, F, PowerSeries.coeff_trunc, if_pos hp.out.pos]
  simp [H, Cubic.HSeries_coeff]

lemma degree_f (h5 : 5 ≤ p) : (f p).natDegree = p/4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_bounds p h5).1
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  rw [f, coeff_map, F, PowerSeries.coeff_trunc, if_pos (by omega), H, Cubic.HSeries_coeff]
  have hu := ((H4.MidExpansion.choose_unit p (d:=4*(p/4)) (j:=2*(p/4))
    (by omega) (by omega)).mul (H4.MidExpansion.choose_unit p (by omega) (by omega : p/4 ≤ 2*(p/4))))
  rw [Nat.cast_mul]
  exact ((hu.mul ((isUnit_of_mul_isUnit_right (show IsUnit
    ((64:B p)*64⁻¹) by rw [inv64_spec p (by omega)]; exact isUnit_one)).pow _)).map (reduce p)).ne_zero

lemma reflectF (h2 : p ≠ 2) :
    (F p).comp (1-X) = C ((F p).eval 1) * F p := by
  have he := a181553_brafman_mod_p_sq p h2 (X:(B p)[X]) 1
  have ht (k : ℕ) : trinomLeg k (1-X : (B p)[X]) 0 = (1-X)^k := by
    unfold trinomLeg
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · simp
  rw [show (X:(B p)[X])+1-2*X*1=1-X by ring, sub_self, mul_zero, aeval_X_left_apply,
    ← F_eq_hyperPolyMod p h2] at he
  have hone : aeval (1:(B p)[X]) (F p) = C ((F p).eval 1) := by
    rw [aeval_def, show (1:(B p)[X])=C 1 by simp, algebraMap_eq, eval₂_at_apply]
  rw [hone, mul_comm (F p)] at he
  simp only [ht] at he
  rw [← he, F_eq_hyperPolyMod p h2, hyperPolyMod, Polynomial.sum_comp]
  apply sum_congr rfl
  intro k hk
  rw [mul_comp, C_comp, pow_comp, X_comp, hyperCoeffMod_quarter p h2 (mem_range.mp hk)]
  rfl

lemma Fsign (h5 : 5 ≤ p) : (F p).eval 1 = (-1:B p)^(p/4) := by
  have hr := reflectF p (by omega)
  have hs : (F p).eval 1 ^ 2 = 1 := by
    have ht := congrArg (eval 1) hr
    simpa [Fzero, sq] using ht.symm
  have hred : (f p).comp (1-X) = C (reduce p ((F p).eval 1)) * f p := by
    simpa only [f, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C] using
      congrArg (Polynomial.map (reduce p)) hr
  have hd : (1-X : (K p)[X]).natDegree = 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · compute_degree!
    · simp [coeff_one]
  have hl : (1-X : (K p)[X]).leadingCoeff = -1 := by
    rw [leadingCoeff, hd]; simp [coeff_one]
  have he := congrArg leadingCoeff hred
  rw [leadingCoeff_comp (by omega), hl, degree_f p h5, leadingCoeff_mul, leadingCoeff_C,
    mul_comm (f p).leadingCoeff] at he
  have hf : (f p).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h ↦ by
    have := degree_f p h5; rw [h, natDegree_zero] at this; omega)
  have he' : reduce p ((F p).eval 1) = (-1:K p)^(p/4) := (mul_right_cancel₀ hf he).symm
  have hu : IsUnit ((F p).eval 1 + (-1:B p)^(p/4)) := by
    apply H4.SqZero.isUnit_of_red_ne_zero p
    change reduce p _ ≠ 0
    rw [map_add, he', map_pow, map_neg, map_one, ← two_mul]
    exact mul_ne_zero (by exact_mod_cast H4.MidArith.natCast_ne_zero_of_lt p (by decide : 0 < 2) (by omega))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply sub_eq_zero.mp
  apply hu.mul_left_eq_zero.mp
  rw [mul_comm, ← sq_sub_sq, hs, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, sub_self]

lemma charSign (h2 : p ≠ 2) : jacobiSym (-2) p = (-1:ℤ)^(p/4) := by
  have ho := hp.out.odd_of_ne_two h2
  rw [show (-2:ℤ) = -1*2 by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_one ho, jacobiSym.at_two ho]
  have h := Nat.odd_iff.mp ho
  have he : (p : ZMod 4) = ((p%4:ℕ):ZMod 4) := (ZMod.natCast_mod _ _).symm
  rw [he, ← ZMod.natCast_mod p 8]
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h
  all_goals rw [h, show p%4 = p%8%4 by omega, h]
  · rw [(show Even (p/4) from ⟨p/8, by omega⟩).neg_one_pow]; decide
  · rw [(show Even (p/4) from ⟨p/8, by omega⟩).neg_one_pow]; decide
  · rw [(show Odd (p/4) from ⟨p/8, by omega⟩).neg_one_pow]; decide
  · rw [(show Odd (p/4) from ⟨p/8, by omega⟩).neg_one_pow]; decide
end A181553.H3A
end
section
namespace A181553
open Polynomial
lemma a181553_reflection_mod_p_sq (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : 5 ≤ p) :
    C (jacobiSym (-2) p : ZMod (p ^ 2)) *
      (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹)).comp (1 - X) =
      hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹) := by
  rw [← H3A.F_eq_hyperPolyMod p h2, H3A.reflectF p h2, H3A.Fsign p h5, H3A.charSign p h2,
    ← mul_assoc, ← map_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_mul_neg,
    one_mul, one_pow, map_one, one_mul]

/-- Midpoint vanishing mod `p²`: when `(-2 / p) = -1` (i.e. `p ≡ 5, 7 (mod 8)`),
`H_{p, 1/4}(1/2) = 0` in `ZMod (p²)`. -/
theorem a181553_midpoint_zero_of_jacobi_neg (p : ℕ) [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : 5 ≤ p) (hjac : jacobiSym (-2) p = -1) :
    (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹)).eval ((2 : ZMod (p ^ 2))⁻¹) = 0 := by
  have h2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := H3A.cast_mul_inv_of_not_dvd p (u := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : (1 : ZMod (p ^ 2)) - (2 : ZMod (p ^ 2))⁻¹ = (2 : ZMod (p ^ 2))⁻¹ := by
    calc (1 : ZMod (p ^ 2)) - (2 : ZMod (p ^ 2))⁻¹
        = (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ - (2 : ZMod (p ^ 2))⁻¹ := by rw [h2]
      _ = (2 : ZMod (p ^ 2))⁻¹ := by ring
  have href := congrArg (Polynomial.eval ((2 : ZMod (p ^ 2))⁻¹)) (a181553_reflection_mod_p_sq p hp2 h5)
  rw [hjac, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X, hhalf] at href
  push_cast at href
  have h2val : (2 : ZMod (p ^ 2)) *
      (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹)).eval ((2 : ZMod (p ^ 2))⁻¹) = 0 := by
    linear_combination -href
  have hunit2 : IsUnit (2 : ZMod (p ^ 2)) :=
    IsUnit.of_mul_eq_one _ h2
  exact hunit2.mul_right_eq_zero.mp h2val

/-- Midpoint derivative vanishing mod `p²`: when `(-2 / p) = 1` (i.e. `p ≡ 1, 3 (mod 8)`),
`H'_{p, 1/4}(1/2) = 0` in `ZMod (p²)`. -/
theorem a181553_midpoint_deriv_zero_of_jacobi_pos (p : ℕ) [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (h5 : 5 ≤ p) (hjac : jacobiSym (-2) p = 1) :
    (derivative (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹))).eval ((2 : ZMod (p ^ 2))⁻¹) = 0 := by
  have h2 : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 := H3A.cast_mul_inv_of_not_dvd p (u := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : (1 : ZMod (p ^ 2)) - (2 : ZMod (p ^ 2))⁻¹ = (2 : ZMod (p ^ 2))⁻¹ := by
    calc (1 : ZMod (p ^ 2)) - (2 : ZMod (p ^ 2))⁻¹
        = (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ - (2 : ZMod (p ^ 2))⁻¹ := by rw [h2]
      _ = (2 : ZMod (p ^ 2))⁻¹ := by ring
  have href := a181553_reflection_mod_p_sq p hp2 h5
  rw [hjac] at href
  simp only [Int.cast_one, map_one, one_mul] at href
  have hder := congrArg (fun Q => (derivative Q).eval ((2 : ZMod (p ^ 2))⁻¹)) href
  simp only [derivative_comp, derivative_sub, derivative_one, derivative_X, eval_mul, eval_comp,
    eval_sub, eval_one, eval_X, eval_zero, hhalf] at hder
  have h2val : (2 : ZMod (p ^ 2)) *
      (derivative (hyperPolyMod p ((4 : ZMod (p ^ 2))⁻¹))).eval ((2 : ZMod (p ^ 2))⁻¹) = 0 := by
    linear_combination -hder
  have hunit2 : IsUnit (2 : ZMod (p ^ 2)) :=
    IsUnit.of_mul_eq_one _ h2
  exact hunit2.mul_right_eq_zero.mp h2val


end A181553
section
namespace A181553.H3
open Finset Polynomial
open scoped QuadraticAlgebra
noncomputable section

abbrev Dual (R : Type*) [CommRing R] := QuadraticAlgebra R 0 0

section FirstOrder
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra S R]

lemma dual_pow_succ (a b : R) (n : ℕ) :
    (⟨a,b⟩ : Dual R) ^ (n+1) = ⟨a^(n+1), ((n+1 : ℕ) : R) * a^n*b⟩ := by
  induction n with
  | zero => apply QuadraticAlgebra.ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    apply QuadraticAlgebra.ext
    · simp [pow_succ]
    · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero, Nat.cast_succ]
      ring

lemma dual_pow (a b : R) (n : ℕ) :
    (⟨a,b⟩ : Dual R)^n = ⟨a^n, (n : R)*a^(n-1)*b⟩ := by
  cases n with
  | zero => apply QuadraticAlgebra.ext <;> simp
  | succ n => simpa only [Nat.succ_sub_one] using dual_pow_succ a b n

/-- First-order evaluation of a polynomial over any base ring. -/
lemma aeval_dual (P : S[X]) (a b : R) :
    aeval (⟨a,b⟩ : Dual R) P =
      ⟨aeval a P, aeval a P.derivative * b⟩ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
    apply QuadraticAlgebra.ext <;> simp [add_mul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    have hc : algebraMap S (Dual R) c =
        (⟨algebraMap S R c, 0⟩ : Dual R) := rfl
    simp only [map_mul, map_pow, aeval_C, aeval_X, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_X_pow, map_natCast,
      dual_pow, hc]
    apply QuadraticAlgebra.ext <;> simp; ring

/-- A sum of dual numbers can be projected using an additive map. -/
lemma dual_im_sum {ι : Type*} (t : Finset ι) (f : ι → Dual R) :
    (∑ i ∈ t, f i).im = ∑ i ∈ t, (f i).im := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

lemma dual_re_sum {ι : Type*} (t : Finset ι) (f : ι → Dual R) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

end FirstOrder

section Coordinates
variable {R : Type*} [CommRing R]

/-- Cleared perturbation of the special Brafman coordinates.
Here d=1/196, a=alpha, b=beta. Perturbations are 1 and 2401,
so the common scaling is 1+1960*s*epsilon. -/
lemma special_coordinates (s d : R) (hs : s^2 = 6) (hd : 196*d = 1) :
    let a := (98-40*s)*d
    let b := 98*d
    let u : Dual R := ⟨a,1⟩
    let v : Dual R := ⟨b,2401⟩
    let l : Dual R := ⟨1,1960*s⟩
    u+v-2*u*v = l * algebraMap R (Dual R) b ∧
    u*(1-u)*v*(1-v) = l^2 * algebraMap R (Dual R) (d^2) := by
  dsimp only
  let a := (98-40*s)*d
  let b := 98*d
  change (⟨a,1⟩ : Dual R)+⟨b,2401⟩-2*⟨a,1⟩*⟨b,2401⟩ =
      ⟨1,1960*s⟩ * algebraMap R (Dual R) b ∧
    (⟨a,1⟩ : Dual R)*(1-⟨a,1⟩)*⟨b,2401⟩*(1-⟨b,2401⟩) =
      (⟨1,1960*s⟩ : Dual R)^2 * algebraMap R (Dual R) (d^2)
  have hb : 2*b = 1 := by dsimp [b]; linear_combination hd
  have ha : 1-2*a = 80*s*d := by dsimp [a]; linear_combination -hd
  have hpa : a*(1-a) = 4*d^2 := by
    have h : 1-a = (98+40*s)*d := by dsimp [a]; linear_combination -hd
    rw [h]
    dsimp [a]
    linear_combination -1600*d^2*hs
  have hpb : 4*(b*(1-b)) = 1 := by
    linear_combination -(2*b-1)*hb
  constructor
  · apply QuadraticAlgebra.ext
    · simp
      linear_combination -a*hb
    · simp
      have h : 2401*(80*s*d) = 1960*s*b := by dsimp [b]; ring
      linear_combination -hb + 2401*ha + h
  · apply QuadraticAlgebra.ext
    · simp [pow_two]
      linear_combination (b*(1-b))*hpa + d^2*hpb
    · simp [pow_two]
      linear_combination -2401*a*(1-a)*hb + b*(1-b)*ha +
        20*s*d*hpb - 20*s*d*hd

end Coordinates

section WeightedBridge
variable {R : Type*} [CommRing R]

/-- Finite weighted bridge (29), multiplied by 49*s.
All divisions are represented by base-ring inverse parameters. -/
lemma weighted_brafman_cleared (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    [Algebra (ZMod (p^2)) R] (s d : R) (hs : s^2 = 6) (hd : 196*d = 1) :
    let F := hyperPolyMod p ((4 : ZMod (p^2))⁻¹)
    let a := (98-40*s)*d
    let b := 98*d
    let c := fun k : ℕ => algebraMap (ZMod (p^2)) R
      ((((4*k).choose (2*k) * (2*k).choose k : ℕ) : ZMod (p^2)) *
        ((64 : ZMod (p^2))⁻¹)^k)
    let q := fun k : ℕ => c k * d^k * trinomLeg k (98 : R) 1
    49*s*(∑ k ∈ range p, (40*(k : R)+3)*q k) =
      147*s*aeval a F*aeval b F + aeval a F.derivative*aeval b F +
        2401*aeval a F*aeval b F.derivative := by
  dsimp only
  let F := hyperPolyMod p ((4 : ZMod (p^2))⁻¹)
  let a := (98-40*s)*d
  let b := 98*d
  let c := fun k : ℕ => algebraMap (ZMod (p^2)) R
    ((((4*k).choose (2*k) * (2*k).choose k : ℕ) : ZMod (p^2)) *
      ((64 : ZMod (p^2))⁻¹)^k)
  let q := fun k : ℕ => c k * d^k * trinomLeg k (98 : R) 1
  let u : Dual R := ⟨a,1⟩
  let v : Dual R := ⟨b,2401⟩
  let l : Dual R := ⟨1,1960*s⟩
  change 49*s*(∑ k ∈ range p, (40*(k : R)+3)*q k) =
    147*s*aeval a F*aeval b F + aeval a F.derivative*aeval b F +
      2401*aeval a F*aeval b F.derivative
  have hcoords : u+v-2*u*v = l*algebraMap R (Dual R) b ∧
      u*(1-u)*v*(1-v) = l^2*algebraMap R (Dual R) (d^2) :=
    special_coordinates s d hs hd
  have hterm (k : ℕ) :
      algebraMap (ZMod (p^2)) (Dual R)
        ((((4*k).choose (2*k) * (2*k).choose k : ℕ) : ZMod (p^2)) *
          ((64 : ZMod (p^2))⁻¹)^k) *
        trinomLeg k (u+v-2*u*v) (u*(1-u)*v*(1-v)) =
      (⟨q k,1960*s*(k : R)*q k⟩ : Dual R) := by
    rw [hcoords.1,hcoords.2,trinomLeg_scale]
    have hscale : trinomLeg k b (d^2) = d^k*trinomLeg k (98 : R) 1 := by
      simpa [b, mul_comm d (98 : R)] using trinomLeg_scale k d (98 : R) 1
    rw [← map_trinomLeg (algebraMap R (Dual R)), hscale]
    change (⟨c k,0⟩ : Dual R) * (l^k * ⟨d^k*trinomLeg k (98 : R) 1,0⟩) = _
    dsimp only [l]
    rw [dual_pow]
    apply QuadraticAlgebra.ext <;> simp [q] <;> ring
  have h := a181553_brafman_mod_p_sq p hp2 u v
  simp_rw [hterm] at h
  change (∑ k ∈ range p, (⟨q k,1960*s*(k : R)*q k⟩ : Dual R)) =
    aeval (⟨a,1⟩ : Dual R) F * aeval (⟨b,2401⟩ : Dual R) F at h
  rw [aeval_dual,aeval_dual] at h
  have hRe := congrArg QuadraticAlgebra.re h
  have hIm := congrArg QuadraticAlgebra.im h
  simp only [dual_re_sum, QuadraticAlgebra.re_mul, zero_mul, add_zero] at hRe
  simp only [dual_im_sum, QuadraticAlgebra.im_mul, zero_mul, add_zero, mul_one] at hIm
  calc 49*s*(∑ k ∈ range p, (40*(k : R)+3)*q k) =
      147*s*(∑ k ∈ range p, q k) + ∑ k ∈ range p, 1960*s*(k : R)*q k := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = _ := by rw [hRe,hIm]; ring

end WeightedBridge

section Assembly
variable {R : Type*} [CommRing R]

/-- Equations (28)-(30), cleared by 49*s. No Hasse value is cancelled. -/
lemma assemble_split (s W A B A' B' Z P : R)
    (hs : IsUnit (49*s))
    (hbridge : 49*s*W = 147*s*A*B + A'*B + 2401*A*B')
    (hZ : Z = -147*s*A*B + 1029*A*B' - A'*B)
    (hvalue : Z = -147*s*P) (hB : B' = 0) : W = 3*P := by
  apply hs.mul_left_cancel
  rw [hB] at hbridge hZ
  linear_combination hbridge + hZ - hvalue

lemma assemble_inert (s W A B A' B' Z P : R)
    (hs : IsUnit (147*s))
    (hbridge : 49*s*W = 147*s*A*B + A'*B + 2401*A*B')
    (hZ : Z = -147*s*A*B + 1029*A*B' - A'*B)
    (hvalue : Z = -147*s*P) (hB : B = 0) : W = -7*P := by
  apply hs.mul_left_cancel
  rw [hB] at hbridge hZ
  linear_combination 3*hbridge - 7*hZ + 7*hvalue

end Assembly

end
end A181553.H3
end
section
namespace A181553.H3
open Finset Polynomial
noncomputable section

abbrev ModP2 (p : ℕ) := ZMod (p^2)
abbrev Quad6 (p : ℕ) := QuadraticAlgebra (ModP2 p) 6 0

def reduceP (p : ℕ) : ModP2 p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

lemma p_mul_eq_of_reduce (p : ℕ) (hp : p ≠ 0) (x y : ModP2 p)
    (h : reduceP p x = reduceP p y) : (p : ModP2 p)*x = (p : ModP2 p)*y := by
  have : NeZero (p^2) := ⟨pow_ne_zero 2 hp⟩
  have hz : reduceP p (x-y) = 0 := by rw [map_sub, h, sub_self]
  have hc : ((x-y).val : ZMod p) = 0 := by
    have he := congrArg (reduceP p) (ZMod.natCast_zmod_val (x-y))
    rw [map_natCast, hz] at he
    exact he
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hc
  have hv := ZMod.natCast_zmod_val (x-y)
  rw [ht, Nat.cast_mul] at hv
  have hpzero : (p : ModP2 p)*(p : ModP2 p) = 0 := by
    rw [← sq]
    exact_mod_cast ZMod.natCast_self (p^2)
  calc (p : ModP2 p)*x = (p : ModP2 p)*(x-y)+(p : ModP2 p)*y := by ring
    _ = _ := by rw [← hv]; rw [← mul_assoc, hpzero, zero_mul, zero_add]

lemma prime_constant_coprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : Nat.Coprime q p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).symm

lemma half_power_character (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    (a : ZMod p)^((p-1)/2) = (jacobiSym a p : ZMod p) := by
  have hdiv : (p-1)/2 = p/2 := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨k,rfl⟩
    omega
  rw [hdiv, ← jacobiSym.legendreSym.to_jacobiSym p a, legendreSym.eq_pow]

lemma character_product (p : ℕ) :
    jacobiSym 7 p * jacobiSym 6 p = jacobiSym (-21) p * jacobiSym (-2) p := by
  rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
  norm_num

lemma power_residue (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : ModP2 p) :
    (p : ModP2 p) * ((7 : ModP2 p)^((p-1)/2) * (-147*g)^p * 6^((p-1)/2)) =
    (p : ModP2 p) * (-147*g*(jacobiSym 7 p : ModP2 p)*(jacobiSym 6 p : ModP2 p)) := by
  apply p_mul_eq_of_reduce p (Fact.out : p.Prime).ne_zero
  simp only [map_mul, map_pow, map_neg, map_ofNat, map_intCast]
  rw [ZMod.pow_card]
  have h7 : (7 : ZMod p)^((p-1)/2) = (jacobiSym 7 p : ZMod p) := by
    simpa using half_power_character p hp2 7
  have h6 : (6 : ZMod p)^((p-1)/2) = (jacobiSym 6 p : ZMod p) := by
    simpa using half_power_character p hp2 6
  rw [h7,h6]
  ring

section Special
variable {R : Type*} [CommRing R]

/-- Specialise the transported Wronskian, keeping only base-ring Frobenius
and explicit cancellation of the unit g. -/
lemma special_value_of_transport (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    [Algebra (ModP2 p) R] (s : R) (hs : s^2 = 6) (g : ModP2 p)
    (hg : IsUnit g) (Z : R)
    (htr : algebraMap (ModP2 p) R g * Z =
      (p : R)*7^((p-1)/2)*(-147*s*algebraMap (ModP2 p) R g)^p) :
    Z = -147*s*((p : R)*(jacobiSym 7 p : R)*(jacobiSym 6 p : R)) := by
  have hm : p = 2*((p-1)/2)+1 := by
    rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨k,rfl⟩
    omega
  have hsp : s^p = (6 : R)^((p-1)/2)*s := by
    conv_lhs => rw [hm]
    rw [pow_succ,pow_mul,hs]
  have hpow := congrArg (algebraMap (ModP2 p) R) (power_residue p hp2 g)
  simp only [map_mul,map_pow,map_neg,map_natCast,map_ofNat,map_intCast] at hpow
  have hunit : IsUnit (algebraMap (ModP2 p) R g) := hg.map _
  apply hunit.mul_left_cancel
  calc algebraMap (ModP2 p) R g * Z = _ := htr
    _ = s*((p : R)*(7^((p-1)/2)*(-147*algebraMap (ModP2 p) R g)^p*6^((p-1)/2))) := by
      rw [show (-147*s*algebraMap (ModP2 p) R g) = (-147*algebraMap (ModP2 p) R g)*s by ring,
        mul_pow,hsp]
      ring
    _ = _ := by rw [hpow]; ring

end Special

/-- Canonical finite sum with its inverse factors still separate. -/
def weightedMod (p : ℕ) (d : ModP2 p) : ModP2 p :=
  ∑ k ∈ range p, (40*(k : ModP2 p)+3)*
    (((4*k).choose (2*k) * (2*k).choose k : ℕ) : ModP2 p)*
    ((64 : ModP2 p)⁻¹)^k*d^k*trinomLeg k (98 : ModP2 p) 1

/-- From the special-point identity (28), the checked core and midpoint
reflection give the desired finite-ring equality. The explicit transport
hypothesis is the only mathematical input not already checked upstream. -/
lemma weighted_mod_of_special_value (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h5 : 5 ≤ p)
    (d : ModP2 p) (hd : 196*d = 1)
    (h49 : IsUnit (49 : ModP2 p)) (h147 : IsUnit (147 : ModP2 p))
    (h6 : IsUnit (6 : ModP2 p))
    (hχ : jacobiSym (-2) p = 1 ∨ jacobiSym (-2) p = -1)
    (hvalue : let s : Quad6 p := ⟨0,1⟩;
      let a := (98-40*s)*algebraMap (ModP2 p) (Quad6 p) d;
      let b := 98*algebraMap (ModP2 p) (Quad6 p) d;
      let F := hyperPolyMod p ((4 : ModP2 p)⁻¹);
      (-147*s*aeval a F*aeval b F + 1029*aeval a F*aeval b F.derivative -
          aeval a F.derivative*aeval b F =
        -147*s*((p : Quad6 p)*(jacobiSym 7 p : Quad6 p)*(jacobiSym 6 p : Quad6 p)))) :
    weightedMod p d = (p : ModP2 p)*(jacobiSym (-21) p : ModP2 p)*
      (5-2*(jacobiSym (-2) p : ModP2 p)) := by
  let s : Quad6 p := ⟨0,1⟩
  let dR := algebraMap (ModP2 p) (Quad6 p) d
  let a := (98-40*s)*dR
  let b := 98*dR
  let F := hyperPolyMod p ((4 : ModP2 p)⁻¹)
  let W := algebraMap (ModP2 p) (Quad6 p) (weightedMod p d)
  let P := (p : Quad6 p)*(jacobiSym 7 p : Quad6 p)*(jacobiSym 6 p : Quad6 p)
  let Z := -147*s*aeval a F*aeval b F + 1029*aeval a F*aeval b F.derivative -
      aeval a F.derivative*aeval b F
  have h6re : (6 : Quad6 p).re = (6 : ModP2 p) := rfl
  have h6im : (6 : Quad6 p).im = 0 := rfl
  have hs : s^2 = 6 := by
    apply QuadraticAlgebra.ext <;> simp [s,pow_two,h6re,h6im]
  have hdR : 196*dR = 1 := by
    simpa only [dR,map_mul,map_ofNat,map_one] using congrArg (algebraMap (ModP2 p) (Quad6 p)) hd
  have hsunit : IsUnit s := by
    apply isUnit_of_mul_isUnit_left (y := s)
    rw [← pow_two,hs]
    simpa only [map_ofNat] using h6.map (algebraMap (ModP2 p) (Quad6 p))
  have hu49 : IsUnit (49*s) := (by simpa only [map_ofNat] using h49.map (algebraMap (ModP2 p) (Quad6 p)) : IsUnit (49 : Quad6 p)).mul hsunit
  have hu147 : IsUnit (147*s) := (by simpa only [map_ofNat] using h147.map (algebraMap (ModP2 p) (Quad6 p)) : IsUnit (147 : Quad6 p)).mul hsunit
  have h2 : (2 : ModP2 p)*(2 : ModP2 p)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 ((prime_constant_coprime p 2 (Fact.out : p.Prime) (by decide) hp2).pow_right 2)
  have hb0 : 98*d = (2 : ModP2 p)⁻¹ := by
    have he : 2*(98*d) = 1 := by linear_combination hd
    calc 98*d = (98*d)*(2*(2 : ModP2 p)⁻¹) := by rw [h2,mul_one]
      _ = (2*(98*d))*(2 : ModP2 p)⁻¹ := by ring
      _ = _ := by rw [he,one_mul]
  have hb : b = algebraMap (ModP2 p) (Quad6 p) (2 : ModP2 p)⁻¹ := by
    simpa only [b,dR,map_mul,map_ofNat] using congrArg (algebraMap (ModP2 p) (Quad6 p)) hb0
  have hbridge := weighted_brafman_cleared p hp2 s dR hs hdR
  dsimp only at hbridge
  have hW : W = ∑ k ∈ range p, (40*(k : Quad6 p)+3)*
      (algebraMap (ModP2 p) (Quad6 p)
        ((((4*k).choose (2*k) * (2*k).choose k : ℕ) : ModP2 p)*((64 : ModP2 p)⁻¹)^k)*
        dR^k*trinomLeg k (98 : Quad6 p) 1) := by
    unfold W weightedMod
    simp only [map_sum,map_mul,map_add,map_pow,map_natCast,map_ofNat,map_one,dR,map_trinomLeg]
    all_goals
      apply Finset.sum_congr rfl
      intro k _
      ring
  have hbridge' : 49*s*W = 147*s*aeval a F*aeval b F + aeval a F.derivative*aeval b F +
      2401*aeval a F*aeval b F.derivative := by
    rw [hW]
    exact hbridge
  have hval : Z = -147*s*P := hvalue
  have hchar : (jacobiSym 7 p : Quad6 p)*(jacobiSym 6 p : Quad6 p) =
      (jacobiSym (-21) p : Quad6 p)*(jacobiSym (-2) p : Quad6 p) := by
    simpa only [Int.cast_mul] using congrArg (Int.cast (R := Quad6 p)) (character_product p)
  have hres : W = (p : Quad6 p)*(jacobiSym (-21) p : Quad6 p)*(5-2*(jacobiSym (-2) p : Quad6 p)) := by
    rcases hχ with hc | hc
    · have hz := a181553_midpoint_deriv_zero_of_jacobi_pos p hp2 h5 hc
      have hzR : aeval b F.derivative = 0 := by
        rw [hb, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id]
        change algebraMap (ModP2 p) (Quad6 p) (F.derivative.eval ((2 : ModP2 p)⁻¹)) = 0
        rw [hz,map_zero]
      have he := assemble_split s W (aeval a F) (aeval b F) (aeval a F.derivative)
        (aeval b F.derivative) Z P hu49 hbridge' rfl hval hzR
      rw [he]
      dsimp only [P]
      rw [mul_assoc (p : Quad6 p),hchar,hc]
      push_cast
      ring
    · have hz := a181553_midpoint_zero_of_jacobi_neg p hp2 h5 hc
      have hzR : aeval b F = 0 := by
        rw [hb, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id]
        change algebraMap (ModP2 p) (Quad6 p) (F.eval ((2 : ModP2 p)⁻¹)) = 0
        rw [hz,map_zero]
      have he := assemble_inert s W (aeval a F) (aeval b F) (aeval a F.derivative)
        (aeval b F.derivative) Z P hu147 hbridge' rfl hval hzR
      rw [he]
      dsimp only [P]
      rw [mul_assoc (p : Quad6 p),hchar,hc]
      push_cast
      ring
  have hdesc := congrArg QuadraticAlgebra.re hres
  have h5re : (5 : Quad6 p).re = (5 : ModP2 p) := rfl
  have h2re : (2 : Quad6 p).re = (2 : ModP2 p) := rfl
  simpa [W,h5re,h2re] using hdesc

end
end A181553.H3
end
section
namespace A181553.H3
open Finset
noncomputable section

def regRhs (p : ℕ) : ℤ := (p : ℤ) * jacobiSym (-21) p * (5 - 2 * jacobiSym (-2) p)
def regNum (p : ℕ) : ℕ :=
  ∑ k ∈ range p, (40*k+3)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k*12544^(p-k)
def regDen (p : ℕ) : ℕ := 12544^p

lemma reg_coprime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    Nat.Coprime 12544 p := by
  have h2 := prime_constant_coprime p 2 (Fact.out : p.Prime) (by decide) hp2
  have h7 := prime_constant_coprime p 7 (Fact.out : p.Prime) (by decide) hp7
  have h := (h2.pow_left 8).mul_left (h7.pow_left 2)
  simpa only [show (2^8*7^2 : ℕ) = 12544 by decide,
    show (7^2*2^8 : ℕ) = 12544 by decide] using h

lemma reg_unit (p n : ℕ) (h : Nat.Coprime n p) : IsUnit (n : ModP2 p) := by
  have hi := ZMod.coe_mul_inv_eq_one n (h.pow_right 2)
  exact ⟨⟨(n : ModP2 p), (n : ModP2 p)⁻¹, hi, by rw [mul_comm,hi]⟩, rfl⟩

lemma reg_inv (p n : ℕ) (h : Nat.Coprime n p) :
    (n : ModP2 p)*(n : ModP2 p)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one n (h.pow_right 2)

lemma reg_char (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    jacobiSym (-2) p = 1 ∨ jacobiSym (-2) p = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  have h := prime_constant_coprime p 2 (Fact.out : p.Prime) (by decide) hp2
  simpa [Int.gcd] using h

lemma reg_scaled_sum {R : Type*} [CommRing R] (n : ℕ) (A : ℕ → R) (m t : R)
    (h : m*t = 1) :
    (∑ k ∈ range n, A k*t^k)*m^n = ∑ k ∈ range n, A k*m^(n-k) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt (mem_range.mp hk)
  have hn : m^n = m^k*m^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have ht : t^k*m^k = 1 := by rw [← mul_pow, mul_comm t m,h,one_pow]
  rw [hn, ← mul_assoc, mul_assoc (A k), ht, mul_one]

lemma reg_rat_sum (p : ℕ) :
    (∑ k ∈ range p, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k)) =
      (regNum p : ℚ)/(regDen p : ℚ) := by
  have h : (12544 : ℚ)*(12544 : ℚ)⁻¹ = 1 := by norm_num
  have hs := reg_scaled_sum p (fun k => (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k)
    (12544 : ℚ) (12544 : ℚ)⁻¹ h
  have hden : (regDen p : ℚ) ≠ 0 := by unfold regDen; push_cast; positivity
  apply (eq_div_iff hden).2
  unfold regDen regNum
  push_cast
  simp_rw [pow_mul, show (112 : ℚ)^2 = 12544 by norm_num, div_eq_mul_inv, ← inv_pow]
  exact hs

lemma reg_mod_num (p : ℕ) (d : ModP2 p) (hd : 196*d = 1)
    (h64 : (64 : ModP2 p)*64⁻¹ = 1) :
    weightedMod p d * (regDen p : ModP2 p) = (regNum p : ModP2 p) := by
  have hm : (12544 : ModP2 p)*((64 : ModP2 p)⁻¹*d) = 1 := by
    calc (12544 : ModP2 p)*(64⁻¹*d) = (64*64⁻¹)*(196*d) := by ring
      _ = 1 := by rw [h64,hd,one_mul]
  have hs := reg_scaled_sum p (fun k => (40*k+3 : ModP2 p)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k)
    (12544 : ModP2 p) ((64 : ModP2 p)⁻¹*d) hm
  unfold weightedMod regDen regNum
  push_cast
  simp_rw [trinomLeg_98_one]
  simp only [OMA.S_oeis_a181553.c, Nat.cast_mul] at hs ⊢
  rw [← hs]
  apply congrArg (fun x : ModP2 p => x * 12544^p)
  apply sum_congr rfl
  intro k _
  rw [mul_pow]
  unfold OMA.S_oeis_a181553.a
  ring

lemma reg_rat_of_int_congruence (N D : ℕ) (hD : D ≠ 0) (hc : Nat.Coprime D N)
    (a b : ℤ) (h : (a : ZMod N) = ((b * (D : ℤ) : ℤ) : ZMod N)) :
    OMA.S_oeis_a181553.ModEqQ ((a : ℚ)/(D : ℚ)) (b : ℚ) N := by
  have hz : (((a - b*(D : ℤ)) : ℤ) : ZMod N) = 0 := by
    push_cast
    rw [h]
    push_cast ; ring
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  refine ⟨(u : ℚ)/(D : ℚ), ?_, ?_⟩
  · have he := congrArg (Int.cast (R := ℚ)) hu
    push_cast at he
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    calc (a : ℚ)/(D : ℚ) - (b : ℚ) =
        ((a : ℚ)-(b : ℚ)*(D : ℚ))/(D : ℚ) := by field_simp [hDq]
      _ = _ := by rw [he]; ring
  · have hd := Rat.den_dvd u (D : ℤ)
    rw [Rat.divInt_eq_div] at hd
    have hd' : ((u : ℚ)/(D : ℚ)).den ∣ D := by exact_mod_cast hd
    exact hc.of_dvd_left hd'

lemma reg_from_finite (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (d : ModP2 p) (hd : 196*d = 1)
    (h : weightedMod p d = (p : ModP2 p)*(jacobiSym (-21) p : ModP2 p)*
      (5-2*(jacobiSym (-2) p : ModP2 p))) :
    OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range p, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k))
      ((p : ℚ)*jacobiSym (-21) p*(5-2*jacobiSym (-2) p)) (p^2) := by
  have hc := reg_coprime p hp2 hp7
  have h64 := reg_inv p 64 ((prime_constant_coprime p 2 (Fact.out : p.Prime) (by decide) hp2).pow_left 6)
  have hh := reg_mod_num p d hd h64
  rw [h] at hh
  have hm : ((regNum p : ℤ) : ZMod (p^2)) =
      ((regRhs p * (regDen p : ℤ) : ℤ) : ZMod (p^2)) := by
    simpa [regRhs, ModP2] using hh.symm
  rw [reg_rat_sum]
  have hD : regDen p ≠ 0 := by unfold regDen; positivity
  have hcD : Nat.Coprime (regDen p) (p^2) := (hc.pow_left p).pow_right 2
  have hr := reg_rat_of_int_congruence (p^2) (regDen p) hD hcD (regNum p : ℤ) (regRhs p) hm
  simpa [regRhs] using hr

end
end A181553.H3
end
section
namespace A181553.H3
open Finset Polynomial
noncomputable section

/-- Precisely the identity needed from the cubic transport packet. -/
def SpecialValueAt (p : ℕ) (d : ModP2 p) : Prop :=
  let s : Quad6 p := ⟨0,1⟩;
  let a := (98-40*s)*algebraMap (ModP2 p) (Quad6 p) d;
  let b := 98*algebraMap (ModP2 p) (Quad6 p) d;
  let F := hyperPolyMod p ((4 : ModP2 p)⁻¹);
  (-147*s*aeval a F*aeval b F + 1029*aeval a F*aeval b F.derivative -
      aeval a F.derivative*aeval b F =
    -147*s*((p : Quad6 p)*(jacobiSym 7 p : Quad6 p)*(jacobiSym 6 p : Quad6 p)))

/-- All unit conditions for the general-prime assembly. -/
lemma h3_units (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (196 : ModP2 p)*(196 : ModP2 p)⁻¹ = 1 ∧
      IsUnit (49 : ModP2 p) ∧ IsUnit (147 : ModP2 p) ∧ IsUnit (6 : ModP2 p) := by
  have hp : p.Prime := Fact.out
  have h2 := prime_constant_coprime p 2 hp (by decide) hp2
  have h3 := prime_constant_coprime p 3 hp (by decide) hp3
  have h7 := prime_constant_coprime p 7 hp (by decide) hp7
  have h49 : Nat.Coprime 49 p := by simpa only [show (7^2 : ℕ) = 49 by decide] using h7.pow_left 2
  have h196 : Nat.Coprime 196 p := by
    have h := (h2.pow_left 2).mul_left h49
    simpa only [show (2^2*49 : ℕ) = 196 by decide,
      show (49*2^2 : ℕ) = 196 by decide] using h
  have h147 : Nat.Coprime 147 p := by
    have h := h3.mul_left h49
    simpa only [show (3*49 : ℕ) = 147 by decide,
      show (49*3 : ℕ) = 147 by decide] using h
  have h6 : Nat.Coprime 6 p := by
    have h := h2.mul_left h3
    simpa only [show (2*3 : ℕ) = 6 by decide,
      show (3*2 : ℕ) = 6 by decide] using h
  exact ⟨reg_inv p 196 h196, reg_unit p 49 h49,
    reg_unit p 147 h147, reg_unit p 6 h6⟩

/-- The exceptional prime is checked by the same integer numerator bridge,
 without evaluating a potentially noncomputable hypergeometric polynomial. -/
lemma h3_prime_three :
    OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range 3, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k))
      ((3 : ℚ)*jacobiSym (-21) 3*(5-2*jacobiSym (-2) 3)) (3^2) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : regNum 3 = 18078989322240 := by decide
  have hnum : (regNum 3 : ZMod (3^2)) = 0 := by rw [hn]; decide
  have hred : reduceP 3 (jacobiSym (-21) 3 : ModP2 3) = reduceP 3 0 := by
    rw [map_intCast,map_zero, ← half_power_character 3 (by decide) (-21)]
    decide
  have hkill := p_mul_eq_of_reduce 3 (by decide) (jacobiSym (-21) 3 : ModP2 3) 0 hred
  rw [mul_zero] at hkill
  have hrhs : (regRhs 3 : ZMod (3^2)) = 0 := by
    unfold regRhs
    push_cast
    have hkill' : (3 : ModP2 3) * (jacobiSym (-21) 3 : ModP2 3) = 0 := by
      exact hkill
    rw [hkill',zero_mul]
  have hm : ((regNum 3 : ℤ) : ZMod (3^2)) =
      ((regRhs 3 * (regDen 3 : ℤ) : ℤ) : ZMod (3^2)) := by
    push_cast
    rw [hnum,hrhs,zero_mul]
  have hD : regDen 3 ≠ 0 := by unfold regDen; positivity
  have hc : Nat.Coprime (regDen 3) (3^2) := by decide
  rw [reg_rat_sum]
  have h := reg_rat_of_int_congruence (3^2) (regDen 3) hD hc (regNum 3 : ℤ) (regRhs 3) hm
  simpa [regRhs] using h

/-- Complete general-prime proof conditional only on the transported value. -/
lemma h3_general_of_special_value (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7)
    (hvalue : SpecialValueAt p ((196 : ModP2 p)⁻¹)) :
    OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range p, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k))
      ((p : ℚ)*jacobiSym (-21) p*(5-2*jacobiSym (-2) p)) (p^2) := by
  rcases h3_units p hp2 hp3 hp7 with ⟨hd,h49,h147,h6⟩
  apply reg_from_finite p hp2 hp7 ((196 : ModP2 p)⁻¹) hd
  exact weighted_mod_of_special_value p hp2 (by have := (Fact.out : p.Prime).two_le; have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2); omega) _ hd h49 h147 h6 (reg_char p hp2) hvalue

/-- The complete registered-shaped theorem, with a single explicit premise
 for the still-separate H3-B packet. No unproved declaration is introduced. -/
theorem h3_conditional
    (transport : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → p ≠ 7 →
      SpecialValueAt p ((196 : ModP2 p)⁻¹)) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 7 →
      OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range p, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k))
        ((p : ℚ)*jacobiSym (-21) p*(5-2*jacobiSym (-2) p)) (p^2) := by
  intro p hp hp2 hp7
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp3 : p = 3
  · subst p
    exact h3_prime_three
  · have hp5 : 5 ≤ p := by
      have hpmin := hp.two_le
      have hodd := hp.odd_of_ne_two hp2
      rcases hodd with ⟨j,hj⟩
      omega
    exact h3_general_of_special_value p hp2 hp3 hp7 (transport p hp5 hp7)

end
end A181553.H3
end
section
namespace A181553.H4

open Finset Polynomial A181553.H3
open scoped Nat

noncomputable section

def regNumH4 (p : ℕ) : ℕ :=
  ∑ k ∈ range p, OMA.S_oeis_a181553.a k * OMA.S_oeis_a181553.c k * 12544^(p-k)

def regRhsH4 (p : ℕ) (x : ℤ) : ℤ := jacobiSym 7 p * (4*x^2-2*(p : ℤ))

def RegisteredH4 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∀ x y : ℤ,
    (p : ℤ) = x^2+2*y^2 →
    OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range p, (OMA.S_oeis_a181553.a k : ℚ) * OMA.S_oeis_a181553.c k / 112^(2*k))
      ((jacobiSym 7 p : ℚ) * (4*(x : ℚ)^2-2*p)) (p^2)

lemma reg_rat_sum_h4 (p : ℕ) :
    (∑ k ∈ range p, (OMA.S_oeis_a181553.a k : ℚ)*OMA.S_oeis_a181553.c k/112^(2*k)) =
      (regNumH4 p : ℚ)/(regDen p : ℚ) := by
  have hs := reg_scaled_sum p (fun k => (OMA.S_oeis_a181553.a k : ℚ)*OMA.S_oeis_a181553.c k)
    (12544 : ℚ) (12544 : ℚ)⁻¹ (by norm_num)
  apply (eq_div_iff (show (regDen p : ℚ) ≠ 0 by unfold regDen; push_cast; positivity)).2
  unfold regDen regNumH4
  push_cast
  simp_rw [pow_mul, show (112 : ℚ)^2 = 12544 by norm_num, div_eq_mul_inv, ← inv_pow]
  exact hs

private lemma reg_three (x y : ℤ) (hrep : (3 : ℤ) = x^2+2*y^2) :
    ((regNumH4 3 : ℤ) : B 3) = ((regRhsH4 3 x * (regDen 3 : ℤ) : ℤ) : B 3) := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> norm_num at hrep <;> norm_num [regNumH4, regRhsH4, regDen, OMA.S_oeis_a181553.a, OMA.S_oeis_a181553.c, sum_range_succ] <;> decide

private lemma finite_brafman_h4 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (x : ℤ) (htr : TransferClaim p) (hm : MidpointClaim p x) :
    ((regNumH4 p : ℤ) : B p) = ((regRhsH4 p x * (regDen p : ℤ) : ℤ) : B p) := by
  let i := algebraMap (B p) (Q6 p)
  let s : Q6 p := ⟨0,1⟩
  let d : B p := (196 : B p)⁻¹
  let a : Q6 p := (98-40*s)*i d
  let b : Q6 p := 98*i d
  let t : B p := (64 : B p)⁻¹*d
  have h2 := prime_constant_coprime p 2 hp.out Nat.prime_two hp2
  have h7 := prime_constant_coprime p 7 hp.out (by decide) hp7
  have hd : 196*d = 1 := reg_inv p 196 (by
    simpa only [show 2^2*7^2=196 by decide] using (h2.pow_left 2).mul_left (h7.pow_left 2))
  have h64 : (64 : B p)*64⁻¹=1 := reg_inv p 64 (by
    simpa only [show 2^6=64 by decide] using h2.pow_left 6)
  have hh : 2 * beta p = 1 := reg_inv p 2 h2
  have h7inv : (7 : B p)*7⁻¹ = 1 := reg_inv p 7 h7
  have hb0 : 98*d = beta p := by linear_combination (beta p)*hd - 98*d*hh
  have ha0 : 40*d = 10*(7 : B p)⁻¹^2 := by
    linear_combination 10*(7 : B p)⁻¹^2*hd - 40*d*(7*(7 : B p)⁻¹+1)*h7inv
  have hb : b = i (beta p) := by
    simpa only [b, map_mul, map_ofNat] using congrArg i hb0
  have ha' : 40*i d = 10*(i ((7 : B p)⁻¹))^2 := by
    simpa only [map_mul,map_pow,map_ofNat] using congrArg i ha0
  have ha : a = alpha p := by
    calc
      _ = b-s*(40*i d) := by unfold a b; ring
      _ = _ := by rw [hb,ha']; unfold alpha beta; rw [map_pow]; dsimp [s,i]; ring
  have h6re : (6 : Q6 p).re = (6 : B p) := rfl
  have h6im : (6 : Q6 p).im = 0 := rfl
  have hs : s^2 = 6 := by
    apply QuadraticAlgebra.ext <;> simp [s,pow_two,h6re,h6im]
  have hdi : 196*i d = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg i hd
  have hc := special_coordinates s (i d) hs hdi
  have hU : a+b-2*a*b = b := by
    have hh := congrArg QuadraticAlgebra.re hc.1
    simpa [a,b, show (2 : Dual (Q6 p)).re = 2 from rfl] using hh
  have hW : a*(1-a)*b*(1-b) = (i d)^2 := by
    have hw := congrArg QuadraticAlgebra.re hc.2
    simpa [pow_two, QuadraticAlgebra.re_mul, a, b, show (1 : Dual (Q6 p)).re = 1 from rfl] using hw
  have hbraf := a181553_brafman_mod_p_sq p hp2 a b
  rw [hU,hW,ha] at hbraf
  change _ = aeval (alpha p) (F p)*aeval b (F p) at hbraf
  have hscale (k : ℕ) : trinomLeg k b ((i d)^2) = (i d)^k*trinomLeg k (98 : Q6 p) 1 := by
    simpa [b, mul_comm (i d) (98 : Q6 p)] using trinomLeg_scale k (i d) (98 : Q6 p) 1
  have hsum : i (∑ k ∈ range p, (OMA.S_oeis_a181553.a k : B p)*(OMA.S_oeis_a181553.c k : B p)*t^k) =
      aeval (alpha p) (F p)*aeval (i (beta p)) (F p) := by
    rw [map_sum, ← hb, ← hbraf]
    apply sum_congr rfl
    intro k _
    rw [hscale, trinomLeg_98_one]
    simp only [OMA.S_oeis_a181553.c, map_mul, map_pow, Nat.cast_mul, map_natCast, t]
    unfold OMA.S_oeis_a181553.a
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hval : aeval (i (beta p)) (F p) = i ((F p).eval (beta p)) := by
    change (F p).eval₂ i (i (beta p)) = i ((F p).eval (beta p))
    simpa only [eval₂_id, RingHom.comp_id] using (Polynomial.hom_eval₂ (F p) (RingHom.id _) i (beta p)).symm
  have hprod : aeval (alpha p) (F p)*aeval (i (beta p)) (F p) =
      i (regRhsH4 p x : B p) := by
    change aeval (alpha p) (F p) = (jacobiSym 7 p : Q6 p)*aeval (i (beta p)) (F p) at htr
    rw [htr,hval, mul_assoc, ← sq, ← map_pow, hm, regRhsH4, Int.cast_mul, map_mul, map_intCast, map_intCast]
  have hmid : (∑ k ∈ range p, (OMA.S_oeis_a181553.a k : B p)*(OMA.S_oeis_a181553.c k : B p)*t^k) =
      (regRhsH4 p x : B p) := congrArg QuadraticAlgebra.re (hsum.trans hprod)
  have ht : (12544 : B p)*t = 1 := by
    calc _ = (64*64⁻¹)*(196*d) := by unfold t; ring
         _ = _ := by rw [h64,hd,mul_one]
  have hsc := reg_scaled_sum p (fun k => (OMA.S_oeis_a181553.a k : B p)*(OMA.S_oeis_a181553.c k : B p)) 12544 t ht
  rw [hmid] at hsc
  simpa [regNumH4, regDen, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hsc.symm

theorem h4_of_transfer
    (transfer : ∀ p : ℕ, ∀ [Fact p.Prime], 11 ≤ p →
      (p % 8 = 1 ∨ p % 8 = 3) → TransferClaim p) : RegisteredH4 := by
  intro p hp h8 x y hrep
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp7 : p ≠ 7 := by omega
  have hmod : ((regNumH4 p : ℤ) : B p) =
      ((regRhsH4 p x * (regDen p : ℤ) : ℤ) : B p) := by
    by_cases h : 11 ≤ p
    · exact finite_brafman_h4 p hp2 hp7 x (transfer p h h8) (midpoint_complete p h h8 x y hrep)
    · have hp2' := hp.two_le
      have he : p = 3 ∨ p = 9 := by omega
      rcases he with rfl|rfl
      · exact reg_three x y hrep
      · exact False.elim ((by decide : ¬Nat.Prime 9) hp)
  have hd : regDen p ≠ 0 := by unfold regDen; positivity
  have hc : Nat.Coprime (regDen p) (p^2) := ((reg_coprime p hp2 hp7).pow_left p).pow_right 2
  rw [reg_rat_sum_h4]
  have he := reg_rat_of_int_congruence (p^2) (regDen p) hd hc (regNumH4 p : ℤ) (regRhsH4 p x) hmod
  simpa [regRhsH4] using he

end
end A181553.H4
end
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open A181553.Finite (den arg top logD num lin lead den_unit arg_zero)
variable {R T : Type*} [CommRing R] [CommRing T]

def G (x : R) := den true x * Ring.inverse (den false x)
def K0 (x : R) := logD true x - logD false x
def I0 (h x : R) := h * lead x * Ring.inverse (den true x)

lemma invMap (f : R →+* T) {a : R} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  apply (ha.map f).mul_right_inj.mp
  rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one, Ring.mul_inverse_cancel _ (ha.map f)]

lemma denMap (f : R →+* T) (z : Bool) (x : R) : f (den z x) = den z (f x) := by
  cases z <;> simp [den, map_ofNat]

lemma argMap (f : R →+* T) {x : R} {z : Bool} (hd : IsUnit (den z x)) :
    f (arg z x) = arg z (f x) := by
  rw [arg, map_mul, map_pow, invMap f hd, denMap]
  cases z <;> simp [arg, top, map_ofNat]

lemma logMap (f : R →+* T) {x : R} {z : Bool} (hd : IsUnit (den z x)) :
    f (logD z x) = logD z (f x) := by
  rw [logD, map_mul, invMap f hd, denMap]
  cases z <;> simp [logD, lin, map_ofNat]

lemma slopeMap (f : R →+* T) {x : R} {z : Bool} (hd : IsUnit (den z x)) :
    f (Finite.slope z x) = Finite.slope z (f x) := by
  rw [Finite.slope, map_mul, map_pow, invMap f hd, denMap]
  cases z <;> simp [Finite.slope, num, map_ofNat]

lemma iArg {x h : R} (hh : 2*h=1) (hd : IsUnit (den true x)) :
    I0 h x * Finite.slope true x = arg true x * (1-arg true x) := by
  apply (hd.pow 4).mul_right_inj.mp
  have he : lead x * num true x = 2*top true x*(den true x^2-top true x) := by
    simp [lead, top, num, den]; ring
  calc
    _ = h * (lead x * num true x) := by
      rw [I0, Finite.slope]
      have hu := Ring.mul_inverse_cancel _ hd
      linear_combination h*lead x*num true x*(den true x*Ring.inverse (den true x)+1)*
        ((den true x*Ring.inverse (den true x))^2+1)*hu
    _ = _ := by
      rw [he, ← Finite.clearArg hd]
      linear_combination den true x^4*arg true x*(1-arg true x)*hh

lemma iOther {x h : R} (hh : 2*h=1) (hd : IsUnit (den true x)) (hv : IsUnit (den false x)) :
    I0 h x * G x * Finite.slope false x = 3*(arg false x * (1-arg false x)) := by
  have hg : I0 h x * G x = h*lead x*Ring.inverse (den false x) := by
    unfold I0 G
    linear_combination h*lead x*Ring.inverse (den false x)*Ring.mul_inverse_cancel _ hd
  rw [hg]
  apply (hv.pow 4).mul_right_inj.mp
  have he : lead x * num false x = 6*top false x*(den false x^2-top false x) := by
    simp [lead, top, num, den]; ring
  calc
    _ = h * (lead x * num false x) := by
      rw [Finite.slope]
      linear_combination h*lead x*num false x*(den false x*Ring.inverse (den false x)+1)*
        ((den false x*Ring.inverse (den false x))^2+1)*Ring.mul_inverse_cancel _ hv
    _ = _ := by
      rw [he, ← Finite.clearArg hv]
      linear_combination 3*den false x^4*arg false x*(1-arg false x)*hh

variable (p : ℕ) [hp : Fact p.Prime]

lemma halfB (h2 : p ≠ 2) : 2*(2:B p)⁻¹=1 :=
  cast_mul_inv_of_not_dvd p (u:=2) (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))

local instance : (Ideal.span {(p:ℤ)}).IsPrime := Finite.spanPrime p
def loc : Finite.LocalBase p →+* B p :=
  IsLocalization.lift (M := (Ideal.span {(p:ℤ)}).primeCompl) (g := Int.castRingHom (B p)) (by
    intro y
    have hn : ¬ (p:ℤ) ∣ (y:ℤ) := fun h ↦ y.property (Ideal.mem_span_singleton.mpr h)
    apply H4.SqZero.isUnit_of_red_ne_zero
    simp only [Int.coe_castRingHom, map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn)

def valH (z : Bool) := subst (arg z (X:(B p)⟦X⟧)) (H p)
def derH (z : Bool) := subst (arg z (X:(B p)⟦X⟧)) (derivative (B p) (H p))
def valF (z : Bool) := Polynomial.aeval (arg z (X:(B p)⟦X⟧)) (F p)
def derF (z : Bool) := Polynomial.aeval (arg z (X:(B p)⟦X⟧)) (F p).derivative

lemma canArg (z : Bool) : HasSubst (arg z (X:R⟦X⟧)) :=
  HasSubst.of_constantCoeff_zero (Finite.arg_zero z)

omit hp in
lemma valUnit (z : Bool) : IsUnit (valH p z) := by
  have h0 : constantCoeff (H p - 1) = 0 := by simp [H, Cubic.HSeries_constantCoeff]
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
  let f : (B p)⟦X⟧ →ₐ[B p] (B p)⟦X⟧ := substAlgHom (canArg z)
  have he := congrArg f hu
  rw [map_sub, map_one, map_mul, show f X = _ from substAlgHom_X (canArg z)] at he
  apply isUnit_iff_constantCoeff.mpr
  have h := congrArg constantCoeff he
  rw [map_sub, map_one, map_mul, arg_zero, zero_mul, sub_eq_zero] at h
  unfold f at h
  rw [coe_substAlgHom] at h
  unfold valH
  rw [h]; exact isUnit_one

lemma cusp (h2 : p ≠ 2) :
    ∃ M : (B p)⟦X⟧, IsUnit M ∧ M^2=G X ∧ valH p true = M*valH p false ∧
      Finite.slope true X * derH p true =
        M*(K0 X * valH p false + Finite.slope false X * derH p false) := by
  let a : Finite.LocalBase p := Ring.inverse 2
  have ha : 2*a=1 := Ring.mul_inverse_cancel _ (by simpa using Finite.baseUnit p Nat.prime_two h2)
  obtain ⟨m,h₀,hm,hd,hs⟩ := Finite.cubic ha (Finite.baseReg p)
  let f := PowerSeries.map (loc p)
  have hm' : IsUnit (f m) := (isUnit_iff_constantCoeff.mpr (by rw [h₀]; exact isUnit_one)).map f
  have hf : f (Finite.H a) = H p := by
    have hhalf : loc p a = (2:B p)⁻¹ := by
      have he := congrArg (loc p) ha
      rw [map_mul, map_ofNat, map_one] at he
      exact (IsUnit.of_mul_eq_one _ (halfB p h2)).mul_right_inj.mp (he.trans (halfB p h2).symm)
    ext k
    rw [show f = _ from rfl, coeff_map, Finite.H, coeff_mk, Finite.c, map_mul, map_natCast,
      map_pow, map_pow, hhalf]
    rw [H, Cubic.HSeries_coeff]
    exact Finite.normCoeff p h2 k
  have hx : f X = X := PowerSeries.map_X _
  have hv (z : Bool) : f (Finite.F a z) = valH p z := by
    unfold Finite.F Finite.pull valH
    rw [show f (subst (arg z X) (Finite.H a)) = subst (f (arg z X)) (f (Finite.H a))
      from PowerSeries.map_subst (canArg z) _, argMap f (den_unit z), hx, hf]
  have he := congrArg f hm
  rw [map_mul, hv, hv] at he
  refine ⟨f m, hm', ?_, he, ?_⟩
  · have hu := congrArg f hs
    rw [map_mul, map_pow, denMap, denMap, hx] at hu
    rw [G, ← hu, mul_comm (den false X), mul_assoc, Ring.mul_inverse_cancel _ (den_unit _), mul_one]
  · have hd' := congrArg f hd
    rw [map_mul, map_sub, logMap f (den_unit _), logMap f (den_unit _), hx,
      show f (derivative _ m) = derivative _ (f m) from map_derivative _ _] at hd'
    have ht := congrArg (derivative (B p)) he
    have dv (z : Bool) : derivative (B p) (valH p z) = derH p z * Finite.slope z X := by
      rw [valH, derivative_subst (canArg _), Finite.argDiff derivative_X (den_unit _)]; rfl
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd', dv, dv] at ht
    unfold K0; linear_combination ht
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open A181553.Finite (arg den_unit)
variable (p : ℕ) [hp : Fact p.Prime]

lemma lucas (h2 : p ≠ 2) :
    let r := PowerSeries.map (reduce p)
    r (H p) = r (F p : (B p)⟦X⟧) * r (H p)^p := by
  dsimp only
  have ht := congrArg (PowerSeries.map (reduce p)) (digit_series p h2)
  rw [map_add, map_mul, map_mul, map_C, map_natCast, ZMod.natCast_self, map_zero,
    zero_mul, add_zero, map_expand, S_reduce p h2, ← Cubic.powerSeries_pow_char_eq_expand] at ht
  exact ht

lemma lucasAt (h2 : p ≠ 2) (z : Bool) :
    let r := PowerSeries.map (reduce p)
    r (valH p z) = r (valF p z)*r (valH p z)^p := by
  let r := PowerSeries.map (reduce p)
  let a := arg z (X:(B p)⟦X⟧)
  have hs : HasSubst (r a) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (r a) = 0
    rw [show r a = arg z X by rw [show a = _ from rfl, argMap r (den_unit _), show r X = X from map_X _], Finite.arg_zero])
  have hm (Y : (B p)⟦X⟧) : r (subst a Y) = subst (r a) (r Y) :=
    PowerSeries.map_subst (canArg z) _
  let g : (K p)⟦X⟧ →ₐ[K p] (K p)⟦X⟧ := substAlgHom hs
  have he := congrArg g (lucas p h2)
  rw [map_mul, map_pow] at he
  unfold g at he
  simp only [coe_substAlgHom] at he
  change subst (r a) (r (H p)) = subst (r a) (r (F p : (B p)⟦X⟧)) * subst (r a) (r (H p))^p at he
  rw [← hm, ← hm, show subst a (F p : (B p)⟦X⟧) = valF p z from subst_coe (canArg z) _] at he
  exact he

def fluxAt (x : (B p)⟦X⟧) (y : (B p)⟦X⟧) := x*(1-x)*y

lemma mixed (h5 : 5 ≤ p) (z : Bool) :
    let b := arg z X
    let Q := fluxAt p b (derH p z)
    b*(1-b)*(valF p z*derH p z - derF p z*valH p z) = (p:(B p)⟦X⟧)*Q^p := by
  have h := mixed_finite_infinite_wronskian p h5
  have hl : pLift p ((X*(1-X)*derivative (K p) (PowerSeries.map (reduce p) (H p)))^p) =
      C (p:B p) * (X*(1-X)*derivative (B p) (H p))^p := by
    rw [← pLift_map]
    simp only [map_pow, map_mul, map_sub, map_one, PowerSeries.map_X, map_derivative]
  rw [hl, map_natCast] at h
  let g : (B p)⟦X⟧ →ₐ[B p] (B p)⟦X⟧ := substAlgHom (canArg z)
  have he := congrArg g h
  unfold wronskian g at he
  simp only [derivative_coe, map_mul, map_sub, map_pow, map_natCast, map_one, substAlgHom_X,
    coe_substAlgHom, subst_coe (canArg z)] at he
  exact he

def cross {R : Type*} [CommRing R] [Algebra (B p) R] (x : R) :=
  let U (z : Bool) := Polynomial.aeval (arg z x) (F p)
  let V (z : Bool) := Finite.slope z x * Polynomial.aeval (arg z x) (F p).derivative
  U true * (K0 x * U false + V false) - V true * U false

theorem transport (h5 : 5 ≤ p) :
    let j := I0 (C ((2:B p)⁻¹)) X
    j * cross p X = (p:(B p)⟦X⟧) * G X ^ ((p-1)/2) * (j*K0 X)^p := by
  have h2 : p ≠ 2 := by omega
  have hh : 2 * (C ((2:B p)⁻¹) : (B p)⟦X⟧) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C (R:=B p)) (halfB p h2)
  obtain ⟨M,hu,hs,hm,hd⟩ := cusp p h2
  let j := I0 (C ((2:B p)⁻¹)) (X:(B p)⟦X⟧)
  let Y := valH p true
  let Z := fluxAt p (arg true X) (derH p true)
  let V := fluxAt p (arg false X) (derH p false)
  let U := valF p true
  let W := valF p false
  let P : (B p)⟦X⟧ := p
  have hj := iArg hh (den_unit true)
  have hv := iOther hh (den_unit true) (den_unit false)
  have hz := mixed p h5 true
  have hw := mixed p h5 false
  dsimp only at hz hw
  have hZM : M*Z = M*j*K0 X*Y + 3*V := by
    dsimp only [Z, V, fluxAt, j, Y]
    rw [hm, ← hj]
    rw [← hs] at hv
    linear_combination M*I0 (C ((2:B p)⁻¹)) X*hd + derH p false*hv
  have he : Y*M*(j*cross p X) = P*(M*W*Z^p-3*U*V^p) := by
    dsimp only [Y,j,cross,U,W,Z,V,P]
    change valH p true * M * (I0 _ _ * (valF p true *
      (K0 X * valF p false + Finite.slope false X * derF p false) -
        Finite.slope true X * derF p true * valF p false)) = _
    rw [hm, ← hj] at hz
    rw [hm]
    rw [← hs] at hv
    linear_combination M*valF p false*hz - 3*valF p true*hw -
      M*I0 (C ((2:B p)⁻¹)) X*valF p true*valF p false*hd -
      valF p true*(valF p false*derH p false-derF p false*valH p false)*hv
  let r := PowerSeries.map (reduce p)
  let m := (p-1)/2
  have ho : p=2*m+1 := by have := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2); unfold m; omega
  have hM : (r M)^p = r M*(r (G X))^m := by
    conv_lhs => arg 2; rw [ho]
    rw [pow_succ, pow_mul, ← map_pow, hs, mul_comm]
  have hy : r Y = r U * r Y ^ p := lucasAt p h2 true
  have hw' : r W = r U * r (G X)^m := by
    have hw' := lucasAt p h2 false
    have ht := hy
    unfold Y at ht
    rw [hm, map_mul, mul_pow, hM] at ht
    apply ((hu.map r).mul (((valUnit p false).map r).pow p)).mul_right_inj.mp
    change r (valH p false) = r W * r (valH p false)^p at hw'
    linear_combination ht - r M * hw'
  have hpow : (r M*r Z)^p = (r M*r j*r (K0 X)*r Y)^p + 3*(r V)^p := by
    have ht := congrArg r hZM
    simp only [map_mul, map_add, map_ofNat] at ht
    rw [ht, Cubic.powerSeries_pow_char_eq_expand p, map_add,
      map_mul _ (3:(K p)⟦X⟧) (r V), map_ofNat, ← Cubic.powerSeries_pow_char_eq_expand,
      ← Cubic.powerSeries_pow_char_eq_expand]
  have hr : r (M*W*Z^p-3*U*V^p) = r (Y*M*(G X^m*(j*K0 X)^p)) := by
    simp only [map_mul, map_sub, map_ofNat, map_pow]
    rw [hw']
    simp only [mul_pow, hM] at hpow
    linear_combination r U*hpow - r M*(r (G X))^m*(r j)^p*(r (K0 X))^p*hy
  have hl := congrArg (pLift p) hr
  unfold r at hl
  rw [pLift_map, pLift_map, map_natCast] at hl
  apply ((valUnit p true).mul hu).mul_right_inj.mp
  rw [he]
  unfold P
  rw [hl]
  dsimp only [j,m]; ring
end
end A181553.H3A
end
section
namespace A181553.H3A
open Polynomial
open scoped PowerSeries
open A181553.Finite (den top logD arg lin num lead den_unit)
noncomputable section
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
variable {x a b : T} {u v : R⟦X⟧}

/-- Relation between a rational germ at zero and a value in an arbitrary algebra.
Only the denominator at the destination must be a unit. -/
def Tracks (x : T) (u : R⟦X⟧) (a : T) :=
  ∃ n d : R[X], IsUnit (aeval x d) ∧ (d:R⟦X⟧)*u=n ∧ aeval x d*a=aeval x n

lemma Tracks.zero (hu : Tracks x u a) (he : u = 0) : a=0 := by
  obtain ⟨n,d,hd,hn,h⟩ := hu
  rw [he, mul_zero] at hn
  rw [Polynomial.coe_eq_zero_iff.mp hn.symm, map_zero] at h
  exact hd.mul_right_eq_zero.mp h

lemma Tracks.add (hu : Tracks x u a) (hv : Tracks x v b) : Tracks x (u+v) (a+b) := by
  obtain ⟨n,d,hd,hn,h⟩ := hu
  obtain ⟨m,e,he,hm,k⟩ := hv
  refine ⟨e*n+d*m,d*e,by rw [map_mul]; exact hd.mul he,?_,?_⟩
  · simp only [Polynomial.coe_mul, Polynomial.coe_add]; linear_combination (e:R⟦X⟧)*hn+(d:R⟦X⟧)*hm
  · simp only [map_mul, map_add]; linear_combination aeval x e*h+aeval x d*k

lemma Tracks.sub (hu : Tracks x u a) (hv : Tracks x v b) : Tracks x (u-v) (a-b) := by
  obtain ⟨n,d,hd,hn,h⟩ := hu
  obtain ⟨m,e,he,hm,k⟩ := hv
  refine ⟨e*n-d*m,d*e,by rw [map_mul]; exact hd.mul he,?_,?_⟩
  · simp only [Polynomial.coe_mul, Polynomial.coe_sub]; linear_combination (e:R⟦X⟧)*hn-(d:R⟦X⟧)*hm
  · simp only [map_mul, map_sub]; linear_combination aeval x e*h-aeval x d*k

lemma Tracks.eq (hu : Tracks x u a) (hv : Tracks x v b) (he : u = v) : a = b :=
  sub_eq_zero.mp ((hu.sub hv).zero (sub_eq_zero.mpr he))

lemma Tracks.mul (hu : Tracks x u a) (hv : Tracks x v b) : Tracks x (u*v) (a*b) := by
  obtain ⟨n,d,hd,hn,h⟩ := hu
  obtain ⟨m,e,he,hm,k⟩ := hv
  refine ⟨n*m,d*e,by rw [map_mul]; exact hd.mul he,?_,?_⟩
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_mul_mul_comm, hn, hm]
  · rw [map_mul, map_mul, mul_mul_mul_comm, h, k]

lemma Tracks.inv (hu : Tracks x u a) (h₀ : IsUnit u) (h₁ : IsUnit a) :
    Tracks x (Ring.inverse u) (Ring.inverse a) := by
  obtain ⟨n,d,hd,hn,h⟩ := hu
  refine ⟨d,n,by rw [← h]; exact hd.mul h₁,?_,?_⟩
  · rw [← hn, mul_assoc, Ring.mul_inverse_cancel _ h₀, mul_one]
  · rw [← h, mul_assoc, Ring.mul_inverse_cancel _ h₁, mul_one]

lemma Tracks.poly (x : T) (P : R[X]) : Tracks x (P:R⟦X⟧) (aeval x P) :=
  ⟨P,1,by simp,by simp,by simp⟩

lemma Tracks.var (x : T) : Tracks x (PowerSeries.X:R⟦X⟧) x := by
  simpa using (Tracks.poly x (X:R[X]))

lemma Tracks.const (x : T) (c : R) : Tracks x (PowerSeries.C c) (algebraMap R T c) := by
  simpa using Tracks.poly x (C c)

lemma Tracks.nat (x : T) (n : ℕ) : Tracks x (n:R⟦X⟧) (n:T) := by
  simpa using Tracks.const x (n:R)

lemma Tracks.pow (hu : Tracks x u a) (n : ℕ) : Tracks x (u^n) (a^n) := by
  induction n with
  | zero => simpa using Tracks.nat (R:=R) x 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hu

lemma Tracks.eval (hu : Tracks x u a) (P : R[X]) : Tracks x (aeval u P) (aeval a P) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add]; exact hf.add hg
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X]
    exact (Tracks.const x c).mul (hu.pow i)

lemma Tracks.den (hu : Tracks x u a) (z : Bool) : Tracks x (Finite.den z u) (Finite.den z a) := by
  have := hu.eval (Finite.den z (X:R[X])); cases z <;> simpa [Finite.den,map_ofNat] using this

lemma Tracks.mapAux (hu : Tracks x u a) (z : Bool)
    (hd : IsUnit (Finite.den z u)) (ha : IsUnit (Finite.den z a)) :
    Tracks x (arg z u) (arg z a) ∧ Tracks x (logD z u) (logD z a) ∧
      Tracks x (Finite.slope z u) (Finite.slope z a) := by
  have hi := (hu.den z).inv hd ha
  have ht : Tracks x (top z u) (top z a) := by
    have := hu.eval (top z (X:R[X])); cases z <;> simpa [top,map_ofNat] using this
  have hl : Tracks x (lin z u) (lin z a) := by
    have := hu.eval (lin z (X:R[X])); cases z <;> simpa [lin,map_ofNat] using this
  have hc : Tracks x (num z u) (num z a) := by
    have := hu.eval (num z (X:R[X])); cases z <;> simpa [num,map_ofNat] using this
  exact ⟨ht.mul (hi.pow 2),hl.mul hi,hc.mul (hi.pow 3)⟩
end
end A181553.H3A
end
section
namespace A181553.H3A
open Polynomial
open scoped PowerSeries
open A181553.Finite (arg den lead den_unit logD)
noncomputable section
lemma transportEval (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p)
    {T : Type*} [CommRing T] [Algebra (B p) T] (x : T)
    (hv : IsUnit (den false x)) (hz : IsUnit (den true x)) :
    let j := I0 (algebraMap (B p) T ((2:B p)⁻¹)) x
    j * cross p x = (p:T) * G x ^ ((p-1)/2) * (j*K0 x)^p := by
  have u := Tracks.var (R:=B p) x
  obtain ⟨a,b,c⟩ := u.mapAux true (den_unit _) hz
  obtain ⟨d,e,f⟩ := u.mapAux false (den_unit _) hv
  have k := b.sub e
  have g := (u.den true).mul ((u.den false).inv (den_unit _) hv)
  have t : Tracks x (lead (PowerSeries.X:(B p)⟦X⟧)) (lead x) := by
    simpa [lead,map_ofNat] using u.eval (lead (X:(B p)[X]))
  have j := ((Tracks.const x ((2:B p)⁻¹)).mul t).mul ((u.den true).inv (den_unit _) hz)
  have l := a.eval (F p)
  have r := d.eval (F p)
  have w := (l.mul ((k.mul r).add (f.mul (d.eval (F p).derivative)))).sub
    ((c.mul (a.eval (F p).derivative)).mul r)
  exact (j.mul w).eq (((Tracks.nat x p).mul (g.pow ((p-1)/2))).mul ((j.mul k).pow p))
    (transport p h5)
def specialG (p : ℕ) : B p := ((2 : B p)⁻¹)^2 * ((7 : B p)⁻¹)^4

private lemma seven_mul_inv_sq (p : ℕ) [hp : Fact p.Prime] (hp7 : p ≠ 7) :
    (7 : B p) * (7 : B p)⁻¹ = 1 :=
  cast_mul_inv_of_not_dvd p (u := 7)
    (fun h ↦ hp7 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 7)).mp h))

theorem specialG_isUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    IsUnit (specialG p) :=
  ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (halfB p hp2))).pow 2).mul
    ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (seven_mul_inv_sq p hp7))).pow 4)

/-- Transport at (r_0=1-s), in the exact form used by `special_value_of_transport`. -/
theorem transport_at_r0 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    {T : Type*} [CommRing T] [Algebra (B p) T] (s : T) (hs : s^2 = 6) :
    let half := algebraMap (B p) T ((2 : B p)⁻¹)
    let seventh := algebraMap (B p) T ((7 : B p)⁻¹)
    let α := half - 10*s*seventh^2
    let β := half
    let F := hyperPolyMod p ((4 : B p)⁻¹)
    let g := algebraMap (B p) T (specialG p)
    g * (-147*s*aeval α F * aeval β F + 1029*aeval α F * aeval β F.derivative -
          aeval α F.derivative * aeval β F) =
      (p : T)*7^((p-1)/2)*(-147*s*g)^p := by
  let half := algebraMap (B p) T ((2 : B p)⁻¹)
  let seventh := algebraMap (B p) T ((7 : B p)⁻¹)
  let x := 1-s*half
  let α := half-10*s*seventh^2
  let g := algebraMap (B p) T (specialG p)
  have hh : 2*half = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap (B p) T) (halfB p (by omega))
  have h7 : 7*seventh = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap (B p) T) (seven_mul_inv_sq p hp7)
  have pt : Finite.Special x half s α := Finite.special hs hh
    (by unfold x; linear_combination -s*hh)
    (by unfold α; linear_combination 10*s*(7*seventh+1)*h7)
    (IsUnit.of_mul_eq_one _ h7)
  have hg : G x = 7 := by rw [G, pt.ratio, mul_assoc, Ring.mul_inverse_cancel _ pt.dv,mul_one]
  have hk : K0 x = -147*s*Finite.slope true x := by unfold K0; linear_combination -pt.diff
  have hi : I0 half x * Finite.slope true x = g := by
    rw [iArg hh pt.dz, pt.sz]
    simp only [g,specialG,map_mul,map_pow]
    change α*(1-α) = half^2*seventh^4
    unfold α
    apply ((IsUnit.of_mul_eq_one _ hh).pow 2).mul_right_inj.mp
    linear_combination (2+40*s*seventh^2-(2*half+1)*(1+seventh^4))*hh -
      400*seventh^4*hs - ((7*seventh)^2+1)*(7*seventh+1)*h7
  have ht := transportEval p hp5 x pt.dv pt.dz
  dsimp only [cross] at ht
  rw [hg, hk, pt.chain, pt.sz, pt.sv, F_eq_hyperPolyMod p (by omega),
    show I0 half x * (-147*s*Finite.slope true x) = -147*s*g by rw [← hi]; ring] at ht
  dsimp only
  change g * _ = (p : T)*7^((p-1)/2)*(-147*s*g)^p
  nth_rw 1 [← hi]
  convert ht using 1; ring
theorem special_value_at_r0 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    {T : Type*} [CommRing T] [Algebra (B p) T] (s : T) (hs : s^2 = 6) :
    let β := algebraMap (B p) T ((2 : B p)⁻¹)
    let seventh := algebraMap (B p) T ((7 : B p)⁻¹)
    let α := β - 10*s*seventh^2
    let F := hyperPolyMod p ((4 : B p)⁻¹)
    (-147*s*aeval α F*aeval β F + 1029*aeval α F*aeval β F.derivative -
        aeval α F.derivative * aeval β F =
      -147*s*((p : T)*(jacobiSym 7 p : T)*(jacobiSym 6 p : T))) := by
  dsimp only
  exact H3.special_value_of_transport p (by omega) s hs (specialG p)
    (specialG_isUnit p (by omega) hp7) _ (transport_at_r0 p hp5 hp7 s hs)

end
end A181553.H3A
namespace A181553.H3
open Finset Polynomial
noncomputable section

/-- Translate the two equivalent special-point coordinates into the
    convention of the final rational-congruence wrapper. -/
theorem h3_special_value (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp7 : p ≠ 7) :
    SpecialValueAt p ((196 : ModP2 p)⁻¹) := by
  let s : Quad6 p := ⟨0,1⟩
  let d : ModP2 p := (196 : ModP2 p)⁻¹
  let half : ModP2 p := (2 : ModP2 p)⁻¹
  let seventh : ModP2 p := (7 : ModP2 p)⁻¹
  let m := algebraMap (ModP2 p) (Quad6 p)
  have hd : 196*d = 1 := (h3_units p (by omega) (by omega) hp7).1
  have hh : 2*half = 1 := H3A.halfB p (by omega)
  have h7 : 7*seventh = 1 := reg_inv p 7
    (prime_constant_coprime p 7 (Fact.out : p.Prime) (by decide) hp7)
  have hb0 : 98*d = half := by
    linear_combination half*hd - 98*d*hh
  have ha0 : 40*d = 10*seventh^2 := by
    linear_combination 10*seventh^2*hd - 40*d*(7*seventh+1)*h7
  have hb : 98*m d = m half := by
    simpa only [m,map_mul,map_ofNat] using congrArg m hb0
  have ha' : 40*m d = 10*(m seventh)^2 := by
    simpa only [m,map_mul,map_pow,map_ofNat] using congrArg m ha0
  have ha : (98-40*s)*m d = m half - 10*s*(m seventh)^2 := by
    calc
      _ = 98*m d - s*(40*m d) := by ring
      _ = _ := by rw [hb,ha']; ring
  have h6re : (6 : Quad6 p).re = (6 : ModP2 p) := rfl
  have h6im : (6 : Quad6 p).im = 0 := rfl
  have hs : s^2 = 6 := by
    apply QuadraticAlgebra.ext <;> simp [s,pow_two,h6re,h6im]
  have hv := H3A.special_value_at_r0 p hp5 hp7 s hs
  dsimp only at hv
  unfold SpecialValueAt
  change -147*s*aeval ((98-40*s)*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹))*
      aeval (98*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹)) +
      1029*aeval ((98-40*s)*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹))*
        aeval (98*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹)).derivative -
      aeval ((98-40*s)*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹)).derivative*
        aeval (98*m d) (hyperPolyMod p ((4 : ModP2 p)⁻¹)) =
    -147*s*((p : Quad6 p)*(jacobiSym 7 p : Quad6 p)*(jacobiSym 6 p : Quad6 p))
  rw [ha,hb]
  exact hv

/-- Unconditional H3, in the exact local registered-shaped formulation. -/
theorem h3_complete :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 7 →
      OMA.S_oeis_a181553.ModEqQ (∑ k ∈ range p, (40*k+3 : ℚ)*OMA.S_oeis_a181553.a k*OMA.S_oeis_a181553.c k/112^(2*k))
        ((p : ℚ)*jacobiSym (-21) p*(5-2*jacobiSym (-2) p)) (p^2) :=
  h3_conditional h3_special_value

end
end A181553.H3
end
section
namespace A181553.H3A
noncomputable section
open scoped Polynomial
open PowerSeries
variable (p : ℕ) [hp : Fact p.Prime]
def qConst : B p := ((64 : B p)⁻¹) ^ (p - 1)
def J : (B p)[X] := Polynomial.X ^ p *
  (Polynomial.C (qConst p) * F p + Polynomial.C (p:B p) * E₂ p)

theorem H_coeff_mul_p (hp2 : p ≠ 2) (a : ℕ) :
    coeff (p * a) (H p) = coeff a (H p) * (qConst p) ^ a := by
  have aux (i : ℕ) : ((2*(p*i)).choose (p*i) : B p) = ((2*i).choose i : B p) := by
    simpa [H4.Blocks.harm2,← two_mul, mul_left_comm, mul_comm, mul_assoc] using
      H4.NoBorrow.no_borrow p hp2 i i 0 0 hp.out.pos
  rw [H, Cubic.HSeries_coeff, Cubic.HSeries_coeff]
  simp only [Nat.cast_mul]
  rw [show 4*(p*a)=2*(p*(2*a)) by ring, show 2*(p*a)=p*(2*a) by ring,
    aux, show p*(2*a) = 2*(p*a) by ring, aux, show 2*(2*a)=4*a by ring,
    qConst, mul_assoc _ (_ ^ a), ← pow_mul, ← pow_add, show a+(p-1)*a=p*a by
      rw [add_comm, ← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.out.one_le]]
theorem S_eq_H_subst (hp2 : p ≠ 2) :
    S p = (H p).subst (PowerSeries.C (qConst p) * PowerSeries.X) := by
  have hsub : HasSubst (PowerSeries.C (qConst p) * PowerSeries.X) :=
    HasSubst.of_constantCoeff_zero (show constantCoeff (PowerSeries.C (qConst p) * PowerSeries.X) = 0 by simp)
  ext a
  rw [S, coeff_mk, H_coeff_mul_p p hp2 a]
  change _ = MvPowerSeries.coeff (Finsupp.single () a) ((H p).subst (PowerSeries.C (qConst p) * PowerSeries.X))
  rw [PowerSeries.coeff_subst hsub]
  rw [finsum_eq_single _ a]
  · change coeff a (H p) * qConst p ^ a =
      coeff a (H p) • coeff a ((PowerSeries.C (qConst p) * PowerSeries.X) ^ a)
    rw [mul_pow, ← map_pow, coeff_C_mul_X_pow, if_pos rfl, smul_eq_mul]
  · intro d hd
    change coeff d (H p) • coeff a ((PowerSeries.C (qConst p) * PowerSeries.X) ^ d) = 0
    rw [mul_pow, ← map_pow, coeff_C_mul_X_pow, if_neg hd.symm, smul_zero]

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] (a e : R) (he : e ^ 2 = 0) :
    ∀ d : ℕ, (a + e) ^ d = a ^ d + (d : R) * a ^ (d - 1) * e
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    rw [pow_succ, add_pow_of_sq_zero a e he (d + 1)]
    simp only [Nat.add_sub_cancel]
    have h1 : (a ^ (d + 1) + ((d + 1 : ℕ) : R) * a ^ d * e) * (a + e) =
        a ^ (d + 2) + ((d + 2 : ℕ) : R) * a ^ (d + 1) * e + ((d + 1 : ℕ) : R) * a ^ d * e ^ 2 := by
      push_cast; ring
    rw [h1, he, mul_zero, add_zero]
    rfl

/-- First-order Taylor expansion for formal power series substitution with square-zero perturbation. -/
theorem subst_add_sq_zero {R : Type*} [CommRing R] (Y A E : R⟦X⟧)
    (hA : constantCoeff A = 0) (hE : constantCoeff E = 0) (hE2 : E ^ 2 = 0) :
    Y.subst (A + E) = Y.subst A + (d⁄dX R Y).subst A * E := by
  have hA' : MvPowerSeries.constantCoeff A = 0 := hA
  have hE' : MvPowerSeries.constantCoeff E = 0 := hE
  have hsubA : HasSubst A := HasSubst.of_constantCoeff_zero hA'
  have hsubAE : HasSubst (A + E) := HasSubst.of_constantCoeff_zero (by rw [map_add, hA', hE', add_zero])
  have hpow_zero : ∀ (U : R⟦X⟧), constantCoeff U = 0 → ∀ d m, m < d → coeff m (U ^ d) = 0 := by
    intro U hU d
    induction d with
    | zero => intro m hm; omega
    | succ d ih =>
      intro m hm
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff, hU, mul_zero]
      · rw [ih x.1 (by omega), zero_mul]
  ext n
  rw [map_add]
  change MvPowerSeries.coeff (Finsupp.single () n) (Y.subst (A + E)) =
    MvPowerSeries.coeff (Finsupp.single () n) (Y.subst A) + coeff n ((d⁄dX R Y).subst A * E)
  rw [PowerSeries.coeff_subst hsubAE, PowerSeries.coeff_subst hsubA]
  change (∑ᶠ d, coeff d Y • coeff n ((A + E) ^ d)) =
    (∑ᶠ d, coeff d Y • coeff n (A ^ d)) + coeff n ((d⁄dX R Y).subst A * E)
  have hfin1 : ∀ d, d ∉ Finset.range (n + 1) →
      coeff d Y • coeff n ((A + E) ^ d) = 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [hpow_zero (A + E) (by rw [map_add, hA, hE, add_zero]) d n (by omega), smul_zero]
  have hfin2 : ∀ d, d ∉ Finset.range (n + 1) →
      coeff d Y • coeff n (A ^ d) = 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [hpow_zero A hA d n (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ by
      by_contra h; exact hd (hfin1 d h)),
    finsum_eq_sum_of_support_subset _ (fun d hd ↦ by
      by_contra h; exact hd (hfin2 d h))]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      coeff d Y • coeff n ((A + E) ^ d) =
        coeff d Y • coeff n (A ^ d) + coeff d Y • coeff n ((d : R⟦X⟧) * A ^ (d - 1) * E) := by
    intro d _
    rw [add_pow_of_sq_zero A E hE2 d, map_add, smul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [coeff_mul]
  have hsum_d : ∑ d ∈ Finset.range (n + 1), coeff d Y • coeff n ((d : R⟦X⟧) * A ^ (d - 1) * E) =
      ∑ k ∈ Finset.range n, coeff k (d⁄dX R Y) • coeff n (A ^ k * E) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_derivative, Nat.add_sub_cancel, show ((k + 1 : ℕ) : R⟦X⟧) = PowerSeries.C ((k + 1 : ℕ) : R) by simp]
    rw [mul_assoc, coeff_C_mul, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  rw [hsum_d]
  have hanti : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 ((d⁄dX R Y).subst A) * coeff x.2 E =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ k ∈ Finset.range n, coeff k (d⁄dX R Y) * coeff x.1 (A ^ k)) * coeff x.2 E := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq_constantCoeff, hE, mul_zero, mul_zero]
    · congr 1
      change MvPowerSeries.coeff (Finsupp.single () x.1) ((d⁄dX R Y).subst A) = _
      rw [PowerSeries.coeff_subst hsubA]
      change (∑ᶠ k, coeff k (d⁄dX R Y) • coeff x.1 (A ^ k)) = _
      rw [finsum_eq_sum_of_support_subset (s := Finset.range n) _ (fun k hk ↦ by
        by_contra h
        rw [Finset.mem_coe, Finset.mem_range] at h
        apply hk
        dsimp only
        rw [hpow_zero A hA k x.1 (by omega), smul_zero])]
      rfl
  rw [hanti]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

lemma qConst_reduce (hp2 : p ≠ 2) : reduce p (qConst p) = 1 := by
  rw [qConst, map_pow, reduce_inv64 p hp2]
  have h64 : (64 : K p) ≠ 0 := by
    have h := congrArg (reduce p) (inv64_spec p hp2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  exact ZMod.pow_card_sub_one_eq_one (inv_ne_zero h64)

abbrev redS := PowerSeries.map (reduce p)
lemma nilProd {a b : (B p)⟦X⟧} (ha : redS p a = 0) (hb : redS p b = 0) : a*b=0 := by
  ext i
  rw [coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun j _ => H4.SqZero.ker_mul p _ _ ?_ ?_
  · change reduce p _ = 0
    rw [← coeff_map, show PowerSeries.map (reduce p) a = 0 from ha, map_zero]
  · change reduce p _ = 0
    rw [← coeff_map, show PowerSeries.map (reduce p) b = 0 from hb, map_zero]

lemma shift {a b : (B p)⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (he : redS p a = redS p b) (Y : (B p)⟦X⟧) :
    subst a Y = subst b Y + subst b (derivative _ Y)*(a-b) := by
  have hr : redS p (a-b) = 0 := by rw [map_sub,he,sub_self]
  simpa only [add_sub_cancel] using subst_add_sq_zero Y b (a-b) hb
    (by rw [map_sub,ha,hb,sub_self]) (by rw [sq]; exact nilProd p hr hr)

lemma Jred (h2 : p ≠ 2) : (J p).map (reduce p) = Polynomial.X^p*f p := by
  simp [J,f,qConst_reduce p h2]

lemma truncDeg (Y : (B p)⟦X⟧) : (Y.trunc p).natDegree < p := by
  have h := hp.out.pos
  convert natDegree_trunc_lt Y (p-1) using 1 <;> rw [Nat.sub_add_cancel h]

lemma Jdeg : (J p).natDegree < 2*p := by
  unfold J
  refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
  rw [two_mul]
  apply Nat.add_lt_add_of_le_of_lt (Polynomial.natDegree_X_pow_le _)
  apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
  exact max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (truncDeg p _))
    (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (truncDeg p _))
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open A181553.Finite (arg den_unit)
variable (p : ℕ) [hp : Fact p.Prime]
abbrev star := expand (R:=B p) p hp.out.ne_zero

lemma frob (Y : (B p)⟦X⟧) : redS p (star p Y) = redS p Y ^ p := by
  rw [redS,star,map_expand, ← Cubic.powerSeries_pow_char_eq_expand]

lemma digitAt (h2 : p ≠ 2) (z : Bool) :
    valH p z = valF p z * star p (valH p z) +
      (Polynomial.aeval (arg z X) (J p) - star p (arg z X)*valF p z) * star p (derH p z) := by
  let a : (B p)⟦X⟧ := arg z X
  let b := star p a
  let c := C (qConst p)*a^p
  have ha : constantCoeff a = 0 := Finite.arg_zero _
  have h0 : constantCoeff b = 0 := by
    unfold b; rw [star, expand_apply, constantCoeff_subst_X_pow hp.out.ne_zero, ha,map_zero]
  have hc : constantCoeff c = 0 := by simp [c,ha,hp.out.ne_zero]
  have hr : redS p c = redS p b := by
    rw [show b = _ from rfl,frob]
    simp [c,redS,qConst_reduce p h2]
  have hb := HasSubst.of_constantCoeff_zero (show MvPowerSeries.constantCoeff b = 0 from h0)
  have hs := canArg (R:=B p) z
  have compose (Y : (B p)⟦X⟧) : star p (subst a Y) = subst b Y := by
    rw [star,expand_apply,subst_comp_subst_apply hs (HasSubst.X_pow hp.out.ne_zero)]
    unfold b; rw [star,expand_apply]
  have op (Y : (B p)⟦X⟧) : subst a (star p Y) = subst (a^p) Y := by
    rw [star,expand_apply,subst_comp_subst_apply (HasSubst.X_pow hp.out.ne_zero) hs,
      ← coe_substAlgHom hs,map_pow,substAlgHom_X]
  have opS : subst a (star p (S p)) = subst c (H p) := by
    have hu : HasSubst (C (qConst p)*X) :=
      HasSubst.of_constantCoeff_zero (show constantCoeff (C (qConst p)*X) = 0 by simp)
    have hv : HasSubst (a^p) := HasSubst.of_constantCoeff_zero
      (show constantCoeff (a^p) = 0 by simp [ha,hp.out.ne_zero])
    rw [op,S_eq_H_subst p h2,subst_comp_subst_apply hu hv,← coe_substAlgHom hv,
      map_mul,substAlgHom_X, show substAlgHom hv (C (qConst p)) = C (qConst p) from
        AlgHom.commutes (substAlgHom hv) _]
  have htheta : C (p:B p) * subst a (star p (theta (S p))) =
      C (p:B p) * (a^p*subst b (derivative _ (H p))) := by
    have hv : HasSubst (a^p) := HasSubst.of_constantCoeff_zero
      (show constantCoeff (a^p) = 0 by simp [ha,hp.out.ne_zero])
    have rsub {u : (B p)⟦X⟧} (hu : HasSubst u) (Y : (B p)⟦X⟧) :
        redS p (subst u Y) = subst (redS p u) (redS p Y) := PowerSeries.map_subst hu Y
    rw [op,theta,← coe_substAlgHom hv,map_mul,substAlgHom_X,coe_substAlgHom,
      ← pLift_map,← pLift_map]
    apply congrArg (pLift p)
    change redS p _ = redS p _
    rw [map_mul,map_mul,rsub hv,rsub hb,map_pow,show redS p b = redS p a ^ p from frob p a,
      redS,map_derivative,map_derivative,S_reduce p h2]
  have ht := congrArg (substAlgHom hs : (B p)⟦X⟧ →ₐ[B p] (B p)⟦X⟧) (digit_series p h2)
  simp only [map_add,map_mul,coe_substAlgHom, subst_coe hs,map_natCast] at ht
  change valH p z = valF p z * subst a (star p (S p)) +
    (p:(B p)⟦X⟧)*(Polynomial.aeval a (E₂ p)*subst a (star p (theta (S p)))) at ht
  rw [opS,shift p hc h0 hr] at ht
  rw [map_natCast] at htheta
  conv_lhs => rw [ht]
  rw [J,map_mul,map_add,map_mul,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
    Polynomial.aeval_C,map_natCast,valH,derH]
  change _ = _ * star p (subst a (H p)) + _ * star p (subst a (derivative _ (H p)))
  rw [compose,compose]
  change _ = valF p z * subst b (H p) +
    (a^p*(C (qConst p)*valF p z+(p:(B p)⟦X⟧)*Polynomial.aeval a (E₂ p))-b*valF p z)*
      subst b (derivative _ (H p))
  dsimp only [c]
  linear_combination Polynomial.aeval a (E₂ p)*htheta
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open A181553.Finite (arg den den_unit logD)
variable (p : ℕ) [hp : Fact p.Prime]
section
variable {R : Type*} [CommRing R] [Algebra (B p) R]
def value (z : Bool) (x : R) := Polynomial.aeval (arg z x) (F p)
def deltaJ (z : Bool) (x : R) :=
  Polynomial.aeval (arg z x) (J p) - arg z (x^p)*value p z x
def mn (x : R) := G (x^p) + G x^p
def md (x : R) := 2*G x^((p-1)/2+1)
def rowA (x : R) := Finite.slope true (x^p)*(mn p x*value p true x-md p x*value p false x)
  + K0 (x^p)*(mn p x*deltaJ p true x)
def rowB (x : R) := Finite.slope false (x^p)*(mn p x*deltaJ p true x)
  - Finite.slope true (x^p)*(md p x*deltaJ p false x)
end

lemma multiplier (h2 : p ≠ 2) (M : (B p)⟦X⟧) (hs : M^2=G X) :
    md p X*star p M = mn p X*M := by
  let m := (p-1)/2
  have ho : 2*m+1=p := by have := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2); unfold m; omega
  have ht : star p M ^ 2 = G (X^p) := by
    rw [← map_pow,hs,G,map_mul,show star p (Ring.inverse (den false X)) = Ring.inverse (star p (den false X)) from invMap (star p).toRingHom (den_unit false)]
    have h (z : Bool) : star p (den z X) = den z (X^p) := by
      cases z <;> simp [den,star,map_ofNat]
    rw [h,h,G]
  have he : (star p M - M^p)^2 = 0 := by
    have ht' : redS p (star p M - M^p)=0 := by rw [map_sub,frob,map_pow,sub_self]
    rw [sq]; exact nilProd p ht' ht'
  have hg : G X^m*M=M^p := by rw [← hs,← pow_mul,← pow_succ,ho]
  have hi : (M^p)^2 = G X^p := by rw [← pow_mul,mul_comm p,pow_mul,hs]
  have hh : 2*M^p*star p M = G (X^p)+G X^p := by
    rw [← hi,← ht]; linear_combination -he
  change 2*G X^(m+1)*star p M = _ 
  rw [mn,← hh,← hg,pow_succ _ m]
  rw [← hs]; ring

lemma relation (h2 : p ≠ 2) :
    rowA p X*star p (valH p false) + rowB p X*star p (derH p false) = 0 := by
  obtain ⟨M,hu,hs,hm,hd⟩ := cusp p h2
  have hx : star p X = X^p := expand_X _ _
  have arg' (z : Bool) : star p (arg z X) = arg z (X^p) :=
    (argMap (star p).toRingHom (den_unit z)).trans (congrArg (arg z) hx)
  have slope' (z : Bool) : star p (Finite.slope z X) = Finite.slope z (X^p) :=
    (slopeMap (star p).toRingHom (den_unit z)).trans (congrArg (Finite.slope z) hx)
  have k : star p (K0 X) = K0 (X^p) := by
    have l (z : Bool) : star p (logD z X) = logD z (X^p) :=
      (logMap (star p).toRingHom (den_unit z)).trans (congrArg (logD z) hx)
    rw [K0,map_sub,l,l,K0]
  have h := congrArg (star p) hd
  simp only [map_mul,map_add,slope',k] at h
  have ht := congrArg (star p) hm
  rw [map_mul] at ht
  have hh (z : Bool) : valH p z = value p z X*star p (valH p z)+deltaJ p z X*star p (derH p z) := by
    unfold deltaJ
    rw [← arg' z]; exact digitAt p h2 z
  rw [hh true,hh false,ht] at hm
  have hmul := multiplier p h2 M hs
  apply hu.mul_right_eq_zero.mp
  unfold rowA rowB
  linear_combination md p X * Finite.slope true (X^p)*hm - md p X * deltaJ p true X*h -
    (Finite.slope true (X^p)*value p true X*star p (valH p false) +
      deltaJ p true X*(K0 (X^p)*star p (valH p false) +
        Finite.slope false (X^p)*star p (derH p false)))*hmul
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open Finset (range sum_insert)
open scoped PowerSeries
open A181553.Finite (arg den den_unit top lin logD num)
variable {R : Type*} [CommRing R]
def Bd (d : R⟦X⟧) (n : ℕ) (a : R⟦X⟧) :=
  ∃ P : R[X], P.natDegree ≤ n ∧ (P:R⟦X⟧)=d*a
variable {a b d e : R⟦X⟧} {n m : ℕ}

lemma Bd.inc (h : Bd d n a) (hle : n ≤ m) : Bd d m a := by
  obtain ⟨P,hp,hq⟩ := h; exact ⟨P,hp.trans hle,hq⟩
lemma Bd.mul (h : Bd d n a) (g : Bd e m b) : Bd (d*e) (n+m) (a*b) := by
  obtain ⟨P,hp,hq⟩ := h; obtain ⟨Q,hl,hr⟩ := g
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hl),by rw [coe_mul,hq,hr,mul_mul_mul_comm]⟩
lemma Bd.add (h : Bd d n a) (g : Bd d n b) : Bd d n (a+b) := by
  obtain ⟨P,hp,hq⟩ := h; obtain ⟨Q,hl,hr⟩ := g
  exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hp hl),by rw [coe_add,hq,hr,mul_add]⟩
lemma Bd.sub (h : Bd d n a) (g : Bd d n b) : Bd d n (a-b) := by
  obtain ⟨P,hp,hq⟩ := h; obtain ⟨Q,hl,hr⟩ := g
  exact ⟨P-Q,(natDegree_sub_le _ _).trans (max_le hp hl),by rw [coe_sub,hq,hr,mul_sub]⟩
lemma Bd.pow (h : Bd d n a) (k : ℕ) : Bd (d^k) (k*n) (a^k) := by
  obtain ⟨P,hp,hq⟩ := h
  exact ⟨P^k,natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp),by rw [coe_pow,hq,mul_pow]⟩
lemma Bd.pad (h : Bd d n a) (g : Bd e m 1) : Bd (d*e) (n+m) a := by
  simpa only [mul_one] using h.mul g
lemma Bd.padL (h : Bd d n a) (g : Bd e m 1) : Bd (e*d) (m+n) a := by
  simpa only [one_mul] using g.mul h
lemma Bd.padPow {j k : ℕ} (h : Bd (d^j) (j*n) a) (g : Bd d n 1) (hl : j ≤ k) :
    Bd (d^k) (k*n) a := by
  have he := g.pow (k-j)
  rw [one_pow] at he
  have := h.pad he
  rw [← pow_add,← add_mul,Nat.add_sub_of_le hl] at this
  exact this

lemma Bd.eval (h : Bd d n a) (g : Bd d n 1) (P : R[X]) (hl : P.natDegree ≤ m) :
    Bd (d^m) (m*n) (aeval a P) := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hl),map_sum]
  induction range (m+1) using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply Bd.add _ ih
    rw [map_mul,aeval_C,map_pow,aeval_X]
    by_cases hin : i ≤ m
    · obtain ⟨Q,hq,hr⟩ := (h.pow i).padPow g hin
      exact ⟨C (P.coeff i)*Q,(natDegree_C_mul_le _ _).trans hq,by
        rw [coe_mul,coe_C,hr,mul_left_comm]; rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero,zero_mul]
      exact ⟨0,by simp,by simp⟩

def both (x : R) := den false x * den true x

lemma denPow (z : Bool) {t : ℕ} (ht : t ≠ 0) :
    IsUnit (den z ((PowerSeries.X:R⟦X⟧)^t)) := by
  have h := (den_unit (R:=R) z).map (PowerSeries.expand (R:=R) t ht)
  cases z <;> simpa [den,map_ofNat] using h

lemma coeNum (n : ℕ) [n.AtLeastTwo] : (↑(OfNat.ofNat n : R[X]) : R⟦X⟧) = OfNat.ofNat n :=
  map_ofNat Polynomial.coeToPowerSeries.ringHom n

lemma geo {t : ℕ} (ht : t ≠ 0) :
    let x := (PowerSeries.X:R⟦X⟧)^t
    let d := both x
    Bd d (4*t) 1 ∧ Bd d (4*t) (G x) ∧
    (∀ z, Bd (d^2) (2*(4*t)) (arg z x)) ∧
    Bd (d^3) (3*(4*t)) (K0 x) ∧ (∀ z, Bd (d^3) (3*(4*t)) (Finite.slope z x)) := by
  let x := (PowerSeries.X:R⟦X⟧)^t
  let y := (X:R[X])^t
  have hden (z) : (↑(den z y) : R⟦X⟧) = den z x := by
    cases z <;> simp [den,y,x,coeNum 6,coeNum 18,coeNum 54]
  have hu (z) := Ring.mul_inverse_cancel _ (denPow (R:=R) z ht)
  have hb (z) : both x = den (!z) x * den z x := by cases z <;> simp [both,mul_comm]
  have h (z) : both x*Ring.inverse (den z x) = den (!z) x := by
    rw [hb z,mul_assoc,hu,mul_one]
  have ho : Bd (both x) (4*t) 1 := by
    refine ⟨both y,by unfold both den y; simp only [Bool.false_eq_true, ↓reduceIte]; compute_degree!; omega,?_⟩
    rw [both,coe_mul,hden,hden,mul_one]; rfl
  have hl (z : Bool) : Bd (both x) (4*t) (logD z x) := by
    refine ⟨lin z y * den (!z) y,?_,?_⟩
    · cases z <;> simp [lin,den,y] <;> compute_degree! <;> omega
    · rw [logD,mul_left_comm,h,coe_mul,hden]
      cases z <;> simp [lin,x,y,coeNum 3,coeNum 6,coeNum 9,coeNum 54]
  refine ⟨ho,⟨den true y^2,?_,?_⟩,?_,?_,?_⟩
  · simp [den,y]; compute_degree!; omega
  · rw [coe_pow,hden,G,mul_left_comm,h]; simp [sq,x]
  · intro z
    refine ⟨top z y * den (!z) y^2,?_,?_⟩
    · cases z <;> simp [top,den,y] <;> compute_degree! <;> omega
    · rw [arg,mul_left_comm,← mul_pow,h,coe_mul,coe_pow,hden]
      cases z <;> simp [top,x,y,coeNum 2,coeNum 4,coeNum 9]
  · have hz := (hl true).sub (hl false)
    have h3 : Bd (both x^1) (1*(4*t)) (K0 x) := by simpa only [pow_one,one_mul,K0] using hz
    exact h3.padPow ho (by decide)
  · intro z
    refine ⟨num z y * den (!z) y^3,?_,?_⟩
    · cases z <;> simp [num,den,y] <;> compute_degree! <;> omega
    · rw [Finite.slope,mul_left_comm,← mul_pow,h,coe_mul,coe_pow,hden]
      cases z <;> simp [num,x,y,coeNum 2,coeNum 4,coeNum 8,coeNum 9,coeNum 24]
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open A181553.Finite (arg den den_unit)
variable (p : ℕ) [hp : Fact p.Prime]
lemma boundedRows :
    ∃ d : (B p)⟦X⟧, IsUnit d ∧ Bd d (44*p) (rowA p X) ∧ Bd d (44*p) (rowB p X) := by
  let x := (X:(B p)⟦X⟧)
  let d := both x
  let e := both (x^p)
  have h := geo (R:=B p) one_ne_zero
  simp only [pow_one,mul_one] at h
  obtain ⟨hd,hg,ha,_,_⟩ := h
  obtain ⟨he,hg',ha',hk,hs⟩ := geo (R:=B p) hp.out.ne_zero
  have hd' : Bd (d^2) (2*4) 1 := by simpa only [one_pow] using hd.pow 2
  have he' : Bd (e^2) (2*(4*p)) 1 := by simpa only [one_pow] using he.pow 2
  have hd4 : Bd ((d^2)^(2*p)) ((2*p)*(2*4)) 1 := by simpa only [one_pow] using hd'.pow (2*p)
  have hdp : Bd (d^p) (p*4) 1 := by simpa only [one_pow] using hd.pow p
  let D := (d^2)^(2*p)*e^2
  have hf (z) : Bd ((d^2)^(2*p)) ((2*p)*(2*4)) (value p z x) :=
    (ha z).eval hd' _ (by have : (F p).natDegree < p := truncDeg p _; omega)
  have v (z) : Bd D ((2*p)*(2*4)+2*(4*p)) (value p z x) := (hf z).pad he'
  have l (z) : Bd D ((2*p)*(2*4)+2*(4*p)) (deltaJ p z x) := by
    unfold deltaJ
    rw [mul_comm (arg z _)]
    exact (((ha z).eval hd' _ (Jdeg p).le).pad he').sub ((hf z).mul (ha' z))
  have n : Bd (d^p*e) (p*4+4*p) (mn p x) := (hg'.padL hdp).add ((hg.pow p).pad he)
  have u : Bd (d^p*e) (p*4+4*p) (md p x) := by
    have := hp.out.pos
    have hh := ((hg.pow ((p-1)/2+1)).padPow hd (k:=p) (by omega)).pad he
    unfold md
    rw [two_mul]
    exact hh.add hh
  have ud : IsUnit d := (den_unit false).mul (den_unit true)
  have ue : IsUnit e := (denPow false hp.out.ne_zero).mul (denPow true hp.out.ne_zero)
  refine ⟨e^3*((d^p*e)*D), (ue.pow 3).mul (((ud.pow p).mul ue).mul
    (((ud.pow 2).pow (2*p)).mul (ue.pow 2))),?_,?_⟩
  · exact (((hs true).mul ((n.mul (v true)).sub (u.mul (v false)))).add
      (hk.mul (n.mul (l true)))).inc (by omega)
  · exact (((hs false).mul (n.mul (l true))).sub ((hs true).mul (u.mul (l false)))).inc (by omega)
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open scoped PowerSeries
open A181553.Finite (arg den top clearArg)
variable {k : Type*} [Field k]

lemma homog (P N D : k[X]) (u : k⟦X⟧) (h : (D:k⟦X⟧)*u=N)
    (h0 : 0 < P.natDegree) (h1 : P.eval 1 ≠ 0)
    (hn : N.natDegree ≤ D.natDegree) (hd : (N-D).natDegree < D.natDegree)
    (hc : IsCoprime N D) :
    ∃ U : k[X], U.natDegree = P.natDegree * D.natDegree ∧ IsCoprime U D ∧
      (U:k⟦X⟧) = (D:k⟦X⟧)^P.natDegree * aeval u P := by
  have g : Bd (D:k⟦X⟧) D.natDegree 1 := ⟨D,le_rfl,by rw [mul_one]⟩
  have a : Bd (D:k⟦X⟧) D.natDegree u := ⟨N,hn,h.symm⟩
  obtain ⟨U,_,hu⟩ := a.eval g P le_rfl
  obtain ⟨Q,hq⟩ : X-C 1 ∣ P-C (P.eval 1) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  have hq' : Q.natDegree ≤ P.natDegree-1 := by
    by_cases z : Q=0
    · simp [z]
    have hle := natDegree_sub_le P (C (P.eval 1))
    rw [hq,natDegree_mul (X_sub_C_ne_zero 1) z,natDegree_X_sub_C,natDegree_C] at hle
    omega
  obtain ⟨W,hw,he⟩ := a.eval g Q hq'
  have heq : U = C (P.eval 1)*D^P.natDegree + (N-D)*W := by
    apply coe_injective k
    rw [hu,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,
      Polynomial.coe_mul,Polynomial.coe_sub,he,← h]
    have ht := congrArg (aeval u) hq
    rw [map_sub,aeval_C,map_mul,map_sub,aeval_X,aeval_C,map_one] at ht
    rw [sub_eq_iff_eq_add.mp ht]
    change _ = algebraMap k k⟦X⟧ (P.eval 1)*_+_
    have ht' : (D:k⟦X⟧)^P.natDegree=(D:k⟦X⟧)^(P.natDegree-1)*D :=
      by rw [← pow_succ,Nat.sub_add_cancel h0]
    rw [ht']; ring
  refine ⟨U,?_,?_,hu⟩
  · rw [heq,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul h1,natDegree_pow]
    rw [natDegree_C_mul h1,natDegree_pow]
    refine lt_of_le_of_lt natDegree_mul_le (lt_of_lt_of_eq (Nat.add_lt_add_of_lt_of_le hd hw) ?_)
    rw [add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h0]
  obtain ⟨V,_,hv⟩ := a.eval g P.eraseLead P.eraseLead_natDegree_le
  have heq' : U = D*V + C P.leadingCoeff*N^P.natDegree := by
    apply coe_injective k
    rw [hu,Polynomial.coe_add,Polynomial.coe_mul,hv,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,← h,mul_pow]
    have ht := congrArg (aeval u) P.eraseLead_add_C_mul_X_pow
    rw [map_add,map_mul,aeval_C,map_pow,aeval_X] at ht
    rw [← ht]
    change _ = _ + algebraMap k k⟦X⟧ P.leadingCoeff*_
    have ht' : (D:k⟦X⟧)^P.natDegree=(D:k⟦X⟧)^(P.natDegree-1)*D :=
      by rw [← pow_succ,Nat.sub_add_cancel h0]
    rw [ht']; ring
  have hl := leadingCoeff_ne_zero.mpr (show P ≠ 0 by intro ht; simp [ht] at h0)
  obtain ⟨r,s,hr⟩ : IsCoprime (N^P.natDegree) D := hc.pow_left
  refine ⟨r*C P.leadingCoeff⁻¹, s-r*C P.leadingCoeff⁻¹*V,?_⟩
  have hl' : C P.leadingCoeff⁻¹ * C P.leadingCoeff = 1 := by rw [← map_mul,inv_mul_cancel₀ hl,map_one]
  rw [heq']
  linear_combination hr + r*N^P.natDegree*hl'

variable (p : ℕ) [hp : Fact p.Prime]
lemma periodNum (h5 : 5 ≤ p) :
    let t := (X:(K p)[X])^p
    let v := arg false ((PowerSeries.X:(K p)⟦X⟧)^p)
    ∃ U : (K p)[X], U.natDegree = p/4*(4*p) ∧ IsCoprime U (den false t^2) ∧
      (U:(K p)⟦X⟧) = (↑(den false t^2):(K p)⟦X⟧)^(f p).natDegree * aeval v (f p) := by
  let t := (X:(K p)[X])^p
  let d := den false t
  let N := top false t
  have h1 : (f p).eval 1 ≠ 0 := by
    have hh := congrArg (reduce p) (Fsign p h5)
    rw [← Polynomial.eval_map_apply,map_pow,map_neg,map_one] at hh
    exact hh.symm ▸ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hD : (d^2).natDegree = 4*p := by
    have hn : (6:K p) ≠ 0 := by
      have h2 := H4.MidArith.natCast_ne_zero_of_lt p (by decide : 0 < 2) (by omega)
      have h3 := H4.MidArith.natCast_ne_zero_of_lt p (by decide : 0 < 3) (by omega)
      rw [show (6:K p)=2*3 by ring]; exact mul_ne_zero (by exact_mod_cast h2) (by exact_mod_cast h3)
    have he : d.natDegree = 2*p := by
      change (1+6*t+6*t^2).natDegree = _
      rw [show (6:(K p)[X])=C 6 by rw [map_ofNat], natDegree_add_eq_right_of_natDegree_lt,
        natDegree_C_mul hn,natDegree_pow,show t.natDegree=p from natDegree_X_pow _]
      rw [natDegree_C_mul hn,natDegree_pow]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_one,natDegree_C_mul hn,show t.natDegree=p from natDegree_X_pow _]; omega
    rw [natDegree_pow,he]; ring
  have hl : N-d^2 = -(1+4*t)^3 := by simp [N,d,den,top]; ring
  have hc : IsCoprime (1+4*t) d := ⟨9+12*t,-8,by simp [d,den]; ring⟩
  have hc' : IsCoprime N (d^2) := by
    obtain ⟨r,s,h⟩ : IsCoprime ((1+4*t)^3) (d^2) := hc.pow
    exact ⟨-r,s+r,by linear_combination h-r*hl⟩
  have h : (↑(d^2):(K p)⟦X⟧) * arg false ((PowerSeries.X:(K p)⟦X⟧)^p) = N := by
    convert clearArg (denPow (R:=K p) false hp.out.ne_zero) using 1 <;>
      simp [N,d,t,top,den,coeNum 6,coeNum 2,coeNum 9,coeNum 4]
  have hn : N.natDegree ≤ (d^2).natDegree := by
    rw [hD]; simp [N,top,t]; compute_degree!; omega
  have hs : (N-d^2).natDegree < (d^2).natDegree := by
    rw [hl,hD,natDegree_neg,natDegree_pow]
    have ht : (1+4*t).natDegree ≤ p := by unfold t; compute_degree!
    omega
  obtain ⟨U,hu,hu',hv⟩ := homog (f p) N (d^2) _ h (by rw [degree_f p h5]; omega) h1 hn hs hc'
  exact ⟨U,by rw [hu,hD,degree_f p h5],hu',hv⟩
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open scoped PowerSeries
open A181553.Finite (den arg)
variable (p : ℕ) [hp : Fact p.Prime]

lemma oneAt (h5 : 5 ≤ p) : (f p).eval 1 ≠ 0 := by
  have hh := congrArg (reduce p) (Fsign p h5)
  rw [← Polynomial.eval_map_apply,map_one,map_pow,map_neg,map_one] at hh
  exact hh.symm ▸ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

lemma simpleZero (h5 : 5 ≤ p) {T : Type*} [CommRing T] [Algebra (K p) T] (u : T)
    (h : aeval u (f p)=0) : IsUnit (aeval u (f p).derivative) := by
  nontriviality T
  let : CharP T p := CharP.of_ringHom_of_ne_zero (algebraMap (K p) T) p hp.out.ne_zero
  obtain ⟨Q,hQ⟩ : X-C 1 ∣ f p-C ((f p).eval 1) := X_sub_C_dvd_sub_C_eval
  have hw := congrArg (aeval u) hQ
  rw [map_sub,h,aeval_C,map_mul,map_sub,aeval_X,aeval_C,map_one] at hw
  have hu : IsUnit (1-u) := isUnit_of_mul_isUnit_left (y:=aeval u Q) (by
    rw [show (1-u)*aeval u Q=algebraMap (K p) T ((f p).eval 1) by linear_combination hw]
    exact (isUnit_iff_ne_zero.mpr (oneAt p h5)).map _)
  have hd := congrArg (aeval u) (D_eq p h5)
  simp only [D,correction,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,h,zero_mul,
    zero_pow two_ne_zero,mul_zero,add_zero] at hd
  have hh : (1-u)^p=1-u^p := by rw [sub_pow_char,one_pow]
  apply isUnit_of_mul_isUnit_left (y:=-(u*(1-u)*aeval u (E p)))
  rw [show aeval u (f p).derivative * -(u*(1-u)*aeval u (E p))=(1-u)^p by
    rw [hh]; linear_combination hd]
  exact hu.pow p

lemma rigid (h48 : 48 ≤ p) (A B : (K p)[X]) (hb : B.natDegree ≤ 44*p)
    (he : let v := arg false ((PowerSeries.X:(K p)⟦X⟧)^p)
          (A:(K p)⟦X⟧)*aeval v (f p)+(B:(K p)⟦X⟧)*aeval v (f p).derivative=0) :
    B=0 := by
  obtain ⟨U,hu,hc,hn⟩ := periodNum p (by omega)
  let x := AdjoinRoot.root U
  have hU : aeval x U = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
  have hd : IsUnit (den false (x^p)) := by
    obtain ⟨r,s,hs⟩ := hc
    have ht := congrArg (aeval x) hs
    rw [map_add,map_mul,hU,mul_zero,zero_add,map_mul,map_pow,map_one] at ht
    have hr : aeval x (den false ((X:(K p)[X])^p)) = den false (x^p) := by simp [den,map_ofNat]
    rw [hr,sq,← mul_assoc] at ht
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans ht)
  have hx := Tracks.var (R:=K p) x
  have hv := ((hx.pow p).mapAux false (denPow false hp.out.ne_zero) hd).1
  have hz := (Tracks.poly x U).eq (((((hx.pow p).den false).pow 2).pow (f p).natDegree).mul
    (hv.eval (f p))) (by
      rw [hn]
      simp [den,coeNum 6])
  rw [hU] at hz
  have hf := ((hd.pow 2).pow (f p).natDegree).mul_right_eq_zero.mp hz.symm
  have hl := (((Tracks.poly x A).mul (hv.eval (f p))).add
    ((Tracks.poly x B).mul (hv.eval (f p).derivative))).zero he
  rw [hf,mul_zero,zero_add] at hl
  have hdv := (simpleZero p (by omega) _ hf).mul_left_eq_zero.mp hl
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at hdv
  by_contra hne
  have hl' := natDegree_le_of_dvd hdv hne
  rw [hu] at hl'
  have := Nat.mul_le_mul_right (4*p) (show 12 ≤ p/4 by omega)
  omega
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open PowerSeries
open scoped Polynomial
open A181553.Finite (arg den_unit)
variable (p : ℕ) [hp : Fact p.Prime]
abbrev Y0 := star p (valH p false)
abbrev Y1 := star p (derH p false)

lemma independent (h48 : 48 ≤ p) (A Q : (B p)[X]) (hq : Q.natDegree ≤ 44*p)
    (he : redS p ((A:(B p)⟦X⟧)*Y0 p + (Q:(B p)⟦X⟧)*Y1 p) = 0) :
    Q.map (reduce p) = 0 := by
  let v := arg false ((X:(K p)⟦X⟧)^p)
  have hv : HasSubst v := by
    have h : v = expand p hp.out.ne_zero (arg false X) := by
      have ht := argMap (expand (R:=K p) p hp.out.ne_zero).toRingHom (den_unit false)
      exact (ht.trans (congrArg (arg false) (expand_X p hp.out.ne_zero))).symm
    rw [h,expand_apply]
    apply HasSubst.of_constantCoeff_zero
    change constantCoeff _ = 0
    rw [constantCoeff_subst_X_pow hp.out.ne_zero,Finite.arg_zero,map_zero]
  let g : (K p)⟦X⟧ →ₐ[K p] (K p)⟦X⟧ := substAlgHom hv
  have comp (T : (B p)⟦X⟧) :
      redS p (star p (subst (arg false X) T)) = g (redS p T) := by
    let a := arg false (X:(B p)⟦X⟧)
    have ha := canArg (R:=B p) false
    have h : redS p (subst a T) = subst (redS p a) (redS p T) := PowerSeries.map_subst ha _
    have hr : redS p a = arg false X :=
      (argMap (redS p) (den_unit false)).trans (congrArg (arg false) (map_X _))
    unfold g; rw [coe_substAlgHom]
    change redS p (star p (subst a T)) = subst v (redS p T)
    rw [frob,h,hr,Cubic.powerSeries_pow_char_eq_expand,expand_apply,
      subst_comp_subst_apply (canArg _) (HasSubst.X_pow hp.out.ne_zero)]
    have ht := argMap (expand (R:=K p) p hp.out.ne_zero).toRingHom (den_unit false)
    exact congrArg (fun a : (K p)⟦X⟧ => subst a (redS p T))
      ((expand_apply _ _ _).symm.trans (ht.trans (congrArg (arg false) (expand_X _ _))))
  let W := redS p (H p)
  have hw : W = (f p:(K p)⟦X⟧)*W^p := by
    have h := lucas p (by omega)
    dsimp only at h
    rw [← Polynomial.polynomial_map_coe] at h
    exact h
  have hw' : derivative _ W = ((f p).derivative:(K p)⟦X⟧)*W^p := by
    have h := congrArg (derivative (K p)) hw
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_pow,derivative_coe,
      show (p:(K p)⟦X⟧)=0 by simp [← map_natCast (C (R:=K p))],zero_mul,zero_mul,
      mul_zero,zero_add,mul_comm] at h
    exact h
  have ev (P : (K p)[X]) : g (P:(K p)⟦X⟧) = Polynomial.aeval v P := substAlgHom_coe hv _
  have hy : redS p (Y0 p) = Polynomial.aeval v (f p)*g (W^p) := by
    rw [Y0,valH,comp]; exact (congrArg g hw).trans (by rw [map_mul,ev])
  have hz : redS p (Y1 p) = Polynomial.aeval v (f p).derivative*g (W^p) := by
    rw [Y1,derH,comp,redS,map_derivative]; exact (congrArg g hw').trans (by rw [map_mul,ev])
  rw [map_add,map_mul,map_mul,hy,hz,← mul_assoc,← mul_assoc,← add_mul] at he
  have hu : IsUnit W := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff]; simp [W,redS,H,Cubic.HSeries_coeff])
  have hl := ((hu.pow p).map g).mul_left_eq_zero.mp he
  apply rigid p h48 (A.map (reduce p)) _ (Polynomial.natDegree_map_le.trans hq)
  rw [Polynomial.polynomial_map_coe,Polynomial.polynomial_map_coe]
  exact hl

lemma dividePoly (Q : (B p)[X]) (hq : Q.natDegree ≤ 44*p) (h : Q.map (reduce p)=0) :
    ∃ P : (B p)[X], P.natDegree ≤ 44*p ∧ (Q:(B p)⟦X⟧) = C (p:B p)*(P:(B p)⟦X⟧) := by
  have hc (i) : ∃ k : ℕ, Q.coeff i=(p:B p)*k :=
    H4.SqZero.ker_red p _ (by
      change reduce p _ = 0; rw [← Polynomial.coeff_map,h,Polynomial.coeff_zero])
  choose k hk using hc
  let T : (B p)⟦X⟧ := mk fun i => (k i:B p)
  refine ⟨T.trunc (44*p+1),Nat.le_of_lt_succ (natDegree_trunc_lt T _),?_⟩
  ext i
  rw [coeff_C_mul,Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_trunc]
  split
  · unfold T; rw [coeff_mk,hk]
  · rw [mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem rows (h48 : 48 ≤ p) : rowA p (X:(B p)⟦X⟧) = 0 ∧ rowB p (X:(B p)⟦X⟧) = 0 := by
  obtain ⟨d,hd,⟨A,ha,ea⟩,⟨Q,hq,eq⟩⟩ := boundedRows p
  have he : (A:(B p)⟦X⟧)*Y0 p + (Q:(B p)⟦X⟧)*Y1 p = 0 := by
    rw [ea,eq,mul_assoc,mul_assoc,← mul_add,relation p (by omega),mul_zero]
  have hu : IsUnit (Y0 p) := (valUnit p false).map (star p)
  have hr := congrArg (redS p) he
  rw [map_zero] at hr
  have hq' := independent p h48 _ _ hq hr
  have ha' : A.map (reduce p)=0 := by
    apply Polynomial.coe_eq_zero_iff.mp
    rw [Polynomial.polynomial_map_coe]
    rw [map_add,map_mul,map_mul,show redS p (Q:(B p)⟦X⟧)=0 by
      rw [redS,← Polynomial.polynomial_map_coe,hq',Polynomial.coe_zero],zero_mul,add_zero] at hr
    exact (hu.map (redS p)).mul_left_eq_zero.mp hr
  obtain ⟨a,_,h⟩ := dividePoly p _ ha ha'
  obtain ⟨q,hq'',k⟩ := dividePoly p _ hq hq'
  rw [h,k,mul_assoc,mul_assoc,← mul_add] at he
  have hr' := independent p h48 a q hq'' ((pLift_injective p) (by rw [redS,pLift_map,pLift_zero,he]))
  have hQ : (Q:(B p)⟦X⟧) = 0 := by rw [k,← pLift_map,← Polynomial.polynomial_map_coe,hr',
    Polynomial.coe_zero,pLift_zero]
  refine ⟨hd.mul_right_eq_zero.mp ?_,hd.mul_right_eq_zero.mp (eq.symm.trans hQ)⟩
  rw [← ea]
  apply hu.mul_left_eq_zero.mp
  rw [h, mul_assoc]
  rw [k] at hQ
  linear_combination he - Y1 p*hQ
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open scoped PowerSeries
variable (p : ℕ) [hp : Fact p.Prime]
lemma pTimesQ (h2 : p ≠ 2) : (p:B p) * qConst p = p := by
  have ht := H4.SqZero.ker_mul p (p:B p) (qConst p-1)
    (by simp) (by change reduce p _ = 0; rw [map_sub,qConst_reduce p h2,map_one,sub_self])
  linear_combination ht

lemma blockTwo (h2 : p ≠ 2) :
    (H p).trunc (2*p) = F p + C (PowerSeries.coeff 1 (H p))*J p := by
  ext n
  rw [PowerSeries.coeff_trunc,coeff_add,coeff_C_mul,F,PowerSeries.coeff_trunc,J,coeff_X_pow_mul']
  by_cases hn : n < p
  · rw [if_pos (by omega),if_pos hn,if_neg (by omega),mul_zero,add_zero]
  rw [if_neg hn,zero_add,if_pos (show p ≤ n by omega),coeff_add,coeff_C_mul,coeff_C_mul]
  by_cases hn' : n<2*p
  · have h := digit_block p h2 1 (n-p) (by omega)
    rw [H_coeff_mul_p p h2 1,pow_one,Nat.cast_one,mul_one,mul_one,show n-p+p=n by omega] at h
    rw [if_pos hn',h,F,PowerSeries.coeff_trunc,if_pos (by omega)]
    linear_combination PowerSeries.coeff 1 (H p)*(E₂ p).coeff (n-p)*pTimesQ p h2
  · simp [hn',F,E₂,PowerSeries.coeff_trunc,show ¬ n-p < p by omega]

section
variable {R : Type*} [CommRing R]
def opP (P : R[X]) := 16*X*(1-X)*P.derivative.derivative + 16*(1-2*X)*P.derivative-3*P
lemma opP_iff (P : R[X]) : opP P=0 ↔ ode (P:R⟦X⟧)=0 := by
  rw [← coe_eq_zero_iff,opP,ode]
  simp only [coe_sub,coe_mul,coe_add,coe_X,coe_one,coeNum 16,coeNum 3,coeNum 2,PowerSeries.derivative_coe]
lemma opP_add (P Q : R[X]) : opP (P+Q)=opP P+opP Q := by
  simp only [opP,map_add]; ring
lemma opP_scale (a : R) (P : R[X]) : opP (C a*P)= C a*opP P := by
  simp only [opP,derivative_C_mul]; ring
lemma opP_flip (P : R[X]) : opP (P.comp (1-X)) = (opP P).comp (1-X) := by
  simp only [opP,derivative_comp_one_sub_X,map_neg,neg_neg,sub_comp,add_comp,mul_comp,
    X_comp,one_comp,ofNat_comp]; ring
end

lemma opJ (h5 : 5 ≤ p) : opP (J p)=0 := by
  have h2 : p ≠ 2 := by omega
  have h := (opP_iff _).mpr (truncated_ode (H p) (H_ode p h2) (2*p) (by omega)
    (by rw [Nat.cast_mul,mul_pow,prime_sq_zero,mul_zero]))
  rw [blockTwo p h2,opP_add,(opP_iff _).mpr (F_ode p h2),zero_add,opP_scale] at h
  have hu : IsUnit (PowerSeries.coeff 1 (H p)) := by
    rw [H,Cubic.HSeries_coeff,pow_one]
    change IsUnit ((12:B p)*64⁻¹)
    have h3 : (3:B p)*3⁻¹=1 := cast_mul_inv_of_not_dvd p (u:=3) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [show (12:B p)=2^2*3 by ring]
    exact (((IsUnit.of_mul_eq_one _ (halfB p h2)).pow 2).mul (IsUnit.of_mul_eq_one _ h3)).mul
      (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (inv64_spec p h2)))
  exact (hu.map C).mul_right_eq_zero.mp h

lemma symmetricZero (h2 : p ≠ 2) (P : (B p)[X]) (hd : P.natDegree < 2*p)
    (ho : opP P=0) (hs : P.comp (1-X)=P) (hz : P.eval 0=0) : P=0 := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : Nontrivial (B p) := ⟨⟨0,1,fun h => by have ht := congrArg (reduce p) h; simp at ht⟩⟩
  have hh : X^p ∣ P := by
    rw [X_pow_dvd_iff]
    intro j hj
    induction j with
    | zero => rwa [coeff_zero_eq_eval_zero]
    | succ j ih =>
      have he := coeff_X_mul_ode_succ (P:(B p)⟦X⟧) j
      rw [(opP_iff _).mp ho,mul_zero,map_zero,coeff_coe,coeff_coe,ih (by omega),
        mul_zero,sub_zero,← Nat.cast_succ] at he
      exact ((IsUnit.of_mul_eq_one _ (inv16_spec p h2)).mul ((IsUnit.of_mul_eq_one _
        (cast_mul_inv_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j+1) hj))).pow 2)).mul_right_eq_zero.mp he.symm
  have hv : (X-C 1)^p ∣ P := by
    obtain ⟨Q,hq⟩ := hh
    refine ⟨(-1)^p*Q.comp (1-X),?_⟩
    calc
      _ = P.comp (1-X) := hs.symm
      _ = _ := by
        conv_lhs => rw [hq,mul_comp,pow_comp,X_comp]
        rw [← mul_assoc,← mul_pow,map_one,show (X-1)*(-1:(B p)[X])=1-X by ring]
  have hc : IsCoprime (X-C (1:B p)) X := ⟨-1,1,by rw [map_one]; ring⟩
  obtain ⟨Q,hq⟩ := (hc.pow (m:=p) (n:=p)).mul_dvd hv hh
  by_contra hn
  have hq' : Q ≠ 0 := by intro h; rw [hq,h,mul_zero] at hn; contradiction
  have hm := monic_X_sub_C (1:B p)
  rw [hq,((hm.pow p).mul (monic_X_pow p)).natDegree_mul' hq',
    (hm.pow p).natDegree_mul (monic_X_pow p),hm.natDegree_pow,natDegree_X_sub_C,natDegree_X_pow] at hd
  omega

lemma Jmid (h5 : 5 ≤ p) (h8 : p%8=1 ∨ p%8=3) (hj : (J p).eval 1=(F p).eval 1) :
    (J p).eval (2⁻¹) = (2:B p)⁻¹*(F p).eval 2⁻¹ := by
  have h2 : p ≠ 2 := by omega
  have h1 : (F p).eval 1 = 1 := by
    rw [Fsign p h5,(show Even (p/4) from ⟨p/8,by omega⟩).neg_one_pow]
  have hr := reflectF p h2
  rw [h1,map_one,one_mul] at hr
  let P := J p+(J p).comp (1-X)-F p
  have he : P=0 := by
    apply symmetricZero p h2
    · have hj' := Jdeg p
      have hf : (F p).natDegree < p := truncDeg p _
      have hl : (1-X:(B p)[X]).natDegree ≤ 1 := by compute_degree!
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by omega))
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hj' ?_)
      exact lt_of_le_of_lt (natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ hl).trans (Nat.mul_one _).le)) hj'
    · have hs : opP P + opP (F p) = opP (J p)+opP ((J p).comp (1-X)) := by
        rw [← opP_add,show P+F p=J p+(J p).comp (1-X) by unfold P; ring,opP_add]
      rwa [(opP_iff _).mpr (F_ode p h2),opP_flip,opJ p h5,zero_comp,zero_add,add_zero] at hs
    · unfold P
      rw [sub_comp,add_comp,comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X,hr,add_comm]
    · simp [P,hj,h1,Fzero,show (J p).eval 0=0 by simp [J,hp.out.ne_zero]]
  have h := congrArg (eval ((2:B p)⁻¹)) he
  have hh := halfB p h2
  simp only [P,eval_sub,eval_add,eval_comp,eval_one,eval_X,eval_zero,
    show (1:B p)-2⁻¹=2⁻¹ by linear_combination -hh] at h
  linear_combination (2:B p)⁻¹*h-(J p).eval 2⁻¹*hh
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open scoped PowerSeries
open A181553.Finite (den arg logD den_unit clearArg top num)
variable (p : ℕ) [hp : Fact p.Prime]
lemma atPoint (h48 : 48 ≤ p) {R : Type*} [CommRing R] [Algebra (B p) R] (x : R)
    (dv : IsUnit (den false x)) (dz : IsUnit (den true x))
    (ev : IsUnit (den false (x^p))) (ez : IsUnit (den true (x^p))) :
    rowA p x=0 ∧ rowB p x=0 := by
  have u := Tracks.var (R:=B p) x
  have t := u.pow p
  have z := (u.mapAux true (den_unit _) dz).1
  have v := (u.mapAux false (den_unit _) dv).1
  obtain ⟨z',l,s⟩ := t.mapAux true (denPow _ hp.out.ne_zero) ez
  obtain ⟨v',k,r⟩ := t.mapAux false (denPow _ hp.out.ne_zero) ev
  have g := (u.den true).mul ((u.den false).inv (den_unit _) dv)
  have e := (t.den true).mul ((t.den false).inv (denPow _ hp.out.ne_zero) ev)
  have n := e.add (g.pow p)
  have w : Tracks x (2:(B p)⟦X⟧) (2:R) := by simpa using Tracks.nat (R:=B p) x 2
  have d := w.mul (g.pow ((p-1)/2+1))
  have a := z.eval (F p)
  have b := v.eval (F p)
  have c := n.mul ((z.eval (J p)).sub (z'.mul a))
  have f := d.mul ((v.eval (J p)).sub (v'.mul b))
  have h := rows p h48
  exact ⟨((s.mul ((n.mul a).sub (d.mul b))).add ((l.sub k).mul c)).zero h.1,
    ((r.mul c).sub (s.mul f)).zero h.2⟩

lemma cuspJ (h48 : 48 ≤ p) : (J p).eval 1 = (F p).eval 1 := by
  let x := -(4:B p)⁻¹
  let y := x^p
  have h4 : (4:B p)*4⁻¹=1 := cast_mul_inv_of_not_dvd p (u:=4)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hx : 1+4*x=0 := by unfold x; rw [mul_neg,h4,add_neg_cancel]
  have r : reduce p y = reduce p x := by unfold y; rw [map_pow,ZMod.pow_card]
  have hy : reduce p (1+4*y)=0 := by rw [map_add,map_mul,map_one,map_ofNat,r,← map_ofNat (reduce p) 4,
    ← map_one (reduce p),← map_mul,← map_add,hx,map_zero]
  have hsq : (1+4*y)^2=0 := by rw [sq]; exact H4.SqZero.ker_mul p _ _ hy hy
  have hu (a : B p) (ha : reduce p a=reduce p x) (z : Bool) : IsUnit (den z a) := by
    have h : (-8)*den z x=1 := by cases z <;> simp [den] <;> grind
    apply H4.SqZero.isUnit_of_red_ne_zero
    change reduce p _ ≠ 0
    rw [denMap,ha,← denMap]
    exact ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h)).map (reduce p)).ne_zero
  have hv (a : B p) (ha : reduce p a=reduce p x) (hs : (1+4*a)^2=0) : arg false a=1 := by
    apply ((hu a ha false).pow 2).mul_right_inj.mp
    rw [clearArg (hu a ha false),mul_one]
    simp [top,den]; linear_combination -(1+4*a)*hs
  have hs : Finite.slope false y=0 := by simp [Finite.slope,num,hsq]
  have hz : IsUnit (Finite.slope true y) := by
    apply H4.SqZero.isUnit_of_red_ne_zero
    change reduce p _ ≠ 0
    rw [slopeMap _ (hu y r true),r,← slopeMap _ (hu x rfl true)]
    have hn : IsUnit (num true x) := IsUnit.of_mul_eq_one 2 (by simp [num]; grind)
    rw [← Finite.clearSlope (hu x rfl true)] at hn
    exact ((isUnit_of_mul_isUnit_right hn).map (reduce p)).ne_zero
  have hd : IsUnit (md p x) := (IsUnit.of_mul_eq_one _ (halfB p (by omega))).mul
    (((hu x rfl true).mul (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ (hu x rfl false)))).pow _)
  have h := (atPoint p h48 x (hu x rfl false) (hu x rfl true) (hu y r false) (hu y r true)).2
  rw [rowB,hs,zero_mul,zero_sub,neg_eq_zero,hz.mul_right_eq_zero,hd.mul_right_eq_zero,
    deltaJ,value,hv y r hsq,hv x rfl (by rw [hx,zero_pow two_ne_zero]),one_mul,sub_eq_zero] at h
  simpa using h
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open A181553.Finite (den arg top num lin logD clearLog clearArg clearSlope)
variable {R : Type*} [CommRing R] {y e : R}

lemma stepG (he : e^2=0) (hv : IsUnit (den false y)) (hz : IsUnit (den true y))
    (hg : den true (y+e)=7*den false (y+e)) : G y=7*(1-2*K0 y*e) := by
  have hd {z} (h : IsUnit (den z y)) :
      den z (y+e)=den z y*(1+2*logD z y*e) := by
    rw [show den z y*(1+2*logD z y*e)=den z y+2*(den z y*logD z y)*e by ring,
      clearLog h]
    cases z <;> simp [den,lin] <;> grind
  rw [hd hz,hd hv] at hg
  apply hv.mul_left_inj.mp
  rw [G,mul_assoc,Ring.inverse_mul_cancel _ hv,mul_one,K0]
  linear_combination (1-2*logD true y*e)*hg +
    (4*den true y*logD true y^2-28*den false y*logD false y*logD true y)*he

lemma stepV (he : e^2=0) (hv : IsUnit (den false y)) (hw : IsUnit (den false (y+e))) :
    arg false (y+e) = arg false y+Finite.slope false y*e := by
  have h : den false y^3 * (arg false y+Finite.slope false y*e) =
      den false y * top false y + num false y*e := by
    linear_combination den false y*clearArg hv + e*clearSlope hv
  apply ((hv.pow 3).mul (hw.pow 2)).mul_right_inj.mp
  rw [mul_assoc,clearArg hw,mul_comm (den false y^3) (den false (y+e)^2),mul_assoc,h]
  simp only [den,top,num,Bool.false_eq_true,↓reduceIte]
  grind

lemma liftUnit {S : Type*} [CommRing S] (r : R →+* S)
    (sq : ∀ {k}, r k = 0 → k^2=0) {x y : R} (hx : IsUnit x) (h : r y = r x) :
    IsUnit y := by
  have he := sq (k:=y-x) (by rw [map_sub,h,sub_self])
  apply isUnit_of_mul_isUnit_left (y:=2*x-y)
  rw [show y*(2*x-y)=x^2 by linear_combination -he]
  exact hx.pow 2

lemma solveRow {z v a b g h k t u c E : R}
    (hz : IsUnit z) (hv : IsUnit v) (hh : IsUnit h)
    (he : E^2=0) (hc : c^2=1) (hg : g=h*c*(1-k*E))
    (ha : z*(g*a-h*b)+k*(g*t)=0)
    (hb : v*(g*t)-z*(h*u)=0) (hu : u=v*E*b) :
    a=c*b := by
  have ht : g*t=z*h*E*b := by
    apply hv.mul_right_inj.mp
    rw [hu] at hb
    linear_combination hb
  rw [ht,hg] at ha
  have hi : IsUnit (1-k*E) := IsUnit.of_mul_eq_one (1+k*E) (by linear_combination -k^2*he)
  have hf : c*a=b := by
    apply ((hz.mul hh).mul hi).mul_right_inj.mp
    linear_combination ha
  rw [← hf,← mul_assoc,← sq,hc,one_mul]

lemma scalarStep {r c k e : R} (hc : c^2=1) (hr : (r-c)^2=0) (hm : (r-c)*e=0) :
    7*(1-2*k*e)+7*r^2=2*(r*7)*c*(1-k*e) := by
  linear_combination 7*hr + (14*k*e-7)*hc + 14*k*c*hm
end
end A181553.H3A
end
section
namespace A181553.H3A
noncomputable section
open Polynomial
open A181553.Finite (den arg)
open A181553.H4 (Q6)
variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Reduction of the quadratic algebra -/

abbrev QK := QuadraticAlgebra (K p) 6 0

noncomputable def redQ : Q6 p →+* QK p where
  toFun x := ⟨reduce p x.re, reduce p x.im⟩
  map_one' := by ext; exacts [map_one _, map_zero _]
  map_mul' x y := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_ofNat, map_zero]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma redQ_re (x : Q6 p) : (redQ p x).re = reduce p x.re := rfl
lemma redQ_im (x : Q6 p) : (redQ p x).im = reduce p x.im := rfl

omit hp in
lemma natCast_p_Q6 : ((p : ℕ) : Q6 p) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (algebraMap (B p) (Q6 p)), ZMod.natCast_self, map_zero]

lemma ker_eq_p_mul {k : Q6 p} (h : redQ p k = 0) : ∃ k' : Q6 p, k = (p : Q6 p) * k' := by
  have hre : reduce p k.re = 0 := congrArg QuadraticAlgebra.re h
  have him : reduce p k.im = 0 := congrArg QuadraticAlgebra.im h
  obtain ⟨a, ha⟩ := H4.SqZero.ker_red p _ hre
  obtain ⟨b, hb⟩ := H4.SqZero.ker_red p _ him
  refine ⟨⟨a, b⟩, ?_⟩
  ext
  · simp [ha]
  · simp [hb]

lemma ker_sq {k : Q6 p} (h : redQ p k = 0) : k ^ 2 = 0 := by
  obtain ⟨k', rfl⟩ := ker_eq_p_mul p h
  rw [mul_pow, natCast_p_Q6, zero_mul]
lemma nilQ {a b : Q6 p} (h : redQ p a=0) (g : redQ p b=0) : a*b=0 := by
  obtain ⟨u,rfl⟩ := ker_eq_p_mul p h
  obtain ⟨v,rfl⟩ := ker_eq_p_mul p g
  rw [mul_mul_mul_comm,← sq,natCast_p_Q6,zero_mul]

lemma signSq (n : ℕ) (h0 : 0<n) (hn : n<p) : (jacobiSym n p:Q6 p)^2=1 := by
  have h := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h0 hn)).symm
  have hg : (n:ℤ).gcd (p:ℤ)=1 := by rw [Int.gcd_natCast_natCast]; exact h
  exact_mod_cast congrArg (Int.cast (R:=Q6 p)) (jacobiSym.sq_one hg)

lemma charPow (h2 : p ≠ 2) (n : ℤ) :
    (n:QK p)^((p-1)/2)=(jacobiSym n p:QK p) := by
  simpa only [map_pow,map_intCast] using
    congrArg (algebraMap (K p) (QK p)) (H3.half_power_character p h2 n)

lemma frobPoint (h2 : p ≠ 2) (s b : Q6 p) (hs : s^2=6) (hb : 2*b=1) :
    redQ p ((1-s*b)^p) = redQ p (1-(jacobiSym 6 p:Q6 p)*s*b) := by
  have : CharP (QK p) p := charP_of_injective_algebraMap (algebraMap (K p) (QK p)).injective p
  have hodd : p=2*((p-1)/2)+1 := by have := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2); omega
  have hi : 2*redQ p b=1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg (redQ p) hb
  have htwo : (2:QK p)^p=2 := by
    simpa only [map_pow,map_ofNat] using congrArg (algebraMap (K p) (QK p)) (ZMod.pow_card (2:K p))
  have hbp : redQ p b^p=redQ p b := by
    apply (IsUnit.of_mul_eq_one _ hi).mul_right_inj.mp
    rw [hi,← htwo,← mul_pow,hi,one_pow]
  have hsp : redQ p s^p=(jacobiSym 6 p:QK p)*redQ p s := by
    have h6 : (6:QK p)^((p-1)/2)=(jacobiSym 6 p:QK p) := by simpa using charPow p h2 6
    rw [congrArg (fun n => redQ p s^n) hodd,pow_succ _ (2*((p-1)/2)),pow_mul,← map_pow,hs,map_ofNat,h6]
  simp only [map_pow,map_sub,map_mul,map_one,map_intCast,sub_pow_char,one_pow,mul_pow,hsp,hbp]

theorem signed (h48 : 48 ≤ p) (h8 : p%8=1 ∨ p%8=3) : H4.TransferClaim p := by
  let i := algebraMap (B p) (Q6 p)
  let s : Q6 p := ⟨0,1⟩
  let b := i ((2:B p)⁻¹)
  let j := i ((7:B p)⁻¹)
  let c : Q6 p := jacobiSym 7 p
  let t : Q6 p := (jacobiSym 6 p:Q6 p)*s
  let x := 1-s*b
  let y := x^p
  let w := 1-t*b
  let e := w-y
  let m := (p-1)/2
  have h2 : p ≠ 2 := by omega
  have hs : s^2=6 := by ext <;> simp [s,sq,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have hb : 2*b=1 := by simpa only [b,map_mul,map_ofNat,map_one] using congrArg i (halfB p h2)
  have hj : 7*j=1 := by
    have h : (7:B p)*7⁻¹=1 := cast_mul_inv_of_not_dvd p (u:=7) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa only [j,map_mul,map_ofNat,map_one] using congrArg i h
  have h7 : IsUnit (7:Q6 p) := IsUnit.of_mul_eq_one _ hj
  have h3 : IsUnit (3:Q6 p) := by
    have h : (3:B p)*3⁻¹=1 := cast_mul_inv_of_not_dvd p (u:=3) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa only [map_ofNat] using (IsUnit.of_mul_eq_one _ h).map i
  have spec (u : Q6 p) (h : u^2=6) : Finite.Special (1-u*b) b u (b-10*u*j^2) :=
    Finite.special h hb (by linear_combination -u*hb) (by linear_combination 10*u*(7*j+1)*hj) h7
  have a := spec s hs
  have ht : t^2=6 := by
    have hc : (jacobiSym 6 p:Q6 p)^2=1 := by simpa using signSq p 6 (by decide) (by omega)
    unfold t; rw [mul_pow,hc,hs,one_mul]
  have d := spec t ht
  have hc : c^2=1 := by simpa [c] using signSq p 7 (by decide) (by omega)
  have hr : redQ p y=redQ p w := frobPoint p h2 s b hs hb
  have he : redQ p e=0 := by unfold e; rw [map_sub,hr,sub_self]
  have he' := ker_sq p he
  have hy : y+e=w := by unfold e; ring
  have hv : IsUnit (den false y) := liftUnit (redQ p) (ker_sq p) d.dv
    (by change _=redQ p (den false w); rw [denMap,hr,denMap])
  have hz : IsUnit (den true y) := liftUnit (redQ p) (ker_sq p) d.dz
    (by change _=redQ p (den true w); rw [denMap,hr,denMap])
  have uz : IsUnit (Finite.slope true y) := liftUnit (redQ p) (ker_sq p) d.unit
    (by rw [slopeMap _ hz,slopeMap _ d.dz,hr])
  have hsw : IsUnit (Finite.slope false w) := by
    unfold w; rw [d.chain,show (1029:Q6 p)=3*7^3 by ring]; exact (h3.mul (h7.pow 3)).mul d.unit
  have uv : IsUnit (Finite.slope false y) := liftUnit (redQ p) (ker_sq p) hsw
    (by rw [slopeMap _ hv,hr,slopeMap _ (show IsUnit (den false w) from d.dv)])
  have hg : G x=7 := by unfold G x; rw [a.ratio,mul_assoc,Ring.mul_inverse_cancel _ a.dv,mul_one]
  have hd : IsUnit (md p x) := by rw [md,hg]; exact (IsUnit.of_mul_eq_one _ hb).mul (h7.pow _)
  have hg' := stepG he' hv hz (by rw [hy]; exact d.ratio)
  have hsc : redQ p ((7:Q6 p)^m-c)=0 := by
    have h7' : (7:QK p)^m=(jacobiSym 7 p:QK p) := by simpa [m] using charPow p h2 7
    unfold c; rw [map_sub,map_pow,map_ofNat,map_intCast,h7',sub_self]
  have hn : mn p x=md p x*c*(1-K0 y*e) := by
    have ho : 2*m+1=p := by have := Nat.odd_iff.mp (hp.out.odd_of_ne_two h2); unfold m; omega
    have hp7 : (7:Q6 p)^p=7*(7^m)^2 := by rw [← pow_mul,mul_comm m,← pow_succ',ho]
    change G y+G x^p=2*G x^(m+1)*c*_
    rw [hg',hg,hp7,pow_succ _ m]
    exact scalarStep hc (ker_sq p hsc) (nilQ p hsc he)
  have hv' := stepV he' hv (by rw [hy]; exact d.dv)
  rw [hy,show arg false w=b from d.sv] at hv'
  have hjm : aeval b (J p)=b*aeval b (F p) := by
    have hj' := congrArg i (Jmid p (by omega) h8 (cuspJ p h48))
    rw [map_mul] at hj'
    simpa only [b,i,aeval_def,eval₂_at_apply] using hj'
  have hu : deltaJ p false x=Finite.slope false y*e*value p false x := by
    have ha : arg false x=b := a.sv
    unfold deltaJ value
    rw [ha,hjm]
    linear_combination aeval b (F p)*hv'
  obtain ⟨u,v⟩ := atPoint p h48 x a.dv a.dz hv hz
  have h := solveRow uz uv hd he' hc hn (a:=value p true x) (b:=value p false x)
    (t:=deltaJ p true x) u v hu
  unfold value x at h
  rw [a.sz,a.sv,F_eq_hyperPolyMod p h2] at h
  unfold H4.TransferClaim H4.alpha H4.F H4.beta
  rw [map_pow]
  exact h
end
end A181553.H3A
end
section
namespace A181553.H4
noncomputable section
open Polynomial Finset
def factQuot (a b : ℕ) := a.factorial / (b.factorial * (a-b).factorial)
def fastF (p : ℕ) (x : Q6 p) : ℕ → Q6 p
  | 0 => 0
  | k+1 => fastF p x k + algebraMap (B p) (Q6 p)
      (((factQuot (4*k) (2*k)*factQuot (2*k) k:ℕ):B p)*((64:B p)⁻¹)^k)*x^k

lemma fastEval (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (x : Q6 p) :
    aeval x (F p) = fastF p x p := by
  unfold F hyperPolyMod
  rw [map_sum]
  suffices ∀ n ≤ p, ∑ k ∈ range n, aeval x (C (hyperCoeffMod p ((4:B p)⁻¹) k)*X^k) =
      fastF p x n from this p le_rfl
  intro n hn
  induction n with
  | zero => simp [fastF]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),map_mul,aeval_C,map_pow,aeval_X,
      hyperCoeffMod_quarter p h2 hn, Nat.choose_eq_factorial_div_factorial (by omega : 2*n ≤ 4*n),
      Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 2*n)]
    rfl

set_option maxHeartbeats 2000000 in
theorem transfer (p : ℕ) [hp : Fact p.Prime] (h11 : 11 ≤ p) (h8 : p%8=1 ∨ p%8=3) :
    TransferClaim p := by
  by_cases hl : 48 ≤ p
  · exact H3A.signed p hl h8
  have hh := hp.out
  have h2 : p ≠ 2 := by omega
  unfold TransferClaim
  rw [fastEval p h2,fastEval p h2]
  have h : p=11 ∨ p=17 ∨ p=19 ∨ p=25 ∨ p=27 ∨ p=33 ∨ p=35 ∨ p=41 ∨ p=43 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact False.elim ((by decide : ¬ Nat.Prime _) hh) | skip
  all_goals norm_num
  all_goals decide +kernel

theorem h4_complete : RegisteredH4 := h4_of_transfer transfer
end
end A181553.H4
end
section
namespace OMA.S_oeis_a181553

theorem H3 :
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 7 →
        ModEqQ (∑ k ∈ Finset.range p, (40 * k + 3 : ℚ) * a k * c k / 112 ^ (2 * k))
          ((p : ℚ) * jacobiSym (-21) p * (5 - 2 * jacobiSym (-2) p)) (p ^ 2)) :=
  A181553.H3.h3_complete

theorem H4 :
      (∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
        ModEqQ (∑ k ∈ Finset.range p, (a k : ℚ) * c k / 112 ^ (2 * k))
          ((jacobiSym 7 p : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p)) (p ^ 2)) :=
  A181553.H4.h4_complete
end OMA.S_oeis_a181553
end
section
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

open scoped BigOperators
open Finset
noncomputable section

def hCoeff (k : ℕ) : ℝ := (c k : ℝ) * ((64 : ℝ)⁻¹)^k

def H (x : ℝ) : ℝ := ∑' k : ℕ, hCoeff k * x^k

def Hprime (x : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ)+1) * hCoeff (k+1) * x^k

def Hsecond (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ)+2) * ((k : ℝ)+1) * hCoeff (k+2) * x^k

def alpha : ℝ := 1/2 - 10*Real.sqrt 6/49

def term (k : ℕ) : ℝ := (40*k+3 : ℝ) * a k * c k / 112^(2*k)

lemma hCoeff_eq_formal (k : ℕ) :
    hCoeff k = PowerSeries.coeff k (Cubic.HSeries ((64 : ℝ)⁻¹)) := by
  rw [Cubic.HSeries_coeff]
  rfl

lemma hCoeff_zero : hCoeff 0 = 1 := by
  norm_num [hCoeff,c]

lemma hCoeff_nonneg (k : ℕ) : 0 ≤ hCoeff k := by
  unfold hCoeff
  positivity

lemma hCoeff_step (k : ℕ) :
    16*((k : ℝ)+1)^2*hCoeff (k+1) =
      (4*(k : ℝ)+1)*(4*(k : ℝ)+3)*hCoeff k := by
  simp only [hCoeff_eq_formal]
  exact H3A.H_coeff_step ((64 : ℝ)⁻¹) (by norm_num) k

lemma hCoeff_succ_le (k : ℕ) : hCoeff (k+1) ≤ hCoeff k := by
  have hs := hCoeff_step k
  have hk : (0 : ℝ) ≤ k := by positivity
  have hd : 0 ≤ 16*((k : ℝ)+1)^2 - (4*(k : ℝ)+1)*(4*(k : ℝ)+3) := by
    nlinarith
  have hp := mul_nonneg hd (hCoeff_nonneg k)
  by_contra! h
  have hpos : 0 < 16*((k : ℝ)+1)^2 := by positivity
  have hh := mul_pos hpos (sub_pos.mpr h)
  nlinarith only [hs,hp,hh]

lemma hCoeff_le_one (k : ℕ) : hCoeff k ≤ 1 := by
  induction k with
  | zero => simp [hCoeff_zero]
  | succ k ih => exact (hCoeff_succ_le k).trans ih

/-- The radical identity required at the final special point. -/
lemma radical_factor : 3*Real.sqrt 7*Real.sqrt 2 = Real.sqrt 6*Real.sqrt 21 := by
  have h7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h21 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hl : (3*Real.sqrt 7*Real.sqrt 2)^2 = 126 := by
    calc
      _ = 9*(Real.sqrt 7)^2*(Real.sqrt 2)^2 := by ring
      _ = 126 := by norm_num [h7,h2]
  have hr : (Real.sqrt 6*Real.sqrt 21)^2 = 126 := by
    norm_num [mul_pow,h6,h21]
  have hp : 0 < 3*Real.sqrt 7*Real.sqrt 2 + Real.sqrt 6*Real.sqrt 21 := by positivity
  have hz : (3*Real.sqrt 7*Real.sqrt 2 - Real.sqrt 6*Real.sqrt 21) *
      (3*Real.sqrt 7*Real.sqrt 2 + Real.sqrt 6*Real.sqrt 21) = 0 := by
    nlinarith only [hl,hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hp))

/-- Exact algebraic cancellation after the two real Wronskian evaluations. -/
lemma weighted_value (A B A' B' : ℝ)
    (hA : A = Real.sqrt 7/3*B)
    (hA' : A' = Real.sqrt 7/3*(1029*B' - 147*Real.sqrt 6*B))
    (hmid : B*B' = Real.sqrt 2/Real.pi) :
    (147*Real.sqrt 6*A*B + A'*B + 2401*A*B')/(49*Real.sqrt 6) =
      70*Real.sqrt 21/(9*Real.pi) := by
  have hs : Real.sqrt 6 ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  calc
    _ = (70*Real.sqrt 7/(3*Real.sqrt 6))*(B*B') := by
      rw [hA,hA']
      field_simp [hs]; ring
    _ = (70/(9*Real.pi))*((3*Real.sqrt 7*Real.sqrt 2)/Real.sqrt 6) := by
      rw [hmid]
      field_simp [hs,hp]; ring
    _ = _ := by
      rw [radical_factor]
      field_simp [hs,hp]

/-- The exact registered-shaped H1 conclusion, conditional on the three analytic packets. -/
theorem h1_of_analytic_inputs
    (hBrafman : HasSum term
      ((147*Real.sqrt 6*H alpha*H (1/2) + Hprime alpha*H (1/2) +
        2401*H alpha*Hprime (1/2))/(49*Real.sqrt 6)))
    (hA : H alpha = Real.sqrt 7/3*H (1/2))
    (hA' : Hprime alpha = Real.sqrt 7/3*(1029*Hprime (1/2) - 147*Real.sqrt 6*H (1/2)))
    (hmid : H (1/2)*Hprime (1/2) = Real.sqrt 2/Real.pi) :
    HasSum (fun k : ℕ => (40*k+3 : ℝ)*a k*c k/112^(2*k))
      (70*Real.sqrt 21/(9*Real.pi)) := by
  change HasSum term _
  rw [← weighted_value (H alpha) (H (1/2)) (Hprime alpha) (Hprime (1/2)) hA hA' hmid]
  exact hBrafman

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

open Set
noncomputable section

lemma summable_quad_geom {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+2)^2*r^n) := by
  have h0 := summable_geometric_of_norm_lt_one hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hs : Summable (fun n : ℕ => (n : ℝ)^2*r^n +
      (4*((n : ℝ)^1*r^n) + 4*r^n)) :=
    h2.add ((h1.mul_left (4 : ℝ)).add (h0.mul_left (4 : ℝ)))
  rw [show (fun n : ℕ => ((n : ℝ)+2)^2*r^n) =
      (fun n : ℕ => (n : ℝ)^2*r^n +
        (4*((n : ℝ)^1*r^n) + 4*r^n)) from by
    funext n
    ring]
  exact hs

lemma summable_bounded_series (b : ℕ → ℝ)
    (hb : ∀ n, ‖b n‖ ≤ ((n : ℝ)+2)^2) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => b n*x^n) := by
  have hr : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hx
  refine (summable_quad_geom hr).of_norm_bounded ?_
  intro n
  rw [norm_mul, norm_pow, Real.norm_eq_abs x]
  exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (abs_nonneg x) _)

lemma hCoeff_norm_le (n : ℕ) : ‖hCoeff n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hCoeff_nonneg n)]
  exact hCoeff_le_one n

lemma hprimeCoeff_norm_le (n : ℕ) :
    ‖((n : ℝ)+1)*hCoeff (n+1)‖ ≤ (n : ℝ)+1 := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  simpa using mul_le_mul_of_nonneg_left (hCoeff_norm_le (n+1)) (by positivity : 0 ≤ (n : ℝ)+1)

lemma hsecondCoeff_norm_le (n : ℕ) :
    ‖((n : ℝ)+2)*((n : ℝ)+1)*hCoeff (n+2)‖ ≤ ((n : ℝ)+2)^2 := by
  rw [norm_mul, norm_mul, Real.norm_eq_abs ((n : ℝ)+2), Real.norm_eq_abs ((n : ℝ)+1),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+2),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  calc
    _ ≤ ((n : ℝ)+2)*((n : ℝ)+1)*1 :=
      mul_le_mul_of_nonneg_left (hCoeff_norm_le (n+2)) (by positivity)
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma H_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => hCoeff n*x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  exact (hCoeff_norm_le n).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma Hprime_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)*hCoeff (n+1)*x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  exact (hprimeCoeff_norm_le n).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma Hsecond_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+2)*((n : ℝ)+1)*hCoeff (n+2)*x^n) :=
  summable_bounded_series _ hsecondCoeff_norm_le hx

lemma H_zero : H 0 = 1 := by
  unfold H
  rw [(H_summable (x := 0) (by norm_num)).tsum_eq_zero_add]
  simp [hCoeff_zero]

lemma H_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ H x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  unfold H
  rw [(H_summable hx).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, hCoeff_zero]
  exact le_add_of_nonneg_right (tsum_nonneg (fun n => mul_nonneg (hCoeff_nonneg _) (pow_nonneg hx0 _)))

/-- Uniform differentiation on a smaller open interval; shift the constant term
first, avoiding the exceptional derivative of x^0. -/
lemma series_hasDerivAt (b : ℕ → ℝ) (hb : ∀ n, ‖b n‖ ≤ (n : ℝ)+1)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => ∑' n : ℕ, b n*y^n)
      (∑' n : ℕ, ((n : ℝ)+1)*b (n+1)*x^n) x := by
  let r : ℝ := (|x|+1)/2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hmem : x ∈ Ioo (-r) r := abs_lt.mp hxr
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr0⟩
  have hmajor := summable_quad_geom (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ => b (n+1)*z^(n+1))
        (((n : ℝ)+1)*b (n+1)*y^n) y := by
    intro n y _
    simpa [Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_pow (n+1) y).const_mul (b (n+1))
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖((n : ℝ)+1)*b (n+1)*y^n‖ ≤ ((n : ℝ)+2)^2*r^n := by
    intro n y hy
    have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    have hb' := hb (n+1)
    push_cast at hb'
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs ((n : ℝ)+1),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1), Real.norm_eq_abs y]
    have hprod : ((n : ℝ)+1)*‖b (n+1)‖ ≤ ((n : ℝ)+2)^2 := by
      calc
        _ ≤ ((n : ℝ)+1)*((n : ℝ)+1+1) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul hprod (pow_le_pow_left₀ (abs_nonneg y) hy' _) (by positivity) (by positivity)
  have hs0 : Summable (fun n : ℕ => b (n+1)*(0 : ℝ)^(n+1)) := by simp
  have htail := hasDerivAt_tsum_of_isPreconnected hmajor isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected hd hbound hzero hs0 hmem
  have hfull := htail.const_add (b 0)
  apply hfull.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
  have hy1 : |y| < 1 := (abs_lt.mpr hy).trans hr1
  have hs := summable_bounded_series b (fun n => (hb n).trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) hy1
  rw [hs.tsum_eq_zero_add]
  simp

lemma H_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt H (Hprime x) x := by
  unfold H Hprime
  exact series_hasDerivAt hCoeff (fun n => (hCoeff_norm_le n).trans
    (by linarith [Nat.cast_nonneg (α := ℝ) n])) hx

lemma Hprime_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt Hprime (Hsecond x) x := by
  unfold Hprime Hsecond
  convert series_hasDerivAt (fun n => ((n : ℝ)+1)*hCoeff (n+1)) hprimeCoeff_norm_le hx using 1
  apply tsum_congr
  intro n
  push_cast; ring

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

noncomputable section

lemma weighted_series_summable (q : ℕ → ℝ) (j : ℕ)
    (hq0 : ∀ n, 0 ≤ q n) (hq : ∀ n, q n ≤ ((n : ℝ)+2)^2)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => q n * hCoeff (n+j) * x^n) := by
  apply summable_bounded_series _ _ hx
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 n) (hCoeff_nonneg _))]
  calc
    _ ≤ q n * 1 := mul_le_mul_of_nonneg_left (hCoeff_le_one _) (hq0 n)
    _ ≤ _ := by simpa using hq n

lemma tsum_shift_mul (b : ℕ → ℝ) (x : ℝ)
    (hs : Summable (fun n : ℕ => b n * x^n)) :
    (∑' n : ℕ, b n * x^n) = b 0 + x*(∑' n : ℕ, b (n+1)*x^n) := by
  calc
    _ = b 0 + ∑' n : ℕ, b (n+1)*x^(n+1) := by
      rw [hs.tsum_eq_zero_add]; simp
    _ = b 0 + ∑' n : ℕ, x*(b (n+1)*x^n) := by
      congr 1
      apply tsum_congr
      intro n
      rw [pow_succ]
      ring
    _ = _ := by rw [tsum_mul_left]

/-- The shifted first moment of the derivative coefficients. -/
lemma Hprime_add_xHsecond_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Hprime x + x*Hsecond x = ∑' n : ℕ, ((n : ℝ)+1)^2*hCoeff (n+1)*x^n := by
  have hs : Summable (fun n : ℕ => (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) :=
    weighted_series_summable (fun n => (n : ℝ)*((n : ℝ)+1)) 1
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)) x hs
  have ht' : (∑' n : ℕ, (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) = x*Hsecond x := by
    simpa [Hsecond, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num,
      mul_comm, mul_left_comm, mul_assoc] using ht
  calc
    _ = (∑' n : ℕ, ((n : ℝ)+1)*hCoeff (n+1)*x^n) +
        (∑' n : ℕ, (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) := by
      rw [ht']; rfl
    _ = ∑' n : ℕ, (((n : ℝ)+1)*hCoeff (n+1)*x^n +
        (n : ℝ)*((n : ℝ)+1)*hCoeff (n+1)*x^n) :=
      ((Hprime_summable hx).tsum_add hs).symm
    _ = _ := by
      apply tsum_congr
      intro n
      ring

lemma H_first_moment {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (n : ℝ)*hCoeff n*x^n) = x*Hprime x := by
  have hs := weighted_series_summable (fun n => (n : ℝ)) 0
    (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)*hCoeff n) x (by simpa using hs)
  simpa [Hprime, Nat.cast_add] using ht

lemma H_second_moment {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (n : ℝ)^2*hCoeff n*x^n) = x*(Hprime x+x*Hsecond x) := by
  have hs := weighted_series_summable (fun n => (n : ℝ)^2) 0
    (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have ht := tsum_shift_mul (fun n => (n : ℝ)^2*hCoeff n) x (by simpa using hs)
  rw [Hprime_add_xHsecond_eq_tsum hx]
  simpa [Nat.cast_add] using ht

/-- The real hypergeometric ODE, with denominators cleared by 16. -/
theorem H_ode {x : ℝ} (hx : |x| < 1) :
    16*x*(1-x)*Hsecond x + 16*(1-2*x)*Hprime x - 3*H x = 0 := by
  have hD : Summable (fun n : ℕ => (n : ℝ)*hCoeff n*x^n) := by
    simpa using weighted_series_summable (fun n => (n : ℝ)) 0
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have hQ : Summable (fun n : ℕ => (n : ℝ)^2*hCoeff n*x^n) := by
    simpa using weighted_series_summable (fun n => (n : ℝ)^2) 0
      (fun n => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  have hrec : 16*(Hprime x+x*Hsecond x) =
      16*(∑' n : ℕ, (n : ℝ)^2*hCoeff n*x^n) +
      16*(∑' n : ℕ, (n : ℝ)*hCoeff n*x^n) + 3*H x := by
    calc
      _ = ∑' n : ℕ, 16*(((n : ℝ)+1)^2*hCoeff (n+1)*x^n) := by
        rw [Hprime_add_xHsecond_eq_tsum hx, tsum_mul_left]
      _ = ∑' n : ℕ, ((16*((n : ℝ)^2*hCoeff n*x^n) +
          16*((n : ℝ)*hCoeff n*x^n)) + 3*(hCoeff n*x^n)) := by
        apply tsum_congr
        intro n
        calc
          _ = (16*((n : ℝ)+1)^2*hCoeff (n+1))*x^n := by ring
          _ = _ := by rw [hCoeff_step]; ring
      _ = _ := by
        rw [((hQ.mul_left 16).add (hD.mul_left 16)).tsum_add ((H_summable hx).mul_left 3),
          (hQ.mul_left 16).tsum_add (hD.mul_left 16)]
        simp only [tsum_mul_left, H]
  rw [H_first_moment hx, H_second_moment hx] at hrec
  nlinarith only [hrec]

lemma H_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt H x :=
  (H_hasDerivAt hx).continuousAt

lemma Hprime_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt Hprime x :=
  (Hprime_hasDerivAt hx).continuousAt

lemma Hprime_zero : Hprime 0 = 3/16 := by
  have h := hCoeff_step 0
  norm_num [hCoeff_zero] at h
  have h1 : hCoeff 1 = 3/16 := by linarith
  unfold Hprime
  rw [(Hprime_summable (x := 0) (by norm_num)).tsum_eq_zero_add]
  simp [h1]

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

open Set
noncomputable section

lemma interval_const_of_zero {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x : ℝ} (hx : x ∈ Icc a b) : f x = f a := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · have hc' : ContinuousOn f (Icc a x) := hc.mono (fun y hy =>
        ⟨hy.1, hy.2.trans hx.2⟩)
    have hd' : ∀ y ∈ Ioo a x, HasDerivAt f ((fun _ : ℝ => (0 : ℝ)) y) y :=
      fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩
    obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc' hd'
    have hz : (f x - f a) / (x-a) = 0 := hy.symm
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr (ne_of_gt h)))

def complementaryInvariant (x : ℝ) : ℝ :=
  x*(1-x)*(H x*Hprime (1-x) + Hprime x*H (1-x))

lemma complementary_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt complementaryInvariant 0 x := by
  have hx' : |x| < 1 := by rw [abs_lt]; exact ⟨by linarith [hx.1], hx.2⟩
  have hy' : |1-x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
  have hi : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun t : ℝ => 1-t) ((0 : ℝ)-1) x at h
    rw [zero_sub] at h
    exact h
  have hy := (H_hasDerivAt hy').comp x hi
  have hy1 := (Hprime_hasDerivAt hy').comp x hi
  have hI := (hasDerivAt_id x).mul hi
  have hd := hI.mul (((H_hasDerivAt hx').mul hy1).add ((Hprime_hasDerivAt hx').mul hy))
  have hox := H_ode hx'
  have hoy := H_ode hy'
  have hz : (1*(1-x)+x*(-1))*(H x*Hprime (1-x)+Hprime x*H (1-x)) +
      x*(1-x)*(Hprime x*Hprime (1-x)+H x*(Hsecond (1-x)*(-1)) +
        (Hsecond x*H (1-x)+Hprime x*(Hprime (1-x)*(-1)))) = 0 := by
    linear_combination (H (1-x)*hox - H x*hoy)/16
  -- `id` is definitionally the identity; expose the derivative value.
  change HasDerivAt complementaryInvariant
    ((1*(1-x)+x*(-1))*(H x*Hprime (1-x)+Hprime x*H (1-x)) +
      x*(1-x)*(Hprime x*Hprime (1-x)+H x*(Hsecond (1-x)*(-1)) +
        (Hsecond x*H (1-x)+Hprime x*(Hprime (1-x)*(-1))))) x at hd
  rw [hz] at hd
  exact hd

lemma complementary_constant {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    complementaryInvariant b = complementaryInvariant a := by
  have hc : ContinuousOn complementaryInvariant (Icc a b) := by
    intro x hx
    have h : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    exact (complementary_hasDerivAt h).continuousAt.continuousWithinAt
  exact interval_const_of_zero hc (fun x hx => complementary_hasDerivAt
    ⟨ha.trans hx.1, hx.2.trans hb⟩) ⟨hab, le_rfl⟩

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

open Filter
open scoped Topology
noncomputable section

lemma c_factorial_identity (n : ℕ) :
    c n * (n.factorial)^2 * (2*n).factorial = (4*n).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2*n ≤ 4*n by omega)
  rw [show 4*n-2*n=2*n by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega] at h2
  unfold c
  calc
    _ = (4*n).choose (2*n) * ((2*n).choose n * n.factorial * n.factorial) *
        (2*n).factorial := by ring
    _ = (4*n).choose (2*n) * (2*n).factorial * (2*n).factorial := by rw [h2]
    _ = _ := h1

lemma hCoeff_factorial_ratio (n : ℕ) :
    hCoeff n = ((4*n).factorial : ℝ) /
      (((2*n).factorial : ℝ) * (n.factorial : ℝ)^2 * 64^n) := by
  have h : (c n : ℝ)*(n.factorial : ℝ)^2*((2*n).factorial : ℝ) =
      ((4*n).factorial : ℝ) := by exact_mod_cast c_factorial_identity n
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((2*n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*n)
  have h64 : (64 : ℝ)^n ≠ 0 := by positivity
  unfold hCoeff
  rw [inv_pow, ← h]
  field_simp [hn,h2,h64]

lemma stirling_factorial (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n *
      (Real.sqrt (2*(n : ℝ))*((n : ℝ)/Real.exp 1)^n) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Stirling.stirlingSeq
  exact (div_mul_cancel₀ _ (by positivity)).symm

private lemma stirling_cancel (u q w d e A B C : ℝ)
    (hu : u ≠ 0) (hq : q ≠ 0) (hw : w ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hB : B ≠ 0) (hC : C ≠ 0) (hq2 : q^2=2) :
    (u^2/2)*(A*(2*u*(d*e*w^4)) /
      ((B*(q*u*(d*w^2)))*(C*(u*w))^2*e)) =
      q/2*A/(B*C^2) := by
  calc
    _ = (1/q)*A/(B*C^2) := by field_simp [hu,hq,hw,hd,he,hB,hC]
    _ = _ := by
      have h : 1/q = q/2 := by
        apply (div_eq_iff hq).2
        nlinarith [hq2]
      rw [h]

/-- Exact cancellation of all powers and radicals in the Stirling ratio. -/
lemma hCoeff_stirling_ratio (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ)*hCoeff n = Real.sqrt 2/2 * Stirling.stirlingSeq (4*n) /
      (Stirling.stirlingSeq (2*n)*Stirling.stirlingSeq n^2) := by
  let u := Real.sqrt (2*(n : ℝ))
  let t := (n : ℝ)/Real.exp 1
  let w := t^n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : 0 < u := by dsimp [u]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hq : 0 < Real.sqrt 2 := by positivity
  have hu2 : u^2 = 2*(n : ℝ) := Real.sq_sqrt (by positivity)
  have hq2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt (2*((2*n : ℕ) : ℝ)) = Real.sqrt 2*u := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs4 : Real.sqrt (2*((4*n : ℕ) : ℝ)) = 2*u := by
    push_cast
    rw [show 2*(4*(n : ℝ)) = 4*(2*(n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [u]
  have hpow (m : ℕ) : (((m*n : ℕ) : ℝ)/Real.exp 1)^(m*n) =
      (((m : ℝ)^m)^n)*w^m := by
    push_cast
    rw [show (m : ℝ)*(n : ℝ)/Real.exp 1 = (m : ℝ)*t by dsimp [t]; ring,
      mul_pow, pow_mul (m : ℝ) m n, Nat.mul_comm m n, pow_mul t n m]
  have hp2 : (((2*n : ℕ) : ℝ)/Real.exp 1)^(2*n) = (4 : ℝ)^n*w^2 := by
    have h := hpow 2
    norm_num at h
    simpa using h
  have hp4 : (((4*n : ℕ) : ℝ)/Real.exp 1)^(4*n) = (4 : ℝ)^n*64^n*w^4 := by
    calc
      _ = (256 : ℝ)^n*w^4 := by
        have h := hpow 4
        norm_num at h
        simpa using h
      _ = _ := by rw [← mul_pow (4 : ℝ) 64 n]; norm_num
  have hB : Stirling.stirlingSeq (2*n) ≠ 0 := by
    have h := Stirling.sqrt_pi_le_stirlingSeq (show 2*n ≠ 0 by omega)
    exact ne_of_gt (lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) h)
  have hC : Stirling.stirlingSeq n ≠ 0 := by
    have h := Stirling.sqrt_pi_le_stirlingSeq hn
    exact ne_of_gt (lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) h)
  rw [hCoeff_factorial_ratio, stirling_factorial (4*n) (by omega),
    stirling_factorial (2*n) (by omega), stirling_factorial n hn, hs2, hs4, hp2, hp4]
  change (n : ℝ)*(Stirling.stirlingSeq (4*n)*(2*u*((4:ℝ)^n*64^n*w^4)) /
    ((Stirling.stirlingSeq (2*n)*(Real.sqrt 2*u*(4^n*w^2)))*
      (Stirling.stirlingSeq n*(u*w))^2*64^n)) = _
  have h := stirling_cancel u (Real.sqrt 2) w (4^n) (64^n)
    (Stirling.stirlingSeq (4*n)) (Stirling.stirlingSeq (2*n)) (Stirling.stirlingSeq n)
    hu.ne' hq.ne' hw.ne' (by positivity) (by positivity) hB hC hq2
  rw [hu2] at h
  rw [show 2*(n : ℝ)/2 = (n : ℝ) by ring] at h
  exact h

lemma stirling_mul_index (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => Stirling.stirlingSeq (m*n)) atTop (𝓝 (Real.sqrt Real.pi)) := by
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    refine eventually_atTop.2 ⟨b, ?_⟩
    intro n hn
    calc
      b ≤ n := hn
      _ = 1*n := by simp
      _ ≤ m*n := Nat.mul_le_mul_right n (show 1 ≤ m by omega)
  exact Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht

lemma hCoeff_weighted_limit :
    Tendsto (fun n : ℕ => (n : ℝ)*hCoeff n) atTop (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 := stirling_mul_index 2 (by decide)
  have h4 := stirling_mul_index 4 (by decide)
  have hd : Real.sqrt Real.pi*(Real.sqrt Real.pi)^2 ≠ 0 := by positivity
  have hlim := (h4.const_mul (Real.sqrt 2/2)).div (h2.mul (hs.pow 2)) hd
  have hval : (Real.sqrt 2/2*Real.sqrt Real.pi)/
      (Real.sqrt Real.pi*(Real.sqrt Real.pi)^2) = Real.sqrt 2/(2*Real.pi) := by
    rw [Real.sq_sqrt Real.pi_pos.le]
    have h : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [h,Real.pi_ne_zero]
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (hCoeff_stirling_ratio n (by omega)).symm

lemma hCoeff_limit_zero : Tendsto hCoeff atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have h := hCoeff_weighted_limit.mul hInv
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (n : ℝ)*hCoeff n*(n : ℝ)⁻¹ = hCoeff n
  field_simp [hn']

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)

open Filter Set Finset
open scoped Topology BigOperators
noncomputable section

lemma difference_partial_sum (b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (b (k+1)-b k)) = b n-b 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma eventually_left_interval :
    ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Ioo (1/2 : ℝ) 1 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Iio (1 : ℝ) :=
    self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Ioi (1/2 : ℝ) :=
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
      (Ioi_mem_nhds (by norm_num))
  filter_upwards [h1,h2] with x hx hy
  exact ⟨hy,hx⟩

/-- The Abel mean of a convergent coefficient sequence has the same limit.
Both summability hypotheses concern only interior points. -/
lemma abel_mean {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b atTop (𝓝 l))
    (hs : ∀ {x : ℝ}, |x| < 1 → Summable (fun n : ℕ => b n*x^n))
    (ht : ∀ {x : ℝ}, |x| < 1 → Summable (fun n : ℕ => b (n+1)*x^n)) :
    Tendsto (fun x : ℝ => (1-x)*(∑' n : ℕ, b n*x^n))
      (𝓝[<] (1 : ℝ)) (𝓝 l) := by
  have hd : Tendsto (fun n : ℕ => ∑ k ∈ range n, (b (k+1)-b k))
      atTop (𝓝 (l-b 0)) := by
    apply (hb.sub tendsto_const_nhds).congr'
    exact Eventually.of_forall (fun n => (difference_partial_sum b n).symm)
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hd
  have hxlim : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hxlim.mul ha).const_add (b 0)
  have hc : b 0+1*(l-b 0) = l := by ring
  rw [hc] at hlim
  apply hlim.congr'
  filter_upwards [eventually_left_interval] with x hx
  have hx' : |x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
  have hsum : (∑' n : ℕ, (b (n+1)-b n)*x^n) =
      (∑' n : ℕ, b (n+1)*x^n) - (∑' n : ℕ, b n*x^n) := by
    calc
      _ = ∑' n : ℕ, (b (n+1)*x^n-b n*x^n) := by
        apply tsum_congr
        intro n
        ring
      _ = _ := (ht hx').tsum_sub (hs hx')
  have hshift := tsum_shift_mul b x (hs hx')
  change b 0+x*(∑' n : ℕ, (b (n+1)-b n)*x^n) =
    (1-x)*(∑' n : ℕ, b n*x^n)
  rw [hsum]
  linear_combination -hshift

lemma H_abel_limit : Tendsto (fun x : ℝ => (1-x)*H x)
    (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  unfold H
  apply abel_mean hCoeff_limit_zero (fun hx => H_summable hx)
  intro x hx
  have ht := weighted_series_summable (fun _ => 1) 1
    (fun _ => by norm_num) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  simpa using ht

lemma Hprime_abel_limit : Tendsto (fun x : ℝ => (1-x)*Hprime x)
    (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  have hb : Tendsto (fun n : ℕ => ((n : ℝ)+1)*hCoeff (n+1)) atTop
      (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
    simpa [Function.comp_def, Nat.cast_add] using
      hCoeff_weighted_limit.comp (tendsto_add_atTop_nat 1)
  unfold Hprime
  apply abel_mean hb (fun hx => Hprime_summable hx)
  intro x hx
  have ht := weighted_series_summable (fun n => (n : ℝ)+2) 2
    (fun _ => by positivity) (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hx
  apply ht.congr
  intro n
  push_cast; ring

lemma complementary_limit : Tendsto complementaryInvariant
    (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 2/(2*Real.pi))) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds
  have hy : Tendsto (fun x : ℝ => 1-x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hone.sub hx
  have h0 : Tendsto (fun x : ℝ => H (1-x)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := (H_continuousAt (x := 0) (by norm_num)).tendsto.comp hy
    simpa [Function.comp_def,H_zero] using h
  have h1 : Tendsto (fun x : ℝ => Hprime (1-x)) (𝓝[<] (1 : ℝ))
      (𝓝 (3/16 : ℝ)) := by
    have h := (Hprime_continuousAt (x := 0) (by norm_num)).tendsto.comp hy
    simpa [Function.comp_def,Hprime_zero] using h
  have hl := hx.mul ((h1.mul H_abel_limit).add (h0.mul Hprime_abel_limit))
  have hl' : (1 : ℝ)*(3/16*0+1*(Real.sqrt 2/(2*Real.pi))) =
      Real.sqrt 2/(2*Real.pi) := by ring
  rw [hl'] at hl
  apply hl.congr'
  exact Eventually.of_forall (fun x => by dsimp [complementaryInvariant]; ring)

lemma h1_midpoint_normalization : H (1/2)*Hprime (1/2) = Real.sqrt 2/Real.pi := by
  have hc : Tendsto complementaryInvariant (𝓝[<] (1 : ℝ))
      (𝓝 (complementaryInvariant (1/2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_left_interval] with x hx
    exact (complementary_constant (by norm_num : (0 : ℝ) < 1/2) hx.1.le hx.2).symm
  have he := tendsto_nhds_unique hc complementary_limit
  calc
    _ = 2*complementaryInvariant (1/2) := by
      unfold complementaryInvariant
      rw [show (1 : ℝ)-1/2 = 1/2 by norm_num]
      ring
    _ = 2*(Real.sqrt 2/(2*Real.pi)) := by rw [he]
    _ = _ := by field_simp [Real.pi_ne_zero]

end
end A181553.H1
end
section
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)
open Finset Polynomial
noncomputable section

/-- Signed coefficient of the k-th homogeneous Legendre polynomial. -/
def bCoeff (k r s : ℕ) : ℝ :=
  (-1 : ℝ)^(r+s-k) * (k.choose r : ℝ) * (k.choose s : ℝ) * ((r+s).choose k : ℝ)

/-- The nonnegative coefficient used for the absolute convergence majorant. -/
def bMajor (k r s : ℕ) : ℝ :=
  (k.choose r : ℝ) * (k.choose s : ℝ) * ((r+s).choose k : ℝ)

lemma bCoeff_abs (k r s : ℕ) : |bCoeff k r s| = bMajor k r s := by
  unfold bCoeff bMajor
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

lemma bCoeff_vanish (k r s : ℕ) (h : k < r ∨ k < s ∨ r+s < k) :
    bCoeff k r s = 0 := by
  rcases h with h | h | h
  · simp [bCoeff,Nat.choose_eq_zero_of_lt h]
  · simp [bCoeff,Nat.choose_eq_zero_of_lt h]
  · simp [bCoeff,Nat.choose_eq_zero_of_lt h]

lemma h1_brafman_coeff (r s : ℕ) :
    ∑ k ∈ range (r+s+1), hCoeff k*bCoeff k r s = hCoeff r*hCoeff s := by
  have he (k : ℕ) : Finite.c (1/2 : ℝ) k = hCoeff k := by
    unfold Finite.c Finite.weight hCoeff c
    rw [show (1/2:ℝ)^6=64⁻¹ by norm_num]
    simp only [Nat.centralBinom, show 2*(2*k)=4*k by ring]
  have hb (k : ℕ) : Finite.row ℝ r s k = bCoeff k r s := by
    rw [← Finite.bcoeff, coeff_brafmanTerm]
    rfl
  have h := Finite.phi_eq (R:=ℝ) (h:=1/2) (by norm_num)
    (fun n hn ↦ mul_right_injective₀ (by exact_mod_cast hn : (n:ℝ) ≠ 0)) r s (r+s) le_rfl
  simpa only [Finite.phi,he,hb] using h

/-- A binomial term is bounded by the full positive binomial expansion.
The choice of 8 makes the later two-variable majorant contractive. -/
lemma choose_eight_bound (m k : ℕ) : (m.choose k : ℝ)*8^k ≤ 9^m := by
  by_cases hk : k ≤ m
  · have hh : (8 : ℝ)^k * 1^(m-k) * (m.choose k : ℝ) ≤
        ∑ i ∈ range (m+1), (8 : ℝ)^i * 1^(m-i) * (m.choose i : ℝ) :=
      Finset.single_le_sum
        (s := range (m+1))
        (f := fun i : ℕ => (8 : ℝ)^i * 1^(m-i) * (m.choose i : ℝ))
        (fun i _ => by positivity)
        (show k ∈ range (m+1) from mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [← add_pow] at hh
    norm_num [one_pow] at hh
    simpa [mul_comm] using hh
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),Nat.cast_zero,zero_mul]
    positivity

lemma binom_power_sum (k : ℕ) (x : ℝ) :
    ∑ r ∈ range (k+1), (k.choose r : ℝ)*x^r = (1+x)^k := by
  rw [add_comm (1 : ℝ) x,add_pow]
  apply sum_congr rfl
  intro r _
  simp [one_pow,mul_comm]

/-- Uniform row majorant; no polynomial expansion or analytic differentiation
is needed beyond the checked explicit coefficient formula. -/
lemma brafman_row_bound (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1/100) (hy' : y ≤ 51/100) :
    (∑ r ∈ range (k+1), ∑ s ∈ range (k+1), bMajor k r s*x^r*y^s) ≤
      (4/5 : ℝ)^k := by
  have h8 : 0 < (8 : ℝ)^k := by positivity
  apply le_of_mul_le_mul_left _ h8
  calc
    (8 : ℝ)^k*(∑ r ∈ range (k+1), ∑ s ∈ range (k+1), bMajor k r s*x^r*y^s)
        = ∑ r ∈ range (k+1), ∑ s ∈ range (k+1),
          (8 : ℝ)^k*(bMajor k r s*x^r*y^s) := by simp only [mul_sum]
    _ ≤ ∑ r ∈ range (k+1), ∑ s ∈ range (k+1),
          ((k.choose r : ℝ)*(9*x)^r)*((k.choose s : ℝ)*(9*y)^s) := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro s _
      have hp : 0 ≤ (k.choose r : ℝ)*(k.choose s : ℝ)*x^r*y^s := by positivity
      calc
        _ = ((k.choose r : ℝ)*(k.choose s : ℝ)*x^r*y^s)*
            (((r+s).choose k : ℝ)*8^k) := by unfold bMajor; ring
        _ ≤ ((k.choose r : ℝ)*(k.choose s : ℝ)*x^r*y^s)*9^(r+s) :=
          mul_le_mul_of_nonneg_left (choose_eight_bound (r+s) k) hp
        _ = _ := by rw [pow_add,mul_pow,mul_pow]; ring
    _ = (1+9*x)^k*(1+9*y)^k := by
      simp_rw [← mul_sum,binom_power_sum]
      rw [← sum_mul,binom_power_sum]
    _ = ((1+9*x)*(1+9*y))^k := by rw [mul_pow]
    _ ≤ (8*(4/5) : ℝ)^k := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        (1+9*x)*(1+9*y) ≤ (1+9*(1/100 : ℝ))*(1+9*(51/100 : ℝ)) := by
          apply mul_le_mul <;> linarith
        _ ≤ _ := by norm_num
    _ = _ := by rw [mul_pow]

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)
open Finset
noncomputable section

def bTerm (w : ℕ → ℕ → ℝ) (k : ℕ) (rs : ℕ × ℕ) : ℝ :=
  hCoeff k * bCoeff k rs.1 rs.2 * w rs.1 rs.2

def bRow (w : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ range (k+1), ∑ s ∈ range (k+1), bTerm w k (r,s)

lemma bTerm_row_zero (w : ℕ → ℕ → ℝ) (k : ℕ) (rs : ℕ × ℕ)
    (hrs : rs ∉ (range (k+1)).product (range (k+1))) :
    bTerm w k rs = 0 := by
  rcases rs with ⟨r,s⟩
  have hnot : ¬ (r < k+1 ∧ s < k+1) := by
    intro hmem
    exact hrs (Finset.mem_product.mpr
      ⟨mem_range.mpr hmem.1,mem_range.mpr hmem.2⟩)
  have h : k < r ∨ k < s ∨ r+s < k := by omega
  simp [bTerm,bCoeff_vanish k r s h]

lemma bTerm_col_zero (w : ℕ → ℕ → ℝ) (rs : ℕ × ℕ) (k : ℕ)
    (hk : k ∉ range (rs.1+rs.2+1)) : bTerm w k rs = 0 := by
  simp only [mem_range] at hk
  have h : k < rs.1 ∨ k < rs.2 ∨ rs.1+rs.2 < k := by omega
  simp [bTerm,bCoeff_vanish k rs.1 rs.2 h]

lemma bRow_hasSum (w : ℕ → ℕ → ℝ) (k : ℕ) :
    HasSum (bTerm w k) (bRow w k) := by
  have hs : HasSum (bTerm w k)
      (∑ rs ∈ (range (k+1)).product (range (k+1)), bTerm w k rs) :=
    hasSum_sum_of_ne_finset_zero (bTerm_row_zero w k)
  have he : (∑ rs ∈ (range (k+1)).product (range (k+1)), bTerm w k rs) = bRow w k :=
    Finset.sum_product (range (k+1)) (range (k+1)) (bTerm w k)
  rw [he] at hs
  exact hs

lemma bCol_hasSum (w : ℕ → ℕ → ℝ) (rs : ℕ × ℕ) :
    HasSum (fun k : ℕ => bTerm w k rs) (hCoeff rs.1*hCoeff rs.2*w rs.1 rs.2) := by
  have hs : HasSum (fun k : ℕ => bTerm w k rs)
      (∑ k ∈ range (rs.1+rs.2+1), bTerm w k rs) :=
    hasSum_sum_of_ne_finset_zero (bTerm_col_zero w rs)
  have hv : (∑ k ∈ range (rs.1+rs.2+1), bTerm w k rs) =
      hCoeff rs.1*hCoeff rs.2*w rs.1 rs.2 := by
    simp only [bTerm,← Finset.sum_mul,h1_brafman_coeff]
  rw [hv] at hs
  exact hs

lemma bTerm_norm_bound (w : ℕ → ℕ → ℝ) {x y : ℝ}
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hw : ∀ r s, |w r s| ≤ x^r*y^s)
    (k r s : ℕ) : ‖bTerm w k (r,s)‖ ≤ bMajor k r s*x^r*y^s := by
  have hb : 0 ≤ bMajor k r s := by unfold bMajor; positivity
  simp only [bTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hCoeff_nonneg k),bCoeff_abs]
  calc
    _ ≤ 1*bMajor k r s*|w r s| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCoeff_le_one k) hb) (abs_nonneg _)
    _ ≤ 1*bMajor k r s*(x^r*y^s) :=
      mul_le_mul_of_nonneg_left (hw r s) (mul_nonneg zero_le_one hb)
    _ = _ := by ring

lemma bRow_norm_hasSum (w : ℕ → ℕ → ℝ) (k : ℕ) :
    HasSum (fun rs : ℕ × ℕ => ‖bTerm w k rs‖)
      (∑ r ∈ range (k+1), ∑ s ∈ range (k+1), ‖bTerm w k (r,s)‖) := by
  have hs : HasSum (fun rs : ℕ × ℕ => ‖bTerm w k rs‖)
      (∑ rs ∈ (range (k+1)).product (range (k+1)), ‖bTerm w k rs‖) :=
    hasSum_sum_of_ne_finset_zero
      (fun rs hrs => by rw [bTerm_row_zero w k rs hrs,norm_zero])
  have he : (∑ rs ∈ (range (k+1)).product (range (k+1)), ‖bTerm w k rs‖) =
      ∑ r ∈ range (k+1), ∑ s ∈ range (k+1), ‖bTerm w k (r,s)‖ :=
    Finset.sum_product (range (k+1)) (range (k+1)) (fun rs : ℕ × ℕ => ‖bTerm w k rs‖)
  rw [he] at hs
  exact hs

lemma bTerm_norm_summable (w : ℕ → ℕ → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1/100) (hy' : y ≤ 51/100)
    (hw : ∀ r s, |w r s| ≤ x^r*y^s) :
    Summable (fun p : ℕ × (ℕ × ℕ) => ‖bTerm w p.1 p.2‖) := by
  apply (summable_prod_of_nonneg (f := fun p : ℕ × (ℕ × ℕ) => ‖bTerm w p.1 p.2‖)
    (fun p => norm_nonneg _)).mpr
  refine ⟨fun k => (bRow_norm_hasSum w k).summable, ?_⟩
  have hg : Summable (fun k : ℕ => (4/5 : ℝ)^k) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  apply hg.of_norm_bounded
  intro k
  rw [(bRow_norm_hasSum w k).tsum_eq,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun s _ => norm_nonneg _)))]
  calc
    _ ≤ ∑ r ∈ range (k+1), ∑ s ∈ range (k+1), bMajor k r s*x^r*y^s := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro s _
      exact bTerm_norm_bound w hx hy hw k r s
    _ ≤ _ := brafman_row_bound k hx hy hx' hy'

/-- Regroup any geometrically dominated scalar coordinate of the monomials.
Both row and column sums are justified by absolute summability. -/
theorem brafman_fubini (w : ℕ → ℕ → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1/100) (hy' : y ≤ 51/100)
    (hw : ∀ r s, |w r s| ≤ x^r*y^s) :
    HasSum (bRow w) (∑' rs : ℕ × ℕ, hCoeff rs.1*hCoeff rs.2*w rs.1 rs.2) := by
  have hs : Summable (fun p : ℕ × (ℕ × ℕ) => bTerm w p.1 p.2) :=
    (bTerm_norm_summable w hx hy hx' hy' hw).of_norm
  have hr : (fun k : ℕ => ∑' rs : ℕ × ℕ, bTerm w k rs) = bRow w := by
    funext k
    exact (bRow_hasSum w k).tsum_eq
  have hc : (fun rs : ℕ × ℕ => ∑' k : ℕ, bTerm w k rs) =
      (fun rs : ℕ × ℕ => hCoeff rs.1*hCoeff rs.2*w rs.1 rs.2) := by
    funext rs
    exact (bCol_hasSum w rs).tsum_eq
  have hrows : Summable (fun k : ℕ => ∑' rs : ℕ × ℕ, bTerm w k rs) := hs.prod
  have heq : (∑' k : ℕ, ∑' rs : ℕ × ℕ, bTerm w k rs) =
      (∑' rs : ℕ × ℕ, ∑' k : ℕ, bTerm w k rs) := hs.tsum_comm.symm
  rw [hr,hc] at heq
  rw [hr] at hrows
  rw [← heq]
  exact hrows.hasSum

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)
open Finset Polynomial
open scoped QuadraticAlgebra
noncomputable section

abbrev RealDual := H3.Dual ℝ

def evalRealBiv (u v : RealDual) : ℝ[X][X] →+* RealDual :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℝ RealDual) u) v

lemma poly_expansion_of_support {R : Type*} [CommRing R] (P : R[X]) (k : ℕ)
    (h : ∀ n, k < n → P.coeff n = 0) :
    P = ∑ n ∈ range (k+1), C (P.coeff n)*X^n := by
  have hd : P.natDegree ≤ k := (natDegree_le_iff_coeff_eq_zero).mpr h
  exact as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hd)

lemma brafman_poly_expansion (k : ℕ) :
    brafmanTerm (R := ℝ) k =
      ∑ s ∈ range (k+1), C (∑ r ∈ range (k+1), C (bCoeff k r s)*X^r)*X^s := by
  let P := brafmanTerm (R := ℝ) k
  have hc (r s : ℕ) : (P.coeff s).coeff r = bCoeff k r s :=
    coeff_brafmanTerm k r s
  have ho : ∀ s, k < s → P.coeff s = 0 := by
    intro s hs
    ext r
    rw [hc, bCoeff_vanish k r s (Or.inr (Or.inl hs)), coeff_zero]
  have hi (s : ℕ) : P.coeff s = ∑ r ∈ range (k+1), C (bCoeff k r s)*X^r := by
    have h := poly_expansion_of_support (P.coeff s) k (fun r hr => by
      rw [hc,bCoeff_vanish k r s (Or.inl hr)])
    simpa only [hc] using h
  calc
    P = ∑ s ∈ range (k+1), C (P.coeff s)*X^s := poly_expansion_of_support P k ho
    _ = _ := by simp only [hi]

lemma brafman_eval_expansion (k : ℕ) (u v : RealDual) :
    trinomLeg k (u+v-2*u*v) (u*(1-u)*v*(1-v)) =
      ∑ r ∈ range (k+1), ∑ s ∈ range (k+1),
        algebraMap ℝ RealDual (bCoeff k r s)*(u^r*v^s) := by
  have h := congrArg (evalRealBiv u v) (brafman_poly_expansion k)
  have hleft : evalRealBiv u v (brafmanTerm (R := ℝ) k) =
      trinomLeg k (u+v-2*u*v) (u*(1-u)*v*(1-v)) := by
    rw [brafmanTerm,map_trinomLeg]
    simp [evalRealBiv]
  rw [hleft] at h
  let f : ℝ[X] →+* RealDual := Polynomial.eval₂RingHom (algebraMap ℝ RealDual) u
  have hC (P : ℝ[X]) : evalRealBiv u v (C P) = f P := by simp [evalRealBiv,f]
  have hX : evalRealBiv u v X = v := by simp [evalRealBiv]
  have hfC (t : ℝ) : f (C t) = algebraMap ℝ RealDual t := by simp [f]
  have hfX : f X = u := by simp [f]
  rw [h]
  simp only [map_sum,map_mul,map_pow,hC,hX,hfC,hfX,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

lemma bRow_dual_re (k : ℕ) (u v : RealDual) :
    bRow (fun r s => (u^r*v^s).re) k =
      (algebraMap ℝ RealDual (hCoeff k)*
        trinomLeg k (u+v-2*u*v) (u*(1-u)*v*(1-v))).re := by
  rw [brafman_eval_expansion]
  simp only [mul_sum,H3.dual_re_sum,bRow,bTerm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  simp [QuadraticAlgebra.re_mul,mul_assoc]

lemma bRow_dual_im (k : ℕ) (u v : RealDual) :
    bRow (fun r s => (u^r*v^s).im) k =
      (algebraMap ℝ RealDual (hCoeff k)*
        trinomLeg k (u+v-2*u*v) (u*(1-u)*v*(1-v))).im := by
  rw [brafman_eval_expansion]
  simp only [mul_sum,H3.dual_im_sum,bRow,bTerm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  simp [QuadraticAlgebra.im_mul,mul_assoc]

/-- An elementary coefficient mass, not a new normed-ring instance. -/
def dualMass (z : RealDual) : ℝ := |z.re|+|z.im|

lemma dualMass_nonneg (z : RealDual) : 0 ≤ dualMass z := by
  unfold dualMass
  positivity

lemma dualMass_mul_le (z w : RealDual) : dualMass (z*w) ≤ dualMass z*dualMass w := by
  unfold dualMass
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero]
  calc
    _ ≤ |z.re*w.re|+(|z.re*w.im|+|z.im*w.re|) := by
      exact add_le_add le_rfl (abs_add_le _ _)
    _ ≤ _ := by
      simp only [abs_mul]
      nlinarith only [mul_nonneg (abs_nonneg z.im) (abs_nonneg w.im)]

lemma dualMass_pow_le (z : RealDual) (n : ℕ) : dualMass (z^n) ≤ dualMass z^n := by
  induction n with
  | zero => simp [dualMass]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (dualMass_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (dualMass_nonneg z))

lemma dual_monomial_bound (u v : RealDual) {x y : ℝ}
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (hu : dualMass u ≤ x) (hv : dualMass v ≤ y) (r s : ℕ) :
    |(u^r*v^s).re| ≤ x^r*y^s ∧ |(u^r*v^s).im| ≤ x^r*y^s := by
  have hmass := dualMass_mul_le (u^r) (v^s)
  have h1 := (dualMass_pow_le u r).trans (pow_le_pow_left₀ (dualMass_nonneg u) hu r)
  have h2 := (dualMass_pow_le v s).trans (pow_le_pow_left₀ (dualMass_nonneg v) hv s)
  have h := hmass.trans (mul_le_mul h1 h2 (dualMass_nonneg _) (pow_nonneg hx _))
  unfold dualMass at h
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

def dualScale : ℝ := 1/1000000

def specialU : RealDual := ⟨alpha,dualScale⟩
def specialV : RealDual := ⟨1/2,2401*dualScale⟩

lemma special_dual_mass : dualMass specialU ≤ 1/100 ∧ dualMass specialV ≤ 51/100 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hpos := Real.sqrt_nonneg (6 : ℝ)
  have hlo : (2449/1000 : ℝ) < Real.sqrt 6 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 6 + 2449/1000 by positivity)]
  have hhi : Real.sqrt 6 < (49/20 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 6 + 49/20 by positivity)]
  have ha : 0 ≤ alpha := by unfold alpha; linarith
  have hb : alpha ≤ 1/1000 := by unfold alpha; linarith
  constructor
  · change |alpha|+|dualScale| ≤ _
    rw [abs_of_nonneg ha]
    norm_num [dualScale]
    linarith
  · change |(1/2 : ℝ)|+|2401*dualScale| ≤ _
    norm_num [dualScale]

end
end A181553.H1
namespace A181553.H1
open OMA.S_oeis_a181553 (a c)
open Finset
open scoped QuadraticAlgebra
noncomputable section

def specialD : ℝ := 1/196
def specialL : RealDual := ⟨1,1960*Real.sqrt 6*dualScale⟩
def baseTerm (k : ℕ) : ℝ := hCoeff k * specialD^k * trinomLeg k (98 : ℝ) 1

-- Scale the already audited H3 coordinate calculation by an arbitrary t.
lemma scaled_coordinates (s d t : ℝ) (hs : s^2 = 6) (hd : 196*d = 1) :
    let a := (98-40*s)*d
    let b := 98*d
    let u : RealDual := ⟨a,t⟩
    let v : RealDual := ⟨b,2401*t⟩
    let l : RealDual := ⟨1,1960*s*t⟩
    u+v-2*u*v = l*algebraMap ℝ RealDual b ∧
    u*(1-u)*v*(1-v) = l^2*algebraMap ℝ RealDual (d^2) := by
  dsimp only
  let a := (98-40*s)*d
  let b := 98*d
  change (⟨a,t⟩ : RealDual)+⟨b,2401*t⟩-2*⟨a,t⟩*⟨b,2401*t⟩ =
      ⟨1,1960*s*t⟩*algebraMap ℝ RealDual b ∧
    (⟨a,t⟩ : RealDual)*(1-⟨a,t⟩)*⟨b,2401*t⟩*(1-⟨b,2401*t⟩) =
      (⟨1,1960*s*t⟩ : RealDual)^2*algebraMap ℝ RealDual (d^2)
  have hb : 2*b = 1 := by dsimp [b]; linear_combination hd
  have ha : 1-2*a = 80*s*d := by dsimp [a]; linear_combination -hd
  have hpa : a*(1-a) = 4*d^2 := by
    have h : 1-a = (98+40*s)*d := by dsimp [a]; linear_combination -hd
    rw [h]
    dsimp [a]
    linear_combination -1600*d^2*hs
  have hpb : 4*(b*(1-b)) = 1 := by
    linear_combination -(2*b-1)*hb
  constructor
  · apply QuadraticAlgebra.ext
    · simp
      linear_combination -a*hb
    · simp
      have h : 2401*(80*s*d) = 1960*s*b := by dsimp [b]; ring
      linear_combination -t*hb + 2401*t*ha + t*h
  · apply QuadraticAlgebra.ext
    · simp [pow_two]
      linear_combination (b*(1-b))*hpa + d^2*hpb
    · simp [pow_two]
      linear_combination -2401*t*a*(1-a)*hb + t*b*(1-b)*ha +
        20*s*d*t*hpb - 20*s*d*t*hd

lemma special_scaled_coordinates :
    specialU+specialV-2*specialU*specialV = specialL*algebraMap ℝ RealDual (98*specialD) ∧
    specialU*(1-specialU)*specialV*(1-specialV) = specialL^2*algebraMap ℝ RealDual (specialD^2) := by
  have h := scaled_coordinates (Real.sqrt 6) specialD dualScale
    (Real.sq_sqrt (by norm_num)) (by norm_num [specialD])
  have ha : (98-40*Real.sqrt 6)*specialD = alpha := by unfold specialD alpha; ring
  have hb : 98*specialD = 1/2 := by norm_num [specialD]
  dsimp only at h
  simpa only [specialU,specialV,specialL,ha,hb] using h

lemma special_dual_term (k : ℕ) :
    algebraMap ℝ RealDual (hCoeff k)*
      trinomLeg k (specialU+specialV-2*specialU*specialV)
        (specialU*(1-specialU)*specialV*(1-specialV)) =
      (⟨baseTerm k,1960*Real.sqrt 6*dualScale*(k : ℝ)*baseTerm k⟩ : RealDual) := by
  rw [special_scaled_coordinates.1,special_scaled_coordinates.2,trinomLeg_scale]
  have hscale : trinomLeg k (98*specialD) (specialD^2) =
      specialD^k*trinomLeg k (98 : ℝ) 1 := by
    simpa [mul_comm specialD (98 : ℝ)] using trinomLeg_scale k specialD (98 : ℝ) 1
  rw [← map_trinomLeg (algebraMap ℝ RealDual),hscale]
  change (⟨hCoeff k,0⟩ : RealDual)*(specialL^k*⟨specialD^k*trinomLeg k (98 : ℝ) 1,0⟩) = _
  unfold specialL
  rw [H3.dual_pow]
  apply QuadraticAlgebra.ext <;> simp [baseTerm] <;> ring

lemma alpha_bounds : 0 ≤ alpha ∧ alpha < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hpos := Real.sqrt_nonneg (6 : ℝ)
  have hhi : Real.sqrt 6 < (49/20 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 6 + 49/20 by positivity)]
  unfold alpha
  constructor <;> linarith

def fSeq (x : ℝ) (n : ℕ) : ℝ := hCoeff n*x^n
def gSeq (x : ℝ) (n : ℕ) : ℝ := (n : ℝ)*hCoeff n*x^(n-1)

lemma gSeq_summable {x : ℝ} (hx : |x| < 1) : Summable (gSeq x) := by
  apply (summable_nat_add_iff (f := gSeq x) 1).mp
  simpa [gSeq,Nat.cast_add] using Hprime_summable hx

lemma gSeq_tsum {x : ℝ} (hx : |x| < 1) : (∑' n, gSeq x n) = Hprime x := by
  rw [(gSeq_summable hx).tsum_eq_zero_add]
  simp [gSeq,Hprime,Nat.cast_add]

lemma fSeq_norm_summable {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n => ‖fSeq x n‖) := by
  have hs : Summable (fSeq x) := H_summable (by rwa [abs_of_nonneg hx0])
  have h (n : ℕ) : ‖fSeq x n‖ = fSeq x n :=
    Real.norm_of_nonneg (mul_nonneg (hCoeff_nonneg n) (pow_nonneg hx0 n))
  simpa only [h] using hs

lemma gSeq_norm_summable {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n => ‖gSeq x n‖) := by
  have hs : Summable (gSeq x) := gSeq_summable (by rwa [abs_of_nonneg hx0])
  have h (n : ℕ) : ‖gSeq x n‖ = gSeq x n :=
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hCoeff_nonneg n)) (pow_nonneg hx0 _))
  simpa only [h] using hs

lemma special_monomial_re (r s : ℕ) :
    hCoeff r*hCoeff s*(specialU^r*specialV^s).re = fSeq alpha r*fSeq (1/2) s := by
  unfold specialU specialV
  rw [H3.dual_pow,H3.dual_pow]
  simp [fSeq]; ring

lemma special_monomial_im (r s : ℕ) :
    hCoeff r*hCoeff s*(specialU^r*specialV^s).im =
      dualScale*(gSeq alpha r*fSeq (1/2) s) +
        (2401*dualScale)*(fSeq alpha r*gSeq (1/2) s) := by
  unfold specialU specialV
  rw [H3.dual_pow,H3.dual_pow]
  simp [fSeq,gSeq]; ring

lemma special_column_re :
    (∑' rs : ℕ × ℕ, hCoeff rs.1*hCoeff rs.2*(specialU^rs.1*specialV^rs.2).re) = H alpha*H (1/2) := by
  simp_rw [special_monomial_re]
  exact (tsum_mul_tsum_of_summable_norm
    (fSeq_norm_summable alpha_bounds.1 alpha_bounds.2)
    (fSeq_norm_summable (x := 1/2) (by norm_num) (by norm_num))).symm

lemma special_column_im :
    (∑' rs : ℕ × ℕ, hCoeff rs.1*hCoeff rs.2*(specialU^rs.1*specialV^rs.2).im) =
      dualScale*(Hprime alpha*H (1/2)+2401*H alpha*Hprime (1/2)) := by
  have ha := fSeq_norm_summable alpha_bounds.1 alpha_bounds.2
  have hda := gSeq_norm_summable alpha_bounds.1 alpha_bounds.2
  have hb := fSeq_norm_summable (x := 1/2) (by norm_num) (by norm_num)
  have hdb := gSeq_norm_summable (x := 1/2) (by norm_num) (by norm_num)
  have hs1 := summable_mul_of_summable_norm hda hb
  have hs2 := summable_mul_of_summable_norm ha hdb
  have he1 := (tsum_mul_tsum_of_summable_norm hda hb).symm
  have he2 := (tsum_mul_tsum_of_summable_norm ha hdb).symm
  have hax : |alpha| < 1 := by
    rw [abs_of_nonneg alpha_bounds.1]
    exact alpha_bounds.2
  have hbx : |(1/2 : ℝ)| < 1 := by norm_num
  simp_rw [special_monomial_im]
  rw [(hs1.mul_left dualScale).tsum_add (hs2.mul_left (2401*dualScale)),
    tsum_mul_left,tsum_mul_left,he1,he2,gSeq_tsum hax,gSeq_tsum hbx]
  change dualScale*(Hprime alpha*H (1/2))+(2401*dualScale)*(H alpha*Hprime (1/2)) = _
  ring

lemma special_row_re_hasSum : HasSum baseTerm (H alpha*H (1/2)) := by
  have h := brafman_fubini (fun r s => (specialU^r*specialV^s).re)
    (x := 1/100) (y := 51/100) (by norm_num) (by norm_num) le_rfl le_rfl
    (fun r s => (dual_monomial_bound specialU specialV (by norm_num) (by norm_num)
      special_dual_mass.1 special_dual_mass.2 r s).1)
  rw [special_column_re] at h
  have he : bRow (fun r s => (specialU^r*specialV^s).re) = baseTerm := by
    funext k
    rw [bRow_dual_re,special_dual_term]
  rwa [he] at h

lemma special_row_im_hasSum :
    HasSum (fun k : ℕ => 1960*Real.sqrt 6*dualScale*(k : ℝ)*baseTerm k)
      (dualScale*(Hprime alpha*H (1/2)+2401*H alpha*Hprime (1/2))) := by
  have h := brafman_fubini (fun r s => (specialU^r*specialV^s).im)
    (x := 1/100) (y := 51/100) (by norm_num) (by norm_num) le_rfl le_rfl
    (fun r s => (dual_monomial_bound specialU specialV (by norm_num) (by norm_num)
      special_dual_mass.1 special_dual_mass.2 r s).2)
  rw [special_column_im] at h
  have he : bRow (fun r s => (specialU^r*specialV^s).im) =
      (fun k : ℕ => 1960*Real.sqrt 6*dualScale*(k : ℝ)*baseTerm k) := by
    funext k
    rw [bRow_dual_im,special_dual_term]
  rwa [he] at h

lemma term_eq_baseTerm (k : ℕ) : term k = (40*(k : ℝ)+3)*baseTerm k := by
  have ha : trinomLeg k (98 : ℝ) 1 = (a k : ℝ) := trinomLeg_98_one k
  unfold term baseTerm hCoeff specialD
  rw [ha]
  have hp : (112 : ℝ)^(2*k) = (64*196 : ℝ)^k := by rw [pow_mul]; norm_num
  have hi : ((112 : ℝ)^(2*k))⁻¹ = ((64 : ℝ)⁻¹)^k*(1/196 : ℝ)^k := by
    rw [hp,← inv_pow,← mul_pow]
    norm_num
  rw [div_eq_mul_inv,hi]
  ring

lemma h1_weighted_brafman : HasSum term
    ((147*Real.sqrt 6*H alpha*H (1/2)+Hprime alpha*H (1/2)+
      2401*H alpha*Hprime (1/2))/(49*Real.sqrt 6)) := by
  have hd : dualScale ≠ 0 := by norm_num [dualScale]
  have hs : Real.sqrt 6 ≠ 0 := by positivity
  have h := ((special_row_re_hasSum.mul_left (147*Real.sqrt 6)).add
      (special_row_im_hasSum.mul_left dualScale⁻¹)).mul_right ((49*Real.sqrt 6)⁻¹)
  have he : (fun k : ℕ =>
      (147*Real.sqrt 6*baseTerm k + dualScale⁻¹*(1960*Real.sqrt 6*dualScale*(k : ℝ)*baseTerm k))*
        (49*Real.sqrt 6)⁻¹) = term := by
    funext k
    rw [term_eq_baseTerm]
    field_simp [hd,hs]; ring
  change HasSum (fun k : ℕ =>
      (147*Real.sqrt 6*baseTerm k + dualScale⁻¹*(1960*Real.sqrt 6*dualScale*(k : ℝ)*baseTerm k))*
        (49*Real.sqrt 6)⁻¹) _ at h
  rw [he] at h
  convert h using 1; field_simp [hd,hs]; ring


end
end A181553.H1
end
section
namespace A181553.H1
noncomputable section
open A181553.Finite (den arg top num lin logD lead rate)
open Set

def flux (t : ℝ) := t*(1-t)*Hprime t
def Q (x : ℝ) := 6+36*x
def N (z : Bool) (x : ℝ) := Real.sqrt (-den z x)
def g (z : Bool) (x : ℝ) := H (arg z x)
def dg (z : Bool) (x : ℝ) := Hprime (arg z x)*Finite.slope z x
def T (z : Bool) (x : ℝ) :=
  rate z * den z x * flux (arg z x) - lead x * logD z x * g z x
def Y (z : Bool) (x : ℝ) := g z x / N z x
def Y₁ (z : Bool) (x : ℝ) := (dg z x - logD z x * g z x) / N z x
def V (z : Bool) (x : ℝ) := T z x / N z x

variable {x : ℝ} {z : Bool}

lemma fluxD (h : |x| < 1) : HasDerivAt flux (3/16*H x) x := by
  have u := hasDerivAt_id' x
  have t := (u.mul ((hasDerivAt_const x (1:ℝ)).sub u)).mul (Hprime_hasDerivAt h)
  change HasDerivAt flux _ x at t
  convert t using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination -1/16 * H_ode h

lemma denD (z : Bool) (x : ℝ) : HasDerivAt (den z) (2*lin z x) x := by
  have u := hasDerivAt_id' x
  cases z
  · have t := ((hasDerivAt_const x (1:ℝ)).add (u.const_mul 6)).add ((u.pow 2).const_mul 6)
    convert! t using 1; norm_num [lin,den,Pi.add_apply]; ring
  · have t := ((hasDerivAt_const x (1:ℝ)).add (u.const_mul 18)).add ((u.pow 2).const_mul 54)
    convert! t using 1; norm_num [lin,den,Pi.add_apply]; ring

lemma argD (hd : den z x ≠ 0) : HasDerivAt (arg z) (Finite.slope z x) x := by
  have u := hasDerivAt_id' x
  have b := (hasDerivAt_const x (2:ℝ)).add (u.const_mul 9)
  have d := (denD z x).pow 2
  have h : (arg z : ℝ → ℝ) = fun y ↦ top z y / (den z y)^2 := by
    funext; simp [arg, Ring.inverse_eq_inv,div_eq_mul_inv]
  rw [h]
  cases z
  · have t := (((u.pow 3).const_mul 4).mul b).div d (pow_ne_zero 2 hd)
    convert! t using 1
    simp only [Finite.slope,Ring.inverse_eq_inv,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
   
    field_simp [hd]
    norm_num [num,den,lin,top]; ring
  · have t := ((u.const_mul 4).mul (b.pow 3)).div d (pow_ne_zero 2 hd)
    convert! t using 1
    simp only [Finite.slope,Ring.inverse_eq_inv,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
   
    field_simp [hd]
    norm_num [num,den,lin,top]; ring

lemma leadEq (hd : den z x ≠ 0) :
    lead x * Finite.slope z x = rate z * den z x * (arg z x * (1-arg z x)) := by
  simp only [arg,Finite.slope,Ring.inverse_eq_inv]
  field_simp [hd]
  cases z <;> norm_num [top,den,rate,lead,num] <;> ring

lemma coeffD (hd : den z x ≠ 0) :
    HasDerivAt (fun y ↦ lead y * logD z y)
      (Q x + lead x * logD z x ^ 2 + 3/16 * rate z * den z x * Finite.slope z x) x := by
  have u := hasDerivAt_id' x
  have h := u.mul (((hasDerivAt_const x (1:ℝ)).add (u.const_mul 4)).mul
    ((hasDerivAt_const x (2:ℝ)).add (u.const_mul 9)))
  have l : HasDerivAt (lin z) (if z then 54 else 6) x := by
    cases z
    · convert! (hasDerivAt_const x (3:ℝ)).add (u.const_mul 6) using 1; norm_num
    · convert! (hasDerivAt_const x (9:ℝ)).add (u.const_mul 54) using 1; norm_num
  have t := (h.mul l).div (denD z x) hd
  have he : (fun y : ℝ ↦ lead y * logD z y) = fun y ↦ lead y * lin z y / den z y := by
    funext; simp [logD,Ring.inverse_eq_inv,div_eq_mul_inv,mul_assoc]
  rw [he]
  convert! t using 1
  simp only [Pi.mul_apply,Pi.add_apply,logD,Finite.slope,Ring.inverse_eq_inv]
  field_simp [hd]
  cases z <;> norm_num [lead,lin,num,rate,den,Q] <;> ring
end
end A181553.H1
end
section
namespace A181553.H1
noncomputable section
open A181553.Finite (den arg top num lin logD lead rate)
open Set
variable {x : ℝ} {z : Bool}

lemma scaledD {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a x) (hd : den z x < 0) :
    HasDerivAt (fun y ↦ f y / N z y) ((a-logD z x*f x)/N z x) x := by
  have hs : N z x ^ 2 = -den z x := Real.sq_sqrt (by linarith)
  have hn : 0 < N z x := Real.sqrt_pos.mpr (by linarith)
  have ht : HasDerivAt (N z) (logD z x * N z x) x := by
    have t := (denD z x).neg.sqrt (by change -den z x ≠ 0; linarith)
    change HasDerivAt (N z) (-(2*lin z x)/(2*N z x)) x at t
    convert t using 1
    rw [logD,Ring.inverse_eq_inv]
    field_simp [hd.ne,hn.ne']
    linear_combination lin z x*hs
  convert! h.div ht hn.ne' using 1
  field_simp [hn.ne']

lemma Dg (hd : den z x ≠ 0) :
    lead x * dg z x = rate z * den z x * flux (arg z x) := by
  unfold dg flux
  linear_combination Hprime (arg z x)*leadEq hd

lemma scaleEq (hd : den z x ≠ 0) : V z x = lead x*Y₁ z x := by
  rw [V,T,← Dg hd,Y₁]; ring

/-- The two pullbacks have the same first-order system, regular in flux form
even at the cusp where the leading factor vanishes. -/
lemma system (hd : den z x < 0) (hb : |arg z x| < 1) :
    HasDerivAt (Y z) (Y₁ z x) x ∧ HasDerivAt (V z) (-Q x*Y z x) x := by
  have h := argD hd.ne
  have gh : HasDerivAt (g z) (dg z x) x := (H_hasDerivAt hb).comp x h
  refine ⟨scaledD gh hd,?_⟩
  have d : HasDerivAt (den z) (2*den z x*logD z x) x := by
    rw [mul_assoc,Finite.clearLog (isUnit_iff_ne_zero.mpr hd.ne)]
    exact denD z x
  have fh := (fluxD hb).comp x h
  have t := ((d.const_mul (rate z:ℝ)).mul fh).sub ((coeffD hd.ne).mul gh)
  have td : HasDerivAt (T z) (logD z x*T z x - Q x*g z x) x := by
    convert! t using 1
    simp only [Function.comp_apply,T,g]
    linear_combination logD z x * Dg hd.ne
  convert! scaledD td hd using 1
  unfold Y; ring

def left : ℝ := 1 - Real.sqrt 6/2
def right : ℝ := -2/9

lemma endpoints : -9/40 < left ∧ left < right := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hp := Real.sqrt_nonneg (6:ℝ)
  unfold left right
  constructor <;> by_contra! h' <;> nlinarith

lemma leadPos (hx : x ∈ Ico left right) : 0 < lead x := by
  have hu := hx.2
  unfold right at hu
  have h1 : 0 < 1+4*x := by linarith [hx.1,endpoints.1]
  exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg h1 (by linarith))

lemma domain (z : Bool) (hx : x ∈ Icc left right) :
    den z x < 0 ∧ 0 ≤ arg z x ∧ arg z x < 1 := by
  have hu := hx.2
  unfold right at hu
  have hl := endpoints.1.trans_le hx.1
  have hx0 : x < 0 := by linarith
  have hs : x^2 ≤ (9/40:ℝ)^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x+9/40) (by linarith : 0 ≤ 9/40-x)]
  have hd : den z x < 0 := by cases z <;> simp [den] <;> linarith
  have ha : 2+9*x ≤ 0 := by linarith
  have ht : 0 ≤ top z x := by
    cases z <;> simp only [top,Bool.false_eq_true,↓reduceIte]
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx0.le)) ha
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha)
  have hc : top z x < den z x ^ 2 := by
    have h1 : 0 < 1+4*x := by linarith
    rw [← sub_pos]
    cases z
    · rw [show den false x^2-top false x=(1+4*x)^3 by simp [den,top]; ring]; exact pow_pos h1 _
    · rw [show den true x^2-top true x=1+4*x by simp [den,top]; ring]; exact h1
  rw [arg,Ring.inverse_eq_inv,inv_pow,← div_eq_mul_inv]
  exact ⟨hd,div_nonneg ht (sq_nonneg _),(div_lt_one (sq_pos_of_ne_zero hd.ne)).mpr hc⟩
end
end A181553.H1
end
section
namespace A181553.H1
noncomputable section
open A181553.Finite (den arg top logD lead)
open Set

lemma onPath (z : Bool) {x : ℝ} (hx : x ∈ Icc left right) :
    HasDerivAt (Y z) (Y₁ z x) x ∧ HasDerivAt (V z) (-Q x*Y z x) x := by
  obtain ⟨hd,hl,hu⟩ := domain z hx
  exact system hd (by rwa [abs_of_nonneg hl])

lemma pathPos (z : Bool) {x : ℝ} (hx : x ∈ Icc left right) : 0 < Y z x := by
  obtain ⟨hd,hl,hu⟩ := domain z hx
  exact div_pos (lt_of_lt_of_le zero_lt_one (H_ge_one hl hu)) (Real.sqrt_pos.mpr (neg_pos.mpr hd))

def det (x : ℝ) := V true x * Y false x - V false x * Y true x

lemma detZero {x : ℝ} (hx : x ∈ Ico left right) :
    Y₁ true x * Y false x - Y₁ false x * Y true x = 0 := by
  have hc : ContinuousOn det (Icc left right) := by
    intro y hy
    obtain ⟨a,b⟩ := onPath true hy
    obtain ⟨c,d⟩ := onPath false hy
    exact ((b.mul c).sub (d.mul a)).continuousAt.continuousWithinAt
  have hd : ∀ y ∈ Ioo left right, HasDerivAt det 0 y := by
    intro y hy
    have h : y ∈ Icc left right := ⟨hy.1.le,hy.2.le⟩
    obtain ⟨a,b⟩ := onPath true h
    obtain ⟨c,d⟩ := onPath false h
    convert! (b.mul c).sub (d.mul a) using 1
    rw [scaleEq (domain true h).1.ne,scaleEq (domain false h).1.ne]
    ring
  have h : x ∈ Icc left right := ⟨hx.1,hx.2.le⟩
  have hr : right ∈ Icc left right := ⟨endpoints.2.le,le_rfl⟩
  have hw := (interval_const_of_zero hc hd h).trans (interval_const_of_zero hc hd hr).symm
  have hz : lead right = 0 := by norm_num [lead,right]
  rw [det,det,scaleEq (domain true h).1.ne,scaleEq (domain false h).1.ne,
    scaleEq (domain true hr).1.ne,scaleEq (domain false hr).1.ne,hz] at hw
  apply mul_left_cancel₀ (leadPos hx).ne'
  linear_combination hw

/-- The real branch is fixed at the second cusp. -/
lemma branch : 3 * Y true left = Y false left ∧ 3 * Y₁ true left = Y₁ false left := by
  have h : left ∈ Ico left right := ⟨le_rfl,endpoints.2⟩
  have hl : left ∈ Icc left right := ⟨le_rfl,endpoints.2.le⟩
  have hr : right ∈ Icc left right := ⟨endpoints.2.le,le_rfl⟩
  have hc : ContinuousOn (fun x ↦ Y true x / Y false x) (Icc left right) :=
    fun x hx ↦ ((onPath true hx).1.div (onPath false hx).1
      (pathPos false hx).ne').continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo left right, HasDerivAt (fun x ↦ Y true x / Y false x) 0 x := by
    intro x hx
    have ht : x ∈ Icc left right := ⟨hx.1.le,hx.2.le⟩
    convert! (onPath true ht).1.div (onPath false ht).1 (pathPos false ht).ne' using 1
    rw [mul_comm (Y true x),detZero (show x ∈ Ico left right from ⟨hx.1.le,hx.2⟩),zero_div]
  have he := interval_const_of_zero hc hd hr
  have hn : N true right = 3 * N false right := by
    unfold N
    rw [show -den true right = 3^2*(-den false right) by norm_num [right,den],
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3^2), Real.sqrt_sq (by norm_num)]
  have hh (z) : g z right = 1 := by
    have hv : arg z right=0 := by cases z <;> norm_num [arg,top,right]
    rw [g,hv,H_zero]
  have he' : 3*Y true right = Y false right := by
    rw [Y,Y,hh,hh,hn]; ring
  have ha : 3*Y true left = Y false left := by
    have q := (div_eq_div_iff (pathPos false hr).ne' (pathPos false hl).ne').mp he
    apply mul_left_cancel₀ (pathPos false hr).ne'
    linear_combination -3*q + Y false left*he'
  refine ⟨ha,?_⟩
  apply mul_right_cancel₀ (pathPos false hl).ne'
  linear_combination 3*detZero h + Y₁ false left*ha

theorem h1_cubic_special_values :
    H alpha = Real.sqrt 7/3*H (1/2) ∧
    Hprime alpha = Real.sqrt 7/3*(1029*Hprime (1/2) - 147*Real.sqrt 6*H (1/2)) := by
  have pt : Finite.Special left (1/2) (Real.sqrt 6) alpha :=
    Finite.special (Real.sq_sqrt (by norm_num)) (by norm_num) (by unfold left; ring)
      (by unfold alpha; ring) (by norm_num)
  have hn : N true left = Real.sqrt 7*N false left := by
    rw [N,N,pt.ratio,← mul_neg,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7)]
  have hv : N false left ≠ 0 := (Real.sqrt_pos.mpr
    (neg_pos.mpr (domain false ⟨le_rfl,endpoints.2.le⟩).1)).ne'
  have hz := pt.unit.ne_zero
  obtain ⟨a,b⟩ := branch
  simp only [Y,Y₁,g,dg,pt.sz,pt.sv,hn,pt.chain] at a b
  field_simp [hv] at a b
  have he : H alpha = Real.sqrt 7/3*H (1/2) := by linear_combination a/3
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ hz
  linear_combination b/3 + logD true left*he - Real.sqrt 7*H (1/2)/3*pt.diff
end
end A181553.H1
end
section
namespace OMA.S_oeis_a181553
open A181553.H1

theorem H1 :
    HasSum (fun k : ℕ => (40 * k + 3 : ℝ) * a k * c k / 112 ^ (2 * k))
        (70 * Real.sqrt 21 / (9 * Real.pi)) :=
  h1_of_analytic_inputs h1_weighted_brafman h1_cubic_special_values.1
    h1_cubic_special_values.2 h1_midpoint_normalization

end OMA.S_oeis_a181553
end

theorem oma_root_solution : type_of% @OMA.S_oeis_a181553.main :=
  ⟨OMA.S_oeis_a181553.H1, OMA.S_oeis_a181553.H2,
   OMA.S_oeis_a181553.H3, OMA.S_oeis_a181553.H4⟩

-- Step oeis-a181553.R1.H3, read off from the root theorem above.
theorem OMA.solution : OMA.R_oeis_a181553_R1.H3 := by
  unfold OMA.R_oeis_a181553_R1.H3
  exact oma_root_solution.2.2.1
