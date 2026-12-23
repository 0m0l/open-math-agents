import OMAReductions.R_mo_234062_R2_H3_R1

/-! # mo-234062 profile-bound leaf -/

open Finset Real

/-! Read-only copy of wDG's verified interval evaluator WDG234IA (.oma/scratch/wDG/r10/lean/IA.lean l.9–298). -/
namespace WDG234IA

structure Iv where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

def Iv.mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.mul (I J : Iv) : Iv :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩
def Iv.inv (I : Iv) : Option Iv :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨I.hi⁻¹, I.lo⁻¹⟩ else none

/-- lower / upper square-root bounds at binary precision `k`: `(⌊√⌊q·4^k⌋⌋)/2^k ≤ √q ≤ (⌊√⌈q·4^k⌉⌋ + 1)/2^k` -/
def sqrtLo (k : ℕ) (q : ℚ) : ℚ := (Nat.sqrt (⌊q * 4 ^ k⌋.toNat) : ℚ) / 2 ^ k
def sqrtHi (k : ℕ) (q : ℚ) : ℚ := ((Nat.sqrt (⌈q * 4 ^ k⌉.toNat) : ℚ) + 1) / 2 ^ k
def Iv.sqrt (k : ℕ) (I : Iv) : Option Iv :=
  if 0 ≤ I.lo then some ⟨sqrtLo k I.lo, sqrtHi k I.hi⟩ else none

inductive E where
  | var : ℕ → E
  | const : ℚ → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | div : E → E → E
  | sqrt : E → E
  | pow : E → ℕ → E

noncomputable def E.eval (env : ℕ → ℝ) : E → ℝ
  | .var i => env i
  | .const q => (q : ℝ)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => a.eval env / b.eval env
  | .sqrt a => Real.sqrt (a.eval env)
  | .pow a n => a.eval env ^ n

def Iv.npow (I : Iv) : ℕ → Iv
  | 0 => ⟨1, 1⟩
  | n + 1 => (I.npow n).mul I

/-- interval evaluation; `k` = binary precision of square roots -/
def E.ieval (k : ℕ) (box : ℕ → Iv) : E → Option Iv
  | .var i => some (box i)
  | .const q => some ⟨q, q⟩
  | .add a b => do let A ← a.ieval k box; let B ← b.ieval k box; pure (A.add B)
  | .sub a b => do let A ← a.ieval k box; let B ← b.ieval k box; pure (A.add B.neg)
  | .mul a b => do let A ← a.ieval k box; let B ← b.ieval k box; pure (A.mul B)
  | .div a b => do let A ← a.ieval k box; let B ← b.ieval k box; let Bi ← B.inv; pure (A.mul Bi)
  | .sqrt a => do let A ← a.ieval k box; A.sqrt k
  | .pow a n => do let A ← a.ieval k box; pure (A.npow n)

/-! ### soundness of the interval operations -/

lemma mem_add {x y : ℝ} {I J : Iv} (hx : Iv.mem x I) (hy : Iv.mem y J) : Iv.mem (x + y) (I.add J) := by
  simp only [Iv.mem, Iv.add, Rat.cast_add] at *
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_neg {x : ℝ} {I : Iv} (hx : Iv.mem x I) : Iv.mem (-x) I.neg := by
  simp only [Iv.mem, Iv.neg, Rat.cast_neg] at *
  constructor <;> linarith [hx.1, hx.2]

lemma mul_lo_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 ha
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2.trans h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 hb
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2.trans h1)

lemma le_mul_hi {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 hb
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 ha
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma mem_mul {x y : ℝ} {I J : Iv} (hx : Iv.mem x I) (hy : Iv.mem y J) : Iv.mem (x * y) (I.mul J) := by
  simp only [Iv.mem, Iv.mul] at *
  push_cast
  exact ⟨mul_lo_le hx.1 hx.2 hy.1 hy.2, le_mul_hi hx.1 hx.2 hy.1 hy.2⟩

lemma mem_inv {x : ℝ} {I J : Iv} (hx : Iv.mem x I) (h : I.inv = some J) : Iv.mem x⁻¹ J := by
  unfold Iv.inv at h
  split_ifs at h with hc
  cases h
  simp only [Iv.mem] at *
  push_cast
  rcases hc with hc | hc
  · have hlo : (0:ℝ) < (I.lo : ℝ) := by exact_mod_cast hc
    exact ⟨inv_anti₀ (by linarith) hx.2, inv_anti₀ hlo hx.1⟩
  · have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast hc
    have hxneg : x < 0 := hx.2.trans_lt hhi
    have h1 : (-x)⁻¹ ≤ (-(I.hi : ℝ))⁻¹ :=
      inv_anti₀ (neg_pos.mpr hhi) (neg_le_neg hx.2)
    have h2 : (-(I.lo : ℝ))⁻¹ ≤ (-x)⁻¹ :=
      inv_anti₀ (neg_pos.mpr hxneg) (neg_le_neg hx.1)
    simp only [inv_neg, neg_le_neg_iff] at h1 h2
    exact ⟨h1, h2⟩

lemma sqrtLo_sq {k : ℕ} {q : ℚ} (hq : 0 ≤ q) : 0 ≤ sqrtLo k q ∧ sqrtLo k q ^ 2 ≤ q := by
  unfold sqrtLo
  have hf : (0:ℤ) ≤ ⌊q * 4 ^ k⌋ := Int.floor_nonneg.2 (by positivity)
  have hs := Nat.sqrt_le' (⌊q * 4 ^ k⌋.toNat)
  have hs' : ((Nat.sqrt (⌊q * 4 ^ k⌋.toNat) : ℚ)) ^ 2 ≤ q * 4 ^ k := by
    have h1 : ((Nat.sqrt (⌊q * 4 ^ k⌋.toNat) ^ 2 : ℕ) : ℤ) ≤ ⌊q * 4 ^ k⌋ := by
      have := Int.toNat_of_nonneg hf
      calc ((Nat.sqrt (⌊q * 4 ^ k⌋.toNat) ^ 2 : ℕ) : ℤ) ≤ ((⌊q * 4 ^ k⌋.toNat : ℕ) : ℤ) := by exact_mod_cast hs
        _ = ⌊q * 4 ^ k⌋ := this
    have h2' : ((⌊q * 4 ^ k⌋ : ℤ) : ℚ) ≤ q * 4 ^ k := Int.floor_le _
    have h3 : (((Nat.sqrt (⌊q * 4 ^ k⌋.toNat) ^ 2 : ℕ) : ℤ) : ℚ) ≤ ((⌊q * 4 ^ k⌋ : ℤ) : ℚ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : ((2:ℚ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  exact hs'

lemma sqrtHi_sq {k : ℕ} {q : ℚ} (hq : 0 ≤ q) : 0 ≤ sqrtHi k q ∧ q ≤ sqrtHi k q ^ 2 := by
  unfold sqrtHi
  have hc : (0:ℤ) ≤ ⌈q * 4 ^ k⌉ := Int.ceil_nonneg (by positivity)
  have hs := Nat.lt_succ_sqrt' (⌈q * 4 ^ k⌉.toNat)
  have hs' : q * 4 ^ k ≤ ((Nat.sqrt (⌈q * 4 ^ k⌉.toNat) : ℚ) + 1) ^ 2 := by
    have h1 : ⌈q * 4 ^ k⌉ ≤ (((Nat.sqrt (⌈q * 4 ^ k⌉.toNat)).succ ^ 2 : ℕ) : ℤ) := by
      have := Int.toNat_of_nonneg hc
      rw [← this]
      exact_mod_cast hs.le
    have h2' : q * 4 ^ k ≤ ((⌈q * 4 ^ k⌉ : ℤ) : ℚ) := Int.le_ceil _
    have h3 : ((⌈q * 4 ^ k⌉ : ℤ) : ℚ) ≤ ((((Nat.sqrt (⌈q * 4 ^ k⌉.toNat)).succ ^ 2 : ℕ) : ℤ) : ℚ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  refine ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : ((2:ℚ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  exact hs'

lemma mem_sqrt {x : ℝ} {I J : Iv} {k : ℕ} (hx : Iv.mem x I) (h : I.sqrt k = some J) :
    Iv.mem (Real.sqrt x) J := by
  unfold Iv.sqrt at h
  split_ifs at h with hc
  cases h
  simp only [Iv.mem] at *
  have hlo : (0:ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hc
  have hx0 : 0 ≤ x := le_trans hlo hx.1
  have hhq : (0:ℚ) ≤ I.hi := by
    have : (0:ℝ) ≤ (I.hi : ℝ) := le_trans hx0 hx.2
    exact_mod_cast this
  obtain ⟨l0, l2⟩ := sqrtLo_sq (k := k) hc
  obtain ⟨h0, h2⟩ := sqrtHi_sq (k := k) hhq
  have l0' : (0:ℝ) ≤ (sqrtLo k I.lo : ℝ) := by exact_mod_cast l0
  have l2' : (sqrtLo k I.lo : ℝ) ^ 2 ≤ (I.lo : ℝ) := by exact_mod_cast l2
  have h0' : (0:ℝ) ≤ (sqrtHi k I.hi : ℝ) := by exact_mod_cast h0
  have h2' : (I.hi : ℝ) ≤ (sqrtHi k I.hi : ℝ) ^ 2 := by exact_mod_cast h2
  constructor
  · rw [Real.le_sqrt l0' hx0]; linarith [hx.1]
  · rw [Real.sqrt_le_left h0']; linarith [hx.2]

lemma mem_npow {x : ℝ} {I : Iv} (hx : Iv.mem x I) : ∀ n : ℕ, Iv.mem (x ^ n) (I.npow n)
  | 0 => by simp [Iv.mem, Iv.npow]
  | n + 1 => by
      rw [pow_succ]
      exact mem_mul (mem_npow hx n) hx

/-- SOUNDNESS of the interval evaluator -/
theorem ieval_sound (k : ℕ) (box : ℕ → Iv) (env : ℕ → ℝ) (hbox : ∀ i, Iv.mem (env i) (box i)) :
    ∀ (e : E) (J : Iv), e.ieval k box = some J → Iv.mem (e.eval env) J := by
  intro e
  induction e with
  | var i =>
    intro J h
    simp only [E.ieval, Option.some.injEq] at h
    subst h
    exact hbox i
  | const q =>
    intro J h
    simp only [E.ieval, Option.some.injEq] at h
    subst h
    simp [Iv.mem, E.eval]
  | add a b iha ihb =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      cases hb : b.ieval k box with
      | none => simp [E.ieval, ha, hb] at h
      | some B =>
        simp [E.ieval, ha, hb] at h
        subst h
        exact mem_add (iha A ha) (ihb B hb)
  | sub a b iha ihb =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      cases hb : b.ieval k box with
      | none => simp [E.ieval, ha, hb] at h
      | some B =>
        simp [E.ieval, ha, hb] at h
        subst h
        show Iv.mem (a.eval env - b.eval env) _
        rw [sub_eq_add_neg]
        exact mem_add (iha A ha) (mem_neg (ihb B hb))
  | mul a b iha ihb =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      cases hb : b.ieval k box with
      | none => simp [E.ieval, ha, hb] at h
      | some B =>
        simp [E.ieval, ha, hb] at h
        subst h
        exact mem_mul (iha A ha) (ihb B hb)
  | div a b iha ihb =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      cases hb : b.ieval k box with
      | none => simp [E.ieval, ha, hb] at h
      | some B =>
        cases hi : B.inv with
        | none => simp [E.ieval, ha, hb, hi] at h
        | some Bi =>
          simp [E.ieval, ha, hb, hi] at h
          subst h
          show Iv.mem (a.eval env / b.eval env) _
          rw [div_eq_mul_inv]
          exact mem_mul (iha A ha) (mem_inv (ihb B hb) hi)
  | sqrt a iha =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      simp [E.ieval, ha] at h
      exact mem_sqrt (iha A ha) h
  | pow a n iha =>
    intro J h
    cases ha : a.ieval k box with
    | none => simp [E.ieval, ha] at h
    | some A =>
      simp [E.ieval, ha] at h
      subst h
      exact mem_npow (iha A ha) n

/-- decidable box check: `|e| ≤ M` on the box -/
def boxOK (k : ℕ) (e : E) (box : ℕ → Iv) (M : ℚ) : Bool :=
  match e.ieval k box with
  | some J => decide (-M ≤ J.lo) && decide (J.hi ≤ M)
  | none => false

theorem boxOK_sound {k : ℕ} {e : E} {box : ℕ → Iv} {M : ℚ} (h : boxOK k e box M = true)
    (env : ℕ → ℝ) (hbox : ∀ i, Iv.mem (env i) (box i)) : |e.eval env| ≤ M := by
  unfold boxOK at h
  cases hJ : e.ieval k box with
  | none => simp [hJ] at h
  | some J =>
    simp only [hJ, Bool.and_eq_true, decide_eq_true_eq] at h
    have hm := ieval_sound k box env hbox e J hJ
    obtain ⟨h1, h2⟩ := h
    unfold Iv.mem at hm
    have h1' : ((-M : ℚ) : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast h1
    have h2' : (J.hi : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    push_cast at h1'
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]

end WDG234IA

namespace WDB234L3

/-- NCH weight `C(m,x)·C(m,n-x)`. -/
noncomputable def wt (m n x : ℕ) : ℝ := (m.choose x : ℝ) * (m.choose (n - x) : ℝ)

/-- Unnormalised moment `Σ_{x ≤ n} x^r w_x e^{θx}`. -/
noncomputable def Mom (m n r : ℕ) (θ : ℝ) : ℝ :=
  ∑ x ∈ range (n + 1), (x : ℝ) ^ r * wt m n x * Real.exp (θ * x)

lemma wt_nonneg (m n x : ℕ) : 0 ≤ wt m n x := by unfold wt; positivity

lemma wt_pos {m n x : ℕ} (hn : n ≤ m) (hx : x ≤ n) : 0 < wt m n x := by
  unfold wt
  have h1 : 0 < m.choose x := Nat.choose_pos (by omega)
  have h2 : 0 < m.choose (n - x) := Nat.choose_pos (by omega)
  positivity

lemma hasDerivAt_Mom (m n r : ℕ) (θ : ℝ) : HasDerivAt (Mom m n r) (Mom m n (r + 1) θ) θ := by
  have h : ∀ x ∈ range (n + 1), HasDerivAt (fun t : ℝ => (x : ℝ) ^ r * wt m n x * Real.exp (t * x))
      ((x : ℝ) ^ (r + 1) * wt m n x * Real.exp (θ * x)) θ := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t * (x : ℝ)) (1 * (x : ℝ)) θ := (hasDerivAt_id θ).mul_const _
    have h2 := (h1.exp).const_mul ((x : ℝ) ^ r * wt m n x)
    exact h2.congr_deriv (by ring)
  exact HasDerivAt.fun_sum h

lemma Mom0_pos {m n : ℕ} (hn : n ≤ m) (θ : ℝ) : 0 < Mom m n 0 θ := by
  unfold Mom
  apply Finset.sum_pos
  · intro x hx
    rw [Finset.mem_range] at hx
    have := wt_pos hn (show x ≤ n by omega)
    positivity
  · exact ⟨0, by simp⟩

/-- Mean, variance and third central moment of NCH(m,m,n;e^θ). -/
noncomputable def mean (m n : ℕ) (θ : ℝ) : ℝ := Mom m n 1 θ / Mom m n 0 θ
noncomputable def var (m n : ℕ) (θ : ℝ) : ℝ := Mom m n 2 θ / Mom m n 0 θ - mean m n θ * mean m n θ
noncomputable def k3 (m n : ℕ) (θ : ℝ) : ℝ :=
  Mom m n 3 θ / Mom m n 0 θ - 3 * mean m n θ * (Mom m n 2 θ / Mom m n 0 θ) + 2 * mean m n θ ^ 3

lemma Mom1_eq {m n : ℕ} (hn : n ≤ m) (θ : ℝ) : Mom m n 1 θ = mean m n θ * Mom m n 0 θ := by
  have hz := (Mom0_pos hn θ).ne'
  unfold mean; field_simp

lemma Mom2_eq {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    Mom m n 2 θ = (var m n θ + mean m n θ ^ 2) * Mom m n 0 θ := by
  have hz := (Mom0_pos hn θ).ne'
  unfold var; field_simp; ring

lemma Mom3_eq {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    Mom m n 3 θ = (k3 m n θ + 3 * mean m n θ * var m n θ + mean m n θ ^ 3) * Mom m n 0 θ := by
  have hz := (Mom0_pos hn θ).ne'
  unfold k3 var; field_simp; ring

lemma hasDerivAt_mean {m n : ℕ} (hn : n ≤ m) (θ : ℝ) : HasDerivAt (mean m n) (var m n θ) θ := by
  have h0 : HasDerivAt (Mom m n 0) (Mom m n 1 θ) θ := hasDerivAt_Mom m n 0 θ
  have h1 : HasDerivAt (Mom m n 1) (Mom m n 2 θ) θ := hasDerivAt_Mom m n 1 θ
  have hz := (Mom0_pos hn θ).ne'
  have h := h1.div h0 hz
  refine h.congr_deriv ?_
  unfold var mean
  field_simp

lemma hasDerivAt_var {m n : ℕ} (hn : n ≤ m) (θ : ℝ) : HasDerivAt (var m n) (k3 m n θ) θ := by
  have h0 : HasDerivAt (Mom m n 0) (Mom m n 1 θ) θ := hasDerivAt_Mom m n 0 θ
  have h2 : HasDerivAt (Mom m n 2) (Mom m n 3 θ) θ := hasDerivAt_Mom m n 2 θ
  have hz := (Mom0_pos hn θ).ne'
  have hm := hasDerivAt_mean hn θ
  have h := (h2.div h0 hz).sub (hm.mul hm)
  refine h.congr_deriv ?_
  unfold k3 var mean
  field_simp
  ring

/-! ### Stein identities -/

lemma choose_succ_mul (m k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) = ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) := by
  have h := Nat.choose_succ_right_eq m k
  have h' : ((m.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((m.choose k * (m - k) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linarith [h']

/-- Termwise Stein identity, real form: `(x+1)(m-n+x+1) w_{x+1} = (m-x)(n-x) w_x` for `x+1 ≤ n ≤ m`. -/
lemma stein_term {m n x : ℕ} (hn : n ≤ m) (hx : x + 1 ≤ n) :
    ((x : ℝ) + 1) * ((m : ℝ) - n + (x + 1)) * wt m n (x + 1) = ((m : ℝ) - x) * ((n : ℝ) - x) * wt m n x := by
  have h1 := choose_succ_mul m x
  have h2 := choose_succ_mul m (n - (x + 1))
  rw [show n - (x + 1) + 1 = n - x by omega] at h2
  have e1 : ((m - (n - (x + 1)) : ℕ) : ℝ) = (m : ℝ) - n + (x + 1) := by
    rw [Nat.cast_sub (show n - (x + 1) ≤ m by omega), Nat.cast_sub (show x + 1 ≤ n by omega)]; push_cast; ring
  have e2 : ((m - x : ℕ) : ℝ) = (m : ℝ) - x := Nat.cast_sub (by omega)
  have e3 : ((n - x : ℕ) : ℝ) = (n : ℝ) - x := Nat.cast_sub (by omega)
  rw [e1] at h2
  rw [e2] at h1
  rw [e3] at h2
  push_cast at h1
  unfold wt
  calc ((x : ℝ) + 1) * ((m : ℝ) - n + (x + 1)) * ((m.choose (x + 1) : ℝ) * (m.choose (n - (x + 1)) : ℝ))
      = (((x : ℝ) + 1) * (m.choose (x + 1) : ℝ)) * (((m : ℝ) - n + (x + 1)) * (m.choose (n - (x + 1)) : ℝ)) := by ring
    _ = (((m : ℝ) - x) * (m.choose x : ℝ)) * (((n : ℝ) - x) * (m.choose (n - x) : ℝ)) := by rw [h1, ← h2]
    _ = _ := by ring

/-- Stein identity with a test function `g`. -/
lemma stein_gen {m n : ℕ} (hn : n ≤ m) (g : ℕ → ℝ) (θ : ℝ) :
    ∑ x ∈ range (n + 1), (x : ℝ) * ((m : ℝ) - n + x) * g x * wt m n x * Real.exp (θ * x) =
      Real.exp θ * ∑ x ∈ range (n + 1), ((m : ℝ) - x) * ((n : ℝ) - x) * g (x + 1) * wt m n x * Real.exp (θ * x) := by
  have hL : ∑ x ∈ range (n + 1), (x : ℝ) * ((m : ℝ) - n + x) * g x * wt m n x * Real.exp (θ * x) =
      ∑ x ∈ range n, ((x : ℝ) + 1) * ((m : ℝ) - n + ((x : ℝ) + 1)) * g (x + 1) * wt m n (x + 1) *
        Real.exp (θ * ((x : ℝ) + 1)) := by
    rw [Finset.sum_range_succ']
    simp
  have hR : ∑ x ∈ range (n + 1), ((m : ℝ) - x) * ((n : ℝ) - x) * g (x + 1) * wt m n x * Real.exp (θ * x) =
      ∑ x ∈ range n, ((m : ℝ) - x) * ((n : ℝ) - x) * g (x + 1) * wt m n x * Real.exp (θ * x) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_range] at hx
  have ht := stein_term hn (show x + 1 ≤ n by omega)
  rw [show θ * ((x : ℝ) + 1) = θ * x + θ by ring, Real.exp_add]
  linear_combination (g (x + 1) * Real.exp (θ * x) * Real.exp θ) * ht

lemma stein1_raw {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    Mom m n 2 θ + ((m : ℝ) - n) * Mom m n 1 θ =
      Real.exp θ * ((m : ℝ) * n * Mom m n 0 θ - ((m : ℝ) + n) * Mom m n 1 θ + Mom m n 2 θ) := by
  have hl : Mom m n 2 θ + ((m : ℝ) - n) * Mom m n 1 θ =
      ∑ x ∈ range (n + 1), (x : ℝ) * ((m : ℝ) - n + x) * 1 * wt m n x * Real.exp (θ * x) := by
    unfold Mom
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hr : (m : ℝ) * n * Mom m n 0 θ - ((m : ℝ) + n) * Mom m n 1 θ + Mom m n 2 θ =
      ∑ x ∈ range (n + 1), ((m : ℝ) - x) * ((n : ℝ) - x) * 1 * wt m n x *
        Real.exp (θ * x) := by
    unfold Mom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hl, hr]
  exact stein_gen hn (fun _ => 1) θ

lemma stein2_raw {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    Mom m n 3 θ + ((m : ℝ) - n) * Mom m n 2 θ =
      Real.exp θ * (Mom m n 3 θ + (1 - (m : ℝ) - n) * Mom m n 2 θ + ((m : ℝ) * n - m - n) * Mom m n 1 θ +
        (m : ℝ) * n * Mom m n 0 θ) := by
  have hl : Mom m n 3 θ + ((m : ℝ) - n) * Mom m n 2 θ =
      ∑ x ∈ range (n + 1), (x : ℝ) * ((m : ℝ) - n + x) * (x : ℝ) * wt m n x * Real.exp (θ * x) := by
    unfold Mom
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hr : Mom m n 3 θ + (1 - (m : ℝ) - n) * Mom m n 2 θ + ((m : ℝ) * n - m - n) * Mom m n 1 θ +
        (m : ℝ) * n * Mom m n 0 θ =
      ∑ x ∈ range (n + 1), ((m : ℝ) - x) * ((n : ℝ) - x) * ((x + 1 : ℕ) : ℝ) * wt m n x *
        Real.exp (θ * x) := by
    unfold Mom
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    push_cast
    ring
  rw [hl, hr]
  exact stein_gen hn (fun y => (y : ℝ)) θ

/-- Stein-1, normalised: `ω (ab + V) = x c + V` (`a = n - x`, `b = m - x`, `c = m - n + x`, `ω = e^θ`). -/
lemma stein1 {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    Real.exp θ * (((n : ℝ) - mean m n θ) * ((m : ℝ) - mean m n θ) + var m n θ) =
      mean m n θ * ((m : ℝ) - n + mean m n θ) + var m n θ := by
  have h := stein1_raw hn θ
  have hz := (Mom0_pos hn θ).ne'
  rw [Mom1_eq hn, Mom2_eq hn] at h
  apply mul_left_cancel₀ hz
  linear_combination (-1 : ℝ) * h

/-- Stein-2, normalised (third moment `E3 = k3 + 3 x V + x³`). -/
lemma stein2 {m n : ℕ} (hn : n ≤ m) (θ : ℝ) :
    (k3 m n θ + 3 * mean m n θ * var m n θ + mean m n θ ^ 3) + ((m : ℝ) - n) * (var m n θ + mean m n θ ^ 2) =
      Real.exp θ * ((k3 m n θ + 3 * mean m n θ * var m n θ + mean m n θ ^ 3) +
        (1 - (m : ℝ) - n) * (var m n θ + mean m n θ ^ 2) + ((m : ℝ) * n - m - n) * mean m n θ + (m : ℝ) * n) := by
  have h := stein2_raw hn θ
  have hz := (Mom0_pos hn θ).ne'
  rw [Mom1_eq hn, Mom2_eq hn, Mom3_eq hn] at h
  apply mul_left_cancel₀ hz
  linear_combination h

/-! ### Positivity and large-θ bounds -/

lemma mean_pos {m n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ m) (θ : ℝ) : 0 < mean m n θ := by
  unfold mean
  apply div_pos _ (Mom0_pos hn θ)
  unfold Mom
  apply Finset.sum_pos'
  · intro x _; have := wt_nonneg m n x; positivity
  · refine ⟨n, Finset.self_mem_range_succ n, ?_⟩
    have := wt_pos hn (le_refl n)
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity

lemma n_sub_Mom {m n : ℕ} (θ : ℝ) :
    (n : ℝ) * Mom m n 0 θ - Mom m n 1 θ = ∑ x ∈ range (n + 1), ((n : ℝ) - x) * wt m n x * Real.exp (θ * x) := by
  unfold Mom
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma mean_lt {m n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ m) (θ : ℝ) : mean m n θ < n := by
  have hz := Mom0_pos hn θ
  have h : 0 < (n : ℝ) * Mom m n 0 θ - Mom m n 1 θ := by
    rw [n_sub_Mom]
    apply Finset.sum_pos'
    · intro x hx
      rw [Finset.mem_range] at hx
      have : (x : ℝ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
      have := wt_nonneg m n x
      have : (0 : ℝ) ≤ (n : ℝ) - x := by linarith
      positivity
    · refine ⟨0, by simp, ?_⟩
      have := wt_pos hn (Nat.zero_le n)
      have : (0 : ℝ) < n := by exact_mod_cast hn1
      simp only [Nat.cast_zero, sub_zero, mul_zero, Real.exp_zero, mul_one]
      positivity
  rw [Mom1_eq hn θ] at h
  nlinarith

lemma var_nonneg {m n : ℕ} (hn : n ≤ m) (θ : ℝ) : 0 ≤ var m n θ := by
  have hz := Mom0_pos hn θ
  have h : var m n θ * Mom m n 0 θ =
      ∑ x ∈ range (n + 1), ((x : ℝ) - mean m n θ) ^ 2 * wt m n x * Real.exp (θ * x) := by
    have e : ∑ x ∈ range (n + 1), ((x : ℝ) - mean m n θ) ^ 2 * wt m n x * Real.exp (θ * x) =
        Mom m n 2 θ - 2 * mean m n θ * Mom m n 1 θ + mean m n θ ^ 2 * Mom m n 0 θ := by
      unfold Mom
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    rw [e, Mom1_eq hn, Mom2_eq hn]; ring
  have h2 : 0 ≤ ∑ x ∈ range (n + 1), ((x : ℝ) - mean m n θ) ^ 2 * wt m n x * Real.exp (θ * x) :=
    Finset.sum_nonneg (fun x _ => by have := wt_nonneg m n x; positivity)
  rw [← h] at h2
  nlinarith

/-! ## B. H3's `E` is the log-partition function of the NCH law: `E' = ν`, `E'' = Var` -/

/-- the function `E` of the hypothesis text (verbatim lambda) -/
noncomputable def Efun (m k : ℕ) : ℝ → ℝ := fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
      (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q))

lemma sumE_eq {m k : ℕ} (hk : k ≤ m) (u : ℝ) :
    ∑ q ∈ Finset.range (m + 1 - k), (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q) =
      Mom m (m - k) 0 u := by
  unfold Mom wt
  have hN : m + 1 - k = (m - k) + 1 := by omega
  rw [hN]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  try beta_reduce
  have e1 : m - k + 1 - 1 - j = m - k - j := by omega
  have e2 : m - k - (m - k - j) = j := by omega
  have e3 : m.choose (k + (m - k - j)) = m.choose j := by
    rw [show k + (m - k - j) = m - j by omega, Nat.choose_symm (by omega)]
  rw [e1, e2, e3, pow_zero, one_mul, ← Real.exp_nat_mul, mul_comm (j : ℝ) u]
  ring

/-- `ν = E'` -/
noncomputable def nu (m k : ℕ) (u : ℝ) : ℝ := ((k : ℝ) - m) / 2 + mean m (m - k) u

lemma hasDerivAt_E {m k : ℕ} (hk : k ≤ m) (u : ℝ) : HasDerivAt (Efun m k) (nu m k u) u := by
  have hfun : Efun m k = fun u => (((k : ℝ) - m) / 2) * u + Real.log (Mom m (m - k) 0 u) := by
    funext v; unfold Efun; rw [sumE_eq hk]
  rw [hfun]
  have h0 := hasDerivAt_Mom m (m - k) 0 u
  have hpos := Mom0_pos (show m - k ≤ m by omega) u
  have hl := h0.log hpos.ne'
  have hlin : HasDerivAt (fun u : ℝ => (((k : ℝ) - m) / 2) * u) (((k : ℝ) - m) / 2) u := by
    simpa using (hasDerivAt_id u).const_mul (((k : ℝ) - m) / 2)
  have h := hlin.add hl
  unfold nu mean
  exact h

lemma deriv_E {m k : ℕ} (hk : k ≤ m) : deriv (Efun m k) = nu m k := by
  funext u; exact (hasDerivAt_E hk u).deriv

lemma hasDerivAt_nu {m k : ℕ} (hk : k ≤ m) (u : ℝ) : HasDerivAt (nu m k) (var m (m - k) u) u :=
  (hasDerivAt_mean (show m - k ≤ m by omega) u).const_add (((k : ℝ) - m) / 2)

lemma deriv2_E {m k : ℕ} (hk : k ≤ m) (u : ℝ) : deriv (deriv (Efun m k)) u = var m (m - k) u := by
  rw [deriv_E hk]; exact (hasDerivAt_nu hk u).deriv

/-! ## C. Riccati (= Stein-1): `ν' = c m ν − ν² − (m² − k²)/4`, `c = coth(u/2)` -/

noncomputable def cF (u : ℝ) : ℝ := Real.cosh (u / 2) / Real.sinh (u / 2)
noncomputable def aF (u : ℝ) : ℝ := 1 / Real.sinh (u / 2)

lemma sinh_half_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (by linarith)

lemma exp_eq_sq (u : ℝ) : Real.exp u = (Real.cosh (u / 2) + Real.sinh (u / 2)) ^ 2 := by
  rw [Real.cosh_add_sinh, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma riccati {m k : ℕ} (hk : k ≤ m) {u : ℝ} (hu : 0 < u) :
    var m (m - k) u = cF u * m * nu m k u - nu m k u ^ 2 - ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4 := by
  have h := stein1 (m := m) (n := m - k) (by omega) u
  rw [Nat.cast_sub hk] at h
  have hS := sinh_half_pos hu
  have hC := Real.cosh_pos (u / 2)
  have hX := exp_eq_sq u
  have hCS := Real.cosh_sq (u / 2)
  have hc : cF u * Real.sinh (u / 2) = Real.cosh (u / 2) := by unfold cF; exact div_mul_cancel₀ _ hS.ne'
  rw [hX] at h
  unfold nu
  set S := Real.sinh (u / 2)
  set C := Real.cosh (u / 2)
  set V := var m (m - k) u
  set x := mean m (m - k) u
  set c := cF u
  have key : (V - (c * m * (((k : ℝ) - m) / 2 + x) - (((k : ℝ) - m) / 2 + x) ^ 2 - ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4)) *
      (2 * S * (S + C)) = 0 := by
    linear_combination h - (V + (m : ℝ) * (((k : ℝ) - m) / 2 + x) + (((k : ℝ) - m) / 2 + x) ^ 2 +
      ((m : ℝ) ^ 2 - (k : ℝ) ^ 2) / 4) * hCS - 2 * (m : ℝ) * (((k : ℝ) - m) / 2 + x) * (S + C) * hc
  have hne : 2 * S * (S + C) ≠ 0 := by positivity
  have := (mul_eq_zero.mp key).resolve_right hne
  linarith

/-! ## D. The explicit profiles `w± = (m/2) n + δ₀ ± ε` and their `u`-derivatives -/

noncomputable def RF (κ u : ℝ) : ℝ := Real.sqrt (aF u ^ 2 + κ ^ 2)
noncomputable def nF (κ u : ℝ) : ℝ := cF u - RF κ u
noncomputable def dF (κ u : ℝ) : ℝ := aF u ^ 2 * nF κ u / (4 * (aF u ^ 2 + κ ^ 2))
noncomputable def eF (A M κ u : ℝ) : ℝ := A / (M * RF κ u)
noncomputable def wF (s A M κ u : ℝ) : ℝ := M / 2 * nF κ u + dF κ u + s * eF A M κ u
/-- `n'` -/
noncomputable def nD (κ u : ℝ) : ℝ := aF u ^ 2 * nF κ u / (2 * RF κ u)
/-- `δ₀' / δ₀` -/
noncomputable def gF (κ u : ℝ) : ℝ := aF u ^ 2 / (2 * RF κ u) - cF u * κ ^ 2 / (aF u ^ 2 + κ ^ 2)
/-- `ε' / ε` -/
noncomputable def hF (κ u : ℝ) : ℝ := aF u ^ 2 * cF u / (2 * (aF u ^ 2 + κ ^ 2))
/-- `w±'` -/
noncomputable def wD (s A M κ u : ℝ) : ℝ := M / 2 * nD κ u + dF κ u * gF κ u + s * (eF A M κ u * hF κ u)
/-- the slack `G(w±) − w±'` in closed form -/
noncomputable def SE (s A M κ u : ℝ) : ℝ :=
  s * A - (dF κ u + s * eF A M κ u) ^ 2 - dF κ u * gF κ u - s * (eF A M κ u * hF κ u)

lemma hasDerivAt_sinh_half (u : ℝ) : HasDerivAt (fun u => Real.sinh (u / 2)) (Real.cosh (u / 2) / 2) u := by
  have h := ((hasDerivAt_id' u).div_const 2).sinh
  exact h.congr_deriv (by ring)

lemma hasDerivAt_cosh_half (u : ℝ) : HasDerivAt (fun u => Real.cosh (u / 2)) (Real.sinh (u / 2) / 2) u := by
  have h := ((hasDerivAt_id' u).div_const 2).cosh
  exact h.congr_deriv (by ring)

lemma aF_pos {u : ℝ} (hu : 0 < u) : 0 < aF u := by unfold aF; exact one_div_pos.mpr (sinh_half_pos hu)

lemma cF_sq {u : ℝ} (hu : 0 < u) : cF u ^ 2 = 1 + aF u ^ 2 := by
  have hS := (sinh_half_pos hu).ne'
  have hCS := Real.cosh_sq (u / 2)
  unfold cF aF
  rw [div_pow, div_pow, one_pow, hCS]
  first | (field_simp; done) | (field_simp; ring)

lemma cF_eq_sqrt {u : ℝ} (hu : 0 < u) : cF u = Real.sqrt (1 + aF u ^ 2) := by
  have hc : 0 ≤ cF u := by unfold cF; exact div_nonneg (Real.cosh_pos _).le (sinh_half_pos hu).le
  rw [← cF_sq hu, Real.sqrt_sq hc]

lemma hasDerivAt_aF {u : ℝ} (hu : 0 < u) : HasDerivAt aF (-(aF u * cF u) / 2) u := by
  have hS := (sinh_half_pos hu).ne'
  have h := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_sinh_half u) hS
  refine h.congr_deriv ?_
  unfold aF cF
  first | (field_simp; done) | (field_simp; ring)

lemma hasDerivAt_cF {u : ℝ} (hu : 0 < u) : HasDerivAt cF (-(aF u ^ 2) / 2) u := by
  have hS := (sinh_half_pos hu).ne'
  have h := (hasDerivAt_cosh_half u).div (hasDerivAt_sinh_half u) hS
  have hCS := Real.cosh_sq (u / 2)
  refine h.congr_deriv ?_
  have e : Real.sinh (u / 2) / 2 * Real.sinh (u / 2) - Real.cosh (u / 2) * (Real.cosh (u / 2) / 2) = -1 / 2 := by
    linear_combination (-1 / 2 : ℝ) * hCS
  rw [e]
  unfold aF
  first | (field_simp; done) | (field_simp; ring)

lemma RF_pos {κ u : ℝ} (hκ : 0 < κ) : 0 < RF κ u := by unfold RF; positivity

lemma RF_sq (κ u : ℝ) : RF κ u ^ 2 = aF u ^ 2 + κ ^ 2 := by unfold RF; rw [Real.sq_sqrt (by positivity)]

lemma hasDerivAt_aF2 {u : ℝ} (hu : 0 < u) : HasDerivAt (fun y => aF y ^ 2) (-(aF u ^ 2 * cF u)) u := by
  have h := (hasDerivAt_pow 2 (aF u)).comp u (hasDerivAt_aF hu)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_D {κ u : ℝ} (hu : 0 < u) : HasDerivAt (fun y => aF y ^ 2 + κ ^ 2) (-(aF u ^ 2 * cF u)) u :=
  (hasDerivAt_aF2 hu).add_const (κ ^ 2)

lemma hasDerivAt_RF {κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) :
    HasDerivAt (RF κ) (-(aF u ^ 2 * cF u) / (2 * RF κ u)) u := by
  have hne : aF u ^ 2 + κ ^ 2 ≠ 0 := by positivity
  exact (hasDerivAt_D (κ := κ) hu).sqrt hne

lemma hasDerivAt_nF {κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) : HasDerivAt (nF κ) (nD κ u) u := by
  have h := (hasDerivAt_cF hu).sub (hasDerivAt_RF hu hκ)
  refine h.congr_deriv ?_
  have hR0 := (RF_pos (u := u) hκ).ne'
  unfold nD nF
  first | (field_simp; done) | (field_simp; ring)

lemma hasDerivAt_dF {κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) : HasDerivAt (dF κ) (dF κ u * gF κ u) u := by
  have h1 := (hasDerivAt_aF2 hu).mul (hasDerivAt_nF hu hκ)
  have h2 := (hasDerivAt_D (κ := κ) hu).const_mul 4
  have hne : 4 * (aF u ^ 2 + κ ^ 2) ≠ 0 := by positivity
  have h3 := h1.div h2 hne
  refine h3.congr_deriv ?_
  have hR0 := (RF_pos (u := u) hκ).ne'
  have hD : aF u ^ 2 + κ ^ 2 ≠ 0 := by positivity
  try simp only [Pi.mul_apply, Pi.div_apply]
  unfold dF gF nD
  first | (field_simp; done) | (field_simp; ring)

lemma hasDerivAt_eF {A M κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) (hM : M ≠ 0) :
    HasDerivAt (eF A M κ) (eF A M κ u * hF κ u) u := by
  have h1 := (hasDerivAt_RF hu hκ).const_mul M
  have hRp := RF_pos (u := u) hκ
  have hne : M * RF κ u ≠ 0 := mul_ne_zero hM hRp.ne'
  have h2 := (hasDerivAt_const u A).div h1 hne
  refine h2.congr_deriv ?_
  have hR0 := hRp.ne'
  unfold eF hF
  rw [← RF_sq κ u]
  first | (field_simp; done) | (field_simp; ring)

lemma hasDerivAt_wF {s A M κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) (hM : M ≠ 0) :
    HasDerivAt (wF s A M κ) (wD s A M κ u) u := by
  have h := (((hasDerivAt_nF hu hκ).const_mul (M / 2)).add (hasDerivAt_dF hu hκ)).add
    ((hasDerivAt_eF (A := A) hu hκ hM).const_mul s)
  exact h

/-! ## E. The slack inequalities (wDH5.11 / wDH8.8 with the sharp constant 0.08) -/

/-- `δ₀ = a² n / (4 (a² + κ²))`, `n = √(1+a²) − √(a²+κ²)` -/
noncomputable def dA (a κ : ℝ) : ℝ := a ^ 2 * (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + κ ^ 2)) / (4 * (a ^ 2 + κ ^ 2))

/-- `δ₀' / δ₀` (derivative in `u`, `σ = e^u`) -/
noncomputable def gA (a κ : ℝ) : ℝ :=
  a ^ 2 / (2 * Real.sqrt (a ^ 2 + κ ^ 2)) - Real.sqrt (1 + a ^ 2) * κ ^ 2 / (a ^ 2 + κ ^ 2)

/-- `ε' / ε` -/
noncomputable def hA (a κ : ℝ) : ℝ := a ^ 2 * Real.sqrt (1 + a ^ 2) / (2 * (a ^ 2 + κ ^ 2))

/-- upper slack `S₊ = A − (δ₀ + ε)² − δ₀' − ε'` (must be `> 0`) -/
noncomputable def SPf (a κ e : ℝ) : ℝ := 2 / 25 - (dA a κ + e) ^ 2 - dA a κ * gA a κ - e * hA a κ

/-- lower slack `S₋ = −A − (δ₀ − ε)² − δ₀' + ε'` (must be `< 0`) -/
noncomputable def SMf (a κ e : ℝ) : ℝ := -(2 / 25) - (dA a κ - e) ^ 2 - dA a κ * gA a κ + e * hA a κ

/-- THE SLACK HYPOTHESIS (2-variable algebraic, `ε` an interval variable; `ε·R = A/m ≤ A·min(κ, 1/30)`) -/
def Slack : Prop :=
  ∀ a κ e : ℝ, 0 < a → 0 < κ → κ < 1 → 0 ≤ e → e * Real.sqrt (a ^ 2 + κ ^ 2) ≤ 2 / 25 * κ →
    30 * (e * Real.sqrt (a ^ 2 + κ ^ 2)) ≤ 2 / 25 → 0 < SPf a κ e ∧ SMf a κ e < 0

/-- the Riccati right side at the profile `(M/2) n + δ` -/
lemma G_id (M c R a κ δ : ℝ) (hc2 : c ^ 2 = 1 + a ^ 2) (hR2 : R ^ 2 = a ^ 2 + κ ^ 2) :
    c * M * (M / 2 * (c - R) + δ) - (M / 2 * (c - R) + δ) ^ 2 - (M ^ 2 - (κ * M) ^ 2) / 4 = M * R * δ - δ ^ 2 := by
  linear_combination (M ^ 2 / 4) * hc2 - (M ^ 2 / 4) * hR2

/-- `G(w±) − w±' = S±` -/
lemma slack_id {s A M κ u : ℝ} (hu : 0 < u) (hκ : 0 < κ) (hM : M ≠ 0) :
    cF u * M * wF s A M κ u - wF s A M κ u ^ 2 - (M ^ 2 - (κ * M) ^ 2) / 4 - wD s A M κ u = SE s A M κ u := by
  have hG := G_id M (cF u) (RF κ u) (aF u) κ (dF κ u + s * eF A M κ u) (cF_sq hu) (RF_sq κ u)
  have hRp := RF_pos (u := u) hκ
  have hR0 := hRp.ne'
  have h1 : M / 2 * nD κ u = M * RF κ u * dF κ u := by
    unfold nD dF; rw [← RF_sq κ u]
    first | (field_simp; done) | (field_simp; ring)
  have h2 : M * RF κ u * eF A M κ u = A := by
    unfold eF
    first | (field_simp; done) | (field_simp; ring)
  have hw : wF s A M κ u = M / 2 * (cF u - RF κ u) + (dF κ u + s * eF A M κ u) := by unfold wF nF; ring
  rw [hw]
  unfold wD SE
  linear_combination hG - h1 + s * h2

lemma dA_eq {κ u : ℝ} (hu : 0 < u) : dA (aF u) κ = dF κ u := by
  unfold dA dF nF RF; rw [cF_eq_sqrt hu]

lemma gA_eq {κ u : ℝ} (hu : 0 < u) : gA (aF u) κ = gF κ u := by
  unfold gA gF RF; rw [cF_eq_sqrt hu]

lemma hA_eq {κ u : ℝ} (hu : 0 < u) : hA (aF u) κ = hF κ u := by
  unfold hA hF; rw [cF_eq_sqrt hu]

lemma slack_of {m k : ℕ} (hm : 30 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) {κ : ℝ} (hκdef : κ = (k : ℝ) / m)
    {u : ℝ} (hu : 0 < u) (hS : Slack) : 0 < SE 1 (2 / 25) m κ u ∧ SE (-1) (2 / 25) m κ u < 0 := by
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
  have hm0 : (0 : ℝ) < m := by linarith
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos (by linarith) hm0
  have hκ1 : κ < 1 := by rw [hκdef, div_lt_one hm0]; exact hkmR
  have ha := aF_pos hu
  have hRp := RF_pos (u := u) hκ
  have hR0 := hRp.ne'
  have hM0 : (m : ℝ) ≠ 0 := hm0.ne'
  have he0 : 0 ≤ eF (2 / 25) m κ u := by unfold eF; positivity
  have heR : eF (2 / 25) m κ u * Real.sqrt (aF u ^ 2 + κ ^ 2) = 2 / 25 / m := by
    show eF (2 / 25) m κ u * RF κ u = 2 / 25 / m
    unfold eF
    first | (field_simp; done) | (field_simp; ring)
  have h1 : eF (2 / 25) m κ u * Real.sqrt (aF u ^ 2 + κ ^ 2) ≤ 2 / 25 * κ := by
    rw [heR, hκdef]
    have : 2 / 25 * ((k : ℝ) / m) - 2 / 25 / m = 2 / 25 * ((k : ℝ) - 1) / m := by ring
    have : 0 ≤ 2 / 25 * ((k : ℝ) - 1) / m := by apply div_nonneg _ hm0.le; linarith
    linarith
  have h2 : 30 * (eF (2 / 25) m κ u * Real.sqrt (aF u ^ 2 + κ ^ 2)) ≤ 2 / 25 := by
    rw [heR]
    have : 30 / (m : ℝ) ≤ 1 := (div_le_one hm0).mpr hmR
    have e : 30 * (2 / 25 / (m : ℝ)) = 2 / 25 * (30 / m) := by ring
    rw [e]; nlinarith
  obtain ⟨hP, hMm⟩ := hS (aF u) κ (eF (2 / 25) m κ u) ha hκ hκ1 he0 h1 h2
  unfold SPf at hP; unfold SMf at hMm
  rw [dA_eq hu, gA_eq hu, hA_eq hu] at hP hMm
  have eP : SE 1 (2 / 25) m κ u = 2 / 25 - (dF κ u + eF (2 / 25) m κ u) ^ 2 - dF κ u * gF κ u -
      eF (2 / 25) m κ u * hF κ u := by unfold SE; ring
  have eM : SE (-1) (2 / 25) m κ u = -(2 / 25) - (dF κ u - eF (2 / 25) m κ u) ^ 2 - dF κ u * gF κ u +
      eF (2 / 25) m κ u * hF κ u := by unfold SE; ring
  rw [eP, eM]
  exact ⟨hP, hMm⟩

/-! ## F. Backward comparison (fencing on the reversed interval) -/

lemma cmp {f g f' g' : ℝ → ℝ} {u0 U : ℝ} (hle : u0 ≤ U) (hf : ∀ u ∈ Set.Icc u0 U, HasDerivAt f (f' u) u)
    (hg : ∀ u ∈ Set.Icc u0 U, HasDerivAt g (g' u) u) (hU : f U ≤ g U)
    (hb : ∀ u ∈ Set.Icc u0 U, f u = g u → g' u < f' u) : f u0 ≤ g u0 := by
  have mem : ∀ t ∈ Set.Icc (-U) (-u0), -t ∈ Set.Icc u0 U := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have dF' : ∀ t ∈ Set.Icc (-U) (-u0), HasDerivAt (fun t => f (-t)) (-f' (-t)) t := by
    intro t ht
    have h := (hf (-t) (mem t ht)).comp t ((hasDerivAt_id' t).neg)
    exact h.congr_deriv (by ring)
  have dG' : ∀ t ∈ Set.Icc (-U) (-u0), HasDerivAt (fun t => g (-t)) (-g' (-t)) t := by
    intro t ht
    have h := (hg (-t) (mem t ht)).comp t ((hasDerivAt_id' t).neg)
    exact h.congr_deriv (by ring)
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => f (-t)) (f' := fun t => -f' (-t))
    (a := -U) (b := -u0) (B := fun t => g (-t)) (B' := fun t => -g' (-t))
    (fun t ht => (dF' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF' t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa using hU)
    (fun t ht => (dG' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dG' t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht he => by
      have := hb (-t) (mem t (Set.Ico_subset_Icc_self ht)) he
      linarith)
  have := key (x := -u0) ⟨by linarith, le_refl _⟩
  simpa using this

/-! ## G. Boundary behaviour as `u → ∞` -/

lemma aF_le {u : ℝ} (hu : 0 < u) : aF u ≤ 2 / u := by
  unfold aF
  have h : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  rw [div_le_div_iff₀ (sinh_half_pos hu) hu]; linarith

lemma tendsto_aF : Filter.Tendsto aF Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun u : ℝ => 2 / u) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · filter_upwards [Filter.eventually_gt_atTop 0] with u hu using (aF_pos hu).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with u hu using aF_le hu

/-- `w±` as a function of `a` (continuous for `κ > 0`) -/
noncomputable def Wa (s A M κ a : ℝ) : ℝ :=
  M / 2 * (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + κ ^ 2)) +
    a ^ 2 * (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + κ ^ 2)) / (4 * (a ^ 2 + κ ^ 2)) +
    s * (A / (M * Real.sqrt (a ^ 2 + κ ^ 2)))

lemma wF_eq_Wa {s A M κ u : ℝ} (hu : 0 < u) : wF s A M κ u = Wa s A M κ (aF u) := by
  unfold wF Wa dF eF; unfold nF RF; rw [cF_eq_sqrt hu]

lemma Wa_cont {s A M κ : ℝ} (hκ : 0 < κ) (hM : M ≠ 0) : Continuous (Wa s A M κ) := by
  have c1 : Continuous fun a : ℝ => Real.sqrt (1 + a ^ 2) := by fun_prop
  have c2 : Continuous fun a : ℝ => Real.sqrt (a ^ 2 + κ ^ 2) := by fun_prop
  have c3 : Continuous fun a : ℝ => a ^ 2 * (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + κ ^ 2)) / (4 * (a ^ 2 + κ ^ 2)) :=
    ((continuous_pow 2).mul (c1.sub c2)).div (continuous_const.mul ((continuous_pow 2).add continuous_const))
      (fun a => by positivity)
  have c4 : Continuous fun a : ℝ => s * (A / (M * Real.sqrt (a ^ 2 + κ ^ 2))) :=
    continuous_const.mul (continuous_const.div (continuous_const.mul c2)
      (fun a => mul_ne_zero hM (by positivity)))
  exact ((continuous_const.mul (c1.sub c2)).add c3).add c4

lemma Wa_zero {s A M κ : ℝ} (hκ : 0 < κ) : Wa s A M κ 0 = M / 2 * (1 - κ) + s * (A / (M * κ)) := by
  unfold Wa
  simp [Real.sqrt_sq hκ.le, abs_of_pos hκ]

lemma tendsto_wF {s A M κ : ℝ} (hκ : 0 < κ) (hM : M ≠ 0) :
    Filter.Tendsto (wF s A M κ) Filter.atTop (nhds (M / 2 * (1 - κ) + s * (A / (M * κ)))) := by
  have h := ((Wa_cont (s := s) (A := A) hκ hM).tendsto 0).comp tendsto_aF
  rw [Wa_zero hκ] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with u hu
  exact (wF_eq_Wa hu).symm

/-- `n − mean ≤ K e^{−u}` for `u ≥ 0` -/
lemma mean_gap {m n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    (n : ℝ) - mean m n u ≤ (∑ x ∈ range (n + 1), ((n : ℝ) - x) * wt m n x) / wt m n n * Real.exp (-u) := by
  have hz := Mom0_pos hn u
  have hz0 := hz.ne'
  have hwn := wt_pos hn (le_refl n)
  have hwn0 := hwn.ne'
  set W := ∑ x ∈ range (n + 1), ((n : ℝ) - x) * wt m n x with hWdef
  have h1 : (n : ℝ) * Mom m n 0 u - Mom m n 1 u ≤ W * Real.exp (u * ((n : ℝ) - 1)) := by
    rw [n_sub_Mom, hWdef, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mem_range] at hx
    have hw := wt_nonneg m n x
    by_cases hxn : x = n
    · subst hxn; simp
    · have hx' : (x : ℝ) ≤ (n : ℝ) - 1 := by
        have h3 : x + 1 ≤ n := by omega
        have h4 : ((x + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
        push_cast at h4; linarith
      have hnx : (0 : ℝ) ≤ (n : ℝ) - x := by linarith
      have he : Real.exp (u * x) ≤ Real.exp (u * ((n : ℝ) - 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hu)
      calc ((n : ℝ) - x) * wt m n x * Real.exp (u * x) ≤ ((n : ℝ) - x) * wt m n x * Real.exp (u * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring
  have hW : 0 ≤ W := Finset.sum_nonneg (fun x hx => by
    rw [Finset.mem_range] at hx
    have h3 : (x : ℝ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
    have h4 := wt_nonneg m n x
    have h5 : (0 : ℝ) ≤ (n : ℝ) - x := by linarith
    positivity)
  have h2 : wt m n n * Real.exp (u * n) ≤ Mom m n 0 u := by
    unfold Mom
    have := Finset.single_le_sum (f := fun x : ℕ => (x : ℝ) ^ 0 * wt m n x * Real.exp (u * x))
      (fun x _ => by have := wt_nonneg m n x; positivity) (Finset.self_mem_range_succ n)
    simpa using this
  have hmean : (n : ℝ) - mean m n u = ((n : ℝ) * Mom m n 0 u - Mom m n 1 u) / Mom m n 0 u := by
    unfold mean; field_simp
  rw [hmean]
  have hpos2 : 0 < wt m n n * Real.exp (u * n) := by positivity
  calc ((n : ℝ) * Mom m n 0 u - Mom m n 1 u) / Mom m n 0 u ≤ W * Real.exp (u * ((n : ℝ) - 1)) / Mom m n 0 u :=
        div_le_div_of_nonneg_right h1 hz.le
    _ ≤ W * Real.exp (u * ((n : ℝ) - 1)) / (wt m n n * Real.exp (u * n)) :=
        div_le_div_of_nonneg_left (by positivity) hpos2 h2
    _ = W / wt m n n * Real.exp (-u) := by
        rw [show u * ((n : ℝ) - 1) = u * n + -u by ring, Real.exp_add]
        first | (field_simp; done) | (field_simp; ring)

lemma tendsto_nu {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    Filter.Tendsto (nu m k) Filter.atTop (nhds (((m : ℝ) - k) / 2)) := by
  have hn1 : 1 ≤ m - k := by omega
  have hn : m - k ≤ m := by omega
  have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := Nat.cast_sub hkm.le
  set K := (∑ x ∈ range (m - k + 1), (((m - k : ℕ) : ℝ) - x) * wt m (m - k) x) / wt m (m - k) (m - k) with hKdef
  have hlow : Filter.Tendsto (fun u => ((m : ℝ) - k) / 2 - K * Real.exp (-u)) Filter.atTop
      (nhds (((m : ℝ) - k) / 2)) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K).const_sub (((m : ℝ) - k) / 2)
    rw [mul_zero, sub_zero] at this
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 0] with u hu
    show ((m : ℝ) - k) / 2 - K * Real.exp (-u) ≤ nu m k u
    have h := mean_gap hn1 hn hu
    rw [← hKdef, hcast] at h
    unfold nu
    linarith
  · filter_upwards with u
    show nu m k u ≤ ((m : ℝ) - k) / 2
    unfold nu
    have := (mean_lt hn1 hn u).le
    rw [hcast] at this
    linarith

/-! ## H. Profile 0.08 from the slack hypothesis (two-sided comparison) -/

theorem profile_of_slack (hS : Slack) {m k : ℕ} (hm : 30 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) {u0 : ℝ} (hu0 : 0 < u0) :
    wF (-1) (2 / 25) m ((k : ℝ) / m) u0 ≤ nu m k u0 ∧ nu m k u0 ≤ wF 1 (2 / 25) m ((k : ℝ) / m) u0 := by
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hM : (m : ℝ) ≠ 0 := hm0.ne'
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set κ : ℝ := (k : ℝ) / m with hκdef
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos (by linarith) hm0
  have hkκ : (k : ℝ) = κ * m := by rw [hκdef, div_mul_cancel₀ _ hM]
  have hmk : (m : ℝ) * κ = k := by rw [hkκ]; ring
  have hlimP : Filter.Tendsto (fun u => wF 1 (2 / 25) m κ u - nu m k u) Filter.atTop
      (nhds ((m : ℝ) / 2 * (1 - κ) + 1 * (2 / 25 / (m * κ)) - ((m : ℝ) - k) / 2)) :=
    (tendsto_wF hκ hM).sub (tendsto_nu hk1 hkm)
  have hlimM : Filter.Tendsto (fun u => nu m k u - wF (-1) (2 / 25) m κ u) Filter.atTop
      (nhds (((m : ℝ) - k) / 2 - ((m : ℝ) / 2 * (1 - κ) + -1 * (2 / 25 / (m * κ))))) :=
    (tendsto_nu hk1 hkm).sub (tendsto_wF hκ hM)
  have hz : (m : ℝ) / 2 * (1 - κ) - ((m : ℝ) - k) / 2 = 0 := by rw [hkκ]; ring
  have hq : (0 : ℝ) < 2 / 25 / (m * κ) := by positivity
  have hLP : 0 < (m : ℝ) / 2 * (1 - κ) + 1 * (2 / 25 / (m * κ)) - ((m : ℝ) - k) / 2 := by linarith
  have hLM : 0 < ((m : ℝ) - k) / 2 - ((m : ℝ) / 2 * (1 - κ) + -1 * (2 / 25 / (m * κ))) := by linarith
  have evP := hlimP.eventually (lt_mem_nhds hLP)
  have evM := hlimM.eventually (lt_mem_nhds hLM)
  obtain ⟨U0, hU0⟩ := Filter.eventually_atTop.mp ((evP.and evM).and (Filter.eventually_ge_atTop u0))
  have hU := hU0 (max U0 u0) (le_max_left _ _)
  have hle : u0 ≤ max U0 u0 := le_max_right _ _
  have pos : ∀ u ∈ Set.Icc u0 (max U0 u0), 0 < u := fun u hu => lt_of_lt_of_le hu0 hu.1
  have hnu : ∀ u ∈ Set.Icc u0 (max U0 u0), HasDerivAt (nu m k) (var m (m - k) u) u :=
    fun u _ => hasDerivAt_nu hkm.le u
  have hwP : ∀ u ∈ Set.Icc u0 (max U0 u0), HasDerivAt (wF 1 (2 / 25) m κ) (wD 1 (2 / 25) m κ u) u :=
    fun u hu => hasDerivAt_wF (pos u hu) hκ hM
  have hwM : ∀ u ∈ Set.Icc u0 (max U0 u0), HasDerivAt (wF (-1) (2 / 25) m κ) (wD (-1) (2 / 25) m κ u) u :=
    fun u hu => hasDerivAt_wF (pos u hu) hκ hM
  constructor
  · -- lower: w₋ ≤ ν
    refine cmp hle hwM hnu (by linarith [hU.1.2]) ?_
    intro u hu heq
    have hp := pos u hu
    rw [riccati hkm.le hp, ← heq, hkκ]
    have hid := slack_id (s := -1) (A := 2 / 25) (M := m) hp hκ hM
    have hsl := (slack_of hm hk1 hkm hκdef hp hS).2
    linarith
  · -- upper: ν ≤ w₊
    refine cmp hle hnu hwP (by linarith [hU.1.1]) ?_
    intro u hu heq
    have hp := pos u hu
    rw [riccati hkm.le hp, heq, hkκ]
    have hid := slack_id (s := 1) (A := 2 / 25) (M := m) hp hκ hM
    have hsl := (slack_of hm hk1 hkm hκdef hp hS).1
    linarith

/-! ## I. The hypothesis text H3 of R2.H3.R1 (verbatim copy of `KH3`, r12/r2h3r1_hyps.lean.txt) -/

def KH3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ k : ℕ, 1 ≤ k → k < m →
    let E : ℝ → ℝ := fun u => (((k : ℝ) - m) / 2) * u + Real.log (∑ q ∈ Finset.range (m + 1 - k),
      (m.choose q : ℝ) * (m.choose (k + q) : ℝ) * Real.exp u ^ (m - k - q))
    ∀ u : ℝ, 0 < u →
      let a := 1 / Real.sinh (u / 2)
      let R := Real.sqrt (a ^ 2 + ((k : ℝ) / m) ^ 2)
      |deriv E u - (m : ℝ) / 2 * ((Real.sqrt (1 + a ^ 2) - R) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + ((k : ℝ) / m) ^ 2))))| ≤
          2 / 25 / ((m : ℝ) * R) ∧
        0 ≤ deriv (deriv E) u ∧ deriv (deriv E) u ≤ (m : ℝ) * a ^ 2 * (Real.sqrt (1 + a ^ 2) - R) / (4 * R) + 2 / 25

/-- **H3 leaf ⇐ the slack inequalities** (Riccati/Stein-1 + backward comparison + Var ≥ 0) -/
theorem kh3_of_slack (hS : Slack) : KH3 := by
  intro m hm k hk1 hkm E u hu a R
  have hE : E = Efun m k := rfl
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hM : (m : ℝ) ≠ 0 := hm0.ne'
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨hlo, hhi⟩ := profile_of_slack hS hm hk1 hkm hu
  rw [hE, deriv2_E hkm.le, deriv_E hkm.le]
  set κ : ℝ := (k : ℝ) / m with hκdef
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos (by linarith) hm0
  have hkκ : (k : ℝ) = κ * m := by rw [hκdef, div_mul_cancel₀ _ hM]
  have ha : a = aF u := rfl
  have hR : R = RF κ u := rfl
  have hc : Real.sqrt (1 + a ^ 2) = cF u := by rw [ha, cF_eq_sqrt hu]
  have hRp : 0 < RF κ u := RF_pos hκ
  have hR0 := hRp.ne'
  have hprof : (m : ℝ) / 2 * ((Real.sqrt (1 + a ^ 2) - R) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + κ ^ 2)))) =
      (m : ℝ) / 2 * nF κ u + dF κ u := by
    rw [hc, hR, ha]; unfold dF nF
    have : aF u ^ 2 + κ ^ 2 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  have heps : 2 / 25 / ((m : ℝ) * R) = eF (2 / 25) m κ u := rfl
  rw [hprof, heps]
  unfold wF at hlo hhi
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, var_nonneg (by omega) u, ?_⟩
  -- ν' = Var = m R δ − δ² ≤ m R δ ≤ m R (δ₀ + ε)
  rw [riccati hkm.le hu, hkκ]
  set δ := nu m k u - (m : ℝ) / 2 * nF κ u with hδdef
  have hG := G_id (m : ℝ) (cF u) (RF κ u) (aF u) κ δ (cF_sq hu) (RF_sq κ u)
  have hnu : nu m k u = (m : ℝ) / 2 * (cF u - RF κ u) + δ := by rw [hδdef]; unfold nF; ring
  rw [hnu, hG]
  have hδ : δ ≤ dF κ u + eF (2 / 25) m κ u := by rw [hδdef]; linarith
  have hmR0 : 0 ≤ (m : ℝ) * RF κ u := by positivity
  have h1 : (m : ℝ) * RF κ u * dF κ u = (m : ℝ) * aF u ^ 2 * (cF u - RF κ u) / (4 * RF κ u) := by
    unfold dF nF; rw [← RF_sq κ u]
    first | (field_simp; done) | (field_simp; ring)
  have h2 : (m : ℝ) * RF κ u * eF (2 / 25) m κ u = 2 / 25 := by
    unfold eF
    first | (field_simp; done) | (field_simp; ring)
  rw [hc, hR, ha]
  nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left hδ hmR0]

/-! ## J. The slack certificate: kernel-checked interval bisection (exact ℚ, √ at binary precision 30)
Region I  (`a² ≤ 9`): variables `(p, R, t)`, `p = a²/R²`, `R = √(a²+κ²)`, `ε = t·A·√(1−p)`;
Region II (`a² > 9`): variables `(b, κ, t)`, `b = 1/√(1+a²)` (scaled forms of wDH8.8), `ε = t·A·κ·b/(R/c)`. -/

open WDG234IA

def posOK (k : ℕ) (e : E) (box : ℕ → Iv) : Bool :=
  match e.ieval k box with
  | some J => decide (0 < J.lo)
  | none => false

def negOK (k : ℕ) (e : E) (box : ℕ → Iv) : Bool :=
  match e.ieval k box with
  | some J => decide (J.hi < 0)
  | none => false

def gtOK (k : ℕ) (e : E) (box : ℕ → Iv) (M : ℚ) : Bool :=
  match e.ieval k box with
  | some J => decide (M < J.lo)
  | none => false

lemma posOK_sound {k : ℕ} {e : E} {box : ℕ → Iv} (h : posOK k e box = true) (env : ℕ → ℝ)
    (hbox : ∀ i, Iv.mem (env i) (box i)) : 0 < e.eval env := by
  unfold posOK at h
  cases hJ : e.ieval k box with
  | none => simp [hJ] at h
  | some J =>
    simp only [hJ, decide_eq_true_eq] at h
    have hm := ieval_sound k box env hbox e J hJ
    have h' : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast h
    exact lt_of_lt_of_le h' hm.1

lemma negOK_sound {k : ℕ} {e : E} {box : ℕ → Iv} (h : negOK k e box = true) (env : ℕ → ℝ)
    (hbox : ∀ i, Iv.mem (env i) (box i)) : e.eval env < 0 := by
  unfold negOK at h
  cases hJ : e.ieval k box with
  | none => simp [hJ] at h
  | some J =>
    simp only [hJ, decide_eq_true_eq] at h
    have hm := ieval_sound k box env hbox e J hJ
    have h' : (J.hi : ℝ) < 0 := by exact_mod_cast h
    exact lt_of_le_of_lt hm.2 h'

lemma gtOK_sound {k : ℕ} {e : E} {box : ℕ → Iv} {M : ℚ} (h : gtOK k e box M = true) (env : ℕ → ℝ)
    (hbox : ∀ i, Iv.mem (env i) (box i)) : (M : ℝ) < e.eval env := by
  unfold gtOK at h
  cases hJ : e.ieval k box with
  | none => simp [hJ] at h
  | some J =>
    simp only [hJ, decide_eq_true_eq] at h
    have hm := ieval_sound k box env hbox e J hJ
    have h' : (M : ℝ) < (J.lo : ℝ) := by exact_mod_cast h
    exact lt_of_lt_of_le h' hm.1

/-- bisection tree: `ok` = both slacks certified on the box, `skip` = box outside the region, `node` = 4 quarters -/
inductive T where
  | ok : T
  | skip : T
  | node : T → T → T → T → T

def bx (x0 x1 y0 y1 : ℚ) : ℕ → Iv := fun i => if i = 0 then ⟨x0, x1⟩ else if i = 1 then ⟨y0, y1⟩ else ⟨0, 1⟩

def skipOK (k : ℕ) (sk : List (E × ℚ)) (box : ℕ → Iv) : Bool := sk.any (fun q => gtOK k q.1 box q.2)

def chk (k : ℕ) (SP SM : E) (sk : List (E × ℚ)) : T → ℚ → ℚ → ℚ → ℚ → Bool
  | .ok, x0, x1, y0, y1 => posOK k SP (bx x0 x1 y0 y1) && negOK k SM (bx x0 x1 y0 y1)
  | .skip, x0, x1, y0, y1 => skipOK k sk (bx x0 x1 y0 y1)
  | .node a b c d, x0, x1, y0, y1 =>
      chk k SP SM sk a x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
      chk k SP SM sk b ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
      chk k SP SM sk c x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
      chk k SP SM sk d ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1

def env3 (x y t : ℝ) : ℕ → ℝ := fun i => if i = 0 then x else if i = 1 then y else t

lemma env3_0 (x y t : ℝ) : env3 x y t 0 = x := rfl
lemma env3_1 (x y t : ℝ) : env3 x y t 1 = y := rfl
lemma env3_2 (x y t : ℝ) : env3 x y t 2 = t := rfl

lemma bx_mem {x0 x1 y0 y1 : ℚ} {x y t : ℝ} (hx0 : (x0 : ℝ) ≤ x) (hx1 : x ≤ x1) (hy0 : (y0 : ℝ) ≤ y) (hy1 : y ≤ y1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∀ i, Iv.mem (env3 x y t i) (bx x0 x1 y0 y1 i) := by
  intro i
  unfold env3 bx Iv.mem
  by_cases h0 : i = 0
  · simp only [if_pos h0]; exact ⟨hx0, hx1⟩
  · by_cases h1 : i = 1
    · simp only [if_neg h0, if_pos h1]; exact ⟨hy0, hy1⟩
    · simp only [if_neg h0, if_neg h1]; push_cast; exact ⟨ht0, ht1⟩

theorem chk_sound (k : ℕ) (SP SM : E) (sk : List (E × ℚ)) :
    ∀ (T0 : T) (x0 x1 y0 y1 : ℚ), chk k SP SM sk T0 x0 x1 y0 y1 = true →
      ∀ x y t : ℝ, (x0 : ℝ) ≤ x → x ≤ x1 → (y0 : ℝ) ≤ y → y ≤ y1 → 0 ≤ t → t ≤ 1 →
        (∀ q ∈ sk, q.1.eval (env3 x y t) ≤ q.2) → 0 < SP.eval (env3 x y t) ∧ SM.eval (env3 x y t) < 0 := by
  intro T0
  induction T0 with
  | ok =>
    intro x0 x1 y0 y1 h x y t hx0 hx1 hy0 hy1 ht0 ht1 _
    simp only [chk, Bool.and_eq_true] at h
    have hb := bx_mem hx0 hx1 hy0 hy1 ht0 ht1
    exact ⟨posOK_sound h.1 _ hb, negOK_sound h.2 _ hb⟩
  | skip =>
    intro x0 x1 y0 y1 h x y t hx0 hx1 hy0 hy1 ht0 ht1 hsk
    simp only [chk, skipOK, List.any_eq_true] at h
    obtain ⟨q, hq, hg⟩ := h
    have hb := bx_mem hx0 hx1 hy0 hy1 ht0 ht1
    have h1 := gtOK_sound hg _ hb
    have h2 := hsk q hq
    exact absurd h2 (not_le.mpr h1)
  | node a b c d iha ihb ihc ihd =>
    intro x0 x1 y0 y1 h x y t hx0 hx1 hy0 hy1 ht0 ht1 hsk
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    rcases le_total x (((x0 + x1) / 2 : ℚ) : ℝ) with hx | hx <;>
    rcases le_total y (((y0 + y1) / 2 : ℚ) : ℝ) with hy | hy
    · exact iha _ _ _ _ ha x y t hx0 hx hy0 hy ht0 ht1 hsk
    · exact ihc _ _ _ _ hc x y t hx0 hx hy hy1 ht0 ht1 hsk
    · exact ihb _ _ _ _ hb x y t hx hx1 hy0 hy ht0 ht1 hsk
    · exact ihd _ _ _ _ hd x y t hx hx1 hy hy1 ht0 ht1 hsk

/-! ### the expressions (mirrored exactly by r13/slack/slackcert.py) -/

def eA : E := .const (2 / 25)
-- region I: 0 = p, 1 = R, 2 = t
def c1 : E := .sqrt (.add (.const 1) (.mul (.pow (.var 1) 2) (.var 0)))
def s1 : E := .sqrt (.sub (.const 1) (.var 0))
def n1 : E := .div (.sub (.const 1) (.mul (.pow (.var 1) 2) (.sub (.const 1) (.var 0)))) (.add c1 (.var 1))
def d1 : E := .div (.mul (.var 0) n1) (.const 4)
def dg1 : E := .mul d1 (.sub (.div (.mul (.var 1) (.var 0)) (.const 2)) (.mul c1 (.sub (.const 1) (.var 0))))
def e1 : E := .mul (.mul (.var 2) eA) s1
def eh1 : E := .mul e1 (.div (.mul (.var 0) c1) (.const 2))
def SP1 : E := .sub (.sub (.sub eA (.pow (.add d1 e1) 2)) dg1) eh1
def SM1 : E := .add (.sub (.sub (.const (-(2 / 25))) (.pow (.sub d1 e1) 2)) dg1) eh1
def KAP2 : E := .mul (.pow (.var 1) 2) (.sub (.const 1) (.var 0))
def A2 : E := .mul (.pow (.var 1) 2) (.var 0)
-- region II: 0 = b, 1 = κ, 2 = t
def omk : E := .sub (.const 1) (.pow (.var 1) 2)
def Rc : E := .sqrt (.sub (.const 1) (.mul (.pow (.var 0) 2) omk))
def p2 : E := .div (.sub (.const 1) (.pow (.var 0) 2)) (.pow Rc 2)
def nc : E := .div omk (.add (.const 1) Rc)
def d2 : E := .div (.mul (.mul p2 nc) (.var 0)) (.const 4)
def dg2 : E := .mul (.div (.mul p2 nc) (.const 8)) (.sub (.mul p2 Rc) (.mul (.const 2) (.sub (.const 1) p2)))
def e2 : E := .div (.mul (.mul (.mul (.var 2) eA) (.var 1)) (.var 0)) Rc
def eh2 : E := .div (.mul (.mul (.mul (.var 2) eA) (.var 1)) p2) (.mul (.const 2) Rc)
def SP2 : E := .sub (.sub (.sub eA (.pow (.add d2 e2) 2)) dg2) eh2
def SM2 : E := .add (.sub (.sub (.const (-(2 / 25))) (.pow (.sub d2 e2) 2)) dg2) eh2

/-! ### real values of the expressions -/

section evals
variable (x y t : ℝ)

lemma eA_ev : eA.eval (env3 x y t) = 2 / 25 := by simp only [eA, E.eval]; push_cast; ring
lemma c1_ev : c1.eval (env3 x y t) = Real.sqrt (1 + y ^ 2 * x) := by
  simp only [c1, E.eval, env3_0, env3_1]; push_cast; ring_nf
lemma s1_ev : s1.eval (env3 x y t) = Real.sqrt (1 - x) := by simp only [s1, E.eval, env3_0]; push_cast; ring_nf
lemma n1_ev : n1.eval (env3 x y t) = (1 - y ^ 2 * (1 - x)) / (Real.sqrt (1 + y ^ 2 * x) + y) := by
  simp only [n1, E.eval, c1_ev, env3_0, env3_1]; push_cast; ring_nf
lemma d1_ev : d1.eval (env3 x y t) = x * ((1 - y ^ 2 * (1 - x)) / (Real.sqrt (1 + y ^ 2 * x) + y)) / 4 := by
  simp only [d1, E.eval, n1_ev, env3_0]; push_cast; ring_nf
lemma KAP2_ev : KAP2.eval (env3 x y t) = y ^ 2 * (1 - x) := by simp only [KAP2, E.eval, env3_0, env3_1]; push_cast; ring
lemma A2_ev : A2.eval (env3 x y t) = y ^ 2 * x := by simp only [A2, E.eval, env3_0, env3_1]

end evals

/-! ### region I bridge -/

lemma bridge1 {a κ e R p t : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hRdef : R = Real.sqrt (a ^ 2 + κ ^ 2))
    (hp : p = a ^ 2 / R ^ 2) (ht : t = e * R / (2 / 25 * κ)) :
    SP1.eval (env3 p R t) = SPf a κ e ∧ SM1.eval (env3 p R t) = SMf a κ e := by
  have hD : 0 < a ^ 2 + κ ^ 2 := by positivity
  have hR : 0 < R := by rw [hRdef]; exact Real.sqrt_pos.mpr hD
  have hR2 : R ^ 2 = a ^ 2 + κ ^ 2 := by rw [hRdef]; exact Real.sq_sqrt hD.le
  set c := Real.sqrt (1 + a ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hRp : R ^ 2 * p = a ^ 2 := by rw [hp]; field_simp
  have hq : 1 - p = κ ^ 2 / R ^ 2 := by rw [hp, hR2]; field_simp; ring
  have hRq : R ^ 2 * (1 - p) = κ ^ 2 := by rw [hq]; field_simp
  have hs : Real.sqrt (1 - p) = κ / R := by rw [hq, ← div_pow, Real.sqrt_sq (div_nonneg hκ.le hR.le)]
  have hc' : Real.sqrt (1 + R ^ 2 * p) = c := by rw [hRp]
  have hn : (1 - R ^ 2 * (1 - p)) / (c + R) = c - R := by
    rw [hRq, div_eq_iff (by positivity)]; linear_combination -hc2 + hR2
  -- the four pieces
  have ed : d1.eval (env3 p R t) = dA a κ := by
    rw [d1_ev, hc', hn]; unfold dA; rw [← hcdef, ← hRdef, ← hR2, hp]; field_simp
  have eg : (R * p / 2 - c * (1 - p)) = gA a κ := by
    unfold gA; rw [← hcdef, ← hRdef, ← hR2, hq, hp]; field_simp
  have ee : e1.eval (env3 p R t) = e := by
    simp only [e1, E.eval, eA_ev, s1_ev, env3_2]; rw [hs, ht]; field_simp
  have eh : p * c / 2 = hA a κ := by
    unfold hA; rw [← hcdef, ← hR2, hp]; field_simp
  have edg : dg1.eval (env3 p R t) = dA a κ * gA a κ := by
    simp only [dg1, E.eval, c1_ev, env3_0, env3_1]
    rw [ed, hc', ← eg]; push_cast; ring
  have eeh : eh1.eval (env3 p R t) = e * hA a κ := by
    simp only [eh1, E.eval, c1_ev, env3_0]; rw [ee, hc', ← eh]; push_cast; ring
  constructor
  · simp only [SP1, E.eval]; rw [eA_ev, ed, ee, edg, eeh]; unfold SPf; ring
  · simp only [SM1, E.eval]; rw [ed, ee, edg, eeh]; unfold SMf; push_cast; ring

/-! ### region II bridge -/

lemma bridge2 {a κ e b t : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hb : b = 1 / Real.sqrt (1 + a ^ 2))
    (ht : t = e * Real.sqrt (a ^ 2 + κ ^ 2) / (2 / 25 * κ)) :
    SP2.eval (env3 b κ t) = SPf a κ e ∧ SM2.eval (env3 b κ t) = SMf a κ e := by
  have hD : 0 < a ^ 2 + κ ^ 2 := by positivity
  set R := Real.sqrt (a ^ 2 + κ ^ 2) with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr hD
  have hR2 : R ^ 2 = a ^ 2 + κ ^ 2 := Real.sq_sqrt hD.le
  set c := Real.sqrt (1 + a ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hbc : b * c = 1 := by rw [hb]; field_simp
  have hn : (1 - κ ^ 2) / (c + R) = c - R := by
    rw [div_eq_iff (by positivity)]; linear_combination -hc2 + hR2
  -- Rc = R / c
  have hRc : Rc.eval (env3 b κ t) = R / c := by
    simp only [Rc, omk, E.eval, env3_0, env3_1]; push_cast
    have h1 : 1 - b ^ 2 * (1 - κ ^ 2) = (R / c) ^ 2 := by
      rw [hb, div_pow, div_pow, one_pow, hc2, hR2]; field_simp; ring
    rw [h1, Real.sqrt_sq (div_nonneg hR.le hcpos.le)]
  have hp2 : p2.eval (env3 b κ t) = a ^ 2 / R ^ 2 := by
    simp only [p2, E.eval, env3_0]; rw [hRc]; push_cast
    rw [hb, div_pow, div_pow, one_pow, hc2]; field_simp; ring
  have hnc : nc.eval (env3 b κ t) = c * (c - R) := by
    simp only [nc, omk, E.eval, env3_1]; rw [hRc]; push_cast
    rw [← hn]; field_simp
  have ed : d2.eval (env3 b κ t) = dA a κ := by
    simp only [d2, E.eval, env3_0]; rw [hp2, hnc]; push_cast
    unfold dA; rw [← hcdef, ← hRdef, ← hR2, hb]; field_simp
  have edg : dg2.eval (env3 b κ t) = dA a κ * gA a κ := by
    simp only [dg2, E.eval]; rw [hp2, hnc, hRc]; push_cast
    unfold dA gA; rw [← hcdef, ← hRdef, ← hR2]; field_simp
    linear_combination (16 * c * (R - c)) * hR2
  have ee : e2.eval (env3 b κ t) = e := by
    simp only [e2, E.eval, eA_ev, env3_0, env3_1, env3_2]; rw [hRc, ht, hb]; field_simp
  have eeh : eh2.eval (env3 b κ t) = e * hA a κ := by
    simp only [eh2, E.eval, eA_ev, env3_1, env3_2]; rw [hRc, hp2, ht]
    unfold hA; rw [← hcdef, ← hR2]; push_cast; field_simp
  constructor
  · simp only [SP2, E.eval]; rw [eA_ev, ed, ee, edg, eeh]; unfold SPf; ring
  · simp only [SM2, E.eval]; rw [ed, ee, edg, eeh]; unfold SMf; push_cast; ring

def tree1 : T := (.node (.node (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) .ok .ok) .ok .ok) (.node .ok .ok .skip .skip) (.node .ok .ok .ok .ok)) (.node (.node (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) .ok .ok) (.node .ok .ok .ok .ok) .ok .ok) (.node (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok)) (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))) (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) (.node .ok .ok .ok .ok) (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)))) (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))) .ok (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))))) .skip (.node (.node .ok .ok .skip .ok) (.node .ok (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))) .ok (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)))) .skip (.node (.node .skip .ok .skip .ok) (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok)) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))) (.node .skip .ok .skip .skip) (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .ok .ok .ok))) .ok (.node .ok (.node .ok (.node .ok .ok .ok .ok) .ok (.node .ok .skip .skip .skip)) .ok .skip)))))

def tree2 : T := (.node (.node .ok .ok (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok)) (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok (.node .ok .ok .ok .ok)) (.node .ok .ok .ok .ok) (.node .ok (.node .ok .ok .ok .ok) .ok .ok)) (.node .ok (.node .ok .ok .ok .ok) .ok .ok) (.node (.node .ok .ok .ok .ok) (.node .ok .ok .ok .ok) .ok .ok))

set_option maxRecDepth 100000 in
theorem cert1 : chk 30 SP1 SM1 [(KAP2, 1), (A2, 9)] tree1 0 1 0 (317/100) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert2 : chk 30 SP2 SM2 [] tree2 0 (8/25) 0 1 = true := by
  decide +kernel

theorem slack_holds : Slack := by
  intro a κ e ha hκ hκ1 he heκ _
  set R := Real.sqrt (a ^ 2 + κ ^ 2) with hRdef
  have hD : 0 < a ^ 2 + κ ^ 2 := by positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hD
  have hR2 : R ^ 2 = a ^ 2 + κ ^ 2 := Real.sq_sqrt hD.le
  let t := e * R / (2 / 25 * κ)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 heκ
  by_cases ha9 : a ^ 2 ≤ 9
  · let p := a ^ 2 / R ^ 2
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by rw [hR2]; linarith [sq_nonneg κ])
    have hRp : R ^ 2 * p = a ^ 2 := by dsimp [p]; field_simp
    have hRq : R ^ 2 * (1 - p) = κ ^ 2 := by linarith
    have hk2 : κ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ1.le)]
    have hRmax : R ≤ 317 / 100 := by
      rw [hRdef, Real.sqrt_le_iff]
      constructor <;> nlinarith
    have hs : ∀ q ∈ ([(KAP2, 1), (A2, 9)] : List (E × ℚ)),
        q.1.eval (env3 p R t) ≤ q.2 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simpa only [KAP2_ev, hRq, Rat.cast_one] using hk2
      · simpa only [A2_ev, hRp, Rat.cast_ofNat] using ha9
    have H := chk_sound 30 SP1 SM1 [(KAP2, 1), (A2, 9)] tree1 0 1 0 (317/100)
      cert1 p R t (by simpa using hp0) (by simpa using hp1) (by simpa using hR.le)
      (by convert hRmax using 1 <;> norm_num) ht0 ht1 hs
    obtain ⟨hp, hm⟩ := bridge1 ha hκ hRdef (show p = a ^ 2 / R ^ 2 from rfl)
      (show t = e * R / (2 / 25 * κ) from rfl)
    rwa [hp, hm] at H
  · let b := 1 / Real.sqrt (1 + a ^ 2)
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hc : 0 < Real.sqrt (1 + a ^ 2) := by positivity
    have hcL : (25 / 8 : ℝ) < Real.sqrt (1 + a ^ 2) :=
      (Real.lt_sqrt (by norm_num)).2 (by push_neg at ha9; nlinarith)
    have hb1 : b ≤ 8 / 25 := (div_le_iff₀ hc).2 (by linarith)
    have H := chk_sound 30 SP2 SM2 [] tree2 0 (8/25) 0 1
      cert2 b κ t (by simpa using hb0) (by convert hb1 using 1 <;> norm_num)
      (by simpa using hκ.le) (by simpa using hκ1.le) ht0 ht1 (by simp)
    obtain ⟨hp, hm⟩ := bridge2 ha hκ
      (show b = 1 / Real.sqrt (1 + a ^ 2) from rfl)
      (show t = e * Real.sqrt (a ^ 2 + κ ^ 2) / (2 / 25 * κ) from rfl)
    rwa [hp, hm] at H

theorem kh3 : KH3 := kh3_of_slack slack_holds
end WDB234L3

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1.H3 := WDB234L3.kh3
