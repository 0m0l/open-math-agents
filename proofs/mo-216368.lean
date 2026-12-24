import OMAStatements.S_mo_216368
import Mathlib

-- Problem: mo-216368
-- Upstream: https://mathoverflow.net/questions/216368
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Matrix


namespace OMA.Aux_mo_216368
open OMA.S_mo_216368
abbrev V (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}
def E (n : ℕ) : V n := Pi.single 0 1

lemma qe : minkowskiForm n (E n) = 1 := by
  simp [minkowskiForm, E]

lemma ce : IsLorentzCone n (E n) := ⟨by simp [E], by rw [qe]; norm_num⟩

lemma shift (x : V n) (t : ℝ) :
    minkowskiForm n (x + t • E n) = minkowskiForm n x + 2 * t * x 0 + t^2 := by
  simp [minkowskiForm, E]
  ring

lemma qsm (x : V n) (t : ℝ) :
    minkowskiForm n (t • x) = t^2 * minkowskiForm n x := by
  simp [minkowskiForm, mul_pow, mul_sub, Finset.mul_sum]

lemma qneg (x : V n) : minkowskiForm n (-x) = minkowskiForm n x := by
  simp [minkowskiForm]

lemma timeNe (x : V n) (h : 0 < minkowskiForm n x) : x 0 ≠ 0 := by
  intro e
  unfold minkowskiForm at h
  rw [e, zero_pow (by decide : 2 ≠ 0)] at h
  exact (not_lt.mpr (sub_nonpos.mpr (by positivity))) h

lemma boundary (T : V n ≃ₗ[ℝ] V n)
    (h : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x))
    (x : V n) (hx : minkowskiForm n x = 0) (hp : 0 ≤ x 0) :
    minkowskiForm n (T x) = 0 := by
  have hc (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : IsLorentzCone n (T x + t • T (E n)) := by
    rw [← map_smul, ← map_add]
    apply (h _).mp
    change 0 < t at ht
    constructor
    · simp [E]; linarith
    rw [shift, hx]
    positivity
  have ht : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have a := le_on_closure (fun t ht => (hc t ht).1.le) continuousOn_const
    (by fun_prop) ht
  have b := le_on_closure (fun t ht => (hc t ht).2.le) continuousOn_const
    (by unfold minkowskiForm; fun_prop) ht
  simp only [zero_smul, add_zero] at a b
  refine le_antisymm (le_of_not_gt fun p => ?_) b
  have r := ((h x).mpr ⟨lt_of_le_of_ne a (timeNe _ p).symm, p⟩).2
  exact (ne_of_gt r) hx

lemma expandQ (x y : V n) (t : ℝ) :
    minkowskiForm n (x + t • y) = minkowskiForm n x +
      t * (2 * x 0 * y 0 - ∑ i : Fin n, 2 * x i.succ * y i.succ) +
      t^2 * minkowskiForm n y := by
  have p (a b : ℝ) : (a + t*b)^2 = a^2 + t*(2*a*b) + t^2*b^2 := by ring
  simp only [minkowskiForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma scaleQ (T : V n ≃ₗ[ℝ] V n)
    (h : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (x : V n) :
    minkowskiForm n (T x) = minkowskiForm n (T (E n)) * minkowskiForm n x := by
  let s := ∑ i : Fin n, (x i.succ)^2
  have hs : 0 ≤ s := by unfold s; positivity
  rcases hs.eq_or_lt with hz | hp
  · have he : x = x 0 • E n := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [E]
      have t : (x j.succ)^2 ≤ s := Finset.single_le_sum
        (f := fun i : Fin n => (x i.succ)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      simp [E]
      nlinarith
    conv => lhs; rw [he, map_smul, qsm]
    conv => rhs; arg 2; rw [he, qsm, qe]
    ring
  let r := Real.sqrt s
  have hr : r^2 = s := Real.sq_sqrt hs
  have rp : 0 < r := Real.sqrt_pos.mpr hp
  have hx : minkowskiForm n x = (x 0)^2 - s := rfl
  have a := boundary T h (x + (r - x 0) • E n)
    (by rw [shift, hx]; nlinarith) (by simp [E]; linarith)
  have b := boundary T h (-(x + (-r - x 0) • E n))
    (by rw [qneg, shift, hx]; nlinarith) (by simp [E]; linarith)
  rw [map_neg, qneg] at b
  rw [map_add, map_smul, expandQ] at a b
  rw [hx, ← hr]
  apply mul_left_cancel₀ rp.ne'
  linear_combination (r + x 0) / 2 * a + (r - x 0) / 2 * b

lemma oriented (T : V n ≃ₗ[ℝ] V n) (c : ℝ) (hc : 0 < c)
    (hq : ∀ x, minkowskiForm n (T x) = c * minkowskiForm n x)
    (he : 0 < T (E n) 0) (x : V n) (hx : IsLorentzCone n x) :
    IsLorentzCone n (T x) := by
  refine ⟨?_, by rw [hq]; exact mul_pos hc hx.2⟩
  by_contra! h
  let t := -(T x 0) / T (E n) 0
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr h) he.le
  have p : 0 < minkowskiForm n (T (x + t • E n)) := by
    rw [hq, shift]
    obtain ⟨ha,hb⟩ := hx
    positivity
  apply timeNe _ p
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show t * T (E n) 0 = -T x 0 from div_mul_cancel₀ _ he.ne', add_neg_cancel]

lemma lorentz (n : ℕ) (T : V n ≃ₗ[ℝ] V n) :
    (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
      ∃! p : ℝ × (V n ≃ₗ[ℝ] V n), 0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧
        ∀ x, T x = p.1 • p.2 x := by
  constructor
  · intro h
    have hc := (h _).mp (ce (n := n))
    let r := Real.sqrt (minkowskiForm n (T (E n)))
    have hr : 0 < r := Real.sqrt_pos.mpr hc.2
    have hs : r^2 = minkowskiForm n (T (E n)) := Real.sq_sqrt hc.2.le
    let L : V n ≃ₗ[ℝ] V n :=
      { toFun := fun x => r⁻¹ • T x
        invFun := fun x => T.symm (r • x)
        left_inv := fun x => by simp [smul_smul, hr.ne']
        right_inv := fun x => by simp [smul_smul, hr.ne']
        map_add' := fun x y => by simp [smul_add]
        map_smul' := fun a x => by simp [smul_comm r⁻¹ a] }
    refine ⟨(r,L), ⟨hr, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro x
      change minkowskiForm n (r⁻¹ • T x) = _
      rw [qsm, scaleQ T h, ← hs, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    · exact mul_pos (inv_pos.mpr hr) hc.1
    · intro x
      change T x = r • r⁻¹ • T x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rintro ⟨s,K⟩ ⟨hp,hK,he⟩
    change 0 < s at hp
    change ∀ x, T x = s • K x at he
    have eq : s = r := by
      rw [he, qsm, hK.1, qe] at hs
      nlinarith
    subst s
    congr 1
    apply LinearEquiv.ext
    intro x
    change K x = r⁻¹ • T x
    rw [he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rintro ⟨⟨r,L⟩,⟨hr,hL,he⟩,_⟩
  change 0 < r at hr
  change ∀ x, T x = r • L x at he
  have hp : 0 < r^2 := by positivity
  have hq (x) : minkowskiForm n (T x) = r^2 * minkowskiForm n x := by
    rw [he, qsm, hL.1]
  have ht : 0 < T (E n) 0 := by rw [he]; exact mul_pos hr hL.2
  intro x
  refine ⟨oriented T _ hp hq ht x, fun hx => ?_⟩
  have p := hx.2
  rw [hq] at p
  have q := pos_of_mul_pos_right p hp.le
  refine ⟨?_, q⟩
  by_contra! e
  have t := (oriented T _ hp hq ht (-x)
    ⟨by rw [Pi.neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne e (timeNe _ q)),
      by rwa [qneg]⟩).1
  rw [map_neg, Pi.neg_apply] at t
  exact (not_lt.mpr hx.1.le) (neg_pos.mp t)
end OMA.Aux_mo_216368
namespace OMA.Aux_mo_216368
variable {n : ℕ} {R : Type} [Ring R] [StarRing R]
def P (f : R →+ ℝ) (X : (Matrix (Fin n) (Fin n) R)) := X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → 0 < f (star v ⬝ᵥ X *ᵥ v)

lemma forward (f : R →+ ℝ) (g : (Matrix (Fin n) (Fin n) R)ˣ) (X : (Matrix (Fin n) (Fin n) R)) (h : P f X) :
    P f (g.val * X * g.valᴴ) := by
  constructor
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.1.eq, mul_assoc]
  intro v hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hi : IsUnit g.valᴴ := ⟨⟨g.valᴴ, (↑g⁻¹ : (Matrix (Fin n) (Fin n) R))ᴴ, by rw [← conjTranspose_mul]; simp,
    by rw [← conjTranspose_mul]; simp⟩, rfl⟩
  have t := h.2 (g.valᴴ *ᵥ v) (fun e => hv (mulVec_injective_of_isUnit hi (by simpa using e)))
  rwa [star_mulVec, conjTranspose_conjTranspose] at t

lemma equivP (f : R →+ ℝ) (g : (Matrix (Fin n) (Fin n) R)ˣ) (X : (Matrix (Fin n) (Fin n) R)) :
    P f X ↔ P f (g.val * X * g.valᴴ) := by
  refine ⟨forward f g X, fun h => ?_⟩
  have t := forward f g⁻¹ _ h
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, ← conjTranspose_mul,
    Units.inv_mul, conjTranspose_one, mul_one] at t
  exact t

lemma test (f : R →+ ℝ) (hf : ∀ a, a ≠ 0 → 0 < f (star a * a)) (v : Fin n → R) :
    P f (1 + vecMulVec v (star v)) := by
  constructor
  · unfold IsHermitian
    simp
  intro w hw
  rw [add_mulVec, one_mulVec, dotProduct_add, map_add]
  apply add_pos_of_pos_of_nonneg
  · unfold dotProduct
    rw [map_sum]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, hf _ hi⟩
    by_cases hj : w j = 0
    · simp [hj]
    exact (hf _ hj).le
  · rw [vecMulVec_mulVec, dotProduct_smul]
    change 0 ≤ f ((star w ⬝ᵥ v) * (star v ⬝ᵥ w))
    rw [star_dotProduct w v]
    by_cases e : star v ⬝ᵥ w = 0
    · simp [e]
    exact (hf _ e).le

lemma kernel (f : R →+ ℝ) (hf : ∀ a, a ≠ 0 → 0 < f (star a * a))
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (b : Bool)
    (h : ∀ X, P f X → g.val * X * g.valᴴ = if b then Xᵀ else X) :
    ∃ d : Fin n → R, g.val = diagonal d ∧ (∀ i, d i * star (d i) = 1) ∧
      ∀ i j, i ≠ j → ∀ a, d i * a = (if b then star a else a) * d j := by
  have ho : g.val * g.valᴴ = 1 := by
    have e := h _ (test f hf (0 : Fin n → R))
    simpa using e
  have hi : g.valᴴ * g.val = 1 := by
    have e := congrArg (fun A => (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * A) ho
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_one] at e
    rw [e, Units.inv_mul]
  have comm (v : Fin n → R) :
      g.val * vecMulVec v (star v) =
      (if b then (vecMulVec v (star v))ᵀ else vecMulVec v (star v)) * g.val := by
    have e := congrArg (fun A => A * g.val) (h _ (test f hf v))
    cases b <;> simp [mul_assoc, hi, mul_add, add_mul] at e ⊢ <;> exact e
  let d := fun i => g.val i i
  have hd : g.val = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [d]
    have e := congrFun (congrFun (comm (Pi.single j 1)) i) j
    rw [mul_vecMulVec] at e
    cases b <;> simp [mulVec_single, vecMulVec_apply, hij,
      Pi.single_apply, Matrix.col, Matrix.mul_apply] at e
    all_goals simpa [hij] using e
  refine ⟨d, hd, ?_, ?_⟩
  · rw [hd, diagonal_conjTranspose, diagonal_mul_diagonal] at ho
    intro i
    simpa using congrFun (congrFun ho i) i
  intro i j hij a
  have e := comm (Pi.single i a + Pi.single j 1)
  rw [hd] at e
  have t := congrFun (congrFun e i) j
  rw [diagonal_mul, mul_diagonal] at t
  cases b <;> simpa [vecMulVec_apply, Pi.single_apply, hij, Ne.symm hij] using t

lemma scalar (f : R →+ ℝ) (hf : ∀ a, a ≠ 0 → 0 < f (star a * a))
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (b : Bool)
    (h : ∀ X, P f X → g.val * X * g.valᴴ = if b then Xᵀ else X) :
    ∃ u : R, g.val = diagonal (fun _ => u) ∧ u * star u = 1 ∧
      (2 ≤ n → ∀ a, u * a = (if b then star a else a) * u) := by
  obtain ⟨d,hd,hu,hc⟩ := kernel f hf g b h
  cases n with
  | zero =>
    refine ⟨1, ?_, by simp, by omega⟩
    ext i; exact Fin.elim0 i
  | succ n =>
    have eq (j) : d 0 = d j := by
      by_cases hj : 0 = j
      · rw [hj]
      simpa using hc 0 j hj 1
    refine ⟨d 0, hd.trans (congrArg diagonal (funext fun j => (eq j).symm)), hu _, ?_⟩
    intro hn a
    let j : Fin (n+1) := ⟨1, by omega⟩
    have t := hc 0 j (by simp [j, Fin.ext_iff]) a
    rwa [← eq j] at t

def fr : ℝ →+ ℝ := AddMonoidHom.id _
def fc : ℂ →+ ℝ := Complex.reAddGroupHom
def fq : Quaternion ℝ →+ ℝ where
  toFun x := x.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma hr (a : ℝ) (h : a ≠ 0) : 0 < fr (star a * a) := by
  exact mul_self_pos.mpr h

lemma hc (a : ℂ) (h : a ≠ 0) : 0 < fc (star a * a) := by
  change 0 < (star a * a).re
  simpa [Complex.mul_re, Complex.normSq_apply] using Complex.normSq_pos.mpr h

lemma hq (a : Quaternion ℝ) (h : a ≠ 0) : 0 < fq (star a * a) := by
  rw [Quaternion.star_mul_self]
  exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp h))

lemma realP (X : Matrix (Fin n) (Fin n) ℝ) : X.PosDef ↔ P fr X := by
  rw [posDef_iff_dotProduct_mulVec]
  exact ⟨fun h => ⟨h.1, fun _ hv => h.2 hv⟩, fun h => ⟨h.1, fun {v} => h.2 v⟩⟩

lemma transP (X : Matrix (Fin n) (Fin n) ℂ) (h : P fc X) : P fc Xᵀ := by
  refine ⟨h.1.transpose, fun v hv => ?_⟩
  have t := h.2 (star v) (by simpa using hv)
  rw [star_star, dotProduct_mulVec, dotProduct_comm] at t
  rwa [mulVec_transpose]

lemma signs (g : (Matrix (Fin n) (Fin n) R)ˣ) (u : R)
    (hd : g.val = diagonal (fun _ => u)) (hu : u * star u = 1)
    [NoZeroDivisors R] (hs : star u = u) : g = 1 ∨ g = -1 := by
  rw [hs] at hu
  have t : (u - 1) * (u + 1) = 0 := by rw [mul_add, sub_mul, hu]; abel_nf; simp
  rcases mul_eq_zero.mp t with h | h
  · left; apply Units.ext; rw [hd, sub_eq_zero.mp h]; rfl
  · right; apply Units.ext
    rw [hd, eq_neg_of_add_eq_zero_left h]
    simp [← diagonal_neg]

lemma central (u : Quaternion ℝ) (h : ∀ a, u * a = a * u) : star u = u := by
  have a := h ⟨0,1,0,0⟩
  have b := h ⟨0,0,1,0⟩
  have c := congrArg (fun x : Quaternion ℝ => x.imJ) a
  have d := congrArg (fun x : Quaternion ℝ => x.imK) a
  have e := congrArg (fun x : Quaternion ℝ => x.imK) b
  have ck := (Quaternion.imJ_mul u ⟨0,1,0,0⟩).symm.trans (c.trans (Quaternion.imJ_mul _ u))
  have dj := (Quaternion.imK_mul u ⟨0,1,0,0⟩).symm.trans (d.trans (Quaternion.imK_mul _ u))
  have ei := (Quaternion.imK_mul u ⟨0,0,1,0⟩).symm.trans (e.trans (Quaternion.imK_mul _ u))
  simp at ck dj ei
  ext <;> simp <;> linarith

lemma cdiag (u : ℂ) (hu : Complex.normSq u = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    (u • (1 : Matrix (Fin n) (Fin n) ℂ)) * X * (u • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = X := by
  have t : u * star u = 1 := by simp [Complex.mul_conj, hu]
  rw [conjTranspose_smul, conjTranspose_one, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, smul_smul, mul_comm (star u), t, one_smul]
end OMA.Aux_mo_216368
open OMA.Aux_mo_216368 OMA.S_mo_216368

theorem OMA.solution : type_of% @OMA.S_mo_216368.main := by
  refine ⟨lorentz, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro g X
      rw [realP, realP]
      simpa using equivP fr g X
    intro g
    constructor
    · intro h
      obtain ⟨u,hd,hu,_⟩ := scalar fr hr g false (fun X hx => by
        simpa using h X ((realP X).mpr hx))
      exact signs g u hd hu rfl
    rintro (rfl | rfl) X _
    all_goals simp
  · intro n
    refine ⟨equivP fc, ?_, fun X => ⟨transP X, fun h => ?_⟩, ?_⟩
    · intro g
      constructor
      · intro h
        obtain ⟨u,hd,hu,_⟩ := scalar fc hc g false h
        refine ⟨u, ?_, ?_⟩
        · simpa [Complex.mul_conj] using hu
        rw [hd]
        ext i j
        by_cases e : i = j <;> simp [e]
      rintro ⟨u,hu,he⟩ X _
      rw [he, cdiag u hu]
    · simpa [IsHermPosDefC, P, fc] using transP Xᵀ h
    rintro hn ⟨g,h⟩
    obtain ⟨u,_,hu,ht⟩ := scalar fc hc g true h
    have ne : u ≠ 0 := by intro e; simp [e] at hu
    have t := ht hn Complex.I
    simp only [if_true, Complex.star_def, Complex.conj_I, neg_mul, mul_comm Complex.I] at t
    exact (mul_ne_zero ne Complex.I_ne_zero) (by linear_combination t / 2)
  intro n
  refine ⟨equivP fq, ?_⟩
  intro hn g
  constructor
  · intro h
    obtain ⟨u,hd,hu,ht⟩ := scalar fq hq g false h
    exact signs g u hd hu (central u (ht hn))
  rintro (rfl | rfl) X _
  all_goals simp
