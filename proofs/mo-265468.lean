import OMAStatements.S_mo_265468
import Mathlib.Combinatorics.Pigeonhole

/-!
# Signed matrices of rank below the 0.52 power of their order

The balanced tensor construction is due to the contributor of desk note
486844, via the Apache-2.0 project fork at
https://github.com/dtcrb/open-math-agents/blob/a604de7654c41a8f90268063837365eaa3dc9a6e/proofs/mo-265468.lean
and the signed seed idea is from the previous proof on main, credited below.

Here we use a new family of class multiplicities with a closed formula.
The off-diagonal block T is upper triangular with 1 on the diagonal and
−1 everywhere above it except in the top right corner. Its inverse has
exponentially growing entries. We use 192 classes to obtain the stronger
inequality rank^25 < n^13 with signed entries (certified by x^3 = x).
-/

namespace SignedWeave
open Fintype (card)
open OMA.S_mo_265468

section
variable {B J : Type} [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]
variable (p : ℕ) (cl : B → J) (v : J → B → ℝ)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L140-L140 (via LTS Wiki)
private def delta (a b : B) : ℝ := if a=b then 1 else 0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L141-L141 (via LTS Wiki)
private lemma delta_left (a : B) (f : B → ℝ) : (∑ b, delta a b*f b)=f a := by simp [delta,ite_mul]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L142-L142 (via LTS Wiki)
private lemma delta_right (a : B) (f : B → ℝ) : (∑ b, f b*delta b a)=f a := by simp [delta,mul_ite]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L144-L145 (via LTS Wiki)
noncomputable def seed : Matrix (Fin p × B) (Fin p × B) ℝ := fun x y =>
  delta x.2 y.2 - (if x.1<y.1 then v (cl x.2) y.2 else 0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L146-L149 (via LTS Wiki)
noncomputable def leftMat : Matrix (Fin p × B) (B ⊕ (Fin p × J)) ℝ := fun x z =>
  match z with
  | .inl a => delta x.2 a
  | .inr (k,r) => if x.1<k then (if cl x.2=r then -1 else 0) else 0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L150-L153 (via LTS Wiki)
noncomputable def rightMat : Matrix (B ⊕ (Fin p × J)) (Fin p × B) ℝ := fun z y =>
  match z with
  | .inl a => delta a y.2
  | .inr (k,r) => if k=y.1 then v r y.2 else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L155-L166 (via LTS Wiki)
theorem factor : seed p cl v = leftMat p cl * rightMat p v := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change delta a b - (if i < j then v (cl a) b else 0) =
    (∑ z : B, delta a z * delta z b) +
    ∑ z : Fin p × J,
      (if i < z.1 then (if cl a=z.2 then -1 else 0) else 0) *
      (if z.1=j then v z.2 b else 0)
  rw [delta_left,Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hij : i < j <;> simp [hij,ite_mul,sub_eq_add_neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L176-L192 (via LTS Wiki)
omit [Fintype J] [DecidableEq J] in
theorem back (d : ∀ a, v (cl a) a=1)
    (hret : ∀ a, (∑ b, v (cl a) b*v (cl b) a)=1)
    (i j h : Fin p) (a : B) (hji : j < i) :
    (∑ b : B, seed p cl v (j,a) (h,b)*seed p cl v (h,b) (i,a))=0 := by
  by_cases h1 : j < h
  · by_cases h2 : h < i
    · simp only [seed,h1,h2,if_true,sub_mul,mul_sub,Finset.sum_sub_distrib]
      rw [delta_left,delta_left,delta_right,hret]
      simp [delta,d]
    · simp only [seed,h1,h2,if_true,if_false,sub_zero]
      rw [delta_right]
      simp [d,delta]
  · have h2 : h < i := lt_of_le_of_lt (le_of_not_gt h1) hji
    simp only [seed,h1,h2,if_true,if_false,sub_zero]
    rw [delta_left]
    simp [d,delta]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L206-L210 (via LTS Wiki)
private def wt (k p : ℕ) (s : Fin k → Fin p) : Fin (k*p+1) :=
  ⟨∑ i, (s i).val, by
    have h : (∑ i, (s i).val) ≤ ∑ _ : Fin k, p :=
      Finset.sum_le_sum (fun i _ => (s i).isLt.le)
    simpa [Nat.lt_succ_iff] using h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L30-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L39-L53 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L57-L99 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L101-L117 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L119-L128 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L194-L203 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L212-L258 (via LTS Wiki)
/-- Use one fiber of words of equal total weight. A strictly decreasing
coordinate witnesses the two required zeros, and the seed factorization
tensors over all coordinates to give a rank bound. -/
theorem build {B J : Type} [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]
    (cl : B → J) (v : J → B → ℝ) (d : ∀ a, v (cl a) a = 1)
    (ret : ∀ a, (∑ b, v (cl a) b * v (cl b) a) = 1)
    (vs : ∀ j b, (v j b)^3 = v j b) (k p : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Admissible A ∧
      (∀ i j, (A i j)^3 = A i j) ∧ A.rank ≤ (card B + p*card J)^k ∧
      (p^k/(k*p+1))*card B^k ≤ n := by
  classical
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (wt k p)
    (n:=p^k/(k*p+1)) (by simp; exact Nat.mul_div_le _ _)
  let V := {s : Fin k → Fin p // wt k p s = z}
  have count : p^k/(k*p+1) ≤ card V := by simpa [V,Fintype.card_subtype] using hz
  let W := V × (Fin k → B)
  let idx (x : W) (i : Fin k) := (x.1.val i, x.2 i)
  let M := seed p cl v
  let T : Matrix W W ℝ := fun x y => ∏ i, M (idx x i) (idx y i)
  let e := (Fintype.equivFin W).symm
  refine ⟨_, T.submatrix e e, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [Matrix.submatrix_apply]
    simp [T, M, idx, seed, delta]
  · intro i j hne hn
    rw [Matrix.submatrix_mul_equiv T T e e e]
    let x := e i
    let y := e j
    have eq (s : Fin k) (le : y.1.val s ≤ x.1.val s) : x.2 s = y.2 s := by
      by_contra h
      apply hn
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (show M (idx x s) (idx y s) = 0 by simp [M, idx, seed, delta, not_lt.mpr le, h])
    have dec : ∃ s, y.1.val s < x.1.val s := by
      by_contra! h
      have sums (a : V) : (∑ i, (a.val i).val) = z.val := congrArg Fin.val a.property
      have he (s : Fin k) : x.1.val s = y.1.val s := Fin.ext
        ((Finset.sum_eq_sum_iff_of_le (fun i _ => Fin.le_def.mp (h i))).mp
          ((sums x.1).trans (sums y.1).symm) s (Finset.mem_univ s))
      exact e.injective.ne hne (Prod.ext (Subtype.ext (funext he))
        (funext fun s => eq s (he s).ge))
    obtain ⟨s, hs⟩ := dec
    have hab := eq s hs.le
    constructor
    · exact Finset.prod_eq_zero (Finset.mem_univ s)
        (show M (idx y s) (idx x s) = 0 by simp [M, idx, seed, delta, hs, hab, d])
    · change (T * T) y x = 0
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun u _ => ?_
      change (∑ b : Fin k → B, (∏ t, M (idx y t) (u.val t, b t)) *
        (∏ t, M (u.val t, b t) (idx x t))) = 0
      simp only [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (t : Fin k) (a : B) =>
        M (idx y t) (u.val t,a) * M (u.val t,a) (idx x t))]
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      simp only [idx, hab]
      exact back p cl v d ret _ _ _ _ hs
  · have cube (a b : Fin p × B) : (M a b)^3 = M a b := by
      by_cases h : a.1 < b.1 <;> by_cases g : a.2 = b.2 <;>
        simp [M, seed, delta, h, g, d]
      rw [neg_pow, vs]
      ring
    intro i j
    change (∏ s, M (idx (e i) s) (idx (e j) s))^3 = _
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun _ _ => cube _ _)
  · let F := Fin k → B ⊕ (Fin p × J)
    let L : Matrix W F ℝ := fun x a => ∏ i, leftMat p cl (idx x i) (a i)
    let R : Matrix F W ℝ := fun a y => ∏ i, rightMat p v (a i) (idx y i)
    have ht : T = L * R := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [T, M, factor, Matrix.mul_apply, L, R]
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
      rfl
    rw [Matrix.rank_submatrix, ht]
    simpa [F, Fintype.card_fun] using
      (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · simpa [W, Fintype.card_fun] using Nat.mul_le_mul_right (card B ^ k) count

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L268-L268 (via LTS Wiki)
abbrev C := Fin 192

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L270-L273 (via LTS Wiki)
/-- Three groups of 64 classes, of sizes aᵢ = bᵢ+1, bᵢ and cᵢ. -/
def size (j : C) : ℕ :=
  let i := j.val % 64
  let b := (2^(65+i) - 2^(65-i))/3 + (if i = 0 then 2 else 0)
           - 2^i - (if i = 63 then 1 else 0)
  if j.val < 64 then b+1 else if j.val < 128 then b else
    2^(64-i) - (if i = 0 then 2 else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L275-L275 (via LTS Wiki)
abbrev B := (i : C) × Fin (size i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L277-L277 (via LTS Wiki)
def cl (a : B) : C := a.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L281-L289 (via LTS Wiki)
/-- The entrywise product with the transpose has blocks
[I, −I, 0; −I, I, T; 0, Tᵀ, 2I−J]. Its product with size is all ones. -/
def pattern (i j : C) : ℤ :=
  let u := i.val % 64
  let v := j.val % 64
  if i ≤ j then 1 else
  if j.val < 64 then (if i.val < 128 ∧ u = v then -1 else 0) else
  if i.val < 128 then 0 else
  if 128 ≤ j.val then -1 else
  if u = v then 1 else if v < u ∧ ¬(v = 0 ∧ u = 63) then -1 else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L291-L291 (via LTS Wiki)
def val (i : C) (b : B) : ℝ := (pattern i (cl b) : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L295-L298 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L307-L311 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L313-L316 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-265468.lean#L322-L327 (via LTS Wiki)
set_option maxRecDepth 10000 in
theorem counterexample :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Admissible A ∧
      (∀ i j, (A i j)^3 = A i j) ∧ A.rank^25 < n^13 ∧ A.rank^3 < n^2 := by
  have cb : card B = 453709822561251284544045833614186075544 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide +kernel
  have balance : ∀ i : C, ∑ j : C, (size j : ℤ) * (pattern i j * pattern j i) = 1 := by
    decide +kernel
  have ret (a : B) : ∑ b : B, val (cl a) b * val (cl b) a = 1 := by
    rw [Fintype.sum_sigma]
    simp only [val, cl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast balance a.1
  have vs (i : C) (b : B) : (val i b)^3 = val i b := by
    simp only [val, pattern]
    split_ifs <;> norm_num
  obtain ⟨n,A,ha,hv,hr,hn⟩ := build cl val (by simp [cl, val, pattern]) ret vs 512 (2^121)
  have cc : card C = 192 := Fintype.card_fin _
  rw [cb, cc] at hr
  rw [cb] at hn
  refine ⟨n,A,ha,hv,?_,?_⟩
  · exact ((Nat.pow_le_pow_left hr 25).trans_lt (by decide +kernel)).trans_le
      (Nat.pow_le_pow_left hn 13)
  · exact ((Nat.pow_le_pow_left hr 3).trans_lt (by decide +kernel)).trans_le
      (Nat.pow_le_pow_left hn 2)

end SignedWeave

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265468.main) := by
  intro h
  obtain ⟨n,A,ha,_,_,hlt⟩ := SignedWeave.counterexample
  exact (Nat.not_le_of_lt hlt) (h n A ha)
