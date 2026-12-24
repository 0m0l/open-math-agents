import OMAStatements.S_mo_66311
import Mathlib

-- Problem: mo-66311
-- Credit: @mjkang-estrella

/-!
# A counterexample to independence in homogeneous degree

We disprove the first assertion, at a very large finite degree. For partitions
of k the matrix P has entry in row μ and column ν equal to the product, over
parts j of μ, of the sum of the parts of ν dividing j. Newton's recurrence
and Jacobi–Trudi put every Schur character in its row span on a complete
set of class representatives.

Here is the construction of a singular diagonal block of P.

* Keep all partitions containing prescribed lengths dᵢ, with all other lengths
  multiples of these. Force the residual weight in each coordinate, divided
  by dᵢ, to be 0, 1 or 2. Each such coordinate has four possible states.
  After extracting row and column factors the local matrix is htab.
* Use pairs of coordinates. Eliminating two states of the resulting matrix
  A produces K. The three cyclic permutations of 012 inside a tensor cube
  of K give a circulant matrix with first row (25,4,3)/9. Its 66th power
  takes (2,-1,-1) to a vector with all three signs reversed. A recurrence
  lifts this to a strictly sign-reversing vector for a tensor submatrix.
* The elimination still reverses these signs after small positive rational
  perturbations of the auxiliary diagonal blocks. Choose positive rational
  shifts on the other diagonal entries to obtain a kernel vector.
* Implement the rational shifts by extra binary coordinates. Then encode
  all allowed profiles by a single integer weight constraint, using radix
  expansion and one distinguished length per profile. This forces exactly
  the desired diagonal block, including all internal states at level 2.

The cycle and determinant lemmas below adapt parts of the merged reduction
mo-66311.R1 and the fixed-multiset construction in the merged
proof of mo-66311.R1.H2.
-/

/-! ## The local matrices and tensor products -/

namespace OMA.Aux_S_mo_66311
namespace Gadget
open Finset Matrix
noncomputable section
open scoped Classical

-- States 0,1,2,3 stand for the empty profile, one singleton, two singletons and a double.
def lvl : Fin 4 → ℕ := ![0,1,2,2]
def htab : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,1,1,1; 1,2,3,1; 1,4,9,1; 1,2,3,3]
def fst : Fin 5 → Fin 4 := ![0,0,1,3,2]
def snd : Fin 5 → Fin 4 := ![0,1,1,0,0]
/-- Take pairs of local states 00, 01, 11, 30 and 20, in that order. The last two have
the same profile. The low-low submatrix of AI is the inverse of K. -/
def A : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => htab (fst i) (fst j) * htab (snd i) (snd j)
def AI : Matrix (Fin 5) (Fin 5) ℚ :=
  !![13/5,-7/5,2/5,-1/2,-1/10;
    -6/5,9/5,-4/5,0,1/5;
    1/5,-4/5,4/5,0,-1/5;
    -2/5,1/10,-1/10,1/2,-1/10;
    -1/5,3/10,-3/10,0,1/5]
def lo (i : Fin 3) : Fin 5 := ⟨i,by omega⟩
def K : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2/3,2/3,1/3; 2/3,5/3,4/3; 1/2,3/2,5/2]
def C (j : Fin 3) : ℚ := ![25/9,4/9,1/3] j

set_option maxHeartbeats 2000000 in
theorem left_inv : AI * A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem K_inv : K * AI.submatrix lo lo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> decide +kernel

theorem K_C (a b : Fin 3) : ∏ j : Fin 3, K (j+a) (j+b) = C (b-a) := by
  fin_cases a <;> fin_cases b <;> rw [Fin.prod_univ_three] <;> decide +kernel

def tensor (I : Type) [Fintype I] {X Y : Type} (a : Matrix X Y ℚ) :
    Matrix (I → X) (I → Y) ℚ := Matrix.of fun i j => ∏ u, a (i u) (j u)

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]

theorem tensor_mul [Fintype Y] (a : Matrix X Y ℚ) (b : Matrix Y Z ℚ) :
    tensor I (a*b) = tensor I a * tensor I b := by
  ext x z
  simp only [tensor, Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i (y : Y) => a (x i) y * b y (z i))]
  simp only [prod_mul_distrib]

omit [DecidableEq I] in
theorem tensor_one [DecidableEq X] : tensor I (1 : Matrix X X ℚ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensor]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    simp only [tensor,Matrix.of_apply,Matrix.one_apply, if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def low (x : I → Fin 3) : I → Fin 5 := fun i => lo (x i)

omit [Fintype I] [DecidableEq I] in
theorem low_inj : Function.Injective (low (I := I)) := by
  intro x y e
  exact funext fun i => Fin.ext (congrArg (@Fin.val 5) (congrFun e i))

theorem tleft : tensor I AI * tensor I A = 1 := by
  rw [← tensor_mul,left_inv,tensor_one]

theorem tk : tensor I K * (tensor I AI).submatrix low low = 1 := by
  change tensor I K * tensor I (AI.submatrix lo lo) = 1
  rw [← tensor_mul,K_inv,tensor_one]

end
end Gadget
end OMA.Aux_S_mo_66311

/-! ## Exact sign reversal in a tensor power -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset Matrix
noncomputable section
open scoped Classical

/-- Integer recurrence for nine times the circulant matrix. Avoid constructing a matrix
with 3^66 rows by using only the sum of the coordinates modulo three. -/
def tri (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (25*v.1 + 4*v.2.1 + 3*v.2.2, 25*v.2.1 + 4*v.2.2 + 3*v.1, 25*v.2.2 + 4*v.1 + 3*v.2.1)
def init : ℤ × ℤ × ℤ := (2,-1,-1)
def wave : ℕ → ℤ × ℤ × ℤ
  | 0 => init
  | n+1 => tri (wave n)
def get (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![v.1,v.2.1,v.2.2]

set_option maxRecDepth 5000 in
theorem sign : (wave 66).1 < 0 ∧ 0 < (wave 66).2.1 ∧ 0 < (wave 66).2.2 := by
  decide +kernel

def val (a : Fin 3) : ℚ := get init a
def out (n : ℕ) (a : Fin 3) : ℚ := (get (wave n) a : ℚ) / 9^n

theorem reversed (a : Fin 3) : val a * out 66 a < 0 := by
  obtain ⟨h,h',h''⟩ := sign
  fin_cases a
  · change (2 : ℚ) * ((↑(wave 66).1 : ℚ) / 9^66) < 0
    exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (by exact_mod_cast h) (by positivity))
  · change (-1 : ℚ) * ((↑(wave 66).2.1 : ℚ) / 9^66) < 0
    exact mul_neg_of_neg_of_pos (by norm_num) (div_pos (by exact_mod_cast h') (by positivity))
  · change (-1 : ℚ) * ((↑(wave 66).2.2 : ℚ) / 9^66) < 0
    exact mul_neg_of_neg_of_pos (by norm_num) (div_pos (by exact_mod_cast h'') (by positivity))

theorem step_aux (v : ℤ × ℤ × ℤ) (a s : Fin 3) :
    ∑ b : Fin 3, C (b-a) * (get v (s+b) : ℚ) = (get (tri v) (s+a) : ℚ) / 9 := by
  have eq : ∀ j : Fin 3, get (tri v) j = 25 * get v j + 4 * get v (j+1) + 3 * get v (j+2) := by
    intro j; fin_cases j <;> rfl
  rw [← Equiv.sum_comp (Equiv.addLeft a) (fun b => C (b-a) * (get v (s+b) : ℚ))]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left,Fin.sum_univ_three, ← add_assoc, add_zero,eq]
  rw [show C 0 = 25/9 by rfl,show C 1 = 4/9 by rfl,show C 2 = 1/3 by rfl]
  push_cast;ring

theorem step (n : ℕ) (a s : Fin 3) :
    ∑ b : Fin 3, C (b-a) * out n (s+b) = out (n+1) (s+a) := by
  simp only [out,← mul_div_assoc,← sum_div,step_aux, wave, pow_succ]
  ring

theorem wave_formula {n : ℕ} (u : Fin n → Fin 3) (s : Fin 3) :
    ∑ v : Fin n → Fin 3, (∏ i, C (v i-u i)) * val (s+∑ i, v i) =
      out n (s+∑ i, u i) := by
  induction n generalizing s with
  | zero => simp [out,wave,val]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3))
      (fun v => (∏ i, C (v i-u i)) * val (s+∑ i, v i)), Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ u,← add_assoc,add_right_comm s (u 0),← step]
    refine sum_congr rfl fun b _ => ?_
    rw [add_right_comm s _ b,← ih (fun i => u i.succ) (s+b),mul_sum]
    refine sum_congr rfl fun v _ => ?_
    change (∏ i, C (@Fin.cons n (fun _ => Fin 3) b v i - u i)) * val (s + ∑ i, @Fin.cons n (fun _ => Fin 3) b v i) = _
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← add_assoc, mul_assoc]

end
end OMA.Aux_S_mo_66311.Gadget

namespace OMA.Aux_S_mo_66311.Gadget
open Finset Matrix
noncomputable section
open scoped Classical

variable {n : ℕ}

def cyc (u : Fin n → Fin 3) (i : Fin n × Fin 3) := i.2 + u i.1
theorem cyc_inj : Function.Injective (cyc (n := n)) := by
  intro u v h
  funext i
  simpa [cyc] using congrFun h (i,0)

def seed (x : Fin n × Fin 3 → Fin 3) : ℚ :=
  if h : ∃ u, cyc u = x then val (∑ i, h.choose i) else 0

theorem seed_cyc (u : Fin n → Fin 3) : seed (cyc u) = val (∑ i, u i) := by
  have h : ∃ v, cyc v = cyc u := ⟨u,rfl⟩
  rw [seed,dif_pos h,cyc_inj h.choose_spec]

theorem seed_output (u : Fin n → Fin 3) :
    (tensor (Fin n × Fin 3) K *ᵥ seed) (cyc u) = out n (∑ i,u i) := by
  rw [Matrix.mulVec,dotProduct, ← zero_add (∑ i, u i), ← wave_formula]
  let J := univ.image (cyc (n:=n))
  refine Eq.trans (sum_subset (subset_univ J) ?_).symm ?_
  · intro x _ hx
    have h : ¬∃ u, cyc u = x := fun ⟨u,hu⟩ => hx (mem_image.mpr ⟨u,mem_univ _,hu⟩)
    simp [seed,h]
  unfold J
  rw [sum_image cyc_inj.injOn]
  apply sum_congr rfl
  intro v _
  simp only [seed_cyc,zero_add,tensor,Matrix.of_apply,cyc,Fintype.prod_prod_type,K_C]

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Elimination and perturbation over the rationals -/

namespace OMA.Aux_S_mo_66311.Gadget
open Matrix Finset Filter Topology
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Prescribe the input at low states and set the output at high states to zero.
Only the high equations are perturbed. -/
def system (D : Matrix (I → Fin 5) (I → Fin 5) ℚ) (t : ℚ) :
    Matrix (I → Fin 5) (I → Fin 5) ℚ :=
  Matrix.of fun i j => if i ∈ Set.range low then (1 : Matrix (I → Fin 5) (I → Fin 5) ℚ) i j
    else (tensor I A + t • D) i j

theorem system_low (D : Matrix (I → Fin 5) (I → Fin 5) ℚ) (t : ℚ) (v : (I → Fin 5) → ℚ)
    (x : I → Fin 3) : (system D t *ᵥ v) (low x) = v (low x) := by
  have h : low x ∈ Set.range low := Set.mem_range_self _
  simpa only [Matrix.mulVec,dotProduct,system,Matrix.of_apply,if_pos h] using
    congrFun (one_mulVec v) (low x) |>.trans (rfl)

theorem system_high (D : Matrix (I → Fin 5) (I → Fin 5) ℚ) (t : ℚ) (v : (I → Fin 5) → ℚ)
    (x : I → Fin 5) (hx : x ∉ Set.range low) :
    (system D t *ᵥ v) x = (tensor I A *ᵥ v) x + t * (D *ᵥ v) x := by
  have e : (system D t *ᵥ v) x = ((tensor I A + t • D) *ᵥ v) x := by
    simp only [Matrix.mulVec,dotProduct,system,Matrix.of_apply,if_neg hx]
  rw [e,add_mulVec,smul_mulVec];rfl

/-- If the high output vanishes, applying the inverse tensor gives the low input
from the low output. The identity tk then recovers the latter. -/
theorem low_recover (v : (I → Fin 5) → ℚ)
    (h : ∀ x, x ∉ Set.range low → (tensor I A *ᵥ v) x = 0) :
    tensor I K *ᵥ (v ∘ low) = (tensor I A *ᵥ v) ∘ low := by
  have he : v ∘ low = (tensor I AI).submatrix low low *ᵥ ((tensor I A *ᵥ v) ∘ low) := by
    funext y
    have h' := congrFun (mulVec_mulVec v (tensor I AI) (tensor I A)) (low y)
    rw [tleft,one_mulVec] at h'
    refine Eq.trans h'.symm ?_
    let J := univ.image (low (I:=I))
    rw [Matrix.mulVec,dotProduct]
    refine Eq.trans (sum_subset (subset_univ J) ?_).symm ?_
    · intro x _ hx
      rw [h x (fun ⟨a,ha⟩ => hx (mem_image.mpr ⟨a,mem_univ _,ha⟩)),mul_zero]
    unfold J
    rw [sum_image low_inj.injOn];rfl
  rw [he,mulVec_mulVec,tk,one_mulVec]

theorem system_unit (D : Matrix (I → Fin 5) (I → Fin 5) ℚ) :
    IsUnit (system D 0) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  let v := x-y
  have hv : system D 0 *ᵥ v = 0 := by rw [show v=x-y from rfl,mulVec_sub,he,sub_self]
  have hl : v ∘ low = 0 := by
    funext a
    exact (system_low D 0 v a).symm.trans (congrFun hv _)
  have hh : ∀ a, a ∉ Set.range low → (tensor I A *ᵥ v) a = 0 := by
    intro a ha
    simpa [system_high D 0 v a ha] using congrFun hv a
  have hl' := low_recover v hh
  rw [hl,mulVec_zero] at hl'
  have hz : tensor I A *ᵥ v = 0 := by
    funext a
    by_cases ha : a ∈ Set.range low
    · obtain ⟨b,rfl⟩ := ha
      exact congrFun hl'.symm b
    exact hh a ha
  have he' := mulVec_mulVec v (tensor I AI) (tensor I A)
  rw [tleft,one_mulVec,hz,mulVec_zero] at he'
  exact sub_eq_zero.mp he'.symm

/-- Solve the perturbed system with its adjugate. The determinant scales both inputs
and outputs, hence contributes a positive square to the strict inequalities at zero. -/
theorem perturb (D : Matrix (I → Fin 5) (I → Fin 5) ℚ) (g : (I → Fin 3) → ℚ)
    (hs : ∀ x, g x ≠ 0 → g x * (tensor I K *ᵥ g) x < 0) :
    ∃ (t : ℚ) (v : (I → Fin 5) → ℚ), 0 < t ∧
      (∀ x, x ∉ Set.range low → (tensor I A *ᵥ v) x + t * (D *ᵥ v) x = 0) ∧
      (∀ a, g a = 0 → v (low a) = 0) ∧
      (∀ a, g a ≠ 0 → v (low a) * (tensor I A *ᵥ v) (low a) < 0) := by
  let w : (I → Fin 5) → ℚ := fun x => if h : x ∈ Set.range low then g h.choose else 0
  let v (t : ℚ) := (system D t).adjugate *ᵥ w
  let d (t : ℚ) := (system D t).det
  have hsys (t : ℚ) : system D t *ᵥ v t = d t • w := by
    unfold v d
    rw [mulVec_mulVec,Matrix.mul_adjugate,smul_mulVec,one_mulVec]
  have hh (t : ℚ) (x) (hx : x ∉ Set.range low) :
      (tensor I A *ᵥ v t) x + t * (D *ᵥ v t) x = 0 := by
    rw [← system_high _ _ _ _ hx,hsys];simp only [Pi.smul_apply,w,dif_neg hx,smul_zero]
  have hl (t : ℚ) : v t ∘ low = d t • g := by
    funext a
    have h : low a ∈ Set.range low := Set.mem_range_self _
    change v t (low a) = d t * g a
    rw [← system_low D t (v t) a,hsys,Pi.smul_apply,smul_eq_mul]
    unfold w
    rw [dif_pos h,low_inj h.choose_spec]
  have hz : (tensor I A *ᵥ v 0) ∘ low = d 0 • (tensor I K *ᵥ g) := by
    rw [← low_recover (v 0) (fun x hx => by simpa using hh 0 x hx), hl, mulVec_smul]
  have hd : d 0 ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp (system_unit D)).ne_zero
  have hc : Continuous (system D) := by
    apply continuous_matrix
    intro i j
    by_cases h : i ∈ Set.range low <;> simp only [system,Matrix.of_apply,h,if_true,if_false,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> fun_prop
  have hv : Continuous v := hc.matrix_adjugate.matrix_mulVec continuous_const
  have hu : Continuous (fun t => tensor I A *ᵥ v t) := continuous_const.matrix_mulVec hv
  have hev : ∀ᶠ t in 𝓝 (0 : ℚ), ∀ a, g a ≠ 0 →
      v t (low a) * (tensor I A *ᵥ v t) (low a) < 0 := by
    rw [eventually_all]
    intro a
    by_cases ha : g a = 0
    · exact Eventually.of_forall fun _ h => False.elim (h ha)
    have e : ∀ᶠ t in 𝓝 (0 : ℚ), v t (low a) * (tensor I A *ᵥ v t) (low a) < 0 := by
      apply ContinuousAt.eventually_lt (((continuous_apply (low a)).comp hv).mul ((continuous_apply (low a)).comp hu)).continuousAt
        continuousAt_const
      change v 0 (low a) * (tensor I A *ᵥ v 0) (low a) < 0
      rw [show v 0 (low a) = d 0 * g a from congrFun (hl 0) a,
        show (tensor I A *ᵥ v 0) (low a) = d 0 * (tensor I K *ᵥ g) a from congrFun hz a]
      rw [mul_mul_mul_comm,← sq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) (hs a ha)
    exact e.mono fun _ h _ => h
  have epos : ∀ᶠ t in 𝓝[>] (0 : ℚ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,et⟩ := (epos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,v t,ht,hh t,?_,et⟩
  intro a ha
  exact (congrFun (hl t) a).trans (by simp [ha])

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## A singular matrix with rational shifts on equal-profile blocks -/

namespace OMA.Aux_S_mo_66311.Gadget
open Matrix Finset
noncomputable section
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]
def profile (x : I → Fin 4) : I → ℕ := fun i => lvl (x i)

/-- A finite family containing every internal state with a selected profile. Each
equal-profile block receives an extra multiple of itself. The coefficients give a
nonzero vector in the kernel of this modified matrix. -/
structure Bad (I X : Type) [Fintype I] [Fintype X] where
  state : X → I → Fin 4
  inj : Function.Injective state
  full : ∀ x y, profile y = profile (state x) → ∃ z, state z = y
  coeff : X → ℚ
  nonzero : ∃ x, coeff x ≠ 0
  delta : X → ℚ
  pos : ∀ x, 0 < delta x
  const : ∀ x y, profile (state x) = profile (state y) → delta x = delta y
  kill : ∀ x, ∑ y, (∏ i, htab (state x i) (state y i)) *
    (1 + if profile (state x) = profile (state y) then delta x else 0) * coeff y = 0

def pair (x : I → Fin 5) : I ⊕ I → Fin 4 := Sum.elim (fst ∘ x) (snd ∘ x)
def word (x : I → Fin 5) : I ⊕ I → ℕ := profile (pair x)

omit [Fintype I] in
theorem pair_inj : Function.Injective (pair (I := I)) := by
  have h : ∀ i j, fst i = fst j → snd i = snd j → i = j := by decide
  intro x y e
  funext i
  exact h _ _ (congrFun e (.inl i)) (congrFun e (.inr i))

omit [Fintype I] in
theorem pair_full (x : I → Fin 5) (y : I ⊕ I → Fin 4) (he : profile y = word x) :
    ∃ z, pair z = y := by
  have h : ∀ i a b, lvl a = lvl (fst i) → lvl b = lvl (snd i) →
      ∃ j, fst j = a ∧ snd j = b := by decide
  choose z hz using fun i => h (x i) (y (.inl i)) (y (.inr i))
    (congrFun he (.inl i)) (congrFun he (.inr i))
  refine ⟨z,?_⟩
  funext u
  cases u with
  | inl i => exact (hz i).1
  | inr i => exact (hz i).2

omit [Fintype I] in
theorem word_low (a : I → Fin 3) {x : I → Fin 5} (he : word (low a) = word x) :
    low a = x := by
  have h : ∀ i j, lvl (fst (lo i)) = lvl (fst j) → lvl (snd (lo i)) = lvl (snd j) →
      lo i = j := by decide
  funext i
  exact h (a i) (x i) (congrFun he (.inl i)) (congrFun he (.inr i))

theorem pair_eval (x y : I → Fin 5) :
    (∏ i, htab (pair x i) (pair y i)) = tensor I A x y := by
  rw [Fintype.prod_sum_type]
  simp only [tensor, Matrix.of_apply,A,prod_mul_distrib]; rfl

theorem pair_pos (x : I → Fin 5) : 0 < tensor I A x x := by
  have h : ∀ i, 0 < A i i := by decide +kernel
  exact prod_pos fun i _ => h (x i)

variable [DecidableEq I]
def tied (I : Type) [Fintype I] : Matrix (I → Fin 5) (I → Fin 5) ℚ :=
  Matrix.of fun x y => if word x = word y then tensor I A x y else 0

theorem tied_low (v : (I → Fin 5) → ℚ) (a : I → Fin 3) :
    (tied I *ᵥ v) (low a) = tensor I A (low a) (low a) * v (low a) := by
  rw [Matrix.mulVec,dotProduct,sum_eq_single (low a)]
  · simp [tied]
  · intro y _ hy
    simp only [tied,Matrix.of_apply,if_neg (fun e => hy (word_low a e).symm),zero_mul]
  · simp

theorem delta_exists (g : (I → Fin 3) → ℚ)
    (hs : ∀ x, g x ≠ 0 → g x * (tensor I K *ᵥ g) x < 0) (hg : ∃ x, g x ≠ 0) :
    ∃ v d : (I → Fin 5) → ℚ, (∃ x, v x ≠ 0) ∧ (∀ x, 0 < d x) ∧
      (∀ x y, word x = word y → d x = d y) ∧
      ∀ x, v x ≠ 0 ∨ x ∉ Set.range low →
        (tensor I A *ᵥ v) x + d x * (tied I *ᵥ v) x = 0 := by
  obtain ⟨t,v,ht,hh,hz,hl⟩ := perturb (tied I) g hs
  let d := fun x => if x ∈ Set.range low ∧ v x ≠ 0 then
      -(tensor I A *ᵥ v) x / (tied I *ᵥ v) x else t
  have hneg (a) (ha : v (low a) ≠ 0) :
      (tensor I A *ᵥ v) (low a) * (tied I *ᵥ v) (low a) < 0 := by
    rw [tied_low,mul_left_comm,mul_comm ((tensor I A *ᵥ v) (low a))]
    exact mul_neg_of_pos_of_neg (pair_pos _) (hl a (fun h => ha (hz a h)))
  refine ⟨v,d,?_,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := hg
    exact ⟨low a, left_ne_zero_of_mul (hl a ha).ne⟩
  · intro x
    unfold d
    split
    · rename_i h
      obtain ⟨⟨a,rfl⟩,ha⟩ := h
      have he := hneg a ha
      have hp := sq_pos_of_ne_zero (right_ne_zero_of_mul he.ne)
      rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul he.ne),neg_mul,← sq]
      exact div_pos (neg_pos.mpr he) hp
    · exact ht
  · intro x y he
    by_cases h : x ∈ Set.range low
    · obtain ⟨a,rfl⟩ := h
      rw [word_low a he]
    have h' : y ∉ Set.range low := by
      rintro ⟨a,rfl⟩
      exact h ⟨a,word_low a he.symm⟩
    simp only [d,h,h',false_and,if_false]
  · intro x hx
    by_cases h : x ∈ Set.range low
    · obtain ⟨a,rfl⟩ := h
      have h : low a ∈ Set.range low := Set.mem_range_self _
      have ha := hx.resolve_right (not_not.mpr h)
      rw [show d (low a) = _ from if_pos (And.intro h ha),div_mul_cancel₀ _ (right_ne_zero_of_mul
        (hneg a ha).ne), add_neg_cancel]
    · rw [show d x = t from if_neg (fun e => h e.1)]
      exact hh x h

theorem make_bad (g : (I → Fin 3) → ℚ)
    (hs : ∀ x, g x ≠ 0 → g x * (tensor I K *ᵥ g) x < 0) (hg : ∃ x, g x ≠ 0) :
    ∃ (X : Type) (_ : Fintype X), Nonempty (Bad (I ⊕ I) X) := by
  obtain ⟨v,d,hv,hd,hcon,hkill⟩ := delta_exists g hs hg
  let live := fun x => v x ≠ 0 ∨ x ∉ Set.range low
  refine ⟨Subtype live, inferInstance,⟨{
    state := fun x => pair x.val
    inj := fun _ _ e => Subtype.ext (pair_inj e)
    full := ?_
    coeff := fun x => v x.val
    nonzero := ?_
    delta := fun x => d x.val
    pos := fun x => hd _
    const := fun x y e => hcon _ _ e
    kill := ?_
  }⟩⟩
  · intro x y he
    obtain ⟨z,rfl⟩ := pair_full x.val y he
    refine ⟨⟨z,?_⟩,rfl⟩
    by_cases h : z ∈ Set.range low
    · obtain ⟨a,rfl⟩ := h
      exact (word_low a he).symm ▸ x.property
    exact Or.inr h
  · obtain ⟨x,hx⟩ := hv
    exact ⟨⟨x,Or.inl hx⟩,hx⟩
  · intro x
    have he := hkill x.val x.property
    simp only [Matrix.mulVec,dotProduct,tied,Matrix.of_apply,mul_sum,← sum_add_distrib] at he
    let S := univ.filter live
    rw [← sum_subtype S (fun i => by simp [S]) (fun y =>
      (∏ i, htab (pair x.val i) (pair y i)) *
      (1 + if profile (pair x.val) = profile (pair y) then d x.val else 0) * v y)]
    refine Eq.trans ?_ he
    trans ∑ y ∈ S, (tensor I A x.val y * v y +
      d x.val * ((if word x.val = word y then tensor I A x.val y else 0) * v y))
    · apply sum_congr rfl; intro y _
      rw [pair_eval]
      change tensor I A x.val y * (1 + if word x.val = word y then d x.val else 0) * v y = _
      split <;> ring
    · apply sum_subset (subset_univ S)
      intro y _ hy
      have hy' : v y = 0 := by
        by_contra h; exact hy (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
      simp [hy']

theorem bad_exists :
    ∃ (I X : Type) (_ : Fintype I) (_ : Fintype X), Nonempty (Bad I X) := by
  have hs : ∀ x, seed (n:=66) x ≠ 0 →
      seed x * (tensor (Fin 66 × Fin 3) K *ᵥ seed) x < 0 := by
    intro x hx
    by_cases h : ∃ u, cyc u = x
    · obtain ⟨u,rfl⟩ := h
      rw [seed_cyc,seed_output]
      exact reversed _
    exact False.elim (hx (dif_neg h))
  have hg : ∃ x, seed (n:=66) x ≠ 0 := by
    refine ⟨cyc 0,?_⟩
    rw [seed_cyc]
    exact left_ne_zero_of_mul (reversed _).ne
  obtain ⟨X,hX,h⟩ := make_bad seed hs hg
  exact ⟨_,X,_,hX,h⟩
end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Integer counts for an arbitrary positive rational shift -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

structure Count where
  m : ℕ
  n : ℕ
  l : ℕ
  pm : 0 < m
  pn : 0 < n
  pl : 0 < l

def Count.shift (c : Count) : ℚ :=
  (1 + 2 * (2^(c.l + 1) - 1) / c.n) / c.m

/-- For q = a/b use 2b groups. Choose the number of private tags so that 2 to that
power is congruent to 1 modulo 2a−1. This makes the group size an integer. -/
theorem realize (q : ℚ) (hq : 0 < q) : ∃ c : Count, c.shift = q := by
  obtain ⟨a,b,ha,hb,rfl⟩ : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a:ℚ) / b = q := by
    have hp := Rat.num_pos.mpr hq
    refine ⟨q.num.toNat,q.den,by omega,q.den_pos,?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le,Rat.num_div_den]
  let d := 2*a-1
  have hd : 0 < d := by unfold d;omega
  have hco : Nat.Coprime 2 d := Nat.coprime_two_left.mpr ⟨a-1,by unfold d;omega⟩
  let l := d.totient * 2 - 1
  have hp := Nat.totient_pos.mpr hd
  have hl : 0 < l := by unfold l;omega
  have hpow : 1 < 2^(l+1) := one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) (by omega)
  have he : d ∣ 2^(l+1)-1 := by
    apply (Nat.modEq_iff_dvd' hpow.le).mp
    have h := (Nat.ModEq.pow_totient hco).pow 2
    rw [one_pow,←pow_mul,show d.totient*2=l+1 by unfold l;omega] at h
    exact h.symm
  obtain ⟨r,hr⟩ := he
  have hr' : 0 < r := Nat.pos_of_mul_pos_left (show 0 < d*r by omega)
  refine ⟨⟨2*b,2*r,l,by omega,by omega,hl⟩,?_⟩
  change (1 + 2 * (2 ^ (l+1) - 1) / ((2*r:ℕ):ℚ)) / ((2*b:ℕ):ℚ) = (a:ℚ) / b
  have heq : (2:ℚ)^(l+1)-1 = (2*(a:ℚ)-1)*r := by
    have H := congrArg (Nat.cast : ℕ → ℚ) hr
    unfold d at H
    rw [Nat.cast_sub hpow.le,Nat.cast_mul,Nat.cast_sub (by omega)] at H
    push_cast at H;exact H
  rw [heq]
  push_cast
  field_simp
  ring

abbrev Choice (c : Count) := Fin c.m × Fin c.n
def tagFactor (c : Count) (a b : Choice c) : ℚ :=
  (if a.1 = b.1 then 2 else 1) * (if a = b then 2^(c.l+1) else 1)

theorem tag_total (c : Count) (a : Choice c) :
    (∑ b, tagFactor c a b) = (1+c.shift) * (c.m * (c.n : ℚ)) := by
  have h (b : Choice c) : tagFactor c a b =
      1 + (if a.1=b.1 then 1 else 0) + (if a=b then 2*(2^(c.l+1)-1) else 0) := by
    unfold tagFactor
    by_cases he : a=b
    · subst b;simp;ring
    simp only [if_neg he]
    split <;> norm_num
  simp only [h,sum_add_distrib,Fintype.sum_ite_eq]
  have e : ∑ b : Choice c, (if a.1=b.1 then (1:ℚ) else 0) = (c.n:ℚ) := by
    rw [Fintype.sum_prod_type]
    rw [sum_comm];simp
  rw [e]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    mul_one,Count.shift]
  have hm := c.pm
  have hn := c.pn
  field_simp
  ring

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Replacing shifts by binary coordinates -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

variable {T I X : Type} [Fintype T] [Fintype I] [Fintype X]

abbrev Club (c : T → Count) := Σ t, Fin (c t).m
abbrev Copy (c : T → Count) := Σ t, Choice (c t)
abbrev Private (c : T → Count) := Σ j : Copy c, Fin (c j.1).l
abbrev Axis (I : Type) (c : T → Count) := (I ⊕ Club c) ⊕ Private c

variable (c : T → Count)
def grp (j : Copy c) : Club c := ⟨j.1,j.2.1⟩
def pin {B : Type} [DecidableEq B] (u v : B) : Fin 4 := if u=v then 1 else 0
/-- Each copy has one shared group tag and l private tags here. Its final private tag
is reserved for the weight equation. It supplies the last factor in body_eval. -/
def body (x : I → Fin 4) (j : Copy c) : Axis I c → Fin 4 :=
  Sum.elim (Sum.elim x (pin (grp c j))) (fun p => pin j p.1)
def mass (j k : Copy c) : ℚ :=
  (if grp c j = grp c k then 2 else 1) * (if j=k then 2^((c j.1).l+1) else 1)

theorem pin_eval {B : Type} [DecidableEq B] (u v i : B) : htab (pin u i) (pin v i) =
    if u=i then (if u=v then 2 else 1) else 1 := by
  by_cases h : u=i
  · subst i
    by_cases e : u=v
    · subst v;simp only [pin,if_true];rfl
    · simp only [pin,if_neg e, if_neg (Ne.symm e),if_true];rfl
  · simp only [pin,if_neg h]
    split <;> rfl

theorem body_eval (x y : I → Fin 4) (j k : Copy c) :
    (∏ i, htab (body c x j i) (body c y k i)) * (if j=k then 2 else 1) =
      (∏ i, htab (x i) (y i)) * mass c j k := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sigma (ι := Copy c)]
  simp only [body, Sum.elim_inl, Sum.elim_inr,pin_eval,Fintype.prod_ite_eq,prod_const,
    card_univ,Fintype.card_fin,ite_pow,one_pow]
  unfold mass
  by_cases e : j=k
  · subst k;simp only [if_true,pow_succ];ring
  · simp only [if_neg e,mul_one]

omit [Fintype T] [Fintype I] in
theorem body_key (x y : I → Fin 4) (j k : Copy c) (he : profile (body c x j) =
    profile (body c y k)) : j=k := by
  obtain ⟨l⟩ : Nonempty (Fin (c j.1).l) := ⟨⟨0,(c j.1).pl⟩⟩
  have e := congrFun he (.inr ⟨j,l⟩)
  change lvl (pin j j) = lvl (pin k j) at e
  by_contra h
  rw [pin,pin,if_pos rfl, if_neg (Ne.symm h)] at e
  exact (by decide : lvl 1 ≠ lvl 0) e

omit [Fintype T] [Fintype I] in
theorem body_lift (x : I → Fin 4) (j : Copy c) (y : Axis I c → Fin 4)
    (he : profile y = profile (body c x j)) :
    ∃ z, profile z = profile x ∧ body c z j = y := by
  have hu : ∀ a b, (a = (0:Fin 4) ∨ a=1) → lvl b = lvl a → a = b := by decide
  refine ⟨fun i => y (.inl (.inl i)),funext fun i => congrFun he (.inl (.inl i)),?_⟩
  funext i
  rcases i with (i|i)|i
  · rfl
  · apply hu _ _ _ (congrFun he (.inl (.inr i)))
    simp only [body,Sum.elim_inl,Sum.elim_inr,pin];split <;> simp
  · apply hu _ _ _ (congrFun he (.inr i))
    simp only [body,Sum.elim_inr,pin];split <;> simp

omit [Fintype T] in
theorem mass_sum (j : Copy c) (u : T) :
    (∑ b : Choice (c u), mass c j ⟨u,b⟩) =
      (1 + if j.1=u then (c j.1).shift else 0) * ((c u).m * ((c u).n : ℚ)) := by
  obtain ⟨t,a⟩ := j
  by_cases h : t=u
  · subst u
    simp only [if_true]
    refine Eq.trans ?_ (tag_total (c t) a)
    refine sum_congr rfl fun b _ => ?_
    simp [mass,grp,tagFactor]
  · have eq (b : Choice (c u)) : mass c ⟨t,a⟩ ⟨u,b⟩ = 1 := by
      unfold mass
      rw [if_neg (fun e => h (congrArg Sigma.fst e)),if_neg (fun e => h (congrArg Sigma.fst e))]
      simp
    simp [eq,h,Choice]

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## The resulting list of states and its kernel -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

structure Plan (I J X : Type) [Fintype I] [Fintype X] where
  base : X → I → Fin 4
  key : X → J
  onto : Function.Surjective key
  inj : Function.Injective base
  same : ∀ x y, key x = key y ↔ profile (base x) = profile (base y)
  full : ∀ x z, profile z = profile (base x) → ∃ y, base y = z
  coeff : X → ℚ
  nonzero : ∃ x, coeff x ≠ 0
  kill : ∀ x, ∑ y, (∏ i, htab (base x i) (base y i)) * (if key x = key y then 2 else 1) *
    coeff y = 0

variable {I J X T : Type} [Fintype I] [Fintype X] [Fintype T]

abbrev Duplicate (c : T → Count) (f : X → T) := Σ x, Choice (c (f x))
def dup (c : T → Count) (f : X → T) (u : Duplicate c f) : Copy c := ⟨f u.1,u.2⟩
def data (b : Bad I X) (c : T → Count) (f : X → T) (u : Duplicate c f) :=
  body c (b.state u.1) (dup c f u)

omit [Fintype T] [Fintype X] in
theorem dup_onto (c : T → Count) (f : X → T) (hf : Function.Surjective f) :
    Function.Surjective (dup c f) := by
  rintro ⟨t,a⟩
  obtain ⟨x,rfl⟩ := hf t
  exact ⟨⟨x,a⟩,rfl⟩

omit [Fintype T] in
theorem data_inj (b : Bad I X) (c : T → Count) (f : X → T) :
    Function.Injective (data b c f) := by
  rintro ⟨x,a⟩ ⟨y,z⟩ e
  have h : x = y := b.inj (funext fun i => congrFun e (.inl (.inl i)))
  subst y
  have he : (⟨f x,a⟩ : Copy c) = ⟨f x,z⟩ :=
    body_key c _ _ _ _ (congrArg profile e)
  have hz : a=z := by simpa using he
  rw [hz]

theorem build_plan (b : Bad I X) (f : X → T) (hf : Function.Surjective f)
    (he : ∀ x y, f x = f y ↔ profile (b.state x) = profile (b.state y))
    (c : T → Count) (hc : ∀ x, (c (f x)).shift = b.delta x) :
    Nonempty (Plan (Axis I c) (Copy c) (Duplicate c f)) := by
  let n (t : T) : ℚ := (c t).m * ((c t).n : ℚ)
  have hn (t : T) : n t ≠ 0 := by
    have hm := (c t).pm
    have hp := (c t).pn
    unfold n;positivity
  refine ⟨{
    base := data b c f
    key := dup c f
    onto := dup_onto c f hf
    inj := data_inj b c f
    same := ?_
    full := ?_
    coeff := fun u => b.coeff u.1 / n (f u.1)
    nonzero := ?_
    kill := ?_
  }⟩
  · intro x y
    constructor
    · intro h
      have he' := (he x.1 y.1).mp (congrArg Sigma.fst h)
      unfold data
      rw [h]
      funext i
      rcases i with (i|i)|i
      · exact congrFun he' _
      · rfl
      · rfl
    · exact body_key c _ _ _ _
  · rintro ⟨x,a⟩ z hz
    obtain ⟨q,hq,rfl⟩ := body_lift c (b.state x) _ z hz
    obtain ⟨y,rfl⟩ := b.full x q hq
    have e := (he x y).mpr hq.symm
    refine ⟨⟨y,e ▸ a⟩,?_⟩
    unfold data
    dsimp only [dup]
    congr 1
    exact Sigma.ext e.symm (by simp)
  · obtain ⟨x,hx⟩ := b.nonzero
    exact ⟨⟨x,⟨0,(c (f x)).pm⟩,⟨0,(c (f x)).pn⟩⟩,div_ne_zero hx (hn _)⟩
  · intro u
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (b.kill u.1)
    apply sum_congr rfl
    intro y _
    have aux (a : Choice (c (f y))) : (∏ i, htab (data b c f u i) (data b c f ⟨y,a⟩ i)) *
        (if dup c f u = dup c f ⟨y,a⟩ then (2:ℚ) else 1) =
        (∏ i, htab (b.state u.1 i) (b.state y i)) * mass c (dup c f u) ⟨f y,a⟩ :=
      body_eval c (b.state u.1) (b.state y) (dup c f u) (dup c f ⟨y,a⟩)
    trans ∑ a : Choice (c (f y)), (∏ i, htab (b.state u.1 i) (b.state y i)) *
      mass c (dup c f u) ⟨f y,a⟩ * (b.coeff y / n (f y))
    · apply sum_congr rfl; intro a _
      have ht := aux a
      by_cases hh : dup c f u = dup c f ⟨y,a⟩ <;> simp only [hh, if_true, if_false] at ht ⊢ <;> rw [ht]
    rw [← sum_mul, ← mul_sum,mass_sum]
    have ee : (dup c f u).1 = f y ↔ profile (b.state u.1) = profile (b.state y) :=
      he u.1 y
    simp only [ee, show (c (dup c f u).1).shift = b.delta u.1 from hc u.1]
    change _ * (_ * n (f y)) * _ = _
    rw [← mul_assoc, mul_assoc _ (n (f y)),mul_div_cancel₀ _ (hn _)]

theorem plan_exists :
    ∃ (I J X : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype X), Nonempty (Plan I J X) := by
  obtain ⟨I,X,fi,fx,⟨b⟩⟩ := bad_exists
  let w (x : X) := profile (b.state x)
  let T := Set.range w
  let f (x : X) : T := ⟨w x,x,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨t,x,rfl⟩;exact ⟨x,rfl⟩
  have he (x y) : f x = f y ↔ profile (b.state x) = profile (b.state y) :=
    Subtype.ext_iff
  choose r hr using (show Function.Surjective f from hf)
  choose c hc using fun t => realize (b.delta (r t)) (b.pos _)
  have h (x) : (c (f x)).shift = b.delta x := (hc _).trans
    (b.const _ _ ((he _ _).mp (hr _)))
  let _ : Fintype T := Fintype.ofSurjective f hf
  exact ⟨Axis I c,Copy c,Duplicate c f,inferInstance,inferInstance,inferInstance,build_plan b f hf he c h⟩

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Separating bounded lists of multiplicities -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

theorem digits_inj {n b : ℕ} (hb : 1 < b) (x y : Fin n → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (e : ∑ i, b^i.val*x i = ∑ i, b^i.val*y i) : x=y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at e
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,← mul_sum] at e
    have h := congrArg (· % b) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hx _),Nat.mod_eq_of_lt (hy _)] at h
    rw [h] at e
    have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun _ => hx _) (fun _ => hy _)
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel e))
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact congrFun ht i

variable {I J : Type} [Fintype I] [Fintype J]

def cost (u r : I → ℕ) := ∑ i, u i * r i

theorem cost_mod {b : ℕ} (x y : I → ℕ) (hb : 1 < b)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (e : cost (fun i => b^(Fintype.equivFin I i).val) x =
      cost (fun i => b^(Fintype.equivFin I i).val) y) : x=y := by
  let f := Fintype.equivFin I
  have e' (z : I → ℕ) :
      cost (fun i => b^(Fintype.equivFin I i).val) z = ∑ i, b^i.val*z (f.symm i) := by
    exact Fintype.sum_equiv f _ _ (fun i => by simp [f])
  rw [e',e'] at e
  have h := digits_inj hb (x ∘ f.symm) (y ∘ f.symm) (fun _ => hx _) (fun _ => hy _) e
  funext i
  simpa using congrFun h (f i)

theorem close_dvd {x y : ℕ} (h₁ : 2*x < 3*y) (h₂ : 2*y < 3*x) (e : x ∣ 2*y) :
    x=y := by
  obtain ⟨k,hk⟩ := e
  have hl : 1 < k := Nat.lt_of_mul_lt_mul_left (a := x) (by omega)
  have hu : k < 3 := Nat.lt_of_mul_lt_mul_left (a := x) (by omega)
  rw [show k=2 by omega] at hk;omega

/-- All these lengths are multiples of three. Make them close together by adding a
large common offset to the place values. For a target with digits at most two, the
offset bounds the total number of parts in any competing representation. -/
theorem core_weights (I : Type) [Fintype I] :
    ∃ u : I → ℕ, (∀ i, 0 < u i) ∧ (∀ i, 3 ∣ u i) ∧
      (∀ i j, u i ∣ 2*u j → i=j) ∧
      (∀ x y : I → ℕ, (∀ i, y i ≤ 2) → cost u x = cost u y → x=y) := by
  let b := 2 * Fintype.card I + 3
  have hb : 1 < b := by unfold b;omega
  let w (i : I) := b^(Fintype.equivFin I i).val
  let F := (∑ i, w i)*b+1
  have hp : 0 < F := by unfold F;omega
  have bound (x : I → ℕ) (hx : ∀ i, x i < b) : cost w x < F := by
    apply Nat.lt_succ_of_le
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hx i).le
  let u (i : I) := 3 * (w i + F)
  have eval (x : I → ℕ) : cost u x = 3 * (cost w x + F * ∑ i, x i) := by
    unfold u cost
    simp only [mul_assoc,add_mul,← mul_sum,sum_add_distrib]
  have uniq (x y : I → ℕ) (hy : ∀ i, y i ≤ 2) (e : cost u x = cost u y) : x=y := by
    rw [eval,eval] at e
    have hy' : ∀ i, y i < b := fun i => by have := hy i; unfold b;omega
    have hyt : ∑ i, y i < b := by
      have h := sum_le_sum (s:=univ) (f:=y) (g:=fun _ => 2) (fun i _ => hy i)
      simp only [sum_const,card_univ,smul_eq_mul] at h
      unfold b;omega
    have hxt : ∑ i, x i < b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=F)
      have h := Nat.mul_le_mul_left F hyt
      rw [Nat.mul_succ] at h
      have := bound y hy'
      omega
    have hx : ∀ i, x i < b := fun i =>
      lt_of_le_of_lt (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)) hxt
    apply cost_mod x y hb hx hy'
    have e' : cost w x + F * ∑ i, x i = cost w y + F * ∑ i, y i := by omega
    have he := congrArg (· % F) e'
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (bound x hx),Nat.mod_eq_of_lt (bound y hy')] at he
    exact he
  refine ⟨u,fun i => by unfold u;omega,fun i => dvd_mul_right _ _,?_,uniq⟩
  have hu (i : I) : 2 * w i < F := by
    have h := Nat.mul_le_mul (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (show 2 ≤ b by omega)
    unfold F;omega
  have hcl (i j : I) : 2*u i < 3*u j := by
    have hi := hu i
    unfold u;omega
  intro i j h
  have he := close_dvd (hcl i j) (hcl j i) h
  have h' := uniq (fun k => if i=k then 1 else 0) (fun k => if j=k then 1 else 0)
    (by intro k; split <;> omega) (by simp [cost,he])
  by_contra hij
  simpa [Ne.symm hij] using congrFun h' i

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Encoding all allowed profiles by one weight equation -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

theorem one_pin (s : J → ℕ) (h : ∑ j, s j = 1) :
    ∃ j, s = fun k => if j=k then 1 else 0 := by
  obtain ⟨j,hj,hp⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, s j ≠ 0 by omega)
  have he := add_sum_erase univ s hj
  refine ⟨j,?_⟩
  funext k
  by_cases e : j=k
  · rw [if_pos e,←e];omega
  rw [if_neg e]
  exact (sum_eq_zero_iff_of_nonneg (f:=s) (s:=univ.erase j) (fun _ _ => Nat.zero_le _)).mp
    (by omega) k (mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩)

/-- The final private length for each profile fills the gap up to R = 12B+1. Each
is larger than half R. At least one is needed by reduction modulo three. -/
theorem lengths (g : J → I → ℕ) (hg : Function.Injective g) (h2 : ∀ j i, g j i ≤ 2) :
    ∃ (d : I ⊕ J → ℕ) (R : ℕ), (∀ i, 0 < d i) ∧ (∀ i j, d i ∣ 2*d j → i=j) ∧
      ∀ r, cost d r = R ↔ ∃ j, (∀ i, r (.inl i) = g j i) ∧
                                (∀ k, r (.inr k) = if j=k then 1 else 0) := by
  obtain ⟨u,hp,hd,hs,hu⟩ := core_weights I
  let B := (∑ i,u i) + (∑ j, cost u (g j))
  let R := 12*B+1
  let v (j : J) := R - cost u (g j)
  have hB (j : J) : cost u (g j) ≤ B :=
    le_add_left (single_le_sum (f:=fun k => cost u (g k)) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hB' (i : I) : u i ≤ B :=
    le_add_right (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hv (j : J) : 11*B+1 ≤ v j := by have := hB j;unfold v R;omega
  have he (j : J) : cost u (g j) + v j = R := by have := hB j;unfold v R;omega
  have hc (j k : J) : 2*v j < 3*v k := by
    have := hv k
    have hj := he j
    unfold R at hj;omega
  have h3 (r) : 3 ∣ cost u r := dvd_sum fun i _ => dvd_mul_of_dvd_left (hd i) _
  let d : I ⊕ J → ℕ := Sum.elim u v
  refine ⟨d,R,?_,?_,?_⟩
  · rintro (i|j)
    · exact hp i
    · exact lt_of_lt_of_le (by omega) (hv j)
  · rintro (i|j) (k|l) h
    · rw [hs i k h]
    · have hx : 3 ∣ 2*v l := dvd_trans (hd i) h
      have hy := h3 (g l)
      have hz := he l
      unfold R at hz
      omega
    · have hx : v j ≤ 2*u k := Nat.le_of_dvd (by have := hp k;omega) h
      have hy := hv j
      have hz := hB' k
      omega
    · have hv' := close_dvd (hc j l) (hc l j) h
      have hy := he l
      have hz := he j
      rw [hg (hu (g j) (g l) (h2 l) (by omega))]
  · intro r
    let x (i : I) := r (.inl i)
    let s (j : J) := r (.inr j)
    have ee : cost d r = cost u x + cost v s := Fintype.sum_sum_type (fun i => d i * r i)
    rw [ee]
    have ep (j : J) (hs : ∀ k, s k = if j=k then 1 else 0) : cost v s = v j := by
      simp [cost,hs]
    constructor
    · intro h
      have hsm : ∑ j,s j < 2 := by
        by_contra! ht
        have hle : (11*B+1)*2 ≤ cost v s := by
          apply le_trans (Nat.mul_le_mul_left (11*B+1) ht)
          rw [mul_sum]
          exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hv j)
        unfold R at h;omega
      have hne : ∑ j,s j ≠ 0 := by
        intro hz
        have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (s i))).mp hz
        have hh : cost v s = 0 := sum_eq_zero fun i hi => by rw [h0 i hi,mul_zero]
        have hz' := h3 x
        unfold R at h;omega
      obtain ⟨j,hj⟩ := one_pin s (by omega)
      rw [ep j (congrFun hj)] at h
      exact ⟨j,congrFun (hu x (g j) (h2 j) (Nat.add_right_cancel (h.trans (he j).symm))),congrFun hj⟩
    · rintro ⟨j,hx,hj⟩
      rw [ep j hj,show x=g j from funext hx]
      exact he j

structure Design (I X : Type) [Fintype I] [Fintype X] where
  d : I → ℕ
  R : ℕ
  pos : ∀ i, 0 < d i
  sep : ∀ i j, d i ∣ 2*d j → i=j
  state : X → I → Fin 4
  inj : Function.Injective state
  feasible : ∀ x, cost d (profile (state x)) = R
  bound : ∀ r, cost d r = R → ∀ i, r i ≤ 2
  surj : ∀ z, cost d (profile z) = R → ∃ x, state x = z
  coeff : X → ℚ
  nonzero : ∃ x, coeff x ≠ 0
  kill : ∀ x, ∑ y, (∏ i, htab (state x i) (state y i)) * coeff y = 0

theorem join_plan (b : Plan I J X) : Nonempty (Design (I ⊕ J) X) := by
  choose r hr using b.onto
  let g (j : J) := profile (b.base (r j))
  have hg : Function.Injective g := by
    intro j k he
    have h := (b.same (r j) (r k)).mpr he
    simpa only [hr] using h
  have hl : ∀ a, lvl a ≤ 2 := by decide
  obtain ⟨d,R,hp,hs,he⟩ := lengths g hg (fun _ _ => hl _)
  let s (x : X) : I ⊕ J → Fin 4 := Sum.elim (b.base x) (pin (b.key x))
  refine ⟨{
    d := d
    R := R
    pos := hp
    sep := hs
    state := s
    inj := fun _ _ h => b.inj (funext fun i => congrFun h (.inl i))
    feasible := ?_
    bound := ?_
    surj := ?_
    coeff := b.coeff
    nonzero := b.nonzero
    kill := ?_
  }⟩
  · intro x
    apply (he _).mpr
    refine ⟨b.key x,congrFun ((b.same _ _).mp (hr (b.key x)).symm),?_⟩
    intro k
    change lvl (pin (b.key x) k) = _
    unfold pin;split <;> rfl
  · intro z hz i
    obtain ⟨j,hx,hj⟩ := (he z).mp hz
    cases i with
    | inl i => rw [hx]; exact hl _
    | inr k => rw [hj];split <;> omega
  · intro z hz
    obtain ⟨j,hx,hj⟩ := (he _).mp hz
    obtain ⟨x,h⟩ := b.full (r j) (fun i => z (.inl i)) (funext hx)
    have hk : b.key x = j := by
      rw [← hr j]; apply (b.same _ _).mpr
      rw [h];exact funext hx
    refine ⟨x,?_⟩
    funext i
    cases i with
    | inl i => exact congrFun h _
    | inr k =>
      have hu : ∀ a b, (a=(0:Fin 4) ∨ a=1) → lvl b = lvl a → a=b := by decide
      change pin (b.key x) k = _
      rw [hk]
      apply hu _ _ (by unfold pin;split <;>simp)
      change profile z (.inr k) = _
      rw [hj];unfold pin;split <;>rfl
  · intro x
    refine Eq.trans ?_ (b.kill x)
    apply sum_congr rfl
    intro y _
    rw [Fintype.prod_sum_type]
    have eq : (∏ j, htab (pin (b.key x) j) (pin (b.key y) j)) =
        if b.key x=b.key y then 2 else 1 := by
      simp only [pin_eval,Fintype.prod_ite_eq]
    change (∏ i, htab (b.base x i) (b.base y i)) *
      (∏ j, htab (pin (b.key x) j) (pin (b.key y) j)) * b.coeff y = _
    rw [eq]

theorem design_exists : ∃ (I X : Type) (_ : Fintype I) (_ : Fintype X), Nonempty (Design I X) := by
  obtain ⟨I,J,X,fi,fj,fx,⟨b⟩⟩ := plan_exists
  exact ⟨I ⊕ J,X,inferInstance,fx,join_plan b⟩

end
end OMA.Aux_S_mo_66311.Gadget

/-! ## The partitions in the diagonal block -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

def mini : Fin 4 → Multiset ℕ :=
  ![1 ::ₘ 0,1 ::ₘ 1 ::ₘ 0,1 ::ₘ 1 ::ₘ 1 ::ₘ 0,1 ::ₘ 2 ::ₘ 0]
def pkg (d : ℕ) (a : Fin 4) := (mini a).map (d * ·)

theorem mini_one : ∀ a, 1 ∈ mini a := by decide
theorem mini_sum : ∀ a, (mini a).sum = 1 + lvl a := by decide
theorem mini_entries (a : Fin 4) (u : ℕ) (hu : u ∈ mini a) : u=1 ∨ u=2 := by
  fin_cases a
  · change u ∈ (1 ::ₘ 0 : Multiset ℕ) at hu;simp at hu;exact .inl hu
  · change u ∈ (1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) at hu;simp at hu;exact .inl hu
  · change u ∈ (1 ::ₘ 1 ::ₘ 1 ::ₘ 0 : Multiset ℕ) at hu;simp at hu;exact .inl hu
  · change u ∈ (1 ::ₘ 2 ::ₘ 0 : Multiset ℕ) at hu;simpa using hu

theorem mini_inj : Function.Injective mini := by
  have h : ∀ a b, mini a = mini b → a=b := by decide
  exact fun {_ _} => h _ _

theorem mini_complete (s : Multiset ℕ) (hp : ∀ m ∈ s, 0 < m) (ho : 1 ∈ s)
    (hs : s.sum ≤ 3) : ∃ a, mini a = s := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ho
  have he : ∀ a : Multiset ℕ, a=0 ∨ ∃ b c, a=b ::ₘ c := by
    intro a;induction a using Multiset.induction_on with
    | empty => exact Or.inl rfl
    | cons a s _ => exact Or.inr ⟨a,s,rfl⟩
  rcases he t with rfl|⟨b,c,rfl⟩
  · exact ⟨0,rfl⟩
  have hb : 0 < b := hp b (by simp)
  rcases he c with rfl|⟨d,e,rfl⟩
  · simp at hs
    rcases show b=1 ∨ b=2 by omega with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
  have hd : 0 < d := hp d (by simp)
  simp only [Multiset.sum_cons] at hs
  rcases he e with rfl|⟨g,h,rfl⟩
  · rw [show b=1 by omega,show d=1 by omega];exact ⟨2,rfl⟩
  · have hg : 0 < g := hp g (by simp)
    rw [Multiset.sum_cons] at hs;omega

variable {I X : Type} [Fintype I] [Fintype X]

theorem multsum (d : ℕ) (s : Multiset ℕ) : (s.map (d * ·)).sum = d*s.sum := by
  simpa using (Multiset.sum_map_mul_left (a:=d) (s:=s) (f:=id))

theorem group_parts (d : I → ℕ) (s : Multiset ℕ) (hs : ∀ n ∈ s, ∃ i, d i ∣ n) :
    ∃ m : I → Multiset ℕ, s = ∑ i, (m i).map (d i * ·) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | cons a s ih =>
    obtain ⟨i,b,rfl⟩ := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨m,hm⟩ := ih (fun j hj => hs j (Multiset.mem_cons_of_mem hj))
    refine ⟨fun k => (if i=k then ({b}:Multiset ℕ) else 0) + m k,?_⟩
    have h (k : I) : Multiset.map (d k * ·) (if i=k then ({b}:Multiset ℕ) else 0) =
        if i=k then ({d k*b}:Multiset ℕ) else 0 := by split <;> simp
    simp only [Multiset.map_add,h,sum_add_distrib,Fintype.sum_ite_eq,←hm]
    simp

namespace Design
variable (b : Design I X)
def total := (∑ i,b.d i) + b.R
def bag (x : X) := ∑ i, pkg (b.d i) (b.state x i)
def valid (m : Multiset ℕ) := (∀ n ∈ m, ∃ i, b.d i ∣ n) ∧ (∀ i,b.d i ∈ m)

theorem bag_valid (x : X) : b.valid (b.bag x) := by
  constructor
  · intro n hn
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hn
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hi
    exact ⟨i,dvd_mul_right _ _⟩
  · intro i
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,Multiset.mem_map.mpr ⟨1,mini_one _,mul_one _⟩⟩

theorem bag_sum (x : X) : (b.bag x).sum = b.total := by
  unfold bag pkg total
  rw [Multiset.sum_sum,← b.feasible x]
  simp only [multsum,mini_sum,mul_add,mul_one,sum_add_distrib,cost,profile]

def part (x : X) : Nat.Partition b.total where
  parts := b.bag x
  parts_pos := by
    intro n hn
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hn
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.mul_pos (b.pos _) (by rcases mini_entries _ _ hr with rfl|rfl <;> decide)
  parts_sum := b.bag_sum x

theorem sep1 (i j) (h : b.d i ∣ b.d j) : i=j :=
  b.sep _ _ (dvd_mul_of_dvd_right h _)

/-- Group all parts by a base length dividing them. Each group must contain the base
length itself. After its removal the weight equation forces the residual level to
be at most two, so the four states exhaust all possibilities. -/
theorem cover (μ : Nat.Partition b.total) (hm : b.valid μ.parts) :
    ∃ x, b.part x = μ := by
  obtain ⟨m,he⟩ := group_parts b.d μ.parts hm.1
  have hp (i : I) (n) (hn : n ∈ m i) : 0 < n := by
    have h : b.d i*n ∈ μ.parts := by
      rw [he]
      exact Multiset.mem_sum.mpr ⟨i,mem_univ _,Multiset.mem_map.mpr ⟨n,hn,rfl⟩⟩
    exact Nat.pos_of_mul_pos_left (μ.parts_pos h)
  have ho (i : I) : 1 ∈ m i := by
    have hi := hm.2 i
    rw [he] at hi
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp hi
    obtain ⟨a,ha,h⟩ := Multiset.mem_map.mp hj
    obtain rfl := b.sep1 j i ⟨a,h.symm⟩
    rwa [show (1:ℕ)=a from Nat.eq_of_mul_eq_mul_left (b.pos _) ((mul_one _).trans h.symm)]
  let r (i : I) := (m i).sum - 1
  have er (i : I) : (m i).sum = 1 + r i := by
    have ht := Multiset.le_sum_of_mem (ho i)
    unfold r;omega
  have hs := μ.parts_sum
  rw [he,Multiset.sum_sum] at hs
  simp only [multsum,er,mul_add,mul_one,sum_add_distrib,total] at hs
  have hc : cost b.d r = b.R := Nat.add_left_cancel hs
  have hh (i : I) : (m i).sum ≤ 3 := by rw [er];have := b.bound _ hc i;omega
  choose z hz using fun i => mini_complete (m i) (hp i) (ho i) (hh i)
  have hz' : profile z = r := by
    funext i
    have h := mini_sum (z i)
    rw [hz,er] at h
    exact Nat.add_left_cancel h.symm
  obtain ⟨x,hx⟩ := b.surj z (by rw [hz'];exact hc)
  refine ⟨x,Nat.Partition.ext ?_⟩
  change b.bag x = μ.parts
  unfold bag pkg
  simp only [hx,hz,he]

end Design
end
end OMA.Aux_S_mo_66311.Gadget

/-! ## Class functions and the Jacobi–Trudi expansion -/

namespace OMA.Aux_S_mo_66311
section Helpers
open OMA.S_mo_66311

lemma symmetricPowerCharacter_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symmetricPowerCharacter σ 0 = 1 := by
  unfold symmetricPowerCharacter
  simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero]
  have hflt : ((Finset.univ : Finset (Sym (Fin n) 0)).filter (fun s => Sym.map σ s = s)) =
      Finset.univ := by
    ext s
    simp [Subsingleton.elim (Sym.map σ s) s]
  rw [hflt]
  simp

lemma symmetricPowerCharacter_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) {d : ℤ} (hd : d < 0) :
    symmetricPowerCharacter σ d = 0 := by
  unfold symmetricPowerCharacter
  simp [hd]

lemma symmetricPowerCharacter_conj {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (d : ℤ) :
    symmetricPowerCharacter (τ * σ * τ⁻¹) d = symmetricPowerCharacter σ d := by
  unfold symmetricPowerCharacter
  split_ifs with hd
  · rfl
  · congr 1
    let τi : Equiv.Perm (Fin n) := τ⁻¹
    apply Finset.card_bij (fun s _ => Sym.map τi s)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      calc Sym.map σ (Sym.map τi s)
        _ = Sym.map (fun x => σ (τi x)) s := Sym.map_map _ _ _
        _ = Sym.map (fun x => τi ((τ * σ * τ⁻¹) x)) s := by
            congr 1; ext x; simp [τi, Equiv.Perm.mul_apply]
        _ = Sym.map τi (Sym.map (τ * σ * τ⁻¹) s) := (Sym.map_map _ _ _).symm
        _ = Sym.map τi s := by rw [hs.2]
    · intro s₁ _ s₂ _ heq
      calc s₁ = Sym.map (fun x => τ (τi x)) s₁ := by
            have : (fun x => τ (τi x)) = id := by ext x; simp [τi]
            rw [this]; exact (Sym.map_id' s₁).symm
        _ = Sym.map τ (Sym.map τi s₁) := (Sym.map_map _ _ _).symm
        _ = Sym.map τ (Sym.map τi s₂) := by rw [heq]
        _ = Sym.map (fun x => τ (τi x)) s₂ := Sym.map_map _ _ _
        _ = s₂ := by
            have : (fun x => τ (τi x)) = id := by ext x; simp [τi]
            rw [this]; exact Sym.map_id' s₂
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨Sym.map τ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · calc Sym.map (τ * σ * τ⁻¹) (Sym.map τ s)
          _ = Sym.map (fun x => (τ * σ * τ⁻¹) (τ x)) s := Sym.map_map _ _ _
          _ = Sym.map (fun x => τ (σ x)) s := by
              congr 1; ext x; simp [Equiv.Perm.mul_apply]
          _ = Sym.map τ (Sym.map σ s) := (Sym.map_map _ _ _).symm
          _ = Sym.map τ s := by rw [hs.2]
      · calc Sym.map τi (Sym.map τ s)
          _ = Sym.map (fun x => τi (τ x)) s := Sym.map_map _ _ _
          _ = s := by
              have : (fun x => τi (τ x)) = id := by ext x; simp [τi]
              rw [this]; exact Sym.map_id' s

lemma schurCharacter_conj {k n : ℕ} (shape : Nat.Partition k) (τ σ : Equiv.Perm (Fin n)) :
    schurCharacter shape (τ * σ * τ⁻¹) = schurCharacter shape σ := by
  unfold schurCharacter
  simp only [symmetricPowerCharacter_conj]

-- Cycle partition of a permutation in Perm (Fin n)
private def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
  parts_pos := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · have := Equiv.Perm.two_le_of_mem_cycleType hx; omega
    · rw [Multiset.mem_replicate] at hx; omega
  parts_sum := by
    rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.support.card ≤ n := by
      calc σ.support.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega

lemma cyclePartition_eq_imp_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : cyclePartition σ = cyclePartition τ) : IsConj σ τ := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq]
  have hp : (cyclePartition σ).parts.filter (2 ≤ ·) = (cyclePartition τ).parts.filter (2 ≤ ·) := by
    rw [h]
  have hflt : ∀ ρ : Equiv.Perm (Fin n), (cyclePartition ρ).parts.filter (2 ≤ ·) = ρ.cycleType := by
    intro ρ
    unfold cyclePartition
    rw [Multiset.filter_add]
    have h1 : ρ.cycleType.filter (2 ≤ ·) = ρ.cycleType :=
      Multiset.filter_eq_self.mpr (fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    have h2 : (Multiset.replicate (n - ρ.support.card) 1).filter (2 ≤ ·) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [Multiset.mem_replicate] at ha
      omega
    rw [h1, h2, add_zero]
  rwa [hflt σ, hflt τ] at hp

lemma schurCharacter_eq_of_cyclePartition_eq {k n : ℕ} (shape : Nat.Partition k)
    {σ τ : Equiv.Perm (Fin n)} (h : cyclePartition σ = cyclePartition τ) :
    schurCharacter shape σ = schurCharacter shape τ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp (cyclePartition_eq_imp_isConj h).symm
  exact schurCharacter_conj shape u τ

private def hProd {k n : ℕ} (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (shape.parts.map (fun d : ℕ =>
    (((Finset.univ : Finset (Sym (Fin n) d)).filter
      (fun s => Sym.map σ s = s)).card : ℂ))).prod

lemma list_coe_eq_univ_map_get {α : Type*} (l : List α) :
    (↑l : Multiset α) = (Finset.univ : Finset (Fin l.length)).val.map l.get := by
  have h1 : (Finset.univ : Finset (Fin l.length)).val = ↑(List.finRange l.length) := by
    ext i
    simp
  rw [h1, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

lemma jt_perm_partition {k : ℕ} (shape : Nat.Partition k)
    (π : Equiv.Perm (Fin (shape.parts.sort (· ≥ ·)).length))
    (hnonneg : ∀ i : Fin (shape.parts.sort (· ≥ ·)).length,
      0 ≤ ((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) :
    ∃ μ : Nat.Partition k,
      μ.parts = (((Finset.univ : Finset (Fin (shape.parts.sort (· ≥ ·)).length)).val.map
        (fun i => (((shape.parts.sort (· ≥ ·)).get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat)).filter
        (0 < ·)) := by
  let rows := shape.parts.sort (· ≥ ·)
  let L := rows.length
  let d : Fin L → ℕ := fun i =>
    ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat
  have hd_sum_z : (∑ i : Fin L, (d i : ℤ)) = (k : ℤ) := by
    have hd_eq : ∀ i : Fin L, (d i : ℤ) = (rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ) :=
      fun i => Int.toNat_of_nonneg (hnonneg i)
    simp_rw [hd_eq]
    have hperm_sum : (∑ i : Fin L, ((π i).val : ℤ)) = ∑ i : Fin L, (i.val : ℤ) :=
      Equiv.Perm.sum_comp π Finset.univ (fun j : Fin L => (j.val : ℤ)) (by simp)
    have hrows_sum : (∑ i : Fin L, rows.get i) = k := by
      have hc : ((Finset.univ : Finset (Fin L)).val.map rows.get).sum = ∑ i : Fin L, rows.get i := rfl
      rw [← hc, ← list_coe_eq_univ_map_get rows, Multiset.sort_eq, shape.parts_sum]
    have hrows_sum_z : (∑ i : Fin L, (rows.get i : ℤ)) = (k : ℤ) := by exact_mod_cast hrows_sum
    calc ∑ i : Fin L, ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ))
      _ = (∑ i : Fin L, (rows.get i : ℤ)) - (∑ i : Fin L, (i.val : ℤ)) +
            (∑ i : Fin L, ((π i).val : ℤ)) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (k : ℤ) := by rw [hperm_sum, hrows_sum_z]; ring
  have hd_sum : ((Finset.univ : Finset (Fin L)).val.map d).sum = k := by
    change (∑ i : Fin L, d i) = k
    exact_mod_cast hd_sum_z
  let ms : Multiset ℕ := ((Finset.univ : Finset (Fin L)).val.map d).filter (0 < ·)
  have hms_sum : ms.sum = k := by
    have hsplit := Multiset.filter_add_not (0 < ·) ((Finset.univ : Finset (Fin L)).val.map d)
    have hzero : (((Finset.univ : Finset (Fin L)).val.map d).filter (fun x => ¬ 0 < x)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rw [Multiset.mem_filter] at hx
      omega
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, hzero, add_zero, hd_sum] at this
    exact this
  exact ⟨{ parts := ms
           parts_pos := fun {x} hx => (Multiset.mem_filter.mp hx).2
           parts_sum := hms_sum }, rfl⟩

lemma jtDet_linear {k n : ℕ} (shape : Nat.Partition k) :
    ∃ c : Nat.Partition k → ℂ,
      (∀ σ : Equiv.Perm (Fin n),
        (schurCharacter shape σ : ℂ) = ∑ μ : Nat.Partition k, c μ * hProd μ σ) := by
  classical
  let rows := shape.parts.sort (· ≥ ·)
  let L := rows.length
  let valid (π : Equiv.Perm (Fin L)) : Prop :=
    ∀ i : Fin L, 0 ≤ (rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)
  let partOf (π : Equiv.Perm (Fin L)) (h : valid π) : Nat.Partition k :=
    Classical.choose (jt_perm_partition shape π h)
  have hpartOf (π : Equiv.Perm (Fin L)) (h : valid π) :
      (partOf π h).parts = (((Finset.univ : Finset (Fin L)).val.map
        (fun i => ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat)).filter (0 < ·)) :=
    Classical.choose_spec (jt_perm_partition shape π h)
  let c : Nat.Partition k → ℂ := fun μ =>
    ∑ π ∈ Finset.univ.attach,
      if h : valid π.1 then
        if partOf π.1 h = μ then (Equiv.Perm.sign π.1 : ℤ) else 0
      else 0
  refine ⟨c, ?_⟩
  · -- `schurCharacter shape σ = ∑ μ, c μ * hProd μ σ`
    intro σ
    dsimp [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold schurCharacter
    change ((Matrix.of fun (i j : Fin L) =>
      symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det : ℂ) = _
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    push_cast
    rw [← Finset.sum_attach Finset.univ]
    apply Finset.sum_congr rfl
    rintro ⟨π, _⟩ _
    by_cases hv : valid π
    · simp_rw [dif_pos hv, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ (partOf π hv)]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      -- Show `∏ i, symmetricPowerCharacter σ (...) = hProd (partOf π hv) σ`
      unfold hProd
      rw [hpartOf π hv]
      let d : Fin L → ℕ := fun i => ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)).toNat
      let f : ℕ → ℂ := fun m => (((Finset.univ : Finset (Sym (Fin n) m)).filter (fun s => Sym.map σ s = s)).card : ℂ)
      have hlhs : (∏ i : Fin L, (symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) : ℂ)) =
          ∏ i : Fin L, f (d i) := by
        apply Finset.prod_congr rfl
        intro i _
        have hnn := hv i
        unfold symmetricPowerCharacter
        rw [if_neg (by omega)]
        rfl
      rw [hlhs]
      have hf0 : f 0 = 1 := by
        have := symmetricPowerCharacter_zero σ
        unfold symmetricPowerCharacter at this
        simp only [lt_irrefl, ↓reduceIte, Int.toNat_zero] at this
        dsimp [f]
        exact_mod_cast this
      have hsplit := Multiset.filter_add_not (0 < ·) ((Finset.univ : Finset (Fin L)).val.map d)
      have hprod_all : (((Finset.univ : Finset (Fin L)).val.map d).map f).prod = ∏ i : Fin L, f (d i) := by
        rw [Multiset.map_map]
        rfl
      conv_lhs => rw [← hprod_all, ← hsplit, Multiset.map_add, Multiset.prod_add]
      have hprod_zero : ((((Finset.univ : Finset (Fin L)).val.map d).filter (fun x => ¬ 0 < x)).map f).prod = 1 := by
        apply Multiset.prod_eq_one
        intro z hz
        rw [Multiset.mem_map] at hz
        rcases hz with ⟨x, hx, rfl⟩
        rw [Multiset.mem_filter] at hx
        have hx0 : x = 0 := by omega
        rw [hx0, hf0]
      rw [hprod_zero, mul_one]
    · simp_rw [dif_neg hv, zero_mul, Finset.sum_const_zero]
      dsimp [valid] at hv
      push Not at hv
      rcases hv with ⟨i₀, hi₀⟩
      have hz : (symmetricPowerCharacter σ ((rows.get i₀ : ℤ) - (i₀.val : ℤ) + ((π i₀).val : ℤ)) : ℂ) = 0 := by
        exact_mod_cast symmetricPowerCharacter_neg σ hi₀
      have hprod0 : (∏ i : Fin L, (symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + ((π i).val : ℤ)) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hz
      simpa using hprod0

end Helpers

/-! ## Fixed multisets of a permutation with prescribed cycles -/

open scoped BigOperators

namespace SchurCycleTest

noncomputable section

open Finset

abbrev Vert {β : Type} (w : β → ℕ) := Σ j : β, Fin (w j)

def rotate {β : Type} (w : β → ℕ) : Equiv.Perm (Vert w) :=
  Equiv.sigmaCongrRight fun j => finRotate (w j)

private lemma sum_count {α : Type} [Fintype α] [DecidableEq α] (s : Multiset α) :
    ∑ i : α, s.count i = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, sum_add_distrib, ih]
    simp

private lemma cnt_const {β : Type} [DecidableEq β] {w : β → ℕ} (hw : ∀ j, 0 < w j)
    {d : ℕ} (s : Sym (Vert w) d) (hs : Sym.map (rotate w) s = s)
    (j : β) (i : Fin (w j)) :
    s.1.count ⟨j,i⟩ = s.1.count ⟨j,⟨0,hw j⟩⟩ := by
  have step (x : Vert w) : s.1.count (rotate w x) = s.1.count x := by
    conv_lhs => rw [← congrArg Subtype.val hs]
    exact Multiset.count_map_eq_count' (rotate w) s.1 (rotate w).injective x
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < w j := by omega
    specialize ih hlt
    have e : rotate w (⟨j,⟨i,hlt⟩⟩ : Vert w) = ⟨j,⟨i+1,hi⟩⟩ := by
      change (⟨j,finRotate (w j) ⟨i,hlt⟩⟩ : Vert w) = _
      have aux (n i : ℕ) (h : i+1 < n) :
          (finRotate n ⟨i, by omega⟩).val = i+1 := by
        cases n with
        | zero => omega
        | succ n => exact congrArg Fin.val (finRotate_of_lt (by omega))
      have ei := aux (w j) i hi
      congr 1
      exact Fin.ext ei
    rw [← e, step, ih]

abbrev oneRow {β : Type} [Fintype β] (K d : ℕ) (w : β → ℕ) :=
  {u : β → Fin (K+1) // ∑ j : β, w j * (u j).val = d}

private lemma sum_rep {β : Type} [Fintype β] [DecidableEq β] (w : β → ℕ)
    (v : β → ℕ) :
    (((Finset.univ : Finset (Vert w)).val).bind fun x =>
      Multiset.replicate (v x.1) x).count = fun x => v x.1 := by
  funext x
  classical
  have e : (Multiset.bind (Finset.univ : Finset (Vert w)).val fun y =>
      Multiset.replicate (v y.1) y).count x =
      ∑ y : Vert w, (Multiset.replicate (v y.1) y).count x := by
    rw [Finset.sum, Multiset.count_bind]
  rw [e, Finset.sum_eq_single x]
  · simp
  · intro j hj hne
    simp [Multiset.count_replicate, hne]
  · simp

def fixedEquiv {β : Type} [Fintype β] [DecidableEq β] (K d : ℕ) (hd : d ≤ K)
    (w : β → ℕ) (hw : ∀ j, 0 < w j) :
    {s : Sym (Vert w) d // Sym.map (rotate w) s = s} ≃ oneRow K d w := by
  classical
  let c (s : Sym (Vert w) d) (j : β) := s.1.count (⟨j,⟨0,hw j⟩⟩ : Vert w)
  let m (v : β → Fin (K+1)) : Multiset (Vert w) :=
    (Finset.univ : Finset (Vert w)).val.bind fun x => Multiset.replicate (v x.1).val x
  have cm (v) (x : Vert w) : (m v).count x = (v x.1).val := congrFun (sum_rep w (fun j => (v j).val)) x
  have count_formula (v : β → ℕ) :
      ∑ x : Vert w, v x.1 = ∑ j : β, w j * v j := by
    rw [Fintype.sum_sigma]
    simp
  refine {
    toFun := fun s => ⟨fun j => ⟨c s.1 j,
      (Multiset.count_le_card _ _).trans_lt (by change s.1.1.card < K+1; rw [s.1.2]; omega)⟩, ?_⟩
    invFun := fun v => ⟨⟨m v.1, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change ∑ j : β, w j * c s.1 j = d
    rw [← count_formula]
    calc
      ∑ x : Vert w, c s.1 x.1 = ∑ x : Vert w, s.1.1.count x := by
        apply Finset.sum_congr rfl
        rintro ⟨j,i⟩ _
        exact (cnt_const hw s.1 s.2 j i).symm
      _ = d := (sum_count s.1.1).trans s.1.2
  · rw [← sum_count, show ∑ x : Vert w, Multiset.count x (m v.1) =
        ∑ x : Vert w, (v.1 x.1).val from Finset.sum_congr rfl (fun x _ => cm v.1 x),
        count_formula (fun j => (v.1 j).val)]
    exact v.2
  · apply Sym.coe_injective
    change Multiset.map (rotate w) (m v.1) = m v.1
    ext x
    obtain ⟨y,rfl⟩ := (rotate w).surjective x
    rw [Multiset.count_map_eq_count' _ _ (rotate w).injective, cm, cm]
    rfl
  · intro s
    apply Subtype.ext
    apply Sym.coe_injective
    change m _ = _
    ext x
    rcases x with ⟨j,i⟩
    rw [cm]
    exact (cnt_const hw s.1 s.2 j i).symm
  · intro v
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact cm v.1 ⟨j,⟨0,hw j⟩⟩

variable {α β : Type} [Fintype α] [Fintype β]

def shapeList {d : ℕ} (p : Nat.Partition d) : List ℕ :=
  p.parts.sort (· ≥ ·)

lemma shape_sum {d : ℕ} (p : Nat.Partition d) :
    ∑ i : Fin (shapeList p).length, (shapeList p).get i = d := by
  rw [← List.sum_ofFn, List.ofFn_get, shapeList, ← Multiset.sum_coe,
    Multiset.sort_eq, p.parts_sum]

lemma shape_get_mem {d : ℕ} (p : Nat.Partition d)
    (i : Fin (shapeList p).length) : (shapeList p).get i ∈ p.parts := by
  simpa [shapeList] using List.get_mem (shapeList p) i

def equiv_fixed_transport {γ δ : Type} [Fintype γ] [Fintype δ]
    (e : γ ≃ δ) (p : Equiv.Perm γ) (d : ℕ) :
    {s : Sym γ d // Sym.map p s = s} ≃
      {s : Sym δ d // Sym.map (e.permCongr p) s = s} where
  toFun s := ⟨Sym.map e s.1, by
    rw [Sym.map_map, show (e.permCongr p : δ → δ) ∘ e = e ∘ p from by
      funext x; simp [Equiv.permCongr]]
    rw [← Sym.map_map, s.2]⟩
  invFun s := ⟨Sym.map e.symm s.1, by
    rw [Sym.map_map, show (p : γ → γ) ∘ e.symm = e.symm ∘ (e.permCongr p : δ → δ) from by
      funext x; simp [Equiv.permCongr]]
    rw [← Sym.map_map, s.2]⟩
  left_inv s := by ext1; simp [Sym.map_map]
  right_inv s := by ext1; simp [Sym.map_map]

end
end SchurCycleTest
end OMA.Aux_S_mo_66311

/-! ## The Newton recurrence by marking a cycle and deleting copies -/

namespace OMA.Aux_S_mo_66311
open Finset SchurCycleTest
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {d k q : ℕ} {w : ι → ℕ}

def rowset (k d : ℕ) (w : ι → ℕ) : Finset (ι → Fin (k+1)) :=
  univ.filter fun u => ∑ i, w i * (u i).val = d

@[simp] theorem mem_rowset {u : ι → Fin (k+1)} :
    u ∈ rowset k d w ↔ ∑ i, w i * (u i).val = d := by simp [rowset]

theorem wt_sum (w : ι → ℕ) (u : ι → Fin (k+1)) (i : ι) (x : Fin (k+1)) :
    (∑ j, w j * (Function.update u i x j).val) + w i * (u i).val =
      (∑ j, w j * (u j).val) + w i * x.val := by
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => w j * (u j).val)
    (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, w j * (Function.update u i x j).val) =
      ∑ j ∈ univ.erase i, w j * (u j).val := by
    apply sum_congr rfl
    intro j hj; rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, Function.update_self]; omega

theorem tag_remove (i : ι) (hw : 0 < w i)
    (hd : d ≤ k) (hq : q ≤ d) (he : w i ∣ q) :
    ((rowset k d w).filter fun u => q ≤ w i * (u i).val).card =
      (rowset k (d-q) w).card := by
  let a := q / w i
  have haq : w i * a = q := Nat.mul_div_cancel' he
  have ha (u : ι → Fin (k+1)) (hu : u ∈ rowset k (d-q) w) :
      (u i).val + a < k+1 := by
    have hle := single_le_sum (f := fun j => w j * (u j).val)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [mem_rowset.mp hu] at hle
    have h := Nat.mul_le_mul_right ((u i).val + a) (show 1 ≤ w i from hw)
    rw [Nat.mul_add (w i),haq,one_mul] at h
    omega
  refine card_bij' (fun u _ => Function.update u i ⟨(u i).val - a,lt_of_le_of_lt (Nat.sub_le _ _) (u i).isLt⟩)
    (fun u hu => Function.update u i ⟨(u i).val + a, ha u hu⟩) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨h,hq'⟩ := mem_filter.mp hu
    rw [mem_rowset] at h ⊢
    have hm := wt_sum w u i ⟨(u i).val-a,lt_of_le_of_lt (Nat.sub_le _ _) (u i).isLt⟩
    simp only [h,Nat.mul_sub,haq] at hm
    omega
  · intro u hu
    have hm := wt_sum w u i ⟨(u i).val+a,ha u hu⟩
    rw [mem_rowset.mp hu] at hm
    simp only [Nat.mul_add,haq] at hm
    rw [mem_filter,mem_rowset,Function.update_self,Nat.mul_add,haq]
    omega
  · intro u hu
    have hn : a ≤ (u i).val := by
      exact (Nat.le_of_mul_le_mul_left (haq.le.trans (mem_filter.mp hu).2) hw)
    simp [Nat.sub_add_cancel hn]
  · intro u hu; simp

theorem tag_count {a b : ℕ} (ha : 0 < a) (hab : a*b ≤ d) :
    ∑ q ∈ Icc 1 d, (if a ∣ q then (if q ≤ a*b then 1 else 0) else 0 : ℕ) = b := by
  simp_rw [← ite_and]
  rw [sum_boole,Nat.cast_id]
  let f := fun m => a*m
  have hi : Function.Injective f := by
    intro x y e; exact Nat.eq_of_mul_eq_mul_left ha e
  have he : ((Icc 1 d).filter fun q => a ∣ q ∧ q ≤ a*b) =
      (Icc 1 b).image f := by
    ext q
    rw [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hq,_⟩,⟨m,rfl⟩,h⟩
      exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hq,Nat.le_of_mul_le_mul_left h ha⟩,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
      have h := Nat.mul_le_mul_left a h₂
      exact ⟨⟨Nat.mul_pos ha h₁,h.trans hab⟩,dvd_mul_right _ _,h⟩
  rw [he,card_image_of_injective _ hi,Nat.card_Icc]; omega

def mark (w : ι → ℕ) (q : ℕ) := ∑ i, if w i ∣ q then w i else 0

theorem mark_identity (hw : ∀ i, 0 < w i) (hd : d ≤ k) :
    ∑ q ∈ Icc 1 d, mark w q * (rowset k (d-q) w).card = d * (rowset k d w).card := by
  unfold mark
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ i, w i * ∑ u ∈ rowset k d w, (u i).val := by
      apply sum_congr rfl
      intro i _
      have aux (q) (hq : q ∈ Icc 1 d) :
          (if w i ∣ q then w i else 0) * (rowset k (d-q) w).card =
          w i * ∑ u ∈ rowset k d w, if w i ∣ q then (if q ≤ w i * (u i).val then 1 else 0) else 0 := by
        by_cases h : w i ∣ q
        · simp only [if_pos h,← tag_remove i (hw i) hd (mem_Icc.mp hq).2 h,card_filter]
        · simp [h]
      rw [sum_congr rfl aux, ← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro u hu
      apply tag_count (hw i)
      rw [← mem_rowset.mp hu]
      exact single_le_sum (f := fun j => w j * (u j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ _u ∈ rowset k d w, d := sum_congr rfl (fun u hu => mem_rowset.mp hu)
        _ = _ := by simp [mul_comm]

abbrev Cy (ν : Nat.Partition k) := Fin (shapeList ν).length
def cw (ν : Nat.Partition k) : Cy ν → ℕ := (shapeList ν).get

theorem cw_pos (ν : Nat.Partition k) (i : Cy ν) : 0 < cw ν i :=
  ν.parts_pos (shape_get_mem ν i)

def perm (ν : Nat.Partition k) : Equiv.Perm (Fin k) :=
  let e : Vert (cw ν) ≃ Fin k := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]; refine Eq.trans ?_ (shape_sum ν); apply sum_congr rfl; intro i _; exact Fintype.card_fin _)
  e.permCongr (rotate (cw ν))

def power (q : ℕ) (ν : Nat.Partition k) : ℂ := mark (cw ν) q
def symh (q : ℕ) (ν : Nat.Partition k) : ℂ := (rowset k q (cw ν)).card

theorem symh_eq (ν : Nat.Partition k) (hd : d ≤ k) : symh d ν =
    (((univ : Finset (Sym (Fin k) d)).filter fun s => Sym.map (perm ν) s = s).card : ℂ) := by
  let e : Vert (cw ν) ≃ Fin k := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]; refine Eq.trans ?_ (shape_sum ν); apply sum_congr rfl; intro i _; exact Fintype.card_fin _)
  let E := (fixedEquiv k d hd (cw ν) (cw_pos ν)).symm.trans
     (equiv_fixed_transport e (rotate (cw ν)) d)
  have h : Fintype.card (oneRow k d (cw ν)) = (rowset k d (cw ν)).card :=
    Fintype.card_subtype _
  unfold symh
  rw [← h,Fintype.card_congr E]
  congr 1
  apply Fintype.card_of_subtype
  intro x; rw [mem_filter, and_iff_right (mem_univ x)]; rfl

theorem symh_zero (ν : Nat.Partition k) : symh 0 ν = 1 := by
  have he : rowset k 0 (cw ν) = {0} := by
    ext u
    rw [mem_rowset,mem_singleton]
    constructor
    · intro h
      funext i; apply Fin.ext
      have h' := single_le_sum (f := fun j => cw ν j * (u j).val)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [h] at h'
      exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h')).resolve_left (cw_pos ν i).ne'
    · rintro rfl; simp
  simp [symh,he]

theorem recur (ν : Nat.Partition k) (hp : 0 < d) (hd : d ≤ k) :
    power d ν = d * symh d ν - ∑ q ∈ Ico 1 d, power q ν * symh (d-q) ν := by
  have h : (∑ q ∈ Icc 1 d, power q ν * symh (d-q) ν) = d * symh d ν := by
    unfold power symh
    exact_mod_cast mark_identity (cw_pos ν) hd
  rw [show Icc 1 d = insert d (Ico 1 d) by ext; simp; omega, sum_insert (by simp), Nat.sub_self, symh_zero,
    mul_one] at h
  exact eq_sub_of_add_eq h

end
end OMA.Aux_S_mo_66311

/-! ## The power-sum and complete symmetric function matrices -/

namespace OMA.Aux_S_mo_66311
open Finset
noncomputable section
open scoped Classical
variable {k : ℕ}

def table (f : ℕ → Nat.Partition k → ℂ) (l : Multiset ℕ) (ν : Nat.Partition k) :=
  (l.map (fun d => f d ν)).prod
def pmat (μ ν : Nat.Partition k) := table power μ.parts ν
def hmat (μ ν : Nat.Partition k) := table symh μ.parts ν

@[simp] theorem table_nil (f : ℕ → Nat.Partition k → ℂ) (ν : Nat.Partition k) :
    table f 0 ν = 1 := by simp [table]

@[simp] theorem table_cons (f : ℕ → Nat.Partition k → ℂ) (d : ℕ) (s : Multiset ℕ) (ν) :
    table f (d ::ₘ s) ν = f d ν * table f s ν := by simp [table]

def supported (m : Multiset ℕ) := ∀ {j : ℕ}, j ∈ m → 0 < j

end
end OMA.Aux_S_mo_66311

namespace OMA.Aux_S_mo_66311
open Finset SchurCycleTest
noncomputable section
open scoped Classical
variable {k : ℕ}

def up (μ : Nat.Partition k) := (Icc 1 k).filter (fun j => ∃ d ∈ μ.parts, d ∣ j)

theorem mark_parts (ν : Nat.Partition k) (j : ℕ) :
    mark (cw ν) j = (ν.parts.map (fun d => if d ∣ j then d else 0)).sum := by
  let f (d : ℕ) := if d ∣ j then d else 0
  change (∑ i : Fin (shapeList ν).length, f ((shapeList ν).get i)) = _
  rw [← List.sum_ofFn]
  have he := List.ofFn_getElem_eq_map (shapeList ν) f
  change List.ofFn (fun i : Fin (shapeList ν).length => f ((shapeList ν).get i)) = _ at he
  rw [he, ← Multiset.sum_coe, ← Multiset.map_coe, shapeList, Multiset.sort_eq]

theorem up_incl {μ ν : Nat.Partition k} (h : pmat μ ν ≠ 0) : up μ ⊆ up ν := by
  intro j hj
  obtain ⟨hj',d,hd,hdiv⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj',?_⟩
  by_contra he
  have hz : mark (cw ν) d = 0 := by
    unfold mark
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro e
    exact he ⟨_,shape_get_mem ν i,dvd_trans e hdiv⟩
  apply h
  unfold pmat table
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨d,hd,by simp [power,hz]⟩

end
end OMA.Aux_S_mo_66311

/-! ## Evaluation on the selected partitions -/

namespace OMA.Aux_S_mo_66311.Gadget
open Finset
noncomputable section
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

theorem mmap {U V L : Type} (f : U → V) (a : L → Multiset U) (s : Finset L) :
    (∑ i ∈ s, a i).map f = ∑ i ∈ s, (a i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

def piece (a : Fin 4) (m : ℕ) :=
  ((mini a).map fun j => if j ∣ m then j else 0).sum

theorem piece_inj : ∀ a b, piece a 1 = piece b 1 → piece a 2 = piece b 2 → a=b := by decide
theorem piece_pos : ∀ a, 0 < piece a 1 := by decide

theorem piece_eval : ∀ a b, ((mini a).map (fun j => (piece b j : ℚ))).prod =
    (piece b 1 : ℚ) * htab a b := by decide +kernel

namespace Design
variable (b : Design I X)

theorem measure (x : X) (i : I) {m : ℕ} (hm : m ∣ 2) :
    mark (cw (b.part x)) (b.d i*m) = b.d i * piece (b.state x i) m := by
  rw [mark_parts]
  change ((b.bag x).map _).sum = _
  rw [bag,mmap,Multiset.sum_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [pkg,Multiset.map_map]
    have h := Multiset.sum_map_mul_left (s:=mini (b.state x i)) (a:=b.d i)
      (f:=fun j => if j ∣ m then j else 0)
    simpa [piece,Function.comp_def,Nat.mul_dvd_mul_iff_left (b.pos i),mul_ite] using h
  · intro j _ hji
    rw [Multiset.sum_eq_zero_iff]
    intro u hu
    obtain ⟨n,hn,rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hn
    exact if_neg fun e => hji (b.sep j i (dvd_trans (dvd_mul_right _ _)
      (dvd_trans e ((Nat.mul_comm (b.d i) 2) ▸ (Nat.mul_dvd_mul_left (b.d i) hm)))))

theorem part_inj : Function.Injective b.part := by
  intro x y h
  apply b.inj
  funext i
  have he (m : ℕ) (hm : m ∣ 2) : piece (b.state x i) m = piece (b.state y i) m := by
    apply Nat.eq_of_mul_eq_mul_left (b.pos i)
    rw [← b.measure x i hm,← b.measure y i hm,h]
  exact piece_inj _ _ (he _ (one_dvd _)) (he _ (dvd_refl _))

def rowScale (x : X) : ℂ := ∏ i, (b.d i : ℂ) ^ (mini (b.state x i)).card
def colScale (y : X) : ℂ := ∏ i, (piece (b.state y i) 1 : ℂ)

theorem col_ne (y : X) : b.colScale y ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by
  exact_mod_cast (piece_pos _).ne'

theorem eval_at (x y : X) (i : I) :
    ((pkg (b.d i) (b.state x i)).map (fun m => power m (b.part y))).prod =
     (b.d i : ℂ)^(mini (b.state x i)).card * ((piece (b.state y i) 1 : ℂ) *
       (htab (b.state x i) (b.state y i) : ℂ)) := by
  let t := mini (b.state x i)
  rw [pkg,Multiset.map_map]
  have he : t.map ((fun m => power m (b.part y)) ∘ (b.d i * ·)) =
      t.map (fun j => (b.d i : ℂ) * (piece (b.state y i) j : ℂ)) := by
    apply Multiset.map_congr rfl
    intro j hj
    have hm : j ∣ 2 := by rcases mini_entries _ _ hj with rfl|rfl <;> decide
    simp [power,b.measure y i hm]
  rw [he,Multiset.prod_map_mul]
  simp only [Multiset.map_const', Multiset.prod_replicate,t]
  congr 1
  have hh := congrArg (Rat.cast : ℚ → ℂ) (piece_eval (b.state x i) (b.state y i))
  simpa [Rat.cast_multiset_prod,Multiset.map_map,Function.comp_def] using hh

/-- The mandatory parts give a positive column scaling. The base lengths contribute
powers depending only on the row. All remaining factors are the local matrices. -/
theorem eval (x y : X) : pmat (b.part x) (b.part y) =
    b.rowScale x * (b.colScale y * ((∏ i, htab (b.state x i) (b.state y i) : ℚ) : ℂ)) := by
  change ((b.bag x).map _).prod = _
  rw [bag,mmap,Multiset.prod_sum]
  simp only [b.eval_at,prod_mul_distrib,rowScale,colScale,Rat.cast_prod]

theorem singular :
    ∃ v : X → ℂ, v ≠ 0 ∧ ∀ x, ∑ y, pmat (b.part x) (b.part y) * v y = 0 := by
  refine ⟨fun y => (b.coeff y : ℂ) / b.colScale y,?_,?_⟩
  · intro h
    obtain ⟨y,hy⟩ := b.nonzero
    exact (div_ne_zero (by exact_mod_cast hy) (b.col_ne y)) (congrFun h y)
  · intro x
    have h := congrArg (Rat.cast : ℚ → ℂ) (b.kill x)
    rw [Rat.cast_sum,Rat.cast_zero] at h
    rw [← mul_zero (b.rowScale x),← h,mul_sum]
    apply sum_congr rfl; intro y _
    rw [b.eval,Rat.cast_mul]
    field_simp [b.col_ne y]

end Design
end
end OMA.Aux_S_mo_66311.Gadget

/-! ## A singular diagonal block forces singularity of the entire matrix -/

namespace OMA.Aux_S_mo_66311.Gadget.Design
open Finset Matrix
noncomputable section
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] (b : Design I X)

/-- The middle block consists precisely of the selected partitions. Label zero means
that some mandatory part is missing. Label two means there is an unsupported part. -/
def rank (μ : Nat.Partition b.total) : ℕ :=
  if ∀ n ∈ μ.parts, ∃ i, b.d i ∣ n then
    if ∀ i, b.d i ∈ μ.parts then 1 else 0
  else 2

theorem rank_one (μ : Nat.Partition b.total) : b.rank μ = 1 ↔ b.valid μ.parts := by
  unfold rank valid;split_ifs <;> simp_all

theorem rank_part (x : X) : b.rank (b.part x) = 1 := (b.rank_one _).mpr (b.bag_valid x)

theorem upper (μ ν : Nat.Partition b.total) (h : pmat μ ν ≠ 0) : b.rank μ ≤ b.rank ν := by
  have he (n) (hn : n ∈ μ.parts) : ∃ j ∈ ν.parts, j ∣ n := by
    have hh : n ∈ up μ := mem_filter.mpr ⟨mem_Icc.mpr
      ⟨μ.parts_pos hn,(Multiset.le_sum_of_mem hn).trans μ.parts_sum.le⟩,n,hn,dvd_refl n⟩
    exact (mem_filter.mp (up_incl h hh)).2
  by_cases hv : ∀ n ∈ ν.parts, ∃ i, b.d i ∣ n
  · have hu : ∀ n ∈ μ.parts, ∃ i, b.d i ∣ n := by
      intro n hn
      obtain ⟨j,hj,hd⟩ := he n hn
      obtain ⟨i,hi⟩ := hv j hj
      exact ⟨i,dvd_trans hi hd⟩
    have ht (hp : ∀ i, b.d i ∈ μ.parts) : ∀ i, b.d i ∈ ν.parts := by
      intro i
      obtain ⟨j,hj,hd⟩ := he _ (hp i)
      obtain ⟨k,hk⟩ := hv j hj
      obtain rfl := b.sep1 _ _ (dvd_trans hk hd)
      rwa [Nat.dvd_antisymm hk hd]
    rw [rank,rank,if_pos hu,if_pos hv]
    split_ifs <;> first | omega | contradiction | exact False.elim (by solve_by_elim)
  · rw [rank,rank,if_neg hv]
    split_ifs <;> omega

theorem obstruct : ¬ LinearIndependent ℂ (pmat (k:=b.total)) := by
  intro h
  let M : Matrix (Nat.Partition b.total) (Nat.Partition b.total) ℂ := Matrix.of pmat
  have ht : M.BlockTriangular b.rank := by
    intro i j hij
    by_contra he
    exact (not_lt_of_ge (b.upper i j he)) hij
  have hd : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
  rw [ht.det,prod_ne_zero_iff] at hd
  obtain ⟨x,_⟩ := b.nonzero
  have hm := hd 1 (mem_image.mpr ⟨b.part x,mem_univ _,b.rank_part x⟩)
  let f : X → {a // b.rank a=1} := fun x => ⟨b.part x,b.rank_part x⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ he => b.part_inj (congrArg Subtype.val he),?_⟩
    rintro ⟨μ,hμ⟩
    obtain ⟨x,hx⟩ := b.cover μ ((b.rank_one μ).mp hμ)
    exact ⟨x,Subtype.ext hx⟩
  let e := Equiv.ofBijective f bij
  let N := (M.toSquareBlock b.rank 1).submatrix e e
  have hu : IsUnit N := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((Matrix.det_submatrix_equiv_self e (M.toSquareBlock b.rank 1)).symm ▸ hm))
  obtain ⟨v,hv,hz⟩ := b.singular
  apply hv
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  rw [Matrix.mulVec_zero]
  exact funext hz

end
end OMA.Aux_S_mo_66311.Gadget.Design

/-! ## Class representatives and the necessary independence condition -/

namespace OMA.Aux_S_mo_66311
open Finset OMA.S_mo_66311
noncomputable section
open scoped Classical
variable {k : ℕ}

theorem counts_sum (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) (j : ℕ) (hj : 0 < j) :
    (s.map (fun i => if i ∣ j then i else 0)).sum =
      ∑ i ∈ Icc 1 j, (if i ∣ j then i else 0) * s.count i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))]
    simp only [Multiset.count_cons,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
    rw [sum_ite_eq',add_comm]
    congr 1
    split
    · rename_i he
      rw [if_pos (mem_Icc.mpr ⟨ha,Nat.le_of_dvd hj he⟩)]
    · simp

theorem marks_inj (μ ν : Nat.Partition k)
    (h : ∀ j, 0 < j → j ≤ k → power j μ = power j ν) : μ=ν := by
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : 0<j ∧ j≤k
    · have e := h j hj.1 hj.2
      unfold power at e
      have he : mark (cw μ) j = mark (cw ν) j := by exact_mod_cast e
      have em : j ∈ Icc 1 j := mem_Icc.mpr ⟨hj.1,le_rfl⟩
      rw [mark_parts,mark_parts,counts_sum _ (fun _ => μ.parts_pos) _ hj.1,
        counts_sum _ (fun _ => ν.parts_pos) _ hj.1, ← add_sum_erase _ _ em,
        ← add_sum_erase _ (fun i => (if i ∣ j then i else 0) * ν.parts.count i) em] at he
      have ee : ∑ i ∈ (Icc 1 j).erase j, (if i ∣ j then i else 0) * μ.parts.count i =
          ∑ i ∈ (Icc 1 j).erase j, (if i ∣ j then i else 0) * ν.parts.count i := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hne,hmem⟩ := mem_erase.mp hi
        rw [ih i (lt_of_le_of_ne (mem_Icc.mp hmem).2 hne)]
      rw [ee,if_pos (dvd_refl j)] at he
      exact Nat.eq_of_mul_eq_mul_left hj.1 (Nat.add_right_cancel he)
    · have hn (p : Nat.Partition k) : j ∉ p.parts :=
        fun he => hj ⟨p.parts_pos he,(Multiset.le_sum_of_mem he).trans p.parts_sum.le⟩
      rw [Multiset.count_eq_zero_of_notMem (hn μ),Multiset.count_eq_zero_of_notMem (hn ν)]

theorem represent : Function.Surjective (fun μ : Nat.Partition k => cyclePartition (perm μ)) := by
  apply Finite.surjective_of_injective
  intro μ ν h
  have hc : IsConj (perm μ) (perm ν) := cyclePartition_eq_imp_isConj h
  have hh (j : ℕ) (hj : j ≤ k) : symh j μ = symh j ν := by
    rw [symh_eq _ hj,symh_eq _ hj]
    obtain ⟨u,hu⟩ := isConj_iff.mp hc.symm
    have he : symmetricPowerCharacter (perm μ) j = symmetricPowerCharacter (perm ν) j := by
      rw [←hu,symmetricPowerCharacter_conj]
    simp only [symmetricPowerCharacter,
      Int.toNat_natCast] at he
    exact_mod_cast he
  apply marks_inj
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hp hj
    rw [recur _ hp hj,recur ν hp hj,hh j hj]
    congr 1
    apply sum_congr rfl
    intro q hq
    obtain ⟨hp',hlt⟩ := mem_Ico.mp hq
    rw [ih q hlt hp' (by omega),hh (j-q) (by omega)]

def smat (μ ν : Nat.Partition k) : ℂ := schurCharacter μ (perm ν)

theorem smat_li (h : LinearIndependent ℂ
    (fun (μ : Nat.Partition k) (σ : Equiv.Perm (Fin k)) => (schurCharacter μ σ : ℂ))) :
    LinearIndependent ℂ (smat (k:=k)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  apply h g
  funext σ
  obtain ⟨ν,hν⟩ := represent (cyclePartition σ)
  have he := congrFun hg ν
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,smat] at he ⊢
  refine Eq.trans ?_ he
  apply sum_congr rfl; intro μ _
  rw [schurCharacter_eq_of_cyclePartition_eq μ (σ:=perm ν) (τ:=σ) hν]

theorem s_to_h : Submodule.span ℂ (Set.range (smat (k:=k))) ≤
    Submodule.span ℂ (Set.range (hmat (k:=k))) := by
  rw [Submodule.span_le]
  rintro _ ⟨μ,rfl⟩
  obtain ⟨c,hc⟩ := jtDet_linear (n:=k) μ
  have he : smat μ = ∑ γ, c γ • hmat γ := by
    funext ν
    simp only [smat,hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_congr rfl; intro γ _
    congr 1
    unfold hmat table
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro i hi
    exact (symh_eq _ ((Multiset.le_sum_of_mem hi).trans γ.parts_sum.le)).symm
  rw [he]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self _))

theorem h_mixed (m n : Multiset ℕ) (hm : supported m) (hn : supported n)
    (hk : m.sum + n.sum = k) :
    (fun ν : Nat.Partition k => table symh m ν * table power n ν) ∈
      Submodule.span ℂ (Set.range (pmat (k := k))) := by
  generalize he : m.sum = a
  induction a using Nat.strong_induction_on generalizing m n with
  | h a ih =>
    induction m using Multiset.induction_on with
    | empty =>
      have hn' : n.sum = k := by simpa using hk
      have e : (fun ν : Nat.Partition k => table symh 0 ν * table power n ν) =
          pmat ⟨n,hn,hn'⟩ := by funext ν; simp [pmat]
      rw [e]; exact Submodule.subset_span (Set.mem_range_self _)
    | @cons d m _ =>
      have hp := hm (Multiset.mem_cons_self d m)
      have hm' : supported m := fun {_} h => hm (Multiset.mem_cons_of_mem h)
      rw [Multiset.sum_cons] at he hk
      have hd : d ≤ k := by omega
      have eq : (fun ν : Nat.Partition k => table symh (d ::ₘ m) ν * table power n ν) =
          (d : ℂ)⁻¹ • ((fun ν => table symh m ν * table power (d ::ₘ n) ν) +
          ∑ q ∈ Ico 1 d, (fun ν => table symh ((d-q) ::ₘ m) ν * table power (q ::ₘ n) ν)) := by
        funext ν
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,table_cons]
        have hne : (d:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        apply (mul_left_cancel₀ hne)
        rw [mul_inv_cancel_left₀ hne,recur ν hp hd,sub_mul,mul_sub,sum_mul,mul_sum]
        rw [sub_add_eq_add_sub,eq_sub_iff_add_eq]
        congr 1
        · ring
        · apply sum_congr rfl; intro q _; ring
      rw [eq]
      apply Submodule.smul_mem
      apply Submodule.add_mem
      · apply ih m.sum (by omega) m _ hm' _ _ rfl
        · intro j h; rcases Multiset.mem_cons.mp h with rfl|h
          · exact hp
          · exact hn h
        · rw [Multiset.sum_cons];omega
      · apply Submodule.sum_mem
        intro q hq
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
        apply ih (d-q + m.sum) (by omega)
        · intro j h; rcases Multiset.mem_cons.mp h with rfl|h
          · omega
          · exact hm' h
        · intro j h; rcases Multiset.mem_cons.mp h with rfl|h
          · exact h₁
          · exact hn h
        · rw [Multiset.sum_cons,Multiset.sum_cons];omega
        · rw [Multiset.sum_cons]

theorem h_to_p : Submodule.span ℂ (Set.range (hmat (k:=k))) ≤
    Submodule.span ℂ (Set.range (pmat (k:=k))) := by
  rw [Submodule.span_le]
  rintro _ ⟨μ,rfl⟩
  have h := h_mixed (k:=k) μ.parts 0 μ.parts_pos (by simp [supported]) (by simp [μ.parts_sum])
  simp only [table_nil,mul_one] at h; exact h

theorem necessary (h : LinearIndependent ℂ
    (fun (μ : Nat.Partition k) (σ : Equiv.Perm (Fin k)) => (schurCharacter μ σ : ℂ))) :
    LinearIndependent ℂ (pmat (k:=k)) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm _ (finrank_range_le_card _)
  rw [← finrank_span_eq_card (smat_li h)]
  exact Submodule.finrank_mono (s_to_h.trans h_to_p)

end
end OMA.Aux_S_mo_66311

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66311.main) := by
  intro h
  obtain ⟨I,X,fi,fx,⟨b⟩⟩ := OMA.Aux_S_mo_66311.Gadget.design_exists
  exact b.obstruct (OMA.Aux_S_mo_66311.necessary (h b.total).1.1)
