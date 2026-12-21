import OMAStatements.S_mo_16417
import Mathlib

namespace OMA.S_mo_16417

noncomputable section
open Finset Filter Topology Matrix
open scoped Classical

namespace System

variable {I A : Type} [Fintype I] [Fintype A]

def law (S : System I A) : Law A where
  p := S.prob
  nil := by simp [prob, dotProduct, S.π_sum]
  nonneg := by
    intro w
    apply dotProduct_nonneg_of_nonneg S.π_nonneg
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
      exact fun _ => zero_le_one
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact fun i => dotProduct_nonneg_of_nonneg (S.T_nonneg a i) ih
  left := by
    intro w
    simp only [prob, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, Matrix.dotProduct_mulVec, S.stationary]
  right := by
    intro w
    simp only [prob, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← Matrix.mulVec_mulVec]
    rw [← dotProduct_sum, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec, S.stochastic]

theorem sum_matrices (S : System I A) (k : ℕ) :
    (∑ z ∈ words A k, (z.map S.T).prod) = (∑ a, S.T a)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, sum_biUnion, pow_succ', Finset.sum_mul]
    · refine sum_congr rfl ?_
      intro a _
      rw [sum_image List.cons_injective.injOn, ← ih, Finset.mul_sum]
      simp only [List.map_cons, List.prod_cons]
    · intro a _ b _ hab
      apply disjoint_left.mpr
      intro w hwa hwb
      obtain ⟨z, _, rfl⟩ := mem_image.mp hwa
      obtain ⟨z', _, h⟩ := mem_image.mp hwb
      exact hab (List.cons.inj h).1.symm

theorem independent {S : System I A} {k : ℕ} (h : S.Mixes k) : Independent S.law k := by
  intro u v
  have hmul (x : I → ℝ) :
      ((∑ a, S.T a)^k) *ᵥ x = (S.π ⬝ᵥ x) • (fun _ : I => (1 : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, h i]
  simp only [law, prob, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec]
  rw [← dotProduct_sum, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec, S.sum_matrices,
    hmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

theorem finite (S : System I A) (w : List A) : FiniteDimensional ℝ (future S.law w) := by
  let L : (I → ℝ) →ₗ[ℝ] (List A → ℝ) :=
    { toFun := fun x v => x ⬝ᵥ ((v.map S.T).prod *ᵥ fun _ => 1)
      map_add' := fun x y => funext fun _ => add_dotProduct _ _ _
      map_smul' := fun c x => funext fun _ => smul_dotProduct c x _ }
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L)
  rw [future, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  refine ⟨S.π ᵥ* ((u ++ w).map S.T).prod, ?_⟩
  funext v
  change _ = S.prob (u ++ w ++ v)
  symm
  rw [prob, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rfl

end System

namespace Suffix
variable {A : Type} [Fintype A]

theorem own (w : List A) : w ∈ words A w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons, words]
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_image.mpr ⟨w, ih, rfl⟩⟩

theorem split_cons (n : ℕ) (f : List A → ℝ) :
    (∑ w ∈ words A (n+1), f w) = ∑ a, ∑ w ∈ words A n, f (a::w) := by
  rw [words, sum_biUnion]
  · exact sum_congr rfl (fun _ _ => sum_image List.cons_injective.injOn)
  · intro a _ b _ h
    apply disjoint_left.mpr
    intro w ha hb
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, hv⟩ := mem_image.mp hb
    exact h (List.cons.inj hv).1.symm

theorem split_len (n m : ℕ) (f : List A → ℝ) :
    (∑ w ∈ words A (n+m), f w) = ∑ u ∈ words A n, ∑ v ∈ words A m, f (u ++ v) := by
  induction n generalizing f with
  | zero => simp [words]
  | succ n ih =>
    rw [Nat.succ_add, split_cons, split_cons]
    exact sum_congr rfl fun a _ => ih (fun u => f (a::u))

variable (P : Law A)
theorem prefix_sum (n : ℕ) (v : List A) :
    (∑ u ∈ words A n, P.p (u ++ v)) = P.p v := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [split_cons, sum_comm]
    simpa only [List.cons_append, P.left] using ih

theorem total (n : ℕ) : (∑ u ∈ words A n, P.p u) = 1 := by
  simpa only [List.append_nil, P.nil] using prefix_sum P n []

def lost (v : List A) := if Memory P v then 0 else P.p v

theorem bounds (v : List A) : 0 ≤ lost P v ∧ lost P v ≤ P.p v := by
  unfold lost
  split <;> simp [P.nonneg v]

end Suffix
open Suffix

theorem extension {A : Type} [Fintype A] {P : Law A} (hf : Finitary P)
    (v : List A) (hv : 0 < P.p v) :
    ∃ u, 0 < P.p (u ++ v) ∧ Memory P (u ++ v) := by
  by_contra h
  unfold Finitary at hf
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hf.eventually_lt_const hv)
  apply (hn (n + v.length) (Nat.le_add_right _ _)).not_ge
  change P.p v ≤ ∑ w ∈ words A (n+v.length), lost P w
  rw [split_len, ← prefix_sum P n v]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun w => lost P (u ++ w))
    (fun w _ => (bounds P _).1) (own v))
  unfold lost
  split
  · next hm => exact le_of_not_gt fun hu => h ⟨u,hu,hm⟩
  · exact le_rfl

namespace Suffix
variable {A : Type} [Fintype A] {P : Law A}

private theorem stays_good {v : List A} (hv : Memory P v) (hp : P.p v ≠ 0)
    (u : List A) : lost P (u ++ v) = 0 := by
  refine if_pos ?_
  intro t a
  have h0 := hv (t ++ u) a
  have h1 := hv u a
  apply mul_right_cancel₀ hp
  simp only [List.append_assoc] at h0 h1 ⊢
  linear_combination P.p (u ++ v) * h0 - P.p (t ++ (u ++ v)) * h1

/-- Prepending a block followed by a gap loses at least the mass of the
distinguished block, even conditional on a specified suffix. -/
theorem prepend {k : ℕ} (hi : Independent P k) {w : List A}
    (hm : ∀ u z, Memory P (u ++ w ++ z)) (v : List A) :
    (∑ u ∈ words A (k+w.length), lost P (u ++ v)) ≤ (1-P.p w)*lost P v := by
  by_cases hv : Memory P v
  · rw [show lost P v = 0 from if_pos hv, mul_zero]
    by_cases hp : P.p v = 0
    · exact (sum_le_sum fun u _ => (bounds P (u ++ v)).2).trans_eq
        ((prefix_sum P _ v).trans hp)
    · exact (sum_eq_zero (fun u _ => stays_good hv hp u)).le
  rw [show lost P v = P.p v from if_neg hv, Nat.add_comm, split_len]
  let mass (u : List A) := ∑ z ∈ words A k, P.p (u ++ z ++ v)
  have total_mass : (∑ u ∈ words A w.length, mass u) = P.p v :=
    (split_len w.length k (fun u => P.p (u ++ v))).symm.trans (prefix_sum P _ v)
  calc
    _ ≤ ∑ u ∈ words A w.length, (mass u - if u = w then mass u else 0) := by
      refine sum_le_sum fun u _ => ?_
      by_cases e : u = w
      · subst u
        rw [if_pos rfl, sub_self]
        apply le_of_eq
        refine sum_eq_zero fun z _ => if_pos ?_
        simpa only [List.nil_append, List.append_assoc] using hm [] (z ++ v)
      · rw [if_neg e, sub_zero]
        exact sum_le_sum fun z _ => (bounds P _).2
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_eq', if_pos (own w), total_mass, show mass w = _ from hi w v]
      ring

end Suffix

theorem tail_bound {A : Type} [Fintype A] {P : Law A} {k : ℕ} (hi : Independent P k)
    {w : List A} (hw : 0 < P.p w) (hm : ∀ u z, Memory P (u ++ w ++ z)) :
    Finitary P ∧ ∀ n t : ℕ, bad P (n + t*(k+w.length)) ≤ (1-P.p w)^t := by
  have hq : 0 ≤ 1 - P.p w := sub_nonneg.mpr
    ((single_le_sum (f := P.p) (fun u _ => P.nonneg u) (own w)).trans_eq (total P _))
  have step (n : ℕ) : bad P (k+w.length+n) ≤ (1-P.p w)*bad P n := by
    change (∑ v ∈ words A (k+w.length+n), lost P v) ≤
      (1-P.p w) * ∑ v ∈ words A n, lost P v
    rw [split_len, sum_comm, mul_sum]
    exact sum_le_sum fun v _ => Suffix.prepend hi hm v
  have geom (n t : ℕ) : bad P (n + t*(k+w.length)) ≤ (1-P.p w)^t := by
    induction t with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, pow_zero]
      exact (sum_le_sum (s := words A n) fun v _ => (bounds P v).2).trans_eq (total P n)
    | succ t ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm (n+t*(k+w.length)), pow_succ']
      exact (step _).trans (mul_le_mul_of_nonneg_left ih hq)
  refine ⟨?_,geom⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq (show 1-P.p w < 1 by linarith)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (lim.eventually_lt_const hε)
  refine ⟨t*(k+w.length), fun n hn => ?_⟩
  have hbad : 0 ≤ bad P n := sum_nonneg (fun v _ => (bounds P v).1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbad]
  have h := geom (n-t*(k+w.length)) t
  rw [Nat.sub_add_cancel hn] at h
  exact h.trans_lt (ht _ le_rfl)

theorem one_iff {A : Type} [Fintype A] {P : Law A} {w : List A}
    (hw : 0 < P.p w) (hd : FiniteDimensional ℝ (future P w)) :
    Module.finrank ℝ (future P w) = 1 ↔ Renewal P w := by
  let f (v : List A) := P.p (w ++ v)
  have hf : f ≠ 0 := by
    intro he
    exact hw.ne' (by simpa [f] using congrFun he [])
  have hle : Submodule.span ℝ {f} ≤ future P w := by
    apply Submodule.span_mono
    rw [Set.singleton_subset_iff]
    exact ⟨[], by simp [f]⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-50576.lean#L26-L29 (via LTS Wiki)
  have h1 : Module.finrank ℝ (Submodule.span ℝ {f}) = 1 := finrank_span_singleton hf
  constructor
  · intro h u v
    have he : Submodule.span ℝ {f} = future P w :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [h, h1])
    have hu : (fun z => P.p (u ++ w ++ z)) ∈ Submodule.span ℝ {f} := by
      rw [he]
      exact Submodule.subset_span ⟨u, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
    have hnil := congrFun hc []
    have hv := congrFun hc v
    simp only [Pi.smul_apply, smul_eq_mul, f, List.append_nil] at hnil hv
    rw [← hv, ← hnil]
    ring
  · intro hr
    have hge : future P w ≤ Submodule.span ℝ {f} := by
      rw [future, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      apply Submodule.mem_span_singleton.mpr
      refine ⟨P.p (u ++ w) / P.p w, ?_⟩
      funext v
      change P.p (u ++ w) / P.p w * P.p (w ++ v) = P.p (u ++ w ++ v)
      rw [div_mul_eq_mul_div, div_eq_iff hw.ne']
      exact (hr u v).symm
    rw [le_antisymm hge hle, h1]

theorem memory_follows {A : Type} [Fintype A] {P : Law A} {w : List A}
    (hw : 0 < P.p w) (hr : Renewal P w) (u z : List A) : Memory P (u ++ w ++ z) := by
  intro x a
  apply mul_right_cancel₀ (pow_ne_zero 2 hw.ne')
  calc
    _ = (P.p ((x ++ u) ++ w ++ (z ++ [a])) * P.p w) *
        (P.p (u ++ w ++ z) * P.p w) := by simp only [List.append_assoc]; ring
    _ = (P.p ((x ++ u) ++ w ++ z) * P.p w) *
        (P.p (u ++ w ++ (z ++ [a])) * P.p w) := by rw [hr, hr, hr, hr]; ring
    _ = _ := by simp only [List.append_assoc]; ring

section
variable {A : Type} [Fintype A] {P : Law A}

lemma prefix_space (P : Law A) (u w : List A) : future P (u ++ w) ≤ future P w := by
  apply Submodule.span_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨z ++ u, by simp only [List.append_assoc]⟩

lemma suffix_rank (w z : List A) (hd : FiniteDimensional ℝ (future P w)) :
    Module.finrank ℝ (future P (w ++ z)) ≤ Module.finrank ℝ (future P w) := by
  let T : (List A → ℝ) →ₗ[ℝ] (List A → ℝ) :=
    { toFun := fun f v => f (z ++ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : future P (w ++ z) ≤ (future P w).map T := by
    rw [future, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨fun v => P.p (u ++ w ++ v), Submodule.subset_span ⟨u, rfl⟩, ?_⟩
    funext v
    change P.p (u ++ w ++ (z ++ v)) = P.p (u ++ (w ++ z) ++ v)
    simp only [List.append_assoc]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- A one-step prediction identity is a linear constraint on the entire row space. -/
lemma on_space {w : List A} (hm : Memory P w) (a : A)
    (f : List A → ℝ) (hf : f ∈ future P w) :
    f [a] * P.p w = f [] * P.p (w ++ [a]) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨u,rfl⟩ := h
    simpa only [List.append_nil] using hm u a
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul, hx, hy]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hx]

lemma descend {u w : List A} (hp : 0 < P.p (u ++ w)) (hm : Memory P (u ++ w))
    (he : future P (u ++ w) = future P w) : Memory P w := by
  intro v a
  have hh (t : List A) :
      P.p (t ++ w ++ [a]) * P.p (u ++ w) = P.p (t ++ w) * P.p (u ++ w ++ [a]) := by
    have hmem : (fun z => P.p (t ++ w ++ z)) ∈ future P (u ++ w) := by
      rw [he]
      exact Submodule.subset_span ⟨t, rfl⟩
    simpa only [List.append_nil] using on_space hm a _ hmem
  have h0 := hh []
  simp only [List.nil_append] at h0
  apply mul_right_cancel₀ hp.ne'
  linear_combination P.p w * hh v - P.p (v ++ w) * h0

lemma zero_next {v : List A} (hz : P.p v = 0) (a : A) : P.p (v ++ [a]) = 0 := by
  refine le_antisymm ?_ (P.nonneg _)
  calc
    _ ≤ ∑ x, P.p (v ++ [x]) := single_le_sum (f := fun x => P.p (v ++ [x]))
      (fun x _ => P.nonneg _) (mem_univ a)
    _ = 0 := (P.right _).trans hz

lemma all_memory {w : List A} (hw : 0 < P.p w)
    (hm : ∀ z, 0 < P.p (w ++ z) → Memory P (w ++ z)) : Renewal P w := by
  intro u v
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton z a ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    rcases (P.nonneg (w ++ z)).eq_or_lt with h0 | hpos
    · have hz : P.p (u ++ w ++ z) = 0 := by
        apply mul_right_cancel₀ hw.ne'
        rw [ih, ← h0, mul_zero, zero_mul]
      rw [zero_next hz, zero_next h0.symm, zero_mul, mul_zero]
    · have h := hm z hpos u a
      rw [← List.append_assoc u w z] at h
      apply mul_right_cancel₀ hpos.ne'
      linear_combination P.p w * h + P.p (w ++ z ++ [a]) * ih

/-- Work at minimum positive-word rank. Any memory extension of a
positive continuation then has exactly the same row space. -/
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_987.lean#L24-L27 (via LTS Wiki)
theorem collapse (hd : ∀ w, FiniteDimensional ℝ (future P w))
    (h : ∀ v, 0 < P.p v → ∃ u, 0 < P.p (u ++ v) ∧ Memory P (u ++ v)) :
    ∃ w, 0 < P.p w ∧ Renewal P w := by
  have hex : ∃ d : ℕ, ∃ w, 0 < P.p w ∧ Module.finrank ℝ (future P w) = d :=
    ⟨_, [], by rw [P.nil]; norm_num, rfl⟩
  obtain ⟨w, hw, hr⟩ := Nat.find_spec hex
  refine ⟨w, hw, all_memory hw ?_⟩
  intro z hz
  obtain ⟨u, hu, hm⟩ := h _ hz
  have hd' := hd (w ++ z)
  refine descend hu hm (Submodule.eq_of_le_of_finrank_le (prefix_space _ _ _) ?_)
  refine (suffix_rank w z (hd w)).trans ?_
  rw [hr]
  exact Nat.find_min' hex ⟨_, hu, rfl⟩

end

theorem characterize (A : Type) [Fintype A] (P : Law A) (k : ℕ)
    (hi : Independent P k) (hd : ∀ w, FiniteDimensional ℝ (future P w)) :
    Characterized P k := by
  have renew : Finitary P ↔ ∃ w, 0 < P.p w ∧ Renewal P w := by
    constructor
    · intro hf
      exact collapse hd (extension hf)
    · rintro ⟨w, hw, hr⟩
      exact (tail_bound hi hw (memory_follows hw hr)).1
  refine ⟨renew.trans ?_, renew, ⟨extension, ?_⟩, ?_⟩
  · exact exists_congr fun w => and_congr_right fun hw => (one_iff hw (hd w)).symm
  · intro h
    exact renew.mpr (collapse hd h)
  · intro w hw hr
    exact (tail_bound hi hw (memory_follows hw hr)).2

theorem system_criterion (I A : Type) [Fintype I] [Fintype A] (S : System I A)
    (k : ℕ) (hm : S.Mixes k) :
    ∃ P : Law A, P.p = S.prob ∧ Independent P k ∧
      (∀ w, FiniteDimensional ℝ (future P w)) ∧ Characterized P k := by
  have hi := System.independent hm
  exact ⟨S.law, rfl, hi, S.finite, characterize A _ k hi S.finite⟩

namespace BlockProof

variable {B A : Type} {k : ℕ}

private def loadReg (i : Fin k → B) : (n : ℕ) → (Fin n → B) → Fin k → B
  | 0, _ => i
  | n+1, v => pushReg (v 0) (loadReg i n (Fin.tail v))

private theorem load_get (i : Fin k → B) (n : ℕ) (v : Fin n → B) (t : Fin n)
    (ht : t.val < k) : loadReg i n v ⟨t.val, ht⟩ = v t := by
  induction n with
  | zero => exact t.elim0
  | succ n ih =>
    cases t using Fin.cases with
    | zero =>
      rw [loadReg, pushReg, show (⟨(0 : Fin (n+1)).val, ht⟩ : Fin k).castSucc = 0 from rfl, Fin.cons_zero]
    | succ t =>
      have h : t.val < k := Nat.lt_of_succ_lt ht
      rw [loadReg, pushReg, show (⟨t.succ.val, ht⟩ : Fin k).castSucc =
        (⟨t.val, h⟩ : Fin k).succ from rfl, Fin.cons_succ]
      exact ih (Fin.tail v) t h

variable [Fintype B] [Fintype A]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-312375.lean#L102-L107 (via LTS Wiki)
private theorem block_step (p : B → ℝ) (f : (Fin (k+1) → B) → A)
    (i : Fin k → B) (w : (Fin k → B) → ℝ) :
    ((∑ a, blockT p f a) *ᵥ w) i = ∑ b, p b * w (pushReg b i) := by
  have h (j : Fin k → B) : (∑ a, blockT p f a) i j =
      ∑ b, if pushReg b i = j then p b else 0 := by
    rw [Matrix.sum_apply]
    simp only [blockT, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    by_cases h' : pushReg b i = j <;> simp [h']
  unfold Matrix.mulVec dotProduct
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-324203.lean#L1450-L1465 (via LTS Wiki)
private theorem block_power (p : B → ℝ) (f : (Fin (k+1) → B) → A)
    (i : Fin k → B) (n : ℕ) (w : (Fin k → B) → ℝ) :
    (((∑ a, blockT p f a)^n) *ᵥ w) i =
      ∑ v : Fin n → B, blockπ p v * w (loadReg i n v) := by
  induction n generalizing w with
  | zero => simp [blockπ, loadReg]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => B)
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [block_step, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun v _ => ?_
    have he : e (b, v) = Fin.cons b v := rfl
    rw [he, loadReg, Fin.cons_zero, Fin.tail_cons]
    simp only [blockπ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

end BlockProof

open BlockProof in
theorem block_system {B A : Type} [Fintype B] [Fintype A] {k : ℕ}
    (p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (hps : ∑ b, p b = 1) (f : (Fin (k+1) → B) → A) :
    ∃ S : System (Fin k → B) A, S.T = blockT p f ∧ S.π = blockπ p ∧ S.Mixes k := by
  let P := ∑ a, blockT p f a
  have stoch : P *ᵥ (fun _ => 1) = fun _ => 1 := by
    ext i
    simpa [P, hps] using block_step p f i (fun _ => 1)
  have mix (i j : Fin k → B) : (P^k) i j = blockπ p j := by
    have h := block_power p f i k (Pi.single j 1)
    have he (v : Fin k → B) : loadReg i k v = v :=
      funext fun t => load_get i k v t t.isLt
    simp_rw [he] at h
    rw [Matrix.mulVec_single_one] at h
    simpa [P, Pi.single_apply, mul_ite] using h
  have stationary : blockπ p ᵥ* P = blockπ p := by
    ext j
    have he := congrArg (fun M : Matrix (Fin k → B) (Fin k → B) ℝ => M j j)
      ((pow_succ P k).symm.trans (pow_succ' P k))
    change (P^k * P) j j = (P * P^k) j j at he
    simp_rw [Matrix.mul_apply, mix] at he
    have hr : (∑ z, P j z) = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun stoch j
    rw [← Finset.sum_mul, hr, one_mul] at he
    exact he
  refine ⟨⟨blockT p f, blockπ p, ?_, ?_, ?_, stoch, stationary⟩, rfl, rfl, ?_⟩
  · exact fun i => prod_nonneg fun t _ => hp (i t)
  · unfold blockπ
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => B) (fun _ => p)]
    simp [hps]
  · intro a i j
    simp only [blockT, Matrix.of_apply]
    exact sum_nonneg fun b _ => ite_nonneg (hp b) le_rfl
  · unfold System.Mixes
    intro i j
    convert! mix i j using 1
    congr! 6

end
end OMA.S_mo_16417

open OMA.S_mo_16417

theorem OMA.solution : type_of% @OMA.S_mo_16417.main := by
  refine ⟨characterize, system_criterion, ?_⟩
  intro B A _ _ k p hp hps f
  obtain ⟨S, hT, hπ, hm⟩ := block_system p hp hps f
  obtain ⟨P, he⟩ := system_criterion _ _ S k hm
  exact ⟨S, P, hT, hπ, hm, he⟩
