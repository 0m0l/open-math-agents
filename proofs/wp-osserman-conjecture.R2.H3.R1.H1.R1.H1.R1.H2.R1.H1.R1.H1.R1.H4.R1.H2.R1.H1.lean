import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Whitehead cells indexed by the support of the ordered reflections.
-- The chart equivalence construction is adapted from OMA mo-267669.

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Approx
open Set Topology
universe u v
noncomputable def embeddedPartialEquiv {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) : PartialEquiv A B := by
  classical
  let e := hg.toHomeomorph
  exact {
    toFun := g
    invFun := fun y => if h : y ∈ range (D.domRestrict g) then (e.symm ⟨y, h⟩).val else default
    source := D
    target := range (D.domRestrict g)
    map_source' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
    map_target' := by
      intro y hy
      rw [dif_pos hy]
      exact (e.symm ⟨y, hy⟩).property
    left_inv' := by
      intro x hx
      have h : g x ∈ range (D.domRestrict g) := ⟨⟨x, hx⟩, rfl⟩
      rw [dif_pos h]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    right_inv' := by
      intro y hy
      rw [dif_pos hy]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  }

theorem embeddedPartialEquiv_continuousOn_symm {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) :
    ContinuousOn (embeddedPartialEquiv D g hg).symm (embeddedPartialEquiv D g hg).target := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ((embeddedPartialEquiv D g hg).target.domRestrict
      ((embeddedPartialEquiv D g hg).symm : B → A)) =
        fun y => (hg.toHomeomorph.symm y).val := by
    funext y
    exact dif_pos y.property
  rw [he]
  exact continuous_subtype_val.comp hg.toHomeomorph.symm.continuous

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Approx

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Charts
open scoped BigOperators ContinuousMap
open Topology

variable {n : ℕ}

lemma canonical_normal (a : Fin n) (v : Fin n → ℝ)
    (hv : dotProduct v v = 1) (hne : v ≠ Pi.single a 1) :
    let d : Fin n → ℝ := Pi.single a 1 - v
    let x : Fin n → ℝ := fun j => d j / Real.sqrt (dotProduct d d)
    dotProduct x x = 1 ∧ 0 < x a ∧
      (∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a) ∧
      ∀ j, j ≠ a → v j = 0 → x j = 0 := by
  dsimp only
  let e : Fin n → ℝ := Pi.single a 1
  let d := e - v
  have hdd : dotProduct d d = 2 * (1 - v a) := by
    simp [d, e, sub_dotProduct, dotProduct_sub, hv]
    ring
  have hp : 0 < dotProduct d d := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun j _ => mul_self_nonneg (d j)
    · intro h0
      have hdz := dotProduct_self_eq_zero.1 h0.symm
      exact hne (sub_eq_zero.1 hdz).symm
  let s := Real.sqrt (dotProduct d d)
  have hsp : 0 < s := Real.sqrt_pos.2 hp
  have hss : s * s = 2 * (1 - v a) := by
    rw [Real.mul_self_sqrt hp.le, hdd]
  let x : Fin n → ℝ := fun j => d j / s
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∑ j, d j / s * (d j / s)) = 1
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    change dotProduct d d / (s * s) = 1
    rw [hss, ← hdd]
    exact div_self hp.ne'
  · change 0 < (e a - v a) / s
    apply div_pos _ hsp
    simp [e]
    linarith
  · intro j
    change v j = e j - 2 * ((e j - v j) / s) * ((e a - v a) / s)
    simp only [e, Pi.single_eq_same]
    field_simp [hsp.ne']
    rw [pow_two, hss]
    ring
  · intro j hj hvj
    change (e j - v j) / s = 0
    simp [e, Pi.single_eq_of_ne hj, hvj]

lemma normal_of_column (a : Fin n) (v : Fin n → ℝ)
    (hv : dotProduct v v = 1) (hne : v ≠ Pi.single a 1) :
    ∃ x : Fin n → ℝ, dotProduct x x = 1 ∧ 0 < x a ∧
      (∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a) ∧
      ∀ j, j ≠ a → v j = 0 → x j = 0 := ⟨_, canonical_normal a v hv hne⟩

lemma normal_unique (a : Fin n) (x y v : Fin n → ℝ)
    (hx : 0 < x a) (hy : 0 < y a)
    (hxv : ∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a)
    (hyv : ∀ j, v j = (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * y j * y a) :
    x = y := by
  have hprod (j : Fin n) : x j * x a = y j * y a := by
    linarith only [hxv j, hyv j]
  have hdiag : x a = y a := by
    rcases mul_self_eq_mul_self_iff.1 (hprod a) with h | h
    · exact h
    · linarith
  funext j
  exact mul_right_cancel₀ hx.ne' (by simpa only [← hdiag] using hprod j)

lemma householder_orth {x : Fin n → ℝ} (hx : ∑ i, x i * x i = 1) :
    (1 - (2 : ℝ) • Matrix.vecMulVec x x).transpose = 1 - (2 : ℝ) • Matrix.vecMulVec x x ∧
    (1 - (2 : ℝ) • Matrix.vecMulVec x x) * (1 - (2 : ℝ) • Matrix.vecMulVec x x) = 1 := by
  have hx' : dotProduct x x = 1 := hx
  have hsq : Matrix.vecMulVec x x * Matrix.vecMulVec x x = Matrix.vecMulVec x x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hx', one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma choose_factor (a : Fin n) (v : Fin n → ℝ)
    (hv : dotProduct v v = 1) (hvan : ∀ j : Fin n, j < a → v j = 0) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      (T = 1 ∨ ∃ x, dotProduct x x = 1 ∧ 0 < x a ∧
        (∀ j, j < a → x j = 0) ∧ T = 1 - (2 : ℝ) • Matrix.vecMulVec x x) ∧
      T.transpose = T ∧ T * T = 1 ∧ T.mulVec (Pi.single a 1) = v ∧
      ∀ j, j < a → T.mulVec (Pi.single j 1) = Pi.single j 1 := by
  by_cases he : v = Pi.single a 1
  · subst v
    exact ⟨1, Or.inl rfl, Matrix.transpose_one, one_mul _, Matrix.one_mulVec _, fun _ _ =>
      Matrix.one_mulVec _⟩
  · obtain ⟨x, hx, hxa, hvx, hvanx⟩ := normal_of_column a v hv he
    let T := 1 - (2 : ℝ) • Matrix.vecMulVec x x
    have hT (j : Fin n) (i : Fin n) :
        T.mulVec (Pi.single i 1) j =
          (Pi.single i (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_single_one]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
      ring
    have hxan : ∀ j, j < a → x j = 0 :=
      fun j hj => hvanx j hj.ne (hvan j hj)
    obtain ⟨ht, hsq⟩ := householder_orth hx
    refine ⟨T, Or.inr ⟨x, hx, hxa, hxan, rfl⟩, ht, hsq, funext fun j =>
      (hT j a).trans (hvx j).symm, ?_⟩
    intro j hj
    funext i
    rw [hT, hxan j hj, mul_zero, sub_zero]

def IsFactor (a : Fin n) (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T = 1 ∨ ∃ x, dotProduct x x = 1 ∧ 0 < x a ∧
    (∀ j : Fin n, (j : ℕ) < (a : ℕ) → x j = 0) ∧
    T = 1 - (2 : ℝ) • Matrix.vecMulVec x x

lemma factor_fix {a j : Fin n} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsFactor a T) (hj : j < a) : T.mulVec (Pi.single j 1) = Pi.single j 1 := by
  rcases h with rfl | ⟨x, _, _, hx, rfl⟩
  · exact Matrix.one_mulVec _
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_single_one, hx j hj]
    simp

lemma factor_involutive {a : Fin n} {T : Matrix (Fin n) (Fin n) ℝ}
    (h : IsFactor a T) : T * T = 1 := by
  rcases h with rfl | ⟨x, hx, _, _, rfl⟩
  · exact one_mul _
  · exact (householder_orth hx).2

lemma factor_entry (x : Fin n → ℝ) (a j : Fin n) :
    ((1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec (Pi.single a 1)) j =
      (Pi.single a (1 : ℝ) : Fin n → ℝ) j - 2 * x j * x a := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

lemma factor_recover {a : Fin n} {T S : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsFactor a T) (hS : IsFactor a S)
    (he : T.mulVec (Pi.single a 1) = S.mulVec (Pi.single a 1)) : T = S := by
  rcases hT with rfl | ⟨x, _, hx, _, rfl⟩ <;>
    rcases hS with rfl | ⟨y, _, hy, _, rfl⟩
  · rfl
  · rw [Matrix.one_mulVec] at he
    have h := congrFun he a
    rw [factor_entry, Pi.single_eq_same] at h
    nlinarith [sq_pos_of_pos hy]
  · rw [Matrix.one_mulVec] at he
    have h := congrFun he a
    rw [factor_entry, Pi.single_eq_same] at h
    nlinarith [sq_pos_of_pos hx]
  · have hxy := normal_unique a x y
      ((1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec (Pi.single a 1))
      hx hy (factor_entry x a) (fun j => (congrFun he j).trans (factor_entry y a j))
    rw [hxy]

lemma list_product_fixes {a : Fin n} (l : List (Matrix (Fin n) (Fin n) ℝ))
    (hl : ∀ M ∈ l, M.mulVec (Pi.single a 1) = Pi.single a 1) :
    l.prod.mulVec (Pi.single a 1) = Pi.single a 1 := by
  induction l with
  | nil => exact Matrix.one_mulVec _
  | cons M l ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun B hB =>
      hl B (List.mem_cons_of_mem _ hB)), hl M (List.mem_cons_self ..)]

lemma factor_frames (k m : ℕ) (hkm : k + m ≤ n)
    (v : Fin m → Fin n → ℝ)
    (hv : ∀ i j, dotProduct (v i) (v j) = if i = j then 1 else 0)
    (hzero : ∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → v i j = 0) :
    ∃ T : Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∀ i : Fin m, T i = 1 ∨ ∃ x, dotProduct x x = 1 ∧ 0 < x ⟨k + (i : ℕ), by omega⟩ ∧
        (∀ j : Fin n, (j : ℕ) < k + (i : ℕ) → x j = 0) ∧
        T i = 1 - (2 : ℝ) • Matrix.vecMulVec x x) ∧
      ∀ i : Fin m, (List.ofFn T).prod.mulVec (Pi.single ⟨k + (i : ℕ), by omega⟩ 1) = v i := by
  induction m generalizing k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    let a : Fin n := ⟨k, by omega⟩
    have hv0 : dotProduct (v 0) (v 0) = 1 := by simpa using hv 0 0
    obtain ⟨A, hA, hAt, hAi, hAa, hFix⟩ :=
      choose_factor a (v 0) hv0 (fun j hj => hzero 0 j hj)
    let w : Fin m → Fin n → ℝ := fun i => A.mulVec (v i.succ)
    have hw (i j : Fin m) : dotProduct (w i) (w j) = if i = j then 1 else 0 := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt,
        Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec, hv]
      simp
    have hwz (i : Fin m) (j : Fin n) (hj : (j : ℕ) < k + 1) : w i j = 0 := by
      have e : dotProduct (Pi.single j 1) (w i) = w i j := single_one_dotProduct _ _
      rw [← e]
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt]
      by_cases hj' : (j : ℕ) < k
      · rw [hFix j hj', single_one_dotProduct, hzero _ _ hj']
      · have hja : j = a := Fin.ext (by dsimp [a]; omega)
        subst j
        rw [hAa, hv]
        simp [Ne.symm (Fin.succ_ne_zero i)]
    obtain ⟨S, hS, hSv⟩ := ih (k + 1) (by omega) w hw hwz
    let T : Fin (m+1) → Matrix (Fin n) (Fin n) ℝ := Fin.cons A S
    refine ⟨T, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hA
      · have hidx : k + (↑j.succ : ℕ) = k + 1 + (j : ℕ) := by
          simp only [Fin.val_succ]
          omega
        simpa only [T, Fin.cons_succ, hidx] using hS j
    · intro i
      simp only [T, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
      rw [← Matrix.mulVec_mulVec]
      refine Fin.cases ?_ (fun j => ?_) i
      · have hpoint (j : Fin m) :
          (S j).mulVec (Pi.single a 1) = Pi.single a 1 := by
          rcases hS j with h | ⟨x, hx, hxp, hxzero, h⟩
          · rw [h, Matrix.one_mulVec]
          · have hxa := hxzero a (by change k < k + 1 + (j : ℕ); omega)
            rw [h, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
              Matrix.vecMulVec_mulVec, dotProduct_single_one, hxa]
            simp

        have hprod : (List.ofFn S).prod.mulVec (Pi.single a 1) = Pi.single a 1 := by
          generalize hm : List.ofFn S = l
          have hl : ∀ M ∈ l, M.mulVec (Pi.single a 1) = Pi.single a 1 := by
            intro M hM
            rw [← hm, List.mem_ofFn] at hM
            obtain ⟨j, rfl⟩ := hM
            exact hpoint j
          clear hm
          induction l with
          | nil => exact Matrix.one_mulVec _
          | cons M l ih =>
            rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun B hB =>
              hl B (List.mem_cons_of_mem _ hB)), hl M (List.mem_cons_self ..)]
        change A.mulVec ((List.ofFn S).prod.mulVec (Pi.single a 1)) = v 0
        rw [hprod, hAa]
      · have hidx : (⟨k + (↑j.succ : ℕ), by omega⟩ : Fin n) =
            ⟨k + 1 + (j : ℕ), by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [hidx, hSv]
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]

lemma factor_frames_unique (k m : ℕ) (hkm : k + m ≤ n)
    (T S : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i : Fin m, IsFactor ⟨k + (i : ℕ), by omega⟩ (T i))
    (hS : ∀ i : Fin m, IsFactor ⟨k + (i : ℕ), by omega⟩ (S i))
    (he : ∀ i : Fin m, (List.ofFn T).prod.mulVec (Pi.single ⟨k + (i : ℕ), by omega⟩ 1) =
      (List.ofFn S).prod.mulVec (Pi.single ⟨k + (i : ℕ), by omega⟩ 1)) : T = S := by
  induction m generalizing k with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    let a : Fin n := ⟨k, by omega⟩
    have htfix : (List.ofFn (fun i : Fin m => T i.succ)).prod.mulVec (Pi.single a 1) =
        Pi.single a 1 := by
      apply list_product_fixes
      intro M hM
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
      exact factor_fix (hT i.succ) (by change k < k + (↑i.succ : ℕ); simp [Fin.val_succ])
    have hsfix : (List.ofFn (fun i : Fin m => S i.succ)).prod.mulVec (Pi.single a 1) =
        Pi.single a 1 := by
      apply list_product_fixes
      intro M hM
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
      exact factor_fix (hS i.succ) (by change k < k + (↑i.succ : ℕ); simp [Fin.val_succ])
    have h₀ := he 0
    change (List.ofFn T).prod.mulVec (Pi.single a 1) =
      (List.ofFn S).prod.mulVec (Pi.single a 1) at h₀
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htfix, hsfix] at h₀
    have eq₀ : T 0 = S 0 := factor_recover (hT 0) (hS 0) h₀
    have hkk (i : Fin m) : k + (↑i.succ : ℕ) = k + 1 + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    have eqrest : (fun i : Fin m => T i.succ) = (fun i => S i.succ) := by
      apply ih (k + 1) (by omega)
      · intro i; simpa only [hkk] using hT i.succ
      · intro i; simpa only [hkk] using hS i.succ
      · intro i
        have h := he i.succ
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← eq₀] at h
        have h' := congrArg ((T 0).mulVec) h
        have hcancel (v : Fin n → ℝ) : (T 0).mulVec ((T 0).mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, factor_involutive (hT 0), Matrix.one_mulVec]

        simpa only [hcancel, hkk] using h'
    funext i
    exact Fin.cases eq₀ (fun j => congrFun eqrest j) i

abbrev U (n : ℕ) := {x : Fin n → ℝ // dotProduct x x = 1}

abbrev Ball2 (n : ℕ) := {x : Fin n → ℝ // dotProduct x x ≤ 1}

noncomputable def hemisphereBallHomeomorph (m : ℕ) :
    Ball2 m ≃ₜ {x : U (m + 1) // 0 ≤ x.val 0} := by
  let B := Ball2 m
  let H := {x : U (m + 1) // 0 ≤ x.val 0}
  let p : B → ℝ := fun x => Real.sqrt (1 - dotProduct x.val x.val)
  let f : B → Fin (m + 1) → ℝ := fun x => Fin.cons (p x) x.val
  have hFn (x : B) : dotProduct (f x) (f x) = 1 := by
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ, p]
    rw [Real.mul_self_sqrt (sub_nonneg.mpr x.property)]
    change 1 - dotProduct x.val x.val + dotProduct x.val x.val = 1
    ring
  have hFpos (x : B) : 0 ≤ f x 0 := Real.sqrt_nonneg _
  let tail : H → Fin m → ℝ := fun x i => x.val.val i.succ
  have hn (x : H) : x.val.val 0 * x.val.val 0 + dotProduct (tail x) (tail x) = 1 := by
    simpa only [dotProduct, Fin.sum_univ_succ, tail] using x.val.property
  have hg (x : H) : dotProduct (tail x) (tail x) ≤ 1 := by
    linarith [hn x, mul_self_nonneg (x.val.val 0)]
  have hPc : Continuous p := by
    apply Real.continuous_sqrt.comp
    exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul
        ((continuous_apply i).comp continuous_subtype_val))
  have hFc : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [f, Fin.cons_zero] using hPc
    · simp only [f, Fin.cons_succ]
      exact (continuous_apply j).comp continuous_subtype_val
  have ht : Continuous tail := continuous_pi fun i =>
    (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine
    { toFun := fun x => ⟨⟨f x, hFn x⟩, hFpos x⟩
      invFun := fun x => ⟨tail x, hg x⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (hFc.subtype_mk hFn).subtype_mk hFpos
      continuous_invFun := ht.subtype_mk hg }
  · intro x
    apply Subtype.ext
    funext i
    change f x i.succ = x.val i
    simp [f]
  · intro x
    have h0 : p ⟨tail x, hg x⟩ = x.val.val 0 := by
      dsimp only [p]
      rw [show 1 - dotProduct (tail x) (tail x) = x.val.val 0 * x.val.val 0 by linarith [hn x]]
      exact Real.sqrt_mul_self x.property
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [f, Fin.cons_zero] using h0
    · change f ⟨tail x, hg x⟩ j.succ = x.val.val j.succ
      simp [f, tail]

lemma ball2_cube (m : ℕ) :
    ∃ e : Ball2 m ≃ₜ Metric.closedBall (0 : Fin m → ℝ) 1,
      ∀ x, dotProduct x.val x.val = 1 ↔ ‖(e x).val‖ = 1 := by
  let E : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let B : Set (Fin m → ℝ) := {x | dotProduct x x ≤ 1}
  have hnorm (x : Fin m → ℝ) : ‖E x‖ ^ 2 = dotProduct x x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by change x i ^ 2 = x i * x i; ring
  have hB : B = E ⁻¹' Metric.closedBall 0 1 := by
    ext x
    change dotProduct x x ≤ 1 ↔ E x ∈ Metric.closedBall 0 1
    rw [← hnorm, Metric.mem_closedBall, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg (E x)]
  have hfr : frontier B = {x | dotProduct x x = 1} := by
    rw [hB]
    change frontier (E.toHomeomorph ⁻¹' Metric.closedBall 0 1) = _
    rw [← E.toHomeomorph.preimage_frontier, frontier_closedBall _ one_ne_zero]
    ext x
    change E x ∈ Metric.sphere 0 1 ↔ dotProduct x x = 1
    rw [← hnorm, Metric.mem_sphere, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg (E x)]
  have hBc : IsClosed B := by rw [hB]; exact Metric.isClosed_closedBall.preimage E.continuous
  have hconv : Convex ℝ B := by
    rw [hB]
    exact (convex_closedBall 0 1).linear_preimage E.toLinearEquiv.toLinearMap
  have hin : (interior B).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hB]
    change 0 ∈ interior (E.toHomeomorph ⁻¹' Metric.closedBall 0 1)
    rw [← E.toHomeomorph.preimage_interior, interior_closedBall _ one_ne_zero]
    change E 0 ∈ Metric.ball 0 1
    simp
  have hb : Bornology.IsBounded B := by
    apply Metric.isBounded_closedBall.subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : x i * x i ≤ dotProduct x x :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    have : |x i| ^ 2 ≤ 1 := by rw [sq_abs, sq]; exact hi.trans hx
    nlinarith [abs_nonneg (x i)]
  obtain ⟨e, _, he, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hin hb
  rw [hBc.closure_eq] at he
  have hh (x : Fin m → ℝ) : x ∈ B ↔ e x ∈ Metric.closedBall 0 1 := by
    rw [← he]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, hy⟩ => e.injective hy ▸ h⟩
  let hE := e.subtype hh
  refine ⟨hE, ?_⟩
  intro x
  change dotProduct x.val x.val = 1 ↔ ‖e x.val‖ = 1
  rw [← show x.val ∈ frontier B ↔ dotProduct x.val x.val = 1 from by rw [hfr]; rfl,
    ← dist_zero_right, ← Metric.mem_sphere, ← hfront]
  exact ⟨fun h => ⟨x.val, h, rfl⟩, fun ⟨y, hy, heq⟩ => e.injective heq ▸ hy⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Charts

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Charts

open Set Metric
open scoped BigOperators

lemma productCubes {ι : Type} [Fintype ι] (d : ι → ℕ) :
    let D := ∑ i, d i
    ∃ e : closedBall (0 : Fin D → ℝ) 1 ≃ₜ ∀ i, closedBall (0 : Fin (d i) → ℝ) 1,
      ∀ x, ‖x.val‖ = 1 ↔ ∃ i, ‖(e x i).val‖ = 1 := by
  classical
  let D := ∑ i, d i
  let a : Fin D ≃ (Σ i, Fin (d i)) :=
    (Fintype.equivFinOfCardEq (by simp [D, Fintype.card_sigma])).symm
  let B := closedBall (0 : Fin D → ℝ) 1
  let P := ∀ i, closedBall (0 : Fin (d i) → ℝ) 1
  have hle {m : ℕ} {x : Fin m → ℝ} :
      x ∈ closedBall (0 : Fin m → ℝ) 1 ↔ ∀ j, ‖x j‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hlt {m : ℕ} {x : Fin m → ℝ} : ‖x‖ < 1 ↔ ∀ j, ‖x j‖ < 1 :=
    by
      rw [← dist_zero_right, ← Metric.mem_ball, ball_pi _ zero_lt_one]
      simp [Metric.mem_ball, dist_zero_right]
  let f (x : B) (i : ι) : closedBall (0 : Fin (d i) → ℝ) 1 :=
    ⟨fun j => x.val (a.symm ⟨i, j⟩), hle.2 fun _ => hle.1 x.property _⟩
  let g (x : P) : B := ⟨fun j => (x (a j).1).val (a j).2,
    hle.2 fun j => hle.1 (x (a j).1).property (a j).2⟩
  let e : B ≃ₜ P :=
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (funext fun j => by simp [g, f])
      right_inv := fun x => funext fun i => Subtype.ext (funext fun j => by
        change (x (a (a.symm ⟨i,j⟩)).1).val (a (a.symm ⟨i,j⟩)).2 = _
        rw [Equiv.apply_symm_apply])
      continuous_toFun := by
        apply continuous_pi
        intro i
        have hc : Continuous (fun x : B => fun j => x.val (a.symm ⟨i, j⟩)) :=
          continuous_pi fun j => (continuous_apply (a.symm ⟨i, j⟩)).comp continuous_subtype_val
        exact hc.subtype_mk _
      continuous_invFun := by
        have hc : Continuous (fun x : P => fun j => (x (a j).1).val (a j).2) := by
          apply continuous_pi
          intro j
          exact ((continuous_apply (a j).2).comp continuous_subtype_val).comp
            (continuous_apply (a j).1)
        exact hc.subtype_mk _ }
  refine ⟨e, ?_⟩
  intro x
  have hcut : ‖x.val‖ < 1 ↔ ∀ i, ‖(f x i).val‖ < 1 := by
    simp_rw [hlt]
    constructor
    · exact fun h i j => h (a.symm ⟨i, j⟩)
    · intro h j
      simpa [f] using h (a j).1 (a j).2
  have hx : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  have hi (i : ι) : ‖(f x i).val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (f x i).property
  change ‖x.val‖ = 1 ↔ ∃ i, ‖(f x i).val‖ = 1
  have heq (r : ℝ) (hr : r ≤ 1) : r = 1 ↔ ¬ r < 1 := by
    constructor
    · rintro rfl; exact lt_irrefl _
    · exact fun h => le_antisymm hr (le_of_not_gt h)
  rw [heq _ hx, hcut, not_forall]
  exact exists_congr fun i => (heq _ (hi i)).symm

lemma productEuclideanBalls {ι : Type} [Fintype ι] (d : ι → ℕ) :
    let D := ∑ i, d i
    ∃ e : closedBall (0 : Fin D → ℝ) 1 ≃ₜ ∀ i, Ball2 (d i),
      ∀ x, ‖x.val‖ = 1 ↔ ∃ i, dotProduct (e x i).val (e x i).val = 1 := by
  obtain ⟨e, he⟩ := productCubes d
  choose a ha using fun i => ball2_cube (d i)
  let b := Homeomorph.piCongrRight (fun i => (a i).symm)
  refine ⟨e.trans b, ?_⟩
  intro x
  rw [he]
  apply exists_congr
  intro i
  change ‖(e x i).val‖ = 1 ↔
    dotProduct ((a i).symm (e x i)).val ((a i).symm (e x i)).val = 1
  simpa only [Homeomorph.apply_symm_apply] using (ha i ((a i).symm (e x i))).symm

abbrev TailNormals (n : ℕ) (a : Fin n) :=
  {x : U n // (∀ j : Fin n, j < a → x.val j = 0) ∧ 0 ≤ x.val a}

lemma tailNormalsBall {n : ℕ} (a : Fin n) :
    ∃ e : Ball2 (n - (a.val + 1)) ≃ₜ TailNormals n a,
      ∀ x, dotProduct x.val x.val = 1 ↔ (e x).val.val a = 0 := by
  let k := a.val
  let m := n - (k + 1)
  have hk : k < n := a.isLt
  have hn : k + (m + 1) = n := by dsimp [m]; omega
  let z : Fin (k + (m + 1)) ≃ Fin n := finCongr hn
  let appendZero (x : Fin (m + 1) → ℝ) (j : Fin n) : ℝ :=
    Fin.append (fun _ : Fin k => 0) x (z.symm j)
  let tail (y : Fin n → ℝ) (i : Fin (m + 1)) : ℝ := y (z (Fin.natAdd k i))
  have he (x : Fin (m + 1) → ℝ) : dotProduct (appendZero x) (appendZero x) = dotProduct x x := by
    unfold dotProduct
    rw [← Equiv.sum_comp z, Fin.sum_univ_add]
    simp [appendZero]
  have htail (y : TailNormals n a) : appendZero (tail y.val.val) = y.val.val := by
    funext j
    obtain ⟨i, rfl⟩ := z.surjective j
    induction i using Fin.addCases with
    | left i =>
      simp only [appendZero, Equiv.symm_apply_apply, Fin.append_left]
      exact (y.property.1 _ (by change i.val < k; exact i.isLt)).symm
    | right i =>
      simp [appendZero, tail]
  have ht (y : TailNormals n a) : dotProduct (tail y.val.val) (tail y.val.val) = 1 := by
    rw [← he, htail]
    exact y.val.property
  have ha : z (Fin.natAdd k (0 : Fin (m + 1))) = a := by
    apply Fin.ext
    simp [z, k]
  let H := {x : U (m + 1) // 0 ≤ x.val 0}
  have hp (x : H) : appendZero x.val.val a = x.val.val 0 := by
    rw [← ha]
    simp [appendZero]
  have hz (x : H) (j : Fin n) (hj : j < a) : appendZero x.val.val j = 0 := by
    obtain ⟨i, rfl⟩ := z.surjective j
    induction i using Fin.addCases with
    | left i => simp [appendZero]
    | right i => exact (Nat.not_lt_of_ge (Nat.le_add_right k i.val) hj).elim
  have hcont : Continuous appendZero := by
    apply continuous_pi
    intro j
    obtain ⟨i, rfl⟩ := z.surjective j
    induction i using Fin.addCases with
    | left i => simpa [appendZero] using (continuous_const (y := (0 : ℝ)))
    | right i => simpa [appendZero] using (continuous_apply i : Continuous (fun x : Fin (m+1) → ℝ => x i))
  have hcontTail : Continuous tail := continuous_pi fun i => continuous_apply _
  have hAppend (x : H) : dotProduct (appendZero x.val.val) (appendZero x.val.val) = 1 :=
    (he _).trans x.val.property
  have hAppendProp (x : H) :
      (∀ j < a, appendZero x.val.val j = 0) ∧ 0 ≤ appendZero x.val.val a :=
    ⟨hz x, by rw [hp]; exact x.property⟩
  have hTailProp (y : TailNormals n a) : 0 ≤ tail y.val.val 0 := by
    simpa only [tail, ha] using y.property.2
  have hcA : Continuous fun x : H => appendZero x.val.val :=
    hcont.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcT : Continuous fun y : TailNormals n a => tail y.val.val :=
    hcontTail.comp (continuous_subtype_val.comp continuous_subtype_val)
  let e : H ≃ₜ TailNormals n a :=
    { toFun := fun x => ⟨⟨appendZero x.val.val, hAppend x⟩, hAppendProp x⟩
      invFun := fun y => ⟨⟨tail y.val.val, ht y⟩, hTailProp y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        funext i
        simp [appendZero, tail]
      right_inv := fun y => Subtype.ext (Subtype.ext (htail y))
      continuous_toFun := (hcA.subtype_mk hAppend).subtype_mk hAppendProp
      continuous_invFun := (hcT.subtype_mk ht).subtype_mk hTailProp }
  refine ⟨(hemisphereBallHomeomorph m).trans e, ?_⟩
  intro x
  change dotProduct x.val x.val = 1 ↔ appendZero ((hemisphereBallHomeomorph m) x).val.val a = 0
  rw [hp]
  change dotProduct x.val x.val = 1 ↔ Real.sqrt (1 - dotProduct x.val x.val) = 0
  rw [Real.sqrt_eq_zero (sub_nonneg.2 x.property)]
  constructor <;> intro h <;> linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Charts

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Boundary

open scoped BigOperators

variable {n : ℕ}

noncomputable def reflection (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec x x

noncomputable def orderedProduct (x : ℕ → Fin n → ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | i + 1 => orderedProduct x i * reflection (x i)

lemma deviation_sum (x : ℕ → Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) :
    z - (orderedProduct x k).mulVec z =
      ∑ i ∈ Finset.range k,
        (2 * dotProduct (x i) z) • (orderedProduct x i).mulVec (x i) := by
  induction k with
  | zero => simp [orderedProduct, Matrix.one_mulVec]
  | succ k ih =>
    rw [orderedProduct, ← Matrix.mulVec_mulVec, reflection, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.mulVec_sub, Finset.sum_range_succ, ← ih]
    have h (u : Fin n → ℝ) (b : ℝ) : MulOpposite.op b • u = b • u := by
      funext j
      simp [Pi.smul_apply, mul_comm]
    rw [h, smul_smul, Matrix.mulVec_smul]
    abel

set_option maxHeartbeats 800000 in
lemma deviation_prefix_finrank_le
    (x : ℕ → Fin n → ℝ) (k j : ℕ) :
    let visible := (Finset.range k).filter (fun i => ∃ a : Fin n, (a : ℕ) < j ∧ x i a ≠ 0)
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun a : {a : Fin n // (a : ℕ) < j} =>
        (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
          (orderedProduct x k).mulVec (Pi.single a.val 1)))) ≤ visible.card := by
  classical
  let visible := (Finset.range k).filter (fun i => ∃ a : Fin n, (a : ℕ) < j ∧ x i a ≠ 0)
  let y (i : ℕ) := (orderedProduct x i).mulVec (x i)
  let V := Submodule.span ℝ (y '' (visible : Set ℕ))
  have hspan : Submodule.span ℝ
      (Set.range (fun a : {a : Fin n // (a : ℕ) < j} =>
        (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
          (orderedProduct x k).mulVec (Pi.single a.val 1))) ≤ V := by
    apply Submodule.span_le.2
    rintro _ ⟨a, rfl⟩
    change (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
      (orderedProduct x k).mulVec (Pi.single a.val 1) ∈ V
    rw [deviation_sum]
    exact Submodule.sum_mem _ fun i hi => by
      rw [dotProduct_single_one]
      by_cases hv : x i a.val = 0
      · rw [hv, mul_zero, zero_smul]
        exact V.zero_mem
      · apply V.smul_mem
        exact Submodule.subset_span ⟨i, Finset.mem_filter.2 ⟨hi, a.val, a.property, hv⟩, rfl⟩
  have hfin : V = Submodule.span ℝ (↑(visible.image y) : Set (Fin n → ℝ)) := by
    rw [Finset.coe_image]
  exact (Submodule.finrank_mono hspan).trans (by
    rw [hfin]
    exact (finrank_span_finset_le_card (R := ℝ) (visible.image y)).trans Finset.card_image_le)

set_option maxHeartbeats 800000 in
lemma normals_mem_deviation_span (x : ℕ → Fin n → ℝ) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    (htri : ∀ i < k, ∀ a : Fin n, (a : ℕ) < i → x i a = 0)
    (hdiag : ∀ i (hi : i < k), x i = 0 ∨ x i ⟨i, by omega⟩ ≠ 0) :
    ∀ i < j, x i ∈ Submodule.span ℝ
      (Set.range (fun a : {a : Fin n // (a : ℕ) < j} =>
        (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
          (orderedProduct x k).mulVec (Pi.single a.val 1))) := by
  classical
  let Span := Submodule.span ℝ
    (Set.range (fun a : {a : Fin n // (a : ℕ) < j} =>
      (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
        (orderedProduct x k).mulVec (Pi.single a.val 1)))
  let y (i : ℕ) := (orderedProduct x i).mulVec (x i)
  have hy (i : ℕ) : i < j → y i ∈ Span := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases hdiag i (by omega) with hz | hp
      · simp [y, hz]
      · let a : Fin n := ⟨i, by omega⟩
        have he : (Pi.single a (1 : ℝ) : Fin n → ℝ) -
            (orderedProduct x k).mulVec (Pi.single a 1) ∈ Span :=
          Submodule.subset_span ⟨⟨a, hi⟩, rfl⟩
        rw [deviation_sum] at he
        simp only [dotProduct_single_one] at he
        change (∑ t ∈ Finset.range k, (2 * x t a) • y t) ∈ Span at he
        have hclear : ∑ t ∈ Finset.range k, (2 * x t a) • y t =
            ∑ t ∈ Finset.range (i + 1), (2 * x t a) • y t := by
          symm
          apply Finset.sum_subset
          · exact Finset.range_mono (by omega)
          · intro t ht hti
            have hta : (a : ℕ) < t := by
              dsimp [a]
              rw [Finset.mem_range] at hti
              omega
            rw [htri t (Finset.mem_range.1 ht) a hta, mul_zero, zero_smul]
        rw [hclear, Finset.sum_range_succ] at he
        have hpast : (∑ t ∈ Finset.range i, (2 * x t a) • y t) ∈ Span :=
          Span.sum_mem fun t ht => Span.smul_mem _ (ih t (Finset.mem_range.1 ht) ((Finset.mem_range.1 ht).trans hi))
        have hc : (2 * x i a) • y i ∈ Span :=
          (Span.add_mem_iff_right hpast).1 he
        have hnz : (2 : ℝ) * x i a ≠ 0 := mul_ne_zero (by norm_num) hp
        exact (Span.smul_mem_iff hnz).1 hc
  intro i hi
  have he := deviation_sum x (x i) i
  change x i - y i = ∑ t ∈ Finset.range i, (2 * dotProduct (x t) (x i)) • y t at he
  have hsum : (∑ t ∈ Finset.range i, (2 * dotProduct (x t) (x i)) • y t) ∈ Span :=
    Span.sum_mem fun t ht => Span.smul_mem _ (hy t (by have := Finset.mem_range.1 ht; omega))
  exact (Span.sub_mem_iff_left (hy i hi)).1 (he.symm ▸ hsum)

lemma independent_triangular {m : ℕ} {a : Fin m → Fin n} (ha : StrictMono a)
    {x : Fin m → Fin n → ℝ} (htri : ∀ i j, j < a i → x i j = 0)
    (hdiag : ∀ i, x i (a i) ≠ 0) : LinearIndependent ℝ x := by
  classical
  apply Fintype.linearIndependent_iff.2
  intro g hg i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun hg (a i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.1 he).resolve_right (hdiag i)
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hl | hg
      · rw [ih b hl, zero_mul]
      · rw [htri b (a i) (ha hg), mul_zero]
    · simp

noncomputable def columnSpan (x : ℕ → Fin n → ℝ) (k j : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ
    (Set.range (fun a : {a : Fin n // (a : ℕ) < j} =>
      (Pi.single a.val (1 : ℝ) : Fin n → ℝ) -
        (orderedProduct x k).mulVec (Pi.single a.val 1)))

noncomputable def active (x : ℕ → Fin n → ℝ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter (fun i => x i ≠ 0)

noncomputable def visible (x : ℕ → Fin n → ℝ) (k j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter (fun i => ∃ a : Fin n, (a : ℕ) < j ∧ x i a ≠ 0)

lemma visible_subset_active {x : ℕ → Fin n → ℝ} {k j : ℕ}
    (htri : ∀ i < k, ∀ a : Fin n, (a : ℕ) < i → x i a = 0) :
    visible x k j ⊆ active x j := by
  classical
  intro i hi
  obtain ⟨hik, a, ha, hne⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
  · by_contra hn
    exact hne (htri _ (Finset.mem_range.1 hik) a (by omega))
  · intro hz
    apply hne
    rw [hz]
    rfl

set_option maxHeartbeats 800000 in
lemma canonical_rank (x : ℕ → Fin n → ℝ) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    (htri : ∀ i < k, ∀ a : Fin n, (a : ℕ) < i → x i a = 0)
    (hdiag : ∀ i (hi : i < k), x i = 0 ∨ x i ⟨i, by omega⟩ ≠ 0) :
    Module.finrank ℝ (columnSpan x k j) = (active x j).card := by
  classical
  refine le_antisymm ?_ ?_
  · exact (deviation_prefix_finrank_le x k j).trans
      (Finset.card_le_card (visible_subset_active htri))
  · let A := (active x j : Set ℕ)
    have ha (i : A) : i.val < j ∧ x i.val ≠ 0 := by
      have h : i.val ∈ active x j := i.property
      rw [active, Finset.mem_filter, Finset.mem_range] at h
      exact h
    let a (i : A) : Fin n := ⟨i.val, (ha i).1.trans_le (hj.trans hk)⟩
    
    
    have hLI : LinearIndependent ℝ (fun i : A => x i.val) := by
      apply Fintype.linearIndependent_iff.2
      intro g hg i
      have aux : ∀ b : ℕ, ∀ i : A, i.val = b → g i = 0 := by
        intro b
        induction b using Nat.strong_induction_on with
        | h b ih =>
          intro i hi
          have h := congrFun hg (a i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          rw [Finset.sum_eq_single i] at h
          · rcases hdiag i.val ((ha i).1.trans_le hj) with hzero | hne
            · exact ((ha i).2 hzero).elim
            · exact (mul_eq_zero.1 h).resolve_right hne
          · intro t _ hti
            have hne : t.val ≠ i.val := fun ht => hti (Subtype.ext ht)
            rcases lt_or_gt_of_ne hne with hl | hgt
            · rw [ih t.val (by omega) t rfl, zero_mul]
            · rw [htri t.val ((ha t).1.trans_le hj) (a i) hgt, mul_zero]
          · simp
      exact aux i.val i rfl
    have hsub : Submodule.span ℝ (Set.range (fun i : A => x i.val)) ≤ columnSpan x k j := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact normals_mem_deviation_span x hk hj htri hdiag _ (ha i).1
    have hdim := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hLI] at hdim
    simpa [A] using hdim

lemma visible_strict_subset_at_boundary {x : ℕ → Fin n → ℝ} {k b : ℕ}
    (hb : b < n)
    (htri : ∀ i < k, ∀ a : Fin n, (a : ℕ) < i → x i a = 0)
    (hx : x b ≠ 0) (hbz : x b ⟨b, hb⟩ = 0) :
    (visible x k (b + 1)).card < (active x (b + 1)).card := by
  classical
  have hsub := visible_subset_active (j := b + 1) htri
  have hact : b ∈ active x (b + 1) := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx⟩
  have hnvis : b ∉ visible x k (b + 1) := by
    intro h
    obtain ⟨hbk, a, ha, hne⟩ := Finset.mem_filter.1 h
    by_cases hl : (a : ℕ) < b
    · exact hne (htri b (Finset.mem_range.1 hbk) a hl)
    · have he : a = ⟨b, hb⟩ := Fin.ext (show (a : ℕ) = b by omega)
      exact hne (he.symm ▸ hbz)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h => hnvis (h.symm ▸ hact)⟩)

lemma columnSpan_eq {x y : ℕ → Fin n → ℝ} {k j : ℕ} (hj : j ≤ k)
    (h : ∀ a : Fin n, (a : ℕ) < k →
      (orderedProduct x k).mulVec (Pi.single a 1) =
        (orderedProduct y k).mulVec (Pi.single a 1)) :
    columnSpan x k j = columnSpan y k j := by
  unfold columnSpan
  congr 2
  funext a
  rw [h a.val (a.property.trans_le hj)]

set_option maxHeartbeats 800000 in
lemma boundary_dimension {p : ℕ} {x y : ℕ → Fin n → ℝ} (hn : 1 ≤ p ∧ 2 * p ≤ n) {b : ℕ}
    (hb : b < p) (hx : x b ≠ 0) (hbz : x b ⟨b, by omega⟩ = 0)
    (hxt : ∀ i < p, ∀ a : Fin n, (a : ℕ) < i → x i a = 0)
    (hyt : ∀ i < p, ∀ a : Fin n, (a : ℕ) < i → y i a = 0)
    (hyd : ∀ i (hi : i < p), y i = 0 ∨ y i ⟨i, by omega⟩ ≠ 0)
    (hframe : ∀ a : Fin n, (a : ℕ) < p →
      (orderedProduct x p).mulVec (Pi.single a 1) =
        (orderedProduct y p).mulVec (Pi.single a 1)) :
    (n - p) * (active y p).card + ∑ j ∈ Finset.range p, (active y j).card <
      (n - p) * (active x p).card + ∑ j ∈ Finset.range p, (active x j).card := by
  have hs (j : ℕ) (hj : j ≤ p) : (active y j).card ≤ (visible x p j).card := by
    rw [← canonical_rank y (by omega : p ≤ n) hj hyt hyd, ← columnSpan_eq hj hframe]
    exact deviation_prefix_finrank_le x p j
  have hle (j : ℕ) (hj : j ≤ p) : (active y j).card ≤ (active x j).card :=
    (hs j hj).trans (Finset.card_le_card (visible_subset_active hxt))
  have hlt : (active y (b + 1)).card < (active x (b + 1)).card :=
    (hs (b + 1) (by omega)).trans_lt (visible_strict_subset_at_boundary (by omega) hxt hx hbz)
  have hmul := Nat.mul_le_mul_left (n - p) (hle p le_rfl)
  have hsum : ∑ j ∈ Finset.range p, (active y j).card ≤ ∑ j ∈ Finset.range p, (active x j).card :=
    Finset.sum_le_sum fun j hj => hle j (Finset.mem_range.1 hj).le
  by_cases hbp : b + 1 = p
  · rw [hbp] at hlt
    exact add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by omega)) hsum
  · exact add_lt_add_of_le_of_lt hmul (Finset.sum_lt_sum
      (fun j hj => hle j (Finset.mem_range.1 hj).le)
      ⟨b + 1, Finset.mem_range.2 (by omega), hlt⟩)

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Boundary

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Cells

open Set Metric Topology Topology.RelCWComplex
open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Charts OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Boundary
open scoped BigOperators ContinuousMap

abbrev V (n p : ℕ) := {v : Fin p → Fin n → ℝ //
    ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n p : ℕ}

def pivot (hn : p ≤ n) (a : Fin p) : Fin n := ⟨a, by omega⟩

def cellDim {p : ℕ} (n : ℕ) (S : Finset (Fin p)) : ℕ :=
  ∑ a : S, (n - ((a : Fin p).val + 1))

noncomputable def productNorm (hn : p ≤ n) (S : Finset (Fin p)) :
    closedBall (0 : Fin (cellDim n S) → ℝ) 1 ≃ₜ ((a : S) → TailNormals n (pivot hn a.val)) :=
  ((productEuclideanBalls (fun a : S => n - (a.val.val + 1))).choose).trans
    (Homeomorph.piCongrRight fun a => (tailNormalsBall (pivot hn a.val)).choose)

lemma productNorm_boundary (hn : p ≤ n) (S : Finset (Fin p)) (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1) :
    ‖x.val‖ = 1 ↔ ∃ a : S, (productNorm hn S x a).val.val (pivot hn a.val) = 0 := by
  classical
  let e := (productEuclideanBalls (fun a : S => n - (a.val.val + 1))).choose
  change ‖x.val‖ = 1 ↔ ∃ a : S, (((tailNormalsBall (pivot hn a.val)).choose)
    (e x a)).val.val (pivot hn a.val) = 0
  have hs := (productEuclideanBalls (fun a : S => n - (a.val.val + 1))).choose_spec x
  exact hs.trans (exists_congr fun a => (tailNormalsBall (pivot hn a.val)).choose_spec (e x a))

noncomputable def normals (hn : p ≤ n) (S : Finset (Fin p)) (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1)
    (i : Fin p) : Vec n :=
  if h : i ∈ S then (productNorm hn S x ⟨i, h⟩).val.val else 0

lemma normals_sq (hn : p ≤ n) (S : Finset (Fin p)) (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1)
    (i : Fin p) : normals hn S x i = 0 ∨ dotProduct (normals hn S x i) (normals hn S x i) = 1 := by
  by_cases h : i ∈ S
  · exact Or.inr (by simpa [normals, h] using (productNorm hn S x ⟨i, h⟩).val.property)
  · exact Or.inl (by simp [normals, h])

noncomputable def normalProduct {m : ℕ} (N : Fin m → Vec n) : Mat n :=
  (List.ofFn fun i => reflection (N i)).prod

lemma normalProduct_orth {m : ℕ} (N : Fin m → Vec n)
    (hN : ∀ i, N i = 0 ∨ dotProduct (N i) (N i) = 1) :
    (normalProduct N).transpose * normalProduct N = 1 := by
  induction m with
  | zero => simp [normalProduct]
  | succ m ih =>
    have ht : (reflection (N 0)).transpose * reflection (N 0) = 1 := by
      rcases hN 0 with h | h
      · simp [reflection, h]
      · obtain ⟨he, hs⟩ := householder_orth h
        change (reflection (N 0)).transpose = _ at he
        rw [he]
        exact hs
    simp only [normalProduct, List.ofFn_succ, List.prod_cons, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflection (N 0)).transpose, ht, Matrix.one_mul]
    exact ih (fun i => N i.succ) (fun i => hN _)

noncomputable def frameOfNormals (hn : p ≤ n) (N : Fin p → Vec n)
    (hN : ∀ i, N i = 0 ∨ dotProduct (N i) (N i) = 1) : V n p := by
  let P := normalProduct N
  refine ⟨fun a => P.mulVec (Pi.single (pivot hn a) 1), ?_⟩
  intro a b
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    normalProduct_orth N hN, Matrix.one_mulVec, dotProduct_single_one, Pi.single_apply]
  have hp : pivot hn a = pivot hn b ↔ a = b := by simp [pivot, Fin.ext_iff]
  simp [hp, eq_comm]

noncomputable def chart (hn : p ≤ n) (S : Finset (Fin p))
    (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1) : V n p :=
  frameOfNormals hn (normals hn S x) (normals_sq hn S x)

def extendN (N : Fin p → Vec n) (i : ℕ) : Vec n :=
  if h : i < p then N ⟨i, h⟩ else 0

lemma orderedProduct_ofFn (x : ℕ → Vec n) (m : ℕ) :
    orderedProduct x m = (List.ofFn fun i : Fin m => reflection (x i)).prod := by
  induction m with
  | zero => simp [orderedProduct]
  | succ m ih =>
    rw [orderedProduct, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp

lemma extendN_product (N : Fin p → Vec n) :
    orderedProduct (extendN N) p = normalProduct N := by
  rw [orderedProduct_ofFn, normalProduct]
  congr 2
  funext i
  simp [extendN]

lemma normals_active (hn : p ≤ n) (S : Finset (Fin p))
    (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1) (i : Fin p) :
    normals hn S x i ≠ 0 ↔ i ∈ S := by
  constructor
  · intro h
    by_contra hn
    exact h (by simp [normals, hn])
  · intro hi hz
    have h := (productNorm hn S x ⟨i, hi⟩).val.property
    have he : (productNorm hn S x ⟨i, hi⟩).val.val = 0 := by simpa [normals, hi] using hz
    rw [he] at h
    simp at h

lemma continuous_ofFn_prod {X : Type} [TopologicalSpace X] {m : ℕ} (f : Fin m → X → Mat n)
    (hf : ∀ i, Continuous (f i)) : Continuous fun x => (List.ofFn fun i => f i x).prod := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).matrix_mul (ih (fun i => f i.succ) fun i => hf _)

lemma ofFn_single_prod {m : ℕ} (a : Fin m) (M : Mat n) :
    (List.ofFn fun i => if i = a then M else 1).prod = M := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [Fin.succ_ne_zero, List.ofFn_const]
    · simp only [Fin.succ_inj, ih b, if_neg (Fin.succ_ne_zero b).symm, one_mul]

lemma chart_continuous (hn : p ≤ n) (S : Finset (Fin p)) : Continuous (chart hn S) := by
  have hn' (i : Fin p) : Continuous (fun x => normals hn S x i) := by
    by_cases h : i ∈ S
    · simp only [normals, dif_pos h]
      exact (continuous_subtype_val.comp continuous_subtype_val).comp
        ((continuous_apply (⟨i, h⟩ : S)).comp (productNorm hn S).continuous)
    · simp only [normals, dif_neg h]
      exact continuous_const
  have hf (i : Fin p) : Continuous (fun x => reflection (normals hn S x i)) := by
    have hm : Continuous fun x => Matrix.vecMulVec (normals hn S x i) (normals hn S x i) := by
      apply continuous_matrix
      intro a b
      simp only [Matrix.vecMulVec_apply]
      exact ((continuous_apply a).comp (hn' i)).mul ((continuous_apply b).comp (hn' i))
    exact continuous_const.sub (hm.const_smul (2 : ℝ))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  have hP : Continuous (fun x => normalProduct (normals hn S x)) := by
    exact continuous_ofFn_prod _ hf
  exact hP.matrix_mulVec continuous_const

lemma open_normal_factor (hn : p ≤ n) (S : Finset (Fin p))
    {x : closedBall (0 : Fin (cellDim n S) → ℝ) 1} (hx : ‖x.val‖ < 1) (i : Fin p) :
    IsFactor (pivot hn i) (reflection (normals hn S x i)) := by
  by_cases hi : i ∈ S
  · let c := productNorm hn S x ⟨i, hi⟩
    have hz : c.val.val (pivot hn i) ≠ 0 := fun h =>
      (ne_of_lt hx) ((productNorm_boundary hn S x).2 ⟨⟨i, hi⟩, h⟩)
    have hp : 0 < c.val.val (pivot hn i) := lt_of_le_of_ne c.property.2 hz.symm
    exact Or.inr ⟨c.val.val, c.val.property, hp, c.property.1, by simp [normals, hi, c, reflection]⟩
  · exact Or.inl (by simp [normals, hi, reflection])

lemma chart_unique_normals (hn : p ≤ n) {S T : Finset (Fin p)}
    {x : closedBall (0 : Fin (cellDim n S) → ℝ) 1}
    {y : closedBall (0 : Fin (cellDim n T) → ℝ) 1}
    (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) (hxy : chart hn S x = chart hn T y) :
    normals hn S x = normals hn T y := by
  have hmat : (fun i => reflection (normals hn S x i)) =
      (fun i => reflection (normals hn T y i)) := by
    apply factor_frames_unique 0 p (by omega)
    · intro i
      simpa [pivot] using open_normal_factor hn S hx i
    · intro i
      simpa [pivot] using open_normal_factor hn T hy i
    · intro i
      have h := congrFun (congrArg Subtype.val hxy) i
      simpa [chart, frameOfNormals, normalProduct, pivot] using h
  funext i
  have hm := congrFun hmat i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T
  · let u := productNorm hn S x ⟨i, hi⟩
    let v := productNorm hn T y ⟨i, hj⟩
    have hpu : 0 < u.val.val (pivot hn i) := by
      apply lt_of_le_of_ne u.property.2
      intro h
      exact (ne_of_lt hx) ((productNorm_boundary hn S x).2 ⟨⟨i, hi⟩, h.symm⟩)
    have hpv : 0 < v.val.val (pivot hn i) := by
      apply lt_of_le_of_ne v.property.2
      intro h
      exact (ne_of_lt hy) ((productNorm_boundary hn T y).2 ⟨⟨i, hj⟩, h.symm⟩)
    have hmv : reflection u.val.val = reflection v.val.val := by simpa [normals, hi, hj, u, v] using hm
    have he (j : Fin n) :
        (reflection u.val.val).mulVec (Pi.single (pivot hn i) 1) j =
          (reflection v.val.val).mulVec (Pi.single (pivot hn i) 1) j := by rw [hmv]
    have := normal_unique (pivot hn i) u.val.val v.val.val
      ((reflection u.val.val).mulVec (Pi.single (pivot hn i) 1)) hpu hpv
      (factor_entry _ _) (fun j => (he j).trans (factor_entry _ _ _))
    simpa [normals, hi, hj, u, v] using this
  · have h := (productNorm hn S x ⟨i, hi⟩).val.property
    have hm' : reflection (productNorm hn S x ⟨i, hi⟩).val.val = 1 := by
      simpa [normals, hi, hj, reflection] using hm
    exfalso
    have hzero : ∀ j, (productNorm hn S x ⟨i, hi⟩).val.val j = 0 := by
      intro j
      have h := congrArg (fun M : Mat n => M j j) hm'
      simp only [reflection, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, if_true] at h
      nlinarith
    simp [dotProduct, hzero] at h
  · have h := (productNorm hn T y ⟨i, hj⟩).val.property
    have hm' : reflection (productNorm hn T y ⟨i, hj⟩).val.val = 1 := by
      simpa [normals, hi, hj, reflection] using hm.symm
    exfalso
    have hzero : ∀ j, (productNorm hn T y ⟨i, hj⟩).val.val j = 0 := by
      intro j
      have h := congrArg (fun M : Mat n => M j j) hm'
      simp only [reflection, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, if_true] at h
      nlinarith
    simp [dotProduct, hzero] at h
  · simp [normals, hi, hj]

lemma chart_disjoint (hn : p ≤ n) {S T : Finset (Fin p)}
    {x : closedBall (0 : Fin (cellDim n S) → ℝ) 1}
    {y : closedBall (0 : Fin (cellDim n T) → ℝ) 1}
    (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) (hxy : chart hn S x = chart hn T y) : S = T := by
  have h := chart_unique_normals hn hx hy hxy
  ext i
  rw [← normals_active hn S x, ← normals_active hn T y, h]

lemma chart_injective_interior (hn : p ≤ n) {S : Finset (Fin p)}
    {x y : closedBall (0 : Fin (cellDim n S) → ℝ) 1}
    (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) (hxy : chart hn S x = chart hn S y) : x = y := by
  have h := chart_unique_normals hn hx hy hxy
  apply (productNorm hn S).injective
  funext i
  apply Subtype.ext
  apply Subtype.ext
  simpa only [normals, dif_pos i.property] using congrFun h i.val

lemma chart_cover (hn : p ≤ n) (v : V n p) :
    ∃ S : Finset (Fin p), ∃ x : closedBall (0 : Fin (cellDim n S) → ℝ) 1,
      ‖x.val‖ < 1 ∧ chart hn S x = v := by
  classical
  obtain ⟨T, hT, hv⟩ := factor_frames 0 p (by omega) v.val v.property (by simp)
  let S := Finset.univ.filter (fun i => T i ≠ 1)
  have hchoose (i : S) : ∃ x, dotProduct x x = 1 ∧
      0 < x (pivot hn i.val) ∧ (∀ j : Fin n, j < pivot hn i.val → x j = 0) ∧
        T i.val = reflection x := by
    have hi : T i.val ≠ 1 := (Finset.mem_filter.1 i.property).2
    obtain ⟨x, hxs, hxp, hxt, hx⟩ := (hT i.val).resolve_left hi
    exact ⟨x, hxs, by simpa [pivot] using hxp, by intro j hj; exact hxt j (by change (j : ℕ) < (i.val : ℕ) at hj; simpa using hj), hx⟩
  choose N hN hNp hNt hNR using hchoose
  let tail (i : S) : TailNormals n (pivot hn i.val) :=
    ⟨⟨N i, hN i⟩, hNt i, (hNp i).le⟩
  obtain ⟨x, hx⟩ := (productNorm hn S).surjective tail
  have hxlt : ‖x.val‖ < 1 := by
    have hxle : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    refine lt_of_le_of_ne hxle (fun he => ?_)
    obtain ⟨i, hi⟩ := (productNorm_boundary hn S x).1 he
    rw [hx] at hi
    exact (ne_of_gt (hNp i)) hi
  have he (i : Fin p) : reflection (normals hn S x i) = T i := by
    by_cases hi : i ∈ S
    · simp only [normals, dif_pos hi, hx]
      exact (hNR ⟨i, hi⟩).symm
    · have ht : T i = 1 := by
        by_contra h
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp [normals, hi, ht, reflection]
  refine ⟨S, x, hxlt, Subtype.ext (funext fun i => ?_)⟩
  change (normalProduct (normals hn S x)).mulVec (Pi.single (pivot hn i) 1) = v.val i
  simpa [normalProduct, he, pivot] using hv i

lemma cellDim_count {n p : ℕ} (hn : p ≤ n) (S : Finset (Fin p))
    (N : Fin p → Vec n) (hN : ∀ a, N a ≠ 0 ↔ a ∈ S) :
    cellDim n S =
      (n - p) * (active (extendN N) p).card +
        ∑ j ∈ Finset.range p, (active (extendN N) j).card := by
  classical
  have hmem : ∀ i (hi : i < p), extendN N i ≠ 0 ↔ (⟨i, hi⟩ : Fin p) ∈ S := by
    intro i hi
    simpa [extendN, hi] using hN ⟨i, hi⟩
  have hcard (j : ℕ) (hj : j ≤ p) :
      (active (extendN N) j).card = (S.filter fun a => a.val < j).card := by
    have hm : active (extendN N) j = (S.filter fun a => a.val < j).map Fin.valEmbedding := by
      ext i
      constructor
      · intro hi
        obtain ⟨hr, hz⟩ := Finset.mem_filter.1 hi
        have hlt := Finset.mem_range.1 hr
        have hi3 : i < p := hlt.trans_le hj
        exact Finset.mem_map.2 ⟨⟨i, hi3⟩, Finset.mem_filter.2 ⟨(hmem i hi3).1 hz, hlt⟩, rfl⟩
      · intro hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
        obtain ⟨haS, haj⟩ := Finset.mem_filter.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 haj, (hmem a.val a.isLt).2 haS⟩
    rw [hm, Finset.card_map]
  have hs : ∑ j ∈ Finset.range p, (active (extendN N) j).card =
      ∑ a ∈ S, (p - (a.val + 1)) := by
    rw [Finset.sum_congr rfl fun j hj => hcard j (Finset.mem_range.1 hj).le]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter]
    have he : (Finset.range p).filter (fun j => a.val < j) = Finset.Ioo a.val p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      omega
    rw [he, Nat.card_Ioo]
    omega
  have hf : S.filter (fun a => a.val < p) = S :=
    Finset.filter_true_of_mem fun a _ => a.isLt
  rw [hs, hcard p le_rfl, hf, cellDim, Finset.sum_coe_sort S (fun a : Fin p => n - (a.val + 1)),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := a.isLt
  omega

lemma chart_boundary (hn : 1 ≤ p ∧ 2 * p ≤ n) (S : Finset (Fin p))
    (x : closedBall (0 : Fin (cellDim n S) → ℝ) 1) (hx : ‖x.val‖ = 1) :
    ∃ T : Finset (Fin p), cellDim n T < cellDim n S ∧
      ∃ y : closedBall (0 : Fin (cellDim n T) → ℝ) 1,
        ‖y.val‖ < 1 ∧ chart (by omega : p ≤ n) T y = chart (by omega : p ≤ n) S x := by
  let h₃ : p ≤ n := by omega
  obtain ⟨T, y, hy, he⟩ := chart_cover h₃ (chart h₃ S x)
  obtain ⟨b, hb⟩ := (productNorm_boundary h₃ S x).1 hx
  let Nx := normals h₃ S x
  let Ny := normals h₃ T y
  have tri {Q : Finset (Fin p)} (w : closedBall (0 : Fin (cellDim n Q) → ℝ) 1) :
      ∀ i < p, ∀ a : Fin n, (a : ℕ) < i → extendN (normals h₃ Q w) i a = 0 := by
    intro i hi a ha
    simp only [extendN, dif_pos hi, normals]
    split_ifs with h
    · exact (productNorm h₃ Q w ⟨⟨i, hi⟩, h⟩).property.1 a ha
    · rfl
  have hd (i : ℕ) (hi : i < p) :
      extendN Ny i = 0 ∨ extendN Ny i ⟨i, by omega⟩ ≠ 0 := by
    by_cases h : (⟨i, hi⟩ : Fin p) ∈ T
    · right
      intro hz
      apply ne_of_lt hy
      exact (productNorm_boundary h₃ T y).2
        ⟨⟨⟨i, hi⟩, h⟩, by simpa [extendN, Ny, normals, hi, h, pivot] using hz⟩
    · left
      simp [extendN, Ny, normals, hi, h]
  have hfr (a : Fin n) (ha : (a : ℕ) < p) :
      (orderedProduct (extendN Nx) p).mulVec (Pi.single a 1) =
        (orderedProduct (extendN Ny) p).mulVec (Pi.single a 1) := by
    have hh := congrFun (congrArg Subtype.val he).symm ⟨a, ha⟩
    simpa [chart, frameOfNormals, extendN_product, Nx, Ny, pivot] using hh
  refine ⟨T, ?_, y, hy, he⟩
  rw [cellDim_count (by omega : p ≤ n) T Ny (normals_active h₃ T y),
    cellDim_count (by omega : p ≤ n) S Nx (normals_active h₃ S x)]
  exact boundary_dimension hn b.val.isLt
    (by simpa [extendN, b.val.isLt, Nx] using (normals_active h₃ S x b.val).2 b.property)
    (by simpa [extendN, b.val.isLt, Nx, normals, b.property, pivot] using hb)
    (tri x) (tri y) hd hfr

abbrev D {p : ℕ} (n : ℕ) (S : Finset (Fin p)) := closedBall (0 : Fin (cellDim n S) → ℝ) 1
abbrev O {p : ℕ} (n : ℕ) (S : Finset (Fin p)) := ball (0 : Fin (cellDim n S) → ℝ) 1

def inc {S : Finset (Fin p)} (x : O n S) : D n S := ⟨x.val, ball_subset_closedBall x.property⟩

lemma inside {S : Finset (Fin p)} (x : O n S) : ‖x.val‖ < 1 := by
  simpa only [mem_ball, dist_zero_right] using x.property

lemma no_mixed_fiber (hn : 1 ≤ p ∧ 2 * p ≤ n) {S : Finset (Fin p)} {x y : D n S}
    (hx : ‖x.val‖ < 1) (he : chart (by omega : p ≤ n) S x = chart (by omega : p ≤ n) S y) :
    ‖y.val‖ < 1 := by
  have hy : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using y.property
  by_contra! hn'
  obtain ⟨T, hT, z, hz, hz'⟩ := chart_boundary hn S y (le_antisymm hy hn')
  have hST := chart_disjoint (by omega : p ≤ n) hz hx (hz'.trans he.symm)
  exact (lt_irrefl _) (hST ▸ hT)

lemma chart_embedding (hn : 1 ≤ p ∧ 2 * p ≤ n) (S : Finset (Fin p)) :
    IsEmbedding (fun x : O n S => chart (by omega : p ≤ n) S (inc x)) := by
  let f : D n S → V n p := chart (by omega : p ≤ n) S
  let R := Set.range (fun x : O n S => f (inc x))
  let g := R.restrictPreimage f
  have hf : Continuous f := chart_continuous _ _
  let : CompactSpace (D n S) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hg : IsHomeomorph g := by
    apply isHomeomorph_iff_continuous_isClosedMap_bijective.2
    refine ⟨hf.restrictPreimage, hf.isClosedMap.restrictPreimage R, ?_, ?_⟩
    · intro x y h
      have hm (q : f ⁻¹' R) : ‖q.val.val‖ < 1 := by
        obtain ⟨z, hz⟩ := q.property
        exact no_mixed_fiber hn (inside z) hz
      exact Subtype.ext (chart_injective_interior (by omega) (hm x) (hm y)
        (congrArg Subtype.val h))
    · rintro ⟨v, x, rfl⟩
      exact ⟨⟨inc x, ⟨x, rfl⟩⟩, rfl⟩
  let u : O n S → f ⁻¹' R := fun x => ⟨inc x, ⟨x, rfl⟩⟩
  have hu : IsEmbedding u := by
    let pr : (f ⁻¹' R : Set (D n S)) → Fin (cellDim n S) → ℝ := fun x => x.val.val
    have hp : IsEmbedding pr := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact hp.of_comp_iff.1 (show IsEmbedding (fun x : O n S => x.val) from IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp (hg.isEmbedding.comp hu)

noncomputable def fullChart (hn : p ≤ n) (S : Finset (Fin p)) (x : Fin (cellDim n S) → ℝ) : V n p := by
  classical
  exact if hx : x ∈ closedBall 0 1 then chart hn S ⟨x, hx⟩ else chart hn S ⟨0, by simp⟩

lemma fullChart_cont (hn : p ≤ n) (S : Finset (Fin p)) :
    ContinuousOn (fullChart hn S) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (chart_continuous hn S).congr fun x => by simp [fullChart, x.property]

noncomputable def partialChart (hn : 1 ≤ p ∧ 2 * p ≤ n) (S : Finset (Fin p)) :
    PartialEquiv (Fin (cellDim n S) → ℝ) (V n p) :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Approx.embeddedPartialEquiv (ball 0 1) (fullChart (by omega) S) (by
    have h := chart_embedding hn S
    convert h using 1
    funext x
    change fullChart (by omega : p ≤ n) S x.val = _
    classical
    simp [fullChart, inc, ball_subset_closedBall x.property])

def Cell (n p d : ℕ) := {S : Finset (Fin p) // cellDim n S = d}

noncomputable def charMap (hn : 1 ≤ p ∧ 2 * p ≤ n) (d : ℕ) (i : Cell n p d) :
    PartialEquiv (Fin d → ℝ) (V n p) := by
  obtain ⟨S, rfl⟩ := i
  exact partialChart hn S

open Filter in
lemma cellEventuallyEmpty (n p : ℕ) : ∀ᶠ d in atTop, IsEmpty (Cell n p d) := by
  rw [eventually_atTop]
  refine ⟨p * n + 1, ?_⟩
  rintro d hd
  refine ⟨fun ⟨S, hS⟩ => ?_⟩
  have h : cellDim n S ≤ S.card * n := by
    rw [cellDim, Finset.sum_coe_sort S (fun a : Fin p => n - (a.val + 1))]
    exact (Finset.sum_le_sum (fun a _ => Nat.sub_le _ _)).trans_eq (by simp)
  have hcard : S.card ≤ p := by simpa using Finset.card_le_univ S
  exact (Nat.not_lt_of_ge (hS ▸ h.trans (Nat.mul_le_mul_right n hcard))) hd

set_option maxHeartbeats 1200000 in
noncomputable def whiteheadCW (hn : 1 ≤ p ∧ 2 * p ≤ n) : RelCWComplex (Set.univ : Set (V n p)) ∅ := by
  classical
  apply RelCWComplex.mkFinite _ _ (Cell n p) (charMap hn) (cellEventuallyEmpty n p)
  · intro d; dsimp [Cell]; infer_instance
  · rintro d ⟨S, rfl⟩; rfl
  · rintro d ⟨S, rfl⟩
    exact fullChart_cont (by omega) S
  · rintro d ⟨S, rfl⟩
    exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Approx.embeddedPartialEquiv_continuousOn_symm _ _ _
  · intro i _ j _ hij
    obtain ⟨_, S, rfl⟩ := i
    obtain ⟨_, T, rfl⟩ := j
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    change fullChart (by omega : p ≤ n) T y = fullChart (by omega : p ≤ n) S x at he
    have hx' := ball_subset_closedBall hx
    have hy' := ball_subset_closedBall hy
    simp only [fullChart, dif_pos hx', dif_pos hy'] at he
    have hST := chart_disjoint (by omega : p ≤ n) (inside ⟨y, hy⟩) (inside ⟨x, hx⟩) he
    subst T
    exact hij rfl
  · simp
  · rintro d ⟨S, rfl⟩ x hx
    have hx' := sphere_subset_closedBall hx
    have hnorm : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
    obtain ⟨T, hd, y, hy, he⟩ := chart_boundary hn S ⟨x, hx'⟩ hnorm
    refine Or.inr (mem_iUnion.2 ⟨cellDim n T, mem_iUnion.2 ⟨hd, mem_iUnion.2
      ⟨⟨T, rfl⟩, y.val, y.property, ?_⟩⟩⟩)
    change fullChart (by omega : p ≤ n) T y.val = fullChart (by omega : p ≤ n) S x
    simpa only [fullChart, dif_pos hx', dif_pos y.property] using he
  · exact isClosed_empty
  · apply Set.eq_univ_of_forall
    intro v
    obtain ⟨S, x, _, hx⟩ := chart_cover (by omega : p ≤ n) v
    refine Or.inr (mem_iUnion.2 ⟨cellDim n S, mem_iUnion.2
      ⟨⟨S, rfl⟩, x.val, x.property, ?_⟩⟩)
    change fullChart (by omega : p ≤ n) S x.val = v
    simpa only [fullChart, dif_pos x.property] using hx

lemma low_cell_card (hn : 1 ≤ p ∧ 2 * p ≤ n) (S : Finset (Fin p)) (hs : cellDim n S < n) :
    S.card ≤ 1 := by
  classical
  by_contra! hc
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 hc
  have hi : ({a, b} : Finset (Fin p)) ⊆ S :=
    Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
  have ht := Finset.sum_le_sum_of_subset (f := fun i : Fin p => n - (i.val + 1)) hi
  rw [Finset.sum_pair hab] at ht
  rw [cellDim, Finset.sum_coe_sort S (fun a : Fin p => n - (a.val + 1))] at hs
  have aa := a.isLt
  have bb := b.isLt
  omega

lemma small_chart_reflection (hn : 1 ≤ p ∧ 2 * p ≤ n) (S : Finset (Fin p)) (hs : S.card ≤ 1)
    (x : D n S) :
    ∃ u : U n, ∀ a : Fin p, (chart (by omega : p ≤ n) S x).val a =
      (1 - (2 : ℝ) • Matrix.vecMulVec u.val u.val).mulVec
        (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) := by
  classical
  have he (a : Fin p) :
      (fun j : Fin n => if (j : ℕ) = (a : ℕ) then (1 : ℝ) else 0) =
        Pi.single (pivot (by omega : p ≤ n) a) 1 := by
    funext j
    simp [Pi.single_apply, Fin.ext_iff, pivot]
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · let i : Fin n := ⟨p, by omega⟩
    let u : U n := ⟨Pi.single i 1, by rw [dotProduct_single_one, Pi.single_eq_same]⟩
    refine ⟨u, fun a => ?_⟩
    rw [he]
    change (normalProduct (normals (by omega) ∅ x)).mulVec (Pi.single (pivot (by omega) a) 1) =
      (reflection u.val).mulVec (Pi.single (pivot (by omega) a) 1)
    have hu : u.val (pivot (by omega) a) = 0 :=
      Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp [i, pivot] at this; omega) _
    have hprod : normalProduct (normals (by omega) ∅ x) = 1 := by
      simp [normalProduct, normals, reflection, List.ofFn_const]
    rw [hprod, Matrix.one_mulVec, reflection, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_single_one, hu]
    simp
  · have hs' : S = {a} := by
      ext b
      exact ⟨fun hb => Finset.mem_singleton.2 (Finset.card_le_one_iff.1 hs hb ha),
        fun hb => (Finset.mem_singleton.1 hb).symm ▸ ha⟩
    subst S
    let u := (productNorm (by omega : p ≤ n) {a} x ⟨a, Finset.mem_singleton_self _⟩).val
    refine ⟨u, fun b => ?_⟩
    rw [he]
    change (normalProduct (normals (by omega) {a} x)).mulVec (Pi.single (pivot (by omega) b) 1) =
      (reflection u.val).mulVec (Pi.single (pivot (by omega) b) 1)
    congr 1
    have hfun : (fun i => reflection (normals (by omega : p ≤ n) {a} x i)) =
        fun i => if i = a then reflection u.val else 1 := by
      funext i
      by_cases h : i = a
      · subst h
        simp [normals, u]
      · simp [normals, h, reflection]
    rw [normalProduct, hfun]
    exact ofFn_single_prod a _

lemma low_skeleton_reflection (hn : 1 ≤ p ∧ 2 * p ≤ n) :
    letI := whiteheadCW hn
    ∀ v ∈ skeletonLT (Set.univ : Set (V n p)) n,
      ∃ x : U n, ∀ a : Fin p,
        v.val a = (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
          (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) := by
  letI := whiteheadCW hn
  intro v hv
  rcases RelCWComplex.mem_skeletonLT_iff.mp hv with h | ⟨d, hd, i, hi⟩
  · exact h.elim
  change Cell n p d at i
  obtain ⟨S, rfl⟩ := i
  have hd' : cellDim n S < n := by exact_mod_cast hd
  change v ∈ fullChart (by omega : p ≤ n) S '' ball 0 1 at hi
  obtain ⟨x, hx, rfl⟩ := hi
  rw [fullChart, dif_pos (ball_subset_closedBall hx)]
  exact small_chart_reflection hn S (low_cell_card hn S hd') _

lemma whitehead_structure (hn : 1 ≤ p ∧ 2 * p ≤ n) :
    ∃ c : RelCWComplex (Set.univ : Set (V n p)) ∅,
      letI := c
      RelCWComplex.FiniteDimensional (Set.univ : Set (V n p)) (D := ∅) ∧
        ∀ v : V n p, v ∈ skeletonLT (Set.univ : Set (V n p)) n →
          ∃ x : U n, ∀ a : Fin p,
            v.val a = (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
              (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) := by
  letI : RelCWComplex (Set.univ : Set (V n p)) ∅ := whiteheadCW hn
  refine ⟨whiteheadCW hn, ?_⟩
  exact ⟨⟨cellEventuallyEmpty n p⟩, low_skeleton_reflection hn⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Cells

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n p hp hn
  dsimp only
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1.Cells.whitehead_structure (n := n) (p := p) ⟨hp, hn⟩
