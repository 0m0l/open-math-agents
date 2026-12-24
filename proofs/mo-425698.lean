import OMAStatements.S_mo_425698
import Mathlib

open OMA.S_mo_425698

private lemma bDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    bDeriv i (fun _ => c) x = 0 := by
  simp [bDeriv, deriv_const]

private lemma cDeriv_inl_t_eq {n : ℕ} (i : Fin n) (p : (Fin n → ℝ) × ℝ)
    (f : (Fin n → ℝ) → ℝ) (h : ℝ → ℝ) :
    cDeriv (Sum.inl i) (fun q => h q.2 * f q.1) p = h p.2 * bDeriv i f p.1 := by
  simp only [cDeriv, bDeriv, deriv_const_mul_field]

private lemma cDeriv_inr_eq {n : ℕ} (p : (Fin n → ℝ) × ℝ)
    (c : ℝ) (h : ℝ → ℝ) :
    cDeriv (Sum.inr ()) (fun q => h q.2 * c) p = deriv h p.2 * c := by
  simp only [cDeriv, deriv_mul_const_field]

private lemma bChris_symm {n : ℕ} (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hsym : ∀ i j y, g i j y = g j i y)
    (c a b : Fin n) (x : Fin n → ℝ) :
    bChris n g ginv c a b x = bChris n g ginv c b a x := by
  simp only [bChris]
  congr 1; refine Finset.sum_congr rfl fun d _ => ?_
  rw [show g a b = g b a from funext fun y => hsym a b y]; ring

private lemma metric_compat {n : ℕ} (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hsym : ∀ i j y, g i j y = g j i y)
    (hinv : ∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0)
    (i j k : Fin n) (x : Fin n → ℝ) :
    (∑ m : Fin n, (g m k x * bChris n g ginv m i j x + g j m x * bChris n g ginv m i k x)) =
      bDeriv i (g j k) x := by
  have hterm : ∀ m d : Fin n,
      g m k x * (ginv m d x * (bDeriv i (g j d) x + bDeriv j (g i d) x - bDeriv d (g i j) x)) =
      (g k m x * ginv m d x) * (bDeriv i (g j d) x + bDeriv j (g i d) x - bDeriv d (g i j) x) :=
    fun m d => by rw [hsym m k x]; ring
  have hs1 : (∑ m : Fin n, g m k x * bChris n g ginv m i j x) =
      (1 / 2 : ℝ) * (bDeriv i (g j k) x + bDeriv j (g i k) x - bDeriv k (g i j) x) := by
    simp only [bChris, mul_left_comm (g _ k x) (1 / 2 : ℝ), ← Finset.mul_sum]
    congr 1
    calc (∑ m : Fin n, g m k x * ∑ d : Fin n,
            ginv m d x * (bDeriv i (g j d) x + bDeriv j (g i d) x - bDeriv d (g i j) x))
        = ∑ d : Fin n, (∑ m : Fin n, g k m x * ginv m d x) *
            (bDeriv i (g j d) x + bDeriv j (g i d) x - bDeriv d (g i j) x) := by
          simp_rw [Finset.mul_sum, hterm]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]
      _ = ∑ d : Fin n, (if k = d then (1 : ℝ) else 0) *
            (bDeriv i (g j d) x + bDeriv j (g i d) x - bDeriv d (g i j) x) :=
          Finset.sum_congr rfl fun d _ => by rw [hinv k d x]
      _ = bDeriv i (g j k) x + bDeriv j (g i k) x - bDeriv k (g i j) x := by simp [ite_mul]
  have hs2 : (∑ m : Fin n, g j m x * bChris n g ginv m i k x) =
      (1 / 2 : ℝ) * (bDeriv i (g k j) x + bDeriv k (g i j) x - bDeriv j (g i k) x) := by
    simp only [bChris, mul_left_comm (g j _ x) (1 / 2 : ℝ), ← Finset.mul_sum]
    congr 1
    calc (∑ m : Fin n, g j m x * ∑ d : Fin n,
            ginv m d x * (bDeriv i (g k d) x + bDeriv k (g i d) x - bDeriv d (g i k) x))
        = ∑ d : Fin n, (∑ m : Fin n, g j m x * ginv m d x) *
            (bDeriv i (g k d) x + bDeriv k (g i d) x - bDeriv d (g i k) x) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ d : Fin n, (if j = d then (1 : ℝ) else 0) *
            (bDeriv i (g k d) x + bDeriv k (g i d) x - bDeriv d (g i k) x) :=
          Finset.sum_congr rfl fun d _ => by rw [hinv j d x]
      _ = bDeriv i (g k j) x + bDeriv k (g i j) x - bDeriv j (g i k) x := by simp [ite_mul]
  rw [Finset.sum_add_distrib, hs1, hs2, show g k j = g j k from funext fun y => hsym k j y]
  ring

private lemma cone_chris_all {n : ℕ} (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hsym : ∀ i j y, g i j y = g j i y)
    (hinv : ∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0) :
    (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (x, t) = 0) ∧
    (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl i) (x, t) = 0) ∧
    (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inr ()) (x, t) = 0) ∧
    (∀ k, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inr ()) (x, t) = 0) ∧
    (∀ i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inl j) (x, t) = -t * g i j x) ∧
    (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = if k = j then t⁻¹ else 0) ∧
    (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr ()) (x, t) = if k = j then t⁻¹ else 0) ∧
    (∀ k i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = bChris n g ginv k i j x) := by
  have hdt_sq : deriv (fun s : ℝ => s ^ 2) t = 2 * t := by
    have hfn : (fun s : ℝ => s ^ 2) = fun s => s * s := funext fun s => by ring
    rw [hfn]; exact ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).deriv.trans (by ring)
  have hinvL : ∀ i j y, (∑ k : Fin n, ginv i k y * g k j y) = if i = j then 1 else 0 := by
    intro i j y
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => g r c y
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => ginv r c y
    have hAB : A * B = 1 := by
      ext r c; simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]; exact hinv r c y
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    have h := congrFun (congrFun hBA i) j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h; exact h
  have h0_1 : ∀ a b : Fin n ⊕ Unit, cDeriv a (fun _ : (Fin n → ℝ) × ℝ => (0 : ℝ)) (x, t) = 0 := by
    intro a b; cases a <;> simp [cDeriv, deriv_const]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cChris, Fintype.sum_sum_type, coneInv, coneG, cDeriv, deriv_const]
  · intro i; simp [cChris, Fintype.sum_sum_type, coneInv, coneG, cDeriv, deriv_const]
  · intro i; simp [cChris, Fintype.sum_sum_type, coneInv, coneG, cDeriv, deriv_const]
  · intro k; simp [cChris, Fintype.sum_sum_type, coneInv, coneG, cDeriv, deriv_const]
  · intro i j
    simp only [cChris, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, coneInv,
      zero_mul, Finset.sum_const_zero, zero_add, one_mul, coneG, cDeriv, deriv_const, add_zero, zero_sub]
    rw [deriv_mul_const_field, hdt_sq]; ring
  · intro k j
    simp only [cChris, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, coneInv,
      zero_mul, add_zero, coneG, cDeriv, deriv_const, sub_zero]
    have hsum : (∑ d : Fin n, (t ^ 2)⁻¹ * ginv k d x *
        deriv (fun s : ℝ => s ^ 2 * g j d x) t) =
        (t ^ 2)⁻¹ * (2 * t) * ∑ d : Fin n, ginv k d x * g j d x := by
      simp_rw [deriv_mul_const_field, hdt_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum]
    have hgj : (∑ d : Fin n, ginv k d x * g j d x) = if k = j then 1 else 0 := by
      calc _ = ∑ d : Fin n, ginv k d x * g d j x := Finset.sum_congr rfl fun d _ => by rw [hsym j d x]
        _ = if k = j then 1 else 0 := hinvL k j x
    rw [hgj]; split_ifs <;> field_simp [ht] <;> ring
  · intro k j
    simp only [cChris, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, coneInv,
      zero_mul, add_zero, coneG, cDeriv, deriv_const, sub_zero, zero_add]
    have hsum : (∑ d : Fin n, (t ^ 2)⁻¹ * ginv k d x *
        deriv (fun s : ℝ => s ^ 2 * g j d x) t) =
        (t ^ 2)⁻¹ * (2 * t) * ∑ d : Fin n, ginv k d x * g j d x := by
      simp_rw [deriv_mul_const_field, hdt_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum]
    have hgj : (∑ d : Fin n, ginv k d x * g j d x) = if k = j then 1 else 0 := by
      calc _ = ∑ d : Fin n, ginv k d x * g d j x := Finset.sum_congr rfl fun d _ => by rw [hsym j d x]
        _ = if k = j then 1 else 0 := hinvL k j x
    rw [hgj]; split_ifs <;> field_simp [ht] <;> ring
  · intro k i j
    simp only [cChris, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, coneInv,
      zero_mul, add_zero, coneG, bChris, cDeriv, bDeriv, deriv_const_mul_field]
    congr 1; refine Finset.sum_congr rfl fun d _ => ?_
    field_simp [ht]

theorem OMA.solution : type_of% @OMA.S_mo_425698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Inverse, determinant, homothety scaling
    intro n g ginv x t ht hsym hinv
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, coneG, coneInv,
            mul_zero, add_zero, Sum.inl.injEq]
          calc (∑ k : Fin n, t ^ 2 * g i k x * ((t ^ 2)⁻¹ * ginv k j x))
              = ∑ k : Fin n, g i k x * ginv k j x :=
                Finset.sum_congr rfl fun k _ => by field_simp [ht.ne']
            _ = if i = j then 1 else 0 := hinv i j x
        | inr u =>
          cases u; simp [Fintype.sum_sum_type, coneG, coneInv]
      | inr u =>
        cases u; cases b with
        | inl j => simp [Fintype.sum_sum_type, coneG, coneInv]
        | inr v => cases v; simp [Fintype.sum_sum_type, coneG, coneInv]
    · let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => t ^ 2 * g i j x
      let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.of fun a b => coneG n g a b (x, t)
      have hM : M = Matrix.fromBlocks B 0 0 (1 : Matrix Unit Unit ℝ) := by
        ext a b; cases a <;> cases b <;> simp [M, B, coneG, Matrix.fromBlocks]
      change M.det = t ^ (2 * n) * (Matrix.of fun i j => g i j x).det
      rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      have hB : B = t ^ 2 • Matrix.of fun i j => g i j x := by ext i j; simp [B]
      rw [hB, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
    · intro lam hlam a b
      cases a <;> cases b <;> simp only [coneG] <;> ring
  · -- (2) Christoffel symbols & homothety equivariance
    intro n g ginv x t ht _ _ hsym hinv
    have hch := cone_chris_all g ginv x t ht.ne' hsym hinv
    refine ⟨?_, ?_⟩
    · intro i j k
      exact ⟨hch.1, hch.2.1 i, hch.2.2.2.1 k, hch.2.2.2.2.1 i j,
        hch.2.2.2.2.2.1 k j, hch.2.2.2.2.2.2.1 k j, hch.2.2.2.2.2.2.2 k i j⟩
    · intro lam hlam c a b
      have hchL := cone_chris_all g ginv x (lam * t) (mul_pos hlam ht).ne' hsym hinv
      cases c with
      | inl k =>
        cases a with
        | inl i =>
          cases b with
          | inl j => rw [hchL.2.2.2.2.2.2.2 k i j, hch.2.2.2.2.2.2.2 k i j]; ring
          | inr u => cases u; rw [hchL.2.2.2.2.2.2.1 k i, hch.2.2.2.2.2.2.1 k i]; split_ifs <;> field_simp [hlam.ne', ht.ne'] <;> ring
        | inr u =>
          cases u; cases b with
          | inl j => rw [hchL.2.2.2.2.2.1 k j, hch.2.2.2.2.2.1 k j]; split_ifs <;> field_simp [hlam.ne', ht.ne'] <;> ring
          | inr v => cases v; rw [hchL.2.2.2.1 k, hch.2.2.2.1 k]; ring
      | inr u =>
        cases u; cases a with
        | inl i =>
          cases b with
          | inl j => rw [hchL.2.2.2.2.1 i j, hch.2.2.2.2.1 i j]; ring
          | inr v => cases v; rw [hchL.2.2.1 i, hch.2.2.1 i]; ring
        | inr v =>
          cases v; cases b with
          | inl j => rw [hchL.2.1 j, hch.2.1 j]; ring
          | inr w => cases w; rw [hchL.1, hch.1]; ring
  · -- (3) Riemann curvature tensor
    intro n g ginv x t ht _ _ hsym hinv
    have hch_at : ∀ (y : Fin n → ℝ) (s : ℝ), s ≠ 0 →
        (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (y, s) = 0) ∧
        (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl i) (y, s) = 0) ∧
        (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inr ()) (y, s) = 0) ∧
        (∀ k, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inr ()) (y, s) = 0) ∧
        (∀ i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inl j) (y, s) = -s * g i j y) ∧
        (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (y, s) = if k = j then s⁻¹ else 0) ∧
        (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr ()) (y, s) = if k = j then s⁻¹ else 0) ∧
        (∀ k i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl i) (Sum.inl j) (y, s) = bChris n g ginv k i j y) :=
      fun y s hs => cone_chris_all g ginv y s hs hsym hinv
    have ht_ev : ∀ᶠ s in nhds t, s ≠ 0 := isOpen_ne.mem_nhds ht.ne'
    refine ⟨?_, ?_, ?_⟩
    · intro a b d
      constructor
      · -- cRiem t t a b = 0
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hder : ∀ u v : Fin n ⊕ Unit, cDeriv u (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) v (Sum.inr ())) (x, t) = 0 := by
          intro u v; cases v with
          | inr w =>
            cases w; cases u with
            | inl i => simp [cDeriv, (fun s => (hch_at (Function.update x i s) t ht.ne').1)]
            | inr w' =>
              cases w'
              exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).1)).deriv
          | inl i =>
            cases u with
            | inl j => simp [cDeriv, (fun s => (hch_at (Function.update x j s) t ht.ne').2.2.1 i)]
            | inr w' =>
              cases w'
              exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).2.2.1 i)).deriv
        have hsum0 : ∀ u v : Fin n ⊕ Unit, (∑ e : Fin n,
            cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) u (Sum.inl e) (x, t) *
            cChris n (coneG n g) (coneInv n ginv) (Sum.inl e) v (Sum.inr ()) (x, t)) =
            (match u, v with
             | Sum.inl i, Sum.inl j => -g i j x
             | _, _ => 0) := by
          intro u v; cases u with
          | inr w => cases w; simp [(hch_at x t ht.ne').2.1]
          | inl i => cases v with
            | inr w => cases w; simp [(hch_at x t ht.ne').2.2.2.1]
            | inl j =>
              simp_rw [(hch_at x t ht.ne').2.2.2.2.1 i, (hch_at x t ht.ne').2.2.2.2.2.2.1 _ j]
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              field_simp [ht.ne']
        have ht0 : ∀ u v : Fin n ⊕ Unit,
            cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) u (Sum.inr ()) (x, t) *
            cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) v (Sum.inr ()) (x, t) = 0 := by
          intro u v; cases u <;> simp [(hch_at x t ht.ne').1, (hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.1]
        rw [hder a b, hder b a, sub_self, zero_add, Finset.sum_sub_distrib,
          hsum0 a b, hsum0 b a, ht0 a b, ht0 b a, sub_self, add_zero]
        cases a with
        | inr w => cases w; cases b <;> simp
        | inl i => cases b with
          | inr w => cases w; simp
          | inl j => simp [hsym i j x]
      · -- cRiem d t a b = 0
        cases d with
        | inr w =>
          cases w
          -- same as first component!
          simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
          have hder : ∀ u v : Fin n ⊕ Unit, cDeriv u (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) v (Sum.inr ())) (x, t) = 0 := by
            intro u v; cases v with
            | inr w' =>
              cases w'; cases u with
              | inl i => simp [cDeriv, fun s => (hch_at (Function.update x i s) t ht.ne').1]
              | inr w'' => cases w''; exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).1)).deriv
            | inl i =>
              cases u with
              | inl j => simp [cDeriv, fun s => (hch_at (Function.update x j s) t ht.ne').2.2.1 i]
              | inr w'' => cases w''; exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).2.2.1 i)).deriv
          have hsum0 : ∀ u v : Fin n ⊕ Unit, (∑ e : Fin n,
              cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) u (Sum.inl e) (x, t) *
              cChris n (coneG n g) (coneInv n ginv) (Sum.inl e) v (Sum.inr ()) (x, t)) =
              (match u, v with | Sum.inl i, Sum.inl j => -g i j x | _, _ => 0) := by
            intro u v; cases u with
            | inr w' => cases w'; simp [(hch_at x t ht.ne').2.1]
            | inl i => cases v with
              | inr w' => cases w'; simp [(hch_at x t ht.ne').2.2.2.1]
              | inl j =>
                simp_rw [(hch_at x t ht.ne').2.2.2.2.1 i, (hch_at x t ht.ne').2.2.2.2.2.2.1 _ j]
                simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                field_simp [ht.ne']
          have ht0 : ∀ u v : Fin n ⊕ Unit,
              cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) u (Sum.inr ()) (x, t) *
              cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) v (Sum.inr ()) (x, t) = 0 := by
            intro u v; cases u <;> simp [(hch_at x t ht.ne').1, (hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.1]
          rw [hder a b, hder b a, sub_self, zero_add, Finset.sum_sub_distrib,
            hsum0 a b, hsum0 b a, ht0 a b, ht0 b a, sub_self, add_zero]
          cases a with
          | inr w' => cases w'; cases b <;> simp
          | inl i => cases b with
            | inr w' => cases w'; simp
            | inl j => simp [hsym i j x]
        | inl k =>
          have hder : ∀ u v : Fin n ⊕ Unit,
              cDeriv u (cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) v (Sum.inr ())) (x, t) =
              match u, v with | Sum.inr (), Sum.inl j => if k = j then -(t ^ 2)⁻¹ else 0 | _, _ => 0 := by
            intro u v; cases v with
            | inr w =>
              cases w; cases u with
              | inl i => simp [cDeriv, fun s => (hch_at (Function.update x i s) t ht.ne').2.2.2.1 k]
              | inr w' => cases w'; exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).2.2.2.1 k)).deriv
            | inl j =>
              cases u with
              | inl i => simp [cDeriv, fun s => (hch_at (Function.update x i s) t ht.ne').2.2.2.2.2.2.1 k j]
              | inr w' =>
                cases w'
                have hev : (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr ()) (x, s)) =ᶠ[nhds t]
                    fun s => if k = j then s⁻¹ else 0 := ht_ev.mono fun s hs => (hch_at x s hs).2.2.2.2.2.2.1 k j
                by_cases hkj : k = j
                · simp only [if_pos hkj] at hev ⊢
                  exact (((hasDerivAt_inv ht.ne').congr_of_eventuallyEq hev).deriv)
                · simp only [if_neg hkj] at hev ⊢
                  exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
          simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hder]
          cases a with
          | inr w =>
            cases w; cases b with
            | inr w' => cases w'; simp
            | inl j =>
              simp only [sub_zero, Finset.sum_const_zero, add_zero, (hch_at x t ht.ne').2.2.2.1,
                (hch_at x t ht.ne').2.2.2.2.2.1 k, (hch_at x t ht.ne').2.2.2.2.2.2.1 _ j,
                (hch_at x t ht.ne').2.2.2.2.2.2.2 k j, (hch_at x t ht.ne').2.2.1, zero_mul, sub_zero]
              rw [show (Sum.inr default : Fin n ⊕ Unit) = Sum.inr () from rfl, (hch_at x t ht.ne').1]
              simp only [mul_zero, zero_sub, sub_zero, add_zero, neg_zero]
              rw [show (∑ x_1 : Fin n, (if k = x_1 then t⁻¹ else 0) * (if x_1 = j then t⁻¹ else 0)) =
                  if k = j then t⁻¹ * t⁻¹ else 0 by
                rw [Finset.sum_eq_single j]
                · simp
                · intro x_1 _ hx; simp [hx]
                · intro h; exact (h (Finset.mem_univ _)).elim]
              split_ifs <;> field_simp [ht.ne'] <;> ring
          | inl i =>
            cases b with
            | inr w =>
              cases w
              simp only [zero_sub, (hch_at x t ht.ne').2.2.2.1, (hch_at x t ht.ne').2.2.2.2.2.1 k,
                (hch_at x t ht.ne').2.2.2.2.2.2.1 _ i, (hch_at x t ht.ne').2.2.2.2.2.2.2 k i,
                (hch_at x t ht.ne').2.2.1, zero_mul]
              rw [show (Sum.inr default : Fin n ⊕ Unit) = Sum.inr () from rfl, (hch_at x t ht.ne').1]
              simp only [mul_zero, zero_sub, Finset.sum_neg_distrib]
              rw [show (∑ x_1 : Fin n, (if k = x_1 then t⁻¹ else 0) * (if x_1 = i then t⁻¹ else 0)) =
                  if k = i then t⁻¹ * t⁻¹ else 0 by
                rw [Finset.sum_eq_single i]
                · simp
                · intro x_1 _ hx; simp [hx]
                · intro h; exact (h (Finset.mem_univ _)).elim]
              split_ifs <;> field_simp [ht.ne'] <;> ring
            | inl j =>
              simp only [sub_self, zero_add, (hch_at x t ht.ne').2.2.1, zero_mul, add_zero,
                (hch_at x t ht.ne').2.2.2.2.2.2.2 k, (hch_at x t ht.ne').2.2.2.2.2.2.1]
              simp only [Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              rw [bChris_symm g ginv hsym k i j x]; field_simp [ht.ne']; ring
    · intro i j k
      constructor
      · -- cRiem t k t j = 0
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : cDeriv (Sum.inr ()) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inl k)) (x, t) = -g j k x := by
          have hev : (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inl k) (x, s)) =ᶠ[nhds t]
              fun s => -s * g j k x := ht_ev.mono fun s hs => (hch_at x s hs).2.2.2.2.1 j k
          exact ((((hasDerivAt_id' t).neg.mul_const (g j k x)).congr_of_eventuallyEq hev).deriv).trans (by ring)
        have hd2 : cDeriv (Sum.inl j) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl k)) (x, t) = 0 := by
          simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl k) (Function.update x j s, t)) = fun _ => 0 from
            funext fun s => (hch_at _ t ht.ne').2.1 k, deriv_const]
        rw [hd1, hd2, sub_zero]
        simp_rw [(hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.2.2.1 j,
          (hch_at x t ht.ne').2.2.2.2.2.1 _ k, (hch_at x t ht.ne').1]
        rw [Finset.sum_eq_single k]
        · simp; field_simp [ht.ne']; ring
        · intro x_1 _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · -- cRiem t k i j = 0 via metric compatibility
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : ∀ a b : Fin n,
            cDeriv (Sum.inl a) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl b) (Sum.inl k)) (x, t) =
            -t * bDeriv a (g b k) x := by
          intro a b; simp only [cDeriv]
          rw [show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl b) (Sum.inl k) (Function.update x a s, t)) =
              fun s => -t * g b k (Function.update x a s) from funext fun s => (hch_at _ t ht.ne').2.2.2.2.1 b k]
          exact deriv_const_mul_field (-t)
        rw [hd1 i j, hd1 j i]
        simp_rw [(hch_at x t ht.ne').2.2.1, (hch_at x t ht.ne').2.2.2.2.1,
          (hch_at x t ht.ne').2.2.2.2.2.2.2]
        simp only [zero_mul, sub_self, add_zero]
        have hmc1 := metric_compat g ginv hsym hinv i j k x
        have hmc2 := metric_compat g ginv hsym hinv j i k x
        have hsub : bDeriv i (g j k) x - bDeriv j (g i k) x =
            ∑ m : Fin n, (g j m x * bChris n g ginv m i k x - g i m x * bChris n g ginv m j k x) := by
          rw [← hmc1, ← hmc2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [bChris_symm g ginv hsym m i j x]; ring
        rw [show (-t * bDeriv i (g j k) x - -t * bDeriv j (g i k) x) =
            -t * (bDeriv i (g j k) x - bDeriv j (g i k) x) by ring, hsub,
            show (∑ e : Fin n, (-t * g i e x * bChris n g ginv e j k x - -t * g j e x * bChris n g ginv e i k x)) =
              -t * ∑ e : Fin n, (g i e x * bChris n g ginv e j k x - g j e x * bChris n g ginv e i k x) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring,
            ← mul_add, ← Finset.sum_add_distrib]
        simp
    · intro i j k l
      simp only [cRiem, bRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have hd1 : ∀ a b : Fin n,
          cDeriv (Sum.inl a) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl b) (Sum.inl k)) (x, t) =
          bDeriv a (bChris n g ginv l b k) x := by
        intro a b; simp only [cDeriv, bDeriv]
        rw [show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl b) (Sum.inl k) (Function.update x a s, t)) =
            fun s => bChris n g ginv l b k (Function.update x a s) from funext fun s => (hch_at _ t ht.ne').2.2.2.2.2.2.2 l b k]
      rw [hd1 i j, hd1 j i]
      simp_rw [(hch_at x t ht.ne').2.2.2.2.2.2.2, (hch_at x t ht.ne').2.2.2.2.2.2.1, (hch_at x t ht.ne').2.2.2.2.1]
      have ht_term : ((if l = i then t⁻¹ else 0) * (-t * g j k x) - (if l = j then t⁻¹ else 0) * (-t * g i k x)) =
          -((if l = i then g j k x else 0) - (if l = j then g i k x else 0)) := by
        split_ifs <;> field_simp [ht.ne'] <;> ring
      rw [ht_term]; ring
  · -- (4) Ricci tensor & Einstein equivalence
    intro n g ginv x t ht _ _ hsym hinv
    have hch_at : ∀ (y : Fin n → ℝ) (s : ℝ), s ≠ 0 →
        (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (y, s) = 0) ∧
        (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl i) (y, s) = 0) ∧
        (∀ i, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inr ()) (y, s) = 0) ∧
        (∀ k, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inr ()) (y, s) = 0) ∧
        (∀ i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl i) (Sum.inl j) (y, s) = -s * g i j y) ∧
        (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (y, s) = if k = j then s⁻¹ else 0) ∧
        (∀ k j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr ()) (y, s) = if k = j then s⁻¹ else 0) ∧
        (∀ k i j, cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl i) (Sum.inl j) (y, s) = bChris n g ginv k i j y) :=
      fun y s hs => cone_chris_all g ginv y s hs hsym hinv
    have ht_ev : ∀ᶠ s in nhds t, s ≠ 0 := isOpen_ne.mem_nhds ht.ne'
    have hRtt : ∀ a : Fin n ⊕ Unit, cRiem n (coneG n g) (coneInv n ginv) a (Sum.inr ()) a (Sum.inr ()) (x, t) = 0 := by
      intro a; cases a with
      | inr w =>
        cases w; simp [cRiem, Fintype.sum_sum_type, cDeriv, (hch_at x t ht.ne').1, (hch_at x t ht.ne').2.1]
      | inl i =>
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : cDeriv (Sum.inl i) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inr ()) (Sum.inr ())) (x, t) = 0 := by
          simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inr ()) (Sum.inr ()) (Function.update x i s, t)) = fun _ => 0 from
            funext fun s => (hch_at _ t ht.ne').2.2.2.1 i, deriv_const]
        have hd2 : cDeriv (Sum.inr ()) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl i) (Sum.inr ())) (x, t) = -(t ^ 2)⁻¹ := by
          have hev : (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl i) (Sum.inr ()) (x, s)) =ᶠ[nhds t] fun s => s⁻¹ :=
            ht_ev.mono fun s hs => by simpa using (hch_at x s hs).2.2.2.2.2.2.1 i i
          exact ((hasDerivAt_inv ht.ne').congr_of_eventuallyEq hev).deriv
        rw [hd1, hd2]
        rw [show (Sum.inr default : Fin n ⊕ Unit) = Sum.inr () from rfl,
          (hch_at x t ht.ne').2.2.2.1, zero_mul, sub_zero]
        simp_rw [(hch_at x t ht.ne').2.2.2.2.2.1 i,
          (hch_at x t ht.ne').2.2.2.2.2.2.1 _ i, (hch_at x t ht.ne').2.2.2.1]
        simp only [mul_zero, sub_zero, Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single i]
        · simp [(hch_at x t ht.ne').1]; field_simp [ht.ne']; ring
        · intro x_1 _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hRlt : ∀ l k i : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl k) (Sum.inl i) (Sum.inr ()) (x, t) = 0 := by
      intro l k i
      simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have hd1 : cDeriv (Sum.inl i) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inr ()) (Sum.inl k)) (x, t) = 0 := by
        simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inr ()) (Sum.inl k) (Function.update x i s, t)) = fun _ => if l = k then t⁻¹ else 0 from
          funext fun s => (hch_at _ t ht.ne').2.2.2.2.2.1 l k, deriv_const]
      have hd2 : cDeriv (Sum.inr ()) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl i) (Sum.inl k)) (x, t) = 0 := by
        have hev : (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl i) (Sum.inl k) (x, s)) =ᶠ[nhds t]
            fun _ => bChris n g ginv l i k x := ht_ev.mono fun s hs => (hch_at x s hs).2.2.2.2.2.2.2 l i k
        exact ((hasDerivAt_const t _).congr_of_eventuallyEq hev).deriv
      rw [hd1, hd2, sub_self, zero_add]
      rw [show (Sum.inr default : Fin n ⊕ Unit) = Sum.inr () from rfl]
      simp only [(hch_at x t ht.ne').2.2.2.2.2.2.2, (hch_at x t ht.ne').2.2.2.2.2.1,
        (hch_at x t ht.ne').2.2.2.2.2.2.1, (hch_at x t ht.ne').2.2.2.1,
        (hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.1,
        zero_mul, mul_zero, sub_self, sub_zero, add_zero, Finset.sum_sub_distrib]
      rw [show (∑ x_1 : Fin n, bChris n g ginv l i x_1 x * if x_1 = k then t⁻¹ else 0) = bChris n g ginv l i k x * t⁻¹ by
            rw [Finset.sum_eq_single k]
            · simp
            · intro x_1 _ hx; simp [hx]
            · intro h; exact (h (Finset.mem_univ _)).elim,
          show (∑ x_1 : Fin n, (if l = x_1 then t⁻¹ else 0) * bChris n g ginv x_1 i k x) = t⁻¹ * bChris n g ginv l i k x by
            rw [Finset.sum_eq_single l]
            · simp
            · intro x_1 _ hx; simp [Ne.symm hx]
            · intro h; exact (h (Finset.mem_univ _)).elim]
      ring
    have hRtk : ∀ k j : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = 0 := by
      intro k j
      simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have hd1 : cDeriv (Sum.inr ()) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inl k)) (x, t) = -g j k x := by
        have hev : (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inl k) (x, s)) =ᶠ[nhds t]
            fun s => -s * g j k x := ht_ev.mono fun s hs => (hch_at x s hs).2.2.2.2.1 j k
        exact ((((hasDerivAt_id' t).neg.mul_const (g j k x)).congr_of_eventuallyEq hev).deriv).trans (by ring)
      have hd2 : cDeriv (Sum.inl j) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl k)) (x, t) = 0 := by
        simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inl k) (Function.update x j s, t)) = fun _ => 0 from
          funext fun s => (hch_at _ t ht.ne').2.1 k, deriv_const]
      rw [hd1, hd2, sub_zero]
      simp_rw [(hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.2.2.1 j,
        (hch_at x t ht.ne').2.2.2.2.2.1 _ k, (hch_at x t ht.ne').1]
      rw [Finset.sum_eq_single k]
      · simp; field_simp [ht.ne']; ring
      · intro x_1 _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRtj : ∀ j : Fin n, cRic n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (x, t) = 0 := by
      intro j
      simp only [cRic, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have h00 : cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (Sum.inl j) (x, t) = 0 := by
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : cDeriv (Sum.inr ()) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inr ())) (x, t) = 0 :=
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (ht_ev.mono fun s hs => (hch_at x s hs).2.2.1 j)).deriv
        have hd2 : cDeriv (Sum.inl j) (cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ())) (x, t) = 0 := by
          simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (Function.update x j s, t)) = fun _ => 0 from
            funext fun s => (hch_at _ t ht.ne').1, deriv_const]
        rw [hd1, hd2]; simp [(hch_at x t ht.ne').1, (hch_at x t ht.ne').2.1, (hch_at x t ht.ne').2.2.2.1]
      have hli : ∀ i : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inr ()) (Sum.inl i) (Sum.inl j) (x, t) = 0 := by
        intro i
        simp only [cRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : cDeriv (Sum.inl i) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl j) (Sum.inr ())) (x, t) = 0 := by
          simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl j) (Sum.inr ()) (Function.update x i s, t)) = fun _ => if i = j then t⁻¹ else 0 from
            funext fun s => (hch_at _ t ht.ne').2.2.2.2.2.2.1 i j, deriv_const]
        have hd2 : cDeriv (Sum.inl j) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl i) (Sum.inr ())) (x, t) = 0 := by
          simp only [cDeriv, show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inl i) (Sum.inr ()) (Function.update x j s, t)) = fun _ => t⁻¹ from
            funext fun s => by simpa using (hch_at _ t ht.ne').2.2.2.2.2.2.1 i i, deriv_const]
        rw [hd1, hd2, sub_self, zero_add]
        simp_rw [(hch_at x t ht.ne').2.2.1, (hch_at x t ht.ne').2.2.2.2.2.2.2 i,
          (hch_at x t ht.ne').2.2.2.2.2.2.1]
        simp only [zero_mul, add_zero, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [bChris_symm g ginv hsym i i j x]; ring
      rw [h00, add_zero]; exact Finset.sum_eq_zero fun i _ => hli i
    have hRjt : ∀ j : Fin n, cRic n (coneG n g) (coneInv n ginv) (Sum.inl j) (Sum.inr ()) (x, t) = 0 := by
      intro j
      simp only [cRic, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have h0 : cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inr ()) (Sum.inr ()) (x, t) = 0 := by
        simp [cRiem]
      rw [h0, add_zero]; exact Finset.sum_eq_zero fun l _ => hRlt l j l
    have hRkj : ∀ k j : Fin n, cRic n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (x, t) =
        bRic n g ginv k j x - ((n : ℝ) - 1) * g k j x := by
      intro k j
      simp only [cRic, bRic, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hRtk k j, add_zero]
      have hbase : ∀ l : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl k) (Sum.inl l) (Sum.inl j) (x, t) =
          bRiem n g ginv l k l j x - (g j k x - (if l = j then g l k x else 0)) := by
        intro l
        simp only [cRiem, bRiem, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
        have hd1 : ∀ a b : Fin n,
            cDeriv (Sum.inl a) (cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl b) (Sum.inl k)) (x, t) =
            bDeriv a (bChris n g ginv l b k) x := by
          intro a b; simp only [cDeriv, bDeriv]
          rw [show (fun s => cChris n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl b) (Sum.inl k) (Function.update x a s, t)) =
              fun s => bChris n g ginv l b k (Function.update x a s) from funext fun s => (hch_at _ t ht.ne').2.2.2.2.2.2.2 l b k]
        rw [hd1 l j, hd1 j l]
        simp_rw [(hch_at x t ht.ne').2.2.2.2.2.2.2, (hch_at x t ht.ne').2.2.2.2.2.2.1, (hch_at x t ht.ne').2.2.2.2.1]
        have ht_term : t⁻¹ * (-t * g j k x) - (if l = j then t⁻¹ else 0) * (-t * g l k x) =
            -(g j k x - if l = j then g l k x else 0) := by
          split_ifs <;> field_simp [ht.ne'] <;> ring
        rw [if_pos trivial, ht_term]; ring
      simp_rw [hbase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hsym j k x]
      ring
    refine ⟨by simp [cRic, Fintype.sum_sum_type, hRtt], fun j => ⟨hRtj j, hRjt j⟩, hRkj, ?_⟩
    constructor
    · intro h k j; linarith [h (Sum.inl k) (Sum.inl j), hRkj k j]
    · intro h a b
      cases a with
      | inr w => cases w; cases b with
        | inr v => cases v; simp [cRic, Fintype.sum_sum_type, hRtt]
        | inl j => exact hRtj j
      | inl k => cases b with
        | inr v => cases v; exact hRjt k
        | inl j => rw [hRkj k j, h k j, sub_self]
  · -- (5) Homothety-invariant cone almost-complex structure
    intro V _ _ φ ξ η g t lam ht hlam hac
    rcases hac with ⟨hηξ, hφξ, hηφ, hφ2, hgφ, hgξ, hgsym⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u; ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_neg, hφ2, map_sub, map_smul,
          hφξ, smul_zero, sub_zero, mul_div_cancel_left₀ _ ht.ne', add_sub_cancel_right]
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_neg, map_sub, map_smul,
          hηφ, hηξ, smul_eq_mul, mul_one, zero_sub, mul_neg, mul_div_cancel₀ _ ht.ne']
    · intro u v
      simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hgφ, hgξ, hgsym _ ξ, hηφ, hηξ]
      field_simp [ht.ne']; ring
    · intro u
      have hskew : ∀ w : V, g (φ w) w = 0 := by
        intro w
        have h1 := hgφ (φ w) w
        rw [hφ2 w, hηφ w, zero_mul, sub_zero, map_add, map_neg, map_smul,
          LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
          hgξ, hηφ w, mul_zero, add_zero, hgsym w (φ w)] at h1
        linarith
      simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hskew u.1, hgξ]
      field_simp [ht.ne']; ring
    · intro u; ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, mul_div_mul_left _ _ hlam.ne']
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · -- (6) 3-Sasakian quaternion algebra on the cone
    intro V _ _ φ ξ η g t ht hac h01 h12 h20 h10 h21 h02 hp01 hp12 hp20 hf01 hf12 hf20 he01 he12 he20 u
    have hc01 : coneJ (φ 0) (ξ 0) (η 0) t (coneJ (φ 1) (ξ 1) (η 1) t u) = coneJ (φ 2) (ξ 2) (η 2) t u := by
      ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, hf01, hp01,
          mul_div_cancel_left₀ _ ht.ne']; abel
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, smul_eq_mul,
          he01, h01, mul_zero, sub_zero]
    have hc12 : coneJ (φ 1) (ξ 1) (η 1) t (coneJ (φ 2) (ξ 2) (η 2) t u) = coneJ (φ 0) (ξ 0) (η 0) t u := by
      ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, hf12, hp12,
          mul_div_cancel_left₀ _ ht.ne']; abel
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, smul_eq_mul,
          he12, h12, mul_zero, sub_zero]
    have hc20 : coneJ (φ 2) (ξ 2) (η 2) t (coneJ (φ 0) (ξ 0) (η 0) t u) = coneJ (φ 1) (ξ 1) (η 1) t u := by
      ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, hf20, hp20,
          mul_div_cancel_left₀ _ ht.ne']; abel
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, smul_eq_mul,
          he20, h20, mul_zero, sub_zero]
    have hc012 : coneJ (φ 0) (ξ 0) (η 0) t (coneJ (φ 1) (ξ 1) (η 1) t (coneJ (φ 2) (ξ 2) (η 2) t u)) = -u := by
      have hc12_u : coneJ (φ 1) (ξ 1) (η 1) t (coneJ (φ 2) (ξ 2) (η 2) t u) = coneJ (φ 0) (ξ 0) (η 0) t u := hc12
      rw [hc12_u]
      rcases hac 0 with ⟨hηξ, hφξ, hηφ, hφ2, _, _, _⟩
      ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_neg, hφ2, map_sub, map_smul,
          hφξ, smul_zero, sub_zero, mul_div_cancel_left₀ _ ht.ne', add_sub_cancel_right]
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_neg, map_sub, map_smul,
          hηφ, hηξ, smul_eq_mul, mul_one, zero_sub, mul_neg, mul_div_cancel₀ _ ht.ne']
    exact ⟨hc01, hc12, hc20, hc012⟩
