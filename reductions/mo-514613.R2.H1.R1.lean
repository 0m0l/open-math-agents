import OMAReductions.R_mo_514613_R2

/-!
Sun's prime-difference matrices, MathOverflow 514613 and OEIS A228638.
This reduces the positive-border obstruction of @nickpon's conditional condensation formula.
Using reversal as in @Abomination81's decomposition, the identity expresses the obstruction
as a single quadratic moment on the antisymmetric space of dimension floor(n/2).
The initial 77 orders have exact integral certificates. The rolling Toeplitz evaluation checks
every component of each scaled solution using signed base digits with a proven residual bound.
The remaining hypotheses are the two forbidden moments for prime and composite endpoint distance.
Credit: @i-qedaudit.
-/

namespace OMA.R_mo_514613_R2_H1_R1
open Matrix OMA.S_mo_514613

theorem fold_reversal {n : ℕ} (f : Fin n → ℚ) (hz : ∀ i, i.rev = i → f i = 0) :
    ∑ i, f i = ∑ j : {i : Fin n // i < i.rev}, (f j.val + f j.val.rev) := by
  classical
  let left (i : Fin n) := if i < i.rev then f i else 0
  let right (i : Fin n) := if i < i.rev then f i.rev else 0
  have spl (i : Fin n) : f i = left i + right i.rev := by
    dsimp [left,right]
    by_cases h : i < i.rev
    · simp [h, not_lt_of_ge h.le]
    · by_cases h' : i.rev < i
      · simp [h,h']
      · have he : i.rev=i := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
        simp [he,hz i he]
  have revsum : (∑ i : Fin n, right i.rev) = ∑ i, right i := Equiv.sum_comp Fin.revPerm right
  calc
    _ = ∑ i : Fin n, (left i + right i.rev) := Finset.sum_congr rfl fun i _ => spl i
    _ = (∑ i, left i) + ∑ i, right i := by rw [Finset.sum_add_distrib, revsum]
    _ = ∑ i : Fin n, if i < i.rev then f i + f i.rev else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i < i.rev <;> simp [left,right,h]
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _

theorem half_dot {n : ℕ} (u x : Fin n → ℚ) (hx : ∀ i, x i.rev = -x i) :
    ∑ i, u i*x i = ∑ j : {i : Fin n // i < i.rev}, (u j.val-u j.val.rev)*x j.val := by
  rw [fold_reversal (fun i => u i*x i) (by
    intro i hi
    have h := hx i
    rw [hi] at h
    have hz : x i=0 := by linarith
    simp [hz])]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx]
  ring

theorem reflect_entry {n : ℕ} (i j : Fin n) : A n i j.rev = A n i.rev j := by
  have he : (i.val : ℤ)-j.rev.val = -((i.rev.val : ℤ)-j.val) := by
    change (i.val:ℤ)-((n-(j.val+1):ℕ):ℤ) = -(((n-(i.val+1):ℕ):ℤ)-j.val)
    omega
  change (if ((i.val:ℤ)-j.rev.val).natAbs.Prime then (1:ℚ) else 0) = _
  rw [he, Int.natAbs_neg]
  rfl

theorem reflect_mul {n : ℕ} (x : Fin n → ℚ) :
    A n *ᵥ (fun j => x j.rev) = fun i => (A n *ᵥ x) i.rev := by
  funext i
  change (∑ j, A n i j * x j.rev) = ∑ j, A n i.rev j * x j
  calc
    _ = ∑ j, A n i j.rev * x j := by
      apply Fintype.sum_equiv Fin.revPerm
      intro j
      simp
    _ = _ := by simp only [reflect_entry]

theorem solution_skew {n : ℕ} (hdet : (A n).det ≠ 0) (u x : Fin n → ℚ)
    (hx : A n *ᵥ x = fun i => u i-u i.rev) : ∀ i, x i.rev = -x i := by
  have hinj : Function.Injective (A n).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (A n)).mpr (isUnit_iff_ne_zero.mpr hdet))
  have he : (fun j => x j.rev) = -x := by
    apply hinj
    rw [reflect_mul, Matrix.mulVec_neg, hx]
    funext i
    simp
  exact fun i => congrFun he i

theorem half_card (n : ℕ) : Fintype.card {i : Fin n // i < i.rev} = n/2 := by
  let e : {i : Fin n // i < i.rev} ≃ Fin (n/2) := {
    toFun := fun i => ⟨i.val.val, by
      have h := i.property
      change i.val.val < n-(i.val.val+1) at h
      omega⟩
    invFun := fun j => ⟨⟨j.val,by omega⟩,by change j.val < n-(j.val+1); omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

theorem border_models (n : ℕ) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let B (v : Fin n → ℚ) (a : ℚ) := Matrix.fromBlocks (A n)
      (Matrix.of fun i (_ : Unit) => v i) (Matrix.of fun (_ : Unit) j => u j)
      (Matrix.of fun (_ _ : Unit) => a)
    (B u 0).det = (A (n+1)).det ∧
      (B (fun i => u i.rev) (if (n+1).Prime then 1 else 0)).det =
        ((A (n+2)).submatrix (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
          (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))).det := by
  intro u B
  let e₀ : (Fin n ⊕ Unit) ≃ Fin (n+1) := {
    toFun := Sum.elim Fin.succ (fun _ => 0)
    invFun := Fin.cases (Sum.inr ()) Sum.inl
    left_inv := by intro t; cases t with
                   | inl i => simp
                   | inr j => cases j; rfl
    right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  let e₁ : (Fin n ⊕ Unit) ≃ Fin (n+1) := {
    toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
    invFun := Fin.lastCases (Sum.inr ()) Sum.inl
    left_inv := by intro t; cases t with
                   | inl i => simp
                   | inr j => cases j; simp
    right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  have h₀ : B u 0 = (A (n+1)).submatrix e₀ e₀ := by
    ext (i|i) (j|j)
    · change A n i j = A (n+1) i.succ j.succ
      simp [A]
    · change u i = A (n+1) i.succ 0
      change (if (i.val+1).Prime then (1:ℚ) else 0) = (if ((((i.val+1:ℕ):ℤ)-0).natAbs).Prime then 1 else 0)
      rw [sub_zero]; rfl
    · change u j = A (n+1) 0 j.succ
      change (if (j.val+1).Prime then (1:ℚ) else 0) = (if ((0-((j.val+1:ℕ):ℤ)).natAbs).Prime then 1 else 0)
      rw [zero_sub,Int.natAbs_neg]; rfl
    · change (0:ℚ) = A (n+1) 0 0
      norm_num [A]
  refine ⟨by rw [h₀, det_submatrix_equiv_self], ?_⟩
  let L : Fin (n+1) → Fin (n+2) := Fin.lastCases (0 : Fin (n+2)) (fun i : Fin n => i.succ.castSucc)
  let R : Fin (n+1) → Fin (n+2) := Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc)
  let M := (A (n+2)).submatrix L R
  have h₁ : B (fun i => u i.rev) (if (n+1).Prime then 1 else 0) = M.submatrix e₁ e₁ := by
    ext (i|i) (j|j)
    · change A n i j = A (n+2) (L i.castSucc) (R j.castSucc)
      simp [L,R,A]
    · change u i.rev = A (n+2) (L i.castSucc) (R (Fin.last n))
      simp only [L,R,Fin.lastCases_castSucc,Fin.lastCases_last]
      change (if (i.rev.val+1).Prime then (1:ℚ) else 0) =
        (if ((↑(i.val+1) - (↑(n+1):ℤ)).natAbs).Prime then 1 else 0)
      rw [show (↑(i.val+1) - (↑(n+1):ℤ)) = -((i.rev.val+1:ℕ):ℤ) by
        change (↑(i.val+1) - (↑(n+1):ℤ)) = -((n-(i.val+1)+1:ℕ):ℤ); omega]
      rw [Int.natAbs_neg]; rfl
    · change u j = A (n+2) (L (Fin.last n)) (R j.castSucc)
      simp only [L,R,Fin.lastCases_last,Fin.lastCases_castSucc]
      change (if (j.val+1).Prime then (1:ℚ) else 0) = (if ((0-((j.val+1:ℕ):ℤ)).natAbs).Prime then 1 else 0)
      rw [zero_sub,Int.natAbs_neg]; rfl
    · change (if (n+1).Prime then (1:ℚ) else 0) = A (n+2) (L (Fin.last n)) (R (Fin.last n))
      simp only [L,R,Fin.lastCases_last]
      change (if (n+1).Prime then (1:ℚ) else 0) = (if ((0-((n+1:ℕ):ℤ)).natAbs).Prime then 1 else 0)
      rw [zero_sub,Int.natAbs_neg]; rfl
  change _ = M.det
  rw [h₁,det_submatrix_equiv_self]

theorem one_border (n : ℕ) (h : (A n).det ≠ 0) (u v : Fin n → ℚ) (a : ℚ) :
    (Matrix.fromBlocks (A n) (Matrix.of fun i (_ : Unit) => v i)
      (Matrix.of fun (_ : Unit) j => u j) (Matrix.of fun (_ _ : Unit) => a)).det =
      (A n).det * (a - u ⬝ᵥ ((A n)⁻¹ *ᵥ v)) := by
  let _ : Invertible (A n) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_unique (n := Unit),Matrix.invOf_eq_nonsing_inv,Matrix.mul_assoc]
  rfl

/-- The positive-border difference is one scalar moment of the antisymmetric forcing. -/
theorem moment_identity {n : ℕ} (hn : (A n).det ≠ 0) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    let v (i : Fin n) := u i.rev
    let x := (A n)⁻¹ *ᵥ (u-v)
    let M := (A (n+2)).submatrix (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))
    M.det - (A (n+1)).det = (A n).det * (a + u ⬝ᵥ x) := by
  intro u a v x M
  obtain ⟨hpr,hm⟩ := border_models n
  have hp : (A (n+1)).det = (A n).det * (0 - u ⬝ᵥ ((A n)⁻¹ *ᵥ u)) :=
    hpr.symm.trans (one_border n hn u u 0)
  have hc : M.det = (A n).det * (a - u ⬝ᵥ ((A n)⁻¹ *ᵥ v)) :=
    hm.symm.trans (one_border n hn u v a)
  have hd : u ⬝ᵥ x = u ⬝ᵥ ((A n)⁻¹ *ᵥ u) - u ⬝ᵥ ((A n)⁻¹ *ᵥ v) := by
    dsimp only [x]
    rw [Matrix.mulVec_sub,dotProduct_sub]
  rw [hd,hp,hc]
  ring

theorem half_system {n : ℕ} (hn : (A n).det ≠ 0) (u : Fin n → ℚ) :
    let x := (A n)⁻¹ *ᵥ (fun i => u i-u i.rev)
    (∀ i : {i : Fin n // i < i.rev}, (∑ j : {j : Fin n // j < j.rev},
      (A n i.val j.val-A n i.val j.val.rev)*x j.val) = u i.val-u i.val.rev) ∧
      u ⬝ᵥ x = ∑ j : {j : Fin n // j < j.rev}, (u j.val-u j.val.rev)*x j.val := by
  intro x
  have hx : A n *ᵥ x = fun i => u i-u i.rev := by
    change A n *ᵥ ((A n)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
  have skew := solution_skew hn u x hx
  constructor
  · intro i
    exact (half_dot (fun j => A n i.val j) x skew).symm.trans (congrFun hx i.val)
  · exact half_dot u x skew

theorem sum_nat_indices (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- Each packed row stores signed integer coefficients. The least significant digit is
coordinate zero. The absolute values of all computed products are unrestricted. -/
theorem cert_sound (n width code : ℕ) (scale : ℤ) :
    let y (i : ℕ) : ℤ :=
      let b := (code >>> (width*i)) % (2^width)
      if b%2=0 then (b/2:ℕ) else Int.negSucc (b/2)
    let wt (i j : ℕ) : ℤ := if ((i:ℤ)-j).natAbs.Prime then 1 else 0
    let edge (i : ℕ) : ℤ := if (i+1).Prime then 1 else 0
    (∀ i : Fin n, ((List.range n).map (fun j => wt i.val j*y j)).sum =
      scale*(edge i.val-edge (n-(i.val+1)))) →
    scale*edge n + ((List.range n).map (fun i => edge i*y i)).sum ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  intro y wt edge hr hs u a
  have hh (i : Fin n) : (∑ j : Fin n, wt i.val j.val*y j.val) = scale*(edge i.val-edge i.rev.val) := by
    rw [← sum_nat_indices n (fun j => wt i.val j*y j)]
    exact hr i
  have wz (i j : Fin n) : ((wt i.val j.val : ℤ):ℚ) = A n i j := by
    change (↑(if ((i.val:ℤ)-j.val).natAbs.Prime then (1:ℤ) else 0):ℚ) =
      if ((i.val:ℤ)-j.val).natAbs.Prime then (1:ℚ) else 0
    split <;> simp_all
  have vz (i : Fin n) : ((edge i.val : ℤ):ℚ) = u i := by
    dsimp [edge,u]; split <;> norm_num
  have az : ((edge n:ℤ):ℚ) = a := by dsimp [edge,a]; split <;> norm_num
  refine ⟨(scale:ℚ), (fun i => (y i.val:ℚ)), ?_, ?_⟩
  · funext i
    change (∑ j : Fin n, A n i j * (y j.val:ℚ)) = (scale:ℚ)*(u i-u i.rev)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_sub,wz,vz] using
      congrArg (fun t : ℤ => (t:ℚ)) (hh i)
  · change (scale:ℚ)*a + (∑ i : Fin n, u i * (y i.val:ℚ)) ≠ 0
    have h : scale*edge n + ((List.range n).map (fun i => edge i*y i)).sum ≠ 0 := hs
    rw [sum_nat_indices] at h
    have hq : ((scale*edge n+(∑ i : Fin n,edge i.val*y i.val):ℤ):ℚ) ≠ 0 := by exact_mod_cast h
    simpa only [Int.cast_sum,Int.cast_add,Int.cast_mul,vz,az] using hq

theorem list_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- A zero base expansion with all signed digits of absolute value below the base
has every digit zero, by reducing modulo the base and dividing. -/
theorem signed_digits_zero (n : ℕ) (B : ℤ) (hb : 0 < B) (f : ℕ → ℤ)
    (hsmall : ∀ i < n, |f i| < B) (hz : ∑ i ∈ Finset.range n, B^i*f i = 0) :
    ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    let rest := ∑ i ∈ Finset.range n, B^i*f (i+1)
    have hsplit : B*rest+f 0 = 0 := by
      rw [Finset.sum_range_succ'] at hz
      simpa only [pow_succ',mul_assoc,pow_zero,one_mul,← Finset.mul_sum,rest] using hz
    have hd : B ∣ f 0 := ⟨-rest,by linear_combination hsplit⟩
    have h0 : f 0 = 0 := by
      by_contra h
      have hle := Int.natAbs_le_of_dvd_ne_zero hd h
      have he : |B| ≤ |f 0| := by
        simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hle)
      rw [abs_of_pos hb] at he
      exact (not_lt_of_ge he) (hsmall 0 (by omega))
    have hr : rest = 0 := by
      rw [h0,add_zero] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (ne_of_gt hb)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun j => f (j+1)) (fun j hj => hsmall _ (by omega)) hr i (by omega)

/-- Slide a base-weighted Toeplitz column one place. Only the two boundary coefficients change. -/
theorem window_shift (n j : ℕ) (B : ℤ) (t : ℤ → ℤ) :
    (∑ i ∈ Finset.range n, B^i*t ((i:ℤ)-(j+1:ℕ))) =
    B*(∑ i ∈ Finset.range n, B^i*t ((i:ℤ)-j)) +
      t (-((j+1:ℕ):ℤ)) - B^n*t ((n:ℤ)-(j+1:ℕ)) := by
  let f (i : ℕ) := B^i*t ((i:ℤ)-(j+1:ℕ))
  have hf (i : ℕ) : f (i+1) = B*(B^i*t ((i:ℤ)-j)) := by
    dsimp [f]
    rw [show (i:ℤ)+1-((j:ℤ)+1) = (i:ℤ)-j by ring, pow_succ', mul_assoc]
  have hs := (Finset.sum_range_succ (f := f) n).symm.trans (Finset.sum_range_succ' f n)
  simp only [hf,← Finset.mul_sum] at hs
  dsimp [f] at hs
  simp only [pow_zero,zero_sub,one_mul] at hs
  push_cast
  linarith only [hs]

/-- The second accumulator checks all equations in one weighted sum. The first
accumulator is the current Toeplitz column evaluated in the chosen base. -/
theorem roll_correct (n : ℕ) (B : ℤ) (t : ℤ → ℤ) (y : ℕ → ℤ) :
    let start := ((List.range n).map (fun (i : ℕ) => B^i*t (i:ℤ))).sum
    let step (s : ℤ × ℤ) (j : ℕ) :=
      (B*s.1 + t (-((j+1:ℕ):ℤ)) - B^n*t ((n:ℤ)-(j+1:ℕ)), s.2+s.1*y j)
    ((List.range n).foldl step (start,0)).2 =
      ∑ i ∈ Finset.range n, B^i*(∑ j ∈ Finset.range n,t ((i:ℤ)-j)*y j) := by
  intro start step
  let R (k : ℕ) := ∑ i ∈ Finset.range n, B^i*t ((i:ℤ)-k)
  have inv (k : ℕ) : (List.range k).foldl step (start,0) =
      (R k,∑ j ∈ Finset.range k,R j*y j) := by
    induction k with
    | zero => simp [start,R,list_sum_range]
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]
      change (_,_) = (_, _)
      exact Prod.ext (window_shift n k B t).symm rfl
  rw [inv]
  simp only [R,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem certified_rows (n : ℕ) (B M G : ℤ) (t : ℤ → ℤ) (y g : ℕ → ℤ)
    (hb : 0 < B) (hm : (n:ℤ)*M+G < B)
    (ht : ∀ k, |t k| ≤ 1) (hy : ∀ j < n, |y j| ≤ M) (hg : ∀ i < n, |g i| ≤ G)
    (hcheck :
      let start := ((List.range n).map (fun (i : ℕ) => B^i*t (i:ℤ))).sum
      let step (s : ℤ × ℤ) (j : ℕ) :=
        (B*s.1 + t (-((j+1:ℕ):ℤ)) - B^n*t ((n:ℤ)-(j+1:ℕ)), s.2+s.1*y j)
      ((List.range n).foldl step (start,0)).2 = ((List.range n).map (fun i => B^i*g i)).sum) :
    ∀ i < n, (∑ j ∈ Finset.range n, t ((i:ℤ)-j)*y j) = g i := by
  let row (i : ℕ) := ∑ j ∈ Finset.range n, t ((i:ℤ)-j)*y j
  have he := (roll_correct n B t y).symm.trans (hcheck.trans (list_sum_range n _))
  have zero : ∑ i ∈ Finset.range n, B^i*(row i-g i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  have bound (i : ℕ) (hi : i < n) : |row i-g i| < B := by
    have hr : |row i| ≤ (n:ℤ)*M := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, |t ((i:ℤ)-j)*y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range n, M := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (ht _) (abs_nonneg _)).trans
            (by simpa using hy j (Finset.mem_range.mp hj))
        _ = _ := by simp
    exact (calc
      |row i-g i| ≤ |row i| + |g i| := by simpa [sub_eq_add_neg] using abs_add_le (row i) (-g i)
      _ ≤ (n:ℤ)*M+G := add_le_add hr (hg i hi)).trans_lt hm
  intro i hi
  exact sub_eq_zero.mp (signed_digits_zero n B hb (fun k => row k-g k) bound zero i hi)

theorem decoded_abs (width code i : ℕ) :
    let b := (code >>> (width*i)) % (2^width)
    |(if b%2=0 then (b/2:ℕ) else Int.negSucc (b/2) : ℤ)| ≤ ((2^width:ℕ):ℤ) := by
  intro b
  have hb : b < 2^width := Nat.mod_lt _ (by positivity)
  by_cases h : b%2=0
  · rw [if_pos h,abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · rw [if_neg h]
    change abs (-((b/2+1:ℕ):ℤ)) ≤ _
    rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
    omega

/-- A rolling evaluation checks one packed solution using a linear number of large-integer
operations. The proven bound on every possible residual digit makes the check exact. -/
theorem cert_rolling (n width code : ℕ) (scale : ℤ) :
    let y (i : ℕ) : ℤ :=
      let b := (code >>> (width*i)) % (2^width)
      if b%2=0 then (b/2:ℕ) else Int.negSucc (b/2)
    let t (k : ℤ) : ℤ := if k.natAbs.Prime then 1 else 0
    let edge (i : ℕ) : ℤ := if (i+1).Prime then 1 else 0
    let g (i : ℕ) := scale*(edge i-edge (n-(i+1)))
    let B : ℤ := 18446744073709551616
    let start := ((List.range n).map (fun (i : ℕ) => B^i*t (i:ℤ))).sum
    let step (s : ℤ × ℤ) (j : ℕ) :=
      (B*s.1+t (-((j+1:ℕ):ℤ))-B^n*t ((n:ℤ)-(j+1:ℕ)),s.2+s.1*y j)
    (n:ℤ)*((2^width:ℕ):ℤ)+2*|scale| < B →
    ((List.range n).foldl step (start,0)).2 = ((List.range n).map (fun i => B^i*g i)).sum →
    scale*edge n+((List.range n).map (fun i => edge i*y i)).sum ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  intro y t edge g B start step hb hcheck hmoment
  have ht (k : ℤ) : |t k| ≤ 1 := by dsimp [t]; split <;> norm_num
  have hy (j : ℕ) (_ : j < n) : |y j| ≤ ((2^width:ℕ):ℤ) := decoded_abs width code j
  have hg (i : ℕ) (_ : i < n) : |g i| ≤ 2*|scale| := by
    change |scale*(edge i-edge (n-(i+1)))| ≤ _
    rw [abs_mul,mul_comm (2:ℤ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    dsimp [edge]
    split <;> split <;> norm_num
  have eqs := certified_rows n B _ _ t y g (by decide) hb ht hy hg hcheck
  apply cert_sound n width code scale
  · intro i
    rw [list_sum_range]
    exact eqs i.val i.isLt
  · exact hmoment

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_4 :
    let u (i : Fin 4) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (4+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 4 → ℚ), (A 4 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 4 1 0x0 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_5 :
    let u (i : Fin 5) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (5+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 5 → ℚ), (A 5 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 5 3 0x4213 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_6 :
    let u (i : Fin 6) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (6+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 6 → ℚ), (A 6 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 6 2 0x264 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_7 :
    let u (i : Fin 7) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (7+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 7 → ℚ), (A 7 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 7 3 0x8c0d1 3
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_8 :
    let u (i : Fin 8) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (8+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 8 → ℚ), (A 8 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 8 2 0x8241 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_9 :
    let u (i : Fin 9) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (9+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 9 → ℚ), (A 9 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 9 2 0x2a015 2
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_10 :
    let u (i : Fin 10) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (10+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 10 → ℚ), (A 10 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 10 4 0x8642211357 2
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_11 :
    let u (i : Fin 11) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (11+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 11 → ℚ), (A 11 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 11 3 0x22081058 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_12 :
    let u (i : Fin 12) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (12+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 12 → ℚ), (A 12 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 12 3 0x2c1000422 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_13 :
    let u (i : Fin 13) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (13+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 13 → ℚ), (A 13 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 13 5 0x289c651002622241 3
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_14 :
    let u (i : Fin 14) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (14+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 14 → ℚ), (A 14 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 14 5 0x22ad2e031048f66532 3
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_15 :
    let u (i : Fin 15) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (15+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 15 → ℚ), (A 15 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 15 5 0x11eb6cc6a0249473203 13
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_16 :
    let u (i : Fin 16) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (16+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 16 → ℚ), (A 16 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 16 7 0x8475cb196bc6162a2d84c64e8f41 28
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_17 :
    let u (i : Fin 17) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (17+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 17 → ℚ), (A 17 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 17 6 0x250d630e6843c040364d2d5126 3
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_18 :
    let u (i : Fin 18) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (18+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 18 → ℚ), (A 18 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 18 8 0x3f9932520a18666b57586c65170951319a40 55
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_19 :
    let u (i : Fin 19) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (19+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 19 → ℚ), (A 19 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 19 5 0x11eb520080cc1411c074b203 7
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_20 :
    let u (i : Fin 20) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (20+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 20 → ℚ), (A 20 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 20 6 0x713b4b81240096392600f45f32e51b 17
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_21 :
    let u (i : Fin 21) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (21+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 21 → ℚ), (A 21 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 21 4 0x538490875c0b6870a3746 4
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_22 :
    let u (i : Fin 22) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (22+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 22 → ℚ), (A 22 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 22 7 0xbcd51a88d12c3e2c4c17e1c62056912d29e718 20
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_23 :
    let u (i : Fin 23) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (23+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 23 → ℚ), (A 23 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 23 8 0x488f41ca74a93b3e8d2bf800f72c8e3d3caa73c9429047 20
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_24 :
    let u (i : Fin 24) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (24+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 24 → ℚ), (A 24 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 24 11 0x35a361c80db772289b72f510ed2131cbd97c991a38885ecdb450bba1b8e3c6b9ae 175
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_25 :
    let u (i : Fin 25) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (25+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 25 → ℚ), (A 25 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 25 7 0x38a461d4c18c69f7aa5c4801462b78a8c85cb725e8b7 47
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_26 :
    let u (i : Fin 26) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (26+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 26 → ℚ), (A 26 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 26 13 0x11f90343570ac5b4d182275d25d27aff99148e597f0bf71cac8a9ff493ea4c13b2302da51591ab60668fb 1017
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_27 :
    let u (i : Fin 27) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (27+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 27 → ℚ), (A 27 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 27 11 0xa7e0c0c01965b636392992ca500495657b20006c7659258ffb2a994e463596e1982fe0baa0 381
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_28 :
    let u (i : Fin 28) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (28+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 28 → ℚ), (A 28 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 28 15 0x52ba5dfc2a82a373f824ca60d703e05b967ed952d388970a126224c3b84f7114a964fdaadcc07bf06b49951fc25470153cbc0295e 8279
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_29 :
    let u (i : Fin 29) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (29+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 29 → ℚ), (A 29 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 29 11 0x765d68dd27bf74f2571750fd03ce80430e8ad0002b38e710ae7c0e8fe5d256d3d3f84a08e176075 470
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_30 :
    let u (i : Fin 30) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (30+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 30 → ℚ), (A 30 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 30 17 0x2241caa9f60389972e1caef743273ac6100764c8db1591436108ddbf33e0a4d05267e67be6ee06c20ac89d1b643b258c1f939d9ee890e5832e6301c95541120d 11995
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_31 :
    let u (i : Fin 31) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (31+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 31 → ℚ), (A 31 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 31 15 0x1440c9891c82185c52ecd1e0efa070ca014f3e0a0a7ff23df9120463f0001190111f8f7d7ff42824f3da806070a3be4d1d94bc185a7204988d104 6125
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_32 :
    let u (i : Fin 32) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (32+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 32 → ℚ), (A 32 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 32 18 0x4252511714adc097b657bce0f770911059421a500041941cb975b734855d0782b9810bdf42f80ae5f741dcd2165d6e1072d01068693f16504244383de15ef425ed52b6f445c9094a 87812
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_33 :
    let u (i : Fin 33) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (33+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 33 → ℚ), (A 33 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 33 17 0x9902665d8429933c438e58e0ba37dc5bec3e6e06e317ab03c32d3392b4135cb0793e00001e5035cacad02d33a0f0d17aac1b8a3e6d16faa37e2383038e64cf08429599789901 27474
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_34 :
    let u (i : Fin 34) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (34+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 34 → ℚ), (A 34 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 34 20 0xf34736e366598e66863f33005612c0a17782174f14d9121ca71531e6af897d3404855e9b4b332ef76dca06dc9f32ef89b4b44855d7d33f6af8a1531d21ca814d9221750a1777612bf3300668640598e56e365f3474 78428
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_35 :
    let u (i : Fin 35) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (35+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 35 → ℚ), (A 35 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 35 16 0x25f3ec8e79ea128ec5739ad5cd9b7fbfda53598808d24cdacef52f1f163734f51e0600001e0534f616382f20cef64cd908d15987da547fc0cd9c9ad6c574128d79e9ec8d25f4 98957
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_36 :
    let u (i : Fin 36) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (36+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 36 → ℚ), (A 36 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 36 22 0xa95c292f81247b5c85a5f21dec05351f760cf158826b4de52c6ff811b479846ff61212e52be9118fed402a3a009fa017bfd05eff8027e700a8e463fb64afa48484ba11bfd46d1e51bfe093794c6209b1833c64d47e077b021697c51ed714be046a5709 1498207
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_37 :
    let u (i : Fin 37) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (37+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 37 → ℚ), (A 37 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 37 18 0x10ba680860a1d61e028194519be5058b4496518a7161d4345b155a82c5d11494adf7090ec20b406efc000006f0020b3090f0adf8114982c5e155a4345c161d918a844969058c19be819461e024a1d58085d0ba5 47013
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_38 :
    let u (i : Fin 38) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (38+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 38 → ℚ), (A 38 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 38 22 0xcd5e0e1d2e91fa2d91cceb14bebc6acac3b8698d077a314ae8ee1361312b8c062119c23c17aa0590fe81b9070263cc005bc04a550129530016ec098f406e421643f905ea7c670903018884c4ad3b84d4c52b9341de4ee1a51ab2ac52fb04733b07e8b5874bab35784 852227
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_39 :
    let u (i : Fin 39) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (39+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 39 → ℚ), (A 39 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 39 20 0x268b99818d2434f0e9ed27f05022da25ad22dcc428be62c0982277a0eb53205610a4152a8862223c05283004eb018e000000018df004ec052842223b2a8850a416205620eb54227792c09728be52dcc325ad1022d927f060e9ee243509818e268ba 99022
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_40 :
    let u (i : Fin 40) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (40+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 40 → ℚ), (A 40 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 40 24 0x778a0fc9a7c27848782f22a7483a1810a9821731fb34cb952b86f92894df35c87f1251192ebf00158cbc0070f758a7cd0ddb4801b236002530051d4d051d4e00252f01b2350ddb4758a7ce0070f8158cbb2ebeff12511a35c8802894e02b86fa34cb961731fc10a981483a172f22a8784877c9a7c1778a10 317503
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_41 :
    let u (i : Fin 41) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (41+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 41 → ℚ), (A 41 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 41 20 0xcaacd225b256f623caaf8024b7c4922e109420de0bd271a66e340ef003d6369850f0100817f029f54ea896f0a21beca28049000002804a1bec96f0a14ea8a029f6081800f00f36986003d5340f01a66d0bd28420dd2e10a7c4918024c3cab056f61225b1caace 462613
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_42 :
    let u (i : Fin 42) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (42+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 42 → ℚ), (A 42 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 42 25 0x50057cf6b17725f5910cc66eec2e05e47c9a34a798d0f921314011ec44e6a208f0558f3dd6cc31f027c11830246d98581f6cb7af4a378578909e1b065b83c9e6c424f36220cb708484f0d46f0aee5bd7a60b03ee01236d0f82308618f821e7bae04782b089cd42a008f51f2425a53cc648f9349617030198cde12fac85ed62f02802bd 15485598
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_43 :
    let u (i : Fin 43) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (43+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 43 → ℚ), (A 43 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 43 21 0x5259517989236c871b087323fb5e71965ed9e20fc61fb718b536022c081dac590ae54f1a662eb6307a238c55246d81ac90b23e9e5100bfc00000403003e9e4b242c46d81c3154a07a240bad90f1a6842b961dac608b01cb535e7edc520fc597b675e7198c8fee1b0868db2217989549653 408103
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_44 :
    let u (i : Fin 44) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (44+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 44 → ℚ), (A 44 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 44 25 0xb9d96c94a1a59d12774a18ce52145d7b6e1c8831b8927c0d7930babb140a794066ec00898c40a6e1284203147ece10400f530f16fa91a8f4070dad8e041433f35c716d6020b6b00e7e6b8d7020a20e1b5ac8d479e1e2df62007aa0fd9c1c21018c14dc26044c6180cdd7ca053cc6175753e06bd0637129b70e42428bb050c6733a24ee4a50d2b73b2da 7764253
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_45 :
    let u (i : Fin 45) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (45+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 45 → ℚ), (A 45 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 45 21 0x7534625bfa37aa3838891352812bec696796cbe3b246e0c810ef0658a0a69b0802d35d09ea141aca9c06c31df082fca005287b0343242a885040000022140e324291ec0ca0052420bf4c31e02a7022141b17427c802d429a6b86589e043ba46e0b2f8ed167970afb1d352820e223b7aa3496fe675345 863836
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_46 :
    let u (i : Fin 46) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (46+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 46 → ℚ), (A 46 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 46 25 0x3eb1a710258128eec8235149c9fd9043841e5f6c7817ad7c01405d6273a4e0295a2071b369205d524b38baeb9f2ee6b9950761d859acfab85321bd42d44d812eae492f2452814f8a40a7c4e5e48a29757235a89af990de9d9f570d0ec2ce732a0f4f9773a7175d82ea926366d23cad1036749c0202eb145af803363c0c3083cc0fec8226a2938c77640e04b023f58d37 13913201
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_47 :
    let u (i : Fin 47) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (47+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 47 → ℚ), (A 47 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 47 19 0x1fb585999b2a64282b8a69ebf19292c7b70f40282ea82bd54590769f64b7424c91511ada084667274d9092076014d01e3dd1160a55851d000016147960a48f7434d0201d80990919c9d40846846b64c914add0a69f63164202bd4a0ba90f404b1ee319289a7b082b8ca9905999afed62 149579
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_48 :
    let u (i : Fin 48) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (48+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 48 → ℚ), (A 48 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 48 26 0xb2762177ae2f70ff8469ac525b99449b64b9b8ea88986032ce984e7dd889a22cc9c065f5a2fd2119164dc1a6d9d8696151ad8e2223bdca99487da67701692b59cf4c364bc37fcdc8528ed68de303a378c1214a3b60dff36d30d9304ad67419dc0596521f648ef7296b638861a5853069b67864593868bf48a70197e2688b2d39f7610cb3a5ea2261792e6e3665126e6b149703fe119deb8be2c9d886 9438756
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_49 :
    let u (i : Fin 49) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (49+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 49 → ℚ), (A 49 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 49 22 0x64a56db435c57c6905d1820434316978eafc7e138c785573e3c9fd87bac184762409f562d485ce7e58564cd09e96612a7319197602ce892d50306910c051039ddad4000009ddad8051040691112d50402ce859197512a72c9e965564ccce7e572d486009f558476287bac23c9fd45573d138c76afc7d1697920434405d17c57c6adb436064a55 176729
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_50 :
    let u (i : Fin 50) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (50+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 50 → ℚ), (A 50 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 50 28 0x758c64f57319706f838a65f238f722abdf0722538262f3aef3cfff2b4072a142f2bb9132a67ef5cb558e09579d21c2d619370eb7a47404af1c9e8eb2130a1419cd2eb4ac89153bb488e27d574842f4c9b1bcc2c883df01683df0151bcc2c742f4c9c27d57473bb488d4ac891619cd2ec2130a131c9e8ec47404b0370eb791c2d61a09579d15cb558d32a67f02f2bb924072a133cfff2c62f3af0722538122abdef5f238f86f838a5573196f758c650 29491865
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_51 :
    let u (i : Fin 51) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (51+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 51 → ℚ), (A 51 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 51 23 0xdd465c608bc95418a04b35f1bc0dda91a9048aed2bdc0a645b996523a3c8cdf29cb10286664ab0988da93751712c8feffd7e5d71d2a642bf1be4104157967f29885f66893e91efd000000247bf3668940a621817967e9041062bf1c074a98d7e5d6a3fc0051712a36a4e0ab0990a199a29cb0ef23381652399916e52bdc0c122bb9a91a8c6f03804b360550624608bd375198 2350171
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_52 :
    let u (i : Fin 52) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (52+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 52 → ℚ), (A 52 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 52 23 0x1ea2a4efbca45063812e2d680a42e3864b55ff7018efc3021cb0f20ba875493a2c797171a146936bcf25ee984642043b3c24d3ba0e4610562ec446ca26e9db02e7ab5008a717789688fea111fd38bbc4ca01150173d54dd3b5a236520ac5d707230449a76821d9d308c82792f78d26d80b8d09458f303aa4a1e4174810e5731df88affb7c70c9740521825c5aa2831bddf7950f5151 1982127
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_53 :
    let u (i : Fin 53) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (53+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 53 → ℚ), (A 53 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 53 22 0x2a6529899ee028fd22f12a43e633a608f22a509167e28ce0622a0f55a8d879656811ee9315df6887372247241a1ee96d646193d313116fcc4c542ba9b9de7bd5343f19ad785e2b4c000005e2b519ad775343edde7be2ba9b4c4c5331170193d326d645da1eea24723c8737115df651ee9496567da8d882a0f58ce061167e262a50aa608ec3e6342f12a828fd1899edea652a 244062
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_54 :
    let u (i : Fin 54) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (54+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 54 → ℚ), (A 54 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 54 28 0x15164810e7bfda4ae254e51f1e037448e6520c89c018a1cd362743ef6718320442b8aa45b8c57403127001f4ac28994095144a4e10bedc4c4d4f27137c296ca81ce800b8837d467d33c5b75c4e4f211b5863cb5721cc09e67092af628fa4d628fa4e67092b021cc09d863cb584f211b65b75c4d467d33b0b8837ea81ce7f37c296b4d4f2720bedc4b144a4e2899409601f4ac1403126f45b8c58442b8a9671831f62743f018a1cd420c89bf7448e6651f1e044ae254d0e7bfd91516482 90065871
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_55 :
    let u (i : Fin 55) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (55+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 55 → ℚ), (A 55 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 55 22 0xb81fce07c4218a5711d414c7bf91abb376b4f3742e106e7e71c8ee8dee828bcd6292345130831deaef32479559b3d8051e84d283e162098f1761a5908cee4f27100aa5ef1b1d2e42e1fa0000002e1f9b1d2eaa5ef2271004cee501a59058f175e162044d2848051e559b3e324799deaf013082e923468bcd5cdee811c8ee46e7e8742e0f6b4f41abb38c7bfa11d41a18a58e07c3cb81fb 804331
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_56 :
    let u (i : Fin 56) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (56+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 56 → ℚ), (A 56 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 56 30 0x6cfbbaaa36bd422e981559ee1d98502a4ee6c1ee6f969f7a8d5cc4f228b60e5a300b9459c712a1e0da4b437502bc0f65d5a42529034b07d96b57a7555e8d06cef3eff226d7e5f0b3a6ae8c4ae4fb8a8d63c43884f314721389e0fc29e9f6f6117d3310973cce628d63398a354cc425d0dbd845f83f0a7a81c84e274e213cc62a358f0f12b93ed2ce9ab9c9b5f97b3bcfbfc557a341c5ad5e9d80d2c1f5569094a8af03d9892d0dd3c4a878352e51672183968bf313c8a327dea35807b9be540a93b9c7b876618ba60555a8daf5041b3eee9 121230532
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_57 :
    let u (i : Fin 57) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (57+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 57 → ℚ), (A 57 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 57 24 0x75ea7d38f816d950e1a9e52a42f4495945ec477d67d4d876a1c42d56447c46300d2081ea9f5c83b49d4e60d3c588f00c328a457f8fd68f23bd61a420c6a9990def6a3814eb42c84638e9616bbf2a5ebda6134c2b000000134c2c5ebda56bbf2938e96242c8453814ec0def69c6a99a61a41f8f23be7f8fd5328a4688f00b60d3c6b49d4d9f5c842081e946300e56447ba1c42ed4d875477d685945eb42f44aa9e529d950e238f81575ea7e 1462643
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_58 :
    let u (i : Fin 58) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (58+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 58 → ℚ), (A 58 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 58 31 0x1204f4a3f809a0bf1b33d5480d181c7d4df2183aba1811e70725c088cb16ff42cd5c542c5c9d6282fddd3aaaf4c84d3d168e53072da5906ee80bf7fe12a4838125de9102bf1fc01cdf403fbcdc07ecaf7da945d653802568bbb8eaaafc6a0b94c24e2003183f373d2ede2bf15a2f2531a45e4a6336f15f8aa7e6e7a62710018bd4172983c75557e404ad1778a2eb29bfd95efb61fde6e058039be7c8815f9007024bbebff095220ddd01818396d2d27a2d1c9557a642905fbba7962e4eb0859ab8a74658b7fce0e4b80d5d0c08ea9be4308068c0e403667aa8fc04d0602409e948 828799941
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_59 :
    let u (i : Fin 59) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (59+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 59 → ℚ), (A 59 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 59 24 0x25a51659dc4b87e1c78030c888a4bb26380a31faaa3b937690bc21891c0643aef3449b3514b63d4dd8f89543f58fc9de0d5afc03c2ce08ab949cba7ac08f770421560b5c2644f877339f59bed9600ca4931bd8ad8628c20000008628c11bd8ae0ca494bed95f339f5a44f8780b5c25042155c08f789cba7908ab9303c2cd0d5afb8fc9dd9543f64dd8f714b63e449b3643aef4891c0590bc223b937531faa926380988a4bc8030c787e1c859dc4c25a515 3192181
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_60 :
    let u (i : Fin 60) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (60+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 60 → ℚ), (A 60 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 60 32 0xb0d2527939ffc6584f058220523eae0302e78d7f106861c70f2ef84d1c97e96312ba37912bb4a1473c0bc4010e37ae1e086f2454406e8ce94b4790da049318a072963f71475b65de6d0e3d3060d1562f026e9abdbbdad1b63fa67e97794c9de1d4daca126105d9b3117cb1083e8efac820781dc52805e1032805e10420781dc63e8efac7117cb1076105d9b4d4daca11794c9de23fa67e98bbdad1b5026e9abe60d156306d0e3d2f475b65dd72963f720493189f4b4790d9406e8cea086f24530e37ae1d3c0bc4022bb4a14812ba37921c97e9640f2ef84e106861c802e78d80523eae044f05821f39ffc657b0d2527a 1800227752
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_61 :
    let u (i : Fin 61) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (61+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 61 → ℚ), (A 61 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 61 27 0x1181f9083dc98b35fc218144cad3271e6d0c68ca249ae794cb73999baa66f3ae327af373004b6a6758e8281e3bb66d20dcd65181ce51407c0d92ff3c9788b8b383326cd3b07879d63a3010e2c3eb290aa4b41063c817c704c5770d5601a87114638a57796e600000015de5ba11463895806a1ac5770da05f1c0b41063bca42a950e2c3e758e8bfbb0787a0cc9b3388b8b34bfcf26407c0da60739420dcd64ceed9b50e8281d2da99d8f373008eb8c9f1baa67032dce6849ae79831a3293271e6e05132b335fc2160f72631181f8f 61304244
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_62 :
    let u (i : Fin 62) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (62+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 62 → ℚ), (A 62 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 62 32 0xeedf1a91d34782d0464da11550dfee3f5c622e4e097c856f0eef5fd008ef2b6617aa254a0a5189e4220cd8d2382597f013d25bdf0e2c70294af49eb452be7de7098742b97bace41a4894ff6370fa0ee56da010e40e37079ac3e14f87484e668a8d42c8b0f0c285c77da924c2173f62c74081a4a722b87188283809262838092522b871874081a4a8173f62c87da924c1f0c285c88d42c8af484e6689c3e14f880e3707996da010e370fa0ee64894ff647bace419098742ba52be7de84af49eb30e2c702a13d25be0382597ef220cd8d10a5189e317aa254908ef2b650eef5fcf097c85705c622e4d50dfee40464da116d34782cfeedf1a92 227539427
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_63 :
    let u (i : Fin 63) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (63+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 63 → ℚ), (A 63 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 63 29 0x1a9765ec0cc4704b10c18c40a5f2795432fe0000e66019c02dd115b7178c76bc6c7c85dda15c5c171a9da6f819db20c6e260a63f95f4005bf00f91aabf7c58cced43f717c641b65a189b4192123381781eac2e1222305dc04437c0974f8062f42ebb39c169e14ed63b40f31db210a6ff600000000429bfd40f31db453b58ee39c169d8bd0baf0974f8090110def222305e07ab0b89233817626d064741b65a20fdc5f1458cced246aafe005bf0100fe57cfc6e260a80676c841a9da70057170607c85ddc31daf1c115b71806700b78000e65e550cbf740a5f282c43062c0cc47026a5d97c 77145317
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_64 :
    let u (i : Fin 64) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (64+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 64 → ℚ), (A 64 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 64 33 0x23703b4031983d53e9721d73c446ec17a2a1fb1cba63f01d48573e303a6139dbbd44d87cccad36b952d113a1af276639ac12d0a55a999fcc0bdc17ed5cdc604c0bbc49683f5b8b217be0d85b7a37c7a10bf4954268556cfac3dfc17dca1e90be8abe55a045b5694f904d4f1d8ab822e8214a30618784d8b27cf748fc27aaede8211a43c8108d21e384f55dbcd3e7ba48030f09b15410a5182bb15704627c826a77408b6ad15f455f2b2fb943d1e7d61efdea84d0aae3d085fa530b6f46f4590bdf0892d07eb8302605dd82fdab9b4cfe605f05a14ab543b31cd612227435e969b5ca9889b0f99a309ceddf0ae7c607931f80ea2543f6398223760bcd2e43ae758cc1eaa046e0767f 2028262933
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_65 :
    let u (i : Fin 65) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (65+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 65 → ℚ), (A 65 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 65 25 0xa4733141a8fc01fe70985bb9eb135f236997283719d023ccd01271080e6e890b8c7b80411162f729a07c659902dc7894e9ca098c2424e3b20aa33849d7a7e917b0011667ea25cd3c551d7c6f0ce489ce209ccd4f0682b0c897d0b330b9501c50fc20c9ae00000008326c01c5100cc2e52897d0c1a0ac29ccd4ee2738846f0ce315475ea25cd404599fc917aff275ea00aa3388938ec6098c23253a73102dc741f19682f72990104460b8c7b439ba2212710708f33383719ccda65ccb135f1616ee801fe70506a3eea47332 1000781
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_66 :
    let u (i : Fin 66) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (66+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 66 → ℚ), (A 66 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 66 33 0x19150110623b8c6a189d0f24147dd7fca42722787c9675598c53a73d3a902358ac01d5202a8051061ae1bb33b54015be16a42c787b4406e571161b487b11056b85aacf72b0622817204b81eddb4e1350966934c4195018cd90f0ce7c39e3929d649d526a6f78a3cd91bc7116627a332d35c36e693cb4ce6247e5d2dd4eefcfc90fe42bd3c2850604e142830281fc857a82777e7e448fcba5bc9e5a6732a6b86dccb313d1999b2378e25537bc51d3ac93aa53e1cf1c999b21e19a620ca80b6a12cd270f6eda70502e4096e7b9583120ad70b560da43d8840dcae22a163c3da102b7c2d50dd99da9c0a20c35a0ea901532046b157a9d39e9d92ceab31613913c3d8fbaff9544e87920447718d44c8a80884 966359361
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_67 :
    let u (i : Fin 67) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (67+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 67 → ℚ), (A 67 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 67 25 0x40dbca4ec4944006daf183f31a899bb2359c4b4fb07e75733095554b03367c20e1a6e1fae50896ae40d3a1a6a50c404e72bc842df342a961a6749be42a5e38db85c889fa6c261a4c694397c22246128540697a0844adbfda4a57d04dbeb0b8e8cf6274c718aacdc00000062ab386274c6ae3a3404dbeae9295f34adbfe25e820d285409088917694398098692c89fa6a36e17142a5e419d26f42a961c10b7ce4e72bd29430fcd3a1a825ab8f1fae5103869b43367c455552b75733153ec1f6359c4ca266eb183f32001b6c0ec4943036f2a 6930407
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_68 :
    let u (i : Fin 68) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (68+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 68 → ℚ), (A 68 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 68 32 0x36618a0113fbc084330f40ca6c3f612185cd54ba2e90066520a04c8b5957e956474572570eef2024058bed6d22dd989706ba705d1e13ec81116486ea0f7fc329327d73931c9a5ef20fef55b71e93f6892cb93236087717b420fe25651994e4863931245a4a98d77d499a518244d0981670507fa97281c97218900b3130b178f935e095781a1468371a14683835e0957730b178fa18900b327281c97170507faa44d09815499a51814a98d77e393124591994e48520fe2566087717b32cb932351e93f68a0fef55b81c9a5ef1327d73940f7fc32a116486e91e13ec8206ba705e22dd9898058bed6e0eef2023474572585957e95520a04c8c2e90066685cd54b96c3f6122330f40c913fbc08336618a02 589897060
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_69 :
    let u (i : Fin 69) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (69+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 69 → ℚ), (A 69 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 69 26 0x1c25d34918f055784e8a1ce932c2ca0ed7c17832ce6059c278369ac60df0ded5401fff9b0d4e514d0d45500287e0eac70d5292101bad1dd13404d410b0d31bbc940eb472935d4f50573b640f1fa18fa4a477a15bb927144392742997f7a33499731901716c80347058feb1822d826c00000022d82718feb17803470901716b49973157f7a3492742952714447a15bb4fa4a480f1fa14573b6335d4f4ceb472a1bbc93c10b0d413404d9bad1de52920fceac70e00287dcd0d4560d4e5181fff9c0ded53dac60e0c278366ce605a7c1782c2ca0ee1ce9331784e89918f059c25d33 4625502
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_70 :
    let u (i : Fin 70) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (70+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 70 → ℚ), (A 70 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 70 34 0x1674ef0c0fb5bdc3a55c2ff08c65276135964497c49ed08eed51aed9e1591f671750468328a04847fb13014566b38c2d16c5750370f0e0c9dfc687904f55f7441bd735e9008e2f9a49e39997b4938dcd34cc9d546416f8baa494d403cb13bb2ddc6178e9759e5b99cfb14a66fd95db260311f8e59663b946c8051e6bbb55a6640c8853244f6d5951398aec6887907ffdb0b61343f02d84d0fb1e41fff70e62bb1a113db56549032214caaeed569951b20147a396598eeac980c47d299bf65796e673ec65e3a5d674eecb771753500f2c85be2ea9133275518d24e3734e278e665f00238be6a06f5cd7a813d57dd2277f1a1e80dc3c3840b45b15d85159ace4211fec4bd1a0ca28247d9c5d3c6bb678557b423bb5a59125f111949d84d9570bfc243ed6f70e459d3bc2f 1166875138
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_71 :
    let u (i : Fin 71) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (71+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 71 → ℚ), (A 71 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 71 28 0x1a7ea4c020343f504b4b2a3d7fcd83288641fbd7d6ab8346bd414b36855294d28d297c01bd7481694df703e20bd02142b527a62cf1dff6063fcc46728e5a4256fe2ed10be01f2ebe85c0cfc0453a3cf6779d2b28081fc854b3353f25331629ea0e6cd74e83d9ef152c2f1044277cca837a327f22ce310b074f8bc0000000074f8bb2ce310c7a327f177cca842f104419ef152bd74e83e9ea0e6b25331614b33540081fc8679d2b273a3cf680cfc0462ebe85b10be02056fe2ee28e5a413fcc4681dff60527a62d002142b603e20be1694df801bd74728d297b855294ed414b35ab8346c1fbd7d58328863a3d7fce504b4b102034401a7ea4b 16216516
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_72 :
    let u (i : Fin 72) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (72+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 72 → ℚ), (A 72 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 72 35 0x565d5f8b82d40640dc0a000ef4ca24a9ff4065a419233a4112d856a67a7db154f66ff245ba73d3e3461477f41b092e5c0e620f14c4cd60fd52149165c6cc04873610ab5bb47d9c110d3cb144c84ab455720fee257d5ec51d3d4e30e63e2b8d45b379a04cd22bb70fc71aaadbb6b86585c0995edd249f559beb5bd5e80b1f559171b0da9441f881a9a120f0faa99a1e1e44171d621807b90b7a159516b3b2b2a2d67803dc85bcc82e3ac42d4cd0f0f134241e1f2a20fc40db22e361b4af4058fa9ab37d6b7caf6e924f70cb0b8128d556ddb64576e1f919bcd026647c571a8ae9ea718744afabd8a42ab907f6e289909574e08869e6156b768fc602439b042922cb8e266b07eaa1cc41e2960d84972dc68c28eff22dd39ea02a9ecdfe2b533d3ed6748225b1032d20c92944953fe60500077a85a80c81c2b2eafc5b 12913880648
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_73 :
    let u (i : Fin 73) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (73+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 73 → ℚ), (A 73 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 73 33 0x97738bd00a0fd292038e913ac3ea5bd5cd32f7cbe6422c1a990562f945a6e9e188af4facdd13be759f0aa92ba1c29e231400d3c48cb19d262d0864d5eeb85c93171085838bf14448750f99e9a10a43ec2f41ca70fdc634a076c5ba783f7ae901cbe1c89723486b37c7b87d3a500d360a01a087aa676028bacc9ee2d0aeee326c6a72f00ae4447f8411b7b0d10dcd4a7c03e8bee66000000000fa2fb9a0dcd4a7bc46dec342e4447f831a9cbc030aeee3272b327b8b2a676028c2806821f3a500d35cdf1ee1f29723486c4072f871a783f7ae5281db170a70fdc640fb0bd0699e9a10a91121d44085838bf21724c5c3864d5eeb467498b440d3c48cc0a788c4f8aa92ba204ef9d67aaf4facde69ba786190562f949908b06a8d32f7cbd0fa96f56838e913b0283f4a4697738bcf 1010612528
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_74 :
    let u (i : Fin 74) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (74+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 74 → ℚ), (A 74 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 74 37 0x185a740d9e1eb318a74389cf99ee0ceee306508f03ae5ba35df5d3c81b91972320c269e5064c92c32a721257dd19735a13ba1514587ec8a4d764324e2b604059ce08fcf14d58a0a483fb4e45376c7227d914960104607032427f6833d40a053d7f0b0d4a5e70383086ad1b67fe75945f6cf4b8c4167b8c63a10804715f84c31589fd44ee4fc840d0516a0e4fe69bef99ef9105f7179eed028c72618ff11246315ae20c27e33310e52fac5d07297d62e7184fc666192318ad70ce4c31fe24bcf7681453df220beda7f34df7d01a0a2d41aa27727e4109862b1400840238b002cf718c72fb67a5c616cffceb291c1843569161a94bcde05029ebf784fed067b082303818c4fb2292be7229bb63a1414907f7047e78a6b16c080b39a6bb21927228b0fd9151ad09dd0a424afba33064961953a184d3ca0d0dc8cb918c6bbeba78e4781d72de19ddc60c99c4e7ccf6c3d66314e6c2d3a06d0 38566098446
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_75 :
    let u (i : Fin 75) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (75+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 75 → ℚ), (A 75 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 75 34 0x2f52f2a271f47e244f3fc67964f6765638443bf72d3ddcffe1d944011dc13a31c541e9796a4f0a01b900c7b2ea4f416be5cb9170c6399925830c1016206c3bc21201d2954ab7dadf0026bdcd51018af5650db71035ff87f48b7e11187790d33994ec00361e1445de3fa9a44c8cdc084ee66fd534a7fcad590ec2aa7afe7a0ba6d9f7e3d055d29196751aad3e17d89d48c708a39dd29b7279514bc5508c0000000014bc5508b29b72794c708a39de17d89d492751aad3d055d2919a6d9f7e3e7afe7a0b5590ec2a9534a7fcb084ee66fea44c8cdbc45de3faac00361e190d33994d7e1118775ff87f48c50db710391018af550026bdcd94ab7dae021201d2996206c3bb25830c0fd70c6399a16be5cb8c7b2ea4f30a01b9011e9796a5013a31c53d944011db3ddcffe20443bf72e4f6765634f3fc679571f47e2482f52f2a1 4429303813
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_76 :
    let u (i : Fin 76) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (76+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 76 → ℚ), (A 76 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 76 37 0x1dfa51509879d4d81413bb5a80f6a1f35f95422ffc328c142b231fd41fbeba9d8c2db38a1c51d21f76da834c95f5c8c852828016b7bb6bb17549969e8530a4a3984ec96a6909273d1a9a65dfeb9e28846fe5ef4c3d546d4047596f0cf3806f243882a84ed6658705c3fc8804b85a7f587ac365d817c45090609c2b7f24d6c77521d0fd9a306d3e6afe4750b202ea23691b45c16356b4408580baa288b48471e1575c41d462ca56a1bd73dc083291df5041948efa6d437ae7b720ea3165308e3c2aeb45d51445a2ad68810af48da2e0b216405d4471f357f23a61fb3460d96b63ba90f413856fe440be228484b0f586cbc4025c2d4030e0b87f8c154276b34700de487223acb7868187aa8da7c4237f2f7ccbbfd73c64939e8d4c89d92d4d1c2985251ca2ea932d3e0b5bddb5e1190a504fd41a64afb0a3a43eedc616d9c50d83f7d753aca15918fec45ff8651750f9afca9a776b501f03cea6c09e3bf4a2a14 39271409311
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_77 :
    let u (i : Fin 77) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (77+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 77 → ℚ), (A 77 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 77 33 0x1668266280de06b78b78971f3455581aed45176c3a0ba27eb39cda77276728c7008314bf850e6e12e6d9c7ae96ec9743a500446cf2d12bf8652497b2d364a27cb341458ada271a67b0bed933f4d0c093828a7d0c406c6370962c37ca81b0db0f34f6c05e2114cc1722f56b9e542fbb80447a336d0d5fa657c2105e6242d47b83aeef3632a1da08c56b39bd58a14c0d5e306ae1727ac7f7c352ab689178000000002ada245dec7f7c3511ab85c9f14c0d5e2ece6f56261da08c55bbbcd8cb42d47b837084179870d5fa658111e8cdae542fbb7dc8bd5ae9e2114cc23cd3db00ca81b0dadc258b0e10c406c6424e0a29e933f4d0be99ec2fb858ada27289f2cd0497b2d3644afe19494446cf2d225d0e93f9c7ae96f39b84b9b8314bf84f9ca31c019cda772782e89fad145176c39155606bab78971f383781ade566826627 2919379361
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_78 :
    let u (i : Fin 78) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (78+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 78 → ℚ), (A 78 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 78 35 0x17062f69534813e7aa4aacc793e05b73c200b39fc93c1c505fff60ac5ddc9a5d1cda6e884d83c0a1c02746fb636cab96e401d3fa4c2411ec010d08ef70f04bd48f76a860501100af8dd2e16e6ee305384710c7e10fdc86e870f99980aea98c29f1651ed9005fc43ca08d646879fc0bad03492fe4d230040e3d1dd818ff16570a7c9d6785c47d9e5c00672773cb1363a639765fe22e648aa014806f1a7aa4eb72e6582559e77064f0080a709e01014dd2acf3b829d6e5ccaf0378d3d54c9154028cbb2ff1169626c74c8003393ba0b88fb3cb453e4eb3b831fe2cad2071e8eea5fc9a45fe05d681a51ac8d0f402fe21e5022ca3db1fd754c61500e1f33302087ee4372708e21900b7377183015f1ba5b543028086097a91ef068477b8804823d801200e9fd28c6d9572e0e013a37e109b078132e8e6d372158bbb938e282fffa9673f927702db9e0fe95598f281a409f3d4ae0c5ed29 6084259723
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_79 :
    let u (i : Fin 79) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (79+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 79 → ℚ), (A 79 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 79 32 0x59424c86669ca0082f102d3202e01a292988c302001754f94018d1e856b13e5615e5395b2e1b2f2f0d69c32373ab65a33850fce7053abfb20402418d3c1b2b1600d77f5e1283195d0265db7456adbee733a32ba52d835e5300c115cf1baf3a1334bbee112708f3cd0c4a56a337cff92721c59d32866ba9f009b8aa3b0a4974c257e4ec1e0829ccc52a4d342455ceb5ac56fa557e55bc32ee382a96a800000000382a96a755bc32ed56fa557d55ceb5ab2a4d34230829ccc657e4ec1d0a4974c109b8aa3c866ba9ef21c59d3137cff9280c4a56a42708f3ce34bbee121baf3a1400c115d02d835e5433a32ba656adbee80265db731283195e00d77f5d3c1b2b150402418e053abfb13850fce873ab65a40d69c3242e1b2f3015e5395c56b13e554018d1e7001754fa2988c30102e01a2a2f102d31669ca00759424c85 917553244
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_80 :
    let u (i : Fin 80) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (80+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 80 → ℚ), (A 80 *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 80 34 0x43db755a0e228626e15ebf69af2f9e80f42aa497530965607e720b6034bf47de58520babf91ce5c882537251bb57b0923122289734054cd4749995f356cc74a93e47080a5b665b5bc6e35e3f54709ead281aa92e76bdd6dd25d04ef34f77ff13ed393ff474e1c3dd9d95c205b5e4fc18e04702d1f4e6355c2552847175a5d6e72261f7fadc01d36f7b26590e2ef8381a0327b1218c9ff4a9e1deeec67398affbd4e1cb1c1e715c36bff7570daffe072c7079b62bfef5377bbb19cd27fd2a788c9ec4864bbe0e067dec996437b70074dc1c8987dfdc5d6975b570954a12b47d398db063811bf0816d79430f7676584ffd1d389ffc4fb4d413bcd3e2f75b749806aa4b9d51c27ab491b8d78fd96d996d704f91c2024d5b31d2951d2665825cd01534248c4889c946ed5eb9722094e02eafe474d1f79614482d80d30259581fa0aa925d4bcbe7a03cc57afda6c388a189b50f6dd567 4588598142
  all_goals decide +kernel

theorem initial_cert {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 80) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i-u i.rev)) ∧ d*a + u ⬝ᵥ v ≠ 0 := by
  interval_cases n
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7
  · exact cert_8
  · exact cert_9
  · exact cert_10
  · exact cert_11
  · exact cert_12
  · exact cert_13
  · exact cert_14
  · exact cert_15
  · exact cert_16
  · exact cert_17
  · exact cert_18
  · exact cert_19
  · exact cert_20
  · exact cert_21
  · exact cert_22
  · exact cert_23
  · exact cert_24
  · exact cert_25
  · exact cert_26
  · exact cert_27
  · exact cert_28
  · exact cert_29
  · exact cert_30
  · exact cert_31
  · exact cert_32
  · exact cert_33
  · exact cert_34
  · exact cert_35
  · exact cert_36
  · exact cert_37
  · exact cert_38
  · exact cert_39
  · exact cert_40
  · exact cert_41
  · exact cert_42
  · exact cert_43
  · exact cert_44
  · exact cert_45
  · exact cert_46
  · exact cert_47
  · exact cert_48
  · exact cert_49
  · exact cert_50
  · exact cert_51
  · exact cert_52
  · exact cert_53
  · exact cert_54
  · exact cert_55
  · exact cert_56
  · exact cert_57
  · exact cert_58
  · exact cert_59
  · exact cert_60
  · exact cert_61
  · exact cert_62
  · exact cert_63
  · exact cert_64
  · exact cert_65
  · exact cert_66
  · exact cert_67
  · exact cert_68
  · exact cert_69
  · exact cert_70
  · exact cert_71
  · exact cert_72
  · exact cert_73
  · exact cert_74
  · exact cert_75
  · exact cert_76
  · exact cert_77
  · exact cert_78
  · exact cert_79
  · exact cert_80

/-- At prime endpoint distance the forbidden antisymmetric moment is minus one. -/
def H1 : Prop := ∀ n : ℕ, 81 ≤ n → (n+1).Prime →
    (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    ∀ x : {i : Fin n // i < i.rev} → ℚ,
      (∀ i : {i : Fin n // i < i.rev}, (∑ j : {j : Fin n // j < j.rev},
        (A n i.val j.val - A n i.val j.val.rev) * x j) = u i.val - u i.val.rev) →
      (∑ j : {j : Fin n // j < j.rev}, (u j.val-u j.val.rev) * x j) ≠ -1

/-- At composite endpoint distance the forbidden antisymmetric moment is zero. -/
def H2 : Prop := ∀ n : ℕ, 81 ≤ n → ¬ (n+1).Prime →
    (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    ∀ x : {i : Fin n // i < i.rev} → ℚ,
      (∀ i : {i : Fin n // i < i.rev}, (∑ j : {j : Fin n // j < j.rev},
        (A n i.val j.val - A n i.val j.val.rev) * x j) = u i.val - u i.val.rev) →
      (∑ j : {j : Fin n // j < j.rev}, (u j.val-u j.val.rev) * x j) ≠ 0

theorem small_moment {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 80) (hn : (A n).det ≠ 0) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    a + u ⬝ᵥ ((A n)⁻¹ *ᵥ (fun i => u i-u i.rev)) ≠ 0 := by
  intro u a
  let z (i : Fin n) := u i-u i.rev
  let x := (A n)⁻¹ *ᵥ z
  obtain ⟨d,y,hy,hs⟩ := initial_cert lo hi
  change A n *ᵥ y = d • z at hy
  change d*a + u ⬝ᵥ y ≠ 0 at hs
  have hyx : y = d • x := by
    have he := congrArg (fun b => (A n)⁻¹ *ᵥ b) hy
    change (A n)⁻¹ *ᵥ (A n *ᵥ y) = (A n)⁻¹ *ᵥ (d • z) at he
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec, Matrix.mulVec_smul] at he
    exact he
  intro he
  change a + u ⬝ᵥ x = 0 at he
  apply hs
  rw [hyx,dotProduct_smul,smul_eq_mul,← mul_add,he,mul_zero]

theorem main : H1 → H2 → OMA.R_mo_514613_R2.H1 := by
  intro primeCase compositeCase n lo hn hn1
  let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
  let a : ℚ := if (n+1).Prime then 1 else 0
  let x := (A n)⁻¹ *ᵥ (fun i => u i-u i.rev)
  let M := (A (n+2)).submatrix (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
    (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))
  have hm : M.det - (A (n+1)).det = (A n).det*(a+u ⬝ᵥ x) := moment_identity hn
  intro hbad
  change M.det = (A (n+1)).det at hbad
  have hzero := (mul_eq_zero.mp (hm.symm.trans (sub_eq_zero.mpr hbad))).resolve_left hn
  by_cases small : n ≤ 80
  · exact small_moment lo small hn hzero
  obtain ⟨hx,hfold⟩ := half_system hn u
  change u ⬝ᵥ x = _ at hfold
  rw [hfold] at hzero
  by_cases hp : (n+1).Prime
  · have h := primeCase n (by omega) hp hn hn1 (fun j => x j.val) hx
    apply h
    rw [show a=1 by simp [a,hp]] at hzero
    linarith
  · have h := compositeCase n (by omega) hp hn hn1 (fun j => x j.val) hx
    rw [show a=0 by simp [a,hp], zero_add] at hzero
    exact h hzero

end OMA.R_mo_514613_R2_H1_R1
