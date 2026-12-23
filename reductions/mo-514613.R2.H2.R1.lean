import OMAReductions.R_mo_514613_R2

/-!
Sun's prime-difference matrices, MathOverflow 514613 and OEIS A228638.
This reduces the negative-border obstruction of @nickpon's conditional condensation formula.
Using reversal as in @Abomination81's decomposition, the identity expresses the obstruction
as a single quadratic moment on the symmetric space of dimension ceiling(n/2).
The initial 77 orders have exact integral certificates. The rolling Toeplitz evaluation checks
every component of each scaled solution using signed base digits with a proven residual bound.
The remaining hypotheses are the two forbidden moments for prime and composite endpoint distance.
Credit: @i-qedaudit.
-/

namespace OMA.R_mo_514613_R2_H2_R1
open Matrix OMA.S_mo_514613

/-- Fold by reversal, counting the fixed middle index only once. -/
theorem fold_with_center {n : ℕ} (f : Fin n → ℚ) :
    ∑ i, f i = ∑ j : {i : Fin n // i ≤ i.rev},
      (if j.val = j.val.rev then f j.val else f j.val + f j.val.rev) := by
  classical
  let left (i : Fin n) := if i ≤ i.rev then f i else 0
  let right (i : Fin n) := if i < i.rev then f i.rev else 0
  have spl (i : Fin n) : f i = left i + right i.rev := by
    by_cases h : i ≤ i.rev
    · simp [left,right,h,not_lt_of_ge h]
    · simp [left,right,h,lt_of_not_ge h]
  have revsum : (∑ i : Fin n, right i.rev) = ∑ i, right i := Equiv.sum_comp Fin.revPerm right
  calc
    _ = ∑ i : Fin n, (left i + right i.rev) := Finset.sum_congr rfl fun i _ => spl i
    _ = (∑ i, left i) + ∑ i, right i := by rw [Finset.sum_add_distrib, revsum]
    _ = ∑ i : Fin n, if i ≤ i.rev then
        (if i = i.rev then f i else f i + f i.rev) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases lt_trichotomy i i.rev with h | h | h
      · simp [left,right,h,h.le,ne_of_lt h]
      · have hl : i ≤ i.rev := h.le
        have ht : ¬ i < i.rev := not_lt_of_ge h.ge
        simp only [left,right,if_pos hl,if_neg ht,if_pos h,add_zero]
      · simp [left,right,not_le_of_gt h,not_lt_of_ge h.le]
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _

theorem sym_dot {n : ℕ} (u x : Fin n → ℚ) (hx : ∀ i, x i.rev = x i) :
    ∑ i, u i*x i = ∑ j : {i : Fin n // i ≤ i.rev},
      (if j.val = j.val.rev then u j.val else u j.val + u j.val.rev)*x j.val := by
  rw [fold_with_center (fun i => u i*x i)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val = j.val.rev
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,hx,add_mul]

theorem sym_card (n : ℕ) : Fintype.card {i : Fin n // i ≤ i.rev} = (n+1)/2 := by
  let e : {i : Fin n // i ≤ i.rev} ≃ Fin ((n+1)/2) := {
    toFun := fun i => ⟨i.val.val, by
      have h := i.property
      change i.val.val ≤ n-(i.val.val+1) at h
      omega⟩
    invFun := fun j => ⟨⟨j.val,by omega⟩,by change j.val ≤ n-(j.val+1); omega⟩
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

/-- For the negative-border equality it is the symmetric endpoint forcing that enters. -/
theorem moment_identity {n : ℕ} (hn : (A n).det ≠ 0) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    let v (i : Fin n) := u i.rev
    let x := (A n)⁻¹ *ᵥ (u+v)
    let M := (A (n+2)).submatrix (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
      (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))
    M.det + (A (n+1)).det = (A n).det * (a - u ⬝ᵥ x) := by
  intro u a v x M
  obtain ⟨hpr,hm⟩ := border_models n
  have hp : (A (n+1)).det = (A n).det * (0-u ⬝ᵥ ((A n)⁻¹ *ᵥ u)) :=
    hpr.symm.trans (one_border n hn u u 0)
  have hc : M.det = (A n).det * (a-u ⬝ᵥ ((A n)⁻¹ *ᵥ v)) :=
    hm.symm.trans (one_border n hn u v a)
  have hd : u ⬝ᵥ x = u ⬝ᵥ ((A n)⁻¹ *ᵥ u) + u ⬝ᵥ ((A n)⁻¹ *ᵥ v) := by
    dsimp only [x]
    rw [Matrix.mulVec_add,dotProduct_add]
  rw [hd,hp,hc]
  ring

theorem half_system {n : ℕ} (hn : (A n).det ≠ 0) (u : Fin n → ℚ) :
    let x := (A n)⁻¹ *ᵥ (fun i => u i+u i.rev)
    (∀ i : {i : Fin n // i ≤ i.rev}, (∑ j : {j : Fin n // j ≤ j.rev},
      (if j.val=j.val.rev then A n i.val j.val else A n i.val j.val+A n i.val j.val.rev)*x j.val) =
        u i.val+u i.val.rev) ∧
      u ⬝ᵥ x = ∑ j : {j : Fin n // j ≤ j.rev},
        (if j.val=j.val.rev then u j.val else u j.val+u j.val.rev)*x j.val := by
  intro x
  have hx : A n *ᵥ x = fun i => u i+u i.rev := by
    change A n *ᵥ ((A n)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]
  have hinj : Function.Injective (A n).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (A n)).mpr (isUnit_iff_ne_zero.mpr hn))
  have he : (fun i => x i.rev) = x := by
    apply hinj
    rw [reflect_mul,hx]
    funext i
    simp [add_comm]
  have symm (i : Fin n) : x i.rev=x i := congrFun he i
  constructor
  · intro i
    exact (sym_dot (fun j => A n i.val j) x symm).symm.trans (congrFun hx i.val)
  · exact sym_dot u x symm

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
      scale*(edge i.val+edge (n-(i.val+1)))) →
    scale*edge n - ((List.range n).map (fun i => edge i*y i)).sum ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  intro y wt edge hr hs u a
  have hh (i : Fin n) : (∑ j : Fin n, wt i.val j.val*y j.val) = scale*(edge i.val+edge i.rev.val) := by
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
    change (∑ j : Fin n, A n i j * (y j.val:ℚ)) = (scale:ℚ)*(u i+u i.rev)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_add,wz,vz] using
      congrArg (fun t : ℤ => (t:ℚ)) (hh i)
  · change (scale:ℚ)*a - (∑ i : Fin n, u i * (y i.val:ℚ)) ≠ 0
    have h : scale*edge n - ((List.range n).map (fun i => edge i*y i)).sum ≠ 0 := hs
    rw [sum_nat_indices] at h
    have hq : ((scale*edge n-(∑ i : Fin n,edge i.val*y i.val):ℤ):ℚ) ≠ 0 := by exact_mod_cast h
    simpa only [Int.cast_sum,Int.cast_sub,Int.cast_mul,vz,az] using hq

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
    let g (i : ℕ) := scale*(edge i+edge (n-(i+1)))
    let B : ℤ := 18446744073709551616
    let start := ((List.range n).map (fun (i : ℕ) => B^i*t (i:ℤ))).sum
    let step (s : ℤ × ℤ) (j : ℕ) :=
      (B*s.1+t (-((j+1:ℕ):ℤ))-B^n*t ((n:ℤ)-(j+1:ℕ)),s.2+s.1*y j)
    (n:ℤ)*((2^width:ℕ):ℤ)+2*|scale| < B →
    ((List.range n).foldl step (start,0)).2 = ((List.range n).map (fun i => B^i*g i)).sum →
    scale*edge n-((List.range n).map (fun i => edge i*y i)).sum ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  intro y t edge g B start step hb hcheck hmoment
  have ht (k : ℤ) : |t k| ≤ 1 := by dsimp [t]; split <;> norm_num
  have hy (j : ℕ) (_ : j < n) : |y j| ≤ ((2^width:ℕ):ℤ) := decoded_abs width code j
  have hg (i : ℕ) (_ : i < n) : |g i| ≤ 2*|scale| := by
    change |scale*(edge i+edge (n-(i+1)))| ≤ _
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
    ∃ (d : ℚ) (v : Fin 4 → ℚ), (A 4 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 4 3 0x8dc 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_5 :
    let u (i : Fin 5) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (5+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 5 → ℚ), (A 5 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 5 2 0x222 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_6 :
    let u (i : Fin 6) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (6+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 6 → ℚ), (A 6 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 6 5 0x7210a43 5
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_7 :
    let u (i : Fin 7) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (7+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 7 → ℚ), (A 7 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 7 3 0x4300 1
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_8 :
    let u (i : Fin 8) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (8+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 8 → ℚ), (A 8 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 8 4 0x687aa786 7
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_9 :
    let u (i : Fin 9) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (9+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 9 → ℚ), (A 9 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 9 4 0x1803e3081 4
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_10 :
    let u (i : Fin 10) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (10+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 10 → ℚ), (A 10 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 10 6 0x8051da249687160 18
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_11 :
    let u (i : Fin 11) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (11+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 11 → ℚ), (A 11 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 11 5 0x4f81b304cb0793 22
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_12 :
    let u (i : Fin 12) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (12+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 12 → ℚ), (A 12 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 12 7 0x927080a581022c1440e49 17
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_13 :
    let u (i : Fin 13) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (13+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 13 → ℚ), (A 13 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 13 5 0x1057f8760987e7d50 15
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_14 :
    let u (i : Fin 14) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (14+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 14 → ℚ), (A 14 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 14 7 0x2ca12a3244c5cba64818550d9 43
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_15 :
    let u (i : Fin 15) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (15+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 15 → ℚ), (A 15 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 15 6 0x336cb25c92262291c24b6f3 11
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_16 :
    let u (i : Fin 16) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (16+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 16 → ℚ), (A 16 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 16 5 0x729a161c7ad0cec0b54e 20
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_17 :
    let u (i : Fin 17) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (17+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 17 → ℚ), (A 17 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 17 8 0x6349473903483c789a783c480339474963 38
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_18 :
    let u (i : Fin 18) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (18+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 18 → ℚ), (A 18 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 18 8 0x2381693521145e747878745e142135698123 23
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_19 :
    let u (i : Fin 19) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (19+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 19 → ℚ), (A 19 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 19 9 0x1d81b533f8402a05a51f02e7ca50142a103fd4c1a76 67
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_20 :
    let u (i : Fin 20) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (20+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 20 → ℚ), (A 20 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 20 7 0x41210e30068db4aceddd6686cd00c686420 27
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_21 :
    let u (i : Fin 21) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (21+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 21 → ℚ), (A 21 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 21 10 0x75c9942eceff3400532bda273d7273da32805342ffecd42c9875 224
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_22 :
    let u (i : Fin 22) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (22+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 22 → ℚ), (A 22 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 22 9 0xae86661d67a810d111d4c447a3d88ea22069033d3ab310c57 52
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_23 :
    let u (i : Fin 23) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (23+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 23 → ℚ), (A 23 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 23 12 0x3a014868b2c77925d02550600e77f314f86a14f7f30e70602555d07922c768b1483a0 45
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_24 :
    let u (i : Fin 24) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (24+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 24 → ℚ), (A 24 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 24 12 0x2127c859fc43562fda0da3bd3308dfca3a1ea1eca38df3303bd0dafda562c4359f7c8212 127
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_25 :
    let u (i : Fin 25) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (25+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 25 → ℚ), (A 25 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 25 15 0xfde41064f1dd0e1d2c7f8ab9dd5490d33180f1fd09265bed24991fd06038d335524b9ddfe29d2c74384f1d0418fde 794
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_26 :
    let u (i : Fin 26) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (26+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 26 → ℚ), (A 26 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 26 13 0x1a30cb7290978b86c2feceb9c127f51ed37f794bc27e13f291bfa3db3fa382675c5fdc362f1148596ed18 3297
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_27 :
    let u (i : Fin 27) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (27+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 27 → ℚ), (A 27 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 27 16 0x489918653e1926687d5c9b6029ff2ce3691023c833677b0c1d61ef211d617b0c336723c869102ce329ff9b607d5c26683e1918654899 21635
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_28 :
    let u (i : Fin 28) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (28+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 28 → ℚ), (A 28 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 28 15 0x99a2469cebb88ff5b1d6128f7724f326f0be4870e966a527158beb17a9382cd438757c9137849e67bbac252d8e11fe75dc8d3ccd1 5581
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_29 :
    let u (i : Fin 29) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (29+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 29 → ℚ), (A 29 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 29 18 0x190ca13bb0070127f6847053208d5dd725ed88a10428a4437b36f71582d0450a32aa04509582d36f70437b428a48a1025ed95dd73208c470527f68070113bb190ca 12171
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_30 :
    let u (i : Fin 30) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (30+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 30 → ℚ), (A 30 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 30 15 0x12012a8f9d9321bdade313066ac20a2adf00f54effaf0944a664b36a86d53325a894d7849dfc07ad5be1050cd5989835bc90df3b25547a402 21905
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_31 :
    let u (i : Fin 31) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (31+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 31 → ℚ), (A 31 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 31 18 0x2fdc788c877e6df585543a3beef38e72cf7a9a86a5f76045b68509ab7620724200ef576be00ef07242b7628509845b65f761a86acf7ab8e72beef143a3f58577e6d88c86fdc7 143531
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_32 :
    let u (i : Fin 32) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (32+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 32 → ℚ), (A 32 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 32 16 0x5ded906174af8bf9586b0edc87a48ce6744021b22bd64de83eea30d005a460bb60bb05a430d03eea4de82bd621b274408ce687a40edc586b8bf974af90615ded 13778
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_33 :
    let u (i : Fin 33) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (33+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 33 → ℚ), (A 33 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 33 20 0x825c6163902c6292858e4fc121b6a05004f1eedd18d4100755267d7406061fe4559a6d1d6943c5e82e0773c5e81d69459a6d1fe4540606267d70075518d411eedd5004f1b6a04fc122858e2c62916390825c6 146306
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_34 :
    let u (i : Fin 34) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (34+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 34 → ℚ), (A 34 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 34 19 0x1f8327ecf6196745074386915d7cc50897a5e0e1a9ea8d7f4491226f883dbc62ab168bfefa7b0e9d61d3ac7d3d8d17ff155887b78137c48922546bfc353dd2f06a112eebe670d22283a032cebf67b3f064 103856
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_35 :
    let u (i : Fin 35) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (35+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 35 → ℚ), (A 35 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 35 23 0x8648ded5ae91e53a422bc129975b22007e14eb9e77773a9cf964da2158aa5cd2cd30e88dab8e2ed5c139c11fe420aa36e074f9eaa8db81fe42104e704e2ed5a236ae2cd30e2a9734da215a73e5977773a53ae7a2007e265d6c22bc12794e92d5ae9219237 230501
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_36 :
    let u (i : Fin 36) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (36+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 36 → ℚ), (A 36 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 36 21 0xde39f2b0dd401a822f8923333112ebfc2432a1538f3086c1fe4b47a78c12f8d473bf15a07443ef428d0e24613806b280359448c2714687087de8ad03a8e77e097c68f4f18ff25a610d80a9c7848654975fe6666217c49003505586ebbc73e 820613
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_37 :
    let u (i : Fin 37) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (37+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 37 → ℚ), (A 37 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 37 24 0x204a92d69c782ae2c955796c77b5d24d396c0228bc09547d082619520ba564166319fd1657aba8638c6a586613108dc508fe970a7bef1084890a7bef08fe97108dc5586613638c6a57aba819fd16641663520ba508261909547d0228bc4d396c77b5d255796c2ae2c9d69c78204a92 12533572
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_38 :
    let u (i : Fin 38) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (38+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 38 → ℚ), (A 38 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 38 19 0x31d07d1f322c65c2222166b22f238151740b054287c8b2e95bf1a2a184ac7e30134080224ae1c11a18930b0aa76154ec4985823432570e10045809a158fc150c2b7e345974850f90582a2a2e9791c2cd641111058cba8f9963a0f 158057
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_39 :
    let u (i : Fin 39) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (39+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 39 → ℚ), (A 39 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 39 25 0x6c4c0a8ecb34ee6a64757af5c0f8283c575aa2204fa5074b840071da82c209a2cb08a2bd86e07f84ac348c4e759eaf48cd4303a2b840fedce0c622705913b031889c0fedce0e8ae148cd431d67abc348c4e1fe12b2bd86e0b2c2282c209a01c76a074b840813e94575aa23e0a0f57af5c39a991cecb34fb1302a 6342847
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_40 :
    let u (i : Fin 40) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (40+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 40 → ℚ), (A 40 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 40 22 0x4aa90d5e4d947ef1cad2c8e7da6183c0a9e21e088e2e09d478f9d931e27ccf42251ad1208bab437192053f9a628630c444d570f7c866652199955c3df3111358a18c14fe68dc64822ead06b4483d0894789f33e764c2751e2238ba7887860f02b9f6982b4b211fbc75793652aa43 2535757
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_41 :
    let u (i : Fin 41) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (41+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 41 → ℚ), (A 41 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 41 23 0x72e07dd0090aae654c75f544e4ee8f5b5597b501a3b8e10dfdc025932a7960e528496958acf327f088a8b413c8261a880626153cbcf2ed4a5e598f165529796bcf2ec9854f1a88064f20988a8b40c9fc2158acf4a125a7960e4964ca8dfdc08ee3857b501bd6d564e4ee81d7d50ae654f40242f2e07d 3583670
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_42 :
    let u (i : Fin 42) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (42+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 42 → ℚ), (A 42 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 42 23 0xd58f944fceb3df0fa436410c3ff004ccfb76406c281fe0c66d7064d4907385048f4bc0a7ac8981fb19a3382bc1b0abd3b144e230f30ec10951c8238690470d084a8e1e61d8a2711957a7615e0d83346704c0fd814f59247a5e0e70a0326a498cdae140ff0ec80d82667d987fe021b2087be1f627e759ab1f2 1640118
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_43 :
    let u (i : Fin 43) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (43+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 43 → ℚ), (A 43 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 43 27 0x14d30691f96e431b3adf1353cb98a44c8a1bc900bb71c9e30a855fa6e704e454b0a8101e1be17e8a5431151d83f285c16147a307f485e0abe470d2e176a5799456d086283e41c5092494c8f907146d0862895e6514d2e17682af91c07f485e5851e8c3f285c0c4547617e8a5440786f854b0a81b9c1390a855fadc7278dbc900ba913228353cb986ceb7c5f96e43534c1a4 35933208
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_44 :
    let u (i : Fin 44) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (44+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 44 → ℚ), (A 44 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 44 25 0x709234d55d2866db440b4be148362a05740b5c9876a68c319201c9a86b9d74698c803acbec15e8630a3e1e840677e3155b300728f0a689ed133f5e25720047423302b751c15ba8e8e846612b9002267ebc5344f600e51e18aad9880cefc51f0f42bd0c61d65f60d3190035ceba40393534618cb930ed42ba05a906c5405a5f08cdb68a6aae940e1246 4610225
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_45 :
    let u (i : Fin 45) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (45+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 45 → ℚ), (A 45 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 45 28 0xb3e547cbfdcfc37f492d955c1cda389bef5646ec857a7fb6c6c0f7440b58e5942221661aca2791d62fb112a8c2b1665a2d15a4039338523803f345e0e449753091aa25d79f6e8293fa11899d3931e67321899d398293fa15d79f6e3091aa20e4497503f345e338523815a40391665a2d12a8c2b1d62fb11aca27942221660b58e596c0f7447a7fb6c646ec85389bef555c1cda7f492d9bfdcfc3b3e547c 11650379
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_46 :
    let u (i : Fin 46) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (46+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 46 → ℚ), (A 46 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 46 25 0x2815d6826237a625da1ad0d61a94702cf04f0702e2c80b2c1391eb16eab08cd73892d105ef4d871d0430bdec1d5a448a51174e794dcae0bad42a94f962638008e9e8f101d1858d9842c6cc1e203a20474f42c4c702154a7d5c175a73ca6e14a22e8ead224617bd8c38e8220bde9b9c496956119a8f58b71658270171641e09e0f4a38165a1ac3312ed0c4c46f540aeb4 13446117
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_47 :
    let u (i : Fin 47) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (47+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 47 → ℚ), (A 47 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 47 30 0x593e22d591c4b589cab14103df3b55fc5dd3c1686b198e91d8870c57b518633a6214e5bbdf43b5bf4c2955fd7881f22263cf1a75809c315518e1f95c49eb6900e88163d326ad850b3ec5bc5c12bb43ab8e2d41a380d6851752c01a380d63ab8e2d45c12bb40b3ec5bd326ad850e88163c49eb69018e1f95c09c31553cf1a75881f22262955fd783b5bf4c4e5bbdf4633a6210c57b518e91d8871686b199fc5dd3c03df3b549cab141591c4b58593e22d 214549841
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_48 :
    let u (i : Fin 48) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (48+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 48 → ℚ), (A 48 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 48 25 0xee0c56dcc75f05ae43ce3bc2b699c49602af8a2b4f8e0535c01984dd2a0b39d8d9a930ba98e24871db8fd0d873d44844687d17d824a157ce99641929c29af33294001010322df10b37bb609bddb045be2140808186652804e14d7b2c83250abe742fb04922343e8e7a891c7e86c490e3b85d4c731b35255059ce3309ba029ae04569f1f0157c4d3389271de158b5c87ae63af9dc18ad 104504
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_49 :
    let u (i : Fin 49) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (49+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 49 → ℚ), (A 49 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 49 27 0x47dde12043cf7565c1f3df8445832badd095d0c0a700acc9d11fa33731b65137f15eea615c0efc61c80dcbaf7211a0c815015cebc4b41f827344ea9f3e9d5accd4d75ff1a4fb8378e4a76b6b9c61c03bcc5eed991700ef30b6b9c61e3929d9a4fb83535d7fc9d5accd3aa7cf9f827343af12d0815015dc8468300dcbaf3bf1872ea615c04dfc57b731b657447e8c700acca574302b2badd07e1116165c1f3c10f3dd47dde12 49379647
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_50 :
    let u (i : Fin 50) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (50+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 50 → ℚ), (A 50 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 50 25 0x10d39063277834395789b424df6a4be04947763a4bae37eb4202d51414a254939ed30089c054b76b55000db2bd0a290a92d824232585eb6fba374c1b061d6489d5a396343f29672dce7a820b271245938929cf50414b396f2c687e44ead160c3acd1ba60cbd6df721192c1525b05e8514a001b645bb5aa11380a9cf6982944a9216a8a06fd6841d25d70928eedb525f036849ba1cabc464ef06869c83 18164925
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_51 :
    let u (i : Fin 51) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (51+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 51 → ℚ), (A 51 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 51 29 0x7f399ef5c7f35eaa2f20453fdd54bb852394315d5f90eafc99a865c24d27be67b9ad878eab0a58f707c6f1c1373cd7a5cad781f04165ec56cf9840e9d2e115e39c948a111fcf265ddc2ad2f27067bab76f38b3b4ebcd944a3a6601e7c3c4d28e99804ebcd945bce2cef067bab70ab4bc9cf265ddd228447d15e39c903a74b8c56cf987c10597a5cad7804dcf35e07c6f1c2c2963ddad878ea9ef99ee865c24d3abf266b15d5f90e148e503fdd54ba8bc8115c7f35ebfce67bd 251999140
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_52 :
    let u (i : Fin 52) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (52+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 52 → ℚ), (A 52 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 52 24 0xf206f230d1b52b251b30500e6ee938e18d694c24040d23405b7fbb1ebe4dbb0598824a2730951e06da9425cc4d7639616afb5697ab2524e2e26c332c0bcb8a54f0efaafc5e16bc18a003632bb5602bb560a0036316bc18aafc5e54f0ef0bcb8a6c332c24e2e297ab256afb5676396125cc4d06da9430951e824a27bb05981ebe4d5b7fbb0d23404c2404e18d696ee93830500e2b251b30d1b5f206f2 3412379
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_53 :
    let u (i : Fin 53) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (53+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 53 → ℚ), (A 53 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 53 30 0x282335ccd6d78a99256be0b0eed45427c7d64a7ac3b0d698e7af9465f6a596bddfa97de8c3be86b31e840c200613a53ed52fe23d50bff0b9db2bc83048bd19133a6ac1ddd65c9a79e0aa66a2de1bd63518a66da635d9ece9e7e5a306891b80bf81ad103ad1680bf81ae306891bce9e7e59a635d9e3518a66e2de1bd69e0aa669d65c9a73a6ac1dc8bd1913b2bc8304bff0b9d2fe23d513a53ed540c2006286b31e87de8c3bd6bddfa9465f6a5a98e7af97ac3b0d67c7d64a0eed4541256be0bd6d78a9a82335cc 207483129
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_54 :
    let u (i : Fin 54) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (54+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 54 → ℚ), (A 54 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 54 26 0x2af4fb615934a0cda0b45ceb8b210a8c8d16664786057c707bac0496f70dd1f010b8b5dd8bd6403ba0a544fa7e603154387ed6af431f1f4a8bc944fc26bc4cfb4a4406d402b9ff222e5655851d140e8d809661d870fc6ac83f1ab2598761c3a360261474508b95950ae7fc9101b50133ed293f09af2a2f2510c7c7d1fb5abc0c550e13e9f98ee829562f59002e2d773747c04125bdc1c1eeb1e1815f3459990842a32173ae2c33682d8564d28abd3ed 839117
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_55 :
    let u (i : Fin 55) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (55+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 55 → ℚ), (A 55 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 55 29 0x535dad39fa166175fe7ba182ccd4403e46e12e1f88a2e0de3529633faf4c01a4253d6c22538ac584b2577b385a239edf559a34ba40b730f90afb53504128b6472be260b6ffac6aef24a79da25a30407af89ef4c2a6c8d6f1273096955ad20a8a69609428020aa29a582955ad21c49cc252a6c8d6be27bd31a30407b29e7689ac6aef20982dbfcb6472bf4d4104a0f90afb2e902dcdf559a341688e7bb2577b3ce2b16113d6c22530069099633faf38378d4ae1f88a20f91b8482ccd4457f9ee85fa166174d76b4e 93530854
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_56 :
    let u (i : Fin 56) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (56+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 56 → ℚ), (A 56 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 56 26 0x46611c9eb7711a159999ae97c94e679f158e091792635279977f6ed1f911e7b0345ed44926c89fa2d20e1894fa177ffde94f0785625f241df2f9159886120a13e76a783d8a409ff44182989b28a139f9b70444811327421c3ece790fb39e4c9d0871112044e7e6dc26ca2851060a629027fda9e0f68284f9d66218477cbe45897c9053c1e15dfff7a6253e868b483849b227d17b512479ec0dbb47e49e65dfde498d45638245399e7c6ba5f268566667addc45198472 14493868
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_57 :
    let u (i : Fin 57) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (57+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 57 → ℚ), (A 57 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 57 32 0x92b73d5743477c16353c329349bcac4148212c1c058e99276ffbb8752a5c90923c21fb8e4b5f48e145c8f75688c78928127a83d75e48aa1095b392e21a58c21b25ecde82758dda0e5ab9faab53d9d667769716a01dfdc64533d2ffc9a123f44407a9e4318c82ea29299f1f8c1e3475f3ba56ac011e3475f3299f1f8c8c82ea2907a9e431a123f44433d2ffc91dfdc645769716a053d9d6675ab9faab758dda0e25ecde821a58c21b95b392e25e48aa10127a83d788c7892845c8f7564b5f48e13c21fb8e2a5c90926ffbb875058e992748212c1c49bcac41353c329343477c1692b73d57 1504219448
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_58 :
    let u (i : Fin 58) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (58+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 58 → ℚ), (A 58 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 58 27 0x1ca6f15ac64d6b54c14c158f204d09aa1605c163d0c544a6e6037967351da26f29a129a43049164281c311b31d8cc39c7031580b09e04eba0d90d0e7b45a0a5d934c829594d2c10852e2b1477922260edb9bb0e083be312b2d0fec64bf9de9c0ed99b81db3325fcef45a1fd8ddf1895b761c1013076dc28ef244429715b29a5829a6414ab414bb06873da1d741b20584f038e062b0ec661cb86236648b214053486093794d0ce6a3b47301bca18a894c2e0b1ea13542cac79026a9829816326b5b94de2b 26494751
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_59 :
    let u (i : Fin 59) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (59+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 59 → ℚ), (A 59 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 59 32 0x536541657ffec1679d3c2f434d5305cb48d57d87252273dd28a807bd23c270a5008e3dad2aa18fce55abc5f063eb62fe6e1947ea9fd295f466ad989e636ff956b08b1cb06914f9fa0155804f3929a7ca42c9384449bb4da5104295c16f08011443220d2d031aa4733819a3df6b6f1a45622f20f5576ac907622f20f56b6f1a453819a3df031aa47343220d2d6f080114104295c149bb4da542c938443929a7ca0155804f6914f9fab08b1cb0636ff95666ad989e9fd295f46e1947ea63eb62fe55abc5f02aa18fce008e3dad23c270a528a807bd252273dd48d57d874d5305cb9d3c2f437ffec16753654165 1881446873
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_60 :
    let u (i : Fin 60) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (60+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 60 → ℚ), (A 60 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 60 28 0xae489ad81581dba085e6b627641f6f3d313287d403291410d2891cd32a7c835363d3d42f272de650492277c05609e04e2675cad668eaf06c87e0ebe98613723912c442ede5bc1cba1ba12119a2303abcb2ab634e19d882e0b5461f36dddeb5acac135e0879574082a374082a35e087955acac1336dddeb0b5461f19d882e2ab634e303abcb12119a21cba1ba2ede5bc3912c44986137287e0ebe8eaf06c75cad669e04e2677c056065049222f272de363d3d42a7c8352891cd3291410d287d4036f3d313627641fa085e6b81581dbae489ad 58395416
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_61 :
    let u (i : Fin 61) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (61+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 61 → ℚ), (A 61 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 61 32 0xca4df4445dd1433b06d5d0f65b8b0ab6197c9cc30f34f70c042647dc0b192d4a00229cfc0b2bc2e001dfa31a2bd510050a0f203512778938524a71931271c8f42863937268f3627b1e0922ff5ba980e2312bef695d020cb77917a3101bace1e2a2898c7d92332f6a327f6d8b0cf091b337cf9cc40fc4587c188650450fc4587c37cf9cc40cf091b3327f6d8b92332f6aa2898c7d1bace1e27917a3105d020cb7312bef695ba980e21e0922ff68f3627b286393721271c8f4524a7193127789380a0f20352bd5100501dfa31a0b2bc2e000229cfc0b192d4a042647dc0f34f70c197c9cc35b8b0ab606d5d0f65dd1433bca4df444 800050945
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_62 :
    let u (i : Fin 62) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (62+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 62 → ℚ), (A 62 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 62 29 0x291bc95d79b0ba836bbc14d611d951c0efdfc38033182511a7c104008686e9635438d6f74044f5f4a0e1748d8bfe4e6427c4918308f39ba4dd43c44c1914f7e0995d3cecd999994db882657d15f8009d1a2f4ac5f36117ab10aae6389703b736c0591b0c817d4a02420ea228f01f7fd5d0fbfeae9d4451e0a501210361902fb9b602c8712e0775885573be6c22f0d17a562bf0013a4132be833329b769e766cdefc132a2260c8a749ba87c18479cc84f8922c5ff27341c2e918227afa471adee8374b1aa208010d1288d3e07006630e077efeac23b2a1b5de0a6f36175148de4ae 116359351
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_63 :
    let u (i : Fin 63) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (63+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 63 → ℚ), (A 63 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 63 34 0xb2157d0da67e2ccb07cd5429315e8da9a97a408d6a078caa7d049d976d40d099b9d03db637e608bb3b7d0279dc1d009c838b64c6c63e6919fbea9243c94c14753c5a33ac1493192305de235f9b7a80f13296b1e33cfea4127e314fd44d52a3cf0d764738d700487970de78e8323c57969f3361279a158c0b19536b3db25cd707ea7261403d8172247ea726143db25cd700b19536b1279a158d7969f33678e8323c4487970de64738d7012a3cf0d7314fd44d4fea4127e296b1e33db7a80f1305de235f81493192353c5a33ac3c94c14719fbea924c6c63e6909c838b64279dc1d008bb3b7d03db637e60d099b9d049d976d4078caa7d17a408d6a15e8da9a87cd54293a67e2ccb0b2157d0d 574900552
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_64 :
    let u (i : Fin 64) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (64+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 64 → ℚ), (A 64 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 64 27 0x941fd9877d0a4d772e8edb8e98a792da0672ddb984467bd03aeab60ae08bc11ee3e05c6902896fabe1fcd08e30bd671270316936308c1dde96089e95ac47f664b5a5eb264ae1ea7e44e0d878ac20c176cebb9a8cb820dc604ad089ae68605761f30c53d6dec22949f85df1040bbe208114a4fca7adbdbb0f9865cd0c0a256844f041b8c5dcd465182ed9cc3c5610fc89c1b2570f56b4bd6423fb32513d2b58eef4b026c611893818b4617ace0fe684712df57c2e3481423dc7c057045e075d56c2233de8e5bb733c96d03b71d314bb97474efa149ca0fecc 23414051
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_65 :
    let u (i : Fin 65) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (65+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 65 → ℚ), (A 65 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 65 30 0xf1a36d2571257921bbe30d5ac659b11ca37fe332652b548577781df598a058cd25418622cd8369c37102b5b7dc3f585e9116a263ce95fca128b61cd4e9f150c2b4501ad73f2d5d4bea7c80029baeba5462ba4713a48c760a5a1a77a24c70949506a976581066e3f2e45f9bc0851f16c58ac56d6b0953009062c388c09530090ac56d6b51f16c585f9bc0866e3f2e697658100949506a77a24c7760a5a18713a48ca5462ba4029baeb4bea7c8173f2d5d2b4501ace9f150c28b61cd4e95fca1116a263c3f585e902b5b7dc369c37118622cd858cd2541df598a14857778332652b51ca37fe5ac659b21bbe30d57125790f1a36d2 202710521
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_66 :
    let u (i : Fin 66) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (66+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 66 → ℚ), (A 66 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 66 24 0xc573f9214de2a238115b87997476252be5012e682997c8047b7ac3e22c20b6fb40d3ca123127921a55177c8696d939708497e089320a534211088653c6dc4c1bbdda8d165a6d3ca441859822355a5d84262dafe483bc96394064a8b022cb1272badb02badb02cb1274a8b02639406483bc962dafea5d842822355441859a6d3caa8d165c1bbdd3c6dc4108865a5342108932008497e6d939777c86921a5512312790d3ca10b6fb43e22c247b7ac997c8012e68252be5097476215b8792a23819214de0c573f 4554165
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_67 :
    let u (i : Fin 67) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (67+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 67 → ℚ), (A 67 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 67 32 0x5b439e493c2a59ba4fa0443473a2086d54b4866c4cfae1d621c833355101f0a02a86c1581ce00bcc19d9719e0b53cb990613ea671275d3e91a84ae3f421bf85929701eed31415d042ff3f7b35aaf37ad41b141380b2e1713a456b54917075abc6893fe36912eb3c70a75641a9cfec39052282f3915c3657851078c2620e8bc03078e99641b33bdec078e996420e8bc0351078c2615c3657852282f399cfec3900a75641a912eb3c76893fe3617075abca456b5490b2e171341b141385aaf37ad2ff3f7b331415d0429701eed421bf8591a84ae3f1275d3e90613ea670b53cb9919d9719e1ce00bcc2a86c1585101f0a021c833354cfae1d654b4866c73a2086d4fa044343c2a59ba5b439e49 93107652
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_68 :
    let u (i : Fin 68) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (68+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 68 → ℚ), (A 68 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 68 28 0x7462afe40eacef0c3d5b1124ac3620db8f12d2d10281f5aff620b59a5cac47703781b41565de50b469640f175c121cac5e28e1b79553f64600032e70114919185220f505a29e1df8ad5106539b31fd5225357cc27b83d5d59ac5de17ef2fd10056da4bd885923e632e114ea6e559cb9d3f4a1d01bb99ef1bb99ef3f4a1d0559cb9d114ea6e23e632e4bd885910056da17ef2fd59ac5de7b83d5d5357cc231fd522106539b1df8ad5505a29e185220f011491900032e7553f64628e1b7921cac5e0f175c10b469641565de503781b45cac477620b59a81f5aff2d2d10220db8f1124ac360c3d5b140eacef7462afe 19896316
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_69 :
    let u (i : Fin 69) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (69+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 69 → ℚ), (A 69 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 69 35 0x1545dcc4849c6f61922390da36992f72e9a4b35b897d6f5d4929841668c0d8fec0a57ab2f6d0b500c2ceee8e2c564c3f0604e8c6f0838521b905fd0eff036d434f6401c6df0f899b6efd932f55741a53070cad0484b4641a4ecfc15d2e73f8b9014e1959719f541c1c8064d8f03667b1f1cd01c3ac41c1c10b7c549b43d4107fffc8e5280a9afb60c576dceb1be45b6f3228942f080d47636cc8a250bc21be45b6f3315db73ac80a9afb61ffff2394c9b43d41007042df1501c3ac41d99ec7c730064d8f0367d50707214e195970b9cfe2e424ecfc15d1212d190653070cad0cbd55d06899b6efd90071b7c3e36d434f6417f43bfc0838521b91813a31bc2c564c3f030b3bba3b2f6d0b503fb0295ea41668c0d9bd7524a64b35b897d64bdcba682390da369271bd8649545dcc48 1817803424
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_70 :
    let u (i : Fin 70) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (70+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 70 → ℚ), (A 70 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 70 31 0x444654ba108fc72632052beb59b99786e5e04a9da15a719e21b37d0349624db9a66e90136f1700b3c52b82c6b51083dc83100a6f0f6508b3559c704a0d14cc7da631dc4550708dede720114d2f0384852e9789e0e5233879004eecb42459d7b0c85fc517d30ec4934f4d0cc463eedd7915edb41119748a7adc6ab7d92620d009027d254019d0b08033a1610813e92a24c41a016e355bec32e914f4af6da08c7ddbaf27a68662261d892682fe28be8b3af61927765a124670f200bc4f07287090a5d008a697811bdbce4ee22a83998fb4c63825068a1166ab3853787b287b906201635a8841678a57009b78b83734cdd281a4b1273c4366f8ed0ad388dcbc0955acdccbcc640a57d0847e390888ca97 96371950
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_71 :
    let u (i : Fin 71) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (71+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 71 → ℚ), (A 71 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 71 37 0xb1ad73d2c234c0dcaca4192c93a3252c9314a7125ef97e0b33e8598400837e730a6b8faaeac23772fd8326a14cfc62c9d9464136f9db5d0bcd6e4ce857b69186445037ddf72371d807d84465e26fc56f57aa5c3991887b960aace93c84f4f92be87611acb10e1d8adc691c564b56eab4c2750c0fc1c334df05908a7cf71d1ce5f40d2500c5d1920130d7eefd6f5dbc2155345bc0dcd249d1c7e714b6cc079ef70cf13035c8c801e7bdc33c7e714b6cc3734927472155345bc3bf5bd76f1920130d7e34940317471d1ce5f44164229f3cfc1c334dead309d4301c564b56eb8762b71a47611acb1013d3e4afa60aace93c8e64621ee456f57aa5c1119789bf2371d807d9140df77dc57b6918642f35b933a136f9db5d18b2765190326a14cfcb08ddcbf60a6b8faae90020df9ce0b33e85989c497be5f3252c9314a9064b24e8234c0dcac2c6b5cf4b 11565697266
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_72 :
    let u (i : Fin 72) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (72+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 72 → ℚ), (A 72 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 72 35 0x132838ab6081a2f440129bdca928411fce07d7eff0d25a72b6ce966b94a273e169d0297c395d3182587856f47ad28d7c0e49df99408114f3641b76a7f401bb1dfd11503fc1a10d57f81d434464e6848b10d8241dca1b7292d82809063b385e128341af426b022e649f37cd8923c35896a71974a61b6e9434f37e597f58477d06d82767499afd49f301b08532442a386d2631d1df58198cc509836fa97c406df52f880cc66284cc63a3beb22151c369603610a644cd7ea4fa0db04ececbfac23be2869e6fcaba530db746b12d4e31be6c491e6045cc93e1a0d7a1347670bc2516c1404833b9436e5245886c120688c9cd086abfc0ea2a07f83420dd8efe8836ed4fe80408a79b21c93bf3283d6946be04b0f0adebe1cae98c7c2d3a052b35ca5138b4e56d9d3ebf7f86950823f9c0094dee54810345e8809941c55b 1505173192
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_73 :
    let u (i : Fin 73) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (73+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 73 → ℚ), (A 73 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 73 40 0x1d286e8d382e6f25b57c050c4c009319ec68009d33d6614a421cd51f30c82d933e8ff903d699cd38392d88c8b628bc2154c609a3f8f23318275dcfb84b916251b814db06b0c5115e2513590e6a42ba9c3363070a6a10be192d834bfeac762122363b04b606f3fb901c850c27afa74f096e17414ae6bee0f42de69b0c373f9c7617a90f1298704434115d17ea44a7fcc6ff29c94850b957de7d2b900c8905831a2b06ec1aff3a885dd82e2967532974173a72f6d023b7f8270b173a72f6d029675329743a885dd82e2b06ec1aff0c8905831a57de7d2b9029c94850b944a7fcc6ff34115d17ea0f129870443f9c7617a92de69b0c374ae6bee0f44f096e1741850c27afa706f3fb901c22363b04b64bfeac762110be192d833363070a6a0e6a42ba9c115e25135914db06b0c54b916251b818275dcfb809a3f8f23328bc2154c6392d88c8b603d699cd382d933e8ff91cd51f30c833d6614a4219ec68009d050c4c00932e6f25b57c1d286e8d38 238928892124
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_74 :
    let u (i : Fin 74) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (74+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 74 → ℚ), (A 74 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 74 37 0x142a92842eb7410108c2bd344e021212dbc00c1a3b3d5a31f2d8c5942629e0a93aa8a96c005e57361c646b64309e42a6fb20d9014cb137898593e9ecc71823542a30185aadb8322c861556b437e12440b158e745ac3a82139e98213fb51d4ebebe0ee20ad10ff68c18529808fe8972927b49f90521f2113b94124a0c95b94af9f610029bad72b77da0d5fd6c123a3f82eed4a6b012e2b664925d9ba8cb2587b9b5e424fe1259c0430657b1621832bd8b49fc24b382c3dcdaf20bb37519649715b32495dda94d6036091d1fc2efb41abfa014dd6b957295f3ec220925064ae43e42277293da4fc82011fd12e57b460c294ddc415a21e8ea75f5f03d30427f6ad61d4109c8162b1ce8b5a1bf092064590c2a980c2d56dce3046a854c2c9f4f660299626f11537d906c8d6c8613c8f2b9b0e3255152d8009314f0549e3e5b18b280d1d9ead12425b780195e9a270116e8202118a15494217 32901063394
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_75 :
    let u (i : Fin 75) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (75+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 75 → ℚ), (A 75 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 75 39 0xc61602090973b59f25e936a81994a1f3fcf7df43cded1b9f85394dea291ceec3eb8e16c1754d2255d8f63130f39db825b00eee931d16bc43680f085ec4f0440a707af131ae4ba6a1fe14636c598e9eab921fb00290e51ea0e955bc32b2ed95886a0e2b13d00dd978405ee6a5d248b0f159a25eb53b48f0db9a1cf47dad1442e09e372831545d18da421175657bc9b94a6a568fcea8d4680ca40c457e24d6c36f6dd4f4658de03983fdb7f64a1c946940581b438f94826ae52901606d0e3e64a1c946940e60ff6dfdd4f4658de0935b0dbdb0ca40c457e3f3aa351a09b94a6a568845d595ef1545d18da4b8278dca0cf47dad144523c36e68759a25eb53a974922c3c5978405ee6b8ac4f40372ed95886a03a556f0cac0290e51ea27aae487ec14636c598eb92e9a87f8a707af131a17b13c1106bc43680f003bba4c744f39db825b15763d8c4c16c1754d2273bb0fae385394dea290f37b46e7e1f3fcf7df44daa06652973b59f25eb185808242 208365709979
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_76 :
    let u (i : Fin 76) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (76+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 76 → ℚ), (A 76 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 76 38 0x18b913f280e512ed6d45d357d803c32e5dfa103cdd8e40108c0edf08e30670374acb9569d36c4498dc71b04aa265ba7006e8530bc8c28432e4669fa3e328c6bba4e05075d440d9d2c5aa9f5a275f74d6183265bb89d2689278acd1b8e3212400f4fbe6aabfc8c96511ae1884f3d04aaca5dc9880fe341dbb6efd26d4ddf806a88040d5524e4956cee89482b539f8f788fb95a40f200b545750ee9e5bcdb4e976706229d3e5b580c06a31c90c91649320f71b0f2443dc6c3c9103245924c80301a8c7248a74f96d66d3a5d9c1943ba796f33c802d515de23ee569020ad4e7e3d255b3ba250103554939377e01aa26edbbf49b66203f8d07412ab297706b86213cfaff232594403d3ef9aa46e38c84909a249e2b30c996ee2749d7dd35864b16aa7d681d751036731aee938159a7e8f8ca230a10cb9001ba14c2f12a8996e9d126371c6c2e55a74db0c19c0dd2b2303b7c238f376390040cb977e84174d5f600f3944bb5b5062e44fca0 62220164969
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_77 :
    let u (i : Fin 77) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (77+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 77 → ℚ), (A 77 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 77 40 0xb97a8ef97237338af53f616918a95092feccd29323b19e8a703db48723de2dcc34adb957ddb35ddba18fb2f65c07e44f28c36f4debdea32946bf17280624294289281864b44b01bea27a5d3d8a217a419d8992e9f057839f8b4f39dbf4d8414f22c91a880aaf842b661b267106d74b16b8650d9a76463e202356e13f6031e875b43d7f179a1c0bdff30259b86ff361cedb5d8644f0ad9b530ab25c1418af8a488ab71f6afb3aba77b8120d453b422b2dcf04883c8a29618d9d4eab83e8c010331ae8044eab83e8c08a29618d9d2dcf04883c0d453b422b3aba77b8128ab71f6afb1418af8a489b530ab25c5d8644f0ad6ff361cedbdff30259b87f179a1c0b31e875b43d2356e13f609a76463e204b16b8650d1b267106d70aaf842b664f22c91a8839dbf4d84157839f8b4f9d8992e9f03d8a217a4101bea27a5d281864b44b06242942892946bf17286f4debdea307e44f28c3a18fb2f65c57ddb35ddb2dcc34adb93db48723de23b19e8a7092feccd293616918a95037338af53fb97a8ef972 276990811917
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_78 :
    let u (i : Fin 78) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (78+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 78 → ℚ), (A 78 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 78 39 0x1a178e9532e9463fdaa2b5cb09f4873c14b960d1a233fa61a87e6b1f7a13ef820ac4cb7d0acd24f569ca8f63c37fabb24542ce95bde5d4595c1ec82dc7bc3501a11fcf9329165dda4e58057ede1d4f72dc4581c86921ba663f1aeb30e07a5fcd9693a8acd5dd05573d159f72fe0b48fe5b12be526a3e16ec2ae193d7525cd933e3c5d5eaa5b1d2d792ab11153d4e0f820ca7204fcd078d29946d3f917bf256b3da5650a8d553b6c00ae683dc0bea698f89f3a72192144863fd4f8d1272709f1a24e4e090a2431fe9f13e74e431ee05f534c76d8015cd12b28546aaaf7e4ad67b94ca369fc8409f9a0f1a707c10653a556222a7a552d8e96bd267c78babcc9eba92e6c7c2dd855c2d895f2934e5fc1691fc2ab9e8acfa75159abba03d2fe6cb4c7e35d661ce43490dd329ee5b88b02c02bf6f0e522cbbb49c0d08fe7c9905b8f786a2ea2cae0f6a859d2b7bde1bfd5d921ead3951ec65be85669227df04158943f358fbd234467f4c339e0a5cb0656b9613e9174a31fed50342f1d2a6 92004049385
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_79 :
    let u (i : Fin 79) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (79+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 79 → ℚ), (A 79 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 79 41 0xcb49707824648fea91d4fcc2d25acc28a83cf4d79ddccdab94c08c64f86667de37dc3de344722e640833422dd75d898f0dfe983f1c3fa81448453c7c458bbe43ef6ac66364394b42f9886ed334406d6f1529933096acd90aa403ed18110de45be33c380934129571d04d6c0ce3c27b064ba4fb5c237219e3733d8b52d78ff4f101beaadad920d8d0ab110c33a26ae79f154ab132081447c55ee8fd5b21ca963b0732da812ae5b39ee17e057f89fe3baebeef694cae21fc24136877e0c7c986ec07532171e8334047b567e2b4a05c7a0cd010986ec075324da1df831f4cae21fc240eebafbbda57e057f89fe4ab96ce7b863b0732da823f56c872a481447c55ee7c552ac4c80c33a26ae7c836342ac4501beaadad8d4b5e3fd3c219e3733d8ae93ed708dcce3c27b06455c74135b03c3809341284437916f8d0aa403ed1864cc25ab364406d6f1528be621bb4cc66364394b42ef90fbdab48453c7c458fc70fea051898f0dfe980cd08b75d7344722e6409f78df70f7808c64f8666777336ae5328a83cf4d7bf30b496b30648fea91d432d25c1e09 296432610842
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cert_80 :
    let u (i : Fin 80) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (80+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin 80 → ℚ), (A 80 *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
  apply cert_rolling 80 39 0x428a91987e0be5a4581641f1aad182cd88872e062fd0f3fae3ed95e85cc533a37e26009ad3969d0019398696a7419b0a0165ada7ebe05beb4fb2865b8eab716318fae391c1574b6dff32516df46d0b695eccf0cb03ec7af8953871bf9083e38285d1cd7c9b4e69121df1050d158094f4acaf42468544aa835e990430ddb2f12caa046cdb50181349d0150a92ad426e6a9ed2454635c1f286c28cf8a44bcaefa1a80a18233fede5db4fad7894e3b34be1da4b116e4796bca4dc421c38ec7dc1c2126070838424c0e010e1c763ecf2d7949b88ed2588b72129c76697cf2eda7d6bc1430467fda5e577d0d40d8519f1482a31ae0f944dcd53da480a854956a6a0302693a965502366e0861bb65e225541af4c595e848d0a68ac04a7a52243be20a0e6be4da73107c7050ba4a9c38dfc99607d8f5f05b4af667864a2dbe8da0aba5b6ff8631f5c723b2dc755b8b0b7d69f650b2d6d3f5f14e8336140000c9cc34b0135a72d3a299d1bf1307db2bd0b9b17e879fd759b110e5c120f8d568c017cb48b02a14548cc3f 109430109014
  all_goals decide +kernel

theorem initial_cert {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 80) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    ∃ (d : ℚ) (v : Fin n → ℚ), (A n *ᵥ v = fun i => d*(u i+u i.rev)) ∧ d*a - u ⬝ᵥ v ≠ 0 := by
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

/-- At prime endpoint distance the forbidden symmetric moment is one. -/
def H1 : Prop := ∀ n : ℕ, 81 ≤ n → (n+1).Prime →
    (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    ∀ x : {i : Fin n // i ≤ i.rev} → ℚ,
      (∀ i : {i : Fin n // i ≤ i.rev}, (∑ j : {j : Fin n // j ≤ j.rev},
        (if j.val=j.val.rev then A n i.val j.val else A n i.val j.val + A n i.val j.val.rev) * x j) = u i.val + u i.val.rev) →
      (∑ j : {j : Fin n // j ≤ j.rev}, (if j.val=j.val.rev then u j.val else u j.val+u j.val.rev) * x j) ≠ 1

/-- At composite endpoint distance the forbidden symmetric moment is zero. -/
def H2 : Prop := ∀ n : ℕ, 81 ≤ n → ¬ (n+1).Prime →
    (A n).det ≠ 0 → (A (n+1)).det ≠ 0 →
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    ∀ x : {i : Fin n // i ≤ i.rev} → ℚ,
      (∀ i : {i : Fin n // i ≤ i.rev}, (∑ j : {j : Fin n // j ≤ j.rev},
        (if j.val=j.val.rev then A n i.val j.val else A n i.val j.val + A n i.val j.val.rev) * x j) = u i.val + u i.val.rev) →
      (∑ j : {j : Fin n // j ≤ j.rev}, (if j.val=j.val.rev then u j.val else u j.val+u j.val.rev) * x j) ≠ 0

theorem small_moment {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 80) (hn : (A n).det ≠ 0) :
    let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
    let a : ℚ := if (n+1).Prime then 1 else 0
    a - u ⬝ᵥ ((A n)⁻¹ *ᵥ (fun i => u i+u i.rev)) ≠ 0 := by
  intro u a
  let z (i : Fin n) := u i+u i.rev
  let x := (A n)⁻¹ *ᵥ z
  obtain ⟨d,y,hy,hs⟩ := initial_cert lo hi
  change A n *ᵥ y = d • z at hy
  change d*a - u ⬝ᵥ y ≠ 0 at hs
  have hyx : y = d • x := by
    have he := congrArg (fun b => (A n)⁻¹ *ᵥ b) hy
    change (A n)⁻¹ *ᵥ (A n *ᵥ y) = (A n)⁻¹ *ᵥ (d • z) at he
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec, Matrix.mulVec_smul] at he
    exact he
  intro he
  change a - u ⬝ᵥ x = 0 at he
  apply hs
  rw [hyx,dotProduct_smul,smul_eq_mul,← mul_sub,he,mul_zero]

theorem main : H1 → H2 → OMA.R_mo_514613_R2.H2 := by
  intro primeCase compositeCase n lo hn hn1
  let u (i : Fin n) : ℚ := if (i.val+1).Prime then 1 else 0
  let a : ℚ := if (n+1).Prime then 1 else 0
  let x := (A n)⁻¹ *ᵥ (fun i => u i+u i.rev)
  let M := (A (n+2)).submatrix (Fin.lastCases 0 (fun i : Fin n => i.succ.castSucc))
    (Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.succ.castSucc))
  have hm : M.det + (A (n+1)).det = (A n).det*(a-u ⬝ᵥ x) := moment_identity hn
  intro hbad
  change M.det = -(A (n+1)).det at hbad
  have hzero := (mul_eq_zero.mp (hm.symm.trans (by rw [hbad,neg_add_cancel]))).resolve_left hn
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
    rw [show a=0 by simp [a,hp], zero_sub] at hzero
    apply h
    linarith

end OMA.R_mo_514613_R2_H2_R1
