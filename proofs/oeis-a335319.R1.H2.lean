import OMAReductions.R_oeis_a335319_R1

/-! Euler-transform enclosure for the accelerated zeta product. The reduction credits Eldar and the accompanying exact rational certificate. -/
open Finset
open scoped BigOperators

private noncomputable def etaD (s k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) / ((j : ℝ) + 1) ^ s

private theorem choose_sum_padded (k j : ℕ) :
    ∑ i ∈ range (k + 1), i.choose j = (k + 1).choose (j + 1) := by
  rw [← Nat.sum_Icc_choose]
  symm
  apply sum_subset
  · intro i hi; simp only [mem_Icc, mem_range] at *; omega
  · intro i hi hn
    simp only [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt]
    simp only [mem_Icc, not_and_or, not_le] at hn
    omega

private theorem etaD_succ (s k : ℕ) :
    etaD (s + 1) k = (∑ i ∈ range (k + 1), etaD s i) / ((k : ℝ) + 1) := by
  have hpad (i : ℕ) (hi : i ∈ range (k + 1)) : etaD s i =
      ∑ j ∈ range (k + 1), (i.choose j : ℝ) * ((-1 : ℝ) ^ j / ((j : ℝ) + 1) ^ s) := by
    unfold etaD
    calc
      _ = ∑ j ∈ range (i+1), (i.choose j : ℝ) * ((-1 : ℝ) ^ j / ((j : ℝ) + 1) ^ s) := by
        apply sum_congr rfl; intro j _; ring
      _ = _ := by
        apply sum_subset
        · intro j hj; simp only [mem_range] at *; omega
        · intro j _ hj; simp only [mem_range, not_lt] at hj
          simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
  rw [sum_congr rfl hpad, sum_comm]
  unfold etaD
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, ← Nat.cast_sum, choose_sum_padded, pow_succ]
  have he : ((k : ℝ) + 1) * (k.choose j : ℝ) =
      ((k+1).choose (j+1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination he

private theorem etaD_zero (k : ℕ) : etaD 0 k = if k = 0 then 1 else 0 := by
  simp only [etaD, pow_zero, div_one]
  exact_mod_cast (Int.alternating_sum_range_choose (n := k))

private theorem etaD_one (k : ℕ) : etaD 1 k = 1 / ((k : ℝ) + 1) := by
  rw [show 1 = 0 + 1 by rfl, etaD_succ]
  simp [etaD_zero]

private theorem etaD_bounds (s k : ℕ) : 0 ≤ etaD s k ∧ etaD s k ≤ 1 := by
  induction s generalizing k with
  | zero => rw [etaD_zero]; split <;> norm_num
  | succ s ih =>
    rw [etaD_succ]
    have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨div_nonneg (sum_nonneg fun i _ => (ih i).1) hp.le, (div_le_iff₀ hp).2 ?_⟩
    calc
      _ ≤ ∑ _ ∈ range (k+1), (1 : ℝ) := sum_le_sum fun i _ => (ih i).2
      _ = 1 * ((k : ℝ) + 1) := by simp

private noncomputable def etaW (k : ℕ) : ℝ := (1/2 : ℝ) ^ (k+1)

private theorem etaW_col (j : ℕ) :
    HasSum (fun k : ℕ => etaW k * (k.choose j : ℝ)) 1 := by
  have hz : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one j hz).mul_right ((1/2 : ℝ)^(j+1))
  have hg' : HasSum (fun k : ℕ => etaW (k+j) * ((k+j).choose j : ℝ)) 1 := by
    have he : (1 / (1 - 1 / 2) ^ (j+1) * (1/2)^(j+1) : ℝ) = 1 := by
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      field_simp
    rw [← he]
    apply hg.congr_fun
    intro k; unfold etaW
    rw [show k+j+1 = k+(j+1) by omega, pow_add]
    ring
  apply (hasSum_nat_add_iff (f := fun k : ℕ => etaW k * (k.choose j : ℝ)) j).1 at hg'
  have hzero : (∑ i ∈ range j, etaW i * (i.choose j : ℝ)) = 0 := by
    apply sum_eq_zero; intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  simpa [hzero] using hg'

private noncomputable def etaA (s j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^s

private theorem etaA_summable {s : ℕ} (hs : 1 < s) : Summable (etaA s) := by
  have h : Summable (fun n : ℕ => 1 / (n:ℝ)^s) := Real.summable_one_div_nat_pow.mpr hs
  change Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^s)
  simpa [Function.comp_def, Nat.cast_add] using
    h.comp_injective (i := fun n : ℕ => n + 1) (by intro x y he; change x+1=y+1 at he; omega)

private theorem etaD_transform {s : ℕ} (hs : 1 < s) :
    ∑' k, etaW k * etaD s k = ∑' j, (-1 : ℝ)^j * etaA s j := by
  let F (p : ℕ × ℕ) := etaW p.2 * (p.2.choose p.1 : ℝ) * ((-1 : ℝ)^p.1 * etaA s p.1)
  let G (p : ℕ × ℕ) := etaW p.2 * (p.2.choose p.1 : ℝ) * etaA s p.1
  have hG (p : ℕ × ℕ) : 0 ≤ G p := by unfold G etaW etaA; positivity
  have cl (j : ℕ) : HasSum (fun k : ℕ => G (j,k)) (etaA s j) := by
    simpa [G] using (etaW_col j).mul_right (etaA s j)
  have sG : Summable G := (summable_prod_of_nonneg hG).2
    ⟨fun j => (cl j).summable, by simpa only [funext fun j => (cl j).tsum_eq] using etaA_summable hs⟩
  have ab (p : ℕ × ℕ) : ‖F p‖ = G p := by
    dsimp [F, G]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by unfold etaW; positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg (by unfold etaA; positivity)]
  have sF : Summable F := Summable.of_norm (by simpa only [ab] using sG)
  have row (k : ℕ) : (∑' j, F (j,k)) = etaW k * etaD s k := by
    rw [tsum_eq_sum (s := range (k+1))]
    · unfold etaD
      rw [mul_sum]
      apply sum_congr rfl; intro i _; dsimp [F, etaA]; ring
    · intro j hj
      simp only [mem_range, not_lt] at hj
      simp [F, Nat.choose_eq_zero_of_lt (by omega : k < j)]
  have col (j : ℕ) : (∑' k, F (j,k)) = (-1 : ℝ)^j * etaA s j := by
    simpa [F] using ((etaW_col j).mul_right ((-1 : ℝ)^j * etaA s j)).tsum_eq
  rw [← show (∑' k, ∑' j, F (j,k)) = (∑' k, etaW k * etaD s k) from tsum_congr row,
    ← show (∑' j, ∑' k, F (j,k)) = (∑' j, (-1 : ℝ)^j * etaA s j) from tsum_congr col]
  exact Summable.tsum_comm (f := fun j k => F (j,k)) sF

private theorem etaD_zeta {s : ℕ} (hs : 1 < s) :
    (∑' k, etaW k * etaD s k) = (1 - (1/2 : ℝ)^(s-1)) * (∑' n : ℕ, 1/(n:ℝ)^s) := by
  rw [etaD_transform hs]
  let f (n : ℕ) := 1 / (n:ℝ)^s
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr hs
  have hsum : (∑' n, f n) = ∑' n, etaA s n := by
    have h := (hf.sum_add_tsum_nat_add 1).symm
    simpa [f, etaA, zero_pow (by omega : s ≠ 0)] using h
  have hscale (n : ℕ) : etaA s (2*n+1) = (1/2 : ℝ)^s * etaA s n := by
    unfold etaA
    rw [show ((2*n+1 : ℕ) : ℝ)+1 = 2*((n:ℝ)+1) by push_cast; ring, mul_pow, div_pow, one_pow]
    ring
  have he : Summable (fun n : ℕ => etaA s (2*n)) :=
    (etaA_summable hs).comp_injective (by intro x y h; omega)
  have ho : HasSum (fun n : ℕ => etaA s (2*n+1)) ((1/2 : ℝ)^s * ∑' n, etaA s n) :=
    ((etaA_summable hs).hasSum.mul_left _).congr_fun hscale
  have ht := (HasSum.even_add_odd (f := etaA s) he.hasSum ho).tsum_eq
  have he' : HasSum (fun n : ℕ => (-1:ℝ)^(2*n) * etaA s (2*n)) (∑' n, etaA s (2*n)) := by
    simpa [pow_mul] using he.hasSum
  have ho' : HasSum (fun n : ℕ => (-1:ℝ)^(2*n+1) * etaA s (2*n+1))
      (- ((1/2 : ℝ)^s * ∑' n, etaA s n)) := by simpa [pow_succ, pow_mul] using ho.neg
  have ht' := (HasSum.even_add_odd (f := fun n : ℕ => (-1:ℝ)^n * etaA s n) he' ho').tsum_eq
  change (∑' j, (-1 : ℝ)^j * etaA s j) = (1 - (1/2 : ℝ)^(s-1)) * ∑' n, f n
  rw [ht', hsum]
  have hz : (1/2 : ℝ)^s = (1/2 : ℝ)^(s-1) * (1/2) := by
    conv_lhs => rw [show s = (s-1)+1 by omega, pow_succ]
  rw [hz] at ht
  rw [hz]
  nlinarith only [ht]

private theorem etaD_tail {s : ℕ} (N : ℕ) :
    let v := ∑ k ∈ range N, etaW k * etaD s k
    v ≤ (∑' k, etaW k * etaD s k) ∧ (∑' k, etaW k * etaD s k) ≤ v + (1/2 : ℝ)^N := by
  dsimp
  have hw : HasSum etaW 1 := by
    simpa using etaW_col 0
  have hwshift : HasSum (fun k : ℕ => etaW (k+N)) ((1/2 : ℝ)^N) := by
    rw [← one_mul ((1/2 : ℝ)^N)]
    apply (hw.mul_right ((1/2 : ℝ)^N)).congr_fun
    intro k; unfold etaW; rw [show k+N+1 = (k+1)+N by omega, pow_add]
  have hpos (k : ℕ) : 0 ≤ etaW k * etaD s k := by exact mul_nonneg (by unfold etaW; positivity) (etaD_bounds s k).1
  have hle (k : ℕ) : etaW k * etaD s k ≤ etaW k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (etaD_bounds s k).2 (by unfold etaW; positivity : 0 ≤ etaW k)
  have hS := Summable.of_nonneg_of_le hpos hle hw.summable
  have hSs : Summable (fun k : ℕ => etaW (k+N) * etaD s (k+N)) :=
    hS.comp_injective (i := fun k : ℕ => k+N) (by intro x y he; change x+N=y+N at he; omega)
  rw [← hS.sum_add_tsum_nat_add N]
  constructor
  · have hh : 0 ≤ ∑' k : ℕ, etaW (k+N) * etaD s (k+N) := tsum_nonneg fun k => hpos (k+N)
    linarith only [hh]
  · linarith only [hSs.tsum_le_tsum (fun k => hle (k+N)) hwshift.summable, hwshift.tsum_eq]

private def fpScale : ℕ := 10^128
private def fpTerms : ℕ := 384
private abbrev FP := ℕ × ℕ
private def fpCeil (a b : ℕ) : ℕ := (a+b-1)/b
private def fpEnclose (a b : ℕ) : FP := (fpScale*a/b, fpCeil (fpScale*a) b)
private def fpOne : FP := (fpScale, fpScale)
private def fpMul (x y : FP) : FP :=
  (x.1*y.1/fpScale, fpCeil (x.2*y.2) fpScale)
private def fpInv (x : FP) : FP :=
  (fpScale^2/x.2, fpCeil (fpScale^2) x.1)
private def fpPow (x : FP) : ℕ → FP
  | 0 => fpOne
  | n+1 => fpMul (if (n+1)%2 = 1 then x else fpOne)
      (fpPow (fpMul x x) ((n+1)/2))
termination_by n => n
decreasing_by omega
private def fpZPow (x : FP) (n : ℤ) : FP :=
  match n with
  | .ofNat n => fpPow x n
  | .negSucc n => fpPow (fpInv x) (n+1)
private def fpStart : List FP := (List.range fpTerms).map (fun k => fpEnclose 1 (k+1))
private def fpAvg (k : ℕ) (acc : FP) : List FP → List FP
  | [] => []
  | x :: xs =>
    let next : FP := (acc.1+x.1, acc.2+x.2)
    (next.1/(k+1), fpCeil next.2 (k+1)) :: fpAvg (k+1) next xs
private def fpEta : List FP → FP
  | [] => (0,0)
  | x :: xs =>
    let rest := fpEta xs
    ((x.1+rest.1)/2, fpCeil (x.2+rest.2) 2)
private def fpPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
private def fpPart (s : ℕ) : FP := fpPrimes.foldl (fun x p =>
  let q := p^s
  fpMul x (fpEnclose (q-1) q)) fpOne
private def fpInit : FP := fpPrimes.foldl (fun x p =>
  let q := (p-1)^2*(p+1)
  fpMul x (fpEnclose (q+p) q)) fpOne
private def fpWeighted (s : ℕ) (ds : List FP) : FP :=
  let e := fpEta ds
  let e' : FP := (e.1, e.2 + fpCeil fpScale (2^fpTerms))
  let c := 2^(s-1)
  fpMul (fpMul e' (fpEnclose c (c-1))) (fpPart s)
private def fpSteps (s : ℕ) (ds : List FP) (acc : FP) : List ℤ → Option FP
  | [] => some acc
  | e :: es =>
    let next := fpAvg 0 (0,0) ds
    if e = 0 then fpSteps (s+1) next acc es
    else
      let factor := fpWeighted s next
      if 0 < factor.1 then fpSteps (s+1) next (fpMul acc (fpZPow factor e)) es
      else none
private def fpExp : List ℤ := [1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
private def fpResult : Option FP := fpSteps 2 fpStart fpInit fpExp
private def fpTarget : ℕ := 22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625
private def fpGoal (p : Option FP) : Bool :=
  match p with
  | none => false
  | some p => decide ((fpTarget-1)*10^28 ≤ p.1 ∧ p.2 ≤ (fpTarget+1)*10^28)
private def fpB (p : FP) (x : ℝ) : Prop := (p.1 : ℝ) ≤ (fpScale : ℝ)*x ∧ (fpScale : ℝ)*x ≤ p.2

private theorem fpSpos : (0 : ℝ) < fpScale := by norm_num [fpScale]

private theorem fp_nonneg {p : FP} {x : ℝ} (h : fpB p x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg p.1).trans h.1) fpSpos

private theorem fp_div_lo (a b : ℕ) : (a/b)*b ≤ a := Nat.div_mul_le_self a b

private theorem fp_div_hi (a b : ℕ) (hb : 0 < b) : a ≤ fpCeil a b*b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  rw [mul_comm b] at h
  unfold fpCeil
  omega

private theorem fp_enclose (a b : ℕ) (hb : 0 < b) : fpB (fpEnclose a b) ((a:ℝ)/b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · change ((fpScale*a/b : ℕ) : ℝ) ≤ (fpScale : ℝ)*((a:ℝ)/b)
    rw [← mul_div_assoc, le_div_iff₀ hb', ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast fp_div_lo (fpScale*a) b
  · change (fpScale:ℝ)*((a:ℝ)/b) ≤ (fpCeil (fpScale*a) b : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ hb', ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast fp_div_hi (fpScale*a) b hb

private theorem fp_one : fpB fpOne 1 := by simp [fpB, fpOne]
private theorem fp_zero : fpB (0,0) 0 := by simp [fpB]

private theorem fp_add {p q : FP} {x y : ℝ} (hp : fpB p x) (hq : fpB q y) :
    fpB (p.1+q.1,p.2+q.2) (x+y) := by
  rw [fpB] at *
  simp only [Nat.cast_add, mul_add]
  exact ⟨add_le_add hp.1 hq.1, add_le_add hp.2 hq.2⟩

private theorem fp_div_nat {p : FP} {x : ℝ} (hp : fpB p x) {d : ℕ} (hd : 0 < d) :
    fpB (p.1/d, fpCeil p.2 d) (x/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · change ((p.1/d : ℕ):ℝ) ≤ (fpScale : ℝ)*(x/d)
    rw [← mul_div_assoc, le_div_iff₀ hd', ← Nat.cast_mul]
    exact (by exact_mod_cast fp_div_lo p.1 d : ((p.1/d*d : ℕ):ℝ) ≤ p.1).trans hp.1
  · change (fpScale:ℝ)*(x/d) ≤ (fpCeil p.2 d : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ hd', ← Nat.cast_mul]
    exact hp.2.trans (by exact_mod_cast fp_div_hi p.2 d hd)

private theorem fp_mul {p q : FP} {x y : ℝ} (hp : fpB p x) (hq : fpB q y) :
    fpB (fpMul p q) (x*y) := by
  have hN : 0 < fpScale := by exact_mod_cast fpSpos
  have hL : (p.1 : ℝ)*q.1 ≤ ((fpScale:ℝ)*x)*((fpScale:ℝ)*y) :=
    mul_le_mul hp.1 hq.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hp.1)
  have hU : ((fpScale:ℝ)*x)*((fpScale:ℝ)*y) ≤ (p.2 : ℝ)*q.2 :=
    mul_le_mul hp.2 hq.2 ((Nat.cast_nonneg _).trans hq.1) (Nat.cast_nonneg _)
  constructor
  · apply (le_of_mul_le_mul_right ?_ fpSpos)
    change ((p.1*q.1/fpScale : ℕ):ℝ)*fpScale ≤ _
    rw [← Nat.cast_mul]
    calc
      _ ≤ ((p.1*q.1:ℕ):ℝ) := by exact_mod_cast fp_div_lo (p.1*q.1) fpScale
      _ ≤ _ := by push_cast; convert hL using 1 <;> ring
  · apply (le_of_mul_le_mul_right ?_ fpSpos)
    change _ ≤ (fpCeil (p.2*q.2) fpScale : ℝ)*fpScale
    rw [← Nat.cast_mul]
    calc
      _ ≤ ((p.2*q.2:ℕ):ℝ) := by push_cast; convert hU using 1 <;> ring
      _ ≤ _ := by exact_mod_cast fp_div_hi (p.2*q.2) fpScale hN

private theorem fp_inv {p : FP} {x : ℝ} (hp : fpB p x) (hl : 0 < p.1) : fpB (fpInv p) x⁻¹ := by
  have hL : (0:ℝ) < p.1 := by exact_mod_cast hl
  have hX : (0:ℝ) < x := pos_of_mul_pos_right (hL.trans_le hp.1) fpSpos.le
  have hU : (0:ℝ) < p.2 := (hL.trans_le hp.1).trans_le hp.2
  have hU' : 0 < p.2 := by exact_mod_cast hU
  have eq : (fpScale:ℝ)^2 / ((fpScale:ℝ)*x) = (fpScale:ℝ)*x⁻¹ := by
    field_simp [fpSpos.ne', hX.ne']
  have hL' := (fp_enclose (fpScale^2) p.2 hU').1
  have hU'' := (fp_enclose (fpScale^2) p.1 hl).2
  constructor
  · change ((fpScale^2/p.2 : ℕ):ℝ) ≤ _
    have hb : (0:ℝ) < (fpScale:ℝ)*x := mul_pos fpSpos hX
    calc
      _ ≤ (fpScale:ℝ)^2 / p.2 := by
        rw [fpEnclose] at hL'
        change (((fpScale*(fpScale^2)/p.2 : ℕ)):ℝ) ≤ _ at hL'
        clear hL'
        apply (le_div_iff₀ hU).2
        rw [← Nat.cast_mul, ← Nat.cast_pow]
        exact_mod_cast fp_div_lo (fpScale^2) p.2
      _ ≤ (fpScale:ℝ)^2 / ((fpScale:ℝ)*x) := div_le_div_of_nonneg_left (sq_nonneg _) hb hp.2
      _ = _ := eq
  · change _ ≤ (fpCeil (fpScale^2) p.1 : ℝ)
    rw [← eq]
    calc
      _ ≤ (fpScale:ℝ)^2 / p.1 := div_le_div_of_nonneg_left (sq_nonneg _) hL hp.1
      _ ≤ _ := by
        apply (div_le_iff₀ hL).2
        rw [← Nat.cast_mul, ← Nat.cast_pow]
        exact_mod_cast fp_div_hi (fpScale^2) p.1 hl

private theorem fp_pow {p : FP} {x : ℝ} (hp : fpB p x) (n : ℕ) : fpB (fpPow p n) (x^n) := by
  induction n using Nat.strong_induction_on generalizing p x with
  | h n ih =>
    cases n with
    | zero => simpa [fpPow] using fp_one
    | succ n =>
      rw [fpPow]
      have hrem : (n+1)%2 < 2 := Nat.mod_lt _ (by decide)
      have he := Nat.mod_add_div (n+1) 2
      have hd : (n+1)/2 < n+1 := Nat.div_lt_self (by omega) (by decide)
      have hodd : fpB (if (n+1)%2=1 then p else fpOne) (x^((n+1)%2)) := by
        split
        · rename_i h; simpa [h] using hp
        · rename_i h
          have hz : (n+1)%2=0 := by omega
          simpa [hz] using fp_one
      have hrest := ih ((n+1)/2) hd (fp_mul hp hp)
      have hr := fp_mul hodd hrest
      rw [← pow_two, ← pow_mul, ← pow_add, he] at hr
      exact hr

private theorem fp_zpow {p : FP} {x : ℝ} (hp : fpB p x) (hl : 0 < p.1) (n : ℤ) :
    fpB (fpZPow p n) (x^n) := by
  cases n with
  | ofNat n => simpa [fpZPow] using fp_pow hp n
  | negSucc n => simpa [fpZPow, inv_pow] using fp_pow (fp_inv hp hl) (n+1)
private def fpRow (ds : List FP) (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < ds.length), fpB ds[i] (f (k+i))

private theorem fpAvg_len (xs : List FP) (k : ℕ) (a : FP) : (fpAvg k a xs).length = xs.length := by
  induction xs generalizing k a with
  | nil => rfl
  | cons x xs ih => simp [fpAvg, ih]

private theorem fp_avg {f g : ℕ → ℝ} (hg : ∀ k, g k = (∑ i ∈ range (k+1), f i) / ((k:ℝ)+1))
    {xs : List FP} {k : ℕ} {a : FP} (ha : fpB a (∑ i ∈ range k, f i)) (hx : fpRow xs k f) :
    fpRow (fpAvg k a xs) k g := by
  induction xs generalizing k a with
  | nil => intro i hi; simp [fpAvg] at hi
  | cons x xs ih =>
    have hb : fpB (a.1+x.1,a.2+x.2) (∑ i ∈ range (k+1), f i) := by
      rw [sum_range_succ]
      apply fp_add ha
      exact hx 0 (by simp)
    have ht : fpRow xs (k+1) f := by
      intro i hi
      have hh := hx (i+1) (by simp; omega)
      rw [show k+1+i = k+(i+1) by omega]
      exact hh
    intro i hi
    cases i with
    | zero =>
      simpa only [fpAvg, List.getElem_cons_zero, Nat.add_zero, hg, Nat.cast_add, Nat.cast_one] using
        fp_div_nat hb (d := k+1) (by omega)
    | succ i =>
      have hi' : i < (fpAvg (k+1) (a.1+x.1,a.2+x.2) xs).length := by simpa [fpAvg] using hi
      have ht' := ih hb ht i hi'
      change fpB (fpAvg (k+1) (a.1+x.1,a.2+x.2) xs)[i] (g (k+(i+1)))
      rw [show k+(i+1) = k+1+i by omega]
      exact ht'

private theorem fp_start : fpRow fpStart 0 (etaD 1) := by
  intro i hi
  simpa only [fpStart, List.getElem_map, List.getElem_range, Nat.zero_add, etaD_one, Nat.cast_add, Nat.cast_one, Nat.cast_one] using
    fp_enclose 1 (i+1) (Nat.succ_pos i)

private theorem fp_eta {f : ℕ → ℝ} {k : ℕ} {ds : List FP} (h : fpRow ds k f) :
    fpB (fpEta ds) (∑ i ∈ range ds.length, etaW i * f (k+i)) := by
  induction ds generalizing k with
  | nil => simpa [fpEta] using fp_zero
  | cons x xs ih =>
    have hx : fpB x (f k) := h 0 (by simp)
    have hxs : fpRow xs (k+1) f := by
      intro i hi
      rw [show k+1+i = k+(i+1) by omega]
      exact h (i+1) (by simp; omega)
    have hed := fp_div_nat (fp_add hx (ih hxs)) (d := 2) (by decide)
    convert hed using 1
    · simp [fpEta]
    · rw [List.length_cons, sum_range_succ']
      simp only [Nat.cast_ofNat, add_div, etaW, pow_succ, pow_zero, one_mul, sum_div, Nat.add_zero]
      rw [add_comm]
      congr 1
      · ring
      · apply sum_congr rfl
        intro i _
        rw [show k+(i+1) = k+1+i by omega]
        ring

private theorem fp_eta_total {s : ℕ} {ds : List FP} (hl : ds.length = fpTerms)
    (hr : fpRow ds 0 (etaD s)) :
    fpB ((fpEta ds).1, (fpEta ds).2 + fpCeil fpScale (2^fpTerms)) (∑' k, etaW k * etaD s k) := by
  have h := fp_eta hr
  simp only [Nat.zero_add, hl] at h
  have ht := etaD_tail (s := s) fpTerms
  have hs : (fpScale:ℝ)*(1/2)^fpTerms ≤ fpCeil fpScale (2^fpTerms) := by
    simpa [fpEnclose, div_pow] using (fp_enclose 1 (2^fpTerms) (by positivity)).2
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_left ht.1 fpSpos.le), ?_⟩
  change _ ≤ (((fpEta ds).2 + fpCeil fpScale (2^fpTerms) : ℕ) : ℝ)
  push_cast
  have hu := mul_le_mul_of_nonneg_left ht.2 fpSpos.le
  rw [mul_add] at hu
  exact hu.trans (add_le_add h.2 hs)

private theorem fp_fold {ι : Type} {xs : List ι} {op : ι → FP} {f : ι → ℝ} {acc : FP} {a : ℝ}
    (ha : fpB acc a) (hs : ∀ i ∈ xs, fpB (op i) (f i)) :
    fpB (xs.foldl (fun x i => fpMul x (op i)) acc) (a*(xs.map f).prod) := by
  induction xs generalizing acc a with
  | nil => simpa using ha
  | cons i xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (fp_mul ha (hs i (by simp))) (fun j hj => hs j (by simp [hj]))

private theorem fp_small_primes : fpPrimes.toFinset = Nat.primesBelow 128 := by decide +kernel
private theorem fp_small_nodup : fpPrimes.Nodup := by decide +kernel

private theorem fp_part (s : ℕ) : fpB (fpPart s)
    (∏ p ∈ Nat.primesBelow 128, (1 - 1 / (p:ℝ)^s)) := by
  rw [← fp_small_primes, List.prod_toFinset _ fp_small_nodup]
  unfold fpPart
  simpa only [one_mul] using fp_fold (a := 1) fp_one (f := fun p : ℕ => 1 - 1/(p:ℝ)^s) (by
    intro p hp
    have hp' : p.Prime := by
      have hh : p ∈ fpPrimes.toFinset := List.mem_toFinset.mpr hp
      rw [fp_small_primes] at hh
      exact (Nat.mem_primesBelow.mp hh).2
    have hn : 0 < p^s := pow_pos hp'.pos _
    have hr : (0:ℝ) < (p:ℝ)^s := by exact_mod_cast hn
    have h := fp_enclose (p^s-1) (p^s) hn
    simp only [Nat.cast_sub (by omega : 1 ≤ p^s), Nat.cast_pow, Nat.cast_one, sub_div, div_self hr.ne'] at h
    exact h)

private theorem fp_init : fpB fpInit
    (∏ p ∈ Nat.primesBelow 128, (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))) := by
  rw [← fp_small_primes, List.prod_toFinset _ fp_small_nodup]
  unfold fpInit
  simpa only [one_mul] using fp_fold (a := 1) fp_one (f := fun p : ℕ => 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))) (by
    intro p hp
    have hp' : p.Prime := by
      have hh : p ∈ fpPrimes.toFinset := List.mem_toFinset.mpr hp
      rw [fp_small_primes] at hh
      exact (Nat.mem_primesBelow.mp hh).2
    let q := (p-1)^2*(p+1)
    have hq : 0 < q := by dsimp [q]; exact Nat.mul_pos (pow_pos (by have := hp'.two_le; omega) _) (by omega)
    have h := fp_enclose (q+p) q hq
    have qr : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Nat.cast_add, add_div, div_self qr] at h
    dsimp [q] at h
    push_cast [Nat.cast_sub hp'.one_lt.le] at h
    exact h)

private noncomputable def zFactor (s : ℕ) : ℝ :=
    (∑' n:ℕ, 1/(n:ℝ)^s) * ∏ p ∈ Nat.primesBelow 128, (1 - 1/(p:ℝ)^s)

private theorem fp_weighted {s : ℕ} {ds : List FP} (hs : 2 ≤ s) (hl : ds.length = fpTerms)
    (hr : fpRow ds 0 (etaD s)) : fpB (fpWeighted s ds) (zFactor s) := by
  have ht := fp_eta_total hl hr
  rw [etaD_zeta (by omega : 1 < s)] at ht
  have hc : 1 < 2^(s-1) := Nat.one_lt_pow (by omega) (by decide)
  have he := fp_enclose (2^(s-1)) (2^(s-1)-1) (by omega)
  have hr' : (1:ℝ) < (2:ℝ)^(s-1) := by exact_mod_cast hc
  simp only [Nat.cast_sub (by omega : 1 ≤ 2^(s-1)), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at he
  have heq : (1-(1/2:ℝ)^(s-1)) * ((2:ℝ)^(s-1)/((2:ℝ)^(s-1)-1)) = 1 := by
    rw [div_pow, one_pow]
    field_simp [show (2:ℝ)^(s-1)-1 ≠ 0 by linarith]
  have hm := fp_mul (fp_mul ht he) (fp_part s)
  unfold fpWeighted zFactor
  convert hm using 1
  rw [mul_right_comm (1-(1/2:ℝ)^(s-1)), heq, one_mul]

private noncomputable def listZ (s : ℕ) : List ℤ → ℝ
  | [] => 1
  | e :: es => (zFactor s)^e * listZ (s+1) es

private theorem fp_steps {s : ℕ} {ds : List FP} {acc p : FP} {a : ℝ} {es : List ℤ}
    (hs : 2 ≤ s) (hl : ds.length = fpTerms) (hr : fpRow ds 0 (etaD (s-1)))
    (ha : fpB acc a) (ho : fpSteps s ds acc es = some p) : fpB p (a*listZ s es) := by
  induction es generalizing s ds acc a with
  | nil =>
    change some acc = some p at ho
    cases Option.some.inj ho
    simpa [listZ] using ha
  | cons e es ih =>
    let next := fpAvg 0 (0,0) ds
    have hn : next.length = fpTerms := (fpAvg_len ds 0 (0,0)).trans hl
    have hrow : fpRow next 0 (etaD s) := by
      apply fp_avg (f := etaD (s-1)) _ (by simpa using fp_zero) hr
      intro k
      conv_lhs => rw [show s = (s-1)+1 by omega, etaD_succ]
    have hrow' : fpRow next 0 (etaD ((s+1)-1)) := by simpa using hrow
    change (if e = 0 then fpSteps (s+1) next acc es else
      if 0 < (fpWeighted s next).1 then fpSteps (s+1) next (fpMul acc (fpZPow (fpWeighted s next) e)) es else none) = some p at ho
    split at ho
    · rename_i h
      simpa [listZ, h] using ih (by omega) hn hrow' ha ho
    · split at ho
      · rename_i h
        have hprod := fp_mul ha (fp_zpow (fp_weighted hs hn hrow) h e)
        simpa [listZ, mul_assoc] using ih (by omega) hn hrow' hprod ho
      · contradiction

private theorem listZ_range (s : ℕ) (es : List ℤ) :
    listZ s es = ∏ j ∈ range es.length, (zFactor (s+j))^(es[j]?.getD 0) := by
  induction es generalizing s with
  | nil => simp [listZ]
  | cons e es ih =>
    rw [List.length_cons, prod_range_succ', listZ, ih]
    simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero, List.getElem?_cons_succ]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show s+(j+1) = s+1+j by omega]
private theorem listZ_interval : listZ 2 fpExp =
    ∏ s ∈ Icc 2 80, (zFactor s)^((0::0::fpExp)[s]?.getD 0) := by
  rw [listZ_range]
  let shift : ℕ ↪ ℕ := ⟨fun j => 2+j, by intro x y he; change 2+x=2+y at he; omega⟩
  have he : (range fpExp.length).map shift = Icc 2 80 := by
    ext s
    simp only [mem_map, mem_range, mem_Icc]
    change (∃ j : ℕ, j < 79 ∧ 2+j=s) ↔ 2 ≤ s ∧ s ≤ 80
    constructor
    · rintro ⟨j,hj,h⟩; omega
    · intro h; exact ⟨s-2, by omega, by omega⟩
  rw [← he, prod_map]
  apply prod_congr rfl
  intro j _
  change (zFactor (2+j))^(fpExp[j]?.getD 0) = (zFactor (2+j))^((0::0::fpExp)[2+j]?.getD 0)
  congr 1
  rw [show 2+j = j+1+1 by omega]
  rfl

private noncomputable def lowerProd : ℝ :=
    ∏ p ∈ Nat.primesBelow 128, (1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fp_checked : fpGoal fpResult = true := by decide +kernel

private theorem fp_decimal : |lowerProd * listZ 2 fpExp - (fpTarget:ℝ)/10^100| ≤ 1/10^100 := by
  have h := fp_checked
  cases hr : fpResult with
  | none => rw [hr] at h; contradiction
  | some p =>
    rw [hr] at h
    have hb : (fpTarget-1)*10^28 ≤ p.1 ∧ p.2 ≤ (fpTarget+1)*10^28 := of_decide_eq_true h
    have hencl : fpB p (lowerProd * listZ 2 fpExp) :=
      fp_steps (by decide) (by simp [fpStart]) fp_start fp_init hr
    have hlo := (show (((fpTarget-1)*10^28:ℕ):ℝ) ≤ p.1 by exact_mod_cast hb.1).trans hencl.1
    have hhi := hencl.2.trans (show (p.2:ℝ) ≤ (((fpTarget+1)*10^28:ℕ):ℝ) by exact_mod_cast hb.2)
    have helo : (((fpTarget-1)*10^28:ℕ):ℝ) / fpScale = (fpTarget:ℝ)/10^100 - 1/10^100 := by
      norm_num [fpTarget, fpScale]
    have hehi : (((fpTarget+1)*10^28:ℕ):ℝ) / fpScale = (fpTarget:ℝ)/10^100 + 1/10^100 := by
      norm_num [fpTarget, fpScale]
    have hl : (((fpTarget-1)*10^28:ℕ):ℝ) / fpScale ≤ lowerProd * listZ 2 fpExp :=
      (div_le_iff₀ fpSpos).2 (by rw [mul_comm _ (fpScale:ℝ)]; exact hlo)
    have hu : lowerProd * listZ 2 fpExp ≤ (((fpTarget+1)*10^28:ℕ):ℝ) / fpScale :=
      (le_div_iff₀ fpSpos).2 (by rw [mul_comm _ (fpScale:ℝ)]; exact hhi)
    rw [helo] at hl
    rw [hehi] at hu
    rw [abs_le]
    constructor <;> linarith

private theorem fp_final :
    |lowerProd * (∏ s ∈ Icc 2 80, (zFactor s)^((0::0::fpExp)[s]?.getD 0)) - (fpTarget:ℝ)/10^100| ≤ 1/10^100 := by
  rw [← listZ_interval]
  exact fp_decimal

set_option maxHeartbeats 250000 in
theorem OMA.solution : OMA.R_oeis_a335319_R1.H2 := by
  exact fp_final
