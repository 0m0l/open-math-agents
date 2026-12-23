import OMAStatements.S_mo_48724
import Mathlib
open OMA.S_mo_48724 Set Real Filter
private noncomputable def G (s t : ℝ) := -π^2*s + min |π^2*s| |sin (π*t)|
private lemma scaleLip (c : ℝ) : LipschitzWith ⟨|c|, abs_nonneg _⟩ (fun x : ℝ => c*x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (c*x) (c*y) ≤ |c| * dist x y
  simp [Real.dist_eq, ← mul_sub, abs_mul]
private lemma absLip : LipschitzWith 1 (fun x : ℝ => |x|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
private lemma lipG : ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ => G p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine ⟨_, (((scaleLip (-π^2)).comp LipschitzWith.prod_fst).add ((absLip.comp ((scaleLip (π^2)).comp LipschitzWith.prod_fst)).min (absLip.comp (Real.lipschitzWith_sin.comp ((scaleLip π).comp LipschitzWith.prod_snd))))).lipschitzOnWith⟩
private lemma zeroG : IsSolution G 0 0 (fun _ => 0) := by
  refine ⟨rfl,rfl,fun _ => 0, fun x hx => ⟨?_,?_⟩⟩ <;> simpa [G, abs_nonneg] using (hasDerivWithinAt_const x (Icc (0:ℝ) 1) (0:ℝ))
private lemma uniqG (z : ℝ → ℝ) (hz : IsSolution G 0 0 z) : EqOn z (fun _ => 0) (Icc 0 1) := by
  obtain ⟨z0,z1,v,hv⟩ := hz
  let D := Icc (0:ℝ) 1
  let W := fun x => v x * sin (π*x) - z x * (π*cos (π*x))
  let P := fun x => min |π^2*z x| |sin (π*x)| * sin (π*x)
  have der (x) (hx : x ∈ D) : HasDerivWithinAt W (P x) D x := by
    have d := (hasDerivAt_id x).const_mul π
    have s := ((Real.hasDerivAt_sin _).comp x d).hasDerivWithinAt (s := D)
    have c := (((Real.hasDerivAt_cos _).comp x d).const_mul π).hasDerivWithinAt (s := D)
    obtain ⟨a,b⟩ := hv x hx
    convert (b.mul s).sub (a.mul c) using 1 <;> try rfl
    all_goals dsimp [P,G] <;> ring
  have mono : MonotoneOn W D := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (fun x hx => (der x hx).continuousWithinAt) (fun x hx => (der x (interior_subset hx)).mono interior_subset)
    intro x hx
    obtain ⟨h0,h1⟩ := interior_subset hx
    apply mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _))
    apply sin_nonneg_of_mem_Icc
    exact ⟨mul_nonneg pi_pos.le h0, by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr h1)]⟩
  have eqW (x) (hx : x ∈ D) : W x = 0 := by
    have a := mono (show 0 ∈ D by simp [D]) hx hx.1
    have b := mono hx (show 1 ∈ D by simp [D]) hx.2
    exact le_antisymm (by simpa [W,z1] using b) (by simpa [W,z0] using a)
  intro x hx
  by_cases a : x = 0
  · simpa [a] using z0
  by_cases b : x = 1
  · simpa [b] using z1
  have s : 0 < sin (π*x) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne hx.1 (Ne.symm a))) (by nlinarith [mul_pos pi_pos (sub_pos.mpr (lt_of_le_of_ne hx.2 b))])
  have d := (hasDerivWithinAt_const x D (0:ℝ)).congr eqW (eqW x hx)
  have e := (der x hx).derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) x hx)
  rw [d.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) x hx)] at e
  change z x = 0
  by_contra h
  exact (ne_of_gt (mul_pos (lt_min (abs_pos.mpr (mul_ne_zero (pow_ne_zero _ pi_ne_zero) h)) (abs_pos.mpr s.ne')) s)) e.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro h
  specialize h G lipG 0 0 _ zeroG uniqG
  let m (n : ℕ) : ℝ := n+1
  let q (n : ℕ) := π / m n
  let D (n : ℕ) := π^2 - (2*m n*sin (q n/2))^2
  let u (n i : ℕ) := sin (q n * i) / D n
  have mp (n) : 0 < m n := by dsimp [m]; positivity
  have qm (n) : q n*m n = π := div_mul_cancel₀ _ (mp n).ne'
  have dp (n) : 0 < D n := by
    have qp : 0 < q n := div_pos pi_pos (mp n)
    have k : q n/2 < π := by dsimp [q,m]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have s := sin_pos_of_pos_of_lt_pi (half_pos qp) k
    have b := mul_lt_mul_of_pos_left (sin_lt (half_pos qp)) (mul_pos (by norm_num : (0:ℝ)<2) (mp n))
    have c : 2*m n*sin (q n/2) < π := by linarith [qm n]
    exact sub_pos.mpr (pow_lt_pow_left₀ c (mul_nonneg (mul_nonneg (by norm_num) (mp n).le) s.le) (by decide))
  have du (n) : D n ≤ π^2 := sub_le_self _ (sq_nonneg _)
  have disc (n) : IsDiscreteSolution G 0 0 n (u n) := by
    refine ⟨by simp [u], ?_, ?_⟩
    · change sin (q n * ((n+1 : ℕ):ℝ)) / D n = 0
      push_cast
      change sin (q n * m n) / D n = 0
      simp [qm]
    intro i hi hin
    have hi' : (i:ℝ) ≤ m n := by dsimp [m]; exact_mod_cast hin.le
    have sn : 0 ≤ sin (q n*i) := sin_nonneg_of_mem_Icc ⟨mul_nonneg (div_pos pi_pos (mp n)).le (Nat.cast_nonneg _), (mul_le_mul_of_nonneg_left hi' (div_pos pi_pos (mp n)).le).trans_eq (qm n)⟩
    have eqs : π*((i:ℝ)/m n) = q n*i := by dsimp [q]; ring
    have sat : sin (q n*i) ≤ π^2 * (sin (q n*i)/D n) := by rw [← mul_div_assoc, le_div_iff₀ (dp n)]; nlinarith [mul_le_mul_of_nonneg_left (du n) sn]
    change sin (q n * ((i+1:ℕ):ℝ))/D n - 2*(sin (q n*i)/D n) + sin (q n*((i-1:ℕ):ℝ))/D n = (1/m n)^2 * G (sin (q n*i)/D n) (i/m n)
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, mul_add, mul_sub, mul_one, sin_add, sin_sub]
    simp only [G, eqs, abs_of_nonneg sn, abs_of_nonneg (sn.trans sat), min_eq_right sat]
    have co := cos_two_mul (q n/2)
    rw [show 2*(q n/2) = q n by ring] at co
    have de : D n = π^2 - (2*m n*sin (q n/2))^2 := rfl
    have rel : 2*(m n)^2*(cos (q n)-1) = D n - π^2 := by rw [co,de]; have := sin_sq_add_cos_sq (q n/2); linear_combination 4*(m n)^2*this
    field_simp [(dp n).ne', (mp n).ne']
    linear_combination sin (q n*i)*rel
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (h u disc) (1/π^2) (by positivity)
  let n := 2*N+1
  have hlt := hN n (by dsimp [n]; omega)
  have lower := Finset.le_sup' (s := Finset.range (n+2)) (fun i : ℕ => |(0:ℝ)-u n i|) (b := N+1) (by simp [n]; omega)
  change |0-u n (N+1)| ≤ maxError (fun _ => 0) n (u n) at lower
  have mid : q n*((N+1:ℕ):ℝ) = π/2 := by dsimp [q,m,n]; push_cast; field_simp; ring
  rw [show u n (N+1) = 1/D n by unfold u; rw [mid,sin_pi_div_two], zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr (dp n))] at lower
  rw [Real.dist_eq, sub_zero] at hlt
  have bound := one_div_le_one_div_of_le (dp n) (du n)
  linarith [le_abs_self (maxError (fun _ => 0) n (u n))]
