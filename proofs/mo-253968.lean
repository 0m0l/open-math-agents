import OMAStatements.S_mo_253968

open Finset

namespace OMA.S_mo_253968

noncomputable section

private def representative (x : Circle) : ℝ :=
  AddCircle.equivIco (1 : ℝ) 0 x

private theorem representative_measurable : Measurable representative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private theorem project_representative (x : Circle) : project (representative x) = x :=
  AddCircle.coe_equivIco

private theorem representative_of_interval {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    representative (project x) = x :=
  AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hx)

private theorem project_measurable : Measurable project :=
  AddCircle.measurable_mk'

private theorem project_eq_zero_iff (x : ℝ) :
    project x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  change (x : Circle) = 0 ↔ _
  simpa [zsmul_eq_mul, eq_comm] using (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := x))

private theorem project_mul_eq_zero {x y : ℝ} (hx : project x = 0) (hy : project y = 0) :
    project (x * y) = 0 := by
  obtain ⟨m, rfl⟩ := (project_eq_zero_iff x).mp hx
  obtain ⟨n, rfl⟩ := (project_eq_zero_iff y).mp hy
  exact (project_eq_zero_iff _).mpr ⟨m * n, by push_cast; rfl⟩

private def carry (x y : Circle) : ℝ :=
  representative x + representative y - representative (x + y)

private theorem project_carry (x y : Circle) : project (carry x y) = 0 := by
  simp [carry, project_representative]

/-- The circle character cupped with the integer carry of its real-valued lift. -/
private def omega (x y z : Circle) : Circle :=
  project (representative x * carry y z)

private theorem omega_borel : BorelThree omega := by
  have hy := representative_measurable.comp
    (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : Circle × Circle × Circle → _)))
  have hz := representative_measurable.comp
    (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : Circle × Circle × Circle → _)))
  exact project_measurable.comp ((representative_measurable.comp measurable_fst).mul
    ((hy.add hz).sub (representative_measurable.comp
      ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))))

private theorem omega_cocycle : IsThreeCocycle omega := by
  intro x y z t
  unfold omega
  simp only [← map_sub, ← map_add]
  have h : representative y * carry z t - representative (x + y) * carry z t +
      representative x * carry (y + z) t - representative x * carry y (z + t) +
      representative x * carry y z = carry x y * carry z t := by
    simp only [carry, add_assoc]
    ring
  rw [h]
  exact project_mul_eq_zero (project_carry x y) (project_carry z t)

private def primitive (x y : ℝ) : Circle :=
  project (x * (y - representative (project y)))

private theorem primitive_borel : BorelTwo primitive :=
  project_measurable.comp (measurable_fst.mul (measurable_snd.sub
    (representative_measurable.comp (project_measurable.comp measurable_snd))))

private theorem primitive_identity (x y z : ℝ) :
    omega (project x) (project y) (project z) = deltaTwo primitive x y z := by
  unfold deltaTwo primitive omega
  simp only [← map_add, ← map_sub]
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  have h : representative (project x) * carry (project y) (project z) -
      (y * (z - representative (project z)) -
        (x + y) * (z - representative (project z)) +
        x * (y + z - representative (project (y + z))) -
        x * (y - representative (project y))) =
      (representative (project x) - x) * carry (project y) (project z) := by
    simp only [carry, map_add]
    ring
  rw [h]
  exact project_mul_eq_zero (by simp [project_representative])
    (project_carry (project y) (project z))

private theorem shift_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) :
    (∑ j ∈ range n, f (j + 1)) - (∑ j ∈ range n, f j) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    calc
      _ = ((∑ j ∈ range n, f (j + 1)) - (∑ j ∈ range n, f j)) + f (n + 1) - f n := by
        abel
      _ = _ := by rw [ih]; abel

private theorem rotate_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) {n : ℕ}
    (h : f n = f 0) : (∑ j ∈ range n, f (j + 1)) = ∑ j ∈ range n, f j := by
  apply eq_of_sub_eq_zero
  rw [shift_sum, h, sub_self]

private def evaluation (n : ℕ) (a : Circle) (w : Circle → Circle → Circle → Circle)
    (x : Circle) : Circle :=
  ∑ j ∈ range n, w x (j • a) a

/-- Cyclic evaluation annihilates every coboundary, even without measurability. -/
private theorem evaluation_boundary (n : ℕ) (a : Circle) (ha : n • a = 0)
    (v : Circle → Circle → Circle) : evaluation n a (deltaTwo v) a = 0 := by
  unfold evaluation deltaTwo
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [show (∑ j ∈ range n, v (a + j • a) a) = ∑ j ∈ range n, v (j • a) a by
    simpa only [succ_nsmul'] using
      rotate_sum (fun j : ℕ => v (j • a) a) (n := n) (by simp [ha])]
  rw [show (∑ j ∈ range n, v a (j • a + a)) = ∑ j ∈ range n, v a (j • a) by
    simpa only [succ_nsmul] using
      rotate_sum (fun j : ℕ => v a (j • a)) (n := n) (by simp [ha])]
  abel

private theorem evaluation_torsion (n : ℕ) (a : Circle) (ha : n • a = 0)
    {g : Circle → Circle → Circle → Circle} (hg : IsThreeCocycle g) :
    n • evaluation n a g a = 0 := by
  have step (x : Circle) : evaluation n a g (x + a) =
      evaluation n a g x + evaluation n a g a := by
    have h := sum_congr (s₁ := range n) rfl
      (fun j _ => hg x a (j • a) a)
    simp only [sum_sub_distrib, sum_add_distrib, sum_const_zero] at h
    rw [show (∑ j ∈ range n, g x (a + j • a) a) = ∑ j ∈ range n, g x (j • a) a by
      simpa only [succ_nsmul'] using
        rotate_sum (fun j : ℕ => g x (j • a) a) (n := n) (by simp [ha])] at h
    rw [show (∑ j ∈ range n, g x a (j • a + a)) = ∑ j ∈ range n, g x a (j • a) by
      simpa only [succ_nsmul] using
        rotate_sum (fun j : ℕ => g x a (j • a)) (n := n) (by simp [ha])] at h
    unfold evaluation
    have hh : (∑ j ∈ range n, g x (j • a) a) + (∑ j ∈ range n, g a (j • a) a) -
        (∑ j ∈ range n, g (x + a) (j • a) a) = 0 := by
      convert h using 1
      abel
    exact (sub_eq_zero.mp hh).symm
  have at_zero : evaluation n a g 0 = 0 := by
    simpa using (step 0).symm
  have repeat_step (k : ℕ) : evaluation n a g (k • a) = k • evaluation n a g a := by
    induction k with
    | zero => simpa using at_zero
    | succ k ih => rw [succ_nsmul, step, ih, succ_nsmul]
  simpa [ha, at_zero] using (repeat_step n).symm

private def root (n : ℕ) : Circle := project ((n : ℝ)⁻¹)

private theorem root_torsion {n : ℕ} (hn : 2 ≤ n) : n • root n = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [root, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hn']
  exact AddCircle.coe_period (1 : ℝ)

private theorem root_interval {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)⁻¹ ∈ Set.Ico 0 1 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact ⟨inv_nonneg.mpr (le_of_lt (by linarith)), inv_lt_one_of_one_lt₀ hn'⟩

private theorem root_ne_zero {n : ℕ} (hn : 2 ≤ n) : root n ≠ 0 := by
  intro hz
  have hroot : representative (root n) = (n : ℝ)⁻¹ :=
    representative_of_interval (root_interval hn)
  have hzero : representative (0 : Circle) = 0 :=
    representative_of_interval (x := 0) (by norm_num)
  rw [hz] at hroot
  exact inv_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (hroot.symm.trans hzero)

private theorem evaluation_omega {n : ℕ} (hn : 2 ≤ n) :
    evaluation n (root n) omega (root n) = root n := by
  have hrep : representative (root n) = (n : ℝ)⁻¹ :=
    representative_of_interval (root_interval hn)
  have hcarry : (∑ j ∈ range n, carry (j • root n) (root n)) = 1 := by
    unfold carry
    simp only [sum_sub_distrib, sum_add_distrib, ← succ_nsmul]
    rw [rotate_sum (fun j : ℕ => representative (j • root n)) (by simp [root_torsion hn])]
    simp [hrep, mul_inv_cancel₀ (show (n : ℝ) ≠ 0 by
      exact_mod_cast (show n ≠ 0 by omega))]
  unfold evaluation omega
  rw [← map_sum, ← mul_sum, hcarry, mul_one, project_representative]

private theorem evaluation_multiple {n : ℕ} (hn : 2 ≤ n)
    {g : Circle → Circle → Circle → Circle} (hg : IsThreeCocycle g)
    {k : ℤ} (hk : (n : ℤ) ∣ k) (v : Circle → Circle → Circle)
    (hw : ∀ x y z, omega x y z = k • g x y z + deltaTwo v x y z) : False := by
  have h := congrArg (fun w => evaluation n (root n) w (root n)) (funext fun x =>
    funext fun y => funext fun z => hw x y z)
  rw [evaluation_omega hn] at h
  simp only [evaluation, sum_add_distrib, ← smul_sum] at h
  change root n = k • evaluation n (root n) g (root n) +
    evaluation n (root n) (deltaTwo v) (root n) at h
  rw [evaluation_boundary n (root n) (root_torsion hn), add_zero] at h
  obtain ⟨d, rfl⟩ := hk
  rw [mul_comm, mul_smul, natCast_zsmul, evaluation_torsion n (root n) (root_torsion hn) hg,
    smul_zero] at h
  exact root_ne_zero hn h

/-- Any integer expressing the carry class as a multiple of a class is a unit. -/
private theorem primitive_multiple {k : ℤ}
    {g : Circle → Circle → Circle → Circle} (hg : IsThreeCocycle g)
    (v : Circle → Circle → Circle)
    (hw : ∀ x y z, omega x y z = k • g x y z + deltaTwo v x y z) :
    k = 1 ∨ k = -1 := by
  have hn : k.natAbs < 2 := by
    by_contra! hh
    exact evaluation_multiple hh hg (Int.natAbs_dvd.mpr dvd_rfl) v hw
  have hk : k ≠ 0 := by
    rintro rfl
    exact evaluation_multiple (n := 2) (by decide) hg (dvd_zero _) v hw
  omega

private theorem no_boundary (v : Circle → Circle → Circle)
    (hw : ∀ x y z, omega x y z = deltaTwo v x y z) : False :=
  evaluation_multiple (n := 2) (by decide)
    (g := fun _ _ _ => 0) (by simp [IsThreeCocycle]) (k := 0) (dvd_zero _) v (by simpa)

private theorem all_cocycles (cyclic : CyclicThird)
    (w : Circle → Circle → Circle → Circle) (hm : BorelThree w) (hw : IsThreeCocycle w) :
    ∃ v : ℝ → ℝ → Circle, BorelTwo v ∧
      ∀ x y z, w (project x) (project y) (project z) = deltaTwo v x y z := by
  obtain ⟨g, _, hg, generates⟩ := cyclic
  obtain ⟨k, v, hv, he⟩ := generates omega omega_borel omega_cocycle
  obtain ⟨m, u, hu, hwu⟩ := generates w hm hw
  have hs := primitive_multiple hg v he
  let liftTwo (f : Circle → Circle → Circle) (x y : ℝ) : Circle := f (project x) (project y)
  have lift_borel (f : Circle → Circle → Circle) (hf : BorelTwo f) : BorelTwo (liftTwo f) :=
    hf.comp ((project_measurable.comp measurable_fst).prodMk
      (project_measurable.comp measurable_snd))
  have prime_borel : BorelTwo (fun x y => primitive x y - liftTwo v x y) :=
    primitive_borel.sub (lift_borel v hv)
  refine ⟨fun x y => (m * k) • (primitive x y - liftTwo v x y) + liftTwo u x y,
    (prime_borel.const_smul (m * k)).add (lift_borel u hu), ?_⟩
  intro x y z
  have hkg : k • g (project x) (project y) (project z) =
      deltaTwo primitive x y z - deltaTwo (liftTwo v) x y z := by
    have hh := he (project x) (project y) (project z)
    rw [primitive_identity] at hh
    rw [hh]
    simp only [deltaTwo, liftTwo, map_add, add_sub_cancel_right]
  have hk2 : k * k = 1 := by rcases hs with rfl | rfl <;> decide
  have hgen : g (project x) (project y) (project z) =
      k • (deltaTwo primitive x y z - deltaTwo (liftTwo v) x y z) := by
    rw [← hkg, ← mul_smul, hk2, one_smul]
  rw [hwu, hgen, ← mul_smul]
  simp only [deltaTwo, liftTwo, map_add, smul_sub, smul_add]
  abel

end

end OMA.S_mo_253968

open OMA.S_mo_253968 in
theorem OMA.solution : type_of% @OMA.S_mo_253968.main := by
  exact ⟨AddCircle.isCoveringMap_coe (1 : ℝ),
    fun x => ⟨representative x, project_representative x⟩, project_eq_zero_iff,
    ⟨omega, omega_borel, omega_cocycle, fun ⟨v, _, hv⟩ => no_boundary v hv⟩,
    all_cocycles⟩
