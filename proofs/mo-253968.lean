import OMAStatements.S_mo_253968

open OMA.S_mo_253968
open Finset
open scoped BigOperators

namespace OMA.P_mo_253968

abbrev C := OMA.S_mo_253968.Circle

noncomputable def lift (x : C) : ℝ := AddCircle.equivIco 1 0 x

lemma lift_project (x : C) : project (lift x) = x := AddCircle.coe_equivIco

lemma meas_lift : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma meas_project : Measurable project := AddCircle.measurable_mk'

lemma ker (x : ℝ) : project x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  change (x : C) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, eq_comm]

noncomputable def carry (x y : C) := lift x + lift y - lift (x+y)

lemma carry_int (x y : C) : ∃ m : ℤ, carry x y = (m : ℝ) := by
  apply (ker _).mp
  simp [carry, lift_project]

noncomputable def gen (x y z : C) := project (lift x * carry y z)

lemma gen_borel : BorelThree gen := by
  unfold BorelThree gen carry
  exact meas_project.comp ((meas_lift.comp measurable_fst).mul
    (((meas_lift.comp measurable_snd.fst).add
      (meas_lift.comp measurable_snd.snd)).sub
      (meas_lift.comp (measurable_snd.fst.add measurable_snd.snd))))

lemma gen_cocycle : IsThreeCocycle gen := by
  intro x y z t
  unfold gen
  simp only [← map_sub, ← map_add]
  rw [show lift y * carry z t - lift (x + y) * carry z t +
      lift x * carry (y + z) t - lift x * carry y (z + t) + lift x * carry y z =
      carry x y * carry z t by unfold carry; rw [add_assoc y z t]; ring]
  obtain ⟨m, hm⟩ := carry_int x y
  obtain ⟨n, hn⟩ := carry_int z t
  exact (ker _).mpr ⟨m*n, by rw [hm, hn, Int.cast_mul]⟩

noncomputable def primitive (x y : ℝ) := project (x * (y - lift (project y)))

lemma primitive_borel : BorelTwo primitive := by
  unfold BorelTwo primitive
  exact meas_project.comp (measurable_fst.mul
    (measurable_snd.sub (meas_lift.comp (meas_project.comp measurable_snd))))

lemma gen_pull (x y z : ℝ) : gen (project x) (project y) (project z) =
    deltaTwo primitive x y z := by
  unfold gen deltaTwo primitive
  simp only [← map_sub, ← map_add]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (ker _).mpr
  obtain ⟨m, hm⟩ := (ker (lift (project x) - x)).mp (by simp [lift_project])
  obtain ⟨n, hn⟩ := carry_int (project y) (project z)
  refine ⟨m*n, ?_⟩
  rw [Int.cast_mul, ← hm, ← hn, map_add]
  unfold carry
  ring

def test (n : ℕ) (a : C) (w : C → C → C → C) (x : C) :=
  ∑ i ∈ range n, w x (i • a) a

lemma shift_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (n : ℕ) (h : f n = f 0) :
    (∑ i ∈ range n, f (i+1)) = ∑ i ∈ range n, f i := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, sum_range_sub, h, sub_self]

lemma test_delta (n : ℕ) (a : C) (ha : n • a = 0) (v : C → C → C) :
    test n a (deltaTwo v) a = 0 := by
  have h1 := shift_sum (fun i => v (i • a) a) n (by simp [ha])
  have h2 := shift_sum (fun i => v a (i • a)) n (by simp [ha])
  unfold test deltaTwo
  simp only [sum_sub_distrib, sum_add_distrib, ← succ_nsmul', ← succ_nsmul]
  rw [h1, h2]
  abel

lemma test_step (n : ℕ) (a : C) (ha : n • a = 0) (g : C → C → C → C)
    (hg : IsThreeCocycle g) (x : C) :
    test n a g (x+a) = test n a g x + test n a g a := by
  have h1 := shift_sum (fun i => g x (i • a) a) n (by simp [ha])
  have h2 := shift_sum (fun i => g x a (i • a)) n (by simp [ha])
  have h := sum_congr (s₁ := range n) rfl (fun i _ => hg x a (i • a) a)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const_zero, ← succ_nsmul', ← succ_nsmul] at h
  rw [h1, h2] at h
  unfold test
  calc
    _ = (∑ i ∈ range n, g a (i • a) a) + (∑ i ∈ range n, g x (i • a) a) -
      ((∑ i ∈ range n, g a (i • a) a) - (∑ i ∈ range n, g (x+a) (i • a) a) +
        (∑ i ∈ range n, g x (i • a) a) - (∑ i ∈ range n, g x a (i • a)) +
        (∑ i ∈ range n, g x a (i • a))) := by abel
    _ = _ := by rw [h]; abel

lemma test_torsion (n : ℕ) (a : C) (ha : n • a = 0) (g : C → C → C → C)
    (hg : IsThreeCocycle g) : n • test n a g a = 0 := by
  have h : ∀ j : ℕ, test n a g (j • a) = test n a g 0 + j • test n a g a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, test_step n a ha g hg, ih, succ_nsmul, add_assoc]
  have hn := h n
  rw [ha] at hn
  exact add_left_cancel (hn.symm.trans (add_zero _).symm)

lemma test_gen (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : C, n • a = 0 ∧ test n a gen a = a ∧ a ≠ 0 := by
  let r : ℝ := 1 / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).2; simpa only [one_mul] using (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  let a := project r
  have ha : n • a = 0 := by
    dsimp [a]
    rw [← map_nsmul, nsmul_eq_mul]
    apply (ker _).mpr
    refine ⟨1, ?_⟩
    dsimp [r]
    field_simp
    norm_num
  have hl : lift a = r := AddCircle.equivIco_coe_of_mem (by simpa using ⟨hr0.le, hr1⟩)
  have hshift := shift_sum (fun i => r * lift (i • a)) n (by simp [ha])
  refine ⟨a, ha, ?_, ?_⟩
  · unfold test gen carry
    rw [← map_sum]
    simp only [← succ_nsmul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hshift, add_sub_cancel_right, sum_const, nsmul_eq_mul, card_range, hl]
    have hnr : (n : ℝ) * r = 1 := by dsimp [r]; field_simp
    change project _ = project r
    congr 1
    calc
      _ = (n : ℝ) * r * r := by ring
      _ = r := by rw [hnr, one_mul]
  · intro hz
    obtain ⟨m, hm⟩ := (ker r).mp hz
    have h0 : (0 : ℤ) < m := by exact_mod_cast (hm ▸ hr0)
    have h1 : m < (1 : ℤ) := by exact_mod_cast (hm ▸ hr1)
    omega

lemma unit_of_rep (g : C → C → C → C) (hg : IsThreeCocycle g)
    (k : ℤ) (v : C → C → C) (hv : ∀ x y z, gen x y z = k • g x y z + deltaTwo v x y z) :
    k = 1 ∨ k = -1 := by
  have bad (n : ℕ) (hn : 2 ≤ n) (hk : ∀ b : C, n • b = 0 → k • b = 0) : False := by
    obtain ⟨a, ha, he, hne⟩ := test_gen n hn
    apply hne
    rw [← he]
    unfold test
    simp only [hv, sum_add_distrib, ← smul_sum]
    change k • test n a g a + test n a (deltaTwo v) a = 0
    rw [test_delta n a ha, add_zero]
    exact hk _ (test_torsion n a ha g hg)
  by_contra h
  have hk0 : k ≠ 0 := fun hz => bad 2 (by decide) (by simp [hz])
  have hn : 2 ≤ k.natAbs := by
    have hp : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    have h1 : k.natAbs ≠ 1 := fun he => h (Int.isUnit_iff.mp (Int.isUnit_iff_natAbs_eq.mpr he))
    omega
  exact bad k.natAbs hn (fun b hb => natAbs_nsmul_eq_zero.mp hb)

lemma pull_borel (v : C → C → C) (hv : BorelTwo v) :
    BorelTwo (fun x y => v (project x) (project y)) :=
  hv.comp ((meas_project.comp measurable_fst).prodMk (meas_project.comp measurable_snd))

end OMA.P_mo_253968

open OMA.P_mo_253968

theorem OMA.solution : type_of% @OMA.S_mo_253968.main := by
  refine ⟨AddCircle.isCoveringMap_coe (1 : ℝ), fun x => ⟨lift x, lift_project x⟩, ker, ?_, ?_⟩
  · refine ⟨gen, gen_borel, gen_cocycle, ?_⟩
    rintro ⟨v, _, hv⟩
    have h := unit_of_rep gen gen_cocycle 0 v (by simpa using hv)
    norm_num at h
  · rintro ⟨g, hgB, hg, hgen⟩ w hwB hw
    obtain ⟨k, v, hvB, hv⟩ := hgen gen gen_borel gen_cocycle
    obtain ⟨l, u, huB, hu⟩ := hgen w hwB hw
    have hkv := unit_of_rep g hg k v hv
    let V : ℝ → ℝ → C := fun x y => v (project x) (project y)
    let U : ℝ → ℝ → C := fun x y => u (project x) (project y)
    have hV : BorelTwo V := pull_borel v hvB
    have hU : BorelTwo U := pull_borel u huB
    let T : ℝ → ℝ → C := if k = 1 then fun x y => primitive x y - V x y else fun x y => V x y - primitive x y
    have hT : BorelTwo T := by
      unfold T
      split
      · exact primitive_borel.sub hV
      · exact hV.sub primitive_borel
    have hgp : ∀ x y z : ℝ, g (project x) (project y) (project z) = deltaTwo T x y z := by
      intro x y z
      have h : deltaTwo primitive x y z = k • g (project x) (project y) (project z) + deltaTwo V x y z := by
        rw [← gen_pull]
        simpa only [deltaTwo, V, map_add] using hv (project x) (project y) (project z)
      rcases hkv with rfl | rfl
      · calc
          _ = deltaTwo primitive x y z - deltaTwo V x y z := by rw [h, one_zsmul]; abel
          _ = _ := by simp [T, deltaTwo]; abel
      · calc
          _ = deltaTwo V x y z - deltaTwo primitive x y z := by rw [h, neg_one_zsmul]; abel
          _ = _ := by simp [T, deltaTwo]; abel
    refine ⟨fun x y => l • T x y + U x y, ?_, ?_⟩
    · unfold BorelTwo at *
      exact ((continuous_zsmul l).measurable.comp hT).add hU
    · intro x y z
      rw [hu, hgp]
      simp only [deltaTwo, U, map_add, zsmul_sub, zsmul_add]
      abel
