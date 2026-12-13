import OMAStatements.S_mo_86468

-- Credit: @Toolbloxindex
-- The strip in the integer Heisenberg group has full mass for an iterated
-- left-invariant mean and is disjoint from one of its right translates.

namespace OMA.P_mo_86468

open OMA.S_mo_86468 Filter Set
open scoped BigOperators

noncomputable def cesaro (g : ℤ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), g (i : ℤ)) / ((n : ℝ) + 1)

noncomputable def averagingFilter : Ultrafilter ℕ := Ultrafilter.of atTop

noncomputable def integerMean (g : ℤ → ℝ) : ℝ :=
  open Classical in
  if h : ∃ r, Tendsto (cesaro g) (averagingFilter : Filter ℕ) (nhds r)
    then Classical.choose h else 0

theorem cesaro_bdd {g : ℤ → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (n : ℕ) :
    |cesaro g n| ≤ C := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [cesaro, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc
    |∑ i ∈ Finset.range (n + 1), g (i : ℤ)| ≤
        ∑ i ∈ Finset.range (n + 1), |g (i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), C := Finset.sum_le_sum (fun i _ => hC i)
    _ = C * ((n : ℝ) + 1) := by simp [Nat.cast_succ, mul_comm]

theorem tendsto_integerMean {g : ℤ → ℝ} (hg : Bdd g) :
    Tendsto (cesaro g) (averagingFilter : Filter ℕ) (nhds (integerMean g)) := by
  classical
  obtain ⟨C, hC⟩ := hg
  have hm : (↑(averagingFilter.map (cesaro g)) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in (averagingFilter : Filter ℕ), cesaro g n ∈ Icc (-C) C
    exact Eventually.of_forall (fun n => abs_le.mp (cesaro_bdd hC n))
  obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  have hex : ∃ r, Tendsto (cesaro g) (averagingFilter : Filter ℕ) (nhds r) := ⟨r, hr⟩
  rw [integerMean, dif_pos hex]
  exact Classical.choose_spec hex

theorem cesaro_const_nat {g : ℤ → ℝ} {c : ℝ} (hg : ∀ n : ℕ, g n = c) (n : ℕ) :
    cesaro g n = c := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [cesaro, hg, Nat.cast_succ, hn]

theorem integerMean_const_nat {g : ℤ → ℝ} {c : ℝ} (hb : Bdd g)
    (hg : ∀ n : ℕ, g n = c) : integerMean g = c := by
  exact tendsto_nhds_unique (tendsto_integerMean hb)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (cesaro_const_nat hg n).symm)))

theorem integerMean_isMean : IsMean integerMean := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨C, hC⟩ := hg
    obtain ⟨D, hD⟩ := hh
    have hbd : Bdd (g + h) := ⟨C + D, fun x =>
      (abs_add_le ..).trans (add_le_add (hC x) (hD x))⟩
    apply tendsto_nhds_unique (tendsto_integerMean hbd)
    refine ((tendsto_integerMean ⟨C, hC⟩).add (tendsto_integerMean ⟨D, hD⟩)).congr'
      (Eventually.of_forall fun n => ?_)
    simp [cesaro, Finset.sum_add_distrib, add_div]
  · intro c g hg
    obtain ⟨C, hC⟩ := hg
    have hbd : Bdd (c • g) := ⟨|c| * C, fun x => by
      change |c * g x| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩
    apply tendsto_nhds_unique (tendsto_integerMean hbd)
    refine ((tendsto_integerMean ⟨C, hC⟩).const_mul c).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [cesaro, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  · intro g hg hpos
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_integerMean hg)
      (Eventually.of_forall fun n => ?_)
    exact div_nonneg (Finset.sum_nonneg fun i _ => hpos i) (by positivity)
  · exact integerMean_const_nat ⟨1, fun _ => abs_one.le⟩ (fun _ => rfl)

theorem integerMean_succ {g : ℤ → ℝ} (hg : Bdd g) :
    integerMean (fun j => g (j + 1)) = integerMean g := by
  obtain ⟨C, hC⟩ := hg
  have heq (n : ℕ) :
      cesaro (fun j => g (j + 1)) n - cesaro g n =
        (g ((n : ℤ) + 1) - g 0) / ((n : ℝ) + 1) := by
    have hs := (Finset.sum_range_succ' (fun i : ℕ => g (i : ℤ)) (n + 1)).symm.trans
      (Finset.sum_range_succ (fun i : ℕ => g (i : ℤ)) (n + 1))
    simp only [Nat.cast_succ, Nat.cast_zero] at hs
    simp only [cesaro, ← sub_div]
    congr 1
    linarith
  have hbound (n : ℕ) :
      |cesaro (fun j => g (j + 1)) n - cesaro g n| ≤
        (2 * C) * (1 / ((n : ℝ) + 1)) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [heq, abs_div, abs_of_pos hn, mul_one_div]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hC ((n : ℤ) + 1), hC 0])) hn.le
  have ht : Tendsto (fun n : ℕ => (2 * C) * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C)
  have hd : Tendsto (fun n => cesaro (fun j => g (j + 1)) n - cesaro g n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ht.neg) ht
      (fun n => (abs_le.mp (hbound n)).1) (fun n => (abs_le.mp (hbound n)).2)
  have hs : Bdd (fun j => g (j + 1)) := ⟨C, fun j => hC (j + 1)⟩
  have hz := tendsto_nhds_unique ((tendsto_integerMean hs).sub (tendsto_integerMean ⟨C, hC⟩))
    (hd.mono_left (Ultrafilter.of_le atTop))
  exact sub_eq_zero.mp hz

theorem integerMean_shift (a : ℤ) {g : ℤ → ℝ} (hg : Bdd g) :
    integerMean (fun j => g (j + a)) = integerMean g := by
  obtain ⟨C, hC⟩ := hg
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    simpa only [add_assoc, add_left_comm, add_comm] using
      (integerMean_succ (g := fun j => g (j + (i : ℤ))) ⟨C, fun j => hC (j + i)⟩)
  | pred i ih =>
    rw [← ih]
    have hs := integerMean_succ (g := fun j => g (j + (-(i : ℤ) - 1)))
      ⟨C, fun j => hC (j + (-(i : ℤ) - 1))⟩
    have he (j : ℤ) : (j + 1) + (-(i : ℤ) - 1) = j + -(i : ℤ) := by omega
    simpa only [he] using hs.symm

end OMA.P_mo_86468

namespace OMA.P_mo_86468

open OMA.S_mo_86468

theorem mean_const {X : Type} {m : (X → ℝ) → ℝ} (hm : IsMean m) (c : ℝ) :
    m (fun _ => c) = c := by
  have h := hm.2.1 c (1 : X → ℝ) ⟨1, fun _ => abs_one.le⟩
  have he : c • (1 : X → ℝ) = fun _ => c := by
    funext x
    change c * 1 = c
    exact mul_one c
  rw [he, hm.2.2.2, mul_one] at h
  exact h

theorem mean_mono {X : Type} {m : (X → ℝ) → ℝ} (hm : IsMean m)
    {g h : X → ℝ} (hg : Bdd g) (hh : Bdd h) (hle : ∀ x, g x ≤ h x) : m g ≤ m h := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  have hdiff : Bdd (h - g) := ⟨D + C, fun x =>
    (abs_sub ..).trans (add_le_add (hD x) (hC x))⟩
  have he : g + (h - g) = h := by
    funext x
    change g x + (h x - g x) = h x
    ring
  have hadd := hm.1 g (h - g) ⟨C, hC⟩ hdiff
  rw [he] at hadd
  linarith [hm.2.2.1 (h - g) hdiff (fun x => sub_nonneg.mpr (hle x))]

theorem mean_abs_le {X : Type} {m : (X → ℝ) → ℝ} (hm : IsMean m)
    {g : X → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) : |m g| ≤ C := by
  have hl := mean_mono hm (g := fun _ => -C) ⟨|-C|, fun _ => le_rfl⟩
    ⟨C, hC⟩ (fun x => (abs_le.mp (hC x)).1)
  have hu := mean_mono hm (h := fun _ => C) ⟨C, hC⟩
    ⟨|C|, fun _ => le_rfl⟩ (fun x => (abs_le.mp (hC x)).2)
  rw [mean_const hm] at hl hu
  exact abs_le.mpr ⟨hl, hu⟩

def evalMean {X : Type} (x : X) (g : X → ℝ) : ℝ := g x

theorem evalMean_isMean {X : Type} (x : X) : IsMean (evalMean x) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h x, rfl⟩

def integrateMeans {I X : Type} (m : (I → ℝ) → ℝ)
    (n : I → (X → ℝ) → ℝ) (g : X → ℝ) : ℝ := m (fun i => n i g)

theorem integrateMeans_isMean {I X : Type} {m : (I → ℝ) → ℝ}
    {n : I → (X → ℝ) → ℝ} (hm : IsMean m) (hn : ∀ i, IsMean (n i)) :
    IsMean (integrateMeans m n) := by
  have hbd (g : X → ℝ) (hg : Bdd g) : Bdd (fun i => n i g) := by
    obtain ⟨C, hC⟩ := hg
    exact ⟨C, fun i => mean_abs_le (hn i) hC⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    change m (fun i => n i (g + h)) = _
    have he : (fun i => n i (g + h)) = (fun i => n i g) + (fun i => n i h) :=
      funext fun i => (hn i).1 g h hg hh
    rw [he]
    exact hm.1 _ _ (hbd g hg) (hbd h hh)
  · intro c g hg
    change m (fun i => n i (c • g)) = _
    have he : (fun i => n i (c • g)) = c • (fun i => n i g) :=
      funext fun i => (hn i).2.1 c g hg
    rw [he]
    exact hm.2.1 _ _ (hbd g hg)
  · intro g hg hp
    exact hm.2.2.1 _ (hbd g hg) (fun i => (hn i).2.2.1 g hg hp)
  · change m (fun i => n i (1 : X → ℝ)) = 1
    simp only [fun i => (hn i).2.2.2]
    exact hm.2.2.2

structure Heisenberg where
  height : ℤ
  horizontal : ℤ
  central : ℤ

def heisenbergMul (x y : Heisenberg) : Heisenberg :=
  ⟨y.height + x.height, y.horizontal + x.horizontal, y.central + (x.central + x.height * y.horizontal)⟩

def heisenbergInv (x : Heisenberg) : Heisenberg :=
  ⟨-x.height, -x.horizontal, -x.central + x.height * x.horizontal⟩

instance : Group Heisenberg where
  mul := heisenbergMul
  one := ⟨0, 0, 0⟩
  inv := heisenbergInv
  mul_assoc x y z := by
    change heisenbergMul (heisenbergMul x y) z = heisenbergMul x (heisenbergMul y z)
    simp only [heisenbergMul, Heisenberg.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  one_mul x := by
    change heisenbergMul ⟨0,0,0⟩ x = x
    cases x
    simp [heisenbergMul]
  mul_one x := by
    change heisenbergMul x ⟨0,0,0⟩ = x
    cases x
    simp [heisenbergMul]
  inv_mul_cancel x := by
    change heisenbergMul (heisenbergInv x) x = ⟨0,0,0⟩
    simp only [heisenbergMul, heisenbergInv, Heisenberg.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

instance : Countable Heisenberg := by
  apply Function.Injective.countable (f := fun x : Heisenberg => (x.height, x.horizontal, x.central))
  intro x y he
  cases x
  cases y
  simpa only [Prod.mk.injEq, Heisenberg.mk.injEq] using he

noncomputable def heisenbergMean : (Heisenberg → ℝ) → ℝ :=
  integrateMeans integerMean fun b =>
    integrateMeans integerMean fun c =>
      integrateMeans integerMean fun a => evalMean ⟨a, b, c⟩

theorem heisenbergMean_isMean : IsMean heisenbergMean :=
  integrateMeans_isMean integerMean_isMean fun _ =>
    integrateMeans_isMean integerMean_isMean fun _ =>
      integrateMeans_isMean integerMean_isMean fun _ => evalMean_isMean _

theorem heisenbergMean_leftInv : IsLeftInv heisenbergMean := by
  intro x g hg
  obtain ⟨D, hD⟩ := hg
  change
    integerMean (fun b => integerMean (fun c => integerMean (fun a =>
      g ⟨a + x.height, b + x.horizontal, c + (x.central + x.height * b)⟩))) =
    integerMean (fun b => integerMean (fun c => integerMean (fun a => g ⟨a, b, c⟩)))
  calc
    _ = integerMean (fun b => integerMean (fun c => integerMean (fun a =>
          g ⟨a, b + x.horizontal, c + (x.central + x.height * b)⟩))) := by
      refine congrArg integerMean (funext fun b => congrArg integerMean (funext fun c => ?_))
      exact integerMean_shift x.height
        (g := fun a => g ⟨a, b + x.horizontal, c + (x.central + x.height * b)⟩)
        ⟨D, fun a => hD ⟨a, b + x.horizontal, c + (x.central + x.height * b)⟩⟩
    _ = integerMean (fun b => integerMean (fun c => integerMean (fun a =>
          g ⟨a, b + x.horizontal, c⟩))) := by
      refine congrArg integerMean (funext fun b => ?_)
      exact integerMean_shift (x.central + x.height * b)
        (g := fun c => integerMean (fun a => g ⟨a, b + x.horizontal, c⟩))
        ⟨D, fun c => mean_abs_le integerMean_isMean (fun a => hD ⟨a, b + x.horizontal, c⟩)⟩
    _ = _ := integerMean_shift x.horizontal
      (g := fun b => integerMean (fun c => integerMean (fun a => g ⟨a, b, c⟩)))
      ⟨D, fun b => mean_abs_le integerMean_isMean (fun c =>
        mean_abs_le integerMean_isMean (fun a => hD ⟨a, b, c⟩))⟩

noncomputable def strip (x : Heisenberg) : ℝ :=
  if -x.height < 2 * x.central ∧ 2 * x.central < x.height then 1 else 0

theorem strip_bdd : Bdd strip := by
  refine ⟨1, fun x => ?_⟩
  unfold strip
  split_ifs <;> norm_num

def horizontalStep : Heisenberg := ⟨0, 1, 0⟩

theorem strip_disjoint (x : Heisenberg) : strip x + strip (x * horizontalStep) ≤ 1 := by
  change
    (if -x.height < 2 * x.central ∧ 2 * x.central < x.height then (1 : ℝ) else 0) +
    (if -(0 + x.height) < 2 * (0 + (x.central + x.height * 1)) ∧
        2 * (0 + (x.central + x.height * 1)) < 0 + x.height then (1 : ℝ) else 0) ≤ 1
  simp only [zero_add, mul_one]
  split_ifs with h₁ h₂ <;> norm_num
  omega

theorem heisenbergMean_strip : heisenbergMean strip = 1 := by
  obtain ⟨C, hC⟩ := strip_bdd
  have h (b c : ℤ) : integerMean (fun a => strip ⟨a, b, c⟩) = 1 := by
    let k := |2 * c| + 1
    rw [← integerMean_shift k (g := fun a => strip ⟨a, b, c⟩) ⟨C, fun _ => hC _⟩]
    refine integerMean_const_nat ⟨C, fun _ => hC _⟩ (fun n => ?_)
    have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg _
    have hc := abs_le.mp (le_refl |2 * c|)
    change (if -((n : ℤ) + k) < 2 * c ∧ 2 * c < (n : ℤ) + k then (1 : ℝ) else 0) = 1
    rw [if_pos]
    dsimp [k]
    omega
  change integerMean (fun b => integerMean (fun c => integerMean (fun a =>
    strip ⟨a, b, c⟩))) = 1
  simp only [h, mean_const integerMean_isMean]

theorem rightInv_strip {r : (Heisenberg → ℝ) → ℝ} (hr : IsMean r) (hi : IsRightInv r) :
    r strip ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := strip_bdd
  let g : Heisenberg → ℝ := fun x => strip (x * horizontalStep)
  have hg : Bdd g := ⟨C, fun x => hC (x * horizontalStep)⟩
  have hsum : Bdd (strip + g) := ⟨C + C, fun x =>
    (abs_add_le ..).trans (add_le_add (hC x) (hC (x * horizontalStep)))⟩
  have hle := mean_mono hr hsum (h := (1 : Heisenberg → ℝ)) ⟨1, fun _ => abs_one.le⟩ strip_disjoint
  rw [hr.1 strip g ⟨C, hC⟩ hg, hi horizontalStep strip ⟨C, hC⟩, hr.2.2.2] at hle
  linarith

end OMA.P_mo_86468

open OMA.S_mo_86468 OMA.P_mo_86468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86468.main) := by
  intro h
  obtain ⟨r, hr, hi, hmax⟩ :=
    h Heisenberg ⟨heisenbergMean, heisenbergMean_isMean, heisenbergMean_leftInv⟩
      strip strip_bdd heisenbergMean heisenbergMean_isMean heisenbergMean_leftInv
  have hp : Phi strip heisenbergMean (evalMean (1 : Heisenberg)) = 1 := by
    change heisenbergMean (fun y => strip (1 * y)) = 1
    simpa only [one_mul] using heisenbergMean_strip
  have hq : Phi strip heisenbergMean r = r strip := by
    change heisenbergMean (fun y => r (fun x => strip (x * y))) = r strip
    simp only [hi _ _ strip_bdd, mean_const heisenbergMean_isMean]
  have hle := hmax (evalMean 1) (evalMean_isMean 1)
  rw [hp, hq] at hle
  linarith [rightInv_strip hr hi]
