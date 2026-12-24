import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1
import Mathlib

/-!
Positive lower density for Hofstadter's generated set, following the interval
charts and four multiplier assignments of Korsky, *Positive Lower Density
for Hofstadter’s ab − 1 Problem*, arXiv:2608.07910, Section 2.

This formalization uses deterministic exponent time rather than renewal: a
multiplier with two prime factors is followed by a deterministic tick. The
finite Poisson certificates bound mean deviation errors per packet, and an
exponential potential gives uniformly positive mass in a bounded tube.
Width ratios telescope; disjoint inverse cylinders bound collisions at
seed 17. Sampling at weighted times divisible by 69 yields geometric
cutoffs, and a count at the preceding cutoff gives the eventual bound.
The rational table identities are checked by the Lean kernel.
-/

open Finset Filter
namespace HofstadterTick

private def ends : Fin 20 → ℚ := ![(1/9), (10/81), (1/7), (1/5), (2/9), (2/7), (1/3), (10/27), (2/5), (11/27), (3/7), (37/81), (5/9), (3/5), (2/3), (19/27), (59/81), (4/5), (23/27), 1]
private def mult : Fin 4 → Fin 19 → ℕ := ![![14, 14, 9, 9, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2], ![14, 9, 9, 9, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2], ![14, 14, 9, 9, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2], ![14, 14, 9, 9, 5, 5, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]]
private def lower : Fin 4 → Fin 19 → ℕ := ![![12, 16, 5, 17, 0, 10, 14, 18, 3, 4, 5, 7, 14, 17, 6, 9, 11, 13, 15], ![12, 0, 5, 17, 0, 10, 14, 18, 3, 4, 5, 7, 14, 17, 6, 9, 11, 13, 15], ![12, 16, 5, 17, 0, 10, 14, 0, 3, 4, 5, 7, 14, 17, 6, 9, 11, 13, 15], ![12, 16, 5, 17, 0, 10, 14, 18, 3, 4, 5, 7, 0, 3, 6, 9, 11, 13, 15]]
private def upper : Fin 4 → Fin 19 → ℕ := ![![16, 19, 17, 19, 10, 14, 18, 19, 4, 5, 7, 14, 17, 19, 9, 11, 13, 15, 19], ![16, 5, 17, 19, 10, 14, 18, 19, 4, 5, 7, 14, 17, 19, 9, 11, 13, 15, 19], ![16, 19, 17, 19, 10, 14, 18, 3, 4, 5, 7, 14, 17, 19, 9, 11, 13, 15, 19], ![16, 19, 17, 19, 10, 14, 18, 19, 4, 5, 7, 14, 3, 6, 9, 11, 13, 15, 19]]
private def drift : Fin 4 → Fin 3 → ℚ := ![![(82502/213589), (60472/213589), (22315/213589)], ![(4122816/9452837), (3176276/9452837), (1187745/9452837)], ![(-1022/9647), (2952/163999), (-12847/163999)], ![(-31598/80399), (-384064/1045187), (-82315/1045187)]]
private def corrector : Fin 4 → Fin 19 → Fin 3 → ℚ := ![
![![(-239021562/7475615), (-155736075/5980492), (-325695921/29902460)], ![(-1462615467/46989580), (-246358815/9397916), (-130964421/11747395)], ![(-13044293/5126136), (16813891/7689204), (3966535/15378408)], ![(-1196131/1708712), (631237/427178), (-288435/1708712)], ![(-10714873/1708712), (-5038805/1708712), (122271/427178)], ![(-3465547/1708712), (211062/213589), (1945273/1708712)], ![(-12322859/8543560), (63835/427178), (10517757/8543560)], ![(-82502/213589), (-60472/213589), (191274/213589)], ![(-1856147/1708712), (937471/427178), (-466955/1708712)], ![(-11374889/1708712), (-3813869/1708712), (77641/427178)], ![(-73752727/34174240), (9145705/6834848), (9179999/8543560)], ![(-38393579/17087120), (1371731/854356), (3185557/17087120)], ![(-3352195/1708712), (267359/213589), (514905/1708712)], ![(-536115/1708712), (325003/427178), (-109915/1708712)], ![(-633211/1708712), (-43657/427178), (1438637/1708712)], ![(-14833693/4271780), (-405881/854356), (627326/1067945)], ![(-76544729/49552648), (7511198/6194081), (5828179/49552648)], ![(3345327/11960984), (506763/2990246), (1852335/11960984)], ![0, 0, 0]],
![![(-604872023/18905674), (-985463409/37811348), (-412171445/37811348)], ![(-9220249393/1455736898), (215729121/2911473796), (-1818097795/2911473796)], ![(-1502278165/595528731), (1316170694/595528731), (159182636/595528731)], ![(-15773435/18905674), (50488927/37811348), (-8538237/37811348)], ![(-1138177795/264679436), (-454983085/529358872), (594295515/529358872)], ![(-271280439/132339718), (255453483/264679436), (298882935/264679436)], ![(-27010803/18905674), (6197263/37811348), (46767539/37811348)], ![(-4122816/9452837), (-3176276/9452837), (8265092/9452837)], ![(-24019067/18905674), (75595171/37811348), (-13289217/37811348)], ![(-1253616643/264679436), (-103495669/529358872), (527781795/529358872)], ![(-2344282041/1058717744), (2707323281/2117435488), (2224723033/2117435488)], ![(-20291304/9452837), (129464099/75622696), (17319529/75622696)], ![(-35385113/18905674), (50944873/37811348), (12841173/37811348)], ![(-7527803/18905674), (25382683/37811348), (-3787257/37811348)], ![(-8545519/18905674), (-7128997/37811348), (30528015/37811348)], ![(-51637223/18905674), (11752409/37811348), (34106861/37811348)], ![(-820976959/548264546), (1384696831/1096529092), (5206463/37811348)], ![(2768769/18905674), (7463853/264679436), (26020521/264679436)], ![0, 0, 0]],
![![(-398529/12278), (-10979855/417452), (-660301/59636)], ![(-6509709/212234), (-187395635/7215956), (-79229287/7215956)], ![(-496757/144705), (280151/163999), (-177053/2459985)], ![(-4363/96470), (1200729/655996), (244021/3279980)], ![(-293749/38588), (-4817105/1311992), (-278277/1311992)], ![(-47933/19294), (487043/655996), (635667/655996)], ![(-53711/19294), (-375975/655996), (480737/655996)], ![(-1283383/96470), (-1187497/163999), (-6399417/1639990)], ![(5857/96470), (1844917/655996), (500961/3279980)], ![(-289661/38588), (-3528729/1311992), (-175501/1311992)], ![(-387335/154352), (6029285/5247968), (4954185/5247968)], ![(-148199/38588), (980297/1311992), (-531963/1311992)], ![(-339763/96470), (269871/655996), (-912209/3279980)], ![(-14583/96470), (556541/655996), (-12919/3279980)], ![(-108071/19294), (-1915299/655996), (-722131/655996)], ![(-68399/19294), (-337301/655996), (367651/655996)], ![(-7373807/2797630), (11889377/19023884), (-27356771/95119420)], ![(-669681/675290), (-338067/655996), (-7286193/22959860)], ![0, 0, 0]],
![![(-94127787/2813965), (-199547625/7316309), (-411207117/36581545)], ![(-539714367/17687780), (-2364031875/91976456), (-5060774319/459882280)], ![(-16881479/5788728), (276823037/150506928), (14350685/150506928)], ![(499069/643192), (46976593/16722992), (6336465/16722992)], ![(-3526253/643192), (-38251985/16722992), (8000799/16722992)], ![(-2884507/643192), (-17804439/16722992), (9310793/16722992)], ![(-5368459/3215960), (-632795/16722992), (98846937/83614960)], ![(31598/80399), (384064/1045187), (1127502/1045187)], ![(751853/643192), (69844609/16722992), (7653505/16722992)], ![(-3273469/643192), (-15383969/16722992), (9317839/16722992)], ![(-36789827/12863840), (50304685/66891968), (304069361/334459840)], ![(-24579979/6431920), (9769349/33445984), (-30366263/167229920)], ![(-689225/58472), (-11931013/1520272), (-5811925/1520272)], ![(-1730195/643192), (-10599503/16722992), (9508305/16722992)], ![(535429/643192), (15271097/16722992), (19183097/16722992)], ![(-3895193/1607980), (3369139/8361496), (34995239/41807480)], ![(-91409929/18652568), (-905271101/484966768), (-597918941/484966768)], ![(-175473/4502344), (4785021/16722992), (99964395/117060944)], ![0, 0, 0]]
]
private def axisRadius : ℚ := (1/1024)
private def axisMix : Fin 2 → Fin 3 → Fin 4 → ℚ := ![
![![(47551156062809295791/350373897907568640000), (78397409997588659/297936988016640000), (1139950854333504587/4671651972100915200), (44689669147350799/125133534966988800)], ![(6455024082224484097/116791299302522880000), (33292787639755053/99312329338880000), (390461146376877829/1557217324033638400), (14964061063457363/41711178322329600)], ![(7143658448025331889/350373897907568640000), (110623459889017661/297936988016640000), (1127094687137941973/4671651972100915200), (45930338962397461/125133534966988800)]],
![![(9126871693686446743/210224338744541184000), (61827404444800507/178762192809984000), (697430718058095571/2802991183260549120), (27171834131932919/75080120980193280)], ![(26038521983367952843/210224338744541184000), (48938832691794607/178762192809984000), (678571167179818231/2802991183260549120), (5410065141224029/15016024196038656)], ![(166856851312784125421/1051121693722705920000), (212458872549715529/893810964049920000), (3525722091877165697/14014955916302745600), (132137161214524609/375400604900966400)]]
]

private abbrev Chart := Fin 19
private abbrev Action := Fin 4
private abbrev Coord := Fin 3

private def left (i : Chart) : ℚ := ends ⟨i.val, by omega⟩
private def right (i : Chart) : ℚ := ends ⟨i.val + 1, by omega⟩
private def width (i : Chart) : ℚ := right i - left i
private def arc (a : Action) (i j : Chart) : Prop := lower a i ≤ j.val ∧ j.val < upper a i
private instance (a : Action) (i j : Chart) : Decidable (arc a i j) := by unfold arc; infer_instance
private def weight (a : Action) (i j : Chart) : ℚ :=
  if arc a i j then width j / (mult a i * width i) else 0
private def cost (m : ℕ) : ℕ := if m = 9 ∨ m = 14 then 2 else 1
private def exponentStep (m : ℕ) : Fin 4 → ℕ :=
  if m = 2 then ![1, 0, 0, 0] else if m = 3 then ![0, 1, 0, 0] else
  if m = 5 then ![0, 0, 1, 0] else if m = 9 then ![0, 2, 0, 0] else ![1, 0, 0, 1]
private def imbalance (v : Fin 4 → ℕ) (j : Coord) : ℤ :=
  (v j.castSucc : ℤ) - (![31, 26, 11] j : ℤ) * (v 3 : ℤ)
private def reward (a : Action) (i : Chart) (j : Coord) : ℤ :=
  imbalance (exponentStep (mult a i)) j
private def scale (v : Fin 4 → ℕ) : ℕ := 2 ^ v 0 * 3 ^ v 1 * 5 ^ v 2 * 7 ^ v 3

set_option maxHeartbeats 1800000 in
private theorem chart_cert : ∀ i : Chart, 0 ≤ left i ∧ left i < right i ∧ right i ≤ 1 := by
  decide +kernel

set_option maxHeartbeats 3600000 in
private theorem edge_cert : ∀ a : Action, ∀ i j : Chart, arc a i j →
    (mult a i : ℚ) * left i - 1 ≤ left j ∧ right j ≤ (mult a i : ℚ) * right i - 1 := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem ordered_chart : ∀ i j : Chart, i < j → right i ≤ left j := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem mult_cert : ∀ a : Action, ∀ i : Chart,
    mult a i ∈ ({2,3,5,9,14} : Finset ℕ) ∧
    (∑ j : Fin 4, exponentStep (mult a i) j) = cost (mult a i) ∧
    scale (exponentStep (mult a i)) = mult a i := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem stochastic_cert : ∀ a : Action, ∀ i : Chart, ∑ j : Chart, weight a i j = 1 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem poisson_cert : ∀ a : Action, ∀ i : Chart, ∀ k : Coord,
    (reward a i k : ℚ) = cost (mult a i) * drift a k +
      corrector a i k - ∑ j : Chart, weight a i j * corrector a j k := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem corrector_bound : ∀ a : Action, ∀ i : Chart, ∀ k : Coord,
    |corrector a i k| ≤ 34 ∧ |drift a k| ≤ 1 ∧ |reward a i k| ≤ 31 := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem axis_cert : ∀ s : Fin 2, ∀ i : Coord,
    (∀ a : Action, 0 ≤ axisMix s i a) ∧ (∑ a : Action, axisMix s i a) = 1 ∧
    ∀ j : Coord, (∑ a : Action, axisMix s i a * drift a j) =
      if j = i then if s = 0 then axisRadius else -axisRadius else 0 := by
  decide +kernel

private theorem weight_nonneg (a : Action) (i j : Chart) : 0 ≤ weight a i j := by
  unfold weight
  split
  · apply div_nonneg
    · exact sub_nonneg.mpr (chart_cert j).2.1.le
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (chart_cert i).2.1.le)
  · exact le_rfl

private theorem weight_pos (a : Action) (i j : Chart) (h : arc a i j) : 0 < weight a i j := by
  rw [weight, if_pos h]
  apply div_pos (sub_pos.mpr (chart_cert j).2.1)
  refine mul_pos ?_ (sub_pos.mpr (chart_cert i).2.1)
  exact_mod_cast (show 0 < mult a i by have hh := (mult_cert a i).1; simp only [mem_insert, mem_singleton] at hh; omega)

private theorem mult_bounds (a : Action) (i : Chart) : 2 ≤ mult a i ∧ mult a i ≤ 14 := by
  have hh := (mult_cert a i).1
  simp only [mem_insert, mem_singleton] at hh
  omega

private theorem cost_bounds (m : ℕ) : 1 ≤ cost m ∧ cost m ≤ 2 := by
  unfold cost
  split <;> omega

private theorem scale_add (v w : Fin 4 → ℕ) : scale (v + w) = scale v * scale w := by
  simp only [scale, Pi.add_apply, pow_add]
  ac_rfl

private theorem imbalance_add (v w : Fin 4 → ℕ) (j : Coord) :
    imbalance (v + w) j = imbalance v j + imbalance w j := by
  simp only [imbalance, Pi.add_apply, Nat.cast_add]
  ring

private theorem no_overlap {i j : Chart} (hne : i ≠ j) {x : ℚ}
    (hi : x ∈ Set.Ico (left i) (right i)) (hj : x ∈ Set.Ico (left j) (right j)) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (not_lt_of_ge ((ordered_chart i j hlt).trans hj.1)) hi.2
  · exact (not_lt_of_ge ((ordered_chart j i hgt).trans hi.1)) hj.2

private theorem inverse_in_chart {a : Action} {i j : Chart} (h : arc a i j) {x : ℚ}
    (hx : x ∈ Set.Ico (left j) (right j)) : (x + 1) / mult a i ∈ Set.Ico (left i) (right i) := by
  have hm : (0 : ℚ) < mult a i := by exact_mod_cast (show 0 < mult a i from by have := (mult_bounds a i).1; omega)
  have he := edge_cert a i j h
  constructor
  · rw [le_div_iff₀ hm, mul_comm]
    linarith [hx.1, he.1]
  · rw [div_lt_iff₀ hm, mul_comm]
    linarith [hx.2, he.2]


private abbrev Tick := Chart × Bool
private abbrev HVec := Coord → ℤ

private def tickNext (a : Action) (s : Tick) (j : Chart) : Tick :=
  if s.2 then (s.1, false) else (j, decide (cost (mult a s.1) = 2))

private def tickWeight (a : Action) (s : Tick) (j : Chart) : ℝ :=
  if s.2 then (if j = s.1 then 1 else 0) else (weight a s.1 j : ℝ)

private def tickGain (a : Action) (s : Tick) (k : Coord) : ℤ :=
  if s.2 then 0 else reward a s.1 k

private def tickCorrect (a : Action) (s : Tick) (k : Coord) : ℝ :=
  (corrector a s.1 k : ℝ) - if s.2 then (drift a k : ℝ) else 0

private theorem tickWeight_nonneg (a : Action) (s : Tick) (j : Chart) :
    0 ≤ tickWeight a s j := by
  unfold tickWeight
  split
  · split <;> norm_num
  · exact_mod_cast weight_nonneg a s.1 j

private theorem tickWeight_mass (a : Action) (s : Tick) : ∑ j : Chart, tickWeight a s j = 1 := by
  rcases s with ⟨i, (_ | _)⟩
  · simp only [tickWeight, Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast stochastic_cert a i
  · simp [tickWeight]

private theorem tickGain_bound (a : Action) (s : Tick) (k : Coord) :
    |tickGain a s k| ≤ 31 := by
  unfold tickGain
  split
  · norm_num
  · exact (corrector_bound a s.1 k).2.2

private theorem tickCorrect_bound (a : Action) (s : Tick) (k : Coord) :
    |tickCorrect a s k| ≤ 35 := by
  have hc : |(corrector a s.1 k : ℝ)| ≤ 34 := by exact_mod_cast (corrector_bound a s.1 k).1
  have hd : |(drift a k : ℝ)| ≤ 1 := by exact_mod_cast (corrector_bound a s.1 k).2.1
  unfold tickCorrect
  split
  · exact (abs_sub _ _).trans (by linarith)
  · simpa only [sub_zero] using hc.trans (by norm_num : (34 : ℝ) ≤ 35)

private theorem tickPoisson (a : Action) (s : Tick) (k : Coord) :
    (tickGain a s k : ℝ) = (drift a k : ℝ) + tickCorrect a s k -
      ∑ j : Chart, tickWeight a s j * tickCorrect a (tickNext a s j) k := by
  rcases s with ⟨i, (_ | _)⟩
  · have h : (reward a i k : ℝ) = (cost (mult a i) : ℝ) * (drift a k : ℝ) +
          (corrector a i k : ℝ) - ∑ j : Chart, (weight a i j : ℝ) * (corrector a j k : ℝ) := by
      exact_mod_cast poisson_cert a i k
    have hw : ∑ j : Chart, (weight a i j : ℝ) = 1 := by exact_mod_cast stochastic_cert a i
    have hc := cost_bounds (mult a i)
    rcases (show cost (mult a i) = 1 ∨ cost (mult a i) = 2 by omega) with hc | hc
    · simpa [tickGain, tickCorrect, tickNext, tickWeight, hc] using h
    · simp [tickGain, tickCorrect, tickNext, tickWeight, hc, mul_sub, sum_sub_distrib,
        ← sum_mul, hw] at ⊢ h
      linarith
  · simp [tickGain, tickCorrect, tickNext, tickWeight]

private def tickRun (a : Action) : ℕ → Tick → HVec → (Tick → HVec → ℝ) → ℝ
  | 0, s, h, f => f s h
  | n+1, s, h, f => ∑ j : Chart, tickWeight a s j *
      tickRun a n (tickNext a s j) (h + tickGain a s) f

private theorem run_const (a : Action) (n : ℕ) (s : Tick) (h : HVec) (c : ℝ) :
    tickRun a n s h (fun _ _ => c) = c := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih => simp only [tickRun, ih, ← sum_mul, tickWeight_mass, one_mul]

private theorem run_add (a : Action) (n : ℕ) (s : Tick) (h : HVec) (f g : Tick → HVec → ℝ) :
    tickRun a n s h (fun t z => f t z + g t z) = tickRun a n s h f + tickRun a n s h g := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih => simp only [tickRun, ih, mul_add, sum_add_distrib]

private theorem run_mul (a : Action) (n : ℕ) (s : Tick) (h : HVec) (c : ℝ) (f : Tick → HVec → ℝ) :
    tickRun a n s h (fun t z => c * f t z) = c * tickRun a n s h f := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih => simp only [tickRun, ih, mul_left_comm _ c, ← mul_sum]

private theorem run_sum {α : Type*} (I : Finset α) (a : Action) (n : ℕ) (s : Tick) (h : HVec)
    (f : α → Tick → HVec → ℝ) :
    tickRun a n s h (fun t z => ∑ i ∈ I, f i t z) = ∑ i ∈ I, tickRun a n s h (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty, run_const]
  | @insert i I hi ih => simp only [sum_insert hi, run_add, ih]

private theorem run_mono (a : Action) (n : ℕ) (s : Tick) (h : HVec)
    (f g : Tick → HVec → ℝ) (bound : ∀ t z, (∀ k : Coord, |z k - h k| ≤ 31 * (n : ℤ)) → f t z ≤ g t z) :
    tickRun a n s h f ≤ tickRun a n s h g := by
  induction n generalizing s h with
  | zero =>
    apply bound
    intro k
    simp
  | succ n ih =>
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (tickWeight_nonneg a s j)
    apply ih
    intro t z hz
    apply bound t z
    intro k
    have hk : z k - h k = (z k - (h + tickGain a s) k) + tickGain a s k := by simp [Pi.add_apply]; ring
    rw [hk]
    exact (abs_add_le _ _).trans (by
      have hg := tickGain_bound a s k
      have hh := hz k
      push_cast
      linarith)

private theorem run_corrected (a : Action) (n : ℕ) (s : Tick) (h : HVec) (k : Coord) :
    tickRun a n s h (fun t z => (z k : ℝ) + tickCorrect a t k) =
      (h k : ℝ) + tickCorrect a s k + (n : ℝ) * (drift a k : ℝ) := by
  induction n generalizing s h with
  | zero => simp [tickRun]
  | succ n ih =>
    simp only [tickRun, ih, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib,
      ← sum_mul, tickWeight_mass, one_mul, Nat.cast_succ]
    have hp := tickPoisson a s k
    linarith

private theorem expected_gain (a : Action) (n : ℕ) (s : Tick) (h : HVec) (k : Coord) :
    |tickRun a n s h (fun _ z => (z k : ℝ) - (h k : ℝ)) - (n : ℝ) * (drift a k : ℝ)| ≤ 70 := by
  let E := tickRun a n s h (fun t _ => tickCorrect a t k)
  have eup : E ≤ 35 := by
    change tickRun a n s h (fun t _ => tickCorrect a t k) ≤ 35
    rw [← run_const a n s h 35]
    exact run_mono a n s h _ _ (fun t _ _ => (abs_le.mp (tickCorrect_bound a t k)).2)
  have elo : -35 ≤ E := by
    change -35 ≤ tickRun a n s h (fun t _ => tickCorrect a t k)
    rw [← run_const a n s h (-35)]
    exact run_mono a n s h _ _ (fun t _ _ => (abs_le.mp (tickCorrect_bound a t k)).1)
  have he := run_corrected a n s h k
  rw [run_add] at he
  change tickRun a n s h (fun _ z => (z k : ℝ)) + E = _ at he
  simp only [sub_eq_add_neg, run_add, run_const]
  have hc := abs_le.mp (tickCorrect_bound a s k)
  exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩


private noncomputable def dot (x : Coord → ℝ) (a : Action) : ℝ :=
  ∑ j : Coord, x j * (drift a j : ℝ)

private theorem axisRadius_pos : 0 < (axisRadius : ℝ) := by norm_num [axisRadius]

private theorem dot_choice (x : Coord → ℝ) :
    ∃ a : Action, dot x a ≤ -(axisRadius : ℝ) / 3 * ∑ j : Coord, |x j| := by
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Action) (dot x) Finset.univ_nonempty
  have hi (i : Coord) : dot x a ≤ -(axisRadius : ℝ) * |x i| := by
    let s : Fin 2 := if 0 ≤ x i then 1 else 0
    let w : Action → ℝ := fun b => axisMix s i b
    have wp (b : Action) : 0 ≤ w b := by unfold w; exact_mod_cast (axis_cert s i).1 b
    have wm : ∑ b : Action, w b = 1 := by unfold w; exact_mod_cast (axis_cert s i).2.1
    have wd (j : Coord) : (∑ b : Action, w b * (drift b j : ℝ)) =
        if j = i then if s = 0 then (axisRadius : ℝ) else -(axisRadius : ℝ) else 0 := by
      unfold w
      by_cases hj : j = i <;> by_cases hs : s = 0 <;>
        have h := (axis_cert s i).2.2 j <;> simp only [hj, hs, if_true, if_false] at h ⊢ <;>
        exact_mod_cast h
    calc
      dot x a = ∑ b : Action, w b * dot x a := by rw [← sum_mul, wm, one_mul]
      _ ≤ ∑ b : Action, w b * dot x b :=
        sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left (hmin b hb) (wp b))
      _ = ∑ j : Coord, x j * (∑ b : Action, w b * (drift b j : ℝ)) := by
        simp only [dot, mul_sum, mul_left_comm (w _) (x _)]
        exact sum_comm
      _ = -(axisRadius : ℝ) * |x i| := by
        simp only [wd, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        by_cases hx : 0 ≤ x i
        · simp [s, hx, abs_of_nonneg hx]
          ring
        · simp [s, hx, abs_of_neg (lt_of_not_ge hx), mul_comm]
  refine ⟨a, ?_⟩
  have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset Coord)) => hi i)
  rw [← mul_sum] at hh
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
  linarith

private noncomputable def potential (lam : ℝ) (h : HVec) : ℝ :=
  ∑ j : Coord, (Real.exp (lam * (h j : ℝ)) + Real.exp (-(lam * (h j : ℝ))))

private noncomputable def grad (lam : ℝ) (h : HVec) (j : Coord) : ℝ :=
  Real.exp (lam * (h j : ℝ)) - Real.exp (-(lam * (h j : ℝ)))

private theorem pot_nonneg (lam : ℝ) (h : HVec) : 0 ≤ potential lam h := by
  exact sum_nonneg (fun j _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

private theorem pot_zero (lam : ℝ) : potential lam 0 = 6 := by
  norm_num [potential]

private theorem gap (v : ℝ) : Real.exp v + Real.exp (-v) ≤ |Real.exp v - Real.exp (-v)| + 2 := by
  by_cases hv : 0 ≤ v
  · have hh : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
    have ht : Real.exp (-v) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith
  · have hh : Real.exp v ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
    have ht : Real.exp v ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith

private theorem pot_grad (lam : ℝ) (h : HVec) : potential lam h ≤ (∑ j : Coord, |grad lam h j|) + 6 := by
  unfold potential grad
  have hh := sum_le_sum (fun j (_ : j ∈ (univ : Finset Coord)) => gap (lam * (h j : ℝ)))
  rw [sum_add_distrib] at hh ⊢
  rw [sum_add_distrib] at hh
  norm_num at hh ⊢
  exact hh

private theorem small_exp {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y^2 := by
  have hh := (abs_le.mp (Real.exp_bound hy (n := 2) (by decide))).2
  simp [Finset.sum_range_succ, sq_abs] at hh
  nlinarith

private theorem exp_shift {lam B x y : ℝ} (hlam : 0 ≤ lam) (_hB : 0 ≤ B)
    (hy : |y| ≤ B) (hsmall : lam * B ≤ 1) :
    Real.exp (lam * (x+y)) ≤ Real.exp (lam*x) + lam * (Real.exp (lam*x) * y) + (lam*B)^2 * Real.exp (lam*x) := by
  have hby : |lam*y| ≤ lam*B := by rw [abs_mul, abs_of_nonneg hlam]; gcongr
  have h0 := small_exp (hby.trans hsmall)
  have hp : (lam*y)^2 ≤ (lam*B)^2 := by
    rw [← sq_abs (lam*y)]
    gcongr
  rw [mul_add, Real.exp_add]
  calc
    _ ≤ Real.exp (lam*x) * (1 + lam*y + (lam*y)^2) := mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)
    _ ≤ Real.exp (lam*x) * (1 + lam*y + (lam*B)^2) := by gcongr
    _ = _ := by ring

private theorem pot_pointwise {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hsmall : lam*B ≤ 1)
    (h z : HVec) (hz : ∀ j : Coord, |(z j : ℝ) - (h j : ℝ)| ≤ B) :
    potential lam z ≤ potential lam h + lam * (∑ j : Coord, grad lam h j * ((z j : ℝ) - (h j : ℝ))) +
      (lam*B)^2 * potential lam h := by
  unfold potential
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  let x : ℝ := h j
  let d : ℝ := (z j : ℝ) - x
  have h1 := exp_shift (x := x) hlam hB (hz j) hsmall
  have h2 := exp_shift (x := -x) hlam hB (y := -d) (by rw [abs_neg]; exact hz j) hsmall
  have he : x + d = (z j : ℝ) := by dsimp [d]; ring
  have hn : lam * (-x + -d) = -(lam * (z j : ℝ)) := by rw [← he]; ring
  rw [he] at h1
  rw [hn] at h2
  change _ ≤ Real.exp (lam*x) + Real.exp (-(lam*x)) + lam * ((Real.exp (lam*x) - Real.exp (-(lam*x))) * d)
    + (lam*B)^2 * (Real.exp (lam*x) + Real.exp (-(lam*x)))
  calc
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [mul_neg lam x]; ring

private def packetSize : ℕ := 220000

private noncomputable def packetLambda : ℝ := 1 / (2 * ((31 * (packetSize : ℝ)) + 1)^2)

private theorem packetLambda_bounds : 0 < packetLambda ∧ packetLambda ≤ 1 := by
  unfold packetLambda packetSize
  norm_num

private theorem policy_exists (h : HVec) :
    ∃ a : Action, dot (grad packetLambda h) a ≤ -(axisRadius : ℝ) / 3 * ∑ j : Coord, |grad packetLambda h j| :=
  dot_choice _

private noncomputable def policy (h : HVec) : Action := (policy_exists h).choose

private theorem packet_gain (s : Tick) (h : HVec) :
    (∑ j : Coord, grad packetLambda h j *
      tickRun (policy h) packetSize s h (fun _ z => (z j : ℝ) - (h j : ℝ))) ≤
      -(∑ j : Coord, |grad packetLambda h j|) := by
  let a := policy h
  let E (j : Coord) := tickRun a packetSize s h (fun _ z => (z j : ℝ) - (h j : ℝ))
  let x := grad packetLambda h
  have hN : 71 ≤ (packetSize : ℝ) * (axisRadius : ℝ) / 3 := by norm_num [packetSize, axisRadius]
  have hab (j : Coord) : x j * (E j - (packetSize : ℝ) * (drift a j : ℝ)) ≤ 70 * |x j| := by
    calc
      _ ≤ |x j * (E j - (packetSize : ℝ) * (drift a j : ℝ))| := le_abs_self _
      _ = |x j| * |E j - (packetSize : ℝ) * (drift a j : ℝ)| := abs_mul _ _
      _ ≤ |x j| * 70 := mul_le_mul_of_nonneg_left (expected_gain a packetSize s h j) (abs_nonneg _)
      _ = _ := mul_comm _ _
  change (∑ j : Coord, x j * E j) ≤ -(∑ j : Coord, |x j|)
  have hdot := (policy_exists h).choose_spec
  change dot x a ≤ -(axisRadius : ℝ) / 3 * ∑ j : Coord, |x j| at hdot
  have hx : 0 ≤ ∑ j : Coord, |x j| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hdot' := mul_le_mul_of_nonneg_left hdot (show (0 : ℝ) ≤ packetSize from Nat.cast_nonneg _)
  have hNd := mul_le_mul_of_nonneg_right hN hx
  calc
    _ = ∑ j : Coord, x j * (E j - (packetSize : ℝ) * (drift a j : ℝ)) + (packetSize : ℝ) * dot x a := by
      rw [dot, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ 70 * (∑ j : Coord, |x j|) + (packetSize : ℝ) * dot x a := by
      rw [mul_sum _ _ (70 : ℝ)]
      exact add_le_add (sum_le_sum (fun j _ => hab j)) le_rfl
    _ ≤ _ := by linarith

private theorem packet_drift (s : Tick) (h : HVec) :
    tickRun (policy h) packetSize s h (fun _ z => potential packetLambda z) ≤
      (1-packetLambda/2) * potential packetLambda h + 6*packetLambda := by
  let lam : ℝ := packetLambda
  let B : ℝ := 31 * (packetSize : ℝ)
  have hlam : 0 < lam := packetLambda_bounds.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : lam*B ≤ 1 := by norm_num [lam,B,packetLambda,packetSize]
  have hsq : (lam*B)^2 ≤ lam/2 := by norm_num [lam,B,packetLambda,packetSize]
  change tickRun (policy h) packetSize s h (fun _ z => potential lam z) ≤ _
  calc
    _ ≤ tickRun (policy h) packetSize s h (fun _ z =>
      potential lam h + lam * (∑ j : Coord, grad lam h j * ((z j : ℝ) - (h j : ℝ))) + (lam*B)^2 * potential lam h) := by
        apply run_mono
        intro _ z hz
        apply pot_pointwise hlam.le hB hs h z
        intro j
        dsimp only [B]
        exact_mod_cast hz j
    _ = potential lam h + lam * (∑ j : Coord, grad lam h j *
      tickRun (policy h) packetSize s h (fun _ z => (z j : ℝ) - (h j : ℝ))) + (lam*B)^2 * potential lam h := by
        simp only [run_add, run_const, run_mul, run_sum]
    _ ≤ (1-lam/2) * potential lam h + 6*lam := by
        have hh := mul_le_mul_of_nonneg_left (packet_gain s h) hlam.le
        have hpg := mul_le_mul_of_nonneg_left (pot_grad lam h) hlam.le
        have hp := mul_le_mul_of_nonneg_right hsq (pot_nonneg lam h)
        dsimp only [lam] at *
        linarith

private noncomputable def walkRun : ℕ → Tick → HVec → (Tick → HVec → ℝ) → ℝ
  | 0, s, h, f => f s h
  | t+1, s, h, f => walkRun t s h (fun z k => tickRun (policy k) packetSize z k f)

private theorem walk_const (t : ℕ) (s : Tick) (h : HVec) (c : ℝ) : walkRun t s h (fun _ _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [walkRun, run_const] using ih

private theorem walk_add (t : ℕ) (s : Tick) (h : HVec) (f g : Tick → HVec → ℝ) :
    walkRun t s h (fun z k => f z k + g z k) = walkRun t s h f + walkRun t s h g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [walkRun, run_add, ih]

private theorem walk_mul (t : ℕ) (s : Tick) (h : HVec) (c : ℝ) (f : Tick → HVec → ℝ) :
    walkRun t s h (fun z k => c * f z k) = c * walkRun t s h f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp only [walkRun, run_mul, ih]

private theorem walk_mono (t : ℕ) (s : Tick) (h : HVec) (f g : Tick → HVec → ℝ)
    (hle : ∀ z k, f z k ≤ g z k) : walkRun t s h f ≤ walkRun t s h g := by
  induction t generalizing f g with
  | zero => exact hle s h
  | succ t ih =>
    exact ih _ _ (fun z k => run_mono (policy k) packetSize z k _ _ (fun u v _ => hle u v))

private theorem walk_budget (t : ℕ) (s : Tick) :
    walkRun t s 0 (fun _ z => potential packetLambda z) ≤ 12 := by
  induction t with
  | zero => norm_num [walkRun, pot_zero]
  | succ t ih =>
    simp only [walkRun]
    calc
      _ ≤ walkRun t s 0 (fun _ h => (1-packetLambda/2) * potential packetLambda h + 6*packetLambda) :=
        walk_mono t s 0 _ _ packet_drift
      _ = (1-packetLambda/2) * walkRun t s 0 (fun _ h => potential packetLambda h) + 6*packetLambda := by
        simp only [walk_add, walk_mul, walk_const]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-packetLambda/2 by linarith [packetLambda_bounds.2])
        linarith

private theorem compact_probability (s : Tick) : ∃ R : ℕ, ∀ t : ℕ,
    (1/2 : ℝ) ≤ walkRun t s 0 (fun _ z => if ∀ j : Coord, |z j| ≤ (R : ℤ) then 1 else 0) := by
  obtain ⟨R, hR⟩ := exists_nat_ge ((24 : ℝ) / packetLambda)
  refine ⟨R, fun t => ?_⟩
  have hlam := packetLambda_bounds.1
  have hr : (24 : ℝ) ≤ packetLambda * (R : ℝ) := by
    have hh := (div_le_iff₀ hlam).mp hR
    linarith
  let good : Tick → HVec → ℝ := fun _ z => if ∀ j : Coord, |z j| ≤ (R : ℤ) then 1 else 0
  change _ ≤ walkRun t s 0 good
  have hbad : walkRun t s 0 (fun u z => 24 * (1-good u z)) ≤ 12 := by
    apply (walk_mono t s 0 _ (fun _ z => potential packetLambda z) ?_).trans (walk_budget t s)
    intro u z
    dsimp only [good]
    split_ifs with hz
    · simpa using pot_nonneg packetLambda z
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      have hh : (R : ℝ) < |(z j : ℝ)| := by exact_mod_cast hj
      have hh' : 24 ≤ |packetLambda * (z j : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hlam.le]
        exact hr.trans (mul_le_mul_of_nonneg_left hh.le hlam.le)
      have hn := Real.add_one_le_exp |packetLambda * (z j : ℝ)|
      have hp := Real.exp_abs_le (packetLambda * (z j : ℝ))
      have he : Real.exp (packetLambda * (z j : ℝ)) + Real.exp (-(packetLambda * (z j : ℝ))) ≤ potential packetLambda z := by
        unfold potential
        exact single_le_sum (f := fun i : Coord => Real.exp (packetLambda * (z i : ℝ)) + Real.exp (-(packetLambda * (z i : ℝ)))) (fun i (_ : i ∈ (univ : Finset Coord)) =>
          add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mem_univ j)
      linarith
  simp only [sub_eq_add_neg, ← neg_one_mul (good _ _), walk_mul, walk_add, walk_const] at hbad
  linarith


private structure Frame where
  stamp : Tick
  primeExp : Fin 4 → ℕ
  shift : ℕ
  deriving DecidableEq

private def Frame.slope (f : Frame) : ℕ := scale f.primeExp
private def Frame.deviation (f : Frame) : HVec := imbalance f.primeExp
private def Frame.level (f : Frame) : ℕ := ∑ k : Fin 4, f.primeExp k
private def Frame.num (f : Frame) : ℕ := 17 * f.slope - f.shift
private def Frame.domain (f : Frame) : Set ℚ :=
  {x | (f.slope : ℚ) * x - (f.shift : ℚ) ∈ Set.Ico (left f.stamp.1) (right f.stamp.1)}
private noncomputable def Frame.density (f : Frame) : ℝ := (width f.stamp.1 : ℝ) / (f.slope : ℝ)

private theorem Frame.slope_pos (f : Frame) : 0 < f.slope := by
  unfold Frame.slope scale
  positivity

private theorem Frame.domain_nonempty (f : Frame) : f.domain.Nonempty := by
  refine ⟨(left f.stamp.1 + f.shift) / f.slope, ?_⟩
  have hf : (f.slope : ℚ) ≠ 0 := by exact_mod_cast f.slope_pos.ne'
  change _ ∈ Set.Ico (left f.stamp.1) (right f.stamp.1)
  rw [mul_div_cancel₀ _ hf, add_sub_cancel_right]
  exact ⟨le_rfl, (chart_cert f.stamp.1).2.1⟩

private theorem Frame.density_pos (f : Frame) : 0 < f.density := by
  unfold Frame.density
  have hw : 0 < width f.stamp.1 := sub_pos.mpr (chart_cert f.stamp.1).2.1
  exact div_pos (by exact_mod_cast hw) (by exact_mod_cast f.slope_pos)

private def Frame.pending (f : Frame) : ℕ := if f.stamp.2 then 1 else 0

private def legal (a : Action) (f : Frame) (j : Chart) : Prop :=
  if f.stamp.2 then j = f.stamp.1 else arc a f.stamp.1 j
private instance (a : Action) (f : Frame) (j : Chart) : Decidable (legal a f j) := by
  unfold legal
  split <;> infer_instance

private def stepFrame (a : Action) (f : Frame) (j : Chart) : Frame :=
  let m := mult a f.stamp.1
  { stamp := tickNext a f.stamp j
    primeExp := if f.stamp.2 then f.primeExp else f.primeExp + exponentStep m
    shift := if f.stamp.2 then f.shift else m * f.shift + 1 }

private theorem stepFrame_deviation (a : Action) (f : Frame) (j : Chart) :
    (stepFrame a f j).deviation = f.deviation + tickGain a f.stamp := by
  ext k
  by_cases hp : f.stamp.2 = true
  · simp [Frame.deviation, stepFrame, tickGain, hp]
  · simp [Frame.deviation, stepFrame, tickGain, hp, reward, imbalance_add]

private theorem stepFrame_slope (a : Action) (f : Frame) (j : Chart) :
    (stepFrame a f j).slope = if f.stamp.2 then f.slope else f.slope * mult a f.stamp.1 := by
  by_cases hp : f.stamp.2 = true
  · simp [stepFrame, Frame.slope, hp]
  · simp [stepFrame, Frame.slope, hp, scale_add, (mult_cert a f.stamp.1).2.2]

private theorem stepFrame_level (a : Action) (f : Frame) (j : Chart) :
    (stepFrame a f j).level + f.pending = f.level + 1 + (stepFrame a f j).pending := by
  have hm := (mult_cert a f.stamp.1).2.1
  have hc := cost_bounds (mult a f.stamp.1)
  by_cases hp : f.stamp.2 = true
  · simp [Frame.level, Frame.pending, stepFrame, tickNext, hp]
  · rcases (show cost (mult a f.stamp.1) = 1 ∨ cost (mult a f.stamp.1) = 2 by omega) with hb | hb <;>
      simp [Frame.level, Frame.pending, stepFrame, tickNext, hp, Pi.add_apply, sum_add_distrib, hm, hb, Nat.add_assoc]

private theorem stepFrame_subset (a : Action) (f : Frame) (j : Chart) (hj : legal a f j) :
    (stepFrame a f j).domain ⊆ f.domain := by
  intro x hx
  by_cases hp : f.stamp.2 = true
  · simpa [Frame.domain, Frame.slope, stepFrame, tickNext, hp] using hx
  · have ha : arc a f.stamp.1 j := by simpa [legal, hp] using hj
    let m : ℚ := mult a f.stamp.1
    let y : ℚ := (f.slope : ℚ) * x - f.shift
    have hm : 0 < m := by
      change (0 : ℚ) < mult a f.stamp.1
      exact_mod_cast (show 0 < mult a f.stamp.1 from by have := (mult_bounds a f.stamp.1).1; omega)
    have heq : ((stepFrame a f j).slope : ℚ) * x - ((stepFrame a f j).shift : ℚ) = m * y - 1 := by
      rw [stepFrame_slope, if_neg hp]
      simp [stepFrame, hp, Nat.cast_add, Nat.cast_mul, m, y]
      ring
    have hmem : m * y - 1 ∈ Set.Ico (left j) (right j) := by
      change ((stepFrame a f j).slope : ℚ) * x - ((stepFrame a f j).shift : ℚ) ∈ Set.Ico (left (stepFrame a f j).stamp.1) (right (stepFrame a f j).stamp.1) at hx
      rw [heq] at hx
      simpa [stepFrame, tickNext, hp] using hx
    have hy := inverse_in_chart ha hmem
    have hyeq : (m*y - 1 + 1) / m = y := by rw [sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ hm.ne']
    rw [hyeq] at hy
    exact hy

private theorem stepFrame_disjoint (a : Action) (f : Frame) (j k : Chart)
    (hj : legal a f j) (hk : legal a f k) (hne : j ≠ k) :
    Disjoint (stepFrame a f j).domain (stepFrame a f k).domain := by
  by_cases hp : f.stamp.2 = true
  · have ej : j = f.stamp.1 := by simpa [legal, hp] using hj
    have ek : k = f.stamp.1 := by simpa [legal, hp] using hk
    exact (hne (ej.trans ek.symm)).elim
  · rw [Set.disjoint_left]
    intro x hx hy
    change ((stepFrame a f j).slope : ℚ) * x - ((stepFrame a f j).shift : ℚ) ∈ Set.Ico (left (stepFrame a f j).stamp.1) (right (stepFrame a f j).stamp.1) at hx
    change ((stepFrame a f k).slope : ℚ) * x - ((stepFrame a f k).shift : ℚ) ∈ Set.Ico (left (stepFrame a f k).stamp.1) (right (stepFrame a f k).stamp.1) at hy
    rw [stepFrame_slope, if_neg hp] at hx hy
    simp [stepFrame, tickNext, hp] at hx hy
    exact no_overlap hne hx hy

private theorem tickWeight_illegal (a : Action) (f : Frame) (j : Chart) (hj : ¬legal a f j) :
    tickWeight a f.stamp j = 0 := by
  by_cases hp : f.stamp.2 = true
  · have hh : j ≠ f.stamp.1 := by simpa [legal, hp] using hj
    simp [tickWeight, hp, hh]
  · have hh : ¬arc a f.stamp.1 j := by simpa [legal, hp] using hj
    simp [tickWeight, weight, hp, hh]

private theorem stepFrame_density (a : Action) (f : Frame) (j : Chart) (hj : legal a f j) :
    (stepFrame a f j).density = f.density * tickWeight a f.stamp j := by
  by_cases hp : f.stamp.2 = true
  · have hh : j = f.stamp.1 := by simpa [legal, hp] using hj
    simp [tickWeight, Frame.density, Frame.slope, stepFrame, tickNext, hp, hh]
  · have hh : arc a f.stamp.1 j := by simpa [legal, hp] using hj
    have hf : (f.slope : ℝ) ≠ 0 := by exact_mod_cast f.slope_pos.ne'
    have hw' : 0 < width f.stamp.1 := sub_pos.mpr (chart_cert f.stamp.1).2.1
    have hw : (width f.stamp.1 : ℝ) ≠ 0 := by exact_mod_cast hw'.ne'
    have hm' : 0 < mult a f.stamp.1 := (by have := (mult_bounds a f.stamp.1).1; omega)
    have hm : (mult a f.stamp.1 : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
    unfold Frame.density
    rw [stepFrame_slope, if_neg hp]
    simp only [Nat.cast_mul, tickWeight, hp, weight, hh, if_true, Rat.cast_div,
      Rat.cast_mul, Rat.cast_natCast, stepFrame, tickNext]
    simp only [Bool.false_eq_true, if_false]
    field_simp [hf, hw, hm]


private abbrev Separated (S : Finset Frame) := (↑S : Set Frame).PairwiseDisjoint Frame.domain

private def legalCharts (a : Action) (f : Frame) : Finset Chart := univ.filter (legal a f)
private def children (a : Action) (f : Frame) : Finset Frame := (legalCharts a f).image (stepFrame a f)

private theorem mem_children {a : Action} {f g : Frame} : g ∈ children a f ↔
    ∃ j : Chart, legal a f j ∧ stepFrame a f j = g := by
  simp [children, legalCharts]

private theorem legal_step_inj (a : Action) (f : Frame) :
    Set.InjOn (stepFrame a f) (↑(legalCharts a f) : Set Chart) := by
  intro j hj k hk he
  by_contra hn
  have hd := stepFrame_disjoint a f j k (by simpa [legalCharts] using hj) (by simpa [legalCharts] using hk) hn
  rw [he, disjoint_self] at hd
  exact (stepFrame a f k).domain_nonempty.ne_empty hd

private theorem children_subset {a : Action} {f g : Frame} (hg : g ∈ children a f) :
    g.domain ⊆ f.domain := by
  obtain ⟨j, hj, rfl⟩ := mem_children.mp hg
  exact stepFrame_subset a f j hj

private theorem children_sep (a : Action) (f : Frame) : Separated (children a f) := by
  intro g hg u hu hne
  obtain ⟨j, hj, rfl⟩ := mem_children.mp hg
  obtain ⟨k, hk, rfl⟩ := mem_children.mp hu
  exact stepFrame_disjoint a f j k hj hk (fun he => hne (congrArg (stepFrame a f) he))

private theorem separated_biUnion (S : Finset Frame) (C : Frame → Finset Frame) (hs : Separated S)
    (hc : ∀ f ∈ S, Separated (C f)) (hsub : ∀ f ∈ S, ∀ g ∈ C f, g.domain ⊆ f.domain) :
    Separated (S.biUnion C) := by
  intro g hg u hu hne
  obtain ⟨f, hf, hgf⟩ := mem_biUnion.mp hg
  obtain ⟨k, hk, huk⟩ := mem_biUnion.mp hu
  by_cases he : f = k
  · subst k
    exact hc f hf hgf huk hne
  · exact (hs hf hk he).mono (hsub f hf g hgf) (hsub k hk u huk)

private theorem frontier_disjoint (S : Finset Frame) (C : Frame → Finset Frame) (hs : Separated S)
    (hsub : ∀ f ∈ S, ∀ g ∈ C f, g.domain ⊆ f.domain) :
    (↑S : Set Frame).PairwiseDisjoint C := by
  intro f hf k hk hne
  change Disjoint (C f) (C k)
  rw [Finset.disjoint_left]
  intro g hg hg'
  obtain ⟨x, hx⟩ := g.domain_nonempty
  exact Set.disjoint_left.mp (hs hf hk hne) (hsub f hf g hg hx) (hsub k hk g hg' hx)

private theorem children_weight (a : Action) (f : Frame) (φ : Frame → ℝ) :
    (∑ g ∈ children a f, g.density * φ g) =
      f.density * ∑ j : Chart, tickWeight a f.stamp j * φ (stepFrame a f j) := by
  unfold children
  rw [sum_image (legal_step_inj a f)]
  calc
    _ = ∑ j ∈ legalCharts a f, f.density * (tickWeight a f.stamp j * φ (stepFrame a f j)) := by
      apply sum_congr rfl
      intro j hj
      rw [stepFrame_density a f j (by simpa [legalCharts] using hj), mul_assoc]
    _ = _ := by
      rw [← mul_sum]
      congr 1
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      have hh : ¬legal a f j := by simpa [legalCharts] using hj
      rw [tickWeight_illegal a f j hh, zero_mul]

private def tickFront (a : Action) : ℕ → Frame → Finset Frame
  | 0, f => {f}
  | n+1, f => (children a f).biUnion (tickFront a n)

private theorem tickFront_properties (a : Action) (n : ℕ) (f : Frame) :
    Separated (tickFront a n f) ∧ ∀ g ∈ tickFront a n f, g.domain ⊆ f.domain := by
  induction n generalizing f with
  | zero =>
    constructor
    · simp [Separated, tickFront]
    · intro g hg
      have he : g = f := by simpa [tickFront] using hg
      subst g
      exact Set.Subset.rfl
  | succ n ih =>
    rw [tickFront]
    exact ⟨separated_biUnion _ _ (children_sep a f) (fun u _ => (ih u).1) (fun u _ => (ih u).2),
      fun g hg => by
        obtain ⟨u, hu, hg⟩ := mem_biUnion.mp hg
        exact ((ih u).2 g hg).trans (children_subset hu)⟩

private theorem tickFront_weight (a : Action) (n : ℕ) (f : Frame) (φ : Tick → HVec → ℝ) :
    (∑ g ∈ tickFront a n f, g.density * φ g.stamp g.deviation) =
      f.density * tickRun a n f.stamp f.deviation φ := by
  induction n generalizing f with
  | zero => simp [tickFront, tickRun]
  | succ n ih =>
    rw [tickFront, sum_biUnion (frontier_disjoint _ _ (children_sep a f) (fun u _ => (tickFront_properties a n u).2))]
    simp only [ih, tickRun]
    rw [children_weight]
    have hs (j : Chart) : (stepFrame a f j).stamp = tickNext a f.stamp j := rfl
    simp only [stepFrame_deviation, hs]

private theorem tickFront_induct {P : Frame → Prop} (a : Action) (n : ℕ) (f : Frame) (hP : P f)
    (hstep : ∀ u, P u → ∀ j, legal a u j → P (stepFrame a u j)) : ∀ g ∈ tickFront a n f, P g := by
  induction n generalizing f with
  | zero => intro g hg; have he : g = f := by simpa [tickFront] using hg
            simpa [he] using hP
  | succ n ih =>
    intro g hg
    obtain ⟨u, hu, hg⟩ := mem_biUnion.mp hg
    obtain ⟨j, hj, rfl⟩ := mem_children.mp hu
    exact ih _ (hstep _ hP _ hj) g hg

private theorem tickFront_level (a : Action) (n : ℕ) (f : Frame) {g : Frame} (hg : g ∈ tickFront a n f) :
    g.level + f.pending = f.level + n + g.pending := by
  induction n generalizing f g with
  | zero => simp_all [tickFront]
  | succ n ih =>
    obtain ⟨u, hu, hg⟩ := mem_biUnion.mp hg
    obtain ⟨j, hj, rfl⟩ := mem_children.mp hu
    have h₁ := stepFrame_level a f j
    have h₂ := ih _ hg
    omega

private noncomputable def packetFront (f : Frame) : Finset Frame := tickFront (policy f.deviation) packetSize f

private noncomputable def walkFront (f : Frame) : ℕ → Finset Frame
  | 0 => {f}
  | t+1 => (walkFront f t).biUnion packetFront

private theorem walkFront_sep (f : Frame) (t : ℕ) : Separated (walkFront f t) := by
  induction t with
  | zero => simp [walkFront, Separated]
  | succ t ih =>
    rw [walkFront]
    exact separated_biUnion _ _ ih (fun u _ => (tickFront_properties _ _ u).1)
      (fun u _ => (tickFront_properties _ _ u).2)

private theorem walkFront_weight (t : ℕ) (f : Frame) (φ : Tick → HVec → ℝ) :
    (∑ g ∈ walkFront f t, g.density * φ g.stamp g.deviation) =
      f.density * walkRun t f.stamp f.deviation φ := by
  induction t generalizing φ with
  | zero => simp [walkFront, walkRun]
  | succ t ih =>
    rw [walkFront, sum_biUnion (frontier_disjoint _ packetFront (walkFront_sep f t) (fun u _ => (tickFront_properties _ _ u).2))]
    simp only [packetFront, tickFront_weight, walkRun]
    exact ih (fun s h => tickRun (policy h) packetSize s h φ)

private theorem walkFront_induct {P : Frame → Prop} (t : ℕ) (f : Frame) (hP : P f)
    (hstep : ∀ u, P u → ∀ a j, legal a u j → P (stepFrame a u j)) : ∀ g ∈ walkFront f t, P g := by
  induction t with
  | zero => intro g hg; have he : g = f := by simpa [walkFront] using hg
            simpa [he] using hP
  | succ t ih =>
    intro g hg
    obtain ⟨u, hu, hg⟩ := mem_biUnion.mp hg
    exact tickFront_induct _ _ _ (ih _ hu) (fun u h j => hstep u h _ j) g hg

private theorem walkFront_level (f : Frame) (t : ℕ) {g : Frame} (hg : g ∈ walkFront f t) :
    g.level + f.pending = f.level + t * packetSize + g.pending := by
  induction t generalizing g with
  | zero => simp_all [walkFront]
  | succ t ih =>
    obtain ⟨u, hu, hg⟩ := mem_biUnion.mp hg
    have h₁ := ih hu
    have h₂ := tickFront_level _ _ _ hg
    rw [Nat.succ_mul]
    omega


private def start : Frame := ⟨(0, false), 0, 0⟩

private theorem start_deviation : start.deviation = 0 := by
  ext j
  simp [start, Frame.deviation, imbalance]

private theorem start_level : start.level = 0 := by simp [start, Frame.level]
private theorem start_pending : start.pending = 0 := rfl
private theorem start_slope : start.slope = 1 := by simp [start, Frame.slope, scale]

private theorem generated_invariant (S : Set ℕ) (h17 : 17 ∈ S)
    (hclosed : ∀ a i x, 17 ≤ x → x ∈ S → mult a i * x - 1 ∈ S) (t : ℕ) :
    ∀ g ∈ walkFront start t, g.shift + 17 ≤ 17 * g.slope ∧ g.num ∈ S := by
  apply walkFront_induct (P := fun g => g.shift + 17 ≤ 17 * g.slope ∧ g.num ∈ S) t start
  · have hs : start.shift = 0 := rfl
    simpa [Frame.num, start_slope, hs] using h17
  · rintro u ⟨hu, hmem⟩ a j _
    by_cases hp : u.stamp.2 = true
    · simpa [Frame.num, stepFrame, Frame.slope, hp] using And.intro hu hmem
    · have hnum : u.num + u.shift = 17 * u.slope := Nat.sub_add_cancel (by omega)
      let m := mult a u.stamp.1
      have hm : 2 ≤ m := (mult_bounds a u.stamp.1).1
      have hlarge : 17 ≤ u.num := by omega
      have hm2 := Nat.mul_le_mul hm hlarge
      have he := congrArg (m * ·) hnum
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 17, Nat.mul_assoc,
        Nat.mul_comm m u.slope] at he
      have hs : (stepFrame a u j).shift = m * u.shift + 1 := by simp [stepFrame, hp, m]
      have hn : (stepFrame a u j).slope = u.slope * m := by simp [stepFrame_slope, hp, m]
      constructor
      · omega
      · have hb : (stepFrame a u j).num = m * u.num - 1 := by
          change 17 * (stepFrame a u j).slope - (stepFrame a u j).shift = m * u.num - 1
          omega
        rw [hb]
        exact hclosed a u.stamp.1 u.num hlarge hmem

private def exponentCenter (n : ℕ) : Fin 4 → ℕ := ![31*n, 26*n, 11*n, n]
private def widthExp (R : ℕ) : ℕ := 100 * (R+1)
private def slack (R : ℕ) : ℕ := scale (fun _ => widthExp R)
private def centerSlope (n : ℕ) : ℕ := scale (exponentCenter n)

private theorem centerSlope_pos (n : ℕ) : 0 < centerSlope n := by
  unfold centerSlope scale
  positivity

private theorem slack_pos (R : ℕ) : 0 < slack R := by
  unfold slack scale
  positivity

private theorem exponent_band (R n : ℕ) (f : Frame)
    (hlevel : f.level = 69 * n + f.pending) (hh : ∀ j, |f.deviation j| ≤ (R : ℤ)) :
    ∀ j, f.primeExp j ≤ exponentCenter n j + widthExp R ∧
      exponentCenter n j ≤ f.primeExp j + widthExp R := by
  have hp : f.pending ≤ 1 := by unfold Frame.pending; split <;> omega
  have e0 := abs_le.mp (hh 0)
  have e1 := abs_le.mp (hh 1)
  have e2 := abs_le.mp (hh 2)
  change -(R : ℤ) ≤ (f.primeExp 0 : ℤ) - 31 * (f.primeExp 3 : ℤ) ∧ (f.primeExp 0 : ℤ) - 31 * (f.primeExp 3 : ℤ) ≤ R at e0
  change -(R : ℤ) ≤ (f.primeExp 1 : ℤ) - 26 * (f.primeExp 3 : ℤ) ∧ (f.primeExp 1 : ℤ) - 26 * (f.primeExp 3 : ℤ) ≤ R at e1
  change -(R : ℤ) ≤ (f.primeExp 2 : ℤ) - 11 * (f.primeExp 3 : ℤ) ∧ (f.primeExp 2 : ℤ) - 11 * (f.primeExp 3 : ℤ) ≤ R at e2
  rw [Frame.level, Fin.sum_univ_four] at hlevel
  intro j
  fin_cases j <;> simp [exponentCenter, widthExp] <;> omega

private theorem scale_mono {v w : Fin 4 → ℕ} (h : ∀ j, v j ≤ w j) : scale v ≤ scale w := by
  unfold scale
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (h 0))
    (Nat.pow_le_pow_right (by decide) (h 1))) (Nat.pow_le_pow_right (by decide) (h 2)))
    (Nat.pow_le_pow_right (by decide) (h 3))

private theorem slope_band (R n : ℕ) (f : Frame)
    (hlevel : f.level = 69 * n + f.pending) (hh : ∀ j, |f.deviation j| ≤ (R : ℤ)) :
    f.slope ≤ centerSlope n * slack R ∧ centerSlope n ≤ f.slope * slack R := by
  have hb := exponent_band R n f hlevel hh
  unfold Frame.slope centerSlope slack
  constructor
  · rw [← scale_add]
    exact scale_mono fun j => (hb j).1
  · rw [← scale_add]
    exact scale_mono fun j => (hb j).2

private theorem Frame.density_le_inv (f : Frame) : f.density ≤ 1 / (f.slope : ℝ) := by
  have hw : width f.stamp.1 ≤ 1 := by
    obtain ⟨ha, _, hb⟩ := chart_cert f.stamp.1
    unfold width
    linarith
  have hs : (0 : ℝ) < f.slope := by exact_mod_cast f.slope_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) hs.le

private noncomputable def eligible (R t : ℕ) : Finset Frame :=
  (walkFront start (69*t)).filter (fun g => ∀ j, |g.deviation j| ≤ (R : ℤ))

private theorem eligible_level {R t : ℕ} {f : Frame} (hf : f ∈ eligible R t) :
    f.level = 69 * (t * packetSize) + f.pending := by
  have hh := walkFront_level start (69*t) (mem_filter.mp hf).1
  simpa only [start_level, start_pending, zero_add, add_zero, Nat.mul_assoc] using hh

private theorem eligible_band {R t : ℕ} {f : Frame} (hf : f ∈ eligible R t) :
    f.slope ≤ centerSlope (t * packetSize) * slack R ∧
      centerSlope (t * packetSize) ≤ f.slope * slack R :=
  slope_band R _ f (eligible_level hf) (mem_filter.mp hf).2

private theorem eligible_mass : ∃ R : ℕ, ∀ t : ℕ,
    start.density / 2 ≤ ∑ f ∈ eligible R t, f.density := by
  obtain ⟨R, hR⟩ := compact_probability start.stamp
  refine ⟨R, fun t => ?_⟩
  have hh := walkFront_weight (69*t) start (fun _ z => if ∀ j, |z j| ≤ (R : ℤ) then 1 else 0)
  rw [start_deviation] at hh
  have hs : (∑ g ∈ walkFront start (69*t), g.density * (if ∀ j, |g.deviation j| ≤ (R : ℤ) then (1:ℝ) else 0))
      = ∑ g ∈ eligible R t, g.density := by
    unfold eligible
    rw [sum_filter]
    apply sum_congr rfl
    intro g _
    split <;> simp
  rw [hs] at hh
  rw [hh, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left ?_ start.density_pos.le
  simpa only [one_div] using hR (69*t)

private theorem eligible_size (R t : ℕ)
    (hmass : start.density / 2 ≤ ∑ f ∈ eligible R t, f.density) :
    start.density / 2 * (centerSlope (t * packetSize) : ℝ) ≤
      ((eligible R t).card : ℝ) * (slack R : ℝ) := by
  let B : ℝ := centerSlope (t * packetSize)
  let C : ℝ := slack R
  have hB : 0 < B := by unfold B; exact_mod_cast centerSlope_pos (t * packetSize)
  have hh (f : Frame) (hf : f ∈ eligible R t) : f.density ≤ C / B := by
    have hs : (0 : ℝ) < f.slope := by exact_mod_cast f.slope_pos
    apply f.density_le_inv.trans
    apply (div_le_div_iff₀ hs hB).mpr
    have hb : B ≤ (f.slope : ℝ) * C := by unfold B C; exact_mod_cast (eligible_band hf).2
    simpa [mul_comm] using hb
  have hk := hmass.trans (sum_le_sum hh)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc] at hk
  exact (le_div_iff₀ hB).mp hk


private abbrev Grid (R : ℕ) := Fin 4 → Fin (2 * widthExp R + 1)
private def fiberCap (R : ℕ) := Fintype.card (Grid R × Chart)

private theorem fiberCap_pos (R : ℕ) : 0 < fiberCap R := by
  have : Nonempty (Grid R × Chart) := ⟨(fun _ => ⟨0, by omega⟩), 0⟩
  exact Fintype.card_pos

private theorem eligible_fibers (S : Set ℕ) (h17 : 17 ∈ S)
    (hclosed : ∀ a i x, 17 ≤ x → x ∈ S → mult a i * x - 1 ∈ S) (R t : ℕ) :
    (eligible R t).card ≤ fiberCap R * ((eligible R t).image Frame.num).card := by
  let E := eligible R t
  let bs := exponentCenter (t * packetSize)
  have hb (f : Frame) (hf : f ∈ E) (j : Fin 4) :
      f.primeExp j ≤ bs j + widthExp R ∧ bs j ≤ f.primeExp j + widthExp R :=
    exponent_band R _ f (eligible_level hf) (mem_filter.mp hf).2 j
  let encode (f : Frame) (hf : f ∈ E) : Grid R := fun j =>
    ⟨f.primeExp j + widthExp R - bs j, by have := (hb f hf j).1; omega⟩
  classical
  let code (f : Frame) : (Grid R × Chart) × ℕ :=
    ((if hf : f ∈ E then encode f hf else fun _ => ⟨0, by omega⟩, f.stamp.1), f.num)
  have he (f : Frame) (hf : f ∈ E) : code f = ((encode f hf, f.stamp.1), f.num) := by simp [code, hf]
  have hinj : Set.InjOn code (↑E : Set Frame) := by
    intro f hf g hg hh
    change f ∈ E at hf
    change g ∈ E at hg
    rw [he f hf, he g hg, Prod.mk.injEq, Prod.mk.injEq] at hh
    have hv : f.primeExp = g.primeExp := by
      ext j
      have hhj := congrArg (fun v : Grid R => (v j).val) hh.1.1
      change f.primeExp j + widthExp R - bs j = g.primeExp j + widthExp R - bs j at hhj
      have hf' := (hb f hf j).2
      have hg' := (hb g hg j).2
      omega
    have hs : f.slope = g.slope := congrArg scale hv
    have hF := (generated_invariant S h17 hclosed (69*t) f (mem_filter.mp hf).1).1
    have hG := (generated_invariant S h17 hclosed (69*t) g (mem_filter.mp hg).1).1
    have hq : f.shift = g.shift := by
      have hn := hh.2
      unfold Frame.num at hn
      omega
    by_contra hne
    have hd := walkFront_sep start (69*t) (mem_filter.mp hf).1 (mem_filter.mp hg).1 hne
    have hD : f.domain = g.domain := by simp only [Frame.domain, hs, hq, hh.1.2]
    change Disjoint f.domain g.domain at hd
    rw [hD, disjoint_self] at hd
    exact g.domain_nonempty.ne_empty hd
  have hmap : Set.MapsTo code (↑E : Set Frame)
      (↑(univ.product (E.image Frame.num) : Finset ((Grid R × Chart) × ℕ)) : Set ((Grid R × Chart) × ℕ)) := by
    intro f hf
    change code f ∈ (univ.product (E.image Frame.num) : Finset ((Grid R × Chart) × ℕ))
    rw [Finset.product_eq_sprod, mem_product, he f hf]
    exact ⟨mem_univ _, mem_image_of_mem Frame.num hf⟩
  have hcard := card_le_card_of_injOn code hmap hinj
  have heq := Finset.card_product (univ : Finset (Grid R × Chart)) (E.image Frame.num)
  change (univ.product (E.image Frame.num)).card = _ at heq
  rw [heq, card_univ] at hcard
  exact hcard

private def body (t : ℕ) : ℕ := centerSlope (t * packetSize)
private def ratio : ℕ := centerSlope packetSize
private def cutoff (R t : ℕ) : ℕ := 17 * slack R * body t + 1

private theorem centerSlope_add (n m : ℕ) : centerSlope (n + m) = centerSlope n * centerSlope m := by
  unfold centerSlope
  rw [← scale_add]
  congr 1
  ext j
  fin_cases j <;> simp [exponentCenter, mul_add]

private theorem ratio_large : 1 < ratio := by
  have hh : exponentCenter 1 ≤ exponentCenter packetSize := by
    intro j
    have hp : 1 ≤ packetSize := by decide
    fin_cases j <;> simp [exponentCenter] <;> omega
  have hle := scale_mono hh
  have hgt : 1 < centerSlope 1 := by decide
  exact hgt.trans_le hle

private theorem body_zero : body 0 = 1 := by simp [body, centerSlope, scale, exponentCenter]
private theorem body_succ (t : ℕ) : body (t+1) = body t * ratio := by
  simp [body, ratio, Nat.succ_mul, centerSlope_add]

private theorem body_pow (t : ℕ) : body t = ratio ^ t := by
  induction t with
  | zero => simp [body_zero]
  | succ t ih => rw [body_succ, ih, pow_succ]


private theorem cutoff_succ (R t : ℕ) : cutoff R (t+1) ≤ cutoff R t * ratio := by
  unfold cutoff
  rw [body_succ, ← Nat.mul_assoc (17 * slack R), Nat.add_mul, one_mul]
  exact Nat.add_le_add_left ratio_large.le _

private theorem exists_cutoff (R n : ℕ) (hn : cutoff R 0 ≤ n) :
    ∃ t : ℕ, cutoff R t ≤ n ∧ n < cutoff R t * ratio := by
  have h : ∃ t : ℕ, n < cutoff R t := by
    refine ⟨n, ?_⟩
    have hb : n < body n := by rw [body_pow]; exact Nat.lt_pow_self ratio_large
    have hC : 1 ≤ 17 * slack R := by have := slack_pos R; omega
    have hmul := Nat.mul_le_mul_right (body n) hC
    unfold cutoff
    omega
  have hr := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at hr; omega
  | succ t =>
    refine ⟨t, ?_, ?_⟩
    · exact le_of_not_gt (Nat.find_min h (by omega : t < Nat.find h))
    · exact (e ▸ hr).trans_le (cutoff_succ R t)

private theorem cutoff_bound (R t : ℕ) :
    cutoff R t * ratio ≤ ((17 * slack R + 1) * ratio) * body t := by
  have hB : 1 ≤ body t := centerSlope_pos _
  have h : cutoff R t ≤ (17 * slack R + 1) * body t := by
    rw [cutoff, Nat.add_mul, one_mul]
    exact Nat.add_le_add_left hB _
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right ratio h

private theorem image_in_cutoff (S : Set ℕ) (h17 : 17 ∈ S)
    (hclosed : ∀ a i x, 17 ≤ x → x ∈ S → mult a i * x - 1 ∈ S) (R t : ℕ) :
    (↑((eligible R t).image Frame.num) : Set ℕ) ⊆ S ∩ Set.Iio (cutoff R t) := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
  refine ⟨(generated_invariant S h17 hclosed (69*t) f (mem_filter.mp hf).1).2, ?_⟩
  have hband : f.slope ≤ body t * slack R := (eligible_band hf).1
  have hmul : 17 * f.slope ≤ 17 * slack R * body t := by
    rw [Nat.mul_assoc, Nat.mul_comm (slack R)]
    exact Nat.mul_le_mul_left 17 hband
  exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_of_le hmul)

set_option maxHeartbeats 1300000 in
private theorem growth_from_interval_coding (S : Set ℕ) (h17 : 17 ∈ S)
    (hclosed : ∀ a i x, 17 ≤ x → x ∈ S → mult a i * x - 1 ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) := by
  obtain ⟨R, hmass⟩ := eligible_mass
  let D : ℝ := ((17 * slack R + 1) * ratio : ℕ)
  let C : ℝ := (fiberCap R : ℝ) * (slack R : ℝ)
  let A : ℝ := start.density / 2
  have hD : 0 < D := by
    unfold D
    exact_mod_cast (show 0 < (17 * slack R + 1) * ratio from Nat.mul_pos (by omega) (lt_trans Nat.zero_lt_one ratio_large))
  have hC : 0 < C := by unfold C; exact mul_pos (by exact_mod_cast fiberCap_pos R) (by exact_mod_cast slack_pos R)
  have hA : 0 < A := div_pos start.density_pos (by norm_num)
  refine ⟨A / (C * D), div_pos hA (mul_pos hC hD), cutoff R 0, fun n hn => ?_⟩
  obtain ⟨t, ht, htn⟩ := exists_cutoff R n hn
  let L : Finset ℕ := (eligible R t).image Frame.num
  have hL : (L.card : ℝ) ≤ ((S ∩ Set.Iio n).ncard : ℝ) := by
    have hsub : (↑L : Set ℕ) ⊆ S ∩ Set.Iio n :=
      (image_in_cutoff S h17 hclosed R t).trans (fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 ht⟩)
    exact_mod_cast (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub ((Set.finite_Iio n).subset Set.inter_subset_right) : L.card ≤ (S ∩ Set.Iio n).ncard)
  have hB : (n : ℝ) ≤ D * (body t : ℝ) := by
    unfold D
    exact_mod_cast (htn.le.trans (cutoff_bound R t))
  have hE : ((eligible R t).card : ℝ) ≤ (fiberCap R : ℝ) * (L.card : ℝ) := by
    unfold L
    exact_mod_cast eligible_fibers S h17 hclosed R t
  have hF : A * (body t : ℝ) ≤ C * (L.card : ℝ) := by
    have hm := eligible_size R t (hmass t)
    have hS : (0 : ℝ) ≤ (slack R : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hE hS
    unfold A body C
    exact hm.trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hh)
  calc
    _ = (A * (n : ℝ)) / (C * D) := by ring
    _ ≤ (L.card : ℝ) := by
      apply (div_le_iff₀ (mul_pos hC hD)).mpr
      calc
        _ ≤ A * (D * (body t : ℝ)) := mul_le_mul_of_nonneg_left hB hA.le
        _ = (A * (body t : ℝ)) * D := by ring
        _ ≤ (C * (L.card : ℝ)) * D := mul_le_mul_of_nonneg_right hF hD.le
        _ = _ := by ring
    _ ≤ _ := hL


private theorem generation_le {i j : ℕ} (h : i ≤ j) :
    Erdos424.sequenceSet i ⊆ Erdos424.sequenceSet j := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem gen_mul {x y : ℕ} (hx : x ∈ Erdos424.generatedSet)
    (hy : y ∈ Erdos424.generatedSet) (hne : x ≠ y) :
    x*y-1 ∈ Erdos424.generatedSet := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨max i j + 1, Or.inr
    ⟨x, y, generation_le (le_max_left _ _) hi, generation_le (le_max_right _ _) hj, hne, rfl⟩⟩

private theorem gen_two : 2 ∈ Erdos424.generatedSet :=
  Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩
private theorem gen_three : 3 ∈ Erdos424.generatedSet :=
  Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩
private theorem gen_five : 5 ∈ Erdos424.generatedSet := gen_mul gen_two gen_three (by decide)
private theorem gen_nine : 9 ∈ Erdos424.generatedSet := gen_mul gen_two gen_five (by decide)
private theorem gen_fourteen : 14 ∈ Erdos424.generatedSet := gen_mul gen_three gen_five (by decide)
private theorem gen_seventeen : 17 ∈ Erdos424.generatedSet := gen_mul gen_two gen_nine (by decide)

private theorem gen_transition (a : Action) (i : Chart) (x : ℕ)
    (hx : 17 ≤ x) (hgen : x ∈ Erdos424.generatedSet) :
    mult a i * x - 1 ∈ Erdos424.generatedSet := by
  refine gen_mul ?_ hgen ?_
  · have hh := (mult_cert a i).1
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with hh | hh | hh | hh | hh <;> rw [hh]
    exacts [gen_two, gen_three, gen_five, gen_nine, gen_fourteen]
  · have hb := (mult_bounds a i).2
    omega

private theorem hofstadter_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c ≤ Erdos424.generatedSet.partialDensity Set.univ n := by
  obtain ⟨c, hc, N, hN⟩ := growth_from_interval_coding Erdos424.generatedSet gen_seventeen gen_transition
  refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn => ?_⟩⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)
  have h := hN n ((le_max_right 1 N).trans hn)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  exact (le_div_iff₀ (by exact_mod_cast hn1)).mpr h

end HofstadterTick


theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R1.H1 :=
  HofstadterTick.hofstadter_lower

