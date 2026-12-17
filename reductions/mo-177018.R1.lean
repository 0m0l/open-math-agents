import OMAStatements.S_mo_177018
import Mathlib

-- Credit: @Oceanswave
open MeasureTheory OMA.S_mo_177018
open scoped BigOperators
namespace OMA.R_mo_177018_R1

private lemma stays (r : ℝ) : reflect r ∈ Set.Icc 0 1 := by
  have h₀ := Int.fract_nonneg (r / 2)
  have h₁ := Int.fract_lt_one (r / 2)
  constructor
  · unfold reflect
    exact sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  · unfold reflect
    linarith [abs_nonneg (2 * Int.fract (r / 2) - 1)]

private lemma diameter {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc 0 1) (hb : ∀ k, b k ∈ Set.Icc 0 1) :
    separation a b ≤ Real.sqrt d := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _k : Fin d, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have h := ha k
      have g := hb k
      have left : -1 ≤ a k - b k := by linarith [h.1,g.2]
      have right : a k - b k ≤ 1 := by linarith [h.2,g.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr left)]
    _ = _ := by simp

private lemma lonely {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {x v : Configuration n d} (visits : VisitsEveryConfiguration x v) (i : Fin n) :
    IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∀ j : Fin n, j ≠ i →
      r ≤ separation (position x v t i) (position x v t j)} (Real.sqrt d) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · rintro u ⟨t,_,ht⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact (ht j hj).trans (diameter _ _ (fun _ => stays _) (fun _ => stays _))
  · intro b hb
    by_contra! contra
    have sd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    obtain ⟨r,lo,hi⟩ := exists_between (show max 0 (b / Real.sqrt d) < 1 from
      max_lt (by norm_num) ((div_lt_iff₀ sd).mpr (by simpa using contra)))
    have rpos : 0 < r := lt_of_le_of_lt (le_max_left _ _) lo
    have large : b < r * Real.sqrt d :=
      (div_lt_iff₀ sd).mp (lt_of_le_of_lt (le_max_right _ _) lo)
    let y : Configuration n d := fun j _ => if j = i then 1 else 0
    have hy : y ∈ unitCube n d := by
      intro j k
      by_cases h : j = i <;> simp [y,h]
    obtain ⟨t,ht,near⟩ := visits y hy ((1-r)/2) (by linarith)
    apply large.not_ge
    apply hb
    refine ⟨t,ht,?_⟩
    intro j hj
    apply Real.le_sqrt_of_sq_le
    calc
      (r * Real.sqrt d)^2 = ∑ _k : Fin d, r^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]; simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        have a := (abs_lt.mp (near i k)).1
        have b' := (abs_lt.mp (near j k)).2
        simp only [y,if_pos rfl,if_neg hj,sub_zero] at a b'
        have bound : r ≤ position x v t i k - position x v t j k := by linarith
        exact pow_le_pow_left₀ rpos.le bound 2

private lemma cluster {n d : ℕ} (hd : 0 < d) {x v : Configuration n d}
    (visits : VisitsEveryConfiguration x v) :
    IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
      FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  constructor
  · rintro u ⟨_,s,_,hs,_,rfl⟩
    exact pow_nonneg hs _
  · intro b hb
    by_contra! pos
    let s := min 1 (b/2)
    have hs : 0 < s := lt_min (by norm_num) (by linarith)
    have h1 : s ≤ 1 := min_le_left _ _
    have small : s < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have zeroConfig : (fun _ _ => 0) ∈ unitCube n d := by intro i k; simp
    obtain ⟨t,ht,near⟩ := visits _ zeroConfig s hs
    have fits : FitsInSubcube (position x v t) s := by
      refine ⟨fun _ => 0, fun k => ⟨le_rfl,by simpa using h1,fun i => ⟨(stays _).1,?_⟩⟩⟩
      simpa using ((abs_lt.mp (near i k)).2.le)
    have hpow : s^d ≤ s := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le h1)
    exact small.not_ge (le_trans (hb ⟨t,s,ht,hs.le,fits,rfl⟩) hpow)

private lemma doubleAngle (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (h : a^2 ≤ s) :
    Real.cos (2 * Real.arccos (a / Real.sqrt s)) = 2 * a^2 / s - 1 := by
  have hroot := Real.sqrt_pos.mpr hs
  have hsmall := Real.le_sqrt_of_sq_le h
  rw [Real.cos_two_mul,Real.cos_arccos (by have := div_nonneg ha hroot.le; linarith)
    ((div_le_one hroot).mpr hsmall),div_pow,Real.sq_sqrt hs.le]
  ring

private def doubleCos (i j : Fin 2) : ℚ :=
  if i = 0 then (if j = 0 then -3/5 else 3/5)
  else (if j = 0 then -35/37 else 35/37)

private lemma angleValue (i j : Fin 2) :
    Real.cos (2 * axisAngle exampleVelocity i j) = doubleCos i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [axisAngle,exampleVelocity,separation,Fin.sum_univ_two,doubleCos] <;>
    try rw [← one_div (Real.sqrt _)]
  all_goals rw [doubleAngle _ _ (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

private lemma exampleAngles : MeetsSpeedAndAngleConditions exampleVelocity := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    all_goals norm_num [exampleVelocity,separation,Fin.sum_univ_two] at h
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have eq := congrArg (fun t : ℝ => Real.cos (2*t)) h
    change Real.cos (2 * axisAngle exampleVelocity i j) =
      Real.cos (2 * axisAngle exampleVelocity k l) at eq
    rw [angleValue,angleValue] at eq
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | rfl | norm_num [doubleCos] at eq
  · intro i j
    by_contra hn
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hn
    have ht := (div_eq_iff Real.pi_ne_zero).mp hq
    have h := niven (θ := 2 * axisAngle exampleVelocity i j)
      ⟨2*q,by push_cast; rw [ht]; ring⟩ ⟨doubleCos i j,angleValue i j⟩
    rw [angleValue] at h
    fin_cases i <;> fin_cases j <;> norm_num [doubleCos] at h

-- The uniform two-particle separation bound under the weaker angle hypotheses.
private def PairBound : Prop := ∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
    MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
      2 / 3 ≤ separation (position x v t 0) (position x v t 1)

private def SharpExamples : Prop :=
    (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
      CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) < 2/3 + ε}) ∧
    0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧
      ∀ t : ℝ, 0 ≤ t → ¬ FitsInSubcube (position x exampleVelocity t) (1/20)}

private lemma turns (u : ℝ) (k : ℤ) : reflect (u + 2*(k:ℝ)) = reflect u := by
  unfold reflect
  rw [show (u+2*(k:ℝ))/2 = u/2 + k by ring,Int.fract_add_intCast]

private lemma foldEven (u : ℝ) : reflect (-u) = reflect u := by
  unfold reflect
  rw [neg_div]
  by_cases h : Int.fract (u/2) = 0
  · rw [h,Int.fract_neg_eq_zero.mpr h]
  · rw [Int.fract_neg h,show 2*(1-Int.fract (u/2))-1 = -(2*Int.fract (u/2)-1) by ring,abs_neg]

private lemma firstTurn (u : ℝ) (hl : 0 ≤ u) (hh : u < 2) :
    reflect u = 1 - |u-1| := by
  unfold reflect
  rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,show 2*(u/2)=u by ring]

private lemma foldShift (u : ℝ) : reflect (u+1) = 1-reflect u := by
  let w := 2 * Int.fract (u/2)
  have w₀ : 0 ≤ w := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have w₂ : w < 2 := by dsimp [w]; linarith [Int.fract_lt_one (u/2)]
  have hu : u = w + 2*(⌊u/2⌋:ℝ) := by change u = 2*(u/2-(⌊u/2⌋:ℝ))+2*(⌊u/2⌋:ℝ); ring
  rw [show u+1 = (w+1)+2*(⌊u/2⌋:ℝ) by linarith,turns]
  conv_rhs => rw [hu,turns]
  rw [firstTurn w w₀ w₂]
  by_cases h : w < 1
  · rw [firstTurn (w+1) (by linarith) (by linarith),abs_of_nonneg (by linarith : 0 ≤ w+1-1),
      abs_of_nonpos (by linarith : w-1 ≤ 0)]
    ring
  · rw [show w+1 = (w-1)+2*((1:ℤ):ℝ) by norm_num;ring,turns,
      firstTurn (w-1) (by linarith) (by linarith),abs_of_nonpos (by linarith : w-1-1 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ w-1)]
    ring

private lemma atWall (u : ℝ) (k : ℕ) : |reflect u - reflect k| = reflect (u+k) := by
  induction k generalizing u with
  | zero =>
    have zero : reflect 0 = 0 := by norm_num [reflect]
    simp [zero,abs_of_nonneg (stays u).1]
  | succ k ih =>
    rw [Nat.cast_succ,foldShift,show u+(k+1)=(u+1)+k by ring,← ih (u+1),foldShift,
      show reflect u-(1-reflect k) = -(1-reflect u-reflect k) by ring,abs_neg]

-- A positive step of length at most 2/3 cannot skip the target interval.
private lemma stepHits (u δ : ℝ) (hp : 0 < δ) (hs : δ ≤ 2/3) :
    ∃ k : ℕ, 2/3 ≤ reflect (u+(k:ℝ)*δ) := by
  let m : ℤ := ⌈(u-2/3)/2⌉
  let T : ℝ := 2/3+2*m
  have before : u ≤ T := by dsimp [T,m]; linarith [Int.le_ceil ((u-2/3)/2)]
  let k : ℕ := ⌈(T-u)/δ⌉₊
  have h₁ : T-u ≤ (k:ℝ)*δ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ)*δ < T-u+δ := by
    have h := (lt_div_iff₀ hp).mp (show (k:ℝ) < (T-u+δ)/δ from by
      rw [add_div,div_self hp.ne']
      exact Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr before) hp.le))
    linarith
  let w := u+(k:ℝ)*δ-2*m
  have w₁ : 2/3 ≤ w := by dsimp [T] at h₁; dsimp [w]; linarith
  have w₂ : w ≤ 4/3 := by dsimp [T] at h₂; dsimp [w]; linarith
  refine ⟨k,?_⟩
  rw [show u+(k:ℝ)*δ = w+2*m by dsimp [w];ring,turns,firstTurn w (by linarith) (by linarith)]
  have h := abs_le.mpr (show -(1/3:ℝ) ≤ w-1 ∧ w-1 ≤ 1/3 from ⟨by linarith,by linarith⟩)
  linarith

private lemma wallSteps (u r : ℝ) (hp : 0 < r) (hl : r < 1) :
    ∃ k : ℕ, 2/3 ≤ reflect (u+(k:ℝ)*(1+r)) := by
  by_cases h : 1/3 ≤ r
  · obtain ⟨k,hk⟩ := stepHits (-u) (1-r) (by linarith) (by linarith)
    refine ⟨k,?_⟩
    rw [show u+(k:ℝ)*(1+r) = -(-u+(k:ℝ)*(1-r))+2*((k:ℤ):ℝ) by push_cast;ring,turns,foldEven]
    exact hk
  · obtain ⟨k,hk⟩ := stepHits u (2*r) (by linarith) (by linarith)
    refine ⟨2*k,?_⟩
    rw [show u+((2*k:ℕ):ℝ)*(1+r) = u+(k:ℝ)*(2*r)+2*((k:ℤ):ℝ) by push_cast;ring,turns]
    exact hk

-- Sample exactly at fast-particle wall contacts. Every reflection toggles
-- the slow phase by one, so the successive combined phases advance by 1+r.
private lemma positiveSpeeds (x y A B : ℝ) (hy : y ≤ 1) (a : 0 < A) (ab : A < B) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (x+t*A)-reflect (y+t*B)| := by
  have b := lt_trans a ab
  let r := A/B
  obtain ⟨k,hk⟩ := wallSteps (x+(1-y)*r+1) r (div_pos a b) ((div_lt_one b).mpr ab)
  let t := ((k:ℝ)+1-y)/B
  have ht : 0 ≤ t := div_nonneg (by have := Nat.cast_nonneg (α := ℝ) k; linarith) b.le
  refine ⟨t,ht,?_⟩
  have wall : y+t*B = ((k+1:ℕ):ℝ) := by dsimp [t]; field_simp; push_cast; ring
  rw [wall,atWall,Nat.cast_succ]
  convert hk using 2 <;> dsimp [t,r] <;> ring

private noncomputable def aligned (x v : ℝ) := if v < 0 then -x else x

private lemma align (x v t : ℝ) :
    reflect (aligned x v + t*|v|) = reflect (x+t*v) := by
  by_cases h : v < 0
  · simp only [aligned,if_pos h,abs_of_neg h]
    rw [show -x+t*(-v) = -(x+t*v) by ring,foldEven]
  · simp [aligned,h,abs_of_nonneg (le_of_not_gt h)]

private lemma alignBound (x v : ℝ) (hx : x ∈ Set.Icc 0 1) : aligned x v ≤ 1 := by
  unfold aligned
  split <;> linarith [hx.1,hx.2]

private lemma oneAxis (x y A B : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (a : A ≠ 0) (b : B ≠ 0) (hne : |A| ≠ |B|) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (x+t*A)-reflect (y+t*B)| := by
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨t,ht,hit⟩ := positiveSpeeds (aligned x A) (aligned y B) _ _
      (alignBound y B hy) (abs_pos.mpr a) h
    exact ⟨t,ht,by simpa only [align] using hit⟩
  · obtain ⟨t,ht,hit⟩ := positiveSpeeds (aligned y B) (aligned x A) _ _
      (alignBound x A hx) (abs_pos.mpr b) h
    exact ⟨t,ht,by rw [abs_sub_comm]; simpa only [align] using hit⟩

private theorem sharp : PairBound := by
  intro x v hx cond
  have nz (i j : Fin 2) : v i j ≠ 0 := by
    intro z
    have h := cond.2.2 i j
    rw [axisAngle,z,zero_div,Real.arccos_zero] at h
    apply h
    refine ⟨(1/2:ℚ),?_⟩
    push_cast
    field_simp [Real.pi_ne_zero]
  have diff : ∃ j, |v 0 j| ≠ |v 1 j| := by
    by_contra! eq
    have same : separation (v 0) 0 = separation (v 1) 0 := by
      unfold separation
      simp only [Pi.zero_apply,sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← sq_abs (v 0 j), ← sq_abs (v 1 j), eq j]
    have bad : (0:Fin 2) = 1 := cond.1 same
    exact absurd bad (by decide)
  obtain ⟨j,hj⟩ := diff
  obtain ⟨t,ht,hit⟩ := oneAxis _ _ _ _ (hx 0 j) (hx 1 j) (nz 0 j) (nz 1 j) hj
  refine ⟨t,ht,hit.trans ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun k : Fin 2 => (position x v t 0 k - position x v t 1 k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

private lemma residue (x : ℝ) : ∃ (k : ℤ) (u : ℝ), |u| = reflect x ∧ x = u+2*k := by
  let w := 2*Int.fract (x/2)
  let k : ℤ := ⌊x/2⌋
  have a : 0 ≤ w := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have b : w < 2 := by dsimp only [w]; linarith [Int.fract_lt_one (x/2)]
  have eq : x = w+2*k := by change x=2*(x/2-(⌊x/2⌋:ℝ))+2*(⌊x/2⌋:ℝ); ring
  have hx : reflect x = 1-|w-1| := by rw [eq,turns,firstTurn _ a b]
  by_cases h : w ≤ 1
  · refine ⟨k,w,?_,eq⟩
    rw [hx,abs_of_nonneg a,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · refine ⟨k+1,w-2,?_,?_⟩
    · rw [hx,abs_of_nonpos (by linarith : w-2 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ w-1)]
      ring
    · push_cast;linarith

private lemma smallFold (v : ℝ) (h : |v| ≤ 1) : reflect v = |v| := by
  have hn (z : ℝ) (hz : 0 ≤ z) (h₁ : z ≤ 1) : reflect z = z := by
    rw [firstTurn z hz (by linarith),abs_of_nonpos (sub_nonpos.mpr h₁)];ring
  by_cases pos : 0 ≤ v
  · rw [abs_of_nonneg pos] at h ⊢
    exact hn v pos h
  · rw [← foldEven v,abs_of_neg (lt_of_not_ge pos)] at *
    exact hn (-v) (by linarith) h

private lemma absFoldLe (x : ℝ) : reflect x ≤ |x| := by
  by_cases h : |x| ≤ 1
  · exact (smallFold _ h).le
  · exact (stays _).2.trans (le_of_not_ge h)

private lemma smallDistances (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    min (reflect (a-b)) (reflect (a+b)) = abs (|a|-|b|) := by
  have step (x : ℝ) (h₀ : -2 ≤ x) (h₂ : x ≤ 2) :
      reflect x = min |x| (2-|x|) := by
    have pos (z : ℝ) (hz : 0 ≤ z) (h : z ≤ 2) : reflect z = min z (2-z) := by
      rcases lt_or_eq_of_le h with l|rfl
      · rw [firstTurn _ hz l]; by_cases u : z ≤ 1
        · rw [abs_of_nonpos (by linarith : z-1≤0),min_eq_left (by linarith)];ring
        · rw [abs_of_nonneg (by linarith : 0≤z-1),min_eq_right (by linarith)];ring
      · norm_num [reflect]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx];exact pos x hx h₂
    · rw [← foldEven x,abs_of_neg (lt_of_not_ge hx)];exact pos _ (by linarith) (by linarith)
  rcases abs_le.mp ha with ⟨a₀,a₁⟩
  rcases abs_le.mp hb with ⟨b₀,b₁⟩
  rw [step (a-b) (by linarith) (by linarith),step (a+b) (by linarith) (by linarith)]
  grind [abs]

private lemma foldDistance (x y : ℝ) :
    |reflect x - reflect y| = min (reflect (x-y)) (reflect (x+y)) := by
  obtain ⟨k,a,ha,hx⟩ := residue x
  obtain ⟨l,b,hb,hy⟩ := residue y
  rw [show x-y=a-b+2*((k-l:ℤ):ℝ) by push_cast;linarith,turns,
      show x+y=a+b+2*((k+l:ℤ):ℝ) by push_cast;linarith,turns,
      smallDistances _ _ (ha.le.trans (stays _).2) (hb.le.trans (stays _).2),ha,hb]

private lemma foldLip (x y : ℝ) : |reflect x-reflect y| ≤ |x-y| :=
  (foldDistance _ _).le.trans ((min_le_left _ _).trans (absFoldLe _))

private lemma triple (u : ℝ) : |reflect u-reflect (3*u)| ≤ 2/3 := by
  obtain ⟨k,v,hv,he⟩ := residue u
  have h : |v| ≤ 1 := hv.le.trans (stays _).2
  rw [show 3*u=3*v+2*((3*k:ℤ):ℝ) by push_cast;linarith,turns,← hv]
  have pos (a : ℝ) (ha : 0 ≤ a) (h₁ : a ≤ 1) : |a-reflect (3*a)| ≤ 2/3 := by
    by_cases h : 3*a < 2
    · rw [firstTurn _ (by linarith) h]
      grind [abs]
    · rw [show 3*a=(3*a-2)+2*((1:ℤ):ℝ) by norm_num,turns,
        firstTurn _ (by linarith) (by linarith),
        abs_of_nonpos (by linarith : 3*a-2-1 ≤ 0)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases p : 0 ≤ v
  · rw [abs_of_nonneg p] at h ⊢;exact pos v p h
  · rw [abs_of_neg (lt_of_not_ge p)] at h ⊢
    simpa only [mul_neg,foldEven] using pos (-v) (by linarith) h

private def box (a b w : ℝ) : Set (Configuration 2 2) :=
  {x | |x 0 0-a| < w ∧ |x 1 0-b| < w ∧ |x 0 1-1/4| < w ∧ |x 1 1-3/4| < w}

private lemma boxPos (a b w : ℝ) (hw : 0 < w) : 0 < volume (box a b w) := by
  have op : IsOpen (box a b w) := by
    have coord (i j : Fin 2) (v : ℝ) :
        IsOpen {x : Configuration 2 2 | |x i j-v| < w} := isOpen_lt (by fun_prop) continuous_const
    exact (coord 0 0 a).inter ((coord 1 0 b).inter ((coord 0 1 (1/4)).inter (coord 1 1 (3/4))))
  apply op.measure_pos volume
  refine ⟨![![a,1/4],![b,3/4]],?_⟩
  simpa [box] using hw

private lemma vertical (x y s t : ℝ) (hx : |x-1/4| < 1/100) (hy : |y-3/4| < 1/100)
    (hs : |s-1| < 1/50) (hwall : reflect (s+2*t) ≤ 1/20) :
    1/20 < |reflect (x+2*t)-reflect (y+6*t)| := by
  obtain ⟨k,e,he,eq⟩ := residue (s+2*t)
  have hE := abs_le.mp (he.le.trans hwall)
  rw [show x+2*t=(x-s+e)+2*k by linarith,turns,
      show y+6*t=(y-3*s+3*e)+2*((3*k:ℤ):ℝ) by push_cast;linarith,turns]
  have h₀ : reflect (-(3/4:ℝ)) = 3/4 := by rw [foldEven,smallFold]; all_goals norm_num
  have h₁ : reflect (-(9/4:ℝ)) = 1/4 := by
    rw [show -(9/4:ℝ) = -(1/4)+2*((-1:ℤ):ℝ) by norm_num,turns,foldEven,smallFold]; all_goals norm_num
  have p := foldLip (x-s+e) (-(3/4))
  have q := foldLip (y-3*s+3*e) (-(9/4))
  rw [h₀] at p
  rw [h₁] at q
  have hxs := abs_lt.mp hx
  have hys := abs_lt.mp hy
  have hss := abs_lt.mp hs
  have u : |x-s+e- -(3/4)| ≤ 2/25 := abs_le.mpr ⟨by linarith [hE.1,hxs.1,hss.2],by linarith [hE.2,hxs.2,hss.1]⟩
  have v : |y-3*s+3*e- -(9/4)| ≤ 11/50 := abs_le.mpr ⟨by linarith [hE.1,hys.1,hss.2],by linarith [hE.2,hys.2,hss.1]⟩
  have hp := (abs_le.mp (p.trans u)).1
  have hq := (abs_le.mp (q.trans v)).2
  linarith [le_abs_self (reflect (x-s+e)-reflect (y-3*s+3*e))]

private lemma guardPair {x : Configuration 2 2} (t q : ℝ) (hq : q ≤ 1/20)
    (hx : |x 0 1-1/4| < 1/100) (hy : |x 1 1-3/4| < 1/100)
    (hs : |(x 0 0+x 1 0)-1| < 1/50) (offset : q < reflect (x 0 0 - x 1 0))
    (close : |position x exampleVelocity t 0 0-position x exampleVelocity t 1 0| ≤ q) :
    1/20 < |position x exampleVelocity t 0 1-position x exampleVelocity t 1 1| := by
  simp [position,exampleVelocity] at close
  rw [foldDistance,show x 0 0+t-(x 1 0+t)=x 0 0-x 1 0 by ring,
      show x 0 0+t+(x 1 0+t)=x 0 0+x 1 0+2*t by ring] at close
  have wall := (min_le_iff.mp close).resolve_left offset.not_ge
  simpa [position,exampleVelocity,mul_comm t] using vertical _ _ _ t hx hy hs (wall.trans hq)

private lemma axisBound {x : Configuration 2 2} (t : ℝ) :
    separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) ≤
      |x 0 0-x 1 0| + (2/3 + |x 1 1-3*x 0 1|) := by
  let a := position x exampleVelocity t 0 0-position x exampleVelocity t 1 0
  let b := position x exampleVelocity t 0 1-position x exampleVelocity t 1 1
  have ah : |a| ≤ |x 0 0-x 1 0| := by
    simpa [a,position,exampleVelocity] using foldLip (x 0 0+t) (x 1 0+t)
  have bh : |b| ≤ 2/3 + |x 1 1-3*x 0 1| := by
    let y := x 0 1+2*t
    have h := abs_sub_le (reflect y) (reflect (3*y)) (reflect (x 1 1+6*t))
    have near := foldLip (3*y) (x 1 1+6*t)
    rw [show 3*y-(x 1 1+6*t) = -(x 1 1-3*x 0 1) by dsimp [y];ring,abs_neg] at near
    change |reflect (x 0 1+t*exampleVelocity 0 1)-reflect (x 1 1+t*exampleVelocity 1 1)| ≤ _
    norm_num [exampleVelocity]
    rw [mul_comm t 2,mul_comm t 6]
    exact h.trans (add_le_add (triple y) near)
  calc
    _ = Real.sqrt (a^2+b^2) := by simp [separation,Fin.sum_univ_two,a,b]
    _ ≤ |a|+|b| := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      nlinarith [sq_abs a,sq_abs b,mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    _ ≤ _ := add_le_add ah bh

private lemma collFree {x : Configuration 2 2}
    (hx : |x 0 1-1/4| < 1/100) (hy : |x 1 1-3/4| < 1/100)
    (hs : |(x 0 0+x 1 0)-1| < 1/50) (offset : 0 < reflect (x 0 0-x 1 0)) :
    CollisionFree x exampleVelocity := by
  intro t _ i j hij
  have no : position x exampleVelocity t 0 ≠ position x exampleVelocity t 1 := by
    intro eq
    have eax := congrFun eq 0
    have eay := congrFun eq 1
    have bad := guardPair t 0 (by norm_num) hx hy hs offset (by simp [eax])
    rw [eay,sub_self,abs_zero] at bad
    norm_num at bad
  fin_cases i <;> fin_cases j <;> first | exact no | exact no.symm | exact False.elim (hij rfl)

private lemma cube {x : Configuration 2 2}
    (h₀ : x 0 0 ∈ Set.Icc 0 1) (h₁ : x 1 0 ∈ Set.Icc 0 1)
    (y₀ : |x 0 1-1/4| < 1/100) (y₁ : |x 1 1-3/4| < 1/100) : x ∈ unitCube 2 2 := by
  have a := abs_lt.mp y₀
  have b := abs_lt.mp y₁
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · change x 0 1 ∈ Set.Icc 0 1
    constructor <;> linarith [a.1,a.2]
  · exact h₁
  · change x 1 1 ∈ Set.Icc 0 1
    constructor <;> linarith [b.1,b.2]

private theorem examples : SharpExamples := by
  constructor
  · intro ε hε
    let w := min (1/500 : ℝ) (ε/40)
    have w₀ : 0 < w := lt_min (by norm_num) (by positivity)
    have w₁ : w ≤ 1/500 := min_le_left _ _
    have wε : w ≤ ε/40 := min_le_right _ _
    apply (boxPos (1/2-2*w) (1/2+2*w) w w₀).trans_le
    apply measure_mono
    intro x hx
    obtain ⟨a,b,c,d⟩ := hx
    have ha := abs_lt.mp a
    have hb := abs_lt.mp b
    have hc := abs_lt.mp c
    have hd := abs_lt.mp d
    have y₀ : |x 0 1-1/4| < 1/100 := lt_of_lt_of_le c (by linarith)
    have y₁ : |x 1 1-3/4| < 1/100 := lt_of_lt_of_le d (by linarith)
    have s : |(x 0 0+x 1 0)-1| < 1/50 := abs_lt.mpr ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
    have neg : x 0 0-x 1 0 < 0 := by linarith [ha.2,hb.1]
    have diff : |x 0 0-x 1 0| < 6*w := by rw [abs_of_neg neg];linarith [hb.2,ha.1]
    have folded := smallFold _ (show |x 0 0-x 1 0| ≤ 1 by linarith)
    have off : 0 < reflect (x 0 0-x 1 0) := by rw [folded];exact abs_pos.mpr neg.ne
    refine ⟨cube ⟨by linarith [ha.1],by linarith [ha.2]⟩
      ⟨by linarith [hb.1],by linarith [hb.2]⟩ y₀ y₁,collFree y₀ y₁ s off,?_⟩
    intro t _
    have drift : |x 1 1-3*x 0 1| < 4*w := abs_lt.mpr
      ⟨by linarith [hd.1,hc.2],by linarith [hd.2,hc.1]⟩
    exact (axisBound t).trans_lt (by linarith)
  · apply (boxPos (1/4) (3/4) (1/500) (by norm_num)).trans_le
    apply measure_mono
    intro x hx
    obtain ⟨a,b,c,d⟩ := hx
    have ha := abs_lt.mp a
    have hb := abs_lt.mp b
    have y₀ : |x 0 1-1/4| < 1/100 := lt_trans c (by norm_num)
    have y₁ : |x 1 1-3/4| < 1/100 := lt_trans d (by norm_num)
    have s : |(x 0 0+x 1 0)-1| < 1/50 := abs_lt.mpr ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
    have neg : x 0 0-x 1 0 < 0 := by linarith [ha.2,hb.1]
    have off : 1/20 < reflect (x 0 0-x 1 0) := by
      rw [smallFold _ (by rw [abs_of_neg neg];linarith [ha.1,hb.2]), abs_of_neg neg]
      linarith [ha.2,hb.1]
    refine ⟨cube ⟨by linarith [ha.1],by linarith [ha.2]⟩
      ⟨by linarith [hb.1],by linarith [hb.2]⟩ y₀ y₁,collFree y₀ y₁ s (by linarith),?_⟩
    rintro t ht ⟨corner,fits⟩
    have close (j : Fin 2) : |position x exampleVelocity t 0 j - position x exampleVelocity t 1 j| ≤ 1/20 := by
      have h₀ := (fits j).2.2 0
      have h₁ := (fits j).2.2 1
      exact abs_le.mpr ⟨by linarith [h₀.1,h₁.2],by linarith [h₀.2,h₁.1]⟩
    exact (guardPair t (1/20) le_rfl y₀ y₁ s off (close 0)).not_ge (close 1)

/-- Lift an integer-independent velocity to a dense forward torus orbit. -/
def H1 : Prop := ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
    NoIntegerRelation v → VisitsEveryConfiguration x v

/-- A nonzero integer relation obstructs density even after folding the torus. -/
def H2 : Prop := ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
    VisitsEveryConfiguration x v → NoIntegerRelation v

theorem main : H1 → H2 → type_of% @OMA.S_mo_177018.main := by
  intro dense independent
  exact ⟨fun n d x v hx => ⟨independent n d x v hx,dense n d x v hx⟩,
    fun n d hn hd x v hx hv => ⟨lonely hn hd (dense n d x v hx hv),cluster hd (dense n d x v hx hv)⟩,
    sharp,exampleAngles,examples⟩

end OMA.R_mo_177018_R1
