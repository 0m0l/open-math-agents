import OMAStatements.S_mo_328196
import Mathlib

-- Problem: mo-328196
-- Upstream: https://mathoverflow.net/questions/328196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_328196
namespace OMA.Aux_mo_328196

lemma bound (f : ℕ → ℝ) (k : ℕ) (b : ℝ) (h : ∀ i, i ≤ k → |f i| ≤ b) :
    maxAbsUpTo f k ≤ b := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => exact max_le (ih fun i hi => h i (by omega)) (h _ le_rfl)

lemma van (f : ℕ → ℝ) (k : ℕ) (h : ∀ i, i ≤ k → f i = 0) :
    maxAbsUpTo f k = 0 :=
  le_antisymm (bound f k 0 fun i hi => by simp [h i hi]) (seqFrechet.seminorm_nonneg k f)

def spike (k i : ℕ) : ℝ := if i ≤ k then 0 else 1

lemma small (k : ℕ) : maxAbsUpTo (spike k) k = 0 :=
  van _ _ fun _ hi => if_pos hi

lemma nz (k : ℕ) : spike k ≠ fun _ => 0 := by
  intro h
  simpa [spike] using congrFun h (k+1)

lemma integral (k : ℕ) : intSeqSubgroup (spike k) := by
  intro i
  unfold spike
  split
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

lemma kernel (E : FrechetSpace)
    (h : ∀ k, ∃ x, x ≠ E.zero ∧ E.seminorm k x = 0) : ¬ E.IsNormable := by
  rintro ⟨N, hn, _, _, hp, ⟨k,C,_,hc⟩, _⟩
  obtain ⟨x,hx,h0⟩ := h k
  apply hx
  apply hp
  exact le_antisymm (by simpa [h0] using hc x) (hn x)

lemma slvan (X : ℕ → sl2) (k : ℕ) (h : ∀ i, i ≤ k → X i = sl2.zero) :
    maxSL2NormUpTo X k = 0 := by
  induction k with
  | zero => simp [maxSL2NormUpTo, h 0 le_rfl, sl2.norm, sl2.zero]
  | succ k ih =>
    rw [maxSL2NormUpTo, ih (fun i hi => h i (by omega)), h _ le_rfl]
    simp [sl2.norm, sl2.zero]

lemma traceBound (X : sl2) : -2 ≤ (expSL2 X).mat.a + (expSL2 X).mat.d := by
  let D := X.a * X.a + X.b * X.c
  unfold expSL2
  dsimp only
  split_ifs
  · dsimp only
    linarith [Real.cosh_pos (Real.sqrt D)]
  · dsimp only
    linarith [Real.neg_one_le_cos (Real.sqrt (-D))]
  · dsimp only
    linarith

lemma half (z : ℤ) : (1:ℝ)/2 ≠ z := by
  intro h
  have a : (0:ℝ) < z := by linarith
  have b : (z:ℝ) < 1 := by linarith
  have : 0 < z := by exact_mod_cast a
  have : z < 1 := by exact_mod_cast b
  omega

lemma circleNe : Quot.mk circleRel ((1:ℝ)/2) ≠ Quot.mk circleRel 0 := by
  let P : Quot circleRel → Prop := Quot.lift (fun x => ∃ z : ℤ, x = (z : ℝ)) (by
    rintro x y ⟨z,hz⟩
    apply propext
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w-z, by rw [Int.cast_sub]; linarith⟩
    · rintro ⟨w,hw⟩
      exact ⟨z+w, by rw [Int.cast_add]; linarith⟩)
  intro h
  have hp : P (Quot.mk circleRel ((1:ℝ)/2)) := by
    rw [h]
    exact ⟨0, by simp⟩
  obtain ⟨z,hz⟩ := hp
  exact half z hz

lemma closedInt (x : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℤ, |(z:ℝ) - x| < ε) :
    ∃ z : ℤ, x = (z : ℝ) := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  by_cases he : x = (⌊x⌋ : ℝ)
  · exact ⟨_,he⟩
  obtain ⟨z,hz⟩ := h (min (x - ⌊x⌋) (⌊x⌋ + 1 - x))
    (lt_min (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm he))) (sub_pos.mpr hu))
  obtain ⟨a,b⟩ := lt_min_iff.mp hz
  have h1 : (⌊x⌋ : ℝ) < z := by linarith [(abs_lt.mp a).1]
  have h2 : (z:ℝ) < ⌊x⌋ + 1 := by linarith [(abs_lt.mp b).2]
  have : ⌊x⌋ < z := by exact_mod_cast h1
  have : z < ⌊x⌋ + 1 := by exact_mod_cast h2
  omega

def trunc (k : ℕ) : FrechetLinearMap seqFrechet seqFrechet where
  toFun := fun x i => if i ≤ k then x i else 0
  map_add := fun x y => by
    funext i
    change (if i ≤ k then x i + y i else 0) = (if i ≤ k then x i else 0) + (if i ≤ k then y i else 0)
    by_cases hi : i ≤ k <;> simp [hi]
  map_smul := fun c x => by
    funext i
    change (if i ≤ k then c * x i else 0) = c * (if i ≤ k then x i else 0)
    by_cases hi : i ≤ k <;> simp [hi]
  cont := fun m => by
    refine ⟨m,1,zero_le_one,fun x => ?_⟩
    rw [one_mul]
    apply bound
    intro i hi
    split
    · apply le_trans _ (seqFrechet.seminorm_mono x hi)
      cases i with
      | zero => exact le_rfl
      | succ i => exact le_max_right _ _
    · rw [abs_zero]
      exact seqFrechet.seminorm_nonneg m x

end OMA.Aux_mo_328196
open OMA.Aux_mo_328196

theorem OMA.solution : type_of% @OMA.S_mo_328196.main := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, ?_⟩,
    ⟨kernel _ (fun k => ⟨spike k, nz k, small k⟩), kernel _ ?_⟩,
    ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G H φ ψ he g hg
    induction hg with
    | of_exp X => rw [φ.map_exp, ψ.map_exp, he]
    | mul _ _ ih jh => rw [φ.map_mul, ψ.map_mul, ih, jh]
  · intro k
    refine ⟨fun i => ⟨spike k i,0,0⟩, ?_, slvan _ k ?_⟩
    · intro he
      exact nz k (funext fun i => congrArg sl2.a (congrFun he i))
    · intro i hi
      simp [spike, hi, sl2.zero]
  · intro k ε hε
    let A : SL2 := ⟨⟨-2,0,0,-1/2⟩, by norm_num [Mat2.det]⟩
    let g : ℕ → SL2 := fun i => if i ≤ k then SL2.one else A
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      simpa [g, hi, SL2.distOne, SL2.one, Mat2.id] using hε
    · rintro ⟨X,hX⟩
      have he : expSL2 (X (k+1)) = g (k+1) := congrFun hX (k+1)
      have ht := traceBound (X (k+1))
      rw [he] at ht
      norm_num [g,A] at ht
  · intro k ε hε
    refine ⟨spike k, nz k, lt_of_eq_of_lt (small k) hε, ?_⟩
    funext i
    obtain ⟨z,hz⟩ := integral k i
    exact Quot.sound ⟨z, by simpa using hz⟩
  · intro k ε hε
    let H : infTorusGroup.Carrier → Prop := fun a => ∀ i, i ≤ k → a i = Quot.mk circleRel 0
    refine ⟨H, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb i hi
      change OMA.S_mo_328196.Circle.add (a i) (b i) = _
      rw [ha i hi,hb i hi]
      exact congrArg (Quot.mk circleRel) (zero_add 0)
    · intro a ha i hi
      change OMA.S_mo_328196.Circle.neg (a i) = _
      rw [ha i hi]
      exact congrArg (Quot.mk circleRel) neg_zero
    · refine ⟨fun i => Quot.mk circleRel (if i ≤ k then 0 else 1/2), ?_, ?_⟩
      · intro i hi
        exact congrArg (Quot.mk circleRel) (if_pos hi)
      · intro he
        apply circleNe
        have h : Quot.mk circleRel (if k+1 ≤ k then 0 else 1/2) = Quot.mk circleRel 0 :=
          congrFun he (k+1)
        simpa using h
    · exact fun a ha i hi => ⟨0, by simpa using hε, ha i hi⟩
  · exact fun _ => ⟨0, (Int.cast_zero (R := ℝ)).symm⟩
  · intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b, by change x i + y i = _; rw [ha,hb,Int.cast_add]⟩
  · intro x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨-a, by change -(x i) = _; rw [ha,Int.cast_neg]⟩
  · intro s L hs hl i
    apply closedInt
    intro ε hε
    obtain ⟨n,hn⟩ := hl i ε hε
    obtain ⟨z,hz⟩ := hs n i
    refine ⟨z, ?_⟩
    rw [← hz, sub_eq_add_neg]
    apply lt_of_le_of_lt _ (hn n le_rfl)
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _
  · intro v hv
    funext i
    change v i = 0
    by_contra hi
    obtain ⟨z,hz⟩ := hv ((1/2) / v i) i
    change (1/2) / v i * v i = (z:ℝ) at hz
    rw [div_mul_cancel₀ _ hi] at hz
    exact half z hz
  · exact fun k ε hε => ⟨spike k, integral k, nz k, lt_of_eq_of_lt (small k) hε⟩
  · intro k
    refine ⟨OMA.Aux_mo_328196.trunc k, ?_, spike k, nz k, ?_⟩
    · intro x
      apply van
      intro i hi
      change (if i ≤ k then x i else 0) + -(x i) = 0
      rw [if_pos hi, add_neg_cancel]
    · funext i
      change (if i ≤ k then spike k i else 0) = 0
      simp [spike]
