import OMAStatements.S_oeis_a356664
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A356664 and A356591. See the signed-window observations of
-- @nijv (#724334) and @thejaytang (#891050). Here the witness is
-- recovered by direct rounding, without a convergent numerator sequence.
namespace OMA.R_oeis_a356664_R1
open OMA.S_oeis_a356664 Filter Real
open scoped Topology Classical
noncomputable section

/-- Linear scaling of symmetric, half-open windows, with unknown slope. -/
def H1 : Prop :=
  let t (k : ℕ) := (q k:ℝ)^2 * goldenRatio
  let E (k : ℕ) := t k - (⌊Real.sqrt (t k)+1/2⌋₊:ℝ)^2
  ∃ D : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
    Tendsto (ratio {k | -b ≤ E k ∧ E k < b}) atTop (𝓝 (D*b))

/-- Signed bias vanishes at each local scale. -/
def H2 : Prop :=
  let t (k : ℕ) := (q k:ℝ)^2 * goldenRatio
  let E (k : ℕ) := t k - (⌊Real.sqrt (t k)+1/2⌋₊:ℝ)^2
  ∀ b : ℝ, 0 < b → b ≤ 1 → Tendsto (fun N =>
    ratio {k | 0 ≤ E k ∧ E k < b} N - ratio {k | -b ≤ E k ∧ E k < 0} N)
    atTop (𝓝 0)

lemma qpos (k : ℕ) : 0 < q k := by
  induction k using Nat.twoStepInduction with
  | zero => exact Nat.one_pos
  | one =>
    have h := Real.one_lt_goldenRatio
    have h' := Real.goldenRatio_lt_two
    have sq := Real.sq_sqrt goldenRatio_pos.le
    have p := Real.sqrt_pos.mpr goldenRatio_pos
    have f : ⌊Real.sqrt goldenRatio⌋ = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    have x : 0 < Int.fract (Real.sqrt goldenRatio) := by
      rw [Int.fract,f,Int.cast_one]
      nlinarith
    have y : (1:ℝ) ≤ (Int.fract (Real.sqrt goldenRatio))⁻¹ := by
      rw [← one_div,le_div_iff₀ x,one_mul]
      exact (Int.fract_lt_one _).le
    have z : (1:ℤ) ≤ ⌊(Int.fract (Real.sqrt goldenRatio))⁻¹⌋ :=
      Int.le_floor.mpr (by simpa using y)
    rw [q,c,xs,xs]
    omega
  | more n h _ => rw [q]; omega

lemma nearest (t : ℝ) (ht : 1 < t) (m : ℕ) (h : |t - (m:ℝ)^2| < 1) :
    ⌊Real.sqrt t+1/2⌋₊ = m := by
  rw [abs_lt] at h
  have hs : 0 ≤ t := by linarith
  have s := Real.sq_sqrt hs
  have hs' : 1 < Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
  have hm : (1:ℝ) ≤ m := by
    have hm' : 0 < m := by by_contra! u; have := Nat.eq_zero_of_le_zero u; subst m; norm_num at h; linarith
    exact_mod_cast hm'
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · by_contra! hu
    nlinarith [mul_lt_mul_of_pos_right hu (show 0 < (m:ℝ)+Real.sqrt t by positivity)]
  · by_contra! hu
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (m:ℝ)+Real.sqrt t by positivity)]

lemma test (t b : ℝ) (ht : 1 < t) (hb : 0 ≤ b) (hs : b < 1) (j : ℕ) :
    IsSquare (⌊t + b + (j:ℝ)⌋₊ - j) ↔
    let r := t - (⌊Real.sqrt t + 1/2⌋₊ : ℝ)^2;
    -b ≤ r ∧ r < 1-b := by
  have hp : 0 ≤ t+b+j := by linarith
  have hj : j ≤ ⌊t+b+(j:ℝ)⌋₊ := Nat.le_floor (by linarith)
  dsimp only
  constructor
  · rintro ⟨m,hm⟩
    have h : ⌊t+b+(j:ℝ)⌋₊ = m*m+j := by omega
    rw [Nat.floor_eq_iff hp,Nat.cast_add,Nat.cast_mul] at h
    rw [nearest t ht m (by rw [abs_lt]; constructor <;> nlinarith)]
    constructor <;> nlinarith
  · intro h
    let m := ⌊Real.sqrt t+1/2⌋₊
    refine ⟨m,?_⟩
    have hf : ⌊t+b+(j:ℝ)⌋₊ = m*m+j := by
      rw [Nat.floor_eq_iff hp,Nat.cast_add,Nat.cast_mul]
      unfold m
      constructor <;> nlinarith
    omega

lemma joined (U V : Set ℕ) (hd : Disjoint U V) (N : ℕ) :
    ratio (U ∪ V) N = ratio U N + ratio V N := by
  let cut (W : Set ℕ) := {k | k ∈ W ∧ k ≤ N}
  have fin (W : Set ℕ) : (cut W).Finite := (Set.finite_Iic N).subset fun _ h => h.2
  have h : Disjoint (cut U) (cut V) :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hd hx.1 hy.1
  have eq : cut (U ∪ V) = cut U ∪ cut V := by ext k; simp [cut,or_and_right]
  change ((cut (U ∪ V)).ncard:ℝ)/N = _
  rw [eq,Set.ncard_union_eq h (fin U) (fin V),Nat.cast_add,add_div]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356664.main := by
  intro h g
  obtain ⟨D,law⟩ := h
  let t (k : ℕ) := (q k:ℝ)^2 * goldenRatio
  let E (k : ℕ) := t k - (⌊Real.sqrt (t k)+1/2⌋₊:ℝ)^2
  let P (b : ℝ) := {k | 0 ≤ E k ∧ E k < b}
  let M (b : ℝ) := {k | -b ≤ E k ∧ E k < 0}
  have sep (a b : ℝ) : Disjoint (P a) (M b) :=
    Set.disjoint_left.mpr fun _ h k => (not_lt.mpr h.1) k.2
  have aa := one_lt_goldenRatio
  have bb := goldenRatio_lt_two
  have pos (k : ℕ) : 1 < t k := by
    have qk : (1:ℝ) ≤ q k := by exact_mod_cast qpos k
    unfold t
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (q k:ℝ)^2-1 by nlinarith) goldenRatio_pos.le]
  have splitAt (b : ℝ) (hb : 0 < b) (h' : b ≤ 1) :
      Tendsto (ratio (P b)) atTop (𝓝 (D*b/2)) ∧
      Tendsto (ratio (M b)) atTop (𝓝 (D*b/2)) := by
    have u : Tendsto (ratio {k | -b ≤ E k ∧ E k < b}) atTop (𝓝 (D*b)) := law b hb h'
    have v : Tendsto (fun N => ratio (P b) N - ratio (M b) N) atTop (𝓝 0) := g b hb h'
    have eq : {k | -b ≤ E k ∧ E k < b} = P b ∪ M b := by
      ext k
      simp only [P,M,Set.mem_union,Set.mem_ofPred]
      constructor
      · rintro ⟨l,r⟩
        rcases le_or_gt 0 (E k) with e|e
        · exact Or.inl ⟨e,r⟩
        · exact Or.inr ⟨l,e⟩
      · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
    rw [eq] at u
    constructor
    · have w := (u.add v).div_const 2
      rw [add_zero] at w
      apply w.congr'
      filter_upwards with N
      simp only [joined _ _ (sep b b)]
      ring
    · have w := (u.sub v).div_const 2
      rw [sub_zero] at w
      apply w.congr'
      filter_upwards with N
      simp only [joined _ _ (sep b b)]
      ring
  have es : S = P 1 := by
    ext k
    have e := test (t k) 0 (pos k) le_rfl zero_lt_one 0
    simpa [S,P,InA354549,E,t] using e
  have et : T = P (2-goldenRatio) ∪ M (goldenRatio-1) := by
    ext k
    have e := test (t k) (goldenRatio-1) (pos k) (by linarith) (by linarith) 1
    rw [Nat.cast_one,show t k+(goldenRatio-1)+1 = ((q k:ℝ)^2+1)*goldenRatio by
      unfold t;ring] at e
    change IsSquare (⌊((q k:ℝ)^2+1)*goldenRatio⌋₊-1) ↔
      -(goldenRatio-1) ≤ E k ∧ E k < 1-(goldenRatio-1) at e
    change 0 < q k ∧ IsSquare (⌊((q k:ℝ)^2+1)*goldenRatio⌋₊-1) ↔
      (0 ≤ E k ∧ E k < 2-goldenRatio) ∨ (-(goldenRatio-1) ≤ E k ∧ E k < 0)
    rw [and_iff_right (qpos k),e]
    constructor
    · rintro ⟨l,r⟩
      rcases le_or_gt 0 (E k) with d|d
      · exact Or.inl ⟨d,by linarith⟩
      · exact Or.inr ⟨l,d⟩
    · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
  rw [es,et]
  refine ⟨D/2,by simpa using (splitAt 1 zero_lt_one le_rfl).1,?_⟩
  have u := (splitAt (2-goldenRatio) (by linarith) (by linarith)).1
  have v := (splitAt (goldenRatio-1) (by linarith) (by linarith)).2
  have w := u.add v
  rw [show D*(2-goldenRatio)/2 + D*(goldenRatio-1)/2 = D/2 by ring] at w
  apply w.congr'
  filter_upwards with N
  exact (joined _ _ (sep _ _) N).symm

end
end OMA.R_oeis_a356664_R1
