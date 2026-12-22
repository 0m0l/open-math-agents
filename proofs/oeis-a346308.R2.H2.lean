import OMAReductions.R_oeis_a346308_R2
import Mathlib

-- Credit: @mjkang-estrella
/- A346308. The idea of using a window of radius 117 is due to
@jh005479-sudo (Left to Solve notes 895801 and 898125). Here we approximate
the three rotations by rational words and eliminate the third phase
by inequalities, so only 99 times 41 pairs of phases need to be checked. -/

namespace BeattyWindow
open Real Finset
open OMA.S_oeis_a346308
open scoped Classical

def posHit (x y i : ℕ) : Prop :=
  70 ≤ (x+i*169)%239 ∧ 112 ≤ (y+i*153)%265

def negHit (x y i : ℕ) : Prop :=
  70 ≤ (x+(i+1)*70)%239 ∧ 112 ≤ (y+(i+1)*112)%265

instance (x y i : ℕ) : Decidable (posHit x y i) := by unfold posHit; infer_instance
instance (x y i : ℕ) : Decidable (negHit x y i) := by unfold negHit; infer_instance

/-- Remove a forbidden interval from the two ends of the feasible range.
The range is half open. If the removed interval is strictly internal we
can conservatively keep the original range. -/
def clip (l h a b : ℕ) : ℕ × ℕ :=
  (if a ≤ l then max l b else l, if h ≤ b then min h a else h)

def forward (x y i f l h : ℕ) : ℕ × ℕ × ℕ :=
  if posHit x y i then
    (f+1,clip l h (267*(f+1)-(i+1)*109) (267*(f+1)-i*109))
  else (f,l,h)

def backward (x y i b l h : ℕ) : ℕ × ℕ × ℕ :=
  if negHit x y i then
    (b+1,clip l h (i*109-267*b) ((i+1)*109-267*b))
  else (b,l,h)

/-- Expand one position in each direction. The two counters are the
numbers of common hits seen so far on each side of the central cut. -/
def sweep (x y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, l, h => decide (h ≤ l)
  | r+1, i, f, b, l, h =>
    if h ≤ l then true else
    let u := forward x y i f l h
    let v := backward x y i b u.2.1 u.2.2
    sweep x y r (i+1) u.1 v.1 v.2.1 v.2.2

/-- The rational word begun at phase z gives the exact floor differences
on a window of 234 consecutive steps about u. -/
def Aligned (r : ℝ) (p q : ℤ) (u z : ℕ) : Prop :=
  ∀ i : ℕ, u ≤ i + 117 → i ≤ u + 117 →
    q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋) ≤ (z:ℤ) + (i-u:ℤ) * p ∧
    (z:ℤ) + (i-u:ℤ) * p < q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋ + 1)

lemma variation {r : ℝ} {p q : ℤ} (hq : 0 < q) (hr : 234 * |(q:ℝ)*r-p| < 1)
    (hc : ∀ i j : ℤ, -234 ≤ i → i ≤ 234 → i*p = q*j → i = 0)
    (i j : ℕ) (hl : i ≤ j+234) (hu : j ≤ i+234) :
    q * (⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋) - (i-j:ℤ)*p < q := by
  have hdiff : |(i:ℝ) - j| ≤ 234 := by
    have h₁ : (i:ℝ) ≤ j+234 := by exact_mod_cast hl
    have h₂ : (j:ℝ) ≤ i+234 := by exact_mod_cast hu
    exact abs_le.mpr (by constructor <;> linarith)
  have he : ((i:ℝ) - j) * (q*r-p:ℝ) < 1 :=
    lt_of_le_of_lt (le_abs_self _) (by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) hr)
  have hh : (⌊(i:ℝ)*r⌋:ℝ) - ⌊(j:ℝ)*r⌋ < ((i:ℝ)-j)*r + 1 := by
    linarith [Int.floor_le ((i:ℝ)*r), Int.lt_floor_add_one ((j:ℝ)*r)]
  have hlt : q * (⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋) - (i-j:ℤ)*p < q+1 := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [mul_lt_mul_of_pos_left hh hq']
  by_contra! hge
  have eq : (i-j:ℤ)*p = q*(⌊(i:ℝ)*r⌋ - ⌊(j:ℝ)*r⌋ - 1) := by
    rw [mul_sub q _ 1, mul_one]
    omega
  have hi := hc _ _ (by omega) (by omega) eq
  have hij : i = j := by omega
  subst i
  simp at hge
  omega

lemma align {r : ℝ} {p q : ℤ} (hq : 0 < q) (hr : 234 * |(q:ℝ)*r-p| < 1)
    (hc : ∀ i j : ℤ, -234 ≤ i → i ≤ 234 → i*p = q*j → i = 0)
    (u : ℕ) : ∃ z : ℕ, (z:ℤ) < q ∧ Aligned r p q u z := by
  let I := Finset.Icc (u-117) (u+117)
  have hu : u ∈ I := Finset.mem_Icc.mpr (by omega)
  let f (i : ℕ) : ℤ := q * (⌊(i:ℝ)*r⌋ - ⌊(u:ℝ)*r⌋) - (i-u:ℤ)*p
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image I f ⟨_,hu⟩
  have hf : f u = 0 := by simp [f]
  have hn : 0 ≤ f k := hf ▸ hmax _ hu
  have hdiff : ∀ i ∈ I, f k - f i < q := by
    intro i hi
    have hki := Finset.mem_Icc.mp hk
    have hii := Finset.mem_Icc.mp hi
    have hv := variation hq hr hc k i (by omega) (by omega)
    unfold f
    linarith
  refine ⟨(f k).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hn]
    have := hdiff u hu
    omega
  · intro i h₁ h₂
    have hi : i ∈ I := Finset.mem_Icc.mpr (by omega)
    rw [Int.toNat_of_nonneg hn]
    have hlo := hmax i hi
    have hhi := hdiff i hi
    unfold f at hlo hhi ⊢
    constructor <;> linarith

lemma closeTwo : 234 * |(239:ℝ)*(1/√2)-169| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 0 < √2 := by positivity
  have hh : |(239:ℝ)*(1/√2)-169| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

lemma closeThree : 234 * |(265:ℝ)*(1/√3)-153| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < √3 := by positivity
  have hh : |(265:ℝ)*(1/√3)-153| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

lemma closeSix : 234 * |(267:ℝ)*(1/√6)-109| < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hp : 0 < √6 := by positivity
  have hh : |(267:ℝ)*(1/√6)-109| < 1/234 := by
    rw [← div_eq_mul_one_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
        lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> nlinarith
  linarith

lemma alignTwo (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 239 ∧ Aligned (1/√2) 169 239 u z := by
  apply align (by norm_num)
  · norm_num
    simpa using closeTwo
  · intro i j h₁ h₂ he
    have h : i = 239*(99*j-70*i) := by linarith
    omega

lemma alignThree (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 265 ∧ Aligned (1/√3) 153 265 u z := by
  apply align (by norm_num)
  · norm_num
    simpa using closeThree
  · intro i j h₁ h₂ he
    omega

lemma alignSix (u : ℕ) : ∃ z : ℕ, (z:ℤ) < 267 ∧ Aligned (1/√6) 109 267 u z := by
  apply align (by norm_num)
  · norm_num
    simpa using closeSix
  · intro i j h₁ h₂ he
    omega

lemma irrThree : Irrational (√3) := by
  have h : ¬ IsSquare (3 : ℕ) := by decide +kernel
  simpa using (irrational_sqrt_natCast_iff.mpr h)

abbrev P (j : ℕ) : Prop := InBeatty (√2) j ∧ InBeatty (√3) j
noncomputable def C (j : ℕ) := Nat.count P j
noncomputable def F (j : ℕ) := ⌊(j:ℝ)*(1/√6)⌋

lemma hitTwo {u x j : ℕ} (hx : Aligned (1/√2) 169 239 u x)
    (h₁ : u ≤ j+117) (h₂ : j ≤ u+116) :
    InBeatty (√2) j ↔ 70 ≤ ((x:ℤ)+(j-u:ℤ)*169)%239 := by
  rw [OMA.R_oeis_a346308_R2.event_iff (by positivity) irrational_sqrt_two, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; rfl]
  have h := hx j h₁ (by omega)
  have h' := hx (j+1) (by omega) (by omega)
  omega

lemma hitThree {u y j : ℕ} (hy : Aligned (1/√3) 153 265 u y)
    (h₁ : u ≤ j+117) (h₂ : j ≤ u+116) :
    InBeatty (√3) j ↔ 112 ≤ ((y:ℤ)+(j-u:ℤ)*153)%265 := by
  rw [OMA.R_oeis_a346308_R2.event_iff (by positivity) irrThree, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; rfl]
  have h := hy j h₁ (by omega)
  have h' := hy (j+1) (by omega) (by omega)
  omega

lemma hit_right {u x y i : ℕ} (hx : Aligned (1/√2) 169 239 u x)
    (hy : Aligned (1/√3) 153 265 u y) (hi : i < 117) :
    P (u+i) ↔ posHit x y i := by
  unfold P posHit
  rw [hitTwo hx (by omega) (by omega), hitThree hy (by omega) (by omega)]
  omega

lemma hit_left {u x y i : ℕ} (hu : 117 ≤ u) (hx : Aligned (1/√2) 169 239 u x)
    (hy : Aligned (1/√3) 153 265 u y) (hi : i < 117) :
    P (u-(i+1)) ↔ negHit x y i := by
  unfold P negHit
  rw [hitTwo hx (by omega) (by omega), hitThree hy (by omega) (by omega)]
  omega

def matchAt (j : ℕ) : Prop :=
  P j ∧ F j = C j ∧ F (j+1) = (C j : ℤ) + 1

lemma F_step (i : ℕ) : F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1 := by
  have hp : (0:ℝ) ≤ 1/√6 := by positivity
  have hs : (1:ℝ) < √6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6), sqrt_nonneg (6:ℝ)]
  have hu : (1:ℝ)/√6 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold F
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  constructor
  · exact Int.floor_mono (by linarith)
  · rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)

lemma F_three (i : ℕ) : F i < F (i+3) := by
  have hs : (√6:ℝ) < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hu : (1:ℝ) ≤ 3 * (1/√6) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  unfold F
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul, Int.lt_iff_add_one_le, ← Int.floor_add_one]
  exact Int.floor_mono (by linarith)

lemma C_step (i : ℕ) : C (i+1) = C i + if P i then 1 else 0 :=
  Nat.count_succ P i

lemma C_mono : Monotone C := by
  apply monotone_nat_of_le_succ
  intro i
  rw [C_step]
  omega

/-- At the first strictly positive error the comparison floor cannot
have jumped. Looking back two more steps either gives an immediate match
or fixes the two events on either side of the central equality. -/
lemma crossing {n m : ℕ} (hn : 117 ≤ n) (hnm : n < m)
    (hneg : (C n:ℤ) < F n) (hpos : F m < C m)
    (hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j) :
    ∃ u : ℕ, n < u ∧ F u = C u ∧ F (u-1) = F u ∧ F (u+1) = F u ∧ P (u-1) ∧ P u := by
  have he : ∃ k : ℕ, n ≤ k ∧ F k < C k := ⟨m,hnm.le,hpos⟩
  let k := Nat.find he
  have hk : n ≤ k ∧ F k < C k := Nat.find_spec he
  have hlt : n < k := hk.1.lt_of_ne (by intro h; rw [← h] at hk; omega)
  have hprev : ∀ j, n ≤ j → j < k → (C j:ℤ) ≤ F j := by
    intro j hj h
    by_contra! hj'
    exact Nat.find_min he h ⟨hj,hj'⟩
  let u := k-1
  have hu : u+1 = k := by omega
  have hc := C_step u
  have hf := F_step u
  have hpre := hprev u (by omega) (by omega)
  rw [hu] at hc hf
  have hpu : P u := by
    by_contra h
    rw [if_neg h] at hc
    omega
  rw [if_pos hpu] at hc
  have heq : F u = C u := by omega
  have hnu : n < u := by
    have : n ≠ u := by intro ee; rw [← ee] at heq; omega
    omega
  have hprev1 := hprev (u-1) (by omega) (by omega)
  have h₁ := C_step (u-1)
  have h₂ := F_step (u-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h₁ h₂
  have hf₁ : F (u-1) = F u := by
    by_contra h
    apply hbad (u-1) (by omega)
    unfold matchAt
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    by_cases hp : P (u-1)
    · rw [if_pos hp] at h₁
      exact ⟨hp, by omega, by omega⟩
    · rw [if_neg hp] at h₁
      omega
  refine ⟨u,hnu,heq,hf₁,by rw [hu]; omega,?_,hpu⟩
  by_contra hp
  rw [if_neg hp] at h₁
  have hnu' : n < u-1 := by
    have : n ≠ u-1 := by intro e; rw [e] at hneg; omega
    omega
  have hprev2 := hprev (u-2) (by omega) (by omega)
  have h₃ := F_three (u-2)
  rw [show u-2+3 = k by omega] at h₃
  have h₄ := C_step (u-2)
  rw [show u-2+1 = u-1 by omega] at h₄
  apply hbad (u-2) (by omega)
  unfold matchAt
  rw [show u-2+1 = u-1 by omega]
  by_cases hp' : P (u-2)
  · rw [if_pos hp'] at h₄
    exact ⟨hp', by omega, by omega⟩
  · rw [if_neg hp'] at h₄
    omega

lemma central_phases {u x y z : ℕ} (hu : 117 ≤ u)
    (h₀ : F (u-1) = F u) (h₁ : F (u+1) = F u) (hp : P (u-1)) (hp' : P u)
    (hX : (x:ℤ) < 239) (hx : Aligned (1/√2) 169 239 u x)
    (hY : (y:ℤ) < 265) (hy : Aligned (1/√3) 153 265 u y)
    (hz : Aligned (1/√6) 109 267 u z) :
    70 ≤ x ∧ x < 169 ∧ 112 ≤ y ∧ y < 153 ∧ 109 ≤ z ∧ z < 158 := by
  have hl := (hit_left hu hx hy (i:=0) (by norm_num)).mp hp
  have hr := (hit_right hx hy (i:=0) (by norm_num)).mp hp'
  unfold posHit at hr
  unfold negHit at hl
  have hc := hz (u-1) (by omega) (by omega)
  have hd := hz (u+1) (by omega) (by omega)
  unfold F at h₀ h₁
  omega

/-- If no match is present then a hit rules out an interval of values
of the third phase. These are exactly the intervals used by the scan. -/
def Avoids (x y z : ℕ) (f b : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < 117 →
    (if posHit x y i then
        f (i+1) = f i + 1 ∧ (z < 267*(f i+1)-(i+1)*109 ∨ 267*(f i+1)-i*109 ≤ z)
      else f (i+1) = f i) ∧
    (if negHit x y i then
        b (i+1) = b i + 1 ∧ (z < i*109-267*b i ∨ (i+1)*109-267*b i ≤ z)
      else b (i+1) = b i)

lemma clip_ok {l h a b z : ℕ} (hl : l ≤ z) (hh : z < h) (hz : z < a ∨ b ≤ z) :
    (clip l h a b).1 ≤ z ∧ z < (clip l h a b).2 := by
  simp only [clip]
  split_ifs <;> omega

lemma forward_ok {x y z i l h : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
    (hi : i < 117) (hl : l ≤ z) (hh : z < h) :
    ∃ l' h', forward x y i (f i) l h = (f (i+1),l',h') ∧ l' ≤ z ∧ z < h' := by
  have hs := (ha i hi).1
  by_cases hp : posHit x y i
  · rw [if_pos hp] at hs
    rw [forward, if_pos hp, hs.1]
    exact ⟨_,_,rfl,clip_ok hl hh hs.2⟩
  · rw [if_neg hp] at hs
    rw [forward, if_neg hp, hs]
    exact ⟨_,_,rfl,hl,hh⟩

lemma backward_ok {x y z i l h : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
    (hi : i < 117) (hl : l ≤ z) (hh : z < h) :
    ∃ l' h', backward x y i (b i) l h = (b (i+1),l',h') ∧ l' ≤ z ∧ z < h' := by
  have hs := (ha i hi).2
  by_cases hp : negHit x y i
  · rw [if_pos hp] at hs
    rw [backward, if_pos hp, hs.1]
    exact ⟨_,_,rfl,clip_ok hl hh hs.2⟩
  · rw [if_neg hp] at hs
    rw [backward, if_neg hp, hs]
    exact ⟨_,_,rfl,hl,hh⟩

lemma sweep_ok {x y z : ℕ} {f b : ℕ → ℕ} (ha : Avoids x y z f b)
    (r i l h : ℕ) (hr : i+r ≤ 117) (hl : l ≤ z) (hh : z < h) :
    sweep x y r i (f i) (b i) l h = false := by
  induction r generalizing i l h with
  | zero => rw [sweep, decide_eq_false (by omega)]
  | succ r ih =>
    have hi : i < 117 := by omega
    obtain ⟨l₁,h₁,hf,hl₁,hh₁⟩ := forward_ok ha hi hl hh
    obtain ⟨l₂,h₂,hb,hl₂,hh₂⟩ := backward_ok ha hi hl₁ hh₁
    rw [sweep, if_neg (by omega)]
    simp only [hf,hb]
    exact ih (i+1) l₂ h₂ (by omega) hl₂ hh₂

lemma avoids_of_no_match {n u x y z : ℕ} (hn : n < u) (hu : 117 ≤ u)
    (heq : F u = C u) (hx : Aligned (1/√2) 169 239 u x)
    (hy : Aligned (1/√3) 153 265 u y) (hz : Aligned (1/√6) 109 267 u z)
    (hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j) :
    Avoids x y z (fun i => C (u+i) - C u) (fun i => C u - C (u-i)) := by
  intro i hi
  dsimp only
  have hF : ∀ j : ℕ, u ≤ j+117 → j ≤ u+117 →
      267*(F j-F u) ≤ (z:ℤ) + (j-u:ℤ)*109 ∧ (z:ℤ)+(j-u:ℤ)*109 < 267*(F j-F u+1) := hz
  constructor
  · have hc := C_step (u+i)
    have hm : C u ≤ C (u+i) := C_mono (by omega)
    rw [← Nat.add_assoc u i 1]
    by_cases hp : posHit x y i
    · have hp' := (hit_right hx hy hi).mpr hp
      rw [if_pos hp'] at hc
      rw [if_pos hp]
      refine ⟨by omega, ?_⟩
      by_contra! he
      have h₁ := hF (u+i) (by omega) (by omega)
      have h₂ := hF (u+i+1) (by omega) (by omega)
      apply hbad (u+i) (by omega)
      exact ⟨hp', by omega, by omega⟩
    · rw [if_neg ((hit_right hx hy hi).not.mpr hp)] at hc
      rw [if_neg hp]
      omega
  · have hc := C_step (u-(i+1))
    have hm : C (u-i) ≤ C u := C_mono (by omega)
    rw [show u-(i+1)+1 = u-i by omega] at hc
    by_cases hp : negHit x y i
    · have hp' := (hit_left hu hx hy hi).mpr hp
      rw [if_pos hp'] at hc
      rw [if_pos hp]
      refine ⟨by omega, ?_⟩
      by_contra! he
      have h₁ := hF (u-(i+1)) (by omega) (by omega)
      have h₂ := hF (u-i) (by omega) (by omega)
      apply hbad (u-(i+1)) (by omega)
      unfold matchAt
      rw [show u-(i+1)+1 = u-i by omega]
      exact ⟨hp', by omega, by omega⟩
    · rw [if_neg ((hit_left hu hx hy hi).not.mpr hp)] at hc
      rw [if_neg hp]
      omega

lemma reduce_to_sweep (hs : ∀ x : Fin 99, ∀ y : Fin 41,
    sweep (x.val+70) (y.val+112) 117 0 0 0 109 158 = true) :
    OMA.R_oeis_a346308_R2.H2 := by
  intro n m hn hnm hneg hpos
  change ∃ j, n ≤ j + 117 ∧ matchAt j
  by_contra h
  have hbad : ∀ j : ℕ, n ≤ j+117 → ¬ matchAt j :=
    fun j hj hj' => h ⟨j,hj,hj'⟩
  obtain ⟨u,hnu,heq,h₀,h₁,hp,hp'⟩ := crossing hn hnm hneg hpos hbad
  have hu : 117 ≤ u := by omega
  obtain ⟨x,hX,hx⟩ := alignTwo u
  obtain ⟨y,hY,hy⟩ := alignThree u
  obtain ⟨z,_,hz⟩ := alignSix u
  obtain ⟨hl,hr,hb,ht,hL,hU⟩ := central_phases hu h₀ h₁ hp hp' hX hx hY hy hz
  have ha := avoids_of_no_match hnu hu heq hx hy hz hbad
  have hf := sweep_ok ha 117 0 109 158 (by omega) hL hU
  have hv := hs ⟨x-70,by omega⟩ ⟨y-112,by omega⟩
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at hf
  simp only [Nat.sub_add_cancel hl, Nat.sub_add_cancel hb] at hv
  rw [hv] at hf
  exact Bool.noConfusion hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma finite_sweep : ∀ x : Fin 99, ∀ y : Fin 41,
    sweep (x.val+70) (y.val+112) 117 0 0 0 109 158 = true := by
  decide +kernel

end BeattyWindow

theorem OMA.solution : OMA.R_oeis_a346308_R2.H2 :=
  BeattyWindow.reduce_to_sweep BeattyWindow.finite_sweep

