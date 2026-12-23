import OMAStatements.S_mo_460021
import Mathlib

open OMA.S_mo_460021 Real

namespace OMA.R_mo_460021_R1

/-- A supporting half-plane containing the circular arc contains each whole
chord perpendicular to its middle direction. The rotated coordinates are
the displacement along that direction and the signed displacement across it. -/
private theorem filled_cap {n} (p : Fin n → Halfplane) (A : CircularArc)
    (fits : Fits (region p) A) (s v : ℝ) (hs : cos A.a ≤ s) (hv : s^2+v^2 ≤ 1) :
    region p (A.center.1 + A.r*(s*A.middle.1-v*A.middle.2),
      A.center.2 + A.r*(s*A.middle.2+v*A.middle.1)) := by
  let h := √(1-s^2)
  have hh : h^2 = 1-s^2 := Real.sq_sqrt (by nlinarith [sq_nonneg v])
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hvh : -h ≤ v ∧ v ≤ h := by constructor <;> nlinarith [sq_nonneg (h+v),sq_nonneg (h-v), abs_le_of_sq_le_sq' (show v^2 ≤ h^2 by linarith)]
  have edge (t : ℝ) (ht : s^2+t^2 = 1) := by
    let u : Point := (s*A.middle.1-t*A.middle.2,s*A.middle.2+t*A.middle.1)
    have hu : u.1^2+u.2^2=1 := by
      dsimp [u]
      calc
        _ = (s^2+t^2)*(A.middle.1^2+A.middle.2^2) := by ring
        _ = 1 := by rw [ht,A.unit,one_mul]
    have hd : A.middle.1*u.1+A.middle.2*u.2=s := by
      dsimp [u]
      linear_combination s*A.unit
    exact fits u hu (hd.symm ▸ hs)
  intro i
  let b := A.r*(-(p i).1*A.middle.2+(p i).2.1*A.middle.1)
  by_cases hb : 0 ≤ b
  · have he := edge h (by linarith) i
    have hm := mul_le_mul_of_nonneg_left hvh.2 hb
    dsimp [b] at hm
    dsimp at he ⊢
    linarith only [he,hm]
  · have he := edge (-h) (by nlinarith) i
    have hm := mul_le_mul_of_nonpos_left hvh.1 (le_of_not_ge hb)
    dsimp [b] at hm
    dsimp at he ⊢
    linarith only [he,hm]

/-- The round disk inscribed in a strict major circular segment has a longer
circumference than the arc. Its normalized radius is (1-cos a)/2. -/
private theorem longest_angle {n} (p : Fin n → Halfplane) (A : CircularArc)
    (hA : Longest (region p) A) : A.a ≤ π/2 ∨ A.a = π := by
  by_contra! h
  have ha : A.a < π := lt_of_le_of_ne A.angle.2 h.2
  let d := (1+cos A.a)/2
  let b := (1-cos A.a)/2
  have hsum : d+b=1 := by dsimp [d,b]; ring
  have hdiff : d-b=cos A.a := by dsimp [d,b]; ring
  have hd : 0 ≤ d := by dsimp [d]; linarith [Real.neg_one_le_cos A.a]
  have hb : 0 < b := by
    have hx := Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show A.a ∈ Set.Icc 0 π from ⟨A.angle.1.le,A.angle.2⟩) A.angle.1
    dsimp [b]; linarith [Real.cos_zero]
  let B : CircularArc := ⟨(A.center.1+A.r*d*A.middle.1,A.center.2+A.r*d*A.middle.2),
    A.middle,A.unit,A.r*b,mul_pos A.pos hb,π,pi_pos,le_rfl⟩
  have hf : Fits (region p) B := by
    intro u hu _
    let x := A.middle.1*u.1+A.middle.2*u.2
    let y := -A.middle.2*u.1+A.middle.1*u.2
    have hxy : x^2+y^2=1 := by
      calc
        _ = (A.middle.1^2+A.middle.2^2)*(u.1^2+u.2^2) := by dsimp [x,y]; ring
        _ = 1 := by rw [A.unit,hu,one_mul]
    have hxx : x ≤ 1 ∧ -1 ≤ x := by constructor <;> nlinarith [sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]
    have cap := filled_cap p A hA.1 (d+b*x) (b*y)
      (by linarith [mul_le_mul_of_nonneg_left hxx.2 hb.le])
      (by
        calc
          _ = d^2+2*d*b*x+b^2*(x^2+y^2) := by ring
          _ ≤ (d+b)^2 := by rw [hxy]; nlinarith [mul_le_mul_of_nonneg_left hxx.1 (show 0 ≤ 2*d*b by positivity)]
          _ = 1 := by rw [hsum]; norm_num)
    have first : x*A.middle.1-y*A.middle.2=u.1 := by dsimp [x,y]; linear_combination u.1*A.unit
    have second : x*A.middle.2+y*A.middle.1=u.2 := by dsimp [x,y]; linear_combination u.2*A.unit
    convert cap using 1 <;> apply Prod.ext <;> dsimp [B] <;>
      first | linear_combination -A.r*b*first | linear_combination -A.r*b*second
  have strict := Real.mul_lt_sin (show 0 < A.a-π/2 by linarith [h.1])
    (show A.a-π/2 < π/2 by linarith)
  rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub] at strict
  have hh : 2*(A.a-π/2) < -cos A.a*π := by
    rw [← div_lt_iff₀ Real.pi_pos]
    calc
      _ = 2/π*(A.a-π/2) := by ring
      _ < _ := strict
  have longer : length A < length B := by
    change 2*A.r*A.a < 2*(A.r*b)*π
    dsimp [b]
    nlinarith [mul_pos A.pos (sub_pos.mpr hh)]
  exact (not_lt_of_ge (hA.2 B hf)) longer

private theorem cheb_cos (x : ℝ) (m : ℕ) : cheb (cos x) m = cos ((m:ℝ)*x) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more m h₀ h₁ =>
    rw [cheb,h₀,h₁]
    push_cast
    have hadd : ((m:ℝ)+2)*x = ((m:ℝ)+1)*x+x := by ring
    have hsub : (m:ℝ)*x = ((m:ℝ)+1)*x-x := by ring
    conv_lhs => rw [hsub]
    rw [hadd,cos_add,cos_sub]
    ring

private theorem chord_bound (P : Point → Prop) (m : ℕ) (hm : 2 ≤ m)
    (B : ChordData) (had : admissible P m B)
    (hmax : ∀ C, admissible P m C → score m C ≤ score m B) :
    ∃ A : CircularArc, Fits P A ∧ A.center = B.center ∧ A.middle = B.middle ∧ A.r = B.r ∧
      cos (A.a/m) = B.t ∧ sin (A.a/m) = B.s ∧ score m B ≤ length A ∧
      ∀ C : CircularArc, Fits P C → (1-(π/m)^2/6)*length C ≤ score m B := by
  obtain ⟨hu,hr,hs,heq,hcos,hcap⟩ := had
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have bound : π/(m:ℝ) ≤ π/2 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hm')]
  have ht : -1 ≤ B.t ∧ B.t < 1 := by
    constructor <;> nlinarith [sq_pos_of_pos hs,sq_nonneg (B.t-1),sq_nonneg (B.t+1)]
  let β := arccos B.t
  have hβ : 0 < β := Real.arccos_pos.mpr ht.2
  have hβu : β ≤ π/m := by
    have h := arccos_le_arccos hcos
    rwa [arccos_cos (by positivity) (by linarith [pi_pos] : π/(m:ℝ) ≤ π)] at h
  have ht' : cos β = B.t := Real.cos_arccos ht.1 ht.2.le
  have hs' : sin β = B.s := by
    rw [show sin β = √(1-B.t^2) from Real.sin_arccos _,
      show 1-B.t^2=B.s^2 by linarith, Real.sqrt_sq hs.le]
  let A : CircularArc := ⟨B.center,B.middle,hu,B.r,hr,m*β,
    mul_pos hp hβ,by simpa [mul_comm] using (le_div_iff₀ hp).mp hβu⟩
  have hdiv : A.a/m=β := by dsimp [A]; field_simp
  have ha : Fits P A := by
    change capFits P B.center B.middle B.r (cos ((m:ℝ)*β))
    rwa [← cheb_cos, ht']
  refine ⟨A,ha,rfl,rfl,rfl,hdiv ▸ ht',hdiv ▸ hs',?_,?_⟩
  · change 2*(m:ℝ)*B.r*B.s ≤ 2*B.r*((m:ℝ)*β)
    rw [← hs']
    nlinarith [mul_le_mul_of_nonneg_left (sin_le hβ.le) (show 0 ≤ 2*(m:ℝ)*B.r by positivity)]
  · intro C hc
    let x := C.a / m
    have hx : 0 < x := div_pos C.angle.1 hp
    have hxu : x ≤ π/m := div_le_div_of_nonneg_right C.angle.2 hp.le
    have hxπ : x < π := by linarith [pi_pos]
    let D : ChordData := ⟨C.center,C.middle,C.r,cos x,sin x⟩
    have hmx : (m:ℝ)*x=C.a := by dsimp [x]; field_simp
    have hD : admissible P m D := by
      refine ⟨C.unit,C.pos,sin_pos_of_pos_of_lt_pi hx hxπ,?_,?_,?_⟩
      · exact cos_sq_add_sin_sq x
      · exact cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) hxu
      · change capFits P C.center C.middle C.r (cheb (cos x) m)
        rwa [cheb_cos,hmx]
    apply le_trans _ (hmax D hD)
    have hsq : x^2 ≤ (π/m)^2 := by gcongr
    have hsin : (1-(π/m)^2/6)*x ≤ sin x := by
      nlinarith [Real.sin_ge_sub_cube hx.le, mul_le_mul_of_nonneg_right hsq hx.le]
    change (1-(π/m)^2/6)*(2*C.r*C.a) ≤ 2*(m:ℝ)*C.r*sin x
    rw [← hmx]
    nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2*(m:ℝ)*C.r from mul_nonneg (by positivity) C.pos.le)]

/-- In this triangle the diameter of every full circle is bounded by the
vertical width, while an explicit arc of radius four has length 4π/3. -/
private theorem triangle_not_full (A : CircularArc) (hA : Longest thinTriangle A) :
    A.a < π := by
  refine lt_of_le_of_ne A.angle.2 ?_
  intro hπ
  have hy : -1 ≤ A.middle.2 ∧ A.middle.2 ≤ 1 := by
    constructor <;> nlinarith [A.unit,sq_nonneg A.middle.1,
      sq_nonneg (A.middle.2-1), sq_nonneg (A.middle.2+1)]
  have hi := hA.1 (0,1) (by norm_num) (by simp [hπ]; linarith [hy.1])
  have lo := hA.1 (0,-1) (by norm_num) (by simp [hπ]; linarith [hy.2])
  simp only [thinTriangle,mul_zero,mul_one,mul_neg,add_zero] at hi lo
  have width : 2*A.r ≤ 1 := by obtain ⟨_,h₁,h₂⟩ := hi; linarith [lo.1]
  let B : CircularArc := ⟨(0,-17/5),(0,1),by norm_num,4,by norm_num,
    π/6,by positivity,by linarith [pi_pos]⟩
  have hf : Fits thinTriangle B := by
    intro u hu hb
    change cos (π/6) ≤ 0*u.1+1*u.2 at hb
    rw [cos_pi_div_six,zero_mul,one_mul,zero_add] at hb
    change 0 ≤ -17/5+4*u.2 ∧ (0+4*u.1)+4*(-17/5+4*u.2) ≤ 4 ∧
      -(0+4*u.1)+4*(-17/5+4*u.2) ≤ 4
    have hroot : (17:ℝ)/10 ≤ √3 := by
      have hh := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3, sq_nonneg (√3-17/10 : ℝ)]
    refine ⟨by linarith,?_,?_⟩
    · nlinarith [sq_nonneg (4*u.1-u.2),sq_nonneg (u.1+4*u.2-22/5)]
    · nlinarith [sq_nonneg (4*u.1+u.2),sq_nonneg (-u.1+4*u.2-22/5)]
  have hl := hA.2 B hf
  change 2*4*(π/6) ≤ 2*A.r*A.a at hl
  rw [hπ] at hl
  nlinarith [mul_le_mul_of_nonneg_right width pi_pos.le,pi_pos]

private theorem triangle_polygon : ∃ p : Fin 3 → Halfplane,
    region p = thinTriangle ∧ SolidBounded (region p) := by
  let p : Fin 3 → Halfplane := ![(0,-1,0),(1,4,4),(-1,4,4)]
  have eqn : region p = thinTriangle := by
    funext x
    apply propext
    constructor
    · intro hx
      have h₀ := hx 0
      have h₁ := hx 1
      have h₂ := hx 2
      change 0*x.1+(-1)*x.2 ≤ 0 at h₀
      change 1*x.1+4*x.2 ≤ 4 at h₁
      change (-1)*x.1+4*x.2 ≤ 4 at h₂
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i <;> norm_num [p] <;> linarith
  refine ⟨p,eqn,?_⟩
  rw [eqn]
  constructor
  · refine ⟨(0,1/2),1/4,by norm_num,?_⟩
    intro x hx
    dsimp at hx
    have h₁ : -1/4 ≤ x.1 ∧ x.1 ≤ 1/4 := by
      constructor <;> nlinarith [sq_nonneg (x.2-1/2),sq_nonneg (x.1-1/4),sq_nonneg (x.1+1/4)]
    have h₂ : 1/4 ≤ x.2 ∧ x.2 ≤ 3/4 := by
      constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg (x.2-1/4),sq_nonneg (x.2-3/4)]
    exact ⟨by linarith [h₂.1],by linarith [h₁.2,h₂.2],by linarith [h₁.1,h₂.2]⟩
  · refine ⟨5,?_⟩
    rintro x ⟨hy,h₁,h₂⟩
    have hx : x.1^2 ≤ (4:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
    have hy' : x.2^2 ≤ (1:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
    linarith

/-- Attainment of the arc-length and equal-chord maxima in a solid bounded polygon. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Halfplane), SolidBounded (region p) →
    (∃ A, Longest (region p) A) ∧ ∀ m : ℕ, 2 ≤ m →
      ∃ B, admissible (region p) m B ∧
        ∀ C, admissible (region p) m C → score m C ≤ score m B

/-- Exclude a triangle vertex as an endpoint of a maximizing arc. -/
def H2 : Prop :=
  ∀ A, Longest thinTriangle A → ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_460021.main := by
  intro attain ends
  constructor
  · intro n p hp
    obtain ⟨hA,hB⟩ := attain n p hp
    refine ⟨hA,longest_angle p,?_⟩
    intro m hm
    obtain ⟨B,hfits,hmax⟩ := hB m hm
    exact ⟨B,hfits,hmax,chord_bound _ m hm B hfits hmax⟩
  · obtain ⟨p,heq,hp⟩ := triangle_polygon
    refine ⟨heq ▸ (attain 3 p hp).1,?_⟩
    intro A ha
    exact ⟨triangle_not_full A ha,ends A ha⟩

end OMA.R_mo_460021_R1
