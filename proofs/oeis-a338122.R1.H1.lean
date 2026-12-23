import OMAReductions.R_oeis_a338122_R1

/-!
# The finite table for OEIS A338122

Insert the three fans in order. Each ray contributes one new interval for
each distinct crossing. Pair counts count a triple crossing twice, so the
last fan contributes a correction at each such crossing. The angular
inequalities count pairs, and cyclotomic divisibility detects triples.
Multiplication by a unit groups the triple tests into orbits. The final
certificates check the resulting integer counts for all 120 values of n.
-/


section

namespace A338122
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1

abbrev Row := ℤ × ℤ × ℤ
abbrev Pair := ℤ × ℤ
def apex : Fin 3 → Pair := ![(2,0),(-1,1),(-1,-1)]
noncomputable def point (x y : ℝ) : ℂ := ⟨x/2, Real.sqrt 3*y/2⟩
noncomputable def pt (a : Pair) : ℂ := point a.1 a.2

noncomputable def zeta : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
theorem zeta_eq : rootPoint 12 1 = zeta := by
  unfold rootPoint zeta
  rw [show (2 * Real.pi * (1:ℕ) / (12:ℕ) : ℝ) = Real.pi/6 by norm_num; ring]
  exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans Real.cos_pi_div_six)
    ((Complex.exp_ofReal_mul_I_im _).trans Real.sin_pi_div_six)

 
theorem root_scale {n s : ℕ} (hs : n*s=12) (j : ℕ) :
    rootPoint n j = zeta^(s*j) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by rintro rfl; simp at hs)
  have hh : (n:ℝ)*s=12 := by exact_mod_cast hs
  rw [←zeta_eq]
  unfold rootPoint
  rw [←Complex.exp_nat_mul]
  congr 1
  have angle : 2*Real.pi*j/n=(s*j:ℕ)*(2*Real.pi*(1:ℕ)/(12:ℕ)) := by
    push_cast
    field_simp
    linear_combination -(j:ℝ)*hh
  rw [angle]
  push_cast
  ring


noncomputable def values : Fin 12 → ℂ :=
  let h := Real.sqrt 3 / 2
  ![⟨1,0⟩,⟨h,1/2⟩,⟨1/2,h⟩,⟨0,1⟩,⟨-1/2,h⟩,⟨-h,1/2⟩,
    ⟨-1,0⟩,⟨-h,-1/2⟩,⟨-1/2,-h⟩,⟨0,-1⟩,⟨1/2,-h⟩,⟨h,-1/2⟩]
def idx (k : ℕ) : Fin 12 := ⟨k%12, Nat.mod_lt _ (by decide)⟩

theorem valpower (k : ℕ) : zeta^k = values (idx k) := by
  have h (j : Fin 12) : values j * zeta = values (j+1) := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    fin_cases j <;> apply Complex.ext <;>
      norm_num [values,zeta,Fin.add_def, OfNat.ofNat,Complex.mul_re,Complex.mul_im] <;> nlinarith
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,ih,h]
    congr 1
    apply Fin.ext
    simp [idx,Fin.val_add,Nat.add_mod]

theorem at_apex (i : Fin 3) : rootPoint 3 i=pt (apex i) := by
  rw [root_scale (s:=4) (by decide), valpower]
  fin_cases i <;> apply Complex.ext <;> norm_num [values,pt,point,apex,idx] <;> ring
end A338122

end

section
namespace A338122
open Complex OMA.S_oeis_a338122 Real

def cross (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re

theorem transverse_parameters {A B u v : ℂ} (h : cross u v ≠ 0) (t s : ℝ) :
    A+(t:ℂ)*u = B+(s:ℂ)*v ↔
      t=cross (B-A) v / cross u v ∧ s=cross (B-A) u / cross u v := by
  constructor
  · intro he
    have x := congrArg Complex.re he
    have y := congrArg Complex.im he
    simp [Complex.mul_re,Complex.mul_im] at x y
    constructor <;> apply (eq_div_iff h).mpr <;>
      simp [cross] <;> first | linear_combination v.im*x-v.re*y | linear_combination u.im*x-u.re*y
  · rintro ⟨rfl,rfl⟩
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] <;> field_simp <;> simp [cross] <;> ring

theorem transverse_rays {A B u v : ℂ} (h : cross u v ≠ 0) :
    (∃ t : ℝ, 0<t ∧ ∃ s : ℝ, 0<s ∧ A+(t:ℂ)*u=B+(s:ℂ)*v) ↔
    (0 < cross u v ∧ 0 < cross (B-A) v ∧ 0 < cross (B-A) u) ∨
    (cross u v < 0 ∧ cross (B-A) v < 0 ∧ cross (B-A) u < 0) := by
  simp_rw [transverse_parameters h]
  constructor
  · rintro ⟨_,ht,_,hs,rfl,rfl⟩
    rw [div_pos_iff] at ht hs
    rcases lt_or_gt_of_ne h with hn|hp
    · exact Or.inr ⟨hn,(ht.resolve_left fun a => hn.not_gt a.2).1,
        (hs.resolve_left fun a => hn.not_gt a.2).1⟩
    · exact Or.inl ⟨hp,(ht.resolve_right fun a => hp.not_gt a.2).1,
        (hs.resolve_right fun a => hp.not_gt a.2).1⟩
  · rintro (⟨hp,hv,hu⟩|⟨hp,hv,hu⟩)
    · exact ⟨_,div_pos hv hp,_,div_pos hu hp,rfl,rfl⟩
    · exact ⟨_,div_pos_of_neg_of_neg hv hp,_,div_pos_of_neg_of_neg hu hp,rfl,rfl⟩

noncomputable def turn (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*I)

theorem cross_turn (a b : ℝ) : cross (turn a) (turn b) = Real.sin (b-a) := by
  simp [turn,cross,Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,Real.sin_sub]
  ring

noncomputable def angle (N k : ℕ) : ℝ := 2*Real.pi*k/N
theorem root_turn (N k : ℕ) : rootPoint N k=turn (angle N k) := rfl

theorem turn_cross_tick (N k : ℕ) (hN : 0<N) :
    (0 < Real.sin (angle N k) ↔ 0 < k%N ∧ 2*(k%N)<N) ∧
    (Real.sin (angle N k) < 0 ↔ N<2*(k%N)) := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have per : Real.sin (angle N k)=Real.sin (angle N (k%N)) := by
    have ha : angle N k = angle N (k%N)+(k/N:ℕ)*(2*Real.pi) := by
      have hd : (k:ℝ)=(k%N:ℕ)+(N:ℝ)*(k/N:ℕ) := by exact_mod_cast (Nat.mod_add_div k N).symm
      dsimp [angle]
      field_simp
      exact hd
    rw [ha,Real.sin_add_nat_mul_two_pi]
  rw [per]
  have hm : (k%N:ℕ) < N := Nat.mod_lt _ hN
  have small : ((k%N:ℕ):ℝ)<N := by exact_mod_cast hm
  have ul : angle N (k%N)<2*Real.pi := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr small)]
  have pl : 0 ≤ angle N (k%N) := by unfold angle; positivity
  have pos : 0 < angle N (k%N) ↔ 0 < k%N := by
    simp [angle, hp,div_pos_iff_of_pos_right,Real.pi_pos]
  have half_lt : angle N (k%N)<Real.pi ↔ 2*(k%N)<N := by
    rw [angle, div_lt_iff₀ hp,show 2*Real.pi*(k%N:ℕ) = (2*(k%N:ℕ):ℝ)*Real.pi by ring,
      mul_comm Real.pi, mul_lt_mul_iff_left₀ Real.pi_pos]
    norm_cast
  have half_gt : Real.pi<angle N (k%N) ↔ N<2*(k%N) := by
    rw [angle,lt_div_iff₀ hp,show 2*Real.pi*(k%N:ℕ) = (2*(k%N:ℕ):ℝ)*Real.pi by ring,
      mul_comm Real.pi, mul_lt_mul_iff_left₀ Real.pi_pos]
    norm_cast
  rw [← pos,← half_lt,← half_gt]
  generalize angle N (k%N)=x at *
  have hs : Real.sin x = -Real.sin (x-Real.pi) := by simp [Real.sin_sub]
  constructor
  · constructor
    · intro h
      constructor
      · exact lt_of_le_of_ne pl (by rintro rfl; simp at h)
      · by_contra! hn
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hn) (by linarith : x-Real.pi≤Real.pi)
        linarith
    · exact fun ⟨h,h'⟩ => Real.sin_pos_of_pos_of_lt_pi h h'
  · constructor
    · intro h
      by_contra! hn
      exact h.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi pl hn)
    · intro h
      have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith : x-Real.pi<Real.pi)
      linarith

end A338122

end

section

namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 Real Set
open scoped ComplexConjugate

def W {n : ℕ} (j : Fin n) (z : ℂ) : Prop :=
  0 < (z/rootPoint n j).im ∧ (z/rootPoint n (j.val+1)).im < 0
def on (n : ℕ) (z : ℂ) : Prop := ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ z = (t:ℂ)*rootPoint n j
noncomputable def coord (A z : ℂ) : ℂ := (z-A)/A

/-- Wedge membership facts extracted from the argument of
@i-qedaudit in oeis-a338122.R1. -/
theorem wedge_partition {n : ℕ} (hn : 2 ≤ n) (y : ℂ) :
    ((∃ j, W (n:=n) j y) ↔ ¬ on n y) ∧
    (∀ i j : Fin n, W i y → W j y → i=j) := by
  let phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
  let step (n : ℕ) : ℝ := 2*π/n

  have root_eq_phase (n j : ℕ) : rootPoint n j = phase (step n * j) := by
    unfold rootPoint phase step
    congr 3
    ring

  have phase_sub (x y : ℝ) : phase (x-y) = phase x / phase y := by
    unfold phase
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

  have phase_period (x : ℝ) : phase (x + 2*π) = phase x := by
    unfold phase
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

  have phase_im (x : ℝ) : (phase x).im = sin x := by
    simp [phase, Complex.exp_mul_I, ← Complex.ofReal_sin]

  have polar {z : ℂ} (h : z ≠ 0) : ∃ r θ : ℝ,
      0 < r ∧ 0 ≤ θ ∧ θ < 2*π ∧ z = (r:ℂ) * phase θ := by
    have hpos := norm_pos_iff.mpr h
    have e := (Complex.norm_mul_exp_arg_mul_I z).symm
    by_cases hθ : 0 ≤ z.arg
    · exact ⟨‖z‖, z.arg, hpos, hθ, by linarith [Complex.arg_le_pi z, Real.pi_pos], e⟩
    · exact ⟨‖z‖, z.arg + 2*π, hpos, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith, by rw [phase_period]; exact e⟩

  let side (n j : ℕ) (y : ℂ) : ℝ := (y / rootPoint n j).im

  have side_polar (n j : ℕ) (r θ : ℝ) :
      side n j ((r:ℂ) * phase θ) = r * sin (θ - step n * j) := by
    dsimp only [side]
    rw [root_eq_phase, mul_div_assoc, ← phase_sub]
    simp [Complex.mul_im, phase_im]

  have sine_wedge {θ a b : ℝ} (ht : 0 ≤ θ) (htu : θ < 2*π)
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2*π) (hw : b-a ≤ π) :
      (0 < sin (θ-a) ∧ sin (θ-b) < 0) ↔ a < θ ∧ θ < b := by
    constructor
    · rintro ⟨hl,hr⟩
      constructor
      · by_contra! h
        have hm : θ-a < -π := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h')) hl
        have hh : 0 ≤ sin (θ-b + 2*π) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_add_two_pi] at hh
        linarith
      · by_contra! h
        have hm : π < θ-b := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) h')) hr
        have hh : sin (θ-a - 2*π) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at hh
        linarith
    · rintro ⟨hl,hr⟩
      exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

  let inWedge {n : ℕ} (j : Fin n) (y : ℂ) : Prop :=
    0 < side n j y ∧ side n (j.val+1) y < 0

  let onFan (n : ℕ) (y : ℂ) : Prop :=
    ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ y = (t:ℂ)*rootPoint n j

  have step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold step
    positivity

  have step_total {n : ℕ} (hn : 0 < n) : step n * n = 2*π := by
    unfold step
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

  have inWedge_polar {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {r θ : ℝ}
      (hr : 0 < r) (ht : 0 ≤ θ) (htu : θ < 2*π) :
      inWedge j ((r:ℂ)*phase θ) ↔ step n * j.val < θ ∧ θ < step n * (j.val+1) := by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs := step_pos (by omega : 0 < n)
    have hj' : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hmax := step_total (by omega : 0 < n)
    unfold inWedge
    rw [side_polar, side_polar]
    push_cast
    have neg_iff (x : ℝ) : r*x < 0 ↔ x < 0 :=
      ⟨fun h => lt_of_not_ge (fun hx => (not_lt_of_ge (mul_nonneg hr.le hx)) h),
        mul_neg_of_pos_of_neg hr⟩
    rw [mul_pos_iff_of_pos_left hr, neg_iff]
    apply sine_wedge ht htu (by positivity)
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hj' hs.le]
    · nlinarith [mul_le_mul_of_nonneg_left hn' hs.le]

  have not_onFan_of_wedge {n : ℕ} (hn : 2 ≤ n) {j : Fin n} {y : ℂ} (hy : inWedge j y) :
      ¬ onFan n y := by
    rintro ⟨k,hk,t,ht,rfl⟩
    have hpos : 0 < t := by
      rcases ht.eq_or_lt with h|h
      · subst t
        simp [inWedge, side] at hy
      · exact h
    rw [root_eq_phase] at hy
    have hs := step_pos (by omega : 0 < n)
    have hk' : (k:ℝ) < n := by exact_mod_cast hk
    have htop : step n * k < 2*π := by
      rw [←step_total (by omega : 0 < n)]
      exact mul_lt_mul_of_pos_left hk' hs
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hpos (by positivity) htop).1 hy
    have h₁' : j.val < k := by exact_mod_cast (lt_of_mul_lt_mul_left h₁ hs.le)
    have h₂' : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left h₂ hs.le)
    omega

  have unique_wedge {n : ℕ} (hn : 2 ≤ n) {y : ℂ} (hy : ¬onFan n y) :
      ∃! j : Fin n, inWedge j y := by
    have hy' : y ≠ 0 := by
      rintro rfl
      exact hy ⟨0,by omega,0,le_rfl,by simp⟩
    obtain ⟨r,θ,hr,ht,htu,e⟩ := polar hy'
    have hs := step_pos (by omega : 0 < n)
    have hx : 0 ≤ θ / step n := div_nonneg ht hs.le
    let k := ⌊θ / step n⌋₊
    have hk : k < n := by
      apply (Nat.floor_lt hx).2
      apply (div_lt_iff₀ hs).2
      rwa [mul_comm, step_total (by omega : 0 < n)]
    have lower : step n * k ≤ θ := by
      have := (le_div_iff₀ hs).1 (Nat.floor_le hx)
      simpa [k,mul_comm] using this
    have strict : step n * k < θ := by
      refine lt_of_le_of_ne lower ?_
      intro eq
      apply hy
      exact ⟨k,hk,r,hr.le,by rw [root_eq_phase,eq]; exact e⟩
    have upper : θ < step n * (k+1) := by
      have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (θ / step n))
      simpa [k,mul_comm] using this
    refine ⟨⟨k,hk⟩, (e ▸ (inWedge_polar hn _ hr ht htu).2 ⟨strict,upper⟩ : _), ?_⟩
    intro j hj
    rw [e] at hj
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hr ht htu).1 hj
    have a : j.val < k+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (h₁.trans upper) hs.le)
    have b : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (strict.trans h₂) hs.le)
    apply Fin.ext
    change j.val = k
    omega
  constructor
  · exact ⟨fun ⟨_,h⟩ => not_onFan_of_wedge hn h, fun h => (unique_wedge hn h).exists⟩
  · exact fun _ _ hi hj => (unique_wedge hn (not_onFan_of_wedge hn hi)).unique hi hj

noncomputable def zone {n : ℕ} (A : ℂ) (j : Fin n) := {z : ℂ | W j (coord A z)}

theorem zone_open {n : ℕ} (A : ℂ) (j : Fin n) : IsOpen (zone A j) := by
  change IsOpen ({z : ℂ | 0 < (coord A z / rootPoint n j).im} ∩
    {z : ℂ | (coord A z / rootPoint n (j.val+1)).im < 0})
  apply IsOpen.inter
  · apply isOpen_lt continuous_const
    unfold coord
    fun_prop
  · apply isOpen_lt _ continuous_const
    unfold coord
    fun_prop

theorem zone_convex {n : ℕ} (A : ℂ) (j : Fin n) : Convex ℝ (zone A j) := by
  have side (x y : ℂ) (a b : ℝ) (hs : a+b=1) (k : ℕ) :
      (coord A (a • x + b • y) / rootPoint n k).im =
        a*(coord A x/rootPoint n k).im + b*(coord A y/rootPoint n k).im := by
    have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hs
    have h : coord A (a • x+b • y)/rootPoint n k =
        (a:ℂ)*(coord A x/rootPoint n k)+(b:ℂ)*(coord A y/rootPoint n k) := by
      simp only [coord,Complex.real_smul,div_eq_mul_inv]
      linear_combination A*A⁻¹*(rootPoint n k)⁻¹*hc
    simpa [Complex.mul_im] using congrArg Complex.im h
  intro x hx y hy a b ha hb hs
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  constructor <;> rw [side x y a b hs]
  · rcases ha.eq_or_lt with h|h
    · simpa [←h,show b=1 by linarith] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  · rcases ha.eq_or_lt with h|h
    · simpa [←h,show b=1 by linarith] using hy'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx') (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)

def cell {I : Type*} {n : ℕ} (sources : I → ℂ) (f : I → Fin n) : Set ℂ :=
  {z | ∀ i, z ∈ zone (sources i) (f i)}

theorem cell_open {I : Type*} [Finite I] {n : ℕ} (A : I → ℂ) (f : I → Fin n) :
    IsOpen (cell A f) := by
  have e : cell A f = ⋂ i, zone (A i) (f i) := by ext; simp [cell]
  rw [e]
  exact isOpen_iInter_of_finite fun i => zone_open _ _

theorem cell_convex {I : Type*} {n : ℕ} (A : I → ℂ) (f : I → Fin n) :
    Convex ℝ (cell A f) := by
  intro x hx y hy a b ha hb hs i
  exact zone_convex _ _ (hx i) (hy i) ha hb hs

theorem cell_cover {I : Type*} {n : ℕ} (hn : 2 ≤ n) (A : I → ℂ) (z : ℂ) :
    (∃ f : I → Fin n, z ∈ cell A f) ↔ ∀ i, ¬on n (coord (A i) z) := by
  constructor
  · rintro ⟨f,h⟩ i
    exact (wedge_partition hn _).1.mp ⟨f i,h i⟩
  · intro h
    choose f hf using fun i => (wedge_partition hn _).1.mpr (h i)
    exact ⟨f,hf⟩

theorem cell_disjoint {I : Type*} {n : ℕ} (hn : 2 ≤ n) (A : I → ℂ) {f g : I → Fin n}
    (hne : f ≠ g) : Disjoint (cell A f) (cell A g) := by
  exact Set.disjoint_left.mpr fun z hf hg =>
    hne (funext fun i => (wedge_partition hn _).2 _ _ (hf i) (hg i))

end A338122.Fans

end

section

namespace A338122
open Set

/-- Count the nonempty open intervals in a partition of an open ray (or a bounded
open interval) with a finite set of points removed. A finite collection of upper
bounds includes the empty collection, which gives an unbounded ray. -/
theorem rayPartition {ι : Type*} (C : ι → Set ℝ) (B U : Finset ℝ) (l : ℝ)
    (hB : ∀ b ∈ B, l < b ∧ ∀ u ∈ U, b < u) (hU : ∀ u ∈ U, l < u)
    (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, (C i).OrdConnected)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (cover : ∀ x, (∃ i, x ∈ C i) ↔ l < x ∧ (∀ u ∈ U, x < u) ∧ x ∉ B) :
    Nat.card {i : ι // (C i).Nonempty} = B.card+1 := by
  classical
  let S := insert l B
  let gap (t : ℝ) : Set ℝ :=
    {x | t < x ∧ (∀ b ∈ B, t < b → x < b) ∧ ∀ u ∈ U, x < u}
  have tlo {t : ℝ} (ht : t ∈ S) : l ≤ t := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · rfl
    · exact (hB t h).1.le
  have tupper {t : ℝ} (ht : t ∈ S) (u) (hu : u ∈ U) : t < u := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact hU u hu
    · exact (hB _ h).2 u hu
  have nonempty {t : ℝ} (ht : t ∈ S) : (gap t).Nonempty := by
    let up := U ∪ B.filter (t < ·)
    have hu : ∀ u ∈ up, t < u := by
      intro u h
      rcases Finset.mem_union.mp h with h|h
      · exact tupper ht u h
      · exact (Finset.mem_filter.mp h).2
    obtain ⟨x,hx⟩ := Order.exists_between_finsets ({t} : Finset ℝ) up (by simpa using hu)
    refine ⟨x,hx.1 t (by simp),fun b hb h => hx.2 b ?_,fun u hu => hx.2 u ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,h⟩)
    · exact Finset.mem_union_left _ hu
  have gap_cover {t x} (ht : t ∈ S) (hx : x ∈ gap t) : ∃ i, x ∈ C i := by
    apply (cover x).mpr
    exact ⟨(tlo ht).trans_lt hx.1,hx.2.2,fun h => (lt_irrefl _) (hx.2.1 x h hx.1)⟩
  have same {t x i} (ht : t ∈ S) (hx : x ∈ gap t) (hi : x ∈ C i) : gap t ⊆ C i := by
    let V := ⋃ j : {j // j ≠ i}, C j.1
    have hdv : Disjoint (C i) V := by
      simp only [V, Set.disjoint_iUnion_right]
      exact fun j => hd i j.1 j.2.symm
    have hv : gap t ⊆ C i ∪ V := by
      intro y hy
      obtain ⟨j,hj⟩ := gap_cover ht hy
      by_cases hij : j = i
      · exact Or.inl (hij ▸ hj)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hij⟩,hj⟩)
    have goc : (gap t).OrdConnected := by
      refine Set.ordConnected_iff.mpr ?_
      intro a ha b hb _ c h
      exact ⟨ha.1.trans_le h.1,fun u hu htu => h.2.trans_lt (hb.2.1 u hu htu),
        fun u hu => h.2.trans_lt (hb.2.2 u hu)⟩
    exact (goc.isPreconnected.subset_or_subset (ho i) (isOpen_iUnion fun j : {j // j ≠ i} => ho j.1) hdv hv).resolve_right
      (fun h => Set.disjoint_left.mp hdv hi (h hx))
  have between {t v : ℝ} (ht : t ∈ S) (hv : v ∈ S) (hlt : t<v) {x y i}
      (hx : x ∈ gap t) (hy : y ∈ gap v) (hxi : x ∈ C i) (hyi : y ∈ C i) : False := by
    have hvm : v ∈ B := (Finset.mem_insert.mp hv).resolve_left (ne_of_gt ((tlo ht).trans_lt hlt))
    have hxv := hx.2.1 v hvm hlt
    have hm := (hc i).out hxi hyi (show v ∈ Icc x y from ⟨hxv.le,hy.1.le⟩)
    exact ((cover v).mp ⟨i,hm⟩).2.2 hvm
  choose pick hp using fun t : S => nonempty t.2
  choose lbl hl using fun t : S => gap_cover t.2 (hp t)
  let f (t : S) : {i // (C i).Nonempty} := ⟨lbl t,pick t,hl t⟩
  have inj : Function.Injective f := by
    intro a b hab
    have e : lbl a = lbl b := congrArg Subtype.val hab
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact False.elim (between a.2 b.2 h (hp a) (hp b) (e ▸ hl a) (hl b))
    · exact Subtype.ext h
    · exact False.elim (between b.2 a.2 h (hp b) (hp a) (hl b) (e ▸ hl a))
  have surj : Function.Surjective f := by
    rintro ⟨i,x,hx⟩
    have h := (cover x).mp ⟨i,hx⟩
    let lower := S.filter (· < x)
    have hlower : lower.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,h.1⟩⟩
    let t := lower.max' hlower
    have ht := Finset.mem_filter.mp (lower.max'_mem hlower)
    let a : S := ⟨t,ht.1⟩
    have hg : x ∈ gap a := by
      refine ⟨ht.2,?_,h.2.1⟩
      intro b hb htb
      by_contra! hh
      have hbx := lt_of_le_of_ne hh (by rintro rfl; exact h.2.2 hb)
      exact (not_le.mpr htb) (lower.le_max' b (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,hbx⟩))
    refine ⟨a,Subtype.ext ?_⟩
    by_contra ne
    exact (Set.disjoint_left.mp (hd _ _ ne)) (same a.2 (hp a) (hl a) hg) hx
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_insert_of_notMem (fun hl => (lt_irrefl l) (hB l hl).1)
end A338122

end

section

namespace A338122.Fans
open Set
open OMA.S_oeis_a338122
/-- A new ray intersects exactly one old cell per interval between its
distinct positive intersection parameters and the previous fans. -/
theorem ray_cells {I : Type*} [Finite I] {n : ℕ} (hn : 2 ≤ n) (A : I → ℂ)
    (P d : ℂ) (B : Finset ℝ) (hp : ∀ b ∈ B, 0 < b)
    (hit : ∀ t : ℝ, 0 < t → (t ∈ B ↔ ∃ i, on n (coord (A i) (P+(t:ℂ)*d)))) :
    Nat.card {f : I → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ cell A f} = B.card+1 := by
  classical
  let ray := AffineMap.lineMap (k:=ℝ) P (P+d)
  have val (t : ℝ) : ray t = P+(t:ℂ)*d := by
    simp [ray,AffineMap.lineMap_apply_module',Complex.real_smul,add_comm]
  let C (f : I → Fin n) : Set ℝ := Ioi 0 ∩ ray ⁻¹' cell A f
  have eh (f : I → Fin n) : (∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ cell A f) ↔ (C f).Nonempty := by
    simp only [C,Set.nonempty_def,Set.mem_inter_iff,Set.mem_Ioi,Set.mem_preimage,val]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eh)]
  apply A338122.rayPartition C B ∅ 0 (fun b hb => ⟨hp b hb,by simp⟩) (by simp)
  · intro f
    apply isOpen_Ioi.inter ((cell_open A f).preimage ?_)
    change Continuous (fun t => ray t)
    simp_rw [val]
    fun_prop
  · exact fun f => (convex_Ioi (0:ℝ)).ordConnected.inter ((cell_convex A f).affine_preimage ray).ordConnected
  · intro f g h
    exact Set.disjoint_left.mpr fun _ hf hg => Set.disjoint_left.mp (cell_disjoint hn A h) hf.2 hg.2
  · intro x
    simp only [C,Set.mem_inter_iff,Set.mem_Ioi,Set.mem_preimage,val,exists_and_left,
      Finset.notMem_empty, false_implies, forall_const, true_and]
    by_cases h : 0<x
    · simp [h, cell_cover hn,hit x h]
    · simp [h]
end A338122.Fans

end

section

namespace A338122.Sweep

open Set Complex Real
open scoped BigOperators Classical

private def between (U : Set ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ U, a < x ∧ x < b

private noncomputable def bit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private lemma split (U : Set ℝ) (ho : IsOpen U) (hc : U.OrdConnected)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    bit (between U a b) + bit (between U b c) =
      bit (between U a c) + bit (b ∈ U) := by
  have both : between U a b ∧ between U b c ↔ b ∈ U := by
    constructor
    · rintro ⟨⟨x,hx,_,hxb⟩,⟨y,hy,hby,_⟩⟩
      exact hc.out hx hy ⟨hxb.le,hby.le⟩
    · intro hb
      obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hb)
      obtain ⟨x,hx,hxb⟩ := exists_between (max_lt hab hl)
      obtain ⟨y,hby,hy⟩ := exists_between (lt_min hbc hu)
      exact ⟨⟨x,hs ⟨(le_max_right _ _).trans_lt hx, hxb.trans hu⟩,
        (le_max_left _ _).trans_lt hx,hxb⟩,
        y,hs ⟨hl.trans hby,hy.trans_le (min_le_right _ _)⟩,
        hby,hy.trans_le (min_le_left _ _)⟩
  have either : between U a b ∨ between U b c ↔ between U a c := by
    constructor
    · rintro (⟨x,hx,ha,hb⟩|⟨x,hx,hb,hc⟩)
      · exact ⟨x,hx,ha,hb.trans hbc⟩
      · exact ⟨x,hx,hab.trans hb,hc⟩
    · rintro ⟨x,hx,ha,hc⟩
      rcases lt_trichotomy x b with h|rfl|h
      · exact Or.inl ⟨x,hx,ha,h⟩
      · exact Or.inl (both.mpr hx).1
      · exact Or.inr ⟨x,hx,h,hc⟩
  rw [← both, ← either]
  classical
  by_cases hl : between U a b <;> by_cases hr : between U b c <;> simp [bit,hl,hr]

private lemma sum_intervals (U : Set ℝ) (ho : IsOpen U) (hc : U.OrdConnected)
    (θ : ℕ → ℝ) (hθ : StrictMono θ) (n : ℕ) :
    ∑ j ∈ Finset.range n, bit (between U (θ j) (θ (j+1))) =
      bit (between U (θ 0) (θ n)) +
      ∑ j ∈ Finset.range n, bit (0 < j ∧ θ j ∈ U) := by
  have same (a : ℝ) : ¬between U a a := fun ⟨_,_,h,k⟩ => (lt_asymm h) k
  induction n with
  | zero => simp [same,bit]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rcases n with _|k
    · simp [same,bit]
    · have e := split U ho hc (hθ (Nat.zero_lt_succ k)) (hθ (Nat.lt_succ_self (k+1)))
      simp only [Nat.zero_lt_succ, true_and]
      simp only [Nat.succ_eq_add_one] at e ⊢
      omega

/-- In any open connected cell avoiding the argument cut, the number of angular
sectors hit is one plus the number of intervening rays hit. End sectors at
the cut are allowed, as are empty cells and rays on a cell boundary. -/
theorem angular_sweep (C : Set ℂ) (ho : IsOpen C) (hc : IsPreconnected C)
    (hs : C ⊆ Complex.slitPlane) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (n : ℕ) (hstart : θ 0 = -π) (hend : θ n = π) :
    Nat.card {j : Fin n // ∃ z ∈ C, θ j < z.arg ∧ z.arg < θ (j.val + 1)} =
      (if C.Nonempty then 1 else 0) +
      Nat.card {j : Fin n // 0 < j.val ∧ ∃ z ∈ C, z.arg = θ j} := by
  classical
  let U := Complex.arg '' C
  have hu : IsOpen U := by
    have h := Complex.polarCoord.isOpen_image_of_subset_source ho hs
    have := isOpenMap_snd _ h
    simpa only [Set.image_image, Function.comp_def, Complex.polarCoord_apply] using this
  have huc : U.OrdConnected := (hc.image _ (Complex.continuousOn_arg.mono hs)).ordConnected
  have edge : between U (θ 0) (θ n) ↔ C.Nonempty := by
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,_⟩
      exact ⟨z,hz⟩
    · rintro ⟨z,hz⟩
      refine ⟨z.arg,⟨z,hz,rfl⟩,hstart ▸ Complex.neg_pi_lt_arg z,?_⟩
      rw [hend]
      exact lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi (hs hz))
  have sector (j : ℕ) : between U (θ j) (θ (j+1)) ↔
      ∃ z ∈ C, θ j < z.arg ∧ z.arg < θ (j+1) := by
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,h⟩
      exact ⟨z,hz,h⟩
    · rintro ⟨z,hz,h⟩
      exact ⟨z.arg,⟨z,hz,rfl⟩,h⟩
  have eq := sum_intervals U hu huc θ hθ n
  simp_rw [sector,edge] at eq
  simp only [bit] at eq
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at eq
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole,
    Nat.cast_id, U, Set.mem_image] using eq
end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real
open scoped BigOperators Classical

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private lemma im_div_phase (z : ℂ) (a : ℝ) :
    (z / phase a).im = ‖z‖ * Real.sin (z.arg - a) := by
  calc
    _ = (((‖z‖ : ℝ) : ℂ) * phase (z.arg - a)).im := by
      congr 1
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      simp only [phase, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      ring
    _ = _ := by
      have im (x : ℝ) : (phase x).im = Real.sin x := by
        simp [phase,Complex.exp_mul_I, ← Complex.ofReal_sin]
      simp [Complex.mul_im,im]

private lemma wedge_test {x a b : ℝ} (hx : x ∈ Ioo (-π) π)
    (ha : -π ≤ a) (hab : a < b) (hb : b ≤ π) (hw : b-a ≤ π) :
    (0 < Real.sin (x-a) ∧ Real.sin (x-b) < 0) ↔ a < x ∧ x < b := by
  obtain ⟨hxl,hxu⟩ := hx
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · by_contra! h
      have hm : x-a < -π := by
        by_contra! h'
        exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h')) hl
      have hh := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-b+2*π)
        (by linarith)
      rw [Real.sin_add_two_pi] at hh
      linarith
    · by_contra! h
      have hm : π < x-b := by
        by_contra! h'
        exact (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) h')) hr
      have hh := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : x-a-2*π ≤ 0)
        (by linarith)
      rw [Real.sin_sub_two_pi] at hh
      linarith
  · rintro ⟨hl,hr⟩
    exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

/-- On a slit-plane cell, intersecting two strict sector half-planes can be counted
by intersecting the rays themselves, once per ray in the interior of the cell. -/
theorem halfplane_sweep (C : Set ℂ) (ho : IsOpen C) (hc : IsPreconnected C)
    (hs : C ⊆ Complex.slitPlane) (θ : ℕ → ℝ) (hθ : StrictMono θ)
    (n : ℕ) (hstart : θ 0 = -π) (hend : θ n = π)
    (hw : ∀ j : Fin n, θ (j.val+1) - θ j ≤ π) :
    Nat.card {j : Fin n // ∃ z ∈ C,
      0 < (z / Complex.exp ((θ j : ℂ) * Complex.I)).im ∧
      (z / Complex.exp ((θ (j.val+1) : ℂ) * Complex.I)).im < 0} =
      (if C.Nonempty then 1 else 0) +
      Nat.card {j : Fin n // ∃ r : ℝ, 0 < r ∧
        (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) ∈ C} := by
  classical
  have zbound {z : ℂ} (hz : z ∈ C) : z.arg ∈ Ioo (-π) π :=
    ⟨Complex.neg_pi_lt_arg z,lt_of_le_of_ne (Complex.arg_le_pi z)
      (Complex.slitPlane_arg_ne_pi (hs hz))⟩
  have wg (j : Fin n) {z : ℂ} (hz : z ∈ C) :
      (0 < (z / phase (θ j)).im ∧ (z / phase (θ (j.val+1))).im < 0) ↔
      θ j < z.arg ∧ z.arg < θ (j.val+1) := by
    have nonz : 0 < ‖z‖ := norm_pos_iff.mpr ((Complex.mem_slitPlane_iff_arg.mp (hs hz)).2)
    have neg (x : ℝ) : ‖z‖*x < 0 ↔ x < 0 :=
      ⟨fun h => lt_of_not_ge fun hx => (not_lt_of_ge (mul_nonneg nonz.le hx)) h,
       mul_neg_of_pos_of_neg nonz⟩
    rw [im_div_phase,im_div_phase,mul_pos_iff_of_pos_left nonz, neg]
    apply wedge_test (zbound hz) _ (hθ (Nat.lt_succ_self _)) _ (hw j)
    · simpa only [←hstart] using hθ.monotone (Nat.zero_le j.val)
    · simpa only [←hend] using hθ.monotone j.isLt
  have ray (j : Fin n) : (0 < j.val ∧ ∃ z ∈ C, z.arg = θ j) ↔
      ∃ r : ℝ, 0 < r ∧ (r:ℂ) * phase (θ j) ∈ C := by
    constructor
    · rintro ⟨_,z,hz,he⟩
      refine ⟨‖z‖,norm_pos_iff.mpr ((Complex.mem_slitPlane_iff_arg.mp (hs hz)).2),?_⟩
      rwa [←he,phase,Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨r,hr,hz⟩
      have hj : 0 < j.val := by
        by_contra! hj
        have : θ j = -π := by rw [Nat.eq_zero_of_le_zero hj,hstart]
        have ang := zbound hz
        have he : phase (-π) = -1 := by
          rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
          simp
        rw [this,he,mul_neg_one] at ang
        have ea : (-(r:ℂ)).arg = π := by
          rw [←Complex.ofReal_neg,Complex.arg_ofReal_of_neg (neg_neg_of_pos hr)]
        exact (lt_irrefl π) (ea ▸ ang.2)
      refine ⟨hj,_,hz,?_⟩
      rw [Complex.arg_real_mul _ hr,phase,Complex.arg_exp_mul_I]
      apply (toIocMod_eq_self _).mpr
      constructor
      · rw [← hstart]
        exact hθ hj
      · have hh := (hθ (show j.val < n from j.isLt)).le
        rw [hend] at hh
        linarith
  have e := angular_sweep C ho hc hs θ hθ n hstart hend
  rw [Nat.card_congr (Equiv.subtypeEquivRight ray)] at e
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) e
  intro j
  exact exists_congr fun z => and_congr_right fun hz => wg j hz

end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real OMA.S_oeis_a338122
open scoped Classical

/-- The regular fan written with the cut at the negative real ray. -/
theorem fan_sweep {n : ℕ} (hn : 2 ≤ n) (C : Set ℂ) (ho : IsOpen C)
    (hc : IsPreconnected C) (hs : C ⊆ Complex.slitPlane) :
    Nat.card {j : Fin n // ∃ z ∈ C,
      0 < (z / (-rootPoint n j)).im ∧ (z / (-rootPoint n (j.val+1))).im < 0} =
      (if C.Nonempty then 1 else 0) +
      Nat.card {j : Fin n // ∃ r : ℝ, 0 < r ∧ (r:ℂ) * (-rootPoint n j) ∈ C} := by
  let h : ℝ := 2*π/n
  let θ (j : ℕ) : ℝ := -π + h*j
  have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0:ℝ)<n := by linarith
  have hpos : 0 < h := div_pos (by positivity) npos
  have hm : StrictMono θ := fun x y hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hxy) hpos) _
  have start : θ 0 = -π := by simp [θ]
  have stop : θ n = π := by simp [θ,h,div_mul_cancel₀ _ npos.ne']; ring
  have width (j : Fin n) : θ (j.val+1)-θ j ≤ π := by
    have hh : h ≤ π := (div_le_iff₀ npos).mpr (by nlinarith [Real.pi_pos])
    simpa [θ,mul_add] using hh
  have val (j : ℕ) : Complex.exp ((θ j : ℂ)*Complex.I) = -rootPoint n j := by
    rw [show θ j = 2*π*j/n + -π by dsimp [θ,h]; ring,Complex.ofReal_add,add_mul,
      Complex.exp_add,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    simp [rootPoint]
  simpa only [val] using halfplane_sweep C ho hc hs θ hm n start stop width

end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real OMA.S_oeis_a338122
open scoped BigOperators Classical

private lemma roots_sum {n : ℕ} (hn : 2 ≤ n) : (∑ j : Fin n, rootPoint n j) = 0 := by
  let base : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have p (j : ℕ) : rootPoint n j = base ^ j := by
    dsimp only [base]
    rw [←Complex.exp_nat_mul]
    unfold rootPoint
    congr 1
    push_cast
    ring
  simp_rw [p]
  rw [Fin.sum_univ_eq_sum_range]
  exact (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega)

theorem cut_to_slit {C : Set ℂ} {v : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → (t : ℂ)*v ∉ C) :
    {z : ℂ | -z*v ∈ C} ⊆ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  by_contra! hh
  obtain ⟨hre,him⟩ := hh
  have eq : z = (z.re:ℂ) := Complex.ext rfl (by simpa using him)
  apply h (-z.re) (by linarith)
  rw [Complex.ofReal_neg,←eq]
  exact hz

end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real OMA.S_oeis_a338122
open scoped BigOperators Classical

def meetsSector {n : ℕ} (C : Set ℂ) (j : Fin n) : Prop :=
  ∃ z ∈ C, 0 < (z/rootPoint n j).im ∧ (z/rootPoint n (j.val+1)).im < 0

def meetsRay {n : ℕ} (C : Set ℂ) (j : Fin n) : Prop :=
  ∃ t : ℝ, 0 < t ∧ (t:ℂ)*rootPoint n j ∈ C

private lemma shift_root {n : ℕ} (k j : Fin n) (t : ℕ) :
    rootPoint n ((k+j).val + t) = rootPoint n k * rootPoint n (j.val+t) := by
  let base : ℂ := Complex.exp (2*π*Complex.I/n)
  have p (a : ℕ) : rootPoint n a = base^a := by
    dsimp only [base]
    rw [←Complex.exp_nat_mul]
    unfold rootPoint
    congr 1
    push_cast
    ring
  have hpow : base^n = 1 := (Complex.isPrimitiveRoot_exp n (Nat.ne_zero_of_lt j.isLt)).pow_eq_one
  have pmod (a : ℕ) : base^(a%n) = base^a := by
    calc
      _ = base^(a%n) * (base^n)^(a/n) := by simp [hpow]
      _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [p,p,p,Fin.val_add,pow_add,pmod,pow_add,pow_add,mul_assoc]

/-- Count sectors by their bounding rays for a cell missing an arbitrary fan ray. -/
theorem fan_insert_cut {n : ℕ} (hn : 2 ≤ n) (C : Set ℂ) (ho : IsOpen C)
    (hc : IsPreconnected C) (k : Fin n) (cut : ∀ t : ℝ, 0 ≤ t → (t:ℂ)*rootPoint n k ∉ C) :
    Nat.card {j : Fin n // meetsSector C j} =
      (if C.Nonempty then 1 else 0) + Nat.card {j : Fin n // meetsRay C j} := by
  classical
  let : NeZero n := ⟨by omega⟩
  let v := rootPoint n k
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  let D : Set ℂ := {z | (-z)*v ∈ C}
  have hd : IsOpen D := ho.preimage (show Continuous (fun z : ℂ => (-z)*v) by fun_prop)
  have eqD : D = (fun z : ℂ => -z/v) '' C := by
    ext z
    constructor
    · intro hz
      exact ⟨-z*v,hz,by field_simp⟩
    · rintro ⟨u,hu,rfl⟩
      change -(-u/v)*v ∈ C
      simpa [hv] using hu
  have hdc : IsPreconnected D := eqD ▸ hc.image _ (by fun_prop)
  have hdn : D.Nonempty ↔ C.Nonempty := eqD ▸ Set.image_nonempty
  have sh0 (j : Fin n) : rootPoint n (k+j).val = v*rootPoint n j := by
    simpa only [Nat.add_zero] using shift_root k j 0
  have sh1 (j : Fin n) := shift_root k j 1
  have eval (z d : ℂ) : z/(-d) = ((-z)*v)/(v*d) := by field_simp
  have ray (j : Fin n) : (∃ t : ℝ, 0 < t ∧ (t:ℂ)*(-rootPoint n j) ∈ D) ↔ meetsRay C (k+j) := by
    unfold meetsRay
    rw [sh0]
    exact exists_congr fun t => and_congr_right fun _ => by
      change -((t:ℂ)*(-rootPoint n j))*v ∈ C ↔ _
      rw [show -((t:ℂ)*(-rootPoint n j))*v = (t:ℂ)*(v*rootPoint n j) by ring]
  have sect (j : Fin n) : (∃ z ∈ D,
      0 < (z/(-rootPoint n j)).im ∧ (z/(-rootPoint n (j.val+1))).im < 0) ↔
      meetsSector C (k+j) := by
    unfold meetsSector
    rw [sh0,sh1]
    constructor
    · rintro ⟨z,hz,lo,hi⟩
      exact ⟨-z*v,hz,(eval z _ ▸ lo),(eval z _ ▸ hi)⟩
    · rintro ⟨u,hu,lo,hi⟩
      have back : -(-u/v)*v = u := by field_simp
      refine ⟨-u/v,show -(-u/v)*v ∈ C from (by rw [back]; exact hu),?_,?_⟩
      · rwa [eval,back]
      · rwa [eval,back]
  have e := fan_sweep hn D hd hdc (cut_to_slit cut)
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft k) sect),
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft k) ray)] at e
  simpa only [hdn] using e

end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real OMA.S_oeis_a338122
open scoped Classical

private lemma small_scale {C : Set ℂ} (hC : IsOpen C) (h0 : 0 ∈ C) (z : ℂ) :
    ∃ t : ℝ, 0 < t ∧ (t:ℂ)*z ∈ C := by
  have ho : IsOpen ((fun t : ℝ => (t:ℂ)*z) ⁻¹' C) := hC.preimage (by fun_prop)
  have hz : (0:ℝ) ∈ (fun t : ℝ => (t:ℂ)*z) ⁻¹' C := by simpa using h0
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hz)
  obtain ⟨t,ht,htu⟩ := exists_between hu
  exact ⟨t,ht,hs ⟨hl.trans ht,htu⟩⟩

private lemma all_sectors {n : ℕ} (hn : 2 ≤ n) {C : Set ℂ} (hC : IsOpen C)
    (h0 : 0 ∈ C) (j : Fin n) : meetsSector C j := by
  let h : ℝ := π / n
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hp : 0 < h := div_pos Real.pi_pos hnpos
  have ht : h < π := (div_lt_iff₀ hnpos).mpr (by nlinarith [Real.pi_pos])
  have rp (i : ℕ) : rootPoint n i = phase (2*h*i) := by
    unfold rootPoint phase
    congr 3
    dsimp only [h]
    ring
  let q : ℝ := 2*h*j+h
  obtain ⟨t,ht',hc⟩ := small_scale hC h0 (phase q)
  refine ⟨_,hc,?_,?_⟩
  all_goals
    rw [rp,mul_div_assoc,show ∀ a, phase q / phase a = phase (q-a) by
      intro a; simp only [phase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]]
    have im (x : ℝ) : (phase x).im = Real.sin x := by
      simp [phase,Complex.exp_mul_I,←Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,im]
  · rw [show q-2*h*j = h by dsimp only [q]; ring]
    exact mul_pos ht' (Real.sin_pos_of_pos_of_lt_pi hp ht)
  · push_cast
    rw [show q-2*h*((j.val:ℝ)+1) = -h by dsimp only [q]; ring,Real.sin_neg]
    exact mul_neg_of_pos_of_neg ht' (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hp ht))

/-- Inserting an n-fan into any open convex cell increases its number of
regions by the number of new rays hitting its interior, with one correction
when the cell contains the source. The cell is expressed relative to that source. -/
theorem fan_insert {n : ℕ} (hn : 2 ≤ n) (C : Set ℂ) (ho : IsOpen C) (hc : Convex ℝ C) :
    Nat.card {j : Fin n // meetsSector C j} + (if (0:ℂ) ∈ C then 1 else 0) =
      (if C.Nonempty then 1 else 0) + Nat.card {j : Fin n // meetsRay C j} := by
  classical
  by_cases hz : (0:ℂ) ∈ C
  · have s := Nat.card_congr (Equiv.subtypeUnivEquiv (all_sectors hn ho hz))
    have hRay (j : Fin n) : meetsRay C j := small_scale ho hz (rootPoint n j)
    have r := Nat.card_congr (Equiv.subtypeUnivEquiv hRay)
    have ne : C.Nonempty := ⟨0,hz⟩
    rw [if_pos hz,if_pos ne,s,r,Nat.add_comm]
  · obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc ho hz
    have direction : ∃ j : Fin n, f (rootPoint n j) ≤ 0 := by
      by_contra! hh
      have z : ∑ j : Fin n, f (rootPoint n j) = 0 := by
        rw [←map_sum,roots_sum hn,map_zero]
      have j : Fin n := ⟨0,by omega⟩
      exact (ne_of_gt (Finset.sum_pos' (fun i _ => (hh i).le)
        ⟨j,Finset.mem_univ _,hh j⟩)) z
    obtain ⟨k,hk⟩ := direction
    have cut (t : ℝ) (ht : 0 ≤ t) : (t:ℂ)*rootPoint n k ∉ C := by
      intro hm
      have hh := hf _ hm
      rw [map_zero,← Complex.real_smul,map_smul,smul_eq_mul] at hh
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht hk)) hh
    simpa [hz] using fan_insert_cut hn C ho hc.isPreconnected k cut

end A338122.Sweep

namespace A338122.Sweep
open Set Complex Real
open scoped Classical BigOperators

private lemma bits {I : Type*} [Fintype I] (p : I → Prop) :
    Nat.card {i : I // p i} = ∑ i, bit (p i) := by
  classical
  simp [bit,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- The total number of refined cells is reduced to counts on individual new
rays. Each old cell containing the source is counted once in the correction. -/
theorem family_insert {I : Type*} [Fintype I] {n : ℕ} (hn : 2 ≤ n)
    (C : I → Set ℂ) (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, Convex ℝ (C i)) :
    Nat.card {p : I × Fin n // meetsSector (C p.1) p.2} +
      Nat.card {i : I // (0:ℂ) ∈ C i} =
      Nat.card {i : I // (C i).Nonempty} +
      ∑ j : Fin n, Nat.card {i : I // meetsRay (C i) j} := by
  classical
  have e (i : I) := fan_insert hn (C i) (ho i) (hc i)
  simp_rw [bits] at e ⊢
  rw [Fintype.sum_prod_type,Finset.sum_comm (f := fun j i => bit (meetsRay (C i) j)),
    ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => e i

end A338122.Sweep

end

section

namespace A338122.Sweep
open Set Complex OMA.S_oeis_a338122
open scoped Classical BigOperators

/-- A positive-time crossing of a new ray with an old ray, at a positive
parameter on both rays. -/
def crossAt {n : ℕ} (P d A : ℂ) (j : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ ∃ s : ℝ, 0 < s ∧ P + (t:ℂ)*d = A + (s:ℂ)*(A*rootPoint n j)

/-- If the old source is off the new supporting line, an old ray can cause at
most one crossing on the new ray. -/
theorem crossAt_time_unique {n : ℕ} {P d A : ℂ} {j : Fin n} {t u : ℝ}
    (hd : d ≠ 0) (off : ¬∃ r : ℝ, A = P + (r:ℂ)*d)
    (h : crossAt P d A j t) (k : crossAt P d A j u) : t = u := by
  obtain ⟨_,s,_,hs⟩ := h
  obtain ⟨_,q,_,hq⟩ := k
  by_cases eq : s=q
  · subst q
    have a : (t:ℂ)*d = (u:ℂ)*d := add_left_cancel (hs.trans hq.symm)
    exact_mod_cast mul_right_cancel₀ hd a
  · exfalso
    apply off
    use (s*u-q*t)/(s-q)
    push_cast
    have ne : (s:ℂ)-(q:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast eq)
    field_simp [ne]
    linear_combination (q:ℂ)*hs-(s:ℂ)*hq

/-- Two old rays from one source cannot have the same positive crossing
parameter on a new ray. -/
theorem crossAt_label_unique {n : ℕ} {P d A : ℂ} {i j : Fin n} {t : ℝ} (ha : A ≠ 0)
    (h : crossAt P d A i t) (k : crossAt P d A j t) : i = j := by
  obtain ⟨_,s,hs,es⟩ := h
  obtain ⟨_,q,hq,eq⟩ := k
  have e := add_left_cancel (es.symm.trans eq)
  have normeq := congrArg norm e
  have nrm (i : Fin n) : ‖rootPoint n i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hq,
    nrm,mul_one] at normeq
  have : s=q := mul_right_cancel₀ (norm_ne_zero_iff.mpr ha) normeq
  subst q
  have r := mul_left_cancel₀ ha (mul_left_cancel₀ (show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne') e)
  let base : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have powr (k : Fin n) : rootPoint n k = base^k.val := by
    dsimp only [base]
    rw [←Complex.exp_nat_mul]
    unfold rootPoint
    congr 1
    push_cast
    ring
  rw [powr,powr] at r
  exact Fin.ext ((Complex.isPrimitiveRoot_exp n (Nat.ne_zero_of_lt i.isLt)).pow_inj i.isLt j.isLt r)

private noncomputable def key {I : Type*} (R : I → ℝ → Prop)
    (i : {j : I // ∃ t, R j t}) := i.property.choose

noncomputable def breakTimes {I : Type*} [Fintype I] (R : I → ℝ → Prop) : Finset ℝ :=
  Finset.univ.image (key R)

theorem mem_breakTimes {I : Type*} [Fintype I] (R : I → ℝ → Prop)
    (ht : ∀ i t u, R i t → R i u → t=u) (t : ℝ) :
    t ∈ breakTimes R ↔ ∃ i, R i t := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨i,e ▸ i.2.choose_spec⟩
  · rintro ⟨i,h⟩
    let a : {j // ∃ t, R j t} := ⟨i,t,h⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ht i _ _ a.2.choose_spec h⟩

lemma card_breakTimes {I : Type*} [Fintype I] (R : I → ℝ → Prop)
    (hl : ∀ i j t, R i t → R j t → i=j) :
    (breakTimes R).card = Nat.card {i // ∃ t, R i t} := by
  classical
  have inj : Function.Injective (key R) := by
    intro i j he
    apply Subtype.ext
    exact hl i j (key R j) (he ▸ i.2.choose_spec) j.2.choose_spec
  simp [breakTimes,Finset.card_image_of_injective _ inj,Nat.card_eq_fintype_card]

/-- Two sources give two sets of breakpoints. Each actual triple crossing
merges one pair of breakpoints and contributes exactly one to the correction. -/
theorem two_sources_breaks {I J : Type*} [Fintype I] [Fintype J]
    (R : I → ℝ → Prop) (S : J → ℝ → Prop)
    (tr : ∀ i t u, R i t → R i u → t=u) (ts : ∀ i t u, S i t → S i u → t=u)
    (lr : ∀ i j t, R i t → R j t → i=j) (ls : ∀ i j t, S i t → S j t → i=j) :
    (breakTimes R ∪ breakTimes S).card + Nat.card {p : I×J // ∃ t, R p.1 t ∧ S p.2 t} =
      Nat.card {i : I // ∃ t, R i t} + Nat.card {j : J // ∃ t, S j t} := by
  classical
  let T (p : I×J) (t : ℝ) := R p.1 t ∧ S p.2 t
  have tT : ∀ p t u, T p t → T p u → t=u := fun p t u ht hu => tr p.1 t u ht.1 hu.1
  have lT : ∀ p q t, T p t → T q t → p=q := fun p q t hp hq =>
    Prod.ext (lr p.1 q.1 t hp.1 hq.1) (ls p.2 q.2 t hp.2 hq.2)
  have inter : breakTimes T = breakTimes R ∩ breakTimes S := by
    ext t
    rw [Finset.mem_inter,mem_breakTimes T tT,mem_breakTimes R tr,mem_breakTimes S ts]
    constructor
    · rintro ⟨⟨i,j⟩,hi,hj⟩
      exact ⟨⟨i,hi⟩,j,hj⟩
    · rintro ⟨⟨i,hi⟩,j,hj⟩
      exact ⟨(i,j),hi,hj⟩
  change _ + Nat.card {p : I×J // ∃ t, T p t} = _
  rw [←card_breakTimes R lr,←card_breakTimes S ls,←card_breakTimes T lT,inter]
  exact Finset.card_union_add_card_inter _ _

theorem two_fans_breaks {n : ℕ} {P d A B : ℂ} (hd : d ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0)
    (oa : ¬∃ t : ℝ, A = P+(t:ℂ)*d) (ob : ¬∃ t : ℝ, B = P+(t:ℂ)*d) :
    (breakTimes (crossAt (n:=n) P d A) ∪ breakTimes (crossAt (n:=n) P d B)).card +
      Nat.card {p : Fin n × Fin n // ∃ t, crossAt P d A p.1 t ∧ crossAt P d B p.2 t} =
      Nat.card {i : Fin n // ∃ t, crossAt P d A i t} +
      Nat.card {j : Fin n // ∃ t, crossAt P d B j t} := by
  exact two_sources_breaks _ _ (fun _ _ _ => crossAt_time_unique hd oa)
    (fun _ _ _ => crossAt_time_unique hd ob) (fun _ _ _ => crossAt_label_unique ha)
    (fun _ _ _ => crossAt_label_unique hb)
end A338122.Sweep

namespace A338122.Sweep
open OMA.S_oeis_a338122

/-- Along a new ray avoiding the old source, the old fan occupies precisely the
positive breakpoints. This version uses the same normalized coordinate as H1. -/
theorem old_fan_breaks {n : ℕ} {P d A : ℂ} (hd : d ≠ 0) (ha : A ≠ 0)
    (off : ¬∃ r : ℝ, A = P+(r:ℂ)*d) {t : ℝ} (ht : 0 < t) :
    t ∈ breakTimes (crossAt (n:=n) P d A) ↔
      ∃ j < n, ∃ s : ℝ, 0 ≤ s ∧ (P+(t:ℂ)*d-A)/A = (s:ℂ)*rootPoint n j := by
  rw [mem_breakTimes (crossAt (n:=n) P d A) (fun i _ _ => crossAt_time_unique (j:=i) hd off) t]
  constructor
  · rintro ⟨j,_,s,hs,he⟩
    refine ⟨j.val,j.isLt,s,hs.le,?_⟩
    apply (div_eq_iff ha).mpr
    linear_combination he
  · rintro ⟨j,hj,s,hs,he⟩
    have e := (div_eq_iff ha).mp he
    have hsp : 0 < s := lt_of_le_of_ne hs (by
      intro h0
      apply off ⟨t,?_⟩
      rw [←h0] at e
      simpa [sub_eq_zero,eq_comm] using e)
    refine ⟨⟨j,hj⟩,ht,s,hsp,?_⟩
    change P+(t:ℂ)*d = A + (s:ℂ)*(A*rootPoint n j)
    linear_combination e

end A338122.Sweep

namespace A338122.Sweep
open OMA.S_oeis_a338122

/-- A pair of distinct supporting lines meeting in a point must have different
squared complex directions whenever both directions have unit norm. The
implication below only needs the exclusion of the old source. -/
theorem different_squares_of_hit {P d A v : ℂ} {t s : ℝ}
    (off : ¬∃ r : ℝ, A=P+(r:ℂ)*d) (hh : P+(t:ℂ)*d = A+(s:ℂ)*v) :
    d^2 ≠ v^2 := by
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hv|hv
  · apply off ⟨t-s,?_⟩
    rw [←hv] at hh
    push_cast
    linear_combination -hh
  · apply off ⟨t+s,?_⟩
    rw [hv] at hh ⊢
    push_cast
    linear_combination -hh

/-- Two positive old/new incidences become one crossing precisely when the
three supporting lines satisfy their concurrency test. Either pair of old
lines may coincide. The off-line condition is only on the second old source. -/
theorem joint_iff_test {n : ℕ} {P d A B : ℂ} {i j : Fin n} (hd : d≠0)
    (off : ¬∃r : ℝ, B=P+(r:ℂ)*d) (test : Prop)
    (correct : ∀ t s : ℝ, P+(t:ℂ)*d=A+(s:ℂ)*(A*rootPoint n i) →
      ((∃ r : ℝ, P+(t:ℂ)*d=B+(r:ℂ)*(B*rootPoint n j)) ↔ test)) :
    (∃ t, crossAt P d A i t ∧ crossAt P d B j t) ↔
    (∃ t, crossAt P d A i t) ∧ (∃ t, crossAt P d B j t) ∧ test := by
  constructor
  · rintro ⟨t,ha,hb⟩
    refine ⟨⟨t,ha⟩,⟨t,hb⟩,?_⟩
    obtain ⟨_,s,_,hs⟩ := ha
    obtain ⟨_,r,_,hr⟩ := hb
    exact (correct _ _ hs).mp ⟨r,hr⟩
  · rintro ⟨⟨t,ha⟩,⟨u,hb⟩,hTest⟩
    have ha' := ha
    have hb' := hb
    obtain ⟨_,s,_,hs⟩ := ha
    obtain ⟨_,r,_,hr⟩ := hb
    obtain ⟨q,hq⟩ := (correct _ _ hs).mpr hTest
    have equal : t=u := by
      by_cases eq : q=r
      · subst r
        have a : (t:ℂ)*d = (u:ℂ)*d := add_left_cancel (hq.trans hr.symm)
        exact_mod_cast mul_right_cancel₀ hd a
      · exfalso
        apply off
        use (q*u-r*t)/(q-r)
        push_cast
        have hne : (q:ℂ)-(r:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast eq)
        field_simp [hne]
        linear_combination (r:ℂ)*hq - (q:ℂ)*hr
    exact ⟨t,ha',by simpa only [equal] using hb'⟩

end A338122.Sweep

end

section

namespace A338122.Sweep
open OMA.S_oeis_a338122 A338122.Fans
open scoped ComplexConjugate

private noncomputable def rpBase (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

private lemma rp_pow (m i : ℕ) : rootPoint m i = rpBase m ^ i := by
  dsimp only [rpBase]
  rw [← Complex.exp_nat_mul]
  unfold rootPoint
  congr 1
  push_cast
  ring

private lemma root_norm (m i : ℕ) : ‖rootPoint m i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma root_power {m : ℕ} (hm : 0 < m) (i : ℕ) : rootPoint m i ^ m = 1 := by
  rw [rp_pow, ←pow_mul, Nat.mul_comm, pow_mul]
  dsimp only [rpBase]
  rw [(Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one,one_pow]

private lemma has_index {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z^m=1) :
    ∃ i < m, rootPoint m i = z := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,hi,h⟩ := (Complex.isPrimitiveRoot_exp m hm.ne').eq_pow_of_pow_eq_one hz
  exact ⟨i,hi,(rp_pow m i).trans h⟩

-- This is the unit-circle chord calculation from @i-qedaudit's reduction.
private lemma chord {v q : ℂ} {t : ℝ} (hv : ‖v‖=1) (hq : ‖q‖=1) (ht : t≠0)
    (h : q = 1+(t:ℂ)*v) : q = -v^2 := by
  have hv' : v*conj v=1 := by simp [Complex.mul_conj',hv]
  have hq' : q*conj q=1 := by simp [Complex.mul_conj',hq]
  rw [h,map_add,map_one,map_mul,Complex.conj_ofReal] at hq'
  have he : (t:ℂ)*(v+conj v+t)=0 := by linear_combination hq'-(t:ℂ)^2*hv'
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have e := (mul_eq_zero.mp he).resolve_left ht'
  rw [h]
  linear_combination v*e-hv'

/-- A coincidence of supporting lines through two cube-root vertices covers
the whole line in the old fan, including the part behind either source. -/
theorem source_line_covered {n : ℕ} (j : Fin n) (i k : Fin 3) (hik : i≠k)
    (onLine : ∃ s : ℝ, rootPoint 3 i = rootPoint 3 k +
      (s:ℂ)*(rootPoint 3 k*rootPoint n j)) (t : ℝ) :
    on n (coord (rootPoint 3 i) (rootPoint 3 k+(t:ℂ)*(rootPoint 3 k*rootPoint n j))) := by
  let A := rootPoint 3 i
  let P := rootPoint 3 k
  let v := rootPoint n j
  have ha : A ≠ 0 := Complex.exp_ne_zero _
  have hp : P ≠ 0 := Complex.exp_ne_zero _
  have hn : 0<n := Nat.zero_lt_of_lt j.isLt
  have distinct : A≠P := by
    intro h
    change rootPoint 3 i = rootPoint 3 k at h
    rw [rp_pow,rp_pow] at h
    exact hik (Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by decide)).pow_inj i.isLt k.isLt h))
  obtain ⟨s,hs⟩ := onLine
  change A=P+(s:ℂ)*(P*v) at hs
  have hs' : s≠0 := by rintro rfl; exact distinct (by simpa using hs)
  let q := A/P
  have qe : q=1+(s:ℂ)*v := by
    apply (div_eq_iff hp).mpr
    linear_combination hs
  have e : q = -v^2 := chord (root_norm n j)
    (by simp [q,A,P,root_norm]) hs' qe
  have vn : v^n=1 := root_power hn _
  have qcube : q^3=1 := by simp [q,A,P,div_pow,root_power (by decide : 0<3)]
  have parity : q^n = (-1:ℂ)^n := by
    rw [e,← neg_one_mul,mul_pow,←pow_mul,Nat.mul_comm 2,pow_mul,vn]
    simp
  have h2 : (q^n)^2=1 := by
    rw [parity,←pow_mul,Nat.mul_comm n,pow_mul]
    norm_num
  have h3 : (q^n)^3=1 := by rw [←pow_mul,Nat.mul_comm n,pow_mul,qcube,one_pow]
  have qn : q^n=1 := by linear_combination h3-(q^n)*h2
  let w := P*v/A
  have wn : w^n=1 := by
    have ew : w = v/q := by dsimp [w,q]; field_simp
    rw [ew,div_pow,vn,qn,div_one]
  have negn : (-w)^n=1 := by rw [←neg_one_mul,mul_pow,←parity,qn,wn,mul_one]
  have he : coord A (P+(t:ℂ)*(P*v)) = ((t-s:ℝ):ℂ)*w := by
    unfold coord w
    push_cast
    field_simp
    linear_combination -hs
  change on n (coord A (P+(t:ℂ)*(P*v)))
  rw [he]
  by_cases hst : 0≤t-s
  · obtain ⟨l,hl,eq⟩ := has_index hn wn
    exact ⟨l,hl,t-s,hst,by rw [eq]⟩
  · obtain ⟨l,hl,eq⟩ := has_index hn negn
    refine ⟨l,hl,s-t,by linarith,?_⟩
    rw [eq]
    push_cast
    ring
end A338122.Sweep

end

section

namespace OMA.A338122Certificate

private def evalPowers (z : ℂ) (s : List ℕ) := (s.map (z^·)).sum

private theorem evalPowers_translate (z : ℂ) (s : List ℕ) (k : ℕ) :
    evalPowers z (s.map (k+·)) = z^k * evalPowers z s := by
  induction s with
  | nil => simp [evalPowers]
  | cons a s ih => simpa only [List.map_cons, evalPowers, List.sum_cons, pow_add, mul_add,
      add_right_inj] using ih

def cancelCertificate (n : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], ps, ns => (ps.map (·%n)).isPerm (ns.map (·%n))
  | k :: ks, ps, ns =>
    (0 < k && k < n) &&
    cancelCertificate n ks (ps ++ ns.map (k+·)) (ns ++ ps.map (k+·))

/-- Kernel-computable equality certificate for any two sums of roots of unity.
Each listed exponent multiplies the difference by a nonzero binomial 1−ζ^k. -/
theorem cancelCertificate_sound {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n)
    (ks ps ns : List ℕ) (h : cancelCertificate n ks ps ns = true) :
    (ps.map (z^·)).sum = (ns.map (z^·)).sum := by
  change evalPowers z ps = evalPowers z ns
  induction ks generalizing ps ns with
  | nil =>
    have pp := List.isPerm_iff.1 h
    have eq := (pp.map (z^·)).sum_eq
    have red (i : ℕ) : z^(i%n)=z^i := by rw [hz.eq_orderOf, pow_mod_orderOf]
    simpa [evalPowers, List.map_map, Function.comp_def, red] using eq
  | cons k ks ih =>
    simp only [cancelCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
    have e := ih _ _ h.2
    have hm (rs ts : List ℕ) : evalPowers z (rs ++ ts) = evalPowers z rs + evalPowers z ts := by
      simp [evalPowers]
    rw [hm,hm,evalPowers_translate,evalPowers_translate] at e
    have prod : (1-z^k)*(evalPowers z ps - evalPowers z ns) = 0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
      (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt h.1.1.ne' h.1.2).symm))

-- Three distinct seventh roots added to their three conjugates give -1.
example : cancelCertificate 7 [1] [0,1,2,3,4,5,6] [] = true := by decide

end OMA.A338122Certificate
namespace OMA.A338122Certificate
open Real

/-- For equal vertex spacing, the determinant of the three supporting lines
uses only the sine of three local angle sums. -/
theorem three_line_determinant (a b c t : ℝ) :
    sin a * sin (c-b+t) + sin b * sin (a-c+t) + sin c * sin (b-a+t) =
    sin t * (sin (a+b-c) + sin (b+c-a) + sin (c+a-b)) := by
  simp only [sin_add,sin_sub,cos_add,cos_sub]
  ring

end OMA.A338122Certificate

end

section

namespace OMA.A338122Certificate

open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 Polynomial
open scoped ComplexConjugate Polynomial

noncomputable def zeta (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

theorem root_eq_power (m j : ℕ) : rootPoint m j = zeta m ^ j := by
  dsimp only [zeta]
  rw [← Complex.exp_nat_mul]
  unfold rootPoint
  congr 1
  push_cast
  ring

def sixTerms {R : Type*} [CommRing R] (u v w : R) : R :=
  u + v + w - u*v - v*w - w*u


theorem line_of_identity {A v z : ℂ} (ha : ‖A‖=1) (hv : ‖v‖=1)
    (h : z-A^2*v^2*conj z=A*(1-v^2)) :
    ∃ t : ℝ, z = A + (t:ℂ)*(A*v) := by
  let d := A*v
  have hA : A*conj A = 1 := by simp [Complex.mul_conj',ha]
  have hd : d*conj d = 1 := by
    have hd' : ‖d‖ = 1 := by simp [d, ha, hv]
    simp only [Complex.mul_conj', hd']; norm_num
  have hp : z-A = d^2*conj (z-A) := by
    unfold d
    rw [map_sub]
    linear_combination h + A*v^2*hA
  have hh : conj ((z-A)*conj d) = (z-A)*conj d := by
    rw [map_mul, Complex.conj_conj]
    linear_combination -(conj d)*hp - d*conj (z-A)*hd
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 hh
  refine ⟨t, ?_⟩
  change z = A + (t:ℂ)*d
  rw [← ht]
  linear_combination -(z-A)*hd

end OMA.A338122Certificate
namespace OMA.A338122Certificate
open OMA.S_oeis_a338122 Polynomial
open scoped Polynomial

noncomputable def reducedSix (a b c : ℕ) : ℚ[X] :=
  sixTerms (X^a) (X^b) (X^c)

/-- Matching the search on the n/gcd(n,2) distinct squared angular phases. -/
theorem reduced_test {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix a b c ↔
    sixTerms ((rootPoint n a)^2) ((rootPoint n b)^2) ((rootPoint n c)^2) = 0 := by
  have hζ : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hp : IsPrimitiveRoot ((zeta n)^2) (n/n.gcd 2) := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_pow' _ (by decide), ←hζ.eq_orderOf]
  have hm : 0 < n/n.gcd 2 := Nat.div_pos (Nat.gcd_le_left 2 hn) (Nat.gcd_pos_of_pos_left 2 hn)
  rw [cyclotomic_eq_minpoly_rat hp hm, minpoly.dvd_iff]
  simp [reducedSix,sixTerms,root_eq_power,←pow_mul,Nat.mul_comm]

end OMA.A338122Certificate

namespace OMA.A338122Certificate
open Polynomial
open scoped Polynomial

/-- Every primitive root in a finite residue field must satisfy a genuine tie.
Thus a mismatch modulo a small prime is a sound negative certificate. -/
theorem reduced_test_mod {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {z : K}
    (hp : IsPrimitiveRoot z m) (a b c : ℕ)
    (h : cyclotomic m ℚ ∣ reducedSix a b c) :
    sixTerms (z^a) (z^b) (z^c) = 0 := by
  let P : ℤ[X] := sixTerms (X^a) (X^b) (X^c)
  have hi : cyclotomic m ℤ ∣ P := by
    apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic _ _)).1
    simpa [P, reducedSix, sixTerms, map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X] using h
  obtain ⟨q,hq⟩ := hi
  have ev : Polynomial.aeval z (cyclotomic m ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hp.isRoot_cyclotomic hm
  have : Polynomial.aeval z P = 0 := by rw [hq,map_mul,ev,zero_mul]
  simpa [P,sixTerms] using this

end OMA.A338122Certificate

namespace OMA.A338122Certificate
open Polynomial

def reducedTie (m a b c : ℕ) (ks : List ℕ) : Bool :=
  cancelCertificate m ks [a,b,c] [a+b,b+c,c+a]

theorem reducedTie_sound {m a b c : ℕ} {ks : List ℕ} (hm : 0 < m)
    (h : reducedTie m a b c ks = true) :
    cyclotomic m ℚ ∣ reducedSix a b c := by
  have hz : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_minpoly_rat hz hm,minpoly.dvd_iff]
  have e := cancelCertificate_sound hz ks _ _ h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pow_add] at e
  simp only [reducedSix,sixTerms,map_sub,map_add,map_mul,map_pow,aeval_X]
  linear_combination e

example : cyclotomic 15 ℚ ∣ reducedSix 1 6 11 :=
  reducedTie_sound (ks:=[5,3]) (by decide) (by decide)
end OMA.A338122Certificate

namespace OMA.A338122Certificate
open Polynomial

theorem reducedSix_mod_iff {m : ℕ} (hm : 0 < m) (a b c : ℕ) :
    cyclotomic m ℚ ∣ reducedSix (a%m) (b%m) (c%m) ↔
    cyclotomic m ℚ ∣ reducedSix a b c := by
  have hz : IsPrimitiveRoot (zeta m) m := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_minpoly_rat hz hm,minpoly.dvd_iff,minpoly.dvd_iff]
  have red (j : ℕ) : zeta m ^ (j % m) = zeta m ^ j :=
    (congrArg (fun u : ℕ => zeta m ^ (j%u)) hz.eq_orderOf).trans (pow_mod_orderOf _ _)
  simp [reducedSix,sixTerms,red]

end OMA.A338122Certificate

namespace OMA.A338122Certificate
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 Polynomial
open scoped ComplexConjugate

noncomputable def dirSquared (n : ℕ) (f : Fin 3 → ℕ) (i : Fin 3) : ℂ :=
  (rootPoint 3 i)^2 * (rootPoint n (f i))^2

def supports (n : ℕ) (f : Fin 3 → ℕ) (z : ℂ) (i : Fin 3) : Prop :=
  ∃ t : ℝ, z=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n (f i))

noncomputable def lineResidual (n : ℕ) (f : Fin 3 → ℕ) (z : ℂ) (i : Fin 3) : ℂ :=
  z-dirSquared n f i*conj z-rootPoint 3 i*(1-(rootPoint n (f i))^2)

private theorem residual_eq_zero_iff (n : ℕ) (f : Fin 3 → ℕ) (z : ℂ) (i : Fin 3) :
    lineResidual n f z i = 0 ↔ supports n f z i := by
  unfold lineResidual dirSquared supports
  rw [sub_eq_zero]
  refine ⟨line_of_identity (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _), ?_⟩
  rintro ⟨t,ht⟩
  exact line_identity (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _) ht

private theorem certificate_sum (n : ℕ) (f : Fin 3 → ℕ) (z : ℂ) :
    (∑ i : Fin 3, (dirSquared n f (i+1)-dirSquared n f (i+2))*lineResidual n f z i) =
    -(zeta 3^2-zeta 3)*sixTerms ((rootPoint n (f 0))^2) ((rootPoint n (f 1))^2) ((rootPoint n (f 2))^2) := by
  let r := zeta 3
  let u := (rootPoint n (f 0))^2
  let v := (rootPoint n (f 1))^2
  let w := (rootPoint n (f 2))^2
  have hc : r^3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  have hf : (r^2)^2=r := by linear_combination r*hc
  rw [Fin.sum_univ_three]
  have h₀ : rootPoint 3 (0 : Fin 3) = 1 := by simp [root_eq_power]
  have h₁ : rootPoint 3 (1 : Fin 3) = r := by simp [root_eq_power,r]
  have h₂ : rootPoint 3 (2 : Fin 3) = r^2 := root_eq_power 3 2
  simp only [show (0:Fin 3)+1=1 by decide, show (0:Fin 3)+2=2 by decide,
    show (1:Fin 3)+1=2 by decide, show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide, show (2:Fin 3)+2=1 by decide,
    lineResidual,dirSquared,h₀,h₁,h₂,hf,one_pow,one_mul]
  change (r^2*v-r*w)*(z-u*conj z-(1-u)) +
    (r*w-u)*(z-r^2*v*conj z-r*(1-v)) +
    (u-r^2*v)*(z-r*w*conj z-r^2*(1-w)) = -(r^2-r)*sixTerms u v w
  unfold sixTerms
  linear_combination r*v*(1-w)*hc

/-- Any choice of two nonparallel supporting lines can be the input pair. -/
theorem remaining_line_iff {n : ℕ} (hn : 0 < n) (f : Fin 3 → ℕ) (z : ℂ) (i : Fin 3)
    (already : ∀ j ≠ i, supports n f z j)
    (transverse : dirSquared n f (i+1) ≠ dirSquared n f (i+2)) :
    supports n f z i ↔ cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix (f 0) (f 1) (f 2) := by
  rw [←residual_eq_zero_iff,reduced_test hn]
  have h := certificate_sum n f z
  rw [Finset.sum_eq_single i] at h
  · have hp : IsPrimitiveRoot (zeta 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hR : zeta 3 ^ 2 - zeta 3 ≠ 0 := by
      rw [show zeta 3^2-zeta 3 = zeta 3 * (zeta 3-1) by ring]
      exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr (hp.ne_one (by decide)))
    constructor
    · intro hi
      rw [hi,mul_zero,eq_comm,mul_eq_zero] at h
      exact h.resolve_left (neg_ne_zero.mpr hR)
    · intro hZ
      rw [hZ,mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr transverse)
  · intro j _ hji
    simp only [(residual_eq_zero_iff _ _ _ _).2 (already j hji),mul_zero]
  · simp

end OMA.A338122Certificate

namespace OMA.A338122Certificate
open Polynomial

/-- A genuine cyclotomic tie passes both integer residue tests of the finite sweep. -/
theorem residue_slice_tests {m p w : ℕ} (hm : 0 < m) (hpp : Nat.Prime p)
    (hp : IsPrimitiveRoot (w : ZMod p) m) (a b c : ℕ)
    (tie : cyclotomic m ℚ ∣ reducedSix a b c) :
    let x := w^(b%m)%p
    let y := w^(c%m)%p
    let d := (1+2*p-x-y)%p
    let h := (x*y+2*p-x-y)%p
    h^m%p = d^m%p ∧ d*(w^(a%m)%p)%p = h := by
  letI : Fact p.Prime := ⟨hpp⟩
  let x := w^(b%m)%p
  let y := w^(c%m)%p
  let d := (1+2*p-x-y)%p
  let h := (x*y+2*p-x-y)%p
  change h^m%p = d^m%p ∧ d*(w^(a%m)%p)%p = h
  have hx : x < p := Nat.mod_lt _ hpp.pos
  have hy : y < p := Nat.mod_lt _ hpp.pos
  have pw (j : ℕ) : ((w^(j%m)%p : ℕ):ZMod p) = (w:ZMod p)^j := by
    rw [ZMod.natCast_mod, Nat.cast_pow,hp.eq_orderOf,pow_mod_orderOf]
  have hdx : x ≤ 1+2*p := by omega
  have hdy : y ≤ 1+2*p-x := by omega
  have hhx : x ≤ x*y+2*p := by omega
  have hhy : y ≤ x*y+2*p-x := by omega
  have dx : (d : ZMod p) = 1-(w:ZMod p)^b-(w:ZMod p)^c := by
    change (( (1+2*p-x-y)%p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_sub hdy,Nat.cast_sub hdx]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self,
      mul_zero,add_zero]
    rw [show (x:ZMod p)=(w:ZMod p)^b from pw b, show (y:ZMod p)=(w:ZMod p)^c from pw c]
  have ex : (h : ZMod p) = (w:ZMod p)^b*(w:ZMod p)^c-(w:ZMod p)^b-(w:ZMod p)^c := by
    change (( (x*y+2*p-x-y)%p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod,Nat.cast_sub hhy,Nat.cast_sub hhx]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,mul_zero,add_zero]
    rw [show (x:ZMod p)=(w:ZMod p)^b from pw b, show (y:ZMod p)=(w:ZMod p)^c from pw c]
  have eqf := reduced_test_mod hm hp a b c tie
  have eqh : (d : ZMod p) * (w:ZMod p)^a = (h:ZMod p) := by
    rw [dx,ex]
    unfold sixTerms at eqf
    linear_combination eqf
  have eqm : (h : ZMod p)^m = (d:ZMod p)^m := by
    rw [←eqh,mul_pow,←pow_mul,Nat.mul_comm a m,pow_mul,hp.pow_eq_one,one_pow,mul_one]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff (h^m) (d^m) p).1
    push_cast
    exact eqm
  · have hdv : d*(w^(a%m)%p) ≡ h [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).1
      rw [Nat.cast_mul,pw]
      exact eqh
    change d*(w^(a%m)%p)%p = h%p at hdv
    simpa [h] using hdv

end OMA.A338122Certificate

end

section

namespace A338122.Sweep
open OMA.S_oeis_a338122 OMA.A338122Certificate Polynomial

/-- A source can be inserted last in any cyclic indexing of the triangle. -/
theorem tie_iff_reduced {n : ℕ} (f : Fin 3 → Fin n) (k : Fin 3)
    (off : ∀ i : Fin 3, i ≠ k → ¬∃ r : ℝ, rootPoint 3 i =
      rootPoint 3 k+(r:ℂ)*(rootPoint 3 k*rootPoint n (f k))) :
    let P := rootPoint 3 k
    let d := P*rootPoint n (f k)
    let R := crossAt P d (rootPoint 3 (k+1 : Fin 3)) (f (k+1))
    let S := crossAt P d (rootPoint 3 (k+2 : Fin 3)) (f (k+2))
    (∃ t, R t ∧ S t) ↔ (∃ t, R t) ∧ (∃ t, S t) ∧
      cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix (f 0) (f 1) (f 2) := by
  dsimp only
  let P := rootPoint 3 k
  let d := P*rootPoint n (f k)
  have hd : d ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have e0 : k+1 ≠ k := by fin_cases k <;> decide
  have e1 : k+2 ≠ k := by fin_cases k <;> decide
  apply joint_iff_test hd (off _ e1)
  intro t s he
  let g (i : Fin 3) : ℕ := f i
  let z := P+(t:ℂ)*d
  have already (i : Fin 3) (hi : i ≠ k+2) : supports n g z i := by
    have all : ∀ k i : Fin 3, i ≠ k+2 → i=k ∨ i=k+1 := by decide
    have h := all k i hi
    rcases h with rfl|rfl
    · exact ⟨t,rfl⟩
    · exact ⟨s,he⟩
  have tr := different_squares_of_hit (off _ e0) he
  have e2 : k+2+1=k := by fin_cases k <;> decide
  have e3 : k+2+2=k+1 := by fin_cases k <;> decide
  have trans : dirSquared n g (k+2+1) ≠ dirSquared n g (k+2+2) := by
    rw [e2,e3]
    simpa only [dirSquared,g, mul_pow] using tr
  exact remaining_line_iff (Nat.zero_lt_of_lt (f k).isLt) g z (k+2) already trans

end A338122.Sweep

namespace A338122.Sweep
open OMA.S_oeis_a338122 OMA.A338122Certificate Polynomial

/-- Specialization to insertion order 2, 1, 0, with local labels a, b, c
at the three sources in their original index order. -/
theorem last_zero_tie_iff {n : ℕ} (a b c : Fin n) (off : ∀ i : Fin 2, ¬∃ r : ℝ,
    rootPoint 3 (i.val+1)=rootPoint 3 0+(r:ℂ)*(rootPoint 3 0*rootPoint n a)) :
    let P := rootPoint 3 0
    let d := P*rootPoint n a
    (∃ t, crossAt P d (rootPoint 3 1) b t ∧ crossAt P d (rootPoint 3 2) c t) ↔
      (∃ t, crossAt P d (rootPoint 3 1) b t) ∧ (∃ t, crossAt P d (rootPoint 3 2) c t) ∧
      cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix a b c := by
  let f : Fin 3 → Fin n := ![a,b,c]
  have gc (i : Fin 3) (h : i ≠ 0) : ¬∃ r : ℝ,
      rootPoint 3 i=rootPoint 3 (0:Fin 3)+(r:ℂ)*(rootPoint 3 (0:Fin 3)*rootPoint n (f 0)) := by
    fin_cases i
    · exact (h rfl).elim
    · exact off 0
    · exact off 1
  exact tie_iff_reduced f 0 gc

end A338122.Sweep

end

section

namespace A338122.Sweep
open A338122.Fans OMA.S_oeis_a338122 Set
open scoped Classical

private lemma break_pos {n : ℕ} {P d A : ℂ} (hd : d ≠ 0)
    (off : ¬∃ t : ℝ, A = P+(t:ℂ)*d) {t : ℝ} (h : t ∈ breakTimes (crossAt (n:=n) P d A)) :
    0 < t := by
  obtain ⟨_,hh⟩ := (mem_breakTimes (crossAt (n:=n) P d A) (fun i _ _ => crossAt_time_unique (j:=i) hd off) _).mp h
  exact hh.1

/-- Along a generic new ray, each crossing of an old fan contributes a new interval. -/
theorem cells_on_one_fan {n : ℕ} (hn : 2 ≤ n) (A : Fin 1 → ℂ) (P d : ℂ)
    (hd : d ≠ 0) (ha : A 0 ≠ 0) (off : ¬∃ r : ℝ, A 0=P+(r:ℂ)*d) :
    Nat.card {f : Fin 1 → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ Fans.cell A f} =
      Nat.card {j : Fin n // ∃ t, crossAt P d (A 0) j t} + 1 := by
  let B := breakTimes (crossAt (n:=n) P d (A 0))
  have hit (t : ℝ) (ht : 0<t) : t ∈ B ↔ ∃ i, on n (coord (A i) (P+(t:ℂ)*d)) := by
    have e := old_fan_breaks (n:=n) hd ha off ht
    change t ∈ B ↔ on n (coord (A 0) (P+(t:ℂ)*d)) at e
    constructor
    · intro h; exact ⟨0,e.mp h⟩
    · rintro ⟨i,h⟩; fin_cases i; exact e.mpr h
  have eq := ray_cells hn A P d B (fun _ hb => break_pos hd off hb) hit
  have sz : B.card = Nat.card {j : Fin n // ∃ t, crossAt P d (A 0) j t} :=
    card_breakTimes _ (fun _ _ _ => crossAt_label_unique ha)
  simpa only [sz] using eq

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- For two old fans, remove exactly one duplicate per proper triple crossing.
The statement holds for every new ray whose supporting line misses both old sources. -/
theorem cells_on_two_fans {n : ℕ} (hn : 2 ≤ n) (A : Fin 2 → ℂ) (P d : ℂ)
    (hd : d ≠ 0) (ha : ∀ i, A i ≠ 0) (off : ∀ i, ¬∃ r : ℝ, A i=P+(r:ℂ)*d) :
    Nat.card {f : Fin 2 → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ Fans.cell A f} +
      Nat.card {p : Fin n × Fin n // ∃ t, crossAt P d (A 0) p.1 t ∧ crossAt P d (A 1) p.2 t} =
      Nat.card {j : Fin n // ∃ t, crossAt P d (A 0) j t} +
      Nat.card {j : Fin n // ∃ t, crossAt P d (A 1) j t} + 1 := by
  let B (i : Fin 2) := breakTimes (crossAt (n:=n) P d (A i))
  have hit (t : ℝ) (ht : 0<t) : t ∈ B 0 ∪ B 1 ↔ ∃ i, on n (coord (A i) (P+(t:ℂ)*d)) := by
    have e (i : Fin 2) : t ∈ B i ↔ on n (coord (A i) (P+(t:ℂ)*d)) :=
      old_fan_breaks hd (ha i) (off i) ht
    rw [Finset.mem_union,e,e]
    constructor
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr h
  have hp (t : ℝ) (ht : t ∈ B 0 ∪ B 1) : 0 < t := by
    rcases Finset.mem_union.mp ht with h|h
    · exact break_pos hd (off 0) h
    · exact break_pos hd (off 1) h
  have eq := ray_cells hn A P d (B 0 ∪ B 1) hp hit
  have tie := two_fans_breaks (n:=n) hd (ha 0) (ha 1) (off 0) (off 1)
  rw [eq]
  dsimp only [B]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- A new ray already drawn by some earlier fan meets no open cells. -/
theorem cells_on_covered_ray {I : Type*} [Finite I] {n : ℕ} (hn : 2 ≤ n)
    (A : I → ℂ) (P d : ℂ) (h : ∀ t : ℝ, 0<t → ∃ i, on n (coord (A i) (P+(t:ℂ)*d))) :
    Nat.card {f : I → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ Fans.cell A f} = 0 := by
  have hx (f : I → Fin n) : ¬ ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ Fans.cell A f := by
    rintro ⟨t,ht,hf⟩
    obtain ⟨i,hi⟩ := h t ht
    exact (cell_cover hn A _).mp ⟨f,hf⟩ i hi
  let : IsEmpty {f : I → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*d ∈ Fans.cell A f} :=
    ⟨fun f => hx f.val f.property⟩
  exact Nat.card_of_isEmpty

end A338122.Sweep

end

section
open scoped Classical

namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def extend (P : ℂ) : ℂ →ᵃ[ℝ] ℂ where
  toFun w := P + P*w
  linear := LinearMap.mul ℝ ℂ P
  map_vadd' x y := by change P + P*(y+x)=P*y+(P+P*x); ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Insert the fan at P. The left side is the number of ordered old labels plus
a new sector label, with a correction when the new source is in an old cell. -/
theorem insert_count {I : Type*} [Fintype I] {n : ℕ} (hn : 2≤n)
    (A : I → ℂ) (P : ℂ) (hp : P≠0) :
    Nat.card {p : (I → Fin n) × Fin n // (cell A p.1 ∩ zone P p.2).Nonempty} +
      Nat.card {f : I → Fin n // P ∈ cell A f} =
    Nat.card {f : I → Fin n // (cell A f).Nonempty} +
      ∑ j : Fin n, Nat.card {f : I → Fin n // ∃ t : ℝ, 0<t ∧
        P+(t:ℂ)*(P*rootPoint n j) ∈ cell A f} := by
  classical
  let C (f : I → Fin n) := (extend P) ⁻¹' cell A f
  have openC (f) : IsOpen (C f) := by
    apply (cell_open A f).preimage
    change Continuous fun z : ℂ => P+P*z
    fun_prop
  have convexC (f) : Convex ℝ (C f) := (cell_convex A f).affine_preimage _
  have eg := A338122.Sweep.family_insert hn C openC convexC
  have undo (z) : extend P (coord P z) = z := by change P+P*((z-P)/P)=z; field_simp; ring
  have redo (z) : coord P (extend P z) = z := by change ((P+P*z)-P)/P=z; field_simp; ring
  have eq1 (p : (I → Fin n) × Fin n) :
      A338122.Sweep.meetsSector (C p.1) p.2 ↔ (cell A p.1 ∩ zone P p.2).Nonempty := by
    constructor
    · rintro ⟨w,hw,l,r⟩
      exact ⟨extend P w,hw,(show W p.2 (coord P (extend P w)) by rw [redo]; exact ⟨l,r⟩)⟩
    · rintro ⟨z,hz,hw⟩
      refine ⟨coord P z,?_,hw⟩
      change extend P (coord P z) ∈ cell A p.1
      rwa [undo]
  have eq2 (f : I → Fin n) : (0:ℂ)∈C f ↔ P ∈ cell A f := by
    change P+P*0 ∈ cell A f ↔ P ∈ cell A f
    simp
  have eq3 (f : I → Fin n) : (C f).Nonempty ↔ (cell A f).Nonempty := by
    constructor
    · rintro ⟨w,hw⟩; exact ⟨_,hw⟩
    · rintro ⟨z,hz⟩; exact ⟨coord P z,show extend P (coord P z) ∈ cell A f by rwa [undo]⟩
  have eq4 (j : Fin n) (f : I → Fin n) :
      A338122.Sweep.meetsRay (C f) j ↔ ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*(P*rootPoint n j) ∈ cell A f := by
    change (∃ t : ℝ, 0<t ∧ P+P*((t:ℂ)*rootPoint n j) ∈ cell A f) ↔ _
    simp only [mul_left_comm P]
  simp_rw [Nat.card_congr (Equiv.subtypeEquivRight eq1), Nat.card_congr (Equiv.subtypeEquivRight eq2),
    Nat.card_congr (Equiv.subtypeEquivRight eq3),fun j => Nat.card_congr (Equiv.subtypeEquivRight (eq4 j))] at eg
  exact eg
end
end A338122.Fans
namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def cells {m : ℕ} (n : ℕ) (A : Fin m → ℂ) := Nat.card {f : Fin m → Fin n // (cell A f).Nonempty}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def apexCount {m : ℕ} (n : ℕ) (A : Fin m → ℂ) (P : ℂ) := Nat.card {f : Fin m → Fin n // P ∈ cell A f}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rayCount {m : ℕ} (n : ℕ) (A : Fin m → ℂ) (P : ℂ) :=
  ∑ j : Fin n, Nat.card {f : Fin m → Fin n // ∃ t : ℝ, 0<t ∧
        P+(t:ℂ)*(P*rootPoint n j) ∈ cell A f}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem insert_cons {m n : ℕ} (hn : 2≤n) (A : Fin m → ℂ) (P : ℂ) (hp : P≠0) :
    cells n (Fin.cons P A) + apexCount n A P = cells n A + rayCount n A P := by
  let e : (Fin (m+1) → Fin n) ≃ (Fin m → Fin n) × Fin n := {
    toFun f := (Fin.tail f,f 0)
    invFun p := Fin.cons p.2 p.1
    left_inv f := by funext j; cases j using Fin.cases <;> rfl
    right_inv p := by rfl }
  let L (f : Fin (m+1) → Fin n) : Prop := (cell (Fin.cons P A) f).Nonempty
  let R (p : (Fin m → Fin n) × Fin n) : Prop := (cell A p.1 ∩ zone P p.2).Nonempty
  have eqp : ∀ f, L f ↔ R (e f) := by
    intro f
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, fun i => hz i.succ, hz 0⟩
    · rintro ⟨z,hf,hw⟩
      refine ⟨z,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact hw
      | succ i => exact hf i
  have cardEq : Nat.card {f // L f} = Nat.card {p // R p} :=
    Nat.card_congr (Equiv.subtypeEquiv (p:=L) (q:=R) e eqp)
  change Nat.card {f // L f} + _ = _
  rw [cardEq]
  exact insert_count hn A P hp


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem apex_count_value {m n : ℕ} (hn : 2≤n) (A : Fin m → ℂ) (P : ℂ) :
    apexCount n A P = if ∀ i, ¬on n (coord (A i) P) then 1 else 0 := by
  classical
  unfold apexCount
  split
  · rename_i h
    obtain ⟨f,hf⟩ := (cell_cover hn A P).mpr h
    letI : Unique {g : Fin m → Fin n // P ∈ cell A g} :=
      { default := ⟨f,hf⟩
        uniq := fun g => Subtype.ext (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (cell_disjoint hn A ne) g.2 hf) }
    exact Nat.card_unique
  · rename_i h
    letI : IsEmpty {g : Fin m → Fin n // P ∈ cell A g} :=
      ⟨fun g => h ((cell_cover hn A P).mp ⟨g,g.2⟩)⟩
    exact Nat.card_of_isEmpty
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rs (i : Fin 3) := rootPoint 3 i
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cells_region {n : ℕ} (hn : 2≤n) : regionCount n = (cells n rs : ℤ) := by
  classical
  let componentsOfCells {X I : Type} [TopologicalSpace X]
      (S : Set X) (C : I → Set X)
      (hcov : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i)
      (hd : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j)
      (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, IsPreconnected (C i)) :
      ConnectedComponents S ≃ {i : I // (C i).Nonempty} := by
    let J := {i : I // (C i).Nonempty}
    let U (j : J) : Set S := Subtype.val ⁻¹' C j.1
    have openU (j : J) : IsOpen (U j) := (ho _).preimage continuous_subtype_val
    have cover (x : S) : ∃ j : J, x ∈ U j := by
      obtain ⟨i,hi⟩ := (hcov x).1 x.2
      exact ⟨⟨i,x.val,hi⟩, hi⟩
    have uniqueU {i j : J} {x : S} (hi : x ∈ U i) (hj : x ∈ U j) : i = j :=
      Subtype.ext (hd hi hj)
    have allClopen (j : J) : IsClopen (U j) := by
      have he : (U j)ᶜ = ⋃ k : {k : J // k ≠ j}, U k.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨k,hk⟩ := cover x
          have hne : k ≠ j := fun e => hx (e ▸ hk)
          exact Set.mem_iUnion.2 ⟨⟨k,hne⟩,hk⟩
        · intro hx hj
          obtain ⟨k,hk⟩ := Set.mem_iUnion.1 hx
          exact k.2 (uniqueU hk hj)
      have hcomp : IsOpen (U j)ᶜ := he ▸ isOpen_iUnion fun k => openU k.1
      exact ⟨isOpen_compl_iff.mp hcomp, openU j⟩
    apply ConnectedComponents.equivOfIsClopenOfIsConnected allClopen
    · intro i j hne
      exact Set.disjoint_left.2 fun _ hi hj => hne (uniqueU hi hj)
    · exact Set.iUnion_eq_univ_iff.2 cover
    · intro j
      have hs : C j.1 ⊆ S := fun x hx => (hcov x).2 ⟨j.1,hx⟩
      have he : Subtype.val '' U j = C j.1 := by
        ext x
        exact ⟨fun ⟨y,hy,ey⟩ => ey ▸ hy, fun hx => ⟨⟨x,hs hx⟩,hx,rfl⟩⟩
      obtain ⟨x,hx⟩ := j.2
      refine ⟨⟨⟨x,hs hx⟩,hx⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
      rw [he]
      exact hc _
  have cov (z : ℂ) : z ∈ (trace n)ᶜ ↔ ∃ f : Fin 3 → Fin n, z ∈ cell rs f := by
    rw [cell_cover hn,regions_by_sectors.2.2]
    change (¬ ∃ i<3, ∃ j<n, ∃ t : ℝ, 0≤t ∧ z=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n j)) ↔ _
    have hnz (i : Fin 3) : rs i ≠ 0 := Complex.exp_ne_zero _
    constructor
    · intro h i ⟨j,hj,t,ht,e⟩
      apply h
      refine ⟨i,i.isLt,j,hj,t,ht,?_⟩
      have he := (div_eq_iff (hnz i)).mp e
      change z=rs i+(t:ℂ)*(rs i*rootPoint n j)
      linear_combination he
    · rintro h ⟨i,hi,j,hj,t,ht,rfl⟩
      apply h ⟨i,hi⟩
      refine ⟨j,hj,t,ht,?_⟩
      dsimp [coord,rs]
      field_simp [Complex.exp_ne_zero,rootPoint]
      ring
  have e := componentsOfCells (trace n)ᶜ (cell rs (n:=n)) cov
    (fun h h' => Classical.byContradiction fun ne => Set.disjoint_left.mp (cell_disjoint hn rs ne) h h')
    (cell_open rs) (fun f => (cell_convex rs f).isPreconnected)
  exact congrArg (Nat.cast : ℕ → ℤ) (Nat.card_congr e)
end
end A338122.Fans
namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def noSources : Fin 0 → ℂ := Fin.elim0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def firstSource : Fin 1 → ℂ := Fin.cons (rs 2) noSources
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def twoSources : Fin 2 → ℂ := Fin.cons (rs 1) firstSource

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem emptyBase (n : ℕ) (P : ℂ) : cells n noSources=1 ∧ apexCount n noSources P=1 ∧ rayCount n noSources P=n := by
  classical
  have mem0 (f : Fin 0 → Fin n) (z : ℂ) : z∈cell noSources f := fun i => i.elim0
  let f : Fin 0 → Fin n := Fin.elim0
  constructor
  · unfold cells
    letI : Nonempty {g : Fin 0 → Fin n // (cell noSources g).Nonempty} := ⟨f,0,mem0 f 0⟩
    exact Nat.card_unique
  constructor
  · unfold apexCount
    letI : Nonempty {g : Fin 0 → Fin n // P ∈ cell noSources g} := ⟨f,mem0 f P⟩
    exact Nat.card_unique
  · unfold rayCount
    have cnt (j : Fin n) : Nat.card {g : Fin 0 → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*(P*rootPoint n j)∈cell noSources g}=1 := by
      letI : Nonempty {g : Fin 0 → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*(P*rootPoint n j)∈cell noSources g} :=
        ⟨f,1,by norm_num,mem0 _ _⟩
      exact Nat.card_unique
    simp_rw [cnt]
    simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem region_ray_formula {n : ℕ} (hn : 2≤n) :
    regionCount n + (apexCount n firstSource (rs 1) : ℤ) + (apexCount n twoSources (rs 0) : ℤ)
       = (n:ℤ)+(rayCount n firstSource (rs 1):ℤ)+(rayCount n twoSources (rs 0):ℤ) := by
  have e1 := insert_cons hn noSources (rs 2) (Complex.exp_ne_zero _)
  have e2 := insert_cons hn firstSource (rs 1) (Complex.exp_ne_zero _)
  have e3 := insert_cons hn twoSources (rs 0) (Complex.exp_ne_zero _)
  have e0 := emptyBase n (rs 2)
  rw [e0.1,e0.2.1,e0.2.2] at e1
  change cells n firstSource+1 = 1+n at e1
  change cells n twoSources + _ = _ at e2
  have es : Fin.cons (rs 0) twoSources = rs := by funext i; fin_cases i <;> rfl
  rw [es] at e3
  rw [cells_region hn]
  omega

end
end A338122.Fans

namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def numerator (n : ℕ) : ℤ :=
  let r := n%120
  let lin : ℤ := match r%12 with
    | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
  let offset : ℤ := match r%12 with
    | 0 => if r=0 then 0 else if r=60 then -24 else if r%24=0 then 192 else 168
    | 1 => -10 | 3 => -2 | 4 | 8 => if r%24=4 ∨ r%24=20 then 24 else 48
    | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0
  3*(n:ℤ)^2 + lin*n+offset

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seed_iff_counts : H1 ↔ ∀ n : ℕ, 3≤n → n≤122 →
    4*regionCount n = numerator n := by
  let F (n : ℕ) := Nat.card {f : Fin 3 → Fin n // (f 0≤f 1 ∧ f 0<f 2) ∧
    ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0}
  change (∀ n : ℕ, 3≤n → n≤122 → 12*(F n:ℤ)+4*(n%2:ℕ)=numerator n) ↔ _
  have eq (n : ℕ) (hn : 3≤n) : regionCount n=3*(F n:ℤ)+(n%2:ℕ) :=
    regions_by_sectors.1 n (by omega)
  constructor <;> intro h n hl hu <;> linarith [h n hl hu,eq n hl]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seed_iff_ray_counts : H1 ↔ ∀ n : ℕ, 3≤n → n≤122 →
    4*((n:ℤ)+(rayCount n firstSource (rs 1):ℤ)+(rayCount n twoSources (rs 0):ℤ) -
      (apexCount n firstSource (rs 1):ℤ)-(apexCount n twoSources (rs 0):ℤ)) = numerator n := by
  rw [seed_iff_counts]
  constructor <;> intro h n hl hu <;> linarith [h n hl hu,region_ray_formula (n:=n) (by omega)]
end A338122.Fans

end

section

namespace A338122.Foreign
open OMA.S_oeis_a338122
open scoped ComplexConjugate

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def base (n : ℕ) := Complex.exp (2*Real.pi*Complex.I/n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem root_pow (n j : ℕ) : rootPoint n j=base n^j := by
  dsimp only [base]
  rw [←Complex.exp_nat_mul]
  unfold rootPoint
  congr 1
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pow_root {n : ℕ} (hn : 0<n) (j : ℕ) : (rootPoint n j)^n=1 := by
  rw [root_pow,←pow_mul,Nat.mul_comm,pow_mul,base,(Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one,one_pow]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem third_order {A B v : ℂ} {t : ℝ} (ha : ‖A‖=1) (hb : ‖B‖=1)
    (hab : A≠B) (hA : A^3=1) (hB : B^3=1) (hv : ‖v‖=1)
    (h : B=A+(t:ℂ)*(A*v)) : orderOf v=12 := by
  have hna : A≠0 := fun e => by simp [e] at ha
  let q := B/A
  have hq : q^3=1 := by simp [q,div_pow,hA,hB]
  have qne : q ≠ 1 := fun eq => hab ((div_eq_one_iff_eq hna).mp eq).symm
  have eq : q=1+(t:ℂ)*v := by apply (div_eq_iff hna).mpr; linear_combination h
  have nt : t≠0 := by rintro rfl; simp at eq; exact qne eq
  have nq : ‖q‖=1 := by simp [q,norm_div,ha,hb]
  have root : q = -v^2 := by
    have vnorm : v*conj v=1 := by simp [Complex.mul_conj',hv]
    have qnorm : q*conj q=1 := by simp [Complex.mul_conj',nq]
    rw [eq,map_add,map_one,map_mul,Complex.conj_ofReal] at qnorm
    have e : (t:ℂ)*(v+conj v+t)=0 := by linear_combination qnorm-(t:ℂ)^2*vnorm
    have cancel : v+conj v+t=0 := (mul_eq_zero.mp e).resolve_left (by exact_mod_cast nt)
    rw [eq]
    linear_combination v*cancel-vnorm
  have h6 : v^6=-1 := by rw [root] at hq; linear_combination -hq
  have h12 : v^12=1 := by rw [show 12=6*2 by decide,pow_mul,h6]; norm_num
  have hf : v^4≠1 := by
    intro h4
    have hh : q^2=1 := by rw [root]; linear_combination h4
    apply qne
    linear_combination hq-q*hh
  have hd := orderOf_dvd_of_pow_eq_one h12
  have h4 : ¬ orderOf v ∣ 4 := fun h => hf (orderOf_dvd_iff_pow_eq_one.mp h)
  have hn6 : ¬ orderOf v ∣ 6 := by
    intro hh
    have he := orderOf_dvd_iff_pow_eq_one.mp hh
    rw [h6] at he
    norm_num at he
  generalize orderOf v=k at *
  have hpos := Nat.le_of_dvd (by decide : 0<12) hd
  interval_cases k <;> norm_num at *

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- A ray's full supporting line can pass another source only when 12 divides n. -/
theorem twelve_of_incidence {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (j : ℕ) (t : ℝ)
    (h : rootPoint 3 k=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n j)) : 12∣n := by
  have hi : rootPoint 3 i ≠ rootPoint 3 k := by
    intro e
    rw [root_pow,root_pow] at e
    exact hne (Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by decide)).pow_inj i.isLt k.isLt e))
  have order := third_order (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)
    hi (pow_root (by decide) _) (pow_root (by decide) _) (Complex.norm_exp_ofReal_mul_I _) h
  rw [←order]
  exact orderOf_dvd_of_pow_eq_one (pow_root hn j)

end A338122.Foreign
namespace A338122.Foreign
open OMA.S_oeis_a338122

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem exists_positive_ray_iff {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) :
    (∃ j : Fin n, ∃ t : ℝ, 0<t ∧ rootPoint 3 k=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n j)) ↔
    12∣n := by
  constructor
  · rintro ⟨j,t,_,h⟩
    exact twelve_of_incidence hn i k hne j t h
  · intro hd
    let A := rootPoint 3 i
    let B := rootPoint 3 k
    have ha : ‖A‖=1 := Complex.norm_exp_ofReal_mul_I _
    have hb : ‖B‖=1 := Complex.norm_exp_ofReal_mul_I _
    have hab : A≠B := by
      intro e
      change rootPoint 3 i = rootPoint 3 k at e
      rw [root_pow,root_pow] at e
      exact hne (Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by decide)).pow_inj i.isLt k.isLt e))
    let t := ‖B-A‖
    have ht : 0<t := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
    let v := (B-A)/((t:ℂ)*A)
    have hv : ‖v‖=1 := by simp [v,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,ha,t,sub_ne_zero.mpr hab.symm]
    have he : B=A+(t:ℂ)*(A*v) := by
      dsimp only [v]
      field_simp [show (t:ℂ)≠0 by exact_mod_cast ht.ne', show A≠0 from Complex.exp_ne_zero _]
      ring
    have horder := third_order ha hb hab (pow_root (by decide : 0<3) _) (pow_root (by decide : 0<3) _) hv he
    have hvn : v^n=1 := orderOf_dvd_iff_pow_eq_one.mp (horder ▸ hd)
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨j,hj,hpow⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hvn
    refine ⟨⟨j,hj⟩,t,ht,?_⟩
    change B=A+(t:ℂ)*(A*rootPoint n j)
    rw [root_pow]
    rw [show base n ^ j = v from hpow]
    exact he
end A338122.Foreign

end

section
namespace A338122.Fans
open OMA.S_oeis_a338122

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem foreign_on {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) :
    on n (coord (rs i) (rs k)) ↔ 12∣n := by
  rw [←A338122.Foreign.exists_positive_ray_iff hn i k hne]
  have nz : rs i≠0 := Complex.exp_ne_zero _
  have ne : rs i≠rs k := by
    unfold rs
    intro h
    rw [A338122.Foreign.root_pow,A338122.Foreign.root_pow] at h
    exact hne (Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by decide)).pow_inj i.isLt k.isLt h))
  constructor
  · rintro ⟨j,hj,t,ht,h⟩
    have e := (div_eq_iff nz).mp h
    have eq : rs k=rs i+(t:ℂ)*(rs i*rootPoint n j) := by linear_combination e
    refine ⟨⟨j,hj⟩,t,?_,eq⟩
    apply lt_of_le_of_ne ht
    intro z
    rw [←z] at eq
    simp at eq
    exact ne eq.symm
  · rintro ⟨j,t,ht,e⟩
    refine ⟨j,j.isLt,t,ht.le,(div_eq_iff nz).mpr ?_⟩
    change rs k=rs i+(t:ℂ)*(rs i*rootPoint n j) at e
    linear_combination e

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem apex_values {n : ℕ} (hn : 2≤n) :
    apexCount n firstSource (rs 1) = (if 12∣n then 0 else 1) ∧
    apexCount n twoSources (rs 0) = (if 12∣n then 0 else 1) := by
  have hpos : 0<n := by omega
  have f (i : Fin 1) : on n (coord (firstSource i) (rs 1)) ↔ 12∣n := by
    fin_cases i
    exact foreign_on hpos 2 1 (by decide)
  have g (i : Fin 2) : on n (coord (twoSources i) (rs 0)) ↔ 12∣n := by
    fin_cases i
    · exact foreign_on hpos 1 0 (by decide)
    · exact foreign_on hpos 2 0 (by decide)
  rw [apex_count_value hn,apex_count_value hn]
  by_cases h : 12∣n <;> simp [f,g,h]

end A338122.Fans

end

section
namespace A338122.Model
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def meets (n a b : Nat) : Bool :=
  let d := (12*b+16*n-12*a)%(12*n)
  let e := (12*b+11*n)%(12*n)
  let h := (12*a+7*n)%(12*n)
  (0<d && d<6*n && 0<e && e<6*n && 0<h && h<6*n) ||
  (6*n<d && 6*n<e && 6*n<h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def covered (n c : Nat) : Bool :=
  12*c%(6*n)==5*n%(6*n) || 12*c%(6*n)==7*n%(6*n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k + sumUp f k


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def prevCovered (n c : ℕ) := 12*c%(6*n)==5*n%(6*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def outgoing (n c : ℕ) := sumUp (fun a => (meets n c a).toNat) n
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def incoming (n c : ℕ) := sumUp (fun b => (meets n b c).toNat) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pairTotal (n : ℕ) := sumUp (fun c =>
    (if prevCovered n c then 0 else outgoing n c) +
    (if covered n c then 0 else outgoing n c + incoming n c)) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rayTotal (n : ℕ) := sumUp (fun c =>
    (if prevCovered n c then 0 else 1) + (if covered n c then 0 else 1)) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_fin (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumUp, ih]
    exact add_comm _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem card_bool {α : Type*} [Fintype α] (p : α → Bool) :
    Nat.card {j : α // p j} = ∑ j : α, (p j).toNat := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [e,Finset.sum_boole,Nat.cast_id]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cardIndicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {j : α // p j} = ∑ j : α, if p j then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

end A338122.Model

end

section
namespace A338122
open OMA.S_oeis_a338122

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def chordTick (i k : Fin 3) : ℕ := (4*i.val+(if (k.val+3-i.val)%3=1 then 5 else 7))%12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem triangle_chord (i k : Fin 3) (h : i ≠ k) :
    rootPoint 3 k - rootPoint 3 i = (Real.sqrt 3 : ℂ)*rootPoint 12 (chordTick i k) := by
  rw [at_apex,at_apex,root_scale (n:=12) (s:=1) (by decide),valpower]
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> fin_cases k <;>
    first | exact (h rfl).elim
          | apply Complex.ext <;>
              norm_num [pt,point,apex,idx,chordTick,values,Complex.mul_re,Complex.mul_im] <;> nlinarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tickMul (n a b : ℕ) (hn : n≠0) :
    rootPoint n a*rootPoint n b = rootPoint n (a+b) := by
  unfold rootPoint
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem finer {n : ℕ} (hn : n≠0) {m : ℕ} (hm : m≠0) (k : ℕ) :
    rootPoint n k = rootPoint (m*n) (m*k) := by
  unfold rootPoint
  congr 3
  push_cast
  field_simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def tick (n : ℕ) (i : Fin 3) (j : ℕ) := 4*n*i.val+12*j

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem direction_tick {n : ℕ} (hn : 0<n) (i : Fin 3) (j : ℕ) :
    rootPoint 3 i*rootPoint n j=rootPoint (12*n) (tick n i j) := by
  have e := finer (n:=3) (by decide) (m:=4*n) (by omega) i.val
  rw [show 4*n*3=12*n by omega] at e
  rw [e,finer hn.ne' (m:=12) (by decide),tickMul _ _ _ (by omega)]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem displacement_tick {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) :
    rootPoint 3 k-rootPoint 3 i=(Real.sqrt 3:ℂ)*rootPoint (12*n) (n*chordTick i k) := by
  rw [triangle_chord i k hne, finer (n:=12) (by decide) hn.ne' (chordTick i k),Nat.mul_comm n 12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem shifted_sin {N a b : ℕ} (hN : 0<N) (ha : a≤b+2*N) :
    Real.sin (angle N b-angle N a)=Real.sin (angle N (b+2*N-a)) := by
  have hp : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have e : angle N (b+2*N-a)=angle N b-angle N a+2*(2*Real.pi) := by
    unfold angle
    rw [Nat.cast_sub ha]
    push_cast
    field_simp
    ring
  rw [e]
  simpa using (Real.sin_add_nat_mul_two_pi (angle N b-angle N a) 2).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sgn (N a b : ℕ) : ℤ :=
  let r := (b+2*N-a)%N
  if 0<r ∧ 2*r<N then 1 else if N<2*r then -1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sign_of_cross {N a b : ℕ} (hN : 0<N) (ha : a≤b+2*N) :
    (0<cross (rootPoint N a) (rootPoint N b) ↔ sgn N a b=1) ∧
    (cross (rootPoint N a) (rootPoint N b)<0 ↔ sgn N a b= -1) := by
  rw [root_turn,root_turn,cross_turn,shifted_sin hN ha]
  obtain ⟨hp,hn⟩ := turn_cross_tick N (b+2*N-a) hN
  rw [hp,hn]
  simp only [sgn]
  set r := (b+2*N-a)%N
  by_cases p : 0<r ∧ 2*r<N
  · have q : ¬ N<2*r := by omega
    simp [p,q]
  · by_cases q : N<2*r <;> simp [p,q]
end A338122
namespace A338122
open OMA.S_oeis_a338122 Complex

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem parallel_scale {u v : ℂ} (hu : u≠0) (h : cross u v=0) : ∃ s : ℝ, v=(s:ℂ)*u := by
  by_cases h₁ : u.re=0
  · have h₂ : u.im≠0 := by intro hi; exact hu (Complex.ext h₁ hi)
    refine ⟨v.im/u.im,Complex.ext ?_ ?_⟩
    · simp only [cross,h₁,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
      simp [Complex.re_ofReal_mul,h₁,h.resolve_left h₂]
    · rw [Complex.im_ofReal_mul,div_mul_cancel₀ _ h₂]
  · refine ⟨v.re/u.re,Complex.ext ?_ ?_⟩
    · rw [Complex.re_ofReal_mul,div_mul_cancel₀ _ h₁]
    · rw [Complex.im_ofReal_mul]
      field_simp
      unfold cross at h
      linarith only [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pos_cross_iff {A B u v : ℂ} (hu : u≠0) (off : ¬∃ r : ℝ, B=A+(r:ℂ)*u) :
    (∃ t : ℝ, 0<t ∧ ∃ s : ℝ, 0<s ∧ A+(t:ℂ)*u=B+(s:ℂ)*v) ↔
    (0 < cross u v ∧ 0 < cross (B-A) v ∧ 0 < cross (B-A) u) ∨
    (cross u v < 0 ∧ cross (B-A) v < 0 ∧ cross (B-A) u < 0) := by
  by_cases h : cross u v=0
  · simp only [h,lt_self_iff_false,false_and,or_self,iff_false]
    obtain ⟨m,hm⟩ := parallel_scale hu h
    rintro ⟨t,_,s,_,hs⟩
    apply off
    refine ⟨t-s*m,?_⟩
    rw [hm] at hs
    push_cast
    linear_combination -hs
  · exact transverse_rays h

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def edge (n : ℕ) (i k : Fin 3) (a b : ℕ) : Bool :=
  let N := 12*n
  let u := tick n i a
  let v := tick n k b
  let q := n*chordTick i k
  let d := sgn N u v
  d != 0 && sgn N q v==d && sgn N q u==d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pattern (A B u v : ℂ) : Prop :=
  (0 < cross u v ∧ 0 < cross (B-A) v ∧ 0 < cross (B-A) u) ∨
  (cross u v < 0 ∧ cross (B-A) v < 0 ∧ cross (B-A) u < 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pattern_comm (A B u v : ℂ) : pattern A B u v ↔ pattern B A v u := by
  have he : cross v u = -cross u v := by unfold cross; ring
  have hh (w : ℂ) : cross (A-B) w= -cross (B-A) w := by simp [cross]; ring
  simp only [pattern,he,hh,neg_pos,neg_lt_zero]
  tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pattern_iff_edge {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a b : Fin n) :
    pattern (rootPoint 3 i) (rootPoint 3 k) (rootPoint 3 i*rootPoint n a) (rootPoint 3 k*rootPoint n b)
        ↔ edge n i k a b = true := by
  rw [pattern,direction_tick hn i a,direction_tick hn k b,displacement_tick hn i k hne]
  have sc (x y : ℂ) : cross ((Real.sqrt 3 : ℂ)*x) y = Real.sqrt 3*cross x y := by
    simp only [cross,Complex.re_ofReal_mul,Complex.im_ofReal_mul]; ring
  have hp : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have neg (x : ℝ) : Real.sqrt 3*x<0 ↔ x<0 :=
    ⟨fun h => lt_of_not_ge fun hx => (not_lt_of_ge (mul_nonneg hp.le hx)) h,mul_neg_of_pos_of_neg hp⟩
  rw [sc,sc,mul_pos_iff_of_pos_left hp,mul_pos_iff_of_pos_left hp,
    neg,neg]
  have ti (i : Fin 3) (j : Fin n) : tick n i j ≤ 24*n := by
    have hi := i.isLt
    have hj := j.isLt
    unfold tick
    nlinarith [Nat.mul_le_mul_left (4*n) (show i.val≤2 by omega)]
  have tq : n*chordTick i k ≤ 24*n := by
    have he : chordTick i k < 12 := Nat.mod_lt _ (by decide)
    nlinarith [Nat.mul_le_mul_left n (show chordTick i k≤11 by omega)]
  have hc := sign_of_cross (N:=12*n) (a:=tick n i a) (b:=tick n k b) (by omega) (by have := ti i a; omega)
  have hi := sign_of_cross (N:=12*n) (a:=n*chordTick i k) (b:=tick n i a) (by omega) (by omega)
  have hk := sign_of_cross (N:=12*n) (a:=n*chordTick i k) (b:=tick n k b) (by omega) (by omega)
  rw [hc.1,hc.2,hi.1,hi.2,hk.1,hk.2]
  simp only [edge,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  have ran (r s : ℕ) : sgn (12*n) r s=0 ∨ sgn (12*n) r s=1 ∨ sgn (12*n) r s= -1 := by
    simp only [sgn]; split_ifs <;> simp
  have := ran (tick n i a) (tick n k b)
  grind


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem edge_iff {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a b : Fin n)
    (off : ¬∃ t : ℝ, rootPoint 3 k=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n a)) :
    (∃ t : ℝ, 0<t ∧ ∃ s : ℝ, 0<s ∧ rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n a)=
      rootPoint 3 k+(s:ℂ)*(rootPoint 3 k*rootPoint n b)) ↔ edge n i k a b = true := by
  exact (pos_cross_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) off).trans
    (pattern_iff_edge hn i k hne a b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem edge_comm {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a b : Fin n) :
    edge n i k a b = edge n k i b a := by
  apply Bool.eq_iff_iff.mpr
  rw [←pattern_iff_edge hn i k hne,←pattern_iff_edge hn k i hne.symm]
  exact pattern_comm _ _ _ _

end A338122

namespace A338122
open OMA.S_oeis_a338122

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sideb (n : ℕ) (i k : Fin 3) (a : Fin n) : Bool :=
  (12*a.val)%(6*n) == (if (k.val+3-i.val)%3=1 then 5*n else 7*n)%(6*n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem source_on_line {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a : Fin n) :
    (∃ t : ℝ, rootPoint 3 k=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n a)) ↔
    cross (rootPoint 3 i*rootPoint n a) (rootPoint 3 k-rootPoint 3 i)=0 := by
  constructor
  · rintro ⟨t,h⟩
    rw [h,add_sub_cancel_left]
    simp only [cross,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  · intro h
    obtain ⟨s,hs⟩ := parallel_scale (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) h
    change rootPoint 3 k-rootPoint 3 i=(s:ℂ)*(rootPoint 3 i*rootPoint n a) at hs
    exact ⟨s, by linear_combination hs⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sign_zero {N a b : ℕ} (hN : 0<N) (ha : a≤b+2*N) :
    cross (rootPoint N a) (rootPoint N b)=0 ↔ sgn N a b=0 := by
  obtain ⟨hp,hn⟩ := sign_of_cross hN ha
  have hs : sgn N a b=0 ∨ sgn N a b=1 ∨ sgn N a b= -1 := by simp only [sgn]; split_ifs <;> simp
  rcases lt_trichotomy 0 (cross (rootPoint N a) (rootPoint N b)) with h|h|h
  · simp [h.ne', hp.mp h]
  · have np : sgn N a b ≠ 1 := fun e => (not_lt_of_ge h.ge) (hp.mpr e)
    have nn : sgn N a b ≠ -1 := fun e => (not_lt_of_ge h.le) (hn.mpr e)
    have ez := hs.resolve_right (not_or.mpr ⟨np,nn⟩)
    simp [←h,ez]
  · simp [h.ne,hn.mp h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sign_zero_mod {m a b : ℕ} (hm : 0 < m) (ha : a ≤ b+4*m) :
    sgn (2*m) a b=0 ↔ a%m=b%m := by
  let t := b+4*m-a
  have d : a+t=b+4*m := by dsimp only [t]; omega
  have hm2 := Nat.mod_lt t (by omega : 0<2*m)
  have z : sgn (2*m) a b=0 ↔ t%(2*m)=0 ∨ t%(2*m)=m := by
    simp only [sgn,show 2*(2*m)=4*m by omega]
    change (if 0<t%(2*m) ∧ 2*(t%(2*m))<2*m then (1:ℤ) else if 2*m < 2*(t%(2*m)) then -1 else 0)=0 ↔ _
    set r := t%(2*m)
    by_cases p : 0<r ∧ 2*r<2*m
    · have nz : r≠0 := by omega
      have ns : r≠m := by omega
      simp [p,nz,ns]
    · by_cases q : 2*m<2*r
      · have nz : r≠0 := by omega
        have ns : r≠m := by omega
        rw [if_neg p,if_pos q]
        norm_num [nz,ns]
      · have e : r=0 ∨ r=m := by omega
        rw [if_neg p,if_neg q]
        simp only [true_iff,eq_self]
        exact e
  rw [z]
  have half : t%(2*m)=0 ∨ t%(2*m)=m ↔ t%m=0 := by
    have hh : (t%(2*m))%m=t%m := Nat.mod_mod_of_dvd _ (by simp)
    constructor
    · rintro (e|e) <;> simp [←hh,e]
    · intro h
      rw [←hh] at h
      obtain ⟨r,he⟩ := Nat.dvd_of_mod_eq_zero h
      have rr : r < 2 := by by_contra! hh; nlinarith [Nat.mul_le_mul_left m hh]
      rcases (show r=0 ∨ r=1 by omega) with hr | hr
      · exact Or.inl (by simpa only [hr,Nat.mul_zero] using he)
      · exact Or.inr (by simpa only [hr,Nat.mul_one] using he)
  rw [half]
  have e : a+t ≡ b [MOD m] := by rw [d]; simp [Nat.ModEq]
  constructor
  · intro h
    change a%m=b%m
    simpa [Nat.ModEq,Nat.add_mod,h] using e
  · intro h
    have h' : a ≡ b [MOD m] := h
    exact (Nat.ModEq.add_left_cancel' a (e.trans h'.symm : a+t ≡ a+0 [MOD m]))


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem side_iff {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a : Fin n) :
    (∃ t : ℝ, rootPoint 3 k = rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*rootPoint n a)) ↔
    sideb n i k a = true := by
  rw [source_on_line hn i k hne, direction_tick hn,displacement_tick hn i k hne]
  have sc (u v : ℂ) : cross u ((Real.sqrt 3:ℂ)*v)=Real.sqrt 3*cross u v := by
    simp only [cross,Complex.re_ofReal_mul,Complex.im_ofReal_mul]; ring
  rw [sc,mul_eq_zero,or_iff_right (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
  have ti : tick n i a ≤ 24*n := by
    unfold tick
    have ha := a.isLt
    nlinarith [Nat.mul_le_mul_left (4*n) (show i.val≤2 by omega)]
  rw [sign_zero (by omega) (by omega),show 12*n=2*(6*n) by omega,sign_zero_mod (by omega) (by omega)]
  let u : ℕ := if (k.val+3-i.val)%3=1 then 5 else 7
  have he : n*chordTick i k ≡ 4*n*i.val+n*u [MOD 6*n] := by
    have h := (Nat.mod_modEq (4*i.val+u) 12).mul_left' n
    have hh := h.of_dvd (show 6*n ∣ n*12 from ⟨2,by omega⟩)
    convert hh using 1 <;> first | rfl | ring
  have hs : (if (k.val+3-i.val)%3=1 then 5*n else 7*n) = n*u := by dsimp [u]; split <;> omega
  simp only [sideb,beq_iff_eq,hs]
  change (4*n*i.val+12*a.val ≡ n*chordTick i k [MOD 6*n]) ↔ 12*a.val ≡ n*u [MOD 6*n]
  exact ⟨fun h => (h.trans he).add_left_cancel' _, fun h => (h.add_left _).trans he.symm⟩
end A338122

end

section
namespace A338122

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Two nonzero determinants and the chord tests have matching signs exactly
when their angular residues lie in the same open half turn. -/
private def signBand (n k : ℕ) : ℤ := if 0<k ∧ k<6*n then 1 else if 6*n<k then -1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem tickSgn (n a b : ℕ) :
    sgn (12*n) a b=signBand n ((b+24*n-a)%(12*n)) := by
  simp only [sgn,signBand]
  rw [show 2*(12*n)=24*n by omega]
  split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem tripleSigns (n d e h : ℕ) :
    ((signBand n d != 0 && signBand n e == signBand n d && signBand n h == signBand n d) =
    ((0<d && d<6*n && 0<e && e<6*n && 0<h && h<6*n) || (6*n<d && 6*n<e && 6*n<h))) := by
  unfold signBand
  split_ifs <;> simp_all <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem mod_steps {x y m : ℕ} (hh : x=y ∨ x=y+m ∨ x=y+m+m) :
    x%m=y%m := by rcases hh with rfl|rfl|rfl <;> simp [Nat.add_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem forward_edge {n : ℕ} (i k : Fin 3) (h : (k.val+3-i.val)%3=1) (a b : Fin n) :
    edge n i k a b = Model.meets n a b := by
  have aa := a.isLt
  have bb := b.isLt
  have cases3 : ∀ i k : Fin 3, (k.val+3-i.val)%3=1 →
      (i=0 ∧ k=1) ∨ (i=1 ∧ k=2) ∨ (i=2 ∧ k=0) := by decide
  have t0 (x : ℕ) : tick n 0 x = 12*x := by change 4*n*0+12*x=12*x; omega
  have t1 (x : ℕ) : tick n 1 x = 4*n+12*x := by change 4*n*1+12*x=4*n+12*x; omega
  have t2 (x : ℕ) : tick n 2 x = 8*n+12*x := by change 4*n*2+12*x=8*n+12*x; omega
  have q01 : n*chordTick 0 1 = 5*n := by change n*5=5*n; ring
  have q12 : n*chordTick 1 2 = 9*n := by change n*9=9*n; ring
  have q20 : n*chordTick 2 0 = n := by change n*1=n; omega
  have d : (tick n k b+24*n-tick n i a)%(12*n)=(12*b.val+16*n-12*a.val)%(12*n) := by
    apply mod_steps
    rcases cases3 i k h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [t0,t1,t2] <;> omega
  have e : (tick n k b+24*n-n*chordTick i k)%(12*n)=(12*b.val+11*n)%(12*n) := by
    apply mod_steps
    rcases cases3 i k h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [t0,t1,t2,q01,q12,q20] <;> omega
  have e' : (tick n i a+24*n-n*chordTick i k)%(12*n)=(12*a.val+7*n)%(12*n) := by
    apply mod_steps
    rcases cases3 i k h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [t0,t1,t2,q01,q12,q20] <;> omega
  simp only [edge,Model.meets,tickSgn,d,e,e',tripleSigns]
end A338122

end

section

namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1 OMA.A338122Certificate
open A338122.Sweep Polynomial

noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def perRay {m n : ℕ} (A : Fin m → ℂ) (P : ℂ) (c : Fin n) :=
  Nat.card {f : Fin m → Fin n // ∃ t : ℝ, 0<t ∧ P+(t:ℂ)*(P*rootPoint n c) ∈ cell A f}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def single {n : ℕ} (i k : Fin 3) (a : Fin n) := Nat.card {b : Fin n // edge n i k a b}
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ties {n : ℕ} (c : Fin n) := Nat.card {p : Fin n × Fin n // edge n 0 1 c p.1 ∧ edge n 0 2 c p.2 ∧
  cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix c p.1 p.2}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem crossed {n : ℕ} (hn : 0<n) (i k : Fin 3) (hne : i≠k) (a b : Fin n)
    (off : ¬∃ t : ℝ, rs k=rs i+(t:ℂ)*(rs i*rootPoint n a)) :
    (∃ t, crossAt (rs i) (rs i*rootPoint n a) (rs k) b t) ↔ edge n i k a b := by
  exact edge_iff hn i k hne a b off

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem row_one {n : ℕ} (hn : 2≤n) (c : Fin n) : perRay firstSource (rs 1) c =
    if sideb n 1 2 c then 0 else single 1 2 c + 1 := by
  let d := rs 1*rootPoint n c
  have hd : d≠0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have ht := side_iff (show 0<n by omega) 1 2 (by decide) c
  by_cases h : sideb n 1 2 c = true
  · rw [if_pos h]
    apply cells_on_covered_ray hn firstSource (rs 1) d
    exact fun t _ => ⟨0,source_line_covered c 2 1 (by decide) (ht.mpr h) t⟩
  · rw [if_neg h]
    have off := ht.not.mpr h
    have hh := cells_on_one_fan hn firstSource (rs 1) d hd (Complex.exp_ne_zero _) off
    have e (a : Fin n) := crossed (show 0<n by omega) 1 2 (by decide) c a off
    exact hh.trans (congrArg (·+1) (Nat.card_congr (Equiv.subtypeEquivRight e)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def firstCovered {n : ℕ} (c : Fin n) := sideb n 0 1 c || sideb n 0 2 c

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem row_two {n : ℕ} (hn : 2≤n) (c : Fin n) :
    (perRay twoSources (rs 0) c:ℤ) = if firstCovered c then 0 else
      (single 0 1 c:ℤ)+(single 0 2 c:ℤ)+1-(ties c:ℤ) := by
  classical
  let d := rs 0*rootPoint n c
  have hd : d≠0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have ht1 := side_iff (show 0<n by omega) 0 1 (by decide) c
  have ht2 := side_iff (show 0<n by omega) 0 2 (by decide) c
  by_cases h : firstCovered c = true
  · rw [if_pos h]
    have hcov : ∀ t : ℝ, 0<t → ∃ i, on n (coord (twoSources i) (rs 0+(t:ℂ)*d)) := by
      intro t _
      rcases Bool.or_eq_true_iff.mp h with h|h
      · exact ⟨0,source_line_covered c 1 0 (by decide) (ht1.mpr h) t⟩
      · exact ⟨1,source_line_covered c 2 0 (by decide) (ht2.mpr h) t⟩
    exact_mod_cast cells_on_covered_ray hn twoSources (rs 0) d hcov
  · rw [if_neg h]
    have h1 : ¬sideb n 0 1 c=true := fun h' => h (Bool.or_eq_true_iff.mpr (Or.inl h'))
    have h2 : ¬sideb n 0 2 c=true := fun h' => h (Bool.or_eq_true_iff.mpr (Or.inr h'))
    have o1 := ht1.not.mpr h1
    have o2 := ht2.not.mpr h2
    have off (i : Fin 2) : ¬∃ t : ℝ, twoSources i=rs 0+(t:ℂ)*d := by
      fin_cases i
      · exact o1
      · exact o2
    have ha (i : Fin 2) : twoSources i ≠ 0 := by
      fin_cases i <;> exact Complex.exp_ne_zero _
    have hh := cells_on_two_fans hn twoSources (rs 0) d hd ha off
    have e1 (a : Fin n) := crossed (show 0<n by omega) 0 1 (by decide) c a o1
    have e2 (a : Fin n) := crossed (show 0<n by omega) 0 2 (by decide) c a o2
    have og (i : Fin 2) : ¬∃ t : ℝ, rootPoint 3 (i.val+1)=rs 0+(t:ℂ)*d := by
      fin_cases i
      · exact o1
      · exact o2
    have tr (p : Fin n × Fin n) :
        (∃ t, crossAt (rs 0) d (rs 1) p.1 t ∧ crossAt (rs 0) d (rs 2) p.2 t) ↔
        edge n 0 1 c p.1 ∧ edge n 0 2 c p.2 ∧
          cyclotomic (n/n.gcd 2) ℚ ∣ reducedSix c p.1 p.2 :=
      (last_zero_tie_iff c p.1 p.2 og).trans
        (and_congr (e1 p.1) (and_congr (e2 p.2) Iff.rfl))
    have he1 := Nat.card_congr (Equiv.subtypeEquivRight e1)
    have he2 := Nat.card_congr (Equiv.subtypeEquivRight e2)
    have het := Nat.card_congr (Equiv.subtypeEquivRight tr)
    change perRay twoSources (rs 0) c + _ = _ at hh
    change _ = single 0 1 c at he1
    change _ = single 0 2 c at he2
    change _ = ties c at het
    change perRay twoSources (rs 0) c + Nat.card {p : Fin n × Fin n //
      ∃ t, crossAt (rs 0) d (rs 1) p.1 t ∧ crossAt (rs 0) d (rs 2) p.2 t} =
      Nat.card {a : Fin n // ∃ t, crossAt (rs 0) d (rs 1) a t} +
      Nat.card {a : Fin n // ∃ t, crossAt (rs 0) d (rs 2) a t} + 1 at hh
    rw [het,he1,he2] at hh
    omega
end
end A338122.Fans

end

section
namespace A338122.Fans
open OMA.R_oeis_a338122_R1 A338122.Model
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def tieTotal (n : ℕ) := ∑ c : Fin n, if Model.covered n c then 0 else ties c

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem single_next {n : ℕ} (i k : Fin 3) (h : (k.val+3-i.val)%3=1) (c : Fin n) :
    single i k c = outgoing n c := by
  unfold single
  rw [card_bool]
  simp only [forward_edge i k h]
  exact (sumUp_fin (fun b => (meets n c b).toNat) n).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem single_prev {n : ℕ} (c : Fin n) : single 0 2 c = incoming n c := by
  unfold single
  rw [card_bool]
  have e (b : Fin n) : edge n 0 2 c b = meets n b c :=
    (edge_comm (Nat.zero_lt_of_lt c.isLt) 0 2 (by decide) _ _).trans (forward_edge 2 0 (by decide) _ _)
  simp only [e]
  exact (sumUp_fin (fun b => (meets n b c).toNat) n).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem row_totals {n : ℕ} (hn : 2≤n) : rayCount n firstSource (rs 1) +
    rayCount n twoSources (rs 0) + tieTotal n = rayTotal n + pairTotal n := by
  have one (c : Fin n) := row_one hn c
  have two (c : Fin n) := row_two hn c
  have eqn (c : Fin n) : perRay firstSource (rs 1) c + perRay twoSources (rs 0) c +
       (if Model.covered n c then 0 else ties c) =
      ((if prevCovered n c then 0 else 1) + (if Model.covered n c then 0 else 1)) +
      ((if prevCovered n c then 0 else outgoing n c) +
        (if Model.covered n c then 0 else outgoing n c + incoming n c)) := by
    have h1 := one c
    have h2 := two c
    change perRay firstSource (rs 1) c = if prevCovered n c then 0 else single 1 2 c + 1 at h1
    change (perRay twoSources (rs 0) c:ℤ) = if Model.covered n c then 0 else
      (single 0 1 c:ℤ)+(single 0 2 c:ℤ)+1-(ties c:ℤ) at h2
    rw [single_next 1 2 (by decide)] at h1
    rw [single_next 0 1 (by decide),single_prev] at h2
    cases h : Model.covered n c <;> cases h' : prevCovered n c <;> simp [h,h'] at h1 h2 ⊢ <;> omega
  have et := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => eqn c)
  simp only [Finset.sum_add_distrib] at et
  change (∑ c : Fin n, perRay firstSource (rs 1) c) + (∑ c : Fin n, perRay twoSources (rs 0) c) +
    _ = _
  rw [rayTotal,pairTotal,sumUp_fin,sumUp_fin]
  simp only [Finset.sum_add_distrib]
  exact et

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seed_iff_certificate : H1 ↔ ∀ n : ℕ, 3≤n → n≤122 →
    4*((n:ℤ)+(rayTotal n:ℤ)+(pairTotal n:ℤ)-(tieTotal n:ℤ)-
      2*(if 12∣n then (0:ℤ) else 1)) = numerator n := by
  rw [seed_iff_ray_counts]
  constructor <;> intro h n hl hu <;> have ht := row_totals (n:=n) (by omega) <;>
    obtain ⟨e,f⟩ := apex_values (n:=n) (by omega) <;>
    specialize h n hl hu <;> by_cases hd : 12∣n <;> simp [hd] at e f h ⊢ <;> omega

end A338122.Fans

end

section

namespace OMA.A338122Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def residueData : Array (ℕ × ℕ) := #[
 (2,1),
 (2,1),
 (5,4),
 (7,4),
 (5,2),
 (11,4),
 (7,3),
 (29,16),
 (17,9),
 (37,16),
 (31,27),
 (67,64),
 (37,8),
 (131,107),
 (43,8),
 (151,2),
 (113,40),
 (307,273),
 (73,41),
 (229,203),
 (101,32),
 (337,158),
 (331,57),
 (461,262),
 (241,113),
 (701,124),
 (313,269),
 (541,118),
 (197,128),
 (1451,347),
 (151,75),
 (1303,1028),
 (641,160),
 (991,261),
 (919,757),
 (2731,1202),
 (541,308),
 (2887,744),
 (571,221),
 (3121,3117),
 (601,355),
 (5003,410),
 (547,534),
 (3011,1663),
 (1013,528),
 (4051,129),
 (1151,982),
 (5077,4343),
 (673,557),
 (4999,2293),
 (1051,407),
 (4591,3155),
 (1301,341),
 (2969,2785),
 (1297,27),
 (5171,4171),
 (673,453),
 (6271,3874),
 (3191,2443),
 (4013,3466),
 (1321,727),
 (9151,1525),
 (2,1),
 (7057,4979),
 (2,1),
 (10531,2662),
 (2,1),
 (11257,6829),
 (2,1),
 (5659,4286),
 (2,1),
 (12781,2937),
 (2,1),
 (17959,393),
 (2,1),
 (12301,9601),
 (2,1),
 (10627,10110),
 (2,1),
 (15959,15296),
 (2,1),
 (16363,6008),
 (2,1),
 (31541,4969),
 (2,1),
 (19211,18215),
 (2,1),
 (13921,3921),
 (2,1),
 (15131,7874),
 (2,1),
 (26209,12229),
 (2,1),
 (23623,22671),
 (2,1),
 (30211,593),
 (2,1),
 (31817,18735),
 (2,1),
 (16831,9959),
 (2,1),
 (32119,27431),
 (2,1),
 (24103,15464),
 (2,1),
 (22051,1535),
 (2,1),
 (20117,5838),
 (2,1),
 (35753,12255),
 (2,1),
 (40849,15028),
 (2,1),
 (49043,584),
 (2,1),
 (55201,34904),
 (2,1),
 (38611,22865),
 (2,1),
 (45697,45016),
 (2,1),
 (38237,30338),
 (2,1)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def residueCertificate (m p w : ℕ) : Prop :=
  0 < m ∧ Nat.Prime p ∧ w^m%p = 1 ∧ ∀ k ∈ m.primeFactors, w^(m/k)%p ≠ 1



























































































set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem residue_table : ∀ i : Fin 120,
    let n := i.val+3
    let m := n / n.gcd 2
    let pw := residueData[m]!
    residueCertificate m pw.1 pw.2 := by
  have primitiveData2 : residueCertificate 2 5 4 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData3 : residueCertificate 3 7 4 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData4 : residueCertificate 4 5 2 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData5 : residueCertificate 5 11 4 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData6 : residueCertificate 6 7 3 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData7 : residueCertificate 7 29 16 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData8 : residueCertificate 8 17 9 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData9 : residueCertificate 9 37 16 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData10 : residueCertificate 10 31 27 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData11 : residueCertificate 11 67 64 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData12 : residueCertificate 12 37 8 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData13 : residueCertificate 13 131 107 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData14 : residueCertificate 14 43 8 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData15 : residueCertificate 15 151 2 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData16 : residueCertificate 16 113 40 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData17 : residueCertificate 17 307 273 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData18 : residueCertificate 18 73 41 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData19 : residueCertificate 19 229 203 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData20 : residueCertificate 20 101 32 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData21 : residueCertificate 21 337 158 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData22 : residueCertificate 22 331 57 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData23 : residueCertificate 23 461 262 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData24 : residueCertificate 24 241 113 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData25 : residueCertificate 25 701 124 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData26 : residueCertificate 26 313 269 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData27 : residueCertificate 27 541 118 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData28 : residueCertificate 28 197 128 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData29 : residueCertificate 29 1451 347 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData30 : residueCertificate 30 151 75 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData31 : residueCertificate 31 1303 1028 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData32 : residueCertificate 32 641 160 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData33 : residueCertificate 33 991 261 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData34 : residueCertificate 34 919 757 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData35 : residueCertificate 35 2731 1202 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData36 : residueCertificate 36 541 308 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData37 : residueCertificate 37 2887 744 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData38 : residueCertificate 38 571 221 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData39 : residueCertificate 39 3121 3117 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData40 : residueCertificate 40 601 355 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData41 : residueCertificate 41 5003 410 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData42 : residueCertificate 42 547 534 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData43 : residueCertificate 43 3011 1663 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData44 : residueCertificate 44 1013 528 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData45 : residueCertificate 45 4051 129 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData46 : residueCertificate 46 1151 982 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData47 : residueCertificate 47 5077 4343 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData48 : residueCertificate 48 673 557 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData49 : residueCertificate 49 4999 2293 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData50 : residueCertificate 50 1051 407 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData51 : residueCertificate 51 4591 3155 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData52 : residueCertificate 52 1301 341 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData53 : residueCertificate 53 2969 2785 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData54 : residueCertificate 54 1297 27 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData55 : residueCertificate 55 5171 4171 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData56 : residueCertificate 56 673 453 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData57 : residueCertificate 57 6271 3874 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData58 : residueCertificate 58 3191 2443 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData59 : residueCertificate 59 4013 3466 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData60 : residueCertificate 60 1321 727 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData61 : residueCertificate 61 9151 1525 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData63 : residueCertificate 63 7057 4979 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData65 : residueCertificate 65 10531 2662 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData67 : residueCertificate 67 11257 6829 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData69 : residueCertificate 69 5659 4286 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData71 : residueCertificate 71 12781 2937 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData73 : residueCertificate 73 17959 393 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData75 : residueCertificate 75 12301 9601 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData77 : residueCertificate 77 10627 10110 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData79 : residueCertificate 79 15959 15296 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData81 : residueCertificate 81 16363 6008 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData83 : residueCertificate 83 31541 4969 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData85 : residueCertificate 85 19211 18215 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData87 : residueCertificate 87 13921 3921 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData89 : residueCertificate 89 15131 7874 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData91 : residueCertificate 91 26209 12229 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData93 : residueCertificate 93 23623 22671 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData95 : residueCertificate 95 30211 593 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData97 : residueCertificate 97 31817 18735 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData99 : residueCertificate 99 16831 9959 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData101 : residueCertificate 101 32119 27431 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData103 : residueCertificate 103 24103 15464 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData105 : residueCertificate 105 22051 1535 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData107 : residueCertificate 107 20117 5838 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData109 : residueCertificate 109 35753 12255 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData111 : residueCertificate 111 40849 15028 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData113 : residueCertificate 113 49043 584 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData115 : residueCertificate 115 55201 34904 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData117 : residueCertificate 117 38611 22865 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData119 : residueCertificate 119 45697 45016 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  have primitiveData121 : residueCertificate 121 38237 30338 := by
    refine ⟨by decide, by norm_num1, by decide +kernel, ?_⟩
    decide +kernel
  intro i
  fin_cases i
  · exact primitiveData3
  · exact primitiveData2
  · exact primitiveData5
  · exact primitiveData3
  · exact primitiveData7
  · exact primitiveData4
  · exact primitiveData9
  · exact primitiveData5
  · exact primitiveData11
  · exact primitiveData6
  · exact primitiveData13
  · exact primitiveData7
  · exact primitiveData15
  · exact primitiveData8
  · exact primitiveData17
  · exact primitiveData9
  · exact primitiveData19
  · exact primitiveData10
  · exact primitiveData21
  · exact primitiveData11
  · exact primitiveData23
  · exact primitiveData12
  · exact primitiveData25
  · exact primitiveData13
  · exact primitiveData27
  · exact primitiveData14
  · exact primitiveData29
  · exact primitiveData15
  · exact primitiveData31
  · exact primitiveData16
  · exact primitiveData33
  · exact primitiveData17
  · exact primitiveData35
  · exact primitiveData18
  · exact primitiveData37
  · exact primitiveData19
  · exact primitiveData39
  · exact primitiveData20
  · exact primitiveData41
  · exact primitiveData21
  · exact primitiveData43
  · exact primitiveData22
  · exact primitiveData45
  · exact primitiveData23
  · exact primitiveData47
  · exact primitiveData24
  · exact primitiveData49
  · exact primitiveData25
  · exact primitiveData51
  · exact primitiveData26
  · exact primitiveData53
  · exact primitiveData27
  · exact primitiveData55
  · exact primitiveData28
  · exact primitiveData57
  · exact primitiveData29
  · exact primitiveData59
  · exact primitiveData30
  · exact primitiveData61
  · exact primitiveData31
  · exact primitiveData63
  · exact primitiveData32
  · exact primitiveData65
  · exact primitiveData33
  · exact primitiveData67
  · exact primitiveData34
  · exact primitiveData69
  · exact primitiveData35
  · exact primitiveData71
  · exact primitiveData36
  · exact primitiveData73
  · exact primitiveData37
  · exact primitiveData75
  · exact primitiveData38
  · exact primitiveData77
  · exact primitiveData39
  · exact primitiveData79
  · exact primitiveData40
  · exact primitiveData81
  · exact primitiveData41
  · exact primitiveData83
  · exact primitiveData42
  · exact primitiveData85
  · exact primitiveData43
  · exact primitiveData87
  · exact primitiveData44
  · exact primitiveData89
  · exact primitiveData45
  · exact primitiveData91
  · exact primitiveData46
  · exact primitiveData93
  · exact primitiveData47
  · exact primitiveData95
  · exact primitiveData48
  · exact primitiveData97
  · exact primitiveData49
  · exact primitiveData99
  · exact primitiveData50
  · exact primitiveData101
  · exact primitiveData51
  · exact primitiveData103
  · exact primitiveData52
  · exact primitiveData105
  · exact primitiveData53
  · exact primitiveData107
  · exact primitiveData54
  · exact primitiveData109
  · exact primitiveData55
  · exact primitiveData111
  · exact primitiveData56
  · exact primitiveData113
  · exact primitiveData57
  · exact primitiveData115
  · exact primitiveData58
  · exact primitiveData117
  · exact primitiveData59
  · exact primitiveData119
  · exact primitiveData60
  · exact primitiveData121
  · exact primitiveData61

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem certified_primitive {m p w : ℕ} (cert : residueCertificate m p w) :
    IsPrimitiveRoot (w : ZMod p) m := by
  obtain ⟨hm,hp,hw,rest⟩ := cert
  have modEq (j : ℕ) : (w : ZMod p)^j=1 ↔ w^j%p=1 := by
    calc
      _ ↔ ((w^j : ℕ) : ZMod p)=((1:ℕ):ZMod p) := by simp only [Nat.cast_one,Nat.cast_pow]
      _ ↔ _ := by
        rw [ZMod.natCast_eq_natCast_iff]
        change w^j%p=1%p ↔ _
        rw [Nat.mod_eq_of_lt hp.one_lt]
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime hm ((modEq _).2 hw)
  intro q hq hd
  exact fun he => rest q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm.ne'⟩) ((modEq _).1 he)

end OMA.A338122Certificate

end

section
namespace OMA.A338122Count
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def params : Array (ℕ × ℕ) := #[
 (2,1),
 (2,1),
 (5,4),
 (7,4),
 (5,2),
 (11,4),
 (7,3),
 (29,16),
 (17,9),
 (37,16),
 (31,27),
 (67,64),
 (37,8),
 (131,107),
 (43,8),
 (151,2),
 (113,40),
 (307,273),
 (73,41),
 (229,203),
 (101,32),
 (337,158),
 (331,57),
 (461,262),
 (241,113),
 (701,124),
 (313,269),
 (541,118),
 (197,128),
 (1451,347),
 (151,75),
 (1303,1028),
 (641,160),
 (991,261),
 (919,757),
 (2731,1202),
 (541,308),
 (2887,744),
 (571,221),
 (3121,3117),
 (601,355),
 (5003,410),
 (547,534),
 (3011,1663),
 (1013,528),
 (4051,129),
 (1151,982),
 (5077,4343),
 (673,557),
 (4999,2293),
 (1051,407),
 (4591,3155),
 (1301,341),
 (2969,2785),
 (1297,27),
 (5171,4171),
 (673,453),
 (6271,3874),
 (3191,2443),
 (4013,3466),
 (1321,727),
 (9151,1525),
 (2,1),
 (7057,4979),
 (2,1),
 (10531,2662),
 (2,1),
 (11257,6829),
 (2,1),
 (5659,4286),
 (2,1),
 (12781,2937),
 (2,1),
 (17959,393),
 (2,1),
 (12301,9601),
 (2,1),
 (10627,10110),
 (2,1),
 (15959,15296),
 (2,1),
 (16363,6008),
 (2,1),
 (31541,4969),
 (2,1),
 (19211,18215),
 (2,1),
 (13921,3921),
 (2,1),
 (15131,7874),
 (2,1),
 (26209,12229),
 (2,1),
 (23623,22671),
 (2,1),
 (30211,593),
 (2,1),
 (31817,18735),
 (2,1),
 (16831,9959),
 (2,1),
 (32119,27431),
 (2,1),
 (24103,15464),
 (2,1),
 (22051,1535),
 (2,1),
 (20117,5838),
 (2,1),
 (35753,12255),
 (2,1),
 (40849,15028),
 (2,1),
 (49043,584),
 (2,1),
 (55201,34904),
 (2,1),
 (38611,22865),
 (2,1),
 (45697,45016),
 (2,1),
 (38237,30338),
 (2,1)
]
end OMA.A338122Count
namespace OMA.A338122Count
open OMA.A338122Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Oriented local indices for two fans in counterclockwise cyclic order. -/
def meets (n a b : Nat) : Bool :=
  let d := (12*b+16*n-12*a)%(12*n)
  let e := (12*b+11*n)%(12*n)
  let h := (12*a+7*n)%(12*n)
  (0<d && d<6*n && 0<e && e<6*n && 0<h && h<6*n) ||
  (6*n<d && 6*n<e && 6*n<h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def covered (n c : Nat) : Bool :=
  12*c%(6*n)==5*n%(6*n) || 12*c%(6*n)==7*n%(6*n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k + sumUp f k

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Small cyclic shifts used only to certify actual equalities. -/
def shifts (m : Nat) : List Nat :=
  if m==2 then [1]
  else if m==3 then [1]
  else if m==4 then [2]
  else if m==5 then [1]
  else if m==6 then [3,2]
  else if m==7 then [1]
  else if m==8 then [4]
  else if m==9 then [3]
  else if m==10 then [5,2]
  else if m==11 then [1]
  else if m==12 then [6,4]
  else if m==13 then [1]
  else if m==14 then [7,2]
  else if m==15 then [5,3]
  else if m==16 then [8]
  else if m==17 then [1]
  else if m==18 then [9,6]
  else if m==19 then [1]
  else if m==20 then [10,4]
  else if m==21 then [7,3]
  else if m==22 then [11,2]
  else if m==23 then [1]
  else if m==24 then [12,8]
  else if m==25 then [5]
  else if m==26 then [13,2]
  else if m==27 then [9]
  else if m==28 then [14,4]
  else if m==29 then [1]
  else if m==30 then [15,10,6]
  else if m==31 then [1]
  else if m==32 then [16]
  else if m==33 then [11,3]
  else if m==34 then [17,2]
  else if m==35 then [7,5]
  else if m==36 then [18,12]
  else if m==37 then [1]
  else if m==38 then [19,2]
  else if m==39 then [13,3]
  else if m==40 then [20,8]
  else if m==41 then [1]
  else if m==42 then [21,14,6]
  else if m==43 then [1]
  else if m==44 then [22,4]
  else if m==45 then [15,9]
  else if m==46 then [23,2]
  else if m==47 then [1]
  else if m==48 then [24,16]
  else if m==49 then [7]
  else if m==50 then [25,10]
  else if m==51 then [17,3]
  else if m==52 then [26,4]
  else if m==53 then [1]
  else if m==54 then [27,18]
  else if m==55 then [11,5]
  else if m==56 then [28,8]
  else if m==57 then [19,3]
  else if m==58 then [29,2]
  else if m==59 then [1]
  else if m==60 then [30,20,12]
  else if m==61 then [1]
  else if m==63 then [21,9]
  else if m==65 then [13,5]
  else if m==67 then [1]
  else if m==69 then [23,3]
  else if m==71 then [1]
  else if m==73 then [1]
  else if m==75 then [25,15]
  else if m==77 then [11,7]
  else if m==79 then [1]
  else if m==81 then [27]
  else if m==83 then [1]
  else if m==85 then [17,5]
  else if m==87 then [29,3]
  else if m==89 then [1]
  else if m==91 then [13,7]
  else if m==93 then [31,3]
  else if m==95 then [19,5]
  else if m==97 then [1]
  else if m==99 then [33,9]
  else if m==101 then [1]
  else if m==103 then [1]
  else if m==105 then [35,21,15]
  else if m==107 then [1]
  else if m==109 then [1]
  else if m==111 then [37,3]
  else if m==113 then [1]
  else if m==115 then [23,5]
  else if m==117 then [39,9]
  else if m==119 then [17,7]
  else if m==121 then [11]
  else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i<k, f i=g i) :
    sumUp f k=sumUp g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUp]
    rw [h k (by omega),ih fun i hi => h i (by omega)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def args (m p w b c : Nat) : Nat × Nat :=
  let x := w^(b%m)%p
  let y := w^(c%m)%p
  ((1+2*p-x-y)%p,(x*y+2*p-x-y)%p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sliceHit (m p w b c : Nat) : Bool :=
  let dh:=args m p w b c
  dh.2^m%p == dh.1^m%p
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def residueHit (m p w a b c : Nat) : Bool :=
  let dh:=args m p w b c
  dh.1*(w^(a%m)%p)%p == dh.2

end OMA.A338122Count

end

section
namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_toFin (f : ℕ → ℕ) (k : ℕ) :
    sumUp f k = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih => simp only [sumUp,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ih,
      add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
noncomputable def tieFiber (n m c b : ℕ) : ℕ :=
  Nat.card {a : Fin n // meets n b c = true ∧ meets n c a.val = true ∧
    cyclotomic m ℚ ∣ reducedSix a.val b c}

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The nonzero residue denominator selects just one reduced exponent. -/
theorem residueHit_unique {m p w a b c s : ℕ} (hm : 0 < m) (hpp : Nat.Prime p)
    (hp : IsPrimitiveRoot (w : ZMod p) m) (hs : s < m)
    (hd : (args m p w b c).1 ≠ 0) (hsHit : residueHit m p w s b c = true)
    (haHit : residueHit m p w a b c = true) : a%m = s := by
  letI : Fact p.Prime := ⟨hpp⟩
  let d := (args m p w b c).1
  let h := (args m p w b c).2
  have hdlt : d < p := Nat.mod_lt _ hpp.pos
  have hdz : (d:ZMod p) ≠ 0 := by
    intro h0
    apply hd
    have hv := congrArg ZMod.val h0
    simpa only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hdlt] using hv
  have castHit (j : ℕ) (hj : residueHit m p w j b c = true) :
      (d:ZMod p)*(w:ZMod p)^(j%m) = (h:ZMod p) := by
    have he : d*(w^(j%m)%p)%p=h := beq_iff_eq.mp hj
    have e := congrArg (fun k : ℕ => (k:ZMod p)) he
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using e
  have eq := mul_left_cancel₀ hdz ((castHit a haHit).trans (castHit s hsHit).symm)
  rw [Nat.mod_eq_of_lt hs] at eq
  exact hp.pow_inj (Nat.mod_lt _ hm) hs eq
end OMA.A338122Count

end

section
namespace A338122.Numeric
open A338122.Model

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def numerator (n : ℕ) : ℤ :=
  let r := n%120
  let lin : ℤ := match r%12 with
    | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
  let offset : ℤ := match r%12 with
    | 0 => if r=0 then 0 else if r=60 then -24 else if r%24=0 then 192 else 168
    | 1 => -10 | 3 => -2 | 4 | 8 => if r%24=4 ∨ r%24=20 then 24 else 48
    | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0
  3*(n:ℤ)^2 + lin*n+offset
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def columns : Array (ℕ × ℕ) := #[
  (3,0),
  (12,4),
  (21,3),
  (18,4),
  (39,0),
  (48,10),
  (48,0),
  (75,13),
  (90,3),
  (52,10),
  (126,3),
  (147,19),
  (147,3),
  (192,34),
  (219,6),
  (216,28),
  (273,3),
  (300,52),
  (300,3),
  (363,31),
  (396,6),
  (310,52),
  (468,6),
  (507,37),
  (507,6),
  (588,76),
  (633,9),
  (630,52),
  (723,6),
  (768,82),
  (768,6),
  (867,49),
  (918,9),
  (784,106),
  (1026,9),
  (1083,55),
  (1083,9),
  (1200,106),
  (1263,12),
  (1260,76),
  (1389,9),
  (1452,124),
  (1452,9),
  (1587,67),
  (1656,12),
  (1474,148),
  (1800,12),
  (1875,73),
  (1875,12),
  (2028,148),
  (2109,15),
  (2106,100),
  (2271,12),
  (2352,154),
  (2352,12),
  (2523,85),
  (2610,15),
  (2380,250),
  (2790,15),
  (2883,91),
  (2883,15),
  (3072,178),
  (3171,18),
  (3168,124),
  (3369,15),
  (3468,196),
  (3468,15),
  (3675,103),
  (3780,18),
  (3502,244),
  (3996,18),
  (4107,109),
  (4107,18),
  (4332,220),
  (4449,21),
  (4446,148),
  (4683,18),
  (4800,226),
  (4800,18),
  (5043,121),
  (5166,21),
  (4840,298),
  (5418,21),
  (5547,127),
  (5547,21),
  (5808,250),
  (5943,24),
  (5940,172),
  (6213,21),
  (6348,268),
  (6348,21),
  (6627,139),
  (6768,24),
  (6394,340),
  (7056,24),
  (7203,145),
  (7203,24),
  (7500,292),
  (7653,27),
  (7650,196),
  (7959,24),
  (8112,298),
  (8112,24),
  (8427,157),
  (8586,27),
  (8164,394),
  (8910,27),
  (9075,163),
  (9075,27),
  (9408,322),
  (9579,30),
  (9576,220),
  (9921,27),
  (10092,340),
  (10092,27),
  (10443,175),
  (10620,30),
  (10150,484),
  (10980,30),
  (11163,181)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def columnCheck (n a b : ℕ) : Prop :=
  4*((n:ℤ)+(rayTotal n:ℤ)+(a:ℤ)-(b:ℤ)-2*(if 12∣n then (0:ℤ) else 1)) = numerator n ∧
    b < 1048576
private instance (n a b : ℕ) : Decidable (columnCheck n a b) := by unfold columnCheck; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem column_combination : ∀ i : Fin 120, let n := i.val+3
    let pt := columns[i.val]!
    4*((n:ℤ)+(rayTotal n:ℤ)+(pt.1:ℤ)-(pt.2:ℤ)-2*(if 12∣n then (0:ℤ) else 1)) = numerator n ∧
    pt.2 < 1048576 := by
  have checkColumn3 : columnCheck 3 3 0 := by decide +kernel
  have checkColumn4 : columnCheck 4 12 4 := by decide +kernel
  have checkColumn5 : columnCheck 5 21 3 := by decide +kernel
  have checkColumn6 : columnCheck 6 18 4 := by decide +kernel
  have checkColumn7 : columnCheck 7 39 0 := by decide +kernel
  have checkColumn8 : columnCheck 8 48 10 := by decide +kernel
  have checkColumn9 : columnCheck 9 48 0 := by decide +kernel
  have checkColumn10 : columnCheck 10 75 13 := by decide +kernel
  have checkColumn11 : columnCheck 11 90 3 := by decide +kernel
  have checkColumn12 : columnCheck 12 52 10 := by decide +kernel
  have checkColumn13 : columnCheck 13 126 3 := by decide +kernel
  have checkColumn14 : columnCheck 14 147 19 := by decide +kernel
  have checkColumn15 : columnCheck 15 147 3 := by decide +kernel
  have checkColumn16 : columnCheck 16 192 34 := by decide +kernel
  have checkColumn17 : columnCheck 17 219 6 := by decide +kernel
  have checkColumn18 : columnCheck 18 216 28 := by decide +kernel
  have checkColumn19 : columnCheck 19 273 3 := by decide +kernel
  have checkColumn20 : columnCheck 20 300 52 := by decide +kernel
  have checkColumn21 : columnCheck 21 300 3 := by decide +kernel
  have checkColumn22 : columnCheck 22 363 31 := by decide +kernel
  have checkColumn23 : columnCheck 23 396 6 := by decide +kernel
  have checkColumn24 : columnCheck 24 310 52 := by decide +kernel
  have checkColumn25 : columnCheck 25 468 6 := by decide +kernel
  have checkColumn26 : columnCheck 26 507 37 := by decide +kernel
  have checkColumn27 : columnCheck 27 507 6 := by decide +kernel
  have checkColumn28 : columnCheck 28 588 76 := by decide +kernel
  have checkColumn29 : columnCheck 29 633 9 := by decide +kernel
  have checkColumn30 : columnCheck 30 630 52 := by decide +kernel
  have checkColumn31 : columnCheck 31 723 6 := by decide +kernel
  have checkColumn32 : columnCheck 32 768 82 := by decide +kernel
  have checkColumn33 : columnCheck 33 768 6 := by decide +kernel
  have checkColumn34 : columnCheck 34 867 49 := by decide +kernel
  have checkColumn35 : columnCheck 35 918 9 := by decide +kernel
  have checkColumn36 : columnCheck 36 784 106 := by decide +kernel
  have checkColumn37 : columnCheck 37 1026 9 := by decide +kernel
  have checkColumn38 : columnCheck 38 1083 55 := by decide +kernel
  have checkColumn39 : columnCheck 39 1083 9 := by decide +kernel
  have checkColumn40 : columnCheck 40 1200 106 := by decide +kernel
  have checkColumn41 : columnCheck 41 1263 12 := by decide +kernel
  have checkColumn42 : columnCheck 42 1260 76 := by decide +kernel
  have checkColumn43 : columnCheck 43 1389 9 := by decide +kernel
  have checkColumn44 : columnCheck 44 1452 124 := by decide +kernel
  have checkColumn45 : columnCheck 45 1452 9 := by decide +kernel
  have checkColumn46 : columnCheck 46 1587 67 := by decide +kernel
  have checkColumn47 : columnCheck 47 1656 12 := by decide +kernel
  have checkColumn48 : columnCheck 48 1474 148 := by decide +kernel
  have checkColumn49 : columnCheck 49 1800 12 := by decide +kernel
  have checkColumn50 : columnCheck 50 1875 73 := by decide +kernel
  have checkColumn51 : columnCheck 51 1875 12 := by decide +kernel
  have checkColumn52 : columnCheck 52 2028 148 := by decide +kernel
  have checkColumn53 : columnCheck 53 2109 15 := by decide +kernel
  have checkColumn54 : columnCheck 54 2106 100 := by decide +kernel
  have checkColumn55 : columnCheck 55 2271 12 := by decide +kernel
  have checkColumn56 : columnCheck 56 2352 154 := by decide +kernel
  have checkColumn57 : columnCheck 57 2352 12 := by decide +kernel
  have checkColumn58 : columnCheck 58 2523 85 := by decide +kernel
  have checkColumn59 : columnCheck 59 2610 15 := by decide +kernel
  have checkColumn60 : columnCheck 60 2380 250 := by decide +kernel
  have checkColumn61 : columnCheck 61 2790 15 := by decide +kernel
  have checkColumn62 : columnCheck 62 2883 91 := by decide +kernel
  have checkColumn63 : columnCheck 63 2883 15 := by decide +kernel
  have checkColumn64 : columnCheck 64 3072 178 := by decide +kernel
  have checkColumn65 : columnCheck 65 3171 18 := by decide +kernel
  have checkColumn66 : columnCheck 66 3168 124 := by decide +kernel
  have checkColumn67 : columnCheck 67 3369 15 := by decide +kernel
  have checkColumn68 : columnCheck 68 3468 196 := by decide +kernel
  have checkColumn69 : columnCheck 69 3468 15 := by decide +kernel
  have checkColumn70 : columnCheck 70 3675 103 := by decide +kernel
  have checkColumn71 : columnCheck 71 3780 18 := by decide +kernel
  have checkColumn72 : columnCheck 72 3502 244 := by decide +kernel
  have checkColumn73 : columnCheck 73 3996 18 := by decide +kernel
  have checkColumn74 : columnCheck 74 4107 109 := by decide +kernel
  have checkColumn75 : columnCheck 75 4107 18 := by decide +kernel
  have checkColumn76 : columnCheck 76 4332 220 := by decide +kernel
  have checkColumn77 : columnCheck 77 4449 21 := by decide +kernel
  have checkColumn78 : columnCheck 78 4446 148 := by decide +kernel
  have checkColumn79 : columnCheck 79 4683 18 := by decide +kernel
  have checkColumn80 : columnCheck 80 4800 226 := by decide +kernel
  have checkColumn81 : columnCheck 81 4800 18 := by decide +kernel
  have checkColumn82 : columnCheck 82 5043 121 := by decide +kernel
  have checkColumn83 : columnCheck 83 5166 21 := by decide +kernel
  have checkColumn84 : columnCheck 84 4840 298 := by decide +kernel
  have checkColumn85 : columnCheck 85 5418 21 := by decide +kernel
  have checkColumn86 : columnCheck 86 5547 127 := by decide +kernel
  have checkColumn87 : columnCheck 87 5547 21 := by decide +kernel
  have checkColumn88 : columnCheck 88 5808 250 := by decide +kernel
  have checkColumn89 : columnCheck 89 5943 24 := by decide +kernel
  have checkColumn90 : columnCheck 90 5940 172 := by decide +kernel
  have checkColumn91 : columnCheck 91 6213 21 := by decide +kernel
  have checkColumn92 : columnCheck 92 6348 268 := by decide +kernel
  have checkColumn93 : columnCheck 93 6348 21 := by decide +kernel
  have checkColumn94 : columnCheck 94 6627 139 := by decide +kernel
  have checkColumn95 : columnCheck 95 6768 24 := by decide +kernel
  have checkColumn96 : columnCheck 96 6394 340 := by decide +kernel
  have checkColumn97 : columnCheck 97 7056 24 := by decide +kernel
  have checkColumn98 : columnCheck 98 7203 145 := by decide +kernel
  have checkColumn99 : columnCheck 99 7203 24 := by decide +kernel
  have checkColumn100 : columnCheck 100 7500 292 := by decide +kernel
  have checkColumn101 : columnCheck 101 7653 27 := by decide +kernel
  have checkColumn102 : columnCheck 102 7650 196 := by decide +kernel
  have checkColumn103 : columnCheck 103 7959 24 := by decide +kernel
  have checkColumn104 : columnCheck 104 8112 298 := by decide +kernel
  have checkColumn105 : columnCheck 105 8112 24 := by decide +kernel
  have checkColumn106 : columnCheck 106 8427 157 := by decide +kernel
  have checkColumn107 : columnCheck 107 8586 27 := by decide +kernel
  have checkColumn108 : columnCheck 108 8164 394 := by decide +kernel
  have checkColumn109 : columnCheck 109 8910 27 := by decide +kernel
  have checkColumn110 : columnCheck 110 9075 163 := by decide +kernel
  have checkColumn111 : columnCheck 111 9075 27 := by decide +kernel
  have checkColumn112 : columnCheck 112 9408 322 := by decide +kernel
  have checkColumn113 : columnCheck 113 9579 30 := by decide +kernel
  have checkColumn114 : columnCheck 114 9576 220 := by decide +kernel
  have checkColumn115 : columnCheck 115 9921 27 := by decide +kernel
  have checkColumn116 : columnCheck 116 10092 340 := by decide +kernel
  have checkColumn117 : columnCheck 117 10092 27 := by decide +kernel
  have checkColumn118 : columnCheck 118 10443 175 := by decide +kernel
  have checkColumn119 : columnCheck 119 10620 30 := by decide +kernel
  have checkColumn120 : columnCheck 120 10150 484 := by decide +kernel
  have checkColumn121 : columnCheck 121 10980 30 := by decide +kernel
  have checkColumn122 : columnCheck 122 11163 181 := by decide +kernel
  refine Fin.cases checkColumn3 ?_
  refine Fin.cases checkColumn4 ?_
  refine Fin.cases checkColumn5 ?_
  refine Fin.cases checkColumn6 ?_
  refine Fin.cases checkColumn7 ?_
  refine Fin.cases checkColumn8 ?_
  refine Fin.cases checkColumn9 ?_
  refine Fin.cases checkColumn10 ?_
  refine Fin.cases checkColumn11 ?_
  refine Fin.cases checkColumn12 ?_
  refine Fin.cases checkColumn13 ?_
  refine Fin.cases checkColumn14 ?_
  refine Fin.cases checkColumn15 ?_
  refine Fin.cases checkColumn16 ?_
  refine Fin.cases checkColumn17 ?_
  refine Fin.cases checkColumn18 ?_
  refine Fin.cases checkColumn19 ?_
  refine Fin.cases checkColumn20 ?_
  refine Fin.cases checkColumn21 ?_
  refine Fin.cases checkColumn22 ?_
  refine Fin.cases checkColumn23 ?_
  refine Fin.cases checkColumn24 ?_
  refine Fin.cases checkColumn25 ?_
  refine Fin.cases checkColumn26 ?_
  refine Fin.cases checkColumn27 ?_
  refine Fin.cases checkColumn28 ?_
  refine Fin.cases checkColumn29 ?_
  refine Fin.cases checkColumn30 ?_
  refine Fin.cases checkColumn31 ?_
  refine Fin.cases checkColumn32 ?_
  refine Fin.cases checkColumn33 ?_
  refine Fin.cases checkColumn34 ?_
  refine Fin.cases checkColumn35 ?_
  refine Fin.cases checkColumn36 ?_
  refine Fin.cases checkColumn37 ?_
  refine Fin.cases checkColumn38 ?_
  refine Fin.cases checkColumn39 ?_
  refine Fin.cases checkColumn40 ?_
  refine Fin.cases checkColumn41 ?_
  refine Fin.cases checkColumn42 ?_
  refine Fin.cases checkColumn43 ?_
  refine Fin.cases checkColumn44 ?_
  refine Fin.cases checkColumn45 ?_
  refine Fin.cases checkColumn46 ?_
  refine Fin.cases checkColumn47 ?_
  refine Fin.cases checkColumn48 ?_
  refine Fin.cases checkColumn49 ?_
  refine Fin.cases checkColumn50 ?_
  refine Fin.cases checkColumn51 ?_
  refine Fin.cases checkColumn52 ?_
  refine Fin.cases checkColumn53 ?_
  refine Fin.cases checkColumn54 ?_
  refine Fin.cases checkColumn55 ?_
  refine Fin.cases checkColumn56 ?_
  refine Fin.cases checkColumn57 ?_
  refine Fin.cases checkColumn58 ?_
  refine Fin.cases checkColumn59 ?_
  refine Fin.cases checkColumn60 ?_
  refine Fin.cases checkColumn61 ?_
  refine Fin.cases checkColumn62 ?_
  refine Fin.cases checkColumn63 ?_
  refine Fin.cases checkColumn64 ?_
  refine Fin.cases checkColumn65 ?_
  refine Fin.cases checkColumn66 ?_
  refine Fin.cases checkColumn67 ?_
  refine Fin.cases checkColumn68 ?_
  refine Fin.cases checkColumn69 ?_
  refine Fin.cases checkColumn70 ?_
  refine Fin.cases checkColumn71 ?_
  refine Fin.cases checkColumn72 ?_
  refine Fin.cases checkColumn73 ?_
  refine Fin.cases checkColumn74 ?_
  refine Fin.cases checkColumn75 ?_
  refine Fin.cases checkColumn76 ?_
  refine Fin.cases checkColumn77 ?_
  refine Fin.cases checkColumn78 ?_
  refine Fin.cases checkColumn79 ?_
  refine Fin.cases checkColumn80 ?_
  refine Fin.cases checkColumn81 ?_
  refine Fin.cases checkColumn82 ?_
  refine Fin.cases checkColumn83 ?_
  refine Fin.cases checkColumn84 ?_
  refine Fin.cases checkColumn85 ?_
  refine Fin.cases checkColumn86 ?_
  refine Fin.cases checkColumn87 ?_
  refine Fin.cases checkColumn88 ?_
  refine Fin.cases checkColumn89 ?_
  refine Fin.cases checkColumn90 ?_
  refine Fin.cases checkColumn91 ?_
  refine Fin.cases checkColumn92 ?_
  refine Fin.cases checkColumn93 ?_
  refine Fin.cases checkColumn94 ?_
  refine Fin.cases checkColumn95 ?_
  refine Fin.cases checkColumn96 ?_
  refine Fin.cases checkColumn97 ?_
  refine Fin.cases checkColumn98 ?_
  refine Fin.cases checkColumn99 ?_
  refine Fin.cases checkColumn100 ?_
  refine Fin.cases checkColumn101 ?_
  refine Fin.cases checkColumn102 ?_
  refine Fin.cases checkColumn103 ?_
  refine Fin.cases checkColumn104 ?_
  refine Fin.cases checkColumn105 ?_
  refine Fin.cases checkColumn106 ?_
  refine Fin.cases checkColumn107 ?_
  refine Fin.cases checkColumn108 ?_
  refine Fin.cases checkColumn109 ?_
  refine Fin.cases checkColumn110 ?_
  refine Fin.cases checkColumn111 ?_
  refine Fin.cases checkColumn112 ?_
  refine Fin.cases checkColumn113 ?_
  refine Fin.cases checkColumn114 ?_
  refine Fin.cases checkColumn115 ?_
  refine Fin.cases checkColumn116 ?_
  refine Fin.cases checkColumn117 ?_
  refine Fin.cases checkColumn118 ?_
  refine Fin.cases checkColumn119 ?_
  refine Fin.cases checkColumn120 ?_
  refine Fin.cases checkColumn121 ?_
  refine Fin.cases checkColumn122 ?_
  intro i
  exact Fin.elim0 i
end A338122.Numeric

end

section
namespace FiniteFanPairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- In ticks of 1/(12n) revolution, the old-ray angle is 12*j plus an offset.
For lo < 12*j+off < hi, j lies in the half-open interval [low,high). -/
def low (n off lo : Nat) := min n ((lo+1-off+11)/12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def high (n off hi : Nat) := min n ((hi-off+11)/12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Count j in range n satisfying two strict angular inequalities
on their specified full-turn translates. -/
def box (n u v d e : Nat) : Nat :=
  min (high n u (d+6*n)) (high n v (e+6*n)) -
  max (low n u d) (low n v e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The three translates at 0,12n,24n account for the entire index range. -/
def intersectBands (n u v s t : Nat) : Nat :=
  let d:=s*(6*n)
  let e:=t*(6*n)
  box n u v d e + box n u v d (e+12*n) + box n u v d (e+24*n) +
  box n u v (d+12*n) e + box n u v (d+12*n) (e+12*n) + box n u v (d+12*n) (e+24*n) +
  box n u v (d+24*n) e + box n u v (d+24*n) (e+12*n) + box n u v (d+24*n) (e+24*n)

-- Count crossings on the c-th ray of the next source, with the preceding fan.
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def incoming (n c : Nat) : Nat :=
  let side := (12*c+11*n)%(12*n)
  if 0<side && side<6*n then intersectBands n (20*n-12*c) (7*n) 1 0
  else if 6*n<side then intersectBands n (20*n-12*c) (7*n) 0 1 else 0

-- Count crossings on the c-th ray, with the third (cyclically next) fan.
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def outgoing (n c : Nat) : Nat :=
  let side := (12*c+7*n)%(12*n)
  if 0<side && side<6*n then intersectBands n (16*n-12*c) (11*n) 0 0
  else if 6*n<side then intersectBands n (16*n-12*c) (11*n) 1 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k+sumUp f k

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def pairCount (n : Nat) : Nat := sumUp (fun c =>
  let sc := 12*c%(6*n)
  let prev := sc==7*n%(6*n)
  let next := sc==5*n%(6*n)
  (if next then 0 else outgoing n c) +
  (if prev || next then 0 else incoming n c+outgoing n c)) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem memAngularInterval {n off lo hi j : Nat} (hj : j<n) :
    low n off lo ≤ j ∧ j<high n off hi ↔ lo<12*j+off ∧ 12*j+off<hi := by
  unfold low high
  omega

end FiniteFanPairs
namespace FiniteFanPairs
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def intervalFlag (l u x : Nat) : Nat := if l<x ∧ x<u then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem turnCases {n x : Nat} (hn : 0<n) (hx : x<36*n) :
    x<12*n ∧ x%(12*n)=x ∨
    12*n≤x ∧ x<24*n ∧ x%(12*n)=x-12*n ∨
    24*n≤x ∧ x%(12*n)=x-24*n := by
  by_cases h : x<12*n
  · exact Or.inl ⟨h,Nat.mod_eq_of_lt h⟩
  have h1 : 12*n≤x := by omega
  rw [Nat.mod_eq_sub_mod h1]
  by_cases h2 : x<24*n
  · exact Or.inr (Or.inl ⟨h1,h2,Nat.mod_eq_of_lt (by omega)⟩)
  right; right
  have h3 : 12*n≤x-12*n := by omega
  rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem flag_period {n x l u : Nat} (hn : 0<n) (hx : x<36*n) (hu : u≤12*n) :
    intervalFlag l u (x%(12*n)) = intervalFlag l u x +
      intervalFlag (l+12*n) (u+12*n) x + intervalFlag (l+24*n) (u+24*n) x := by
  rcases turnCases hn hx with ⟨hx,h⟩ | ⟨hx,hx',h⟩ | ⟨hx,h⟩ <;>
    rw [h] <;> unfold intervalFlag <;> split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_add (f g : Nat → Nat) (k : Nat) :
    sumUp f k + sumUp g k = sumUp (fun j => f j+g j) k := by
  induction k <;> simp_all [sumUp] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_ext {f g : Nat → Nat} {k : Nat} (hh : ∀j<k,f j=g j) :
    sumUp f k=sumUp g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUp]
    rw [hh k (by omega), ih (fun j hj => hh j (by omega))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sumUp_interval (l u k : Nat) :
    sumUp (fun j => if l≤j ∧ j<u then 1 else 0) k = min k u-min k l := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih =>
    rw [sumUp,ih]
    simp only [Nat.min_def]
    split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem box_exact (n u v d e : Nat) :
    box n u v d e = sumUp (fun j =>
      intervalFlag d (d+6*n) (12*j+u)*intervalFlag e (e+6*n) (12*j+v)) n := by
  let l := max (low n u d) (low n v e)
  let h := min (high n u (d+6*n)) (high n v (e+6*n))
  have hl : l≤n := by dsimp [l,low]; omega
  have hh : h≤n := by dsimp [h,high]; omega
  have e0 : box n u v d e = sumUp (fun j => if l≤j ∧ j<h then 1 else 0) n := by
    rw [sumUp_interval,Nat.min_eq_right hh,Nat.min_eq_right hl]
    rfl
  rw [e0]
  apply sumUp_ext
  intro j hj
  have p:= @memAngularInterval n u d (d+6*n) j hj
  have q:= @memAngularInterval n v e (e+6*n) j hj
  dsimp [l,h]
  unfold intervalFlag
  split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem intersectBands_exact (n u v s t : Nat) (hn : 0<n)
    (hu : u≤24*n) (hv : v≤24*n) (hs : s<2) (ht : t<2) :
    intersectBands n u v s t = sumUp (fun j =>
      intervalFlag (s*(6*n)) (s*(6*n)+6*n) ((12*j+u)%(12*n)) *
      intervalFlag (t*(6*n)) (t*(6*n)+6*n) ((12*j+v)%(12*n))) n := by
  unfold intersectBands
  simp only [box_exact, sumUp_add]
  apply sumUp_ext
  intro j hj
  have hsu : s*(6*n)+6*n≤12*n := by interval_cases s <;> omega
  have htu : t*(6*n)+6*n≤12*n := by interval_cases t <;> omega
  rw [flag_period hn (by omega : 12*j+u<36*n) hsu, flag_period hn (by omega : 12*j+v<36*n) htu]
  simp only [Nat.add_assoc, show 12*n+6*n=6*n+12*n by omega,show 24*n+6*n=6*n+24*n by omega]
  ring

end FiniteFanPairs

namespace FiniteFanPairs
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complementary (n x y : Nat) (hn : 0<n) (hx : x<36*n) (hy : y<36*n)
   (h : x+y=36*n) :
   (0<x%(12*n) ∧ x%(12*n)<6*n ↔ 6*n<y%(12*n)) ∧
   (6*n<x%(12*n) ↔ 0<y%(12*n) ∧ y%(12*n)<6*n) := by
  rcases turnCases hn hx with ⟨hx,h1⟩ | ⟨hx,hx',h1⟩ | ⟨hx,h1⟩ <;>
    rcases turnCases hn hy with ⟨hy,h2⟩ | ⟨hy,hy',h2⟩ | ⟨hy,h2⟩ <;>
    rw [h1,h2] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem bool_as_flag (b : Bool) : b.toNat = (if b=true then 1 else 0) := by
  cases b <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem incoming_direct {n c : Nat} (hn : 0<n) (hc : c<n) :
    incoming n c = sumUp (fun j => (OMA.A338122Count.meets n j c).toNat) n := by
  have rev (j : Nat) (hj : j<n) := complementary n (12*c+16*n-12*j) (12*j+20*n-12*c)
    hn (by omega) (by omega) (by omega)
  unfold incoming
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    rw [intersectBands_exact _ _ _ _ _ hn (by omega) (by omega) (by decide) (by decide)]
    apply sumUp_ext
    intro j hj
    have hr:=rev j hj
    have hm:=Nat.mod_lt (12*j+20*n-12*c) (by omega : 0<12*n)
    have hve : 12*j+(20*n-12*c)=12*j+20*n-12*c := by omega
    simp only [intervalFlag,bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,Nat.one_mul,Nat.zero_mul,Nat.zero_add,hve]
    split_ifs <;> omega
  · rename_i h
    split
    · rename_i h'
      rw [intersectBands_exact _ _ _ _ _ hn (by omega) (by omega) (by decide) (by decide)]
      apply sumUp_ext
      intro j hj
      have hr:=rev j hj
      have hm:=Nat.mod_lt (12*j+7*n) (by omega : 0<12*n)
      have hve : 12*j+(20*n-12*c)=12*j+20*n-12*c := by omega
      simp only [intervalFlag,bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,Nat.one_mul,Nat.zero_mul,Nat.zero_add,hve]
      split_ifs <;> omega
    · rename_i h'
      have z : ∀ k, sumUp (fun _ => 0) k=0 := by intro k; induction k <;> simp_all [sumUp]
      rw [← z n]
      apply sumUp_ext
      intro j _
      simp only [bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem outgoing_direct {n c : Nat} (hn : 0<n) (hc : c<n) :
    outgoing n c = sumUp (fun j => (OMA.A338122Count.meets n c j).toNat) n := by
  unfold outgoing
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    rw [intersectBands_exact _ _ _ _ _ hn (by omega) (by omega) (by decide) (by decide)]
    apply sumUp_ext
    intro j hj
    have hve : 12*j+(16*n-12*c)=12*j+16*n-12*c := by omega
    simp only [intervalFlag,bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,Nat.zero_mul,Nat.zero_add,hve]
    split_ifs <;> omega
  · rename_i h
    split
    · rename_i h'
      rw [intersectBands_exact _ _ _ _ _ hn (by omega) (by omega) (by decide) (by decide)]
      apply sumUp_ext
      intro j hj
      have hm:=Nat.mod_lt (12*j+11*n) (by omega : 0<12*n)
      have hm':=Nat.mod_lt (12*j+16*n-12*c) (by omega : 0<12*n)
      have hve : 12*j+(16*n-12*c)=12*j+16*n-12*c := by omega
      simp only [intervalFlag,bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,Nat.one_mul,hve]
      split_ifs <;> omega
    · rename_i h'
      have z : ∀ k, sumUp (fun _ => 0) k=0 := by intro k; induction k <;> simp_all [sumUp]
      rw [← z n]
      apply sumUp_ext
      intro j _
      simp only [bool_as_flag,OMA.A338122Count.meets,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq]
      split_ifs <;> omega
end FiniteFanPairs

namespace FiniteFanPairs
end FiniteFanPairs

end

section
namespace FiniteFanPairs
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def strictPair (a : Nat) (f : Nat → Nat) : Nat := match a with
  | 0 => f 0
  | x+1 => f (x+1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem strictPair_eq (a : Nat) (f : Nat → Nat) : strictPair a f = f a := by cases a <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def overlap (l₀ h₀ l₁ h₁ : Nat) := min h₀ h₁ - max l₀ l₁
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def cachedBands (n u v s t : Nat) : Nat :=
  strictPair (s*(6*n)) fun d => strictPair (t*(6*n)) fun e =>
  strictPair (low n u d) fun ld₀ => strictPair (high n u (d+6*n)) fun hd₀ =>
  strictPair (low n u (d+12*n)) fun ld₁ => strictPair (high n u (d+12*n+6*n)) fun hd₁ =>
  strictPair (low n u (d+24*n)) fun ld₂ => strictPair (high n u (d+24*n+6*n)) fun hd₂ =>
  strictPair (low n v e) fun le₀ => strictPair (high n v (e+6*n)) fun he₀ =>
  strictPair (low n v (e+12*n)) fun le₁ => strictPair (high n v (e+12*n+6*n)) fun he₁ =>
  strictPair (low n v (e+24*n)) fun le₂ => strictPair (high n v (e+24*n+6*n)) fun he₂ =>
  overlap ld₀ hd₀ le₀ he₀ + overlap ld₀ hd₀ le₁ he₁ + overlap ld₀ hd₀ le₂ he₂ +
  overlap ld₁ hd₁ le₀ he₀ + overlap ld₁ hd₁ le₁ he₁ + overlap ld₁ hd₁ le₂ he₂ +
  overlap ld₂ hd₂ le₀ he₀ + overlap ld₂ hd₂ le₁ he₁ + overlap ld₂ hd₂ le₂ he₂
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cachedBands_eq (n u v s t : Nat) : cachedBands n u v s t=intersectBands n u v s t := by
  simp only [cachedBands,strictPair_eq,overlap,intersectBands,box]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def cachedInc (n c : Nat) : Nat :=
  strictPair ((12*c+11*n)%(12*n)) fun side =>
  if 0<side && side<6*n then cachedBands n (20*n-12*c) (7*n) 1 0
  else if 6*n<side then cachedBands n (20*n-12*c) (7*n) 0 1 else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def cachedOut (n c : Nat) : Nat :=
  strictPair ((12*c+7*n)%(12*n)) fun side =>
  if 0<side && side<6*n then cachedBands n (16*n-12*c) (11*n) 0 0
  else if 6*n<side then cachedBands n (16*n-12*c) (11*n) 1 1 else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem sumAsFin (n : Nat) (f : Nat → Nat) : sumUp f n = ∑ c : Fin n, f c.val := by
  induction n with
  | zero => simp [sumUp]
  | succ n h => simp only [sumUp,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,h,add_comm]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem summedSides (n : Nat) (hn : 0<n) : sumUp (incoming n) n = sumUp (outgoing n) n := by
  calc
    _ = ∑ c : Fin n, ∑ j : Fin n, (OMA.A338122Count.meets n j c).toNat := by
      rw [sumAsFin]
      apply Finset.sum_congr rfl
      intro c _
      rw [incoming_direct hn c.isLt,sumAsFin]
    _ = ∑ c : Fin n, ∑ j : Fin n, (OMA.A338122Count.meets n c j).toNat := Finset.sum_comm
    _ = _ := by
      rw [sumAsFin]
      apply Finset.sum_congr rfl
      intro c _
      rw [outgoing_direct hn c.isLt,sumAsFin]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def omitted (n c : Nat) : Nat :=
  strictPair (12*c%(6*n)) fun sc =>
  if sc==5*n%(6*n) then strictPair (cachedOut n c) fun o => o + (cachedInc n c + o)
  else if sc==7*n%(6*n) then cachedInc n c + cachedOut n c else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def oneSidePair (n : Nat) := 3*sumUp (cachedOut n) n - sumUp (omitted n) n
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem oneSidePair_eq (n : Nat) (hn : 0<n) : oneSidePair n = pairCount n := by
  have ht : pairCount n + sumUp (omitted n) n =
      sumUp (outgoing n) n + (sumUp (incoming n) n + sumUp (outgoing n) n) := by
    unfold pairCount
    simp only [sumUp_add]
    apply sumUp_ext
    intro c hc
    unfold omitted
    simp only [cachedInc,cachedOut,cachedBands_eq,strictPair_eq,outgoing,incoming]
    cases h : 12*c%(6*n)==5*n%(6*n) <;> cases e : 12*c%(6*n)==7*n%(6*n) <;> simp [h,e]
  rw [summedSides n hn] at ht
  have ho : cachedOut n = outgoing n := by funext c; simp only [cachedOut, strictPair_eq,cachedBands_eq,outgoing]
  unfold oneSidePair
  rw [ho]
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem fastPairColumns : ∀ i : Fin 120, pairCount (i.val+3)=A338122.Numeric.columns[i.val]!.1 := by
  have pairRow3 : oneSidePair 3 = 3 := by decide +kernel
  have pairRow4 : oneSidePair 4 = 12 := by decide +kernel
  have pairRow5 : oneSidePair 5 = 21 := by decide +kernel
  have pairRow6 : oneSidePair 6 = 18 := by decide +kernel
  have pairRow7 : oneSidePair 7 = 39 := by decide +kernel
  have pairRow8 : oneSidePair 8 = 48 := by decide +kernel
  have pairRow9 : oneSidePair 9 = 48 := by decide +kernel
  have pairRow10 : oneSidePair 10 = 75 := by decide +kernel
  have pairRow11 : oneSidePair 11 = 90 := by decide +kernel
  have pairRow12 : oneSidePair 12 = 52 := by decide +kernel
  have pairRow13 : oneSidePair 13 = 126 := by decide +kernel
  have pairRow14 : oneSidePair 14 = 147 := by decide +kernel
  have pairRow15 : oneSidePair 15 = 147 := by decide +kernel
  have pairRow16 : oneSidePair 16 = 192 := by decide +kernel
  have pairRow17 : oneSidePair 17 = 219 := by decide +kernel
  have pairRow18 : oneSidePair 18 = 216 := by decide +kernel
  have pairRow19 : oneSidePair 19 = 273 := by decide +kernel
  have pairRow20 : oneSidePair 20 = 300 := by decide +kernel
  have pairRow21 : oneSidePair 21 = 300 := by decide +kernel
  have pairRow22 : oneSidePair 22 = 363 := by decide +kernel
  have pairRow23 : oneSidePair 23 = 396 := by decide +kernel
  have pairRow24 : oneSidePair 24 = 310 := by decide +kernel
  have pairRow25 : oneSidePair 25 = 468 := by decide +kernel
  have pairRow26 : oneSidePair 26 = 507 := by decide +kernel
  have pairRow27 : oneSidePair 27 = 507 := by decide +kernel
  have pairRow28 : oneSidePair 28 = 588 := by decide +kernel
  have pairRow29 : oneSidePair 29 = 633 := by decide +kernel
  have pairRow30 : oneSidePair 30 = 630 := by decide +kernel
  have pairRow31 : oneSidePair 31 = 723 := by decide +kernel
  have pairRow32 : oneSidePair 32 = 768 := by decide +kernel
  have pairRow33 : oneSidePair 33 = 768 := by decide +kernel
  have pairRow34 : oneSidePair 34 = 867 := by decide +kernel
  have pairRow35 : oneSidePair 35 = 918 := by decide +kernel
  have pairRow36 : oneSidePair 36 = 784 := by decide +kernel
  have pairRow37 : oneSidePair 37 = 1026 := by decide +kernel
  have pairRow38 : oneSidePair 38 = 1083 := by decide +kernel
  have pairRow39 : oneSidePair 39 = 1083 := by decide +kernel
  have pairRow40 : oneSidePair 40 = 1200 := by decide +kernel
  have pairRow41 : oneSidePair 41 = 1263 := by decide +kernel
  have pairRow42 : oneSidePair 42 = 1260 := by decide +kernel
  have pairRow43 : oneSidePair 43 = 1389 := by decide +kernel
  have pairRow44 : oneSidePair 44 = 1452 := by decide +kernel
  have pairRow45 : oneSidePair 45 = 1452 := by decide +kernel
  have pairRow46 : oneSidePair 46 = 1587 := by decide +kernel
  have pairRow47 : oneSidePair 47 = 1656 := by decide +kernel
  have pairRow48 : oneSidePair 48 = 1474 := by decide +kernel
  have pairRow49 : oneSidePair 49 = 1800 := by decide +kernel
  have pairRow50 : oneSidePair 50 = 1875 := by decide +kernel
  have pairRow51 : oneSidePair 51 = 1875 := by decide +kernel
  have pairRow52 : oneSidePair 52 = 2028 := by decide +kernel
  have pairRow53 : oneSidePair 53 = 2109 := by decide +kernel
  have pairRow54 : oneSidePair 54 = 2106 := by decide +kernel
  have pairRow55 : oneSidePair 55 = 2271 := by decide +kernel
  have pairRow56 : oneSidePair 56 = 2352 := by decide +kernel
  have pairRow57 : oneSidePair 57 = 2352 := by decide +kernel
  have pairRow58 : oneSidePair 58 = 2523 := by decide +kernel
  have pairRow59 : oneSidePair 59 = 2610 := by decide +kernel
  have pairRow60 : oneSidePair 60 = 2380 := by decide +kernel
  have pairRow61 : oneSidePair 61 = 2790 := by decide +kernel
  have pairRow62 : oneSidePair 62 = 2883 := by decide +kernel
  have pairRow63 : oneSidePair 63 = 2883 := by decide +kernel
  have pairRow64 : oneSidePair 64 = 3072 := by decide +kernel
  have pairRow65 : oneSidePair 65 = 3171 := by decide +kernel
  have pairRow66 : oneSidePair 66 = 3168 := by decide +kernel
  have pairRow67 : oneSidePair 67 = 3369 := by decide +kernel
  have pairRow68 : oneSidePair 68 = 3468 := by decide +kernel
  have pairRow69 : oneSidePair 69 = 3468 := by decide +kernel
  have pairRow70 : oneSidePair 70 = 3675 := by decide +kernel
  have pairRow71 : oneSidePair 71 = 3780 := by decide +kernel
  have pairRow72 : oneSidePair 72 = 3502 := by decide +kernel
  have pairRow73 : oneSidePair 73 = 3996 := by decide +kernel
  have pairRow74 : oneSidePair 74 = 4107 := by decide +kernel
  have pairRow75 : oneSidePair 75 = 4107 := by decide +kernel
  have pairRow76 : oneSidePair 76 = 4332 := by decide +kernel
  have pairRow77 : oneSidePair 77 = 4449 := by decide +kernel
  have pairRow78 : oneSidePair 78 = 4446 := by decide +kernel
  have pairRow79 : oneSidePair 79 = 4683 := by decide +kernel
  have pairRow80 : oneSidePair 80 = 4800 := by decide +kernel
  have pairRow81 : oneSidePair 81 = 4800 := by decide +kernel
  have pairRow82 : oneSidePair 82 = 5043 := by decide +kernel
  have pairRow83 : oneSidePair 83 = 5166 := by decide +kernel
  have pairRow84 : oneSidePair 84 = 4840 := by decide +kernel
  have pairRow85 : oneSidePair 85 = 5418 := by decide +kernel
  have pairRow86 : oneSidePair 86 = 5547 := by decide +kernel
  have pairRow87 : oneSidePair 87 = 5547 := by decide +kernel
  have pairRow88 : oneSidePair 88 = 5808 := by decide +kernel
  have pairRow89 : oneSidePair 89 = 5943 := by decide +kernel
  have pairRow90 : oneSidePair 90 = 5940 := by decide +kernel
  have pairRow91 : oneSidePair 91 = 6213 := by decide +kernel
  have pairRow92 : oneSidePair 92 = 6348 := by decide +kernel
  have pairRow93 : oneSidePair 93 = 6348 := by decide +kernel
  have pairRow94 : oneSidePair 94 = 6627 := by decide +kernel
  have pairRow95 : oneSidePair 95 = 6768 := by decide +kernel
  have pairRow96 : oneSidePair 96 = 6394 := by decide +kernel
  have pairRow97 : oneSidePair 97 = 7056 := by decide +kernel
  have pairRow98 : oneSidePair 98 = 7203 := by decide +kernel
  have pairRow99 : oneSidePair 99 = 7203 := by decide +kernel
  have pairRow100 : oneSidePair 100 = 7500 := by decide +kernel
  have pairRow101 : oneSidePair 101 = 7653 := by decide +kernel
  have pairRow102 : oneSidePair 102 = 7650 := by decide +kernel
  have pairRow103 : oneSidePair 103 = 7959 := by decide +kernel
  have pairRow104 : oneSidePair 104 = 8112 := by decide +kernel
  have pairRow105 : oneSidePair 105 = 8112 := by decide +kernel
  have pairRow106 : oneSidePair 106 = 8427 := by decide +kernel
  have pairRow107 : oneSidePair 107 = 8586 := by decide +kernel
  have pairRow108 : oneSidePair 108 = 8164 := by decide +kernel
  have pairRow109 : oneSidePair 109 = 8910 := by decide +kernel
  have pairRow110 : oneSidePair 110 = 9075 := by decide +kernel
  have pairRow111 : oneSidePair 111 = 9075 := by decide +kernel
  have pairRow112 : oneSidePair 112 = 9408 := by decide +kernel
  have pairRow113 : oneSidePair 113 = 9579 := by decide +kernel
  have pairRow114 : oneSidePair 114 = 9576 := by decide +kernel
  have pairRow115 : oneSidePair 115 = 9921 := by decide +kernel
  have pairRow116 : oneSidePair 116 = 10092 := by decide +kernel
  have pairRow117 : oneSidePair 117 = 10092 := by decide +kernel
  have pairRow118 : oneSidePair 118 = 10443 := by decide +kernel
  have pairRow119 : oneSidePair 119 = 10620 := by decide +kernel
  have pairRow120 : oneSidePair 120 = 10150 := by decide +kernel
  have pairRow121 : oneSidePair 121 = 10980 := by decide +kernel
  have pairRow122 : oneSidePair 122 = 11163 := by decide +kernel
  refine Fin.cases ((oneSidePair_eq 3 (by decide)).symm.trans pairRow3) ?_
  refine Fin.cases ((oneSidePair_eq 4 (by decide)).symm.trans pairRow4) ?_
  refine Fin.cases ((oneSidePair_eq 5 (by decide)).symm.trans pairRow5) ?_
  refine Fin.cases ((oneSidePair_eq 6 (by decide)).symm.trans pairRow6) ?_
  refine Fin.cases ((oneSidePair_eq 7 (by decide)).symm.trans pairRow7) ?_
  refine Fin.cases ((oneSidePair_eq 8 (by decide)).symm.trans pairRow8) ?_
  refine Fin.cases ((oneSidePair_eq 9 (by decide)).symm.trans pairRow9) ?_
  refine Fin.cases ((oneSidePair_eq 10 (by decide)).symm.trans pairRow10) ?_
  refine Fin.cases ((oneSidePair_eq 11 (by decide)).symm.trans pairRow11) ?_
  refine Fin.cases ((oneSidePair_eq 12 (by decide)).symm.trans pairRow12) ?_
  refine Fin.cases ((oneSidePair_eq 13 (by decide)).symm.trans pairRow13) ?_
  refine Fin.cases ((oneSidePair_eq 14 (by decide)).symm.trans pairRow14) ?_
  refine Fin.cases ((oneSidePair_eq 15 (by decide)).symm.trans pairRow15) ?_
  refine Fin.cases ((oneSidePair_eq 16 (by decide)).symm.trans pairRow16) ?_
  refine Fin.cases ((oneSidePair_eq 17 (by decide)).symm.trans pairRow17) ?_
  refine Fin.cases ((oneSidePair_eq 18 (by decide)).symm.trans pairRow18) ?_
  refine Fin.cases ((oneSidePair_eq 19 (by decide)).symm.trans pairRow19) ?_
  refine Fin.cases ((oneSidePair_eq 20 (by decide)).symm.trans pairRow20) ?_
  refine Fin.cases ((oneSidePair_eq 21 (by decide)).symm.trans pairRow21) ?_
  refine Fin.cases ((oneSidePair_eq 22 (by decide)).symm.trans pairRow22) ?_
  refine Fin.cases ((oneSidePair_eq 23 (by decide)).symm.trans pairRow23) ?_
  refine Fin.cases ((oneSidePair_eq 24 (by decide)).symm.trans pairRow24) ?_
  refine Fin.cases ((oneSidePair_eq 25 (by decide)).symm.trans pairRow25) ?_
  refine Fin.cases ((oneSidePair_eq 26 (by decide)).symm.trans pairRow26) ?_
  refine Fin.cases ((oneSidePair_eq 27 (by decide)).symm.trans pairRow27) ?_
  refine Fin.cases ((oneSidePair_eq 28 (by decide)).symm.trans pairRow28) ?_
  refine Fin.cases ((oneSidePair_eq 29 (by decide)).symm.trans pairRow29) ?_
  refine Fin.cases ((oneSidePair_eq 30 (by decide)).symm.trans pairRow30) ?_
  refine Fin.cases ((oneSidePair_eq 31 (by decide)).symm.trans pairRow31) ?_
  refine Fin.cases ((oneSidePair_eq 32 (by decide)).symm.trans pairRow32) ?_
  refine Fin.cases ((oneSidePair_eq 33 (by decide)).symm.trans pairRow33) ?_
  refine Fin.cases ((oneSidePair_eq 34 (by decide)).symm.trans pairRow34) ?_
  refine Fin.cases ((oneSidePair_eq 35 (by decide)).symm.trans pairRow35) ?_
  refine Fin.cases ((oneSidePair_eq 36 (by decide)).symm.trans pairRow36) ?_
  refine Fin.cases ((oneSidePair_eq 37 (by decide)).symm.trans pairRow37) ?_
  refine Fin.cases ((oneSidePair_eq 38 (by decide)).symm.trans pairRow38) ?_
  refine Fin.cases ((oneSidePair_eq 39 (by decide)).symm.trans pairRow39) ?_
  refine Fin.cases ((oneSidePair_eq 40 (by decide)).symm.trans pairRow40) ?_
  refine Fin.cases ((oneSidePair_eq 41 (by decide)).symm.trans pairRow41) ?_
  refine Fin.cases ((oneSidePair_eq 42 (by decide)).symm.trans pairRow42) ?_
  refine Fin.cases ((oneSidePair_eq 43 (by decide)).symm.trans pairRow43) ?_
  refine Fin.cases ((oneSidePair_eq 44 (by decide)).symm.trans pairRow44) ?_
  refine Fin.cases ((oneSidePair_eq 45 (by decide)).symm.trans pairRow45) ?_
  refine Fin.cases ((oneSidePair_eq 46 (by decide)).symm.trans pairRow46) ?_
  refine Fin.cases ((oneSidePair_eq 47 (by decide)).symm.trans pairRow47) ?_
  refine Fin.cases ((oneSidePair_eq 48 (by decide)).symm.trans pairRow48) ?_
  refine Fin.cases ((oneSidePair_eq 49 (by decide)).symm.trans pairRow49) ?_
  refine Fin.cases ((oneSidePair_eq 50 (by decide)).symm.trans pairRow50) ?_
  refine Fin.cases ((oneSidePair_eq 51 (by decide)).symm.trans pairRow51) ?_
  refine Fin.cases ((oneSidePair_eq 52 (by decide)).symm.trans pairRow52) ?_
  refine Fin.cases ((oneSidePair_eq 53 (by decide)).symm.trans pairRow53) ?_
  refine Fin.cases ((oneSidePair_eq 54 (by decide)).symm.trans pairRow54) ?_
  refine Fin.cases ((oneSidePair_eq 55 (by decide)).symm.trans pairRow55) ?_
  refine Fin.cases ((oneSidePair_eq 56 (by decide)).symm.trans pairRow56) ?_
  refine Fin.cases ((oneSidePair_eq 57 (by decide)).symm.trans pairRow57) ?_
  refine Fin.cases ((oneSidePair_eq 58 (by decide)).symm.trans pairRow58) ?_
  refine Fin.cases ((oneSidePair_eq 59 (by decide)).symm.trans pairRow59) ?_
  refine Fin.cases ((oneSidePair_eq 60 (by decide)).symm.trans pairRow60) ?_
  refine Fin.cases ((oneSidePair_eq 61 (by decide)).symm.trans pairRow61) ?_
  refine Fin.cases ((oneSidePair_eq 62 (by decide)).symm.trans pairRow62) ?_
  refine Fin.cases ((oneSidePair_eq 63 (by decide)).symm.trans pairRow63) ?_
  refine Fin.cases ((oneSidePair_eq 64 (by decide)).symm.trans pairRow64) ?_
  refine Fin.cases ((oneSidePair_eq 65 (by decide)).symm.trans pairRow65) ?_
  refine Fin.cases ((oneSidePair_eq 66 (by decide)).symm.trans pairRow66) ?_
  refine Fin.cases ((oneSidePair_eq 67 (by decide)).symm.trans pairRow67) ?_
  refine Fin.cases ((oneSidePair_eq 68 (by decide)).symm.trans pairRow68) ?_
  refine Fin.cases ((oneSidePair_eq 69 (by decide)).symm.trans pairRow69) ?_
  refine Fin.cases ((oneSidePair_eq 70 (by decide)).symm.trans pairRow70) ?_
  refine Fin.cases ((oneSidePair_eq 71 (by decide)).symm.trans pairRow71) ?_
  refine Fin.cases ((oneSidePair_eq 72 (by decide)).symm.trans pairRow72) ?_
  refine Fin.cases ((oneSidePair_eq 73 (by decide)).symm.trans pairRow73) ?_
  refine Fin.cases ((oneSidePair_eq 74 (by decide)).symm.trans pairRow74) ?_
  refine Fin.cases ((oneSidePair_eq 75 (by decide)).symm.trans pairRow75) ?_
  refine Fin.cases ((oneSidePair_eq 76 (by decide)).symm.trans pairRow76) ?_
  refine Fin.cases ((oneSidePair_eq 77 (by decide)).symm.trans pairRow77) ?_
  refine Fin.cases ((oneSidePair_eq 78 (by decide)).symm.trans pairRow78) ?_
  refine Fin.cases ((oneSidePair_eq 79 (by decide)).symm.trans pairRow79) ?_
  refine Fin.cases ((oneSidePair_eq 80 (by decide)).symm.trans pairRow80) ?_
  refine Fin.cases ((oneSidePair_eq 81 (by decide)).symm.trans pairRow81) ?_
  refine Fin.cases ((oneSidePair_eq 82 (by decide)).symm.trans pairRow82) ?_
  refine Fin.cases ((oneSidePair_eq 83 (by decide)).symm.trans pairRow83) ?_
  refine Fin.cases ((oneSidePair_eq 84 (by decide)).symm.trans pairRow84) ?_
  refine Fin.cases ((oneSidePair_eq 85 (by decide)).symm.trans pairRow85) ?_
  refine Fin.cases ((oneSidePair_eq 86 (by decide)).symm.trans pairRow86) ?_
  refine Fin.cases ((oneSidePair_eq 87 (by decide)).symm.trans pairRow87) ?_
  refine Fin.cases ((oneSidePair_eq 88 (by decide)).symm.trans pairRow88) ?_
  refine Fin.cases ((oneSidePair_eq 89 (by decide)).symm.trans pairRow89) ?_
  refine Fin.cases ((oneSidePair_eq 90 (by decide)).symm.trans pairRow90) ?_
  refine Fin.cases ((oneSidePair_eq 91 (by decide)).symm.trans pairRow91) ?_
  refine Fin.cases ((oneSidePair_eq 92 (by decide)).symm.trans pairRow92) ?_
  refine Fin.cases ((oneSidePair_eq 93 (by decide)).symm.trans pairRow93) ?_
  refine Fin.cases ((oneSidePair_eq 94 (by decide)).symm.trans pairRow94) ?_
  refine Fin.cases ((oneSidePair_eq 95 (by decide)).symm.trans pairRow95) ?_
  refine Fin.cases ((oneSidePair_eq 96 (by decide)).symm.trans pairRow96) ?_
  refine Fin.cases ((oneSidePair_eq 97 (by decide)).symm.trans pairRow97) ?_
  refine Fin.cases ((oneSidePair_eq 98 (by decide)).symm.trans pairRow98) ?_
  refine Fin.cases ((oneSidePair_eq 99 (by decide)).symm.trans pairRow99) ?_
  refine Fin.cases ((oneSidePair_eq 100 (by decide)).symm.trans pairRow100) ?_
  refine Fin.cases ((oneSidePair_eq 101 (by decide)).symm.trans pairRow101) ?_
  refine Fin.cases ((oneSidePair_eq 102 (by decide)).symm.trans pairRow102) ?_
  refine Fin.cases ((oneSidePair_eq 103 (by decide)).symm.trans pairRow103) ?_
  refine Fin.cases ((oneSidePair_eq 104 (by decide)).symm.trans pairRow104) ?_
  refine Fin.cases ((oneSidePair_eq 105 (by decide)).symm.trans pairRow105) ?_
  refine Fin.cases ((oneSidePair_eq 106 (by decide)).symm.trans pairRow106) ?_
  refine Fin.cases ((oneSidePair_eq 107 (by decide)).symm.trans pairRow107) ?_
  refine Fin.cases ((oneSidePair_eq 108 (by decide)).symm.trans pairRow108) ?_
  refine Fin.cases ((oneSidePair_eq 109 (by decide)).symm.trans pairRow109) ?_
  refine Fin.cases ((oneSidePair_eq 110 (by decide)).symm.trans pairRow110) ?_
  refine Fin.cases ((oneSidePair_eq 111 (by decide)).symm.trans pairRow111) ?_
  refine Fin.cases ((oneSidePair_eq 112 (by decide)).symm.trans pairRow112) ?_
  refine Fin.cases ((oneSidePair_eq 113 (by decide)).symm.trans pairRow113) ?_
  refine Fin.cases ((oneSidePair_eq 114 (by decide)).symm.trans pairRow114) ?_
  refine Fin.cases ((oneSidePair_eq 115 (by decide)).symm.trans pairRow115) ?_
  refine Fin.cases ((oneSidePair_eq 116 (by decide)).symm.trans pairRow116) ?_
  refine Fin.cases ((oneSidePair_eq 117 (by decide)).symm.trans pairRow117) ?_
  refine Fin.cases ((oneSidePair_eq 118 (by decide)).symm.trans pairRow118) ?_
  refine Fin.cases ((oneSidePair_eq 119 (by decide)).symm.trans pairRow119) ?_
  refine Fin.cases ((oneSidePair_eq 120 (by decide)).symm.trans pairRow120) ?_
  refine Fin.cases ((oneSidePair_eq 121 (by decide)).symm.trans pairRow121) ?_
  refine Fin.cases ((oneSidePair_eq 122 (by decide)).symm.trans pairRow122) ?_
  intro i
  exact Fin.elim0 i
end FiniteFanPairs

end

section
namespace A338122.Fans
open A338122.Model

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem sumUp_pair (f : ℕ → ℕ) (n : ℕ) :
    Model.sumUp f n = FiniteFanPairs.sumUp f n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [Model.sumUp,FiniteFanPairs.sumUp,h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pair_eq_computed {n : ℕ} (hn : 0<n) : Model.pairTotal n = FiniteFanPairs.pairCount n := by
  rw [Model.pairTotal,FiniteFanPairs.pairCount,sumUp_pair]
  apply FiniteFanPairs.sumUp_ext
  intro c hc
  have o : Model.outgoing n c=FiniteFanPairs.outgoing n c := by
    rw [FiniteFanPairs.outgoing_direct hn hc]
    exact sumUp_pair _ _
  have i : Model.incoming n c=FiniteFanPairs.incoming n c := by
    rw [FiniteFanPairs.incoming_direct hn hc]
    exact sumUp_pair _ _
  simp only [o,i,Model.prevCovered,Model.covered]
  rw [Bool.or_comm (12*c%(6*n)==5*n%(6*n)),Nat.add_comm (FiniteFanPairs.incoming n c) (FiniteFanPairs.outgoing n c)]
end A338122.Fans
namespace A338122.Fans
open A338122.Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual_pair_columns (i : Fin 120) : A338122.Model.pairTotal (i.val+3) = columns[i.val]!.1 := by
  rw [pair_eq_computed (by omega)]
  exact FiniteFanPairs.fastPairColumns i
end A338122.Fans

end

section
namespace A338122.Fans
open OMA.S_oeis_a338122 OMA.A338122Certificate Polynomial A338122.Model

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem reducedSix_cyclic (a b c : ℕ) : reducedSix a b c = reducedSix b c a := by
  unfold reducedSix sixTerms
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ties_by_fiber {n : ℕ} (c : Fin n) : ties c = ∑ b : Fin n,
    OMA.A338122Count.tieFiber n (n/n.gcd 2) c b := by
  classical
  unfold ties
  rw [cardIndicator,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro b _
  rw [OMA.A338122Count.tieFiber,cardIndicator]
  apply Finset.sum_congr rfl
  intro a _
  rw [forward_edge 0 1 (by decide),edge_comm (Nat.zero_lt_of_lt c.isLt) 0 2 (by decide),forward_edge 2 0 (by decide),reducedSix_cyclic]
  change (if meets n c a=true ∧ meets n b c=true ∧ _ then 1 else 0) =
    (if meets n b c=true ∧ meets n c a=true ∧ _ then 1 else 0)
  grind

end A338122.Fans

end

section

namespace A338122.Fans
open A338122.Model A338122.Numeric OMA.R_oeis_a338122_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem table_of_ties
    (pairs : ∀ i : Fin 120, pairTotal (i.val+3) = columns[i.val]!.1)
    (triples : ∀ i : Fin 120, tieTotal (i.val+3) = columns[i.val]!.2) :
    H1 := by
  apply seed_iff_certificate.mpr
  intro n hl hu
  have h (i : Fin 120) :
      let n := i.val+3
      4*((n:ℤ)+(rayTotal n:ℤ)+(pairTotal n:ℤ)-(tieTotal n:ℤ)-
      2*(if 12∣n then (0:ℤ) else 1)) = Fans.numerator n := by
    dsimp only
    obtain ⟨e,hs⟩ := column_combination i
    rw [pairs i,triples i]
    exact e
  let i : Fin 120 := ⟨n-3,by omega⟩
  have hi : i.val+3=n := by dsimp [i]; omega
  simpa only [hi] using h i

end A338122.Fans

end

section
namespace OMA.A338122Count
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def orbitUnits : Nat → Nat
  | 2 => 0x204081
  | 3 => 0x1020204081
  | 4 => 0x60c0810204081
  | 5 => 0x204040c1820204081
  | 6 => 0xa1428502040810204081
  | 7 => 0x30606141040a0c2020204081
  | 8 => 0xe1c1830a14081060c0810204081
  | 9 => 0x408081c282041438402042820204081
  | 10 => 0x1224489061c38302041870e0c0810204081
  | 11 => 0x50a0a24388101c1061214184080c3020204081
  | 12 => 0x162c2850e1c2850e1c0810a1408102040810204081
  | 13 => 0x60c0c2c20a0624288041c5861014504120c3820204081
  | 14 => 0x1a3468d122c185162448b020428306145890a0c0810204081
  | 15 => 0x70e0e34204162c40204201081a1c402020420402044020204081
  | 16 => 0x1e3c3870a34583062c68512240810e1c5831a14081160c0810204081
  | 17 => 0x810103c58e083450c1c2c60a04247880a1c1860e146840c0c4820204081
  | 18 => 0x224489116146870e345850a2c585020438d1a1c081161428b02040810204081
  | 19 => 0x91212443101c3c78e063440c0e2c10a2224608161c80608142841a0c5020204081
  | 20 => 0x264c4891a444890e0c1872234383162c0811224187061c38302040810e0c0810204081
  | 21 => 0xa14144c68d0a4421022145821a34804042c98a26284080204582221480402045820204081
  | 22 => 0x2a54a950e4c2891a44393063c987223469102044850a2418f261c783121488d1e0c0810204081
  | 23 => 0xb161654794224c4922644690283c28e203410c2a2c38a2424188141c2061c14304100c6020204081
  | 24 => 0x2e5c58b0e1c285264c38722442850a143871a34081162c285162c0810e1c0810a1408102040810204081
  | 25 => 0xc18185c4160c54984084c3920644590220c48e0434b8c202c6821c24b08241ca860204984220c6820204081
  | 26 => 0x3264c99225c98b0a54897164c1892e442950e3c7870204593262ca850624b911e1c4832a1438f120c0810204081
  | 27 => 0xd1a1a64888285c816081cb94144c7021044b10161410e32343840a2c98a0204888081c702161438402047020204081
  | 28 => 0x366c68d126468d165cb8b260c885064cc890a44b8b1e3c0811a349832e2c8853224c8902049832214081260c0810204081
  | 29 => 0xe1c1c6c99a0e64b98305c2162454814344ca921844a10043cd8e123488c102c18a1a24588321c2860c14b04140c7820204081
  | 30 => 0x3a74e9d264c38d162c993225c58b1a1c58b264c38d2e4489702046870e34687162c0810e349931a1c0810204b9102040810204081
  | 31 => 0xf1e1e7451c2e6c31a0a64b18365cc160654714244c99216441103a3ca0e183468c222ce0a0e24208121cd0632144042a0c8020204081
  | 32 => 0x3e7c78f2a74b87266c28d12645830e5c18b3a54685364cc8922440811e3cb870a34583062c68532240812e1c5831a14081160c0810204081
  | 33 => 0x1020207c50a107469c0a5071a0864e882e5c882261c2940e4c1110444f902814d0e3834c84020450a3438e88261c8822814c8402048820204081
  | 34 => 0x42850a1167cc8f367459f3a6ca8d1e64d9d065cf8b1a54e9b124c9890204799323c2872a341973e2c38526246950a1cb830e144932e0c0810204081
  | 35 => 0x11222284ba0347c3063a744841a6cf9a0630998405c416180c484304c1124244590180c902363418c202c9020824b0802043060204484180c9020204081
  | 36 => 0x468c8912e2c8910e7ce850a74f873e1cc8d1a64e85165cb8b3e1ce85264c0812244c8d3a14f8732340812e2ce850204b8b3e1c0813a1408102040810204081
  | 37 => 0x1224248c6221284b200c7ca9e2e7421c166c51a06648983a5d0163c54694044d19230443900a3c40e283510c362cd0a4224708201cf861e14e04320c9820204081
  | 38 => 0x4a952a5328c4911e84ca3367d08f2a747a13e6c18d4664d9f0a5c38b3a54a9d02048891244f9b423c58706351990e2cb852224297161c6832e14e951a0c0810204081
  | 39 => 0x13262694c993a8cfa2402c5a0447c20a467439c2058a023264288225c816381c1144a4d2932e44b10101470e0204504402c20a2c40288381ca0210145040204a020204081
  | 40 => 0x4e9c9931a944892e1d09122844893e7cd833a74b87066d28d4a34d830e5c58b2a54081264c4894244b87360cb874a34d83162c08112240812e1cd830204081360c0810204081
  | 41 => 0x1428289cda61494424448d1a20a844a0087cd1e2274b1c4c6cf1a2e64618325ce1604553941a4c8123a44910163c18e2634c0c1e2d28a40252080c1c3864214f841c0ca820204081
  | 42 => 0x52a54a91a34f93329468d22142912e2cca5267c8853a74885165c68d4a64b8b165cb8b020499f3e4c2910a44e9d22140811a345972e2c8850a452990204081221459702040810204081
  | 43 => 0x152a2aa4728409c8a60e94324208c9a23c853a0327d09e0674a1c106c29a3e644981e5c1165254e14444c6124c451902e3d40e143490c082c68a3024d884a1d20634145843a0cb020204081
  | 44 => 0x56aca953aa4a95469c39332942894e8c6911e0c393367c18f52749873e6c88d4a646912e5c0812a544850e4c2891a4418f063c987223478302044850a2488d261c78312140811e0c0810204081
  | 45 => 0x162c2cace8e16a48880e3502638951041a1c222522d320207cb821c7529c2220d1a3a38888045d5961a1d104264cb821044f900204e8e0e35104522cb8202048881a1cb8202051040204b820204081
  | 46 => 0x5ab56ad1eac59512a47ab1a9c8930a944a9328c9910e846a7067d58f36742a53a6d38d4664ca30204a8b16543a1224d489264419f563d0874e34d9d2a2d2855224e9b421cf834a151993e0c0810204081
  | 47 => 0x172e2eb4fac46ace2a4ea4a28529cd261c948a4568c9221484ca0587c59e1a7551c0e6d31a40641185a5c79612554140a4d11248441902c3d28e3a3420c3c2d08a2a24308361c4062614604200cc020204081
  | 48 => 0x5ebcb973e7d18b26ac38752a4e854a355931a94387168c891462ce853e7ce850a74387326528d32640812e5d18b0e1ce85564d18b22440813a143874a34081462ce85564c0810e1c0813a1408102040810204081
  | 49 => 0x183030bc82e18b53ac10ad4860ca5328589d42608947a414146a20684ba0267c91e2c75284286c89a0465798405ce96420cd943e4cf123445710483cc82443568c122c28a162558802054861415284420cc820204081
  | 50 => 0x62c58b142bd2974e250af0eacf9516a5389129ce932e943ab561c1915e845a92a7c88326744a71a6cd8d0204ba54a5d48b3e555873a4d38906457a1220d5873634a9f522c0814e2499d561c883020469b220c0810204081
  | 51 => 0x193232c48104cbc52e1080eac26ac58e0aa52a808357a6509561d468cd021c2c420387d70a5874f9c046811a6265008285c3962c1cb94564ca170204810521458e08346841c2d70a2e510082c1cd0252146840204d020204081
  | 52 => 0x66ccc9922c4c993ebd5974ab498b2eac29542a5597460c5935a94e89068d89152842955e7c38f1274787366c0813264593565c98b0a54a85164ce8962458910e3c7870205183262ca853a2438f1e1d1832a14081460c0810204081
  | 53 => 0x1a3434cd1b21ac4ab058bc7ae42b57ac4aacc2a2ca4228449c3a65694e24648d3a25a842a0187cb9e167521c046d99a22655183c5d49660544141c4c19232445105c3c98e6234f8c3a2c80a0c24a084c1c4864015404240cd820204081
  | 54 => 0x6ad5ab5464469956c51912ebd79716155b162acf873aa4baf32352932694585228d1910a2d8ab0e7c5855274ea90204c8d1a64c8d5e5c28b3e1c9a54a4c08146448a31614f87323428b0a2c585020439f3e1c081161549d02040810204081
  | 55 => 0x1b3636d493452cca9512c57b060bc32e622470440ad32a66a4388309d5260694d24101d1224a0d5a0207d706267411c6a6d21a3e41398185ce022a547043a4da121a44f904a0c20e2234b8c0204e026224388101d70602047044a0ce020204081
  | 56 => 0x6edcd9b4ad468d16cc4991e3c68d3ebd3970ab598b56ac98352a56852e9c1936a94c895a15091228598b5e7c78f3a74081366c68d12649834e5d98b260d685064cc894244c891e3c0811a34983662d685322408102049835a14081260c0810204081
  | 57 => 0x1c3838dd2a51cd51345e444320ec4c9022bcfae68891ac08ada8e40a45282c34e824a9571f588da22342d4a05c7d40a0475b9c6e7059a20659080a5c696621ca1402048195e44c902e15a8e2c35584342d40a1a59908621ce822e155840204e820204081
  | 58 => 0x72e5cb926dd59b2ed49b742cc3995ac4bb52abda9762b50b336ad79522a56b1069db931694aaf0a8d49166858ad1e7cf8f0204dab566c48d0e648a96a5d28b5e541a76e4c68952445a53e3cc8712342a34a2d1851a259a1321d383461479f4e0c0810204081
  | 59 => 0x1d3a3ae53b858dd7b662d55342ccc6b26ac48306cbc4ae2ab5bac16ada2a48a4fa8709c72610954a4368d0a24484c20507c11e727499c466cc9a3465018245d9965a54194384cb920e45810083d30e643428c562c30a5c25288221c5061814784280cf020204081
  | 60 => 0x76ece9d264ce9d162c99322d528d6a4458b62c49932ebd797561c58b0ead58752a458b4a349931a9528d561da91162d7973e7c0813a755873a7528d6a455875e5c58b561c081264d28d6a4499302055874a34081162c0815e5da91561c081020408102040810204081
  | 61 => 0x1e3c3ceca3a1ee463814dcd364cd4db40ccc5b20ac47301abc22e26b55ac58ac82a06a4ea8489daa642953a40e8c4a24a84aa0047dd9e5074c1c686db1a2c64e18105cc964055d145a4c8922445510723d80e5e35c0c642db8a4424b88461d9866215704520cf820204081
  | 63 => 0x1f3e3ef54945eeccba144c4086edd10d58d54343444eb2084021076bd2ae4c15aac2cad00228a5a2844342a65c948044c146a22e2c1207a7c98a6474804262889a7464408165d5960205494144d00234442104c1500244348042e2c98a020440802050024c1480402050020204081
  | 65 => 0x204040fd5be20f530c6ced2ba10e52380c2ddb636d588466cc89708c553024bd4ae3a2512c7cad82a5ca5c882c0c6267495c24381d6220485fa02a7c586127439c6a6d0825e48998225c1963e55884304d7922e45e902c0c70e020530c0c2d0823a25c88381c58602058842c0d0820204081
  | 67 => 0x21424304b4064fd43e16f49bc32eda3a28e43384edd23656d5d345ccdfb234c43b014bd9ae06b502c6aac42a24a5f286e9cf263a95b242e8c12282856201a7d31e4a7461c0a6d89a7664718465e0162055c94784d4920844a90123cc0e3e34e0c7a2d78a1e25508601dc0636148845a0d1020204081
  | 69 => 0x2244450cb162305bc016b1dbe56f53147ceccba504dab880dd02970d42348244eb23ec46905ebd18228985ac7aac28e40a49a82034a263894123048e1a2582d4a0627c38a647529c528041a7464d080204b16141d314504d91d82446901c1428e2035a04582c38a1068d08141d1821c15a0402051820204081
  | 71 => 0x234647157c46b0c74277045407cfdfbe0ef5d3c82ede3a0ae5a383edccb686d5c344eccdb23ac52b088bc8ae3cb4aac4cacb2a34a4828669d5a660941248a8cba23884a206e7d69e627509c646d49a6c64198445d51658550141e4c2125c45410263e10e163430c1a2e00a10244887a1c6067214904300d2020204081
  | 73 => 0x2448491cc462514ec4190da42130444066fdabe0cf4e3c34ed13a52e4f3808dcbb67cd61347ecc9b206c51b01cbcdae1ab42ac22ad42a72a55281e9cca604963a4608dd223e84820427dc1e8875e1c5c6dd9a4c663186c5c5160e54594644e29256450104e3d78e5a3618c282cb0a82260082a1de865815b84620d2820204081
  | 75 => 0x254a4b258b1711dd8e7c5d044390dd1668351403eb8bbe20f49841cecb3a084e3b8522c3ab22d46b46a4530262c5e9010bcfae5e20eac0eadd8e16a5788683412692964a5561e022522e2205c7d302587619c8088d1a02057887c5dd16561c984084d71f6a45e900205d8e6834984522d3028671788561d302020498402053020204081
  | 77 => 0x264c4d2d9ca2725748811db0a61148c42f0c68641063c078254be30f44bc5eec23a64e4e883e1453620d543494cdcb23c4a2b076be42e18b5d0456ac6867ca5a28049e5a632947a43e15122340e0a00a7c91e1075d04286c19a4a65e98865d382340cd94924cf128845a90483d3820c3568c0205b0a7824e8802046863e15d04340d3820204081
  | 79 => 0x274e4f34d4c772dfca1b256c88b1d1c68f155c45d0c3427d04ac094fe0be72f5b3c96ec7ba7ae4c382edde3606d53343ecd8b264c4e304abe1ae90b44ac88ad02a36a41289a9da265e945a48c8c3a21885520667ce9e3c7581c526e61a2665c186e5c9168054214324cb121c44290743c88e923508c482c40a5824508441e1062014a046a0d4020204081
  | 81 => 0x2850513da9a293484c1a64bca1526388111cb46945dc44690e3160b049c0741c8be08f669416ec3ba804e23838dd48234d61b47c457b256c661064bd2ae82151ac62ace8e04a67a832350265c95e84588cfa2762d320447e48a1c75b9c0205a9a1a66388945e316741e694804d4827c466108214e8e3235e84762e48a0206388741d4828215e8402054820204081
  | 83 => 0x29525345bd07d3d0ce8b363cc3f2d74a75247c8991d9c69b145c4730d3c22f058403afe7be62f493c4cee4ba86e55b8a0dca365ed44348ccc2b27ac60306abe52e30b48ac70ac12aa2a4da8849dda61294f24268cb229c846a0967d21e7e7419c506c81a1465698825d1160855b14464de125844d10903c30e403438c882cc8a4a25a08181c7066414a84380d5020204081
  | 85 => 0x2a54554ce522b448101d3c64e6b3614c1081b4a0f246c80d1e78e8b16004430e642903424036fd83e5cf670c62ecb3a06e54b83e2e5369ad4934720df9b76c5f304cbdeae2624eac04ae9aa70a5008309d7a62e94d24921d5828684420167e386587691c7e6d21a74593984a5dd16a256004124da120204810720e78e903670c3e2d5822625008921e3860206004720d5820204081
  | 87 => 0x2b565754e1c834da521ce1f50993e69a35367cc0e64a4a3f24bb54d1d7466a5d0441b0c216a7051405eca83e14f651476ed6026e4c73826dd92f2ed693452457b220c589064be32e04b012caaadc0e22a52a886363a650948a90a8e022102e220927de8a0204e1c8e9a69a0e645886a5c216321e5146e4c2a352458904615c0e8634b04102de8a8880588321d6024614b0402056020204081
  | 89 => 0x2c58595ddd62d563d4954d35217467d0a13c44e4b354cc272e9ca6526248a91c7465116444090dd427f0504082fdc3e6cf573cacee13a32e5f3844ddeb654d46340ece4b228c46b048bde2e04b6bac3aadaaa98a62a8209e9269a957a4388dba236860202e7c19e567519c426cc1a7264d183e5ea962255894964c2922a453900c3e30e6035a0ca22c48a1426708661c78624161843c0d6820204081
  | 91 => 0x2d5a5b64f58895c9561f5530c454c55213450d06b3e606742c34c232c84a0b261c8651e90a7d16bc4910d4429216040a2262be06f563c6cec5ba10e5c8860dddb69ed4b8432ce3b25251bb03ebc12eb2b5e2c48ae60628a61287a0c62640955a492169a2a0852a05e7ec1e2c74b84366d7026664998085ce967a0d494304eb129646510aa3d702020530c742e90aa225c8802066069214b847a0d7020204081
  | 93 => 0x2e5c5d6debd2f652d89a75ad6755451c834e652aae9950933e21a3b3694c866564a9f24b374d1c246b25cd44330db96a70484044d17827af471452eeaba624c2b82cdc9b1acd5134164683226c601004bedaeb6ba52c1aaca0e76a43a856363a6b0946ab108da22222d0200204e0a9a7451c0ea221a8665188b25db96501c714624ec2516460107014a0e5636304222ce0a6889188501d782701630402057820204081
  | 95 => 0x2f5e5f75fdc8f6d2929f64dd8a75cad638462d4af4e4d27b44310b33e1ce7534c041c884caa5250c8b71d10ea9143c49d0d2422c358c0b8fcbbea2f440c3aee6ba400dc38342d63668d5ab452cdd9d80c4130babcfae9425b2c54ad5aa66a46084e9d8022496124881c72290841a05c7c806767489cb06c59a08602187c5c696ac54c0402052923844310400d10e2c3440c342d8029424608881c8060204c04400d8020204081
  | 97 => 0x3060617d05e3175d5c216e9da19655d83b5d6561156954b54ea520d45cd08d3d9ce7f35e4c2d2ddca0924fc8531e7c65b14544550ccc207057c09afd23e46f663c94eee3aa0e4d383cdc4b616d4e349ccd0b204c6fb080bc9ae8ab6b2cb0ae1aa8ea48a80a9cba62a95f247a8ca226486f20907db9eae75a1c246dc1a8466e984c5e5964a551145c4cd925046d901a3c38e1e36c8c6a2e20a6c26a881c1e8864e16484820d8820204081
  | 99 => 0x316263860a0957e7de207c75c4b6c50ab365f0852753560f5571c894e0520a50d50bd3e81aaa1d5cc0866fca2725f086b1dd46705e9c4450d9024106940aa1c43e1af42945eee33a924cbb828151918ed54344644132c2c4f9076bce2e2814c8498aee0e3aa5a287a36b26b694c84228e1a202060a0207c50a527571cb83a81a0865f08705d902aa1c294924d9024644f902816e0e7a34c84020450a0205f08aa1d9022814c8402059020204081
  | 101 => 0x3264658e1e23384a60a97e45e7f75c5c156dbda5564fd8495e556a556fd4394ead20b44c509d3e7ce2b3424c852eb4a2526f484b1c6c65315a44c50e5c21d04f40bafd63e6af503c18edb3a4ee6e38b4ddd367ad623404cf1b242c543056bc5ae12b5f2c5eaecaa8aa5828729c4268e96ba4348c1a26285e20b07e01e0e7699c1e6d19ac2668182c5cb969a57014204e4920c44990363e08e8c35d8c5c2ed8a5a253083a1c886a216604440d9820204081
  | 103 => 0x336667951649b8d4e22385660b57e85e9174e5c796efda2d658585b5c35651560d4494d8d21d46f503d3e34ec735ecc172e3ca3126ec8951e7460715944290e042a90614024fc2be98f6dbc0eec83a5ee57381edcab646d4134cace232a4c6c3072bdc2eaeb702c18acdaac4a6aa84a9c9a64e969a46a8f2223284ea0147e79e4076e1c546c21a4266498125ec966c561944c4df92c245d106e3e88e103558c962cf8a2e24688761eb067c14d048a0da020204081
  | 105 => 0x3468699d12235954a92310e9d1b84ba0bc4c9de7a7c45cc23708d77652d83a745d688467847d4e4d2a6f9710093f29aac2e64cbc4d64aa526cbb8f1da82405c8c4750d596c236040b8229be3ef6784b2ee1babc4ee08ac2c13504d73b48845e9f56597104cbc82e884652c2cada8252a6e08c2357a6b09532f0205122ac2cba07a7da823a7678494b329aca6ae08405d5960206784bc4d4a988457100205a82c236784ac2da825e9ae080205a8202067840205a820204081
  | 107 => 0x356a6ba63e8a19e066b395ee4518efe24186260c57e55ea975cdc296d65acb656d8215dc564556ed4634e6d24b473d0553ddcea5362cc152ef4a2d25bc8d11cd469917044110de42390734022fc9bec8f613c9cecc3ab8e6b3890dc136d2d51b42acc7b2a6c4eb052bc3aeb0b6d2c0aae7aa5ea71a8169cfa6a2941a4688eaa21a870a04c7cc9e607609c086e31a3c65d181c5e4966656d947c4c3127e46b90643cb8e423448c4e2e58a18261885c1c9065614d84480db020204081
  | 109 => 0x366c6dad26a37a6be8259cfe68994664c58f1e213861e08d7cede457505c0d6eb5a63669d8d15ed567755ed4b14c25247447d08b3c3ce23350cc212ce4a0725ac8571efc69f172c4c10d34269057405afd9bea8f4a3caaed7ba58e52b804df5b690d60b47cccc32b2c4cb074be02e7eb5cac8eac6aa10a4f281c9e1267097524a28eea29886e20cc7d41ebc7651cd26ca9a6065918265c2963455e142e4f3929a46590a03d38e543720c142c58ac2254889c1ed862c16904920db820204081
  | 111 => 0x376e6fb64c9a7acb6ab88efe8c39d8a217945645d188e2cf85da0d17c6de567d1dc7b6dd430b669582e763d6815421cd74ec52ab02250693d79a7d349cc5065c029326dbdad1d7463a5e844750f5165306ac086ea6beb6f591440ee1ba984c138dadf6b758d67b4c444a3244c439034be32e9ed1aac3eac40e82a4ca8bc353260205131b88d8a2ca2dda0567f20a2e7421c8cb979a50647083a5f516201d914984cfabc444390b21440ebc34e04ca2f20a32a0708201dc02b214e040205c020204081
  | 113 => 0x387071be5ee39b56ecbdac86a1da4ce89f9d4e65f94d64118c7e20f86ee08b7f5dec1755dc9b6db5aa1644d81b5d7560956554814d9d27946cd0cf3e3ceb735d4cdd2ea4a61245c89d1cac6bf142c4370c64251069c07afcfbe7ef68bc2eee63a04e77b84aded3640d5934a4cda323cc64b0cabeb2ed8b492cb8ad1aacca60a83a9c1a66e94b24548c5223085aa07c7d89e4e7769c866f21ad065098765d2168c548940c4d6122847510c43f48eae3610c902d10ab027188c21c9868816a844c0dc820204081
  | 115 => 0x397273c5370adbe21627b696c57ad9ea1656f68879dae653975ab9f8cde2a784360da4f45e5f74e84b76d012a9648d89d5f7d6b046cd4c34f6528f45210c73ebce0735c4ce09874a6924448a31e50e9a0cb44cf0dec27c344c054fc6be84f580c4eec13ae2e66382a2d8b6ccd64b4d4cc3a16cc4630babdd02802512cd6adfaacaa6408769f8263894824421d6220e84920347f006087529cc46cf9a4a70c1802062161654e84da4d012b0452109a0e50e7c3580c2a2dd028026408421f0060204e849a0dd020204081
  | 117 => 0x3a7475ce6a63bc6370269596e93b739947aeaead68d608339cfa2bf95be4402e86299845a0cb7dede447c75c861e90a8f64258e2769d6d55571cad4c552205b150513dd824d370ccce6624adb25608b31f846705e5440f0c8165e16040861c8bebcf549404ef9ba4a4cbb8c8dd2936ad6c047c4773256c4b100abce2e5e1442c62aee0e28a67a802066a62696c04d68cfa2402c5a0447e90ae27571c2c41d82ce65608705c816861d4944a4dd827c44b105e16e0e0206c04402e90a0205608861dd825e16c040205d820204081
  | 119 => 0x3b7677d67f4b3ceff2c7c6190d1be16ed7b5b6cdbae06a103f7e8699ca064394ce4e38f01f3784fe0e57c9de4174b5c6e354dae764bd8355c956301450c994d6d29145ed0e93cece822e9cc932d2ca97268c8731c60a8b14f04210f74217075406a2583ea0f413ceaed3ba8ee47881adf63612d73b4500d9320a61f304cbd62ea4b572c48aca06b4a41a8749d7a694955a43015e02ca86ea0c07c21e9c74f04c26eb9ac864298b05ee16500c314bc4eb120206190103de026e3450c822c60a6a247880204a063014f04500de020204081
  | 121 => 0x3c7879dd4763dd4c7429ce2f21fc6f7019bf68a15b6eecbfac46a89a60685f9e3660d94be43624ae20b84ee0d77f85ed974cdc096d3da4567508415d356a956ad4474cfd20745dd0913d6ce681d5cc8f2c94a7f267c8971f346e5174c4710f2866d0744092fd4be04f7bbca0ed83a22e61b8c2160b620d43b426cd73254c5d30cebd92e9cb6d8498ad8aa7ca7b28b49eb2648952a4a68eca2a20eba0a47fa9ec07469c126c71ab867a18c85de82c457994664e5127245a90e23cd0e383778c020768a3627508681f286c216d84a20de820204081
  | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def orbitPairs : Nat → Nat → List Nat
  | 2 => fun d => match d with
    | 0 => [0,24]
    | 1 => [8,16]
    | _ => []
  | 3 => fun d => match d with
    | 0 => [0,40,56]
    | 1 => [16,48]
    | _ => []
  | 4 => fun d => match d with
    | 0 => [0,56,80,104]
    | 1 => [24,96]
    | 2 => [16,64]
    | _ => []
  | 5 => fun d => match d with
    | 0 => [0,72,104,136,168]
    | 1 => [32,160]
    | _ => []
  | 6 => fun d => match d with
    | 0 => [0,88,128,168,208,248]
    | 1 => [40,91,137,186,233,240,251,257,266,273,283]
    | 2 => [32,89,192,249]
    | 3 => [24,90,144,250]
    | _ => []
  | 7 => fun d => match d with
    | 0 => [0,104,152,200,248,296,344]
    | 1 => [48,336]
    | _ => []
  | 8 => fun d => match d with
    | 0 => [0,120,176,232,288,344,400,456]
    | 1 => [56,369,425,448]
    | 2 => [48,249,384,473]
    | 4 => [32,256]
    | _ => []
  | 9 => fun d => match d with
    | 0 => [0,136,200,264,328,392,456,520,584]
    | 1 => [64,345,537,576]
    | 3 => [48,432]
    | _ => []
  | 10 => fun d => match d with
    | 0 => [0,152,224,296,368,440,512,584,656,728]
    | 1 => [72,305,537,609,665,720]
    | 2 => [64,633,640,777]
    | 5 => [40,400]
    | _ => []
  | 11 => fun d => match d with
    | 0 => [0,168,248,328,408,488,568,648,728,808,888]
    | 1 => [80,880]
    | _ => []
  | 12 => fun d => match d with
    | 0 => [0,184,272,360,448,536,624,712,800,888,976,1064]
    | 1 => [88,275,554,737,825,906,979,1056]
    | 2 => [80,179,275,371,465,563,658,755,849,947,960,971,979,987,993,1003,1010,1019,1025,1035,1043,1051,1139]
    | 3 => [72,275,762,864,979,1114]
    | 4 => [64,273,569,768,977,1097]
    | 6 => [48,274,576,978]
    | _ => []
  | 13 => fun d => match d with
    | 0 => [0,200,296,392,488,584,680,776,872,968,1064,1160,1256]
    | 1 => [96,1248]
    | _ => []
  | 14 => fun d => match d with
    | 0 => [0,216,320,424,528,632,736,840,944,1048,1152,1256,1360,1464]
    | 1 => [104,537,969,1073,1265,1456]
    | 2 => [96,1097,1305,1344]
    | 7 => [56,784]
    | _ => []
  | 15 => fun d => match d with
    | 0 => [0,232,344,456,568,680,792,904,1016,1128,1240,1352,1464,1576,1688]
    | 1 => [112,809,1369,1680]
    | 3 => [96,1065,1440,1625]
    | 5 => [80,1200]
    | _ => []
  | 16 => fun d => match d with
    | 0 => [0,248,368,488,608,728,848,968,1088,1208,1328,1448,1568,1688,1808,1928]
    | 1 => [120,1233,1353,1920]
    | 2 => [112,745,1377,1617,1705,1792]
    | 4 => [96,881,1536,1841]
    | 8 => [64,1024]
    | _ => []
  | 17 => fun d => match d with
    | 0 => [0,264,392,520,648,776,904,1032,1160,1288,1416,1544,1672,1800,1928,2056,2184]
    | 1 => [128,2176]
    | _ => []
  | 18 => fun d => match d with
    | 0 => [0,280,416,552,688,824,960,1096,1232,1368,1504,1640,1776,1912,2048,2184,2320,2456]
    | 1 => [136,555,833,1114,1529,1665,1930,2057,2187,2448]
    | 2 => [128,555,1266,1689,1961,2082,2187,2304]
    | 3 => [120,267,411,555,699,843,985,1131,1275,1418,1563,1707,1849,1995,2139,2160,2171,2179,2187,2195,2203,2209,2219,2227,2234,2243,2251,2257,2267,2275,2283,2291,2299,2427,2571]
    | 6 => [96,553,1728,2185]
    | 9 => [72,554,1296,2186]
    | _ => []
  | 19 => fun d => match d with
    | 0 => [0,296,440,584,728,872,1016,1160,1304,1448,1592,1736,1880,2024,2168,2312,2456,2600,2744]
    | 1 => [144,2736]
    | _ => []
  | 20 => fun d => match d with
    | 0 => [0,312,464,616,768,920,1072,1224,1376,1528,1680,1832,1984,2136,2288,2440,2592,2744,2896,3048]
    | 1 => [152,1857,2009,3040]
    | 2 => [144,1089,2033,2337,2609,2880]
    | 4 => [128,1257,2385,2560,2777,2993]
    | 5 => [120,2400]
    | 10 => [80,1600]
    | _ => []
  | 21 => fun d => match d with
    | 0 => [0,328,488,648,808,968,1128,1288,1448,1608,1768,1928,2088,2248,2408,2568,2728,2888,3048,3208,3368]
    | 1 => [160,1465,2585,3360]
    | 3 => [144,1817,2937,3024]
    | 7 => [112,2352]
    | _ => []
  | 22 => fun d => match d with
    | 0 => [0,344,512,680,848,1016,1184,1352,1520,1688,1856,2024,2192,2360,2528,2696,2864,3032,3200,3368,3536,3704]
    | 1 => [168,1193,2217,2385,3041,3696]
    | 2 => [160,2409,2745,3520]
    | 11 => [88,1936]
    | _ => []
  | 23 => fun d => match d with
    | 0 => [0,360,536,712,888,1064,1240,1416,1592,1768,1944,2120,2296,2472,2648,2824,3000,3176,3352,3528,3704,3880,4056]
    | 1 => [176,4048]
    | _ => []
  | 24 => fun d => match d with
    | 0 => [0,376,560,744,928,1112,1296,1480,1664,1848,2032,2216,2400,2584,2768,2952,3136,3320,3504,3688,3872,4056,4240,4424]
    | 1 => [184,931,1866,2609,2793,3338,3875,4416]
    | 2 => [176,931,1497,2066,2817,3185,3538,3705,3875,4224]
    | 3 => [168,931,2266,3025,3577,3738,3875,4032]
    | 4 => [160,355,547,739,931,1123,1315,1507,1697,1891,2083,2275,2466,2659,2851,3043,3233,3427,3619,3811,3840,3851,3859,3867,3875,3883,3891,3899,3905,3915,3923,3931,3938,3947,3955,3963,3969,3979,3987,3995,4003,4011,4019,4027,4195,4387,4579]
    | 6 => [144,931,1897,2866,3456,3875,4105,4338]
    | 8 => [128,929,2097,3072,3873,4305]
    | 12 => [96,930,2304,3874]
    | _ => []
  | 25 => fun d => match d with
    | 0 => [0,392,584,776,968,1160,1352,1544,1736,1928,2120,2312,2504,2696,2888,3080,3272,3464,3656,3848,4040,4232,4424,4616,4808]
    | 1 => [192,4800]
    | 5 => [160,4000]
    | _ => []
  | 26 => fun d => match d with
    | 0 => [0,408,608,808,1008,1208,1408,1608,1808,2008,2208,2408,2608,2808,3008,3208,3408,3608,3808,4008,4208,4408,4608,4808,5008,5208]
    | 1 => [200,1617,3033,3233,4217,5200]
    | 2 => [192,3257,3657,4992]
    | 13 => [104,2704]
    | _ => []
  | 27 => fun d => match d with
    | 0 => [0,424,632,840,1048,1256,1464,1672,1880,2088,2296,2504,2712,2920,3128,3336,3544,3752,3960,4168,4376,4584,4792,5000,5208,5416,5624]
    | 1 => [208,2313,4185,5616]
    | 3 => [192,2761,4633,5184]
    | 9 => [144,3888]
    | _ => []
  | 28 => fun d => match d with
    | 0 => [0,440,656,872,1088,1304,1520,1736,1952,2168,2384,2600,2816,3032,3248,3464,3680,3896,4112,4328,4544,4760,4976,5192,5408,5624,5840,6056]
    | 1 => [216,3489,3705,6048]
    | 2 => [208,1969,3729,4161,4993,5824]
    | 4 => [192,2201,4209,5073,5225,5376]
    | 7 => [168,4704]
    | 14 => [112,3136]
    | _ => []
  | 29 => fun d => match d with
    | 0 => [0,456,680,904,1128,1352,1576,1800,2024,2248,2472,2696,2920,3144,3368,3592,3816,4040,4264,4488,4712,4936,5160,5384,5608,5832,6056,6280,6504]
    | 1 => [224,6496]
    | _ => []
  | 30 => fun d => match d with
    | 0 => [0,472,704,936,1168,1400,1632,1864,2096,2328,2560,2792,3024,3256,3488,3720,3952,4184,4416,4648,4880,5112,5344,5576,5808,6040,6272,6504,6736,6968]
    | 1 => [232,1403,2105,2810,3977,4209,5130,5585,6043,6960]
    | 2 => [224,935,1403,3058,3535,4233,4697,5159,5378,6043,6271,6720]
    | 3 => [216,695,1403,2353,3306,4023,4489,5185,5415,5626,5833,6043,6263,6480]
    | 5 => [200,443,683,923,1163,1403,1643,1883,2123,2363,2601,2843,3083,3323,3563,3802,4043,4283,4523,4763,5001,5243,5483,5723,5963,6000,6011,6019,6027,6035,6043,6051,6059,6067,6075,6081,6091,6099,6107,6115,6122,6131,6139,6147,6155,6161,6171,6179,6187,6195,6203,6211,6219,6227,6235,6443,6683,6923,7163]
    | 6 => [192,1403,4050,5257,5760,6043,6370,6649]
    | 10 => [160,1401,4800,6041]
    | 15 => [120,1402,3600,6042]
    | _ => []
  | 31 => fun d => match d with
    | 0 => [0,488,728,968,1208,1448,1688,1928,2168,2408,2648,2888,3128,3368,3608,3848,4088,4328,4568,4808,5048,5288,5528,5768,6008,6248,6488,6728,6968,7208,7448]
    | 1 => [240,7440]
    | _ => []
  | 32 => fun d => match d with
    | 0 => [0,504,752,1000,1248,1496,1744,1992,2240,2488,2736,2984,3232,3480,3728,3976,4224,4472,4720,4968,5216,5464,5712,5960,6208,6456,6704,6952,7200,7448,7696,7944]
    | 1 => [248,4497,4745,7936]
    | 2 => [240,2505,4769,5265,6473,7680]
    | 4 => [224,2769,5313,6305,6737,7168]
    | 8 => [192,3297,6144,7265]
    | 16 => [128,4096]
    | _ => []
  | 33 => fun d => match d with
    | 0 => [0,520,776,1032,1288,1544,1800,2056,2312,2568,2824,3080,3336,3592,3848,4104,4360,4616,4872,5128,5384,5640,5896,6152,6408,6664,6920,7176,7432,7688,7944,8200,8456]
    | 1 => [256,3353,6169,8448]
    | 3 => [240,3897,6713,7920]
    | 11 => [176,5808]
    | _ => []
  | 34 => fun d => match d with
    | 0 => [0,536,800,1064,1328,1592,1856,2120,2384,2648,2912,3176,3440,3704,3968,4232,4496,4760,5024,5288,5552,5816,6080,6344,6608,6872,7136,7400,7664,7928,8192,8456,8720,8984]
    | 1 => [264,2657,5049,5313,7145,8976]
    | 2 => [256,5337,5865,8704]
    | 17 => [136,4624]
    | _ => []
  | 35 => fun d => match d with
    | 0 => [0,552,824,1096,1368,1640,1912,2184,2456,2728,3000,3272,3544,3816,4088,4360,4632,4904,5176,5448,5720,5992,6264,6536,6808,7080,7352,7624,7896,8168,8440,8712,8984,9256,9528]
    | 1 => [272,9520]
    | 5 => [240,8400]
    | 7 => [224,7840]
    | _ => []
  | 36 => fun d => match d with
    | 0 => [0,568,848,1128,1408,1688,1968,2248,2528,2808,3088,3368,3648,3928,4208,4488,4768,5048,5328,5608,5888,6168,6448,6728,7008,7288,7568,7848,8128,8408,8688,8968,9248,9528,9808,10088]
    | 1 => [280,1971,3946,5633,5913,7306,8691,10080]
    | 2 => [272,1971,3105,4242,5937,6497,7602,8145,8691,9792]
    | 3 => [264,1971,4538,6241,7081,7898,8691,9504]
    | 4 => [256,1971,3401,4834,6545,7665,8194,8441,8691,9216]
    | 6 => [240,531,819,1107,1395,1683,1971,2259,2547,2835,3123,3411,3697,3987,4275,4563,4851,5139,5426,5715,6003,6291,6579,6867,7153,7443,7731,8019,8307,8595,8640,8651,8659,8667,8675,8683,8691,8699,8707,8715,8723,8731,8737,8747,8755,8763,8771,8779,8786,8795,8803,8811,8819,8827,8833,8843,8851,8859,8867,8875,8883,8891,8899,8907,8915,8923,9171,9459,9747,10035,10323]
    | 9 => [216,1971,6314,7776,8691,9674]
    | 12 => [192,1969,4585,6912,8689,9625]
    | 18 => [144,1970,5184,8690]
    | _ => []
  | 37 => fun d => match d with
    | 0 => [0,584,872,1160,1448,1736,2024,2312,2600,2888,3176,3464,3752,4040,4328,4616,4904,5192,5480,5768,6056,6344,6632,6920,7208,7496,7784,8072,8360,8648,8936,9224,9512,9800,10088,10376,10664]
    | 1 => [288,10656]
    | _ => []
  | 38 => fun d => match d with
    | 0 => [0,600,896,1192,1488,1784,2080,2376,2672,2968,3264,3560,3856,4152,4448,4744,5040,5336,5632,5928,6224,6520,6816,7112,7408,7704,8000,8296,8592,8888,9184,9480,9776,10072,10368,10664,10960,11256]
    | 1 => [296,3273,6249,6545,8897,11248]
    | 2 => [288,6569,7161,10944]
    | 19 => [152,5776]
    | _ => []
  | 39 => fun d => match d with
    | 0 => [0,616,920,1224,1528,1832,2136,2440,2744,3048,3352,3656,3960,4264,4568,4872,5176,5480,5784,6088,6392,6696,7000,7304,7608,7912,8216,8520,8824,9128,9432,9736,10040,10344,10648,10952,11256,11560,11864]
    | 1 => [304,4585,8537,11856]
    | 3 => [288,5225,9177,11232]
    | 13 => [208,8112]
    | _ => []
  | 40 => fun d => match d with
    | 0 => [0,632,944,1256,1568,1880,2192,2504,2816,3128,3440,3752,4064,4376,4688,5000,5312,5624,5936,6248,6560,6872,7184,7496,7808,8120,8432,8744,9056,9368,9680,9992,10304,10616,10928,11240,11552,11864,12176,12488]
    | 1 => [312,6897,7209,12480]
    | 2 => [304,3769,7233,7857,10009,12160]
    | 4 => [288,4097,7905,9153,10337,11520]
    | 5 => [280,8241,9801,11200]
    | 8 => [256,4753,9249,10240,10993,11745]
    | 10 => [240,5081,9600,11321]
    | 20 => [160,6400]
    | _ => []
  | 41 => fun d => match d with
    | 0 => [0,648,968,1288,1608,1928,2248,2568,2888,3208,3528,3848,4168,4488,4808,5128,5448,5768,6088,6408,6728,7048,7368,7688,8008,8328,8648,8968,9288,9608,9928,10248,10568,10888,11208,11528,11848,12168,12488,12808,13128]
    | 1 => [320,13120]
    | _ => []
  | 42 => fun d => match d with
    | 0 => [0,664,992,1320,1648,1976,2304,2632,2960,3288,3616,3944,4272,4600,4928,5256,5584,5912,6240,6568,6896,7224,7552,7880,8208,8536,8864,9192,9520,9848,10176,10504,10832,11160,11488,11816,12144,12472,12800,13128,13456,13784]
    | 1 => [328,2635,3953,5274,7577,7905,9866,10841,11819,13776]
    | 2 => [320,2635,5618,7929,8585,10210,11819,13440]
    | 3 => [312,2635,4297,5962,8281,9265,10554,11185,11819,13104]
    | 6 => [288,2635,6994,9337,11305,11586,11819,12096]
    | 7 => [280,619,955,1291,1627,1963,2299,2635,2971,3307,3643,3979,4315,4651,4985,5323,5659,5995,6331,6667,7003,7338,7675,8011,8347,8683,9019,9355,9689,10027,10363,10699,11035,11371,11707,11760,11771,11779,11787,11795,11803,11811,11819,11827,11835,11843,11851,11859,11867,11873,11883,11891,11899,11907,11915,11923,11930,11939,11947,11955,11963,11971,11979,11985,11995,12003,12011,12019,12027,12035,12043,12051,12059,12067,12075,12083,12091,12379,12715,13051,13387,13723,14059]
    | 14 => [224,2633,9408,11817]
    | 21 => [168,2634,7056,11818]
    | _ => []
  | 43 => fun d => match d with
    | 0 => [0,680,1016,1352,1688,2024,2360,2696,3032,3368,3704,4040,4376,4712,5048,5384,5720,6056,6392,6728,7064,7400,7736,8072,8408,8744,9080,9416,9752,10088,10424,10760,11096,11432,11768,12104,12440,12776,13112,13448,13784,14120,14456]
    | 1 => [336,14448]
    | _ => []
  | 44 => fun d => match d with
    | 0 => [0,696,1040,1384,1728,2072,2416,2760,3104,3448,3792,4136,4480,4824,5168,5512,5856,6200,6544,6888,7232,7576,7920,8264,8608,8952,9296,9640,9984,10328,10672,11016,11360,11704,12048,12392,12736,13080,13424,13768,14112,14456,14800,15144]
    | 1 => [344,8289,8633,15136]
    | 2 => [336,4497,8657,9345,12065,14784]
    | 4 => [320,4857,9393,10769,12425,14080]
    | 11 => [264,11616]
    | 22 => [176,7744]
    | _ => []
  | 45 => fun d => match d with
    | 0 => [0,712,1064,1416,1768,2120,2472,2824,3176,3528,3880,4232,4584,4936,5288,5640,5992,6344,6696,7048,7400,7752,8104,8456,8808,9160,9512,9864,10216,10568,10920,11272,11624,11976,12328,12680,13032,13384,13736,14088,14440,14792,15144,15496,15848]
    | 1 => [352,6009,11289,15840]
    | 3 => [336,6745,12025,15120]
    | 5 => [320,7481,12761,14400]
    | 9 => [288,8953,12960,14233]
    | 15 => [240,10800]
    | _ => []
  | 46 => fun d => match d with
    | 0 => [0,728,1088,1448,1808,2168,2528,2888,3248,3608,3968,4328,4688,5048,5408,5768,6128,6488,6848,7208,7568,7928,8288,8648,9008,9368,9728,10088,10448,10808,11168,11528,11888,12248,12608,12968,13328,13688,14048,14408,14768,15128,15488,15848,16208,16568]
    | 1 => [360,4697,9033,9393,12977,16560]
    | 2 => [352,9417,10137,16192]
    | 23 => [184,8464]
    | _ => []
  | 47 => fun d => match d with
    | 0 => [0,744,1112,1480,1848,2216,2584,2952,3320,3688,4056,4424,4792,5160,5528,5896,6264,6632,7000,7368,7736,8104,8472,8840,9208,9576,9944,10312,10680,11048,11416,11784,12152,12520,12888,13256,13624,13992,14360,14728,15096,15464,15832,16200,16568,16936,17304]
    | 1 => [368,17296]
    | _ => []
  | 48 => fun d => match d with
    | 0 => [0,760,1136,1512,1888,2264,2640,3016,3392,3768,4144,4520,4896,5272,5648,6024,6400,6776,7152,7528,7904,8280,8656,9032,9408,9784,10160,10536,10912,11288,11664,12040,12416,12792,13168,13544,13920,14296,14672,15048,15424,15800,16176,16552,16928,17304,17680,18056]
    | 1 => [376,3395,6794,9809,10185,12810,15427,18048]
    | 2 => [368,3395,5289,7186,10209,10961,13202,14313,15427,17664]
    | 3 => [360,3395,7578,10609,11737,13594,15427,17280]
    | 4 => [352,3395,5681,7970,11009,12513,13986,14705,15427,16896]
    | 6 => [336,3395,6073,8754,11809,14065,14770,15097,15427,16128]
    | 8 => [320,707,1091,1475,1859,2243,2627,3011,3395,3779,4163,4547,4931,5315,5699,6083,6465,6851,7235,7619,8003,8387,8771,9155,9538,9923,10307,10691,11075,11459,11843,12227,12609,12995,13379,13763,14147,14531,14915,15299,15360,15371,15379,15387,15395,15403,15411,15419,15427,15435,15443,15451,15459,15467,15475,15483,15489,15499,15507,15515,15523,15531,15539,15547,15554,15563,15571,15579,15587,15595,15603,15611,15617,15627,15635,15643,15651,15659,15667,15675,15683,15691,15699,15707,15715,15723,15731,15739,16067,16451,16835,17219,17603,17987,18371]
    | 12 => [288,3395,7249,11106,13824,15427,16273,17122]
    | 16 => [256,3393,8033,12288,15425,17057]
    | 24 => [192,3394,9216,15426]
    | _ => []
  | 49 => fun d => match d with
    | 0 => [0,776,1160,1544,1928,2312,2696,3080,3464,3848,4232,4616,5000,5384,5768,6152,6536,6920,7304,7688,8072,8456,8840,9224,9608,9992,10376,10760,11144,11528,11912,12296,12680,13064,13448,13832,14216,14600,14984,15368,15752,16136,16520,16904,17288,17672,18056,18440,18824]
    | 1 => [384,18816]
    | 7 => [336,16464]
    | _ => []
  | 50 => fun d => match d with
    | 0 => [0,792,1184,1576,1968,2360,2752,3144,3536,3928,4320,4712,5104,5496,5888,6280,6672,7064,7456,7848,8240,8632,9024,9416,9808,10200,10592,10984,11376,11768,12160,12552,12944,13336,13728,14120,14512,14904,15296,15688,16080,16472,16864,17256,17648,18040,18432,18824,19216,19608]
    | 1 => [392,5505,10617,11009,15305,19600]
    | 2 => [384,11033,11817,19200]
    | 5 => [360,6321,12281,14241,16121,18000]
    | 10 => [320,14361,16000,18281]
    | 25 => [200,10000]
    | _ => []
  | 51 => fun d => match d with
    | 0 => [0,808,1208,1608,2008,2408,2808,3208,3608,4008,4408,4808,5208,5608,6008,6408,6808,7208,7608,8008,8408,8808,9208,9608,10008,10408,10808,11208,11608,12008,12408,12808,13208,13608,14008,14408,14808,15208,15608,16008,16408,16808,17208,17608,18008,18408,18808,19208,19608,20008,20408]
    | 1 => [400,7625,14425,20400]
    | 3 => [384,8457,15257,19584]
    | 17 => [272,13872]
    | _ => []
  | 52 => fun d => match d with
    | 0 => [0,824,1232,1640,2048,2456,2864,3272,3680,4088,4496,4904,5312,5720,6128,6536,6944,7352,7760,8168,8576,8984,9392,9800,10208,10616,11024,11432,11840,12248,12656,13064,13472,13880,14288,14696,15104,15512,15920,16328,16736,17144,17552,17960,18368,18776,19184,19592,20000,20408,20816,21224]
    | 1 => [408,11457,11865,21216]
    | 2 => [400,6145,11889,12705,16753,20800]
    | 4 => [384,6569,12753,14385,17177,19968]
    | 13 => [312,16224]
    | 26 => [208,10816]
    | _ => []
  | 53 => fun d => match d with
    | 0 => [0,840,1256,1672,2088,2504,2920,3336,3752,4168,4584,5000,5416,5832,6248,6664,7080,7496,7912,8328,8744,9160,9576,9992,10408,10824,11240,11656,12072,12488,12904,13320,13736,14152,14568,14984,15400,15816,16232,16648,17064,17480,17896,18312,18728,19144,19560,19976,20392,20808,21224,21640,22056]
    | 1 => [416,22048]
    | _ => []
  | 54 => fun d => match d with
    | 0 => [0,856,1280,1704,2128,2552,2976,3400,3824,4248,4672,5096,5520,5944,6368,6792,7216,7640,8064,8488,8912,9336,9760,10184,10608,11032,11456,11880,12304,12728,13152,13576,14000,14424,14848,15272,15696,16120,16544,16968,17392,17816,18240,18664,19088,19512,19936,20360,20784,21208,21632,22056,22480,22904]
    | 1 => [424,4251,6377,8506,12329,12753,16138,17825,19515,22896]
    | 2 => [416,4251,8946,12777,13625,16578,19515,22464]
    | 3 => [408,4251,6817,9386,13225,14497,17018,18265,19515,22032]
    | 6 => [384,4251,10706,14569,17113,18338,19515,20736]
    | 9 => [360,795,1227,1659,2091,2523,2955,3387,3819,4251,4683,5115,5547,5979,6411,6843,7275,7707,8137,8571,9003,9435,9867,10299,10731,11163,11595,12026,12459,12891,13323,13755,14187,14619,15051,15483,15913,16347,16779,17211,17643,18075,18507,18939,19371,19440,19451,19459,19467,19475,19483,19491,19499,19507,19515,19523,19531,19539,19547,19555,19563,19571,19579,19585,19595,19603,19611,19619,19627,19635,19643,19651,19658,19667,19675,19683,19691,19699,19707,19715,19723,19729,19739,19747,19755,19763,19771,19779,19787,19795,19803,19811,19819,19827,19835,19843,19851,19859,19867,20235,20667,21099,21531,21963,22395,22827,23259]
    | 18 => [288,4249,15552,19513]
    | 27 => [216,4250,11664,19514]
    | _ => []
  | 55 => fun d => match d with
    | 0 => [0,872,1304,1736,2168,2600,3032,3464,3896,4328,4760,5192,5624,6056,6488,6920,7352,7784,8216,8648,9080,9512,9944,10376,10808,11240,11672,12104,12536,12968,13400,13832,14264,14696,15128,15560,15992,16424,16856,17288,17720,18152,18584,19016,19448,19880,20312,20744,21176,21608,22040,22472,22904,23336,23768]
    | 1 => [432,23760]
    | 5 => [400,22000]
    | 11 => [352,19360]
    | _ => []
  | 56 => fun d => match d with
    | 0 => [0,888,1328,1768,2208,2648,3088,3528,3968,4408,4848,5288,5728,6168,6608,7048,7488,7928,8368,8808,9248,9688,10128,10568,11008,11448,11888,12328,12768,13208,13648,14088,14528,14968,15408,15848,16288,16728,17168,17608,18048,18488,18928,19368,19808,20248,20688,21128,21568,22008,22448,22888,23328,23768,24208,24648]
    | 1 => [440,13233,13673,24640]
    | 2 => [432,7065,13697,14577,19385,24192]
    | 4 => [416,7521,14625,16385,19841,23296]
    | 7 => [392,16017,19097,21952]
    | 8 => [384,8433,16481,20001,20753,21504]
    | 14 => [336,9801,18816,22121]
    | 28 => [224,12544]
    | _ => []
  | 57 => fun d => match d with
    | 0 => [0,904,1352,1800,2248,2696,3144,3592,4040,4488,4936,5384,5832,6280,6728,7176,7624,8072,8520,8968,9416,9864,10312,10760,11208,11656,12104,12552,13000,13448,13896,14344,14792,15240,15688,16136,16584,17032,17480,17928,18376,18824,19272,19720,20168,20616,21064,21512,21960,22408,22856,23304,23752,24200,24648,25096,25544]
    | 1 => [448,9433,17945,25536]
    | 3 => [432,10361,18873,24624]
    | 19 => [304,17328]
    | _ => []
  | 58 => fun d => match d with
    | 0 => [0,920,1376,1832,2288,2744,3200,3656,4112,4568,5024,5480,5936,6392,6848,7304,7760,8216,8672,9128,9584,10040,10496,10952,11408,11864,12320,12776,13232,13688,14144,14600,15056,15512,15968,16424,16880,17336,17792,18248,18704,19160,19616,20072,20528,20984,21440,21896,22352,22808,23264,23720,24176,24632,25088,25544,26000,26456]
    | 1 => [456,7313,14169,14625,20537,26448]
    | 2 => [448,14649,15561,25984]
    | 29 => [232,13456]
    | _ => []
  | 59 => fun d => match d with
    | 0 => [0,936,1400,1864,2328,2792,3256,3720,4184,4648,5112,5576,6040,6504,6968,7432,7896,8360,8824,9288,9752,10216,10680,11144,11608,12072,12536,13000,13464,13928,14392,14856,15320,15784,16248,16712,17176,17640,18104,18568,19032,19496,19960,20424,20888,21352,21816,22280,22744,23208,23672,24136,24600,25064,25528,25992,26456,26920,27384]
    | 1 => [464,27376]
    | _ => []
  | 60 => fun d => match d with
    | 0 => [0,952,1424,1896,2368,2840,3312,3784,4256,4728,5200,5672,6144,6616,7088,7560,8032,8504,8976,9448,9920,10392,10864,11336,11808,12280,12752,13224,13696,14168,14640,15112,15584,16056,16528,17000,17472,17944,18416,18888,19360,19832,20304,20776,21248,21720,22192,22664,23136,23608,24080,24552,25024,25496,25968,26440,26912,27384,27856,28328]
    | 1 => [472,5203,10410,15137,15609,19850,24083,28320]
    | 2 => [464,5203,8049,10898,15633,16577,20338,22209,24083,27840]
    | 3 => [456,5203,11386,16129,17545,20826,24083,27360]
    | 4 => [448,3303,5203,8537,11874,13783,16625,18513,20391,21314,22697,24083,25015,26880]
    | 5 => [440,5203,12362,17121,19481,21802,24083,26400]
    | 6 => [432,2343,5203,9025,12850,15719,17617,20449,21383,22290,23185,24083,24999,25920]
    | 10 => [400,883,1363,1843,2323,2803,3283,3763,4243,4723,5203,5683,6163,6643,7123,7603,8083,8563,9043,9523,10001,10483,10963,11443,11923,12403,12883,13363,13843,14323,14802,15283,15763,16243,16723,17203,17683,18163,18643,19123,19601,20083,20563,21043,21523,22003,22483,22963,23443,23923,24000,24011,24019,24027,24035,24043,24051,24059,24067,24075,24083,24091,24099,24107,24115,24123,24131,24139,24147,24155,24161,24171,24179,24187,24195,24203,24211,24219,24227,24235,24242,24251,24259,24267,24275,24283,24291,24299,24307,24315,24321,24331,24339,24347,24355,24363,24371,24379,24387,24395,24403,24411,24419,24427,24435,24443,24451,24459,24467,24475,24883,25363,25843,26323,26803,27283,27763,28243,28723]
    | 12 => [384,5203,10489,15778,20593,23040,24083,24649,25218,26257]
    | 15 => [360,5203,17242,21600,24083,26682]
    | 20 => [320,5201,12441,19200,24081,26601]
    | 30 => [240,5202,14400,24082]
    | _ => []
  | 61 => fun d => match d with
    | 0 => [0,968,1448,1928,2408,2888,3368,3848,4328,4808,5288,5768,6248,6728,7208,7688,8168,8648,9128,9608,10088,10568,11048,11528,12008,12488,12968,13448,13928,14408,14888,15368,15848,16328,16808,17288,17768,18248,18728,19208,19688,20168,20648,21128,21608,22088,22568,23048,23528,24008,24488,24968,25448,25928,26408,26888,27368,27848,28328,28808,29288]
    | 1 => [480,29280]
    | _ => []
  | 63 => fun d => match d with
    | 0 => [0,1000,1496,1992,2488,2984,3480,3976,4472,4968,5464,5960,6456,6952,7448,7944,8440,8936,9432,9928,10424,10920,11416,11912,12408,12904,13400,13896,14392,14888,15384,15880,16376,16872,17368,17864,18360,18856,19352,19848,20344,20840,21336,21832,22328,22824,23320,23816,24312,24808,25304,25800,26296,26792,27288,27784,28280,28776,29272,29768,30264,30760,31256]
    | 1 => [496,11433,21849,31248]
    | 3 => [480,12457,22873,30240]
    | 7 => [448,14505,24921,28224]
    | 9 => [432,15529,25945,27216]
    | 21 => [336,21168]
    | _ => []
  | 65 => fun d => match d with
    | 0 => [0,1032,1544,2056,2568,3080,3592,4104,4616,5128,5640,6152,6664,7176,7688,8200,8712,9224,9736,10248,10760,11272,11784,12296,12808,13320,13832,14344,14856,15368,15880,16392,16904,17416,17928,18440,18952,19464,19976,20488,21000,21512,22024,22536,23048,23560,24072,24584,25096,25608,26120,26632,27144,27656,28168,28680,29192,29704,30216,30728,31240,31752,32264,32776,33288]
    | 1 => [512,33280]
    | 5 => [480,31200]
    | 13 => [416,27040]
    | _ => []
  | 67 => fun d => match d with
    | 0 => [0,1064,1592,2120,2648,3176,3704,4232,4760,5288,5816,6344,6872,7400,7928,8456,8984,9512,10040,10568,11096,11624,12152,12680,13208,13736,14264,14792,15320,15848,16376,16904,17432,17960,18488,19016,19544,20072,20600,21128,21656,22184,22712,23240,23768,24296,24824,25352,25880,26408,26936,27464,27992,28520,29048,29576,30104,30632,31160,31688,32216,32744,33272,33800,34328,34856,35384]
    | 1 => [528,35376]
    | _ => []
  | 69 => fun d => match d with
    | 0 => [0,1096,1640,2184,2728,3272,3816,4360,4904,5448,5992,6536,7080,7624,8168,8712,9256,9800,10344,10888,11432,11976,12520,13064,13608,14152,14696,15240,15784,16328,16872,17416,17960,18504,19048,19592,20136,20680,21224,21768,22312,22856,23400,23944,24488,25032,25576,26120,26664,27208,27752,28296,28840,29384,29928,30472,31016,31560,32104,32648,33192,33736,34280,34824,35368,35912,36456,37000,37544]
    | 1 => [544,13625,26137,37536]
    | 3 => [528,14745,27257,36432]
    | 23 => [368,25392]
    | _ => []
  | 71 => fun d => match d with
    | 0 => [0,1128,1688,2248,2808,3368,3928,4488,5048,5608,6168,6728,7288,7848,8408,8968,9528,10088,10648,11208,11768,12328,12888,13448,14008,14568,15128,15688,16248,16808,17368,17928,18488,19048,19608,20168,20728,21288,21848,22408,22968,23528,24088,24648,25208,25768,26328,26888,27448,28008,28568,29128,29688,30248,30808,31368,31928,32488,33048,33608,34168,34728,35288,35848,36408,36968,37528,38088,38648,39208,39768]
    | 1 => [560,39760]
    | _ => []
  | 73 => fun d => match d with
    | 0 => [0,1160,1736,2312,2888,3464,4040,4616,5192,5768,6344,6920,7496,8072,8648,9224,9800,10376,10952,11528,12104,12680,13256,13832,14408,14984,15560,16136,16712,17288,17864,18440,19016,19592,20168,20744,21320,21896,22472,23048,23624,24200,24776,25352,25928,26504,27080,27656,28232,28808,29384,29960,30536,31112,31688,32264,32840,33416,33992,34568,35144,35720,36296,36872,37448,38024,38600,39176,39752,40328,40904,41480,42056]
    | 1 => [576,42048]
    | _ => []
  | 75 => fun d => match d with
    | 0 => [0,1192,1784,2376,2968,3560,4152,4744,5336,5928,6520,7112,7704,8296,8888,9480,10072,10664,11256,11848,12440,13032,13624,14216,14808,15400,15992,16584,17176,17768,18360,18952,19544,20136,20728,21320,21912,22504,23096,23688,24280,24872,25464,26056,26648,27240,27832,28424,29016,29608,30200,30792,31384,31976,32568,33160,33752,34344,34936,35528,36120,36712,37304,37896,38488,39080,39672,40264,40856,41448,42040,42632,43224,43816,44408]
    | 1 => [592,16009,30809,44400]
    | 3 => [576,17225,32025,43200]
    | 5 => [560,18441,33241,42000]
    | 15 => [480,24521,36000,39321]
    | 25 => [400,30000]
    | _ => []
  | 77 => fun d => match d with
    | 0 => [0,1224,1832,2440,3048,3656,4264,4872,5480,6088,6696,7304,7912,8520,9128,9736,10344,10952,11560,12168,12776,13384,13992,14600,15208,15816,16424,17032,17640,18248,18856,19464,20072,20680,21288,21896,22504,23112,23720,24328,24936,25544,26152,26760,27368,27976,28584,29192,29800,30408,31016,31624,32232,32840,33448,34056,34664,35272,35880,36488,37096,37704,38312,38920,39528,40136,40744,41352,41960,42568,43176,43784,44392,45000,45608,46216,46824]
    | 1 => [608,46816]
    | 7 => [560,43120]
    | 11 => [528,40656]
    | _ => []
  | 79 => fun d => match d with
    | 0 => [0,1256,1880,2504,3128,3752,4376,5000,5624,6248,6872,7496,8120,8744,9368,9992,10616,11240,11864,12488,13112,13736,14360,14984,15608,16232,16856,17480,18104,18728,19352,19976,20600,21224,21848,22472,23096,23720,24344,24968,25592,26216,26840,27464,28088,28712,29336,29960,30584,31208,31832,32456,33080,33704,34328,34952,35576,36200,36824,37448,38072,38696,39320,39944,40568,41192,41816,42440,43064,43688,44312,44936,45560,46184,46808,47432,48056,48680,49304]
    | 1 => [624,49296]
    | _ => []
  | 81 => fun d => match d with
    | 0 => [0,1288,1928,2568,3208,3848,4488,5128,5768,6408,7048,7688,8328,8968,9608,10248,10888,11528,12168,12808,13448,14088,14728,15368,16008,16648,17288,17928,18568,19208,19848,20488,21128,21768,22408,23048,23688,24328,24968,25608,26248,26888,27528,28168,28808,29448,30088,30728,31368,32008,32648,33288,33928,34568,35208,35848,36488,37128,37768,38408,39048,39688,40328,40968,41608,42248,42888,43528,44168,44808,45448,46088,46728,47368,48008,48648,49288,49928,50568,51208,51848]
    | 1 => [640,18585,35865,51840]
    | 3 => [624,19897,37177,50544]
    | 9 => [576,23833,41113,46656]
    | 27 => [432,34992]
    | _ => []
  | 83 => fun d => match d with
    | 0 => [0,1320,1976,2632,3288,3944,4600,5256,5912,6568,7224,7880,8536,9192,9848,10504,11160,11816,12472,13128,13784,14440,15096,15752,16408,17064,17720,18376,19032,19688,20344,21000,21656,22312,22968,23624,24280,24936,25592,26248,26904,27560,28216,28872,29528,30184,30840,31496,32152,32808,33464,34120,34776,35432,36088,36744,37400,38056,38712,39368,40024,40680,41336,41992,42648,43304,43960,44616,45272,45928,46584,47240,47896,48552,49208,49864,50520,51176,51832,52488,53144,53800,54456]
    | 1 => [656,54448]
    | _ => []
  | 85 => fun d => match d with
    | 0 => [0,1352,2024,2696,3368,4040,4712,5384,6056,6728,7400,8072,8744,9416,10088,10760,11432,12104,12776,13448,14120,14792,15464,16136,16808,17480,18152,18824,19496,20168,20840,21512,22184,22856,23528,24200,24872,25544,26216,26888,27560,28232,28904,29576,30248,30920,31592,32264,32936,33608,34280,34952,35624,36296,36968,37640,38312,38984,39656,40328,41000,41672,42344,43016,43688,44360,45032,45704,46376,47048,47720,48392,49064,49736,50408,51080,51752,52424,53096,53768,54440,55112,55784,56456,57128]
    | 1 => [672,57120]
    | 5 => [640,54400]
    | 17 => [544,46240]
    | _ => []
  | 87 => fun d => match d with
    | 0 => [0,1384,2072,2760,3448,4136,4824,5512,6200,6888,7576,8264,8952,9640,10328,11016,11704,12392,13080,13768,14456,15144,15832,16520,17208,17896,18584,19272,19960,20648,21336,22024,22712,23400,24088,24776,25464,26152,26840,27528,28216,28904,29592,30280,30968,31656,32344,33032,33720,34408,35096,35784,36472,37160,37848,38536,39224,39912,40600,41288,41976,42664,43352,44040,44728,45416,46104,46792,47480,48168,48856,49544,50232,50920,51608,52296,52984,53672,54360,55048,55736,56424,57112,57800,58488,59176,59864]
    | 1 => [688,21353,41305,59856]
    | 3 => [672,22761,42713,58464]
    | 29 => [464,40368]
    | _ => []
  | 89 => fun d => match d with
    | 0 => [0,1416,2120,2824,3528,4232,4936,5640,6344,7048,7752,8456,9160,9864,10568,11272,11976,12680,13384,14088,14792,15496,16200,16904,17608,18312,19016,19720,20424,21128,21832,22536,23240,23944,24648,25352,26056,26760,27464,28168,28872,29576,30280,30984,31688,32392,33096,33800,34504,35208,35912,36616,37320,38024,38728,39432,40136,40840,41544,42248,42952,43656,44360,45064,45768,46472,47176,47880,48584,49288,49992,50696,51400,52104,52808,53512,54216,54920,55624,56328,57032,57736,58440,59144,59848,60552,61256,61960,62664]
    | 1 => [704,62656]
    | _ => []
  | 91 => fun d => match d with
    | 0 => [0,1448,2168,2888,3608,4328,5048,5768,6488,7208,7928,8648,9368,10088,10808,11528,12248,12968,13688,14408,15128,15848,16568,17288,18008,18728,19448,20168,20888,21608,22328,23048,23768,24488,25208,25928,26648,27368,28088,28808,29528,30248,30968,31688,32408,33128,33848,34568,35288,36008,36728,37448,38168,38888,39608,40328,41048,41768,42488,43208,43928,44648,45368,46088,46808,47528,48248,48968,49688,50408,51128,51848,52568,53288,54008,54728,55448,56168,56888,57608,58328,59048,59768,60488,61208,61928,62648,63368,64088,64808,65528]
    | 1 => [720,65520]
    | 7 => [672,61152]
    | 13 => [624,56784]
    | _ => []
  | 93 => fun d => match d with
    | 0 => [0,1480,2216,2952,3688,4424,5160,5896,6632,7368,8104,8840,9576,10312,11048,11784,12520,13256,13992,14728,15464,16200,16936,17672,18408,19144,19880,20616,21352,22088,22824,23560,24296,25032,25768,26504,27240,27976,28712,29448,30184,30920,31656,32392,33128,33864,34600,35336,36072,36808,37544,38280,39016,39752,40488,41224,41960,42696,43432,44168,44904,45640,46376,47112,47848,48584,49320,50056,50792,51528,52264,53000,53736,54472,55208,55944,56680,57416,58152,58888,59624,60360,61096,61832,62568,63304,64040,64776,65512,66248,66984,67720,68456]
    | 1 => [736,24313,47129,68448]
    | 3 => [720,25817,48633,66960]
    | 31 => [496,46128]
    | _ => []
  | 95 => fun d => match d with
    | 0 => [0,1512,2264,3016,3768,4520,5272,6024,6776,7528,8280,9032,9784,10536,11288,12040,12792,13544,14296,15048,15800,16552,17304,18056,18808,19560,20312,21064,21816,22568,23320,24072,24824,25576,26328,27080,27832,28584,29336,30088,30840,31592,32344,33096,33848,34600,35352,36104,36856,37608,38360,39112,39864,40616,41368,42120,42872,43624,44376,45128,45880,46632,47384,48136,48888,49640,50392,51144,51896,52648,53400,54152,54904,55656,56408,57160,57912,58664,59416,60168,60920,61672,62424,63176,63928,64680,65432,66184,66936,67688,68440,69192,69944,70696,71448]
    | 1 => [752,71440]
    | 5 => [720,68400]
    | 19 => [608,57760]
    | _ => []
  | 97 => fun d => match d with
    | 0 => [0,1544,2312,3080,3848,4616,5384,6152,6920,7688,8456,9224,9992,10760,11528,12296,13064,13832,14600,15368,16136,16904,17672,18440,19208,19976,20744,21512,22280,23048,23816,24584,25352,26120,26888,27656,28424,29192,29960,30728,31496,32264,33032,33800,34568,35336,36104,36872,37640,38408,39176,39944,40712,41480,42248,43016,43784,44552,45320,46088,46856,47624,48392,49160,49928,50696,51464,52232,53000,53768,54536,55304,56072,56840,57608,58376,59144,59912,60680,61448,62216,62984,63752,64520,65288,66056,66824,67592,68360,69128,69896,70664,71432,72200,72968,73736,74504]
    | 1 => [768,74496]
    | _ => []
  | 99 => fun d => match d with
    | 0 => [0,1576,2360,3144,3928,4712,5496,6280,7064,7848,8632,9416,10200,10984,11768,12552,13336,14120,14904,15688,16472,17256,18040,18824,19608,20392,21176,21960,22744,23528,24312,25096,25880,26664,27448,28232,29016,29800,30584,31368,32152,32936,33720,34504,35288,36072,36856,37640,38424,39208,39992,40776,41560,42344,43128,43912,44696,45480,46264,47048,47832,48616,49400,50184,50968,51752,52536,53320,54104,54888,55672,56456,57240,58024,58808,59592,60376,61160,61944,62728,63512,64296,65080,65864,66648,67432,68216,69000,69784,70568,71352,72136,72920,73704,74488,75272,76056,76840,77624]
    | 1 => [784,27465,53337,77616]
    | 3 => [768,29065,54937,76032]
    | 9 => [720,33865,59737,71280]
    | 11 => [704,35465,61337,69696]
    | 33 => [528,52272]
    | _ => []
  | 101 => fun d => match d with
    | 0 => [0,1608,2408,3208,4008,4808,5608,6408,7208,8008,8808,9608,10408,11208,12008,12808,13608,14408,15208,16008,16808,17608,18408,19208,20008,20808,21608,22408,23208,24008,24808,25608,26408,27208,28008,28808,29608,30408,31208,32008,32808,33608,34408,35208,36008,36808,37608,38408,39208,40008,40808,41608,42408,43208,44008,44808,45608,46408,47208,48008,48808,49608,50408,51208,52008,52808,53608,54408,55208,56008,56808,57608,58408,59208,60008,60808,61608,62408,63208,64008,64808,65608,66408,67208,68008,68808,69608,70408,71208,72008,72808,73608,74408,75208,76008,76808,77608,78408,79208,80008,80808]
    | 1 => [800,80800]
    | _ => []
  | 103 => fun d => match d with
    | 0 => [0,1640,2456,3272,4088,4904,5720,6536,7352,8168,8984,9800,10616,11432,12248,13064,13880,14696,15512,16328,17144,17960,18776,19592,20408,21224,22040,22856,23672,24488,25304,26120,26936,27752,28568,29384,30200,31016,31832,32648,33464,34280,35096,35912,36728,37544,38360,39176,39992,40808,41624,42440,43256,44072,44888,45704,46520,47336,48152,48968,49784,50600,51416,52232,53048,53864,54680,55496,56312,57128,57944,58760,59576,60392,61208,62024,62840,63656,64472,65288,66104,66920,67736,68552,69368,70184,71000,71816,72632,73448,74264,75080,75896,76712,77528,78344,79160,79976,80792,81608,82424,83240,84056]
    | 1 => [816,84048]
    | _ => []
  | 105 => fun d => match d with
    | 0 => [0,1672,2504,3336,4168,5000,5832,6664,7496,8328,9160,9992,10824,11656,12488,13320,14152,14984,15816,16648,17480,18312,19144,19976,20808,21640,22472,23304,24136,24968,25800,26632,27464,28296,29128,29960,30792,31624,32456,33288,34120,34952,35784,36616,37448,38280,39112,39944,40776,41608,42440,43272,44104,44936,45768,46600,47432,48264,49096,49928,50760,51592,52424,53256,54088,54920,55752,56584,57416,58248,59080,59912,60744,61576,62408,63240,64072,64904,65736,66568,67400,68232,69064,69896,70728,71560,72392,73224,74056,74888,75720,76552,77384,78216,79048,79880,80712,81544,82376,83208,84040,84872,85704,86536,87368]
    | 1 => [832,30809,59929,87360]
    | 3 => [816,32505,61625,85680]
    | 5 => [800,34201,63321,84000]
    | 7 => [784,35897,65017,82320]
    | 15 => [720,42681,71801,75600]
    | 21 => [672,47769,70560,76889]
    | 35 => [560,58800]
    | _ => []
  | 107 => fun d => match d with
    | 0 => [0,1704,2552,3400,4248,5096,5944,6792,7640,8488,9336,10184,11032,11880,12728,13576,14424,15272,16120,16968,17816,18664,19512,20360,21208,22056,22904,23752,24600,25448,26296,27144,27992,28840,29688,30536,31384,32232,33080,33928,34776,35624,36472,37320,38168,39016,39864,40712,41560,42408,43256,44104,44952,45800,46648,47496,48344,49192,50040,50888,51736,52584,53432,54280,55128,55976,56824,57672,58520,59368,60216,61064,61912,62760,63608,64456,65304,66152,67000,67848,68696,69544,70392,71240,72088,72936,73784,74632,75480,76328,77176,78024,78872,79720,80568,81416,82264,83112,83960,84808,85656,86504,87352,88200,89048,89896,90744]
    | 1 => [848,90736]
    | _ => []
  | 109 => fun d => match d with
    | 0 => [0,1736,2600,3464,4328,5192,6056,6920,7784,8648,9512,10376,11240,12104,12968,13832,14696,15560,16424,17288,18152,19016,19880,20744,21608,22472,23336,24200,25064,25928,26792,27656,28520,29384,30248,31112,31976,32840,33704,34568,35432,36296,37160,38024,38888,39752,40616,41480,42344,43208,44072,44936,45800,46664,47528,48392,49256,50120,50984,51848,52712,53576,54440,55304,56168,57032,57896,58760,59624,60488,61352,62216,63080,63944,64808,65672,66536,67400,68264,69128,69992,70856,71720,72584,73448,74312,75176,76040,76904,77768,78632,79496,80360,81224,82088,82952,83816,84680,85544,86408,87272,88136,89000,89864,90728,91592,92456,93320,94184]
    | 1 => [864,94176]
    | _ => []
  | 111 => fun d => match d with
    | 0 => [0,1768,2648,3528,4408,5288,6168,7048,7928,8808,9688,10568,11448,12328,13208,14088,14968,15848,16728,17608,18488,19368,20248,21128,22008,22888,23768,24648,25528,26408,27288,28168,29048,29928,30808,31688,32568,33448,34328,35208,36088,36968,37848,38728,39608,40488,41368,42248,43128,44008,44888,45768,46648,47528,48408,49288,50168,51048,51928,52808,53688,54568,55448,56328,57208,58088,58968,59848,60728,61608,62488,63368,64248,65128,66008,66888,67768,68648,69528,70408,71288,72168,73048,73928,74808,75688,76568,77448,78328,79208,80088,80968,81848,82728,83608,84488,85368,86248,87128,88008,88888,89768,90648,91528,92408,93288,94168,95048,95928,96808,97688]
    | 1 => [880,34345,66905,97680]
    | 3 => [864,36137,68697,95904]
    | 37 => [592,65712]
    | _ => []
  | 113 => fun d => match d with
    | 0 => [0,1800,2696,3592,4488,5384,6280,7176,8072,8968,9864,10760,11656,12552,13448,14344,15240,16136,17032,17928,18824,19720,20616,21512,22408,23304,24200,25096,25992,26888,27784,28680,29576,30472,31368,32264,33160,34056,34952,35848,36744,37640,38536,39432,40328,41224,42120,43016,43912,44808,45704,46600,47496,48392,49288,50184,51080,51976,52872,53768,54664,55560,56456,57352,58248,59144,60040,60936,61832,62728,63624,64520,65416,66312,67208,68104,69000,69896,70792,71688,72584,73480,74376,75272,76168,77064,77960,78856,79752,80648,81544,82440,83336,84232,85128,86024,86920,87816,88712,89608,90504,91400,92296,93192,94088,94984,95880,96776,97672,98568,99464,100360,101256]
    | 1 => [896,101248]
    | _ => []
  | 115 => fun d => match d with
    | 0 => [0,1832,2744,3656,4568,5480,6392,7304,8216,9128,10040,10952,11864,12776,13688,14600,15512,16424,17336,18248,19160,20072,20984,21896,22808,23720,24632,25544,26456,27368,28280,29192,30104,31016,31928,32840,33752,34664,35576,36488,37400,38312,39224,40136,41048,41960,42872,43784,44696,45608,46520,47432,48344,49256,50168,51080,51992,52904,53816,54728,55640,56552,57464,58376,59288,60200,61112,62024,62936,63848,64760,65672,66584,67496,68408,69320,70232,71144,72056,72968,73880,74792,75704,76616,77528,78440,79352,80264,81176,82088,83000,83912,84824,85736,86648,87560,88472,89384,90296,91208,92120,93032,93944,94856,95768,96680,97592,98504,99416,100328,101240,102152,103064,103976,104888]
    | 1 => [912,104880]
    | 5 => [880,101200]
    | 23 => [736,84640]
    | _ => []
  | 117 => fun d => match d with
    | 0 => [0,1864,2792,3720,4648,5576,6504,7432,8360,9288,10216,11144,12072,13000,13928,14856,15784,16712,17640,18568,19496,20424,21352,22280,23208,24136,25064,25992,26920,27848,28776,29704,30632,31560,32488,33416,34344,35272,36200,37128,38056,38984,39912,40840,41768,42696,43624,44552,45480,46408,47336,48264,49192,50120,51048,51976,52904,53832,54760,55688,56616,57544,58472,59400,60328,61256,62184,63112,64040,64968,65896,66824,67752,68680,69608,70536,71464,72392,73320,74248,75176,76104,77032,77960,78888,79816,80744,81672,82600,83528,84456,85384,86312,87240,88168,89096,90024,90952,91880,92808,93736,94664,95592,96520,97448,98376,99304,100232,101160,102088,103016,103944,104872,105800,106728,107656,108584]
    | 1 => [928,38073,74265,108576]
    | 3 => [912,39961,76153,106704]
    | 9 => [864,45625,81817,101088]
    | 13 => [832,49401,85593,97344]
    | 39 => [624,73008]
    | _ => []
  | 119 => fun d => match d with
    | 0 => [0,1896,2840,3784,4728,5672,6616,7560,8504,9448,10392,11336,12280,13224,14168,15112,16056,17000,17944,18888,19832,20776,21720,22664,23608,24552,25496,26440,27384,28328,29272,30216,31160,32104,33048,33992,34936,35880,36824,37768,38712,39656,40600,41544,42488,43432,44376,45320,46264,47208,48152,49096,50040,50984,51928,52872,53816,54760,55704,56648,57592,58536,59480,60424,61368,62312,63256,64200,65144,66088,67032,67976,68920,69864,70808,71752,72696,73640,74584,75528,76472,77416,78360,79304,80248,81192,82136,83080,84024,84968,85912,86856,87800,88744,89688,90632,91576,92520,93464,94408,95352,96296,97240,98184,99128,100072,101016,101960,102904,103848,104792,105736,106680,107624,108568,109512,110456,111400,112344]
    | 1 => [944,112336]
    | 7 => [896,106624]
    | 17 => [816,97104]
    | _ => []
  | 121 => fun d => match d with
    | 0 => [0,1928,2888,3848,4808,5768,6728,7688,8648,9608,10568,11528,12488,13448,14408,15368,16328,17288,18248,19208,20168,21128,22088,23048,24008,24968,25928,26888,27848,28808,29768,30728,31688,32648,33608,34568,35528,36488,37448,38408,39368,40328,41288,42248,43208,44168,45128,46088,47048,48008,48968,49928,50888,51848,52808,53768,54728,55688,56648,57608,58568,59528,60488,61448,62408,63368,64328,65288,66248,67208,68168,69128,70088,71048,72008,72968,73928,74888,75848,76808,77768,78728,79688,80648,81608,82568,83528,84488,85448,86408,87368,88328,89288,90248,91208,92168,93128,94088,95048,96008,96968,97928,98888,99848,100808,101768,102728,103688,104648,105608,106568,107528,108488,109448,110408,111368,112328,113288,114248,115208,116168]
    | 1 => [960,116160]
    | 11 => [880,106480]
    | _ => []
  | _ => fun _ => []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def selectedShifts : Nat → List Nat → List Nat
  | _, [] => []
  | bits, x::xs => if bits%2==1 then x::selectedShifts (bits/2) xs else selectedShifts (bits/2) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def upperSlice (m p w c b : Nat) : Nat :=
  let d := (args m p w b c).1
  let h := (args m p w b c).2
  if d==0 then (if h==0 then m else 0) else (if h^m%p==d^m%p then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def certifiedCodes (m c : Nat) (ks : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lower, t::ts =>
    let r:=t/8
    let a:=r%m
    let b:=r/m
    (lower ≤ r) && (r < m * m) &&
      OMA.A338122Certificate.cancelCertificate m (selectedShifts (t%8) ks) [a,b,c] [a+b,b+c,c+a] &&
      certifiedCodes m c ks (r+1) ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def canonicalValid (m p w : Nat) (ks : List Nat) (c : Nat) : Bool :=
  if c != 0 && m%c != 0 then true else
    let xs:=orbitPairs m c
    xs.length==sumUp (upperSlice m p w c) m && certifiedCodes m c ks 0 xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def yesUp (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => f i && yesUp f i

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def unitPair (m c : Nat) : Nat × Nat :=
  let unit := orbitUnits m >>> (14*(c%m))
  (unit &&& 127,(unit >>> 7) &&& 127)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def goodUnit (m c : Nat) : Bool :=
  let (s,k) := unitPair m c
  let d:=c.gcd m %m
  (s < m) && (k < m) && (s.gcd m == 1) && (s*k%m == 1) && (s*d%m == c%m)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def goodOrder (m p w : Nat) (ks : List Nat) : Bool :=
  yesUp (fun c => goodUnit m c && canonicalValid m p w ks c) m

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def legs (n m c a b : Nat) : Nat :=
  ((meets n c a).toNat + (a+m<n && meets n c (a+m)).toNat) *
  ((meets n b c).toNat + (b+m<n && meets n (b+m) c).toNat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def orbitCount (n m : Nat) := sumUp (fun c =>
  if covered n c then 0 else
  let d:=c.gcd m %m
  let s:=(unitPair m c).1
  ((orbitPairs m d).map (fun t =>
      let r:=t/8
      legs n m c ((s*(r%m))%m) ((s*(r/m))%m))).sum) n
end OMA.A338122Count

end

section
namespace OMA.A338122Certificate
open Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem reducedSix_at {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 0 < m)
    {z : K} (hp : IsPrimitiveRoot z m) (a b c : ℕ) :
    cyclotomic m ℚ ∣ reducedSix a b c ↔ sixTerms (z^a) (z^b) (z^c) = 0 := by
  rw [cyclotomic_eq_minpoly_rat hp hm,minpoly.dvd_iff]
  simp [reducedSix,sixTerms]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Multiplying all phase indices by a unit modulo m preserves the tie. -/
theorem reducedSix_unit {m k : ℕ} (hm : 0 < m) (hk : k.Coprime m) (a b c : ℕ) :
    cyclotomic m ℚ ∣ reducedSix a b c ↔
      cyclotomic m ℚ ∣ reducedSix ((k*a)%m) ((k*b)%m) ((k*c)%m) := by
  let z := zeta m
  have hp : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [reducedSix_at hm (hp.pow_of_coprime k hk), reducedSix_at hm hp]
  have red (j : ℕ) : z^(j%m) = z^j := (congrArg (fun v : ℕ => z^(j%v)) hp.eq_orderOf).trans (pow_mod_orderOf _ _)
  simp only [red, pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem reducedSix_permute (a b c : ℕ) :
    reducedSix a b c = reducedSix b c a ∧ reducedSix a b c = reducedSix b a c := by
  unfold reducedSix sixTerms
  constructor <;> ring

end OMA.A338122Certificate

end

section

namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_slice_upper {m p w : ℕ} (hm : 0 < m) (hpp : Nat.Prime p)
    (hp : IsPrimitiveRoot (w:ZMod p) m) (c b : ℕ) :
    Nat.card {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c} ≤
    let d := (args m p w b c).1
    let h := (args m p w b c).2
    if d==0 then (if h==0 then m else 0) else (if h^m%p==d^m%p then 1 else 0) := by
  classical
  let T := {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c}
  let d := (args m p w b c).1
  let h := (args m p w b c).2
  change Nat.card T ≤ (if d==0 then (if h==0 then m else 0) else (if h^m%p==d^m%p then 1 else 0))
  have key (a : T) : h^m%p=d^m%p ∧ d*(w^(a.1.val%m)%p)%p=h :=
    residue_slice_tests hm hpp hp a.1 b c a.2
  have hits (a : T) : residueHit m p w a.val b c = true :=
    beq_iff_eq.mpr (key a).2
  simp only [beq_iff_eq]
  split_ifs with hd hh hs
  · simpa using Nat.card_le_card_of_injective (fun a : T => a.val) Subtype.val_injective
  · letI : IsEmpty T := ⟨fun a => by
      have hv := (key a).2
      rw [hd,zero_mul,Nat.zero_mod] at hv
      exact hh hv.symm⟩
    simp
  · apply Finite.card_le_one_iff_subsingleton.mpr
    constructor
    intro a e
    apply Subtype.ext
    apply Fin.ext
    have eq := residueHit_unique hm hpp hp e.1.isLt hd (hits e) (hits a)
    simpa only [Nat.mod_eq_of_lt a.1.isLt] using eq
  · letI : IsEmpty T := ⟨fun a => hs (key a).1⟩
    simp

end OMA.A338122Count

end

section
namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial
open scoped BigOperators Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem codes_info {m : Nat} (hm : 0< m) (c : Nat) (ks : List Nat) (lo : Nat) (xs : List Nat)
    (h : certifiedCodes m c ks lo xs=true) :
    (xs.map (·/8)).Nodup ∧ ∀ r∈xs.map (·/8), lo≤r ∧ r < m * m ∧
        cyclotomic m ℚ ∣ reducedSix (r%m) (r/m) c := by
  induction xs generalizing lo with
  | nil => simp
  | cons t ts ih =>
    simp only [certifiedCodes,Bool.and_eq_true,decide_eq_true_eq] at h
    have h0 : lo≤t/8 := by tauto
    have h1 : t/8< m*m := by tauto
    have hr : certifiedCodes m c ks (t/8+1) ts=true := by tauto
    have hc : reducedTie m (t/8%m) (t/8/m) c (selectedShifts (t%8) ks)=true := by
      unfold reducedTie
      tauto
    obtain ⟨hn,ht⟩:=ih _ hr
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · exact ⟨fun he => by have := (ht _ he).1; omega,hn⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨h0,h1,reducedTie_sound hm hc⟩
      · obtain ⟨h2,h3,h4⟩:=ht _ hr
        exact ⟨by omega,h3,h4⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- A validated list whose length attains the modular upper bound is in bijection
with all exact pairs in the column. This weighted statement permits arbitrary
subsequent ray filters and reindexing. -/
theorem certified_column_sum {m p w c : Nat} (hm : 0< m) (ks xs : List Nat)
    (hcert : certifiedCodes m c ks 0 xs=true)
    (hlen : xs.length=sumUp (upperSlice m p w c) m)
    (upper : ∀ b : Fin m, Nat.card {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c} ≤
       upperSlice m p w c b.val) (f : Nat → Nat → Nat) :
    (xs.map (fun t => f ((t/8)%m) ((t/8)/m))).sum =
      ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c}, f a.val.val b.val := by
  classical
  let rs := xs.map (·/8)
  let S := rs.toFinset
  let T := (b : Fin m) × {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c}
  obtain ⟨nd,all⟩:=codes_info hm c ks 0 xs hcert
  have get (r : S) : (r:Nat)< m*m ∧ cyclotomic m ℚ ∣ reducedSix ((r:Nat)%m) ((r:Nat)/m) c :=
    (all r.val (List.mem_toFinset.mp r.property)).2
  let decode (r : S) : T :=
    ⟨⟨r.val/m,(Nat.div_lt_iff_lt_mul hm).2 (get r).1⟩,
       ⟨⟨r.val%m,Nat.mod_lt _ hm⟩,(get r).2⟩⟩
  have inj : Function.Injective decode := by
    intro i j h
    have hb := congrArg (fun t : T => t.1.val) h
    have ha := congrArg (fun t : T => t.2.val.val) h
    change i.val/m=j.val/m at hb
    change i.val%m=j.val%m at ha
    apply Subtype.ext
    calc
      i.val = i.val%m + m*(i.val/m) := (Nat.mod_add_div _ _).symm
      _ = j.val%m + m*(j.val/m) := by rw [hb,ha]
      _ = j.val := Nat.mod_add_div _ _
  have cs : Fintype.card S=xs.length := by
    change Fintype.card ((rs.toFinset : Finset Nat) : Type)=xs.length
    rw [Fintype.card_coe,List.toFinset_card_of_nodup nd,List.length_map]
  have ct : Fintype.card T ≤ xs.length := by
    rw [hlen,sumUp_toFin]
    change Fintype.card ((b : Fin m) × {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c}) ≤ _
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun b _ => by simpa only [Nat.card_eq_fintype_card] using upper b
  have bound := Fintype.card_le_of_injective _ inj
  have bij := (Fintype.bijective_iff_injective_and_card decode).2 ⟨inj,by omega⟩
  let e : S ≃ T := Equiv.ofBijective decode bij
  let value (t:T) := f t.2.val.val t.1.val
  calc
    _ = (rs.map (fun r => f (r%m) (r/m))).sum := by simp [rs,Function.comp_def]
    _ = ∑ r∈S, f (r%m) (r/m) := (List.sum_toFinset _ nd).symm
    _ = ∑ r:S, value (e r) := by
      change _ = ∑ r:S, f (r.val%m) (r.val/m)
      exact (Finset.sum_coe_sort S (fun r => f (r%m) (r/m))).symm
    _ = ∑ t:T, value t := e.sum_comp value
    _ = _ := Fintype.sum_sigma .. 
end OMA.A338122Count

end

section
namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem sumUp_plus (f g : Nat → Nat) (k : Nat) :
    sumUp f k+sumUp g k=sumUp (fun a => f a+g a) k := by
  induction k <;> simp_all [sumUp] <;> omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem splitSum (f : Nat → Nat) (m k : Nat) :
    sumUp f (m+k)=sumUp f m+sumUp (fun a => f (m+a)) k := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih =>
    change f (m+k) + sumUp f (m+k) = sumUp f m + (f (m+k) + sumUp (fun a => f (m+a)) k)
    rw [ih]
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def addLift (n m : Nat) (f : Nat → Nat) (a : Nat) :=
  f a + if a+m<n then f (a+m) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem fold_period {n m : Nat} (hn : n=m ∨ n=m+m) (f : Nat → Nat) (G : Nat → Nat) :
    sumUp (fun a => G (a%m)*f a) n =
    sumUp (fun a => G a*addLift n m f a) m := by
  rcases hn with h|h <;> subst n
  · apply sumUp_congr
    intro a ha
    simp [Nat.mod_eq_of_lt ha,addLift,show ¬a+m < m by omega]
  · rw [splitSum, sumUp_plus]
    apply sumUp_congr
    intro a ha
    simp [Nat.mod_eq_of_lt ha,addLift,show a+m < m+m by omega,
      Nat.add_comm m a,Nat.mul_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem const_sumUp (k : Nat) (f : Nat → Nat) (t : Nat) :
    sumUp (fun a => f a*t) k = sumUp f k*t := by
  induction k <;> simp_all [sumUp,Nat.add_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem fold_two {n m : Nat} (hn : n=m ∨ n=m+m) (f g : Nat → Nat) (P : Nat → Nat → Nat) :
    sumUp (fun b => sumUp (fun a => P (a%m) (b%m) * f a * g b) n) n =
    sumUp (fun b => sumUp (fun a => P a b * (addLift n m f a * addLift n m g b)) m) m := by
  calc
    _ = sumUp (fun b => (sumUp (fun a => P a (b%m)*addLift n m f a) m) * g b) n := by
      apply sumUp_congr; intro b hb
      rw [const_sumUp,fold_period hn f (fun a => P a (b%m))]
    _ = sumUp (fun b => (sumUp (fun a => P a b*addLift n m f a) m) * addLift n m g b) m :=
      fold_period hn g (fun b => sumUp (fun a => P a b*addLift n m f a) m)
    _ = _ := by
      apply sumUp_congr; intro b hb
      rw [←const_sumUp]
      simp only [Nat.mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem both_mod {m : Nat} (hm : 0 < m) (a b c : Nat) :
    (cyclotomic m ℚ ∣ reducedSix (a%m) (b%m) c) ↔ cyclotomic m ℚ ∣ reducedSix a b c := by
  have e:=reducedSix_mod_iff hm (a%m) (b%m) c
  simp only [Nat.mod_mod] at e
  exact e.symm.trans (reducedSix_mod_iff hm a b c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem sum_restricted {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    (f : X → Nat) : (∑ x : {x // p x}, f x.val) = ∑ x : X, if p x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem doubleFibers {n m : Nat} (hm : 0 < m) (hn : n=m ∨ n=m+m) (c : Nat) :
    ∑ b : Fin n, tieFiber n m c b =
    ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c},
      legs n m c a.val.val b.val := by
  classical
  let P (a b:Nat) : Nat := if cyclotomic m ℚ ∣ reducedSix a b c then 1 else 0
  let f (a:Nat):Nat := (meets n c a).toNat
  let g (b:Nat):Nat := (meets n b c).toNat
  have bsum (b : Fin n) : tieFiber n m c b =
      sumUp (fun a => P (a%m) (b.val%m) * f a * g b) n := by
    rw [sumUp_toFin]
    unfold tieFiber
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : cyclotomic m ℚ ∣ reducedSix a b c <;>
      cases h₁ : meets n c a.val <;> cases h₂ : meets n b.val c <;>
      simp [P,f,g,h,h₁,h₂,both_mod hm]
  simp_rw [bsum]
  rw [←sumUp_toFin (fun b => sumUp (fun a => P (a%m) (b%m) * f a * g b) n) n,
    fold_two hn f g P,sumUp_toFin]
  apply Finset.sum_congr rfl; intro b _
  rw [sumUp_toFin,sum_restricted (fun a : Fin m => cyclotomic m ℚ ∣ reducedSix a b c)
    (fun a => legs n m c a.val b.val)]
  apply Finset.sum_congr rfl; intro a _
  by_cases h : cyclotomic m ℚ ∣ reducedSix a b c <;>
    by_cases ha : a.val + m < n <;> by_cases hb : b.val + m < n <;>
    simp [h,P,f,g,legs,addLift,ha,hb]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rotateIndex (m s k : Nat) (hm : 0 < m) (hi : s*k%m=1) : Fin m ≃ Fin m where
  toFun a := ⟨s*a.val%m,Nat.mod_lt _ hm⟩
  invFun b := ⟨k*b.val%m,Nat.mod_lt _ hm⟩
  left_inv a := by
    apply Fin.ext
    change k*(s*a.val%m)%m = a.val
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_comm k s,←Nat.mod_mul_mod,hi,one_mul,Nat.mod_eq_of_lt a.isLt]
  right_inv b := by
    apply Fin.ext
    change s*(k*b.val%m)%m=b.val
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,←Nat.mod_mul_mod,hi,one_mul,Nat.mod_eq_of_lt b.isLt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rotated_sum {m s k c d : Nat} (hm : 0 < m) (hi : s*k%m=1) (hs : s.Coprime m)
    (hd : s*d%m=c%m) (f : Nat → Nat → Nat) :
    ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b d},
      f ((s*a.val.val)%m) ((s*b.val)%m) =
    ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b c}, f a.val.val b.val := by
  classical
  let e:=rotateIndex m s k hm hi
  let F (a b : Fin m) := if cyclotomic m ℚ ∣ reducedSix a b c then f a b else 0
  have rc (a b:Fin m) : (cyclotomic m ℚ ∣ reducedSix a b d) ↔ cyclotomic m ℚ ∣ reducedSix (e a) (e b) c := by
    change _ ↔ cyclotomic m ℚ ∣ reducedSix ((s*a.val)%m) ((s*b.val)%m) c
    rw [reducedSix_unit hm hs,hd]
    have ee:=reducedSix_mod_iff hm ((s*a.val)%m) ((s*b.val)%m) c
    simpa only [Nat.mod_mod] using ee
  calc
    _ = ∑ b : Fin m, ∑ a : Fin m, F (e a) (e b) := by
      apply Finset.sum_congr rfl; intro b _
      rw [sum_restricted (fun a : Fin m => cyclotomic m ℚ ∣ reducedSix a b d)
        (fun a => f ((s*a.val)%m) ((s*b.val)%m))]
      apply Finset.sum_congr rfl; intro a _
      change (if _ then f (e a) (e b) else 0) = _
      simp only [F,rc]
    _ = ∑ b : Fin m, ∑ a : Fin m, F a (e b) := by
      apply Finset.sum_congr rfl; intro b _
      exact e.sum_comp (fun a => F a (e b))
    _ = ∑ b : Fin m, ∑ a : Fin m, F a b := e.sum_comp (fun b => ∑ a : Fin m, F a b)
    _ = _ := by
      apply Finset.sum_congr rfl; intro b _
      rw [sum_restricted (fun a : Fin m => cyclotomic m ℚ ∣ reducedSix a b c)
        (fun a => f a.val b.val)]

end
end OMA.A338122Count

end

section
namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem yesUp_iff {f : Nat → Bool} {n : Nat} :
    yesUp f n = true ↔ ∀ j<n, f j=true := by
  induction n with
  | zero => simp [yesUp]
  | succ n ih =>
    rw [yesUp,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,h'⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|rfl
      · exact h' j e
      · exact h
    · exact fun h => ⟨h n (by omega),fun j hj => h j (by omega)⟩
end
end OMA.A338122Count

end

section

namespace OMA.A338122Certificate
open Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The zero angular index always pairs the other two phases as inverses. -/
theorem zero_phase_iff {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    cyclotomic m ℚ ∣ reducedSix a b 0 ↔ (a+b)%m=0 := by
  let z := zeta m
  have hp : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [reducedSix_at hm hp]
  have e : sixTerms (z^a) (z^b) (z^0) = 1-z^(a+b) := by
    simp only [sixTerms,pow_zero,pow_add,mul_one,one_mul]
    ring
  rw [e,sub_eq_zero,eq_comm (a:=1) (b:=z^(a+b)),hp.pow_eq_one_iff_dvd,Nat.dvd_iff_mod_eq_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def inverseIndex (m b : ℕ) : ℕ := (m-b%m)%m

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem index_zero_iff {m a b : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m) :
    (a+b)%m=0 ↔ a=inverseIndex m b := by
  unfold inverseIndex
  rw [Nat.mod_eq_of_lt hb]
  by_cases he : b = 0
  · subst b
    simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (show m-b < m by omega)]
    by_cases h : a+b < m
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (show m≤a+b by omega),Nat.mod_eq_of_lt (show a+b-m < m by omega)]
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem zero_fiber_singleton {m b : ℕ} (hm : 0 < m) (hb : b < m) :
    Nat.card {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b 0}=1 := by
  let a : Fin m := ⟨inverseIndex m b,Nat.mod_lt _ hm⟩
  have h (x : Fin m) : cyclotomic m ℚ ∣ reducedSix x b 0 ↔ x=a := by
    rw [zero_phase_iff hm, index_zero_iff hm x.isLt hb]
    change x.val=a.val ↔ x=a
    exact Fin.ext_iff.symm
  let T := {x : Fin m // cyclotomic m ℚ ∣ reducedSix x b 0}
  letI : Unique T := { default := ⟨a,(h a).2 rfl⟩, uniq := fun x => Subtype.ext ((h x.1).1 x.2) }
  exact Nat.card_unique

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Canonical pairs from the zero column in the same eightfold packing as orbitPairs. -/
def zeroCodes (m : ℕ) : List ℕ := (List.range m).map fun b => 8*(inverseIndex m b + m*b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem decode_zeroCodes {m : ℕ} (hm : 0 < m) :
    (zeroCodes m).map (fun t => ((t/8)%m,(t/8)/m)) =
    (List.range m).map (fun b => (inverseIndex m b,b)) := by
  simp only [zeroCodes,List.map_map]
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_apply]
  have ha : inverseIndex m b < m := Nat.mod_lt _ hm
  simp [Nat.add_mul_div_left, hm, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]

open scoped BigOperators Classical

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem zero_column_sum {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℕ) :
    ((zeroCodes m).map (fun t => f ((t/8)%m) ((t/8)/m))).sum =
      ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b 0}, f a.val.val b.val := by
  classical
  have mapped := congrArg (List.map (fun p : ℕ × ℕ => f p.1 p.2)) (decode_zeroCodes hm)
  simp only [List.map_map,Function.comp_def] at mapped
  have hr : (List.range m).toFinset = Finset.range m := by ext j; simp
  rw [mapped,← List.sum_toFinset _ List.nodup_range,hr,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  let a : Fin m := ⟨inverseIndex m b,Nat.mod_lt _ hm⟩
  have h (x : Fin m) : cyclotomic m ℚ ∣ reducedSix x b 0 ↔ x=a := by
    rw [zero_phase_iff hm, index_zero_iff hm x.isLt b.isLt]
    change x.val=a.val ↔ x=a
    exact Fin.ext_iff.symm
  let T := {x : Fin m // cyclotomic m ℚ ∣ reducedSix x b 0}
  letI : Unique T := {default := ⟨a,(h a).2 rfl⟩, uniq := fun x => Subtype.ext ((h x.val).1 x.property)}
  rw [Fintype.sum_unique]
  exact (fun x : T => congrArg (fun j : Fin m => f j.val b.val) ((h x.val).1 x.property).symm) _

end OMA.A338122Certificate

end

section
namespace OMA.A338122Count
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- Reduce shared arithmetic arguments once before passing them to the continuation. -/
def withIndex {α : Type} (j : Nat) (f : Nat → α) : α :=
  match j with
  | 0 => f 0
  | k+1 => f (k+1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem withIndex_eq {α : Type} (j : Nat) (f : Nat → α) : withIndex j f = f j := by
  cases j <;> rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def guardedLegs (n m c a b : Nat) : Nat :=
  let left := (meets n c a).toNat + (a+m<n && meets n c (a+m)).toNat
  match left with
  | 0 => 0
  | k+1 => (k+1) * ((meets n b c).toNat + (b+m<n && meets n (b+m) c).toNat)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem guardedLegs_eq (n m c a b : Nat) : guardedLegs n m c a b = legs n m c a b := by
  unfold guardedLegs legs
  generalize (meets n c a).toNat + (a+m<n && meets n c (a+m)).toNat = k
  cases k <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def quickCount (n m : Nat) := sumUp (fun c =>
  if covered n c then 0 else
  withIndex (c.gcd m %m) fun d =>
  withIndex (unitPair m c).1 fun s =>
  ((orbitPairs m d).map (fun t =>
    withIndex (t/8) fun r =>
    withIndex ((s*(r%m))%m) fun a =>
    withIndex ((s*(r/m))%m) fun b => guardedLegs n m c a b)).sum) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem quickCount_eq (n m : Nat) : quickCount n m=orbitCount n m := by
  simp only [quickCount,orbitCount,withIndex_eq,guardedLegs_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def quickUpper (m p : Nat) (x y : Nat) :=
  withIndex ((1+2*p-x-y)%p) fun d =>
  withIndex ((x*y+2*p-x-y)%p) fun h =>
  if d==0 then (if h==0 then m else 0) else (if h^m%p==d^m%p then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def quickCodes (m c : Nat) (ks : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, t::ts =>
    withIndex (t/8) fun r => withIndex (r%m) fun a => withIndex (r/m) fun b =>
    (lo ≤ r) && (r < m*m) &&
      OMA.A338122Certificate.cancelCertificate m (selectedShifts (t%8) ks) [a,b,c] [a+b,b+c,c+a] &&
      quickCodes m c ks (r+1) ts
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem quickCodes_eq (m c : Nat) (ks : List Nat) (lo : Nat) (xs : List Nat) :
    quickCodes m c ks lo xs=certifiedCodes m c ks lo xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons t ts ih => simp only [quickCodes,certifiedCodes,withIndex_eq,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def quickColumn (m p w : Nat) (ks : List Nat) (c : Nat) : Bool :=
  if c != 0 && m%c != 0 then true else
    let xs:=orbitPairs m c
    withIndex (w^(c%m)%p) fun y =>
    xs.length==sumUp (fun b => withIndex (w^(b%m)%p) fun x => quickUpper m p x y) m &&
      quickCodes m c ks 0 xs
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem quickColumn_eq (m p w : Nat) (ks : List Nat) (c : Nat) :
    quickColumn m p w ks c=canonicalValid m p w ks c := by
  simp only [quickColumn,canonicalValid,quickUpper,withIndex_eq,quickCodes_eq]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def zeroCanonical (m p w : Nat) (ks : List Nat) (c : Nat) : Bool :=
  if c==0 then orbitPairs m 0 == OMA.A338122Certificate.zeroCodes m else quickColumn m p w ks c

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def zeroOrder (m p w : Nat) (ks : List Nat) : Bool :=
  yesUp (fun c => goodUnit m c && zeroCanonical m p w ks c) m

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem zeroCanonical_spec {m p w c : Nat} {ks : List Nat} (h : zeroCanonical m p w ks c=true) :
    if c=0 then orbitPairs m 0=OMA.A338122Certificate.zeroCodes m else canonicalValid m p w ks c=true := by
  by_cases hc : c=0 <;> simpa [zeroCanonical,hc,quickColumn_eq] using h
end OMA.A338122Count

end

section
namespace OMA.A338122Count
open OMA.A338122Certificate Polynomial
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem zero_weight_subst {m d : Nat} (hm : 0 < m) (hd : d=0)
    (he : orbitPairs m 0=zeroCodes m) (f : Nat → Nat → Nat) :
    ((orbitPairs m d).map (fun t => f ((t/8)%m) ((t/8)/m))).sum =
      ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b d}, f a.val.val b.val := by
  subst d
  rw [he]
  exact zero_column_sum hm f
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem zeroOrbitCount_eq_fibers {n m p w : Nat} (hm : 0< m) (hn : n=m ∨ n=m+m)
    (hpp : Nat.Prime p) (hp : IsPrimitiveRoot (w:ZMod p) m)
    (valid : zeroOrder m p w (shifts m)=true) :
    orbitCount n m = ∑ c : Fin n, if covered n c then 0 else ∑ b : Fin n, tieFiber n m c b := by
  classical
  have cert (i : Nat) (hi : i< m) : goodUnit m i=true ∧ zeroCanonical m p w (shifts m) i=true := by
    have h:=yesUp_iff.mp valid i hi
    simpa only [Bool.and_eq_true] using h
  rw [orbitCount,sumUp_toFin]
  apply Finset.sum_congr rfl
  intro c _
  by_cases cov : covered n c=true
  · simp only [cov,if_true]
  simp only [if_neg cov]
  let d:=c.val.gcd m %m
  let s:=(unitPair m c.val).1
  let k:=(unitPair m c.val).2
  have hunit:= (cert (c.val%m) (Nat.mod_lt _ hm)).1
  have gv : (c.val%m).gcd m=c.val.gcd m := (Nat.gcd_rec m c.val).symm.trans (Nat.gcd_comm m c.val)
  have hUnitPair : unitPair m (c.val%m)=unitPair m c.val := by simp [unitPair]
  simp only [goodUnit,hUnitPair,gv,Nat.mod_mod,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hunit
  have hu:s.Coprime m := by change (unitPair m c.val).1.gcd m=1; tauto
  have hi:s*k%m=1 := by dsimp [s,k]; tauto
  have hd:s*d%m=c.val%m := by dsimp [s,d]; tauto
  have gd : c.val.gcd m ≤ m := Nat.gcd_le_right c.val hm
  have admiss : d=0 ∨ m%d=0 := by
    rcases lt_or_eq_of_le gd with h|h
    · right; dsimp [d]; rw [Nat.mod_eq_of_lt h]; exact Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
    · left; simp [d,h]
  have col:=(cert d (Nat.mod_lt _ hm)).2
  have weight (f : Nat → Nat → Nat) :
      ((orbitPairs m d).map (fun t => f ((t/8)%m) ((t/8)/m))).sum =
      ∑ b : Fin m, ∑ a : {a : Fin m // cyclotomic m ℚ ∣ reducedSix a b d}, f a.val.val b.val := by
    have hc := zeroCanonical_spec col
    by_cases hz : d=0
    · have eq : orbitPairs m 0=zeroCodes m := by simpa [hz] using hc
      exact zero_weight_subst hm hz eq f
    · have hdv : m%d=0 := admiss.resolve_left hz
      have v : canonicalValid m p w (shifts m) d=true := by simpa [hz] using hc
      have hboth : (orbitPairs m d).length=sumUp (upperSlice m p w d) m ∧
          certifiedCodes m d (shifts m) 0 (orbitPairs m d)=true := by
        simpa [canonicalValid,hdv] using v
      exact certified_column_sum hm (shifts m) (orbitPairs m d) hboth.2 hboth.1
        (fun b => orbit_slice_upper hm hpp hp d b) f
  change ((orbitPairs m d).map (fun t => legs n m c ((s*(t/8%m))%m) ((s*(t/8/m))%m))).sum = _
  rw [weight (fun a b => legs n m c ((s*a)%m) ((s*b)%m)),rotated_sum hm hi hu hd]
  exact (doubleFibers hm hn c).symm
end
end OMA.A338122Count

end

section

namespace OMA.A338122Count

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def low (upper : Nat) := 2^((upper+11)/12)-1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def band (lower upper : Nat) :=
  let start := lower/12+1
  (2^(((upper+11)/12)-start)-1) <<< start

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem low_bit (upper j : Nat) :
    (low upper).testBit j = decide (12*j < upper) := by
  apply Bool.eq_iff_iff.mpr
  simp [low]
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem band_bit (lower upper j : Nat) :
    (band lower upper).testBit j = decide (lower < 12*j ∧ 12*j < upper) := by
  apply Bool.eq_iff_iff.mpr
  simp [band]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def posTick (n t : Nat) : Bool := 0<t%(12*n) && t%(12*n)<6*n
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def negTick (n t : Nat) : Bool := 6*n<t%(12*n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem blocks (n t : Nat) (ht : t < 36*n) :
    ((posTick n t = true) ↔ 0<t ∧ t<6*n ∨ 12*n<t ∧ t<18*n ∨ 24*n<t ∧ t<30*n) ∧
    ((negTick n t = true) ↔ 6*n<t ∧ t<12*n ∨ 18*n<t ∧ t<24*n ∨ 30*n<t ∧ t<36*n) := by
  simp only [posTick,negTick,Bool.and_eq_true,decide_eq_true_eq]
  by_cases e : t < 12*n
  · rw [Nat.mod_eq_of_lt e]; omega
  rw [Nat.mod_eq_sub_mod (show 12*n≤t by omega)]
  by_cases e2 : t-12*n < 12*n
  · rw [Nat.mod_eq_of_lt e2]; omega
  rw [Nat.mod_eq_sub_mod (show 12*n≤t-12*n by omega),Nat.mod_eq_of_lt (show t-12*n-12*n<12*n by omega)]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def dp (n : Nat) := low (2*n) ||| band (8*n) (14*n) ||| band (20*n) (24*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def dn (n : Nat) := band (2*n) (8*n) ||| band (14*n) (20*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def rp (n : Nat) := low (4*n) ||| band (10*n) (16*n) ||| band (22*n) (24*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def rn (n : Nat) := band (4*n) (10*n) ||| band (16*n) (22*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def ep (n : Nat) := band n (7*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def en (n : Nat) := low n ||| band (7*n) (12*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def hp (n : Nat) := band (5*n) (11*n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def hn (n : Nat) := low (5*n) ||| band (11*n) (12*n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem d_bits {n j : Nat} (hj : j < 2*n) :
    (dp n).testBit j=posTick n (12*j+4*n) ∧ (dn n).testBit j=negTick n (12*j+4*n) ∧
    (rp n).testBit j=posTick n (28*n-12*j) ∧ (rn n).testBit j=negTick n (28*n-12*j) := by
  have b := blocks n (12*j+4*n) (by omega)
  have r := blocks n (28*n-12*j) (by omega)
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [dp,dn,rp,rn,Nat.testBit_or,low_bit,band_bit,
            Bool.or_eq_true,decide_eq_true_eq,b.1,b.2,r.1,r.2] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem eh_bits {n j : Nat} (hj : j < n) :
    (ep n).testBit j=posTick n (12*j+11*n) ∧ (en n).testBit j=negTick n (12*j+11*n) ∧
    (hp n).testBit j=posTick n (12*j+7*n) ∧ (hn n).testBit j=negTick n (12*j+7*n) := by
  have b := blocks n (12*j+11*n) (by omega)
  have r := blocks n (12*j+7*n) (by omega)
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [ep,en,hp,hn,Nat.testBit_or,low_bit,band_bit,
            Bool.or_eq_true,decide_eq_true_eq,b.1,b.2,r.1,r.2] <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def gate (cond : Bool) (v : Nat) := if cond then v else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem gate_bit (cond : Bool) (v j : Nat) :
    (gate cond v).testBit j = (cond && v.testBit j) := by
  cases cond <;> simp [gate]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def leftMask (n c : Nat) :=
  gate ((hp n).testBit c) ((dp n >>> (n-c)) &&& ep n) |||
  gate ((hn n).testBit c) ((dn n >>> (n-c)) &&& en n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def rightMask (n c : Nat) :=
  gate ((ep n).testBit c) ((rp n >>> (n-c)) &&& hp n) |||
  gate ((en n).testBit c) ((rn n >>> (n-c)) &&& hn n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def cacheBase (v : Nat) (f : Nat → Nat) : Nat :=
  match v with | 0 => f 0 | k+1 => f (k+1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cacheBase_eq (v) (f : Nat → Nat) : cacheBase v f=f v := by cases v <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def withRayMasks (n : Nat) (f : (Nat → Nat) → (Nat → Nat) → Nat) : Nat :=
  cacheBase (dp n) fun dpv => cacheBase (dn n) fun dnv =>
  cacheBase (rp n) fun rpv => cacheBase (rn n) fun rnv =>
  cacheBase (ep n) fun epv => cacheBase (en n) fun env =>
  cacheBase (hp n) fun hpv => cacheBase (hn n) fun hnv =>
  f (fun c => gate (hpv.testBit c) ((dpv >>> (n-c)) &&& epv) |||
              gate (hnv.testBit c) ((dnv >>> (n-c)) &&& env))
    (fun c => gate (epv.testBit c) ((rpv >>> (n-c)) &&& hpv) |||
              gate (env.testBit c) ((rnv >>> (n-c)) &&& hnv))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem withRayMasks_eq (n : Nat) (f : (Nat → Nat) → (Nat → Nat) → Nat) :
    withRayMasks n f=f (leftMask n) (rightMask n) := by
  simp only [withRayMasks,cacheBase_eq]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem leftMask_bit {n c a : Nat} (hc : c < n) (ha : a < n) :
    (leftMask n c).testBit a=meets n c a := by
  obtain ⟨hd,hd',_⟩ := d_bits (n:=n) (j:=n-c+a) (by omega)
  obtain ⟨he,he',_⟩ := eh_bits ha
  obtain ⟨_,_,hh,hh'⟩ := eh_bits hc
  have eq : 12*(n-c+a)+4*n=12*a+16*n-12*c := by omega
  simp only [leftMask,Nat.testBit_or,gate_bit,Nat.testBit_and,Nat.testBit_shiftRight,hd,hd',he,he',hh,hh',eq]
  apply Bool.eq_iff_iff.mpr
  simp only [meets,posTick,negTick,Bool.or_eq_true,Bool.and_eq_true]
  tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rightMask_bit {n c b : Nat} (hc : c < n) (hb : b < n) :
    (rightMask n c).testBit b=meets n b c := by
  obtain ⟨_,_,hd,hd'⟩ := d_bits (n:=n) (j:=n-c+b) (by omega)
  obtain ⟨he,he',_⟩ := eh_bits hc
  obtain ⟨_,_,hh,hh'⟩ := eh_bits hb
  have eq : 28*n-12*(n-c+b)=12*c+16*n-12*b := by omega
  simp only [rightMask,Nat.testBit_or,gate_bit,Nat.testBit_and,Nat.testBit_shiftRight,hd,hd',he,he',hh,hh',eq]
  apply Bool.eq_iff_iff.mpr
  simp only [meets,posTick,negTick,Bool.or_eq_true,Bool.and_eq_true]
  tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def packedLegs (n m a b L R : Nat) :=
  let left := (L.testBit a).toNat + (a+m<n && L.testBit (a+m)).toNat
  match left with
  | 0 => 0
  | k+1 => (k+1) * ((R.testBit b).toNat + (b+m<n && R.testBit (b+m)).toNat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem packedLegs_eq {n m c a b : Nat} (hc : c<n) (ha : a<n) (hb : b<n) :
   packedLegs n m a b (leftMask n c) (rightMask n c)=legs n m c a b := by
  unfold packedLegs legs
  rw [leftMask_bit hc ha,rightMask_bit hc hb]
  have eL : (a+m<n && (leftMask n c).testBit (a+m)) = (a+m<n && meets n c (a+m)) := by
    by_cases h : a+m<n
    · simp [h,leftMask_bit hc h]
    · simp [h]
  have eR : (b+m<n && (rightMask n c).testBit (b+m)) = (b+m<n && meets n (b+m) c) := by
    by_cases h : b+m<n
    · simp [h,rightMask_bit hc h]
    · simp [h]
  rw [eL,eR]
  generalize (meets n c a).toNat + (a+m<n && meets n c (a+m)).toNat = k
  cases k <;> simp

end OMA.A338122Count

end

section
namespace OMA.A338122Count


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def cached {α : Type} (j : Nat) (k : Nat → α) : α :=
  match j with | 0 => k 0 | v+1 => k (v+1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem cached_eq {α : Type} (j : Nat) (k : Nat → α) : cached j k=k j := by cases j <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem collapsed_bit (z m a : ℕ) (h : z &&& (z>>>m) = 0) :
    ((z ||| (z>>>m)).testBit a).toNat=(z.testBit a).toNat+(z.testBit (a+m)).toNat := by
  have hh := congrArg (fun v : Nat => v.testBit a) h
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm m a,Nat.zero_testBit] at hh
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm m a]
  cases h1 : z.testBit a <;> cases h2 : z.testBit (a+m) <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def truncate (n z : Nat) := z &&& (2^n-1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem truncate_bit (n z j : Nat) :
    (truncate n z).testBit j=(j<n && z.testBit j) := by
  simp [truncate]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def decodedColumn (m c : Nat) (w : Nat → Nat → Nat) : Nat :=
  cached (c.gcd m %m) fun d =>
  cached (unitPair m c).1 fun s =>
  ((orbitPairs m d).map (fun t =>
    cached (t/8) fun r =>
    cached ((s*(r%m))%m) fun a =>
    cached ((s*(r/m))%m) fun b => w a b)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem decodedColumn_congr {m c : Nat} (hm : 0 < m) {f g : Nat → Nat → Nat}
    (h : ∀ a b, a < m → b < m → f a b=g a b) : decodedColumn m c f=decodedColumn m c g := by
  simp only [decodedColumn,cached_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact h _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def countHits (m s A B : Nat) : List Nat → Nat
  | [] => 0
  | t::ts =>
    if cached (t/8) (fun r => A.testBit ((s*(r%m))%m) && B.testBit ((s*(r/m))%m))
    then (countHits m s A B ts)+1 else countHits m s A B ts

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem countHits_eq (m s A B : Nat) (xs : List Nat) :
    countHits m s A B xs =
      (xs.map (fun t => (A.testBit ((s*((t/8)%m))%m) && B.testBit ((s*((t/8)/m))%m)).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [countHits,cached_eq,List.map_cons,List.sum_cons,ih]
    split <;> simp_all [Nat.add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def decodedMask (m c u A B : Nat) : Nat :=
  cached (c.gcd m %m) fun d =>
  cached ((u >>> (14*(c%m))) &&& 127) fun s => countHits m s A B (orbitPairs m d)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem decodedMask_eq (m c A B : Nat) :
    decodedMask m c (orbitUnits m) A B=decodedColumn m c (fun a b => (A.testBit a && B.testBit b).toNat) := by
  simp only [decodedMask,decodedColumn,unitPair,cached_eq,countHits_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def maskColumn (n m c u left right : Nat) : Nat :=
  cached (truncate n left) fun L =>
  cached (truncate n right) fun R =>
  cached (L>>>m) fun L' =>
  cached (R>>>m) fun R' =>
  if ((L &&& L') ||| (R &&& R')) == 0 then
    cached (L ||| L') fun A =>
    cached (R ||| R') fun B =>
    decodedMask m c u A B
  else decodedColumn m c (legs n m c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem maskColumn_eq {n m c : Nat} (hm : 0 < m) (hmn : m≤n) (hc : c<n) :
    maskColumn n m c (orbitUnits m) (leftMask n c) (rightMask n c)=decodedColumn m c (legs n m c) := by
  simp only [maskColumn,cached_eq]
  split
  case isFalse => rfl
  case isTrue h =>
    rw [decodedMask_eq]
    apply decodedColumn_congr hm
    intro a b ha hb
    have hle := beq_iff_eq.mp h
    have h0 := Nat.or_eq_zero_iff.mp hle
    have hl := collapsed_bit _ m a h0.1
    have hr := collapsed_bit _ m b h0.2
    have matL (j : Nat) : (truncate n (leftMask n c)).testBit j=(j<n && meets n c j) := by
      rw [truncate_bit]
      by_cases hj : j<n
      · rw [leftMask_bit hc hj]
      · simp [hj]
    have matR (j : Nat) : (truncate n (rightMask n c)).testBit j=(j<n && meets n j c) := by
      rw [truncate_bit]
      by_cases hj : j<n
      · rw [rightMask_bit hc hj]
      · simp [hj]
    have bp (u v : Bool) : (u && v).toNat=u.toNat*v.toNat := by cases u <;> cases v <;> rfl
    rw [bp,hl,hr,matL,matL,matR,matR]
    simp [legs,show a<n by omega,show b<n by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def maskCount (n m : Nat) := withRayMasks n fun L R => cached (orbitUnits m) fun u =>
  sumUp (fun c => if covered n c then 0 else maskColumn n m c u (L c) (R c)) n
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem maskCount_eq {n m : Nat} (hm : 0 < m) (hmn : m≤n) : maskCount n m=orbitCount n m := by
  rw [maskCount,withRayMasks_eq,cached_eq]
  apply sumUp_congr
  intro c hc
  by_cases h : covered n c=true
  · simp only [h,if_true]
  · simp only [h,if_false, maskColumn_eq hm hmn hc,decodedColumn,cached_eq]

end OMA.A338122Count

end

section
namespace OMA.A338122Count
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def unitCheckShared (m u c : Nat) : Bool :=
  withIndex (c%m) fun i => withIndex (u >>> (14*i)) fun bits =>
  withIndex (bits &&& 127) fun s => withIndex ((bits >>> 7) &&& 127) fun k =>
  (s < m) && (k < m) && (s.gcd m == 1) && (s*k%m == 1) && (s*(c.gcd m%m)%m == i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem unitCheckShared_eq (m c : Nat) : unitCheckShared m (orbitUnits m) c = goodUnit m c := by
  simp only [unitCheckShared,withIndex_eq,goodUnit,unitPair] <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private def checkedZeroOrder (m p w : Nat) (ks : List Nat) :=
  withIndex (orbitUnits m) fun u => yesUp (fun c => unitCheckShared m u c && zeroCanonical m p w ks c) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem checkedZeroOrder_eq (m p w : Nat) (ks : List Nat) : checkedZeroOrder m p w ks=zeroOrder m p w ks := by
  simp only [checkedZeroOrder,zeroOrder,withIndex_eq,unitCheckShared_eq]


set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def orbitEntries : Array Nat := #[
 0,
 4,
 3,
 4,
 0,
 10,
 0,
 13,
 3,
 10,
 3,
 19,
 3,
 34,
 6,
 28,
 3,
 52,
 3,
 31,
 6,
 52,
 6,
 37,
 6,
 76,
 9,
 52,
 6,
 82,
 6,
 49,
 9,
 106,
 9,
 55,
 9,
 106,
 12,
 76,
 9,
 124,
 9,
 67,
 12,
 148,
 12,
 73,
 12,
 148,
 15,
 100,
 12,
 154,
 12,
 85,
 15,
 250,
 15,
 91,
 15,
 178,
 18,
 124,
 15,
 196,
 15,
 103,
 18,
 244,
 18,
 109,
 18,
 220,
 21,
 148,
 18,
 226,
 18,
 121,
 21,
 298,
 21,
 127,
 21,
 250,
 24,
 172,
 21,
 268,
 21,
 139,
 24,
 340,
 24,
 145,
 24,
 292,
 27,
 196,
 24,
 298,
 24,
 157,
 27,
 394,
 27,
 163,
 27,
 322,
 30,
 220,
 27,
 340,
 27,
 175,
 30,
 484,
 30,
 181
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbitChecked : ∀ i : Fin 120, let n:=i.val+3
    let m:=n/(n.gcd 2)
    let pw:=params[m]!
    zeroOrder m pw.1 pw.2 (shifts m)=true ∧ orbitCount n m=orbitEntries[i.val]! := by
  have g2 : zeroOrder 2 5 4 (shifts 2)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g3 : zeroOrder 3 7 4 (shifts 3)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g4 : zeroOrder 4 5 2 (shifts 4)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g5 : zeroOrder 5 11 4 (shifts 5)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g6 : zeroOrder 6 7 3 (shifts 6)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g7 : zeroOrder 7 29 16 (shifts 7)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g8 : zeroOrder 8 17 9 (shifts 8)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g9 : zeroOrder 9 37 16 (shifts 9)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g10 : zeroOrder 10 31 27 (shifts 10)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g11 : zeroOrder 11 67 64 (shifts 11)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g12 : zeroOrder 12 37 8 (shifts 12)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g13 : zeroOrder 13 131 107 (shifts 13)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g14 : zeroOrder 14 43 8 (shifts 14)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g15 : zeroOrder 15 151 2 (shifts 15)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g16 : zeroOrder 16 113 40 (shifts 16)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g17 : zeroOrder 17 307 273 (shifts 17)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g18 : zeroOrder 18 73 41 (shifts 18)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g19 : zeroOrder 19 229 203 (shifts 19)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g20 : zeroOrder 20 101 32 (shifts 20)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g21 : zeroOrder 21 337 158 (shifts 21)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g22 : zeroOrder 22 331 57 (shifts 22)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g23 : zeroOrder 23 461 262 (shifts 23)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g24 : zeroOrder 24 241 113 (shifts 24)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g25 : zeroOrder 25 701 124 (shifts 25)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g26 : zeroOrder 26 313 269 (shifts 26)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g27 : zeroOrder 27 541 118 (shifts 27)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g28 : zeroOrder 28 197 128 (shifts 28)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g29 : zeroOrder 29 1451 347 (shifts 29)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g30 : zeroOrder 30 151 75 (shifts 30)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g31 : zeroOrder 31 1303 1028 (shifts 31)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g32 : zeroOrder 32 641 160 (shifts 32)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g33 : zeroOrder 33 991 261 (shifts 33)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g34 : zeroOrder 34 919 757 (shifts 34)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g35 : zeroOrder 35 2731 1202 (shifts 35)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g36 : zeroOrder 36 541 308 (shifts 36)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g37 : zeroOrder 37 2887 744 (shifts 37)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g38 : zeroOrder 38 571 221 (shifts 38)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g39 : zeroOrder 39 3121 3117 (shifts 39)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g40 : zeroOrder 40 601 355 (shifts 40)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g41 : zeroOrder 41 5003 410 (shifts 41)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g42 : zeroOrder 42 547 534 (shifts 42)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g43 : zeroOrder 43 3011 1663 (shifts 43)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g44 : zeroOrder 44 1013 528 (shifts 44)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g45 : zeroOrder 45 4051 129 (shifts 45)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g46 : zeroOrder 46 1151 982 (shifts 46)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g47 : zeroOrder 47 5077 4343 (shifts 47)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g48 : zeroOrder 48 673 557 (shifts 48)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g49 : zeroOrder 49 4999 2293 (shifts 49)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g50 : zeroOrder 50 1051 407 (shifts 50)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g51 : zeroOrder 51 4591 3155 (shifts 51)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g52 : zeroOrder 52 1301 341 (shifts 52)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g53 : zeroOrder 53 2969 2785 (shifts 53)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g54 : zeroOrder 54 1297 27 (shifts 54)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g55 : zeroOrder 55 5171 4171 (shifts 55)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g56 : zeroOrder 56 673 453 (shifts 56)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g57 : zeroOrder 57 6271 3874 (shifts 57)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g58 : zeroOrder 58 3191 2443 (shifts 58)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g59 : zeroOrder 59 4013 3466 (shifts 59)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g60 : zeroOrder 60 1321 727 (shifts 60)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g61 : zeroOrder 61 9151 1525 (shifts 61)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g63 : zeroOrder 63 7057 4979 (shifts 63)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g65 : zeroOrder 65 10531 2662 (shifts 65)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g67 : zeroOrder 67 11257 6829 (shifts 67)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g69 : zeroOrder 69 5659 4286 (shifts 69)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g71 : zeroOrder 71 12781 2937 (shifts 71)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g73 : zeroOrder 73 17959 393 (shifts 73)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g75 : zeroOrder 75 12301 9601 (shifts 75)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g77 : zeroOrder 77 10627 10110 (shifts 77)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g79 : zeroOrder 79 15959 15296 (shifts 79)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g81 : zeroOrder 81 16363 6008 (shifts 81)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g83 : zeroOrder 83 31541 4969 (shifts 83)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g85 : zeroOrder 85 19211 18215 (shifts 85)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g87 : zeroOrder 87 13921 3921 (shifts 87)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g89 : zeroOrder 89 15131 7874 (shifts 89)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g91 : zeroOrder 91 26209 12229 (shifts 91)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g93 : zeroOrder 93 23623 22671 (shifts 93)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g95 : zeroOrder 95 30211 593 (shifts 95)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g97 : zeroOrder 97 31817 18735 (shifts 97)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g99 : zeroOrder 99 16831 9959 (shifts 99)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g101 : zeroOrder 101 32119 27431 (shifts 101)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g103 : zeroOrder 103 24103 15464 (shifts 103)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g105 : zeroOrder 105 22051 1535 (shifts 105)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g107 : zeroOrder 107 20117 5838 (shifts 107)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g109 : zeroOrder 109 35753 12255 (shifts 109)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g111 : zeroOrder 111 40849 15028 (shifts 111)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g113 : zeroOrder 113 49043 584 (shifts 113)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g115 : zeroOrder 115 55201 34904 (shifts 115)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g117 : zeroOrder 117 38611 22865 (shifts 117)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g119 : zeroOrder 119 45697 45016 (shifts 119)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have g121 : zeroOrder 121 38237 30338 (shifts 121)=true := (checkedZeroOrder_eq _ _ _ _).symm.trans (by decide +kernel)
  have o3 : orbitCount 3 3 = 0 := (maskCount_eq (n:=3) (m:=3) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o4 : orbitCount 4 2 = 4 := (maskCount_eq (n:=4) (m:=2) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o5 : orbitCount 5 5 = 3 := (maskCount_eq (n:=5) (m:=5) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o6 : orbitCount 6 3 = 4 := (maskCount_eq (n:=6) (m:=3) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o7 : orbitCount 7 7 = 0 := (maskCount_eq (n:=7) (m:=7) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o8 : orbitCount 8 4 = 10 := (maskCount_eq (n:=8) (m:=4) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o9 : orbitCount 9 9 = 0 := (maskCount_eq (n:=9) (m:=9) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o10 : orbitCount 10 5 = 13 := (maskCount_eq (n:=10) (m:=5) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o11 : orbitCount 11 11 = 3 := (maskCount_eq (n:=11) (m:=11) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o12 : orbitCount 12 6 = 10 := (maskCount_eq (n:=12) (m:=6) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o13 : orbitCount 13 13 = 3 := (maskCount_eq (n:=13) (m:=13) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o14 : orbitCount 14 7 = 19 := (maskCount_eq (n:=14) (m:=7) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o15 : orbitCount 15 15 = 3 := (maskCount_eq (n:=15) (m:=15) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o16 : orbitCount 16 8 = 34 := (maskCount_eq (n:=16) (m:=8) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o17 : orbitCount 17 17 = 6 := (maskCount_eq (n:=17) (m:=17) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o18 : orbitCount 18 9 = 28 := (maskCount_eq (n:=18) (m:=9) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o19 : orbitCount 19 19 = 3 := (maskCount_eq (n:=19) (m:=19) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o20 : orbitCount 20 10 = 52 := (maskCount_eq (n:=20) (m:=10) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o21 : orbitCount 21 21 = 3 := (maskCount_eq (n:=21) (m:=21) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o22 : orbitCount 22 11 = 31 := (maskCount_eq (n:=22) (m:=11) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o23 : orbitCount 23 23 = 6 := (maskCount_eq (n:=23) (m:=23) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o24 : orbitCount 24 12 = 52 := (maskCount_eq (n:=24) (m:=12) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o25 : orbitCount 25 25 = 6 := (maskCount_eq (n:=25) (m:=25) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o26 : orbitCount 26 13 = 37 := (maskCount_eq (n:=26) (m:=13) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o27 : orbitCount 27 27 = 6 := (maskCount_eq (n:=27) (m:=27) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o28 : orbitCount 28 14 = 76 := (maskCount_eq (n:=28) (m:=14) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o29 : orbitCount 29 29 = 9 := (maskCount_eq (n:=29) (m:=29) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o30 : orbitCount 30 15 = 52 := (maskCount_eq (n:=30) (m:=15) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o31 : orbitCount 31 31 = 6 := (maskCount_eq (n:=31) (m:=31) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o32 : orbitCount 32 16 = 82 := (maskCount_eq (n:=32) (m:=16) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o33 : orbitCount 33 33 = 6 := (maskCount_eq (n:=33) (m:=33) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o34 : orbitCount 34 17 = 49 := (maskCount_eq (n:=34) (m:=17) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o35 : orbitCount 35 35 = 9 := (maskCount_eq (n:=35) (m:=35) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o36 : orbitCount 36 18 = 106 := (maskCount_eq (n:=36) (m:=18) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o37 : orbitCount 37 37 = 9 := (maskCount_eq (n:=37) (m:=37) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o38 : orbitCount 38 19 = 55 := (maskCount_eq (n:=38) (m:=19) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o39 : orbitCount 39 39 = 9 := (maskCount_eq (n:=39) (m:=39) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o40 : orbitCount 40 20 = 106 := (maskCount_eq (n:=40) (m:=20) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o41 : orbitCount 41 41 = 12 := (maskCount_eq (n:=41) (m:=41) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o42 : orbitCount 42 21 = 76 := (maskCount_eq (n:=42) (m:=21) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o43 : orbitCount 43 43 = 9 := (maskCount_eq (n:=43) (m:=43) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o44 : orbitCount 44 22 = 124 := (maskCount_eq (n:=44) (m:=22) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o45 : orbitCount 45 45 = 9 := (maskCount_eq (n:=45) (m:=45) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o46 : orbitCount 46 23 = 67 := (maskCount_eq (n:=46) (m:=23) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o47 : orbitCount 47 47 = 12 := (maskCount_eq (n:=47) (m:=47) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o48 : orbitCount 48 24 = 148 := (maskCount_eq (n:=48) (m:=24) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o49 : orbitCount 49 49 = 12 := (maskCount_eq (n:=49) (m:=49) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o50 : orbitCount 50 25 = 73 := (maskCount_eq (n:=50) (m:=25) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o51 : orbitCount 51 51 = 12 := (maskCount_eq (n:=51) (m:=51) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o52 : orbitCount 52 26 = 148 := (maskCount_eq (n:=52) (m:=26) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o53 : orbitCount 53 53 = 15 := (maskCount_eq (n:=53) (m:=53) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o54 : orbitCount 54 27 = 100 := (maskCount_eq (n:=54) (m:=27) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o55 : orbitCount 55 55 = 12 := (maskCount_eq (n:=55) (m:=55) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o56 : orbitCount 56 28 = 154 := (maskCount_eq (n:=56) (m:=28) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o57 : orbitCount 57 57 = 12 := (maskCount_eq (n:=57) (m:=57) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o58 : orbitCount 58 29 = 85 := (maskCount_eq (n:=58) (m:=29) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o59 : orbitCount 59 59 = 15 := (maskCount_eq (n:=59) (m:=59) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o60 : orbitCount 60 30 = 250 := (maskCount_eq (n:=60) (m:=30) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o61 : orbitCount 61 61 = 15 := (maskCount_eq (n:=61) (m:=61) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o62 : orbitCount 62 31 = 91 := (maskCount_eq (n:=62) (m:=31) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o63 : orbitCount 63 63 = 15 := (maskCount_eq (n:=63) (m:=63) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o64 : orbitCount 64 32 = 178 := (maskCount_eq (n:=64) (m:=32) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o65 : orbitCount 65 65 = 18 := (maskCount_eq (n:=65) (m:=65) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o66 : orbitCount 66 33 = 124 := (maskCount_eq (n:=66) (m:=33) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o67 : orbitCount 67 67 = 15 := (maskCount_eq (n:=67) (m:=67) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o68 : orbitCount 68 34 = 196 := (maskCount_eq (n:=68) (m:=34) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o69 : orbitCount 69 69 = 15 := (maskCount_eq (n:=69) (m:=69) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o70 : orbitCount 70 35 = 103 := (maskCount_eq (n:=70) (m:=35) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o71 : orbitCount 71 71 = 18 := (maskCount_eq (n:=71) (m:=71) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o72 : orbitCount 72 36 = 244 := (maskCount_eq (n:=72) (m:=36) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o73 : orbitCount 73 73 = 18 := (maskCount_eq (n:=73) (m:=73) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o74 : orbitCount 74 37 = 109 := (maskCount_eq (n:=74) (m:=37) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o75 : orbitCount 75 75 = 18 := (maskCount_eq (n:=75) (m:=75) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o76 : orbitCount 76 38 = 220 := (maskCount_eq (n:=76) (m:=38) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o77 : orbitCount 77 77 = 21 := (maskCount_eq (n:=77) (m:=77) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o78 : orbitCount 78 39 = 148 := (maskCount_eq (n:=78) (m:=39) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o79 : orbitCount 79 79 = 18 := (maskCount_eq (n:=79) (m:=79) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o80 : orbitCount 80 40 = 226 := (maskCount_eq (n:=80) (m:=40) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o81 : orbitCount 81 81 = 18 := (maskCount_eq (n:=81) (m:=81) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o82 : orbitCount 82 41 = 121 := (maskCount_eq (n:=82) (m:=41) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o83 : orbitCount 83 83 = 21 := (maskCount_eq (n:=83) (m:=83) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o84 : orbitCount 84 42 = 298 := (maskCount_eq (n:=84) (m:=42) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o85 : orbitCount 85 85 = 21 := (maskCount_eq (n:=85) (m:=85) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o86 : orbitCount 86 43 = 127 := (maskCount_eq (n:=86) (m:=43) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o87 : orbitCount 87 87 = 21 := (maskCount_eq (n:=87) (m:=87) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o88 : orbitCount 88 44 = 250 := (maskCount_eq (n:=88) (m:=44) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o89 : orbitCount 89 89 = 24 := (maskCount_eq (n:=89) (m:=89) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o90 : orbitCount 90 45 = 172 := (maskCount_eq (n:=90) (m:=45) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o91 : orbitCount 91 91 = 21 := (maskCount_eq (n:=91) (m:=91) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o92 : orbitCount 92 46 = 268 := (maskCount_eq (n:=92) (m:=46) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o93 : orbitCount 93 93 = 21 := (maskCount_eq (n:=93) (m:=93) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o94 : orbitCount 94 47 = 139 := (maskCount_eq (n:=94) (m:=47) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o95 : orbitCount 95 95 = 24 := (maskCount_eq (n:=95) (m:=95) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o96 : orbitCount 96 48 = 340 := (maskCount_eq (n:=96) (m:=48) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o97 : orbitCount 97 97 = 24 := (maskCount_eq (n:=97) (m:=97) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o98 : orbitCount 98 49 = 145 := (maskCount_eq (n:=98) (m:=49) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o99 : orbitCount 99 99 = 24 := (maskCount_eq (n:=99) (m:=99) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o100 : orbitCount 100 50 = 292 := (maskCount_eq (n:=100) (m:=50) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o101 : orbitCount 101 101 = 27 := (maskCount_eq (n:=101) (m:=101) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o102 : orbitCount 102 51 = 196 := (maskCount_eq (n:=102) (m:=51) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o103 : orbitCount 103 103 = 24 := (maskCount_eq (n:=103) (m:=103) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o104 : orbitCount 104 52 = 298 := (maskCount_eq (n:=104) (m:=52) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o105 : orbitCount 105 105 = 24 := (maskCount_eq (n:=105) (m:=105) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o106 : orbitCount 106 53 = 157 := (maskCount_eq (n:=106) (m:=53) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o107 : orbitCount 107 107 = 27 := (maskCount_eq (n:=107) (m:=107) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o108 : orbitCount 108 54 = 394 := (maskCount_eq (n:=108) (m:=54) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o109 : orbitCount 109 109 = 27 := (maskCount_eq (n:=109) (m:=109) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o110 : orbitCount 110 55 = 163 := (maskCount_eq (n:=110) (m:=55) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o111 : orbitCount 111 111 = 27 := (maskCount_eq (n:=111) (m:=111) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o112 : orbitCount 112 56 = 322 := (maskCount_eq (n:=112) (m:=56) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o113 : orbitCount 113 113 = 30 := (maskCount_eq (n:=113) (m:=113) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o114 : orbitCount 114 57 = 220 := (maskCount_eq (n:=114) (m:=57) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o115 : orbitCount 115 115 = 27 := (maskCount_eq (n:=115) (m:=115) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o116 : orbitCount 116 58 = 340 := (maskCount_eq (n:=116) (m:=58) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o117 : orbitCount 117 117 = 27 := (maskCount_eq (n:=117) (m:=117) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o118 : orbitCount 118 59 = 175 := (maskCount_eq (n:=118) (m:=59) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o119 : orbitCount 119 119 = 30 := (maskCount_eq (n:=119) (m:=119) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o120 : orbitCount 120 60 = 484 := (maskCount_eq (n:=120) (m:=60) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o121 : orbitCount 121 121 = 30 := (maskCount_eq (n:=121) (m:=121) (by decide) (by decide)).symm.trans (by decide +kernel)
  have o122 : orbitCount 122 61 = 181 := (maskCount_eq (n:=122) (m:=61) (by decide) (by decide)).symm.trans (by decide +kernel)
  refine Fin.cases (And.intro g3 o3) ?_
  refine Fin.cases (And.intro g2 o4) ?_
  refine Fin.cases (And.intro g5 o5) ?_
  refine Fin.cases (And.intro g3 o6) ?_
  refine Fin.cases (And.intro g7 o7) ?_
  refine Fin.cases (And.intro g4 o8) ?_
  refine Fin.cases (And.intro g9 o9) ?_
  refine Fin.cases (And.intro g5 o10) ?_
  refine Fin.cases (And.intro g11 o11) ?_
  refine Fin.cases (And.intro g6 o12) ?_
  refine Fin.cases (And.intro g13 o13) ?_
  refine Fin.cases (And.intro g7 o14) ?_
  refine Fin.cases (And.intro g15 o15) ?_
  refine Fin.cases (And.intro g8 o16) ?_
  refine Fin.cases (And.intro g17 o17) ?_
  refine Fin.cases (And.intro g9 o18) ?_
  refine Fin.cases (And.intro g19 o19) ?_
  refine Fin.cases (And.intro g10 o20) ?_
  refine Fin.cases (And.intro g21 o21) ?_
  refine Fin.cases (And.intro g11 o22) ?_
  refine Fin.cases (And.intro g23 o23) ?_
  refine Fin.cases (And.intro g12 o24) ?_
  refine Fin.cases (And.intro g25 o25) ?_
  refine Fin.cases (And.intro g13 o26) ?_
  refine Fin.cases (And.intro g27 o27) ?_
  refine Fin.cases (And.intro g14 o28) ?_
  refine Fin.cases (And.intro g29 o29) ?_
  refine Fin.cases (And.intro g15 o30) ?_
  refine Fin.cases (And.intro g31 o31) ?_
  refine Fin.cases (And.intro g16 o32) ?_
  refine Fin.cases (And.intro g33 o33) ?_
  refine Fin.cases (And.intro g17 o34) ?_
  refine Fin.cases (And.intro g35 o35) ?_
  refine Fin.cases (And.intro g18 o36) ?_
  refine Fin.cases (And.intro g37 o37) ?_
  refine Fin.cases (And.intro g19 o38) ?_
  refine Fin.cases (And.intro g39 o39) ?_
  refine Fin.cases (And.intro g20 o40) ?_
  refine Fin.cases (And.intro g41 o41) ?_
  refine Fin.cases (And.intro g21 o42) ?_
  refine Fin.cases (And.intro g43 o43) ?_
  refine Fin.cases (And.intro g22 o44) ?_
  refine Fin.cases (And.intro g45 o45) ?_
  refine Fin.cases (And.intro g23 o46) ?_
  refine Fin.cases (And.intro g47 o47) ?_
  refine Fin.cases (And.intro g24 o48) ?_
  refine Fin.cases (And.intro g49 o49) ?_
  refine Fin.cases (And.intro g25 o50) ?_
  refine Fin.cases (And.intro g51 o51) ?_
  refine Fin.cases (And.intro g26 o52) ?_
  refine Fin.cases (And.intro g53 o53) ?_
  refine Fin.cases (And.intro g27 o54) ?_
  refine Fin.cases (And.intro g55 o55) ?_
  refine Fin.cases (And.intro g28 o56) ?_
  refine Fin.cases (And.intro g57 o57) ?_
  refine Fin.cases (And.intro g29 o58) ?_
  refine Fin.cases (And.intro g59 o59) ?_
  refine Fin.cases (And.intro g30 o60) ?_
  refine Fin.cases (And.intro g61 o61) ?_
  refine Fin.cases (And.intro g31 o62) ?_
  refine Fin.cases (And.intro g63 o63) ?_
  refine Fin.cases (And.intro g32 o64) ?_
  refine Fin.cases (And.intro g65 o65) ?_
  refine Fin.cases (And.intro g33 o66) ?_
  refine Fin.cases (And.intro g67 o67) ?_
  refine Fin.cases (And.intro g34 o68) ?_
  refine Fin.cases (And.intro g69 o69) ?_
  refine Fin.cases (And.intro g35 o70) ?_
  refine Fin.cases (And.intro g71 o71) ?_
  refine Fin.cases (And.intro g36 o72) ?_
  refine Fin.cases (And.intro g73 o73) ?_
  refine Fin.cases (And.intro g37 o74) ?_
  refine Fin.cases (And.intro g75 o75) ?_
  refine Fin.cases (And.intro g38 o76) ?_
  refine Fin.cases (And.intro g77 o77) ?_
  refine Fin.cases (And.intro g39 o78) ?_
  refine Fin.cases (And.intro g79 o79) ?_
  refine Fin.cases (And.intro g40 o80) ?_
  refine Fin.cases (And.intro g81 o81) ?_
  refine Fin.cases (And.intro g41 o82) ?_
  refine Fin.cases (And.intro g83 o83) ?_
  refine Fin.cases (And.intro g42 o84) ?_
  refine Fin.cases (And.intro g85 o85) ?_
  refine Fin.cases (And.intro g43 o86) ?_
  refine Fin.cases (And.intro g87 o87) ?_
  refine Fin.cases (And.intro g44 o88) ?_
  refine Fin.cases (And.intro g89 o89) ?_
  refine Fin.cases (And.intro g45 o90) ?_
  refine Fin.cases (And.intro g91 o91) ?_
  refine Fin.cases (And.intro g46 o92) ?_
  refine Fin.cases (And.intro g93 o93) ?_
  refine Fin.cases (And.intro g47 o94) ?_
  refine Fin.cases (And.intro g95 o95) ?_
  refine Fin.cases (And.intro g48 o96) ?_
  refine Fin.cases (And.intro g97 o97) ?_
  refine Fin.cases (And.intro g49 o98) ?_
  refine Fin.cases (And.intro g99 o99) ?_
  refine Fin.cases (And.intro g50 o100) ?_
  refine Fin.cases (And.intro g101 o101) ?_
  refine Fin.cases (And.intro g51 o102) ?_
  refine Fin.cases (And.intro g103 o103) ?_
  refine Fin.cases (And.intro g52 o104) ?_
  refine Fin.cases (And.intro g105 o105) ?_
  refine Fin.cases (And.intro g53 o106) ?_
  refine Fin.cases (And.intro g107 o107) ?_
  refine Fin.cases (And.intro g54 o108) ?_
  refine Fin.cases (And.intro g109 o109) ?_
  refine Fin.cases (And.intro g55 o110) ?_
  refine Fin.cases (And.intro g111 o111) ?_
  refine Fin.cases (And.intro g56 o112) ?_
  refine Fin.cases (And.intro g113 o113) ?_
  refine Fin.cases (And.intro g57 o114) ?_
  refine Fin.cases (And.intro g115 o115) ?_
  refine Fin.cases (And.intro g58 o116) ?_
  refine Fin.cases (And.intro g117 o117) ?_
  refine Fin.cases (And.intro g59 o118) ?_
  refine Fin.cases (And.intro g119 o119) ?_
  refine Fin.cases (And.intro g60 o120) ?_
  refine Fin.cases (And.intro g121 o121) ?_
  refine Fin.cases (And.intro g61 o122) ?_
  intro i
  exact Fin.elim0 i
end OMA.A338122Count

end

section

namespace A338122.Fans
open OMA.A338122Count OMA.A338122Certificate A338122.Numeric

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem actual_tie_columns (i : Fin 120) : tieTotal (i.val+3) = columns[i.val]!.2 := by
  let n := i.val+3
  let m := n/n.gcd 2
  let pw := params[m]!
  have cert : residueCertificate m pw.1 pw.2 := residue_table i
  have valid : zeroOrder m pw.1 pw.2 (shifts m)=true ∧ orbitCount n m=orbitEntries[i.val]! :=
    orbitChecked i
  have gpos := Nat.gcd_pos_of_pos_right n (by decide : 0<2)
  have gle := Nat.gcd_le_right n (by decide : 0<2)
  have g : n.gcd 2=1 ∨ n.gcd 2=2 := by omega
  have hm : n=m ∨ n=m+m := by
    have e := Nat.div_mul_cancel (Nat.gcd_dvd_left n 2)
    rcases g with g|g
    · left
      simp [m,g]
    · right
      change n=n/n.gcd 2+n/n.gcd 2
      rw [g] at e ⊢
      omega
  have he := zeroOrbitCount_eq_fibers (n:=n) cert.1 hm cert.2.1 (certified_primitive cert) valid.1
  have eq : tieTotal n = ∑ c : Fin n, if OMA.A338122Count.covered n c then 0 else
      ∑ b : Fin n, tieFiber n m c b := by
    unfold tieTotal
    simp_rw [ties_by_fiber]
    rfl
  change tieTotal n = _
  rw [eq,←he,valid.2]
  exact (show ∀ j : Fin 120, orbitEntries[j.val]! = columns[j.val]!.2 by decide +kernel) i

end A338122.Fans

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_oeis_a338122_R1.H1 :=
  A338122.Fans.table_of_ties A338122.Fans.actual_pair_columns A338122.Fans.actual_tie_columns


end
