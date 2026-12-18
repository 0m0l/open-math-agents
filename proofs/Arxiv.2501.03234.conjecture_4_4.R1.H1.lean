import OMAReductions.R_Arxiv_2501_03234_conjecture_4_4_R1
import Mathlib.Tactic

/-!
Independent proof of the analytic step of the theta-sum growth reduction.
No external proof code or certificate data is ported. This proves the exact
step only; the uniform arithmetic overshoot hypothesis remains open.

Context: Berndt, Bhat, Meyer, Xie, Zaharescu, An Arithmetic Sum Associated
with the Classical Theta Function, Results in Mathematics81:25(2026),
DOI10.1007/s00025-025-02584-2 (refereed); Alessandro Lageler, Continued
fractions and Hardy sums, DOI10.1007/s12188-024-00283-3 (refereed).
Related site context: @sebastianbachmaier PR#6138 (ECF recurrence);
@LordMike PR#12031 (the separate finite/large split for conjecture4.3).
All new arguments and Lean code are independently authored in this workspace.
-/

namespace ThetaLongHaul
namespace RealECF
noncomputable section

def q13 (x : ℝ) : ℝ := x⁻¹-2*(⌊x⁻¹/2⌋₊ : ℕ)

def q0 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | t+1, x => if x=0 then 0 else
      if q13 x<1 then 1-q0 t (q13 x)
      else 1+q0 t (2-q13 x)
end
end RealECF
end ThetaLongHaul

namespace ThetaLongHaul.TransferCone
noncomputable section

def Cone (w : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) ∧ MonotoneOn w (Set.Icc 0 1)

lemma Cone.const {c : ℝ} (hc : 0 ≤ c) : Cone (fun _ => c) := by
  exact ⟨fun _ _ => hc, fun _ _ _ _ _ => le_rfl⟩

lemma Cone.id : Cone (fun x : ℝ => x) :=
  ⟨fun _ hx => hx.1, fun _ _ _ _ hxy => hxy⟩

lemma Cone.add {f g : ℝ → ℝ} (hf : Cone f) (hg : Cone g) : Cone (fun x => f x + g x) := by
  exact ⟨fun x hx => add_nonneg (hf.1 x hx) (hg.1 x hx),
    fun _ hx _ hy hxy => add_le_add (hf.2 hx hy hxy) (hg.2 hx hy hxy)⟩

lemma Cone.mul {f g : ℝ → ℝ} (hf : Cone f) (hg : Cone g) : Cone (fun x => f x * g x) := by
  refine ⟨fun x hx => mul_nonneg (hf.1 x hx) (hg.1 x hx), ?_⟩
  intro x hx y hy hxy
  exact mul_le_mul (hf.2 hx hy hxy) (hg.2 hx hy hxy) (hg.1 x hx) (hf.1 y hy)

lemma Cone.scale {f : ℝ → ℝ} (hf : Cone f) {c : ℝ} (hc : 0 ≤ c) :
    Cone (fun x => c * f x) := (Cone.const hc).mul hf

lemma Cone.pow {f : ℝ → ℝ} (hf : Cone f) (n : ℕ) : Cone (fun x => (f x) ^ n) := by
  refine ⟨fun x hx => pow_nonneg (hf.1 x hx) n, ?_⟩
  intro x hx y hy hxy
  exact pow_le_pow_left₀ (hf.1 x hx) (hf.2 hx hy hxy) n

lemma q14 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

def gap (α x : ℝ) : ℝ := (α - x ^ 2)⁻¹

lemma q17 {α : ℝ} (ha : 1 < α) : Cone (gap α) := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < α - x ^ 2 := by
    have h := q14 hx
    linarith
  refine ⟨fun x hx => inv_nonneg.mpr (hpos x hx).le, ?_⟩
  intro x hx y hy hxy
  unfold gap
  apply (inv_le_inv₀ (hpos x hx) (hpos y hy)).mpr
  have hs : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy 2
  linarith

def q11 (c : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  w ((c - x)⁻¹) * ((c - x)⁻¹) ^ 2 - w ((c + x)⁻¹) * ((c + x)⁻¹) ^ 2

lemma q1 {c x : ℝ} (hc : 2 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (c - x)⁻¹ ∈ Set.Icc (0 : ℝ) 1 ∧ (c + x)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : 0 < c - x := by linarith [hx.2]
  have hp : 0 < c + x := by linarith [hx.1]
  constructor
  · exact ⟨inv_nonneg.mpr hm.le, (inv_le_one₀ hm).mpr (by linarith [hx.2])⟩
  · exact ⟨inv_nonneg.mpr hp.le, (inv_le_one₀ hp).mpr (by linarith [hx.1])⟩

/-- A signed q11 pair preserves nonnegative increasing functions. -/
lemma q23 {c : ℝ} (hc : 2 ≤ c) {w : ℝ → ℝ} (hw : Cone w) : Cone (q11 c w) := by
  have hf := hw.mul (Cone.id.pow 2)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hd := q1 hc hx
    have horder : (c + x)⁻¹ ≤ (c - x)⁻¹ := by
      apply (inv_le_inv₀ (by linarith [hx.1]) (by linarith [hx.2])).mpr
      linarith [hx.1]
    exact sub_nonneg.mpr (hf.2 hd.2 hd.1 horder)
  · intro x hx y hy hxy
    have hdx := q1 hc hx
    have hdy := q1 hc hy
    have hm : (c - x)⁻¹ ≤ (c - y)⁻¹ := by
      apply (inv_le_inv₀ (by linarith [hx.2]) (by linarith [hy.2])).mpr
      linarith
    have hp : (c + y)⁻¹ ≤ (c + x)⁻¹ := by
      apply (inv_le_inv₀ (by linarith [hy.1]) (by linarith [hx.1])).mpr
      linarith
    have h1 := hf.2 hdx.1 hdy.1 hm
    have h2 := hf.2 hdy.2 hdx.2 hp
    change w ((c-x)⁻¹)*((c-x)⁻¹)^2 - w ((c+x)⁻¹)*((c+x)⁻¹)^2 ≤
      w ((c-y)⁻¹)*((c-y)⁻¹)^2 - w ((c+y)⁻¹)*((c+y)⁻¹)^2
    change w ((c-x)⁻¹)*((c-x)⁻¹)^2 ≤ w ((c-y)⁻¹)*((c-y)⁻¹)^2 at h1
    change w ((c+y)⁻¹)*((c+y)⁻¹)^2 ≤ w ((c+x)⁻¹)*((c+x)⁻¹)^2 at h2
    linarith

def q3 (w : ℝ → ℝ) : ℝ → ℝ := fun x => q11 2 w x + q11 4 w x

lemma q15 {w : ℝ → ℝ} (hw : Cone w) : Cone (q3 w) :=
  (q23 (by norm_num : (2 : ℝ) ≤ 2) hw).add
    (q23 (by norm_num : (2 : ℝ) ≤ 4) hw)

lemma q72 (f g : ℝ → ℝ) :
    q3 (fun x => f x - g x) = fun x => q3 f x - q3 g x := by
  funext x
  unfold q3 q11
  ring

def q34 (y : ℝ) : ℝ :=
  (11 / 600) * y +
  y ^ 3 * ((1 / 16) * gap 16 y + (gap 16 y) ^ 2) +
  3 * (y ^ 3 * ((7 / 144) * gap 16 y + ((7 / 9) * gap 9 y) * gap 16 y)) +
  (3 / 50) * (y ^ 3 * gap 25 y) +
  (y ^ 3 * (1 + (1 / 4) * y ^ 2)) * (gap 4 y) ^ 2

lemma residualD_cone : Cone q34 := by
  have h4 := q17 (by norm_num : (1 : ℝ) < 4)
  have h9 := q17 (by norm_num : (1 : ℝ) < 9)
  have h16 := q17 (by norm_num : (1 : ℝ) < 16)
  have h25 := q17 (by norm_num : (1 : ℝ) < 25)
  have h3 := Cone.id.pow 3
  have hA := Cone.id.scale (by norm_num : (0 : ℝ) ≤ 11 / 600)
  have hB := h3.mul ((h16.scale (by norm_num : (0 : ℝ) ≤ 1 / 16)).add (h16.pow 2))
  have hC := (h3.mul ((h16.scale (by norm_num : (0 : ℝ) ≤ 7 / 144)).add
    ((h9.scale (by norm_num : (0 : ℝ) ≤ 7 / 9)).mul h16))).scale (by norm_num : (0 : ℝ) ≤ 3)
  have hD := (h3.mul h25).scale (by norm_num : (0 : ℝ) ≤ 3 / 50)
  have hE := (h3.mul ((Cone.const (by norm_num : (0 : ℝ) ≤ 1)).add
    ((Cone.id.pow 2).scale (by norm_num : (0 : ℝ) ≤ 1 / 4)))).mul (h4.pow 2)
  exact (((hA.add hB).add hC).add hD).add hE

def q35 (h y : ℝ) : ℝ :=
  ((2 * h ^ 2) * (y * (27 - h ^ 2 + y ^ 2))) *
    gap ((3 - h) ^ 2) y * gap ((3 + h) ^ 2) y * gap 9 y +
  (25 - (5 - h) ^ 2) * (y * gap ((5 - h) ^ 2) y * gap 25 y)

lemma q62 {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) : Cone (q35 h) := by
  have ha := q17 (show (1 : ℝ) < (3 - h) ^ 2 by nlinarith [hh.1, hh.2])
  have hb := q17 (show (1 : ℝ) < (3 + h) ^ 2 by nlinarith [hh.1, hh.2])
  have hc := q17 (show (1 : ℝ) < (5 - h) ^ 2 by nlinarith [hh.1, hh.2])
  have h9 := q17 (by norm_num : (1 : ℝ) < 9)
  have h25 := q17 (by norm_num : (1 : ℝ) < 25)
  have hs := q14 hh
  have hp : Cone (fun y : ℝ => 27 - h ^ 2 + y ^ 2) :=
    (Cone.const (by linarith : 0 ≤ 27 - h ^ 2)).add (Cone.id.pow 2)
  have hfirst := (((((Cone.id.mul hp).scale (by positivity : 0 ≤ 2 * h ^ 2)).mul ha).mul hb).mul h9)
  have hsecond := ((Cone.id.mul hc).mul h25).scale
    (show 0 ≤ 25 - (5 - h) ^ 2 by nlinarith [hh.1, hh.2])
  exact hfirst.add hsecond


lemma Cone.congr_on {f g : ℝ → ℝ} (hf : Cone f)
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) : Cone g := by
  constructor
  · intro x hx
    rw [← he x hx]
    exact hf.1 x hx
  · intro x hx y hy hxy
    rw [← he x hx, ← he y hy]
    exact hf.2 hx hy hxy

def q7 (c y : ℝ) : ℝ := y * gap (c ^ 2) y

def W (z y : ℝ) : ℝ := z ^ 2 * y / (1 - z ^ 2 * y ^ 2)

lemma q73 (c d y : ℝ) (hc : c ^ 2 - y ^ 2 ≠ 0) (hd : d ^ 2 - y ^ 2 ≠ 0) :
    q7 c y - q7 d y = (d ^ 2 - c ^ 2) * (y * gap (c ^ 2) y * gap (d ^ 2) y) := by
  unfold q7 gap
  field_simp
  <;> ring

lemma q56 (c h y : ℝ) (ha : (c - h) ^ 2 - y ^ 2 ≠ 0)
    (hb : (c + h) ^ 2 - y ^ 2 ≠ 0) (hc : c ^ 2 - y ^ 2 ≠ 0) :
    q7 (c - h) y + q7 (c + h) y - 2 * q7 c y =
      ((2 * h ^ 2) * (y * (3 * c ^ 2 - h ^ 2 + y ^ 2))) *
        gap ((c - h) ^ 2) y * gap ((c + h) ^ 2) y * gap (c ^ 2) y := by
  unfold q7 gap
  field_simp
  <;> ring

lemma q53 (h y : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    q7 (3 - h) y + q7 (3 + h) y - 2 * q7 3 y +
      (q7 (5 - h) y - q7 5 y) = q35 h y := by
  have hs := q14 hy
  have ha : (3 - h) ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hh.1, hh.2]
  have hb : (3 + h) ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hh.1, hh.2]
  have hc : (3 : ℝ) ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have hd : (5 - h) ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hh.1, hh.2]
  have he : (5 : ℝ) ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  rw [q56 3 h y ha hb hc, q73 (5-h) 5 y hd he]
  norm_num only [show (3 : ℝ) ^ 2 = 9 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num]
  unfold q35
  ring

lemma q74 (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    q3 (fun _ => 1) y = 8 * y * (gap 4 y) ^ 2 + 16 * y * (gap 16 y) ^ 2 := by
  have hs := q14 hy
  have hm2 : (2 : ℝ) - y ≠ 0 := by linarith [hy.2]
  have hp2 : (2 : ℝ) + y ≠ 0 := by linarith [hy.1]
  have hm4 : (4 : ℝ) - y ≠ 0 := by linarith [hy.2]
  have hp4 : (4 : ℝ) + y ≠ 0 := by linarith [hy.1]
  have h4 : (4 : ℝ) - y ^ 2 ≠ 0 := by linarith
  have h16 : (16 : ℝ) - y ^ 2 ≠ 0 := by linarith
  unfold q3 q11 gap
  field_simp
  <;> ring

lemma q54 (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (8 * y * (gap 4 y) ^ 2 + 16 * y * (gap 16 y) ^ 2) -
      (3 / 2) * (2 * q7 2 y + 2 * q7 4 y - 2 * q7 3 y - q7 5 y) =
      q34 y := by
  have hs := q14 hy
  have h4 : (4 : ℝ) - y ^ 2 ≠ 0 := by linarith
  have h9 : (9 : ℝ) - y ^ 2 ≠ 0 := by linarith
  have h16 : (16 : ℝ) - y ^ 2 ≠ 0 := by linarith
  have h25 : (25 : ℝ) - y ^ 2 ≠ 0 := by linarith
  unfold q34 q7 gap
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num,
    show (4 : ℝ) ^ 2 = 16 by norm_num, show (5 : ℝ) ^ 2 = 25 by norm_num]
  field_simp
  <;> ring

lemma q63 (c z y : ℝ) (hc : 2 ≤ c) (hz : z ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    q11 c (W z) y = q7 (c - z) y + q7 (c + z) y - 2 * q7 c y := by
  have hs := q14 hy
  have hz2 : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
  have hm : 0 < c - y := by linarith [hy.2]
  have hp : 0 < c + y := by linarith [hy.1]
  have hcm : 1 < c - z := by linarith [hz.2]
  have hcp : 1 < c + z := by linarith [hz.1]
  have hkm : 0 < (c - z) ^ 2 - y ^ 2 := by nlinarith
  have hkp : 0 < (c + z) ^ 2 - y ^ 2 := by nlinarith
  have hkc : 0 < c ^ 2 - y ^ 2 := by nlinarith
  have hrec := q1 hc hy
  have hwm : 0 < 1 - z ^ 2 * ((c-y)⁻¹) ^ 2 := by
    have hi := q14 hrec.1
    have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg z)
    nlinarith
  have hwp : 0 < 1 - z ^ 2 * ((c+y)⁻¹) ^ 2 := by
    have hi := q14 hrec.2
    have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg z)
    nlinarith
  have hm1 : 1 ≤ c - y := by linarith [hy.2]
  have hp1 : 1 ≤ c + y := by linarith [hy.1]
  have hpm : (c-y) ^ 2 - z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (c-y-1)]
  have hpp : (c+y) ^ 2 - z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (c+y-1)]
  ring_nf at hpm hpp
  have hnm : 0 < -z ^ 2 - c*y*2 + c ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (c-y-1)]
  have hnp : 0 < -z ^ 2 + c*y*2 + c ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (c+y-1)]
  unfold q11 W q7 gap
  field_simp [ne_of_gt hm, ne_of_gt hp, ne_of_gt hkm, ne_of_gt hkp, ne_of_gt hkc,
    ne_of_gt hwm, ne_of_gt hwp, hpm, hpp, ne_of_gt hnm, ne_of_gt hnp]
  all_goals ring_nf
  all_goals field_simp [ne_of_gt hnm, ne_of_gt hnp]
  all_goals ring

lemma q81 (z y : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    W ((2 - z)⁻¹) y = q7 (2 - z) y := by
  have hs := q14 hy
  have hp : 1 < 2 - z := by linarith [hz.2]
  have hne : 2 - z ≠ 0 := by linarith
  have hgap : (2-z) ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  unfold W q7 gap
  field_simp
  <;> ring

/-- The explicit3/2 rational subsolution has a positive increasing residual. -/
theorem q39 (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    Cone (fun y => q3 (fun _ => 1) y + (3/2) * q3 (W z) y -
      (3/2) * W ((2-z)⁻¹) y) := by
  have hh : 1 - z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  apply (residualD_cone.add ((q62 hh).scale (by norm_num : (0 : ℝ) ≤ 3/2))).congr_on
  intro y hy
  have hb2 := q63 2 z y (by norm_num) hz hy
  have hb4 := q63 4 z y (by norm_num) hz hy
  have hw := q81 z y hz hy
  have hD := q54 y hy
  have hR := q53 (1-z) y hh hy
  rw [show 3 - (1-z) = 2+z by ring, show 3 + (1-z) = 4-z by ring,
    show 5 - (1-z) = 4+z by ring] at hR
  change q34 y + (3/2)*q35 (1-z) y = _
  rw [q74 y hy, q3, hb2, hb4, hw]
  linarith


def q18 : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun x => q3 (fun _ => 1) x + q3 (q18 t) x

def q2 (t : ℕ) : ℝ := (t : ℝ) / ((t : ℝ) + 1)

lemma q16 (t : ℕ) : q2 t ∈ Set.Ico (0 : ℝ) 1 := by
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  unfold q2
  exact ⟨div_nonneg ht (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma q55 (t : ℕ) : (2 - q2 t)⁻¹ = q2 (t + 1) := by
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 : (t : ℝ) + 1 ≠ 0 := by linarith
  have he : 2 - (t : ℝ) / ((t : ℝ) + 1) = ((t : ℝ) + 2) / ((t : ℝ) + 1) := by
    field_simp [h1]
    <;> ring
  unfold q2
  rw [he, inv_div]
  push_cast
  rw [show (t : ℝ) + 1 + 1 = (t : ℝ) + 2 by ring]

lemma q64 (c : ℝ) (f : ℝ → ℝ) :
    q3 (fun x => c * f x) = fun x => c * q3 f x := by
  funext x
  unfold q3 q11
  ring

/-- Finite two-q11 iterates dominate an explicit rational function in the
positive increasing cone. No infinite series or prime-grid estimate is assumed. -/
theorem q57 (t : ℕ) :
    Cone (fun y => q18 t y - (3/2) * W (q2 t) y) := by
  induction t with
  | zero =>
    simpa [q18, q2, W] using (Cone.const (by norm_num : (0 : ℝ) ≤ 0))
  | succ t ih =>
    have hT := q15 ih
    have hR := q39 (q2 t) (q16 t)
    apply (hR.add hT).congr_on
    intro x hx
    change (q3 (fun _ => 1) x + (3/2)*q3 (W (q2 t)) x -
      (3/2)*W ((2-q2 t)⁻¹) x) +
      q3 (fun y => q18 t y - (3/2)*W (q2 t) y) x =
      q3 (fun _ => 1) x + q3 (q18 t) x - (3/2)*W (q2 (t+1)) x
    rw [q72, q64, q55]
    ring

theorem q75 (t : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (3/2)*W (q2 t) x ≤ q18 t x := by
  have h := (q57 t).1 x hx
  linarith


open MeasureTheory
local instance : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
local instance : NormedSpace ℝ ℝ := NormedAlgebra.toNormedSpace ℝ

lemma q28 (z x : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - z ^ 2 * x ^ 2 := by
  have hz2 : z ^ 2 < 1 := by nlinarith [hz.1, hz.2]
  have hs := q14 hx
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg z)
  nlinarith

lemma q79 (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) : Cone (W z) := by
  have hi : Cone (fun x : ℝ => (1-z^2*x^2)⁻¹) := by
    constructor
    · intro x hx
      exact inv_nonneg.mpr (q28 z x hz hx).le
    · intro x hx y hy hxy
      apply (inv_le_inv₀ (q28 z x hz hx) (q28 z y hz hy)).mpr
      have hs : x^2 ≤ y^2 := pow_le_pow_left₀ hx.1 hxy 2
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg z)]
  apply ((Cone.id.mul hi).scale (sq_nonneg z)).congr_on
  intro x hx
  unfold W
  ring

lemma q48 (t : ℕ) : Cone (q18 t) := by
  induction t with
  | zero => simpa only [q18] using (Cone.const (le_refl (0 : ℝ)))
  | succ t ih => exact (q15 (Cone.const (by norm_num : (0 : ℝ) ≤ 1))).add (q15 ih)

lemma Cone.intervalIntegrable {w : ℝ → ℝ} (hw : Cone w) : IntervalIntegrable w volume 0 1 := by
  have hm : MonotoneOn w (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hw.2
  exact hm.intervalIntegrable

def q31 (z x : ℝ) : ℝ := -(1/2)*Real.log (1-z^2*x^2)

lemma q41 (z x : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (q31 z) (W z x) x := by
  have hi : HasDerivAt (fun y : ℝ => 1-z^2*y^2) (-2*z^2*x) x := by
    convert! (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (z^2)) using 1 <;> ring
  have hl := (hi.log (ne_of_gt (q28 z x hz hx))).const_mul (-(1/2) : ℝ)
  convert! hl using 1 <;> first | rfl | (unfold W; ring)

lemma q80 (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, W z x) = -(1/2)*Real.log (1-z^2) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (q31 z) (W z x) x := by
    intro x hx
    apply q41 z x hz
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (q79 z hz).intervalIntegrable
  simpa [q31] using h

/-- A logarithmic integral lower bound for the finite TWO-BRANCH q3
iterates. The full real ECF recurrence and the prime grid remain to be bridged. -/
theorem q44 (t : ℕ) :
    -(3/4)*Real.log (1-(q2 t)^2) ≤ ∫ x in (0 : ℝ)..1, q18 t x := by
  have hw := ((q79 (q2 t) (q16 t)).scale
    (by norm_num : (0 : ℝ) ≤ 3/2)).intervalIntegrable
  have ha := (q48 t).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hw ha
    (fun x hx => q75 t x hx)
  rw [intervalIntegral.integral_const_mul, q80 (q2 t) (q16 t)] at hm
  linarith

end
end ThetaLongHaul.TransferCone
namespace ThetaLongHaul.RealECF
noncomputable section
open MeasureTheory
lemma q21 : Measurable q13 := by
  unfold q13
  fun_prop

lemma q32 (t : ℕ) : Measurable (q0 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    change Measurable (fun x : ℝ => if x = 0 then 0 else
      if q13 x < 1 then 1-q0 t (q13 x) else 1+q0 t (2-q13 x))
    apply Measurable.ite (measurableSet_singleton (0 : ℝ))
    · exact measurable_const
    · apply Measurable.ite (measurableSet_lt q21 measurable_const)
      · exact measurable_const.sub (ih.comp q21)
      · exact measurable_const.add (ih.comp (measurable_const.sub q21))

lemma q24 (t : ℕ) (x : ℝ) : |q0 t x| ≤ (t : ℝ) := by
  induction t generalizing x with
  | zero => simp [q0]
  | succ t ih =>
    by_cases hx : x = 0
    · simp only [q0, if_pos hx, abs_zero, Nat.cast_add, Nat.cast_one]
      positivity
    by_cases hr : q13 x < 1
    · have hi := abs_le.mp (ih (q13 x))
      simp only [q0, if_neg hx, if_pos hr]
      rw [abs_le]
      push_cast
      constructor <;> linarith
    · have hi := abs_le.mp (ih (2-q13 x))
      simp only [q0, if_neg hx, if_neg hr]
      rw [abs_le]
      push_cast
      constructor <;> linarith

lemma prefix_intervalIntegrable (t : ℕ) (a b : ℝ) :
    IntervalIntegrable (q0 t) volume a b := by
  have hc : IntervalIntegrable (fun _ : ℝ => (t : ℝ)) volume a b := intervalIntegrable_const
  apply hc.mono_fun' (q32 t).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using q24 t x)

lemma q76 (q : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    q13 ((2*((q : ℝ)+1)+y)⁻¹) = y := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hf : ⌊(2*((q : ℝ)+1)+y)/2⌋₊ = q+1 := by
    apply (Nat.floor_eq_iff (by linarith [hy.1])).mpr
    constructor <;> push_cast <;> linarith [hy.1,hy.2]
  unfold q13
  rw [inv_inv, hf]
  push_cast
  ring

lemma q68 (q : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    q13 ((2*((q : ℝ)+1)-y)⁻¹) = 2-y := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hf : ⌊(2*((q : ℝ)+1)-y)/2⌋₊ = q := by
    apply (Nat.floor_eq_iff (by linarith [hy.2])).mpr
    constructor <;> push_cast <;> linarith [hy.1,hy.2]
  unfold q13
  rw [inv_inv, hf]
  ring

lemma q78 (t q : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    q0 (t+1) ((2*((q : ℝ)+1)+y)⁻¹) = 1-q0 t y := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hn : (2*((q : ℝ)+1)+y)⁻¹ ≠ 0 := inv_ne_zero (by linarith [hy.1])
  rw [q0, if_neg hn, q76 q y hy, if_pos hy.2]

lemma q77 (t q : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    q0 (t+1) ((2*((q : ℝ)+1)-y)⁻¹) = 1+q0 t y := by
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hn : (2*((q : ℝ)+1)-y)⁻¹ ≠ 0 := inv_ne_zero (by linarith [hy.2])
  rw [q0, if_neg hn, q68 q y hy, if_neg (by linarith [hy.2] : ¬2-y<1),
    show 2-(2-y)=y by ring]


end
end ThetaLongHaul.RealECF

namespace ThetaLongHaul.TransferCone
noncomputable section
open Finset MeasureTheory

def transferFrom (d : ℕ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' q : ℕ, q11 (2*((q+d+1 : ℕ) : ℝ)) w y

lemma q19 (d q : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    Cone (q11 (2*((q+d+1 : ℕ) : ℝ)) w) := by
  have h : (1 : ℝ) ≤ ((q+d+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q+d+1 by omega)
  exact q23 (by linarith) hw

lemma q49 (d q : ℕ) {w : ℝ → ℝ} (hw : Cone w)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    q11 (2*((q+d+1 : ℕ) : ℝ)) w y ≤ w 1 * (((q+1 : ℕ) : ℝ)⁻¹)^2 := by
  let c : ℝ := 2*((q+d+1 : ℕ) : ℝ)
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hc : 2 ≤ c := by dsimp [c]; push_cast; linarith
  have hdom := q1 hc hy
  have hw1 : 0 ≤ w 1 := hw.1 1 (by norm_num)
  have htop : w ((c-y)⁻¹) ≤ w 1 := hw.2 hdom.1 (by norm_num) hdom.1.2
  have hbase : 0 < ((q+1 : ℕ) : ℝ) := by positivity
  have hcy : 0 < c-y := by linarith [hy.2]
  have horder : ((q+1 : ℕ) : ℝ) ≤ c-y := by dsimp [c]; push_cast; linarith [hy.2]
  have hinv : (c-y)⁻¹ ≤ ((q+1 : ℕ) : ℝ)⁻¹ := (inv_le_inv₀ hcy hbase).mpr horder
  have hsq : ((c-y)⁻¹)^2 ≤ (((q+1 : ℕ) : ℝ)⁻¹)^2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hcy.le) hinv 2
  have hmul := mul_le_mul htop hsq (sq_nonneg ((c-y)⁻¹)) hw1
  have hplus : 0 ≤ w ((c+y)⁻¹)*((c+y)⁻¹)^2 := mul_nonneg (hw.1 _ hdom.2) (sq_nonneg _)
  exact (sub_le_self _ hplus).trans hmul

lemma reciprocalSquare_summable : Summable (fun q : ℕ => (((q+1 : ℕ) : ℝ)⁻¹)^2) := by
  have h0 : Summable (fun q : ℕ => ((q : ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have h1 := (summable_nat_add_iff 1).mpr h0
  simpa only [inv_pow] using h1


end
end ThetaLongHaul.TransferCone


/-! Independently authored q11 integration lemmas; REAL_ECF_SKETCH.md contains
our derivation before Lean. ECF context: Lageler2024,
DOI10.1007/s12188-024-00283-3 (refereed); no external proof code.
The full real-prefix adjoint and prime-grid/tail bounds remain open. -/
namespace ThetaLongHaul.RealECF
noncomputable section
open MeasureTheory
open ThetaLongHaul.TransferCone
local instance : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
local instance : NormedSpace ℝ ℝ := NormedAlgebra.toNormedSpace ℝ

lemma q20 {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) (t : ℕ) :
    IntervalIntegrable (fun x => w x*q0 t x) volume 0 1 := by
  have hm : AEStronglyMeasurable (fun x => w x*q0 t x)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    hw.def'.aestronglyMeasurable.mul (q32 t).aestronglyMeasurable
  apply (hw.const_mul (t : ℝ)).mono_fun' hm
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact ⟨hx.1.le,hx.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp x hx')]
  exact (mul_le_mul_of_nonneg_left (q24 t x) (hp x hx')).trans_eq (mul_comm _ _)

lemma q8 {w : ℝ → ℝ} (hw : Cone w) (t : ℕ) :
    IntervalIntegrable (fun x => w x*q0 t x) volume 0 1 :=
  q20 hw.intervalIntegrable hw.1 t

def q12 (c : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := w ((c-x)⁻¹)*((c-x)⁻¹)^2

def q9 (c : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := w ((c+x)⁻¹)*((c+x)⁻¹)^2

lemma q36 {c : ℝ} (hc : 2 ≤ c) {w : ℝ → ℝ} (hw : Cone w) :
    Cone (q12 c w) := by
  have hf := hw.mul (Cone.id.pow 2)
  constructor
  · intro x hx
    have hd := (q1 hc hx).1
    exact hf.1 _ hd
  · intro x hx y hy hxy
    have hdx := (q1 hc hx).1
    have hdy := (q1 hc hy).1
    have hi : (c-x)⁻¹ ≤ (c-y)⁻¹ := by
      apply (inv_le_inv₀ (by linarith [hx.2]) (by linarith [hy.2])).mpr
      linarith
    exact hf.2 hdx hdy hi

lemma q27 {c : ℝ} (hc : 2 ≤ c) {w : ℝ → ℝ} (hw : Cone w) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q9 c w x) ∧
      AntitoneOn (q9 c w) (Set.Icc 0 1) := by
  have hf := hw.mul (Cone.id.pow 2)
  constructor
  · intro x hx
    have hd := (q1 hc hx).2
    exact hf.1 _ hd
  · intro x hx y hy hxy
    have hdx := (q1 hc hx).2
    have hdy := (q1 hc hy).2
    have hi : (c+y)⁻¹ ≤ (c+x)⁻¹ := by
      apply (inv_le_inv₀ (by linarith [hy.1]) (by linarith [hx.1])).mpr
      linarith
    exact hf.2 hdy hdx hi

lemma q45 {c : ℝ} (hc : 2 ≤ c) {w : ℝ → ℝ} (hw : Cone w) :
    IntervalIntegrable (q9 c w) volume 0 1 := by
  have hm : AntitoneOn (q9 c w) (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using (q27 hc hw).2
  exact hm.intervalIntegrable

lemma q61 {c x : ℝ} (hc : 2 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (c-y)⁻¹) (((c-x)⁻¹)^2) x := by
  have h := ((hasDerivAt_const x c).sub (hasDerivAt_id x)).inv (show c-x ≠ 0 by linarith [hx.2])
  simpa only [zero_sub,neg_neg,one_div,inv_pow] using! h

lemma q65 {c x : ℝ} (hc : 2 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (c+y)⁻¹) (-((c+x)⁻¹)^2) x := by
  have h := ((hasDerivAt_const x c).add (hasDerivAt_id x)).inv (show c+x ≠ 0 by linarith [hx.1])
  simpa only [zero_add,neg_div,one_div,inv_pow] using! h

lemma q66 {c : ℝ} (hc : 2 ≤ c) :
    ContinuousOn (fun y : ℝ => (c-y)⁻¹) (Set.uIcc 0 1) := by
  apply (continuous_const.sub continuous_id).continuousOn.inv₀
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change c-x ≠ 0
  linarith [hx.2]

lemma q69 {c : ℝ} (hc : 2 ≤ c) :
    ContinuousOn (fun y : ℝ => (c+y)⁻¹) (Set.uIcc 0 1) := by
  apply (continuous_const.add continuous_id).continuousOn.inv₀
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change c+x ≠ 0
  linarith [hx.1]

lemma q30 {c : ℝ} (hc : 2 ≤ c) (g : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..1, g ((c-y)⁻¹)*((c-y)⁻¹)^2) = ∫ x in c⁻¹..(c-1)⁻¹, g x := by
  have hd : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun y : ℝ => (c-y)⁻¹) (((c-x)⁻¹)^2) x := by
    intro x hx
    simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at hx
    exact q61 hc ⟨hx.1.le,hx.2.le⟩
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) (q66 hc) hd
    (fun x hx => sq_nonneg _)
  simpa only [Function.comp_def,sub_zero] using h

lemma q33 {c : ℝ} (hc : 2 ≤ c) (g : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..1, g ((c+y)⁻¹)*((c+y)⁻¹)^2) = ∫ x in (c+1)⁻¹..c⁻¹, g x := by
  have hd : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun y : ℝ => (c+y)⁻¹) (-((c+x)⁻¹)^2) x := by
    intro x hx
    simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at hx
    exact q65 hc ⟨hx.1.le,hx.2.le⟩
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) (q69 hc) hd
    (fun x hx => neg_nonpos.mpr (sq_nonneg _))
  have h' : -(∫ y in (0 : ℝ)..1, g ((c+y)⁻¹)*((c+y)⁻¹)^2) =
      ∫ x in c⁻¹..(c+1)⁻¹, g x := by
    simpa only [Function.comp_def,add_zero,mul_neg,intervalIntegral.integral_neg] using h
  have hs : (∫ x in c⁻¹..(c+1)⁻¹, g x) = -(∫ x in (c+1)⁻¹..c⁻¹, g x) := by
    rw [intervalIntegral.integral_symm]
  exact neg_injective (h'.trans hs)


lemma q5 {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  intro x hx
  change min a b ≤ x ∧ x ≤ max a b at hx
  change min (0 : ℝ) 1 ≤ x ∧ x ≤ max (0 : ℝ) 1
  constructor
  · rw [min_eq_left zero_le_one]
    exact (le_min ha.1 hb.1).trans hx.1
  · rw [max_eq_right zero_le_one]
    exact hx.2.trans (max_le ha.2 hb.2)

/-- Exact recurrence on one reciprocal cell. No equidistribution estimate is
used; endpoints have Lebesgue measure zero. -/
theorem q70 (q t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    (∫ x in (2*((q : ℝ)+1)+1)⁻¹..(2*((q : ℝ)+1)-1)⁻¹, w x*q0 (t+1) x) =
      (∫ x in (2*((q : ℝ)+1)+1)⁻¹..(2*((q : ℝ)+1)-1)⁻¹, w x) +
      ∫ y in (0 : ℝ)..1, q11 (2*((q : ℝ)+1)) w y*q0 t y := by
  let c : ℝ := 2*((q : ℝ)+1)
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hc : 2 ≤ c := by dsimp [c]; linarith
  have hwM := (q36 hc hw).intervalIntegrable
  have hwP := q45 hc hw
  have heM := q20 hwM (q36 hc hw).1 t
  have heP := q20 hwP (q27 hc hw).1 t
  have hmid : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [sub_zero] using (q1 hc (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).1
  have hlo : (c+1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    (q1 hc (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).2
  have hhi : (c-1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    (q1 hc (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).1
  have hEW := q8 hw (t+1)
  have heAdd := intervalIntegral.integral_add_adjacent_intervals
    (q5 hEW hlo hmid) (q5 hEW hmid hhi)
  have hwAdd := intervalIntegral.integral_add_adjacent_intervals
    (q5 hw.intervalIntegrable hlo hmid) (q5 hw.intervalIntegrable hmid hhi)
  have hEM : (∫ x in c⁻¹..(c-1)⁻¹, w x*q0 (t+1) x) =
      (∫ y in (0 : ℝ)..1, q12 c w y) +
        ∫ y in (0 : ℝ)..1, q12 c w y*q0 t y := by
    calc
      _ = ∫ y in (0 : ℝ)..1, (w ((c-y)⁻¹)*q0 (t+1) ((c-y)⁻¹))*((c-y)⁻¹)^2 :=
        (q30 hc _).symm
      _ = ∫ y in (0 : ℝ)..1, (q12 c w y+q12 c w y*q0 t y) := by
        apply intervalIntegral.integral_congr_uIoo
        intro y hy
        rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        have h := q77 t q y hy
        change q0 (t+1) ((c-y)⁻¹) = 1+q0 t y at h
        dsimp only
        rw [h]
        unfold q12
        ring
      _ = _ := intervalIntegral.integral_add hwM heM
  have hEP : (∫ x in (c+1)⁻¹..c⁻¹, w x*q0 (t+1) x) =
      (∫ y in (0 : ℝ)..1, q9 c w y) -
        ∫ y in (0 : ℝ)..1, q9 c w y*q0 t y := by
    calc
      _ = ∫ y in (0 : ℝ)..1, (w ((c+y)⁻¹)*q0 (t+1) ((c+y)⁻¹))*((c+y)⁻¹)^2 :=
        (q33 hc _).symm
      _ = ∫ y in (0 : ℝ)..1, (q9 c w y-q9 c w y*q0 t y) := by
        apply intervalIntegral.integral_congr_uIoo
        intro y hy
        rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        have h := q78 t q y hy
        change q0 (t+1) ((c+y)⁻¹) = 1-q0 t y at h
        dsimp only
        rw [h]
        unfold q9
        ring
      _ = _ := intervalIntegral.integral_sub hwP heP
  have hWM : (∫ x in c⁻¹..(c-1)⁻¹, w x) = ∫ y in (0 : ℝ)..1, q12 c w y :=
    (q30 hc w).symm
  have hWP : (∫ x in (c+1)⁻¹..c⁻¹, w x) = ∫ y in (0 : ℝ)..1, q9 c w y :=
    (q33 hc w).symm
  have hB : (∫ y in (0 : ℝ)..1, q11 c w y*q0 t y) =
      (∫ y in (0 : ℝ)..1, q12 c w y*q0 t y) -
        ∫ y in (0 : ℝ)..1, q9 c w y*q0 t y := by
    calc
      _ = ∫ y in (0 : ℝ)..1, (q12 c w y*q0 t y-q9 c w y*q0 t y) := by
        congr 1
        funext y
        unfold q11 q12 q9
        ring
      _ = _ := intervalIntegral.integral_sub heM heP
  change (∫ x in (c+1)⁻¹..(c-1)⁻¹, w x*q0 (t+1) x) =
    (∫ x in (c+1)⁻¹..(c-1)⁻¹, w x) + ∫ y in (0 : ℝ)..1, q11 c w y*q0 t y
  linarith


open Filter Topology Finset

def endpoint (N : ℕ) : ℝ := (2*(N : ℝ)+1)⁻¹

def q4 (w : ℝ → ℝ) (t q : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, q11 (2*((q : ℝ)+1)) w y*q0 t y

lemma q10 (N : ℕ) : endpoint N ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold endpoint
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr (by linarith)⟩

lemma q71 (N : ℕ) : (2*((N : ℝ)+1)+1)⁻¹ = endpoint (N+1) := by
  unfold endpoint
  push_cast
  congr 1 <;> ring

lemma q67 (N : ℕ) : (2*((N : ℝ)+1)-1)⁻¹ = endpoint N := by
  unfold endpoint
  congr 1 <;> ring

/-- Finite exact telescoping identity, before taking the endpoint limit. -/
theorem q59 (N t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    (∫ x in endpoint N..1, w x*q0 (t+1) x) =
      (∫ x in endpoint N..1, w x) + ∑ q ∈ range N, q4 w t q := by
  induction N with
  | zero => simp [endpoint]
  | succ N ih =>
    have hcell := q70 N t hw
    rw [q71,q67] at hcell
    change (∫ x in endpoint (N+1)..endpoint N, w x*q0 (t+1) x) =
      (∫ x in endpoint (N+1)..endpoint N, w x) + q4 w t N at hcell
    have he := q8 hw (t+1)
    have hEadd := intervalIntegral.integral_add_adjacent_intervals
      (q5 he (q10 (N+1)) (q10 N))
      (q5 he (q10 N) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
    have hWadd := intervalIntegral.integral_add_adjacent_intervals
      (q5 hw.intervalIntegrable (q10 (N+1)) (q10 N))
      (q5 hw.intervalIntegrable (q10 N) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
    rw [← hEadd,← hWadd,hcell,ih,sum_range_succ]
    ring

lemma q46 : Tendsto endpoint atTop (𝓝 (0 : ℝ)) := by
  apply squeeze_zero (fun N => (q10 N).1)
    (fun N => show endpoint N ≤ 1/((N : ℝ)+1) from ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold endpoint
  rw [one_div]
  apply (inv_le_inv₀ (by linarith) (by linarith)).mpr
  linarith

lemma q42 {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (N : ℕ) :
    ‖∫ x in (0 : ℝ)..endpoint N, f x‖ ≤ B*endpoint N := by
  have he := q10 N
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) (endpoint N), ‖f x‖ ≤ B := by
    intro x hx
    rw [Set.uIoc_of_le he.1] at hx
    exact hf x ⟨hx.1.le,hx.2.trans he.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [sub_zero,abs_of_nonneg he.1] using h

lemma q40 {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ B) :
    Tendsto (fun N => ∫ x in (0 : ℝ)..endpoint N, f x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun N => q42 hf N)
  simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul q46

lemma q22 {f : ℝ → ℝ} {B : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ B) :
    Tendsto (fun N => ∫ x in endpoint N..1, f x) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  have he (N : ℕ) : (∫ x in endpoint N..1, f x) =
      (∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..endpoint N, f x := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (q5 hi (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (q10 N))
      (q5 hi (q10 N) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
    linarith
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds.sub (q40 hf)

lemma q47 {w : ℝ → ℝ} (hw : Cone w) (t : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖w x*q0 t x‖ ≤ (t : ℝ)*w 1 := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.1 x hx)]
  have ht := hw.2 hx (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hx.2
  have h := mul_le_mul ht (q24 t x) (abs_nonneg _) (hw.1 1 (by norm_num))
  simpa only [mul_comm] using h


lemma q50 {w : ℝ → ℝ} (hw : Cone w) (t q : ℕ) :
    ‖q4 w t q‖ ≤ ((t : ℝ)*w 1)*(((q+1 : ℕ) : ℝ)⁻¹)^2 := by
  have hc : Cone (q11 (2*((q : ℝ)+1)) w) := by
    simpa only [Nat.add_zero,Nat.cast_add,Nat.cast_one] using q19 0 q hw
  have hb : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖q11 (2*((q : ℝ)+1)) w y*q0 t y‖ ≤ ((t : ℝ)*w 1)*(((q+1 : ℕ) : ℝ)⁻¹)^2 := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le,hy.2⟩
    have htop : q11 (2*((q : ℝ)+1)) w y ≤ w 1*(((q+1 : ℕ) : ℝ)⁻¹)^2 := by
      simpa only [Nat.add_zero,Nat.cast_add,Nat.cast_one] using q49 0 q hw y hy'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hc.1 y hy')]
    have hB : 0 ≤ w 1*(((q+1 : ℕ) : ℝ)⁻¹)^2 :=
      mul_nonneg (hw.1 1 (by norm_num)) (sq_nonneg _)
    have hm := mul_le_mul htop (q24 t y) (abs_nonneg _) hB
    calc
      _ ≤ (w 1*(((q+1 : ℕ) : ℝ)⁻¹)^2)*(t : ℝ) := hm
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [q4,sub_zero,abs_one,mul_one] using h

lemma q26 {w : ℝ → ℝ} (hw : Cone w) (t : ℕ) :
    Summable (q4 w t) := by
  have hn : Summable (fun q : ℕ => ‖q4 w t q‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => q50 hw t q)
      (reciprocalSquare_summable.mul_left ((t : ℝ)*w 1))
  exact hn.of_norm

/-- Exact full-q11 scalar recurrence, obtained without exchanging a full
operator and an integral. -/
theorem q25 (t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    (∫ x in (0 : ℝ)..1, w x*q0 (t+1) x) =
      (∫ x in (0 : ℝ)..1, w x) + ∑' q : ℕ, q4 w t q := by
  have hbW : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖w x‖ ≤ w 1 := by
    intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hw.1 x hx)]
    exact hw.2 hx (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hx.2
  have hL := q22 (q8 hw (t+1)) (q47 hw (t+1))
  have hW := q22 hw.intervalIntegrable hbW
  have hS := (q26 hw t).hasSum.tendsto_sum_nat
  have hR := hW.add hS
  have hR' : Tendsto (fun N => ∫ x in endpoint N..1, w x*q0 (t+1) x)
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, w x) + ∑' q : ℕ, q4 w t q)) := by
    have he : (fun N => ∫ x in endpoint N..1, w x*q0 (t+1) x) =
        (fun N => (∫ x in endpoint N..1, w x) + ∑ q ∈ range N, q4 w t q) := by
      funext N
      exact q59 N t hw
    rw [he]
    exact hR
  exact tendsto_nhds_unique hL hR'

/-- Every positive increasing weight has a nonnegative actual real ECF mean. -/
theorem q43 (t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    0 ≤ ∫ x in (0 : ℝ)..1, w x*q0 t x := by
  induction t generalizing w with
  | zero => simp [q0]
  | succ t ih =>
    rw [q25 t hw]
    apply add_nonneg (intervalIntegral.integral_nonneg (by norm_num) hw.1)
    apply tsum_nonneg
    intro q
    apply ih
    simpa only [Nat.add_zero,Nat.cast_add,Nat.cast_one] using q19 0 q hw


theorem q51 (t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    (∫ x in (0 : ℝ)..1, w x) + (∫ x in (0 : ℝ)..1, q3 w x*q0 t x) ≤
      ∫ x in (0 : ℝ)..1, w x*q0 (t+1) x := by
  have hs := Summable.sum_add_tsum_nat_add 2 (q26 hw t)
  have hfin : (∑ q ∈ range 2, q4 w t q) = q4 w t 0+q4 w t 1 := by
    simp [sum_range_succ]
  rw [hfin] at hs
  have htail : 0 ≤ ∑' q : ℕ, q4 w t (q+2) := by
    apply tsum_nonneg
    intro q
    apply q43 t
    simpa only [Nat.add_zero,Nat.cast_add,Nat.cast_one] using q19 0 (q+2) hw
  have h0 := q8 (q23 (by norm_num : (2 : ℝ) ≤ 2) hw) t
  have h1 := q8 (q23 (by norm_num : (2 : ℝ) ≤ 4) hw) t
  have hL : (∫ x in (0 : ℝ)..1, q3 w x*q0 t x) =
      (∫ x in (0 : ℝ)..1, q11 2 w x*q0 t x) +
        ∫ x in (0 : ℝ)..1, q11 4 w x*q0 t x := by
    simpa only [q3,add_mul] using intervalIntegral.integral_add h0 h1
  have hLI : (∫ x in (0 : ℝ)..1, q3 w x*q0 t x) =
      q4 w t 0+q4 w t 1 := by
    convert hL using 1 <;> norm_num [q4]
  have he := q25 t hw
  linarith

lemma q29 (f g : ℝ → ℝ) :
    q3 (fun x => f x+g x) = fun x => q3 f x+q3 g x := by
  funext x
  unfold q3 q11
  ring

def q6 : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _ => fun _ => 0
  | t+1, w => fun x => w x+q6 t (q3 w) x

lemma q58 (t : ℕ) {w : ℝ → ℝ} (hw : Cone w) : Cone (q6 t w) := by
  induction t generalizing w with
  | zero => simpa only [q6] using (Cone.const (le_refl (0 : ℝ)))
  | succ t ih => exact hw.add (ih (q15 hw))

lemma q52 (t : ℕ) (w : ℝ → ℝ) :
    q6 t (q3 w) = q3 (q6 t w) := by
  induction t generalizing w with
  | zero =>
    funext x
    simp only [q6,q3,q11]
    ring
  | succ t ih =>
    funext x
    change q3 w x+q6 t (q3 (q3 w)) x =
      q3 (fun y => w y+q6 t (q3 w) y) x
    rw [ih (q3 w),q29]

lemma q60 (t : ℕ) :
    q6 (t+1) (fun _ => 1) = fun x => 1+q18 t x := by
  induction t with
  | zero => funext x; simp [q6,q18]
  | succ t ih =>
    funext x
    change 1+q6 (t+1) (q3 (fun _ => 1)) x = 1+q18 (t+1) x
    rw [q52 (t+1) (fun _ => 1),ih,q29]
    simp only [q18] <;> ring

theorem q37 (t : ℕ) {w : ℝ → ℝ} (hw : Cone w) :
    (∫ x in (0 : ℝ)..1, q6 t w x) ≤ ∫ x in (0 : ℝ)..1, w x*q0 t x := by
  induction t generalizing w with
  | zero => simp [q6,q0]
  | succ t ih =>
    have hs := q51 t hw
    have hi := ih (q15 hw)
    have he : (∫ x in (0 : ℝ)..1, q6 (t+1) w x) =
        (∫ x in (0 : ℝ)..1, w x) + ∫ x in (0 : ℝ)..1, q6 t (q3 w) x := by
      change (∫ x in (0 : ℝ)..1, w x+q6 t (q3 w) x) = _
      exact intervalIntegral.integral_add hw.intervalIntegrable
        (q58 t (q15 hw)).intervalIntegrable
    rw [he]
    linarith

/-- Actual real ECF prefix means grow at least logarithmically. This is NOT a
fixed-prime-grid or signed-tail estimate, so it does not settle the theta root. -/
theorem q38 (t : ℕ) :
    1-(3/4)*Real.log (1-(q2 t)^2) ≤ ∫ x in (0 : ℝ)..1, q0 (t+1) x := by
  have h := q37 (t+1) (Cone.const (by norm_num : (0 : ℝ) ≤ 1))
  rw [q60] at h
  rw [intervalIntegral.integral_add intervalIntegrable_const (q48 t).intervalIntegrable] at h
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,one_mul] at h
  have hl := q44 t
  linarith

end
end ThetaLongHaul.RealECF


/-! Independently authored consequence of the checked logarithmic mean theorem.
See EVENTUAL_GROWTH_REDUCTION_SKETCH.md. No prime-grid/tail estimate is assumed. -/
namespace ThetaLongHaul.RealECF
noncomputable section
open Filter Topology MeasureTheory ThetaLongHaul.TransferCone

lemma criticalPoint_tendsto_one : Tendsto q2 atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  convert h using 1
  · funext t
    dsimp [q2]
    have hn : (t : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  · norm_num

lemma prefix_integral_unbounded (B : ℝ) : ∃ t : ℕ,
    B < ∫ x in (0 : ℝ)..1, q0 t x := by
  have hdpos : ∀ t : ℕ, 0 < 1-(q2 t)^2 := by
    intro t
    simpa using q28 (q2 t) 1 (q16 t)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have hd : Tendsto (fun t => 1-(q2 t)^2) atTop (𝓝 (0 : ℝ)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub (criticalPoint_tendsto_one.pow 2) using 1
    norm_num
  have hd' : Tendsto (fun t => 1-(q2 t)^2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_inf.mpr
    exact ⟨hd,tendsto_principal.mpr (Filter.Eventually.of_forall hdpos)⟩
  have hl := Real.tendsto_log_nhdsGT_zero.comp hd'
  have hs := hl.const_mul_atBot_of_neg (by norm_num : (-3/4 : ℝ) < 0)
  rcases (hs.eventually_gt_atTop B).exists with ⟨t,ht⟩
  refine ⟨t+1,?_⟩
  have hb := q38 t
  change B < (-3/4)*Real.log (1-(q2 t)^2) at ht
  linarith

end
end ThetaLongHaul.RealECF


namespace ThetaLongHaul.RealECF
lemma realPrefix_eq_explicit_rec (t : ℕ) (x : ℝ) : q0 t x =
    (Nat.rec (fun _ : ℝ => (0 : ℝ)) (fun _ f x =>
      let r := x⁻¹-2*(⌊x⁻¹/2⌋₊ : ℕ)
      if x=0 then 0 else if r<1 then 1-f r else 1+f (2-r)) t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [q0,q13,ih]
end ThetaLongHaul.RealECF

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H1 := by
  unfold OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H1
  simpa only [ThetaLongHaul.RealECF.realPrefix_eq_explicit_rec] using
    ThetaLongHaul.RealECF.prefix_integral_unbounded
