import OMAStatements.S_mo_209236
import Mathlib

/-
MathOverflow 209236, asked by Daniel Soudry. Proof by yxchen-leo with OpenAI Codex.
See the mathematical argument in Left to Solve notes 2592487, 2592529 and 2592559.
Thanks to strickvl for the statement, the through-five result and the lattice observation,
to brennanmceachran for the moment strategy in note 2499054 and to SirMacke for earlier cases.
The finite averaging here also relates to the independent work of alan008 on the first step.

Normalize the sum by multiplying by 2/sqrt(3). A hypothetical lower bound above -1
forces a large cubic and fourth moment contribution. But the contribution of every
six-direction orbit is small relative to its mass. Both estimates are uniform in the
number of frequencies. All numerical comparisons below use exact rational arithmetic.
-/


-- 1. Unit vectors, rotations and uniqueness of a chord from its nonzero midpoint.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def rot (u : Plane) : Plane :=
  ((-u.1 - √3*u.2)/2, (√3*u.1-u.2)/2)

def perp (u : Plane) : Plane := (-u.2,u.1)

def ch (u z : Plane) : ℂ := Complex.exp (↑(dot u z) * Complex.I)

def orbit (u : Plane) : Finset Plane :=
  {u,rot u,rot (rot u),-u,-rot u,-rot (rot u)}

lemma rt_sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
lemma rt_lo : 173205/100000 < √3 := by nlinarith [rt_sq, sqrt_nonneg 3]
lemma rt_hi : √3 < 173206/100000 := by nlinarith [rt_sq]

lemma dot_sym (u v : Plane) : dot u v = dot v u := by unfold dot; ring
lemma dot_add (u v w : Plane) : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring
lemma add_dot (u v w : Plane) : dot (u+v) w = dot u w + dot v w := by
  rw [dot_sym, dot_add,dot_sym w u,dot_sym w v]
lemma dot_smul (u v : Plane) (r : ℝ) : dot u (r • v) = r*dot u v := by
  simp [dot]; ring
lemma smul_dot (u v : Plane) (r : ℝ) : dot (r • u) v = r*dot u v := by
  rw [dot_sym,dot_smul,dot_sym v u]
@[simp] lemma dot_neg (u v : Plane) : dot u (-v) = -dot u v := by simp [dot] <;> ring
@[simp] lemma neg_dot (u v : Plane) : dot (-u) v = -dot u v := by simp [dot] <;> ring
@[simp] lemma dot_zero (u : Plane) : dot u 0 = 0 := by simp [dot] <;> ring
@[simp] lemma zero_dot (u : Plane) : dot 0 u = 0 := by simp [dot] <;> ring
lemma dot_nn (u : Plane) : 0 ≤ dot u u := by unfold dot; nlinarith
lemma dot_eq (u : Plane) (h : dot u u = 0) : u = 0 := by
  unfold dot at h
  ext <;> simp <;> nlinarith
lemma dot_unit {u : Plane} (hu : dot u u = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

@[simp] lemma rot_neg (u : Plane) : rot (-u) = -rot u := by
  ext <;> simp [rot] <;> ring

@[simp] lemma rot_dot (u v : Plane) : dot (rot u) (rot v) = dot u v := by
  simp only [dot,rot]
  linear_combination ((u.1*v.1+u.2*v.2)/4)*rt_sq

lemma dot_rot (u : Plane) : dot u (rot u) = -dot u u / 2 := by
  simp only [dot,rot]; ring
lemma rot2 (u : Plane) : rot (rot u) = -u - rot u := by
  ext <;> simp [rot]
  · linear_combination -(u.1/4)*rt_sq
  · linear_combination -(u.2/4)*rt_sq

@[simp] lemma rot3 (u : Plane) : rot (rot (rot u)) = u := by
  rw [rot2 (rot u),rot2 u]
  abel

lemma rot_total (u : Plane) : u + rot u + rot (rot u) = 0 := by
  rw [rot2]
  abel

lemma dot_rot2 (u : Plane) : dot u (rot (rot u)) = -dot u u / 2 := by
  rw [← rot_dot,rot3,dot_sym,dot_rot]

lemma rot_inj : Function.Injective rot := by
  intro a b h
  simpa using congrArg (fun w => rot (rot w)) h

lemma dot_lagrange (a b : Plane) :
    dot a b ^ 2 + dot a (perp b) ^ 2 = dot a a * dot b b := by
  simp only [dot,perp]
  ring

lemma dot_sq_le (a b : Plane) : dot a b ^ 2 ≤ dot a a * dot b b :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (dot_lagrange a b)

lemma dot_bridge (a b c : Plane) :
    dot a b * dot a c + dot a (perp b) * dot a (perp c) = dot a a * dot b c := by
  simp only [dot,perp]; ring

lemma perp_sq (a b : Plane) :
    dot a (perp b) ^ 2 = dot a a * dot b b - dot a b ^ 2 :=
  by linarith only [dot_lagrange a b]

lemma unit_antipodal {u v : Plane} (hu : dot u u = 1) (hv : dot v v = 1)
    (h : dot u v = -1) : u = -v := by
  exact eq_neg_of_add_eq_zero_left (dot_eq _ (by
    rw [add_dot,dot_add,dot_add,dot_sym v u,hu,hv,h]; norm_num))

lemma chord {a b c d : Plane} (ha : dot a a = 1) (hb : dot b b = 1)
    (hc : dot c c = 1) (hd : dot d d = 1)
    (hne : a+b ≠ 0) (h : a+b=c+d) : a = c ∨ a = d := by
  let w := a+b
  have hw : dot w w ≠ 0 := fun e => hne (dot_eq _ e)
  have ha' : 2*dot w a = dot w w := by
    unfold w
    rw [dot_add,add_dot,add_dot,ha,hb,dot_sym b a]
    ring
  have hc' : 2*dot w c = dot w w := by
    unfold w
    rw [h,dot_add,add_dot,add_dot,hc,hd,dot_sym d c]
    ring
  have hd' : 2*dot w d = dot w w := by
    unfold w
    rw [h,dot_add,add_dot,add_dot,hc,hd,dot_sym d c]
    ring
  have hper : dot w (perp c) + dot w (perp d) = 0 := by
    unfold w
    rw [h]; simp only [dot,perp,Prod.fst_add,Prod.snd_add]; ring
  have inj : ∀ z : Plane, dot z z = 1 → 2*dot w z = dot w w →
      dot w (perp a) = dot w (perp z) → a=z := by
    intro z hz hz' he
    have e := dot_bridge w a z
    have e' : dot w a = dot w z := by linarith
    rw [he,e'] at e
    have h1 : dot a z = 1 := by
      apply mul_left_cancel₀ hw
      linarith only [e,dot_lagrange w z,congrArg (fun r : ℝ => dot w w * r) hz]
    apply sub_eq_zero.mp
    apply dot_eq
    rw [sub_eq_add_neg,add_dot,dot_add,dot_add,dot_neg,neg_dot,neg_dot,dot_neg,
      dot_sym z a,ha,hz,h1]; norm_num
  have e1 : dot w a = dot w c := by linarith
  have es : dot w (perp a)^2 = dot w (perp c)^2 := by
    rw [perp_sq,perp_sq,ha,hc,e1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp es with e|e
  · exact Or.inl (inj _ hc hc' e)
  · exact Or.inr (inj _ hd hd' (by linarith))

@[simp] lemma ch_zero (v : Plane) : ch v 0 = 1 := by simp [ch]
@[simp] lemma zero_ch (v : Plane) : ch 0 v = 1 := by simp [ch]
lemma ch_add (u x y : Plane) : ch u (x+y) = ch u x * ch u y := by
  simp [ch,dot_add,add_mul,Complex.exp_add]
lemma add_ch (u v x : Plane) : ch (u+v) x = ch u x * ch v x := by
  simp [ch,add_dot,add_mul,Complex.exp_add]
lemma ch_re (u v : Plane) : (ch u v).re = Real.cos (dot u v) := by
  simp [ch,Complex.exp_ofReal_mul_I_re]
lemma ch_im (u v : Plane) : (ch u v).im = Real.sin (dot u v) := by
  simp [ch,Complex.exp_ofReal_mul_I_im]
lemma neg_ch (u v : Plane) : ch (-u) v = star (ch u v) := by
  apply Complex.ext <;> simp [ch_re,ch_im]
lemma ch_neg (u v : Plane) : ch u (-v) = star (ch u v) := by
  apply Complex.ext <;> simp [ch_re,ch_im]
lemma ch_norm (u v : Plane) : ‖ch u v‖ = 1 := by
  simp [ch]
lemma ch_neg_add (u v : Plane) : ch u v + ch u (-v) = ↑(2*Real.cos (dot u v)) := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,ch_re,ch_im,dot_neg,Real.cos_neg,Real.sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring

end HexWave
end

-- 2. Positive averages that annihilate a prescribed finite list of characters.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

structure Mean (H : AddSubgroup Plane) where
  L : (Plane → ℂ) →ₗ[ℂ] ℂ
  one : L (fun _ => 1) = 1
  pos : ∀ f, (∀ z ∈ H, 0 < (f z).re) → 0 < (L f).re
  cong : ∀ f g, (∀ z ∈ H, f z = g z) → L f = L g

def Bad (H : AddSubgroup Plane) (u : Plane) : Prop :=
  ∃ z ∈ H, Real.cos (dot u z) ≠ 1

def ExactOn {H : AddSubgroup Plane} (m : Mean H) (s : Finset Plane) : Prop :=
  ∀ u ∈ s, Bad H u → m.L (ch u) = 0

lemma Mean.cst {H : AddSubgroup Plane} (m : Mean H) (c : ℂ) :
    m.L (fun _ => c) = c := by
  have h := m.L.map_smul c (fun _ => (1:ℂ))
  rw [m.one,smul_eq_mul,mul_one] at h
  simpa only [Pi.smul_def, smul_eq_mul,mul_one] using h

lemma Mean.scale {H : AddSubgroup Plane} (m : Mean H) (c : ℂ) (f : Plane → ℂ) :
    m.L (fun z => c*f z) = c*m.L f := m.L.map_smul c f

lemma Mean.sum {H : AddSubgroup Plane} (m : Mean H) {I : Type} (s : Finset I)
    (f : I → Plane → ℂ) :
    m.L (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, m.L (f i) := by
  rw [← map_sum]
  congr 1
  funext z
  simp only [Finset.sum_apply]

lemma Mean.nn {H : AddSubgroup Plane} (m : Mean H) (f : Plane → ℂ)
    (h : ∀ z ∈ H, 0 ≤ (f z).re) : 0 ≤ (m.L f).re := by
  by_contra! ht
  let c : ℂ := ↑(-(m.L f).re)
  have h' := m.pos (f + fun _ => c) (by
    intro z hz
    simpa [c] using add_pos_of_nonneg_of_pos (h z hz) (neg_pos.mpr ht))
  rw [map_add,m.cst] at h'
  simp [c] at h'

lemma nonpos_char {H : AddSubgroup Plane} {u : Plane} (h : Bad H u) :
    ∃ z ∈ H, Real.cos (dot u z) ≤ 0 := by
  obtain ⟨z,hz,hn⟩ := h
  have d : 0 < 1 - Real.cos (dot u z) := sub_pos.mpr (lt_of_le_of_ne (cos_le_one _) hn)
  by_contra! hp
  have step (n : ℕ) : ∃ w ∈ H, (n+1:ℝ)*(1-Real.cos (dot u z)) ≤ 1-Real.cos (dot u w) := by
    induction n with
    | zero => exact ⟨z,hz,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      refine ⟨w+w,H.add_mem hw hw,?_⟩
      rw [dot_add,← two_mul,cos_two_mul,Nat.cast_succ]
      have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) d.le
      have he := mul_nonneg (hp w hw).le (sub_nonneg.mpr (cos_le_one (dot u w)))
      linarith only [hw',hn',he]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-Real.cos (dot u z)))
  obtain ⟨w,hw,h1⟩ := step k
  have h2 := (div_lt_iff₀ d).mp hk
  linarith only [h1,h2,d,hp w hw]

def shiftedMean {H : AddSubgroup Plane} (m : Mean H) (s : Plane) :
    (Plane → ℂ) →ₗ[ℂ] ℂ where
  toFun f := m.L (fun z => f (z+s))
  map_add' f g := m.L.map_add (fun z => f (z+s)) (fun z => g (z+s))
  map_smul' k f := m.L.map_smul k (fun z => f (z+s))

lemma shiftedMean_ch {H : AddSubgroup Plane} (m : Mean H) (s u : Plane) :
    shiftedMean m s (ch u) = ch u s * m.L (ch u) := by
  change m.L (fun z => ch u (z+s)) = _
  simp_rw [ch_add, mul_comm _ (ch u s)]
  exact m.scale _ _

def filterMean {H : AddSubgroup Plane} (m : Mean H) (s : Plane) (hs : s ∈ H)
    (r : ℝ) (hr : 0 ≤ r) : Mean H where
  L := ((↑(2+r):ℂ)⁻¹) • (shiftedMean m s + shiftedMean m (-s) + (r:ℂ) • m.L)
  one := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    change (↑(2+r):ℂ)⁻¹ * (m.L (fun _ => 1) + m.L (fun _ => 1) + ↑r*m.L (fun _ => 1)) = 1
    rw [m.one,mul_one,one_add_one_eq_two]
    have he : (2:ℂ) + ↑r = ↑(2+r:ℝ) := by push_cast; rfl
    rw [he]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (show 2+r ≠ 0 by linarith))
  pos f h := by
    have a := m.pos (fun z => f (z+s)) (fun z hz => h _ (H.add_mem hz hs))
    have b := m.pos (fun z => f (z+ -s)) (fun z hz => h _ (H.add_mem hz (H.neg_mem hs)))
    have c := m.pos f h
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.add_re,zero_mul,sub_zero]
    exact mul_pos (by positivity : 0 < (2+r)⁻¹) (add_pos_of_pos_of_nonneg (add_pos a b) (mul_nonneg hr c.le))
  cong f g h := by
    have h1 (v : Plane) (hv : v ∈ H) : shiftedMean m v f = shiftedMean m v g :=
      m.cong (fun z => f (z+v)) (fun z => g (z+v)) (fun z hz => h _ (H.add_mem hz hv))
    simp only [LinearMap.smul_apply, LinearMap.add_apply,h1 s hs,h1 (-s) (H.neg_mem hs),
      m.cong f g h]

lemma mean_exists (H : AddSubgroup Plane) (s : Finset Plane) :
    ∃ m : Mean H, ExactOn m s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let m : Mean H := {
      L := LinearMap.proj 0
      one := rfl
      pos := fun f h => h _ H.zero_mem
      cong := fun f g e => e _ H.zero_mem
    }
    exact ⟨m, by simp [ExactOn]⟩
  | @insert u s _ ih =>
    obtain ⟨m,h⟩ := ih
    by_cases hu : Bad H u
    · obtain ⟨v,hv,hc⟩ := nonpos_char hu
      refine ⟨filterMean m v hv (-2*cos (dot u v)) (by linarith), ?_⟩
      intro w hw hb
      simp only [filterMean, LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,shiftedMean_ch]
      rcases mem_insert.mp hw with rfl|hw
      · rw [← add_mul,ch_neg_add]
        push_cast
        ring
      · rw [h _ hw hb]
        ring
    refine ⟨m,?_⟩
    intro w hw hb
    rcases mem_insert.mp hw with rfl|hw
    · exact (hu hb).elim
    exact h _ hw hb

end HexWave
end

-- 3. Exact polynomial positivity certificates used in the gradient argument.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def q (t : ℝ) : ℝ :=
  (671655 + 29803 * t - 11489 * t ^ 2 + 5400 * t ^ 3 - 1818 * t ^ 4 + 267 * t ^ 5) / 1000000

def gp (t : ℝ) : ℝ :=
  (2163980 - 2622692 * t - 201219 * t ^ 2 + 120352 * t ^ 3 - 74595 * t ^ 4 + 26622 * t ^ 5 - 3738 * t ^ 6) / 2000000

def gpp (t : ℝ) : ℝ :=
  (-1311346 - 201219 * t + 180528 * t ^ 2 - 149190 * t ^ 3 + 66555 * t ^ 4 - 11214 * t ^ 5) / 1000000

def hp (t : ℝ) : ℝ :=
  (31358 - 113085 * t + 104787 * t ^ 2 - 5574 * t ^ 3 + 1205 * t ^ 4) / 100000

def hpInt (t : ℝ) : ℝ :=
  (62716 * t - 113085 * t ^ 2 + 69858 * t ^ 3 - 2787 * t ^ 4 + 482 * t ^ 5) / 200000

def tgt (t : ℝ) : ℝ :=
  (1605 - 4674 * t + 6 * t ^ 2 + 7000 * t ^ 3 - 3000 * t ^ 4) / 3000

def major (t : ℝ) : ℝ := (1+t)*(5/2-t)*q t

set_option maxHeartbeats 5500000 in
lemma q_pos (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 5/2) :
    0 < q t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : q t = 311439/1000000 +
        (9966048 * (5/2 - t) ^ 5
        + 58520096 * (t - (-1)) * (5/2 - t) ^ 4
        + 118243240 * (t - (-1)) ^ 2 * (5/2 - t) ^ 3
        + 124318848 * (t - (-1)) ^ 3 * (5/2 - t) ^ 2
        + 63017414 * (t - (-1)) ^ 4 * (5/2 - t)
        + 12875227 * (t - (-1)) ^ 5) / 16807000000 := by
    unfold q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ (-1/4)) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ (-1/4) - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 287922204362789/360448000000000000 +
        (13023064779759718912 * ((-1/4) - t) ^ 12
        + 98890526371652491264 * (t - (-1)) * ((-1/4) - t) ^ 11
        + 326538236538262234112 * (t - (-1)) ^ 2 * ((-1/4) - t) ^ 10
        + 608175193078562650112 * (t - (-1)) ^ 3 * ((-1/4) - t) ^ 9
        + 688833609419957472768 * (t - (-1)) ^ 4 * ((-1/4) - t) ^ 8
        + 470805218095562059776 * (t - (-1)) ^ 5 * ((-1/4) - t) ^ 7
        + 177826408674373527552 * (t - (-1)) ^ 6 * ((-1/4) - t) ^ 6
        + 38917868519309463552 * (t - (-1)) ^ 7 * ((-1/4) - t) ^ 5
        + 31558055675468891712 * (t - (-1)) ^ 8 * ((-1/4) - t) ^ 4
        + 36085557101160570784 * (t - (-1)) ^ 9 * ((-1/4) - t) ^ 3
        + 19802932613718164152 * (t - (-1)) ^ 10 * ((-1/4) - t) ^ 2
        + 5269455684386776616 * (t - (-1)) ^ 11 * ((-1/4) - t)
        + 561512121498704087 * (t - (-1)) ^ 12) / 1948617000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos1 (t : ℝ) (hl : (-1/4) ≤ t) (hu : t ≤ 1) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - (-1/4) := sub_nonneg.mpr hl
  have b : 0 ≤ 1 - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 4599828789397/2816000000000000 +
        (1530498153587938437 * (1 - t) ^ 12
        + 25709426711043623384 * (t - (-1/4)) * (1 - t) ^ 11
        + 172613483221160013032 * (t - (-1/4)) ^ 2 * (1 - t) ^ 10
        + 588497805844425855840 * (t - (-1/4)) ^ 3 * (1 - t) ^ 9
        + 1161673106730409775040 * (t - (-1/4)) ^ 4 * (1 - t) ^ 8
        + 1418556851907027554304 * (t - (-1/4)) ^ 5 * (1 - t) ^ 7
        + 1103347073895533907968 * (t - (-1/4)) ^ 6 * (1 - t) ^ 6
        + 557462432257192771584 * (t - (-1/4)) ^ 7 * (1 - t) ^ 5
        + 198943249275823472640 * (t - (-1/4)) ^ 8 * (1 - t) ^ 4
        + 66319963499222794240 * (t - (-1/4)) ^ 9 * (1 - t) ^ 3
        + 24000642902918561792 * (t - (-1/4)) ^ 10 * (1 - t) ^ 2
        + 6269941014216310784 * (t - (-1/4)) ^ 11 * (1 - t)
        + 709707203353444352 * (t - (-1/4)) ^ 12) / 2685546875000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma d_pos2 (t : ℝ) (hl : 1 ≤ t) (hu : t ≤ 5/2) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  have a : 0 ≤ t - 1 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t = 58570281650341/112640000000000000 +
        (1117187540819638 * (5/2 - t) ^ 12
        + 16697088516239496 * (t - 1) * (5/2 - t) ^ 11
        + 113224163271803628 * (t - 1) ^ 2 * (5/2 - t) ^ 10
        + 427990285111218280 * (t - 1) ^ 3 * (5/2 - t) ^ 9
        + 955944548899903530 * (t - 1) ^ 4 * (5/2 - t) ^ 8
        + 1261264685659322256 * (t - 1) ^ 5 * (5/2 - t) ^ 7
        + 917690229931509672 * (t - 1) ^ 6 * (5/2 - t) ^ 6
        + 297711396772572816 * (t - 1) ^ 7 * (5/2 - t) ^ 5
        + 57984578833837590 * (t - 1) ^ 8 * (5/2 - t) ^ 4
        + 123736619384557300 * (t - 1) ^ 9 * (5/2 - t) ^ 3
        + 112345077525280578 * (t - 1) ^ 10 * (5/2 - t) ^ 2
        + 31752122496485316 * (t - 1) ^ 11 * (5/2 - t)
        + 860998007758693 * (t - 1) ^ 12) / 29229255000000000000 := by
    unfold major q gp gpp
    ring
  rw [e]
  positivity

lemma d_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < (t+gp t)*(2*t+gp t)-(2+gpp t)*major t := by
  by_cases c0 : t ≤ (-1/4)
  · exact d_pos0 t hl c0
  by_cases c1 : t ≤ 1
  · exact d_pos1 t (le_of_not_ge c0) c1
  exact d_pos2 t (le_of_not_ge c1) hu

set_option maxHeartbeats 5500000 in
lemma h_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 1/2) :
    0 < hp t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 1/2 - t := sub_nonneg.mpr hu
  have e : hp t = 6253/3200000 +
        (8186035 * (1/2 - t) ^ 4
        + 16222492 * (t - (-1)) * (1/2 - t) ^ 3
        + 8820474 * (t - (-1)) ^ 2 * (1/2 - t) ^ 2
        + 595060 * (t - (-1)) ^ 3 * (1/2 - t)
        + 6253 * (t - (-1)) ^ 4) / 16200000 := by
    unfold hp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma h_pos1 (t : ℝ) (hl : 1/2 ≤ t) (hu : t ≤ 57/100) :
    0 < hp t := by
  have a : 0 ≤ t - 1/2 := sub_nonneg.mpr hl
  have b : 0 ≤ 57/100 - t := sub_nonneg.mpr hu
  have e : hp t = 3861631/100000000000 +
        (7739017380 * (57/100 - t) ^ 4
        + 14329669520 * (t - 1/2) * (57/100 - t) ^ 3
        + 6181787280 * (t - 1/2) ^ 2 * (57/100 - t) ^ 2
        + 308930480 * (t - 1/2) ^ 3 * (57/100 - t)
        + 718373981 * (t - 1/2) ^ 4) / 48020000 := by
    unfold hp
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma h_pos2 (t : ℝ) (hl : 57/100 ≤ t) (hu : t ≤ 5/2) :
    0 < hp t := by
  have a : 0 ≤ t - 57/100 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : hp t = 795606601/4000000000000 +
        (795606601 * (5/2 - t) ^ 4
        + 144599892316 * (t - 57/100) * (5/2 - t) ^ 3
        + 14971704182394 * (t - 57/100) ^ 2 * (5/2 - t) ^ 2
        + 28699967573596 * (t - 57/100) ^ 3 * (5/2 - t)
        + 14540836893399 * (t - 57/100) ^ 4) / 55499520040000 := by
    unfold hp
    ring
  rw [e]
  positivity

lemma h_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < hp t := by
  by_cases c0 : t ≤ 1/2
  · exact h_pos0 t hl c0
  by_cases c1 : t ≤ 57/100
  · exact h_pos1 t (le_of_not_ge c0) c1
  exact h_pos2 t (le_of_not_ge c1) hu

set_option maxHeartbeats 5500000 in
lemma gap_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 21/20) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 21/20 - t := sub_nonneg.mpr hu
  have e : tgt t - major t*hp t + t*hpInt t = 11578507010579/13200000000000000 +
        (733895608211671040000000 * (21/20 - t) ^ 11
        + 22505843715066173440000000 * (t - (-1)) * (21/20 - t) ^ 10
        + 6521015148358092800000000 * (t - (-1)) ^ 2 * (21/20 - t) ^ 9
        + 23785809680998407680000000 * (t - (-1)) ^ 3 * (21/20 - t) ^ 8
        + 329247844744550900608000000 * (t - (-1)) ^ 4 * (21/20 - t) ^ 7
        + 681974921774586528281600000 * (t - (-1)) ^ 5 * (21/20 - t) ^ 6
        + 613230961717094831207680000 * (t - (-1)) ^ 6 * (21/20 - t) ^ 5
        + 292616031213301150056944000 * (t - (-1)) ^ 7 * (21/20 - t) ^ 4
        + 93388975721841103458642400 * (t - (-1)) ^ 8 * (21/20 - t) ^ 3
        + 31615893962465579250313720 * (t - (-1)) ^ 9 * (21/20 - t) ^ 2
        + 9427804139861145126965954 * (t - (-1)) ^ 10 * (21/20 - t)
        + 1220593466226805000720525 * (t - (-1)) ^ 11) / 363217160932723971060000000000 := by
    unfold major tgt hp hpInt q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma gap_pos1 (t : ℝ) (hl : 21/20 ≤ t) (hu : t ≤ 5/2) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  have a : 0 ≤ t - 21/20 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : tgt t - major t*hp t + t*hpInt t = 4215784118803/844800000000000000 +
        (1338482852556125480720525 * (5/2 - t) ^ 11
        + 17551677126175370203726624 * (t - 21/20) * (5/2 - t) ^ 10
        + 104136790686765959990890220 * (t - 21/20) ^ 2 * (5/2 - t) ^ 9
        + 357037956402629135614376000 * (t - 21/20) ^ 3 * (5/2 - t) ^ 8
        + 760651690604813303749156000 * (t - 21/20) ^ 4 * (5/2 - t) ^ 7
        + 1018138797480978621625760000 * (t - 21/20) ^ 5 * (5/2 - t) ^ 6
        + 823882407368173617626800000 * (t - 21/20) ^ 6 * (5/2 - t) ^ 5
        + 353949910187626606832000000 * (t - 21/20) ^ 7 * (5/2 - t) ^ 4
        + 48897707838273630820000000 * (t - 21/20) ^ 8 * (5/2 - t) ^ 3
        + 37098900245466400000000 * (t - 21/20) ^ 9 * (5/2 - t) ^ 2
        + 13880883036951056720000000 * (t - 21/20) ^ 10 * (5/2 - t)
        + 6098429474540991520000000 * (t - 21/20) ^ 11) / 8052336445365847140000000000 := by
    unfold major tgt hp hpInt q
    ring
  rw [e]
  positivity

lemma gap_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < tgt t - major t*hp t + t*hpInt t := by
  by_cases c0 : t ≤ 21/20
  · exact gap_pos0 t hl c0
  exact gap_pos1 t (le_of_not_ge c0) hu

set_option maxHeartbeats 5500000 in
lemma bnd_pos0 (t : ℝ) (hl : (-1) ≤ t) (hu : t ≤ 1/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  have a : 0 ≤ t - (-1) := sub_nonneg.mpr hl
  have b : 0 ≤ 1/2 - t := sub_nonneg.mpr hu
  have e : 9/4 - 11/20*(1+t)-(5/2-t)*q t = 31123/16000000 +
        (4350836 * (1/2 - t) ^ 6
        + 7031736 * (t - (-1)) * (1/2 - t) ^ 5
        + 1867380 * (t - (-1)) ^ 2 * (1/2 - t) ^ 4
        + 3656656 * (t - (-1)) ^ 3 * (1/2 - t) ^ 3
        + 13366818 * (t - (-1)) ^ 4 * (1/2 - t) ^ 2
        + 12192999 * (t - (-1)) ^ 5 * (1/2 - t)
        + 3491000 * (t - (-1)) ^ 6) / 729000000 := by
    unfold q
    ring
  rw [e]
  positivity

set_option maxHeartbeats 5500000 in
lemma bnd_pos1 (t : ℝ) (hl : 1/2 ≤ t) (hu : t ≤ 5/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  have a : 0 ≤ t - 1/2 := sub_nonneg.mpr hl
  have b : 0 ≤ 5/2 - t := sub_nonneg.mpr hu
  have e : 9/4 - 11/20*(1+t)-(5/2-t)*q t = 903873/32000000 +
        (903873 * (5/2 - t) ^ 6
        + 11258572 * (t - 1/2) * (5/2 - t) ^ 5
        + 46971941 * (t - 1/2) ^ 2 * (5/2 - t) ^ 4
        + 90654320 * (t - 1/2) ^ 3 * (5/2 - t) ^ 3
        + 91581979 * (t - 1/2) ^ 4 * (5/2 - t) ^ 2
        + 46494212 * (t - 1/2) ^ 5 * (5/2 - t)
        + 9496127 * (t - 1/2) ^ 6) / 2048000000 := by
    unfold q
    ring
  rw [e]
  positivity

lemma bnd_pos (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    0 < 9/4 - 11/20*(1+t)-(5/2-t)*q t := by
  by_cases c0 : t ≤ 1/2
  · exact bnd_pos0 t hl c0
  exact bnd_pos1 t (le_of_not_ge c0) hu

lemma gp_end : -(5/2:ℝ) < gp (5/2) ∧ gp (5/2) < 0 := by
  norm_num [gp]

lemma major_bnd {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 5/2) :
    major t ≤ 9/4 * (1+t) - 11/20 * (1+t)^2 := by
  unfold major
  nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (bnd_pos t hl hu).le]

end HexWave
end

-- 4. Differentiation and the scalar obstruction to first contact.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma major_der (t : ℝ) : HasDerivAt major (gp t) t := by
  have e := (((((((((hasDerivAt_const (x := t) (3358275 : ℝ)).add
    ((hasDerivAt_id' t).const_mul (2163980:ℝ))).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1311346:ℝ))).sub
    (((hasDerivAt_id' t).pow 3).const_mul (67073:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (30088:ℝ))).sub
    (((hasDerivAt_id' t).pow 5).const_mul (14919:ℝ))).add
    (((hasDerivAt_id' t).pow 6).const_mul (4437:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (534:ℝ))).div_const (2000000:ℝ))
  convert e using 1
  all_goals first | rfl | (funext y; unfold major q; simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]; ring) | (unfold gp; ring)

lemma gp_der (t : ℝ) : HasDerivAt gp (gpp t) t := by
  have e := ((((((((hasDerivAt_const (x := t) (2163980 : ℝ)).sub
    ((hasDerivAt_id' t).const_mul (2622692:ℝ))).sub
    (((hasDerivAt_id' t).pow 2).const_mul (201219:ℝ))).add
    (((hasDerivAt_id' t).pow 3).const_mul (120352:ℝ))).sub
    (((hasDerivAt_id' t).pow 4).const_mul (74595:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (26622:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (3738:ℝ))).div_const (2000000:ℝ))
  convert e using 1
  all_goals first | rfl | (funext y; unfold gp; simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]; ring) | (unfold gpp; ring)

lemma hpInt_der (t : ℝ) : HasDerivAt hpInt (hp t) t := by
  have e := (((((((hasDerivAt_id' t).const_mul (62716:ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (113085:ℝ))).add
    (((hasDerivAt_id' t).pow 3).const_mul (69858:ℝ))).sub
    (((hasDerivAt_id' t).pow 4).const_mul (2787:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (482:ℝ))).div_const (200000:ℝ))
  convert e using 1
  all_goals first | rfl | (funext y; unfold hpInt; simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]; ring) | (unfold hp; ring)

lemma at_max_second {f f' : ℝ → ℝ} {x a : ℝ}
    (h : IsLocalMax f x) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hdd : HasDerivAt f' a x) : f' x = 0 ∧ a ≤ 0 := by
  have h1 := h.hasDerivAt_eq_zero (hd x)
  refine ⟨h1, ?_⟩
  by_contra! h2
  have he : deriv f = f' := funext fun y => (hd y).deriv
  have h3 : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos
    (by rw [he,hdd.deriv]; exact h2) (he.symm ▸ h1) (hd x).continuousAt
  have loc : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h, h3] with t ht hu using le_antisymm ht hu
  have e := loc.deriv.deriv_eq
  rw [he,hdd.deriv] at e
  simp at e
  exact h2.ne' e

lemma no_contact {t X Y A B C : ℝ} (lo : -1 < t) (hi : t ≤ 5/2)
    (val : X^2+Y^2 = major t) (trace : A+C = -t)
    (e1 : 2*(A*X+B*Y) = gp t*X) (e2 : 2*(B*X+C*Y) = gp t*Y)
    (lap : 2*(A^2+2*B^2+C^2)-2*major t-gpp t*major t+t*gp t ≤ 0) :
    False := by
  rcases hi.eq_or_lt with he|ht
  · subst t
    have hm : major (5/2) = 0 := by unfold major; ring
    rw [hm] at lap
    nlinarith only [lap, gp_end.1, sq_nonneg (A-C), sq_nonneg B,
      congrArg (fun r : ℝ => r^2) trace]
  have hv : 0 < X^2+Y^2 := by
    rw [val]
    unfold major
    exact mul_pos (mul_pos (by linarith) (by linarith)) (q_pos _ lo.le ht.le)
  have det : (2*A-gp t)*(2*C-gp t)-4*B^2 = 0 := by
    apply (mul_eq_zero.mp (show ((2*A-gp t)*(2*C-gp t)-4*B^2)*(X^2+Y^2) = 0 from ?_)).resolve_right hv.ne'
    linear_combination ((2*C-gp t)*X-2*B*Y)*e1 + ((2*A-gp t)*Y-2*B*X)*e2
  have e : (t+gp t)*(2*t+gp t)-(2+gpp t)*major t =
      2*(A^2+2*B^2+C^2)-2*major t-gpp t*major t+t*gp t := by
    linear_combination det - 2*(A+C-t-gp t)*trace
  exact (d_pos _ lo.le ht.le).not_ge (e.trans_le lap)

end HexWave
end

-- 5. The Helmholtz equation and directional derivatives of a finite plane wave.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

abbrev Coefs := Plane → ℂ

def ex : Plane := (1,0)
def ey : Plane := (0,1)
def spec (s : Finset Plane) (c : Coefs) (z : Plane) := ∑ v ∈ s, c v * ch v z
def val (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ := (spec s c z).re
def dif (d : Plane) (c : Coefs) (v : Plane) : ℂ := c v * (↑(dot v d) * Complex.I)
def trans (c : Coefs) (z : Plane) (v : Plane) : ℂ := c v * ch v z
def energy (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ :=
  val s (dif ex c) z ^ 2 + val s (dif ey c) z ^ 2
def defect (s : Finset Plane) (c : Coefs) (z : Plane) : ℝ :=
  energy s c z - major (val s c z)
def dd (s : Finset Plane) (c : Coefs) (z d : Plane) : ℝ :=
  2 * (val s (dif ex c) z * val s (dif d (dif ex c)) z +
       val s (dif ey c) z * val s (dif d (dif ey c)) z) -
    gp (val s c z) * val s (dif d c) z

lemma ch_der (u z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ch u (z+r • d))
      (ch u (z+t • d) * (↑(dot u d)*Complex.I)) t := by
  have e := (((((hasDerivAt_id' t).mul_const (dot u d)).const_add
    (dot u z)).ofReal_comp).mul_const Complex.I).cexp
  simpa only [ch,dot_add,dot_smul,one_mul] using e

lemma spec_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spec s c (z+r • d))
      (spec s (dif d c) (z+t • d)) t := by
  unfold spec
  refine HasDerivAt.fun_sum (u := s)
    (A := fun v (r : ℝ) => c v * ch v (z+r • d))
    (A' := fun v => dif d c v * ch v (z+t • d)) ?_
  intro v _
  convert (ch_der v z d t).const_mul (c v) using 1
  all_goals first | rfl | (unfold dif; ring)

lemma val_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => val s c (z+r • d))
      (val s (dif d c) (z+t • d)) t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (spec_der s c z d t)

lemma dif_comm (x y : Plane) (c : Coefs) : dif x (dif y c) = dif y (dif x c) := by
  funext v; simp only [dif]; ring

lemma val_lap {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1) (c : Coefs) (z : Plane) :
    val s (dif ex (dif ex c)) z + val s (dif ey (dif ey c)) z = -val s c z := by
  unfold val spec
  rw [← Complex.add_re,← Complex.neg_re,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro v hv
  have e := hs v hv
  have e' : (v.1:ℂ)^2+(v.2:ℂ)^2 = 1 := by
    norm_cast
    unfold dot at e
    linarith
  simp only [dif,ex,ey,dot,mul_one,mul_zero,add_zero,zero_add]
  calc
    _ = c v * ch v z * (↑v.1^2+↑v.2^2) * Complex.I^2 := by ring
    _ = _ := by rw [e',Complex.I_sq]; ring

lemma defect_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => defect s c (z+r • d)) (dd s c (z+t • d) d) t := by
  have e := (((val_der s (dif ex c) z d t).pow 2).add
    ((val_der s (dif ey c) z d t).pow 2)).sub
    ((major_der _).comp t (val_der s c z d t))
  convert e using 1
  all_goals first | rfl | (unfold dd; push_cast; ring)

def d2 (s : Finset Plane) (c : Coefs) (z d : Plane) : ℝ :=
  2 * (val s (dif d (dif ex c)) z ^ 2 +
    val s (dif ex c) z * val s (dif d (dif d (dif ex c))) z +
    val s (dif d (dif ey c)) z ^ 2 +
    val s (dif ey c) z * val s (dif d (dif d (dif ey c))) z) -
    gpp (val s c z)*(val s (dif d c) z)^2 - gp (val s c z)*val s (dif d (dif d c)) z

lemma dd_der (s : Finset Plane) (c : Coefs) (z d : Plane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => dd s c (z+r • d) d) (d2 s c (z+t • d) d) t := by
  have e := ((((val_der s (dif ex c) z d t).mul
    (val_der s (dif d (dif ex c)) z d t)).add
    ((val_der s (dif ey c) z d t).mul
    (val_der s (dif d (dif ey c)) z d t))).const_mul 2).sub
    (((gp_der _).comp t (val_der s c z d t)).mul (val_der s (dif d c) z d t))
  convert e using 1
  all_goals first | rfl | (unfold d2; simp only [Function.comp_apply]; ring)

lemma at_maximum {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1) (c : Coefs)
    (lo : -1 < val s c 0) (hi : val s c 0 ≤ 5/2)
    (h0 : defect s c 0 = 0) (hm : ∀ z, defect s c z ≤ 0) : False := by
  have hder (d : Plane) : dd s c 0 d = 0 ∧ d2 s c 0 d ≤ 0 := by
    have hmax : IsLocalMax (fun r : ℝ => defect s c ((0:Plane)+r • d)) 0 :=
      Eventually.of_forall (fun t => by simpa only [zero_smul,add_zero,h0] using hm (0+t • d))
    simpa only [zero_smul,add_zero] using
      (at_max_second hmax (defect_der s c 0 d) (dd_der s c 0 d 0))
  have ht := val_lap hs c 0
  have h := sub_eq_zero.mp h0
  unfold energy at h
  obtain ⟨e1,h1⟩ := hder ex
  obtain ⟨e2,h2⟩ := hder ey
  unfold dd at e1 e2
  unfold d2 at h1 h2
  rw [dif_comm ex ey c] at e1 h1
  refine no_contact (B := val s (dif ey (dif ex c)) 0) lo hi h ht ?_ ?_ ?_
  · linarith only [e1]
  · linarith only [e2]
  have hx := val_lap hs (dif ex c) 0
  have hy := val_lap hs (dif ey c) 0
  have hx' := congrArg (fun t => val s (dif ex c) 0 * t) hx
  have hy' := congrArg (fun t => val s (dif ey c) 0 * t) hy
  have ht' := congrArg (fun t => gp (val s c 0) * t) ht
  have h' := congrArg (fun t => gpp (val s c 0) * t) h
  simp only [dif_comm ex ey c] at hx' hy'
  linarith only [h1,h2,hx',hy',ht',h',h]

end HexWave
end

-- 6. The compact closure of all translations gives a first contact if the gradient bound fails.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def hull (c : Coefs) : Set Coefs := closure (Set.range (trans c))

lemma hull_compact (c : Coefs) : IsCompact (hull c) := by
  have h := isCompact_univ_pi (fun i : Plane => isCompact_closedBall (0:ℂ) ‖c i‖)
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨z,rfl⟩ v _
  simp [Metric.mem_closedBall,trans,ch_norm]

lemma hull_trans {b c : Coefs} (hb : b ∈ hull c) (z : Plane) : trans b z ∈ hull c := by
  have h : Continuous (fun a : Coefs => trans a z) := by unfold trans; fun_prop
  apply (closure_minimal (s := Set.range (trans c)) (t := (fun a => trans a z) ⁻¹' hull c)
    _ (isClosed_closure.preimage h)) hb
  rintro _ ⟨y,rfl⟩
  exact subset_closure ⟨y+z,by funext v; simp only [trans,ch_add,mul_assoc]⟩

lemma val_trans (s : Finset Plane) (b : Coefs) (z : Plane) :
    val s (trans b z) 0 = val s b z := by simp [val,spec,trans]

lemma trans_dif (b : Coefs) (d z : Plane) :
    dif d (trans b z) = trans (dif d b) z := by
  funext v
  unfold dif trans
  ring

lemma trans_smul (b : Coefs) (r : ℝ) (z : Plane) :
    trans (r • b) z = r • trans b z := by
  funext v
  simp [trans,Complex.real_smul,mul_assoc]

lemma val_scale (s : Finset Plane) (b : Coefs) (r : ℝ) (z : Plane) :
    val s (r • b) z = r * val s b z := by
  simp only [val,spec,Pi.smul_apply,Complex.real_smul,mul_assoc,← mul_sum]
  simp

lemma defect_trans (s : Finset Plane) (b : Coefs) (z : Plane) :
    defect s (trans b z) 0 = defect s b z := by
  simp only [defect,energy,trans_dif,val_trans]

lemma val_cont (s : Finset Plane) : Continuous (fun b : Coefs => val s b 0) := by
  unfold val spec
  fun_prop

lemma defect_cont (s : Finset Plane) : Continuous (fun b : Coefs => defect s b 0) := by
  unfold defect energy
  have h := val_cont s
  have m : Continuous major := continuous_iff_continuousAt.mpr fun t => (major_der t).continuousAt
  have e (d : Plane) : Continuous (fun b : Coefs => val s (dif d b) 0) :=
    h.comp (show Continuous (dif d) by unfold dif; fun_prop)
  exact ((e ex).pow 2 |>.add ((e ey).pow 2)).sub (m.comp h)

lemma gradient {s : Finset Plane} (hs : ∀ v ∈ s, dot v v = 1)
    (c : Coefs) (a : ℝ) (ha : -1 < a) (lower : ∀ z, a ≤ val s c z)
    (z : Plane) : val s c z ≤ 5/2 ∧ energy s c z ≤ major (val s c z) := by
  let F : ℝ × Coefs → ℝ := fun t => val s (t.1 • t.2) 0
  let P : ℝ × Coefs → ℝ := fun t => defect s (t.1 • t.2) 0
  have fc : Continuous F := (val_cont s).comp (continuous_fst.smul continuous_snd)
  have pc : Continuous P := (defect_cont s).comp (continuous_fst.smul continuous_snd)
  let B : Set (ℝ × Coefs) := {t | 0 ≤ P t ∨ 5/2 ≤ F t}
  have bc : IsClosed B :=
    (isClosed_le continuous_const pc).union (isClosed_le continuous_const fc)
  let K := (Icc (0:ℝ) 1 ×ˢ hull c) ∩ B
  have kc : IsCompact K := (isCompact_Icc.prod (hull_compact c)).inter_right bc
  have hn : ∀ y ∈ hull c, ∀ t ∈ Icc (0:ℝ) 1, (t,y) ∉ B := by
    intro y hy t ht ht'
    obtain ⟨⟨r,b⟩,⟨⟨hr,hb⟩,bad⟩,maxi⟩ := kc.exists_isMinOn
      (show K.Nonempty from ⟨(t,y),⟨ht,hy⟩,ht'⟩) continuous_fst.continuousOn
    change 0 ≤ r ∧ r ≤ 1 at hr
    change 0 ≤ defect s (r • b) 0 ∨ 5/2 ≤ val s (r • b) 0 at bad
    have rp : 0 < r := by
      rcases hr.1.eq_or_lt with e|e
      · subst r
        norm_num [defect,energy,val,spec,dif,major,q] at bad
      exact e
    have hm (w : Coefs) (hw : w ∈ hull c) :
        defect s (r • w) 0 ≤ 0 ∧ val s (r • w) 0 ≤ 5/2 := by
      have hg : ∀ᶠ j : ℝ in 𝓝[<] r, P (j,w) ≤ 0 ∧ F (j,w) ≤ 5/2 := by
        filter_upwards [Ioo_mem_nhdsLT rp] with j hj
        have no : (j,w) ∉ B := by
          intro e
          have htj : (j,w) ∈ K := ⟨⟨⟨hj.1.le,hj.2.le.trans hr.2⟩,hw⟩,e⟩
          exact hj.2.not_ge (maxi htj)
        exact ⟨le_of_not_ge (fun e => no (Or.inl e)),le_of_not_ge (fun e => no (Or.inr e))⟩
      have hh : Continuous (fun j : ℝ => (j,w)) := by fun_prop
      exact ⟨le_of_tendsto ((pc.comp hh).continuousWithinAt.tendsto) (hg.mono fun _ h => h.1),
        le_of_tendsto ((fc.comp hh).continuousWithinAt.tendsto) (hg.mono fun _ h => h.2)⟩
    have low : a ≤ val s b 0 := by
      apply (closure_minimal (s := Set.range (trans c)) (t := {u | a ≤ val s u 0})
        _ (isClosed_le continuous_const (val_cont s))) hb
      rintro _ ⟨z,rfl⟩
      change a ≤ val s (trans c z) 0
      rw [val_trans]
      exact lower z
    have mn : -1 < val s (r • b) 0 := by
      rw [val_scale]
      nlinarith [mul_pos rp (show 0 < val s b 0 + 1 by linarith)]
    have high := (hm b hb).2
    have hn0 : 0 ≤ defect s (r • b) 0 := by
      rcases bad with e|e
      · exact e
      unfold defect
      rw [le_antisymm high e]
      unfold major energy
      ring_nf
      positivity
    refine at_maximum hs _ mn high (le_antisymm (hm b hb).1 hn0) ?_
    intro w
    rw [← defect_trans,trans_smul]
    exact (hm _ (hull_trans hb w)).1
  have h := hn (trans c z) (subset_closure ⟨z,rfl⟩) 1 (by simp)
  change ¬ (0 ≤ defect s ((1:ℝ) • trans c z) 0 ∨ 5/2 ≤ val s ((1:ℝ) • trans c z) 0) at h
  rw [one_smul,defect_trans,val_trans,defect] at h
  exact ⟨le_of_not_ge (fun e => h (Or.inr e)),sub_nonpos.mp (le_of_not_ge (fun e => h (Or.inl e)))⟩

end HexWave
end

-- 7. Real-valued waves and orbits of six signed directions.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

structure Shell (s : Finset Plane) : Prop where
  unit : ∀ v ∈ s, dot v v = 1
  neg : ∀ v ∈ s, -v ∈ s

def Herm (s : Finset Plane) (c : Coefs) : Prop := ∀ v ∈ s, c (-v) = star (c v)

def mass (s : Finset Plane) (c : Coefs) : ℝ := ∑ v ∈ s, ‖c v‖^2

lemma shift_index {s : Finset Plane} {R : Type} [AddCommMonoid R]
    (h : Shell s) (f : Plane → R) : ∑ v ∈ s, f (-v) = ∑ v ∈ s, f v := by
  refine sum_bij' (fun v _ => -v) (fun v _ => -v) h.neg h.neg ?_ ?_ ?_
  all_goals simp

lemma herm_dif {s : Finset Plane} {c : Coefs} (h : Herm s c) (d : Plane) :
    Herm s (dif d c) := by
  intro v hv
  simp [dif,h v hv]

lemma herm_trans {s : Finset Plane} {c : Coefs} (h : Herm s c) (z : Plane) :
    Herm s (trans c z) := by
  intro v hv
  simp [trans,h v hv,neg_ch]

lemma spec_real {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c) (z : Plane) :
    (↑(val s c z) : ℂ) = spec s c z := by
  have he : star (spec s c z) = spec s c z := by
    unfold spec
    rw [star_sum, ← shift_index h (fun v => c v * ch v z)]
    refine sum_congr rfl ?_
    intro v hv
    simp [hc v hv,neg_ch]
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact Complex.ext (by simp [val]) (by simp; linarith)

lemma spec_trans (s : Finset Plane) (c : Coefs) (z y : Plane) :
    spec s c (z+y) = spec s (trans c z) y := by
  simp only [spec,ch_add,trans,mul_assoc]

lemma vtrans (s : Finset Plane) (c : Coefs) (z y : Plane) :
    val s c (z+y) = val s (trans c z) y := congrArg Complex.re (spec_trans s c z y)

lemma mass_dif (s : Finset Plane) (hs : Shell s) (c : Coefs) :
    mass s (dif ex c) + mass s (dif ey c) = mass s c := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have he := hs.unit v hv
  simp only [dif,ex,ey,dot,mul_zero,mul_one,add_zero,zero_add,
    norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold dot at he
  linear_combination ‖c v‖^2*he

lemma mass_trans (s : Finset Plane) (c : Coefs) (z : Plane) :
    mass s (trans c z) = mass s c := by simp [mass,trans,ch_norm]

lemma mul_neg_herm {s : Finset Plane} {c : Coefs} (hc : Herm s c) {v : Plane} (hv : v ∈ s) :
    c v * c (-v) = ↑(‖c v‖^2:ℝ) := by
  rw [hc v hv,Complex.star_def,Complex.mul_conj']
  push_cast
  rfl

lemma norm_neg_herm {s : Finset Plane} {c : Coefs} (hc : Herm s c) {v : Plane} (hv : v ∈ s) :
    ‖c (-v)‖ = ‖c v‖ := by rw [hc v hv,norm_star]

lemma orbit_sub {s : Finset Plane} (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s)
    {u : Plane} (hu : u ∈ s) : orbit u ⊆ s := by
  have ht := hr u hu
  have ht' := hr _ ht
  intro v hv
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hu
  · exact ht
  · exact ht'
  · exact h.neg _ hu
  · exact h.neg _ ht
  · exact h.neg _ ht'

lemma orbit_neg {u v : Plane} (hv : v ∈ orbit u) : -v ∈ orbit u := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

lemma shell_out {s : Finset Plane} (h : Shell s) (u : Plane) : Shell (s \ orbit u) where
  unit v hv := h.unit _ (mem_sdiff.mp hv).1
  neg v hv := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨h.neg _ a,fun z => b (by simpa using orbit_neg z)⟩

lemma not_opp {u v : Plane} (hu : dot u u = 1) (h : dot u v = -1/2) :
    u ≠ v ∧ u ≠ -v ∧ -u ≠ v ∧ -u ≠ -v := by
  have e : u ≠ v := by intro he; rw [← he,hu] at h; norm_num at h
  have k : u ≠ -v := by
    intro he
    have hv : v = -u := by rw [he,neg_neg]
    rw [hv,dot_neg,hu] at h
    norm_num at h
  exact ⟨e,k,fun q => k (by rw [← q,neg_neg]),fun q => e (neg_injective q)⟩

lemma sum_orbit {R : Type} [AddCommMonoid R] (f : Plane → R) {u : Plane}
    (hu : dot u u = 1) :
    ∑ w ∈ orbit u, f w = f u + (f (rot u) + (f (rot (rot u)) +
       (f (-u) + (f (-rot u) + f (-rot (rot u)))))) := by
  obtain ⟨h1,h2,h3,h4⟩ := not_opp hu (show dot u (rot u) = -1/2 by rw [dot_rot,hu])
  obtain ⟨k1,k2,k3,k4⟩ := not_opp hu (show dot u (rot (rot u)) = -1/2 by rw [dot_rot2,hu])
  have ht : dot (rot u) (rot u) = 1 := by simpa only [rot_dot] using hu
  obtain ⟨g1,g2,g3,g4⟩ := not_opp ht
    (show dot (rot u) (rot (rot u)) = -1/2 by rw [dot_rot,ht])
  have h0 (v : Plane) (hv : dot v v = 1) : v ≠ -v := by
    intro he
    have hc : dot v (-v) = 1 := by rw [← he,hv]
    rw [dot_neg,hv] at hc
    norm_num at hc
  have u0 := h0 _ hu
  have v0 := h0 _ ht
  have w0 := h0 (rot (rot u)) (by simpa only [rot_dot] using hu)
  unfold orbit
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton]
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    (repeat' apply And.intro) <;> first | assumption | (apply Ne.symm; assumption)

end HexWave
end

-- 8. The average of a divergence vanishes, forcing a strict polynomial moment inequality.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma bad_top {u : Plane} (hu : u ≠ 0) : Bad ⊤ u := by
  have h : dot u u ≠ 0 := fun e => hu (dot_eq u e)
  refine ⟨(π/dot u u) • u,by simp,?_⟩
  rw [dot_smul,div_mul_cancel₀ _ h,cos_pi]
  norm_num

inductive Harm : (Plane → ℂ) → Prop
| basis (v : Plane) : Harm (ch v)
| add {f g} : Harm f → Harm g → Harm (fun z => f z + g z)
| mulC {f} (c : ℂ) : Harm f → Harm (fun z => c*f z)

lemma Harm.cst (c : ℂ) : Harm (fun _ => c) := by
  simpa only [zero_ch,mul_one] using Harm.mulC c (Harm.basis 0)

lemma Harm.sub {f g} (hf : Harm f) (hg : Harm g) : Harm (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.mulC (-1))

lemma Harm.chmul {f} (hf : Harm f) (v : Plane) : Harm (fun z => ch v z * f z) := by
  induction hf with
  | basis u =>
    convert Harm.basis (v+u) using 1
    funext z
    rw [add_ch]
  | add _ _ i j =>
    simp_rw [mul_add]
    exact i.add j
  | @mulC f c _ ih =>
    simp_rw [mul_left_comm (ch v _)]
    exact ih.mulC _

lemma Harm.mul {f g} (hf : Harm f) (hg : Harm g) : Harm (fun z => f z * g z) := by
  induction hf with
  | basis u => exact hg.chmul _
  | add _ _ i j =>
    simp_rw [add_mul]
    exact i.add j
  | @mulC f c _ ih =>
    simp_rw [mul_assoc]
    exact ih.mulC _

lemma Harm.pow {f} (hf : Harm f) (n : ℕ) : Harm (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .cst _
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hf

lemma Harm.spec (s : Finset Plane) (c : Coefs) : Harm (HexWave.spec s c) := by
  induction s using Finset.induction_on with
  | empty => convert Harm.cst 0 using 1; funext z; simp [HexWave.spec]
  | @insert v s hv ih =>
    convert (Harm.mulC (c v) (Harm.basis v)).add ih using 1
    funext z
    simp [HexWave.spec,hv]

lemma Harm.intPoly {f : Plane → ℝ} (hf : Harm (fun z => ↑(f z))) :
    Harm (fun z => ↑(hpInt (f z))) := by
  unfold hpInt
  push_cast
  simp_rw [div_eq_mul_inv]
  exact (((((hf.mulC _).sub ((hf.pow 2).mulC _)).add ((hf.pow 3).mulC _)).sub
    ((hf.pow 4).mulC _)).add ((hf.pow 5).mulC _)).mul (.cst _)

def flux (d : Plane) (f : Plane → ℂ) (z : Plane) :=
  deriv (fun t : ℝ => f (z+t • d)) 0

lemma flux_mean {f : Plane → ℂ} (hf : Harm f) (d : Plane) :
    (∀ z : Plane, DifferentiableAt ℝ (fun t : ℝ => f (z+t • d)) 0) ∧
    ∃ s : Finset Plane, ∀ m : Mean ⊤, ExactOn m s → m.L (flux d f) = 0 := by
  induction hf with
  | basis u =>
    refine ⟨fun z => (ch_der _ _ _ _).differentiableAt, {u},?_⟩
    intro m hm
    have e : flux d (ch u) = fun z => (↑(dot u d) * Complex.I)*ch u z := by
      funext z
      rw [flux,(ch_der u z d 0).deriv,zero_smul,add_zero,mul_comm]
    rw [e,m.scale]
    by_cases hu : u = 0
    · simp [hu]
    rw [hm u (by simp) (bad_top hu),mul_zero]
  | @add f g _ _ ihf ihg =>
    obtain ⟨df,S,hS⟩ := ihf
    obtain ⟨dg,T,hT⟩ := ihg
    refine ⟨fun z => (df z).add (dg z), S ∪ T,?_⟩
    intro m hm
    have e : flux d (fun z => f z + g z) = flux d f + flux d g := by
      funext z
      exact deriv_add (df z) (dg z)
    rw [e,map_add,hS m (fun u h => hm u (mem_union_left _ h)),
      hT m (fun u h => hm u (mem_union_right _ h)),add_zero]
  | @mulC f c h ih =>
    obtain ⟨df,S,hS⟩ := ih
    refine ⟨fun z => (df z).const_mul _, S,?_⟩
    intro m hm
    have e : flux d (fun z => c*f z) = fun z => c*flux d f z := by
      funext z
      exact ((df z).hasDerivAt.const_mul c).deriv
    rw [e,m.scale,hS m hm,mul_zero]

def current (s : Finset Plane) (c : Coefs) (d z : Plane) : ℂ :=
  ↑(hpInt (val s c z)*val s (dif d c) z)

lemma current_harm {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c)
    (d : Plane) : Harm (current s c d) := by
  have hv (b : Coefs) (hb : Herm s b) : Harm (fun z => ↑(val s b z)) := by
    simp_rw [spec_real h hb]
    exact Harm.spec _ _
  unfold current
  simp_rw [Complex.ofReal_mul]
  exact (hv c hc).intPoly.mul (hv _ (herm_dif hc d))

lemma current_flux (s : Finset Plane) (c : Coefs) (d z : Plane) :
    flux d (current s c d) z =
      ↑(hp (val s c z)*(val s (dif d c) z)^2 + hpInt (val s c z)*val s (dif d (dif d c)) z) := by
  have ht := (((hpInt_der _).comp 0 (val_der s c z d 0)).mul
    (val_der s (dif d c) z d 0)).ofReal_comp
  unfold flux current
  have he := ht.deriv
  simp only [zero_smul,add_zero,Function.comp_apply, Function.comp_def,Pi.mul_apply] at he
  rw [he]
  push_cast
  ring

lemma force_pos {s : Finset Plane} {c : Coefs} (h : Shell s) (hc : Herm s c)
    {a : ℝ} (ha : -1 < a) (low : ∀ z, a ≤ val s c z) :
    ∃ S : Finset Plane, ∀ m : Mean ⊤, ExactOn m S →
      0 < (m.L (fun z => ↑(tgt (val s c z)))).re := by
  obtain ⟨S,hS⟩ := (flux_mean (current_harm h hc ex) ex).2
  obtain ⟨T,hT⟩ := (flux_mean (current_harm h hc ey) ey).2
  refine ⟨S ∪ T,?_⟩
  intro m hm
  have h1 := hS m (fun u hu => hm _ (mem_union_left _ hu))
  have h2 := hT m (fun u hu => hm _ (mem_union_right _ hu))
  let J := flux ex (current s c ex) + flux ey (current s c ey)
  have hv : m.L J = 0 := by rw [show J = _ + _ from rfl,map_add,h1,h2,add_zero]
  have e : 0 < (m.L ((fun z => (↑(tgt (val s c z)) : ℂ)) - J)).re := by
    apply m.pos
    intro z _
    obtain ⟨hu,he⟩ := gradient h.unit c a ha low z
    have hl := ha.trans_le (low z)
    have hg := gap_pos _ hl.le hu
    have hh := mul_le_mul_of_nonneg_right he (h_pos _ hl.le hu).le
    have ht := congrArg (fun r => hpInt (val s c z) * r) (val_lap h.unit c z)
    simp only [Pi.sub_apply,J,Pi.add_apply,current_flux,Complex.sub_re,Complex.add_re,
      Complex.ofReal_re]
    unfold energy at hh
    linarith only [hh,hg,ht]
  rwa [map_sub,hv,sub_zero] at e

end HexWave
end

-- 9. First and second moments under a separating average.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {H : AddSubgroup Plane}

def Mean.av (m : Mean H) (f : Plane → ℝ) : ℝ := (m.L (fun z => ↑(f z))).re

lemma Mean.av_add (m : Mean H) (f g : Plane → ℝ) :
    m.av (fun z => f z + g z) = m.av f + m.av g := by
  unfold Mean.av
  simp only [Complex.ofReal_add]
  exact congrArg Complex.re (m.L.map_add (fun z => ↑(f z)) (fun z => ↑(g z)))

lemma Mean.av_sub (m : Mean H) (f g : Plane → ℝ) :
    m.av (fun z => f z - g z) = m.av f - m.av g := by
  unfold Mean.av
  simp only [Complex.ofReal_sub]
  exact congrArg Complex.re (m.L.map_sub (fun z => ↑(f z)) (fun z => ↑(g z)))

lemma Mean.av_const (m : Mean H) (r : ℝ) : m.av (fun _ => r) = r := by
  rw [Mean.av,m.cst,Complex.ofReal_re]

lemma Mean.av_scale (m : Mean H) (r : ℝ) (f : Plane → ℝ) :
    m.av (fun z => r*f z) = r*m.av f := by
  simp only [Mean.av,Complex.ofReal_mul,m.scale,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma Mean.av_cong (m : Mean H) (f g : Plane → ℝ) (h : ∀ z ∈ H, f z = g z) :
    m.av f = m.av g :=
  congrArg Complex.re (m.cong _ _ (fun z hz => congrArg Complex.ofReal (h z hz)))

lemma Mean.av_pos (m : Mean H) (f : Plane → ℝ) (h : ∀ z ∈ H, 0 < f z) :
    0 < m.av f := m.pos _ h

lemma Mean.av_nn (m : Mean H) (f : Plane → ℝ) (h : ∀ z ∈ H, 0 ≤ f z) :
    0 ≤ m.av f := m.nn _ h

lemma Mean.av_mono (m : Mean H) (f g : Plane → ℝ) (h : ∀ z ∈ H, f z ≤ g z) :
    m.av f ≤ m.av g := by
  have e := m.av_nn (fun z => g z - f z) (fun z hz => sub_nonneg.mpr (h z hz))
  rwa [m.av_sub,sub_nonneg] at e

lemma Mean.mul_spec (m : Mean H) (s : Finset Plane) (c : Coefs) (a : Plane)
    (g : Plane → ℂ) :
    m.L (fun z => ch a z * (spec s c z * g z)) =
      ∑ v ∈ s, c v * m.L (fun z => ch (a+v) z * g z) := by
  have h (z : Plane) : ch a z * (spec s c z * g z) =
      ∑ v ∈ s, c v * (ch (a+v) z * g z) := by
    simp only [spec,sum_mul,mul_sum,add_ch]
    apply sum_congr rfl
    intro v _
    ring
  simp_rw [h]
  rw [m.sum s (fun v z => c v * (ch (a+v) z * g z))]
  simp_rw [m.scale]

lemma Mean.spec_prod (m : Mean H) (s : Finset Plane) (c d : Coefs) (a : Plane) :
    m.L (fun z => ch a z * (spec s c z * spec s d z)) =
      ∑ v ∈ s, c v * ∑ w ∈ s, d w * m.L (ch (a+v+w)) := by
  rw [m.mul_spec]
  apply sum_congr rfl
  intro v _
  congr 1
  simpa only [mul_one] using m.mul_spec s d (a+v) (fun _ => 1)

lemma Mean.spec_mul (m : Mean H) (s : Finset Plane) (c : Coefs) (g : Plane → ℂ) :
    m.L (fun z => spec s c z * g z) =
      ∑ v ∈ s, c v * m.L (fun z => ch v z * g z) := by
  simpa only [zero_ch,one_mul,zero_add] using m.mul_spec s c 0 g

lemma Mean.mch0 (m : Mean H) : m.L (ch 0) = 1 := by
  rw [show ch 0 = fun _ => (1:ℂ) from funext zero_ch,m.one]

structure Separated (m : Mean H) (s : Finset Plane) : Prop where
  first : ∀ v ∈ s, m.L (ch v) = 0
  second : ∀ v ∈ s, ∀ w ∈ s, v+w ≠ 0 → m.L (ch (v+w)) = 0

lemma sep_exists (H : AddSubgroup Plane) (s : Finset Plane)
    (ho : ∀ v ∈ s, Bad H v)
    (hp : ∀ v ∈ s, ∀ w ∈ s, v+w ≠ 0 → Bad H (v+w)) :
    ∃ m : Mean H, Separated m s := by
  obtain ⟨m,hm⟩ := mean_exists H (s ∪ s.biUnion (fun v => s.image (fun w => v+w)))
  refine ⟨m,fun v hv => hm _ (mem_union_left _ hv) (ho _ hv),?_⟩
  intro v hv w hw h
  exact hm _ (mem_union_right _ (mem_biUnion.mpr
    ⟨v,hv,mem_image.mpr ⟨w,hw,rfl⟩⟩)) (hp _ hv _ hw h)

variable {m : Mean H} {s : Finset Plane} {c d : Coefs}

lemma Separated.lin (hs : Separated m s) (c : Coefs) : m.L (spec s c) = 0 := by
  have e := m.spec_mul s c (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  exact sum_eq_zero (fun v hv => by rw [hs.first v hv,mul_zero])

lemma Separated.bilin (hs : Separated m s) (h : Shell s) (c d : Coefs) :
    m.L (fun z => spec s c z * spec s d z) = ∑ v ∈ s, c v * d (-v) := by
  have e := m.spec_prod s c d 0
  simp only [zero_ch,one_mul,zero_add] at e
  rw [e]
  apply sum_congr rfl
  intro v hv
  congr 1
  rw [sum_eq_single_of_mem (-v) (h.neg v hv)]
  · rw [add_neg_cancel,m.mch0,mul_one]
  intro w hw hne
  rw [hs.second v hv w hw (fun k => hne (eq_neg_of_add_eq_zero_right k)),mul_zero]

lemma Separated.mean_zero (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.av (val s c) = 0 := by
  simp only [Mean.av,spec_real h hc,hs.lin,Complex.zero_re]

lemma Separated.mean_prod (hs : Separated m s) (h : Shell s) (hc : Herm s c) (hd : Herm s d) :
    m.av (fun z => val s c z * val s d z) = ∑ v ∈ s, (c v * d (-v)).re := by
  simp only [Mean.av,Complex.ofReal_mul,spec_real h hc,spec_real h hd,hs.bilin h,Complex.re_sum]

lemma Separated.sq_complex (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.L (fun z => spec s c z * spec s c z) = ↑(mass s c) := by
  rw [hs.bilin h]
  unfold mass
  push_cast
  refine sum_congr rfl ?_
  intro v hv
  simpa only [Complex.ofReal_pow] using mul_neg_herm hc hv

lemma Separated.mean_sq (hs : Separated m s) (h : Shell s) (hc : Herm s c) :
    m.av (fun z => val s c z ^ 2) = mass s c := by
  simp only [Mean.av,sq,Complex.ofReal_mul,spec_real h hc,hs.sq_complex h hc,
    Complex.ofReal_re]

end HexWave
end

-- 10. Only equilateral triples and opposite pairings contribute to the higher moments.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def psums (s t : Finset Plane) : Finset Plane :=
  s.biUnion (fun v => t.image (fun w => v+w))

lemma mem_psums {s t : Finset Plane} {v w : Plane} (hv : v ∈ s) (hw : w ∈ t) :
    v+w ∈ psums s t := mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨w,hw,rfl⟩⟩

def stages (s : Finset Plane) : Finset Plane :=
  let b := s ∪ psums s s
  b ∪ psums (psums b s) s

variable {m : Mean ⊤} {s : Finset Plane} {c : Coefs}

lemma stage_sep (h : Shell s) (e : ExactOn m (stages s)) : Separated m s := by
  constructor
  · intro v hv
    exact e _ (mem_union_left _ (mem_union_left _ hv)) (bad_top (dot_unit (h.unit v hv)))
  intro v hv w hw hne
  exact e _ (mem_union_left _ (mem_union_right _ (mem_psums hv hw))) (bad_top hne)

lemma weighted_pair (h : Shell s) (e : ExactOn m (stages s)) (c : Coefs)
    {k a b : Plane} (hk : k ∈ s ∪ psums s s) (hn : k ≠ 0) (ha : a ∈ s) (hb : b ∈ s)
    (he : k+(a+b) = 0) :
    m.L (fun z => ch k z * (spec s c z * spec s c z)) =
      2*c a*c b - if a=b then c a*c b else 0 := by
  rw [m.spec_prod]
  have e0 (v w : Plane) (hv : v ∈ s) (hw : w ∈ s) (hne : k + v + w ≠ 0) :
      m.L (ch (k+v+w)) = 0 :=
    e _ (mem_union_right _ (mem_psums (mem_psums hk hv) hw)) (bad_top hne)
  have ev (v w : Plane) (hv : v ∈ s) (hw : w ∈ s) (eq : k+(v+w)=0) :
      (∑ r ∈ s, c r * m.L (ch (k+v+r))) = c w := by
    rw [sum_eq_single_of_mem w hw]
    · rw [add_assoc,eq,m.mch0,mul_one]
    intro r hr hne
    rw [e0 v r hv hr (by
      intro q
      rw [add_assoc] at q
      exact hne (add_left_cancel (add_left_cancel (q.trans eq.symm)))),mul_zero]
  have h1 : (∑ v ∈ s, c v * ∑ w ∈ s, c w * m.L (ch (k+v+w))) =
      ∑ v ∈ s, ((if v=a then c a*c b else 0) + (if v=b then c b*c a else 0) -
        (if v=a then (if a=b then c a*c b else 0) else 0)) := by
    apply sum_congr rfl
    intro v hv
    by_cases va : v=a
    · subst v
      rw [ev _ _ ha hb he]
      by_cases h' : a=b
      · subst b
        simp
      simp [h']
    by_cases vb : v=b
    · subst v
      rw [ev _ _ hb ha (by rw [add_comm b a]; exact he)]
      simp [va]
    have es : (∑ w ∈ s, c w * m.L (ch (k+v+w))) = 0 := by
      apply sum_eq_zero
      intro w hw
      rw [e0 v w hv hw,mul_zero]
      intro q
      rw [add_assoc] at q
      have he' : v+w = a+b := add_left_cancel (q.trans he.symm)
      have hvw : v+w ≠ 0 := by intro q'; rw [q',add_zero] at q; exact hn q
      exact (chord (h.unit v hv) (h.unit w hw) (h.unit a ha) (h.unit b hb) hvw he').elim va vb
    simp [va,vb,es]
  rw [h1,sum_sub_distrib,sum_add_distrib]
  simp only [Finset.sum_ite_eq',if_pos ha,if_pos hb]
  ring

lemma mom3 (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (e : ExactOn m (stages s)) :
    m.av (fun z => val s c z ^ 3) ≤
      ∑ v ∈ s, 2*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖ := by
  have ht (z : Plane) : (↑(val s c z ^ 3) : ℂ) =
      spec s c z * (spec s c z * spec s c z) := by
    rw [Complex.ofReal_pow,spec_real h hc]
    ring
  unfold Mean.av
  simp_rw [ht]
  rw [m.spec_mul s c (fun z => spec s c z * spec s c z),Complex.re_sum]
  apply sum_le_sum
  intro v hv
  have ht' := hr v hv
  have he := hr _ ht'
  have hu := h.unit v hv
  have hne : rot v ≠ rot (rot v) := fun eq =>
    (not_opp hu (by rw [dot_rot,hu])).1 (rot_inj eq)
  rw [weighted_pair h e c (mem_union_left _ hv) (dot_unit hu) ht' he
    (by rw [← add_assoc,rot_total]),if_neg hne,sub_zero]
  refine (Complex.re_le_norm _).trans_eq ?_
  simp only [norm_mul,Complex.norm_ofNat]
  ring

lemma row4 (h : Shell s) (hc : Herm s c) (e : ExactOn m (stages s))
    {v w : Plane} (hv : v ∈ s) (hw : w ∈ s) :
    (c v * (c w * m.L (fun z => ch (v+w) z * (spec s c z * spec s c z)))).re =
      2*‖c v‖^2*‖c w‖^2 +
        (if w = -v then ‖c v‖^2 * (mass s c - 2*‖c v‖^2) else 0) -
        (if w = v then ‖c v‖^4 else 0) := by
  by_cases hn : w = -v
  · subst w
    have hn : -v ≠ v := by
      intro hv'
      have ht := h.unit v hv
      have hf := neg_dot v v
      rw [hv',ht] at hf
      norm_num at hf
    simp only [add_neg_cancel,zero_ch,one_mul,(stage_sep h e).sq_complex h hc,
      ← mul_assoc,mul_neg_herm hc hv,norm_neg_herm hc hv,ite_true,if_neg hn,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  have hne : v+w ≠ 0 := fun t => hn (eq_neg_of_add_eq_zero_right t)
  rw [weighted_pair h e c (mem_union_right _ (mem_psums hv hw)) hne (h.neg v hv)
    (h.neg w hw) (by abel),if_neg hn]
  by_cases he : w=v
  · subst w
    rw [if_pos rfl,if_pos rfl]
    have eq (a b : ℂ) : a*(a*(2*b*b-b*b)) = (a*b)^2 := by ring
    rw [eq,mul_neg_herm hc hv,← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [if_neg (show -v ≠ -w from fun hh => he (neg_injective hh).symm),if_neg he]
  have eq (a b c d : ℂ) : a*(b*(2*c*d-0)) = 2*(a*c)*(b*d) := by ring
  rw [eq,mul_neg_herm hc hv,mul_neg_herm hc hw]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,mul_zero,sub_zero,add_zero]

lemma mom4 (h : Shell s) (hc : Herm s c) (e : ExactOn m (stages s)) :
    m.av (fun z => val s c z ^ 4) = 3*mass s c^2 - 3*∑ v ∈ s, ‖c v‖^4 := by
  have ht (z : Plane) : (↑(val s c z ^ 4) : ℂ) =
      spec s c z * (spec s c z * (spec s c z * spec s c z)) := by
    rw [Complex.ofReal_pow,spec_real h hc]
    ring
  unfold Mean.av
  simp_rw [ht]
  rw [m.spec_mul s c (fun z => spec s c z * (spec s c z * spec s c z)),Complex.re_sum]
  have eh : 3*mass s c^2 = (∑ v ∈ s, ‖c v‖^2 * (3*mass s c)) := by
    rw [← sum_mul,← mass]; ring
  rw [eh,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro v hv
  rw [m.mul_spec s c v (fun z => spec s c z * spec s c z),mul_sum,Complex.re_sum]
  rw [sum_congr rfl (fun w hw => row4 h hc e hv hw),sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mass]
  simp only [Finset.sum_ite_eq',if_pos hv,if_pos (h.neg v hv)]
  ring

def contribution (c : Coefs) (v : Plane) : ℝ :=
  3*‖c v‖^4 + 14/3*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖

lemma concentrated (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hm : mass s c = 2/3) {a : ℝ} (ha : -1 < a) (low : ∀ z, a ≤ val s c z) :
    797/1000 < ∑ v ∈ s, contribution c v := by
  obtain ⟨S,hS⟩ := force_pos h hc ha low
  obtain ⟨m,he⟩ := mean_exists ⊤ (S ∪ stages s)
  have e : ExactOn m (stages s) := fun _ hv => he _ (mem_union_right _ hv)
  have he' : 0 < m.av (fun z => tgt (val s c z)) :=
    hS m (fun _ hv => he _ (mem_union_left _ hv))
  have eq (t : ℝ) : tgt t = 1/3000 * (1605-4674*t+6*t^2+7000*t^3-3000*t^4) := by
    unfold tgt
    ring
  have hs := stage_sep h e
  simp only [eq,m.av_scale,m.av_sub,m.av_add,m.av_const,hs.mean_zero h hc,hs.mean_sq h hc,
    mom4 h hc e,hm] at he'
  have he3 := mom3 h hr hc e
  have ht :
      (∑ v ∈ s, contribution c v) =
        3 * (∑ v ∈ s, ‖c v‖^4) +
        7/3 * (∑ v ∈ s, 2*‖c v‖*‖c (rot v)‖*‖c (rot (rot v))‖) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold contribution
    ring
  linarith only [ht,he3,he']

lemma sum_rot {R : Type} [AddCommMonoid R] (hr : ∀ v ∈ s, rot v ∈ s) (f : Plane → R) :
    ∑ v ∈ s, f (rot v) = ∑ v ∈ s, f v := by
  refine sum_bij' (fun v _ => rot v) (fun v _ => rot (rot v)) hr
    (fun v hv => hr _ (hr _ hv)) ?_ ?_ ?_
  all_goals simp

end HexWave
end

-- 11. The period lattice of one orbit separates every frequency outside it up to sign.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def period (u : Plane) : AddSubgroup Plane where
  carrier := {z | ch u z = 1 ∧ ch (rot u) z = 1}
  zero_mem' := ⟨ch_zero _,ch_zero _⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    exact ⟨by rw [ch_add,ha₁,hb₁,one_mul],by rw [ch_add,ha₂,hb₂,one_mul]⟩
  neg_mem' := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := ha
    exact ⟨by rw [ch_neg,h₁,star_one],by rw [ch_neg,h₂,star_one]⟩

lemma period_orbit {u v z : Plane} (hv : v ∈ orbit u) (hz : z ∈ period u) : ch v z = 1 := by
  obtain ⟨h₁,h₂⟩ : ch u z = 1 ∧ ch (rot u) z = 1 := hz
  have h₃ : ch (rot (rot u)) z = 1 := by
    rw [rot2,sub_eq_add_neg,add_ch,neg_ch,neg_ch,h₁,h₂,star_one,one_mul]
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_ch,h₁,h₂,h₃,star_one]

def dual (u : Plane) (a b : ℝ) : Plane :=
  ((4*a+2*b)/3) • u + ((2*a+4*b)/3) • rot u

lemma dual_eq {u : Plane} (hu : dot u u = 1) (a b : ℝ) :
    dot u (dual u a b) = a ∧ dot (rot u) (dual u a b) = b := by
  simp only [dual,dot_add,dot_smul,dot_sym (rot u) u,dot_rot,rot_dot,hu]
  constructor <;> ring

lemma dual_period {u : Plane} (hu : dot u u = 1) :
    dual u (2*π) 0 ∈ period u ∧ dual u 0 (2*π) ∈ period u := by
  obtain ⟨a,b⟩ := dual_eq hu (2*π) 0
  obtain ⟨c,d⟩ := dual_eq hu 0 (2*π)
  exact ⟨⟨by simp [ch,a,Complex.exp_two_pi_mul_I], by simp [ch,b]⟩,
         ⟨by simp [ch,c], by simp [ch,d,Complex.exp_two_pi_mul_I]⟩⟩

lemma dot_rot_form (v u : Plane) :
    4*((dot v u)^2 + dot v u * dot v (rot u) + (dot v (rot u))^2) =
      3*dot v v*dot u u := by
  simp only [dot,rot]
  linear_combination (v.1*u.2-v.2*u.1)^2 * rt_sq

lemma dual_recover {u v w : Plane} (hu : dot u u = 1) (ha : dot v u = dot w u)
    (hb : dot v (rot u) = dot w (rot u)) : v=w := by
  have he := dot_rot_form (v + -w) u
  rw [add_dot,add_dot,neg_dot,neg_dot,ha,hb,add_neg_cancel,add_neg_cancel,hu] at he
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact dot_eq _ (by linarith)

lemma lattice {u v : Plane} (hu : dot u u = 1) (h : ¬ Bad (period u) v) :
    ∃ m n : ℤ, v = (m:ℝ) • u + (n:ℝ) • rot u := by
  unfold Bad at h
  push Not at h
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp (h _ (dual_period hu).1)
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp (h _ (dual_period hu).2)
  simp only [dual,dot_add,dot_smul] at hm hn
  refine ⟨m,n,dual_recover hu ?_ ?_⟩
  all_goals
    simp only [add_dot,smul_dot,dot_sym (rot u) u,dot_rot,rot_dot,hu]
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith only [hm,hn]

lemma lattice_norm {u : Plane} (hu : dot u u = 1) (m n : ℝ) :
    dot (m • u + n • rot u) (m • u + n • rot u) = m^2 - m*n + n^2 := by
  simp only [add_dot,smul_dot,dot_add,dot_smul,dot_sym (rot u) u,dot_rot,rot_dot,hu]
  ring

lemma lattice_small (m n : ℤ) (h : m^2 - m*n + n^2 ≤ 4) :
    -2 ≤ m ∧ m ≤ 2 ∧ -2 ≤ n ∧ n ≤ 2 := by
  have a : 3*m^2 ≤ 16 := by nlinarith [sq_nonneg (m-2*n)]
  have b : 3*n^2 ≤ 16 := by nlinarith [sq_nonneg (n-2*m)]
  constructor
  · by_contra! e
    have : m ≤ -3 := by omega
    nlinarith
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    have : 3 ≤ m := by omega
    nlinarith
  · by_contra! e
    have : n ≤ -3 := by omega
    nlinarith
  · by_contra! e
    have : 3 ≤ n := by omega
    nlinarith

set_option maxHeartbeats 2800000 in
lemma small_pair (u : Plane) (m n : ℤ) (h : m^2-m*n+n^2 ≤ 4) :
    ∃ a ∈ orbit u, ∃ b ∈ orbit u, (m:ℝ) • u + (n:ℝ) • rot u = a+b := by
  obtain ⟨ml,mu,nl,nu⟩ := lattice_small m n h
  have h1 : u ∈ orbit u := by simp [orbit]
  have h2 : rot u ∈ orbit u := by simp [orbit]
  have h3 : rot (rot u) ∈ orbit u := by simp [orbit]
  interval_cases m <;> interval_cases n <;> norm_num at h
  · exact ⟨rot (rot u),h3,rot (rot u),h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨rot (rot u),h3,-u,orbit_neg h1,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-u,orbit_neg h1,-u,orbit_neg h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot (rot u),h3,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-u,orbit_neg h1,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,rot (rot u),h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,-u,orbit_neg h1,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-rot u,orbit_neg h2,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,rot (rot u),h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨u,h1,-u,orbit_neg h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨-u,orbit_neg h1,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,rot u,h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,-rot u,orbit_neg h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨-rot u,orbit_neg h2,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,rot u,h2,by norm_num [rot2,two_smul]⟩
  · exact ⟨rot u,h2,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨u,h1,u,h1,by norm_num [rot2,two_smul]⟩
  · exact ⟨u,h1,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩
  · exact ⟨-rot (rot u),orbit_neg h3,-rot (rot u),orbit_neg h3,by norm_num [rot2,two_smul]; abel⟩

lemma orbit_unit {u v : Plane} (hu : dot u u = 1) (hv : v ∈ orbit u) : dot v v = 1 := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_dot,dot_neg,neg_neg,rot_dot,hu]

lemma outside_bad {u v w : Plane} (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (ho : v ∉ orbit u) (hne : v+w ≠ 0) : Bad (period u) (v+w) := by
  by_contra h
  obtain ⟨m,n,hm⟩ := lattice hu h
  have hb : dot (v+w) (v+w) ≤ 4 := by
    rw [add_dot,dot_add,dot_add,hv,hw,dot_sym w v]
    have t := dot_sq_le v w
    rw [hv,hw] at t
    nlinarith
  rw [hm,lattice_norm hu] at hb
  obtain ⟨a,ha,b,hb',he⟩ := small_pair u m n (by exact_mod_cast hb)
  rcases chord hv hw (orbit_unit hu ha) (orbit_unit hu hb') hne (hm.trans he) with rfl|rfl
  · exact ho ha
  exact ho hb'

lemma outside_sep {s : Finset Plane} (h : Shell s) {u : Plane} (hu : u ∈ s) :
    ∃ m : Mean (period u), Separated m (s \ orbit u) := by
  have hu' := h.unit u hu
  apply sep_exists
  · intro v hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    have hv' := h.unit _ h1
    have neq : v+v ≠ 0 := by
      intro he
      have e := congrArg (fun z => dot z v) he
      simp only [add_dot,hv',zero_dot] at e
      norm_num at e
    obtain ⟨z,hz,hn⟩ := outside_bad hu' hv' hv' h2 neq
    refine ⟨z,hz,fun eq => hn ?_⟩
    rw [add_dot,← two_mul,cos_two_mul,eq]
    norm_num
  intro v hv w hw hn
  exact outside_bad hu' (h.unit _ (mem_sdiff.mp hv).1) (h.unit _ (mem_sdiff.mp hw).1)
    (mem_sdiff.mp hv).2 hn

end HexWave
end

-- 12. Averaging over that lattice preserves exterior variance and gives two-point bounds.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c d : Coefs} {u : Plane} {m : Mean (period u)}

lemma Herm.restrict {t : Finset Plane} (hc : Herm s c) (ht : t ⊆ s) : Herm t c :=
  fun v hv => hc v (ht hv)

lemma split_val (ht : orbit u ⊆ s) (c : Coefs) (z y : Plane) (hy : y ∈ period u) :
    val s c (z+y) = val (orbit u) c z + val (s \ orbit u) (trans c z) y := by
  have he : val (orbit u) c (z+y) = val (orbit u) c z := by
    unfold val spec
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [ch_add,period_orbit hv hy,mul_one]
  rw [← he,← vtrans]
  unfold val spec
  rw [← Complex.add_re,add_comm (∑ v ∈ orbit u, _),Finset.sum_sdiff ht]

lemma av_shift (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) :
    m.av (fun y => val s c (z+y)) = val (orbit u) c z := by
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  rw [m.av_cong _ _ (split_val ht c z),m.av_add,m.av_const,
    e.mean_zero (shell_out h u) (herm_trans h' z),add_zero]

lemma av_shift_sq (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) (r : ℝ) :
    m.av (fun y => (r+val s c (z+y))^2) =
      (r+val (orbit u) c z)^2 + mass (s \ orbit u) c := by
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  let g := r+val (orbit u) c z
  let t := s \ orbit u
  have eq (y : Plane) (hy : y ∈ period u) :
      (r+val s c (z+y))^2 = g^2+2*g*val t (trans c z) y+val t (trans c z) y^2 := by
    rw [split_val ht c z y hy]
    unfold g t
    ring
  rw [m.av_cong _ _ eq,m.av_add,m.av_add,m.av_const,m.av_scale,
    e.mean_zero (shell_out h u) (herm_trans h' z),e.mean_sq (shell_out h u) (herm_trans h' z),
    mass_trans,mul_zero,add_zero]

lemma av_shift_energy (h : Shell s) (ht : orbit u ⊆ s) (hc : Herm s c)
    (e : Separated m (s \ orbit u)) (z : Plane) :
    m.av (fun y => energy s c (z+y)) = energy (orbit u) c z + mass (s \ orbit u) c := by
  have hv (d : Plane) := av_shift_sq h ht (herm_dif hc d) e z 0
  simp only [zero_add] at hv
  unfold energy
  rw [m.av_add,hv ex,hv ey,← mass_dif _ (shell_out h u) c]
  ring

lemma conditional_low (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    {a : ℝ} (ha : -1 < a) (low : ∀ z, a ≤ val s c z)
    (z : Plane) : 27/40*mass (s \ orbit u) c < 1+val (orbit u) c z := by
  obtain ⟨m,e⟩ := outside_sep h hu
  have ht := orbit_sub h hr hu
  have hb := m.av_mono (fun y => energy s c (z+y))
    (fun y => 9/4*(1+val s c (z+y))-11/20*(1+val s c (z+y))^2) (by
      intro y _
      obtain ⟨hu',he⟩ := gradient h.unit c a ha low (z+y)
      exact he.trans (major_bnd (ha.le.trans (low _)) hu'))
  rw [av_shift_energy h ht hc e,m.av_sub,m.av_scale,m.av_add,m.av_const,av_shift h ht hc e,
    m.av_scale,av_shift_sq h ht hc e] at hb
  have hv := m.av_pos (fun y => 1+val s c (z+y)) (by
    intro y _
    linarith [low (z+y)])
  rw [m.av_add,m.av_const,av_shift h ht hc e] at hv
  have hen : 0 ≤ energy (orbit u) c z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hen,hb,hv,sq_nonneg (1+val (orbit u) c z)]

def corr (s : Finset Plane) (c : Coefs) (r : Plane) : ℝ :=
  ∑ v ∈ s, ‖c v‖^2 * cos (dot v r)

lemma shift_prod {H : AddSubgroup Plane} {M : Mean H} (h : Shell s) (hc : Herm s c)
    (e : Separated M s) (z r : Plane) :
    M.av (fun y => val s (trans c z) y * val s (trans c (z+r)) y) = corr s c r := by
  rw [e.mean_prod h (herm_trans hc z) (herm_trans hc (z+r))]
  apply sum_congr rfl
  intro v hv
  have eq : trans c z v * trans c (z+r) (-v) = ↑(‖c v‖^2 : ℝ) * ch (-v) r := by
    unfold trans
    rw [ch_add,← mul_neg_herm hc hv]
    calc
      _ = c v * c (-v) * (ch v z * ch (-v) z) * ch (-v) r := by ring
      _ = _ := by rw [← add_ch,add_neg_cancel,zero_ch,mul_one]
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ch_re,
    neg_dot,Real.cos_neg]

lemma conditional_pair (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    {a : ℝ} (ha : -1 < a) (low : ∀ z, a ≤ val s c z) (z r : Plane) :
    -corr (s \ orbit u) c r ≤ (1+val (orbit u) c z)*(1+val (orbit u) c (z+r)) := by
  obtain ⟨m,e⟩ := outside_sep h hu
  have ht := orbit_sub h hr hu
  let t := s \ orbit u
  have h' := hc.restrict (show s \ orbit u ⊆ s from sdiff_subset)
  let g := fun z => 1+val (orbit u) c z
  have eq (y : Plane) (hy : y ∈ period u) :
      (1+val s c (z+y))*(1+val s c (z+r+y)) =
      g z*g (z+r) + g z*val t (trans c (z+r)) y + g (z+r)*val t (trans c z) y +
        val t (trans c z) y*val t (trans c (z+r)) y := by
    rw [split_val ht c z y hy,split_val ht c (z+r) y hy]
    unfold g t
    ring
  have hl (w : Plane) : 0 ≤ 1+val s c w := by linarith [low w]
  have hb := m.av_nn (fun y => (1+val s c (z+y))*(1+val s c (z+r+y)))
    (fun _ _ => mul_nonneg (hl _) (hl _))
  rw [m.av_cong _ _ eq,m.av_add,m.av_add,m.av_add,m.av_const,m.av_scale,m.av_scale,
    e.mean_zero (shell_out h u) (herm_trans h' z),
    e.mean_zero (shell_out h u) (herm_trans h' (z+r)),
    shift_prod (shell_out h u) h' e,mul_zero,mul_zero,add_zero,add_zero] at hb
  exact neg_le_iff_add_nonneg.mpr hb

def part (c : Coefs) (u : Plane) : ℝ :=
  ‖c u‖^2+‖c (rot u)‖^2+‖c (rot (rot u))‖^2

lemma mass_out (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    mass (s \ orbit u) c = mass s c - 2*part c u := by
  have eq : mass (s \ orbit u) c + mass (orbit u) c = mass s c :=
    sum_sdiff (orbit_sub h hr hu)
  have eq' : mass (orbit u) c = 2*part c u := by
    unfold mass part
    rw [sum_orbit _ (h.unit u hu),norm_neg_herm hc hu,norm_neg_herm hc (hr _ hu),
      norm_neg_herm hc (hr _ (hr _ hu))]
    ring
  linarith only [eq,eq']

end HexWave
end

-- 13. Rational bounds on sine and cosine by iterating the derivative test.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma derive_nn (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (p : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t) : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(h t).deriv]; exact p t (interior_subset ht))
  intro t ht
  exact h0.ge.trans (hm (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht)

def err0 (t : ℝ) := 1 - Real.cos t

lemma err0_nn (t : ℝ) (_ : 0 ≤ t) : 0 ≤ err0 t := sub_nonneg.mpr (cos_le_one _)

def err1 (t : ℝ) := (1 * t) / 1 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err1 t := by
  refine derive_nn err1 err0 ?_ (by norm_num [err1]) err0_nn
  intro t
  have e := (((hasDerivAt_id' t).const_mul (1:ℝ)).div_const (1:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err0; ring)

def err2 (t : ℝ) := Real.cos t - (2 - 1 * t ^ 2) / 2

set_option maxHeartbeats 800000 in
lemma err2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err2 t := by
  refine derive_nn err2 err1 ?_ (by norm_num [err2]) err1_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((hasDerivAt_const (x := t) (2 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1:ℝ))).div_const (2:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err1; ring)

def err3 (t : ℝ) := Real.sin t - (6 * t - 1 * t ^ 3) / 6

set_option maxHeartbeats 800000 in
lemma err3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err3 t := by
  refine derive_nn err3 err2 ?_ (by norm_num [err3]) err2_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id' t).const_mul (6:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (1:ℝ))).div_const (6:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err2; ring)

def err4 (t : ℝ) := (24 - 12 * t ^ 2 + 1 * t ^ 4) / 24 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err4_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err4 t := by
  refine derive_nn err4 err3 ?_ (by norm_num [err4]) err3_nn
  intro t
  have e := ((((hasDerivAt_const (x := t) (24 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (12:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (1:ℝ))).div_const (24:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err3; ring)

def err5 (t : ℝ) := (120 * t - 20 * t ^ 3 + 1 * t ^ 5) / 120 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err5_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err5 t := by
  refine derive_nn err5 err4 ?_ (by norm_num [err5]) err4_nn
  intro t
  have e := (((((hasDerivAt_id' t).const_mul (120:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (20:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (1:ℝ))).div_const (120:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err4; ring)

def err6 (t : ℝ) := Real.cos t - (720 - 360 * t ^ 2 + 30 * t ^ 4 - 1 * t ^ 6) / 720

set_option maxHeartbeats 800000 in
lemma err6_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err6 t := by
  refine derive_nn err6 err5 ?_ (by norm_num [err6]) err5_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((((hasDerivAt_const (x := t) (720 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (360:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (30:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (1:ℝ))).div_const (720:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err5; ring)

def err7 (t : ℝ) := Real.sin t - (5040 * t - 840 * t ^ 3 + 42 * t ^ 5 - 1 * t ^ 7) / 5040

set_option maxHeartbeats 800000 in
lemma err7_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err7 t := by
  refine derive_nn err7 err6 ?_ (by norm_num [err7]) err6_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id' t).const_mul (5040:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (840:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (42:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (1:ℝ))).div_const (5040:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err6; ring)

def err8 (t : ℝ) := (40320 - 20160 * t ^ 2 + 1680 * t ^ 4 - 56 * t ^ 6 + 1 * t ^ 8) / 40320 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err8_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err8 t := by
  refine derive_nn err8 err7 ?_ (by norm_num [err8]) err7_nn
  intro t
  have e := ((((((hasDerivAt_const (x := t) (40320 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (20160:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (1680:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (56:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (1:ℝ))).div_const (40320:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err7; ring)

def err9 (t : ℝ) := (362880 * t - 60480 * t ^ 3 + 3024 * t ^ 5 - 72 * t ^ 7 + 1 * t ^ 9) / 362880 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err9_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err9 t := by
  refine derive_nn err9 err8 ?_ (by norm_num [err9]) err8_nn
  intro t
  have e := (((((((hasDerivAt_id' t).const_mul (362880:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (60480:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (3024:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (72:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (1:ℝ))).div_const (362880:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err8; ring)

def err10 (t : ℝ) := Real.cos t - (3628800 - 1814400 * t ^ 2 + 151200 * t ^ 4 - 5040 * t ^ 6 + 90 * t ^ 8 - 1 * t ^ 10) / 3628800

set_option maxHeartbeats 800000 in
lemma err10_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err10 t := by
  refine derive_nn err10 err9 ?_ (by norm_num [err10]) err9_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((((((hasDerivAt_const (x := t) (3628800 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1814400:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (151200:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (5040:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (90:ℝ))).sub
    (((hasDerivAt_id' t).pow 10).const_mul (1:ℝ))).div_const (3628800:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err9; ring)

def err11 (t : ℝ) := Real.sin t - (39916800 * t - 6652800 * t ^ 3 + 332640 * t ^ 5 - 7920 * t ^ 7 + 110 * t ^ 9 - 1 * t ^ 11) / 39916800

set_option maxHeartbeats 800000 in
lemma err11_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err11 t := by
  refine derive_nn err11 err10 ?_ (by norm_num [err11]) err10_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((((((hasDerivAt_id' t).const_mul (39916800:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (6652800:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (332640:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (7920:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (110:ℝ))).sub
    (((hasDerivAt_id' t).pow 11).const_mul (1:ℝ))).div_const (39916800:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err10; ring)

def err12 (t : ℝ) := (479001600 - 239500800 * t ^ 2 + 19958400 * t ^ 4 - 665280 * t ^ 6 + 11880 * t ^ 8 - 132 * t ^ 10 + 1 * t ^ 12) / 479001600 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err12_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err12 t := by
  refine derive_nn err12 err11 ?_ (by norm_num [err12]) err11_nn
  intro t
  have e := ((((((((hasDerivAt_const (x := t) (479001600 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (239500800:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (19958400:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (665280:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (11880:ℝ))).sub
    (((hasDerivAt_id' t).pow 10).const_mul (132:ℝ))).add
    (((hasDerivAt_id' t).pow 12).const_mul (1:ℝ))).div_const (479001600:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err11; ring)

def err13 (t : ℝ) := (6227020800 * t - 1037836800 * t ^ 3 + 51891840 * t ^ 5 - 1235520 * t ^ 7 + 17160 * t ^ 9 - 156 * t ^ 11 + 1 * t ^ 13) / 6227020800 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err13_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err13 t := by
  refine derive_nn err13 err12 ?_ (by norm_num [err13]) err12_nn
  intro t
  have e := (((((((((hasDerivAt_id' t).const_mul (6227020800:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (1037836800:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (51891840:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (1235520:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (17160:ℝ))).sub
    (((hasDerivAt_id' t).pow 11).const_mul (156:ℝ))).add
    (((hasDerivAt_id' t).pow 13).const_mul (1:ℝ))).div_const (6227020800:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err12; ring)

lemma atR : -32330/100000 < cos (19/10) ∧ cos (19/10) < -32328/100000 ∧
    94629/100000 < sin (19/10) ∧ sin (19/10) < 94631/100000 := by
  have a := err10_nn (19/10) (by norm_num)
  have b := err11_nn (19/10) (by norm_num)
  have c := err12_nn (19/10) (by norm_num)
  have d := err13_nn (19/10) (by norm_num)
  norm_num [err10,err11,err12,err13] at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
def cubic (t : ℝ) : ℝ :=
  (5284718494769082753 - 1591826344467747147 * t + 270600740354304936 * t ^ 2 - 35413038705058576 * t ^ 3) / 1871100000000000000

def quadCos (t : ℝ) : ℝ :=
  (369600000000000000 - 2081321056136768583 * t + 1468397329201633205 * t ^ 2) / 369600000000000000

set_option maxHeartbeats 5500000 in
lemma cubic_pos (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 < cubic t := by
  have a : 0 ≤ t - 0 := sub_nonneg.mpr hl
  have b : 0 ≤ 1 - t := sub_nonneg.mpr hu
  have e : cubic t = 1964039925975290983/1871100000000000000 +
        (3320678568793791770 * (1 - t) ^ 3
        + 8370209361913628163 * (t - 0) * (1 - t) ^ 2
        + 7048983757800185952 * (t - 0) ^ 2 * (1 - t)
        + 1964039925975290983 * (t - 0) ^ 3) / 1871100000000000000 := by
    unfold cubic
    ring
  rw [e]
  positivity

set_option maxHeartbeats 2000000 in
lemma dir_cos (a : ℝ) (ha : a^2 ≤ 1) :
    cos (19/5*a) ≤ quadCos (a^2) := by
  have h := err12_nn |19/5*a| (abs_nonneg _)
  unfold err12 at h
  rw [Real.cos_abs,show |19/5*a|^12 = (19/5*a)^12 from Even.pow_abs (by decide) _,
    show |19/5*a|^10 = (19/5*a)^10 from Even.pow_abs (by decide) _,
    show |19/5*a|^8 = (19/5*a)^8 from Even.pow_abs (by decide) _,
    show |19/5*a|^6 = (19/5*a)^6 from Even.pow_abs (by decide) _,
    show |19/5*a|^4 = (19/5*a)^4 from Even.pow_abs (by decide) _,sq_abs] at h
  have b := mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (a^2-3/4)))
    (cubic_pos _ (sq_nonneg a) ha).le
  unfold cubic at b
  unfold quadCos
  linarith only [h,b]

lemma dir_mean (a b c : ℝ) (h : a^2+b^2+c^2=3/2) (h' : a^4+b^4+c^4=9/8) :
    quadCos (a^2)+quadCos (b^2)+quadCos (c^2) ≤ -(3*13/40) := by
  unfold quadCos
  linarith

end HexWave
end

-- 14. Comparison of the three displacements at distance 19/5.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def hop (u : Plane) : Plane := (-(19/5):ℝ) • u

lemma three_cos {v u : Plane} (hv : dot v v = 1) (hu : dot u u = 1) :
    cos (dot v (hop u)) + cos (dot v (hop (rot u))) + cos (dot v (hop (rot (rot u))))
      ≤ -(3*13/40) := by
  have h := dot_rot_form v u
  rw [hv,hu] at h
  have hs : dot v u + dot v (rot u) + dot v (rot (rot u)) = 0 := by
    rw [← dot_add,← dot_add,rot_total,dot_zero]
  have hr : dot v (rot (rot u)) = -(dot v u + dot v (rot u)) :=
    eq_neg_of_add_eq_zero_right hs
  have h2 : (dot v u)^2+(dot v (rot u))^2+(dot v (rot (rot u)))^2 = 3/2 := by
    rw [hr]
    linarith only [h]
  have h4 : (dot v u)^4+(dot v (rot u))^4+(dot v (rot (rot u)))^4 = 9/8 := by
    have hh := congrArg (fun x : ℝ => x^2) h2
    rw [hr] at hh ⊢
    linarith only [hh]
  have hu' (w : Plane) (hw : dot w w = 1) :
      cos (dot v (hop w)) ≤ quadCos ((dot v w)^2) := by
    rw [hop,dot_smul,neg_mul,Real.cos_neg]
    apply dir_cos
    simpa only [hv,hw,mul_one] using dot_sq_le v w
  exact (add_le_add (add_le_add (hu' u hu) (hu' _ (by rw [rot_dot,hu])))
    (hu' _ (by rw [rot_dot,rot_dot,hu]))).trans (dir_mean _ _ _ h2 h4)

lemma corr_sum (s : Finset Plane) (h : Shell s) (c : Coefs) {u : Plane}
    (hu : dot u u = 1) :
    corr s c (hop u)+corr s c (hop (rot u))+corr s c (hop (rot (rot u))) ≤
      -(3*13/40)*mass s c := by
  unfold corr mass
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [← mul_add,← mul_add,mul_comm (-(3*13/40))]
  exact mul_le_mul_of_nonneg_left (three_cos (h.unit _ hv) hu) (sq_nonneg _)

def axR := cos (19/5)+2*cos (19/10)
def ayR := 2*sin (19/10)-sin (19/5)
def betaR := (axR+√3*ayR)/3
def gammaR := (ayR-√3*axR)/3

lemma bounds_R : 193/200 < betaR ∧ betaR < 1 ∧ 83/50 < gammaR ∧ gammaR < √3 := by
  obtain ⟨ht,ht',hv,hv'⟩ := atR
  have a : -(14376/10000) ≤ axR ∧ axR ≤ -(14374/10000) := by
    unfold axR
    rw [show (19:ℝ)/5=2*(19/10) from by norm_num,cos_two_mul]
    constructor <;> nlinarith
  have b : 25044/10000 ≤ ayR ∧ ayR ≤ 25047/10000 := by
    unfold ayR
    rw [show (19:ℝ)/5=2*(19/10) from by norm_num,sin_two_mul]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr ht'.le),
      mul_nonneg (sub_nonneg.mpr hv'.le) (sub_nonneg.mpr ht.le)]
  have f1 := mul_le_mul rt_lo.le b.1 (by norm_num) (sqrt_nonneg 3)
  have f2 := mul_le_mul rt_hi.le b.2 (by linarith [b.1]) (by norm_num)
  have f3 := mul_le_mul rt_lo.le (neg_le_neg a.2) (by norm_num) (sqrt_nonneg 3)
  have f4 := mul_le_mul rt_hi.le (neg_le_neg a.1) (by linarith [a.2]) (by norm_num)
  unfold betaR gammaR
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [a.1,a.2,b.1,b.2,rt_lo]

lemma angle_cos (d : ℝ) :
    2*cos (2*π/3+d) = -(cos d+√3*sin d) := by
  rw [show 2*π/3 = π-π/3 from by ring,cos_add,cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three]
  ring

lemma angle_sum (d : ℝ) :
    2*(cos (2*π/3+d+-(19/5))+2*cos (2*π/3+d+19/10)) =
    -3*(betaR*cos d-gammaR*sin d) := by
  unfold betaR gammaR axR ayR
  rw [show 2*π/3 = π-π/3 from by ring,cos_add,cos_add (π-π/3+d),cos_add,sin_add,
    cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,cos_neg,sin_neg]
  ring

set_option maxHeartbeats 800000 in
lemma polar_bnd {p C S : ℝ} (hp : 2/5 ≤ p) (hp' : p ≤ 1)
    (hc : 1/2 ≤ C) (hs : 0 ≤ S) (hcs : S^2+C^2=1) :
    (1-p*(C+√3*S))*(1-p*(betaR*C-gammaR*S)) ≤ (1-p)*(1-193/200*p) := by
  obtain ⟨b0,b1,c0,c1⟩ := bounds_R
  have hc' : C ≤ 1 := by nlinarith [sq_nonneg S]
  have a : 0 ≤ p*C := mul_nonneg (by linarith) (by linarith)
  have a' : p*C ≤ 1 := by nlinarith
  have f : gammaR-√3+p*C*(√3*betaR-gammaR) ≤ 0 := by
    have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a') (sub_nonpos.mpr c1.le)
    have t := mul_nonpos_of_nonneg_of_nonpos a (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg 3)
      (sub_nonpos.mpr b1.le))
    linarith only [e,t]
  have h : 3*(1-C) ≤ 2*S^2 := by nlinarith
  have g : 4/3 ≤ p*(betaR+√3*gammaR) := by
    have k := mul_le_mul rt_lo.le c0.le (by norm_num) (sqrt_nonneg _)
    have h' : (10/3:ℝ) ≤ betaR+√3*gammaR := by linarith
    exact (show (4:ℝ)/3=2/5*(10/3) from by norm_num).trans_le
      (mul_le_mul hp h' (by norm_num) (by linarith))
  have t : (1+betaR)*(1-C)-p*(betaR+√3*gammaR)*S^2+
      S*(gammaR-√3+p*C*(√3*betaR-gammaR)) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right (show 1+betaR ≤ 2 by linarith)
      (sub_nonneg.mpr hc'),h,mul_le_mul_of_nonneg_right g (sq_nonneg S),
      mul_nonpos_of_nonneg_of_nonpos hs f]
  calc
    _ ≤ (1-p)*(1-betaR*p) := by
      have e := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) t
      linear_combination e + (p^2*betaR)*hcs
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp')
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right b0.le (by linarith)) _

lemma angle_bnd {p d U : ℝ} (hp : p ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ π/3)
    (hu : U ≤ 13/60)
    (h : U ≤ (1-p*(cos d+√3*sin d))*(1-p*(betaR*cos d-gammaR*sin d))) :
    U ≤ (1-p)*(1-193/200*p) := by
  by_cases hb : p ≤ 2/5
  · nlinarith
  have hc : 1/2 ≤ cos d := by
    rw [← Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hd (by linarith [pi_pos]) hd'
  have hs := sin_nonneg_of_nonneg_of_le_pi hd (show d ≤ π by linarith [pi_pos])
  exact h.trans (polar_bnd (le_of_not_ge hb) hp hc hs (sin_sq_add_cos_sq _))

end HexWave
end

-- 15. Prescribing the angles of two terms of a triple and optimizing the third.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane}

def Form (u : Plane) (c : Coefs) (A B D : ℝ) : Prop :=
  ∀ z : Plane, val (orbit u) c z =
   2*(‖c u‖*cos (A+dot u z)+‖c (rot u)‖*cos (B+dot (rot u) z)+
      ‖c (rot (rot u))‖*cos (D+dot (rot (rot u)) z))

lemma real_pair (h : Herm s c) (hu : u ∈ s) (z : Plane) :
    (c u*ch u z).re+(c (-u)*ch (-u) z).re =
    2*‖c u‖*cos ((c u).arg + dot u z) := by
  rw [h u hu,neg_ch,← star_mul',Complex.star_def,Complex.conj_re,
    Complex.mul_re,ch_re,ch_im,Real.cos_add]
  linear_combination -2*cos (dot u z)*(Complex.norm_mul_cos_arg (c u)) +
    2*sin (dot u z)*(Complex.norm_mul_sin_arg (c u))

lemma form_exists (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    ∃ A B D, Form u c A B D ∧ -π ≤ A+B+D ∧ A+B+D ≤ π := by
  let A := (c u).arg
  let B := (c (rot u)).arg
  let D := (c (rot (rot u))).arg
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) (A+B+D) (-π)
  rw [zsmul_eq_mul] at hn
  refine ⟨A,B,D-n*(2*π),?_,by linarith [hn.1],by linarith [hn.2]⟩
  intro z
  rw [show D - ↑n*(2*π)+dot (rot (rot u)) z = (D+dot (rot (rot u)) z)-n*(2*π) by ring,
    Real.cos_sub_int_mul_two_pi]
  unfold val spec
  rw [sum_orbit _ (h.unit u hu)]
  simp only [Complex.add_re]
  unfold A B D
  linarith only [real_pair hc hu z,real_pair hc (hr _ hu) z,real_pair hc (hr _ (hr _ hu)) z]

lemma same_orbit (u : Plane) : orbit (-u) = orbit u := by
  ext v
  simp only [orbit,rot_neg,neg_neg,Finset.mem_insert,Finset.mem_singleton]
  tauto

lemma orient (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s) :
    ∃ w ∈ s, ‖c w‖ = ‖c u‖ ∧ ‖c (rot w)‖ = ‖c (rot u)‖ ∧
      ‖c (rot (rot w))‖ = ‖c (rot (rot u))‖ ∧
      ∃ A B D, Form w c A B D ∧ 0 ≤ A+B+D ∧ A+B+D ≤ π := by
  obtain ⟨A,B,D,F,hl,hh⟩ := form_exists h hr hc hu
  by_cases hp : 0 ≤ A+B+D
  · exact ⟨u,hu,rfl,rfl,rfl,A,B,D,F,hp,hh⟩
  have h1 := norm_neg_herm hc hu
  have h2 : ‖c (rot (-u))‖ = ‖c (rot u)‖ := by rw [rot_neg,norm_neg_herm hc (hr _ hu)]
  have h3 : ‖c (rot (rot (-u)))‖ = ‖c (rot (rot u))‖ := by
    rw [rot_neg,rot_neg,norm_neg_herm hc (hr _ (hr _ hu))]
  refine ⟨-u,h.neg _ hu,h1,h2,h3,-A,-B,-D,?_,by linarith,by linarith⟩
  intro z
  rw [same_orbit,F z,h1,h2,h3]
  simp only [rot_neg,neg_dot,← neg_add,Real.cos_neg]

lemma set_pair {u : Plane} (hu : dot u u = 1) (A B D x y : ℝ) :
    ∃ z, A + dot u z = x ∧ B + dot (rot u) z = y ∧
        D+dot (rot (rot u)) z = A+B+D-x-y := by
  obtain ⟨a,b⟩ := dual_eq hu (x-A) (y-B)
  refine ⟨dual u (x-A) (y-B),by linarith,by linarith,?_⟩
  rw [rot2,sub_eq_add_neg,add_dot,neg_dot,neg_dot,a,b]
  ring

lemma signed_cos (r z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ x : ℝ, cos x = -z ∧ -z ≤ cos (r-x) := by
  let t := Real.arccos (-z)
  have hc : cos t = -z := Real.cos_arccos (by linarith) (by linarith)
  by_cases h : -z ≤ cos (r-t)
  · exact ⟨t,hc,h⟩
  refine ⟨-t,by rw [cos_neg,hc],?_⟩
  rw [cos_sub,hc] at h
  rw [sub_neg_eq_add,cos_add,hc]
  nlinarith [cos_le_one r]

lemma min_two (b c t : ℝ) :
    ∃ y : ℝ, b*cos y+c*cos (t-y) = -√(b^2+c^2+2*b*c*cos t) := by
  let w : ℂ := ⟨b+c*cos t,c*sin t⟩
  have h1 : ‖w‖ * cos w.arg = b+c*cos t := Complex.norm_mul_cos_arg w
  have h2 : ‖w‖ * sin w.arg = c*sin t := Complex.norm_mul_sin_arg w
  have e : b^2+c^2+2*b*c*cos t = ‖w‖^2 := by
    calc
      _ = (b+c*cos t)^2+(c*sin t)^2 := by
        linear_combination -(c^2)*Real.sin_sq_add_cos_sq t
      _ = _ := by
        rw [← h1,← h2]
        linear_combination ‖w‖^2*(Real.sin_sq_add_cos_sq w.arg)
  refine ⟨w.arg+π,?_⟩
  rw [cos_sub,cos_add_pi,sin_add_pi,e,sqrt_sq (norm_nonneg _)]
  linear_combination cos w.arg*h1 + sin w.arg*h2 - ‖w‖*(Real.sin_sq_add_cos_sq w.arg)

lemma extreme {A B D a b d x t : ℝ} (hu : dot u u = 1) (F : Form u c A B D)
    (ha : 3*‖c u‖ = x*a) (hb : 3*‖c (rot u)‖ = x*b) (hd : 3*‖c (rot (rot u))‖ = x*d)
    (hx : 0 ≤ x) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ z, 3*val (orbit u) c z ≤ -2*x*(a*t+√(b^2+d^2-2*b*d*t)) := by
  obtain ⟨i,hi,hr⟩ := signed_cos (A+B+D) t ht ht'
  obtain ⟨j,hj⟩ := min_two b d (A+B+D-i)
  obtain ⟨z,hz,hz',hz''⟩ := set_pair hu A B D i j
  have hg : √(b^2+d^2-2*b*d*t) ≤ √(b^2+d^2+2*b*d*cos (A+B+D-i)) := by
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*b*d by positivity)]
  refine ⟨z,?_⟩
  rw [F z,hz,hz',hz'',hi]
  have hp := mul_le_mul_of_nonneg_left hg hx
  linear_combination -2*t*ha + 2*cos j*hb + 2*cos (A+B+D-i-j)*hd + 2*x*hj + 2*hp

lemma spread {A B D a b d x : ℝ} (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s)
    (hc : Herm s c) (hu : u ∈ s)
    {r : ℝ} (h0 : -1 < r) (low : ∀ z, r ≤ val s c z)
    (F : Form u c A B D) (ha : 3*‖c u‖ = x*a) (hb : 3*‖c (rot u)‖ = x*b)
    (hd : 3*‖c (rot (rot u))‖ = x*d)
    (hx : 0 ≤ x) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hv : mass (s \ orbit u) c = 2/3*(1-x^2)) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      x*(a*t + Real.sqrt (b^2+d^2-2*b*d*t)) < 3/2*(1-9/20*(1-x^2)) := by
  intro t ht ht'
  obtain ⟨z,hz⟩ := extreme (h.unit u hu) F ha hb hd hx hb0 hd0 ht ht'
  linarith only [conditional_low h hr hc hu h0 low z,hz,hv]

end HexWave
end

-- 16. Force the three angles to coincide modulo a full turn, and average three displacements.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane} {A B D : ℝ}

lemma align (hu : dot u u = 1) (F : Form u c A B D)
    {d : ℝ} (e : 3*d=A+B+D) :
    ∃ z : Plane, ∀ r : Plane, val (orbit u) c (z+r) =
      2*(‖c u‖*cos (2*π/3+d+dot u r)+‖c (rot u)‖*cos (2*π/3+d+dot (rot u) r)+
        ‖c (rot (rot u))‖*cos (2*π/3+d+dot (rot (rot u)) r)) := by
  obtain ⟨z,hz,hz',hz''⟩ := set_pair hu A B D (2*π/3+d) (2*π/3+d)
  refine ⟨z,?_⟩
  intro r
  rw [F,dot_add,dot_add,dot_add,← add_assoc A,← add_assoc B,← add_assoc D,hz,hz',hz'',
    show A+B+D-(2*π/3+d)-(2*π/3+d)+dot (rot (rot u)) r =
      (2*π/3+d+dot (rot (rot u)) r)-2*π by linarith,Real.cos_sub_two_pi]

def amp (c : Coefs) (u : Plane) : ℝ := ‖c u‖ + ‖c (rot u)‖ + ‖c (rot (rot u))‖

lemma align_vals (hu : dot u u = 1) (F : Form u c A B D)
    {d : ℝ} (e : 3*d=A+B+D) :
    ∃ z : Plane, val (orbit u) c z = -amp c u*(cos d+√3*sin d) ∧
      val (orbit u) c (z+hop u) + val (orbit u) c (z+hop (rot u)) +
        val (orbit u) c (z+hop (rot (rot u))) = -3*amp c u*(betaR*cos d-gammaR*sin d) := by
  obtain ⟨z,hz⟩ := align hu F e
  refine ⟨z,?_,?_⟩
  · have he := hz 0
    simp only [add_zero,dot_zero] at he
    rw [he]
    unfold amp
    linear_combination (‖c u‖+‖c (rot u)‖+‖c (rot (rot u))‖)*(angle_cos d)
  have h1 : dot (rot u) u = -1/2 := by rw [dot_sym,dot_rot,hu]
  have h2 : dot (rot (rot u)) u = -1/2 := by rw [dot_sym,dot_rot2,hu]
  rw [hz,hz,hz]
  simp only [hop,dot_smul,rot_dot,h1,h2,dot_rot,dot_rot2,hu,mul_one,
    show -(19/5:ℝ)*(-1/2)=19/10 by norm_num]
  unfold amp
  linear_combination (‖c u‖+‖c (rot u)‖+‖c (rot (rot u))‖)*(angle_sum d)

lemma cor_bound (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hu : u ∈ s) {a : ℝ} (ha : -1 < a) (low : ∀ z, a ≤ val s c z)
    (F : Form u c A B D) (ht : 0 ≤ A+B+D) (ht' : A+B+D ≤ π)
    {x : ℝ} (hv : mass (s \ orbit u) c = 2/3*(1-x^2)) (hp : amp c u ≤ 1) :
    13/60*(1-x^2) ≤ (1-amp c u)*(1-193/200*amp c u) := by
  let d := (A+B+D)/3
  obtain ⟨z,he,he'⟩ := align_vals (h.unit u hu) F (show 3*d=A+B+D by unfold d; ring)
  apply angle_bnd hp (show 0 ≤ d from div_nonneg ht (by norm_num))
    (show d ≤ π/3 from div_le_div_of_nonneg_right ht' (by norm_num))
    (by nlinarith [sq_nonneg x])
  have h1 := conditional_pair h hr hc hu ha low z (hop u)
  have h2 := conditional_pair h hr hc hu ha low z (hop (rot u))
  have h3 := conditional_pair h hr hc hu ha low z (hop (rot (rot u)))
  have h4 := corr_sum _ (shell_out h u) c (h.unit u hu)
  rw [he] at h1 h2 h3
  rw [hv] at h4
  have h5 := congrArg (fun r => (1 + -amp c u * (cos d+√3*sin d))*r) he'
  linarith only [h1,h2,h3,h4,h5]

end HexWave
end

-- 17. Scalar inequalities for normalized orbit amplitudes.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma agThree (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27*u*v*w ≤ (u+v+w)^3 := by
  have h : 0 ≤ (u+v-2*w)^2 * (4*u+4*v+w) + 27*w*(u-v)^2 := by positivity
  linarith only [h]

lemma lBound {a b c w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) :
    0 ≤ w ∧ w ≤ 1 ∧ a*b*c ≤ 1 ∧ (a*b*c ≤ 2/3 ∨ a*b*c ≤ 4*w-3) ∧
    (a^4+b^4+c^4)/9 ≤ 1 - 2/3*(a*b*c) := by
  have w0 : 0 ≤ w := by linarith
  have hs : (3*w)^2 = (a+b+c)^2 := by rw [hw]
  have w1 : w ≤ 1 := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),sq_nonneg (w-1),h,hs]
  have L : (a*b*c)^2 ≤ ((3*w^2-1)/2)^3 := by
    have he : (3*w^2-1)/2 = (a*b+b*c+c*a)/3 := by linarith only [h,hs]
    rw [he]
    linarith only [agThree (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)]
  have l1 : a*b*c ≤ 1 := by
    have ht : (3*w^2-1)/2 ≤ 1 := by nlinarith [mul_nonneg w0 (sub_nonneg.mpr w1)]
    have he := L.trans ((Odd.pow_le_pow (show Odd 3 from by decide)).mpr ht)
    nlinarith only [he, sq_nonneg (a*b*c-1)]
  refine ⟨w0,w1,l1,?_,?_⟩
  · by_cases ht : w ≤ 11/12
    · left
      have he : (3*w^2-1)/2 ≤ (3*(11/12:ℝ)^2-1)/2 := by nlinarith
      have he' := L.trans ((Odd.pow_le_pow (show Odd 3 from by decide)).mpr he)
      nlinarith only [he',sq_nonneg (a*b*c-2/3)]
    right
    have hpos : 0 ≤ w-11/12 := by linarith
    have hpos' : 0 ≤ 1-w := by linarith
    have he : ((3*w^2-1)/2)^3 ≤ (4*w-3)^2 := by
      rw [← sub_nonneg]
      have eq : (4*w-3)^2 - ((3*w^2-1)/2)^3 =
          113373/8*(1-w)^6 + 225099*(w-11/12)*(1-w)^5 +
          833004*(w-11/12)^2*(1-w)^4 + 1296000*(w-11/12)^3*(1-w)^3 +
          922752*(w-11/12)^4*(1-w)^2 + 248832*(w-11/12)^5*(1-w) := by ring
      rw [eq]
      positivity
    apply le_of_sq_le_sq _ (by linarith : 0 ≤ 4*w-3)
    exact L.trans he
  · have e : (3*a*b*c)^2 ≤ (a^2*b^2+b^2*c^2+c^2*a^2)^2 := by
      have eh := congrArg (fun r : ℝ => 3*(a*b*c)^2*r) h
      linarith only [eh, sq_nonneg (a^2*b^2-b^2*c^2), sq_nonneg (b^2*c^2-c^2*a^2),
        sq_nonneg (c^2*a^2-a^2*b^2)]
    have e' := le_of_sq_le_sq e (by positivity)
    have e'' := congrArg (fun r : ℝ => r^2) h
    linarith only [e',e'']

lemma class_small {a b c x w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 ≤ x) (hs : x ≤ 4/5)
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) :
    2/3*x^2*((a^4+b^4+c^4)/9) + 28/27*x*(a*b*c) ≤ 159/200 := by
  obtain ⟨w0,w1,L,Hh,P⟩ := lBound ha hb hc h hw
  have e := mul_le_mul_of_nonneg_left P (sq_nonneg x)
  have hx' : 0 ≤ 7/3-x := by linarith
  by_cases hal : x ≤ 2/3
  · have h1 := mul_nonneg (sub_nonneg.mpr L) (mul_nonneg hx hx')
    have h2 := mul_nonneg (sub_nonneg.mpr hal) hx
    linarith only [e,h1,h2,hal]
  rcases Hh with small | big
  · have h1 := mul_nonneg (sub_nonneg.mpr small) (mul_nonneg hx hx')
    have h2 := mul_nonneg (sub_nonneg.mpr hs) hx
    linarith only [e,h1,h2,hs]
  have hmid := mul_nonneg (show 0 ≤ x-2/3 by linarith) (sub_nonneg.mpr hs)
  have hline : x*w ≤ 101/200*x + 33/100 := by
    have p1 : x*w ≤ 1 := by nlinarith
    by_contra! hbad
    have c := mul_le_mul (show 1-x*w ≤ 1-(101/200*x+33/100) by linarith)
      (show 1-193/200*(x*w) ≤ 1-193/200*(101/200*x+33/100) by linarith)
      (by linarith) (by linarith)
    linarith only [cor,c,hmid,hal,hs]
  have h1 : x*(a*b*c) ≤ 4*(101/200*x+33/100)-3*x := by
    linarith only [mul_le_mul_of_nonneg_left big hx, hline]
  linarith only [e,mul_le_mul_of_nonneg_left h1 hx',hmid,hal,hs]

lemma big_lower {a b c x M : ℝ} (ha : 1 ≤ a)
    (h : a^2+b^2+c^2 = 3) (hx : 0 < x)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*M) :
    x*(a^2+1) < 2*a*M := by
  have ap : 0 < a := by linarith
  let z := 1 - (3-a^2)/(4*a^2)
  have zl : 0 ≤ z := by
    unfold z
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have zu : z ≤ 1 := by
    unfold z
    have hp : 0 ≤ 3-a^2 := by nlinarith
    exact sub_le_self _ (by positivity)
  have hz : 4*a^2*z = 5*a^2-3 := by
    unfold z
    field_simp
    ring
  have he : (3-a^2)/(2*a) ≤ Real.sqrt (b^2+c^2-2*b*c*z) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sq_nonneg (b-c)) (mul_nonneg zl (sq_nonneg a))
    have g : (3-a^2)^2 = (b^2+c^2)*(1-z)*(2*a)^2 := by
      have h1 : 3-a^2 = b^2+c^2 := by linarith
      calc
        _ = (3-a^2)*(b^2+c^2) := by rw [← h1]; ring
        _ = _ := by linear_combination (b^2+c^2)*hz
    linarith only [g,k]
  have y := hi z zl zu
  have e : x*(a*z+(3-a^2)/(2*a)) < 3/2*M :=
    lt_of_le_of_lt (by gcongr) y
  have ee := mul_lt_mul_of_pos_left e (show 0 < 4*a by positivity)
  have aux : 4*a*(x*(a*z+(3-a^2)/(2*a))) = 3*x*(a^2+1) := by
    unfold z
    field_simp
    ring
  linarith

lemma big_spread {a b c x w : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c)
    (hx : 4/5 ≤ x) (h1 : x ≤ 1)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*(1-9/20*(1-x^2))) :
    15/16 < w := by
  have x0 : 0 < x := by linarith
  have a0 : 0 < a := by linarith
  have M : 1-9/20*(1-x^2) ≤ 21/20*x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h1),hx]
  have e := big_lower ha h x0 hi
  have ma : a^2+1 < 21/10*a := by
    apply lt_of_mul_lt_mul_left _ x0.le
    linarith only [e, mul_le_mul_of_nonneg_left M a0.le]
  have au : a < 11/8 := by
    by_contra! h0
    nlinarith only [ma,h0,sq_nonneg (a-11/8)]
  by_contra! hu
  have t := hi (4/5) (by norm_num) (by norm_num)
  have eh : (63/40-4/5*a)^2 ≤ b^2+c^2-2*b*c*(4/5) := by
    have k1 : 0 ≤ (45/16-a)^2-(b+c)^2 := by
      have he : 0 ≤ 45/16-a-(b+c) := by linarith
      nlinarith [mul_nonneg he (show 0 ≤ 45/16-a+(b+c) by linarith)]
    linarith only [h,k1,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr au.le),ha,au]
  have y := Real.le_sqrt_of_sq_le eh
  linarith only [mul_le_mul_of_nonneg_left y x0.le,t,M]

lemma big_deviation {a b c w : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ a) (hc : c ≤ a) (hw : 3*w = a+b+c)
    (h : a^2+b^2+c^2 = 3) (hw' : 15/16 < w) (w1 : w ≤ 1) :
    2/5*a*(1-w) ≤ (a-1)^2 := by
  let u := Real.sqrt (1-w)
  have hu : u^2 = 1-w := Real.sq_sqrt (by linarith)
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1/4 := by nlinarith
  have v : 1-w^2 ≤ 2*(a-w)^2 := by
    have e := congrArg (fun z : ℝ => (z-a)^2) hw
    have e' := congrArg (fun z : ℝ => a*z) hw
    linarith only [e,e',h,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  have huv : 49/50*u ≤ a-w := by
    apply le_of_sq_le_sq _ (by linarith : 0 ≤ a-w)
    linarith only [v,hu,mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr w1),sq_nonneg u]
  have hau : 1+73/100*u ≤ a := by
    linarith only [hu,huv,mul_nonneg u0 (sub_nonneg.mpr u1)]
  have hp : 0 ≤ (a-(1+73/100*u)) * (a-1+73/100*u-2/5*u^2) := by
    apply mul_nonneg (sub_nonneg.mpr hau)
    linarith only [ha,u0,mul_nonneg u0 (sub_nonneg.mpr u1)]
  rw [← hu]
  linarith only [hp,sq_nonneg u,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr u1)]

lemma class_large {a b c x w : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a) (hac : c ≤ a)
    (h : a^2+b^2+c^2 = 3) (hw : 3*w = a+b+c) (hx : 0 < x) (h1 : x ≤ 1)
    (hi : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      x*(a*z + Real.sqrt (b^2+c^2-2*b*c*z)) < 3/2*(1-9/20*(1-x^2)))
    (cor : 13/60*(1-x^2) ≤ (1-x*w)*(1-193/200*(x*w))) : x ≤ 4/5 := by
  by_contra! hbig
  have W := big_spread ha hb hc h hw hbig.le h1 hi
  obtain ⟨_,w1,_⟩ := lBound (show 0 ≤ a by linarith) hb hc h hw
  have p1 : x*w ≤ 1 := by nlinarith
  by_cases hm : x ≤ 19/20
  · have wx := mul_lt_mul_of_pos_left W hx
    have e := mul_le_mul (show 1-x*w ≤ 1-(15/16*x) by linarith)
      (show 1-193/200*(x*w) ≤ 1-193/200*(15/16*x) by linarith)
      (by linarith) (by linarith)
    linarith only [cor,e,hm,hbig,mul_nonneg (sub_nonneg.mpr hbig.le) (sub_nonneg.mpr hm)]
  have hma := big_deviation ha hab hac hw h W w1
  have hs := big_lower ha h hx hi
  have a0 : 0 < a := by linarith
  have hp : x*(1+(1-w)/5) < 1-9/20*(1-x^2) := by
    apply lt_of_mul_lt_mul_left _ a0.le
    linarith only [hs,mul_le_mul_of_nonneg_left hma hx.le]
  have hpx : 1-x*w < 81/50*(1-x) := by
    linarith only [hp,h1,mul_nonneg (show 0 ≤ x-19/20 by linarith) (sub_nonneg.mpr h1)]
  have he := mul_le_mul (show 1-x*w ≤ 81/50*(1-x) from hpx.le)
    (show 1-193/200*(x*w) ≤ 3/25 by linarith)
    (by linarith) (by linarith)
  linarith only [he,cor,hpx,p1,mul_nonneg hx.le (sub_nonneg.mpr h1)]

end HexWave
end

-- 18. The resulting upper bound of 795/1000 contradicts a lower bound of 797/1000.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {s : Finset Plane} {c : Coefs} {u : Plane}

def score (c : Coefs) (u : Plane) : ℝ :=
  3*(‖c u‖^4+‖c (rot u)‖^4+‖c (rot (rot u))‖^4) +
  14*‖c u‖*‖c (rot u)‖*‖c (rot (rot u))‖

lemma trivial_score (hu : part c u ≤ 0) : 2*score c u ≤ 159/200*(3*part c u) := by
  unfold part at hu
  have a : ‖c u‖ = 0 := by nlinarith
  have b : ‖c (rot u)‖ = 0 := by nlinarith
  have d : ‖c (rot (rot u))‖ = 0 := by nlinarith
  norm_num [score,part,a,b,d]

lemma amp_bd (c : Coefs) (u : Plane) : amp c u ^ 2 ≤ 3*part c u := by
  unfold amp part
  nlinarith [sq_nonneg (‖c u‖-‖c (rot u)‖),sq_nonneg (‖c (rot u)‖-‖c (rot (rot u))‖),
    sq_nonneg (‖c (rot (rot u))‖-‖c u‖)]

set_option maxHeartbeats 1800000 in
lemma best_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) {r : ℝ} (ha0 : -1 < r) (low : ∀ z, r ≤ val s c z)
    {A B D : ℝ} (F : Form u c A B D) (ht : 0 ≤ A+B+D) (ht' : A+B+D ≤ π)
    (hab : ‖c (rot u)‖ ≤ ‖c u‖) (had : ‖c (rot (rot u))‖ ≤ ‖c u‖) :
    2*score c u ≤ 159/200*(3*part c u) := by
  by_cases hl : part c u ≤ 0
  · exact trivial_score hl
  let x := √(3*part c u)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have he : x^2 = 3*part c u := Real.sq_sqrt (by linarith)
  have hv : mass (s \ orbit u) c = 2/3*(1-x^2) := by
    rw [mass_out h hr hc hu,hm,he]
    ring
  have hv' : 0 ≤ mass (s \ orbit u) c := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : x ≤ 1 := by nlinarith
  have h2 : amp c u ≤ 1 := by nlinarith [amp_bd c u]
  let a := 3*‖c u‖/x
  let b := 3*‖c (rot u)‖/x
  let d := 3*‖c (rot (rot u))‖/x
  let w := amp c u/x
  have ha : 3*‖c u‖ = x*a := by unfold a; field_simp
  have hb : 3*‖c (rot u)‖ = x*b := by unfold b; field_simp
  have hd : 3*‖c (rot (rot u))‖ = x*d := by unfold d; field_simp
  have hw : amp c u = x*w := by unfold w; field_simp
  have e1 : a^2+b^2+d^2 = 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
    rw [mul_add,mul_add,← mul_pow,← mul_pow,← mul_pow,← ha,← hb,← hd,he]
    unfold part
    ring
  have e2 : 3*w = a+b+d := by
    apply mul_left_cancel₀ hx.ne'
    rw [mul_left_comm,mul_add,mul_add,← hw,← ha,← hb,← hd]
    unfold amp
    ring
  have ha0' : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hba : b ≤ a := (mul_le_mul_iff_right₀ hx).mp (by linarith only [ha,hb,hab])
  have hda : d ≤ a := (mul_le_mul_iff_right₀ hx).mp (by linarith only [ha,hd,had])
  have ham : 1 ≤ a := by
    nlinarith only [ha0',e1,mul_self_le_mul_self hb0 hba,mul_self_le_mul_self hd0 hda]
  have hcor := cor_bound h hr hc hu ha0 low F ht ht' hv h2
  rw [hw] at hcor
  have hi := spread h hr hc hu ha0 low F ha hb hd hx.le hb0 hd0 hv
  have hsm := class_large ham hb0 hd0 hba hda e1 e2 hx h1 hi hcor
  have hscore := class_small ha0' hb0 hd0 e1 e2 hx.le hsm hcor
  have hscaled := mul_le_mul_of_nonneg_left hscore (sq_nonneg x)
  have hs : 2*score c u =
      x^2*(2/3*x^2*((a^4+b^4+d^4)/9)+28/27*x*(a*b*d)) := by
    unfold score
    rw [show ‖c u‖ = x*a/3 by linarith only [ha],
        show ‖c (rot u)‖ = x*b/3 by linarith only [hb],
        show ‖c (rot (rot u))‖ = x*d/3 by linarith only [hd]]
    ring
  exact hs.trans_le (hscaled.trans_eq (by rw [he,mul_comm]))

lemma max_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) {r : ℝ} (ha0 : -1 < r) (low : ∀ z, r ≤ val s c z)
    (hab : ‖c (rot u)‖ ≤ ‖c u‖) (had : ‖c (rot (rot u))‖ ≤ ‖c u‖) :
    2*score c u ≤ 159/200*(3*part c u) := by
  obtain ⟨w,hw,h1,h2,h3,A,B,D,F,hl,hh⟩ := orient h hr hc hu
  have e := best_score h hr hc hw hm ha0 low F hl hh (by rwa [h1,h2]) (by rwa [h1,h3])
  simpa only [score,part,h1,h2,h3] using e

lemma rot_score (c : Coefs) (u : Plane) : score c (rot u) = score c u := by
  simp only [score,rot3]
  ring

lemma rot_part (c : Coefs) (u : Plane) : part c (rot u) = part c u := by
  simp only [part,rot3]
  ring

lemma all_score (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c) (hu : u ∈ s)
    (hm : mass s c = 2/3) {r : ℝ} (ha0 : -1 < r) (low : ∀ z, r ≤ val s c z) :
    2*score c u ≤ 159/200*(3*part c u) := by
  rcases le_total ‖c (rot u)‖ ‖c u‖ with hab|hba
  · rcases le_total ‖c (rot (rot u))‖ ‖c u‖ with had|hda
    · exact max_score h hr hc hu hm ha0 low hab had
    simpa only [rot_score,rot_part] using max_score h hr hc (hr _ (hr _ hu)) hm ha0 low
      (by rw [rot3]; exact hda) (by rw [rot3]; exact hab.trans hda)
  rcases le_total ‖c (rot (rot u))‖ ‖c (rot u)‖ with hbd|hdb
  · simpa only [rot_score,rot_part] using max_score h hr hc (hr _ hu) hm ha0 low
      hbd (by rw [rot3]; exact hba)
  simpa only [rot_score,rot_part] using max_score h hr hc (hr _ (hr _ hu)) hm ha0 low
    (by rw [rot3]; exact hba.trans hdb) (by rw [rot3]; exact hdb)

lemma sum_triple (hr : ∀ v ∈ s, rot v ∈ s) (f : Plane → ℝ) :
    (∑ v ∈ s, (f v + f (rot v) + f (rot (rot v)))) = 3*∑ v ∈ s, f v := by
  rw [sum_add_distrib,sum_add_distrib,sum_rot hr (fun v => f (rot v)),sum_rot hr f]
  ring

lemma wave_bound (h : Shell s) (hr : ∀ v ∈ s, rot v ∈ s) (hc : Herm s c)
    (hm : mass s c = 2/3) {r : ℝ} (low : ∀ z, r ≤ val s c z) : r ≤ -1 := by
  by_contra! ha
  have ht := concentrated h hr hc hm ha low
  have hb := sum_le_sum (s := s) (fun v hv => all_score h hr hc hv hm ha low)
  rw [← mul_sum,← mul_sum,← mul_sum] at hb
  have hscore : (∑ v ∈ s, score c v) = 3*(∑ v ∈ s, contribution c v) := by
    rw [← sum_triple hr (contribution c)]
    refine sum_congr rfl ?_
    intro v _
    simp only [score,contribution,rot3]
    ring
  have hpart : (∑ v ∈ s, part c v) = 3*mass s c :=
    sum_triple hr (fun v => ‖c v‖^2)
  linarith only [ht,hb,hscore,hpart,hm]

end HexWave
end

-- 19. Express the given cosine sum as a real finite wave with mass 2/3.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

variable {N : ℕ}

def vec (t : ℝ) : Plane := (cos t,sin t)
def allVec (θ : Fin N → ℝ) : Finset Plane := univ.biUnion fun i => orbit (vec (θ i))

lemma vec_unit (t : ℝ) : dot (vec t) (vec t) = 1 := by
  simp only [vec,dot]
  linarith only [Real.sin_sq_add_cos_sq t]

lemma vec_inj {θ : Fin N → ℝ} (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) : Function.Injective (fun i => vec (θ i)) := by
  intro i j he
  apply hi
  exact Real.strictAntiOn_cos.injOn ⟨(ht i).1,(ht i).2.le⟩
    ⟨(ht j).1,(ht j).2.le⟩ (congrArg Prod.fst he)

lemma vec_neg {θ : Fin N → ℝ} (ht : ∀ i, θ i ∈ Set.Ico 0 π) (i j : Fin N) :
    -vec (θ i) ≠ vec (θ j) := by
  intro eq
  have he : dot (vec (θ i)) (vec (θ j)) = -1 := by rw [← eq,dot_neg,vec_unit]
  have hh : |θ i - θ j| < π := abs_lt.mpr
    ⟨by linarith [(ht i).1,(ht j).2],by linarith [(ht i).2,(ht j).1]⟩
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl hh
  rw [cos_abs,Real.cos_sub,Real.cos_pi] at h
  exact h.ne he.symm

lemma all_mem (θ : Fin N → ℝ) (i : Fin N) : vec (θ i) ∈ allVec θ :=
  mem_biUnion.mpr ⟨i,mem_univ _,by simp [orbit]⟩

lemma shell_all (θ : Fin N → ℝ) : Shell (allVec θ) where
  unit v hv := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact orbit_unit (vec_unit (θ i)) h
  neg v hv := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,mem_univ _,orbit_neg h⟩

lemma rot_all (θ : Fin N → ℝ) : ∀ v ∈ allVec θ, rot v ∈ allVec θ := by
  intro v hv
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def pol (a b : ℝ) : ℂ := ↑(a / √3 : ℝ) * Complex.exp (↑b * Complex.I)

def coeff (a θ φ : Fin N → ℝ) : Coefs := fun v =>
  ∑ i, ((if vec (θ i) = v then pol (a i) (φ i) else 0) +
         (if -vec (θ i) = v then star (pol (a i) (φ i)) else 0))

lemma herm_all (a θ φ : Fin N → ℝ) : Herm (allVec θ) (coeff a θ φ) := by
  intro v _
  rw [coeff,coeff,star_sum]
  apply sum_congr rfl
  intro i _
  simp only [star_add,apply_ite (star : ℂ → ℂ),star_star,star_zero,← neg_eq_iff_eq_neg,neg_neg]
  exact add_comm _ _

lemma coeff_vec (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (i : Fin N) :
    coeff a θ φ (vec (θ i)) = pol (a i) (φ i) := by
  unfold coeff
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [if_pos rfl,if_neg (vec_neg ht i i),add_zero]
  intro j _ hji
  rw [if_neg (show vec (θ j) ≠ vec (θ i) from fun k => hji (vec_inj hi ht k)),
    if_neg (vec_neg ht j i),add_zero]

lemma coeff_use (a θ φ : Fin N → ℝ) (f : Plane → ℂ) :
    ∑ v ∈ allVec θ, coeff a θ φ v * f v =
      ∑ i, (pol (a i) (φ i) * f (vec (θ i)) + star (pol (a i) (φ i)) * f (-vec (θ i))) := by
  simp only [coeff,sum_mul,add_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul,sum_add_distrib,Finset.sum_ite_eq,if_pos (all_mem θ i),
    if_pos ((shell_all θ).neg _ (all_mem θ i))]

lemma pol_sq (a b : ℝ) : ‖pol a b‖^2 = a^2/3 := by
  simp [pol,div_pow]

lemma mass_all (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i^2 = 1) :
    mass (allVec θ) (coeff a θ φ) = 2/3 := by
  have hc := herm_all a θ φ
  have e := coeff_use a θ φ (fun v => coeff a θ φ (-v))
  have he : (↑(mass (allVec θ) (coeff a θ φ)) : ℂ) =
      ∑ v ∈ allVec θ, coeff a θ φ v * coeff a θ φ (-v) := by
    unfold mass
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun v hv => (mul_neg_herm hc hv).symm
  apply Complex.ofReal_injective
  rw [he,e]
  calc
    _ = ∑ i, (↑(2/3*a i^2:ℝ) : ℂ) := by
      apply sum_congr rfl
      intro i _
      rw [neg_neg,hc _ (all_mem θ i),coeff_vec a θ φ hi ht,mul_comm (star _),
        ← two_mul,Complex.star_def,Complex.mul_conj']
      have hs := congrArg Complex.ofReal (pol_sq (a i) (φ i))
      push_cast at hs ⊢
      rw [hs]
      ring
    _ = _ := by rw [← Complex.ofReal_sum,← mul_sum,ha,mul_one]

lemma coeff_val (a θ φ : Fin N → ℝ) (z : Plane) :
    val (allVec θ) (coeff a θ φ) z =
      2/√3 * ∑ i, a i * cos (cos (θ i)*z.1 + sin (θ i)*z.2 + φ i) := by
  unfold val spec
  rw [coeff_use a θ φ (fun v => ch v z),Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [neg_ch,← star_mul',Complex.add_re,Complex.star_def,Complex.conj_re]
  simp only [pol,mul_assoc,ch,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re,dot,vec]
  rw [add_comm (φ i)]
  ring

end HexWave
end

-- 20. The upper bound for the infimum, and the optimizing hexagonal configuration.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

open OMA.S_mo_209236

lemma bottom_bound {N : ℕ} (a θ φ : Fin N → ℝ)
    (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) : bottom a θ φ ≤ -√3/2 := by
  have bb : BddBelow (Set.range (wave a θ φ)) := by
    refine ⟨∑ i, -|a i|,?_⟩
    rintro _ ⟨z,rfl⟩
    unfold wave
    apply sum_le_sum
    intro i _
    have h (t : ℝ) : -|a i| ≤ a i * cos t := by
      apply neg_le_of_abs_le
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one t) (abs_nonneg _)).trans_eq (mul_one _)
    exact h _
  have hr : 0 < √3 := by positivity
  have low (z : Plane) : 2/√3 * bottom a θ φ ≤ val (allVec θ) (coeff a θ φ) z := by
    rw [coeff_val]
    exact mul_le_mul_of_nonneg_left (csInf_le bb (Set.mem_range_self z)) (by positivity)
  have h := wave_bound (shell_all θ) (rot_all θ) (herm_all a θ φ) (mass_all a θ φ hi ht ha) low
  rw [div_mul_eq_mul_div] at h
  linarith only [(div_le_iff₀ hr).mp h]

lemma hex_low (z : Plane) : -√3/2 ≤ hex z := by
  let b := z.1/2 + √3*z.2/2
  let d := -z.1/2 + √3*z.2/2
  have h : z.1 = b-d := by unfold b d; ring
  have e : -3/2 ≤ cos z.1 + cos b + cos d := by
    rw [h,Real.cos_sub]
    linarith only [sq_nonneg (1+cos b+cos d),sq_nonneg (sin b+sin d),
      sin_sq_add_cos_sq b,sin_sq_add_cos_sq d]
  apply (le_div_iff₀ (show (0:ℝ)<√3 by positivity)).mpr
  change -√3/2*√3 ≤ cos z.1+cos b+cos d
  linarith only [rt_sq,e]

lemma hex_best : IsLeast (Set.range hex) (-√3/2) := by
  refine ⟨⟨(2*π/3,2*π/√3),?_⟩,?_⟩
  · have hr : 0 < √3 := by positivity
    change (cos (2*π/3)+cos (2*π/3/2+√3*(2*π/√3)/2)+
      cos (-(2*π/3)/2+√3*(2*π/√3)/2))/√3 = _
    rw [show 2*π/3/2+√3*(2*π/√3)/2 = π/3+π by field_simp,
      show -(2*π/3)/2+√3*(2*π/√3)/2 = π-π/3 by field_simp; ring,
      show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_add_pi,Real.cos_pi_div_three]
    apply (div_eq_iff hr.ne').mpr
    linarith only [rt_sq]
  rintro _ ⟨z,rfl⟩
  exact hex_low z

end HexWave
end

theorem OMA.solution : type_of% @OMA.S_mo_209236.main := by
  refine ⟨HexWave.hex_best,?_⟩
  intro N _ a θ φ hi ht ha
  exact HexWave.bottom_bound a θ φ hi (fun i => (ht i).1) ha
