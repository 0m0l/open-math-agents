import OMAReductions.R_oeis_a384132_R1_H2_R2

-- Credit: @para1lel

namespace CubeFour
open OMA.S_oeis_a384132
-- Scaling argument from the merged A384132 R2 reduction.
lemma scale {d k : ℕ} (hd : 0<d) (hk : IsSumOfFourDistinctCubes k) :
    IsSumOfFourDistinctCubes (k*d) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,eqn⟩ := hk
  refine ⟨x*d,y*d,z*d,w*d,Nat.mul_pos hx hd,Nat.mul_lt_mul_of_pos_right hy hd,
    Nat.mul_lt_mul_of_pos_right hz hd,Nat.mul_lt_mul_of_pos_right hw hd,?_⟩
  simpa only [mul_pow,←Nat.add_mul] using congrArg (fun a => a*d^3) eqn

end CubeFour


open Set
open scoped ComplexConjugate

noncomputable section

namespace CubeUniversalOrbit

def onEllipse (M : ℝ) (P : ℝ × ℝ) : Prop :=
  (P.2 - P.1 / 2) ^ 2 + (M / 3 - 1 / 4) * P.1 ^ 2 + P.1 = 1

def step (M : ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  ((-1 + 3 / M) * P.1 - 3 * P.2 / M - 3 / M, P.1 - P.2)

private def D (M : ℝ) : ℝ := M / 3 - 1 / 4

private def encode (M : ℝ) (P : ℝ × ℝ) : ℂ :=
  ⟨Real.sqrt (D M) * (P.1 + 1 / (2 * D M)), P.2 - P.1 / 2⟩

private def decode (M : ℝ) (z : ℂ) : ℝ × ℝ :=
  let H := z.re / Real.sqrt (D M) - 1 / (2 * D M)
  (H, z.im + H / 2)

private theorem decode_encode {M : ℝ} (hD : 0 < D M) (P : ℝ × ℝ) :
    decode M (encode M P) = P := by
  have hs := (Real.sqrt_pos.2 hD).ne'
  have hH : (encode M P).re / Real.sqrt (D M) - 1 / (2 * D M) = P.1 := by
    change Real.sqrt (D M) * (P.1 + 1 / (2 * D M)) / Real.sqrt (D M) -
      1 / (2 * D M) = P.1
    rw [mul_comm, mul_div_cancel_right₀ _ hs]
    ring
  exact Prod.ext hH (by change P.2 - P.1 / 2 + _ / 2 = P.2; rw [hH]; ring)

private def rotation (M : ℝ) : ℂ :=
  ⟨-1 + 3 / (2 * M), 3 * Real.sqrt (D M) / M⟩

private theorem encode_step {M : ℝ} (hM : 0 < M) (hD : 0 < D M) (P : ℝ × ℝ) :
    encode M (step M P) = rotation M * encode M P := by
  have hs := Real.sq_sqrt hD.le
  apply Complex.ext
  · simp only [encode, step, rotation, Complex.mul_re]
    field_simp [hM.ne', hD.ne']
    unfold D
    ring
  · simp only [encode, step, rotation, Complex.mul_im]
    rw [show 3 * Real.sqrt (D M) / M * (Real.sqrt (D M) * (P.1 + 1 / (2 * D M))) =
        3 * D M / M * (P.1 + 1 / (2 * D M)) by
      calc
        _ = 3 * Real.sqrt (D M) ^ 2 / M * (P.1 + 1 / (2 * D M)) := by ring
        _ = _ := by rw [hs]]
    field_simp [hM.ne', hD.ne']
    unfold D
    ring

private theorem normSq_rotation {M : ℝ} (hM : 0 < M) (hD : 0 < D M) :
    Complex.normSq (rotation M) = 1 := by
  simp only [Complex.normSq_apply, rotation, ← pow_two, div_pow, mul_pow,
    Real.sq_sqrt hD.le]
  field_simp [hM.ne']
  unfold D
  ring

private theorem normSq_encode {M : ℝ} (hD : 0 < D M) {P : ℝ × ℝ}
    (hP : onEllipse M P) : Complex.normSq (encode M P) = 1 + 1 / (4 * D M) := by
  simp only [Complex.normSq_apply, encode, ← pow_two, mul_pow, Real.sq_sqrt hD.le]
  rw [show D M * (P.1 + 1 / (2 * D M)) ^ 2 = D M * P.1 ^ 2 + P.1 + 1 / (4 * D M) by
    field_simp [hD.ne']
    ring]
  change (P.2 - P.1 / 2) ^ 2 + D M * P.1 ^ 2 + P.1 = 1 at hP
  linarith only [hP]

private theorem rotation_pow_ne_one {M : ℕ} (hM : 8 ≤ M) {n : ℕ} (hn : 0 < n) :
    rotation (M : ℝ) ^ n ≠ 1 := by
  intro he
  let z := rotation (M : ℝ)
  have hz : IsIntegral ℤ z := IsIntegral.of_pow hn (he ▸ isIntegral_one)
  have hconj : conj z ^ n = 1 := by rw [← map_pow, show z ^ n = 1 from he, map_one]
  have hzc : IsIntegral ℤ (conj z) := IsIntegral.of_pow hn (hconj ▸ isIntegral_one)
  let q : ℚ := -2 + 3 / M
  have hq : (algebraMap ℚ ℂ q) = z + conj z := by
    change (q : ℂ) = z + conj z
    apply Complex.ext
    · simp [q, z, rotation, Rat.cast_add, Rat.cast_div]
      ring
    · simp [q, z, rotation, Rat.cast_add, Rat.cast_div]
  have hqi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (hq ▸ hz.add hzc)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqi
  change (a : ℚ) = q at ha
  have hm : (8 : ℚ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℚ) < M := by linarith
  have hlo : (-2 : ℚ) < q := by dsimp [q]; linarith [div_pos (by norm_num : (0 : ℚ) < 3) hm0]
  have hhi : q < (-1 : ℚ) := by
    dsimp [q]
    have hdiv : (3 : ℚ) / M < 1 := (div_lt_iff₀ hm0).2 (by linarith)
    linarith
  rw [← ha] at hlo hhi
  have hlo' : (-2 : ℤ) < a := by exact_mod_cast hlo
  have hhi' : a < (-1 : ℤ) := by exact_mod_cast hhi
  omega

private theorem denseRange_circle_pow {u : Circle}
    (hu : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) : DenseRange (fun n : ℕ => u ^ n) := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let : Fact (0 < T) := ⟨hT⟩
  let e := AddCircle.homeomorphCircle hT.ne'
  let a := e.symm u
  have ha : e a = u := e.apply_symm_apply u
  have horder : addOrderOf a = 0 := by
    refine addOrderOf_eq_zero_iff'.2 fun n hn h => hu n hn ?_
    rw [← ha, AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_nsmul, h,
      AddCircle.toCircle_zero]
  have hd : DenseRange (fun n : ℤ => e (n • a)) :=
    e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.2 horder) e.continuous
  refine denseRange_zpow_iff_pow.1 ?_
  have he (n : ℤ) : e (n • a) = u ^ n := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, ← ha,
      AddCircle.homeomorphCircle_apply]
  simpa only [he] using hd

private theorem norm_eq_one_of_normSq_eq_one {z : ℂ} (h : Complex.normSq z = 1) :
    ‖z‖ = 1 := by
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg z]

private theorem encode_iterate {M : ℝ} (hM : 0 < M) (hD : 0 < D M)
    (n : ℕ) (P : ℝ × ℝ) :
    encode M ((step M)^[n] P) = rotation M ^ n * encode M P := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', encode_step hM hD, ih, pow_succ', mul_assoc]

/-- The forward orbit of `(0, 1)` visits every open set meeting the ellipse. -/
theorem exists_iterate_mem_open {M : ℕ} (hM : 8 ≤ M) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hP : ∃ P ∈ U, onEllipse (M : ℝ) P) :
    ∃ n : ℕ, ((step (M : ℝ))^[n]) (0, 1) ∈ U := by
  obtain ⟨P, hPU, hP⟩ := hP
  have hm : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hD : 0 < D (M : ℝ) := by unfold D; linarith
  let u : Circle := ⟨rotation M, mem_sphere_zero_iff_norm.2
    (norm_eq_one_of_normSq_eq_one (normSq_rotation hm0 hD))⟩
  have hd : DenseRange (fun n : ℕ => u ^ n) := by
    refine denseRange_circle_pow fun n hn he => rotation_pow_ne_one hM hn ?_
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun v : Circle => (v : ℂ)) he
  let a := encode M (0, 1)
  have haE : onEllipse (M : ℝ) (0, 1) := by norm_num [onEllipse]
  have ha : Complex.normSq a = 1 + 1 / (4 * D (M : ℝ)) := normSq_encode hD haE
  have ha0 : Complex.normSq a ≠ 0 := by rw [ha]; positivity
  have ha' : a ≠ 0 := fun he => ha0 (by simp [he])
  let v : Circle := ⟨encode M P / a, mem_sphere_zero_iff_norm.2
    (norm_eq_one_of_normSq_eq_one (by rw [Complex.normSq_div, normSq_encode hD hP, ← ha,
      div_self ha0]))⟩
  let f (w : Circle) := decode M ((w : ℂ) * a)
  have hf : Continuous f := by
    dsimp [f, decode]
    fun_prop
  have hv : f v = P := by
    change decode M (encode M P / a * a) = P
    rw [div_mul_cancel₀ _ ha', decode_encode hD]
  obtain ⟨n, hn⟩ := hd.exists_mem_open (hU.preimage hf) ⟨v, by simpa only [mem_preimage, hv]⟩
  refine ⟨n, ?_⟩
  change f (u ^ n) ∈ U at hn
  simpa only [f, a, Circle.coe_pow, show (u : ℂ) = rotation M from rfl,
    ← encode_iterate hm0 hD n (0, 1), decode_encode hD] using hn

end CubeUniversalOrbit

namespace CubeUniversalSector

private def sector (t : ℕ) : Set (ℝ × ℝ) :=
  {P | 0 < P.2 ∧ P.2 < P.1 - P.2 ∧ P.1 - P.2 < 1 - P.1 ∧
    P.1 - P.2 < (t : ℝ) * P.1 ∧ 1 - P.1 ≠ (t : ℝ) * P.1}

private theorem isOpen_sector (t : ℕ) : IsOpen (sector t) := by
  have hy : Continuous (fun P : ℝ × ℝ => P.2) := continuous_snd
  have hz : Continuous (fun P : ℝ × ℝ => P.1 - P.2) := continuous_fst.sub continuous_snd
  have hx : Continuous (fun P : ℝ × ℝ => 1 - P.1) := continuous_const.sub continuous_fst
  have hw : Continuous (fun P : ℝ × ℝ => (t : ℝ) * P.1) :=
    continuous_const.mul continuous_fst
  exact (isOpen_lt continuous_const hy).inter ((isOpen_lt hy hz).inter
    ((isOpen_lt hz hx).inter ((isOpen_lt hz hw).inter (isClosed_eq hx hw).isOpen_compl)))

private theorem exists_mem_sector (t : ℕ) (ht : 2 ≤ t) :
    ∃ P ∈ sector t,
      (P.2 - P.1 / 2)^2 + ((t : ℝ)^3 / 3 - 1 / 4) * P.1^2 + P.1 = 1 := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hcube : (8 : ℝ) ≤ (t : ℝ)^3 := by
    calc
      (8 : ℝ) = 2^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) htR 3
  -- On the ray Y = H / 3, this square root gives the positive intersection.
  let s := Real.sqrt ((t : ℝ)^3 / 3 + 1 / 36)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2 = (t : ℝ)^3 / 3 + 1 / 36 := Real.sq_sqrt (by positivity)
  have hslarge : 3 / 2 < s := by
    by_contra! hle
    have hprod := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3 / 2 + s by positivity)
    nlinarith only [hs, hcube, hprod]
  have hsne : s - 1 / 2 ≠ (t : ℝ) := by
    intro heq
    have hreal : (12 : ℝ) * (t : ℝ)^3 = 36 * (t : ℝ)^2 + 36 * (t : ℝ) + 8 := by
      rw [show s = (t : ℝ) + 1 / 2 by linarith only [heq]] at hs
      nlinarith only [hs]
    have hnat : 12 * t^3 = 36 * t^2 + 36 * t + 8 := by exact_mod_cast hreal
    omega
  let h : ℝ := 1 / (s + 1 / 2)
  have hden : 0 < s + 1 / 2 := by positivity
  have hh : 0 < h := one_div_pos.mpr hden
  have hscale : (s + 1 / 2) * h = 1 := by
    dsimp [h]
    field_simp
  have hx : 1 - h = (s - 1 / 2) * h := by linarith only [hscale]
  refine ⟨(h, h / 3), ?_, ?_⟩
  · change 0 < h / 3 ∧ h / 3 < h - h / 3 ∧ h - h / 3 < 1 - h ∧
      h - h / 3 < (t : ℝ) * h ∧ 1 - h ≠ (t : ℝ) * h
    rw [hx]
    have hsh := mul_lt_mul_of_pos_right hslarge hh
    have hth := mul_le_mul_of_nonneg_right htR hh.le
    exact ⟨by linarith only [hh], by linarith only [hh], by linarith only [hh, hsh],
      by linarith only [hh, hth], fun heq => hsne ((mul_left_inj' hh.ne').mp heq)⟩
  · change (h / 3 - h / 2)^2 + ((t : ℝ)^3 / 3 - 1 / 4) * h^2 + h = 1
    calc
      _ = ((s + 1 / 2) * h - 1) * ((s - 1 / 2) * h + 1) + 1 := by
        linear_combination -h^2 * hs
      _ = 1 := by rw [hscale, sub_self, zero_mul, zero_add]

/-- The ellipse meets an open sector where `Y < H - Y` are the two smallest entries. -/
theorem exists_open_ordered_sector (t : ℕ) (ht : 2 ≤ t) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (∃ P ∈ U, (P.2 - P.1 / 2)^2 + ((t : ℝ)^3 / 3 - 1 / 4) * P.1^2 + P.1 = 1) ∧
      ∀ P ∈ U, 0 < P.2 ∧ P.2 < P.1 - P.2 ∧ P.1 - P.2 < 1 - P.1 ∧
        P.1 - P.2 < (t : ℝ) * P.1 ∧ 1 - P.1 ≠ (t : ℝ) * P.1 :=
  ⟨sector t, isOpen_sector t, exists_mem_sector t ht, fun _ hP => hP⟩

/-- The ellipse meets an open set on which all four entries are positive and distinct. -/
theorem exists_open_sector (t : ℕ) (ht : 2 ≤ t) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (∃ P ∈ U, (P.2 - P.1 / 2)^2 + ((t : ℝ)^3 / 3 - 1 / 4) * P.1^2 + P.1 = 1) ∧
      ∀ P ∈ U,
        0 < 1 - P.1 ∧ 0 < P.2 ∧ 0 < P.1 - P.2 ∧ 0 < (t : ℝ) * P.1 ∧
        1 - P.1 ≠ P.2 ∧ 1 - P.1 ≠ P.1 - P.2 ∧ 1 - P.1 ≠ (t : ℝ) * P.1 ∧
        P.2 ≠ P.1 - P.2 ∧ P.2 ≠ (t : ℝ) * P.1 ∧ P.1 - P.2 ≠ (t : ℝ) * P.1 := by
  obtain ⟨U, hU, hEllipse, hOrder⟩ := exists_open_ordered_sector t ht
  refine ⟨U, hU, hEllipse, ?_⟩
  intro P hP
  rcases hOrder P hP with ⟨hy, hyz, hzx, hzw, hxw⟩
  have hz := hy.trans hyz
  exact ⟨hz.trans hzx, hy, hz, hz.trans hzw, (hyz.trans hzx).ne', hzx.ne', hxw,
    hyz.ne, (hyz.trans hzw).ne, hzw.ne⟩

end CubeUniversalSector


namespace CubeUniversalLattice
open OMA.S_oeis_a384132

/-- Clearing the denominators of an affine iterate preserves the homogeneous conic. -/
theorem lift_iterate (M : ℕ) (hM : 0 < M) (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ∀ H Y : ℝ, f (H,Y) = ((-1+3/M)*H-3*Y/M-3/M,H-Y)) (n : ℕ) :
    ∃ a b : ℤ, f^[n] (0,1) = (a/(M:ℝ)^n, b/(M:ℝ)^n) ∧
      3*b^2-3*a*b+M*a^2+3*a*(M:ℤ)^n-3*((M:ℤ)^n)^2 = 0 := by
  induction n with
  | zero => exact ⟨0,1,by simp,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,hab,he⟩ := ih
    let k := (M:ℤ)^n
    let a' := (3-(M:ℤ))*a-3*b-3*k
    let b' := (M:ℤ)*(a-b)
    refine ⟨a',b',?_,?_⟩
    · rw [Function.iterate_succ_apply',hab,hf]
      have hm : (M:ℝ) ≠ 0 := by positivity
      have hk : (M:ℝ)^n ≠ 0 := pow_ne_zero _ hm
      apply Prod.ext <;> (dsimp [a',b',k]; push_cast; rw [pow_succ]; field_simp)
      ring
    · dsimp [a',b',k]
      rw [pow_succ]
      linear_combination (M:ℤ)^2 * he

private theorem ordered {x y z w : ℤ} {k : ℕ} (hx : 0<x) (hxy : x<y) (hyz : y<z) (hzw : z<w)
    (he : x^3+y^3+z^3+w^3=(k:ℤ)^3) : IsSumOfFourDistinctCubes k := by
  refine ⟨x.toNat,y.toNat,z.toNat,w.toNat,(Int.toNat_lt_toNat hx).mpr hx,
    (Int.toNat_lt_toNat (by omega)).mpr hxy,(Int.toNat_lt_toNat (by omega)).mpr hyz,
    (Int.toNat_lt_toNat (by omega)).mpr hzw,?_⟩
  exact_mod_cast (show (x.toNat:ℤ)^3+(y.toNat:ℤ)^3+(z.toNat:ℤ)^3+(w.toNat:ℤ)^3=(k:ℤ)^3 by
    simpa only [Int.toNat_of_nonneg (show 0 ≤ x by omega), Int.toNat_of_nonneg (show 0 ≤ y by omega),
      Int.toNat_of_nonneg (show 0 ≤ z by omega), Int.toNat_of_nonneg (show 0 ≤ w by omega)] using he)

/-- The two possible orders on the chosen side of the positive arc. -/
theorem represented {t k : ℕ} {a b : ℤ} (he : 3*b^2-3*a*b+(t:ℤ)^3*a^2+3*a*k-3*(k:ℤ)^2=0)
    (hb : 0<b) (hbz : b<a-b) (hzx : a-b<(k:ℤ)-a) (hzw : a-b<(t:ℤ)*a)
    (hxw : (k:ℤ)-a≠(t:ℤ)*a) : IsSumOfFourDistinctCubes k := by
  have hc : b^3+(a-b)^3+((k:ℤ)-a)^3+((t:ℤ)*a)^3=(k:ℤ)^3 := by linear_combination a * he
  rcases lt_or_gt_of_ne hxw with h | h
  · exact ordered hb hbz hzx h hc
  · exact ordered hb hbz hzw h (by linarith only [hc])

end CubeUniversalLattice

namespace CubeUniversal
open OMA.S_oeis_a384132 CubeUniversalOrbit

/-- Each integer base at least two has a power whose cube has a four-cube representation. -/
theorem exists_power (t : ℕ) (ht : 2 ≤ t) : ∃ n : ℕ, IsSumOfFourDistinctCubes (t^n) := by
  let M := t^3
  have hm : 8 ≤ M := Nat.pow_le_pow_left ht 3
  obtain ⟨U,hu,hp,hs⟩ := CubeUniversalSector.exists_open_ordered_sector t ht
  obtain ⟨n,hn⟩ := exists_iterate_mem_open hm hu (by simpa [onEllipse,M] using hp)
  obtain ⟨a,b,hab,he⟩ := CubeUniversalLattice.lift_iterate M (by omega) (step M) (fun _ _ => rfl) n
  rw [hab] at hn
  let k := M^n
  have hk : 0 < (k:ℝ) := by dsimp [k]; positivity
  let K : ℝ := k
  have hcoord : 0 < b/K ∧ b/K < a/K-b/K ∧ a/K-b/K < 1-a/K ∧
      a/K-b/K < (t:ℝ)*(a/K) ∧ 1-a/K ≠ (t:ℝ)*(a/K) := by
    simpa [K,k] using hs _ hn
  rcases hcoord with ⟨h1,h2,h3,h4,h5⟩
  have he' : 3*b^2-3*a*b+(t:ℤ)^3*a^2+3*a*k-3*(k:ℤ)^2=0 := by simpa [k,M] using he
  refine ⟨3*n, ?_⟩
  rw [pow_mul]
  apply CubeUniversalLattice.represented (t := t) (k := k) he'
  · exact_mod_cast (show 0 < (b:ℝ) by simpa [K,hk.ne'] using (mul_lt_mul_of_pos_right h1 hk))
  · exact_mod_cast (show (b:ℝ)<a-b by dsimp [K] at h2; field_simp at h2; linarith)
  · exact_mod_cast (show (a:ℝ)-b<(k:ℝ)-a by dsimp [K] at h3; field_simp at h3; linarith)
  · exact_mod_cast (show (a:ℝ)-b<(t:ℝ)*a by dsimp [K] at h4; field_simp at h4; linarith)
  · intro heq
    apply h5
    dsimp [K]
    field_simp
    rw [mul_comm]
    exact_mod_cast heq

/-- All sufficiently high powers of every integer base are represented. -/
theorem eventually_powers (t : ℕ) (ht : 2 ≤ t) : ∃ N : ℕ, ∀ n ≥ N, IsSumOfFourDistinctCubes (t^n) := by
  obtain ⟨N,hN⟩ := exists_power t ht
  refine ⟨N,fun n hn => ?_⟩
  simpa only [← pow_add, Nat.add_sub_of_le hn] using (CubeFour.scale (pow_pos (by omega : 0 < t) (n-N)) hN)
end CubeUniversal

theorem OMA.solution : OMA.R_oeis_a384132_R1_H2_R2.H1 := CubeUniversal.eventually_powers
