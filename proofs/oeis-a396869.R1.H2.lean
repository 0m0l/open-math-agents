import OMAReductions.R_oeis_a396869_R1

namespace OMA.R_oeis_a396869_R1
open OMA.S_oeis_a396869
open scoped ComplexConjugate

namespace FixedPower

noncomputable section


set_option maxHeartbeats 1000000 in
def rad (d : ℕ) : ℂ := Real.sqrt d * Complex.I

set_option maxHeartbeats 1000000 in
theorem rad_conj (d : ℕ) : conj (rad d) = -rad d := by
  simp [rad]

set_option maxHeartbeats 1000000 in
theorem rad_sq (d : ℕ) : rad d ^ 2 = -(d : ℂ) := by
  rw [rad, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

set_option maxHeartbeats 1000000 in
def lat (d : ℕ) : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * rad d}
  one_mem' := ⟨1, 0, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    exact ⟨a + c, b + e, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨a*c - d*b*e, a*e + b*c, ?_⟩
    push_cast
    linear_combination (b : ℂ) * e * rad_sq d

set_option maxHeartbeats 1000000 in
theorem int_mem (d : ℕ) (a : ℤ) : (a : ℂ) ∈ lat d := ⟨a,0,by simp⟩

set_option maxHeartbeats 1000000 in
theorem rad_mem (d : ℕ) : rad d ∈ lat d := ⟨0, 1, by simp⟩

set_option maxHeartbeats 1000000 in
theorem conj_mem {d : ℕ} {w : ℂ} (hw : w ∈ lat d) : conj w ∈ lat d := by
  obtain ⟨a, b, rfl⟩ := hw
  exact ⟨a, -b, by simp [rad_conj]⟩

set_option maxHeartbeats 1000000 in
theorem lat_norm (d : ℕ) (a b : ℤ) :
    ‖(a : ℂ) + b * rad d‖ ^ 2 = (↑(a ^ 2 + (d : ℤ) * b ^ 2 : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_add, map_intCast, map_mul, rad_conj]
  push_cast
  linear_combination -(b : ℂ) ^ 2 * rad_sq d

set_option maxHeartbeats 1000000 in
theorem coord_bounds {d : ℕ} (hd : 0 < d) (a b : ℤ) :
    a^2 ≤ a^2 + (d : ℤ)*b^2 ∧ b^2 ≤ a^2 + (d : ℤ)*b^2 := by
  have h : (1 : ℤ) ≤ d := by omega
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg b)]

set_option maxHeartbeats 1000000 in
theorem lat_lower {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ∈ lat d) (hne : z ≠ 0) :
    1 ≤ ‖z‖ := by
  obtain ⟨a, b, rfl⟩ := hz
  have ht : 0 < a^2 + (d : ℤ)*b^2 := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := coord_bounds hd a b
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    simp [ha, hb] at hne
  have h : 1 ≤ ‖(a : ℂ) + b * rad d‖ ^ 2 := by
    rw [lat_norm]
    exact_mod_cast (show 1 ≤ a^2 + (d : ℤ)*b^2 by omega)
  nlinarith [norm_nonneg ((a : ℂ) + b * rad d)]

set_option maxHeartbeats 1000000 in
theorem lat_finite {d : ℕ} (hd : 0 < d) (B : ℝ) :
    Set.Finite {w : ℂ | w ∈ lat d ∧ ‖w‖ ^ 2 ≤ B} := by
  obtain ⟨N, hN⟩ := exists_int_gt B
  have hI := Set.finite_Icc (-N) N
  apply ((hI.prod hI).image (fun ab : ℤ × ℤ => (ab.1 : ℂ) + ab.2 * rad d)).subset
  rintro z ⟨⟨a, b, rfl⟩, hz⟩
  rw [lat_norm] at hz
  have h : a^2 + (d : ℤ)*b^2 < N := by exact_mod_cast hz.trans_lt hN
  obtain ⟨h₁,h₂⟩ := coord_bounds hd a b
  refine ⟨(a, b), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> dsimp <;> nlinarith

set_option maxHeartbeats 1000000 in
theorem short_vector (x y : ℤ) (hx : 0 < x) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 ≤ x ∧ b ^ 2 ≤ x ∧ a = y * b + x * c := by
  let m := Nat.sqrt x.toNat
  let t : Fin (m+1) × Fin (m+1) → ℤ := fun i => i.1.val - y * (i.2.val : ℤ)
  let f : Fin (m+1) × Fin (m+1) → Fin x.toNat := fun i =>
    ⟨(t i % x).toNat, by have := Int.emod_lt_of_pos (t i) hx; omega⟩
  have hcard : Fintype.card (Fin x.toNat) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt _
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : t i % x = t j % x := by
    have he := congrArg Fin.val heq
    change (t i % x).toNat = (t j % x).toNat at he
    have hi := Int.emod_nonneg (t i) hx.ne'
    have hj := Int.emod_nonneg (t j) hx.ne'
    omega
  have hb (u v : Fin (m+1)) : ((u.val : ℤ) - v.val)^2 ≤ x := by
    have hm : (m : ℤ)^2 ≤ x := by
      have h : m^2 ≤ x.toNat := by rw [sq]; exact Nat.sqrt_le _
      have h2 : (m : ℤ)^2 ≤ (x.toNat : ℤ) := by exact_mod_cast h
      omega
    have hl : -(m : ℤ) ≤ (u.val : ℤ) - v.val := by omega
    have hu : (u.val : ℤ) - v.val ≤ m := by omega
    nlinarith
  refine ⟨(i.1.val : ℤ) - j.1.val, (i.2.val : ℤ) - j.2.val, t i / x - t j / x,
    ?_, hb _ _, hb _ _, ?_⟩
  · by_contra! h
    apply hij
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have hi := Int.emod_add_mul_ediv (t i) x
    have hj := Int.emod_add_mul_ediv (t j) x
    rw [hmod] at hi
    dsimp [t] at *
    linarith

set_option maxHeartbeats 1000000 in
theorem split_pow (d : ℕ) (A B C : ℂ) (hA : A ∈ lat d)
    (hB : B ∈ lat d) (hC : C ∈ lat d) (n : ℕ) :
    ∃ k ∈ lat d, (A*B+C)^n = A*k + C^n := by
  induction n with
  | zero => exact ⟨0, (lat d).zero_mem, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    refine ⟨k*(A*B+C) + B*C^n, ?_, ?_⟩
    · exact (lat d).add_mem ((lat d).mul_mem hk ((lat d).add_mem
        ((lat d).mul_mem hA hB) hC)) ((lat d).mul_mem hB ((lat d).pow_mem hC n))
    · rw [pow_succ, he, pow_succ]; ring

set_option maxHeartbeats 1000000 in
theorem twist {d n : ℕ} (hd : 0 < d) (x y : ℤ) (hx : 0 < x)
    (he : y^2 = 4 * x^n - (d : ℤ)) :
    ∃ q ∈ lat d, ‖q‖ ^ 2 ≤ 4 * (1 + (d : ℝ)) ^ n ∧ q ≠ 0 ∧
      ∃ w ∈ lat d, 4 * w^n = ((y : ℂ) + rad d) * q := by
  obtain ⟨a, b, c, hab, ha, hb, hlin⟩ := short_vector x y hx
  let w : ℂ := a + b * rad d
  let A : ℂ := y + rad d
  have hw : w ∈ lat d := ⟨a,b,rfl⟩
  have hA : A ∈ lat d := (lat d).add_mem (int_mem d y) (rad_mem d)
  have hwe : w = A*b + x*c := by
    have hl : (a : ℂ) = y * (b : ℂ) + x * (c : ℂ) := by exact_mod_cast hlin
    dsimp [w,A]; rw [hl]; ring
  obtain ⟨k, hk, hpow⟩ := split_pow d A b ((x : ℂ)*c) hA (int_mem d b)
    ((lat d).mul_mem (int_mem d x) (int_mem d c)) n
  rw [← hwe, mul_pow] at hpow
  have hAA : A * conj A = 4 * (x : ℂ)^n := by
    have h : (y : ℂ)^2 = 4 * (x : ℂ)^n - d := by exact_mod_cast he
    simp only [A, map_add, map_intCast, rad_conj]
    linear_combination h - rad_sq d
  let q := 4*k + conj A * (c : ℂ)^n
  have h4 : (4 : ℂ) ∈ lat d := ⟨4,0,by norm_num⟩
  have hq : q ∈ lat d := (lat d).add_mem ((lat d).mul_mem h4 hk) ((lat d).mul_mem (conj_mem hA)
      ((lat d).pow_mem (int_mem d c) n))
  have hqw : 4 * w^n = A*q := by
    dsimp [q]
    rw [hpow]
    linear_combination -(c : ℂ)^n * hAA
  have hw0 : w ≠ 0 := by
    intro h
    have h' := lat_norm d a b
    change ‖w‖ ^ 2 = _ at h'
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h'
    have hz : 0 = a^2 + (d : ℤ)*b^2 := by exact_mod_cast h'
    obtain ⟨h₁,h₂⟩ := coord_bounds hd a b
    rcases hab with h | h <;> apply h <;> nlinarith
  refine ⟨q, hq, ?_, ?_, w, hw, hqw⟩
  · have hwB : ‖w‖ ^ 2 ≤ (1 + (d : ℝ)) * x := by
      rw [show w = (a : ℂ) + b * rad d from rfl, lat_norm]
      exact_mod_cast (show a^2 + (d : ℤ)*b^2 ≤ (1 + (d : ℤ))*x by
        nlinarith [mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg d)])
    have hAN : ‖A‖ ^ 2 = 4 * (x : ℝ)^n := by
      apply Complex.ofReal_injective
      rw [Complex.sq_norm, ← Complex.mul_conj, hAA]
      push_cast; rfl
    have hN := congrArg (fun z : ℂ => ‖z‖^2) hqw
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_pow, hAN] at hN
    have hh := pow_le_pow_left₀ (sq_nonneg _) hwB n
    rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (x : ℝ)^n by positivity)
    nlinarith only [hN, hh]
  · intro h
    simp [h, hw0] at hqw

set_option maxHeartbeats 1000000 in
theorem growth_gap {C H V e f : ℝ}
    (hC : 2 ≤ C) (hH : C ^ 64 ≤ H) (hV : H ^ 24 ≤ V)
    (he : 0 ≤ e) (hf : 0 ≤ f) (heH : e * H ≤ C) (hfV : f * V^3 ≤ C) :
    ∃ r : ℕ, C^(r+1) * H^(r+2) * V * (e^(2*r) + f) < 1 := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hH2 : 2 ≤ H := hC.trans ((le_self_pow₀ hC1 (by decide : 64 ≠ 0)).trans hH)
  have hH1 : 1 < H := by linarith
  have hH0 : 0 < H := by linarith
  have hV1 : 1 ≤ V := (one_le_pow₀ hH1.le).trans hV
  have hV0 : 0 < V := by linarith
  have hbase : 1 < H^2 := one_lt_pow₀ hH1 (by decide)
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hV1 hbase
  rw [← pow_mul] at hk₁ hk₂
  have hk : 12 ≤ k := by
    by_contra! h
    have h' : H^(2*(k+1)) ≤ H^24 :=
      pow_le_pow_right₀ hH1.le (by omega)
    exact hk₂.not_ge (h'.trans hV)
  let r := 3*k
  have hrc : C^(r+1) * C^(2*r) ≤ H^(k/2) := by
    calc
      _ = C^(r+1+2*r) := by rw [← pow_add]
      _ ≤ C^(64*(k/2)) := pow_le_pow_right₀ hC1 (by dsimp [r]; omega)
      _ = (C^64)^(k/2) := by rw [pow_mul]
      _ ≤ _ := by gcongr
  have hrc' : C^(r+1) * C ≤ H^(k/2) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hC1 (by dsimp [r]; omega))
      (by positivity)).trans hrc
  have hfirst : 2 * (C^(r+1) * H^(r+2) * V * e^(2*r)) < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 < H^(2*r) by positivity).le
    calc
      _ = 2 * (C^(r+1) * (e*H)^(2*r)) * H^(r+2) * V := by rw [mul_pow]; ring
      _ ≤ H * H^(k/2) * H^(r+2) * H^(2*(k+1)) := by
        have hh : C^(r+1) * (e*H)^(2*r) ≤ H^(k/2) := by
          refine le_trans ?_ hrc
          gcongr
        gcongr
      _ = H^(1 + k/2 + (r+2) + 2*(k+1)) := by simp only [pow_add, pow_one]
      _ < 1 * H^(2*r) := by
        rw [one_mul]
        exact pow_lt_pow_right₀ hH1 (by dsimp [r]; omega)
  have hsecond : 2 * (C^(r+1) * H^(r+2) * V * f) < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 < V^2 by positivity).le
    calc
      _ = 2 * (C^(r+1) * (f*V^3)) * H^(r+2) := by ring
      _ ≤ H * H^(k/2) * H^(r+2) := by
        have hh : C^(r+1) * (f*V^3) ≤ H^(k/2) :=
          (mul_le_mul_of_nonneg_left hfV (by positivity)).trans hrc'
        gcongr
      _ = H^(1 + k/2 + (r+2)) := by simp only [pow_add, pow_one]
      _ < (H^(2*k))^2 := by
        rw [← pow_mul]
        exact pow_lt_pow_right₀ hH1 (by dsimp [r]; omega)
      _ ≤ 1 * V^2 := by rw [one_mul]; gcongr
  exact ⟨r, by linarith only [hfirst,hsecond]⟩

set_option maxHeartbeats 1000000 in
def phase (w : ℂ) : ℂ := w / conj w

set_option maxHeartbeats 1000000 in
theorem norm_phase {w : ℂ} (hw : w ≠ 0) : ‖phase w‖ = 1 := by
  rw [phase, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hw)]

set_option maxHeartbeats 1000000 in
theorem phase_eq {n : ℕ} {A w q : ℂ} (he : 4 * w ^ n = A * q) :
    phase w ^ n = phase A * phase q := by
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_mul, map_pow, map_ofNat] at he'
  simp only [phase,div_pow,div_mul_div_comm]
  rw [← he,← he',mul_div_mul_left _ _ (by norm_num : (4 : ℂ) ≠ 0)]

set_option maxHeartbeats 1000000 in
theorem phase_mem {d : ℕ} (hd : 0 < d) (A B w v p q : ℂ) (r : ℕ)
    (hw : w ∈ lat d) (hv : v ∈ lat d) (hA : A ≠ 0) (hw0 : w ≠ 0) (hv0 : v ≠ 0)
    (hB : B = phase w / phase v)
    (hp : (conj A) ^ (r+1) * p ∈ lat d) (hq : (conj A) ^ (r+1) * q ∈ lat d)
    (hne : p - B*q ≠ 0) :
    1 ≤ ‖A‖^(r+1) * ‖w‖ * ‖v‖ * ‖p - B*q‖ := by
  have hwc : conj w ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hw0
  have hvc : conj v ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hv0
  have hAc : conj A ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hm : (conj A)^(r+1) * conj w * v * (p - B*q) ∈ lat d := by
    have h : (conj A)^(r+1) * conj w * v * (p - B*q) =
        (conj A)^(r+1)*p * conj w * v - (conj A)^(r+1)*q * w * conj v := by
      rw [hB, phase, phase]
      field_simp
    rw [h]
    exact (lat d).sub_mem ((lat d).mul_mem ((lat d).mul_mem hp (conj_mem hw)) hv)
      ((lat d).mul_mem ((lat d).mul_mem hq hw) (conj_mem hv))
  have h := lat_lower hd hm (by exact mul_ne_zero (by positivity) hne)
  simpa only [norm_mul, norm_pow, Complex.norm_conj] using h

set_option maxHeartbeats 1000000 in
def Approximation (n : ℕ) (D : ℝ) : Prop :=
  ∀ d : ℕ, ∀ A z B : ℂ, ∀ r : ℕ, A ∈ lat d → A ≠ 0 →
    A ≠ conj A → z ^ n = phase A → ‖z - 1‖ ≤ 1 →
    ∃ p q : ℂ, (conj A)^(r+1)*p ∈ lat d ∧ (conj A)^(r+1)*q ∈ lat d ∧
      p - B*q ≠ 0 ∧ ‖p-z*q‖ ≤ D^(r+1)*‖z-1‖^(2*r) ∧ ‖q‖ ≤ D^(r+1)

open Filter Topology

set_option maxHeartbeats 1000000 in
theorem phase_err {A : ℂ} (ha : A ≠ 0) :
    ‖phase A - 1‖ * ‖A‖ = ‖A - conj A‖ := by
  have h : (phase A - 1) * conj A = A - conj A := by
    rw [sub_mul, one_mul, phase, div_mul_cancel₀ _ ((_root_.map_ne_zero (starRingEnd ℂ)).mpr ha)]
  simpa only [norm_mul, Complex.norm_conj] using congrArg norm h

set_option maxHeartbeats 1000000 in
theorem root_bound {n : ℕ} (hn : 3 ≤ n) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 1)) :
    ∀ᶠ i in atTop, ‖z i - 1‖ ≤ 1 ∧ ‖z i - 1‖ ≤ ‖z i ^ n - 1‖ := by
  have hs : Tendsto (fun i => ‖∑ j ∈ Finset.range n, (z i)^j‖) atTop (𝓝 (n : ℝ)) := by
    have ht : Continuous (fun w : ℂ => ‖∑ j ∈ Finset.range n, w^j‖) := by fun_prop
    simpa [Function.comp_def] using (ht.tendsto 1).comp hz
  have h₁ : Tendsto (fun i => ‖z i - 1‖) atTop (𝓝 0) := by
    simpa using (hz.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  filter_upwards [hs.eventually (le_mem_nhds (show (1 : ℝ) < n by exact_mod_cast
    (show 1 < n by omega))), h₁.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with i hi hi'
  refine ⟨hi', ?_⟩
  calc
    _ ≤ ‖∑ j ∈ Finset.range n, z i ^ j‖ * ‖z i - 1‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hi
    _ = _ := by rw [← norm_mul, geom_sum_mul]

set_option maxHeartbeats 1000000 in
theorem no_escape {d n : ℕ} {D : ℝ} (hd : 0 < d) (hn : 3 ≤ n)
    (hD : 1 ≤ D) (hap : Approximation n D)
    (q U : ℂ) (hq : q ≠ 0) (hu : U ≠ 0)
    (A w : ℕ → ℂ) (ha : ∀ i, A i ∈ lat d) (hw : ∀ i, w i ∈ lat d)
    (hU : ∀ i, A i - conj (A i) = U) (he : ∀ i, 4 * w i^n = A i * q)
    (hlim : Tendsto (fun i => ‖A i‖) atTop atTop)
    (α : ℂ) (hs : Tendsto (fun i => phase (w i)) atTop (𝓝 α)) : False := by
  have ha0 (i) : A i ≠ 0 := by
    intro h
    apply hu
    rw [← hU i, h, map_zero, sub_zero]
  have hw0 (i) : w i ≠ 0 := by
    intro h
    have hh := he i
    rw [h, zero_pow (by omega : n ≠ 0), mul_zero] at hh
    exact mul_ne_zero (ha0 i) hq hh.symm
  have hα : ‖α‖ = 1 := by
    have hi (i : ℕ) : ‖phase (w i)‖ = 1 := norm_phase (hw0 i)
    apply tendsto_nhds_unique hs.norm
    simp only [hi]
    exact tendsto_const_nhds
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; norm_num)
  have hp : Tendsto (fun i => phase (A i)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h : (fun i => ‖phase (A i) - 1‖) = (fun i => ‖U‖ / ‖A i‖) := by
      funext i
      exact (eq_div_iff (norm_ne_zero_iff.mpr (ha0 i))).mpr
        ((phase_err (ha0 i)).trans (congrArg norm (hU i)))
    rw [h]
    exact tendsto_const_nhds.div_atTop hlim
  have hpow : α^n = phase q := by
    apply tendsto_nhds_unique (hs.pow n)
    have hwi (i : ℕ) : phase (w i)^n = phase (A i) * phase q := phase_eq (he i)
    simp only [hwi]
    simpa using hp.mul (tendsto_const_nhds (x := phase q))
  let z := fun i => phase (w i) / α
  have hz : Tendsto z atTop (𝓝 1) := by
    simpa [z, div_self hα0] using hs.div_const α
  have hzn (i) : z i ^ n = phase (A i) := by
    rw [show z i = phase (w i) / α from rfl, div_pow, hpow, phase_eq (he i),
      mul_div_cancel_right₀ _ (show phase q ≠ 0 from div_ne_zero hq ((_root_.map_ne_zero (starRingEnd ℂ)).mpr hq))]
  have hze (i) (hi : ‖z i - 1‖ ≤ ‖z i ^ n - 1‖) : ‖z i - 1‖ * ‖A i‖ ≤ ‖U‖ := by
    rw [hzn] at hi
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq
      ((phase_err (ha0 i)).trans (congrArg norm (hU i)))
  have hwE (i) : 4 * ‖w i‖ ^ n = ‖A i‖ * ‖q‖ := by
    simpa only [norm_mul, norm_pow, Complex.norm_ofNat] using congrArg norm (he i)
  have hwB (i) : ‖w i‖ ^ 3 ≤ ‖A i‖ * ‖q‖ := by
    rw [← hwE]
    exact (pow_le_pow_right₀ (lat_lower hd (hw i) (hw0 i)) hn).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  -- Keep C abstract when working with the high powers below.
  obtain ⟨C, hC, hD', hU', hq', hUq⟩ :
      ∃ C : ℝ, 2 ≤ C ∧ D ≤ C ∧ ‖U‖ ≤ C ∧ ‖q‖ ≤ C ∧ ‖U‖ * ‖q‖ ≤ C := by
    refine ⟨2 + D + ‖U‖ + ‖q‖ + ‖U‖ * ‖q‖, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hD, norm_nonneg U, norm_nonneg q,
        mul_nonneg (norm_nonneg U) (norm_nonneg q)]
  obtain ⟨i, ⟨hi₁, hi₂⟩, hi⟩ := ((root_bound hn hz).and
    (hlim.eventually (eventually_ge_atTop (C^64)))).exists
  have hqA : ‖q‖ ≤ ‖A i‖ :=
    (hq'.trans (le_self_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2) hC) (by decide : 64 ≠ 0))).trans hi
  have hwA : ‖w i‖ ≤ ‖A i‖ := by
    by_contra! h
    have h1 := lat_lower hd (ha i) (ha0 i)
    have hh := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 3 ≠ 0)
    have hh' := pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)
    linarith only [hh,hh',hwB i, mul_le_mul_of_nonneg_left hqA (norm_nonneg (A i))]
  have hv : Tendsto (fun j => ‖w j‖) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    have hb : 0 < ‖q‖ := norm_pos_iff.mpr hq
    filter_upwards [hlim.eventually (eventually_ge_atTop (4 * b^n / ‖q‖))] with j hj
    have he' := (div_le_iff₀ hb).mp hj
    rw [← hwE] at he'
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (norm_nonneg _) (by omega : n ≠ 0)
    exact (not_lt_of_ge he') (mul_lt_mul_of_pos_left hlt (by norm_num))
  obtain ⟨j, ⟨-, hj₂⟩, hj⟩ := ((root_bound hn hz).and
    (hv.eventually (eventually_ge_atTop (‖A i‖^24)))).exists
  have hf : ‖z j - 1‖ * ‖w j‖^3 ≤ C := by
    calc
      _ ≤ ‖z j - 1‖ * (‖A j‖ * ‖q‖) :=
        mul_le_mul_of_nonneg_left (hwB j) (norm_nonneg _)
      _ = ‖z j - 1‖ * ‖A j‖ * ‖q‖ := by ring
      _ ≤ ‖U‖ * ‖q‖ :=
        mul_le_mul_of_nonneg_right (hze j hj₂) (norm_nonneg _)
      _ ≤ C := hUq
  obtain ⟨r, hr⟩ := growth_gap hC hi hj (norm_nonneg _) (norm_nonneg _)
    ((hze i hi₂).trans hU') hf
  let B := phase (w i) / phase (w j)
  have hne : A i ≠ conj (A i) := fun h => hu ((hU i).symm.trans (sub_eq_zero.mpr h))
  obtain ⟨p, b, hp, hb, hpb, hl, hnorm⟩ := hap d (A i) (z i) B r (ha i) (ha0 i)
    hne (hzn i) hi₁
  have hlow := phase_mem hd (A i) B (w i) (w j) p b r (hw i) (hw j) (ha0 i)
    (hw0 i) (hw0 j) rfl hp hb hpb
  have hdiff : ‖z i - B‖ = ‖z j - 1‖ := by
    have hB : ‖B‖ = 1 := by
      dsimp only [B]
      rw [norm_div, norm_phase (hw0 i),
        norm_phase (hw0 j), div_one]
    have hh : z i - B = B * (z j - 1) := by
      dsimp [z,B]
      have hpn : phase (w j) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase (hw0 j)]; norm_num)
      field_simp
    rw [hh,norm_mul,hB,one_mul]
  have hbound : ‖p - B*b‖ ≤ D^(r+1) * (‖z i - 1‖^(2*r) + ‖z j - 1‖) := by
    calc
      _ = ‖p-z i*b + (z i-B)*b‖ := by congr 1; ring
      _ ≤ ‖p-z i*b‖ + ‖(z i-B)*b‖ := norm_add_le _ _
      _ ≤ D^(r+1)*‖z i - 1‖^(2*r) + ‖z j - 1‖*D^(r+1) := by
        rw [norm_mul, hdiff]
        gcongr
      _ = _ := by ring
  apply hr.not_ge
  refine hlow.trans ?_
  calc
    _ ≤ ‖A i‖^(r+1) * ‖A i‖ * ‖w j‖ *
        (C^(r+1) * (‖z i - 1‖^(2*r) + ‖z j - 1‖)) := by
      have hle := hbound.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hD) hD' (r+1)) (by positivity))
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem twist_bound {d n : ℕ} {D : ℝ} (hd : 0 < d) (hn : 3 ≤ n)
    (hD : 1 ≤ D) (hap : Approximation n D) (q : ℂ) (hq : q ≠ 0) :
    ∃ M : ℝ, ∀ y : ℤ, ∀ w ∈ lat d, 4 * w^n = ((y : ℂ) + rad d) * q →
      ‖(y : ℂ) + rad d‖ ≤ M := by
  by_contra! h
  choose y w hw he hl using (fun i : ℕ => h (i : ℝ))
  let A (i : ℕ) := (y i : ℂ) + rad d
  have ha (i) : A i ∈ lat d := (lat d).add_mem (int_mem d _) (rad_mem d)
  have hU (i) : A i - conj (A i) = 2 * rad d := by
    simp only [A,map_add,map_intCast,rad_conj]; ring
  have hu : 2 * rad d ≠ 0 := by
    have hrad : rad d ≠ 0 := fun h0 => by
      have h' := rad_sq d
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at h'
      exact (neg_ne_zero.mpr (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)) h'.symm
    exact mul_ne_zero (by norm_num) hrad
  have hlim : Tendsto (fun i => ‖A i‖) atTop atTop :=
    tendsto_atTop_mono (fun i => (hl i).le) tendsto_natCast_atTop_atTop
  have hmem (i) : phase (w i) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h0 : w i = 0
    · simp [h0,phase]
    · exact (norm_phase h0).le
  obtain ⟨α, -, φ, hφ, hα⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  exact no_escape hd hn hD hap q _ hq hu (A ∘ φ) (w ∘ φ) (fun i => ha (φ i))
    (fun i => hw (φ i)) (fun i => hU (φ i)) (fun i => he (φ i)) (hlim.comp hφ.tendsto_atTop) α hα

set_option maxHeartbeats 1000000 in
theorem points_finite {d n : ℕ} {D : ℝ} (hd : 0 < d) (hn : 3 ≤ n) (ho : Odd n)
    (hD : 1 ≤ D) (hap : Approximation n D) :
    Set.Finite {z : ℤ × ℤ | z.2 ^ 2 = 4 * z.1 ^ n - (d : ℤ)} := by
  let T := {q : ℂ | q ∈ lat d ∧ ‖q‖ ^ 2 ≤ 4 * (1 + (d : ℝ)) ^ n ∧ q ≠ 0}
  have hT : T.Finite := (lat_finite hd (4 * (1 + (d : ℝ)) ^ n)).subset
    (fun q hq => ⟨hq.1, hq.2.1⟩)
  let S := fun q : ℂ => {z : ℤ × ℤ | z.2 ^ 2 = 4 * z.1 ^ n - (d : ℤ) ∧
      ∃ w ∈ lat d, 4 * w^n = ((z.2 : ℂ) + rad d) * q}
  have hS : (⋃ q ∈ T, S q).Finite := by
    apply hT.biUnion
    intro q hq
    obtain ⟨M,hM⟩ := twist_bound hd hn hD hap q hq.2.2
    apply Set.Finite.of_finite_image (f := fun z : ℤ × ℤ => (z.2 : ℂ) + rad d)
    · apply (lat_finite hd (M^2)).subset
      rintro _ ⟨⟨x,y⟩, ⟨-, w, hw, he⟩, rfl⟩
      exact ⟨(lat d).add_mem (int_mem d _) (rad_mem d),
        pow_le_pow_left₀ (norm_nonneg _) (hM y w hw he) 2⟩
    · rintro ⟨x,y⟩ ⟨he,-⟩ ⟨x',y'⟩ ⟨he',-⟩ hy
      have hyy : y = y' := by exact_mod_cast add_right_cancel hy
      subst y'
      change y ^ 2 = 4 * x ^ n - (d : ℤ) at he
      change y ^ 2 = 4 * x' ^ n - (d : ℤ) at he'
      have hx : x = x' := ho.strictMono_pow.injective (by linarith)
      rw [hx]
  apply hS.subset
  rintro ⟨x,y⟩ he
  change y ^ 2 = 4 * x ^ n - (d : ℤ) at he
  have hx : 0 < x := by
    by_contra! h
    have h' := ho.strictMono_pow.monotone h
    rw [zero_pow (by omega : n ≠ 0)] at h'
    have hd' : (0 : ℤ) < d := by omega
    nlinarith
  obtain ⟨q,hq,hB,hq0,hw⟩ := twist hd x y hx he
  exact Set.mem_iUnion₂.mpr ⟨q, ⟨hq,hB,hq0⟩, he, hw⟩

set_option maxHeartbeats 1000000 in
theorem choose_multiple {i k L : ℕ} (hi : 0 < i)
    (hL : ∀ j, 0 < j → j ≤ k → j ∣ L) (t : ℕ) (j : ℕ)
    (hj : j ≤ k) (ht : t < j) : i ∣ L * (i+t).choose j := by
  induction t generalizing j with
  | zero =>
    obtain ⟨l, hl⟩ := hL j ht hj
    rw [hl, Nat.add_zero, mul_comm j, mul_assoc]
    apply dvd_mul_of_dvd_right
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [mul_comm, ← Nat.add_one_mul_choose_eq]
        exact dvd_mul_right (i+1) (i.choose j)
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ, mul_add]
      exact dvd_add (ih j (by omega) (by omega)) (ih (j+1) hj (by omega))

set_option maxHeartbeats 1000000 in
theorem multiple (m : ℕ) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 16^m ∧ ∀ j : ℕ, 0 < j → j ≤ m → j ∣ L := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1
    · refine ⟨1, by decide, one_le_pow₀ (by decide), ?_⟩
      intro j hj hj'
      rw [show j = 1 by omega]
    let k := (m+1)/2
    have hk : k < m := by dsimp [k]; omega
    obtain ⟨L, hL, hB, hl⟩ := ih k hk
    refine ⟨L * m.choose k, Nat.mul_pos hL (Nat.choose_pos hk.le), ?_, ?_⟩
    · calc
        _ ≤ 16^k * 2^m := Nat.mul_le_mul hB (Nat.choose_le_two_pow _ _)
        _ = 2^(4*k + m) := by rw [pow_add, pow_mul]; norm_num
        _ ≤ 2^(4*m) := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
        _ = _ := by rw [pow_mul]; norm_num
    · intro j hj hj'
      by_cases h : j ≤ k
      · exact dvd_mul_of_dvd_left (hl _ hj h) _
      · have hh := choose_multiple hj hl (m-j) k le_rfl (by dsimp [k] at *; omega)
        rw [Nat.add_sub_of_le hj'] at hh
        exact hh

open Polynomial

set_option maxHeartbeats 1000000 in
def dif {G : Type} [Sub G] (f : ℕ → G) : ℕ → ℕ → G
  | 0, k => f k
  | m+1, k => dif f m (k+1) - dif f m k

set_option maxHeartbeats 1000000 in
def rect {G : Type} [Sub G] (f : ℕ → ℕ → G) (r s k l : ℕ) : G :=
  dif (fun i => dif (f i) s l) r k

set_option maxHeartbeats 1000000 in
theorem rect_zero {G : Type} [Sub G] (f : ℕ → ℕ → G) (k l : ℕ) :
    rect f 0 0 k l = f k l := rfl

set_option maxHeartbeats 1000000 in
theorem rect_r {G : Type} [Sub G] (f : ℕ → ℕ → G) (r s k l : ℕ) :
    rect f (r+1) s k l = rect f r s (k+1) l - rect f r s k l := rfl

set_option maxHeartbeats 1000000 in
theorem rect_s {G : Type} [AddCommGroup G] (f : ℕ → ℕ → G) (r s k l : ℕ) :
    rect f r (s+1) k l = rect f r s k (l+1) - rect f r s k l := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => rw [rect_r, ih, ih, rect_r, rect_r]; abel

set_option maxHeartbeats 1000000 in
theorem rect_ind {G : Type} [AddCommGroup G] (f : ℕ → ℕ → G) (P : G → Prop)
    (hs : ∀ x y, P x → P y → P (x-y)) (r s k l : ℕ)
    (h : ∀ i j, k ≤ i → i ≤ k+r → l ≤ j → j ≤ l+s → P (f i j)) : P (rect f r s k l) := by
  induction r generalizing k with
  | succ r ih =>
    rw [rect_r]
    apply hs <;> apply ih <;> intros <;> apply h <;> omega
  | zero =>
    induction s generalizing l with
    | zero => exact h k l le_rfl le_rfl le_rfl le_rfl
    | succ s ih =>
      rw [rect_s]
      apply hs <;> apply ih <;> intros <;> apply h <;> omega

set_option maxHeartbeats 1000000 in
def den (n i j : ℕ) : ℂ := (n : ℂ) * i - (n * j + 1 : ℕ)

set_option maxHeartbeats 1000000 in
theorem den_ne {n : ℕ} (hn : 3 ≤ n) (i j : ℕ) : den n i j ≠ 0 := by
  apply sub_ne_zero.mpr
  have hh : n*i ≠ n*j+1 := by
    intro e
    have h : n ∣ 1 := (Nat.dvd_add_right (dvd_mul_right n j)).mp
      (show n ∣ n*j+1 by rw [← e]; exact dvd_mul_right _ _)
    have := Nat.eq_one_of_dvd_one h
    omega
  exact_mod_cast hh

set_option maxHeartbeats 1000000 in
def pol (n : ℕ) (b : Bool) (i j : ℕ) : ℂ[X] :=
  C (den n i j)⁻¹ * X ^ (if b then j else i)

set_option maxHeartbeats 1000000 in
def P (n r s k l : ℕ) : ℂ[X] := rect (pol n false) r s k l
set_option maxHeartbeats 1000000 in
def Q (n r s k l : ℕ) : ℂ[X] := rect (pol n true) r s k l

set_option maxHeartbeats 1000000 in
def R (n r s k l : ℕ) : ℂ[X] :=
  (P n r s k l).comp (X^n) - X * (Q n r s k l).comp (X^n)

set_option maxHeartbeats 1000000 in
theorem R_r (n r s k l : ℕ) :
    R n (r+1) s k l = R n r s (k+1) l - R n r s k l := by
  simp only [R, P, Q, rect_r, sub_comp, mul_sub]; abel

set_option maxHeartbeats 1000000 in
theorem R_s (n r s k l : ℕ) :
    R n r (s+1) k l = R n r s k (l+1) - R n r s k l := by
  simp only [R, P, Q, rect_s, sub_comp, mul_sub]; abel

set_option maxHeartbeats 1000000 in
theorem R_atom (n k l : ℕ) :
    R n 0 0 k l = C (den n k l)⁻¹ * (X^(n*k) - X^(n*l+1)) := by
  simp only [R, P, Q, rect_zero, pol, Bool.false_eq_true, ↓reduceIte, mul_comp, C_comp,
    pow_comp, X_comp, ← pow_mul, pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem R_one (n r s k l : ℕ) : (R n r s k l).eval 1 = 0 := by
  induction r generalizing k with
  | succ r ih => rw [R_r, eval_sub, ih, ih, sub_zero]
  | zero =>
    induction s generalizing l with
    | succ s ih => rw [R_s, eval_sub, ih, ih, sub_zero]
    | zero => simp [R_atom]

set_option maxHeartbeats 1000000 in
theorem euler_mono (j : ℕ) :
    (X : ℂ[X]) * derivative (X^j) = C (j : ℂ) * X^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_X_pow, Nat.add_sub_cancel, pow_succ, map_natCast]
    ring

set_option maxHeartbeats 1000000 in
theorem R_euler_zero {n : ℕ} (hn : 3 ≤ n) (s k l : ℕ) :
    X * derivative (R n 0 s k l) - C (↑(n*k : ℕ) : ℂ) * R n 0 s k l =
      X^(n*l+1) * (X^n-1)^s := by
  induction s generalizing l with
  | zero =>
    rw [R_atom, derivative_C_mul, map_sub, mul_left_comm X, mul_sub,
      euler_mono, euler_mono, pow_zero, mul_one]
    have h : C (den n k l)⁻¹ * (C (↑(n*k : ℕ) : ℂ) - C (↑(n*l+1 : ℕ) : ℂ)) = 1 := by
      rw [← map_sub, ← map_mul]
      have he : (↑(n*k : ℕ) : ℂ) - (↑(n*l+1 : ℕ) : ℂ) = den n k l := by
        simp [den]
      rw [he, inv_mul_cancel₀ (den_ne hn _ _), map_one]
    linear_combination X^(n*l+1) * h
  | succ s ih =>
    rw [R_s, map_sub,
      pow_succ (X^n-1)]
    have hh := ih (l+1)
    rw [Nat.mul_add, mul_one, show n*l+n+1 = n*l+1+n by omega, pow_add _ (n*l+1) n] at hh
    linear_combination hh - ih l

set_option maxHeartbeats 1000000 in
theorem R_euler {n : ℕ} (hn : 3 ≤ n) (r s k l : ℕ) :
    X * derivative (R n (r+1) s k l) - C (↑(n*k : ℕ) : ℂ) * R n (r+1) s k l =
      C (↑(n*(r+1) : ℕ) : ℂ) * R n r s (k+1) l := by
  induction r generalizing k with
  | zero =>
    rw [R_r, map_sub]
    have h₁ := R_euler_zero hn s (k+1) l
    have h₂ := R_euler_zero hn s k l
    simp only [map_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  | succ r ih =>
    rw [R_r n (r+1), map_sub, R_r n r s (k+1)]
    have h₁ := ih (k+1)
    have h₂ := ih k
    rw [R_r n r s (k+1)] at h₁
    simp only [map_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one] at h₁ h₂ ⊢
    linear_combination h₁ - h₂

set_option maxHeartbeats 1000000 in
theorem step_dvd (p : ℂ[X]) (b : ℂ) (m : ℕ) (hz : eval 1 p = 0)
    (h : (X-1)^m ∣ X*derivative p - C b * p) : (X-1)^(m+1) ∣ p := by
  induction m with
  | zero =>
    rw [pow_one, ← C_1]
    exact dvd_iff_isRoot.mpr hz
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h)
    rw [hg, pow_succ _ (m+1)]
    apply mul_dvd_mul_left
    rw [← C_1, dvd_iff_isRoot]
    have hd : derivative ((X-1 : ℂ[X])^(m+1)) = (↑(m+1 : ℕ) : ℂ[X]) * (X-1)^m := by
      rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_X, derivative_one]
      simp
    have ht : (X-1 : ℂ[X])^m * (X-1) ∣ (X-1)^m *
        (X * ((↑(m+1 : ℕ) : ℂ[X])*g + (X-1)*derivative g) - C b * ((X-1)*g)) := by
      rw [hg, derivative_mul, hd, pow_succ] at h
      convert h using 1
      ring
    have hc := (mul_dvd_mul_iff_left (pow_ne_zero m
      (show (X-1 : ℂ[X]) ≠ 0 by simpa using (X_sub_C_ne_zero (1 : ℂ))))).mp ht
    rw [← C_1, dvd_iff_isRoot] at hc
    change eval 1 _ = 0 at hc
    simp at hc
    exact hc.resolve_left (by exact_mod_cast (show m + 1 ≠ 0 by omega))

set_option maxHeartbeats 1000000 in
theorem R_dvd {n : ℕ} (hn : 3 ≤ n) (r s k l : ℕ) :
    (X-1)^(r+s+1) ∣ R n r s k l := by
  induction r generalizing k with
  | zero =>
    rw [zero_add]
    apply step_dvd _ (↑(n*k : ℕ)) _ (R_one ..)
    rw [R_euler_zero hn]
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd (by rw [← C_1, dvd_iff_isRoot]; simp [IsRoot]) _
  | succ r ih =>
    apply step_dvd _ (↑(n*k : ℕ)) _ (R_one ..)
    rw [R_euler hn, show r+1+s = r+s+1 by omega]
    exact dvd_mul_of_dvd_right (ih (k+1)) _

set_option maxHeartbeats 1000000 in
theorem reciprocal_ne (f : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hf : ∀ j, f j ≠ 0) (hs : ∀ j, f (j+1) = f j + c) (s k : ℕ) :
    dif (fun i => (f i)⁻¹) s k ≠ 0 := by
  let g := fun i => (f i)⁻¹
  have h (r j : ℕ) : f j * dif g (r+1) j = -((r : ℂ)+1)*c*dif g r (j+1) := by
    induction r generalizing j with
    | zero =>
      simp only [dif, g, Nat.cast_zero, zero_add]
      have h0 : f j * (f j)⁻¹ = 1 := mul_inv_cancel₀ (hf j)
      have h1 : (f j + c) * (f (j+1))⁻¹ = 1 := by rw [← hs, mul_inv_cancel₀ (hf _)]
      linear_combination h1 - h0
    | succ r ih =>
      have h₁ := ih (j+1)
      have h₂ := ih j
      rw [hs, dif] at h₁
      rw [dif] at h₂
      rw [dif, dif, dif, Nat.cast_succ]
      linear_combination h₁ - h₂
  induction s generalizing k with
  | zero => exact inv_ne_zero (hf k)
  | succ s ih =>
    change dif g (s+1) k ≠ 0
    intro h0
    have he := h s k
    rw [h0, mul_zero] at he
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast
      (show s+1 ≠ 0 by omega))) hc) (ih (k+1))) he.symm

set_option maxHeartbeats 1000000 in
theorem P_zero (n r s k l : ℕ) (hk : k ≠ 0) : eval 0 (P n r s k l) = 0 := by
  apply rect_ind _ (fun p => eval (0 : ℂ) p = 0)
  · intro x y hx hy
    rw [eval_sub, hx, hy, sub_zero]
  · intro i j hi _ _ _
    simp [pol, zero_pow (by omega : i ≠ 0)]

set_option maxHeartbeats 1000000 in
theorem Q_zero (n r s k l : ℕ) (hl : l ≠ 0) : eval 0 (Q n r s k l) = 0 := by
  apply rect_ind _ (fun p => eval (0 : ℂ) p = 0)
  · intro x y hx hy
    rw [eval_sub, hx, hy, sub_zero]
  · intro i j _ _ hj _
    simp [pol, zero_pow (by omega : j ≠ 0)]

set_option maxHeartbeats 1000000 in
theorem P_ne {n : ℕ} (hn : 3 ≤ n) (r s l : ℕ) : eval 0 (P n r s 0 l) ≠ 0 := by
  induction r with
  | succ r ih =>
    change eval 0 (P n r s 1 l - P n r s 0 l) ≠ 0
    rw [eval_sub, P_zero n _ _ _ _ one_ne_zero, zero_sub]
    exact neg_ne_zero.mpr ih
  | zero =>
    have h (m j : ℕ) : eval 0 (P n 0 m 0 j) =
        dif (fun i => (den n 0 i)⁻¹) m j := by
      induction m generalizing j with
      | zero => simp [P,rect_zero,pol,dif]
      | succ m ih =>
        change eval 0 (P n 0 m 0 (j+1) - P n 0 m 0 j) = _
        rw [eval_sub, ih, ih, dif]
    rw [h]
    exact reciprocal_ne (den n 0) (-(n : ℂ))  (by
      have hpos : 0 < n := by omega
      exact neg_ne_zero.mpr (by exact_mod_cast hpos.ne' : (n : ℂ) ≠ 0))
      (den_ne hn 0) (by intro j; simp [den]; ring) _ _

set_option maxHeartbeats 1000000 in
theorem Q_ne {n : ℕ} (hn : 3 ≤ n) (r s k : ℕ) : eval 0 (Q n r s k 0) ≠ 0 := by
  induction s with
  | succ s ih =>
    have h : Q n r (s+1) k 0 = Q n r s k 1 - Q n r s k 0 := rect_s ..
    rw [h, eval_sub, Q_zero n _ _ _ _ one_ne_zero, zero_sub]
    exact neg_ne_zero.mpr ih
  | zero =>
    have h (m j : ℕ) : eval 0 (Q n m 0 j 0) =
        dif (fun i => (den n i 0)⁻¹) m j := by
      induction m generalizing j with
      | zero => simp [Q,rect_zero,pol,dif]
      | succ m ih =>
        change eval 0 (Q n m 0 (j+1) 0 - Q n m 0 j 0) = _
        rw [eval_sub, ih, ih, dif]
    rw [h]
    exact reciprocal_ne (fun i => den n i 0) (n : ℂ)  (by
      have hpos : 0 < n := by omega
      first | exact neg_ne_zero.mpr (by exact_mod_cast hpos.ne' : (n : ℂ) ≠ 0) | exact_mod_cast hpos.ne')
      (fun i => den_ne hn i 0) (by intro j; simp [den]; ring) _ _

set_option maxHeartbeats 1000000 in
theorem pol_deg (n r s k l : ℕ) (b : Bool) :
    (rect (pol n b) r s k l).natDegree ≤ if b then l+s else k+r := by
  apply rect_ind (pol n b) (fun p : ℂ[X] => p.natDegree ≤ if b then l+s else k+r)
  · intro x y hx hy
    exact (natDegree_sub_le _ _).trans (max_le hx hy)
  · intro i j _ hi _ hj
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    split <;> assumption

set_option maxHeartbeats 1000000 in
theorem remove_factor (p g : ℂ[X]) (hg : eval 1 g ≠ 0) (m : ℕ)
    (h : (X-1)^m ∣ p*g) : (X-1)^m ∣ p := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have h₁ : X-1 ∣ p*g := dvd_trans (dvd_pow_self _ (by omega : m+1 ≠ 0)) h
    rw [← C_1, dvd_iff_isRoot] at h₁
    change eval 1 (p*g) = 0 at h₁
    rw [eval_mul] at h₁
    have hp : X-1 ∣ p := by
      rw [← C_1, dvd_iff_isRoot]
      exact (mul_eq_zero.mp h₁).resolve_right hg
    obtain ⟨q, rfl⟩ := hp
    rw [pow_succ', mul_assoc] at h
    have hne : (X-1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih _ ((mul_dvd_mul_iff_left hne).mp h))

set_option maxHeartbeats 1000000 in
theorem degree_nonzero {n : ℕ} (hn : 3 ≤ n) (p : ℂ[X]) (m : ℕ) (hp : eval 0 p ≠ 0)
    (hd : p.natDegree ≤ m) (h : (X-1)^m ∣ p.comp (X^n)) (t : ℂ) (ht : t ≠ 1) :
    eval t p ≠ 0 := by
  induction m generalizing p with
  | zero =>
    have h' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [h'] at hp ⊢
    simpa using hp
  | succ m ih =>
    have hp' : X-1 ∣ p := by
      have h₁ := dvd_trans (dvd_pow_self _ (by omega : m+1 ≠ 0)) h
      rw [← C_1, dvd_iff_isRoot] at h₁ ⊢
      simpa [IsRoot,eval_comp] using h₁
    obtain ⟨q, rfl⟩ := hp'
    have hq : eval 0 q ≠ 0 := by
      rw [eval_mul] at hp
      exact right_ne_zero_of_mul hp
    have hq0 : q ≠ 0 := fun e => hq (by rw [e,eval_zero])
    have hne : (X-1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
    rw [natDegree_mul hne hq0] at hd
    have hd1 : (X-1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
    rw [hd1] at hd
    let g : ℂ[X] := ∑ i ∈ Finset.range n, X^i
    have hg : eval 1 g ≠ 0 := by
      have hn' : n ≠ 0 := by omega
      simp [g, eval_finsetSum,hn']
    have he : (X-1) * g = X^n-1 := by rw [mul_comm]; exact geom_sum_mul _ _
    rw [mul_comp, sub_comp, X_comp, one_comp, ← he, mul_assoc, pow_succ'] at h
    have h' := (mul_dvd_mul_iff_left hne).mp h
    rw [mul_comm] at h'
    have hs := ih q hq (by omega) (remove_factor _ _ hg m h')
    rw [eval_mul,eval_sub,eval_X,eval_one]
    exact mul_ne_zero (sub_ne_zero.mpr ht) hs

set_option maxHeartbeats 1000000 in
theorem choose_row {n : ℕ} (hn : 3 ≤ n) (r : ℕ) (t B : ℂ) (ht : t ≠ 1) :
    ∃ l : ℕ, l ≤ 1 ∧ eval t (P n r r 0 l) - B * eval t (Q n r r 0 l) ≠ 0 := by
  let p := P n r r 0 0
  let q := Q n r r 0 0
  let a := P n r r 0 1
  let b := Q n r r 0 1
  let F := p*b-a*q
  have hF : eval 0 F ≠ 0 := by
    dsimp only [F,p,b,a,q]
    rw [eval_sub,eval_mul,eval_mul,Q_zero _ _ _ _ _ one_ne_zero,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (P_ne hn _ _ _) (Q_ne hn _ _ _))
  have hd : F.natDegree ≤ r+r+1 := by
    have hp : p.natDegree ≤ 0+r := pol_deg n r r 0 0 false
    have hq : q.natDegree ≤ 0+r := pol_deg n r r 0 0 true
    have ha : a.natDegree ≤ 0+r := pol_deg n r r 0 1 false
    have hb : b.natDegree ≤ 1+r := pol_deg n r r 0 1 true
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le ..).trans (by omega)) ((natDegree_mul_le ..).trans (by omega)))
  have hdiv : (X-1)^(r+r+1) ∣ F.comp (X^n) := by
    have he : F.comp (X^n) =
        R n r r 0 0 * b.comp (X^n) - R n r r 0 1 * q.comp (X^n) := by
      simp only [F,sub_comp,mul_comp,R,p,a,b,q]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (R_dvd hn ..) _) (dvd_mul_of_dvd_left (R_dvd hn ..) _)
  have h := degree_nonzero hn F _ hF hd hdiv t ht
  by_contra! h'
  apply h
  dsimp only [F,p,a,b,q]
  rw [eval_sub,eval_mul,eval_mul,sub_eq_zero.mp (h' 0 (by decide)),sub_eq_zero.mp (h' 1 (by decide))]
  ring

set_option maxHeartbeats 1000000 in
theorem den_int {n : ℕ} (hn : 3 ≤ n) (i j : ℕ) :
    ∃ a : ℤ, den n i j = (a : ℂ) ∧ a ≠ 0 ∧ a = (↑(n*i : ℕ) : ℤ) - ↑(n*j+1 : ℕ) := by
  let a : ℤ := (↑(n*i : ℕ) : ℤ) - ↑(n*j+1 : ℕ)
  have he : den n i j = (a : ℂ) := by simp [den,a]
  refine ⟨a, he, ?_, rfl⟩
  intro h
  exact den_ne hn i j (by rw [he,h,Int.cast_zero])

set_option maxHeartbeats 1000000 in
theorem inv_norm {n : ℕ} (hn : 3 ≤ n) (i j : ℕ) : ‖(den n i j)⁻¹‖ ≤ 1 := by
  obtain ⟨a,ha,ha0,-⟩ := den_int hn i j
  rw [norm_inv,ha,Complex.norm_intCast]
  have h : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast (show 1 ≤ |a| by have : 0 < |a| := abs_pos.mpr ha0; omega)
  exact inv_le_one_of_one_le₀ h

set_option maxHeartbeats 1000000 in
theorem pol_integral {n r l L d : ℕ} {A : ℂ} (hn : 3 ≤ n) (hl : l ≤ 1)
    (hL : ∀ j : ℕ, 0 < j → j ≤ (n+1)*(r+1) → j ∣ L)
    (hA : A ∈ lat d) (ha : A ≠ 0) (b : Bool) :
    (conj A)^(r+1) * (L * eval (phase A) (rect (pol n b) r r 0 l)) ∈ lat d := by
  apply rect_ind _ (fun p => (conj A)^(r+1) * (L * eval (phase A) p) ∈ lat d)
  · intro x y hx hy
    rw [eval_sub,mul_sub,mul_sub]
    exact (lat d).sub_mem hx hy
  · intro i j _ hi _ hj
    obtain ⟨a,ha',ha0,he⟩ := den_int hn i j
    have hi' : n*i ≤ n*(r+1) := Nat.mul_le_mul_left _ (by omega)
    have hj' : n*j ≤ n*(r+1) := Nat.mul_le_mul_left _ (by omega)
    have hab : a.natAbs ≤ (n+1)*(r+1) := by rw [add_mul,one_mul]; omega
    have hdvd : a ∣ (L : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
      exact hL _ (by omega) hab
    obtain ⟨u, hu⟩ := hdvd
    have hu' : (L : ℂ) * (den n i j)⁻¹ = (u : ℂ) := by
      have he : (L : ℂ) = (a : ℂ) * (u : ℂ) := by exact_mod_cast hu
      rw [ha',he,mul_right_comm,mul_inv_cancel₀ (by exact_mod_cast ha0),one_mul]
    let k := if b then j else i
    have hk : k ≤ r+1 := by dsimp [k]; split <;> omega
    have hc : conj A ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr ha
    have ha' : (conj A)^(r+1) * (L * eval (phase A) (pol n b i j)) =
        (conj A)^(r+1-k) * u * A^k := by
      rw [pol,eval_mul,eval_C,eval_pow,eval_X,← mul_assoc (L : ℂ),hu']
      change (conj A)^(r+1) * ((u : ℂ) * (A / conj A)^k) = _
      rw [div_pow, show (conj A)^(r+1) = (conj A)^(r+1-k)*(conj A)^k from
        by rw [← pow_add, Nat.sub_add_cancel hk]]
      field_simp
    rw [ha']
    exact (lat d).mul_mem ((lat d).mul_mem ((lat d).pow_mem (conj_mem hA) _)
      (int_mem d _)) ((lat d).pow_mem hA _)

set_option maxHeartbeats 1000000 in
theorem rect_norm (f : ℕ → ℕ → ℂ[X]) (r s k l : ℕ) (t : ℂ) (M : ℝ)
    (h : ∀ i j, k ≤ i → i ≤ k+r → l ≤ j → j ≤ l+s → ‖eval t (f i j)‖ ≤ M) :
    ‖eval t (rect f r s k l)‖ ≤ 2^(r+s) * M := by
  induction r generalizing k with
  | succ r ih =>
    rw [rect_r,eval_sub,show r+1+s=r+s+1 by omega,pow_succ]
    refine (norm_sub_le ..).trans ?_
    have h₁ := ih (k+1) (by intros; apply h <;> omega)
    have h₂ := ih k (by intros; apply h <;> omega)
    linarith
  | zero =>
    induction s generalizing l with
    | zero => simpa only [rect_zero,zero_add,pow_zero,one_mul] using h k l le_rfl le_rfl le_rfl le_rfl
    | succ s ih =>
      rw [rect_s,eval_sub,← add_assoc,pow_succ]
      refine (norm_sub_le ..).trans ?_
      have h₁ := ih (l+1) (by intros; apply h <;> omega)
      have h₂ := ih l (by intros; apply h <;> omega)
      linarith

set_option maxHeartbeats 1000000 in
theorem pol_norm {n r l : ℕ} (hn : 3 ≤ n) (hl : l ≤ 1) (b : Bool)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖eval (z^n) (rect (pol n b) r r 0 l)‖ ≤ 2^(r+r) * (2^n)^(r+1) := by
  apply rect_norm
  intro i j _ hi _ hj
  rw [pol,eval_mul,eval_C,eval_pow,eval_X,norm_mul,norm_pow,norm_pow]
  apply (mul_le_of_le_one_left (by positivity) (inv_norm hn _ _)).trans
  calc
    _ ≤ ((2 : ℝ)^n)^(if b then j else i) := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by split <;> omega)

set_option maxHeartbeats 1000000 in
theorem rect_map_norm (f : ℕ → ℕ → ℂ[X]) (r s k l : ℕ) (F : ℂ[X] → ℂ)
    (hsub : ∀ x y, F (x-y) = F x - F y) (M : ℝ)
    (h : ∀ i j, k ≤ i → i ≤ k+r → l ≤ j → j ≤ l+s → ‖F (f i j)‖ ≤ M) :
    ‖F (rect f r s k l)‖ ≤ 2^(r+s) * M := by
  induction r generalizing k with
  | succ r ih =>
    rw [rect_r,hsub,show r+1+s=r+s+1 by omega,pow_succ]
    refine (norm_sub_le ..).trans ?_
    have h₁ := ih (k+1) (by intros; apply h <;> omega)
    have h₂ := ih k (by intros; apply h <;> omega)
    linarith
  | zero =>
    induction s generalizing l with
    | zero => simpa only [rect_zero,zero_add,pow_zero,one_mul] using h k l le_rfl le_rfl le_rfl le_rfl
    | succ s ih =>
      rw [rect_s,hsub,← add_assoc,pow_succ]
      refine (norm_sub_le ..).trans ?_
      have h₁ := ih (l+1) (by intros; apply h <;> omega)
      have h₂ := ih l (by intros; apply h <;> omega)
      linarith

set_option maxHeartbeats 1000000 in
def cut (S : Finset ℕ) (y : ℂ) (k : ℕ) (p : ℂ[X]) : ℂ :=
  ∑ i ∈ S, p.coeff i * (if i < k then 0 else y^i)

set_option maxHeartbeats 1000000 in
theorem cut_sub (S : Finset ℕ) (y : ℂ) (k : ℕ) (p q : ℂ[X]) :
    cut S y k (p-q) = cut S y k p - cut S y k q := by
  simp only [cut,coeff_sub,sub_mul,Finset.sum_sub_distrib]

set_option maxHeartbeats 1000000 in
theorem cut_add (S : Finset ℕ) (y : ℂ) (k : ℕ) (p q : ℂ[X]) :
    cut S y k (p+q) = cut S y k p + cut S y k q := by
  simp only [cut,coeff_add,add_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
theorem cut_eq (y : ℂ) (k : ℕ) (p : ℂ[X]) (h : X^k ∣ p) :
    cut p.support y k p = eval y p := by
  unfold cut
  have he : eval y p = ∑ i ∈ p.support, p.coeff i * y^i := by
    exact eval_eq_sum
  rw [he]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : ¬i < k := fun h' => (mem_support_iff.mp hi) ((X_pow_dvd_iff.mp h) i h')
  rw [if_neg hi']

set_option maxHeartbeats 1000000 in
theorem cut_mono_bound (S : Finset ℕ) (y : ℂ) (k : ℕ) (hy : ‖y‖ ≤ 1)
    (a : ℂ) (ha : ‖a‖ ≤ 1) (m j : ℕ) :
    ‖cut S y k (C a * X^j * (X+1)^m)‖ ≤ 2^m * ‖y‖^k := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, mul_one, pow_zero, one_mul, cut]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp only [coeff_C_mul,coeff_X_pow,ite_true,mul_one]
        split
        · rw [mul_zero, norm_zero]; positivity
        · rename_i h
          rw [norm_mul,norm_pow]
          exact (mul_le_of_le_one_left (by positivity) ha).trans
            (pow_le_pow_of_le_one (norm_nonneg _) hy (le_of_not_gt h))
      · intro i hi hij
        simp [coeff_C_mul,coeff_X_pow,hij]
    · rw [Finset.sum_eq_zero]
      · rw [norm_zero]; positivity
      · intro i hi
        have hij : i ≠ j := by rintro rfl; contradiction
        simp [coeff_C_mul,coeff_X_pow,hij]
  | succ m ih =>
    have h : C a * X^j * (X+1)^(m+1) =
        C a * X^(j+1) * (X+1)^m + C a * X^j * (X+1)^m := by
      rw [pow_succ, pow_succ]; ring
    rw [h, cut_add, pow_succ (2 : ℝ) m]
    exact (norm_add_le _ _).trans (by linarith only [ih (j+1),ih j])

set_option maxHeartbeats 1000000 in
theorem R_norm {n r l : ℕ} (hn : 3 ≤ n) (hl : l ≤ 1) {z : ℂ} (hz : ‖z - 1‖ ≤ 1) :
    ‖eval z (R n r r 0 l)‖ ≤ 3 * (2^(r+r) * (2^n)^(r+1)) * ‖z-1‖^(2*r) := by
  let Y : ℂ[X] := X+1
  let G := (R n r r 0 l).comp Y
  let S := G.support
  let F := cut S (z-1) (2*r)
  have hd : X^(2*r) ∣ G := by
    obtain ⟨g,hg⟩ := dvd_trans (pow_dvd_pow (X-1) (show 2*r ≤ r+r+1 by omega))
      (R_dvd hn r r 0 l)
    refine ⟨g.comp Y, ?_⟩
    simp only [G,hg,mul_comp,pow_comp,sub_comp,X_comp,one_comp,Y,add_sub_cancel_right]
  have he : F G = eval z (R n r r 0 l) := by
    dsimp only [F,S]
    rw [cut_eq _ _ _ hd]
    simp only [G,eval_comp,Y,eval_add,eval_X,eval_one,sub_add_cancel]
  have hs (x y : ℂ[X]) : F (x-y) = F x - F y := cut_sub ..
  have hrow (b : Bool) (e : ℕ) :
      ‖F ((rect (pol n b) r r 0 l).comp (Y^n) * Y^e)‖ ≤
        2^(r+r) * (2^(n*(r+1)+e) * ‖z-1‖^(2*r)) := by
    apply rect_map_norm (pol n b) r r 0 l (fun p => F (p.comp (Y^n) * Y^e))
      (by intro x y; rw [sub_comp,sub_mul,hs])
    intro i j _ hi _ hj
    let a := (den n i j)⁻¹
    let u := if b then j else i
    have hu : u ≤ r+1 := by dsimp [u]; split <;> omega
    have h : (pol n b i j).comp (Y^n) * Y^e = C a * X^0 * (X+1)^(n*u+e) := by
      rw [pol,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,pow_zero,mul_one,pow_add,← mul_assoc]
    rw [h]
    refine (cut_mono_bound S (z-1) _ hz a (inv_norm hn i j) _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
  have hP := hrow false 0
  have hQ := hrow true 1
  rw [pow_zero,mul_one,add_zero,pow_mul (2 : ℝ)] at hP
  rw [pow_one,pow_succ,pow_mul (2 : ℝ)] at hQ
  have hG : G = (P n r r 0 l).comp (Y^n) - (Q n r r 0 l).comp (Y^n) * Y := by
    simp only [G,R,sub_comp,mul_comp,X_comp,comp_assoc,pow_comp]
    ring
  rw [← he,hG,hs]
  unfold P Q
  exact (norm_sub_le _ _).trans (by linarith only [hP,hQ])

set_option maxHeartbeats 1000000 in
theorem approximation_exists (n : ℕ) (hn : 3 ≤ n) :
    ∃ D : ℝ, 1 ≤ D ∧ Approximation n D := by
  let D : ℝ := 16^(n+1) * 3 * (2^2 * 2^n)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by norm_num))
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  refine ⟨D,hD,?_⟩
  intro d A z B r hA ha hne hz hz1
  obtain ⟨L,hL,hB,hl⟩ := multiple ((n+1)*(r+1))
  have ht : phase A ≠ 1 := fun h => hne ((div_eq_one_iff_eq ((_root_.map_ne_zero (starRingEnd ℂ)).mpr ha)).mp h)
  obtain ⟨l,h₁,h₂⟩ := choose_row hn r (phase A) B ht
  let p := eval (phase A) (P n r r 0 l)
  let q := eval (phase A) (Q n r r 0 l)
  have ht2 : ‖z‖ ≤ 2 := by
    simpa using (show ‖z-1+1‖ ≤ 2 by
      apply (norm_add_le _ _).trans; rw [norm_one]; linarith)
  have hLB : (L : ℝ) ≤ (16^(n+1))^(r+1) := by
    rw [← pow_mul]
    exact_mod_cast hB
  have hb : (L : ℝ) * (3 * (2^(r+r) * (2^n)^(r+1))) ≤ D^(r+1) := by
    dsimp [D]
    rw [mul_pow _ _ (r+1), mul_pow _ (3 : ℝ), mul_pow (2^2 : ℝ), mul_assoc]
    have h3 : (3 : ℝ) ≤ 3^(r+1) := le_self_pow₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ)^(r+r) ≤ (2^2)^(r+1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  refine ⟨L*p,L*q,pol_integral hn h₁ hl hA ha false,pol_integral hn h₁ hl hA ha true,
    ?_,?_,?_⟩
  · rw [mul_left_comm B, ← mul_sub]
    exact mul_ne_zero (by exact_mod_cast hL.ne' : (L : ℂ) ≠ 0) h₂
  · have hR : p-z*q = eval z (R n r r 0 l) := by
      simp only [R,eval_comp,eval_sub,eval_mul,eval_X,eval_pow,hz,p,q]
    rw [mul_left_comm z,← mul_sub,hR,norm_mul,Complex.norm_natCast]
    calc
      _ ≤ L * (3 * (2^(r+r) * (2^n)^(r+1)) * ‖z-1‖^(2*r)) :=
        mul_le_mul_of_nonneg_left (R_norm hn h₁ hz1) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  · have hq : ‖q‖ ≤ 2^(r+r) * (2^n)^(r+1) := by
      dsimp only [q,Q]
      rw [← hz]
      exact pol_norm hn h₁ true ht2
    rw [norm_mul,Complex.norm_natCast]
    refine le_trans ?_ hb
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [norm_nonneg q]

end
end FixedPower

theorem H2_holds : H2 := by
  intro d n hd hn ho
  obtain ⟨D,hD,hap⟩ := FixedPower.approximation_exists n hn
  exact FixedPower.points_finite hd hn ho hD hap

end OMA.R_oeis_a396869_R1

theorem OMA.solution : OMA.R_oeis_a396869_R1.H2 := OMA.R_oeis_a396869_R1.H2_holds
