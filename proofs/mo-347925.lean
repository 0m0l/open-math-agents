import OMAStatements.S_mo_347925

namespace MO347925

/-- The Coxeter matrix with all off-diagonal entries equal to eleven. -/
def cm : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j => if i = j then 1 else 11
  isSymm := by ext i j; simp [eq_comm]
  diagonal := by simp
  off_diagonal := by intro i j h; simp [h]

lemma cm_ne {i j : Fin 3} (h : i ≠ j) : cm i j = 11 := by
  change (if i = j then 1 else 11) = 11
  simp [h]

section Tits

variable {W : Type} [Group W] (cs : CoxeterSystem cm W)

/-- Alternating product of simple reflections, `k` letters, starting with `i`. -/
def alt : Fin 3 → Fin 3 → ℕ → W
  | _, _, 0 => 1
  | i, j, k + 1 => cs.simple i * alt j i k

@[simp] lemma alt_zero (i j : Fin 3) : alt cs i j 0 = 1 := by simp [alt]

lemma alt_succ (i j : Fin 3) (k : ℕ) : alt cs i j (k + 1) = cs.simple i * alt cs j i k := by
  rw [alt]

lemma alt_one (i j : Fin 3) : alt cs i j 1 = cs.simple i := by
  rw [alt_succ, alt_zero, mul_one]

lemma alt_add (m n : ℕ) : ∀ i j : Fin 3,
    alt cs i j (m + n) = alt cs i j m * (if Even m then alt cs i j n else alt cs j i n) := by
  induction m with
  | zero => intro i j; simp
  | succ m ih =>
    intro i j
    rw [show m + 1 + n = (m + n) + 1 by ring, alt_succ, ih j i, alt_succ, mul_assoc]
    by_cases h : Even m
    · simp [h, Nat.even_add_one]
    · simp [h, Nat.even_add_one]

lemma alt_two_mul (n : ℕ) (i j : Fin 3) :
    alt cs i j (2 * n) = (cs.simple i * cs.simple j) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, alt_succ, alt_succ, ih, pow_succ', mul_assoc]

lemma alt_braid {i j : Fin 3} (hij : i ≠ j) : alt cs i j 11 = alt cs j i 11 := by
  have h0 : (alt cs i j 11)⁻¹ = alt cs i j 11 := by
    have h1 : alt cs i j 11 = (cs.simple i * cs.simple j) ^ 5 * cs.simple i := by
      rw [show 11 = 2 * 5 + 1 by norm_num, alt_add, alt_two_mul]
      simp [alt_succ, show Even (2 * 5) from ⟨5, by norm_num⟩]
    have h2 : alt cs i j 11 = cs.simple i * (cs.simple j * cs.simple i) ^ 5 := by
      rw [show 11 = 2 * 5 + 1 by norm_num, alt_succ, alt_two_mul]
    conv_lhs => rw [h1]
    rw [h2, mul_inv_rev, ← inv_pow, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have h22 : alt cs i j 11 * alt cs j i 11 = 1 := by
    have h4 : (cs.simple i * cs.simple j) ^ 11 = 1 := by
      have := cs.simple_mul_simple_pow i j
      rwa [cm_ne hij] at this
    have h5 := alt_add cs 11 11 i j
    rw [if_neg (by decide)] at h5
    rw [← h5, show 11 + 11 = 2 * 11 by norm_num, alt_two_mul, h4]
  rw [← h0]
  exact inv_eq_of_mul_eq_one_right h22

lemma length_alt_le (k : ℕ) : ∀ i j : Fin 3, cs.length (alt cs i j k) ≤ k := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    rw [alt_succ]
    have h1 := cs.length_mul_le (cs.simple i) (alt cs j i k)
    have h2 := ih j i
    rw [cs.length_simple] at h1
    omega

variable {X : Type*} [MulAction W X] (f : Fin 3 → X → ℝ)

/-- The transformation rules of the wall functions. -/
def WallRule : Prop :=
  (∀ i x, f i (cs.simple i • x) = - f i x) ∧
  ∀ i j x, i ≠ j → f j (cs.simple i • x) = f j x + 2 * Real.cos (Real.pi / 11) * f i x

variable {f}

lemma wall_alt (hf : WallRule cs f) (y : X) : ∀ (k : ℕ) (i j : Fin 3), i ≠ j →
    Real.sin (Real.pi / 11) * f i (alt cs j i k • y) =
      (if Even k then Real.sin ((k + 1) * (Real.pi / 11)) else Real.sin (k * (Real.pi / 11))) *
        f i y +
      (if Even k then Real.sin (k * (Real.pi / 11)) else Real.sin ((k + 1) * (Real.pi / 11))) *
        f j y := by
  have key : ∀ x : ℝ, Real.sin ((x + 1 + 1) * (Real.pi / 11)) =
      2 * Real.cos (Real.pi / 11) * Real.sin ((x + 1) * (Real.pi / 11)) -
        Real.sin (x * (Real.pi / 11)) := by
    intro x
    have e1 : (x + 1 + 1) * (Real.pi / 11) = (x + 1) * (Real.pi / 11) + Real.pi / 11 := by ring
    have e2 : x * (Real.pi / 11) = (x + 1) * (Real.pi / 11) - Real.pi / 11 := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro i j hij; simp
  | one =>
    intro i j hij
    rw [alt_one, hf.2 j i y hij.symm]
    have := key 0
    simp only [zero_add, zero_mul, Real.sin_zero, one_mul, sub_zero] at this
    simp only [Nat.not_even_one, if_false, Nat.cast_one, one_mul]
    rw [this]
    ring
  | more k ih1 ih2 =>
    intro i j hij
    have h1 := ih2 j i hij.symm
    have h2 := ih1 i j hij
    rw [alt_succ, mul_smul, hf.2 j i _ hij.symm]
    have h3 : f i (alt cs i j (k + 1) • y) = - f i (alt cs j i k • y) := by
      rw [alt_succ, mul_smul, hf.1]
    rw [h3]
    have k1 := key k
    have k2 := key (k + 1)
    push_cast at h1 h2 ⊢
    have h4 : Real.sin (Real.pi / 11) * (-f i (alt cs j i k • y) +
        2 * Real.cos (Real.pi / 11) * f j (alt cs i j (k + 1) • y)) =
        - (Real.sin (Real.pi / 11) * f i (alt cs j i k • y)) + 2 * Real.cos (Real.pi / 11) *
          (Real.sin (Real.pi / 11) * f j (alt cs i j (k + 1) • y)) := by ring
    rw [h4, h1, h2]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hk2 : Even (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 by ring, Nat.even_add_one]; exact hk1
      simp only [hk, hk1, hk2, if_true, if_false]
      rw [show ((k : ℝ) + 2 + 1) = k + 1 + 1 + 1 by ring, show ((k : ℝ) + 2) = k + 1 + 1 by ring,
        k2, k1]
      ring
    · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      have hk2 : ¬ Even (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 by ring, Nat.even_add_one]; simpa using hk1
      simp only [hk, hk1, hk2, if_true, if_false]
      rw [show ((k : ℝ) + 2 + 1) = k + 1 + 1 + 1 by ring, show ((k : ℝ) + 2) = k + 1 + 1 by ring,
        k2, k1]
      ring

lemma sin_pi_div_pos : 0 < Real.sin (Real.pi / 11) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma sin_mul_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 11) : 0 ≤ Real.sin (x * (Real.pi / 11)) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  have := Real.pi_pos
  calc x * (Real.pi / 11) ≤ 11 * (Real.pi / 11) := by gcongr
    _ = Real.pi := by ring

lemma wall_alt_nonneg (hf : WallRule cs f) (y : X) {k : ℕ} (hk : k ≤ 10) {i j : Fin 3}
    (hij : i ≠ j) (hi : 0 ≤ f i y) (hj : 0 ≤ f j y) : 0 ≤ f i (alt cs j i k • y) := by
  have h := wall_alt cs hf y k i j hij
  have hs := sin_pi_div_pos
  have hk' : (k : ℝ) ≤ 10 := by exact_mod_cast hk
  have h1 : 0 ≤ Real.sin (((k : ℝ) + 1) * (Real.pi / 11)) :=
    sin_mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ Real.sin ((k : ℝ) * (Real.pi / 11)) :=
    sin_mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ Real.sin (Real.pi / 11) * f i (alt cs j i k • y) := by
    rw [h]
    split_ifs <;> positivity
  exact nonneg_of_mul_nonneg_right h3 hs

theorem tits (hf : WallRule cs f) {x : X} (hx : ∀ i, 0 ≤ f i x) : ∀ (n : ℕ) (w : W),
    cs.length w = n → ∀ i, cs.length w < cs.length (cs.simple i * w) → 0 ≤ f i (w • x) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw i hi
  by_cases hw1 : w = 1
  · simpa [hw1] using hx i
  obtain ⟨j, hj⟩ := cs.exists_leftDescent_of_ne_one hw1
  have hj' : cs.length (cs.simple j * w) < cs.length w := hj
  have hij : i ≠ j := by rintro rfl; omega
  have hj1 : cs.length w = 1 + cs.length (cs.simple j * w) := by
    rcases cs.length_simple_mul w j with h | h <;> omega
  let Q : ℕ → Prop := fun k => ∃ v, w = alt cs j i k * v ∧ cs.length w = k + cs.length v
  have Q1 : Q 1 := ⟨cs.simple j * w, by rw [alt_one, cs.simple_mul_simple_cancel_left], hj1⟩
  have hle : 1 ≤ cs.length w := by omega
  obtain ⟨v, hwv, hlv⟩ : Q (Nat.findGreatest Q (cs.length w)) := Nat.findGreatest_spec hle Q1
  have hk1 : 1 ≤ Nat.findGreatest Q (cs.length w) := Nat.le_findGreatest hle Q1
  have hkmax : ¬ Q (Nat.findGreatest Q (cs.length w) + 1) := by
    by_cases hc : Nat.findGreatest Q (cs.length w) + 1 ≤ cs.length w
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hc
    · rintro ⟨v', -, hv'⟩
      omega
  generalize Nat.findGreatest Q (cs.length w) = k at hwv hlv hk1 hkmax
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- next letter
  have hnext : ¬ cs.length (cs.simple (if Even (m + 1) then j else i) * v) < cs.length v := by
    intro hlt
    apply hkmax
    refine ⟨cs.simple (if Even (m + 1) then j else i) * v, ?_, ?_⟩
    · rw [alt_add cs (m + 1) 1, alt_one, alt_one, hwv]
      split_ifs <;> simp [mul_assoc]
    · rcases cs.length_simple_mul v (if Even (m + 1) then j else i) with h | h <;> omega
  have hlast : ¬ cs.length (cs.simple (if Even m then j else i) * v) < cs.length v := by
    intro hlt
    have h1 : w = alt cs j i m * (cs.simple (if Even m then j else i) * v) := by
      rw [hwv, alt_add cs m 1, alt_one, alt_one]
      split_ifs <;> simp [mul_assoc]
    have h2 := cs.length_mul_le (alt cs j i m) (cs.simple (if Even m then j else i) * v)
    rw [← h1] at h2
    have h3 := length_alt_le cs m j i
    omega
  have hiv : cs.length v < cs.length (cs.simple i * v) := by
    have hne := cs.length_simple_mul_ne v i
    by_cases h : Even m
    · have h' : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using h
      rw [if_neg h'] at hnext
      omega
    · rw [if_neg h] at hlast
      omega
  have hjv : cs.length v < cs.length (cs.simple j * v) := by
    have hne := cs.length_simple_mul_ne v j
    by_cases h : Even m
    · rw [if_pos h] at hlast
      omega
    · have h' : Even (m + 1) := by rw [Nat.even_add_one]; exact h
      rw [if_pos h'] at hnext
      omega
  have hk10 : m + 1 ≤ 10 := by
    by_contra hcon
    obtain ⟨n', hn'⟩ : ∃ n', m + 1 = 11 + n' := ⟨m + 1 - 11, by omega⟩
    rw [hn', alt_add, if_neg (by decide), alt_braid cs hij.symm, alt_succ] at hwv
    have h1 : cs.simple i * w = alt cs j i 10 * (alt cs i j n' * v) := by
      rw [hwv]
      simp [mul_assoc]
    have h2 := cs.length_mul_le (alt cs j i 10) (alt cs i j n' * v)
    have h3 := cs.length_mul_le (alt cs i j n') v
    have h4 := length_alt_le cs 10 j i
    have h5 := length_alt_le cs n' i j
    rw [← h1] at h2
    omega
  have e1 := ih (cs.length v) (by omega) v rfl i hiv
  have e2 := ih (cs.length v) (by omega) v rfl j hjv
  rw [hwv, mul_smul]
  exact wall_alt_nonneg cs hf (v • x) hk10 hij e1 e2

end Tits

end MO347925

namespace MO347925

section Tits2

variable {W : Type} [Group W] (cs : CoxeterSystem cm W)
variable {X : Type*} [MulAction W X] {f : Fin 3 → X → ℝ}

lemma exists_wall_nonpos (hf : WallRule cs f) {x : X} (hx : ∀ i, 0 ≤ f i x) {w : W}
    (hw : w ≠ 1) : ∃ i, cs.length (cs.simple i * w) < cs.length w ∧ f i (w • x) ≤ 0 := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  have hi' : cs.length (cs.simple i * w) < cs.length w := hi
  refine ⟨i, hi', ?_⟩
  have h1 := tits cs hf hx _ (cs.simple i * w) rfl i
    (by rw [cs.simple_mul_simple_cancel_left]; exact hi')
  rw [mul_smul, hf.1] at h1
  linarith

lemma stabilizer_mem_closure (hf : WallRule cs f) {x : X} (hx : ∀ i, 0 ≤ f i x)
    (hfix : ∀ i, f i x = 0 → cs.simple i • x = x) : ∀ (n : ℕ) (w : W),
    cs.length w = n → w • x = x →
      w ∈ Subgroup.closure (cs.simple '' {i | f i x = 0}) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hwx
  by_cases hw1 : w = 1
  · rw [hw1]; exact Subgroup.one_mem _
  obtain ⟨i, hi, hi2⟩ := exists_wall_nonpos cs hf hx hw1
  rw [hwx] at hi2
  have h0 : f i x = 0 := le_antisymm hi2 (hx i)
  have h1 := ih _ (hw ▸ hi) (cs.simple i * w) rfl (by rw [mul_smul, hwx, hfix i h0])
  have h2 : w = cs.simple i * (cs.simple i * w) := by simp
  rw [h2]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, h0, rfl⟩) h1

/-- Elements of a rank two parabolic subgroup. -/
lemma mem_closure_pair {i j : Fin 3} {w : W}
    (hw : w ∈ Subgroup.closure ({cs.simple i, cs.simple j} : Set W)) :
    ∃ k : ℤ, w = (cs.simple i * cs.simple j) ^ k ∨
      w = (cs.simple i * cs.simple j) ^ k * cs.simple i := by
  have hc : ∀ k : ℤ, cs.simple i * (cs.simple i * cs.simple j) ^ k =
      (cs.simple i * cs.simple j) ^ (-k) * cs.simple i := by
    intro k
    have h1 : cs.simple i * (cs.simple i * cs.simple j) ^ k * (cs.simple i)⁻¹ =
        (cs.simple i * cs.simple j) ^ (-k) := by
      rw [← conj_zpow, zpow_neg, ← inv_zpow]
      congr 1
      simp
    rw [← h1]
    simp
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0, Or.inr (by simp)⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨-1, Or.inr ?_⟩
      simp
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨l, rfl | rfl⟩ := hy
    · exact ⟨k + l, Or.inl (by rw [zpow_add])⟩
    · exact ⟨k + l, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨k + -l, Or.inr (by rw [mul_assoc, hc, zpow_add, mul_assoc])⟩
    · refine ⟨k + -l, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc (cs.simple i), hc, zpow_add, mul_assoc]
      simp
  | inv x _ hx =>
    obtain ⟨k, rfl | rfl⟩ := hx
    · exact ⟨-k, Or.inl (by rw [zpow_neg])⟩
    · refine ⟨k, Or.inr ?_⟩
      rw [mul_inv_rev, cs.inv_simple, ← zpow_neg, hc, neg_neg]

/-- The homomorphism to the dihedral group. -/
def toDih : W →* DihedralGroup 11 :=
  cs.lift ⟨fun i => DihedralGroup.sr (i.val : ZMod 11), by
    intro i j
    by_cases h : i = j
    · subst h
      rw [cm.diagonal, pow_one, DihedralGroup.sr_mul_sr, sub_self]
      rfl
    · rw [cm_ne h, DihedralGroup.sr_mul_sr, DihedralGroup.r_pow]
      have : ((11 : ℕ) : ZMod 11) = 0 := by decide
      rw [this, mul_zero]
      rfl⟩

lemma toDih_simple (i : Fin 3) : toDih cs (cs.simple i) = DihedralGroup.sr (i.val : ZMod 11) :=
  cs.lift_apply_simple _ i

/-- The dihedral homomorphism is injective on rank two parabolic subgroups. -/
lemma toDih_eq_one {i j : Fin 3} (hij : i ≠ j) {w : W}
    (hw : w ∈ Subgroup.closure ({cs.simple i, cs.simple j} : Set W)) (h1 : toDih cs w = 1) :
    w = 1 := by
  obtain ⟨k, rfl | rfl⟩ := mem_closure_pair cs hw
  · rw [map_zpow, map_mul, toDih_simple, toDih_simple, DihedralGroup.sr_mul_sr,
      DihedralGroup.r_zpow, DihedralGroup.one_def] at h1
    have h2 : ((j.val : ZMod 11) - (i.val : ZMod 11)) * (k : ZMod 11) = 0 := by
      injection h1
    have h3 : ((j.val : ZMod 11) - (i.val : ZMod 11)) ≠ 0 := by
      clear h1 h2 hw
      revert hij
      revert i j
      decide
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h4 : (k : ZMod 11) = 0 := (mul_eq_zero.mp h2).resolve_left h3
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    obtain ⟨m, rfl⟩ := h4
    have h5 : (cs.simple i * cs.simple j) ^ 11 = 1 := by
      have := cs.simple_mul_simple_pow i j
      rwa [cm_ne hij] at this
    rw [zpow_mul]
    have h6 : (cs.simple i * cs.simple j) ^ ((11 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, h5]
    rw [h6, one_zpow]
  · exfalso
    rw [map_mul, map_zpow, map_mul, toDih_simple, toDih_simple, DihedralGroup.sr_mul_sr,
      DihedralGroup.r_zpow, DihedralGroup.r_mul_sr, DihedralGroup.one_def] at h1
    injection h1

/-- Freeness: an element of the kernel of the dihedral homomorphism fixing a point of the chamber
is trivial. -/
lemma free_on_chamber (hf : WallRule cs f) {x : X} (hx : ∀ i, 0 ≤ f i x)
    (hfix : ∀ i, f i x = 0 → cs.simple i • x = x) (hpos : ∃ i, f i x ≠ 0) {w : W}
    (hw : w • x = x) (h1 : toDih cs w = 1) : w = 1 := by
  obtain ⟨l, hl⟩ := hpos
  obtain ⟨i, j, hij, hli, hlj, hall⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      ∀ m, m ≠ l → m = i ∨ m = j := by
    clear hl
    revert l
    decide
  have h2 := stabilizer_mem_closure cs hf hx hfix _ w rfl hw
  refine toDih_eq_one cs hij ?_ h1
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨m, hm, rfl⟩
  have hm' : m ≠ l := by rintro rfl; exact hl hm
  rcases hall m hm' with rfl | rfl <;> simp

end Tits2

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups

section WallGeom

/-- The wall function attached to a trace zero matrix. -/
noncomputable def wallF (a b c : ℝ) (z : ℍ) : ℝ :=
  (b + 2 * a * z.re - c * (z.re ^ 2 + z.im ^ 2)) / z.im

/-- The reflection with matrix entries `a, b, c, -a`. -/
noncomputable def refl (a b c : ℝ) (h : a ^ 2 + b * c = 1) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, -a] (by
    rw [Matrix.det_fin_two_of]
    intro h1
    nlinarith)

variable {a b c : ℝ} (h : a ^ 2 + b * c = 1)

lemma refl_val : (refl a b c h).val = !![a, b; c, -a] := rfl

lemma refl_det : (refl a b c h).det.val = -1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, refl_val, Matrix.det_fin_two_of]
  linarith

lemma refl_normSq_denom (z : ℍ) :
    Complex.normSq (denom (refl a b c h) z) = (c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2 := by
  simp only [denom, refl_val, Complex.normSq_apply]
  simp
  ring

include h in
lemma refl_denom_pos (z : ℍ) : 0 < (c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2 := by
  rw [← refl_normSq_denom h]
  exact normSq_denom_pos _ z.im_ne_zero

lemma refl_im (z : ℍ) : (refl a b c h • z).im =
    z.im / ((c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2) := by
  rw [im_smul_eq_div_normSq, refl_det, refl_normSq_denom]
  simp

lemma refl_re (z : ℍ) : (refl a b c h • z).re =
    ((a * z.re + b) * (c * z.re - a) + a * c * z.im ^ 2) /
      ((c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2) := by
  rw [re_smul, Complex.div_re, refl_normSq_denom, ← add_div]
  congr 1
  simp only [num, denom, refl_val]
  simp
  ring

lemma wallF_refl (a' b' c' : ℝ) (z : ℍ) : wallF a' b' c' (refl a b c h • z) =
    wallF a' b' c' z - (2 * a * a' + b * c' + c * b') * wallF a b c z := by
  have h1 := refl_denom_pos h z
  have h2 := z.im_pos
  have h4 := h2.ne'
  have key : ((a * z.re + b) * (c * z.re - a) + a * c * z.im ^ 2) ^ 2 + z.im ^ 2 =
      ((a * z.re + b) ^ 2 + a ^ 2 * z.im ^ 2) * ((c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2) := by
    linear_combination (-(z.im ^ 2) * (a ^ 2 + b * c + 1)) * h
  have e : wallF a' b' c' (refl a b c h • z) =
      (b' * ((c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2) +
        2 * a' * ((a * z.re + b) * (c * z.re - a) + a * c * z.im ^ 2) -
        c' * ((a * z.re + b) ^ 2 + a ^ 2 * z.im ^ 2)) / z.im := by
    unfold wallF
    rw [refl_im, refl_re]
    generalize (c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2 = D at h1 key ⊢
    have h3 := h1.ne'
    rw [div_pow, div_pow, ← add_div, key]
    field_simp
  rw [e]
  unfold wallF
  rw [div_eq_iff h4, sub_mul, div_mul_cancel₀ _ h4, mul_assoc (2 * a * a' + b * c' + c * b'),
    div_mul_cancel₀ _ h4]
  linear_combination (b' + 2 * a' * z.re - c' * (z.re ^ 2 + z.im ^ 2)) * h

lemma refl_smul_eq_self (z : ℍ) (hz : wallF a b c z = 0) : refl a b c h • z = z := by
  have h1 := refl_denom_pos h z
  have h2 := z.im_pos
  unfold wallF at hz
  rw [div_eq_zero_iff, or_iff_left h2.ne'] at hz
  have hD : (c * z.re - a) ^ 2 + c ^ 2 * z.im ^ 2 = 1 := by
    linear_combination h - c * hz
  apply UpperHalfPlane.ext_iff.mpr
  apply Complex.ext
  · change (refl a b c h • z).re = z.re
    rw [refl_re, hD, div_one]
    linear_combination z.re * h - a * hz
  · change (refl a b c h • z).im = z.im
    rw [refl_im, hD, div_one]

lemma refl_isometry (z w : ℍ) : dist (refl a b c h • z) (refl a b c h • w) = dist z w := by
  have h0 : Matrix.det !![-a, b; -c, -a] = 1 := by
    rw [Matrix.det_fin_two_of]; linarith
  let M : SL(2, ℝ) := ⟨!![-a, b; -c, -a], h0⟩
  have hM : (M : GL (Fin 2) ℝ).val = !![-a, b; -c, -a] := rfl
  have h1 : refl a b c h = (M : GL (Fin 2) ℝ) * J := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_mul, hM, refl_val, val_J]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ∀ (g : SL(2, ℝ)) (u v : ℍ),
      dist ((g : GL (Fin 2) ℝ) • u) ((g : GL (Fin 2) ℝ) • v) = dist u v := by
    intro g u v
    exact dist_smul g u v
  rw [h1, mul_smul, mul_smul, h2, UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
  have h3 : ∀ u : ℍ, (J • u).im = u.im := by
    intro u
    have := congrArg Complex.im (coe_J_smul u)
    simpa using this
  rw [h3, h3, coe_J_smul, coe_J_smul]
  congr 3
  rw [dist_neg_neg, Complex.dist_conj_conj]

lemma refl_mul_refl_sq {a' b' c' : ℝ} (h' : a' ^ 2 + b' * c' = 1) :
    (refl a b c h * refl a' b' c' h').val ^ 2 =
      (2 * a * a' + b * c' + c * b') • (refl a b c h * refl a' b' c' h').val - 1 := by
  rw [Matrix.GeneralLinearGroup.coe_mul, refl_val, refl_val, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(a' ^ 2 + b' * c')) * h - h'
  · ring
  · ring
  · linear_combination (-(a' ^ 2 + b' * c')) * h - h'

end WallGeom

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups

section Constants

/-- The cosine of the angle of the chamber. -/
noncomputable def cc : ℝ := Real.cos (Real.pi / 11)
noncomputable def hh : ℝ := √((2 * cc - 1) / 3)
noncomputable def rr : ℝ := √((2 * cc + 2) / 3)

lemma cc_gt : 1 / 2 < cc := by
  rw [cc, ← Real.cos_pi_div_three]
  have := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

lemma cc_lt : cc < 1 := by
  rw [cc, ← Real.cos_zero]
  have := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)

lemma hh_sq : hh ^ 2 = (2 * cc - 1) / 3 := by
  rw [hh, Real.sq_sqrt]
  have := cc_gt
  linarith

lemma rr_sq : rr ^ 2 = (2 * cc + 2) / 3 := by
  rw [rr, Real.sq_sqrt]
  have := cc_gt
  linarith

lemma hh_pos : 0 < hh := by
  rw [hh, Real.sqrt_pos]
  have := cc_gt
  linarith

lemma sq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

noncomputable def Ra : Fin 3 → ℝ := ![rr, -rr / 2, -rr / 2]
noncomputable def Re : Fin 3 → ℝ := ![0, rr * √3 / 2, -(rr * √3 / 2)]
noncomputable def Rb (i : Fin 3) : ℝ := Re i + hh
noncomputable def Rc (i : Fin 3) : ℝ := Re i - hh

lemma R_rel (i : Fin 3) : Ra i ^ 2 + Rb i * Rc i = 1 := by
  have h1 := hh_sq
  have h2 := rr_sq
  have h3 := sq3
  fin_cases i <;> simp only [Ra, Rb, Rc, Re] <;> simp
  · linear_combination h2 - h1
  · linear_combination h2 - h1 + rr ^ 2 / 4 * h3
  · linear_combination h2 - h1 + rr ^ 2 / 4 * h3

lemma R_rel2 {i j : Fin 3} (hij : i ≠ j) :
    2 * Ra i * Ra j + Rb i * Rc j + Rc i * Rb j = -(2 * cc) := by
  have h1 := hh_sq
  have h2 := rr_sq
  have h3 := sq3
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals simp only [Ra, Rb, Rc, Re]; simp
  · linear_combination -h2 - 2 * h1
  · linear_combination -h2 - 2 * h1
  · linear_combination -h2 - 2 * h1
  · linear_combination -h2 - 2 * h1 - rr ^ 2 / 2 * h3
  · linear_combination -h2 - 2 * h1
  · linear_combination -h2 - 2 * h1 - rr ^ 2 / 2 * h3

lemma pow_eq_of_sq {A : Type*} [Ring A] [Algebra ℝ A] (N : A) (φ : ℝ)
    (hN : N ^ 2 = (2 * Real.cos φ) • N - 1) (n : ℕ) :
    Real.sin φ • N ^ (n + 1) = Real.sin ((n + 1) * φ) • N - Real.sin (n * φ) • (1 : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : Real.sin φ • N ^ (n + 1 + 1) = (Real.sin φ • N ^ (n + 1)) * N := by
      rw [pow_succ, smul_mul_assoc]
    rw [e1, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, ← pow_two, hN, one_mul]
    have e2 : Real.sin (((n + 1 : ℕ) + 1 : ℝ) * φ) =
        2 * Real.cos φ * Real.sin ((n + 1) * φ) - Real.sin (n * φ) := by
      have a1 : (((n + 1 : ℕ) + 1 : ℝ) * φ) = (n + 1) * φ + φ := by push_cast; ring
      have a2 : (n * φ : ℝ) = (n + 1) * φ - φ := by ring
      rw [a1, a2, Real.sin_add, Real.sin_sub]
      ring
    rw [e2]
    push_cast
    module

lemma pow_eleven_of_sq {A : Type*} [Ring A] [Algebra ℝ A] (N : A)
    (hN : N ^ 2 = (-(2 * cc)) • N - 1) : N ^ 11 = 1 := by
  have hN' : N ^ 2 = (2 * Real.cos (Real.pi - Real.pi / 11)) • N - 1 := by
    rw [hN, Real.cos_pi_sub, cc]
    congr 2
    ring
  have h1 := pow_eq_of_sq N _ hN' 10
  have h2 : Real.sin (((10 : ℕ) + 1 : ℝ) * (Real.pi - Real.pi / 11)) = 0 := by
    have : (((10 : ℕ) + 1 : ℝ) * (Real.pi - Real.pi / 11)) = (10 : ℕ) * Real.pi := by
      push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  have h3 : Real.sin (((10 : ℕ) : ℝ) * (Real.pi - Real.pi / 11)) =
      - Real.sin (Real.pi - Real.pi / 11) := by
    have e : (((10 : ℕ) : ℝ) * (Real.pi - Real.pi / 11)) =
      (10 : ℕ) * Real.pi - (Real.pi - Real.pi / 11) := by push_cast; ring
    rw [e, Real.sin_nat_mul_pi_sub]
    norm_num
  rw [h2, h3, zero_smul, zero_sub, _root_.neg_smul, neg_neg] at h1
  have h4 : Real.sin (Real.pi - Real.pi / 11) ≠ 0 := by
    rw [Real.sin_pi_sub]
    exact (sin_pi_div_pos).ne'
  exact smul_right_injective A h4 h1

end Constants

section GroupW

/-- The triangle reflection group. -/
def W : Type := cm.Group

instance : Group W := inferInstanceAs (Group cm.Group)

/-- The Coxeter system of the triangle reflection group. -/
def csW : CoxeterSystem cm W := cm.toCoxeterSystem

/-- The representation of the reflection group. -/
noncomputable def toGLW : W →* GL (Fin 2) ℝ :=
  csW.lift ⟨fun i => refl (Ra i) (Rb i) (Rc i) (R_rel i), by
    intro i j
    have h := refl_mul_refl_sq (R_rel i) (R_rel j)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    by_cases hij : i = j
    · subst hij
      rw [cm.diagonal, pow_one, Matrix.GeneralLinearGroup.coe_mul, refl_val]
      have hr := R_rel i
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linarith
      · ring
      · ring
      · linarith
    · rw [cm_ne hij]
      apply pow_eleven_of_sq
      rw [h, R_rel2 hij]⟩

lemma toGLW_simple (i : Fin 3) :
    toGLW (csW.simple i) = refl (Ra i) (Rb i) (Rc i) (R_rel i) :=
  csW.lift_apply_simple _ i

noncomputable instance : MulAction W ℍ := MulAction.compHom ℍ toGLW

lemma W_smul_def (w : W) (z : ℍ) : w • z = toGLW w • z := rfl

/-- The wall functions of the chamber. -/
noncomputable def ff (i : Fin 3) (z : ℍ) : ℝ := wallF (Ra i) (Rb i) (Rc i) z

lemma ff_rule : WallRule csW ff := by
  constructor
  · intro i z
    rw [W_smul_def, toGLW_simple, ff, wallF_refl, ff]
    have := R_rel i
    linear_combination (-2 * wallF (Ra i) (Rb i) (Rc i) z) * this
  · intro i j z hij
    rw [W_smul_def, toGLW_simple, ff, wallF_refl, R_rel2 hij, ff, ff, cc]
    ring

lemma ff_fix (i : Fin 3) (z : ℍ) (hz : ff i z = 0) : csW.simple i • z = z := by
  rw [W_smul_def, toGLW_simple]
  exact refl_smul_eq_self _ z hz

lemma W_isometry (w : W) (z z' : ℍ) : dist (w • z) (w • z') = dist z z' := by
  revert z z'
  refine csW.simple_induction_left (p := fun w => ∀ z z' : ℍ, dist (w • z) (w • z') = dist z z')
    w ?_ ?_
  · intro z z'
    rw [one_smul, one_smul]
  · intro w i ih z z'
    rw [mul_smul, mul_smul, W_smul_def (csW.simple i), W_smul_def (csW.simple i), toGLW_simple,
      refl_isometry, ih]

instance : ContinuousConstSMul W ℍ where
  continuous_const_smul w := by
    change Continuous fun z : ℍ => toGLW w • z
    exact continuous_const_smul _

end GroupW

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups

section Chamber

/-- The hyperbolic cosine of the distance to the base point. -/
noncomputable def tt (z : ℍ) : ℝ := (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)

lemma tt_eq (z : ℍ) : tt z = Real.cosh (dist z I) := by
  rw [cosh_dist', tt]
  simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]

lemma sum_ff (z : ℍ) : ff 0 z + ff 1 z + ff 2 z = 6 * hh * tt z := by
  have h := z.im_pos.ne'
  simp only [ff, wallF, tt, Ra, Rb, Rc, Re]
  simp
  field_simp
  ring

lemma sum_ff_sq (z : ℍ) :
    ff 0 z ^ 2 + ff 1 z ^ 2 + ff 2 z ^ 2 = 12 * cc * tt z ^ 2 - 4 * (cc + 1) := by
  have h := z.im_pos.ne'
  have h1 := hh_sq
  have h2 := rr_sq
  have h3 := sq3
  have e0 : ff 0 z = (hh * (1 + z.re ^ 2 + z.im ^ 2) + 2 * rr * z.re) / z.im := by
    simp only [ff, wallF, Ra, Rb, Rc, Re]
    simp
    ring
  have e1 : ff 1 z = (hh * (1 + z.re ^ 2 + z.im ^ 2) +
      rr * √3 / 2 * (1 - z.re ^ 2 - z.im ^ 2) - rr * z.re) / z.im := by
    simp only [ff, wallF, Ra, Rb, Rc, Re]
    simp
    ring
  have e2 : ff 2 z = (hh * (1 + z.re ^ 2 + z.im ^ 2) -
      rr * √3 / 2 * (1 - z.re ^ 2 - z.im ^ 2) - rr * z.re) / z.im := by
    simp only [ff, wallF, Ra, Rb, Rc, Re]
    simp
    ring
  have e3 : 12 * cc * tt z ^ 2 - 4 * (cc + 1) =
      (3 * cc * (1 + z.re ^ 2 + z.im ^ 2) ^ 2 - 4 * (cc + 1) * z.im ^ 2) / z.im ^ 2 := by
    rw [tt]
    field_simp
    ring
  rw [e0, e1, e2, e3, div_pow, div_pow, div_pow, ← add_div, ← add_div]
  congr 1
  linear_combination 3 * (1 + z.re ^ 2 + z.im ^ 2) ^ 2 * h1 +
    (6 * z.re ^ 2 + √3 ^ 2 / 2 * (1 - z.re ^ 2 - z.im ^ 2) ^ 2) * h2 +
    (cc + 1) / 3 * (1 - z.re ^ 2 - z.im ^ 2) ^ 2 * h3

lemma tt_pos (z : ℍ) : 0 < tt z := by
  rw [tt_eq]; exact Real.cosh_pos _

lemma exists_ff_ne_zero (z : ℍ) : ∃ i, ff i z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h := sum_ff z
  rw [hcon 0, hcon 1, hcon 2] at h
  have h1 := hh_pos
  have h2 := tt_pos z
  have : 0 < 6 * hh * tt z := by positivity
  linarith

/-- The radius of a ball containing the chamber. -/
noncomputable def RR : ℝ := (cc + 1) / (3 * (1 - cc)) + 1

lemma chamber_bound {z : ℍ} (hz : ∀ i, 0 ≤ ff i z) : dist z I ≤ 2 * RR := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have hs := sum_ff z
  have hq := sum_ff_sq z
  have hc := cc_lt
  have hc' := cc_gt
  have h3 : ff 0 z ^ 2 + ff 1 z ^ 2 + ff 2 z ^ 2 ≤ (ff 0 z + ff 1 z + ff 2 z) ^ 2 := by
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  rw [hs, hq] at h3
  have h4 : (6 * hh * tt z) ^ 2 = 12 * (2 * cc - 1) * tt z ^ 2 := by
    linear_combination 36 * tt z ^ 2 * hh_sq
  rw [h4] at h3
  have h5 : tt z ^ 2 ≤ (cc + 1) / (3 * (1 - cc)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h6 : tt z ≤ RR := by
    have : 2 * tt z ≤ tt z ^ 2 + 1 := by nlinarith [sq_nonneg (tt z - 1)]
    have h7 : 1 ≤ tt z := by rw [tt_eq]; exact Real.one_le_cosh _
    rw [RR]
    linarith
  have h8 : Real.exp (dist z I) ≤ 2 * tt z := by
    rw [tt_eq, Real.cosh_eq]
    have := Real.exp_pos (-(dist z I))
    linarith
  have h9 := Real.add_one_le_exp (dist z I)
  linarith

lemma continuous_ff (i : Fin 3) : Continuous (ff i) := by
  unfold ff wallF
  refine Continuous.div ?_ UpperHalfPlane.continuous_im (fun z => z.im_pos.ne')
  have h1 := UpperHalfPlane.continuous_im
  have h2 := UpperHalfPlane.continuous_re
  fun_prop

lemma ff_I (i : Fin 3) : 0 < ff i I := by
  have h : ff i I = 2 * hh := by
    simp only [ff, wallF, Rb, Rc, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
    ring
  rw [h]
  have := hh_pos
  positivity

lemma exists_delta : ∃ δ > 0, ∀ w w' : W, dist (w • I) (w' • I) < δ → w = w' := by
  have ho : IsOpen {z : ℍ | ∀ i, 0 < ff i z} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_ff i)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho I ff_I
  refine ⟨δ, hδ, fun w w' hw => ?_⟩
  by_contra hne
  have h1 : w'⁻¹ * w ≠ 1 := by
    intro h
    exact hne (inv_mul_eq_one.mp h).symm
  obtain ⟨i, -, hi⟩ := exists_wall_nonpos csW ff_rule (fun i => (ff_I i).le) h1
  have h2 : dist ((w'⁻¹ * w) • I) I < δ := by
    have := W_isometry w'⁻¹ (w • I) (w' • I)
    rw [inv_smul_smul, ← mul_smul] at this
    rw [this]
    exact hw
  have h3 := hball (Metric.mem_ball.mpr h2) i
  linarith

lemma finite_orbit (R : ℝ) : {w : W | dist (w • I) I ≤ R}.Finite := by
  obtain ⟨δ, hδ, hsep⟩ := exists_delta
  have hc : IsCompact (Metric.closedBall I R : Set ℍ) := isCompact_closedBall _ _
  obtain ⟨t, -, htf, htc⟩ := hc.finite_cover_balls (half_pos hδ)
  have h1 : ∀ w : W, dist (w • I) I ≤ R → ∃ x ∈ t, dist (w • I) x < δ / 2 := by
    intro w hw
    have := htc (Metric.mem_closedBall.mpr hw)
    simpa using this
  choose! x hxt hx using h1
  refine Set.Finite.of_finite_image (f := x) (htf.subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact hxt w hw
  · intro w hw w' hw' hww
    apply hsep
    have e1 := hx w hw
    have e2 := hx w' hw'
    rw [← hww] at e2
    calc dist (w • I) (w' • I) ≤ dist (w • I) (x w) + dist (w' • I) (x w) :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add e1 e2
      _ = δ := by ring

lemma finite_orbit' (z : ℍ) (R : ℝ) : {w : W | dist (w • z) I ≤ R}.Finite := by
  refine (finite_orbit (dist z I + R)).subset ?_
  intro w hw
  have hw' : dist (w • z) I ≤ R := hw
  change dist (w • I) I ≤ dist z I + R
  calc dist (w • I) I ≤ dist (w • I) (w • z) + dist (w • z) I := dist_triangle _ _ _
    _ = dist z I + dist (w • z) I := by rw [W_isometry, dist_comm]
    _ ≤ _ := by linarith

lemma exists_mem_chamber (z : ℍ) : ∃ w : W, ∀ i, 0 ≤ ff i (w • z) := by
  have hf := finite_orbit' z (dist z I)
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (fun w : W => dist (w • z) I) hf
    ⟨1, by simp⟩
  have hmin' : ∀ w' : W, dist (w • z) I ≤ dist (w' • z) I := by
    intro w'
    by_cases h : dist (w' • z) I ≤ dist z I
    · exact hmin w' h
    · have : dist (w • z) I ≤ dist z I := hw
      linarith
  refine ⟨w, fun i => ?_⟩
  by_contra hneg
  push Not at hneg
  have h1 := hmin' (csW.simple i * w)
  rw [mul_smul] at h1
  have h2 : tt (w • z) ≤ tt (csW.simple i • w • z) := by
    rw [tt_eq, tt_eq, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    exact h1
  have h3 := sum_ff (w • z)
  have h4 := sum_ff (csW.simple i • w • z)
  have hhp := hh_pos
  have hc := cc_gt
  have h5 : ff 0 (csW.simple i • w • z) + ff 1 (csW.simple i • w • z) +
      ff 2 (csW.simple i • w • z) = ff 0 (w • z) + ff 1 (w • z) + ff 2 (w • z) +
        2 * (2 * cc - 1) * ff i (w • z) := by
    have r1 := ff_rule.1
    have r2 := ff_rule.2
    change ∀ i j x, i ≠ j → ff j (csW.simple i • x) = ff j x + 2 * cc * ff i x at r2
    fin_cases i
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [r1, r2 0 1 _ (by decide), r2 0 2 _ (by decide)]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [r1, r2 1 0 _ (by decide), r2 1 2 _ (by decide)]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [r1, r2 2 0 _ (by decide), r2 2 1 _ (by decide)]
      ring
  rw [h3, h4] at h5
  have h6 : 2 * (2 * cc - 1) * ff i (w • z) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hneg
  have h7 : 6 * hh * tt (w • z) ≤ 6 * hh * tt (csW.simple i • w • z) := by gcongr
  linarith

/-- The kernel of the dihedral homomorphism acts freely. -/
lemma W_free {w : W} (h1 : toDih csW w = 1) {z : ℍ} (hz : w • z = z) : w = 1 := by
  obtain ⟨v, hv⟩ := exists_mem_chamber z
  have h2 : v * w * v⁻¹ = 1 := by
    apply free_on_chamber csW ff_rule hv (fun i hi => ff_fix i _ hi) (exists_ff_ne_zero _)
    · rw [mul_smul, mul_smul, inv_smul_smul, hz]
    · rw [map_mul, map_mul, h1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  simpa using h2

/-- The action of the reflection group is properly discontinuous. -/
lemma W_pd {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {w : W | ((w • ·) '' K ∩ L).Nonempty}.Finite := by
  obtain ⟨R1, h1⟩ := hK.isBounded.subset_closedBall I
  obtain ⟨R2, h2⟩ := hL.isBounded.subset_closedBall I
  refine (finite_orbit (R1 + R2)).subset ?_
  rintro w ⟨_, ⟨k, hk, rfl⟩, hl⟩
  have e1 := Metric.mem_closedBall.mp (h1 hk)
  have e2 := Metric.mem_closedBall.mp (h2 hl)
  change dist (w • I) I ≤ R1 + R2
  calc dist (w • I) I ≤ dist (w • I) (w • k) + dist (w • k) I := dist_triangle _ _ _
    _ = dist k I + dist (w • k) I := by rw [W_isometry, dist_comm]
    _ ≤ _ := add_le_add e1 e2

end Chamber

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups

section GroupG

/-- The lattice: pairs of a reflection group element and a translation, with matching angles. -/
def GG : Subgroup (W × Multiplicative (ℤ × ℤ)) where
  carrier := {g | toDih csW g.1 = DihedralGroup.r ((Multiplicative.toAdd g.2).1 : ZMod 11)}
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Prod.fst_mul, map_mul, hg, hh, DihedralGroup.r_mul_r]
    simp
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_one, map_one, Prod.snd_one, toAdd_one, Prod.fst_zero,
      Int.cast_zero]
    rfl
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [Prod.fst_inv, map_inv, hg, DihedralGroup.inv_r]
    simp

/-- The fundamental group of the example. -/
def G : Type := GG

instance : Group G := inferInstanceAs (Group GG)

/-- The reflection group component. -/
def gw : G →* W := (MonoidHom.fst _ _).comp GG.subtype

/-- The translation components. -/
def gt : G →* Multiplicative (ℤ × ℤ) := (MonoidHom.snd _ _).comp GG.subtype

def ga (g : G) : ℤ := (Multiplicative.toAdd (gt g)).1
def gb (g : G) : ℤ := (Multiplicative.toAdd (gt g)).2

@[simp] lemma ga_one : ga 1 = 0 := by simp [ga]
@[simp] lemma gb_one : gb 1 = 0 := by simp [gb]
@[simp] lemma ga_mul (g h : G) : ga (g * h) = ga g + ga h := by simp [ga]
@[simp] lemma gb_mul (g h : G) : gb (g * h) = gb g + gb h := by simp [gb]

lemma toDih_gw (g : G) : toDih csW (gw g) = DihedralGroup.r (ga g : ZMod 11) := g.2

lemma G_ext {g h : G} (h1 : gw g = gw h) (h2 : ga g = ga h) (h3 : gb g = gb h) : g = h := by
  apply Subtype.ext
  apply Prod.ext
  · exact h1
  · exact Multiplicative.toAdd.injective (Prod.ext h2 h3)

/-- Constructor for elements of the lattice. -/
def mkG (w : W) (a b : ℤ) (h : toDih csW w = DihedralGroup.r (a : ZMod 11)) : G :=
  ⟨(w, Multiplicative.ofAdd (a, b)), h⟩

@[simp] lemma gw_mkG (w : W) (a b : ℤ) (h) : gw (mkG w a b h) = w := rfl
@[simp] lemma ga_mkG (w : W) (a b : ℤ) (h) : ga (mkG w a b h) = a := rfl
@[simp] lemma gb_mkG (w : W) (a b : ℤ) (h) : gb (mkG w a b h) = b := rfl

/-- The translation of a lattice element. -/
noncomputable def gc (g : G) : ℂ := (ga g : ℂ) + (gb g : ℂ) * Complex.I

lemma gc_one : gc 1 = 0 := by simp [gc]
lemma gc_mul (g h : G) : gc (g * h) = gc g + gc h := by simp [gc]; ring

lemma gc_re (g : G) : (gc g).re = ga g := by simp [gc]
lemma gc_im (g : G) : (gc g).im = gb g := by simp [gc]

/-- The universal cover. -/
abbrev E : Type := ℍ × ℂ

noncomputable instance : MulAction G E where
  smul g e := (gw g • e.1, e.2 + gc g)
  one_smul e := by
    change (gw 1 • e.1, e.2 + gc 1) = e
    rw [map_one, one_smul, gc_one, add_zero]
  mul_smul g h e := by
    change (gw (g * h) • e.1, e.2 + gc (g * h)) = (gw g • gw h • e.1, e.2 + gc h + gc g)
    rw [map_mul, mul_smul, gc_mul]
    congr 1
    ring

lemma G_smul_def (g : G) (e : E) : g • e = (gw g • e.1, e.2 + gc g) := rfl

instance : ContinuousConstSMul G E where
  continuous_const_smul g := by
    change Continuous fun e : E => (gw g • e.1, e.2 + gc g)
    exact ((continuous_const_smul (gw g)).comp continuous_fst).prodMk
      (continuous_snd.add continuous_const)

instance : IsCancelSMul G E := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro g e h
  rw [G_smul_def] at h
  have h1 : gw g • e.1 = e.1 := congrArg Prod.fst h
  have h2 : e.2 + gc g = e.2 := congrArg Prod.snd h
  have h3 : gc g = 0 := by simpa using h2
  have h4 : ga g = 0 := by
    have := gc_re g
    rw [h3] at this
    exact_mod_cast this.symm
  have h5 : gb g = 0 := by
    have := gc_im g
    rw [h3] at this
    exact_mod_cast this.symm
  have h6 : gw g = 1 := by
    refine W_free ?_ h1
    rw [toDih_gw, h4]
    simp
  exact G_ext (by rw [h6, map_one]) (by rw [h4, ga_one]) (by rw [h5, gb_one])

instance : ProperlyDiscontinuousSMul G E where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have hK1 := hK.image continuous_fst
    have hL1 := hL.image continuous_fst
    obtain ⟨R1, h1⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
    obtain ⟨R2, h2⟩ := (hL.image continuous_snd).isBounded.exists_norm_le
    have hW := W_pd hK1 hL1
    let N : ℤ := ⌈R1 + R2⌉
    have hfin : (({w : W | ((w • ·) '' (Prod.fst '' K) ∩ (Prod.fst '' L)).Nonempty} ×ˢ
      (Set.Icc (-N) N ×ˢ Set.Icc (-N) N)) : Set (W × ℤ × ℤ)).Finite :=
      hW.prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
    refine Set.Finite.of_finite_image (f := fun g : G => (gw g, ga g, gb g)) (hfin.subset ?_) ?_
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨_, ⟨k, hk, rfl⟩, hl⟩ := hg
      simp only [G_smul_def] at hl
      have e1 := h1 k.2 ⟨k, hk, rfl⟩
      have e2 := h2 _ ⟨_, hl, rfl⟩
      simp only at e2
      have e3 : ‖gc g‖ ≤ R1 + R2 := by
        calc ‖gc g‖ = ‖(k.2 + gc g) - k.2‖ := by congr 1; ring
          _ ≤ ‖k.2 + gc g‖ + ‖k.2‖ := norm_sub_le _ _
          _ ≤ R1 + R2 := by linarith
      have e4 : |(ga g : ℝ)| ≤ N := by
        rw [← gc_re]
        exact (Complex.abs_re_le_norm _).trans (e3.trans (Int.le_ceil _))
      have e5 : |(gb g : ℝ)| ≤ N := by
        rw [← gc_im]
        exact (Complex.abs_im_le_norm _).trans (e3.trans (Int.le_ceil _))
      rw [abs_le] at e4 e5
      refine ⟨⟨gw g • k.1, ⟨k.1, ⟨k, hk, rfl⟩, rfl⟩, ⟨_, hl, rfl⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast e4.1
      · exact_mod_cast e4.2
      · exact_mod_cast e5.1
      · exact_mod_cast e5.2
    · intro g _ h _ hgh
      simp only [Prod.mk.injEq] at hgh
      exact G_ext hgh.1 hgh.2.1 hgh.2.2

/-- The compact complex surface. -/
def MM : Type := Quotient (MulAction.orbitRel G E)

noncomputable instance : TopologicalSpace MM :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G E)))

/-- The covering projection. -/
noncomputable def pr : E → MM := Quotient.mk (MulAction.orbitRel G E)

lemma pr_cov : IsQuotientCoveringMap pr G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance : T2Space MM := inferInstanceAs (T2Space (Quotient (MulAction.orbitRel G E)))

instance : SecondCountableTopology MM :=
  ContinuousConstSMul.secondCountableTopology (Γ := G) (T := E)

instance : ConnectedSpace MM :=
  inferInstanceAs (ConnectedSpace (Quotient (MulAction.orbitRel G E)))

lemma pr_smul (g : G) (e : E) : pr (g • e) = pr e := pr_cov.map_smul g

lemma toDih_cases (w : W) : (∃ a : ZMod 11, toDih csW w = DihedralGroup.r a ∧
    (toGLW w).det.val = 1) ∨
    (∃ a : ZMod 11, toDih csW w = DihedralGroup.sr a ∧ (toGLW w).det.val = -1) := by
  refine csW.simple_induction_left (p := fun w => (∃ a : ZMod 11, toDih csW w = DihedralGroup.r a ∧
    (toGLW w).det.val = 1) ∨
    (∃ a : ZMod 11, toDih csW w = DihedralGroup.sr a ∧ (toGLW w).det.val = -1)) w ?_ ?_
  · left
    exact ⟨0, by rw [map_one]; rfl, by simp⟩
  · rintro w i (⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
    · right
      refine ⟨_, by rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_r], ?_⟩
      rw [map_mul, map_mul, Units.val_mul, h2, toGLW_simple, refl_det, mul_one]
    · left
      refine ⟨_, by rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_sr], ?_⟩
      rw [map_mul, map_mul, Units.val_mul, h2, toGLW_simple, refl_det]
      norm_num

lemma det_gw (g : G) : (toGLW (gw g)).det.val = 1 := by
  rcases toDih_cases (gw g) with ⟨a, -, h2⟩ | ⟨a, h1, -⟩
  · exact h2
  · rw [toDih_gw] at h1
    injection h1

/-- A radius for the fundamental domain. -/
noncomputable def RR' : ℝ := 2 * RR + dist (csW.simple 0 • I) I

lemma exists_rotation (z : ℍ) : ∃ (w : W) (a : ZMod 11), toDih csW w = DihedralGroup.r a ∧
    dist (w • z) I ≤ RR' := by
  obtain ⟨w, hw⟩ := exists_mem_chamber z
  have h1 := chamber_bound hw
  rcases toDih_cases w with ⟨a, ha, -⟩ | ⟨a, ha, -⟩
  · refine ⟨w, a, ha, ?_⟩
    have : 0 ≤ dist (csW.simple 0 • I) I := dist_nonneg
    rw [RR']
    linarith
  · refine ⟨csW.simple 0 * w, _, by rw [map_mul, ha, toDih_simple, DihedralGroup.sr_mul_sr], ?_⟩
    rw [mul_smul, RR']
    calc dist (csW.simple 0 • w • z) I ≤ dist (csW.simple 0 • w • z) (csW.simple 0 • I) +
          dist (csW.simple 0 • I) I := dist_triangle _ _ _
      _ ≤ _ := by rw [W_isometry]; linarith

instance : CompactSpace MM := by
  let K : Set E := (Metric.closedBall I RR') ×ˢ (Set.Icc 0 11 ×ℂ Set.Icc 0 1)
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).prod ?_
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hsurj : pr '' K = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro m
    obtain ⟨⟨z, ζ⟩, rfl⟩ := pr_cov.surjective m
    obtain ⟨w, a, ha, hw⟩ := exists_rotation z
    -- translation in the real direction
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, (a' : ZMod 11) = a ∧ 0 ≤ ζ.re + a' ∧ ζ.re + a' ≤ 11 := by
      let a0 : ℤ := a.val
      have h0 : (a0 : ZMod 11) = a := by
        simp [a0]
      refine ⟨a0 - 11 * ⌊(ζ.re + a0) / 11⌋, ?_, ?_, ?_⟩
      · push_cast
        rw [h0]
        have : (11 : ZMod 11) = 0 := by decide
        rw [this, zero_mul, sub_zero]
      · have := Int.floor_le ((ζ.re + a0) / 11)
        push_cast
        linarith
      · have := Int.lt_floor_add_one ((ζ.re + a0) / 11)
        push_cast
        linarith
    let g : G := mkG w a' (-⌊ζ.im⌋) (by rw [ha, ha'.1])
    refine ⟨g • (z, ζ), ?_, pr_smul g _⟩
    rw [G_smul_def]
    refine ⟨?_, ?_, ?_⟩
    · exact Metric.mem_closedBall.mpr hw
    · simp only [Set.mem_preimage, Complex.add_re, gc_re, Set.mem_Icc]
      exact ha'.2
    · simp only [Set.mem_preimage, Complex.add_im, gc_im, Set.mem_Icc]
      have h1 := Int.floor_le ζ.im
      have h2 := Int.lt_floor_add_one ζ.im
      have h3 : ((gb g : ℤ) : ℝ) = - (⌊ζ.im⌋ : ℝ) := by simp [g]
      rw [h3]
      constructor <;> linarith
  exact ⟨hsurj ▸ hK.image pr_cov.continuous⟩

end GroupG

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups Topology ContDiff

section Atlas

/-- Coordinates on the universal cover. -/
noncomputable def jj (e : E) : Fin 2 → ℂ := ![(e.1 : ℂ), e.2]

lemma jj_zero (e : E) : jj e 0 = (e.1 : ℂ) := rfl
lemma jj_one (e : E) : jj e 1 = e.2 := rfl

lemma jj_emb : Topology.IsOpenEmbedding jj := by
  have h1 : Topology.IsOpenEmbedding (Prod.map ((↑) : ℍ → ℂ) (id : ℂ → ℂ)) :=
    isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id
  exact (Homeomorph.finTwoArrow (X := ℂ)).symm.isOpenEmbedding.comp h1

noncomputable instance : Inhabited E := ⟨(I, 0)⟩

/-- The coordinates as a homeomorphism onto an open set. -/
noncomputable def JJ : OpenPartialHomeomorph E (Fin 2 → ℂ) := jj_emb.toOpenPartialHomeomorph jj

lemma JJ_apply (e : E) : JJ e = jj e := by
  rw [JJ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]

lemma JJ_symm (e : E) : JJ.symm (jj e) = e := by
  rw [JJ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

lemma JJ_target : JJ.target = Set.range jj := by
  rw [JJ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

lemma JJ_source : JJ.source = Set.univ := by
  rw [JJ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]

/-- Local inverses of the covering. -/
noncomputable def locH (e : E) : OpenPartialHomeomorph E MM :=
  (pr_cov.isCoveringMap.isLocalHomeomorph e).choose

lemma locH_mem (e : E) : e ∈ (locH e).source :=
  (pr_cov.isCoveringMap.isLocalHomeomorph e).choose_spec.1

lemma locH_eq (e x : E) : locH e x = pr x :=
  (congrFun (pr_cov.isCoveringMap.isLocalHomeomorph e).choose_spec.2 x).symm

/-- A point of the cover over each point. -/
noncomputable def lft (m : MM) : E := (pr_cov.surjective m).choose

lemma pr_lft (m : MM) : pr (lft m) = m := (pr_cov.surjective m).choose_spec

/-- The atlas. -/
noncomputable def At (m : MM) : OpenPartialHomeomorph MM (Fin 2 → ℂ) :=
  (locH (lft m)).symm.trans JJ

lemma At_source (m : MM) : (At m).source = (locH (lft m)).target := by
  rw [At, OpenPartialHomeomorph.trans_source, JJ_source]
  simp

lemma At_mem (m : MM) : m ∈ (At m).source := by
  rw [At_source]
  have h := (locH (lft m)).map_source (locH_mem (lft m))
  rwa [locH_eq, pr_lft] at h

lemma At_apply (m x : MM) : At m x = jj ((locH (lft m)).symm x) := by
  rw [At, OpenPartialHomeomorph.trans_apply, JJ_apply]

lemma At_symm (m : MM) (e : E) : (At m).symm (jj e) = pr e := by
  rw [At, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_apply,
    JJ_symm, OpenPartialHomeomorph.symm_symm, locH_eq]

lemma At_target {m : MM} {u : Fin 2 → ℂ} (hu : u ∈ (At m).target) : 0 < (u 0).im := by
  have h : u ∈ JJ.target := by
    rw [At, OpenPartialHomeomorph.trans_target] at hu
    exact hu.1
  rw [JJ_target] at h
  obtain ⟨e, rfl⟩ := h
  exact e.1.im_pos

/-- The action in coordinates. -/
noncomputable def TT (g : G) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![num (toGLW (gw g)) (u 0) / denom (toGLW (gw g)) (u 0), u 1 + gc g]

lemma jj_smul (g : G) (e : E) : jj (g • e) = TT g (jj e) := by
  have h : 0 < (toGLW (gw g)).det.val := by rw [det_gw]; norm_num
  funext i
  fin_cases i
  · change ((toGLW (gw g) • e.1 : ℍ) : ℂ) = _
    rw [coe_smul_of_det_pos h]
    rfl
  · rfl

lemma trans_eq {a b x : MM} (ha : x ∈ (At a).source) (hb : x ∈ (At b).source) :
    ∃ g : G, (fun u => At b ((At a).symm u)) =ᶠ[𝓝 (At a x)] TT g := by
  rw [At_source] at ha hb
  set ea := (locH (lft a)).symm x with hea
  set eb := (locH (lft b)).symm x with heb
  have h1 : pr ea = x := by
    rw [← locH_eq (lft a), hea, OpenPartialHomeomorph.right_inv _ ha]
  have h2 : pr eb = x := by
    rw [← locH_eq (lft b), heb, OpenPartialHomeomorph.right_inv _ hb]
  have h3 : pr eb = pr ea := by rw [h1, h2]
  rw [pr_cov.apply_eq_iff_mem_orbit] at h3
  obtain ⟨g, hg⟩ := h3
  refine ⟨g, ?_⟩
  have hebs : eb ∈ (locH (lft b)).source := (locH (lft b)).map_target hb
  have h4 : ∀ᶠ e in 𝓝 ea, g • e ∈ (locH (lft b)).source := by
    have hc : ContinuousAt (fun e : E => g • e) ea := (continuous_const_smul g).continuousAt
    apply hc.eventually_mem
    simp only at hg
    rw [hg]
    exact (locH (lft b)).open_source.mem_nhds hebs
  rw [At_apply, ← hea, ← jj_emb.map_nhds_eq, Filter.EventuallyEq, Filter.eventually_map]
  filter_upwards [h4] with e he
  rw [At_symm, At_apply, ← jj_smul]
  congr 1
  rw [← pr_smul g e, ← locH_eq (lft b), OpenPartialHomeomorph.left_inv _ he]

/-- The derivative of the action in coordinates. -/
noncomputable def TD (g : G) (u : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![((denom (toGLW (gw g)) (u 0)) ^ 2)⁻¹ • ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 1]

lemma TD_zero (g : G) (u v : Fin 2 → ℂ) :
    TD g u v 0 = ((denom (toGLW (gw g)) (u 0)) ^ 2)⁻¹ * v 0 := by
  simp [TD]

lemma TD_one (g : G) (u v : Fin 2 → ℂ) : TD g u v 1 = v 1 := by
  simp [TD]

lemma TT_deriv (g : G) (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) : HasFDerivAt (TT g) (TD g u) u := by
  have hd : denom (toGLW (gw g)) (u 0) ≠ 0 := denom_ne_zero_of_im _ hu.ne'
  have hdet : ((toGLW (gw g)) 0 0 : ℝ) * (toGLW (gw g)) 1 1 -
      (toGLW (gw g)) 0 1 * (toGLW (gw g)) 1 0 = 1 := by
    have := det_gw g
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
  have hdet' : ((toGLW (gw g)) 0 0 : ℂ) * ((toGLW (gw g)) 1 1 : ℝ) -
      ((toGLW (gw g)) 0 1 : ℝ) * ((toGLW (gw g)) 1 0 : ℝ) = 1 := by
    exact_mod_cast hdet
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have e0 : HasFDerivAt (fun v : Fin 2 → ℂ => v 0)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) u :=
      hasFDerivAt_apply 0 u
    have h1 : HasDerivAt (fun z : ℂ => num (toGLW (gw g)) z / denom (toGLW (gw g)) z)
        ((denom (toGLW (gw g)) (u 0)) ^ 2)⁻¹ (u 0) := by
      have n1 : HasDerivAt (fun z : ℂ => num (toGLW (gw g)) z) ((toGLW (gw g)) 0 0 : ℂ) (u 0) := by
        unfold num
        simpa using ((hasDerivAt_id (u 0)).const_mul ((toGLW (gw g)) 0 0 : ℂ)).add_const
          ((toGLW (gw g)) 0 1 : ℂ)
      have n2 : HasDerivAt (fun z : ℂ => denom (toGLW (gw g)) z) ((toGLW (gw g)) 1 0 : ℂ)
          (u 0) := by
        unfold denom
        simpa using ((hasDerivAt_id (u 0)).const_mul ((toGLW (gw g)) 1 0 : ℂ)).add_const
          ((toGLW (gw g)) 1 1 : ℂ)
      refine (n1.div n2 hd).congr_deriv ?_
      rw [div_eq_mul_inv]
      have : ((toGLW (gw g)) 0 0 : ℂ) * denom (toGLW (gw g)) (u 0) -
          num (toGLW (gw g)) (u 0) * ((toGLW (gw g)) 1 0 : ℂ) = 1 := by
        rw [← hdet']
        unfold num denom
        ring
      rw [this, one_mul]
    have h2 := h1.comp_hasFDerivAt u e0
    refine h2.congr_fderiv ?_
    ext v
    simp [TD]
  · have e1 : HasFDerivAt (fun v : Fin 2 → ℂ => v 1)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) u :=
      hasFDerivAt_apply 1 u
    exact e1.add_const (gc g)

lemma TT_im (g : G) (u : Fin 2 → ℂ) :
    (TT g u 0).im = (u 0).im / Complex.normSq (denom (toGLW (gw g)) (u 0)) := by
  change (num (toGLW (gw g)) (u 0) / denom (toGLW (gw g)) (u 0)).im = _
  rw [moebius_im, det_gw, one_mul]

end Atlas

end MO347925

namespace MO347925

open UpperHalfPlane
open scoped MatrixGroups Topology ContDiff

section Kahler

/-- The coordinate area forms. -/
noncomputable def om (k : Fin 2) : ContinuousAlternatingMap ℝ (Fin 2 → ℂ) ℝ (Fin 2) where
  toFun v := (v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re
  map_update_add' := by
    intro _ m i x y
    fin_cases i
    · have h (z : Fin 2 → ℂ) : Function.update m 0 z 1 = m 1 :=
        Function.update_of_ne one_ne_zero _ _
      simp only [Fin.zero_eta, Function.update_self, h, Pi.add_apply, Complex.add_re,
        Complex.add_im]
      ring
    · have h (z : Fin 2 → ℂ) : Function.update m 1 z 0 = m 0 :=
        Function.update_of_ne zero_ne_one _ _
      simp only [Fin.mk_one, Function.update_self, h, Pi.add_apply, Complex.add_re,
        Complex.add_im]
      ring
  map_update_smul' := by
    intro _ m i c x
    fin_cases i
    · have h (z : Fin 2 → ℂ) : Function.update m 0 z 1 = m 1 :=
        Function.update_of_ne one_ne_zero _ _
      simp only [Fin.zero_eta, Function.update_self, h, Pi.smul_apply, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      ring
    · have h (z : Fin 2 → ℂ) : Function.update m 1 z 0 = m 0 :=
        Function.update_of_ne zero_ne_one _ _
      simp only [Fin.mk_one, Function.update_self, h, Pi.smul_apply, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      ring
  cont := by
    fun_prop
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij
    simp only [h01]
    ring

lemma om_apply (k : Fin 2) (v : Fin 2 → Fin 2 → ℂ) :
    om k v = (v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re := rfl

/-- The invariant form. -/
noncomputable def omg (u : Fin 2 → ℂ) : ContinuousAlternatingMap ℝ (Fin 2 → ℂ) ℝ (Fin 2) :=
  (((u 0).im ^ 2)⁻¹ : ℝ) • om 0 + om 1

lemma omg_apply (u : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) :
    omg u v = ((u 0).im ^ 2)⁻¹ * ((v 0 0).re * (v 1 0).im - (v 0 0).im * (v 1 0).re) +
      ((v 0 1).re * (v 1 1).im - (v 0 1).im * (v 1 1).re) := by
  rw [omg, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, om_apply,
    om_apply, smul_eq_mul]

/-- The imaginary part of the first coordinate. -/
noncomputable def imz : (Fin 2 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0)

lemma imz_apply (u : Fin 2 → ℂ) : imz u = (u 0).im := rfl

lemma omg_contDiffAt (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) : ContDiffAt ℝ ∞ omg u := by
  have h1 : ContDiffAt ℝ ∞ (fun u : Fin 2 → ℂ => (((u 0).im ^ 2)⁻¹ : ℝ)) u := by
    have h2 : ContDiffAt ℝ ∞ (fun u : Fin 2 → ℂ => (imz u) ^ 2) u :=
      (imz.contDiff.pow 2).contDiffAt
    exact h2.inv (by rw [imz_apply]; positivity)
  exact (h1.smul contDiffAt_const).add contDiffAt_const

lemma omg_hasFDerivAt (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) :
    HasFDerivAt omg ((((-(2 * (u 0).im)) / ((u 0).im ^ 2) ^ 2) • imz).smulRight (om 0)) u := by
  have h1 : HasFDerivAt (fun u : Fin 2 → ℂ => (((u 0).im ^ 2)⁻¹ : ℝ))
      (((-(2 * (u 0).im)) / ((u 0).im ^ 2) ^ 2) • imz) u := by
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) ((-(2 * (u 0).im)) / ((u 0).im ^ 2) ^ 2)
        (imz u) := by
      have h3 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) _ (imz u) :=
        (hasDerivAt_pow 2 (imz u)).inv (by rw [imz_apply]; positivity)
      refine h3.congr_deriv ?_
      simp [imz_apply]
    exact h2.comp_hasFDerivAt u imz.hasFDerivAt
  exact (h1.smul_const (om 0)).add_const (om 1)

lemma omg_closed (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) : extDeriv omg u = 0 := by
  ext v
  rw [extDeriv, (omg_hasFDerivAt u hu).fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine (Fin.sum_univ_three _).trans ?_
  simp only [ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, om_apply, Fin.removeNth]
  have e1 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have e2 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have e3 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have e4 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have e5 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have e6 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp only [e1, e2, e3, e4, e5, e6, _root_.smul_apply, imz_apply, smul_eq_mul]
  simp
  ring

lemma omg_J (u : Fin 2 → ℂ) (v w : Fin 2 → ℂ) :
    omg u ![Complex.I • v, Complex.I • w] = omg u ![v, w] := by
  rw [omg_apply, omg_apply]
  simp
  ring

lemma omg_pos (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    0 < omg u ![v, Complex.I • v] := by
  rw [omg_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, mul_neg,
    sub_neg_eq_add]
  have hp : 0 < ((u 0).im ^ 2)⁻¹ := by positivity
  have h0 : 0 ≤ (v 0).re * (v 0).re + (v 0).im * (v 0).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h1 : 0 ≤ (v 1).re * (v 1).re + (v 1).im * (v 1).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      funext i
      fin_cases i
      · exact hv0
      · exact hv1
    have h2 : 0 < (v 1).re * (v 1).re + (v 1).im * (v 1).im := by
      have := Complex.normSq_pos.mpr hv1
      rwa [Complex.normSq_apply] at this
    have := mul_nonneg hp.le h0
    linarith
  · have h2 : 0 < (v 0).re * (v 0).re + (v 0).im * (v 0).im := by
      have := Complex.normSq_pos.mpr hv0
      rwa [Complex.normSq_apply] at this
    have := mul_pos hp h2
    linarith

lemma area_mul (J a b : ℂ) : (J * a).re * (J * b).im - (J * a).im * (J * b).re =
    Complex.normSq J * (a.re * b.im - a.im * b.re) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma omg_TT (g : G) (u : Fin 2 → ℂ) (hu : 0 < (u 0).im) :
    omg u = (omg (TT g u)).compContinuousLinearMap (fderiv ℝ (TT g) u) := by
  have hd : denom (toGLW (gw g)) (u 0) ≠ 0 := denom_ne_zero_of_im _ hu.ne'
  have h1 : fderiv ℝ (TT g) u = (TD g u).restrictScalars ℝ :=
    ((TT_deriv g u hu).restrictScalars ℝ).fderiv
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1, omg_apply, omg_apply, TT_im]
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', TD_zero, TD_one,
    area_mul]
  congr 1
  have h2 : Complex.normSq (denom (toGLW (gw g)) (u 0)) ≠ 0 := by
    rwa [Ne, Complex.normSq_eq_zero]
  rw [map_inv₀, map_pow]
  field_simp

theorem At_complex : OMA.S_mo_347925.ComplexAtlas At := by
  refine ⟨At_mem, ?_⟩
  intro a b x ha hb
  obtain ⟨g, hg⟩ := trans_eq ha hb
  have h := (TT_deriv g (At a x) (At_target ((At a).map_source ha))).differentiableAt
  exact h.congr_of_eventuallyEq hg

theorem At_kahler : OMA.S_mo_347925.HasKahlerForm At := by
  refine ⟨fun _ => omg, ?_, ?_, ?_⟩
  · intro a u hu
    exact (omg_contDiffAt u (At_target hu)).contDiffWithinAt
  · intro a b x ha hb
    obtain ⟨g, hg⟩ := trans_eq ha hb
    have h1 : At b x = TT g (At a x) := by
      have := hg.self_of_nhds
      simp only at this
      rwa [(At a).left_inv ha] at this
    simp only
    rw [hg.fderiv_eq, h1]
    exact omg_TT g _ (At_target ((At a).map_source ha))
  · intro a u hu
    exact ⟨omg_closed u (At_target hu), omg_J u, fun v hv => omg_pos u (At_target hu) v hv⟩

end Kahler

end MO347925

namespace MO347925

section AbstractReps

variable {R : Type*} [Ring R]

/-- Pairs of elements giving a representation of the rotation group. -/
structure Good (a b : R) : Prop where
  ha : a ^ 11 = 1
  hb : b ^ 11 = 1
  hab : (a * b) ^ 11 = 1

/-- The images of the simple reflections. -/
def gens (a b : R) (i : Fin 3) : Matrix (Fin 2) (Fin 2) R :=
  match i with
  | 0 => !![0, b ^ 10; b, 0]
  | 1 => !![0, a; a ^ 10, 0]
  | 2 => !![0, 1; 1, 0]

lemma anti_mul (x y z t : R) : (!![0, x; y, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, z; t, 0] =
    !![x * t, 0; 0, y * z] := by
  rw [Matrix.mul_fin_two]
  simp

lemma diag_pow (x y : R) (n : ℕ) : (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) R) ^ n =
    !![x ^ n, 0; 0, y ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, Matrix.mul_fin_two]; simp [pow_succ]

lemma swap_pow {x y : R} (hx : x ^ 11 = 1) (hxy : (x * y) ^ 11 = 1) : (y * x) ^ 11 = 1 := by
  have h1 : x ^ 10 * x = 1 := by rw [← pow_succ, hx]
  have h2 : ∀ n : ℕ, x * (y * x) ^ n = (x * y) ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
  calc (y * x) ^ 11 = x ^ 10 * (x * (y * x) ^ 11) := by rw [← mul_assoc, h1, one_mul]
    _ = 1 := by rw [h2, hxy, one_mul, h1]

lemma inv_pair_pow {x y : R} (hx : x ^ 11 = 1) (hy : y ^ 11 = 1) (hxy : (x * y) ^ 11 = 1) :
    (y ^ 10 * x ^ 10) ^ 11 = 1 := by
  have h1 : (y ^ 10 * x ^ 10) * (x * y) = 1 := by
    calc (y ^ 10 * x ^ 10) * (x * y) = y ^ 10 * (x ^ 10 * x) * y := by simp only [mul_assoc]
      _ = 1 := by rw [← pow_succ, hx, mul_one, ← pow_succ, hy]
  have h2 : y ^ 10 * x ^ 10 = (x * y) ^ 10 := by
    calc y ^ 10 * x ^ 10 = (y ^ 10 * x ^ 10) * (x * y) ^ 11 := by rw [hxy, mul_one]
      _ = ((y ^ 10 * x ^ 10) * (x * y)) * (x * y) ^ 10 := by
        rw [show (x * y) ^ 11 = (x * y) * (x * y) ^ 10 from pow_succ' _ _]
        simp only [mul_assoc]
      _ = (x * y) ^ 10 := by rw [h1, one_mul]
  rw [h2, ← pow_mul, mul_comm, pow_mul, hxy, one_pow]

variable {a b : R}

lemma gens_liftable (h : Good a b) : cm.IsLiftable (gens a b) := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 0, 1] := Matrix.one_fin_two
  have ea : a ^ 10 * a = 1 := by rw [← pow_succ, h.ha]
  have ea' : a * a ^ 10 = 1 := by rw [← pow_succ', h.ha]
  have eb : b ^ 10 * b = 1 := by rw [← pow_succ, h.hb]
  have eb' : b * b ^ 10 = 1 := by rw [← pow_succ', h.hb]
  have hba : (b * a) ^ 11 = 1 := swap_pow h.ha h.hab
  have hi : (b ^ 10 * a ^ 10) ^ 11 = 1 := inv_pair_pow h.ha h.hb h.hab
  have hi' : (a ^ 10 * b ^ 10) ^ 11 = 1 := inv_pair_pow h.hb h.ha hba
  have pa : (a ^ 10) ^ 11 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.ha, one_pow]
  have pb : (b ^ 10) ^ 11 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.hb, one_pow]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [cm.diagonal, pow_one, hone]
    fin_cases i
    · change (!![0, b ^ 10; b, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, b ^ 10; b, 0] = _
      rw [anti_mul, eb, eb']
    · change (!![0, a; a ^ 10, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, a; a ^ 10, 0] = _
      rw [anti_mul, ea, ea']
    · change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0] = _
      rw [anti_mul, mul_one]
  · rw [cm_ne hij, hone]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ((!![0, b ^ 10; b, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, a; a ^ 10, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, hi, hba]
    · change ((!![0, b ^ 10; b, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, mul_one, mul_one, pb, h.hb]
    · change ((!![0, a; a ^ 10, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, b ^ 10; b, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, h.hab, hi']
    · exact absurd rfl hij
    · change ((!![0, a; a ^ 10, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, mul_one, mul_one, pa, h.ha]
    · change ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, b ^ 10; b, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, one_mul, one_mul, pb, h.hb]
    · change ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, a; a ^ 10, 0]) ^ 11 = _
      rw [anti_mul, diag_pow, one_mul, one_mul, pa, h.ha]
    · exact absurd rfl hij

/-- The representation of the reflection group by block matrices. -/
def RW (h : Good a b) : W →* Matrix (Fin 2) (Fin 2) R := csW.lift ⟨gens a b, gens_liftable h⟩

lemma RW_simple (h : Good a b) (i : Fin 3) : RW h (csW.simple i) = gens a b i :=
  csW.lift_apply_simple _ i

lemma gens_diag (a b : R) (i : Fin 3) : gens a b i 0 0 = 0 ∧ gens a b i 1 1 = 0 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma RW_parity (h : Good a b) (w : W) :
    (∃ j : ℤ, toDih csW w = DihedralGroup.r (j : ZMod 11) ∧ RW h w 0 1 = 0 ∧ RW h w 1 0 = 0) ∨
    (∃ j : ℤ, toDih csW w = DihedralGroup.sr (j : ZMod 11) ∧ RW h w 0 0 = 0 ∧
      RW h w 1 1 = 0) := by
  refine csW.simple_induction_left (p := fun w =>
    (∃ j : ℤ, toDih csW w = DihedralGroup.r (j : ZMod 11) ∧ RW h w 0 1 = 0 ∧ RW h w 1 0 = 0) ∨
    (∃ j : ℤ, toDih csW w = DihedralGroup.sr (j : ZMod 11) ∧ RW h w 0 0 = 0 ∧
      RW h w 1 1 = 0)) w ?_ ?_
  · left
    refine ⟨0, by rw [map_one, Int.cast_zero]; rfl, ?_, ?_⟩ <;> rw [map_one] <;> simp
  · rintro w i (⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩)
    · right
      refine ⟨(i.val : ℤ) + j, ?_, ?_, ?_⟩
      · rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_r]
        push_cast
        rfl
      · rw [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).1, h3]
        simp
      · rw [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).2, h2]
        simp
    · left
      refine ⟨j - (i.val : ℤ), ?_, ?_, ?_⟩
      · rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_sr]
        push_cast
        rfl
      · rw [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).1, h3]
        simp
      · rw [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).2, h2]
        simp

lemma RW_even (h : Good a b) (g : G) : RW h (gw g) 0 1 = 0 ∧ RW h (gw g) 1 0 = 0 := by
  rcases RW_parity h (gw g) with ⟨j, -, h2, h3⟩ | ⟨j, h1, -, -⟩
  · exact ⟨h2, h3⟩
  · rw [toDih_gw] at h1
    injection h1

/-- The representation of the lattice. -/
def RG (h : Good a b) (g : G) : R := RW h (gw g) 0 0

lemma RG_one (h : Good a b) : RG h 1 = 1 := by
  simp [RG]

lemma RG_mul (h : Good a b) (g k : G) : RG h (g * k) = RG h g * RG h k := by
  rw [RG, map_mul, map_mul, Matrix.mul_apply, Fin.sum_univ_two, (RW_even h g).1]
  simp [RG]

/-- Rotation generators. -/
def g1 : G := mkG (csW.simple 1 * csW.simple 2) 1 0 (by
  rw [map_mul, toDih_simple, toDih_simple, DihedralGroup.sr_mul_sr]
  congr 1)

/-- Rotation generators. -/
def g2 : G := mkG (csW.simple 2 * csW.simple 0) (-2) 0 (by
  rw [map_mul, toDih_simple, toDih_simple, DihedralGroup.sr_mul_sr]
  congr 1)

lemma RG_g1 (h : Good a b) : RG h g1 = a := by
  rw [RG, g1, gw_mkG, map_mul, RW_simple, RW_simple]
  change (!![0, a; a ^ 10, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R) 0 0 = _
  rw [anti_mul]
  simp

lemma RG_g2 (h : Good a b) : RG h g2 = b := by
  rw [RG, g2, gw_mkG, map_mul, RW_simple, RW_simple]
  change (!![0, 1; 1, 0] * !![0, b ^ 10; b, 0] : Matrix (Fin 2) (Fin 2) R) 0 0 = _
  rw [anti_mul]
  simp

/-- Continuity in the parameters. -/
lemma RW_continuous {T : Type*} [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : T → R} (ha : Continuous a) (hb : Continuous b) (h : ∀ t, Good (a t) (b t)) (w : W) :
    Continuous fun t => RW (h t) w := by
  refine csW.simple_induction_left (p := fun w => Continuous fun t => RW (h t) w) w ?_ ?_
  · simp only [map_one]
    exact continuous_const
  · intro w i hw
    simp only [map_mul, RW_simple]
    refine Continuous.matrix_mul ?_ hw
    fin_cases i
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact hb.pow 10
      · exact hb
      · exact continuous_const
    · refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact ha
      · exact ha.pow 10
      · exact continuous_const
    · exact continuous_const

lemma RG_continuous {T : Type*} [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : T → R} (ha : Continuous a) (hb : Continuous b) (h : ∀ t, Good (a t) (b t)) (g : G) :
    Continuous fun t => RG (h t) g :=
  (RW_continuous ha hb h (gw g)).matrix_elem 0 0

/-- Unitarity. -/
lemma RW_unitary [StarRing R] (h : Good a b) (ha : star a * a = 1) (hb : star b * b = 1) (w : W) :
    (RW h w).conjTranspose * RW h w = 1 := by
  have key : ∀ x y : R, star x * x = 1 → star y * y = 1 →
      (!![0, x; y, 0] : Matrix (Fin 2) (Fin 2) R).conjTranspose * !![0, x; y, 0] = 1 := by
    intro x y hx hy
    have e : (!![0, x; y, 0] : Matrix (Fin 2) (Fin 2) R).conjTranspose =
        !![0, star y; star x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    rw [e, anti_mul, hx, hy, Matrix.one_fin_two]
  have pw : ∀ x : R, star x * x = 1 → ∀ n : ℕ, star (x ^ n) * x ^ n = 1 := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      calc star (x ^ (n + 1)) * x ^ (n + 1) = star x * (star (x ^ n) * x ^ n) * x := by
            rw [pow_succ, star_mul]
            simp only [mul_assoc]
        _ = 1 := by rw [ih, mul_one, hx]
  refine csW.simple_induction_left (p := fun w => (RW h w).conjTranspose * RW h w = 1) w ?_ ?_
  · simp
  · intro w i hw
    have h2 : (gens a b i).conjTranspose * gens a b i = 1 := by
      fin_cases i
      · exact key _ _ (pw b hb 10) hb
      · exact key _ _ ha (pw a ha 10)
      · exact key _ _ (by simp) (by simp)
    rw [map_mul, RW_simple, Matrix.conjTranspose_mul]
    calc (RW h w).conjTranspose * (gens a b i).conjTranspose * (gens a b i * RW h w) =
        (RW h w).conjTranspose * ((gens a b i).conjTranspose * gens a b i) * RW h w := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, hw]

lemma RG_unitary [StarRing R] (h : Good a b) (ha : star a * a = 1) (hb : star b * b = 1) (g : G) :
    star (RG h g) * RG h g = 1 := by
  have h1 := congrFun (congrFun (RW_unitary h ha hb (gw g)) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, (RW_even h g).2] at h1
  simpa [RG, Matrix.conjTranspose_apply] using h1

end AbstractReps

end MO347925

namespace MO347925

section Twist

variable {R : Type*} [Ring R] {a b : R}

lemma gens_comm (δ : R) (ha : Commute δ a) (hb : Commute δ b) (i : Fin 3) (k l : Fin 2) :
    Commute δ (gens a b i k l) := by
  fin_cases i <;> fin_cases k <;> fin_cases l
  · exact Commute.zero_right δ
  · exact hb.pow_right 10
  · exact hb
  · exact Commute.zero_right δ
  · exact Commute.zero_right δ
  · exact ha
  · exact ha.pow_right 10
  · exact Commute.zero_right δ
  · exact Commute.zero_right δ
  · exact Commute.one_right δ
  · exact Commute.one_right δ
  · exact Commute.zero_right δ

lemma RW_comm (h : Good a b) (δ : R) (ha : Commute δ a) (hb : Commute δ b) (w : W) :
    ∀ k l : Fin 2, Commute δ (RW h w k l) := by
  refine csW.simple_induction_left (p := fun w => ∀ k l : Fin 2, Commute δ (RW h w k l)) w ?_ ?_
  · intro k l
    rw [map_one, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right δ
    · exact Commute.zero_right δ
  · intro w i hw k l
    rw [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((gens_comm δ ha hb i k 0).mul_right (hw 0 l)).add_right
      ((gens_comm δ ha hb i k 1).mul_right (hw 1 l))

/-- The twisted representation. -/
def RT (h : Good a b) (δ : Rˣ) (g : G) : R := ((δ ^ (ga g) : Rˣ) : R) * RG h g

lemma RT_one (h : Good a b) (δ : Rˣ) : RT h δ 1 = 1 := by
  simp [RT, RG_one]

lemma RT_mul (h : Good a b) (δ : Rˣ) (ha : Commute (δ : R) a) (hb : Commute (δ : R) b)
    (g k : G) : RT h δ (g * k) = RT h δ g * RT h δ k := by
  have h1 : Commute ((δ ^ (ga k) : Rˣ) : R) (RG h g) :=
    (RW_comm h (δ : R) ha hb (gw g) 0 0).units_zpow_left _
  rw [RT, RT, RT, RG_mul, ga_mul, zpow_add, Units.val_mul]
  calc ((δ ^ (ga g) : Rˣ) : R) * ((δ ^ (ga k) : Rˣ) : R) * (RG h g * RG h k) =
      ((δ ^ (ga g) : Rˣ) : R) * (((δ ^ (ga k) : Rˣ) : R) * RG h g) * RG h k := by
        simp only [mul_assoc]
    _ = _ := by rw [h1.eq]; simp only [mul_assoc]

lemma RT_unit_one (h : Good a b) (g : G) : RT h 1 g = RG h g := by
  simp [RT]

lemma zpow_congr_mod {δ : Rˣ} (hδ : δ ^ 11 = 1) {j k : ℤ} (h : (j : ZMod 11) = (k : ZMod 11)) :
    δ ^ j = δ ^ k := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have h1 : k = j + (11 : ℕ) * m := by linarith
  rw [h1, zpow_add, zpow_mul, zpow_natCast, hδ, one_zpow, mul_one]

lemma gens_twist (δ : Rˣ) (hδ : δ ^ 11 = 1) (ha : Commute (δ : R) a) (hb : Commute (δ : R) b)
    (i : Fin 3) :
    gens (δ * a) (((δ ^ (-2 : ℤ) : Rˣ) : R) * b) i 0 1 =
      ((δ ^ (2 - (i.val : ℤ)) : Rˣ) : R) * gens a b i 0 1 ∧
    gens (δ * a) (((δ ^ (-2 : ℤ) : Rˣ) : R) * b) i 1 0 =
      ((δ ^ ((i.val : ℤ) - 2) : Rˣ) : R) * gens a b i 1 0 := by
  have hb2 : Commute ((δ ^ (-2 : ℤ) : Rˣ) : R) b := hb.units_zpow_left _
  fin_cases i
  · constructor
    · change (((δ ^ (-2 : ℤ) : Rˣ) : R) * b) ^ 10 = ((δ ^ (2 - ((0 : ℕ) : ℤ)) : Rˣ) : R) * b ^ 10
      rw [hb2.mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 2
      exact zpow_congr_mod hδ (by decide)
    · rfl
  · constructor
    · change (δ : R) * a = ((δ ^ (2 - ((1 : ℕ) : ℤ)) : Rˣ) : R) * a
      norm_num
    · change ((δ : R) * a) ^ 10 = ((δ ^ (((1 : ℕ) : ℤ) - 2) : Rˣ) : R) * a ^ 10
      rw [ha.mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
      congr 2
      exact zpow_congr_mod hδ (by decide)
  · constructor
    · change (1 : R) = ((δ ^ (2 - ((2 : ℕ) : ℤ)) : Rˣ) : R) * 1
      norm_num
    · change (1 : R) = ((δ ^ (((2 : ℕ) : ℤ) - 2) : Rˣ) : R) * 1
      norm_num

lemma RW_glue (h : Good a b) (δ : Rˣ) (hδ : δ ^ 11 = 1) (ha : Commute (δ : R) a)
    (hb : Commute (δ : R) b) (h' : Good (δ * a) (((δ ^ (-2 : ℤ) : Rˣ) : R) * b)) (w : W) :
    (∃ j : ℤ, toDih csW w = DihedralGroup.r (j : ZMod 11) ∧
      RW h' w 0 0 = ((δ ^ j : Rˣ) : R) * RW h w 0 0 ∧
      RW h' w 1 1 = ((δ ^ (-j) : Rˣ) : R) * RW h w 1 1 ∧
      RW h w 0 1 = 0 ∧ RW h w 1 0 = 0 ∧ RW h' w 0 1 = 0 ∧ RW h' w 1 0 = 0) ∨
    (∃ j : ℤ, toDih csW w = DihedralGroup.sr (j : ZMod 11) ∧
      RW h' w 0 1 = ((δ ^ (2 - j) : Rˣ) : R) * RW h w 0 1 ∧
      RW h' w 1 0 = ((δ ^ (j - 2) : Rˣ) : R) * RW h w 1 0 ∧
      RW h w 0 0 = 0 ∧ RW h w 1 1 = 0 ∧ RW h' w 0 0 = 0 ∧ RW h' w 1 1 = 0) := by
  refine csW.simple_induction_left (p := fun w =>
    (∃ j : ℤ, toDih csW w = DihedralGroup.r (j : ZMod 11) ∧
      RW h' w 0 0 = ((δ ^ j : Rˣ) : R) * RW h w 0 0 ∧
      RW h' w 1 1 = ((δ ^ (-j) : Rˣ) : R) * RW h w 1 1 ∧
      RW h w 0 1 = 0 ∧ RW h w 1 0 = 0 ∧ RW h' w 0 1 = 0 ∧ RW h' w 1 0 = 0) ∨
    (∃ j : ℤ, toDih csW w = DihedralGroup.sr (j : ZMod 11) ∧
      RW h' w 0 1 = ((δ ^ (2 - j) : Rˣ) : R) * RW h w 0 1 ∧
      RW h' w 1 0 = ((δ ^ (j - 2) : Rˣ) : R) * RW h w 1 0 ∧
      RW h w 0 0 = 0 ∧ RW h w 1 1 = 0 ∧ RW h' w 0 0 = 0 ∧ RW h' w 1 1 = 0)) w ?_ ?_
  · left
    refine ⟨0, by rw [map_one, Int.cast_zero]; rfl, ?_⟩
    simp
  · have move : ∀ (x y : ℤ) (p q : R), Commute (δ : R) p →
        ((δ ^ x : Rˣ) : R) * p * (((δ ^ y : Rˣ) : R) * q) = ((δ ^ (x + y) : Rˣ) : R) * (p * q) := by
      intro x y p q hp
      have h1 : Commute ((δ ^ y : Rˣ) : R) p := hp.units_zpow_left _
      rw [zpow_add, Units.val_mul]
      calc ((δ ^ x : Rˣ) : R) * p * (((δ ^ y : Rˣ) : R) * q) =
          ((δ ^ x : Rˣ) : R) * (p * ((δ ^ y : Rˣ) : R)) * q := by simp only [mul_assoc]
        _ = _ := by rw [← h1.eq]; simp only [mul_assoc]
    rintro w i (⟨j, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨j, h1, h2, h3, h4, h5, h6, h7⟩)
    · right
      refine ⟨(i.val : ℤ) + j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_r]
        push_cast
        rfl
      · simp only [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).1,
          zero_mul, zero_add]
        rw [h3, (gens_twist δ hδ ha hb i).1, move _ _ _ _ (gens_comm _ ha hb _ _ _)]
        congr 3
        ring
      · simp only [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).2,
          zero_mul, add_zero]
        rw [h2, (gens_twist δ hδ ha hb i).2, move _ _ _ _ (gens_comm _ ha hb _ _ _)]
        congr 3
        ring
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).1, h5]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).2, h4]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).1, h7]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).2, h6]
    · left
      refine ⟨j - (i.val : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [map_mul, h1, toDih_simple, DihedralGroup.sr_mul_sr]
        push_cast
        rfl
      · simp only [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).1,
          zero_mul, zero_add]
        rw [h3, (gens_twist δ hδ ha hb i).1, move _ _ _ _ (gens_comm _ ha hb _ _ _)]
        congr 3
        ring
      · simp only [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).2,
          zero_mul, add_zero]
        rw [h2, (gens_twist δ hδ ha hb i).2, move _ _ _ _ (gens_comm _ ha hb _ _ _)]
        congr 3
        ring
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).1, h5]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag a b i).2, h4]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).1, h7]
      · simp [map_mul, RW_simple, Matrix.mul_apply, Fin.sum_univ_two, (gens_diag _ _ i).2, h6]

lemma RT_glue (h : Good a b) (δ : Rˣ) (hδ : δ ^ 11 = 1) (ha : Commute (δ : R) a)
    (hb : Commute (δ : R) b) (h' : Good (δ * a) (((δ ^ (-2 : ℤ) : Rˣ) : R) * b)) (g : G) :
    RT h δ g = RG h' g := by
  rcases RW_glue h δ hδ ha hb h' (gw g) with ⟨j, h1, h2, -⟩ | ⟨j, h1, -⟩
  · rw [toDih_gw] at h1
    injection h1 with h1
    rw [RT, RG, RG, h2, zpow_congr_mod hδ h1]
  · rw [toDih_gw] at h1
    injection h1

end Twist

end MO347925

namespace MO347925

section Mat3

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Second elementary symmetric function of the eigenvalues. -/
def e2 (M : M3) : ℂ := (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
  (M 1 1 * M 2 2 - M 1 2 * M 2 1)

lemma trace3 (M : M3) : M.trace = M 0 0 + M 1 1 + M 2 2 := Matrix.trace_fin_three M

lemma cayley (M : M3) (i j : Fin 3) :
    (M * M * M) i j - M.trace * (M * M) i j + e2 M * M i j - M.det * (1 : M3) i j = 0 := by
  fin_cases i <;> fin_cases j <;>
  simp [Matrix.mul_apply, Fin.sum_univ_three, trace3, Matrix.det_fin_three, e2] <;> ring

lemma cayley_factor {M : M3} {r1 r2 r3 : ℂ} (ht : M.trace = r1 + r2 + r3)
    (he : e2 M = r1 * r2 + r1 * r3 + r2 * r3) (hd : M.det = r1 * r2 * r3) :
    (M - algebraMap ℂ M3 r1) * (M - algebraMap ℂ M3 r2) * (M - algebraMap ℂ M3 r3) = 0 := by
  have key : (M - algebraMap ℂ M3 r1) * (M - algebraMap ℂ M3 r2) * (M - algebraMap ℂ M3 r3) =
      M * M * M - (r1 + r2 + r3) • (M * M) + (r1 * r2 + r1 * r3 + r2 * r3) • M -
        (r1 * r2 * r3) • (1 : M3) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [key]
  ext i j
  have := cayley M i j
  rw [ht, he, hd] at this
  simpa using this

lemma pow11 {M : M3} {r1 r2 r3 : ℂ} (h1 : r1 ^ 11 = 1) (h2 : r2 ^ 11 = 1) (h3 : r3 ^ 11 = 1)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) (ht : M.trace = r1 + r2 + r3)
    (he : e2 M = r1 * r2 + r1 * r3 + r2 * r3) (hd : M.det = r1 * r2 * r3) : M ^ 11 = 1 := by
  open Polynomial in
  have cop : ∀ x y : ℂ, x ≠ y → IsCoprime (X - C x : ℂ[X]) (X - C y) := fun x y h =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  open Polynomial in
  have dv : ∀ x : ℂ, x ^ 11 = 1 → (X - C x : ℂ[X]) ∣ X ^ 11 - 1 := by
    intro x hx
    rw [dvd_iff_isRoot]
    simp [hx]
  open Polynomial in
  have d : (X - C r1) * (X - C r2) * (X - C r3) ∣ (X ^ 11 - 1 : ℂ[X]) :=
    IsCoprime.mul_dvd ((cop _ _ h13).mul_left (cop _ _ h23))
      ((cop _ _ h12).mul_dvd (dv _ h1) (dv _ h2)) (dv _ h3)
  obtain ⟨q, hq⟩ := d
  have h4 := congrArg (Polynomial.aeval M) hq
  simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at h4
  rw [cayley_factor ht he hd, zero_mul, sub_eq_zero] at h4
  exact h4

lemma diag3_mul (a1 a2 a3 : ℂ) (M : M3) (i j : Fin 3) :
    (Matrix.diagonal ![a1, a2, a3] * M) i j = ![a1, a2, a3] i * M i j := by
  rw [Matrix.diagonal_mul]

lemma trace_diag3_mul (a1 a2 a3 : ℂ) (M : M3) :
    (Matrix.diagonal ![a1, a2, a3] * M).trace = a1 * M 0 0 + a2 * M 1 1 + a3 * M 2 2 := by
  simp [trace3]

lemma e2_diag3_mul (a1 a2 a3 : ℂ) (M : M3) :
    e2 (Matrix.diagonal ![a1, a2, a3] * M) = a1 * a2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      a1 * a3 * (M 0 0 * M 2 2 - M 0 2 * M 2 0) + a2 * a3 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
  simp only [e2, diag3_mul]
  simp
  ring

lemma det_diag3_mul (a1 a2 a3 : ℂ) (M : M3) :
    (Matrix.diagonal ![a1, a2, a3] * M).det = a1 * a2 * a3 * M.det := by
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

lemma diag3_pow11 {a1 a2 a3 : ℂ} (h1 : a1 ^ 11 = 1) (h2 : a2 ^ 11 = 1) (h3 : a3 ^ 11 = 1) :
    (Matrix.diagonal ![a1, a2, a3] : M3) ^ 11 = 1 := by
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [h1, h2, h3]

/-- The conic family. -/
noncomputable def BB (X Xb g h s d : ℂ) : M3 :=
  !![X, (2 - s) / d, 1 - g; -(X * d), s - 1, g * d; 1 - h, -((2 - s) * h / (X * d)), Xb]

lemma BB_trace (X Xb g h s d : ℂ) : (BB X Xb g h s d).trace = X + Xb + s - 1 := by
  simp [BB]
  ring

lemma BB_minors {X Xb g h s d : ℂ} (hX : X ≠ 0) (hd : d ≠ 0) (h1 : g + h = s)
    (h2 : g * h = X * Xb) :
    ((BB X Xb g h s d) 0 0 * (BB X Xb g h s d) 1 1 -
      (BB X Xb g h s d) 0 1 * (BB X Xb g h s d) 1 0 = X) ∧
    ((BB X Xb g h s d) 0 0 * (BB X Xb g h s d) 2 2 -
      (BB X Xb g h s d) 0 2 * (BB X Xb g h s d) 2 0 = s - 1) ∧
    ((BB X Xb g h s d) 1 1 * (BB X Xb g h s d) 2 2 -
      (BB X Xb g h s d) 1 2 * (BB X Xb g h s d) 2 1 = Xb) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [BB]
    field_simp
    ring
  · simp [BB]
    linear_combination h1 - h2
  · simp [BB]
    field_simp
    linear_combination (2 - s) * h2

lemma BB_det {X Xb g h s d : ℂ} (hX : X ≠ 0) (hd : d ≠ 0) (h1 : g + h = s)
    (h2 : g * h = X * Xb) : (BB X Xb g h s d).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [BB]
  field_simp
  subst h1
  linear_combination (-1) * h2

end Mat3

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate

section Constants

/-- The basic root of unity. -/
noncomputable def ze : ℂ := Complex.exp (2 * Real.pi * I / (11 : ℕ))

lemma ze_prim : IsPrimitiveRoot ze 11 := Complex.isPrimitiveRoot_exp 11 (by norm_num)

lemma ze_pow : ze ^ 11 = 1 := ze_prim.pow_eq_one

lemma ze_ne_zero : ze ≠ 0 := Complex.exp_ne_zero _

lemma ze_pow_eq (k : ℕ) : ze ^ k = (Real.cos (2 * (k * Real.pi / 11)) : ℂ) +
    (Real.sin (2 * (k * Real.pi / 11)) : ℂ) * I := by
  rw [ze, ← Complex.exp_nat_mul]
  have : (k : ℂ) * (2 * Real.pi * I / (11 : ℕ)) = ((2 * (k * Real.pi / 11) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma ze_pow_mod (k l : ℕ) (h : k % 11 = l % 11) : ze ^ k = ze ^ l := by
  rw [← Nat.div_add_mod k 11, ← Nat.div_add_mod l 11, pow_add, pow_add, pow_mul, pow_mul, ze_pow,
    one_pow, one_pow, h]

lemma ze_ne {k l : ℕ} (hk : k < 11) (hl : l < 11) (h : k ≠ l) : ze ^ k ≠ ze ^ l :=
  fun h1 => h (ze_prim.pow_inj hk hl h1)

lemma ze_conj : conj ze * ze = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ze_prim.norm'_eq_one (by norm_num)]
  simp

lemma ze_conj_pow (k l : ℕ) (h : (k + l) % 11 = 0) : conj (ze ^ k) = ze ^ l := by
  have h1 : conj (ze ^ k) * ze ^ k = 1 := by
    rw [map_pow, ← mul_pow, ze_conj, one_pow]
  have h2 : ze ^ k * ze ^ l = 1 := by
    rw [← pow_add, ze_pow_mod (k + l) 0 (by simpa using h), pow_zero]
  calc conj (ze ^ k) = conj (ze ^ k) * (ze ^ k * ze ^ l) := by rw [h2, mul_one]
    _ = ze ^ l := by rw [← mul_assoc, h1, one_mul]

/-- Half angles. -/
noncomputable def ca : ℝ := Real.cos (3 * Real.pi / 11)
noncomputable def sa : ℝ := Real.sin (3 * Real.pi / 11)
noncomputable def cb : ℝ := Real.cos (4 * Real.pi / 11)
noncomputable def sb : ℝ := Real.sin (4 * Real.pi / 11)
noncomputable def cg : ℝ := Real.cos (5 * Real.pi / 11)

lemma ca_pos : 0 < ca := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
lemma cb_pos : 0 < cb := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
lemma cg_pos : 0 < cg := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
lemma sa_pos : 0 < sa := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
lemma sb_pos : 0 < sb := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma sa_sq : sa ^ 2 + ca ^ 2 = 1 := Real.sin_sq_add_cos_sq _
lemma sb_sq : sb ^ 2 + cb ^ 2 = 1 := Real.sin_sq_add_cos_sq _

lemma cos_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi) (h : x < y) : Real.cos y < Real.cos x :=
  Real.cos_lt_cos_of_nonneg_of_le_pi hx hy h

lemma cg_lt : cg < ca * cb + sa * sb := by
  have : ca * cb + sa * sb = Real.cos (Real.pi / 11) := by
    rw [ca, cb, sa, sb, ← Real.cos_sub, ← Real.cos_neg]
    congr 1
    ring
  rw [this]
  exact cos_lt (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma lt_cg : ca * cb - sa * sb < cg := by
  have : ca * cb - sa * sb = Real.cos (7 * Real.pi / 11) := by
    rw [ca, cb, sa, sb, ← Real.cos_add]
    congr 1
    ring
  rw [this]
  exact cos_lt (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma cg_lt_cb : cg < cb :=
  cos_lt (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma ze3 : ze ^ 3 = ((2 * ca ^ 2 - 1 : ℝ) : ℂ) + ((2 * sa * ca : ℝ) : ℂ) * I := by
  rw [ze_pow_eq, Real.cos_two_mul, Real.sin_two_mul]
  norm_num [ca, sa]

lemma ze8 : ze ^ 8 = ((2 * ca ^ 2 - 1 : ℝ) : ℂ) - ((2 * sa * ca : ℝ) : ℂ) * I := by
  rw [← ze_conj_pow 3 8 (by norm_num), ze3]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma ze47 : ze ^ 4 + ze ^ 7 = ((4 * cb ^ 2 - 2 : ℝ) : ℂ) := by
  rw [← ze_conj_pow 4 7 (by norm_num), Complex.add_conj, ze_pow_eq, Real.cos_two_mul]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [cb]
  push_cast
  ring

lemma ze56 : ze ^ 5 + ze ^ 6 = ((4 * cg ^ 2 - 2 : ℝ) : ℂ) := by
  rw [← ze_conj_pow 5 6 (by norm_num), Complex.add_conj, ze_pow_eq, Real.cos_two_mul]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [cg]
  push_cast
  ring

/-- The first diagonal entry of the family. -/
noncomputable def XX (t : ℝ) : ℂ := (((4 * cb ^ 2 - t) / 2 : ℝ) : ℂ) +
  ((((2 * ca ^ 2 - 1) * (4 * cb ^ 2 - t) - (4 * cg ^ 2 - t)) / (2 * (2 * sa * ca)) : ℝ) : ℂ) * I

lemma XX_continuous : Continuous XX := by
  unfold XX
  fun_prop

lemma XX_re (t : ℝ) : (XX t).re = (4 * cb ^ 2 - t) / 2 := by
  simp only [XX, Complex.add_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

lemma XX_im (t : ℝ) : (XX t).im =
    ((2 * ca ^ 2 - 1) * (4 * cb ^ 2 - t) - (4 * cg ^ 2 - t)) / (2 * (2 * sa * ca)) := by
  simp only [XX, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

lemma XX_L1 (t : ℝ) : XX t + conj (XX t) = ((4 * cb ^ 2 - t : ℝ) : ℂ) := by
  rw [Complex.add_conj, XX_re]
  congr 1
  ring

lemma XX_L2 (t : ℝ) : ze ^ 3 * XX t + ze ^ 8 * conj (XX t) = ((4 * cg ^ 2 - t : ℝ) : ℂ) := by
  have h1 := sa_pos.ne'
  have h2 := ca_pos.ne'
  rw [ze3, ze8]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im, XX_re, XX_im]
    field_simp
    ring
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im, XX_re, XX_im]
    ring

lemma XX_ne_zero (t : ℝ) : XX t ≠ 0 := by
  intro h
  have h1 := XX_L1 t
  have h2 := XX_L2 t
  rw [h] at h1 h2
  simp only [map_zero, mul_zero, add_zero] at h1 h2
  have h3 : 4 * cb ^ 2 - t = 0 := by exact_mod_cast h1.symm
  have h4 : 4 * cg ^ 2 - t = 0 := by exact_mod_cast h2.symm
  have h5 := cg_lt_cb
  have h6 := cg_pos
  nlinarith

/-- A continuous square root of a real number. -/
noncomputable def rt (D : ℝ) : ℂ := (√D : ℂ) + (√(-D) : ℂ) * I

lemma rt_continuous : Continuous rt := by
  unfold rt
  fun_prop

lemma rt_sq (D : ℝ) : rt D * rt D = (D : ℂ) := by
  rcases le_total 0 D with h | h
  · have h1 : √(-D) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [rt, h1]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact_mod_cast Real.mul_self_sqrt h
  · have h1 : √D = 0 := Real.sqrt_eq_zero_of_nonpos h
    have h2 : (√(-D) : ℂ) * (√(-D) : ℂ) = ((-D : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ -D)
    rw [rt, h1]
    simp only [Complex.ofReal_zero, zero_add]
    calc (√(-D) : ℂ) * I * ((√(-D) : ℂ) * I) = ((√(-D) : ℂ) * (√(-D) : ℂ)) * (I * I) := by ring
      _ = (D : ℂ) := by rw [h2, Complex.I_mul_I]; push_cast; ring

/-- The two auxiliary roots. -/
noncomputable def gg (t : ℝ) : ℂ := ((t / 2 : ℝ) : ℂ) + rt (t ^ 2 / 4 - Complex.normSq (XX t))
noncomputable def gh (t : ℝ) : ℂ := ((t / 2 : ℝ) : ℂ) - rt (t ^ 2 / 4 - Complex.normSq (XX t))

lemma gg_continuous : Continuous gg := by
  unfold gg
  have h1 : Continuous fun t => Complex.normSq (XX t) :=
    Complex.continuous_normSq.comp XX_continuous
  have h2 : Continuous fun t : ℝ => rt (t ^ 2 / 4 - Complex.normSq (XX t)) :=
    rt_continuous.comp (by fun_prop)
  fun_prop

lemma gh_continuous : Continuous gh := by
  unfold gh
  have h1 : Continuous fun t => Complex.normSq (XX t) :=
    Complex.continuous_normSq.comp XX_continuous
  have h2 : Continuous fun t : ℝ => rt (t ^ 2 / 4 - Complex.normSq (XX t)) :=
    rt_continuous.comp (by fun_prop)
  fun_prop

lemma gg_add (t : ℝ) : gg t + gh t = (t : ℂ) := by
  rw [gg, gh]
  push_cast
  ring

lemma gg_mul (t : ℝ) : gg t * gh t = XX t * conj (XX t) := by
  rw [Complex.mul_conj, gg, gh]
  have := rt_sq (t ^ 2 / 4 - Complex.normSq (XX t))
  calc _ = ((t / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) -
        rt (t ^ 2 / 4 - Complex.normSq (XX t)) * rt (t ^ 2 / 4 - Complex.normSq (XX t)) := by ring
    _ = _ := by rw [this]; push_cast; ring

/-- The unitary starting point. -/
noncomputable def ps : ℝ := (ca * cb - cg) / sa
noncomputable def pp : ℂ := (cb : ℂ) + (ps : ℂ) * I
noncomputable def t0 : ℝ := 2 * (cb ^ 2 + ps ^ 2)
noncomputable def qq : ℝ := √(1 - (cb ^ 2 + ps ^ 2))

lemma ps_sq_lt : ps ^ 2 < sb ^ 2 := by
  have h1 : |ps| < sb := by
    rw [ps, abs_div, abs_of_pos sa_pos, div_lt_iff₀ sa_pos, abs_lt]
    constructor
    · linarith [cg_lt]
    · linarith [lt_cg]
  have h2 := abs_nonneg ps
  calc ps ^ 2 = |ps| ^ 2 := (sq_abs _).symm
    _ < sb ^ 2 := by gcongr

lemma qq_pos : 0 < qq := by
  apply Real.sqrt_pos.mpr
  linarith [ps_sq_lt, sb_sq]

lemma qq_sq : qq ^ 2 = 1 - (cb ^ 2 + ps ^ 2) :=
  Real.sq_sqrt (by linarith [ps_sq_lt, sb_sq])

lemma pp_ne_zero : pp ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [pp] at this
  exact cb_pos.ne' this

lemma pp_conj : pp * conj pp = ((cb ^ 2 + ps ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj]
  congr 1
  simp [pp, Complex.normSq_apply]
  ring

lemma pp_qq : pp * conj pp + (qq : ℂ) ^ 2 = 1 := by
  rw [pp_conj]
  have := qq_sq
  exact_mod_cast (by linarith : (cb ^ 2 + ps ^ 2) + qq ^ 2 = 1)

lemma pp_re : pp.re = cb := by simp [pp]
lemma pp_im : pp.im = ps := by simp [pp]

lemma XX_t0 : XX t0 = pp ^ 2 := by
  have h1 := sa_pos.ne'
  have h2 := ca_pos.ne'
  have hps : ps * sa = ca * cb - cg := by
    rw [ps]
    field_simp
  apply Complex.ext
  · rw [XX_re, t0, show pp ^ 2 = pp * pp from pow_two pp, Complex.mul_re, pp_re, pp_im]
    ring
  · rw [XX_im, t0, show pp ^ 2 = pp * pp from pow_two pp, Complex.mul_im, pp_re, pp_im,
      div_eq_iff (by positivity)]
    linear_combination (-4 * ps ^ 2) * sa_sq + 4 * (ps * sa - ca * cb - cg) * hps

lemma normSq_XX_t0 : Complex.normSq (XX t0) = t0 ^ 2 / 4 := by
  have h1 : ((Complex.normSq (XX t0) : ℝ) : ℂ) = ((t0 ^ 2 / 4 : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, XX_t0, map_pow, ← mul_pow, pp_conj, t0]
    push_cast
    ring
  exact_mod_cast h1

lemma gg_t0 : gg t0 = pp * conj pp := by
  rw [gg, normSq_XX_t0, sub_self, pp_conj, t0, rt]
  simp

lemma gh_t0 : gh t0 = pp * conj pp := by
  rw [gh, normSq_XX_t0, sub_self, pp_conj, t0, rt]
  simp

/-- The end point of the conic family is not degenerate. -/
lemma normSq_XX_two : Complex.normSq (XX 2) ≠ 1 := by
  intro h
  have h1 := sa_pos
  have h2 := ca_pos
  have h3 := sb_pos
  have h4 := cb_pos
  rw [Complex.normSq_apply, XX_re, XX_im] at h
  -- double angles
  have k1 : (2 * cg ^ 2 - 1) < (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) -
      (2 * sa * ca) * (2 * sb * cb) := by
    have e : (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) - (2 * sa * ca) * (2 * sb * cb) =
        Real.cos (8 * Real.pi / 11) := by
      rw [ca, cb, sa, sb, ← Real.cos_two_mul, ← Real.cos_two_mul, ← Real.sin_two_mul,
        ← Real.sin_two_mul, ← Real.cos_add, ← Real.cos_two_pi_sub]
      congr 1
      ring
    rw [e, cg, ← Real.cos_two_mul]
    exact cos_lt (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have k2 : 0 < (2 * sa * ca) * (2 * sb * cb) := by positivity
  have k3 : (2 * sa * ca) ^ 2 + (2 * ca ^ 2 - 1) ^ 2 = 1 := by
    linear_combination (4 * ca ^ 2) * sa_sq
  have k4 : (2 * sb * cb) ^ 2 + (2 * cb ^ 2 - 1) ^ 2 = 1 := by
    linear_combination (4 * cb ^ 2) * sb_sq
  have k5 : 0 < 2 * sa * ca := by positivity
  set A := 2 * ca ^ 2 - 1
  set S := 2 * sa * ca
  set S' := 2 * sb * cb
  set C := 2 * cg ^ 2 - 1 with hC
  set B := 2 * cb ^ 2 - 1 with hB
  have e1 : 4 * cb ^ 2 - 2 = 2 * B := by rw [hB]; ring
  have e2 : 4 * cg ^ 2 - 2 = 2 * C := by rw [hC]; ring
  rw [e1, e2] at h
  field_simp at h
  have h5 : (C - (A * B - S * S')) * (C - (A * B + S * S')) = 0 := by
    linear_combination h - S ^ 2 * k4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · linarith
  · linarith

end Constants

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate

section Families

/-- The first generator before twisting. -/
noncomputable def A0 : M3 := Matrix.diagonal ![ze ^ 3, 1, ze ^ 8]
/-- The first generator after twisting. -/
noncomputable def A1 : M3 := Matrix.diagonal ![ze ^ 2, 1, ze ^ 7]

lemma ze_pow_pow (k : ℕ) : (ze ^ k) ^ 11 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, ze_pow, one_pow]

lemma A0_pow : A0 ^ 11 = 1 := diag3_pow11 (ze_pow_pow 3) (one_pow _) (ze_pow_pow 8)
lemma A1_pow : A1 ^ 11 = 1 := diag3_pow11 (ze_pow_pow 2) (one_pow _) (ze_pow_pow 7)

lemma one_ne_ze {k : ℕ} (hk : k < 11) (h0 : 0 ≠ k) : (1 : ℂ) ≠ ze ^ k := by
  rw [← pow_zero ze]
  exact ze_ne (by norm_num) hk h0

lemma goodA0 {B : M3} (ht : B.trace = 1 + ze ^ 4 + ze ^ 7) (he : e2 B = 1 + ze ^ 4 + ze ^ 7)
    (hd : B.det = 1) (ht' : (A0 * B).trace = 1 + ze ^ 5 + ze ^ 6)
    (he' : e2 (A0 * B) = 1 + ze ^ 5 + ze ^ 6) : Good A0 B := by
  have hz := ze_pow
  refine ⟨A0_pow, ?_, ?_⟩
  · refine pow11 (one_pow 11) (ze_pow_pow 4) (ze_pow_pow 7) (one_ne_ze (by norm_num) (by norm_num))
      (one_ne_ze (by norm_num) (by norm_num)) (ze_ne (by norm_num) (by norm_num) (by norm_num))
      ht ?_ ?_
    · rw [he]
      linear_combination -hz
    · rw [hd]
      linear_combination -hz
  · refine pow11 (one_pow 11) (ze_pow_pow 5) (ze_pow_pow 6) (one_ne_ze (by norm_num) (by norm_num))
      (one_ne_ze (by norm_num) (by norm_num)) (ze_ne (by norm_num) (by norm_num) (by norm_num))
      ht' ?_ ?_
    · rw [he']
      linear_combination -hz
    · rw [A0, det_diag3_mul, hd]
      ring

lemma goodA1 {B : M3} (ht : B.trace = 1 + ze ^ 6 + ze ^ 9) (he : e2 B = ze ^ 6 + ze ^ 9 + ze ^ 4)
    (hd : B.det = ze ^ 4) (ht' : (A1 * B).trace = 1 + ze ^ 6 + ze ^ 7)
    (he' : e2 (A1 * B) = ze ^ 6 + ze ^ 7 + ze ^ 2) : Good A1 B := by
  have hz := ze_pow
  refine ⟨A1_pow, ?_, ?_⟩
  · refine pow11 (one_pow 11) (ze_pow_pow 6) (ze_pow_pow 9) (one_ne_ze (by norm_num) (by norm_num))
      (one_ne_ze (by norm_num) (by norm_num)) (ze_ne (by norm_num) (by norm_num) (by norm_num))
      ht ?_ ?_
    · rw [he]
      linear_combination (-ze ^ 4) * hz
    · rw [hd]
      linear_combination (-ze ^ 4) * hz
  · refine pow11 (one_pow 11) (ze_pow_pow 6) (ze_pow_pow 7) (one_ne_ze (by norm_num) (by norm_num))
      (one_ne_ze (by norm_num) (by norm_num)) (ze_ne (by norm_num) (by norm_num) (by norm_num))
      ht' ?_ ?_
    · rw [he']
      linear_combination (-ze ^ 2) * hz
    · rw [A1, det_diag3_mul, hd]
      ring

/-- Matrices for which the second basis vector is a weight vector. -/
def CC (X Y p r u v : ℂ) : M3 := !![X, 0, p; u, 1, v; r, 0, Y]

lemma CC_trace (X Y p r u v : ℂ) : (CC X Y p r u v).trace = X + Y + 1 := by
  simp [CC, Matrix.trace_fin_three]
  ring

lemma CC_det (X Y p r u v : ℂ) : (CC X Y p r u v).det = X * Y - p * r := by
  simp [CC, Matrix.det_fin_three]

lemma CC_e2 (X Y p r u v : ℂ) : e2 (CC X Y p r u v) = X + Y + (X * Y - p * r) := by
  simp [CC, e2]
  ring

lemma diag_CC_trace (a1 a3 X Y p r u v : ℂ) :
    (Matrix.diagonal ![a1, 1, a3] * CC X Y p r u v).trace = a1 * X + a3 * Y + 1 := by
  rw [trace_diag3_mul]
  simp [CC]
  ring

lemma diag_CC_e2 (a1 a3 X Y p r u v : ℂ) :
    e2 (Matrix.diagonal ![a1, 1, a3] * CC X Y p r u v) =
      a1 * X + a3 * Y + a1 * a3 * (X * Y - p * r) := by
  rw [e2_diag3_mul]
  simp [CC]
  ring

/-- The scaling parameter of the unitary point. -/
noncomputable def dd : ℂ := (√2 : ℂ) * (qq : ℂ) / pp

lemma sqrt2_sq : (√2 : ℂ) ^ 2 = 2 := by
  have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast this

lemma sqrt2_ne : (√2 : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_sq
  rw [h] at this
  norm_num at this

lemma dd_ne : dd ≠ 0 := by
  have h1 : (qq : ℂ) ≠ 0 := by exact_mod_cast qq_pos.ne'
  exact div_ne_zero (mul_ne_zero sqrt2_ne h1) pp_ne_zero

/-- First family. -/
noncomputable def F1 (t : ℝ) : M3 := BB (XX t) (conj (XX t)) (gg t) (gh t) (t : ℂ) dd

lemma L1' (t : ℝ) : XX t + conj (XX t) = ze ^ 4 + ze ^ 7 + 2 - t := by
  rw [XX_L1, ze47]
  push_cast
  ring

lemma L2' (t : ℝ) : ze ^ 3 * XX t + ze ^ 8 * conj (XX t) = ze ^ 5 + ze ^ 6 + 2 - t := by
  rw [XX_L2, ze56]
  push_cast
  ring

lemma good_F1 (t : ℝ) : Good A0 (F1 t) := by
  obtain ⟨m1, m2, m3⟩ := BB_minors (XX_ne_zero t) dd_ne (gg_add t) (gg_mul t)
  have h1 := L1' t
  have h2 := L2' t
  have hz := ze_pow
  refine goodA0 ?_ ?_ ?_ ?_ ?_
  · rw [F1, BB_trace, h1]
    ring
  · rw [F1, e2, m1, m2, m3]
    linear_combination h1
  · exact BB_det (XX_ne_zero t) dd_ne (gg_add t) (gg_mul t)
  · rw [A0, trace_diag3_mul]
    have e0 : F1 t 0 0 = XX t := rfl
    have e1 : F1 t 1 1 = (t : ℂ) - 1 := rfl
    have e2 : F1 t 2 2 = conj (XX t) := rfl
    rw [e0, e1, e2]
    linear_combination h2
  · rw [A0, e2_diag3_mul, F1, m1, m2, m3]
    linear_combination h2 + ((t : ℂ) - 1) * hz

lemma F1_continuous : Continuous F1 := by
  have h1 := XX_continuous
  have h2 := gg_continuous
  have h3 := gh_continuous
  have h4 : Continuous fun t => conj (XX t) := Complex.continuous_conj.comp h1
  have h5 : ∀ t, XX t * dd ≠ 0 := fun t => mul_ne_zero (XX_ne_zero t) dd_ne
  have h6 : Continuous fun t : ℝ => (2 - (t : ℂ)) * gh t / (XX t * dd) :=
    ((continuous_const.sub Complex.continuous_ofReal).mul h3).div (h1.mul continuous_const) h5
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h1
  · exact (continuous_const.sub Complex.continuous_ofReal).div_const dd
  · exact continuous_const.sub h2
  · exact (h1.mul continuous_const).neg
  · exact Complex.continuous_ofReal.sub continuous_const
  · exact h2.mul continuous_const
  · exact continuous_const.sub h3
  · exact h6.neg
  · exact h4

/-- Second family. -/
noncomputable def F2 (s : ℝ) : M3 :=
  CC (XX 2) (conj (XX 2)) (1 - gg 2) (1 - gh 2) (-(XX 2 * (s * dd))) (gg 2 * (s * dd))

lemma F1_two : F1 2 = F2 1 := by
  rw [F1, F2, BB, CC]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

lemma det2 : XX 2 * conj (XX 2) - (1 - gg 2) * (1 - gh 2) = 1 := by
  have h1 := gg_add 2
  have h2 := gg_mul 2
  push_cast at h1
  linear_combination h1 - h2

lemma L1'' : XX 2 + conj (XX 2) = ze ^ 4 + ze ^ 7 := by
  rw [L1']
  push_cast
  ring

lemma L2'' : ze ^ 3 * XX 2 + ze ^ 8 * conj (XX 2) = ze ^ 5 + ze ^ 6 := by
  rw [L2']
  push_cast
  ring

lemma good_F2 (s : ℝ) : Good A0 (F2 s) := by
  have hz := ze_pow
  have h1 := L1''
  have h2 := L2''
  have h3 := det2
  refine goodA0 ?_ ?_ ?_ ?_ ?_
  · rw [F2, CC_trace]
    linear_combination h1
  · rw [F2, CC_e2]
    linear_combination h1 + h3
  · rw [F2, CC_det]
    exact h3
  · rw [F2, A0, diag_CC_trace]
    linear_combination h2
  · rw [F2, A0, diag_CC_e2, h3]
    linear_combination h2 + hz

lemma F2_continuous : Continuous F2 := by
  have h1 : Continuous fun s : ℝ => (s : ℂ) * dd := Complex.continuous_ofReal.mul continuous_const
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_const.mul h1).neg
  · exact continuous_const
  · exact continuous_const.mul h1
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The off-diagonal constant. -/
noncomputable def kk : ℂ := ze ^ 2 * (1 - gg 2)

lemma prod_ne : (1 - gg 2) * (1 - gh 2) ≠ 0 := by
  intro h
  have h1 := det2
  rw [h, sub_zero, Complex.mul_conj] at h1
  exact normSq_XX_two (by exact_mod_cast h1)

lemma kk_ne : kk ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ze_ne_zero) (left_ne_zero_of_mul prod_ne)

/-- Third family. -/
noncomputable def F3 (s : ℝ) : M3 :=
  CC (ze ^ 2 * XX 2) (ze ^ 2 * conj (XX 2)) kk (ze ^ 2 * (1 - gh 2)) s 0

lemma good_F3 (s : ℝ) : Good A1 (F3 s) := by
  have hz := ze_pow
  have h1 := L1''
  have h2 := L2''
  have h3 := det2
  have h4 : ze ^ 2 * XX 2 * (ze ^ 2 * conj (XX 2)) - kk * (ze ^ 2 * (1 - gh 2)) = ze ^ 4 := by
    rw [kk]
    linear_combination ze ^ 4 * h3
  refine goodA1 ?_ ?_ ?_ ?_ ?_
  · rw [F3, CC_trace]
    linear_combination ze ^ 2 * h1
  · rw [F3, CC_e2, h4]
    linear_combination ze ^ 2 * h1
  · rw [F3, CC_det]
    exact h4
  · rw [F3, A1, diag_CC_trace]
    linear_combination ze * h2
  · rw [F3, A1, diag_CC_e2, h4]
    linear_combination ze * h2 + ze ^ 2 * hz

lemma F3_continuous : Continuous F3 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

end Families

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate

section Families2

/-- Hessenberg matrices. -/
noncomputable def HH (b1 b2 b3 p r q k : ℂ) : M3 := !![b1, p, k; 1, b2, 0; r / k, q / k, b3]

lemma HH_trace (b1 b2 b3 p r q k : ℂ) : (HH b1 b2 b3 p r q k).trace = b1 + b2 + b3 := by
  simp [HH, Matrix.trace_fin_three]

lemma HH_det (b1 b2 b3 p r q : ℂ) {k : ℂ} (hk : k ≠ 0) :
    (HH b1 b2 b3 p r q k).det = b1 * b2 * b3 - p * b3 + q - r * b2 := by
  simp [HH, Matrix.det_fin_three]
  field_simp

lemma HH_e2 (b1 b2 b3 p r q : ℂ) {k : ℂ} (hk : k ≠ 0) :
    e2 (HH b1 b2 b3 p r q k) = (b1 * b2 - p) + (b1 * b3 - r) + b2 * b3 := by
  simp [HH, e2]
  field_simp

lemma diag_HH_trace (a1 a3 b1 b2 b3 p r q k : ℂ) :
    (Matrix.diagonal ![a1, 1, a3] * HH b1 b2 b3 p r q k).trace = a1 * b1 + b2 + a3 * b3 := by
  rw [trace_diag3_mul]
  simp [HH]

lemma diag_HH_e2 (a1 a3 b1 b2 b3 p r q : ℂ) {k : ℂ} (hk : k ≠ 0) :
    e2 (Matrix.diagonal ![a1, 1, a3] * HH b1 b2 b3 p r q k) =
      a1 * (b1 * b2 - p) + a1 * a3 * (b1 * b3 - r) + a3 * (b2 * b3) := by
  rw [e2_diag3_mul]
  simp [HH]
  field_simp
  simp

noncomputable def f1 (t : ℝ) : ℂ := ze ^ 2 * XX 2 + t * (ze ^ 9 - ze ^ 2 * XX 2)
noncomputable def f2 (t : ℝ) : ℂ := 1 + t * (ze ^ 6 - 1)
noncomputable def f3 (t : ℝ) : ℂ := ze ^ 2 * conj (XX 2) + t * (1 - ze ^ 2 * conj (XX 2))
noncomputable def fU (t : ℝ) : ℂ :=
  f1 t * f2 t + f1 t * f3 t + f2 t * f3 t - (ze ^ 6 + ze ^ 9 + ze ^ 4)
noncomputable def fV (t : ℝ) : ℂ :=
  ze ^ 2 * (f1 t * f2 t) + ze ^ 9 * (f1 t * f3 t) + ze ^ 7 * (f2 t * f3 t) -
    (ze ^ 6 + ze ^ 7 + ze ^ 2)
noncomputable def fr (t : ℝ) : ℂ := (fV t - ze ^ 2 * fU t) / (ze ^ 9 - ze ^ 2)
noncomputable def fp (t : ℝ) : ℂ := fU t - fr t
noncomputable def fq (t : ℝ) : ℂ := ze ^ 4 - f1 t * f2 t * f3 t + fp t * f3 t + fr t * f2 t

lemma ze92 : ze ^ 9 - ze ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (ze_ne (by norm_num) (by norm_num) (by norm_num))

lemma fr_eq (t : ℝ) : fr t * (ze ^ 9 - ze ^ 2) = fV t - ze ^ 2 * fU t := by
  rw [fr]
  exact div_mul_cancel₀ _ ze92

/-- Fourth family. -/
noncomputable def F4 (t : ℝ) : M3 := HH (f1 t) (f2 t) (f3 t) (fp t) (fr t) (fq t) kk

lemma good_F4 (t : ℝ) : Good A1 (F4 t) := by
  have hz := ze_pow
  have h1 := L1''
  have h2 := L2''
  have h5 := fr_eq t
  refine goodA1 ?_ ?_ ?_ ?_ ?_
  · rw [F4, HH_trace, f1, f2, f3]
    linear_combination (1 - (t : ℂ)) * ze ^ 2 * h1
  · rw [F4, HH_e2 _ _ _ _ _ _ kk_ne, fp, fU]
    ring
  · rw [F4, HH_det _ _ _ _ _ _ kk_ne, fq]
    ring
  · rw [F4, A1, diag_HH_trace, f1, f2, f3]
    linear_combination (1 - (t : ℂ)) * ze * h2 + (t : ℂ) * hz
  · rw [F4, A1, diag_HH_e2 _ _ _ _ _ _ _ _ kk_ne, fp]
    rw [fV] at h5
    linear_combination -h5

lemma f1_continuous : Continuous f1 := by unfold f1; fun_prop
lemma f2_continuous : Continuous f2 := by unfold f2; fun_prop
lemma f3_continuous : Continuous f3 := by unfold f3; fun_prop
lemma fU_continuous : Continuous fU := by
  have := f1_continuous
  have := f2_continuous
  have := f3_continuous
  unfold fU
  fun_prop
lemma fV_continuous : Continuous fV := by
  have := f1_continuous
  have := f2_continuous
  have := f3_continuous
  unfold fV
  fun_prop
lemma fr_continuous : Continuous fr := by
  have := fU_continuous
  have := fV_continuous
  unfold fr
  fun_prop
lemma fp_continuous : Continuous fp := by
  have := fU_continuous
  have := fr_continuous
  unfold fp
  fun_prop
lemma fq_continuous : Continuous fq := by
  have := f1_continuous
  have := f2_continuous
  have := f3_continuous
  have := fp_continuous
  have := fr_continuous
  unfold fq
  fun_prop

lemma F4_continuous : Continuous F4 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact f1_continuous
  · exact fp_continuous
  · exact continuous_const
  · exact continuous_const
  · exact f2_continuous
  · exact continuous_const
  · exact fr_continuous.div_const kk
  · exact fq_continuous.div_const kk
  · exact f3_continuous

lemma fr_zero : fr 0 = kk * (ze ^ 2 * (1 - gh 2)) := by
  have hz := ze_pow
  have h1 := L1''
  have h2 := L2''
  have h3 := det2
  have h5 := fr_eq 0
  apply mul_right_cancel₀ ze92
  rw [h5, fV, fU, f1, f2, f3, kk]
  push_cast
  set X := XX 2
  set Y := conj (XX 2)
  set P := gg 2
  set Q := gh 2
  linear_combination ze * h2 - ze ^ 4 * h1 + (-ze ^ 6 + ze ^ 13) * h3 + ze ^ 2 * hz

lemma f1_zero : f1 0 = ze ^ 2 * XX 2 := by simp [f1]
lemma f2_zero : f2 0 = 1 := by simp [f2]
lemma f3_zero : f3 0 = ze ^ 2 * conj (XX 2) := by simp [f3]
lemma f1_one : f1 1 = ze ^ 9 := by simp [f1]
lemma f2_one : f2 1 = ze ^ 6 := by simp [f2]
lemma f3_one : f3 1 = 1 := by simp [f3]

lemma fp_zero : fp 0 = 0 := by
  rw [fp, fr_zero, fU, f1_zero, f2_zero, f3_zero, kk]
  linear_combination ze ^ 2 * L1'' + ze ^ 4 * det2

lemma fq_zero : fq 0 = 0 := by
  rw [fq, fp_zero, fr_zero, f1_zero, f2_zero, f3_zero, kk]
  linear_combination -ze ^ 4 * det2

lemma F3_one : F3 1 = F4 0 := by
  have h1 : kk * (ze ^ 2 * (1 - gh 2)) / kk = ze ^ 2 * (1 - gh 2) := by
    rw [mul_div_assoc, mul_div_cancel₀ _ kk_ne]
  rw [F3, F4, CC, HH, fq_zero, fp_zero, fr_zero, f1_zero, f2_zero, f3_zero, h1, zero_div]
  norm_num

lemma fr_one : fr 1 = 0 := by
  have hz := ze_pow
  rw [fr, fV, fU, f1_one, f2_one, f3_one, div_eq_zero_iff]
  left
  linear_combination ((ze ^ 6 + ze ^ 7 + ze ^ 2) - ze ^ 6) * hz

lemma fp_one : fp 1 = 0 := by
  have hz := ze_pow
  rw [fp, fr_one, fU, f1_one, f2_one, f3_one]
  linear_combination ze ^ 4 * hz

lemma fq_one : fq 1 = 0 := by
  have hz := ze_pow
  rw [fq, fp_one, fr_one, f1_one, f2_one, f3_one]
  linear_combination -ze ^ 4 * hz

/-- Fifth family. -/
noncomputable def F5 (s : ℝ) : M3 :=
  !![ze ^ 9, 0, (1 - (s : ℂ)) * kk; 1 - (s : ℂ), ze ^ 6, 0; 0, 0, 1]

lemma F4_one : F4 1 = F5 0 := by
  rw [F4, F5, HH, fq_one, fp_one, fr_one, f1_one, f2_one, f3_one, zero_div]
  norm_num

lemma F5_one : F5 1 = Matrix.diagonal ![ze ^ 9, ze ^ 6, 1] := by
  rw [F5]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma good_F5 (s : ℝ) : Good A1 (F5 s) := by
  have hz := ze_pow
  refine goodA1 ?_ ?_ ?_ ?_ ?_
  · simp [F5, Matrix.trace_fin_three]
    ring
  · simp [F5, e2]
    linear_combination ze ^ 4 * hz
  · simp [F5, Matrix.det_fin_three]
    linear_combination ze ^ 4 * hz
  · rw [A1, trace_diag3_mul]
    simp [F5]
    linear_combination hz
  · rw [A1, e2_diag3_mul]
    simp [F5]
    linear_combination (ze ^ 6 + ze ^ 7 + ze ^ 2) * hz

lemma F5_continuous : Continuous F5 := by
  have h1 : Continuous fun s : ℝ => 1 - (s : ℂ) := continuous_const.sub Complex.continuous_ofReal
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact h1.mul continuous_const
  · exact h1
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The twisting parameter. -/
noncomputable def lam (s : ℝ) : ℂ := Complex.exp (((-(2 * Real.pi * s / 11) : ℝ) : ℂ) * I)

lemma lam_add (s t : ℝ) : lam (s + t) = lam s * lam t := by
  rw [lam, lam, lam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma lam_zero : lam 0 = 1 := by simp [lam]

lemma lam_continuous : Continuous lam := by
  unfold lam
  fun_prop

lemma lam_nat (k : ℕ) : lam k * ze ^ k = 1 := by
  rw [lam, ze, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have : ((-(2 * Real.pi * (k : ℝ) / 11) : ℝ) : ℂ) * I + (k : ℂ) * (2 * Real.pi * I / (11 : ℕ)) =
      0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero]

lemma lam_eq (k l : ℕ) (h : (k + l) % 11 = 0) : lam k = ze ^ l := by
  have h1 := lam_nat k
  have h2 : ze ^ k * ze ^ l = 1 := by
    rw [← pow_add, ze_pow_mod (k + l) 0 (by simpa using h), pow_zero]
  calc lam k = lam k * (ze ^ k * ze ^ l) := by rw [h2, mul_one]
    _ = ze ^ l := by rw [← mul_assoc, h1, one_mul]

/-- The twisting matrices. -/
noncomputable def dm (s : ℝ) : M3 := Matrix.diagonal ![lam s, 1, lam s]

lemma dm_add (s t : ℝ) : dm (s + t) = dm s * dm t := by
  rw [dm, dm, dm, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [lam_add]

lemma dm_zero : dm 0 = 1 := by
  rw [dm, lam_zero, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma dm_continuous : Continuous dm := by
  unfold dm
  refine Continuous.matrix_diagonal ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact lam_continuous
  · exact continuous_const
  · exact lam_continuous

/-- The twisting matrices as units. -/
noncomputable def du (s : ℝ) : M3ˣ where
  val := dm s
  inv := dm (-s)
  val_inv := by rw [← dm_add, add_neg_cancel, dm_zero]
  inv_val := by rw [← dm_add, neg_add_cancel, dm_zero]

/-- The twisting homomorphism. -/
noncomputable def dh : Multiplicative ℝ →* M3ˣ where
  toFun s := du (Multiplicative.toAdd s)
  map_one' := Units.ext dm_zero
  map_mul' _ _ := Units.ext (dm_add _ _)

lemma du_zpow (s : ℝ) (n : ℤ) : (du s) ^ n = du (n * s) := by
  have h := map_zpow dh (Multiplicative.ofAdd s) n
  rw [← ofAdd_zsmul, zsmul_eq_mul] at h
  exact h.symm

lemma dm_comm {M : M3} (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) (h21 : M 2 1 = 0)
    (s : ℝ) : Commute (dm s) M := by
  rw [Commute, SemiconjBy, dm]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h12, h21, mul_comm]

lemma dm_comm_A0 (s : ℝ) : Commute (dm s) A0 := by
  apply dm_comm <;> simp [A0]

lemma F2_zero : F2 0 = CC (XX 2) (conj (XX 2)) (1 - gg 2) (1 - gh 2) 0 0 := by
  rw [F2]
  simp

lemma dm_comm_F2 (s : ℝ) : Commute (dm s) (F2 0) := by
  rw [F2_zero]
  apply dm_comm <;> simp [CC]

lemma du_one_A0 : ((du 1 : M3ˣ) : M3) * A0 = A1 := by
  change dm 1 * A0 = A1
  have h1 : lam 1 = ze ^ 10 := by
    have := lam_eq 1 10 (by norm_num)
    simpa using this
  rw [dm, A0, A1, Matrix.diagonal_mul_diagonal, h1]
  congr 1
  funext i
  fin_cases i
  · change ze ^ 10 * ze ^ 3 = ze ^ 2
    rw [← pow_add]
    exact ze_pow_mod _ _ (by norm_num)
  · simp
  · change ze ^ 10 * ze ^ 8 = ze ^ 7
    rw [← pow_add]
    exact ze_pow_mod _ _ (by norm_num)

lemma du_one_F2 : (((du 1) ^ (-2 : ℤ) : M3ˣ) : M3) * F2 0 = F3 0 := by
  rw [du_zpow]
  change dm (((-2 : ℤ) : ℝ) * 1) * F2 0 = F3 0
  have h1 : lam (((-2 : ℤ) : ℝ) * 1) = ze ^ 2 := by
    have h2 := lam_nat 2
    have h3 : lam (((-2 : ℤ) : ℝ) * 1) * lam ((2 : ℕ) : ℝ) = 1 := by
      rw [← lam_add]
      push_cast
      norm_num [lam_zero]
    calc lam (((-2 : ℤ) : ℝ) * 1) = lam (((-2 : ℤ) : ℝ) * 1) * (lam ((2 : ℕ) : ℝ) * ze ^ 2) := by
          rw [h2]
          exact (mul_one _).symm
      _ = ze ^ 2 := by rw [← mul_assoc, h3, one_mul]
  rw [dm, h1, F2_zero, F3, CC, CC, kk]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

lemma du_one_pow : (du 1) ^ 11 = 1 := by
  have h := du_zpow 1 11
  rw [show ((11 : ℤ)) = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast] at h
  rw [h]
  apply Units.ext
  change dm ((((11 : ℕ) : ℤ) : ℝ) * 1) = 1
  have h1 : lam ((((11 : ℕ) : ℤ) : ℝ) * 1) = 1 := by
    have := lam_eq 11 0 (by norm_num)
    rw [pow_zero] at this
    rw [← this]
    congr 1
    push_cast
    ring
  rw [dm, h1, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> rfl

end Families2

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate
open OMA.S_mo_347925 (LinearReps UnitaryReps)

section Path

variable {Γ : Type} [Group Γ]

lemma mem_linear {f : Γ → M3} (h1 : f 1 = 1) (hm : ∀ a b, f (a * b) = f a * f b) :
    f ∈ LinearReps Γ 3 := by
  refine ⟨h1, hm, fun a h => ?_⟩
  have h2 : f a * f a⁻¹ = 1 := by rw [← hm, mul_inv_cancel, h1]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h3
  exact zero_ne_one h3

lemma RG_linear {a b : M3} (h : Good a b) (κ : Γ →* G) :
    (fun γ => RG h (κ γ)) ∈ LinearReps Γ 3 := by
  refine mem_linear ?_ ?_
  · simp only [map_one, RG_one]
  · intro x y
    simp only [map_mul, RG_mul]

lemma conn_trans {T : Type*} [TopologicalSpace T] {L : Set T} {x y z : T}
    (h1 : y ∈ connectedComponentIn L x) (h2 : z ∈ connectedComponentIn L y) :
    z ∈ connectedComponentIn L x := by
  rw [connectedComponentIn_eq h1]
  exact h2

lemma range_conn {T : Type*} [TopologicalSpace T] {L : Set T} {F : ℝ → T} (hF : Continuous F)
    (hL : ∀ t, F t ∈ L) (s t : ℝ) : F t ∈ connectedComponentIn L (F s) :=
  (isPreconnected_range hF).subset_connectedComponentIn ⟨s, rfl⟩ (Set.range_subset_iff.2 hL) ⟨t, rfl⟩

lemma seg_conn {a b : ℝ → M3} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, Good (a t) (b t)) (κ : Γ →* G) (s t : ℝ) :
    (fun γ => RG (h t) (κ γ)) ∈ connectedComponentIn (LinearReps Γ 3)
      (fun γ => RG (h s) (κ γ)) := by
  refine range_conn (F := fun t γ => RG (h t) (κ γ)) ?_ ?_ s t
  · exact continuous_pi fun γ => RG_continuous ha hb h (κ γ)
  · exact fun t => RG_linear (h t) κ

lemma tw_conn (κ : Γ →* G) (s t : ℝ) :
    (fun γ => RT (good_F2 0) (du t) (κ γ)) ∈ connectedComponentIn (LinearReps Γ 3)
      (fun γ => RT (good_F2 0) (du s) (κ γ)) := by
  refine range_conn (F := fun t γ => RT (good_F2 0) (du t) (κ γ)) ?_ ?_ s t
  · refine continuous_pi fun γ => ?_
    simp only [RT, du_zpow]
    change Continuous fun t : ℝ => dm (((ga (κ γ) : ℤ) : ℝ) * t) * RG (good_F2 0) (κ γ)
    exact (dm_continuous.comp (continuous_const.mul continuous_id)).matrix_mul continuous_const
  · intro t
    refine mem_linear ?_ ?_
    · simp only [map_one, RT_one]
    · intro x y
      simp only [map_mul]
      exact RT_mul _ _ (dm_comm_A0 t) (dm_comm_F2 t) _ _

lemma RG_congr {a b a' b' : M3} (h : Good a b) (h' : Good a' b') (ha : a = a') (hb : b = b')
    (g : G) : RG h g = RG h' g := by
  subst ha
  subst hb
  rfl

/-- The two representations are connected in the space of linear representations. -/
lemma path_main (κ : Γ →* G) :
    (fun γ => RG (good_F5 1) (κ γ)) ∈ connectedComponentIn (LinearReps Γ 3)
      (fun γ => RG (good_F1 t0) (κ γ)) := by
  have c1 := seg_conn continuous_const F1_continuous good_F1 κ t0 2
  have e1 : (fun γ => RG (good_F1 2) (κ γ)) = fun γ => RG (good_F2 1) (κ γ) :=
    funext fun γ => RG_congr _ _ rfl F1_two _
  rw [e1] at c1
  have c2 := conn_trans c1 (seg_conn continuous_const F2_continuous good_F2 κ 1 0)
  have e2 : (fun γ => RG (good_F2 0) (κ γ)) = fun γ => RT (good_F2 0) (du 0) (κ γ) := by
    funext γ
    have : du 0 = 1 := Units.ext dm_zero
    rw [this, RT_unit_one]
  rw [e2] at c2
  have c3 := conn_trans c2 (tw_conn κ 0 1)
  have e3 : (fun γ => RT (good_F2 0) (du 1) (κ γ)) = fun γ => RG (good_F3 0) (κ γ) := by
    funext γ
    have h' : Good (((du 1 : M3ˣ) : M3) * A0) ((((du 1) ^ (-2 : ℤ) : M3ˣ) : M3) * F2 0) := by
      rw [du_one_A0, du_one_F2]
      exact good_F3 0
    rw [RT_glue (good_F2 0) (du 1) du_one_pow (dm_comm_A0 1) (dm_comm_F2 1) h']
    exact RG_congr _ _ du_one_A0 du_one_F2 _
  rw [e3] at c3
  have c4 := conn_trans c3 (seg_conn continuous_const F3_continuous good_F3 κ 0 1)
  have e4 : (fun γ => RG (good_F3 1) (κ γ)) = fun γ => RG (good_F4 0) (κ γ) :=
    funext fun γ => RG_congr _ _ rfl F3_one _
  rw [e4] at c4
  have c5 := conn_trans c4 (seg_conn continuous_const F4_continuous good_F4 κ 0 1)
  have e5 : (fun γ => RG (good_F4 1) (κ γ)) = fun γ => RG (good_F5 0) (κ γ) :=
    funext fun γ => RG_congr _ _ rfl F4_one _
  rw [e5] at c5
  exact conn_trans c5 (seg_conn continuous_const F5_continuous good_F5 κ 0 1)

lemma ze_conj_mul (k : ℕ) : conj (ze ^ k) * ze ^ k = 1 := by
  rw [map_pow, ← mul_pow, ze_conj, one_pow]

lemma diag3_unitary {a1 a2 a3 : ℂ} (h1 : conj a1 * a1 = 1) (h2 : conj a2 * a2 = 1)
    (h3 : conj a3 * a3 = 1) :
    star (Matrix.diagonal ![a1, a2, a3] : M3) * Matrix.diagonal ![a1, a2, a3] = 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

lemma A0_unitary : star A0 * A0 = 1 :=
  diag3_unitary (ze_conj_mul 3) (by simp) (ze_conj_mul 8)

lemma A1_unitary : star A1 * A1 = 1 :=
  diag3_unitary (ze_conj_mul 2) (by simp) (ze_conj_mul 7)

lemma F5_unitary : star (F5 1) * F5 1 = 1 := by
  rw [F5_one]
  exact diag3_unitary (ze_conj_mul 9) (ze_conj_mul 6) (by simp)

lemma F1_t0 : F1 t0 = !![pp ^ 2, (√2 : ℂ) * pp * qq, (qq : ℂ) ^ 2;
    -((√2 : ℂ) * pp * qq), pp * conj pp - (qq : ℂ) ^ 2, (√2 : ℂ) * conj pp * qq;
    (qq : ℂ) ^ 2, -((√2 : ℂ) * conj pp * qq), conj pp ^ 2] := by
  have h1 := pp_qq
  have h2 := pp_ne_zero
  have h3 := sqrt2_ne
  have h4 := sqrt2_sq
  have h5 : (qq : ℂ) ≠ 0 := by exact_mod_cast qq_pos.ne'
  have h6 : (t0 : ℂ) = 2 * (pp * conj pp) := by
    rw [pp_conj, t0]
    push_cast
    ring
  rw [F1, BB, XX_t0, gg_t0, gh_t0, h6, dd]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simp
    field_simp
    linear_combination (-2) * h1 + (-(qq : ℂ) ^ 2) * h4
  · simp
    linear_combination -h1
  · simp
    field_simp
  · simp
    linear_combination h1
  · simp
    field_simp
  · simp
    linear_combination -h1
  · simp
    field_simp
    linear_combination (-2 * conj pp) * h1 + (-(qq : ℂ) ^ 2 * conj pp) * h4
  · simp

lemma F1_unitary : star (F1 t0) * F1 t0 = 1 := by
  have h1 := pp_qq
  have h4 := sqrt2_sq
  rw [F1_t0, Matrix.star_eq_conjTranspose]
  set P := conj pp with hP
  have hP' : conj P = pp := by rw [hP, Complex.conj_conj]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j
  · simp [← hP]
    linear_combination (pp * P * qq ^ 2) * h4 + (pp * P + qq ^ 2 + 1) * h1
  · simp [← hP]
    ring
  · simp [← hP]
    linear_combination (- P ^ 2 * qq ^ 2) * h4
  · simp [← hP, hP']
    ring
  · simp [← hP, hP']
    linear_combination (2 * pp * P * qq ^ 2) * h4 + (pp * P + qq ^ 2 + 1) * h1
  · simp [← hP, hP']
    ring
  · simp [← hP, hP']
    linear_combination (- pp ^ 2 * qq ^ 2) * h4
  · simp [← hP, hP']
    ring
  · simp [← hP, hP']
    linear_combination (pp * P * qq ^ 2) * h4 + (pp * P + qq ^ 2 + 1) * h1

lemma RG_mem_unitary {a b : M3} (h : Good a b) (ha : star a * a = 1) (hb : star b * b = 1)
    (κ : Γ →* G) : (fun γ => RG h (κ γ)) ∈ UnitaryReps Γ 3 :=
  ⟨RG_linear h κ, fun γ => RG_unitary h ha hb (κ γ)⟩

end Path

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate Matrix

section Obstruction1

/-- An invariant line gives a common eigenvector. -/
lemma eigen_of_line {P Q : M3} (V : Submodule ℂ (Fin 3 → ℂ)) (h : Module.finrank ℂ V = 1)
    (hP : ∀ v ∈ V, P *ᵥ v ∈ V) (hQ : ∀ v ∈ V, Q *ᵥ v ∈ V) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ x : ℂ, P *ᵥ v = x • v) ∧ ∃ y : ℂ, Q *ᵥ v = y • v := by
  obtain ⟨⟨v, hv⟩, hne, hsp⟩ := finrank_eq_one_iff'.mp h
  refine ⟨v, fun h0 => hne (Subtype.ext h0), ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hsp ⟨P *ᵥ v, hP v hv⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · obtain ⟨c, hc⟩ := hsp ⟨Q *ᵥ v, hQ v hv⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- A nonscalar matrix commuting with two matrices gives a common eigenvector. -/
lemma common_eigen {N P Q : M3} (hP : N * P = P * N) (hQ : N * Q = Q * N)
    (hN : ∀ ν : ℂ, N ≠ ν • (1 : M3)) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ x : ℂ, P *ᵥ v = x • v) ∧ ∃ y : ℂ, Q *ᵥ v = y • v := by
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin N)
  let L : M3 := N - ν • (1 : M3)
  have hL : ∀ v, L *ᵥ v = N *ᵥ v - ν • v := by
    intro v
    simp only [L, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have cP : L * P = P * L := by
    simp only [L, sub_mul, mul_sub, hP, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have cQ : L * Q = Q * L := by
    simp only [L, sub_mul, mul_sub, hQ, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := Matrix.mulVecLin L
  have hf : ∀ v, f v = L *ᵥ v := fun v => rfl
  have h3 : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) = 3 := by
    rw [LinearMap.finrank_range_add_finrank_ker]
    simp
  have hker : Module.finrank ℂ (LinearMap.ker f) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
    have h1 : v ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, hf, hL]
      have := hv.apply_eq_smul
      rw [Matrix.mulVecLin_apply] at this
      rw [this, sub_self]
    rw [h0, Submodule.mem_bot] at h1
    exact hv.2 h1
  have hran : Module.finrank ℂ (LinearMap.range f) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    apply hN ν
    have h1 : L = 0 := by
      apply Matrix.mulVec_injective
      funext v
      have := congrArg (fun g => g v) h0
      simpa [hf] using this
    exact sub_eq_zero.mp h1
  have hcases : Module.finrank ℂ (LinearMap.range f) = 1 ∨
      Module.finrank ℂ (LinearMap.ker f) = 1 := by omega
  rcases hcases with h | h
  · refine eigen_of_line _ h ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨P *ᵥ v, ?_⟩
      rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cP]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Q *ᵥ v, ?_⟩
      rw [hf, hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cQ]
  · refine eigen_of_line _ h ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker, hf] at hv ⊢
      rw [Matrix.mulVec_mulVec, cP, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    · intro v hv
      rw [LinearMap.mem_ker, hf] at hv ⊢
      rw [Matrix.mulVec_mulVec, cQ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- The twist invariant. -/
noncomputable def jinv (M : M3) : ℂ := M.trace ^ 3 * conj M.det

/-- The finite set of possible values. -/
def Fset : Set ℂ := Set.range fun r : rootsOfUnity 11 ℂ × rootsOfUnity 11 ℂ × rootsOfUnity 11 ℂ =>
  (((r.1 : ℂˣ) : ℂ) + ((r.2.1 : ℂˣ) : ℂ) + ((r.2.2 : ℂˣ) : ℂ)) ^ 3 *
    conj (((r.1 : ℂˣ) : ℂ) * ((r.2.1 : ℂˣ) : ℂ) * ((r.2.2 : ℂˣ) : ℂ))

lemma Fset_finite : Fset.Finite := Set.finite_range _

lemma root_mem {M : M3} (hM : M ^ 11 = 1) {r : ℂ} (hr : r ∈ M.charpoly.roots) : r ^ 11 = 1 := by
  have h1 : r ∈ spectrum ℂ M := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots'.mp hr).2
  have h2 := spectrum.pow_mem_pow M 11 h1
  rw [hM, spectrum.one_eq] at h2
  exact h2

lemma jinv_mem_of_pow {M : M3} (hM : M ^ 11 = 1) : jinv M ∈ Fset := by
  have hcard : Multiset.card M.charpoly.roots = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp hcard
  have hx : x ^ 11 = 1 := root_mem hM (by rw [hxyz]; simp)
  have hy : y ^ 11 = 1 := root_mem hM (by rw [hxyz]; simp)
  have hz : z ^ 11 = 1 := root_mem hM (by rw [hxyz]; simp)
  have ht : M.trace = x + y + z := by
    rw [Matrix.trace_eq_sum_roots_charpoly, hxyz]
    simp [add_assoc]
  have hd : M.det = x * y * z := by
    rw [Matrix.det_eq_prod_roots_charpoly, hxyz]
    simp [mul_assoc]
  refine ⟨(rootsOfUnity.mkOfPowEq x hx, rootsOfUnity.mkOfPowEq y hy,
    rootsOfUnity.mkOfPowEq z hz), ?_⟩
  simp only [rootsOfUnity.coe_mkOfPowEq]
  rw [jinv, ht, hd]

lemma det_norm {M : M3} (hM : star M * M = 1) : conj M.det * M.det = 1 := by
  have h := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h
  exact h

lemma jinv_smul (c : ℂ) (M : M3) : jinv (c • M) = (c * conj c) ^ 3 * jinv M := by
  rw [jinv, jinv, Matrix.trace_smul, Matrix.det_smul, smul_eq_mul]
  simp only [Fintype.card_fin, map_mul, map_pow]
  ring

lemma jinv_mem {M : M3} (hM : star M * M = 1) {ν : ℂ} (hν : M ^ 11 = ν • (1 : M3)) :
    jinv M ∈ Fset := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq ν (n := 11) (by norm_num)
  have h1 : conj ν ^ 3 * ν ^ 3 = 1 := by
    have h2 := det_norm hM
    have h3 : (M ^ 11).det = ν ^ 3 := by
      rw [hν, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    rw [Matrix.det_pow] at h3
    rw [← map_pow, ← h3, map_pow, ← mul_pow, h2, one_pow]
  have h4 : conj μ * μ = 1 := by
    have h5 : ‖μ‖ ^ 66 = 1 := by
      have h6 : (((‖μ‖ ^ 66 : ℝ)) : ℂ) = 1 := by
        have h7 : ((‖μ‖ ^ 2 : ℝ) : ℂ) = conj μ * μ := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (((‖μ‖ ^ 66 : ℝ)) : ℂ) = (((‖μ‖ ^ 2 : ℝ)) : ℂ) ^ 33 := by push_cast; ring
          _ = conj (μ ^ 11) ^ 3 * (μ ^ 11) ^ 3 := by rw [h7, map_pow]; ring
          _ = 1 := by rw [hμ, h1]
      exact_mod_cast h6
    have h8 : ‖μ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h5
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h8]
    norm_num
  have h9 : (conj μ • M) ^ 11 = 1 := by
    rw [smul_pow, hν, smul_smul, ← hμ, ← mul_pow, h4, one_pow, one_smul]
  have h10 := jinv_mem_of_pow h9
  rw [jinv_smul, Complex.conj_conj, h4, one_pow, one_mul] at h10
  exact h10

end Obstruction1

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate Matrix

section Obstruction2

lemma ze38 : ze ^ 3 + ze ^ 8 = ((2 * (2 * ca ^ 2 - 1) : ℝ) : ℂ) := by
  rw [ze3, ze8]
  push_cast
  ring

/-- Trace of the standard unitary type. -/
noncomputable def trv (k l : ℕ) : ℂ := 1 + ze ^ k + ze ^ l

lemma trv_conj {k l : ℕ} (h : k + l = 11) : conj (trv k l) = trv k l := by
  rw [trv, map_add, map_add, map_one, ze_conj_pow k l (by rw [h]), ze_conj_pow l k (by
    rw [add_comm, h])]
  ring

lemma ze_mul_eq {k l : ℕ} (h : k + l = 11) : ze ^ k * ze ^ l = 1 := by
  rw [← pow_add, h, ze_pow]

lemma trv_ne {k l : ℕ} (h : k + l = 11) : trv k l ≠ 0 := by
  intro h0
  rw [trv] at h0
  have h1 := ze_mul_eq h
  have h2 := ze_pow_pow k
  set x := ze ^ k
  set y := ze ^ l
  have h3 : x ^ 3 = 1 := by
    have : x ^ 2 + x + 1 = 0 := by linear_combination x * h0 - h1
    linear_combination (x - 1) * this
  have h4 : x = 1 := by
    calc x = x * x ^ 11 := by rw [h2, mul_one]
      _ = (x ^ 3) ^ 4 := by ring
      _ = 1 := by rw [h3, one_pow]
  rw [h4, one_mul] at h1
  rw [h4, h1] at h0
  norm_num at h0

lemma trace_adj (M : M3) : M.adjugate.trace = e2 M := by
  rw [Matrix.adjugate_fin_three, trace3, e2]
  simp
  ring

lemma e2_unitary {M : M3} (hM : star M * M = 1) (hd : M.det = 1) : e2 M = conj M.trace := by
  have h1 : M.adjugate = star M := by
    calc M.adjugate = star M * M * M.adjugate := by rw [hM, one_mul]
      _ = star M := by rw [mul_assoc, Matrix.mul_adjugate, hd, one_smul, mul_one]
  rw [← trace_adj, h1, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

/-- Normal form up to a scalar twist. -/
lemma normal_form {M : M3} (hM : star M * M = 1) {k l : ℕ} (h : k + l = 11)
    (hj : jinv M = trv k l ^ 3) : ∃ (μ : ℂ) (M0 : M3), conj μ * μ = 1 ∧ M = μ • M0 ∧
      star M0 * M0 = 1 ∧ M0.trace = trv k l ∧ M0.det = 1 := by
  have hne := trv_ne h
  have hd := det_norm hM
  let μ : ℂ := M.trace / trv k l
  have h1 : M.trace = μ * trv k l := (div_mul_cancel₀ _ hne).symm
  have h2 : μ ^ 3 = M.det := by
    have h3 : M.trace ^ 3 = trv k l ^ 3 * M.det := by
      rw [← hj, jinv, mul_assoc, hd, mul_one]
    rw [h1, mul_pow, mul_comm] at h3
    exact mul_left_cancel₀ (pow_ne_zero 3 hne) h3
  have h4 : conj μ * μ = 1 := by
    have h5 : ‖μ‖ ^ 6 = 1 := by
      have h6 : (((‖μ‖ ^ 6 : ℝ)) : ℂ) = 1 := by
        have h7 : ((‖μ‖ ^ 2 : ℝ) : ℂ) = conj μ * μ := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (((‖μ‖ ^ 6 : ℝ)) : ℂ) = (((‖μ‖ ^ 2 : ℝ)) : ℂ) ^ 3 := by push_cast; ring
          _ = conj (μ ^ 3) * μ ^ 3 := by rw [h7, map_pow]; ring
          _ = 1 := by rw [h2, hd]
      exact_mod_cast h6
    have h8 : ‖μ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h5
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h8]
    norm_num
  have h9 : μ * conj μ = 1 := by rw [mul_comm, h4]
  refine ⟨μ, conj μ • M, h4, ?_, ?_, ?_, ?_⟩
  · rw [smul_smul, h9, one_smul]
  · rw [star_smul, smul_mul_smul_comm, hM]
    change (conj (conj μ) * conj μ) • (1 : M3) = 1
    rw [Complex.conj_conj, h9, one_smul]
  · rw [Matrix.trace_smul, smul_eq_mul, h1, ← mul_assoc, h4, one_mul]
  · rw [Matrix.det_smul, Fintype.card_fin, ← h2, ← mul_pow, h4, one_pow]

lemma type_e2 {M : M3} {k l : ℕ} (h : k + l = 11) (hM : star M * M = 1)
    (ht : M.trace = trv k l) (hd : M.det = 1) :
    e2 M = 1 * ze ^ k + 1 * ze ^ l + ze ^ k * ze ^ l := by
  rw [e2_unitary hM hd, ht, trv_conj h, ze_mul_eq h, trv]
  ring

lemma type_pow {M : M3} {k l : ℕ} (h : k + l = 11) (hk : 0 < k) (hkl : k < l)
    (hM : star M * M = 1) (ht : M.trace = trv k l) (hd : M.det = 1) : M ^ 11 = 1 :=
  pow11 (one_pow 11) (ze_pow_pow k) (ze_pow_pow l) (one_ne_ze (by omega) (by omega))
    (one_ne_ze (by omega) (by omega)) (ze_ne (by omega) (by omega) (by omega)) ht
    (type_e2 h hM ht hd) (by rw [hd, one_mul, ze_mul_eq h])

lemma type_eigen {M : M3} {k l : ℕ} (h : k + l = 11) (hM : star M * M = 1)
    (ht : M.trace = trv k l) (hd : M.det = 1) {v : Fin 3 → ℂ} (hv : v ≠ 0) {x : ℂ}
    (hx : M *ᵥ v = x • v) : x = ze ^ 0 ∨ x = ze ^ k ∨ x = ze ^ l := by
  have h1 := cayley_factor (r1 := 1) ht (type_e2 h hM ht hd) (by rw [hd, one_mul, ze_mul_eq h])
  have h2 : ∀ r : ℂ, (M - algebraMap ℂ M3 r) *ᵥ v = (x - r) • v := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hx, sub_smul]
  have h3 : ((x - ze ^ l) * ((x - ze ^ k) * (x - 1))) • v = 0 := by
    have h4 := congrArg (fun N : M3 => N *ᵥ v) h1
    simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul] at h4
    rw [← h4]
    simp only [smul_smul]
  have h5 := (smul_eq_zero.mp h3).resolve_right hv
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact Or.inr (Or.inr (sub_eq_zero.mp h6))
  · rcases mul_eq_zero.mp h6 with h7 | h7
    · exact Or.inr (Or.inl (sub_eq_zero.mp h7))
    · left
      rw [pow_zero]
      exact sub_eq_zero.mp h7

/-- The operator norm is bounded by the Frobenius norm. -/
lemma frob_bound (T : M3) (v : Fin 3 → ℂ) (s : ℂ) (h : T *ᵥ v = s • v) (hv : v ≠ 0) :
    ‖s‖ ^ 2 ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
  have hB : 0 < ∑ j, ‖v j‖ ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (funext hcon)
    refine lt_of_lt_of_le (b := ‖v j‖ ^ 2) (by positivity) ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  have h1 : ∀ i, ‖s‖ ^ 2 * ‖v i‖ ^ 2 ≤ (∑ j, ‖T i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
    intro i
    have h2 : s * v i = ∑ j, T i j * v j := by
      have := congrFun h i
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      rfl
    calc ‖s‖ ^ 2 * ‖v i‖ ^ 2 = ‖s * v i‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ = ‖∑ j, T i j * v j‖ ^ 2 := by rw [h2]
      _ ≤ (∑ j, ‖T i j‖ * ‖v j‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ‖s‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ∑ j, ‖T i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h1 i
  exact le_of_mul_le_mul_right h3 hB

lemma trace_star_mul (T : M3) : (star T * T).trace = ((∑ i, ∑ j, ‖T i j‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]
  push_cast
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.star_apply]
  have := h1 (T i j)
  push_cast at this
  exact this

end Obstruction2

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate Matrix

section Obstruction3

lemma cos_ineq : (2 * cg ^ 2 - 1) < (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) -
    (2 * sa * ca) * (2 * sb * cb) := by
  have e : (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) - (2 * sa * ca) * (2 * sb * cb) =
      Real.cos (8 * Real.pi / 11) := by
    rw [ca, cb, sa, sb, ← Real.cos_two_mul, ← Real.cos_two_mul, ← Real.sin_two_mul,
      ← Real.sin_two_mul, ← Real.cos_add, ← Real.cos_two_pi_sub]
    congr 1
    ring
  rw [e, cg, ← Real.cos_two_mul]
  exact cos_lt (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Unitary matrices of the three types cannot have a common fixed vector. -/
lemma no_fixed {P Q : M3} (hP : star P * P = 1) (hQ : star Q * Q = 1)
    (tP : P.trace = trv 3 8) (tQ : Q.trace = trv 4 7) (tS : (P * Q).trace = trv 5 6)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (eP : P *ᵥ v = v) (eQ : Q *ᵥ v = v) : False := by
  have k1 := cos_ineq
  have k3 : (2 * sa * ca) ^ 2 + (2 * ca ^ 2 - 1) ^ 2 = 1 := by
    linear_combination (4 * ca ^ 2) * sa_sq
  have k4 : (2 * sb * cb) ^ 2 + (2 * cb ^ 2 - 1) ^ 2 = 1 := by
    linear_combination (4 * cb ^ 2) * sb_sq
  have hSA : 0 < 2 * sa * ca := by
    have := sa_pos
    have := ca_pos
    positivity
  have hSB : 0 < 2 * sb * cb := by
    have := sb_pos
    have := cb_pos
    positivity
  have wP : trv 3 8 = ((1 + 2 * (2 * ca ^ 2 - 1) : ℝ) : ℂ) := by
    rw [trv, add_assoc, ze38]
    push_cast
    ring
  have wQ : trv 4 7 = ((1 + 2 * (2 * cb ^ 2 - 1) : ℝ) : ℂ) := by
    rw [trv, add_assoc, ze47]
    push_cast
    ring
  have wS : trv 5 6 = ((1 + 2 * (2 * cg ^ 2 - 1) : ℝ) : ℂ) := by
    rw [trv, add_assoc, ze56]
    push_cast
    ring
  set A := 2 * ca ^ 2 - 1
  set S := 2 * sa * ca
  set S' := 2 * sb * cb
  set C := 2 * cg ^ 2 - 1
  set B := 2 * cb ^ 2 - 1
  let c0 : ℝ := S'
  let c1 : ℝ := -(S * B + A * S')
  let c2 : ℝ := S
  let T : M3 := (c0 : ℂ) • (1 : M3) + (c1 : ℂ) • P + (c2 : ℂ) • (P * Q)
  have hT : T *ᵥ v = ((c0 + c1 + c2 : ℝ) : ℂ) • v := by
    have e3 : (P * Q) *ᵥ v = v := by rw [← Matrix.mulVec_mulVec, eQ, eP]
    simp only [T, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, eP, e3]
    rw [← add_smul, ← add_smul]
    push_cast
    rfl
  have h1 := frob_bound T v _ hT hv
  have h2 := trace_star_mul T
  have h3 : (star T * T).trace = ((3 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) + 2 * c0 * c1 * (1 + 2 * A) +
      2 * c0 * c2 * (1 + 2 * C) + 2 * c1 * c2 * (1 + 2 * B) : ℝ) : ℂ) := by
    have s1 : star T = (c0 : ℂ) • (1 : M3) + (c1 : ℂ) • star P + (c2 : ℂ) • star (P * Q) := by
      simp only [T, star_add, star_smul, star_one]
      simp only [RCLike.star_def, Complex.conj_ofReal]
    have m1 : star P * (P * Q) = Q := by rw [← mul_assoc, hP, one_mul]
    have m2 : star (P * Q) * P = star Q := by rw [star_mul, mul_assoc, hP, mul_one]
    have m3 : star (P * Q) * (P * Q) = 1 := by
      rw [star_mul, mul_assoc, m1, hQ]
    have m4 : star T * T = ((c0 : ℂ) ^ 2 + (c1 : ℂ) ^ 2 + (c2 : ℂ) ^ 2) • (1 : M3) +
        ((c0 : ℂ) * c1) • (P + star P) + ((c0 : ℂ) * c2) • (P * Q + star (P * Q)) +
        ((c1 : ℂ) * c2) • (Q + star Q) := by
      rw [s1]
      simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, m1, m2, m3,
        hP, smul_add, smul_smul]
      module
    have st : ∀ M : M3, (star M).trace = conj M.trace := by
      intro M
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
      rfl
    rw [m4]
    simp only [Matrix.trace_add, Matrix.trace_smul, st, tP, tQ, tS, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    rw [trv_conj (by norm_num), trv_conj (by norm_num), trv_conj (by norm_num), wP, wQ, wS]
    push_cast
    ring
  rw [h3] at h2
  have h4 : 3 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) + 2 * c0 * c1 * (1 + 2 * A) +
      2 * c0 * c2 * (1 + 2 * C) + 2 * c1 * c2 * (1 + 2 * B) = ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
    exact_mod_cast h2
  rw [← h4, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h5 : 3 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) + 2 * c0 * c1 * (1 + 2 * A) +
      2 * c0 * c2 * (1 + 2 * C) + 2 * c1 * c2 * (1 + 2 * B) - (c0 + c1 + c2) ^ 2 =
      4 * (S * S') * (C - (A * B - S * S')) := by
    simp only [c0, c1, c2]
    linear_combination (-2 * S' ^ 2) * k3 + (-2 * S ^ 2) * k4
  have h6 : 4 * (S * S') * (C - (A * B - S * S')) < 0 := by
    have : 0 < 4 * (S * S') := by positivity
    exact mul_neg_of_pos_of_neg this (by linarith)
  linarith

end Obstruction3

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate Matrix

section Obstruction4

/-- The relations satisfied by the images of the two rotation generators. -/
structure Trip (P Q : M3) : Prop where
  uP : star P * P = 1
  uQ : star Q * Q = 1
  comm : P ^ 11 * Q = Q * P ^ 11
  relQ : Q ^ 11 * P ^ 22 = 1
  relS : (P * Q) ^ 11 * P ^ 11 = 1

/-- A common eigenvector. -/
def CE (P Q : M3) : Prop :=
  ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ x : ℂ, P *ᵥ v = x • v) ∧ ∃ y : ℂ, Q *ᵥ v = y • v

lemma unitary_mul {P Q : M3} (hP : star P * P = 1) (hQ : star Q * Q = 1) :
    star (P * Q) * (P * Q) = 1 := by
  rw [star_mul, mul_assoc, ← mul_assoc (star P), hP, one_mul, hQ]

lemma smul_one_eq {c : ℂ} (h : c • (1 : M3) = 1) : c = 1 := by
  have := congrFun (congrFun h 0) 0
  simpa using this

lemma ze_index {i j k : ℕ} (h : ze ^ i * ze ^ j = ze ^ k) : (i + j) % 11 = k % 11 := by
  by_contra hne
  refine ze_ne (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hne ?_
  rw [ze_pow_mod ((i + j) % 11) (i + j) (Nat.mod_mod _ _), ze_pow_mod (k % 11) k (Nat.mod_mod _ _),
    pow_add, h]

/-- The first type has no common eigenvector. -/
lemma disjoint_main {P Q : M3} (T : Trip P Q) (h1 : jinv P = trv 3 8 ^ 3)
    (h2 : jinv Q = trv 4 7 ^ 3) (h3 : jinv (P * Q) = trv 5 6 ^ 3) (hv : CE P Q) : False := by
  obtain ⟨μ1, P0, n1, e1, u1, t1, d1⟩ := normal_form T.uP (by norm_num) h1
  obtain ⟨μ2, Q0, n2, e2, u2, t2, d2⟩ := normal_form T.uQ (by norm_num) h2
  obtain ⟨μ3, S0, n3, e3, u3, t3, d3⟩ :=
    normal_form (unitary_mul T.uP T.uQ) (by norm_num) h3
  have p1 := type_pow (by norm_num) (by norm_num) (by norm_num) u1 t1 d1
  have p2 := type_pow (by norm_num) (by norm_num) (by norm_num) u2 t2 d2
  have p3 := type_pow (by norm_num) (by norm_num) (by norm_num) u3 t3 d3
  have q1 : P ^ 11 = μ1 ^ 11 • (1 : M3) := by rw [e1, smul_pow, p1]
  have q2 : Q ^ 11 = μ2 ^ 11 • (1 : M3) := by rw [e2, smul_pow, p2]
  have q3 : (P * Q) ^ 11 = μ3 ^ 11 • (1 : M3) := by rw [e3, smul_pow, p3]
  have q4 : P ^ 22 = μ1 ^ 22 • (1 : M3) := by
    rw [show 22 = 11 * 2 by norm_num, pow_mul, q1, smul_pow, one_pow, ← pow_mul]
  have r2 : μ2 ^ 11 * μ1 ^ 22 = 1 := by
    have := T.relQ
    rw [q2, q4, smul_mul_smul_comm, one_mul] at this
    exact smul_one_eq this
  have r3 : μ3 ^ 11 * μ1 ^ 11 = 1 := by
    have := T.relS
    rw [q3, q1, smul_mul_smul_comm, one_mul] at this
    exact smul_one_eq this
  have r1 : (μ1 * μ2) ^ 3 = μ3 ^ 3 := by
    have a1 : P.det = μ1 ^ 3 := by rw [e1, Matrix.det_smul, d1, Fintype.card_fin, mul_one]
    have a2 : Q.det = μ2 ^ 3 := by rw [e2, Matrix.det_smul, d2, Fintype.card_fin, mul_one]
    have a3 : (P * Q).det = μ3 ^ 3 := by rw [e3, Matrix.det_smul, d3, Fintype.card_fin, mul_one]
    rw [← a3, Matrix.det_mul, a1, a2, mul_pow]
  have z1 : μ1 ≠ 0 := right_ne_zero_of_mul_eq_one n1
  have z3 : μ3 ≠ 0 := right_ne_zero_of_mul_eq_one n3
  have r4 : (μ1 * μ2) ^ 11 = μ3 ^ 11 := by
    have : μ1 ^ 11 ≠ 0 := pow_ne_zero _ z1
    apply mul_right_cancel₀ this
    rw [r3, ← r2]
    ring
  have r5 : μ1 * μ2 = μ3 := by
    have : μ3 ^ 11 ≠ 0 := pow_ne_zero _ z3
    apply mul_right_cancel₀ this
    calc μ1 * μ2 * μ3 ^ 11 = (μ1 * μ2) ^ 12 := by rw [← r4]; ring
      _ = ((μ1 * μ2) ^ 3) ^ 4 := by ring
      _ = μ3 * μ3 ^ 11 := by rw [r1]; ring
  have hS : S0 = P0 * Q0 := by
    have b1 : μ3 • S0 = μ3 • (P0 * Q0) := by
      rw [← e3, e1, e2, smul_mul_smul_comm, r5]
    exact smul_right_injective _ z3 b1
  obtain ⟨v, hv0, ⟨x, hx⟩, y, hy⟩ := hv
  have w1 : P0 *ᵥ v = (conj μ1 * x) • v := by
    have : P0 = conj μ1 • P := by rw [e1, smul_smul, n1, one_smul]
    rw [this, Matrix.smul_mulVec, hx, smul_smul]
  have w2 : Q0 *ᵥ v = (conj μ2 * y) • v := by
    have : Q0 = conj μ2 • Q := by rw [e2, smul_smul, n2, one_smul]
    rw [this, Matrix.smul_mulVec, hy, smul_smul]
  have w3 : S0 *ᵥ v = (conj μ1 * x * (conj μ2 * y)) • v := by
    rw [hS, ← Matrix.mulVec_mulVec, w2, Matrix.mulVec_smul, w1, smul_smul, mul_comm]
  have c1 := type_eigen (by norm_num) u1 t1 d1 hv0 w1
  have c2 := type_eigen (by norm_num) u2 t2 d2 hv0 w2
  have c3 := type_eigen (by norm_num) u3 t3 d3 hv0 w3
  have key : conj μ1 * x = 1 ∧ conj μ2 * y = 1 := by
    rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2 <;>
      rcases c3 with c3 | c3 | c3 <;> rw [c1, c2] at c3 <;>
      first
      | (exfalso; have := ze_index c3; omega)
      | exact ⟨by rw [c1, pow_zero], by rw [c2, pow_zero]⟩
  rw [key.1, one_smul] at w1
  rw [key.2, one_smul] at w2
  exact no_fixed u1 u2 t1 t2 (by rw [← hS, t3]) hv0 w1 w2

/-- Without a common eigenvector the invariants take finitely many values. -/
lemma cover_main {P Q : M3} (T : Trip P Q) :
    CE P Q ∨ (jinv P ∈ Fset ∧ jinv Q ∈ Fset ∧ jinv (P * Q) ∈ Fset) := by
  by_cases h : ∀ ν : ℂ, P ^ 11 ≠ ν • (1 : M3)
  · left
    exact common_eigen ((Commute.refl P).pow_left 11) T.comm h
  · right
    push Not at h
    obtain ⟨ν, hν⟩ := h
    have q4 : P ^ 22 = ν ^ 2 • (1 : M3) := by
      rw [show 22 = 11 * 2 by norm_num, pow_mul, hν, smul_pow, one_pow]
    have r2 := T.relQ
    have r3 := T.relS
    rw [q4, mul_smul_comm, mul_one] at r2
    rw [hν, mul_smul_comm, mul_one] at r3
    have hν0 : ν ≠ 0 := by
      rintro rfl
      rw [zero_smul] at r3
      exact zero_ne_one r3
    have s2 : Q ^ 11 = (ν ^ 2)⁻¹ • (1 : M3) := by
      rw [← r2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hν0), one_smul]
    have s3 : (P * Q) ^ 11 = ν⁻¹ • (1 : M3) := by
      rw [← r3, smul_smul, inv_mul_cancel₀ hν0, one_smul]
    exact ⟨jinv_mem T.uP hν, jinv_mem T.uQ s2, jinv_mem (unitary_mul T.uP T.uQ) s3⟩

/-- A closed form of the eigenvector condition. -/
def EV (M : M3) (v : Fin 3 → ℂ) : Prop :=
  (star v ⬝ᵥ (M *ᵥ v)) • v = (star v ⬝ᵥ v) • (M *ᵥ v)

lemma EV_of {M : M3} {v : Fin 3 → ℂ} {x : ℂ} (h : M *ᵥ v = x • v) : EV M v := by
  rw [EV, h, dotProduct_smul, smul_smul, smul_eq_mul, mul_comm]

open scoped ComplexOrder in
lemma of_EV {M : M3} {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : EV M v) : ∃ x : ℂ, M *ᵥ v = x • v := by
  have h0 : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.mp h)
  refine ⟨(star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ (M *ᵥ v)), ?_⟩
  rw [mul_smul, show (star v ⬝ᵥ (M *ᵥ v)) • v = (star v ⬝ᵥ v) • (M *ᵥ v) from h, smul_smul,
    inv_mul_cancel₀ h0, one_smul]

lemma CE_iff {P Q : M3} :
    CE P Q ↔ ∃ v : Metric.sphere (0 : Fin 3 → ℂ) 1, EV P v.1 ∧ EV Q v.1 := by
  constructor
  · rintro ⟨v, hv, ⟨x, hx⟩, y, hy⟩
    have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ h0]
    · refine EV_of (x := x) ?_
      rw [Matrix.mulVec_smul, hx, smul_comm]
    · refine EV_of (x := y) ?_
      rw [Matrix.mulVec_smul, hy, smul_comm]
  · rintro ⟨⟨v, hv⟩, h1, h2⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
    exact ⟨v, hv0, of_EV hv0 h1, of_EV hv0 h2⟩

lemma EV_closed {T : Type*} [TopologicalSpace T] {M : T → M3} {v : T → Fin 3 → ℂ}
    (hM : Continuous M) (hv : Continuous v) : IsClosed {t | EV (M t) (v t)} := by
  have h1 : Continuous fun t => M t *ᵥ v t := hM.matrix_mulVec hv
  have h2 : Continuous fun t => star (v t) := hv.star
  exact isClosed_eq ((h2.dotProduct h1).smul hv) ((h2.dotProduct hv).smul h1)

lemma CE_closed {T : Type*} [TopologicalSpace T] {P Q : T → M3} (hP : Continuous P)
    (hQ : Continuous Q) : IsClosed {t | CE (P t) (Q t)} := by
  have : CompactSpace (Metric.sphere (0 : Fin 3 → ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h1 : IsClosed {p : Metric.sphere (0 : Fin 3 → ℂ) 1 × T | EV (P p.2) p.1.1 ∧
      EV (Q p.2) p.1.1} :=
    (EV_closed (hP.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).inter
      (EV_closed (hQ.comp continuous_snd) (continuous_subtype_val.comp continuous_fst))
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  convert h2 using 1
  ext t
  simp only [Set.mem_ofPred_eq, CE_iff, Set.mem_image, Prod.exists, exists_eq_right]

lemma jinv_continuous : Continuous jinv := by
  have h1 : Continuous fun M : M3 => M.trace := continuous_id.matrix_trace
  have h2 : Continuous fun M : M3 => M.det := continuous_id.matrix_det
  exact (h1.pow 3).mul (Complex.continuous_conj.comp h2)

/-- The connectedness argument. -/
lemma obstruction {T : Type*} [TopologicalSpace T] {U : Set T} {P Q : T → M3} (hP : Continuous P)
    (hQ : Continuous Q) (hU : ∀ t ∈ U, Trip (P t) (Q t)) {ρ σ : T} (hρ : ρ ∈ U)
    (h1 : jinv (P ρ) = trv 3 8 ^ 3) (h2 : jinv (Q ρ) = trv 4 7 ^ 3)
    (h3 : jinv (P ρ * Q ρ) = trv 5 6 ^ 3) (hσ : CE (P σ) (Q σ)) :
    σ ∉ connectedComponentIn U ρ := by
  intro hmem
  have cP : Continuous fun t => jinv (P t) := jinv_continuous.comp hP
  have cQ : Continuous fun t => jinv (Q t) := jinv_continuous.comp hQ
  have cS : Continuous fun t => jinv (P t * Q t) := jinv_continuous.comp (hP.mul hQ)
  let K1 : Set T := {t | jinv (P t) = trv 3 8 ^ 3} ∩ ({t | jinv (Q t) = trv 4 7 ^ 3} ∩
    {t | jinv (P t * Q t) = trv 5 6 ^ 3})
  let K2 : Set T := {t | CE (P t) (Q t)} ∪
    ((fun t => jinv (P t)) ⁻¹' (Fset \ {trv 3 8 ^ 3}) ∪
    ((fun t => jinv (Q t)) ⁻¹' (Fset \ {trv 4 7 ^ 3}) ∪
    (fun t => jinv (P t * Q t)) ⁻¹' (Fset \ {trv 5 6 ^ 3})))
  have hK1 : IsClosed K1 := (isClosed_eq cP continuous_const).inter
    ((isClosed_eq cQ continuous_const).inter (isClosed_eq cS continuous_const))
  have fin : ∀ z : ℂ, IsClosed (Fset \ {z}) := fun z => (Fset_finite.subset Set.sdiff_subset).isClosed
  have hK2 : IsClosed K2 := (CE_closed hP hQ).union (((fin _).preimage cP).union
    (((fin _).preimage cQ).union ((fin _).preimage cS)))
  have hsub := connectedComponentIn_subset U ρ
  have hcov : connectedComponentIn U ρ ⊆ K1 ∪ K2 := by
    intro t ht
    rcases cover_main (hU t (hsub ht)) with h | ⟨f1, f2, f3⟩
    · exact Or.inr (Or.inl h)
    · by_cases e1 : jinv (P t) = trv 3 8 ^ 3
      · by_cases e2 : jinv (Q t) = trv 4 7 ^ 3
        · by_cases e3 : jinv (P t * Q t) = trv 5 6 ^ 3
          · exact Or.inl ⟨e1, e2, e3⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f3, e3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f2, e2⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨f1, e1⟩))
  obtain ⟨t, ht, ⟨e1, e2, e3⟩, k2⟩ := isPreconnected_closed_iff.mp
    isPreconnected_connectedComponentIn K1 K2 hK1 hK2 hcov
    ⟨ρ, mem_connectedComponentIn hρ, h1, h2, h3⟩ ⟨σ, hmem, Or.inl hσ⟩
  rcases k2 with k2 | k2 | k2 | k2
  · exact disjoint_main (hU t (hsub ht)) e1 e2 e3 k2
  · exact k2.2 e1
  · exact k2.2 e2
  · exact k2.2 e3

end Obstruction4

end MO347925

namespace MO347925

open Complex (I)
open scoped ComplexConjugate Matrix
open OMA.S_mo_347925 (LinearReps UnitaryReps)

section Final

lemma ga_pow (g : G) (n : ℕ) : ga (g ^ n) = n * ga g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ga_mul, ih]
    push_cast
    ring

lemma gb_pow (g : G) (n : ℕ) : gb (g ^ n) = n * gb g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, gb_mul, ih]
    push_cast
    ring

lemma rot_pow {i j : Fin 3} (h : i ≠ j) : (csW.simple i * csW.simple j) ^ 11 = 1 := by
  have := csW.simple_mul_simple_pow i j
  rwa [cm_ne h] at this

lemma gw_g1_pow : gw g1 ^ 11 = 1 := by
  rw [g1, gw_mkG]
  exact rot_pow (by decide)

lemma gw_g2_pow : gw g2 ^ 11 = 1 := by
  rw [g2, gw_mkG]
  exact rot_pow (by decide)

lemma gw_g12_pow : (gw g1 * gw g2) ^ 11 = 1 := by
  have h : csW.simple 1 * csW.simple 2 * (csW.simple 2 * csW.simple 0) =
      csW.simple 1 * csW.simple 0 := by
    rw [mul_assoc, csW.simple_mul_simple_cancel_left]
  rw [g1, g2, gw_mkG, gw_mkG, h]
  exact rot_pow (by decide)

lemma rel_comm : g1 ^ 11 * g2 = g2 * g1 ^ 11 := by
  refine G_ext ?_ ?_ ?_
  · rw [map_mul, map_mul, map_pow, gw_g1_pow, one_mul, mul_one]
  · rw [ga_mul, ga_mul, add_comm]
  · rw [gb_mul, gb_mul, add_comm]

lemma rel_two : g2 ^ 11 * g1 ^ 22 = 1 := by
  refine G_ext ?_ ?_ ?_
  · rw [map_mul, map_pow, map_pow, gw_g2_pow, one_mul, map_one, show 22 = 11 * 2 by norm_num,
      pow_mul, gw_g1_pow, one_pow]
  · rw [ga_mul, ga_pow, ga_pow, ga_one, g1, g2, ga_mkG, ga_mkG]
    norm_num
  · rw [gb_mul, gb_pow, gb_pow, gb_one, g1, g2, gb_mkG, gb_mkG]
    norm_num

lemma rel_three : (g1 * g2) ^ 11 * g1 ^ 11 = 1 := by
  refine G_ext ?_ ?_ ?_
  · rw [map_mul, map_pow, map_pow, map_mul, gw_g12_pow, gw_g1_pow, one_mul, map_one]
  · rw [ga_mul, ga_pow, ga_pow, ga_mul, ga_one, g1, g2, ga_mkG, ga_mkG]
    norm_num
  · rw [gb_mul, gb_pow, gb_pow, gb_mul, gb_one, g1, g2, gb_mkG, gb_mkG]
    norm_num

lemma trip_of_unitary {Γ : Type} [Group Γ] (κ : Γ ≃* G) {f : Γ → M3} (hf : f ∈ UnitaryReps Γ 3) :
    Trip (f (κ.symm g1)) (f (κ.symm g2)) := by
  obtain ⟨⟨h1, hm, -⟩, hu⟩ := hf
  have hp : ∀ (γ : Γ) (n : ℕ), f γ ^ n = f (γ ^ n) := by
    intro γ n
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ n ih => rw [pow_succ, pow_succ, hm, ih]
  refine ⟨hu _, hu _, ?_, ?_, ?_⟩
  · rw [hp, ← hm, ← hm, ← map_pow, ← map_mul, ← map_mul, rel_comm]
  · rw [hp, hp, ← hm, ← map_pow, ← map_pow, ← map_mul, rel_two, map_one, h1]
  · rw [← hm, hp, hp, ← hm, ← map_mul, ← map_pow, ← map_pow, ← map_mul, rel_three, map_one, h1]

lemma jinv_of {M : M3} {k l : ℕ} (ht : M.trace = trv k l) (hd : M.det = 1) :
    jinv M = trv k l ^ 3 := by
  rw [jinv, ht, hd, map_one, mul_one]

lemma A0_type : jinv A0 = trv 3 8 ^ 3 := by
  refine jinv_of ?_ ?_
  · rw [A0, Matrix.trace_diagonal, Fin.sum_univ_three, trv]
    change ze ^ 3 + 1 + ze ^ 8 = _
    ring
  · rw [A0, Matrix.det_diagonal, Fin.prod_univ_three]
    change ze ^ 3 * 1 * ze ^ 8 = _
    linear_combination ze_pow

lemma F1_type : jinv (F1 t0) = trv 4 7 ^ 3 := by
  refine jinv_of ?_ ?_
  · rw [F1, BB_trace, L1', trv]
    ring
  · exact BB_det (XX_ne_zero t0) dd_ne (gg_add t0) (gg_mul t0)

lemma A0F1_type : jinv (A0 * F1 t0) = trv 5 6 ^ 3 := by
  refine jinv_of ?_ ?_
  · have h2 := L2' t0
    rw [A0, trace_diag3_mul, trv]
    have e0 : F1 t0 0 0 = XX t0 := rfl
    have e1 : F1 t0 1 1 = (t0 : ℂ) - 1 := rfl
    have e2 : F1 t0 2 2 = conj (XX t0) := rfl
    rw [e0, e1, e2]
    linear_combination h2
  · rw [A0, det_diag3_mul, F1, BB_det (XX_ne_zero t0) dd_ne (gg_add t0) (gg_mul t0)]
    linear_combination ze_pow

lemma diag_CE {a1 a2 a3 b1 b2 b3 : ℂ} :
    CE (Matrix.diagonal ![a1, a2, a3]) (Matrix.diagonal ![b1, b2, b3]) := by
  have key : ∀ c1 c2 c3 : ℂ, (Matrix.diagonal ![c1, c2, c3] : M3) *ᵥ (Pi.single 0 1) =
      c1 • (Pi.single 0 1 : Fin 3 → ℂ) := by
    intro c1 c2 c3
    funext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp
  refine ⟨Pi.single 0 1, ?_, ⟨a1, key _ _ _⟩, b1, key _ _ _⟩
  intro h
  have := congrFun h 0
  simp at this

/-- The fundamental group of the compact complex surface. -/
noncomputable def kap (m : MM) : FundamentalGroup MM m ≃* G :=
  (pr_cov.fundamentalGroupEquiv ⟨lft m, pr_lft m⟩).trans (MulEquiv.inv' G).symm

end Final

end MO347925

open MO347925 in
/-- Two components of the unitary representation space inside one linear component. -/
theorem OMA.solution : type_of% @OMA.S_mo_347925.main := by
  let m : MM := pr default
  let κ : FundamentalGroup MM m ≃* G := kap m
  have u1 := RG_mem_unitary (good_F1 t0) A0_unitary F1_unitary κ.toMonoidHom
  have u2 := RG_mem_unitary (good_F5 1) A1_unitary F5_unitary κ.toMonoidHom
  refine ⟨2, MM, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, At, m, 3,
    At_complex, At_kahler, _, _, u1, u2, ?_, path_main κ.toMonoidHom⟩
  have a1 : κ.toMonoidHom (κ.symm g1) = g1 := κ.apply_symm_apply g1
  have a2 : κ.toMonoidHom (κ.symm g2) = g2 := κ.apply_symm_apply g2
  refine obstruction (P := fun f => f (κ.symm g1)) (Q := fun f => f (κ.symm g2))
    (continuous_apply _) (continuous_apply _) (fun f hf => trip_of_unitary κ hf) u1 ?_ ?_ ?_ ?_
  · simp only [a1, RG_g1]
    exact A0_type
  · simp only [a2, RG_g2]
    exact F1_type
  · simp only [a1, a2, RG_g1, RG_g2]
    exact A0F1_type
  · simp only [a1, a2, RG_g1, RG_g2, F5_one]
    exact diag_CE
