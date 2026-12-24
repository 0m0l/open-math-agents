import OMAReductions.R_oeis_a227603_R1
import Mathlib

/-!
Threshold counts turn a drop into a simultaneous unit decrease on a contiguous block of equal
coordinates. A determinant with successive row differences enforces these block moves. Its
rectangular specialization reduces the normalized count to a Vandermonde coefficient.
-/

namespace A227603

open OMA.S_oeis_a227603 Finset Filter PowerSeries
open scoped Topology Matrix
noncomputable section

/-- The inner variable records steps and the outer variable records deficit. -/
private abbrev Z := PowerSeries ℝ
private abbrev B := PowerSeries Z
private abbrev t : B := PowerSeries.X

private def dz : B →+ B where
  toFun F := PowerSeries.mk fun s => PowerSeries.derivative ℝ (PowerSeries.coeff s F)
  map_zero' := by ext s; simp
  map_add' F G := by ext s; simp

private lemma dz_coeff (F : B) (s k : ℕ) :
    PowerSeries.coeff k (PowerSeries.coeff s (dz F)) =
      (k + 1 : ℝ) * PowerSeries.coeff (k + 1) (PowerSeries.coeff s F) := by
  simp [dz, PowerSeries.coeff_derivative, mul_comm]

private lemma dz_mul (F G : B) : dz (F * G) = dz F * G + F * dz G := by
  ext s
  simp only [dz, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_add,
    PowerSeries.coeff_mul s, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm, add_comm]

private lemma dz_t_mul (F : B) : dz (t * F) = t * dz F := by
  rw [dz_mul]
  have h : dz t = 0 := by
    ext s
    by_cases hs : s = 1 <;> simp [dz, PowerSeries.coeff_X, hs]
  rw [h, zero_mul, zero_add]

private lemma dz_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → B) :
    dz (∏ i ∈ S, f i) = ∑ i ∈ S, ∏ j ∈ S, Function.update f i (dz (f i)) j := by
  induction S using Finset.induction_on with
  | empty =>
    apply PowerSeries.ext
    intro s
    by_cases h : s = 0 <;> simp [dz, PowerSeries.coeff_one, h]
  | insert a S ha ih =>
    rw [prod_insert ha, dz_mul, ih, sum_insert ha, Finset.mul_sum]
    congr 1
    · rw [prod_insert ha, Function.update_self, prod_update_of_notMem ha]
    · apply sum_congr rfl
      intro i hi
      rw [prod_insert ha, Function.update_of_ne (show a ≠ i by aesop)]

private lemma dz_det (M : Matrix (Fin 6) (Fin 6) B) :
    dz M.det = ∑ i, (M.updateRow i (fun j => dz (M i j))).det := by
  rw [← Matrix.det_transpose M, Matrix.det_apply, map_sum]
  simp_rw [← Matrix.det_transpose (M.updateRow _ _), Matrix.det_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have hs (F : B) : dz (Equiv.Perm.sign σ • F) = Equiv.Perm.sign σ • dz F := by
    simpa [Units.smul_def] using dz.map_zsmul (Equiv.Perm.sign σ : ℤ) F
  rw [hs, dz_prod, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Matrix.updateRow_ne h]

private def g (a : ℤ) : Z :=
  if a < 0 then 0 else PowerSeries.monomial a.toNat ((a.toNat.factorial : ℝ)⁻¹)

private lemma g_deriv (a : ℤ) : PowerSeries.derivative ℝ (g a) = g (a - 1) := by
  ext k
  rw [PowerSeries.coeff_derivative]
  by_cases h : a = (k : ℤ) + 1
  · subst a
    have h' : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp [g, h'.not_gt, show ¬ (k : ℤ) + 1 < 0 by omega,
      show ((k : ℤ) + 1).toNat = k + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, mul_inv_rev, mul_comm, show (k : ℝ) + 1 ≠ 0 by positivity]
  · simp only [g, apply_ite (PowerSeries.coeff _), map_zero, PowerSeries.coeff_monomial]
    split_ifs <;> simp_all <;> omega

private def col (j : ℕ) (a : ℤ) : B :=
  PowerSeries.mk fun s => (j.multichoose s : ℤ) • g (a - j - s)

private lemma col_coeff (j : ℕ) (a : ℤ) (s : ℕ) :
    PowerSeries.coeff s (col j a) = (j.multichoose s : ℤ) • g (a - j - s) := by
  simp [col]

private def advance (f : ℤ → B) (a : ℤ) : B := f (a + 1) - t * f a

private lemma advance_col (j : ℕ) : advance (col (j + 1)) = col j := by
  funext a
  apply PowerSeries.ext
  intro s
  cases s with
  | zero =>
    simp only [advance, map_sub, col_coeff, Nat.multichoose_zero_right, Nat.cast_one, one_zsmul]
    rw [show PowerSeries.coeff 0 (t * col (j + 1) a) = 0 by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply], sub_zero]
    congr 1
    push_cast
    ring
  | succ s =>
    simp only [advance, map_sub, PowerSeries.coeff_succ_X_mul, col_coeff]
    have h₁ : a + 1 - (↑(j + 1) : ℤ) - ↑(s + 1) = a - j - (s + 1) := by push_cast; ring
    have h₂ : a - (↑(j + 1) : ℤ) - ↑s = a - j - (s + 1) := by push_cast; ring
    rw [h₁, h₂, Nat.multichoose_succ_succ]
    push_cast
    rw [add_zsmul, add_sub_cancel_right]

private def row (i j : ℕ) : ℤ → B := advance^[i] (col j)

private lemma row_succ (i j : ℕ) (a : ℤ) :
    row (i + 1) j a = row i j (a + 1) - t * row i j a := by
  simp only [row, Function.iterate_succ_apply', advance]

private lemma row_succ_col_succ (i j : ℕ) : row (i + 1) (j + 1) = row i j := by
  simp [row, Function.iterate_succ_apply, advance_col]

private lemma row_cancel (i j : ℕ) :
    row i j = row (i - j) (j - i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j => simpa [row_succ_col_succ] using ih j

private lemma dz_row (i j : ℕ) (a : ℤ) :
    dz (row i j a) = row i j (a - 1) := by
  induction i generalizing a with
  | zero =>
    apply PowerSeries.ext
    intro s
    simp only [dz, AddMonoidHom.coe_mk, ZeroHom.coe_mk, row, Function.iterate_zero, id_eq,
      PowerSeries.coeff_mk, col_coeff, map_zsmul, g_deriv]
    congr 2
    ring
  | succ i ih =>
    rw [row_succ, dz.map_sub, dz_t_mul, ih, ih, row_succ]
    congr 2; ring

private def board (x : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) B :=
  Matrix.of fun i j => row i j (x i)

private def detBoard (x : Fin 6 → ℤ) : B := (board x).det

private lemma dz_board (x : Fin 6 → ℤ) :
    dz (detBoard x) = ∑ i, detBoard (Function.update x i (x i - 1)) := by
  rw [detBoard, dz_det]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext a b
  by_cases h : a = i
  · subst a
    simp [board, dz_row]
  · simp [board, Matrix.updateRow_ne h, Function.update_of_ne h]

private def ct : B →+* PowerSeries ℝ := PowerSeries.map (PowerSeries.constantCoeff (R := ℝ))

private lemma col_negative (j : ℕ) (a : ℤ) (h : a < 0) : col j a = 0 := by
  ext s
  simp [col_coeff, g, show a - (j : ℤ) - s < 0 by omega]

private lemma ct_row_pos (i : ℕ) (a : ℤ) (ha : 0 < a) : ct (row i 0 a) = 0 := by
  induction i generalizing a with
  | zero =>
    ext s
    cases s with
    | zero =>
      have h : a.toNat ≠ 0 := by omega
      simp only [ct, PowerSeries.coeff_map, row, Function.iterate_zero, id_eq, col_coeff,
        Nat.multichoose_zero_right, Nat.cast_one, one_zsmul, g, Nat.cast_zero, sub_zero,
        if_neg ha.not_gt]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial, if_neg (Ne.symm h), map_zero]
    | succ s => simp [ct, row, col_coeff]
  | succ i ih => simp [row_succ, ih, ha, show 0 < a + 1 by omega]

private lemma ct_col_at_zero (j : ℕ) : ct (col j 0) = if j = 0 then 1 else 0 := by
  cases j with
  | zero =>
    ext s
    cases s <;> simp [ct, col_coeff, g, PowerSeries.coeff_one]
  | succ j =>
    have h : col (j + 1) 0 = 0 := by
      apply PowerSeries.ext
      intro s
      rw [col_coeff, g, if_pos (by omega), zsmul_zero, map_zero]
    simp [h]

private lemma ct_board {x : Fin 6 → ℤ} (hx : Monotone x) (h₀ : ∀ i, 0 ≤ x i) :
    ct (detBoard x) = if x = 0 then 1 else 0 := by
  rw [detBoard, RingHom.map_det]
  by_cases h : x = 0
  · subst x
    rw [if_pos rfl, Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      change ct (row i i 0) = 1
      rw [row_cancel, Nat.sub_self]
      simpa [row] using ct_col_at_zero 0
    · intro i j hij
      have hh : (i : ℕ) < j := hij
      change ct (row i j 0) = 0
      rw [row_cancel, Nat.sub_eq_zero_of_le hh.le]
      simpa [row, Nat.sub_ne_zero_of_lt hh] using ct_col_at_zero (j.val - i.val)
  · rw [if_neg h]
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last 5)
    intro j
    have hl : 0 < x (Fin.last 5) := by
      by_contra! hh
      apply h
      funext i
      exact le_antisymm ((hx (Fin.le_last i)).trans hh) (h₀ i)
    change ct (row 5 j (x (Fin.last 5))) = 0
    rw [row_cancel, Nat.sub_eq_zero_of_le (show (j : ℕ) ≤ 5 by omega)]
    exact ct_row_pos _ _ hl


private def block (x : Fin 6 → ℤ) (l r : Fin 6) (i : Fin 6) : ℤ :=
  if l ≤ i ∧ i ≤ r then x i - 1 else x i

private lemma block_single (x : Fin 6 → ℤ) (r : Fin 6) :
    block x r r = Function.update x r (x r - 1) := by
  funext i
  by_cases h : i = r
  · subst i
    simp [block]
  · have hh : ¬ (r ≤ i ∧ i ≤ r) := fun he => h (le_antisymm he.2 he.1)
    simp [block, hh, Function.update_of_ne h]

/-- At a collision of adjacent threshold counts, a row difference pushes the decrement
to the preceding row and contributes one further unit of deficit. -/
private lemma block_extend (x : Fin 6 → ℤ) (l b r : Fin 6)
    (hb : b.val = l.val + 1) (hr : b ≤ r) (he : x l = x b) :
    detBoard (block x b r) = t * detBoard (block x l r) := by
  let M := board (block x b r)
  let N := board (block x l r)
  have hlb : l < b := by change l.val < b.val; omega
  have hlr : l ≤ r := hlb.le.trans hr
  have hN : M.updateRow l (N l) = N := by
    ext i j
    by_cases h : i = l
    · simp [h]
    · have hiff : (b ≤ i ∧ i ≤ r) ↔ (l ≤ i ∧ i ≤ r) := by
        have hn : i.val ≠ l.val := fun h' => h (Fin.ext h')
        simp only [Fin.le_def] at *
        omega
      simp [M, N, Matrix.updateRow_ne h, board, block, hiff]
  have hM : M.updateRow l (M b + t • N l) = M := by
    ext i j
    by_cases h : i = l
    · subst i
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, N,
        board, Matrix.of_apply, block, le_refl, hr, hlr, hlb.not_ge, true_and, false_and,
        if_true, if_false]
      rw [hb, row_succ, ← he]
      ring_nf
    · exact Matrix.updateRow_ne h ▸ rfl
  change M.det = t * N.det
  rw [← hM, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hN,
    Matrix.det_updateRow_eq_zero hlb.ne.symm, zero_add]

private lemma det_block (x : Fin 6 → ℤ) (l r : Fin 6) (hlr : l ≤ r)
    (he : ∀ i, l ≤ i → i ≤ r → x i = x r) :
    detBoard (Function.update x r (x r - 1)) =
      t ^ (r.val - l.val) * detBoard (block x l r) := by
  generalize hd : r.val - l.val = d
  induction d generalizing l with
  | zero =>
    have : l = r := Fin.ext (by have := (show l.val ≤ r.val from hlr); omega)
    subst l
    rw [← block_single, pow_zero, one_mul]
  | succ d ih =>
    let b : Fin 6 := ⟨l.val + 1, by have := r.isLt; omega⟩
    have hlb : l ≤ b := by change l.val ≤ l.val + 1; omega
    have hb : b ≤ r := by change l.val + 1 ≤ r.val; omega
    rw [ih b hb (fun i hi hi' => he i (hlb.trans hi) hi') (show r.val - b.val = d by
          change r.val - (l.val + 1) = d
          omega),
      block_extend x l b r rfl hb ((he l le_rfl hlr).trans (he b hlb hb).symm), pow_succ, mul_assoc]

private lemma det_zero_step {x : Fin 6 → ℤ} (hx : Monotone x) (h₀ : ∀ i, 0 ≤ x i)
    (r : Fin 6) (hr : x r = 0) :
    detBoard (Function.update x r (x r - 1)) = 0 := by
  have he (i : Fin 6) (hi : i ≤ r) : x i = 0 :=
    le_antisymm ((hx hi).trans_eq hr) (h₀ i)
  rw [det_block x 0 r (Fin.zero_le _) (fun i _ hi => (he i hi).trans hr.symm)]
  suffices detBoard (block x 0 r) = 0 by rw [this, mul_zero]
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  change col j (block x 0 r 0) = 0
  rw [block, if_pos ⟨le_rfl, Fin.zero_le _⟩, he 0 (Fin.zero_le _)]
  exact col_negative _ _ (by omega)


private def level (r : Fin 6) : ℕ := 5 - r.val

private def above {n : ℕ} (p : Fin n → ℕ) (r : Fin 6) : Finset (Fin n) :=
  Finset.univ.filter fun i => level r < p i

private lemma mem_above {n : ℕ} {p : Fin n → ℕ} {r : Fin 6} {i : Fin n} :
    i ∈ above p r ↔ level r < p i := by simp [above]

private def profile {n : ℕ} (p : Fin n → ℕ) (r : Fin 6) : ℤ := (above p r).card

private lemma profile_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (profile p) := by
  intro i j hij
  have hh : level j ≤ level i := Nat.sub_le_sub_left (show i.val ≤ j.val from hij) _
  have hsub : above p i ⊆ above p j := fun a ha =>
    mem_above.mpr (hh.trans_lt (mem_above.mp ha))
  exact Int.ofNat_le.mpr (Finset.card_le_card hsub)

private lemma profile_nonneg {n : ℕ} (p : Fin n → ℕ) (i : Fin 6) : 0 ≤ profile p i := by
  unfold profile
  positivity

private lemma profile_zero {n : ℕ} (p : Fin n → ℕ) : profile p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext a
    have hc : (above p (Fin.last 5)).card = 0 := by
      have h' := congrFun h (Fin.last 5)
      change ((above p (Fin.last 5)).card : ℤ) = 0 at h'
      exact_mod_cast h'
    have hna : a ∉ above p (Fin.last 5) := by rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty a
    have := mt mem_above.mpr hna
    simpa [level] using this
  · rintro rfl
    ext i
    simp [profile, above]

private lemma profile_full (n : ℕ) : profile (fun _ : Fin n => 6) = fun _ => (n : ℤ) := by
  ext i
  have hi : level i < 6 := by dsimp [level]; omega
  simp [profile, above, hi]

private abbrev DropIndex {n : ℕ} (p : Fin n → ℕ) := {r : Fin 6 // (above p r).Nonempty}

private def first {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Fin n :=
  (above p r).min' r.property

private lemma first_gt {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) :
    level r < p (first p r) :=
  mem_above.mp (Finset.min'_mem _ _)

private lemma first_le {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) {i : Fin n}
    (hi : level r < p i) : first p r ≤ i :=
  Finset.min'_le _ _ (mem_above.mpr hi)

private def drop {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Fin n → ℕ :=
  Function.update p (first p r) (level r)

private lemma drop_step {n : ℕ} (p : Fin n → ℕ) (r : DropIndex p) : Step p (drop p r) := by
  exact ⟨first p r, by simpa [drop] using first_gt p r,
    fun j hj => Function.update_of_ne hj _ _⟩

private lemma drop_mono {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) (r : DropIndex p) :
    Monotone (drop p r) := by
  intro i j hij
  by_cases h : i = j
  · subst j; rfl
  by_cases hi : i = first p r
  · subst i
    simpa [drop, Function.update_of_ne (Ne.symm h)] using (first_gt p r).le.trans (hp hij)
  by_cases hj : j = first p r
  · subst j
    rw [drop, Function.update_of_ne hi, Function.update_self]
    exact le_of_not_gt fun h' => h (le_antisymm hij (first_le p r h'))
  · simpa [drop, Function.update_of_ne hi, Function.update_of_ne hj] using hp hij

private lemma drop_bound {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∀ i, drop p r i ≤ 6 := by
  intro i
  by_cases h : i = first p r
  · subst i
    rw [drop, Function.update_self]
    dsimp [level]
    omega
  · simpa [drop, Function.update_of_ne h] using hp i

private lemma drop_injective {n : ℕ} (p : Fin n → ℕ) : Function.Injective (drop p) := by
  intro r s h
  have hh : first p r = first p s := by
    by_contra hn
    have h' := congrFun h (first p r)
    rw [drop, drop, Function.update_self, Function.update_of_ne hn] at h'
    exact (first_gt p r).ne h'
  have he := congrFun h (first p r)
  rw [drop, drop, ← hh, Function.update_self, Function.update_self] at he
  apply Subtype.ext
  apply Fin.ext
  have hr := r.val.isLt
  have hs := s.val.isLt
  dsimp [level] at he
  omega

private lemma drop_surjective {n : ℕ} {p q : Fin n → ℕ} (hp : ∀ i, p i ≤ 6)
    (hq : Monotone q) (h : Step p q) : ∃ r : DropIndex p, drop p r = q := by
  obtain ⟨a, ha, hrest⟩ := h
  let r : Fin 6 := ⟨5 - q a, by omega⟩
  have hr : level r = q a := by
    have hh := hp a
    dsimp [level, r]
    omega
  let s : DropIndex p := ⟨r, ⟨a, mem_above.mpr (hr.symm ▸ ha)⟩⟩
  have hfirst : first p s = a := by
    apply le_antisymm (first_le p s (show level r < p a by rwa [hr]))
    by_contra! hlt
    have hval := first_gt p s
    have he := hrest _ hlt.ne
    have hle := hq hlt.le
    change level r < p (first p s) at hval
    rw [hr, ← he] at hval
    omega
  refine ⟨s, ?_⟩
  funext i
  by_cases hi : i = a
  · subst i
    simpa [drop, hfirst] using hr
  · simpa [drop, hfirst, Function.update_of_ne hi] using (hrest i hi).symm

/-- A drop from height `b` to height `a` lowers the threshold counts for `a ≤ r < b`.
Monotonicity makes those counts equal before the drop. -/
private lemma profile_drop {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∃ l : Fin 6, l ≤ r.val ∧
      (∀ j, l ≤ j → j ≤ r.val → profile p j = profile p r.val) ∧
      profile (drop p r) = block (profile p) l r.val := by
  let a := first p r
  have ha : level r < p a := first_gt p r
  have ha₆ := h₆ a
  let l : Fin 6 := ⟨6 - p a, by omega⟩
  have hi (j : Fin 6) : l ≤ j ↔ level j < p a := by
    change 6 - p a ≤ j.val ↔ 5 - j.val < p a
    have := j.isLt
    omega
  have hj (j : Fin 6) : j ≤ r.val ↔ level r ≤ level j := by
    change j.val ≤ r.val.val ↔ 5 - r.val.val ≤ 5 - j.val
    have := j.isLt
    have := r.val.isLt
    omega
  refine ⟨l, (hi _).mpr ha, ?_, ?_⟩
  · intro j hlj hjr
    apply congrArg (fun S : Finset (Fin n) => (S.card : ℤ))
    ext b
    simp only [mem_above]
    constructor
    · exact lt_of_le_of_lt ((hj j).mp hjr)
    · intro hb
      exact ((hi j).mp hlj).trans_le (hp (first_le p r hb))
  · funext j
    by_cases h : l ≤ j ∧ j ≤ r.val
    · have hpa : a ∈ above p j := mem_above.mpr ((hi j).mp h.1)
      have hh : above (drop p r) j = (above p j).erase a := by
        ext b
        rw [Finset.mem_erase, mem_above, mem_above]
        by_cases hb : b = a
        · subst b
          simp [drop, a, not_lt.mpr ((hj j).mp h.2)]
        · simp [drop, Function.update_of_ne (show b ≠ first p r from hb), hb]
      unfold profile
      rw [block, if_pos h, hh, Finset.card_erase_of_mem hpa, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hpa⟩)]
      norm_num
    · have hh : above (drop p r) j = above p j := by
        ext b
        rw [mem_above, mem_above]
        by_cases hb : b = a
        · subst b
          change level j < Function.update p a (level r) a ↔ level j < p a
          rw [Function.update_self, ← hi]
          have he : level j < level r ↔ ¬ j ≤ r.val := by rw [hj, not_le]
          rw [he]
          have hlr := (hi _).mpr ha
          constructor
          · intro hh
            exact hlr.trans (lt_of_not_ge hh).le
          · exact fun hl hjr => h ⟨hl, hjr⟩
        · simp [drop, Function.update_of_ne (show b ≠ first p r from hb)]
      simp [block, h, profile, hh]

private lemma drop_determinant {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (r : DropIndex p) :
    ∃ d : ℕ,
      detBoard (Function.update (profile p) r.val (profile p r.val - 1)) =
        t ^ d * detBoard (profile (drop p r)) ∧
      (d : ℤ) + 1 = ∑ i, profile p i - ∑ i, profile (drop p r) i := by
  obtain ⟨l, hlr, he, hb⟩ := profile_drop hp h₆ r
  refine ⟨r.val.val - l.val, (det_block _ l r hlr he).trans ?_, ?_⟩
  · rw [hb]
  · rw [hb]
    simp only [block, ← Finset.sum_sub_distrib]
    have hh : (∑ i : Fin 6, (profile p i - (if l ≤ i ∧ i ≤ r.val then profile p i - 1 else profile p i))) =
        ∑ i : Fin 6, if i ∈ Finset.Icc l r.val then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mem_Icc]
      split_ifs <;> ring
    rw [hh, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Icc]
    exact_mod_cast show (r.val.val - l.val) + 1 = r.val.val + 1 - l.val by
      have := (show l.val ≤ r.val.val from hlr)
      omega

private abbrev Walk {n : ℕ} (p : Fin n → ℕ) (k : ℕ) :=
  {L : List (Fin n → ℕ) //
    (p :: L).getLast? = some 0 ∧ (p :: L).IsChain Step ∧
    (∀ q ∈ p :: L, Monotone q) ∧ L.length = k}

private lemma finite_walk {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, p i ≤ 6) (k : ℕ) :
    Finite (Walk p k) := by
  let en : (Fin n → ℕ) → (Fin n → Fin 7) := fun q i => ⟨min (q i) 6, by omega⟩
  let de : (Fin n → Fin 7) → (Fin n → ℕ) := fun q i => (q i).val
  have := (List.finite_length_le (Fin n → Fin 7) k).to_subtype
  let f : Walk p k → {L : List (Fin n → Fin 7) | L.length ≤ k} := fun L =>
    ⟨L.val.map en, by simpa using L.property.2.2.2.le⟩
  apply Finite.of_injective f
  have hinv (L : Walk p k) : (f L).val.map de = L.val := by
    have hh := (OMA.R_oeis_a227603_R1.path_bounds p L.val L.property.2.1).2
    change (L.val.map en).map de = L.val
    rw [List.map_map, List.map_congr_left (g := id)]
    · simp
    · intro q hq
      funext i
      exact min_eq_left ((hh q (List.mem_cons_of_mem _ hq) i).trans (hp i))
  intro L L' h
  apply Subtype.ext
  rw [← hinv L, h, hinv]

private def walk_cons {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) (k : ℕ) :
    (Σ r : DropIndex p, Walk (drop p r) k) → Walk p (k + 1) := fun ⟨r, L⟩ =>
  ⟨drop p r :: L.val, by
    obtain ⟨hl, hc, hm, hn⟩ := L.property
    refine ⟨by simpa using hl, List.isChain_cons_cons.mpr ⟨drop_step p r, hc⟩, ?_, by simp [hn]⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hm q hq⟩

private lemma walk_cons_bijective {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (k : ℕ) : Function.Bijective (walk_cons hp k) := by
  constructor
  · intro ⟨r, L⟩ ⟨s, K⟩ he
    have h : drop p r :: L.val = drop p s :: K.val := congrArg Subtype.val he
    obtain ⟨hr, hL⟩ := List.cons.inj h
    obtain rfl := drop_injective p hr
    congr
    exact Subtype.ext hL
  · intro ⟨L, hl, hc, hm, hn⟩
    cases L with
    | nil => simp at hn
    | cons q L =>
      obtain ⟨hedge, hchain⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨r, rfl⟩ := drop_surjective h₆ (hm q (by simp)) hedge
      refine ⟨⟨r, ⟨L, by simpa using hl, hchain, ?_, by simpa using hn⟩⟩, rfl⟩
      intro q hq
      exact hm q (List.mem_cons_of_mem _ hq)

private lemma walk_card_succ {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p)
    (h₆ : ∀ i, p i ≤ 6) (k : ℕ) :
    Nat.card (Walk p (k + 1)) = ∑ r : DropIndex p, Nat.card (Walk (drop p r) k) := by
  have (r : DropIndex p) := finite_walk (drop_bound h₆ r) k
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.ofBijective _ (walk_cons_bijective hp h₆ k)).symm

private lemma walk_card_zero {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) :
    Nat.card (Walk p 0) = if p = 0 then 1 else 0 := by
  by_cases h : p = 0
  · have : Unique (Walk p 0) :=
      ⟨⟨⟨[], by simpa [List.mem_singleton] using And.intro h hp⟩⟩,
        fun L => Subtype.ext (List.length_eq_zero_iff.mp L.property.2.2.2)⟩
    rw [if_pos h, Nat.card_unique]
  · have : IsEmpty (Walk p 0) := ⟨fun ⟨L, hl, _, _, hn⟩ => by
      obtain rfl := List.length_eq_zero_iff.mp hn
      simp_all⟩
    simp [h]

private def mass {n : ℕ} (p : Fin n → ℕ) : ℤ := ∑ i, profile p i

private lemma mass_nonneg {n : ℕ} (p : Fin n → ℕ) : 0 ≤ mass p :=
  Finset.sum_nonneg fun i _ => profile_nonneg p i

private lemma walk_mass {n : ℕ} (k : ℕ) (p : Fin n → ℕ)
    (hp : Monotone p) (h₆ : ∀ i, p i ≤ 6) (L : Walk p k) :
    (k : ℤ) ≤ mass p := by
  induction k generalizing p with
  | zero => exact mass_nonneg p
  | succ k ih =>
    obtain ⟨⟨r, K⟩, _⟩ := (walk_cons_bijective hp h₆ k).surjective L
    obtain ⟨d, _, hd⟩ := drop_determinant hp h₆ r
    have h := ih _ (drop_mono hp r) (drop_bound h₆ r) K
    change (d : ℤ) + 1 = mass p - mass (drop p r) at hd
    omega

private lemma coeff_X_pow_mul_lt (F : B) {m d : ℕ} (h : m < d) :
    PowerSeries.coeff m (t ^ d * F) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨a, b⟩ hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  simp [PowerSeries.coeff_X_pow, show a ≠ d by omega]

/-- The determinant solves the path recurrence, with exponential normalization in
the number of steps. -/
private lemma det_counts {n : ℕ} (k m : ℕ) (p : Fin n → ℕ)
    (hp : Monotone p) (h₆ : ∀ i, p i ≤ 6) :
    (k.factorial : ℝ) * PowerSeries.coeff k (PowerSeries.coeff m (detBoard (profile p))) =
      if (m : ℤ) + k = mass p then (Nat.card (Walk p k) : ℝ) else 0 := by
  classical
  induction k generalizing m p with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Nat.cast_zero, add_zero, walk_card_zero hp]
    change PowerSeries.coeff m (ct (detBoard (profile p))) = _
    rw [ct_board (profile_mono p) (profile_nonneg p)]
    by_cases h : p = 0
    · have h' := (profile_zero p).mpr h
      have hm : mass p = 0 := by simp [mass, h']
      rw [if_pos h', if_pos h, hm, PowerSeries.coeff_one]
      simp
    · simp [h, mt (profile_zero p).mp h]
  | succ k ih =>
    have hsum : dz (detBoard (profile p)) =
        ∑ r : DropIndex p, detBoard (Function.update (profile p) r.val (profile p r.val - 1)) := by
      rw [dz_board, ← Finset.sum_subtype (p := fun r => (above p r).Nonempty)
        (Finset.univ.filter fun r => (above p r).Nonempty) (fun i => by simp)
        (fun i => detBoard (Function.update (profile p) i (profile p i - 1)))]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have he : profile p i = 0 := by
        have h : ¬ (above p i).Nonempty := by simpa using hi
        simp [profile, Finset.not_nonempty_iff_eq_empty.mp h]
      exact det_zero_step (profile_mono p) (profile_nonneg p) i he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_right_comm,
      ← dz_coeff, hsum, map_sum, map_sum, Finset.sum_mul, walk_card_succ hp h₆, Nat.cast_sum]
    have hite :
        (∑ r : DropIndex p, if (m : ℤ) + ↑(k + 1) = mass p then
          (Nat.card (Walk (drop p r) k) : ℝ) else 0) =
        if (m : ℤ) + ↑(k + 1) = mass p then
          (∑ r : DropIndex p, (Nat.card (Walk (drop p r) k) : ℝ)) else 0 := by
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← hite]
    simp_rw [mul_comm _ (k.factorial : ℝ)]
    apply Finset.sum_congr rfl
    intro r _
    obtain ⟨d, hd, hm⟩ := drop_determinant hp h₆ r
    change (d : ℤ) + 1 = mass p - mass (drop p r) at hm
    rw [hd]
    by_cases hmd : m < d
    · rw [coeff_X_pow_mul_lt _ hmd, map_zero, mul_zero]
      by_cases he : (m : ℤ) + ↑(k + 1) = mass p
      · have : IsEmpty (Walk (drop p r) k) :=
          ⟨fun K => by
            have := walk_mass k _ (drop_mono hp r) (drop_bound h₆ r) K
            omega⟩
        simp
      · rw [if_neg he]
    · have hdm : d ≤ m := Nat.le_of_not_gt hmd
      have h : PowerSeries.coeff m (t ^ d * detBoard (profile (drop p r))) =
          PowerSeries.coeff (m - d) (detBoard (profile (drop p r))) := by
        simpa only [Nat.sub_add_cancel hdm] using
          PowerSeries.coeff_X_pow_mul (detBoard (profile (drop p r))) d (m - d)
      rw [h, ih (m - d) _ (drop_mono hp r) (drop_bound h₆ r)]
      have he : ((m - d : ℕ) : ℤ) + (k : ℤ) = mass (drop p r) ↔
          (m : ℤ) + ((k + 1 : ℕ) : ℤ) = mass p := by omega
      rw [if_congr he rfl rfl]

private lemma deficit_card (n m : ℕ) (hm : m ≤ 6 * n) :
    Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} =
      Nat.card (Walk (fun _ : Fin n => 6) (6*n-m)) := by
  change Nat.card {L : List (Fin n → ℕ) // IsPath n L ∧ 6*n+1-L.length=m} = _
  let f : Walk (fun _ : Fin n => 6) (6*n-m) →
      {L : List (Fin n → ℕ) // IsPath n L ∧ 6*n+1-L.length=m} := fun L =>
    ⟨(fun _ => 6) :: L.val, ⟨rfl, L.property.1, L.property.2.1, L.property.2.2.1⟩, by
      simp only [List.length_cons, L.property.2.2.2]
      omega⟩
  apply (Nat.card_congr (Equiv.ofBijective f ?_)).symm
  constructor
  · intro L L' he
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2
  · intro ⟨L, ⟨head, last, chain, mono⟩, hdef⟩
    cases L with
    | nil => simp at head
    | cons p L =>
      have he : p = fun _ => 6 := Option.some.inj head
      subst p
      have hbound := (OMA.R_oeis_a227603_R1.path_bounds _ _ chain).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hbound
      have hlen : L.length = 6*n-m := by
        simp only [List.length_cons] at hdef
        omega
      exact ⟨⟨L, last, chain, mono, hlen⟩, rfl⟩

private def rectangularRows (n : ℤ) (d : ℕ) : Matrix (Fin 6) (Fin 6) B :=
  Matrix.of fun i j => row (min i.val d) j (n + (↑(i.val - min i.val d) : ℤ))

private lemma rectangularRows_step (n : ℤ) (d : ℕ) :
    (rectangularRows n d).det = (rectangularRows n (d + 1)).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred
    (fun i : Fin 5 => if d < i.val + 1 then t else 0) (by intro j; rfl) ?_
  intro i j
  change row (min (i.val + 1) d) j (n + ↑(i.val + 1 - min (i.val + 1) d)) =
    row (min (i.val + 1) (d + 1)) j (n + ↑(i.val + 1 - min (i.val + 1) (d + 1))) +
      (if d < i.val + 1 then t else 0) * row (min i.val d) j (n + ↑(i.val - min i.val d))
  by_cases h : d < i.val + 1
  · have h' : d ≤ i.val := by omega
    rw [if_pos h, min_eq_right h.le, min_eq_right h', min_eq_right (by omega : d + 1 ≤ i.val + 1),
      row_succ,
      show (n + (↑(i.val + 1 - (d + 1)) : ℤ)) = n + ↑(i.val - d) by congr 2; omega,
      show (n + (↑(i.val + 1 - d) : ℤ)) = n + ↑(i.val - d) + 1 by omega,
      sub_add_cancel]
  · have h' : i.val + 1 ≤ d := by omega
    rw [if_neg h, min_eq_left h', min_eq_left (by omega : i.val + 1 ≤ d + 1), zero_mul, add_zero]

/-- Equal threshold counts let row operations remove the successive differences. -/
private lemma det_rectangle (n : ℕ) :
    detBoard (fun _ => (n : ℤ)) = (Matrix.of fun i j : Fin 6 => col j ((n : ℤ) + i.val)).det := by
  have hh (d : ℕ) : (rectangularRows n d).det = (rectangularRows n 0).det := by
    induction d with
    | zero => rfl
    | succ d ih => exact (rectangularRows_step n d).symm.trans ih
  have h₅ : rectangularRows n 5 = board (fun _ => (n : ℤ)) := by
    apply Matrix.ext
    intro i j
    change row (min i.val 5) j (↑n + ↑(i.val - min i.val 5)) = row i j n
    rw [min_eq_left (show i.val ≤ 5 by omega), Nat.sub_self, Int.natCast_zero, add_zero]
  rw [detBoard, ← h₅, hh]
  congr 1
  ext i j
  simp [rectangularRows, row]

private abbrev Compositions (m : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ m

private lemma composition_le {m : ℕ} {s : Fin 6 →₀ ℕ} (hs : s ∈ Compositions m) (i : Fin 6) :
    s i ≤ m := by
  rw [← (Finset.mem_finsuppAntidiag.mp hs).1]
  exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)

private def shifted (s : Fin 6 →₀ ℕ) (j : Fin 6) : ℕ := j.val + s j

private def weights (s : Fin 6 →₀ ℕ) : ℝ :=
  ∏ j : Fin 6, ((j.val.multichoose (s j) : ℕ) : ℝ)

private def factorialMatrix (n : ℕ) (s : Fin 6 →₀ ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => ((n + i.val - shifted s j).factorial : ℝ)⁻¹

private lemma rectangular_coeff (n m : ℕ) (hn : m + 5 ≤ n) :
    PowerSeries.coeff (6*n-m) (PowerSeries.coeff m (detBoard (fun _ => (n : ℤ)))) =
      ∑ s ∈ Compositions m, weights s * (factorialMatrix n s).det := by
  rw [det_rectangle, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, Matrix.of_apply, PowerSeries.coeff_prod, Finset.smul_sum]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.det_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, map_zsmul]
  simp only [zsmul_eq_mul]
  rw [mul_left_comm (weights s)]
  congr 1
  have hle (j : Fin 6) : shifted s j ≤ n + (σ j).val := by
    have := composition_le hs j
    have := j.isLt
    unfold shifted
    omega
  have hsum : (∑ j : Fin 6, (n + (σ j).val - shifted s j)) = 6*n-m := by
    have he (j : Fin 6) := Nat.sub_add_cancel (hle j)
    have h₁ := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 6))) rfl (fun j _ => he j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul] at h₁
    have h₂ : (∑ j : Fin 6, shifted s j) = (∑ j : Fin 6, j.val) + m := by
      simp only [shifted, Finset.sum_add_distrib, (Finset.mem_finsuppAntidiag.mp hs).1]
    rw [h₂, Equiv.sum_comp σ Fin.val] at h₁
    omega
  have hentry (j : Fin 6) :
      PowerSeries.coeff (s j) (col j ((n : ℤ) + (σ j).val)) =
        PowerSeries.monomial (n + (σ j).val - shifted s j)
          ((j.val.multichoose (s j) : ℝ) * factorialMatrix n s (σ j) j) := by
    have harg : (n : ℤ) + (σ j).val - j.val - s j =
        (↑(n + (σ j).val - shifted s j) : ℤ) := by
      rw [Nat.cast_sub (hle j)]
      push_cast [shifted]
      ring
    rw [col_coeff, harg, g, if_neg (Int.natCast_nonneg _).not_gt, Int.toNat_natCast, ← map_zsmul]
    congr 1
    simp [factorialMatrix, zsmul_eq_mul]
  simp_rw [hentry]
  rw [PowerSeries.prod_monomial, hsum, PowerSeries.coeff_monomial, if_pos rfl,
    Finset.prod_mul_distrib, weights]

private def V (s : Fin 6 →₀ ℕ) : ℝ :=
  (Matrix.vandermonde fun j => (shifted s j : ℝ)).det

private lemma sign_reverse : Equiv.Perm.sign (Fin.revPerm (n := 6)) = -1 := by
  have he : Fin.revPerm (n := 6) =
      Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3 := by
    ext i
    fin_cases i <;> decide
  rw [he, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide

private lemma vandermonde_neg (v : Fin 6 → ℝ) :
    (Matrix.vandermonde fun j => -v j).det = -(Matrix.vandermonde v).det := by
  have h : Matrix.vandermonde (fun j => -v j) =
      Matrix.of (fun i j : Fin 6 => (-1 : ℝ) ^ j.val * Matrix.vandermonde v i j) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.vandermonde_apply, Matrix.of_apply]
    rw [← mul_pow, neg_one_mul]
  rw [h, Matrix.det_mul_row (fun j => (-1 : ℝ) ^ j.val) (Matrix.vandermonde v)]
  have hs : (∏ j : Fin 6, (-1 : ℝ) ^ j.val) = -1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    norm_num [Fin.sum_univ_succ]
  rw [hs, neg_one_mul]

/-- Factoring a factorial out of each column leaves falling factorials of successive
degrees, whose determinant is Vandermonde. -/
private lemma det_factorialMatrix (n m : ℕ) (hn : m + 5 ≤ n)
    (s : Fin 6 →₀ ℕ) (hs : s ∈ Compositions m) :
    (factorialMatrix n s).det = V s / ∏ j : Fin 6, ((n + 5 - shifted s j).factorial : ℝ) := by
  let v (j : Fin 6) := n + 5 - shifted s j
  let P := Matrix.of fun j i : Fin 6 => (descPochhammer ℝ i.val).eval (v j : ℝ)
  let Q := P.submatrix id Fin.revPerm
  have hle (j : Fin 6) : shifted s j ≤ n := by
    have := composition_le hs j
    have := j.isLt
    unfold shifted
    omega
  have hQ : (factorialMatrix n s)ᵀ =
      Matrix.of (fun j i : Fin 6 => ((v j).factorial : ℝ)⁻¹ * Q j i) := by
    apply Matrix.ext
    intro j i
    change ((n + i.val - shifted s j).factorial : ℝ)⁻¹ =
      ((v j).factorial : ℝ)⁻¹ * (descPochhammer ℝ i.rev.val).eval (v j : ℝ)
    have hir : i.rev.val = 5 - i.val := by rw [Fin.val_rev]; omega
    have hv : i.rev.val ≤ v j := by dsimp [v]; have := hle j; omega
    have harg : v j - i.rev.val = n + i.val - shifted s j := by
      dsimp [v]
      have := hle j
      have := i.isLt
      omega
    rw [← harg, descPochhammer_eval_eq_descFactorial]
    have he := Nat.factorial_mul_descFactorial hv
    have he' : ((v j - i.rev.val).factorial : ℝ) * ((v j).descFactorial i.rev.val : ℝ) =
        ((v j).factorial : ℝ) := by exact_mod_cast he
    rw [← he', mul_inv_rev, mul_assoc]
    have hpos : (0 : ℝ) < ((v j).descFactorial i.rev.val : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hv
    field_simp [hpos.ne']
  have hP : P.det = (Matrix.vandermonde fun j => (v j : ℝ)).det := by
    symm
    exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun i => by simp [descPochhammer_natDegree]) (fun i => monic_descPochhammer ℝ i.val)
  have he : (fun j => (v j : ℝ)) = fun j => -(shifted s j : ℝ) + ((n : ℝ) + 5) := by
    funext j
    dsimp [v]
    rw [Nat.cast_sub (by have := hle j; omega), Nat.cast_add]
    norm_num
    ring
  rw [← Matrix.det_transpose (factorialMatrix n s), hQ,
    Matrix.det_mul_column (fun j => ((v j).factorial : ℝ)⁻¹) Q]
  simp only [Q, Matrix.det_permute', sign_reverse, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_mul, hP, he, Matrix.det_vandermonde_add, vandermonde_neg, neg_neg,
    Finset.prod_inv_distrib, V, div_eq_mul_inv]
  ring


private lemma coeff_det (M : Matrix (Fin 6) (Fin 6) Z) (m : ℕ) :
    PowerSeries.coeff m M.det =
      ∑ s ∈ Compositions m, (Matrix.of fun i j => PowerSeries.coeff (s j) (M i j)).det := by
  rw [Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [Matrix.det_apply, Units.smul_def]

private def negBin (j : ℕ) : Z := (PowerSeries.invOneSubPow ℝ j).val

private lemma negBin_add (j i : ℕ) : negBin (j + i) = negBin j * negBin i := by
  simp [negBin, PowerSeries.invOneSubPow_add]

private lemma coeff_negBin (j s : ℕ) :
    PowerSeries.coeff s (negBin j) = (j.multichoose s : ℝ) := by
  cases j with
  | zero =>
    cases s <;> simp [negBin, PowerSeries.invOneSubPow_zero, PowerSeries.coeff_one]
  | succ j =>
    rw [negBin, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq, show j + 1 + s - 1 = j + s by omega, Nat.choose_symm_of_eq_add rfl]

private lemma ascFactorial_multichoose (j s : ℕ) :
    j.ascFactorial s = s.factorial * j.multichoose s := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.multichoose_eq]

private lemma multichoose_moment (j i s : ℕ) :
    j.multichoose s * (j + s).ascFactorial i =
      j.ascFactorial i * (j + i).multichoose s := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s)
  calc
    _ = j.ascFactorial (s + i) := by
      rw [← Nat.mul_assoc, ← ascFactorial_multichoose, Nat.ascFactorial_mul_ascFactorial]
    _ = _ := by
      rw [Nat.add_comm s i, ← Nat.ascFactorial_mul_ascFactorial, ascFactorial_multichoose (j + i) s]
      ac_rfl

private def rising (v : Fin 6 → ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (ascPochhammer ℝ i.val).eval (v j : ℝ)

private lemma det_rising (v : Fin 6 → ℕ) :
    (rising v).det = (Matrix.vandermonde fun j => (v j : ℝ)).det := by
  rw [← Matrix.det_transpose (rising v)]
  symm
  exact Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
    (fun i => ascPochhammer_natDegree _ _) (fun i => monic_ascPochhammer _ _)

private def moments : Matrix (Fin 6) (Fin 6) Z :=
  Matrix.of fun i j => PowerSeries.mk fun s =>
    (j.val.multichoose s : ℝ) * (ascPochhammer ℝ i.val).eval ((j.val + s : ℕ) : ℝ)

private lemma coeff_moments (m : ℕ) :
    PowerSeries.coeff m moments.det = ∑ s ∈ Compositions m, weights s * V s := by
  rw [coeff_det]
  apply Finset.sum_congr rfl
  intro s _
  change (Matrix.of fun i j : Fin 6 =>
    PowerSeries.coeff (s j) (PowerSeries.mk fun u =>
      (j.val.multichoose u : ℝ) * (ascPochhammer ℝ i.val).eval ((j.val + u : ℕ) : ℝ))).det = _
  simp only [PowerSeries.coeff_mk]
  change (Matrix.of fun i j : Fin 6 =>
    (j.val.multichoose (s j) : ℝ) * rising (shifted s) i j).det = _
  rw [Matrix.det_mul_row (fun j => (j.val.multichoose (s j) : ℝ)) (rising (shifted s)),
    det_rising, V, weights]

set_option maxHeartbeats 1500000 in
/-- The rising-factorial moments factor into a power of `(1 - t)⁻¹` per row and per
column. The exponents in each direction sum to fifteen. -/
private lemma det_moments :
    moments.det = PowerSeries.C (V 0) * negBin 30 := by
  let M := (PowerSeries.C (R := ℝ)).mapMatrix (rising Fin.val)
  have he : moments =
      Matrix.of (fun i j : Fin 6 => negBin i.val *
        (negBin j.val * M i j)) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro s
    simp only [moments, Matrix.of_apply, PowerSeries.coeff_mk, M, RingHom.mapMatrix_apply,
      Matrix.map_apply, rising]
    rw [mul_left_comm (negBin i.val), ← mul_assoc, ← negBin_add j.val i.val,
      PowerSeries.coeff_mul_C, coeff_negBin]
    simp only [← Nat.cast_ascFactorial]
    rw [mul_comm ((j.val + i.val).multichoose s : ℝ)]
    exact_mod_cast multichoose_moment j.val i.val s
  let M' := Matrix.of (fun i j : Fin 6 => negBin j.val * M i j)
  rw [he]
  change (Matrix.of (fun i j : Fin 6 => negBin i.val * M' i j)).det = _
  rw [Matrix.det_mul_column (fun i => negBin i.val) M']
  dsimp only [M']
  rw [Matrix.det_mul_row (fun j : Fin 6 => negBin j.val) M]
  have hprod : (∏ i : Fin 6, negBin i.val) = negBin 15 := by
    have hh (S : Finset (Fin 6)) : (∏ i ∈ S, negBin i.val) = negBin (∑ i ∈ S, i.val) := by
      induction S using Finset.induction_on with
      | empty => simp [negBin, PowerSeries.invOneSubPow_zero]
      | insert i S hi ih => rw [prod_insert hi, sum_insert hi, ih, negBin_add]
    rw [hh]
    congr 1
  have hM : M.det = PowerSeries.C (V 0) := by
    rw [← RingHom.map_det, det_rising]
    rfl
  rw [hprod, hM, ← mul_assoc, ← negBin_add, mul_comm]

private lemma homogeneous_sum (m : ℕ) :
    (∑ s ∈ Compositions m, weights s * V s) = V 0 * ((m + 29).choose 29 : ℝ) := by
  rw [← coeff_moments, det_moments, mul_comm, PowerSeries.coeff_mul_C, coeff_negBin,
    Nat.multichoose_eq, show 30 + m - 1 = m + 29 by omega, Nat.choose_symm_of_eq_add
      (show m + 29 = m + 29 from rfl), mul_comm]

private def H (n : ℕ) : ℝ :=
  ((6*n).factorial : ℝ) * (∏ j ∈ Finset.range 6, (j.factorial : ℝ)) /
    ∏ j ∈ Finset.range 6, ((n+j).factorial : ℝ)

private lemma H_eq (n : ℕ) :
    H n = ((6*n).factorial : ℝ) * V 0 /
      ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) := by
  have hv : V 0 = ∏ j ∈ Finset.range 6, (j.factorial : ℝ) := by
    simp only [V, shifted, Finsupp.zero_apply, add_zero, Matrix.det_vandermonde_id_eq_superFactorial]
    norm_num [Finset.prod_range_succ, Nat.superFactorial, Nat.factorial]
  have hprod :
      (∏ j ∈ Finset.range 6, ((n + j).factorial : ℝ)) =
        ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine (Equiv.prod_comp Fin.revPerm (fun j : Fin 6 => ((n + j.val).factorial : ℝ))).symm.trans ?_
    apply Finset.prod_congr rfl
    intro j _
    have hj : n + j.rev.val = n + 5 - j.val := by rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, hj]
  rw [H, hv, hprod]

private lemma V_zero_pos : 0 < V 0 := by
  rw [V, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  change 0 < (shifted 0 j : ℝ) - (shifted 0 i : ℝ)
  simp only [shifted, Finsupp.zero_apply, add_zero]
  have hlt : i < j := Finset.mem_Ioi.mp hj
  exact sub_pos.mpr (by exact_mod_cast Fin.lt_def.mp hlt)

private def correction (n m : ℕ) (s : Fin 6 →₀ ℕ) : ℝ :=
  ((6*n-m).factorial : ℝ) / ((6*n).factorial : ℝ) *
    ∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ) / ((n + 5 - shifted s j).factorial : ℝ)

private lemma count_normalized (n m : ℕ) (hn : m + 5 ≤ n) :
    (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} : ℝ) / H n =
      ∑ s ∈ Compositions m, (weights s * V s / V 0) * correction n m s := by
  have hm : m ≤ 6 * n := by omega
  have h := det_counts (6*n-m) m (fun _ : Fin n => 6) monotone_const (fun _ => le_rfl)
  have he : (m : ℤ) + (↑(6*n-m) : ℤ) = mass (fun _ : Fin n => 6) := by
    rw [mass, profile_full, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.cast_sub hm, Nat.cast_mul]
  rw [if_pos he, profile_full, rectangular_coeff n m hn] at h
  rw [deficit_card n m hm, ← h, H_eq, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [det_factorialMatrix n m hn s hs, correction, Finset.prod_div_distrib]
  have hnz₀ : (V 0 : ℝ) ≠ 0 := V_zero_pos.ne'
  have hnz₁ : (((6*n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hnz₂ : (∏ j : Fin 6, ((n + 5 - j.val).factorial : ℝ)) ≠ 0 := by positivity
  have hnz₃ : (∏ j : Fin 6, ((n + 5 - shifted s j).factorial : ℝ)) ≠ 0 := by positivity
  field_simp [hnz₀, hnz₁, hnz₂, hnz₃]

private lemma tendsto_falling (a b : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => (descPochhammer ℝ d).eval (a * (n : ℝ) + b) / (n : ℝ)^d)
      atTop (𝓝 (a^d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (b - d) (0 : ℝ) a
      (d := (1 : ℝ)) one_ne_zero
    have hh := ih.mul h
    simp only [zero_add, one_mul, div_one] at hh
    rw [pow_succ]
    refine hh.congr fun n => ?_
    rw [descPochhammer_succ_eval, pow_succ, mul_div_mul_comm]
    congr 2
    ring

private lemma factorial_split {k n : ℕ} (h : k ≤ n) :
    ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = n.factorial := by
  exact_mod_cast Nat.factorial_mul_descFactorial h

private lemma correction_limit (m : ℕ) (s : Fin 6 →₀ ℕ) (hs : s ∈ Compositions m) :
    Tendsto (fun n => correction n m s) atTop (𝓝 ((1/6 : ℝ)^m)) := by
  have htop : Tendsto (fun n : ℕ => ∏ j : Fin 6,
      ((n + 5 - j.val).descFactorial (s j) : ℝ) / (n : ℝ)^(s j)) atTop (𝓝 1) := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin 6)))]
    apply tendsto_finsetProd
    intro j _
    have h := tendsto_falling 1 (5 - (j.val : ℝ)) (s j)
    rw [one_pow] at h
    refine h.congr fun n => ?_
    simp only [one_mul, ← descPochhammer_eval_eq_descFactorial]
    rw [Nat.cast_sub (by have := j.isLt; omega)]
    push_cast
    ring_nf
  have hbot : Tendsto (fun n : ℕ => ((6*n).descFactorial m : ℝ) / (n : ℝ)^m)
      atTop (𝓝 ((6 : ℝ)^m)) := by
    refine (tendsto_falling 6 0 m).congr fun n => ?_
    simp only [add_zero, ← descPochhammer_eval_eq_descFactorial, Nat.cast_mul, Nat.cast_ofNat]
  have hlim := htop.div hbot (by positivity)
  rw [show (1 : ℝ) / 6^m = (1/6)^m by rw [div_pow, one_pow]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 5)] with n hn
  have hs' := (Finset.mem_finsuppAntidiag.mp hs).1
  have hns : (n : ℝ)^m ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hmn : m ≤ 6*n := by omega
  have hd : (0 : ℝ) < ((6*n).descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hmn
  change (∏ j : Fin 6, ((n + 5 - j.val).descFactorial (s j) : ℝ) / (n : ℝ)^(s j)) /
    (((6*n).descFactorial m : ℝ) / (n : ℝ)^m) = correction n m s
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hs', correction]
  have hfac (j : Fin 6) :
      ((n + 5 - j.val).factorial : ℝ) / ((n + 5 - shifted s j).factorial : ℝ) =
        ((n + 5 - j.val).descFactorial (s j) : ℝ) := by
    have hle : s j ≤ n + 5 - j.val := by
      have := composition_le hs j
      have := j.isLt
      omega
    have he : n + 5 - j.val - s j = n + 5 - shifted s j := by simp [shifted, Nat.sub_sub]
    rw [← factorial_split hle, he]
    field_simp
  simp_rw [hfac]
  rw [← factorial_split hmn]
  field_simp [hns, hd.ne']

private lemma limit_normalized (m : ℕ) :
    Tendsto (fun n : ℕ => (Set.ncard {L | IsPath n L ∧ 6*n+1-L.length=m} : ℝ) / H n)
      atTop (𝓝 (((m+29).choose 29 : ℝ) * (1/6 : ℝ)^m)) := by
  have h := tendsto_finsetSum (Compositions m) (fun s hs =>
    (correction_limit m s hs).const_mul (weights s * V s / V 0))
  have he :
      (∑ s ∈ Compositions m, (weights s * V s / V 0) * (1/6 : ℝ)^m) =
        ((m+29).choose 29 : ℝ) * (1/6 : ℝ)^m := by
    rw [← Finset.sum_mul, ← Finset.sum_div, homogeneous_sum]
    rw [mul_comm (V 0), mul_div_cancel_right₀ _ V_zero_pos.ne']
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 5)] with n hn
  exact (count_normalized n m hn).symm

end
end A227603

theorem OMA.solution : OMA.R_oeis_a227603_R1.H1 :=
  A227603.limit_normalized
