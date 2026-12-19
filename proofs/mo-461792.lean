import OMAStatements.S_mo_461792

/-!
# A reflexive space whose projective tensor square contains c₀

Problem: https://mathoverflow.net/questions/461792
Credit: @Cameron-Lyons

We use the idea of adjacent blocks from the Enflo–Davie approach to the
approximation problem. See A. M. Davie, The Approximation Problem for
Banach Spaces, Bull. London Math. Soc. 5 (1973), 261–266,
https://doi.org/10.1112/blms/5.3.261. No failure of the approximation
property is assumed. All the finite matrices and estimates are proved here.

To construct many tensors, make finitely many copies of each block in a
supremum norm, increasing their number by one at every step. Call the
copies colours. In X, a closed subspace of an ℓ² sum of the blocks, each
column of colour k occupies two consecutive blocks. Its dual coefficient
can be read on either block. Two sign changes per Walsh matrix give a
deterministic geometric bound for the change of the averaged tensors.

In (X × X*) ⊗̂π (X × X*) pair the columns of every colour with the SAME
dual coefficients of colour zero. Linear combinations now cost at most
twice the largest coefficient. Copying one colour into colour zero and
evaluating gives a bilinear form of norm at most one recovering that
coefficient. These two bounds survive the limit and give the embedding.
-/

noncomputable section
namespace ColourTensors

open Filter Topology OMA.S_mo_461792
open scoped TensorProduct Classical

/-! ## Uniform finite averages -/

section

variable {I J : Type} [Fintype I] [Fintype J]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def av (f : I → E) : E := (Fintype.card I : ℝ)⁻¹ • ∑ i, f i

lemma av_real (f : I → ℝ) : av f = (Fintype.card I : ℝ)⁻¹ * ∑ i, f i := rfl

lemma av_const [Nonempty I] (v : E) : av (fun _ : I => v) = v := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [av, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ h]

lemma av_sub (f g : I → E) : av (fun i => f i - g i) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, smul_sub]

lemma av_smul (c : ℝ) (f : I → E) : av (fun i => c • f i) = c • av f := by
  rw [av, av, ← Finset.smul_sum, smul_comm]

lemma av_smul_fixed (f : I → ℝ) (x : E) : av (fun i => f i • x) = av f • x := by
  rw [av, av_real, ← Finset.sum_smul, mul_smul]

lemma av_mul (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f :=
  av_smul c f

lemma map_av (T : E →L[ℝ] F) (f : I → E) : T (av f) = av (fun i => T (f i)) := by
  rw [av, av, map_smul, map_sum]

lemma av_sum {ι : Type} (s : Finset ι) (f : ι → I → E) :
    (∑ k ∈ s, av (f k)) = av (fun i => ∑ k ∈ s, f k i) := by
  simp only [av, ← Finset.smul_sum]
  rw [Finset.sum_comm]

lemma av_swap (f : I → J → E) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

lemma av_prod (f : I × J → E) :
    av f = av (fun i => av (fun j => f (i, j))) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.smul_sum,
    mul_inv, mul_smul]

lemma av_equiv (e : I ≃ J) (f : J → E) : av (fun i => f (e i)) = av f := by
  simp only [av, Fintype.card_congr e, Equiv.sum_comp e]

lemma norm_av_le [Nonempty I] {f : I → E} {b : ℝ} (h : ∀ i, ‖f i‖ ≤ b) :
    ‖av f‖ ≤ b := by
  rw [av, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    (fun i _ => h i))) (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

lemma abs_av_le [Nonempty I] {f : I → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) : |av f| ≤ b :=
  norm_av_le (E := ℝ) (f := f) h

lemma av_pi {D : Type} [Fintype D] {n : ℕ} (f : Fin n → D → ℝ) :
    av (fun j : Fin n → D => ∏ i, f i (j i)) = ∏ i, av (f i) := by
  simp only [av_real, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]

end

/-! ## The two-column sign changes -/

section

abbrev Digit := Fin 4 → Bool
abbrev Sector := Bool × Digit
abbrev Label := Bool × Sector

lemma digit_card : Fintype.card Digit = 16 := by
  simp [Digit]

def bit (a b : Bool) : ℝ := if a = true ∧ b = true then -1 else 1

lemma bit_abs (a b : Bool) : |bit a b| = 1 := by
  unfold bit; split <;> simp

lemma bit_corr (x y : Bool) :
    av (fun i : Bool => bit x i * bit y i) = if x = y then 1 else 0 := by
  cases x <;> cases y <;> norm_num [av_real, Fintype.sum_bool, bit]

def wal (x j : Digit) : ℝ := ∏ i, bit (x i) (j i)

lemma wal_abs (x j : Digit) : |wal x j| = 1 := by
  simp [wal, Finset.abs_prod, bit_abs]

lemma wal_comm (x j : Digit) : wal x j = wal j x := by
  simp only [wal, bit, and_comm]

lemma wal_corr (x y : Digit) :
    av (fun i => wal x i * wal y i) = if x = y then 1 else 0 := by
  simp only [wal, ← Finset.prod_mul_distrib]
  rw [av_pi (fun k i => bit (x k) i * bit (y k) i)]
  simp only [bit_corr, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    Finset.prod_const_one, ← funext_iff]

lemma sign_sq {a : ℝ} (h : |a| = 1) : a * a = 1 := by
  simpa [sq] using (sq_abs a).symm.trans (congrArg (fun t : ℝ => t^2) h)

/-- Different labels flip different pairs among the sixteen columns. -/
def masks : Label ↪ {S : Finset Digit // S.card = 2} :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_finset_len, digit_card]
    simp only [Label, Sector, Fintype.card_prod, Fintype.card_bool, digit_card]
    decide))

def flipSign (S : Finset Digit) (i : Digit) : ℝ := if i ∈ S then -1 else 1

lemma flip_abs (S : Finset Digit) (i : Digit) : |flipSign S i| = 1 := by
  unfold flipSign; split <;> simp

def base (a : Label) (x i : Digit) := flipSign (masks a).val i * wal x i

lemma base_abs (a : Label) (x i : Digit) : |base a x i| = 1 := by
  rw [base, abs_mul, flip_abs, wal_abs, one_mul]

lemma base_col (a : Label) (i j : Digit) :
    av (fun x => base a x i * base a x j) = if i = j then 1 else 0 := by
  have e : (fun x => base a x i * base a x j) =
      fun x => (flipSign (masks a).val i * flipSign (masks a).val j) * (wal i x * wal j x) := by
    funext x
    rw [base, base, wal_comm x i, wal_comm x j, mul_mul_mul_comm]
  rw [e, av_mul, wal_corr]
  split
  · subst j; rw [mul_one, sign_sq (flip_abs _ _)]
  · exact mul_zero _

lemma base_row (a : Label) (x y : Digit) :
    av (fun i => base a x i * base a y i) = if x = y then 1 else 0 := by
  have e : (fun i => base a x i * base a y i) = fun i => wal x i * wal y i := by
    funext i
    rw [base, base, mul_mul_mul_comm, sign_sq (flip_abs _ _), one_mul]
  rw [e, wal_corr]

lemma flip_error (S : Finset Digit) (f : Digit → ℝ) (hf : ∀ i, |f i| = 1) :
    |(∑ i, flipSign S i * f i) - ∑ i, f i| ≤ 2 * S.card := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Digit, if i ∈ S then (2 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : i ∈ S
      · rw [flipSign, if_pos h, if_pos h, show (-1 : ℝ) * f i - f i = -2 * f i by ring,
          abs_mul, hf]; norm_num
      · simp [flipSign, h]
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]; simp [mul_comm]

lemma mask_corr (S T : Finset Digit) :
    (∑ i, flipSign S i * flipSign T i) =
      16 - 2 * S.card - 2 * T.card + 4 * (S ∩ T).card := by
  have h (i : Digit) : flipSign S i * flipSign T i = (1 : ℝ) -
      (if i ∈ S then 2 else 0) - (if i ∈ T then 2 else 0) +
        (if i ∈ S ∩ T then 4 else 0) := by
    by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;> norm_num [flipSign, ha, hb]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, digit_card, nsmul_eq_mul]
  push_cast
  ring

/-- The only estimate on the seed matrices. Each distinct pair of labels
has all cross correlations at most 3/4, even for the same row index. -/
lemma base_estimate {a b : Label} (hab : a ≠ b) (x y : Digit) :
    |av (fun i => base a x i * base b y i)| ≤ 3 / 4 := by
  have hS := (masks a).property
  have hT := (masks b).property
  rw [av_real, digit_card, abs_mul]
  have hs : |∑ i, base a x i * base b y i| ≤ 12 := by
    by_cases hxy : x = y
    · subst y
      have ht : ((masks a).val ∩ (masks b).val).card < (masks a).val.card := by
        apply Finset.card_lt_card
        refine ⟨Finset.inter_subset_left, fun h => hab (masks.injective (Subtype.ext ?_))⟩
        exact Finset.eq_of_subset_of_card_le (h.trans Finset.inter_subset_right) (by omega)
      have hi : (((masks a).val ∩ (masks b).val).card : ℝ) ≤ 1 := by
        exact_mod_cast (show ((masks a).val ∩ (masks b).val).card ≤ 1 by omega)
      have he (i : Digit) : base a x i * base b x i =
          flipSign (masks a).val i * flipSign (masks b).val i := by
        rw [base, base, mul_mul_mul_comm, sign_sq (wal_abs _ _), mul_one]
      simp only [he, mask_corr, hS, hT]
      have hn : (0 : ℝ) ≤ ((masks a).val ∩ (masks b).val).card := by positivity
      norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hw := wal_corr x y
      rw [av_real, if_neg hxy, digit_card] at hw
      have hu := flip_error (masks b).val (fun i => wal x i * wal y i)
        (fun i => by rw [abs_mul, wal_abs, wal_abs, one_mul])
      have hv := flip_error (masks a).val (fun i => flipSign (masks b).val i * (wal x i * wal y i))
        (fun i => by simp only [abs_mul, flip_abs, wal_abs, one_mul])
      rw [hT] at hu
      rw [hS] at hv
      have he (i : Digit) : base a x i * base b y i =
          flipSign (masks a).val i * (flipSign (masks b).val i * (wal x i * wal y i)) := by
        unfold base
        ring
      simp only [he]
      norm_num at hw hu hv
      rw [abs_le] at hu hv ⊢
      constructor <;> linarith
  norm_num
  linarith

end

/-! ## Tensor powers of the seed matrices -/

section

abbrev Word (n : ℕ) := Fin n → Digit
abbrev Row (n : ℕ) := Sector × Word n

def label (n : ℕ) (s : Sector) : Label := (decide (n % 2 = 0), s)

lemma label_adj (n : ℕ) (s t : Sector) : label n s ≠ label (n+1) t := by
  intro h
  have e := congrArg Prod.fst h
  simp only [label, decide_eq_decide] at e
  omega

def twist (s : Sector) (d : Digit) : ℝ :=
  (if s.1 then -1 else 1) * wal s.2 d

lemma twist_abs (s : Sector) (d : Digit) : |twist s d| = 1 := by
  rw [twist, abs_mul, wal_abs, mul_one]
  split <;> simp

lemma twist_zero (d : Digit) : av (fun s => twist s d) = 0 := by
  rw [av_prod, av_real, Fintype.sum_bool]
  simp only [twist, Bool.false_eq_true, if_false, if_true, av_mul]
  ring

lemma twist_col (d e : Digit) : av (fun s => twist s d * twist s e) =
    if d = e then 1 else 0 := by
  rw [av_prod]
  have h (u : Bool) : (fun x => twist (u, x) d * twist (u, x) e) =
      fun x => wal d x * wal e x := by
    funext x
    unfold twist
    rw [wal_comm d x, wal_comm e x]
    cases u <;> simp
  simp only [h, wal_corr, av_const]

variable {n : ℕ}

def frame (a : Label) (x j : Word n) : ℝ := ∏ i, base a (x i) (j i)

def A (r : Row n) (j : Word n) := frame (label n r.1) r.2 j

def B (r : Row n) (j : Word (n+1)) :=
  twist r.1 (j 0) * A r (fun i => j i.succ)

lemma frame_abs (a : Label) (x j : Word n) : |frame a x j| = 1 := by
  simp [frame, Finset.abs_prod, base_abs]

lemma A_abs (r : Row n) (j : Word n) : |A r j| = 1 := frame_abs _ _ _

lemma B_abs (r : Row n) (j : Word (n+1)) : |B r j| = 1 := by
  rw [B, abs_mul, twist_abs, A_abs, one_mul]

lemma frame_col (a : Label) (i j : Word n) :
    av (fun x => frame a x i * frame a x j) = if i = j then 1 else 0 := by
  simp only [frame, ← Finset.prod_mul_distrib]
  rw [av_pi (fun t x => base a x (i t) * base a x (j t))]
  simp only [base_col, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    Finset.prod_const_one, ← funext_iff]

lemma frame_row (a : Label) (x y : Word n) :
    av (fun i => frame a x i * frame a y i) = if x = y then 1 else 0 := by
  simp only [frame, ← Finset.prod_mul_distrib]
  rw [av_pi (fun t i => base a (x t) i * base a (y t) i)]
  simp only [base_row, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    Finset.prod_const_one, ← funext_iff]

def rate : ℝ := 3 / 4

lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_lt : rate < 1 := by norm_num [rate]

lemma frame_cross {a b : Label} (h : a ≠ b) (x y : Word n) :
    |av (fun j => frame a x j * frame b y j)| ≤ rate ^ n := by
  simp only [frame, ← Finset.prod_mul_distrib]
  rw [av_pi (fun t j => base a (x t) j * base b (y t) j), Finset.abs_prod]
  apply (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
    show |av (fun j => base a (x i) j * base b (y i) j)| ≤ rate from
      base_estimate h (x i) (y i))).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end

/-! ## Column orthogonality and row bounds -/

section

variable {n : ℕ}

lemma A_col (i j : Word n) :
    av (fun r => A r i * A r j) = if i = j then 1 else 0 := by
  rw [av_prod]
  simp only [A, frame_col, av_const]

lemma A_B_col (i : Word n) (j : Word (n+1)) :
    av (fun r => A r i * B r j) = 0 := by
  rw [av_prod]
  have h (s : Sector) :
      av (fun x => A (s, x) i * B (s, x) j) =
        (if i = (fun k : Fin n => j k.succ) then 1 else 0 : ℝ) * twist s (j 0) := by
    simp only [A, B, mul_left_comm (frame _ _ i) (twist _ _), av_mul, frame_col]
    ring
  simp only [h, av_mul, twist_zero, mul_zero]

lemma B_A_col (j : Word (n+1)) (i : Word n) :
    av (fun r => B r j * A r i) = 0 := by
  simp only [mul_comm (B _ j), A_B_col]

lemma B_col (i j : Word (n+1)) :
    av (fun r : Row n => B r i * B r j) = if i = j then 1 else 0 := by
  rw [av_prod]
  have h (s : Sector) :
      av (fun x => B (s, x) i * B (s, x) j) =
      (if (fun k : Fin n => i k.succ) = (fun k => j k.succ) then 1 else 0 : ℝ) *
        (twist s (i 0) * twist s (j 0)) := by
    simp only [B, A, mul_mul_mul_comm (twist _ (i 0)) _ (twist _ (j 0)), av_mul, frame_col]
    ring
  simp only [h, av_mul, twist_col]
  by_cases he : i = j
  · simp [he]
  rw [if_neg he]
  split
  next htail =>
    have hx : i 0 ≠ j 0 := by
      intro h0
      apply he
      funext k
      refine Fin.cases h0 (fun t => ?_) k
      exact congrFun htail t
    rw [if_neg hx, mul_zero]
  next => rw [zero_mul]

lemma A_cross {r s : Row n} (h : r ≠ s) :
    |av (fun j => A r j * A s j)| ≤ rate ^ n := by
  by_cases e : r.1 = s.1
  · have ne : r.2 ≠ s.2 := fun he => h (Prod.ext e he)
    simp only [A, e, frame_row, if_neg ne, abs_zero]
    exact pow_nonneg rate_pos.le _
  · exact frame_cross (fun hl => e (congrArg Prod.snd hl)) _ _

lemma av_word (f : Word (n+1) → ℝ) :
    av f = av (fun d : Digit => av (fun j : Word n => f (Fin.cons d j))) := by
  have t := av_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Digit)) f
  rw [av_prod] at t
  exact t.symm

lemma B_cons (r : Row n) (d : Digit) (j : Word n) :
    B r (Fin.cons d j) = twist r.1 d * A r j := by
  simp [B]

lemma B_cross {r s : Row n} (h : r ≠ s) :
    |av (fun j => B r j * B s j)| ≤ rate ^ n := by
  rw [av_word]
  apply abs_av_le
  intro d
  simp only [B_cons, mul_mul_mul_comm (twist r.1 d) _ (twist s.1 d), av_mul,
    abs_mul, twist_abs, one_mul]
  exact A_cross h

lemma BA_cross (r : Row n) (s : Row (n+1)) :
    |av (fun j => B r j * A s j)| ≤ rate ^ n := by
  rw [av_word]
  apply abs_av_le
  intro d
  have e (j : Word n) : A s (Fin.cons d j) =
      base (label (n+1) s.1) (s.2 0) d *
        frame (label (n+1) s.1) (fun i : Fin n => s.2 i.succ) j := by
    unfold A frame
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [e, B_cons, mul_mul_mul_comm (twist _ _) _ (base _ _ _), av_mul,
    abs_mul, twist_abs, base_abs, one_mul]
  exact frame_cross (label_adj n _ _) _ _

lemma central (r s : Row n) :
    |av (fun j => A r j * A s j) - av (fun j => B r j * B s j)| ≤ 2 * rate ^ n := by
  by_cases h : r = s
  · subst s
    simp only [sign_sq (A_abs _ _), sign_sq (B_abs _ _), av_const, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg rate_pos.le _)
  · exact (abs_sub _ _).trans (by linarith [A_cross h, B_cross h])

end

/-! ## The dual of an ℓ² sum -/

section

abbrev DSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := StrongDual ℝ E

variable (V : ℕ → Type) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]

def pairing : lp (fun n => DSpace (V n)) 2 →L[ℝ] DSpace (lp V 2) :=
  lp.dualPairing 2 2 (fun i => ContinuousLinearMap.id ℝ (DSpace (V i)))
    (K := 1) (fun i => by simpa using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := DSpace (V i))))

lemma pairing_apply (y : lp (fun n => DSpace (V n)) 2) (x : lp V 2) :
    pairing V y x = ∑' i, y i (x i) := rfl

lemma pairing_single (y : lp (fun n => DSpace (V n)) 2) (i : ℕ) (v : V i) :
    pairing V y (lp.single 2 i v) = y i v := by
  rw [pairing_apply, tsum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, map_zero]

lemma large_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : DSpace E) : ∃ x : E, g x = ‖x‖ ^ 2 ∧ ‖g‖ ≤ 2 * ‖x‖ := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  have hp := norm_pos_iff.mpr hg
  have he : ∃ v, ‖v‖ = 1 ∧ ‖g‖ / 2 < ‖g v‖ := by
    by_contra! h
    have hh := ContinuousLinearMap.opNorm_le_of_unit_norm (f := g) (by positivity) h
    linarith
  obtain ⟨v, hv, hv'⟩ := he
  refine ⟨g v • v, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, sq]
  · rw [norm_smul, hv, mul_one]
    linarith

lemma pairing_surjective : Function.Surjective (pairing V) := by
  intro f
  let g := fun i => f.comp (lp.singleContinuousLinearMap ℝ V 2 i)
  choose v hv hu using fun i => large_test (g i)
  have hg : Memℓp g 2 := by
    apply memℓp_gen' (C := 4 * ‖f‖ ^ 2)
    intro s
    let w : lp V 2 := ∑ i ∈ s, lp.single 2 i (v i)
    have hw : ‖w‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        lp.norm_sum_single (p := 2) (by norm_num) v s
    have he : f w = ‖w‖ ^ 2 := by
      rw [hw, show w = ∑ i ∈ s, lp.single 2 i (v i) from rfl, map_sum]
      exact Finset.sum_congr rfl fun i _ => hv i
    have hw' : ‖w‖ ≤ ‖f‖ := by
      have h := f.le_opNorm w
      rw [he, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
      nlinarith [norm_nonneg f, norm_nonneg w]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    calc
      _ ≤ ∑ i ∈ s, 4 * ‖v i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [hu i, norm_nonneg (g i), norm_nonneg (v i)]
      _ = 4 * ‖w‖ ^ 2 := by rw [hw, Finset.mul_sum]
      _ ≤ _ := by gcongr
  refine ⟨⟨g, hg⟩, ?_⟩
  ext x
  have h := lp.hasSum_single (p := 2) (by simp) x
  apply (h.mapL (pairing V ⟨g, hg⟩)).unique
  simp only [pairing_single]
  exact h.mapL f

end

/-! ## Reflexivity of the ambient space -/

section

variable (V : ℕ → Type) [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]

lemma lp_reflexive (h : ∀ i, IsReflexive (V i)) : IsReflexive (lp V 2) := by
  intro F
  obtain ⟨g, hg⟩ := pairing_surjective (fun n => DSpace (V n)) (F.comp (pairing V))
  choose v hv using fun i => h i (g i)
  have hm : Memℓp v 2 := by
    apply Memℓp.of_norm
    have he : (fun i => ‖v i‖) = (fun i => ‖g i‖) := by
      funext i
      rw [← hv i]
      exact ((NormedSpace.inclusionInDoubleDualLi (E := V i) ℝ).norm_map (v i)).symm
    rw [he]
    exact (lp.memℓp g).norm
  refine ⟨⟨v, hm⟩, ?_⟩
  ext f
  obtain ⟨y, rfl⟩ := pairing_surjective V f
  change pairing V y ⟨v, hm⟩ = (F.comp (pairing V)) y
  rw [← hg, pairing_apply, pairing_apply]
  apply tsum_congr
  intro i
  rw [← hv i]
  rfl

lemma pi_reflexive (I : Type) [Fintype I] : IsReflexive (I → ℝ) := by
  intro F
  let p : I → DSpace (I → ℝ) := fun i => ContinuousLinearMap.proj i
  let e : I → I → ℝ := fun i => Pi.single i 1
  let x := fun i => F (p i)
  have expand (v : I → ℝ) : (∑ i, v i • e i) = v := by
    have he (i) : v i • e i = Pi.single i (v i) := by
      simp only [e, ← Pi.single_smul', smul_eq_mul, mul_one]
    simp only [he]
    funext a
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  refine ⟨x, ?_⟩
  ext f
  have he : f = ∑ i, f (e i) • p i := by
    ext v
    conv_lhs => arg 2; rw [← expand v]
    simp only [map_sum, map_smul, smul_eq_mul, sum_apply,
      smul_apply, p, ContinuousLinearMap.proj_apply, mul_comm]
  change f x = F f
  conv_rhs => arg 2; rw [he]
  conv_lhs => arg 2; rw [← expand x]
  simp only [map_sum, map_smul, smul_eq_mul, x, mul_comm]

lemma block_reflexive (I : ℕ → Type) [∀ i, Fintype (I i)] :
    IsReflexive (lp (fun i => I i → ℝ) 2) :=
  lp_reflexive _ (fun i => pi_reflexive (I i))

end

/-! ## Closed subspaces, duals and products -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma dual_reflexive (h : IsReflexive E) : IsReflexive (DSpace E) := by
  intro G
  refine ⟨G.comp (NormedSpace.inclusionInDoubleDual ℝ E), ?_⟩
  ext f
  obtain ⟨x, rfl⟩ := h f
  rfl

lemma prod_reflexive (hE : IsReflexive E) (hF : IsReflexive F) : IsReflexive (E × F) := by
  intro G
  let p := ContinuousLinearMap.fst ℝ E F
  let q := ContinuousLinearMap.snd ℝ E F
  obtain ⟨x, hx⟩ := hE (G.comp (p.precomp ℝ))
  obtain ⟨y, hy⟩ := hF (G.comp (q.precomp ℝ))
  refine ⟨(x, y), ?_⟩
  ext f
  let u := f.comp (ContinuousLinearMap.inl ℝ E F)
  let v := f.comp (ContinuousLinearMap.inr ℝ E F)
  have he : f = u.comp p + v.comp q := by
    apply ContinuousLinearMap.ext
    intro z
    change f z = f (z.1, 0) + f (0, z.2)
    rw [← map_add]
    simp
  rw [he, map_add, map_add]
  exact congrArg₂ (fun r s : ℝ => r + s) (DFunLike.congr_fun hx u) (DFunLike.congr_fun hy v)

lemma sub_reflexive (hE : IsReflexive E) (X : Submodule ℝ E) (hc : IsClosed (X : Set E)) :
    IsReflexive X := by
  let _ := hc
  intro G
  obtain ⟨x, hx⟩ := hE (G.comp (X.subtypeL.precomp ℝ))
  have he (f : DSpace E) : f x = G (f.comp X.subtypeL) := DFunLike.congr_fun hx f
  have hm : x ∈ X := by
    obtain ⟨u, _, hu⟩ := exists_dual_vector'' ℝ (X.mkQL x)
    have hz : (u.comp X.mkQL).comp X.subtypeL = 0 := by
      ext v
      change u (X.mkQL (v : E)) = 0
      have hv : X.mkQL (v : E) = 0 := by simp [Submodule.mkQL_apply]
      rw [hv, map_zero]
    have hz' := he (u.comp X.mkQL)
    rw [hz, map_zero, ContinuousLinearMap.comp_apply, hu] at hz'
    have hn : ‖X.mkQL x‖ = 0 := by simpa using hz'
    simpa [Submodule.mkQL_apply] using (norm_eq_zero.mp hn)
  refine ⟨⟨x, hm⟩, ?_⟩
  ext f
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq X f
  have eq : g.comp X.subtypeL = f := by ext v; exact hg v
  rw [← eq]
  exact he g

end

/-! ## The space generated by adjacent-block columns -/

section

abbrev Place (n : ℕ) := Fin (n + 1) × Row n
abbrev Layer (n : ℕ) := Place n → ℝ
abbrev Big := lp Layer 2

/-- Paint one colour of a block and extend by zero to all other colours. -/
def paint (n k : ℕ) : (Row n → ℝ) →L[ℝ] Layer n :=
  ContinuousLinearMap.pi fun p : Place n =>
    if p.1.val = k then ContinuousLinearMap.proj p.2 else 0

lemma paint_at {n : ℕ} (k : ℕ) (f : Row n → ℝ) (p : Place n) :
    paint n k f p = if p.1.val = k then f p.2 else 0 := by
  by_cases h : p.1.val = k <;> simp [paint, h]

def layerIn (n : ℕ) : Layer n →L[ℝ] Big := lp.singleContinuousLinearMap ℝ Layer 2 n

def cell (n k : ℕ) := (layerIn n).comp (paint n k)

lemma cell_at {n : ℕ} (k : ℕ) (f : Row n → ℝ) (p : Place n) :
    cell n k f n p = if p.1.val = k then f p.2 else 0 := by
  change lp.single (E := Layer) 2 n (paint n k f) n p = _
  rw [lp.single_apply_self, paint_at]

lemma cell_away {n m : ℕ} (k : ℕ) (f : Row n → ℝ) (h : m ≠ n) :
    cell n k f m = 0 := lp.single_apply_ne 2 n _ h

lemma layer_norm (n : ℕ) (v : Layer n) : ‖layerIn n v‖ = ‖v‖ :=
  lp.norm_single (E := Layer) (by norm_num : (0 : ENNReal) < 2) n v

lemma cell_bound {n : ℕ} (k : ℕ) {f : Row n → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r, |f r| ≤ b) : ‖cell n k f‖ ≤ b := by
  rw [cell, ContinuousLinearMap.comp_apply, layer_norm]
  apply (pi_norm_le_iff_of_nonneg hb).2
  intro p
  rw [paint_at, Real.norm_eq_abs]
  split
  · exact h _
  · simpa

def bvec {n : ℕ} (j : Word (n+1)) (r : Row n) := B r j
def avec {n : ℕ} (j : Word n) (r : Row n) := A r j

/-- Each column straddles two adjacent blocks. -/
def column (k n : ℕ) (j : Word (n+1)) : Big :=
  cell n k (bvec j) + cell (n+1) k (avec j)

def generators : Set Big :=
  {x | ∃ (k n : ℕ) (j : Word (n+1)), k ≤ n ∧ x = column k n j}

def spaceX := (Submodule.span ℝ generators).topologicalClosure
abbrev X := ↥spaceX
abbrev Y := X × DSpace X

lemma closed_X : IsClosed (spaceX : Set Big) := Submodule.isClosed_topologicalClosure _

instance complete_X : CompleteSpace X := closed_X.completeSpace_coe

lemma reflexive_Y : IsReflexive Y := by
  have h : IsReflexive X := sub_reflexive (block_reflexive Place) spaceX closed_X
  exact prod_reflexive h (dual_reflexive h)

lemma column_mem {k n : ℕ} (h : k ≤ n) (j : Word (n+1)) : column k n j ∈ spaceX :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (show column k n j ∈ generators from
    ⟨k, n, j, h, rfl⟩))

def vec (k n : ℕ) (j : Word (n+1)) : X :=
  if h : k ≤ n then ⟨column k n j, column_mem h j⟩ else 0

lemma vec_val {k n : ℕ} (h : k ≤ n) (j : Word (n+1)) :
    (vec k n j : Big) = column k n j := by rw [vec, dif_pos h]

end

/-! ## Reading a single colour -/

section

/-- Copy colour k into colour zero. The other colours are erased. -/
def readLayer (k n : ℕ) : Layer n →L[ℝ] Layer n :=
  if hk : k ≤ n then
    ContinuousLinearMap.pi fun p : Place n => if p.1.val = 0 then
      ContinuousLinearMap.proj (⟨k, Nat.lt_succ_of_le hk⟩, p.2) else 0
  else 0

lemma readLayer_norm (k n : ℕ) : ‖readLayer k n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro p
  by_cases h : k ≤ n
  · by_cases hp : p.1.val = 0
    · simp only [readLayer, dif_pos h, ContinuousLinearMap.pi_apply, if_pos hp,
        ContinuousLinearMap.proj_apply]
      exact norm_le_pi_norm v _
    · simp only [readLayer, dif_pos h, ContinuousLinearMap.pi_apply, if_neg hp]
      simp
  · simp [readLayer, h]

def readBig (k : ℕ) : Big →L[ℝ] Big :=
  lp.mapCLM 2 (readLayer k) zero_le_one (readLayer_norm k)

lemma read_cell (k : ℕ) {l n : ℕ} (h : l ≤ n) (f : Row n → ℝ) :
    readBig k (cell n l f) = if k = l then cell n 0 f else 0 := by
  apply lp.ext
  funext m
  change readLayer k m (cell n l f m) = _
  by_cases e : m = n
  · subst m
    funext p
    by_cases hk : k ≤ n
    · rw [readLayer, dif_pos hk, ContinuousLinearMap.pi_apply]
      by_cases he : k = l <;> by_cases hp : p.1.val = 0 <;>
        simp only [hp, he, cell_at, ContinuousLinearMap.proj_apply, if_true, if_false] <;> simp
    · have ne : k ≠ l := by omega
      simp [readLayer, hk, ne]
  · rw [cell_away l f e, map_zero]
    split
    · exact (cell_away 0 f e).symm
    · rfl

lemma read_column (k : ℕ) {l n : ℕ} (h : l ≤ n) (j : Word (n+1)) :
    readBig k (column l n j) = if k = l then column 0 n j else 0 := by
  rw [column, map_add, read_cell k h, read_cell k (Nat.le_succ_of_le h)]
  split <;> simp [column]

lemma on_X {U : Submodule ℝ Big} (hc : IsClosed (U : Set Big))
    (hg : ∀ (k n : ℕ) (j : Word (n+1)), k ≤ n → column k n j ∈ U) : spaceX ≤ U := by
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨k, n, j, h, rfl⟩
  exact hg k n j h

lemma read_mem (k : ℕ) (x : X) : readBig k (x : Big) ∈ spaceX := by
  have h : spaceX ≤ spaceX.comap (readBig k).toLinearMap := by
    apply on_X (closed_X.preimage (readBig k).continuous)
    intro l n j hl
    change readBig k (column l n j) ∈ spaceX
    rw [read_column k hl]
    split
    · exact column_mem (Nat.zero_le n) j
    · exact spaceX.zero_mem
  exact h x.property

def readX (k : ℕ) : X →L[ℝ] X :=
  ((readBig k).comp spaceX.subtypeL).codRestrict spaceX (read_mem k)

lemma readX_le (k : ℕ) (x : X) : ‖readX k x‖ ≤ ‖x‖ := by
  have h : ‖readBig k‖ ≤ 1 :=
    lp.norm_mapCLM_le 2 _ zero_le_one (readLayer_norm k)
  exact ((readBig k).le_of_opNorm_le h (x : Big)).trans_eq (one_mul _)

lemma read_vec (k : ℕ) {l n : ℕ} (h : l ≤ n) (j : Word (n+1)) :
    readX k (vec l n j) = if k = l then vec 0 n j else 0 := by
  apply Subtype.ext
  change readBig k (vec l n j : Big) = _
  rw [vec_val h, read_column k h]
  split
  · exact (vec_val (Nat.zero_le n) j).symm
  · rfl

end

/-! ## Recovering a coefficient from either block -/

section

def probe (n : ℕ) (r : Row n) : DSpace Big :=
  (ContinuousLinearMap.proj ((0 : Fin (n+1)), r) : DSpace (Layer n)).comp
    (lp.evalCLM ℝ Layer 2 n)

lemma probe_norm (n : ℕ) (r : Row n) : ‖probe n r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (norm_le_pi_norm (x n) (0, r)).trans (lp.norm_apply_le_norm (by norm_num) x n)

def sample (n : ℕ) (f : Row n → ℝ) : DSpace Big :=
  av (fun r => f r • probe n r)

lemma sample_apply (n : ℕ) (f : Row n → ℝ) (x : Big) :
    sample n f x = av (fun r => f r * (x n) (0, r)) := by
  simp only [sample, av, smul_apply, sum_apply, smul_eq_mul]
  rfl

lemma sample_paint (n k : ℕ) (f g : Row n → ℝ) :
    sample n f (cell n k g) = if k = 0 then av (fun r => f r * g r) else 0 := by
  rw [sample_apply]
  by_cases h : k = 0
  · simp [cell_at, h]
  · simp [cell_at, h, Ne.symm h, av_const]

lemma sample_away {n m : ℕ} (k : ℕ) (f : Row n → ℝ) (g : Row m → ℝ) (h : n ≠ m) :
    sample n f (cell m k g) = 0 := by
  simp only [sample_apply, cell_away k g h, Pi.zero_apply, mul_zero, av_const]

lemma sample_b (k n m : ℕ) (i : Word (n+1)) (j : Word (m+1)) (h : n ≠ m) :
    sample n (bvec i) (column k m j) = 0 := by
  rw [column, map_add, sample_away k _ _ h, zero_add]
  by_cases e : n = m+1
  · subst n
    rw [sample_paint]
    simp only [avec, bvec, B_A_col, ite_self]
  · exact sample_away _ _ _ e

lemma sample_a (k n m : ℕ) (i : Word (n+1)) (j : Word (m+1)) (h : n ≠ m) :
    sample (n+1) (avec i) (column k m j) = 0 := by
  rw [column, map_add, sample_away k _ _ (show n+1 ≠ m+1 by omega), add_zero]
  by_cases e : m = n+1
  · subst m
    rw [sample_paint]
    simp only [avec, bvec, A_B_col, ite_self]
  · exact sample_away _ _ _ (Ne.symm e)

lemma same_sample (k n m : ℕ) (i : Word (n+1)) (j : Word (m+1)) :
    sample n (bvec i) (column k m j) = sample (n+1) (avec i) (column k m j) := by
  by_cases h : n = m
  · subst m
    rw [column, map_add, map_add, sample_away k _ _ (show n ≠ n+1 by omega),
      sample_away k _ _ (show n+1 ≠ n by omega), add_zero, zero_add,
      sample_paint, sample_paint]
    simp only [avec, bvec, A_col, B_col]
  · rw [sample_a _ _ _ _ _ h, sample_b _ _ _ _ _ h]

end

/-! ## A common family of dual vectors -/

section

/-- The functionals read colour zero only. All colours will use these
same functionals in the second factor of the tensor product. -/
def testX (n : ℕ) (r : Row n) : DSpace X := (probe n r).comp spaceX.subtypeL

lemma testX_le (n : ℕ) (r : Row n) : ‖testX n r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  exact (probe n r).le_of_opNorm_le (probe_norm n r) (x : Big)

def coord (n : ℕ) (i : Word (n+1)) : DSpace X :=
  (sample n (bvec i)).comp spaceX.subtypeL

lemma sample_rest (n : ℕ) (f : Row n → ℝ) :
    (sample n f).comp spaceX.subtypeL = av (fun r => f r • testX n r) := by
  ext x
  simp only [sample, av, ContinuousLinearMap.comp_apply, smul_apply, sum_apply]
  rfl

lemma coord_B (n : ℕ) (i : Word (n+1)) :
    coord n i = av (fun r : Row n => B r i • testX n r) := sample_rest _ _

lemma coord_A (n : ℕ) (i : Word (n+1)) :
    coord n i = av (fun r : Row (n+1) => A r i • testX (n+1) r) := by
  have h : spaceX ≤ (sample n (bvec i) - sample (n+1) (avec i)).ker := by
    apply on_X (ContinuousLinearMap.isClosed_ker _)
    intro k m j _
    change sample n (bvec i) (column k m j) - sample (n+1) (avec i) (column k m j) = 0
    rw [same_sample, sub_self]
  refine Eq.trans ?_ (sample_rest (n+1) (avec i))
  ext x
  exact sub_eq_zero.mp (show sample n (bvec i) (x : Big) -
    sample (n+1) (avec i) (x : Big) = 0 from h x.property)

lemma unit_act {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : |c| = 1) (x : E) : ‖c • x‖ = ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, hc, one_mul]

lemma coord_le (n : ℕ) (i : Word (n+1)) : ‖coord n i‖ ≤ 1 := by
  rw [coord_B]
  apply norm_av_le
  intro r
  exact (unit_act (B_abs r i) (testX n r)).le.trans (testX_le n r)

lemma coord_vec (n : ℕ) (i : Word (n+1)) : coord n i (vec 0 n i) = 1 := by
  change sample n (bvec i) (vec 0 n i : Big) = _
  rw [vec_val (Nat.zero_le _), column, map_add,
    sample_away _ _ _ (show n ≠ n+1 by omega), add_zero, sample_paint, if_pos rfl]
  simp only [bvec, B_col, if_true]

lemma coord_read (k : ℕ) {l n : ℕ} (h : l ≤ n) (j : Word (n+1)) :
    coord n j (readX k (vec l n j)) = if k = l then 1 else 0 := by
  rw [read_vec k h]
  split
  · exact coord_vec _ _
  · exact map_zero _

end

/-! ## The bound for finite colour combinations -/

section

lemma disjoint_layers (s : Finset ℕ) (c : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ k ∈ s, |c k| ≤ b) (n : ℕ) (f : Row n → ℝ) (hf : ∀ r, |f r| = 1) :
    ‖∑ k ∈ s, c k • cell n k f‖ ≤ b := by
  have hh : (∑ k ∈ s, c k • cell n k f) =
      layerIn n (∑ k ∈ s, c k • paint n k f) := by
    simp only [cell, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  rw [hh, layer_norm]
  apply (pi_norm_le_iff_of_nonneg hb).2
  intro p
  simp only [Finset.sum_apply, Pi.smul_apply, paint_at, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Real.norm_eq_abs]
  split
  next hk =>
    rw [abs_mul, hf, mul_one]
    exact hc _ hk
  next => simpa

lemma vec_sum_le (s : Finset ℕ) (c : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ k ∈ s, |c k| ≤ b) {n : ℕ} (hn : ∀ k ∈ s, k ≤ n) (j : Word (n+1)) :
    ‖∑ k ∈ s, c k • vec k n j‖ ≤ 2 * b := by
  have he : spaceX.subtypeL (∑ k ∈ s, c k • vec k n j) = ∑ k ∈ s, c k • column k n j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul]
    exact congrArg (fun x : Big => c k • x) (vec_val (hn k hk) j)
  change ‖spaceX.subtypeL _‖ ≤ _
  rw [he]
  simp only [column, smul_add, Finset.sum_add_distrib]
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (disjoint_layers s c hb hc n _ (fun r => B_abs r j))
    (disjoint_layers s c hb hc (n+1) _ (fun r => A_abs r j)))

end

/-! ## The three-block estimate -/

section

lemma av_add {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : I → E) :
    av (fun i => f i + g i) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, smul_add]

lemma av_at {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℝ) (r : J) :
    av f r = av (fun i => f i r) := by
  simp only [av, Pi.smul_apply, Finset.sum_apply]

def weighted (k n : ℕ) (w : Word (n+1) → ℝ) : X :=
  av (fun j => w j • vec k n j)

lemma split_weighted {k n : ℕ} (h : k ≤ n) (w : Word (n+1) → ℝ) :
    spaceX.subtypeL (weighted k n w) =
      cell n k (av (fun j => w j • bvec j)) + cell (n+1) k (av (fun j => w j • avec j)) := by
  have he (j : Word (n+1)) : spaceX.subtypeL (vec k n j) = column k n j := vec_val h j
  simp only [weighted, map_av, map_smul, he, column, smul_add, av_add]

def jump (k n : ℕ) (r : Row (n+1)) :=
  weighted k n (A r) - weighted k (n+1) (B r)

lemma jump_bound {k n : ℕ} (h : k ≤ n) (r : Row (n+1)) :
    ‖jump k n r‖ ≤ 4 * rate ^ n := by
  have hp := pow_nonneg rate_pos.le n
  have hq : rate ^ (n+1) ≤ rate ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right hp rate_lt.le
  let L := av (fun j => A r j • bvec j)
  let M := av (fun j => A r j • avec j) - av (fun j => B r j • bvec j)
  let R := av (fun j => B r j • avec j)
  have hl : ‖cell n k L‖ ≤ rate ^ n := by
    apply cell_bound k hp
    intro s
    simp only [L, av_at, Pi.smul_apply, smul_eq_mul, bvec]
    simpa only [mul_comm (B s _)] using BA_cross s r
  have hm : ‖cell (n+1) k M‖ ≤ 2 * rate ^ (n+1) := by
    apply cell_bound k (mul_nonneg zero_le_two (pow_nonneg rate_pos.le _))
    intro s
    simp only [M, Pi.sub_apply, av_at, Pi.smul_apply, smul_eq_mul, avec, bvec]
    exact central r s
  have hr : ‖cell (n+2) k R‖ ≤ rate ^ (n+1) := by
    apply cell_bound k (pow_nonneg rate_pos.le _)
    intro s
    simp only [R, av_at, Pi.smul_apply, smul_eq_mul, avec]
    exact BA_cross r s
  have he : spaceX.subtypeL (jump k n r) =
      cell n k L + cell (n+1) k M - cell (n+2) k R := by
    rw [jump, map_sub, split_weighted h, split_weighted (Nat.le_succ_of_le h)]
    unfold L M R
    rw [map_sub]
    abel
  change ‖spaceX.subtypeL (jump k n r)‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans (by linarith))

end

/-! ## Products and functionals on the completed tensor square -/

section

open UniformSpace

abbrev Algebraic (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ⨂[ℝ] _ : Fin 2, E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def atom : E →ₗ[ℝ] E →ₗ[ℝ] Algebraic E :=
  (MultilinearMap.ofSubsingletonₗ ℝ ℝ E (Algebraic E) (0 : Fin 1)).symm.toLinearMap.comp
    (PiTensorProduct.tprod ℝ (s := fun _ : Fin 2 => E)).curryLeft

lemma atom_eq (m : Fin 2 → E) : atom (m 0) (m 1) = PiTensorProduct.tprod ℝ m := by
  change PiTensorProduct.tprod ℝ (s := fun _ : Fin 2 => E)
    (Fin.cons (m 0) (fun _ => m 1)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma atom_norm (x y : E) : ‖atom x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖atom (![x,y] 0) (![x,y] 1)‖ ≤ _
  rw [atom_eq]
  simpa [Fin.prod_univ_two] using PiTensorProduct.projectiveSeminorm_tprod_le ![x,y]

def completed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Algebraic E →ₗ[ℝ] ProjTensorSquare E :=
  (Completion.toComplL : Algebraic E →L[ℝ] ProjTensorSquare E).toLinearMap

lemma completed_norm (u : Algebraic E) : ‖completed E u‖ = ‖u‖ :=
  Completion.norm_coe u

lemma completed_dense (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    DenseRange (completed E) := Completion.denseRange_coe

def purePair : E →L[ℝ] E →L[ℝ] ProjTensorSquare E :=
  (atom.compr₂ (completed E)).mkContinuous₂ 1 fun x y => by
    change ‖completed E (atom x y)‖ ≤ _
    rw [completed_norm, one_mul]
    exact atom_norm x y

lemma pair_norm (x y : E) : ‖purePair x y‖ ≤ ‖x‖ * ‖y‖ :=
  (completed_norm (atom x y)).le.trans (atom_norm x y)

def form (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Algebraic E →ₗ[ℝ] ℝ :=
  PiTensorProduct.lift (LinearMap.uncurryLeft (M := fun _ : Fin 2 => E)
    ((MultilinearMap.ofSubsingletonₗ ℝ ℝ E ℝ (0 : Fin 1)).toLinearMap.comp g))

lemma form_atom (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) : form g (atom x y) = g x y := by
  change form g (atom (![x,y] 0) (![x,y] 1)) = _
  rw [atom_eq, form, PiTensorProduct.lift.tprod]
  rfl

lemma form_le (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hg : ∀ x y, ‖g x y‖ ≤ ‖x‖ * ‖y‖)
    (z : Algebraic E) : ‖form g z‖ ≤ 1 * ‖completed E z‖ := by
  let f := PiTensorProduct.lift.symm (form g)
  have hc : ∀ m, ‖f m‖ ≤ 1 * ∏ i, ‖m i‖ := by
    intro m
    change ‖form g (PiTensorProduct.tprod ℝ m)‖ ≤ _
    rw [← atom_eq, Fin.prod_univ_two, one_mul, form_atom]
    exact hg _ _
  have he := PiTensorProduct.norm_eval_le_projectiveSeminorm (f.mkContinuous 1 hc) z
  have hh : ‖f.mkContinuous 1 hc‖ ≤ 1 :=
    MultilinearMap.mkContinuous_norm_le _ zero_le_one _
  have ef : PiTensorProduct.lift f = form g := PiTensorProduct.lift.apply_symm_apply (form g)
  rw [← ef, completed_norm]
  exact he.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

def decode (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : DSpace (ProjTensorSquare E) :=
  (form g).extendOfNorm (completed E)

lemma decode_le (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hg : ∀ x y, ‖g x y‖ ≤ ‖x‖ * ‖y‖)
    (z : ProjTensorSquare E) : ‖decode g z‖ ≤ ‖z‖ := by
  exact (LinearMap.norm_extendOfNorm_apply_le (completed_dense E) 1 (form_le g hg) z).trans_eq
    (one_mul _)

lemma decode_pair (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hg : ∀ x y, ‖g x y‖ ≤ ‖x‖ * ‖y‖)
    (x y : E) : decode g (purePair x y) = g x y := by
  change (form g).extendOfNorm (completed E) (completed E (atom x y)) = _
  rw [LinearMap.extendOfNorm_eq (completed_dense E) ⟨1, form_le g hg⟩, form_atom]

end

/-! ## Detecting one colour by a bilinear form -/

section

/-- The numerical information needed from the construction. The second factor
is independent of the colour k. -/
structure Pattern (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : (k n : ℕ) → Word (n+1) → E
  u : (n : ℕ) → Word (n+1) → DSpace E
  e : (n : ℕ) → Row n → DSpace E
  P : ℕ → E →L[ℝ] E
  u_bound : ∀ n j, ‖u n j‖ ≤ 1
  e_bound : ∀ n r, ‖e n r‖ ≤ 1
  P_bound : ∀ k x, ‖P k x‖ ≤ ‖x‖
  uB : ∀ n i, u n i = av (fun r : Row n => B r i • e n r)
  uA : ∀ n i, u n i = av (fun r : Row (n+1) => A r i • e (n+1) r)
  read : ∀ (k : ℕ) {l n : ℕ}, l ≤ n → ∀ j, u n j (P k (v l n j)) = if k = l then 1 else 0
  sup_bound : ∀ (s : Finset ℕ) (c : ℕ → ℝ) {b : ℝ}, 0 ≤ b → (∀ k ∈ s, |c k| ≤ b) →
    ∀ {n : ℕ}, (∀ k ∈ s, k ≤ n) → ∀ j, ‖∑ k ∈ s, c k • v k n j‖ ≤ 2 * b
  step_bound : ∀ {k n : ℕ}, k ≤ n → ∀ r : Row (n+1),
    ‖av (fun j => A r j • v k n j) - av (fun j => B r j • v k (n+1) j)‖ ≤ 4 * rate ^ n

def model : Pattern X where
  v := vec
  u := coord
  e := testX
  P := readX
  u_bound := coord_le
  e_bound := testX_le
  P_bound := readX_le
  uB := coord_B
  uA := coord_A
  read := coord_read
  sup_bound := vec_sum_le
  step_bound := jump_bound

abbrev Double (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × DSpace E
abbrev Square (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ProjTensorSquare (Double E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Pattern E)

def rankOne : E →L[ℝ] DSpace E →L[ℝ] Square E :=
  (((purePair (E := Double E)).comp (ContinuousLinearMap.inl ℝ E (DSpace E))).flip.comp
    (ContinuousLinearMap.inr ℝ E (DSpace E))).flip

lemma rankOne_le (x : E) (u : DSpace E) : ‖rankOne x u‖ ≤ ‖x‖ * ‖u‖ := by
  have h := pair_norm (E := Double E) (x, 0) (0, u)
  rw [Prod.norm_def, Prod.norm_def] at h
  simp only [norm_zero, max_eq_left (norm_nonneg x), max_eq_right (norm_nonneg u)] at h
  exact h

def detector (k : ℕ) : Double E →ₗ[ℝ] Double E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Double E => y.2 (d.P k x.1))
    (fun x x' y => by simp only [Prod.fst_add, map_add])
    (fun c x y => by simp only [Prod.smul_fst, map_smul])
    (fun x y y' => by simp only [Prod.snd_add, add_apply])
    (fun c x y => by simp only [Prod.smul_snd, smul_apply])

lemma detector_le (k : ℕ) (x y : Double E) : ‖detector d k x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖y.2 (d.P k x.1)‖ ≤ _
  apply (y.2.le_opNorm _).trans
  rw [mul_comm]
  exact mul_le_mul ((d.P_bound k _).trans (norm_fst_le x)) (norm_snd_le y)
    (norm_nonneg y.2) (norm_nonneg x)

def reader (k : ℕ) : DSpace (Square E) := decode (detector d k)

lemma reader_le (k : ℕ) (z : Square E) : ‖reader d k z‖ ≤ ‖z‖ :=
  decode_le _ (detector_le d k) z

lemma reader_pair (k : ℕ) (x : E) (u : DSpace E) :
    reader d k (rankOne x u) = u (d.P k x) :=
  decode_pair (detector d k) (detector_le d k) (x, 0) (0, u)

def z (k n : ℕ) : Square E := av (fun j => rankOne (d.v k n j) (d.u n j))

lemma read_z (k : ℕ) {l n : ℕ} (h : l ≤ n) :
    reader d k (z d l n) = if k = l then 1 else 0 := by
  rw [z, map_av]
  simp only [reader_pair, d.read k h, av_const]

end

/-! ## Convergence of the averaged tensors -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Pattern E)

lemma av_rankOne {I J : Type} [Fintype I] [Fintype J]
    (x : I → E) (u : J → DSpace E) (w : J → I → ℝ) :
    av (fun i => rankOne (x i) (av (fun j => w j i • u j))) =
    av (fun j => rankOne (av (fun i => w j i • x i)) (u j)) := by
  calc
    _ = av (fun i => av (fun j => w j i • rankOne (x i) (u j))) := by
      simp only [map_av, map_smul]
    _ = av (fun j => av (fun i => w j i • rankOne (x i) (u j))) := av_swap _
    _ = _ := by
      apply congrArg av
      funext j
      change _ = rankOne.flip (u j) _
      rw [map_av]
      simp only [map_smul, ContinuousLinearMap.flip_apply]

lemma z_right (k n : ℕ) :
    z d k n = av (fun r => rankOne (av (fun j => A r j • d.v k n j)) (d.e (n+1) r)) := by
  simp only [z, d.uA n]
  exact av_rankOne _ _ A

lemma z_left (k n : ℕ) :
    z d k n = av (fun r => rankOne (av (fun j => B r j • d.v k n j)) (d.e n r)) := by
  simp only [z, d.uB n]
  exact av_rankOne _ _ B

lemma tensor_step {k n : ℕ} (h : k ≤ n) :
    dist (z d k n) (z d k (n+1)) ≤ 4 * rate ^ n := by
  rw [dist_eq_norm, z_right d k n, z_left d k (n+1), ← av_sub]
  apply norm_av_le
  intro r
  let a := av (fun j => A r j • d.v k n j)
  let b := av (fun j => B r j • d.v k (n+1) j)
  change ‖rankOne.flip (d.e (n+1) r) a - rankOne.flip (d.e (n+1) r) b‖ ≤ _
  rw [← map_sub, ContinuousLinearMap.flip_apply]
  exact (rankOne_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (d.e_bound _ _)).trans
    (d.step_bound h r))

lemma z_sum {n : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ k ∈ s, |c k| ≤ b) (hn : ∀ k ∈ s, k ≤ n) :
    ‖∑ k ∈ s, c k • z d k n‖ ≤ 2 * b := by
  simp only [z, ← av_smul, av_sum]
  apply norm_av_le
  intro j
  have he : rankOne.flip (d.u n j) (∑ k ∈ s, c k • d.v k n j) =
      ∑ k ∈ s, c k • rankOne (d.v k n j) (d.u n j) := by
    simp only [map_sum, map_smul, ContinuousLinearMap.flip_apply]
  rw [← he, ContinuousLinearMap.flip_apply]
  exact (rankOne_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (d.u_bound _ _)).trans
    (d.sup_bound s c hb hc hn j))

lemma z_cauchy (k : ℕ) : CauchySeq (z d k) := by
  apply cauchySeq_of_summable_dist
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one rate_pos.le rate_lt).mul_left 4) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.norm_of_nonneg dist_nonneg]
  exact tensor_step d hn

end

/-! ## Extending the map to all null sequences -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Pattern E)

def limitZ (k : ℕ) : Square E := Classical.choose (cauchySeq_tendsto_of_complete (z_cauchy d k))

lemma tendsto_z (k : ℕ) : Tendsto (z d k) atTop (𝓝 (limitZ d k)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (z_cauchy d k))

lemma reader_limit (k l : ℕ) :
    reader d k (limitZ d l) = if k = l then 1 else 0 := by
  apply tendsto_nhds_unique (((reader d k).continuous.tendsto _).comp (tendsto_z d l))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop l] with n hn
  exact (read_z d k hn).symm

lemma limit_sum (s : Finset ℕ) (c : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ k ∈ s, |c k| ≤ b) :
    ‖∑ k ∈ s, c k • limitZ d k‖ ≤ 2 * b := by
  have ht : Tendsto (fun n => ∑ k ∈ s, c k • z d k n) atTop
      (𝓝 (∑ k ∈ s, c k • limitZ d k)) :=
    tendsto_finsetSum _ (fun i _ => (tendsto_z d i).const_smul (c i))
  apply le_of_tendsto ht.norm
  have hh : ∀ᶠ n in atTop, ∀ k ∈ s, k ≤ n :=
    (eventually_all_finset s).mpr (fun i _ => eventually_ge_atTop i)
  filter_upwards [hh] with n hn
  exact z_sum d s c hb hc hn

abbrev NullSeq := ZeroAtInftyContinuousMap ℕ ℝ

lemma null_summable (c : NullSeq) : Summable (fun k => c k • limitZ d k) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have h0 := zero_at_infty c
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0
  have h := (Metric.tendsto_nhds.mp h0) (ε/3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨Finset.range N, fun s hs => (limit_sum d s c
    (show 0 ≤ ε / 3 by positivity) ?_).trans_lt (by linarith)⟩
  intro k hk
  have hkn := Finset.disjoint_left.mp hs hk
  have h' := hN k (le_of_not_gt (fun hlt => hkn (Finset.mem_range.mpr hlt)))
  simpa only [dist_zero_right, Real.norm_eq_abs] using h'.le

def intoSquare : NullSeq →ₗ[ℝ] Square E where
  toFun c := ∑' k, c k • limitZ d k
  map_add' c b := by
    change (∑' k, (c k + b k) • limitZ d k) = _
    exact (tsum_congr (fun k => add_smul (c k) (b k) (limitZ d k))).trans
      ((null_summable d c).tsum_add (null_summable d b))
  map_smul' a c := by
    change (∑' k, (a * c k) • limitZ d k) = a • ∑' k, c k • limitZ d k
    exact (tsum_congr (fun k => mul_smul a (c k) (limitZ d k))).trans
      ((null_summable d c).hasSum.const_smul a).tsum_eq

lemma intoSquare_le (c : NullSeq) : ‖intoSquare d c‖ ≤ 2 * ‖c‖ := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, c k • limitZ d k) atTop
      (𝓝 (intoSquare d c)) := (null_summable d c).hasSum
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall (fun s => limit_sum d s c (norm_nonneg c)
    (fun k _ => BoundedContinuousFunction.norm_coe_le_norm c.toBCF k))

lemma recover (c : NullSeq) (k : ℕ) : reader d k (intoSquare d c) = c k := by
  have h := ((null_summable d c).hasSum.mapL (reader d k)).tsum_eq
  change reader d k (∑' l, c l • limitZ d l) = _
  rw [← h]
  simp only [map_smul, reader_limit, smul_eq_mul, mul_ite, mul_one, mul_zero, tsum_ite_eq']

lemma intoSquare_lower (c : NullSeq) : ‖c‖ ≤ ‖intoSquare d c‖ := by
  apply (BoundedContinuousFunction.norm_le_of_nonempty (f := c.toBCF)).mpr
  intro k
  change ‖c k‖ ≤ _
  rw [← recover d c k]
  exact reader_le _ _ _

lemma witness {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hY : IsReflexive (Double E)) (a : Pattern E) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      IsReflexive U ∧ ContainsCZero (ProjTensorSquare U) := by
  refine ⟨Double E, inferInstance, inferInstance, inferInstance,
    hY, (intoSquare a).mkContinuous 2 (intoSquare_le a),
    1, zero_lt_one, ?_⟩
  intro c
  rw [one_mul]
  exact intoSquare_lower a c

end

end ColourTensors

end

theorem OMA.solution : type_of% @OMA.S_mo_461792.main := by
  exact ColourTensors.witness ColourTensors.reflexive_Y ColourTensors.model
