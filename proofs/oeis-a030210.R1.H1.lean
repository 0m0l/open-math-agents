import OMAReductions.R_oeis_a030210_R1

namespace OMA.R_oeis_a030210_R1

open OMA.S_oeis_a030210
open Polynomial

open Filter Topology
noncomputable section


/- A finite product bound at a slightly larger radius will dominate all the
   coefficient arrays at once. -/

set_option maxHeartbeats 1000000 in
def block (k : ℕ) : ℤ[X] := (1 - X ^ k) ^ 4 * (1 - X ^ (5 * k)) ^ 4

set_option maxHeartbeats 1000000 in
def part (m : ℕ) : ℤ[X] := X * ∏ k ∈ Finset.Icc 1 m, block k

set_option maxHeartbeats 1000000 in
lemma part_step (m : ℕ) : part (m+1) = block (m+1) * part m := by
  unfold part
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m+1)]
  ring

set_option maxHeartbeats 1000000 in
lemma stable (n m : ℕ) (hm : n ≤ m) : (part m).coeff n = etaCoeff n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [part_step, block, mul_assoc, four_factors, four_factors]
    simp only [coeff_step, if_neg (by omega : ¬ m + 1 ≤ n),
      if_neg (by omega : ¬ 5 * (m+1) ≤ n), ih, sub_zero]

set_option maxHeartbeats 1000000 in
lemma eta_zero : etaCoeff 0 = 0 := by simp [etaCoeff]

set_option maxHeartbeats 1000000 in
def mass (r : ℝ) (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖(f.coeff n : ℂ)‖ * r ^ n

set_option maxHeartbeats 1000000 in
lemma mass_mono {r : ℝ} (hr : 0 ≤ r) (f : ℤ[X]) : Monotone (mass r f) := by
  intro m n h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)

set_option maxHeartbeats 1000000 in
lemma mass_step {r : ℝ} (hr : 0 ≤ r) (f : ℤ[X]) (N k : ℕ) :
    mass r ((1 - X ^ k) * f) N ≤ (1 + r^k) * mass r f N := by
  let u (n : ℕ) := ‖(f.coeff n : ℂ)‖ * r ^ n
  let v (n : ℕ) := if k ≤ n then r^k * u (n-k) else 0
  have hv : (∑ n ∈ Finset.range N, v n) ≤ r^k * mass r f N := by
    have hsub : (∑ n ∈ Finset.range N, v n) ≤ ∑ n ∈ Finset.range (k+N), v n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (by intros; dsimp [v,u]; split <;> positivity)
    refine hsub.trans_eq ?_
    rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range k) (f := v)
      (fun i hi => if_neg (by simpa using Finset.mem_range.mp hi : ¬ k ≤ i)), zero_add]
    simp [v, u, mass, Finset.mul_sum]
  rw [add_mul, one_mul]
  refine le_trans ?_ (add_le_add (le_refl _) hv)
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff_step]
  by_cases hn : k ≤ n
  · simp only [v, u, if_pos hn, Int.cast_sub]
    have he : r^k * (‖(f.coeff (n-k) : ℂ)‖ * r^(n-k)) =
        ‖(f.coeff (n-k) : ℂ)‖ * r^n := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hn]
    rw [he, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  · simp [v, hn]

set_option maxHeartbeats 1000000 in
lemma mass_four {r : ℝ} (hr : 0 ≤ r) (f : ℤ[X]) (N k : ℕ) :
    mass r ((1 - X ^ k)^4 * f) N ≤ (1 + r^k)^4 * mass r f N := by
  have aux (m : ℕ) : mass r ((1 - X ^ k)^m * f) N ≤ (1 + r^k)^m * mass r f N := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (mass_step hr _ N k).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  exact aux 4

set_option maxHeartbeats 1000000 in
lemma mass_part {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (m N : ℕ) :
    mass r (part m) N ≤ r * ∏ k ∈ Finset.Icc 1 m, (1+r^k)^8 := by
  induction m with
  | zero =>
    simp only [part, show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.prod_empty, mul_one]
    by_cases hn : 1 < N
    · unfold mass
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hn)]
      · simp
      · intro i _ hi
        simp [coeff_X,Ne.symm hi]
    · unfold mass
      rw [Finset.sum_eq_zero]
      · exact hr
      · intro n h
        have hne : n ≠ 1 := by have := Finset.mem_range.mp h; omega
        simp [coeff_X, Ne.symm hne]
  | succ m ih =>
    rw [part_step, block, mul_assoc, Finset.prod_Icc_succ_top (by omega : 1 ≤ m+1)]
    have hx : r ^ (5 * (m+1)) ≤ r ^ (m+1) :=
      pow_le_pow_of_le_one hr hr'.le (by omega)
    refine (mass_four hr _ _ _).trans (mul_le_mul_of_nonneg_left
      ((mass_four hr _ _ _).trans (mul_le_mul_of_nonneg_left ih (by positivity))) (by positivity) |>.trans ?_)
    rw [← mul_assoc]
    have h : (1 + r ^ (m+1)) ^ 4 * (1+r^(5*(m+1)))^4 ≤ (1+r^(m+1))^8 := by
      rw [show (8 : ℕ) = 4+4 by decide, pow_add _ 4 4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right hx _) _) (by positivity)
    rw [← mul_assoc r, mul_comm _ ((1+r^(m+1))^8)]
    exact mul_le_mul_of_nonneg_right h (by positivity)

set_option maxHeartbeats 1000000 in
lemma geometric_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ‖((part m).coeff n : ℂ)‖ * r ^ n ≤ C := by
  have hs := summable_geometric_of_lt_one hr.le hr'
  refine ⟨r * Real.exp (∑' k : ℕ, r ^ k) ^ 8, by positivity, fun m n => ?_⟩
  have hh : ‖((part m).coeff n : ℂ)‖ * r ^ n ≤ mass r (part m) (n+1) :=
    Finset.single_le_sum (f := fun i => ‖((part m).coeff i : ℂ)‖ * r ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  refine hh.trans ((mass_part hr.le hr' m _).trans ?_)
  rw [Finset.prod_pow]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ∏ k ∈ Finset.Icc 1 m, Real.exp (r^k) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact hs.sum_le_tsum _ (fun _ _ => by positivity)

set_option maxHeartbeats 1000000 in
def term (q : ℂ) (n : ℕ) : ℂ := etaCoeff n * q ^ n

set_option maxHeartbeats 1000000 in
lemma term_bound {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ m n : ℕ, ‖((part m).coeff n : ℂ) * q ^ n‖ ≤ b n := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hr0 := lt_of_le_of_lt (norm_nonneg _) hqr
  obtain ⟨C,hC,h⟩ := geometric_bound hr0 hr
  refine ⟨fun n => C * (‖q‖ / r)^n,
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hqr)).mul_left C, ?_⟩
  intro m n
  dsimp only
  rw [norm_mul, norm_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h m n) (by positivity)

set_option maxHeartbeats 1000000 in
lemma term_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable (term q) := by
  obtain ⟨b,hb,h⟩ := term_bound hq
  apply Summable.of_norm_bounded hb
  intro n
  simpa only [term, stable n n le_rfl] using h n n

set_option maxHeartbeats 1000000 in
lemma eval_partial (q : ℂ) (m : ℕ) :
    (∑' n : ℕ, ((part m).coeff n : ℂ) * q^n) = (part m).eval₂ (Int.castRingHom ℂ) q := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine tsum_eq_sum (s := Finset.range ((part m).natDegree + 1)) ?_
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, zero_mul]

set_option maxHeartbeats 1000000 in
lemma eval_lim {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun m => (part m).eval₂ (Int.castRingHom ℂ) q)
      atTop (𝓝 (∑' n : ℕ, term q n)) := by
  obtain ⟨b,hb,h⟩ := term_bound hq
  simp_rw [← eval_partial]
  apply tendsto_tsum_of_dominated_convergence hb
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    simp [term, stable n m hm]
  · exact Eventually.of_forall h

/- The Euler product and its q-series on the upper half-plane. -/

set_option maxHeartbeats 1000000 in
def tau : ℂ := 2 * Real.pi * Complex.I
set_option maxHeartbeats 1000000 in
def qval (z : ℂ) : ℂ := Complex.exp (tau*z)
set_option maxHeartbeats 1000000 in
def euler (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q^(n+1))
set_option maxHeartbeats 1000000 in
def F (z : ℂ) : ℂ := qval z * (euler (qval z)^4 * euler (qval z^5)^4)

set_option maxHeartbeats 1000000 in
lemma q_ne (z : ℂ) : qval z ≠ 0 := Complex.exp_ne_zero _

set_option maxHeartbeats 1000000 in
lemma q_norm (z : ℂ) : ‖qval z‖ = Real.exp (-(2*Real.pi) * z.im) := by
  rw [qval,Complex.norm_exp]
  congr 1
  simp [tau]

set_option maxHeartbeats 1000000 in
lemma q_small {z : ℂ} (hz : 0 < z.im) : ‖qval z‖ < 1 := by
  rw [q_norm, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) hz

set_option maxHeartbeats 1000000 in
lemma q_mul (n : ℕ) (z : ℂ) : qval (n*z) = qval z ^ n := by
  unfold qval
  rw [mul_left_comm, Complex.exp_nat_mul]

set_option maxHeartbeats 1000000 in
lemma q_int (n : ℤ) (z : ℂ) : qval (z+n) = qval z := by
  unfold qval
  rw [mul_add,Complex.exp_add,mul_comm tau (n:ℂ),Complex.exp_int_mul]
  simp [tau,Complex.exp_two_pi_mul_I]

set_option maxHeartbeats 1000000 in
lemma prod_lim {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun m => ∏ k ∈ Finset.range m, (1-q^(k+1))) atTop (𝓝 (euler q)) := by
  apply Multipliable.tendsto_prod_tprod_nat
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp only [norm_neg, norm_pow]
  exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

set_option maxHeartbeats 1000000 in
lemma part_eval (q : ℂ) (m : ℕ) :
    (part m).eval₂ (Int.castRingHom ℂ) q =
    q * ((∏ k ∈ Finset.range m, (1-q^(k+1)))^4 *
      (∏ k ∈ Finset.range m, (1-(q^5)^(k+1)))^4) := by
  induction m with
  | zero => simp [part]
  | succ m ih =>
    rw [part_step, eval₂_mul, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [block,eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X, pow_mul]
    ring

set_option maxHeartbeats 1000000 in
def series (a : ℕ → ℂ) (z : ℂ) (x : ℂ) : Prop :=
  HasSum (fun n => a n * qval z ^ n) x

set_option maxHeartbeats 1000000 in
def coeffs (n : ℕ) : ℂ := etaCoeff n

set_option maxHeartbeats 1000000 in
lemma F_series {z : ℂ} (hz : 0 < z.im) : series coeffs z (F z) := by
  have hq := q_small hz
  have hq' : ‖qval z ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have h := eval_lim hq
  simp_rw [part_eval] at h
  have he : (∑' n, term (qval z) n) = F z :=
    tendsto_nhds_unique h (tendsto_const_nhds.mul
      (((prod_lim hq).pow 4).mul ((prod_lim hq').pow 4)))
  rw [← he]
  exact (term_summable hq).hasSum

/- Index the p + 1 summands by lines over the residue field. A representative
   row is either (0,1) or (1,j). Multiplication by an invertible matrix
   permutes the lines. -/

section Lines

variable {p : ℕ} [Fact (Nat.Prime p)]

set_option maxHeartbeats 1000000 in
def tag (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

set_option maxHeartbeats 1000000 in
def linked (x y : ZMod p) : Option (Fin p) → Prop
  | none => x = 0
  | some j => y = x * j.val

set_option maxHeartbeats 1000000 in
lemma tag_linked (x y : ZMod p) : linked x y (tag x y) := by
  unfold tag
  split
  · assumption
  · rename_i h
    simp only [linked, ZMod.natCast_zmod_val]
    field_simp

set_option maxHeartbeats 1000000 in
lemma linked_only {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0)
    (i : Option (Fin p)) (hi : linked x y i) : tag x y = i := by
  cases i with
  | none => exact if_pos hi
  | some j =>
    change y = x * j.val at hi
    have hx : x ≠ 0 := by
      intro hz
      exact h.elim (fun h' => h' hz) (fun h' => h' (by rw [hi, hz, zero_mul]))
    unfold tag
    rw [if_neg hx, hi]
    apply congrArg some
    apply Fin.ext
    simp only [mul_div_cancel_left₀ _ hx,ZMod.val_natCast_of_lt j.isLt]

set_option maxHeartbeats 1000000 in
def rowX : Option (Fin p) → ZMod p
  | none => 0
  | some _ => 1

set_option maxHeartbeats 1000000 in
def rowY : Option (Fin p) → ZMod p
  | none => 1
  | some j => j.val

set_option maxHeartbeats 1000000 in
def shuffle (a b c d : ZMod p) (i : Option (Fin p)) :=
  tag (rowX i * a + rowY i * c) (rowX i * b + rowY i * d)

set_option maxHeartbeats 1000000 in
lemma shuffle_injective {a b c d : ZMod p} (h : a*d-b*c ≠ 0) :
    Function.Injective (shuffle a b c d) := by
  have back (i : Option (Fin p)) :
      shuffle d (-b) (-c) a (shuffle a b c d i) = i := by
    let x := rowX i * a + rowY i * c
    let y := rowX i * b + rowY i * d
    have e₁ : x*d + y*(-c) = rowX i * (a*d-b*c) := by dsimp [x,y]; ring
    have e₂ : x*(-b) + y*a = rowY i * (a*d-b*c) := by dsimp [x,y]; ring
    have ht : tag (x*d+y*(-c)) (x*(-b)+y*a) = i := by
      rw [e₁,e₂]
      cases i with
      | none => simp [rowX,tag]
      | some j =>
        simp only [rowX,rowY,one_mul]
        apply linked_only (Or.inl h)
        exact mul_comm _ _
    change shuffle d (-b) (-c) a (tag x y) = i
    by_cases hx : x = 0
    · rw [show tag x y = none from if_pos hx]
      have hy : y ≠ 0 := by
        intro he
        rw [hx,he,zero_mul,zero_mul,add_zero] at e₁ e₂
        cases i <;> simp [rowX, rowY,Ne.symm h] at e₁ e₂
      rw [hx] at ht
      simp only [shuffle,rowX,rowY,zero_mul,zero_add,one_mul]
      simp only [zero_mul,zero_add] at ht
      rw [← ht]
      unfold tag
      simp only [mul_eq_zero,hy,false_or]
      simp only [mul_div_mul_left _ _ hy]
    · unfold shuffle
      rw [show tag x y = some ⟨(y / x).val, ZMod.val_lt _⟩ from if_neg hx]
      simp only [rowX,rowY,one_mul,ZMod.natCast_zmod_val]
      have u : d + y / x * -c = (x*d+y*(-c)) / x := by field_simp
      have v : -b + y / x * a = (x*(-b)+y*a) / x := by field_simp
      rw [u,v,← ht]
      unfold tag
      simp only [div_eq_zero_iff, hx, or_false]
      split <;> simp [div_div_div_cancel_right₀ hx]
  exact Function.LeftInverse.injective (f := shuffle a b c d)
    (g := shuffle d (-b) (-c) a) back

end Lines

/- Work with matrices of determinant e, where e is 1 or 5. In the second
   case the diagonal entries are also divisible by 5. This handles the
   Fricke involution in the same calculation as the determinant-one case. -/

set_option maxHeartbeats 1000000 in
def level (e a b c d : ℤ) : Prop :=
  a*d-b*c=e ∧ 5 ∣ c ∧ e ∣ a ∧ e ∣ d

set_option maxHeartbeats 1000000 in
def lin (a b : ℤ) (u v : ℂ) : ℂ := a*u + b*v

set_option maxHeartbeats 1000000 in
def move (p : ℕ) : Option (Fin p) → ℂ → ℂ → ℂ × ℂ
  | none, u, v => (p*u, v)
  | some j, u, v => (u + j.val*v, p*v)

set_option maxHeartbeats 1000000 in
lemma cancel_level {p : ℕ} (hp : Nat.Prime p) (h5 : ¬ p ∣ 5)
    {e x : ℤ} (he : e = 1 ∨ e = 5) (h : e ∣ p*x) : e ∣ x := by
  rcases he with rfl|rfl
  · exact one_dvd _
  have hne : ¬ (5 : ℤ) ∣ p := by
    intro hv
    have hh : 5 ∣ p := by exact_mod_cast hv
    rcases (Nat.dvd_prime hp).mp hh with ht|ht
    · omega
    · exact h5 (ht.symm ▸ dvd_refl _)
  exact (show Prime (5 : ℤ) by norm_num).dvd_or_dvd h |>.resolve_left hne

section Lines

variable {p : ℕ} [Fact (Nat.Prime p)]

set_option maxHeartbeats 1000000 in
lemma divide_cols (hp : Nat.Prime p) (h5 : ¬ p ∣ 5)
    {e A B C D : ℤ} (he : e = 1 ∨ e = 5)
    (hd : A*D-B*C=p*e) (hc : 5 ∣ C) (ha : e ∣ A) (hb : e ∣ D)
    (j : Option (Fin p)) (h₁ : linked (p := p) A B j) (h₂ : linked (p := p) C D j)
    (u v : ℂ) :
    ∃ a b c d : ℤ, level e a b c d ∧
      lin A B u v = lin a b (move p j u v).1 (move p j u v).2 ∧
      lin C D u v = lin c d (move p j u v).1 (move p j u v).2 := by
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases j with
  | none =>
    obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h₁
    obtain ⟨c,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp h₂
    refine ⟨a,B,c,D, ⟨mul_left_cancel₀ pn ?_,cancel_level hp h5 (Or.inr rfl) hc,
      cancel_level hp h5 he ha,hb⟩,?_,?_⟩
    · linear_combination hd
    · simp [lin,move]; ring
    · simp [lin,move]; ring
  | some j =>
    have t₁ : (p : ℤ) ∣ B-A*j.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact sub_eq_zero.mpr h₁
    have t₂ : (p : ℤ) ∣ D-C*j.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact sub_eq_zero.mpr h₂
    obtain ⟨b,hb'⟩ := t₁
    obtain ⟨d,hd'⟩ := t₂
    have hdv : e ∣ C := by rcases he with rfl|rfl; exact one_dvd _; exact hc
    have hh : e ∣ d := cancel_level hp h5 he (by rw [← hd']; exact dvd_sub hb (dvd_mul_of_dvd_left hdv _))
    rw [sub_eq_iff_eq_add.mp hb']
    rw [sub_eq_iff_eq_add.mp hd']
    refine ⟨A,b,C,d, ⟨mul_left_cancel₀ pn ?_,hc,ha,hh⟩,?_,?_⟩
    · linear_combination hd - A * hd' + C * hb'
    · simp [lin,move]; ring
    · simp [lin,move]; ring

set_option maxHeartbeats 1000000 in
lemma factor_move (hp : Nat.Prime p) (h5 : ¬ p ∣ 5)
    {e a b c d : ℤ} (he : e = 1 ∨ e = 5) (h : level e a b c d)
    (i : Option (Fin p)) (u v : ℂ) :
    let j := shuffle (p := p) a b c d i
    let U := move p j u v
    ∃ A B C D : ℤ, level e A B C D ∧
      move p i (lin a b u v) (lin c d u v) = (lin A B U.1 U.2, lin C D U.1 U.2) := by
  obtain ⟨hdet,hc,ha,hd⟩ := h
  have hce : e ∣ c := by rcases he with rfl|rfl; exact one_dvd _; exact hc
  have hm (x y : ℤ) (j : Option (Fin p)) : linked (p := p) ((p*x : ℤ)) ((p*y : ℤ)) j := by
    cases j <;> simp [linked]
  dsimp only
  cases i with
  | none =>
    let j := shuffle (p := p) a b c d none
    have hj : linked (p := p) c d j := by
      simpa only [j, shuffle, rowX, rowY, zero_mul, one_mul, zero_add] using
        tag_linked (p := p) c d
    obtain ⟨A,B,C,D,h',hu,hv⟩ :=
      divide_cols hp h5 he (show (p*a)*d-(p*b)*c=p*e by linear_combination (p:ℤ)*hdet)
        hc (dvd_mul_of_dvd_right ha _) hd j (hm _ _ _) hj u v
    refine ⟨A,B,C,D,h',?_⟩
    rw [← hu, ← hv]
    simp [move,lin]; ring
  | some i =>
    let j := shuffle (p := p) a b c d (some i)
    have hj : linked (p := p) (↑(a + (i.val : ℤ)*c : ℤ)) (↑(b+(i.val : ℤ)*d : ℤ)) j := by
      simp only [j, shuffle, rowX, rowY, one_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      exact tag_linked _ _
    obtain ⟨A,B,C,D,h',hu,hv⟩ :=
      divide_cols hp h5 he (show (a+i.val*c)*(p*d)-(b+i.val*d)*(p*c)=p*e by
        linear_combination (p:ℤ)*hdet) (dvd_mul_of_dvd_right hc _)
        (dvd_add ha (dvd_mul_of_dvd_right hce _)) (dvd_mul_of_dvd_right hd _) j hj (hm _ _ _) u v
    refine ⟨A,B,C,D,h',?_⟩
    rw [← hu, ← hv]
    simp [lin,move]
    constructor <;> ring

end Lines

/- Homogeneous coordinates represent the point u/v. -/

set_option maxHeartbeats 1000000 in
def pos (u v : ℂ) : Prop := 0 < u.im * v.re - u.re * v.im

set_option maxHeartbeats 1000000 in
lemma pos_one (z : ℂ) : pos z 1 ↔ 0 < z.im := by simp [pos]

set_option maxHeartbeats 1000000 in
lemma pos_den {u v : ℂ} (h : pos u v) : v ≠ 0 := by
  rintro rfl
  simp [pos] at h

set_option maxHeartbeats 1000000 in
lemma pos_div {u v : ℂ} (h : pos u v) : 0 < (u/v).im := by
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.mpr (pos_den h))

set_option maxHeartbeats 1000000 in
lemma pos_lin {u v : ℂ} (h : pos u v) {a b c d : ℤ} (hd : 0 < a*d-b*c) :
    pos (lin a b u v) (lin c d u v) := by
  have h' : (0:ℝ) < a*d-b*c := by exact_mod_cast hd
  unfold pos lin
  simp only [Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re]
  unfold pos at h
  linarith only [mul_pos h' h]

set_option maxHeartbeats 1000000 in
lemma pos_move {u v : ℂ} (h : pos u v) {p : ℕ} (hp : 0 < p) (i : Option (Fin p)) :
    pos (move p i u v).1 (move p i u v).2 := by
  cases i with
  | none =>
    simpa [lin,move] using pos_lin h (a := p) (b := 0) (c := 0) (d := 1) (by simp [hp])
  | some j =>
    simpa [lin,move] using pos_lin h (a := 1) (b := j.val) (c := 0) (d := p) (by simp [hp])

set_option maxHeartbeats 1000000 in
def invariant (H : ℂ → ℂ) : Prop :=
  ∀ (e a b c d : ℤ), (e = 1 ∨ e = 5) → level e a b c d →
    ∀ z : ℂ, 0 < z.im → H (lin a b z 1 / lin c d z 1) = H z

set_option maxHeartbeats 1000000 in
lemma shift_strip {H : ℂ → ℂ} (h : invariant H) (z : ℂ) (hz : 0 < z.im) :
    ∃ w : ℂ, |w.re| ≤ 1/2 ∧ w.im = z.im ∧ H w = H z := by
  let m := ⌊z.re + 1/2⌋
  have h₁ : (m:ℝ) ≤ z.re + 1/2 := Int.floor_le _
  have h₂ : z.re + 1/2 < (m:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨z-m, ?_, by simp, ?_⟩
  · simp only [Complex.sub_re, Complex.intCast_re, abs_le]
    constructor <;> linarith
  · have hh := h 1 1 (-m) 0 1 (Or.inl rfl) (by simp [level]) z hz
    simpa [lin, sub_eq_add_neg] using hh

set_option maxHeartbeats 1000000 in
lemma height_step {H : ℂ → ℂ} (h : invariant H) (z : ℂ) (hz : 0 < z.im)
    (hl : z.im < 1/10) : ∃ w : ℂ, 11/10 * z.im ≤ w.im ∧ H w = H z := by
  obtain ⟨u,hu,he,hh⟩ := shift_strip h z hz
  rw [abs_le] at hu
  have hp : 0 < u.im := he.symm ▸ hz
  have ht : u.im < 1/10 := he.symm ▸ hl
  suffices ∃ a b c d e : ℤ, (e=1 ∨ e=5) ∧ level e a b c d ∧
      11/10 * Complex.normSq (lin c d u 1) ≤ e by
    obtain ⟨a,b,c,d,e,h₁,h₂,h₃⟩ := this
    have hpos := pos_lin ((pos_one _).mpr hp)
      (show 0 < a*d-b*c by rw [h₂.1]; omega)
    refine ⟨_,?_, (h e a b c d h₁ h₂ u hp).trans hh⟩
    rw [Complex.div_im, ← sub_div, le_div_iff₀ (Complex.normSq_pos.mpr (pos_den hpos)), ← he]
    have hed : (a:ℝ)*d-b*c = e := by exact_mod_cast h₂.1
    have aux := mul_le_mul_of_nonneg_right h₃ hp.le
    rw [← hed] at aux
    simp [lin, Complex.mul_im, Complex.mul_re] at aux ⊢
    linarith only [aux]
  have hi : u.im ^ 2 ≤ 1/100 := by nlinarith
  by_cases hx : |u.re| ≤ 2/5
  · refine ⟨0,-1,5,0,5,Or.inr rfl,by norm_num [level],?_⟩
    rw [abs_le] at hx
    simp [lin,Complex.normSq_apply]
    nlinarith
  rw [not_le, lt_abs] at hx
  rcases hx with hx|hx
  · refine ⟨2,-1,5,-2,1,Or.inl rfl,by norm_num [level],?_⟩
    simp [lin,Complex.normSq_apply]
    nlinarith
  · refine ⟨2,1,-5,-2,1,Or.inl rfl,by norm_num [level],?_⟩
    simp [lin,Complex.normSq_apply]
    nlinarith

/- Repeated height increase and translation put the point into a half-strip.
   A holomorphic invariant vanishing at the top must vanish everywhere. -/

set_option maxHeartbeats 1000000 in
lemma raise_height {H : ℂ → ℂ} (h : invariant H) (z : ℂ) (hz : 0 < z.im) :
    ∃ w : ℂ, |w.re| ≤ 1/2 ∧ 1/10 ≤ w.im ∧ H w = H z := by
  have aux (n : ℕ) : ∃ w : ℂ, (1/10 ≤ w.im ∨ (11/10)^n * z.im ≤ w.im) ∧ H w = H z := by
    induction n with
    | zero => exact ⟨z, Or.inr (by simp), rfl⟩
    | succ n ih =>
      obtain ⟨w,hw,he⟩ := ih
      by_cases hw' : 1/10 ≤ w.im
      · exact ⟨w, Or.inl hw', he⟩
      have hk := hw.resolve_left hw'
      obtain ⟨t,ht,ht'⟩ := height_step h w (lt_of_lt_of_le (by positivity) hk) (lt_of_not_ge hw')
      refine ⟨t, Or.inr (le_trans ?_ ht), ht'.trans he⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by norm_num)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/10)/z.im) (by norm_num : (1:ℝ) < 11/10)
  obtain ⟨w,hw,he⟩ := aux n
  have hw' := hw.elim id (le_trans ((div_lt_iff₀ hz).mp hn).le)
  obtain ⟨t,ht,hi,hh⟩ := shift_strip h w (by linarith)
  exact ⟨t,ht,by linarith,hh.trans he⟩

set_option maxHeartbeats 1000000 in
def upper : Set ℂ := {z | 0 < z.im}

set_option maxHeartbeats 1000000 in
lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

set_option maxHeartbeats 1000000 in
lemma upper_conn : IsPreconnected upper := by
  have hc : Convex ℝ upper := by
    intro x hx y hy a b ha hb hab
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.smul_im,smul_eq_mul]
    rcases ha.eq_or_lt with rfl|h
    · simp only [zero_add] at hab
      simpa [hab] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  exact hc.isPreconnected

set_option maxHeartbeats 1000000 in
lemma vanishing {H : ℂ → ℂ} (h : invariant H) (hd : DifferentiableOn ℂ H upper)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖H z‖ < ε)
    (z : ℂ) (hz : 0 < z.im) : H z = 0 := by
  by_contra hn
  obtain ⟨Y,hY⟩ := hl _ (norm_pos_iff.mpr hn)
  let K : Set ℂ := {w | |w.re| ≤ 1/2 ∧ 1/10 ≤ w.im ∧ w.im ≤ Y}
  have hu : K ⊆ upper := fun w hw => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) hw.2.1
  have hk : IsCompact K := by
    have hclosed : IsClosed K := (isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
    refine (isCompact_closedBall (0:ℂ) (1/2 + Y)).of_isClosed_subset hclosed ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 ?_)
    rw [abs_of_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/10) hw.2.1)]
    exact hw.2.2
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := raise_height h z hz
  have huk : u ∈ K := ⟨hu₁,hu₂,le_of_not_ge fun hm => (hY u hm).ne (congrArg norm hu₃)⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn ⟨u,huk⟩ (hd.continuousOn.norm.mono hu)
  have hmax : IsMaxOn (fun w => ‖H w‖) upper x := by
    intro w hw
    obtain ⟨t,h₁,h₂,h₃⟩ := raise_height h w hw
    change ‖H w‖ ≤ ‖H x‖
    rw [← h₃]
    rcases le_total t.im Y with ht|ht
    · exact hm (show t ∈ K from ⟨h₁,h₂,ht⟩)
    · exact (hY t ht).le.trans ((congrArg norm hu₃).symm.le.trans (hm huk))
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm upper_conn upper_open hd (hu hx) hmax
  let t : ℂ := (↑(max 1 Y) : ℂ) * Complex.I
  have ht : t.im = max 1 Y := by simp [t]
  have ht' : t ∈ upper := by
    change 0 < t.im
    rw [ht]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have eq : H t = H z := (heq ht').trans (heq (show z ∈ upper from hz)).symm
  exact (hY t (ht.symm ▸ le_max_right 1 Y)).ne (congrArg norm eq)

/- We normalize the Hecke sum as p times the usual operator so that no
   division by p occurs in its coefficients. -/

set_option maxHeartbeats 1000000 in
def avg (p : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range p, F ((z+j)/p)

set_option maxHeartbeats 1000000 in
def G (p : ℕ) (z : ℂ) : ℂ := (p:ℂ)^4 * F (p*z) + avg p z

set_option maxHeartbeats 1000000 in
def outCoeff (p n : ℕ) : ℂ :=
  ((p:ℂ)^4 * (if p ∣ n then coeffs (n/p) else 0)) + p * coeffs (p*n)

set_option maxHeartbeats 1000000 in
lemma grow_im {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) : 0 < ((p:ℂ)*z).im := by
  simpa using mul_pos (show (0:ℝ) < p by exact_mod_cast hp) hz

set_option maxHeartbeats 1000000 in
lemma frac_im {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) (j : ℕ) :
    0 < ((z+j)/p).im := by
  apply pos_div
  simpa [pos] using mul_pos hz (show (0:ℝ) < p by exact_mod_cast hp)

set_option maxHeartbeats 1000000 in
lemma sparse_sum {p : ℕ} (hp : 0 < p) {f : ℕ → ℂ} {x : ℂ}
    (h : ∀ n, ¬ p ∣ n → f n = 0) :
    HasSum (fun n => f (p*n)) x ↔ HasSum f x := by
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  change HasSum (f ∘ (fun n => p*n)) _ ↔ _
  exact hi.hasSum_iff (fun n hn => h n fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩)

set_option maxHeartbeats 1000000 in
lemma scale_series {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    series (fun n => if p ∣ n then coeffs (n/p) else 0) z (F (p*z)) := by
  unfold series
  apply (sparse_sum hp (fun n h => by simp [h])).mp
  have h := F_series (grow_im hp hz)
  unfold series at h
  simp only [q_mul, ← pow_mul] at h
  simpa only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp] using h

set_option maxHeartbeats 1000000 in
lemma q_shift (z : ℂ) (p j n : ℕ) :
    qval ((z+j)/p)^n = qval (z/p)^n * (qval (n/p : ℂ))^j := by
  unfold qval
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
lemma geom_vanish {p n : ℕ} (hp : 0 < p) (h : ¬ p ∣ n) :
    (∑ j ∈ Finset.range p, qval (n/p : ℂ)^j) = 0 := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h₁ : qval (n/p : ℂ) ^ p = 1 := by
    rw [← q_mul,mul_div_cancel₀ _ hp']
    simpa [qval] using q_int n 0
  have h₂ : qval (n/p : ℂ) ≠ 1 := by
    intro he
    rw [qval, ← Complex.exp_zero] at he
    obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    rw [zero_add,mul_comm tau] at hm
    have ht : tau ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    have hh : (n:ℂ) / p = m := mul_right_cancel₀ ht hm
    have hd : (p:ℤ) ∣ n := by
      refine ⟨m,?_⟩
      rw [div_eq_iff hp',mul_comm] at hh
      exact_mod_cast hh
    exact h (by exact_mod_cast hd)
  rw [geom_sum_eq h₂, h₁, sub_self,zero_div]

set_option maxHeartbeats 1000000 in
lemma avg_series {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    series (fun n => p * coeffs (p*n)) z (avg p z) := by
  let u (n : ℕ) := ∑ j ∈ Finset.range p, coeffs n * qval ((z+j)/p)^n
  have hu : HasSum u (avg p z) := by
    unfold u avg
    exact hasSum_sum (fun j _ => F_series (frac_im hp hz j))
  have hv (n : ℕ) (h : ¬ p ∣ n) : u n = 0 := by
    simp only [u,q_shift,← mul_assoc,← Finset.mul_sum,geom_vanish hp h,mul_zero]
  have hw (n : ℕ) : u (p*n) = p * coeffs (p*n) * qval z^n := by
    have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have aux (j : ℕ) : qval ((z+j)/p)^(p*n) = qval z^n := by
      rw [pow_mul, ← q_mul, mul_div_cancel₀ _ hp']
      simpa using congrArg (fun w => w^n) (q_int j z)
    simp [u,aux, nsmul_eq_mul,mul_assoc]
  have hw' := (sparse_sum hp hv).mpr hu
  simp_rw [hw] at hw'
  exact hw'

set_option maxHeartbeats 1000000 in
lemma G_series {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) :
    series (outCoeff p) z (G p z) := by
  have h₁ := scale_series hp hz
  have h₂ := avg_series hp hz
  unfold series at *
  simpa only [G, outCoeff, add_mul, mul_assoc] using
    (h₁.mul_left ((p:ℂ)^4)).add h₂

/- Approach infinity with no constraint on the real part. Dividing by the
   first possible q-power gives a limit equal to its coefficient. -/

set_option maxHeartbeats 1000000 in
def high : Filter ℂ := comap Complex.im atTop

set_option maxHeartbeats 1000000 in
lemma im_high : Tendsto Complex.im high atTop := tendsto_comap

instance : NeBot high := by
  have h : Tendsto (fun x : ℝ => (x:ℂ)*Complex.I) atTop high := by
    rw [high, tendsto_comap_iff]
    simp [Function.comp_def] <;> exact tendsto_id
  exact h.neBot

set_option maxHeartbeats 1000000 in
lemma high_pos : ∀ᶠ z in high, 0 < z.im := im_high.eventually (eventually_gt_atTop 0)

set_option maxHeartbeats 1000000 in
lemma q_high : Tendsto qval high (𝓝 0) := by
  have hn : -(2 * Real.pi) < 0 := neg_neg_of_pos (by positivity)
  have hx := Real.tendsto_exp_atBot.comp (im_high.const_mul_atTop_of_neg hn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx.eventually (gt_mem_nhds hε)] with z hz
  rw [dist_zero_right,q_norm]
  exact hz

set_option maxHeartbeats 1000000 in
lemma leading {a : ℕ → ℂ} {L : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.im → series a z (L z))
    (k : ℕ) (hk : ∀ i < k, a i = 0) :
    Tendsto (fun z => L z / qval z ^ k) high (𝓝 (a k)) := by
  have aux (z : ℂ) (hz : 0 < z.im) :
      HasSum (fun n : ℕ => a (n+k) * qval z ^ n) (L z / qval z ^ k) := by
    have hs := (hasSum_nat_add_iff' k).mpr (show HasSum (fun i => a i * qval z ^ i) (L z)
      from h z hz)
    rw [Finset.sum_eq_zero (fun i hi => by rw [hk i (Finset.mem_range.mp hi),zero_mul]),
      sub_zero] at hs
    simpa only [pow_add,← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (q_ne z))]
      using hs.div_const (qval z ^ k)
  have sm := (aux Complex.I (by simp)).summable.norm
  have he : Tendsto (fun z => ∑' n : ℕ, a (n+k) * qval z ^ n) high
      (𝓝 (∑' n : ℕ, a (n+k) * (0:ℂ)^n)) := by
    apply tendsto_tsum_of_dominated_convergence sm
    · intro n
      exact tendsto_const_nhds.mul (q_high.pow n)
    · filter_upwards [q_high.norm.eventually (gt_mem_nhds
        (show ‖(0:ℂ)‖ < ‖qval Complex.I‖ by simpa using norm_pos_iff.mpr (q_ne Complex.I)))] with z hz
      intro n
      simp only [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hz) _) (norm_nonneg _)
  have ee : (∑' n : ℕ, a (n+k) * (0:ℂ)^n) = a k := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow hn,mul_zero]
  rw [ee] at he
  exact he.congr' (high_pos.mono (fun z hz => (aux z hz).tsum_eq))

set_option maxHeartbeats 1000000 in
lemma coeff_unique {a b : ℕ → ℂ} {L : ℂ → ℂ}
    (ha : ∀ z : ℂ, 0 < z.im → series a z (L z))
    (hb : ∀ z : ℂ, 0 < z.im → series b z (L z)) (k : ℕ) : a k = b k := by
  have hdiff (z : ℂ) (hz : 0 < z.im) :
      series (fun i => a i - b i) z (0 : ℂ) := by
    have h₁ := ha z hz
    have h₂ := hb z hz
    unfold series at *
    simpa only [sub_self, sub_mul] using h₁.sub h₂
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h := leading (L := fun _ => 0) hdiff k (fun i hi => sub_eq_zero.mpr (ih i hi))
    simp only [zero_div] at h
    exact sub_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)

/- The exponent of the sixth root of unity for eta to the fourth power.
   The two summands encode residues modulo 2 and 3. The table verifies
   the generating transformations and the cancellation at level 5. -/

set_option maxHeartbeats 1000000 in
def charge (a b c d : ZMod 6) : ZMod 6 :=
  3 * ((1-c)*b + c*(a+d+1)) + 4*((1-c^2)*b*d + c*(a+d))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma charge_table : ∀ a b c d : ZMod 6, a*d-b*c = 1 →
    charge (-c) (-d) a b = charge a b c d + 3 ∧
    charge (a+c) (b+d) c d = charge a b c d + 1 ∧
    charge a (5*b) (5*c) d + charge a b c d = 0 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
def index6 (a b c d : ℤ) : ZMod 6 := charge a b c d

set_option maxHeartbeats 1000000 in
lemma index_S {a b c d : ℤ} (h : a*d-b*c = 1) :
    index6 (-c) (-d) a b = index6 a b c d + 3 := by
  have hc := congrArg (Int.cast : ℤ → ZMod 6) h
  push_cast at hc
  unfold index6
  push_cast
  exact (charge_table _ _ _ _ hc).1

set_option maxHeartbeats 1000000 in
lemma index_T (n a b c d : ℤ) (h : a*d-b*c = 1) :
    index6 (a+n*c) (b+n*d) c d = index6 a b c d + n := by
  have step (m : ℤ) : index6 (a+(m+1)*c) (b+(m+1)*d) c d =
      index6 (a+m*c) (b+m*d) c d + 1 := by
    have hh : (a+m*c)*d-(b+m*d)*c = 1 := by linear_combination h
    have hc := congrArg (Int.cast : ℤ → ZMod 6) hh
    rw [add_mul,one_mul,add_mul m,one_mul,← add_assoc,← add_assoc b]
    unfold index6
    push_cast at *
    exact (charge_table _ _ _ _ hc).2.1
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]; push_cast; ring
  | pred n ih =>
    have hs := step (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at hs
    push_cast at *
    exact (eq_sub_of_add_eq hs.symm).trans (by ring)

set_option maxHeartbeats 1000000 in
lemma index_pair {a b c d : ℤ} (h : a*d-b*(5*c) = 1) :
    index6 a b (5*c) d + index6 a (5*b) c d = 0 := by
  have hc := congrArg (Int.cast : ℤ → ZMod 6) h
  push_cast at hc
  have hh := (charge_table _ _ _ _ hc).2.2
  rw [← mul_assoc, show (5:ZMod 6)*5 = 1 by decide, one_mul] at hh
  rw [add_comm]
  unfold index6
  push_cast
  exact hh

/- Realize the exponent as a complex phase. -/

set_option maxHeartbeats 1000000 in
def phase (x : ZMod 6) : ℂ := Complex.exp ((x.val:ℂ) * tau / 6)

set_option maxHeartbeats 1000000 in
lemma phase_cast (n : ℤ) : phase n = Complex.exp ((n:ℂ)*tau / 6) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  have h : (6:ℤ) ∣ (((n:ZMod 6).val : ℤ) - n) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  have hh : (((n:ZMod 6).val : ℂ) - n) = 6*k := by exact_mod_cast hk
  unfold tau
  linear_combination (2 * (Real.pi:ℂ) * Complex.I / 6) * hh

set_option maxHeartbeats 1000000 in
lemma phase_add (x y : ZMod 6) : phase (x+y) = phase x * phase y := by
  obtain ⟨m,rfl⟩ : ∃ n : ℤ, (n:ZMod 6) = x := ⟨x.val, by simp⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, (n:ZMod 6) = y := ⟨y.val, by simp⟩
  rw [← Int.cast_add, phase_cast, phase_cast, phase_cast, ← Complex.exp_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1000000 in
lemma phase_ne (x : ZMod 6) : phase x ≠ 0 := Complex.exp_ne_zero _

set_option maxHeartbeats 1000000 in
lemma phase_zero : phase 0 = 1 := by simpa using phase_cast 0

set_option maxHeartbeats 1000000 in
lemma phase_three : phase 3 = -1 := by
  have h := phase_cast 3
  norm_num at h
  rw [h, show 3 * tau / 6 = Real.pi * Complex.I by unfold tau; ring,
    Complex.exp_pi_mul_I]

/- Match the Euler product with Mathlib's Dedekind eta function. -/

set_option maxHeartbeats 1000000 in
lemma eta_repr (z : ℂ) :
    ModularForm.eta z = Complex.exp (tau*z/24) * euler (qval z) := by
  simp only [ModularForm.eta, ModularForm.eta_q_eq_pow,Function.Periodic.qParam,
    tau, qval,euler,Complex.ofReal_ofNat]

set_option maxHeartbeats 1000000 in
lemma F_eta (z : ℂ) : F z = ModularForm.eta z ^ 4 * ModularForm.eta (5*z)^4 := by
  rw [F,eta_repr,eta_repr,show qval (5*z) = qval z ^ 5 by simpa using q_mul 5 z,
    mul_pow,mul_pow,mul_mul_mul_comm,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  unfold qval
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1000000 in
lemma eta_shift (z : ℂ) (n : ℤ) :
    ModularForm.eta (z+n)^4 = phase n * ModularForm.eta z^4 := by
  rw [eta_repr, eta_repr, q_int,phase_cast,mul_pow,mul_pow,← mul_assoc,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1000000 in
lemma eta_swap {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1/z)^4 = -z^2 * ModularForm.eta z^4 := by
  have h : ModularForm.eta (-1/z) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) :=
    ModularForm.eta_comp_eq_csqrt_I_inv (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  have hr (x : ℂ) : Complex.sqrt x ^ 2 = x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Complex.sqrt,Complex.cpow_def_of_ne_zero hx,sq,← Complex.exp_add]
    rw [show Complex.log x * 2⁻¹ + Complex.log x * 2⁻¹ = Complex.log x by ring,
      Complex.exp_log hx]
  have hr' (x : ℂ) : Complex.sqrt x ^ 4 = x ^ 2 := by
    rw [show 4 = (2:ℕ)*2 by decide,pow_mul,hr]
  rw [h,mul_pow,mul_pow,inv_pow,hr',hr',Complex.I_sq]
  simp

set_option maxHeartbeats 1000000 in
lemma F_ne {z : ℂ} (hz : 0 < z.im) : F z ≠ 0 := by
  have h5 : 0 < (5*z).im := by simpa using grow_im (p := 5) (by decide) hz
  rw [F_eta]
  exact mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hz))
    (pow_ne_zero _ (ModularForm.eta_ne_zero h5))

set_option maxHeartbeats 1000000 in
lemma F_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ F z := by
  have h5 : 0 < (5*z).im := by simpa using grow_im (p := 5) (by decide) hz
  have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have h₂ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h5
  rw [show F = fun w => ModularForm.eta w ^ 4 * ModularForm.eta (5*w)^4 from funext F_eta]
  exact (h₁.pow 4).mul ((h₂.comp z (by fun_prop :
    DifferentiableAt ℂ (fun w : ℂ => 5*w) z)).pow 4)

/- Eta to the fourth power in homogeneous coordinates. Euclidean division
   reduces the lower-left entry of a determinant-one matrix. -/

set_option maxHeartbeats 1000000 in
def E (u v : ℂ) : ℂ := ModularForm.eta (u/v)^4 / v^2

set_option maxHeartbeats 1000000 in
lemma E_neg (u v : ℂ) : E (-u) (-v) = E u v := by simp [E]

set_option maxHeartbeats 1000000 in
lemma E_shift (u v : ℂ) (hv : v ≠ 0) (n : ℤ) :
    E (u+n*v) v = phase n * E u v := by
  unfold E
  rw [add_div,mul_div_cancel_right₀ _ hv,eta_shift, mul_div_assoc]

set_option maxHeartbeats 1000000 in
lemma E_swap {u v : ℂ} (h : pos u v) : E (-v) u = phase 3 * E u v := by
  have hv := pos_den h
  have hu : u ≠ 0 := by rintro rfl; simp [pos] at h
  unfold E
  rw [phase_three,show -v/u = -1 / (u/v) by field_simp, eta_swap (pos_div h)]
  field_simp

set_option maxHeartbeats 1000000 in
lemma E_matrix (a b c d : ℤ) (hd : a*d-b*c = 1) (u v : ℂ) (h : pos u v) :
    E (lin a b u v) (lin c d u v) = phase (index6 a b c d) * E u v := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with ha|ha
    · subst a
      have : d = 1 := by simpa using hd
      subst d
      have ht := index_T b 1 0 0 1 (by decide)
      simp only [mul_zero,add_zero,mul_one,zero_add,show index6 1 0 0 1 = 0 by decide] at ht
      simpa [lin,ht] using E_shift u v (pos_den h) b
    · subst a
      have : d = -1 := by linarith
      subst d
      have ht := index_T (-b) (-1) 0 0 (-1) (by decide)
      simp only [mul_zero,add_zero,mul_neg_one,neg_neg,zero_add,
        show index6 (-1) 0 0 (-1) = 0 by decide] at ht
      rw [ht,show lin (-1) b u v = -(u+↑(-b)*v) by simp [lin]; ring,
        show lin 0 (-1) u v = -v by simp [lin],E_neg,E_shift _ _ (pos_den h)]
  let k := -(a/c)
  have hl : (a+k*c).natAbs < c.natAbs := by
    have hk : a+k*c = a%c := by
      dsimp [k]
      linarith only [Int.emod_add_mul_ediv a c]
    rw [hk]
    have ht := Int.emod_nonneg a hc
    have hh := Int.emod_lt a hc
    omega
  have hd' : (a+k*c)*d-(b+k*d)*c = 1 := by linear_combination hd
  have hm := E_matrix (-c) (-d) (a+k*c) (b+k*d) (by linear_combination hd') u v h
  have he := pos_lin h (show 0 < (a+k*c)*d-(b+k*d)*c by omega)
  rw [show lin (-c) (-d) u v = - lin c d u v by simp [lin]; ring, E_swap he,
    index_S hd',index_T _ _ _ _ _ hd,phase_add,phase_add,
    show lin (a+k*c) (b+k*d) u v = lin a b u v + (k:ℂ)*lin c d u v by
      simp [lin]; ring,
    E_shift _ _ (pos_den (pos_lin h (show 0 < a*d-b*c by omega)))] at hm
  apply mul_left_cancel₀ (phase_ne 3)
  apply mul_left_cancel₀ (phase_ne k)
  linear_combination hm
termination_by c.natAbs
decreasing_by exact hl

/- The two phases cancel. The Hecke sum inherits the same transformation
   law from the permutation of lines, so the quotient is invariant. -/

set_option maxHeartbeats 1000000 in
def K (u v : ℂ) : ℂ := E u v * E (5*u) v

set_option maxHeartbeats 1000000 in
lemma K_apply (u v : ℂ) : K u v = F (u/v) / v^4 := by
  unfold K E
  rw [F_eta, mul_div_assoc]
  ring

set_option maxHeartbeats 1000000 in
lemma K_SL {a b c d : ℤ} (h : level 1 a b c d) {u v : ℂ} (hp : pos u v) :
    K (lin a b u v) (lin c d u v) = K u v := by
  obtain ⟨hd,⟨c,rfl⟩,_⟩ := h
  have hd' : a*d-(5*b)*c = 1 := by linear_combination hd
  have hp' : pos (5*u) v := by
    simpa [lin] using pos_lin hp (show (0:ℤ)<5*1-0*0 by decide)
  have he := E_matrix a (5*b) c d hd' (5*u) v hp'
  rw [show lin a (5*b) (5*u) v = 5*lin a b u v by simp [lin]; ring,
    show lin c d (5*u) v = lin (5*c) d u v by simp [lin]; ring] at he
  unfold K
  rw [E_matrix a b (5*c) d hd u v hp, he, mul_mul_mul_comm, ← phase_add,
    index_pair hd,phase_zero,one_mul]

set_option maxHeartbeats 1000000 in
lemma K_W {u v : ℂ} (hp : pos u v) : K (-v) (5*u) = K u v / 5^2 := by
  have hp' : pos (5*u) v := by
    simpa [lin] using pos_lin hp (show (0:ℤ)<5*1-0*0 by decide)
  have he : E (5*(-v)) (5*u) = E (-v) u / 5^2 := by
    unfold E
    rw [mul_div_mul_left _ _ (by norm_num : (5:ℂ) ≠ 0),mul_pow]
    ring
  unfold K
  rw [E_swap hp',he,E_swap hp,phase_three]
  ring

set_option maxHeartbeats 1000000 in
lemma K_level {e a b c d : ℤ} (he : e=1 ∨ e=5) (h : level e a b c d)
    {u v : ℂ} (hp : pos u v) :
    K (lin a b u v) (lin c d u v) = K u v / (e:ℂ)^2 := by
  rcases he with rfl|rfl
  · simpa using K_SL h hp
  obtain ⟨hd,⟨c,rfl⟩,ha,⟨d,rfl⟩⟩ := h
  have hg : level 1 c d (-a) (-b) := by
    refine ⟨?_,dvd_neg.mpr ha,one_dvd _,one_dvd _⟩
    nlinarith only [hd]
  have hv := pos_lin hp (show 0 < c*(-b)-d*(-a) by rw [hg.1]; decide)
  simp only [show lin a b u v = -lin (-a) (-b) u v by simp [lin]; ring,
      show lin (5*c) (5*d) u v = 5*lin c d u v by simp [lin]; ring,
      K_W hv, K_SL hg hp,Int.cast_ofNat]

set_option maxHeartbeats 1000000 in
def KG (p : ℕ) (u v : ℂ) : ℂ :=
  (p:ℂ)^4 * ∑ i : Option (Fin p), K (move p i u v).1 (move p i u v).2

set_option maxHeartbeats 1000000 in
lemma KG_level {p : ℕ} (hp : Nat.Prime p) (h5 : ¬ p ∣ 5)
    {e a b c d : ℤ} (he : e=1 ∨ e=5) (h : level e a b c d)
    {u v : ℂ} (hz : pos u v) :
    KG p (lin a b u v) (lin c d u v) = KG p u v / (e:ℂ)^2 := by
  let inst : Fact (Nat.Prime p) := ⟨hp⟩
  have hh : (a:ZMod p)*d-b*c ≠ 0 := by
    have ht := congrArg (Int.cast : ℤ → ZMod p) h.1
    push_cast at ht
    rw [ht]
    rcases he with rfl|rfl
    · simp
    · simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp h5
  let π := Equiv.ofBijective (shuffle (p := p) a b c d)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨shuffle_injective hh,rfl⟩)
  let V (i : Option (Fin p)) := K (move p i u v).1 (move p i u v).2
  unfold KG
  rw [mul_div_assoc,Finset.sum_div]
  rw [← π.sum_comp (fun i => V i / (e:ℂ)^2)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨A,B,C,D,h',heq⟩ := factor_move hp h5 he h i u v
  rw [heq]
  exact K_level he h' (pos_move hz hp.pos (π i))

set_option maxHeartbeats 1000000 in
lemma KG_apply {p : ℕ} (hp : Nat.Prime p) {u v : ℂ} (h : pos u v) :
    KG p u v = G p (u/v) / v^4 := by
  have hv := pos_den h
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold KG G avg
  rw [Fintype.sum_option, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
  simp only [move]
  rw [Fin.sum_univ_eq_sum_range (fun j => (p:ℂ)^4 * K (u + j*v) (p*v))]
  congr 1
  · simp only [K_apply,mul_div_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K_apply]
    rw [show (u + i*v) / ((p:ℂ)*v) = (u/v + i) / p by field_simp]
    field_simp

set_option maxHeartbeats 1000000 in
def quotient (p : ℕ) (z : ℂ) := G p z / F z - (p : ℂ) * coeffs p

set_option maxHeartbeats 1000000 in
lemma inv_quotient {p : ℕ} (hp : Nat.Prime p) (h5 : ¬ p ∣ 5) :
    invariant (quotient p) := by
  intro e a b c d he h z hz
  have hh : pos z 1 := (pos_one z).mpr hz
  have hh' := pos_lin hh (show 0 < a*d-b*c by rw [h.1]; omega)
  have hn : (e:ℂ) ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have aux (u v : ℂ) (hh : pos u v) :
      G p (u/v) / F (u/v) = KG p u v / K u v := by
    rw [KG_apply hp hh,K_apply,div_div_div_cancel_right₀ (pow_ne_zero 4 (pos_den hh))]
  unfold quotient
  rw [aux _ _ hh', KG_level hp h5 he h hh, K_level he h hh,
    div_div_div_cancel_right₀ (pow_ne_zero _ hn),← aux z 1 hh,div_one]

/- Subtract the limiting value of the quotient and apply the maximum
   principle. Read off the resulting identity coefficient by coefficient. -/

set_option maxHeartbeats 1000000 in
lemma G_diff {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (G p) z := by
  unfold G avg
  have hv : DifferentiableAt ℂ (fun x : ℂ => F (p*x)) z :=
    (F_diff (grow_im hp hz)).comp z (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => p*x) z)
  refine (hv.const_mul _).add (DifferentiableAt.fun_sum (fun i _ => ?_))
  exact (F_diff (frac_im hp hz i)).comp z
    (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => (x+i)/p) z)

set_option maxHeartbeats 1000000 in
lemma diff_quotient {p : ℕ} (hp : Nat.Prime p) : DifferentiableOn ℂ (quotient p) upper := by
  intro z hz
  exact (((G_diff hp.pos hz).div (F_diff hz) (F_ne hz)).sub_const _).differentiableWithinAt

set_option maxHeartbeats 1000000 in
lemma out_one {p : ℕ} (hp : Nat.Prime p) : outCoeff p 1 = p * coeffs p := by
  have hn : ¬ p ∣ 1 := by simpa using hp.ne_one
  simp [outCoeff,hn]

set_option maxHeartbeats 1000000 in
lemma high_quotient {p : ℕ} (hp : Nat.Prime p) :
    Tendsto (quotient p) high (𝓝 0) := by
  have h₁ := leading (L := F) (fun _ hz => F_series hz) 1
    (by intro i hi; rw [show i = 0 by omega]; simp [coeffs,eta_zero])
  have h₂ := leading (L := G p) (fun _ hz => G_series hp.pos hz) 1
    (by intro i hi; rw [show i = 0 by omega]; simp [outCoeff,coeffs,eta_zero])
  rw [show coeffs 1 = 1 by simp [coeffs,eta_one]] at h₁
  rw [out_one hp] at h₂
  have ht := (h₂.div h₁ one_ne_zero).sub (tendsto_const_nhds (x := (p:ℂ)*coeffs p))
  simp only [div_one,sub_self,pow_one] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  simp [quotient,div_div_div_cancel_right₀ (q_ne z)]

set_option maxHeartbeats 1000000 in
lemma G_eigen {p : ℕ} (hp : Nat.Prime p) (h5 : ¬ p ∣ 5) (z : ℂ) (hz : 0 < z.im) :
    G p z = (p*coeffs p) * F z := by
  have hl (ε : ℝ) (hε : 0 < ε) : ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖quotient p z‖ < ε := by
    have ev : ∀ᶠ z in high, ‖quotient p z‖ < ε :=
      (high_quotient hp).norm.eventually (gt_mem_nhds (by simpa))
    obtain ⟨s,hs,hsub⟩ := ev
    obtain ⟨Y,hY⟩ := mem_atTop_sets.mp hs
    exact ⟨Y,fun z hz => hsub (hY _ hz)⟩
  have hh := vanishing (inv_quotient hp h5) (diff_quotient hp) hl z hz
  exact (div_eq_iff (F_ne hz)).mp (sub_eq_zero.mp hh)

set_option maxHeartbeats 1000000 in
lemma eigen_coeff {p : ℕ} (hp : Nat.Prime p) (h5 : ¬ p ∣ 5) (n : ℕ) :
    outCoeff p n = p*coeffs p * coeffs n := by
  apply coeff_unique (L := G p) (b := fun i => p * coeffs p * coeffs i)
    (fun _ hz => G_series hp.pos hz)
  intro z hz
  rw [G_eigen hp h5 z hz]
  have h := F_series hz
  unfold series at *
  simpa only [mul_assoc] using h.mul_left (p * coeffs p)

set_option maxHeartbeats 1000000 in
theorem H1_holds : H1 := by
  intro p hp h5
  refine ⟨etaCoeff p, fun n _ => ?_⟩
  have h := eigen_coeff hp h5 n
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold outCoeff coeffs at h
  apply Complex.ofReal_injective
  split_ifs at h ⊢ <;> push_cast <;> apply mul_left_cancel₀ hn <;> linear_combination h

end

end OMA.R_oeis_a030210_R1

theorem OMA.solution : OMA.R_oeis_a030210_R1.H1 := OMA.R_oeis_a030210_R1.H1_holds
