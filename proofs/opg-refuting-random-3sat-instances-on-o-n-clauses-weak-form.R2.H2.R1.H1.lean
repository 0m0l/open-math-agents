import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

-- Step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H1: hypothesis H1 of reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1
-- Credit: @MK-Henry
-- Method: majority vote per variable (ties to false). For a fixed variable skeleton the sign
-- function splits along the fibres of the variables, so the losses of the three literals of a
-- clause with three distinct variables are independent; a literal whose variable has k further
-- occurrences loses with probability (2^k - C(k, floor(k/2)))/2^(k+1). AM-GM and the linear bound
-- loss^3 <= 3(k+20)/1600 (checked for k < 47, trivial above) reduce everything to the mean fibre
-- size, so the majority assignment leaves on average at most 3d + n*3d(20+3d)/1600 clauses
-- unsatisfied, which is below n/d for d = 3, 4. A variance bound for functions with bounded
-- differences (induction over the clauses), applied to the optimum, turns this into a counting
-- form of Chebyshev: for n >= 100000 more than half of all instances are within budget.

open Finset

namespace FeigeH1

/-! ## A. Variance bound for functions with bounded differences -/

lemma sum_sq_spread {ι : Type*} (s : Finset ι) (a : ι → ℚ) (B : ℚ)
    (hB : ∀ i ∈ s, ∀ j ∈ s, |a i - a j| ≤ B) :
    2 * ((s.card:ℚ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) ≤ (s.card:ℚ) ^ 2 * B ^ 2 := by
  have hrow : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      (s.card:ℚ) * a i ^ 2 + ∑ j ∈ s, a j ^ 2 - 2 * a i * ∑ j ∈ s, a j := by
    intro i _
    have e : ∀ j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * a i * a j := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
  have hid : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * ((s.card:ℚ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    rw [Finset.sum_congr rfl hrow]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [← hid]
  have hle : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 ≤ (s.card:ℚ) * B ^ 2 := by
    intro i hi
    calc ∑ j ∈ s, (a i - a j) ^ 2 ≤ ∑ _j ∈ s, B ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have h := hB i hi j hj
          have h' := abs_le.mp h
          nlinarith [h'.1, h'.2]
      _ = (s.card:ℚ) * B ^ 2 := by simp
  calc ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 ≤ ∑ _i ∈ s, (s.card:ℚ) * B ^ 2 :=
        Finset.sum_le_sum hle
    _ = (s.card:ℚ) ^ 2 * B ^ 2 := by simp; ring

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem var_bound : ∀ (m : ℕ) (f : (Fin m → C) → ℚ),
    (∀ x i c, |f (Function.update x i c) - f x| ≤ 1) →
    (Fintype.card C:ℚ) ^ m * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2 ≤
      m * (Fintype.card C:ℚ) ^ (2 * m)
  | 0, f, _ => by
    have hu : ∀ F : (Fin 0 → C) → ℚ, ∑ x, F x = F Fin.elim0 := by
      intro F
      rw [Fintype.sum_eq_single Fin.elim0]
      intro x hx
      exact absurd (funext (fun i => Fin.elim0 i)) hx
    rw [hu, hu]
    simp
  | m + 1, f, hf => by
    set N : ℚ := (Fintype.card C:ℚ) with hN
    have hsum : ∀ F : (Fin (m+1) → C) → ℚ, ∑ x, F x = ∑ c : C, ∑ y : Fin m → C, F (Fin.cons c y) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => C)).sum_comp, Fintype.sum_prod_type]
      rfl
    let g : C → (Fin m → C) → ℚ := fun c y => f (Fin.cons c y)
    have hg : ∀ c, ∀ y i c', |g c (Function.update y i c') - g c y| ≤ 1 := by
      intro c y i c'
      simp only [g, Fin.cons_update]
      exact hf _ _ _
    have IH : ∀ c, N ^ m * ∑ y, g c y ^ 2 - (∑ y, g c y) ^ 2 ≤ m * N ^ (2 * m) :=
      fun c => var_bound m (g c) (hg c)
    let A : C → ℚ := fun c => ∑ y, g c y
    have hA : ∀ c ∈ (univ : Finset C), ∀ c' ∈ (univ : Finset C), |A c - A c'| ≤ N ^ m := by
      intro c _ c' _
      have : A c - A c' = ∑ y, (g c y - g c' y) := by
        simp only [A, Finset.sum_sub_distrib]
      rw [this]
      calc |∑ y, (g c y - g c' y)| ≤ ∑ y, |g c y - g c' y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin m → C, (1:ℚ) := by
          apply Finset.sum_le_sum
          intro y _
          have h := hf (Fin.cons c y) 0 c'
          rw [Fin.update_cons_zero] at h
          rw [abs_sub_comm]
          exact h
        _ = N ^ m := by simp [hN, Fintype.card_fun]
    have hspread := sum_sq_spread (univ : Finset C) A (N ^ m) hA
    rw [Finset.card_univ, ← hN] at hspread
    rw [hsum, hsum]
    change N ^ (m+1) * ∑ c, ∑ y, g c y ^ 2 - (∑ c, A c) ^ 2 ≤ ((m+1:ℕ):ℚ) * N ^ (2 * (m+1))
    have hQ : N ^ (m+1) * ∑ c, ∑ y, g c y ^ 2 ≤ N * ∑ c, A c ^ 2 + N * N * (m * N ^ (2*m)) := by
      have : N ^ (m+1) * ∑ c, ∑ y, g c y ^ 2 = N * ∑ c, N ^ m * ∑ y, g c y ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, pow_succ]
        apply Finset.sum_congr rfl; intro c _; ring
      rw [this]
      have hN0 : 0 ≤ N := by positivity
      have : ∑ c, N ^ m * ∑ y, g c y ^ 2 ≤ ∑ c, (A c ^ 2 + m * N ^ (2*m)) := by
        apply Finset.sum_le_sum; intro c _; have := IH c; simp only [A]; linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at this
      nlinarith
    have hpow : N ^ (2 * (m+1)) = N ^ 2 * (N ^ m) ^ 2 := by ring
    rw [hpow]
    have hpow2 : N * N * (m * N ^ (2*m)) = m * (N ^ 2 * (N ^ m) ^ 2) := by ring
    have hnn : 0 ≤ N ^ 2 * (N ^ m) ^ 2 := by positivity
    push_cast
    nlinarith

/-- Chebyshev as a counting statement. `L` is any lower bound for the mean of `f`. -/
theorem cheb (m : ℕ) (f : (Fin m → C) → ℚ)
    (hf : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1)
    (L t : ℚ) (ht : 0 < t)
    (hL : L * (Fintype.card C:ℚ) ^ m ≤ ∑ x, f x) [Nonempty C] :
    (#(univ.filter (fun x => f x ≤ L - t)):ℚ) * t ^ 2 ≤ m * (Fintype.card C:ℚ) ^ m := by
  set N : ℚ := (Fintype.card C:ℚ) ^ m with hN
  have hNpos : 0 < N := by positivity
  have hcard : (Fintype.card (Fin m → C):ℚ) = N := by simp [hN, Fintype.card_fun]
  set μ : ℚ := (∑ x, f x) / N with hμ
  have hLμ : L ≤ μ := by rw [hμ, le_div_iff₀ hNpos]; exact hL
  have hvar := var_bound m f hf
  rw [← hN, show (Fintype.card C:ℚ) ^ (2*m) = N ^ 2 by rw [hN]; ring] at hvar
  -- sum of squared deviations
  have hdev : ∑ x, (f x - μ) ^ 2 = (N * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2) / N := by
    have e : ∀ x, (f x - μ) ^ 2 = f x ^ 2 - 2 * μ * f x + μ ^ 2 := fun x => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcard]
    rw [hμ]; field_simp; ring
  have hdevle : ∑ x, (f x - μ) ^ 2 ≤ m * N := by
    rw [hdev, div_le_iff₀ hNpos]; nlinarith
  have hbad : (#(univ.filter (fun x => f x ≤ L - t)):ℚ) * t ^ 2 ≤ ∑ x, (f x - μ) ^ 2 := by
    calc (#(univ.filter (fun x => f x ≤ L - t)):ℚ) * t ^ 2
        = ∑ x ∈ univ.filter (fun x => f x ≤ L - t), t ^ 2 := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x => f x ≤ L - t), (f x - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have h1 : t ≤ μ - f x := by linarith
          nlinarith
      _ ≤ ∑ x, (f x - μ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro x _ _; positivity
  linarith

/-! ## B1. Counting Boolean functions with a given number of `true` values -/

theorem card_bool_fun_eq_choose {Q : Type*} [Fintype Q] [DecidableEq Q] (r : ℕ) :
    #(univ.filter (fun y : Q → Bool => #(univ.filter (fun q => y q = true)) = r)) =
      (Fintype.card Q).choose r := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun y _ => univ.filter (fun q => y q = true))
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp [Finset.mem_powersetCard, hy]
  · intro y1 _ y2 _ h
    funext q
    have := congrArg (fun s => q ∈ s) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases h1 : y1 q <;> cases h2 : y2 q <;> simp_all
  · intro s hs
    refine ⟨fun q => decide (q ∈ s), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact (Finset.mem_powersetCard.mp hs).2
    · ext q; simp

/-! ## B2. The loss count of the majority rule -/

def maj {P : Type*} [Fintype P] (x : P → Bool) : Bool :=
  decide (#(univ.filter (fun p => x p = false)) < #(univ.filter (fun p => x p = true)))

lemma sum_split {P : Type*} [Fintype P] [DecidableEq P] (p0 : P) (F : P → ℕ) :
    ∑ p, F p = F p0 + ∑ q : {p // p ≠ p0}, F q := by
  rw [← (Equiv.optionSubtypeNe p0).sum_comp, Fintype.sum_option]
  simp

lemma card_split {P : Type*} [Fintype P] [DecidableEq P] (p0 : P) (x : P → Bool) (b : Bool) :
    #(univ.filter (fun p => x p = b)) =
      (if x p0 = b then 1 else 0) + #(univ.filter (fun q : {p // p ≠ p0} => x q = b)) := by
  rw [Finset.card_filter, Finset.card_filter, sum_split p0]

theorem loss_count {P : Type*} [Fintype P] [DecidableEq P] (p0 : P) :
    #(univ.filter (fun x : P → Bool => maj x ≠ x p0)) +
        (Fintype.card P - 1).choose (Fintype.card P / 2) = 2 ^ (Fintype.card P - 1) := by
  set Q := {p // p ≠ p0}
  have hk : Fintype.card Q = Fintype.card P - 1 := by
    simp [Q, Fintype.card_subtype_compl]
  set k := Fintype.card P - 1 with hkdef
  have hP : Fintype.card P = k + 1 := by
    have : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p0⟩
    omega
  rw [hP, show (k + 1) / 2 = (k + 1) / 2 from rfl]
  let e := Equiv.funSplitAt p0 Bool
  have he : ∀ s (y : Q → Bool), e.symm (s, y) p0 = s := by
    intro s y; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have he' : ∀ s (y : Q → Bool) (q : Q), e.symm (s, y) q = y q := by
    intro s y q; simp [e, Equiv.funSplitAt, Equiv.piSplitAt, q.2]
  have hcnt : ∀ s (y : Q → Bool) b, #(univ.filter (fun p => e.symm (s, y) p = b)) =
      (if s = b then 1 else 0) + #(univ.filter (fun q : Q => y q = b)) := by
    intro s y b
    rw [card_split p0, he]
    congr 1
    congr 1
    ext q; simp [he']
  -- rewrite the loser count as a sum over the split
  have h1 : #(univ.filter (fun x : P → Bool => maj x ≠ x p0)) =
      ∑ y : Q → Bool, ((if maj (e.symm (true, y)) ≠ true then 1 else 0) +
        (if maj (e.symm (false, y)) ≠ false then 1 else 0)) := by
    rw [Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [he, he]
  have h2 : #(univ.filter (fun y : Q → Bool => #(univ.filter (fun q => y q = true)) = (k+1)/2)) =
      ∑ y : Q → Bool, (if #(univ.filter (fun q => y q = true)) = (k+1)/2 then 1 else 0) := by
    rw [Finset.card_filter]
  have h3 := card_bool_fun_eq_choose (Q := Q) ((k+1)/2)
  rw [hk] at h3
  rw [h1, ← h3, h2, ← Finset.sum_add_distrib]
  have hone : ∀ y : Q → Bool, ((if maj (e.symm (true, y)) ≠ true then 1 else 0) +
        (if maj (e.symm (false, y)) ≠ false then 1 else 0)) +
        (if #(univ.filter (fun q => y q = true)) = (k+1)/2 then 1 else 0) = 1 := by
    intro y
    have htf := @Finset.card_filter_add_card_filter_not _ (univ : Finset Q) (fun q => y q = true) _ _
    have hneg : (univ.filter (fun q : Q => ¬ y q = true)) = univ.filter (fun q => y q = false) := by
      ext q; simp
    rw [hneg, Finset.card_univ, hk] at htf
    simp only [maj, hcnt]
    set t := #(univ.filter (fun q : Q => y q = true))
    set f := #(univ.filter (fun q : Q => y q = false))
    simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, decide_eq_true_eq,
      ne_eq, decide_eq_false_iff_not, Bool.not_eq_true]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun y _ => hone y)]
  simp [Fintype.card_fun, hk]

/-! ## B3. The line bound for the cube of the loss fraction -/

theorem line_small : ∀ K : Fin 48,
    1600 * (2 ^ (K.val - 1) - (K.val - 1).choose (K.val / 2)) ^ 3 ≤ 3 * (K.val + 19) * 2 ^ (3 * K.val) := by
  decide

theorem line_nat (K : ℕ) (hK : 1 ≤ K) :
    1600 * (2 ^ (K - 1) - (K - 1).choose (K / 2)) ^ 3 ≤ 3 * (K + 19) * 2 ^ (3 * K) := by
  by_cases h : K < 48
  · exact line_small ⟨K, h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : (2 ^ j - j.choose ((j+1) / 2)) ^ 3 ≤ (2 ^ j) ^ 3 :=
      Nat.pow_le_pow_left (Nat.sub_le _ _) 3
    have h2 : (2 ^ j) ^ 3 * 8 = 2 ^ (3 * (j + 1)) := by
      rw [← pow_mul, show 3 * (j+1) = j * 3 + 3 by ring, pow_add]; norm_num
    calc 1600 * (2 ^ j - j.choose ((j+1) / 2)) ^ 3 ≤ 1600 * (2 ^ j) ^ 3 := Nat.mul_le_mul_left _ h1
      _ = 200 * 2 ^ (3 * (j + 1)) := by rw [← h2]; ring
      _ ≤ 3 * (j + 1 + 19) * 2 ^ (3 * (j + 1)) := Nat.mul_le_mul_right _ (by omega)


/-! ## B4. Independence of the three literal losses for a fixed skeleton -/

section Skeleton

variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ}

/-- Majority value of variable `v` under skeleton `V` and signs `S`. -/
def majv (V : T → Fin n) (S : T → Bool) (v : Fin n) : Bool :=
  maj (fun u : {t // V t = v} => S u.1)

/-- Size of the fibre of `v`. -/
def fib (V : T → Fin n) (v : Fin n) : ℕ := Fintype.card {t // V t = v}

/-- Loss count for a fibre of size `K`. -/
def lossN (K : ℕ) : ℕ := 2 ^ (K - 1) - (K - 1).choose (K / 2)

/-- The event that all three literals of a clause lose. -/
def Ev (σ : Fin 3 → T) (V : T → Fin n) (S : T → Bool) : Prop :=
  ∀ i : Fin 3, majv V S (V (σ i)) ≠ S (σ i)

instance (σ : Fin 3 → T) (V : T → Fin n) : DecidablePred (Ev σ V) :=
  fun S => inferInstanceAs (Decidable (∀ i : Fin 3, majv V S (V (σ i)) ≠ S (σ i)))

/-- Splitting a sign function along the fibres of the skeleton. -/
def fibEquiv (V : T → Fin n) : (T → Bool) ≃ (∀ v : Fin n, {t // V t = v} → Bool) where
  toFun S v u := S u.1
  invFun x t := x (V t) ⟨t, rfl⟩
  left_inv S := rfl
  right_inv x := by
    funext v u
    obtain ⟨t, rfl⟩ := u
    rfl

/-- The fibre-wise condition. -/
def Rset (σ : Fin 3 → T) (V : T → Fin n) (v : Fin n) : Finset ({t // V t = v} → Bool) :=
  univ.filter (fun x => ∀ i : Fin 3, ∀ h : V (σ i) = v, maj x ≠ x ⟨σ i, h⟩)

theorem card_Ev_eq_prod (σ : Fin 3 → T) (V : T → Fin n) :
    #(univ.filter (Ev σ V)) = ∏ v, #(Rset σ V v) := by
  rw [← Fintype.card_piFinset]
  apply Finset.card_equiv (fibEquiv V)
  intro S
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Rset]
  constructor
  · intro hE v i h
    subst h
    exact hE i
  · intro hx i
    exact hx (V (σ i)) i rfl

theorem card_Rset_hit (σ : Fin 3 → T) (V : T → Fin n)
    (hinj : Function.Injective (fun i => V (σ i))) (i0 : Fin 3) :
    #(Rset σ V (V (σ i0))) = lossN (fib V (V (σ i0))) := by
  have hR : Rset σ V (V (σ i0)) = univ.filter (fun x => maj x ≠ x ⟨σ i0, rfl⟩) := by
    ext x
    simp only [Rset, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact h i0 rfl
    · intro h i hi
      have : i = i0 := hinj hi
      subst this
      exact h
  rw [hR]
  have := loss_count (P := {t // V t = V (σ i0)}) ⟨σ i0, rfl⟩
  unfold lossN fib
  omega

theorem card_Rset_miss (σ : Fin 3 → T) (V : T → Fin n) (v : Fin n)
    (hv : ∀ i, V (σ i) ≠ v) : #(Rset σ V v) = 2 ^ fib V v := by
  have hR : Rset σ V v = univ := by
    ext x
    simp only [Rset, mem_filter, mem_univ, true_and, iff_true]
    intro i h
    exact absurd h (hv i)
  rw [hR, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  rfl

theorem sum_fib (V : T → Fin n) : ∑ v, fib V v = Fintype.card T := by
  unfold fib
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv V)

/-- Loss fraction of a fibre of size `K`. -/
def ell (K : ℕ) : ℚ := (lossN K : ℚ) / 2 ^ K

theorem card_Ev_inj (σ : Fin 3 → T) (V : T → Fin n)
    (hinj : Function.Injective (fun i => V (σ i))) :
    (#(univ.filter (Ev σ V)) : ℚ) =
      2 ^ Fintype.card T * (ell (fib V (V (σ 0))) * ell (fib V (V (σ 1))) * ell (fib V (V (σ 2)))) := by
  rw [card_Ev_eq_prod, Nat.cast_prod]
  set r : Fin n → ℚ := fun v => (#(Rset σ V v) : ℚ) / 2 ^ fib V v with hr
  have hsplit : ∀ v, (#(Rset σ V v) : ℚ) = 2 ^ fib V v * r v := by
    intro v; simp only [hr]; field_simp
  rw [Finset.prod_congr rfl (fun v _ => hsplit v), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_fib]
  congr 1
  have h01 : V (σ 0) ≠ V (σ 1) := fun h => absurd (hinj h) (by decide)
  have h02 : V (σ 0) ≠ V (σ 2) := fun h => absurd (hinj h) (by decide)
  have h12 : V (σ 1) ≠ V (σ 2) := fun h => absurd (hinj h) (by decide)
  have hsub : ({V (σ 0), V (σ 1), V (σ 2)} : Finset (Fin n)) ⊆ univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
      Finset.prod_singleton]
    have hv : ∀ i0, r (V (σ i0)) = ell (fib V (V (σ i0))) := by
      intro i0
      simp only [hr, ell, card_Rset_hit σ V hinj i0]
    rw [hv 0, hv 1, hv 2]
    ring
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hmiss : ∀ i, V (σ i) ≠ v := by
      intro i
      fin_cases i
      · exact fun h => hv.1 h.symm
      · exact fun h => hv.2.1 h.symm
      · exact fun h => hv.2.2 h.symm
    simp only [hr, card_Rset_miss σ V v hmiss]
    push_cast
    field_simp

theorem ell_nonneg (K : ℕ) : 0 ≤ ell K := by unfold ell; positivity

theorem ell_cube (K : ℕ) (hK : 1 ≤ K) : ell K ^ 3 ≤ 3 * ((K:ℚ) + 19) / 1600 := by
  have h := line_nat K hK
  have hq : (1600:ℚ) * (lossN K : ℚ) ^ 3 ≤ 3 * ((K:ℚ) + 19) * 2 ^ (3 * K) := by
    unfold lossN; exact_mod_cast h
  unfold ell
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : ((2:ℚ) ^ K) ^ 3 = 2 ^ (3 * K) := by rw [← pow_mul, mul_comm]
  rw [this]
  linarith

theorem amgm3 (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c))]

theorem fib_pos (V : T → Fin n) (t : T) : 1 ≤ fib V (V t) := by
  unfold fib
  exact Fintype.card_pos_iff.mpr ⟨⟨t, rfl⟩⟩

theorem card_Ev_bound (σ : Fin 3 → T) (V : T → Fin n)
    (hinj : Function.Injective (fun i => V (σ i))) :
    (#(univ.filter (Ev σ V)) : ℚ) ≤
      2 ^ Fintype.card T * (∑ i : Fin 3, ((fib V (V (σ i)) : ℚ) + 19)) / 1600 := by
  rw [card_Ev_inj σ V hinj]
  have h3 := amgm3 _ _ _ (ell_nonneg (fib V (V (σ 0)))) (ell_nonneg (fib V (V (σ 1))))
    (ell_nonneg (fib V (V (σ 2))))
  have c0 := ell_cube _ (fib_pos V (σ 0))
  have c1 := ell_cube _ (fib_pos V (σ 1))
  have c2 := ell_cube _ (fib_pos V (σ 2))
  rw [Fin.sum_univ_three]
  have hp : (0:ℚ) ≤ 2 ^ Fintype.card T := by positivity
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hp
  linarith

end Skeleton

/-! ## B5. Averaging over skeletons -/

section Average

variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ}

theorem pair_count (a b : T) (hab : a ≠ b) :
    #(univ.filter (fun V : T → Fin n => V a = V b)) * n = n ^ Fintype.card T := by
  let e := Equiv.funSplitAt a (Fin n)
  have hb : b ≠ a := fun h => hab h.symm
  have h1 : #(univ.filter (fun V : T → Fin n => V a = V b)) =
      #(univ.filter (fun z : Fin n × ({j // j ≠ a} → Fin n) => z.1 = z.2 ⟨b, hb⟩)) := by
    apply Finset.card_equiv e
    intro V
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h2 : #(univ.filter (fun z : Fin n × ({j // j ≠ a} → Fin n) => z.1 = z.2 ⟨b, hb⟩)) =
      Fintype.card ({j // j ≠ a} → Fin n) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun z _ => z.2)
    · intro z _; exact mem_univ _
    · intro z1 h1 z2 h2 h
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact Prod.ext (by rw [h1, h2, h]) h
    · intro W _
      exact ⟨(W ⟨b, hb⟩, W), by simp, rfl⟩
  have hcs : Fintype.card {j // j ≠ a} = Fintype.card T - 1 := by simp
  rw [h1, h2, Fintype.card_fun, Fintype.card_fin, hcs]
  have : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [← pow_succ, Nat.sub_add_cancel this]

theorem pair_count_q (hn : 1 ≤ n) (a b : T) (hab : a ≠ b) :
    (#(univ.filter (fun V : T → Fin n => V a = V b)) : ℚ) = (n:ℚ) ^ (Fintype.card T - 1) := by
  have hc := pair_count (n := n) a b hab
  have : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨a⟩
  have hpow : n ^ Fintype.card T = n ^ (Fintype.card T - 1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel this]
  rw [hpow] at hc
  have := Nat.eq_of_mul_eq_mul_right hn hc
  rw [this]; push_cast; rfl

theorem sum_fib_over (hn : 1 ≤ n) (σ0 : T) :
    ∑ V : T → Fin n, (fib V (V σ0) : ℚ) =
      n ^ Fintype.card T + (Fintype.card T - 1 : ℕ) * n ^ (Fintype.card T - 1) := by
  have hf : ∀ V : T → Fin n, (fib V (V σ0) : ℚ) = ∑ t, if V t = V σ0 then (1:ℚ) else 0 := by
    intro V
    unfold fib
    rw [Fintype.card_subtype, Finset.card_filter]
    norm_num
  simp only [hf]
  rw [Finset.sum_comm, Fintype.sum_eq_add_sum_compl σ0]
  have h0 : ∑ V : T → Fin n, (if V σ0 = V σ0 then (1:ℚ) else 0) = (n:ℚ) ^ Fintype.card T := by
    simp [Fintype.card_fun]
  have hp : ∀ t ∈ ({σ0}ᶜ : Finset T), (∑ V : T → Fin n, if V t = V σ0 then (1:ℚ) else 0) =
      (n:ℚ) ^ (Fintype.card T - 1) := by
    intro t ht
    have htne : t ≠ σ0 := by simpa using ht
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact pair_count_q hn t σ0 htne
  rw [h0, Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
    Finset.card_singleton]

end Average

/-! ## C. Instances, the majority assignment and the optimum -/

section Instances

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

variable {n m : ℕ}

def Vof (I : Fin m → Fin 3 → Fin n × Bool) : Fin m × Fin 3 → Fin n := fun t => (I t.1 t.2).1
def Sof (I : Fin m → Fin 3 → Fin n × Bool) : Fin m × Fin 3 → Bool := fun t => (I t.1 t.2).2

/-- The majority assignment of an instance. -/
def aI (I : Fin m → Fin 3 → Fin n × Bool) : Fin n → Bool := majv (Vof I) (Sof I)

/-- Number of clauses left unsatisfied by the majority assignment. -/
def Uc (I : Fin m → Fin 3 → Fin n × Bool) : ℕ :=
  #(univ.filter (fun j : Fin m => ∀ k : Fin 3, aI I (I j k).1 ≠ (I j k).2))

theorem numSat_add_Uc (I : Fin m → Fin 3 → Fin n × Bool) : numSat I (aI I) + Uc I = m := by
  unfold numSat Uc
  have h := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin m))
    (fun j => ∃ k : Fin 3, aI I (I j k).1 = (I j k).2) _ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (univ.filter (fun j : Fin m => ¬ ∃ k : Fin 3, aI I (I j k).1 = (I j k).2)) =
      univ.filter (fun j : Fin m => ∀ k : Fin 3, aI I (I j k).1 ≠ (I j k).2) := by
    ext j; simp
  rwa [e] at h

def Phi : (Fin m × Fin 3 → Fin n) × (Fin m × Fin 3 → Bool) ≃ (Fin m → Fin 3 → Fin n × Bool) where
  toFun p j k := (p.1 (j, k), p.2 (j, k))
  invFun I := (Vof I, Sof I)
  left_inv p := rfl
  right_inv I := by
    funext j k
    rfl

theorem sum_Uc (n m : ℕ) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, (Uc I : ℚ) =
      ∑ j : Fin m, ∑ V : Fin m × Fin 3 → Fin n,
        (#(univ.filter (Ev (fun i : Fin 3 => (j, i)) V)) : ℚ) := by
  unfold Uc
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Phi.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro V _
  apply Finset.sum_congr rfl
  intro S _
  exact if_congr Iff.rfl rfl rfl

theorem not_inj3 {α : Type*} (f : Fin 3 → α) (h : ¬ Function.Injective f) :
    f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h01, h02, h12⟩ := hc
  apply h
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12

theorem sum_Ev_le {T : Type*} [Fintype T] [DecidableEq T] (hn : 1 ≤ n)
    (σ : Fin 3 → T) (hσ : Function.Injective σ) :
    ∑ V : T → Fin n, (#(univ.filter (Ev σ V)) : ℚ) ≤
      2 ^ Fintype.card T * (3 * (n:ℚ) ^ (Fintype.card T - 1) +
        3 * (20 * (n:ℚ) ^ Fintype.card T + (Fintype.card T - 1 : ℕ) * (n:ℚ) ^ (Fintype.card T - 1)) / 1600) := by
  set P : ℚ := 2 ^ Fintype.card T with hP
  have hP0 : 0 ≤ P := by positivity
  have hpt : ∀ V : T → Fin n, (#(univ.filter (Ev σ V)) : ℚ) ≤
      P * (if Function.Injective (fun i => V (σ i)) then 0 else 1) +
        P * (∑ i : Fin 3, ((fib V (V (σ i)) : ℚ) + 19)) / 1600 := by
    intro V
    have hs : 0 ≤ P * (∑ i : Fin 3, ((fib V (V (σ i)) : ℚ) + 19)) / 1600 := by positivity
    by_cases hinj : Function.Injective (fun i => V (σ i))
    · rw [if_pos hinj, mul_zero, zero_add]
      exact card_Ev_bound σ V hinj
    · rw [if_neg hinj, mul_one]
      have : (#(univ.filter (Ev σ V)) : ℚ) ≤ P := by
        have h := Finset.card_le_univ (univ.filter (Ev σ V))
        rw [Fintype.card_fun, Fintype.card_bool] at h
        rw [hP]; exact_mod_cast h
      linarith
  refine le_trans (Finset.sum_le_sum (fun V _ => hpt V)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  -- the non-injective skeletons
  set X : ℚ := (n:ℚ) ^ (Fintype.card T - 1) with hX
  have hni : ∑ V : T → Fin n, (if Function.Injective (fun i => V (σ i)) then (0:ℚ) else 1) ≤ 3 * X := by
    have e : ∀ V : T → Fin n, (if Function.Injective (fun i => V (σ i)) then (0:ℚ) else 1) =
        if ¬ Function.Injective (fun i => V (σ i)) then 1 else 0 := by
      intro V; split_ifs <;> simp_all
    simp only [e]
    rw [Finset.sum_boole]
    have h01 : σ 0 ≠ σ 1 := fun h => absurd (hσ h) (by decide)
    have h02 : σ 0 ≠ σ 2 := fun h => absurd (hσ h) (by decide)
    have h12 : σ 1 ≠ σ 2 := fun h => absurd (hσ h) (by decide)
    have hsub : univ.filter (fun V : T → Fin n => ¬ Function.Injective (fun i => V (σ i))) ⊆
        (univ.filter (fun V : T → Fin n => V (σ 0) = V (σ 1)) ∪
          univ.filter (fun V : T → Fin n => V (σ 0) = V (σ 2))) ∪
          univ.filter (fun V : T → Fin n => V (σ 1) = V (σ 2)) := by
      intro V hV
      simp only [mem_filter, mem_univ, true_and] at hV
      have := not_inj3 (fun i => V (σ i)) hV
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have hc := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcq : (#(univ.filter (fun V : T → Fin n => ¬ Function.Injective (fun i => V (σ i)))) : ℚ) ≤
        (#(univ.filter (fun V : T → Fin n => V (σ 0) = V (σ 1))) : ℚ) +
        (#(univ.filter (fun V : T → Fin n => V (σ 0) = V (σ 2))) : ℚ) +
        (#(univ.filter (fun V : T → Fin n => V (σ 1) = V (σ 2))) : ℚ) := by
      exact_mod_cast hc
    rw [pair_count_q hn _ _ h01, pair_count_q hn _ _ h02, pair_count_q hn _ _ h12] at hcq
    linarith
  have hfib : ∑ V : T → Fin n, ∑ i : Fin 3, ((fib V (V (σ i)) : ℚ) + 19) =
      3 * (20 * (n:ℚ) ^ Fintype.card T + (Fintype.card T - 1 : ℕ) * X) := by
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin 3, ∑ V : T → Fin n, ((fib V (V (σ i)) : ℚ) + 19) =
        20 * (n:ℚ) ^ Fintype.card T + (Fintype.card T - 1 : ℕ) * X := by
      intro i
      rw [Finset.sum_add_distrib, sum_fib_over hn (σ i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hfib]
  nlinarith [mul_le_mul_of_nonneg_left hni hP0]

/-- Sum of the unsatisfied counts over all instances. -/
theorem sum_Uc_le (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ I : Fin m → Fin 3 → Fin n × Bool, (Uc I : ℚ) ≤
      (m:ℚ) * (2 ^ (m * 3) * (3 * (n:ℚ) ^ (m * 3 - 1) +
        3 * (20 * (n:ℚ) ^ (m * 3) + (m * 3 - 1 : ℕ) * (n:ℚ) ^ (m * 3 - 1)) / 1600)) := by
  rw [sum_Uc]
  have hj : ∀ j : Fin m, ∑ V : Fin m × Fin 3 → Fin n,
      (#(univ.filter (Ev (fun i : Fin 3 => (j, i)) V)) : ℚ) ≤
      2 ^ (m * 3) * (3 * (n:ℚ) ^ (m * 3 - 1) +
        3 * (20 * (n:ℚ) ^ (m * 3) + (m * 3 - 1 : ℕ) * (n:ℚ) ^ (m * 3 - 1)) / 1600) := by
    intro j
    have hinj : Function.Injective (fun i : Fin 3 => (j, i)) := by
      intro a b h; exact (Prod.mk.inj h).2
    have := sum_Ev_le (T := Fin m × Fin 3) hn _ hinj
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  calc ∑ j : Fin m, ∑ V : Fin m × Fin 3 → Fin n, (#(univ.filter (Ev (fun i : Fin 3 => (j, i)) V)) : ℚ)
      ≤ ∑ _j : Fin m, 2 ^ (m * 3) * (3 * (n:ℚ) ^ (m * 3 - 1) +
          3 * (20 * (n:ℚ) ^ (m * 3) + (m * 3 - 1 : ℕ) * (n:ℚ) ^ (m * 3 - 1)) / 1600) :=
        Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by simp

/-- The optimum of an instance. -/
def G (I : Fin m → Fin 3 → Fin n × Bool) : ℕ := univ.sup (fun a : Fin n → Bool => numSat I a)

theorem le_G (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) : numSat I a ≤ G I :=
  Finset.le_sup (f := fun a : Fin n → Bool => numSat I a) (mem_univ a)

theorem G_attained (I : Fin m → Fin 3 → Fin n × Bool) : ∃ a, numSat I a = G I := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → Bool)) univ_nonempty
    (fun a => numSat I a)
  exact ⟨a, h.symm⟩

theorem numSat_update_le (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool)
    (a : Fin n → Bool) : numSat (Function.update I j c) a ≤ numSat I a + 1 := by
  unfold numSat
  calc #(univ.filter (fun j' : Fin m => ∃ k : Fin 3, a ((Function.update I j c) j' k).1 =
          ((Function.update I j c) j' k).2))
      ≤ #(insert j (univ.filter (fun j' : Fin m => ∃ k : Fin 3, a (I j' k).1 = (I j' k).2))) := by
        apply Finset.card_le_card
        intro j' hj'
        by_cases h : j' = j
        · simp [h]
        · simp only [mem_filter, mem_univ, true_and, Function.update_of_ne h] at hj'
          simp [h, hj']
    _ ≤ _ := Finset.card_insert_le _ _

theorem G_bd (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool) :
    |((G (Function.update I j c) : ℕ) : ℚ) - (G I : ℚ)| ≤ 1 := by
  have h1 : G (Function.update I j c) ≤ G I + 1 := by
    obtain ⟨a, ha⟩ := G_attained (Function.update I j c)
    rw [← ha]
    exact (numSat_update_le I j c a).trans (Nat.add_le_add_right (le_G I a) 1)
  have h2 : G I ≤ G (Function.update I j c) + 1 := by
    obtain ⟨a, ha⟩ := G_attained I
    rw [← ha]
    have e : I = Function.update (Function.update I j c) j (I j) := by simp
    calc numSat I a = numSat (Function.update (Function.update I j c) j (I j)) a := by
          conv_lhs => rw [e]
      _ ≤ numSat (Function.update I j c) a + 1 := numSat_update_le _ j (I j) a
      _ ≤ G (Function.update I j c) + 1 := Nat.add_le_add_right (le_G _ a) 1
  rw [abs_le]
  constructor
  · have : (G I : ℚ) ≤ (G (Function.update I j c) : ℚ) + 1 := by exact_mod_cast h2
    linarith
  · have : (G (Function.update I j c) : ℚ) ≤ (G I : ℚ) + 1 := by exact_mod_cast h1
    linarith

end Instances

/-! ## D. Assembly -/

section Assembly

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem bad_count (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (t : ℚ)
    (ht : t = (n:ℚ) / d - (3 * d + n * (3 * d * (20 + 3 * d)) / 1600)) (htpos : 0 < t) :
    (#(univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ¬ ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))) : ℚ) * t ^ 2 ≤
      ((d*n:ℕ):ℚ) * (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) := by
  set m := d * n with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set Ub : ℚ := 3 * d + n * (3 * d * (20 + 3 * d)) / 1600 with hUb
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcardC : (Fintype.card (Fin 3 → Fin n × Bool) : ℚ) ^ m =
      (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℚ) := by
    have h : Fintype.card (Fin m → Fin 3 → Fin n × Bool) = Fintype.card (Fin 3 → Fin n × Bool) ^ m := by
      rw [Fintype.card_fun (α := Fin m), Fintype.card_fin]
    rw [h]; push_cast; rfl
  set Om : ℚ := (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℚ) with hOm
  have hOm' : Om = 2 ^ (m * 3) * (n:ℚ) ^ (m * 3) := by
    rw [hOm]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [show (2:ℚ) ^ (m * 3) = 8 ^ m by rw [pow_mul']; norm_num]
    ring
  -- the mean of the optimum
  have hUc := sum_Uc_le (n := n) (m := m) hn hm1
  have hUcOm : ∑ I : Fin m → Fin 3 → Fin n × Bool, (Uc I : ℚ) ≤ Ub * Om := by
    refine hUc.trans ?_
    set X : ℚ := (n:ℚ) ^ (m * 3 - 1) with hX
    have hnX : (n:ℚ) ^ (m * 3) = X * n := by
      rw [hX, ← pow_succ]; congr 1; omega
    have hm3 : ((m * 3 - 1 : ℕ) : ℚ) = 3 * m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hOm', hnX, hm3, hUb, hm]
    push_cast
    have hX0 : 0 ≤ X := by positivity
    have h2 : (0:ℚ) ≤ 2 ^ (d * n * 3) := by positivity
    have hn0 : (1:ℚ) ≤ n := by exact_mod_cast hn
    have hd0 : (1:ℚ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h2 hX0) (show (0:ℚ) ≤ d by positivity))
      (show (0:ℚ) ≤ n by positivity)]
  have hmean : (m - Ub) * (Fintype.card (Fin 3 → Fin n × Bool) : ℚ) ^ m ≤
      ∑ I : Fin m → Fin 3 → Fin n × Bool, ((G I : ℕ) : ℚ) := by
    rw [hcardC]
    have hpt : ∀ I : Fin m → Fin 3 → Fin n × Bool, (m:ℚ) - Uc I ≤ (G I : ℚ) := by
      intro I
      have h1 := numSat_add_Uc I
      have h2 := le_G I (aI I)
      have : (m:ℚ) = numSat I (aI I) + Uc I := by exact_mod_cast h1.symm
      have h2' : (numSat I (aI I) : ℚ) ≤ G I := by exact_mod_cast h2
      linarith
    have hs := Finset.sum_le_sum (fun I (_ : I ∈ (univ : Finset (Fin m → Fin 3 → Fin n × Bool))) => hpt I)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hOm] at hs
    nlinarith
  have hcheb := cheb m (fun I : Fin m → Fin 3 → Fin n × Bool => ((G I : ℕ) : ℚ))
    (fun I j c => G_bd I j c) (m - Ub) t htpos hmean
  rw [hcardC] at hcheb
  refine le_trans ?_ hcheb
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  have hsub : univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ¬ ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(m:ℕ) ≤ (numSat I a:ℚ)) ⊆
      univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool => ((G I : ℕ) : ℚ) ≤ (m - Ub) - t) := by
    intro I hI
    simp only [mem_filter, mem_univ, true_and, not_exists, not_le] at hI ⊢
    obtain ⟨a, ha⟩ := G_attained I
    have h := hI a
    rw [ha] at h
    have hthr : (1 - 1/(d:ℚ)^2) * (m:ℕ) = (m:ℚ) - Ub - t := by
      rw [ht, hm]; push_cast
      have : (d:ℚ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hthr] at h
    exact h.le
  exact_mod_cast Finset.card_le_card hsub

end Assembly

/-! ## E. The step H1 for densities 3 and 4 -/

section Final

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem good_majority (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (t : ℚ)
    (ht : t = (n:ℚ) / d - (3 * d + n * (3 * d * (20 + 3 * d)) / 1600)) (htpos : 0 < t)
    (ht2 : 2 * ((d * n : ℕ) : ℚ) < t ^ 2) :
    (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
      2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) := by
  have hb := bad_count d n hd hn t ht htpos
  have hsplit := @Finset.card_filter_add_card_filter_not _
    (univ : Finset (Fin (d*n) → Fin 3 → Fin n × Bool))
    (fun I => ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) _ _
  rw [Finset.card_univ] at hsplit
  have hsq : (((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℕ) : ℚ) +
      ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ¬ ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) =
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) := by
    exact_mod_cast hsplit
  have hOm : (0:ℚ) < Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) := by
    have : Nonempty (Fin (d*n) → Fin 3 → Fin n × Bool) :=
      ⟨fun _ _ => (⟨0, by omega⟩, false)⟩
    exact_mod_cast Fintype.card_pos
  set B := ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ¬ ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)
  set Om := (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ)
  have hB0 : 0 ≤ B := by positivity
  have hlt : B * t ^ 2 < Om * t ^ 2 / 2 := by
    have : ((d * n : ℕ) : ℚ) * Om < t ^ 2 / 2 * Om := by nlinarith
    nlinarith
  have hBlt : B < Om / 2 := by
    have ht2pos : 0 < t ^ 2 := by positivity
    nlinarith
  linarith

theorem H1_proof : ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) := by
  intro d hd3 hd4
  apply Filter.Eventually.frequently
  rw [Filter.eventually_atTop]
  refine ⟨100000, fun n hn => ?_⟩
  have hnq : (100000:ℚ) ≤ n := by exact_mod_cast hn
  interval_cases d
  · refine good_majority 3 n (by norm_num) (by omega) _ rfl ?_ ?_
    · push_cast; nlinarith
    · push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (show (0:ℚ) ≤ n by positivity)]
  · refine good_majority 4 n (by norm_num) (by omega) _ rfl ?_ ?_
    · push_cast; nlinarith
    · push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (show (0:ℚ) ≤ n by positivity)]

end Final

end FeigeH1

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1.H1 :=
  FeigeH1.H1_proof
