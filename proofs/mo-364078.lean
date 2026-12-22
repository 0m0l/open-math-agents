import OMAStatements.S_mo_364078

namespace OMA.S_mo_364078

noncomputable section

/- Entries are exponents minus one, in forward orbit order.
   Thus the paper's R_n comes first and a paper prefix is a list suffix.
   All event sums have finite support at fixed total, and every outer
   bound on an unbounded total is quantified over finite cutoffs. -/

/- 1. Exact words and the affine map. Section 2. -/

def steps : List ℕ → ℕ
  | [] => 0
  | r :: w => r + 1 + steps w

def num : List ℕ → ℕ
  | [] => 0
  | r :: w => 2 ^ (r + 1) * num w + 3 ^ w.length

def applyWord : List ℕ → ℚ → ℚ
  | [], b => b
  | r :: w, b => applyWord w ((3 * b + 1) / 2 ^ (r + 1))

def words : ℕ → ℕ → Finset (List ℕ)
  | 0, s => if s = 0 then {[]} else ∅
  | n + 1, s => (Finset.range s).biUnion fun r =>
      (words n (s - (r+1))).image (List.cons r)

def WordLaws : Prop :=
  (∀ (n s : ℕ) (w : List ℕ), w ∈ words n s ↔ w.length = n ∧ steps w = s) ∧
  (∀ (w : List ℕ) (b : ℚ),
    applyWord w b = (3 ^ w.length * b + num w) / 2 ^ steps w) ∧
  (∀ (v w : List ℕ), steps (v ++ w) = steps v + steps w ∧
    num (v ++ w) = 2 ^ steps v * num w + 3 ^ w.length * num v) ∧
  (∀ (v w : List ℕ), v.length = w.length → steps v = steps w →
    num v = num w → v = w)

theorem word_mem (n s : ℕ) (w : List ℕ) :
    w ∈ words n s ↔ w.length = n ∧ steps w = s := by
  induction n generalizing s w with
  | zero =>
    cases w <;> by_cases h : s = 0 <;> simp [words, steps, h, eq_comm]
  | succ n ih =>
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    constructor
    · rintro ⟨r, hr, u, ⟨hu, hs⟩, rfl⟩
      simp only [List.length_cons, steps]
      omega
    · cases w with
      | nil => simp
      | cons r u =>
        simp only [List.length_cons, steps]
        intro h
        exact ⟨r, by omega, u, ⟨by omega, by omega⟩, rfl⟩

theorem word_affine (w : List ℕ) (b : ℚ) :
    applyWord w b = (3 ^ w.length * b + num w) / 2 ^ steps w := by
  induction w generalizing b with
  | nil => simp [applyWord, steps, num]
  | cons r w ih =>
    rw [applyWord, ih, num, steps, List.length_cons, pow_add, pow_succ (3 : ℚ)]
    push_cast
    field_simp
    ring

theorem word_append (v w : List ℕ) :
    steps (v ++ w) = steps v + steps w ∧
    num (v ++ w) = 2 ^ steps v * num w + 3 ^ w.length * num v := by
  induction v with
  | nil => simp [steps, num]
  | cons r v ih =>
    simp only [List.cons_append, steps, num, ih.1, ih.2, List.length_append, pow_add]
    constructor <;> ring

private theorem num_odd (r : ℕ) (w : List ℕ) : num (r :: w) % 2 = 1 := by
  have h (k : ℕ) : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [num, Nat.add_mod, h, pow_succ, mul_right_comm, Nat.mul_mod]
  simp

private theorem odd_cancel_pow {i j a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (he : 2 ^ i * a = 2 ^ j * b) : i = j ∧ a = b := by
  have hl {u v c d : ℕ} (hc : c % 2 = 1) (e : 2 ^ u * c = 2 ^ v * d) :
      v ≤ u := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at e
    have heq := Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ u by positivity) e
    rw [heq] at hc
    omega
  have hij := le_antisymm (hl hb he.symm) (hl ha he)
  subst j
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) he⟩

theorem word_inj (v w : List ℕ) (hl : v.length = w.length) (hs : steps v = steps w)
    (hn : num v = num w) : v = w := by
  induction v generalizing w with
  | nil =>
    cases w <;> simp_all
  | cons r v ih =>
    cases w with
    | nil => simp at hl
    | cons t w =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [steps] at hs
      rw [num, num, hl] at hn
      have e := Nat.add_right_cancel hn
      have eq : r = t ∧ num v = num w := by
        cases v <;> cases w
        · simp [steps] at hs
          exact ⟨hs, rfl⟩
        · simp at hl
        · simp at hl
        · obtain ⟨he, ha⟩ := odd_cancel_pow (num_odd _ _) (num_odd _ _) e
          exact ⟨by omega, ha⟩
      rw [ih w hl (by omega) eq.2, eq.1]

theorem word_laws : WordLaws :=
  ⟨word_mem, word_affine, word_append, word_inj⟩

/- 2. Finite geometric sums, tail and local estimates. Section 2. -/

def weight (s : ℕ) : ℝ := 1 / 2 ^ s

def event (n s : ℕ) (E : List ℕ → Prop) : Finset (List ℕ) := by
  classical
  exact (words n s).filter E

theorem event_mem {n s : ℕ} {E : List ℕ → Prop} {w : List ℕ} :
    w ∈ event n s E ↔ w ∈ words n s ∧ E w := by
  classical
  exact Finset.mem_filter

def mass (n s : ℕ) (E : List ℕ → Prop) : ℝ :=
  (event n s E).card * weight s

def geom (n s : ℕ) : ℝ := (words n s).card * weight s

def GeomBounds : Prop :=
  (∀ n L : ℕ, (∑ s ∈ Finset.range L, geom n s) ≤ 1) ∧
  (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ L : ℕ, 1 - ε ≤ ∑ s ∈ Finset.range L, geom n s) ∧
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, 0 ≤ v → ∀ L : ℕ,
    (∑ s ∈ (Finset.range L).filter (fun s : ℕ => v ≤ |(s : ℝ) - 2 * n|), geom n s) ≤
      C * Real.exp (-c * min (v ^ 2 / n) v)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ, geom n s ≤ C / Real.sqrt n) ∧
  (∀ D : ℝ, 0 < D → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ s : ℕ, |(s : ℝ) - 2 * n| ≤ D * Real.sqrt n →
      c / Real.sqrt n ≤ geom n s)

def extendRow (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s, weight (i+1) * f (s - (i+1))

theorem weight_nonneg (s : ℕ) : 0 ≤ weight s := by unfold weight; positivity

theorem weight_sum (L : ℕ) :
    (∑ i ∈ Finset.range L, weight (i+1)) = 1 - weight L := by
  induction L with
  | zero => simp [weight]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    unfold weight
    rw [pow_succ]
    ring

theorem extend_mass (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (W L : ℕ) :
    (1 - weight L) * (∑ s ∈ Finset.range W, f s) ≤
      ∑ s ∈ Finset.range (L + W + 1), extendRow f s := by
  rw [← weight_sum, Finset.sum_mul, Finset.sum_range_succ' (extendRow f)]
  have he (s : ℕ) : extendRow f (s+1) =
      ∑ i ∈ Finset.range (s+1), weight (i+1) * f (s-i) := by
    simp [extendRow]
  simp only [he, show extendRow f 0 = 0 by simp [extendRow], add_zero]
  rw [Finset.sum_range_diag_flip (L+W) (fun i s => weight (i+1) * f s)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_right L W)) ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    have hi' := Finset.mem_range.mp hi
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => mul_nonneg (weight_nonneg _) (hf _))
  · exact fun i _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg _) (hf _)

theorem geom_step (n s : ℕ) : geom (n+1) s = extendRow (geom n) s := by
  let A := fun i : ℕ => (words n (s - (i+1))).image (List.cons i)
  have hd : (↑(Finset.range s) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp hj
    exact hij (List.cons.inj he).1.symm
  have h (i : ℕ) : (A i).card = (words n (s - (i+1))).card :=
    Finset.card_image_of_injective _ (by intro u v he; exact (List.cons.inj he).2)
  unfold geom extendRow
  rw [words, Finset.card_biUnion hd, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : weight s = weight (i+1) * weight (s - (i+1)) := by
    have hle := Finset.mem_range.mp hi
    unfold weight
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hle]
  rw [h, he, mul_left_comm]

theorem geom_nonneg (n s : ℕ) : 0 ≤ geom n s := by unfold geom weight; positivity

theorem geom_full (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 1 - ε ≤ ∑ s ∈ Finset.range L, geom n s := by
  induction n generalizing ε with
  | zero =>
    refine ⟨1, ?_⟩
    simp [geom, weight, words, hε.le]
  | succ n ih =>
    obtain ⟨W, hw⟩ := ih (ε/2) (by positivity)
    obtain ⟨L, hl⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/2)
      (by norm_num : (1 : ℝ) / 2 < 1)
    have hL : weight L < ε/2 := by simpa [div_pow, weight] using hl
    have hp : 0 ≤ 1 - weight L := by
      rw [← weight_sum]
      exact Finset.sum_nonneg fun _ _ => weight_nonneg _
    refine ⟨L + W + 1, ?_⟩
    simp only [geom_step]
    refine le_trans ?_ (extend_mass (geom n) (geom_nonneg n) W L)
    have hh := mul_le_mul_of_nonneg_left hw hp
    nlinarith [mul_nonneg (weight_nonneg L) hε.le]

def tilt (t : ℝ) (i : ℕ) := weight (i+1) * Real.exp (t * (i - 1 : ℝ))

theorem tilt_sum (t : ℝ) (ht : |t| ≤ 1/4) (L : ℕ) :
    (∑ i ∈ Finset.range L, tilt t i) ≤ Real.exp (8 * t ^ 2) := by
  let b := (Real.exp t - 1) ^ 2
  have hb : b ≤ 4 * t ^ 2 := by
    have h := Real.abs_exp_sub_one_le (show |t| ≤ 1 by linarith)
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh
  have hbt : b ≤ 1 / 4 := by
    have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at ht'
    linarith
  have hp : 0 < 1 - b := by linarith
  have h (i : ℕ) : (1-b) * tilt t i =
      (Real.exp t / 2) ^ i - (Real.exp t / 2) ^ (i+1) := by
    unfold tilt weight
    rw [show t * (i - 1 : ℝ) = i * t - t by ring, Real.exp_sub, Real.exp_nat_mul,
      pow_succ, pow_succ (Real.exp t / 2), div_pow]
    dsimp [b]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  simp only [h, Finset.sum_range_sub', pow_zero]
  have hc : (1-b) * (8 * t ^ 2 + 1) ≤ (1-b) * Real.exp (8 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le
  have he : 1 ≤ (1-b) * (8 * t ^ 2 + 1) := by nlinarith [mul_le_mul_of_nonneg_right hbt (sq_nonneg t)]
  exact (sub_le_self _ (by positivity)).trans (he.trans hc)

def tiltedGeom (t : ℝ) (n s : ℕ) : ℝ := geom n s * Real.exp (t * (s - 2 * (n : ℝ)))

theorem tilted_step (t : ℝ) (n s : ℕ) :
    tiltedGeom t (n+1) (s+1) =
      ∑ i ∈ Finset.range (s+1), tilt t i * tiltedGeom t n (s-i) := by
  unfold tiltedGeom tilt
  rw [geom_step, extendRow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.succ_sub_succ_eq_sub, Nat.cast_sub h, Nat.cast_succ, Nat.cast_succ,
    show t * ((s : ℝ) + 1 - 2 * (n + 1 : ℝ)) =
      t * (i - 1 : ℝ) + t * ((s : ℝ) - i - 2 * n) by ring, Real.exp_add]
  ring

theorem mgf_upper (t : ℝ) (ht : |t| ≤ 1/4) (n L : ℕ) :
    (∑ s ∈ Finset.range L, tiltedGeom t n s) ≤ Real.exp (n * (8 * t ^ 2)) := by
  induction n generalizing L with
  | zero =>
    cases L with
    | zero => simp
    | succ L =>
      rw [Finset.sum_range_succ']
      simp [tiltedGeom, geom, words, weight]
  | succ n ih =>
    cases L with
    | zero => simp [le_of_lt (Real.exp_pos _)]
    | succ L =>
      have hz : tiltedGeom t (n+1) 0 = 0 := by simp [tiltedGeom, geom_step, extendRow]
      rw [Finset.sum_range_succ', hz, add_zero]
      simp only [tilted_step]
      rw [Finset.sum_range_diag_flip L (fun i s => tilt t i * tiltedGeom t n s)]
      simp only [← Finset.mul_sum]
      have hl (i : ℕ) : 0 ≤ tilt t i := mul_nonneg (weight_nonneg _) (Real.exp_pos _).le
      calc
        _ ≤ ∑ i ∈ Finset.range L, tilt t i * Real.exp (n * (8 * t ^ 2)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hl i)
        _ ≤ Real.exp (8 * t ^ 2) * Real.exp (n * (8 * t ^ 2)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (tilt_sum t ht L) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

theorem geom_le (n L : ℕ) : (∑ s ∈ Finset.range L, geom n s) ≤ 1 := by
  simpa [tiltedGeom] using mgf_upper 0 (by norm_num) n L

theorem geom_tail (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v) (L : ℕ) :
    (∑ s ∈ (Finset.range L).filter (fun s : ℕ => v ≤ |(s : ℝ) - 2 * n|), geom n s) ≤
      2 * Real.exp (-(1/32) * min (v ^ 2 / n) v) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let t := min (v / n) 1 / 16
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : |t| ≤ 1/4 := by
    rw [abs_of_nonneg ht]
    dsimp [t]
    linarith [min_le_right (v / n) 1]
  have hd : 16 * t * n ≤ v := by
    rw [← le_div_iff₀ hp]
    dsimp [t]
    linarith [min_le_left (v / n) 1]
  have he : 16 * t * v = min (v ^ 2 / n) v := by
    dsimp [t]
    rw [show 16 * (min (v / n) 1 / 16) = min (v / n) 1 by ring,
        min_mul_of_nonneg _ _ hv, one_mul, div_mul_eq_mul_div, sq]
  have hx : (n : ℝ) * (8 * t ^ 2) ≤ -(1/32) * min (v ^ 2 / n) v + t * v := by
    rw [← he]
    nlinarith [mul_le_mul_of_nonneg_right hd ht]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*v))
  rw [Finset.sum_filter, Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ Finset.range L, (tiltedGeom t n s + tiltedGeom (-t) n s) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h₁ : 0 ≤ tiltedGeom t n s := mul_nonneg (geom_nonneg _ _) (Real.exp_pos _).le
      have h₂ : 0 ≤ tiltedGeom (-t) n s := mul_nonneg (geom_nonneg _ _) (Real.exp_pos _).le
      split
      next h =>
        rcases le_abs.mp h with h | h
        · refine le_add_of_le_of_nonneg ?_ h₂
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left h ht)) (geom_nonneg _ _)
        · refine le_add_of_nonneg_of_le h₁ ?_
          apply mul_le_mul_of_nonneg_left _ (geom_nonneg _ _)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left h ht]
      next => rw [zero_mul]; exact add_nonneg h₁ h₂
    _ ≤ 2 * Real.exp (n * (8 * t ^ 2)) := by
      rw [Finset.sum_add_distrib, two_mul]
      have h := mgf_upper (-t) (by rwa [abs_neg]) n L
      rw [neg_sq] at h
      exact add_le_add (mgf_upper t ht' _ _) h
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by norm_num)

private theorem choose_sum (s n : ℕ) :
    (∑ i ∈ Finset.range s, i.choose n) = s.choose (n+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem words_count (n s : ℕ) : (words (n+1) (s+1)).card = s.choose n := by
  have step (k j : ℕ) :
      (words (k+1) (j+1)).card = ∑ i ∈ Finset.range (j+1), (words k i).card := by
    let A := fun i : ℕ => (words k (j+1 - (i+1))).image (List.cons i)
    have hd : (↑(Finset.range (j+1)) : Set ℕ).PairwiseDisjoint A := by
      intro i _ r _ hij
      apply Finset.disjoint_left.mpr
      intro w hi hr
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, he⟩ := Finset.mem_image.mp hr
      exact hij (List.cons.inj he).1.symm
    rw [words, Finset.card_biUnion hd,
      ← Finset.sum_range_reflect (fun i => (words k i).card) (j+1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, Nat.succ_sub_succ_eq_sub]
    exact Finset.card_image_of_injective _ (by intro u v he; exact (List.cons.inj he).2)
  induction n generalizing s with
  | zero =>
    rw [step, Finset.sum_range_succ']
    simp [words]
  | succ n ih =>
    rw [step, Finset.sum_range_succ']
    simp only [ih, choose_sum, show words (n+1) 0 = ∅ by simp [words], Finset.card_empty, add_zero]

theorem geom_ratio {n s : ℕ} (hn : 1 ≤ n) (hs : n ≤ s) :
    (s : ℝ) * geom n s = (2 * (s + 1 - n : ℝ)) * geom n (s+1) := by
  cases n with
  | zero => omega
  | succ n =>
    cases s with
    | zero => omega
    | succ s =>
      have hm := Nat.choose_mul_succ_eq s n
      have hh : (s.choose n : ℝ) * ((s : ℝ)+1) =
          ((s+1).choose n : ℝ) * ((s : ℝ) + 1 - n) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) hm
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : n ≤ s+1),
          Nat.cast_add, Nat.cast_one] at h
        exact h
      unfold geom weight
      rw [words_count, words_count, pow_succ (2 : ℝ) (s+1), Nat.cast_succ, Nat.cast_succ n]
      field_simp
      linarith

theorem geom_peak (algebra : WordLaws) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    geom n s ≤ 2 * geom n (2*n) := by
  by_cases h : s < n
  · have he : words n s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hl, hs⟩ := (algebra.1 _ _ _).mp hw
      have hlen (v : List ℕ) : v.length ≤ steps v := by
        induction v with
        | nil => simp
        | cons r v ih => rw [List.length_cons, steps]; omega
      have := hlen w
      omega
    rw [geom, he, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (geom_nonneg _ _)
  let p := 2*n - 1
  have hp : n ≤ p := by dsimp [p]; omega
  have ne (i : ℕ) (hi : n ≤ i) : 0 < (i : ℝ) := by
    exact_mod_cast (show 0 < i by omega)
  have hmax : geom n s ≤ geom n p := by
    rcases le_total s p with hle | hle
    · refine Nat.decreasingInduction' (P := fun i => geom n i ≤ geom n p)
        ?_ hle le_rfl
      intro i hi hsi ih
      have hni : n ≤ i := by omega
      have hi' : (i : ℝ) + 2 ≤ 2 * n := by
        exact_mod_cast (show i + 2 ≤ 2 * n by dsimp [p] at hi; omega)
      apply le_trans _ ih
      apply le_of_mul_le_mul_left _ (ne i hni)
      rw [geom_ratio hn hni]
      exact mul_le_mul_of_nonneg_right (by linarith) (geom_nonneg _ _)
    · clear h
      induction s, hle using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        have hi' : 2 * (n : ℝ) ≤ i + 1 := by
          exact_mod_cast (show 2 * n ≤ i+1 by dsimp [p] at hi; omega)
        apply le_trans _ ih
        apply le_of_mul_le_mul_left _ (ne i (hp.trans hi))
        rw [geom_ratio hn (hp.trans hi)]
        exact mul_le_mul_of_nonneg_right (by linarith) (geom_nonneg _ _)
  have h₁ : 2 * (n : ℝ) ≤ p + 1 := by
    exact_mod_cast (show 2*n ≤ p+1 by dsimp [p]; omega)
  have h₂ : (p : ℝ) + 1 ≤ 2 * n := by
    exact_mod_cast (show p+1 ≤ 2*n by dsimp [p]; omega)
  apply hmax.trans
  apply le_of_mul_le_mul_left _ (ne p hp)
  rw [geom_ratio hn hp, show p+1 = 2*n by dsimp [p]; omega, ← mul_assoc]
  have h₃ : (n : ℝ) ≤ p := by exact_mod_cast hp
  exact mul_le_mul_of_nonneg_right (by linarith) (geom_nonneg _ _)

private theorem adjacent {n i : ℕ} {D : ℝ} (hn : 1 ≤ n)
    (hr : 2 * D ≤ Real.sqrt n) (hi : |(i : ℝ) - 2 * n| ≤ D * Real.sqrt n) :
    geom n i ≤ Real.exp ((D+2)/Real.sqrt n) * geom n (i+1) ∧
    geom n (i+1) ≤ Real.exp ((D+2)/Real.sqrt n) * geom n i := by
  let R := Real.sqrt n
  let u := (D+2) / R
  let a := (i : ℝ)
  let b := 2 * (a+1-n)
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : R ^ 2 = n := Real.sq_sqrt (by positivity)
  have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by simpa using hp)
  have hRp : 0 < R := by linarith
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hi) hRp
  have hu : 0 ≤ u := div_nonneg (by linarith) hRp.le
  have hl := abs_le.mp hi
  have hl' : 2 * D * R ≤ n := by
    exact (mul_le_mul_of_nonneg_right hr hRp.le).trans (by nlinarith)
  have ha : (n : ℝ) ≤ a := by dsimp [a]; dsimp [R] at hl'; linarith
  have hb : (n : ℝ) ≤ b := by dsimp [b, a]; dsimp [R] at hl'; linarith
  have hi' : n ≤ i := by dsimp [a] at ha; exact_mod_cast ha
  have h : a * geom n i = b * geom n (i+1) := geom_ratio hn hi'
  have he : u * (n : ℝ) = (D+2) * R := by
    dsimp [u]
    rw [← hs]
    field_simp
  have hab : a ≤ b + u * n ∧ b ≤ a + u * n := by
    rw [he]
    dsimp [b, a, R]
    dsimp [R] at hR
    constructor <;> linarith
  have hx {x : ℝ} (hx : (n : ℝ) ≤ x) : x + u * n ≤ x * Real.exp u := by
    have h₁ := mul_le_mul_of_nonneg_left hx hu
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (by linarith : 0 ≤ x)
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
    rw [h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hab.2.trans (hx ha)) (geom_nonneg _ _)
  · apply le_of_mul_le_mul_left _ (show 0 < b by linarith)
    rw [← h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hab.1.trans (hx hb)) (geom_nonneg _ _)

theorem geom_compare {n s : ℕ} {D : ℝ} (hn : 1 ≤ n)
    (hr : 2 * D ≤ Real.sqrt n) (hs : |(s : ℝ) - 2 * n| ≤ D * Real.sqrt n) :
    geom n (2*n) ≤ Real.exp ((D+2)*D) * geom n s := by
  let R := Real.sqrt n
  let u := (D+2) / R
  have hRp : 0 < R := by dsimp [R]; positivity
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) hRp
  have hu : 0 ≤ u := div_nonneg (by linarith) hRp.le
  have he : u * (D * R) = (D+2)*D := by dsimp [u]; field_simp
  have hstep {i : ℕ} {x y : ℝ} (hi : x ≤ Real.exp u * y)
      (h : geom n (2*n) ≤ Real.exp (u * (i : ℝ)) * x) :
      geom n (2*n) ≤ Real.exp (u * ((i : ℝ) + 1)) * y := by
    apply h.trans
    rw [mul_add, mul_one, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
  rcases le_total (2*n) s with h | h
  · have hl : geom n (2*n) ≤ Real.exp (u * (↑(s - 2*n : ℕ) : ℝ)) * geom n s := by
      induction s, h using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        have hi' : 2 * (n : ℝ) ≤ i := by exact_mod_cast hi
        have hh : |(i : ℝ) - 2 * n| ≤ D * Real.sqrt n := by
          have h := abs_le.mp hs
          push_cast at h
          rw [abs_le]; constructor <;> linarith
        rw [Nat.succ_sub hi, Nat.cast_succ]
        exact hstep (adjacent hn hr hh).1 (ih hh)
    apply hl.trans
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ (geom_nonneg _ _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
    exact (abs_le.mp hs).2
  · have hl : geom n (2*n) ≤ Real.exp (u * (↑(2*n - s : ℕ) : ℝ)) * geom n s := by
      refine Nat.decreasingInduction' (P := fun i => geom n (2*n) ≤
        Real.exp (u * (↑(2*n - i : ℕ) : ℝ)) * geom n i) ?_ h (by simp)
      intro i hi hsi ih
      have hi' : (i : ℝ) ≤ 2 * n := by exact_mod_cast hi.le
      have hs' : (s : ℝ) ≤ i := by exact_mod_cast hsi
      have hh : |(i : ℝ) - 2 * n| ≤ D * Real.sqrt n := by
        have h := abs_le.mp hs
        rw [abs_le]; constructor <;> linarith
      rw [show 2*n-i = (2*n-(i+1))+1 by omega, Nat.cast_add, Nat.cast_one]
      exact hstep (adjacent hn hr hh).2 ih
    apply hl.trans
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ (geom_nonneg _ _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [R]
    linarith [(abs_le.mp hs).1]

private theorem central_weight (algebra : WordLaws) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 2060 * Real.sqrt n * geom n (2*n) := by
  let R := Real.sqrt n
  let v := 256 * R
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by simpa using hp)
  have hv : 256 ≤ v := by dsimp [v]; linarith
  have hv' : 0 ≤ v := by linarith
  have hmin : 256 ≤ min (v ^ 2 / n) v := by
    apply le_min _ hv
    rw [le_div_iff₀ hnp]
    dsimp [v, R]
    rw [mul_pow, Real.sq_sqrt hnp.le]
    linarith
  have he : 2 * Real.exp (-(1/32) * min (v ^ 2 / n) v) ≤ 1/4 := by
    have h := Real.exp_le_exp.mpr (show -(1/32) * min (v ^ 2 / n) v ≤ -8 by linarith)
    rw [Real.exp_neg] at h
    have h8 := Real.add_one_le_exp 8
    have h' : (Real.exp 8)⁻¹ ≤ 1/9 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨L, hL⟩ := geom_full n (1/4) (by norm_num)
  let p : ℕ → Prop := fun i => v ≤ |(i : ℝ) - 2 * n|
  classical
  let S := (Finset.range L).filter fun i => ¬ p i
  have hm : 1 / 2 ≤ ∑ i ∈ S, geom n i := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range L) p (geom n)
    have hb : (∑ i ∈ (Finset.range L).filter p, geom n i) ≤ 1/4 :=
      (geom_tail n hn v hv' L).trans he
    unfold S
    linarith only [h, hb, hL]
  let a := ⌈v⌉₊
  have hc : S.card ≤ 2 * a + 1 := by
    have sub : S ⊆ Finset.Icc (2*n-a) (2*n+a) := by
      intro i hi
      have hh : |(i : ℝ) - 2 * n| ≤ a :=
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le.trans (Nat.le_ceil v)
      have h₁ : 2*n ≤ i + a := by
        exact_mod_cast (show 2 * (n : ℝ) ≤ i + (a : ℝ) by linarith [abs_le.mp hh])
      have h₂ : i ≤ 2*n + a := by
        exact_mod_cast (show (i : ℝ) ≤ 2 * n + a by linarith [abs_le.mp hh])
      exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
    apply (Finset.card_le_card sub).trans
    rw [Nat.card_Icc]
    omega
  have hc' : (S.card : ℝ) ≤ 515 * R := by
    have ha : (a : ℝ) < 256 * R + 1 := Nat.ceil_lt_add_one hv'
    have hc₁ : (S.card : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hu := Finset.sum_le_sum (s := S) (fun i _ => geom_peak algebra hn i)
  rw [Finset.sum_const, nsmul_eq_mul] at hu
  have h₁ := mul_le_mul_of_nonneg_right hc' (geom_nonneg n (2*n))
  change 1 ≤ 2060 * R * geom n (2*n)
  linarith only [hu, hm, h₁]

theorem geom_upper (algebra : WordLaws) (n : ℕ) (hn : 1 ≤ n) (s : ℕ) :
    geom n s ≤ 4 * Real.exp ((1/2 + 2) * (1/2)) / Real.sqrt n := by
  let R := Real.sqrt n
  let E := Real.exp ((1/2 + 2) * (1/2))
  let a := ⌊1/2 * R⌋₊
  let S := Finset.Icc (2*n) (2*n + a)
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 ≤ R := Real.le_sqrt_of_sq_le (by simpa using hp)
  have hRp : 0 < R := by linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hcard : 1/2 * R ≤ S.card := by
    have he : S.card = a+1 := by dsimp [S]; rw [Nat.card_Icc]; omega
    rw [he, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hs : (∑ i ∈ S, geom n i) ≤ 1 := by
    refine le_trans ?_ (geom_le n (2*n+a+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => geom_nonneg _ _)
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have h (i : ℕ) (hi : i ∈ S) : geom n (2*n) ≤ E * geom n i := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    have hlo : 2 * (n : ℝ) ≤ i := by exact_mod_cast h₁
    have hhi : (i : ℝ) ≤ 2 * n + a := by exact_mod_cast h₂
    have ha : (a : ℝ) ≤ 1/2 * R := Nat.floor_le (by positivity)
    apply geom_compare hn (by change 2 * (1/2) ≤ R; linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - 2 * n)]
    change (i : ℝ) - 2 * n ≤ 1/2 * R
    linarith
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hbound := (mul_le_mul_of_nonneg_right hcard (geom_nonneg n (2*n))).trans
    (hsum.trans (mul_le_mul_of_nonneg_left hs hE))
  apply (geom_peak algebra hn s).trans
  change 2 * geom n (2*n) ≤ 4 * E / R
  rw [le_div_iff₀ hRp]
  linarith

theorem geometric_estimates (algebra : WordLaws) : GeomBounds := by
  refine ⟨geom_le, geom_full, ⟨2, 1/32, by norm_num, by norm_num, geom_tail⟩,
    ⟨_, by positivity, geom_upper algebra⟩, ?_⟩
  intro D hD
  obtain ⟨k, hk⟩ := exists_nat_gt ((2*D)^2)
  let E := Real.exp ((D+2)*D)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨1 / (2060 * E), by positivity, k+1, by omega, ?_⟩
  intro n hn s hs
  have hn' : 1 ≤ n := by omega
  have hr : 2 * D ≤ Real.sqrt n := Real.le_sqrt_of_sq_le
    (hk.le.trans (by exact_mod_cast (show k ≤ n by omega)))
  have hl := central_weight algebra n hn'
  have he : geom n (2*n) ≤ E * geom n s := geom_compare hn' hr hs
  rw [div_div, div_le_iff₀ (by positivity)]
  exact hl.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring)))

/- 3. Conditional exit bound (11). Sections 7.2 to 7.5. -/

def prefixSum (w : List ℕ) (i : ℕ) : ℕ := steps (w.drop (w.length - i))

def center (n ξ x y : ℕ) : ℤ :=
  let q := 3 ^ (n - 2 * x)
  let a := ((ξ : ZMod q) * (2 : ZMod q)⁻¹ ^ y).val
  if 2 * a ≤ q then (a : ℤ) else (a : ℤ) - (q : ℤ)

def black (n ξ x y : ℕ) : Prop :=
  3 ^ (n - 2 * x) < 1000 * (center n ξ x y).natAbs

def span (n p : ℕ) : ℕ :=
  let R := n / 2 - p
  R - R / 32

/- A fresh window starts at column p at height y. For two white
   neighbors the labels agree iff the first centered representative
   is the next one times the power of two for the height increment. -/
def obstacles (n ξ p y : ℕ) (w : List ℕ) : ℕ := by
  classical
  let Y := fun i : ℕ => y + prefixSum w (2 * i)
  let B := fun i : ℕ => black n ξ (p + i) (Y i)
  let a := fun i : ℕ => center n ξ (p + i) (Y i)
  exact ((Finset.range (span n p)).filter B).card +
    ((Finset.range (span n p - 1)).filter fun i =>
      ¬ B i ∧ ¬ B (i+1) ∧ a i ≠ 2 ^ (Y (i+1) - Y i) * a (i+1)).card

def ExitEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ ξ : ℕ, ¬ 3 ∣ ξ → ∀ p : ℕ, δ * n ≤ ((n / 2 - p : ℕ) : ℝ) →
    ∀ y L : ℕ,
      (∑ s ∈ Finset.range L, mass (2 * span n p) s fun w =>
        (obstacles n ξ p y w : ℝ) ≤ Real.log n / (100 * Real.log (2 ^ 24))) ≤
          (n : ℝ) ^ (-(1 / 40 : ℝ))

/- In one block of size d, let l be the size d/H of a child.
   The exact one-sided inequalities of (14) matter for the four. -/
private theorem spaced_card (K : ℕ) (S : Finset ℤ) (A B d r : ℤ)
    (bounds : ∀ x ∈ S, A ≤ r * x ∧ r * x < B)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x < y → r * x + d ≤ r * y)
    (size : B - A ≤ K * d) : S.card ≤ K := by
  induction K generalizing S A with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h1, h2⟩ := bounds _ hx
      norm_num at size
      omega
    simp [he]
  | succ K ih =>
    by_cases h : S.Nonempty
    · let m := S.min' h
      have hm : m ∈ S := S.min'_mem h
      have hl : ∀ x ∈ S.erase m, A+d ≤ r*x ∧ r*x < B := by
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
        have hmx : m < x := lt_of_le_of_ne (S.min'_le x hx) hne.symm
        exact ⟨(add_le_add_left (bounds m hm).1 d).trans (gap _ hm _ hx hmx),
          (bounds x hx).2⟩
      have hs : B - (A + d) ≤ K * d := by
        rw [Nat.cast_succ, add_mul, one_mul] at size
        omega
      have hcard := ih (S.erase m) (A+d) hl (fun x hx y hy =>
        gap x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2) hs
      rw [Finset.card_erase_of_mem hm] at hcard
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem six_columns (A d l : ℤ) (hl : 15 * l ≤ d) (S : Finset ℤ)
    (bounds : ∀ x ∈ S, ∃ j : ℤ, A ≤ j ∧ j < A+d ∧ j-2*l < x ∧ x ≤ j+l)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x < y → d < 5 * (y-x)) : S.card ≤ 6 := by
  apply spaced_card 6 S (5 * (A - 2*l)) (5 * (A+d+l)) d 5
  · intro x hx
    obtain ⟨j, h1, h2, h3, h4⟩ := bounds x hx
    omega
  · intro x hx y hy hxy
    have := gap x hx y hy hxy
    omega
  · norm_num
    omega

theorem four_children (x l : ℤ) (S : Finset ℤ)
    (bounds : ∀ a ∈ S, ∃ j : ℤ, a ≤ j ∧ j < a+l ∧ j-2*l < x ∧ x ≤ j+l)
    (gap : ∀ a ∈ S, ∀ b ∈ S, a < b → a+l ≤ b) : S.card ≤ 4 := by
  apply spaced_card 4 S (x - 2*l) (x + 2*l) l 1
  · intro a ha
    obtain ⟨j, h1, h2, h3, h4⟩ := bounds a ha
    omega
  · simpa using gap
  · norm_num
    omega

/- Arithmetic on a row. Keep the powers of two integral, and reduce
   at a later column only when comparing representatives. -/
private def crQ (n x : ℕ) := 3 ^ (n - 2*x)

private def crRep (n ξ x t : ℕ) (a : ℤ) : Prop :=
  (a : ZMod (crQ n x)) * 2 ^ t = (ξ : ZMod (crQ n x))

private theorem crUnit (n x : ℕ) : IsUnit (2 : ZMod (crQ n x)) := by
  have h := (ZMod.isUnit_iff_coprime 2 (crQ n x)).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right (n - 2*x))
  simpa using h

private theorem crCenter (n ξ x y : ℕ) : crRep n ξ x y (center n ξ x y) := by
  let : NeZero (crQ n x) := ⟨by unfold crQ; positivity⟩
  let a := (ξ : ZMod (crQ n x)) * 2⁻¹ ^ y
  have ha : (↑(center n ξ x y) : ZMod (crQ n x)) = a := by
    change (↑(if 2*a.val ≤ crQ n x then (a.val : ℤ)
      else (a.val : ℤ) - (crQ n x : ℤ)) : ZMod (crQ n x)) = a
    split <;> simp
  unfold crRep
  rw [ha]
  dsimp only [a]
  rw [mul_assoc, ← mul_pow, ZMod.inv_mul_of_unit _ (crUnit n x), one_pow, mul_one]


private theorem crLater {n ξ x x' t : ℕ} {a : ℤ} (h : crRep n ξ x t a)
    (hxx : x ≤ x') : crRep n ξ x' t a := by
  have hd : crQ n x' ∣ crQ n x := pow_dvd_pow _ (by omega : n - 2*x' ≤ n - 2*x)
  unfold crRep at *
  simpa only [map_mul, map_intCast, map_natCast, map_pow, map_ofNat] using congrArg (ZMod.castHom hd (ZMod (crQ n x'))) h

private theorem crShift {n ξ x t v : ℕ} {a : ℤ} :
    crRep n ξ x t ((2:ℤ)^v * a) ↔ crRep n ξ x (t+v) a := by
  unfold crRep
  push_cast
  rw [pow_add]
  rw [mul_comm (2^v), mul_assoc, mul_comm (2^v)]

private theorem crUnique {n ξ x t : ℕ} {a b : ℤ} (ha : crRep n ξ x t a)
    (hb : crRep n ξ x t b) (sa : 1000*a.natAbs ≤ crQ n x)
    (sb : 1000*b.natAbs ≤ crQ n x) : a = b := by
  have h : (a : ZMod (crQ n x)) = (b : ZMod (crQ n x)) :=
    ((crUnit n x).pow t).mul_left_inj.mp (ha.trans hb.symm)
  have hd := ((ZMod.intCast_eq_intCast_iff _ _ _).mp h).dvd
  by_contra hn
  have he := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hn))
  have hp : 0 < crQ n x := by unfold crQ; positivity
  have := Int.natAbs_sub_le b a
  omega

private theorem crNonzero {n ξ x t : ℕ} {a : ℤ} (h : crRep n ξ x t a)
    (hx : 2*x < n) (hξ : ¬ 3 ∣ ξ) : a ≠ 0 := by
  intro hz
  subst a
  have h₀ : (ξ : ZMod (crQ n x)) = 0 := by simpa using h.symm
  have hd : 3 ∣ crQ n x := dvd_pow_self _ (by omega : n - 2*x ≠ 0)
  exact hξ (hd.trans ((ZMod.natCast_eq_zero_iff _ _).mp h₀))

private theorem crOdd (a : ℤ) (ha : a ≠ 0) :
    ∃ v : ℕ, ∃ u : ℤ, a = 2^v * u ∧ ¬ 2 ∣ u := by
  by_cases h : (2:ℤ) ∣ a
  · obtain ⟨b, hb⟩ := h
    have hn : b ≠ 0 := by intro hz; simp [hb, hz] at ha
    have hlt : b.natAbs < a.natAbs := by
      rw [hb, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by rfl]
      omega
    obtain ⟨v, u, he, hu⟩ := crOdd b hn
    exact ⟨v+1, u, by rw [hb, he, pow_succ', mul_assoc], hu⟩
  · exact ⟨0, a, by simp, h⟩
termination_by a.natAbs

private theorem crSize (v : ℕ) (a : ℤ) : ((2:ℤ)^v * a).natAbs = 2^v * a.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  rfl

private theorem crRatio {n x y : ℕ} (hxy : x ≤ y) (hy : 2*y ≤ n) :
    crQ n x = 3^(2*(y-x)) * crQ n y := by
  unfold crQ
  rw [← pow_add, show 2*(y-x)+(n-2*y) = n-2*x by omega]

private theorem crSlope {r v : ℕ} (h : 7*r ≤ 2*v) : 3^(2*r) ≤ (2:ℕ)^v := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (3^4)^r := by rw [← pow_mul, ← pow_mul, show 2*r*2 = 4*r by omega]
    _ ≤ (2^7)^r := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem crTop {v n p x : ℕ} {u : ℤ} (hu : ¬ 2 ∣ u)
    (h : 1000 * ((2:ℤ)^v * u).natAbs ≤ crQ n (p+x)) (hp : p ≤ n/2) :
    2*v ≤ 7*(n/2-p) + 4 := by
  have hu' : 1 ≤ u.natAbs := by
    have h₀ : u ≠ 0 := fun hz => hu (by simp [hz])
    omega
  rw [crSize] at h
  have hv : 2^v ≤ crQ n (p+x) := by
    have := Nat.mul_le_mul_left (2^v) hu'
    omega
  have hq : crQ n (p+x) ≤ 3^(2*(n/2-p)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega : n-2*(p+x) ≤ 2*(n/2-p)+1)
  apply (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp
  rw [mul_comm 2 v, pow_mul, pow_add]
  apply (Nat.pow_le_pow_left (hv.trans hq) 2).trans
  rw [pow_succ (3:ℕ), mul_pow, ← pow_mul, show 2*(n/2-p)*2 = 4*(n/2-p) by omega, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)

private theorem crRemain {n x y v : ℕ} {u : ℤ} (hxy : x ≤ y) (hy : 2*y ≤ n)
    (hs : 7*(y-x) ≤ 2*v) (hw : 1000*((2:ℤ)^v * u).natAbs ≤ crQ n x) :
    1000*u.natAbs ≤ crQ n y := by
  rw [crSize, crRatio hxy hy, mul_left_comm] at hw
  exact Nat.le_of_mul_le_mul_left (hw.trans (Nat.mul_le_mul_right _ (crSlope hs))) (by positivity)

/- At a good scale transfer the new representative to the common
   row t+d. Its pullback to t is even, whereas the old one is odd. -/
private def crGood (n ξ p t l j : ℕ) : Prop :=
  let x := p+(j+l)
  let d := 16777216*l
  2*x ≤ n ∧
  (∃ u : ℤ, crRep n ξ x t u ∧ ¬ 2 ∣ u ∧ 1000*u.natAbs ≤ crQ n x) ∧
  (∃ a : ℤ, crRep n ξ x (t+d) a ∧
    1000*((2:ℤ)^d * a).natAbs ≤ 2^(8*l) * crQ n x)

private theorem crShrink {n x y d l : ℕ} {a : ℤ}
    (hx : x ≤ y) (hy : 2*y ≤ n) (hd : 4*(y-x)+8*l ≤ d)
    (h : 1000*((2:ℤ)^d * a).natAbs ≤ 2^(8*l) * crQ n x) :
    1000*a.natAbs ≤ crQ n y := by
  have hp : 0 < (2:ℕ)^d := by positivity
  have hs : 2^(8*l) * 3^(2*(y-x)) ≤ 2^d := by
    apply (Nat.mul_le_mul_left _ (crSlope (r := y-x) (v := 4*(y-x)) (by omega))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [crSize, crRatio hx hy, ← mul_assoc (2^(8*l)), mul_left_comm 1000] at h
  exact Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ hs)) hp


/- If the two columns are close enough, uniqueness at the later
   column forces equality on the row t+d. If the gap is also at
   least 4*l, the later size bound pulls back to a small value
   at the earlier column on row t. Its parity contradicts uniqueness. -/
private theorem crSep {n ξ p t l i j : ℕ} (hl : 0 < l) (hi : crGood n ξ p t l i)
    (hj : crGood n ξ p t l j) (hij : i ≤ j) (hd : j-i ≤ 2097152*l) :
    j-i < 4*l := by
  obtain ⟨_, ⟨u, hru, hu, hsu⟩, a, hra, hsa⟩ := hi
  obtain ⟨hy, _, b, hrb, hsb⟩ := hj
  have hxy : p+(i+l) ≤ p+(j+l) := by omega
  have he : a = b := crUnique (crLater hra hxy) hrb
    (crShrink hxy hy (by omega) hsa) (crShrink le_rfl hy (by omega) hsb)
  subst b
  by_contra! h
  have hq : 2^(8*l) * crQ n (p+(j+l)) ≤ crQ n (p+(i+l)) := by
    rw [crRatio hxy hy]
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he' := crUnique hru (crShift.mpr hra) hsu (hsb.trans hq)
  exact hu (he'.symm ▸ dvd_mul_of_dvd_left
    (dvd_pow_self (2:ℤ) (by omega : 16777216*l ≠ 0)) a)

private def crScale (z k : ℕ) := z^27 * 16777216^k

private theorem crScale_succ (z k : ℕ) : crScale z (k+1) = 16777216 * crScale z k := by
  unfold crScale
  rw [pow_succ]
  ring

private theorem crScale_top (k : ℕ) : crScale (2^k) k = (2^k)^51 := by
  unfold crScale
  rw [show 16777216 = (2:ℕ)^24 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

/- At height k+1 of the tree use the interval [j+l,j+H*l) with
   l = crScale z k and H = 2^24. Using the second branch costs
   one obstacle. The next interval ends exactly where this one starts. -/
private def crTree (n ξ p t z j : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, B =>
    (crGood n ξ p t (crScale z k) j ∧ crTree n ξ p t z j k B) ∨
    (0 < B ∧ crTree n ξ p t z j k (B-1))

private def crDiam (S : Finset ℕ) (w : ℕ) : Prop := ∀ i ∈ S, ∀ j ∈ S, j < i+w

private theorem crSplit (w M K : ℕ) (S : Finset ℕ) (hs : crDiam S (K*w))
    (h : ∀ T ⊆ S, crDiam T w → T.card ≤ M) : S.card ≤ K*M := by
  induction K generalizing S with
  | zero =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := hs i hi i hi
      omega
    simp [he]
  | succ K ih =>
    by_cases hn : S.Nonempty
    · let i := S.min' hn
      have hi : i ∈ S := S.min'_mem hn
      let P := fun j => j < i+w
      have ha := h (S.filter P) (Finset.filter_subset _ _) (by
        intro x hx y hy
        have hx' : i ≤ x := S.min'_le x (Finset.mem_filter.mp hx).1
        have hy' : y < i+w := (Finset.mem_filter.mp hy).2
        omega)
      have hb := ih (S.filter fun j => ¬ P j) (by
        intro x hx y hy
        have hx' : ¬ x < i+w := (Finset.mem_filter.mp hx).2
        have hy' := hs i hi y (Finset.mem_filter.mp hy).1
        rw [Nat.succ_mul] at hy'
        omega) (fun T hT => h T (hT.trans (Finset.filter_subset _ _)))
      rw [Nat.succ_mul]
      have := Finset.card_filter_add_card_filter_not (s := S) P
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


private def crCap (z k B : ℕ) := 4*z^27 * 64^k * 16777216^B

/- A parent of width 4*H*l splits into 32 pieces of width H*l/8.
   Within each piece good candidates have diameter below 4*l by crSep.
   For the paid branch use all H children of width 4*l. -/
private theorem crCount {n ξ p t z : ℕ} (hz : 0 < z) (k B : ℕ) (S : Finset ℕ)
    (hs : crDiam S (4*crScale z k))
    (ht : ∀ j ∈ S, crTree n ξ p t z j k B) : S.card ≤ crCap z k B := by
  classical
  induction k generalizing B S with
  | zero =>
    by_cases hn : S.Nonempty
    · let i := S.min' hn
      have hsub : S ⊆ Finset.Ico i (i + 4*crScale z 0) := by
        intro j hj
        exact Finset.mem_Ico.mpr ⟨S.min'_le j hj, hs i (S.min'_mem hn) j hj⟩
      apply (Finset.card_le_card hsub).trans
      rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      simp only [crScale, crCap, pow_zero, mul_one]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  | succ k ih =>
    let l := crScale z k
    have hl : 0 < l := by unfold l crScale; positivity
    rw [crScale_succ] at hs
    let P := fun j => crGood n ξ p t l j ∧ crTree n ξ p t z j k B
    have h1 : (S.filter P).card ≤ 32 * crCap z k B := by
      apply crSplit (2097152*l)
      · intro i hi j hj
        have h := hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        dsimp only [l]
        omega
      intro T hT hw
      refine ih B T ?_ (fun j hj => (Finset.mem_filter.mp (hT hj)).2.2)
      intro i hi j hj
      rcases le_total i j with hij | hij
      · have h := hw i hi j hj
        have hh := crSep hl (Finset.mem_filter.mp (hT hi)).2.1
          (Finset.mem_filter.mp (hT hj)).2.1 hij (by omega)
        change j < i+4*l
        omega
      · change j < i+4*l
        omega
    have h2 : (S.filter fun j => ¬ P j).card ≤ crCap z k B := by
      have hbad (j) (hj : j ∈ S.filter fun j => ¬ P j) :
          0 < B ∧ crTree n ξ p t z j k (B-1) := by
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
        have hh := ht j hm
        rw [crTree] at hh
        exact hh.resolve_left hp
      cases B with
      | zero =>
        have he : (S.filter fun j => ¬ P j) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun j hj => (lt_irrefl 0) (hbad j hj).1
        simp [he]
      | succ B =>
        rw [show crCap z k (B+1) = 16777216 * crCap z k B by
          unfold crCap; rw [pow_succ]; ring]
        apply crSplit (4*crScale z k)
        · intro i hi j hj
          have h := hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          omega
        intro T hT hw
        exact ih B T hw fun j hj => (hbad j (hT hj)).2
    rw [show crCap z (k+1) B = 64 * crCap z k B by unfold crCap; rw [pow_succ]; ring]
    have := Finset.card_filter_add_card_filter_not (s := S) P
    omega

private theorem crCap_bound {k B : ℕ} (hB : 8*B ≤ k) :
    crCap (2^k) k B ≤ 4 * (2^k)^36 := by
  unfold crCap
  rw [show 16777216 = (2:ℕ)^24 by decide, show 64 = (2:ℕ)^6 by decide,
    mul_assoc 4, mul_assoc 4]
  apply Nat.mul_le_mul_left
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def crY (y : ℕ) (w : List ℕ) (i : ℕ) := y + prefixSum w (2*i)

private def crReg (N z : ℕ) (Y : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < N →
    Y i + 2*(j-i) ≤ Y j ∧ Y j ≤ Y i + 5*(j-i) + z^3 ∧
    Y i + 4*(j-i) ≤ Y j + z^51 ∧ Y j ≤ Y i + 4*(j-i) + z^51

private def crClear (S : Finset ℕ) (i j : ℕ) := ∀ x, i ≤ x → x < j → x ∉ S

private def crClean (n ξ p : ℕ) (Y : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b, a ≤ b → b < span n p → crClear S a (b+1) →
    1000*(center n ξ (p+a) (Y a)).natAbs ≤ crQ n (p+a) ∧
    center n ξ (p+a) (Y a) = 2^(Y b - Y a) * center n ξ (p+b) (Y b)

private theorem crObstacle {n ξ p y z : ℕ} {w : List ℕ}
    (hr : crReg (span n p) z (crY y w)) :
    ∃ S : Finset ℕ, S.card ≤ obstacles n ξ p y w ∧ crClean n ξ p (crY y w) S := by
  classical
  let Y := crY y w
  let B := fun i => black n ξ (p+i) (Y i)
  let A := fun i => center n ξ (p+i) (Y i)
  let X := (Finset.range (span n p)).filter B
  let F := (Finset.range (span n p - 1)).filter fun i =>
    ¬ B i ∧ ¬ B (i+1) ∧ A i ≠ 2^(Y (i+1) - Y i) * A (i+1)
  refine ⟨X ∪ F, Finset.card_union_le _ _, ?_⟩
  intro a b hab hb hc
  have hw (i) (h₁ : a ≤ i) (h₂ : i ≤ b) : ¬ B i := fun h =>
    hc i h₁ (by omega) (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), h⟩))
  refine ⟨le_of_not_gt (hw a le_rfl hab), ?_⟩
  change A a = 2^(Y b - Y a) * A b
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have he : A i = 2^(Y (i+1) - Y i) * A (i+1) := by
      by_contra h
      exact hc i hi (by omega) (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw i hi (by omega),
          hw (i+1) (by omega) le_rfl, h⟩))
    have h₁ : Y a + 2*(i-a) ≤ Y i := (hr a i hi (by omega)).1
    have h₂ : Y i + 2*(i+1-i) ≤ Y (i+1) := (hr i (i+1) (by omega) hb).1
    have ih' := ih (by omega) (fun x h h' => hc x h (by omega))
      (fun x h h' => hw x h (by omega))
    calc
      _ = 2^(Y i - Y a) * A i := ih'
      _ = _ := by rw [he, ← mul_assoc, ← pow_add,
        show Y i - Y a + (Y (i+1) - Y i) = Y (i+1) - Y a by omega]


private theorem crGrid {S : Finset ℕ} {z : ℕ} (hs : S.card < z) (b : ℕ) (hb : 0 < b) :
    ∃ r < z, crClear S (r*b) (r*b+b) := by
  by_contra! h
  have hsub : Finset.range z ⊆ S.image (· / b) := by
    intro r hr
    have hn := h r (Finset.mem_range.mp hr)
    unfold crClear at hn
    push Not at hn
    obtain ⟨x, hx, hx', hxS⟩ := hn
    refine Finset.mem_image.mpr ⟨x, hxS, le_antisymm (Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul hb).mpr ?_)) ((Nat.le_div_iff_mul_le hb).mpr hx)⟩
    rwa [Nat.succ_mul]
  have he := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at he
  omega

private theorem crTree_of_clean {n ξ p t z j : ℕ} (hz : 0 < z) (S : Finset ℕ)
    (k B : ℕ) (hB : (S.filter (· < j+crScale z k)).card ≤ B)
    (h : ∀ l : ℕ, z^27 ≤ l → 16777216*l ≤ crScale z k →
       crClear S (j+l) (j+16777216*l) → crGood n ξ p t l j) :
    crTree n ξ p t z j k B := by
  induction k generalizing B with
  | zero => trivial
  | succ k ih =>
    rw [crTree]
    rw [crScale_succ] at h hB
    let l := crScale z k
    have hl : 0 < l := by unfold l crScale; positivity
    have hl' : z^27 ≤ l := Nat.le_mul_of_pos_right _ (by positivity : 0 < (16777216:ℕ)^k)
    have hle : l ≤ 16777216*l := by omega
    have sub : S.filter (· < j+l) ⊆ S.filter (· < j+16777216*l) := by
      intro i hi
      obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hm, by omega⟩
    have hh := fun (a : ℕ) (ha : z^27 ≤ a) (hb : 16777216*a ≤ l) =>
      h a ha (hb.trans hle)
    by_cases hc : crClear S (j+l) (j+16777216*l)
    · exact Or.inl ⟨h l hl' le_rfl hc, ih B ((Finset.card_le_card sub).trans hB) hh⟩
    · unfold crClear at hc
      push Not at hc
      obtain ⟨x, h₁, h₂, hx⟩ := hc
      have he : (S.filter (· < j+l)).card < B := by
        apply lt_of_lt_of_le _ hB
        apply Finset.card_lt_card
        refine ⟨sub, fun hr => ?_⟩
        exact (not_lt_of_ge h₁) (Finset.mem_filter.mp (hr (Finset.mem_filter.mpr ⟨hx, h₂⟩))).2
      exact Or.inr ⟨by omega, ih (B-1) (by change (S.filter (· < j+l)).card ≤ B-1; omega) hh⟩


private theorem crNew {n ξ x t d y v : ℕ} {b : ℤ} (ht : t ≤ y) (hy : y ≤ v)
    (hv : t+d ≤ v) (he : center n ξ x y = 2^(v-y)*b) :
    ∃ a : ℤ, crRep n ξ x (t+d) a ∧
      2^d*a = 2^(y-t)*center n ξ x y := by
  let a := 2^(v-(t+d))*b
  have ha : 2^d*a = 2^(y-t)*center n ξ x y := by
    dsimp only [a]
    rw [he, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show d+(v-(t+d)) = y-t+(v-y) by omega]
  refine ⟨a, crShift.mp ?_, ha⟩
  rw [ha, crShift, Nat.add_sub_of_le ht]
  exact crCenter _ _ _ _

private theorem crGood_of_clear {n ξ p t j z l : ℕ} {Y : ℕ → ℕ} {S : Finset ℕ}
    (hr : crReg (span n p) z Y) (hs : crClean n ξ p Y S)
    (hlo : 1 ≤ j) (hhi : j + 16777216*l ≤ span n p)
    (ht : Y (j-1) ≤ t) (ht' : t < Y j) (hl : z^3 + 5 ≤ 3*l)
    (old : ∃ u : ℤ, crRep n ξ (p+(j+l)) t u ∧ ¬ 2 ∣ u ∧
      1000*u.natAbs ≤ crQ n (p+(j+l)))
    (hc : crClear S (j+l) (j+16777216*l)) :
    crGood n ξ p t l j := by
  let e := j+16777216*l-1
  have hx : j+l ≤ e := by dsimp [e]; omega
  have he : e < span n p := by dsimp [e]; omega
  have hj : j+l < span n p := by omega
  have hq : 2*(p+(j+l)) ≤ n := by dsimp [span] at hj; omega
  have hr₁ := (hr j (j+l) (by omega) hj).1
  have hr₂ := (hr (j-1) (j+l) (by omega) hj).2.1
  have hr₃ := (hr (j+l) e hx he).1
  have hr₄ := (hr j e (by omega) he).1
  have hy : t ≤ Y (j+l) := by omega
  have hv : t+16777216*l ≤ Y e := by dsimp [e] at *; omega
  obtain ⟨hw, heq⟩ := hs (j+l) e hx he (by rwa [show e+1 = j+16777216*l by dsimp [e]; omega])
  obtain ⟨a, ha, hmul⟩ := crNew hy (by omega : Y (j+l) ≤ Y e) hv heq
  refine ⟨hq, old, a, ha, ?_⟩
  rw [hmul, crSize, mul_left_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hw


/- The grid, crossing range and sufficient statistics for the cut. -/
private def crStart (z r : ℕ) := r * (2*z^94)

private def crCandidates (n ξ p z k B a v H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (span n p)).filter fun j =>
    a + z^94 ≤ j-1 ∧ 4*(j-a) ≤ v + 2*z^51 ∧ v ≤ 4*(j-a) + z^51 ∧
    crTree n ξ p (H+v) z j k B

private theorem crCandSize {n ξ p z k B a v H : ℕ} (hz : z = 2^k) (hB : 8*B ≤ k) :
    (crCandidates n ξ p z k B a v H).card ≤ 4*z^36 := by
  classical
  have hp : 0 < z := by rw [hz]; positivity
  have he : crScale z k = z^51 := by rw [hz, crScale_top]
  refine (crCount (n := n) (ξ := ξ) (p := p) (t := H+v) hp k B _ ?_ ?_).trans
    (by rw [hz]; exact crCap_bound hB)
  · intro i hi j hj
    unfold crCandidates at hi hj
    obtain ⟨_, hi, _, hi', _⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hj, hj', _⟩ := Finset.mem_filter.mp hj
    rw [he]
    have : 0 < z^51 := by positivity
    omega
  · intro j hj
    unfold crCandidates at hj
    exact (Finset.mem_filter.mp hj).2.2.2.2

private theorem crOddBound {a b : ℤ} {v w : ℕ} (ha : ¬ 2 ∣ a)
    (he : 2^v*a = 2^w*b) : w ≤ v := by
  by_contra! h
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr, pow_add, pow_succ, mul_assoc, mul_assoc] at he
  have hh := mul_left_cancel₀ (by positivity : (2:ℤ)^v ≠ 0) he
  exact ha ⟨_, hh⟩

private theorem crFind {n p a z v : ℕ} {Y : ℕ → ℕ}
    (hr : crReg (span n p) z Y) (hb : 10*z^51 ≤ z^94) (hz : 10 ≤ z^51)
    (ha : 32*(a+2*z^94) ≤ n/2-p)
    (hv : 2*v ≤ 7*(n/2-p)+4) (hw : Y (a+2*z^94-1) ≤ Y a+v) :
    ∃ j, a+2*z^94 ≤ j ∧ j+z^51 ≤ span n p ∧ Y (j-1) ≤ Y a+v ∧ Y a+v < Y j := by
  let m := span n p - z^51
  have hm : a+2*z^94 ≤ m := by dsimp [m, span]; omega
  have hm' : m < span n p := by dsimp [m, span] at *; omega
  have hex : ∃ j, a+2*z^94 ≤ j ∧ Y a+v < Y j := by
    refine ⟨m, hm, ?_⟩
    have h := (hr a m (by omega) hm').2.2.1
    dsimp only [m, span] at *
    omega
  let j := Nat.find hex
  obtain ⟨h₁, h₂⟩ := Nat.find_spec hex
  change a+2*z^94 ≤ j at h₁
  change Y a+v < Y j at h₂
  have hj : j ≤ m := by
    apply Nat.find_min'
    refine ⟨hm, ?_⟩
    have h := (hr a m (by omega) hm').2.2.1
    dsimp only [m, span] at *
    omega
  refine ⟨j, h₁, by dsimp only [m] at *; omega, ?_, h₂⟩
  rcases h₁.eq_or_lt with he | he
  · rwa [← he]
  · exact le_of_not_gt fun h => Nat.find_min hex (by change j-1 < j; omega)
      ⟨by omega, h⟩


private theorem crPower {z i j : ℕ} (hz : 10 ≤ z) (hij : i < j) :
    10*z^i ≤ z^j :=
  calc
    _ ≤ z*z^i := Nat.mul_le_mul_right _ hz
    _ = z^(i+1) := (pow_succ' _ _).symm
    _ ≤ z^j := Nat.pow_le_pow_right (by omega) hij

private theorem crReach {n ξ p z k B a v : ℕ} {Y : ℕ → ℕ} {S : Finset ℕ} {u : ℤ}
    (hz : 10 ≤ z) (hk : z = 2^k) (ha : 32*(a+2*z^94) ≤ n/2-p)
    (hr : crReg (span n p) z Y) (hs : crClean n ξ p Y S) (hB : S.card ≤ B)
    (hc : crClear S a (a+2*z^94))
    (hu : ¬ 2 ∣ u) (hu' : center n ξ (p+a) (Y a) = 2^v*u) :
    ∃ j ∈ crCandidates n ξ p z k B a v (Y a),
      Y (j-1) ≤ Y a+v ∧ Y a+v ≤ Y (j-1) + 2*z^3 := by
  classical
  have h₁ : 10 ≤ z^3 := by simpa using crPower hz (show 0 < 3 by decide)
  have h₂ := crPower hz (show 3 < 27 by decide)
  have h₃ := crPower hz (show 27 < 51 by decide)
  have h₄ := crPower hz (show 51 < 94 by decide)
  have h₅ : 10 ≤ z^51 := by omega
  obtain ⟨hw, he⟩ := hs a (a+2*z^94-1) (by omega) (by dsimp [span]; omega)
    (by rwa [show a+2*z^94-1+1 = a+2*z^94 by omega])
  rw [hu'] at hw he
  have hv := crTop hu hw (by omega)
  have hw' := crOddBound hu he
  obtain ⟨j, hj, hm, ht, ht'⟩ := crFind hr h₄ h₅ ha hv (by omega)
  have hj' : j < span n p := by omega
  have hr₁ := (hr a (j-1) (by omega) (by omega)).2.2.1
  have hr₂ := (hr a j (by omega) hj').2.2.2
  have hr₃ := (hr (j-1) j (by omega) hj').2.1
  refine ⟨j, ?_, ht, by omega⟩
  unfold crCandidates
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', by omega, by omega, by omega, ?_⟩
  apply crTree_of_clean (by omega) S k B ((Finset.card_filter_le _ _).trans hB)
  intro l hl hd hclear
  rw [show crScale z k = z^51 by rw [hk, crScale_top]] at hd
  refine crGood_of_clear hr hs (by omega) (by omega) ht ht' (by omega) ?_ hclear
  have hq : 2*(p+(j+l)) ≤ n := by dsimp [span] at hm; omega
  have hxy : p+a ≤ p+(j+l) := by omega
  have hu₀ := crCenter n ξ (p+a) (Y a)
  rw [hu', crShift] at hu₀
  exact ⟨u, crLater hu₀ hxy, hu, crRemain hxy hq (by omega) hw⟩


/- Finite subprobabilities. In splitting a word, enlarge the triangle
   of allowed totals to the product of the two initial segments. -/
private def crSupp (m L : ℕ) := (Finset.range L).biUnion (words m)

private def crTerm (E : List ℕ → Prop) (w : List ℕ) : ℝ := by
  classical
  exact if E w then weight (steps w) else 0

private def crP (m L : ℕ) (E : List ℕ → Prop) :=
  ∑ w ∈ crSupp m L, crTerm E w

private theorem crTerm_nn (E : List ℕ → Prop) (w : List ℕ) : 0 ≤ crTerm E w := by
  unfold crTerm
  split
  · exact weight_nonneg _
  · exact le_rfl

private theorem crMem (algebra : WordLaws) {w : List ℕ} {m L : ℕ} :
    w ∈ crSupp m L ↔ w.length = m ∧ steps w < L := by
  simp only [crSupp, Finset.mem_biUnion, Finset.mem_range, algebra.1]
  constructor
  · rintro ⟨s, hs, hw, he⟩
    exact ⟨hw, he.symm ▸ hs⟩
  · rintro ⟨hw, hs⟩
    exact ⟨_, hs, hw, rfl⟩

private theorem crRow (algebra : WordLaws) (m L : ℕ) (f : List ℕ → ℝ) :
    (∑ w ∈ crSupp m L, f w) = ∑ s ∈ Finset.range L, ∑ w ∈ words m s, f w := by
  apply Finset.sum_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro w hi hj
  exact hij (((algebra.1 _ _ _).mp hi).2.symm.trans ((algebra.1 _ _ _).mp hj).2)

private theorem crTotal (algebra : WordLaws) (tails : GeomBounds) (m L : ℕ) :
    (∑ w ∈ crSupp m L, weight (steps w)) ≤ 1 := by
  rw [crRow algebra]
  apply le_trans _ (tails.1 m L)
  apply Finset.sum_le_sum
  intro s hs
  have he : (∑ w ∈ words m s, weight (steps w)) =
      ∑ _w ∈ words m s, weight s := Finset.sum_congr rfl fun w hw => by
        rw [((algebra.1 _ _ _).mp hw).2]
  rw [he, Finset.sum_const, nsmul_eq_mul, geom]

private theorem crMass (algebra : WordLaws) (m L : ℕ) (E : List ℕ → Prop) :
    crP m L E = ∑ s ∈ Finset.range L, mass m s E := by
  classical
  rw [crP, crRow algebra]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold mass event crTerm
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _w ∈ (words m s).filter E, weight s := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((algebra.1 _ _ _).mp (Finset.mem_filter.mp hw).1).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem crLaw (algebra : WordLaws) (m L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    crP m L (fun w => P (steps w)) = ∑ s ∈ (Finset.range L).filter P, geom m s := by
  classical
  rw [crMass algebra, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  next hp =>
    have he : event m s (fun w => P (steps w)) = words m s := by
      ext w
      rw [event_mem]
      exact and_iff_left_of_imp fun hw => by rwa [((algebra.1 _ _ _).mp hw).2]
    rw [mass, he, geom]
  next hp =>
    have he : event m s (fun w => P (steps w)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, h⟩ := event_mem.mp hw
      rw [((algebra.1 _ _ _).mp hw).2] at h
      exact hp h
    simp [mass, he]

private theorem crUnion {α : Type} {m L : ℕ} {E : List ℕ → Prop}
    (S : Finset α) (F : α → List ℕ → Prop)
    (h : ∀ w ∈ crSupp m L, E w → ∃ i ∈ S, F i w)
    {C : ℝ} (hC : ∀ i ∈ S, crP m L (F i) ≤ C) :
    crP m L E ≤ (S.card : ℝ)*C := by
  classical
  calc
    _ ≤ ∑ w ∈ crSupp m L, ∑ i ∈ S, crTerm (F i) w := by
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases he : E w
      · obtain ⟨i, hi, hf⟩ := h w hw he
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => crTerm (F i) w)
          (fun i _ => crTerm_nn _ _) hi)
        simp [crTerm, he, hf]
      · simp only [crTerm, if_neg he]
        exact Finset.sum_nonneg fun i _ => crTerm_nn (F i) w
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa only [crP, Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hC)

private theorem crOr {m L : ℕ} {E P Q : List ℕ → Prop}
    (h : ∀ w ∈ crSupp m L, E w → P w ∨ Q w) :
    crP m L E ≤ crP m L P + crP m L Q := by
  classical
  unfold crP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w hw => ?_
  by_cases he : E w
  · rcases h w hw he with hp | hq
    · exact le_add_of_le_of_nonneg (by simp [crTerm, he, hp]) (crTerm_nn _ _)
    · exact le_add_of_nonneg_of_le (crTerm_nn _ _) (by simp [crTerm, he, hq])
  · rw [show crTerm E w = 0 by simp [crTerm, he]]
    exact add_nonneg (crTerm_nn _ _) (crTerm_nn _ _)


private theorem crAppend (algebra : WordLaws) {N n m : ℕ} (he : N = n + m)
    (L : ℕ) (E : List ℕ → Prop) : crP N L E ≤
      ∑ u ∈ crSupp n L, ∑ v ∈ crSupp m L, crTerm E (u ++ v) := by
  let f : List ℕ × List ℕ → List ℕ := fun q => q.1 ++ q.2
  let A := crSupp n L ×ˢ crSupp m L
  have hsub : crSupp N L ⊆ A.image f := by
    intro w hw
    obtain ⟨hl, hs⟩ := (crMem algebra).mp hw
    let u := w.take n
    let v := w.drop n
    have hw' : u ++ v = w := List.take_append_drop n w
    have hstep := (algebra.2.2.1 u v).1
    rw [hw'] at hstep
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
      ⟨(crMem algebra).mpr ⟨?_, by change steps u < L; omega⟩, (crMem algebra).mpr ⟨?_, by change steps v < L; omega⟩⟩, hw'⟩
    · change u.length = n
      rw [show u = w.take n by rfl, List.length_take]
      omega
    · change v.length = m
      rw [show v = w.drop n by rfl, List.length_drop]
      omega
  have hin : Set.InjOn f ↑A := by
    rintro ⟨u, v⟩ h₁ ⟨u', v'⟩ h₂ h
    have hu : u.length = n := ((crMem algebra).mp (Finset.mem_product.mp h₁).1).1
    have hu' : u'.length = n := ((crMem algebra).mp (Finset.mem_product.mp h₂).1).1
    change u ++ v = u' ++ v' at h
    have hh := congrArg (List.drop n) h
    rw [← hu, List.drop_left, hu, ← hu', List.drop_left] at hh
    subst v'
    exact Prod.ext (List.append_cancel_right h) rfl
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun w _ _ => crTerm_nn E w))
  rw [Finset.sum_image hin, Finset.sum_product]

private theorem crCond (algebra : WordLaws) (tails : GeomBounds)
    {N n m L : ℕ} (he : N = n + m) {E : List ℕ → Prop} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v ∈ crSupp m L, crP n L (fun u => E (u ++ v)) ≤ C) :
    crP N L E ≤ C := by
  classical
  apply (crAppend algebra he L E).trans
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_of_le_one_left hc (crTotal algebra tails m L))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (h v hv) (weight_nonneg _))
  rw [crP, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases hh : E (u ++ v)
  · simp only [crTerm, if_pos hh, (algebra.2.2.1 u v).1, weight, pow_add]
    rw [one_div_mul_one_div, mul_comm]
  · simp [crTerm, hh]

private theorem crPrefixBound (algebra : WordLaws) (tails : GeomBounds)
    {m L N : ℕ} (hm : m ≤ N) (P : ℕ → Prop) [DecidablePred P]
    {E : List ℕ → Prop} (h : ∀ u, u.length = N → E u → P (prefixSum u m)) :
    crP N L E ≤ ∑ s ∈ (Finset.range L).filter P, geom m s := by
  classical
  rw [← crLaw algebra]
  have hc : 0 ≤ crP m L (fun w => P (steps w)) :=
    Finset.sum_nonneg fun w _ => crTerm_nn _ _
  apply (crAppend algebra (Nat.sub_add_cancel hm).symm L E).trans
  apply le_trans _ (mul_le_of_le_one_left hc (crTotal algebra tails (N-m) L))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [crP, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  by_cases he : E (u ++ v)
  case neg =>
    rw [show crTerm E (u ++ v) = 0 by simp [crTerm, he]]
    exact mul_nonneg (weight_nonneg _) (crTerm_nn _ _)
  have hl : v.length = m := ((crMem algebra).mp hv).1
  have hu' := ((crMem algebra).mp hu).1
  have hp := h (u++v) (by rw [List.length_append]; omega) he
  rw [prefixSum, List.length_append, hl, Nat.add_sub_cancel, List.drop_left] at hp
  simp only [crTerm, if_pos he, if_pos hp, (algebra.2.2.1 u v).1, weight, pow_add,
    one_div_mul_one_div]
  exact le_rfl

private theorem crPrefixAdd (algebra : WordLaws) {i j : ℕ} (u v : List ℕ)
    (hv : v.length = i) (hij : i ≤ j) (hj : j ≤ u.length+i) :
    prefixSum (u++v) j = prefixSum u (j-i) + steps v := by
  rw [prefixSum, prefixSum, List.length_append, hv,
    show u.length+i-j = u.length-(j-i) by omega,
    List.drop_append_of_le_length (by omega), (algebra.2.2.1 _ _).1]

private theorem crPrefixPast {i : ℕ} (u v : List ℕ) (hv : v.length = i) :
    prefixSum (u++v) i = steps v := by
  rw [prefixSum, List.length_append, hv, Nat.add_sub_cancel, List.drop_left]

private theorem crBlock (algebra : WordLaws) (tails : GeomBounds) {i j N L : ℕ}
    (hi : i ≤ j) (hj : j ≤ N) (P : ℕ → Prop) [DecidablePred P]
    {E : List ℕ → Prop}
    (h : ∀ w, w.length = N → E w → P (prefixSum w j - prefixSum w i)) :
    crP N L E ≤ ∑ s ∈ (Finset.range L).filter P, geom (j-i) s := by
  apply crCond algebra tails (Nat.sub_add_cancel (hi.trans hj)).symm
    (Finset.sum_nonneg fun s _ => geom_nonneg _ _)
  intro v hv
  have hv' := ((crMem algebra).mp hv).1
  apply crPrefixBound algebra tails (by omega) P
  intro u hu he
  have hp := h (u++v) (by rw [List.length_append]; omega) he
  rwa [crPrefixPast u v hv', crPrefixAdd algebra u v hv' hi (by omega),
    Nat.add_sub_cancel] at hp

private theorem crIncr (algebra : WordLaws) {w : List ℕ} {i j : ℕ}
    (hi : i ≤ j) (hj : j ≤ w.length) :
    prefixSum w i + (j-i) ≤ prefixSum w j := by
  let u := w.take (w.length-i)
  let v := w.drop (w.length-i)
  have h : u ++ v = w := List.take_append_drop _ _
  have hv : v.length = i := by dsimp [v]; rw [List.length_drop]; omega
  have hu : u.length+i = w.length := by rw [← hv, ← List.length_append, h]
  have hlen (l : List ℕ) : l.length ≤ steps l := by
    induction l with
    | nil => simp [steps]
    | cons r l ih => rw [List.length_cons, steps]; omega
  have hs : j-i ≤ prefixSum u (j-i) := by
    have hh := hlen (u.drop (u.length-(j-i)))
    rw [List.length_drop] at hh
    unfold prefixSum
    omega
  rw [← h, crPrefixPast u v hv, crPrefixAdd algebra u v hv hi (by omega)]
  omega

private def crDev (z l : ℕ) := min (l+z^3) (z^51)

private theorem crDev_min {z l : ℕ} (hz : 10 ≤ z) (hl : 1 ≤ l) (hu : l ≤ z^98) :
    (z:ℝ)^2 ≤ min ((crDev z l:ℝ)^2 / (2*(l:ℝ))) (crDev z l : ℝ) := by
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
  have hz1 : (1:ℝ) ≤ z := by linarith
  have hall : (z:ℝ)^2 ≤ (z:ℝ)^3 := pow_le_pow_right₀ hz1 (by decide)
  have hl' : 0 < (l:ℝ) := by positivity
  unfold crDev
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    rcases le_total (l+z^3) (z^51) with h | h
    · rw [min_eq_left h]
      push_cast
      nlinarith only [sq_nonneg (l:ℝ), sq_nonneg ((z:ℝ)^3),
        mul_le_mul_of_nonneg_left hall hl'.le]
    · rw [min_eq_right h, Nat.cast_pow]
      have hu' : (l:ℝ) ≤ (z:ℝ)^98 := by exact_mod_cast hu
      calc
        _ ≤ (z:ℝ)^2 * ((z:ℝ)*(z:ℝ)^98) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hz' hu' hl'.le (by positivity)) (by positivity)
        _ = (z:ℝ)^101 := by ring
        _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hz1 (by decide)
  · rw [Nat.cast_min, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    exact le_min (by linarith) (pow_le_pow_right₀ hz1 (by decide))

private theorem crCost {C c z u : ℝ} (hz : 0 < z) (hC : C ≤ z) (hc : 0 < c)
    (hcz : 210 ≤ c*z) (hu : z^2 ≤ u) :
    C * Real.exp (-c * u) ≤ 1 / z^209 := by
  have he : z^210 ≤ Real.exp (c*u) := by
    calc
      _ ≤ (Real.exp z)^210 := pow_le_pow_left₀ hz.le
        (by linarith [Real.add_one_le_exp z]) _
      _ = Real.exp ((210:ℕ)*z) := (Real.exp_nat_mul z 210).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hcz hz.le,
          mul_le_mul_of_nonneg_left hu hc.le]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ z^209)).trans
    (by rw [← pow_succ']; exact he)

private def crBad (z : ℕ) (q : ℕ × ℕ) (w : List ℕ) : Prop :=
  (crDev z (q.2-q.1) : ℝ) ≤
    |((prefixSum w (2*q.2) - prefixSum w (2*q.1) : ℕ) : ℝ) - 2 * (↑(2*(q.2-q.1) : ℕ) : ℝ)|

private theorem crRegular (algebra : WordLaws) {N z y : ℕ} (w : List ℕ)
    (hw : w.length = 2*N)
    (h : ∀ i j, i < j → j < N → ¬ crBad z (i,j) w) : crReg N z (crY y w) := by
  intro i j hi hj
  rcases hi.eq_or_lt with he | he
  · subst j
    simp
  have hl := crIncr algebra (w := w) (i := 2*i) (j := 2*j) (by omega) (by omega)
  have h' := h i j he hj
  change ¬ (crDev z (j-i) : ℝ) ≤
    |((prefixSum w (2*j) - prefixSum w (2*i) : ℕ) : ℝ) - 2 * (↑(2*(j-i) : ℕ) : ℝ)| at h'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge h')
  have h₃ : 2*(2*(j-i)) ≤ prefixSum w (2*j) - prefixSum w (2*i) + crDev z (j-i) := by
    exact_mod_cast (show 2 * (↑(2*(j-i) : ℕ) : ℝ) ≤
      ((prefixSum w (2*j) - prefixSum w (2*i) : ℕ) : ℝ) + crDev z (j-i) by linarith)
  have h₄ : prefixSum w (2*j) - prefixSum w (2*i) ≤ 2*(2*(j-i)) + crDev z (j-i) := by
    exact_mod_cast (show ((prefixSum w (2*j) - prefixSum w (2*i) : ℕ) : ℝ) ≤
      2 * (↑(2*(j-i) : ℕ) : ℝ) + crDev z (j-i) by linarith)
  unfold crDev at h₃ h₄
  unfold crY
  omega


private theorem crExcept (algebra : WordLaws) (tails : GeomBounds)
    {C c : ℝ} (hc : 0 < c)
    (htail : ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, 0 ≤ v → ∀ L : ℕ,
      (∑ s ∈ (Finset.range L).filter (fun s : ℕ => v ≤ |(s : ℝ) - 2 * m|), geom m s) ≤
        C * Real.exp (-c * min (v ^ 2 / m) v))
    {N z : ℕ} (hz : 10 ≤ z) (hC : C ≤ z) (hcz : 210 ≤ c*z)
    (hN : N ≤ z^98) (y L : ℕ) :
    crP (2*N) L (fun w => ¬ crReg N z (crY y w)) ≤
      (z:ℝ)^196 * (1 / (z:ℝ)^209) := by
  let T := (Finset.range N ×ˢ Finset.range N).filter fun q => q.1 < q.2
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have ht : T.card ≤ z^196 := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_product, Finset.card_range, show z^196 = z^98*z^98 by rw [← pow_add]]
    exact Nat.mul_le_mul hN hN
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (z:ℝ)^196 by
    exact_mod_cast ht) (by positivity : 0 ≤ 1 / (z:ℝ)^209))
  apply crUnion T (crBad z)
  · intro w hw he
    by_contra h
    apply he
    apply crRegular algebra w ((crMem algebra).mp hw).1
    intro i j hi hj hb
    exact h ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hi.trans hj), Finset.mem_range.mpr hj⟩, hi⟩, hb⟩
  · rintro ⟨i,j⟩ hq
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hq
    have hj : j < N := Finset.mem_range.mp (Finset.mem_product.mp hm).2
    change i < j at hi
    let v := (crDev z (j-i) : ℝ)
    apply (crBlock algebra tails (i := 2*i) (j := 2*j) (by omega) (by omega)
      (fun s => v ≤ |(s:ℝ) - 2*(↑(2*(j-i):ℕ):ℝ)|) (fun _ _ he => he)).trans
    rw [show 2*j-2*i = 2*(j-i) by omega]
    apply (htail _ (by omega) v (by dsimp [v]; positivity) L).trans
    apply crCost hz' hC hc hcz
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact crDev_min hz (by omega) (by omega)


private def crBand (z v : ℕ) := Finset.Icc (v-2*z^3) v

private theorem crPoint (algebra : WordLaws) (tails : GeomBounds)
    {D : ℝ} (hD : 0 < D)
    (hmax : ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ, geom m s ≤ D / Real.sqrt m)
    {z m N : ℕ} (hz : 10 ≤ z) (hd : D ≤ z) (hm : z^94 ≤ m) (hn : m ≤ N)
    (L v : ℕ) :
    crP N L (fun u => prefixSum u m ∈ crBand z v) ≤
      (3*(z:ℝ)^3) * ((z:ℝ)/(z:ℝ)^47) := by
  have hz' : 0 < z := by omega
  have hm' : 1 ≤ m := (show 0 < z^94 by positivity).trans_le hm
  have hr : (z:ℝ)^47 ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hm
  have ha : (crBand z v).card ≤ 3*z^3 := by
    rw [crBand, Nat.card_Icc]
    have : 0 < z^3 := by positivity
    omega
  apply (crPrefixBound algebra tails hn (fun s => s ∈ crBand z v)
    (fun _ _ he => he)).trans
  let T := (Finset.range L).filter fun s => s ∈ crBand z v
  have ht : T.card ≤ 3*z^3 :=
    (Finset.card_le_card (show T ⊆ crBand z v from fun i hi =>
      (Finset.mem_filter.mp hi).2)).trans ha
  calc
    _ ≤ ∑ _s ∈ T, ((z:ℝ)/(z:ℝ)^47) := by
      apply Finset.sum_le_sum
      intro s _
      exact (hmax m hm' s).trans ((div_le_div_of_nonneg_left hD.le
        (by positivity) hr).trans (div_le_div_of_nonneg_right hd (by positivity)))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

private def crRun (n ξ p z B y a : ℕ) (w : List ℕ) : Prop :=
  crReg (span n p) z (crY y w) ∧
    ∃ S : Finset ℕ, S.card ≤ B ∧ crClean n ξ p (crY y w) S ∧ crClear S a (a+2*z^94)


/- The cut fixes H before we choose v and the covering set J.
   After that cut the only test used for a given j is on the sum
   through j-1 of the fresh letters. -/
private theorem crHistory (algebra : WordLaws) (tails : GeomBounds)
    {D : ℝ} (hD : 0 < D)
    (hmax : ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ, geom m s ≤ D / Real.sqrt m)
    {n ξ p z k B a : ℕ} (hz : 10 ≤ z) (hk : z = 2^k) (hd : D ≤ z)
    (hB : 8*B ≤ k) (hξ : ¬ 3 ∣ ξ) (ha : 32*(a+2*z^94) ≤ n/2-p)
    (y L : ℕ) :
    crP (2*span n p) L (crRun n ξ p z B y a) ≤
      (4*(z:ℝ)^36) * ((3*(z:ℝ)^3) * ((z:ℝ)/(z:ℝ)^47)) := by
  classical
  have hp : 0 < z := by omega
  have hb : 0 < z^94 := by positivity
  have hx : 2*(p+a) < n := by omega
  have hcut : 2*a ≤ 2*span n p := by dsimp [span]; omega
  apply crCond algebra tails (Nat.sub_add_cancel hcut).symm (by positivity)
  intro w hw
  have hw' := ((crMem algebra).mp hw).1
  let H := y + steps w
  obtain ⟨v, c, hc, ho⟩ := crOdd _ (crNonzero (crCenter n ξ (p+a) H) hx hξ)
  let J := crCandidates n ξ p z k B a v H
  have hJ : J.card ≤ 4*z^36 := crCandSize hk hB
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (J.card:ℝ) ≤ 4*(z:ℝ)^36 by exact_mod_cast hJ)
    (by positivity : 0 ≤ 3*(z:ℝ)^3 * ((z:ℝ)/(z:ℝ)^47)))
  apply crUnion J (fun j u => prefixSum u (2*(j-1)-2*a) ∈ crBand z v)
  · intro u hu h
    obtain ⟨hr, S, hs, hc', hclear⟩ := h
    have hY : crY y (u++w) a = H := by rw [crY, crPrefixPast u w hw']
    obtain ⟨j, hj, ht, ht'⟩ := crReach hz hk ha hr hc' hs hclear ho (by rw [hY]; exact hc)
    rw [hY] at hj ht ht'
    refine ⟨j, hj, ?_⟩
    unfold crCandidates at hj
    obtain ⟨hm, h₁, _⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hm
    have hu' := ((crMem algebra).mp hu).1
    rw [crY, crPrefixAdd algebra u w hw' (by omega) (by omega)] at ht ht'
    dsimp only [H] at ht ht'
    rw [crBand, Finset.mem_Icc]
    omega
  · intro j hj
    unfold J crCandidates at hj
    obtain ⟨hm, h₁, _⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hm
    exact crPoint algebra tails hD hmax hz hd (by omega) (by omega) L v

/- z is dyadic. Keeping integer powers throughout makes the eventual
   choices of all radii and the number of scales simultaneous. -/
private theorem crLog {n k z r : ℕ} (hn : 1 ≤ n) (hu : n ≤ z^98) (hk : z = 2^k)
    (h : (r:ℝ) ≤ Real.log n / (100 * Real.log (2 ^ 24))) : r ≤ k/8 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (n:ℝ) ≤ ((2:ℝ)^k)^98 := by rw [hk] at hu; exact_mod_cast hu
  have hlog := Real.log_le_log hp hu'
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.log_pow] at h
  push_cast at hlog h
  have hr := (le_div_iff₀ (by positivity)).mp h
  have hb : 8*(r:ℝ) ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ h₂
    linarith only [hlog, hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h₂.le]
  have hb' : 8*r ≤ k := by exact_mod_cast hb
  omega

private theorem crLarge {δ C c D : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ k z : ℕ,
      z = 2^k ∧ 100 ≤ z ∧ z^96 ≤ n ∧ n ≤ z^98 ∧
      C ≤ z ∧ 210 ≤ c*z ∧ D ≤ z ∧ 64 ≤ δ*z := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (100:ℝ) C) (max (210/c) (max D (64/δ))))
  obtain ⟨hM₁,hM₂⟩ := max_lt_iff.mp hM
  obtain ⟨hM₁,hC⟩ := max_lt_iff.mp hM₁
  obtain ⟨hc',hM₃⟩ := max_lt_iff.mp hM₂
  obtain ⟨hD,hδ'⟩ := max_lt_iff.mp hM₃
  have hm : 100 < M := by exact_mod_cast hM₁
  refine ⟨2^(96*M), by change 0 < (2:ℕ)^(96*M); positivity, ?_⟩
  intro n hn
  let k := Nat.log 2 n / 96
  let z := 2^k
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h₁ : 96*M ≤ (Nat.log 2 n).succ :=
    (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (hn.trans hlog.le)
  have h₂ : M ≤ k+1 := by dsimp only [k]; omega
  have h₃ : k+1 ≤ z := Nat.lt_two_pow_self
  have h₄ : (M:ℝ) ≤ (z:ℝ) := by exact_mod_cast (h₂.trans h₃)
  have hl : z^96 ≤ n := by
    apply le_trans _ (Nat.pow_log_le_self 2 hp.ne')
    dsimp only [z]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have hu : n ≤ z^98 := by
    apply hlog.le.trans
    dsimp only [z]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    dsimp only [k] at *
    omega
  refine ⟨k, z, rfl, by omega, hl, hu, hC.le.trans h₄, ?_, hD.le.trans h₄, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hc'.le.trans h₄)
  · rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hδ'.le.trans h₄)


private theorem crBudget {n z : ℝ} (hn : 0 < n) (hz : 100 ≤ z) (hu : n ≤ z^98) :
    z^196 * (1/z^209) + z * (4*z^36 * (3*z^3 * (z/z^47))) ≤ n ^ (-(1 / 40 : ℝ)) := by
  have hp : 0 < z := by linarith
  have h1 : 1 ≤ z := by linarith
  have hv : n^(1/40:ℝ) ≤ z^3 := by
    have hu' : n ≤ z^(120:ℕ) := hu.trans (pow_le_pow_right₀ h1 (by decide))
    apply (Real.rpow_le_rpow hn.le hu' (by norm_num : 0 ≤ (1/40:ℝ))).trans
    rw [← Real.rpow_natCast_mul hp.le, show (↑(120:ℕ):ℝ)*(1/40) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have h3 : 13 ≤ z^3 := by
    have hl : z^1 ≤ z^3 := pow_le_pow_right₀ h1 (by decide)
    rw [pow_one] at hl
    linarith
  rw [Real.rpow_neg hn.le, ← one_div]
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) hv)
  calc
    _ = 1/z^13 + 12/z^6 := by field_simp; ring
    _ ≤ 1/z^6 + 12/z^6 := add_le_add_left
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))) _
    _ = 13/z^6 := by ring
    _ ≤ z^3/z^6 := div_le_div_of_nonneg_right h3 (by positivity)
    _ = _ := by field_simp

private theorem crRoom {n p z r : ℕ} {δ : ℝ} (hδ : 0 < δ) (hz : 64 ≤ δ*z)
    (hn : z^96 ≤ n) (hp : δ*n ≤ ((n/2-p:ℕ):ℝ)) (hr : r < z) :
    32*(crStart z r+2*z^94) ≤ n/2-p := by
  have h : 64*(z:ℝ)^95 ≤ ((n/2-p:ℕ):ℝ) := by
    calc
      _ ≤ δ*z*(z:ℝ)^95 := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = δ*(z:ℝ)^96 := by ring
      _ ≤ δ*n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hδ.le
      _ ≤ _ := hp
  have h' : 64*z^95 ≤ n/2-p := by exact_mod_cast h
  calc
    _ = 32*((r+1)*(2*z^94)) := by rw [crStart, Nat.succ_mul r]
    _ ≤ 32*(z*(2*z^94)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = 64*z^95 := by ring
    _ ≤ _ := h'

private theorem crRegularCost (algebra : WordLaws) (tails : GeomBounds)
    {D : ℝ} (hD : 0 < D)
    (hmax : ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ, geom m s ≤ D / Real.sqrt m)
    {n ξ p k z : ℕ} {δ : ℝ} (hδ : 0 < δ) (hzδ : 64 ≤ δ*z) (hn : 1 ≤ n)
    (hl : z^96 ≤ n) (hu : n ≤ z^98) (hp : δ*n ≤ ((n/2-p:ℕ):ℝ))
    (hz : 10 ≤ z) (hk : z = 2^k) (hd : D ≤ z) (hξ : ¬ 3 ∣ ξ) (y L : ℕ) :
    crP (2*span n p) L (fun w =>
      crReg (span n p) z (crY y w) ∧
      (obstacles n ξ p y w : ℝ) ≤ Real.log n / (100 * Real.log (2 ^ 24))) ≤
        (z:ℝ) * (4*(z:ℝ)^36 * (3*(z:ℝ)^3 * ((z:ℝ)/(z:ℝ)^47))) := by
  conv_rhs => lhs; rw [← Finset.card_range z]
  apply crUnion (Finset.range z) (fun r => crRun n ξ p z (k/8) y (crStart z r))
  · intro w _ h
    obtain ⟨S, hs, hc⟩ := crObstacle (n := n) (ξ := ξ) h.1
    have hb := hs.trans (crLog hn hu hk h.2)
    have hk' : k < z := by rw [hk]; exact Nat.lt_two_pow_self
    have hz' : 0 < z := by omega
    obtain ⟨r, hr, hclear⟩ := crGrid (by omega : S.card < z) (2*z^94) (by positivity)
    exact ⟨r, Finset.mem_range.mpr hr, h.1, S, hb, hc, hclear⟩
  · intro r hr
    exact crHistory algebra tails hD hmax hz hk hd (by omega) hξ
      (crRoom hδ hzδ hl hp (Finset.mem_range.mp hr)) y L

/- In (11) use regularity to cover candidate columns, then
   bound each candidate with fresh exponents given only the past. -/
theorem crossing_bound (algebra : WordLaws) (tails : GeomBounds) : ExitEstimate := by
  intro δ hδ
  obtain ⟨C, c, _, hc, htail⟩ := tails.2.2.1
  obtain ⟨D, hD, hmax⟩ := tails.2.2.2.1
  obtain ⟨n₀, hn₀, hlarge⟩ := crLarge (C := C) (D := D) hδ hc
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn ξ hξ p hp y L
  obtain ⟨k, z, hk, hz, hl, hu, hC, hcz, hd, hzδ⟩ := hlarge n hn
  have hn' := hn₀.trans hn
  have hz' : 10 ≤ z := by omega
  have hs : span n p ≤ z^98 := by dsimp [span]; omega
  rw [← crMass algebra]
  apply le_trans _ (crBudget (by exact_mod_cast hn' : (0:ℝ) < n)
    (by exact_mod_cast hz : (100:ℝ) ≤ z) (by exact_mod_cast hu))
  apply le_trans _ (add_le_add (crExcept algebra tails hc htail hz' hC hcz hs y L)
    (crRegularCost algebra tails hD hmax hδ hzδ hn' hl hu hp hz' hk hd hξ y L))
  apply crOr
  intro w _ hw
  by_cases hr : crReg (span n p) z (crY y w)
  · exact Or.inr ⟨hr, hw⟩
  · exact Or.inl hr

/- 4. Joint Fourier decay (F). Sections 7.1, 7.3 and 7.6. -/

def residue (n : ℕ) (w : List ℕ) : ZMod (3 ^ n) :=
  (num w : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ ^ steps w

def coeff (n ξ s : ℕ) : ℂ :=
  ∑ w ∈ words n s, (weight s : ℂ) * ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * residue n w)

def Decay : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ξ : ℕ, ¬ 3 ∣ ξ →
    ∀ L : ℕ, (∑ s ∈ Finset.range L, ‖coeff n ξ s‖) ≤ C / (n : ℝ) ^ D

/- Centered lifts and the two-term cancellation at a black vertex. -/
private theorem fd_inv (m y : ℕ) :
    (2 : ZMod (3 ^ m))⁻¹ ^ y * 2 ^ y = 1 := by
  have hu : IsUnit (2 : ZMod (3 ^ m)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr
      ((show Nat.Coprime 2 3 by decide).pow_right m)
  rw [← mul_pow, ZMod.inv_mul_of_unit _ hu, one_pow]

private theorem fd_lift (n ξ p y : ℕ) :
    (center n ξ p y : ZMod (3 ^ (n - 2*p))) * 2 ^ y = ξ := by
  have h : (center n ξ p y : ZMod (3 ^ (n - 2*p))) =
      ξ * (2 : ZMod (3 ^ (n - 2*p)))⁻¹ ^ y := by
    unfold center
    dsimp only
    split <;> simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self,
      sub_zero, ZMod.natCast_zmod_val]
  rw [h, mul_assoc, fd_inv, mul_one]

private theorem fd_small (n ξ p y : ℕ) :
    2 * (center n ξ p y).natAbs ≤ 3 ^ (n - 2*p) := by
  have h := ZMod.val_lt ((ξ : ZMod (3 ^ (n - 2*p))) * 2⁻¹ ^ y)
  unfold center
  dsimp only
  split <;> omega

private theorem fd_adj {n ξ p y x d : ℕ} (hx : p ≤ x) (hx' : x ≤ p+1)
    (hd : d ≤ 2) (hw : ¬black n ξ p y) (hv : ¬black n ξ x (y+d)) :
    center n ξ p y = 2 ^ d * center n ξ x (y+d) := by
  let m := n - 2*x
  have hdiv : 3 ^ m ∣ 3 ^ (n - 2*p) := pow_dvd_pow 3 (by dsimp [m]; omega)
  have h := congrArg (ZMod.castHom hdiv (ZMod (3 ^ m))) (fd_lift n ξ p y)
  simp only [map_mul, map_pow, map_ofNat, map_intCast, map_natCast] at h
  have h' : ((center n ξ p y - 2 ^ d * center n ξ x (y+d) : ℤ) : ZMod (3 ^ m)) = 0 := by
    have he : ((center n ξ p y - 2 ^ d * center n ξ x (y+d) : ℤ) : ZMod (3 ^ m))
        * 2 ^ y = 0 := by
      push_cast
      rw [sub_mul, h, mul_comm ((2 : ZMod (3 ^ m)) ^ d), mul_assoc,
        ← pow_add, Nat.add_comm d y, fd_lift, sub_self]
    rw [← mul_one (((center n ξ p y - 2 ^ d * center n ξ x (y+d) : ℤ) : ZMod (3 ^ m))),
      ← fd_inv m y, mul_comm _ ((2 : ZMod (3 ^ m)) ^ y), ← mul_assoc, he, zero_mul]
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h')
  rw [Int.natAbs_natCast]
  apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have hd' : (2 : ℤ).natAbs ^ d ≤ 4 := by interval_cases d <;> decide
  have hb : 3 ^ (n - 2*p) ≤ 9 * 3 ^ m := by
    rw [show 9 = (3 : ℕ) ^ 2 by rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
  have hh := Nat.mul_le_mul_right (center n ξ x (y+d)).natAbs hd'
  have hm : 0 < 3 ^ m := by positivity
  unfold black at hw hv
  dsimp [m] at *
  omega

private theorem fd_phase_lift {n p : ℕ} (hp : 2*p ≤ n) (ξ y : ℕ) :
    ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y) =
    Complex.exp (((2 * Real.pi * (center n ξ p y : ℝ) /
      (3 : ℝ) ^ (n - 2*p) : ℝ) : ℂ) * Complex.I) := by
  let a := center n ξ p y
  have h : ((3 ^ (n - 2*p) : ℕ) : ℤ) ∣ (a * 2 ^ y - ξ : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (a : ZMod (3 ^ (n - 2*p))) * 2 ^ y = ξ from fd_lift _ _ _ _, sub_self]
  have h' := mul_dvd_mul_left ((3 : ℤ) ^ (2*p)) h
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hp] at h'
  have h'' : (((3 : ℤ) ^ (2*p) * (a * 2 ^ y - ξ) : ℤ) : ZMod (3 ^ n)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h'
  push_cast at h''
  rw [mul_sub, sub_eq_zero] at h''
  have he : (ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y =
      (((3 : ℤ) ^ (2*p) * a : ℤ) : ZMod (3 ^ n)) := by
    rw [mul_comm (ξ : ZMod (3 ^ n)), ← h'', mul_assoc, mul_assoc,
      mul_comm ((2 : ZMod (3 ^ n)) ^ y), fd_inv]
    push_cast
    ring
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show (3 : ℂ) ^ n = 3 ^ (2*p) * 3 ^ (n - 2*p) by
    rw [← pow_add, Nat.add_sub_of_le hp]]
  dsimp [a]
  field_simp

private def fdR : ℝ := (3 + Real.cos (Real.pi / 500)) / 4

private theorem fdR_bounds : 0 < fdR ∧ fdR < 1 := by
  have hp := Real.pi_pos
  have h := Real.strictAntiOn_cos (show 0 ∈ Set.Icc 0 Real.pi from ⟨le_rfl, hp.le⟩)
    (show Real.pi / 500 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (by linarith)
  rw [Real.cos_zero] at h
  unfold fdR
  constructor <;> linarith [Real.neg_one_le_cos (Real.pi / 500)]

private theorem fd_black_norm {n ξ p y : ℕ} (hp : 2*p ≤ n) (hb : black n ξ p y) :
    ‖1 + ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y)‖ ≤ 2 * fdR := by
  let z := ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y)
  let a := center n ξ p y
  let q := (3 : ℝ) ^ (n - 2*p)
  have hq : 0 < q := by dsimp [q]; positivity
  have hpi := Real.pi_pos
  have ha : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h₁ : 2 * |(a : ℝ)| ≤ q := by
    rw [← ha]
    dsimp [q, a]
    exact_mod_cast fd_small n ξ p y
  have h₂ : q < 1000 * |(a : ℝ)| := by
    rw [← ha]
    dsimp [q, a]
    unfold black at hb
    exact_mod_cast hb
  have hr : z.re ≤ Real.cos (Real.pi / 500) := by
    dsimp [z]
    rw [fd_phase_lift hp, Complex.exp_ofReal_mul_I_re]
    change Real.cos (2 * Real.pi * (a : ℝ) / q) ≤ _
    rw [← Real.cos_abs, abs_div, abs_mul, abs_of_pos hq, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hq]
      nlinarith
    · rw [le_div_iff₀ hq]
      nlinarith
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ _
  have he : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    have h : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im] at h ⊢
    nlinarith
  change ‖1 + z‖ ≤ 2 * fdR
  unfold fdR
  nlinarith [sq_nonneg (‖1 + z‖ - 2)]

/- Split off the first m exponents in the paper, i.e. a list suffix. -/
private theorem fd_split {A : Type} [AddCommMonoid A] (m k s : ℕ) (f : List ℕ → A) :
    (∑ w ∈ words (m+k) s, f w) =
      ∑ d ∈ Finset.range (s+1), ∑ u ∈ words m d, ∑ v ∈ words k (s-d), f (v ++ u) := by
  classical
  let T := fun d => words m d ×ˢ words k (s-d)
  have h (d : ℕ) :
      (∑ u ∈ words m d, ∑ v ∈ words k (s-d), f (v ++ u)) =
        ∑ z ∈ T d, f (z.2 ++ z.1) :=
      (Finset.sum_product _ _ (fun z : List ℕ × List ℕ => f (z.2 ++ z.1))).symm
  simp_rw [h]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun z _ => z.2.2 ++ z.2.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, u, v⟩ hz
    simp only [Finset.mem_sigma, T, Finset.mem_product, Finset.mem_range, word_mem] at hz
    rw [word_mem, List.length_append, (word_append _ _).1]
    dsimp only
    omega
  · rintro ⟨d,u,v⟩ hz ⟨e,w,t⟩ ht he
    simp only [Finset.mem_sigma, T, Finset.mem_product, word_mem] at hz ht
    change v ++ u = t ++ w at he
    obtain ⟨rfl, rfl⟩ := List.append_inj he (show v.length = t.length by omega)
    have : d = e := by omega
    subst e
    rfl
  · intro w hw
    obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hw
    let v := w.take k
    let u := w.drop k
    have he : v ++ u = w := List.take_append_drop k w
    have hv : v.length = k := by simp [v, hl]
    have hu : u.length = m := by simp [u, hl]
    have hd := (word_append v u).1
    rw [he, hs] at hd
    refine ⟨⟨steps u, u, v⟩, ?_, he⟩
    simp only [Finset.mem_sigma, T, Finset.mem_product, Finset.mem_range, word_mem]
    exact ⟨by omega, ⟨hu, trivial⟩, hv, by omega⟩

/- A factor sees the current column and the two endpoint heights.
   k counts pairs, l counts available letters, and L cuts off the total.
   The convolution keeps the exact cutoff L-d for the remaining letters. -/
private abbrev FdK := ℕ → ℕ → ℕ → ℝ

private def fdPath (f : FdK) (k p y : ℕ) (w : List ℕ) : ℝ :=
  ∏ i ∈ Finset.range k,
    f (p+i) (y + prefixSum w (2*i)) (y + prefixSum w (2*(i+1)))

private def fdRow (f : FdK) (k p y l s : ℕ) : ℝ :=
  ∑ w ∈ words l s, weight s * fdPath f k p y w

private def fdAvg (f : FdK) (k p y l L : ℕ) : ℝ :=
  ∑ s ∈ Finset.range L, fdRow f k p y l s

private theorem fd_row_nn {f : FdK} (hf : ∀ p y z, 0 ≤ f p y z) (k p y l s : ℕ) :
    0 ≤ fdRow f k p y l s :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (weight_nonneg _) (Finset.prod_nonneg fun _ _ => hf _ _ _)

private theorem fd_path_cat {m : ℕ} {u : List ℕ} (hu : u.length = 2*m)
    (v : List ℕ) (f : FdK) (k p y : ℕ) :
    fdPath f (m+k) p y (v ++ u) =
      fdPath f m p y u * fdPath f k (p+m) (y + steps u) v := by
  have h₁ (i : ℕ) (hi : i ≤ m) : prefixSum (v ++ u) (2*i) = prefixSum u (2*i) := by
    unfold prefixSum
    rw [List.length_append, List.drop_append,
      List.drop_eq_nil_of_le (by omega : v.length ≤ v.length + u.length - 2*i),
      List.nil_append, show v.length + u.length - 2*i - v.length = u.length - 2*i by omega]
  have h₂ (i : ℕ) : prefixSum (v ++ u) (2*(m+i)) = steps u + prefixSum v (2*i) := by
    unfold prefixSum
    rw [List.length_append, show v.length + u.length - 2*(m+i) = v.length - 2*i by omega,
      List.drop_append_of_le_length (Nat.sub_le _ _), (word_append _ _).1, add_comm]
  unfold fdPath
  rw [Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [h₁ i (by omega), h₁ (i+1) (by omega)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_assoc m i 1, h₂, h₂, Nat.add_assoc, Nat.add_assoc y, Nat.add_assoc y]

private theorem fd_path_pair {u : List ℕ} {d : ℕ} (hu : u ∈ words 2 d)
    (f : FdK) (p y : ℕ) : fdPath f 1 p y u = f p y (y+d) := by
  obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hu
  have h : prefixSum u 0 = 0 := by simp [prefixSum, steps]
  have h' : prefixSum u 2 = d := by simp [prefixSum, hl, hs]
  simp [fdPath, h, h']

private theorem fd_row_cat (f : FdK) (m k p y l s : ℕ) :
    fdRow f (m+k) p y (2*m+l) s =
      ∑ d ∈ Finset.range (s+1), fdRow f m p y (2*m) d *
        fdRow f k (p+m) (y+d) l (s-d) := by
  unfold fdRow
  rw [fd_split]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hu
  rw [fd_path_cat hl, hs]
  have hw : weight s = weight d * weight (s-d) := by
    unfold weight
    rw [one_div, one_div, one_div, ← mul_inv, ← pow_add, Nat.add_sub_of_le hd']
  rw [hw]
  ring

private theorem fd_avg_cat (f : FdK) (m k p y l L : ℕ) :
    fdAvg f (m+k) p y (2*m+l) L =
      ∑ d ∈ Finset.range L, fdRow f m p y (2*m) d *
        fdAvg f k (p+m) (y+d) l (L-d) := by
  unfold fdAvg
  simp_rw [fd_row_cat f m k p y l, Finset.mul_sum]
  exact Finset.sum_range_diag_flip L
    (fun i s => fdRow f m p y (2*m) i * fdRow f k (p+m) (y+i) l s)

private theorem fd_avg_zero (tails : GeomBounds) (f : FdK) (p y l L : ℕ) :
    fdAvg f 0 p y l L ≤ 1 := by
  simpa [fdAvg, fdRow, fdPath, geom] using tails.1 l L

private theorem fd_row_pair (f : FdK) (p y d : ℕ) :
    fdRow f 1 p y 2 d = geom 2 d * f p y (y+d) := by
  unfold fdRow
  calc
    _ = ∑ _u ∈ words 2 d, weight d * f p y (y+d) :=
      Finset.sum_congr rfl (fun u hu => by rw [fd_path_pair hu])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, geom, mul_assoc]

private def fdGain (n ξ : ℕ) : FdK := by
  classical
  exact fun p y z => if black n ξ p y ∧ z = y+3 then fdR else 1

private theorem fd_gain_nn (n ξ p y z : ℕ) : 0 ≤ fdGain n ξ p y z := by
  unfold fdGain
  split
  · exact fdR_bounds.1.le
  · exact zero_le_one

private theorem fd_gain_le (n ξ p y z : ℕ) : fdGain n ξ p y z ≤ 1 := by
  unfold fdGain
  split
  · exact fdR_bounds.2.le
  · exact le_rfl

/- For the oscillatory sum y is the total already exposed. The
   corresponding color is tested at height y+2. -/
private def fdOsc (n ξ p y : ℕ) (w : List ℕ) : ℂ :=
  ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y * residue n w)

private def fdSum (n ξ p y l s : ℕ) : ℂ :=
  ∑ w ∈ words l s, (weight s : ℂ) * fdOsc n ξ p y w

private theorem fd_osc_cat (algebra : WordLaws) {u : List ℕ} {d : ℕ} (hu : u ∈ words 2 d)
    (n ξ p y : ℕ) (v : List ℕ) :
    fdOsc n ξ p y (v ++ u) = fdOsc n ξ p y u * fdOsc n ξ (p+1) (y+d) v := by
  obtain ⟨hl, hs⟩ := (algebra.1 _ _ _).mp hu
  unfold fdOsc residue
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [(algebra.2.2.1 v u).1, (algebra.2.2.1 v u).2, hl, hs]
  push_cast
  rw [pow_add _ (steps v), pow_add _ y, show 2 * (p+1) = 2*p + 2 by omega,
    pow_add (3 : ZMod (3 ^ n))]
  have he := fd_inv n (steps v)
  linear_combination
    ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y * (num u : ZMod (3 ^ n)) * 2⁻¹ ^ d) * he

private theorem fd_sum_cat (algebra : WordLaws) (n ξ p y l s : ℕ) :
    fdSum n ξ p y (2+l) s =
      ∑ d ∈ Finset.range (s+1), fdSum n ξ p y 2 d *
        fdSum n ξ (p+1) (y+d) l (s-d) := by
  unfold fdSum
  rw [fd_split]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [fd_osc_cat algebra hu]
  have hw : weight s = weight d * weight (s-d) := by
    unfold weight
    rw [one_div, one_div, one_div, ← mul_inv, ← pow_add, Nat.add_sub_of_le hd']
  rw [hw, Complex.ofReal_mul]
  ring

private theorem fd_sum_le (n ξ p y l s : ℕ) :
    ‖fdSum n ξ p y l s‖ ≤ geom l s := by
  apply (norm_sum_le _ _).trans
  simp [fdOsc, AddChar.norm_apply, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _),
    geom]

private theorem fd_pair_diff (n ξ p y : ℕ) :
    fdOsc n ξ p y [1,0] = fdOsc n ξ p y [0,1] *
      ZMod.stdAddChar ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ (y+2)) := by
  unfold fdOsc
  rw [← AddChar.map_add_eq_mul]
  congr 1
  have h₁ : residue n [1,0] = (7 : ZMod (3 ^ n)) * 2⁻¹ ^ 3 := by
    norm_num [residue, steps, num]
  have h₂ : residue n [0,1] = (5 : ZMod (3 ^ n)) * 2⁻¹ ^ 3 := by
    norm_num [residue, steps, num]
  rw [h₁, h₂, pow_add _ y]
  have he := fd_inv n 1
  simp only [pow_one] at he
  linear_combination ((ξ : ZMod (3 ^ n)) * 3 ^ (2*p) * 2⁻¹ ^ y * 2⁻¹ ^ 2) * he

private theorem fd_pair_le {n p : ℕ} (hp : 2*p ≤ n) (ξ y d : ℕ) :
    ‖fdSum n ξ p y 2 d‖ ≤ fdRow (fdGain n ξ) 1 p (y+2) 2 d := by
  rw [fd_row_pair]
  unfold fdGain
  split
  · next h =>
    obtain ⟨hb, he⟩ := h
    have : d = 3 := by omega
    subst d
    have hw : words 2 3 = {[0,1], [1,0]} := by decide
    unfold fdSum geom
    rw [hw, Finset.sum_pair (by decide : [0,1] ≠ [1,0]), fd_pair_diff,
      Finset.card_pair (by decide : [0,1] ≠ [1,0])]
    rw [← mul_add, show ∀ a b : ℂ, a + a*b = a*(1+b) from fun _ _ => by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _), show ‖fdOsc n ξ p y [0,1]‖ = 1 by
        exact AddChar.norm_apply _ _, one_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_assoc (weight 3)]
    exact mul_le_mul_of_nonneg_left (fd_black_norm hp hb) (weight_nonneg _)
  · simpa using fd_sum_le n ξ p y 2 d

private theorem fd_major (algebra : WordLaws) (n ξ k p y l s : ℕ) (hp : 2*(p+k) ≤ n) :
    ‖fdSum n ξ p y (2*k+l) s‖ ≤ fdRow (fdGain n ξ) k p (y+2) (2*k+l) s := by
  induction k generalizing p y s with
  | zero =>
    simpa [fdRow, fdPath, geom] using fd_sum_le n ξ p y l s
  | succ k ih =>
    rw [show 2*(k+1)+l = 2+(2*k+l) by omega, fd_sum_cat algebra,
      show k+1 = 1+k by omega, fd_row_cat (fdGain n ξ) 1 k p (y+2) (2*k+l)]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun d _ => ?_
    rw [norm_mul, show y+2+d = y+d+2 by omega]
    exact mul_le_mul (fd_pair_le (by omega : 2*p ≤ n) ξ y d)
      (ih (p+1) (y+d) (s-d) (by omega)) (norm_nonneg _) (fd_row_nn (fd_gain_nn n ξ) _ _ _ _ _)

private theorem fd_coeff (algebra : WordLaws) (n ξ L : ℕ) :
    (∑ s ∈ Finset.range L, ‖coeff n ξ s‖) ≤ fdAvg (fdGain n ξ) (n/2) 0 2 n L := by
  refine Finset.sum_le_sum fun s _ => ?_
  have h := fd_major algebra n ξ (n/2) 0 0 (n%2) s (by omega)
  rw [show 2*(n/2)+n%2 = n by omega] at h
  simpa [fdSum, fdOsc, coeff] using h

/- Simultaneous estimate for black points and changes. A black
   destination carries a discount of 3e. A change costs at most e. -/
private def fdE : ℝ := (1 - fdR) / 32
private def fdA : ℝ := 1 + fdE
private def fdC : ℝ := 1 - 3 * fdE

private theorem fd_eps : 0 < fdE ∧ fdE ≤ 1/32 := by
  unfold fdE
  constructor <;> linarith [fdR_bounds.1, fdR_bounds.2]

private theorem fd_base : 1 < fdA := by unfold fdA; linarith [fd_eps.1]
private theorem fd_base_pos : 0 < fdA := lt_trans zero_lt_one fd_base

private theorem fd_discount : 1/2 ≤ fdC ∧ fdC ≤ 1 := by
  unfold fdC
  constructor <;> linarith [fd_eps.1, fd_eps.2]

private theorem fd_pair_mass (d : ℕ) : geom 2 (d+1) = d * weight (d+1) := by
  rw [geom, words_count 1 d, Nat.choose_one_right]

private theorem fd_pair_cdf (d : ℕ) :
    (∑ i ∈ Finset.range (d+1), geom 2 i) = 1 - ((d : ℝ)+1) * weight d := by
  induction d with
  | zero => simp [geom, words, weight]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, fd_pair_mass, Nat.cast_succ]
    unfold weight
    rw [pow_succ]
    ring

private theorem fd_pair_tail (tails : GeomBounds) {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    (∑ i ∈ Finset.range k, geom 2 (j+1+i)) ≤ 3 * geom 2 j := by
  have h := tails.1 2 (j+1+k)
  rw [Finset.sum_range_add, fd_pair_cdf] at h
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have he : geom 2 j = ((j : ℝ) - 1) * weight j := by
    cases j with
    | zero => omega
    | succ j => rw [fd_pair_mass, Nat.cast_succ, add_sub_cancel_right]
  rw [he]
  linarith only [h, mul_le_mul_of_nonneg_right hj' (weight_nonneg j), weight_nonneg j]

/- At a white start take the first discounted destination j.
   All later terms together can spend at most its discount. -/
private theorem fd_white_sum (tails : GeomBounds) (g : ℕ → ℝ)
    (hi : ∀ d, g d ≤ fdA)
    (cost : ∀ d, 2 ≤ d → 1 < g d → ∃ j, 2 ≤ j ∧ j < d ∧ g j ≤ fdC)
    (L : ℕ) : (∑ d ∈ Finset.range L, geom 2 d * g d) ≤ 1 := by
  classical
  have before (m : ℕ) (h : ∀ i < m, 2 ≤ i → g i ≤ 1) :
      (∑ i ∈ Finset.range m, geom 2 i * g i) ≤ ∑ i ∈ Finset.range m, geom 2 i := by
    refine Finset.sum_le_sum fun i hh => ?_
    by_cases hi' : 2 ≤ i
    · exact mul_le_of_le_one_right (geom_nonneg _ _) (h i (Finset.mem_range.mp hh) hi')
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [geom, words]
  by_cases h : ∀ i < L, 2 ≤ i → g i ≤ 1
  · exact (before L h).trans (tails.1 _ _)
  push Not at h
  obtain ⟨d, hd, hd', hg⟩ := h
  have ex : ∃ j, 2 ≤ j ∧ j < L ∧ g j ≤ fdC := by
    obtain ⟨j, hj, hjd, hgj⟩ := cost d hd' hg
    exact ⟨j, hj, hjd.trans hd, hgj⟩
  let j := Nat.find ex
  obtain ⟨hj, hjL, hgj⟩ := Nat.find_spec ex
  change g j ≤ fdC at hgj
  have h₀ := before j (by
    intro i hij hi'
    by_contra! he
    obtain ⟨u, hu, hui, hgu⟩ := cost i hi' he
    exact Nat.find_min ex (hui.trans hij) ⟨hu, by omega, hgu⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ L from hjL)
  have ht : (∑ i ∈ Finset.range k, geom 2 (j+1+i) * g (j+1+i)) ≤
      (∑ i ∈ Finset.range k, geom 2 (j+1+i)) * fdA := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi _) (geom_nonneg _ _)
  have hb := tails.1 2 (j+1+k)
  rw [hk, Finset.sum_range_add, Finset.sum_range_succ]
  rw [Finset.sum_range_add, Finset.sum_range_succ] at hb
  have hc := mul_le_mul_of_nonneg_left hgj (geom_nonneg 2 j)
  have hf := mul_le_mul_of_nonneg_right (fd_pair_tail tails (j := j) hj k) fd_eps.1.le
  unfold fdC at hc
  unfold fdA at ht
  linarith only [h₀, hc, ht, hb, hf]

/- At a black start reserve the two splits of total 3. -/
private theorem fd_black_sum (tails : GeomBounds) (g : ℕ → ℝ) (hn : ∀ d, 0 ≤ g d)
    (hi : ∀ d, g d ≤ fdA) (h₃ : g 3 ≤ fdR * fdA)
    (L : ℕ) : (∑ d ∈ Finset.range L, geom 2 d * g d) ≤ fdC := by
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show L ≤ 3+1+L by omega))
    (fun d _ _ => mul_nonneg (geom_nonneg _ _) (hn d)))
  have aux (m r : ℕ) : (∑ i ∈ Finset.range m, geom 2 (r+i) * g (r+i)) ≤
      (∑ i ∈ Finset.range m, geom 2 (r+i)) * fdA := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi _) (geom_nonneg _ _)
  have h₀ := aux 3 0
  simp only [zero_add] at h₀
  have h₁ := aux L (3+1)
  have h₂ := mul_le_mul_of_nonneg_right (tails.1 2 (3+1+L)) fd_base_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (geom_nonneg 2 3)
  have he : geom 2 3 = 1/4 := by rw [fd_pair_mass 2]; norm_num [weight]
  rw [Finset.sum_range_add, Finset.sum_range_succ, he]
  rw [Finset.sum_range_add, Finset.sum_range_succ, he] at h₂
  rw [he] at h₄
  have hb : fdA - (1 - fdR) * fdA / 4 ≤ fdC := by
    have hh : 1 - fdR = 32 * fdE := by unfold fdE; ring
    rw [hh]
    unfold fdA fdC
    nlinarith [fd_eps.1]
  linarith only [hb, h₀, h₁, h₂, h₄]

private def fdChange (n ξ p y z : ℕ) : Prop :=
  ¬ black n ξ p y ∧ ¬ black n ξ (p+1) z ∧
    center n ξ p y ≠ 2 ^ (z-y) * center n ξ (p+1) z

private def fdCount (n ξ p y z : ℕ) : ℕ := by
  classical
  exact (if black n ξ p y then 1 else 0) + (if fdChange n ξ p y z then 1 else 0)

private def fdPay (n ξ : ℕ) : FdK :=
  fun p y z => fdGain n ξ p y z * fdA ^ fdCount n ξ p y z

private def fdPot (n ξ p y : ℕ) : ℝ := by
  classical
  exact if black n ξ p y then fdC else 1

private theorem fd_pay_nn (n ξ p y z : ℕ) : 0 ≤ fdPay n ξ p y z :=
  mul_nonneg (fd_gain_nn _ _ _ _ _) (pow_nonneg fd_base_pos.le _)

private theorem fd_pot (n ξ p y : ℕ) :
    1/2 ≤ fdPot n ξ p y ∧ fdPot n ξ p y ≤ 1 := by
  unfold fdPot
  split
  · exact fd_discount
  · norm_num

private theorem fd_white_chain {n ξ p y d : ℕ} (hw : ¬ black n ξ p y)
    (hd : 2 ≤ d) (hv : ∀ i, 2 ≤ i → i ≤ d → ¬ black n ξ (p+1) (y+i)) :
    center n ξ p y = 2 ^ d * center n ξ (p+1) (y+d) := by
  induction d, hd using Nat.le_induction with
  | base => exact fd_adj (by omega) (by omega) le_rfl hw (hv 2 le_rfl le_rfl)
  | succ d hd ih =>
    have h := fd_adj (p := p+1) (x := p+1) (d := 1) le_rfl (by omega)
      (by omega) (hv d hd (by omega)) (by rw [Nat.add_assoc]; exact hv _ (by omega) le_rfl)
    rw [ih (fun i hi hi' => hv i hi (by omega)), h, Nat.add_assoc y d, pow_one, pow_succ,
      mul_assoc]

private theorem fd_change_cost {n ξ p y d : ℕ} (hd : 2 ≤ d)
    (hc : fdChange n ξ p y (y+d)) :
    ∃ j, 2 ≤ j ∧ j < d ∧ black n ξ (p+1) (y+j) := by
  by_contra! h
  apply hc.2.2
  rw [Nat.add_sub_cancel_left]
  apply fd_white_chain hc.1 hd
  intro i hi hi'
  rcases hi'.eq_or_lt with rfl | h'
  · exact hc.2.1
  · exact h i hi h'

private theorem fd_transition (tails : GeomBounds) (n ξ p y L : ℕ) :
    (∑ d ∈ Finset.range L,
      geom 2 d * (fdPay n ξ p y (y+d) * fdPot n ξ (p+1) (y+d))) ≤ fdPot n ξ p y := by
  classical
  let g := fun d => fdPay n ξ p y (y+d) * fdPot n ξ (p+1) (y+d)
  have hle (d : ℕ) : g d ≤ fdPay n ξ p y (y+d) :=
    mul_le_of_le_one_right (fd_pay_nn _ _ _ _ _) (fd_pot _ _ _ _).2
  have hi (d : ℕ) : g d ≤ fdA := by
    apply (hle d).trans
    apply (mul_le_of_le_one_left (pow_nonneg fd_base_pos.le _) (fd_gain_le _ _ _ _ _)).trans
    unfold fdCount
    by_cases hb : black n ξ p y
    · have hc : ¬fdChange n ξ p y (y+d) := fun h => h.1 hb
      simp [hb, hc]
    · by_cases hc : fdChange n ξ p y (y+d)
      · simp [hb, hc]
      · simpa [hb, hc] using fd_base.le
  by_cases hb : black n ξ p y
  · have h₃ : g 3 ≤ fdR * fdA := by
      have hc : ¬fdChange n ξ p y (y+3) := fun h => h.1 hb
      exact (hle 3).trans (by simp [fdPay, fdCount, fdGain, hb, hc])
    have hn (d : ℕ) : 0 ≤ g d := mul_nonneg (fd_pay_nn _ _ _ _ _)
      (le_trans (by norm_num) (fd_pot _ _ _ _).1)
    rw [show fdPot n ξ p y = fdC by simp [fdPot, hb]]
    exact fd_black_sum tails g hn hi h₃ L
  · rw [show fdPot n ξ p y = 1 by simp [fdPot, hb]]
    refine fd_white_sum tails g hi ?_ L
    intro d hd he
    have hc : fdChange n ξ p y (y+d) := by
      by_contra h
      apply (not_le.mpr he)
      exact (hle d).trans (by simp [fdPay, fdCount, fdGain, hb, h])
    obtain ⟨j, hj, hjd, hjb⟩ := fd_change_cost hd hc
    have hn : ¬ fdChange n ξ p y (y+j) := fun h => h.2.1 hjb
    exact ⟨j, hj, hjd, by simp [g, fdPay, fdCount, fdGain, fdPot, hn, hb, hjb]⟩

private theorem fd_paid (tails : GeomBounds) (n ξ k p y L : ℕ) :
    fdAvg (fdPay n ξ) k p y (2*k) L ≤ 2 * fdPot n ξ p y := by
  induction k generalizing p y L with
  | zero =>
    apply (fd_avg_zero tails _ _ _ _ _).trans
    linarith [(fd_pot n ξ p y).1]
  | succ k ih =>
    rw [show 2*(k+1) = 2*1 + 2*k by omega, show k+1 = 1+k by omega,
      fd_avg_cat (fdPay n ξ) 1 k]
    apply le_trans _ (mul_le_mul_of_nonneg_left (fd_transition tails n ξ p y L)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    apply (mul_le_mul_of_nonneg_left (ih (p+1) (y+d) (L-d))
      (fd_row_nn (fd_pay_nn n ξ) 1 p y 2 d)).trans
    rw [fd_row_pair]
    exact le_of_eq (by ring)

/- Counting the outgoing edge even at the last vertex only increases
   the exponent. This permits one transition rule throughout. -/
private def fdTotal (n ξ p y : ℕ) (w : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range (span n p),
    fdCount n ξ (p+i) (y + prefixSum w (2*i)) (y + prefixSum w (2*(i+1)))

private theorem fd_total_ge (n ξ p y : ℕ) (w : List ℕ) :
    obstacles n ξ p y w ≤ fdTotal n ξ p y w := by
  classical
  unfold obstacles
  dsimp only
  rw [Finset.card_filter, Finset.card_filter]
  unfold fdTotal fdCount
  rw [Finset.sum_add_distrib]
  refine Nat.add_le_add le_rfl ?_
  apply le_trans _ (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.sub_le (span n p) 1)))
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [fdChange, Nat.add_assoc p i 1]
  split <;> exact le_rfl

private theorem fd_path_paid (n ξ p y : ℕ) (w : List ℕ) :
    fdPath (fdPay n ξ) (span n p) p y w =
      fdPath (fdGain n ξ) (span n p) p y w * fdA ^ fdTotal n ξ p y w := by
  unfold fdPath fdPay fdTotal
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem fd_path_bounds (n ξ k p y : ℕ) (w : List ℕ) :
    0 ≤ fdPath (fdGain n ξ) k p y w ∧ fdPath (fdGain n ξ) k p y w ≤ 1 := by
  exact ⟨Finset.prod_nonneg fun _ _ => fd_gain_nn _ _ _ _ _,
    Finset.prod_le_one (fun _ _ => fd_gain_nn _ _ _ _ _) fun _ _ => fd_gain_le _ _ _ _ _⟩

private def fdRate : ℝ := min (1/40) (Real.log fdA / (100 * Real.log (2 ^ 24)))
private def fdDrop (n : ℕ) : ℝ := Real.exp (-fdRate * Real.log n)

private theorem fd_rate_pos : 0 < fdRate :=
  lt_min (by norm_num) (div_pos (Real.log_pos fd_base)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num))))

private theorem fd_drop_pos (n : ℕ) : 0 < fdDrop n := Real.exp_pos _

private theorem fd_drop_ge {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ (-(1/40 : ℝ)) ≤ fdDrop n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), fdDrop, Real.exp_le_exp]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.log_nonneg h)

private theorem fd_high {n ξ p y : ℕ} (hn : 1 ≤ n) (w : List ℕ)
    (hw : Real.log n / (100 * Real.log (2 ^ 24)) < (obstacles n ξ p y w : ℝ)) :
    1 ≤ fdDrop n * fdA ^ fdTotal n ξ p y w := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : Real.log n / (100 * Real.log (2 ^ 24)) ≤ (fdTotal n ξ p y w : ℝ) :=
    hw.le.trans (by exact_mod_cast fd_total_ge n ξ p y w)
  have h₂ : fdRate * Real.log n ≤ (fdTotal n ξ p y w : ℝ) * Real.log fdA := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.log_nonneg h)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (Real.log_pos fd_base).le)
    exact le_of_eq (by ring)
  have he : fdA ^ fdTotal n ξ p y w =
      Real.exp ((fdTotal n ξ p y w : ℝ) * Real.log fdA) := by
    rw [Real.exp_nat_mul, Real.exp_log fd_base_pos]
  rw [fdDrop, he, ← Real.exp_add, Real.one_le_exp_iff]
  linarith

private theorem fd_row_window {n : ℕ} (hn : 1 ≤ n) (ξ p y s : ℕ) :
    fdRow (fdGain n ξ) (span n p) p y (2 * span n p) s ≤
      (mass (2 * span n p) s fun w =>
        (obstacles n ξ p y w : ℝ) ≤ Real.log n / (100 * Real.log (2 ^ 24))) +
      fdDrop n * fdRow (fdPay n ξ) (span n p) p y (2 * span n p) s := by
  classical
  let E := fun w => (obstacles n ξ p y w : ℝ) ≤ Real.log n / (100 * Real.log (2 ^ 24))
  have hm : mass (2 * span n p) s E =
      ∑ w ∈ words (2 * span n p) s, if E w then weight s else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  unfold fdRow
  rw [hm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨hg, hg'⟩ := fd_path_bounds n ξ (span n p) p y w
  have hw := weight_nonneg s
  split
  · apply (mul_le_of_le_one_right hw hg').trans
    exact le_add_of_nonneg_right (mul_nonneg (fd_drop_pos _).le (mul_nonneg hw
      (Finset.prod_nonneg fun _ _ => fd_pay_nn _ _ _ _ _)))
  · next he =>
    rw [zero_add, fd_path_paid]
    apply (le_mul_of_one_le_right (mul_nonneg hw hg) (fd_high hn w (lt_of_not_ge he))).trans
    exact le_of_eq (by ring)

private theorem fd_window (tails : GeomBounds) (crossing : ExitEstimate)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ξ : ℕ, ¬3 ∣ ξ → ∀ p : ℕ,
      δ * n ≤ ((n / 2 - p : ℕ) : ℝ) → ∀ y L : ℕ,
      fdAvg (fdGain n ξ) (span n p) p y (2 * span n p) L ≤ 3 * fdDrop n := by
  obtain ⟨N, hN, h⟩ := crossing δ hδ
  refine ⟨N, fun n hn ξ hξ p hp y L => ?_⟩
  have hn' := hN.trans hn
  have ha := (h n hn ξ hξ p hp y L).trans (fd_drop_ge hn')
  have hb := (fd_paid tails n ξ (span n p) p y L).trans
    (mul_le_of_le_one_right (by norm_num) (fd_pot _ _ _ _).2)
  apply (Finset.sum_le_sum (s := Finset.range L) (fun s _ => fd_row_window hn' ξ p y s)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (add_le_add ha (mul_le_mul_of_nonneg_left hb (fd_drop_pos n).le)).trans
  exact le_of_eq (by ring)

private theorem fd_avg_le (tails : GeomBounds) (n ξ k p y l L : ℕ) :
    fdAvg (fdGain n ξ) k p y l L ≤ 1 := by
  apply le_trans _ (tails.1 l L)
  refine Finset.sum_le_sum fun s _ => ?_
  calc
    fdRow (fdGain n ξ) k p y l s ≤ ∑ _w ∈ words l s, weight s :=
      Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (weight_nonneg _)
        (fd_path_bounds n ξ k p y w).2
    _ = geom l s := by rw [Finset.sum_const, nsmul_eq_mul, geom]

private theorem fd_factor (n ξ m k p y l L : ℕ) {c b : ℝ} (hb : 0 ≤ b)
    (h : fdAvg (fdGain n ξ) m p y (2*m) L ≤ c)
    (h' : ∀ z W, fdAvg (fdGain n ξ) k (p+m) z l W ≤ b) :
    fdAvg (fdGain n ξ) (m+k) p y (2*m+l) L ≤ c * b := by
  rw [fd_avg_cat]
  apply le_trans _ (mul_le_mul_of_nonneg_right h hb)
  unfold fdAvg
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h' _ _)
    (fd_row_nn (fd_gain_nn n ξ) _ _ _ _ _)

/- Spend an arbitrary fixed number of successive windows. The
   hypothesis on the remaining length is weakened by 64 each time. -/
private theorem fd_repeat (tails : GeomBounds) (crossing : ExitEstimate)
    (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ξ : ℕ, ¬3 ∣ ξ → ∀ p : ℕ,
      δ * n ≤ ((n / 2 - p : ℕ) : ℝ) → ∀ y l L : ℕ,
      fdAvg (fdGain n ξ) (n/2-p) p y (2*(n/2-p)+l) L ≤ (3 * fdDrop n) ^ j := by
  induction j generalizing δ with
  | zero =>
    refine ⟨0, fun n _ ξ _ p _ y l L => ?_⟩
    rw [pow_zero]
    exact fd_avg_le tails _ _ _ _ _ _ _
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih (δ/64) (by positivity)
    obtain ⟨M, hM⟩ := fd_window tails crossing δ hδ
    obtain ⟨B, hB⟩ := exists_nat_gt (64/δ)
    refine ⟨N+M+B, fun n hn ξ hξ p hp y l L => ?_⟩
    let m := span n p
    let k := n/2 - (p+m)
    have h₁ : n/2-p = m+k := by dsimp [k, m, span]; omega
    have h₂ : n/2-p ≤ 32*k + 32 := by dsimp [k, m, span]; omega
    have h₃ : ((n/2-p : ℕ) : ℝ) ≤ 32*(k : ℝ)+32 := by exact_mod_cast h₂
    have h₄ : (64 : ℝ) / δ ≤ n := hB.le.trans (by exact_mod_cast (show B ≤ n by omega))
    rw [div_le_iff₀ hδ] at h₄
    have hk : δ/64 * n ≤ (k : ℝ) := by linarith
    have hpos := fd_drop_pos n
    have h₅ : 2*(n/2-p)+l = 2*m + (2*k+l) := by omega
    rw [h₅, h₁, pow_succ']
    exact fd_factor n ξ m k p y (2*k+l) L (by positivity)
      (hM n (by omega) ξ hξ p hp y L)
      (fun z W => hN n (by omega) ξ hξ (p+m) hk z l W)

private theorem fd_power {n j D : ℕ} (hn : 1 ≤ n)
    (hj : (D : ℝ) ≤ j * fdRate) :
    (3 * fdDrop n) ^ j ≤ (3 : ℝ) ^ j / (n : ℝ) ^ D := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity), mul_pow, mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  have he : (n : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [fdDrop, ← Real.exp_nat_mul, he, ← Real.exp_add, Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hj (Real.log_nonneg h)]

/- Group the positive splits of each pair, then estimate the product
   by successively conditioning at the entrances to the windows. -/
theorem fourier_decay (algebra : WordLaws) (tails : GeomBounds)
    (crossing : ExitEstimate) : Decay := by
  intro D
  obtain ⟨j, hj⟩ := exists_nat_gt ((D : ℝ) / fdRate)
  rw [div_lt_iff₀ fd_rate_pos] at hj
  obtain ⟨N, hN⟩ := fd_repeat tails crossing j (1/4) (by norm_num)
  refine ⟨(3 : ℝ)^j + ((N : ℝ)+2)^D, by positivity, fun n hn ξ hξ L => ?_⟩
  apply (fd_coeff algebra n ξ L).trans
  by_cases h : N+2 ≤ n
  · have hp : (1/4 : ℝ) * n ≤ ((n/2 - 0 : ℕ) : ℝ) := by
      have hh : (n : ℝ) ≤ 4 * ((n/2 - 0 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 4 * (n/2 - 0) by omega)
      linarith
    have hb := hN n (by omega) ξ hξ 0 hp 2 (n%2) L
    rw [Nat.sub_zero, show 2*(n/2)+n%2 = n by omega] at hb
    exact hb.trans ((fd_power hn hj.le).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)))
  · apply (fd_avg_le tails _ _ _ _ _ _ _).trans
    rw [le_div_iff₀ (by positivity), one_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n ≤ N+2 by omega)) D

/- 5. Lift mixing (M) by a long prefix and Parseval. Section 6. -/

def hit (m : ℕ) (w : List ℕ) : Prop :=
  2 ^ steps w * m ≡ num w [MOD 3 ^ w.length]

def P (n m s : ℕ) : ℝ := 3 ^ n * mass n s (hit m)

theorem hit_residue {n : ℕ} {w : List ℕ} (hw : w.length = n) (m : ℕ) :
    hit m w ↔ residue n w = m := by
  have hu : IsUnit (2 : ZMod (3 ^ n)) := by
    have h := (ZMod.isUnit_iff_coprime 2 (3 ^ n)).mpr
      ((show Nat.Coprime 2 3 by decide).pow_right n)
    simpa using h
  have h1 : ((2 : ZMod (3 ^ n))⁻¹ ^ steps w) * 2 ^ steps w = 1 := by
    rw [← mul_pow, ZMod.inv_mul_of_unit _ hu, one_pow]
  unfold hit residue
  rw [hw, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  constructor
  · intro h
    rw [← h, mul_comm _ ((2 : ZMod (3 ^ n))⁻¹ ^ steps w), ← mul_assoc, h1, one_mul]
  · intro h
    rw [← h, mul_comm, mul_assoc, h1, mul_one]

/- A single congruence class of numerators. B is an integer upper
   bound on the real offset, and the modulus is allowed to exceed
   that of the word. This applies both to (3) and to Section 6. -/
theorem fiber_bound (algebra : WordLaws) {h s L c B : ℕ} (S : Finset (List ℕ))
    (mem : ∀ w ∈ S, w ∈ words h s)
    (small : ∀ w ∈ S, num w ≤ B * 2 ^ s)
    (cong : ∀ w ∈ S, num w ≡ c [MOD 3 ^ L])
    (big : 3 ^ L ≤ 2 ^ s) :
    (S.card : ℝ) * weight s ≤ (1 + (B : ℝ)) / 3 ^ L := by
  let q := 3 ^ L
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : S.card ≤ B * 2 ^ s / q + 1 := by
    let f := fun w => num w / q
    have hmap : Set.MapsTo f (↑S) (↑(Finset.range (B * 2 ^ s / q + 1))) := by
      intro w hw
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (small w hw)))
    have hinj : Set.InjOn f (↑S) := by
      intro v hv w hw he
      obtain ⟨hl, hs⟩ := (algebra.1 _ _ _).mp (mem v hv)
      obtain ⟨hl', hs'⟩ := (algebra.1 _ _ _).mp (mem w hw)
      apply algebra.2.2.2 v w (hl.trans hl'.symm) (hs.trans hs'.symm)
      have hr : num v % q = num w % q := (cong v hv).trans (cong w hw).symm
      change num v / q = num w / q at he
      exact (Nat.mod_add_div (num v) q).symm.trans
        (by rw [hr, he, Nat.mod_add_div])
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmap hinj
  have hnat : S.card * 3 ^ L ≤ (1 + B) * 2 ^ s := by
    apply (Nat.mul_le_mul_right q hc).trans
    rw [add_mul, one_mul, add_mul, one_mul, add_comm]
    exact Nat.add_le_add big (Nat.div_mul_le_self _ _)
  rw [weight, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnat

def rowError (f g : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ s ∈ Finset.range L, |f s - extendRow g s|

def Mixing : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ L : ℕ,
    (∑ m ∈ Finset.range (3 ^ n), rowError (P n m) (P (n-1) m) L) / 3 ^ n ≤
      C / (n : ℝ) ^ D

private theorem char_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) :=
  (AddChar.map_neg_eq_conj _ _).symm

/- Mathlib's dft has negative sign and no normalizing factor. -/
theorem cyclic_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) = q * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
  have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc (k : ZMod q) : starRingEnd ℂ (ZMod.dft f k) =
      ∑ j, ZMod.stdAddChar (-(k * -j)) * starRingEnd ℂ (f j) := by
    simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, char_conj,
      neg_mul, neg_neg, mul_comm k]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sq, hc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := congrFun (ZMod.dft_dft f) (-j)
  simp only [neg_neg, smul_eq_mul] at hd
  calc
    _ = ZMod.dft (ZMod.dft f) (-j) * starRingEnd ℂ (f j) := by
      rw [ZMod.dft_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [hd, mul_assoc]

/- Finite laws of residues, without the density normalization.
   We compare translates by one lift before taking absolute values. -/
private abbrev MZ (n : ℕ) := ZMod (3 ^ n)

private def mxLaw {α : Type} {n : ℕ} (S : Finset α) (X : α → MZ n)
    (w : ℝ) (x : MZ n) : ℝ :=
  ∑ i ∈ S, if X i = x then w else 0

private theorem mxCount {α : Type} {n : ℕ} (S : Finset α) (X : α → MZ n)
    (w : ℝ) (x : MZ n) :
    mxLaw S X w x = ((S.filter fun i => X i = x).card : ℝ) * w := by
  simp only [mxLaw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem mxNN {α : Type} {n : ℕ} (S : Finset α) (X : α → MZ n)
    {w : ℝ} (hw : 0 ≤ w) (x : MZ n) : 0 ≤ mxLaw S X w x := by
  rw [mxCount]
  positivity

private theorem mxMass {α : Type} {n : ℕ} (S : Finset α) (X : α → MZ n)
    (w : ℝ) : ∑ x, mxLaw S X w x = (S.card : ℝ) * w := by
  simpa only [mxLaw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    using Finset.sum_fiberwise S X (fun _ => w)

private def mxVar {n : ℕ} (d : MZ n) (f : MZ n → ℝ) : ℝ :=
  ∑ x, |f x - f (x+d)|

private theorem mxVarBound {n : ℕ} (d : MZ n) (f : MZ n → ℝ)
    (hf : ∀ x, 0 ≤ f x) : mxVar d f ≤ 2 * ∑ x, f x := by
  have e : ∑ x, f (x + d) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight d) f
  unfold mxVar
  calc
    _ ≤ ∑ x, (f x + f (x+d)) := Finset.sum_le_sum fun x _ => by
      simpa only [abs_of_nonneg (hf _)] using abs_sub (f x) (f (x+d))
    _ = _ := by rw [Finset.sum_add_distrib, e, two_mul]

private theorem mxVarAdd {n : ℕ} (d : MZ n) (f g : MZ n → ℝ) :
    mxVar d (fun x => f x + g x) ≤ mxVar d f + mxVar d g := by
  unfold mxVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [add_sub_add_comm]
  exact abs_add_le _ _

private theorem mxVarSum {α : Type} {n : ℕ} (d : MZ n) (S : Finset α)
    (f : α → MZ n → ℝ) :
    mxVar d (fun x => ∑ i ∈ S, f i x) ≤ ∑ i ∈ S, mxVar d (f i) := by
  unfold mxVar
  rw [Finset.sum_comm (s := S)]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _

private theorem mxTransform {α : Type} {n : ℕ} (S : Finset α) (X : α → MZ n)
    (w : ℝ) (k : MZ n) :
    ZMod.dft (fun x => (mxLaw S X w x : ℂ)) k =
      ∑ i ∈ S, (w : ℂ) * ZMod.stdAddChar (-k * X i) := by
  simp only [ZMod.dft_apply, smul_eq_mul, mxLaw, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite Complex.ofReal, mul_comm]

private theorem mxDiffFT {n : ℕ} (d : MZ n) (f : MZ n → ℝ) (k : MZ n) :
    ZMod.dft (fun x => ((f x - f (x+d) : ℝ) : ℂ)) k =
      (1 - ZMod.stdAddChar (d*k)) * ZMod.dft (fun x => (f x : ℂ)) k := by
  have e : (∑ x, ZMod.stdAddChar (-((x+d)*k)) * (f (x+d) : ℂ)) =
      ∑ x, ZMod.stdAddChar (-(x*k)) * (f x : ℂ) :=
    Equiv.sum_comp (Equiv.addRight d) (fun x => ZMod.stdAddChar (-(x*k)) * (f x : ℂ))
  simp only [ZMod.dft_apply, smul_eq_mul, Complex.ofReal_sub, mul_sub,
    Finset.sum_sub_distrib]
  rw [sub_mul, one_mul]
  congr 1
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show d*k + -((x+d)*k) = -(x*k) by ring]

private theorem mxCS {n : ℕ} (d : MZ n) (f : MZ n → ℝ) :
    mxVar d f ^ 2 ≤ ∑ k, ‖(1 - ZMod.stdAddChar (d*k)) *
      ZMod.dft (fun x => (f x : ℂ)) k‖ ^ 2 := by
  simp only [← mxDiffFT, cyclic_parseval, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mxVar, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, ZMod.card] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : MZ n => (1:ℝ))
      (fun x => |f x - f (x+d)|)

private theorem mxTwo (n : ℕ) : IsUnit (2 : MZ n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ n)).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right n)

private def mxRed {n r : ℕ} (h : r ≤ n) : MZ n →+* MZ r :=
  ZMod.castHom (pow_dvd_pow 3 h) _

private theorem mxRedTwo {n r : ℕ} (h : r ≤ n) :
    mxRed h ((2 : MZ n)⁻¹) = (2 : MZ r)⁻¹ := by
  have e := congrArg (mxRed h) (ZMod.inv_mul_of_unit 2 (mxTwo n))
  simp only [map_mul, map_ofNat, map_one] at e
  calc
    _ = mxRed h ((2 : MZ n)⁻¹) * (2 * (2 : MZ r)⁻¹) := by
      rw [mul_comm (2 : MZ r), ZMod.inv_mul_of_unit _ (mxTwo r), mul_one]
    _ = _ := by rw [← mul_assoc, e, one_mul]

private theorem mxReduce {n r : ℕ} (h : r ≤ n) (w : List ℕ) :
    mxRed h (residue n w) = residue r w := by
  rw [residue, map_mul, map_natCast, map_pow, mxRedTwo, residue]

private theorem mxCharNat (n j : ℕ) :
    ZMod.stdAddChar (j : MZ n) =
      Complex.exp (2 * Real.pi * Complex.I * j / (3:ℂ)^n) := by
  simpa using ZMod.stdAddChar_coe (N := 3^n) (j : ℤ)

private theorem mxChar {n r l : ℕ} (hn : n = l + r) (x : MZ n) :
    ZMod.stdAddChar (3^l * x) = ZMod.stdAddChar (mxRed (show r ≤ n by omega) x) := by
  have t (j : ℕ) : ZMod.stdAddChar ((3 : MZ n)^l * (j : MZ n)) =
      ZMod.stdAddChar (mxRed (show r ≤ n by omega) (j : MZ n)) := by
    rw [map_natCast, show (3 : MZ n)^l * (j : MZ n) = ((3^l * j : ℕ) : MZ n) by push_cast; rfl,
      mxCharNat, mxCharNat]
    push_cast
    congr 1
    rw [hn, pow_add]
    field_simp
  simpa only [ZMod.natCast_zmod_val] using t x.val

private theorem mxInvPow (n t : ℕ) :
    (2 : MZ n)^t * (2 : MZ n)⁻¹^t = 1 := by
  rw [← mul_pow, mul_comm, ZMod.inv_mul_of_unit _ (mxTwo n), one_pow]

private theorem mxAppend {l : ℕ} (n : ℕ) (v w : List ℕ) (hw : w.length = l) :
    residue n (v ++ w) = residue n w +
      3^l * ((2 : MZ n)⁻¹ ^ steps w * residue n v) := by
  unfold residue
  rw [(word_append v w).1, (word_append v w).2, hw, pow_add]
  push_cast
  calc
    _ = (2 : MZ n)^steps v * (2 : MZ n)⁻¹^steps v *
        ((num w : MZ n) * (2 : MZ n)⁻¹^steps w) +
        3^l * ((2 : MZ n)⁻¹ ^ steps w * ((num v : MZ n) * (2 : MZ n)⁻¹^steps v)) := by ring
    _ = _ := by rw [mxInvPow, one_mul]

/- S contains words of length l and total a. Attach all words of
   length r and total b at the head. The DFT on the second block
   is evaluated modulo 3^r with its frequency multiplied by 2^(-a). -/
private def mxPair (n r a b : ℕ) (S : Finset (List ℕ)) : MZ n → ℝ :=
  mxLaw (S ×ˢ words r b) (fun p => residue n (p.2 ++ p.1)) (weight a * weight b)

private def mxEta {n r : ℕ} (h : r ≤ n) (a : ℕ) (k : MZ n) : MZ r :=
  mxRed h (-k * (2 : MZ n)⁻¹^a)

private theorem mxPairFT {n l r : ℕ} (hn : n = l+r) (a b : ℕ)
    (S : Finset (List ℕ)) (hs : S ⊆ words l a) (k : MZ n) :
    ZMod.dft (fun x => (mxPair n r a b S x : ℂ)) k =
      ZMod.dft (fun x => (mxLaw S (residue n) (weight a) x : ℂ)) k *
        coeff r (mxEta (show r ≤ n by omega) a k).val b := by
  rw [mxPair, mxTransform, mxTransform, coeff, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hl, ha⟩ := (word_mem _ _ _).mp (hs hw)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : -k * residue n (v ++ w) = -k * residue n w +
      3^l * ((-k * (2 : MZ n)⁻¹ ^ a) * residue n v) := by
    rw [mxAppend n v w hl, ha]
    ring
  rw [e, AddChar.map_add_eq_mul, mxChar hn, map_mul (mxRed (show r ≤ n by omega)), mxReduce,
      ZMod.natCast_zmod_val, Complex.ofReal_mul, mxEta]
  ring

private theorem mxEtaUnit {n r : ℕ} (h : r ≤ n) (hr : 1 ≤ r) (a : ℕ) (k : MZ n)
    (hk : ¬ 3 ∣ k.val) : ¬ 3 ∣ (mxEta h a k).val := by
  have u : IsUnit k := by
    have c := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hk).symm
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime k.val (3^n)).mpr (c.pow_right n)
  have i : IsUnit ((2 : MZ n)⁻¹) :=
    ⟨⟨_, 2, ZMod.inv_mul_of_unit _ (mxTwo n), by rw [mul_comm, ZMod.inv_mul_of_unit _ (mxTwo n)]⟩, rfl⟩
  have v : IsUnit (mxEta h a k) := (u.neg.mul (i.pow a)).map (mxRed h)
  have c : (mxEta h a k).val.Coprime (3^r) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val])
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp
    (c.of_dvd_right (dvd_pow_self 3 (by omega : r ≠ 0))).symm

private def mxD (n : ℕ) : MZ n := 3 ^ (n-1)

private theorem mxKill {n : ℕ} (hn : 1 ≤ n) (k : MZ n) (hk : 3 ∣ k.val) :
    mxD n * k = 0 := by
  have hd : 3^n ∣ 3^(n-1) * k.val := by
    have e : 3^n = 3^(n-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    conv_lhs => rw [e]
    exact Nat.mul_dvd_mul_left _ hk
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simpa only [mxD, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using h

private theorem mxGeomOne (l a : ℕ) : geom l a ≤ 1 :=
  (Finset.single_le_sum (f := geom l) (fun i _ => geom_nonneg l i)
    (Finset.mem_range.mpr (Nat.lt_succ_self a))).trans (geom_le l (a+1))

/- A collision of residues at fixed total a is a congruence of
   numerators. The quotient count bounds the largest atom, hence
   also the sum of squares of the transformed masses. -/
private theorem mxEnergy (algebra : WordLaws) {n l a B : ℕ}
    (S : Finset (List ℕ)) (hs : S ⊆ words l a)
    (small : ∀ w ∈ S, num w ≤ B * 2^a) (big : 3^n ≤ 2^a) :
    (∑ k, ‖ZMod.dft (fun x => (mxLaw S (residue n) (weight a) x : ℂ)) k‖^2) ≤
      1 + (B : ℝ) := by
  let f := mxLaw S (residue n) (weight a)
  have hn (x) : 0 ≤ f x := mxNN _ _ (weight_nonneg _) _
  have h1 : ∑ x, f x ≤ 1 := by
    rw [show f = mxLaw S (residue n) (weight a) by rfl, mxMass]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
      (weight_nonneg _)).trans (mxGeomOne l a)
  have hb (x : MZ n) : f x ≤ (1 + (B : ℝ)) / 3^n := by
    unfold f
    rw [mxCount]
    apply fiber_bound algebra (c := 2^a * x.val) _ (fun w hw => hs (Finset.mem_filter.mp hw).1)
      (fun w hw => small w (Finset.mem_filter.mp hw).1) _ big
    intro w hw
    obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
    have ha := ((word_mem _ _ _).mp (hs hw)).2
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val, ← he, residue, ha, mul_left_comm, mxInvPow, mul_one]
  rw [cyclic_parseval, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  calc
    _ ≤ ∑ x, (1 + (B : ℝ)) * f x := by
      refine Finset.sum_le_sum fun x _ => ?_
      change 3^n * ‖(f x : ℂ)‖^2 ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn x), sq, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hn x)
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 3^n)).mp (hb x)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) h1

private theorem mxGood (algebra : WordLaws) {n l r a b N : ℕ}
    (hn : n = l+r) (hr : 1 ≤ r) (hN : 1 ≤ N)
    (S : Finset (List ℕ)) (hs : S ⊆ words l a)
    (small : ∀ w ∈ S, num w ≤ N^2 * 2^a) (big : 3^n ≤ 2^a)
    {U : ℝ} (hu : 0 ≤ U) (hd : ∀ ξ : ℕ, ¬ 3 ∣ ξ → ‖coeff r ξ b‖ ≤ U) :
    mxVar (mxD n) (mxPair n r a b S) ≤ 4 * N * U := by
  let F := ZMod.dft (fun x => (mxLaw S (residue n) (weight a) x : ℂ))
  have h (k : MZ n) :
      ‖(1 - ZMod.stdAddChar (mxD n*k)) *
        ZMod.dft (fun x => (mxPair n r a b S x : ℂ)) k‖ ≤ (2 * U) * ‖F k‖ := by
    by_cases hk : 3 ∣ k.val
    · rw [mxKill (by omega) k hk]
      simp [show 0 ≤ 2 * U * ‖F k‖ by positivity]
    have hc : ‖1 - ZMod.stdAddChar (mxD n * k)‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [AddChar.norm_apply, norm_one]
      norm_num
    rw [mxPairFT hn a b S hs, norm_mul, norm_mul, mul_comm ‖F k‖,
      mul_assoc 2]
    exact mul_le_mul hc (mul_le_mul_of_nonneg_right
      (hd _ (mxEtaUnit (by omega) hr a k hk)) (norm_nonneg _)) (by positivity) (by norm_num)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_sq_le_sq _ (by positivity)
  refine (mxCS _ _).trans ?_
  calc
    _ ≤ ∑ k, (2 * U)^2 * ‖F k‖^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h k) _
    _ ≤ (2 * U)^2 * (1 + ((N^2 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mxEnergy algebra S hs small big) (sq_nonneg _)
    _ ≤ (2 * U)^2 * (4 * (N:ℝ)^2) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = _ := by ring

/- Exact partitions of finite word sets. -/
private theorem mxCons (l a : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ words (l+1) a, f w =
      ∑ i ∈ Finset.range a, ∑ v ∈ words l (a-(i+1)), f (i :: v) := by
  let A := fun i : ℕ => (words l (a - (i+1))).image (List.cons i)
  have hd : (↑(Finset.range a) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp hj
    exact hij (List.cons.inj he).1.symm
  rw [words, Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_image (by intro u _ v _ he; exact (List.cons.inj he).2)

private theorem mxSplit {n l r : ℕ} (hn : n = l+r) (s : ℕ) (f : List ℕ → ℝ) :
    (∑ a ∈ Finset.range (s+1), ∑ p ∈ words l a ×ˢ words r (s-a), f (p.2 ++ p.1)) =
      ∑ w ∈ words n s, f w := by
  let A := fun a : ℕ => words l a ×ˢ words r (s-a)
  let X := fun p : Σ _ : ℕ, List ℕ × List ℕ => p.2.2 ++ p.2.1
  rw [← Finset.sum_sigma (Finset.range (s+1)) A (fun p => f (X p))]
  refine Finset.sum_bij' (fun p _ => X p)
    (fun w _ => ⟨steps (w.drop r), w.drop r, w.take r⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,w,v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, A, Finset.mem_product, word_mem] at hp
    rw [word_mem]
    dsimp [X]
    rw [List.length_append, (word_append v w).1]
    omega
  · intro w hw
    obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hw
    have he := (word_append (w.take r) (w.drop r)).1
    rw [List.take_append_drop, hs] at he
    simp only [Finset.mem_sigma, Finset.mem_range, A, Finset.mem_product, word_mem,
      List.length_drop, List.length_take, and_true, true_and, min_eq_left (show r ≤ w.length by omega)]
    omega
  · rintro ⟨a,w,v⟩ hp
    simp only [Finset.mem_sigma, A, Finset.mem_product, word_mem] at hp
    have h1 : (v ++ w).drop r = w := by rw [← hp.2.2.1, List.drop_left]
    have h2 : (v ++ w).take r = v := by rw [← hp.2.2.1, List.take_left]
    dsimp [X]
    rw [h1, h2, hp.2.1.2]
  · intro w _
    exact List.take_append_drop r w

private def mxRow (n s : ℕ) : MZ n → ℝ := mxLaw (words n s) (residue n) (weight s)

private theorem mxRowSplit {n l r : ℕ} (hn : n = l+r) (s : ℕ) :
    mxRow n s = fun x => ∑ a ∈ Finset.range (s+1), mxPair n r a (s-a) (words l a) x := by
  funext x
  unfold mxRow mxLaw
  rw [← mxSplit hn]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : weight a * weight (s-a) = weight s := by
    unfold weight
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  unfold mxPair
  rw [hw]
  rfl

private theorem mxPairCost (n r a b : ℕ) (S : Finset (List ℕ)) :
    mxVar (mxD n) (mxPair n r a b S) ≤ 2 * ((S.card : ℝ) * weight a) := by
  have hw := mul_nonneg (weight_nonneg a) (weight_nonneg b)
  apply (mxVarBound _ _ (mxNN _ _ hw)).trans
  rw [mxMass, Finset.card_product, Nat.cast_mul]
  have h := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card)
    (weight_nonneg a)) (mxGeomOne r b)
  unfold geom at h
  linarith

private theorem mxPairPartition (n r a b : ℕ) (S : Finset (List ℕ)) (p : List ℕ → Prop)
    [DecidablePred p] :
    mxPair n r a b S = fun x =>
      mxPair n r a b (S.filter p) x + mxPair n r a b (S.filter fun w => ¬ p w) x := by
  funext x
  simp only [mxPair, mxLaw, Finset.sum_product]
  exact (Finset.sum_filter_add_sum_filter_not S p _).symm

/- A rational upper bound for each square-root contribution.
   The extra factor 7/4 is harmless. The weighted geometric ratio is 5/14. -/
private def mxT (l a : ℕ) : ℝ := (7/4 : ℝ)^l * (5/7 : ℝ)^a

private theorem mxTsum (a : ℕ) :
    (∑ i ∈ Finset.range a, weight (i+1) * mxT 1 (i+1)) ≤ 1 - (5/14 : ℝ)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have h : weight (a+1) * mxT 1 (a+1) = (7/4) * (5/14 : ℝ)^(a+1) := by
      unfold weight mxT
      rw [show (5/14 : ℝ) = 5/7 / 2 by norm_num, div_pow (5/7:ℝ) 2]
      ring
    rw [h, pow_succ]
    linarith [show (0:ℝ) ≤ (5/14 : ℝ)^a by positivity]

private theorem mxTcap (l a : ℕ) : geom l a * mxT l a ≤ 1 := by
  induction l generalizing a with
  | zero =>
    by_cases h : a = 0
    · simp [h, mxT, geom, words, weight]
    · simp [h, geom, words]
  | succ l ih =>
    rw [geom_step, extendRow, Finset.sum_mul]
    apply le_trans _ ((mxTsum a).trans (sub_le_self _ (by positivity)))
    refine Finset.sum_le_sum fun i hi => ?_
    have h : mxT (l+1) a = mxT 1 (i+1) * mxT l (a-(i+1)) := by
      have he : (5/7:ℝ)^a = (5/7:ℝ)^(i+1) * (5/7:ℝ)^(a-(i+1)) := by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi)]
      unfold mxT
      rw [pow_succ, he]
      ring
    rw [h, mul_mul_mul_comm]
    exact mul_le_of_le_one_right (mul_nonneg (weight_nonneg _) (by unfold mxT; positivity)) (ih _)

private def mxU : List ℕ → ℝ
  | [] => 0
  | i :: w => mxU w + mxT (w.length+1) (steps (i :: w))

private theorem mxUNN (w : List ℕ) : 0 ≤ mxU w := by
  induction w with
  | nil => simp [mxU]
  | cons i w ih => rw [mxU]; unfold mxT; positivity

private theorem mxNum (w : List ℕ) : (num w : ℝ) ≤ mxU w ^ 2 * 2 ^ steps w := by
  induction w with
  | nil => simp [num, mxU]
  | cons i w ih =>
    let s := steps (i :: w)
    let t := mxT (w.length+1) s
    have h3 : (3:ℝ)^w.length ≤ t^2 * 2^s := by
      have h1 : (3:ℝ)^w.length ≤ ((7/4:ℝ)^2)^(w.length+1) := by
        apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
          (by norm_num : (3:ℝ) ≤ (7/4:ℝ)^2) w.length).trans
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (1:ℝ) ≤ ((5/7:ℝ)^2 * 2)^s := one_le_pow₀ (by norm_num)
      refine h1.trans ((le_mul_of_one_le_right (by positivity) h2).trans ?_)
      unfold t mxT
      rw [mul_pow ((5/7:ℝ)^2) 2, mul_pow ((7/4:ℝ)^(w.length+1)),
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm 2 (w.length+1), Nat.mul_comm 2 s, mul_assoc]
    have h1 : (2:ℝ)^(i+1) * (num w : ℝ) ≤ mxU w ^ 2 * 2^s := by
      apply (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 2^(i+1))).trans
      dsimp [s]
      rw [steps, pow_add]
      exact le_of_eq (by ring)
    rw [num, mxU]
    push_cast
    apply (add_le_add h1 h3).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (show mxU w ^ 2 + t^2 ≤ (mxU w + t)^2 by
        nlinarith [mul_nonneg (mxUNN w) (show 0 ≤ t by unfold t mxT; positivity)])
      (by positivity)

private def mxMoment (l a : ℕ) : ℝ :=
  ∑ w ∈ words l a, weight a * mxU w

private theorem mxMomentBound (l a : ℕ) : mxMoment l a ≤ l := by
  induction l generalizing a with
  | zero =>
    by_cases h : a = 0
    · simp [h, mxMoment, words, mxU]
    · simp [h, mxMoment, words]
  | succ l ih =>
    have he : mxMoment (l+1) a =
        (∑ i ∈ Finset.range a, weight (i+1) * mxMoment l (a-(i+1))) +
          geom (l+1) a * mxT (l+1) a := by
      unfold mxMoment
      rw [mxCons, geom_step, extendRow, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : weight (i+1) * weight (a-(i+1)) = weight a := by
        unfold weight
        rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi)]
      rw [Finset.mul_sum, geom, mul_left_comm (weight (i+1)), e, mul_assoc,
          ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨hw, hs⟩ := (word_mem _ _ _).mp hw
      rw [mxU, hw, steps, hs, Nat.add_sub_of_le (Finset.mem_range.mp hi),
        ← mul_assoc, e, mul_add]
    rw [he, Nat.cast_succ]
    apply add_le_add _ (mxTcap _ _)
    calc
      _ ≤ ∑ i ∈ Finset.range a, weight (i+1) * l :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (weight_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, weight_sum]
        exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (weight_nonneg _))

/- The preceding row is the lift average. -/
private theorem mxPNorm (n m s : ℕ) : P n m s = 3^n * mxRow n s m := by
  have e : event n s (hit m) = (words n s).filter (fun w => residue n w = m) := by
    ext w
    rw [event_mem, Finset.mem_filter]
    exact and_congr_right fun hw => hit_residue ((word_mem _ _ _).mp hw).1 m
  rw [P, mass, e, mxRow, mxCount]

private theorem mxDigit (t : ℕ) (z x : MZ (t+1)) :
    mxRed (Nat.le_succ t) z = mxRed (Nat.le_succ t) x ↔
      z = x ∨ z = x + mxD (t+1) ∨ z = x + mxD (t+1) + mxD (t+1) := by
  have hd : mxD (t+1) = ((3^t : ℕ) : MZ (t+1)) := by simp [mxD]
  have h0 : mxRed (Nat.le_succ t) (mxD (t+1)) = 0 := by
    rw [hd, map_natCast, ZMod.natCast_self]
  constructor
  · intro he
    have h : 3^t ∣ (z-x).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (mxRed (Nat.le_succ t)),
        ZMod.natCast_zmod_val, map_sub, he, sub_self]
    have hl : (z-x).val < 3^t * 3 := by
      have h' : (z-x).val < 3^(t+1) := ZMod.val_lt _
      exact h'.trans_eq (pow_succ 3 t)
    obtain ⟨j, hj⟩ := h
    rw [hj] at hl
    have hj' : j < 3 := (Nat.lt_of_mul_lt_mul_left hl)
    have hx := ZMod.natCast_zmod_val (z-x)
    rw [hj, Nat.cast_mul, ← hd] at hx
    interval_cases j
    · left
      simpa only [Nat.cast_zero, mul_zero, sub_eq_zero] using hx.symm
    · right; left
      push_cast at hx
      linear_combination -hx
    · right; right
      push_cast at hx
      linear_combination -hx
  · rintro (rfl | rfl | rfl) <;> simp only [map_add, h0, add_zero]

private theorem mxDigitSum (t : ℕ) (z x : MZ (t+1)) (w : ℝ) :
    (if mxRed (Nat.le_succ t) z = mxRed (Nat.le_succ t) x then w else 0) =
      (if z = x then w else 0) + (if z = x + mxD (t+1) then w else 0) +
        (if z = x + mxD (t+1) + mxD (t+1) then w else 0) := by
  let d := mxD (t+1)
  have hn {j : ℕ} (hj : 0 < j) (h : j < 3) : ((3^t*j : ℕ) : MZ (t+1)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left h (by positivity))
  have hd : d ≠ 0 := by simpa [d, mxD] using hn (j := 1) (by decide) (by decide)
  have he : d+d ≠ 0 := by
    simpa [d, mxD, mul_two] using hn (j := 2) (by decide) (by decide)
  have h1 : x + d ≠ x := by simpa using hd
  have h2 : x + d + d ≠ x := by rw [add_assoc]; simpa using he
  have h3 : x + d + d ≠ x + d := by simpa using hd
  simp only [mxDigit]
  change (if z = x ∨ z = x+d ∨ z = x+d+d then w else 0) =
    (if z = x then w else 0) + (if z = x+d then w else 0) + (if z = x+d+d then w else 0)
  split_ifs <;> grind

private theorem mxShorten (t i : ℕ) (w : List ℕ) (hw : w.length = t) :
    mxRed (Nat.le_succ t) (residue (t+1) (i :: w)) = residue t w := by
  have hz : (3 : MZ t)^t = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^t)
  rw [mxReduce, residue, num, hw, steps, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    hz, add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add _ (i+1) (steps w),
    mul_mul_mul_comm, mxInvPow, one_mul, residue]

private theorem mxLift (t s : ℕ) (x : MZ (t+1)) :
    extendRow (P t x.val) s =
      3^t * (mxRow (t+1) s x + mxRow (t+1) s (x + mxD (t+1)) +
        mxRow (t+1) s (x + mxD (t+1) + mxD (t+1))) := by
  let R := mxRed (Nat.le_succ t)
  have he : (x.val : MZ t) = R x := by
    unfold R
    rw [← map_natCast (mxRed (Nat.le_succ t)), ZMod.natCast_zmod_val]
  have e : (mxRow (t+1) s x + mxRow (t+1) s (x + mxD (t+1)) +
        mxRow (t+1) s (x + mxD (t+1) + mxD (t+1))) =
      ∑ w ∈ words (t+1) s, if R (residue (t+1) w) = R x then weight s else 0 := by
    unfold mxRow mxLaw
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => (mxDigitSum _ _ _ _).symm
  rw [e, mxCons, extendRow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mxPNorm, he, mul_left_comm, mxRow, mxLaw, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' := ((word_mem _ _ _).mp hw).1
  have ew : weight (i+1) * weight (s-(i+1)) = weight s := by
    unfold weight
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hi)]
  simp only [R, mxShorten t i w hw', mul_ite, ew, mul_zero]

private theorem mxAvg (t : ℕ) (a b c : ℝ) :
    |(3:ℝ)^(t+1) * a - 3^t * (a+b+c)| ≤ 3^t * (2*|a-b| + |b-c|) := by
  rw [pow_succ, show (3:ℝ)^t * 3 * a - 3^t * (a+b+c) =
    3^t * (2 * (a-b) + (b-c)) by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3^t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem mxPerTotal (t s : ℕ) :
    (∑ m ∈ Finset.range (3^(t+1)), |P (t+1) m s - extendRow (P t m) s|) ≤
      3^(t+1) * mxVar (mxD (t+1)) (mxRow (t+1) s) := by
  let d := mxD (t+1)
  let f := mxRow (t+1) s
  let g := fun x => |f x - f (x+d)|
  have e : (∑ x, g (x+d)) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight d) g
  have reindex (F : ℕ → ℝ) : (∑ m ∈ Finset.range (3^(t+1)), F m) =
      ∑ x : MZ (t+1), F x.val := by
    symm
    exact Finset.sum_bij' (fun x _ => x.val) (fun m _ => (m : MZ (t+1)))
      (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)) (fun _ _ => Finset.mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun _ hm => ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)) (fun _ _ => rfl)
  rw [reindex]
  calc
    _ ≤ ∑ x, 3^t * (2 * g x + g (x+d)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mxPNorm, ZMod.natCast_zmod_val, mxLift]
      exact mxAvg t _ _ _
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, e, pow_succ (3:ℝ)]
      change (3:ℝ)^t * (2 * (∑ x, g x) + ∑ x, g x) = (3:ℝ)^t * 3 * ∑ x, g x
      ring

private theorem mxMean {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    (∑ m ∈ Finset.range (3^n), rowError (P n m) (P (n-1) m) L) / 3^n ≤
      ∑ s ∈ Finset.range L, mxVar (mxD n) (mxRow n s) := by
  cases n with
  | zero => omega
  | succ t =>
    rw [div_le_iff₀ (by positivity), mul_comm, Finset.mul_sum]
    unfold rowError
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => mxPerTotal t s

/- Costs for a fixed pair of totals. -/
private theorem mxMarkov {N : ℕ} (hN : 1 ≤ N) (l a : ℕ) :
    (((words l a).filter fun w => ¬ mxU w ≤ N).card : ℝ) * weight a ≤
      (l:ℝ) / N := by
  let S := (words l a).filter fun w => ¬ mxU w ≤ N
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N), mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ w ∈ S, weight a * mxU w := Finset.sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.mp hw).2) (weight_nonneg _)
    _ ≤ mxMoment l a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun w _ _ => mul_nonneg (weight_nonneg _) (mxUNN w))
    _ ≤ _ := mxMomentBound l a

private theorem mxSize {n l a : ℕ} (hl : 9*n ≤ 10*l)
    (ha : ¬ (l : ℝ)/5 ≤ |(a : ℝ) - 2*l|) : 3^n ≤ 2^a := by
  have h1 : 9*l ≤ 5*a := by
    have t : 9 * (l:ℝ) ≤ 5*a := by
      linarith [(abs_lt.mp (lt_of_not_ge ha)).1]
    exact_mod_cast t
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 5, pow_mul]
  calc
    _ ≤ (2^8)^n := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem mxPairEstimate (algebra : WordLaws) {n l r N : ℕ} (hn : n = l+r)
    (hl : 9*n ≤ 10*l) (hr : 1 ≤ r) (hN : 1 ≤ N) (a b : ℕ)
    {U T : ℝ} (hu : 0 ≤ U) (ht : 0 ≤ T)
    (hd : ∀ ξ : ℕ, ¬ 3 ∣ ξ → ‖coeff r ξ b‖ ≤ U)
    (htail : (l:ℝ)/5 ≤ |(a:ℝ) - 2*l| → geom l a ≤ T) :
    mxVar (mxD n) (mxPair n r a b (words l a)) ≤
      2*T + 4 * N * U + 2 * ((n:ℝ) / N) := by
  by_cases ha : (l:ℝ)/5 ≤ |(a:ℝ) - 2*l|
  · apply (mxPairCost _ _ _ _ _).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left (htail ha) (by norm_num)
  let S := (words l a).filter fun w => mxU w ≤ N
  have hs : S ⊆ words l a := Finset.filter_subset _ _
  have small : ∀ w ∈ S, num w ≤ N^2 * 2^a := by
    intro w hw
    have hu' : mxU w ≤ N := (Finset.mem_filter.mp hw).2
    have h := mxNum w
    rw [((word_mem _ _ _).mp (hs hw)).2] at h
    have h' : (num w : ℝ) ≤ (N:ℝ)^2 * 2^a :=
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mxUNN w) hu' _) (by positivity))
    exact_mod_cast h'
  rw [mxPairPartition n r a b _ (fun w => mxU w ≤ N)]
  apply (mxVarAdd _ _ _).trans
  apply add_le_add (le_add_of_nonneg_of_le (by positivity)
    (mxGood algebra hn hr hN S hs small (mxSize hl ha) hu hd))
  apply (mxPairCost _ _ _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mxMarkov hN l a).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

private theorem mxRowCost (n s : ℕ) : mxVar (mxD n) (mxRow n s) ≤ 2 * geom n s := by
  apply (mxVarBound _ _ (mxNN _ _ (weight_nonneg _))).trans
  rw [mxMass, geom]

/- Only the full total is truncated at 3n. Below this cutoff both
   the number of totals and the number of pairs per total are ≤ 3n. -/
private theorem mxAll {n l r : ℕ} (hn : n = l+r) (L : ℕ) {V T : ℝ} (hv : 0 ≤ V)
    (hp : ∀ a b, mxVar (mxD n) (mxPair n r a b (words l a)) ≤ V)
    (ht : (∑ s ∈ (Finset.range L).filter (fun s : ℕ => (n:ℝ)/5 ≤ |(s:ℝ) - 2*n|),
      geom n s) ≤ T) :
    (∑ s ∈ Finset.range L, mxVar (mxD n) (mxRow n s)) ≤
      (3*(n:ℝ))^2 * V + 2*T := by
  have h (s : ℕ) (hs : s < 3*n) : mxVar (mxD n) (mxRow n s) ≤ 3*(n:ℝ) * V := by
    rw [mxRowSplit hn]
    apply (mxVarSum _ _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range (s+1), V := Finset.sum_le_sum fun a _ => hp _ _
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hv
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun s => s < 3*n)]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ (Finset.range L).filter (fun s => s < 3*n), 3*(n:ℝ)*V :=
        Finset.sum_le_sum fun s hs => h s (Finset.mem_filter.mp hs).2
      _ ≤ ∑ _ ∈ Finset.range (3*n), 3*(n:ℝ)*V := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        exact fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  · apply le_trans (Finset.sum_le_sum fun s _ => mxRowCost n s)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ ht
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => geom_nonneg _ _)
    intro s hs
    obtain ⟨hl, h'⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hl, ?_⟩
    have h3 : 3 * (n:ℝ) ≤ s := by exact_mod_cast le_of_not_gt h'
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_abs_self _)

private theorem mxCrude (tails : GeomBounds) (n L : ℕ) :
    (∑ s ∈ Finset.range L, mxVar (mxD n) (mxRow n s)) ≤ 2 := by
  apply le_trans (Finset.sum_le_sum fun s _ => mxRowCost n s)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by norm_num) (tails.1 _ _)

/- Convert the two uniform estimates to the common scale n. -/
private theorem mxTailPower (A : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, n ≤ 2*l → ∀ L : ℕ,
      (∑ a ∈ (Finset.range L).filter (fun a : ℕ => (l:ℝ)/5 ≤ |(a:ℝ) - 2*l|),
        geom l a) ≤ H / (n:ℝ)^A := by
  refine ⟨2 * (A.factorial:ℝ) * 1600^A, by positivity, ?_⟩
  intro n hn l hl L
  have hl' : 1 ≤ l := by omega
  have hlp : (0:ℝ) < l := by positivity
  have hle : (n:ℝ) ≤ 2*l := by exact_mod_cast hl
  apply (geom_tail l hl' _ (by positivity) L).trans
  have he : ((l:ℝ)/5)^2 / l = (l:ℝ)/25 := by field_simp; ring
  rw [he, min_eq_left (by linarith : (l:ℝ)/25 ≤ l/5)]
  calc
    _ ≤ 2 * Real.exp (-((n:ℝ)/1600)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ _ := by
      have h := Real.pow_div_factorial_le_exp ((n:ℝ)/1600) (by positivity) A
      rw [div_pow] at h
      rw [Real.exp_neg]
      have hf : (0:ℝ) < A.factorial := by positivity
      field_simp at h ⊢
      linarith

private theorem mxFreqPower (decay : Decay) (E : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, n ≤ 20*r →
      ∀ b ξ : ℕ, ¬ 3 ∣ ξ → ‖coeff r ξ b‖ ≤ C / (n:ℝ)^E := by
  obtain ⟨C, hc, h⟩ := decay E
  refine ⟨C * 20^E, by positivity, ?_⟩
  intro n hn r hr b ξ hξ
  have hr' : 1 ≤ r := by omega
  apply (Finset.single_le_sum (f := fun s => ‖coeff r ξ s‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self b))).trans
  apply (h r hr' ξ hξ (b+1)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _) hc.le

private theorem mxBudget {x : ℝ} (hx : 0 < x) (H C : ℝ) (A : ℕ) :
    2 * (H / x^A) + 4 * x^(A+1) * (C / x^(A+(A+1))) + 2 * (x / x^(A+1)) =
      (2*H + 4*C + 2) / x^A := by
  rw [pow_add x A (A+1), pow_succ x A]
  field_simp

theorem mixing_bound (algebra : WordLaws) (tails : GeomBounds)
    (decay : Decay) : Mixing := by
  intro D
  -- Budget two powers for the number of pairs of totals.
  let A := D+2
  obtain ⟨H, hH, ht⟩ := mxTailPower A
  obtain ⟨J, hJ, hj⟩ := mxTailPower D
  obtain ⟨C, hC, hc⟩ := mxFreqPower decay (A+(A+1))
  let B := 2*H + 4*C + 2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨9*B + 2*J + 2*10^D, by positivity, ?_⟩
  intro n hn L
  have hn' : 1 ≤ n := by omega
  have hx : (0:ℝ) < n := by positivity
  apply (mxMean hn' L).trans
  by_cases h : 10 ≤ n
  · let r := n/10
    let l := n-r
    have hnl : n = l+r := by unfold l r; omega
    have h9 : 9*n ≤ 10*l := by unfold l r; omega
    have hr : 1 ≤ r := by unfold r; omega
    have h20 : n ≤ 20*r := by unfold r; omega
    have hp (a b : ℕ) : mxVar (mxD n) (mxPair n r a b (words l a)) ≤
        B / (n:ℝ)^A := by
      have bad (ha : (l:ℝ)/5 ≤ |(a:ℝ) - 2*l|) : geom l a ≤ H / (n:ℝ)^A := by
        apply le_trans _ (ht n hn' l (by omega) (a+1))
        exact Finset.single_le_sum (f := geom l) (fun i _ => geom_nonneg l i)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self a), ha⟩)
      have hN : 1 ≤ n^(A+1) := Nat.one_le_pow _ _ hn'
      apply (mxPairEstimate algebra hnl h9 hr hN a b (by positivity) (by positivity)
        (hc n hn' r h20 b) bad).trans
      rw [Nat.cast_pow]
      exact (mxBudget hx H C A).le
    apply (mxAll hnl L (by positivity) hp (hj n hn' n (by omega) L)).trans
    calc
      _ = (9*B + 2*J) / (n:ℝ)^D := by
        unfold A
        rw [pow_add]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · apply (mxCrude tails n L).trans
    rw [le_div_iff₀ (by positivity)]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n ≤ 10 by omega)) _) (by norm_num)

/- 6. Uniform estimate (U) with a prefix barrier. Section 3. -/

def guardWord (B : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ w.length →
    9 * i ≤ 5 * prefixSum w i + 5 * B ∧ 5 * prefixSum w i ≤ 11 * i + 5 * B

def V (B n m s : ℕ) : ℝ :=
  3 ^ n * mass n s (fun w => guardWord B w ∧ hit m w)

def UniformBound (B : ℕ) : Prop :=
  (∀ n : ℕ, 1 / 2 ≤ ∑ s ∈ Finset.range (3 * n + B + 1), mass n s (guardWord B)) ∧
  (∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ m L : ℕ,
      rowError (V B (n+1) m) (V B n m) L ≤ C / (n : ℝ) ^ D)

/- A paper prefix p is at the right end of u ++ p. The two
   subsequent decompositions keep all row cutoffs finite. -/
private theorem ubSplit (d h s : ℕ) (E H : List ℕ → Prop)
    (F : List ℕ → List ℕ → Prop)
    (he : ∀ p u : List ℕ, p.length = h → u.length = d →
      (E (u ++ p) ↔ H p ∧ F p u)) :
    mass (d+h) s E = ∑ t ∈ Finset.range (s+1), ∑ p ∈ event h t H,
      weight t * mass d (s-t) (F p) := by
  let A := fun t => (event h t H).sigma fun p => event d (s-t) (F p)
  let S := (Finset.range (s+1)).sigma A
  have hb : (∑ _ ∈ S, weight s) = ∑ _ ∈ event (d+h) s E, weight s := by
    refine Finset.sum_bij (fun x _ => x.2.2 ++ x.2.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨t, p, u⟩ hx
      simp only [S, A, Finset.mem_sigma, Finset.mem_range, event_mem, word_mem] at hx
      obtain ⟨ht, ⟨⟨hp, hp'⟩, hH⟩, ⟨hu, hu'⟩, hF⟩ := hx
      exact event_mem.mpr ⟨(word_mem _ _ _).mpr
        ⟨by simp [hu, hp], by rw [(word_append u p).1, hp', hu']; omega⟩,
        (he p u hp hu).mpr ⟨hH, hF⟩⟩
    · rintro ⟨t, p, u⟩ hx ⟨v, q, w⟩ hy hh
      simp only [S, A, Finset.mem_sigma, Finset.mem_range, event_mem, word_mem] at hx hy
      obtain ⟨rfl, rfl⟩ := List.append_inj (show u ++ p = w ++ q from hh)
        (hx.2.2.1.1.trans hy.2.2.1.1.symm)
      rw [← hx.2.1.1.2, ← hy.2.1.1.2]
    · intro w hw
      obtain ⟨hw, hE⟩ := event_mem.mp hw
      obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hw
      let u := w.take d
      let p := w.drop d
      have hu : u.length = d := by simp [u, hl]
      have hp : p.length = h := by simp [p, hl]
      have hw' : u ++ p = w := List.take_append_drop _ _
      rw [← hw', (word_append u p).1] at hs
      have hh := (he p u hp hu).mp (by rwa [hw'])
      refine ⟨⟨steps p, p, u⟩, ?_, hw'⟩
      simp only [S, A, Finset.mem_sigma, Finset.mem_range, event_mem, word_mem]
      exact ⟨by omega, ⟨⟨hp, trivial⟩, hh.1⟩, ⟨hu, by omega⟩, hh.2⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  -- Re-expand at the two indices, leaving the inner count explicit.
  change (S.card : ℝ) * weight s = _ at hb
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  unfold mass
  rw [← hb, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold S A
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hw : weight s = weight t * weight (s-t) := by
    unfold weight
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp ht))]
  rw [Finset.sum_const, nsmul_eq_mul, hw, mul_left_comm]

private theorem ubMass_nn (n s : ℕ) (E : List ℕ → Prop) : 0 ≤ mass n s E := by
  unfold mass weight
  positivity

private theorem ubTrue (n s : ℕ) : mass n s (fun _ => True) = geom n s := by
  have he : event n s (fun _ => True) = words n s := by ext; simp [event_mem]
  simp [mass, geom, he]

private theorem ubPrefix (tails : GeomBounds) (d h L : ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] :
    (∑ s ∈ Finset.range L, mass (d+h) s (fun w => Q (prefixSum w h))) ≤
      ∑ t ∈ (Finset.range L).filter Q, geom h t := by
  have he (s : ℕ) : mass (d+h) s (fun w => Q (prefixSum w h)) =
      ∑ t ∈ Finset.range (s+1), (if Q t then geom h t else 0) * geom d (s-t) := by
    rw [ubSplit d h s _ (fun p => Q (steps p)) (fun _ _ => True) (by
      intro p u hp hu
      simp [prefixSum, hp])]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hq : Q t
    · have hh : event h t (fun p => Q (steps p)) = words h t := by
        ext p
        rw [event_mem, and_iff_left_iff_imp]
        intro hw
        rwa [((word_mem _ _ _).mp hw).2]
      simp only [hh, ubTrue, if_pos hq, Finset.sum_const, nsmul_eq_mul, geom, mul_assoc]
    · have hh : event h t (fun p => Q (steps p)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hw
        obtain ⟨hw, hp⟩ := event_mem.mp hw
        rw [((word_mem _ _ _).mp hw).2] at hp
        exact hq hp
      simp [hh, hq]
  simp only [he]
  rw [Finset.sum_range_diag_flip L (fun t r => (if Q t then geom h t else 0) * geom d r),
    Finset.sum_filter]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by unfold geom weight; split <;> positivity) (tails.1 d _)

/- A union over all possible first violations costs a geometric sum. -/
private def ubFail (B i t : ℕ) : Prop := 5*t + 5*B < 9*i ∨ 11*i + 5*B < 5*t

private def ubBad (B k : ℕ) (w : List ℕ) : Prop :=
  ∃ i : ℕ, k < i ∧ i ≤ w.length ∧ ubFail B i (prefixSum w i)

private theorem ubOne (tails : GeomBounds) {C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ht : ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, 0 ≤ v → ∀ L : ℕ,
      (∑ s ∈ (Finset.range L).filter (fun s : ℕ => v ≤ |(s : ℝ) - 2 * n|), geom n s) ≤
        C * Real.exp (-c * min (v ^ 2 / n) v))
    (n L B i : ℕ) (hi : 1 ≤ i) :
    (∑ s ∈ Finset.range L, mass n s (fun w =>
      i ≤ w.length ∧ ubFail B i (prefixSum w i))) ≤
      C * Real.exp (-(c/25) * (i + (B : ℝ))) := by
  by_cases hin : i ≤ n
  · let v := ((i : ℝ) + B) / 5
    have hip : 0 < (i : ℝ) := by exact_mod_cast hi
    have hmin : ((i : ℝ) + B) / 25 ≤ min (v ^ 2 / i) v := by
      dsimp [v]
      refine le_min ((le_div_iff₀ hip).mpr ?_) ?_ <;> nlinarith [Nat.cast_nonneg (α := ℝ) B]
    have hp := ubPrefix tails (n-i) i L (fun t => v ≤ |(t : ℝ) - 2 * i|)
    rw [Nat.sub_add_cancel hin] at hp
    refine le_trans ?_ (hp.trans ((ht i hi v (by dsimp [v]; positivity) L).trans ?_))
    · refine Finset.sum_le_sum fun s _ => ?_
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw, _, hh⟩ := event_mem.mp hw
      refine event_mem.mpr ⟨hw, ?_⟩
      dsimp [v]
      apply le_abs.mpr
      rcases hh with hh | hh
      · have hx : 5 * (prefixSum w i : ℝ) + 5 * B < 9 * i := by exact_mod_cast hh
        right
        linarith
      · have hx : 11 * (i : ℝ) + 5 * B < 5 * prefixSum w i := by exact_mod_cast hh
        left
        linarith
    · apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hmin hc.le]
  · have hz (s : ℕ) : event n s (fun w =>
        i ≤ w.length ∧ ubFail B i (prefixSum w i)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, h, _⟩ := event_mem.mp hw
      exact hin (h.trans_eq ((word_mem _ _ _).mp hw).1)
    simp only [mass, hz, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    positivity

private def ubTails (C c : ℝ) : Prop :=
  ∀ B k n L : ℕ, (∑ s ∈ Finset.range L, mass n s (ubBad B k)) ≤
    C * Real.exp (-c * (k + (B : ℝ)))

private theorem ubTails_exists (tails : GeomBounds) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ubTails C c := by
  obtain ⟨C, c, hC, hc, ht⟩ := tails.2.2.1
  let q := Real.exp (-(c/25))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨C / (1-q), c/25, div_pos hC (by linarith), by positivity, ?_⟩
  intro B k n L
  let E := fun j (w : List ℕ) =>
    k+1+j ≤ w.length ∧ ubFail B (k+1+j) (prefixSum w (k+1+j))
  have hu (s : ℕ) : mass n s (ubBad B k) ≤ ∑ j ∈ Finset.range n, mass n s (E j) := by
    have hs : event n s (ubBad B k) ⊆ (Finset.range n).biUnion (fun j => event n s (E j)) := by
      intro w hw
      obtain ⟨hw, i, hi, hi', hf⟩ := event_mem.mp hw
      have hl := ((word_mem _ _ _).mp hw).1
      refine Finset.mem_biUnion.mpr ⟨i-(k+1), Finset.mem_range.mpr (by omega),
        event_mem.mpr ⟨hw, ?_⟩⟩
      dsimp [E]
      rw [Nat.add_sub_of_le hi]
      exact ⟨hi', hf⟩
    unfold mass
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card hs).trans Finset.card_biUnion_le)) (weight_nonneg _)
  refine (Finset.sum_le_sum (fun s _ => hu s)).trans ?_
  rw [Finset.sum_comm]
  let A := C * Real.exp (-(c/25) * (k + (B : ℝ)))
  have hA : 0 < A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range n, A * q^j := by
      refine Finset.sum_le_sum fun j _ =>
        (ubOne tails hc hC ht n L B (k+1+j) (by omega)).trans ?_
      dsimp [A, q]
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ ≤ A * (1 / (1-q)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hA.le
      rw [le_div_iff₀ (by linarith : 0 < 1-q)]
      linarith [geom_sum_mul q n, pow_nonneg hq.le n]
    _ = _ := by dsimp [A]; ring

private theorem ubEnd {B : ℕ} {w : List ℕ} (hg : guardWord B w) :
    9*w.length ≤ 5*steps w + 5*B ∧ 5*steps w ≤ 11*w.length + 5*B := by
  by_cases hl : 1 ≤ w.length
  · simpa [prefixSum] using hg w.length hl le_rfl
  · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, steps]

private theorem ubCover (n s B : ℕ) :
    geom n s ≤ mass n s (guardWord B) + mass n s (ubBad B 0) := by
  have hs : words n s ⊆ event n s (guardWord B) ∪ event n s (ubBad B 0) := by
    intro w hw
    by_cases h : guardWord B w
    · exact Finset.mem_union_left _ (event_mem.mpr ⟨hw, h⟩)
    · unfold guardWord at h
      push Not at h
      obtain ⟨i, hi, hl, hh⟩ := h
      refine Finset.mem_union_right _ (event_mem.mpr ⟨hw, i, hi, hl, ?_⟩)
      unfold ubFail
      omega
  unfold geom mass
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))) (weight_nonneg _)

private theorem ubBarrier (tails : GeomBounds) {C c : ℝ} (hc : 0 < c)
    (ht : ubTails C c) :
    ∃ B : ℕ, ∀ n : ℕ, 1 / 2 ≤ ∑ s ∈ Finset.range (3*n+B+1), mass n s (guardWord B) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (4*C/c)
  refine ⟨B, fun n => ?_⟩
  obtain ⟨L, hl⟩ := tails.2.1 n (1/4) (by norm_num)
  have hb : (∑ s ∈ Finset.range L, mass n s (ubBad B 0)) ≤ 1/4 := by
    apply (ht B 0 n L).trans
    rw [Nat.cast_zero, zero_add, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_lt_iff₀ hc).mp hB, Real.add_one_le_exp (c*B)]
  have hu := Finset.sum_le_sum (s := Finset.range L) (fun s _ => ubCover n s B)
  rw [Finset.sum_add_distrib] at hu
  have hw : (∑ s ∈ Finset.range L, mass n s (guardWord B)) ≤
      ∑ s ∈ Finset.range (3*n+B+1), mass n s (guardWord B) := by
    rcases le_total L (3*n+B+1) with h | h
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        (fun s _ _ => ubMass_nn _ _ _)
    · refine (Finset.sum_subset (Finset.range_mono h) ?_).symm.le
      intro s _ hs
      have he : event n s (guardWord B) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw, hg⟩ := event_mem.mp hw
        obtain ⟨h₁, h₂⟩ := (word_mem _ _ _).mp hw
        have := (ubEnd hg).2
        exact hs (Finset.mem_range.mpr (by omega))
      simp [mass, he]
  linarith only [hl, hu, hb, hw]


private theorem ubDrop {B h : ℕ} {w : List ℕ} (hh : h ≤ w.length) :
    guardWord B (w.drop (w.length-h)) ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ h →
        9*i ≤ 5*prefixSum w i + 5*B ∧ 5*prefixSum w i ≤ 11*i + 5*B := by
  have hl : (w.drop (w.length-h)).length = h := by rw [List.length_drop]; omega
  have he (i : ℕ) (hi : i ≤ h) : prefixSum (w.drop (w.length-h)) i = prefixSum w i := by
    unfold prefixSum
    rw [hl, List.drop_drop, show w.length-h+(h-i) = w.length-i by omega]
  unfold guardWord
  rw [hl]
  constructor <;> intro H i hi hi'
  · rw [← he i hi']
    exact H i hi hi'
  · rw [he i hi']
    exact H i hi hi'

private theorem ubPow {i j : ℕ} (h : 8*i ≤ 5*j) : 3^i ≤ 2^j := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm i, pow_mul, ← pow_mul (2 : ℕ) j 5, Nat.mul_comm j]
  exact (Nat.pow_le_pow_left (show 3^5 ≤ 2^8 by decide) i).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h)

/- A polynomial loss suffices here. Each of the h terms in the
   numerator is at most 2^B times the common denominator. -/
private theorem ubNum {B : ℕ} (w : List ℕ) (hg : guardWord B w) :
    num w ≤ w.length * 2^B * 2^steps w := by
  induction w with
  | nil => simp [num]
  | cons r w ih =>
    have hg' : guardWord B w := by
      have hh := (ubDrop (B := B) (h := w.length) (w := r :: w) (by simp)).mpr
        (fun i hi hi' => hg i hi (by simp; omega))
      simpa using hh
    have hb := (ubEnd hg).1
    rw [List.length_cons] at hb
    have hpp : 3^w.length ≤ 2^(B + steps (r :: w)) := ubPow (by omega)
    rw [pow_add] at hpp
    rw [num, List.length_cons]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (ih hg')) hpp).trans_eq ?_
    rw [steps, pow_add]
    ring

/- Lift the difference to a nonnegative representative first,
   so the quotient also works for negative integer differences. -/
private def ubDiff (D m : ℕ) (p : List ℕ) : ℕ :=
  ((↑(2 ^ steps p * m : ℕ) - ↑(num p) : ZMod (3 ^ (p.length + D)))).val

private def ubY (D m : ℕ) (p : List ℕ) := ubDiff D m p / 3 ^ p.length

private theorem ubY_lt (D m : ℕ) (p : List ℕ) : ubY D m p < 3 ^ D := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ p.length)).mpr
  rw [mul_comm, ← pow_add]
  exact ZMod.val_lt _

private theorem ubRel (D m : ℕ) (p : List ℕ) (hp : hit m p) :
    2 ^ steps p * m ≡ num p + 3^p.length * ubY D m p [MOD 3 ^ (p.length + D)] := by
  have he : 2 ^ steps p * m ≡ num p + ubDiff D m p [MOD 3 ^ (p.length + D)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ubDiff, ZMod.natCast_zmod_val]
    ring
  have hd : 3 ^ p.length ∣ ubDiff D m p := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (num p))
      (show num p + ubDiff D m p ≡ num p + 0 [MOD 3 ^ p.length] from
        (he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right _ _))).symm.trans hp)
  rw [ubY, Nat.mul_div_cancel' hd]
  exact he


private theorem ubHit (D m : ℕ) (p u : List ℕ) (hu : u.length ≤ D) :
    hit m (u ++ p) ↔ hit m p ∧ hit (ubY D m p) u := by
  have hx : hit m (u ++ p) ↔
      2^steps u * (2^steps p * m) ≡ 2^steps u * num p + 3^p.length * num u
        [MOD 3 ^ (p.length + u.length)] := by
    rw [hit, List.length_append, Nat.add_comm u.length p.length, (word_append u p).1,
      (word_append u p).2, pow_add (2 : ℕ), mul_assoc]
  rw [hx]
  have hm := pow_dvd_pow 3 (Nat.le_add_right p.length u.length)
  have hr (hp : hit m p) :
      2^steps u * (2^steps p * m) ≡ 2^steps u * num p +
        3^p.length * (2^steps u * ubY D m p) [MOD 3^(p.length + u.length)] := by
    have he := ((ubRel D m p hp).of_dvd
      (pow_dvd_pow 3 (Nat.add_le_add_left hu p.length))).mul_left (2^steps u)
    rw [mul_add, mul_left_comm (2^steps u) (3^p.length)] at he
    exact he
  constructor
  · intro hh
    have hp : hit m p := by
      have hz : 3^p.length * num u ≡ 0 [MOD 3^p.length] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have hv := (hh.of_dvd hm).trans ((Nat.ModEq.refl (2^steps u * num p)).add hz)
      rw [Nat.add_zero] at hv
      exact Nat.ModEq.cancel_left_of_coprime
        ((show Nat.Coprime 3 2 by decide).pow p.length (steps u)) hv
    have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2^steps u * num p))
      ((hr hp).symm.trans hh)
    rw [pow_add] at he
    exact ⟨hp, Nat.ModEq.mul_left_cancel' (by positivity) he⟩
  · rintro ⟨hp, hz⟩
    apply (hr hp).trans
    rw [pow_add]
    exact (Nat.ModEq.refl _).add (Nat.ModEq.mul_left' _ hz)

private def ubSet (B h m t : ℕ) :=
  event h t (fun p => guardWord B p ∧ hit m p)

private theorem ubFiber (algebra : WordLaws) {B h D : ℕ} (hsize : 8*(h+D) + 5*B ≤ 9*h)
    (m t z : ℕ) :
    (((ubSet B h m t).filter (fun p => ubY D m p = z)).card : ℝ) * weight t ≤
      (1 + ((h * 2^B : ℕ) : ℝ)) / 3^(h+D) := by
  let S := (ubSet B h m t).filter (fun p => ubY D m p = z)
  have he (p : List ℕ) (hp : p ∈ S) :
      p ∈ words h t ∧ guardWord B p ∧
        2^t * m ≡ num p + 3^h * z [MOD 3^(h+D)] := by
    obtain ⟨hp, hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw, hg, hh⟩ := event_mem.mp hp
    obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hw
    have hr := ubRel D m p hh
    rw [hl, hs, hy] at hr
    exact ⟨hw, hg, hr⟩
  by_cases hn : S.Nonempty
  · obtain ⟨q, hq⟩ := hn
    obtain ⟨hw, hg, hr⟩ := he q hq
    obtain ⟨hl, hs⟩ := (word_mem _ _ _).mp hw
    apply fiber_bound algebra (h := h) (c := num q) S
    · exact fun p hp => (he p hp).1
    · intro p hp
      obtain ⟨hw', hg', _⟩ := he p hp
      obtain ⟨hl', hs'⟩ := (word_mem _ _ _).mp hw'
      simpa only [hl', hs'] using ubNum p hg'
    · intro p hp
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (3^h*z))
        ((he p hp).2.2.symm.trans hr)
    · have := (ubEnd hg).1
      exact ubPow (by omega)
  · rw [show (ubSet B h m t).filter (fun p => ubY D m p = z) = ∅ from
        Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/- Transfer suffix arrays at precision D. For the shorter of
   the two rows, use the same D and its reduction modulo 3^(D-1). -/
private def ubOp (B h m D : ℕ) (R : ℕ → ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (s+1), ∑ p ∈ ubSet B h m t,
    3^h * weight t * R (ubY D m p) (s-t)

private def ubCut (B h : ℕ) (w : List ℕ) := guardWord B (w.drop (w.length-h))

private def ubArr (d : ℕ) (E : List ℕ → Prop) (z r : ℕ) :=
  3^d * mass d r (fun u => E u ∧ hit z u)

private theorem ubTransfer (B h m D d s : ℕ) (hd : d ≤ D) (E : List ℕ → Prop) :
    3^(d+h) * mass (d+h) s (fun w => ubCut B h w ∧ E (w.take d) ∧ hit m w) =
      ubOp B h m D (ubArr d E) s := by
  rw [ubSplit d h s _ (fun p => guardWord B p ∧ hit m p)
    (fun p u => E u ∧ hit (ubY D m p) u) ?_]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold ubArr
    rw [pow_add]
    ring
  · intro p u hp hu
    have ht : (u ++ p).take d = u := by rw [← hu, List.take_left]
    have hc : ubCut B h (u ++ p) = guardWord B p := by simp [ubCut, hp]
    rw [hc, ht, ubHit D m p u (hu.trans_le hd)]
    tauto

private def ubU (B h n m s : ℕ) : ℝ :=
  3^n * mass n s (fun w => ubCut B h w ∧ hit m w)

private theorem ubU_eq (B h n m D d : ℕ) (hn : n = d+h) (hd : d ≤ D) :
    ubU B h n m = ubOp B h m D (P d) := by
  subst n
  funext s
  have ha : ubArr d (fun _ => True) = P d := by funext z r; simp [ubArr, P]
  simpa only [ubU, true_and, ha] using ubTransfer B h m D d s hd (fun _ => True)


private theorem ubExtend (B h m D : ℕ) (R : ℕ → ℕ → ℝ) (s : ℕ) :
    extendRow (ubOp B h m D R) s =
      ubOp B h m D (fun z => extendRow (R z)) s := by
  let S := fun t => ubSet B h m t
  let f := fun i t p => weight (i+1) * (3^h * weight t * R (ubY D m p) (s-t-(i+1)))
  have he (i : ℕ) (hi : i ∈ Finset.range s) :
      weight (i+1) * ubOp B h m D R (s-(i+1)) =
        ∑ t ∈ Finset.range (s+1), ∑ p ∈ S t,
          if i < s-t then f i t p else 0 := by
    have h := Finset.mem_range.mp hi
    unfold ubOp
    rw [Finset.mul_sum]
    apply Eq.trans _ (Finset.sum_subset (Finset.range_mono (by omega :
      s-(i+1)+1 ≤ s+1)) ?_)
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [if_pos (by omega : i < s-t)]
      dsimp [f]
      rw [show s-(i+1)-t = s-t-(i+1) by omega]
    · intro t ht ht'
      simp only [Finset.mem_range] at ht ht'
      simp [show ¬ i < s-t by omega]
  unfold extendRow
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hs : (Finset.range s).filter (fun i => i < s-t) = Finset.range (s-t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/- Transfer costs the number of prefix sums times the fiber bound. -/
private def ubNorm (f : ℕ → ℝ) (L : ℕ) := ∑ s ∈ Finset.range L, |f s|

private theorem ubNorm_nn (f : ℕ → ℝ) (L : ℕ) : 0 ≤ ubNorm f L :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private def ubCost (B h : ℕ) : ℝ :=
  ((3*h+B+1 : ℕ) : ℝ) * (1 + ((h * 2^B : ℕ) : ℝ))

private theorem ubCost_nn (B h : ℕ) : 0 ≤ ubCost B h := by unfold ubCost; positivity

private theorem ubAt (algebra : WordLaws) {B h D : ℕ} (hs : 8*(h+D) + 5*B ≤ 9*h)
    (m t : ℕ) (F : ℕ → ℝ) (hn : ∀ z, 0 ≤ F z) :
    (∑ p ∈ ubSet B h m t, 3^h * weight t * F (ubY D m p)) ≤
      (1 + ((h * 2^B : ℕ) : ℝ)) * ((∑ z ∈ Finset.range (3^D), F z) / 3^D) := by
  have hr : ∀ p ∈ ubSet B h m t, ubY D m p ∈ Finset.range (3^D) :=
    fun p _ => Finset.mem_range.mpr (ubY_lt _ _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hr, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have he := ubFiber algebra hs m t z
  let S := (ubSet B h m t).filter (fun p => ubY D m p = z)
  calc
    _ = ∑ _ ∈ S, 3^h * weight t * F z := Finset.sum_congr rfl fun p hp =>
      by rw [(Finset.mem_filter.mp hp).2]
    _ = 3^h * ((S.card : ℝ) * weight t) * F z := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 3^h * ((1 + ((h * 2^B : ℕ) : ℝ)) / 3^(h+D)) * F z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (hn z)
    _ = _ := by rw [pow_add]; field_simp


private theorem ubOp_le (algebra : WordLaws) {B h D : ℕ} (hs : 8*(h+D) + 5*B ≤ 9*h)
    (m L : ℕ) (R : ℕ → ℕ → ℝ) :
    ubNorm (ubOp B h m D R) L ≤ ubCost B h *
      ((∑ z ∈ Finset.range (3^D), ubNorm (R z) L) / 3^D) := by
  let K := 3*h+B+1
  let F := fun z => ubNorm (R z) L
  let A := (1 + ((h * 2^B : ℕ) : ℝ)) * ((∑ z ∈ Finset.range (3^D), F z) / 3^D)
  have hA : 0 ≤ A := by
    have hF : 0 ≤ ∑ z ∈ Finset.range (3^D), F z :=
      Finset.sum_nonneg fun _ _ => ubNorm_nn _ _
    dsimp [A]
    positivity
  let f := fun t r => ∑ p ∈ ubSet B h m t, 3^h * weight t * |R (ubY D m p) r|
  have hl (s : ℕ) :
      |ubOp B h m D R s| ≤ ∑ t ∈ Finset.range (s+1), f t (s-t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (3:ℝ)^h * weight t from
      mul_nonneg (by positivity) (weight_nonneg _))]
  have ht (t : ℕ) : (∑ r ∈ Finset.range (L-t), f t r) ≤ if t < K then A else 0 := by
    unfold f
    rw [Finset.sum_comm]
    split
    next =>
      apply le_trans _ (ubAt algebra hs m t F (fun _ => ubNorm_nn _ _))
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.sub_le L t)) (fun _ _ _ => abs_nonneg _))
        (mul_nonneg (by positivity) (weight_nonneg _))
    next hn =>
      have hz : ubSet B h m t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp, hg, _⟩ := event_mem.mp hp
        obtain ⟨h₁,h₂⟩ := (word_mem _ _ _).mp hp
        have := (ubEnd hg).2
        unfold K at hn
        omega
      simp [hz]
  refine (Finset.sum_le_sum (s := Finset.range L) (fun s _ => hl s)).trans ?_
  rw [Finset.sum_range_diag_flip L f]
  refine (Finset.sum_le_sum (fun t _ => ht t)).trans ?_
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _ ∈ Finset.range K, A := Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2) (fun _ _ _ => hA)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ubCost, mul_assoc]

/- For removing late restrictions the unrestricted residue average
   of the bad event is just its probability. -/
private theorem ubAvg (d L : ℕ) (E : List ℕ → Prop) :
    (∑ z ∈ Finset.range (3^d), ubNorm (ubArr d E z) L) / 3^d =
      ∑ s ∈ Finset.range L, mass d s E := by
  have ha (s : ℕ) : (∑ z ∈ Finset.range (3^d), mass d s (fun u => E u ∧ hit z u)) =
      mass d s E := by
    let f := fun u => (residue d u).val
    have hr : ∀ u ∈ event d s E, f u ∈ Finset.range (3^d) :=
      fun u _ => Finset.mem_range.mpr (ZMod.val_lt _)
    have he (z : ℕ) (hz : z ∈ Finset.range (3^d)) :
        event d s (fun u => E u ∧ hit z u) = (event d s E).filter (fun u => f u = z) := by
      ext u
      simp only [Finset.mem_filter, event_mem]
      by_cases hw : u ∈ words d s
      · rw [hit_residue ((word_mem _ _ _).mp hw).1]
        have hi : residue d u = z ↔ f u = z := by
          constructor
          · intro h
            rw [show f u = (residue d u).val from rfl, h, ZMod.val_natCast,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]
          · intro h
            rw [← h]
            exact (ZMod.natCast_zmod_val _).symm
        rw [hi]
        tauto
      · tauto
    have hs := Finset.sum_fiberwise_of_maps_to hr (fun _ => weight s)
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    exact (Finset.sum_congr rfl (fun z hz => by rw [mass, he z hz])).trans hs
  have hh (z s : ℕ) : |ubArr d E z s| = 3^d * mass d s (fun u => E u ∧ hit z u) :=
    abs_of_nonneg (mul_nonneg (by positivity) (ubMass_nn _ _ _))
  unfold ubNorm
  rw [Finset.sum_comm]
  simp only [hh, ← Finset.mul_sum, ha]
  field_simp

private theorem ubPrefixAdd (u p : List ℕ) {j : ℕ} :
    prefixSum (u ++ p) (j + p.length) = prefixSum u j + steps p := by
  unfold prefixSum
  rw [List.length_append, Nat.add_sub_add_right, List.drop_append_of_le_length
    (Nat.sub_le _ _), (word_append _ _).1]


private theorem ubLate {B h k d : ℕ} {w : List ℕ} (hl : w.length = d+k)
    (hk : k ≤ h) (hh : h ≤ w.length) (hw : ubCut B h w) (hb : ¬guardWord B w) :
    ubCut B k w ∧ ubBad 0 (h-k) (w.take d) := by
  have hc := (ubDrop hh).mp hw
  have he : ubCut B k w := (ubDrop (hk.trans hh)).mpr
    fun i hi hi' => hc i hi (hi'.trans hk)
  refine ⟨he, ?_⟩
  unfold guardWord at hb
  push Not at hb
  obtain ⟨i, hi, hle, hf⟩ := hb
  have hlt : h < i := by
    by_contra! hn
    have := hc i hi hn
    omega
  let u := w.take d
  let p := w.drop d
  have hp : p.length = k := by simp [p, hl]
  have hu : u.length = d := by simp [u, hl]
  have hg : guardWord B p := by simpa [ubCut, p, hl] using he
  have ha := ubEnd hg
  have hsum : prefixSum w i = prefixSum u (i-k) + steps p := by
    have ha := ubPrefixAdd u p (j := i-k)
    rwa [show u ++ p = w from List.take_append_drop _ _, hp, Nat.sub_add_cancel (by omega :
      k ≤ i)] at ha
  change ubBad 0 (h-k) u
  refine ⟨i-k, by omega, by omega, ?_⟩
  unfold ubFail
  omega


private theorem ubLate_le (algebra : WordLaws) {C c : ℝ} (ht : ubTails C c)
    {B k h n : ℕ} (hk : k ≤ h) (hh : h ≤ n) (hs : 8*n + 5*B ≤ 9*k)
    (m L : ℕ) :
    ubNorm (fun s => V B n m s - ubU B h n m s) L ≤
      ubCost B k * (C * Real.exp (-c * ((h-k : ℕ) : ℝ))) := by
  let d := n-k
  have hd : n = d+k := by dsimp [d]; omega
  let E := ubBad 0 (h-k)
  have hsize : 8*(k+d) + 5*B ≤ 9*k := by omega
  refine le_trans ?_ ((ubOp_le algebra hsize m L (ubArr d E)).trans ?_)
  · refine Finset.sum_le_sum fun s _ => ?_
    rw [← ubTransfer B k m d d s le_rfl E, ← hd]
    let X := event n s (fun w => guardWord B w ∧ hit m w)
    let Y := event n s (fun w => ubCut B h w ∧ hit m w)
    let Z := event n s (fun w => ubCut B k w ∧ E (w.take d) ∧ hit m w)
    have hx : X ⊆ Y := by
      intro w hw
      obtain ⟨hw, hg, hm⟩ := event_mem.mp hw
      have hl := ((word_mem _ _ _).mp hw).1
      exact event_mem.mpr ⟨hw, (ubDrop (B := B) (show h ≤ w.length by omega)).mpr
        (fun i hi hi' => hg i hi (by omega)), hm⟩
    have hy : Y ⊆ X ∪ Z := by
      intro w hw
      obtain ⟨hw, hg, hm⟩ := event_mem.mp hw
      have hl := ((word_mem _ _ _).mp hw).1
      by_cases hbw : guardWord B w
      · exact Finset.mem_union_left _ (event_mem.mpr ⟨hw, hbw, hm⟩)
      · have he := ubLate (d := d) (by omega : w.length = d+k) hk (by omega) hg hbw
        exact Finset.mem_union_right _ (event_mem.mpr ⟨hw, he.1, he.2, hm⟩)
    have hx' : (X.card : ℝ) ≤ Y.card := Nat.cast_le.mpr (Finset.card_le_card hx)
    have hy' : (Y.card : ℝ) ≤ X.card + (Z.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hy).trans (Finset.card_union_le X Z)
    change |(3:ℝ)^n * (X.card * weight s) - 3^n * (Y.card * weight s)| ≤
      |3^n * (Z.card * weight s)|
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonpos (sub_nonpos.mpr hx')]
    gcongr
    exact (show -((X.card : ℝ) - Y.card) ≤ Z.card by linarith only [hy']).trans (le_abs_self _)
  · rw [ubAvg]
    apply mul_le_mul_of_nonneg_left _ (ubCost_nn _ _)
    simpa only [Nat.cast_zero, add_zero, E] using ht 0 (h-k) d L

/- Apply the same operator to both rows, then restore the two guards. -/
private theorem ubMix (algebra : WordLaws) {B h n d : ℕ}
    (hn : n+1 = d+h) (hd : 2 ≤ d) (hs : 8*(n+1)+5*B ≤ 9*h) (m L : ℕ) :
    rowError (ubU B h (n+1) m) (ubU B h n m) L ≤
      ubCost B h * ((∑ z ∈ Finset.range (3^d), rowError (P d z) (P (d-1) z) L) / 3^d) := by
  rw [ubU_eq B h _ m d d hn le_rfl, ubU_eq B h n m d (d-1) (by omega) (by omega)]
  let R := fun z s => P d z s - extendRow (P (d-1) z) s
  have he (s : ℕ) :
      ubOp B h m d (P d) s - extendRow (ubOp B h m d (P (d-1))) s =
        ubOp B h m d R s := by
    rw [ubExtend]
    simp only [ubOp, R, mul_sub, Finset.sum_sub_distrib]
  unfold rowError
  simp only [he]
  exact ubOp_le algebra (B := B) (h := h) (D := d) (by omega) m L R

private theorem ubExtend_le (f g : ℕ → ℝ) (L : ℕ) :
    ubNorm (fun s => extendRow f s - extendRow g s) L ≤
      ubNorm (fun s => f s - g s) L := by
  cases L with
  | zero => simp [ubNorm]
  | succ L =>
    let A := ubNorm (fun s => f s - g s) (L+1)
    have ha : 0 ≤ A := ubNorm_nn _ _
    have he (s : ℕ) : |extendRow f (s+1) - extendRow g (s+1)| ≤
        ∑ i ∈ Finset.range (s+1), weight (i+1) * |f (s-i) - g (s-i)| := by
      unfold extendRow
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg _), Nat.succ_sub_succ_eq_sub]
    change (∑ s ∈ Finset.range (L+1), |extendRow f s - extendRow g s|) ≤ A
    rw [Finset.sum_range_succ', show |extendRow f 0 - extendRow g 0| = 0 by
      simp [extendRow], add_zero]
    apply (Finset.sum_le_sum fun s _ => he s).trans
    rw [Finset.sum_range_diag_flip L (fun i s => weight (i+1) * |f s - g s|)]
    calc
      _ ≤ ∑ i ∈ Finset.range L, weight (i+1) * A := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : L-i ≤ L+1)) (fun _ _ _ => abs_nonneg _))
          (weight_nonneg _)
      _ ≤ A := by
        rw [← Finset.sum_mul, weight_sum]
        exact mul_le_of_le_one_left ha (sub_le_self _ (weight_nonneg _))


private theorem ubTriangle (f g u v : ℕ → ℝ) (L : ℕ) :
    rowError f g L ≤ ubNorm (fun s => f s - u s) L + rowError u v L +
      ubNorm (fun s => g s - v s) L := by
  refine le_trans ?_ (add_le_add le_rfl (ubExtend_le g v L))
  unfold rowError ubNorm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [abs_sub_comm (extendRow g s)]
  exact (abs_sub_le _ (extendRow v s) _).trans
    (add_le_add (abs_sub_le _ (u s) _) le_rfl)

/- The quadratic cost is absorbed by using mixing at exponent D+2. -/
private theorem ubCost_le {B h n : ℕ} (hB : B+1 ≤ n) (hh : h ≤ n) :
    ubCost B h ≤ (5 * (1 + (2:ℝ)^B)) * n^2 := by
  have hw : ((3*h+B+1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by
    exact_mod_cast (by omega : 3*h+B+1 ≤ 5*n)
  have ht : 1 + ((h * 2^B : ℕ) : ℝ) ≤ (1 + (2:ℝ)^B) * n := by
    rw [add_mul, one_mul, mul_comm ((2:ℝ)^B)]
    exact_mod_cast Nat.add_le_add (show 1 ≤ n by omega) (Nat.mul_le_mul_right (2^B) hh)
  exact (mul_le_mul hw ht (by positivity) (by positivity)).trans_eq (by ring)

private theorem ubExp {c : ℝ} (hc : 0 < c) {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ 100*j)
    (K : ℕ) :
    Real.exp (-c * j) ≤ ((K.factorial : ℝ) / (c / 100)^K) / (n:ℝ)^K := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hjr : (n:ℝ) ≤ 100 * j := by exact_mod_cast hj
  have hfac : (0:ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have he := (Real.pow_div_factorial_le_exp ((c / 100) * n) (by positivity) K).trans
    (Real.exp_le_exp.mpr (show (c/100) * n ≤ c * j by
      linarith [mul_le_mul_of_nonneg_left hjr hc.le]))
  rw [mul_pow, div_le_iff₀ hfac] at he
  rw [neg_mul, Real.exp_neg, div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact he.trans_eq (mul_comm _ _)

private theorem ubScale {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hs : n ≤ 20*d)
    (K : ℕ) {A : ℝ} (ha : 0 < A) :
    A / (d:ℝ)^K ≤ A * 20^K / (n:ℝ)^K := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : (n:ℝ) ≤ 20*d := by exact_mod_cast hs
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr K) ha.le

private theorem ubCancel {n : ℕ} (hn : 1 ≤ n) (D : ℕ) (W X : ℝ) :
    W * n^2 * (X / (n:ℝ)^(D+2)) = W * X / n^D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [pow_add]
  field_simp

/- At both cuts, 19n/20 and 23n/25 rounded down, use (3)
   per prefix sum. Remove late restrictions at the earlier cut. -/
theorem uniform_bound (algebra : WordLaws) (tails : GeomBounds)
    (mixing : Mixing) : ∃ B : ℕ, UniformBound B := by
  obtain ⟨C, c, hC, hc, ht⟩ := ubTails_exists tails
  obtain ⟨B, hb⟩ := ubBarrier tails hc ht
  refine ⟨B, hb, ?_⟩
  intro D
  let K := D+2
  obtain ⟨A, ha, hm⟩ := mixing K
  let W := 5 * (1 + (2:ℝ)^B)
  let X := C * ((K.factorial : ℝ) / (c/100)^K)
  let Y := A * 20^K
  have hW : 0 < W := by dsimp [W]; positivity
  have hX : 0 < X := by
    have : (0:ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos _
    dsimp [X]
    positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  refine ⟨W*X + W*Y + W*X, by positivity, 1000*(B+1), by omega, ?_⟩
  intro n hn m L
  let k := 23*n/25
  let h := 19*n/20
  let d := n+1-h
  have hB : B+1 ≤ n := by omega
  have hp : 1 ≤ n := by omega
  have hk : k ≤ h := by unfold k h; omega
  have hh : h ≤ n := by unfold h; omega
  have hs : 8*(n+1) + 5*B ≤ 9*k := by unfold k; omega
  have hj : n ≤ 100*(h-k) := by unfold h k; omega
  have hd : 2 ≤ d := by unfold d h; omega
  have hd' : n ≤ 20*d := by unfold d h; omega
  have hl (a : ℕ) (h₁ : n ≤ a) (h₂ : a ≤ n+1) :
      ubNorm (fun s => V B a m s - ubU B h a m s) L ≤ W*X / n^D := by
    apply (ubLate_le algebra ht hk (hh.trans h₁) (by omega) m L).trans
    have he : C * Real.exp (-c * ((h-k : ℕ) : ℝ)) ≤ X / n^K := by
      rw [show X = C * ((K.factorial : ℝ) / (c/100)^K) from rfl, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ubExp hc hp hj K) hC.le
    exact (mul_le_mul (ubCost_le hB (hk.trans hh)) he (by positivity) (by positivity)).trans_eq
      (ubCancel hp D W X)
  have hu : rowError (ubU B h (n+1) m) (ubU B h n m) L ≤ W*Y / n^D := by
    apply (ubMix algebra (d := d) (by unfold d; omega) hd (by omega) m L).trans
    have he := (hm d hd L).trans (ubScale hd hp hd' K ha)
    have hr : 0 ≤ (∑ z ∈ Finset.range (3^d), rowError (P d z) (P (d-1) z) L) / 3^d :=
      div_nonneg (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun s _ => abs_nonneg _)
        (by positivity)
    exact (mul_le_mul (ubCost_le hB hh) he hr (by positivity)).trans_eq (ubCancel hp D W Y)
  rw [add_div, add_div]
  exact (ubTriangle _ _ (ubU B h (n+1) m) (ubU B h n m) L).trans
    (add_le_add (add_le_add (hl (n+1) (by omega) le_rfl) hu) (hl n le_rfl (by omega)))

/- 7. A fixed class and its central lower bound. Section 4. -/

def GoodClass (B : ℕ) : Prop :=
  ∃ N m₀ n₁ : ℕ, 1 ≤ N ∧ ¬ 3 ∣ m₀ ∧ N ≤ n₁ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, m ≡ m₀ [MOD 3 ^ N] → ∀ n : ℕ, n₁ ≤ n →
    ∀ s : ℕ, |(s : ℝ) - 2 * n| ≤ Real.sqrt n → c / Real.sqrt n ≤ V B n m s

theorem V_total (algebra : WordLaws) (B n s : ℕ) :
    (∑ z : ZMod (3 ^ n), V B n z.val s) =
      3 ^ n * mass n s (guardWord B) := by
  let W := event n s (guardWord B)
  have hf (z : ZMod (3 ^ n)) : event n s (fun w => guardWord B w ∧ hit z.val w) =
      W.filter fun w => residue n w = z := by
    ext w
    simp only [W, Finset.mem_filter, event_mem]
    by_cases hw : w ∈ words n s
    · rw [hit_residue ((algebra.1 _ _ _).mp hw).1, ZMod.natCast_zmod_val]
      tauto
    · tauto
  have hs := Finset.sum_fiberwise W (residue n) (fun _ => weight s)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  unfold V mass
  simp only [hf, ← Finset.mul_sum]
  exact congrArg ((3 : ℝ) ^ n * ·) hs

def width (B n : ℕ) := 3 * n + B + 1

def rowMass (B n m : ℕ) : ℝ := ∑ s ∈ Finset.range (width B n), V B n m s

theorem V_nonneg (B n m s : ℕ) : 0 ≤ V B n m s := by
  unfold V mass weight
  positivity

theorem V_support (algebra : WordLaws) {B n m s : ℕ} (hs : width B n ≤ s) :
    V B n m s = 0 := by
  have he : event n s (fun w => guardWord B w ∧ hit m w) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw, hg, _⟩ := event_mem.mp hw
    obtain ⟨hl, hsum⟩ := (algebra.1 _ _ _).mp hw
    unfold width at hs
    cases w with
    | nil => simp [steps] at hsum; omega
    | cons r w =>
      have h := (hg _ (show 1 ≤ (r :: w).length by simp) le_rfl).2
      simp only [prefixSum, Nat.sub_self, List.drop_zero] at h
      omega
  unfold V mass
  rw [he]
  simp

private theorem num_unit (w : List ℕ) (h : 0 < w.length) : ¬ 3 ∣ num w := by
  induction w with
  | nil => simp at h
  | cons r w ih =>
    by_cases hw : 0 < w.length
    · intro he
      rw [num] at he
      have h1 := (Nat.dvd_add_iff_left (dvd_pow_self 3 hw.ne')).mpr he
      exact ih hw (((show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_left h1)
    · cases w with
      | nil => simp [num]
      | cons => simp at hw

theorem initial_class (algebra : WordLaws) {B : ℕ} (uniform : UniformBound B)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ m₀ : ℕ, ¬ 3 ∣ m₀ ∧ ∀ m : ℕ, m ≡ m₀ [MOD 3 ^ N] → 1 / 2 ≤ rowMass B N m := by
  have h : (∑ _ : ZMod (3 ^ N), (1 / 2 : ℝ)) ≤ ∑ z : ZMod (3 ^ N), rowMass B N z.val := by
    unfold rowMass
    rw [Finset.sum_comm]
    simp only [V_total algebra, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (uniform.1 N) (by positivity)
  obtain ⟨z, _, hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  refine ⟨z.val, ?_, ?_⟩
  · intro hd
    have he (s : ℕ) : event N s (fun w => guardWord B w ∧ hit z.val w) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, _, hh⟩ := event_mem.mp hw
      have hl := ((algebra.1 _ _ _).mp hw).1
      have hw' : 0 < w.length := by omega
      have hdv := hh.dvd_iff (dvd_pow_self 3 hw'.ne')
      exact num_unit w hw' (hdv.mp (dvd_mul_of_dvd_right hd _))
    simp [rowMass, V, mass, he] at hz
    norm_num at hz
  · intro m hm
    have hm' : rowMass B N m = rowMass B N z.val := by
      apply Finset.sum_congr rfl
      intro s _
      have he : event N s (fun w => guardWord B w ∧ hit m w) =
          event N s (fun w => guardWord B w ∧ hit z.val w) := by
        ext w
        simp only [event_mem]
        by_cases hw : w ∈ words N s
        · have hl := ((algebra.1 _ _ _).mp hw).1
          rw [hit_residue hl, hit_residue hl, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm]
        · tauto
      unfold V mass
      rw [he]
    exact hm'.symm ▸ hz

theorem V_partial (algebra : WordLaws) (B n m L : ℕ) :
    (∑ s ∈ Finset.range L, V B n m s) ≤ rowMass B n m := by
  by_cases h : L ≤ width B n
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun _ _ _ => V_nonneg _ _ _ _)
  · have h' := Finset.sum_range_add_sum_Ico (V B n m) (le_of_not_ge h)
    rw [← h', Finset.sum_eq_zero (s := Finset.Ico (width B n) L)
      (fun s hs => V_support algebra (Finset.mem_Ico.mp hs).1), add_zero]
    exact le_rfl

def smallError (B N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ m L : ℕ,
    rowError (V B (n+1) m) (V B n m) L ≤ 1 / (n : ℝ) ^ 7

theorem choose_N {B : ℕ} (uniform : UniformBound B) :
    ∃ N : ℕ, 8 ≤ N ∧ smallError B N := by
  obtain ⟨C, _, n₀, _, h⟩ := uniform.2 8
  obtain ⟨D, hD⟩ := exists_nat_gt C
  refine ⟨8 + n₀ + D, by omega, ?_⟩
  intro n hn m L
  have hn' : 0 < n := by omega
  have hd : C ≤ (n : ℝ) := hD.le.trans (by exact_mod_cast (show D ≤ n by omega))
  refine (h n (by omega) m L).trans ?_
  calc
    _ ≤ (n : ℝ) / (n : ℝ) ^ 8 := div_le_div_of_nonneg_right hd (by positivity)
    _ = _ := by field_simp

private theorem margin_step (x : ℝ) (h : 8 ≤ x) :
    1 / 4 + 1 / (x + 1) + 1 / x ^ 7 ≤
      (1 - 1 / x ^ 3) * (1 / 4 + 1 / x) := by
  have hx : 0 < x := by linarith
  have h1 : 1 / x ^ 7 ≤ 1 / x ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 : 1 / 4 + 1 / x ≤ 1 := by field_simp; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / x ^ 3 by positivity)
  have h4 : 1 / (x+1) + 2 / x ^ 3 ≤ 1 / x := by
    field_simp
    nlinarith
  rw [show 2 / x ^ 3 = 1 / x ^ 3 + 1 / x ^ 3 by ring] at h4
  linarith

theorem persistent_mass (algebra : WordLaws) {B N m : ℕ} (hN : 8 ≤ N)
    (err : smallError B N) (hm : 1 / 2 ≤ rowMass B N m)
    (k : ℕ) (hk : N ≤ k) : 1 / 4 + 1 / (k : ℝ) ≤ rowMass B k m := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) hN'
    linarith
  | succ n hn ih =>
    have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
    have hp : 0 < (n : ℝ) := by linarith
    let L := n ^ 3 + width B n + 1
    have hl : 1 - 1 / (n : ℝ) ^ 3 ≤ 1 - weight (n ^ 3) := by
      unfold weight
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (Nat.lt_two_pow_self (n := n ^ 3)).le)) _
    have hpos : 0 ≤ 1 - weight (n ^ 3) := by
      rw [← weight_sum]
      exact Finset.sum_nonneg fun i _ => weight_nonneg _
    have hmass := extend_mass (V B n m) (V_nonneg _ _ _) (width B n) (n ^ 3)
    have hlow := (mul_le_mul hl ih (by positivity) hpos).trans hmass
    have hu : (∑ s ∈ Finset.range L, extendRow (V B n m) s) -
        (∑ s ∈ Finset.range L, V B (n+1) m s) ≤ 1 / (n : ℝ) ^ 7 := by
      rw [← Finset.sum_sub_distrib]
      refine le_trans ?_ (err n hn m L)
      exact Finset.sum_le_sum fun s _ => by rw [abs_sub_comm]; exact le_abs_self _
    have hh := (margin_step n h8).trans hlow
    push_cast
    change 1 / 4 + 1 / ((n : ℝ) + 1) + 1 / (n : ℝ) ^ 7 ≤
      ∑ s ∈ Finset.range L, extendRow (V B n m) s at hh
    linarith only [hh, hu, V_partial algebra B (n+1) m L]

def kernel (j t s : ℕ) : ℝ := if j ≤ s then geom t (s-j) else 0

theorem kernel_step (j t s : ℕ) :
    kernel j (t+1) s = extendRow (kernel j t) s := by
  by_cases h : j ≤ s
  · rw [kernel, if_pos h, geom_step]
    unfold extendRow
    calc
      _ = ∑ i ∈ Finset.range (s-j), weight (i+1) * kernel j t (s - (i+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        rw [kernel, if_pos (by omega), show s-j-(i+1) = s-(i+1)-j by omega]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.sub_le s j))
        intro i hi hn
        rw [Finset.mem_range] at hi hn
        simp [kernel, show ¬ j ≤ s - (i+1) by omega]
  · rw [kernel, if_neg h, extendRow]
    symm
    exact Finset.sum_eq_zero fun i _ => by simp [kernel, show ¬ j ≤ s - (i+1) by omega]

def smoothed (f : ℕ → ℝ) (W t s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range W, f j * kernel j t s

theorem smooth_step (f : ℕ → ℝ) (W t s : ℕ) :
    smoothed f W (t+1) s = extendRow (smoothed f W t) s := by
  simp only [smoothed, kernel_step, extendRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem smooth_zero (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (W s : ℕ) :
    smoothed f W 0 s ≤ f s := by
  have h (j : ℕ) : f j * kernel j 0 s = if j = s then f j else 0 := by
    rcases lt_trichotomy j s with h | h | h
    · simp [kernel, h.le, geom, words, show s-j ≠ 0 by omega, h.ne]
    · subst j; simp [kernel, geom, words, weight]
    · simp [kernel, h.not_ge, h.ne']
  simp only [smoothed, h, Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact hf _

theorem smooth_error {B N : ℕ} (hN : 8 ≤ N) (err : smallError B N)
    (m k : ℕ) (hk : N ≤ k) (t s : ℕ) :
    smoothed (V B k m) (width B k) t s ≤ V B (k+t) m s + t / (k : ℝ) ^ 7 := by
  induction t generalizing s with
  | zero =>
    simpa using smooth_zero (V B k m) (V_nonneg _ _ _) (width B k) s
  | succ t ih =>
    have hk' : 0 < k := by omega
    have h₁ : extendRow (V B (k+t) m) s - V B (k+t+1) m s ≤ 1 / (k : ℝ) ^ 7 := by
      have he := err (k+t) (by omega) m (s+1)
      unfold rowError at he
      rw [Finset.sum_range_succ] at he
      have hh := (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans he
      rw [abs_sub_comm] at hh
      refine (le_abs_self _).trans (hh.trans (one_div_le_one_div_of_le (by positivity) ?_))
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.le_add_right k t)) 7
    rw [smooth_step, ← add_assoc, Nat.cast_succ, add_div]
    calc
      _ ≤ ∑ i ∈ Finset.range s, weight (i+1) *
            (V B (k+t) m (s - (i+1)) + t / (k : ℝ) ^ 7) :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ih _) (weight_nonneg _)
      _ = extendRow (V B (k+t) m) s + (1 - weight s) * (t / (k : ℝ) ^ 7) := by
        simp only [mul_add, Finset.sum_add_distrib, extendRow, ← Finset.sum_mul, weight_sum]
      _ ≤ extendRow (V B (k+t) m) s + t / (k : ℝ) ^ 7 := by
        exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
          (sub_le_self _ (weight_nonneg _)))
      _ ≤ _ := by linarith

theorem fourth_root (n : ℕ) :
    n.sqrt.sqrt ^ 4 ≤ n ∧ n < (n.sqrt.sqrt + 1) ^ 4 := by
  have h (x : ℕ) : x ^ 4 = x * x * (x * x) := by ring
  rw [h, h]
  exact ⟨Nat.le_sqrt.mp (Nat.le_sqrt.mp le_rfl),
    Nat.sqrt_lt.mp (Nat.sqrt_lt.mp (Nat.lt_succ_self _))⟩

private theorem cut_size {k n : ℕ} (hk : 8 ≤ k) (hn : k ^ 4 ≤ n) :
    4 * k ≤ n ∧ k ^ 2 ≤ n - k := by
  have h : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h' : k ^ 2 + 4 * k ≤ k ^ 3 := by
    nlinarith [Nat.mul_le_mul_right (k ^ 2) hk]
  omega

theorem smooth_window {k n s j : ℕ} (hk : 8 ≤ k) (hn : k ^ 4 ≤ n)
    (hs : |(s : ℝ) - 2 * n| ≤ Real.sqrt n) (hj : j ≤ 4 * k) :
    j ≤ s ∧ |((s-j : ℕ) : ℝ) - 2 * (↑(n-k : ℕ) : ℝ)| ≤ 4 * Real.sqrt (n-k : ℕ) := by
  obtain ⟨hkn, ht⟩ := cut_size hk hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₂ : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hs' := abs_le.mp hs
  have hjs : j ≤ s := by
    have : (n : ℝ) ≤ s := by linarith
    exact (hj.trans hkn).trans (by exact_mod_cast this)
  have hk' : (k : ℝ) ≤ Real.sqrt (n-k : ℕ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast ht)
  have hn' : Real.sqrt n ≤ 2 * Real.sqrt (n-k : ℕ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast (show n ≤ 2 ^ 2 * (n-k) by omega)
  have hj' : (j : ℝ) ≤ 4 * k := by exact_mod_cast hj
  refine ⟨hjs, ?_⟩
  rw [Nat.cast_sub hjs]
  rw [Nat.cast_sub (by omega : k ≤ n)] at hk' hn' ⊢
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem smoothing_cost {c : ℝ} {k n : ℕ} (hc : 0 < c)
    (hk : 8 ≤ k) (hc' : 512 / c ≤ k)
    (hn : k ^ 4 ≤ n) (hn' : n < (k+1) ^ 4) :
    (↑(n-k : ℕ) : ℝ) / (k : ℝ) ^ 7 ≤ (c / 8) / Real.sqrt n := by
  have hkn := (cut_size hk hn).1
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : (n : ℝ) ≤ 16 * (k : ℝ) ^ 4 := by
    have h₁ : (n : ℝ) ≤ ((k : ℝ)+1) ^ 4 := by exact_mod_cast hn'.le
    have h₂ : (k : ℝ) + 1 ≤ 2 * k := by
      have : (8 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    apply h₁.trans
    exact (pow_le_pow_left₀ (by positivity) h₂ 4).trans (by norm_num [mul_pow])
  have hs : Real.sqrt n ≤ 4 * (k : ℝ) ^ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have ht : (↑(n-k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 16 * (k : ℝ) ^ 4 * (4 * (k : ℝ) ^ 2) :=
      mul_le_mul (ht.trans hu) hs (by positivity) (by positivity)
    _ = 512 * ((k : ℝ) ^ 6 / 8) := by ring
    _ ≤ k * c * ((k : ℝ) ^ 6 / 8) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hc') (by positivity)
    _ = _ := by ring

/- In the application of the uniform bound, k is at least N,
   and N is at least the threshold supplied for exponent eight. -/
theorem local_bound (algebra : WordLaws) (tails : GeomBounds)
    (B : ℕ) (uniform : UniformBound B) : GoodClass B := by
  obtain ⟨N, hN, err⟩ := choose_N uniform
  obtain ⟨m₀, hm₀, hm⟩ := initial_class algebra uniform N (by omega)
  obtain ⟨c, hc, n₂, hn₂, hz⟩ := tails.2.2.2.2 4 (by norm_num)
  obtain ⟨D, hD⟩ := exists_nat_gt (512 / c)
  let T₀ := N + B + n₂ + D
  have hT : N ≤ T₀ := by dsimp [T₀]; omega
  have hT' : T₀ ≤ T₀ ^ 4 := by
    simpa using Nat.pow_le_pow_right (show 0 < T₀ by omega) (by decide : 1 ≤ 4)
  refine ⟨N, m₀, T₀ ^ 4, by omega, hm₀, hT.trans hT', c/8, by positivity, ?_⟩
  intro m hclass n hn s hs
  let k := n.sqrt.sqrt
  have hk : T₀ ≤ k := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    rw [show T₀ * T₀ * (T₀ * T₀) = T₀ ^ 4 by ring]
    exact hn
  have hk' : 8 ≤ k := by omega
  have hb : B ≤ k := by dsimp [T₀] at hk; omega
  have hk₂ : n₂ ≤ k := by dsimp [T₀] at hk; omega
  have hkc : 512 / c ≤ k := hD.le.trans (by
    exact_mod_cast (show D ≤ k by dsimp [T₀] at hk; omega))
  have hl : k ^ 4 ≤ n := (fourth_root n).1
  have hu : n < (k+1) ^ 4 := (fourth_root n).2
  have hkn := (cut_size hk' hl).1
  have hm' := persistent_mass algebra hN err (hm m hclass) k (hT.trans hk)
  have hstep (j : ℕ) (hj : j ∈ Finset.range (width B k)) :
      c / Real.sqrt n ≤ kernel j (n-k) s := by
    have hw := Finset.mem_range.mp hj
    unfold width at hw
    have hj' : j ≤ 4 * k := by omega
    obtain ⟨hj₁, hj₂⟩ := smooth_window hk' hl hs hj'
    rw [kernel, if_pos hj₁]
    refine le_trans ?_ (hz (n-k) (by omega) _ hj₂)
    have ht : 0 < n-k := by omega
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k))
  have hlow : (1 / 4) * (c / Real.sqrt n) ≤
      smoothed (V B k m) (width B k) (n-k) s := by
    have hh : 1 / 4 ≤ rowMass B k m := (le_add_of_nonneg_right (by positivity)).trans hm'
    refine (mul_le_mul_of_nonneg_right hh (show 0 ≤ c / Real.sqrt n by positivity)).trans ?_
    rw [rowMass, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hstep j hj) (V_nonneg _ _ _ _)
  have he := hlow.trans (smooth_error hN err m k (hT.trans hk) (n-k) s)
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at he
  have cost := smoothing_cost hc hk' hkc hl hu
  rw [show 1 / 4 * (c / Real.sqrt n) = 2 * (c / 8 / Real.sqrt n) by ring] at he
  linarith only [he, cost]

/- 8. Distinct legal predecessors and the absolute constant. Section 5. -/

def oddVisits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, b => b % 2 + oddVisits t (T b)

theorem halve_all (i b : ℕ) : T^[i] (2 ^ i * b) = b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_right_comm, T]
    simpa using ih

theorem skip_halves (i b t : ℕ) : oddVisits (t+i) (2 ^ i * b) = oddVisits t b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ, oddVisits, pow_succ, mul_right_comm, T]
    simpa using ih

def legal (m : ℕ) (w : List ℕ) (b : ℕ) : Prop :=
  0 < b ∧ b % 2 = 1 ∧ 2 ^ steps w * m = 3 ^ w.length * b + num w ∧
    T^[steps w + w.length] b = m ∧ oddVisits (steps w + w.length) b = w.length

theorem legal_word {m : ℕ} (hm : 0 < m) (ho : m % 2 = 1)
    (w : List ℕ) (hw : hit m w) : ∃ b, legal m w b := by
  induction w with
  | nil => exact ⟨m, by simp [legal, steps, num, hm, ho, oddVisits]⟩
  | cons r w ih =>
    unfold hit at hw
    rw [steps, num, List.length_cons, pow_add 2, mul_assoc, pow_succ 3] at hw
    have prev : hit m w := by
      have h := hw.of_dvd (dvd_mul_right (3 ^ w.length) 3)
      have h' : 2 ^ (r+1) * (2 ^ steps w * m) ≡ 2 ^ (r+1) * num w
          [MOD 3 ^ w.length] := by
        exact h.trans (by simp [Nat.ModEq])
      exact h'.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow _ _)
    obtain ⟨b, hb, _, he, ht, hc⟩ := ih prev
    rw [he, mul_add, mul_left_comm (2 ^ (r+1)) (3 ^ w.length), add_comm
      (3 ^ w.length * (2 ^ (r+1) * b))] at hw
    have hdiv : 3 ∣ 2 ^ (r+1) * b - 1 := by
      have hpos := Nat.mul_pos (Nat.two_pow_pos (r+1)) hb
      have h := Nat.ModEq.add_left_cancel' _ hw
      have hh : 2 ^ (r+1) * b ≡ 1 [MOD 3] := by
        apply Nat.ModEq.mul_left_cancel' (show 3 ^ w.length ≠ 0 by positivity)
        simpa only [mul_one] using h
      exact (Nat.modEq_iff_dvd' hpos).mp hh.symm
    obtain ⟨c, heq⟩ := hdiv
    have hp := Nat.mul_pos (Nat.two_pow_pos (r+1)) hb
    have H : 3 * c + 1 = 2 ^ (r+1) * b := by omega
    have odd : c % 2 = 1 := by
      rw [pow_succ, mul_right_comm] at H
      omega
    refine ⟨c, by omega, odd, ?_, ?_, ?_⟩
    · rw [steps, num, List.length_cons, pow_add, mul_assoc, he, pow_succ 3,
        mul_add, mul_left_comm (2 ^ (r+1)) (3 ^ w.length), ← H]
      ring
    · rw [steps, List.length_cons, show r + 1 + steps w + (w.length + 1) =
          (steps w + w.length + (r+1)) + 1 by omega, Function.iterate_succ_apply,
        Function.iterate_add_apply, T, if_neg (by omega), H, halve_all, ht]
    · rw [steps, List.length_cons, show r + 1 + steps w + (w.length + 1) =
          (steps w + w.length + (r+1)) + 1 by omega, oddVisits, T, if_neg (by omega), odd, H, skip_halves, hc, add_comm]

def nonreturn (m : ℕ) : Prop := ∀ k : ℕ, 0 < k → T^[k] m ≠ m

theorem equal_times {b m t u : ℕ} (h : nonreturn m)
    (ht : T^[t] b = m) (hu : T^[u] b = m) : t = u := by
  have hle {i j : ℕ} (hi : T^[i] b = m) (hj : T^[j] b = m) : i ≤ j := by
    by_contra! hlt
    apply h (i - j) (by omega)
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hi, hj]
  exact le_antisymm (hle ht hu) (hle hu ht)

theorem legal_unique (algebra : WordLaws) {b m : ℕ} (h : nonreturn m)
    {v w : List ℕ} (hv : legal m v b) (hw : legal m w b) : v = w := by
  obtain ⟨_, _, ev, tv, cv⟩ := hv
  obtain ⟨_, _, ew, tw, cw⟩ := hw
  have et := equal_times h tv tw
  rw [et] at cv
  have el := cv.symm.trans cw
  have es : steps v = steps w := by omega
  rw [es, el] at ev
  exact algebra.2.2.2 v w el es (Nat.add_left_cancel (ev.symm.trans ew))

abbrev starts (a x : ℕ) := {b : ℕ // 0 < b ∧ b ≤ x ∧ ∃ j, T^[j] b = a}

theorem starts_finite (a x : ℕ) : Finite (starts a x) := by
  let f : starts a x → Fin (x + 1) := fun b => ⟨b.val, by have := b.property.2.1; omega⟩
  apply Finite.of_injective f
  intro b c h
  exact Subtype.ext (congrArg Fin.val h)

theorem trivial_bound {a x : ℕ} (ha : 0 < a) (hx : a ≤ x) : 1 ≤ piA a x := by
  let fin := starts_finite a x
  let ne : Nonempty (starts a x) := ⟨⟨a, ha, hx, 0, rfl⟩⟩
  exact Nat.card_pos (α := starts a x)

def selected (B m n s : ℕ) : Finset (List ℕ) :=
  event n s fun w => guardWord B w ∧ hit m w

theorem count_words (algebra : WordLaws) {a m x : ℕ} (hm : 0 < m)
    (ho : m % 2 = 1) (hr : nonreturn m) (ha : ∃ j, T^[j] m = a)
    (B : ℕ) (I : Finset ℕ) (s : ℕ → ℕ)
    (hsize : ∀ n ∈ I, 2 ^ s n * m ≤ 3 ^ n * x) :
    (∑ n ∈ I, (selected B m n (s n)).card) ≤ piA a x := by
  classical
  let W := I.sigma fun n => selected B m n (s n)
  have mem (u : ↥W) : u.val.1 ∈ I ∧ u.val.2.length = u.val.1 ∧
      steps u.val.2 = s u.val.1 ∧ hit m u.val.2 := by
    obtain ⟨hi, hw⟩ := Finset.mem_sigma.mp u.property
    obtain ⟨hw', _, hh⟩ := event_mem.mp hw
    obtain ⟨hl, hs⟩ := (algebra.1 _ _ _).mp hw'
    exact ⟨hi, hl, hs, hh⟩
  choose b hb using fun u : ↥W => legal_word hm ho u.val.2 (mem u).2.2.2
  have ok (u : ↥W) : 0 < b u ∧ b u ≤ x ∧ ∃ j, T^[j] (b u) = a := by
    obtain ⟨hpos, _, he, ht, _⟩ := hb u
    obtain ⟨hi, hl, hs, _⟩ := mem u
    obtain ⟨j, hj⟩ := ha
    refine ⟨hpos, ?_, j + (steps u.val.2 + u.val.2.length), ?_⟩
    · rw [hl, hs] at he
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ u.val.1 by positivity)
      exact (Nat.le_add_right _ _).trans (he.symm.le.trans (hsize _ hi))
    · rw [Function.iterate_add_apply, ht, hj]
  let F : ↥W → starts a x := fun u => ⟨b u, ok u⟩
  have inj : Function.Injective F := by
    intro u v huv
    have he : b u = b v := congrArg Subtype.val huv
    have hu := hb u
    rw [he] at hu
    have hw := legal_unique algebra hr hu (hb v)
    have hn := (mem u).2.1.symm.trans ((congrArg List.length hw).trans (mem v).2.1)
    apply Subtype.ext
    exact Sigma.ext hn (heq_of_eq hw)
  let := starts_finite a x
  have h := Nat.card_le_card_of_injective F inj
  rw [Nat.card_eq_fintype_card (α := ↥W), Fintype.card_coe] at h
  simp only [W, Finset.card_sigma] at h
  exact h

/- Lifting the exponent one base-three digit at a time. -/
theorem four_lift (n : ℕ) :
    ∃ t : ℕ, 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n+1) * (1 + 3 * t) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 3 ^ n * (1 + 3 * t) ^ 2 + (3 ^ n) ^ 2 * (1 + 3 * t) ^ 3, ?_⟩
    rw [pow_succ 3 n, ← mul_assoc, pow_mul, ht, pow_succ 3 (n+1), pow_succ 3 n]
    ring

private theorem next_digit {u : ℕ} (hu : u ≡ 1 [MOD 3]) (M t : ℕ) :
    (1 + M * (1 + 3 * t)) * u ≡ u + M [MOD M * 3] := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hu.symm
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-z - t * (u : ℤ), ?_⟩
  push_cast at hz ⊢
  linear_combination -(M : ℤ) * hz

private theorem digit_choice {u b M : ℕ} (h : u ≡ b [MOD M]) :
    ∃ i : ℕ, i ≤ 2 ∧ u + M * i ≡ b [MOD M * 3] := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp h
  refine ⟨(z % 3).toNat, by omega, Nat.modEq_iff_dvd.mpr ?_⟩
  refine ⟨z / 3, ?_⟩
  push_cast
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ z % 3)]
  have hd : z - z % 3 = 3 * (z / 3) := by omega
  linear_combination hz + (M : ℤ) * hd

theorem power_to_class (n a b : ℕ) (ha : ¬ 3 ∣ a) (hb : b ≡ 1 [MOD 3]) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * 3 ^ n ∧ 2 ^ j * a ≡ b [MOD 3 ^ (n+1)] := by
  induction n with
  | zero =>
    unfold Nat.ModEq at hb
    by_cases h : a % 3 = 1
    · refine ⟨2, by decide, by decide, ?_⟩
      change 4 * a % 3 = b % 3
      omega
    · refine ⟨1, by decide, by decide, ?_⟩
      change 2 * a % 3 = b % 3
      omega
  | succ n ih =>
    obtain ⟨j, hj, hj', he⟩ := ih
    let M := 3 ^ (n+1)
    let d := 2 * 3 ^ n
    obtain ⟨i, hi, hchoice⟩ := digit_choice he
    obtain ⟨t, ht⟩ := four_lift n
    have hd : 3 ∣ M := by exact dvd_pow_self 3 (by omega)
    have hu := (he.of_dvd hd).trans hb
    have shift (k : ℕ) :
        2 ^ (j + k * d) * a ≡ 2 ^ j * a + M * k [MOD M * 3] := by
      induction k with
      | zero => simp [Nat.ModEq]
      | succ k ihk =>
        have hprev : 2 ^ j * a + M * k ≡ 1 [MOD 3] := by
          have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd k)
          simpa using hu.add h0
        rw [Nat.succ_mul, ← add_assoc, pow_add _ (j + k * d), mul_comm _ (2 ^ d),
          mul_assoc, show 2 ^ d = _ from ht, Nat.mul_succ M k, ← add_assoc]
        exact (ihk.mul_left _).trans (next_digit hprev M t)
    refine ⟨j + i * d, by omega, ?_, ?_⟩
    · have hh := Nat.mul_le_mul_right d hi
      dsimp [d] at hh ⊢
      rw [pow_succ]
      omega
    · rw [pow_succ 3 (n+1)]
      exact (shift i).trans hchoice

private theorem odd_preimage {a j n m₀ : ℕ} (ha : 0 < a) (hj : 1 ≤ j)
    (he : 2 ^ j * a ≡ 3 * m₀ + 1 [MOD 3 ^ (n+1)]) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 1 ∧ m ≡ m₀ [MOD 3 ^ n] ∧
      m ≤ 2 ^ j * a ∧ T m = 2 ^ j * a := by
  have hd : 3 ∣ 3 ^ (n+1) := dvd_pow_self 3 (by omega)
  have he' : 1 ≡ 2 ^ j * a [MOD 3] :=
    (he.of_dvd hd).trans Nat.ModEq.modulus_mul_add |>.symm
  have hp := Nat.mul_pos (Nat.two_pow_pos j) ha
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hp).mp he'
  have eq : 2 ^ j * a = 3 * m + 1 := by omega
  have ho : m % 2 = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_one, mul_assoc] at eq
    omega
  refine ⟨m, by omega, ho, ?_, by omega, ?_⟩
  · rw [eq, pow_succ' 3 n] at he
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel' 1 he)
  · rw [T, if_neg (by omega), eq]

private theorem competing_preimages {u v : ℕ} (hne : u ≠ v) (he : T u = T v)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hu : T^[k] u = u) (hv : T^[l] v = v) : False := by
  have hu' : T^[k*l] u = u := Function.IsPeriodicPt.mul_const hu l
  have hv' : T^[k*l] v = v := Function.IsPeriodicPt.const_mul hv k
  have hpos := Nat.mul_pos hk hl
  have h : T^[k*l] u = T^[k*l] v := by
    rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply,
      Function.iterate_succ_apply, he]
  exact hne (hu'.symm.trans (h.trans hv'))

theorem choose_target (n m₀ a : ℕ) (ha : 0 < a) (hd : ¬ 3 ∣ a) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 1 ∧ m ≡ m₀ [MOD 3 ^ n] ∧ nonreturn m ∧
      m ≤ 2 ^ (4 * 3 ^ n) * a ∧ ∃ j, T^[j] m = a := by
  obtain ⟨j, hj, hj', he⟩ := power_to_class n a (3 * m₀ + 1) hd
    Nat.ModEq.modulus_mul_add
  obtain ⟨u, hu, huo, huc, hub, hut⟩ := odd_preimage ha hj he
  by_cases h : nonreturn u
  · refine ⟨u, hu, huo, huc, h, hub.trans ?_, j+1, ?_⟩
    · exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Function.iterate_succ_apply, hut, halve_all]
  unfold nonreturn at h
  push Not at h
  obtain ⟨k, hk, hku⟩ := h
  let d := 2 * 3 ^ n
  have hdpos : 0 < d := by dsimp [d]; positivity
  obtain ⟨t, ht⟩ := four_lift n
  have he' : 2 ^ (d+j) * a ≡ 3 * m₀ + 1 [MOD 3 ^ (n+1)] := by
    have h1 : 2 ^ d ≡ 1 [MOD 3 ^ (n+1)] := by
      rw [show 2 ^ d = _ from ht, add_comm 1 (3 ^ (n+1) * (1 + 3*t))]
      exact Nat.ModEq.modulus_mul_add
    rw [pow_add 2 d j, mul_assoc]
    simpa only [one_mul] using h1.mul he
  obtain ⟨v, hv, hvo, hvc, hvb, hvt⟩ := odd_preimage ha (by omega) he'
  refine ⟨v, hv, hvo, hvc, ?_, hvb.trans ?_, d+j+1, ?_⟩
  · intro l hl hlv
    let z := 2 * (2 ^ j * a)
    have hz : T^[d] v = z := by
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hdpos
      rw [hi, add_comm 1 i, Function.iterate_succ_apply, hvt, hi, pow_add,
        pow_add, pow_one, mul_comm 2 (2 ^ i), mul_assoc, mul_assoc, halve_all]
    have hlz : T^[l] z = z := by
      rw [← hz, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hlv]
    have hne : u ≠ z := by dsimp [z]; omega
    have hte : T u = T z := by rw [hut]; simp [T, z]
    exact competing_preimages hne hte hk hl hku hlz
  · apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    dsimp [d]
    omega
  · rw [Function.iterate_succ_apply, hvt, halve_all]

/- A discrete choice of lengths. The parameter k satisfies
   (4/3)^k ≤ x/m < (4/3)^(k+1). We use k+1 through k+sqrt(k). -/
theorem pick_scale {m x n₁ : ℕ} (hm : 0 < m) (hx : 4 ^ n₁ * m ≤ x) :
    ∃ k : ℕ, n₁ ≤ k ∧ 4 ^ k * m ≤ 3 ^ k * x ∧ 3 ^ (k+1) * x < 4 ^ (k+1) * m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmx : m ≤ x := (Nat.le_mul_of_pos_left m (by positivity : 0 < 4 ^ n₁)).trans hx
  have h1 : 1 ≤ (x : ℝ) / m := (one_le_div hm').mpr (by exact_mod_cast hmx)
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 4 / 3)
  rw [div_pow, div_le_div_iff₀ (by positivity) hm', mul_comm (x : ℝ)] at hlo
  rw [div_pow, div_lt_div_iff₀ hm' (by positivity), mul_comm (x : ℝ)] at hhi
  have H : 3 ^ (k+1) * x < 4 ^ (k+1) * m := by exact_mod_cast hhi
  refine ⟨k, ?_, by exact_mod_cast hlo, H⟩
  by_contra! h
  have hx' := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 4) h)
  have hh := Nat.le_mul_of_pos_left x (by positivity : 0 < 3 ^ (k+1))
  exact (not_le_of_gt H) (hx'.trans (hx.trans hh))

def totalAt (m x n : ℕ) := Nat.log 2 (3 ^ n * x / m)

theorem total_window {m x k n : ℕ} (hm : 0 < m) (hn : k+1 ≤ n)
    (hn' : n ≤ k + k.sqrt) (hl : 4 ^ k * m ≤ 3 ^ k * x)
    (hu : 3 ^ (k+1) * x < 4 ^ (k+1) * m) :
    2 ^ totalAt m x n * m ≤ 3 ^ n * x ∧
    3 ^ n * x < 2 ^ (totalAt m x n + 1) * m ∧
    |(totalAt m x n : ℝ) - 2 * n| ≤ Real.sqrt n := by
  have low : 2 ^ (n+k) * m ≤ 3 ^ n * x := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    rw [hi, show k + i + k = i + 2 * k by omega, pow_add, pow_mul,
      show 2 ^ 2 = (4 : ℕ) by decide, add_comm k i, pow_add, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i) hl
  have high : 3 ^ n * x < 2 ^ (2*n) * m := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_mul, show 2 ^ 2 = (4 : ℕ) by decide, hi, add_comm (k+1) i,
      pow_add 3, pow_add 4, mul_assoc, mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hu (by positivity : 0 < 3 ^ i)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) i))
  have low' := (Nat.le_div_iff_mul_le hm).mpr low
  have high' := (Nat.div_lt_iff_lt_mul hm).mpr high
  have hp : 3 ^ n * x / m ≠ 0 := ne_of_gt ((Nat.two_pow_pos _).trans_le low')
  unfold totalAt
  refine ⟨(Nat.le_div_iff_mul_le hm).mp (Nat.pow_log_le_self 2 hp),
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _), ?_⟩
  have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2) low'
  have h₂ := Nat.log_lt_of_lt_pow hp high'
  have h₃ : (k.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast (Nat.sqrt_le k).trans (show k ≤ n by omega)
  refine le_trans (b := (k.sqrt : ℝ)) ?_ h₃
  rw [abs_le]
  have ha : 2 * (n : ℝ) ≤ (Nat.log 2 (3 ^ n * x / m) : ℝ) + k.sqrt := by
    exact_mod_cast (show 2 * n ≤ Nat.log 2 (3 ^ n * x / m) + k.sqrt by omega)
  have hb : (Nat.log 2 (3 ^ n * x / m) : ℝ) ≤ 2 * n := by exact_mod_cast h₂.le
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.sqrt]

theorem window_sqrt {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k + k.sqrt) :
    Real.sqrt n ≤ 4 * k.sqrt := by
  have h₁ : 1 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have h₂ := Nat.sqrt_le_add k
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by exact_mod_cast (show n ≤ (4 * k.sqrt) ^ 2 by nlinarith)⟩

theorem one_length {B m x k n s : ℕ} {c : ℝ} (hc : 0 < c)
    (hn : 0 < n) (hs : 3 ^ n * x < 2 ^ (s+1) * m)
    (hsq : Real.sqrt n ≤ 4 * k.sqrt)
    (hv : c / Real.sqrt n ≤ V B n m s) :
    c * x ≤ 8 * (m : ℝ) * (k.sqrt : ℝ) * (selected B m n s).card := by
  let Y : ℝ := (selected B m n s).card
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have he : V B n m s = 3 ^ n * Y / 2 ^ s := by
    change (3 : ℝ) ^ n * (Y * (1 / 2 ^ s)) = _
    ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)] at hv
  have hp : c * 2 ^ s ≤ 3 ^ n * Y * (4 * (k.sqrt : ℝ)) :=
    hv.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hsize : (3 : ℝ) ^ n * x ≤ 2 ^ (s+1) * (m : ℝ) := by exact_mod_cast hs.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℝ) ^ n)
  calc
    _ = c * (3 ^ n * (x : ℝ)) := by ring
    _ ≤ c * (2 ^ (s+1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hsize hc.le
    _ = c * 2 ^ s * (2 * (m : ℝ)) := by ring
    _ ≤ 3 ^ n * Y * (4 * (k.sqrt : ℝ)) * (2 * m) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by dsimp [Y]; ring

theorem large_count (algebra : WordLaws) {a m x n₁ B : ℕ} {c : ℝ}
    (hm : 0 < m) (ho : m % 2 = 1) (hr : nonreturn m) (ha : ∃ j, T^[j] m = a)
    (hc : 0 < c) (hn₁ : 1 ≤ n₁)
    (hV : ∀ n : ℕ, n₁ ≤ n → ∀ s : ℕ, |(s : ℝ) - 2 * n| ≤ Real.sqrt n →
      c / Real.sqrt n ≤ V B n m s)
    (hx : 4 ^ n₁ * m ≤ x) : c * x ≤ 8 * (m : ℝ) * piA a x := by
  obtain ⟨k, hk, hl, hu⟩ := pick_scale hm hx
  let I := Finset.Ico (k+1) (k+1+k.sqrt)
  let s := totalAt m x
  have len (n : ℕ) (hn : n ∈ I) : k+1 ≤ n ∧ n ≤ k + k.sqrt := by
    obtain ⟨h, h'⟩ := Finset.mem_Ico.mp hn
    exact ⟨h, by omega⟩
  have siz (n : ℕ) (hn : n ∈ I) :=
    total_window hm (len n hn).1 (len n hn).2 hl hu
  have hcount := count_words algebra hm ho hr ha B I s fun n hn => (siz n hn).1
  have hreal : (∑ n ∈ I, ((selected B m n (s n)).card : ℝ)) ≤ piA a x := by
    exact_mod_cast hcount
  have hi : I.card = k.sqrt := by simp [I, Nat.card_Ico]
  have hp : 0 < (k.sqrt : ℝ) := by
    exact_mod_cast (show 1 ≤ k.sqrt from Nat.le_sqrt.mpr (hn₁.trans hk))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _n ∈ I, c * (x : ℝ) := by rw [Finset.sum_const, hi, nsmul_eq_mul]
    _ ≤ ∑ n ∈ I, 8 * (m : ℝ) * (k.sqrt : ℝ) * (selected B m n (s n)).card := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨h1, h2⟩ := len n hn
      obtain ⟨_, h3, h4⟩ := siz n hn
      exact one_length hc (by omega : 0 < n) h3 (window_sqrt (by omega) h2)
        (hV n (by omega) _ h4)
    _ = 8 * (m : ℝ) * (k.sqrt : ℝ) * ∑ n ∈ I, ((selected B m n (s n)).card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * (m : ℝ) * (k.sqrt : ℝ) * piA a x := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by ring

theorem count_predecessors (algebra : WordLaws) (B : ℕ) (good : GoodClass B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
      ∀ x : ℕ, a ≤ x → κ * x / a ≤ piA a x := by
  obtain ⟨N, m₀, n₁, hN, _, hn₁, c, hc, hv⟩ := good
  let C : ℝ := 2 ^ (4 * 3 ^ N : ℕ)
  let d : ℝ := min (c / 8) (1 / 4 ^ n₁)
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d / C, by positivity, ?_⟩
  intro a ha h3 x hx
  obtain ⟨m, hm, ho, hcl, hr, hsize, hitA⟩ := choose_target N m₀ a ha h3
  have hsize' : (m : ℝ) ≤ C * a := by dsimp [C]; exact_mod_cast hsize
  have hm' : d * x ≤ (piA a x : ℝ) * m := by
    by_cases hl : 4 ^ n₁ * m ≤ x
    · have H := large_count algebra hm ho hr hitA hc (hN.trans hn₁) (hv m hcl) hl
      have hdc : d ≤ c / 8 := min_le_left _ _
      linarith [mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg (α := ℝ) x)]
    · have hs : (x : ℝ) ≤ 4 ^ n₁ * (m : ℝ) := by exact_mod_cast le_of_not_ge hl
      have hp : 1 ≤ (piA a x : ℝ) := by exact_mod_cast trivial_bound ha hx
      have hdd : d ≤ 1 / 4 ^ n₁ := min_le_right _ _
      calc
        _ ≤ 1 / 4 ^ n₁ * (4 ^ n₁ * (m : ℝ)) :=
          mul_le_mul hdd hs (by positivity) (by positivity)
        _ = (m : ℝ) := by field_simp
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hp
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  exact hm'.trans (mul_le_mul_of_nonneg_left hsize' (by positivity))

/- Composition of the eight parts. -/

theorem main_proof : ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, a ≤ x →
    c * x ≤ piA a x := by
  have g := geometric_estimates word_laws
  have e := crossing_bound word_laws g
  have f := fourier_decay word_laws g e
  have mix := mixing_bound word_laws g f
  obtain ⟨B, u⟩ := uniform_bound word_laws g mix
  have good := local_bound word_laws g B u
  obtain ⟨κ, hκ, h⟩ := count_predecessors word_laws B good
  intro a ha hd
  refine ⟨κ / a, by positivity, fun x hx => ?_⟩
  rw [div_mul_eq_mul_div]
  exact h a ha hd x hx

end

end OMA.S_mo_364078
theorem OMA.solution : type_of% @OMA.S_mo_364078.main := OMA.S_mo_364078.main_proof
