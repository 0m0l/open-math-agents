import OMAReductions.R_OeisA5258_conjecture_R2_H2_R1

-- Credit: @zy32tang
/- Use the weights 2^e v₂(c_i) - i at every binary scale, including missing
   bits. The two extreme minimizing indices of the product add separately.
   For the given series they are exactly the two successive truncations of n.
   Monotonicity thus forces consecutive factor edges to meet. Their widths
   have the required divisibility, which bounds each binary remainder of the
   factor degree by the corresponding remainder of n. -/

open Polynomial Finset

namespace BinaryFactor

noncomputable def wt (P : ℚ[X]) (B i : ℕ) : ℤ :=
  (B:ℤ) * padicValRat 2 (P.coeff i) - (i:ℤ)

structure Edge (P : ℚ[X]) (B l r : ℕ) : Prop where
  left : P.coeff l ≠ 0
  right : P.coeff r ≠ 0
  tie : wt P B l = wt P B r
  least : ∀ i, P.coeff i ≠ 0 → wt P B l ≤ wt P B i
  range : ∀ i, P.coeff i ≠ 0 → wt P B i = wt P B l → l ≤ i ∧ i ≤ r

noncomputable def series (n : ℕ) (a : ℕ → ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n+1), C (a k : ℚ) * X^k

def cut (n e : ℕ) := 2^e * (n / 2^e)

/-- Some nonzero summand has valuation no larger than the valuation of a nonzero sum. -/
private lemma val_witness {ι : Type} (S : Finset ι) (d : ι → ℚ)
    (hn : (∑ x ∈ S, d x) ≠ 0) :
    ∃ x ∈ S, d x ≠ 0 ∧ padicValRat 2 (d x) ≤ padicValRat 2 (∑ y ∈ S, d y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert a S ha ih =>
    rw [sum_insert ha] at hn ⊢
    by_cases hrest : (∑ y ∈ S, d y) = 0
    · rw [hrest, add_zero] at hn ⊢
      exact ⟨a, mem_insert_self .., hn, le_rfl⟩
    obtain ⟨x, hx, nz, le⟩ := ih hrest
    by_cases h : d a = 0
    · rw [h, zero_add]
      exact ⟨x, mem_insert_of_mem hx, nz, le⟩
    have low := padicValRat.min_le_padicValRat_add (p := 2) hn
    rcases min_le_iff.mp low with left | right
    · exact ⟨a, mem_insert_self .., h, left⟩
    · exact ⟨x, mem_insert_of_mem hx, nz, le.trans right⟩

/-- A unique term of least valuation cannot cancel. -/
private lemma val_unique {ι : Type} (S : Finset ι) (d : ι → ℚ) (a : ι)
    (ha : a ∈ S) (nz : d a ≠ 0)
    (strict : ∀ x ∈ S, x ≠ a → d x ≠ 0 → padicValRat 2 (d a) < padicValRat 2 (d x)) :
    (∑ x ∈ S, d x) ≠ 0 ∧ padicValRat 2 (∑ x ∈ S, d x) = padicValRat 2 (d a) := by
  classical
  rw [← add_sum_erase S d ha]
  by_cases h : (∑ x ∈ S.erase a, d x) = 0
  · simpa only [h, add_zero, and_true] using nz
  obtain ⟨x, hx, nx, vx⟩ := val_witness _ _ h
  obtain ⟨ne, hxS⟩ := mem_erase.mp hx
  have lt := (strict x hxS ne nx).trans_le vx
  have nsum : d a + (∑ x ∈ S.erase a, d x) ≠ 0 := by
    intro e
    have neg := eq_neg_of_add_eq_zero_left e
    rw [neg, padicValRat.neg] at lt
    exact (lt_irrefl _ lt)
  exact ⟨nsum, padicValRat.add_eq_of_lt nsum nz h lt⟩

/-- The extreme indices of the minimum weight add under convolution. -/
theorem edges_mul {F G : ℚ[X]} {B l r s t : ℕ} (hb : 0 < B)
    (u : Edge F B l r) (v : Edge G B s t) : Edge (F * G) B (l+s) (r+t) := by
  let d (a : ℕ × ℕ) := F.coeff a.1 * G.coeff a.2
  let cost (k : ℕ) (z : ℚ) := (B : ℤ) * padicValRat 2 z - (k : ℤ)
  let base := wt F B l + wt G B s
  have coeff (k : ℕ) : (F * G).coeff k = ∑ a ∈ antidiagonal k, d a :=
    Polynomial.coeff_mul F G k
  have hb' : 0 < (B : ℤ) := by exact_mod_cast hb
  have mono (k : ℕ) {x y : ℚ} (h : padicValRat 2 x ≤ padicValRat 2 y) :
      cost k x ≤ cost k y :=
    sub_le_sub (mul_le_mul_of_nonneg_left h hb'.le) le_rfl
  have add (i j : ℕ) (hi : F.coeff i ≠ 0) (hj : G.coeff j ≠ 0) :
      cost (i+j) (d (i,j)) = wt F B i + wt G B j := by
    simp only [d, cost, wt, padicValRat.mul hi hj, Nat.cast_add]
    ring
  have term {k : ℕ} (a : ℕ × ℕ) (ha : a ∈ antidiagonal k) (hn : d a ≠ 0) :
      base ≤ cost k (d a) ∧
      (cost k (d a) = base → (l ≤ a.1 ∧ a.1 ≤ r) ∧ (s ≤ a.2 ∧ a.2 ≤ t)) := by
    rcases a with ⟨i, j⟩
    have hi : F.coeff i ≠ 0 := left_ne_zero_of_mul hn
    have hj : G.coeff j ≠ 0 := right_ne_zero_of_mul hn
    have hic := u.least i hi
    have hjc := v.least j hj
    have hk : i+j = k := mem_antidiagonal.mp ha
    rw [← hk, add i j hi hj]
    unfold base
    refine ⟨add_le_add hic hjc, fun e => ?_⟩
    exact ⟨u.range i hi (by omega), v.range j hj (by omega)⟩
  have extreme (i j : ℕ) (ends : i = l ∧ j = s ∨ i = r ∧ j = t)
      (hi : F.coeff i ≠ 0) (hj : G.coeff j ≠ 0)
      (eqi : wt F B i = wt F B l) (eqj : wt G B j = wt G B s) :
      (F * G).coeff (i+j) ≠ 0 ∧ wt (F * G) B (i+j) = base := by
    have e : cost (i+j) (d (i,j)) = base := by rw [add i j hi hj, eqi, eqj]
    have strict (a : ℕ × ℕ) (ha : a ∈ antidiagonal (i+j))
        (ne : a ≠ (i,j)) (nz : d a ≠ 0) :
        padicValRat 2 (d (i,j)) < padicValRat 2 (d a) := by
      by_contra! h
      have le := (mono (i+j) h).trans e.le
      have bounds := (term a ha nz).2 (le_antisymm le (term a ha nz).1)
      have sum : a.1 + a.2 = i+j := mem_antidiagonal.mp ha
      apply ne
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    obtain ⟨nz, val⟩ := val_unique (antidiagonal (i+j)) d (i,j)
      (mem_antidiagonal.mpr rfl) (mul_ne_zero hi hj) strict
    unfold wt
    rw [coeff, val]
    exact ⟨nz, e⟩
  have all (k : ℕ) (hk : (F * G).coeff k ≠ 0) :
      base ≤ wt (F * G) B k ∧ (wt (F * G) B k = base → l+s ≤ k ∧ k ≤ r+t) := by
    have hn := hk
    rw [coeff] at hn
    obtain ⟨a, ha, nz, val⟩ := val_witness _ _ hn
    have le : cost k (d a) ≤ wt (F * G) B k := by
      unfold wt
      rw [coeff]
      exact mono k val
    obtain ⟨lower, bounds⟩ := term a ha nz
    refine ⟨lower.trans le, fun h => ?_⟩
    have := bounds (le_antisymm (le.trans h.le) lower)
    have sum : a.1 + a.2 = k := mem_antidiagonal.mp ha
    omega
  obtain ⟨hl, el⟩ := extreme l s (Or.inl ⟨rfl, rfl⟩) u.left v.left rfl rfl
  obtain ⟨hr, er⟩ := extreme r t (Or.inr ⟨rfl, rfl⟩) u.right v.right u.tie.symm v.tie.symm
  exact ⟨hl, hr, el.trans er.symm, fun k hk => el.le.trans (all k hk).1,
    fun k hk e => (all k hk).2 (e.trans el)⟩

private lemma trunc_coeff (n : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    (series n a).coeff i = if i ≤ n then (a i : ℚ) else 0 := by
  simp [series, finsetSum_coeff]

private lemma trunc_le (n f : ℕ) : cut n f ≤ n :=
  Nat.mul_div_le n (2^f)

/-- Restoring a bit either leaves the truncation fixed or adds its full place value. -/
private lemma trunc_jump (n f : ℕ) :
    cut n f = cut n (f+1) ∨ cut n f = cut n (f+1) + 2^f := by
  have div : n / 2^(f+1) = n / 2^f / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have cases : n / 2^f = 2 * (n / 2^(f+1)) ∨ n / 2^f = 2 * (n / 2^(f+1)) + 1 := by
    rw [div]
    omega
  rcases cases with h | h
  · left
    unfold cut
    rw [h, pow_succ]
    ring
  · right
    unfold cut
    rw [h, pow_succ]
    ring

/-- The closed intervals between successive truncations cover every index. -/
private lemma trunc_cover {n i : ℕ} (hi : i ≤ n) :
    ∃ f, cut n (f+1) ≤ i ∧ i ≤ cut n f := by
  suffices ∀ j : ℕ, cut n j ≤ i → ∃ f, cut n (f+1) ≤ i ∧ i ≤ cut n f by
    apply this n
    simp [cut, Nat.div_eq_of_lt (Nat.lt_two_pow_self (n := n))]
  intro j
  induction j with
  | zero =>
    intro hzero
    exact ⟨0, (trunc_le n 1).trans (by simpa [cut] using hzero),
      by simpa [cut] using hi⟩
  | succ j ih =>
    intro h
    rcases le_total i (cut n j) with h' | h'
    · exact ⟨j, h, h'⟩
    · exact ih h'

/-- The adjacent weights decrease up to the chosen bit and increase thereafter
along the chain from the left endpoint 0 to the right endpoint n. -/
private lemma trunc_minimum (n e : ℕ) (W : ℕ → ℤ)
    (step : ∀ f : ℕ, cut n f = cut n (f+1) ∨
      W (cut n f) = W (cut n (f+1)) + (2:ℤ)^e - (2:ℤ)^f) :
    W (cut n (e+1)) = W (cut n e) ∧
      ∀ f, cut n f = cut n (e+1) ∨ cut n f = cut n e ∨ W (cut n (e+1)) < W (cut n f) := by
  have tie : W (cut n (e+1)) = W (cut n e) := by
    rcases step e with h | h
    · exact congrArg W h.symm
    · omega
  refine ⟨tie, fun f => ?_⟩
  rcases le_or_gt f e with h | h
  · right
    rw [tie]
    induction h using Nat.decreasingInduction with
    | self => exact Or.inl rfl
    | of_succ j hj ih =>
      rcases step j with flat | rise
      · rw [flat]
        exact ih
      · right
        have lt : (2:ℤ)^j < (2:ℤ)^e := pow_lt_pow_right₀ (by norm_num) hj
        have hle : W (cut n e) ≤ W (cut n (j+1)) :=
          ih.elim (fun h => (congrArg W h.symm).le) le_of_lt
        omega
  · have ge : e+1 ≤ f := h
    clear h
    induction ge with
    | refl => exact Or.inl rfl
    | @step j hj ih =>
      rcases step j with flat | rise
      · rw [← flat]
        exact ih
      · right
        right
        have lt : (2:ℤ)^e < (2:ℤ)^j := pow_lt_pow_right₀ (by norm_num) hj
        have hle : W (cut n (e+1)) ≤ W (cut n j) := by
          rcases ih with h | h | h
          · exact (congrArg W h.symm).le
          · rw [h, tie]
          · exact h.le
        change W (cut n (e+1)) < W (cut n (j+1))
        omega

theorem binary_edge (n : ℕ) (a : ℕ → ℕ) (pos : ∀ k ≤ n, 0 < a k)
    (shape : ∀ e h m : ℕ, n = 2 ^ (e + 1) * h + m → 2 ^ e ≤ m → m < 2 * 2 ^ e →
      let A := 2 ^ (e + 1) * h
      let B := 2 ^ e
      let s := (Nat.digits 2 h).sum
      (a A).factorization 2 = s ∧ (a (A+B)).factorization 2 = s+1 ∧
        ∀ t : ℕ, 0 < t → t < B → B * s + t < B * (a (A+t)).factorization 2)
    (e : ℕ) : Edge (series n a) (2^e) (cut n (e+1)) (cut n e) := by
  let W := wt (series n a) (2^e)
  have val (i : ℕ) (hi : i ≤ n) :
      padicValRat 2 ((series n a).coeff i) = ((a i).factorization 2 : ℤ) := by
    rw [trunc_coeff, if_pos hi, padicValRat.of_nat, Nat.factorization_def _ Nat.prime_two]
  -- On a nonempty segment the right valuation rises by one. Every interior
  -- valuation is at least the right one, hence its weight is strictly larger.
  have segment (f : ℕ) : cut n f = cut n (f+1) ∨
      (W (cut n f) = W (cut n (f+1)) + (2:ℤ)^e - (2:ℤ)^f ∧
        ∀ i, cut n (f+1) < i → i < cut n f → W (cut n f) < W i) := by
    rcases trunc_jump n f with flat | jump
    · exact Or.inl flat
    right
    let h := n / 2^(f+1)
    let m := n % 2^(f+1)
    have hm : n = cut n (f+1) + m := (Nat.div_add_mod n (2^(f+1))).symm
    have lo : 2^f ≤ m := by have := trunc_le n f; omega
    have hi : m < 2 * 2^f := by
      rw [← pow_succ']
      exact Nat.mod_lt _ (by positivity)
    obtain ⟨left, right, interior⟩ := shape f h m hm lo hi
    change (a (cut n (f+1))).factorization 2 = _ at left
    change (a (cut n (f+1) + 2^f)).factorization 2 = _ at right
    rw [← jump] at right
    constructor
    · unfold W wt
      rw [val _ (trunc_le n f), val _ (trunc_le n (f+1)), right, left, jump]
      push_cast
      ring
    · intro i h₁ h₂
      have ht := interior (i - cut n (f+1)) (by omega) (by omega)
      change 2^f * (Nat.digits 2 h).sum + (i - cut n (f+1)) <
        2^f * (a (cut n (f+1) + (i - cut n (f+1)))).factorization 2 at ht
      rw [Nat.add_sub_of_le h₁.le] at ht
      have hval : (a (cut n f)).factorization 2 ≤ (a i).factorization 2 := by
        rw [right]
        apply Nat.succ_le_of_lt
        exact lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt ht) (Nat.zero_le _)
      unfold W wt
      rw [val _ (trunc_le n f), val _ (h₂.le.trans (trunc_le n f))]
      have mul := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hval)
        (Nat.cast_nonneg (α := ℤ) (2^e))
      linarith only [mul, Int.ofNat_lt.mpr h₂]
  obtain ⟨tie, minimal⟩ := trunc_minimum n e W (fun f => (segment f).imp_right And.left)
  have nonzero (f : ℕ) : (series n a).coeff (cut n f) ≠ 0 := by
    rw [trunc_coeff, if_pos (trunc_le n f)]
    exact_mod_cast (pos _ (trunc_le n f)).ne'
  have cases (i : ℕ) (hi : (series n a).coeff i ≠ 0) :
      i = cut n (e+1) ∨ i = cut n e ∨ W (cut n (e+1)) < W i := by
    have hin : i ≤ n := by
      by_contra hn
      exact hi (by rw [trunc_coeff, if_neg hn])
    obtain ⟨f, h₁, h₂⟩ := trunc_cover hin
    rcases h₁.eq_or_lt with h | h₁
    · rw [← h]
      exact minimal (f+1)
    rcases h₂.eq_or_lt with h | h₂
    · rw [h]
      exact minimal f
    right
    right
    rcases segment f with flat | ⟨_, interior⟩
    · omega
    refine lt_of_le_of_lt ?_ (interior i h₁ h₂)
    rcases minimal f with h | h | h
    · rw [h]
    · rw [h, tie]
    · exact h.le
  have ord : cut n (e+1) ≤ cut n e := by
    rcases trunc_jump n e with h | h
    · exact h.ge
    · rw [h]
      exact Nat.le_add_right _ _
  refine ⟨nonzero _, nonzero _, tie, ?_, ?_⟩
  · intro i hi
    change W (cut n (e+1)) ≤ W i
    rcases cases i hi with h | h | h
    · rw [h]
    · rw [h, tie]
    · exact h.le
  · intro i hi eq
    rcases cases i hi with h | h | h
    · rw [h]
      exact ⟨le_rfl, ord⟩
    · rw [h]
      exact ⟨ord, le_rfl⟩
    · exact (h.ne eq.symm).elim

theorem mask_of_cuts (g n : ℕ) (f : ℕ → ℕ) (top : ∀ i, f i ≤ g)
    (loss : ∀ i, g - f i ≤ n - cut n i) (bound : ∀ i, f i ≤ cut n i)
    (jump : ∀ i, (2 : ℤ) ^ i ∣ (f i : ℤ) - f (i + 1)) : g &&& n = g := by
  have div (k i : ℕ) (hk : n < i + k) : (2 : ℤ) ^ i ∣ (f i : ℤ) := by
    induction k generalizing i with
    | zero =>
      have h : n < 2 ^ i := lt_trans (by omega : n < i) i.lt_two_pow_self
      have hf := bound i
      simp [cut, Nat.div_eq_of_lt h] at hf
      simp [hf]
    | succ k ih =>
      have h : (2 : ℤ) ^ i ∣ (f (i + 1) : ℤ) :=
        (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)).trans (ih (i + 1) (by omega))
      simpa using dvd_add (jump i) h
  have rem (i : ℕ) : g % 2 ^ i ≤ n % 2 ^ i := by
    have hd : 2 ^ i ∣ f i := by exact_mod_cast div (n + 1) i (by omega)
    calc
      _ = (g - f i + f i) % 2 ^ i := by rw [Nat.sub_add_cancel (top i)]
      _ = (g - f i) % 2 ^ i := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      _ ≤ g - f i := Nat.mod_le _ _
      _ ≤ n % 2 ^ i := by rw [Nat.mod_eq_sub_mul_div]; exact loss i
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : g.testBit i with
  | false => rfl
  | true =>
    have hg : (g % 2 ^ (i + 1)).testBit i = true := by simp [h]
    have hn := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      ((Nat.ge_two_pow_of_testBit hg).trans (rem (i + 1))) (Nat.mod_lt n (by positivity))
    simpa using hn

private theorem exists_edge (P : ℚ[X]) (hp : P ≠ 0) (B : ℕ) :
    ∃ l r, Edge P B l r := by
  classical
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp (Polynomial.support_eq_empty.mp h))
  obtain ⟨m,hm,hmin⟩ := P.support.exists_min_image (wt P B) hs
  let T := P.support.filter (fun i => wt P B i = wt P B m)
  have ht : T.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hl,vl⟩ := Finset.mem_filter.mp (T.min'_mem ht)
  obtain ⟨hr,vr⟩ := Finset.mem_filter.mp (T.max'_mem ht)
  refine ⟨T.min' ht, T.max' ht, Polynomial.mem_support_iff.mp hl,
    Polynomial.mem_support_iff.mp hr, vl.trans vr.symm, ?_, ?_⟩
  · intro i hi
    exact vl.le.trans (hmin i (Polynomial.mem_support_iff.mpr hi))
  · intro i hi eq
    have h : i ∈ T := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hi,eq.trans vl⟩
    exact ⟨T.min'_le _ h, T.le_max' _ h⟩

private theorem edge_endpoints {P : ℚ[X]} {B l r i j : ℕ}
    (u : Edge P B l r) (v : Edge P B i j) : l = i ∧ r = j := by
  have e := le_antisymm (u.least i v.left) (v.least l u.left)
  have a := u.range i v.left e.symm
  have b := v.range l u.left e
  have c := u.range j v.right (v.tie.symm.trans e.symm)
  have d := v.range r u.right (u.tie.symm.trans e)
  omega

/-- Increasing the multiplier on valuations moves the minimizing indices to the left. -/
private theorem ordered_edges {P : ℚ[X]} {B D l r i j : ℕ}
    (hd : B < D) (u : Edge P B l r) (v : Edge P D i j) : j ≤ l := by
  have h := u.least j v.right
  have g := v.tie.symm.le.trans (v.least l u.left)
  unfold wt at h g
  by_contra! bad
  rcases le_or_gt (padicValRat 2 (P.coeff j)) (padicValRat 2 (P.coeff l)) with e | e
  · have t := mul_le_mul_of_nonneg_left e (Int.natCast_nonneg B)
    omega
  · have t := mul_pos (show 0 < (D:ℤ)-B by omega) (sub_pos.mpr e)
    linarith only [h,g,t]

private theorem degree_mask (P Q : ℚ[X]) (n : ℕ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (deg : P.natDegree + Q.natDegree = n)
    (faces : ∀ i : ℕ, Edge (P*Q) (2^i) (cut n (i+1)) (cut n i)) :
    P.natDegree &&& n = P.natDegree := by
  choose l r u using fun i : ℕ => exists_edge P hp (2^i)
  choose s t v using fun i : ℕ => exists_edge Q hq (2^i)
  have total (i : ℕ) : l i + s i = cut n (i+1) ∧ r i + t i = cut n i :=
    edge_endpoints (edges_mul (Nat.two_pow_pos i) (u i) (v i)) (faces i)
  have contiguous (i : ℕ) : l i = r (i+1) := by
    have h : (2:ℕ)^i < 2^(i+1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos i
      omega
    have pr := ordered_edges h (u i) (u (i+1))
    have qt := ordered_edges h (v i) (v (i+1))
    have a := (total i).1
    have b := (total (i+1)).2
    omega
  have pr (i : ℕ) := le_natDegree_of_ne_zero (u i).right
  have qt (i : ℕ) := le_natDegree_of_ne_zero (v i).right
  refine mask_of_cuts P.natDegree n r pr ?_ ?_ ?_
  · intro i
    have := (total i).2
    have := qt i
    omega
  · intro i
    have := (total i).2
    omega
  · intro i
    have h := (u i).tie
    unfold wt at h
    rw [contiguous, Nat.cast_pow, Nat.cast_ofNat] at h
    refine ⟨padicValRat 2 (P.coeff (r i)) - padicValRat 2 (P.coeff (r (i+1))), ?_⟩
    linarith only [h]

end BinaryFactor

open BinaryFactor

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2_H2_R1.H1 := by
  intro n a pos shape g hg
  change g ∣ series n a at hg
  obtain ⟨h,eq⟩ := hg
  have top : (series n a).coeff n ≠ 0 := by
    rw [trunc_coeff, if_pos le_rfl]
    exact_mod_cast (pos n le_rfl).ne'
  have nz : series n a ≠ 0 := fun e => top (by rw [e, coeff_zero])
  have dg : (series n a).natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero top)
    intro i hi
    rw [trunc_coeff, if_neg (not_le.mpr hi)]
  rw [eq] at nz dg
  have gn : g ≠ 0 := left_ne_zero_of_mul nz
  have hn : h ≠ 0 := right_ne_zero_of_mul nz
  rw [natDegree_mul gn hn] at dg
  apply degree_mask g h n gn hn dg
  rw [← eq]
  exact binary_edge n a pos shape
