import OMAStatements.S_oeis_a271863

/-!
# Reduction `oeis-a271863.R4`: Distance-to-Frontier Orbit Confinement

Every positive integer `m` not emitted by `a` traces a strictly positive distance-to-frontier
orbit `d(n) = pos(n, m) - n > 0` satisfying the exact piecewise recurrence
`d(n + 1) = if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1`.

Unconditionally (via `arr_bij`, `frozen`, and `forced_excursions`), `a` is injective and positive,
and every missed label's orbit is unbounded along triangular checkpoints `T r = r * (r + 1) / 2`.
We therefore reduce `OMA.S_oeis_a271863.main` to two hypotheses:
- `H1`: `a` has at most square-root excess above the diagonal (`∃ C, ∀ n, a n ≤ n + C * Nat.sqrt n + C`).
- `H2`: Under `H1`, every strictly positive orbit of the distance-to-frontier recurrence is bounded
  along triangular checkpoints `T r`.
-/

namespace OMA.R_oeis_a271863_R4

open OMA.S_oeis_a271863

/-- The sequence `a` has at most square-root excess above the diagonal. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, a n ≤ n + C * Nat.sqrt n + C

/-- Under square-root diagonal excess for `a`, every positive orbit of the
distance-to-frontier recurrence is bounded along triangular checkpoints `r * (r + 1) / 2`. -/
def H2 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, a n ≤ n + C * Nat.sqrt n + C) →
  ∀ d : ℕ → ℕ,
    (∀ n : ℕ, 0 < d n) →
    (∀ n : ℕ, d (n + 1) =
      if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1) →
    ∃ B : ℕ, ∀ r : ℕ, d (r * (r + 1) / 2) ≤ B

variable {T : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

lemma T_step (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : T (r+1) = T r + r + 1 := by
  rw [t, t]
  rw [show (r+1)*(r+1+1) = r*(r+1) + 2*(r+1) by ring]
  omega

lemma T_ge (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : r ≤ T r := by
  induction r with
  | zero => rw [t]
  | succ r ih => rw [T_step t]; omega

lemma T_mono (t : ∀ k, T k = k*(k+1)/2) : Monotone T := monotone_nat_of_le_succ (by intro r; rw [T_step t]; omega)

lemma row_index (t : ∀ k, T k = k*(k+1)/2) {r j : ℕ} (hj : j ≤ r) :
    reversalIndex (T (r+1) - (j+1)) = j := by
  have h : sInf {s : ℕ | T (r+1) - (j+1) < T s} = r+1 := by
    let S := {s : ℕ | T (r+1) - (j+1) < T s}
    have hmem : r+1 ∈ S := by simp only [S, Set.mem_ofPred_eq, T_step t]; omega
    apply Nat.le_antisymm (Nat.sInf_le hmem)
    have lt : T (r+1) - (j+1) < T (sInf S) := Nat.sInf_mem (Set.nonempty_of_mem hmem)
    change r+1 ≤ sInf S
    by_contra! he
    have := T_mono t (Nat.le_of_lt_succ he)
    rw [T_step t] at lt
    omega
  have fun_eq : T = fun k => k*(k+1)/2 := funext t
  have hr := T_step t r
  rw [fun_eq] at h hr ⊢
  unfold reversalIndex
  dsimp only at *
  rw [h]
  omega

-- uses note #1130894
lemma arr_step (n i : ℕ) :
    arrangement (n+1) i = arrangement n
      (if n < i ∧ i ≤ n + arrangement n (reversalIndex n) then
        n+n+arrangement n (reversalIndex n)+1-i else i) := by
  simp only [arrangement]
  split_ifs <;> rfl

lemma frozen {n i : ℕ} (hi : i ≤ n) : arrangement n i = a i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [arr_step, if_neg (by omega), ih]

lemma arr_bij (n : ℕ) :
    Function.Injective (arrangement n) ∧ (∀ i, 0 < arrangement n i) ∧
      ∀ m, 0 < m → ∃ i, arrangement n i = m := by
  induction n with
  | zero =>
    simp only [arrangement]
    exact ⟨fun _ _ h => Nat.succ.inj h, fun _ => Nat.succ_pos _,
      fun m hm => ⟨m-1, by omega⟩⟩
  | succ n ih =>
    let w := arrangement n (reversalIndex n)
    let f := fun i : ℕ => if n < i ∧ i ≤ n+w then n+n+w+1-i else i
    have inv : Function.Involutive f := by
      intro i
      dsimp [f]
      split_ifs <;> omega
    have eq : arrangement (n+1) = arrangement n ∘ f := funext (arr_step n)
    rw [eq]
    refine ⟨ih.1.comp inv.injective, fun i => ih.2.1 (f i), ?_⟩
    intro m hm
    obtain ⟨i, hi⟩ := ih.2.2 m hm
    exact ⟨f i, by rw [Function.comp_apply, inv i, hi]⟩

lemma a_inj : Function.Injective a := by
  intro i j e
  rw [← frozen (le_max_left i j), ← frozen (le_max_right i j)] at e
  exact (arr_bij _).1 e

lemma a_pos (i : ℕ) : 0 < a i := (arr_bij i).2.1 i

lemma index_bounds {n r : ℕ} (h : n < r*(r+1)/2) :
    reversalIndex n < r ∧ reversalIndex n ≤ n ∧ 2 * reversalIndex n ≤ n+1 := by
  let T := fun k : ℕ => k*(k+1)/2
  have t : ∀ k, T k = k*(k+1)/2 := fun _ => rfl
  change n < T r at h
  let S := {s : ℕ | n < T s}
  have hne : S.Nonempty := ⟨r, h⟩
  have hhi : n < T (sInf S) := Nat.sInf_mem hne
  have hle : sInf S ≤ r := Nat.sInf_le (show r ∈ S from h)
  change T (sInf S) - (n+1) < r ∧ T (sInf S) - (n+1) ≤ n ∧
    2 * (T (sInf S) - (n+1)) ≤ n+1
  obtain ⟨k, hk⟩ : ∃ k, sInf S = k+1 := by
    cases he : sInf S with
    | zero => rw [he] at hhi; exact False.elim ((Nat.not_lt_zero _) hhi)
    | succ k => exact ⟨k, rfl⟩
  have prev : T k ≤ n := by
    by_contra! bad
    have : sInf S ≤ k := Nat.sInf_le (show k ∈ S from bad)
    omega
  have bound : 2*k ≤ T k + 1 := by
    cases k with
    | zero => omega
    | succ k =>
      rw [T_step t]
      have := T_ge t k
      omega
  rw [hk, T_step t]
  omega

lemma step_source (n i : ℕ) :
    ∃ j, j ≤ max i (n+a (reversalIndex n)) ∧ arrangement (n+1) i = arrangement n j := by
  rw [arr_step, frozen (index_bounds (show n < (n+1)*(n+1+1)/2 from
    (Nat.lt_succ_self _).trans_le (T_ge (T := fun x => x*(x+1)/2) (fun _ => rfl) _))).2.1]
  refine ⟨_, ?_, rfl⟩
  split <;> omega

lemma linear (n : ℕ) : ∀ i, arrangement n i ≤ max (i+1) (2*n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      obtain ⟨j, hj, eq⟩ := step_source n i
      obtain ⟨_, hle, h2⟩ := index_bounds (show n < (n+1)*(n+1+1)/2 from
        (Nat.lt_succ_self _).trans_le (T_ge (T := fun x => x*(x+1)/2) (fun _ => rfl) _))
      have h := ih (reversalIndex n) (by omega) (reversalIndex n)
      change a _ ≤ _ at h
      have prev := ih n (by omega) j
      omega

lemma prefix_bound (t : ∀ k, T k = k*(k+1)/2) {s K : ℕ} (hk : 0 < K) (b : ∀ j < s, a j ≤ K) :
    ∀ n ≤ T s, a n ≤ n+K := by
  have h : ∀ n ≤ T s, ∀ i, arrangement n i ≤ max (i+1) (n+K) := by
    intro n
    induction n with
    | zero => exact fun _ _ => le_max_left _ _
    | succ n ih =>
      intro hn i
      obtain ⟨j, hj, eq⟩ := step_source n i
      have hle := b _ (index_bounds (show n < s*(s+1)/2 by rw [← t]; exact hn)).1
      have := ih (by omega) j
      omega
  intro n hn
  exact (h n hn n).trans (max_le (by omega) le_rfl)

lemma col_pos (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {d : ℕ} (hd : 0 < d) (s : ℕ) : 0 < C s d := by
  cases s with
  | zero => rw [z]; exact hd
  | succ s => rw [step]; split <;> omega

lemma pull_step {n x : ℕ} (hx : 0 < x) :
    arrangement (n+1) (n+1+x) =
      arrangement n (n + if x < arrangement n (reversalIndex n) then arrangement n (reversalIndex n) - x else x+1) := by
  rw [arr_step]
  congr 1
  split_ifs <;> omega

lemma rows (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d j : ℕ} (hd : 0 < d) (hj : j ≤ r+1) :
    arrangement (T (r+1)) (T (r+1)+d) =
      arrangement (T (r+1)-j) (T (r+1)-j + C j d) := by
  induction j with
  | zero => rw [z]; rfl
  | succ j ih =>
    rw [ih (by omega)]
    have h := T_ge t r
    let n := T (r+1)-(j+1)
    have eq : T (r+1)-j = n+1 := by dsimp [n]; rw [T_step t]; omega
    have ix : reversalIndex n = j := row_index t (Nat.succ_le_succ_iff.mp hj)
    have le : j ≤ n := by dsimp [n]; rw [T_step t]; omega
    rw [eq, pull_step (col_pos z step hd j), ix, frozen le, step]

lemma row (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) :
    arrangement (T (r+1)) (T (r+1)+d) = arrangement (T r) (T r + C (r+1) d) := by
  simpa only [show T (r+1)-(r+1) = T r by rw [T_step t]; omega] using
    rows t z step (r := r) hd (le_refl (r+1))

lemma col_high (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (h : ∀ j < r, a j ≤ j+d) :
    C r d = r+d := by
  induction r with
  | zero => simp [z]
  | succ r ih =>
    rw [step, ih (fun j hj => h j (by omega)), if_neg (not_lt.mpr (h r (by omega)))]
    omega

lemma untouched (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) (h : ∀ j < r, a j ≤ j+d) :
    arrangement (T r) (T r+d) = T r+d+1 := by
  induction r generalizing d with
  | zero => rw [t]; rfl
  | succ r ih =>
    rw [row t z step hd, col_high z step h, ih (by omega) (fun j hj => (h j (by omega)).trans (by omega)), T_step t]
    omega

lemma first_output (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {s K : ℕ} (h : ∀ i < s, a i ≤ i+K) (hle : K ≤ a s) :
    a (T s+1) = T s+1+a s := by
  have idx : reversalIndex (T s) = s := by
    simpa only [show T (s+1)-(s+1) = T s by rw [T_step t]; omega] using
      (row_index t (r := s) (le_refl s))
  change arrangement (T s+1) (T s+1) = _
  rw [arr_step, idx, frozen (T_ge t s), if_pos (by have := a_pos s; omega)]
  rw [show T s + T s + a s + 1 - (T s+1) = T s + a s by omega]
  rw [untouched t z step (a_pos s) (fun j hj => (h j hj).trans (by omega))]
  omega

/-- A large term among the first T s + 1 terms forces a new excess record
at the second triangular start. This argument uses no sparsity assumption. -/
lemma peak (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1)
    {s i : ℕ} (hs : 0 < s) (hi : i ≤ T s) (large : 2*s < a i) :
    let j := T i + 1
    let r := T j + 1
    s ≤ i ∧ (∀ k < r, a k ≤ k+(j+2*s)) ∧ a r = r+j+a i := by
  have init : ∀ k < s, a k ≤ 2*s := by
    intro k hk
    have h := linear k k
    change a k ≤ _ at h
    omega
  have si : s ≤ i := by
    by_contra! h
    exact (not_le.mpr large) (init i h)
  have b := prefix_bound t (by omega : 0 < 2*s) init
  let j := T i+1
  have ej : a j = j+a i :=
    first_output t z step (fun k hk => b k (by omega)) large.le
  have prev : ∀ k < j, a k ≤ j+2*s := by
    intro k hk
    have h : k ≤ T i := Nat.le_of_lt_succ hk
    by_contra! big
    let d := a k - T i - 1
    have hd : 0 < d := by unfold d j at *; omega
    have eq : arrangement (T i) (T i+d) = a k := by
      rw [untouched t z step hd (fun m hm => (b m (by omega)).trans (by unfold d j at *; omega))]
      unfold d j at *
      omega
    have := (arr_bij (T i)).1 (eq.trans (frozen h).symm)
    omega
  have b' := prefix_bound t (by omega : 0 < j+2*s) prev
  have er := first_output t z step (s := j)
    (fun k hk => b' k (hk.le.trans (T_ge t j))) (by omega)
  exact ⟨si, fun k hk => b' k (Nat.le_of_lt_succ hk), er.trans (by rw [ej, ← add_assoc])⟩

/-- If a label is absent until the end of row r+1, its earlier
positions force one of two short, finite column tests to fail. -/
lemma obstruction (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1)
    {m s i : ℕ} (hm : 0 < m) (hs : m ≤ s) (hi : i ≤ T s) (large : 2*s < a i) :
    let j := T i + 1
    let r := T j + 1
    let K := j + 2*s
    (∀ k ≤ T (r+1), a k ≠ m) →
    (∃ d, 0 < d ∧ d ≤ a i - 2*s ∧ C r d < K) ∨
    (∃ d, 0 < d ∧ d < K ∧ C r d < K ∧ ∃ e, 0 < e ∧ e < K ∧ C r e + d = a r) := by
  intro j r K miss
  obtain ⟨si,b,er⟩ := peak t z step (hm.trans_le hs) hi large
  change ∀ k < r, a k ≤ k+K at b
  change a r = r+j+a i at er
  have bound : m ≤ T (T j) :=
    hs.trans (si.trans ((T_ge t i).trans ((Nat.le_succ _).trans
      ((T_ge t j).trans (T_ge t (T j))))))
  obtain ⟨k, hv⟩ := (arr_bij (T (r+1))).2.2 m hm
  have lt : T (r+1) < k := by
    by_contra! le
    exact miss k le ((frozen le).symm.trans hv)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have he : 0 < e := by omega
  let d := C (r+1) e
  have hd : 0 < d := col_pos z step he _
  rw [row t z step he, row t z step hd] at hv
  change arrangement (T (T j)) (T (T j)+C r d) = m at hv
  have small : C r d < K := by
    by_contra! big
    have h := untouched t z step (r := T j) (col_pos z step hd r)
      (fun k hk => (b k (Nat.lt_succ_of_lt hk)).trans (Nat.add_le_add_left big k))
    omega
  have ds : d < K := by
    by_contra! big
    have h := col_high z step (r := r) (d := d)
      (fun k hk => (b k hk).trans (Nat.add_le_add_left big k))
    omega
  have rel : C r e + d = a r := by
    have h : d = if C r e < a r then a r - C r e else C r e + 1 := step r e
    unfold K at ds
    split at h <;> omega
  by_cases es : e < K
  · exact Or.inr ⟨d, hd, ds, small, e, he, es, rel⟩
  · have eq := col_high z step (r := r) (d := e)
      (fun k hk => (b k hk).trans (Nat.add_le_add_left (le_of_not_gt es) k))
    unfold K at es
    exact Or.inl ⟨d, hd, by omega, small⟩

lemma largest_label (s : ℕ) : ∃ i ≤ s, s+1 ≤ a i := by
  by_contra! h
  have hsub : (Finset.range (s+1)).image a ⊆ Finset.Icc 1 s := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr ⟨a_pos _, Nat.le_of_lt_succ (h _ (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)))⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ a_inj, Finset.card_range, Nat.card_Icc] at hle
  omega

lemma T_small (t : ∀ k, T k = k*(k+1)/2) {s : ℕ} (h : 2 ≤ s) : T s + 1 ≤ s^2 := by
  rw [t]
  have : s*(s+1)+2 ≤ 2*s^2 := by nlinarith
  omega

/-- A label at least T s + 1 occurs by time T s. The next two triangular
starts propagate this single large label into an excess record, whose jump
is more than T s - 2s. -/
theorem record_jump (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1)
    (n : ℕ) :
    ∃ r K L : ℕ, n ≤ L ∧ L ≤ K ∧ K ≤ r ∧ r ≤ (2*L)^4 ∧
      (∀ i < r, a i ≤ i+K) ∧ r+K+L < a r := by
  let s := n+10
  have hs : 4*s ≤ T s := by
    have h : 10 ≤ s := by unfold s; omega
    have : 8*s ≤ s*(s+1) := by nlinarith
    rw [t]
    omega
  obtain ⟨i, hi, large⟩ := largest_label (T s)
  have hs0 : 0 < s := by unfold s; omega
  obtain ⟨si,b,er⟩ := peak t z step hs0 hi (by omega : 2*s < a i)
  let j := T i+1
  have hj : i < j := Nat.lt_succ_of_le (T_ge t i)
  let r := T j+1
  change a r = r+j+a i at er
  have il : 2 ≤ i := by unfold s at *; omega
  have hji : j ≤ i^2 := T_small t il
  have hrj : r ≤ j^2 := T_small t (by omega)
  have tbound : 2*s ≤ i := by
    have h := linear i i
    change a i ≤ _ at h
    omega
  have hr : j+2*s ≤ r := by
    have hj' : 2*s < j := by unfold s at *; omega
    unfold r
    rw [t]
    have : 4*j ≤ j*(j+1) := by nlinarith
    omega
  let L := T s - 2*s
  have hL : n ≤ L := by unfold L; unfold s at *; omega
  have hK : L ≤ j+2*s := by have := T_mono t si; unfold L; omega
  refine ⟨r, j+2*s, L, hL, hK, hr, ?_, b, ?_⟩
  · calc
      r ≤ j^2 := hrj
      _ ≤ (i^2)^2 := Nat.pow_le_pow_left hji _
      _ = i^4 := by ring
      _ ≤ (2*L)^4 := Nat.pow_le_pow_left (by unfold L; omega) _
  · unfold L
    omega

lemma col_le (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d K : ℕ} (h : ∀ j < r, a j ≤ j+K) (hd : d ≤ K) :
    C r d ≤ r+K := by
  induction r with
  | zero => simpa [z] using hd
  | succ r ih =>
    have := ih (fun j hj => h j (by omega))
    have := h r (by omega)
    rw [step]
    split <;> omega

theorem barrier (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1)
    (n : ℕ) :
    ∃ r L : ℕ, n ≤ L ∧ L ≤ r ∧ r ≤ (2*L)^4 ∧ ∀ d ≤ L, L < C (r+1) d := by
  obtain ⟨r, K, L, hn, hl, hk, hr, h, big⟩ := record_jump t z step n
  refine ⟨r, L, hn, hl.trans hk, hr, ?_⟩
  intro d hd
  have := col_le z step h (hd.trans hl)
  rw [step, if_pos (by omega)]
  omega

/-- A missing label cannot visit only a bounded set of row-end positions.
In fact, arbitrarily late pairs force an excursion of fourth-root size. -/
theorem forced_excursions (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1)
    {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (n : ℕ) :
    ∃ r L d : ℕ, n ≤ L ∧ L ≤ r ∧ r ≤ (2*L)^4 ∧ 0 < d ∧
      arrangement (T (r+1)) (T (r+1)+d) = m ∧ (L < d ∨ L < C (r+1) d) := by
  obtain ⟨r, L, hn, le, bound, gap⟩ := barrier t z step n
  obtain ⟨i, hi⟩ := (arr_bij (T (r+1))).2.2 m hm
  have lt : T (r+1) < i := by
    by_contra! h
    exact miss i ((frozen h).symm.trans hi)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact ⟨r, L, d, hn, le, bound, by omega, hi, (lt_or_ge L d).imp_right (gap d)⟩


lemma reversalIndex_le_self (n : ℕ) : reversalIndex n ≤ n := by
  unfold reversalIndex
  set S : Set ℕ := {r : ℕ | n < r * (r + 1) / 2}
  set row := sInf S
  have hmem_succ : n + 1 ∈ S := by
    show n < (n + 1) * (n + 2) / 2
    have hmul : (n + 1) * 2 ≤ (n + 1) * (n + 2) := Nat.mul_le_mul_left (n + 1) (by omega)
    omega
  have hne : S.Nonempty := ⟨n + 1, hmem_succ⟩
  have hrow_mem : row ∈ S := Nat.sInf_mem hne
  have hrow_le : row ≤ n + 1 := Nat.sInf_le hmem_succ
  have hrow_pos : 0 < row := by
    by_contra h0
    have : row = 0 := by omega
    rw [this] at hrow_mem
    simp [S] at hrow_mem
  have hprev_not_mem : row - 1 ∉ S := fun hprev =>
    not_lt_of_ge (Nat.sInf_le hprev) (by omega : row - 1 < row)
  have hprev_le : (row - 1) * row / 2 ≤ n := by
    have : ¬(n < (row - 1) * ((row - 1) + 1) / 2) := hprev_not_mem
    have heq : (row - 1) + 1 = row := by omega
    rw [heq] at this
    omega
  have htri : row * (row + 1) / 2 = (row - 1) * row / 2 + row := by
    have : row * (row + 1) = (row - 1) * row + 2 * row := by
      cases row with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  show row * (row + 1) / 2 - (n + 1) ≤ n
  omega

lemma frontier_orbit {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    ∃ d : ℕ → ℕ,
      (∀ n : ℕ, 0 < d n) ∧
      (∀ n : ℕ, d (n + 1) =
        if d n ≤ a (reversalIndex n) then a (reversalIndex n) - d n else d n - 1) ∧
      (∀ n : ℕ, arrangement n (n + d n) = m) := by
  let step : ℕ → ℕ → ℕ := fun k x =>
    if x ≤ a (reversalIndex k) then a (reversalIndex k) - x else x - 1
  let d : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) (m - 1) step n
  have hstep : ∀ n : ℕ, d (n + 1) = step n (d n) := fun _ => rfl
  have hinv : ∀ n : ℕ, 0 < d n ∧ arrangement n (n + d n) = m := by
    intro n
    induction n with
    | zero =>
      have h0 : d 0 = m - 1 := rfl
      have hne : m ≠ 1 := by
        intro h1
        exact miss 0 (by simp [a, arrangement, h1])
      refine ⟨by omega, ?_⟩
      change (0 + (m - 1)) + 1 = m
      omega
    | succ n ih =>
      rcases ih with ⟨hpos, harr⟩
      have hlen : arrangement n (reversalIndex n) = a (reversalIndex n) :=
        frozen (reversalIndex_le_self n)
      have ha_pos : 0 < a (reversalIndex n) := a_pos (reversalIndex n)
      have hd_cases :
          (d n ≤ a (reversalIndex n) ∧ d (n + 1) = a (reversalIndex n) - d n) ∨
          (¬ d n ≤ a (reversalIndex n) ∧ d (n + 1) = d n - 1) := by
        rw [hstep n]; dsimp only [step]
        split
        · exact Or.inl ⟨‹_›, rfl⟩
        · exact Or.inr ⟨‹_›, rfl⟩
      have hpos_succ : 0 < d (n + 1) := by
        rcases hd_cases with ⟨hle, hd1⟩ | ⟨hle, hd1⟩
        · rw [hd1]
          by_contra h0
          have heq : d n = a (reversalIndex n) := by omega
          have hhit : a (n + 1) = m := by
            change arrangement (n + 1) (n + 1) = m
            rw [arrangement]; dsimp only; rw [hlen]
            split
            · have hidx : n + n + a (reversalIndex n) + 1 - (n + 1) = n + d n := by omega
              rw [hidx, harr]
            · omega
          exact miss (n + 1) hhit
        · rw [hd1]; omega
      have harr_succ : arrangement (n + 1) (n + 1 + d (n + 1)) = m := by
        rw [arrangement]; dsimp only; rw [hlen]
        rcases hd_cases with ⟨hle, hd1⟩ | ⟨hle, hd1⟩
        · rw [hd1]
          split
          · have hidx : n + n + a (reversalIndex n) + 1 - (n + 1 + (a (reversalIndex n) - d n)) =
                n + d n := by omega
            rw [hidx, harr]
          · omega
        · rw [hd1]
          split
          · omega
          · have hidx : n + 1 + (d n - 1) = n + d n := by omega
            rw [hidx, harr]
      exact ⟨hpos_succ, harr_succ⟩
  exact ⟨d, fun n => (hinv n).1, hstep, fun n => (hinv n).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271863.main := by
  intro h1 h2
  let T := fun k : ℕ => k * (k + 1) / 2
  let C := fun k d : ℕ => Nat.rec (motive := fun _ => ℕ) d
    (fun i x => if x < a i then a i - x else x + 1) k
  refine ⟨a_inj, a_pos, fun m hm => ?_⟩
  by_contra! miss
  obtain ⟨d, hpos, hstep, harr⟩ := frontier_orbit hm miss
  obtain ⟨B, hB⟩ := h2 h1 d hpos hstep
  obtain ⟨r, L, d', hBL, _, _, hd'pos, hd'arr, hex⟩ :=
    forced_excursions (T := T) (C := C) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hm miss B
  have hd'_eq : d' = d (T (r + 1)) := by
    have hinj := (arr_bij (T (r + 1))).1 (hd'arr.trans (harr (T (r + 1))).symm)
    omega
  have hrow_arr : arrangement (T r) (T r + C (r + 1) d') = m := by
    have hpull := row (T := T) (C := C) (r := r) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hd'pos
    exact hpull.symm.trans hd'arr
  have hCr_eq : C (r + 1) d' = d (T r) := by
    have hinj := (arr_bij (T r)).1 (hrow_arr.trans (harr (T r)).symm)
    omega
  have h1B : d (T (r + 1)) ≤ B := hB (r + 1)
  have h2B : d (T r) ≤ B := hB r
  omega

end OMA.R_oeis_a271863_R4
