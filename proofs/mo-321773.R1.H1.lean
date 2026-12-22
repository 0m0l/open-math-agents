import OMAReductions.R_mo_321773_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_321773 (rows op period1)

private theorem top_row {n : ℕ} (hn : 0 < n) (k y : ℕ) : rows n k n y = y := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    have h : n - (k + 1) < n := by omega
    simpa only [rows, if_pos h] using ih

private theorem row_stability {n k l x y : ℕ} (hkl : k ≤ l)
    (hx : n - k ≤ x) (hp : 0 < x) : rows n l x y = rows n k x y := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ l ih =>
    by_cases h : k ≤ l
    · have hh : n - (l + 1) < x := by omega
      simpa only [rows, if_pos hh] using ih h
    · have : k = l + 1 := by omega
      subst k
      rfl

private theorem new_first {n k x : ℕ} (hx : x = n - (k + 1)) :
    rows n (k + 1) x 1 = x + 1 := by
  simp [rows, hx]

private theorem new_next {n k x : ℕ} (hx : x = n - (k + 1)) (j : ℕ) :
    rows n (k + 1) x (j + 2) = rows n k (rows n (k + 1) x (j + 1)) (x + 1) := by
  have hj₁ : 1 ≤ j + 1 := by omega
  have hj₂ : 1 ≤ j + 2 := by omega
  simp only [rows, hx, lt_self_iff_false, if_false, eq_self, true_and, hj₁, hj₂, if_true]
  rfl

-- The accumulator in a non-top row is always strictly above the row index.
private theorem row_bounds {n : ℕ} (hn : 0 < n) (k x j : ℕ)
    (hx : n - k ≤ x) (hxn : x < n) :
    x < rows n k x (j + 1) ∧ rows n k x (j + 1) ≤ n := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    by_cases h : n - (k + 1) < x
    · simpa only [rows, if_pos h] using ih x j (by omega) hxn
    · have he : x = n - (k + 1) := by omega
      induction j with
      | zero =>
        rw [show 0 + 1 = 1 by rfl, new_first he]
        omega
      | succ j hj =>
        change x < rows n (k + 1) x (j + 2) ∧ rows n (k + 1) x (j + 2) ≤ n
        rw [new_next he]
        let a := rows n (k + 1) x (j + 1)
        change x < rows n k a (x + 1) ∧ rows n k a (x + 1) ≤ n
        by_cases ha : a = n
        · rw [ha, top_row hn]
          omega
        · have hxa : x < a := hj.1
          have han : a ≤ n := hj.2
          have hb := ih a x (by omega) (by omega)
          exact ⟨lt_trans hxa hb.1, hb.2⟩

private theorem op_first {n x : ℕ} (hx : 0 < x) (hxn : x < n) :
    op n x 1 = x + 1 := by
  let k := n - x - 1
  have he : x = n - (k + 1) := by dsimp [k]; omega
  unfold op
  rw [row_stability (k := k + 1) (by dsimp [k]; omega) (by omega) hx, new_first he]

private theorem op_next {n x : ℕ} (hx : 0 < x) (hxn : x < n) (j : ℕ) :
    op n x (j + 2) = op n (op n x (j + 1)) (x + 1) := by
  let k := n - x - 1
  have he : x = n - (k + 1) := by dsimp [k]; omega
  have hkn : k + 1 ≤ n := by dsimp [k]; omega
  have hs (y : ℕ) : op n x y = rows n (k + 1) x y :=
    row_stability hkn (by omega) hx
  have ha : x < rows n (k + 1) x (j + 1) :=
    (row_bounds (by omega) (k + 1) x j (by omega) hxn).1
  rw [hs, new_next he, hs]
  symm
  exact row_stability (by omega) (by omega) (by omega)

private theorem op_bounds {n x : ℕ} (hxn : x < n) (j : ℕ) :
    x < op n x (j + 1) ∧ op n x (j + 1) ≤ n :=
  row_bounds (by omega) n x j (by omega) hxn

private theorem period_spec {n : ℕ} (hn : 1 < n) :
    1 ≤ period1 n ∧ op n 1 (period1 n) = n := by
  apply Nat.sInf_mem (s := {p : ℕ | 1 ≤ p ∧ op n 1 p = n})
  by_contra h
  have hg (j : ℕ) : op n 1 (j + 1) < n := by
    have hb := (op_bounds hn j).2
    by_contra! hle
    exact h ⟨j + 1, by omega, le_antisymm hb hle⟩
  have hi (j : ℕ) : j + 2 ≤ op n 1 (j + 1) := by
    induction j with
    | zero => exact le_of_eq (op_first (by decide) hn).symm
    | succ j ih =>
      change j + 3 ≤ op n 1 (j + 2)
      rw [op_next (by decide) hn]
      have hs := (op_bounds (hg j) 1).1
      omega
  have := hg n
  have := hi n
  omega

private def res (a : ℕ) : Fin 8 := ⟨a % 8, Nat.mod_lt a (by decide)⟩

private theorem res_succ (a : ℕ) : res (a + 1) = res a + 1 := by
  apply Fin.ext
  change (a + 1) % 8 = (a % 8 + 1) % 8
  omega

-- The size-eight table, with the top element represented by zero.
private def model (a b : Fin 8) : Fin 8 :=
  (![![0, 1, 2, 3, 4, 5, 6, 7], ![0, 2, 4, 6, 0, 2, 4, 6],
     ![0, 3, 4, 7, 0, 3, 4, 7], ![0, 4, 0, 4, 0, 4, 0, 4],
     ![0, 5, 6, 7, 0, 5, 6, 7], ![0, 6, 0, 6, 0, 6, 0, 6],
     ![0, 7, 0, 7, 0, 7, 0, 7], ![0, 0, 0, 0, 0, 0, 0, 0]] :
    Fin 8 → Fin 8 → Fin 8) a b

private theorem model_top : ∀ b, model 0 b = b := by decide
private theorem model_first : ∀ a, model a 1 = a + 1 := by decide
set_option maxRecDepth 4096 in
private theorem model_next : ∀ a b, model a (b + 1) = model (model a b) (a + 1) := by
  decide
private theorem model_row_one : ∀ b, model 1 b = res (2 * b.val) := by decide

-- Induct down the rows, and then along each row, to check the projection.
private theorem project {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n) {x : ℕ}
    (hx : 0 < x) (hxn : x ≤ n) (j : ℕ) :
    res (op n x (j + 1)) = model (res x) (res (j + 1)) := by
  have htop : res n = 0 := by
    apply Fin.ext
    exact Nat.mod_eq_zero_of_dvd h8
  suffices h : ∀ d x, n - x = d → 0 < x → x ≤ n → ∀ j,
      res (op n x (j + 1)) = model (res x) (res (j + 1)) from
    h _ x rfl hx hxn j
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha hap han b
    by_cases he : a = n
    · subst a
      rw [htop, model_top]
      unfold op
      rw [top_row hn]
    · have halt : a < n := by omega
      induction b with
      | zero =>
        change res (op n a 1) = model (res a) 1
        rw [op_first hap halt, model_first, res_succ]
      | succ b hb =>
        change res (op n a (b + 2)) = model (res a) (res (b + 2))
        rw [op_next hap halt]
        have hbnd := op_bounds halt b
        rw [ih (n - op n a (b + 1)) (by omega) _ rfl (by omega) hbnd.2 a,
          hb, res_succ a, show b + 2 = (b + 1) + 1 by rfl, res_succ (b + 1)]
        exact (model_next (res a) (res (b + 1))).symm

theorem OMA.solution : OMA.R_mo_321773_R1.H1 := by
  intro n hn h8
  have hn' : 1 < n := by omega
  obtain ⟨hp, he⟩ := period_spec hn'
  have hj : period1 n - 1 + 1 = period1 n := by omega
  have h := project hn h8 (x := 1) (by decide) (by omega) (period1 n - 1)
  rw [hj, he, show res 1 = 1 by rfl, model_row_one] at h
  have hm := congrArg Fin.val h
  change n % 8 = (2 * (period1 n % 8)) % 8 at hm
  exact ⟨by omega, by omega⟩
