import OMAStatements.S_mo_496107

theorem OMA.solution : type_of% @OMA.S_mo_496107.main := by
  let I := Set.Icc (0 : ℝ) 1
  let g₁ : I → I := fun x => ⟨1 - x.1, by
    constructor <;> linarith [x.2.1, x.2.2]⟩
  have hg₁_inv : ∀ x, g₁ (g₁ x) = x := by
    intro x; apply Subtype.ext; dsimp [g₁]; ring
  have hg₁_cont : Continuous g₁ :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  let f₁ : Homeomorph I I :=
    { toFun := g₁
      invFun := g₁
      left_inv := hg₁_inv
      right_inv := hg₁_inv
      continuous_toFun := hg₁_cont
      continuous_invFun := hg₁_cont }
  let g₂_real : ℝ → ℝ := fun t => max (1 - 2 * t) ((1 - t) / 2)
  have hg₂_mem : ∀ x : I, g₂_real x.1 ∈ I := by
    intro x
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
  let g₂ : I → I := fun x => ⟨g₂_real x.1, hg₂_mem x⟩
  have hg₂_inv : ∀ x, g₂ (g₂ x) = x := by
    intro x
    apply Subtype.ext
    dsimp [g₂, g₂_real]
    by_cases h : x.1 ≤ 1 / 3
    · have h1 : max (1 - 2 * x.1) ((1 - x.1) / 2) = 1 - 2 * x.1 :=
        max_eq_left (by linarith)
      rw [h1]
      exact max_eq_right (by linarith) |>.trans (by ring)
    · have h1 : max (1 - 2 * x.1) ((1 - x.1) / 2) = (1 - x.1) / 2 :=
        max_eq_right (by linarith)
      rw [h1]
      exact max_eq_left (by linarith) |>.trans (by ring)
  have hg₂_cont : Continuous g₂ := by
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).max
      ((continuous_const.sub continuous_subtype_val).div_const 2)
  let f₂ : Homeomorph I I :=
    { toFun := g₂
      invFun := g₂
      left_inv := hg₂_inv
      right_inv := hg₂_inv
      continuous_toFun := hg₂_cont
      continuous_invFun := hg₂_cont }
  have hcomp : ∀ x : I, x.1 ≤ 1 / 2 → ((f₁.trans f₂) x).1 = x.1 / 2 := by
    intro x hx
    change max (1 - 2 * (1 - x.1)) ((1 - (1 - x.1)) / 2) = x.1 / 2
    rw [max_eq_right (by linarith)]
    ring
  let x₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hiter : ∀ n : ℕ, ((f₁.trans f₂)^[n] x₀).1 = (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp [x₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hle : ((f₁.trans f₂)^[n] x₀).1 ≤ 1 / 2 := by
        rw [ih]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
          simpa using this
        exact one_div_le_one_div_of_le (by norm_num) h2
      rw [hcomp _ hle, ih]
      rw [pow_succ]
      ring
  have hinf : ∀ n : ℕ, 0 < n → (f₁.trans f₂)^[n] ≠ id := by
    intro n hn heq
    have hval := congrArg (fun h => (h x₀).1) heq
    rw [hiter n] at hval
    dsimp [x₀] at hval
    have hpow : (2 : ℝ) ^ (n + 1) = 2 := by
      have hne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp at hval
      linarith
    have hgt : (2 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      have : (2 : ℝ) ^ 1 < (2 : ℝ) ^ (n + 1) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      simpa using this
    linarith
  refine ⟨f₁, f₂, hg₁_inv, hg₂_inv, hinf, ?_⟩
  intro V _ φ hinj
  let g : Equiv.Perm I := (f₁.trans f₂).toEquiv
  have hfin : IsOfFinOrder (φ g) := isOfFinOrder_of_finite (φ g)
  have hpos : 0 < orderOf (φ g) := hfin.orderOf_pos
  have hpow1 : φ (g ^ orderOf (φ g)) = φ 1 := by
    rw [map_pow, pow_orderOf_eq_one, map_one]
  have hg1 : g ^ orderOf (φ g) = 1 := hinj hpow1
  apply hinf (orderOf (φ g)) hpos
  funext x
  have hx := congrArg (fun e : Equiv.Perm I => e x) hg1
  simpa [g, Equiv.Perm.coe_pow] using hx
