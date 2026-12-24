import OMAStatements.S_oeis_a173348

-- Reduction oeis-a173348.R1 of A173348: Numbers x such that 0 < |x^7 - y^2| < x^(5/2) for some number y.
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a173348_R1

-- Arbitrarily small positive errors cannot be witnessed by a finite set.
private lemma many {α : Type*} (f : α → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a, 0 < f a ∧ f a < ε) (δ : ℝ) (hd : 0 < δ) :
    Set.Infinite {a | 0 < f a ∧ f a < δ} := by
  intro hf
  obtain ⟨x,hx⟩ := h δ hd
  obtain ⟨a,ha,hm⟩ := Set.exists_min_image _ f hf ⟨x,hx⟩
  change 0 < f a ∧ f a < δ at ha
  obtain ⟨b,hp,hl⟩ := h (f a) ha.1
  exact hl.not_ge (hm b ⟨hp,hl.trans ha.2⟩)

private lemma scale {n m : ℕ} (hm : 2 ≤ m) (hn : m < n) {x : ℝ} (hx : 0 < x) :
    let u := x ^ ((n : ℝ) / m)
    u ^ m = x ^ n ∧
    u ^ (m-1) = x * (x ^ n) ^ (1 - 1 / (n : ℝ) - 1 / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  dsimp
  constructor
  · rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ hm0, Real.rpow_natCast]
  · rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast_mul hx.le,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have eq : (n : ℝ) / m * (m - 1 : ℝ) = 1 + n * (1 - 1 / (n : ℝ) - 1 / (m : ℝ)) := by
      field_simp
      ring
    rw [eq, Real.rpow_add hx, Real.rpow_one]

-- One-variable shrinking target problems, using the nearest natural number.
-- The half-integral powers include the Hall case n = 3.
def H1 : Prop := ∀ n : ℕ, Nat.Coprime n 2 → 2 < n → ∀ ε : ℝ, 0 < ε →
  ∃ x : ℕ, let u := (x : ℝ) ^ ((n : ℝ) / 2)
           0 < x * |u - (⌊u + 1/2⌋₊ : ℝ)| ∧ x * |u - (⌊u + 1/2⌋₊ : ℝ)| < ε

def H2 : Prop := ∀ n m : ℕ, Nat.Coprime n m → m < n → 3 ≤ m → ∀ ε : ℝ, 0 < ε →
  ∃ x : ℕ, let u := (x : ℝ) ^ ((n : ℝ) / m)
           0 < x * |u - (⌊u + 1/2⌋₊ : ℝ)| ∧ x * |u - (⌊u + 1/2⌋₊ : ℝ)| < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a173348.main := by
  intro h1 h2 n m hcop hn hm c hc
  let u (x : ℕ) := (x : ℝ) ^ ((n : ℝ) / m)
  let y (x : ℕ) := ⌊u x + 1/2⌋₊
  let f (x : ℕ) := (x : ℝ) * |u x - (y x : ℝ)|
  have approx : ∀ ε : ℝ, 0 < ε → ∃ x, 0 < f x ∧ f x < ε := by
    by_cases e : m = 2
    · subst m
      simpa [f, u, y] using h1 n hcop hn
    · exact h2 n m hcop hn (by omega)
  let C : ℝ := m * (2 : ℝ) ^ (m-1)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hm0 : (0 : ℝ) < m := by linarith
  have hC : 0 < C := by unfold C; positivity
  have manyx := many f approx (c/C) (by positivity)
  have hinj : Function.Injective (fun x : ℕ => (x,y x)) := fun _ _ he => (Prod.mk.inj he).1
  apply (manyx.image hinj.injOn).mono
  rintro _ ⟨x,hx,rfl⟩
  change 0 < f x ∧ f x < c/C at hx
  have hxp : 0 < x := Nat.pos_of_ne_zero (by
    intro e
    have h := hx.1
    simp [f,e] at h)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxp
  have hu : 1 ≤ u x := Real.one_le_rpow hx1 (by positivity)
  have hy : 1 ≤ y x := Nat.le_floor (by push_cast; linarith)
  have hy2 : (y x : ℝ) ≤ 2 * u x := by
    have hf : (y x : ℝ) ≤ u x + 1/2 := Nat.floor_le (by linarith)
    linarith
  have hune : u x ≠ (y x : ℝ) := by
    intro he
    have h := hx.1
    simp [f,he] at h
  obtain ⟨he,hs⟩ := scale hm hn (by positivity : 0 < (x : ℝ))
  change u x ^ m = (x : ℝ) ^ n at he
  let E := 1 - 1 / (n : ℝ) - 1 / (m : ℝ)
  change u x ^ (m-1) = x * ((x : ℝ)^n) ^ E at hs
  have hE : 0 ≤ E := by
    unfold E
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn2,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hm2]
  refine ⟨hxp,hy,abs_pos.mpr (sub_ne_zero.mpr ?_),?_⟩
  · rw [← he]
    exact mt (pow_left_inj₀ (by linarith : 0 ≤ u x) (Nat.cast_nonneg (y x))
      (by omega : m ≠ 0)).mp hune
  calc
    |(x : ℝ)^n - (y x : ℝ)^m| = |u x ^ m - (y x : ℝ)^m| := by rw [he]
    _ ≤ |u x - (y x : ℝ)| * m * max |u x| |(y x : ℝ)| ^ (m-1) :=
      abs_pow_sub_pow_le _ _ _
    _ ≤ |u x - (y x : ℝ)| * m * (2 * u x) ^ (m-1) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ u x), abs_of_nonneg (Nat.cast_nonneg (y x) : (0 : ℝ) ≤ y x)]
      have hmax := max_le (by linarith : u x ≤ 2 * u x) hy2
      have hux : 0 ≤ u x := by linarith
      gcongr
    _ = f x * C * ((x : ℝ)^n) ^ E := by
      rw [mul_pow, hs]
      unfold f C
      ring
    _ < c * ((x : ℝ)^n) ^ E :=
      mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hx.2) (by positivity)
    _ ≤ c * (max ((x : ℝ)^n) ((y x : ℝ)^m)) ^ E :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (le_max_left _ _) hE) hc.le

end OMA.R_oeis_a173348_R1 
