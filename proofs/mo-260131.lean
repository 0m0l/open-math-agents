import OMAStatements.S_mo_260131
import Mathlib

def Hpell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (Hpell n).1 + 4 * (Hpell n).2, 2 * (Hpell n).1 + 3 * (Hpell n).2)

theorem Hpell_norm (n : ℕ) : (Hpell n).1 ^ 2 - 2 * (Hpell n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [Hpell]
  | succ n ih => simp only [Hpell]; nlinarith [ih]

theorem Hpell_pos (n : ℕ) : 1 ≤ (Hpell n).1 ∧ 0 ≤ (Hpell n).2 := by
  induction n with
  | zero => simp [Hpell]
  | succ n ih => simp only [Hpell]; constructor <;> linarith [ih.1, ih.2]

theorem Hpell_mono : StrictMono (fun n => (Hpell n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Hpell]
  linarith [(Hpell_pos n).1, (Hpell_pos n).2]

theorem Hsq2 (x y : ℤ) (h : (x : ℚ) ^ 2 - 2 * (y : ℚ) ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
    have h2 : ((x : ℚ) / y) ^ 2 = 2 := by field_simp; linarith
    have h3 : Real.sqrt 2 = ((|(x : ℚ) / y| : ℚ) : ℝ) := by
      have h4 : (((x : ℚ) / y : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast h2
      rw [← h4, Real.sqrt_sq_eq_abs, Rat.cast_abs]
    exact irrational_sqrt_two.ne_rat _ h3

def HL : (ℤ × ℤ) →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun p := !![(p.1 : ℚ), 2 * (p.2 : ℚ); (p.2 : ℚ), (p.1 : ℚ)]
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem HL_det (p : ℤ × ℤ) : (HL p).det = (p.1 : ℚ) ^ 2 - 2 * (p.2 : ℚ) ^ 2 := by
  simp [HL, Matrix.det_fin_two]; ring

theorem HL_inj : Function.Injective HL := by
  intro p q h
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 0
  simp [HL] at h1 h2
  exact Prod.ext h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_260131.main := by
  refine ⟨HL, HL_inj, ?_, ?_⟩
  · rintro A ⟨p, rfl⟩ hA hd
    rw [HL_det] at hd
    obtain ⟨h1, h2⟩ := Hsq2 _ _ hd
    apply hA
    have : p = 0 := Prod.ext h1 h2
    rw [this, map_zero]
  · intro s hs
    have ht := hs.tendsto_cofinite_zero
    have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
    rw [Filter.eventually_cofinite] at hev
    apply Set.not_infinite.mpr hev
    have hne : ∀ n, HL (Hpell n) ≠ 0 := by
      intro n h
      have := congrFun (congrFun h 0) 0
      simp [HL] at this
      have := (Hpell_pos n).1
      omega
    let φ : ℕ → {A : Matrix (Fin 2) (Fin 2) ℚ // A ∈ LinearMap.range HL ∧ A ≠ 0} :=
      fun n => ⟨HL (Hpell n), ⟨Hpell n, rfl⟩, hne n⟩
    refine Set.infinite_of_injective_forall_mem (f := φ) ?_ ?_
    · intro m n h
      have h' : HL (Hpell m) = HL (Hpell n) := congrArg Subtype.val h
      exact Hpell_mono.injective (congrArg Prod.fst (HL_inj h'))
    · intro n
      simp only [Set.mem_setOf_eq, φ, HL_det]
      have hn := Hpell_norm n
      have : ((Hpell n).1 : ℚ) ^ 2 - 2 * ((Hpell n).2 : ℚ) ^ 2 = 1 := by exact_mod_cast hn
      rw [this]
      simp
