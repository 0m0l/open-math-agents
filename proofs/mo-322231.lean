import OMAStatements.S_mo_322231

lemma sq5 (x : ℤ) : (x ^ 2 % 5 = 0 ∧ 5 ∣ x) ∨ (x ^ 2 % 5 = 1 ∧ ¬ 5 ∣ x) ∨ (x ^ 2 % 5 = 4 ∧ ¬ 5 ∣ x) := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h, Int.dvd_iff_emod_eq_zero]

lemma bnd (x n : ℤ) (hn : 0 ≤ n) (h : x ^ 2 ≤ n) : x ∈ Set.Icc (-n) n := by
  constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

lemma R2fin (n : ℕ) : Set.Finite {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} := by
  apply (Set.Finite.prod (Set.finite_Icc (-(n:ℤ)) n) (Set.finite_Icc (-(n:ℤ)) n)).subset
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  exact ⟨bnd _ _ (by positivity) (by nlinarith [sq_nonneg p.2]),
    bnd _ _ (by positivity) (by nlinarith [sq_nonneg p.1])⟩

lemma R25fin (n : ℕ) : Set.Finite {p : ℤ × ℤ | p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ)} := by
  apply (Set.Finite.prod (Set.finite_Icc (-(n:ℤ)) n) (Set.finite_Icc (-(n:ℤ)) n)).subset
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  exact ⟨bnd _ _ (by positivity) (by nlinarith [sq_nonneg p.2]),
    bnd _ _ (by positivity) (by nlinarith [sq_nonneg p.1])⟩

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  have f25 := R25fin n
  have f2 := R2fin n
  refine ⟨f25, f2, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hA : OMA.S_mo_322231.R2 n =
        ((fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' OMA.S_mo_322231.R25 n) ∪
        ((fun p : ℤ × ℤ => (5 * p.2, p.1)) '' OMA.S_mo_322231.R25 n) := by
      ext ⟨x, y⟩
      simp only [OMA.S_mo_322231.R2, OMA.S_mo_322231.R25, Set.mem_setOf_eq, Set.mem_union,
        Set.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        have hx := sq5 x
        have hy := sq5 y
        have : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
        rcases hy with ⟨hy1, ⟨c, hc⟩⟩ | hy | hy
        · left
          exact ⟨x, c, by subst hc; nlinarith, rfl, by omega⟩
        · rcases hx with ⟨hx1, ⟨c, hc⟩⟩ | hx | hx
          · right
            exact ⟨y, c, by subst hc; nlinarith, by omega, rfl⟩
          · omega
          · omega
        · rcases hx with ⟨hx1, ⟨c, hc⟩⟩ | hx | hx
          · right
            exact ⟨y, c, by subst hc; nlinarith, by omega, rfl⟩
          · omega
          · omega
      · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩) <;> nlinarith
    have hdisj : Disjoint ((fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' OMA.S_mo_322231.R25 n)
        ((fun p : ℤ × ℤ => (5 * p.2, p.1)) '' OMA.S_mo_322231.R25 n) := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨⟨a, b⟩, ha, h1⟩ ⟨⟨c, d⟩, hc, h2⟩
      simp only [OMA.S_mo_322231.R25, Set.mem_setOf_eq, Prod.mk.injEq] at ha hc h1 h2
      have : a = 5 * d := by omega
      subst this
      have h5 : (n : ℤ) = 5 * (5 * d ^ 2 + 5 * b ^ 2) := by rw [← ha]; ring
      omega
    have inj1 : Function.Injective (fun p : ℤ × ℤ => (p.1, 5 * p.2)) := by
      intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega
    have inj2 : Function.Injective (fun p : ℤ × ℤ => (5 * p.2, p.1)) := by
      intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega
    rw [hA, Set.ncard_union_eq hdisj (f25.image _) (f25.image _),
      Set.ncard_image_of_injective _ inj1, Set.ncard_image_of_injective _ inj2]
    ring
  · intro hn
    ext ⟨x, y⟩
    simp only [OMA.S_mo_322231.R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hx := sq5 x
    have hy := sq5 y
    omega
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [OMA.S_mo_322231.R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    rcases sq5 x with ⟨hx1, ⟨c, hc⟩⟩ | hx | hx
    · subst hc
      apply h25
      have : (n : ℤ) = 25 * (c ^ 2 + y ^ 2) := by nlinarith
      exact Int.natCast_dvd_natCast.mp (⟨_, this⟩ : ((25 : ℕ) : ℤ) ∣ (n : ℤ))
    · omega
    · omega
  · intro h25
    obtain ⟨m, rfl⟩ := h25
    have hm : 25 * m / 25 = m := by omega
    rw [hm]
    have : OMA.S_mo_322231.R25 (25 * m) =
        (fun p : ℤ × ℤ => (5 * p.1, p.2)) '' OMA.S_mo_322231.R2 m := by
      ext ⟨x, y⟩
      simp only [OMA.S_mo_322231.R2, OMA.S_mo_322231.R25, Set.mem_setOf_eq,
        Set.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        rcases sq5 x with ⟨hx1, ⟨c, hc⟩⟩ | hx | hx
        · subst hc; exact ⟨c, y, by push_cast at h; nlinarith, rfl, rfl⟩
        · push_cast at h; omega
        · push_cast at h; omega
      · rintro ⟨a, b, h, rfl, rfl⟩; push_cast; nlinarith
    rw [this]
    apply Set.ncard_image_of_injective
    intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega
