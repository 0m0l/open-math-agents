import OMAStatements.S_mo_481946

namespace OMA.Disproof481946

/-- The Klein bottle group in coordinates `(a, β)`: `(a, β) * (c, δ) = (a + c, β + (-1)^a δ)`. -/
structure KB where
  a : ℤ
  b : ℤ

/-- `(-1)^n` as an integer. -/
def sgn (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  unfold sgn
  split_ifs <;> omega

theorem sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  unfold sgn
  split_ifs <;> omega

theorem sgn_zero : sgn 0 = 1 := by
  unfold sgn
  simp

theorem sgn_mul_self (n : ℤ) : sgn n * sgn n = 1 := by
  unfold sgn
  split_ifs <;> norm_num

instance : Mul KB := ⟨fun x y => ⟨x.a + y.a, x.b + sgn x.a * y.b⟩⟩
instance : One KB := ⟨⟨0, 0⟩⟩
instance : Inv KB := ⟨fun x => ⟨-x.a, -(sgn x.a * x.b)⟩⟩

theorem mul_def (x y : KB) : x * y = ⟨x.a + y.a, x.b + sgn x.a * y.b⟩ := rfl
theorem one_def : (1 : KB) = ⟨0, 0⟩ := rfl
theorem inv_def (x : KB) : x⁻¹ = ⟨-x.a, -(sgn x.a * x.b)⟩ := rfl

instance : Group KB := Group.ofLeftAxioms
  (fun x y z => by
    simp only [mul_def, KB.mk.injEq]
    refine ⟨by ring, ?_⟩
    rw [sgn_add]
    ring)
  (fun x => by
    cases x
    simp [mul_def, one_def, sgn_zero])
  (fun x => by
    simp only [mul_def, inv_def, one_def, KB.mk.injEq, sgn_neg]
    refine ⟨by ring, by ring⟩)

/-- Lexicographic key; the order on `KB` is pulled back along it. -/
def key (x : KB) : ℤ ×ₗ ℤ := toLex (x.a, x.b)

theorem key_inj : Function.Injective key := by
  intro x y h
  cases x
  cases y
  simp only [key, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

instance : LinearOrder KB := LinearOrder.lift' key key_inj

theorem lt_iff (x y : KB) : x < y ↔ x.a < y.a ∨ (x.a = y.a ∧ x.b < y.b) := by
  show key x < key y ↔ _
  exact Prod.Lex.toLex_lt_toLex

theorem right_inv (c : KB) : StrictMono (fun x : KB => x * c) := by
  intro x y hxy
  simp only
  rw [lt_iff] at hxy ⊢
  simp only [mul_def]
  rcases hxy with h | ⟨h1, h2⟩
  · left
    omega
  · right
    rw [h1]
    exact ⟨rfl, by omega⟩

/-- The five-element set `{1, (1,2), (1,-1), (2,-3), (2,0)}` (identity first). -/
def S : Finset KB := {1, ⟨1, 2⟩, ⟨1, -1⟩, ⟨2, -3⟩, ⟨2, 0⟩}

/-- Its maximum. -/
def m : KB := ⟨2, 0⟩

end OMA.Disproof481946

open OMA.Disproof481946 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481946.main) := by
  intro h
  rcases h KB right_inv S m (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) with h1 | h2
  · have hx : (⟨1, 2⟩ : KB) ∈ Subgroup.closure (S : Set KB) :=
      Subgroup.subset_closure (Finset.mem_coe.2 (by decide +kernel))
    have hy : (⟨2, -3⟩ : KB) ∈ Subgroup.closure (S : Set KB) :=
      Subgroup.subset_closure (Finset.mem_coe.2 (by decide +kernel))
    exact absurd (h1 _ hx _ hy) (by decide +kernel)
  · exact absurd h2 (by decide +kernel)
