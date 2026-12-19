import OMAStatements.S_mo_410121
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_410121

theorem x4_sumFin : ∀ {n : Nat} (f : Fin n → Rat), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, Fin.sum_univ_succ, x4_sumFin]

theorem x4_dot {n : Nat} (u v : Fin n → Rat) : dot u v = ∑ i, u i * v i := x4_sumFin _

theorem x4_allzero (A : PosGradedAlg) (hA : ∀ k x, InGradedSq A k x) :
    ∀ k (x : A.carrier k), x = A.zero k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x
    have hx := hA k x
    induction hx with
    | zero k => rfl
    | add_mul h a b u hu ihu =>
      subst h
      rw [ihu ih, A.add_zero]
      rw [ih _ (by omega) a, A.mul_zero_left]

theorem x4_part1 (A : PosGradedAlg) :
      ((∀ k x, InGradedSq A k x) ↔ (∀ k (x : A.carrier k), x = A.zero k)) ∧
      (∀ (M : Nat → Type) (zM : ∀ k, M k) (addM : ∀ k, M k → M k → M k),
        (∀ k y, addM k (zM k) y = y) →
        ∀ (f : SqZeroGradedHom A M zM addM) k x, InGradedSq A k x → f.toFun k x = zM k) := by
  refine ⟨⟨x4_allzero A, fun h k x => ?_⟩, ?_⟩
  · rw [h k x]; exact InGradedSq.zero k
  · intro M zM addM hM f k x hx
    induction hx with
    | zero k => exact f.map_zero k
    | add_mul h a b u hu ihu =>
      subst h
      rw [f.map_add, ihu, f.map_mul, hM]


theorem x4_d2d1 {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) (i j k : Fin n) :
    ceD2 L (ceD1 L α) i j k = 0 := by
  unfold ceD2 ceD1 bracketVec
  simp only [x4_sumFin, x4_dot]
  have key : ∀ l, ∑ m, (L.c i j m * L.c m k l + L.c j k m * L.c m i l + L.c k i m * L.c m j l) = 0 :=
    fun l => by rw [← x4_sumFin]; exact L.jacobi i j k l
  have : ∑ m, ((-∑ l, α l * L.c m k l) * L.c i j m + (-∑ l, α l * L.c m i l) * L.c j k m +
      (-∑ l, α l * L.c m j l) * L.c k i m) =
      -∑ l, α l * ∑ m, (L.c i j m * L.c m k l + L.c j k m * L.c m i l + L.c k i m * L.c m j l) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => ?_))
    ring
  rw [this]
  simp [key]

theorem x4_der_add {n : Nat} (L : FinLieAlg n) {u v : Fin n → Rat} (hu : InDerived L u)
    (hv : InDerived L v) : InDerived L (u + v) := by
  induction hu with
  | zero => convert hv using 1; funext k; simp
  | add_bracket i j r u hu ih =>
    have := InDerived.add_bracket i j r _ ih
    convert this using 1
    funext k; simp [add_assoc]

theorem x4_der_smul {n : Nat} (L : FinLieAlg n) (c : Rat) {u : Fin n → Rat} (hu : InDerived L u) :
    InDerived L (c • u) := by
  induction hu with
  | zero => convert InDerived.zero (L := L) using 1; funext k; simp
  | add_bracket i j r u hu ih =>
    have := InDerived.add_bracket i j (c * r) _ ih
    convert this using 1
    funext k; simp; ring

theorem x4_der_of_span {n : Nat} (L : FinLieAlg n) (v : Fin n → Rat)
    (hv : v ∈ Submodule.span Rat (Set.range (fun p : Fin n × Fin n => bracketVec L p.1 p.2))) :
    InDerived L v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    have := InDerived.add_bracket i j 1 _ (InDerived.zero (L := L))
    convert this using 1
    funext k; simp
  | zero => exact InDerived.zero
  | add x y _ _ hx hy => exact x4_der_add L hx hy
  | smul c x _ hx => exact x4_der_smul L c hx

theorem x4_dot_der {n : Nat} (L : FinLieAlg n) (α : Fin n → Rat) (hα : IsAbelianLieHom L α)
    {v : Fin n → Rat} (hv : InDerived L v) : dot α v = 0 := by
  induction hv with
  | zero => simp [x4_dot]
  | add_bracket i j r u hu ih =>
    have h1 := hα i j
    rw [x4_dot] at ih h1 ⊢
    have : ∑ k, α k * (r * bracketVec L i j k + u k) =
        r * ∑ k, α k * bracketVec L i j k + ∑ k, α k * u k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_); ring
    rw [this, h1, ih]; ring

theorem x4_perfect_iff {n : Nat} (L : FinLieAlg n) :
    IsPerfectLie L ↔ (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0) := by
  constructor
  · intro hP α hα i
    have := x4_dot_der L α hα (hP (Pi.single i 1))
    rw [x4_dot] at this
    simpa [Pi.single_apply] using this
  · intro h v
    by_contra hv
    have hv' : v ∉ Submodule.span Rat (Set.range (fun p : Fin n × Fin n => bracketVec L p.1 p.2)) :=
      fun h' => hv (x4_der_of_span L v h')
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
    have hfe : ∀ w : Fin n → Rat, f w = ∑ i, (f fun j => if i = j then 1 else 0) * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_eq_mul, mul_comm]
    have hα : IsAbelianLieHom L (fun i => f fun j => if i = j then 1 else 0) := by
      intro i j
      rw [x4_dot, ← hfe]
      have : bracketVec L i j ∈ Submodule.span Rat
          (Set.range (fun p : Fin n × Fin n => bracketVec L p.1 p.2)) :=
        Submodule.subset_span ⟨(i, j), rfl⟩
      have h2 : f (bracketVec L i j) ∈ Submodule.map f
          (Submodule.span Rat (Set.range (fun p : Fin n × Fin n => bracketVec L p.1 p.2))) :=
        Submodule.mem_map_of_mem this
      rw [hf] at h2
      simpa using h2
    apply hfv
    rw [hfe v]
    have := h _ hα
    simp [this]

theorem x4_part2 (n : Nat) (L : FinLieAlg n) :
      (∀ (α : Fin n → Rat) (i j k : Fin n), ceD2 L (ceD1 L α) i j k = 0) ∧
      (IsPerfectLie L ↔ (∀ α : Fin n → Rat, IsAbelianLieHom L α → ∀ i, α i = 0)) ∧
      (IsPerfectLie L ↔ IsPerfectCE L) := by
  refine ⟨x4_d2d1 L, x4_perfect_iff L, ?_⟩
  rw [x4_perfect_iff]
  unfold IsPerfectCE IsAbelianLieHom ceD1
  simp only [neg_eq_zero]


/-- the closed sub-CDGA with zero differential -/
def x4closed (A : AugCDGA) : AugCDGA where
  I := {x : A.I // A.d x = A.zero}
  zero := ⟨A.zero, A.d_zero⟩
  add x y := ⟨A.add x.1 y.1, by rw [A.d_add, x.2, y.2, A.add_zero]⟩
  mul x y := ⟨A.mul x.1 y.1, by
    rw [A.d_mul, x.2, y.2, A.mul_zero_left, A.mul_zero_right, A.add_zero]⟩
  d _ := ⟨A.zero, A.d_zero⟩
  add_zero x := Subtype.ext (A.add_zero x.1)
  mul_zero_left x := Subtype.ext (A.mul_zero_left x.1)
  mul_zero_right x := Subtype.ext (A.mul_zero_right x.1)
  d_zero := rfl
  d_add _ _ := Subtype.ext (A.add_zero A.zero).symm
  d_mul _ _ := Subtype.ext (by
    show A.zero = A.add (A.mul A.zero _) (A.mul _ A.zero)
    rw [A.mul_zero_left, A.mul_zero_right, A.add_zero])

/-- inclusion -/
def x4incl (A : AugCDGA) : AugCDGAHom (x4closed A) A where
  toFun x := x.1
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_d x := x.2.symm

theorem x4_part3 (A : AugCDGA) :
      IsPerfectCDGA A ↔
        (∀ (B : AugCDGA), (∀ b : B.I, B.d b = B.zero) →
          ∀ (f : AugCDGAHom B A) (b : B.I), InIdealSq A (f.toFun b)) := by
  constructor
  · intro hP B hB f b
    apply hP
    rw [← f.map_d, hB, f.map_zero]
  · intro h x hx
    exact h (x4closed A) (fun _ => rfl) (x4incl A) ⟨x, hx⟩

/-- integer table -/
def x4sl2Z : Fin 3 → Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => -2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => -1
  | _, _, _ => 0
theorem x4sl2Z_cast : ∀ i j k, sl2Const i j k = ((x4sl2Z i j k : Int) : Rat) := by decide

theorem x4sl2Z_jac : ∀ i j k l : Fin 3, (x4sl2Z i j 0 * x4sl2Z 0 k l + x4sl2Z j k 0 * x4sl2Z 0 i l + x4sl2Z k i 0 * x4sl2Z 0 j l) + (x4sl2Z i j 1 * x4sl2Z 1 k l + x4sl2Z j k 1 * x4sl2Z 1 i l + x4sl2Z k i 1 * x4sl2Z 1 j l) + (x4sl2Z i j 2 * x4sl2Z 2 k l + x4sl2Z j k 2 * x4sl2Z 2 i l + x4sl2Z k i 2 * x4sl2Z 2 j l) = 0 := by decide

/-- integer table -/
def x4heZ : Fin 3 → Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -1
  | _, _, _ => 0
theorem x4heZ_cast : ∀ i j k, heis3Const i j k = ((x4heZ i j k : Int) : Rat) := by decide

theorem x4heZ_jac : ∀ i j k l : Fin 3, (x4heZ i j 0 * x4heZ 0 k l + x4heZ j k 0 * x4heZ 0 i l + x4heZ k i 0 * x4heZ 0 j l) + (x4heZ i j 1 * x4heZ 1 k l + x4heZ j k 1 * x4heZ 1 i l + x4heZ k i 1 * x4heZ 1 j l) + (x4heZ i j 2 * x4heZ 2 k l + x4heZ j k 2 * x4heZ 2 i l + x4heZ k i 2 * x4heZ 2 j l) = 0 := by decide

/-- sl2 -/
def x4sl2 : FinLieAlg 3 where
  c := sl2Const
  antisymm := by
    decide
  jacobi := by
    intro i j k l
    rw [x4_sumFin, Fin.sum_univ_three]
    simp only [x4sl2Z_cast]
    exact_mod_cast x4sl2Z_jac i j k l

/-- heis -/
def x4heis : FinLieAlg 3 where
  c := heis3Const
  antisymm := by
    decide
  jacobi := by
    intro i j k l
    rw [x4_sumFin, Fin.sum_univ_three]
    simp only [x4heZ_cast]
    exact_mod_cast x4heZ_jac i j k l

theorem x4_sl2_perf : IsPerfectLie x4sl2 := by
  rw [x4_perfect_iff]
  intro α hα
  have h1 := hα 0 1
  have h2 := hα 0 2
  have h3 := hα 1 2
  have w010 : sl2Const 0 1 0 = 0 := by decide
  have w011 : sl2Const 0 1 1 = 2 := by decide
  have w012 : sl2Const 0 1 2 = 0 := by decide
  have w020 : sl2Const 0 2 0 = 0 := by decide
  have w021 : sl2Const 0 2 1 = 0 := by decide
  have w022 : sl2Const 0 2 2 = -2 := by decide
  have w120 : sl2Const 1 2 0 = 1 := by decide
  have w121 : sl2Const 1 2 1 = 0 := by decide
  have w122 : sl2Const 1 2 2 = 0 := by decide
  simp [x4_dot, Fin.sum_univ_three, bracketVec, x4sl2, w010, w011, w012, w020, w021, w022, w120, w121, w122] at h1 h2 h3
  intro i
  fin_cases i <;> simp_all

theorem x4_heis_np : ¬ IsPerfectLie x4heis := by
  rw [x4_perfect_iff]
  intro h
  have := h (fun i => if i = 0 then 1 else 0) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dot, sumFin, bracketVec, x4heis, heis3Const]) 0
  simp at this

theorem x4_part4 :
    ((∃ L : FinLieAlg 3, L.c = sl2Const ∧ IsPerfectLie L ∧ IsPerfectCE L) ∧
     (∃ L : FinLieAlg 3, L.c = heis3Const ∧ (∃ i j k, L.c i j k ≠ 0) ∧
       ¬IsPerfectLie L ∧ ¬IsPerfectCE L)) := by
  refine ⟨⟨x4sl2, rfl, x4_sl2_perf, (x4_part2 3 x4sl2).2.2.1 x4_sl2_perf⟩,
    ⟨x4heis, rfl, ⟨0, 1, 2, by show heis3Const 0 1 2 ≠ 0; decide⟩, x4_heis_np,
      fun h => x4_heis_np ((x4_part2 3 x4heis).2.2.2 h)⟩⟩

end OMA.S_mo_410121

open OMA.S_mo_410121 in
theorem OMA.solution : type_of% @OMA.S_mo_410121.main :=
  ⟨x4_part1, x4_part2, x4_part3, x4_part4⟩
