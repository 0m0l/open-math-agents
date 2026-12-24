import OMAStatements.S_mo_319258
import Mathlib

/-!
An even and an odd generator map under delta to elements whose product
is symmetric and nonzero. Its coordinate vanishes on all boundaries,
whereas the proposed lift must negate this product under exchange.
-/

set_option maxHeartbeats 800000 in
open OMA.S_mo_319258 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319258.main) := by
  let gr (p : ℤ) : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :=
    { toFun := fun x => (if p = 0 then x.1 else 0,
        if p = 0 then x.2.1 else 0,
        if p = 1 then x.2.2.1 else 0,
        if p = -1 then x.2.2.2.1 else 0,
        if p = 0 then x.2.2.2.2.1 else 0,
        if p = -1 then x.2.2.2.2.2 else 0)
      map_add' := by intros; split_ifs <;> simp [Prod.ext_iff]
      map_smul' := by intros; split_ifs <;> simp [Prod.ext_iff] }
  let D : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :=
    { toFun := fun x => (0, 0, 0, x.2.1, x.2.2.1, 0)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let M (x y : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :=
    (x.1 * y.1,
     x.1 * y.2.1 + y.1 * x.2.1,
     x.1 * y.2.2.1 + y.1 * x.2.2.1,
     x.1 * y.2.2.2.1 + y.1 * x.2.2.2.1,
     x.1 * y.2.2.2.2.1 + y.1 * x.2.2.2.2.1,
     x.1 * y.2.2.2.2.2 + y.1 * x.2.2.2.2.2 +
       x.2.2.2.1 * y.2.2.2.2.1 + y.2.2.2.1 * x.2.2.2.2.1)
  let m : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :=
    { toFun := fun x =>
        { toFun := M x
          map_add' := by intros; simp [M, Prod.ext_iff]; (repeat' apply And.intro) <;> ring
          map_smul' := by intros; simp [M, Prod.ext_iff]; (repeat' apply And.intro) <;> ring }
      map_add' := by intros; apply LinearMap.ext; intro z; simp [M, Prod.ext_iff]; (repeat' apply And.intro) <;> ring
      map_smul' := by intros; apply LinearMap.ext; intro z; simp [M, Prod.ext_iff]; (repeat' apply And.intro) <;> ring }
  have supp (p : ℤ) (x : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) (h : gr p x = x) :
      p = 0 ∨ p = -1 ∨ p = 1 ∨ x = 0 := by
    by_cases h0 : p = 0
    · exact Or.inl h0
    by_cases h1 : p = -1
    · exact Or.inr (.inl h1)
    by_cases h2 : p = 1
    · exact Or.inr (.inr (.inl h2))
    exact Or.inr (.inr (.inr (by rw [← h]; simp [gr, h0, h1, h2, Prod.ext_iff])))
  let A : DGBV (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) :=
    { grade := gr
      grade_self := by intros; simp [gr, Prod.ext_iff]; tauto
      grade_other := by
        intro p q hp x
        by_cases h : p = 0 <;> by_cases i : p = 1 <;> by_cases j : p = -1 <;>
          simp [gr, Prod.ext_iff, h, i, j] <;> grind
      grade_sum := by
        intro x
        refine ⟨{0, -1, 1}, ?_⟩
        norm_num [gr, Prod.ext_iff]
      mul := m
      unit := (1, 0, 0, 0, 0, 0)
      unit_deg := by simp [gr]
      unit_left := by intro x; simp [m, M]
      unit_right := by intro x; simp [m, M]
      assoc := by intros; simp [m, M, Prod.ext_iff]; (repeat' apply And.intro) <;> ring
      mul_deg := by
        intro p q x y hx hy
        by_cases ax : x = 0
        · simp [ax]
        by_cases ay : y = 0
        · simp [ay]
        rcases (supp p x hx).imp_right (Or.imp_right (fun h => h.resolve_right ax)) with rfl | rfl | rfl <;>
          rcases (supp q y hy).imp_right (Or.imp_right (fun h => h.resolve_right ay)) with rfl | rfl | rfl <;>
          rw [← hx, ← hy] <;> norm_num [gr, m, M, Prod.ext_iff]
      graded_comm := by
        intro p q x y hx hy
        by_cases ax : x = 0
        · simp [ax]
        by_cases ay : y = 0
        · simp [ay]
        rcases (supp p x hx).imp_right (Or.imp_right (fun h => h.resolve_right ax)) with rfl | rfl | rfl <;>
          rcases (supp q y hy).imp_right (Or.imp_right (fun h => h.resolve_right ay)) with rfl | rfl | rfl <;>
          rw [← hx, ← hy] <;> (norm_num [gr, m, M, Prod.ext_iff, sign]; repeat' apply And.intro) <;> ring
      d := 0
      delta := D
      d_deg := by intros; simp
      delta_deg := by
        intro p x hx
        rw [← hx]
        simp [D, gr, Prod.ext_iff, show p - 1 = -1 ↔ p = 0 by omega,
          show p - 1 = 0 ↔ p = 1 by omega]
        tauto
      d_sq := by intros; rfl
      delta_sq := by intros; rfl
      mixed := by intros; simp
      d_leibniz := by intros; simp
      bv_leibniz := by
        intro p q x y z hx hy
        have hp : (p - 1) * q % 2 = 0 ↔ p % 2 ≠ 0 ∨ q % 2 = 0 := by
          rw [Int.mul_emod]
          by_cases h : p % 2 = 0
          · simp [show (p - 1) % 2 = 1 by omega, h]
          · simp [show (p - 1) % 2 = 0 by omega, h]
        have hu (r : ℤ) (v : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) (hv : gr r v = v) (hr : r % 2 ≠ 0) : v.1 = 0 := by
          rw [← hv]
          simp [gr, show r ≠ 0 by omega]
        by_cases h : p % 2 = 0
        · by_cases k : q % 2 = 0
          · simp [bvBracket, sign, hp, h, k, m, M, D, Prod.ext_iff]; ring
          · simp [bvBracket, sign, hp, h, k, m, M, D, Prod.ext_iff, hu q y hy k]; ring
        · simp [bvBracket, sign, hp, h, m, M, D, Prod.ext_iff, hu p x hx h]; ring }
  rintro ⟨l, hl, -⟩
  have H := hl (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) A
  let x : EquivComplex (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) := Finsupp.single 0 (0, 1, 0, 0, 0, 0)
  let y : EquivComplex (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ) := Finsupp.single 0 (0, 0, 1, 0, 0, 0)
  have hx : Homogeneous A 0 x := by
    intro k
    cases k <;> simp [x, A, gr]
  have hy : Homogeneous A 1 y := by
    intro k
    cases k <;> simp [y, A, gr]
  have ed (w : EquivComplex (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) (k : ℕ) : equivDiff A w k = D (w (k+1)) := by
    change (0 : (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) + D (w (k+1)) = _
    rw [zero_add]
  have ex : equivDiff A x = 0 := by
    ext1 k
    simp [ed, x]
  have ey : equivDiff A y = 0 := by
    ext1 k
    simp [ed, y]
  obtain ⟨v, hv⟩ := (H.agrees 0 1 x y hx hy ex ey).2
  obtain ⟨w, hw⟩ := (H.agrees 1 0 y x hy hx ey ex).2
  have hs := H.adjacent_skew 1 ![0, 1] ![x, y] (by
    intro i
    fin_cases i
    · exact hx
    · exact hy) 0 1 rfl
  rw [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] by
    funext i; fin_cases i <;> simp] at hs
  norm_num [sign] at hs
  rw [hs] at hw
  let f (z : EquivComplex (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ)) := (z 0).2.2.2.2.2
  have h₁ := congrArg f hv
  have h₂ := congrArg f hw
  simp only [f, Finsupp.sub_apply, ed, Finsupp.neg_apply] at h₁ h₂
  simp [displayedBracket, x, y, A, m, M, D] at h₁ h₂
  apply one_ne_zero (α := ℂ)
  linear_combination (-1 / 2 : ℂ) * h₁ + (-1 / 2 : ℂ) * h₂
