import OMAStatements.S_mo_376344
import Mathlib

open OMA.S_mo_376344 Finsupp

namespace OMA.Cx376344

universe u

structure H : Type u where
  a : ℤ
  b : ℤ
  c : ℤ

theorem H.eq_iff (g h : H) : g = h ↔ g.a = h.a ∧ g.b = h.b ∧ g.c = h.c := by
  cases g; cases h; simp

instance : Group H where
  mul g h := ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.a, -g.b, g.a * g.b - g.c⟩
  mul_assoc x y z := by
    rw [H.eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · show x.a + y.a + z.a = x.a + (y.a + z.a)
      ring
    · show x.b + y.b + z.b = x.b + (y.b + z.b)
      ring
    · show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring
  one_mul x := by
    rw [H.eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · show 0 + x.a = x.a
      ring
    · show 0 + x.b = x.b
      ring
    · show 0 + x.c + 0 * x.b = x.c
      ring
  mul_one x := by
    rw [H.eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · show x.a + 0 = x.a
      ring
    · show x.b + 0 = x.b
      ring
    · show x.c + 0 + x.a * 0 = x.c
      ring
  inv_mul_cancel x := by
    rw [H.eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · show -x.a + x.a = 0
      ring
    · show -x.b + x.b = 0
      ring
    · show x.a * x.b - x.c + x.c + (-x.a) * x.b = 0
      ring

@[simp] theorem mul_a (g h : H) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (g h : H) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (g h : H) : (g * h).c = g.c + h.c + g.a * h.b := rfl
@[simp] theorem inv_a (g : H) : (g⁻¹).a = -g.a := rfl
@[simp] theorem inv_b (g : H) : (g⁻¹).b = -g.b := rfl
@[simp] theorem inv_c (g : H) : (g⁻¹).c = g.a * g.b - g.c := rfl
@[simp] theorem one_a : (1 : H).a = 0 := rfl
@[simp] theorem one_b : (1 : H).b = 0 := rfl

def K : Subgroup H where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

def X : H := ⟨1, 0, 0⟩
def Y : H := ⟨0, 1, 0⟩
def Z : H := ⟨0, 0, 1⟩
def V : H := ⟨1, 1, 0⟩

def φ (g h : H) : ℤ := 2 * g.a * h.c + g.a * (g.a - 1) * h.b

noncomputable def Φ : Chains H 2 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun w => φ (w 0) (w 1))

theorem Φ_bd (y : Chains H 3) : Φ (barBoundary H 2 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | single w r =>
    simp [barBoundary, Φ, Fin.sum_univ_three, Fin.contractNth, φ, linearCombination_single]
    ring

theorem Φ_sub (x : Chains H 2) (hx : x ∈ subgroupChains K 2) : Φ x = 0 := by
  rw [subgroupChains, Finsupp.mem_supported] at hx
  simp only [Φ, linearCombination_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨h0, -⟩ : (w 0).a = 0 ∧ (w 0).b = 0 := hx hw 0
  simp [φ, h0]

theorem bd1 (w : Fin 2 → H) : barBoundary H 1 (single w 1) =
    single (fun _ => w 1) 1 - single (fun _ => w 0 * w 1) 1 + single (fun _ => w 0) 1 := by
  have e1 : (fun i : Fin 1 => w i.succ) = fun _ => w 1 := by
    funext i; fin_cases i; rfl
  have e2 : Fin.contractNth 0 (· * ·) w = fun _ => w 0 * w 1 := by
    funext i; fin_cases i; simp [Fin.contractNth]
  have e3 : Fin.contractNth 1 (· * ·) w = fun _ => w 0 := by
    funext i; fin_cases i; simp [Fin.contractNth]
  simp [barBoundary, Fin.sum_univ_two, e1, e2, e3]
  abel

theorem hZV : Z * V = X * Y := by rw [H.eq_iff]; simp [X, Y, Z, V]
theorem hYX : Y * X = V := by rw [H.eq_iff]; simp [X, Y, V]

noncomputable def ζ : Chains H 2 := single ![Z, V] 1 - single ![X, Y] 1 + single ![Y, X] 1

end OMA.Cx376344

open OMA.Cx376344

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376344.main) := by
  intro h
  have hc : ∀ t ∈ K, X * t = t * X := by
    rintro t ⟨h1, h2⟩
    rw [H.eq_iff]
    simp [X, h1, h2]
  have hb : barBoundary H 1 ζ ∈ subgroupChains K 1 := by
    have : barBoundary H 1 ζ = single (fun _ => Z) 1 := by
      simp only [ζ, map_add, map_sub, bd1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hZV, hYX]
      abel
    rw [this]
    exact Finsupp.single_mem_supported ℤ 1 (fun _ => ⟨rfl, rfl⟩)
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.1 ((h H K X hc).2 1 ζ hb)
  obtain ⟨c, rfl⟩ := hy
  have h1 := congrArg Φ hys
  rw [map_add, Φ_bd, Φ_sub s hs, zero_add] at h1
  have h2 : Φ (conjugation X 2 ζ - ζ) = -2 := by
    simp [ζ, conjugation, Φ, linearCombination_single, φ, X, Y, Z, V]
  rw [h2] at h1
  norm_num at h1
