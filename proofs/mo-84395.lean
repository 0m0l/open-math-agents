import OMAStatements.S_mo_84395
import Mathlib

namespace OMA.P84395
open OMA.S_mo_84395

def Lgen : ℕ → OMA.S_mo_84395.Complex
  | 1 => {{0}}
  | 2 => {{0, 1}}
  | 3 => {{0, 2}, {1}}
  | 4 => {{0, 3}, {1, 2}, {1, 3}}
  | 5 => {{0, 1}, {0, 4}, {1, 3}, {2, 3}, {2, 4}}
  | _ => ∅

def Kx : OMA.S_mo_84395.Complex := {(∅ : Face), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}}

lemma stage_eq : stage Lgen 5 = Kx := by decide +kernel

def zc (e : Face) : ℤ :=
  if e = {0, 1} then 1 else if e = {0, 5} then -1 else if e = {1, 2} then 1 else
  if e = {1, 3} then 1 else if e = {1, 4} then -1 else if e = {2, 3} then 1 else
  if e = {2, 4} then 1 else if e = {2, 5} then -1 else if e = {3, 4} then 1 else
  if e = {3, 5} then 1 else if e = {4, 5} then 1 else 0

def wc (e : Face) : ℤ :=
  if e = {0, 1} ∨ e = {0, 2} ∨ e = {1, 5} ∨ e = {2, 3} ∨ e = {3, 5} then 1 else 0

def delta (e t : Face) : ℤ :=
  (if incidence e t = 1 then 1 else 0) - (if incidence e t = -1 then 1 else 0)

def coef (K : OMA.S_mo_84395.Complex) (t : Face) : ℤ :=
  ∑ e ∈ K.filter (fun e => e.card = 2), wc e * delta e t

lemma boundary_eq (K : OMA.S_mo_84395.Complex) (b : Face → ℤ) (e : Face) :
    boundary K b e = ∑ t ∈ K, b t * delta e t := by
  unfold boundary delta
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

lemma pairing (K : OMA.S_mo_84395.Complex) (b : Face → ℤ) :
    ∑ e ∈ K.filter (fun e => e.card = 2), wc e * boundary K b e = ∑ t ∈ K, b t * coef K t := by
  simp_rw [boundary_eq, Finset.mul_sum, coef, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
  ring

lemma coef_even : ∀ t ∈ Kx, (2 : ℤ) ∣ coef Kx t := by decide +kernel

lemma z_odd : ¬ (2 : ℤ) ∣ ∑ e ∈ Kx.filter (fun e => e.card = 2), wc e * zc e := by decide +kernel

lemma z_cycle : ∀ s ∈ Kx, s.card = 1 → boundary Kx zc s = 0 := by decide +kernel

lemma z_torsion : ∀ s ∈ Kx, s.card = 1 + 1 → boundary Kx (fun _ => 1) s = ((2 : ℕ) : ℤ) * zc s := by
  decide +kernel

end OMA.P84395

open OMA.P84395 OMA.S_mo_84395 in
theorem OMA.solution : type_of% @OMA.S_mo_84395.main := by
  intro h
  have hT := h Lgen 5
  rw [stage_eq] at hT
  obtain ⟨b, hb⟩ := hT 1 zc (Or.inr z_cycle) 2 (by norm_num) ⟨fun _ => 1, z_torsion⟩
  apply z_odd
  have : ∑ e ∈ Kx.filter (fun e => e.card = 2), wc e * zc e =
      ∑ e ∈ Kx.filter (fun e => e.card = 2), wc e * boundary Kx b e := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    rw [hb e he.1 he.2]
  rw [this, pairing]
  exact Finset.dvd_sum fun t ht => dvd_mul_of_dvd_right (coef_even t ht) _
