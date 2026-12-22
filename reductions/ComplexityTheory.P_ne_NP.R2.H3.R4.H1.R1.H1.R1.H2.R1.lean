import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H2_R1

open ComplexityTheory

private theorem field_power_bound (w : List Bool) :
    let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
    let fields := fun w : List Bool => ((w.toChunks 2).splitOn [false,false]).map
      (fun l => val (l.map (fun p => p.getLastD false)))
    (fields w).tail.prod < 2^w.length ∨ (fields w).tail.prod = 1 := by
  intro val fields
  have hv (l : List Bool) : val l < 2 ^ l.length := by
    induction l with
    | nil => exact Nat.zero_lt_one
    | cons b l ih =>
      change b.toNat + 2 * val l < 2 ^ (l.length + 1)
      rw [pow_succ]
      have : b.toNat ≤ 1 := by cases b <;> decide
      omega
  have count (xs : List Bool) (a : Array Bool) (acc : Array (List Bool)) :
      (List.toChunks.go 2 xs a acc).length ≤ acc.size + xs.length + 1 := by
    induction xs generalizing a acc with
    | nil => simp [List.toChunks.go]
    | cons x xs ih =>
      rw [List.toChunks.go]
      split
      · apply (ih _ _).trans
        simp only [Array.size_push, List.length_cons]
        omega
      · apply (ih _ _).trans
        simp only [List.length_cons]
        omega
  have hc : (w.toChunks 2).length ≤ w.length := by
    cases w with
    | nil => exact le_rfl
    | cons x xs => simpa [List.toChunks] using count xs #[x] #[]
  let f := fun l : List (List Bool) => val (l.map (fun p => p.getLastD false))
  let sep := [[false, false]]
  have hp (ls : List (List (List Bool))) :
      (ls.map f).prod ≤ 2 ^ (sep.intercalate ls).length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have hf : f l ≤ 2 ^ l.length := by
        simpa [f] using (hv (l.map (fun p => p.getLastD false))).le
      rw [List.map_cons, List.prod_cons]
      apply (Nat.mul_le_mul hf ih).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      cases ls with
      | nil => simp
      | cons => rw [List.intercalate_cons_cons, List.length_append, List.length_append]; omega
  change ((((w.toChunks 2).splitOn [false,false]).map f).tail.prod < 2 ^ w.length ∨
    (((w.toChunks 2).splitOn [false,false]).map f).tail.prod = 1)
  have he : sep.intercalate ((w.toChunks 2).splitOn [false,false]) = w.toChunks 2 :=
    List.intercalate_splitOn _
  rw [← he] at hc
  cases hs : (w.toChunks 2).splitOn [false,false] with
  | nil => exact Or.inr rfl
  | cons l ls =>
    cases ls with
    | nil => exact Or.inr rfl
    | cons m ms =>
      left
      apply (hp (m :: ms)).trans_lt
      apply Nat.pow_lt_pow_right (by decide)
      rw [hs, List.intercalate_cons_cons, List.length_append, List.length_append] at hc
      have : sep.length = 1 := rfl
      omega

/-- Recognize a header certifying full order, independently of the exponent. -/
def H1 : Prop :=
  IsPolyTime (fun n : ℕ => decide (Nat.Prime n)) →
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n+1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1
  ∃ check : List Bool → Bool, IsPolyTime check ∧
    ∀ w, check w = true ↔ valid ((fields w).headD 0) (fields w).tail

/-- Compute the guarded power on separate inputs. Only the numeric fit of the
order is required. The guard can be any polynomial-time header predicate. -/
def H2 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  ∀ check : List Bool → Bool, IsPolyTime check →
    ∃ G : List Bool × List Bool → List Bool, IsPolyTime G ∧
      ∀ w x : List Bool, (fields w).tail.prod ≤ 2^x.length →
        let g := (fields w).headD 0
        let n := (fields w).tail.prod
        (G (w,x)).length = x.length ∧
          val (G (w,x)) = if check w = true ∧ val x < n then g ^ val x % (n+1) - 1 else val x

/-- Split at the midpoint, apply the payload map and restore the header. -/
def H3 : Prop :=
  ∀ G : List Bool × List Bool → List Bool, IsPolyTime G →
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ w x : List Bool, (w.length + x.length) / 2 = w.length → f (w ++ x) = w ++ G (w,x)

/-- Polynomial-time primality on binary naturals for checking each supplied factor. -/
def H4 : Prop :=
  IsPolyTime (fun n : ℕ => decide (Nat.Prime n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1.H2 := by
  intro header power frame prime
  obtain ⟨check, fast, spec⟩ := header prime
  obtain ⟨G, time, run⟩ := power check fast
  obtain ⟨f, hf, split⟩ := frame G time
  refine ⟨f, hf, ?_⟩
  intro w x hw
  have hwx : w.length ≤ x.length := by omega
  have bound := field_power_bound w
  have pow : 2^w.length ≤ (2:ℕ)^x.length := Nat.pow_le_pow_right (by decide) hwx
  have one : 1 ≤ (2:ℕ)^x.length := Nat.one_le_pow _ _ (by decide)
  obtain ⟨size, eq⟩ := run w x (bound.elim (fun h => h.le.trans pow) (fun h => h.le.trans one))
  refine ⟨G (w,x), split w x hw, size, ?_⟩
  simpa only [spec w] using eq

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H2_R1
