import OMAStatements.S_mo_356070

open OMA.S_mo_356070
open scoped Matrix

namespace OMA.P_mo_356070

/-! ### Part 1: Proof of `EtaEnumeration` -/

private lemma cuspGrid_mem : ∀ (n : ℕ) (weights : Fin n → ℕ) (budget : ℕ) (v : Fin n → ℕ),
    (∀ i, 0 < weights i) →
    (v ∈ cuspGrid n weights budget ↔ ∑ i : Fin n, weights i * v i = budget)
  | 0, _, budget, v, _ => by
    simp only [cuspGrid, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs with h
    · subst h
      simp only [List.mem_singleton, iff_true]
      funext i; exact i.elim0
    · simp only [List.not_mem_nil, false_iff]
      exact Ne.symm h
  | n + 1, weights, budget, v, hw => by
    simp only [cuspGrid, List.mem_flatMap, List.mem_range, List.mem_map]
    rw [Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, w, hw_mem, rfl⟩
      have hih := (cuspGrid_mem n (fun i => weights i.succ) (budget - weights 0 * a) w
        (fun i => hw i.succ)).mp hw_mem
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hih]
      have hle : weights 0 * a ≤ budget := by
        have ha' : a ≤ budget / weights 0 := Nat.lt_succ_iff.mp ha
        calc weights 0 * a ≤ weights 0 * (budget / weights 0) := Nat.mul_le_mul_left _ ha'
          _ ≤ budget := Nat.mul_div_le budget (weights 0)
      exact Nat.add_sub_of_le hle
    · intro hsum
      have hle : weights 0 * v 0 ≤ budget := by omega
      have ha : v 0 < budget / weights 0 + 1 := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (hw 0), mul_comm]
        exact hle
      refine ⟨v 0, ha, fun i => v i.succ, ?_, ?_⟩
      · rw [cuspGrid_mem n (fun i => weights i.succ) (budget - weights 0 * v 0) _ (fun i => hw i.succ)]
        omega
      · funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp

private lemma orderEntry_one {N d : ℕ} (_hN : 0 < N) :
    orderEntry N 1 d = N / d := by
  simp [orderEntry]

private lemma orderEntry_self {N d : ℕ} (hN : 0 < N) (hd : d ∣ N) :
    orderEntry N N d = d := by
  dsimp only [orderEntry]
  have h1 : Nat.gcd (N * N) N = N := Nat.gcd_eq_right (dvd_mul_left N N)
  have h2 : Nat.gcd N d = d := Nat.gcd_eq_right hd
  rw [h1, Nat.div_self hN, one_mul, h2, sq, Nat.mul_div_cancel_left d (Nat.pos_of_dvd_of_pos hd hN)]

private lemma etaEnumeration_proof : EtaEnumeration := by
  intro N n d zeroCusp infinityCusp inverse scale index twiceWeight weights
    hN _ hdivs hzero hinf _ hscale hindex hw A hAinv hinvA hcol r
  have hscaleZ : (scale : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hscale.ne'
  have hindexZ : (index : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hindex.ne'
  have hd_dvd : ∀ i : Fin n, d i ∣ N := fun i =>
    Nat.dvd_of_mem_divisors ((hdivs (d i)).mpr ⟨i, rfl⟩)
  have hrow_zero : ∀ v : Fin n → ℤ, (A *ᵥ v) zeroCusp = ∑ i, (N / d i : ℕ) * v i := by
    intro v
    simp only [Matrix.mulVec, dotProduct, A, cuspMatrix, hzero, orderEntry_one hN]
  have hrow_inf : ∀ v : Fin n → ℤ, (A *ᵥ v) infinityCusp = ∑ i, (d i : ℤ) * v i := by
    intro v
    simp only [Matrix.mulVec, dotProduct, A, cuspMatrix, hinf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [orderEntry_self hN (hd_dvd i)]
  have hweight_sum : ∀ v : Fin n → ℤ,
      ∑ i, (weights i : ℤ) * (A *ᵥ v) i = (index : ℤ) * ∑ j, v j := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∑ i, (weights i : ℤ) * (A i j * v j) = (∑ i, (weights i : ℤ) * A i j) * v j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hcol j]
  simp only [enumerate, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨orders, hgrid, ⟨h24z, h24i, hdiv⟩, rfl⟩
    have hscale_r : (scale : ℤ) • recover inverse scale orders = inverse *ᵥ (fun j => (orders j : ℤ)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, recover]
      exact Int.mul_ediv_cancel' (hdiv i)
    have hAr : A *ᵥ recover inverse scale orders = fun j => (orders j : ℤ) := by
      have h1 : (scale : ℤ) • (A *ᵥ recover inverse scale orders) = (scale : ℤ) • (fun j => (orders j : ℤ)) := by
        rw [← Matrix.mulVec_smul, hscale_r, Matrix.mulVec_mulVec, hAinv, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext t
      have ht := congrFun h1 t
      simp only [Pi.smul_apply, smul_eq_mul] at ht
      exact mul_left_cancel₀ hscaleZ ht
    have hgrid_sum : ∑ i, weights i * orders i = index * twiceWeight :=
      (cuspGrid_mem n weights (index * twiceWeight) orders hw).mp hgrid
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (index : ℤ) * ∑ j, recover inverse scale orders j = (index : ℤ) * (twiceWeight : ℤ) := by
        rw [← hweight_sum, hAr]
        dsimp only; exact_mod_cast hgrid_sum
      exact mul_left_cancel₀ hindexZ h1
    · rw [← hrow_inf, hAr]
      dsimp only; exact_mod_cast h24i
    · rw [← hrow_zero, hAr]
      dsimp only; exact_mod_cast h24z
    · intro t
      change 0 ≤ (A *ᵥ recover inverse scale orders) t
      rw [hAr]
      exact Nat.cast_nonneg _
  · rintro ⟨hw_eq, h24i, h24z, hnn⟩
    let orders : Fin n → ℕ := fun t => ((A *ᵥ r) t).toNat
    have hord_cast : ∀ t, (orders t : ℤ) = (A *ᵥ r) t := fun t =>
      Int.toNat_of_nonneg (hnn t)
    have hord_eq : (fun j => (orders j : ℤ)) = A *ᵥ r := funext hord_cast
    have hinv_ord : inverse *ᵥ (fun j => (orders j : ℤ)) = (scale : ℤ) • r := by
      rw [hord_eq, Matrix.mulVec_mulVec, hinvA, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨orders, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [cuspGrid_mem n weights (index * twiceWeight) orders hw]
      have h1 : ((∑ i, weights i * orders i : ℕ) : ℤ) = ((index * twiceWeight : ℕ) : ℤ) := by
        push_cast
        have h2 : ∑ i, (weights i : ℤ) * (orders i : ℤ) = ∑ i, (weights i : ℤ) * (A *ᵥ r) i := by
          refine Finset.sum_congr rfl fun i _ => by rw [hord_cast]
        rw [h2, hweight_sum, hw_eq]
      exact_mod_cast h1
    · have h1 : (24 : ℤ) ∣ (orders zeroCusp : ℤ) := by rw [hord_cast, hrow_zero]; exact h24z
      exact_mod_cast h1
    · have h1 : (24 : ℤ) ∣ (orders infinityCusp : ℤ) := by rw [hord_cast, hrow_inf]; exact h24i
      exact_mod_cast h1
    · intro i
      rw [hinv_ord]
      exact ⟨r i, rfl⟩
    · funext i
      simp only [recover, hinv_ord, Pi.smul_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel_left (r i) hscaleZ

/-! ### Part 2: Pruned enumeration for `N = 60`, `twiceWeight = 3` -/

private def invOdd (j k : Fin 4) : ℤ :=
  match j, k with
  | 0, 0 => 15 | 0, 1 => -5 | 0, 2 => -3 | 0, 3 => 1
  | 1, 0 => -5 | 1, 1 => 15 | 1, 2 => 1  | 1, 3 => -3
  | 2, 0 => -3 | 2, 1 => 1  | 2, 2 => 15 | 2, 3 => -5
  | 3, 0 => 1  | 3, 1 => -3 | 3, 2 => -5 | 3, 3 => 15

private def dotOdd (j : Fin 4) (a0 a1 a2 a3 : ℤ) : ℤ :=
  invOdd j 0 * a0 + invOdd j 1 * a1 + invOdd j 2 * a2 + invOdd j 3 * a3

private def validT : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 35).flatMap fun t0 =>
    (List.range (35 - t0)).flatMap fun t1 =>
      (List.range (35 - t0 - t1)).filterMap fun t2 =>
        let t3 := 34 - t0 - t1 - t2
        if (dotOdd 0 t0 t1 t2 t3 + 4) % 96 = 0 ∧
           (dotOdd 1 t0 t1 t2 t3 + 4) % 96 = 0 ∧
           (dotOdd 2 t0 t1 t2 t3 + 4) % 96 = 0 ∧
           (dotOdd 3 t0 t1 t2 t3 + 4) % 96 = 0 then
          some (t0, t1, t2, t3)
        else none

private def validTX : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
  validT.flatMap fun t =>
    let (t0, t1, t2, t3) := t
    (List.range (t0 / 2 + 1)).flatMap fun (x0 : ℕ) =>
      (List.range (t1 / 2 + 1)).flatMap fun (x1 : ℕ) =>
        (List.range (t2 / 2 + 1)).flatMap fun (x2 : ℕ) =>
          (List.range (t3 / 2 + 1)).filterMap fun (x3 : ℕ) =>
            let d0 := 3 * (x0 : ℤ) - t0
            let d1 := 3 * (x1 : ℤ) - t1
            let d2 := 3 * (x2 : ℤ) - t2
            let d3 := 3 * (x3 : ℤ) - t3
            if (dotOdd 0 d0 d1 d2 d3 - 4) % 24 = 0 ∧
               (dotOdd 1 d0 d1 d2 d3 - 4) % 24 = 0 ∧
               (dotOdd 2 d0 d1 d2 d3 - 4) % 24 = 0 ∧
               (dotOdd 3 d0 d1 d2 d3 - 4) % 24 = 0 then
              some (t, (x0, x1, x2, x3))
            else none

private def validTXU : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
  validTX.flatMap fun tx =>
    let ((t0, t1, t2, t3), (x0, x1, x2, x3)) := tx
    let sp0 := dotOdd 0 (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4
    let sp1 := dotOdd 1 (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4
    let sp2 := dotOdd 2 (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4
    let sp3 := dotOdd 3 (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4
    (List.range (x0 + 1)).flatMap fun (u0 : ℕ) =>
      (List.range (x1 + 1)).flatMap fun (u1 : ℕ) =>
        (List.range (x2 + 1)).flatMap fun (u2 : ℕ) =>
          (List.range (x3 + 1)).filterMap fun (u3 : ℕ) =>
            let a0 := 2 * (u0 : ℤ) - x0
            let a1 := 2 * (u1 : ℤ) - x1
            let a2 := 2 * (u2 : ℤ) - x2
            let a3 := 2 * (u3 : ℤ) - x3
            let sm0 := dotOdd 0 a0 a1 a2 a3
            let sm1 := dotOdd 1 a0 a1 a2 a3
            let sm2 := dotOdd 2 a0 a1 a2 a3
            let sm3 := dotOdd 3 a0 a1 a2 a3
            if (sp0 + sm0) % 48 = 0 ∧ (sp0 - sm0) % 48 = 0 ∧
               (sp1 + sm1) % 48 = 0 ∧ (sp1 - sm1) % 48 = 0 ∧
               (sp2 + sm2) % 48 = 0 ∧ (sp2 - sm2) % 48 = 0 ∧
               (sp3 + sm3) % 48 = 0 ∧ (sp3 - sm3) % 48 = 0 then
              some ((t0, t1, t2, t3), (x0, x1, x2, x3), (u0, u1, u2, u3))
            else none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma validTXU_length : validTXU.length = 1224 := by decide

private abbrev TXU := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)

private def decodeTXU (txu : TXU) : Fin 3 × Fin 4 → ℤ :=
  let ((t0, t1, t2, t3), (x0, x1, x2, x3), (u0, u1, u2, u3)) := txu
  fun ⟨i, j⟩ =>
    let sp := dotOdd j (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4
    let sm := dotOdd j (2 * (u0 : ℤ) - x0) (2 * (u1 : ℤ) - x1) (2 * (u2 : ℤ) - x2) (2 * (u3 : ℤ) - x3)
    let st := dotOdd j t0 t1 t2 t3 + 4
    match i with
    | 0 => (sp + sm) / 48
    | 1 => st / 96 - (sp + sm) / 48 - (sp - sm) / 48
    | 2 => (sp - sm) / 48

private lemma validT_mem (t : ℕ × ℕ × ℕ × ℕ) :
    t ∈ validT ↔
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = 34 ∧
      (dotOdd 0 t.1 t.2.1 t.2.2.1 t.2.2.2 + 4) % 96 = 0 ∧
      (dotOdd 1 t.1 t.2.1 t.2.2.1 t.2.2.2 + 4) % 96 = 0 ∧
      (dotOdd 2 t.1 t.2.1 t.2.2.1 t.2.2.2 + 4) % 96 = 0 ∧
      (dotOdd 3 t.1 t.2.1 t.2.2.1 t.2.2.2 + 4) % 96 = 0 := by
  rcases t with ⟨t0, t1, t2, t3⟩
  simp only [validT, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hcond, rfl, rfl, rfl, rfl⟩
    exact ⟨by omega, hcond⟩
  · rintro ⟨hsum, hcond⟩
    refine ⟨t0, by omega, t1, by omega, t2, by omega, ?_, rfl, rfl, rfl, by omega⟩
    have ht3 : 34 - t0 - t1 - t2 = t3 := by omega
    rw [ht3]; exact hcond

private lemma validTX_mem (t x : ℕ × ℕ × ℕ × ℕ) :
    (t, x) ∈ validTX ↔
      t ∈ validT ∧
      x.1 ≤ t.1 / 2 ∧ x.2.1 ≤ t.2.1 / 2 ∧ x.2.2.1 ≤ t.2.2.1 / 2 ∧ x.2.2.2 ≤ t.2.2.2 / 2 ∧
      (dotOdd 0 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4) % 24 = 0 ∧
      (dotOdd 1 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4) % 24 = 0 ∧
      (dotOdd 2 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4) % 24 = 0 ∧
      (dotOdd 3 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4) % 24 = 0 := by
  rcases t with ⟨t0, t1, t2, t3⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  simp only [validTX, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a0, a1, a2, a3⟩, ht, b0, hb0, b1, hb1, b2, hb2, b3, hb3, hcond, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    dsimp at hb0 hb1 hb2 hb3 hcond ⊢
    exact ⟨ht, by omega, by omega, by omega, by omega, hcond⟩
  · rintro ⟨ht, hx0, hx1, hx2, hx3, hcond⟩
    refine ⟨(t0, t1, t2, t3), ht, x0, ?_, x1, ?_, x2, ?_, x3, ?_, hcond, rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp; omega)

private lemma validTXU_mem (t x u : ℕ × ℕ × ℕ × ℕ) :
    (t, x, u) ∈ validTXU ↔
      (t, x) ∈ validTX ∧
      u.1 ≤ x.1 ∧ u.2.1 ≤ x.2.1 ∧ u.2.2.1 ≤ x.2.2.1 ∧ u.2.2.2 ≤ x.2.2.2 ∧
      let sp0 := dotOdd 0 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4
      let sp1 := dotOdd 1 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4
      let sp2 := dotOdd 2 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4
      let sp3 := dotOdd 3 (3 * (x.1 : ℤ) - t.1) (3 * (x.2.1 : ℤ) - t.2.1) (3 * (x.2.2.1 : ℤ) - t.2.2.1) (3 * (x.2.2.2 : ℤ) - t.2.2.2) - 4
      let sm0 := dotOdd 0 (2 * (u.1 : ℤ) - x.1) (2 * (u.2.1 : ℤ) - x.2.1) (2 * (u.2.2.1 : ℤ) - x.2.2.1) (2 * (u.2.2.2 : ℤ) - x.2.2.2)
      let sm1 := dotOdd 1 (2 * (u.1 : ℤ) - x.1) (2 * (u.2.1 : ℤ) - x.2.1) (2 * (u.2.2.1 : ℤ) - x.2.2.1) (2 * (u.2.2.2 : ℤ) - x.2.2.2)
      let sm2 := dotOdd 2 (2 * (u.1 : ℤ) - x.1) (2 * (u.2.1 : ℤ) - x.2.1) (2 * (u.2.2.1 : ℤ) - x.2.2.1) (2 * (u.2.2.2 : ℤ) - x.2.2.2)
      let sm3 := dotOdd 3 (2 * (u.1 : ℤ) - x.1) (2 * (u.2.1 : ℤ) - x.2.1) (2 * (u.2.2.1 : ℤ) - x.2.2.1) (2 * (u.2.2.2 : ℤ) - x.2.2.2)
      (sp0 + sm0) % 48 = 0 ∧ (sp0 - sm0) % 48 = 0 ∧
      (sp1 + sm1) % 48 = 0 ∧ (sp1 - sm1) % 48 = 0 ∧
      (sp2 + sm2) % 48 = 0 ∧ (sp2 - sm2) % 48 = 0 ∧
      (sp3 + sm3) % 48 = 0 ∧ (sp3 - sm3) % 48 = 0 := by
  rcases t with ⟨t0, t1, t2, t3⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases u with ⟨u0, u1, u2, u3⟩
  simp only [validTXU, List.mem_flatMap, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩, htx, c0, hc0, c1, hc1, c2, hc2, c3, hc3, hcond, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    dsimp at hc0 hc1 hc2 hc3 hcond ⊢
    exact ⟨htx, by omega, by omega, by omega, by omega, hcond⟩
  · rintro ⟨htx, hu0, hu1, hu2, hu3, hcond⟩
    refine ⟨((t0, t1, t2, t3), (x0, x1, x2, x3)), htx, u0, ?_, u1, ?_, u2, ?_, u3, ?_, hcond, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ <;> (dsimp; omega)

private lemma nodup_filterMap_of_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a b y, f a = some y → f b = some y → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.nodup_cons] at hl
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using ih hl.2
    | some y =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons, List.mem_filterMap]
      refine ⟨?_, ih hl.2⟩
      rintro ⟨b, hb, hfb⟩
      exact hl.1 (hinj a b y hfa hfb ▸ hb)

private lemma validT_nodup : validT.Nodup := by
  unfold validT
  refine List.nodup_flatMap.mpr ⟨fun t0 _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun t1 _ => ?_, ?_⟩
    · refine nodup_filterMap_of_inj List.nodup_range fun a b y ha hb => ?_
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
      have h := ha.2.trans hb.2.symm
      injection h with _ h; injection h with _ h; injection h
    · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun x hxa hxb => by
        simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hxa hxb
        rcases hxa with ⟨_, _, _, rfl⟩; rcases hxb with ⟨_, _, _, h⟩
        exact hab (by injection h with _ h; injection h with h _; exact h.symm)
  · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun x hxa hxb => by
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hxa hxb
      rcases hxa with ⟨_, _, _, _, _, rfl⟩; rcases hxb with ⟨_, _, _, _, _, h⟩
      exact hab (by injection h with h _; exact h.symm)

private lemma validTX_nodup : validTX.Nodup := by
  unfold validTX
  refine List.nodup_flatMap.mpr ⟨fun ⟨t0, t1, t2, t3⟩ _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun (x0 : ℕ) _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun (x1 : ℕ) _ => ?_, ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun (x2 : ℕ) _ => ?_, ?_⟩
        · refine nodup_filterMap_of_inj List.nodup_range fun (a b : ℕ) y ha hb => ?_
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
          have h := ha.2.trans hb.2.symm
          injection h with _ h; injection h with _ h; injection h with _ h; injection h
        · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
            simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
            rcases hya with ⟨_, _, _, rfl⟩; rcases hyb with ⟨_, _, _, h⟩
            exact hab (by injection h with _ h; injection h with _ h; injection h with _ h; injection h with h _; exact h.symm)
      · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
          simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
          rcases hya with ⟨_, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, h⟩
          exact hab (by injection h with _ h; injection h with _ h; injection h with h _; exact h.symm)
    · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
        simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
        rcases hya with ⟨_, _, _, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, _, _, h⟩
        exact hab (by injection h with _ h; injection h with h _; exact h.symm)
  · exact validT_nodup.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
      rcases hya with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, _, _, _, _, h⟩
      exact hab (by injection h with h _; exact h.symm)

private lemma validTXU_nodup : validTXU.Nodup := by
  unfold validTXU
  refine List.nodup_flatMap.mpr ⟨fun ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩⟩ _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun (u0 : ℕ) _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun (u1 : ℕ) _ => ?_, ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun (u2 : ℕ) _ => ?_, ?_⟩
        · refine nodup_filterMap_of_inj List.nodup_range fun (a b : ℕ) y ha hb => ?_
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
          have h := ha.2.trans hb.2.symm
          injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h
        · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
            simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
            rcases hya with ⟨_, _, _, rfl⟩; rcases hyb with ⟨_, _, _, h⟩
            exact hab (by injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h; injection h with h _; exact h.symm)
      · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
          simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
          rcases hya with ⟨_, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, h⟩
          exact hab (by injection h with _ h; injection h with _ h; injection h with _ h; injection h with h _; exact h.symm)
    · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
        simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
        rcases hya with ⟨_, _, _, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, _, _, h⟩
        exact hab (by injection h with _ h; injection h with _ h; injection h with h _; exact h.symm)
  · exact validTX_nodup.pairwise_of_forall_ne fun a _ b _ hab => List.disjoint_left.mpr fun y hya hyb => by
      simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hya hyb
      rcases hya with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; rcases hyb with ⟨_, _, _, _, _, _, _, _, _, h⟩
      exact hab (by injection h with h1 h2; injection h2 with h2 _; exact Prod.ext h1.symm h2.symm)

/-- Cusp order vector `v(t, x, u)` for `N = 60, w = 3`. -/
private def cuspVal (txu : TXU) : Fin 3 × Fin 4 → ℤ :=
  let ((t0, t1, t2, t3), (x0, x1, x2, x3), (u0, u1, u2, u3)) := txu
  fun ⟨i, k⟩ =>
    let tk : ℤ := match k with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3
    let xk : ℤ := match k with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
    let uk : ℤ := match k with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3
    match i with
    | 0 => 24 * uk
    | 1 => 6 + 12 * (tk - 2 * xk)
    | 2 => 24 * (xk - uk)

private lemma vec4_3 (a b c d : ℕ) : ![a, b, c, d] 3 = d := rfl

set_option maxHeartbeats 800000 in
private lemma cusp_order_decode (txu : TXU) (htxu : txu ∈ validTXU) (p : Fin 3 × Fin 4) :
    ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 p) (divisor60 q) : ℤ) * decodeTXU txu q =
      cuspVal txu p := by
  rcases txu with ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
  rw [validTXU_mem] at htxu
  rcases htxu with ⟨htx, _, _, _, _, h0p, h0m, h1p, h1m, h2p, h2m, h3p, h3m⟩
  rw [validTX_mem] at htx
  rcases htx with ⟨ht, _, _, _, _, _, _, _, _⟩
  rw [validT_mem] at ht
  rcases ht with ⟨_, ht0, ht1, ht2, ht3⟩
  dsimp [dotOdd, invOdd] at h0p h0m h1p h1m h2p h2m h3p h3m ht0 ht1 ht2 ht3
  let r := decodeTXU ((t0, t1, t2, t3), (x0, x1, x2, x3), (u0, u1, u2, u3))
  have hr00 : 48 * r (0, 0) = (15 * (3 * (x0 : ℤ) - t0) + -5 * (3 * x1 - t1) + -3 * (3 * x2 - t2) + 1 * (3 * x3 - t3) - 4) + (15 * (2 * (u0 : ℤ) - x0) + -5 * (2 * u1 - x1) + -3 * (2 * u2 - x2) + 1 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr01 : 48 * r (0, 1) = (-5 * (3 * (x0 : ℤ) - t0) + 15 * (3 * x1 - t1) + 1 * (3 * x2 - t2) + -3 * (3 * x3 - t3) - 4) + (-5 * (2 * (u0 : ℤ) - x0) + 15 * (2 * u1 - x1) + 1 * (2 * u2 - x2) + -3 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr02 : 48 * r (0, 2) = (-3 * (3 * (x0 : ℤ) - t0) + 1 * (3 * x1 - t1) + 15 * (3 * x2 - t2) + -5 * (3 * x3 - t3) - 4) + (-3 * (2 * (u0 : ℤ) - x0) + 1 * (2 * u1 - x1) + 15 * (2 * u2 - x2) + -5 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr03 : 48 * r (0, 3) = (1 * (3 * (x0 : ℤ) - t0) + -3 * (3 * x1 - t1) + -5 * (3 * x2 - t2) + 15 * (3 * x3 - t3) - 4) + (1 * (2 * (u0 : ℤ) - x0) + -3 * (2 * u1 - x1) + -5 * (2 * u2 - x2) + 15 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr20 : 48 * r (2, 0) = (15 * (3 * (x0 : ℤ) - t0) + -5 * (3 * x1 - t1) + -3 * (3 * x2 - t2) + 1 * (3 * x3 - t3) - 4) - (15 * (2 * (u0 : ℤ) - x0) + -5 * (2 * u1 - x1) + -3 * (2 * u2 - x2) + 1 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr21 : 48 * r (2, 1) = (-5 * (3 * (x0 : ℤ) - t0) + 15 * (3 * x1 - t1) + 1 * (3 * x2 - t2) + -3 * (3 * x3 - t3) - 4) - (-5 * (2 * (u0 : ℤ) - x0) + 15 * (2 * u1 - x1) + 1 * (2 * u2 - x2) + -3 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr22 : 48 * r (2, 2) = (-3 * (3 * (x0 : ℤ) - t0) + 1 * (3 * x1 - t1) + 15 * (3 * x2 - t2) + -5 * (3 * x3 - t3) - 4) - (-3 * (2 * (u0 : ℤ) - x0) + 1 * (2 * u1 - x1) + 15 * (2 * u2 - x2) + -5 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr23 : 48 * r (2, 3) = (1 * (3 * (x0 : ℤ) - t0) + -3 * (3 * x1 - t1) + -5 * (3 * x2 - t2) + 15 * (3 * x3 - t3) - 4) - (1 * (2 * (u0 : ℤ) - x0) + -3 * (2 * u1 - x1) + -5 * (2 * u2 - x2) + 15 * (2 * u3 - x3)) := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr10 : 96 * (r (0, 0) + r (1, 0) + r (2, 0)) = 15 * (t0 : ℤ) + -5 * t1 + -3 * t2 + 1 * t3 + 4 := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr11 : 96 * (r (0, 1) + r (1, 1) + r (2, 1)) = -5 * (t0 : ℤ) + 15 * t1 + 1 * t2 + -3 * t3 + 4 := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr12 : 96 * (r (0, 2) + r (1, 2) + r (2, 2)) = -3 * (t0 : ℤ) + 1 * t1 + 15 * t2 + -5 * t3 + 4 := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  have hr13 : 96 * (r (0, 3) + r (1, 3) + r (2, 3)) = 1 * (t0 : ℤ) + -3 * t1 + -5 * t2 + 15 * t3 + 4 := by dsimp [r, decodeTXU, dotOdd, invOdd]; omega
  change ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 p) (divisor60 q) : ℤ) * r q = _
  rcases p with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
      divisor60, orderEntry, cuspVal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, vec4_3] <;>
    norm_num <;>
    linarith

private lemma sum_decodeTXU (txu : TXU) (htxu : txu ∈ validTXU) :
    ∑ q : Fin 3 × Fin 4, decodeTXU txu q = 3 := by
  rcases txu with ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
  rw [validTXU_mem] at htxu
  rcases htxu with ⟨htx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [validTX_mem] at htx
  rcases htx with ⟨ht, _, _, _, _, _, _, _, _⟩
  rw [validT_mem] at ht
  rcases ht with ⟨hsum, ht0, ht1, ht2, ht3⟩
  dsimp [dotOdd, invOdd] at hsum ht0 ht1 ht2 ht3
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, decodeTXU, dotOdd, invOdd]
  omega

private lemma decodeTXU_admissible (txu : TXU) (htxu : txu ∈ validTXU) :
    admissible 60 3 divisor60 (decodeTXU txu) := by
  refine ⟨sum_decodeTXU txu htxu, ?_, ?_, ?_⟩
  · have h := cusp_order_decode txu htxu (2, 3)
    have heq : ∑ i : Fin 3 × Fin 4, (divisor60 i : ℤ) * decodeTXU txu i =
        ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 (2, 3)) (divisor60 q) : ℤ) * decodeTXU txu q := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      fin_cases i <;> fin_cases j <;> rfl
    rw [heq, h]
    rcases txu with ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
    exact ⟨(x3 : ℤ) - u3, rfl⟩
  · have h := cusp_order_decode txu htxu (0, 0)
    have heq : ∑ i : Fin 3 × Fin 4, (60 / divisor60 i : ℕ) * decodeTXU txu i =
        ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 (0, 0)) (divisor60 q) : ℤ) * decodeTXU txu q := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      fin_cases i <;> fin_cases j <;> rfl
    rw [heq, h]
    rcases txu with ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
    exact ⟨u0, rfl⟩
  · intro p
    rw [cusp_order_decode txu htxu p]
    rcases txu with ⟨⟨t0, t1, t2, t3⟩, ⟨x0, x1, x2, x3⟩, ⟨u0, u1, u2, u3⟩⟩
    rw [validTXU_mem] at htxu
    rcases htxu with ⟨htx, hu0, hu1, hu2, hu3, _⟩
    rw [validTX_mem] at htx
    rcases htx with ⟨_, hx0, hx1, hx2, hx3, _⟩
    dsimp at hu0 hu1 hu2 hu3 hx0 hx1 hx2 hx3
    rcases p with ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> dsimp only [cuspVal] <;> omega

private lemma decodeTXU_inj_on_valid :
    ∀ a ∈ validTXU, ∀ b ∈ validTXU, decodeTXU a = decodeTXU b → a = b := by
  intro a ha b hb hab
  have hv : ∀ p : Fin 3 × Fin 4, cuspVal a p = cuspVal b p := fun p => by
    rw [← cusp_order_decode a ha p, ← cusp_order_decode b hb p, hab]
  have h00 := hv (0, 0); have h01 := hv (0, 1); have h02 := hv (0, 2); have h03 := hv (0, 3)
  have h10 := hv (1, 0); have h11 := hv (1, 1); have h12 := hv (1, 2); have h13 := hv (1, 3)
  have h20 := hv (2, 0); have h21 := hv (2, 1); have h22 := hv (2, 2); have h23 := hv (2, 3)
  rcases a with ⟨⟨at0, at1, at2, at3⟩, ⟨ax0, ax1, ax2, ax3⟩, ⟨au0, au1, au2, au3⟩⟩
  rcases b with ⟨⟨bt0, bt1, bt2, bt3⟩, ⟨bx0, bx1, bx2, bx3⟩, ⟨bu0, bu1, bu2, bu3⟩⟩
  dsimp [cuspVal] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩⟩

set_option maxHeartbeats 800000 in
private lemma admissible_mem_map_decodeTXU (r : Fin 3 × Fin 4 → ℤ)
    (hr : admissible 60 3 divisor60 r) :
    r ∈ validTXU.map decodeTXU := by
  rcases hr with ⟨hw, h24i, h24z, hnn⟩
  let v : Fin 3 × Fin 4 → ℤ := fun p =>
    ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 p) (divisor60 q) : ℤ) * r q
  -- Express `v` in terms of `r`, and extract the mod-24 / mod-12 congruences
  have hsum_r : r (0,0) + r (0,1) + r (0,2) + r (0,3) + r (1,0) + r (1,1) + r (1,2) + r (1,3) +
      r (2,0) + r (2,1) + r (2,2) + r (2,3) = 3 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, add_assoc] using hw
  have hv_def : ∀ p, v p = ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 p) (divisor60 q) : ℤ) * r q :=
    fun _ => rfl
  have hnn' : ∀ i j, 0 ≤ v (i, j) := fun i j => hnn (i, j)
  -- Expand v(0,0) and v(2,3)
  have h24_00 : 24 ∣ v (0, 0) := by
    convert h24z using 1
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => by fin_cases i <;> fin_cases j <;> rfl
  have h24_23 : 24 ∣ v (2, 3) := by
    convert h24i using 1
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => by fin_cases i <;> fin_cases j <;> rfl
  -- All 12 congruence relations
  have hcong :
      24 ∣ v (0, 0) ∧ 24 ∣ v (0, 1) ∧ 24 ∣ v (0, 2) ∧ 24 ∣ v (0, 3) ∧
      24 ∣ v (2, 0) ∧ 24 ∣ v (2, 1) ∧ 24 ∣ v (2, 2) ∧ 24 ∣ v (2, 3) ∧
      v (1, 0) % 12 = 6 ∧ v (1, 1) % 12 = 6 ∧ v (1, 2) % 12 = 6 ∧ v (1, 3) % 12 = 6 := by
    rcases h24_00 with ⟨k0, hk0⟩
    rcases h24_23 with ⟨k1, hk1⟩
    simp only [v, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
      divisor60, orderEntry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_3] at hk0 hk1 ⊢
    norm_num at hk0 hk1 ⊢
    refine ⟨⟨k0, hk0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨k1, hk1⟩, ?_, ?_, ?_, ?_⟩ <;> omega
  -- Define `u0..u3, x0..x3, t0..t3` from `v`
  let u0 : ℕ := (v (0, 0) / 24).toNat
  let u1 : ℕ := (v (0, 1) / 24).toNat
  let u2 : ℕ := (v (0, 2) / 24).toNat
  let u3 : ℕ := (v (0, 3) / 24).toNat
  let w0 : ℕ := (v (2, 0) / 24).toNat
  let w1 : ℕ := (v (2, 1) / 24).toNat
  let w2 : ℕ := (v (2, 2) / 24).toNat
  let w3 : ℕ := (v (2, 3) / 24).toNat
  let m0 : ℕ := ((v (1, 0) - 6) / 12).toNat
  let m1 : ℕ := ((v (1, 1) - 6) / 12).toNat
  let m2 : ℕ := ((v (1, 2) - 6) / 12).toNat
  let m3 : ℕ := ((v (1, 3) - 6) / 12).toNat
  let x0 : ℕ := u0 + w0; let x1 : ℕ := u1 + w1; let x2 : ℕ := u2 + w2; let x3 : ℕ := u3 + w3
  let t0 : ℕ := 2 * x0 + m0; let t1 : ℕ := 2 * x1 + m1; let t2 : ℕ := 2 * x2 + m2; let t3 : ℕ := 2 * x3 + m3
  let txu : TXU := ((t0, t1, t2, t3), (x0, x1, x2, x3), (u0, u1, u2, u3))
  have hv_eq : ∀ p : Fin 3 × Fin 4, v p = cuspVal txu p := by
    intro ⟨i, k⟩
    rcases hcong with ⟨c00, c01, c02, c03, c20, c21, c22, c23, c10, c11, c12, c13⟩
    fin_cases i <;> fin_cases k
    · have h0 := hnn' 0 0; change v (0, 0) = _; dsimp only [cuspVal, txu, t0, x0, u0, w0, m0]; omega
    · have h0 := hnn' 0 1; change v (0, 1) = _; dsimp only [cuspVal, txu, t1, x1, u1, w1, m1]; omega
    · have h0 := hnn' 0 2; change v (0, 2) = _; dsimp only [cuspVal, txu, t2, x2, u2, w2, m2]; omega
    · have h0 := hnn' 0 3; change v (0, 3) = _; dsimp only [cuspVal, txu, t3, x3, u3, w3, m3]; omega
    · have h0 := hnn' 1 0; change v (1, 0) = _; dsimp only [cuspVal, txu, t0, x0, u0, w0, m0]; omega
    · have h0 := hnn' 1 1; change v (1, 1) = _; dsimp only [cuspVal, txu, t1, x1, u1, w1, m1]; omega
    · have h0 := hnn' 1 2; change v (1, 2) = _; dsimp only [cuspVal, txu, t2, x2, u2, w2, m2]; omega
    · have h0 := hnn' 1 3; change v (1, 3) = _; dsimp only [cuspVal, txu, t3, x3, u3, w3, m3]; omega
    · have h0 := hnn' 2 0; change v (2, 0) = _; dsimp only [cuspVal, txu, t0, x0, u0, w0, m0]; omega
    · have h0 := hnn' 2 1; change v (2, 1) = _; dsimp only [cuspVal, txu, t1, x1, u1, w1, m1]; omega
    · have h0 := hnn' 2 2; change v (2, 2) = _; dsimp only [cuspVal, txu, t2, x2, u2, w2, m2]; omega
    · have h0 := hnn' 2 3; change v (2, 3) = _; dsimp only [cuspVal, txu, t3, x3, u3, w3, m3]; omega
  -- Now express `r` from `v` using the explicit algebraic identities (which hold for ALL `r`!)
  have hrel :
      (t0 : ℤ) + t1 + t2 + t3 = 34 ∧
      (∀ j : Fin 4, dotOdd j t0 t1 t2 t3 + 4 = 96 * (r (0, j) + r (1, j) + r (2, j))) ∧
      (∀ j : Fin 4, dotOdd j (3 * (x0 : ℤ) - t0) (3 * (x1 : ℤ) - t1) (3 * (x2 : ℤ) - t2) (3 * (x3 : ℤ) - t3) - 4 =
        24 * (r (0, j) + r (2, j))) ∧
      (∀ j : Fin 4, dotOdd j (2 * (u0 : ℤ) - x0) (2 * (u1 : ℤ) - x1) (2 * (u2 : ℤ) - x2) (2 * (u3 : ℤ) - x3) =
        24 * (r (0, j) - r (2, j))) := by
    have hv_exp : ∀ a b,
        ∑ q : Fin 3 × Fin 4, (orderEntry 60 (divisor60 (a, b)) (divisor60 q) : ℤ) * r q =
          cuspVal txu (a, b) := fun a b => hv_eq (a, b)
    have h00 := hv_exp 0 0; have h01 := hv_exp 0 1; have h02 := hv_exp 0 2; have h03 := hv_exp 0 3
    have h10 := hv_exp 1 0; have h11 := hv_exp 1 1; have h12 := hv_exp 1 2; have h13 := hv_exp 1 3
    have h20 := hv_exp 2 0; have h21 := hv_exp 2 1; have h22 := hv_exp 2 2; have h23 := hv_exp 2 3
    simp only [cuspVal, txu, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
      divisor60, orderEntry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vec4_3] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23
    norm_num at h00; norm_num at h01; norm_num at h02; norm_num at h03
    norm_num at h10; norm_num at h11; norm_num at h12; norm_num at h13
    norm_num at h20; norm_num at h21; norm_num at h22; norm_num at h23
    refine ⟨by linarith, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · match j with
      | 0 => dsimp only [dotOdd, invOdd]; linarith
      | 1 => dsimp only [dotOdd, invOdd]; linarith
      | 2 => dsimp only [dotOdd, invOdd]; linarith
      | 3 => dsimp only [dotOdd, invOdd]; linarith
    · match j with
      | 0 => dsimp only [dotOdd, invOdd]; linarith
      | 1 => dsimp only [dotOdd, invOdd]; linarith
      | 2 => dsimp only [dotOdd, invOdd]; linarith
      | 3 => dsimp only [dotOdd, invOdd]; linarith
    · match j with
      | 0 => dsimp only [dotOdd, invOdd]; linarith
      | 1 => dsimp only [dotOdd, invOdd]; linarith
      | 2 => dsimp only [dotOdd, invOdd]; linarith
      | 3 => dsimp only [dotOdd, invOdd]; linarith
  rcases hrel with ⟨htsum, hst, hsp, hsm⟩
  have htxu_mem : txu ∈ validTXU := by
    have hle2 : ∀ a b : ℕ, a ≤ (2 * a + b) / 2 := fun a b => by omega
    rw [validTXU_mem, validTX_mem, validT_mem]
    dsimp [txu]
    refine ⟨⟨⟨by exact_mod_cast htsum, ?_, ?_, ?_, ?_⟩,
      hle2 x0 m0, hle2 x1 m1, hle2 x2 m2, hle2 x3 m3, ?_, ?_, ?_, ?_⟩,
      Nat.le_add_right u0 w0, Nat.le_add_right u1 w1, Nat.le_add_right u2 w2, Nat.le_add_right u3 w3,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst 0]; omega
    · rw [hst 1]; omega
    · rw [hst 2]; omega
    · rw [hst 3]; omega
    · rw [hsp 0]; omega
    · rw [hsp 1]; omega
    · rw [hsp 2]; omega
    · rw [hsp 3]; omega
    · rw [hsp 0, hsm 0]; omega
    · rw [hsp 0, hsm 0]; omega
    · rw [hsp 1, hsm 1]; omega
    · rw [hsp 1, hsm 1]; omega
    · rw [hsp 2, hsm 2]; omega
    · rw [hsp 2, hsm 2]; omega
    · rw [hsp 3, hsm 3]; omega
    · rw [hsp 3, hsm 3]; omega
  refine List.mem_map.mpr ⟨txu, htxu_mem, ?_⟩
  funext ⟨i, j⟩
  dsimp only [decodeTXU, txu]
  rw [hsp j, hsm j, hst j]
  match i with
  | 0 => dsimp only; omega
  | 1 => dsimp only; omega
  | 2 => dsimp only; omega

end OMA.P_mo_356070

theorem OMA.solution : type_of% @OMA.S_mo_356070.main := by
  refine ⟨OMA.P_mo_356070.etaEnumeration_proof, OMA.P_mo_356070.validTXU.map OMA.P_mo_356070.decodeTXU, ?_, ?_, ?_⟩
  · exact OMA.P_mo_356070.validTXU_nodup.map_on OMA.P_mo_356070.decodeTXU_inj_on_valid
  · rw [List.length_map, OMA.P_mo_356070.validTXU_length]
  · intro r
    constructor
    · rintro hr
      rcases List.mem_map.mp hr with ⟨txu, htxu, rfl⟩
      exact OMA.P_mo_356070.decodeTXU_admissible txu htxu
    · exact OMA.P_mo_356070.admissible_mem_map_decodeTXU r
