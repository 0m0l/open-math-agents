import OMAStatements.S_mo_164460
import Mathlib

open OMA.S_mo_164460
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_164460.main := by
  classical
  intro n br _ _ A hA D hD
  let e (i : Fin n) : Fin n → ℚ := Pi.single i 1
  let c (t : Fin n × Fin n × Fin n) : ℚ := br (e t.1) (e t.2.1) t.2.2
  let K : ℕ := ∏ t : Fin n × Fin n × Fin n, (c t).den
  have hK : 0 < K := Finset.prod_pos (fun t _ => (c t).den_pos)
  have clearCoeff (t : Fin n × Fin n × Fin n) :
      ∃ z : ℤ, (K : ℚ) * c t = z := by
    have hd : (c t).den ∣ K :=
      Finset.dvd_prod_of_mem (fun s => (c s).den) (Finset.mem_univ t)
    obtain ⟨r, hr⟩ := hd
    have hden : ((c t).den : ℚ) ≠ 0 := by exact_mod_cast (c t).den_ne_zero
    refine ⟨(r : ℤ) * (c t).num, ?_⟩
    push_cast [hr]
    calc
      ((c t).den : ℚ) * (r : ℚ) * c t =
          (r : ℚ) * (((c t).den : ℚ) * c t) := by ring
      _ = (r : ℚ) * ((c t).num : ℚ) := by
        have hnum : c t * (c t).den = (c t).num :=
          ((div_eq_iff hden).mp (Rat.num_div_den (c t))).symm
        rw [mul_comm ((c t).den : ℚ), hnum]
  have expand (x : Fin n → ℚ) : (∑ i, x i • e i) = x := by
    have single (i : Fin n) : x i • e i = Pi.single i (x i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp [e]
      · simp [e, Pi.single_eq_of_ne h]
    simp_rw [single]
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Pi.single_eq_of_ne hji.symm _
    · simp
  have bracketCoord (x y : Fin n → ℚ) (k : Fin n) :
      br x y k = ∑ i, ∑ j, x i * (y j * c (i, j, k)) := by
    calc
      br x y k = br (∑ i, x i • e i) (∑ j, y j • e j) k := by
        rw [expand, expand]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have clearBracket (x y : Fin n → ℚ)
      (hx : x ∈ scaledLattice n 1) (hy : y ∈ scaledLattice n 1) (k : Fin n) :
      ∃ z : ℤ, (K : ℚ) * br x y k = z := by
    choose a ha using hx
    choose b hb using hy
    choose z hz using fun i j : Fin n => clearCoeff (i, j, k)
    refine ⟨∑ i, ∑ j, a i * (b j * z i j), ?_⟩
    push_cast
    rw [bracketCoord, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hz i j, ha i, hb j]
    push_cast
    ring
  let M := D * K
  have hM : 0 < M := Nat.mul_pos hD hK
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have scale (m : ℕ) (v : Fin n → ℚ) :
      v ∈ scaledLattice n m ↔ ∃ x ∈ scaledLattice n 1, v = (m : ℚ) • x := by
    constructor
    · intro hv
      choose z hz using hv
      exact ⟨fun i => (z i : ℚ), fun i => ⟨z i, by simp⟩, funext hz⟩
    · rintro ⟨x, hx, rfl⟩ i
      obtain ⟨z, hz⟩ := hx i
      exact ⟨z, by simpa using congrArg ((m : ℚ) * ·) hz⟩
  have closed (u v : Fin n → ℚ) (hu : u ∈ scaledLattice n M)
      (hv : v ∈ scaledLattice n M) (p : ℤ) (q : ℕ) (hq : q ∣ D) :
      ((p : ℚ) / (q : ℚ)) • br u v ∈ scaledLattice n M := by
    obtain ⟨x, hx, rfl⟩ := (scale M u).mp hu
    obtain ⟨y, hy, rfl⟩ := (scale M v).mp hv
    obtain ⟨r, hr⟩ := hq
    have hqQ : (q : ℚ) ≠ 0 := by
      have hqn : q ≠ 0 := by
        intro he
        simp [he] at hr
        omega
      exact_mod_cast hqn
    intro k
    obtain ⟨z, hz⟩ := clearBracket x y hx hy k
    refine ⟨p * (r : ℤ) * z, ?_⟩
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_natCast]
    rw [← hz]
    have hMQ' : (M : ℚ) = (q : ℚ) * (r : ℚ) * (K : ℚ) := by
      simp [M, hr, Nat.cast_mul]
    rw [hMQ']
    field_simp
  refine ⟨M, hM, ?_, ?_, ?_, ?_, ?_, fun u hu v hv => closed u v hu hv⟩
  · exact fun i => ⟨0, by simp⟩
  · intro u hu v hv i
    obtain ⟨a, ha⟩ := hu i
    obtain ⟨b, hb⟩ := hv i
    exact ⟨a + b, by simp only [Pi.add_apply, ha, hb, Int.cast_add, mul_add]⟩
  · intro u hu i
    obtain ⟨a, ha⟩ := hu i
    exact ⟨-a, by simp only [Pi.neg_apply, ha, Int.cast_neg, mul_neg]⟩
  · intro u hu v hv
    simpa using closed u v hu hv 1 1 (one_dvd D)
  · intro v
    let x := (M : ℚ)⁻¹ • v
    have hv : v = (M : ℚ) • x := by simp [x, smul_smul, hMQ]
    have scaled (w : Fin n → ℚ) :
        (M : ℚ) • w ∈ scaledLattice n M ↔ w ∈ scaledLattice n 1 := by
      constructor
      · intro hw i
        obtain ⟨z, hz⟩ := hw i
        exact ⟨z, by simpa using mul_left_cancel₀ hMQ hz⟩
      · intro hw
        exact (scale M _).mpr ⟨w, hw, rfl⟩
    rw [hv, map_smul, scaled, scaled]
    exact hA x
