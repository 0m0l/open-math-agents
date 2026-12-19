import OMAStatements.S_mo_78210

open OMA.S_mo_78210 IsLocalRing

namespace OMA.P_mo_78210

variable {R : Type} [CommRing R] [IsLocalRing R]

lemma one_add_unit {x : R} (hx : x ∈ maximalIdeal R) : IsUnit (1 + x) := by
  have h : -x ∈ nonunits R := (mem_maximalIdeal _).mp ((maximalIdeal R).neg_mem hx)
  simpa using isUnit_one_sub_self_of_mem_nonunits (-x) h

lemma power_mem {x : R} {k l : ℕ} (h : x ∈ maximalIdeal R ^ k) (hl : l ≤ k) :
    x ∈ maximalIdeal R ^ l := Ideal.pow_le_pow_right hl h

lemma sqmem {x : R} {k l : ℕ} (h : x ∈ maximalIdeal R ^ k) (hl : l ≤ k+k) :
    x ^ 2 ∈ maximalIdeal R ^ l := by
  apply power_mem _ hl
  rw [pow_add, pow_two]
  exact Ideal.mul_mem_mul h h

lemma congr_char (χ : Rˣ →* ℂˣ) (n : ℕ) (hn : IsCondExp χ n)
    (u v : Rˣ) (h : (u : R) - (v : R) ∈ maximalIdeal R ^ n) :
    χ u = χ v := by
  have hh : ((u * v⁻¹ : Rˣ) : R) - 1 ∈ maximalIdeal R ^ n := by
    change (u : R) * (↑(v⁻¹) : R) - 1 ∈ _
    have hh := (maximalIdeal R ^ n).mul_mem_right (↑(v⁻¹) : R) h
    rwa [sub_mul, Units.mul_inv] at hh
  have e := hn.1 (u*v⁻¹) hh
  rw [map_mul, map_inv] at e
  exact mul_inv_eq_one.mp e

lemma two_unit (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (h : (p : R) ∈ maximalIdeal R) : IsUnit (2 : R) := by
  by_contra hn
  have hm : (2 : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  have he : (p : R) = 2 * (k : R) + 1 := by rw [hk]; push_cast; ring
  have hx := (maximalIdeal R).sub_mem h ((maximalIdeal R).mul_mem_right (k : R) hm)
  rw [he, add_sub_cancel_left] at hx
  exact (Ideal.ne_top_iff_one _).1 (Ideal.IsMaximal.ne_top (show (maximalIdeal R).IsMaximal from inferInstance)) hx

lemma odd_case (χ : Rˣ →* ℂˣ) (n m : ℕ) (hn : IsCondExp χ n)
    (hm : IsCondExp (χ^2) m) (h2 : IsUnit (2 : R)) (hn2 : 2 ≤ n) :
    m = n := by
  have hle : m ≤ n := hm.2 (by
    intro u hu
    simp [MonoidHom.pow_apply, hn.1 u hu])
  by_contra hne
  have hmn : m ≤ n-1 := by omega
  have hlow : n ≤ n-1 := hn.2 (by
    intro u hu
    let x : R := (u : R) - 1
    let y : R := (↑(h2.unit⁻¹) : R) * x
    have hy : y ∈ maximalIdeal R ^ (n-1) := (maximalIdeal R ^ (n-1)).mul_mem_left _ hu
    have hy1 : y ∈ maximalIdeal R := by
      simpa using power_mem hy (show 1 ≤ n-1 by omega)
    let v := (one_add_unit hy1).unit
    have hv : (v : R) = 1+y := IsUnit.unit_spec _
    have he : 2*y = x := by
      dsimp [y]
      calc
        (2 : R) * ((↑(h2.unit⁻¹) : R) * x) =
            (↑h2.unit : R) * ((↑(h2.unit⁻¹) : R) * x) :=
              congrArg (fun t : R => t * ((↑(h2.unit⁻¹) : R) * x)) h2.unit_spec.symm
        _ = x := by rw [← mul_assoc, Units.mul_inv, one_mul]
    have hvtr : (χ^2) v = 1 := hm.1 v (power_mem (by simpa [hv] using hy) hmn)
    have hsq : y^2 ∈ maximalIdeal R ^ n := sqmem hy (by omega)
    have hcon : ((v^2 : Rˣ) : R) - (u : R) ∈ maximalIdeal R ^ n := by
      rw [Units.val_pow_eq_pow_val, hv]
      have hex : (1+y)^2 - (u : R) = y^2 := by
        dsimp [x] at he
        linear_combination y * 0 + he
      rw [hex]
      exact hsq
    have hχ := congr_char χ n hn (v^2) u hcon
    rw [map_pow] at hχ
    rw [MonoidHom.pow_apply] at hvtr
    exact hχ.symm.trans hvtr)
  omega

lemma padic_mem (x : ℤ_[2]) (k : ℕ) :
    x ∈ maximalIdeal ℤ_[2] ^ k ↔ (2 : ℤ_[2])^k ∣ x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  norm_num

lemma padic_mul_even (a : ℤ_[2]) : (2 : ℤ_[2]) ∣ a*(1+a) := by
  obtain ⟨r, hr, h⟩ := PadicInt.exists_mem_range a
  have hh : (2 : ℤ_[2]) ∣ a - (r : ℤ_[2]) := by
    simpa using (padic_mem _ 1).1 (by simpa using h)
  have hcases : r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl
  · exact dvd_mul_of_dvd_left (by simpa using hh) _
  · obtain ⟨b, hb⟩ := hh
    refine ⟨a * (1+b), ?_⟩
    push_cast at hb
    linear_combination a * hb

lemma padic_unit_odd (u : ℤ_[2]ˣ) : (2 : ℤ_[2]) ∣ (u : ℤ_[2])-1 := by
  obtain ⟨r, hr, h⟩ := PadicInt.exists_mem_range (u : ℤ_[2])
  have hcases : r = 0 ∨ r = 1 := by omega
  rcases hcases with rfl | rfl
  · have hnu : (u : ℤ_[2]) ∈ nonunits ℤ_[2] :=
      (mem_maximalIdeal _).1 (by simpa using h)
    exact False.elim (hnu u.isUnit)
  · simpa using (padic_mem _ 1).1 (by simpa using h)

lemma padic_square_three (u : ℤ_[2]ˣ) : ((u^2 : ℤ_[2]ˣ) : ℤ_[2])-1 ∈ maximalIdeal ℤ_[2] ^ 3 := by
  obtain ⟨a, ha⟩ := padic_unit_odd u
  obtain ⟨b, hb⟩ := padic_mul_even a
  apply (padic_mem _ _).2
  refine ⟨b, ?_⟩
  rw [Units.val_pow_eq_pow_val]
  linear_combination ((u : ℤ_[2])+1+2*a)*ha + 4*hb

lemma padic_case (χ : ℤ_[2]ˣ →* ℂˣ) (n m : ℕ) (hn : IsCondExp χ n)
    (hm : IsCondExp (χ^2) m) : (n ≤ 3 → m = 0) ∧ (4 ≤ n → m+1 = n) := by
  constructor
  · intro h
    have hh : m ≤ 0 := hm.2 (by
      intro u _
      rw [MonoidHom.pow_apply, ← map_pow]
      exact hn.1 (u^2) (power_mem (padic_square_three u) h))
    omega
  · intro h
    have hle : m ≤ n-1 := hm.2 (by
      intro u hu
      rw [MonoidHom.pow_apply, ← map_pow]
      apply hn.1
      rw [Units.val_pow_eq_pow_val]
      have hx : (u : ℤ_[2])-1 ∈ maximalIdeal ℤ_[2] ^ (n-1) := hu
      have ht : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] ^ 1 :=
        (padic_mem _ _).2 (by simp)
      have hh := Ideal.mul_mem_mul ht hx
      rw [← pow_add, show 1+(n-1) = n by omega] at hh
      have hs : ((u : ℤ_[2])-1)^2 ∈ maximalIdeal ℤ_[2] ^ n := sqmem hx (by omega)
      convert (maximalIdeal ℤ_[2] ^ n).add_mem hh hs using 1 <;> ring)
    by_contra hne
    have hmn : m ≤ n-2 := by omega
    have hl : n ≤ n-1 := hn.2 (by
      intro u hu
      obtain ⟨a, ha⟩ := (padic_mem _ _).1 hu
      let y : ℤ_[2] := 2^(n-2)*a
      have hy : y ∈ maximalIdeal ℤ_[2] ^ (n-2) := (padic_mem _ _).2 ⟨a, rfl⟩
      have hy1 : y ∈ maximalIdeal ℤ_[2] := by
        simpa using power_mem hy (show 1 ≤ n-2 by omega)
      let v := (one_add_unit hy1).unit
      have hv : (v : ℤ_[2]) = 1+y := IsUnit.unit_spec _
      have he : 2*y = (u : ℤ_[2])-1 := by
        dsimp [y]
        rw [ha, show n-1 = n-2+1 by omega, pow_succ]
        ring
      have hvtr : (χ^2) v = 1 := hm.1 v (power_mem (by simpa [hv] using hy) hmn)
      have hsq : y^2 ∈ maximalIdeal ℤ_[2] ^ n := sqmem hy (by omega)
      have hcon : ((v^2 : ℤ_[2]ˣ) : ℤ_[2]) - (u : ℤ_[2]) ∈ maximalIdeal ℤ_[2] ^ n := by
        rw [Units.val_pow_eq_pow_val, hv]
        convert hsq using 1
        linear_combination he
      have hc := congr_char χ n hn (v^2) u hcon
      rw [map_pow] at hc
      rw [MonoidHom.pow_apply] at hvtr
      exact hc.symm.trans hvtr)
    omega

end OMA.P_mo_78210

open OMA.P_mo_78210

theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  constructor
  · intro R _ _ _ χ n m hn hm
    refine ⟨hm.2 ?_, ?_⟩
    · intro u hu
      simp [MonoidHom.pow_apply, hn.1 u hu]
    · intro p hp h2 h hn2
      exact odd_case χ n m hn hm (two_unit p hp h2 h) hn2
  · exact padic_case
