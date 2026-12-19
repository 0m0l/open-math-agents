import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H2_R1

/-!
Wolstenholme characterization for OeisA7406.conjecture.R2.H1.R1.H2.R1.H1.
-/

namespace OMA_Proof_OeisA7406_H1

open Finset BigOperators

private lemma p_sq_eq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) : ZMod (p ^ 2)) ^ 2 = 0 := by
  have h : ((p : ZMod (p ^ 2)) ^ 2) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
  rw [h, ZMod.natCast_self]

private lemma cast_dvd_p {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    ∃ k : ℕ, x = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hval : ((x.val : ℕ) : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 2)) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hx
    simpa [map_natCast] using h1
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hx' : x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
  rw [hx', hk, Nat.cast_mul]

private lemma p_mul_eq_of_cast_eq {p : ℕ} (hp : p.Prime) {x y : ZMod (p ^ 2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
         ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y := by
  have hsub : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := cast_dvd_p hp hsub
  have h0 : (p : ZMod (p ^ 2)) * (x - y) = 0 := by
    rw [hk, ← mul_assoc, ← sq, p_sq_eq_zero, zero_mul]
  exact sub_eq_zero.mp (by rw [← mul_sub]; exact h0)

private lemma sq_sub_one_eq_zero_of_cast_eq_one {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 1) :
    (x - 1) ^ 2 = 0 := by
  have hsub : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, h, sub_self]
  obtain ⟨k, hk⟩ := cast_dvd_p hp hsub
  rw [hk, mul_pow, p_sq_eq_zero, zero_mul]

private lemma isUnit_of_cast_ne_zero {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hndvd : ¬ p ∣ x.val := by
    intro hd
    apply hx
    have hx' : x = (x.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
    rw [hx', map_natCast]
    exact (ZMod.natCast_eq_zero_iff x.val p).mpr hd
  have hcop : Nat.Coprime x.val (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  have hu : IsUnit (x.val : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr hcop
  rwa [ZMod.natCast_zmod_val] at hu

private lemma add_p_pow_zmod {p : ℕ} (a : ZMod (p ^ 2)) (d : ℕ) (hd : 1 ≤ d) :
    (a + (p : ZMod (p ^ 2))) ^ d =
      a ^ d + (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * a ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have ih' := ih (by omega)
      have hpsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq]; exact p_sq_eq_zero p
      have hd1 : d - 1 + 1 = d := by omega
      calc (a + (p : ZMod (p ^ 2))) ^ (d + 1)
          = (a + (p : ZMod (p ^ 2))) ^ d * (a + (p : ZMod (p ^ 2))) := pow_succ _ _
        _ = (a ^ d + (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * a ^ (d - 1)) *
              (a + (p : ZMod (p ^ 2))) := by rw [ih']
        _ = a ^ (d + 1) + ((d : ZMod (p ^ 2)) * a ^ (d - 1) * a + a ^ d) * (p : ZMod (p ^ 2)) +
              (d : ZMod (p ^ 2)) * a ^ (d - 1) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
              ring
        _ = a ^ (d + 1) + ((d : ZMod (p ^ 2)) * a ^ d + a ^ d) * (p : ZMod (p ^ 2)) := by
              rw [hpsq, mul_zero, add_zero]
              have hap : (d : ZMod (p ^ 2)) * a ^ (d - 1) * a = (d : ZMod (p ^ 2)) * a ^ d := by
                rw [mul_assoc, ← pow_succ, hd1]
              rw [hap]
        _ = a ^ (d + 1) + ((d + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * a ^ (d + 1 - 1) := by
              rw [Nat.add_sub_cancel]; push_cast; ring

private lemma coprime_den_add {N : ℕ} {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den N) (h₂ : Nat.Coprime q₂.den N) :
    Nat.Coprime (q₁ + q₂).den N :=
  (h₁.mul_left h₂).coprime_dvd_left (Rat.add_den_dvd q₁ q₂)

private lemma coprime_den_neg {N : ℕ} {q : ℚ} (h : Nat.Coprime q.den N) :
    Nat.Coprime (-q).den N := by
  simpa using h

private lemma coprime_den_mul {N : ℕ} {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den N) (h₂ : Nat.Coprime q₂.den N) :
    Nat.Coprime (q₁ * q₂).den N :=
  (h₁.mul_left h₂).coprime_dvd_left (Rat.mul_den_dvd q₁ q₂)

private lemma coprime_den_natCast {N : ℕ} (n : ℕ) : Nat.Coprime (n : ℚ).den N := by
  simp

private lemma coprime_den_div_nat {N : ℕ} {q : ℚ} {m : ℕ}
    (hq : Nat.Coprime q.den N) (hm : Nat.Coprime m N) :
    Nat.Coprime (q / (m : ℚ)).den N := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [div_eq_mul_inv]
    have hinv_dvd : ((m : ℚ)⁻¹).den ∣ m := by
      have h1 : ((m : ℚ)⁻¹).num * (m : ℤ) = (((m : ℚ)⁻¹).den : ℤ) := by
        have hq1 : (m : ℚ) * (m : ℚ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0)
        have hq2 : (m : ℚ) * (((m : ℚ)⁻¹).num : ℚ) = (((m : ℚ)⁻¹).den : ℚ) := by
          calc (m : ℚ) * (((m : ℚ)⁻¹).num : ℚ)
              = (m : ℚ) * ((m : ℚ)⁻¹ * (((m : ℚ)⁻¹).den : ℚ)) := by rw [Rat.mul_den_eq_num]
            _ = (((m : ℚ)⁻¹).den : ℚ) := by rw [← mul_assoc, hq1, one_mul]
        have hq2' : (m : ℤ) * ((m : ℚ)⁻¹).num = (((m : ℚ)⁻¹).den : ℤ) := by exact_mod_cast hq2
        linarith
      have hdvdZ : (((m : ℚ)⁻¹).den : ℤ) ∣ (m : ℤ) := by
        have hred : IsCoprime (((m : ℚ)⁻¹).num) (((m : ℚ)⁻¹).den : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr ((m : ℚ)⁻¹).reduced
        exact hred.symm.dvd_of_dvd_mul_left ⟨1, by rw [h1, mul_one]⟩
      exact Int.natCast_dvd.mp hdvdZ
    exact coprime_den_mul hq (hm.coprime_dvd_left hinv_dvd)

private lemma coprime_den_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Nat.Coprime (f i).den N) :
    Nat.Coprime (∑ i ∈ s, f i).den N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coprime_den_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def qMod (N : ℕ) (q : ℚ) : ZMod N :=
  (q.num : ZMod N) * (q.den : ZMod N)⁻¹

private lemma qMod_mul_den {N : ℕ} (q : ℚ) (h : Nat.Coprime q.den N) :
    qMod N q * (q.den : ZMod N) = (q.num : ZMod N) := by
  unfold qMod
  rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime q.den N).mpr h), mul_one]

private lemma qMod_unique {N : ℕ} (q : ℚ) (h : Nat.Coprime q.den N) (z : ZMod N)
    (hz : z * (q.den : ZMod N) = (q.num : ZMod N)) :
    qMod N q = z := by
  have hu : IsUnit (q.den : ZMod N) := (ZMod.isUnit_iff_coprime q.den N).mpr h
  exact hu.mul_right_cancel (by rw [qMod_mul_den q h, hz])

private lemma qMod_natCast (N : ℕ) (n : ℕ) : qMod N (n : ℚ) = (n : ZMod N) := by
  simp [qMod]

private lemma qMod_add {N : ℕ} {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den N) (h₂ : Nat.Coprime q₂.den N) :
    qMod N (q₁ + q₂) = qMod N q₁ + qMod N q₂ := by
  have h12 : Nat.Coprime (q₁ + q₂).den N := coprime_den_add h₁ h₂
  apply qMod_unique (q₁ + q₂) h12
  have hu1 : IsUnit (q₁.den : ZMod N) := (ZMod.isUnit_iff_coprime q₁.den N).mpr h₁
  have hu2 : IsUnit (q₂.den : ZMod N) := (ZMod.isUnit_iff_coprime q₂.den N).mpr h₂
  apply (hu1.mul hu2).mul_right_cancel
  have hrat : (q₁ + q₂).num * (q₁.den : ℤ) * (q₂.den : ℤ) =
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) := by
    have hq : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
        (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
      simp [Rat.num_div_den]
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd12 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
    field_simp at hq
    have hq' : (q₁ + q₂).num * (q₁.den : ℤ) * (q₂.den : ℤ) =
        ((q₁ + q₂).den : ℤ) * (q₁.num * (q₂.den : ℤ) + (q₁.den : ℤ) * q₂.num) := by
      exact_mod_cast hq
    linarith
  have hcast : (((q₁ + q₂).num : ZMod N) * (q₁.den : ZMod N) * (q₂.den : ZMod N)) =
      ((q₁.num : ZMod N) * (q₂.den : ZMod N) + (q₂.num : ZMod N) * (q₁.den : ZMod N)) *
        ((q₁ + q₂).den : ZMod N) := by
    have := congrArg (Int.cast (R := ZMod N)) hrat
    simpa [Int.cast_mul, Int.cast_add, Int.cast_natCast] using this
  calc (qMod N q₁ + qMod N q₂) * ((q₁ + q₂).den : ZMod N) * ((q₁.den : ZMod N) * (q₂.den : ZMod N))
      = (qMod N q₁ * (q₁.den : ZMod N) * (q₂.den : ZMod N) +
         qMod N q₂ * (q₂.den : ZMod N) * (q₁.den : ZMod N)) * ((q₁ + q₂).den : ZMod N) := by ring
    _ = ((q₁.num : ZMod N) * (q₂.den : ZMod N) + (q₂.num : ZMod N) * (q₁.den : ZMod N)) *
          ((q₁ + q₂).den : ZMod N) := by rw [qMod_mul_den q₁ h₁, qMod_mul_den q₂ h₂]
    _ = ((q₁ + q₂).num : ZMod N) * ((q₁.den : ZMod N) * (q₂.den : ZMod N)) := by
          rw [← hcast]; ring

private lemma qMod_mul {N : ℕ} {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den N) (h₂ : Nat.Coprime q₂.den N) :
    qMod N (q₁ * q₂) = qMod N q₁ * qMod N q₂ := by
  have h12 : Nat.Coprime (q₁ * q₂).den N := coprime_den_mul h₁ h₂
  apply qMod_unique (q₁ * q₂) h12
  have hu1 : IsUnit (q₁.den : ZMod N) := (ZMod.isUnit_iff_coprime q₁.den N).mpr h₁
  have hu2 : IsUnit (q₂.den : ZMod N) := (ZMod.isUnit_iff_coprime q₂.den N).mpr h₂
  apply (hu1.mul hu2).mul_right_cancel
  have hrat : (q₁ * q₂).num * (q₁.den : ℤ) * (q₂.den : ℤ) =
      q₁.num * q₂.num * ((q₁ * q₂).den : ℤ) := by
    have hq : ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) =
        ((q₁.num : ℚ) / (q₁.den : ℚ)) * ((q₂.num : ℚ) / (q₂.den : ℚ)) := by
      simp [Rat.num_div_den]
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd12 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
    field_simp at hq
    have hq' : (q₁ * q₂).num * (q₁.den : ℤ) * (q₂.den : ℤ) =
        ((q₁ * q₂).den : ℤ) * q₁.num * q₂.num := by
      exact_mod_cast hq
    linarith
  have hcast : (((q₁ * q₂).num : ZMod N) * (q₁.den : ZMod N) * (q₂.den : ZMod N)) =
      (q₁.num : ZMod N) * (q₂.num : ZMod N) * ((q₁ * q₂).den : ZMod N) := by
    have := congrArg (Int.cast (R := ZMod N)) hrat
    simpa [Int.cast_mul, Int.cast_natCast] using this
  calc qMod N q₁ * qMod N q₂ * ((q₁ * q₂).den : ZMod N) * ((q₁.den : ZMod N) * (q₂.den : ZMod N))
      = (qMod N q₁ * (q₁.den : ZMod N)) * (qMod N q₂ * (q₂.den : ZMod N)) * ((q₁ * q₂).den : ZMod N) := by ring
    _ = (q₁.num : ZMod N) * (q₂.num : ZMod N) * ((q₁ * q₂).den : ZMod N) := by
          rw [qMod_mul_den q₁ h₁, qMod_mul_den q₂ h₂]
    _ = ((q₁ * q₂).num : ZMod N) * ((q₁.den : ZMod N) * (q₂.den : ZMod N)) := by
          rw [← hcast]; ring

private lemma qMod_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Nat.Coprime (f i).den N) :
    qMod N (∑ i ∈ s, f i) = ∑ i ∈ s, qMod N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [qMod]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      qMod_add (hf a (Finset.mem_insert_self a s))
        (coprime_den_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma qMod_one_div_sq {N k : ℕ} (hk0 : k ≠ 0) (hk : Nat.Coprime k N) :
    qMod N ((1 : ℚ) / (k : ℚ) ^ 2) = ((k : ZMod N) ^ 2)⁻¹ := by
  have hk2 : Nat.Coprime (k ^ 2) N := hk.pow_left 2
  have hq : Nat.Coprime ((1 : ℚ) / (k : ℚ) ^ 2).den N := by
    have heq : (1 : ℚ) / (k : ℚ) ^ 2 = (1 : ℚ) / ((k ^ 2 : ℕ) : ℚ) := by push_cast; rfl
    rw [heq]
    exact coprime_den_div_nat (by simp) hk2
  have hmul : ((1 : ℚ) / (k : ℚ) ^ 2) * ((k ^ 2 : ℕ) : ℚ) = 1 := by
    push_cast
    have hk0' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    field_simp
  have h := congrArg (qMod N) hmul
  have h1 : qMod N (1 : ℚ) = 1 := by simpa using qMod_natCast N 1
  rw [qMod_mul hq (coprime_den_natCast _), qMod_natCast, h1] at h
  have hu : IsUnit ((k : ZMod N) ^ 2) := by
    have : ((k ^ 2 : ℕ) : ZMod N) = (k : ZMod N) ^ 2 := by push_cast; rfl
    rw [← this]
    exact (ZMod.isUnit_iff_coprime (k ^ 2) N).mpr hk2
  have h' : qMod N ((1 : ℚ) / (k : ℚ) ^ 2) * (k : ZMod N) ^ 2 = 1 := by
    simpa [Nat.cast_pow] using h
  calc qMod N ((1 : ℚ) / (k : ℚ) ^ 2)
      = qMod N ((1 : ℚ) / (k : ℚ) ^ 2) * ((k : ZMod N) ^ 2 * ((k : ZMod N) ^ 2)⁻¹) := by
          rw [ZMod.mul_inv_of_unit _ hu, mul_one]
    _ = (qMod N ((1 : ℚ) / (k : ℚ) ^ 2) * (k : ZMod N) ^ 2) * ((k : ZMod N) ^ 2)⁻¹ := by ring
    _ = ((k : ZMod N) ^ 2)⁻¹ := by rw [h', one_mul]

private lemma bernoulli_den_coprime {p : ℕ} (hp : p.Prime) :
    ∀ k < p - 1, Nat.Coprime (bernoulli k).den p := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hsum := sum_bernoulli (k + 1)
      have hne1 : k + 1 ≠ 1 := by omega
      rw [if_neg hne1, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
      have hbk : bernoulli k =
          (-(∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * bernoulli j)) / ((k + 1 : ℕ) : ℚ) := by
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        linarith
      rw [hbk]
      have hcop_num : Nat.Coprime (-(∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * bernoulli j)).den p := by
        apply coprime_den_neg
        apply coprime_den_sum
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        exact coprime_den_mul (coprime_den_natCast _) (ih j hjk (by omega))
      have hcop_k1 : Nat.Coprime (k + 1) p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      exact coprime_den_div_nat hcop_num hcop_k1

private lemma sum_pow_p_sub_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (p - 3)) =
      (p : ZMod (p ^ 2)) * qMod (p ^ 2) (bernoulli (p - 3)) := by
  have hf := sum_range_pow p (p - 3)
  have hpm2 : p - 3 + 1 = p - 2 := by omega
  have hmul : ((p - 2 : ℕ) : ℚ) * (∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 3)) =
      ∑ i ∈ Finset.range (p - 2), bernoulli i * (((p - 2).choose i : ℕ) : ℚ) * (p : ℚ) ^ (p - 2 - i) := by
    rw [hf, hpm2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hne : ((p - 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((p - 3 : ℕ) : ℚ) + 1 = ((p - 2 : ℕ) : ℚ) := by
      exact_mod_cast hpm2
    rw [hcast]
    field_simp
  have hcop_term : ∀ i ∈ Finset.range (p - 2),
      Nat.Coprime (bernoulli i * (((p - 2).choose i : ℕ) : ℚ) * (p : ℚ) ^ (p - 2 - i)).den (p ^ 2) := by
    intro i hi
    have hip : i < p - 1 := by have := Finset.mem_range.mp hi; omega
    have hb : Nat.Coprime (bernoulli i).den (p ^ 2) := (bernoulli_den_coprime hp i hip).pow_right 2
    have hp_pow : Nat.Coprime ((p : ℚ) ^ (p - 2 - i)).den (p ^ 2) := by
      have : ((p : ℚ) ^ (p - 2 - i)) = ((p ^ (p - 2 - i) : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact coprime_den_natCast _
    exact coprime_den_mul (coprime_den_mul hb (coprime_den_natCast _)) hp_pow
  have hq := congrArg (qMod (p ^ 2)) hmul
  have hlhs_nat : (∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 3)) =
      ((∑ k ∈ Finset.range p, k ^ (p - 3) : ℕ) : ℚ) := by push_cast; rfl
  rw [hlhs_nat, qMod_mul (coprime_den_natCast _) (coprime_den_natCast _),
    qMod_natCast, qMod_natCast, qMod_sum _ _ hcop_term] at hq
  have hrhs_eval : ∀ i ∈ Finset.range (p - 2),
      qMod (p ^ 2) (bernoulli i * (((p - 2).choose i : ℕ) : ℚ) * (p : ℚ) ^ (p - 2 - i)) =
      if i = p - 3 then
        qMod (p ^ 2) (bernoulli (p - 3)) * ((p - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
      else 0 := by
    intro i hi
    have hip : i < p - 1 := by have := Finset.mem_range.mp hi; omega
    have hb : Nat.Coprime (bernoulli i).den (p ^ 2) := (bernoulli_den_coprime hp i hip).pow_right 2
    have hp_pow_eq : ((p : ℚ) ^ (p - 2 - i)) = ((p ^ (p - 2 - i) : ℕ) : ℚ) := by push_cast; rfl
    rw [hp_pow_eq, qMod_mul (coprime_den_mul hb (coprime_den_natCast _)) (coprime_den_natCast _),
      qMod_mul hb (coprime_den_natCast _), qMod_natCast, qMod_natCast, Nat.cast_pow]
    by_cases heq : i = p - 3
    · subst heq
      rw [if_pos rfl]
      have h1 : p - 2 - (p - 3) = 1 := by omega
      have hch : (p - 2).choose (p - 3) = p - 2 := by
        have : p - 2 = (p - 3) + 1 := by omega
        rw [this, Nat.choose_succ_self_right]
      rw [h1, pow_one, hch]
    · rw [if_neg heq]
      have hge2 : 2 ≤ p - 2 - i := by have := Finset.mem_range.mp hi; omega
      have hzero : (p : ZMod (p ^ 2)) ^ (p - 2 - i) = 0 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge2
        rw [ht, pow_add, p_sq_eq_zero, zero_mul]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hrhs_eval] at hq
  have hmem : p - 3 ∈ Finset.range (p - 2) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' _ (p - 3), if_pos hmem] at hq
  have hsum_eq : ((∑ k ∈ Finset.range p, k ^ (p - 3) : ℕ) : ZMod (p ^ 2)) =
      ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (p - 3) := by
    push_cast
    have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [hsum_eq] at hq
  have hu : IsUnit ((p - 2 : ℕ) : ZMod (p ^ 2)) := by
    have hcop : Nat.Coprime (p - 2) (p ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
    exact (ZMod.isUnit_iff_coprime (p - 2) (p ^ 2)).mpr hcop
  apply hu.mul_left_cancel
  calc ((p - 2 : ℕ) : ZMod (p ^ 2)) * ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (p - 3)
      = qMod (p ^ 2) (bernoulli (p - 3)) * ((p - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := hq
    _ = ((p - 2 : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * qMod (p ^ 2) (bernoulli (p - 3))) := by ring

private lemma Icc_split_even_odd {p : ℕ} (hp_odd : Odd p) (f : ℕ → ZMod (p ^ 2)) :
    (∑ k ∈ Finset.Icc 1 (p - 1), f k) =
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), f (2 * k)) +
      (∑ j ∈ Finset.range ((p - 1) / 2), f (2 * j + 1)) := by
  set m := (p - 1) / 2
  have hp2m : p - 1 = 2 * m := by obtain ⟨r, rfl⟩ := hp_odd; omega
  have h1 : (∑ k ∈ Finset.Icc 1 m, f (2 * k)) =
      ∑ r ∈ (Finset.Icc 1 (p - 1)).filter Even, f r := by
    symm
    apply Finset.sum_nbij' (fun r => r / 2) (fun k => 2 * k)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨h1, h2⟩, ⟨t, ht⟩⟩ := hr
      simp only [Finset.mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨t, ht⟩ := hr.2
      omega
    · intro k _; omega
    · intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨t, ht⟩ := hr.2
      congr 1; omega
  have h2 : (∑ j ∈ Finset.range m, f (2 * j + 1)) =
      ∑ r ∈ (Finset.Icc 1 (p - 1)).filter (fun r => ¬ Even r), f r := by
    symm
    apply Finset.sum_nbij' (fun r => (r - 1) / 2) (fun j => 2 * j + 1)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      simp only [Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨t, ht⟩; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      have hodd : r % 2 = 1 := by
        by_contra h
        exact hr.2 ⟨r / 2, by omega⟩
      omega
    · intro j _; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      have hodd : r % 2 = 1 := by
        by_contra h
        exact hr.2 ⟨r / 2, by omega⟩
      congr 1; omega
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]

private lemma doubling_identity {p d : ℕ} (hp_odd : Odd p) (hd : 1 ≤ d) :
    ((2 : ZMod (p ^ 2)) ^ d - 1) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) =
      (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
        (∑ j ∈ Finset.range ((p - 1) / 2), ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (d - 1)) := by
  set m := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by obtain ⟨r, rfl⟩ := hp_odd; omega
  have hsplit_lhs : (∑ k ∈ Finset.Icc 1 (p - 1), ((2 * k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (∑ k ∈ Finset.Icc 1 m, ((2 * k : ℕ) : ZMod (p ^ 2)) ^ d) +
      (∑ j ∈ Finset.range m, ((2 * (m + 1 + j) : ℕ) : ZMod (p ^ 2)) ^ d) := by
    have hIcc : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]
    congr 1
    apply Finset.sum_nbij' (fun k => k - (m + 1)) (fun j => m + 1 + j)
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; congr 2; omega
  have h2_sum : (2 : ZMod (p ^ 2)) ^ d * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) =
      ∑ k ∈ Finset.Icc 1 (p - 1), ((2 * k : ℕ) : ZMod (p ^ 2)) ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hshift : ∀ j ∈ Finset.range m,
      ((2 * (m + 1 + j) : ℕ) : ZMod (p ^ 2)) ^ d =
      ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ d +
        (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (d - 1) := by
    intro j _
    have hnat : 2 * (m + 1 + j) = (2 * j + 1) + p := by omega
    rw [hnat, Nat.cast_add]
    exact add_p_pow_zmod ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) d hd
  rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, ← Finset.mul_sum] at hsplit_lhs
  have hS := Icc_split_even_odd hp_odd (fun k => (k : ZMod (p ^ 2)) ^ d)
  have hmain : (2 : ZMod (p ^ 2)) ^ d * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) =
      (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) +
      (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
        (∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (d - 1)) := by
    rw [h2_sum, hsplit_lhs, hS]
    ring
  calc ((2 : ZMod (p ^ 2)) ^ d - 1) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d)
      = (2 : ZMod (p ^ 2)) ^ d * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) -
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ d) := by ring
    _ = (d : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          (∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (d - 1)) := by
        rw [hmain]; ring

private lemma inv_sub_p_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2)⁻¹ =
      ((k : ZMod (p ^ 2)) ^ 2)⁻¹ + 2 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) ^ 3)⁻¹ := by
  have hk_cop : Nat.Coprime k (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp)).symm).pow_right 2
  have hpk_cop : Nat.Coprime (p - k) (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
  have huk : IsUnit (k : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hk_cop
  have hupk : IsUnit ((p - k : ℕ) : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime (p - k) (p ^ 2)).mpr hpk_cop
  have huk2 : IsUnit ((k : ZMod (p ^ 2)) ^ 2) := huk.pow 2
  have huk3 : IsUnit ((k : ZMod (p ^ 2)) ^ 3) := huk.pow 3
  have hupk2 : IsUnit (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2) := hupk.pow 2
  have hsub : ((p - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2)) := by
    rw [Nat.cast_sub (by omega)]
  have hprod : (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2) *
      (((k : ZMod (p ^ 2)) ^ 2)⁻¹ + 2 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) ^ 3)⁻¹) = 1 := by
    apply huk3.mul_right_cancel
    have hinv2 : ((k : ZMod (p ^ 2)) ^ 2)⁻¹ * (k : ZMod (p ^ 2)) ^ 3 = (k : ZMod (p ^ 2)) := by
      calc ((k : ZMod (p ^ 2)) ^ 2)⁻¹ * (k : ZMod (p ^ 2)) ^ 3
          = (((k : ZMod (p ^ 2)) ^ 2)⁻¹ * (k : ZMod (p ^ 2)) ^ 2) * (k : ZMod (p ^ 2)) := by ring
        _ = (k : ZMod (p ^ 2)) := by rw [ZMod.inv_mul_of_unit _ huk2, one_mul]
    have hinv3 : ((k : ZMod (p ^ 2)) ^ 3)⁻¹ * (k : ZMod (p ^ 2)) ^ 3 = 1 :=
      ZMod.inv_mul_of_unit _ huk3
    have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := p_sq_eq_zero p
    calc (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2) *
          (((k : ZMod (p ^ 2)) ^ 2)⁻¹ + 2 * (p : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) ^ 3)⁻¹) *
            (k : ZMod (p ^ 2)) ^ 3
        = (((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ 2) *
          (((k : ZMod (p ^ 2)) ^ 2)⁻¹ * (k : ZMod (p ^ 2)) ^ 3 +
            2 * (p : ZMod (p ^ 2)) * (((k : ZMod (p ^ 2)) ^ 3)⁻¹ * (k : ZMod (p ^ 2)) ^ 3)) := by
              rw [hsub]; ring
      _ = (((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ 2) * ((k : ZMod (p ^ 2)) + 2 * (p : ZMod (p ^ 2))) := by
              rw [hinv2, hinv3, mul_one]
      _ = (k : ZMod (p ^ 2)) ^ 3 +
          ((p : ZMod (p ^ 2)) ^ 2) * (2 * (p : ZMod (p ^ 2)) - 3 * (k : ZMod (p ^ 2))) := by ring
      _ = 1 * (k : ZMod (p ^ 2)) ^ 3 := by rw [hpsq, zero_mul, add_zero, one_mul]
  apply hupk2.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hupk2, hprod]

private lemma main_H1 : OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro p hp hp2047 hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by omega
  set m := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by obtain ⟨r, rfl⟩ := hp_odd; omega
  set f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  set B := qMod (p ^ 2) (bernoulli (p - 3))
  set S_pm3 := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (p - 3)
  set S_2pm4 := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (2 * p - 4)
  set S_pm4 := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 2)) ^ (p - 4)
  set O_pm4 := ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (p - 4)
  set O_2pm5 := ∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (p ^ 2)) ^ (2 * p - 5)
  set H2_full := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹
  set H2_half := ∑ k ∈ Finset.Icc 1 m, ((k : ZMod (p ^ 2)) ^ 2)⁻¹
  set H3_half := ∑ k ∈ Finset.Icc 1 m, ((k : ZMod (p ^ 2)) ^ 3)⁻¹

  have hSpm3 : S_pm3 = (p : ZMod (p ^ 2)) * B := sum_pow_p_sub_three hp hp5

  have hfermat : ∀ k : ℕ, 1 ≤ k → k < p → f ((k : ZMod (p ^ 2)) ^ (p - 1)) = 1 := by
    intro k hk1 hkp
    rw [map_pow, map_natCast]
    have hne : (k : ZMod p) ≠ 0 := by
      intro hz
      exact Nat.not_dvd_of_pos_of_lt (by omega) hkp ((ZMod.natCast_eq_zero_iff k p).mp hz)
    exact ZMod.pow_card_sub_one_eq_one hne

  have hO_eq : (p : ZMod (p ^ 2)) * O_2pm5 = (p : ZMod (p ^ 2)) * O_pm4 := by
    apply p_mul_eq_of_cast_eq hp
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < m := Finset.mem_range.mp hj
    have h2j : 2 * j + 1 < p := by omega
    have hexp : 2 * p - 5 = (p - 1) + (p - 4) := by omega
    rw [hexp, pow_add, map_mul, hfermat (2 * j + 1) (by omega) h2j, one_mul]

  have hD1 := doubling_identity hp_odd (show 1 ≤ p - 3 by omega)
  have hD2 := doubling_identity hp_odd (show 1 ≤ 2 * p - 4 by omega)
  have hpm3_sub : p - 3 - 1 = p - 4 := by omega
  have h2pm4_sub : 2 * p - 4 - 1 = 2 * p - 5 := by omega
  rw [hpm3_sub] at hD1
  rw [h2pm4_sub] at hD2

  have hcast_pm3 : (p - 3 : ℕ) * (p : ZMod (p ^ 2)) = (-3 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    have h : ((p - 3 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 3 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h]
    have hpsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by rw [← sq]; exact p_sq_eq_zero p
    linear_combination hpsq
  have hcast_2pm4 : (2 * p - 4 : ℕ) * (p : ZMod (p ^ 2)) = (-4 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    have h : ((2 * p - 4 : ℕ) : ZMod (p ^ 2)) = 2 * (p : ZMod (p ^ 2)) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [h]
    have hpsq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by rw [← sq]; exact p_sq_eq_zero p
    linear_combination 2 * hpsq

  have hf2_1 : f ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) = f ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) := by
    have hexp : 2 * p - 4 = (p - 1) + (p - 3) := by omega
    have h2f : f ((2 : ZMod (p ^ 2)) ^ (p - 1)) = 1 := by simpa using hfermat 2 (by omega) (by omega)
    rw [hexp, pow_add, map_sub, map_sub, map_mul, h2f, one_mul]
  have hf4_2pm3 : f (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) = (-3 : ZMod p) := by
    have h4 : (4 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (p - 3) = (2 : ZMod (p ^ 2)) ^ (p - 1) := by
      have hexp : p - 1 = 2 + (p - 3) := by omega
      rw [hexp, pow_add]; norm_num
    have h2f : f ((2 : ZMod (p ^ 2)) ^ (p - 1)) = 1 := by simpa using hfermat 2 (by omega) (by omega)
    rw [mul_sub, h4, mul_one, map_sub, h2f, map_ofNat]
    norm_num
  have hu_2pm3 : IsUnit ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) := by
    apply isUnit_of_cast_ne_zero hp
    intro h0
    have h40 : f (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) = 0 := by rw [map_mul, h0, mul_zero]
    rw [hf4_2pm3] at h40
    have h30 : (3 : ZMod p) = 0 := by linear_combination -h40
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp h30)
  have hu_2_2pm4 : IsUnit ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) := by
    apply isUnit_of_cast_ne_zero hp
    rw [← hf2_1]
    intro h0
    have h40 : f (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) = 0 := by rw [map_mul, h0, mul_zero]
    rw [hf4_2pm3] at h40
    have h30 : (3 : ZMod p) = 0 := by linear_combination -h40
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp h30)

  have hS2pm4_mul_p : ∃ y : ZMod (p ^ 2), S_2pm4 = (p : ZMod (p ^ 2)) * y := by
    obtain ⟨u, hu⟩ := hu_2_2pm4
    refine ⟨(u⁻¹ : (ZMod (p ^ 2))ˣ) * ((2 * p - 4 : ℕ) : ZMod (p ^ 2)) * O_2pm5, ?_⟩
    have h : (u : ZMod (p ^ 2)) * S_2pm4 = ((2 * p - 4 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_2pm5 := by
      rw [hu]; exact hD2
    have h' := congrArg (fun x : ZMod (p ^ 2) => ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * x) h
    rw [← mul_assoc, Units.inv_mul, one_mul] at h'
    rw [h']
    ring

  have hS2pm4_rel : 3 * S_2pm4 = 4 * S_pm3 := by
    have hleft : ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (3 * S_2pm4) = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by
      obtain ⟨y, hy⟩ := hS2pm4_mul_p
      have hswap : ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * S_2pm4 =
          ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) * S_2pm4 := by
        rw [hy]
        have heq := p_mul_eq_of_cast_eq hp hf2_1
        calc ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * ((p : ZMod (p ^ 2)) * y)
            = ((p : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * y := by ring
          _ = ((p : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1)) * y := by rw [heq]
          _ = ((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) * ((p : ZMod (p ^ 2)) * y) := by ring
      calc ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (3 * S_2pm4)
          = 3 * (((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * S_2pm4) := by ring
        _ = 3 * (((2 : ZMod (p ^ 2)) ^ (2 * p - 4) - 1) * S_2pm4) := by rw [hswap]
        _ = 3 * (((2 * p - 4 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_2pm5) := by rw [hD2]
        _ = 3 * ((-4 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * O_2pm5)) := by
              rw [hcast_2pm4]; ring
        _ = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by rw [hO_eq]; ring
    have hright : ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (4 * S_pm3) = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by
      calc ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * (4 * S_pm3)
          = 4 * (((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * S_pm3) := by ring
        _ = 4 * (((p - 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4) := by rw [hD1]
        _ = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by rw [hcast_pm3]; ring
    exact hu_2pm3.mul_left_cancel (hleft.trans hright.symm)

  have hOpm4 : 4 * (p : ZMod (p ^ 2)) * O_pm4 = (p : ZMod (p ^ 2)) * B := by
    have h1 : (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * S_pm3 = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by
      calc (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * S_pm3
          = 4 * (((2 : ZMod (p ^ 2)) ^ (p - 3) - 1) * S_pm3) := by ring
        _ = 4 * (((p - 3 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4) := by rw [hD1]
        _ = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by rw [hcast_pm3]; ring
    have h2 : (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * S_pm3 = (-3 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * B) := by
      rw [hSpm3]
      have hcast_eq : f (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) = f (-3 : ZMod (p ^ 2)) := by
        rw [hf4_2pm3, map_neg, map_ofNat]
      have heq := p_mul_eq_of_cast_eq hp hcast_eq
      calc (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * ((p : ZMod (p ^ 2)) * B)
          = ((p : ZMod (p ^ 2)) * (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1))) * B := by ring
        _ = ((p : ZMod (p ^ 2)) * (-3 : ZMod (p ^ 2))) * B := by rw [heq]
        _ = (-3 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * B) := by ring
    have hu3 : IsUnit (-3 : ZMod (p ^ 2)) := by
      apply isUnit_of_cast_ne_zero hp
      intro h0
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by
        rw [map_neg, map_ofNat] at h0
        have : ((3 : ℕ) : ZMod p) = 0 := by
          have h3' : (3 : ZMod p) = 0 := by linear_combination -h0
          simpa using h3'
        exact this
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp h30)
    apply hu3.mul_left_cancel
    calc (-3 : ZMod (p ^ 2)) * (4 * (p : ZMod (p ^ 2)) * O_pm4)
        = (-12 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * O_pm4 := by ring
      _ = (4 * ((2 : ZMod (p ^ 2)) ^ (p - 3) - 1)) * S_pm3 := h1.symm
      _ = (-3 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * B) := h2

  have hH2_full : 3 * H2_full = 2 * (p : ZMod (p ^ 2)) * B := by
    have hinv_eq : H2_full = 2 * S_pm3 - S_2pm4 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have huk : IsUnit (k : ZMod (p ^ 2)) :=
        (ZMod.isUnit_iff_coprime k (p ^ 2)).mpr
          (((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2)
      have huk2 : IsUnit ((k : ZMod (p ^ 2)) ^ 2) := huk.pow 2
      have hsq0 : ((k : ZMod (p ^ 2)) ^ (p - 1) - 1) ^ 2 = 0 :=
        sq_sub_one_eq_zero_of_cast_eq_one hp (hfermat k (by omega) (by omega))
      apply huk2.mul_left_cancel
      rw [ZMod.mul_inv_of_unit _ huk2]
      have he1 : 2 + (p - 3) = p - 1 := by omega
      have he2 : 2 + (2 * p - 4) = 2 * (p - 1) := by omega
      calc (1 : ZMod (p ^ 2))
          = 2 * (k : ZMod (p ^ 2)) ^ (p - 1) - ((k : ZMod (p ^ 2)) ^ (p - 1)) ^ 2 := by
              linear_combination hsq0
        _ = 2 * (k : ZMod (p ^ 2)) ^ (2 + (p - 3)) - (k : ZMod (p ^ 2)) ^ (2 + (2 * p - 4)) := by
              rw [he1, ← pow_mul, mul_comm (p - 1) 2, he2]
        _ = (k : ZMod (p ^ 2)) ^ 2 * (2 * (k : ZMod (p ^ 2)) ^ (p - 3) - (k : ZMod (p ^ 2)) ^ (2 * p - 4)) := by
              rw [pow_add, pow_add]; ring
    calc 3 * H2_full
        = 6 * S_pm3 - 3 * S_2pm4 := by rw [hinv_eq]; ring
      _ = 6 * S_pm3 - 4 * S_pm3 := by rw [hS2pm4_rel]
      _ = 2 * S_pm3 := by ring
      _ = 2 * (p : ZMod (p ^ 2)) * B := by rw [hSpm3]; ring

  have hH3_half : (p : ZMod (p ^ 2)) * H3_half = -2 * (p : ZMod (p ^ 2)) * B := by
    have hSpm4_mod_p : f S_pm4 = 0 := by
      have hpair : f S_pm4 = -f S_pm4 := by
        rw [map_sum]
        have hrev : ∑ k ∈ Finset.Icc 1 (p - 1), f ((k : ZMod (p ^ 2)) ^ (p - 4)) =
            ∑ k ∈ Finset.Icc 1 (p - 1), f (((p - k : ℕ) : ZMod (p ^ 2)) ^ (p - 4)) := by
          apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; congr 3; omega
        conv_lhs => rw [hrev]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [map_pow, map_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
          Odd.neg_pow (by obtain ⟨r, hr⟩ := hp_odd; exact ⟨r - 2, by omega⟩)]
        conv_rhs => rw [map_pow, map_natCast]
      have h2 : (2 : ZMod p) * f S_pm4 = 0 := by linear_combination hpair
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      exact (mul_eq_zero.mp h2).resolve_left h2ne
    have hpSpm4 : (p : ZMod (p ^ 2)) * S_pm4 = 0 := by
      have := p_mul_eq_of_cast_eq hp (hSpm4_mod_p.trans (map_zero f).symm)
      simpa using this
    have hsplit4 := Icc_split_even_odd hp_odd (fun k => (k : ZMod (p ^ 2)) ^ (p - 4))
    have heven4 : (∑ k ∈ Finset.Icc 1 m, ((2 * k : ℕ) : ZMod (p ^ 2)) ^ (p - 4)) =
        (2 : ZMod (p ^ 2)) ^ (p - 4) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    have h8_even : 8 * (p : ZMod (p ^ 2)) *
        ((2 : ZMod (p ^ 2)) ^ (p - 4) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4))) =
        (p : ZMod (p ^ 2)) * H3_half := by
      have h8_pow : f (8 * (2 : ZMod (p ^ 2)) ^ (p - 4)) = f (1 : ZMod (p ^ 2)) := by
        have h : (8 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (p - 4) = (2 : ZMod (p ^ 2)) ^ (p - 1) := by
          have hexp : p - 1 = 3 + (p - 4) := by omega
          rw [hexp, pow_add]; norm_num
        rw [h, map_one]
        exact hfermat 2 (by omega) (by omega)
      have h1 : (p : ZMod (p ^ 2)) * (8 * (2 : ZMod (p ^ 2)) ^ (p - 4)) = (p : ZMod (p ^ 2)) := by
        simpa using p_mul_eq_of_cast_eq hp h8_pow
      have hsum_cast : (p : ZMod (p ^ 2)) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)) =
          (p : ZMod (p ^ 2)) * H3_half := by
        apply p_mul_eq_of_cast_eq hp
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkne : (k : ZMod p) ≠ 0 := by
          intro h0
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
        have h3ne : (k : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 hkne
        have huk3 : IsUnit ((k : ZMod (p ^ 2)) ^ 3) := by
          apply isUnit_of_cast_ne_zero hp
          rwa [map_pow, map_natCast]
        have hinv : f (((k : ZMod (p ^ 2)) ^ 3)⁻¹) * (k : ZMod p) ^ 3 = 1 := by
          have := congrArg f (ZMod.inv_mul_of_unit _ huk3)
          simpa [map_mul, map_pow, map_natCast] using this
        have hpow : f ((k : ZMod (p ^ 2)) ^ (p - 4)) * (k : ZMod p) ^ 3 = 1 := by
          have hexp : (p - 4) + 3 = p - 1 := by omega
          calc f ((k : ZMod (p ^ 2)) ^ (p - 4)) * (k : ZMod p) ^ 3
              = (k : ZMod p) ^ (p - 4) * (k : ZMod p) ^ 3 := by simp [map_pow, map_natCast]
            _ = (k : ZMod p) ^ ((p - 4) + 3) := by rw [← pow_add]
            _ = (k : ZMod p) ^ (p - 1) := by rw [hexp]
            _ = 1 := ZMod.pow_card_sub_one_eq_one hkne
        exact mul_right_cancel₀ h3ne (hpow.trans hinv.symm)
      calc 8 * (p : ZMod (p ^ 2)) *
            ((2 : ZMod (p ^ 2)) ^ (p - 4) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)))
          = ((p : ZMod (p ^ 2)) * (8 * (2 : ZMod (p ^ 2)) ^ (p - 4))) *
              (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)) := by ring
        _ = (p : ZMod (p ^ 2)) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)) := by rw [h1]
        _ = (p : ZMod (p ^ 2)) * H3_half := hsum_cast
    have h0 : (p : ZMod (p ^ 2)) * H3_half + 8 * (p : ZMod (p ^ 2)) * O_pm4 = 0 := by
      calc (p : ZMod (p ^ 2)) * H3_half + 8 * (p : ZMod (p ^ 2)) * O_pm4
          = 8 * (p : ZMod (p ^ 2)) *
              ((2 : ZMod (p ^ 2)) ^ (p - 4) * (∑ k ∈ Finset.Icc 1 m, (k : ZMod (p ^ 2)) ^ (p - 4)) + O_pm4) := by
              rw [← h8_even]; ring
        _ = 8 * ((p : ZMod (p ^ 2)) * S_pm4) := by rw [← heven4, ← hsplit4]; ring
        _ = 0 := by rw [hpSpm4, mul_zero]
    linear_combination h0 - 2 * hOpm4

  have hH2_pair : H2_full = 2 * H2_half + 2 * (p : ZMod (p ^ 2)) * H3_half := by
    have hIcc : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have htop : ∑ k ∈ Finset.Icc (m + 1) (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 1 m, (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2)⁻¹ := by
      apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; congr 3; omega
    have htop_eval : ∑ k ∈ Finset.Icc 1 m, (((p - k : ℕ) : ZMod (p ^ 2)) ^ 2)⁻¹ =
        H2_half + 2 * (p : ZMod (p ^ 2)) * H3_half := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      exact inv_sub_p_sq hp hk.1 (by omega)
    calc H2_full
        = H2_half + ∑ k ∈ Finset.Icc (m + 1) (p - 1), ((k : ZMod (p ^ 2)) ^ 2)⁻¹ := by
            unfold H2_full H2_half; rw [hIcc, Finset.sum_union hdisj]
      _ = H2_half + (H2_half + 2 * (p : ZMod (p ^ 2)) * H3_half) := by rw [htop, htop_eval]
      _ = 2 * H2_half + 2 * (p : ZMod (p ^ 2)) * H3_half := by ring

  have h6H2 : 6 * H2_half = 14 * (p : ZMod (p ^ 2)) * B := by
    linear_combination 3 * hH2_pair.symm + hH2_full - 6 * hH3_half

  have hH2_zero : H2_half = 0 := by
    set Q : ℚ := ∑ k ∈ Finset.Icc 1 m, (1 : ℚ) / (k : ℚ) ^ 2
    have hcop_terms : ∀ k ∈ Finset.Icc 1 m, Nat.Coprime ((1 : ℚ) / (k : ℚ) ^ 2).den (p ^ 2) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_cop : Nat.Coprime k (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
      have heq : (1 : ℚ) / (k : ℚ) ^ 2 = (1 : ℚ) / ((k ^ 2 : ℕ) : ℚ) := by push_cast; rfl
      rw [heq]
      exact coprime_den_div_nat (by simp) (hk_cop.pow_left 2)
    have hQ_mod : qMod (p ^ 2) Q = H2_half := by
      rw [qMod_sum _ _ hcop_terms]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_cop : Nat.Coprime k (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
      exact qMod_one_div_sq (by omega) hk_cop
    have hnum_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ Q.num := by
      have hd : p ^ 2 ∣ Q.num.natAbs := hdvd
      exact Int.natCast_dvd.mpr hd
    have hnum_zero : (Q.num : ZMod (p ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd Q.num (p ^ 2)).mpr hnum_dvd
    rw [← hQ_mod, qMod, hnum_zero, zero_mul]

  have h14pB : 14 * (p : ZMod (p ^ 2)) * B = 0 := by
    rw [← h6H2, hH2_zero, mul_zero]
  have hu14 : IsUnit (14 : ZMod (p ^ 2)) := by
    have hcop14 : Nat.Coprime 14 (p ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm).pow_right 2
    exact (ZMod.isUnit_iff_coprime 14 (p ^ 2)).mpr hcop14
  have hpB : (p : ZMod (p ^ 2)) * B = 0 := by
    apply hu14.mul_left_cancel
    rw [mul_zero, ← mul_assoc]
    exact h14pB
  have hBden : Nat.Coprime (bernoulli (p - 3)).den (p ^ 2) :=
    (bernoulli_den_coprime hp (p - 3) (by omega)).pow_right 2
  have hp_num_zero : (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2)) = 0 := by
    calc (p : ZMod (p ^ 2)) * ((bernoulli (p - 3)).num : ZMod (p ^ 2))
        = (p : ZMod (p ^ 2)) * (B * ((bernoulli (p - 3)).den : ZMod (p ^ 2))) := by
            rw [qMod_mul_den (bernoulli (p - 3)) hBden]
      _ = ((p : ZMod (p ^ 2)) * B) * ((bernoulli (p - 3)).den : ZMod (p ^ 2)) := by ring
      _ = 0 := by rw [hpB, zero_mul]
  have hdvd_sq : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (bernoulli (p - 3)).num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Int.cast_mul, Int.cast_natCast] using hp_num_zero
  have hdvd_p : (p : ℤ) ∣ (bernoulli (p - 3)).num := by
    obtain ⟨c, hc⟩ := hdvd_sq
    refine ⟨c, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by positivity
    have hc' : (p : ℤ) * (bernoulli (p - 3)).num = (p : ℤ) * ((p : ℤ) * c) := by
      push_cast at hc
      linarith
    exact mul_left_cancel₀ hp0 hc'
  have hbeq : bernoulli (p - 3) = bernoulli' (p - 3) :=
    bernoulli_eq_bernoulli'_of_ne_one (by omega)
  rw [hbeq] at hdvd_p
  exact Int.natCast_dvd.mp hdvd_p

end OMA_Proof_OeisA7406_H1

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1.H1 :=
  OMA_Proof_OeisA7406_H1.main_H1
