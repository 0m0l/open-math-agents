import OMAReductions.R_oeis_a239066_R1

/-!
Degree-seven ideal multigrade exclusion.

The q55 code searches are restricted by cyclic averaging.
Large integer linear elimination is replaced by a translated
polynomial-q83 triangular certificate.

Zero inner products are eliminated before expanding finite sums.

Credit: @AlexZander-666
-/

namespace FastMultigrade239066

open scoped BigOperators
open OMA.S_oeis_a239066

private def q0 {n : ℕ} (a c : Fin n → ℤ) : ℤ :=
  (List.ofFn fun i => a i * c i).sum

private theorem q1 {n : ℕ} (a c : Fin n → ℤ) :
    q0 a c = ∑ i, a i * c i :=
  Fin.sum_ofFn _

private theorem q2 {n : ℕ}
    (a c : Fin n → ℤ)
    (h : ∀ i, c i = 0) :
    q0 a c = 0 := by
  rw [q1]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, mul_zero]

private theorem q3 {n : ℕ}
    (a c : Fin n → ℤ)
    (h : ∀ i, a i = 0) :
    q0 a c = 0 := by
  rw [q1]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, zero_mul]

private def q4 {n : ℕ} (c : Fin n → ℤ) : ℤ :=
  ∑ i, |c i|

private def q5 (j : Fin 50) : ℤ :=
  ((j.val + 1 : ℕ) : ℤ)

private def q6 (k : Fin 8) (j : Fin 50) : ℤ :=
  q5 j ^ k.val

private def q7 (p r : ℕ) (j : Fin 50) : ℤ :=
  if (j.val + 1) % p = r then 1 else 0

private def q8 (p : ℕ) (c : Fin 50 → ℤ)
    (r : Fin p) : ℤ :=
  q0 (q7 p r.val) c

private theorem q9 {n d : ℕ}
    (u : Fin d → ℤ) (R : Fin d → Fin n → ℤ)
    (c : Fin n → ℤ) :
    q0 (fun j => q0 u (fun k => R k j)) c =
      q0 u (fun k => q0 (R k) c) := by
  simp only [q1, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem q10 {n : ℕ}
    (a x y : Fin n → ℤ) :
    q0 a (fun j => x j - y j) =
      q0 a x - q0 a y := by
  simp [q1, mul_sub, Finset.sum_sub_distrib]

private theorem q11 {n : ℕ}
    (a b c : Fin n → ℤ) :
    q0 (fun j => a j - b j) c =
      q0 a c - q0 b c := by
  simp [q1, sub_mul, Finset.sum_sub_distrib]

private theorem q12 {n : ℕ}
    (a b c : Fin n → ℤ) :
    q0 (fun j => a j + b j) c =
      q0 a c + q0 b c := by
  simp [q1, add_mul, Finset.sum_add_distrib]

private theorem q13 {n : ℕ}
    (a c : Fin n → ℤ) (b : ℤ)
    (hb : ∀ j, |a j| ≤ b) :
    |q0 a c| ≤ b * q4 c := by
  rw [q1]
  calc
    |∑ j, a j * c j| ≤
        ∑ j, |a j * c j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |a j| * |c j| := by
      simp only [abs_mul]
    _ ≤ ∑ j, b * |c j| := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (hb j) (abs_nonneg _)
    _ = b * q4 c := by
      simp [q4, Finset.mul_sum]

private theorem q14 {α : Type*}
    (q : ℤ) (s : Finset α) (a b : α → ℤ)
    (h : ∀ i ∈ s, Int.ModEq q (a i) (b i)) :
    Int.ModEq q (∑ i ∈ s, a i)
      (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      apply Int.ModEq.add
      · exact h i (by simp)
      · apply ih
        intro j hj
        exact h j (by simp [hj])

private theorem q15 {n : ℕ} (q : ℤ)
    (a b x y : Fin n → ℤ)
    (ha : ∀ i, Int.ModEq q (a i) (b i))
    (hx : ∀ i, Int.ModEq q (x i) (y i)) :
    Int.ModEq q (q0 a x) (q0 b y) := by
  rw [q1, q1]
  apply q14
  intro i _
  exact (ha i).mul (hx i)

private theorem q16 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (q : ℤ) (a : Fin 50 → ℤ) (u : Fin 8 → ℤ)
    (cert : ∀ j, Int.ModEq q (a j)
      (q0 u (fun k => q6 k j))) :
    Int.ModEq q (q0 a c) 0 := by
  have h := q15 q a
    (fun j => q0 u (fun k => q6 k j))
    c c cert (fun _ => Int.ModEq.refl _)
  rw [q9] at h
  have hz : q0 u (fun k => q0 (q6 k) c) = 0 :=
    q2 u (fun k => q0 (q6 k) c) hm
  rw [hz] at h
  exact h

private def q17 (p : ℕ) (hp : 0 < p)
    (j : Fin 50) : Fin p :=
  ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩

private theorem q18 (p : ℕ) (hp : 0 < p)
    (a : Fin p → ℤ) (c : Fin 50 → ℤ) :
    q0 a (q8 p c) =
      q0 (fun j => a (q17 p hp j)) c := by
  classical
  simp only [q8, q1, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (q17 p hp j)]
  · simp [q7, q17]
  · intro r _ hne
    have hn : (j.val + 1) % p ≠ r.val := by
      intro h
      apply hne
      apply Fin.ext
      exact h.symm
    simp [q7, hn]
  · simp

private theorem q19 {n : ℕ}
    (v : Fin n → ℤ)
    (hs : ∑ j, v j = 0)
    (hl : q4 v ≤ 16) (i : Fin n) :
    |v i| ≤ 8 := by
  classical
  have h1 :
      (∑ j ∈ Finset.univ.erase i, v j) + v i =
        ∑ j, v j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have h2 :
      (∑ j ∈ Finset.univ.erase i, |v j|) + |v i| =
        q4 v :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have ha := Finset.abs_sum_le_sum_abs v (Finset.univ.erase i)
  have he : (∑ j ∈ Finset.univ.erase i, v j) = -v i := by
    omega
  rw [he, abs_neg] at ha
  omega

private theorem q20 (p : ℕ) (hp : 0 < p)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    (∑ r : Fin p, q8 p c r) = 0 ∧
    q4 (q8 p c) ≤ 16 ∧
    ∀ r : Fin p, |q8 p c r| ≤ 8 := by
  have h0 : ∑ j, c j = 0 := by
    simpa [q1, q6] using hm 0
  have hs : ∑ r : Fin p, q8 p c r = 0 := by
    have h := q18 p hp (fun _ => 1) c
    simpa [q1, h0] using h
  have ha (r : Fin p) :
      |q8 p c r| ≤ q8 p (fun j => |c j|) r := by
    simp only [q8, q1]
    calc
      |∑ j, q7 p r.val j * c j| ≤
          ∑ j, |q7 p r.val j * c j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        unfold q7
        split <;> simp
  have hb : q4 (q8 p c) ≤ q4 c := by
    calc
      q4 (q8 p c) ≤
          ∑ r : Fin p, q8 p (fun j => |c j|) r :=
        Finset.sum_le_sum (fun r _ => ha r)
      _ = q4 c := by
        simpa [q1, q4] using
          q18 p hp (fun _ => 1) (fun j => |c j|)
  have hh : q4 (q8 p c) ≤ 16 := hb.trans hl
  exact ⟨hs, hh, q19 _ hs hh⟩

private def q21 (r e : ℕ) (k : Fin 8) : ℤ :=
  (if k.val = 0 then 1 else 0) -
    (Nat.choose e k.val : ℤ) *
      (-(r : ℤ)) ^ (e - k.val)

set_option maxHeartbeats 3000000 in
private theorem q22 (r : Fin 2) :
    ∀ j : Fin 50, Int.ModEq 16
      (q7 2 r.val j)
      (q0 (q21 r.val 4) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem q23 (r : Fin 3) :
    ∀ j : Fin 50, Int.ModEq 9
      (q7 3 r.val j)
      (q0 (q21 r.val 6) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem q24 (r : Fin 5) :
    ∀ j : Fin 50, Int.ModEq 5
      (q7 5 r.val j)
      (q0 (q21 r.val 4) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem q25 (r : Fin 7) :
    ∀ j : Fin 50, Int.ModEq 7
      (q7 7 r.val j)
      (q0 (q21 r.val 6) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

private theorem q26 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) (r : Fin 2) :
    q8 2 c r = 0 := by
  have hb := abs_le.mp
    ((q20 2 (by decide) c hm hl).2.2 r)
  have hd : Int.ModEq 16 (q8 2 c r) 0 :=
    q16 c hm 16 (q7 2 r.val)
      (q21 r.val 4) (q22 r)
  have he := Int.modEq_zero_iff_dvd.mp hd
  obtain ⟨q, hq⟩ := he
  omega

private theorem q27 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) (r : Fin 3) :
    q8 3 c r = 0 := by
  have hb := abs_le.mp
    ((q20 3 (by decide) c hm hl).2.2 r)
  have hd : Int.ModEq 9 (q8 3 c r) 0 :=
    q16 c hm 9 (q7 3 r.val)
      (q21 r.val 6) (q23 r)
  have he := Int.modEq_zero_iff_dvd.mp hd
  obtain ⟨q, hq⟩ := he
  omega

private theorem q28 {n : ℕ}
    (v : Fin n → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1)
    (hs : ∑ i, v i = 0)
    (hl : q4 v ≤ 2)
    (hn : ¬ ∀ i, v i = 0) :
    ∃ a b : Fin n,
      v a = 1 ∧ v b = -1 ∧ a ≠ b ∧
      ∀ i, i ≠ a → i ≠ b → v i = 0 := by
  classical
  obtain ⟨r, hr⟩ := not_forall.mp hn
  have hpos : ∃ a, v a = 1 := by
    by_contra h
    push_neg at h
    have hle (i : Fin n) : v i ≤ 0 := by
      rcases hv i with hi | hi | hi <;>
        have hh := h i <;> omega
    have hneg : v r < 0 := by
      have hh := hle r
      omega
    have he := Finset.sum_erase_add
      Finset.univ v (Finset.mem_univ r)
    have hh :
        (∑ i ∈ Finset.univ.erase r, v i) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hle i)
    omega
  obtain ⟨a, ha⟩ := hpos
  have hneg : ∃ b, v b = -1 := by
    by_contra h
    push_neg at h
    have hge (i : Fin n) : 0 ≤ v i := by
      rcases hv i with hi | hi | hi <;>
        have hh := h i <;> omega
    have he := Finset.sum_erase_add
      Finset.univ v (Finset.mem_univ a)
    have hh :
        0 ≤ ∑ i ∈ Finset.univ.erase a, v i :=
      Finset.sum_nonneg (fun i _ => hge i)
    omega
  obtain ⟨b, hb⟩ := hneg
  have hab : a ≠ b := by
    intro he
    rw [he, hb] at ha
    omega
  refine ⟨a, b, ha, hb, hab, ?_⟩
  intro i hia hib
  let s := (Finset.univ.erase a).erase b
  have hbm : b ∈ (Finset.univ : Finset (Fin n)).erase a := by
    simp [Ne.symm hab]
  have hdecomp :
      (∑ j ∈ s, |v j|) + |v b| + |v a| = q4 v := by
    calc
      _ = (∑ j ∈ Finset.univ.erase a, |v j|) + |v a| := by
        dsimp [s]
        rw [Finset.sum_erase_add _ _ hbm]
      _ = _ :=
        Finset.sum_erase_add _ _ (Finset.mem_univ a)
  rw [ha, hb] at hdecomp
  norm_num at hdecomp
  have hle : (∑ j ∈ s, |v j|) ≤ 0 := by omega
  have him : i ∈ s := by simp [s, hia, hib]
  have hi : |v i| ≤ ∑ j ∈ s, |v j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) him
  have hz : |v i| = 0 := by
    have hh := abs_nonneg (v i)
    omega
  exact abs_eq_zero.mp hz

private theorem q29 {n : ℕ}
    (v a : Fin n → ℤ)
    (i j : Fin n)
    (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    q0 a v = a i * v i + a j * v j := by
  classical
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
    simp [Ne.symm hij]
  have hz :
      (∑ k ∈ (Finset.univ.erase i).erase j, a k * v k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [hrest k hki hkj, mul_zero]
  rw [q1]
  calc
    (∑ k : Fin n, a k * v k) =
        (∑ k ∈ Finset.univ.erase i, a k * v k) +
          a i * v i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ =
        ((∑ k ∈ (Finset.univ.erase i).erase j,
          a k * v k) + a j * v j) + a i * v i := by
      rw [Finset.sum_erase_add _ _ hj]
    _ = _ := by
      rw [hz, zero_add, add_comm]

private theorem q30 (p : ℕ)
    (hp : p = 5 ∨ p = 7)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16)
    (hd : ∀ r : Fin p, (p : ℤ) ∣ q8 p c r)
    (hw : Int.ModEq ((p : ℤ)^2)
      (q0 (fun r : Fin p => (r.val : ℤ)^p)
        (q8 p c)) 0) :
    ∀ r : Fin p, q8 p c r = 0 := by
  have hp0 : 0 < p := by omega
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  obtain ⟨hs, hh, hb⟩ := q20 p hp0 c hm hl
  let v : Fin p → ℤ :=
    fun r => q8 p c r / (p : ℤ)
  have hscale (r : Fin p) :
      q8 p c r = (p : ℤ) * v r := by
    exact
      (Int.mul_ediv_cancel_of_emod_eq_zero
        (Int.dvd_iff_emod_eq_zero.mp (hd r))).symm
  have hv (r : Fin p) :
      v r = -1 ∨ v r = 0 ∨ v r = 1 := by
    have h := abs_le.mp (hb r)
    rw [hscale r] at h
    rcases hp with rfl | rfl <;>
      norm_num at h <;> omega
  have hsv : ∑ r, v r = 0 := by
    have he :
        (∑ r : Fin p, q8 p c r) =
          (p : ℤ) * ∑ r, v r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => hscale r)
    have hz := he.symm.trans hs
    exact (mul_eq_zero.mp hz).resolve_left hpz.ne'
  have hlv : q4 v ≤ 2 := by
    have he : q4 (q8 p c) = (p : ℤ) * q4 v := by
      calc
        q4 (q8 p c) = ∑ r : Fin p, (p : ℤ) * |v r| := by
          unfold q4
          apply Finset.sum_congr rfl
          intro r _
          rw [hscale r, abs_mul, abs_of_pos hpz]
        _ = _ := by rw [q4, Finset.mul_sum]
    rw [he] at hh
    have hpar : Int.ModEq 2 (q4 v) (∑ r, v r) := by
      apply q14
      intro r _
      rcases hv r with h | h | h <;> rw [h] <;> decide
    rw [hsv] at hpar
    change q4 v % 2 = 0 at hpar
    have hthree : q4 v ≤ 3 := by
      rcases hp with rfl | rfl <;> norm_num at hh <;> omega
    omega
  have hdots :
      q0 (fun r : Fin p => (r.val : ℤ)^p)
        (q8 p c) =
      (p : ℤ) * q0 (fun r : Fin p => (r.val : ℤ)^p) v := by
    rw [q1, q1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hscale r]
    ring
  have hpow :
      Int.ModEq (p : ℤ)
        (q0 (fun r : Fin p => (r.val : ℤ)^p) v) 0 := by
    apply Int.ModEq.mul_left_cancel' hpz.ne'
    simpa only [pow_two, hdots, mul_zero] using hw
  have hfermat (r : Fin p) :
      Int.ModEq (p : ℤ) ((r.val : ℤ)^p) r.val := by
    rcases hp with rfl | rfl <;>
      fin_cases r <;> decide +kernel
  have hlin :
      Int.ModEq (p : ℤ)
        (q0 (fun r : Fin p => (r.val : ℤ)) v) 0 := by
    have he := q15 (p : ℤ)
      (fun r : Fin p => (r.val : ℤ)^p)
      (fun r : Fin p => (r.val : ℤ))
      v v hfermat (fun _ => Int.ModEq.refl _)
    exact he.symm.trans hpow
  by_cases hz : ∀ r, v r = 0
  · intro r
    rw [hscale r, hz r, mul_zero]
  · obtain ⟨a, b, ha, hbb, hab, hrest⟩ :=
      q28 v hv hsv hlv hz
    have he :
        q0 (fun r : Fin p => (r.val : ℤ)) v =
          (a.val : ℤ) - (b.val : ℤ) := by
      rw [q29 v (fun r => (r.val : ℤ))
        a b hab hrest, ha, hbb]
      ring
    rw [he] at hlin
    have hd' := Int.modEq_zero_iff_dvd.mp hlin
    obtain ⟨z, hz'⟩ := hd'
    have hne : a.val ≠ b.val :=
      fun h => hab (Fin.ext h)
    have hla := a.isLt
    have hlb := b.isLt
    exfalso
    rcases hp with rfl | rfl <;>
      norm_num at hz' <;> omega

private theorem q31 :
    ∀ j : Fin 50, Int.ModEq 25
      (((q17 5 (by decide) j).val : ℤ)^5)
      (q6 5 j) := by
  decide +kernel

private theorem q32 :
    ∀ j : Fin 50, Int.ModEq 49
      (((q17 7 (by decide) j).val : ℤ)^7)
      (q6 7 j) := by
  decide +kernel

private theorem q33 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ r : Fin 5, q8 5 c r = 0 := by
  apply q30 5 (Or.inl rfl) c hm hl
  · intro r
    exact Int.modEq_zero_iff_dvd.mp
      (q16 c hm 5 (q7 5 r.val)
        (q21 r.val 4) (q24 r))
  · rw [q18 5 (by decide)]
    have h := q15 25
      (fun j : Fin 50 =>
        ((q17 5 (by decide) j).val : ℤ)^5)
      (q6 5) c c q31
      (fun _ => Int.ModEq.refl _)
    change Int.ModEq 25 _ 0
    simpa only [hm 5] using h

private theorem q34 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ r : Fin 7, q8 7 c r = 0 := by
  apply q30 7 (Or.inr rfl) c hm hl
  · intro r
    exact Int.modEq_zero_iff_dvd.mp
      (q16 c hm 7 (q7 7 r.val)
        (q21 r.val 6) (q25 r))
  · rw [q18 7 (by decide)]
    have h := q15 49
      (fun j : Fin 50 =>
        ((q17 7 (by decide) j).val : ℤ)^7)
      (q6 7) c c q32
      (fun _ => Int.ModEq.refl _)
    change Int.ModEq 49 _ 0
    simpa only [hm 7] using h

private def q35 {n d : ℕ}
    (A : List (List ℤ))
    (i : Fin n) (j : Fin d) : ℤ :=
  (A.getD i.val []).getD j.val 0

private def q36 : Fin 11 → Fin 3 → ℤ :=
  q35 [
    [1,0,0],
    [0,1,0],
    [0,0,1],
    [1,-3,3],
    [3,-8,6],
    [6,-15,10],
    [10,-24,15],
    [15,-35,21],
    [21,-48,28],
    [28,-63,36],
    [36,-80,45]]

private def q37 : Fin 13 → Fin 5 → ℤ :=
  q35 [
    [1,0,0,0,0],
    [0,1,0,0,0],
    [0,0,1,0,0],
    [0,0,0,1,0],
    [0,0,0,0,1],
    [1,-5,10,-10,5],
    [5,-24,45,-40,15],
    [15,-70,126,-105,35],
    [35,-160,280,-224,70],
    [70,-315,540,-420,126],
    [126,-560,945,-720,210],
    [210,-924,1540,-1155,330],
    [330,-1440,2376,-1760,495]]

private def q38 : Fin 11 → Fin 8 → ℤ :=
  q35 [
    [],
    [],
    [],
    [10,0,1,9,10,4,8,5],
    [8,3,1,7,9,7,8,9],
    [5,3,0,8,4,7,4,6],
    [1,9,6,7,7,6,9,1],
    [7,6,8,7,7,0,1,10],
    [1,3,9,3,3,2,0,5],
    [5,5,9,9,10,10,2,2],
    [8,4,10,5,5,8,1,6]]

private def q39 : Fin 13 → Fin 8 → ℤ :=
  q35 [
    [],
    [],
    [],
    [],
    [],
    [12,4,7,12,9,9,7,10],
    [8,5,8,11,11,1,11,8],
    [11,7,3,9,0,4,8,2],
    [4,11,12,2,7,1,5,1],
    [8,6,10,5,9,11,7,12],
    [4,7,11,12,6,3,12,11],
    [11,12,9,5,12,11,1,5],
    [8,0,5,9,11,12,1,3]]

private def q40 {d p : ℕ}
    (hd : d ≤ p) (i : Fin d) : Fin p :=
  ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

private def q41 (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (r : Fin p) (j : Fin 50) : ℤ :=
  q7 p r.val j -
    q0 (B r) (fun t => q7 p t.val j)

set_option maxHeartbeats 4000000 in
private theorem q42 (r : Fin 11) :
    ∀ j : Fin 50,
      Int.ModEq 11 (q41 11 3 q36 r j)
        (q0 (q38 r) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem q43 (r : Fin 13) :
    ∀ j : Fin 50,
      Int.ModEq 13 (q41 13 5 q37 r j)
        (q0 (q39 r) (fun k => q6 k j)) := by
  fin_cases r <;> decide +kernel

private theorem q44
    (p d : ℕ) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (R : Fin p → Fin 8 → ℤ)
    (cert : ∀ r j,
      Int.ModEq (p : ℤ) (q41 p d B r j)
        (q0 (R r) (fun k => q6 k j)))
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (r : Fin p) :
    Int.ModEq (p : ℤ) (q8 p c r)
      (q0 (B r) (fun t => q8 p c (q40 hd t))) := by
  have h := q16 c hm (p : ℤ)
    (q41 p d B r) (R r) (cert r)
  unfold q41 at h
  rw [q11, q9] at h
  change Int.ModEq (p : ℤ)
    (q8 p c r -
      q0 (B r) (fun t => q8 p c (q40 hd t))) 0 at h
  have he := h.add
    (Int.ModEq.refl
      (q0 (B r) (fun t => q8 p c (q40 hd t))))
  simpa only [sub_add_cancel, zero_add] using he

private def q45 {p : ℕ} (hp : 0 < p)
    (s r : Fin p) : Fin p :=
  ⟨(s.val + r.val) % p, Nat.mod_lt _ hp⟩

private theorem q46 {p : ℕ} (hp : 0 < p)
    (s r : Fin p) :
    q45 hp s r = q45 hp r s := by
  apply Fin.ext
  simp [q45, Nat.add_comm]

private def q47 {p : ℕ}
    (hp : p = 11 ∨ p = 13) (s : Fin p) : Fin p ≃ Fin p where
  toFun := q45 (by omega) s
  invFun := fun r =>
    ⟨(r.val + p - s.val) % p, Nat.mod_lt _ (by omega)⟩
  left_inv := by
    intro r
    apply Fin.ext
    have hs := s.isLt
    have hr := r.isLt
    change ((s.val + r.val) % p + p - s.val) % p = r.val
    rcases hp with rfl | rfl <;> omega
  right_inv := by
    intro r
    apply Fin.ext
    have hs := s.isLt
    have hr := r.isLt
    change (s.val + (r.val + p - s.val) % p) % p = r.val
    rcases hp with rfl | rfl <;> omega

private theorem q48 {p : ℕ}
    (hp : p = 11 ∨ p = 13) (s : Fin p)
    (f : Fin p → ℤ) :
    (∑ r, f (q45 (by omega) s r)) = ∑ r, f r := by
  exact Fintype.sum_equiv (q47 hp s)
    _ _ (fun _ => rfl)

private abbrev q49 (p d : ℕ)
    (hp : 0 < p) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (s r : Fin p) (k : Fin d) : Prop :=
  Int.ModEq (p : ℤ)
    (B (q45 hp s r) k)
    (q0 (B r) (fun t =>
      B (q45 hp s (q40 hd t)) k))

set_option maxHeartbeats 4000000 in
private theorem q50 (s : Fin 11) :
    ∀ (r : Fin 11) (k : Fin 3),
      q49 11 3 (by decide) (by decide) q36 s r k := by
  fin_cases s <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem q51 (s : Fin 13) :
    ∀ (r : Fin 13) (k : Fin 5),
      q49 13 5 (by decide) (by decide) q37 s r k := by
  fin_cases s <;> decide +kernel

private theorem q52
    (p d : ℕ) (hp : 0 < p) (hd : d ≤ p)
    (B : Fin p → Fin d → ℤ)
    (h : Fin p → ℤ)
    (hr : ∀ r, Int.ModEq (p : ℤ) (h r)
      (q0 (B r) (fun t => h (q40 hd t))))
    (hc : ∀ s r k, q49 p d hp hd B s r k)
    (s r : Fin p) :
    Int.ModEq (p : ℤ) (h (q45 hp s r))
      (q0 (B r) (fun t => h (q45 hp s (q40 hd t)))) := by
  let a : Fin d → ℤ := fun t => h (q40 hd t)
  let T : Fin d → Fin d → ℤ :=
    fun t k => B (q45 hp s (q40 hd t)) k
  have h1 := hr (q45 hp s r)
  have h2 :
      Int.ModEq (p : ℤ)
        (q0 (B (q45 hp s r)) a)
        (q0 (fun k => q0 (B r) (fun t => T t k)) a) := by
    apply q15
    · intro k
      exact hc s r k
    · intro k
      exact Int.ModEq.refl _
  rw [q9] at h2
  have h3 :
      Int.ModEq (p : ℤ)
        (q0 (B r) (fun t => q0 (T t) a))
        (q0 (B r)
          (fun t => h (q45 hp s (q40 hd t)))) := by
    apply q15
    · intro t
      exact Int.ModEq.refl _
    · intro t
      exact (hr (q45 hp s (q40 hd t))).symm
  exact h1.trans (h2.trans h3)

private theorem q53
    (p d b : ℕ) (hp : p = 11 ∨ p = 13)
    (hd : d ≤ p)
    (hbig : (d : ℤ) * 16 < (p : ℤ) * ((b : ℤ) + 1))
    (u : Fin p → ℤ)
    (hu : ∑ r, u r ≤ 16) :
    ∃ s : Fin p,
      (∑ t : Fin d, u (q45 (by omega) s (q40 hd t))) ≤
        (b : ℤ) := by
  classical
  by_contra hn
  push_neg at hn
  have h1 :
      (p : ℤ) * ((b : ℤ) + 1) ≤
        ∑ s : Fin p, ∑ t : Fin d,
          u (q45 (by omega) s (q40 hd t)) := by
    calc
      _ = ∑ s : Fin p, ((b : ℤ) + 1) := by
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro s _
        have hh := hn s
        omega
  have h2 :
      (∑ s : Fin p, ∑ t : Fin d,
        u (q45 (by omega) s (q40 hd t))) =
        (d : ℤ) * ∑ r, u r := by
    rw [Finset.sum_comm]
    have hh (t : Fin d) :
        (∑ s : Fin p, u (q45 (by omega) s (q40 hd t))) =
          ∑ r, u r := by
      calc
        _ = ∑ s : Fin p,
            u (q45 (by omega) (q40 hd t) s) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [q46]
        _ = _ := q48 hp (q40 hd t) u
    simp_rw [hh]
    simp
  have h3 :
      (d : ℤ) * (∑ r, u r) ≤ (d : ℤ) * 16 :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  rw [h2] at h1
  exact (not_le_of_gt hbig) (h1.trans h3)

private def q54 (p a : ℕ) : ℕ :=
  min a (p - a)

private def q55 (p : ℕ) (z : ℤ) : ℕ :=
  (z % (p : ℤ)).toNat

private theorem q56 (p : ℕ) (hp : 0 < p)
    (z : ℤ) :
    (q55 p z : ℤ) = z % (p : ℤ) := by
  have h : (0 : ℤ) < p := by exact_mod_cast hp
  exact Int.toNat_of_nonneg
    (Int.emod_nonneg _ h.ne')

private theorem q57 (p : ℕ) (hp : 0 < p)
    (z : ℤ) :
    q55 p z < p := by
  have hz : (0 : ℤ) < p := by exact_mod_cast hp
  have hh := Int.emod_lt_of_pos z hz
  have he := q56 p hp z
  omega

private theorem q58 (p : ℕ)
    (hp : p = 11 ∨ p = 13)
    (z : ℤ) (hz : |z| ≤ 8) :
    (q54 p (q55 p z) : ℤ) ≤ |z| := by
  have hp0 : 0 < p := by omega
  have h1 := q56 p hp0 z
  have h2 := q57 p hp0 z
  have hb := abs_le.mp hz
  by_cases h : 0 ≤ z
  · have he : z % (p : ℤ) = z := by
      rcases hp with rfl | rfl <;> omega
    have hh := min_le_left (q55 p z) (p - q55 p z)
    unfold q54
    rw [abs_of_nonneg h]
    omega
  · have he : z % (p : ℤ) = z + p := by
      rcases hp with rfl | rfl <;> omega
    have hh := min_le_right (q55 p z) (p - q55 p z)
    unfold q54
    rw [abs_of_neg (by omega : z < 0)]
    omega

private def q59 (p : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, b =>
      (List.range p).flatMap fun a =>
        if q54 p a ≤ b then
          (q59 p d (b - q54 p a)).map (a :: ·)
        else []

private theorem q60 (p : ℕ)
    (l : List ℕ) (b : ℕ)
    (hr : ∀ a ∈ l, a < p)
    (hw : (l.map (q54 p)).sum ≤ b) :
    l ∈ q59 p l.length b := by
  induction l generalizing b with
  | nil => simp [q59]
  | cons a l ih =>
      have ha := hr a (by simp)
      have ht : ∀ x ∈ l, x < p :=
        fun x hx => hr x (by simp [hx])
      simp only [List.map_cons, List.sum_cons] at hw
      have h1 : q54 p a ≤ b := by omega
      have h2 : (l.map (q54 p)).sum ≤ b - q54 p a := by
        omega
      simp only [List.length_cons, q59, List.mem_flatMap]
      refine ⟨a, List.mem_range.mpr ha, ?_⟩
      rw [if_pos h1]
      exact List.mem_map.mpr
        ⟨l, ih _ ht h2, rfl⟩

private theorem q61 {α : Type*} {n : ℕ}
    (f : Fin n → α) (i : Fin n) (z : α) :
    (List.ofFn f).getD i.val z = f i := by
  have hi : i.val < (List.ofFn f).length := by
    simpa using i.isLt
  rw [← List.getElem_eq_getD z (h := hi)]
  simp

private def q62 (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (l : List ℕ) (r : Fin p) : ℤ :=
  q0 (B r) (fun t => (l.getD t.val 0 : ℤ))

private def q63 (p d : ℕ)
    (B : Fin p → Fin d → ℤ)
    (l : List ℕ) (r : Fin p) : ℕ :=
  q55 p (q62 p d B l r)

private def q64 (p d : ℕ)
    (B : Fin p → Fin d → ℤ) (l : List ℕ) : Bool :=
  decide
    (16 < (List.ofFn fun r : Fin p =>
      q54 p (q63 p d B l r)).sum ∨
      (∀ r : Fin p, q63 p d B l r = 0) ∨
      (∀ r : Fin p, q63 p d B l r = 1) ∨
      (∀ r : Fin p, q63 p d B l r = p - 1))

private theorem q65 (p d : ℕ)
    (B : Fin p → Fin d → ℤ) (l : List ℕ)
    (hc : q64 p d B l = true) :
    16 < (∑ r : Fin p, q54 p (q63 p d B l r)) ∨
      (∀ r, q63 p d B l r = 0) ∨
      (∀ r, q63 p d B l r = 1) ∨
      (∀ r, q63 p d B l r = p - 1) := by
  unfold q64 at hc
  have hh := of_decide_eq_true hc
  simpa only [Fin.sum_ofFn] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem q66 :
    (q59 11 3 4).all (q64 11 3 q36) = true := by
  decide +kernel

private def q67 (a b : Fin 13) : Bool :=
  if q54 13 a.val + q54 13 b.val ≤ 6 then
    (q59 13 3 (6 - (q54 13 a.val + q54 13 b.val))).all
      (fun l => q64 13 5 q37 (a.val :: b.val :: l))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem q68 (a b : Fin 13) :
    q67 a b = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem q69 (l : List ℕ)
    (hlen : l.length = 3)
    (hr : ∀ a ∈ l, a < 11)
    (hw : (l.map (q54 11)).sum ≤ 4) :
    q64 11 3 q36 l = true := by
  have hm := q60 11 l 4 hr hw
  rw [hlen] at hm
  exact List.all_eq_true.mp q66 l hm

private theorem q70 (l : List ℕ)
    (hlen : l.length = 5)
    (hr : ∀ a ∈ l, a < 13)
    (hw : (l.map (q54 13)).sum ≤ 6) :
    q64 13 5 q37 l = true := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b t =>
          have ha : a < 13 := hr a (by simp)
          have hb : b < 13 := hr b (by simp)
          have ht : ∀ x ∈ t, x < 13 :=
            fun x hx => hr x (by simp [hx])
          have hlen' : t.length = 3 := by
            simp only [List.length_cons] at hlen
            omega
          simp only [List.map_cons, List.sum_cons] at hw
          have hbudget : q54 13 a + q54 13 b ≤ 6 := by
            omega
          have htbudget :
              (t.map (q54 13)).sum ≤
                6 - (q54 13 a + q54 13 b) := by
            omega
          have hmem := q60 13 t
            (6 - (q54 13 a + q54 13 b)) ht htbudget
          rw [hlen'] at hmem
          have hcert := q68 ⟨a, ha⟩ ⟨b, hb⟩
          change
            (if q54 13 a + q54 13 b ≤ 6 then
              (q59 13 3
                (6 - (q54 13 a + q54 13 b))).all
                (fun l => q64 13 5 q37 (a :: b :: l))
            else true) = true at hcert
          rw [if_pos hbudget] at hcert
          exact List.all_eq_true.mp hcert t hmem

set_option maxHeartbeats 3000000 in
private theorem q71
    (p d b : ℕ) (hp : p = 11 ∨ p = 13)
    (hd : d ≤ p)
    (hbig : (d : ℤ) * 16 < (p : ℤ) * ((b : ℤ) + 1))
    (B : Fin p → Fin d → ℤ)
    (R : Fin p → Fin 8 → ℤ)
    (cert : ∀ r j,
      Int.ModEq (p : ℤ) (q41 p d B r j)
        (q0 (R r) (fun k => q6 k j)))
    (rcert : ∀ s r k,
      q49 p d (by omega) hd B s r k)
    (wcert : ∀ l : List ℕ, l.length = d →
      (∀ a ∈ l, a < p) →
      (l.map (q54 p)).sum ≤ b →
      q64 p d B l = true)
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ r, q8 p c r = 0 := by
  classical
  have hp0 : 0 < p := by omega
  obtain ⟨hs, hh, hb⟩ := q20 p hp0 c hm hl
  let h : Fin p → ℤ := q8 p c
  obtain ⟨s, hsmall⟩ :=
    q53 p d b hp hd hbig
      (fun r => |h r|) hh
  let w : Fin p → ℤ :=
    fun r => h (q45 hp0 s r)
  have hws : ∑ r, w r = 0 := by
    exact (q48 hp s h).trans hs
  have hwb (r : Fin p) : |w r| ≤ 8 :=
    hb (q45 hp0 s r)
  have hwl : (∑ r, |w r|) ≤ 16 := by
    calc
      (∑ r, |w r|) = q4 h :=
        q48 hp s (fun r => |h r|)
      _ ≤ 16 := hh
  have hrel : ∀ r, Int.ModEq (p : ℤ) (h r)
      (q0 (B r) (fun t => h (q40 hd t))) :=
    q44 p d hd B R cert c hm
  have hwrel (r : Fin p) :
      Int.ModEq (p : ℤ) (w r)
        (q0 (B r) (fun t => w (q40 hd t))) :=
    q52 p d hp0 hd B h hrel rcert s r
  let a : Fin d → ℕ :=
    fun t => q55 p (w (q40 hd t))
  let l : List ℕ := List.ofFn a
  have hlLen : l.length = d := by simp [l]
  have hlRange : ∀ x ∈ l, x < p := by
    intro x hx
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hx
    rw [← ht]
    exact q57 p hp0 _
  have hlWeight : (l.map (q54 p)).sum ≤ b := by
    have hweight :
        (∑ t : Fin d, (q54 p (a t) : ℤ)) ≤ (b : ℤ) := by
      calc
        _ ≤ ∑ t : Fin d, |w (q40 hd t)| := by
          apply Finset.sum_le_sum
          intro t _
          exact q58 p hp _ (hwb _)
        _ ≤ _ := hsmall
    have hcast :
        ((∑ t : Fin d, q54 p (a t) : ℕ) : ℤ) ≤
          (b : ℤ) := by
      rw [Nat.cast_sum]
      exact hweight
    simp only [l, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
    exact_mod_cast hcast
  have hcode (r : Fin p) :
      Int.ModEq (p : ℤ) (w r) (q62 p d B l r) := by
    apply (hwrel r).trans
    unfold q62
    apply q15
    · intro t
      exact Int.ModEq.refl _
    · intro t
      change Int.ModEq (p : ℤ)
        (w (q40 hd t)) ((List.ofFn a).getD t.val 0 : ℤ)
      rw [q61]
      change Int.ModEq (p : ℤ)
        (w (q40 hd t))
        (q55 p (w (q40 hd t)) : ℤ)
      rw [q56 p hp0]
      exact (Int.mod_modEq _ _).symm
  have hres (r : Fin p) :
      q55 p (w r) = q63 p d B l r :=
    congrArg Int.toNat (hcode r).eq
  have hcodeWeight :
      (∑ r : Fin p, q54 p (q63 p d B l r)) ≤ 16 := by
    have hweight :
        (∑ r : Fin p, (q54 p (q63 p d B l r) : ℤ)) ≤
          16 := by
      calc
        _ ≤ ∑ r : Fin p, |w r| := by
          apply Finset.sum_le_sum
          intro r _
          rw [← hres r]
          exact q58 p hp _ (hwb r)
        _ ≤ _ := hwl
    have hcast :
        ((∑ r : Fin p, q54 p (q63 p d B l r) : ℕ) : ℤ) ≤
          16 := by
      rw [Nat.cast_sum]
      exact hweight
    exact_mod_cast hcast
  have hcheck :=
    q65 p d B l (wcert l hlLen hlRange hlWeight)
  have hall : ∀ r, w r = 0 := by
    rcases hcheck with hbad | hzero | hone | hneg
    · omega
    · intro r
      have he := (hres r).trans (hzero r)
      have hc := q56 p hp0 (w r)
      rw [he] at hc
      have hb := abs_le.mp (hwb r)
      rcases hp with rfl | rfl <;>
        norm_num at hc <;> omega
    · have he (r : Fin p) : w r = 1 := by
        have hh := (hres r).trans (hone r)
        have hc := q56 p hp0 (w r)
        rw [hh] at hc
        have hb := abs_le.mp (hwb r)
        rcases hp with rfl | rfl <;>
          norm_num at hc <;> omega
      simp only [he] at hws
      rcases hp with rfl | rfl <;>
        norm_num at hws
    · have he (r : Fin p) : w r = -1 := by
        have hh := (hres r).trans (hneg r)
        have hc := q56 p hp0 (w r)
        rw [hh] at hc
        have hb := abs_le.mp (hwb r)
        rcases hp with rfl | rfl <;>
          norm_num at hc <;> omega
      simp only [he] at hws
      rcases hp with rfl | rfl <;>
        norm_num at hws
  intro r
  obtain ⟨t, ht⟩ := (q47 hp s).surjective r
  change q45 hp0 s t = r at ht
  have hz := hall t
  change q8 p c (q45 hp0 s t) = 0 at hz
  rwa [ht] at hz

private theorem q72 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ r : Fin 11, q8 11 c r = 0 :=
  q71 11 3 4 (Or.inl rfl)
    (by decide) (by norm_num)
    q36 q38 q42 q50 q69 c hm hl

private theorem q73 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ r : Fin 13, q8 13 c r = 0 :=
  q71 13 5 6 (Or.inr rfl)
    (by decide) (by norm_num)
    q37 q39 q43 q51 q70 c hm hl

private def q74 : List ℕ :=
  [2,3,5,7,11,13]

private def q75 (c : Fin 50 → ℤ) : Prop :=
  ∀ p ∈ q74, ∀ r : Fin p, q8 p c r = 0

private theorem q76 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    q75 c := by
  intro p hp
  simp [q74] at hp
  rcases hp with h | h | h | h | h | h
  · subst p
    exact q26 c hm hl
  · subst p
    exact q27 c hm hl
  · subst p
    exact q33 c hm hl
  · subst p
    exact q34 c hm hl
  · subst p
    exact q72 c hm hl
  · subst p
    exact q73 c hm hl

/-!
Exact triangular rank certificate.
The translated kernel is a sum of one polynomial of degree seven
and six q83 functions.
-/

private def q77 (a b : ℤ)
    (k l : Fin 8) : ℤ :=
  (Nat.choose k.val l.val : ℤ) *
    a^l.val * b^(k.val - l.val)

private theorem q78 (a b x : ℤ) (k : Fin 8) :
    (a*x+b)^k.val =
      q0 (q77 a b k) (fun l => x^l.val) := by
  fin_cases k <;>
    norm_num [q1, q77, Fin.sum_univ_succ,
      Nat.choose] <;> ring

private theorem q79
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (a b : ℤ) (k : Fin 8) :
    q0 (fun j => (a * q5 j + b)^k.val) c = 0 := by
  have he :
      (fun j : Fin 50 => (a * q5 j + b)^k.val) =
        fun j => q0 (q77 a b k) (fun l => q6 l j) := by
    funext j
    exact q78 a b (q5 j) k
  rw [he, q9]
  exact q2
    (q77 a b k)
    (fun l => q0 (q6 l) c)
    hm

private theorem q80
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (t : ℤ) (k : Fin 8) :
    q0 (fun j => (t - q5 j)^k.val) c = 0 := by
  have he :
      (fun j : Fin 50 => (t - q5 j)^k.val) =
        fun j => ((-1 : ℤ) * q5 j + t)^k.val := by
    funext j
    congr 1
    ring
  rw [he]
  exact q79 c hm (-1) t k

private def q81 (k : Fin 8) : ℤ :=
  ([-519186551,938019600,-313958484,42147532,
    -2802555,97944,-1722,12] : List ℤ).getD k.val 0

private def q82 (z : ℤ) : ℤ :=
  q0 q81 (fun k => z^k.val)

private def q83 (p : ℕ)
    (a : List ℤ) (z : ℤ) : ℤ :=
  a.getD ((z % (p : ℤ)).toNat) 0

private def q84 : List ℤ :=
  [14189175,0]

private def q85 : List ℤ :=
  [44844800,22422400,0]

private def q86 : List ℤ :=
  [72648576,-72648576,0,0,0]

private def q87 : List ℤ :=
  [222393600,185328000,148262400,
   111196800,74131200,37065600,0]

private def q88 : List ℤ :=
  [165110400,0,0,0,165110400,330220800,
   330220800,330220800,165110400,330220800,0]

private def q89 : List ℤ :=
  [0,-279417600,-558835200,-558835200,
   -558835200,-558835200,-279417600,-419126400,
   -139708800,-279417600,0,0,0]

private def q90 (z : ℤ) : ℤ :=
  q82 z +
    q83 2 q84 z +
    q83 3 q85 z +
    q83 5 q86 z +
    q83 7 q87 z +
    q83 11 q88 z +
    q83 13 q89 z

private theorem q91 (p : ℕ) (hp : 0 < p)
    (a : List ℤ) (c : Fin 50 → ℤ)
    (hh : ∀ r : Fin p, q8 p c r = 0)
    (t : ℤ) :
    q0 (fun j => q83 p a (t - q5 j)) c = 0 := by
  have he :
      (fun j : Fin 50 => q83 p a (t - q5 j)) =
        fun j => q83 p a
          (t - ((q17 p hp j).val : ℤ)) := by
    funext j
    have hcast :
        ((q17 p hp j).val : ℤ) =
          q5 j % (p : ℤ) := by
      simp [q17, q5, Int.natCast_emod]
    unfold q83
    rw [hcast]
    have hmod :
        (t - q5 j) % (p : ℤ) =
          (t - q5 j % (p : ℤ)) % (p : ℤ) := by
      rw [Int.sub_emod t (q5 j),
        Int.sub_emod t (q5 j % (p : ℤ)),
        Int.emod_emod]
    rw [hmod]
  rw [he, ← q18 p hp
    (fun r => q83 p a (t - (r.val : ℤ))) c]
  exact q2
    (fun r : Fin p => q83 p a (t - (r.val : ℤ)))
    (q8 p c)
    hh

private theorem q92
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (t : ℤ) :
    q0 (fun j => q82 (t - q5 j)) c = 0 := by
  unfold q82
  rw [q9]
  exact q2
    q81
    (fun k : Fin 8 =>
      q0 (fun j : Fin 50 => (t - q5 j)^k.val) c)
    (q80 c hm t)

private theorem q93
    (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hh : q75 c) (t : ℤ) :
    q0 (fun j => q90 (t - q5 j)) c = 0 := by
  have h2 := q91 2 (by decide) q84 c
    (hh 2 (by decide)) t
  have h3 := q91 3 (by decide) q85 c
    (hh 3 (by decide)) t
  have h5 := q91 5 (by decide) q86 c
    (hh 5 (by decide)) t
  have h7 := q91 7 (by decide) q87 c
    (hh 7 (by decide)) t
  have h11 := q91 11 (by decide) q88 c
    (hh 11 (by decide)) t
  have h13 := q91 13 (by decide) q89 c
    (hh 13 (by decide)) t
  simp only [q90, q12, q92 c hm t,
    h2, h3, h5, h7, h11, h13, add_zero]

set_option maxHeartbeats 3000000 in
private theorem q94 (i : Fin 43) :
    q90 (i.val : ℤ) =
      if i.val = 42 then 1816214400 else 0 := by
  fin_cases i <;> decide +kernel

private theorem q95 (z : ℤ)
    (hz : 0 ≤ z) (h42 : z < 42) :
    q90 z = 0 := by
  let i : Fin 43 := ⟨z.toNat, by omega⟩
  have hi : (i.val : ℤ) = z := by
    dsimp [i]
    omega
  have hn : i.val ≠ 42 := by
    dsimp [i]
    omega
  have h := q94 i
  rw [hi, if_neg hn] at h
  exact h

private theorem q96 :
    q90 42 = 1816214400 := by
  decide +kernel

private def q97 (i : Fin 7) : Fin 50 :=
  ⟨i.val, by have h := i.isLt; omega⟩

private theorem q98 (v : Fin 50 → ℤ)
    (hp : ∀ i : Fin 7, v (q97 i) = 0)
    (hm : ∀ k : Fin 8, q0 (q6 k) v = 0)
    (hh : q75 v) :
    ∀ j : Fin 50, v j = 0 := by
  classical
  have hprefix : ∀ n : ℕ, ∀ j : Fin 50,
      j.val < n → v j = 0 := by
    intro n
    induction n with
    | zero =>
        intro j hj
        omega
    | succ n ih =>
        intro j hj
        by_cases hlt : j.val < n
        · exact ih j hlt
        have heq : j.val = n := by omega
        by_cases hsmall : j.val < 7
        · exact hp ⟨j.val, hsmall⟩
        have hsum := q93 v hm hh ((j.val : ℤ) + 43)
        rw [q1] at hsum
        have hother (i : Fin 50)
            (hi : i ≠ j) :
            q90 ((j.val : ℤ) + 43 - q5 i) * v i = 0 := by
          by_cases hbefore : i.val < j.val
          · have hv := ih i (by omega)
            rw [hv, mul_zero]
          · have hne : i.val ≠ j.val :=
              fun h => hi (Fin.ext h)
            have hafter : j.val < i.val := by omega
            have hit := i.isLt
            have hjt := j.isLt
            have hlo : 0 ≤ (j.val : ℤ) + 43 - q5 i := by
              unfold q5
              omega
            have hhi : (j.val : ℤ) + 43 - q5 i < 42 := by
              unfold q5
              omega
            rw [q95 _ hlo hhi, zero_mul]
        have hs :
            (∑ i : Fin 50,
              q90 ((j.val : ℤ) + 43 - q5 i) * v i) =
              q90 ((j.val : ℤ) + 43 - q5 j) * v j := by
          apply Finset.sum_eq_single j
          · intro i _ hi
            exact hother i hi
          · simp
        rw [hs] at hsum
        have hd : (j.val : ℤ) + 43 - q5 j = 42 := by
          unfold q5
          omega
        rw [hd, q96] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  intro j
  exact hprefix 50 j j.isLt

/-!
Seven-dimensional q100 representation.
-/

private def q99 : List ℤ :=
  [1,-2,0,1,1,-1,0,0,1,-1,-1,0,2,-1,0,0,1,-1,-1,0,1,
   0,0,1,0,-1,-1,1,0,0,-1,2,0,-1,-1,1,0,0,-1,1,1,0,-2,1]

private def q100 (j : Fin 50) (k : Fin 7) : ℤ :=
  if k.val ≤ j.val then
    q99.getD (j.val - k.val) 0
  else 0

private def q101 (i : Fin 7) (j : Fin 50) : ℤ :=
  if j.val ≤ i.val then
    ([1,2,4,7,11,17,25] : List ℤ).getD (i.val - j.val) 0
  else 0

private def q102 (c : Fin 50 → ℤ) (i : Fin 7) : ℤ :=
  q0 (q101 i) c

private def q103 (c : Fin 50 → ℤ) (j : Fin 50) : ℤ :=
  q0 (q100 j) (q102 c)

private theorem q104 (a : Fin 50 → ℤ)
    (q : Fin 7 → ℤ) :
    q0 a (fun j => q0 (q100 j) q) =
      q0 (fun k => q0 a (fun j => q100 j k)) q := by
  simp only [q1, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem q105 (c : Fin 50 → ℤ) (i : Fin 50) :
    q0 (fun j => if j = i then 1 else 0) c = c i := by
  classical
  rw [q1]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

set_option maxHeartbeats 3000000 in
private theorem q106 (i : Fin 7) :
    ∀ j : Fin 50,
      q0 (q100 (q97 i)) (fun k => q101 k j) =
        if j = q97 i then 1 else 0 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem q107 (k : Fin 8) :
    ∀ i : Fin 7, q0 (q6 k) (fun j => q100 j i) = 0 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem q108 (p : ℕ) (hp : p ∈ q74)
    (k : Fin 7) :
    ∀ r : Fin p, q8 p (fun j => q100 j k) r = 0 := by
  simp [q74] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases k <;> decide +kernel

private theorem q109 (c : Fin 50 → ℤ)
    (i : Fin 7) :
    q103 c (q97 i) = c (q97 i) := by
  unfold q103 q102
  rw [← q9]
  simp_rw [q106]
  exact q105 c (q97 i)

private theorem q110 (c : Fin 50 → ℤ)
    (k : Fin 8) :
    q0 (q6 k) (q103 c) = 0 := by
  unfold q103
  rw [q104]
  exact q3
    (fun i : Fin 7 => q0 (q6 k) (fun j => q100 j i))
    (q102 c)
    (q107 k)

private theorem q111 (c : Fin 50 → ℤ) :
    q75 (q103 c) := by
  intro p hp r
  unfold q8 q103
  rw [q104]
  have he (k : Fin 7) :
      q0 (q7 p r.val) (fun j => q100 j k) = 0 :=
    q108 p hp k r
  exact q3
    (fun k : Fin 7 =>
      q0 (q7 p r.val) (fun j => q100 j k))
    (q102 c)
    he

private theorem q112 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hh : q75 c) :
    ∀ j, c j = q103 c j := by
  let v : Fin 50 → ℤ := fun j => c j - q103 c j
  have hp (i : Fin 7) : v (q97 i) = 0 := by
    change c (q97 i) - q103 c (q97 i) = 0
    rw [q109, sub_self]
  have hm' (k : Fin 8) : q0 (q6 k) v = 0 := by
    change q0 (q6 k) (fun j => c j - q103 c j) = 0
    rw [q10, hm k, q110, sub_zero]
  have hh' : q75 v := by
    intro p hp r
    change q0 (q7 p r.val)
      (fun j => c j - q103 c j) = 0
    rw [q10]
    exact sub_eq_zero.mpr
      ((hh p hp r).trans (q111 c p hp r).symm)
  intro j
  exact sub_eq_zero.mp (q98 v hp hm' hh' j)

/-!
Short integer q113 certificate for the q100 coordinates.
-/

private def q113 : Fin 7 → Fin 50 → ℤ :=
  q35 [
    [7,-7,-1,7,5,7,-1,-7,7,-7,-7,-7,7,-7,7,7,7,7,-7,-7,
     3,7,7,7,-1,5,-7,7,-7,-7,-7,7,7,-7,7,-7,-7,7,-7,7,
     7,7,-7,7,-7,-7,7,-7,-7,7],
    [4,4,-4,4,4,1,4,0,4,4,-4,-4,0,4,-1,4,4,-4,-4,-4,
     -4,-4,4,4,4,4,-4,-4,-4,-4,-4,-4,4,3,-2,-4,-4,-1,-2,-4,
     4,4,0,-4,4,-4,4,4,-4,4],
    [5,-5,-1,-5,-5,5,5,5,5,5,-5,-5,-5,-5,5,-2,5,5,1,-5,
     -5,-5,5,5,5,5,-5,-5,-5,-5,-5,5,5,5,-5,-5,-5,1,-5,1,
     -5,5,5,5,-5,0,-5,-5,5,5],
    [1,-1,-1,1,-1,0,1,1,1,1,-1,-1,-1,-1,1,1,1,1,0,-1,
     -1,-1,-1,1,1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,-1,-1,-1,
     1,1,1,1,-1,-1,1,-1,-1,1],
    [5,5,4,-5,0,-5,5,5,5,4,-5,-5,-5,-5,-5,-2,5,5,5,-5,
     -5,-5,-5,-5,5,5,5,5,-5,-5,-5,1,5,5,-5,5,-5,-5,-5,-5,
     5,5,-1,5,5,-5,-5,5,-5,5],
    [1,-1,1,1,-1,1,-1,0,1,1,-1,-1,0,-1,-1,-1,1,1,0,0,
     -1,-1,-1,0,1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,1,0,-1,-1,
     1,1,0,1,1,1,1,-1,1,1],
    [7,-3,-7,7,-7,-7,7,-7,7,7,-5,-7,7,-3,-7,7,-7,7,7,-7,
     -7,-7,7,-7,-3,7,7,7,7,7,-7,-7,7,7,7,7,-7,7,-7,-7,
     -7,7,-7,7,7,5,7,7,-7,7]]

private def q114 (i : Fin 7) : ℤ :=
  ([150,80,98,18,98,20,150] : List ℤ).getD i.val 0

private def q115 (i : Fin 7) : ℤ :=
  ([7,4,5,1,5,1,7] : List ℤ).getD i.val 0

set_option maxHeartbeats 3000000 in
private theorem q116 (i : Fin 7) :
    ∀ k : Fin 7,
      q0 (q113 i) (fun j => q100 j k) =
        if k = i then q114 i else 0 := by
  fin_cases i <;> decide +kernel

private theorem q117 (i : Fin 7) :
    ∀ j : Fin 50, |q113 i j| ≤ q115 i := by
  fin_cases i <;> decide +kernel

private theorem q118 (i : Fin 7) :
    0 ≤ q115 i := by
  fin_cases i <;> decide

private theorem q119 (i : Fin 7) :
    0 < q114 i := by
  fin_cases i <;> decide

private theorem q120 (i : Fin 7) :
    q115 i * 16 < q114 i := by
  fin_cases i <;> decide

private theorem q121 (c : Fin 50 → ℤ)
    (hm : ∀ k : Fin 8, q0 (q6 k) c = 0)
    (hl : q4 c ≤ 16) :
    ∀ j, c j = 0 := by
  have hh := q76 c hm hl
  have he := q112 c hm hh
  have hq (i : Fin 7) : q102 c i = 0 := by
    have hw : q0 (q113 i) c = q114 i * q102 c i := by
      calc
        q0 (q113 i) c = q0 (q113 i) (q103 c) :=
          congrArg (q0 (q113 i)) (funext he)
        _ = _ := by
          unfold q103
          rw [q104]
          simp_rw [q116]
          rw [q1, Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · simp
    have hb := q13 (q113 i) c (q115 i) (q117 i)
    have hle := mul_le_mul_of_nonneg_left hl (q118 i)
    have ht : |q0 (q113 i) c| < q114 i :=
      lt_of_le_of_lt (hb.trans hle) (q120 i)
    rw [hw, abs_mul, abs_of_pos (q119 i)] at ht
    by_contra hn
    have hpos : 0 < |q102 c i| := abs_pos.mpr hn
    have hone : 1 ≤ |q102 c i| := by omega
    have hge := mul_le_mul_of_nonneg_left
      hone (q119 i).le
    simp only [mul_one] at hge
    omega
  intro j
  rw [he j]
  unfold q103
  exact q2 (q100 j) (q102 c) hq

/-!
Conversion between bounded multisets and integer count vectors.
-/

private theorem q122 (X : Multiset ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 50)
    (f : ℕ → ℕ) :
    (∑ j : Fin 50, X.count (j.val + 1) * f (j.val + 1)) =
      (X.map f).sum := by
  classical
  induction X using Multiset.induction_on with
  | empty =>
      simp
  | cons x X ih =>
      have hx := hX x (by simp)
      have hr := ih (fun y hy => hX y (by simp [hy]))
      let i : Fin 50 := ⟨x - 1, by omega⟩
      have hi : i.val + 1 = x := by
        dsimp [i]
        omega
      calc
        (∑ j : Fin 50,
          (x ::ₘ X).count (j.val + 1) * f (j.val + 1)) =
            ∑ j : Fin 50,
              ((if j = i then f x else 0) +
                X.count (j.val + 1) * f (j.val + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = i
          · subst j
            simp [hi, Nat.add_mul, add_comm]
          · have hn : j.val + 1 ≠ x := by
              intro he
              apply hj
              apply Fin.ext
              omega
            simp [hn, hj]
        _ = f x + ∑ j : Fin 50,
            X.count (j.val + 1) * f (j.val + 1) := by
          simp [Finset.sum_add_distrib]
        _ = _ := by rw [hr]; simp

private theorem q123 (X Y : Multiset ℕ)
    (hx : ∀ x ∈ X, 0 < x ∧ x ≤ 50)
    (hy : ∀ y ∈ Y, 0 < y ∧ y ≤ 50)
    (hcx : X.card = 8) (hcy : Y.card = 8)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      (X.map (fun x => x^k)).sum =
        (Y.map (fun y => y^k)).sum) :
    X = Y := by
  classical
  let c : Fin 50 → ℤ := fun j =>
    (X.count (j.val + 1) : ℤ) -
      (Y.count (j.val + 1) : ℤ)
  have hsumX : (∑ j : Fin 50, X.count (j.val + 1)) = 8 := by
    simpa [hcx] using q122 X hx (fun _ => 1)
  have hsumY : (∑ j : Fin 50, Y.count (j.val + 1)) = 8 := by
    simpa [hcy] using q122 Y hy (fun _ => 1)
  have hl : q4 c ≤ 16 := by
    unfold q4
    calc
      (∑ j, |c j|) ≤ ∑ j : Fin 50,
          ((X.count (j.val + 1) : ℤ) +
            (Y.count (j.val + 1) : ℤ)) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [c]
        apply abs_le.mpr
        constructor <;> omega
      _ = 16 := by
        rw [Finset.sum_add_distrib, ← Nat.cast_sum,
          ← Nat.cast_sum, hsumX, hsumY]
        norm_num
  have hz (k : Fin 8) : q0 (q6 k) c = 0 := by
    have hX := q122 X hx (fun x => x^k.val)
    have hY := q122 Y hy (fun y => y^k.val)
    have he : (X.map (fun x => x^k.val)).sum =
        (Y.map (fun y => y^k.val)).sum := by
      by_cases hk : k.val = 0
      · simp [hk, hcx, hcy]
      · exact hm k.val (by omega)
          (by have h := k.isLt; omega)
    have hn :
        (∑ j : Fin 50,
          X.count (j.val + 1) * (j.val + 1)^k.val) =
        ∑ j : Fin 50,
          Y.count (j.val + 1) * (j.val + 1)^k.val :=
      hX.trans (he.trans hY.symm)
    have hi :
        (∑ j : Fin 50,
          (X.count (j.val + 1) : ℤ) *
            ((j.val + 1 : ℕ) : ℤ)^k.val) =
        ∑ j : Fin 50,
          (Y.count (j.val + 1) : ℤ) *
            ((j.val + 1 : ℕ) : ℤ)^k.val := by
      exact_mod_cast hn
    simp only [q1, q6, q5, c,
      mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [mul_comm] using hi
  have hall := q121 c hz hl
  apply Multiset.ext.mpr
  intro x
  by_cases h : 0 < x ∧ x ≤ 50
  · let j : Fin 50 := ⟨x - 1, by omega⟩
    have hj : j.val + 1 = x := by
      dsimp [j]
      omega
    have h0 := hall j
    change (X.count (j.val + 1) : ℤ) -
      (Y.count (j.val + 1) : ℤ) = 0 at h0
    rw [hj] at h0
    omega
  · have hnx : x ∉ X := fun hm => h (hx x hm)
    have hny : x ∉ Y := fun hm => h (hy x hm)
    have hx0 : X.count x = 0 :=
      Multiset.count_eq_zero.mpr hnx
    have hy0 : Y.count x = 0 :=
      Multiset.count_eq_zero.mpr hny
    rw [hx0, hy0]

end FastMultigrade239066

open OMA.S_oeis_a239066
open FastMultigrade239066

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a239066_R1.H2 := by
  classical
  intro X Y h hx hy
  unfold IsPositiveIdealMultigrade at h
  have hne : X ≠ Y := by aesop
  have hcx : X.card = 8 := by aesop
  have hcy : Y.card = 8 := by aesop
  have hx' : ∀ x ∈ X, 0 < x ∧ x ≤ 50 := by
    intro x hm
    constructor
    · aesop
    · have hh := hx x hm
      omega
  have hy' : ∀ y ∈ Y, 0 < y ∧ y ≤ 50 := by
    intro y hm
    constructor
    · aesop
    · have hh := hy y hm
      omega
  have hm : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      (X.map (fun x => x^k)).sum =
        (Y.map (fun y => y^k)).sum := by
    intro k hk hk'
    aesop
  exact hne (q123 X Y hx' hy' hcx hcy hm)
