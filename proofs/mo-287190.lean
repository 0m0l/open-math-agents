import OMAStatements.S_mo_287190

open Polynomial

namespace OMA.S_mo_287190

variable {F : Type*} [Field F] [CharP F 2]

private theorem product_add (x y : F) :
    (x + y) * (x + y) = x * x + y * y := by
  calc
    _ = x * x + y * y + (x * y + x * y) := by ring
    _ = _ := by simp [CharTwo.add_self_eq_zero]

private theorem locator_add (vs : List F) (x y : F) :
    (locator vs).eval (x + y) = (locator vs).eval x + (locator vs).eval y := by
  induction vs with
  | nil => simp [locator]
  | cons v vs ih =>
    simp only [locator, eval_mul, eval_sub, eval_C, ih]
    let a := (locator vs).eval x
    let b := (locator vs).eval y
    let c := (locator vs).eval v
    change (a + b) * (a + b - c) = a * (a - c) + b * (b - c)
    rw [mul_sub (a + b), product_add, add_mul]
    ring

private theorem locator_root (vs : List F) (x : F) :
    (locator vs).eval x = 0 ↔ BinarySpan vs x := by
  induction vs generalizing x with
  | nil => simp [locator, BinarySpan]
  | cons v vs ih =>
    have htranslate : (locator vs).eval x =
        (locator vs).eval (x - v) + (locator vs).eval v := by
      rw [← locator_add, sub_add_cancel]
    simp only [locator, BinarySpan, eval_mul, eval_sub, eval_C, mul_eq_zero]
    rw [ih, htranslate, add_sub_cancel_right, ih]

omit [CharP F 2] in
private theorem pow_reduce {g : F} {d : ℕ} (h : g ^ d = 1) (k : ℕ) :
    g ^ k = g ^ (k % d) := by
  calc
    _ = g ^ (k % d + d * (k / d)) := congrArg (g ^ ·) (Nat.mod_add_div k d).symm
    _ = _ := by simp [pow_add, pow_mul, h]

omit [CharP F 2] in
private theorem projection_root (g : F) {M d : ℕ} (hM : g ^ M = 1) (hd : d ∣ M)
    (k : ℕ) : (projection g M d (k % d)).eval (g ^ k) = 0 := by
  have hperiod : (g ^ (M / d)) ^ d = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, hM]
  have hproj : (g ^ k) ^ (M / d) = (g ^ (M / d)) ^ (k % d) := calc
    _ = (g ^ (M / d)) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ = _ := pow_reduce hperiod k
  simp [projection, hproj]

omit [CharP F 2] in
private theorem nonunit_gcd_of_root {p q : Polynomial F} {x : F}
    (hp : p.eval x = 0) (hq : q.eval x = 0) :
    survivesProjection p q := by
  classical
  unfold survivesProjection
  have hd : X - C x ∣ gcd p q :=
    dvd_gcd (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)
  exact fun h => (irreducible_X_sub_C x).not_isUnit (isUnit_of_dvd_unit hd h)

private theorem class_meets_window {lo hi d k : ℕ}
    (hd : 0 < d) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    firstInClass lo d (k % d) ≤ hi := by
  let t := k % d + d - lo % d
  have hsum : t + lo % d = k % d + d := by
    have hlt := Nat.mod_lt lo hd
    dsimp [t]
    omega
  have hmod : (t + lo) % d = k % d := by
    calc
      _ = (t + lo % d) % d := by simp [Nat.add_mod_mod]
      _ = _ := by rw [hsum]; simp
  have hc : t ≡ k - lo [MOD d] := by
    apply Nat.ModEq.add_right_cancel' lo
    show (t + lo) % d = (k - lo + lo) % d
    rw [Nat.sub_add_cancel hlo, hmod]
  have hle := Nat.mod_le (k - lo) d
  unfold firstInClass
  change lo + t % d ≤ hi
  rw [show t % d = (k - lo) % d from hc]
  omega

private theorem firstInClass_mod {lo d r : ℕ} (hd : 0 < d) (hr : r < d) :
    firstInClass lo d r % d = r := by
  let t := r + d - lo % d
  have hsum : t + lo % d = r + d := by
    have hlt := Nat.mod_lt lo hd
    dsimp [t]
    omega
  change (lo + t % d) % d = r
  calc
    _ = (t + lo % d) % d := by rw [Nat.add_comm lo]; simp
    _ = _ := by rw [hsum]; simp [Nat.mod_eq_of_lt hr]

omit [CharP F 2] in
private theorem complete_residues (g : F) (p : Polynomial F) {M lo hi k : ℕ}
    (hM : 0 < M) (hpow : g ^ M = 1) (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hroot : p.eval (g ^ k) = 0) (factors : List ℕ) (hd : factors.prod ∣ M) :
    k % factors.prod ∈ residues g p M lo hi factors := by
  classical
  induction factors with
  | nil => simp [residues, Nat.mod_one]
  | cons q qs ih =>
    let d := qs.prod
    have hD : q * d ∣ M := hd
    have hd' : d ∣ q * d := ⟨q, Nat.mul_comm q d⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (hd'.trans hD) hM
    have hDpos : 0 < q * d := Nat.pos_of_dvd_of_pos hD hM
    let r := k % (q * d)
    have hr : r % d = k % d := Nat.mod_mod_of_dvd _ hd'
    have hj : r / d < q := (Nat.div_lt_iff_lt_mul hdpos).2 (Nat.mod_lt k hDpos)
    have hsplit : r = k % d + d * (r / d) := by
      rw [← hr, Nat.mod_add_div]
    simp only [residues, List.prod_cons, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range]
    change (∃ r' ∈ residues g p M lo hi qs, ∃ j < q, r' + d * j = r) ∧
      (firstInClass lo (q * d) r ≤ hi ∧ survivesProjection p (projection g M (q * d) r))
    exact ⟨⟨k % d, ih (hd'.trans hD), r / d, hj, hsplit.symm⟩,
      class_meets_window hDpos hlo hhi, nonunit_gcd_of_root hroot (projection_root g hpow hD k)⟩

omit [CharP F 2] in
private theorem residue_lt (g : F) (p : Polynomial F) (M lo hi : ℕ)
    (factors : List ℕ) {r : ℕ} (hr : r ∈ residues g p M lo hi factors) :
    r < factors.prod := by
  classical
  induction factors generalizing r with
  | nil =>
    simp [residues] at hr
    simp [hr]
  | cons q qs ih =>
    simp only [residues, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range] at hr
    obtain ⟨⟨a, ha, j, hj, rfl⟩, _⟩ := hr
    calc
      a + qs.prod * j < qs.prod + qs.prod * j := Nat.add_lt_add_right (ih ha) _
      _ = qs.prod * (j + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ (q :: qs).prod := by
        rw [List.prod_cons, Nat.mul_comm q]
        exact Nat.mul_le_mul_left _ (by omega)

omit [CharP F 2] in
private theorem residue_window (g : F) (p : Polynomial F) (M lo hi : ℕ)
    (factors : List ℕ) (hprod : factors.prod = M) (hM : 1 < M)
    {r : ℕ} (hr : r ∈ residues g p M lo hi factors) :
    firstInClass lo M r ≤ hi := by
  classical
  cases factors with
  | nil => simp at hprod; omega
  | cons q qs =>
    rw [← hprod, List.prod_cons]
    simp only [residues, Finset.mem_filter] at hr
    exact hr.2.1

end OMA.S_mo_287190

open OMA.S_mo_287190 in
theorem OMA.solution : type_of% @OMA.S_mo_287190.main := by
  intro F _ _ g b N lo hi unknown factors hN horder hprod
  classical
  let M := 2 ^ N - 1
  have hM : 1 < M := by
    have h : (2 : ℕ) ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
    dsimp [M]
    omega
  have hMpos : 0 < M := by omega
  have hpow : g ^ M = 1 := by
    rw [show M = orderOf g from horder.symm, pow_orderOf_eq_one]
  let vs := unknown.map fun i => g ^ i
  let p := locator vs
  have exactSearch (k : ℕ) :
      (lo ≤ k ∧ k ≤ hi ∧ k % M ∈ solve g b M lo hi unknown factors) ↔
      (lo ≤ k ∧ k ≤ hi ∧ BinarySpan vs (g ^ k - b)) := by
    have hreduce := pow_reduce hpow k
    constructor
    · rintro ⟨hlo, hhi, hr⟩
      have he : p.eval (g ^ (k % M) - b) = 0 := (Finset.mem_filter.mp hr).2
      rw [← hreduce] at he
      exact ⟨hlo, hhi, (locator_root vs (g ^ k - b)).mp he⟩
    · rintro ⟨hlo, hhi, hm⟩
      have he : p.eval (g ^ k - b) = 0 := (locator_root vs (g ^ k - b)).mpr hm
      have hroot : (p.comp (X - C b)).eval (g ^ k) = 0 := by
        simpa [eval_comp] using he
      have hd : factors.prod ∣ M := hprod.symm ▸ dvd_rfl
      have hr := complete_residues g (p.comp (X - C b)) hMpos hpow hlo hhi hroot factors hd
      rw [hprod] at hr
      refine ⟨hlo, hhi, Finset.mem_filter.mpr ⟨hr, ?_⟩⟩
      change p.eval (g ^ (k % M) - b) = 0
      rwa [← hreduce]
  refine ⟨exactSearch, ?_⟩
  intro r hr
  let k := firstInClass lo M r
  have hres : r ∈ residues g (p.comp (X - C b)) M lo hi factors :=
    (Finset.mem_filter.mp hr).1
  have hlt := residue_lt g (p.comp (X - C b)) M lo hi factors hres
  rw [hprod] at hlt
  have hmod : k % M = r := firstInClass_mod hMpos hlt
  have hlo : lo ≤ k := Nat.le_add_right _ _
  have hhi : k ≤ hi := residue_window g (p.comp (X - C b)) M lo hi factors hprod hM hres
  exact ⟨hmod, (exactSearch k).mp ⟨hlo, hhi, hmod.symm ▸ hr⟩⟩
