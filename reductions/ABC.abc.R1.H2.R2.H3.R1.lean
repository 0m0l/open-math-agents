import OMAReductions.R_ABC_abc_R1_H2_R2

/-!
# Quartic height from inverse radical moments of primitive right triangles

The two legs 2uv and v² − u² have product with the hypotenuse equal to
2uv(v⁴ − u⁴). Removing their common factor costs at most two in height
and introduces no new prime. At moment m the contribution of an exceptional
quartic triple is at least v⁴ / 4^(m+1) as soon as mδ ≥ 2.
-/

namespace OMA.R_ABC_abc_R1_H2_R2_H3_R1

/-- Common divisor control for the integral parametrization. -/
def H1 : Prop :=
  ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    let g := Nat.gcd (2 * u * v) (v ^ 2 - u ^ 2)
    g ∣ 2 ∧ g ∣ v ^ 2 + u ^ 2

/-- Convergence of the inverse radical moments over primitive right triangles. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    Summable (fun t : {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
        t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} =>
      ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
        (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2))

theorem rad_pos (n : ℕ) : 0 < ABC.radical n :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp =>
    (Nat.mem_primeFactors.mp hp).1.ne_zero)

theorem rad_bound {d n : ℕ} (hn : 0 < n) (hd : d ∣ n ^ 2) :
    ABC.radical d ≤ ABC.radical n := by
  have hs := Nat.primeFactors_mono hd (by positivity)
  rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)] at hs
  exact Nat.le_of_dvd (rad_pos n) (Finset.prod_dvd_prod_of_subset _ _ id hs)

theorem triangle (h : H1) (u v B : ℕ) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) (hB : u ^ 4 + B = v ^ 4) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧
      v ^ 4 ≤ 4 * z ^ 2 ∧ x * y * z ∣ 2 * u * v * B := by
  let a := 2 * u * v
  let b := v ^ 2 - u ^ 2
  let g := Nat.gcd a b
  have hv := hu.trans huv
  have ha : 0 < a := by unfold a; positivity
  have hs := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr huv
  have hb : 0 < b := Nat.sub_pos_of_lt hs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨hg2, z, hz⟩ := h u v hu huv hc
  change v ^ 2 + u ^ 2 = g * z at hz
  have hg' : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  let x := a / g
  let y := b / g
  have hx : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hy : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hsum : b + u ^ 2 = v ^ 2 := Nat.sub_add_cancel hs.le
  have hdiff : b * (v ^ 2 + u ^ 2) = B := by
    apply Nat.add_left_cancel (n := u ^ 4)
    rw [hB]
    nlinarith [congrArg (fun w : ℕ => w * (v ^ 2 + u ^ 2)) hsum]
  refine ⟨x, y, z, Nat.pos_of_mul_pos_left (hx.symm ▸ ha : 0 < g * x),
    Nat.pos_of_mul_pos_left (hy.symm ▸ hb : 0 < g * y),
    Nat.coprime_div_gcd_div_gcd hg, ?_, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < g ^ 2 by positivity)
    rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow, hx, hy, ← hz]
    unfold a
    nlinarith [congrArg (fun w : ℕ => w * b) hsum, congrArg (fun w : ℕ => w * u ^ 2) hsum,
      congrArg (fun w : ℕ => w * v ^ 2) hsum]
  · have hle : v ^ 2 ≤ 2 * z := by
      exact (Nat.le_add_right _ (u ^ 2)).trans (hz.le.trans (Nat.mul_le_mul_right z hg'))
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ ≤ (2 * z) ^ 2 := Nat.pow_le_pow_left hle _
      _ = 4 * z ^ 2 := by ring
  · change x * y * z ∣ a * B
    rw [← hdiff, hz, ← hx, ← hy]
    exact ⟨g ^ 3, by ring⟩

theorem moment_bound (h : H2) (m : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y →
      x ^ 2 + y ^ 2 = z ^ 2 →
      ((z : ℝ) ^ 2) ^ (m + 1) ≤ K * (ABC.radical (x * y * z) : ℝ) ^ (m + 2) := by
  let T := {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
    t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2}
  let f : T → ℝ := fun t => ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
    (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2)
  have hf : Summable f := h m hm
  have hpos (t : T) : 0 ≤ f t := by unfold f; positivity
  refine ⟨∑' t, f t, tsum_nonneg hpos, ?_⟩
  intro x y z hx hy hxy he
  have hr := rad_pos (x * y * z)
  apply (div_le_iff₀ (by positivity)).mp
  exact hf.le_tsum ⟨(x, y, z), hx, hy, hxy, he⟩ (fun j _ => hpos j)

theorem compare_powers {δ C r : ℝ} {m : ℕ} (hm : 2 ≤ δ * m)
    (hr : 1 ≤ r) (h : r ^ (1 + δ) < C) : r ^ (m + 2) ≤ C ^ m := by
  have hr0 : 0 ≤ r := by linarith
  calc
    r ^ (m + 2) = r ^ ((m + 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ r ^ ((1 + δ) * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr (by push_cast; linarith)
    _ = (r ^ (1 + δ)) ^ m := Real.rpow_mul_natCast hr0 _ _
    _ ≤ C ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hr0 _) h.le _

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R2.H3 := by
  intro hdiv hseries δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm0 : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hm)
  have hscale : 2 ≤ δ * m := by linarith [(div_lt_iff₀ hδ).mp hm]
  obtain ⟨K, hK, hbound⟩ := moment_bound hseries m hm0
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 : ℝ) ^ (m + 1) * K)
  refine ⟨M, ?_⟩
  intro A B C hA hB hC hp he ⟨u, hu⟩ ⟨v, hv⟩ h16 hbad
  have hac : A.Coprime C := hp (by simp) (by simp) (by omega)
  have hu0 : 0 < u := by
    by_contra! h
    simp [hu, Nat.eq_zero_of_le_zero h] at hA
  have huv : u < v := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (by omega)
  have hc : u.Coprime v := by
    rw [hu, hv, Nat.coprime_pow_right_iff (by decide : 0 < 4),
      Nat.coprime_pow_left_iff (by decide : 0 < 4)] at hac
    exact hac
  obtain ⟨x, y, z, hx, hy, hxy, htri, hz, hd⟩ :=
    triangle hdiv u v B hu0 huv hc (by omega)
  have hd2 : 2 ∣ A * B * C := dvd_trans (by decide : 2 ∣ 16) h16
  have hd1 : u * B * v ∣ A * B * C := by
    rw [hu, hv]
    exact ⟨u ^ 3 * v ^ 3, by ring⟩
  have hd' : x * y * z ∣ (A * B * C) ^ 2 := by
    apply hd.trans
    rw [show 2 * u * v * B = 2 * (u * B * v) by ring, sq]
    exact Nat.mul_dvd_mul hd2 hd1
  have hrad : (ABC.radical (x * y * z) : ℝ) ≤ ABC.radical (A * B * C) := by
    exact_mod_cast rad_bound (by positivity) hd'
  have hone : (1 : ℝ) ≤ ABC.radical (A * B * C) := by
    exact_mod_cast (show 1 ≤ ABC.radical (A * B * C) from rad_pos _)
  have hr := (pow_le_pow_left₀ (by positivity) hrad (m + 2)).trans
    (compare_powers hscale hone hbad)
  have hcz : (C : ℝ) ≤ 4 * (z : ℝ) ^ 2 := by rw [hv]; exact_mod_cast hz
  have hfinal : (C : ℝ) * (C : ℝ) ^ m ≤ (4 ^ (m + 1) * K) * (C : ℝ) ^ m := by
    calc
      (C : ℝ) * (C : ℝ) ^ m = (C : ℝ) ^ (m + 1) := (pow_succ' _ _).symm
      _ ≤ (4 * (z : ℝ) ^ 2) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hcz _
      _ = 4 ^ (m + 1) * ((z : ℝ) ^ 2) ^ (m + 1) := mul_pow _ _ _
      _ ≤ 4 ^ (m + 1) * (K * (C : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left ((hbound x y z hx hy hxy htri).trans
          (mul_le_mul_of_nonneg_left hr hK)) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  exact_mod_cast ((le_of_mul_le_mul_right hfinal (by positivity)).trans hM.le)

end OMA.R_ABC_abc_R1_H2_R2_H3_R1
