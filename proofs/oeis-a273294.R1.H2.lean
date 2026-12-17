import OMAReductions.R_oeis_a273294_R1

/-!
Right divisibility at 5 and 7 gives a constructive norm-35 factorization in
the Lipschitz integers. The local certificates enumerate the isotropic
residues modulo each prime. Sorting the four absolute coordinates identifies
the two possible linear forms without any unique-factorization assumption.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra).
Mathematical reference: Machiavelo and Tsopanidis, Proposition 3,
https://arxiv.org/abs/2003.02592.
-/

namespace A273294Factors

open Quaternion

private def reduce (p : ℕ) (q : ℍ[ℤ]) : ℍ[ZMod p] :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

private abbrev Vanishes {R : Type*} [CommRing R] (q : ℍ[R]) : Prop :=
  q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0

private theorem reduce_mul (p : ℕ) (q r : ℍ[ℤ]) :
    reduce p (q * r) = reduce p q * reduce p r := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;>
    simp [reduce, re_mul, imI_mul, imJ_mul, imK_mul]

/-- Representatives of the six residue lines at 5 and the eight at 7. -/
private def five : Fin 6 → ℍ[ℤ] :=
  ![⟨1,2,0,0⟩, ⟨1,-2,0,0⟩, ⟨1,0,2,0⟩, ⟨1,0,-2,0⟩, ⟨1,0,0,2⟩, ⟨1,0,0,-2⟩]

private def seven : Fin 8 → ℍ[ℤ] :=
  ![⟨2,1,1,1⟩, ⟨2,1,1,-1⟩, ⟨2,1,-1,1⟩, ⟨2,1,-1,-1⟩,
    ⟨2,-1,1,1⟩, ⟨2,-1,1,-1⟩, ⟨2,-1,-1,1⟩, ⟨2,-1,-1,-1⟩]

private abbrev Covers (p k : ℕ) (f : Fin k → ℍ[ℤ]) : Prop :=
  ∀ a b c d : ZMod p, let q : ℍ[ZMod p] := ⟨a,b,c,d⟩
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 → ∃ i : Fin k, Vanishes (q * reduce p (f i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cover_five : Covers 5 6 five := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cover_seven : Covers 7 8 seven := by decide +kernel

/-- If q*r vanishes modulo p, divide it coordinatewise by p. Multiplication
by the conjugate of r then recovers q, since r has norm p. -/
private theorem right_factor {p k : ℕ} (hp : 0 < p) (f : Fin k → ℍ[ℤ])
    (hf : ∀ i, normSq (f i) = (p : ℤ)) (cover : Covers p k f)
    (q : ℍ[ℤ]) (hd : (p : ℤ) ∣ normSq q) :
    ∃ v r : ℍ[ℤ], q = v * r ∧ normSq r = (p : ℤ) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (normSq q) p).mpr hd
  rw [normSq_def'] at hz
  push_cast at hz
  obtain ⟨i, hi⟩ := cover q.re q.imI q.imJ q.imK hz
  change Vanishes (reduce p q * reduce p (f i)) at hi
  rw [← reduce_mul] at hi
  obtain ⟨ha,hb,hc,hd'⟩ := hi
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  obtain ⟨d,hd'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hd'
  let v : ℍ[ℤ] := ⟨a,b,c,d⟩
  have hqr : q * f i = (p : ℤ) • v := Quaternion.ext _ _ ha hb hc hd'
  have scaled : (p : ℤ) • q = (p : ℤ) • (v * star (f i)) := calc
    _ = q * (f i * star (f i)) := by rw [self_mul_star, hf, mul_coe_eq_smul]
    _ = _ := by rw [← mul_assoc, hqr, smul_mul_assoc]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨v, star (f i), ?_, by rw [normSq_star, hf]⟩
  apply Quaternion.ext
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.re) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imI) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imJ) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imK) scaled)

private theorem factor_thirtyfive (q : ℍ[ℤ]) (m : ℤ) (hn : normSq q = 35 * m) :
    ∃ v r : ℍ[ℤ], q = v * r ∧ normSq v = m ∧ normSq r = 35 := by
  obtain ⟨u, d, hu, hd⟩ := right_factor (p := 5) (by decide) five (by decide) cover_five q
    (by rw [hn]; exact ⟨7 * m, by ring⟩)
  rw [hu, map_mul, hd] at hn
  obtain ⟨v, e, hv, he⟩ := right_factor (p := 7) (by decide) seven (by decide) cover_seven u
    (by exact ⟨m, by omega⟩)
  rw [hv, map_mul, he] at hn
  exact ⟨v, e * d, by rw [hu, hv, mul_assoc], by omega, by rw [map_mul, he, hd]; decide⟩

private def coord (q : ℍ[ℤ]) : Fin 4 → ℤ := ![q.re, q.imI, q.imJ, q.imK]

private theorem coord_norm (q : ℍ[ℤ]) : ∑ i, coord q i ^ 2 = normSq q := by
  simp [coord, Fin.sum_univ_four, normSq_def']

private theorem coord_dot (v r : ℍ[ℤ]) :
    ∑ i, coord (star r) i * coord v i = (v * r).re := by
  simp [coord, Fin.sum_univ_four, re_mul]
  ring

private theorem norm35_shapes {a b c d : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 35) :
    (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 3 ∧ d = 4) := by
  have hd : d < 6 := by
    by_contra! h
    have := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 6) h
    nlinarith only [this, hn, sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have table : ∀ i j k l : Fin 6, i ≤ j → j ≤ k → k ≤ l →
      (i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2 + (k.val : ℤ) ^ 2 + (l.val : ℤ) ^ 2 = 35 →
      (i.val = 0 ∧ j.val = 1 ∧ k.val = 3 ∧ l.val = 5) ∨
      (i.val = 1 ∧ j.val = 3 ∧ k.val = 3 ∧ l.val = 4) := by decide +kernel
  have h := table ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
    ⟨c.toNat,by omega⟩ ⟨d.toNat,by omega⟩ (by change a.toNat ≤ b.toNat; omega)
    (by change b.toNat ≤ c.toNat; omega) (by change c.toNat ≤ d.toNat; omega)
    (by simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (by omega : 0 ≤ b),
      Int.toNat_of_nonneg (by omega : 0 ≤ c), Int.toNat_of_nonneg (by omega : 0 ≤ d)] using hn)
  dsimp only at h
  omega

/-- Sort the absolute coordinates of the factor, applying the same signed
permutation to the quotient. This preserves both the norm and the dot product. -/
private theorem orient (v r : ℍ[ℤ]) (hr : normSq r = 35) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = normSq v ∧
      (x + 3 * y + 5 * z = (v*r).re ∨ x + 3*y + 3*z + 4*w = (v*r).re) := by
  let d := coord (star r)
  let σ := Tuple.sort (fun i => |d i|)
  let A (i : Fin 4) := |d (σ i)|
  let V (i : Fin 4) := if d (σ i) < 0 then -coord v (σ i) else coord v (σ i)
  have mono : Monotone A := Tuple.monotone_sort (fun i : Fin 4 => |d i|)
  have norms : ∑ i, A i ^ 2 = 35 := calc
    _ = ∑ i, d (σ i) ^ 2 := by simp only [A, sq_abs]
    _ = ∑ i, d i ^ 2 := Equiv.sum_comp σ (fun i => d i ^ 2)
    _ = 35 := by rw [coord_norm, normSq_star, hr]
  have values : ∑ i, V i ^ 2 = normSq v := calc
    _ = ∑ i, coord v (σ i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [V]
      split <;> ring
    _ = ∑ i, coord v i ^ 2 := Equiv.sum_comp σ (fun i => coord v i ^ 2)
    _ = _ := coord_norm v
  have weight : ∑ i, A i * V i = (v*r).re := calc
    _ = ∑ i, d (σ i) * coord v (σ i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : d (σ i) < 0
      · simp [A, V, h, abs_of_neg h]
      · simp [A, V, h, abs_of_nonneg (le_of_not_gt h)]
    _ = ∑ i, d i * coord v i := Equiv.sum_comp σ (fun i => d i * coord v i)
    _ = _ := coord_dot v r
  simp only [Fin.sum_univ_four] at norms values weight
  rcases norm35_shapes (show 0 ≤ A 0 from abs_nonneg _) (mono (by decide : (0 : Fin 4) ≤ 1))
      (mono (by decide : (1 : Fin 4) ≤ 2)) (mono (by decide : (2 : Fin 4) ≤ 3)) norms with
    ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
  · rw [h0, h1, h2, h3] at weight
    exact ⟨V 1, V 2, V 3, V 0, by linarith only [values], Or.inl (by linarith only [weight])⟩
  · rw [h0, h1, h2, h3] at weight
    exact ⟨V 0, V 1, V 2, V 3, values, Or.inr (by linarith only [weight])⟩

theorem two_orientations (m s : ℕ) (a b c : ℤ)
    (h : 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧
      (x + 3 * y + 5 * z = (s : ℤ) ^ 2 ∨ x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2) := by
  let q : ℍ[ℤ] := ⟨(s : ℤ) ^ 2, a, b, c⟩
  have hn : normSq q = 35 * (m : ℤ) := by
    rw [normSq_def']
    dsimp only [q]
    nlinarith only [h]
  obtain ⟨v,r,hq,hv,hr⟩ := factor_thirtyfive q m hn
  obtain ⟨x,y,z,w,hm,hl⟩ := orient v r hr
  rw [← hq] at hl
  exact ⟨x,y,z,w,hm.trans hv,hl⟩

end A273294Factors

theorem OMA.solution : OMA.R_oeis_a273294_R1.H2 :=
  A273294Factors.two_orientations
