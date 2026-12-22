import OMAStatements.S_mo_181220

open MeasureTheory
open scoped BigOperators

namespace OMA.Chirp181220

-- The digit alignment argument is due to @thomasharvey94 in the problem notes.
private lemma align (m : ℕ) (θ : ℕ → ℝ) :
    ∃ k : ℕ, k < 32^m ∧ ∀ j < m, ∃ z : ℤ,
      |(32:ℝ)^j * (k:ℝ) / (32:ℝ)^m - θ j - (z:ℝ)| ≤ 1/32 := by
  induction m generalizing θ with
  | zero => exact ⟨0, by simp, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨k, hk, ha⟩ := ih (fun j => θ (j+1))
    let u := Int.fract (θ 0)
    let b := ⌊32*u⌋₊
    have hu : 0 ≤ u := Int.fract_nonneg _
    have hu' : u < 1 := Int.fract_lt_one _
    have hb : (b:ℝ) ≤ 32*u := Nat.floor_le (by positivity)
    have hb' : 32*u < (b:ℝ)+1 := Nat.lt_floor_add_one _
    have hbr : (b:ℝ) < 32 := by linarith
    have hbn : b < 32 := by exact_mod_cast hbr
    have hkp : (k:ℝ) < (32:ℝ)^m := by exact_mod_cast hk
    have ht : (k:ℝ) / (32:ℝ)^m < 1 := (div_lt_one (by positivity)).2 hkp
    refine ⟨b * 32^m + k, ?_, ?_⟩
    · calc
        _ < (b+1)*32^m := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ 32*32^m := Nat.mul_le_mul_right _ hbn
        _ = 32^(m+1) := by rw [pow_succ, mul_comm]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨-⌊θ 0⌋, ?_⟩
        have hgrid : ((b * 32^m + k : ℕ):ℝ) / (32:ℝ)^(m+1) =
            ((b:ℝ) + (k:ℝ) / (32:ℝ)^m) / 32 := by
          push_cast
          rw [pow_succ]
          field_simp
        have hf : (⌊θ 0⌋:ℝ) + u = θ 0 := Int.floor_add_fract _
        have hnon : 0 ≤ (k:ℝ) / (32:ℝ)^m := by positivity
        rw [pow_zero, one_mul, hgrid, Int.cast_neg]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      | succ j =>
        obtain ⟨z, hz⟩ := ha j (by omega)
        refine ⟨z + ((32^j*b:ℕ):ℤ), ?_⟩
        have hgrid : (32:ℝ)^(j+1) * ((b * 32^m + k : ℕ):ℝ) / (32:ℝ)^(m+1) =
            (32:ℝ)^j * (k:ℝ) / (32:ℝ)^m + (32:ℝ)^j * (b:ℝ) := by
          push_cast
          rw [pow_succ, pow_succ]
          field_simp
          ring
        rw [hgrid]
        push_cast
        convert hz using 2
        ring

private def secondIndex (m i l : ℕ) : ℕ := 2*m + 32^l - i

private lemma indices {d i l : ℕ} (hi : i < 32^d) (hl : l < d) :
    i < secondIndex (32^d) i l ∧
    secondIndex (32^d) i l < 3*32^d+1 ∧
    i + secondIndex (32^d) i l = 2*32^d + 32^l := by
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 32) hl
  have hpos : 0 < (32:ℕ)^l := by positivity
  unfold secondIndex
  omega

private def address (d : ℕ) (p : Fin (32^d) × Fin d) : Fin (32^(3*32^d+1)) :=
  ⟨4*(32^p.1.val + 32^(secondIndex (32^d) p.1.val p.2.val)), by
    have h := indices p.1.isLt p.2.isLt
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 32) h.1.le
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 32) (Nat.le_of_lt_succ h.2.1)
    have hpos : 0 < (32:ℕ)^(3*32^d) := by positivity
    rw [pow_succ]
    omega⟩

private lemma address_unique {i j i' j' : ℕ} (hij : i < j) (hij' : i' < j')
    (h : 32^i + 32^j = 32^i' + 32^j') : i = i' ∧ j = j' := by
  have small {a b : ℕ} (hab : a < b) : 32^a + 32^b < 32^(b+1) := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 32) hab.le
    have hpos : 0 < 32^b := by positivity
    rw [pow_succ]
    omega
  have ord {a b c e : ℕ} (hab : a < b) (he : 32^a + 32^b = 32^c + 32^e) :
      e ≤ b := by
    by_contra hn
    have hs := small hab
    have hpos : 0 < (32:ℕ)^c := by positivity
    have hp := Nat.pow_le_pow_right (by decide : 0 < 32) (show b+1 ≤ e by omega)
    omega
  have hj : j = j' := le_antisymm (ord hij' h.symm) (ord hij h)
  have he : 32^i = 32^i' := by rw [hj] at h; omega
  refine ⟨?_, hj⟩
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 32)).1 he.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 32)).1 he.ge)

private lemma address_injective (d : ℕ) : Function.Injective (address d) := by
  intro p q hpq
  have hp := indices p.1.isLt p.2.isLt
  have hq := indices q.1.isLt q.2.isLt
  have he := congrArg Fin.val hpq
  change 4*(32^p.1.val + 32^(secondIndex (32^d) p.1.val p.2.val)) =
    4*(32^q.1.val + 32^(secondIndex (32^d) q.1.val q.2.val)) at he
  obtain ⟨hi, hj⟩ := address_unique hp.1 hq.1 (by omega)
  have hl : 32^p.2.val = 32^q.2.val := by
    have hp' := hp.2.2
    have hq' := hq.2.2
    omega
  exact Prod.ext (Fin.ext hi) (Fin.ext (le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 32)).1 hl.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 32)).1 hl.ge)))

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal t)

private lemma phase_re (t : ℝ) (z : ℤ) (h : |t - (z:ℝ)| ≤ 3/32) :
    1/2 ≤ (phase t).re := by
  have hre (s : ℝ) : (phase s).re = Real.cos (-2 * Real.pi * s) := by
    have he : -2 * (Real.pi : ℂ) * Complex.I * Complex.ofReal s =
        Complex.ofReal (-2 * Real.pi * s) * Complex.I := by push_cast; ring
    rw [phase, he, Complex.exp_ofReal_mul_I_re]
  have hper' := Real.cos_periodic.int_mul z (2 * Real.pi * (t - (z:ℝ)))
  have he' : 2 * Real.pi * (t - (z:ℝ)) + (z:ℝ) * (2 * Real.pi) =
      2 * Real.pi * t := by ring
  have hcos : Real.cos (2 * Real.pi * |t - (z:ℝ)|) =
      Real.cos (2 * Real.pi * (t - (z:ℝ))) := by
    rcases le_total 0 (t - (z:ℝ)) with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, mul_neg, Real.cos_neg]
  have huge : 2 * Real.pi * |t - (z:ℝ)| ≤ Real.pi / 3 :=
    calc
      _ ≤ 2 * Real.pi * (3/32) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by linarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * Real.pi * |t - (z:ℝ)| by positivity)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) huge
  rw [Real.cos_pi_div_three, hcos] at hc
  change Real.cos (2 * Real.pi * (t - (z:ℝ)) + (z:ℝ) * (2 * Real.pi)) =
    Real.cos (2 * Real.pi * (t - (z:ℝ))) at hper'
  rw [he'] at hper'
  rw [hre, show -2 * Real.pi * t = -(2 * Real.pi * t) by ring, Real.cos_neg, hper']
  exact hc

-- In the coefficient at 4(32^i + 32^j), the mixed quadratic phase
-- depends only on i + j. Choose the permissible sums to be 2m + 32^l.
private lemma align_chirp (d : ℕ) (γ : ℝ) :
    ∃ k : Fin (32^(3*32^d+1)), ∀ p : Fin (32^d) × Fin d,
      1/2 ≤ (phase
        (((address d p).val:ℝ) * (k.val:ℝ) / ((4*32^(3*32^d+1):ℕ):ℝ) +
          γ * ((address d p).val:ℝ)^2)).re := by
  let m := 32^d
  let L := 3*m+1
  obtain ⟨u, _, hu⟩ := align d (fun l => -32 * γ * (32:ℝ)^(2*m+32^l))
  let θ := (u:ℝ) / (32:ℝ)^d
  let φ : ℕ → ℝ := fun r => ((r:ℝ)-(m:ℝ))*θ - γ*(4*(32:ℝ)^r)^2
  obtain ⟨k, hk, hφ⟩ := align L φ
  refine ⟨⟨k, hk⟩, ?_⟩
  intro p
  let i := p.1.val
  let l := p.2.val
  let j := secondIndex m i l
  have hidx : i < j ∧ j < L ∧ i+j = 2*m+32^l := indices p.1.isLt p.2.isLt
  obtain ⟨zi, hi⟩ := hφ i (lt_trans hidx.1 hidx.2.1)
  obtain ⟨zj, hj⟩ := hφ j hidx.2.1
  obtain ⟨zl, hl⟩ := hu l p.2.isLt
  have hsum : (i:ℝ) + (j:ℝ) = 2*(m:ℝ)+(32:ℝ)^l := by
    exact_mod_cast hidx.2.2
  have hp : (32:ℝ)^i * (32:ℝ)^j = (32:ℝ)^(2*m+32^l) := by
    rw [← pow_add, hidx.2.2]
  let a := (4*(32^i + 32^j) : ℕ)
  change 1/2 ≤ (phase ((a:ℝ) * (k:ℝ) / ((4*32^L:ℕ):ℝ) + γ * (a:ℝ)^2)).re
  apply phase_re _ (zi+zj+zl)
  have hspatial : (a:ℝ) * (k:ℝ) / ((4*32^L:ℕ):ℝ) =
      (32:ℝ)^i * (k:ℝ) / (32:ℝ)^L + (32:ℝ)^j * (k:ℝ) / (32:ℝ)^L := by
    dsimp [a]
    push_cast
    field_simp
  have ha : (a:ℝ) = 4*((32:ℝ)^i + (32:ℝ)^j) := by
    dsimp [a]
    push_cast
    rfl
  change |(32:ℝ)^l * (u:ℝ) / (32:ℝ)^d - (-32 * γ * (32:ℝ)^(2*m+32^l)) -
    (zl:ℝ)| ≤ 1/32 at hl
  have hq : γ*(a:ℝ)^2 + φ i + φ j =
      (32:ℝ)^l * (u:ℝ) / (32:ℝ)^d - (-32 * γ * (32:ℝ)^(2*m+32^l)) := by
    rw [ha, ← hp]
    have hlinear : ((i:ℝ) - (m:ℝ)) * θ + ((j:ℝ) - (m:ℝ)) * θ =
        (32:ℝ)^l * θ := by linarith [congrArg (fun r : ℝ => r * θ) hsum]
    calc
      _ = ((i:ℝ) - (m:ℝ)) * θ + ((j:ℝ) - (m:ℝ)) * θ +
          32 * γ * ((32:ℝ)^i * (32:ℝ)^j) := by dsimp [φ]; ring
      _ = _ := by rw [hlinear]; dsimp [θ]; ring
  rw [hspatial]
  push_cast
  have herr :
      (32:ℝ)^i * (k:ℝ) / (32:ℝ)^L + (32:ℝ)^j * (k:ℝ) / (32:ℝ)^L +
          γ * (a:ℝ)^2 - ((zi:ℝ) + (zj:ℝ) + (zl:ℝ)) =
        ((32:ℝ)^i * (k:ℝ) / (32:ℝ)^L - φ i - (zi:ℝ)) +
        ((32:ℝ)^j * (k:ℝ) / (32:ℝ)^L - φ j - (zj:ℝ)) +
        ((32:ℝ)^l * (u:ℝ) / (32:ℝ)^d - (-32 * γ * (32:ℝ)^(2*m+32^l)) - (zl:ℝ)) := by
    linarith only [hq]
  rw [herr]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1, (abs_le.mp hj).1, (abs_le.mp hl).1],
    by linarith [(abs_le.mp hi).2, (abs_le.mp hj).2, (abs_le.mp hl).2]⟩

private lemma continuous_phase (a k N : ℕ) :
    Continuous (fun γ : ℝ => phase ((a:ℝ) * (k:ℝ) / (N:ℝ) + γ * (a:ℝ)^2)) := by
  unfold phase
  fun_prop

end OMA.Chirp181220

open OMA.Chirp181220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181220.main) := by
  classical
  rintro ⟨C, hC, hbound⟩
  let B := Real.log 32
  have hB : 0 ≤ B := Real.log_nonneg (by norm_num)
  obtain ⟨d, hd⟩ := exists_nat_gt (4*C*(1+4*B))
  have hdpos : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  let m := 32^d
  let L := 3*m+1
  let n := 32^L
  let N := 4*n
  have hm : 1 ≤ m := Nat.succ_le_of_lt (by dsimp [m]; positivity)
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; positivity
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : (n:ℝ) < (N:ℝ)/2 := by dsimp [N]; push_cast; linarith
  let S : Finset (Fin n) := Finset.univ.image (address d)
  have hcard : S.card = m*d := by
    change (Finset.univ.image (address d)).card = m*d
    rw [Finset.card_image_of_injective _ (address_injective d)]
    simp [m]
  let ρ := Real.sqrt ((m:ℝ)*(d:ℝ))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρsq : ρ^2 = (m:ℝ)*(d:ℝ) := Real.sq_sqrt (by positivity)
  let c := 1/ρ
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : (m:ℝ)*(d:ℝ)*c = ρ := by
    rw [← hρsq]
    dsimp [c]
    field_simp
  have hc2 : (m:ℝ)*(d:ℝ)*c^2 = 1 := by
    rw [← hρsq]
    dsimp [c]
    field_simp
  let x : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun a : Fin n => if a ∈ S then (c:ℂ) else 0)
  have hxval (a : Fin n) : x a = if a ∈ S then (c:ℂ) else 0 := rfl
  have hx : ‖x‖ = 1 := by
    have hv (a : Fin n) : ‖x.ofLp a‖^2 = if a ∈ S then c^2 else 0 := by
      change ‖(if a ∈ S then (c:ℂ) else 0)‖^2 = _
      split <;> simp [Complex.norm_real, abs_of_nonneg hc.le]
    have hsq : ‖x‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hv, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, hcard, Nat.cast_mul, hc2]
    nlinarith [norm_nonneg x]
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let G (k : Fin n) (γ : ℝ) : ℂ :=
    ∑ a : Fin n, phase ((a.val:ℝ)*(k.val:ℝ)/(N:ℝ) + γ*(a.val:ℝ)^2) * x a
  let g (k : Fin n) (γ : ℝ) := Complex.normSq (G k γ)
  let peak (γ : ℝ) :=
    (Finset.univ : Finset (Fin n)).sup' hne (fun k => g k γ)
  have htarget := hbound n N hn hN x hx
  change (∫ γ in (0:ℝ)..1, peak γ) ≤ C * (1 + Real.log (n:ℝ)) at htarget
  have hpoint (γ : ℝ) : (m:ℝ)*(d:ℝ)/4 ≤ peak γ := by
    obtain ⟨k, hk⟩ := align_chirp d γ
    have hterm (a : Fin n) :
        (if a ∈ S then c/2 else 0) ≤
          (phase ((a.val:ℝ)*(k.val:ℝ)/(N:ℝ) + γ*(a.val:ℝ)^2) * x a).re := by
      by_cases ha : a ∈ S
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
        rw [if_pos ha, hxval, if_pos ha, Complex.mul_re]
        have hp : (1:ℝ)/2 ≤ (phase (((address d p).val:ℝ)*(k.val:ℝ)/(N:ℝ) +
            γ*((address d p).val:ℝ)^2)).re := hk p
        simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hp hc.le
      · simp [hxval, ha]
    have hRe : ρ/2 ≤ (G k γ).re := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, hcard, Nat.cast_mul] at hh
      simp only [G, Complex.re_sum]
      calc
        ρ/2 = (m:ℝ)*(d:ℝ)*(c/2) := by rw [← mul_div_assoc, hc1]
        _ ≤ _ := hh
    have hsq := mul_self_le_mul_self (show 0 ≤ ρ/2 by positivity) hRe
    have hnormSq : (m:ℝ)*(d:ℝ)/4 ≤ g k γ := by
      dsimp only [g]
      rw [Complex.normSq_apply]
      nlinarith only [hsq, hρsq, sq_nonneg (G k γ).im]
    exact hnormSq.trans (Finset.le_sup' (fun k : Fin n => g k γ) (Finset.mem_univ k))
  have hg (k : Fin n) : Continuous (g k) := by
    apply Complex.continuous_normSq.comp
    exact continuous_finsetSum _ (fun a _ =>
      (continuous_phase a.val k.val N).mul continuous_const)
  have hpeak : Continuous peak := by
    convert (Continuous.finset_sup' (f := g) hne (fun k _ => hg k)) using 1
    funext γ
    exact (Finset.sup'_apply hne g γ).symm
  have hlow : (m:ℝ)*(d:ℝ)/4 ≤ ∫ γ in (0:ℝ)..1, peak γ := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
      (f := fun _ => (m:ℝ)*(d:ℝ)/4) (g := peak) (by norm_num)
      (continuous_const.intervalIntegrable _ _) (hpeak.intervalIntegrable _ _)
      (fun γ _ => hpoint γ)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hi
  have hlog : Real.log (n:ℝ) = (3*(m:ℝ)+1)*B := by
    dsimp [n, L, B]
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [hlog] at htarget
  have hle : 1 + (3*(m:ℝ)+1)*B ≤ (m:ℝ)*(1+4*B) := by
    nlinarith only [hmr, mul_nonneg (sub_nonneg.mpr hmr) hB]
  have hsmall := mul_le_mul_of_nonneg_left hle hC.le
  have hlarge := mul_lt_mul_of_pos_left hd (show 0 < (m:ℝ) by positivity)
  nlinarith only [hlow.trans htarget, hsmall, hlarge]
