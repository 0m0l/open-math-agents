import OMAStatements.S_mo_299162

open scoped Matrix
open Filter Set
open OMA.S_mo_299162 (schrodingerMat)

namespace OMA.Paving299162

private def window {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) : Fin N :=
  ⟨s + i, by omega⟩

private theorem window_val {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) :
    (window hs i : ℕ) = s + (i : ℕ) := rfl

private theorem window_int {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) :
    (window hs i : ℤ) = (s : ℤ) + (i : ℤ) := by
  change ((s + (i : ℕ) : ℕ) : ℤ) = _
  push_cast
  rfl

private def firstSite {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩

private def lastSite {n : ℕ} (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

private theorem firstSite_int {n : ℕ} (hn : 0 < n) : (firstSite hn : ℤ) = 0 := rfl

private theorem lastSite_int {n : ℕ} (hn : 0 < n) : (lastSite hn : ℤ) = (n : ℤ) - 1 := by
  change ((n - 1 : ℕ) : ℤ) = _
  omega

private theorem window_block {n N s : ℕ} (hs : s + n ≤ N)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (i j : Fin n) :
    schrodingerMat v θ ω E a N (window hs i) (window hs j) =
      schrodingerMat v θ ω E (a + s) n i j := by
  have heq : window hs i = window hs j ↔ i = j := by
    simp [Fin.ext_iff, window_val]
  have h₁ : (s : ℤ) + (i : ℤ) = (s : ℤ) + (j : ℤ) + 1 ↔ (i : ℤ) = (j : ℤ) + 1 := by
    omega
  have h₂ : (s : ℤ) + (i : ℤ) + 1 = (s : ℤ) + (j : ℤ) ↔ (i : ℤ) + 1 = (j : ℤ) := by
    omega
  simp only [schrodingerMat, window_int, heq, h₁, h₂]
  rw [← add_assoc a]

/-- View a vector on a finite interval as zero at all exterior indices. -/
private noncomputable def zeroExtend {N : ℕ} (f : Fin N → ℝ) (z : ℤ) : ℝ :=
  if hz : 0 ≤ z ∧ z < (N : ℤ) then f ⟨z.toNat, by omega⟩ else 0

private theorem zeroExtend_of_fin {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    zeroExtend f (i : ℤ) = f i := by
  have h : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (N : ℤ) := by omega
  rw [zeroExtend, dif_pos h]
  rfl

private theorem zeroExtend_outside {N : ℕ} (f : Fin N → ℝ) (z : ℤ)
    (hz : ¬ (0 ≤ z ∧ z < (N : ℤ))) : zeroExtend f z = 0 := by
  rw [zeroExtend, dif_neg hz]

private theorem sum_zeroExtend {N : ℕ} (f : Fin N → ℝ) (z : ℤ) :
    (∑ i : Fin N, if (i : ℤ) = z then f i else 0) = zeroExtend f z := by
  classical
  by_cases hz : 0 ≤ z ∧ z < (N : ℤ)
  · let k : Fin N := ⟨z.toNat, by omega⟩
    have hk : (k : ℤ) = z := by
      change ((z.toNat : ℕ) : ℤ) = z
      omega
    have he (i : Fin N) : (i : ℤ) = z ↔ i = k := by
      rw [← hk]
      simp [Fin.ext_iff]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← zeroExtend_of_fin f k, hk]
  · rw [zeroExtend_outside f z hz]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro he
    apply hz
    omega

private theorem zeroExtend_window {n N s : ℕ} (hs : s + n ≤ N) (φ : Fin N → ℝ)
    (z : ℤ) (hz : 0 ≤ z ∧ z < n) :
    zeroExtend (φ ∘ window hs) z = zeroExtend φ ((s : ℤ) + z) := by
  let i : Fin n := ⟨z.toNat, by omega⟩
  have hi : (i : ℤ) = z := by
    change ((z.toNat : ℕ) : ℤ) = z
    omega
  rw [← hi, zeroExtend_of_fin, ← window_int hs, zeroExtend_of_fin]
  rfl

private theorem action {N : ℕ} (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ)
    (φ : Fin N → ℝ) (i : Fin N) :
    (schrodingerMat v θ ω E a N *ᵥ φ) i =
      zeroExtend φ ((i : ℤ) - 1) + zeroExtend φ ((i : ℤ) + 1) +
        schrodingerMat v θ ω E a N i i * φ i := by
  classical
  have hdiag : schrodingerMat v θ ω E a N i i =
      v (θ + ((a + (i : ℤ) : ℤ) : ℝ) * ω) - E := by
    have hi₁ : ¬ (i : ℤ) = (i : ℤ) + 1 := by omega
    have hi₂ : ¬ (i : ℤ) + 1 = (i : ℤ) := by omega
    simp [schrodingerMat, hi₁, hi₂]
  rw [hdiag]
  have h₁ (k : Fin N) : (i : ℤ) = (k : ℤ) + 1 ↔ (k : ℤ) = (i : ℤ) - 1 := by omega
  have h₂ (k : Fin N) : (i : ℤ) + 1 = (k : ℤ) ↔ (k : ℤ) = (i : ℤ) + 1 := eq_comm
  simp only [Matrix.mulVec, dotProduct, schrodingerMat, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, h₁, h₂, sum_zeroExtend, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

private theorem action_left {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (φ : Fin N → ℝ) (i : Fin n) :
    zeroExtend φ ((window hs i : ℤ) - 1) =
      zeroExtend (φ ∘ window hs) ((i : ℤ) - 1) +
        (if i = firstSite hn then zeroExtend φ ((s : ℤ) - 1) else 0) := by
  rw [window_int]
  by_cases hi : i = firstSite hn
  · rw [if_pos hi, hi, firstSite_int, add_zero,
      zeroExtend_outside (φ ∘ window hs) (0 - 1) (by omega), zero_add]
  · rw [if_neg hi, add_zero, zeroExtend_window hs]
    · rw [add_sub_assoc]
    · have hpos : 0 < (i : ℕ) := by
        by_contra! h
        apply hi
        apply Fin.ext
        change (i : ℕ) = 0
        omega
      omega

private theorem action_right {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (φ : Fin N → ℝ) (i : Fin n) :
    zeroExtend φ ((window hs i : ℤ) + 1) =
      zeroExtend (φ ∘ window hs) ((i : ℤ) + 1) +
        (if i = lastSite hn then zeroExtend φ ((s : ℤ) + n) else 0) := by
  rw [window_int]
  by_cases hi : i = lastSite hn
  · rw [if_pos hi, hi, lastSite_int]
    have he : (n : ℤ) - 1 + 1 = n := by omega
    rw [add_assoc, he, zeroExtend_outside (φ ∘ window hs) (n : ℤ) (by omega), zero_add]
  · rw [if_neg hi, add_zero, zeroExtend_window hs]
    · rw [add_assoc]
    · have hlt : (i : ℕ) + 1 < n := by
        by_contra! h
        apply hi
        apply Fin.ext
        change (i : ℕ) = n - 1
        omega
      omega

private theorem mulVec_spike {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (r : ℝ) :
    (G *ᵥ (fun k => if k = j then r else 0)) i = G i j * r := by
  classical
  simp [Matrix.mulVec, dotProduct, mul_ite]

/-- Restrict the full equation to the window and apply the window inverse. -/
private theorem window_solution {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ)
    (φ f : Fin N → ℝ) (hf : schrodingerMat v θ ω E a N *ᵥ φ = f)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G * schrodingerMat v θ ω E (a + s) n = 1) (i : Fin n) :
    φ (window hs i) = (G *ᵥ (f ∘ window hs)) i -
      G i (firstSite hn) * zeroExtend φ ((s : ℤ) - 1) -
      G i (lastSite hn) * zeroExtend φ ((s : ℤ) + n) := by
  let fl : Fin n → ℝ := fun k => if k = firstSite hn then zeroExtend φ ((s : ℤ) - 1) else 0
  let fr : Fin n → ℝ := fun k => if k = lastSite hn then zeroExtend φ ((s : ℤ) + n) else 0
  have he : schrodingerMat v θ ω E (a + s) n *ᵥ (φ ∘ window hs) =
      (f ∘ window hs) - fl - fr := by
    funext j
    have hh := congrFun hf (window hs j)
    rw [action, action_left hn hs, action_right hn hs, window_block hs] at hh
    simp only [Pi.sub_apply, Function.comp_apply, fl, fr]
    rw [action, Function.comp_apply]
    linarith
  have h := congrArg (fun w => G *ᵥ w) he
  rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub] at h
  have hi := congrFun h i
  simp only [Pi.sub_apply, Function.comp_apply, fl, fr, mulVec_spike] at hi
  exact hi

private noncomputable def separation {m n : ℕ} (i : Fin m) (j : Fin n) : ℝ :=
  |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|

private theorem separation_nonneg {m n : ℕ} (i : Fin m) (j : Fin n) :
    0 ≤ separation i j := abs_nonneg _

private theorem separation_triangle {m n p : ℕ} (i : Fin m) (j : Fin n) (k : Fin p) :
    separation i k ≤ separation i j + separation j k := by
  unfold separation
  exact abs_sub_le _ _ _

private theorem separation_window {n N s : ℕ} (hs : s + n ≤ N) (i j : Fin n) :
    separation (window hs i) (window hs j) = separation i j := by
  simp only [separation, window_val, Nat.cast_add]
  congr 1
  ring

private noncomputable def weight {N : ℕ} (c : ℝ) (i y : Fin N) : ℝ :=
  Real.exp ((c / 2) * separation i y)

private theorem weight_pos {N : ℕ} (c : ℝ) (i y : Fin N) : 0 < weight c i y :=
  Real.exp_pos _

private noncomputable def boundaryExponent (c η : ℝ) (n : ℕ) : ℝ :=
  η + c - c * (n : ℝ) / 20

private def EntryBound {n : ℕ} (c η : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, |G i j| < Real.exp (-c * separation i j + η)

private def Covered {n N : ℕ} (c η : ℝ) (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) : Prop :=
  ∀ x : Fin N, ∃ (s : ℕ) (_hs : s + n ≤ N) (G : Matrix (Fin n) (Fin n) ℝ),
    schrodingerMat v θ ω E (a + (s : ℤ)) n * G = 1 ∧
    G * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1 ∧
    (∀ y : Fin N, separation x y < (n : ℝ) / 10 → s ≤ (y : ℕ) ∧ (y : ℕ) < s + n) ∧
    EntryBound c η G

/-- Each exterior neighbour gives a contraction in the exponentially weighted norm. -/
private theorem boundary_bound {n N s : ℕ} (hs : s + n ≤ N)
    (c η : ℝ) (hc : 0 < c) (φ : Fin N → ℝ)
    (i j : Fin n) (y : Fin N) (K : ℝ) (hK : 0 ≤ K)
    (hmax : ∀ z, |φ z| * weight c z y ≤ K)
    (hnear : ∀ z : Fin N, separation (window hs i) z < (n : ℝ) / 10 →
      s ≤ (z : ℕ) ∧ (z : ℕ) < s + n)
    (b : ℤ) (hout : ∀ z : Fin N, (z : ℤ) = b → ¬ (s ≤ (z : ℕ) ∧ (z : ℕ) < s + n))
    (hstep : |(((window hs j : Fin N) : ℕ) : ℝ) - (b : ℝ)| ≤ 1)
    (g : ℝ) (hg : |g| ≤ Real.exp (-c * separation i j + η)) :
    |g * zeroExtend φ b| * weight c (window hs i) y ≤
      K * Real.exp (boundaryExponent c η n) := by
  by_cases hb : 0 ≤ b ∧ b < (N : ℤ)
  · let z : Fin N := ⟨b.toNat, by omega⟩
    have hz : (z : ℤ) = b := by
      change ((b.toNat : ℕ) : ℤ) = b
      omega
    have hzr : (((z : ℕ) : ℝ)) = (b : ℝ) := by exact_mod_cast hz
    have hbφ : zeroExtend φ b = φ z := by rw [← hz, zeroExtend_of_fin]
    have hfar : (n : ℝ) / 10 ≤ separation (window hs i) z := by
      exact le_of_not_gt (fun h => hout z hz (hnear z h))
    have hjz : separation (window hs j) z ≤ 1 := by
      simpa only [separation, hzr] using hstep
    have hdist : separation (window hs i) z ≤ separation i j + 1 := by
      have hh := separation_triangle (window hs i) (window hs j) z
      rw [separation_window hs] at hh
      linarith
    have htri := separation_triangle (window hs i) z y
    have he : -c * separation i j + η + (c / 2) * separation (window hs i) y -
        (c / 2) * separation z y ≤ boundaryExponent c η n := by
      have hc₂ : 0 ≤ c / 2 := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hdist hc.le
      have h₂ := mul_le_mul_of_nonneg_left htri hc₂
      have h₃ := mul_le_mul_of_nonneg_left hfar hc₂
      unfold boundaryExponent
      linarith
    rw [hbφ, abs_mul]
    calc
      _ ≤ Real.exp (-c * separation i j + η) * |φ z| * weight c (window hs i) y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) (weight_pos ..).le
      _ = |φ z| * Real.exp ((-c * separation i j + η) +
          (c / 2) * separation (window hs i) y) := by
        rw [weight, Real.exp_add (-c * separation i j + η)
          ((c / 2) * separation (window hs i) y)]
        ring
      _ = (|φ z| * weight c z y) *
          Real.exp (-c * separation i j + η + (c / 2) * separation (window hs i) y -
            (c / 2) * separation z y) := by
        rw [weight, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul (hmax z) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hK
  · rw [zeroExtend_outside φ b hb, mul_zero, abs_zero, zero_mul]
    exact mul_nonneg hK (Real.exp_pos _).le

private theorem left_step {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N) :
    |((window hs (firstSite hn) : ℕ) : ℝ) - (((s : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
  simp [window_val, firstSite]

private theorem right_step {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N) :
    |((window hs (lastSite hn) : ℕ) : ℝ) - (((s : ℤ) + (n : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  rw [window_val]
  have h : (1 : ℕ) ≤ n := hn
  simp only [lastSite, Nat.cast_add, Nat.cast_sub h, Nat.cast_one, Int.cast_add, Int.cast_natCast]
  rw [show (s : ℝ) + ((n : ℝ) - 1) - ((s : ℝ) + (n : ℝ)) = -1 by ring]
  norm_num

set_option maxHeartbeats 400000 in
private theorem weighted_estimate {n N : ℕ} (hn : 0 < n)
    (c η : ℝ) (hc : 0 < c) (hsmall : 2 * Real.exp (boundaryExponent c η n) ≤ 1 / 2)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (hcover : Covered (n := n) (N := N) c η v θ ω E a)
    (φ f : Fin N → ℝ) (hf : schrodingerMat v θ ω E a N *ᵥ φ = f)
    (y : Fin N) (B : ℝ)
    (hsource : ∀ (s : ℕ) (hs : s + n ≤ N) (G : Matrix (Fin n) (Fin n) ℝ),
      EntryBound c η G → ∀ i : Fin n,
        |(G *ᵥ (f ∘ window hs)) i| * weight c (window hs i) y ≤ B) :
    ∀ z : Fin N, |φ z| * weight c z y ≤ 2 * B := by
  classical
  let w (z : Fin N) := |φ z| * weight c z y
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) w ⟨y, Finset.mem_univ _⟩
  let K := w x
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (weight_pos ..).le
  have hmax (z : Fin N) : w z ≤ K := hx z (Finset.mem_univ z)
  obtain ⟨s, hs, G, _, hG, hnear, he⟩ := hcover x
  have hxx : separation x x < (n : ℝ) / 10 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp [separation, hn']
  obtain ⟨hleft, hright⟩ := hnear x hxx
  let i : Fin n := ⟨(x : ℕ) - s, by omega⟩
  have hi : window hs i = x := by
    apply Fin.ext
    rw [window_val]
    change s + ((x : ℕ) - s) = (x : ℕ)
    omega
  have hnear' : ∀ z : Fin N, separation (window hs i) z < (n : ℝ) / 10 →
      s ≤ (z : ℕ) ∧ (z : ℕ) < s + n := hi.symm ▸ hnear
  have hl := boundary_bound hs c η hc φ i (firstSite hn) y K hK hmax hnear'
    ((s : ℤ) - 1) (by intro z hz hmem; omega) (left_step hn hs) _ (he i (firstSite hn)).le
  have hr := boundary_bound hs c η hc φ i (lastSite hn) y K hK hmax hnear'
    ((s : ℤ) + n) (by intro z hz hmem; omega) (right_step hn hs) _ (he i (lastSite hn)).le
  have hmain := window_solution hn hs v θ ω E a φ f hf G hG i
  have hloc := hsource s hs G he i
  let A := (G *ᵥ (f ∘ window hs)) i
  let L := G i (firstSite hn) * zeroExtend φ ((s : ℤ) - 1)
  let R := G i (lastSite hn) * zeroExtend φ ((s : ℤ) + n)
  have heq : φ (window hs i) = A - L - R := hmain
  have htriangle : |φ (window hs i)| ≤ |A| + |L| + |R| := by
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  have hKbound : K ≤ B + 2 * Real.exp (boundaryExponent c η n) * K := by
    have h := mul_le_mul_of_nonneg_right htriangle (weight_pos c (window hs i) y).le
    rw [add_mul, add_mul] at h
    change |φ (window hs i)| * weight c (window hs i) y ≤ _ at h
    rw [hi] at h hl hr hloc
    change K ≤ _ at h
    change |A| * weight c x y ≤ B at hloc
    change |L| * weight c x y ≤ K * Real.exp (boundaryExponent c η n) at hl
    change |R| * weight c x y ≤ K * Real.exp (boundaryExponent c η n) at hr
    change K ≤ |A| * weight c x y + |L| * weight c x y + |R| * weight c x y at h
    linarith
  have hs' := mul_le_mul_of_nonneg_right hsmall hK
  have hKB : K ≤ 2 * B := by linarith
  exact fun z => (hmax z).trans hKB

private theorem spike_source_bound {n N : ℕ} (c η : ℝ) (hc : 0 < c)
    (y : Fin N) (s : ℕ) (hs : s + n ≤ N)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : EntryBound c η G) (i : Fin n) :
    |(G *ᵥ ((fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ window hs)) i| *
      weight c (window hs i) y ≤ Real.exp η := by
  classical
  by_cases hy : s ≤ (y : ℕ) ∧ (y : ℕ) < s + n
  · let j : Fin n := ⟨(y : ℕ) - s, by omega⟩
    have hj : window hs j = y := by
      apply Fin.ext
      rw [window_val]
      change s + ((y : ℕ) - s) = (y : ℕ)
      omega
    have hcomp : (fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ window hs =
        fun k => if k = j then 1 else 0 := by
      funext k
      have hh : window hs k = y ↔ k = j := by
        rw [← hj]
        simp [Fin.ext_iff, window_val]
      simp only [Function.comp_apply, hh]
    rw [hcomp, mulVec_spike, mul_one, ← hj]
    unfold weight
    rw [separation_window hs]
    calc
      _ ≤ Real.exp (-c * separation i j + η) *
          Real.exp ((c / 2) * separation i j) :=
        mul_le_mul_of_nonneg_right (hG i j).le (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h := mul_nonneg hc.le (separation_nonneg i j)
        linarith
  · have hcomp : (fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ window hs = 0 := by
      funext k
      change (if window hs k = y then (1 : ℝ) else 0) = 0
      apply if_neg
      intro hk
      have hh : s + (k : ℕ) = (y : ℕ) := congrArg Fin.val hk
      apply hy
      omega
    rw [hcomp, Matrix.mulVec_zero, Pi.zero_apply, abs_zero, zero_mul]
    exact (Real.exp_pos _).le

private theorem threshold (c : ℝ) (hc : 0 < c) (η : ℕ → ℝ)
    (hη : Tendsto (fun n : ℕ => η n / (n : ℝ)) atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n ∧
      2 * Real.exp (boundaryExponent c (η n) n) ≤ 1 / 2 := by
  have hevent : ∀ᶠ n : ℕ in atTop, η n / (n : ℝ) < c / 40 :=
    hη.eventually (Iio_mem_nhds (show (0 : ℝ) < c / 40 by positivity))
  obtain ⟨m, hm⟩ := eventually_atTop.1 hevent
  obtain ⟨k, hk⟩ := exists_nat_gt ((c + 4) * 40 / c)
  refine ⟨max 1 (max m k), ?_⟩
  intro n hn
  have hn₁ : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn₁
  have hm' := (div_lt_iff₀ hnreal).mp (hm n (by omega))
  have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
  have hk' := (div_lt_iff₀ hc).mp (hk.trans_le hk_n)
  have hq : boundaryExponent c (η n) n ≤ -4 := by
    unfold boundaryExponent
    nlinarith
  have hexp4 : (4 : ℝ) < Real.exp 4 :=
    lt_trans (by norm_num) (Real.add_one_lt_exp (by norm_num))
  have hsmall : (2 : ℝ) * Real.exp (-4) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨hn₁, (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by norm_num)).trans hsmall⟩

end OMA.Paving299162

open OMA.Paving299162

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  classical
  intro c hc η hη
  obtain ⟨n₀, hn₀⟩ := threshold c hc η hη
  refine ⟨fun n => η n + 1, n₀, ?_, ?_⟩
  · simpa only [add_div, add_zero] using
      hη.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n N hn hN a v θ ω E hcover
  obtain ⟨hnpos, hsmall⟩ := hn₀ n hn
  change Covered (n := n) (N := N) c (η n) v θ ω E a at hcover
  let H := schrodingerMat v θ ω E a N
  let y₀ : Fin N := ⟨0, by omega⟩
  have hker (φ : Fin N → ℝ) (hφ : H *ᵥ φ = 0) : φ = 0 := by
    have h := weighted_estimate hnpos c (η n) hc hsmall v θ ω E a hcover φ 0 hφ y₀ 0 (by
      intro s hs G _ i
      have hzero : (0 : Fin N → ℝ) ∘ window hs = 0 := rfl
      simp [hzero])
    funext z
    have hz : |φ z| * weight c z y₀ ≤ 0 := by simpa using h z
    have hz' : |φ z| ≤ 0 := by
      apply (mul_le_mul_iff_left₀ (weight_pos c z y₀)).mp
      simpa only [zero_mul] using hz
    exact abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _))
  have hi : Function.Injective H.mulVec := by
    intro φ ψ he
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, he, sub_self]
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hi
  let G : Matrix (Fin N) (Fin N) ℝ := ↑u⁻¹
  have hHG : H * G = 1 := by rw [← hu]; exact u.mul_inv
  have hGH : G * H = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨G, hHG, hGH, ?_⟩
  intro x y
  let φ : Fin N → ℝ := fun z => G z y
  let f : Fin N → ℝ := fun z => if z = y then 1 else 0
  have hφ : H *ᵥ φ = f := by
    funext z
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M z y) hHG
    simpa [φ, f, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h
  have hsource : ∀ (s : ℕ) (hs : s + n ≤ N) (G' : Matrix (Fin n) (Fin n) ℝ),
      EntryBound c (η n) G' → ∀ i : Fin n,
        |(G' *ᵥ (f ∘ window hs)) i| * weight c (window hs i) y ≤ Real.exp (η n) :=
    spike_source_bound c (η n) hc y
  have hbound := weighted_estimate hnpos c (η n) hc hsmall v θ ω E a hcover
    φ f hφ y (Real.exp (η n)) hsource x
  have h₂ : (2 : ℝ) < Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact Real.add_one_lt_exp (by norm_num)
  have hs : 2 * Real.exp (η n) < Real.exp (η n + 1) := by
    rw [Real.exp_add]
    simpa only [mul_comm] using mul_lt_mul_of_pos_left h₂ (Real.exp_pos (η n))
  have hfinal : |G x y| * weight c x y < Real.exp (η n + 1) := hbound.trans_lt hs
  have hprod : Real.exp (-(c / 2) * separation x y + (η n + 1)) * weight c x y =
      Real.exp (η n + 1) := by
    rw [weight, ← Real.exp_add]
    congr 1
    ring
  rw [← hprod] at hfinal
  exact (mul_lt_mul_iff_left₀ (weight_pos c x y)).mp hfinal
