import OMAStatements.S_mo_431180
import Mathlib

namespace OMA.S_mo_431180


private def twoSided (i : ℤ) : Bool :=
  if i = 0 ∨ i = -1 then false
  else letter (twoSided (i / 12)) (i % 12).toNat
termination_by i.natAbs
decreasing_by omega

lemma fixed_exists : ∃ w, Fixed w := by
  refine ⟨twoSided, fun i => ?_⟩
  rw [twoSided]
  split
  · rename_i hi
    rcases hi with rfl | rfl <;> rfl
  · rfl

lemma pair_flip {w : ℤ → Bool} (h : Fixed w) (i : ℤ) (hi : i % 2 = 0) :
    w (i+1) = !(w i) := by
  have hf : ∀ r : Fin 12, r.val % 2 = 0 →
      ∀ x : Bool, letter x (r.val+1) = !(letter x r.val) := by decide +kernel
  rw [h (i+1), h i, show (i+1)/12 = i/12 by omega,
    show ((i+1)%12).toNat = (i%12).toNat + 1 by omega]
  exact hf ⟨(i%12).toNat, by omega⟩ (by simp only; omega) _

private lemma in_block {w : ℤ → Bool} (h : Fixed w) (i : ℤ) (r : ℕ) (hr : r < 12) :
    w (12*i + r) = letter (w i) r := by
  rw [h (12*i + r), show (12*i + (r:ℤ))/12 = i by omega,
    show ((12*i + (r:ℤ))%12).toNat = r by omega]

private lemma gap_for_shift {w : ℤ → Bool} (h : Fixed w) (p : ℤ) (hp : p ≠ 0) :
    ∃ n : ℕ, ∀ i : ℤ, ∃ j : ℤ, i ≤ j ∧ j ≤ i + n ∧ w (j+p) ≠ w j := by
  by_cases h0 : p % 12 = 0
  · obtain ⟨n, hn⟩ := gap_for_shift h (p/12) (by omega)
    refine ⟨12*n+14, fun i => ?_⟩
    obtain ⟨j, hj, hu, hd⟩ := hn (i/12 + 1)
    refine ⟨12*j+2, by omega, by omega, ?_⟩
    erw [show 12*j+2+p = 12*(j+p/12)+2 by omega,
      in_block h (j+p/12) 2 (by decide), in_block h j 2 (by decide)]
    exact hd
  refine ⟨160, fun i => ?_⟩
  let b := 12*(i/144+1)
  have hlo : i ≤ 12*b := by unfold b; omega
  have hhi : 12*b+14 ≤ i+160 := by unfold b; omega
  have hb : w b = false := by
    rw [h b, show (b%12).toNat = 0 by unfold b; omega]
    rfl
  by_cases h6 : p % 12 = 6
  · -- A single block can agree across a shift by six. Look into the next block.
    have hb' : w (b+1) = true := by
      rw [pair_flip h b (by unfold b; omega), hb]
      rfl
    let c := b + p/12 + 1
    by_contra! he
    have h8 := he (12*b+8) (by omega) (by omega)
    have h14 := he (12*b+14) (by omega) (by omega)
    erw [show 12*b+8+p = 12*c+2 by unfold c; omega,
      in_block h c 2 (by decide), in_block h b 8 (by decide), hb] at h8
    erw [show 12*b+14+p = 12*c+8 by unfold c; omega,
      show 12*b+14 = 12*(b+1)+2 by omega,
      in_block h c 8 (by decide), in_block h (b+1) 2 (by decide), hb'] at h14
    change w c = true at h8
    rw [h8] at h14
    contradiction
  have conflict : ∀ s : Fin 12, s.val ≠ 0 → s.val ≠ 6 →
      ∃ r : Fin 12, ∀ x : Bool, letter x ((r.val+s.val)%12) ≠ letter false r.val := by
    decide +kernel
  obtain ⟨r,hr⟩ := conflict ⟨(p%12).toNat, by omega⟩ (by simp only; omega) (by simp only; omega)
  refine ⟨12*b+r.val, by omega, by omega, ?_⟩
  rw [h (12*b+r.val+p), in_block h b r.val r.isLt, hb,
    show ((12*b+(r.val:ℤ)+p)%12).toNat = (r.val+(p%12).toNat)%12 by omega]
  exact hr _
termination_by p.natAbs
decreasing_by omega

lemma no_rep {w : ℤ → Bool} (h : Fixed w) : NoRep w :=
  gap_for_shift h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/aist-transcendence-sum-n-over-lucas-2n.R1.lean#L12-L16 (via LTS Wiki)
lemma t_bounds : 0 < t ∧ t < 1 := by
  unfold t
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

lemma c_pos : 0 < c := by
  unfold c
  positivity

namespace GridWave

/-- A pair of opposite slopes gives a tent vanishing at both even endpoints. -/
private noncomputable def wave (w : ℤ → Bool) (x : ℝ) : ℝ :=
  slope (w ⌊x⌋) * (x - ⌊x⌋ - if ⌊x⌋ % 2 = 0 then 0 else 1)

private lemma wave_add (w : ℤ → Bool) (hp : ∀ i : ℤ, i % 2 = 0 → w (i+1) = !(w i))
    (i : ℤ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wave w (i+x) = wave w i + x * slope (w i) := by
  rcases hx.2.eq_or_lt with h | h
  · subst x
    have hf : ⌊(i : ℝ) + 1⌋ = i+1 := by rw [Int.floor_add_one, Int.floor_intCast]
    unfold wave
    rw [hf, Int.floor_intCast, Int.cast_add, Int.cast_one]
    by_cases hi : i % 2 = 0
    · have hi' : (i+1) % 2 ≠ 0 := by omega
      have hs : slope (!(w i)) = -slope (w i) := by cases w i <;> norm_num [slope]
      rw [if_pos hi, if_neg hi', hp i hi, hs]
      ring
    · have hi' : (i+1) % 2 = 0 := by omega
      rw [if_neg hi, if_pos hi']
      ring
  · have hf : ⌊(i : ℝ) + x⌋ = i := Int.floor_eq_iff.mpr
      ⟨by linarith [hx.1], by linarith⟩
    unfold wave
    rw [hf, Int.floor_intCast]
    ring

private lemma wave_dist (w : ℤ → Bool) (hp : ∀ i : ℤ, i % 2 = 0 → w (i+1) = !(w i))
    (x y : ℝ) : dist (wave w x) (wave w y) ≤ dist x y := by
  -- Inside one closed unit interval the wave preserves distance.
  have aff (i : ℤ) (z : ℝ) (hz : z ∈ Set.Icc (i : ℝ) (i+1)) :
      wave w z = wave w i + (z-i) * slope (w i) := by
    have h : z-i ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simpa only [add_sub_cancel] using wave_add w hp i (z-i) h
  have seg (i : ℤ) (u v : ℝ) (hu : u ∈ Set.Icc (i : ℝ) (i+1))
      (hv : v ∈ Set.Icc (i : ℝ) (i+1)) (huv : u ≤ v) :
      dist (wave w u) (wave w v) = v-u := by
    rw [Real.dist_eq, aff i u hu, aff i v hv, add_sub_add_left_eq_sub, ← sub_mul,
      sub_sub_sub_cancel_right, abs_mul, abs_of_nonpos (sub_nonpos.mpr huv)]
    have hs : |slope (w i)| = 1 := by cases w i <;> norm_num [slope]
    rw [hs]
    ring
  -- Insert integer breakpoints between arbitrary real endpoints.
  have ordered (u v : ℝ) (huv : u ≤ v) : dist (wave w u) (wave w v) ≤ dist u v := by
    have hu : u ∈ Set.Icc (⌊u⌋ : ℝ) (⌊u⌋ + 1) :=
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have cross (j : ℤ) (hj : ⌊u⌋ ≤ j) :
        ∀ z ∈ Set.Icc (j : ℝ) (j+1), u ≤ z → dist (wave w u) (wave w z) ≤ z-u := by
      induction j, hj using Int.leInduction with
      | base =>
        intro z hz huz
        exact (seg _ _ _ hu hz huz).le
      | succ j hj ih =>
        intro z hz _
        have hle : u ≤ (↑(j+1 : ℤ) : ℝ) := by
          push_cast
          linarith [hu.2, show (⌊u⌋ : ℝ) ≤ j by exact_mod_cast hj]
        have h₁ := ih (j+1 : ℤ) (by simp) hle
        have h₂ := seg (j+1) _ z (by simp) hz hz.1
        exact (dist_triangle _ (wave w (j+1 : ℤ)) _).trans (by linarith)
    rw [Real.dist_eq u v, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact cross ⌊v⌋ (Int.floor_mono huv) v ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩ huv
  rcases le_total x y with h | h
  · exact ordered x y h
  · rw [dist_comm, dist_comm x y]
    exact ordered y x h

open scoped NNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-292690.lean#L342-L371 (via LTS Wiki)
private theorem perturbation_bijective {F : P2 → P2} {K : ℝ≥0}
    (hF : LipschitzWith K F) (t : ℝ≥0) (ht : t * K < 1) :
    Function.Bijective (fun x => x + (t : ℝ) • F x) := by
  have hdist (x y : P2) :
      ‖(t : ℝ) • (F x - F y)‖ ≤ (t * K : ℝ≥0) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hF.dist_le_mul x y) t.coe_nonneg
  have hlt : (↑(t*K) : ℝ) < 1 := by exact_mod_cast ht
  constructor
  · intro x y h
    by_contra hxy
    have hsub : x - y = -((t : ℝ) • (F x - F y)) := by
      rw [smul_sub]
      linear_combination h
    have hne : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hb := hdist x y
    rw [← norm_neg, ← hsub] at hb
    nlinarith
  · intro p
    let T := fun x => p - (t : ℝ) • F x
    have hT : ContractingWith (t * K) T := by
      refine ⟨ht, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(p - (t : ℝ) • F x) - (p - (t : ℝ) • F y)‖ ≤ _
      rw [show (p - (t : ℝ) • F x) - (p - (t : ℝ) • F y) =
        -((t : ℝ) • (F x - F y)) by module, norm_neg]
      exact hdist x y
    let x := hT.fixedPoint T
    have hx : p - (t : ℝ) • F x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, by linear_combination -hx⟩

end GridWave

open GridWave in
lemma realize (w : ℤ → Bool) (hp : ∀ i : ℤ, i % 2 = 0 → w (i+1) = !(w i)) :
    ∃ F, Realizes w F := by
  let g : P2 → P2 := fun z => (-wave w z.2, wave w z.1)
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    simp only [g, dist_neg_neg]
    exact max_le ((wave_dist w hp _ _).trans (le_max_right _ _))
      ((wave_dist w hp _ _).trans (le_max_left _ _))
  refine ⟨fun z => c • (z + t • g z), ?_, ?_⟩
  · let r : NNReal := ⟨t, t_bounds.1.le⟩
    have hr : r < 1 := t_bounds.2
    have ht : Function.Bijective (fun z : P2 => z + t • g z) :=
      perturbation_bijective hg r (by rw [mul_one]; exact hr)
    exact (LinearEquiv.smulOfNeZero ℝ P2 c c_pos.ne').bijective.comp ht
  · intro i j x y hx hy
    apply Prod.ext <;>
      simp [g, axis, rise, wave_add w hp i x hx, wave_add w hp j y hy] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a259724.lean#L25-L27 (via LTS Wiki)
private lemma sqrt2_mul_sqrt3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma shapes : Shapes := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : c ^ 2 = (2 + Real.sqrt 3) / 4 := by
    unfold c
    rw [← sqrt2_mul_sqrt3, ← mul_add_one, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linear_combination h3 / 8
  have h4 : c ^ 2 * t = 1 / 4 := by
    rw [h2, t]
    linear_combination -h3 / 4
  have hnorm : c ^ 2 + (c * t) ^ 2 = 1 := by
    have h : c ^ 2 + 1/4 * t = 1 := by rw [h2, t]; ring
    linear_combination h + t * h4
  have hp : 0 < c*t := mul_pos c_pos t_bounds.1
  have hl : c*t < c := mul_lt_of_lt_one_right c_pos t_bounds.2
  have hd : (c*t)^2 < c^2 := by nlinarith
  intro x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases x <;> norm_num [sqLen, axis, slope] <;> linarith only [hnorm]
  · cases y <;> norm_num [sqLen, rise, slope] <;> linarith only [hnorm]
  · cases x <;> cases y <;> norm_num [axis, rise, slope] <;> linarith only [hd, hnorm]
  · cases x <;> cases y <;> norm_num [axis, rise, slope] <;> linarith only [h4]
  · intro hxy
    constructor
    · cases x <;> cases y <;> try contradiction
      all_goals
        norm_num [sqLen, diag, axis, rise, slope]
        linear_combination 2 * hnorm - 4 * h4
    · intro b
      have hne : (diag x y).1 ≠ c ∧ (diag x y).2 ≠ c ∧
          (-diag x y).1 ≠ c ∧ (-diag x y).2 ≠ c := by
        cases x <;> cases y <;> try contradiction
        all_goals
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;>
            norm_num [diag, axis, rise, slope, c_pos.ne', t_bounds.1.ne'] at he <;>
            linarith only [he, hp, hl]
      exact ⟨fun h => hne.1 (congrArg Prod.fst h), fun h => hne.2.1 (congrArg Prod.snd h),
        fun h => hne.2.2.1 (congrArg Prod.fst h), fun h => hne.2.2.2 (congrArg Prod.snd h)⟩


private lemma choose_piece (tri x y : Bool) (u v : ℝ) : ∃ h, piece tri x y h u v := by
  by_cases split : tri = true ∧ x ≠ y
  · simp only [piece, if_pos split]
    cases x
    · rcases le_total u v with hu | hv
      · exact ⟨false, hu⟩
      · exact ⟨true, hv⟩
    · rcases le_total (u+v) 1 with hu | hv
      · exact ⟨false, hu⟩
      · exact ⟨true, hv⟩
  · exact ⟨false, by simp only [piece, if_neg split]⟩

private lemma strict_unique {tri x y h h' : Bool} {u v : ℝ}
    (a : strictPiece tri x y h u v) (b : strictPiece tri x y h' u v) : h = h' := by
  by_cases split : tri = true ∧ x ≠ y
  · simp only [strictPiece, if_pos split] at a b
    cases x <;> cases h <;> cases h' <;> first | rfl | exact (lt_asymm a b).elim
  · simp only [strictPiece, if_neg split] at a b
    exact a.trans b.symm

private lemma cell_unique {i i' : ℤ} {u u' : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hu' : u' ∈ Set.Ioo (0:ℝ) 1) (he : i + u = i' + u') : i = i' ∧ u = u' := by
  have hi : ⌊(i : ℝ) + u⌋ = i := Int.floor_eq_iff.mpr
    ⟨le_add_of_nonneg_right hu.1.le, add_lt_add_right hu.2 _⟩
  have hi' : ⌊(i' : ℝ) + u'⌋ = i' := Int.floor_eq_iff.mpr
    ⟨le_add_of_nonneg_right hu'.1.le, add_lt_add_right hu'.2 _⟩
  rw [he, hi'] at hi
  subst i'
  exact ⟨rfl, add_left_cancel he⟩

lemma covers {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F) (tri : Bool) :
    Tiling tri w F := by
  constructor
  · intro z
    obtain ⟨⟨x,y⟩, rfl⟩ := hr.1.2 z
    obtain ⟨h, hp⟩ := choose_piece tri (w ⌊x⌋) (w ⌊y⌋) (Int.fract x) (Int.fract y)
    refine ⟨⌊x⌋, ⌊y⌋, h, Int.fract x, Int.fract y, ?_, ?_⟩
    · exact ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, hp⟩
    · rw [Int.floor_add_fract, Int.floor_add_fract]
  · rintro z i j h i' j' h' ⟨u,v,ha,rfl⟩ ⟨u',v',hb,he⟩
    simp only [if_true] at ha hb
    obtain ⟨hx,hy⟩ := Prod.mk.inj (hr.1.1 he)
    obtain ⟨rfl,rfl⟩ := cell_unique ha.1 hb.1 hx
    obtain ⟨rfl,rfl⟩ := cell_unique ha.2.1 hb.2.1 hy
    exact ⟨rfl,rfl,strict_unique ha.2.2 hb.2.2⟩

private noncomputable def skNode (F : P2 → P2) (i j : ℤ) : P2 := F (i,j)

private lemma skEast {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F) (i j : ℤ) :
    skNode F (i+1) j = skNode F i j + axis (w i) := by
  simpa [skNode] using hr.2 i j 1 0 (by simp) (by simp)

private lemma skNorth {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F) (i j : ℤ) :
    skNode F i (j+1) = skNode F i j + rise (w j) := by
  simpa [skNode] using hr.2 i j 0 1 (by simp) (by simp)

private lemma skDisp {x y a b v : P2} (h : y = x + v) (he : y + b = x + a + v) :
    b = a := by
  rw [h, add_right_comm x a v] at he
  exact add_left_cancel he

private lemma skLabel {a b : Bool} (h : c*t*slope a = c*t*slope b) : a = b := by
  have hl := mul_left_cancel₀ (mul_pos c_pos t_bounds.1).ne' h
  cases a <;> cases b <;> first | rfl | norm_num [slope] at hl

/-- One extra line of vertices lets us read every letter of the mismatch window. -/
lemma shiftFree {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F) (hn : NoRep w) :
    ShiftFree F := by
  intro p q h
  rcases h with hp | hq
  · obtain ⟨n, hn'⟩ := hn p hp
    refine ⟨n+1, ?_⟩
    intro i j v e
    obtain ⟨k, hi, hk, hne⟩ := hn' i
    let x := (k-i).toNat
    have h₀ : skNode F (k+p) (j+q) = skNode F k j + v := by
      simpa only [skNode, Nat.cast_zero, add_zero, show i+p+(x:ℤ) = k+p by omega,
        show i+(x:ℤ) = k by omega] using e x 0 (by omega) (by omega)
    have h₁ : skNode F (k+p+1) (j+q) = skNode F (k+1) j + v := by
      simpa only [skNode, Nat.cast_zero, add_zero,
        show i+p+((x+1:ℕ):ℤ) = k+p+1 by omega, show i+((x+1:ℕ):ℤ) = k+1 by omega]
        using e (x+1) 0 (by omega) (by omega)
    rw [skEast hr, skEast hr] at h₁
    exact hne (skLabel (congrArg Prod.snd (skDisp h₀ h₁)))
  · obtain ⟨n, hn'⟩ := hn q hq
    refine ⟨n+1, ?_⟩
    intro i j v e
    obtain ⟨k, hj, hk, hne⟩ := hn' j
    let y := (k-j).toNat
    have h₀ : skNode F (i+p) (k+q) = skNode F i k + v := by
      simpa only [skNode, Nat.cast_zero, add_zero, show j+q+(y:ℤ) = k+q by omega,
        show j+(y:ℤ) = k by omega] using e 0 y (by omega) (by omega)
    have h₁ : skNode F (i+p) (k+q+1) = skNode F i (k+1) + v := by
      simpa only [skNode, Nat.cast_zero, add_zero,
        show j+q+((y+1:ℕ):ℤ) = k+q+1 by omega, show j+((y+1:ℕ):ℤ) = k+1 by omega]
        using e 0 (y+1) (by omega) (by omega)
    rw [skNorth hr, skNorth hr] at h₁
    exact hne (skLabel (neg_injective (congrArg Prod.fst (skDisp h₀ h₁))))

private lemma skDistinct (a b : Bool) : axis a ≠ rise b := by
  intro h
  have he : c*t*slope a = c := congrArg Prod.snd h
  have hp := mul_pos c_pos t_bounds.1
  have hl := mul_lt_mul_of_pos_left t_bounds.2 c_pos
  cases a <;> simp [slope] at he <;> linarith

private lemma skDest {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F)
    {i j : ℤ} {z : P2} (h : Skeleton F (skNode F i j) z) :
    z = skNode F (i+1) j ∨ z = skNode F i (j+1) := by
  obtain ⟨p,q,hs,ht⟩ := h
  have hq : i = p ∧ j = q := by simpa using hr.1.1 hs
  obtain ⟨rfl,rfl⟩ := hq
  exact ht

private lemma skStep {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F)
    {v : P2} (hv : ∀ z u, Skeleton F z u → Skeleton F (z+v) (u+v))
    {i j p q : ℤ} (h : skNode F p q = skNode F i j + v) :
    skNode F (p+1) q = skNode F (i+1) j + v ∧
    skNode F p (q+1) = skNode F i (j+1) + v := by
  constructor
  · have he := hv (skNode F i j) (skNode F (i+1) j) ⟨i,j,rfl,Or.inl rfl⟩
    rw [← h] at he
    rcases skDest hr he with e | e
    · exact e.symm
    rw [skEast hr, skNorth hr] at e
    exact (skDistinct _ _ (skDisp h e.symm).symm).elim
  · have he := hv (skNode F i j) (skNode F i (j+1)) ⟨i,j,rfl,Or.inr rfl⟩
    rw [← h] at he
    rcases skDest hr he with e | e
    · rw [skNorth hr, skEast hr] at e
      exact (skDistinct _ _ (skDisp h e.symm)).elim
    exact e.symm

/-- Edge types can be distinguished by their directions. A translation preserving
edges must therefore carry the full positive quadrant along by one index shift. -/
lemma noTranslation {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F)
    (hn : ShiftFree F) : NoTranslation F := by
  intro v hv
  obtain ⟨p,q,ho,_⟩ :=
    hv (skNode F 0 0) (skNode F 1 0) ⟨0,0,rfl,Or.inl rfl⟩
  have h₀ : skNode F p q = skNode F 0 0 + v := ho.symm
  by_cases h : p = 0 ∧ q = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact add_left_cancel (h₀.symm.trans (add_zero _).symm)
  have H (x y : ℕ) :
      skNode F (p+x) (q+y) = skNode F x y + v := by
    induction y with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      induction x with
      | zero => simpa using h₀
      | succ x ih => simpa only [Nat.cast_succ, ← add_assoc] using (skStep hr hv ih).1
    | succ y ih => simpa only [Nat.cast_succ, ← add_assoc] using (skStep hr hv ih).2
  obtain ⟨n, bad⟩ := hn p q (by omega)
  refine False.elim (bad 0 0 v ?_)
  intro x y _ _
  simpa only [skNode, zero_add] using H x y

/-- The longitudinal coordinate of each vertex, measured from the origin,
has integral coefficients with respect to c and c*t. -/
private lemma skRecord (g : ℤ → ℤ → ℝ)
    (hx : ∀ i j, g (i+1) j = g i j + c)
    (hy : ∀ i j, ∃ r : ℤ, g i (j+1) = g i j + c*t*r)
    (i j : ℤ) : ∃ r : ℤ, g i j = g 0 0 + c*i + c*t*r := by
  induction j using Int.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, mul_zero, add_zero]
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [hx, ih, Int.cast_add, Int.cast_one]
      ring
    | pred i ih =>
      have h := hx (-(i:ℤ)-1) 0
      rw [sub_add_cancel, ih] at h
      push_cast at h ⊢
      linarith
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := hy i j
    refine ⟨r+s, ?_⟩
    rw [hs, hr, Int.cast_add]
    ring
  | pred j ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := hy i (-(j:ℤ)-1)
    refine ⟨r-s, ?_⟩
    rw [sub_add_cancel, hr] at hs
    rw [Int.cast_sub]
    linarith

private lemma skCoordShift {g : ℤ → ℤ → ℝ}
    (hg : ∀ i j : ℤ, ∃ r : ℤ, g i j = g 0 0 + c*i + c*t*r)
    {p q i j k l : ℤ} {v : ℝ}
    (h₀ : g p q = g 0 0 + v) (h₁ : g k l = g i j + v) :
    k = p + i := by
  obtain ⟨r, hr⟩ := hg p q
  obtain ⟨s, hs⟩ := hg i j
  obtain ⟨u, hu⟩ := hg k l
  have h : ((r+s-u : ℤ) : ℝ) * t = ((k-(p+i) : ℤ) : ℝ) := by
    apply mul_left_cancel₀ c_pos.ne'
    push_cast
    linarith
  have ht : Irrational t := by
    simpa [t] using ((Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)).intCast_sub 2)
  by_cases hz : r+s-u = 0
  · rw [hz, Int.cast_zero, zero_mul] at h
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp h.symm)
  exact ((ht.intCast_mul hz).ne_int _ h).elim

/-- Even the vertex set by itself admits no nonzero translation into itself.
The irrationality of t recovers both integer coordinates of a displacement. -/
lemma vertexFree {w : ℤ → Bool} {F : P2 → P2} (hr : Realizes w F)
    (hn : ShiftFree F) : VertexFree F := by
  let X (i j : ℤ) := (skNode F i j).1
  let Y (j i : ℤ) := (skNode F i j).2
  have hx := skRecord X (by intro i j; unfold X; rw [skEast hr]; rfl) (by
    intro i j
    refine ⟨if w j then -1 else 1, ?_⟩
    unfold X
    rw [skNorth hr]
    cases w j <;> simp [rise, slope])
  have hy := skRecord Y (by intro j i; unfold Y; rw [skNorth hr]; rfl) (by
    intro j i
    refine ⟨if w i then 1 else -1, ?_⟩
    unfold Y
    rw [skEast hr]
    cases w i <;> simp [axis, slope])
  intro v hv
  obtain ⟨p, q, hp⟩ := hv 0 0
  by_cases hz : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := hz
    exact add_left_cancel (hp.trans (add_zero _).symm)
  obtain ⟨n, bad⟩ := hn p q (by omega)
  refine False.elim (bad 0 0 v ?_)
  intro i j _ _
  obtain ⟨k, l, hk⟩ := hv i j
  have h₁ : k = p + i := skCoordShift hx (q := q) (j := j) (l := l) (v := v.1)
    (congrArg Prod.fst hp.symm) (congrArg Prod.fst hk.symm)
  have h₂ : l = q + j := skCoordShift hy (q := p) (j := i) (l := k) (v := v.2)
    (congrArg Prod.snd hp.symm) (congrArg Prod.snd hk.symm)
  simpa only [h₁, h₂, zero_add] using hk.symm


private lemma block_count (tri six x y : Bool) (m : Mark) :
    (∑ r ∈ Finset.range 12, ∑ s ∈ Finset.range 12,
      (paint tri six (letter x r) (letter y s) r).count m) = quota tri six m := by
  have h : ∀ t z u v a b c : Bool,
      (∑ r ∈ Finset.range 12, ∑ s ∈ Finset.range 12,
        (paint t z (letter u r) (letter v s) r).count (a,b,c)) =
        quota t z (a,b,c) := by decide +kernel
  exact h tri six x y m.1 m.2.1 m.2.2

lemma balanced {w : ℤ → Bool} (hw : Fixed w) (tri six : Bool) : Balanced tri six w := by
  refine ⟨by cases six <;> decide +kernel, ?_⟩
  intro i j m
  refine Eq.trans ?_ (block_count tri six (w i) (w j) m)
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  rw [in_block hw i r (Finset.mem_range.mp hr), in_block hw j s (Finset.mem_range.mp hs)]

-- Finite substitution certificates use the same kernel check as the Spectre tile calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a400814.lean#L412-L418 (via LTS Wiki)
lemma half_turn : HalfTurn := by unfold HalfTurn; decide +kernel

private lemma both_pieces (tri x y h : Bool) (hp : available tri x y h) :
    ∃ r s : ℤ, 0 ≤ r ∧ r < 12 ∧ 0 ≤ s ∧ s < 12 ∧ owner tri x y r s = h := by
  have cert : ∀ a b d f : Bool, (f = false ∨ a = true ∧ b ≠ d) →
      ∃ i j : Fin 12, owner a b d i.val j.val = f := by decide +kernel
  obtain ⟨r,s,e⟩ := cert tri x y h hp
  exact ⟨r.val,s.val,by omega,by omega,by omega,by omega,e⟩

private def center (r : ℤ) (n : ℕ) : ℤ := (12*r+6)*12^n

private lemma scale_center (r : ℤ) (n : ℕ) :
    center r (n+1) = 12 * center r n := by
  unfold center
  rw [pow_succ]
  ring

private lemma read_center {w : ℤ → Bool} (hw : Fixed w) (b : Bool) (r : ℤ)
    (n : ℕ) (k : ℤ) (hl : -(12^n : ℤ) ≤ k) (hu : k < 12^n) :
    readBit (n+2) b (center r n + k) = w k := by
  induction n generalizing k with
  | zero =>
    norm_num at hl hu
    rw [readBit, hw k]
    rcases show k = -1 ∨ k = 0 by omega with rfl|rfl
    · rw [show (center r 0 + -1)%12 = 5 by simp [center]; omega]
      rfl
    · rw [show (center r 0 + 0)%12 = 6 by simp [center]]
      rfl
  | succ n ih =>
    rw [pow_succ] at hl hu
    rw [readBit, hw k, scale_center,
      show (12 * center r n + k) / 12 = center r n + k/12 by omega,
      show (12 * center r n + k) % 12 = k%12 by omega,
      ih (k/12) (by omega) (by omega)]

private lemma center_owner {r : ℤ} (hr : 0 ≤ r) (hr' : r < 12)
    (n : ℕ) (k : ℤ) (hl : -(12^n : ℤ) ≤ k) (hu : k < 12^n) :
    0 ≤ center r n + k ∧ center r n + k < 12^(n+1+1) ∧
    (center r n + k) / 12^(n+1) = r := by
  have pos : 0 < (12:ℤ)^n := by positivity
  have base : 0 < (12:ℤ)^(n+1) := by positivity
  have shift : center r n = r * 12^(n+1) + 6 * 12^n := by
    unfold center
    rw [pow_succ]
    ring
  have bot := mul_nonneg hr base.le
  have high := mul_le_mul_of_nonneg_right (show r+1 ≤ 12 by omega) base.le
  have more : 12^(n+1+1) = 12 * (12:ℤ)^(n+1) := pow_succ' _ _
  have extra : 6 * (12:ℤ)^n + k < 12^(n+1) := by rw [pow_succ]; omega
  rw [add_mul, one_mul] at high
  refine ⟨by omega,by omega,?_⟩
  apply le_antisymm
  · apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul base, add_mul, one_mul]
    omega
  · rw [Int.le_ediv_iff_mul_le base]
    omega

lemma generates {w : ℤ → Bool} (hw : Fixed w) (tri six : Bool) : Generates tri six w := by
  intro x y h hav N
  obtain ⟨r,s,hr,hr',hs,hs',eq⟩ := both_pieces _ _ _ _ hav
  let n := N+1
  have big : (N:ℤ) < 12^n := by
    have a := Nat.lt_two_pow_self (n := N)
    have c1 : 2^N ≤ (12:ℕ)^N := Nat.pow_le_pow_left (by decide) N
    have c2 : N < (12:ℕ)^n := by unfold n; rw [pow_succ]; omega
    exact_mod_cast c2
  refine ⟨n+1,center r n,center s n,?_⟩
  intro i j hi hi' hj hj'
  obtain ⟨bi,ei,ri⟩ := center_owner hr hr' n i (by omega) (by omega)
  obtain ⟨bj,ej,sj⟩ := center_owner hs hs' n j (by omega) (by omega)
  have xi := read_center hw x r n i (by omega) (by omega)
  have yj := read_center hw y s n j (by omega) (by omega)
  refine ⟨⟨bi,ei,bj,ej,by rw [ri,sj,eq]⟩,xi,yj,?_⟩
  have res : (center r n + i)%12 = i%12 := by unfold n; rw [scale_center]; omega
  rw [res,xi,yj]

end OMA.S_mo_431180

open OMA.S_mo_431180

theorem OMA.solution : type_of% @OMA.S_mo_431180.main := by
  obtain ⟨w,hw⟩ := fixed_exists
  obtain ⟨F,hr⟩ := realize w (pair_flip hw)
  have hn := no_rep hw
  have hs := shiftFree hr hn
  exact ⟨shapes,half_turn,w,F,hw,hn,hr,hs,noTranslation hr hs,vertexFree hr hs,
    fun tri => ⟨covers hr tri, fun six => ⟨generates hw tri six,balanced hw tri six⟩⟩⟩

