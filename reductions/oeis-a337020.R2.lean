import OMAStatements.S_oeis_a337020

-- Reduction oeis-a337020.R2 of A337020: Maximum number of circles with unit area that can be packed into a square with an area of n.
-- Credit: @nixhound

namespace OMA.R_oeis_a337020_R2

open OMA.S_oeis_a337020

/-- Inner certificates place the centers at lattice points in units of one m-th of a radius. -/
def H1 : Prop :=
  ∀ n : ℕ, 40 ≤ n → n ≤ 70 →
    ∃ m B : ℕ, 0 < m ∧ 1000000*(B+2*m)^2 ≤ 3141592*n*m^2 ∧
      ∃ g : Fin (vals.getD (n-40) 0) → Fin (B+1) × Fin (B+1),
        ∀ i j, i ≠ j → (2*(m:ℤ))^2 ≤
          (((g i).1.val:ℤ)-(g j).1.val)^2 + (((g i).2.val:ℤ)-(g j).2.val)^2

/-- Outer certificates exclude an additional center even after allowing both centers to
move anywhere within their grid cells. For fixed mesh and box the search is finite. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 ≤ n → n ≤ 70 →
    ∃ m B : ℕ, 0 < m ∧ 3141593*n*m^2 < 1000000*(B+1+2*m)^2 ∧
      ∀ g : Fin (vals.getD (n-40) 0 + 1) → Fin (B+1) × Fin (B+1),
        ∃ i j, i ≠ j ∧
          (|((g i).1.val:ℤ)-(g j).1.val|+1)^2 +
          (|((g i).2.val:ℤ)-(g j).2.val|+1)^2 ≤ (2*(m:ℤ))^2

theorem floorGap (u v : ℝ) :
    (u-v)^2 < ((|(⌊u⌋:ℝ)-(⌊v⌋:ℝ)|)+1)^2 := by
  have h : |u-v| < |(⌊u⌋:ℝ)-(⌊v⌋:ℝ)|+1 := by
    rw [abs_lt]
    constructor
    · linarith [Int.lt_floor_add_one v, Int.floor_le u,
                neg_le_abs ((⌊u⌋:ℝ)-(⌊v⌋:ℝ))]
    · linarith [Int.lt_floor_add_one u, Int.floor_le v,
                le_abs_self ((⌊u⌋:ℝ)-(⌊v⌋:ℝ))]
  nlinarith [sq_abs (u-v), mul_pos (sub_pos.mpr h) (by positivity : 0 < |(⌊u⌋:ℝ)-(⌊v⌋:ℝ)|+1+|u-v|)]

theorem gridNecessary {n k : ℕ} (p : Packable n k) (s : ℝ) (hs : 0 < s) :
    ∃ g : Fin k → ℤ × ℤ,
      (∀ i, 0 ≤ (g i).1 ∧ (g i).1 ≤ ⌊s*(Real.sqrt n-2*radius)⌋ ∧
            0 ≤ (g i).2 ∧ (g i).2 ≤ ⌊s*(Real.sqrt n-2*radius)⌋) ∧
      ∀ i j, i ≠ j → (s*(2*radius))^2 <
        (|((g i).1:ℝ) - ((g j).1:ℝ)|+1)^2 + (|((g i).2:ℝ) - ((g j).2:ℝ)|+1)^2 := by
  obtain ⟨f, walls, sep⟩ := p
  let cell := fun t : ℝ => ⌊s*(t-radius)⌋
  refine ⟨fun i => (cell (f i).1, cell (f i).2), ?_, ?_⟩
  · have bound (t : ℝ) (l : radius ≤ t) (u : t ≤ Real.sqrt n - radius) :
        0 ≤ cell t ∧ cell t ≤ ⌊s*(Real.sqrt n-2*radius)⌋ :=
      ⟨Int.floor_nonneg.mpr (mul_nonneg hs.le (sub_nonneg.mpr l)),
       Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hs.le)⟩
    intro i
    obtain ⟨a,b,c,d⟩ := walls i
    exact ⟨(bound _ a b).1,(bound _ a b).2,(bound _ c d).1,(bound _ c d).2⟩
  · intro i j hij
    dsimp [cell]
    have h := mul_le_mul_of_nonneg_left (sep i j hij) (sq_nonneg s)
    linarith only [h, floorGap (s*((f i).1-radius)) (s*((f j).1-radius)),
                       floorGap (s*((f i).2-radius)) (s*((f j).2-radius))]
theorem scaleFacts (n m : ℕ) (hm : 0 < m) :
    let s := (m:ℝ) * Real.sqrt Real.pi
    0 < s ∧ s * radius = m ∧ (s * Real.sqrt n)^2 = Real.pi * n * m^2 := by
  dsimp only
  have hp := Real.sqrt_pos.2 Real.pi_pos
  refine ⟨by positivity, ?_, ?_⟩
  · unfold radius
    field_simp
  · rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

theorem inner {n : ℕ} (hn : 40 ≤ n) (hu : n ≤ 70) (h : H1) :
    Packable n (vals.getD (n-40) 0) := by
  obtain ⟨m,B,hm,hbox,g,hg⟩ := h n hn hu
  let s := (m:ℝ) * Real.sqrt Real.pi
  obtain ⟨hs,hr,hw⟩ := scaleFacts n m hm
  change 0 < s at hs
  change s*radius = m at hr
  change (s*Real.sqrt n)^2 = _ at hw
  have hb : (B:ℝ)+2*m ≤ s*Real.sqrt n := by
    have hc : (1000000:ℝ)*(B+2*(m:ℝ))^2 ≤ 3141592*n*(m:ℝ)^2 := by exact_mod_cast hbox
    have hp := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (by positivity : 0 ≤ (n:ℝ)*m^2)
    nlinarith [show 0 ≤ s*Real.sqrt n by positivity]
  let pos := fun z : Fin (B+1) => radius + z.val/s
  have wall (z : Fin (B+1)) : radius ≤ pos z ∧ pos z ≤ Real.sqrt n - radius := by
    have hz : (z.val:ℝ) ≤ B := by exact_mod_cast (show z.val ≤ B by omega)
    dsimp [pos]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hs]
      linarith
  refine ⟨fun i => (pos (g i).1, pos (g i).2), fun i =>
    ⟨(wall _).1,(wall _).2,(wall _).1,(wall _).2⟩, ?_⟩
  intro i j hij
  have d : (2*(m:ℝ))^2 ≤
      (((g i).1.val:ℝ)-(g j).1.val)^2 + (((g i).2.val:ℝ)-(g j).2.val)^2 := by
    exact_mod_cast hg i j hij
  dsimp [pos]
  rw [← hr] at d
  field_simp [hs.ne']
  nlinarith only [d]

theorem outer {n : ℕ} (hn : 40 ≤ n) (hu : n ≤ 70) (h : H2) :
    ¬ Packable n (vals.getD (n-40) 0 + 1) := by
  intro p
  obtain ⟨m,B,hm,hbox,block⟩ := h n hn hu
  let s := (m:ℝ) * Real.sqrt Real.pi
  obtain ⟨hs,hr,hw⟩ := scaleFacts n m hm
  change 0 < s at hs
  change s*radius = m at hr
  change (s*Real.sqrt n)^2 = _ at hw
  have hb : ⌊s*(Real.sqrt n-2*radius)⌋ ≤ (B:ℤ) := by
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    have hc : 3141593*(n:ℝ)*(m:ℝ)^2 < 1000000*((B:ℝ)+1+2*m)^2 := by exact_mod_cast hbox
    have hp := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (by positivity : 0 ≤ (n:ℝ)*m^2)
    have hlt : s*Real.sqrt n < (B:ℝ)+1+2*m := by nlinarith [show 0 ≤ (B:ℝ)+1+2*m by positivity]
    linarith
  obtain ⟨g,bounds,gap⟩ := gridNecessary p s hs
  let idx (z : ℤ) (hz : z ≤ B) : Fin (B+1) := ⟨z.toNat, by omega⟩
  obtain ⟨i,j,hij,close⟩ := block (fun i =>
    (idx (g i).1 ((bounds i).2.1.trans hb), idx (g i).2 ((bounds i).2.2.2.trans hb)))
  dsimp [idx] at close
  push_cast [Int.toNat_of_nonneg (bounds i).1, Int.toNat_of_nonneg (bounds j).1,
    Int.toNat_of_nonneg (bounds i).2.2.1, Int.toNat_of_nonneg (bounds j).2.2.1] at close
  have far := gap i j hij
  rw [show s*(2*radius)=2*m by linarith] at far
  exact (not_lt_of_ge (by exact_mod_cast close)) far

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337020.main := by
  intro lo hi n hn hu
  apply IsGreatest.csSup_eq
  refine ⟨inner hn hu lo, ?_⟩
  intro j hj
  by_contra! h
  obtain ⟨f,walls,sep⟩ := hj
  let e : Fin (vals.getD (n-40) 0 + 1) → Fin j := fun i => ⟨i.val, by omega⟩
  apply outer hn hu hi
  refine ⟨fun i => f (e i), fun i => walls (e i), fun i t hit => sep _ _ ?_⟩
  intro he
  exact hit (Fin.ext (congrArg (fun z : Fin j => z.val) he))

end OMA.R_oeis_a337020_R2
