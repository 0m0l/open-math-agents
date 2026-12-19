import OMAStatements.S_oeis_a295344

-- Credit: @nixhound
namespace OMA.R_oeis_a295344_R2
open OMA.S_oeis_a295344

/-- Stability of the smallest enclosing disk for a finite set of lattice sites.
A supporting pair or triple gives a rational squared radius with denominator
bounded by the square of twice the area determinant. -/
def H1 : Prop := ∀ n : ℕ, ∀ S : Finset (ℤ × ℤ), ∀ cx cy : ℝ,
  (∀ p ∈ S, ((p.1:ℝ)-cx)^2 + ((p.2:ℝ)-cy)^2 ≤
    (n:ℝ)^2 + 1/(128*((n:ℝ)+1)^4)) →
  ∃ x y : ℝ, ∀ p ∈ S, ((p.1:ℝ)-x)^2 + ((p.2:ℝ)-y)^2 ≤ (n:ℝ)^2

/-- An arithmetic question on a finite grid. A cell counts each site whose
distance from that cell is at most the given radius. -/
def H2 : Prop :=
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
  let tile (n D : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      intervalGap D i p.1 ^ 2 + intervalGap D j p.2 ^ 2 ≤ ((D:ℤ)*n)^2
  Set.Infinite {n : ℕ |
    let D := 1024*(n+1)^5
    4 ∣ (Finset.range D).sup (fun i => (Finset.range D).sup fun j => (tile n D i j).card)}

lemma cell_axis {n D : ℕ} (hD : 0 < D) (x : ℤ) (c : ℝ)
    (hx : ((x:ℝ)-c)^2 ≤ (n:ℝ)^2) :
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
    let k := ⌊c⌋
    let a := ⌊(D:ℝ)*(c-k)⌋
    0 ≤ a ∧ a < D ∧ x-k ∈ Finset.Icc (-(n:ℤ)) (n+1) ∧
      (intervalGap D a (x-k) : ℝ)^2 ≤ ((D:ℝ)*((x:ℝ)-c))^2 := by
  intro intervalGap
  dsimp only
  let k := ⌊c⌋
  let a := ⌊(D:ℝ)*(c-k)⌋
  change 0 ≤ a ∧ a < D ∧ x-k ∈ _ ∧ _
  have hk : (k:ℝ) ≤ c := Int.floor_le _
  have hk' : c < (k:ℝ)+1 := Int.lt_floor_add_one _
  have ha : (a:ℝ) ≤ (D:ℝ)*(c-k) := Int.floor_le _
  have ha' : (D:ℝ)*(c-k) < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  have hh : 0 ≤ (D:ℝ)*(c-k) := mul_nonneg hp.le (sub_nonneg.mpr hk)
  have hh' : (D:ℝ)*(c-k) < D := by nlinarith [mul_pos hp (show 0<(k:ℝ)+1-c by linarith)]
  refine ⟨Int.floor_nonneg.mpr hh, Int.floor_lt.mpr (by simpa using hh'), ?_, ?_⟩
  · have hn : (0:ℝ) ≤ n := by positivity
    have hl : -(n:ℝ) ≤ (x:ℝ)-c := by nlinarith [sq_nonneg ((x:ℝ)-c+n),sq_abs ((x:ℝ)-c), abs_nonneg ((x:ℝ)-c),neg_abs_le ((x:ℝ)-c)]
    have hu : (x:ℝ)-c ≤ n := by nlinarith [sq_abs ((x:ℝ)-c),abs_nonneg ((x:ℝ)-c),le_abs_self ((x:ℝ)-c)]
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show -(n:ℝ) ≤ (x:ℝ)-(k:ℝ) by linarith)
    · exact_mod_cast (show (x:ℝ)-(k:ℝ) ≤ (n:ℝ)+1 by linarith)
  · let z := (D:ℝ)*((x:ℝ)-c)
    have hgap : (intervalGap D a (x-k):ℝ) ≤ |z| := by
      unfold intervalGap
      push_cast
      apply max_le (abs_nonneg _)
      apply max_le
      · exact le_trans (by dsimp [z]; nlinarith : _ ≤ -z) (neg_le_abs _)
      · exact le_trans (by dsimp [z]; nlinarith : _ ≤ z) (le_abs_self _)
    have hn : 0 ≤ (intervalGap D a (x-k):ℝ) := by
      exact_mod_cast (le_max_left 0 _ : 0 ≤ intervalGap D a (x-k))
    simpa only [sq_abs] using pow_le_pow_left₀ hn hgap 2

lemma count_bound {n D : ℕ} (hD : 0 < D) (cx cy : ℝ) :
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
  let tile (n D : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      intervalGap D i p.1 ^ 2 + intervalGap D j p.2 ^ 2 ≤ ((D:ℤ)*n)^2
    ∃ i j : ℤ, 0 ≤ i ∧ i < D ∧ 0 ≤ j ∧ j < D ∧
      pointCount n cx cy ≤ (tile n D i j).card := by
  intro intervalGap tile
  let i := ⌊(D:ℝ)*(cx-⌊cx⌋)⌋
  let j := ⌊(D:ℝ)*(cy-⌊cy⌋)⌋
  have cell (c : ℝ) :
      0 ≤ ⌊(D:ℝ)*(c-⌊c⌋)⌋ ∧ ⌊(D:ℝ)*(c-⌊c⌋)⌋ < D := by
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr (Int.floor_le _)))
    · apply Int.floor_lt.mpr
      push_cast
      nlinarith [mul_pos (show (0:ℝ)<D by exact_mod_cast hD)
        (show 0 < (⌊c⌋:ℝ)+1-c by have := Int.lt_floor_add_one c; linarith)]
  refine ⟨i,j,(cell cx).1,(cell cx).2,(cell cy).1,(cell cy).2,?_⟩
  unfold pointCount
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun p : ℤ × ℤ => (p.1-⌊cx⌋,p.2-⌊cy⌋))
  · rintro ⟨x,y⟩ h
    change ((x:ℝ)-cx)^2+((y:ℝ)-cy)^2 ≤ (n:ℝ)^2 at h
    have h1 := (cell_axis hD x cx (by nlinarith [sq_nonneg ((y:ℝ)-cy)] : ((x:ℝ)-cx)^2 ≤ (n:ℝ)^2))
    have h2 := (cell_axis hD y cy (by nlinarith [sq_nonneg ((x:ℝ)-cx)] : ((y:ℝ)-cy)^2 ≤ (n:ℝ)^2))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨h1.2.2.1,h2.2.2.1⟩,?_⟩
    have a1 := h1.2.2.2
    have a2 := h2.2.2.2
    change (intervalGap D i (x-⌊cx⌋):ℝ)^2 ≤ _ at a1
    change (intervalGap D j (y-⌊cy⌋):ℝ)^2 ≤ _ at a2
    exact_mod_cast (show (intervalGap D i (x-⌊cx⌋):ℝ)^2 + (intervalGap D j (y-⌊cy⌋):ℝ)^2 ≤ ((D:ℝ)*n)^2 by
      nlinarith [mul_nonneg (sq_nonneg (D:ℝ)) (sub_nonneg.mpr h)])
  · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
    simpa using he


lemma sampled_count {n D : ℕ} (hD : 0 < D) (u v : ℤ)
    (hu : 0 ≤ u) (hu' : u ≤ D) (hv : 0 ≤ v) (hv' : v ≤ D) :
  let sample (n D : ℕ) (u v : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      ((D:ℤ)*p.1-u)^2+((D:ℤ)*p.2-v)^2 ≤ ((D:ℤ)*n)^2
  pointCount n (u/D) (v/D) = (sample n D u v).card := by
  intro sample
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  have axis (x a : ℤ) (ha : 0 ≤ a) (ha' : a ≤ D)
      (hx : ((x:ℝ)-(a:ℝ)/D)^2 ≤ (n:ℝ)^2) :
      x ∈ Finset.Icc (-(n:ℤ)) (n+1) := by
    have hc : 0 ≤ (a:ℝ)/D := div_nonneg (by exact_mod_cast ha) hp.le
    have hc' : (a:ℝ)/D ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast ha')
    have hab : |(x:ℝ)-(a:ℝ)/D| ≤ n := by
      nlinarith [sq_abs ((x:ℝ)-(a:ℝ)/D), abs_nonneg ((x:ℝ)-(a:ℝ)/D),
        show (0:ℝ) ≤ n by positivity]
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show -(n:ℝ) ≤ x by linarith [(abs_le.mp hab).1])
    · exact_mod_cast (show (x:ℝ) ≤ n+1 by linarith [(abs_le.mp hab).2])
  unfold pointCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨x,y⟩
  change ((x:ℝ)-u/D)^2+((y:ℝ)-v/D)^2 ≤ (n:ℝ)^2 ↔ _ ∈ sample n D u v
  have eqx : (x:ℝ)-u/D = ((D:ℝ)*x-u)/D := by field_simp
  have eqy : (y:ℝ)-v/D = ((D:ℝ)*y-v)/D := by field_simp
  have scale : ((x:ℝ)-u/D)^2+((y:ℝ)-v/D)^2 ≤ (n:ℝ)^2 ↔
      ((D:ℤ)*x-u)^2+((D:ℤ)*y-v)^2 ≤ ((D:ℤ)*n)^2 := by
    rw [eqx,eqy,div_pow,div_pow,← add_div,div_le_iff₀ (sq_pos_of_pos hp),mul_pow,mul_comm ((D:ℤ)^2)]
    norm_cast
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨axis x u hu hu' (by
      nlinarith [sq_nonneg ((y:ℝ)-(v:ℝ)/D)]),axis y v hv hv' (by
      nlinarith [sq_nonneg ((x:ℝ)-(u:ℝ)/D)])⟩,scale.mp h⟩
  · intro h
    exact scale.mpr (Finset.mem_filter.mp h).2

lemma tile_certificate {n D B : ℕ} (hD : 0 < D) (u v : ℤ)
    (hu : 0 ≤ u) (hu' : u ≤ D) (hv : 0 ≤ v) (hv' : v ≤ D) :
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
  let tile (n D : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      intervalGap D i p.1 ^ 2 + intervalGap D j p.2 ^ 2 ≤ ((D:ℤ)*n)^2
  let sample (n D : ℕ) (u v : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      ((D:ℤ)*p.1-u)^2+((D:ℤ)*p.2-v)^2 ≤ ((D:ℤ)*n)^2
  (sample n D u v).card = B → (∀ a b : Fin D, (tile n D a.val b.val).card ≤ B) →
    maximumCount n = B := by
  intro intervalGap tile sample lower upper
  have bound (cx cy : ℝ) : pointCount n cx cy ≤ B := by
    obtain ⟨i,j,hi,hi',hj,hj',h⟩ := count_bound (n:=n) hD cx cy
    have hi'' : i.toNat < D := by omega
    have hj'' : j.toNat < D := by omega
    have h' := upper ⟨_,hi''⟩ ⟨_,hj''⟩
    exact h.trans (by simpa [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj] using h')
  apply le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨cx,cy⟩,rfl⟩; exact bound cx cy))
  change B ≤ sSup (Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2)
  apply le_csSup (s:=Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2)
  · exact ⟨B,by rintro _ ⟨⟨cx,cy⟩,rfl⟩; exact bound cx cy⟩
  exact ⟨((u:ℝ)/D,(v:ℝ)/D),(sampled_count hD u v hu hu' hv hv').trans lower⟩

set_option maxHeartbeats 6000000 in
theorem max_3 : maximumCount 3 = 32 := by
  apply tile_certificate (D:=8) (by decide) 4 4 <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem max_4 : maximumCount 4 = 52 := by
  apply tile_certificate (D:=16) (by decide) 3 3 <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem max_6 : maximumCount 6 = 116 := by
  apply tile_certificate (D:=16) (by decide) 4 8 <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem max_8 : maximumCount 8 = 208 := by
  apply tile_certificate (D:=8) (by decide) 4 4 <;> decide +kernel


/-- Translating one of three support points to the origin yields this exact
circumradius identity without division by a determinant. -/
lemma support_identity (a b c d x y : ℝ)
    (hu : 2*(a*x+b*y)=a^2+b^2) (hv : 2*(c*x+d*y)=c^2+d^2) :
    4*(a*d-b*c)^2*(x^2+y^2) =
      (a^2+b^2)*(c^2+d^2)*((a-c)^2+(b-d)^2) := by
  calc _ = (2*(a*x+b*y)*c-2*(c*x+d*y)*a)^2+
      (2*(a*x+b*y)*d-2*(c*x+d*y)*b)^2 := by ring
       _ = _ := by rw [hu,hv]; ring

/-- Integral numerator and small denominator forbid this squared radius from
landing immediately above an integer square. -/
lemma rational_gap (n : ℕ) (P Q : ℤ) (hq : 0 < Q)
    (bound : Q ≤ 64*((n:ℤ)+1)^4) (r : ℝ) (ratio : Q*r=P)
    (small : r ≤ (n:ℝ)^2+1/(128*((n:ℝ)+1)^4)) : r ≤ (n:ℝ)^2 := by
  by_contra! h
  have pos : (0:ℝ)<Q := by exact_mod_cast hq
  have lower : (Q:ℝ)*n^2 < P := by rw [← ratio]; gcongr
  have iz : Q*(n:ℤ)^2 < P := by exact_mod_cast lower
  have step : Q*(n:ℤ)^2+1 ≤ P := by omega
  have step' : (Q:ℝ)*(n:ℝ)^2+1 ≤ P := by exact_mod_cast step
  have up : (Q:ℝ)*r ≤ Q*((n:ℝ)^2+1/(128*((n:ℝ)+1)^4)) :=
    mul_le_mul_of_nonneg_left small pos.le
  rw [ratio,mul_add,mul_one_div] at up
  have bd : (Q:ℝ) ≤ 64*((n:ℝ)+1)^4 := by exact_mod_cast bound
  have lt : (Q:ℝ)/(128*((n:ℝ)+1)^4) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith [show 0<((n:ℝ)+1)^4 by positivity]
  linarith

/-- A cell's union fits in the slightly enlarged disk about its lower corner. -/
lemma gap_relax (a z : ℤ) :
    let g := max 0 (max (a-z) (z-a-1))
    (z-a)^2 ≤ g^2+2*g+1 := by
  dsimp only
  have hn : 0 ≤ max 0 (max (a-z) (z-a-1)) := le_max_left _ _
  have hl := (le_max_left (a-z) (z-a-1)).trans (le_max_right 0 _)
  have hr := (le_max_right (a-z) (z-a-1)).trans (le_max_right 0 _)
  nlinarith [mul_nonneg (show 0 ≤ max 0 (max (a-z) (z-a-1))+1-(z-a) by omega)
    (show 0 ≤ max 0 (max (a-z) (z-a-1))+1+(z-a) by omega)]

lemma fine_cell (n : ℕ) (i j : ℤ) :
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
  let tile (n D : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      intervalGap D i p.1 ^ 2 + intervalGap D j p.2 ^ 2 ≤ ((D:ℤ)*n)^2
  let D := 1024*(n+1)^5
  ∀ p ∈ tile n D i j, ((p.1:ℝ)-(i:ℝ)/D)^2+((p.2:ℝ)-(j:ℝ)/D)^2 ≤
    (n:ℝ)^2 + 1/(128*((n:ℝ)+1)^4) := by
  intro gap tile D p hp
  have hD : 0 < D := by dsimp [D]; positivity
  have h := (Finset.mem_filter.mp hp).2
  let a := gap (D:ℤ) i p.1
  let b := gap (D:ℤ) j p.2
  change a^2+b^2 ≤ ((D:ℤ)*n)^2 at h
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hn : (0:ℤ) ≤ D*n := by positivity
  have ha' : a ≤ D*n := by nlinarith [sq_nonneg b]
  have hb' : b ≤ D*n := by nlinarith [sq_nonneg a]
  have hx := gap_relax i ((D:ℤ)*p.1)
  have hy := gap_relax j ((D:ℤ)*p.2)
  change _ ≤ a^2+2*a+1 at hx
  change _ ≤ b^2+2*b+1 at hy
  have hab : ((D:ℤ)*p.1-i)^2+((D:ℤ)*p.2-j)^2 ≤ ((D:ℤ)*n)^2 + 4*(D:ℤ)*n+2 := by
    linarith
  have hab' : ((D:ℝ)*p.1-i)^2+((D:ℝ)*p.2-j)^2 ≤ ((D:ℝ)*n)^2 + 4*(D:ℝ)*n+2 := by
    exact_mod_cast hab
  have hDr : (D:ℝ) = 1024*((n:ℝ)+1)^5 := by dsimp [D]; push_cast; ring
  have hpos : (0:ℝ) < D := by exact_mod_cast hD
  have hlarge : (4*(D:ℝ)*n+2)*(128*((n:ℝ)+1)^4) ≤ (D:ℝ)^2 := by
    rw [hDr, ← sub_nonneg]
    ring_nf
    positivity
  have small : 4*(D:ℝ)*n+2 ≤ (D:ℝ)^2/(128*((n:ℝ)+1)^4) :=
    (le_div_iff₀ (by positivity)).mpr hlarge
  field_simp [hpos.ne'] at ⊢
  nlinarith [mul_nonneg (show 0 ≤ 128*((n:ℝ)+1)^4 by positivity)
    (sub_nonneg.mpr hab')]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295344.main := by
  intro stable many
  apply many.mono
  intro n hn
  let intervalGap (D i x : ℤ) := max 0 (max (i-D*x) (D*x-i-1))
  let tile (n D : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n:ℤ)) (n+1)) ×ˢ (Finset.Icc (-(n:ℤ)) (n+1))).filter fun p =>
      intervalGap D i p.1 ^ 2 + intervalGap D j p.2 ^ 2 ≤ ((D:ℤ)*n)^2
  let D := 1024*(n+1)^5
  let U := (Finset.range D).sup fun i => (Finset.range D).sup fun j => (tile n D i j).card
  change 4 ∣ U at hn
  change 4 ∣ maximumCount n
  suffices maximumCount n = U by rwa [this]
  have hD : 0 < D := by dsimp [D]; positivity
  have upper (x y : ℝ) : pointCount n x y ≤ U := by
    obtain ⟨i,j,hi,hi',hj,hj',hh⟩ := count_bound (n:=n) hD x y
    have hu : (tile n D i.toNat j.toNat).card ≤ U :=
      (Finset.le_sup (f:=fun a : ℕ => (tile n D i.toNat a).card)
        (Finset.mem_range.mpr (by omega : j.toNat < D))).trans
      (Finset.le_sup (f:=fun a : ℕ => (Finset.range D).sup fun b => (tile n D a b).card)
        (Finset.mem_range.mpr (by omega : i.toNat < D)))
    exact hh.trans (by simpa [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj] using hu)
  have hb : BddAbove (Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2) :=
    ⟨U,by rintro _ ⟨⟨x,y⟩,rfl⟩; exact upper x y⟩
  apply le_antisymm (csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨⟨x,y⟩,rfl⟩; exact upper x y))
  apply Finset.sup_le
  intro i hi
  apply Finset.sup_le
  intro j hj
  obtain ⟨x,y,hxy⟩ := stable n (tile n D i j) ((i:ℝ)/D) ((j:ℝ)/D) (fine_cell n i j)
  have hf : {p : ℤ × ℤ | ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 ≤ (n:ℝ)^2}.Finite := by
    apply Set.Finite.subset ((Finset.Icc (⌊x⌋-(n:ℤ)) (⌊x⌋+n+1) ×ˢ
      Finset.Icc (⌊y⌋-(n:ℤ)) (⌊y⌋+n+1)).finite_toSet)
    rintro ⟨a,b⟩ hp
    change ((a:ℝ)-x)^2+((b:ℝ)-y)^2 ≤ (n:ℝ)^2 at hp
    have ha := (cell_axis (D:=1) (by decide) a x
      (by nlinarith [sq_nonneg ((b:ℝ)-y)] : ((a:ℝ)-x)^2 ≤ (n:ℝ)^2)).2.2.1
    have hb' := (cell_axis (D:=1) (by decide) b y
      (by nlinarith [sq_nonneg ((a:ℝ)-x)] : ((b:ℝ)-y)^2 ≤ (n:ℝ)^2)).2.2.1
    simp only [Finset.mem_Icc] at ha hb'
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr <;> dsimp at * <;> omega
  calc (tile n D i j).card = ((tile n D i j : Finset _) : Set _).ncard := (Set.ncard_coe_finset _).symm
       _ ≤ pointCount n x y := Set.ncard_le_ncard (fun p hp => hxy p hp) hf
       _ ≤ maximumCount n := le_csSup hb ⟨(x,y),rfl⟩

end OMA.R_oeis_a295344_R2
