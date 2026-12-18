import OMAStatements.S_oeis_a402096

/-!
# Isolation near the isotropic rays in the real quadratic moat problem

With a step bound fixed, two distinct adjacent lattice points cannot both
have quadratic norm small relative to their coordinate height, except in
an explicit finite box. This reduces the moat conjecture to the finiteness
of the reachable points outside that low-norm region. The estimate applies
to every lattice point; it does not depend on testing primality.
-/
namespace OMA.R_oeis_a402096_R2

private def height (x : ℤ × ℤ) : ℤ := |x.1| + |x.2|
private def norm (x : ℤ × ℤ) : ℤ := x.1^2-2*x.2^2

private theorem norm_ne_zero {u v : ℤ} (h : (u,v) ≠ (0,0)) : u^2-2*v^2 ≠ 0 := by
  have ns (n : ℤ) : (2:ℤ) ≠ n*n := by
    intro he
    have hu : n < 2 := by
      by_contra! H
      nlinarith [mul_nonneg (show 0≤n by omega) (show 0≤n-2 by omega)]
    have hl : -2 < n := by
      by_contra! H
      nlinarith [mul_nonneg (show 0≤-n by omega) (show 0≤-n-2 by omega)]
    interval_cases n <;> norm_num at he
  intro hz
  have hz' : (⟨u,v⟩ : ℤ√(2:ℤ)).norm=0 := by
    rw [Zsqrtd.norm_def]
    change u*u-2*v*v=0
    linarith [hz]
  have he := (Zsqrtd.norm_eq_zero ns _).mp hz'
  exact h (Prod.ext (congrArg Zsqrtd.re he) (congrArg Zsqrtd.im he))

private theorem abs_le_sq (a : ℤ) : |a| ≤ a^2 := by
  by_cases h : a=0
  · simp [h]
  · nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr (Int.one_le_abs h)),
      sq_abs a]

/-- Near an isotropic ray, two distinct bounded-distance points cannot both
have small quadratic norm unless their coordinates are bounded. -/
theorem edge_height {x y : ℤ × ℤ} (hxy : x ≠ y) {K : ℤ} (hK : 1 ≤ K)
    (hU : |y.1-x.1| ≤ K) (hV : |y.2-x.2| ≤ K) :
    height x ≤ 8*K*(|norm x|+|norm y|) + 24*K^3 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  dsimp [height,norm] at *
  let u := c-a
  let v := d-b
  let D := u^2-2*v^2
  let L := a*u-2*b*v
  let T := a*v-b*u
  let H := |a^2-2*b^2|+|c^2-2*d^2|
  have hDn : D ≠ 0 := norm_ne_zero (by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply hxy
    dsimp [u,v] at h1 h2
    exact Prod.ext (by omega) (by omega))
  have hD1 := Int.one_le_abs hDn
  have hK0 : 0 ≤ K := by omega
  have hH : 0 ≤ H := by exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hD : |D| ≤ 3*K^2 := by
    have hu2 : u^2 ≤ K^2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hU _
    have hv2 : v^2 ≤ K^2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg _) hV _
    calc
      |D| ≤ |u^2| + |2*v^2| := abs_sub _ _
      _ = u^2+2*v^2 := by
        rw [abs_of_nonneg (sq_nonneg u),
          abs_of_nonneg (mul_nonneg (by decide) (sq_nonneg v))]
      _ ≤ 3*K^2 := by linarith
  have hdiff : 2*L = (c^2-2*d^2)-(a^2-2*b^2)-D := by dsimp [L,D,u,v]; ring
  have hL : |L| ≤ H+|D| := by
    have h : |2*L| ≤ H+|D| := by
      rw [hdiff]
      calc
        _ ≤ |(c^2-2*d^2)-(a^2-2*b^2)|+|D| := abs_sub _ _
        _ ≤ H+|D| := by
          dsimp [H]
          have ht := abs_sub (c^2-2*d^2) (a^2-2*b^2)
          omega
    rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ)≤2)] at h
    have := abs_nonneg L
    omega
  have hLT : L^2-2*T^2 = (a^2-2*b^2)*D := by dsimp [L,T,D]; ring
  have hT : |T| ≤ |L|+H+|D| := by
    have hR : 0≤|L|+H+|D| := by positivity
    have haH : |a^2-2*b^2| ≤ H := by
      dsimp [H]
      have := abs_nonneg (c^2-2*d^2)
      omega
    have ht : T^2 ≤ |L|^2+H*|D| := by
      have hs : -(|a^2-2*b^2| * |D|) ≤ (a^2-2*b^2)*D := by
        rw [← abs_mul]
        exact neg_abs_le _
      have hh := mul_le_mul_of_nonneg_right haH (abs_nonneg D)
      nlinarith [sq_abs L, sq_nonneg T]
    have hk : |L|^2+H*|D| ≤ (|L|+H+|D|)^2 := by
      nlinarith [mul_nonneg (abs_nonneg L) hH, mul_nonneg (abs_nonneg L) (abs_nonneg D),
        mul_nonneg hH (abs_nonneg D), sq_nonneg H, sq_nonneg |D|]
    have hsq : |T|^2 ≤ (|L|+H+|D|)^2 := by rw [sq_abs]; exact ht.trans hk
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hR (by decide : (2:ℕ)≠0)).mp hsq
  have ha : |a| ≤ K*|L|+2*K*|T| := by
    have he : D*a=u*L-2*v*T := by dsimp [D,L,T]; ring
    calc
      |a| ≤ |D| * |a| := by nlinarith [mul_nonneg (sub_nonneg.mpr hD1) (abs_nonneg a)]
      _ = |u*L-2*v*T| := by rw [← abs_mul,he]
      _ ≤ |u| * |L|+2*|v| * |T| := by
        simpa only [abs_mul, show |(2:ℤ)|=2 by decide] using abs_sub (u*L) (2*v*T)
      _ ≤ K*|L|+2*K*|T| := by
        nlinarith [mul_le_mul_of_nonneg_right hU (abs_nonneg L),
          mul_le_mul_of_nonneg_right hV (abs_nonneg T)]
  have hb : |b| ≤ K*|L|+K*|T| := by
    have he : D*b=v*L-u*T := by dsimp [D,L,T]; ring
    calc
      |b| ≤ |D| * |b| := by nlinarith [mul_nonneg (sub_nonneg.mpr hD1) (abs_nonneg b)]
      _ = |v*L-u*T| := by rw [← abs_mul,he]
      _ ≤ |v| * |L|+|u| * |T| := by
        simpa only [abs_mul] using abs_sub (v*L) (u*T)
      _ ≤ K*|L|+K*|T| := by
        nlinarith [mul_le_mul_of_nonneg_right hV (abs_nonneg L),
          mul_le_mul_of_nonneg_right hU (abs_nonneg T)]
  change |a|+|b| ≤ 8*K*H+24*K^3
  nlinarith [mul_le_mul_of_nonneg_left hL hK0, mul_le_mul_of_nonneg_left hT hK0,
    mul_le_mul_of_nonneg_left hD hK0]



open OMA.S_oeis_a402096

/-- The uniform coordinate bound for any one permitted displacement. -/
private def stepBound (k : ℕ) : ℤ := (k : ℤ)+1

private def Low (k : ℕ) (x : ℤ × ℤ) : Prop :=
  32*stepBound k*|norm x| ≤ height x

private theorem coordinate_displacement {k : ℕ} {x y : ℤ × ℤ}
    (h : Adj k x y) : |y.1-x.1| ≤ stepBound k ∧ |y.2-x.2| ≤ stepBound k := by
  have hdist := h.2.2
  unfold stepBound
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2]
  constructor
  · linarith [abs_le_sq (x.1-y.1), sq_nonneg (x.2-y.2)]
  · linarith [abs_le_sq (x.2-y.2), sq_nonneg (x.1-y.1)]

/-- A pair of adjacent low-norm points is isolated from the tail of the
low-norm region, unless the step leaves the point unchanged. -/
def H1 : Prop := ∀ k x y, Adj k x y → x ≠ y → Low k x → Low k y →
  height y ≤ 48*stepBound k^3

/-- The high-norm part of the reachable component is finite. -/
def H2 : Prop := ∀ k, Set.Finite {z : ℤ × ℤ |
  Relation.ReflTransGen (Adj k) (0,0) z ∧ ¬ Low k z}

theorem low_edge_certificate : H1 := by
  intro k x y hAdj hne hxl hyl
  let K := stepBound k
  have hK : 1 ≤ K := by dsimp [K,stepBound]; omega
  obtain ⟨hu,hv⟩ := coordinate_displacement hAdj
  have hx := edge_height hne hK hu hv
  have hy := edge_height (Ne.symm hne) hK
    (by rwa [abs_sub_comm x.1 y.1]) (by rwa [abs_sub_comm x.2 y.2])
  have hxl' : 32*K*|norm x| ≤ height x := hxl
  have hyl' : 32*K*|norm y| ≤ height y := hyl
  change height y ≤ 48*K^3
  nlinarith only [hx,hy,hxl',hyl']

private theorem height_step {k : ℕ} {x y : ℤ × ℤ} (h : Adj k x y) :
    height y ≤ height x + 2*stepBound k := by
  obtain ⟨hu,hv⟩ := coordinate_displacement h
  have h1 : |y.1| ≤ |y.1-x.1|+|x.1| := by
    simpa only [sub_add_cancel] using abs_add_le (y.1-x.1) x.1
  have h2 : |y.2| ≤ |y.2-x.2|+|x.2| := by
    simpa only [sub_add_cancel] using abs_add_le (y.2-x.2) x.2
  unfold height
  linarith

private theorem finite_height {R : ℤ} : Set.Finite {z : ℤ × ℤ | height z ≤ R} := by
  apply ((Set.finite_Icc (-R) R).prod (Set.finite_Icc (-R) R)).subset
  intro z H
  change |z.1|+|z.2| ≤ R at H
  have h1 : |z.1| ≤ R := by linarith [abs_nonneg z.2]
  have h2 : |z.2| ≤ R := by linarith [abs_nonneg z.1]
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402096.main := by
  intro cert high k
  have hbdd := ((high k).image height).bddAbove
  obtain ⟨B,hB⟩ := hbdd
  let R := max 0 (max (B+2*stepBound k) (48*stepBound k^3))
  have hR0 : 0 ≤ R := le_max_left _ _
  have hRB : B+2*stepBound k ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRsmall : 48*stepBound k^3 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 ≤ stepBound k := by unfold stepBound; positivity
  have hheight : ∀ z, Relation.ReflTransGen (Adj k) (0,0) z → height z ≤ R := by
    intro z hz
    induction hz with
    | refl => simpa [height] using hR0
    | @tail x y hx hxy ih =>
      by_cases hxl : Low k x
      · by_cases hyl : Low k y
        · by_cases he : x=y
          · simpa only [← he] using ih
          · exact (cert k x y hxy he hxl hyl).trans hRsmall
        · have hyb : height y ≤ B := hB ⟨y,⟨hx.tail hxy,hyl⟩,rfl⟩
          exact hyb.trans (le_trans (by linarith) hRB)
      · have hxb : height x ≤ B := hB ⟨x,⟨hx,hxl⟩,rfl⟩
        exact (height_step hxy).trans (by linarith)
  exact finite_height.subset (fun z hz => hheight z hz)

/-- A bounded-step origin component with bounded absolute quadratic norm
is finite, even though many individual norms occur at infinitely many points. -/
theorem finite_of_norm_bounded (k : ℕ) (C : ℤ)
    (hC : ∀ z, Relation.ReflTransGen (Adj k) (0,0) z → |norm z| ≤ C) :
    Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z} := by
  have he : ∀ x y, Adj k x y → x ≠ y → |norm x| ≤ C → |norm y| ≤ C →
      height y ≤ 16*stepBound k*C+24*stepBound k^3 := by
    intro x y ha hne hx hy
    obtain ⟨hu,hv⟩ := coordinate_displacement ha
    have hk : 1 ≤ stepBound k := by unfold stepBound; omega
    have hb := edge_height (Ne.symm hne) hk
      (by rwa [abs_sub_comm x.1 y.1]) (by rwa [abs_sub_comm x.2 y.2])
    nlinarith only [hb,mul_le_mul_of_nonneg_left hx (show 0 ≤ stepBound k by omega),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ stepBound k by omega)]
  let R := max 0 (16*stepBound k*C+24*stepBound k^3)
  apply finite_height (R := R) |>.subset
  intro z hz
  change Relation.ReflTransGen (Adj k) (0,0) z at hz
  change height z ≤ R
  induction hz with
  | refl =>
    have hr : 0 ≤ R := le_max_left _ _
    simpa [height] using hr
  | @tail x y hx ha ih =>
    by_cases hne : x=y
    · simpa only [← hne] using ih
    · exact (he x y ha hne (hC x hx) (hC y (hx.tail ha))).trans (le_max_right _ _)

/-- Removing the low-norm points does not change the global finiteness question. -/
theorem high_norm_iff : H2 ↔ (type_of% @OMA.S_oeis_a402096.main) := by
  constructor
  · exact main low_edge_certificate
  · intro h k
    exact (h k).subset (fun _ hz => hz.1)

end OMA.R_oeis_a402096_R2
