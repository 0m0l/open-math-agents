-- Credit: @MBimrose
import OMAReductions.R_Erdos91_erdos_91_R3

/-!
# Erdős 91 — the elementary lattice bound for distinct distances (step R3 dot H1)

`H1 : ∀ᶠ n, 2 * minimalDistinctDistances ℝ² n < n - 2`.

Proof: the triangular-lattice hexagonal ball `hex m` has exactly `3m²+3m+1` points and determines at
most `(m+1)²` distinct distances — every squared distance of the ball is an Eisenstein norm
`a² + ab + b²` of a difference of two ball points, and every such norm is attained on the weight
triangle `W (2m)`, which has `(m+1)²` points. Choosing `m` minimal with `n ≤ 3m²+3m+1` gives
`2*D(n) ≤ 2(m+1)² ≤ 3m² − 3m − 1 < n − 2` once `m ≥ 8`, i.e. for all `n ≥ 218`.

Chain: `Lead10HexCard.hex_card` (ball count) + `OMA.LeadD2.dist_count` (distance count, over
`EuclideanSpace ℝ (Fin 2)` — the sup metric of `ℝ × ℝ` would make the identity false) + the
minimal-`m` argument. No `sorry`, no `native_decide`, axioms only `propext`, `Classical.choice`,
`Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Lead10HexCard

open Finset

/-- The hexagonal layer of radius `r`, as a `Finset`. -/
noncomputable def hex (r : ℕ) : Finset (ℤ × ℤ) :=
  (((Finset.Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ))).filter
    (fun p => |p.1 + p.2| ≤ (r : ℤ)))

/-- The `b`-fibre over a fixed first coordinate. -/
noncomputable def fibre (r : ℕ) (a : ℤ) : Finset ℤ :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).filter (fun b => |a + b| ≤ (r : ℤ))

lemma mem_hex_iff (r : ℕ) (x y : ℤ) :
    (x, y) ∈ hex r ↔ (-(r : ℤ) ≤ x ∧ x ≤ (r : ℤ)) ∧ (-(r : ℤ) ≤ y ∧ y ≤ (r : ℤ)) ∧
      |x + y| ≤ (r : ℤ) := by
  simp only [hex, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma mem_fibre_iff (r : ℕ) (a b : ℤ) :
    b ∈ fibre r a ↔ (-(r : ℤ) ≤ b ∧ b ≤ (r : ℤ)) ∧ |a + b| ≤ (r : ℤ) := by
  simp only [fibre, Finset.mem_filter, Finset.mem_Icc]

/-- The fibre is an integer interval. -/
lemma fibre_eq_Icc (r : ℕ) (a : ℤ) :
    fibre r a
      = Finset.Icc (max (-(r : ℤ)) (-(r : ℤ) - a)) (min (r : ℤ) ((r : ℤ) - a)) := by
  ext b
  rw [mem_fibre_iff, Finset.mem_Icc, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩

/-- The fibre has `2r - |a| + 1` elements. -/
lemma fiber_card (r : ℕ) (a : ℤ) (ha : a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ)) :
    (fibre r a).card = (2 * (r : ℤ) - |a| + 1).toNat := by
  have ha' : -(r : ℤ) ≤ a ∧ a ≤ (r : ℤ) := by
    rw [Finset.mem_Icc] at ha; exact ha
  rw [fibre_eq_Icc, Int.card_Icc]
  rcases lt_or_ge a 0 with h | h
  · have h1 : max (-(r : ℤ)) (-(r : ℤ) - a) = -(r : ℤ) - a := by
      rw [max_eq_right]; linarith
    have h2 : min (r : ℤ) ((r : ℤ) - a) = (r : ℤ) := by
      rw [min_eq_left]; linarith
    rw [h1, h2, abs_of_neg h]
    congr 1
    ring
  · have h1 : max (-(r : ℤ)) (-(r : ℤ) - a) = -(r : ℤ) := by
      rw [max_eq_left]; linarith
    have h2 : min (r : ℤ) ((r : ℤ) - a) = (r : ℤ) - a := by
      rw [min_eq_right]; linarith
    rw [h1, h2, abs_of_nonneg h]
    congr 1
    ring

/-- Splitting off the two endpoints of an integer interval. -/
lemma decomp (n : ℕ) :
    Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ))
      = insert (-(((n + 1 : ℕ) : ℤ))) (insert (((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor <;> intro h <;> omega

/-- **The triangular sum**: `∑_{a=-r}^{r} (2r - |a| + 1) = 3r²+3r+1`. -/
lemma hex_sum (r : ℕ) :
    (∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r : ℤ) - |a| + 1))
      = 3 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [decomp n]
    have h1 : -(((n + 1 : ℕ) : ℤ)) ∉ insert (((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : (((n + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2]
    have habs1 : |(-(((n + 1 : ℕ) : ℤ)))| = ((n : ℤ) + 1) := by
      push_cast
      rw [abs_neg, abs_of_nonneg]; positivity
    have habs2 : |(((n + 1 : ℕ) : ℤ))| = (((n + 1 : ℕ) : ℤ)) := by
      rw [abs_of_nonneg]; positivity
    have hcongr : ∀ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (2 * (((n + 1 : ℕ) : ℤ)) - |a| + 1) = (2 * (n : ℤ) - |a| + 1) + 2 := by
      intro a ha
      push_cast
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ih, Finset.sum_const,
      Int.card_Icc, habs1, habs2]
    have hcard : ((↑n + 1 - (-(↑n)) : ℤ)).toNat = 2 * n + 1 := by
      have hh : (↑n + 1 - (-(↑n)) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hh]
      exact Int.toNat_natCast _
    rw [hcard]
    push_cast
    ring

lemma toNat_hex (r : ℕ) :
    (3 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1).toNat = 3 * r * r + 3 * r + 1 := by
  have h : ((3 * r * r + 3 * r + 1 : ℕ) : ℤ) = 3 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1 := by
    push_cast; ring
  rw [← h]
  exact Int.toNat_natCast _

/-- The `hex r` fibre over `a` is the image of `fibre r a` under `b ↦ (a,b)`. -/
lemma fiber_eq_image {r : ℕ} {a : ℤ} (ha : a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ)) :
    (hex r).filter (fun p => p.1 = a) = (fibre r a).image (fun b => (a, b)) := by
  have hab : (-(r : ℤ) ≤ a ∧ a ≤ (r : ℤ)) := by
    rw [Finset.mem_Icc] at ha; exact ha
  refine Finset.ext fun z => ?_
  obtain ⟨x, y⟩ := z
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hz, hxa⟩
    have hz' := (mem_hex_iff r x y).1 hz
    refine ⟨y, (mem_fibre_iff r a y).2 ⟨hz'.2.1, ?_⟩, ?_⟩
    · rw [← hxa]; exact hz'.2.2
    · exact Prod.ext hxa.symm rfl
  · rintro ⟨b, hb, hxy⟩
    have hb' := (mem_fibre_iff r a b).1 hb
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    subst h1; subst h2
    exact ⟨(mem_hex_iff r a b).2 ⟨hab, hb'.1, hb'.2⟩, rfl⟩

/-- Glue: `(hex r).card = ∑_{a=-r}^{r} #fibre(a)`. -/
lemma card_eq_sum (r : ℕ) :
    (hex r).card = ∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (fibre r a).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1)
    (t := Finset.Icc (-(r : ℤ)) (r : ℤ)) ?_]
  · refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [fiber_eq_image ha]
    exact Finset.card_image_of_injective _ (fun b b' h => by simpa using h)
  · intro p hp
    have hp' := (mem_hex_iff r p.1 p.2).1 hp
    simpa [Finset.mem_Icc] using hp'.1

/-- Assembly: `(hex r).card = 3r² + 3r + 1` in `ℕ`, from the two halves. -/
theorem hex_card (r : ℕ) : (hex r).card = 3 * r * r + 3 * r + 1 := by
  have h1 : (hex r).card
      = ∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r : ℤ) - |a| + 1).toNat := by
    rw [card_eq_sum]
    exact Finset.sum_congr rfl (fun a ha => fiber_card r a ha)
  have hterm : ∀ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
      ((2 * (r : ℤ) - |a| + 1).toNat : ℤ) = 2 * (r : ℤ) - |a| + 1 := by
    intro a ha
    have ha' : -((r : ℤ)) ≤ a ∧ a ≤ (r : ℤ) := by
      rw [Finset.mem_Icc] at ha; exact ha
    refine Int.toNat_of_nonneg ?_
    have := abs_le.2 ⟨ha'.1, ha'.2⟩
    linarith
  have h2 : ((∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r : ℤ) - |a| + 1).toNat : ℕ) : ℤ)
      = 3 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1 := by
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, hex_sum]
  have h3 : (∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r : ℤ) - |a| + 1).toNat : ℕ)
      = (3 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 1).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [h2, Int.toNat_of_nonneg (by positivity)]
  rw [h1, h3, toNat_hex]

end Lead10HexCard

namespace OMA.LeadD2

open Finset

def qZ (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

/-- Hexagonal ball of radius `r`: `|a|,|b|,|a+b| ≤ r`. -/
noncomputable def hex (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Icc (-(r : ℤ)) (r : ℤ))).filter
    (fun p => |p.1 + p.2| ≤ (r : ℤ))

/-- The weight triangle `W r = {(x,y) : ℕ² | y ≤ x ∧ x + y ≤ r}`. -/
def W (r : ℕ) : Finset (ℕ × ℕ) :=
  ((range (r + 1)) ×ˢ (range (r + 1))).filter (fun p => p.2 ≤ p.1 ∧ p.1 + p.2 ≤ r)

/-- `q` on the triangle. -/
def wq (p : ℕ × ℕ) : ℤ := qZ (p.1 : ℤ) (p.2 : ℤ)

theorem mem_hex_iff (r : ℕ) (p : ℤ × ℤ) :
    p ∈ hex r ↔ |p.1| ≤ (r : ℤ) ∧ |p.2| ≤ (r : ℤ) ∧ |p.1 + p.2| ≤ (r : ℤ) := by
  simp only [hex, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  tauto

/-- Every point of `hex r` has a `q`-preserving image `(u,v)` in the closed positive
quadrant with `u + v ≤ r` (a 60°-rotation normal form). -/
theorem hex_norm {r : ℕ} {p : ℤ × ℤ} (hp : p ∈ hex r) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ (r : ℤ) ∧ qZ u v = qZ p.1 p.2 := by
  obtain ⟨ha, hb, hc⟩ := (mem_hex_iff r p).mp hp
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  by_cases h1 : 0 ≤ p.1
  · by_cases h2 : 0 ≤ p.2
    · exact ⟨p.1, p.2, h1, h2, by linarith, rfl⟩
    · push_neg at h2
      by_cases h3 : 0 ≤ p.1 + p.2
      · refine ⟨-p.2, p.1 + p.2, by linarith, h3, by linarith, ?_⟩
        simp only [qZ]; ring
      · push_neg at h3
        refine ⟨-(p.1 + p.2), p.1, by linarith, h1, by linarith, ?_⟩
        simp only [qZ]; ring
  · push_neg at h1
    by_cases h2 : 0 ≤ p.2
    · by_cases h3 : 0 ≤ p.1 + p.2
      · refine ⟨p.1 + p.2, -p.1, h3, by linarith, by linarith, ?_⟩
        simp only [qZ]; ring
      · push_neg at h3
        refine ⟨p.2, -(p.1 + p.2), h2, by linarith, by linarith, ?_⟩
        simp only [qZ]; ring
    · push_neg at h2
      exact ⟨-p.1, -p.2, by linarith, by linarith, by linarith, by simp only [qZ]; ring⟩

theorem hex_to_W {r : ℕ} {p : ℤ × ℤ} (hp : p ∈ hex r) :
    ∃ s ∈ W r, wq s = qZ p.1 p.2 := by
  obtain ⟨u, v, hu, hv, huv, hq⟩ := hex_norm hp
  set x := u.toNat with hxdef
  set y := v.toNat with hydef
  have hx : (x : ℤ) = u := Int.toNat_of_nonneg hu
  have hy : (y : ℤ) = v := Int.toNat_of_nonneg hv
  have hxr : x ≤ r := by exact_mod_cast (show (x : ℤ) ≤ (r : ℤ) by rw [hx]; linarith)
  have hyr : y ≤ r := by exact_mod_cast (show (y : ℤ) ≤ (r : ℤ) by rw [hy]; linarith)
  have hxyr : x + y ≤ r := by
    exact_mod_cast (show ((x : ℤ) + (y : ℤ)) ≤ (r : ℤ) by rw [hx, hy]; linarith)
  refine ⟨(max x y, min x y), ?_, ?_⟩
  · simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · omega
    · omega
    · exact min_le_max
    · have : max x y + min x y = x + y := by omega
      omega
  · have hw : wq (max x y, min x y) = wq (x, y) := by
      rcases Nat.le_total x y with h | h
      · simp [wq, max_eq_right h, min_eq_left h]
        simp only [qZ]; ring
      · simp [wq, max_eq_left h, min_eq_right h]
    rw [hw]
    simp only [wq, qZ]
    rw [hx, hy]
    exact hq


noncomputable def emb (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2]

theorem emb_dist_sq (p q : ℤ × ℤ) :
    dist (emb p) (emb q) ^ 2 = ((qZ (p.1 - q.1) (p.2 - q.2) : ℤ) : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [PiLp.sub_apply, emb, qZ, Real.norm_eq_abs, sq_abs]
  push_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]



theorem sub_mem_hex {r : ℕ} {p s : ℤ × ℤ} (hp : p ∈ hex r) (hs : s ∈ hex r) :
    (p.1 - s.1, p.2 - s.2) ∈ hex (2 * r) := by
  obtain ⟨hp1, hp2, hp3⟩ := (mem_hex_iff r p).mp hp
  obtain ⟨hs1, hs2, hs3⟩ := (mem_hex_iff r s).mp hs
  have hr : ((2 * r : ℕ) : ℤ) = (r : ℤ) + (r : ℤ) := by push_cast; ring
  rw [mem_hex_iff, hr]
  refine ⟨?_, ?_, ?_⟩
  · calc |p.1 - s.1| = |p.1 + -s.1| := by ring_nf
      _ ≤ |p.1| + |-s.1| := abs_add_le _ _
      _ = |p.1| + |s.1| := by rw [abs_neg]
      _ ≤ (r : ℤ) + (r : ℤ) := add_le_add hp1 hs1
  · calc |p.2 - s.2| = |p.2 + -s.2| := by ring_nf
      _ ≤ |p.2| + |-s.2| := abs_add_le _ _
      _ = |p.2| + |s.2| := by rw [abs_neg]
      _ ≤ (r : ℤ) + (r : ℤ) := add_le_add hp2 hs2
  · have he : p.1 - s.1 + (p.2 - s.2) = (p.1 + p.2) + -(s.1 + s.2) := by ring
    rw [he]
    calc |(p.1 + p.2) + -(s.1 + s.2)| ≤ |p.1 + p.2| + |-(s.1 + s.2)| := abs_add_le _ _
      _ = |p.1 + p.2| + |s.1 + s.2| := by rw [abs_neg]
      _ ≤ (r : ℤ) + (r : ℤ) := add_le_add hp3 hs3


/-- The counting shape used for the weight triangle: `y` up to `m`, `x` from `y` to `2m - y`. -/
def vW (m : ℕ) : Finset ((_ : ℕ) × ℕ) :=
  (Finset.range (m + 1)).sigma (fun y => Finset.Icc y (2 * m - y))

theorem sum_layer (m : ℕ) :
    (∑ y ∈ Finset.range (m + 1), (2 * m - 2 * y + 1)) = (m + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hterm : ∀ y ∈ Finset.range (n + 1),
        (2 * (n + 1) - 2 * y + 1) = (2 * n - 2 * y + 1) + 2 := by
      intro y hy
      simp only [Finset.mem_range] at hy
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    have hlast : 2 * (n + 1) - 2 * (n + 1) + 1 = 1 := by omega
    rw [hlast]
    ring

theorem vW_card (m : ℕ) : (vW m).card = (m + 1) ^ 2 := by
  rw [vW, Finset.card_sigma]
  have hcard : ∀ y ∈ Finset.range (m + 1),
      (Finset.Icc y (2 * m - y)).card = 2 * m - 2 * y + 1 := by
    intro y hy
    rw [Nat.card_Icc]
    have hy' : y ≤ m := by simpa [Finset.mem_range] using hy
    omega
  rw [Finset.sum_congr rfl hcard, sum_layer m]

theorem W_card_le (m : ℕ) : (W (2 * m)).card ≤ (m + 1) ^ 2 := by
  have hle : (W (2 * m)).card ≤ (vW m).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.2, p.1⟩ : (_ : ℕ) × ℕ))
    · intro p hp
      obtain ⟨x, y⟩ := p
      obtain ⟨⟨hxr, hyr⟩, hyx, hsum⟩ : (x ≤ 2 * m ∧ y ≤ 2 * m) ∧ y ≤ x ∧ x + y ≤ 2 * m := by
        simpa [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
      show (⟨y, x⟩ : (_ : ℕ) × ℕ) ∈ vW m
      simp only [vW, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      obtain ⟨x, y⟩ := a
      obtain ⟨x', y'⟩ := b
      simp only [Sigma.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      rfl
  rw [vW_card] at hle
  exact hle


/-- **Erdős 91, NL1 distance count**: the hexagonal ball of radius `m` determines at most
`(m+1)^2` distinct distances. -/
theorem dist_count (m : ℕ) :
    distinctDistances ((hex m).image emb) ≤ (m + 1) ^ 2 := by
  have hinj : Set.InjOn (fun x : ℝ => x ^ 2)
      ↑(distanceSet ((hex m).image emb)) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by
      obtain ⟨pair, -, rfl⟩ := Finset.mem_image.mp hx
      exact dist_nonneg
    have hy0 : 0 ≤ y := by
      obtain ⟨pair, -, rfl⟩ := Finset.mem_image.mp hy
      exact dist_nonneg
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hsub : (distanceSet ((hex m).image emb)).image (fun x => x ^ 2) ⊆
      (W (2 * m)).image (fun s => ((wq s : ℤ) : ℝ)) := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hxA, hyA, -⟩ := Finset.mem_offDiag.mp hpair
    obtain ⟨p, hp, hpE⟩ := Finset.mem_image.mp hxA
    obtain ⟨s, hs, hsE⟩ := Finset.mem_image.mp hyA
    rw [← hpE, ← hsE, emb_dist_sq p s]
    obtain ⟨t, ht, hqt⟩ := hex_to_W (sub_mem_hex hp hs)
    exact Finset.mem_image.mpr ⟨t, ht, by rw [hqt]⟩
  calc distinctDistances ((hex m).image emb)
      = (distanceSet ((hex m).image emb)).card := rfl
    _ = ((distanceSet ((hex m).image emb)).image (fun x => x ^ 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((W (2 * m)).image (fun s => ((wq s : ℤ) : ℝ))).card := Finset.card_le_card hsub
    _ ≤ (W (2 * m)).card := Finset.card_image_le
    _ ≤ (m + 1) ^ 2 := W_card_le m


end OMA.LeadD2

namespace OMA.H1

open Finset Filter

theorem hex_defs_agree (r : ℕ) : OMA.LeadD2.hex r = Lead10HexCard.hex r := rfl

theorem hex_card' (r : ℕ) : (OMA.LeadD2.hex r).card = 3 * r * r + 3 * r + 1 := by
  rw [hex_defs_agree]; exact Lead10HexCard.hex_card r

theorem emb_inj : Function.Injective OMA.LeadD2.emb := by
  intro p q h
  have h0 : (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simpa [OMA.LeadD2.emb] using this
  have h1 : (p.2 : ℝ) * Real.sqrt 3 / 2 = (q.2 : ℝ) * Real.sqrt 3 / 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [OMA.LeadD2.emb] using this
  have hs : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have h2 : p.2 = q.2 := by
    have := mul_right_cancel₀ hs (by linarith [h1] : (p.2:ℝ) * (Real.sqrt 3 / 2) = (q.2:ℝ) * (Real.sqrt 3/2))
    exact_mod_cast this
  have h3 : p.1 = q.1 := by
    rw [h2] at h0
    have : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
    exact_mod_cast this
  exact Prod.ext h3 h2

theorem dist_mono {A B : Finset (EuclideanSpace ℝ (Fin 2))} (h : B ⊆ A) :
    distinctDistances B ≤ distinctDistances A := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hpair
  exact Finset.mem_image.mpr ⟨pair, Finset.mem_offDiag.mpr ⟨h h1, h h2, h3⟩, rfl⟩

theorem H1 :
    ∀ᶠ n : ℕ in atTop,
      2 * minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n < n - 2 := by
  filter_upwards [eventually_ge_atTop 218] with n hn
  -- minimal radius with n points available
  have hexists : ∃ R : ℕ, n ≤ 3 * R * R + 3 * R + 1 := ⟨n, by nlinarith⟩
  obtain ⟨m, hspec, hmin⟩ : ∃ m : ℕ, n ≤ 3 * m * m + 3 * m + 1 ∧
      ∀ k < m, ¬ (n ≤ 3 * k * k + 3 * k + 1) :=
    ⟨Nat.find hexists, Nat.find_spec hexists, fun k hk => Nat.find_min hexists hk⟩
  have hm8 : 8 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hm7 : m ≤ 7 := by omega
    have hmono : 3 * m * m + 3 * m + 1 ≤ 3 * 7 * 7 + 3 * 7 + 1 := by nlinarith
    omega
  have hprev : ¬ (n ≤ 3 * (m - 1) * (m - 1) + 3 * (m - 1) + 1) := hmin (m - 1) (by omega)
  have hlow : 3 * m * m - 3 * m + 1 < n := by
    have h3 : 3 * (m - 1) * (m - 1) + 3 * (m - 1) + 1 = 3 * m * m - 3 * m + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk1 : k + 1 - 1 = k := by omega
      have h2 : 3 * (k + 1) * (k + 1) - 3 * (k + 1) = 3 * (k + 1) * k := by
        have e : 3 * (k + 1) * (k + 1) = 3 * (k + 1) * k + 3 * (k + 1) := by ring
        omega
      rw [hk1, h2]
      ring
    omega
  -- n points of the hexagonal ball
  have hcard : (OMA.LeadD2.hex m).card = 3 * m * m + 3 * m + 1 := hex_card' m
  have hAcard : ((OMA.LeadD2.hex m).image OMA.LeadD2.emb).card = 3 * m * m + 3 * m + 1 := by
    rw [Finset.card_image_of_injective _ emb_inj, hcard]
  have hle_card : n ≤ ((OMA.LeadD2.hex m).image OMA.LeadD2.emb).card := by rw [hAcard]; omega
  obtain ⟨B, hBA, hBn⟩ := Finset.exists_subset_card_eq hle_card
  -- two bounds
  have hDle : minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n ≤ (m + 1) ^ 2 := by
    have hmem : distinctDistances B ∈ {d : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
        points.card = n ∧ distinctDistances points = d} := ⟨B, hBn, rfl⟩
    exact le_trans (Nat.sInf_le hmem) (le_trans (dist_mono hBA) (OMA.LeadD2.dist_count m))
  have harith : 2 * ((m : ℤ) + 1) ^ 2 ≤ 3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) - 1 := by
    have hm : (8 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm8
    nlinarith [sq_nonneg ((m : ℤ) - 8)]
  have hlowZ : 3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 1 < (n : ℤ) := by
    have h1 : (3 * m * m - 3 * m + 1 : ℕ) < n := hlow
    have h2 : ((3 * m * m - 3 * m + 1 : ℕ) : ℤ) = 3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 1 := by
      have hm1 : 1 ≤ m := by omega
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hj : 3 * (j + 1) * (j + 1) - 3 * (j + 1) = 3 * (j + 1) * j := by
        have e : 3 * (j + 1) * (j + 1) = 3 * (j + 1) * j + 3 * (j + 1) := by ring
        omega
      rw [hj]
      push_cast
      ring
    have h1Z : ((3 * m * m - 3 * m + 1 : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast h1
    rw [h2] at h1Z
    exact h1Z
  have hDZ : 2 * ((minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℤ)) ≤ 2 * ((m : ℤ) + 1) ^ 2 := by
    have h1 : ((minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℕ) : ℤ) ≤ (((m + 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hDle
    have h2 : (((m + 1) ^ 2 : ℕ) : ℤ) = ((m : ℤ) + 1) ^ 2 := by push_cast; ring
    linarith
  have key : 2 * (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n : ℤ) < (n : ℤ) - 2 := by
    linarith [hDZ, harith, hlowZ]
  omega

end OMA.H1

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R3.H1 := OMA.H1.H1
