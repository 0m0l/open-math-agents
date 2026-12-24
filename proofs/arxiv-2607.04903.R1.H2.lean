import OMAReductions.R_arxiv_2607_04903_R1
import Mathlib

-- Step arxiv-2607.04903.R1.H2
-- Credit: @Qwert-ly

/- We work with one homomorphism into a compact group, taking the product
of all the given circle-valued functions at the end. A finite coloring gives
near-identity values on linear forms. Multiplication by 1 + i t preserves
the conditions on the legs of Euclid's triple, while its squared norm
multiplies the hypotenuse. Recurrence handles the resulting powers. -/

open Filter Topology

namespace Astra

open OMA.R_arxiv_2607_04903_R1

variable {G : Type} [CommGroup G]

theorem posFrac (x : ℚ) : ∃ a b : ℕ+, 0 < x → ((a : ℕ) : ℚ) = x * (b : ℕ) := by
  by_cases hx : 0 < x
  · have hn := Rat.num_pos.mpr hx
    refine ⟨⟨x.num.toNat, by omega⟩, ⟨x.den, x.den_pos⟩, fun _ => ?_⟩
    change (x.num.toNat : ℚ) = x * x.den
    rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  · exact ⟨1, 1, fun h => (hx h).elim⟩

theorem extend (f : ℕ+ →* G) : ∃ F : ℚ → G,
    (∀ a b : ℚ, 0 < a → 0 < b → F (a * b) = F a * F b) ∧
      ∀ n : ℕ+, F (n : ℕ) = f n := by
  choose a b hab using posFrac
  let F (x : ℚ) := f (a x) / f (b x)
  have hF (x : ℚ) (hx : 0 < x) (m n : ℕ+) (hmn : ((m : ℕ) : ℚ) = x * (n : ℕ)) :
      F x = f m / f n := by
    have he : a x * n = m * b x := by
      apply PNat.eq
      simp only [PNat.mul_coe]
      have heq : ((a x : ℕ) : ℚ) * (n : ℕ) = ((m : ℕ) : ℚ) * (b x : ℕ) := by
        rw [hab x hx, hmn]
        ring
      exact_mod_cast heq
    change f (a x) / f (b x) = f m / f n
    rw [div_eq_div_iff_mul_eq_mul, ← map_mul, ← map_mul, he]
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    rw [hF (x * y) (mul_pos hx hy) (a x * a y) (b x * b y), map_mul, map_mul,
      mul_div_mul_comm]
    simp only [PNat.mul_coe, Nat.cast_mul, hab x hx, hab y hy]
    ring
  · intro n
    rw [hF (n : ℕ) (Nat.cast_pos.mpr n.pos) n 1 (by simp), map_one, div_one]

theorem clearTriple (x y z : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^2 + y^2 = z^2) :
    ∃ (a b c : ℕ+) (d : ℚ), 0 < d ∧ ((a : ℕ) : ℚ) = d * x ∧
      ((b : ℕ) : ℚ) = d * y ∧ ((c : ℕ) : ℚ) = d * z ∧
      (a : ℕ)^2 + (b : ℕ)^2 = (c : ℕ)^2 := by
  obtain ⟨i, l, hi⟩ := posFrac x
  obtain ⟨j, m, hj⟩ := posFrac y
  obtain ⟨k, n, hk⟩ := posFrac z
  let d : ℚ := ((l * m * n : ℕ+) : ℕ)
  have ha : (((i * m * n : ℕ+) : ℕ) : ℚ) = d * x := by
    simp only [d, PNat.mul_coe, Nat.cast_mul, hi hx]
    ring
  have hb : (((l * j * n : ℕ+) : ℕ) : ℚ) = d * y := by
    simp only [d, PNat.mul_coe, Nat.cast_mul, hj hy]
    ring
  have hc : (((l * m * k : ℕ+) : ℕ) : ℚ) = d * z := by
    simp only [d, PNat.mul_coe, Nat.cast_mul, hk hz]
    ring
  refine ⟨_, _, _, d, Nat.cast_pos.mpr (l * m * n).pos, ha, hb, hc, ?_⟩
  have hrat : (((i * m * n : ℕ+) : ℕ) : ℚ)^2 + (((l * j * n : ℕ+) : ℕ) : ℚ)^2 =
      (((l * m * k : ℕ+) : ℕ) : ℚ)^2 := by
    rw [ha, hb, hc, mul_pow, mul_pow, mul_pow, ← mul_add, h]
  exact_mod_cast hrat

/-- Translate the prescribed slopes into the nonnegative rationals to
apply the homothetic copy theorem, keeping the whole line positive. -/
theorem line {κ : Type} [Finite κ] (col : ℚ → κ) (S : Finset ℚ) :
    ∃ x d : ℚ, 0 < x ∧ 0 < d ∧ ∀ k ∈ S, 0 < x + k * d ∧ col (x + k * d) = col x := by
  let T := insert (0 : ℚ) S
  have h0 : 0 ∈ T := Finset.mem_insert_self _ _
  let m := T.min' ⟨0, h0⟩
  let shift : T → ℚ≥0 := fun k => ⟨k.val - m, sub_nonneg.mpr (T.min'_le _ k.property)⟩
  obtain ⟨a, ha, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (T.attach.image shift) (fun y : ℚ≥0 => col ((y : ℚ) + 1))
  let x := (b : ℚ) + 1 - a * m
  have h : ∀ k ∈ T, 0 < x + k * a ∧ col (x + k * a) = c := by
    intro k hk
    let t : T := ⟨k, hk⟩
    have he : x + k * a = ((a • shift t + b : ℚ≥0) : ℚ) + 1 := by
      rw [nsmul_eq_mul, NNRat.coe_add, NNRat.coe_mul, NNRat.coe_natCast]
      change x + k * a = a * (k - m) + (b : ℚ) + 1
      dsimp [x]
      ring
    rw [he]
    exact ⟨add_pos_of_nonneg_of_pos (a • shift t + b).property one_pos,
      hc _ (Finset.mem_image_of_mem shift (Finset.mem_attach T t))⟩
  have hx : 0 < x ∧ col x = c := by simpa using h 0 h0
  refine ⟨x, a, hx.1, by exact_mod_cast ha, fun k hk => ?_⟩
  rw [hx.2]
  exact h k (Finset.mem_insert_of_mem hk)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Use one positive representative for each occupied color. Include all
possible rescalings by these representatives before finding the line,
then select the representative that also makes F (2*t) close to one. -/
theorem small [CompactSpace G] (F : ℚ → G) (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a * b) = F a * F b)
    (S : Finset ℚ) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ t : ℚ, 0 < t ∧ F (2*t) ∈ W ∧ ∀ k ∈ S, 0 < 1 + k*t ∧ F (1 + k*t) ∈ W := by
  classical
  obtain ⟨V, hV, hVW⟩ := exists_nhds_split_inv hW
  have hcov : ∀ p : G, {z : G | z / p ∈ V} ∈ 𝓝 p := by
    intro p
    have hc : ContinuousAt (fun z : G => z / p) p := (continuous_id.div_const p).continuousAt
    exact hc.preimage_mem_nhds (by rw [div_self']; exact hV)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ (fun p _ => hcov p)
  have hcol : ∀ q : ℚ, ∃ p : T, F q / (p : G) ∈ V := by
    intro q
    have hm := hT (Set.mem_univ (F q))
    simp only [Set.mem_iUnion, exists_prop] at hm
    obtain ⟨p, hp, hq⟩ := hm
    exact ⟨⟨p, hp⟩, hq⟩
  choose col hc using hcol
  have near (z u v : ℚ) (hz : 0 < z) (hv : 0 < v) (he : z * v = u)
      (h : col u = col v) : F z ∈ W := by
    have hu := hc u
    rw [h] at hu
    have hm := hVW _ hu _ (hc v)
    rwa [div_div_div_cancel_right, ← he, mul _ _ hz hv, mul_div_cancel_right] at hm
  let A : Set T := {p | ∃ q : ℚ, 0 < q ∧ col q = p}
  have hr : ∀ p : A, ∃ q : ℚ, 0 < q ∧ col q = (p : T) := fun p => p.property
  choose r hrp hrc using hr
  obtain ⟨x, d, hx, hd, hline⟩ := line col
    ((S ×ˢ (Finset.univ : Finset A)).image fun p => p.1 * r p.2)
  have hv : 0 < x / (2 * d) := by positivity
  let p : A := ⟨col (x / (2 * d)), x / (2 * d), hv, rfl⟩
  have hp := hrp p
  let t := r p * d / x
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, near _ (r p) _ (by positivity) hv ?_ (hrc p), ?_⟩
  · unfold t
    field_simp
  · intro k hk
    obtain ⟨hkpos, hkc⟩ := hline (k * r p)
      (Finset.mem_image.mpr ⟨(k, p), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
    have he : (1 + k * t) * x = x + k * r p * d := by
      unfold t
      field_simp
    have hz : 0 < 1 + k * t := pos_of_mul_pos_left (he.symm ▸ hkpos) hx.le
    exact ⟨hz, near _ _ _ hz hx he hkc⟩

def Good (F : ℚ → G) (W : Set G) (x : ℚ) : Prop := 0 < x ∧ F x ∈ W

/-- The squared norm can be made close to the same c for every finite
collection of linear conditions, however small their tolerance. -/
def NormLimit (F : ℚ → G) (c : G) : Prop :=
  ∀ (S : Finset ℚ) (W V : Set G), W ∈ 𝓝 (1 : G) → V ∈ 𝓝 c →
    ∃ t : ℚ, 0 < t ∧ F (2*t) ∈ W ∧ (∀ k ∈ S, Good F W (1 + k*t)) ∧ F (1 + t^2) ∈ V

theorem norm_limit [CompactSpace G] (F : ℚ → G)
    (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a*b) = F a * F b) :
    ∃ c : G, NormLimit F c := by
  classical
  unfold NormLimit
  by_contra! h
  choose S W V hW hV bad using h
  obtain ⟨u, -, hu⟩ := isCompact_univ.elim_nhds_subcover V (fun c _ => hV c)
  have hw : (⋂ i : u, W i.val) ∈ 𝓝 (1 : G) := iInter_mem.2 (fun i => hW i.val)
  obtain ⟨t, ht, h₂, hk⟩ := small F mul (u.biUnion S) hw
  have hv := hu (Set.mem_univ (F (1 + t^2)))
  simp only [Set.mem_iUnion, exists_prop] at hv
  obtain ⟨i, hi, hit⟩ := hv
  have sub : (⋂ j : u, W j.val) ⊆ W i := fun _ hmem => Set.mem_iInter.1 hmem ⟨i, hi⟩
  refine bad i t ht (sub h₂) ?_ hit
  intro k hki
  obtain ⟨hp, hf⟩ := hk k (Finset.mem_biUnion.2 ⟨i, hi, hki⟩)
  exact ⟨hp, sub hf⟩

/-- A linear form with positive constant term preserves an open condition
on that term if the corresponding normalized factor is close enough to one. -/
theorem linear (F : ℚ → G) (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a*b) = F a * F b)
    {W : Set G} (hW : IsOpen W) {a : ℚ} (ha : Good F W a) :
    ∃ U ∈ 𝓝 (1 : G), ∀ b t : ℚ, Good F U (1 + b/a*t) → Good F W (a + b*t) := by
  have hn : (fun z => F a * z) ⁻¹' W ∈ 𝓝 (1 : G) :=
    (hW.preimage (continuous_const.mul continuous_id)).mem_nhds (by
      change F a * 1 ∈ W
      rw [mul_one]
      exact ha.2)
  refine ⟨_, hn, fun b t h => ?_⟩
  have he : a + b*t = a * (1 + b/a*t) := by
    field_simp [ha.1.ne']
  rw [he]
  refine ⟨mul_pos ha.1 h.1, ?_⟩
  rw [mul _ _ ha.1 h.1]
  exact h.2

/-- Multiply x + i y by 1 + i t. The four linear factors of the legs
stay in W, and the squared norm gains a factor close to c. -/
theorem rotate (F : ℚ → G) (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a*b) = F a * F b)
    {c : G} (hc : NormLimit F c) {W V : Set G} (hW : IsOpen W) (hV : IsOpen V)
    {x y : ℚ} (hx : Good F W x) (hy : Good F W (2*y))
    (hm : Good F W (x-y)) (hp : Good F W (x+y)) (hz : F (x^2+y^2) * c ∈ V) :
    ∃ a b : ℚ, Good F W a ∧ Good F W (2*b) ∧ Good F W (a-b) ∧ Good F W (a+b) ∧
      F (a^2+b^2) ∈ V := by
  obtain ⟨U₁, hu₁, h₁⟩ := linear F mul hW hx
  obtain ⟨U₂, hu₂, h₂⟩ := linear F mul hW hy
  obtain ⟨U₃, hu₃, h₃⟩ := linear F mul hW hm
  obtain ⟨U₄, hu₄, h₄⟩ := linear F mul hW hp
  have hn : (fun z => F (x^2+y^2) * z) ⁻¹' V ∈ 𝓝 c :=
    (hV.preimage (continuous_const.mul continuous_id)).mem_nhds hz
  let S : Finset ℚ := {-y/x, (2*x)/(2*y), -(x+y)/(x-y), (x-y)/(x+y)}
  obtain ⟨t, _, _, h, ht⟩ := hc S _ _ (inter_mem hu₁ (inter_mem hu₂ (inter_mem hu₃ hu₄))) hn
  refine ⟨x + -y*t, y + x*t, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := h (-y/x) (by simp [S])
    exact h₁ (-y) t ⟨hl.1, hl.2.1⟩
  · have hl := h ((2*x)/(2*y)) (by simp [S])
    rw [show 2*(y + x*t) = 2*y + 2*x*t by ring]
    exact h₂ (2*x) t ⟨hl.1, hl.2.2.1⟩
  · have hl := h (-(x+y)/(x-y)) (by simp [S])
    rw [show x + -y*t - (y + x*t) = x-y + -(x+y)*t by ring]
    exact h₃ (-(x+y)) t ⟨hl.1, hl.2.2.2.1⟩
  · have hl := h ((x-y)/(x+y)) (by simp [S])
    rw [show x + -y*t + (y + x*t) = x+y + (x-y)*t by ring]
    exact h₄ (x-y) t ⟨hl.1, hl.2.2.2.2⟩
  · have hx' := hx.1
    rw [show (x + -y*t)^2 + (y + x*t)^2 = (x^2+y^2)*(1+t^2) by ring,
      mul _ _ (by positivity) (by positivity)]
    exact ht

/-- For every positive exponent we can hit any open neighborhood of the
corresponding power of c, with the same W for all four factors. -/
theorem iterate_norm (F : ℚ → G) (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a*b) = F a * F b)
    {c : G} (hc : NormLimit F c) {W : Set G} (hW : IsOpen W) (h1 : (1 : G) ∈ W)
    (n : ℕ) {V : Set G} (hV : IsOpen V) (hn : c^(n+1) ∈ V) :
    ∃ x y : ℚ, Good F W x ∧ Good F W (2*y) ∧ Good F W (x-y) ∧ Good F W (x+y) ∧
      F (x^2+y^2) ∈ V := by
  induction n generalizing V with
  | zero =>
    simp only [zero_add, pow_one] at hn
    obtain ⟨t, ht, htw, hk, hv⟩ :=
      hc {-1, 1} W V (hW.mem_nhds h1) (hV.mem_nhds hn)
    have hf : F 1 = 1 := by
      have h := mul 1 1 one_pos one_pos
      rw [one_mul] at h
      exact (mul_left_cancel (show F 1 * F 1 = F 1 * 1 by rw [mul_one, ← h]))
    refine ⟨1, t, ⟨one_pos, hf.symm ▸ h1⟩, ⟨by positivity, htw⟩, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using hk (-1) (by simp)
    · simpa using hk 1 (by simp)
    · simpa using hv
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨x, y, hx, hy, hm, hp, hz⟩ :=
      ih (V := (fun z => z * c) ⁻¹' V) (hV.preimage (continuous_id.mul continuous_const)) hn
    exact rotate F mul hc hW hV hx hy hm hp hz

/-- Euclid's formula over the positive rationals. Each leg is a product
of two of the controlled factors, and the hypotenuse is the squared norm. -/
theorem rational_triple [CompactSpace G] [FirstCountableTopology G]
    (F : ℚ → G) (mul : ∀ a b : ℚ, 0 < a → 0 < b → F (a*b) = F a * F b)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ a b c : ℚ, a^2 + b^2 = c^2 ∧ Good F U a ∧ Good F U b ∧ Good F U c := by
  obtain ⟨c, hc⟩ := norm_limit F mul
  obtain ⟨W, hW, h1, hWW⟩ := exists_open_nhds_one_mul_subset hU
  obtain ⟨n, hn, hpow⟩ := exists_pow_mem_nhds_one c (hW.mem_nhds h1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨x, y, hx, hy, hm, hp, hz⟩ := iterate_norm F mul hc hW h1 m hW hpow
  have prod {r s : ℚ} (hr : Good F W r) (hs : Good F W s) : Good F U (r*s) := by
    refine ⟨mul_pos hr.1 hs.1, ?_⟩
    rw [mul _ _ hr.1 hs.1]
    exact hWW (Set.mul_mem_mul hr.2 hs.2)
  have hx' := hx.1
  refine ⟨(x-y)*(x+y), x*(2*y), x^2+y^2, by ring, prod hm hp, prod hx hy, by positivity, ?_⟩
  simpa using hWW (Set.mul_mem_mul hz h1)

/-- A common integer denominator leaves both ratios unchanged. -/
theorem integer_triple [CompactSpace G] [FirstCountableTopology G] (f : ℕ+ →* G)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ a b c : ℕ+, (a : ℕ)^2 + (b : ℕ)^2 = (c : ℕ)^2 ∧
      f a / f c ∈ U ∧ f b / f c ∈ U := by
  obtain ⟨F, mul, hf⟩ := extend f
  obtain ⟨V, hV, hVU⟩ := exists_nhds_split_inv hU
  obtain ⟨x, y, z, h, hx, hy, hz⟩ := rational_triple F mul hV
  obtain ⟨a, b, c, d, hd, ha, hb, hc, habc⟩ := clearTriple x y z hx.1 hy.1 hz.1 h
  refine ⟨a, b, c, habc, ?_⟩
  rw [← hf a, ← hf b, ← hf c, ha, hb, hc, mul _ _ hd hx.1, mul _ _ hd hy.1, mul _ _ hd hz.1,
    mul_div_mul_left_eq_div, mul_div_mul_left_eq_div]
  exact ⟨hVU _ hx.2 _ hz.2, hVU _ hy.2 _ hz.2⟩

end Astra

theorem OMA.solution : OMA.R_arxiv_2607_04903_R1.H2 := by
  intro e g _ U hU h1
  let f : ℕ+ →* (Fin e → Circle) := MonoidHom.pi g
  have h : Set.pi Set.univ (fun _ : Fin e => U) ∈ 𝓝 (1 : Fin e → Circle) :=
    set_pi_mem_nhds Set.finite_univ (fun _ _ => hU.mem_nhds h1)
  obtain ⟨a, b, c, habc, ha, hb⟩ := Astra.integer_triple f h
  exact ⟨a, b, c, habc, fun j => ⟨ha j (Set.mem_univ j), hb j (Set.mem_univ j)⟩⟩
