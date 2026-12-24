import FormalConjectures.GreensOpenProblems.«17»

/-!
# Restricted progressions via an explicit cubic integral

Put M = 3ⁿ and p = 200(n+1)M². For weights w in the unit M-cube let
E(w) = ∑ wᵢ³ + 6 ∑ wₓ w_{x+d} w_{x+2d}, where the second sum runs
over x in the ternary cube and d over all nonzero binary directions.
Let R(w) = (∑ wᵢ)³ / E(w), assigning value zero at the origin.
The density scale in this answer is the square root of the Lᵖ norm
of R divided by M. It involves only the indicated sums, powers and
a bounded integral, with no extremization or progression-free set test.

Write r for the extremal cardinality in the question. We prove

* R ≤ r² everywhere on the cube, with equality attained.
* The square root of its Lᵖ norm lies between (1 − 1/(4M))r and r.
  Its ratio to r tends to 1, and nearest-integer rounding recovers r exactly.

For the sharp inequality, suppose a triple a,b,c has positive weights
with c heaviest. Pool the weights of a and b onto one of these vertices.
Average the two choices in proportion to their original weights. All
other triple contributions decrease or stay the same on average. The
selected triple saves 6 wₐw_b w_c, covering the entire increase of the
diagonal cubes. Repeating the better choice preserves mass and reduces
support down to an independent set, where a cubic mean inequality applies.

For the estimate from below, an indicator attaining equality has a
one-sided box of side δ = 1/(140M³) on which R ≥ (1−4t)r² for
t = 1/(20M). The explicit choice of p ensures (1+t)ᵖ δᴹ ≥ 1.

This is a quantitative analytic characterization of the density scale.
The integral still has exponential dimension and the moment order grows
as (n+1)9ⁿ. No efficient quadrature method or elementary expression in n
is claimed. In particular, pinning down elementary decay bounds for this
scale remains a separate problem.
-/

noncomputable section
namespace CubicDensity
open Finset

abbrev Triple (V : Type) := V × V × V

variable {V : Type} [DecidableEq V] [Fintype V]

def mass (w : V → ℝ) : ℝ := ∑ i, w i
def mono (w : V → ℝ) (e : Triple V) : ℝ := w e.1 * w e.2.1 * w e.2.2
def cubes (w : V → ℝ) : ℝ := ∑ i, w i ^ 3
def energy (E : Finset (Triple V)) (w : V → ℝ) : ℝ := cubes w + 6 * ∑ e ∈ E, mono w e
def supp (w : V → ℝ) : Finset V := univ.filter fun i => 0 < w i

omit [DecidableEq V] in
lemma mem_supp {w : V → ℝ} {i : V} : i ∈ supp w ↔ 0 < w i := by simp [supp]

def join (w : V → ℝ) (a b i : V) : ℝ :=
  if i = a then w a + w b else if i = b then 0 else w i

omit [Fintype V] in
lemma join_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (a b i : V) :
    0 ≤ join w a b i := by
  have := hw i
  have := hw a
  have := hw b
  unfold join; split_ifs <;> positivity

lemma supp_join {w : V → ℝ} {a b : V} (hab : a ≠ b) (ha : 0 < w a) (hb : 0 < w b) :
    (supp (join w a b)).card < (supp w).card := by
  apply card_lt_card
  constructor
  · intro i hi
    rw [mem_supp,join] at hi
    rw [mem_supp]
    split_ifs at hi <;> grind
  · intro h
    have := h (show b ∈ supp w by simp [supp,hb])
    rw [mem_supp] at this
    simp [join,Ne.symm hab] at this

lemma join_sum (f : ℝ → ℝ) (hf : f 0 = 0) (w : V → ℝ) {a b : V} (hab : a ≠ b) :
    (∑ i, f (join w a b i)) =
      (∑ i, f (w i)) + f (w a+w b) - f (w a) - f (w b) := by
  have h (i : V) : f (join w a b i) =
      f (w i) + (if a = i then f (w a+w b)-f (w a) else 0) -
        (if b = i then f (w b) else 0) := by
    by_cases h : a = i
    · subst i; simp [join,Ne.symm hab]
    by_cases h' : b = i
    · subst i; simp [join,h,hf,Ne.symm h]
    simp [join,h,h',Ne.symm h,Ne.symm h']
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq]
  simp
  ring

lemma mass_join (w : V → ℝ) {a b : V} (hab : a ≠ b) : mass (join w a b) = mass w := by
  rw [mass,join_sum (fun x => x) rfl w hab,mass]
  ring

lemma cubes_join (w : V → ℝ) {a b : V} (hab : a ≠ b) :
    cubes (join w a b) = cubes w + 3 * w a * w b * (w a+w b) := by
  rw [cubes,join_sum (fun x => x^3) (by norm_num) w hab,cubes]
  ring

omit [Fintype V] in
lemma join_pair {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) :
    w a * (join w a b x * join w a b y) + w b * (join w b a x * join w b a y) ≤
      (w a+w b) * (w x * w y) := by
  by_cases hxa : x = a
  · subst x
    by_cases hyb : y = b
    · subst y
      simp only [join, if_pos, if_neg hab, if_neg (Ne.symm hab)]
      nlinarith [mul_nonneg (add_nonneg (hw a) (hw b)) (mul_nonneg (hw a) (hw b))]
    simp [join,hab,Ne.symm hxy,hyb]
    exact le_of_eq (by ring)
  by_cases hxb : x = b
  · subst x
    by_cases hya : y = a
    · subst y
      simp only [join, if_pos, if_neg hab, if_neg (Ne.symm hab)]
      nlinarith [mul_nonneg (add_nonneg (hw a) (hw b)) (mul_nonneg (hw a) (hw b))]
    simp [join,Ne.symm hab,Ne.symm hxy,hya]
    exact le_of_eq (by ring)
  unfold join
  split_ifs <;> first | (exfalso; grind) | (subst_vars; exact le_of_eq (by ring))

omit [Fintype V] in
lemma join_triple {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {a b x y z : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w a * mono (join w a b) (x,y,z) + w b * mono (join w b a) (x,y,z) ≤
      (w a+w b) * mono w (x,y,z) := by
  simp only [mono]
  rcases (show (z ≠ a ∧ z ≠ b) ∨ (x ≠ a ∧ x ≠ b) ∨ (y ≠ a ∧ y ≠ b) by grind) with h|h|h
  · have hz : join w a b z = w z := by simp [join,h]
    have hz' : join w b a z = w z := by simp [join,h]
    rw [hz,hz']
    linarith [mul_le_mul_of_nonneg_right (join_pair hw hab hxy) (hw z)]
  · have hx : join w a b x = w x := by simp [join,h]
    have hx' : join w b a x = w x := by simp [join,h]
    rw [hx,hx']
    linarith [mul_le_mul_of_nonneg_right (join_pair hw hab hyz) (hw x)]
  · have hy : join w a b y = w y := by simp [join,h]
    have hy' : join w b a y = w y := by simp [join,h]
    rw [hy,hy']
    linarith [mul_le_mul_of_nonneg_right (join_pair hw hab hxz) (hw y)]

def Distinct (E : Finset (Triple V)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

lemma join_energy {w : V → ℝ} {E : Finset (Triple V)} (hE : Distinct E)
    (hw : ∀ i, 0 ≤ w i) {a b c : V} (he : (a,b,c) ∈ E)
    (ha : 0 < w a) (hb : 0 < w b) (hc : w a ≤ w c) (hc' : w b ≤ w c) :
    energy E (join w a b) ≤ energy E w ∨ energy E (join w b a) ≤ energy E w := by
  have hab : a ≠ b := (hE _ he).1
  have h := sum_le_sum (s := E.erase (a,b,c)) (fun e h => join_triple hw hab
    (hE e (mem_of_mem_erase h)).1 (hE e (mem_of_mem_erase h)).2.1 (hE e (mem_of_mem_erase h)).2.2)
  simp only [Prod.mk.eta, sum_add_distrib, ← mul_sum] at h
  have hz : mono (join w a b) (a,b,c) = 0 := by simp [mono,join,Ne.symm hab]
  have hz' : mono (join w b a) (a,b,c) = 0 := by simp [mono,join,hab]
  have hs (u) : ∑ e ∈ E.erase (a,b,c), mono u e =
      (∑ e ∈ E, mono u e) - mono u (a,b,c) := sum_erase_eq_sub he
  rw [hs,hs,hs,hz,hz'] at h
  have hbound : w a * energy E (join w a b) + w b * energy E (join w b a) ≤
      (w a + w b) * energy E w := by
    have he' : mono w (a,b,c) = w a*w b*w c := rfl
    rw [he'] at h
    unfold energy
    rw [cubes_join w hab,cubes_join w hab.symm]
    have hle : 0 ≤ (w a+w b)*w a*w b*(2*w c-w a-w b) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  by_contra! hn
  linarith [mul_lt_mul_of_pos_left hn.1 ha, mul_lt_mul_of_pos_left hn.2 hb]

end CubicDensity
end

/- Cyclic edges and reduction to independent support. -/

noncomputable section
namespace CubicDensity
open Finset

def size (n : ℕ) : ℕ := 3 ^ n
def dirs (n : ℕ) := (univ : Finset (𝔽₃ n)).filter fun d => d ≠ 0 ∧ ∀ i, d i = 0 ∨ d i = 1
def edges (n : ℕ) : Finset (Triple (𝔽₃ n)) :=
  ((univ : Finset (𝔽₃ n)) ×ˢ dirs n).image fun p => (p.1,p.1+p.2,p.1+2•p.2)

variable {n : ℕ}

lemma size_card (n : ℕ) : Fintype.card (𝔽₃ n) = size n := by
  simp [𝔽₃,𝔽,ZMod.card,size]

lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

lemma edges_card (n : ℕ) : (edges n).card ≤ (size n)^2 := by
  unfold edges
  apply card_image_le.trans
  rw [card_product,card_univ,size_card,sq]
  exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq (size_card n))

lemma mem_edges (x : 𝔽₃ n) {d : 𝔽₃ n} (hd : d ∈ dirs n) :
    (x,x+d,x+2•d) ∈ edges n :=
  mem_image.mpr ⟨(x,d),mem_product.mpr ⟨mem_univ _,hd⟩,rfl⟩

lemma triple_zero (d : 𝔽₃ n) : d+d+d = 0 := by
  funext i
  exact (show ∀ z : ZMod 3, z+z+z = 0 by decide) (d i)

lemma distinct_edges (n : ℕ) : Distinct (edges n) := by
  rintro e he
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp he
  have hd : d ≠ 0 := (mem_filter.mp (mem_product.mp h).2).2.1
  change x ≠ x+d ∧ x ≠ x+2•d ∧ x+d ≠ x+2•d
  rw [two_smul,← add_assoc]
  refine ⟨by simpa using hd, ?_, by simpa using hd⟩
  rw [add_assoc]
  intro h
  have hz : d+d = 0 := by simpa using h.symm
  have := triple_zero d
  rw [hz,zero_add] at this
  exact hd this

lemma rot {a b c : 𝔽₃ n} (h : (a,b,c) ∈ edges n) : (b,c,a) ∈ edges n := by
  obtain ⟨⟨x,d⟩,hd,h⟩ := mem_image.mp h
  change (x,x+d,x+2•d) = (a,b,c) at h
  obtain rfl : x = a := (Prod.mk.inj h).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj h).2
  have h' : x+d+2•d = x := by
    rw [two_smul,add_assoc,← add_assoc d, triple_zero,add_zero]
  have h'' := mem_edges (x+d) (mem_product.mp hd).2
  rw [h'] at h''
  simpa only [two_smul,add_assoc] using h''

lemma edge_inside {A : Finset (𝔽₃ n)} (h : Green17.HasRestrictedAP A) :
    ∃ a b c, (a,b,c) ∈ edges n ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A := by
  obtain ⟨x,d,hd,hd',hx,hy,hz⟩ := h
  exact ⟨_,_,_,mem_edges x (mem_filter.mpr ⟨mem_univ _,hd,hd'⟩),hx,hy,hz⟩

lemma edge_outside {A : Finset (𝔽₃ n)} (h : ¬ Green17.HasRestrictedAP A)
    {e : Triple (𝔽₃ n)} (he : e ∈ edges n) :
    e.1 ∉ A ∨ e.2.1 ∉ A ∨ e.2.2 ∉ A := by
  obtain ⟨⟨x,d⟩,hd,rfl⟩ := mem_image.mp he
  obtain ⟨h1,h2⟩ := (mem_filter.mp (mem_product.mp hd).2).2
  by_contra! hn
  exact h ⟨x,d,h1,h2,hn⟩

lemma compress {w : 𝔽₃ n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : Green17.HasRestrictedAP (supp w)) :
    ∃ u, (∀ i, 0 ≤ u i) ∧ mass u = mass w ∧ energy (edges n) u ≤ energy (edges n) w ∧
      (supp u).card < (supp w).card := by
  obtain ⟨a,b,c,he,ha,hb,hc⟩ := edge_inside h
  rw [mem_supp] at ha hb hc
  suffices ∃ x y z, (x,y,z) ∈ edges n ∧ 0 < w x ∧ 0 < w y ∧ w x ≤ w z ∧ w y ≤ w z by
    obtain ⟨x,y,z,hxyz,hx,hy,hxz,hyz⟩ := this
    have hxy : x ≠ y := (distinct_edges n _ hxyz).1
    rcases join_energy (distinct_edges n) hw hxyz hx hy hxz hyz with h'|h'
    · exact ⟨_,join_nonneg hw x y,mass_join w hxy,h',supp_join hxy hx hy⟩
    · exact ⟨_,join_nonneg hw y x,mass_join w hxy.symm,h',supp_join hxy.symm hy hx⟩
  rcases le_total (w a) (w b) with hab|hab
  · rcases le_total (w b) (w c) with hbc|hbc
    · exact ⟨a,b,c,he,ha,hb,hab.trans hbc,hbc⟩
    · exact ⟨c,a,b,rot (rot he),hc,ha,hbc,hab⟩
  · rcases le_total (w a) (w c) with hac|hac
    · exact ⟨a,b,c,he,ha,hb,hac,hab.trans hac⟩
    · exact ⟨b,c,a,rot he,hb,hc,hab,hac⟩

def sizes (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Finset (𝔽₃ n), A.card = k ∧ ¬ Green17.HasRestrictedAP A}

lemma sizes_bound {k : ℕ} (h : k ∈ sizes n) : k ≤ size n := by
  obtain ⟨A,rfl,-⟩ := h
  exact (card_le_univ A).trans_eq (size_card n)

lemma sizes_bdd (n : ℕ) : BddAbove (sizes n) := ⟨size n,fun _ h => sizes_bound h⟩

lemma sizes_one (n : ℕ) : 1 ∈ sizes n := by
  refine ⟨{0},card_singleton _,?_⟩
  intro h
  obtain ⟨a,b,c,he,ha,hb,-⟩ := edge_inside h
  exact (distinct_edges n _ he).1 ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)

lemma max_mem (n : ℕ) : Green17.maxFree n ∈ sizes n :=
  Nat.sSup_mem ⟨1,sizes_one n⟩ (sizes_bdd n)

lemma card_bound {A : Finset (𝔽₃ n)} (h : ¬ Green17.HasRestrictedAP A) :
    A.card ≤ Green17.maxFree n := le_csSup (sizes_bdd n) ⟨A,rfl,h⟩

lemma max_ge (n : ℕ) : 1 ≤ Green17.maxFree n := le_csSup (sizes_bdd n) (sizes_one n)

lemma max_le (n : ℕ) : Green17.maxFree n ≤ size n := sizes_bound (max_mem n)

end CubicDensity
end

/- Sharp cubic inequality. -/

noncomputable section
namespace CubicDensity
open Finset

variable {n : ℕ} {w : 𝔽₃ n → ℝ}

lemma mass_nn (hw : ∀ i, 0 ≤ w i) : 0 ≤ mass w := sum_nonneg fun i _ => hw i

lemma cubes_nn (hw : ∀ i, 0 ≤ w i) : 0 ≤ cubes w :=
  sum_nonneg fun i _ => pow_nonneg (hw i) _

lemma cubes_le (hw : ∀ i, 0 ≤ w i) : cubes w ≤ energy (edges n) w := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by norm_num)
    (sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))

lemma cubic_mean (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : 0 < r)
    (hs : ((supp w).card : ℝ) ≤ r) : mass w ^ 3 ≤ r^2 * cubes w := by
  have hz (i) (hi : i ∉ supp w) : w i = 0 := by
    rw [mem_supp] at hi
    exact le_antisymm (not_lt.mp hi) (hw i)
  have h1 : ∑ i ∈ supp w, w i = mass w :=
    sum_subset (subset_univ _) (fun i _ hi => hz i hi)
  have h3 : ∑ i ∈ supp w, w i ^ 3 = cubes w :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [hz i hi])
  have hm := mass_nn hw
  have h : 0 ≤ ∑ i ∈ supp w, (r^3 * w i^3 - 3*r*mass w^2 * w i + 2*mass w^3) := by
    apply sum_nonneg
    intro i _
    have := hw i
    have : 0 ≤ (r*w i-mass w)^2 * (r*w i+2*mass w) := by positivity
    linarith
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h1,h3,sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hm 3)]

lemma sharp {w : 𝔽₃ n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    mass w ^ 3 ≤ (Green17.maxFree n : ℝ)^2 * energy (edges n) w := by
  by_cases hs : Green17.HasRestrictedAP (supp w)
  · obtain ⟨u,hu,hm,he,hc⟩ := compress hw hs
    rw [← hm]
    exact (sharp hu).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hr : (1 : ℝ) ≤ Green17.maxFree n := by exact_mod_cast max_ge n
  exact (cubic_mean hw (by linarith : (0 : ℝ) < Green17.maxFree n)
    (by exact_mod_cast card_bound hs)).trans (mul_le_mul_of_nonneg_left (cubes_le hw) (by positivity))
termination_by (supp w).card

def fitness (n : ℕ) (w : 𝔽₃ n → ℝ) := mass w ^ 3 / energy (edges n) w

lemma fitness_nn (hw : ∀ i, 0 ≤ w i) : 0 ≤ fitness n w :=
  div_nonneg (pow_nonneg (mass_nn hw) 3) ((cubes_nn hw).trans (cubes_le hw))

lemma fitness_le (hw : ∀ i, 0 ≤ w i) : fitness n w ≤ (Green17.maxFree n : ℝ)^2 := by
  unfold fitness
  rcases ((cubes_nn hw).trans (cubes_le hw)).eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  exact (div_le_iff₀ h).mpr (sharp hw)

end CubicDensity
end

/- Equality and stability near an indicator. -/

noncomputable section
namespace CubicDensity
open Finset

def tau (n : ℕ) : ℝ := (20 * (size n : ℝ))⁻¹
def radius (n : ℕ) : ℝ := (140 * (size n : ℝ)^3)⁻¹

lemma size_ge (n : ℕ) : (1 : ℝ) ≤ size n := by
  exact_mod_cast size_pos n

lemma tau_pos (n : ℕ) : 0 < tau n := by have := size_pos n; unfold tau; positivity

lemma tau_bound (n : ℕ) : tau n ≤ 1/20 := by
  unfold tau
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [size_ge n])

lemma radius_pos (n : ℕ) : 0 < radius n := by
  have := size_pos n; unfold radius; positivity

lemma radius_eq (n : ℕ) : 7 * (size n : ℝ)^2 * radius n = tau n := by
  have := size_pos n
  unfold radius tau
  field_simp
  ring

lemma radius_le (n : ℕ) : radius n ≤ tau n := by
  rw [← radius_eq]
  exact le_mul_of_one_le_left (radius_pos n).le (by nlinarith [size_ge n])

variable {n : ℕ} {A : Finset (𝔽₃ n)} {w : 𝔽₃ n → ℝ} {d : ℝ}

def cube (n : ℕ) : Set (𝔽₃ n → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)
def box (A : Finset (𝔽₃ n)) (d : ℝ) : Set (𝔽₃ n → ℝ) :=
  Set.Icc (fun i => if i ∈ A then 1-d else 0) (fun i => if i ∈ A then 1 else d)

lemma box_sub (A : Finset (𝔽₃ n)) (hd : d ≤ 1) : box A d ⊆ cube n := by
  intro w hw
  constructor
  · intro i
    apply le_trans _ (hw.1 i)
    dsimp; split <;> linarith
  · intro i
    apply le_trans (hw.2 i)
    dsimp; split <;> linarith

lemma mass_box (hw : w ∈ box A d) (hd : d ≤ 1) :
    (1-d) * A.card ≤ mass w := by
  calc
    _ = ∑ _i ∈ A, (1-d) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ A, w i := sum_le_sum fun i hi => by simpa [hi] using hw.1 i
    _ ≤ mass w := sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun i _ _ => (box_sub A hd hw).1 i)

lemma cubes_box (hw : w ∈ box A d) (hd : d ≤ 1) :
    cubes w ≤ A.card + (size n : ℝ) * d := by
  have hc := box_sub A hd hw
  have h (i : 𝔽₃ n) : w i ^ 3 ≤ (if i ∈ A then (1 : ℝ) else 0) + d := by
    have hi : 0 ≤ w i := hc.1 i
    have hi' : w i ≤ 1 := hc.2 i
    have hu := hw.2 i
    have hl := hw.1 i
    have hh : w i ^ 3 ≤ w i :=
      calc
        _ = w i * w i * w i := by ring
        _ ≤ 1 * 1 * w i := by gcongr
        _ = _ := by ring
    by_cases ha : i ∈ A <;> simp [ha] at hu hl ⊢ <;> linarith
  apply (sum_le_sum (s := univ) fun i _ => h i).trans_eq
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  simp [size]

lemma mono_box (hw : w ∈ box A d) (hd : d ≤ 1)
    (ha : ¬ Green17.HasRestrictedAP A) {e : Triple (𝔽₃ n)} (he : e ∈ edges n) :
    mono w e ≤ d := by
  have hc := box_sub A hd hw
  have lo (i : 𝔽₃ n) : 0 ≤ w i := hc.1 i
  have hi (i : 𝔽₃ n) : w i ≤ 1 := hc.2 i
  have small (i : 𝔽₃ n) (h : i ∉ A) : w i ≤ d := by simpa [h] using hw.2 i
  have h1 := lo e.1; have h2 := lo e.2.1; have h3 := lo e.2.2
  unfold mono
  rcases edge_outside ha he with h|h|h
  · apply le_trans _ (small _ h)
    nth_rw 2 [← mul_one (w e.1)]
    nth_rw 2 [← mul_one (w e.1)]
    gcongr <;> apply hi
  · have := mul_le_mul (mul_le_mul_of_nonneg_right (hi e.1) h2) (hi e.2.2) h3
      (by positivity)
    simpa using this.trans (by simpa using small _ h : 1 * w e.2.1 * 1 ≤ d)
  · have := mul_le_mul_of_nonneg_right (mul_le_mul (hi e.1) (hi e.2.1) h2 zero_le_one) h3
    exact this.trans (by simpa using small _ h)

lemma energy_box (hw : w ∈ box A d) (hd0 : 0 ≤ d) (hd : d ≤ 1)
    (ha : ¬ Green17.HasRestrictedAP A) :
    energy (edges n) w ≤ A.card + 7 * (size n : ℝ)^2 * d := by
  have he : ∑ e ∈ edges n, mono w e ≤ (size n : ℝ)^2 * d := by
    apply (sum_le_sum fun e he => mono_box hw hd ha he).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast edges_card n) hd0
  have hs : (size n : ℝ) ≤ (size n : ℝ)^2 := by nlinarith [size_ge n]
  unfold energy
  linarith [cubes_box hw hd,mul_le_mul_of_nonneg_right hs hd0]

lemma box_fitness {t : ℝ} (hw : w ∈ box A d) (h0 : 0 ≤ d) (ht : t ≤ 1/20)
    (hdt : d ≤ t) (hdt' : 7*(size n : ℝ)^2*d ≤ t) (ha : ¬ Green17.HasRestrictedAP A)
    (hc : A.card = Green17.maxFree n) :
    (1-4*t) * (Green17.maxFree n : ℝ)^2 ≤ fitness n w := by
  have hr : (1 : ℝ) ≤ A.card := by rw [hc]; exact_mod_cast max_ge n
  have h1 : d ≤ 1 := by linarith
  have hw' : ∀ i, 0 ≤ w i := (box_sub A h1 hw).1
  have hm : (1-t) * A.card ≤ mass w :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (mass_box hw h1)
  have hm' : 0 < mass w := lt_of_lt_of_le
    (mul_pos (by linarith : 0 < 1-t) (by linarith : 0 < (A.card : ℝ))) hm
  have he : 0 < energy (edges n) w := by
    by_contra! hn
    have := (sharp hw').trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
    exact (not_lt_of_ge this) (pow_pos hm' 3)
  have hu : energy (edges n) w ≤ (1+t)*A.card := by
    linarith [energy_box hw h0 h1 ha, le_mul_of_one_le_right (by linarith : 0 ≤ t) hr]
  unfold fitness
  rw [← hc,le_div_iff₀ he]
  have h4 : 0 ≤ 1-4*t := by linarith
  have h5 : (1-4*t)*(1+t) ≤ (1-t)^3 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
  calc
    _ ≤ (1-4*t) * (A.card : ℝ)^2 * ((1+t)*A.card) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (1-4*t)*(1+t) * (A.card : ℝ)^3 := by ring
    _ ≤ (1-t)^3 * (A.card : ℝ)^3 := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = ((1-t)*A.card)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hm 3

lemma attained (n : ℕ) : ∃ w ∈ cube n, fitness n w = (Green17.maxFree n : ℝ)^2 := by
  obtain ⟨A,hc,ha⟩ := max_mem n
  let u (i : 𝔽₃ n) : ℝ := if i ∈ A then 1 else 0
  have hu : u ∈ box A 0 := by
    constructor <;> intro i <;> simp [u]
  have hh := box_sub A (by norm_num : (0 : ℝ) ≤ 1) hu
  refine ⟨u,hh,le_antisymm (fitness_le hh.1) ?_⟩
  simpa using box_fitness (t := 0) hu le_rfl (by norm_num) le_rfl (by simp) ha hc

end CubicDensity
end

/- A finite-order moment and explicit two-sided estimates. -/

noncomputable section
namespace CubicDensity
open Finset MeasureTheory Filter

def order (n : ℕ) := 200 * (n+1) * (size n)^2

def moment (n : ℕ) : ℝ := ∫ w in cube n, (fitness n w)^(order n)

lemma cube_vol (n : ℕ) : volume.real (cube n) = 1 := by
  rw [measureReal_def,cube,Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  simp

lemma box_vol {n : ℕ} (A : Finset (𝔽₃ n)) {d : ℝ} (hd : 0 ≤ d) :
    volume.real (box A d) = d ^ size n := by
  rw [measureReal_def,box,Real.volume_Icc_pi_toReal]
  · have h (i : 𝔽₃ n) :
        (if i ∈ A then 1 else d) - (if i ∈ A then 1-d else 0) = d := by
      split_ifs <;> ring
    simp_rw [h]
    rw [prod_const,card_univ,size_card]
  · intro i
    dsimp; split <;> linarith

lemma density_integrable (n : ℕ) :
    IntegrableOn (fun w => fitness n w ^ order n) (cube n) := by
  have hf : Measurable (fun w => fitness n w ^ order n) := by
    unfold fitness mass energy cubes mono
    fun_prop
  have h : IntegrableOn (fun _ => ((Green17.maxFree n : ℝ)^2) ^ order n)
      (cube n) volume := by
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply Integrable.mono' h hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube n) from measurableSet_Icc)] with w hw
  rw [Real.norm_of_nonneg (pow_nonneg (fitness_nn hw.1) _)]
  exact pow_le_pow_left₀ (fitness_nn hw.1) (fitness_le hw.1) _

lemma moment_nn (n : ℕ) : 0 ≤ moment n :=
  setIntegral_nonneg measurableSet_Icc (fun _ hw => pow_nonneg (fitness_nn hw.1) _)

lemma moment_upper (n : ℕ) : moment n ≤ ((Green17.maxFree n : ℝ)^2) ^ order n := by
  let C := ((Green17.maxFree n : ℝ)^2) ^ order n
  have h : IntegrableOn (fun _ => C) (cube n) volume := by
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply (setIntegral_mono_on (density_integrable n) h measurableSet_Icc
    (fun _ hw => pow_le_pow_left₀ (fitness_nn hw.1) (fitness_le hw.1) _)).trans_eq
  rw [setIntegral_const,cube_vol,one_smul]

lemma moment_lower (n : ℕ) :
    radius n ^ size n * ((1-4*tau n) * (Green17.maxFree n : ℝ)^2) ^ order n ≤ moment n := by
  obtain ⟨A,hc,ha⟩ := max_mem n
  let C := ((1-4*tau n) * (Green17.maxFree n : ℝ)^2) ^ order n
  have hd := (radius_le n).trans ((tau_bound n).trans (by norm_num : (1:ℝ)/20 ≤ 1))
  have hsub := box_sub A hd
  have hf := density_integrable n
  have h : IntegrableOn (fun _ => C) (box A (radius n)) volume := by
    unfold box; exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  calc
    _ = ∫ _w in box A (radius n), C := by
      rw [setIntegral_const,box_vol A (radius_pos n).le,smul_eq_mul]
    _ ≤ ∫ w in box A (radius n), fitness n w ^ order n := by
      apply setIntegral_mono_on h (hf.mono_set hsub) measurableSet_Icc
      intro w hw
      have h0 : 0 ≤ 1-4*tau n := by linarith [tau_bound n]
      exact pow_le_pow_left₀ (by positivity) (box_fitness hw (radius_pos n).le
        (tau_bound n) (radius_le n) (radius_eq n).le ha hc) _
    _ ≤ moment n := by
      apply setIntegral_mono_set hf _ (Filter.Eventually.of_forall fun _ h => hsub h)
      filter_upwards [ae_restrict_mem (show MeasurableSet (cube n) from measurableSet_Icc)] with w hw
      exact pow_nonneg (fitness_nn hw.1) _

end CubicDensity
end

/- Choosing the exponent and extracting the estimate. -/

noncomputable section
namespace CubicDensity
open Filter

lemma order_pos (n : ℕ) : 0 < order n := by have := size_pos n; unfold order; positivity

lemma tau_exact (n : ℕ) : (20 * (size n : ℝ)) * tau n = 1 := by
  have := size_pos n
  unfold tau; exact mul_inv_cancel₀ (by positivity)

lemma radius_pow (n : ℕ) : 140 * (size n : ℝ)^3 ≤ (2:ℝ)^(10*(n+1)) := by
  rw [pow_mul,pow_succ (2^10 : ℝ) n,mul_comm]
  unfold size
  push_cast
  rw [← pow_mul,mul_comm n,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)^3 ≤ 2^10) n) (by norm_num)
    (by norm_num) (by positivity)

lemma contact (n : ℕ) : 1 ≤ radius n ^ size n * (1+tau n) ^ order n := by
  have h2 : 2 ≤ (1+tau n)^(20 * size n) := by
    have h := one_add_mul_le_pow (by linarith [tau_pos n] : -2 ≤ tau n) (20 * size n)
    push_cast at h
    linarith [tau_exact n]
  have h3 : (140 * (size n : ℝ)^3) ^ size n ≤ (1+tau n) ^ order n := by
    have h4 := (radius_pow n).trans (pow_le_pow_left₀ (by norm_num) h2 (10*(n+1)))
    have h5 := pow_le_pow_left₀ (by positivity) h4 (size n)
    rw [← pow_mul,← pow_mul, show 20 * size n * (10 * (n+1) * size n) = order n by
      unfold order; ring] at h5
    exact h5
  have := size_pos n
  unfold radius
  rw [inv_pow,inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr h3

lemma lower_pow (n : ℕ) :
    ((1-5*tau n) * (Green17.maxFree n : ℝ)^2) ^ order n ≤ moment n := by
  have ht := tau_bound n
  have ht0 := tau_pos n
  have h1 : 0 ≤ 1-5*tau n := by linarith
  have hh : (1+tau n) * (1-5*tau n) ≤ 1-4*tau n := by nlinarith
  let x := (Green17.maxFree n : ℝ)^2
  have hx : 0 ≤ x := by unfold x; positivity
  apply le_trans _ (moment_lower n)
  calc
    _ ≤ (radius n^size n * (1+tau n)^order n) * ((1-5*tau n)*x)^order n :=
      le_mul_of_one_le_left (by positivity) (contact n)
    _ = radius n^size n * ((1+tau n)*(1-5*tau n)*x)^order n := by
      rw [mul_assoc,← mul_pow,← mul_assoc (1+tau n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hh hx) _) (pow_nonneg (radius_pos n).le _)

def estimate (n : ℕ) : ℝ := Real.sqrt ((moment n)^((order n : ℝ)⁻¹))

lemma estimate_nn (n : ℕ) : 0 ≤ estimate n := Real.sqrt_nonneg _

lemma estimate_le (n : ℕ) : estimate n ≤ Green17.maxFree n := by
  have h := (order_pos n).ne'
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_of_pow_le_pow_left₀ h (by positivity) ?_⟩
  rw [Real.rpow_inv_natCast_pow (moment_nn n) h]
  exact moment_upper n

lemma estimate_ge (n : ℕ) : (1-5*tau n) * Green17.maxFree n ≤ estimate n := by
  have h := (order_pos n).ne'
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  have h2 : (1-5*tau n)^2 ≤ 1-5*tau n :=
    by nlinarith [tau_bound n,tau_pos n]
  apply (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans
  apply le_of_pow_le_pow_left₀ h (Real.rpow_nonneg (moment_nn n) _)
  rw [Real.rpow_inv_natCast_pow (moment_nn n) h]
  exact lower_pow n

lemma error_le (n : ℕ) : Green17.maxFree n - estimate n ≤ 1 / 4 := by
  have ht := tau_pos n
  have hm : (Green17.maxFree n : ℝ) ≤ size n := by exact_mod_cast max_le n
  linarith [estimate_ge n,mul_le_mul_of_nonneg_left hm ht.le,tau_exact n]

lemma round_exact (n : ℕ) : ⌊estimate n + 1/2⌋₊ = Green17.maxFree n := by
  have := estimate_nn n
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith [estimate_le n,error_le n]

lemma relative_limit :
    Tendsto (fun n => estimate n / Green17.maxFree n) atTop (nhds 1) := by
  have ht : Tendsto tau atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => (20 : ℝ) * 3 ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop
        (by norm_num)
    unfold tau size
    push_cast
    exact h.inv_tendsto_atTop
  have h' : Tendsto (fun n => 1-5*tau n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub (ht.const_mul 5)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
  · intro n
    have hm : (1:ℝ) ≤ Green17.maxFree n := by exact_mod_cast max_ge n
    exact (le_div_iff₀ (by linarith : (0:ℝ) < Green17.maxFree n)).mpr (estimate_ge n)
  · intro n
    have hm : (1:ℝ) ≤ Green17.maxFree n := by exact_mod_cast max_ge n
    exact (div_le_one (by linarith : (0:ℝ) < Green17.maxFree n)).mpr (estimate_le n)

end CubicDensity
end

/- The requested density estimate, before rounding. -/

open Filter Asymptotics CubicDensity

noncomputable def OMA.answer : ℕ → ℝ := fun n => estimate n / 3 ^ n

theorem OMA.solution :
    Green17.green_17.parts.i.answer = OMA.answer → type_of% @Green17.green_17.parts.i := by
  intro h
  rw [h]
  change (fun n : ℕ => (Green17.maxFree n : ℝ) / 3^n) =Θ[atTop]
    (fun n : ℕ => estimate n / 3^n)
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards with n
    have hm : (1 : ℝ) ≤ Green17.maxFree n := by exact_mod_cast max_ge n
    have := estimate_nn n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [error_le n]) (by positivity)
  · apply IsBigO.of_bound 1
    filter_upwards with n
    have := estimate_nn n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact div_le_div_of_nonneg_right (estimate_le n) (by positivity)
