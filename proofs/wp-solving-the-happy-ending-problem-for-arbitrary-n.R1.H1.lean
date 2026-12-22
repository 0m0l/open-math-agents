import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1
import Mathlib

/-!
The Erdős–Szekeres lower-bound construction uses binomially sized cup-and-cap
configurations. Separate the clusters along a parabola so that a convex subset
can use several points only in its first and last occupied clusters.
-/

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n
open scoped BigOperators Topology

namespace OMA.HappyEnding

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] private lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] private lemma point_one (x y : ℝ) : point x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

private def turn (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def XGeneral (S : Finset Plane) : Prop :=
  (∀ ⦃a b⦄, a ∈ S → b ∈ S → a 0 = b 0 → a = b) ∧
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → a 0 < b 0 → b 0 < c 0 → turn a b c ≠ 0

private def Cup (S : Finset Plane) : Prop :=
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → a 0 < b 0 → b 0 < c 0 → 0 < turn a b c

private def Cap (S : Finset Plane) : Prop :=
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → a 0 < b 0 → b 0 < c 0 → turn a b c < 0

private lemma collinear_turn_zero {s : Set Plane} (h : Collinear ℝ s)
    {a b c : Plane} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : turn a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).mp h
  obtain ⟨t, rfl⟩ := hv b hb
  obtain ⟨u, rfl⟩ := hv c hc
  simp only [turn, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma XGeneral.generalPosition {S : Finset Plane} (hS : XGeneral S) :
    GeneralPosition S := by
  intro T hTS hcard hcol
  -- The three-point extraction via `Finset.two_lt_card` is used in
  -- @julianibarz's proof of wp-no-three-in-line-problem.R1.H1.
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (show 2 < T.card by omega)
  have cut {p q r : Plane} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
      (hpq : p 0 < q 0) (hqr : q 0 < r 0) : False :=
    hS.2 (hTS hp) (hTS hq) (hTS hr) hpq hqr (collinear_turn_zero hcol hp hq hr)
  have hx (p q : Plane) (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) :
      p 0 < q 0 ∨ q 0 < p 0 :=
    lt_or_gt_of_ne (fun he => hne (hS.1 (hTS hp) (hTS hq) he))
  rcases hx a b ha hb hab with hab' | hba
  · rcases hx b c hb hc hbc with hbc' | hcb
    · exact cut ha hb hc hab' hbc'
    · rcases hx a c ha hc hac with hac' | hca
      · exact cut ha hc hb hac' hcb
      · exact cut hc ha hb hca hab'
  · rcases hx a c ha hc hac with hac' | hca
    · exact cut hb ha hc hba hac'
    · rcases hx b c hb hc hbc with hbc' | hcb
      · exact cut hb hc ha hbc' hca
      · exact cut hc hb ha hcb hba

private def height (a c : Plane) (x : ℝ) : ℝ :=
  a 1 + (x - a 0) * (c 1 - a 1) / (c 0 - a 0)

private lemma above_height {a b c : Plane} (hac : a 0 < c 0)
    (h : turn a b c ≤ 0) : height a c (b 0) ≤ b 1 := by
  rw [height, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (sub_pos.mpr hac)]
  simpa only [turn, sub_nonpos] using h

private lemma below_height {a b c : Plane} (hac : a 0 < c 0)
    (h : 0 ≤ turn a b c) : b 1 ≤ height a c (b 0) := by
  rw [height, add_comm, ← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr hac)]
  simpa only [turn, sub_nonneg] using h

private lemma point_height_mem {K : Set Plane} (hK : Convex ℝ K) {a c : Plane}
    (ha : a ∈ K) (hc : c ∈ K) {x : ℝ} (hax : a 0 < x) (hxc : x < c 0) :
    point x (height a c x) ∈ K := by
  have hd : 0 < c 0 - a 0 := sub_pos.mpr (hax.trans hxc)
  let t := (x - a 0) / (c 0 - a 0)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax.le) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h := hK ha hc (sub_nonneg.mpr ht₁) ht₀ (show 1 - t + t = 1 by ring)
  convert h using 1
  apply plane_ext <;>
    simp only [point_zero, point_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, height] <;>
    field_simp [hd.ne'] <;> ring

private lemma mem_of_vertical_interval {K : Set Plane} (hK : Convex ℝ K)
    {b : Plane} {u v : ℝ} (hu : point (b 0) u ∈ K) (hv : point (b 0) v ∈ K)
    (hub : u ≤ b 1) (hbv : b 1 ≤ v) : b ∈ K := by
  rcases (hub.trans hbv).eq_or_lt with huv | huv
  · have hb : b = point (b 0) u := plane_ext (by simp) (by simp; linarith)
    rwa [hb]
  have hd : 0 < v - u := sub_pos.mpr huv
  let t := (b 1 - u) / (v - u)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hub) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h := hK hu hv (sub_nonneg.mpr ht₁) ht₀ (show 1 - t + t = 1 by ring)
  convert h using 1
  apply plane_ext <;>
    simp only [point_zero, point_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t] <;>
    field_simp [hd.ne'] <;> ring

/-- Two chords at the same abscissa bound a vertical segment in the convex hull. -/
private lemma between_chords {T : Finset Plane} {p a b c d : Plane}
    (hT : ConvexPosition T) (hp : p ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T)
    (hap : a 0 < p 0) (hpb : p 0 < b 0) (hcp : c 0 < p 0) (hpd : p 0 < d 0)
    (hu : turn a p b ≤ 0) (hv : 0 ≤ turn c p d) : False := by
  classical
  let K := convexHull ℝ (↑(T.erase p) : Set Plane)
  have hK : Convex ℝ K := convex_convexHull _ _
  have memK {q : Plane} (hq : q ∈ T) (hne : q 0 ≠ p 0) : q ∈ K :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨fun h => hne (congrArg (fun r : Plane => r 0) h), hq⟩)
  apply hT p hp
  exact mem_of_vertical_interval hK
    (point_height_mem hK (memK ha hap.ne) (memK hb hpb.ne') hap hpb)
    (point_height_mem hK (memK hc hcp.ne) (memK hd hpd.ne') hcp hpd)
    (above_height (hap.trans hpb) hu) (below_height (hcp.trans hpd) hv)

private structure Limits (S : Finset Plane) (u v w : ℕ) : Prop where
  cup : ∀ ⦃T⦄, T ⊆ S → Cup T → T.card ≤ u
  cap : ∀ ⦃T⦄, T ⊆ S → Cap T → T.card ≤ v
  convex : ∀ ⦃T⦄, T ⊆ S → ConvexPosition T → T.card ≤ w

/-- Compress vertically faster than horizontally and translate to a point on the parabola. -/
private def place (t : ℝ) (i : ℕ) : Plane →ᵃ[ℝ] Plane where
  toFun p := point ((i : ℝ) + t * p 0) ((i : ℝ)^2 + t^2 * p 1)
  linear :=
    { toFun := fun p => point (t * p 0) (t^2 * p 1)
      map_add' := by
        intro p q
        apply plane_ext <;> simp only [point_zero, point_one, PiLp.add_apply] <;> ring
      map_smul' := by
        intro s p
        apply plane_ext <;> simp only [point_zero, point_one, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply] <;> ring }
  map_vadd' := by
    intro p v
    apply plane_ext <;> simp [vadd_eq_add, PiLp.add_apply] <;> ring

@[simp] private lemma place_zero (t : ℝ) (i : ℕ) (p : Plane) :
    place t i p 0 = (i : ℝ) + t * p 0 := rfl

@[simp] private lemma place_one (t : ℝ) (i : ℕ) (p : Plane) :
    place t i p 1 = (i : ℝ)^2 + t^2 * p 1 := rfl

private lemma place_injective {t : ℝ} (ht : 0 < t) (i : ℕ) :
    Function.Injective (place t i) := by
  intro p q h
  have h₀ := congrArg (fun r : Plane => r 0) h
  have h₁ := congrArg (fun r : Plane => r 1) h
  simp only [place_zero, place_one, add_right_inj] at h₀ h₁
  exact plane_ext (mul_left_cancel₀ ht.ne' h₀) (mul_left_cancel₀ (pow_pos ht 2).ne' h₁)

private lemma place_lt_iff {t : ℝ} (ht : 0 < t) (i : ℕ) (p q : Plane) :
    place t i p 0 < place t i q 0 ↔ p 0 < q 0 := by
  simp [mul_lt_mul_iff_right₀ ht]

private lemma place_turn (t : ℝ) (i : ℕ) (p q r : Plane) :
    turn (place t i p) (place t i q) (place t i r) = t^3 * turn p q r := by
  simp only [turn, place_zero, place_one]
  ring

private lemma XGeneral.image_place {S : Finset Plane} (hS : XGeneral S)
    {t : ℝ} (ht : 0 < t) (i : ℕ) : XGeneral (S.image (place t i)) := by
  constructor
  · intro p q hp hq he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    simp only [place_zero, add_right_inj] at he
    rw [hS.1 ha hb (mul_left_cancel₀ ht.ne' he)]
  · intro p q r hp hq hr hpq hqr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    rw [place_turn]
    exact mul_ne_zero (pow_pos ht 3).ne'
      (hS.2 ha hb hc ((place_lt_iff ht i a b).mp hpq) ((place_lt_iff ht i b c).mp hqr))

private lemma convexPosition_of_image {f : Plane →ᵃ[ℝ] Plane} (hf : Function.Injective f)
    {S : Finset Plane} (hS : ConvexPosition (S.image f)) : ConvexPosition S := by
  intro p hp hx
  apply hS (f p) (Finset.mem_image_of_mem _ hp)
  rw [← Finset.image_erase hf, Finset.coe_image, ← f.image_convexHull]
  exact ⟨p, hx, rfl⟩

private lemma Limits.image_place {S : Finset Plane} {u v w : ℕ} (hS : Limits S u v w)
    {t : ℝ} (ht : 0 < t) (i : ℕ) : Limits (S.image (place t i)) u v w := by
  have pull {T : Finset Plane} (hT : T ⊆ S.image (place t i)) :
      ∃ U ⊆ S, U.image (place t i) = T ∧ U.card = T.card := by
    obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hT
    exact ⟨U, hU, rfl, (Finset.card_image_of_injective U (place_injective ht i)).symm⟩
  constructor
  · intro T hT hc
    obtain ⟨U, hU, rfl, hcard⟩ := pull hT
    rw [← hcard]
    apply hS.cup hU
    intro p q r hp hq hr hpq hqr
    have h := hc (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
      (Finset.mem_image_of_mem _ hr) ((place_lt_iff ht i p q).mpr hpq)
      ((place_lt_iff ht i q r).mpr hqr)
    rw [place_turn] at h
    exact pos_of_mul_pos_right h (pow_pos ht 3).le
  · intro T hT hc
    obtain ⟨U, hU, rfl, hcard⟩ := pull hT
    rw [← hcard]
    apply hS.cap hU
    intro p q r hp hq hr hpq hqr
    have h := hc (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
      (Finset.mem_image_of_mem _ hr) ((place_lt_iff ht i p q).mpr hpq)
      ((place_lt_iff ht i q r).mpr hqr)
    rw [place_turn] at h
    exact neg_of_mul_neg_right h (pow_pos ht 3).le
  · intro T hT hc
    obtain ⟨U, hU, rfl, hcard⟩ := pull hT
    rw [← hcard]
    exact hS.convex hU (convexPosition_of_image (place_injective ht i) hc)

private structure Clustered {k : ℕ} (A : Fin k → Finset Plane) : Prop where
  separated : ∀ ⦃i j⦄, i < j → ∀ ⦃p q⦄, p ∈ A i → q ∈ A j → p 0 < q 0
  firstPair : ∀ ⦃i j⦄, i < j → ∀ ⦃p q r⦄,
    p ∈ A i → q ∈ A i → r ∈ A j → p 0 < q 0 → 0 < turn p q r
  lastPair : ∀ ⦃i j⦄, i < j → ∀ ⦃p q r⦄,
    p ∈ A i → q ∈ A j → r ∈ A j → q 0 < r 0 → turn p q r < 0
  distinct : ∀ ⦃i j l⦄, i < j → j < l → ∀ ⦃p q r⦄,
    p ∈ A i → q ∈ A j → r ∈ A l → 0 < turn p q r

private lemma turn_cycle (p q r : Plane) : turn p q r = turn q r p := by
  unfold turn
  ring

private lemma eventually_place_lt {i j : ℕ} (hij : i < j) (p q : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, place t i p 0 < place t j q 0 := by
  simp only [place_zero]
  apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
  simpa using (show (i : ℝ) < j by exact_mod_cast hij)

private lemma eventually_mixed_turn (i j : ℕ) {p q : Plane} (r : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → p 0 < q 0 →
      (i < j → 0 < turn (place t i p) (place t i q) (place t j r)) ∧
      (j < i → turn (place t i p) (place t i q) (place t j r) < 0) := by
  by_cases hpq : p 0 < q 0
  · let f (t : ℝ) :=
      (q 0 - p 0) * ((j : ℝ)^2 - (i : ℝ)^2 + t^2 * (r 1 - p 1)) -
        t * (q 1 - p 1) * ((j : ℝ) - (i : ℝ) + t * (r 0 - p 0))
    have hcont : Continuous f := by dsimp [f]; fun_prop
    have he (t : ℝ) : turn (place t i p) (place t i q) (place t j r) = t * f t := by
      simp only [turn, place_zero, place_one, f]
      ring
    have hsquare {a b : ℕ} (hab : a < b) : (a : ℝ)^2 < (b : ℝ)^2 := by
      have h : (a : ℝ) < b := by exact_mod_cast hab
      have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith [mul_pos (sub_pos.mpr h) (show (0 : ℝ) < (b : ℝ) + a by linarith)]
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → i < j →
        0 < turn (place t i p) (place t i q) (place t j r) := by
      by_cases hij : i < j
      · have h₀ : 0 < f 0 := by
          simpa [f] using mul_pos (sub_pos.mpr hpq) (sub_pos.mpr (hsquare hij))
        filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt h₀] with t hf ht _
        rw [he]
        exact mul_pos ht hf
      · exact Filter.Eventually.of_forall fun _ _ h => (hij h).elim
    have hneg : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → j < i →
        turn (place t i p) (place t i q) (place t j r) < 0 := by
      by_cases hji : j < i
      · have h₀ : f 0 < 0 := by
          simpa [f] using mul_neg_of_pos_of_neg (sub_pos.mpr hpq) (sub_neg.mpr (hsquare hji))
        filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h₀] with t hf ht _
        rw [he]
        exact mul_neg_of_pos_of_neg ht hf
      · exact Filter.Eventually.of_forall fun _ _ h => (hji h).elim
    filter_upwards [hpos, hneg] with t hf hg ht _
    exact ⟨hf ht, hg ht⟩
  · exact Filter.Eventually.of_forall fun _ _ h => (hpq h).elim

private lemma eventually_distinct_turn {i j l : ℕ} (hij : i < j) (hjl : j < l)
    (p q r : Plane) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < turn (place t i p) (place t j q) (place t l r) := by
  have h₁ : (i : ℝ) < j := by exact_mod_cast hij
  have h₂ : (j : ℝ) < l := by exact_mod_cast hjl
  have hcont : Continuous (fun t : ℝ => turn (place t i p) (place t j q) (place t l r)) := by
    simp only [turn, place_zero, place_one]
    fun_prop
  apply continuousAt_const.eventually_lt hcont.continuousAt
  simp only [turn, place_zero, place_one, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hfactor :
      ((j : ℝ) - i) * ((l : ℝ)^2 - (i : ℝ)^2) - ((j : ℝ)^2 - (i : ℝ)^2) * ((l : ℝ) - i) =
        ((j : ℝ) - i) * ((l : ℝ) - i) * ((l : ℝ) - j) := by ring
  rw [hfactor]
  exact mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)

/-- The strict inequalities for the finitely many mixed pairs and triples hold simultaneously. -/
private lemma exists_placement {k : ℕ} (S : Fin k → Finset Plane) :
    ∃ t : ℝ, 0 < t ∧ Clustered (fun i => (S i).image (place t i.1)) := by
  have hsep : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin k, ∀ p ∈ S i, ∀ q ∈ S j,
      i < j → place t i.1 p 0 < place t j.1 q 0 := by
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    intro i j p _ q _ hij
    exact eventually_place_lt hij p q
  have hmix : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : Fin k, ∀ p ∈ S i, ∀ q ∈ S i, ∀ r ∈ S j,
      0 < t → p 0 < q 0 →
        (i < j → 0 < turn (place t i.1 p) (place t i.1 q) (place t j.1 r)) ∧
        (j < i → turn (place t i.1 p) (place t i.1 q) (place t j.1 r) < 0) := by
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    intro i j p _ q _ r _
    exact eventually_mixed_turn i.1 j.1 r
  have htri : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j l : Fin k, ∀ p ∈ S i, ∀ q ∈ S j, ∀ r ∈ S l,
      i < j → j < l → 0 < turn (place t i.1 p) (place t j.1 q) (place t l.1 r) := by
    simp only [Filter.eventually_all, Filter.eventually_all_finset]
    intro i j l p _ q _ r _ hij hjl
    exact eventually_distinct_turn hij hjl p q r
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs, hm, ha⟩ :=
    (hpos.and ((hsep.and (hmix.and htri)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij p q hp hq
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hq
    exact hs i j a ha' b hb' hij
  · intro i j hij p q r hp hq hr hpq
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hr
    exact (hm i j a ha' b hb' c hc' ht ((place_lt_iff ht i.1 a b).mp hpq)).1 hij
  · intro i j hij p q r hp hq hr hqr
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hr
    rw [turn_cycle]
    exact (hm j i b hb' c hc' a ha' ht ((place_lt_iff ht j.1 b c).mp hqr)).2 hij
  · intro i j l hij hjl p q r hp hq hr
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hr
    exact ha i j l a ha' b hb' c hc' hij hjl

private lemma Clustered.index_le {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {i j : Fin k} {p q : Plane} (hp : p ∈ A i) (hq : q ∈ A j) (hpq : p 0 ≤ q 0) : i ≤ j :=
  le_of_not_gt fun hji => hpq.not_gt (hA.separated hji hq hp)

private lemma Clustered.disjoint {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (A i) (A j) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact hij (le_antisymm (hA.index_le hp hq le_rfl) (hA.index_le hq hp le_rfl))

private lemma Clustered.union_general {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    (hg : ∀ i, XGeneral (A i)) : XGeneral (Finset.univ.biUnion A) := by
  constructor
  · intro p q hp hq he
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hq
    have hij := le_antisymm (hA.index_le hpi hqj he.le) (hA.index_le hqj hpi he.ge)
    subst j
    exact (hg i).1 hpi hqj he
  · intro p q r hp hq hr hpq hqr
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨l, _, hrl⟩ := Finset.mem_biUnion.mp hr
    have hij := hA.index_le hpi hqj hpq.le
    have hjl := hA.index_le hqj hrl hqr.le
    rcases hij.eq_or_lt with rfl | hij
    · rcases hjl.eq_or_lt with rfl | hjl
      · exact (hg _).2 hpi hqj hrl hpq hqr
      · exact (hA.firstPair hjl hpi hqj hrl hpq).ne'
    · rcases hjl.eq_or_lt with rfl | hjl
      · exact (hA.lastPair hij hpi hqj hrl hqr).ne
      · exact (hA.distinct hij hjl hpi hqj hrl).ne'

private lemma Clustered.card_slices {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {I : Finset (Fin k)} {T : Finset Plane} (hTS : T ⊆ I.biUnion A) :
    T.card = ∑ i ∈ I, (T ∩ A i).card := by
  have he : I.biUnion (fun i => T ∩ A i) = T := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, hp, _⟩
      exact hp
    · intro hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hTS hp)
      exact ⟨i, hi, hp, hpi⟩
  calc
    T.card = (I.biUnion (fun i => T ∩ A i)).card := congrArg Finset.card he.symm
    _ = _ := Finset.card_biUnion fun _ _ _ _ hne =>
      (hA.disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right

private lemma Cup.mono {S T : Finset Plane} (hS : Cup S) (h : T ⊆ S) : Cup T := by
  intro a b c ha hb hc hab hbc
  exact hS (h ha) (h hb) (h hc) hab hbc

private lemma Cap.mono {S T : Finset Plane} (hS : Cap S) (h : T ⊆ S) : Cap T := by
  intro a b c ha hb hc hab hbc
  exact hS (h ha) (h hb) (h hc) hab hbc

private lemma card_le_one_of_no_ordered_pair {T S : Finset Plane} (hS : XGeneral S)
    (hTS : T ⊆ S) (h : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a 0 < b 0 → False) : T.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply hS.1 (hTS ha) (hTS hb)
  exact le_antisymm (le_of_not_gt (h hb ha)) (le_of_not_gt (h ha hb))

/-- In a convex subset, points in its first occupied cluster form a cup. -/
private lemma Clustered.cup_left {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {T : Finset Plane} (hT : ConvexPosition T) {i j : Fin k} (hij : i < j)
    {d : Plane} (hdT : d ∈ T) (hdA : d ∈ A j) : Cup (T ∩ A i) := by
  intro a b c ha hb hc hab hbc
  simp only [Finset.mem_inter] at ha hb hc
  by_contra! h
  exact between_chords hT hb.1 ha.1 hc.1 ha.1 hdT hab hbc hab
    (hA.separated hij hb.2 hdA) h (hA.firstPair hij ha.2 hb.2 hdA hab).le

/-- In a convex subset, points in its last occupied cluster form a cap. -/
private lemma Clustered.cap_right {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {T : Finset Plane} (hT : ConvexPosition T) {i j : Fin k} (hij : i < j)
    {a : Plane} (haT : a ∈ T) (haA : a ∈ A i) : Cap (T ∩ A j) := by
  intro b c d hb hc hd hbc hcd
  simp only [Finset.mem_inter] at hb hc hd
  by_contra! h
  exact between_chords hT hc.1 haT hd.1 hb.1 hd.1 (hA.separated hij haA hc.2) hcd hbc hcd
    (hA.lastPair hij haA hc.2 hd.2 hcd).le h

/-- Between two occupied clusters, any second point of a cluster spoils convex position. -/
private lemma Clustered.middle_card {k : ℕ} {A : Fin k → Finset Plane} (hA : Clustered A)
    {T : Finset Plane} (hT : ConvexPosition T) {i j l : Fin k} (hij : i < j) (hjl : j < l)
    (hg : XGeneral (A j)) {a d : Plane} (haT : a ∈ T) (haA : a ∈ A i)
    (hdT : d ∈ T) (hdA : d ∈ A l) : (T ∩ A j).card ≤ 1 := by
  apply card_le_one_of_no_ordered_pair hg Finset.inter_subset_right
  intro b c hb hc hbc
  simp only [Finset.mem_inter] at hb hc
  have hab := hA.separated hij haA hb.2
  exact between_chords hT hb.1 haT hc.1 haT hdT hab hbc hab (hA.separated hjl hb.2 hdA)
    (hA.lastPair hij haA hb.2 hc.2 hbc).le (hA.distinct hij hjl haA hb.2 hdA).le

private lemma Clustered.two_limits {A : Fin 2 → Finset Plane} (hA : Clustered A)
    (hg : ∀ i, XGeneral (A i)) {a b : ℕ}
    (h₀ : Limits (A 0) a (b + 1) (a + b)) (h₁ : Limits (A 1) (a + 1) b (a + b)) :
    Limits (Finset.univ.biUnion A) (a + 1) (b + 1) (a + b + 1) := by
  classical
  have h01 : (0 : Fin 2) < 1 := by decide
  have cover {T : Finset Plane} (hT : T ⊆ Finset.univ.biUnion A) {p : Plane} (hp : p ∈ T) :
      p ∈ A 0 ∨ p ∈ A 1 := by
    simpa only [Finset.mem_univ, true_and, Fin.exists_fin_two] using Finset.mem_biUnion.mp (hT hp)
  have only_left {T : Finset Plane} (hT : T ⊆ Finset.univ.biUnion A)
      (h : ¬ (T ∩ A 1).Nonempty) : T ⊆ A 0 := by
    intro p hp
    exact (cover hT hp).resolve_right (fun hr => h ⟨p, Finset.mem_inter.mpr ⟨hp, hr⟩⟩)
  have only_right {T : Finset Plane} (hT : T ⊆ Finset.univ.biUnion A)
      (h : ¬ (T ∩ A 0).Nonempty) : T ⊆ A 1 := by
    intro p hp
    exact (cover hT hp).resolve_left (fun hl => h ⟨p, Finset.mem_inter.mpr ⟨hp, hl⟩⟩)
  have count {T : Finset Plane} (hT : T ⊆ Finset.univ.biUnion A) :
      T.card = (T ∩ A 0).card + (T ∩ A 1).card := by
    simpa only [Fin.sum_univ_two] using hA.card_slices hT
  constructor
  · intro T hT hc
    by_cases h : (T ∩ A 0).Nonempty
    · obtain ⟨p, hp⟩ := h
      rw [Finset.mem_inter] at hp
      have hR : (T ∩ A 1).card ≤ 1 := by
        apply card_le_one_of_no_ordered_pair (hg 1) Finset.inter_subset_right
        intro q r hq hr hqr
        rw [Finset.mem_inter] at hq hr
        exact (hA.lastPair h01 hp.2 hq.2 hr.2 hqr).not_gt
          (hc hp.1 hq.1 hr.1 (hA.separated h01 hp.2 hq.2) hqr)
      have hL := h₀.cup Finset.inter_subset_right (hc.mono Finset.inter_subset_left)
      rw [count hT]
      omega
    · exact h₁.cup (only_right hT h) hc
  · intro T hT hc
    by_cases h : (T ∩ A 1).Nonempty
    · obtain ⟨r, hr⟩ := h
      rw [Finset.mem_inter] at hr
      have hL : (T ∩ A 0).card ≤ 1 := by
        apply card_le_one_of_no_ordered_pair (hg 0) Finset.inter_subset_right
        intro p q hp hq hpq
        rw [Finset.mem_inter] at hp hq
        exact (hA.firstPair h01 hp.2 hq.2 hr.2 hpq).not_gt
          (hc hp.1 hq.1 hr.1 hpq (hA.separated h01 hq.2 hr.2))
      have hR := h₁.cap Finset.inter_subset_right (hc.mono Finset.inter_subset_left)
      rw [count hT]
      omega
    · exact h₀.cap (only_left hT h) hc
  · intro T hT hc
    by_cases hL : (T ∩ A 0).Nonempty
    · by_cases hR : (T ∩ A 1).Nonempty
      · obtain ⟨p, hp⟩ := hL
        obtain ⟨q, hq⟩ := hR
        rw [Finset.mem_inter] at hp hq
        have hleft := h₀.cup Finset.inter_subset_right (hA.cup_left hc h01 hq.1 hq.2)
        have hright := h₁.cap Finset.inter_subset_right (hA.cap_right hc h01 hp.1 hp.2)
        rw [count hT]
        omega
      · exact (h₀.convex (only_left hT hR) hc).trans (Nat.le_succ _)
    · exact (h₁.convex (only_right hT hL) hc).trans (Nat.le_succ _)

private lemma singleton_limits (p : Plane) (a b : ℕ) :
    XGeneral {p} ∧ Limits {p} (a + 1) (b + 1) (a + b + 1) := by
  have hcard {T : Finset Plane} (h : T ⊆ {p}) : T.card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro q r hq hr _
    exact (Finset.mem_singleton.mp hq).trans (Finset.mem_singleton.mp hr).symm
  · intro q r s hq hr _ hqr _
    rw [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hr] at hqr
    exact (lt_irrefl _ hqr).elim
  · intro T hT _
    exact (hcard hT).trans (by omega)
  · intro T hT _
    exact (hcard hT).trans (by omega)
  · intro T hT _
    exact (hcard hT).trans (by omega)

/-- Pascal's recurrence gives the cardinality of a cup-and-cap construction. -/
private lemma exists_binomial (a b : ℕ) : ∃ S : Finset Plane,
    S.card = (a + b).choose a ∧ XGeneral S ∧ Limits S (a + 1) (b + 1) (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    exact ⟨{point 0 0}, by simp, singleton_limits (point 0 0) 0 b⟩
  | succ a iha =>
    induction b with
    | zero =>
      exact ⟨{point 0 0}, by simp, singleton_limits (point 0 0) (a + 1) 0⟩
    | succ b ihb =>
      obtain ⟨L, hLcard, hLg, hL⟩ := iha (b + 1)
      obtain ⟨R, hRcard, hRg, hR⟩ := ihb
      let S : Fin 2 → Finset Plane := ![L, R]
      obtain ⟨t, ht, hA⟩ := exists_placement S
      let A : Fin 2 → Finset Plane := fun i => (S i).image (place t i.1)
      change Clustered A at hA
      have hgS : ∀ i, XGeneral (S i) := Fin.forall_fin_two.mpr ⟨hLg, hRg⟩
      have hg (i : Fin 2) : XGeneral (A i) := (hgS i).image_place ht i.1
      have hcard (i : Fin 2) : (A i).card = (S i).card :=
        Finset.card_image_of_injective _ (place_injective ht i.1)
      have hAL : Limits (A 0) (a + 1) (b + 1 + 1) ((a + 1) + (b + 1)) := by
        change Limits (L.image (place t 0)) _ _ _
        simpa only [show a + (b + 1) + 1 = (a + 1) + (b + 1) by omega] using hL.image_place ht 0
      have hAR : Limits (A 1) (a + 1 + 1) (b + 1) ((a + 1) + (b + 1)) := by
        change Limits (R.image (place t 1)) _ _ _
        simpa only [show (a + 1) + b + 1 = (a + 1) + (b + 1) by omega] using hR.image_place ht 1
      refine ⟨Finset.univ.biUnion A, ?_, hA.union_general hg, hA.two_limits hg hAL hAR⟩
      rw [Finset.card_biUnion (fun _ _ _ _ hne => hA.disjoint hne), Fin.sum_univ_two, hcard, hcard]
      change L.card + R.card = ((a + 1) + (b + 1)).choose (a + 1)
      rw [hLcard, hRcard, show (a + 1) + (b + 1) = Nat.succ (a + b + 1) by omega,
        Nat.choose_succ_succ]
      rw [show a + (b + 1) = a + b + 1 by omega, show (a + 1) + b = a + b + 1 by omega]

/-- The extreme occupied clusters contribute a cup and a cap, with at most one point
from each intervening cluster. -/
private lemma Clustered.convex_card {m : ℕ} {A : Fin (m + 1) → Finset Plane} (hA : Clustered A)
    (hg : ∀ i, XGeneral (A i))
    (hlim : ∀ i, Limits (A i) (i.1 + 1) (m - i.1 + 1) (m + 1))
    {T : Finset Plane} (hTS : T ⊆ Finset.univ.biUnion A) (hT : ConvexPosition T) :
    T.card ≤ m + 1 := by
  classical
  let I := Finset.univ.filter fun i => (T ∩ A i).Nonempty
  have hcover : T ⊆ I.biUnion A := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hTS hp)
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨p, Finset.mem_inter.mpr ⟨hp, hpi⟩⟩⟩, hpi⟩
  by_cases hI : I.Nonempty
  · let i := I.min' hI
    let j := I.max' hI
    have hi : i ∈ I := Finset.min'_mem _ _
    have hj : j ∈ I := Finset.max'_mem _ _
    have hmin {l : Fin (m + 1)} (hl : l ∈ I) : i ≤ l := Finset.min'_le I l hl
    have hmax {l : Fin (m + 1)} (hl : l ∈ I) : l ≤ j := Finset.le_max' I l hl
    rcases (hmin hj).eq_or_lt with he | hij
    · apply (hlim i).convex _ hT
      intro p hp
      obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp (hcover hp)
      have hli : l = i := le_antisymm ((hmax hl).trans_eq he.symm) (hmin hl)
      simpa only [hli] using hpl
    · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_inter] at hp hq
      have hleft := (hlim i).cup Finset.inter_subset_right (hA.cup_left hT hij hq.1 hq.2)
      have hright := (hlim j).cap Finset.inter_subset_right (hA.cap_right hT hij hp.1 hp.2)
      have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.ne', hj⟩
      let J := (I.erase i).erase j
      have hmid {l : Fin (m + 1)} (hl : l ∈ J) : i < l ∧ l < j := by
        obtain ⟨hlj, hl'⟩ := Finset.mem_erase.mp hl
        obtain ⟨hli, hlI⟩ := Finset.mem_erase.mp hl'
        exact ⟨lt_of_le_of_ne (hmin hlI) hli.symm, lt_of_le_of_ne (hmax hlI) hlj⟩
      have hcard : J.card ≤ j.1 - i.1 - 1 :=
        (Finset.card_le_card (fun _ hl => Finset.mem_Ioo.mpr (hmid hl))).trans_eq (Fin.card_Ioo i j)
      have hmiddle : (∑ l ∈ J, (T ∩ A l).card) ≤ j.1 - i.1 - 1 := by
        calc
          _ ≤ ∑ _l ∈ J, (1 : ℕ) := Finset.sum_le_sum fun l hl =>
            hA.middle_card hT (hmid hl).1 (hmid hl).2 (hg l) hp.1 hp.2 hq.1 hq.2
          _ = J.card := by simp
          _ ≤ _ := hcard
      have hcount : T.card = (∑ l ∈ J, (T ∩ A l).card) + (T ∩ A j).card + (T ∩ A i).card := by
        rw [hA.card_slices hcover]
        dsimp only [J]
        rw [Finset.sum_erase_add _ _ hj', Finset.sum_erase_add _ _ hi]
      have hij' : i.1 < j.1 := Fin.lt_def.mp hij
      have hjm : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
      omega
  · have hT0 := Finset.card_le_card hcover
    have hcard : (I.biUnion A).card = 0 := by
      simp [Finset.not_nonempty_iff_eq_empty.mp hI]
    rw [hcard] at hT0
    omega

private lemma exists_large (m : ℕ) : ∃ S : Finset Plane, S.card = 2 ^ m ∧
    GeneralPosition S ∧ ∀ T ⊆ S, ConvexPosition T → T.card ≤ m + 1 := by
  have hinit (i : Fin (m + 1)) := exists_binomial i.1 (m - i.1)
  choose S hcard hg hlim using hinit
  obtain ⟨t, ht, hA⟩ := exists_placement S
  let A : Fin (m + 1) → Finset Plane := fun i => (S i).image (place t i.1)
  change Clustered A at hA
  have hgA (i : Fin (m + 1)) : XGeneral (A i) := (hg i).image_place ht i.1
  have he (i : Fin (m + 1)) : i.1 + (m - i.1) = m := by
    have hi := i.isLt
    omega
  have hlimA (i : Fin (m + 1)) : Limits (A i) (i.1 + 1) (m - i.1 + 1) (m + 1) := by
    simpa only [he i] using (hlim i).image_place ht i.1
  refine ⟨Finset.univ.biUnion A, ?_, (hA.union_general hgA).generalPosition, ?_⟩
  · have hc (i : Fin (m + 1)) : (A i).card = m.choose i.1 := by
      change ((S i).image (place t i.1)).card = _
      rw [Finset.card_image_of_injective _ (place_injective ht i.1), hcard i, he i]
    rw [Finset.card_biUnion (fun _ _ _ _ hne => hA.disjoint hne)]
    simp only [hc, Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
  · intro T hTS hT
    exact hA.convex_card hgA hlimA hTS hT

end

end OMA.HappyEnding

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1.H1 := by
  intro N hN
  obtain ⟨S, hcard, hg, hsmall⟩ := OMA.HappyEnding.exists_large (N - 2)
  refine ⟨S, hcard, hg, ?_⟩
  intro T hTS hTc hT
  have h := hsmall T hTS hT
  omega
