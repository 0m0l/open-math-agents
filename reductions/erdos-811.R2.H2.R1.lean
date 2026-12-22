import OMAReductions.R_erdos_811_R2

/-!
# Triangle parity signatures and approximate cuts

An ordered triangle records the parity of its three multiplicities for each of the
six colors. Separate the signatures occurring on at least a fixed fraction of ordered
triples. If the all-ones vector is outside the span of their differences, a linear
functional of odd support is constant on those signatures. One vertex used as an
anchor then gives a two-part labeling with at most the triangle parity error.
Degree balance rules out supports of size one and five, leaving three colors.

This isolates two configurations that still require a rainbow six-cycle: a pair of
complementary frequent signatures (necessarily two rainbow palettes), and a longer
linear relation using two to five distinct differences in the absence of such a pair. Repeated vertices are included in
the defect estimates.
-/

namespace OMA.R_erdos_811_R2_H2_R1

open scoped BigOperators


private theorem anchor_indicator (xy zx zy flip : Bool) :
    (if xy != (zx ^^ zy ^^ flip) then (1 : ℝ) else 0) =
      (if (xy ^^ zy ^^ zx) != flip then 1 else 0) := by
  cases xy <;> cases zx <;> cases zy <;> cases flip <;> rfl

/-- Every symmetric Boolean matrix is within its ordered triangle parity defect
of a matrix obtained from a Boolean labelling and a fixed flip. -/
theorem exists_side_le_triangle_defect {n : ℕ} (hn : 0 < n)
    (b : Fin n → Fin n → Bool) (hb : ∀ x y, b x y = b y x) (flip : Bool) :
    ∃ side : Fin n → Bool,
      (∑ x, (∑ y, if b x y != (side x ^^ side y ^^ flip)
        then (1 : ℝ) else 0) / n) / n ≤
      (∑ z, ∑ x, ∑ y, if (b x y ^^ b y z ^^ b z x) != flip
        then (1 : ℝ) else 0) / (n : ℝ)^3 := by
  classical
  let defect (z x y : Fin n) : ℝ :=
    if (b x y ^^ b y z ^^ b z x) != flip then 1 else 0
  let row (z : Fin n) : ℝ := ∑ x, ∑ y, defect z x y
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hanchor : ∃ z : Fin n, row z ≤ (∑ t, row t) / n := by
    by_contra! hall
    have hs := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => (∑ t, row t) / (n : ℝ)) (g := row)
      (fun t _ => (hall t).le)
      ⟨⟨0, hn⟩, Finset.mem_univ _, hall ⟨0, hn⟩⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have heq : (n : ℝ) * ((∑ t, row t) / n) = ∑ t, row t := by
      field_simp
    exact (lt_irrefl _ (heq ▸ hs))
  obtain ⟨z, hz⟩ := hanchor
  refine ⟨b z, ?_⟩
  have hpoint (x y : Fin n) :
      (if b x y != (b z x ^^ b z y ^^ flip) then (1 : ℝ) else 0) =
        defect z x y := by
    exact (hb y z ▸ anchor_indicator (b x y) (b z x) (b y z) flip)
  simp only [hpoint]
  rw [← Finset.sum_div]
  change row z / (n : ℝ) / n ≤ (∑ t, row t) / (n : ℝ)^3
  calc
    row z / (n : ℝ) / n ≤ ((∑ t, row t) / n) / (n : ℝ) / n :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hz hnR.le) hnR.le
    _ = (∑ t, row t) / (n : ℝ)^3 := by rw [div_div, div_div, pow_succ, pow_succ, pow_one, mul_assoc]

open scoped BigOperators


private theorem triangle_defect_point (xy yz zx sx sy sz flip : Bool) :
    (if (xy ^^ yz ^^ zx) != flip then (1 : ℝ) else 0) ≤
      (if xy != (sx ^^ sy ^^ flip) then (1 : ℝ) else 0) +
      (if yz != (sy ^^ sz ^^ flip) then (1 : ℝ) else 0) +
      (if zx != (sz ^^ sx ^^ flip) then (1 : ℝ) else 0) := by
  cases xy <;> cases yz <;> cases zx <;> cases sx <;> cases sy <;> cases sz <;>
    cases flip <;> norm_num

/-- Ordered triangle parity defect is at most three times the ordered edge defect. -/
theorem triangle_defect_le_three_mul_edge_defect {n : ℕ} (hn : 0 < n)
    (b : Fin n → Fin n → Bool) (side : Fin n → Bool) (flip : Bool) :
    (∑ z, ∑ x, ∑ y, if (b x y ^^ b y z ^^ b z x) != flip
      then (1 : ℝ) else 0) / (n : ℝ)^3 ≤
    3 * ((∑ x, (∑ y, if b x y != (side x ^^ side y ^^ flip)
      then (1 : ℝ) else 0) / n) / n) := by
  classical
  let e (x y : Fin n) : ℝ := if b x y != (side x ^^ side y ^^ flip) then 1 else 0
  let E : ℝ := ∑ x, ∑ y, e x y
  have hxy : (∑ _z : Fin n, ∑ x, ∑ y, e x y) = (n : ℝ) * E := by
    simp [E, nsmul_eq_mul]
  have hyz : (∑ z, ∑ _x : Fin n, ∑ y, e y z) = (n : ℝ) * E := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (f := fun z y => e y z), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, E]
  have hzx : (∑ z, ∑ x, ∑ _y : Fin n, e z x) = (n : ℝ) * E := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, E]
  have hcount :
      (∑ z, ∑ x, ∑ y, if (b x y ^^ b y z ^^ b z x) != flip then (1 : ℝ) else 0) ≤
        3 * ((n : ℝ) * E) := by
    calc
      _ ≤ ∑ z, ∑ x, ∑ y, (e x y + e y z + e z x) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun y _ =>
            triangle_defect_point (b x y) (b y z) (b z x) (side x) (side y) (side z) flip
      _ = _ := by simp only [Finset.sum_add_distrib, hxy, hyz, hzx]; ring
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change _ ≤ 3 * ((∑ x, (∑ y, e x y) / n) / n)
  rw [← Finset.sum_div]
  calc
    _ ≤ (3 * ((n : ℝ) * E)) / (n : ℝ)^3 :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 3 * (E / n / n) := by field_simp

/-- Splice two vertex-disjoint triangles when the two joining edges recover
the colours of the two removed edges, in either order. -/
theorem rainbowC6_of_triangle_splice {n : ℕ}
    (c : Sym2 (Fin n) → Fin 6) (f : Fin 6 → Fin n) (hf : Function.Injective f)
    (htriangles : Function.Injective
      (![c s(f 0, f 1), c s(f 1, f 2), c s(f 2, f 0),
         c s(f 3, f 4), c s(f 4, f 5), c s(f 5, f 3)] : Fin 6 → Fin 6))
    (hjoin :
      (c s(f 2, f 3) = c s(f 2, f 0) ∧ c s(f 5, f 0) = c s(f 5, f 3)) ∨
      (c s(f 2, f 3) = c s(f 5, f 3) ∧ c s(f 5, f 0) = c s(f 2, f 0))) :
    Function.Injective f ∧ Function.Injective (fun i : Fin 6 => c s(f i, f (i + 1))) := by
  refine ⟨hf, ?_⟩
  let triangleColors : Fin 6 → Fin 6 :=
    ![c s(f 0, f 1), c s(f 1, f 2), c s(f 2, f 0),
      c s(f 3, f 4), c s(f 4, f 5), c s(f 5, f 3)]
  rcases hjoin with ⟨h23, h50⟩ | ⟨h23, h50⟩
  · have hcolors : (fun i : Fin 6 => c s(f i, f (i + 1))) = triangleColors := by
      funext i
      fin_cases i <;> first | rfl | exact h23 | exact h50
    rw [hcolors]
    exact htriangles
  · let swapColors : Fin 6 → Fin 6 := ![0, 1, 5, 3, 4, 2]
    have hswap : Function.Injective swapColors := by
      change ∀ i j : Fin 6, swapColors i = swapColors j → i = j
      decide
    have hcolors : (fun i : Fin 6 => c s(f i, f (i + 1))) =
        triangleColors ∘ swapColors := by
      funext i
      fin_cases i <;> first | rfl | exact h23 | exact h50
    rw [hcolors]
    exact htriangles.comp hswap

/-- An odd difference of multiplicities for every colour forces the six
positions to use all six colours. -/
theorem injective_of_triangle_color_parity
    (colors : Fin 6 → Fin 6)
    (hparity : ∀ i : Fin 6,
      ((if colors 0 = i then 1 else 0) + (if colors 1 = i then 1 else 0) +
        (if colors 2 = i then 1 else 0) : ZMod 2) -
      ((if colors 3 = i then 1 else 0) + (if colors 4 = i then 1 else 0) +
        (if colors 5 = i then 1 else 0) : ZMod 2) = 1) :
    Function.Injective colors := by
  apply Finite.injective_iff_surjective.mpr
  intro i
  by_contra! hmissing
  have hzero := hparity i
  simp only [hmissing, if_false, add_zero, sub_zero] at hzero
  exact zero_ne_one hzero

open scoped BigOperators

theorem bad_frequency {n : ℕ} {η : ℝ}
    (sig : (Fin n × Fin n × Fin n) → (Fin 6 → ZMod 2))
    (bad : (Fin n × Fin n × Fin n) → Bool)
    (hn : 0 < n) (hη : 0 < η)
    (hgood : ∀ p, sig p ∈ Finset.univ.filter (fun t =>
      η * (n : ℝ)^3 ≤ ((Finset.univ.filter (fun q => sig q = t)).card : ℝ)) →
      bad p = false) :
    (∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n,
      if bad (z, x, y) then (1 : ℝ) else 0) / (n : ℝ)^3 ≤ 64 * η := by
  classical
  let A := Fin n × Fin n × Fin n
  let V := Fin 6 → ZMod 2
  let f : A → ℝ := fun p => if bad p then 1 else 0
  let fiber (t : V) := Finset.univ.filter (fun p : A => sig p = t)
  have hsplit : ∑ p : A, f p = ∑ t : V, ∑ p ∈ fiber t, f p := by
    simp only [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single (sig p)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hbound (t : V) : ∑ p ∈ fiber t, f p ≤ η * (n : ℝ)^3 := by
    by_cases ht : η * (n : ℝ)^3 ≤ ((fiber t).card : ℝ)
    · have hz : ∑ p ∈ fiber t, f p = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have he : sig p = t := (Finset.mem_filter.mp hp).2
        have hb : bad p = false := hgood p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [he] using ht⟩)
        simp [f, hb]
      rw [hz]
      positivity
    · calc
        ∑ p ∈ fiber t, f p ≤ ∑ _p ∈ fiber t, (1 : ℝ) := by
          exact Finset.sum_le_sum (fun p _ => by dsimp [f]; split <;> norm_num)
        _ = ((fiber t).card : ℝ) := by simp
        _ ≤ η * (n : ℝ)^3 := le_of_lt (lt_of_not_ge ht)
  have hcard : Fintype.card V = 64 := by
    norm_num [V, Fintype.card_fun, ZMod.card]
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^3)]
  change (∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n, f (z, x, y)) ≤ _
  simp only [A, Fintype.sum_prod_type] at hsplit
  rw [hsplit]
  calc
    ∑ t : V, ∑ p ∈ fiber t, f p ≤ ∑ _t : V, η * (n : ℝ)^3 :=
      Finset.sum_le_sum (fun t _ => hbound t)
    _ = 64 * η * (n : ℝ)^3 := by simp [hcard, mul_assoc]

open scoped BigOperators




/-- An excluded all-ones vector yields an odd coordinate sum constant on the palette. -/
theorem odd_coordinate_sum_of_notMem_span_differences
    (T : Finset (Fin 6 → ZMod 2))
    (h : (fun _ => 1 : (Fin 6 → ZMod 2)) ∉
      Submodule.span (ZMod 2) {v | ∃ t ∈ T, ∃ s ∈ T, v = t - s}) :
    ∃ H : Finset (Fin 6), Odd H.card ∧
      ∃ flip : ZMod 2, ∀ t ∈ T, (∑ i ∈ H, t i) = flip := by
  classical
  let W : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    Submodule.span (ZMod 2) {v | ∃ t ∈ T, ∃ s ∈ T, v = t - s}
  let u : (Fin 6 → ZMod 2) := fun _ => 1
  have hu : W.mkQ u ≠ 0 := by
    intro heq
    exact h ((Submodule.Quotient.mk_eq_zero W).mp heq)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hu
  let f : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := g.comp W.mkQ
  have hf : f u = 1 := hg
  have hkill (v : (Fin 6 → ZMod 2)) (hv : v ∈ W) : f v = 0 := by
    change g (W.mkQ v) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hv, map_zero]
  let c (i : Fin 6) : ZMod 2 := f (Pi.single i 1)
  let H := Finset.univ.filter fun i => c i = 1
  have hsum (t : (Fin 6 → ZMod 2)) : f t = ∑ i ∈ H, t i := by
    have hexpand : (∑ i : Fin 6, t i • (Pi.single i 1 : (Fin 6 → ZMod 2))) = t := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite]
    calc
      f t = ∑ i : Fin 6, t i * c i := by
        calc
          f t = f (∑ i : Fin 6, t i • (Pi.single i 1 : (Fin 6 → ZMod 2))) :=
            congrArg f hexpand.symm
          _ = ∑ i : Fin 6, t i * c i := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp [c, smul_eq_mul]
      _ = ∑ i ∈ H, t i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hc (c i) with hci | hci <;> simp [hci]
  refine ⟨H, ZMod.natCast_eq_one_iff_odd.mp ?_, ?_⟩
  · calc
      (H.card : ZMod 2) = ∑ i ∈ H, u i := by simp [u]
      _ = 1 := (hsum u).symm.trans hf
  · rcases T.eq_empty_or_nonempty with hempty | ⟨s, hs⟩
    · exact ⟨0, by simp [hempty]⟩
    · refine ⟨f s, fun t ht => (hsum t).symm.trans ?_⟩
      have hz := hkill (t - s) (Submodule.subset_span ⟨t, ht, s, hs, rfl⟩)
      exact sub_eq_zero.mp ((map_sub f t s).symm.trans hz)

/-- An even-parity generating set admits certificates with at most five summands. -/
theorem exists_short_sum_of_mem_span
    (S : Set (Fin 6 → ZMod 2)) (hS : ∀ d ∈ S, (∑ i : Fin 6, d i) = 0)
    (v : (Fin 6 → ZMod 2)) (hv : v ∈ Submodule.span (ZMod 2) S) :
    ∃ D : Finset (Fin 6 → ZMod 2), (↑D : Set (Fin 6 → ZMod 2)) ⊆ S ∧
      D.card ≤ 5 ∧ (∑ d ∈ D, d) = v := by
  classical
  let p : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ∑ i : Fin 6, LinearMap.proj i
  have hp (d : (Fin 6 → ZMod 2)) : p d = ∑ i : Fin 6, d i := by
    simp [p, LinearMap.sum_apply]
  have hker : Module.finrank (ZMod 2) p.ker ≤ 5 := by
    have hr := p.finrank_range_add_finrank_ker
    have hv6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := by
      simp
    have hrpos : 0 < Module.finrank (ZMod 2) (LinearMap.range p) := by
      let w : (Fin 6 → ZMod 2) := Pi.single (0 : Fin 6) 1
      have hw : p w = 1 := by simp [hp, w, Pi.single_apply]
      have hmem : (1 : ZMod 2) ∈ p.range := ⟨w, hw⟩
      let one : p.range := ⟨1, hmem⟩
      let : Nontrivial p.range :=
        ⟨⟨one, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    omega
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent (ZMod 2) S
  let : Fintype B := Fintype.ofFinite B
  let e : B → (Fin 6 → ZMod 2) := Subtype.val
  have he : Set.range e = B := by ext; simp [e]
  have hbcard : Fintype.card B ≤ 5 := by
    have hle : Submodule.span (ZMod 2) (Set.range e) ≤ p.ker := by
      rw [he]
      apply Submodule.span_le.mpr
      intro d hd
      exact (LinearMap.mem_ker).mpr ((hp d).trans (hS d (hBS hd)))
    exact (finrank_span_eq_card hli).symm.le.trans
      ((Submodule.finrank_mono hle).trans hker)
  have hmem : v ∈ Submodule.span (ZMod 2) (Set.range e) := by
    rw [he, hspan]
    exact hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  let I := Finset.univ.filter (fun i : B => c i = 1)
  let emb : B ↪ (Fin 6 → ZMod 2) := ⟨e, Subtype.val_injective⟩
  refine ⟨I.map emb, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hd
    exact hBS i.property
  · rw [Finset.card_map]
    exact (Finset.card_filter_le _ _).trans (by simpa using hbcard)
  · rw [Finset.sum_map]
    change (∑ i ∈ I, e i) = v
    rw [Finset.sum_filter, ← hc]
    apply Finset.sum_congr rfl
    intro i _
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases (c i) with hi | hi <;> simp [hi]

open scoped BigOperators


private theorem bit_degree_error {n : ℕ} (b t : Fin n → Bool) :
    (∑ y, if b y then (1 : ℝ) else 0) - (∑ y, if t y then (1 : ℝ) else 0) ≤
      (∑ y, if b y != t y then (1 : ℝ) else 0) ∧
    (∑ y, if t y then (1 : ℝ) else 0) - (∑ y, if b y then (1 : ℝ) else 0) ≤
      ∑ y, if b y != t y then (1 : ℝ) else 0 := by
  constructor <;> rw [← Finset.sum_sub_distrib] <;>
    apply Finset.sum_le_sum <;> intro y _ <;> cases b y <;> cases t y <;> norm_num

private theorem bit_count (n : ℕ) (s : Fin n → Bool) (v : Bool) :
    (∑ y, if s y = v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun y => s y = v).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

private theorem cut_error_on_majority {n : ℕ}
    (b : Fin n → Fin n → Bool)
    (hlo : ∀ x, (n : ℝ) / 7 ≤ ∑ y, if b x y then (1 : ℝ) else 0)
    (hhi : ∀ x, (∑ y, if b x y then (1 : ℝ) else 0) ≤ (n : ℝ) / 5)
    (side : Fin n → Bool) (flip : Bool)
    (hmajor : (∑ y, if side y = true then (1 : ℝ) else 0) ≤ n / (2 : ℝ)) :
    (n : ℝ)^2 / 100 ≤ ∑ x, ∑ y,
      if b x y != (side x ^^ side y ^^ flip) then (1 : ℝ) else 0 := by
  let cnt (v : Bool) : ℝ := ∑ y, if side y = v then 1 else 0
  let err (x : Fin n) : ℝ := ∑ y, if b x y != (side x ^^ side y ^^ flip) then 1 else 0
  change (n : ℝ)^2 / 100 ≤ ∑ x, err x
  have hcnt : cnt false + cnt true = n := by
    dsimp [cnt]
    rw [← Finset.sum_add_distrib]
    have heq (y : Fin n) : (if side y = false then (1 : ℝ) else 0) +
        (if side y = true then 1 else 0) = 1 := by cases side y <;> norm_num
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change cnt true ≤ n / 2 at hmajor
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfalse : n / (2 : ℝ) ≤ cnt false := by linarith
  have herr_nonneg (x : Fin n) : 0 ≤ err x := by
    exact Finset.sum_nonneg fun y _ => by split <;> norm_num
  have hbound (v : Bool) (k : ℝ) (hrow : ∀ x, side x = v → k ≤ err x) :
      cnt v * k ≤ ∑ x, err x := by
    rw [show cnt v = ((Finset.univ.filter fun y => side y = v).card : ℝ) from bit_count n side v]
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun y => side y = v), k := by simp
      _ ≤ ∑ x ∈ Finset.univ.filter (fun y => side y = v), err x :=
        Finset.sum_le_sum fun x hx => hrow x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, err x := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => herr_nonneg x)
  have htarget (x : Fin n) :
      (∑ y, if side x ^^ side y ^^ flip then (1 : ℝ) else 0) = cnt (!(side x ^^ flip)) := by
    apply Finset.sum_congr rfl
    intro y _
    cases side x <;> cases side y <;> cases flip <;> rfl
  have hupper (x : Fin n) : (n : ℝ) / 7 - cnt (!(side x ^^ flip)) ≤ err x := by
    have h := (bit_degree_error (b x) (fun y => side x ^^ side y ^^ flip)).1
    rw [htarget] at h
    dsimp [err]
    linarith [hlo x]
  have hlower (x : Fin n) : cnt (!(side x ^^ flip)) - (n : ℝ) / 5 ≤ err x := by
    have h := (bit_degree_error (b x) (fun y => side x ^^ side y ^^ flip)).2
    rw [htarget] at h
    dsimp [err]
    linarith [hhi x]
  cases flip with
  | false =>
    by_cases hsmall : cnt true ≤ n / 12
    · have hrow (x : Fin n) (hx : side x = false) : n / (20 : ℝ) ≤ err x := by
        specialize hupper x
        rw [hx] at hupper
        change (n : ℝ) / 7 - cnt true ≤ err x at hupper
        linarith
      calc
        _ ≤ ((n : ℝ) / 2) * (n / 20) := by nlinarith [sq_nonneg (n : ℝ)]
        _ ≤ cnt false * (n / 20) := mul_le_mul_of_nonneg_right hfalse (by positivity)
        _ ≤ _ := hbound false _ hrow
    · have hrow (x : Fin n) (hx : side x = true) : n / (4 : ℝ) ≤ err x := by
        specialize hlower x
        rw [hx] at hlower
        change cnt false - (n : ℝ) / 5 ≤ err x at hlower
        linarith
      calc
        _ ≤ ((n : ℝ) / 12) * (n / 4) := by nlinarith [sq_nonneg (n : ℝ)]
        _ ≤ cnt true * (n / 4) := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hsmall)) (by positivity)
        _ ≤ _ := hbound true _ hrow
  | true =>
    have hrow (x : Fin n) (hx : side x = false) : n / (4 : ℝ) ≤ err x := by
      specialize hlower x
      rw [hx] at hlower
      change cnt false - (n : ℝ) / 5 ≤ err x at hlower
      linarith
    calc
      _ ≤ ((n : ℝ) / 2) * (n / 4) := by nlinarith [sq_nonneg (n : ℝ)]
      _ ≤ cnt false * (n / 4) := mul_le_mul_of_nonneg_right hfalse (by positivity)
      _ ≤ _ := hbound false _ hrow

theorem ordered_cut_error_of_low_degree {n : ℕ} (hn : 0 < n)
    (b : Fin n → Fin n → Bool)
    (hlo : ∀ x, (n : ℝ) / 7 ≤ ∑ y, if b x y then (1 : ℝ) else 0)
    (hhi : ∀ x, (∑ y, if b x y then (1 : ℝ) else 0) ≤ (n : ℝ) / 5)
    (side : Fin n → Bool) (flip : Bool) :
    (1/100 : ℝ) ≤ (∑ x, (∑ y, if b x y != (side x ^^ side y ^^ flip)
        then (1 : ℝ) else 0) / n) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_div, div_div, le_div_iff₀ (mul_pos hnR hnR)]
  rw [← pow_two, div_mul_eq_mul_div, one_mul]
  by_cases hmajor : (∑ y, if side y = true then (1 : ℝ) else 0) ≤ n / (2 : ℝ)
  · exact cut_error_on_majority b hlo hhi side flip hmajor
  · let side' (y : Fin n) := !side y
    have hcnt (y : Fin n) : (if side' y = true then (1 : ℝ) else 0) +
        (if side y = true then 1 else 0) = 1 := by
      change ((if (!side y) = true then (1 : ℝ) else 0) + (if side y = true then 1 else 0)) = 1
      split <;> simp_all
    have hs : (∑ y, if side' y = true then (1 : ℝ) else 0) +
        (∑ y, if side y = true then (1 : ℝ) else 0) = n := by
      rw [← Finset.sum_add_distrib]
      simp [hcnt]
    have hmajor' : (∑ y, if side' y = true then (1 : ℝ) else 0) ≤ n / (2 : ℝ) := by
      linarith [lt_of_not_ge hmajor]
    have heq (x y : Fin n) :
        (side' x ^^ side' y ^^ flip) = (side x ^^ side y ^^ flip) := by
      dsimp [side']; cases side x <;> cases side y <;> rfl
    simpa only [heq] using cut_error_on_majority b hlo hhi side' flip hmajor'

private theorem ordered_cut_error_singleton {n : ℕ} (hn : 31 ≤ n) (hm : n % 6 = 1)
    (c : Sym2 (Fin n) → Fin 6)
    (hbal : ∀ v : Fin n, ∀ j : Fin 6,
      (Finset.univ.filter (fun w : Fin n => w ≠ v ∧ c s(v, w) = j)).card = n / 6)
    (j : Fin 6) (side : Fin n → Bool) (flip : Bool) :
    (1/100 : ℝ) ≤ (∑ x, (∑ y, if decide (c s(x,y) = j) != (side x ^^ side y ^^ flip)
        then (1 : ℝ) else 0) / n) / n := by
  classical
  have hcount (x : Fin n) :
      n / 6 ≤ (Finset.univ.filter (fun y => c s(x, y) = j)).card ∧
        (Finset.univ.filter (fun y => c s(x, y) = j)).card ≤ n / 6 + 1 := by
    let s := Finset.univ.filter (fun y => y ≠ x ∧ c s(x, y) = j)
    let t := Finset.univ.filter (fun y => c s(x, y) = j)
    have hst : s ⊆ t := by
      intro y hy
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy.2
    have hts : t ⊆ insert x s := by
      intro y hy
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hy ⊢
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyx, hy⟩
    have hs : s.card = n / 6 := hbal x j
    rw [← hs]
    exact ⟨Finset.card_le_card hst, (Finset.card_le_card hts).trans (Finset.card_insert_le x s)⟩
  have heq (x : Fin n) : (∑ y, if decide (c s(x,y) = j) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun y => c s(x,y) = j)).card : ℝ) := by
    simp only [decide_eq_true_eq, ← Finset.sum_filter]
    simp
  have hdecomp : n = 6 * (n / 6) + 1 := by omega
  have hdecompR : (n : ℝ) = 6 * ((n / 6 : ℕ) : ℝ) + 1 := by exact_mod_cast hdecomp
  have hnR : (31 : ℝ) ≤ n := by exact_mod_cast hn
  apply ordered_cut_error_of_low_degree (by omega)
  · intro x
    rw [heq]
    have h := (hcount x).1
    have h' : ((n / 6 : ℕ) : ℝ) ≤ ((Finset.univ.filter (fun y => c s(x,y) = j)).card : ℝ) :=
      by exact_mod_cast h
    linarith
  · intro x
    rw [heq]
    have h := (hcount x).2
    have h' : ((Finset.univ.filter (fun y => c s(x,y) = j)).card : ℝ) ≤
        ((n / 6 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith

theorem ordered_cut_error_of_palette_card_one_or_five {n : ℕ} (hn : 31 ≤ n) (hm : n % 6 = 1)
    (c : Sym2 (Fin n) → Fin 6)
    (hbal : ∀ v : Fin n, ∀ j : Fin 6,
      (Finset.univ.filter (fun w : Fin n => w ≠ v ∧ c s(v, w) = j)).card = n / 6)
    (H : Finset (Fin 6)) (hH : H.card = 1 ∨ H.card = 5)
    (side : Fin n → Bool) (flip : Bool) :
    (1/100 : ℝ) ≤ (∑ x, (∑ y, if decide (c s(x,y) ∈ H) != (side x ^^ side y ^^ flip)
        then (1 : ℝ) else 0) / n) / n := by
  rcases hH with hH | hH
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hH
    simpa only [Finset.mem_singleton] using ordered_cut_error_singleton hn hm c hbal j side flip
  · have hcompl : Hᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hH]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    have heq (x y : Fin n) :
        (decide (c s(x,y) = j) != (side x ^^ side y ^^ !flip)) =
          (decide (c s(x,y) ∈ H) != (side x ^^ side y ^^ flip)) := by
      have hjxy : c s(x,y) = j ↔ c s(x,y) ∉ H := by
        rw [← Finset.mem_singleton, ← hj, Finset.mem_compl]
      simp only [hjxy]
      cases side x <;> cases side y <;> cases flip <;>
        by_cases hh : c s(x,y) ∈ H <;> simp [hh]
    simpa only [heq] using ordered_cut_error_singleton hn hm c hbal j side (!flip)

open Finset OMA.S_erdos_811

/-- Complementary common triangle signatures force a rainbow six-cycle. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c →
  let sig : (Fin n × Fin n × Fin n) → (Fin 6 → ZMod 2) := fun p i =>
    (if c s(p.2.1,p.2.2) = i then 1 else 0) +
    (if c s(p.2.2,p.1) = i then 1 else 0) +
    (if c s(p.1,p.2.1) = i then 1 else 0)
  let T := univ.filter (fun t : Fin 6 → ZMod 2 =>
    η*(n:ℝ)^3 ≤ ((univ.filter (fun p => sig p = t)).card : ℝ))
  (∃ t ∈ T, ∃ s ∈ T, t - s = (fun _ => 1)) → ∃ f, RainbowC6 c f

/-- Without a complementary pair, a longer linear relation among common
triangle signatures is the remaining way to obstruct a cut. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c →
  let sig : (Fin n × Fin n × Fin n) → (Fin 6 → ZMod 2) := fun p i =>
    (if c s(p.2.1,p.2.2) = i then 1 else 0) +
    (if c s(p.2.2,p.1) = i then 1 else 0) +
    (if c s(p.1,p.2.1) = i then 1 else 0)
  let T := univ.filter (fun t : Fin 6 → ZMod 2 =>
    η*(n:ℝ)^3 ≤ ((univ.filter (fun p => sig p = t)).card : ℝ))
  (¬ ∃ t ∈ T, ∃ s ∈ T, t - s = (fun _ => 1)) →
  (∃ D : Finset (Fin 6 → ZMod 2), 2 ≤ D.card ∧ D.card ≤ 5 ∧
    (∀ d ∈ D, ∃ t ∈ T, ∃ s ∈ T, d = t - s) ∧
    (∑ d ∈ D, d) = (fun _ => 1)) →
  ∃ f, RainbowC6 c f

private theorem parity_readout (H : Finset (Fin 6)) (a b d : Fin 6) (v : ZMod 2)
    (h : (∑ i ∈ H, ((if a = i then 1 else 0 : ZMod 2) +
      (if b = i then 1 else 0) + (if d = i then 1 else 0))) = v) :
    (decide (a∈H) ^^ decide (b∈H) ^^ decide (d∈H)) = decide (v = 1) := by
  rw [← h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
  by_cases ha : a∈H <;> by_cases hb : b∈H <;> by_cases hd : d∈H <;>
    simp [ha,hb,hd]
  all_goals decide

theorem main : H1 → H2 → OMA.R_erdos_811_R2.H2 := by
  classical
  intro pair longer δ hδ
  let η : ℝ := min δ (1/100) / 128
  have hη : 0 < η := by dsimp [η]; positivity
  have hmin := min_le_left δ (1/100:ℝ)
  have hmin' := min_le_right δ (1/100:ℝ)
  have herror : 64*η < δ := by dsimp [η]; linarith
  have hsmall : 64*η < 1/100 := by dsimp [η]; linarith
  obtain ⟨N₁,h₁⟩ := pair η hη
  obtain ⟨N₂,h₂⟩ := longer η hη
  refine ⟨max 100 (max N₁ N₂), ?_⟩
  intro n hn hm c bal free
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := by omega
  let sig : (Fin n × Fin n × Fin n) → (Fin 6 → ZMod 2) := fun p i =>
    (if c s(p.2.1,p.2.2) = i then 1 else 0) +
    (if c s(p.2.2,p.1) = i then 1 else 0) +
    (if c s(p.1,p.2.1) = i then 1 else 0)
  let T := univ.filter (fun t : Fin 6 → ZMod 2 =>
    η*(n:ℝ)^3 ≤ ((univ.filter (fun p => sig p = t)).card : ℝ))
  have noPair : ¬ ∃ t ∈ T, ∃ s ∈ T, t - s = (fun _ => 1) := by
    intro h
    obtain ⟨f,hf⟩ := h₁ n (by omega) hm c bal h
    exact free f hf
  have excl : (fun _ => 1 : Fin 6 → ZMod 2) ∉
      Submodule.span (ZMod 2) {v | ∃ t ∈ T, ∃ s ∈ T, v = t-s} := by
    intro h
    have weight (t : Fin 6 → ZMod 2) (ht : t ∈ T) : (∑ i, t i) = 1 := by
      have hcnt := (mem_filter.mp ht).2
      have hpos : 0 < η*(n:ℝ)^3 := mul_pos hη (pow_pos (by exact_mod_cast hnpos) _)
      have hcard : 0 < (univ.filter (fun p => sig p = t)).card := by
        exact_mod_cast hpos.trans_le hcnt
      obtain ⟨p,hp⟩ := Finset.card_pos.mp hcard
      rw [← (mem_filter.mp hp).2]
      simp [sig, Finset.sum_add_distrib]
      decide
    have even_diff : ∀ d ∈ ({d | ∃ t ∈ T, ∃ s ∈ T, d = t-s} : Set (Fin 6 → ZMod 2)), (∑ i, d i) = 0 := by
      rintro d ⟨t,ht,s,hs,rfl⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, weight t ht, weight s hs, sub_self]
    obtain ⟨D,hD,hfive,hsum⟩ := exists_short_sum_of_mem_span _ even_diff _ h
    have htwo : 2 ≤ D.card := by
      by_contra! hlow
      rcases Nat.eq_zero_or_pos D.card with hzero | hpos
      · have hEmpty := Finset.card_eq_zero.mp hzero
        have ht := congrFun hsum (0 : Fin 6)
        simp [hEmpty] at ht
      · obtain ⟨d,hd⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
        obtain ⟨t,ht,s,hs,hds⟩ := hD (show d ∈ D by simp [hd])
        exact noPair ⟨t,ht,s,hs,hds ▸ (by simpa [hd] using hsum : d = _)⟩
    obtain ⟨f,hf⟩ := h₂ n (by omega) hm c bal noPair ⟨D,htwo,hfive,hD,hsum⟩
    exact free f hf
  obtain ⟨H,hodd,v,hv⟩ := odd_coordinate_sum_of_notMem_span_differences T excl
  let b (x y : Fin n) := decide (c s(x,y) ∈ H)
  let flip := decide (v = 1)
  let bad (p : Fin n × Fin n × Fin n) := (b p.2.1 p.2.2 ^^ b p.2.2 p.1 ^^ b p.1 p.2.1) != flip
  have hgood (p) (hp : sig p ∈ T) : bad p = false := by
    have he := parity_readout H _ _ _ v (hv _ hp)
    change ((decide (_ ∈ H) ^^ decide (_ ∈ H) ^^ decide (_ ∈ H)) != decide (v=1)) = false
    rw [he]
    simp
  have hfreq := bad_frequency sig bad hnpos hη hgood
  obtain ⟨side,hside⟩ := exists_side_le_triangle_defect hnpos b (fun x y => by simp [b, Sym2.eq_swap (a:=x) (b:=y)]) flip
  have cut : (∑ x : Fin n, (∑ y : Fin n, if b x y != (side x ^^ side y ^^ flip)
      then (1:ℝ) else 0)/n)/n ≤ 64*η := hside.trans hfreq
  have hc := H.card_le_univ
  simp only [Fintype.card_fin] at hc
  have hext : ¬ (H.card=1 ∨ H.card=5) := by
    intro hex
    have hd := ordered_cut_error_of_palette_card_one_or_five (by omega : 31 ≤ n) hm c bal H hex side flip
    exact hsmall.not_ge (hd.trans cut)
  obtain ⟨j,hj⟩ := hodd
  exact ⟨H,side,flip,by omega,cut.trans_lt herror⟩

end OMA.R_erdos_811_R2_H2_R1
