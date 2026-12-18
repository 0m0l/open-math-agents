import OMAStatements.S_mo_300550

namespace OMA.S_mo_300550

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sqrt33_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)

private theorem qValue_add (x y : Q33) : qValue (qAdd x y) = qValue x + qValue y := by
  simp only [qValue, qAdd, Rat.cast_add]
  ring

private theorem qValue_sub (x y : Q33) : qValue (qSub x y) = qValue x - qValue y := by
  simp only [qValue, qSub, Rat.cast_sub]
  ring

private theorem qValue_mul (x y : Q33) : qValue (qMul x y) = qValue x * qValue y := by
  simp only [qValue, qMul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * sqrt33_sq

private theorem sqrt33_irrational : Irrational (Real.sqrt 33) := by
  apply (irrational_sqrt_ofNat_iff (n := 33)).2
  rintro ⟨n, hn⟩
  have hn' : n * n = (33 : ℕ) := hn.symm
  rcases (show n ≤ 5 ∨ 6 ≤ n by omega) with h | h
  · have hbound : n * n ≤ 25 := Nat.mul_le_mul h h
    omega
  · have hbound : 36 ≤ n * n := Nat.mul_le_mul h h
    omega

private theorem qValue_injective : Function.Injective qValue := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change (a : ℝ) + (b : ℝ) * Real.sqrt 33 = (c : ℝ) + (d : ℝ) * Real.sqrt 33 at h
  have hb : b = d := by
    by_contra hbd
    apply sqrt33_irrational
    refine ⟨(c - a) / (b - d), ?_⟩
    push_cast
    have hden : (b : ℝ) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr fun h => hbd (Rat.cast_injective h)
    exact (div_eq_iff hden).mpr (by linarith only [h])
  subst d
  have ha : (a : ℝ) = (c : ℝ) := by linarith only [h]
  exact Prod.ext (Rat.cast_injective ha) rfl

private theorem plane_injective : Function.Injective plane := by
  intro u v h
  have h₁ : qValue u.1 = qValue v.1 := congrArg Prod.fst h
  have h₂ : Real.sqrt 3 * qValue u.2 = Real.sqrt 3 * qValue v.2 := congrArg Prod.snd h
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  exact Prod.ext (qValue_injective h₁)
    (qValue_injective ((mul_right_inj' hs.ne').mp h₂))

private theorem plane_sub (u v : Point) : plane (sub u v) = difference (plane u) (plane v) := by
  simp only [plane, sub, difference, qValue_sub, mul_sub]

private theorem plane_add (u v : Point) : plane (add u v) = translate (plane u) (plane v) := by
  simp only [plane, add, translate, qValue_add, mul_add]

private theorem plane_mul (u v : Point) : plane (mul u v) = complexProduct (plane u) (plane v) := by
  simp only [plane, mul, complexProduct, qValue_add, qValue_sub, qValue_mul]
  have h3 : qValue (3, 0) = 3 := by norm_num [qValue]
  rw [h3]
  apply Prod.ext
  · change qValue u.1 * qValue v.1 - 3 * (qValue u.2 * qValue v.2) =
      qValue u.1 * qValue v.1 - (Real.sqrt 3 * qValue u.2) * (Real.sqrt 3 * qValue v.2)
    linear_combination qValue u.2 * qValue v.2 * sqrt3_sq
  · dsimp
    ring

private theorem plane_origin : plane origin = (0, 0) := by norm_num [plane, origin, qValue]

private theorem normSq_value (u : Point) :
    qValue (normSq u) = (plane u).1 ^ 2 + (plane u).2 ^ 2 := by
  simp only [normSq, plane, qValue_add, qValue_mul]
  have h3 : qValue (3, 0) = 3 := by norm_num [qValue]
  rw [h3]
  linear_combination -(qValue u.2)^2 * sqrt3_sq

private theorem plane_unit (u : Point) : unit (plane u) ↔ normSq u = (1, 0) := by
  change (plane u).1 ^ 2 + (plane u).2 ^ 2 = 1 ↔ _
  rw [← normSq_value, ← show qValue (1, 0) = 1 by norm_num [qValue]]
  exact qValue_injective.eq_iff

private theorem plane_hex : plane hex = rotationVector (Real.pi / 3) := by
  simp [plane, hex, qValue, rotationVector, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor

private theorem tilt_sin : Real.sin tiltAngle = Real.sqrt 3 / 6 := by
  have hpos := Real.sqrt_nonneg 3
  apply Real.sin_arcsin
  · linarith
  · nlinarith only [hpos, sqrt3_sq, sq_nonneg (Real.sqrt 3 - 3)]

private theorem tilt_cos : Real.cos tiltAngle = Real.sqrt 33 / 6 := by
  have hsq : (Real.sqrt 3 / 6)^2 = 1 / 12 := by nlinarith only [sqrt3_sq]
  unfold tiltAngle
  rw [Real.cos_arcsin, hsq]
  calc
    Real.sqrt (1 - 1 / 12) = Real.sqrt (33 / 36) := by norm_num
    _ = Real.sqrt 33 / 6 := by rw [Real.sqrt_div (by norm_num)]; norm_num

private theorem plane_tilt : plane tilt = rotationVector tiltAngle := by
  simp [plane, tilt, qValue, rotationVector, tilt_cos, tilt_sin]
  constructor <;> norm_num <;> ring

private theorem plane_tiltInv : plane tiltInv = rotationVector (-tiltAngle) := by
  simp [plane, tiltInv, qValue, rotationVector, tilt_cos, tilt_sin]
  constructor <;> norm_num <;> ring

private theorem mem_edgeVectors_plane (vertices : List Point) (t : ℝ × ℝ) :
    t ∈ directions (vertices.map plane) ↔ t ∈ (edgeVectors vertices).map plane := by
  simp only [directions, Set.mem_ofPred_eq, edgeVectors, List.mem_flatMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl, huv⟩
    rw [← plane_sub, plane_unit] at huv
    exact ⟨sub v u, ⟨u, hu, ⟨⟨v, hv, rfl⟩, huv⟩⟩, plane_sub v u⟩
  · rintro ⟨w, ⟨u, hu, ⟨⟨v, hv, rfl⟩, hw⟩⟩, rfl⟩
    exact ⟨plane u, ⟨u, hu, rfl⟩, plane v, ⟨v, hv, rfl⟩, plane_sub v u, (plane_unit _).mpr hw⟩

private def contained (xs ys : List Point) : Bool := xs.all fun x => decide (x ∈ ys)

private theorem mem_of_contained {xs ys : List Point} (h : contained xs ys = true)
    {x : Point} (hx : x ∈ xs) : x ∈ ys :=
  of_decide_eq_true ((List.all_eq_true.mp h) x hx)

private theorem map_mem_iff {xs ys : List Point} (h₁ : contained xs ys = true)
    (h₂ : contained ys xs = true) (t : ℝ × ℝ) : t ∈ xs.map plane ↔ t ∈ ys.map plane := by
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (mem_of_contained h₁ hx)
  · rintro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (mem_of_contained h₂ hx)

private theorem unit_product (r w : Plane) (hr : unit r) :
    unit (complexProduct r w) ↔ unit w := by
  unfold unit at hr ⊢
  simp only [complexProduct]
  rw [show (r.1 * w.1 - r.2 * w.2) ^ 2 + (r.1 * w.2 + r.2 * w.1) ^ 2 =
      (r.1 ^ 2 + r.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) by ring, hr, one_mul]

private theorem difference_placed (p r u v : Plane) :
    difference (translate p (complexProduct r v)) (translate p (complexProduct r u)) =
      complexProduct r (difference v u) := by
  apply Prod.ext <;> simp only [difference, translate, complexProduct] <;> ring

private theorem directions_placed (p : Placement) (t : Plane)
    (hrot : unit (plane (hexPow p.2.val))) :
    t ∈ directions (placedU p) ↔
      ∃ w ∈ directions (U.map plane), t = complexProduct (plane (hexPow p.2.val)) w := by
  constructor
  · rintro ⟨_, hu, _, hv, rfl, hd⟩
    rw [placedU, List.mem_map] at hu hv
    obtain ⟨u, hu', rfl⟩ := hu
    obtain ⟨v, hv', rfl⟩ := hv
    rw [difference_placed] at hd ⊢
    exact ⟨difference v u, ⟨u, hu', v, hv', rfl, (unit_product _ _ hrot).mp hd⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl, hw⟩, rfl⟩
    let r := plane (hexPow p.2.val)
    exact ⟨translate p.1 (complexProduct r u), List.mem_map_of_mem hu,
      translate p.1 (complexProduct r v), List.mem_map_of_mem hv,
      (difference_placed p.1 r u v).symm, (unit_product _ _ hrot).mpr hw⟩

private def rotated (k : Fin 6) (xs : List Point) : List Point :=
  xs.map (mul (hexPow k.val))

private def snapToLattice (u : Point) : Point :=
  latticePoint ⌊12 * u.1.1⌋ ⌊12 * u.1.2⌋ ⌊12 * u.2.1⌋ ⌊12 * u.2.2⌋

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rotation_checks :
    ((List.finRange 6).all fun k =>
      decide (normSq (hexPow k.val) = (1, 0)) &&
      contained (rotated k threeClasses) threeClasses &&
      contained threeClasses (rotated k threeClasses) &&
      (rotated k U).all fun u => decide (snapToLattice u = u)) = true := by
  decide +kernel

private theorem rotation_data (k : Fin 6) :
    normSq (hexPow k.val) = (1, 0) ∧
    contained (rotated k threeClasses) threeClasses = true ∧
    contained threeClasses (rotated k threeClasses) = true ∧
    ∀ u ∈ rotated k U, snapToLattice u = u := by
  have h := List.all_eq_true.mp rotation_checks k (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun u hu =>
    of_decide_eq_true (List.all_eq_true.mp h.2 u hu)⟩

private theorem placed_classes
    (hU : ∀ t, t ∈ directions (U.map plane) ↔ t ∈ threeClasses.map plane)
    (p : Placement) (t : Plane) :
    t ∈ directions (placedU p) ↔ t ∈ threeClasses.map plane := by
  obtain ⟨hr, h₁, h₂, _⟩ := rotation_data p.2
  rw [directions_placed p t ((plane_unit _).mpr hr)]
  refine Iff.trans ?_ (map_mem_iff h₁ h₂ t)
  simp only [hU, rotated, List.mem_map]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, plane_mul _ _⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, plane_mul _ _⟩

private theorem union_classes
    (hcopy : ∀ p t, t ∈ directions (placedU p) ↔ t ∈ threeClasses.map plane)
    (copies : List Placement) (hne : copies ≠ []) (t : Plane) :
    t ∈ unionDirections copies ↔ t ∈ threeClasses.map plane := by
  constructor
  · rintro ⟨p, _, hp⟩
    exact (hcopy p t).mp hp
  · intro ht
    cases copies with
    | nil => contradiction
    | cons p ps => exact ⟨p, by simp, (hcopy p t).mpr ht⟩

private theorem lattice_add (a b c d e f g h : ℤ) :
    add (latticePoint a b c d) (latticePoint e f g h) =
      latticePoint (a + e) (b + f) (c + g) (d + h) := by
  simp only [add, qAdd, latticePoint, Int.cast_add, add_div]

private theorem lattice_sub (a b c d e f g h : ℤ) :
    sub (latticePoint a b c d) (latticePoint e f g h) =
      latticePoint (a - e) (b - f) (c - g) (d - h) := by
  simp only [sub, qSub, latticePoint, Int.cast_sub, sub_div]

private theorem placed_offset (p : Placement) (w : Plane) (hw : w ∈ placedU p) :
    onLattice p.1 w := by
  rw [placedU, List.mem_map] at hw
  obtain ⟨_, hv, rfl⟩ := hw
  rw [List.mem_map] at hv
  obtain ⟨v, hV, rfl⟩ := hv
  have hm : mul (hexPow p.2.val) v ∈ rotated p.2 U := List.mem_map_of_mem hV
  have hs := (rotation_data p.2).2.2.2 _ hm
  have he : difference (translate p.1 (complexProduct (plane (hexPow p.2.val)) (plane v)))
      p.1 = plane (mul (hexPow p.2.val) v) := by
    rw [plane_mul]
    apply Prod.ext <;> simp [difference, translate]
  rw [← hs] at he
  exact ⟨_, _, _, _, he⟩

private theorem onLattice_trans {base pos w : Plane}
    (hp : onLattice base pos) (hw : onLattice pos w) : onLattice base w := by
  obtain ⟨a, b, c, d, hp⟩ := hp
  obtain ⟨e, f, g, h, hw⟩ := hw
  refine ⟨a + e, b + f, c + g, d + h, ?_⟩
  rw [← lattice_add, plane_add, ← hp, ← hw]
  apply Prod.ext <;> simp only [difference, translate] <;> ring

private theorem onLattice_diff {base v u : Plane}
    (hv : onLattice base v) (hu : onLattice base u) :
    ∃ a b c d : ℤ, difference v u = plane (latticePoint a b c d) := by
  obtain ⟨a, b, c, d, hv⟩ := hv
  obtain ⟨e, f, g, h, hu⟩ := hu
  refine ⟨a - e, b - f, c - g, d - h, ?_⟩
  rw [← lattice_sub, plane_sub, ← hv, ← hu]
  apply Prod.ext <;> simp only [difference] <;> ring

private theorem overlap_placement (base : Plane) (p q : Placement) (w : Plane)
    (hp : onLattice base p.1) (hw : w ∈ placedU p) (hq : w ∈ placedU q) :
    onLattice base q.1 := by
  obtain ⟨a, b, c, d, he⟩ := onLattice_trans hp (placed_offset p w hw)
  obtain ⟨e, f, g, h, hf⟩ := placed_offset q w hq
  refine ⟨a - e, b - f, c - g, d - h, ?_⟩
  rw [← lattice_sub, plane_sub, ← he, ← hf]
  apply Prod.ext <;> simp only [difference] <;> ring

private def integers (n : ℕ) : List ℤ :=
  (List.range (2 * n + 1)).map fun (k : ℕ) => (k : ℤ) - (n : ℤ)

private theorem mem_integers {n : ℕ} {a : ℤ}
    (hl : -(n : ℤ) ≤ a) (hu : a ≤ (n : ℤ)) : a ∈ integers n := by
  rw [integers, List.mem_map]
  refine ⟨(a + (n : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
/-- The two coefficient equations characterize unit length in the integer coordinates. -/
private theorem lattice_check :
    ((integers 12).all fun a => (integers 2).all fun b =>
      (integers 6).all fun c => (integers 1).all fun d =>
        if a*a + 33*(b*b) + 3*(c*c) + 99*(d*d) = 144 ∧ a*b + 3*(c*d) = 0 then
          decide (latticePoint a b c d ∈ threeClasses)
        else true) = true := by decide +kernel

private theorem lattice_unit_class (a b c d : ℤ) (h : unit (plane (latticePoint a b c d))) :
    plane (latticePoint a b c d) ∈ threeClasses.map plane := by
  have hn := (plane_unit _).mp h
  have h₁ := congrArg Prod.fst hn
  have h₂ := congrArg Prod.snd hn
  simp only [normSq, qAdd, qMul, latticePoint, mul_zero, zero_mul, add_zero] at h₁ h₂
  have hsum : a*a + 33*(b*b) + 3*(c*c) + 99*(d*d) = 144 := by
    exact_mod_cast (show (a : ℚ)*(a : ℚ) + 33*((b : ℚ)*(b : ℚ)) +
      3*((c : ℚ)*(c : ℚ)) + 99*((d : ℚ)*(d : ℚ)) = 144 by linear_combination 144 * h₁)
  have hcross : a*b + 3*(c*d) = 0 := by
    exact_mod_cast (show (a : ℚ)*(b : ℚ) + 3*((c : ℚ)*(d : ℚ)) = 0 by
      linear_combination 72 * h₂)
  have haHi : a ≤ 12 := by
    by_contra hbad
    have ha : 13 ≤ a := by omega
    nlinarith only [hsum, ha, mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a - 13 by omega),
      sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have haLo : -12 ≤ a := by
    by_contra hbad
    have ha : a ≤ -13 := by omega
    nlinarith only [hsum, ha, mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a - 13 by omega),
      sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hbHi : b ≤ 2 := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ b - 3 by omega),
      (show 3 ≤ b by omega), sq_nonneg a, sq_nonneg c, sq_nonneg d]
  have hbLo : -2 ≤ b := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ -b by omega) (show 0 ≤ -b - 3 by omega),
      (show 3 ≤ -b by omega), sq_nonneg a, sq_nonneg c, sq_nonneg d]
  have hcHi : c ≤ 6 := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ c - 7 by omega),
      (show 7 ≤ c by omega), sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hcLo : -6 ≤ c := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ -c by omega) (show 0 ≤ -c - 7 by omega),
      (show 7 ≤ -c by omega), sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have hdHi : d ≤ 1 := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d - 2 by omega),
      (show 2 ≤ d by omega), sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hdLo : -1 ≤ d := by
    by_contra hbad
    nlinarith only [hsum, mul_nonneg (show 0 ≤ -d by omega) (show 0 ≤ -d - 2 by omega),
      (show 2 ≤ -d by omega), sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lattice_check
      a (mem_integers haLo haHi)) b (mem_integers hbLo hbHi)) c (mem_integers hcLo hcHi))
    d (mem_integers hdLo hdHi)
  rw [if_pos ⟨hsum, hcross⟩] at h
  exact List.mem_map_of_mem (of_decide_eq_true h)

private theorem combined_classes
    (hcopy : ∀ p t, t ∈ directions (placedU p) ↔ t ∈ threeClasses.map plane)
    (base : Plane) (copies : List Placement) (hne : copies ≠ [])
    (hoff : ∀ p ∈ copies, onLattice base p.1) (t : Plane) :
    t ∈ directions (combinedVertices copies) ↔ t ∈ threeClasses.map plane := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl, hunit⟩
    obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨q, hq, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, b, c, d, he⟩ := onLattice_diff
      (onLattice_trans (hoff q hq) (placed_offset q v hv))
      (onLattice_trans (hoff p hp) (placed_offset p u hu))
    rw [he] at hunit ⊢
    exact lattice_unit_class a b c d hunit
  · intro ht
    obtain ⟨p, hp, u, hu, v, hv, he, hunit⟩ := (union_classes hcopy copies hne t).mpr ht
    exact ⟨u, List.mem_flatMap.mpr ⟨p, hp, hu⟩,
      v, List.mem_flatMap.mpr ⟨p, hp, hv⟩, he, hunit⟩

private theorem assembly_alignment {copies : List Placement} (built : OverlapAssembly copies) :
    ∃ base, copies ≠ [] ∧ ∀ p ∈ copies, onLattice base p.1 := by
  induction built with
  | single p =>
    refine ⟨p.1, by simp, ?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨0, 0, 0, 0, by norm_num [difference, latticePoint, plane, qValue]⟩
  | attach _ q shared ih =>
    obtain ⟨base, _, hoff⟩ := ih
    obtain ⟨p, hp, w, hw, hq⟩ := shared
    refine ⟨base, by simp, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      exact overlap_placement base p q w (hoff p hp) hw hq
    · exact hoff r hr

private def overlap : List Point :=
  (turnedSpindle tiltInv).filter fun x => decide (x ∈ turnedSpindle tilt)

private theorem mem_overlap_plane (t : ℝ × ℝ) :
    t ∈ (turnedSpindle tiltInv).map plane ∧ t ∈ (turnedSpindle tilt).map plane ↔
    t ∈ overlap.map plane := by
  simp only [overlap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
    obtain rfl := plane_injective he
    exact ⟨v, ⟨hu, hv⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, ⟨u, hv, rfl⟩⟩

private theorem spokes_unit :
    (fiveClasses.all fun v => decide (normSq v = (1, 0))) = true := by decide +kernel

private theorem plane_spokes (t : ℝ × ℝ) (ht : t ∈ V.map plane) :
    unit (difference t (plane origin)) ↔ t ∈ fiveClasses.map plane := by
  have hdiff : difference t (plane origin) = t := by
    rw [plane_origin]
    cases t
    simp [difference]
  rw [hdiff]
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [plane_origin, unit] at h
    · exact List.mem_map_of_mem hv
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact (plane_unit v).mpr (of_decide_eq_true ((List.all_eq_true.mp spokes_unit) _ hv))

private theorem plane_one : plane one = rotationVector 0 := by
  norm_num [plane, one, qValue, rotationVector]

private theorem rotation_product (a b : ℝ) :
    complexProduct (rotationVector a) (rotationVector b) = rotationVector (a + b) := by
  simp [complexProduct, rotationVector, Real.cos_add, Real.sin_add, add_comm]

private theorem hex_angle (i : ℕ) :
    plane (hexPow i) = rotationVector ((i : ℝ) * (Real.pi / 3)) := by
  induction i with
  | zero => simpa [hexPow] using plane_one
  | succ i ih =>
    rw [hexPow, plane_mul, plane_hex, ih, rotation_product, Nat.cast_succ]
    congr 1
    ring

private def extendedRepresentatives : List Point :=
  [mul tiltInv tiltInv, tiltInv, one, tilt, mul tilt tilt]

private theorem extended_angles (r : Plane) :
    r ∈ extendedRepresentatives.map plane ↔ ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 ∧
      r = rotationVector ((j : ℝ) * tiltAngle) := by
  have hneg : plane (mul tiltInv tiltInv) = rotationVector ((-2 : ℝ) * tiltAngle) := by
    rw [plane_mul, plane_tiltInv, rotation_product]
    congr 1
    ring
  have hpos : plane (mul tilt tilt) = rotationVector (2 * tiltAngle) := by
    rw [plane_mul, plane_tilt, rotation_product]
    congr 1
    ring
  simp only [extendedRepresentatives, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, hneg, hpos, plane_one, plane_tilt, plane_tiltInv]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨-2, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨j, hj₁, hj₂, rfl⟩
    interval_cases j <;> norm_num

private theorem five_angles (t : Plane) :
    t ∈ fiveClasses.map plane ↔ ∃ (i : Fin 6) (j : ℤ), -2 ≤ j ∧ j ≤ 2 ∧
      t = rotationVector ((i.val : ℝ) * (Real.pi / 3) + (j : ℝ) * tiltAngle) := by
  change t ∈ (extendedRepresentatives.flatMap orbit).map plane ↔ _
  simp only [List.mem_map, List.mem_flatMap, orbit, List.mem_range]
  constructor
  · rintro ⟨_, ⟨r, hr, i, hi, rfl⟩, rfl⟩
    obtain ⟨j, hj₁, hj₂, hj⟩ := (extended_angles _).mp (List.mem_map_of_mem hr)
    exact ⟨⟨i, hi⟩, j, hj₁, hj₂, by rw [plane_mul, hex_angle, hj, rotation_product]⟩
  · rintro ⟨i, j, hj₁, hj₂, rfl⟩
    obtain ⟨r, hr, he⟩ := List.mem_map.mp ((extended_angles _).mpr ⟨j, hj₁, hj₂, rfl⟩)
    exact ⟨_, ⟨r, hr, i.val, i.isLt, rfl⟩, by
      rw [plane_mul, hex_angle, he, rotation_product]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem finite_checks :
    U.length = 15 ∧ threeClasses.Nodup ∧ threeClasses.length = 18 ∧ V.Nodup ∧ V.length = 31 ∧
    contained (edgeVectors U) threeClasses = true ∧
    contained threeClasses (edgeVectors U) = true ∧
    contained overlap sharedRhombus = true ∧ contained sharedRhombus overlap = true ∧
    contained (edgeVectors tightSpindles) fiveClasses = true ∧
    contained fiveClasses (edgeVectors tightSpindles) = true ∧
    contained (edgeVectors V) fiveClasses = true ∧
    contained fiveClasses (edgeVectors V) = true := by decide +kernel

end OMA.S_mo_300550

open OMA.S_mo_300550 in
theorem OMA.solution : type_of% @OMA.S_mo_300550.main := by
  obtain ⟨hU, hThree, h18, hV, hCount, hU₁, hU₂, hO₁, hO₂, hT₁, hT₂, hV₁, hV₂⟩ := finite_checks
  have hOriginal t := (mem_edgeVectors_plane U t).trans (map_mem_iff hU₁ hU₂ t)
  have hPlaced := placed_classes hOriginal
  refine ⟨plane_mul, plane_hex, plane_tilt, plane_tiltInv, hU, hOriginal,
    hThree.map plane_injective, h18, hPlaced, union_classes hPlaced,
    (fun _ p hp w hw => onLattice_trans hp (placed_offset p w hw)), overlap_placement,
    combined_classes hPlaced, ?_, ?_, ?_, hV.map plane_injective, hCount, ?_, five_angles, plane_spokes⟩
  · intro copies built
    obtain ⟨base, hne, hoff⟩ := assembly_alignment built
    exact combined_classes hPlaced base copies hne hoff
  · exact fun t => (mem_overlap_plane t).trans (map_mem_iff hO₁ hO₂ t)
  · exact fun t => (mem_edgeVectors_plane tightSpindles t).trans (map_mem_iff hT₁ hT₂ t)
  · exact fun t => (mem_edgeVectors_plane V t).trans (map_mem_iff hV₁ hV₂ t)
