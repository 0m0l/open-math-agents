import OMAStatements.S_oeis_a338122

/-!
# Regions of three equally spaced fans

Source: Lars Blomberg, OEIS A338122, https://oeis.org/A338122.
Credit: @i-qedaudit.

A region is the nonempty intersection of three open sectors. Rotation acts on
the three indices, and a region fixed by reflection meets the reflection axis.
The resulting congruence modulo six holds for every n ≥ 2. The six strict
half-planes of any sector triple can be tested by eliminating both real
coordinates. No general-position assumption is needed.

For repeated boundary directions, the number-field norm restricts the
squared phases of concurrent lines to the cases in tied_boundary.

The two hypotheses concern the count of feasible cyclic representatives.
H1 is a finite table on 3 through 122. H2 is its linear growth on translating
the number of directions by 120. Together they give Blomberg's recurrence.
-/

namespace OMA.R_oeis_a338122_R1

open OMA.S_oeis_a338122 Real Set
open scoped ComplexConjugate

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The exact sector count, the congruence from rotation and reflection, and
the fact that stopping a ray at a second source preserves the drawn set. -/
theorem regions_by_sectors :
    let tallySectors (n : ℕ) := Nat.card {f : Fin 3 → Fin n //
    (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0}
    (∀ n : ℕ, 2 ≤ n → regionCount n = 3*(tallySectors n : ℤ)+(n%2 : ℕ)) ∧
    (∀ n : ℕ, 2 ≤ n → regionCount n % 6 =
      (3*((if n%2=1 then (7*n-1)/12+1-n/6 else 0 : ℕ):ℤ) + 4*(n%2:ℕ)) % 6) ∧
    (∀ n : ℕ, trace n = {z | ∃ i < 3, ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧
      z = rootPoint 3 i + (t:ℂ)*(rootPoint 3 i*rootPoint n j)}) := by
  classical
  -- Clipping does not alter the union of rays. A ray reaching another source continues in its fan.
  let base (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

  have root_as_power (m i : ℕ) : rootPoint m i = base m ^ i := by
    dsimp only [base]
    rw [← Complex.exp_nat_mul]
    unfold rootPoint
    congr 1
    push_cast
    ring

  have root_norm (m i : ℕ) : ‖rootPoint m i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have root_ne_zero (m i : ℕ) : rootPoint m i ≠ 0 := Complex.exp_ne_zero _
  have root_power {m : ℕ} (hm : 0 < m) (i : ℕ) : rootPoint m i ^ m = 1 := by
    rw [root_as_power, ← pow_mul, Nat.mul_comm, pow_mul]
    dsimp only [base]
    rw [(Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one, one_pow]

  have root_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
      (h : rootPoint m i = rootPoint m j) : i = j := by
    rw [root_as_power, root_as_power] at h
    exact (Complex.isPrimitiveRoot_exp m (Nat.ne_zero_of_lt hi)).pow_inj hi hj h

  have has_index {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m = 1) :
      ∃ i < m, rootPoint m i = z := by
    let : NeZero m := ⟨hm.ne'⟩
    obtain ⟨i, hi, hp⟩ := (Complex.isPrimitiveRoot_exp m hm.ne').eq_pow_of_pow_eq_one hz
    exact ⟨i, hi, (root_as_power m i).trans hp⟩


  have second_intersection {v q : ℂ} {t : ℝ} (hv : ‖v‖ = 1) (hq : ‖q‖ = 1)
      (ht : t ≠ 0) (h : q = 1 + (t : ℂ) * v) : q = -v^2 := by
    have hv' : v * conj v = 1 := by simp [Complex.mul_conj', hv]
    have hq' : q * conj q = 1 := by simp [Complex.mul_conj', hq]
    rw [h, map_add, map_one, map_mul, Complex.conj_ofReal] at hq'
    have he : (t : ℂ) * (v + conj v + t) = 0 := by
      linear_combination hq' - (t:ℂ)^2 * hv'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have he' := (mul_eq_zero.mp he).resolve_left ht'
    rw [h]
    linear_combination v * he' - hv'

  have rotate_chord {n : ℕ} {q v : ℂ} (hq : q^3 = 1) (hv : v^n = 1)
      (h : q = -v^2) : q^n = 1 := by
    have e : q^n = (-1:ℂ)^n := by
      rw [h, ← neg_one_mul, mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, hv]
      simp
    have h2 : (q^n)^2 = 1 := by
      rw [e, ← pow_mul, Nat.mul_comm n, pow_mul]
      norm_num
    have h3 : (q^n)^3 = 1 := by
      rw [← pow_mul, Nat.mul_comm n, pow_mul, hq, one_pow]
    linear_combination h3 - q ^ n * h2

  let fullTrace (n : ℕ) : Set ℂ :=
    {z | ∃ i < 3, ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧
      z = rootPoint 3 i + (t : ℂ) * (rootPoint 3 i * rootPoint n j)}

  have normalized_hit {a b v : ℂ} {t : ℝ} (ha : a ≠ 0)
      (h : b = a + (t : ℂ) * (a*v)) : b / a = 1 + (t:ℂ)*v := by
    apply (div_eq_iff ha).2
    rw [h]
    ring

  have trace_eq_fullTrace (n : ℕ) : trace n = fullTrace n := by
    ext z
    constructor
    · rintro ⟨i,hi,j,hj,t,ht,hz,_⟩
      exact ⟨i,hi,j,hj,t,ht,hz⟩
    · rintro ⟨i,hi,j,hj,t,ht,hz⟩
      by_cases safe : ∀ k < 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
          rootPoint 3 k = rootPoint 3 i + (u : ℂ) * (rootPoint 3 i * rootPoint n j) → t ≤ u
      · exact ⟨i,hi,j,hj,t,ht,hz,safe⟩
      push Not at safe
      obtain ⟨k,hk,hki,u,hu,hh,hut⟩ := safe
      let a := rootPoint 3 i
      let b := rootPoint 3 k
      let v := rootPoint n j
      change b = a + (u:ℂ) * (a*v) at hh
      change z = a + (t:ℂ) * (a*v) at hz
      have hab : b ≠ a := fun e => hki (root_inj hk hi e)
      have hu' : u ≠ 0 := by
        intro e
        apply hab
        simpa [e] using hh
      have ha : a ≠ 0 := root_ne_zero _ _
      have hb : b ≠ 0 := root_ne_zero _ _
      have normratio (m : ℕ) : ‖rootPoint 3 m / a‖ = 1 := by simp [a, root_norm]
      have eqhit : b/a = -v^2 := second_intersection (root_norm _ _) (normratio k) hu'
        (normalized_hit ha hh)
      have qcube : (b/a)^3 = 1 := by
        rw [div_pow, root_power (by decide : 0 < 3), root_power (by decide : 0 < 3), div_one]
      have vn : v^n = 1 := root_power (Nat.zero_lt_of_lt hj) _
      have qn := rotate_chord qcube vn eqhit
      have nnew : ((a*v)/b)^n = 1 := by
        have eq : (a*v)/b = v / (b/a) := by field_simp
        rw [eq, div_pow, qn, vn, div_one]
      obtain ⟨s,hs,hes⟩ := has_index (Nat.zero_lt_of_lt hj) nnew
      have dir : b * rootPoint n s = a*v := by rw [hes]; field_simp
      refine ⟨k,hk,s,hs,t-u,by linarith,?_,?_⟩
      · change z = b + ((t-u:ℝ):ℂ) * (b*rootPoint n s)
        rw [dir, hh, hz, Complex.ofReal_sub]
        ring
      · intro l hl hlk w hw e
        change rootPoint 3 l = b + (w:ℂ) * (b*rootPoint n s) at e
        rw [dir, hh] at e
        have atSum : rootPoint 3 l = a + ((u+w:ℝ):ℂ) * (a*v) := by
          rw [e, Complex.ofReal_add]
          ring
        have hpos : 0 < u + w := by
          have := lt_of_le_of_ne hu (Ne.symm hu')
          linarith
        have es := second_intersection (root_norm n j) (normratio l) hpos.ne'
          (normalized_hit ha atSum)
        have same : rootPoint 3 l = b := by
          have e' := es.trans eqhit.symm
          simpa [ha] using congrArg (fun x : ℂ => x * a) e'
        exact (hlk (root_inj hl hk same)).elim

  -- Use the signs of the two bounding lines to identify each open angular sector.
  let phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
  let step (n : ℕ) : ℝ := 2*π/n

  have root_eq_phase (n j : ℕ) : rootPoint n j = phase (step n * j) := by
    unfold rootPoint phase step
    congr 3
    ring

  have phase_sub (x y : ℝ) : phase (x-y) = phase x / phase y := by
    unfold phase
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

  have phase_period (x : ℝ) : phase (x + 2*π) = phase x := by
    unfold phase
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

  have phase_im (x : ℝ) : (phase x).im = sin x := by
    simp [phase, Complex.exp_mul_I, ← Complex.ofReal_sin]

  have polar {z : ℂ} (h : z ≠ 0) : ∃ r θ : ℝ,
      0 < r ∧ 0 ≤ θ ∧ θ < 2*π ∧ z = (r:ℂ) * phase θ := by
    have hpos := norm_pos_iff.mpr h
    have e := (Complex.norm_mul_exp_arg_mul_I z).symm
    by_cases hθ : 0 ≤ z.arg
    · exact ⟨‖z‖, z.arg, hpos, hθ, by linarith [Complex.arg_le_pi z, Real.pi_pos], e⟩
    · exact ⟨‖z‖, z.arg + 2*π, hpos, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith, by rw [phase_period]; exact e⟩

  let side (n j : ℕ) (y : ℂ) : ℝ := (y / rootPoint n j).im

  have side_polar (n j : ℕ) (r θ : ℝ) :
      side n j ((r:ℂ) * phase θ) = r * sin (θ - step n * j) := by
    dsimp only [side]
    rw [root_eq_phase, mul_div_assoc, ← phase_sub]
    simp [Complex.mul_im, phase_im]

  have sine_wedge {θ a b : ℝ} (ht : 0 ≤ θ) (htu : θ < 2*π)
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2*π) (hw : b-a ≤ π) :
      (0 < sin (θ-a) ∧ sin (θ-b) < 0) ↔ a < θ ∧ θ < b := by
    constructor
    · rintro ⟨hl,hr⟩
      constructor
      · by_contra! h
        have hm : θ-a < -π := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h')) hl
        have hh : 0 ≤ sin (θ-b + 2*π) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_add_two_pi] at hh
        linarith
      · by_contra! h
        have hm : π < θ-b := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) h')) hr
        have hh : sin (θ-a - 2*π) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at hh
        linarith
    · rintro ⟨hl,hr⟩
      exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

  let inWedge {n : ℕ} (j : Fin n) (y : ℂ) : Prop :=
    0 < side n j y ∧ side n (j.val+1) y < 0

  let onFan (n : ℕ) (y : ℂ) : Prop :=
    ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ y = (t:ℂ)*rootPoint n j

  have step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold step
    positivity

  have step_total {n : ℕ} (hn : 0 < n) : step n * n = 2*π := by
    unfold step
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

  have inWedge_polar {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {r θ : ℝ}
      (hr : 0 < r) (ht : 0 ≤ θ) (htu : θ < 2*π) :
      inWedge j ((r:ℂ)*phase θ) ↔ step n * j.val < θ ∧ θ < step n * (j.val+1) := by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs := step_pos (by omega : 0 < n)
    have hj' : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hmax := step_total (by omega : 0 < n)
    unfold inWedge
    rw [side_polar, side_polar]
    push_cast
    have neg_iff (x : ℝ) : r*x < 0 ↔ x < 0 :=
      ⟨fun h => lt_of_not_ge (fun hx => (not_lt_of_ge (mul_nonneg hr.le hx)) h),
        mul_neg_of_pos_of_neg hr⟩
    rw [mul_pos_iff_of_pos_left hr, neg_iff]
    apply sine_wedge ht htu (by positivity)
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hj' hs.le]
    · nlinarith [mul_le_mul_of_nonneg_left hn' hs.le]

  have not_onFan_of_wedge {n : ℕ} (hn : 2 ≤ n) {j : Fin n} {y : ℂ} (hy : inWedge j y) :
      ¬ onFan n y := by
    rintro ⟨k,hk,t,ht,rfl⟩
    have hpos : 0 < t := by
      rcases ht.eq_or_lt with h|h
      · subst t
        simp [inWedge, side] at hy
      · exact h
    rw [root_eq_phase] at hy
    have hs := step_pos (by omega : 0 < n)
    have hk' : (k:ℝ) < n := by exact_mod_cast hk
    have htop : step n * k < 2*π := by
      rw [←step_total (by omega : 0 < n)]
      exact mul_lt_mul_of_pos_left hk' hs
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hpos (by positivity) htop).1 hy
    have h₁' : j.val < k := by exact_mod_cast (lt_of_mul_lt_mul_left h₁ hs.le)
    have h₂' : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left h₂ hs.le)
    omega

  have unique_wedge {n : ℕ} (hn : 2 ≤ n) {y : ℂ} (hy : ¬onFan n y) :
      ∃! j : Fin n, inWedge j y := by
    have hy' : y ≠ 0 := by
      rintro rfl
      exact hy ⟨0,by omega,0,le_rfl,by simp⟩
    obtain ⟨r,θ,hr,ht,htu,e⟩ := polar hy'
    have hs := step_pos (by omega : 0 < n)
    have hx : 0 ≤ θ / step n := div_nonneg ht hs.le
    let k := ⌊θ / step n⌋₊
    have hk : k < n := by
      apply (Nat.floor_lt hx).2
      apply (div_lt_iff₀ hs).2
      rwa [mul_comm, step_total (by omega : 0 < n)]
    have lower : step n * k ≤ θ := by
      have := (le_div_iff₀ hs).1 (Nat.floor_le hx)
      simpa [k,mul_comm] using this
    have strict : step n * k < θ := by
      refine lt_of_le_of_ne lower ?_
      intro eq
      apply hy
      exact ⟨k,hk,r,hr.le,by rw [root_eq_phase,eq]; exact e⟩
    have upper : θ < step n * (k+1) := by
      have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (θ / step n))
      simpa [k,mul_comm] using this
    refine ⟨⟨k,hk⟩, (e ▸ (inWedge_polar hn _ hr ht htu).2 ⟨strict,upper⟩ : _), ?_⟩
    intro j hj
    rw [e] at hj
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hr ht htu).1 hj
    have a : j.val < k+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (h₁.trans upper) hs.le)
    have b : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (strict.trans h₂) hs.le)
    apply Fin.ext
    change j.val = k
    omega

  -- A disjoint partition by connected open sets labels the connected components.
  let componentsOfCells {X I : Type} [TopologicalSpace X]
      (S : Set X) (C : I → Set X)
      (hcov : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i)
      (hd : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j)
      (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, IsPreconnected (C i)) :
      ConnectedComponents S ≃ {i : I // (C i).Nonempty} := by
    let J := {i : I // (C i).Nonempty}
    let U (j : J) : Set S := Subtype.val ⁻¹' C j.1
    have openU (j : J) : IsOpen (U j) := (ho _).preimage continuous_subtype_val
    have cover (x : S) : ∃ j : J, x ∈ U j := by
      obtain ⟨i,hi⟩ := (hcov x).1 x.2
      exact ⟨⟨i,x.val,hi⟩, hi⟩
    have uniqueU {i j : J} {x : S} (hi : x ∈ U i) (hj : x ∈ U j) : i = j :=
      Subtype.ext (hd hi hj)
    have allClopen (j : J) : IsClopen (U j) := by
      have he : (U j)ᶜ = ⋃ k : {k : J // k ≠ j}, U k.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨k,hk⟩ := cover x
          have hne : k ≠ j := fun e => hx (e ▸ hk)
          exact Set.mem_iUnion.2 ⟨⟨k,hne⟩,hk⟩
        · intro hx hj
          obtain ⟨k,hk⟩ := Set.mem_iUnion.1 hx
          exact k.2 (uniqueU hk hj)
      have hcomp : IsOpen (U j)ᶜ := he ▸ isOpen_iUnion fun k => openU k.1
      exact ⟨isOpen_compl_iff.mp hcomp, openU j⟩
    apply ConnectedComponents.equivOfIsClopenOfIsConnected allClopen
    · intro i j hne
      exact Set.disjoint_left.2 fun _ hi hj => hne (uniqueU hi hj)
    · exact Set.iUnion_eq_univ_iff.2 cover
    · intro j
      have hs : C j.1 ⊆ S := fun x hx => (hcov x).2 ⟨j.1,hx⟩
      have he : Subtype.val '' U j = C j.1 := by
        ext x
        exact ⟨fun ⟨y,hy,ey⟩ => ey ▸ hy, fun hx => ⟨⟨x,hs hx⟩,hx,rfl⟩⟩
      obtain ⟨x,hx⟩ := j.2
      refine ⟨⟨⟨x,hs hx⟩,hx⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
      rw [he]
      exact hc _

  -- Each triple of sectors is an intersection of six open half-planes.
  let localCoord (i : Fin 3) (z : ℂ) : ℂ :=
    (z - rootPoint 3 i) / rootPoint 3 i

  have mem_trace_iff (n : ℕ) (z : ℂ) :
      z ∈ trace n ↔ ∃ i : Fin 3, onFan n (localCoord i z) := by
    rw [trace_eq_fullTrace]
    constructor
    · rintro ⟨i,hi,j,hj,t,ht,ez⟩
      refine ⟨⟨i,hi⟩,j,hj,t,ht,?_⟩
      unfold localCoord
      simp only [ez, add_sub_cancel_left]
      field_simp [root_ne_zero]
    · rintro ⟨i,j,hj,t,ht,ez⟩
      refine ⟨i.val,i.isLt,j,hj,t,ht,?_⟩
      have e := (div_eq_iff (root_ne_zero 3 i)).1 ez
      linear_combination e

  let cell {n : ℕ} (js : Fin 3 → Fin n) : Set ℂ :=
    {z | ∀ i : Fin 3, inWedge (js i) (localCoord i z)}

  have cover_iff {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
      z ∈ (trace n)ᶜ ↔ ∃ js : Fin 3 → Fin n, z ∈ cell js := by
    classical
    constructor
    · intro hz
      have h (i : Fin 3) : ∃ j : Fin n, inWedge j (localCoord i z) :=
        (unique_wedge hn (fun he => hz ((mem_trace_iff n z).2 ⟨i,he⟩))).exists
      exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
    · rintro ⟨js,hj⟩ hz
      obtain ⟨i,hi⟩ := (mem_trace_iff n z).1 hz
      exact not_onFan_of_wedge hn (hj i) hi

  have cell_disjoint {n : ℕ} (hn : 2 ≤ n) {a b : Fin 3 → Fin n} {z : ℂ}
      (ha : z ∈ cell a) (hb : z ∈ cell b) : a = b := by
    funext i
    exact (unique_wedge hn (not_onFan_of_wedge hn (ha i))).unique (ha i) (hb i)

  have open_cell {n : ℕ} (js : Fin 3 → Fin n) : IsOpen (cell js) := by
    have he : cell js = ⋂ i : Fin 3, {z | 0 < side n (js i) (localCoord i z)} ∩
        {z | side n ((js i).val+1) (localCoord i z) < 0} := by
      ext z
      simp [cell, inWedge]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter
    · apply isOpen_lt continuous_const
      unfold side localCoord
      fun_prop
    · apply isOpen_lt _ continuous_const
      unfold side localCoord
      fun_prop

  have side_combo {i : Fin 3} {n j : ℕ} (x y : ℂ) (a b : ℝ) (hab : a+b=1) :
      side n j (localCoord i (a • x + b • y)) =
        a * side n j (localCoord i x) + b * side n j (localCoord i y) := by
    have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
    have e : localCoord i (a • x + b • y) / rootPoint n j =
        (a:ℂ) * (localCoord i x / rootPoint n j) +
        (b:ℂ) * (localCoord i y / rootPoint n j) := by
      simp only [localCoord, Complex.real_smul, div_eq_mul_inv]
      linear_combination (rootPoint 3 i) * (rootPoint 3 i)⁻¹ * (rootPoint n j)⁻¹ * hc
    simpa [side, Complex.mul_im] using congrArg Complex.im e

  have combo_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h | h
    · obtain rfl : a = 0 := h.symm
      have : b=1 := by linarith
      simpa [this] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)

  have convex_cell {n : ℕ} (js : Fin 3 → Fin n) : Convex ℝ (cell js) := by
    intro x hx y hy a b ha hb hab i
    obtain ⟨hxl,hxr⟩ := hx i
    obtain ⟨hyl,hyr⟩ := hy i
    constructor
    · rw [side_combo x y a b hab]
      exact combo_pos ha hb hab hxl hyl
    · rw [side_combo x y a b hab]
      have := combo_pos ha hb hab (neg_pos.mpr hxr) (neg_pos.mpr hyr)
      linarith


  let sectorEquiv (n : ℕ) (hn : 2 ≤ n) :
      ConnectedComponents (↥((trace n)ᶜ)) ≃ {js : Fin 3 → Fin n // (cell js).Nonempty} :=
    componentsOfCells _ cell (cover_iff hn) (cell_disjoint hn) open_cell
      fun js => (convex_cell js).isPreconnected

  have region_eq_sectorCount (n : ℕ) (hn : 2 ≤ n) :
      regionCount n = (Nat.card {js : Fin 3 → Fin n // (cell js).Nonempty} : ℤ) := by
    unfold regionCount
    exact_mod_cast Nat.card_congr (sectorEquiv n hn)

  let accepted {n : ℕ} (f : Fin 3 → Fin n) : Prop := (cell f).Nonempty
  have feasible_sector {n : ℕ} (f : Fin 3 → Fin n) : accepted f ↔ (cell f).Nonempty := Iff.rfl
  let countSectors (n : ℕ) := Nat.card {js : Fin 3 → Fin n // accepted js}
  have region_eq_finite (n : ℕ) (hn : 2 ≤ n) : regionCount n = (countSectors n : ℤ) :=
    region_eq_sectorCount n hn

  -- Rotation cycles the three labels. A fixed region contains the center by convexity.
  let third := base 3

  have third_ne_zero : third ≠ 0 := Complex.exp_ne_zero _
  have third_cube : third^3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  have third_quad : third^2+third+1 = 0 := by
    have h : ∑ k ∈ Finset.range 3, third^k = 0 :=
      (Complex.isPrimitiveRoot_exp 3 (by decide)).geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linear_combination h

  have next_start (i : Fin 3) : rootPoint 3 (i+1 : Fin 3).val = third * rootPoint 3 i := by
    rw [root_as_power,root_as_power]
    have h : base 3 ^ 3 = 1 := third_cube
    unfold third
    fin_cases i <;> norm_num [Fin.val_add] <;> ring_nf
    exact h.symm

  let shift {n : ℕ} (f : Fin 3 → Fin n) (i : Fin 3) := f (i+1)

  have shift_three {n : ℕ} (f : Fin 3 → Fin n) : shift (shift (shift f)) = f := by
    funext i
    fin_cases i <;> rfl

  let shiftEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) := {
    toFun := shift
    invFun := fun f => shift (shift f)
    left_inv := shift_three
    right_inv := shift_three }

  have coord_rotation (i : Fin 3) (z : ℂ) :
      localCoord i (z/third) = localCoord (i+1) z := by
    unfold localCoord
    rw [next_start]
    field_simp [third_ne_zero,root_ne_zero]

  have shift_mem {n : ℕ} {f : Fin 3 → Fin n} {z : ℂ} (hz : z ∈ cell f) :
      z/third ∈ cell (shift f) := by
    intro i
    change inWedge (f (i+1)) (localCoord i (z/third))
    rw [coord_rotation]
    exact hz (i+1)

  have shift_feasible {n : ℕ} (f : Fin 3 → Fin n) :
      (accepted (shift f)) ↔ (accepted f) := by
    rw [feasible_sector,feasible_sector]
    constructor
    · rintro ⟨z,h⟩
      have he := shift_mem (shift_mem h)
      rw [shift_three] at he
      exact ⟨_,he⟩
    · rintro ⟨z,h⟩
      exact ⟨_,shift_mem h⟩

  let Diagonal {n : ℕ} (f : Fin 3 → Fin n) : Prop := f 0 = f 1 ∧ f 1 = f 2
  let Canonical {n : ℕ} (f : Fin 3 → Fin n) : Prop := f 0 ≤ f 1 ∧ f 0 < f 2

  have diag_const {n : ℕ} {f : Fin 3 → Fin n} (h : Diagonal f) : f = fun _ => f 0 := by
    funext i
    fin_cases i
    · rfl
    · exact h.1.symm
    · exact (h.1.trans h.2).symm

  have central_mem {n : ℕ} {f : Fin 3 → Fin n} (he : Diagonal f) (h : (cell f).Nonempty) :
      (0:ℂ) ∈ cell f := by
    have hs : shift f = f := by
      conv_lhs => rw [diag_const he]
      exact (diag_const he).symm
    obtain ⟨z,hz⟩ := h
    have h₁ := shift_mem hz
    rw [hs] at h₁
    have h₂ := shift_mem h₁
    rw [hs] at h₂
    have hm := convex_cell f hz h₁ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
    have ha := convex_cell f hm h₂ (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (2:ℝ)/3+1/3=1)
    convert ha using 1
    simp only [Complex.real_smul]
    push_cast
    field_simp [third_ne_zero]
    linear_combination -z * third_quad

  have coord_zero (i : Fin 3) : localCoord i 0 = -1 := by
    simp [localCoord,root_ne_zero]

  have center_wedge {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
      inWedge j (-1) ↔ n%2=1 ∧ j.val=n/2 := by
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hπ : ((1:ℝ):ℂ)*phase π = -1 := by simp [phase,Complex.exp_pi_mul_I]
    rw [← hπ, inWedge_polar hn j (by norm_num) Real.pi_pos.le (by linarith [Real.pi_pos])]
    unfold step
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp, div_mul_eq_mul_div, lt_div_iff₀ hp]
    have lower : 2 * π * j.val < π * n ↔ 2*j.val < n := by
      rw [show 2 * π * (j.val:ℝ) = π * (2*j.val) by ring, mul_lt_mul_iff_right₀ Real.pi_pos]
      norm_cast
    have upper : π * n < 2 * π * (j.val+1) ↔ n < 2*(j.val+1) := by
      rw [show 2 * π * ((j.val:ℝ)+1) = π*(2*(j.val+1)) by ring, mul_lt_mul_iff_right₀ Real.pi_pos]
      norm_cast
    rw [lower,upper]
    omega

  let midIndex (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n/2, by omega⟩

  have diag_iff {n : ℕ} (hn : 2 ≤ n) (f : Fin 3 → Fin n) :
      Diagonal f ∧ (accepted f) ↔ n%2 = 1 ∧ f = fun _ => midIndex n hn := by
    constructor
    · rintro ⟨hd,hf⟩
      have h := central_mem hd ((feasible_sector f).1 hf) 0
      rw [coord_zero,center_wedge hn] at h
      exact ⟨h.1, (diag_const hd).trans (by funext; exact Fin.ext h.2)⟩
    · rintro ⟨h,rfl⟩
      refine ⟨⟨rfl,rfl⟩,(feasible_sector _).2 ⟨0,?_⟩⟩
      intro i
      rw [coord_zero]
      exact (center_wedge hn _).2 ⟨h,rfl⟩

  -- Exactly one of the three cyclic shifts of a nonconstant triple has a weak then strict minimum.
  let tally {T : Type} [Fintype T] (p : T → Prop) : ℕ := by
    classical
    exact ∑ t, if p t then 1 else 0

  have tally_eq_card {T : Type} [Fintype T] (p : T → Prop) :
      tally p = Nat.card {t : T // p t} := by
    classical
    simp [tally, Nat.card_eq_fintype_card, Fintype.card_subtype]


  let orbitCount (n : ℕ) : ℕ :=
    tally fun f : Fin 3 → Fin n => Canonical f ∧ (accepted f)

  have tally_diagonal (n : ℕ) (hn : 2 ≤ n) :
      tally (fun f : Fin 3 → Fin n => Diagonal f ∧ (accepted f)) = n%2 := by
    classical
    unfold tally
    simp_rw [diag_iff hn]
    by_cases h : n%2=1
    · simp [h]
    · have e : n%2=0 := by omega
      simp [e]

  have cyclic_count (n : ℕ) (hn : 2 ≤ n) : countSectors n = 3*orbitCount n + n%2 := by
    classical
    let C (f : Fin 3 → Fin n) : ℕ := if Canonical f ∧ (accepted f) then 1 else 0
    let D (f : Fin 3 → Fin n) : ℕ := if Diagonal f ∧ (accepted f) then 1 else 0
    have pt (f : Fin 3 → Fin n) :
        (if (accepted f) then 1 else 0) =
          D f + C f + C (shift f) + C (shift (shift f)) := by
      dsimp only [D,C]
      have e₂ := (shift_feasible (shift f)).trans (shift_feasible f)
      simp only [e₂,shift_feasible f]
      by_cases h : (accepted f)
      · simp only [h,if_true,and_true,Canonical,Diagonal]
        change 1 = (if f 0 = f 1 ∧ f 1 = f 2 then 1 else 0) +
          (if f 0 ≤ f 1 ∧ f 0 < f 2 then 1 else 0) +
          (if f 1 ≤ f 2 ∧ f 1 < f 0 then 1 else 0) +
          (if f 2 ≤ f 0 ∧ f 2 < f 1 then 1 else 0)
        split_ifs <;> omega
      · simp [h]
    have cyc (g : (Fin 3 → Fin n) → ℕ) : (∑ f, g (shift f)) = ∑ f, g f :=
      (shiftEquiv n).sum_comp g
    have diag : ∑ f, D f = n%2 := by
      calc
        _ = tally (fun f : Fin 3 → Fin n => Diagonal f ∧ (accepted f)) := by
          unfold tally
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : Diagonal x ∧ (accepted x) <;> simp [D,h]
        _ = _ := tally_diagonal n hn
    have cc : ∑ f, C f = orbitCount n := by
      unfold orbitCount tally
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Canonical x ∧ (accepted x) <;> simp [C,h]
    change Nat.card {f : Fin 3 → Fin n // (accepted f)} = _
    rw [←tally_eq_card]
    unfold tally
    simp_rw [pt]
    simp only [Finset.sum_add_distrib]
    rw [cyc C,cyc (fun f => C (shift f)),cyc C,diag,cc]
    omega

  have region_eq_orbits (n : ℕ) (hn : 2 ≤ n) :
      regionCount n = 3*(orbitCount n : ℤ) + (n%2 : ℕ) := by
    rw [region_eq_finite n hn, cyclic_count n hn]
    push_cast
    ring

  have region_mod_three (n : ℕ) (hn : 2 ≤ n) : regionCount n % 3 = (n%2 : ℕ) := by
    rw [region_eq_orbits n hn]
    have h : n%2<2 := Nat.mod_lt _ (by decide)
    omega

  -- Reflection swaps the two nonreal sources and reverses the sector indices.
  have root_conj {n k : ℕ} (hn : 0<n) (hk : k≤n) :
      rootPoint n (n-k) = conj (rootPoint n k) := by
    apply mul_right_cancel₀ (root_ne_zero n k)
    calc
      rootPoint n (n-k) * rootPoint n k = base n ^ (n-k+k) := by
        rw [root_as_power,root_as_power,pow_add]
      _ = 1 := by
        rw [Nat.sub_add_cancel hk]
        exact (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one
      _ = conj (rootPoint n k) * rootPoint n k := by
        rw [mul_comm,Complex.mul_conj',root_norm]
        norm_num

  let mirrorIndex {n : ℕ} (j : Fin n) : Fin n := ⟨n-1-j.val, by have := j.isLt; omega⟩

  have mirror_twice {n : ℕ} (j : Fin n) : mirrorIndex (mirrorIndex j) = j := by
    apply Fin.ext
    change n-1-(n-1-j.val)=j.val
    have := j.isLt
    omega

  have side_conj {n k : ℕ} (hn : 0<n) (hk : k≤n) (y : ℂ) :
      side n k (conj y) = -side n (n-k) y := by
    dsimp only [side]
    rw [root_conj hn hk]
    have e : conj y / rootPoint n k = conj (y / conj (rootPoint n k)) := by simp
    rw [e,Complex.conj_im]

  have mirror_wedge {n : ℕ} (j : Fin n) (y : ℂ) :
      inWedge (mirrorIndex j) (conj y) ↔ inWedge j y := by
    have hj := j.isLt
    have hk := (mirrorIndex j).isLt
    have e₁ : n-(mirrorIndex j).val = j.val+1 := by unfold mirrorIndex; dsimp; omega
    have e₂ : n-((mirrorIndex j).val+1) = j.val := by unfold mirrorIndex; dsimp; omega
    unfold inWedge
    rw [side_conj (by omega : 0<n) hk.le, side_conj (by omega : 0<n) (by omega),e₁,e₂]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

  have conj_start (i : Fin 3) : conj (rootPoint 3 (-i : Fin 3).val) = rootPoint 3 i := by
    fin_cases i
    · simp [root_as_power]
    · exact (root_conj (by decide : 0<3) (by decide : 2≤3)).symm
    · exact (root_conj (by decide : 0<3) (by decide : 1≤3)).symm

  have coord_mirror (i : Fin 3) (z : ℂ) : localCoord i (conj z) = conj (localCoord (-i) z) := by
    unfold localCoord
    rw [map_div₀, map_sub, conj_start]

  let mirror {n : ℕ} (f : Fin 3 → Fin n) (i : Fin 3) := mirrorIndex (f (-i))

  have mirror_inv {n : ℕ} (f : Fin 3 → Fin n) : mirror (mirror f) = f := by
    funext i
    simp [mirror,mirror_twice]

  have mirror_mem {n : ℕ} {f : Fin 3 → Fin n} {z : ℂ} (h : z ∈ cell f) :
      conj z ∈ cell (mirror f) := by
    intro i
    change inWedge (mirrorIndex (f (-i))) (localCoord i (conj z))
    rw [coord_mirror,mirror_wedge]
    exact h _

  have mirror_real {n : ℕ} {f : Fin 3 → Fin n} (he : mirror f = f) (h : (cell f).Nonempty) :
      ∃ x : ℝ, (x:ℂ) ∈ cell f := by
    obtain ⟨z,hz⟩ := h
    have hh := mirror_mem hz
    rw [he] at hh
    have hm := convex_cell f hz hh (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
    refine ⟨z.re, ?_⟩
    convert hm using 1
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

  have coord_real_zero (x : ℝ) : localCoord 0 (x:ℂ) = ((x-1:ℝ):ℂ) := by
    simp [localCoord,root_as_power]

  have real_before {n : ℕ} (hn : 2≤n) {f : Fin 3 → Fin n}
      {x : ℝ} (h : (x:ℂ) ∈ cell f) : x < 1 := by
    by_contra! he
    have hf := not_onFan_of_wedge hn (h 0)
    apply hf
    refine ⟨0,by omega,x-1,by linarith,?_⟩
    simp [coord_real_zero, root_as_power]

  have wedge_scale {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0<r) (z : ℂ) :
      inWedge j ((r:ℂ)*z) ↔ inWedge j z := by
    have sc (k : ℕ) : side n k ((r:ℂ)*z) = r * side n k z := by
      simp [side, mul_div_assoc, Complex.mul_im]
    unfold inWedge
    rw [sc,sc,mul_pos_iff_of_pos_left hr]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,lt_of_not_ge fun hh => (not_lt_of_ge (mul_nonneg hr.le hh)) b⟩
    · exact fun h => ⟨h.1,mul_neg_of_pos_of_neg hr h.2⟩

  have wedge_at_real {n : ℕ} (hn : 2≤n) (j : Fin n) {x : ℝ} (hx : x<1) :
      inWedge j (localCoord 0 (x:ℂ)) ↔ n%2=1 ∧ j.val=n/2 := by
    have e : localCoord 0 (x:ℂ) = ((1-x:ℝ):ℂ)*(-1) := by
      rw [coord_real_zero]
      push_cast
      ring
    rw [e,wedge_scale j (by linarith : 0<1-x),center_wedge hn]

  -- On the real axis before the first source, directions at the upper source run from π/3 to 7π/6.
  have phase_re (x : ℝ) : (phase x).re = cos x := by
    simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos]

  have phase_interpolate (a b θ : ℝ) :
      ((sin (b-θ):ℝ):ℂ)*phase a + ((sin (θ-a):ℝ):ℂ)*phase b =
        ((sin (b-a):ℝ):ℂ)*phase θ := by
    apply Complex.ext
    · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_re,Real.sin_sub]
      ring
    · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,phase_im,Real.sin_sub]
      ring

  let angleScore (a : ℝ) (z : ℂ) := (z/phase a).im

  have angleScore_polar (a r t : ℝ) :
      angleScore a ((r:ℂ)*phase t) = r * sin (t-a) := by
    dsimp only [angleScore]
    rw [mul_div_assoc,←phase_sub]
    simp [Complex.mul_im,phase_im]

  have angleScore_add (a : ℝ) (x y : ℂ) : angleScore a (x+y) = angleScore a x + angleScore a y := by
    simp [angleScore,add_div]

  let axisLeft : ℝ := π/3
  let axisRight : ℝ := 7*π/6


  have coord_axis (x : ℝ) :
      localCoord 1 (x:ℂ) = ((1-x:ℝ):ℂ)*phase axisLeft + ((√3:ℝ):ℂ)*phase axisRight := by
    have eb : rootPoint 3 (1 : Fin 3).val = phase (π-π/3) := by
      rw [root_eq_phase]
      congr 1
      norm_num [step]
      ring
    have er : axisRight = π + π/6 := by unfold axisRight; ring
    unfold localCoord
    apply (div_eq_iff (root_ne_zero 3 (1 : Fin 3).val)).2
    rw [eb,er]
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im,phase_re,phase_im,axisLeft,
        Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three, Real.sin_pi_div_three,
        Real.sin_add,Real.cos_add,Real.sin_pi_div_six,Real.cos_pi_div_six] <;>
      nlinarith [congrArg (fun t : ℝ => x*t) hs, congrArg (fun t : ℝ => √3*t) hs]

  have polar_axis {x r θ : ℝ} (hx : x<1) (hr : 0<r) (ht : 0≤θ) (htu : θ<2*π)
      (e : localCoord 1 (x:ℂ) = (r:ℂ)*phase θ) : axisLeft < θ ∧ θ < axisRight := by
    have hp := Real.pi_pos
    have hw : 0 < axisRight-axisLeft ∧ axisRight-axisLeft < π := by
      unfold axisRight axisLeft
      constructor <;> linarith
    apply (sine_wedge ht htu (by unfold axisLeft; linarith)
      (by linarith [hw.1] : axisLeft<axisRight) (by unfold axisRight; linarith) hw.2.le).1
    rw [coord_axis] at e
    have h₁ := congrArg (angleScore axisLeft) e
    have h₂ := congrArg (angleScore axisRight) e
    simp only [angleScore_add,angleScore_polar,sub_self,sin_zero,mul_zero,zero_add,add_zero] at h₁ h₂
    constructor
    · apply (mul_pos_iff_of_pos_left hr).1
      rw [←h₁]
      exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    · by_contra! hn
      have h := mul_neg_of_pos_of_neg (by linarith : 0<1-x)
        (sin_neg_of_neg_of_neg_pi_lt (by linarith : axisLeft-axisRight<0) (by linarith))
      linarith [mul_nonneg hr.le hn]

  have rescale_chord {A B C X Y Z : ℂ} (hn : B ≠ 0)
      (e : A*X+B*Y=C*Z) (W : ℂ) : (W*A/B)*X+W*Y=(W*C/B)*Z := by
    field_simp [hn]
    linear_combination W * e

  have point_on_axis {θ : ℝ} (hl : axisLeft<θ) (hr : θ<axisRight) :
      ∃ x r : ℝ, x<1 ∧ 0<r ∧ localCoord 1 (x:ℂ) = (r:ℂ)*phase θ := by
    have hp := Real.pi_pos
    have hw : axisRight-axisLeft<π := by unfold axisRight axisLeft; linarith
    have ha : 0<sin (θ-axisLeft) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hb : 0<sin (axisRight-θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : 0<sin (axisRight-axisLeft) := sin_pos_of_pos_of_lt_pi (by linarith) hw
    let t := √3 * sin (axisRight-θ) / sin (θ-axisLeft)
    let r := √3 * sin (axisRight-axisLeft) / sin (θ-axisLeft)
    have ht : 0<t := by dsimp [t]; positivity
    refine ⟨1-t,r,by linarith,by dsimp [r]; positivity,?_⟩
    rw [coord_axis,show 1-(1-t)=t by ring]
    dsimp [t,r]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    have he : ((sin (θ-axisLeft):ℝ):ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    exact rescale_chord he (phase_interpolate axisLeft axisRight θ) ((√3:ℝ):ℂ)

  have meets_axis_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
      (∃ x : ℝ, x<1 ∧ inWedge j (localCoord 1 (x:ℂ))) ↔
        step n*j.val < axisRight ∧ axisLeft < step n*(j.val+1) := by
    constructor
    · rintro ⟨x,hx,hj⟩
      have hy : localCoord 1 (x:ℂ) ≠ 0 := by
        intro e
        rw [e] at hj
        simp [inWedge,side] at hj
      obtain ⟨r,θ,hr,ht,htu,e⟩ := polar hy
      have hθ := polar_axis hx hr ht htu e
      rw [e] at hj
      obtain ⟨a,b⟩ := (inWedge_polar hn j hr ht htu).1 hj
      exact ⟨a.trans hθ.2,hθ.1.trans b⟩
    · rintro ⟨hl,hr⟩
      have hp := Real.pi_pos
      have hs := step_pos (n:=n) (by omega)
      have e : max (step n*j.val) axisLeft < min (step n*(j.val+1)) axisRight :=
        max_lt (lt_min (by nlinarith) hl) (lt_min hr (by unfold axisLeft axisRight; linarith))
      obtain ⟨θ,h₁,h₂⟩ := exists_between e
      have lo := max_lt_iff.1 h₁
      have up := lt_min_iff.1 h₂
      obtain ⟨x,r,hx,hpos,he⟩ := point_on_axis lo.2 up.2
      refine ⟨x,hx,?_⟩
      rw [he]
      exact (inWedge_polar hn j hpos (by linarith [show 0<axisLeft by unfold axisLeft; linarith])
        (by linarith [show axisRight<2*π by unfold axisRight; linarith])).2 ⟨lo.1,up.1⟩

  -- Counting the angular sectors meeting this interval gives the number of reflection-fixed regions.
  let axisIndex (n k : ℕ) : Prop := 12*k < 7*n ∧ n < 6*(k+1)

  have meets_axis_index {n : ℕ} (hn : 2≤n) (j : Fin n) :
      (∃ x : ℝ, x<1 ∧ inWedge j (localCoord 1 (x:ℂ))) ↔ axisIndex n j.val := by
    rw [meets_axis_iff hn]
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    unfold step axisIndex axisLeft axisRight
    rw [div_mul_eq_mul_div (2*π) (n:ℝ) (j.val:ℝ),div_lt_iff₀ hp,
      div_mul_eq_mul_div (2*π) (n:ℝ) ((j.val:ℝ)+1),lt_div_iff₀ hp]
    have l : 2*π*j.val < 7*π/6*n ↔ 12*j.val < 7*n := by
      rw [show 2*π*(j.val:ℝ) = (π/6)*(12*j.val) by ring,
        show 7*π/6*(n:ℝ) = (π/6)*(7*n) by ring,
        mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<π/6)]
      norm_cast
    have r : π/3*n < 2*π*(j.val+1) ↔ n < 6*(j.val+1) := by
      rw [show 2*π*((j.val:ℝ)+1) = (π/3)*(6*(j.val+1)) by ring,
        mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<π/3)]
      norm_cast
    rw [l,r]

  let axisLabel {n : ℕ} (hn : 2≤n) (b : Fin n) : Fin 3 → Fin n := ![midIndex n hn, b, mirrorIndex b]

  have mirror_mid {n : ℕ} (hn : 2≤n) (h : n%2=1) : mirrorIndex (midIndex n hn) = midIndex n hn := by
    apply Fin.ext
    change n-1-n/2=n/2
    omega

  have axisLabel_fixed {n : ℕ} (hn : 2≤n) (h : n%2=1) (b : Fin n) :
      mirror (axisLabel hn b) = axisLabel hn b := by
    funext i
    fin_cases i
    · exact mirror_mid hn h
    · exact mirror_twice b
    · rfl

  have axisLabel_good {n : ℕ} (hn : 2≤n) (h : n%2=1) {b : Fin n} (hb : axisIndex n b) :
      (accepted (axisLabel hn b)) := by
    obtain ⟨x,hx,hw⟩ := (meets_axis_index hn b).2 hb
    apply (feasible_sector _).2
    refine ⟨(x:ℂ), fun i => ?_⟩
    fin_cases i
    · exact (wedge_at_real hn _ hx).2 ⟨h,rfl⟩
    · exact hw
    · change inWedge (mirrorIndex b) (localCoord 2 (x:ℂ))
      have e : localCoord 2 (x:ℂ) = conj (localCoord 1 (x:ℂ)) := by
        simpa [show -(2:Fin 3)=1 by decide] using coord_mirror (2:Fin 3) (x:ℂ)
      rw [e,mirror_wedge]
      exact hw

  have fixed_character {n : ℕ} (hn : 2≤n) {f : Fin 3 → Fin n} (hm : mirror f=f)
      (hf : (accepted f)) : n%2=1 ∧ axisIndex n (f 1) ∧ f=axisLabel hn (f 1) := by
    obtain ⟨x,hx⟩ := mirror_real hm ((feasible_sector _).1 hf)
    have hlt := real_before hn hx
    have h₀ := (wedge_at_real hn (f 0) hlt).1 (hx 0)
    refine ⟨h₀.1,(meets_axis_index hn _).1 ⟨x,hlt,hx 1⟩,?_⟩
    funext i
    fin_cases i
    · exact Fin.ext h₀.2
    · rfl
    · exact (congrFun hm 2).symm

  let fixedEquiv (n : ℕ) (hn : 2≤n) :
      {f : Fin 3 → Fin n // mirror f=f ∧ (accepted f)} ≃
        {b : Fin n // n%2=1 ∧ axisIndex n b.val} := {
    toFun f := ⟨f.val 1,(fixed_character hn f.2.1 f.2.2).1,(fixed_character hn f.2.1 f.2.2).2.1⟩
    invFun b := ⟨axisLabel hn b.val,axisLabel_fixed hn b.2.1 b.val,axisLabel_good hn b.2.1 b.2.2⟩
    left_inv f := Subtype.ext (fixed_character hn f.2.1 f.2.2).2.2.symm
    right_inv _ := rfl }

  let axisCount (n : ℕ) : ℕ := if n%2=1 then (7*n-1)/12 + 1 - n/6 else 0

  have fixed_count (n : ℕ) (hn : 2≤n) :
      tally (fun f : Fin 3 → Fin n => mirror f=f ∧ (accepted f)) = axisCount n := by
    classical
    rw [tally_eq_card,Nat.card_congr (fixedEquiv n hn),Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    rw [Fin.sum_univ_eq_sum_range (fun b => if n%2=1 ∧ axisIndex n b then 1 else 0)]
    by_cases h : n%2=1
    · simp only [h, true_and, axisCount, if_true]
      rw [←Finset.sum_filter]
      have eq : (Finset.range n).filter (axisIndex n) = Finset.Icc (n/6) ((7*n-1)/12) := by
        ext i
        simp [axisIndex]
        omega
      simp [eq,Nat.add_comm]
    · simp [h,axisCount]

  -- Count reflected pairs and combine the congruences modulo two and three.
  have tally_involution {T : Type} [Fintype T] (e : T ≃ T)
      (hinv : ∀ x, e (e x) = x) (P : T → Prop) (he : ∀ x, P (e x) ↔ P x) :
      tally P % 2 = tally (fun x => e x=x ∧ P x) % 2 := by
    classical
    let key := Fintype.equivFin T
    let C (x : T) : ℕ := if key x < key (e x) ∧ P x then 1 else 0
    let D (x : T) : ℕ := if e x=x ∧ P x then 1 else 0
    have per (x : T) : (if P x then 1 else 0) = D x + C x + C (e x) := by
      dsimp only [D,C]
      rw [he,hinv]
      by_cases h : P x
      · simp only [h,and_true,if_true]
        rcases lt_trichotomy (key x) (key (e x)) with hh|hh|hh
        · have hn : e x ≠ x := fun eq => hh.ne (congrArg key eq.symm)
          simp [hh,hn,not_lt_of_gt hh]
        · have eq := key.injective hh
          simp [eq.symm]
        · have hn : e x ≠ x := fun eq => hh.ne (congrArg key eq)
          simp [hh,hn,not_lt_of_gt hh]
      · simp [h]
    have s : ∑ x, D x = tally (fun x => e x=x ∧ P x) := by
      unfold tally
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : e x=x ∧ P x <;> simp [D,h]
    have eq : tally P = tally (fun x => e x=x ∧ P x) + 2*(∑ x, C x) := by
      calc
        tally P = ∑ x, (D x + C x + C (e x)) := by
          unfold tally
          exact Finset.sum_congr rfl (fun x _ => per x)
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,e.sum_comp C,s]; omega
    omega

  let mirrorEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) :=
    ⟨mirror, mirror, mirror_inv, mirror_inv⟩

  have mirror_feasible {n : ℕ} (f : Fin 3 → Fin n) :
      (accepted (mirror f)) ↔ (accepted f) := by
    rw [feasible_sector,feasible_sector]
    constructor
    · rintro ⟨z,h⟩
      have hh := mirror_mem h
      rw [mirror_inv] at hh
      exact ⟨_,hh⟩
    · rintro ⟨z,h⟩
      exact ⟨_,mirror_mem h⟩

  have sector_mod_two (n : ℕ) (hn : 2≤n) : countSectors n % 2 = axisCount n % 2 := by
    have h := tally_involution (mirrorEquiv n) mirror_inv
      (fun f => (accepted f)) mirror_feasible
    change tally _ % 2 = tally (fun f : Fin 3 → Fin n => mirror f=f ∧ (accepted f))%2 at h
    rw [fixed_count n hn,tally_eq_card] at h
    exact h


  have region_mod_six (n : ℕ) (hn : 2≤n) :
      regionCount n % 6 = (3*(axisCount n:ℤ) + 4*(n%2:ℕ)) % 6 := by
    have h₁ := region_mod_three n hn
    have h₂ := sector_mod_two n hn
    rw [region_eq_finite n hn] at h₁ ⊢
    omega
  have count_eq (n : ℕ) : orbitCount n = Nat.card {f : Fin 3 → Fin n // Canonical f ∧ accepted f} :=
    tally_eq_card _
  refine ⟨?_, region_mod_six, trace_eq_fullTrace⟩
  intro m hm
  have hh := region_eq_orbits m hm
  rw [count_eq] at hh
  exact hh

open OMA.S_oeis_a338122

/-- Fourier–Motzkin elimination for a finite family of strict planar inequalities.
The right side has no quantification over real points. It handles horizontal,
parallel, and coincident boundaries. -/
theorem strict_halfplanes {I : Type} [Fintype I] (P : I → ℝ × ℝ × ℝ) :
    (∃ x y : ℝ, ∀ i, 0 < (P i).1*x + (P i).2.1*y + (P i).2.2) ↔
    let R : I ⊕ (I × I) → ℝ × ℝ := fun
    | .inl i => if (P i).2.1 = 0 then ((P i).1, (P i).2.2) else (0,1)
    | .inr (i,j) => if 0 < (P i).2.1 ∧ (P j).2.1 < 0 then
        ((P i).2.1*(P j).1 - (P j).2.1*(P i).1,
         (P i).2.1*(P j).2.2 - (P j).2.1*(P i).2.2) else (0,1)
  (∀ i, (R i).1 = 0 → 0 < (R i).2) ∧
    ∀ i j, 0 < (R i).1 → (R j).1 < 0 → 0 < (R i).1*(R j).2 - (R j).1*(R i).2 := by
  classical
  have finite_between (L U : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
      ∃ t : ℝ, (∀ a ∈ L, a < t) ∧ (∀ b ∈ U, t < b) := by
    by_cases hl : L.Nonempty
    · by_cases hu : U.Nonempty
      · obtain ⟨t,hat,hbt⟩ := exists_between (h _ (L.max'_mem hl) _ (U.min'_mem hu))
        exact ⟨t,fun a ha => (L.le_max' a ha).trans_lt hat,
          fun b hb => hbt.trans_le (U.min'_le b hb)⟩
      · refine ⟨L.max' hl + 1, fun a ha => ?_, fun b hb => (hu ⟨b,hb⟩).elim⟩
        linarith [L.le_max' a ha]
    · by_cases hu : U.Nonempty
      · refine ⟨U.min' hu - 1, fun a ha => (hl ⟨a,ha⟩).elim, fun b hb => ?_⟩
        linarith [U.min'_le b hb]
      · exact ⟨0,fun a ha => (hl ⟨a,ha⟩).elim, fun b hb => (hu ⟨b,hb⟩).elim⟩


  let passes {I : Type} (w : I → (ℝ × ℝ)) : Prop :=
    (∀ i, (w i).1 = 0 → 0 < (w i).2) ∧
    ∀ i j, 0 < (w i).1 → (w j).1 < 0 →
      0 < (w i).1 * (w j).2 - (w j).1 * (w i).2

  have one_dimensional {I : Type} [Fintype I] (w : I → (ℝ × ℝ)) :
      (∃ t : ℝ, ∀ i, 0 < (w i).1*t + (w i).2) ↔ passes w := by
    classical
    constructor
    · rintro ⟨t,h⟩
      constructor
      · intro i hi
        simpa [hi] using h i
      · intro i j hi hj
        have h₁ := mul_pos hi (h j)
        have h₂ := mul_neg_of_neg_of_pos hj (h i)
        nlinarith only [h₁,h₂]
    · rintro ⟨hz,hp⟩
      let val (i : I) : ℝ := -(w i).2 / (w i).1
      let L := (Finset.univ.filter fun i : I => 0 < (w i).1).image val
      let U := (Finset.univ.filter fun i : I => (w i).1 < 0).image val
      have cmp : ∀ l ∈ L, ∀ u ∈ U, l < u := by
        intro l hl u hu
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        change -(w i).2 / (w i).1 < -(w j).2 / (w j).1
        apply (div_lt_iff₀ hi').2
        rw [div_mul_eq_mul_div]
        apply (lt_div_iff_of_neg hj').2
        linarith [hp i j hi' hj']
      obtain ⟨t,hL,hU⟩ := finite_between L U cmp
      refine ⟨t,fun i => ?_⟩
      rcases lt_trichotomy (w i).1 0 with h|h|h
      · have hv : val i ∈ U := Finset.mem_image_of_mem val (by simp [h])
        have h' := (lt_div_iff_of_neg h).1 (hU _ hv)
        nlinarith
      · simpa [h] using hz i h
      · have hv : val i ∈ L := Finset.mem_image_of_mem val (by simp [h])
        have h' := (div_lt_iff₀ h).1 (hL _ hv)
        nlinarith


  let evalP (p : (ℝ × ℝ × ℝ)) (x y : ℝ) : ℝ := p.1*x + p.2.1*y + p.2.2


  let projected {I : Type} (P : I → (ℝ × ℝ × ℝ)) : I ⊕ (I × I) → (ℝ × ℝ)
    | .inl i => if (P i).2.1 = 0 then ⟨(P i).1, (P i).2.2⟩ else ⟨0,1⟩
    | .inr (i,j) => if 0 < (P i).2.1 ∧ (P j).2.1 < 0 then
        ⟨(P i).2.1*(P j).1 - (P j).2.1*(P i).1,
         (P i).2.1*(P j).2.2 - (P j).2.1*(P i).2.2⟩ else ⟨0,1⟩

  let feasible {I : Type} (P : I → (ℝ × ℝ × ℝ)) : Prop := passes (projected P)

  have vertical_iff {I : Type} [Fintype I] (P : I → (ℝ × ℝ × ℝ)) (x : ℝ) :
      (∃ y : ℝ, ∀ i, 0 < evalP (P i) x y) ↔
      ∀ j, 0 < (projected P j).1*x + (projected P j).2 := by
    let w (i : I) : (ℝ × ℝ) := ⟨(P i).2.1, (P i).1*x + (P i).2.2⟩
    have e : (∃ y : ℝ, ∀ i, 0 < evalP (P i) x y) ↔ passes w := by
      rw [← one_dimensional]
      simp only [evalP, w, add_comm, add_assoc]
    rw [e]
    constructor
    · rintro ⟨hz,hp⟩ (i|⟨i,j⟩)
      · by_cases he : (P i).2.1=0
        · simpa [projected,he,w] using hz i he
        · simp [projected,he]
      · by_cases he : 0 < (P i).2.1 ∧ (P j).2.1 < 0
        · simp only [projected,if_pos he]
          have eq := hp i j he.1 he.2
          dsimp [w] at eq
          linarith only [eq]
        · simp [projected,he]
    · intro h
      constructor
      · intro i hi
        change (P i).2.1 = 0 at hi
        simpa [projected,hi,w] using h (.inl i)
      · intro i j hi hj
        change 0 < (P i).2.1 at hi
        change (P j).2.1 < 0 at hj
        have hh := h (.inr (i,j))
        simp only [projected,if_pos (And.intro hi hj)] at hh
        dsimp [w]
        linarith only [hh]

  have feasible_iff {I : Type} [Fintype I] (P : I → (ℝ × ℝ × ℝ)) :
      feasible P ↔ ∃ x y : ℝ, ∀ i, 0 < evalP (P i) x y := by
    unfold feasible
    rw [← one_dimensional]
    exact exists_congr fun x => (vertical_iff P x).symm
  exact (feasible_iff P).symm

/-- Coefficients for the six half-planes of a sector triple. Applying
strict_halfplanes gives an exact, finite sign test for its contribution. -/
theorem sector_inequalities {n : ℕ} (f : Fin 3 → Fin n) :
    (∃ z : ℂ, ∀ i : Fin 3, let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0) ↔
    let P (k : Fin 3 × Bool) : ℝ × ℝ × ℝ :=
      let a := rootPoint 3 k.1
      let j := if k.2 then (f k.1).val+1 else (f k.1).val
      let s : ℝ := if k.2 then -1 else 1
      let w := a⁻¹ * (rootPoint n j)⁻¹
      (s*w.im, s*w.re, -s*(a*w).im)
    ∃ x y : ℝ, ∀ k, 0 < (P k).1*x + (P k).2.1*y + (P k).2.2 := by
  let P (k : Fin 3 × Bool) : ℝ × ℝ × ℝ :=
    let a := rootPoint 3 k.1
    let j := if k.2 then (f k.1).val+1 else (f k.1).val
    let s : ℝ := if k.2 then -1 else 1
    let w := a⁻¹ * (rootPoint n j)⁻¹
    (s*w.im,s*w.re,-s*(a*w).im)
  have formula (i : Fin 3) (j : ℕ) (z : ℂ) :
      ((z-rootPoint 3 i)/rootPoint 3 i/rootPoint n j).im =
        z.re*((rootPoint 3 i)⁻¹*(rootPoint n j)⁻¹).im +
        z.im*((rootPoint 3 i)⁻¹*(rootPoint n j)⁻¹).re -
        (rootPoint 3 i*((rootPoint 3 i)⁻¹*(rootPoint n j)⁻¹)).im := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,sub_mul,Complex.sub_im,Complex.mul_im]
  have eq (z : ℂ) : (∀ i : Fin 3, let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0) ↔
      ∀ k, 0 < (P k).1*z.re + (P k).2.1*z.im + (P k).2.2 := by
    constructor
    · intro h ⟨i,b⟩
      obtain ⟨lo,hi⟩ := h i
      rw [formula] at lo hi
      cases b <;> simp only [P,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_neg] <;> linarith
    · intro h i
      obtain l := h (i,false)
      obtain u := h (i,true)
      simp only [P,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_neg] at l u
      dsimp only
      rw [formula,formula]
      constructor <;> linarith
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z.re,z.im,(eq z).1 hz⟩
  · rintro ⟨x,y,h⟩
    exact ⟨⟨x,y⟩,(eq ⟨x,y⟩).2 h⟩

open scoped NumberField

/-- The isosceles six-term relation has only the trivial and primitive-sixth
root cases. The number-field norm forces equality in the triangle inequality
at one complex embedding. -/
theorem tied_root_field {K : Type*} [Field K] [NumberField K] {u w : K} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hu : u^n=1) (hw : w^m=1)
    (rel : 2*u+w=u^2+2*u*w) :
    (w=1 ∧ u^2=1) ∨ (w^2-w+1=0 ∧ u=1-w) := by
  by_cases h : w=1
  · left
    refine ⟨h,?_⟩
    rw [h] at rel
    linear_combination -rel
  right
  have hi : IsIntegral ℤ w := (show IsIntegral ℤ (w^m) by rw [hw]; exact isIntegral_one).of_pow hm
  let d : 𝓞 K := ⟨1-w,isIntegral_one.sub hi⟩
  have hd : d ≠ 0 := by
    intro z
    have e : (1:K)-w=0 := congrArg Subtype.val z
    exact h (sub_eq_zero.mp e).symm
  obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm hd
  change 1 ≤ ‖σ (1-w)‖ at hσ
  have large : 1 ≤ ‖1-σ w‖ := by simpa using hσ
  have un : ‖σ u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hu,map_one]) hn.ne'
  have wn : ‖σ w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hw,map_one]) hm.ne'
  have rel' : 2*σ u+σ w=(σ u)^2+2*σ u*σ w := by
    have hh := congrArg σ rel
    simpa only [map_add,map_mul,map_pow,map_ofNat] using hh
  have v : 2*σ u*(1-σ w)=(σ u)^2-σ w := by linear_combination rel'
  have nv : ‖(σ u)^2-σ w‖ = 2*‖1-σ w‖ := by simp [←v,un]
  have top : ‖(σ u)^2-σ w‖ ≤ 2 := by
    calc
      _ ≤ ‖(σ u)^2‖ + ‖σ w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow,un,wn]; norm_num
  have extreme : ‖(σ u)^2-σ w‖ = 2 := by linarith
  have parallelogram := parallelogram_law_with_norm ℝ ((σ u)^2) (σ w)
  have hz : ‖(σ u)^2+σ w‖ = 0 := by
    rw [extreme,norm_pow,un,wn] at parallelogram
    nlinarith
  have minus : u^2+w=0 := σ.injective (by simpa using norm_eq_zero.mp hz)
  have une : u ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hu
  have fac : 2*u*(u-(1-w)) = 0 := by linear_combination minus - rel
  have u_eq : u=1-w := sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_left (mul_ne_zero (by norm_num) une))
  exact ⟨by rw [u_eq] at minus; linear_combination minus,u_eq⟩

theorem tied_root_complex {u w : ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hu : u^n=1) (hw : w^m=1) (rel : 2*u+w=u^2+2*u*w) :
    (w=1 ∧ u^2=1) ∨ (w^2-w+1=0 ∧ u=1-w) := by
  let K := IntermediateField.adjoin ℚ ({u,w} : Set ℂ)
  have ui : IsIntegral ℚ u := IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_one)
  have wi : IsIntegral ℚ w := IsIntegral.of_pow hm (by rw [hw]; exact isIntegral_one)
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin_pair ui wi
  let : NumberField K := {}
  let U : K := ⟨u, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let W : K := ⟨w, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hU : U^n=1 := Subtype.ext hu
  have hW : W^m=1 := Subtype.ext hw
  have hrel : 2*U+W=U^2+2*U*W := Subtype.ext rel
  rcases tied_root_field hn hm hU hW hrel with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩
  · exact Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩

lemma line_identity {A v z : ℂ} {t : ℝ} (ha : ‖A‖=1) (hv : ‖v‖=1)
    (h : z=A+(t:ℂ)*(A*v)) :
    z-A^2*v^2*conj z=A*(1-v^2) := by
  have eA : A*conj A=1 := by simp [Complex.mul_conj',ha]
  have eD : (A*v)*(conj A*conj v)=1 := by
    rw [←map_mul,Complex.mul_conj',norm_mul,ha,hv]
    norm_num
  rw [h,map_add,map_mul,Complex.conj_ofReal,map_mul]
  linear_combination -A*v^2*eA - (t:ℂ)*(A*v)*eD

/-- A genuine triple of supporting lines with the same local angle at the
first two sources forces the third squared phase to be one or a primitive
sixth root. -/
theorem tied_boundary (n : ℕ) (a c : Fin n) (z : ℂ)
    (line : ∀ i : Fin 3, ∃ t : ℝ, z=rootPoint 3 i+(t:ℂ)*(rootPoint 3 i*
      rootPoint n (if i=2 then c.val else a.val))) :
    let u := (rootPoint n a)^2
    let w := (rootPoint n c)^2
    (w=1 ∧ u^2=1) ∨ (w^2-w+1=0 ∧ u=1-w) := by
  let base (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

  have root_as_power (m i : ℕ) : rootPoint m i = base m ^ i := by
    dsimp only [base]
    rw [← Complex.exp_nat_mul]
    unfold rootPoint
    congr 1
    push_cast
    ring

  have root_norm (m i : ℕ) : ‖rootPoint m i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have root_ne_zero (m i : ℕ) : rootPoint m i ≠ 0 := Complex.exp_ne_zero _
  have root_power {m : ℕ} (hm : 0 < m) (i : ℕ) : rootPoint m i ^ m = 1 := by
    rw [root_as_power, ← pow_mul, Nat.mul_comm, pow_mul]
    dsimp only [base]
    rw [(Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one, one_pow]


  let third := base 3
  have third_ne_zero : third ≠ 0 := Complex.exp_ne_zero _
  have third_cube : third^3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  let u := (rootPoint n a)^2
  let w := (rootPoint n c)^2
  let r := base 3
  have hn : 0<n := Nat.zero_lt_of_lt a.isLt
  have ord (j : Fin n) : ((rootPoint n j)^2)^n=1 := by
    rw [←pow_mul,Nat.mul_comm 2,pow_mul,root_power hn,one_pow]
  apply tied_root_complex hn hn (ord a) (ord c)
  have h (i : Fin 3) := let ⟨_,ht⟩ := line i
    line_identity (root_norm 3 i) (root_norm n _) ht
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have s₀ : rootPoint 3 (0 : Fin 3).val=1 := by simp [root_as_power]
  have s₁ : rootPoint 3 (1 : Fin 3).val=r := by simp [root_as_power,r]
  have s₂ : rootPoint 3 (2 : Fin 3).val=r^2 := by rw [root_as_power]; rfl
  simp only [s₀,one_pow,one_mul,show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 2 by decide,s₁,s₂] at h0 h1 h2
  have hc : r^3=1 := third_cube
  have hf : (r^2)^2 = r := by linear_combination r*hc
  rw [hf] at h2
  change z-u*conj z = 1-u at h0
  change z-r^2*u*conj z = r*(1-u) at h1
  change z-r*w*conj z = r^2*(1-w) at h2
  have cop : (r^2-r) ≠ 0 := by
    have hr : r ≠ 0 := third_ne_zero
    have ho : r ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)
    simpa [show r^2-r=r*(r-1) by ring,hr,ho] using mul_ne_zero hr (sub_ne_zero.mpr ho)
  have f : (r^2-r)*(2*u+w-u^2-2*u*w)=0 := by
    linear_combination -(r^2*u-r*w)*h0 - (r*w-u)*h1 - (u-r^2*u)*h2 + r*u*(1-w)*hc
  have := (mul_eq_zero.mp f).resolve_left cop
  linear_combination this

open OMA.S_oeis_a338122

/-- Check one period of the predicted region table, using canonical triples of
sectors. Membership amounts to feasibility of six strict linear inequalities. -/
def H1 : Prop :=
  let tallySectors (n : ℕ) := Nat.card {f : Fin 3 → Fin n //
    (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0}
  let lin (r : ℕ) : ℤ := match r%12 with
    | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
  let offset (r : ℕ) : ℤ := match r%12 with
    | 0 => if r=0 then 0 else if r=60 then -24 else if r%24=0 then 192 else 168
    | 1 => -10 | 3 => -2 | 4 | 8 => if r%24=4 ∨ r%24=20 then 24 else 48
    | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0
  ∀ n : ℕ, 3 ≤ n → n ≤ 122 →
    12*(tallySectors n : ℤ) + 4*(n%2 : ℕ) =
      3*(n:ℤ)^2 + lin (n%120)*n + offset (n%120)

/-- The increase in the number of feasible cyclic representatives as each fan
gains 120 directions. Only the slope, of period 12, appears in this identity. -/
def H2 : Prop :=
  let tallySectors (n : ℕ) := Nat.card {f : Fin 3 → Fin n //
    (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0}
  let lin (r : ℕ) : ℤ := match r%12 with
    | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
  ∀ n : ℕ, 3 ≤ n →
    (tallySectors (n+120) : ℤ) - (tallySectors n : ℤ) = 60*(n:ℤ) + 3600 + 10*lin (n%120)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1900000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338122.main := by
  intro h₁ h₂
  let tallySectors (n : ℕ) := Nat.card {f : Fin 3 → Fin n //
    (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z-rootPoint 3 i)/rootPoint 3 i
      0 < (y/rootPoint n (f i)).im ∧ (y/rootPoint n ((f i).val+1)).im < 0}
  let lin (r : ℕ) : ℤ := match r%12 with
    | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
  let offset (r : ℕ) : ℤ := match r%12 with
    | 0 => if r=0 then 0 else if r=60 then -24 else if r%24=0 then 192 else 168
    | 1 => -10 | 3 => -2 | 4 | 8 => if r%24=4 ∨ r%24=20 then 24 else 48
    | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0
  let slope (n : ℕ) := lin (n%120)
  let num (n : ℕ) : ℤ := 3*(n:ℤ)^2 + slope n*n + offset (n%120)
  let window (f : ℕ → ℤ) (k : ℕ) :=
    f (k+76)+f (k+72)-f (k+64)-f (k+60)-f (k+16)-f (k+12)+f (k+4)+f k
  have seed (n : ℕ) (hl : 3≤n) (hu : n≤122) :
      12*(tallySectors n : ℤ)+4*(n%2:ℕ) = num n := h₁ n hl hu
  have incr (n : ℕ) (hl : 3≤n) :
      (tallySectors (n+120):ℤ) - (tallySectors n:ℤ) = 60*(n:ℤ)+3600+10*slope n := h₂ n hl
  have shift (k t : ℕ) : num (k+120*t) =
      num k + 720*t*k + 43200*(t:ℤ)^2 + 120*t*slope k := by
    have hm : (k+120*t)%120 = k%120 := by simp
    simp only [num,slope,hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have allN (n : ℕ) (hn : 3≤n) : 12*(tallySectors n:ℤ)+4*(n%2:ℕ) = num n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hb : n≤122
      · exact seed n hn hb
      · let k := n-120
        have kge : 3≤k := by dsimp [k]; omega
        have klt : k<n := by dsimp [k]; omega
        obtain e := ih k klt kge
        have eq : n = k+120 := by dsimp [k]; omega
        have es := shift k 1
        have et := incr k kge
        norm_num at es
        have hm : (k+120)%2 = k%2 := by omega
        rw [eq,hm,es]
        linarith
  have global (n : ℕ) (hn : 3≤n) : 4*regionCount n = num n := by
    have eg : regionCount n = 3*(tallySectors n : ℤ)+(n%2 : ℕ) :=
      regions_by_sectors.1 n (by omega)
    linarith [allN n hn]
  have checked : ∀ r : Fin 120, window num r.val = 8640 ∧ window slope r.val = 0 := by
    dsimp only [window,num,slope,lin,offset]
    decide
  have window_shift (k t : ℕ) : window num (k+120*t) =
      window num k + 120*t*window slope k := by
    have e (j : ℕ) : num (k+120*t+j) =
        num (k+j)+720*t*(k+j)+43200*(t:ℤ)^2+120*t*slope (k+j) := by
      rw [show k+120*t+j=k+j+120*t by omega,shift]
      push_cast
      ring
    unfold window
    simp only [e,shift,Nat.cast_ofNat]
    ring
  have window_all (k : ℕ) : window num k = 8640 := by
    let r : Fin 120 := ⟨k%120,Nat.mod_lt _ (by decide)⟩
    have e : k=r.val+120*(k/120) := by dsimp [r]; omega
    rw [e,window_shift,(checked r).1,(checked r).2,mul_zero,add_zero]
  intro n hn
  let k := n-76
  have hk : 3≤k := by dsimp [k]; omega
  have e : n=k+76 := by dsimp [k]; omega
  rw [e]
  have get (j : ℕ) : num (k+j) = 4*regionCount (k+j) := (global _ (by omega)).symm
  have t := window_all k
  dsimp only [window] at t
  simp only [get,←global k hk] at t
  simp only [show k+76-4=k+72 by omega, show k+76-12=k+64 by omega,
    show k+76-16=k+60 by omega, show k+76-60=k+16 by omega,
    show k+76-64=k+12 by omega, show k+76-72=k+4 by omega, show k+76-76=k by omega]
  linarith

end OMA.R_oeis_a338122_R1
