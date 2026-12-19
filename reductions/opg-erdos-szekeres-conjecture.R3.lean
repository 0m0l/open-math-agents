import OMAStatements.S_opg_erdos_szekeres_conjecture

/-! Realize the configuration on an integer grid by simultaneous rounding.
Convex-quadruple transport leaves a finite lattice branch and the high-level branch.
The four-point locality lemma and triangle case adapt Oceanswave's earlier reduction.
-/

/-! The triangle test in terms of all three signed subareas. -/

namespace LatticeOrderType

open Set Finset
open OMA.S_opg_erdos_szekeres_conjecture

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : E2) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem orient_zero_of_collinear {a b c : E2}
    (h : Collinear ℝ ({a,b,c} : Set E2)) : orient a b c = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,hu⟩ := hv b (by simp)
  obtain ⟨w,hw⟩ := hv c (by simp)
  have hcoord (p : E2) (r : ℝ) (e : p = r • v +ᵥ a) (i : Fin 2) :
      p i-a i=r*v i := by
    have eq := congrArg (fun z : E2 => z i) e
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at eq
    linarith
  unfold orient
  rw [hcoord b u hu 0,hcoord b u hu 1,hcoord c w hw 0,hcoord c w hw 1]
  ring

theorem collinear_of_orient_zero {a b c : E2} (hab : a ≠ b) (h : orient a b c = 0) :
    Collinear ℝ ({a,b,c} : Set E2) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b-a,?_⟩
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with hq | hq | hq
  · exact ⟨0,by rw [hq]; simp⟩
  · exact ⟨1,by rw [hq]; simp⟩
  rw [hq]
  have hne : b 0-a 0 ≠ 0 ∨ b 1-a 1 ≠ 0 := by
    by_contra! hh
    apply hab
    ext i
    fin_cases i
    · simpa using (sub_eq_zero.mp hh.1).symm
    · simpa using (sub_eq_zero.mp hh.2).symm
  unfold orient at h
  rcases hne with hz | hz
  · refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
      linear_combination h
  · refine ⟨(c 1-a 1)/(b 1-a 1),?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linear_combination -h
    · simp
      field_simp
      ring

private theorem orient_linear (a b p q : E2) (s t : ℝ) (hst : s+t=1) :
    orient a b (s • p+t • q)=s*orient a b p+t*orient a b q := by
  have ht : t=1-s := by linarith
  subst t
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem halfplane (a b : E2) (k : ℝ) :
    Convex ℝ {p : E2 | 0≤k*orient a b p} := by
  intro p hp q hq s t hs ht he
  change 0≤k*orient a b p at hp
  change 0≤k*orient a b q at hq
  change 0≤k*orient a b (s • p+t • q)
  rw [orient_linear a b p q s t he]
  calc
    0 ≤ s*(k*orient a b p)+t*(k*orient a b q) := add_nonneg (mul_nonneg hs hp) (mul_nonneg ht hq)
    _ = _ := by ring

private theorem hull_side {a b c p : E2} (hp : p ∈ convexHull ℝ ({a,b,c} : Set E2)) :
    0≤orient a b c*orient a b p := by
  apply convexHull_min _ (halfplane a b (orient a b c)) hp
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  change 0≤orient a b c*orient a b q
  rcases hq with hq | hq | hq <;> rw [hq]
  · simp [orient]
  · have hor : orient a b b=0 := by unfold orient; ring
    rw [hor,mul_zero]
  · exact mul_self_nonneg _

private theorem cyclic (a b c : E2) : orient b c a = orient a b c := by
  unfold orient
  ring

theorem triangle_test {a b c p : E2} (hD : orient a b c ≠ 0) :
    p ∈ convexHull ℝ ({a,b,c} : Set E2) ↔
      0≤orient a b c*orient b c p ∧ 0≤orient a b c*orient c a p ∧
      0≤orient a b c*orient a b p := by
  constructor
  · intro hp
    have hs₁ : ({b,c,a} : Set E2)={a,b,c} := by ext q; simp [or_left_comm,or_comm]
    have hs₂ : ({c,a,b} : Set E2)={a,b,c} := by ext q; simp [or_left_comm,or_comm]
    have h₁ := hull_side (hs₁.symm ▸ hp)
    have h₂ := hull_side (hs₂.symm ▸ hp)
    rw [cyclic a b c] at h₁
    rw [cyclic b c a,cyclic a b c] at h₂
    exact ⟨h₁,h₂,hull_side hp⟩
  · intro h
    let D := orient a b c
    let w : Fin 3 → ℝ := ![orient b c p/D, orient c a p/D, orient a b p/D]
    let v : Fin 3 → E2 := ![a,b,c]
    have hD' : D ≠ 0 := hD
    have nonneg {m : ℝ} (hm : 0≤D*m) : 0 ≤ m/D := by
      rw [show m/D=(D*m)/D^2 by field_simp [hD']]
      exact div_nonneg hm (sq_nonneg D)
    have hw₀ (i : Fin 3) : 0≤w i := by
      fin_cases i
      · exact nonneg h.1
      · exact nonneg h.2.1
      · exact nonneg h.2.2
    have hw₁ : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_three]
      change orient b c p/D + orient c a p/D + orient a b p/D = 1
      field_simp [hD']
      dsimp [D]
      unfold orient
      ring
    have hv (i : Fin 3) : v i ∈ ({a,b,c} : Set E2) := by
      fin_cases i <;> simp [v]
    have center : Finset.univ.centerMass w v = p := by
      rw [Finset.centerMass,hw₁,inv_one,one_smul,Fin.sum_univ_three]
      change (orient b c p/D) • a + (orient c a p/D) • b + (orient a b p/D) • c = p
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> field_simp [hD'] <;> dsimp [D] <;> unfold orient <;> ring
    rw [← center]
    exact Finset.univ.centerMass_mem_convexHull (fun i _ => hw₀ i) (by rw [hw₁]; norm_num)
      (fun i _ => hv i)


end LatticeOrderType

/-! Common integer grids approximate every finite planar order type. -/

namespace LatticeOrderType

open Filter Finset Set
open scoped Topology

private def SameSign (a b : ℝ) : Prop :=
  (0<a ↔ 0<b) ∧ (a<0 ↔ b<0)

theorem product_nonneg_iff {a b c d : ℝ} (ha : SameSign a b) (hc : SameSign c d) :
    0≤a*c ↔ 0≤b*d := by
  rw [mul_nonneg_iff, mul_nonneg_iff]
  have h1 : 0≤a ↔ 0≤b := by simpa only [not_lt] using not_congr ha.2
  have h2 : 0≤c ↔ 0≤d := by simpa only [not_lt] using not_congr hc.2
  have h3 : a≤0 ↔ b≤0 := by simpa only [not_lt] using not_congr ha.1
  have h4 : c≤0 ↔ d≤0 := by simpa only [not_lt] using not_congr hc.1
  rw [h1,h2,h3,h4]

private noncomputable def roundCoord (m : ℕ) (r : ℝ) : ℝ :=
  (⌊((m:ℝ)+1)*r⌋ : ℤ) / ((m:ℝ)+1)

private theorem roundCoord_tendsto (r : ℝ) :
    Tendsto (fun m => roundCoord m r) atTop (𝓝 r) := by
  have hlow : Tendsto (fun m : ℕ => r-1/((m:ℝ)+1)) atTop (𝓝 r) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := r)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro m
    let M : ℝ := (m:ℝ)+1
    have hM : 0<M := by dsimp [M]; positivity
    change r-1/M ≤ (⌊M*r⌋ : ℤ)/M
    apply (le_div_iff₀ hM).mpr
    rw [sub_mul,div_mul_cancel₀ _ hM.ne']
    have hh := Int.lt_floor_add_one (M*r)
    linarith
  · intro m
    let M : ℝ := (m:ℝ)+1
    have hM : 0<M := by dsimp [M]; positivity
    change (⌊M*r⌋ : ℤ)/M ≤ r
    apply (div_le_iff₀ hM).mpr
    simpa [mul_comm] using Int.floor_le (M*r)

private noncomputable def roundPoint (m : ℕ) (p : E2) : E2 :=
  WithLp.toLp 2 (fun i => roundCoord m (p i))

private noncomputable def intPoint (m : ℕ) (p : E2) : E2 :=
  WithLp.toLp 2 (fun i => (⌊((m:ℝ)+1)*p i⌋ : ℤ))

private theorem roundPoint_tendsto (p : E2) :
    Tendsto (fun m => roundPoint m p) atTop (𝓝 p) := by
  have hp : Tendsto (fun m i => roundCoord m (p i)) atTop (𝓝 (fun i => p i)) :=
    tendsto_pi_nhds.mpr (fun i => roundCoord_tendsto (p i))
  simpa only [roundPoint, Function.comp_def, WithLp.toLp_ofLp] using
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.tendsto.comp hp

private theorem intPoint_apply (m : ℕ) (p : E2) (i : Fin 2) :
    intPoint m p i = ((m:ℝ)+1)*roundPoint m p i := by
  change (⌊((m:ℝ)+1)*p i⌋ : ℤ) = ((m:ℝ)+1)*roundCoord m (p i)
  unfold roundCoord
  field_simp

private theorem orientations_scale (m : ℕ) (a b c : E2) :
    orient (intPoint m a) (intPoint m b) (intPoint m c) =
      ((m:ℝ)+1)^2 * orient (roundPoint m a) (roundPoint m b) (roundPoint m c) := by
  unfold orient
  simp only [intPoint_apply]
  ring

private theorem orientation_tendsto (a b c : E2) :
    Tendsto (fun m => orient (roundPoint m a) (roundPoint m b) (roundPoint m c))
      atTop (𝓝 (orient a b c)) := by
  have ha (i : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt.tendsto.comp
    (roundPoint_tendsto a)
  have hb (i : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt.tendsto.comp
    (roundPoint_tendsto b)
  have hc (i : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt.tendsto.comp
    (roundPoint_tendsto c)
  exact (((hb 0).sub (ha 0)).mul ((hc 1).sub (ha 1))).sub
    (((hb 1).sub (ha 1)).mul ((hc 0).sub (ha 0)))

theorem integer_embedding (S : Finset E2) :
    ∃ g : S → E2, Function.Injective g ∧ (∀ p i, ∃ z : ℤ, g p i=z) ∧
      ∀ a b c : S, orient a b c ≠ 0 →
        SameSign (orient a b c) (orient (g a) (g b) (g c)) := by
  have hpair : ∀ᶠ m : ℕ in atTop, ∀ a b : S, a≠b → roundPoint m a ≠ roundPoint m b := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases h : a=b
    · simp [h]
    have hpos : 0<dist (a:E2) b := dist_pos.mpr (fun e => h (Subtype.ext e))
    have hlim := (roundPoint_tendsto (a:E2)).dist (roundPoint_tendsto (b:E2))
    filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with m hm
    exact fun _ => dist_pos.mp hm
  have hsign : ∀ᶠ m : ℕ in atTop, ∀ a b c : S, orient a b c ≠ 0 →
      SameSign (orient a b c) (orient (intPoint m a) (intPoint m b) (intPoint m c)) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro c
    rcases lt_trichotomy (orient a b c) 0 with h | h | h
    · filter_upwards [(orientation_tendsto a b c).eventually (gt_mem_nhds h)] with m hm
      intro _
      have hn : ((m:ℝ)+1)^2>0 := by positivity
      have hv : orient (intPoint m a) (intPoint m b) (intPoint m c)<0 := by
        rw [orientations_scale]
        exact mul_neg_of_pos_of_neg hn hm
      exact ⟨iff_of_false (not_lt.mpr h.le) (not_lt.mpr hv.le),iff_of_true h hv⟩
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · filter_upwards [(orientation_tendsto a b c).eventually (lt_mem_nhds h)] with m hm
      intro _
      have hn : ((m:ℝ)+1)^2>0 := by positivity
      have hv : 0<orient (intPoint m a) (intPoint m b) (intPoint m c) := by
        rw [orientations_scale]
        exact mul_pos hn hm
      exact ⟨iff_of_true h hv,iff_of_false (not_lt.mpr h.le) (not_lt.mpr hv.le)⟩
  obtain ⟨m,hp,hs⟩ := (hpair.and hsign).exists
  refine ⟨fun p => intPoint m p,?_,fun p i => ⟨⌊((m:ℝ)+1)*(p:E2) i⌋,rfl⟩,hs⟩
  intro a b hab
  by_contra hn
  apply hp a b hn
  ext i
  have eq := congrArg (fun p : E2 => p i) hab
  rw [intPoint_apply,intPoint_apply] at eq
  exact mul_left_cancel₀ (by positivity : (m:ℝ)+1≠0) eq


end LatticeOrderType

/-! Transfer the four-point convexity predicate along a lattice realization. -/

namespace LatticeOrderType

open Finset Set
open OMA.S_opg_erdos_szekeres_conjecture

private theorem image_erase_of_injOn (U : Finset E2) (f : E2 → E2)
    (h : Set.InjOn f U) {z : E2} (hz : z∈U) :
    (U.erase z).image f = (U.image f).erase (f z) := by
  ext p
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨a,⟨haz,ha⟩,rfl⟩
    exact ⟨fun hf => haz (h ha hz hf),a,ha,rfl⟩
  · rintro ⟨hp,a,ha,rfl⟩
    exact ⟨a,⟨fun he => hp (congrArg f he),ha⟩,rfl⟩

private theorem transfer_quad (U : Finset E2) (f : E2 → E2)
    (hcard : U.card=4) (hC : InConvexPosition U) (hInj : Set.InjOn f U)
    (hGP : IsGeneralPosition (U.image f))
    (hS : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, orient (f a) (f b) (f c) ≠ 0 →
      SameSign (orient (f a) (f b) (f c)) (orient a b c)) :
    InConvexPosition (U.image f) := by
  intro p hp hin
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
  rw [← image_erase_of_injOn U f hInj hz] at hin
  obtain ⟨a,b,c,hab,hac,hbc,hU⟩ := Finset.card_eq_three.mp
    (show (U.erase z).card=3 by rw [Finset.card_erase_of_mem hz,hcard])
  rw [hU] at hin
  simp only [Finset.image_insert, Finset.image_singleton,Finset.coe_insert,Finset.coe_singleton] at hin
  have ha : a ∈ U.erase z := by rw [hU]; simp
  have hb : b ∈ U.erase z := by rw [hU]; simp
  have hc : c ∈ U.erase z := by rw [hU]; simp
  have haU := (Finset.mem_erase.mp ha).2
  have hbU := (Finset.mem_erase.mp hb).2
  have hcU := (Finset.mem_erase.mp hc).2
  have haz := (Finset.mem_erase.mp ha).1
  have hbz := (Finset.mem_erase.mp hb).1
  have hcz := (Finset.mem_erase.mp hc).1
  have orient_ne {a b c : E2} (ha : a∈U) (hb : b∈U) (hc : c∈U)
      (hab : a≠b) (hbc : b≠c) (hac : a≠c) : orient (f a) (f b) (f c) ≠ 0 := by
    have hab' : f a≠f b := fun e => hab (hInj ha hb e)
    have hbc' : f b≠f c := fun e => hbc (hInj hb hc e)
    have hac' : f a≠f c := fun e => hac (hInj ha hc e)
    intro h
    exact hGP _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) _
      (Finset.mem_image_of_mem _ hc) hab' hbc' hac' (collinear_of_orient_zero hab' h)
  have hD := orient_ne haU hbU hcU hab hbc hac
  have hDsig := hS a haU b hbU c hcU hD
  have hD' : orient a b c ≠ 0 := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact (hDsig.2.mp h).ne
    · exact (hDsig.1.mp h).ne'
  have hleft := hS b hbU c hcU z hz (orient_ne hbU hcU hz hbc hcz hbz)
  have hmid := hS c hcU a haU z hz (orient_ne hcU haU hz hac.symm haz hcz)
  have hright := hS a haU b hbU z hz (orient_ne haU hbU hz hab hbz haz)
  have ht := (triangle_test hD).mp hin
  have hout := (triangle_test hD').mpr
    ⟨(product_nonneg_iff hDsig hleft).mp ht.1,
     (product_nonneg_iff hDsig hmid).mp ht.2.1,
     (product_nonneg_iff hDsig hright).mp ht.2.2⟩
  apply hC z hz
  simpa [hU] using hout

/-- Integer rounding preserves general position, cardinality, and the convexity
of every four-point subset under the inverse labeling. -/
theorem integer_realization (S : Finset E2) (hS : IsGeneralPosition S) :
    ∃ Z : Finset E2, Z.card = S.card ∧ IsGeneralPosition Z ∧
      (∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) ∧
      ∃ f : E2 → E2, Set.InjOn f Z ∧ (∀ z ∈ Z, f z ∈ S) ∧
        ∀ U ⊆ Z, U.card = 4 → InConvexPosition U → InConvexPosition (U.image f) := by
  classical
  obtain ⟨g,hg,hInt,hSign⟩ := integer_embedding S
  let Z := Finset.univ.image g
  let f : E2 → E2 := fun z =>
    if h : ∃ p : S, g p=z then ((Classical.choose h : S) : E2) else z
  have hf (p : S) : f (g p) = p := by
    let h : ∃ q : S, g q=g p := ⟨p,rfl⟩
    unfold f
    rw [dif_pos h]
    exact congrArg Subtype.val (hg (Classical.choose_spec h))
  have hCard : Z.card = S.card := by
    rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_coe]
  have hF : Set.InjOn f Z := by
    intro a ha b hb hh
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hf,hf] at hh
    exact congrArg g (Subtype.ext hh)
  have hMaps : ∀ z∈Z, f z∈S := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    rw [hf]
    exact p.property
  have hNZ {a b c : S} (ab : g a≠g b) (bc : g b≠g c) (ac : g a≠g c) :
      orient (a:E2) b c ≠ 0 := by
    have hab : (a:E2) ≠ b := fun h => ab (congrArg g (Subtype.ext h))
    have hbc : (b:E2) ≠ c := fun h => bc (congrArg g (Subtype.ext h))
    have hac : (a:E2) ≠ c := fun h => ac (congrArg g (Subtype.ext h))
    exact fun h => hS a a.property b b.property c c.property hab hbc hac
      (collinear_of_orient_zero hab h)
  have hZ : IsGeneralPosition Z := by
    intro a ha b hb c hc ab bc ac hcol
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hc
    have hn := hNZ ab bc ac
    have hs := hSign p q r hn
    have h0 := orient_zero_of_collinear hcol
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hl := hs.2.mp hn
      rw [h0] at hl
      exact (lt_irrefl _ hl)
    · have hl := hs.1.mp hn
      rw [h0] at hl
      exact (lt_irrefl _ hl)
  refine ⟨Z,hCard,hZ,?_,f,hF,hMaps,?_⟩
  · intro z hz i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact hInt p i
  · intro U hU hc uh
    have hUi : Set.InjOn f U := fun _ ha _ hb e => hF (hU ha) (hU hb) e
    have hUg : IsGeneralPosition (U.image f) := by
      intro a ha b hb c hc hab hbc hac
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
      exact hS _ (hMaps _ (hU hp)) _ (hMaps _ (hU hq)) _ (hMaps _ (hU hr)) hab hbc hac
    apply transfer_quad U f hc uh hUi hUg
    intro a ha b hb c hc hn
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (hU ha)
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (hU hb)
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp (hU hc)
    rw [hf,hf,hf] at hn ⊢
    exact hSign p q r hn


end LatticeOrderType

/-! The planar four-point criterion and the three-point base case are
adapted from Oceanswave's earlier lattice reduction, commit 2adebb46ac8f. -/

namespace OMA.R_opg_erdos_szekeres_conjecture_R3

open OMA.S_opg_erdos_szekeres_conjecture
open LatticeOrderType

theorem convex_of_four (S : Finset (EuclideanSpace ℝ (Fin 2))) (card : 4 ≤ S.card)
    (allFour : ∀ U ⊆ S, U.card = 4 →
      ∀ p ∈ U, p ∉ convexHull ℝ ((↑(U.erase p)) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ p ∈ S, p ∉ convexHull ℝ ((↑(S.erase p)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro p hp inside
  rw [convexHull_eq_union] at inside
  simp only [Set.mem_iUnion,exists_prop] at inside
  obtain ⟨A,hA,ind,mem⟩ := inside
  have sub : A ⊆ S.erase p := hA
  have dim := ind.card_le_finrank_succ
  have ambient := (vectorSpan ℝ (Set.range ((↑) : A → EuclideanSpace ℝ (Fin 2)))).finrank_le
  have small : A.card ≤ 3 := by
    simpa using (dim.trans (Nat.succ_le_succ ambient))
  obtain ⟨B,hAB,hBS,hB⟩ := Finset.exists_subsuperset_card_eq sub small
    (show 3 ≤ (S.erase p).card by rw [Finset.card_erase_of_mem hp]; omega)
  have np : p ∉ B := fun hb ↦ Finset.notMem_erase p S (hBS hb)
  let U := insert p B
  have hU : U ⊆ S := Finset.insert_subset hp (hBS.trans (Finset.erase_subset _ _))
  have eq : U.erase p = B := Finset.erase_insert np
  have outside := allFour U hU (by simp [U,np,hB]) p (by simp [U])
  rw [eq] at outside
  have subAB : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B : Set (EuclideanSpace ℝ (Fin 2))) := hAB
  exact outside ((convexHull_mono (𝕜 := ℝ) subAB) mem)

theorem triangle (S : Finset (EuclideanSpace ℝ (Fin 2))) (gp : IsGeneralPosition S)
    (card : 3 ≤ S.card) : ∃ T ⊆ S, T.card = 3 ∧ InConvexPosition T := by
  classical
  obtain ⟨T,sub,hT⟩ := Finset.exists_subset_card_eq card
  refine ⟨T,sub,hT,?_⟩
  intro p hp inside
  obtain ⟨a,b,ab,pair⟩ := Finset.card_eq_two.mp (show (T.erase p).card = 2 by
    rw [Finset.card_erase_of_mem hp,hT])
  have ha : a ∈ T.erase p := by rw [pair]; simp
  have hb : b ∈ T.erase p := by rw [pair]; simp
  have gp' := gp p (sub hp) a (sub (Finset.mem_of_mem_erase ha)) b
    (sub (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase ha).symm ab (Finset.ne_of_mem_erase hb).symm
  rw [pair] at inside
  apply gp'
  apply collinear_insert_of_mem_affineSpan_pair
  apply convexHull_subset_affineSpan
  simpa using inside


/-- The finite lattice cases at the exact Erdős–Szekeres threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 6 → ∀ Z : Finset E2, IsGeneralPosition Z →
    (∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k) → Z.card = 2^(n-2)+1 →
    ∃ J ⊆ Z, J.card = n ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U

/-- The remaining lattice case at the exact Erdős–Szekeres threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ Z : Finset E2, IsGeneralPosition Z →
    (∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k) → Z.card = 2^(n-2)+1 →
    ∃ J ⊆ Z, J.card = n ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U

theorem main : H1 → H2 → type_of% @OMA.S_opg_erdos_szekeres_conjecture.main := by
  classical
  intro small large n hn S gp size
  by_cases htri : n=3
  · subst n
    exact triangle S gp (by simpa using size)
  have hn4 : 4≤n := by omega
  obtain ⟨S',hsub,hcard⟩ := Finset.exists_subset_card_eq size
  have gp' : IsGeneralPosition S' :=
    fun a ha b hb c hc => gp a (hsub ha) b (hsub hb) c (hsub hc)
  obtain ⟨Z,hZ,hg,hInt,f,hInj,hMap,hTransfer⟩ := integer_realization S' gp'
  have hZ' : Z.card=2^(n-2)+1 := hZ.trans hcard
  have hClique : ∃ J ⊆ Z, J.card = n ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U := by
    by_cases h6 : n≤6
    · exact small n hn4 h6 Z hg hInt hZ'
    · exact large n (by omega) Z hg hInt hZ'
  obtain ⟨J,hJ,hJn,hAll⟩ := hClique
  have injJ : Set.InjOn f J := hInj.mono hJ
  have count : (J.image f).card=n := (Finset.card_image_of_injOn injJ).trans hJn
  refine ⟨J.image f,?_,count,convex_of_four _ (by omega) ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact hsub (hMap z (hJ hz))
  intro U hU h4
  obtain ⟨K,hK,rfl⟩ := Finset.subset_image_iff.mp hU
  have cardK : K.card=4 := (Finset.card_image_of_injOn (injJ.mono hK)).symm.trans h4
  exact hTransfer K (hK.trans hJ) cardK (hAll K hK cardK)


end OMA.R_opg_erdos_szekeres_conjecture_R3
