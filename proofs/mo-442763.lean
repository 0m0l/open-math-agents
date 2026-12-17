import OMAStatements.S_mo_442763

open OMA.S_mo_442763

namespace OMA.P_mo_442763

noncomputable section

lemma mat_ext {m n : Mat} (hl : m.lo = n.lo) (hh : m.hi = n.hi) : m = n := by
  cases m
  cases n
  cases hl
  cases hh
  rfl

lemma det_act (t : ℂˣ) (u : ℂ) (m : Mat) : det (act t u m) = (t : ℂ) ^ 2 * det m := by
  simp only [det, act]
  ring

lemma det_slice (i : Bool) (x : Bool → ℂ) (h : x i ≠ 0) (w : ℂˣ) :
    det (slice i x h w) = w := by
  cases i <;> simp [slice, det, h]

lemma row_nonzero (m : Mat) : ∃ i : Bool, m.lo i ≠ 0 := by
  by_contra! h
  exact m.nz (by rw [h false, h true]; ring)

lemma mat_eq_of_col {m n : Mat} (i : Bool) (hnz : m.lo i ≠ 0)
    (hl : m.lo = n.lo) (hd : det m = det n) (hh : m.hi i = n.hi i) : m = n := by
  apply mat_ext hl
  funext j
  cases i <;> cases j
  · exact hh
  · apply mul_right_cancel₀ hnz
    simp only [det, ← hl, ← hh] at hd
    linear_combination -hd
  · apply mul_right_cancel₀ hnz
    simp only [det, ← hl, ← hh] at hd
    linear_combination hd
  · exact hh

lemma shear_to_slice (m : Mat) (i : Bool) (h : m.lo i ≠ 0) (hd : det m = 1) :
    act 1 (-m.hi i / m.lo i) m = slice i m.lo h 1 := by
  have hl : (act 1 (-m.hi i / m.lo i) m).lo = m.lo := by
    funext j
    simp [act]
  refine mat_eq_of_col i (by rw [hl]; exact h) hl ?_ ?_
  · rw [det_act, det_slice, hd]
    simp
  · simp [act, slice, h]

def normalize (m : Mat) (i : Bool) (h : m.lo i ≠ 0) : ℂˣ × ℂ :=
  ((Units.mk0 (m.lo i) h)⁻¹, -m.hi i / m.lo i)

lemma normalize_spec (m : Mat) (i : Bool) (h : m.lo i ≠ 0) :
    act (normalize m i h).1 (normalize m i h).2 m = chartSection i (chartPoint i m h) := by
  have ht : ((normalize m i h).1 : ℂ) = (m.lo i)⁻¹ := rfl
  have hfirst : (act (normalize m i h).1 (normalize m i h).2 m).lo i = 1 := by
    change ((normalize m i h).1 : ℂ) * m.lo i = 1
    rw [ht, inv_mul_cancel₀ h]
  refine mat_eq_of_col i (by rw [hfirst]; exact one_ne_zero) ?_ ?_ ?_
  · funext j
    change ((normalize m i h).1 : ℂ) * m.lo j = if j = i then 1 else (chartPoint i m h).1
    rw [ht]
    cases i <;> cases j <;> simp [chartPoint, h, div_eq_mul_inv, mul_comm]
  · rw [det_act, ht]
    simp only [chartSection, det_slice, chartPoint, Units.val_mk0]
    simp [div_eq_mul_inv, inv_pow, mul_comm]
  · change ((normalize m i h).1 : ℂ) * (m.hi i + (-m.hi i / m.lo i) * m.lo i) =
      (chartSection i (chartPoint i m h)).hi i
    simp [chartSection, slice, h]

lemma normalize_unique (m : Mat) (i : Bool) (h : m.lo i ≠ 0) :
    ∃! g : ℂˣ × ℂ, act g.1 g.2 m = chartSection i (chartPoint i m h) := by
  refine ⟨normalize m i h, normalize_spec m i h, ?_⟩
  intro g hg
  have hm := hg.trans (normalize_spec m i h).symm
  apply Prod.ext
  · apply Units.ext
    apply mul_right_cancel₀ h
    exact congrArg (fun z : Mat => z.lo i) hm
  · have hz : (g.1 : ℂ) * (m.hi i + g.2 * m.lo i) = 0 := by
      simpa [act, chartSection, slice] using congrArg (fun z : Mat => z.hi i) hg
    have he := (mul_eq_zero.mp hz).resolve_left (Units.ne_zero _)
    apply (eq_div_iff h).2
    linear_combination he

lemma reg_coord (k : Fin 5) : coords k ∈ coordRing :=
  Algebra.subset_adjoin (Set.mem_range_self k)

lemma reg_lo (i : Bool) : (fun m : Mat => m.lo i) ∈ coordRing := by
  cases i
  · exact reg_coord 0
  · exact reg_coord 1

lemma reg_det_inv : (fun m : Mat => (det m)⁻¹) ∈ coordRing :=
  reg_coord 4

def minor (i j : Bool) : HInv :=
  ⟨fun m => m.lo i * m.lo j * (det m)⁻¹,
    coordRing.mul_mem (coordRing.mul_mem (reg_lo i) (reg_lo j)) reg_det_inv,
    by
      intro t ht u m
      change ((t : ℂ) * m.lo i) * ((t : ℂ) * m.lo j) * (det (act t u m))⁻¹ =
        m.lo i * m.lo j * (det m)⁻¹
      rw [det_act]
      have hd : det m ≠ 0 := m.nz
      have ht' := Units.ne_zero t
      field_simp⟩

def precomp {A B : Type} (s : B → A) : (A → ℂ) →ₐ[ℂ] (B → ℂ) where
  toFun f := f ∘ s
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma chart_coord_mem (k : Fin 3) : chartCoords k ∈ Chart :=
  Algebra.subset_adjoin (Set.mem_range_self k)

lemma chart_pull_coord (i : Bool) (k : Fin 5) :
    coords k ∘ chartSection i ∈ Chart := by
  cases i <;> fin_cases k
  · convert Chart.one_mem using 1
    funext z
    simp [coords, chartSection, slice]
  · convert chart_coord_mem 0 using 1
    funext z
    simp [coords, chartCoords, chartSection, slice]
  · convert Chart.zero_mem using 1
    funext z
    simp [coords, chartSection, slice]
  · convert Chart.neg_mem (chart_coord_mem 1) using 1
    funext z
    simp [coords, chartCoords, chartSection, slice]
  · convert chart_coord_mem 2 using 1
    funext z
    simp [coords, chartCoords, chartSection, det_slice]
  · convert chart_coord_mem 0 using 1
    funext z
    simp [coords, chartCoords, chartSection, slice]
  · convert Chart.one_mem using 1
    funext z
    simp [coords, chartSection, slice]
  · convert chart_coord_mem 1 using 1
    funext z
    simp [coords, chartCoords, chartSection, slice]
  · convert Chart.zero_mem using 1
    funext z
    simp [coords, chartSection, slice]
  · convert chart_coord_mem 2 using 1
    funext z
    simp [coords, chartCoords, chartSection, det_slice]

def chartRes (i : Bool) : HInv →ₐ[ℂ] Chart :=
  ((precomp (chartSection i)).comp HInv.val).codRestrict Chart (by
    intro f
    have h : coordRing ≤ Chart.comap (precomp (chartSection i)) := by
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      exact chart_pull_coord i k
    exact h f.property.1)

lemma chartRes_apply (i : Bool) (f : HInv) (z : ChartPoint) :
    (chartRes i f : ChartPoint → ℂ) z = (f : Mat → ℂ) (chartSection i z) := rfl

lemma chartRes_minor_diag (i : Bool) (z : ChartPoint) :
    (chartRes i (minor i i) : ChartPoint → ℂ) z = (z.2 : ℂ)⁻¹ := by
  rw [chartRes_apply]
  change ((chartSection i z).lo i) * ((chartSection i z).lo i) *
    (det (chartSection i z))⁻¹ = _
  rw [show det (chartSection i z) = (z.2 : ℂ) from det_slice _ _ _ _]
  simp [chartSection, slice]

lemma chartRes_minor_cross (i : Bool) (z : ChartPoint) :
    (chartRes i (minor i (!i)) : ChartPoint → ℂ) z = z.1 * (z.2 : ℂ)⁻¹ := by
  rw [chartRes_apply]
  change ((chartSection i z).lo i) * ((chartSection i z).lo (!i)) *
    (det (chartSection i z))⁻¹ = _
  rw [show det (chartSection i z) = (z.2 : ℂ) from det_slice _ _ _ _]
  cases i <;> simp [chartSection, slice]

lemma chartRes_unit (i : Bool) : IsUnit (chartRes i (minor i i)) := by
  apply IsUnit.of_mul_eq_one ⟨chartCoords 1, chart_coord_mem 1⟩
  apply Subtype.ext
  funext z
  change (chartRes i (minor i i) : ChartPoint → ℂ) z * (z.2 : ℂ) = 1
  rw [chartRes_minor_diag, inv_mul_cancel₀ (Units.ne_zero _)]

lemma chart_fraction (i : Bool) (x : Chart) :
    ∃ n : ℕ, ∃ a : HInv, x * chartRes i (minor i i) ^ n = chartRes i a := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      fin_cases k
      · use 1, minor i (!i)
        rw [pow_one]
        apply Subtype.ext
        funext z
        change z.1 * (chartRes i (minor i i) : ChartPoint → ℂ) z =
          (chartRes i (minor i (!i)) : ChartPoint → ℂ) z
        rw [chartRes_minor_diag, chartRes_minor_cross]
      · use 1, 1
        rw [pow_one, map_one]
        apply Subtype.ext
        funext z
        change (z.2 : ℂ) * (chartRes i (minor i i) : ChartPoint → ℂ) z = 1
        rw [chartRes_minor_diag, mul_inv_cancel₀ (Units.ne_zero _)]
      · use 0, minor i i
        rw [pow_zero, mul_one]
        apply Subtype.ext
        funext z
        exact (chartRes_minor_diag i z).symm
  | algebraMap c =>
      use 0, algebraMap ℂ HInv c
      rw [pow_zero, mul_one, AlgHom.commutes]
      rfl
  | add x y hx hy ihx ihy =>
      obtain ⟨n, a, ha⟩ := ihx
      obtain ⟨k, b, hb⟩ := ihy
      refine ⟨n + k, a * minor i i ^ k + b * minor i i ^ n, ?_⟩
      change ((⟨x,hx⟩ : Chart) + ⟨y,hy⟩) * _ = _
      simp only [pow_add, map_add, map_mul, map_pow, ← ha, ← hb]
      ring
  | mul x y hx hy ihx ihy =>
      obtain ⟨n, a, ha⟩ := ihx
      obtain ⟨k, b, hb⟩ := ihy
      refine ⟨n + k, a * b, ?_⟩
      change ((⟨x,hx⟩ : Chart) * ⟨y,hy⟩) * _ = _
      simp only [pow_add, map_mul, ← ha, ← hb]
      ring

lemma chart_localization (i : Bool) :
    (Submonoid.powers (minor i i)).IsLocalizationMap (chartRes i) := by
  constructor
  · rintro ⟨s, n, rfl⟩
    simpa only [map_pow] using (chartRes_unit i).pow n
  · intro x
    obtain ⟨n, a, ha⟩ := chart_fraction i x
    exact ⟨(a, ⟨minor i i ^ n, ⟨n, rfl⟩⟩), by simpa only [map_pow] using ha⟩
  · intro f g he
    refine ⟨⟨minor i i, ⟨1, pow_one _⟩⟩, ?_⟩
    apply Subtype.ext
    funext m
    change (m.lo i * m.lo i * (det m)⁻¹) * (f : Mat → ℂ) m =
      (m.lo i * m.lo i * (det m)⁻¹) * (g : Mat → ℂ) m
    by_cases hm : m.lo i = 0
    · simp [hm]
    · have hn := normalize_spec m i hm
      have hf := f.property.2 (normalize m i hm).1 (Set.mem_univ _) (normalize m i hm).2 m
      have hg := g.property.2 (normalize m i hm).1 (Set.mem_univ _) (normalize m i hm).2 m
      rw [hn] at hf hg
      have hfg := congrArg (fun z : Chart => (z : ChartPoint → ℂ) (chartPoint i m hm)) he
      change (chartRes i f : ChartPoint → ℂ) _ = (chartRes i g : ChartPoint → ℂ) _ at hfg
      rw [chartRes_apply, chartRes_apply, hf, hg] at hfg
      rw [hfg]

lemma open_quotient : OpenHomogeneousQuotient := by
  refine ⟨row_nonzero, fun i => ⟨minor i i, chartRes i, ?_, chartRes_apply i,
    chart_localization i, fun m h => normalize_unique m i h⟩⟩
  intro m
  change m.lo i * m.lo i * (det m)⁻¹ = _
  rw [pow_two, div_eq_mul_inv]


open MvPolynomial

abbrev RowPoly := MvPolynomial Bool ℂ

def sliceNumerator (i : Bool) (k : Fin 5) : RowPoly :=
  ![X i * X false, X i * X true, if i then 1 else 0, if i then 0 else -1, X i] k

lemma eval_sliceNumerator (i : Bool) (k : Fin 5) (x : Bool → ℂ) (hx : x i ≠ 0) :
    x i * coords k (slice i x hx 1) = MvPolynomial.eval x (sliceNumerator i k) := by
  cases i <;> fin_cases k <;>
    simp [sliceNumerator, coords, det, slice, div_eq_mul_inv, hx, mul_comm]

lemma clear_slice (i : Bool) (f : Mat → ℂ) (hf : f ∈ coordRing) :
    ∃ (n : ℕ) (p : RowPoly), ∀ (x : Bool → ℂ) (h : x i ≠ 0),
      x i ^ n * f (slice i x h 1) = MvPolynomial.eval x p := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact ⟨1, sliceNumerator i k, by simpa only [pow_one] using eval_sliceNumerator i k⟩
  | algebraMap c =>
      exact ⟨0, C c, by intro x h; simp⟩
  | add f g hf hg ihf ihg =>
      obtain ⟨n, p, hp⟩ := ihf
      obtain ⟨k, q, hq⟩ := ihg
      refine ⟨n + k, p * X i ^ k + q * X i ^ n, ?_⟩
      intro x h
      simp only [Pi.add_apply, pow_add, map_add, map_mul, map_pow, eval_X, ← hp x h, ← hq x h]
      ring
  | mul f g hf hg ihf ihg =>
      obtain ⟨n, p, hp⟩ := ihf
      obtain ⟨k, q, hq⟩ := ihg
      refine ⟨n + k, p * q, ?_⟩
      intro x h
      simp only [Pi.mul_apply, pow_add, map_mul, ← hp x h, ← hq x h]
      ring

lemma clear_inv (i : Bool) (f : UInv) :
    ∃ (n : ℕ) (p : RowPoly), ∀ (m : Mat), det m = 1 → m.lo i ≠ 0 →
      m.lo i ^ n * (f : Mat → ℂ) m = MvPolynomial.eval m.lo p := by
  obtain ⟨n, p, hp⟩ := clear_slice i f f.property.1
  refine ⟨n, p, ?_⟩
  intro m hd hi
  have hf := f.property.2 1 (Set.mem_singleton 1) (-m.hi i / m.lo i) m
  rw [shear_to_slice m i hi hd] at hf
  rw [← hf]
  exact hp m.lo hi

lemma row_poly_ext {p q : RowPoly}
    (h : ∀ x : Bool → ℂ, x false ≠ 0 → x true ≠ 0 →
      MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  apply MvPolynomial.funext_set (fun _ : Bool => ({0} : Set ℂ)ᶜ)
  · intro i
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
  · intro x hx
    exact h x (hx false trivial) (hx true trivial)

def Extends (f : UInv) (p : RowPoly) : Prop :=
  ∀ m : Mat, det m = 1 → (f : Mat → ℂ) m = MvPolynomial.eval m.lo p

lemma exists_extension (f : UInv) : ∃ p : RowPoly, Extends f p := by
  obtain ⟨n, p, hp⟩ := clear_inv false f
  obtain ⟨k, q, hq⟩ := clear_inv true f
  have hpq : X true ^ k * p = X false ^ n * q := by
    apply row_poly_ext
    intro x hx hy
    let m := slice false x hx 1
    have hm : det m = 1 := det_slice false x hx 1
    have hpm := hp m hm hx
    have hqm := hq m hm hy
    change x false ^ n * (f : Mat → ℂ) m = MvPolynomial.eval x p at hpm
    change x true ^ k * (f : Mat → ℂ) m = MvPolynomial.eval x q at hqm
    simp only [map_mul, map_pow, eval_X, ← hpm, ← hqm]
    ring
  have hnd : ¬ (X false : RowPoly) ∣ X true ^ k := by
    intro h
    have ht := (MvPolynomial.X_prime (i := false)).dvd_of_dvd_pow h
    have hbad : false = true := MvPolynomial.X_dvd_X.mp ht
    cases hbad
  obtain ⟨r, hr⟩ : X false ^ n ∣ p :=
    (MvPolynomial.X_prime (i := false)).pow_dvd_of_dvd_mul_left n hnd ⟨q, hpq⟩
  have hqr : q = X true ^ k * r := by
    apply mul_left_cancel₀ (pow_ne_zero n (MvPolynomial.X_ne_zero false))
    calc
      X false ^ n * q = X true ^ k * p := hpq.symm
      _ = X false ^ n * (X true ^ k * r) := by rw [hr]; ring
  refine ⟨r, ?_⟩
  intro m hm
  by_cases hx : m.lo false = 0
  · have hy : m.lo true ≠ 0 := by
      obtain ⟨j, hj⟩ := row_nonzero m
      cases j
      · contradiction
      · exact hj
    apply mul_left_cancel₀ (pow_ne_zero k hy)
    simpa only [hqr, map_mul, map_pow, eval_X] using hq m hm hy
  · apply mul_left_cancel₀ (pow_ne_zero n hx)
    simpa only [hr, map_mul, map_pow, eval_X] using hp m hm hx

lemma extension_unique {f : UInv} {p q : RowPoly} (hp : Extends f p) (hq : Extends f q) :
    p = q := by
  apply row_poly_ext
  intro x hx hy
  let m := slice false x hx 1
  have hm : det m = 1 := det_slice false x hx 1
  exact (hp m hm).symm.trans (hq m hm)

def extension (f : UInv) : RowPoly := (exists_extension f).choose

lemma extension_spec (f : UInv) : Extends f (extension f) := (exists_extension f).choose_spec

def extensionHom : UInv →ₐ[ℂ] RowPoly where
  toFun := extension
  map_one' := extension_unique (extension_spec 1) (by
    intro m hm
    simp)
  map_zero' := extension_unique (extension_spec 0) (by
    intro m hm
    simp)
  map_add' f g := extension_unique (extension_spec (f + g)) (by
    intro m hm
    change (f : Mat → ℂ) m + (g : Mat → ℂ) m = MvPolynomial.eval m.lo _
    rw [map_add, ← extension_spec f m hm, ← extension_spec g m hm])
  map_mul' f g := extension_unique (extension_spec (f * g)) (by
    intro m hm
    change (f : Mat → ℂ) m * (g : Mat → ℂ) m = MvPolynomial.eval m.lo _
    rw [map_mul, ← extension_spec f m hm, ← extension_spec g m hm])
  commutes' c := extension_unique (extension_spec (algebraMap ℂ UInv c)) (by
    intro m hm
    change c = MvPolynomial.eval m.lo (C c)
    simp)

def boundary : UInv →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (fun _ : Bool => (0 : ℂ))).comp extensionHom

lemma neg_preserves_coord (k : Fin 5) :
    (coords k ∘ act (-1 : ℂˣ) 0) ∈ coordRing := by
  by_cases hk : k = 4
  · subst k
    convert reg_det_inv using 1
    funext m
    simp [coords, det_act]
  · have he : coords k ∘ act (-1 : ℂˣ) 0 = -coords k := by
      funext m
      fin_cases k <;> simp_all [coords, act]
    rw [he]
    exact coordRing.neg_mem (reg_coord k)

lemma scale_commutes_shear (t : ℂˣ) (u : ℂ) (m : Mat) :
    act t 0 (act 1 u m) = act 1 u (act t 0 m) := by
  apply mat_ext <;> (funext i; simp [act] <;> ring)

def pullNeg (f : UInv) : UInv :=
  ⟨(f : Mat → ℂ) ∘ act (-1 : ℂˣ) 0,
    by
      have hh : coordRing ≤ coordRing.comap (precomp (act (-1 : ℂˣ) 0)) := by
        apply Algebra.adjoin_le
        rintro _ ⟨k, rfl⟩
        exact neg_preserves_coord k
      exact hh f.property.1,
    by
      intro t ht u m
      have ht' : t = 1 := ht
      subst t
      change (f : Mat → ℂ) (act (-1 : ℂˣ) 0 (act 1 u m)) =
        (f : Mat → ℂ) (act (-1 : ℂˣ) 0 m)
      rw [scale_commutes_shear]
      exact f.property.2 1 (Set.mem_singleton 1) u _⟩

def negateRow : RowPoly →ₐ[ℂ] RowPoly := MvPolynomial.aeval (fun i => -X i)

lemma eval_negateRow (x : Bool → ℂ) (p : RowPoly) :
    MvPolynomial.eval x (negateRow p) = MvPolynomial.eval (fun i => -x i) p := by
  have h : (MvPolynomial.aeval x).comp negateRow =
      MvPolynomial.aeval (fun i => -x i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [negateRow]
  exact DFunLike.congr_fun h p

lemma pullNeg_ext (f : UInv) :
    extension (pullNeg f) = negateRow (extension f) := by
  apply extension_unique (extension_spec (pullNeg f))
  intro m hm
  change (f : Mat → ℂ) (act (-1 : ℂˣ) 0 m) =
    MvPolynomial.eval m.lo (negateRow (extension f))
  rw [eval_negateRow, extension_spec f _ (by simp [det_act, hm])]
  have hlo : (act (-1 : ℂˣ) 0 m).lo = fun i => -m.lo i := by
    funext i
    simp [act]
  rw [hlo]

lemma boundary_fixed (f : UInv) : boundary (pullNeg f) = boundary f := by
  change MvPolynomial.eval (fun _ : Bool => (0 : ℂ)) (extension (pullNeg f)) =
    MvPolynomial.eval (fun _ : Bool => (0 : ℂ)) (extension f)
  rw [pullNeg_ext, eval_negateRow]
  simp

lemma neg_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have hc : (-1 : ℂ) = 1 := by
    simpa using congrArg (fun t : ℂˣ => (t : ℂ)) h
  norm_num at hc

end
end OMA.P_mo_442763

open OMA.P_mo_442763

theorem OMA.solution : type_of% @OMA.S_mo_442763.main := by
  refine ⟨open_quotient, -1, boundary, neg_ne_one, ?_⟩
  intro f
  exact ⟨pullNeg f, fun _ => rfl, boundary_fixed f⟩
