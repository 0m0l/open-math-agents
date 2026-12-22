import OMAStatements.S_mo_194603

open MvPolynomial Filter
open scoped Topology
open OMA.S_mo_194603 OMA.S_mo_194603.WhitneyAlgebra OMA.S_mo_194603.WhitneyGeometry
  OMA.S_mo_194603.WhitneyCounterexample

namespace OMA.X_mo_194603


theorem relprime : IsRelPrime ((X 1 : MvPolynomial (Fin 2) ℂ)^3) (X 0 ^ 2 * X 1 + X 0 ^ 4) := by
  intro d h1 h2
  have hp : Prime (X 1 : MvPolynomial (Fin 2) ℂ) := MvPolynomial.X_prime
  obtain ⟨i, hi, hd⟩ := (dvd_prime_pow hp 3).1 h1
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa using hd
  · exfalso
    have h3 : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ X 0 ^ 2 * X 1 + X 0 ^ 4 :=
      (dvd_pow_self _ hpos.ne').trans (hd.symm.dvd.trans h2)
    have h4 : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ X 0 ^ 4 := (dvd_add_right (dvd_mul_left _ _)).1 h3
    obtain ⟨c, hc⟩ := h4
    have := congrArg (eval ![(1:ℂ), 0]) hc
    simp at this

theorem irr : Irreducible original := by
  let e : Ambient ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ) :=
    (renameEquiv ℂ (finRotate 3)).trans (finSuccEquiv ℂ 2)
  have e1 : finSuccEquiv ℂ 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have e2 : finSuccEquiv ℂ 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have e0 : finSuccEquiv ℂ 2 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have he : e original =
      Polynomial.C (X 1 ^ 3) * Polynomial.X + Polynomial.C (X 0 ^ 2 * X 1 + X 0 ^ 4) := by
    simp only [e, original, x, z, t, AlgEquiv.trans_apply, map_add, map_mul, map_pow,
      renameEquiv_apply, rename_X, r0, r1, r2, e0, e1, e2]
    ring
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  show Irreducible (e original)
  rw [he]; exact Polynomial.irreducible_C_mul_X_add_C (by simp) relprime

theorem c2 (p : Point) : MvPolynomial.eval (coordinates p) original = equation p := by
  simp [coordinates, original, equation, x, z, t]

theorem c7 (p : Point) :
    MvPolynomial.eval ![p.1, p.2.1 + 6 * p.1 ^ 2, p.2.2] shifted = equation p := by
  simp [shifted, equation, x, z, t]
  ring

theorem c8 (q : Ambient) (u s : ℂ) :
    MvPolynomial.eval ![u, s] (onContact q) = MvPolynomial.eval ![u, 0, s] q := by
  have : (eval ![u,s]).comp (onContact : Ambient →+* Contact) = eval ![u,0,s] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [onContact]
    · intro i; fin_cases i <;> simp [onContact, a, b]
  exact RingHom.congr_fun this q


theorem Cn {σ : Type} (n : ℕ) [n.AtLeastTwo] :
    (C (ofNat(n) : ℂ) : MvPolynomial σ ℂ) = ofNat(n) := map_ofNat C n
theorem pdn {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial σ ℂ) = 0 := by
  rw [← Cn]; exact pderiv_C
theorem bn {σ τ : Type} (f : σ → MvPolynomial τ ℂ) (n : ℕ) [n.AtLeastTwo] :
    bind₁ f (ofNat(n) : MvPolynomial σ ℂ) = ofNat(n) := map_ofNat (bind₁ f) n
theorem evn {σ : Type} (f : σ → ℂ) (n : ℕ) [n.AtLeastTwo] :
    eval f (ofNat(n) : MvPolynomial σ ℂ) = ofNat(n) := map_ofNat (eval f) n

/-! ### the coefficient ideal -/

theorem h0 : onContact shifted = a ^ 4 * (-5 - 216 * b * a ^ 2) := by
  simp [shifted, onContact, x, z, t, a, b, bn, Cn]
  ring

theorem h11 : onContact (pderiv 1 shifted) = a ^ 2 * openFactor := by
  simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X, openFactor]
  ring

theorem h1 (i : Fin 3) : ∃ c, onContact (pderiv i shifted) = a ^ 2 * c := by
  fin_cases i
  · exact ⟨a * (-20 - 1296 * b * a ^ 2), by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨_, h11⟩
  · exact ⟨-216 * a ^ 4, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩

theorem h201 : onContact (pderiv 0 (pderiv 1 shifted)) = a * (2 + 432 * b * a ^ 2) := by
  simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
  ring

theorem h2 (ij : Fin 3 × Fin 3) :
    ∃ c, onContact (pderiv ij.1 (pderiv ij.2 shifted)) = a * c := by
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j
  · exact ⟨-60 * a - 6480 * b * a ^ 3, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨_, h201⟩
  · exact ⟨-1296 * a ^ 4, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨2 + 432 * b * a ^ 2, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨-36 * b * a, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨108 * a ^ 3, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨-1296 * a ^ 4, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨108 * a ^ 3, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]
      ring⟩
  · exact ⟨0, by
      simp [shifted, onContact, x, z, t, a, b, bn, Cn, pdn, pderiv_X]⟩

theorem D0le : derivatives₀ ≤ Ideal.span {localX ^ 4} := by
  rw [derivatives₀, Ideal.span_le]
  rintro _ rfl
  refine Ideal.mem_span_singleton.2 ⟨loc (-5 - 216 * b * a ^ 2), ?_⟩
  rw [r, h0, localX, map_mul, map_pow]

theorem D1eq : derivatives₁ = Ideal.span {localX ^ 2} := by
  apply le_antisymm
  · rw [derivatives₁]
    refine sup_le (D0le.trans ?_) ?_
    · exact Ideal.span_singleton_le_span_singleton.2 ⟨localX ^ 2, by ring⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := h1 i
      refine Ideal.mem_span_singleton.2 ⟨loc c, ?_⟩
      show r _ = _
      rw [r, hc, localX, map_mul, map_pow]
  · rw [Ideal.span_le]
    rintro _ rfl
    have hu : IsUnit (loc openFactor) := IsLocalization.Away.algebraMap_isUnit openFactor
    have hm : r (pderiv 1 shifted) ∈ derivatives₁ :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
    have e : r (pderiv 1 shifted) = localX ^ 2 * loc openFactor := by
      rw [r, h11, localX, map_mul, map_pow]
    rw [e] at hm
    exact (Ideal.mul_unit_mem_iff_mem _ hu).1 hm

theorem D2eq : derivatives₂ = Ideal.span {localX} := by
  apply le_antisymm
  · rw [derivatives₂, D1eq]
    refine sup_le ?_ ?_
    · exact Ideal.span_singleton_le_span_singleton.2 ⟨localX, by ring⟩
    · rw [Ideal.span_le]
      rintro _ ⟨ij, rfl⟩
      obtain ⟨c, hc⟩ := h2 ij
      refine Ideal.mem_span_singleton.2 ⟨loc c, ?_⟩
      show r _ = _
      rw [r, hc, localX, map_mul]
  · rw [Ideal.span_le]
    rintro _ rfl
    have hm : r (pderiv 0 (pderiv 1 shifted)) ∈ derivatives₂ :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨(0, 1), rfl⟩)
    have hm2 : localX ^ 2 ∈ derivatives₂ := by
      rw [derivatives₂, D1eq]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    have hu : IsUnit (loc (C 2)) :=
      (((IsUnit.mk0 (2 : ℂ) two_ne_zero).map (C : ℂ →+* Contact))).map loc
    have e : localX * loc (C 2) =
        r (pderiv 0 (pderiv 1 shifted)) - loc (432 * b * a) * localX ^ 2 := by
      rw [r, h201, localX, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
      congr 1
      rw [Cn]
      ring
    refine (Ideal.mul_unit_mem_iff_mem _ hu).1 ?_
    rw [e]
    exact Ideal.sub_mem _ hm (Ideal.mul_mem_left _ _ hm2)

theorem coeffEq : coefficientIdeal = Ideal.span {loc (a ^ 6)} := by
  have e6 : loc (a ^ 6) = localX ^ 6 := by rw [localX, map_pow]
  rw [coefficientIdeal, D1eq, D2eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow, e6,
    ← pow_mul]
  apply le_antisymm
  · refine sup_le (sup_le ?_ le_rfl) le_rfl
    refine (Ideal.pow_right_mono D0le 2).trans ?_
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_le_span_singleton.2 ⟨localX ^ 2, by ring⟩
  · exact le_sup_right

theorem c9 (s : ℂ) : Ideal.map (restrictionToGerm s) coefficientIdeal =
      Ideal.span {algebraMap Contact (Germ s) (a ^ 6)} := by
  rw [coeffEq, Ideal.map_span, Set.image_singleton]
  congr 2
  exact IsLocalization.Away.lift_eq _ _ _

/-! ### jets of a^6 -/

theorem jet_dvd : ∀ (l : List (Fin 2)) (k : ℕ), l.length + k = 6 → a ^ k ∣ jet l (a ^ 6)
  | [], k, h => by
    simp at h; subst h; simp [jet]
  | i :: rest, k, h => by
    obtain ⟨c, hc⟩ := jet_dvd rest (k + 1) (by simp at h; omega)
    show a ^ k ∣ pderiv i (jet rest (a ^ 6))
    refine ⟨a * pderiv i c + c * ((k + 1 : ℕ) * pderiv i a), ?_⟩
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring

theorem jet_a_dvd (l : List (Fin 2)) (hl : l.length < 6) : a ∣ jet l (a ^ 6) :=
  (dvd_pow_self a (n := 6 - l.length) (by omega)).trans (jet_dvd l _ (by omega))

theorem c11 : terminalIdeal = ⊥ := by
  rw [terminalIdeal, Ideal.span_eq_bot]
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  obtain ⟨c, hc⟩ := jet_a_dvd l hl
  show terminalRestriction (jet l (a ^ 6)) = 0
  rw [hc, map_mul]
  simp [terminalRestriction, a]

theorem c10' : jet (List.replicate 6 (0 : Fin 2)) (a ^ 6) = 720 := by
  simp [jet, List.replicate, a, pderiv_X, pdn]
  ring

theorem order_a6 (s : ℂ) : orderAt ![0, s] (a ^ 6) 6 := by
  refine ⟨fun l hl => ?_, List.replicate 6 0, by simp, ?_⟩
  · obtain ⟨c, hc⟩ := jet_a_dvd l hl
    rw [hc]; simp [a]
  · rw [c10', evn]; norm_num

theorem orderAt_unique {ι : Type} {u : ι → ℂ} {f : MvPolynomial ι ℂ} {k k' : ℕ}
    (h : orderAt u f k) (h' : orderAt u f k') : k = k' := by
  obtain ⟨h1, l, hl, hne⟩ := h
  obtain ⟨h1', l', hl', hne'⟩ := h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd (h1' l (hl ▸ hlt)) hne
  · exact heq
  · exact absurd (h1 l' (hl' ▸ hgt)) hne'

/-! ### orders of the hypersurface -/

theorem eq_axis (p : Point) (hp : p ∈ axis) : equation p = 0 := by
  obtain ⟨h1, h2⟩ := hp
  simp [equation, h1, h2]

theorem order3 (p : Point) (hp : p ∈ axis) : orderAt (coordinates p) original 3 := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨fun l hl => ?_, [0, 0, 1], rfl, ?_⟩
  · match l, hl with
    | [], _ => simp [jet, original, x, z, t, coordinates, h1, h2]
    | [i], _ =>
      fin_cases i <;>
        simp [jet, original, x, z, t, coordinates, h1, h2, pderiv_X, pdn, evn]
    | [i, j], _ =>
      fin_cases i <;> fin_cases j <;>
        simp [jet, original, x, z, t, coordinates, h1, h2, pderiv_X, pdn, evn]
    | _ :: _ :: _ :: _, h => simp at h; omega
  · simp [jet, original, x, z, t, coordinates, h1, h2, pderiv_X, pdn, evn]

theorem order1 (p : Point) (he : equation p = 0) (hp : p ∉ axis) :
    orderAt (coordinates p) original 1 := by
  refine ⟨fun l hl => ?_, ?_⟩
  · match l, hl with
    | [], _ =>
      show eval (coordinates p) original = 0
      rw [← he]; simp [coordinates, original, equation, x, z, t]
    | _ :: _, h => simp at h
  · by_cases hz : p.2.1 = 0
    · have hx : p.1 ≠ 0 := fun h => hp ⟨h, hz⟩
      refine ⟨[1], rfl, ?_⟩
      simp [jet, original, x, z, t, coordinates, hz, pderiv_X, pdn, evn, hx]
    · refine ⟨[2], rfl, ?_⟩
      simp [jet, original, x, z, t, coordinates, hz, pderiv_X, pdn, evn]

theorem smoothBot : smoothTerminal = ⊥ := by
  rw [smoothTerminal, Ideal.span_singleton_eq_bot, smoothRestriction,
    Ideal.Quotient.eq_zero_iff_mem, smoothOrderIdeal]
  exact Ideal.subset_span rfl

theorem res6 : residualValue 6 = [3, 0, 1, 0, ⊤] := by
  norm_num [residualValue]

theorem Y1 (p : Point) (he : equation p = 0) (hp : p ∉ axis) : yearZeroValue p regularValue :=
  Or.inl ⟨⟨he, order1 p he hp⟩, smoothBot, rfl⟩

theorem Y3 (p : Point) (hp : p ∈ axis) : yearZeroValue p [3, 0, 1, 0, ⊤] :=
  Or.inr ⟨⟨eq_axis p hp, order3 p hp⟩, c9 _, c11, 6, order_a6 _, res6.symm⟩

theorem U (p : Point) (v : Invariant) (h : yearZeroValue p v) :
    (p ∉ axis ∧ equation p = 0 ∧ v = regularValue) ∨ (p ∈ axis ∧ v = [3, 0, 1, 0, ⊤]) := by
  rcases h with ⟨⟨he, ho⟩, -, hv⟩ | ⟨⟨he, ho⟩, -, -, m, hm, hv⟩
  · refine Or.inl ⟨fun hp => ?_, he, hv⟩
    have := orderAt_unique ho (order3 p hp)
    omega
  · have hp : p ∈ axis := by
      by_contra hp
      have := orderAt_unique ho (order1 p he hp)
      omega
    refine Or.inr ⟨hp, ?_⟩
    have := orderAt_unique hm (order_a6 p.2.2)
    rw [hv, this, res6]

theorem regne : regularValue ≠ ([3, 0, 1, 0, ⊤] : Invariant) := by
  simp [regularValue]

theorem c12 (p : Point) (he : equation p = 0) : ∃! v : Invariant, yearZeroValue p v := by
  by_cases hp : p ∈ axis
  · refine ⟨_, Y3 p hp, fun v hv => ?_⟩
    rcases U p v hv with ⟨h, -, -⟩ | ⟨-, h⟩
    · exact absurd hp h
    · exact h
  · refine ⟨_, Y1 p he hp, fun v hv => ?_⟩
    rcases U p v hv with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hp

theorem c13 : {p | yearZeroValue p regularValue} = {p | equation p = 0 ∧ p ∉ axis} := by
  ext p
  constructor
  · intro h
    rcases U p _ h with ⟨h1, h2, -⟩ | ⟨-, h⟩
    · exact ⟨h2, h1⟩
    · exact absurd h regne
  · rintro ⟨h1, h2⟩
    exact Y1 p h1 h2

theorem c14 : {p | yearZeroValue p [3, 0, 1, 0, ⊤]} = axis := by
  ext p
  constructor
  · intro h
    rcases U p _ h with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd h.symm regne
    · exact h
  · exact Y3 p

theorem c3 : toNewCoordinates.comp fromNewCoordinates = AlgHom.id ℂ Ambient := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [toNewCoordinates, fromNewCoordinates, x, z, t, bn]

theorem c4 : fromNewCoordinates.comp toNewCoordinates = AlgHom.id ℂ Ambient := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [toNewCoordinates, fromNewCoordinates, x, z, t, bn]

theorem c5 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 original) = 2 * (z + 6 * x ^ 2) := by
  simp [original, x, z, t, pderiv_X, pdn]
  ring

theorem c6 : toNewCoordinates original = shifted := by
  simp [toNewCoordinates, original, shifted, x, z, t, bn, Cn]
  ring
theorem c10 : jet (List.replicate 5 (0 : Fin 2)) (a ^ 6) = 720 * a := by
  simp [jet, List.replicate, a, pderiv_X, pdn]
  ring


theorem tangent_third (c : ℂ) (hc : c ≠ 0) (v : Point)
    (hv : v ∈ curveTangent ((0 : ℂ), c, (0 : ℂ))) : v.2.2 = 0 := by
  obtain ⟨g, hg0, hgd, hev⟩ := hv
  have h1 : HasDerivAt (fun w => (g w).1) v.1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt 0 hgd
  have h23 : HasDerivAt (fun w => (g w).2) v.2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt 0 hgd
  have h2 : HasDerivAt (fun w => (g w).2.1) v.2.1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 h23
  have h3 : HasDerivAt (fun w => (g w).2.2) v.2.2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 h23
  have hd := (((h1.pow 2).mul h2).add (h3.mul (h2.pow 3))).add (h1.pow 4)
  have hz : HasDerivAt (fun w => equation (g w)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev
  have := hd.unique hz
  simpa [hg0, hc] using this

theorem c15 (e13 : {p | yearZeroValue p regularValue} = {p | equation p = 0 ∧ p ∉ axis})
    (e14 : {p | yearZeroValue p [3, 0, 1, 0, ⊤]} = axis) :
    ¬ WhitneyBAt {p | yearZeroValue p regularValue} {p | yearZeroValue p [3, 0, 1, 0, ⊤]} 0 := by
  rw [e13, e14]
  intro h
  let c : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hc0 : ∀ n, c n ≠ 0 := by
    intro n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Complex.ofReal_ne_zero.2 this.ne'
  have hct : Tendsto c atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    exact h0.comp tendsto_one_div_add_atTop_nhds_zero_nat
  let p : ℕ → Point := fun n => (0, c n, 0)
  let q : ℕ → Point := fun n => (0, 0, c n)
  have hp : Tendsto p atTop (𝓝 0) := by
    have : Tendsto p atTop (𝓝 ((0 : ℂ), (0 : ℂ), (0 : ℂ))) :=
      tendsto_const_nhds.prodMk_nhds (hct.prodMk_nhds tendsto_const_nhds)
    exact this
  have hq : Tendsto q atTop (𝓝 0) := by
    have : Tendsto q atTop (𝓝 ((0 : ℂ), (0 : ℂ), (0 : ℂ))) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hct)
    exact this
  have key := h p q (fun n => ⟨by simp [p, equation], fun hax => hc0 n hax.2⟩)
    (fun n => ⟨rfl, rfl⟩) (fun n hpq => hc0 n (congrArg (fun x => x.2.1) hpq)) hp hq
  have hge : ∀ n, 1 ≤ Metric.infDist (p n - q n) (curveTangent (p n)) / ‖p n - q n‖ := by
    intro n
    have hnorm : ‖p n - q n‖ = ‖c n‖ := by
      simp [p, q, Prod.norm_def]
    have hpos : 0 < ‖c n‖ := norm_pos_iff.2 (hc0 n)
    rw [hnorm, le_div_iff₀ hpos, one_mul]
    have hne : (curveTangent (p n)).Nonempty :=
      ⟨0, fun _ => p n, rfl, hasDerivAt_const _ _,
        Eventually.of_forall fun _ => by simp [p, equation]⟩
    rw [Metric.le_infDist hne]
    intro v hv
    have hv3 := tangent_third (c n) (hc0 n) v hv
    rw [dist_eq_norm]
    calc ‖c n‖ = ‖((p n - q n) - v).2.2‖ := by simp [p, q, hv3]
      _ ≤ ‖((p n - q n) - v).2‖ := norm_snd_le _
      _ ≤ ‖(p n - q n) - v‖ := norm_snd_le _
  have := ge_of_tendsto' key hge
  linarith


end OMA.X_mo_194603

theorem OMA.solution : type_of% @OMA.S_mo_194603.main :=
  ⟨OMA.X_mo_194603.irr, OMA.X_mo_194603.c2, OMA.X_mo_194603.c3, OMA.X_mo_194603.c4,
    OMA.X_mo_194603.c5, OMA.X_mo_194603.c6, OMA.X_mo_194603.c7, OMA.X_mo_194603.c8,
    OMA.X_mo_194603.c9, OMA.X_mo_194603.c10, OMA.X_mo_194603.c11, OMA.X_mo_194603.c12,
    OMA.X_mo_194603.c13, OMA.X_mo_194603.c14,
    OMA.X_mo_194603.c15 OMA.X_mo_194603.c13 OMA.X_mo_194603.c14⟩
