import OMAReductions.R_OeisA5258_conjecture_R2

/-! Two-sided prime sieve for the small-factor step of Apéry irreducibility. -/
-- Credit: @theopavlove

namespace OMA.R_OeisA5258_conjecture_R2_H2_R2

open Polynomial OeisA5258 OMA.R_OeisA5258_conjecture_R2

/-- A two-digit Lucas calculation. The second digit contributes
the q-th power of the linear Apéry polynomial, rooted at (q-1)/2.
The no-carry condition on doubling the low digit preserves degree. -/
def H1 : Prop :=
  ∀ n q : ℕ, q.Prime → 2 < q → q ≤ n → 2 * (n - q) < q →
    let F (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (m+1),
      C ((m.choose i ^ 2 * (m+i).choose i : ℕ) : ℤ) * X^i
    let φ := Int.castRingHom (ZMod q)
    let a : ℤ := ((q - 1) / 2 : ℕ)
    ((F n).map φ).natDegree = n ∧
      ∃ c : ZMod q, c ≠ 0 ∧ (F n).map φ =
        (X - C (φ a))^q * (C c * (F (n-q)).map φ)

/-- Two-sided finite-field sieve. A different prime q can exclude
each candidate d. Above n, allow good reduction or a drop exceeding d.
Below n, test only the polynomial of degree n-q after screening a
single integer value modulo q squared. The bound 4n keeps the search
finite and includes e.g. q=29 for n=8. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let F (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (m+1),
      C ((m.choose i ^ 2 * (m+i).choose i : ℕ) : ℤ) * X^i
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧
      ∀ d : ℕ, 0 < d → d ≤ p-n-1 →
        ∃ q : ℕ, q.Prime ∧ q ≤ 4*n ∧
          let φ := Int.castRingHom (ZMod q)
          let a : ℤ := ((q - 1) / 2 : ℕ)
          (n < q ∧ (2*n < q ∨ q + d ≤ 2*n) ∧
            ∀ u : (ZMod q)[X], u ∣ (F n).map φ → u.natDegree ≠ d) ∨
          (2 < q ∧ q ≤ n ∧ 2 * (n-q) < q ∧ d < q ∧
            ¬ (q : ℤ)^2 ∣ (F n).eval a ∧
            ∀ u : (ZMod q)[X], u ∣ (F (n-q)).map φ → u.natDegree ≠ d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/OeisA5258.conjecture.R2.H2.R1.lean#L263-L303 (via LTS Wiki)
theorem apery_mod_degree {n p : ℕ} {F : ℤ[X]} (hp : p.Prime) (hnp : n < p)
    (hpn : p ≤ 2 * n)
    (hcoeff : ∀ k, F.coeff k =
      if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0) :
    F.natDegree = n ∧
      (F.map (Int.castRingHom (ZMod p))).natDegree = p - n - 1 ∧
      F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  let Fp := F.map (Int.castRingHom (ZMod p))
  let m := p - n - 1
  have hm : m ≤ n := by dsimp [m]; omega
  have hnm : n + m < p := by dsimp [m]; omega
  have hdeg : F.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr
        (fun k hk => by rw [hcoeff, if_neg (Nat.not_le.mpr hk)])
    · rw [hcoeff, if_pos le_rfl]
      simp [Nat.choose_ne_zero (by omega : n ≤ n + n)]
  have hmod_le : Fp.natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change (F.map _).coeff k = 0
    rw [coeff_map, hcoeff]
    split_ifs with hkn
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have hdiv : p ∣ (n + k).choose k := hp.dvd_choose (hkn.trans_lt hnp)
        (by omega) (by dsimp [m] at hk; omega)
      exact_mod_cast dvd_mul_of_dvd_right hdiv (n.choose k ^ 2)
    · exact map_zero _
  have hmod_coeff : Fp.coeff m ≠ 0 := by
    change (F.map _).coeff m ≠ 0
    rw [coeff_map, hcoeff, if_pos hm]
    intro hz
    have hd : p ∣ n.choose m ^ 2 * (n + m).choose m := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hnchoose := hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hnp hm)
    have hnmchoose := hp.coprime_iff_not_dvd.mp
      (hp.coprime_choose_of_lt hnm (by omega : m ≤ n + m))
    rw [hp.dvd_mul, pow_two, hp.dvd_mul] at hd
    exact hd.elim (fun h => h.elim hnchoose hnchoose) hnmchoose
  exact ⟨hdeg, natDegree_eq_of_le_of_coeff_ne_zero hmod_le hmod_coeff,
    fun h => hmod_coeff (by change Fp = 0 at h; rw [h, coeff_zero])⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/OeisA5258.conjecture.R2.H2.R1.lean#L307-L341 (via LTS Wiki)
theorem exists_int_poly_dvd_of_rat_poly_dvd
    (F : ℤ[X]) (hF : F.coeff 0 = 1) (g : ℚ[X])
    (hd : g ∣ F.map (Int.castRingHom ℚ)) :
    ∃ h : ℤ[X], h ∣ F ∧ h.natDegree = g.natDegree ∧ h.coeff 0 = 1 ∧
      ∀ j : ℤ, h.eval j ∣ F.eval j := by
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨c, hc, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  change p.map (algebraMap ℤ ℚ) = c • g at hp
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hp
  have hc' : algebraMap ℤ ℚ c ≠ 0 :=
    fun he => (mem_nonZeroDivisors_iff_ne_zero.mp hc) ((IsFractionRing.injective ℤ ℚ) (by simpa using he))
  have hdeg : p.primPart.natDegree = g.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ), hp,
      natDegree_C_mul hc']
  have hpdiv : p.primPart ∣ F := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart p)).mpr
    apply (Polynomial.map_dvd _ (primPart_dvd p)).trans
    change p.map (algebraMap ℤ ℚ) ∣ F.map (Int.castRingHom ℚ)
    rw [hp]
    simpa only [one_mul] using
      mul_dvd_mul ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc')).dvd : C (algebraMap ℤ ℚ c) ∣ (1 : ℚ[X])) hd
  obtain ⟨q, hq⟩ := hpdiv
  have he : p.primPart.coeff 0 * q.coeff 0 = 1 := by
    simpa [← constantCoeff_apply, hq] using hF
  have hm : p.primPart.coeff 0 = 1 ∨ p.primPart.coeff 0 = -1 :=
    Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨q.coeff 0, he.symm⟩)
  have hex (h : ℤ[X]) (hdiv : h ∣ F) (hdg : h.natDegree = g.natDegree) (h0 : h.coeff 0 = 1) :
      ∃ h : ℤ[X], h ∣ F ∧ h.natDegree = g.natDegree ∧ h.coeff 0 = 1 ∧
        ∀ j : ℤ, h.eval j ∣ F.eval j := by
    refine ⟨h, hdiv, hdg, h0, fun j => ?_⟩
    obtain ⟨r, hr⟩ := hdiv
    exact ⟨r.eval j, by rw [hr, eval_mul]⟩
  rcases hm with hm | hm
  · exact hex p.primPart ⟨q, hq⟩ hdeg hm
  · exact hex (-p.primPart) ⟨-q, by simpa using hq⟩ (by simpa using hdeg) (by simp [hm])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/OeisA5258.conjecture.R2.H2.R1.lean#L348-L381 (via LTS Wiki)
theorem natDegree_map_factor_eq_of_drop {p m : ℕ} [Fact p.Prime] {f a b : ℤ[X]}
    (hf : f = a * b)
    (hne : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hle : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ m)
    (hlarge : m < b.natDegree)
    (hsq : ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff) :
    (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfac : f.map φ = a.map φ * b.map φ := by rw [hf, Polynomial.map_mul]
  have ha : a.map φ ≠ 0 := by
    intro haz
    apply hne
    rw [hfac, haz, zero_mul]
  have hb : b.map φ ≠ 0 := by
    intro hbz
    apply hne
    rw [hfac, hbz, mul_zero]
  have hb_le : (b.map φ).natDegree ≤ m := by
    calc
      (b.map φ).natDegree ≤ (a.map φ).natDegree + (b.map φ).natDegree := Nat.le_add_left _ _
      _ = (f.map φ).natDegree := by rw [hfac, natDegree_mul ha hb]
      _ ≤ m := hle
  have hb_lc : (p : ℤ) ∣ b.leadingCoeff := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    by_contra h
    have hdeg : (b.map φ).natDegree = b.natDegree := natDegree_map_eq_iff.mpr (Or.inl h)
    omega
  have ha_lc : φ a.leadingCoeff ≠ 0 := by
    intro haz
    have had := (ZMod.intCast_zmod_eq_zero_iff_dvd a.leadingCoeff p).mp haz
    apply hsq
    rw [hf, leadingCoeff_mul, pow_two]
    exact mul_dvd_mul had hb_lc
  exact natDegree_map_eq_iff.mpr (Or.inl ha_lc)

/-- A repeated linear block cannot split between factors when the
evaluation at its root vanishes modulo q but not modulo q squared.
A factor smaller than the block therefore misses it altogether. -/
lemma skip_block {q : ℕ} [Fact q.Prime] {f g h : ℤ[X]} (a : ℤ)
    (fac : f = g*h) (test : ¬ (q : ℤ)^2 ∣ f.eval a)
    (deg : g.natDegree < q) (gn : g.map (Int.castRingHom (ZMod q)) ≠ 0)
    {u : (ZMod q)[X]} {c : ZMod q} (hc : c ≠ 0)
    (block : f.map (Int.castRingHom (ZMod q)) =
      (X - C ((Int.castRingHom (ZMod q)) a))^q * (C c * u)) :
    g.map (Int.castRingHom (ZMod q)) ∣ u := by
  let φ := Int.castRingHom (ZMod q)
  let L : (ZMod q)[X] := X - C (φ a)
  have ir : Irreducible L := irreducible_X_sub_C _
  have lift (b : ℤ[X]) (hb : L ∣ b.map φ) : (q : ℤ) ∣ b.eval a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change φ (b.eval a) = 0
    rw [← eval_map_apply]
    exact dvd_iff_isRoot.mp hb
  have prod : f.map φ = g.map φ * h.map φ := by rw [fac, Polynomial.map_mul]
  have ch : L ∣ h.map φ := by
    rcases ir.isCoprime_or_dvd (h.map φ) with co|dv
    · have all : L^q ∣ g.map φ * h.map φ := prod ▸
        (show L^q ∣ f.map φ from ⟨_,block⟩)
      have le := natDegree_le_of_dvd (co.pow_left.dvd_of_dvd_mul_right all) gn
      rw [natDegree_pow, show L.natDegree = 1 from natDegree_X_sub_C _, mul_one] at le
      exact False.elim (deg.not_ge (le.trans natDegree_map_le))
    · exact dv
  have cg : IsCoprime L (g.map φ) := by
    rcases ir.isCoprime_or_dvd (g.map φ) with co|dv
    · exact co
    · exfalso
      apply test
      rw [fac,eval_mul,pow_two]
      exact mul_dvd_mul (lift g dv) (lift h ch)
  have all : g.map φ ∣ L^q * (C c * u) := by
    change g.map φ ∣ (X - C (φ a))^q * (C c * u)
    rw [← block, prod]
    exact dvd_mul_right _ _
  have rem : g.map φ ∣ C c * u := cg.symm.pow_right.dvd_of_dvd_mul_left all
  have unit : IsUnit (C c : (ZMod q)[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have du : C c * u ∣ (1 : (ZMod q)[X]) * u := mul_dvd_mul unit.dvd (dvd_refl u)
  rw [one_mul] at du
  exact rem.trans du

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R2.H2 := by
  intro lucas sieve n hn
  let F (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (m+1),
    C ((m.choose i ^ 2 * (m+i).choose i : ℕ) : ℤ) * X^i
  obtain ⟨p,hp,np,pn,cover⟩ := sieve n hn
  refine ⟨p,hp,np,pn,?_⟩
  intro G dv pos
  by_contra! small
  obtain ⟨q,hq,_,cases⟩ := cover G.natDegree pos small
  let : Fact q.Prime := ⟨hq⟩
  let φ := Int.castRingHom (ZMod q)
  have mapQ : (F n).map (Int.castRingHom ℚ) = aperyPoly n := by
    simp [F, aperyPoly, Polynomial.map_sum]
  have one : (F n).coeff 0 = 1 := by
    rw [show (F n).coeff 0 = _ from coeff_apery_int n 0]
    simp
  rw [← mapQ] at dv
  obtain ⟨g,⟨h,fac⟩,gd,go,_⟩ := exists_int_poly_dvd_of_rat_poly_dvd (F n) one G dv
  have gn : g.map φ ≠ 0 := by
    intro e
    have z := congrArg (fun u : (ZMod q)[X] => u.coeff 0) e
    simp [coeff_map,go] at z
  have top : (F n).natDegree = n :=
    (apery_mod_degree (F := F n) hp np pn (coeff_apery_int n)).1
  have lead : (F n).leadingCoeff = ((n+n).choose n : ℤ) := by
    rw [leadingCoeff, top, show (F n).coeff n = _ from coeff_apery_int n n]
    simp
  have fnz : F n ≠ 0 := fun e => by simp [e] at one
  have nz := mul_ne_zero_iff.mp (show g * h ≠ 0 by rwa [← fac])
  have sum : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul nz.1 nz.2, ← fac, top]
  have full (eq : ((F n).map φ).natDegree = n) :
      (g.map φ).natDegree = G.natDegree := by
    rw [fac,Polynomial.map_mul] at eq
    have le := natDegree_mul_le (p := g.map φ) (q := h.map φ)
    have gl : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
    have hl : (h.map φ).natDegree ≤ h.natDegree := natDegree_map_le
    omega
  rcases cases with ⟨nq,zone,no⟩ | ⟨odd,qn,low,lt,test,no⟩
  · apply no (g.map φ) (Polynomial.map_dvd φ ⟨h,fac⟩)
    rcases zone with big|drop
    · apply full
      refine Eq.trans (natDegree_map_eq_iff.mpr (Or.inl ?_)) top
      rw [lead]
      intro e
      have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp e
      have good := hq.coprime_iff_not_dvd.mp
        (hq.coprime_choose_of_lt (by omega : n+n < q) (by omega : n ≤ n+n))
      exact good (by exact_mod_cast bad)
    · obtain ⟨_,red,nzq⟩ := apery_mod_degree (F := F n) hq nq (by omega) (coeff_apery_int n)
      have hs : ¬ (q : ℤ)^2 ∣ (F n).leadingCoeff := by
        rw [lead]
        exact_mod_cast (central_choose_divisibility hq nq (by omega)).2
      exact (natDegree_map_factor_eq_of_drop fac nzq red.le (by omega) hs).trans gd
  · obtain ⟨eq,c,hc,block⟩ := lucas n q hq odd qn low
    refine no (g.map φ) ?_ (full eq)
    exact skip_block (((q-1)/2 : ℕ) : ℤ) fac test (by omega) gn hc block

end OMA.R_OeisA5258_conjecture_R2_H2_R2
