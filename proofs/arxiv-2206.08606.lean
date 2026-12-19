import OMAStatements.S_arxiv_2206_08606

namespace Arxiv220608606Stage1

open MvPolynomial AlternatingMap
open scoped BigOperators Matrix

/-! ### Part 1: Affine Jacobian radicality and Koszul exactness -/

section Affine

variable {ι : Type} [Fintype ι]

theorem exists_difference_quotients (u : ι → ℂ) (p : MvPolynomial ι ℂ) :
    ∃ c : ι → MvPolynomial ι ℂ,
      (∑ j, c j * (X j - C (u j))) = p - C (eval u p) ∧
      ∀ j, eval u (c j) = eval u (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, hc, dc⟩ := hp
    obtain ⟨e, he, de⟩ := hq
    refine ⟨c + e, ?_, by simp [dc, de]⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc, he, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨c, hc, dc⟩ := hp
    refine ⟨fun j => X i * c j + if j = i then C (eval u p) else 0, ?_, ?_⟩
    · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        map_mul, eval_X]
      ring
    · intro j
      by_cases hj : j = i
      · subst j
        simp [dc, mul_comm, add_comm]
      · simp [hj, Ne.symm hj, dc, mul_comm]

theorem isRadical_of_jacobian [DecidableEq ι] (g : ι → MvPolynomial ι ℂ)
    (simple : ∀ u : ι → ℂ, (∀ i, eval u (g i) = 0) →
      (Matrix.of fun i j => eval u (pderiv j (g i))).det ≠ 0) :
    (Ideal.span (Set.range g)).IsRadical := by
  classical
  let I := Ideal.span (Set.range g)
  intro p hp
  change p ∈ I.radical at hp
  change p ∈ I
  let J := I.colon {p}
  have hIJ : I ≤ J := fun f hf =>
    Submodule.mem_colon_singleton.mpr (I.mul_mem_right p hf)
  by_contra hn
  have hJ : J ≠ ⊤ := by
    intro ht
    have h1 : (1 : MvPolynomial ι ℂ) ∈ J := ht ▸ Submodule.mem_top
    exact hn (by simpa using Submodule.mem_colon_singleton.mp h1)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨u, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hu : u ∈ zeroLocus ℂ I := fun f hf => hJM (hIJ hf) u rfl
  have hg (i : ι) : eval u (g i) = 0 := hu _ (Ideal.subset_span (Set.mem_range_self i))
  have hpu : eval u p = 0 := radical_le_vanishingIdeal_zeroLocus I hp u hu
  choose c hc dc using fun i => exists_difference_quotients u (g i)
  let A := Matrix.of c
  let v : ι → MvPolynomial ι ℂ := fun j => X j - C (u j)
  have hAv : A *ᵥ v = g := by
    ext1 i
    simpa [A, v, Matrix.mulVec, dotProduct, hg] using hc i
  have hAv' := congrArg (Matrix.mulVec A.adjugate) hAv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hAv'
  have hdv (i : ι) : A.det * v i ∈ I := by
    change (A.det • v) i ∈ I
    rw [hAv']
    exact I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))
  obtain ⟨b, hb, _⟩ := exists_difference_quotients u p
  have hbp : (∑ j, b j * v j) = p := by simpa [v, hpu] using hb
  have hdJ : A.det ∈ J := by
    apply Submodule.mem_colon_singleton.mpr
    change A.det * p ∈ I
    rw [← hbp, Finset.mul_sum]
    exact I.sum_mem fun j _ => by
      rw [mul_left_comm]
      exact I.mul_mem_left _ (hdv j)
  have hz : eval u A.det = 0 := hJM hdJ u rfl
  rw [RingHom.map_det] at hz
  have hm : A.map (eval u) = Matrix.of fun i j => eval u (pderiv j (g i)) := by
    ext i j
    exact dc i j
  exact simple u hg (hm ▸ hz)

end Affine

section Koszul

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev Chains (ι R : Type) [AddCommGroup R] [Module ℂ R] (n : ℕ) :=
  (ι → ℂ) [⋀^Fin n]→ₗ[ℂ] R

noncomputable def boundary (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) : Chains ι R n :=
  ∑ j, g j • z.curryLeft (Pi.single j 1)

theorem boundary_apply (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) (v : Fin n → ι → ℂ) :
    boundary g z v = ∑ j, g j * z (Fin.cons (Pi.single j 1) v) := by
  let e : Chains ι R n →+ R :=
    { toFun := fun f => f v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change e (∑ j, _) = _
  rw [map_sum]
  rfl

theorem boundary_smul (g : ι → R) (c : R) {n : ℕ} (z : Chains ι R (n+1)) :
    boundary g (c • z) = c • boundary g z := by
  ext v
  simp [boundary_apply, Finset.mul_sum, mul_left_comm]

theorem boundary_sub (g : ι → R) {n : ℕ} (z w : Chains ι R (n+1)) :
    boundary g (z-w) = boundary g z - boundary g w := by
  ext v
  simp [boundary_apply, mul_sub, Finset.sum_sub_distrib]

noncomputable def wedge (j : ι) {n : ℕ} (z : Chains ι R n) : Chains ι R (n+1) :=
  alternatizeUncurryFin ((LinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).smulRight z)

private theorem remove_cons {M : Type*} {n : ℕ} (x : M) (v : Fin (n+1) → M) (i : Fin (n+1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => M) x v) = Fin.cons (α := fun _ => M) x (i.removeNth v) :=
  Fin.cons_comp_succ_succAbove x v i

theorem boundary_wedge_cycle (g : ι → R) (j : ι) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0) : boundary g (wedge j z) = g j • z := by
  ext v
  rw [boundary_apply]
  have hw (k : ι) : wedge j z (Fin.cons (Pi.single k 1) v) =
      Pi.single (M := fun _ : ι => ℂ) k 1 j • z v +
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i.succ : ℕ) •
        (v i j • z (Fin.cons (Pi.single k 1) (i.removeNth v))) := by
    rw [wedge, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp [remove_cons]
  simp_rw [hw]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have first : (∑ i, g i * ((Pi.single (M := fun _ : ι => ℂ) i 1 j) • z v)) = g j * z v := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Pi.single_eq_of_ne (Ne.symm hbj)]
    · simp
  rw [first, Finset.sum_comm]
  suffices ∀ i : Fin (n+1), (∑ k, g k * ((-1 : ℤ) ^ (i.succ : ℕ) •
      (v i j • z (Fin.cons (Pi.single k 1) (i.removeNth v))))) = 0 by simp only [this, Finset.sum_const_zero, add_zero]; rfl
  intro i
  have he := DFunLike.congr_fun hz (i.removeNth v)
  rw [boundary_apply] at he
  simp only [AlternatingMap.zero_apply] at he
  simp_rw [mul_smul_comm]
  rw [← Finset.smul_sum, ← Finset.smul_sum, he, smul_zero, smul_zero]

noncomputable def boundaryMap (g : ι → R) (n : ℕ) : Chains ι R (n+1) →ₗ[R] Chains ι R n where
  toFun := boundary g
  map_add' z w := by ext v; simp [boundary_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c z => boundary_smul g c z

theorem boundary_boundary (g : ι → R) {n : ℕ} (z : Chains ι R (n+2)) :
    boundary g (boundary g z) = 0 := by
  ext v
  simp only [boundary_apply, Finset.mul_sum, AlternatingMap.zero_apply]
  classical
  let t (i j : ι) := g i * (g j * z (Fin.cons (Pi.single j 1) (Fin.cons (Pi.single i 1) v)))
  change (∑ i, ∑ j, t i j) = 0
  have ha (i j : ι) : t i j = - t j i := by
    have hv (i j : ι) : (Fin.cons (α := fun _ => ι → ℂ) (Pi.single j 1)
        (Fin.cons (Pi.single i 1) v)) ∘ Equiv.swap 0 1 =
        Fin.cons (Pi.single i 1) (Fin.cons (Pi.single j 1) v) := by
      funext k
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
      · simp
      · simp
      · have h1 : k.succ.succ ≠ 1 := fun h => k.succ_ne_zero (Fin.succ_injective _ h)
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
    have hs := z.map_swap (Fin.cons (α := fun _ => ι → ℂ) (Pi.single i 1)
      (Fin.cons (Pi.single j 1) v)) (Fin.zero_ne_one : (0 : Fin (n+2)) ≠ 1)
    rw [hv] at hs
    unfold t
    rw [hs, mul_neg, mul_neg, mul_left_comm]
  have h : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    calc
      _ = ∑ i, ∑ j, -t j i := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ha i j
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  have hh : (2 : ℂ) • (∑ i, ∑ j, t i j) = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul, ← neg_eq_iff_add_eq_zero]
    exact h.symm
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

noncomputable def multipliers (g : ι → R) {n : ℕ} (z : Chains ι R n) : Ideal R :=
  (LinearMap.range (boundaryMap g n)).comap ((LinearMap.id : R →ₗ[R] R).smulRight z)

theorem span_le_multipliers (g : ι → R) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0) : Ideal.span (Set.range g) ≤ multipliers g z := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨wedge j z, boundary_wedge_cycle g j z hz⟩

variable {S : Type} [CommRing S] [Algebra ℂ S]

noncomputable def changeCoeff (f : R →ₐ[ℂ] S) {n : ℕ} (z : Chains ι R n) : Chains ι S n :=
  f.toLinearMap.compAlternatingMap z

theorem change_boundary (f : R →ₐ[ℂ] S) (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) :
    changeCoeff f (boundary g z) = boundary (f ∘ g) (changeCoeff f z) := by
  ext v
  simp [changeCoeff, boundary_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem change_smul (f : R →ₐ[ℂ] S) (c : R) {n : ℕ} (z : Chains ι R n) :
    changeCoeff f (c • z) = f c • changeCoeff f z := by
  ext v
  simp [changeCoeff]

omit [Fintype ι] [DecidableEq ι] in
theorem change_zero (f : R →ₐ[ℂ] S) (n : ℕ) : changeCoeff f (0 : Chains ι R n) = 0 := by
  ext v
  simp [changeCoeff]

omit [DecidableEq ι] in
theorem chains_eq_zero_of_card_lt {n : ℕ} (hn : Fintype.card ι < n) (z : Chains ι R n) :
    z = 0 := by
  ext v
  apply z.map_linearDependent
  intro hi
  have hb := hi.fintype_card_le_finrank
  simp at hb
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem divide_chain [IsDomain R] (x : R) (hx : x ≠ 0) {n : ℕ} (z : Chains ι R n)
    (hz : ∀ v, x ∣ z v) : ∃ w : Chains ι R n, x • w = z := by
  let m := Algebra.lmul ℂ R x
  have hm : LinearMap.ker m = ⊥ := LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hx)
  refine ⟨m.leftInverse.compAlternatingMap z, ?_⟩
  ext v
  obtain ⟨c, hc⟩ := hz v
  change x * m.leftInverse (z v) = z v
  rw [hc]
  exact congrArg (x * ·) (LinearMap.leftInverse_apply_of_inj hm c)

theorem descend [IsDomain R] (g : ι → R) (D x : R) (hx : x ≠ 0)
    (f : R →ₐ[ℂ] S) (e : S →ₐ[ℂ] R) (he : ∀ y, f (e y) = y)
    (hx0 : f x = 0) (hker : ∀ y, f y = 0 → x ∣ y)
    (hg : D*x ∈ Ideal.span (Set.range g)) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0)
    (ih : ∀ y : Chains ι S (n+2), boundary (f ∘ g) y = 0 →
      ∃ k w, boundary (f ∘ g) w = (f D)^k • y) :
    ∃ k w, boundary g w = D^k • z := by
  obtain ⟨y,hy⟩ := span_le_multipliers g z hz hg
  change boundary g y = (D*x) • z at hy
  have hcycle : boundary (f ∘ g) (changeCoeff f y) = 0 := by
    rw [← change_boundary, hy, change_smul, map_mul, hx0, mul_zero, zero_smul]
  obtain ⟨k,w,hw⟩ := ih _ hcycle
  let t := D^k • y - boundary g (changeCoeff e w)
  have ht (v) : x ∣ t v := by
    apply hker
    have hc : changeCoeff f (changeCoeff e w) = w := by ext v; exact he _
    have h := DFunLike.congr_fun (change_boundary f g (changeCoeff e w)) v
    rw [hc, hw] at h
    change f (D^k * y v - boundary g (changeCoeff e w) v) = 0
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    exact h.symm
  obtain ⟨q,hq⟩ := divide_chain x hx t ht
  refine ⟨k+1,q,?_⟩
  have h := congrArg (boundary g) hq
  dsimp only [t] at h
  rw [boundary_smul, boundary_sub, boundary_boundary, sub_zero, boundary_smul, hy,
    smul_smul] at h
  ext v
  apply mul_left_cancel₀ hx
  have hv := DFunLike.congr_fun h v
  change x * boundary g q v = (D^k * (D*x)) * z v at hv
  change x * boundary g q v = x * (D^(k+1) * z v)
  rw [hv, pow_succ]
  ring

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def specialize {n : ℕ} (u : Fin (n+1) → ℂ) : Poly (n+1) →ₐ[ℂ] Poly n :=
  aeval (Fin.cases (C (u 0)) X)

theorem specialize_ker {n : ℕ} (u : Fin (n+1) → ℂ) (p : Poly (n+1))
    (hp : specialize u p = 0) : (X 0 - C (u 0)) ∣ p := by
  let E := MvPolynomial.finSuccEquiv ℂ n
  suffices hh : E (X 0 - C (u 0)) ∣ E p from by simpa using map_dvd E.symm hh
  have he : ((Polynomial.aeval (R := Poly n) (C (u 0) : Poly n)).restrictScalars ℂ).comp E.toAlgHom = specialize u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [specialize, E, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have h := DFunLike.congr_fun he p
  rw [hp] at h
  simpa [E, finSuccEquiv_X_zero, finSuccEquiv_apply] using
    (Polynomial.dvd_iff_isRoot.mpr (show (E p).IsRoot (C (u 0)) from h))

omit [Fintype ι] [DecidableEq ι] in
theorem map_into_span (g : ι → R) (f : R →ₐ[ℂ] S) {p : R} (hp : p ∈ Ideal.span (Set.range g)) :
    f p ∈ Ideal.span (Set.range (f ∘ g)) := by
  have hh := Ideal.mem_map_of_mem f.toRingHom hp
  rwa [Ideal.map_span, Set.range_comp] at *

theorem clear_cycle (m : ℕ) (g : ι → Poly m) (D : Poly m) (u : Fin m → ℂ)
    (hg : ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g))
    (n : ℕ) (hn : Fintype.card ι < n+1+m) (z : Chains ι (Poly m) (n+1)) (hz : boundary g z = 0) :
    ∃ k w, boundary g w = D^k • z := by
  induction m generalizing n with
  | zero =>
    rw [chains_eq_zero_of_card_lt (by omega) z]
    exact ⟨0,0,(boundaryMap g _).map_zero.trans (smul_zero _).symm⟩
  | succ m ih =>
    let f := specialize u
    let e : Poly m →ₐ[ℂ] Poly (m+1) := rename Fin.succ
    have fe : f.comp e = AlgHom.id ℂ _ := by ext j; simp [f,e,specialize]
    apply descend g D (X 0 - C (u 0)) (by
      intro hx
      have hh := congrArg (pderiv (0 : Fin (m+1))) hx
      simp at hh) f e
      (fun y => DFunLike.congr_fun fe y) (by simp [f,specialize]) (specialize_ker u) (hg 0) z hz
    intro y hy
    refine ih (f ∘ g) (f D) (u ∘ Fin.succ) (fun j => ?_) (n+1) (by omega) y hy
    simpa [f,specialize] using map_into_span g f (hg j.succ)

theorem coordinate_certificate (g : ι → MvPolynomial ι ℂ) (u : ι → ℂ)
    (hu : ∀ j, eval u (g j) = 0)
    (hj : (Matrix.of fun s t => eval u (pderiv t (g s))).det ≠ 0) :
    ∃ D : MvPolynomial ι ℂ, eval u D ≠ 0 ∧
      ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g) := by
  choose c hc dc using fun i => exists_difference_quotients u (g i)
  let A := Matrix.of c
  let v : ι → MvPolynomial ι ℂ := fun j => X j - C (u j)
  have he : A *ᵥ v = g := by
    funext j
    simpa [A,v,Matrix.mulVec,dotProduct,hu] using hc j
  refine ⟨A.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    have hm : A.map (eval u) = Matrix.of fun s t => eval u (pderiv t (g s)) := by
      ext s t
      exact dc s t
    change (A.map (eval u)).det ≠ 0
    rwa [hm]
  · have hh := congrArg (Matrix.mulVec A.adjugate) he
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    intro j
    change (A.det • v) j ∈ _
    rw [hh]
    exact (Ideal.span (Set.range g)).sum_mem fun k _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))

theorem clear_cycle_at_point (g : ι → MvPolynomial ι ℂ) (u : ι → ℂ) (D : MvPolynomial ι ℂ)
    (hg : ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g)) {n : ℕ}
    (z : Chains ι (MvPolynomial ι ℂ) (n+1)) (hz : boundary g z = 0) :
    ∃ k w, boundary g w = D^k • z := by
  let b := Fintype.equivFin ι
  let E := MvPolynomial.renameEquiv ℂ b
  let f := E.toAlgHom
  have hc := clear_cycle (Fintype.card ι) (f ∘ g) (f D) (u ∘ b.symm) (fun j => by
    simpa [f,E] using map_into_span g f (hg (b.symm j))) n (by omega) (changeCoeff f z) (by
      rw [← change_boundary, hz, change_zero])
  obtain ⟨k,w,hw⟩ := hc
  refine ⟨k, changeCoeff E.symm.toAlgHom w, ?_⟩
  have hb : E.symm.toAlgHom ∘ (f ∘ g) = g := by funext j; exact E.symm_apply_apply _
  have hh := congrArg (changeCoeff E.symm.toAlgHom) hw
  rw [change_boundary, hb, change_smul, map_pow] at hh
  have he : changeCoeff E.symm.toAlgHom (changeCoeff f z) = z := by ext1 v; exact E.symm_apply_apply _
  simpa only [he, AlgEquiv.toAlgHom_apply, f, AlgEquiv.symm_apply_apply] using hh

theorem affine_koszul_exact (g : ι → MvPolynomial ι ℂ)
    (hs : ∀ u, (∀ j, eval u (g j) = 0) →
      (Matrix.of fun s t => eval u (pderiv t (g s))).det ≠ 0)
    {n : ℕ} (z : Chains ι (MvPolynomial ι ℂ) (n+1)) (hz : boundary g z = 0) :
    ∃ w, boundary g w = z := by
  suffices hh : (1 : MvPolynomial ι ℂ) ∈ multipliers g z by
    obtain ⟨w,hw⟩ := hh
    exact ⟨w, (show boundary g w = (1 : MvPolynomial ι ℂ) • z from hw).trans (one_smul _ _)⟩
  by_contra hn
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (multipliers g z) (fun h => hn (h ▸ Submodule.mem_top))
  obtain ⟨u,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hu (j : ι) : eval u (g j) = 0 :=
    hle (span_le_multipliers g z hz (Ideal.subset_span (Set.mem_range_self j))) u rfl
  obtain ⟨D,hD,hd⟩ := coordinate_certificate g u hu (hs u hu)
  obtain ⟨k,w,hw⟩ := clear_cycle_at_point g u D hd z hz
  have hk : D^k ∈ multipliers g z := ⟨w,hw⟩
  have hv := hle hk u rfl
  rw [map_pow] at hv
  exact pow_ne_zero k hD hv

section Localization

variable [Algebra R S] [IsScalarTower ℂ R S]

omit [DecidableEq ι] in
theorem clear_denominators (M : Submonoid R) [IsLocalization M S] {n : ℕ} (z : Chains ι S n) :
    ∃ (s : M) (y : Chains ι R n),
      changeCoeff (IsScalarTower.toAlgHom ℂ R S) y = algebraMap R S s • z := by
  let V := ⋀[ℂ]^n (ι → ℂ)
  let B := Module.finBasis ℂ V
  let F : V →ₗ[ℂ] S := exteriorPower.alternatingMapLinearEquiv z
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite M (fun j => F (B j))
  choose c hc using hs
  let G := B.constr ℂ c
  let f := IsScalarTower.toAlgHom ℂ R S
  have he : f.toLinearMap.comp G = (algebraMap R S s) • F := by
    apply B.ext
    intro j
    simpa [f,G, Algebra.smul_def] using hc j
  refine ⟨s,G.compAlternatingMap (exteriorPower.ιMulti ℂ n),?_⟩
  ext1 v
  have hv := DFunLike.congr_fun he (exteriorPower.ιMulti ℂ n v)
  simpa [changeCoeff, F, f, Algebra.smul_def] using hv

theorem localized_exact (M : Submonoid R) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors R) (g : ι → R)
    (hex : ∀ {n : ℕ} (z : Chains ι R (n+1)), boundary g z = 0 →
      ∃ w, boundary g w = z)
    {n : ℕ} (z : Chains ι S (n+1))
    (hz : boundary (algebraMap R S ∘ g) z = 0) :
    ∃ w, boundary (algebraMap R S ∘ g) w = z := by
  let f := IsScalarTower.toAlgHom ℂ R S
  obtain ⟨s,y,hy⟩ := clear_denominators M z
  have hcycle : changeCoeff f (boundary g y) = 0 := by
    rw [change_boundary]
    change boundary (algebraMap R S ∘ g) (changeCoeff (IsScalarTower.toAlgHom ℂ R S) y) = _
    rw [hy, boundary_smul, hz, smul_zero]
  have hy0 : boundary g y = 0 := by
    ext1 v
    apply IsLocalization.injective S hM
    simpa [changeCoeff, f] using DFunLike.congr_fun hcycle v
  obtain ⟨q,hq⟩ := hex y hy0
  obtain ⟨u,hu⟩ := IsLocalization.map_units S s
  refine ⟨(↑u⁻¹ : S) • changeCoeff f q,?_⟩
  rw [boundary_smul]
  change (↑u⁻¹ : S) • boundary (f ∘ g) (changeCoeff f q) = z
  rw [← change_boundary, hq]
  change (↑u⁻¹ : S) • changeCoeff (IsScalarTower.toAlgHom ℂ R S) y = z
  rw [hy, ← hu, smul_smul, Units.inv_mul, one_smul]

end Localization

theorem descend_diagonal
    (A : ℕ → ℕ → Type*) [∀ p q, AddCommGroup (A p q)]
    (d : ∀ p q, A (p+1) q →+ A p q) (δ : ∀ p q, A p q →+ A p (q+1))
    (d2 : ∀ p q x, d p q (d (p+1) q x) = 0)
    (δ2 : ∀ p q x, δ p (q+1) (δ p q x) = 0)
    (comm : ∀ p q x, δ p q (d p q x) = d p (q+1) (δ (p+1) q x))
    (rows : ∀ r (x : A (r+1) (r+1)), d r (r+1) x = 0 → ∃ y, d (r+1) (r+1) y = x)
    (diagonal : ∀ r (x : A (r+2) (r+1)), δ (r+2) (r+1) x = 0 → ∃ y, δ (r+2) r y = x)
    (N : ℕ) (bounded : ∀ r, N ≤ r → ∀ x : A (r+1) (r+1), x = 0)
    (r : ℕ) (x : A (r+1) r) (hx : δ r r (d r r x) = 0) :
    ∃ z, d r r z = d r r x ∧ δ (r+1) r z = 0 := by
  by_cases hr : N ≤ r
  · exact ⟨x, rfl, bounded r hr _⟩
  · obtain ⟨v,hv⟩ := rows r (δ (r+1) r x) ((comm r r x).symm.trans hx)
    have hc : δ (r+1) (r+1) (d (r+1) (r+1) v) = 0 := by rw [hv, δ2]
    obtain ⟨v',himage,hclosed⟩ :=
      descend_diagonal A d δ d2 δ2 comm rows diagonal N bounded (r+1) v hc
    obtain ⟨w, hw⟩ := diagonal r v' hclosed
    refine ⟨x - d (r+1) r w, ?_, ?_⟩
    · rw [map_sub, d2, sub_zero]
    · rw [map_sub, comm, hw, himage, hv, sub_self]
termination_by N-r

theorem mem_span_iff_boundary (g : ι → R) (p : R) :
    p ∈ Ideal.span (Set.range g) ↔
      ∃ z : Chains ι R 1, boundary g z = constOfIsEmpty ℂ (ι → ℂ) (Fin 0) p := by
  constructor
  · intro hp
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    let B := Pi.basisFun ℂ ι
    let z := ofSubsingleton ℂ (ι → ℂ) R (0 : Fin 1) (B.constr ℂ c)
    refine ⟨z,?_⟩
    ext1 v
    rw [boundary_apply]
    have h (j : ι) : z (Fin.cons (Pi.single j 1) v) = c j := by
      change B.constr ℂ c (Pi.single j 1) = c j
      simp [B]
    simp only [h, constOfIsEmpty_apply, Function.const_apply]
    simpa [mul_comm] using hc
  · rintro ⟨z,hz⟩
    have hh := DFunLike.congr_fun hz (fun i => Fin.elim0 i)
    rw [boundary_apply] at hh
    change (∑ j, _) = p at hh
    rw [← hh]
    exact (Ideal.span (Set.range g)).sum_mem fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))

omit [Fintype ι] in
theorem component_X_mul (j : ι) (m : ℕ) (p : MvPolynomial ι ℂ) :
    homogeneousComponent (m+1) (X j * p) = X j * homogeneousComponent m p := by
  ext1 a
  by_cases ha : Finsupp.single j 1 ≤ a
  · obtain ⟨b,rfl⟩ := le_iff_exists_add.mp ha
    simp only [coeff_homogeneousComponent, map_add, Finsupp.degree_single, coeff_X_mul,
      Nat.add_comm 1 b.degree, Nat.add_right_cancel_iff]
  · have hj : j ∉ a.support := by
      simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero] using ha
    simp [coeff_homogeneousComponent, coeff_X_mul', hj]

private theorem coordinate_jacobian (u : ι → ℂ) :
    (Matrix.of fun s t : ι => eval u (pderiv t (X s : MvPolynomial ι ℂ))).det ≠ 0 := by
  have he : (Matrix.of fun s t : ι => eval u (pderiv t (X s : MvPolynomial ι ℂ))) = 1 := by
    ext s t
    by_cases h : s = t
    · subst t; simp
    · simp [h]
  rw [he]; simp

theorem euler_strand_exact {r m : ℕ} (z : Chains ι (MvPolynomial ι ℂ) (r+1))
    (hz : boundary X z = 0) (hm : ∀ v, (z v).IsHomogeneous (m+1)) :
    ∃ w, (∀ v, (w v).IsHomogeneous m) ∧ boundary X w = z := by
  obtain ⟨w,hw⟩ := affine_koszul_exact X (fun u _ => coordinate_jacobian u) z hz
  refine ⟨(homogeneousComponent m).compAlternatingMap w, fun v =>
    homogeneousComponent_isHomogeneous _ _, ?_⟩
  ext1 v
  have he := congrArg (homogeneousComponent (m+1)) (DFunLike.congr_fun hw v)
  rw [boundary_apply, map_sum, homogeneousComponent_eq_self (hm v)] at he
  simpa only [boundary_apply, LinearMap.compAlternatingMap_apply, component_X_mul] using he

theorem linear_euler_syzygies (z : Chains ι (MvPolynomial ι ℂ) 1) (hz : boundary X z = 0)
    (hm : ∀ v, (z v).IsHomogeneous 1) :
    ∃ B : Chains ι ℂ 2, boundary X (changeCoeff (Algebra.ofId ℂ (MvPolynomial ι ℂ)) B) = z := by
  obtain ⟨w,hw,himage⟩ := euler_strand_exact (m := 0) z hz hm
  let B := (aeval (R := ℂ) (fun _ : ι => (0 : ℂ))).toLinearMap.compAlternatingMap w
  refine ⟨B,?_⟩
  suffices hh : changeCoeff (Algebra.ofId ℂ (MvPolynomial ι ℂ)) B = w by rw [hh, himage]
  ext1 v
  have hh := homogeneousComponent_eq_self (hw v)
  rw [homogeneousComponent_zero] at hh
  change C (aeval (fun _ : ι => (0 : ℂ)) (w v)) = w v
  rw [← hh]; simp

end Koszul

/-! ### Part 2: Arbitrary-factor signed list Čech complex -/

section MultiListCech

variable {X V : Type*} [AddCommGroup V]

def faces (f : List X → V) : List X → V
  | [] => 0
  | a :: as => f as - faces (fun l => f (a :: l)) as

private theorem faces_add (f g : List X → V) (l : List X) :
    faces (fun a => f a + g a) l = faces f l + faces g l := by
  induction l generalizing f g with
  | nil => simp [faces]
  | cons a l ih => simp only [faces, ih]; abel

private theorem faces_sub (f g : List X → V) (l : List X) :
    faces (fun a => f a - g a) l = faces f l - faces g l := by
  induction l generalizing f g with
  | nil => simp [faces]
  | cons a l ih => simp only [faces, ih]; abel

private theorem faces_smul (c : ℤ) (f : List X → V) (l : List X) :
    faces (fun a => c • f a) l = c • faces f l := by
  induction l generalizing f with
  | nil => simp [faces]
  | cons a l ih => simp [faces, ih, smul_sub]

private theorem faces_zero (l : List X) : faces (fun _ => (0 : V)) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [faces, sub_self, ih]

private theorem faces_congr_length (f g : List X → V) (l : List X)
    (h : ∀ l', l'.length + 1 = l.length → f l' = g l') : faces f l = faces g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [faces, faces, h l rfl]
    congr 1
    exact ih _ _ (fun l' hl => h _ (by simpa using hl))

private theorem faces_square (f : List X → V) (l : List X) :
    faces (faces f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [faces, faces_sub, ih, sub_zero, sub_self]

private theorem faces_commute {Y : Type*} (f : List X → List Y → V) (xs : List X) (ys : List Y) :
    faces (fun x => faces (f x) ys) xs = faces (fun y => faces (fun x => f x y) xs) ys := by
  induction xs generalizing f with
  | nil => simp [faces, faces_zero]
  | cons a xs ih => simp only [faces, faces_sub, ih]

private theorem faces_sign (f : List X → V) (xs : List X) :
    faces (fun x => (-1 : ℤ)^x.length • f x) xs = -((-1 : ℤ)^xs.length • faces f xs) := by
  cases xs with
  | nil => simp [faces]
  | cons a l =>
    calc
      _ = faces (fun x => (-1 : ℤ)^l.length • f x) (a :: l) :=
        faces_congr_length _ _ _ (by intro l' h; simp at h; rw [h])
      _ = _ := by rw [faces_smul]; simp [pow_succ]

private theorem faces_map {W : Type*} [AddCommGroup W] (L : V →+ W) (f : List X → V) (xs : List X) :
    faces (fun x => L (f x)) xs = L (faces f xs) := by
  induction xs generalizing f with
  | nil => simp [faces]
  | cons x xs ih => simp [faces, ih]

private theorem faces_mem {K : AddSubgroup V} (f : List X → V) (xs : List X)
    (h : ∀ l, l ⊆ xs → l.length + 1 = xs.length → f l ∈ K) : faces f xs ∈ K := by
  induction xs generalizing f with
  | nil => exact K.zero_mem
  | cons x xs ih =>
    apply K.sub_mem (h xs (List.subset_cons_self _ _) rfl)
    apply ih
    intro l hl hn
    exact h _ (List.cons_subset_cons _ hl) (by simpa using hn)

variable {m : ℕ} {E : Fin m → Type*}

abbrev MultiList (E : Fin m → Type*) := ∀ i : Fin m, List (E i)

def prefixLen (L : MultiList E) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), (L j).length

def signAt (L : MultiList E) (i : Fin m) : ℤ :=
  (-1 : ℤ) ^ (prefixLen L i)

private theorem signAt_mul_self (L : MultiList E) (i : Fin m) :
    signAt L i * signAt L i = 1 := by
  simp [signAt, ← mul_pow]

private theorem prefixLen_update_of_le (L : MultiList E) {i k : Fin m} (hik : i ≤ k) (xs : List (E k)) :
    prefixLen (Function.update L k xs) i = prefixLen L i := by
  unfold prefixLen
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hik)
  simp [Function.update_of_ne hjk]

private theorem signAt_update_of_le (L : MultiList E) {i k : Fin m} (hik : i ≤ k) (xs : List (E k)) :
    signAt (Function.update L k xs) i = signAt L i := by
  simp [signAt, prefixLen_update_of_le L hik xs]

private theorem prefixLen_update_of_lt (L : MultiList E) {i k : Fin m} (hik : i < k) (xs : List (E i)) :
    prefixLen (Function.update L i xs) k + (L i).length = prefixLen L k + xs.length := by
  unfold prefixLen
  have hi : i ∈ Finset.univ.filter (· < k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi]
  have hrest :
      (∑ j ∈ (Finset.univ.filter (· < k)).erase i, (Function.update L i xs j).length) =
      ∑ j ∈ (Finset.univ.filter (· < k)).erase i, (L j).length := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self]
  omega

private theorem signAt_update_succ (L : MultiList E) {i k : Fin m} (hik : i < k) (a : E i) :
    signAt (Function.update L i (a :: L i)) k = - signAt L k := by
  have hp := prefixLen_update_of_lt L hik (a :: L i)
  simp only [List.length_cons] at hp
  have hpeq : prefixLen (Function.update L i (a :: L i)) k = prefixLen L k + 1 := by omega
  simp [signAt, hpeq, pow_succ]

private theorem signAt_update_pred (L : MultiList E) {i k : Fin m} (hik : i < k)
    {xs : List (E i)} (hxs : xs.length + 1 = (L i).length) :
    signAt (Function.update L i xs) k = - signAt L k := by
  have hp := prefixLen_update_of_lt L hik xs
  have hpeq : prefixLen L k = prefixLen (Function.update L i xs) k + 1 := by omega
  simp [signAt, hpeq, pow_succ]

/-- Arbitrary-factor Čech differential with prefix-length sign convention. -/
def multiDelta (f : MultiList E → V) (L : MultiList E) : V :=
  ∑ i : Fin m, signAt L i • faces (fun xs => f (Function.update L i xs)) (L i)

/-- Signed insertion homotopy in factor `i` at coordinate `a`. -/
def insertAt (i : Fin m) (a : E i) (f : MultiList E → V) (L : MultiList E) : V :=
  signAt L i • f (Function.update L i (a :: L i))

theorem multiDelta_add (f g : MultiList E → V) :
    multiDelta (f + g) = multiDelta f + multiDelta g := by
  funext L
  change (∑ i, signAt L i • faces (fun xs => f (Function.update L i xs) + g (Function.update L i xs)) (L i)) = _
  simp only [faces_add, smul_add, Finset.sum_add_distrib]
  rfl

theorem multiDelta_zero : multiDelta (0 : MultiList E → V) = 0 := by
  funext L
  change (∑ i : Fin m, signAt L i • faces (fun _ => (0 : V)) (L i)) = 0
  simp [faces_zero]

theorem multiDelta_map {W : Type*} [AddCommGroup W] (φ : V →+ W) (f : MultiList E → V) (L : MultiList E) :
    multiDelta (fun M => φ (f M)) L = φ (multiDelta f L) := by
  unfold multiDelta
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, faces_map]

private theorem update_update_comm (L : MultiList E) {i j : Fin m} (hij : i ≠ j)
    (xs : List (E i)) (ys : List (E j)) :
    Function.update (Function.update L i xs) j ys =
      Function.update (Function.update L j ys) i xs := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Function.update_of_ne (Ne.symm hij)]
    · simp [Function.update_of_ne hki, Function.update_of_ne hkj]

theorem multiDelta_square (f : MultiList E → V) (L : MultiList E) :
    multiDelta (multiDelta f) L = 0 := by
  unfold multiDelta
  have expand (i : Fin m) :
      signAt L i • faces (fun xs => ∑ j : Fin m, signAt (Function.update L i xs) j •
        faces (fun ys => f (Function.update (Function.update L i xs) j ys))
          (Function.update L i xs j)) (L i) =
      ∑ j : Fin m, signAt L i • faces (fun xs => signAt (Function.update L i xs) j •
        faces (fun ys => f (Function.update (Function.update L i xs) j ys))
          (Function.update L i xs j)) (L i) := by
    rw [← Finset.smul_sum]
    congr 1
    induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
    | empty => simp [faces_zero]
    | cons a s ha ih =>
      simp only [Finset.sum_cons, faces_add, ih]
  simp_rw [expand]
  let T (i j : Fin m) : V :=
    signAt L i • faces (fun xs => signAt (Function.update L i xs) j •
      faces (fun ys => f (Function.update (Function.update L i xs) j ys))
        (Function.update L i xs j)) (L i)
  change (∑ i, ∑ j, T i j) = 0
  have hdiag (i : Fin m) : T i i = 0 := by
    dsimp only [T]
    have hs (xs : List (E i)) : signAt (Function.update L i xs) i = signAt L i :=
      signAt_update_of_le L le_rfl xs
    have hu (xs ys : List (E i)) :
        Function.update (Function.update L i xs) i ys = Function.update L i ys :=
      Function.update_idem _ _ L
    simp_rw [hs, Function.update_self, hu]
    rw [faces_smul, faces_square, smul_zero, smul_zero]
  have hskew (i j : Fin m) (hij : i < j) : T i j + T j i = 0 := by
    have hne : i ≠ j := ne_of_lt hij
    have h1 : T i j = -(signAt L i * signAt L j) •
        faces (fun xs => faces (fun ys => f (Function.update (Function.update L i xs) j ys)) (L j)) (L i) := by
      dsimp only [T]
      have hcongr := faces_congr_length
        (fun xs => signAt (Function.update L i xs) j •
          faces (fun ys => f (Function.update (Function.update L i xs) j ys)) (Function.update L i xs j))
        (fun xs => (- signAt L j) •
          faces (fun ys => f (Function.update (Function.update L i xs) j ys)) (L j))
        (L i) (fun xs hxs => by
          rw [signAt_update_pred L hij hxs, Function.update_of_ne (Ne.symm hne)])
      rw [hcongr, faces_smul, smul_smul, mul_neg]
    have h2 : T j i = (signAt L i * signAt L j) •
        faces (fun xs => faces (fun ys => f (Function.update (Function.update L i xs) j ys)) (L j)) (L i) := by
      dsimp only [T]
      have hs (ys : List (E j)) : signAt (Function.update L j ys) i = signAt L i :=
        signAt_update_of_le L (le_of_lt hij) ys
      simp_rw [hs, Function.update_of_ne hne]
      rw [faces_smul, smul_smul, mul_comm (signAt L j)]
      congr 1
      rw [faces_commute]
      apply faces_congr_length _ _ _ (fun xs _ => ?_)
      apply faces_congr_length _ _ _ (fun ys _ => ?_)
      rw [update_update_comm L hne]
    rw [h1, h2, neg_smul, neg_add_cancel]
  have hsymm (i j : Fin m) : T i j + T j i = 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hskew i j h
    · simp [hdiag]
    · rw [add_comm]; exact hskew j i h
  -- Pair up (i, j) with (j, i) using integer-free cancellation: split into <, =, >
  have hlt_eq : (∑ i : Fin m, ∑ j : Fin m, T i j) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), T i j) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), T i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2))]
    have hunion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h.elim (fun h1 => ne_of_gt h1) (fun h2 => ne_of_lt h2), trivial⟩,
        fun h => (lt_or_gt_of_ne h.1).symm⟩
    rw [hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add]
  rw [hlt_eq]
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), T i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), T j i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  exact hskew i j (Finset.mem_filter.mp hj).2

theorem multiDelta_insertAt (i : Fin m) (a : E i) (f : MultiList E → V) (L : MultiList E) :
    multiDelta (insertAt i a f) L + insertAt i a (multiDelta f) L = f L := by
  unfold multiDelta insertAt
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself :
      signAt L i • faces (fun xs => signAt (Function.update L i xs) i •
        f (Function.update (Function.update L i xs) i (a :: Function.update L i xs i))) (L i) +
      signAt L i • signAt (Function.update L i (a :: L i)) i •
        faces (fun xs => f (Function.update (Function.update L i (a :: L i)) i xs))
          (Function.update L i (a :: L i) i) = f L := by
    have hs1 (xs : List (E i)) : signAt (Function.update L i xs) i = signAt L i :=
      signAt_update_of_le L le_rfl xs
    have hs2 : signAt (Function.update L i (a :: L i)) i = signAt L i :=
      signAt_update_of_le L le_rfl (a :: L i)
    have hu1 (xs : List (E i)) :
        Function.update (Function.update L i xs) i (a :: Function.update L i xs i) =
        Function.update L i (a :: xs) := by
      rw [Function.update_self, Function.update_idem]
    have hu2 (xs : List (E i)) :
        Function.update (Function.update L i (a :: L i)) i xs = Function.update L i xs :=
      Function.update_idem _ _ L
    simp_rw [hs1, hu1, hu2, Function.update_self]
    rw [faces_smul, smul_smul, smul_smul, signAt_mul_self, one_smul, one_smul]
    rw [faces, Function.update_eq_self]
    abel
  have hother : ∑ k ∈ Finset.univ.erase i,
      (signAt L k • faces (fun xs => signAt (Function.update L k xs) i •
        f (Function.update (Function.update L k xs) i (a :: Function.update L k xs i))) (L k) +
      signAt L i • signAt (Function.update L i (a :: L i)) k •
        faces (fun xs => f (Function.update (Function.update L i (a :: L i)) k xs))
          (Function.update L i (a :: L i) k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hcomm (xs : List (E k)) :
        Function.update (Function.update L k xs) i (a :: Function.update L k xs i) =
        Function.update (Function.update L i (a :: L i)) k xs := by
      rw [Function.update_of_ne (Ne.symm hki), update_update_comm L hki]
    simp_rw [hcomm, Function.update_of_ne hki]
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · -- k < i: first term flips sign by signAt_update_pred, second term keeps signAt_update_of_le
      have h1 := faces_congr_length
        (fun xs => signAt (Function.update L k xs) i •
          f (Function.update (Function.update L i (a :: L i)) k xs))
        (fun xs => (- signAt L i) •
          f (Function.update (Function.update L i (a :: L i)) k xs))
        (L k) (fun xs hxs => by rw [signAt_update_pred L hlt hxs])
      rw [h1, faces_smul, smul_smul, signAt_update_of_le L (le_of_lt hlt), smul_smul,
        mul_neg, mul_comm (signAt L k), neg_smul, neg_add_cancel]
    · -- i < k: first term keeps signAt_update_of_le, second term flips sign by signAt_update_succ
      have hs (xs : List (E k)) : signAt (Function.update L k xs) i = signAt L i :=
        signAt_update_of_le L (le_of_lt hgt) xs
      simp_rw [hs]
      rw [faces_smul, smul_smul, signAt_update_succ L hgt a, smul_smul,
        mul_neg, mul_comm (signAt L k), neg_smul, add_neg_cancel]
  rw [hself, hother, add_zero]

end MultiListCech

/-! ### Part 3: ChartLaurent, Coordinates, Frames (arbitrary types) -/

section ChartLaurent

variable {E : Type} [Fintype E] [DecidableEq E]

noncomputable def natExponent (a : E → ℤ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).toNat)

def chartWeights (J : Finset E) : AddSubmonoid (E → ℤ) where
  carrier := {u | ∀ j ∉ J, 0 ≤ u j}
  zero_mem' := by simp
  add_mem' hu hv j hj := add_nonneg (hu j hj) (hv j hj)

abbrev ChartLaurent (J : Finset E) := AddMonoidAlgebra ℂ (chartWeights J)

def polyWeight (J : Finset E) : (E →₀ ℕ) →+ chartWeights J where
  toFun m := ⟨fun j => (m j : ℤ), fun _ _ => Nat.cast_nonneg _⟩
  map_zero' := by ext; simp
  map_add' m n := by ext; simp

noncomputable def chartPolyMap (J : Finset E) : MvPolynomial E ℂ →ₐ[ℂ] ChartLaurent J :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (polyWeight J)

omit [Fintype E] [DecidableEq E] in
theorem chartPoly_single (J : Finset E) (m : E →₀ ℕ) (c : ℂ) :
    chartPolyMap J (monomial m c) = AddMonoidAlgebra.single (polyWeight J m) c := by
  change AddMonoidAlgebra.mapDomain (polyWeight J) (AddMonoidAlgebra.single m c) = _
  rw [AddMonoidAlgebra.mapDomain_single]

noncomputable def denomWeight (J : Finset E) : chartWeights J :=
  ⟨fun j => if j ∈ J then 1 else 0, fun j hj => by simp [hj]⟩

omit [Fintype E] in
private theorem chartPoly_prod (J : Finset E) :
    chartPolyMap J (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)) =
      AddMonoidAlgebra.single (denomWeight J) 1 := by
  classical
  have prod_form (K : Finset E) : (∏ j ∈ K, (MvPolynomial.X j : MvPolynomial E ℂ)) =
      monomial (∑ j ∈ K, Finsupp.single j 1) 1 := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert j K hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
        monomial_mul, one_mul]
  rw [prod_form, chartPoly_single]
  congr 1
  apply Subtype.ext
  funext j
  simp [polyWeight,denomWeight,Finsupp.single_apply,eq_comm]

theorem chartLaurent_isLocalization (J : Finset E) :
    letI := (chartPolyMap J).toRingHom.toAlgebra
    IsLocalization.Away (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)) (ChartLaurent J) := by
  classical
  let φ := chartPolyMap J
  let := φ.toRingHom.toAlgebra
  let D := ∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)
  have he : φ D = AddMonoidAlgebra.single (denomWeight J) 1 := chartPoly_prod J
  apply IsLocalization.Away.mk
  · change IsUnit (φ D)
    let inv : chartWeights J := ⟨fun j => -((denomWeight J).1 j), fun j hj => by simp [denomWeight, hj]⟩
    have hi : denomWeight J + inv = 0 := by apply Subtype.ext; funext j; exact add_neg_cancel _
    rw [he, isUnit_iff_exists_inv]
    exact ⟨AddMonoidAlgebra.single inv 1, by rw [AddMonoidAlgebra.single_mul_single, hi, one_mul]; rfl⟩
  · intro l
    change ∃ n r, l * (φ D)^n = φ r
    induction l using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨n,r,hr⟩ := hf
      obtain ⟨m,s,hs⟩ := hg
      refine ⟨n+m, r*D^m + s*D^n, ?_⟩
      simp only [map_add, map_mul, map_pow, ← hr, ← hs, pow_add]
      ring
    | single k c =>
      let n := ∑ j : E, (-(k.1 j)).toNat
      have hk (j : E) : 0 ≤ (k + n • denomWeight J).1 j := by
        change 0 ≤ k.1 j + (n : ℤ) * (if j ∈ J then 1 else 0)
        by_cases hj : j ∈ J
        · simp only [hj, if_true, mul_one]
          have hle : (-(k.1 j)).toNat ≤ n := Finset.single_le_sum (f := fun i => (-(k.1 i)).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        · simpa [hj] using k.2 j hj
      let m := natExponent (k + n • denomWeight J).1
      have hm : polyWeight J m = k + n • denomWeight J := by
        apply Subtype.ext
        funext j
        exact Int.toNat_of_nonneg (hk j)
      refine ⟨n, monomial m c, ?_⟩
      rw [he, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, chartPoly_single, hm]
      simp
  · intro r s h
    have hφ : Function.Injective (polyWeight J) := by
      intro m n hm
      ext j
      have h := congrArg (fun k : chartWeights J => k.1 j) hm
      change (m j : ℤ) = (n j : ℤ) at h
      exact_mod_cast h
    have hrs := AddMonoidAlgebra.mapDomain_injective (R := ℂ) hφ h
    exact ⟨0, congrArg ((D^0) * ·) hrs⟩

end ChartLaurent

section Coordinates

variable {E D R : Type} [DecidableEq E] [Fintype E] [CommRing R] [Algebra ℂ R] {n : ℕ}

noncomputable def interpolate (c : (Fin n → E) → R) :
    MultilinearMap R (fun _ : Fin n => E → R) R :=
  ∑ u, (MultilinearMap.mkPiRing R (Fin n) (c u)).compLinearMap (fun i => LinearMap.proj (u i))

omit [DecidableEq E] [Algebra ℂ R] in
theorem interpolate_apply (c : (Fin n → E) → R) (v : Fin n → E → R) :
    interpolate c v = ∑ u, (∏ i, v i (u i)) * c u := by
  simp [interpolate, MultilinearMap.mkPiRing_apply]

omit [Algebra ℂ R] in
theorem interpolate_single (c : (Fin n → E) → R) (u : Fin n → E) :
    interpolate c (fun i => Pi.single (u i) 1) = c u := by
  classical
  rw [interpolate_apply, Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _), zero_mul]
  · simp

omit [DecidableEq E] in
private theorem interpolate_alternating (c : (Fin n → E) → R)
    (hc : ∀ u (i j : Fin n), i ≠ j → c (u ∘ Equiv.swap i j) = -c u)
    (v : Fin n → E → R) (i j : Fin n) (h : v i = v j) (hne : i ≠ j) :
    interpolate c v = 0 := by
  classical
  let s := Equiv.swap i j
  let perm : (Fin n → E) ≃ (Fin n → E) := s.arrowCongr (Equiv.refl E)
  have he (u : Fin n → E) : perm u = u ∘ s := rfl
  have hv (k : Fin n) : v (s k) = v k := by
    by_cases hki : k = i
    · subst k; simpa [s] using h.symm
    by_cases hkj : k = j
    · subst k; simpa [s] using h
    simp [s,Equiv.swap_apply_of_ne_of_ne hki hkj]
  let term (u : Fin n → E) := (∏ i, v i (u i)) * c u
  have neg (u : Fin n → E) : term (perm u) = -term u := by
    have hh := Equiv.prod_comp s (fun k => v k (u k))
    simp only [hv] at hh
    simp only [term, he, Function.comp_apply]
    rw [hh, show c (u ∘ s) = -c u from hc u i j hne, mul_neg]
  have sumneg := perm.sum_comp term
  simp_rw [neg, Finset.sum_neg_distrib] at sumneg
  have two : (2 : ℂ) • (∑ u, term u) = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul, ← neg_eq_iff_add_eq_zero]
    exact sumneg
  change interpolate c v = 0
  rw [interpolate_apply]
  exact (smul_eq_zero.mp two).resolve_left (by norm_num)

noncomputable def interpolateAlt (c : (Fin n → E) → R)
    (hc : ∀ u (i j : Fin n), i ≠ j → c (u ∘ Equiv.swap i j) = -c u) :
    (E → R) [⋀^Fin n]→ₗ[R] R :=
  ⟨interpolate c, fun v i j h hne => interpolate_alternating c hc v i j h hne⟩

noncomputable def basisCoeff (z : Chains E R n) (u : Fin n → E) : R :=
  z (fun i => Pi.single (u i) 1)

omit [Fintype E] in
private theorem basisCoeff_swap (z : Chains E R n) (u : Fin n → E) (i j : Fin n) (hne : i ≠ j) :
    basisCoeff z (u ∘ Equiv.swap i j) = -basisCoeff z u :=
  z.map_swap (fun k => Pi.single (u k) 1) hne

noncomputable def overRing (z : Chains E R n) : (E → R) [⋀^Fin n]→ₗ[R] R :=
  interpolateAlt (basisCoeff z) (basisCoeff_swap z)

theorem overRing_single (z : Chains E R n) (u : Fin n → E) :
    overRing z (fun i => Pi.single (u i) 1) = basisCoeff z u :=
  interpolate_single _ _

omit [Fintype E] in
private theorem cons_single {K : Type} [Zero K] [One K] (j : E) (u : Fin n → E) :
    (fun i => Pi.single ((Fin.cons j u : Fin (n+1) → E) i) (1 : K)) =
      Fin.cons (α := fun _ => E → K) (Pi.single j 1) (fun i => Pi.single (u i) 1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem basisCoeff_boundary (g : E → R) (z : Chains E R (n+1)) (u : Fin n → E) :
    basisCoeff (boundary g z) u = ∑ j, g j * basisCoeff z (Fin.cons j u) := by
  simp [basisCoeff,boundary_apply,cons_single]

theorem overRing_boundary (g : E → R) (z : Chains E R (n+1)) :
    overRing (boundary g z) = (overRing z).curryLeft g := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R E)
  intro u
  change overRing (boundary g z) _ = (overRing z).curryLeft g _
  simp only [Pi.basisFun_apply, overRing_single, basisCoeff_boundary]
  have hg : g = ∑ j, g j • Pi.single j (1 : R) := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [hg, map_sum]
  let ev : ((E → R) [⋀^Fin n]→ₗ[R] R) →+ R :=
    { toFun := fun z => z (fun i => Pi.single (u i) 1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  change _ = ev (∑ j, _)
  rw [map_sum]
  simp only [map_smul]
  change _ = ∑ j, g j * overRing z (Fin.cons (Pi.single j 1) (fun i => Pi.single (u i) 1))
  apply Finset.sum_congr rfl
  intro j _
  rw [← cons_single, overRing_single]

noncomputable def complexVector : (E → ℂ) →ₗ[ℂ] (E → R) :=
  LinearMap.pi (fun i => (Algebra.linearMap ℂ R).comp (LinearMap.proj i))

noncomputable def overComplex (z : (E → R) [⋀^Fin n]→ₗ[R] R) : Chains E R n :=
  let Z : (E → R) [⋀^Fin n]→ₗ[ℂ] R :=
    ⟨z.toMultilinearMap.restrictScalars ℂ, z.map_eq_zero_of_eq'⟩
  Z.compLinearMap complexVector

omit [Fintype E] in
theorem overComplex_single (z : (E → R) [⋀^Fin n]→ₗ[R] R) (u : Fin n → E) :
    basisCoeff (overComplex z) u = z (fun i => Pi.single (u i) 1) := by
  change z _ = z _
  congr 1
  funext i j
  change algebraMap ℂ R (Pi.single (M := fun _ : E => ℂ) (u i) 1 j) = Pi.single (M := fun _ : E => R) (u i) 1 j
  by_cases hj : j = u i <;> simp [hj]

theorem overRing_overComplex (z : (E → R) [⋀^Fin n]→ₗ[R] R) : overRing (overComplex z) = z := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R E)
  intro u
  change overRing (overComplex z) _ = z _
  simp [Pi.basisFun_apply,overRing_single,overComplex_single]

theorem overComplex_overRing (z : Chains E R n) : overComplex (overRing z) = z := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ E)
  intro u
  change overComplex (overRing z) _ = z _
  simp only [Pi.basisFun_apply]
  exact (overComplex_single (overRing z) u).trans (overRing_single z u)

def logFrame (index pivot : E → D) (x : E → R) : (D → R) →ₗ[R] (E → R) where
  toFun v j := x j * (v (index j) - v (pivot j))
  map_add' v w := by ext j; simp; ring
  map_smul' c v := by ext j; simp; ring

theorem boundary_logFrame (index pivot : E → D) (x : E → R) (g : E → R) (G : D → R)
    (hg : ∀ j, x j * (G (index j) - G (pivot j)) = g j) (z : Chains E R (n+1)) :
    (overRing (boundary g z)).compLinearMap (logFrame index pivot x) =
    ((overRing z).compLinearMap (logFrame index pivot x)).curryLeft G := by
  rw [overRing_boundary, curryLeft_compLinearMap]
  rw [show (logFrame index pivot x) G = g from funext hg]

end Coordinates

/-! ### Part 4: Unified arbitrary-factor torus forms, cells, and diagonal primitive -/

section UnifiedTorus

variable {m : ℕ} {d : Fin m → ℕ}

abbrev Index (d : Fin m → ℕ) := ∀ i : Fin m, Fin (d i)
abbrev TupleCoord (d : Fin m → ℕ) := (i : Fin m) × Fin (d i)
abbrev ChartCoord (P : Index d) := {s : TupleCoord d // s.2 ≠ P s.1}

noncomputable def chartVars (P : Index d) (s : TupleCoord d) : MvPolynomial (ChartCoord P) ℂ :=
  if h : s.2 ≠ P s.1 then X ⟨s, h⟩ else 1

noncomputable def chartEquations (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (P : Index d)
    (s : ChartCoord P) : MvPolynomial (ChartCoord P) ℂ :=
  aeval (chartVars P) (G s.1) - X s * aeval (chartVars P) (G ⟨s.1.1, P s.1.1⟩)

def SimpleCharts (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) : Prop :=
  ∀ (P : Index d) (u : ChartCoord P → ℂ),
    (∀ s, eval u (chartEquations G P s) = 0) →
    (Matrix.of fun s t => eval u (pderiv t (chartEquations G P s))).det ≠ 0

def BlockHomogeneous (q : MvPolynomial (TupleCoord d) ℂ) (deg : Fin m → ℕ) : Prop :=
  ∀ l : Fin m, q.IsWeightedHomogeneous (fun s => if s.1 = l then 1 else 0) (deg l)

def SectionGrad (μ : ℕ) (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) : Prop :=
  ∀ (k : Fin m) (a : Fin (d k)),
    BlockHomogeneous (G ⟨k, a⟩) (fun l => if l = k then μ - 1 else μ)

private theorem block_weight_sum (l : Fin m) (a : TupleCoord d →₀ ℕ) :
    Finsupp.weight (fun s : TupleCoord d => if s.1 = l then (1 : ℕ) else 0) a =
      ∑ t : Fin (d l), a ⟨l, t⟩ := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem aeval_scale_weighted {R : Type} [CommRing R] [Algebra ℂ R]
    (q : MvPolynomial (TupleCoord d) ℂ) (deg : Fin m → ℕ) (hq : BlockHomogeneous q deg)
    (c : Fin m → R) (v : TupleCoord d → R) :
    aeval (fun s => c s.1 * v s) q = (∏ l : Fin m, (c l) ^ (deg l)) * aeval v q := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib]
  have hprod : (∏ s : TupleCoord d, (c s.1) ^ (a s)) = ∏ l : Fin m, (c l) ^ (deg l) := by
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro l _
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (block_weight_sum l a).symm.trans (hq l (mem_support_iff.mp ha))
  rw [hprod]
  ring

abbrev HomTorus (d : Fin m → ℕ) := AddMonoidAlgebra ℂ (TupleCoord d → ℤ)
abbrev TorusForm (d : Fin m → ℕ) (n : ℕ) :=
  (TupleCoord d → HomTorus d) [⋀^Fin n]→ₗ[HomTorus d] HomTorus d

noncomputable def weightUnit (w : TupleCoord d → ℤ) : (HomTorus d)ˣ where
  val := AddMonoidAlgebra.single w 1
  inv := AddMonoidAlgebra.single (-w) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl

private theorem weightUnit_add (w v : TupleCoord d → ℤ) :
    weightUnit (w + v) = weightUnit w * weightUnit v := by
  apply Units.ext
  change _ = AddMonoidAlgebra.single w 1 * AddMonoidAlgebra.single v 1
  rw [AddMonoidAlgebra.single_mul_single, one_mul]; rfl

private theorem weightUnit_neg (w : TupleCoord d → ℤ) :
    weightUnit (-w) = (weightUnit w)⁻¹ := Units.ext rfl

private theorem weightUnit_zsmul (k : ℤ) (w : TupleCoord d → ℤ) :
    weightUnit (k • w) = (weightUnit w) ^ k := by
  induction k using Int.induction_on with
  | zero => apply Units.ext; simp [weightUnit]; rfl
  | succ n ih =>
    rw [add_smul, one_smul, weightUnit_add, ih, zpow_add_one]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, weightUnit_add, weightUnit_neg, ih, zpow_sub_one]

private theorem weightUnit_sum {A : Type} (S : Finset A) (w : A → TupleCoord d → ℤ) :
    weightUnit (∑ j ∈ S, w j) = ∏ j ∈ S, weightUnit (w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => apply Units.ext; simp [weightUnit]; rfl
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, weightUnit_add, ih]

noncomputable def torusVariables (s : TupleCoord d) : (HomTorus d)ˣ := weightUnit (Pi.single s 1)

noncomputable def torusChart {R : Type} [CommRing R] (P : Index d) (t : TupleCoord d → Rˣ)
    (s : ChartCoord P) : R := ↑(t s.1 / t ⟨s.1.1, P s.1.1⟩)

private theorem torusChart_eval {R : Type} [CommRing R] [Algebra ℂ R]
    (P : Index d) (t : TupleCoord d → Rˣ) (s : TupleCoord d) :
    aeval (torusChart P t) (chartVars P s) = ↑((t ⟨s.1, P s.1⟩)⁻¹) * ↑(t s) := by
  by_cases h : s.2 = P s.1
  · obtain ⟨k, a⟩ := s; dsimp at h; subst h; simp [chartVars]
  · simp [chartVars, h, torusChart, div_eq_mul_inv, mul_comm]

noncomputable def logGradient {R : Type} [CommRing R] [Algebra ℂ R]
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (t : TupleCoord d → Rˣ)
    (s : TupleCoord d) : R :=
  aeval (fun j => (t j : R)) (G s) * ↑((t s)⁻¹)

noncomputable def scaleUnit {R : Type} [CommRing R] (μ : ℕ) (P : Index d)
    (t : TupleCoord d → Rˣ) (k : Fin m) : Rˣ :=
  (∏ l : Fin m, (t ⟨l, P l⟩)⁻¹ ^ μ) * t ⟨k, P k⟩

private theorem coe_scaleUnit_eq {R : Type} [CommRing R] (μ : ℕ) (hμ : 1 ≤ μ)
    (P : Index d) (t : TupleCoord d → Rˣ) (k : Fin m) :
    (scaleUnit μ P t k : R) =
      ∏ l : Fin m, (↑((t ⟨l, P l⟩)⁻¹) : R) ^ (if l = k then μ - 1 else μ) := by
  have hm : (∏ l : Fin m, (t ⟨l, P l⟩)⁻¹ ^ μ) =
      (t ⟨k, P k⟩)⁻¹ ^ μ * ∏ l ∈ Finset.univ.erase k, (t ⟨l, P l⟩)⁻¹ ^ μ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  have hpow : (t ⟨k, P k⟩)⁻¹ ^ μ * t ⟨k, P k⟩ = (t ⟨k, P k⟩)⁻¹ ^ (μ - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hμ
    simp [pow_succ, mul_assoc]
  have h1 : scaleUnit μ P t k =
      (t ⟨k, P k⟩)⁻¹ ^ (μ - 1) * ∏ l ∈ Finset.univ.erase k, (t ⟨l, P l⟩)⁻¹ ^ μ := by
    unfold scaleUnit
    rw [hm, mul_right_comm, hpow]
  rw [h1, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  simp [Finset.mem_erase.mp hl |>.1]

noncomputable def tensorFrameUnit {R : Type} [CommRing R] (μ : ℕ) (P : Index d)
    (t : TupleCoord d → Rˣ) (s : ChartCoord P) : Rˣ :=
  scaleUnit μ P t s.1.1 * t s.1

noncomputable def tensorLogFrame {R : Type} [CommRing R] (μ : ℕ) (P : Index d)
    (t : TupleCoord d → Rˣ) : (TupleCoord d → R) →ₗ[R] (ChartCoord P → R) :=
  logFrame Subtype.val (fun s => ⟨s.1.1, P s.1.1⟩) (fun s => (tensorFrameUnit μ P t s : R))

theorem tensorLogFrame_surjective {R : Type} [CommRing R] (μ : ℕ) (P : Index d)
    (t : TupleCoord d → Rˣ) : Function.Surjective (tensorLogFrame μ P t) := by
  intro w
  let v (s : TupleCoord d) : R :=
    if h : s.2 ≠ P s.1 then (↑(tensorFrameUnit μ P t ⟨s, h⟩)⁻¹ : R) * w ⟨s, h⟩ else 0
  refine ⟨v, ?_⟩
  funext s
  change (tensorFrameUnit μ P t s : R) * (v s.1 - v ⟨s.1.1, P s.1.1⟩) = w s
  simp [v, s.2, ← mul_assoc]

theorem tensorLogFrame_gradient {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : ℕ) (hμ : 1 ≤ μ) (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (hG : SectionGrad μ G) (P : Index d) (t : TupleCoord d → Rˣ) :
    tensorLogFrame μ P t (logGradient G t) = aeval (torusChart P t) ∘ chartEquations G P := by
  funext s
  change (tensorFrameUnit μ P t s : R) * (logGradient G t s.1 - logGradient G t ⟨s.1.1, P s.1.1⟩) =
    aeval (torusChart P t) (chartEquations G P s)
  have hcomp : (aeval (torusChart P t)).comp (aeval (chartVars P)) =
      aeval (fun z : TupleCoord d => (↑((t ⟨z.1, P z.1⟩)⁻¹) : R) * (t z : R)) := by
    ext z
    simp [torusChart_eval]
  have hG1 (a : Fin (d s.1.1)) :
      aeval (torusChart P t) (aeval (chartVars P) (G ⟨s.1.1, a⟩)) =
      (scaleUnit μ P t s.1.1 : R) * aeval (fun j => (t j : R)) (G ⟨s.1.1, a⟩) := by
    change ((aeval (torusChart P t)).comp (aeval (chartVars P))) (G ⟨s.1.1, a⟩) = _
    rw [hcomp]
    rw [aeval_scale_weighted (G ⟨s.1.1, a⟩) _ (hG s.1.1 a)
      (fun l => (↑((t ⟨l, P l⟩)⁻¹) : R)) (fun j => (t j : R)), coe_scaleUnit_eq μ hμ P t s.1.1]
  rw [chartEquations, map_sub, map_mul, aeval_X, hG1 s.1.2, hG1 (P s.1.1)]
  simp only [tensorFrameUnit, Units.val_mul, logGradient, torusChart, div_eq_mul_inv]
  have hu : (t s.1 : R) * (↑(t s.1)⁻¹ : R) = 1 := Units.mul_inv _
  calc
    ((scaleUnit μ P t s.1.1 : R) * (t s.1 : R)) *
        (aeval (fun j => (t j : R)) (G s.1) * ↑(t s.1)⁻¹ -
          aeval (fun j => (t j : R)) (G ⟨s.1.1, P s.1.1⟩) * ↑(t ⟨s.1.1, P s.1.1⟩)⁻¹)
      = (scaleUnit μ P t s.1.1 : R) * aeval (fun j => (t j : R)) (G s.1) * ((t s.1 : R) * ↑(t s.1)⁻¹) -
        ((t s.1 : R) * ↑(t ⟨s.1.1, P s.1.1⟩)⁻¹) *
          ((scaleUnit μ P t s.1.1 : R) * aeval (fun j => (t j : R)) (G ⟨s.1.1, P s.1.1⟩)) := by ring
    _ = _ := by rw [hu, mul_one]

theorem tensor_frame_boundary {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : ℕ) (hμ : 1 ≤ μ) (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (hG : SectionGrad μ G) (P : Index d) (t : TupleCoord d → Rˣ) {n : ℕ}
    (z : Chains (ChartCoord P) R (n+1)) :
    (overRing (boundary (aeval (torusChart P t) ∘ chartEquations G P) z)).compLinearMap
        (tensorLogFrame μ P t) =
      ((overRing z).compLinearMap (tensorLogFrame μ P t)).curryLeft (logGradient G t) := by
  apply boundary_logFrame
  exact congrFun (tensorLogFrame_gradient μ hμ G hG P t)

/-! #### Weight coordinates & chart images -/

noncomputable def chartDirection (P : Index d) (s : ChartCoord P) : TupleCoord d → ℤ :=
  Pi.single s.1 1 - Pi.single ⟨s.1.1, P s.1.1⟩ 1

noncomputable def expandWeight (P : Index d) : (ChartCoord P → ℤ) →+ (TupleCoord d → ℤ) where
  toFun a := ∑ s, a s • chartDirection P s
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

private theorem direction_at_free (P : Index d) (s j : ChartCoord P) :
    chartDirection P s j.1 = if j = s then 1 else 0 := by
  have hn : j.1 ≠ ⟨s.1.1, P s.1.1⟩ := by
    obtain ⟨⟨k, t⟩, hj⟩ := j
    rintro h; cases h; exact hj rfl
  simp [chartDirection, Pi.single_apply, hn, Subtype.ext_iff]

theorem expandWeight_free (P : Index d) (a : ChartCoord P → ℤ) (s : ChartCoord P) :
    expandWeight P a s.1 = a s := by
  simp [expandWeight, Finset.sum_apply, direction_at_free]

noncomputable def blockDegree (k : Fin m) : (TupleCoord d → ℤ) →+ ℤ where
  toFun w := ∑ j : Fin (d k), w ⟨k, j⟩
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private theorem blockDegree_single (k l : Fin m) (v : Fin (d l)) :
    blockDegree k (Pi.single ⟨l, v⟩ 1 : TupleCoord d → ℤ) = if l = k then 1 else 0 := by
  by_cases h : k = l
  · subst l; simp [blockDegree, Pi.single_apply]
  · have hn (j : Fin (d k)) : (⟨k, j⟩ : TupleCoord d) ≠ ⟨l, v⟩ :=
      fun he => h (congrArg Sigma.fst he)
    simp [blockDegree, hn, Ne.symm h]

theorem expandWeight_degree (P : Index d) (a : ChartCoord P → ℤ) (k : Fin m) :
    blockDegree k (expandWeight P a) = 0 := by
  change blockDegree k (∑ s, a s • chartDirection P s) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_zsmul, chartDirection, map_sub]
  obtain ⟨⟨l, v⟩, _⟩ := s
  simp only [blockDegree_single, sub_self, smul_zero]

theorem weight_ext_chart (P : Index d) {a w : TupleCoord d → ℤ}
    (hd : ∀ k, blockDegree k a = blockDegree k w)
    (hs : ∀ s : ChartCoord P, a s.1 = w s.1) : a = w := by
  funext ⟨k, j⟩
  by_cases hj : j = P k
  · subst j
    have he := hd k
    change (∑ j, a ⟨k, j⟩) = ∑ j, w ⟨k, j⟩ at he
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (P k)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (P k))] at he
    have hh : (∑ j ∈ Finset.univ.erase (P k), a ⟨k, j⟩) =
        ∑ j ∈ Finset.univ.erase (P k), w ⟨k, j⟩ :=
      Finset.sum_congr rfl fun j hj => hs ⟨⟨k, j⟩, (Finset.mem_erase.mp hj).1⟩
    omega
  · exact hs ⟨⟨k, j⟩, hj⟩

noncomputable def chartToTorus (P : Index d) (J : Finset (ChartCoord P)) :
    ChartLaurent J →ₐ[ℂ] HomTorus d :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ ((expandWeight P).comp (chartWeights J).subtype)

theorem chartToTorus_injective (P : Index d) (J : Finset (ChartCoord P)) :
    Function.Injective (chartToTorus P J) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a w h
  apply Subtype.ext
  funext s
  exact ((expandWeight_free P a.1 s).symm.trans (congrFun h s.1)).trans (expandWeight_free P w.1 s)

theorem chartPolyMap_torus (P : Index d) (J : Finset (ChartCoord P)) :
    (chartToTorus P J).comp (chartPolyMap J) = MvPolynomial.aeval (torusChart P torusVariables) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.X, chartPoly_single]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (expandWeight P (polyWeight J (Finsupp.single s 1)).1) (1 : ℂ) =
    AddMonoidAlgebra.single (Pi.single s.1 1) 1 * AddMonoidAlgebra.single (-(Pi.single ⟨s.1.1, P s.1.1⟩ 1)) 1
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  change (∑ j, ((Finsupp.single s 1 j : ℕ) : ℤ) • chartDirection P j) = _
  rw [Finset.sum_eq_single s]
  · simp [chartDirection, sub_eq_add_neg]
  · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
  · simp

noncomputable def chartTwist (μ : ℕ) (P : Index d) : (HomTorus d)ˣ :=
  ∏ k : Fin m, (torusVariables ⟨k, P k⟩) ^ μ

noncomputable def chartImageMap (μ : ℕ) (P : Index d) (J : Finset (ChartCoord P))
    {n : ℕ} (z : Chains (ChartCoord P) (ChartLaurent J) n) : TorusForm d n :=
  (chartTwist μ P : HomTorus d) • (overRing (changeCoeff (chartToTorus P J) z)).compLinearMap
    (tensorLogFrame μ P torusVariables)

theorem chartImageMap_injective (μ : ℕ) (P : Index d) (J : Finset (ChartCoord P)) (n : ℕ) :
    Function.Injective (chartImageMap μ P J (n := n)) := by
  intro z w h
  have hh := congrArg (fun F : TorusForm d n => (↑(chartTwist μ P)⁻¹ : HomTorus d) • F) h
  simp only [chartImageMap, ← mul_smul, Units.inv_mul, one_smul] at hh
  have he : overRing (changeCoeff (chartToTorus P J) z) = overRing (changeCoeff (chartToTorus P J) w) := by
    ext1 v
    choose v' hv using fun j => tensorLogFrame_surjective μ P torusVariables (v j)
    have eq := congrArg (fun F : TorusForm d n => F v') hh
    simpa only [AlternatingMap.compLinearMap_apply, Function.comp_def, hv] using eq
  have hc := congrArg overComplex he
  rw [overComplex_overRing, overComplex_overRing] at hc
  ext1 u
  exact chartToTorus_injective P J (DFunLike.congr_fun hc u)

theorem chartImage_boundary (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ}
    (z : Chains (ChartCoord P) (ChartLaurent J) (n+1)) :
    chartImageMap μ P J (boundary (chartPolyMap J ∘ chartEquations G P) z) =
      (chartImageMap μ P J z).curryLeft (logGradient G torusVariables) := by
  have hg : chartToTorus P J ∘ (chartPolyMap J ∘ chartEquations G P) =
      MvPolynomial.aeval (torusChart P torusVariables) ∘ chartEquations G P := by
    funext j
    exact DFunLike.congr_fun (chartPolyMap_torus P J) _
  simp only [chartImageMap, change_boundary, hg, tensor_frame_boundary μ hμ G hG, curryLeft_smul, LinearMap.smul_apply]

theorem chartLaurent_exact (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (hs : SimpleCharts G) (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ}
    (z : Chains (ChartCoord P) (ChartLaurent J) (n+1))
    (hz : boundary (chartPolyMap J ∘ chartEquations G P) z = 0) :
    ∃ w, boundary (chartPolyMap J ∘ chartEquations G P) w = z := by
  let := (chartPolyMap J).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (ChartCoord P) ℂ) (ChartLaurent J) :=
    IsScalarTower.of_algebraMap_eq fun c => ((chartPolyMap J).commutes c).symm
  have := chartLaurent_isLocalization J
  let f : MvPolynomial (ChartCoord P) ℂ := ∏ j ∈ J, X j
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => X_ne_zero j)
  exact localized_exact (Submonoid.powers f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
    (chartEquations G P) (fun y hy => affine_koszul_exact _ (hs P) y hy) z hz

theorem chartImage_exact (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hs : SimpleCharts G) (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ}
    {z : TorusForm d (n+1)} (him : z ∈ Set.range (chartImageMap μ P J))
    (hz : z.curryLeft (logGradient G torusVariables) = 0) :
    ∃ w ∈ Set.range (chartImageMap μ P J), w.curryLeft (logGradient G torusVariables) = z := by
  obtain ⟨u, rfl⟩ := him
  rw [← chartImage_boundary μ hμ G hG] at hz
  have hzero : chartImageMap μ P J (0 : Chains (ChartCoord P) (ChartLaurent J) n) = 0 := by
    ext1 v
    change (↑(chartTwist μ P) : HomTorus d) * interpolate (basisCoeff (changeCoeff (chartToTorus P J) (0 : Chains (ChartCoord P) (ChartLaurent J) n))) _ = 0
    simp [interpolate_apply, basisCoeff, changeCoeff]
  have hu := chartImageMap_injective μ P J n (hz.trans hzero.symm)
  obtain ⟨v, hv⟩ := chartLaurent_exact G hs P J u hu
  exact ⟨_, ⟨v, rfl⟩, (chartImage_boundary μ hμ G hG P J v).symm.trans (congrArg _ hv)⟩

/-! #### Translated weights, horizontality, and pivot-independent characterization -/

private theorem expandWeight_iff (P : Index d) (J : Finset (ChartCoord P))
    (t w : TupleCoord d → ℤ) :
    (∃ a : chartWeights J, t + expandWeight P a.1 = w) ↔
      (∀ k, blockDegree k w = blockDegree k t) ∧
      ∀ s : ChartCoord P, s ∉ J → t s.1 ≤ w s.1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun k => by rw [map_add, expandWeight_degree, add_zero],
      fun s hs => by simp only [Pi.add_apply, expandWeight_free, le_add_iff_nonneg_right]; exact a.2 s hs⟩
  · rintro ⟨hd, hs⟩
    let a : chartWeights J := ⟨fun s => w s.1 - t s.1, fun s hj => sub_nonneg.mpr (hs s hj)⟩
    refine ⟨a, weight_ext_chart P (fun k => ?_) (fun s => ?_)⟩
    · rw [map_add, expandWeight_degree, add_zero, hd]
    · simp [expandWeight_free, a]

theorem translated_chart_iff (P : Index d) (J : Finset (ChartCoord P))
    (t : TupleCoord d → ℤ) (f : HomTorus d) :
    (∃ z, (↑(weightUnit t) : HomTorus d) * chartToTorus P J z = f) ↔
    ∀ w ∈ f.coeff.support, (∀ k, blockDegree k w = blockDegree k t) ∧
      ∀ s : ChartCoord P, s ∉ J → t s.1 ≤ w s.1 := by
  classical
  let mono (w : TupleCoord d → ℤ) (c : ℂ) : HomTorus d := AddMonoidAlgebra.single w c
  have mapSingle (a : chartWeights J) (c : ℂ) : (↑(weightUnit t) : HomTorus d) *
      chartToTorus P J (AddMonoidAlgebra.single a c) = mono (t + expandWeight P a.1) c := by
    change AddMonoidAlgebra.single t 1 * AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single a c) = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]; rfl
  constructor
  · rintro ⟨z, rfl⟩
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add z z' hz hz' =>
      rw [map_add, mul_add]
      intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hz w h
      · exact hz' w h
    | single a c =>
      rw [mapSingle]
      intro w hw
      have hh := Finsupp.support_single_subset (a := t + expandWeight P a.1) (b := c) hw
      rw [Finset.mem_singleton] at hh
      subst w
      exact (expandWeight_iff P J t _).mp ⟨a, rfl⟩
  · intro hf
    have hh (w : {w // w ∈ f.coeff.support}) := (expandWeight_iff P J t w.1).mpr (hf w w.2)
    choose a ha using hh
    refine ⟨∑ w : {w // w ∈ f.coeff.support}, AddMonoidAlgebra.single (a w) (f.coeff w.1), ?_⟩
    rw [map_sum, Finset.mul_sum]
    simp_rw [mapSingle, ha]
    change (∑ w : {w // w ∈ f.coeff.support}, AddMonoidAlgebra.single w.1 (f.coeff w.1)) = f
    apply AddMonoidAlgebra.coeff_injective
    rw [Finset.univ_eq_attach, Finset.sum_attach f.coeff.support (fun w => AddMonoidAlgebra.single w (f.coeff w))]
    simpa only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.sum] using Finsupp.sum_single f.coeff

noncomputable def offPivot (P : Index d) :
    (ChartCoord P → HomTorus d) →ₗ[HomTorus d] (TupleCoord d → HomTorus d) where
  toFun v s := if h : s.2 ≠ P s.1 then v ⟨s, h⟩ else 0
  map_add' v w := by funext s; by_cases h : s.2 = P s.1 <;> simp [h]
  map_smul' c v := by funext s; by_cases h : s.2 = P s.1 <;> simp [h]

noncomputable def recenter (P : Index d) (v : TupleCoord d → HomTorus d)
    (s : ChartCoord P) := v s.1 - v ⟨s.1.1, P s.1.1⟩

private theorem offPivot_recenter (P : Index d) (v : TupleCoord d → HomTorus d)
    (s : TupleCoord d) : offPivot P (recenter P v) s = v s - v ⟨s.1, P s.1⟩ := by
  by_cases hj : s.2 = P s.1
  · obtain ⟨k, j⟩ := s; dsimp at hj; subst j; simp [offPivot]
  · simp [offPivot, recenter, hj]

def Horizontal {n : ℕ} (F : TorusForm d n) : Prop :=
  ∀ (P : Index d) v, F v = F (fun j => offPivot P (recenter P (v j)))

theorem chartImage_horizontal (μ : ℕ) (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ}
    (z : Chains (ChartCoord P) (ChartLaurent J) n) : Horizontal (chartImageMap μ P J z) := by
  intro Q v
  have he (j : Fin n) : tensorLogFrame μ P torusVariables (v j) =
      tensorLogFrame μ P torusVariables (offPivot Q (recenter Q (v j))) := by
    funext s
    simp only [tensorLogFrame, logFrame, LinearMap.coe_mk, AddHom.coe_mk]
    rw [offPivot_recenter Q (v j) s.1, offPivot_recenter Q (v j) ⟨s.1.1, P s.1.1⟩]
    ring
  simp only [chartImageMap, AlternatingMap.smul_apply, compLinearMap_apply, ← he]

private theorem offPivot_single (P : Index d) (j : ChartCoord P) :
    offPivot P (Pi.single j 1) = Pi.single j.1 1 := by
  funext s
  by_cases h : s = j.1
  · subst s; simp [offPivot, j.2]
  · simp only [offPivot, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne h]
    split
    · rename_i he
      exact Pi.single_eq_of_ne (show (⟨s, he⟩ : ChartCoord P) ≠ j from fun hh => h (congrArg Subtype.val hh)) _
    · rfl

theorem horizontal_ext (P : Index d) {n : ℕ} {F G : TorusForm d n}
    (hF : Horizontal F) (hG : Horizontal G)
    (h : ∀ u : Fin n → ChartCoord P, F (fun j => Pi.single (u j).1 1) =
      G (fun j => Pi.single (u j).1 1)) : F = G := by
  have he : F.compLinearMap (offPivot P) = G.compLinearMap (offPivot P) := by
    apply AlternatingMap.coe_multilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun (HomTorus d) (ChartCoord P))
    intro u
    change F _ = G _
    simpa only [Pi.basisFun_apply, Function.comp_def, offPivot_single] using h u
  ext1 v
  rw [hF P v, hG P v]
  exact DFunLike.congr_fun he (fun j => recenter P (v j))

noncomputable def componentUnit (μ : ℕ) (P : Index d) {n : ℕ} (u : Fin n → ChartCoord P) : (HomTorus d)ˣ :=
  chartTwist μ P * ∏ j, tensorFrameUnit μ P torusVariables (u j)

private theorem tensorLogFrame_single (μ : ℕ) (P : Index d) (j : ChartCoord P) :
    tensorLogFrame μ P torusVariables (Pi.single j.1 1) =
      (tensorFrameUnit μ P torusVariables j : HomTorus d) • Pi.single j 1 := by
  funext s
  have hp : (⟨s.1.1, P s.1.1⟩ : TupleCoord d) ≠ j.1 := by
    obtain ⟨⟨k, t⟩, ht⟩ := j
    rintro h; cases h; exact ht rfl
  change (tensorFrameUnit μ P torusVariables s : HomTorus d) *
    (Pi.single (M := fun _ : TupleCoord d => HomTorus d) j.1 1 s.1 -
     Pi.single (M := fun _ : TupleCoord d => HomTorus d) j.1 1 ⟨s.1.1, P s.1.1⟩) = _
  rw [Pi.single_eq_of_ne hp, sub_zero]
  by_cases h : s = j
  · subst s; simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Subtype.coe_ne_coe.mpr h)]

theorem chartImage_component (μ : ℕ) (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ}
    (z : Chains (ChartCoord P) (ChartLaurent J) n) (u : Fin n → ChartCoord P) :
    chartImageMap μ P J z (fun j => Pi.single (u j).1 1) =
      (componentUnit μ P u : HomTorus d) * chartToTorus P J (basisCoeff z u) := by
  simp only [chartImageMap, AlternatingMap.smul_apply, compLinearMap_apply,
    tensorLogFrame_single, AlternatingMap.map_smul_univ, overRing_single, componentUnit,
    Units.val_mul, Units.coe_prod, smul_eq_mul, mul_assoc]
  rfl

theorem chartImage_iff (μ : ℕ) (P : Index d) (J : Finset (ChartCoord P)) {n : ℕ} (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap μ P J) ↔ Horizontal F ∧
      ∀ u : Fin n → ChartCoord P, ∃ c : ChartLaurent J,
        (↑(componentUnit μ P u) : HomTorus d) * chartToTorus P J c =
          F (fun j => Pi.single (u j).1 1) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨chartImage_horizontal μ P J z, fun u => ⟨_, (chartImage_component μ P J z u).symm⟩⟩
  · rintro ⟨hF, h⟩
    choose c hc using h
    have skew (u : Fin n → ChartCoord P) (j k : Fin n) (hjk : j ≠ k) :
        c (u ∘ Equiv.swap j k) = -c u := by
      apply chartToTorus_injective P J
      apply (componentUnit μ P u).isUnit.mul_left_cancel
      rw [map_neg, mul_neg, hc]
      have he : componentUnit μ P (u ∘ Equiv.swap j k) = componentUnit μ P u := by
        unfold componentUnit
        congr 1
        exact Equiv.prod_comp (Equiv.swap j k) (fun j => tensorFrameUnit μ P torusVariables (u j))
      rw [← he, hc]
      exact F.map_swap (fun j => Pi.single (u j).1 1) hjk
    let z := overComplex (interpolateAlt c skew)
    refine ⟨z, horizontal_ext P (chartImage_horizontal μ P J z) hF ?_⟩
    intro u
    rw [chartImage_component, ← hc]
    congr 2
    exact (overComplex_single _ u).trans (interpolate_single _ _)

/-! #### Unified frame weights and degree invariants -/

noncomputable def pivotWeight (P : Index d) (k : Fin m) : TupleCoord d → ℤ :=
  Pi.single ⟨k, P k⟩ 1

noncomputable def twistWeight (μ : ℕ) (P : Index d) : TupleCoord d → ℤ :=
  ∑ k : Fin m, (μ : ℤ) • pivotWeight P k

noncomputable def frameWeight (μ : ℕ) (P : Index d) (s : ChartCoord P) : TupleCoord d → ℤ :=
  Pi.single s.1 1 + pivotWeight P s.1.1 - ∑ l : Fin m, (μ : ℤ) • pivotWeight P l

noncomputable def componentWeight (μ : ℕ) (P : Index d) {n : ℕ}
    (u : Fin n → ChartCoord P) : TupleCoord d → ℤ :=
  twistWeight μ P + ∑ j, frameWeight μ P (u j)

theorem wTwist (μ : ℕ) (P : Index d) : weightUnit (twistWeight μ P) = chartTwist μ P := by
  unfold twistWeight chartTwist
  rw [weightUnit_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [weightUnit_zsmul, zpow_natCast]
  rfl

private theorem wFrame (μ : ℕ) (P : Index d) (s : ChartCoord P) :
    weightUnit (frameWeight μ P s) = tensorFrameUnit μ P torusVariables s := by
  unfold frameWeight tensorFrameUnit scaleUnit
  rw [sub_eq_add_neg, weightUnit_add, weightUnit_add, weightUnit_neg, weightUnit_sum]
  simp_rw [weightUnit_zsmul, zpow_natCast]
  have hinv : (∏ x : Fin m, weightUnit (pivotWeight P x) ^ μ)⁻¹ =
      ∏ x : Fin m, (weightUnit (pivotWeight P x))⁻¹ ^ μ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro l _; rw [inv_pow]
  rw [hinv]
  change torusVariables s.1 * torusVariables ⟨s.1.1, P s.1.1⟩ *
    (∏ x : Fin m, (torusVariables ⟨x, P x⟩)⁻¹ ^ μ) =
    (∏ x : Fin m, (torusVariables ⟨x, P x⟩)⁻¹ ^ μ) * torusVariables ⟨s.1.1, P s.1.1⟩ * torusVariables s.1
  ac_rfl

theorem weightUnit_component (μ : ℕ) (P : Index d) {n : ℕ} (u : Fin n → ChartCoord P) :
    weightUnit (componentWeight μ P u) = componentUnit μ P u := by
  rw [componentWeight, weightUnit_add, weightUnit_sum, wTwist, componentUnit]
  simp_rw [wFrame]

theorem componentWeight_free (μ : ℕ) (P : Index d) {n : ℕ}
    (u : Fin n → ChartCoord P) (s : ChartCoord P) :
    componentWeight μ P u s.1 = ∑ j, if u j = s then (1 : ℤ) else 0 := by
  have hn (k : Fin m) : s.1 ≠ ⟨k, P k⟩ := by
    obtain ⟨⟨l, v⟩, hv⟩ := s
    rintro h; cases h; exact hv rfl
  have hp (k) : pivotWeight P k s.1 = 0 := Pi.single_eq_of_ne (hn k) _
  simp only [componentWeight, twistWeight, frameWeight, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, hp, smul_zero, Finset.sum_const_zero, zero_add, add_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all [← Subtype.ext_iff, eq_comm]

def countAt {n : ℕ} (u : Fin n → TupleCoord d) (s : TupleCoord d) : ℤ :=
  ∑ j, if u j = s then 1 else 0

def countBlock {n : ℕ} (u : Fin n → TupleCoord d) (k : Fin m) : ℕ :=
  (Finset.univ.filter (fun j => (u j).1 = k)).card

def componentDegree (μ : ℕ) {n : ℕ} (u : Fin n → TupleCoord d) (k : Fin m) : ℤ :=
  (μ : ℤ) + 2 * (countBlock u k : ℤ) - (μ : ℤ) * (n : ℤ)

theorem componentWeight_degree (μ : ℕ) (P : Index d) {n : ℕ}
    (u : Fin n → ChartCoord P) (k : Fin m) :
    blockDegree k (componentWeight μ P u) = componentDegree μ (fun j => (u j).1) k := by
  have htw : blockDegree k (twistWeight μ P) = (μ : ℤ) := by
    unfold twistWeight pivotWeight
    rw [map_sum]
    simp_rw [map_zsmul, blockDegree_single]
    simp
  have hfr (j : Fin n) : blockDegree k (frameWeight μ P (u j)) =
      (if (u j).1.1 = k then (2 : ℤ) else 0) - (μ : ℤ) := by
    unfold frameWeight pivotWeight
    rw [map_sub, map_add, map_sum]
    simp_rw [map_zsmul, blockDegree_single]
    obtain ⟨⟨l, v⟩, _⟩ := u j
    simp only [blockDegree_single, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  unfold componentWeight componentDegree
  rw [map_add, map_sum, htw]
  simp_rw [hfr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hcnt : (∑ j : Fin n, if (u j).1.1 = k then (2 : ℤ) else 0) =
      2 * (countBlock (fun j => (u j).1) k : ℤ) := by
    unfold countBlock
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp
  rw [hcnt]
  ring

def WeightAllowed (μ : ℕ) (D : Set (TupleCoord d)) {n : ℕ}
    (u : Fin n → TupleCoord d) (w : TupleCoord d → ℤ) : Prop :=
  (∀ k, blockDegree k w = componentDegree μ u k) ∧
  ∀ s, s ∉ D → countAt u s ≤ w s

noncomputable def inverted (D : Set (TupleCoord d)) (P : Index d) : Finset (ChartCoord P) :=
  by classical exact Finset.univ.filter (fun s => s.1 ∈ D)

private theorem free_weight_iff (μ : ℕ) (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k, (⟨k, P k⟩ : TupleCoord d) ∈ D) {n : ℕ}
    (u : Fin n → ChartCoord P) (w : TupleCoord d → ℤ) :
    WeightAllowed μ D (fun j => (u j).1) w ↔
      (∀ k, blockDegree k w = blockDegree k (componentWeight μ P u)) ∧
      ∀ s : ChartCoord P, s ∉ inverted D P → componentWeight μ P u s.1 ≤ w s.1 := by
  classical
  simp only [WeightAllowed, componentWeight_degree, componentWeight_free, countAt,
    inverted, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, hs⟩
    exact ⟨hd, fun s hh => by simpa only [Subtype.ext_iff] using hs s.1 hh⟩
  · rintro ⟨hd, hs⟩
    refine ⟨hd, fun s hsn => ?_⟩
    have hh : s.2 ≠ P s.1 := by
      obtain ⟨k, v⟩ := s
      intro he; change v = P k at he; subst v; exact hsn (hP k)
    simpa only [Subtype.ext_iff] using hs ⟨s, hh⟩ hsn

theorem chartImage_iff_free_weights (μ : ℕ) (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k, (⟨k, P k⟩ : TupleCoord d) ∈ D) {n : ℕ} (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap μ P (inverted D P)) ↔ Horizontal F ∧
      ∀ (u : Fin n → ChartCoord P) w, w ∈ (F (fun j => Pi.single (u j).1 1)).coeff.support →
        WeightAllowed μ D (fun j => (u j).1) w := by
  rw [chartImage_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  rw [← weightUnit_component, translated_chart_iff]
  exact forall_congr' (fun w => imp_congr_right (fun _ => (free_weight_iff μ D P hP u w).symm))

noncomputable def sample {n : ℕ} (F : TorusForm d n) (u : Fin n → TupleCoord d) : HomTorus d :=
  F (fun j => Pi.single (u j) 1)

private def entry (P : Index d) (s : TupleCoord d) (j : ChartCoord P) : ℂ :=
  (if j.1 = s then 1 else 0) - (if (⟨j.1.1, P j.1.1⟩ : TupleCoord d) = s then 1 else 0)

private theorem free_expansion (P : Index d) {n : ℕ} (F : TorusForm d n) (hF : Horizontal F)
    (u : Fin n → TupleCoord d) :
    sample F u = ∑ v : Fin n → ChartCoord P, (∏ j, entry P (u j) (v j)) • sample F (fun j => (v j).1) := by
  let G := F.compLinearMap (offPivot P)
  let a (j : Fin n) := recenter P (Pi.single (u j) 1)
  have he (j : Fin n) (s : ChartCoord P) : a j s = algebraMap ℂ (HomTorus d) (entry P (u j) s) := by
    by_cases h : s.1 = u j <;> by_cases hp : (⟨s.1.1, P s.1.1⟩ : TupleCoord d) = u j <;>
      simp [a, recenter, entry, h, hp] <;> rfl
  have hv (v : Fin n → ChartCoord P) :
      basisCoeff (overComplex G) v = sample F (fun j => (v j).1) := by
    rw [overComplex_single]
    simp [G, sample, offPivot_single]
  calc
    sample F u = G a := hF P _
    _ = overRing (overComplex G) a := by rw [overRing_overComplex]
    _ = ∑ v : Fin n → ChartCoord P, (∏ j, a j (v j)) * basisCoeff (overComplex G) v :=
      interpolate_apply _ _
    _ = _ := by simp only [he, ← map_prod, hv, Algebra.smul_def]

private theorem sample_witness (P : Index d) {n : ℕ} (F : TorusForm d n) (hF : Horizontal F)
    (u : Fin n → TupleCoord d) (w : TupleCoord d → ℤ) (hn : w ∈ (sample F u).coeff.support) :
    ∃ v : Fin n → ChartCoord P, w ∈ (sample F (fun j => (v j).1)).coeff.support ∧
      ∀ j, u j = (v j).1 ∨ u j = ⟨(v j).1.1, P (v j).1.1⟩ := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hn
  rw [free_expansion P F hF u, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : w ∈ (sample F (fun j => (v j).1)).coeff.support
  · obtain ⟨j, ha, hb⟩ := h v hv
    have hz : entry P (u j) (v j) = 0 := by simp [entry, ha.symm, hb.symm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_smul]
    rfl
  · simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hv, smul_zero]

theorem chartImage_iff_weights (μ : ℕ) (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k, (⟨k, P k⟩ : TupleCoord d) ∈ D) {n : ℕ} (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap μ P (inverted D P)) ↔ Horizontal F ∧
      ∀ (u : Fin n → TupleCoord d) w, w ∈ (sample F u).coeff.support → WeightAllowed μ D u w := by
  rw [chartImage_iff_free_weights μ D P hP F]
  apply and_congr_right
  intro hF
  constructor
  · intro h u w hn
    obtain ⟨v, hv, he⟩ := sample_witness P F hF u w hn
    obtain ⟨hd, hs⟩ := h v w hv
    have hk (j : Fin n) : (u j).1 = (v j).1.1 := by rcases he j with h | h <;> rw [h]
    have hcb (k : Fin m) : countBlock u k = countBlock (fun j => (v j).1) k := by
      unfold countBlock; congr 1; ext j; simp [hk j]
    refine ⟨fun k => (hd k).trans (by unfold componentDegree; rw [hcb k]), ?_⟩
    intro s hsn
    apply le_trans _ (hs s hsn)
    apply Finset.sum_le_sum
    intro j _
    rcases he j with h | h
    · simp [h]
    · have hne : (⟨(v j).1.1, P (v j).1.1⟩ : TupleCoord d) ≠ s :=
        fun he => hsn (he ▸ hP _)
      simp [h, hne]
      split <;> decide
  · exact fun h u w hw => h _ w hw

/-! #### Multi-factor sections, boxes, cells, and double complex -/

noncomputable def sections (μ : ℕ) (D : Set (TupleCoord d)) (n : ℕ) : AddSubgroup (TorusForm d n) where
  carrier := {F | Horizontal F ∧ ∀ u w, w ∈ (sample F u).coeff.support → WeightAllowed μ D u w}
  zero_mem' := ⟨fun _ _ => rfl, by simp [sample]⟩
  add_mem' := by
    rintro F G ⟨hF, hS⟩ ⟨hG, hT⟩
    refine ⟨fun P v => by simp only [AlternatingMap.add_apply, hF P v, hG P v], fun u w h => ?_⟩
    change w ∈ ((sample F u).coeff + (sample G u).coeff).support at h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hS u w) (hT u w)
  neg_mem' := by
    rintro F ⟨hF, hS⟩
    refine ⟨fun P v => by simp only [AlternatingMap.neg_apply, hF P v], fun u w h => hS u w ?_⟩
    simpa [sample] using h

private theorem sections_mono {μ n : ℕ} {D D' : Set (TupleCoord d)} (h : D ⊆ D') :
    sections μ D n ≤ sections μ D' n := by
  rintro F ⟨hF, hW⟩
  refine ⟨hF, fun u w hw => ?_⟩
  obtain ⟨hd, hs⟩ := hW u w hw
  exact ⟨hd, fun s hsn => hs s (fun he => hsn (h he))⟩

abbrev BoxList (d : Fin m → ℕ) := MultiList (fun i : Fin m => Fin (d i))

def box (L : BoxList d) : Set (TupleCoord d) := {s | s.2 ∈ L s.1}

private theorem box_mono {L L' : BoxList d} (h : ∀ i, L i ⊆ L' i) : box L ⊆ box L' :=
  fun s hs => h s.1 hs

private theorem box_update_mono (L : BoxList d) (i : Fin m) {xs : List (Fin (d i))}
    (hxs : xs ⊆ L i) : box (Function.update L i xs) ⊆ box L := by
  apply box_mono
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hxs
  · simp [Function.update_of_ne hj]

private noncomputable def pickBoxPivot (L : BoxList d) (hL : ∀ i, L i ≠ []) : Index d :=
  fun i => (L i).head (hL i)

private theorem pickBoxPivot_mem (L : BoxList d) (hL : ∀ i, L i ≠ []) (k : Fin m) :
    (⟨k, pickBoxPivot L hL k⟩ : TupleCoord d) ∈ box L :=
  List.head_mem (hL k)

theorem sections_exact (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hs : SimpleCharts G) (L : BoxList d) (hL : ∀ i, L i ≠ []) {n : ℕ}
    (F : TorusForm d (n+1)) (hF : F ∈ sections μ (box L) (n+1))
    (h : F.curryLeft (logGradient G torusVariables) = 0) :
    ∃ H ∈ sections μ (box L) (n+2), H.curryLeft (logGradient G torusVariables) = F := by
  let P := pickBoxPivot L hL
  have hp := pickBoxPivot_mem L hL
  obtain ⟨H, hH, hh⟩ := chartImage_exact μ hμ G hG hs P (inverted (box L) P)
    ((chartImage_iff_weights μ (box L) P hp F).mpr hF) h
  exact ⟨H, (chartImage_iff_weights μ (box L) P hp H).mp hH, hh⟩

abbrev CellData (d : Fin m → ℕ) (n : ℕ) := BoxList d → TorusForm d n

noncomputable def cells (μ : ℕ) (d : Fin m → ℕ) (n q : ℕ) : AddSubgroup (CellData d n) where
  carrier := {f | (∀ L, f L ∈ sections μ (box L) n) ∧
    ∀ L, f L ≠ 0 → (∀ i, L i ≠ []) ∧ (∑ i : Fin m, (L i).length) = q + m}
  zero_mem' := ⟨fun _ => AddSubgroup.zero_mem _, fun _ h => (h rfl).elim⟩
  add_mem' := by
    rintro f g ⟨hf, hs⟩ ⟨hg, ht⟩
    refine ⟨fun L => AddSubgroup.add_mem _ (hf L) (hg L), fun L hn => ?_⟩
    by_cases h : f L = 0
    · exact ht L (fun he => hn (by simp [Pi.add_apply, h, he]))
    · exact hs L h
  neg_mem' := by
    rintro f ⟨hf, hs⟩
    exact ⟨fun L => AddSubgroup.neg_mem _ (hf L), fun L hn => hs L (fun he => hn (by simp [he]))⟩

theorem multiDelta_cells {μ n q : ℕ} {f : CellData d n} (hf : f ∈ cells μ d n q) :
    multiDelta f ∈ cells μ d n (q + 1) := by
  obtain ⟨hm, hs⟩ := hf
  have hempty (L : BoxList d) (i : Fin m) (hi : L i = []) : f L = 0 :=
    by_contra fun he => (hs L he).1 i hi
  refine ⟨?_, ?_⟩
  · intro L
    unfold multiDelta
    apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.zsmul_mem
    exact faces_mem _ _ (fun xs hxs _ => sections_mono (box_update_mono L i hxs) (hm _))
  · intro L hn
    refine ⟨?_, ?_⟩
    · intro k hk
      apply hn
      unfold multiDelta
      apply Finset.sum_eq_zero
      intro i _
      by_cases hik : i = k
      · subst hik; simp [hk, faces]
      · have h0 : faces (fun xs => f (Function.update L i xs)) (L i) =
            faces (fun _ => (0 : TorusForm d n)) (L i) :=
          faces_congr_length _ _ _ (fun xs _ => hempty _ k (by simp [Function.update_of_ne (Ne.symm hik), hk]))
        rw [h0, faces_zero, smul_zero]
    · by_contra hbad
      apply hn
      unfold multiDelta
      apply Finset.sum_eq_zero
      intro i _
      have h0 : faces (fun xs => f (Function.update L i xs)) (L i) =
          faces (fun _ => (0 : TorusForm d n)) (L i) := by
        apply faces_congr_length
        intro xs hxs
        by_contra hne
        have hlen := (hs (Function.update L i xs) hne).2
        have hsum : (∑ j : Fin m, (Function.update L i xs j).length) + 1 =
            ∑ j : Fin m, (L j).length := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => (L j).length) (Finset.mem_univ i)]
          have hrest : (∑ j ∈ Finset.univ.erase i, (Function.update L i xs j).length) =
              ∑ j ∈ Finset.univ.erase i, (L j).length :=
            Finset.sum_congr rfl (fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1])
          rw [hrest, Function.update_self]
          omega
        omega
      rw [h0, faces_zero, smul_zero]

noncomputable def cechDiff (μ : ℕ) (d : Fin m → ℕ) (r q : ℕ) :
    cells μ d r q →+ cells μ d r (q + 1) where
  toFun f := ⟨multiDelta f.1, multiDelta_cells f.2⟩
  map_zero' := Subtype.ext multiDelta_zero
  map_add' f g := Subtype.ext (multiDelta_add f.1 g.1)

private theorem sections_boundary (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (L : BoxList d) (hL : ∀ i, L i ≠ []) {r : ℕ}
    {F : TorusForm d (r+1)} (hf : F ∈ sections μ (box L) (r+1)) :
    F.curryLeft (logGradient G torusVariables) ∈ sections μ (box L) r := by
  let P := pickBoxPivot L hL
  have hp := pickBoxPivot_mem L hL
  obtain ⟨v, rfl⟩ := (chartImage_iff_weights μ (box L) P hp F).mpr hf
  exact (chartImage_iff_weights μ (box L) P hp _).mp ⟨_, chartImage_boundary μ hμ G hG P _ v⟩

noncomputable def koszulDiff (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (r q : ℕ) : cells μ d (r+1) q →+ cells μ d r q where
  toFun f := ⟨fun L => (f.1 L).curryLeft (logGradient G torusVariables), by
    obtain ⟨hm, hs⟩ := f.2
    refine ⟨fun L => ?_, fun L hn => hs L (fun he => hn (by simp [he]))⟩
    by_cases h : f.1 L = 0
    · simpa only [h, curryLeft_zero, LinearMap.zero_apply] using (sections μ (box L) r).zero_mem
    · exact sections_boundary μ hμ G hG L (hs L h).1 (hm L)⟩
  map_zero' := by apply Subtype.ext; funext L; exact DFunLike.congr_fun curryLeft_zero _
  map_add' f g := by apply Subtype.ext; funext L; exact DFunLike.congr_fun (curryLeft_add _ _) _

theorem rows_exact (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hs : SimpleCharts G) {r q : ℕ} (x : cells μ d (r+1) q)
    (hx : koszulDiff μ hμ G hG r q x = 0) :
    ∃ y, koszulDiff μ hμ G hG (r+1) q y = x := by
  obtain ⟨hm, hsupp⟩ := x.2
  have solve (L : BoxList d) : ∃ H ∈ sections μ (box L) (r+2),
      H.curryLeft (logGradient G torusVariables) = x.1 L ∧ (x.1 L = 0 → H = 0) := by
    by_cases hz : x.1 L = 0
    · exact ⟨0, AddSubgroup.zero_mem _, by simp [hz], fun _ => rfl⟩
    have hc : (x.1 L).curryLeft (logGradient G torusVariables) = 0 :=
      congrFun (congrArg Subtype.val hx) L
    obtain ⟨H, hH, he⟩ := sections_exact μ hμ G hG hs L (hsupp L hz).1 _ (hm L) hc
    exact ⟨H, hH, he, fun he => (hz he).elim⟩
  choose v hv he hz using solve
  exact ⟨⟨v, hv, fun L hn => hsupp L (fun h => hn (hz L h))⟩, Subtype.ext (funext he)⟩

theorem glue_of_diagonal (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hs : SimpleCharts G)
    (diag : ∀ r (x : cells μ d (r+2) (r+1)), cechDiff μ d _ _ x = 0 → ∃ y, cechDiff μ d (r+2) r y = x)
    (x : cells μ d 1 0) (hx : cechDiff μ d 0 0 (koszulDiff μ hμ G hG 0 0 x) = 0) :
    ∃ y, koszulDiff μ hμ G hG 0 0 y = koszulDiff μ hμ G hG 0 0 x ∧ cechDiff μ d 1 0 y = 0 := by
  apply descend_diagonal (fun p q => cells μ d p q) (koszulDiff μ hμ G hG) (cechDiff μ d)
      _ _ _ (fun _ x => rows_exact μ hμ G hG hs x) diag (Fintype.card (TupleCoord d)) _ 0 x hx
  · intro p q x; apply Subtype.ext; funext L; exact curryLeft_same _ _
  · intro p q x; apply Subtype.ext; funext L; exact multiDelta_square x.1 L
  · intro p q x
    apply Subtype.ext; funext L
    let φ : TorusForm d (p+1) →+ TorusForm d p :=
      { toFun := fun F => F.curryLeft (logGradient G torusVariables)
        map_zero' := by simp
        map_add' := fun a b => by simp [curryLeft_add] }
    exact multiDelta_map φ x.1 L
  · intro p hp x
    apply Subtype.ext; funext L
    let hf := x.1 L
    suffices overComplex hf = 0 by
      have hh := congrArg overRing this
      rw [overRing_overComplex] at hh
      change hf = 0
      rw [hh]
      ext1 v
      change interpolate (basisCoeff (0 : Chains (TupleCoord d) (HomTorus d) (p+1))) v = 0
      simp [interpolate_apply, basisCoeff]
    exact chains_eq_zero_of_card_lt (by omega) _

/-! #### Weight projection, generalized drop, and arbitrary-factor diagonal primitive -/

noncomputable def termProj (w : TupleCoord d → ℤ) : HomTorus d →ₗ[ℂ] HomTorus d where
  toFun f := AddMonoidAlgebra.single w (f.coeff w)
  map_add' _ _ := by simp
  map_smul' c f := by simp [AddMonoidAlgebra.smul_single]

noncomputable def weightPart {n : ℕ} (w : TupleCoord d → ℤ) (F : TorusForm d n) : TorusForm d n :=
  overRing ((termProj w).compAlternatingMap (overComplex F))

private theorem sample_part {n : ℕ} (w : TupleCoord d → ℤ) (F : TorusForm d n)
    (u : Fin n → TupleCoord d) :
    sample (weightPart w F) u = termProj w (sample F u) := by
  unfold sample weightPart
  rw [overRing_single]
  change termProj w (basisCoeff (overComplex F) u) = _
  rw [overComplex_single]

private theorem sample_ext {n : ℕ} {F G : TorusForm d n}
    (h : ∀ u, sample F u = sample G u) : F = G := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun (HomTorus d) (TupleCoord d))
  intro u
  change F _ = G _
  simp only [Pi.basisFun_apply]
  exact h u

noncomputable def partHom {n : ℕ} (w : TupleCoord d → ℤ) : TorusForm d n →+ TorusForm d n where
  toFun := weightPart w
  map_zero' := sample_ext fun u => by rw [sample_part]; exact (termProj w).map_zero
  map_add' F G := sample_ext fun u => by
    change sample (weightPart w (F+G)) u = sample (weightPart w F) u + sample (weightPart w G) u
    rw [sample_part, sample_part, sample_part]
    exact (termProj w).map_add _ _

private noncomputable def recenterMap (P : Index d) :
    (TupleCoord d → HomTorus d) →ₗ[HomTorus d] (ChartCoord P → HomTorus d) where
  toFun := recenter P
  map_add' v w := by ext1 s; simp [recenter]; abel
  map_smul' c v := by ext1 s; simp [recenter, mul_sub]

private theorem sample_recenter (P : Index d) {n : ℕ} (F : TorusForm d n)
    (u : Fin n → TupleCoord d) :
    F (fun j => offPivot P (recenter P (Pi.single (u j) 1))) =
      ∑ v : Fin n → ChartCoord P, (∏ j, entry P (u j) (v j)) • sample F (fun j => (v j).1) := by
  let G := F.compLinearMap ((offPivot P).comp (recenterMap P))
  have hg (u : Fin n → ChartCoord P) : sample G (fun j => (u j).1) = sample F (fun j => (u j).1) := by
    have H (j : Fin n) : offPivot P (recenter P (Pi.single (u j).1 1)) = Pi.single (u j).1 1 := by
      have hh : recenter P (Pi.single (u j).1 1) = Pi.single (u j) 1 := by
        funext s
        have hne : (⟨s.1.1, P s.1.1⟩ : TupleCoord d) ≠ (u j).1 := by
          obtain ⟨⟨k, v⟩, hn⟩ := u j
          rintro h; cases h; exact hn rfl
        simp [recenter, Pi.single_apply, hne, Subtype.ext_iff]
      rw [hh, offPivot_single]
    change F _ = F _
    exact congrArg F (funext H)
  have he (v : Fin n → TupleCoord d → HomTorus d) (Q : Index d) (j : Fin n) :
      recenter P (offPivot Q (recenter Q (v j))) = recenter P (v j) := by
    funext s
    change (offPivot Q (recenter Q (v j))) s.1 - (offPivot Q (recenter Q (v j))) ⟨s.1.1, P s.1.1⟩ = _
    rw [offPivot_recenter, offPivot_recenter]
    change _ = v j s.1 - v j ⟨s.1.1, P s.1.1⟩
    abel
  have hG : Horizontal G := by
    intro Q v
    change F (fun j => offPivot P (recenter P (v j))) =
      F (fun j => offPivot P (recenter P (offPivot Q (recenter Q (v j)))))
    simp only [he]
  change sample G u = _
  simpa only [hg] using free_expansion P G hG u

theorem horizontal_part {n : ℕ} (w : TupleCoord d → ℤ) {F : TorusForm d n} (h : Horizontal F) :
    Horizontal (weightPart w F) := by
  intro P
  suffices he : weightPart w F = (weightPart w F).compLinearMap ((offPivot P).comp (recenterMap P)) by
    exact fun v => DFunLike.congr_fun he v
  apply sample_ext
  intro u
  change sample (weightPart w F) u =
    weightPart w F (fun j => offPivot P (recenter P (Pi.single (u j) 1)))
  rw [sample_part, free_expansion P F h, sample_recenter, map_sum]
  simp only [map_smul, sample_part]

private theorem part_mem_of_allowed {μ n : ℕ} {D : Set (TupleCoord d)} {F : TorusForm d n}
    (h : Horizontal F) (w : TupleCoord d → ℤ)
    (hw : ∀ u, w ∈ (sample F u).coeff.support → WeightAllowed μ D u w) :
    weightPart w F ∈ sections μ D n := by
  refine ⟨horizontal_part w h, fun u t ht => ?_⟩
  rw [sample_part] at ht
  change t ∈ (Finsupp.single w ((sample F u).coeff w)).support at ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact hw u (by simpa using ht)

private theorem part_ne {n : ℕ} {w : TupleCoord d → ℤ} {F : TorusForm d n}
    (h : weightPart w F ≠ 0) : ∃ u, w ∈ (sample F u).coeff.support := by
  by_contra! hz
  apply h
  apply sample_ext
  intro u
  rw [sample_part]
  change AddMonoidAlgebra.single w ((sample F u).coeff w) = 0
  rw [Finsupp.notMem_support_iff.mp (hz u)]
  simp

private theorem countAt_nonneg {n : ℕ} (u : Fin n → TupleCoord d) (s : TupleCoord d) :
    0 ≤ countAt u s := by
  unfold countAt
  exact Finset.sum_nonneg (fun j _ => by split_ifs <;> decide)

private theorem countAt_le_one {n : ℕ} (u : Fin n → TupleCoord d) (hu : Function.Injective u)
    (s : TupleCoord d) : countAt u s ≤ 1 := by
  by_cases h : ∃ j, u j = s
  · obtain ⟨j, rfl⟩ := h
    simp [countAt, hu.eq_iff]
  · have hh (j) : u j ≠ s := fun he => h ⟨j, he⟩
    simp [countAt, hh]

private theorem sample_injective {n : ℕ} {F : TorusForm d n} {u : Fin n → TupleCoord d}
    {w : TupleCoord d → ℤ} (h : w ∈ (sample F u).coeff.support) : Function.Injective u := by
  intro j k he
  by_contra hn
  have hh : sample F u = 0 :=
    F.map_eq_zero_of_eq _ (congrArg (fun s : TupleCoord d => Pi.single s (1 : HomTorus d)) he) hn
  simp [hh] at h

private theorem countBlock_sum {n : ℕ} (u : Fin n → TupleCoord d) (k : Fin m) :
    (countBlock u k : ℤ) = ∑ t : Fin (d k), countAt u ⟨k, t⟩ := by
  simp only [countAt, Finset.sum_comm (s := Finset.univ (α := Fin (d k)))]
  have he (j : Fin n) : (∑ t : Fin (d k), if u j = ⟨k, t⟩ then (1 : ℤ) else 0) =
      if (u j).1 = k then 1 else 0 := by
    obtain ⟨l, v⟩ := u j
    by_cases h : l = k
    · subst k; simp
    · have hne (t : Fin (d k)) : (⟨l, v⟩ : TupleCoord d) ≠ ⟨k, t⟩ :=
        fun ha => h (congrArg Sigma.fst ha)
      simp [hne, h]
  simp only [he, countBlock, Finset.sum_boole]

private theorem sum_countBlock {n : ℕ} (u : Fin n → TupleCoord d) :
    (∑ k : Fin m, countBlock u k) = n := by
  simp only [countBlock, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 (j : Fin n) : (∑ k : Fin m, if (u j).1 = k then 1 else 0) = 1 := by simp
  simp [h1]

private theorem countAt_eq_zero_of_countBlock_zero {n : ℕ} (u : Fin n → TupleCoord d)
    (k : Fin m) (hk : countBlock u k = 0) (a : Fin (d k)) : countAt u ⟨k, a⟩ = 0 := by
  have hsum : (∑ t : Fin (d k), countAt u ⟨k, t⟩) = 0 := by
    rw [← countBlock_sum, hk]; rfl
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => countAt_nonneg u ⟨k, t⟩)).mp hsum a (Finset.mem_univ a)

/-- Generalized drop condition: any newly uninverted coordinate only needs `countAt u s ≤ w s`. -/
private theorem allowed_drop {μ n : ℕ} {D D' : Set (TupleCoord d)}
    {u : Fin n → TupleCoord d} {w : TupleCoord d → ℤ}
    (h : WeightAllowed μ D' u w)
    (he : ∀ s ∈ D', s ∉ D → countAt u s ≤ w s) : WeightAllowed μ D u w := by
  refine ⟨h.1, fun s hm => ?_⟩
  by_cases hd : s ∈ D'
  · exact he s hd hm
  · exact h.2 s hd

private theorem free_part_witness {μ n : ℕ} {D : Set (TupleCoord d)} {F : TorusForm d n}
    (h : F ∈ sections μ D n) (P : Index d) {w : TupleCoord d → ℤ} (hn : weightPart w F ≠ 0) :
    ∃ v : Fin n → ChartCoord P, WeightAllowed μ D (fun j => (v j).1) w ∧
      Function.Injective (fun j => (v j).1) := by
  obtain ⟨u, hu⟩ := part_ne hn
  obtain ⟨v, hv, _⟩ := sample_witness P F h.1 u w hu
  exact ⟨v, h.2 _ w hv, sample_injective hv⟩

private theorem singleton_weight {μ n : ℕ} (P : Index d) (v : Fin n → ChartCoord P) (k : Fin m)
    {D : Set (TupleCoord d)} {w : TupleCoord d → ℤ}
    (h : WeightAllowed μ D (fun j => (v j).1) w)
    (hD : ∀ t : Fin (d k), (⟨k, t⟩ : TupleCoord d) ∈ D → t = P k)
    (hp : 0 < w ⟨k, P k⟩) :
    (countBlock (fun j => (v j).1) k : ℤ) < blockDegree k w := by
  rw [countBlock_sum]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = P k
    · subst j
      have hh (j : Fin n) : (v j).1 ≠ ⟨k, P k⟩ := by
        obtain ⟨⟨l, t⟩, ht⟩ := v j; rintro h; cases h; exact ht rfl
      simpa [countAt, hh] using hp.le
    · exact h.2 _ (fun he => hj (hD _ he))
  · refine ⟨P k, Finset.mem_univ _, ?_⟩
    have hh (j : Fin n) : (v j).1 ≠ ⟨k, P k⟩ := by
      obtain ⟨⟨l, t⟩, ht⟩ := v j; rintro h; cases h; exact ht rfl
    simpa [countAt, hh] using hp

private theorem length_weight {μ n : ℕ} (P : Index d) (v : Fin n → ChartCoord P) (k : Fin m)
    {D : Set (TupleCoord d)} {w : TupleCoord d → ℤ}
    (h : WeightAllowed μ D (fun j => (v j).1) w)
    (hu : Function.Injective (fun j => (v j).1))
    (l : List (Fin (d k))) (hl : P k ∈ l)
    (hD : ∀ t : Fin (d k), (⟨k, t⟩ : TupleCoord d) ∈ D → t ∈ l)
    (hw : ∀ t, w ⟨k, t⟩ ≤ 0) :
    countBlock (fun j => (v j).1) k + 1 ≤ l.length := by
  classical
  let S := l.toFinset.erase (P k)
  have bound (t : Fin (d k)) : countAt (fun j => (v j).1) ⟨k, t⟩ ≤ if t ∈ S then (1 : ℤ) else 0 := by
    split_ifs with ht
    · exact countAt_le_one _ hu _
    by_cases hp : t = P k
    · subst t
      have hh (j : Fin n) : (v j).1 ≠ ⟨k, P k⟩ := by
        obtain ⟨⟨l, t⟩, ht⟩ := v j; rintro h; cases h; exact ht rfl
      simp [countAt, hh]
    have hn : t ∉ l := fun he => ht (Finset.mem_erase.mpr ⟨hp, List.mem_toFinset.mpr he⟩)
    exact (h.2 _ (fun he => hn (hD t he))).trans (hw t)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t)
  rw [← countBlock_sum] at hb
  have he : (∑ t, if t ∈ S then (1 : ℤ) else 0) = S.card := by simp
  rw [he] at hb
  have hcard := Finset.card_erase_add_one (List.mem_toFinset.mpr hl)
  have hlen := List.toFinset_card_le l
  change _ ≤ (↑(l.toFinset.erase (P k)).card : ℤ) at hb
  omega

private theorem countBlock_le_pred {n : ℕ} (P : Index d) (v : Fin n → ChartCoord P)
    (hu : Function.Injective (fun j => (v j).1)) (k : Fin m) :
    countBlock (fun j => (v j).1) k ≤ d k - 1 := by
  classical
  let A := Finset.univ.filter (fun j : Fin n => (v j).1.1 = k)
  let B := (Finset.univ.erase (P k)).image (Sigma.mk (β := fun i => Fin (d i)) k)
  have hcardA : A.card = countBlock (fun j => (v j).1) k := rfl
  have hcardB : B.card = d k - 1 := by
    rw [Finset.card_image_of_injective _ sigma_mk_injective]
    simp [Finset.card_erase_of_mem (Finset.mem_univ (P k))]
  rw [← hcardA, ← hcardB]
  apply Finset.card_le_card_of_injOn (fun j => (v j).1)
  · intro j hj
    have hjk : (v j).1.1 = k := (Finset.mem_filter.mp hj).2
    rcases hvj : v j with ⟨⟨l, t⟩, ht⟩
    rw [hvj] at hjk
    dsimp at hjk ht
    subst hjk
    exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, by dsimp only; rw [hvj]⟩
  · intro j₁ _ j₂ _ heq
    exact hu heq

private theorem projected_closed {μ r : ℕ} {f : cells μ d (r+2) (r+1)}
    (hc : cechDiff μ d _ _ f = 0) (w : TupleCoord d → ℤ) (L : BoxList d) :
    multiDelta (fun M => weightPart w (f.1 M)) L = 0 := by
  have hh : multiDelta f.1 L = 0 := congrFun (congrArg Subtype.val hc) L
  change multiDelta (fun M => partHom (n := r+2) w (f.1 M)) L = 0
  rw [multiDelta_map (partHom (n := r+2) w) f.1 L, hh]
  exact (partHom w).map_zero

private theorem pos_weight_primitive {μ r : ℕ} (f : cells μ d (r+2) (r+1))
    (hc : cechDiff μ d _ _ f = 0) (w : TupleCoord d → ℤ)
    (i : Fin m) (hle : blockDegree i w ≤ (μ : ℤ) * ((r + 1 : ℕ) : ℤ))
    (a : Fin (d i)) (ha : 0 < w ⟨i, a⟩) :
    ∃ g : cells μ d (r+2) r, ∀ L, multiDelta g.1 L = weightPart w (f.1 L) := by
  let F (L : BoxList d) := weightPart w (f.1 L)
  have hshape (L : BoxList d) (hn : F L ≠ 0) :=
    f.2.2 L (fun h => hn (by change weightPart w (f.1 L) = 0; rw [h]; exact (partHom w).map_zero))
  let g : CellData d (r+2) := insertAt i a F
  refine ⟨⟨g, ?_, ?_⟩, fun L => ?_⟩
  · intro L
    unfold g insertAt
    apply AddSubgroup.zsmul_mem
    apply part_mem_of_allowed (f.2.1 (Function.update L i (a :: L i))).1
    intro u hu
    apply allowed_drop ((f.2.1 (Function.update L i (a :: L i))).2 u w hu)
    intro s hs' hs
    have hsi : s = ⟨i, a⟩ := by
      obtain ⟨k, b⟩ := s
      change b ∈ Function.update L i (a :: L i) k at hs'
      change b ∉ L k at hs
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, List.mem_cons] at hs'
        rcases hs' with rfl | hb
        · rfl
        · exact (hs hb).elim
      · rw [Function.update_of_ne hk] at hs'
        exact (hs hs').elim
    subst hsi
    exact (countAt_le_one u (sample_injective hu) _).trans ha
  · intro L hn
    have hn' : F (Function.update L i (a :: L i)) ≠ 0 := by
      intro hz; exact hn (by simp [g, insertAt, hz])
    obtain ⟨hne, hsum⟩ := hshape (Function.update L i (a :: L i)) hn'
    have hLi : L i ≠ [] := by
      intro hemp
      let L' := Function.update L i [a]
      have hL' : Function.update L i (a :: L i) = L' := by simp [L', hemp]
      rw [hL'] at hn' hne
      let P := pickBoxPivot L' hne
      have hPi : P i = a := by simp [P, pickBoxPivot, L']
      obtain ⟨v, hW, _⟩ := free_part_witness (f.2.1 L') P hn'
      have hD : ∀ t : Fin (d i), (⟨i, t⟩ : TupleCoord d) ∈ box L' → t = P i := by
        intro t ht
        change t ∈ L' i at ht
        simp [L'] at ht
        exact ht.trans hPi.symm
      have hlt := singleton_weight P v i hW hD (by simpa [hPi] using ha)
      have hdeg := hW.1 i
      unfold componentDegree at hdeg
      have hmul : (μ : ℤ) * ((r + 2 : ℕ) : ℤ) = (μ : ℤ) * ((r + 1 : ℕ) : ℤ) + (μ : ℤ) := by
        push_cast; ring
      linarith
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; exact hLi
      · simpa [Function.update_of_ne hk] using hne k
    · have hsum' : (∑ k : Fin m, (Function.update L i (a :: L i) k).length) =
          (∑ k : Fin m, (L k).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => (L k).length) (Finset.mem_univ i)]
        have hrest : (∑ k ∈ Finset.univ.erase i, (Function.update L i (a :: L i) k).length) =
            ∑ k ∈ Finset.univ.erase i, (L k).length :=
          Finset.sum_congr rfl (fun k hk => by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1])
        rw [hrest, Function.update_self, List.length_cons]
        omega
      omega
  · have he := multiDelta_insertAt i a F L
    have h0 : insertAt i a (multiDelta F) L = 0 := by
      unfold insertAt
      rw [show multiDelta F (Function.update L i (a :: L i)) = 0 from projected_closed hc w _, smul_zero]
    rw [h0, add_zero] at he
    exact he

private theorem zero_weight_primitive {μ r : ℕ} (f : cells μ d (r+2) (r+1))
    (hc : cechDiff μ d _ _ f = 0) (w : TupleCoord d → ℤ)
    (i : Fin m) (heq : blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) = 0)
    (hneg : blockDegree i w < 0) (a : Fin (d i)) (ha : 0 ≤ w ⟨i, a⟩) :
    ∃ g : cells μ d (r+2) r, ∀ L, multiDelta g.1 L = weightPart w (f.1 L) := by
  let F (L : BoxList d) := weightPart w (f.1 L)
  have hshape (L : BoxList d) (hn : F L ≠ 0) :=
    f.2.2 L (fun h => hn (by change weightPart w (f.1 L) = 0; rw [h]; exact (partHom w).map_zero))
  let g : CellData d (r+2) := insertAt i a F
  refine ⟨⟨g, ?_, ?_⟩, fun L => ?_⟩
  · intro L
    unfold g insertAt
    apply AddSubgroup.zsmul_mem
    apply part_mem_of_allowed (f.2.1 (Function.update L i (a :: L i))).1
    intro u hu
    have hW := (f.2.1 (Function.update L i (a :: L i))).2 u w hu
    apply allowed_drop hW
    intro s hs' hs
    have hsi : s = ⟨i, a⟩ := by
      obtain ⟨k, b⟩ := s
      change b ∈ Function.update L i (a :: L i) k at hs'
      change b ∉ L k at hs
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, List.mem_cons] at hs'
        rcases hs' with rfl | hb
        · rfl
        · exact (hs hb).elim
      · rw [Function.update_of_ne hk] at hs'
        exact (hs hs').elim
    subst hsi
    have hdeg := hW.1 i
    unfold componentDegree at hdeg
    have hmul : (μ : ℤ) * ((r + 2 : ℕ) : ℤ) = (μ : ℤ) * ((r + 1 : ℕ) : ℤ) + (μ : ℤ) := by
      push_cast; ring
    have hcb : countBlock u i = 0 := by
      have : (countBlock u i : ℤ) = 0 := by linarith
      exact_mod_cast this
    rw [countAt_eq_zero_of_countBlock_zero u i hcb a]
    exact ha
  · intro L hn
    have hn' : F (Function.update L i (a :: L i)) ≠ 0 := by
      intro hz; exact hn (by simp [g, insertAt, hz])
    obtain ⟨hne, hsum⟩ := hshape (Function.update L i (a :: L i)) hn'
    have hLi : L i ≠ [] := by
      intro hemp
      let L' := Function.update L i [a]
      have hL' : Function.update L i (a :: L i) = L' := by simp [L', hemp]
      rw [hL'] at hn'
      obtain ⟨u, hu⟩ := part_ne hn'
      have hW := (f.2.1 L').2 u w hu
      have hnonneg : ∀ b : Fin (d i), 0 ≤ w ⟨i, b⟩ := by
        intro b
        by_cases hba : b = a
        · exact hba ▸ ha
        · exact (countAt_nonneg u ⟨i, b⟩).trans (hW.2 ⟨i, b⟩ (by simp [box, L', hba]))
      have hbd : 0 ≤ blockDegree i w := by
        change 0 ≤ ∑ b : Fin (d i), w ⟨i, b⟩
        exact Finset.sum_nonneg (fun b _ => hnonneg b)
      omega
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; exact hLi
      · simpa [Function.update_of_ne hk] using hne k
    · have hsum' : (∑ k : Fin m, (Function.update L i (a :: L i) k).length) =
          (∑ k : Fin m, (L k).length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => (L k).length) (Finset.mem_univ i)]
        have hrest : (∑ k ∈ Finset.univ.erase i, (Function.update L i (a :: L i) k).length) =
            ∑ k ∈ Finset.univ.erase i, (L k).length :=
          Finset.sum_congr rfl (fun k hk => by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1])
        rw [hrest, Function.update_self, List.length_cons]
        omega
      omega
  · have he := multiDelta_insertAt i a F L
    have h0 : insertAt i a (multiDelta F) L = 0 := by
      unfold insertAt
      rw [show multiDelta F (Function.update L i (a :: L i)) = 0 from projected_closed hc w _, smul_zero]
    rw [h0, add_zero] at he
    exact he

private theorem inactive_zero {μ r : ℕ} (hμ : μ = 1 ∨ μ = 2)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (hd2 : ∀ i : Fin m, 1 ≤ d i)
    (w : TupleCoord d → ℤ)
    (hno1 : ¬ ∃ i : Fin m, 0 < blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) ∧
      blockDegree i w ≤ (μ : ℤ) * ((r + 1 : ℕ) : ℤ) ∧ ∃ a : Fin (d i), 0 < w ⟨i, a⟩)
    (hno2 : ¬ ∃ i : Fin m, blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) = 0 ∧
      blockDegree i w < 0 ∧ ∃ a : Fin (d i), 0 ≤ w ⟨i, a⟩)
    (f : cells μ d (r+2) (r+1)) (L : BoxList d) :
    weightPart w (f.1 L) = 0 := by
  classical
  by_contra hn
  have hne : f.1 L ≠ 0 := fun h => hn (by rw [h]; exact (partHom w).map_zero)
  obtain ⟨hL, hsum⟩ := f.2.2 L hne
  let P := pickBoxPivot L hL
  obtain ⟨v, hW, hv⟩ := free_part_witness (f.2.1 L) P hn
  let u (j : Fin (r + 2)) := (v j).1
  have hdeg (i : Fin m) : blockDegree i w = (μ : ℤ) + 2 * (countBlock u i : ℤ) - (μ : ℤ) * ((r + 2 : ℕ) : ℤ) :=
    hW.1 i
  have hdeg' (i : Fin m) : blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) = 2 * (countBlock u i : ℤ) := by
    have := hdeg i; push_cast at this ⊢; linarith
  by_cases hconc : μ = 1 ∧ ∃ i₀ : Fin m, countBlock u i₀ = r + 2
  · obtain ⟨rfl, i₀, hi₀⟩ := hconc
    have hother_zero (j : Fin m) (hj : j ≠ i₀) : countBlock u j = 0 := by
      have htot := sum_countBlock u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀] at htot
      have h0 : (∑ k ∈ Finset.univ.erase i₀, countBlock u k) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    have hother_len (j : Fin m) (hj : j ≠ i₀) : d j ≤ (L j).length := by
      have hcb := hother_zero j hj
      have hbd0 : blockDegree j w + ((1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) = 0 := by
        rw [hdeg' j, hcb]; simp
      have hbdneg : blockDegree j w < 0 := by push_cast at hbd0; omega
      have hall_neg : ∀ a : Fin (d j), w ⟨j, a⟩ < 0 := fun a =>
        lt_of_not_ge fun ha => hno2 ⟨j, hbd0, hbdneg, a, ha⟩
      have hsub : (Finset.univ : Finset (Fin (d j))) ⊆ (L j).toFinset := by
        intro a _
        apply List.mem_toFinset.mpr
        by_contra hnot
        have hge := (countAt_nonneg u ⟨j, a⟩).trans (hW.2 ⟨j, a⟩ hnot)
        have hlt := hall_neg a
        omega
      calc
        d j = (Finset.univ : Finset (Fin (d j))).card := by simp
        _ ≤ (L j).toFinset.card := Finset.card_le_card hsub
        _ ≤ (L j).length := List.toFinset_card_le _
    have hi₀_len : 1 ≤ (L i₀).length := by
      cases h : L i₀ with
      | nil => exact (hL i₀ h).elim
      | cons _ _ => simp
    have hr_le : r + 2 ≤ d i₀ - 1 := hi₀ ▸ countBlock_le_pred P v hv i₀
    have htri := hbal rfl i₀
    have hsum_er : (∑ j ∈ Finset.univ.erase i₀, (d j - 1)) + (m - 1) =
        ∑ j ∈ Finset.univ.erase i₀, d j := by
      have h1 : (∑ j ∈ Finset.univ.erase i₀, ((d j - 1) + 1)) =
          ∑ j ∈ Finset.univ.erase i₀, d j :=
        Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hd2 j))
      rw [← h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hm_pos : 1 ≤ m := Fin.pos i₀
    have hlower : (r + 2) + m ≤ ∑ i : Fin m, (L i).length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hle_er : (∑ j ∈ Finset.univ.erase i₀, d j) ≤
          ∑ j ∈ Finset.univ.erase i₀, (L j).length :=
        Finset.sum_le_sum (fun j hj => hother_len j (Finset.mem_erase.mp hj).1)
      omega
    omega
  · have hlen (i : Fin m) : countBlock u i + 1 ≤ (L i).length := by
      by_cases h0 : countBlock u i = 0
      · rw [h0]
        cases h : L i with
        | nil => exact (hL i h).elim
        | cons _ _ => simp
      have hpos : 0 < countBlock u i := Nat.pos_of_ne_zero h0
      have hle_count : countBlock u i ≤ r + 2 := by
        have := Finset.single_le_sum (f := fun k => countBlock u k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [sum_countBlock] at this
        exact this
      have hbd_le : blockDegree i w ≤ (μ : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        have hd := hdeg' i
        rcases hμ with rfl | rfl
        · have hlt : countBlock u i < r + 2 :=
            lt_of_le_of_ne hle_count (fun heq => hconc ⟨rfl, i, heq⟩)
          push_cast at hd ⊢; omega
        · push_cast at hd ⊢; omega
      have hbd_pos : 0 < blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        rw [hdeg' i]; omega
      have hw : ∀ a : Fin (d i), w ⟨i, a⟩ ≤ 0 := fun a =>
        le_of_not_gt fun ha => hno1 ⟨i, hbd_pos, hbd_le, a, ha⟩
      exact length_weight P v i hW hv (L i) (List.head_mem (hL i)) (fun t ht => ht) hw
    have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlen i)
    rw [Finset.sum_add_distrib, sum_countBlock, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at htot
    omega

private theorem fixed_weight_primitive {μ r : ℕ} (hμ : μ = 1 ∨ μ = 2)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (hd2 : ∀ i : Fin m, 1 ≤ d i)
    (f : cells μ d (r+2) (r+1)) (hc : cechDiff μ d _ _ f = 0) (w : TupleCoord d → ℤ) :
    ∃ g : cells μ d (r+2) r, ∀ L, multiDelta g.1 L = weightPart w (f.1 L) := by
  by_cases h1 : ∃ i : Fin m, 0 < blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) ∧
      blockDegree i w ≤ (μ : ℤ) * ((r + 1 : ℕ) : ℤ) ∧ ∃ a : Fin (d i), 0 < w ⟨i, a⟩
  · obtain ⟨i, _, hle, a, ha⟩ := h1
    exact pos_weight_primitive f hc w i hle a ha
  by_cases h2 : ∃ i : Fin m, blockDegree i w + (μ : ℤ) * ((r + 1 : ℕ) : ℤ) = 0 ∧
      blockDegree i w < 0 ∧ ∃ a : Fin (d i), 0 ≤ w ⟨i, a⟩
  · obtain ⟨i, heq, hneg, a, ha⟩ := h2
    exact zero_weight_primitive f hc w i heq hneg a ha
  refine ⟨0, fun L => ?_⟩
  rw [inactive_zero hμ hbal hd2 w h1 h2 f L]
  exact congrFun (congrArg Subtype.val ((cechDiff μ d (r+2) r).map_zero)) L

private theorem cover_weights {μ n q : ℕ} (f : cells μ d n q) :
    ∃ S : Finset (TupleCoord d → ℤ), ∀ L u, (sample (f.1 L) u).coeff.support ⊆ S := by
  classical
  let LenList (i : Fin m) := Σ k : Fin (q + m + 1), List.Vector (Fin (d i)) k.val
  let A := (∀ i : Fin m, LenList i) × (Fin n → TupleCoord d)
  let toBox (p : ∀ i : Fin m, LenList i) : BoxList d := fun i => (p i).2.1
  let supp (a : A) := (sample (f.1 (toBox a.1)) a.2).coeff.support
  refine ⟨Finset.univ.biUnion supp, fun L u w hw => ?_⟩
  have hn : f.1 L ≠ 0 := fun h => by simp [h, sample] at hw
  have hh := (f.2.2 L hn).2
  have hlen (i : Fin m) : (L i).length < q + m + 1 := by
    have := Finset.single_le_sum (f := fun j => (L j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let p : ∀ i : Fin m, LenList i := fun i => ⟨⟨(L i).length, hlen i⟩, ⟨L i, rfl⟩⟩
  have hbox : toBox p = L := rfl
  exact Finset.mem_biUnion.mpr ⟨(p, u), Finset.mem_univ _, by simpa [supp, hbox] using hw⟩

private theorem sample_sum {A : Type} {n : ℕ} (S : Finset A) (f : A → TorusForm d n)
    (u : Fin n → TupleCoord d) :
    sample (∑ a ∈ S, f a) u = ∑ a ∈ S, sample (f a) u := by
  let L : TorusForm d n →+ HomTorus d :=
    { toFun := fun F => sample F u, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum L _ _

/-- Arbitrary-factor unified diagonal vanishing for both `μ = 2` (projected) and balanced `μ = 1`. -/
theorem cells_diagonal {μ r : ℕ} (hμ : μ = 1 ∨ μ = 2)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (hd2 : ∀ i : Fin m, 1 ≤ d i)
    (f : cells μ d (r+2) (r+1)) (hc : cechDiff μ d _ _ f = 0) :
    ∃ g : cells μ d (r+2) r, cechDiff μ d (r+2) r g = f := by
  classical
  obtain ⟨S, hS⟩ := cover_weights f
  choose v hv using fixed_weight_primitive hμ hbal hd2 f hc
  refine ⟨∑ w ∈ S, v w, ?_⟩
  rw [map_sum]
  apply Subtype.ext
  funext L
  let ev : cells μ d (r+2) (r+1) →+ TorusForm d (r+2) :=
    { toFun := fun F => F.1 L, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ w ∈ S, _) = _
  rw [map_sum]
  change (∑ w ∈ S, multiDelta (v w).1 L) = _
  simp_rw [hv]
  apply sample_ext
  intro u
  rw [sample_sum]
  simp_rw [sample_part]
  apply AddMonoidAlgebra.coeff_injective
  change (∑ w ∈ S, AddMonoidAlgebra.single w ((sample (f.1 L) u).coeff w)).coeff = _
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [← Finset.sum_subset (hS L u) (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw]; simp)]
  exact Finsupp.sum_single _

/-! ### Part 5: StartChase, GlobalEuler, Pairing, and `unified_koszul_completeness` -/

private theorem natExponent_deg {E : Type} [Fintype E] {a : E → ℤ}
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 2) : (natExponent a).degree = 2 := by
  rw [Finsupp.degree_eq_sum]
  have hh : ((∑ i, natExponent a i : ℕ) : ℤ) = 2 := by
    push_cast
    simpa [natExponent, Int.toNat_of_nonneg, ha] using hs
  exact_mod_cast hh

theorem euler_of_global_weights {E W : Type} [DecidableEq E] [Fintype E]
    (s : Finset W) (a : W → E → ℤ) (c : W → E → ℂ)
    (ht : ∀ w ∈ s, ∀ j, c w j ≠ 0 → (∑ i, a w i) = 2 ∧ (∀ i, 0 ≤ a w i) ∧ 0 < a w j)
    (hc : ∀ w ∈ s, ∑ j, c w j = 0) :
    ∃ z : Chains E (MvPolynomial E ℂ) 1, boundary MvPolynomial.X z = 0 ∧
      (∀ v, (z v).IsHomogeneous 1) ∧ ∀ j, z ![Pi.single j 1] =
      ∑ w ∈ s, monomial (natExponent (a w) - Finsupp.single j 1) (c w j) := by
  classical
  let m (w : W) := natExponent (a w)
  let A (w : W) (j : E) := monomial (m w - Finsupp.single j 1) (c w j)
  have ex (w) (hw : w ∈ s) (j) (hn : c w j ≠ 0) :
      Finsupp.single j 1 + (m w - Finsupp.single j 1) = m w ∧ (m w - Finsupp.single j 1).degree = 1 := by
    obtain ⟨hs, ha, hj⟩ := ht w hw j hn
    have le : Finsupp.single j 1 ≤ m w := by
      rw [Finsupp.single_le_iff]
      change 1 ≤ (a w j).toNat
      omega
    have eq := add_tsub_cancel_of_le le
    refine ⟨eq, ?_⟩
    have hd := congrArg Finsupp.degree eq
    rw [map_add, Finsupp.degree_single, show (m w).degree = 2 from natExponent_deg ha hs] at hd
    omega
  have hA (w) (hw : w ∈ s) (j) : (A w j).IsHomogeneous 1 := by
    by_cases hn : c w j = 0
    · simp [A, hn, isHomogeneous_zero]
    · exact isHomogeneous_monomial _ (ex w hw j hn).2
  let H := homogeneousSubmodule E ℂ 1
  let v (j : E) : H := ⟨∑ w ∈ s, A w j, H.sum_mem (fun w hw => hA w hw j)⟩
  let L := H.subtype.comp ((Pi.basisFun ℂ E).constr ℂ v)
  let z := ofSubsingleton ℂ (E → ℂ) (MvPolynomial E ℂ) (0 : Fin 1) L
  have hz (j : E) : L (Pi.single j 1) = ∑ w ∈ s, A w j := by simp [L, v]
  refine ⟨z, ?_, fun t => (((Pi.basisFun ℂ E).constr ℂ v) (t 0)).property, fun j => hz j⟩
  ext1 t
  rw [boundary_apply]
  change (∑ j, MvPolynomial.X j * L (Pi.single j 1)) = 0
  simp_rw [hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w hw
  have hX (j : E) : MvPolynomial.X j * A w j = monomial (m w) (c w j) := by
    by_cases hn : c w j = 0
    · simp [A, hn]
    · simp only [A, MvPolynomial.X, monomial_mul, one_mul, (ex w hw j hn).1]
  simp_rw [hX]
  rw [← map_sum, hc w hw, _root_.map_zero]

private noncomputable def castExp {E : Type} : (E →₀ ℕ) →+ (E → ℤ) where
  toFun a j := (a j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

noncomputable def polynomialTorus : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] HomTorus d :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ castExp

private theorem polynomialTorus_monomial (a : TupleCoord d →₀ ℕ) (c : ℂ) :
    polynomialTorus (monomial a c) = AddMonoidAlgebra.single (castExp a) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem torus_X (s : TupleCoord d) :
    polynomialTorus (MvPolynomial.X s) = (torusVariables s : HomTorus d) := by
  rw [MvPolynomial.X, polynomialTorus_monomial]
  change AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  congr 1
  funext j
  by_cases h : j = s <;> simp [castExp, h]

private theorem torus_aeval :
    polynomialTorus (d := d) = aeval (fun s => (torusVariables s : HomTorus d)) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [aeval_X, torus_X]

private theorem torus_injective : Function.Injective (polynomialTorus (d := d)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b h
  ext j
  exact_mod_cast (show (a j : ℤ) = (b j : ℤ) from congrFun h j)

private theorem chart_monomial (P : Index d) (a : TupleCoord d →₀ ℕ) (c : ℂ) :
    aeval (chartVars P) (monomial a c) = monomial (a.subtypeDomain (fun s => s.2 ≠ P s.1)) c := by
  classical
  rw [aeval_monomial, monomial_eq, Finsupp.prod_pow, Finsupp.prod_pow]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun s : TupleCoord d => s.2 ≠ P s.1)]
  have he (s : {s : TupleCoord d // ¬ s.2 ≠ P s.1}) : chartVars P s = 1 := by
    simp [chartVars, s.property]
  simp only [he, one_pow, Finset.prod_const_one, mul_one]
  exact Finset.prod_congr rfl fun s _ => by simp [chartVars, s.property]

private theorem twist_normalize (μ : ℕ) (P : Index d) (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : BlockHomogeneous p (fun _ => μ)) (J : Finset (ChartCoord P)) :
    (↑(chartTwist μ P) : HomTorus d) * chartToTorus P J (chartPolyMap J (aeval (chartVars P) p)) =
      polynomialTorus p := by
  classical
  conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let a' : ChartCoord P →₀ ℕ := a.subtypeDomain _
  have hdeg (k : Fin m) : (∑ j : Fin (d k), a ⟨k, j⟩) = μ :=
    (block_weight_sum k a).symm.trans (hp k (mem_support_iff.mp ha))
  rw [chart_monomial, chartPoly_single, polynomialTorus_monomial, ← wTwist]
  change AddMonoidAlgebra.single (twistWeight μ P) 1 *
    AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (polyWeight J a') _) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  change twistWeight μ P + expandWeight P (polyWeight J a').1 = castExp a
  let u : Fin 0 → ChartCoord P := Fin.elim0
  have ht : twistWeight μ P = componentWeight μ P u := by simp [componentWeight]
  apply weight_ext_chart P
  · intro k
    rw [map_add, ht, componentWeight_degree, expandWeight_degree, add_zero]
    change componentDegree μ (fun j => (u j).1) k = ∑ j : Fin (d k), (a ⟨k, j⟩ : ℤ)
    simp only [componentDegree, countBlock, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, sub_zero]
    rw [← Nat.cast_sum, hdeg]
  · intro s
    rw [Pi.add_apply, ht, componentWeight_free, expandWeight_free]
    simp [u, a', castExp, polyWeight]

private theorem initial_local (μ : ℕ) (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (P : Index d) (D : Set (TupleCoord d)) (hP : ∀ k, (⟨k, P k⟩ : TupleCoord d) ∈ D)
    (p : MvPolynomial (TupleCoord d) ℂ) (hp : BlockHomogeneous p (fun _ => μ))
    (z : Chains (ChartCoord P) (MvPolynomial (ChartCoord P) ℂ) 1)
    (hz : boundary (chartEquations G P) z =
      constOfIsEmpty ℂ _ (Fin 0) (aeval (chartVars P) p)) :
    ∃ F ∈ sections μ D 1, F.curryLeft (logGradient G torusVariables) =
      constOfIsEmpty (HomTorus d) _ (Fin 0) (polynomialTorus p) := by
  let J := inverted D P
  let v := changeCoeff (chartPolyMap J) z
  let g := chartEquations G P
  let g' := chartPolyMap J ∘ g
  let c := aeval (chartVars P) p
  have he : boundary g' v = changeCoeff (chartPolyMap J) (constOfIsEmpty ℂ _ (Fin 0) c) :=
    (change_boundary (chartPolyMap J) g z).symm.trans (congrArg (changeCoeff (chartPolyMap J)) hz)
  let u : Fin 0 → ChartCoord P := Fin.elim0
  have hcomp := chartImage_component μ P J (boundary g' v) u
  rw [he] at hcomp
  have hw : componentUnit μ P u = chartTwist μ P := by simp [componentUnit]
  rw [hw] at hcomp
  let F := chartImageMap μ P J v
  have hF : F ∈ Set.range (chartImageMap μ P J) := ⟨v, rfl⟩
  refine ⟨F, (chartImage_iff_weights μ D P hP F).mp hF, ?_⟩
  rw [show F.curryLeft (logGradient G torusVariables) = chartImageMap μ P J (boundary g' v) from
    (chartImage_boundary μ hμ G hG P J v).symm, he]
  ext1 a
  rw [show a = (fun j => Pi.single (M := fun _ : TupleCoord d => HomTorus d) (u j).1 1) from
    Subsingleton.elim _ _]
  exact hcomp.trans (twist_normalize μ P p hp J)

def singletonBox (P : Index d) : BoxList d := fun i => [P i]

private noncomputable def singles {V : Type*} [Zero V] (f : Index d → V) (L : BoxList d) : V := by
  classical
  exact if h : ∀ i : Fin m, (L i).length = 1 then
    f (fun i => (L i).head (by intro he; have := h i; simp [he] at this))
  else 0

private theorem singles_singletonBox {V : Type*} [Zero V] (f : Index d → V) (P : Index d) :
    singles f (singletonBox P) = f P := by
  simp [singles, singletonBox]

private theorem singles_eq_ite {V : Type*} [Zero V] (H : V) (L : BoxList d) :
    singles (fun _ => H) L = if ∀ i : Fin m, (L i).length = 1 then H else 0 := by
  unfold singles; split_ifs <;> rfl

private theorem singleton_cells {μ r : ℕ} (f : Index d → TorusForm d r)
    (h : ∀ P : Index d, f P ∈ sections μ (box (singletonBox P)) r) :
    singles f ∈ cells μ d r 0 := by
  classical
  constructor
  · intro L
    unfold singles
    split_ifs with hl
    · let P : Index d := fun i => (L i).head (by intro he; have := hl i; simp [he] at this)
      have hLP : L = singletonBox P := by
        funext i
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hl i)
        simp [P, singletonBox, ha]
      change f P ∈ sections μ (box L) r
      rw [hLP]
      exact h P
    · exact AddSubgroup.zero_mem _
  · intro L hn
    unfold singles at hn
    split_ifs at hn with hl
    · refine ⟨fun i he => by have := hl i; simp [he] at this, ?_⟩
      simp [hl]
    · exact (hn rfl).elim

private theorem constant_closed (H : TorusForm d 0) (L : BoxList d) :
    multiDelta (singles (fun _ => H)) L = 0 := by
  have one {A : Type} (l : List A) :
      faces (fun xs => if xs.length = 1 then H else 0) l = 0 := by
    by_cases h : l.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp h
      simp [faces]
    · have hz := faces_congr_length (fun xs => if xs.length = 1 then H else 0) (fun _ => 0) l
        (fun xs hxs => if_neg (by omega))
      rw [hz, faces_zero]
  unfold multiDelta
  apply Finset.sum_eq_zero
  intro i _
  by_cases hother : ∀ j : Fin m, j ≠ i → (L j).length = 1
  · have heq : (fun xs => singles (fun _ => H) (Function.update L i xs)) =
        (fun xs => if xs.length = 1 then H else 0) := by
      funext xs
      rw [singles_eq_ite]
      by_cases hxs : xs.length = 1
      · rw [if_pos, if_pos hxs]
        intro j
        by_cases hj : j = i
        · subst hj; simpa using hxs
        · rw [Function.update_of_ne hj]; exact hother j hj
      · rw [if_neg, if_neg hxs]
        intro hall
        exact hxs (by simpa using hall i)
    rw [heq, one, smul_zero]
  · push Not at hother
    obtain ⟨j, hji, hjne⟩ := hother
    have heq : (fun xs => singles (fun _ => H) (Function.update L i xs)) = fun _ => 0 := by
      funext xs
      rw [singles_eq_ite, if_neg]
      intro hall
      exact hjne (by simpa [Function.update_of_ne hji] using hall j)
    rw [heq, faces_zero, smul_zero]

private theorem cell_const_update {μ n : ℕ} (f : cells μ d n 0) (h : cechDiff μ d n 0 f = 0)
    (P : Index d) (i : Fin m) (a : Fin (d i)) :
    f.1 (singletonBox (Function.update P i a)) = f.1 (singletonBox P) := by
  let L : BoxList d := Function.update (singletonBox P) i [P i, a]
  have hclosed : multiDelta f.1 L = 0 := congrFun (congrArg Subtype.val h) L
  have hempty (M : BoxList d) (k : Fin m) (hk : M k = []) : f.1 M = 0 :=
    by_contra fun he => (f.2.2 M he).1 k hk
  unfold multiDelta at hclosed
  rw [Finset.sum_eq_single i] at hclosed
  · have hLi : L i = [P i, a] := Function.update_self i [P i, a] (singletonBox P)
    rw [hLi] at hclosed
    have hupd (xs : List (Fin (d i))) : Function.update L i xs = Function.update (singletonBox P) i xs :=
      Function.update_idem _ _ (singletonBox P)
    simp_rw [hupd] at hclosed
    have h1 : Function.update (singletonBox P) i [a] = singletonBox (Function.update P i a) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [singletonBox]
      · simp [singletonBox, hk]
    have h2 : Function.update (singletonBox P) i [P i] = singletonBox P := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [singletonBox]
      · simp [singletonBox, hk]
    simp only [faces, h1, h2, sub_zero] at hclosed
    have hmul := congrArg (fun x => signAt L i • x) hclosed
    rw [smul_smul, signAt_mul_self, one_smul, smul_zero] at hmul
    exact sub_eq_zero.mp hmul
  · intro k _ hki
    have hLk : L k = [P k] := by simp [L, Function.update_of_ne hki, singletonBox]
    rw [hLk]
    have h0 : f.1 (Function.update L k []) = 0 := hempty _ k (by simp)
    simp [faces, h0]
  · simp

private theorem cell_const {μ n : ℕ} (f : cells μ d n 0) (h : cechDiff μ d n 0 f = 0)
    (P Q : Index d) : f.1 (singletonBox P) = f.1 (singletonBox Q) := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ m),
      f.1 (singletonBox (fun i : Fin m => if i.val < k then Q i else P i)) = f.1 (singletonBox P) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let i0 : Fin m := ⟨k, hk⟩
      let R : Index d := fun i => if i.val < k then Q i else P i
      have heq : (fun i : Fin m => if i.val < k + 1 then Q i else P i) = Function.update R i0 (Q i0) := by
        funext i
        by_cases h1 : i = i0
        · subst h1; simp [i0]
        · have hne : i.val ≠ k := fun h => h1 (Fin.ext h)
          rw [Function.update_of_ne h1]
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [R, hiff]
      rw [heq, cell_const_update f h R i0 (Q i0)]
      exact ih (Nat.le_of_succ_le hk)
  have hfull := hstep m le_rfl
  have hQ : (fun i : Fin m => if i.val < m then Q i else P i) = Q := by
    funext i; simp [i.isLt]
  rw [hQ] at hfull
  exact hfull.symm

private theorem global_form {μ : ℕ} (hμ : μ = 1 ∨ μ = 2)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (hd2 : ∀ i : Fin m, 1 ≤ d i)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hs : SimpleCharts G) (P0 : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ) (hp : BlockHomogeneous p (fun _ => μ))
    (hm : ∀ Q : Index d, ∃ z, boundary (chartEquations G Q) z =
      constOfIsEmpty ℂ (ChartCoord Q → ℂ) (Fin 0) (aeval (chartVars Q) p)) :
    ∃ F : TorusForm d 1, (∀ Q : Index d, F ∈ sections μ (box (singletonBox Q)) 1) ∧
      F.curryLeft (logGradient G torusVariables) =
        constOfIsEmpty (HomTorus d) _ (Fin 0) (polynomialTorus p) := by
  have hμ1 : 1 ≤ μ := by rcases hμ with rfl | rfl <;> omega
  let H := constOfIsEmpty (HomTorus d) (TupleCoord d → HomTorus d) (Fin 0) (polynomialTorus p)
  have each (Q : Index d) : ∃ F ∈ sections μ (box (singletonBox Q)) 1,
      F.curryLeft (logGradient G torusVariables) = H := by
    obtain ⟨z, hz⟩ := hm Q
    exact initial_local μ hμ1 G hG Q (box (singletonBox Q)) (fun k => by simp [box, singletonBox]) p hp z hz
  choose v hv he using each
  let a : cells μ d 1 0 := ⟨singles v, singleton_cells v hv⟩
  have ha : (koszulDiff μ hμ1 G hG 0 0 a).1 = singles (fun _ => H) := by
    funext L
    change (singles v L).curryLeft _ = singles (fun _ => H) L
    unfold singles
    split_ifs
    · exact he _
    · simp
  have hc : cechDiff μ d 0 0 (koszulDiff μ hμ1 G hG 0 0 a) = 0 := by
    apply Subtype.ext
    funext L
    change multiDelta (koszulDiff μ hμ1 G hG 0 0 a).1 L = 0
    rw [ha]
    exact constant_closed H L
  obtain ⟨g, hg, hc'⟩ := glue_of_diagonal μ hμ1 G hG hs (fun _ => cells_diagonal hμ hbal hd2) a hc
  refine ⟨g.1 (singletonBox P0), fun Q => ?_, ?_⟩
  · rw [cell_const g hc' P0 Q]
    exact g.2.1 (singletonBox Q)
  · have hh := congrFun (congrArg Subtype.val hg) (singletonBox P0)
    rw [ha, singles_singletonBox] at hh
    exact hh

private noncomputable def evalOne (F : TorusForm d 1) :
    (TupleCoord d → HomTorus d) →ₗ[HomTorus d] HomTorus d :=
  (ofSubsingleton (HomTorus d) _ _ (0 : Fin 1)).symm F

private theorem evalOne_apply (F : TorusForm d 1) (v : TupleCoord d → HomTorus d) :
    evalOne F v = F ![v] := by
  change F (fun _ => v) = _
  congr 1; funext j; fin_cases j; rfl

private theorem sample_one (F : TorusForm d 1) (s : TupleCoord d) :
    sample F ![s] = evalOne F (Pi.single s 1) := by
  change F _ = F _
  congr 1; funext t; fin_cases t; rfl

private theorem sum_block (F : TorusForm d 1) (P : Index d) (h : Horizontal F) (k : Fin m) :
    ∑ t : Fin (d k), sample F ![⟨k, t⟩] = 0 := by
  simp_rw [sample_one, ← map_sum]
  let v : TupleCoord d → HomTorus d := ∑ t : Fin (d k), Pi.single ⟨k, t⟩ 1
  have he (l : Fin m) (t : Fin (d l)) : v ⟨l, t⟩ = if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst k; simp [v, Finset.sum_apply, Pi.single_apply]
    · have hne (j : Fin (d k)) : (⟨l, t⟩ : TupleCoord d) ≠ ⟨k, j⟩ :=
        fun hh => hkl (congrArg Sigma.fst hh).symm
      simp [v, Finset.sum_apply, hne, hkl]
  have hr : recenter P v = 0 := by
    funext s; change v ⟨_, _⟩ - v ⟨_, _⟩ = 0; rw [he, he, sub_self]
  change evalOne F v = 0
  rw [evalOne_apply, h P]
  have hz : (fun j : Fin 1 => offPivot P (recenter P (![v] j))) = 0 := by
    funext j; fin_cases j
    exact (congrArg (offPivot P) hr).trans (map_zero _)
  rw [hz, AlternatingMap.map_zero]

private theorem all_regular {μ : ℕ} (hd2 : ∀ i : Fin m, 2 ≤ d i)
    (F : TorusForm d 1) (P : Index d) (hF : ∀ Q : Index d, F ∈ sections μ (box (singletonBox Q)) 1)
    (s : TupleCoord d) (w : TupleCoord d → ℤ) (hn : w ∈ (sample F ![s]).coeff.support) :
    (∀ l, 0 ≤ w l) ∧ 0 < w s ∧ (∀ k, blockDegree k w = componentDegree μ ![s] k) := by
  have bound (l : TupleCoord d) : (if s = l then (1 : ℤ) else 0) ≤ w l := by
    obtain ⟨k, t⟩ := l
    have : Nontrivial (Fin (d k)) := Fin.nontrivial_iff_two_le.mpr (hd2 k)
    obtain ⟨x, hx⟩ := exists_ne t
    let Q := Function.update P k x
    have hnot : (⟨k, t⟩ : TupleCoord d) ∉ box (singletonBox Q) := by
      simp [box, singletonBox, Q, hx.symm]
    have hh := ((hF Q).2 ![s] w hn).2 ⟨k, t⟩ hnot
    simpa [countAt, Fin.sum_univ_one] using hh
  have hpos : (1 : ℤ) ≤ w s := by simpa using bound s
  refine ⟨fun l => ?_, by omega, ((hF P).2 ![s] w hn).1⟩
  have hb := bound l
  split_ifs at hb <;> omega

private theorem exponent_one {μ : ℕ} (hd2 : ∀ i : Fin m, 2 ≤ d i)
    (F : TorusForm d 1) (P : Index d) (hF : ∀ Q : Index d, F ∈ sections μ (box (singletonBox Q)) 1)
    (k : Fin m) (t : Fin (d k)) (w : TupleCoord d → ℤ)
    (hn : w ∈ (sample F ![⟨k, t⟩]).coeff.support) :
    (∑ j : Fin (d k), w ⟨k, j⟩) = 2 ∧ (∀ s, 0 ≤ w s) ∧ 0 < w ⟨k, t⟩ ∧ ∀ s, s.1 ≠ k → w s = 0 := by
  obtain ⟨hpos, ht, hd⟩ := all_regular hd2 F P hF ⟨k, t⟩ w hn
  have hcomp (l : Fin m) : componentDegree μ ![⟨k, t⟩] l = if l = k then 2 else 0 := by
    unfold componentDegree countBlock
    simp only [Nat.cast_one, mul_one]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk, Ne.symm hlk]
  refine ⟨?_, hpos, ht, ?_⟩
  · have hk := (hd k).trans (hcomp k); simpa [blockDegree] using hk
  · rintro ⟨l, j⟩ hl
    change l ≠ k at hl
    have hh : (∑ a : Fin (d l), w ⟨l, a⟩) = 0 := by
      have := (hd l).trans (hcomp l)
      simpa [blockDegree, hl] using this
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hpos ⟨l, a⟩)).mp hh _ (Finset.mem_univ _)

private theorem global_euler_component {μ : ℕ} (hd2 : ∀ i : Fin m, 2 ≤ d i)
    (F : TorusForm d 1) (P : Index d) (hF : ∀ Q : Index d, F ∈ sections μ (box (singletonBox Q)) 1)
    (k : Fin m) :
    ∃ z : Chains (Fin (d k)) (MvPolynomial (Fin (d k)) ℂ) 1,
      boundary MvPolynomial.X z = 0 ∧ (∀ v, (z v).IsHomogeneous 1) ∧
      ∀ t : Fin (d k),
        polynomialTorus (rename (Sigma.mk (β := fun i => Fin (d i)) k)
          (MvPolynomial.X t * z ![Pi.single t 1])) = sample F ![⟨k, t⟩] := by
  classical
  let A (t : Fin (d k)) := sample F ![⟨k, t⟩]
  let S := Finset.univ.biUnion (fun t => (A t).coeff.support)
  let c (w : TupleCoord d → ℤ) (t : Fin (d k)) := (A t).coeff w
  let a (w : TupleCoord d → ℤ) (t : Fin (d k)) := w ⟨k, t⟩
  have hd (w t) (hn : c w t ≠ 0) := exponent_one hd2 F P hF k t w (Finsupp.mem_support_iff.mpr hn)
  have hc (w : TupleCoord d → ℤ) : ∑ t, c w t = 0 := by
    have hh := congrArg (fun f : HomTorus d => f.coeff w) (sum_block F P (hF P).1 k)
    simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using hh
  obtain ⟨z, hz, hl, he⟩ := euler_of_global_weights S a c (fun w _ t hn =>
    ⟨(hd w t hn).1, fun j => (hd w t hn).2.1 ⟨k, j⟩, (hd w t hn).2.2.1⟩) (fun w _ => hc w)
  refine ⟨z, hz, hl, fun t => ?_⟩
  have term (w : TupleCoord d → ℤ) :
      polynomialTorus (rename (Sigma.mk (β := fun i => Fin (d i)) k)
        (MvPolynomial.X t * monomial (natExponent (a w) - Finsupp.single t 1) (c w t))) =
      AddMonoidAlgebra.single w (c w t) := by
    by_cases hn : c w t = 0
    · simp [hn]
    obtain ⟨_, hpos, ht, hoff⟩ := hd w t hn
    have le : Finsupp.single t 1 ≤ natExponent (a w) := by
      rw [Finsupp.single_le_iff]
      change 1 ≤ (w ⟨k, t⟩).toNat
      omega
    rw [MvPolynomial.X, monomial_mul, one_mul, add_tsub_cancel_of_le le, rename_monomial,
      polynomialTorus_monomial]
    congr 1
    funext ⟨l, j⟩
    by_cases h : l = k
    · subst l
      have hin : Function.Injective (Sigma.mk (β := fun i => Fin (d i)) k) := sigma_mk_injective
      change ((Finsupp.mapDomain (Sigma.mk (β := fun i => Fin (d i)) k) (natExponent (a w)) ⟨k, j⟩ : ℕ) : ℤ) = w ⟨k, j⟩
      rw [Finsupp.mapDomain_apply hin]
      exact Int.toNat_of_nonneg (hpos _)
    · have hnot : (⟨l, j⟩ : TupleCoord d) ∉ Set.range (Sigma.mk (β := fun i => Fin (d i)) k) := by
        rintro ⟨j', h'⟩; exact h (congrArg Sigma.fst h').symm
      change ((Finsupp.mapDomain (Sigma.mk (β := fun i => Fin (d i)) k) (natExponent (a w)) ⟨l, j⟩ : ℕ) : ℤ) = _
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, hoff _ h]
      rfl
  rw [he, Finset.mul_sum, map_sum, map_sum]
  simp_rw [term]
  change (∑ w ∈ S, AddMonoidAlgebra.single w ((A t).coeff w)) = A t
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  have hs : (A t).coeff.support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun j => (A j).coeff.support) (Finset.mem_univ t)
  rw [← Finset.sum_subset hs (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw]; simp)]
  exact Finsupp.sum_single _

abbrev OrderedPair (d : Fin m → ℕ) :=
  (k : Fin m) × {s : Fin (d k) × Fin (d k) // s.1 < s.2}

noncomputable def skewForm (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (e : OrderedPair d) : MvPolynomial (TupleCoord d) ℂ :=
  X ⟨e.1, e.2.1.2⟩ * G ⟨e.1, e.2.1.1⟩ - X ⟨e.1, e.2.1.1⟩ * G ⟨e.1, e.2.1.2⟩

private theorem skew_mem (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (k : Fin m) (a b : Fin (d k)) :
    X ⟨k, b⟩ * G ⟨k, a⟩ - X ⟨k, a⟩ * G ⟨k, b⟩ ∈ Submodule.span ℂ (Set.range (skewForm G)) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Submodule.subset_span (Set.mem_range_self (f := skewForm G) ⟨k, ⟨(a, b), h⟩⟩)
  · rw [sub_self]; exact Submodule.zero_mem _
  · have hh := Submodule.neg_mem (Submodule.span ℂ (Set.range (skewForm G)))
      (Submodule.subset_span (Set.mem_range_self (f := skewForm G) ⟨k, ⟨(b, a), h⟩⟩))
    simpa only [skewForm, neg_sub] using hh

private theorem euler_pair_mem_skew (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ)
    (k : Fin m) (z : Chains (Fin (d k)) (MvPolynomial (Fin (d k)) ℂ) 1)
    (hz : boundary X z = 0) (hl : ∀ v, (z v).IsHomogeneous 1) :
    (∑ t : Fin (d k), rename (Sigma.mk (β := fun i => Fin (d i)) k) (z ![Pi.single t 1]) * G ⟨k, t⟩) ∈
      Submodule.span ℂ (Set.range (skewForm G)) := by
  classical
  obtain ⟨B, hB⟩ := linear_euler_syzygies z hz hl
  let e (s : Fin (d k)) : Fin (d k) → ℂ := Pi.single s 1
  let c (s t : Fin (d k)) := B ![e s, e t]
  have skew (s t : Fin (d k)) : c s t = - c t s := by
    have hh := B.map_swap ![e t, e s] (by decide : (0 : Fin 2) ≠ 1)
    have he : ![e t, e s] ∘ Equiv.swap 0 1 = ![e s, e t] := by
      funext l; fin_cases l <;> simp
    rw [he] at hh; exact hh
  have hzv (t : Fin (d k)) :
      rename (Sigma.mk (β := fun i => Fin (d i)) k) (z ![e t]) =
      ∑ s : Fin (d k), c s t • X ⟨k, s⟩ := by
    rw [← hB, boundary_apply, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    change rename (Sigma.mk (β := fun i => Fin (d i)) k) (X s * C (c s t)) = _
    simp [smul_eq_C_mul, mul_comm]
  let q (s t : Fin (d k)) := c s t • (X ⟨k, s⟩ * G ⟨k, t⟩)
  have he : (∑ t : Fin (d k), rename (Sigma.mk (β := fun i => Fin (d i)) k) (z ![e t]) * G ⟨k, t⟩) =
      ∑ s, ∑ t, q s t := by
    simp_rw [hzv, Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm
  let V := Submodule.span ℂ (Set.range (skewForm G))
  have hd (s t : Fin (d k)) : q s t + q t s ∈ V := by
    have hm := V.smul_mem (c s t) (skew_mem G k t s)
    dsimp only [q]
    rw [skew t s, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    exact hm
  have hsum : (∑ s, ∑ t, (q s t + q t s)) ∈ V :=
    V.sum_mem fun s _ => V.sum_mem fun t _ => hd s t
  simp only [Finset.sum_add_distrib] at hsum
  have ht : (∑ s, ∑ t, q t s) = (∑ s, ∑ t, q s t) := Finset.sum_comm
  rw [ht, ← he, ← two_smul ℂ] at hsum
  have hh := V.smul_mem (2 : ℂ)⁻¹ hsum
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hh
  exact hh

/-- **Stage-1 Milestone: Unified Koszul–Euler Completeness Theorem.**
Handles arbitrary factor count `m`, both `μ = 2` (projected multiquadratic) and
`μ = 1` (balanced multilinear under projective triangle inequalities). -/
theorem unified_koszul_completeness
    {μ : ℕ} (hμ : μ = 1 ∨ μ = 2) (hd2 : ∀ i : Fin m, 2 ≤ d i)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hsimple : SimpleCharts G)
    (p : MvPolynomial (TupleCoord d) ℂ) (hp : BlockHomogeneous p (fun _ => μ))
    (hmem : ∀ P : Index d, aeval (chartVars P) p ∈ Ideal.span (Set.range (chartEquations G P))) :
    p ∈ Submodule.span ℂ (Set.range (skewForm G)) := by
  let P0 : Index d := fun i => ⟨0, by have := hd2 i; omega⟩
  have hm : ∀ Q : Index d, ∃ z, boundary (chartEquations G Q) z =
      constOfIsEmpty ℂ (ChartCoord Q → ℂ) (Fin 0) (aeval (chartVars Q) p) :=
    fun Q => (mem_span_iff_boundary _ _).mp (hmem Q)
  obtain ⟨F, hF, hcur⟩ := global_form hμ hbal (fun i => by have := hd2 i; omega) G hG hsimple P0 p hp hm
  choose z hz hl he using fun k : Fin m => global_euler_component hd2 F P0 hF k
  have hp_eq : p = ∑ k : Fin m, ∑ t : Fin (d k),
      rename (Sigma.mk (β := fun i => Fin (d i)) k) (z k ![Pi.single t 1]) * G ⟨k, t⟩ := by
    apply torus_injective
    let grad := logGradient G torusVariables
    have hh : evalOne F grad = polynomialTorus p := by
      rw [evalOne_apply]
      have h := DFunLike.congr_fun hcur (fun j => Fin.elim0 j)
      change F (Fin.cons grad (fun j => Fin.elim0 j)) = polynomialTorus p at h
      convert h using 2
      funext j; fin_cases j; rfl
    have expand : evalOne F grad = ∑ s, grad s * sample F ![s] := by
      have h : grad = ∑ s, grad s • Pi.single s (1 : HomTorus d) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h, map_sum]
      simp only [map_smul, sample_one, smul_eq_mul]
    rw [← hh, expand, Fintype.sum_sigma, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← he k t, map_mul, rename_X, map_mul, torus_X, map_mul]
    have hg : polynomialTorus (G ⟨k, t⟩) = aeval (fun j => (torusVariables j : HomTorus d)) (G ⟨k, t⟩) := by
      rw [torus_aeval]
    rw [hg]
    change (aeval (fun j => (torusVariables j : HomTorus d)) (G ⟨k, t⟩) *
      (↑(torusVariables ⟨k, t⟩)⁻¹ : HomTorus d)) *
      ((torusVariables ⟨k, t⟩ : HomTorus d) * _) = _
    rw [mul_assoc, ← mul_assoc (↑(torusVariables ⟨k, t⟩)⁻¹ : HomTorus d), Units.inv_mul, one_mul, mul_comm]
  rw [hp_eq]
  exact Submodule.sum_mem _ (fun k _ => euler_pair_mem_skew G k (z k) (hz k) (hl k))

/-- Corollary: pointwise vanishing on the projective zero locus + `SimpleCharts G` suffices. -/
theorem unified_koszul_completeness_of_vanishing
    {μ : ℕ} (hμ : μ = 1 ∨ μ = 2) (hd2 : ∀ i : Fin m, 2 ≤ d i)
    (hbal : μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1))
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (hsimple : SimpleCharts G)
    (p : MvPolynomial (TupleCoord d) ℂ) (hp : BlockHomogeneous p (fun _ => μ))
    (hvan : ∀ (x : TupleCoord d → ℂ),
      (∀ (k : Fin m), ∃ a : Fin (d k), x ⟨k, a⟩ ≠ 0) →
      (∀ (e : OrderedPair d), eval x (skewForm G e) = 0) →
      eval x p = 0) :
    p ∈ Submodule.span ℂ (Set.range (skewForm G)) := by
  apply unified_koszul_completeness hμ hd2 hbal G hG hsimple p hp
  intro P
  apply isRadical_of_jacobian (chartEquations G P) (hsimple P)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro u hu
  rw [zeroLocus_span] at hu
  let x : TupleCoord d → ℂ := fun s => eval u (chartVars P s)
  have hcomp : (aeval u).comp (aeval (chartVars P)) = aeval x := by
    ext s; simp [x]
  have hev : aeval u (aeval (chartVars P) p) = eval x p :=
    congrArg (fun φ : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] ℂ => φ p) hcomp
  rw [hev]
  apply hvan x
  · intro k
    refine ⟨P k, ?_⟩
    simp [x, chartVars]
  · intro ⟨k, ⟨⟨a, b⟩, _⟩⟩
    have hchart (t : Fin (d k)) :
        eval x (G ⟨k, t⟩) = x ⟨k, t⟩ * eval x (G ⟨k, P k⟩) := by
      by_cases ht : t = P k
      · subst ht; simp [x, chartVars]
      · have hz := hu _ (Set.mem_range_self ⟨⟨k, t⟩, ht⟩)
        have hg (r : Fin (d k)) :
            aeval u (aeval (chartVars P) (G ⟨k, r⟩)) = eval x (G ⟨k, r⟩) :=
          congrArg (fun φ : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] ℂ => φ (G ⟨k, r⟩)) hcomp
        simp only [chartEquations, map_sub, map_mul, aeval_X, hg] at hz
        have hxu : x ⟨k, t⟩ = u ⟨⟨k, t⟩, ht⟩ := by simp [x, chartVars, ht]
        rw [hxu]
        exact sub_eq_zero.mp hz
    simp only [skewForm, map_sub, map_mul, eval_X, hchart a, hchart b]
    ring

end UnifiedTorus

end Arxiv220608606Stage1


namespace Arxiv220608606Stage2

open MvPolynomial
open Function (update update_self update_of_ne update_eq_self)
open scoped BigOperators Matrix Topology
open OMA.S_arxiv_2206_08606
open Arxiv220608606Stage1 (Index TupleCoord ChartCoord OrderedPair chartVars chartEquations SimpleCharts BlockHomogeneous SectionGrad skewForm)

/-! ### Part 1: Generically toolkit -/

section GenericToolkit

def Generically {ι : Type} (Q : (ι → ℂ) → Prop) : Prop :=
  ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∀ t, MvPolynomial.eval t P ≠ 0 → Q t

theorem Generically.all {ι κ : Type} [Fintype κ] {Q : κ → (ι → ℂ) → Prop}
    (h : ∀ k, Generically (Q k)) : Generically (fun t => ∀ k, Q k t) := by
  classical
  choose P hP hc using h
  refine ⟨∏ k, P k, Finset.prod_ne_zero_iff.mpr (fun k _ => hP k), ?_⟩
  intro t ht k
  apply hc k t
  rw [map_prod, Finset.prod_ne_zero_iff] at ht
  exact ht _ (Finset.mem_univ _)

theorem Generically.mono {ι : Type} {P Q : (ι → ℂ) → Prop}
    (hp : Generically P) (h : ∀ t, P t → Q t) : Generically Q := by
  obtain ⟨f, hf, hc⟩ := hp
  exact ⟨f, hf, fun t ht => h t (hc t ht)⟩

theorem Generically.and {ι : Type} {P Q : (ι → ℂ) → Prop}
    (hp : Generically P) (hq : Generically Q) : Generically (fun t => P t ∧ Q t) := by
  obtain ⟨f, hf, hfc⟩ := hp
  obtain ⟨g, hg, hgc⟩ := hq
  refine ⟨f * g, mul_ne_zero hf hg, fun t ht => ?_⟩
  rw [map_mul] at ht
  exact ⟨hfc t (left_ne_zero_of_mul ht), hgc t (right_ne_zero_of_mul ht)⟩

theorem Generically.exists_good {ι : Type} {P : (ι → ℂ) → Prop} (h : Generically P) :
    ∃ t, P t := by
  obtain ⟨p, hp, hc⟩ := h
  have hne : ∃ t : ι → ℂ, eval t p ≠ 0 := by
    by_contra! hz
    exact hp (MvPolynomial.funext fun t => by rw [hz t, map_zero])
  obtain ⟨t, ht⟩ := hne
  exact ⟨t, hc t ht⟩

theorem Generically.avoid_image {ι κ : Type} [Fintype ι] [Fintype κ]
    (hd : Fintype.card κ < Fintype.card ι) (phi : ι → MvPolynomial κ ℂ) :
    Generically (fun t => ∀ u : κ → ℂ, t ≠ fun i => MvPolynomial.eval u (phi i)) := by
  have hn : ¬ AlgebraicIndependent ℂ phi := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Nat.cast_le] at hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, hzero, hP⟩ := hn
  refine ⟨P, hP, fun t ht u hu => ht ?_⟩
  subst t
  have he := congrArg (MvPolynomial.aeval (R := ℂ) u) hzero
  rw [map_zero] at he
  exact (MvPolynomial.aeval_bind₁ u phi P).symm.trans he

theorem generic_det_of_witness {ι α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α (MvPolynomial ι ℂ)) (t₀ : ι → ℂ)
    (hw : (M.map (eval t₀)).det ≠ 0) :
    Generically (fun t : ι → ℂ => (M.map (eval t)).det ≠ 0) := by
  refine ⟨M.det, ?_, fun t ht => ?_⟩
  · intro h0
    apply hw
    have h1 := (RingHom.map_det (eval t₀) M).symm
    change (M.map (eval t₀)).det = eval t₀ M.det at h1
    rw [h1, h0, map_zero]
  · have h1 := (RingHom.map_det (eval t) M).symm
    change (M.map (eval t)).det = eval t M.det at h1
    dsimp only
    rwa [h1]

end GenericToolkit

/-! ### Part 2: Arbitrary-factor basepoint-freeness (`q ≥ b`) -/

section BasepointFree

private abbrev snocN {k : ℕ} (n : Fin k → ℕ) (q : ℕ) : Fin (k + 1) → ℕ := Fin.snoc n q

private def castSnocCastSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (i : Fin k) (a : Fin (n i)) :
    Fin (snocN n q i.castSucc) :=
  Fin.cast (by simp [snocN]) a

private def castSnocLast {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (r : Fin q) :
    Fin (snocN n q (Fin.last k)) :=
  Fin.cast (by simp [snocN]) r

private def uncastSnocCastSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (i : Fin k)
    (a : Fin (snocN n q i.castSucc)) : Fin (n i) :=
  Fin.cast (by simp [snocN]) a

private def uncastSnocLast {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (r : Fin (snocN n q (Fin.last k))) : Fin q :=
  Fin.cast (by simp [snocN]) r

@[simp] private theorem uncast_castSnocCastSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (i : Fin k) (a : Fin (n i)) :
    uncastSnocCastSucc (q := q) i (castSnocCastSucc (q := q) i a) = a := by
  ext; rfl

@[simp] private theorem cast_uncastSnocCastSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (i : Fin k) (a : Fin (snocN n q i.castSucc)) :
    castSnocCastSucc i (uncastSnocCastSucc i a) = a := by
  ext; rfl

@[simp] private theorem uncast_castSnocLast {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (r : Fin q) : uncastSnocLast (n := n) (castSnocLast (n := n) r) = r := by
  ext; rfl

@[simp] private theorem cast_uncastSnocLast {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (r : Fin (snocN n q (Fin.last k))) : castSnocLast (uncastSnocLast r) = r := by
  ext; rfl

private theorem castSnocCastSucc_inj {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (i : Fin k) {a b : Fin (n i)} :
    castSnocCastSucc (q := q) i a = castSnocCastSucc (q := q) i b ↔ a = b :=
  ⟨fun h => by have := congrArg (uncastSnocCastSucc i) h; simpa using this, fun h => h ▸ rfl⟩

private theorem castSnocLast_inj {k : ℕ} {n : Fin k → ℕ} {q : ℕ} {r s : Fin q} :
    castSnocLast (n := n) r = castSnocLast (n := n) s ↔ r = s :=
  ⟨fun h => by have := congrArg (uncastSnocLast (n := n)) h; simpa using this, fun h => h ▸ rfl⟩

private def snocIndex {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (I : Index n) (r : Fin q) :
    Index (snocN n q) :=
  Fin.snoc (α := fun j => Fin (snocN n q j))
    (fun i => castSnocCastSucc i (I i))
    (castSnocLast r)

private theorem snocIndex_castSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (I : Index n) (r : Fin q)
    (i : Fin k) : snocIndex I r i.castSucc = castSnocCastSucc i (I i) := by
  simp [snocIndex]

private theorem snocIndex_last {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (I : Index n) (r : Fin q) :
    snocIndex I r (Fin.last k) = castSnocLast r := by
  simp [snocIndex]

private def snocIndexEquiv {k : ℕ} (n : Fin k → ℕ) (q : ℕ) :
    Index n × Fin q ≃ Index (snocN n q) where
  toFun p := snocIndex p.1 p.2
  invFun J := (fun i => uncastSnocCastSucc i (J i.castSucc), uncastSnocLast (J (Fin.last k)))
  left_inv p := by
    ext i
    · simp [snocIndex_castSucc]
    · simp [snocIndex_last]
  right_inv J := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [snocIndex_last]
    · simp [snocIndex_castSucc]

private theorem snocIndex_eq_iff {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    {I J : Index n} {r s : Fin q} : snocIndex I r = snocIndex J s ↔ I = J ∧ r = s := by
  have h := (snocIndexEquiv n q).injective.eq_iff (a := (I, r)) (b := (J, s))
  simpa [snocIndexEquiv] using h

private def snocVec {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) :
    ∀ j : Fin (k + 1), Fin (Fin.snoc (α := fun _ => ℕ) n q j) → ℂ :=
  Fin.snoc (α := fun j => Fin (Fin.snoc (α := fun _ => ℕ) n q j) → ℂ)
    (fun i a => x i (uncastSnocCastSucc i a))
    (fun r => y (uncastSnocLast r))

theorem snocVec_castSucc {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) (i : Fin k) (a : Fin (n i)) :
    snocVec x y i.castSucc (castSnocCastSucc i a) = x i a := by
  simp [snocVec]

theorem snocVec_last {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) (r : Fin q) :
    snocVec x y (Fin.last k) (castSnocLast r) = y r := by
  simp [snocVec]

def flattenMul {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (r : Fin q) : ℂ :=
  ∑ I : Index n, T (snocIndex I r) * ∏ i : Fin k, x i (I i)

theorem contraction_last_eq_flattenMul {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (T : Tensor (Fin.snoc n q)) (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) (r : Fin q) :
    contraction T (snocVec x y) (Fin.last k) (castSnocLast r) = flattenMul T x r := by
  unfold contraction flattenMul
  rw [Finset.sum_filter, ← (snocIndexEquiv n q).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I _
  have hprod : (∏ b ∈ Finset.univ.erase (Fin.last k), snocVec x y b (snocIndex I r b)) =
      ∏ i : Fin k, x i (I i) := by
    have he : Finset.univ.erase (Fin.last k) = Finset.univ.map Fin.castSuccEmb := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      exact ⟨fun h => ⟨j.castPred h, Fin.castSucc_castPred j h⟩,
        fun ⟨i, hi⟩ => hi ▸ Fin.castSucc_ne_last i⟩
    rw [he, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    simp [Fin.castSuccEmb_apply, snocIndex_castSucc, snocVec_castSucc]
  rw [Finset.sum_eq_single r]
  · simp [snocIndexEquiv, snocIndex_last, hprod]
  · intro s _ hsr
    have hne : snocIndex I s (Fin.last k) ≠ castSnocLast r := by
      rw [snocIndex_last]
      exact fun hc => hsr (castSnocLast_inj.mp hc)
    simp [snocIndexEquiv, hne]
  · simp

private abbrev BPParam {k : ℕ} {n : Fin k → ℕ} (q : ℕ) (c : Index n) :=
  ({I : Index n // I ≠ c} × Fin q) ⊕ ((i : Fin k) × {a : Fin (n i) // a ≠ c i})

private theorem bpParam_card_lt {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (q : ℕ) (hq : 1 + ∑ i, (n i - 1) ≤ q) (c : Index n) :
    Fintype.card (BPParam q c) < Fintype.card (Index (Fin.snoc n q)) := by
  classical
  have hcard1 : Fintype.card (Index (Fin.snoc n q)) = (Fintype.card (Index n)) * q := by
    rw [← Fintype.card_congr (snocIndexEquiv n q), Fintype.card_prod, Fintype.card_fin]
  have hD : 0 < Fintype.card (Index n) := by
    rw [Fintype.card_pi]
    exact Finset.prod_pos (fun i _ => by simp [hn i])
  have hsub : Fintype.card {I : Index n // I ≠ c} = Fintype.card (Index n) - 1 := by
    simp [Fintype.card_subtype_compl]
  have hsig : Fintype.card ((i : Fin k) × {a : Fin (n i) // a ≠ c i}) = ∑ i, (n i - 1) := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fintype.card_subtype_compl]
  rw [hcard1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hsub, hsig]
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  rw [hD', Nat.succ_sub_one, Nat.succ_mul]
  omega

private noncomputable def bpMap {k : ℕ} {n : Fin k → ℕ} (q : ℕ) (c : Index n)
    (J : Index (Fin.snoc n q)) : MvPolynomial (BPParam q c) ℂ :=
  let Ir := (snocIndexEquiv n q).symm J
  if h : Ir.1 = c then
    - ∑ I : {I : Index n // I ≠ c},
      MvPolynomial.X (Sum.inl (I, Ir.2)) *
        ∏ i : Fin k, if hi : I.val i = c i then 1 else MvPolynomial.X (Sum.inr ⟨i, ⟨I.val i, hi⟩⟩)
  else
    MvPolynomial.X (Sum.inl (⟨Ir.1, h⟩, Ir.2))

private theorem bp_chart {k : ℕ} {n : Fin k → ℕ} (q : ℕ) (c : Index n)
    (T : Tensor (Fin.snoc n q)) (x : ∀ i : Fin k, Fin (n i) → ℂ)
    (hx : ∀ i, x i (c i) = 1) (hz : ∀ r : Fin q, flattenMul T x r = 0) :
    ∃ u : BPParam q c → ℂ, T = fun J => eval u (bpMap q c J) := by
  classical
  let u : BPParam q c → ℂ := Sum.elim (fun p => T (snocIndex p.1.val p.2)) (fun s => x s.1 s.2.val)
  refine ⟨u, ?_⟩
  funext J
  obtain ⟨⟨I, r⟩, rfl⟩ := (snocIndexEquiv n q).surjective J
  change T (snocIndex I r) = eval u (bpMap q c (snocIndexEquiv n q (I, r)))
  unfold bpMap
  simp only [Equiv.symm_apply_apply]
  by_cases hI : I = c
  · subst I
    simp only [↓reduceDIte, map_neg, map_sum, map_mul, map_prod, eval_X]
    let : Fintype {I' : Index n // I' = c} := Subtype.fintype _
    let F (I' : Index n) := T (snocIndex I' r) * ∏ i : Fin k, x i (I' i)
    have hsum : T (snocIndex c r) + ∑ I' : {I' : Index n // I' ≠ c}, F I'.val = 0 := by
      have h1 : F c = T (snocIndex c r) := by simp [F, hx]
      have h2 : ∑ I' : {I' : Index n // I' = c}, F I'.val = F c :=
        Fintype.sum_subsingleton (fun I' : {I' : Index n // I' = c} => F I'.val) ⟨c, rfl⟩
      calc
        T (snocIndex c r) + ∑ I' : {I' : Index n // I' ≠ c}, F I'.val
          = F c + ∑ I' : {I' : Index n // I' ≠ c}, F I'.val := by rw [h1]
        _ = (∑ I' : {I' : Index n // I' = c}, F I'.val) +
            ∑ I' : {I' : Index n // I' ≠ c}, F I'.val := by rw [h2]
        _ = ∑ I' : Index n, F I' := Fintype.sum_subtype_add_sum_subtype (· = c) F
        _ = 0 := hz r
    rw [eq_neg_of_add_eq_zero_left hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro I' _
    simp only [F, u, Sum.elim_inl]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : I'.val i = c i
    · simp [hi, hx]
    · simp [hi]
  · simp [hI, u]

theorem generic_basepoint_free {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (q : ℕ) (hq : 1 + ∑ i, (n i - 1) ≤ q) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) =>
      ∀ x : ∀ i : Fin k, Fin (n i) → ℂ, (∀ i, x i ≠ 0) → ∃ r : Fin q, flattenMul T x r ≠ 0) := by
  have hc := Generically.all (fun c : Index n =>
    Generically.avoid_image (bpParam_card_lt hn q hq c) (bpMap q c))
  refine hc.mono ?_
  intro T ht x hx
  have hne : ∀ i : Fin k, ∃ a : Fin (n i), x i a ≠ 0 := by
    intro i
    by_contra! h
    exact hx i (funext h)
  choose c hc using hne
  by_contra! hz
  let x' (i : Fin k) (a : Fin (n i)) : ℂ := x i a / x i (c i)
  have hx' (i : Fin k) : x' i (c i) = 1 := div_self (hc i)
  have hz' (r : Fin q) : flattenMul T x' r = 0 := by
    calc
      flattenMul T x' r
        = flattenMul T x r / ∏ i : Fin k, x i (c i) := by
          unfold flattenMul
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro I _
          simp only [x', Finset.prod_div_distrib, mul_div_assoc]
      _ = 0 := by rw [hz r, zero_div]
  obtain ⟨u, hu⟩ := bp_chart q c T x' hx' hz'
  exact ht c u hu

end BasepointFree

/-! ### Part 3: Arbitrary-factor `GeomSimplicity` (both unprojected `μ = 1` and projected `μ = 2`) -/

section GenericSimplicity

section SharedIncidence

variable {m : ℕ} {d : Fin m → ℕ} {R S : Type} [CommRing R] [CommRing S]

private def neigh (c I : Index d) (j : Fin m) : Prop :=
  I = update c j (I j)

private theorem neigh_other {c I : Index d} {j : Fin m} (h : neigh c I j)
    {k : Fin m} (hk : k ≠ j) : I k = c k := by
  simpa [update_of_ne hk] using congrFun h k

private theorem neigh_unique {c I : Index d} (hi : I ≠ c) {j k : Fin m}
    (hj : neigh c I j) (hk : neigh c I k) : j = k := by
  by_contra hn
  apply hi
  funext i
  by_cases h : i = j
  · exact neigh_other hk (h ▸ hn)
  · exact neigh_other hj h

private noncomputable def point (c : Index d) (v : Index d → R) (j : Fin m)
    (p : Fin (d j)) : R := if p = c j then 1 else v (update c j p)

private def qnorm (x : ∀ j : Fin m, Fin (d j) → R) (j : Fin m) : R :=
  ∑ p, (x j p) ^ 2

private def weight (x : ∀ j : Fin m, Fin (d j) → R) (I : Index d) (j : Fin m) : R :=
  ∏ k ∈ Finset.univ.erase j, x k (I k)

private noncomputable def shell (c : Index d) (v : Index d → R)
    (x : ∀ j : Fin m, Fin (d j) → R) (l : Fin m → R) (I : Index d) : R := by
  classical
  exact if h : ∃ j, neigh c I j then
    let j := h.choose
    l j * x j (I j) - ∑ J ∈ Finset.univ.erase I,
      if J j = I j then v J * weight x J j else 0
  else v I

private noncomputable def build (c : Index d) (v : Index d → R)
    (x : ∀ j : Fin m, Fin (d j) → R) (l : Fin m → R) (val : R) (I : Index d) : R :=
  if I = c then val - ∑ J ∈ Finset.univ.erase c, shell c v x l J * ∏ k, x k (J k)
  else shell c v x l I

private noncomputable def parameters (c : Index d) (T : Tensor d)
    (x : ∀ j : Fin m, Fin (d j) → ℂ) (s : ℂ) (I : Index d) : ℂ := by
  classical
  exact if I = c then s else if h : ∃ j, neigh c I j then x h.choose (I h.choose) else T I

private theorem recovered_point (c : Index d) (T : Tensor d)
    (x : ∀ j : Fin m, Fin (d j) → ℂ) (hx : ∀ j, x j (c j) = 1) (s : ℂ)
    (j : Fin m) (p : Fin (d j)) :
    point c (parameters c T x s) j p = x j p := by
  classical
  by_cases hp : p = c j
  · simp [point, hp, hx]
  have hi : update c j p ≠ c := fun h => hp (by simpa using congrFun h j)
  have hj : neigh c (update c j p) j := by simp [neigh]
  have he : ∃ k, neigh c (update c j p) k := ⟨j, hj⟩
  simp only [point, if_neg hp, parameters, if_neg hi, dif_pos he]
  rw [neigh_unique hi he.choose_spec hj, update_self]

private def volume (T : Tensor d) (x : ∀ j : Fin m, Fin (d j) → ℂ) : ℂ :=
  ∑ I : Index d, T I * ∏ k, x k (I k)

private theorem compat (T : Tensor d) (x : ∀ j : Fin m, Fin (d j) → ℂ) (l : Fin m → ℂ)
    (hl : ∀ j p, contraction T x j p = l j * x j p) (j : Fin m) :
    l j * qnorm x j = volume T x := by
  calc
    l j * qnorm x j = ∑ p, contraction T x j p * x j p := by
      simp [qnorm, Finset.mul_sum, hl, pow_two, mul_assoc]
    _ = ∑ p, ∑ I : Index d, (if I j = p then T I * ∏ b ∈ Finset.univ.erase j, x b (I b) else 0) * x j p := by
      apply Finset.sum_congr rfl
      intro p _
      unfold contraction
      rw [Finset.sum_filter, Finset.sum_mul]
    _ = volume T x := by
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_comm]
      unfold volume
      apply Finset.sum_congr rfl
      intro I _
      simp [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

private theorem recovered_tensor (c : Index d) (T : Tensor d)
    (x : ∀ j : Fin m, Fin (d j) → ℂ) (hx : ∀ j, x j (c j) = 1) (l : Fin m → ℂ)
    (hl : ∀ j p, contraction T x j p = l j * x j p) (s : ℂ) :
    build c (parameters c T x s) x l (volume T x) = T := by
  classical
  have hs (I : Index d) (hi : I ≠ c) : shell c (parameters c T x s) x l I = T I := by
    unfold shell
    split_ifs with he
    · let j := he.choose
      have hj : neigh c I j := he.choose_spec
      have hp : I j ≠ c j := by
        intro h; exact hi (by simpa [neigh, h, update_eq_self] using hj)
      let f (J : Index d) := if J j = I j then T J * weight x J j else 0
      have hsum : ∑ J ∈ Finset.univ.erase I,
          (if J j = I j then parameters c T x s J * weight x J j else 0) =
          ∑ J ∈ Finset.univ.erase I, f J := by
        apply Finset.sum_congr rfl
        intro J hJ
        by_cases h : J j = I j
        · have hn : J ≠ c := fun e => hp (h ▸ congrFun e j)
          have hnone : ¬ ∃ k, neigh c J k := by
            rintro ⟨k, hk⟩
            by_cases e : j = k
            · subst k
              exact (Finset.mem_erase.mp hJ).1 (hk.trans ((congrArg (update c j) h).trans hj.symm))
            · exact hp (h ▸ neigh_other hk e)
          simp [f, h, parameters, hn, hnone]
        · simp [f, h]
      change _ - _ = _
      rw [← hl, hsum]
      have hcontr : contraction T x j (I j) = ∑ J : Index d, f J := by
        unfold contraction f weight
        rw [Finset.sum_filter]
      rw [hcontr, ← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
      have hw : weight x I j = 1 := Finset.prod_eq_one fun k hk => by
        rw [neigh_other hj (Finset.mem_erase.mp hk).1, hx]
      simp [f, hw]
    · simp [parameters, hi, he]
  funext I
  by_cases hi : I = c
  · subst I
    simp only [build, if_true, volume]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    rw [Finset.sum_congr rfl (fun J hJ => congrArg (· * ∏ k, x k (J k))
      (hs J (Finset.mem_erase.mp hJ).1))]
    simp [hx]
  · simpa only [build, if_neg hi] using hs I hi

private def sectionL (x : ∀ j : Fin m, Fin (d j) → R) (s : R) (j : Fin m) : R :=
  s * ∏ k ∈ Finset.univ.erase j, qnorm x k

private noncomputable def tensorPoly (c : Index d) : Index d → MvPolynomial (Index d) ℂ :=
  let v := (X : Index d → MvPolynomial (Index d) ℂ)
  let x := point c v
  build c v x (sectionL x (v c)) (v c * ∏ j, qnorm x j)

private theorem map_build (f : R →+* S) (c : Index d) (v : Index d → R)
    (x : ∀ j : Fin m, Fin (d j) → R) (l : Fin m → R) (val : R) (I : Index d) :
    f (build c v x l val I) = build c (fun J => f (v J)) (fun j p => f (x j p))
      (fun j => f (l j)) (f val) I := by
  classical
  have hs (J : Index d) : f (shell c v x l J) =
      shell c (fun K => f (v K)) (fun j p => f (x j p)) (fun j => f (l j)) J := by
    unfold shell
    split_ifs <;> simp [weight, apply_ite f]
  unfold build
  split_ifs <;> simp [hs]

private theorem eval_tensorPoly (c : Index d) (v : Index d → ℂ) (I : Index d) :
    eval v (tensorPoly c I) = build c v (point c v) (sectionL (point c v) (v c))
      (v c * ∏ j, qnorm (point c v) j) I := by
  have hp (j : Fin m) (p : Fin (d j)) : eval v (point c X j p) = point c v j p := by
    unfold point; split_ifs <;> simp
  simp only [tensorPoly, map_build, eval_X, sectionL, qnorm, map_mul, map_prod, map_sum, map_pow, hp]
  rfl

private theorem tensorPoly_unit (c : Index d) :
    ∃ v : Index d → ℂ, (fun I => eval v (tensorPoly c I)) = Pi.single c 1 ∧
      point c v = fun j => Pi.single (c j) 1 := by
  classical
  let T : Tensor d := Pi.single c 1
  let x : ∀ j : Fin m, Fin (d j) → ℂ := fun j => Pi.single (c j) 1
  let v := parameters c T x 1
  have hx (j) : x j (c j) = 1 := by simp [x]
  have hv : point c v = x := funext fun j => funext (recovered_point c T x hx 1 j)
  have hc : v c = 1 := by simp [v, parameters]
  have hq (j) : qnorm x j = 1 := by
    unfold qnorm
    rw [Finset.sum_eq_single (c j)] <;> simp_all [x, Pi.single_eq_of_ne]
  have hl (j p) : contraction T x j p = 1 * x j p := by
    unfold contraction
    rw [Finset.sum_filter, Finset.sum_eq_single c]
    · by_cases h : p = c j
      · simp [h, T, hx]
      · simp [Ne.symm h, h, x, Pi.single_eq_of_ne]
    · intro I _ h
      simp [T, Pi.single_eq_of_ne h]
    · simp
  have hval : volume T x = 1 := by
    by_cases hm : 0 < m
    · let j0 : Fin m := ⟨0, hm⟩
      simpa [hq] using (compat T x (fun _ => 1) hl j0).symm
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      unfold volume
      rw [Finset.sum_eq_single c]
      · simp only [T, Pi.single_eq_same, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      · intro I _ hI; exact (hI (Subsingleton.elim I c)).elim
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
  have ht : (fun I => eval v (tensorPoly c I)) = T := by
    have hh := recovered_tensor c T x hx (fun _ => 1) hl 1
    rw [hval] at hh
    have hsl : sectionL x 1 = fun _ => 1 := by funext j; simp [sectionL, hq]
    simpa only [eval_tensorPoly, hv, hc, hsl, hq, Finset.prod_const_one, mul_one] using hh
  exact ⟨v, ht, hv⟩

private theorem relation {ι : Type} [Fintype ι] (phi : ι → MvPolynomial ι ℂ)
    {h : MvPolynomial ι ℂ} (hh : h ≠ 0) :
    ∃ B : MvPolynomial (Option ι) ℂ, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧
      (∀ T, eval (fun o : Option ι => o.elim 0 T) B = eval T P) ∧
      ∀ v, eval (fun o : Option ι => o.elim (eval v h) (fun j => eval v (phi j))) B = 0 := by
  classical
  let w (o : Option ι) := o.elim h phi
  have hi : ¬ AlgebraicIndependent ℂ w := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp [trdeg_of_isDomain] at hc
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨A, hA, hne⟩ := hi
  let e := optionEquivLeft ℂ ι
  obtain ⟨q, hq, hX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (e A) ((map_ne_zero_iff e e.injective).mpr hne) 0
  simp only [map_zero, sub_zero] at hq hX
  have hz : aeval w (e.symm q) = 0 := by
    have hp := congrArg (fun z => aeval w (e.symm z)) hq
    simp only [AlgEquiv.symm_apply_apply, hA, map_mul, map_pow] at hp
    have hu : aeval w (e.symm Polynomial.X) = h := by simp [e, optionEquivLeft_symm_X, w]
    rw [hu] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ hh)
  refine ⟨e.symm q, q.coeff 0, fun hzero => hX (Polynomial.X_dvd_iff.mpr hzero), ?_, ?_⟩
  · intro T
    rw [optionEquivLeft_elim_eval]
    simp [e, ← Polynomial.coeff_zero_eq_eval_zero]
  · intro v
    have hc : (aeval v).comp (aeval w) =
        aeval (fun o : Option ι => o.elim (eval v h) (fun j => eval v (phi j))) := by
      ext o; cases o <;> simp [w, aeval_eq_eval]
    change aeval _ _ = _
    rw [← hc, AlgHom.comp_apply, hz, map_zero]

private theorem build_parameters (c : Index d) (T : Tensor d)
    (x y : ∀ j : Fin m, Fin (d j) → ℂ) (s : ℂ) (l : Fin m → ℂ) (val : ℂ) :
    build c (parameters c T x s) y l val = build c (parameters c T x 0) y l val := by
  classical
  have heq (I : Index d) (hi : I ≠ c) :
      parameters c T x s I = parameters c T x 0 I := by simp [parameters, hi]
  have hs (I : Index d) (hi : I ≠ c) : shell c (parameters c T x s) y l I =
      shell c (parameters c T x 0) y l I := by
    unfold shell
    split_ifs with he
    · dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro J _
      split_ifs with hj
      · congr 1
        apply heq
        rintro rfl
        apply hi
        simpa [neigh, ← hj, update_eq_self] using he.choose_spec
      · rfl
    · exact heq I hi
  funext I
  unfold build
  split_ifs with hi
  · congr 1
    exact Finset.sum_congr rfl fun J hJ => congrArg (· * _) (hs J (Finset.mem_erase.mp hJ).1)
  · exact hs I hi

private theorem deform_block {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (hx : x i = 1)
    (hq : ∑ p, (x p) ^ 2 = 0) (δ : ℂ → ℂ) (hδ : ContinuousAt δ 0) (h0 : δ 0 = 0) :
    ∃ y : ℂ → Fin n → ℂ, y 0 = x ∧ (∀ t, y t i = 1) ∧
      (∀ t, ∑ p, (y t p) ^ 2 = δ t) ∧ ∀ p, ContinuousAt (fun t => y t p) 0 := by
  classical
  obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ x k ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single i] at hq
    · simp [hx] at hq
    · intro k _ hki; simp [h k hki]
    · simp
  let z (t : ℂ) := x k * (1 + δ t / (x k) ^ 2).sqrt
  have hz (t) : (z t) ^ 2 = (x k) ^ 2 + δ t := by
    dsimp only [z]
    rw [mul_pow, Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
    field_simp
  have hz0 : z 0 = x k := by simp [z, h0]
  have hzcont : ContinuousAt z 0 := by
    have hh : ContinuousAt (fun t => 1 + δ t / (x k) ^ 2) 0 := by fun_prop
    have hs : ContinuousAt Complex.sqrt (1 + δ 0 / (x k) ^ 2) := by
      rw [h0, zero_div, add_zero]
      exact Complex.continuousAt_sqrt (Or.inl (by simp))
    exact continuousAt_const.mul (hs.comp (f := fun t => 1 + δ t / (x k) ^ 2) hh)
  refine ⟨fun t => update x k (z t), ?_, fun t => ?_, fun t => ?_, fun p => ?_⟩
  · simp [hz0, update_eq_self]
  · simpa only [update_of_ne (Ne.symm hki)] using hx
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hq ⊢
    simp only [update_self, hz]
    rw [Finset.sum_congr rfl (fun p hp => congrArg (· ^ 2)
      (update_of_ne (Finset.mem_erase.mp hp).1 (z t) x))]
    linear_combination hq
  · by_cases hp : p = k
    · simpa [hp] using hzcont
    · simpa only [update_of_ne hp] using (continuousAt_const : ContinuousAt (fun _ : ℂ => x p) 0)

private theorem deform_factor {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (hx : x i = 1)
    (l : ℂ) (hl : l * ∑ p, (x p) ^ 2 = 0) :
    ∃ (y : ℂ → Fin n → ℂ) (g : ℂ → ℂ), y 0 = x ∧ g 0 = l ∧
      (∀ t, y t i = 1) ∧ (∀ t, g t * ∑ p, (y t p) ^ 2 = t ^ 2) ∧
      (∀ p, ContinuousAt (fun t => y t p) 0) ∧ ContinuousAt g 0 := by
  classical
  by_cases hq : ∑ p, (x p) ^ 2 = 0
  · by_cases h : l = 0
    · obtain ⟨y, hy, hi, hs, hc⟩ := deform_block x i hx hq id continuousAt_id rfl
      exact ⟨y, id, hy, h.symm, hi, fun t => by rw [hs]; exact (sq t).symm, hc, continuousAt_id⟩
    · obtain ⟨y, hy, hi, hs, hc⟩ := deform_block x i hx hq (fun t => t ^ 2 / l)
          (by fun_prop) (by simp)
      exact ⟨y, fun _ => l, hy, rfl, hi, fun t => by rw [hs]; field_simp, hc, continuousAt_const⟩
  · have h := (mul_eq_zero.mp hl).resolve_right hq
    refine ⟨fun _ => x, fun t => t ^ 2 / ∑ p, (x p) ^ 2, rfl, by simp [h], fun _ => hx,
      fun t => div_mul_cancel₀ _ hq, fun _ => continuousAt_const, by fun_prop⟩

private theorem cont_build (c : Index d) (T : Tensor d)
    (y : ℂ → ∀ j : Fin m, Fin (d j) → ℂ) (g : ℂ → Fin m → ℂ)
    (hy : ∀ j p, ContinuousAt (fun t => y t j p) 0)
    (hg : ∀ j, ContinuousAt (fun t => g t j) 0) (I : Index d) :
    ContinuousAt (fun t => build c (parameters c T (y t) 0) (y t) (g t) (t ^ 2) I) 0 := by
  classical
  have hc (J : Index d) : ContinuousAt (fun t => parameters c T (y t) 0 J) 0 := by
    unfold parameters
    split_ifs <;> first | apply continuousAt_const | apply hy
  have hw (J : Index d) (j : Fin m) : ContinuousAt (fun t => weight (y t) J j) 0 := by
    unfold weight; fun_prop
  have hs (J : Index d) : ContinuousAt (fun t => shell c (parameters c T (y t) 0) (y t) (g t) J) 0 := by
    unfold shell
    split_ifs with he
    · dsimp only
      apply ContinuousAt.sub (by fun_prop)
      have ht (K : Index d) : ContinuousAt (fun t : ℂ => if K he.choose = J he.choose then
          parameters c T (y t) 0 K * weight (y t) K he.choose else 0) 0 := by
        split_ifs <;> fun_prop
      fun_prop
    · apply hc
  unfold build
  split_ifs <;> fun_prop

/-- Generic incidence principle: for ANY polynomial functional `J(T, x)` of `(T, x)` that does not
vanish identically on `(tensorPoly c, point c X)`, generically every singular tuple `(T, x)`
normalized at `c` satisfies `J(T, x) ≠ 0` (including isotropic points via continuous deformation). -/
private theorem generic_incidence_poly (c : Index d)
    (Jpoly : MvPolynomial (Index d ⊕ TupleCoord d) ℂ)
    (hJne : aeval (Sum.elim (tensorPoly c) (fun (s : TupleCoord d) => point c X s.1 s.2)) Jpoly ≠ 0) :
    Generically (fun T : Tensor d => ∀ x : ∀ j : Fin m, Fin (d j) → ℂ,
      (∀ j, x j (c j) = 1) →
      (∀ j, ∃ l : ℂ, ∀ p, contraction T x j p = l * x j p) →
      eval (Sum.elim T (fun (s : TupleCoord d) => x s.1 s.2)) Jpoly ≠ 0) := by
  let h : MvPolynomial (Index d) ℂ :=
    aeval (Sum.elim (tensorPoly c) (fun (s : TupleCoord d) => point c X s.1 s.2)) Jpoly
  obtain ⟨B, P, hP, h0, hB⟩ := relation (tensorPoly c) hJne
  have heval_h (v : Index d → ℂ) :
      eval v h = eval (Sum.elim (fun I => eval v (tensorPoly c I)) (fun (s : TupleCoord d) => point c v s.1 s.2)) Jpoly := by
    have hcomp : (aeval v).comp (aeval (Sum.elim (tensorPoly c) (fun (s : TupleCoord d) => point c X s.1 s.2))) =
        aeval (Sum.elim (fun I => eval v (tensorPoly c I)) (fun (s : TupleCoord d) => point c v s.1 s.2)) := by
      ext (I | ⟨j, p⟩)
      · simp
      · simp [point]; split_ifs <;> simp
    exact congrArg (fun φ : MvPolynomial (Index d ⊕ TupleCoord d) ℂ →ₐ[ℂ] ℂ => φ Jpoly) hcomp
  have hreg (T : Tensor d) (x : ∀ j : Fin m, Fin (d j) → ℂ) (hx : ∀ j, x j (c j) = 1)
      (l : Fin m → ℂ) (val : ℂ) (hl : ∀ j, l j * qnorm x j = val) (hn : ∀ j, qnorm x j ≠ 0) :
      let U := build c (parameters c T x 0) x l val
      eval (fun o : Option (Index d) =>
        o.elim (eval (Sum.elim U (fun (s : TupleCoord d) => x s.1 s.2)) Jpoly) U) B = 0 := by
    let s := val / ∏ j, qnorm x j
    let v := parameters c T x s
    have hv : point c v = x := funext fun j => funext (recovered_point c T x hx s j)
    have hc : v c = s := by simp [v, parameters]
    have hprod := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => hn j)
    have hval : s * ∏ j, qnorm x j = val := div_mul_cancel₀ _ hprod
    have hsl : sectionL x s = l := by
      funext j
      apply mul_right_cancel₀ (hn j)
      rw [hl, sectionL, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _), hval]
    have ht : (fun I => eval v (tensorPoly c I)) = build c (parameters c T x 0) x l val := by
      simp only [eval_tensorPoly, hv, hc, hsl, hval]
      exact build_parameters c T x x s l val
    have hBv := hB v
    rw [heval_h v, ht, hv] at hBv
    exact hBv
  refine ⟨P, hP, fun T hT x hx hl hJ0 => ?_⟩
  choose l hl using hl
  have hrec := recovered_tensor c T x hx l hl 0
  have hcomp := compat T x l hl
  have hzero : eval (fun o : Option (Index d) =>
      o.elim (eval (Sum.elim T (fun (s : TupleCoord d) => x s.1 s.2)) Jpoly) T) B = 0 := by
    by_cases hval : volume T x = 0
    · choose y g hy hg hnorm hcompat hcy hcg using fun j =>
        deform_factor (x j) (c j) (hx j) (l j) ((hcomp j).trans hval)
      let Y (t : ℂ) : ∀ j : Fin m, Fin (d j) → ℂ := fun j => y j t
      let L (t : ℂ) := fun j => g j t
      let U (t : ℂ) := build c (parameters c T (Y t) 0) (Y t) (L t) (t ^ 2)
      have hY : Y 0 = x := funext hy
      have hL : L 0 = l := funext hg
      have hU : U 0 = T := by
        simpa only [U, hY, hL, zero_pow (by decide : 2 ≠ 0), hval] using hrec
      let W (t : ℂ) (o : Option (Index d)) :=
        o.elim (eval (Sum.elim (U t) (fun (s : TupleCoord d) => Y t s.1 s.2)) Jpoly) (U t)
      have hcu := cont_build c T Y L hcy hcg
      have hcontJ : ContinuousAt (fun t => eval (Sum.elim (U t) (fun (s : TupleCoord d) => Y t s.1 s.2)) Jpoly) 0 := by
        apply (MvPolynomial.continuous_eval Jpoly).continuousAt.comp
        apply continuousAt_pi.mpr
        rintro (I | ⟨j, p⟩)
        · exact hcu I
        · exact hcy j p
      have hc : ContinuousAt W 0 := by
        apply continuousAt_pi.mpr
        rintro (_ | I)
        · exact hcontJ
        · exact hcu I
      have he (t : ℂ) (ht : t ≠ 0) : eval (W t) B = 0 :=
        hreg T (Y t) (fun j => hnorm j t) (L t) (t ^ 2) (fun j => hcompat j t)
          (fun j h => (pow_ne_zero 2 ht) (by
            rw [← hcompat j t]; change g j t * qnorm (Y t) j = 0; rw [h, mul_zero]))
      have hc' : ContinuousAt (fun t => eval (W t) B) 0 := (continuous_eval B).continuousAt.comp hc
      have hlim : eval (W 0) B ∈ ({0} : Set ℂ) :=
        isClosed_singleton.mem_of_tendsto (hc'.continuousWithinAt (s := {0}ᶜ))
          (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => he t ht))
      simpa only [Set.mem_singleton_iff, W, hU, hY] using hlim
    · have hn (j) : qnorm x j ≠ 0 := fun h => hval (by rw [← hcomp j, h, mul_zero])
      simpa only [hrec] using hreg T x hx l (volume T x) hcomp hn
  rw [hJ0, h0] at hzero
  exact hT hzero

theorem scale_contraction (T : Tensor d) (x : ∀ j : Fin m, Fin (d j) → ℂ) (s : Fin m → ℂ)
    (j : Fin m) (p : Fin (d j)) :
    contraction T (fun k q => s k * x k q) j p =
      (∏ k ∈ Finset.univ.erase j, s k) * contraction T x j p := by
  unfold contraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  simp [Finset.prod_mul_distrib, mul_left_comm]

end SharedIncidence

/-! #### Case A: Unprojected simplicity (`μ = 1`) -/

section UnprojectedSimplicity

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable def unprojGrad (T : Tensor d) (s : TupleCoord d) : MvPolynomial (TupleCoord d) ℂ :=
  ∑ I : Index d, if I s.1 = s.2 then
    C (T I) * ∏ j ∈ Finset.univ.erase s.1, X ⟨j, I j⟩ else 0

theorem unprojGrad_eval (T : Tensor d) (x : ∀ i : Fin m, Fin (d i) → ℂ) (k : Fin m) (a : Fin (d k)) :
    eval (fun s => x s.1 s.2) (unprojGrad T ⟨k, a⟩) = contraction T x k a := by
  unfold unprojGrad contraction
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : I k = a <;> simp [h]

theorem unprojGrad_section (T : Tensor d) : SectionGrad 1 (unprojGrad T) := by
  intro k a l
  unfold unprojGrad
  apply IsWeightedHomogeneous.sum
  intro I _
  by_cases hI : I k = a
  · rw [if_pos hI]
    apply IsWeightedHomogeneous.C_mul
    let deg (j : Fin m) := if j = l then 1 else 0
    have hsum : (∑ j ∈ Finset.univ.erase k, deg j) = if l = k then 1 - 1 else 1 := by
      by_cases hlk : l = k
      · subst hlk; simp [deg]
      · simp [deg, hlk]
    dsimp only
    rw [← hsum]
    exact IsWeightedHomogeneous.prod _ _ deg (fun j _ => by
      simpa [deg] using isWeightedHomogeneous_X ℂ (fun s : TupleCoord d => if s.1 = l then 1 else 0) ⟨j, I j⟩)
  · rw [if_neg hI]
    exact isWeightedHomogeneous_zero ℂ _ _

private noncomputable def unprojSub (P : Index d) (z : TupleCoord d) :
    MvPolynomial (Index d ⊕ ChartCoord P) ℂ :=
  if h : z.2 ≠ P z.1 then X (Sum.inr ⟨z, h⟩) else 1

private noncomputable def unprojEvalG (P : Index d) (z : TupleCoord d) :
    MvPolynomial (Index d ⊕ ChartCoord P) ℂ :=
  ∑ I : Index d, if I z.1 = z.2 then
    X (Sum.inl I) * ∏ j ∈ Finset.univ.erase z.1, unprojSub P ⟨j, I j⟩ else 0

private noncomputable def unprojChartEqnPoly (P : Index d) (s : ChartCoord P) :
    MvPolynomial (Index d ⊕ ChartCoord P) ℂ :=
  unprojEvalG P s.1 - X (Sum.inr s) * unprojEvalG P ⟨s.1.1, P s.1.1⟩

private theorem eval_unprojChartEqnPoly (P : Index d) (T : Tensor d) (s : ChartCoord P) :
    aeval (Sum.elim (fun I => C (T I)) (fun t => X t)) (unprojChartEqnPoly P s) =
      chartEquations (unprojGrad T) P s := by
  let φ : MvPolynomial (Index d ⊕ ChartCoord P) ℂ →ₐ[ℂ] MvPolynomial (ChartCoord P) ℂ :=
    aeval (Sum.elim (fun I => C (T I)) (fun t => X t))
  have hsub (z : TupleCoord d) : φ (unprojSub P z) = chartVars P z := by
    unfold unprojSub chartVars; by_cases h : z.2 ≠ P z.1 <;> simp [φ, h]
  have hG (z : TupleCoord d) : φ (unprojEvalG P z) = aeval (chartVars P) (unprojGrad T z) := by
    unfold unprojEvalG unprojGrad
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hI : I z.1 = z.2
    · rw [if_pos hI, if_pos hI, map_mul, map_mul, map_prod, map_prod]
      congr 1
      · simp [φ]
      · apply Finset.prod_congr rfl
        intro j _; rw [aeval_X]; exact hsub ⟨j, I j⟩
    · rw [if_neg hI, if_neg hI, map_zero, map_zero]
  unfold unprojChartEqnPoly chartEquations
  change φ _ = _
  rw [map_sub, map_mul, hG, hG]
  simp [φ]

private noncomputable def unprojJacPolyFull (P : Index d) :
    MvPolynomial (Index d ⊕ TupleCoord d) ℂ :=
  (Matrix.of fun s t : ChartCoord P =>
    aeval (Sum.elim (fun I => X (Sum.inl I)) (fun z => X (Sum.inr z.1)))
      (pderiv (Sum.inr t) (unprojChartEqnPoly P s))).det

private theorem pderiv_subst_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : α → ℂ) (q : MvPolynomial (α ⊕ β) ℂ) (t : β) :
    pderiv t (aeval (Sum.elim (fun a => C (T a)) (fun b => X b)) q) =
      aeval (Sum.elim (fun a => C (T a)) (fun b => X b)) (pderiv (Sum.inr t) q) := by
  let φ : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial β ℂ :=
    aeval (Sum.elim (fun a => C (T a)) (fun b => X b))
  change pderiv t (φ q) = φ (pderiv (Sum.inr t) q)
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    cases i with
    | inl a =>
      have h1 : φ (X (Sum.inl a)) = C (T a) := by simp [φ]
      rw [h1, pderiv_C, pderiv_X_of_ne (by simp), map_zero, mul_zero]
    | inr b =>
      have h1 : φ (X (Sum.inr b)) = X b := by simp [φ]
      rw [h1]
      by_cases h : b = t
      · subst h; rw [pderiv_X_self, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne h, pderiv_X_of_ne (by simp [h]), map_zero]

private theorem eval_unprojJacPolyFull (P : Index d) (T : Tensor d)
    (x : ∀ j : Fin m, Fin (d j) → ℂ) :
    eval (Sum.elim T (fun (s : TupleCoord d) => x s.1 s.2)) (unprojJacPolyFull P) =
      (Matrix.of fun s t : ChartCoord P =>
        eval (fun r : ChartCoord P => x r.1.1 r.1.2)
          (pderiv t (chartEquations (unprojGrad T) P s))).det := by
  unfold unprojJacPolyFull
  rw [RingHom.map_det]
  congr 1
  ext s t
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← eval_unprojChartEqnPoly P T s, pderiv_subst_left]
  have hcomp :
      (aeval (Sum.elim T (fun (z : TupleCoord d) => x z.1 z.2))).comp
        (aeval (Sum.elim (fun I => X (Sum.inl I)) (fun z : ChartCoord P => X (Sum.inr z.1)))) =
      (aeval (fun r : ChartCoord P => x r.1.1 r.1.2)).comp
        (aeval (Sum.elim (fun I => C (T I)) (fun r : ChartCoord P => X r))) := by
    ext (I | r) <;> simp
  exact congrArg (fun φ : MvPolynomial (Index d ⊕ ChartCoord P) ℂ →ₐ[ℂ] ℂ =>
    φ (pderiv (Sum.inr t) (unprojChartEqnPoly P s))) hcomp

private theorem unproj_unit_eqn (P : Index d) (s : ChartCoord P) :
    chartEquations (unprojGrad (Pi.single P 1)) P s = - X s := by
  classical
  have h1 (k : Fin m) (a : Fin (d k)) :
      aeval (chartVars P) (unprojGrad (Pi.single P 1) ⟨k, a⟩) = if P k = a then 1 else 0 := by
    unfold unprojGrad
    rw [map_sum, Finset.sum_eq_single P]
    · by_cases h : P k = a
      · simp only [h, ↓reduceIte, Pi.single_eq_same, map_one, map_prod, aeval_X, one_mul]
        exact Finset.prod_eq_one fun j _ => by simp [chartVars]
      · simp [h]
    · intro I _ hI
      by_cases h : I k = a <;> simp [h, Pi.single_eq_of_ne hI]
    · simp
  unfold chartEquations
  rw [h1 s.1.1 s.1.2, h1 s.1.1 (P s.1.1)]
  simp [Ne.symm s.2]

theorem generic_simpleCharts_unproj (d : Fin m → ℕ) :
    HoldsGenerically (fun T : Tensor d => SimpleCharts (unprojGrad T)) := by
  apply Generically.all
  intro P
  have hne : aeval (Sum.elim (tensorPoly P) (fun (s : TupleCoord d) => point P X s.1 s.2))
      (unprojJacPolyFull P) ≠ 0 := by
    obtain ⟨v, hvT, hvx⟩ := tensorPoly_unit P
    intro h0
    have he := congrArg (eval v) h0
    rw [map_zero] at he
    have hcomp : (aeval v).comp (aeval (Sum.elim (tensorPoly P) (fun (s : TupleCoord d) => point P X s.1 s.2))) =
        aeval (Sum.elim (fun I => eval v (tensorPoly P I)) (fun (s : TupleCoord d) => point P v s.1 s.2)) := by
      ext (I | ⟨j, a⟩)
      · simp
      · simp [point]; split_ifs <;> simp
    have he' : eval (Sum.elim (Pi.single P 1)
          (fun (s : TupleCoord d) => Pi.single (M := fun _ => ℂ) (P s.1) 1 s.2))
        (unprojJacPolyFull P) = 0 := by
      have h1 := congrArg (fun φ : MvPolynomial (Index d ⊕ TupleCoord d) ℂ →ₐ[ℂ] ℂ =>
        φ (unprojJacPolyFull P)) hcomp
      change eval v _ = _ at h1
      rw [hvT, hvx] at h1
      exact h1.symm.trans he
    rw [eval_unprojJacPolyFull P (Pi.single P 1) (fun j => Pi.single (M := fun _ => ℂ) (P j) 1)] at he'
    have hmat : (Matrix.of fun s t : ChartCoord P =>
        eval (fun r : ChartCoord P => Pi.single (M := fun _ => ℂ) (P r.1.1) 1 r.1.2)
          (pderiv t (chartEquations (unprojGrad (Pi.single P 1)) P s))) = -1 := by
      ext s t
      simp only [Matrix.of_apply]
      rw [unproj_unit_eqn]
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst]
    rw [hmat, Matrix.det_neg, Matrix.det_one] at he'
    simp at he'
  refine (generic_incidence_poly P (unprojJacPolyFull P) hne).mono ?_
  intro T hT u hu
  let x : ∀ j : Fin m, Fin (d j) → ℂ := fun j a => eval u (chartVars P ⟨j, a⟩)
  have hx1 (j : Fin m) : x j (P j) = 1 := by simp [x, chartVars]
  have hxu (r : ChartCoord P) : x r.1.1 r.1.2 = u r := by simp [x, chartVars, r.2]
  have hprop (j : Fin m) : ∃ l : ℂ, ∀ a, contraction T x j a = l * x j a := by
    refine ⟨contraction T x j (P j), fun a => ?_⟩
    by_cases ha : a = P j
    · subst ha; simp [hx1]
    · have hz := hu ⟨⟨j, a⟩, ha⟩
      have hcomp : (aeval u).comp (aeval (chartVars P)) = aeval (fun (s : TupleCoord d) => x s.1 s.2) := by
        ext s; simp [x]
      have hg (b : Fin (d j)) : eval u (aeval (chartVars P) (unprojGrad T ⟨j, b⟩)) = contraction T x j b := by
        have := congrArg (fun φ : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] ℂ => φ (unprojGrad T ⟨j, b⟩)) hcomp
        exact this.trans (unprojGrad_eval T x j b)
      simp only [chartEquations, map_sub, map_mul, eval_X, hg] at hz
      rw [hxu ⟨⟨j, a⟩, ha⟩, mul_comm]
      exact sub_eq_zero.mp hz
  have hdet := hT x hx1 hprop
  rw [eval_unprojJacPolyFull] at hdet
  simpa only [hxu] using hdet

end UnprojectedSimplicity

/-! #### Case B: Projected simplicity (`μ = 2`, `q ≥ b`) -/

section ProjectedSimplicity

variable {k : ℕ} {n : Fin k → ℕ} {q : ℕ}

noncomputable def flattenPoly (T : Tensor (Fin.snoc n q)) (r : Fin q) :
    MvPolynomial (TupleCoord n) ℂ :=
  ∑ I : Index n, C (T (snocIndex I r)) * ∏ j : Fin k, X ⟨j, I j⟩

noncomputable def partialFlattenPoly (T : Tensor (Fin.snoc n q)) (r : Fin q) (s : TupleCoord n) :
    MvPolynomial (TupleCoord n) ℂ :=
  ∑ I : Index n, if I s.1 = s.2 then
    C (T (snocIndex I r)) * ∏ j ∈ Finset.univ.erase s.1, X ⟨j, I j⟩ else 0

/-- Block gradient of `f_A(x) = 1/2 (Au)^t (Au)` in block `s.1`, coordinate `s.2`. -/
noncomputable def projGrad (T : Tensor (Fin.snoc n q)) (s : TupleCoord n) :
    MvPolynomial (TupleCoord n) ℂ :=
  ∑ r : Fin q, partialFlattenPoly T r s * flattenPoly T r

theorem projGrad_section (T : Tensor (Fin.snoc n q)) : SectionGrad 2 (projGrad T) := by
  intro i a l
  unfold projGrad
  apply IsWeightedHomogeneous.sum
  intro r _
  have h1 : (partialFlattenPoly T r ⟨i, a⟩).IsWeightedHomogeneous
      (fun s => if s.1 = l then 1 else 0) (if l = i then 0 else 1) := by
    unfold partialFlattenPoly
    apply IsWeightedHomogeneous.sum
    intro I _
    by_cases hI : I i = a
    · rw [if_pos hI]
      apply IsWeightedHomogeneous.C_mul
      let deg (j : Fin k) := if j = l then 1 else 0
      have hsum : (∑ j ∈ Finset.univ.erase i, deg j) = if l = i then 0 else 1 := by
        by_cases hli : l = i
        · subst hli; simp [deg]
        · simp [deg, hli]
      rw [← hsum]
      exact IsWeightedHomogeneous.prod _ _ deg (fun j _ => by
        simpa [deg] using isWeightedHomogeneous_X ℂ (fun s : TupleCoord n => if s.1 = l then 1 else 0) ⟨j, I j⟩)
    · rw [if_neg hI]
      exact isWeightedHomogeneous_zero ℂ _ _
  have h2 : (flattenPoly T r).IsWeightedHomogeneous (fun s => if s.1 = l then 1 else 0) 1 := by
    unfold flattenPoly
    apply IsWeightedHomogeneous.sum
    intro I _
    apply IsWeightedHomogeneous.C_mul
    let deg (j : Fin k) := if j = l then 1 else 0
    have hsum : (∑ j : Fin k, deg j) = 1 := by simp [deg]
    rw [← hsum]
    exact IsWeightedHomogeneous.prod _ _ deg (fun j _ => by
      simpa [deg] using isWeightedHomogeneous_X ℂ (fun s : TupleCoord n => if s.1 = l then 1 else 0) ⟨j, I j⟩)
  have hmul := h1.mul h2
  by_cases hli : l = i
  · subst hli; simpa using hmul
  · simpa [hli] using hmul

theorem projGrad_eval (T : Tensor (Fin.snoc n q)) (x : ∀ i : Fin k, Fin (n i) → ℂ)
    (i : Fin k) (a : Fin (n i)) :
    eval (fun s => x s.1 s.2) (projGrad T ⟨i, a⟩) =
      contraction T (snocVec x (flattenMul T x)) i.castSucc (castSnocCastSucc i a) := by
  unfold projGrad partialFlattenPoly flattenPoly contraction
  rw [map_sum, Finset.sum_filter, ← (snocIndexEquiv n q).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I _
  have hiff : snocIndexEquiv n q (I, r) i.castSucc = castSnocCastSucc i a ↔ I i = a := by
    simp only [snocIndexEquiv, Equiv.coe_fn_mk, snocIndex_castSucc, castSnocCastSucc_inj]
  by_cases hI : I i = a
  · rw [if_pos hI, if_pos (hiff.mpr hI)]
    simp only [map_mul, eval_C, map_prod, eval_X, map_sum, snocIndexEquiv, Equiv.coe_fn_mk]
    have hprod : (∏ b ∈ Finset.univ.erase i.castSucc, snocVec x (flattenMul T x) b (snocIndex I r b)) =
        (∏ j ∈ Finset.univ.erase i, x j (I j)) *
          ∑ J : Index n, T (snocIndex J r) * ∏ j : Fin k, x j (J j) := by
      have hlast : Fin.last k ∈ Finset.univ.erase i.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hlast, mul_comm]
      congr 1
      · have he : (Finset.univ.erase i.castSucc).erase (Fin.last k) =
            (Finset.univ.erase i).map Fin.castSuccEmb := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨hnl, hni⟩
            refine ⟨j.castPred hnl, ?_, Fin.castSucc_castPred j hnl⟩
            intro heq; apply hni; rw [← Fin.castSucc_castPred j hnl, heq]
          · rintro ⟨l, hli, rfl⟩
            exact ⟨Fin.castSucc_ne_last l, fun h => hli (Fin.castSucc_injective k h)⟩
        rw [he, Finset.prod_map]
        apply Finset.prod_congr rfl
        intro j _
        simp [Fin.castSuccEmb_apply, snocIndex_castSucc, snocVec_castSucc]
      · simp [snocIndex_last, snocVec_last, flattenMul]
    rw [hprod]
    ring
  · rw [if_neg hI, if_neg (mt hiff.mp hI)]
    simp

private noncomputable def projSub (P : Index n) (z : TupleCoord n) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ :=
  if h : z.2 ≠ P z.1 then X (Sum.inr ⟨z, h⟩) else 1

private noncomputable def projFlat (P : Index n) (r : Fin q) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ :=
  ∑ I : Index n, X (Sum.inl (snocIndex I r)) * ∏ j : Fin k, projSub P ⟨j, I j⟩

private noncomputable def projPFlat (P : Index n) (r : Fin q) (z : TupleCoord n) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ :=
  ∑ I : Index n, if I z.1 = z.2 then
    X (Sum.inl (snocIndex I r)) * ∏ j ∈ Finset.univ.erase z.1, projSub P ⟨j, I j⟩ else 0

private noncomputable def projEvalG (P : Index n) (z : TupleCoord n) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ :=
  ∑ r : Fin q, projPFlat P r z * projFlat P r

private noncomputable def projChartEqnPoly (P : Index n) (s : ChartCoord P) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ :=
  projEvalG P s.1 - X (Sum.inr s) * projEvalG P ⟨s.1.1, P s.1.1⟩

private theorem eval_projChartEqnPoly (P : Index n) (T : Tensor (Fin.snoc n q)) (s : ChartCoord P) :
    aeval (Sum.elim (fun I => C (T I)) (fun t => X t)) (projChartEqnPoly P s) =
      chartEquations (projGrad T) P s := by
  let φ : MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ →ₐ[ℂ] MvPolynomial (ChartCoord P) ℂ :=
    aeval (Sum.elim (fun I => C (T I)) (fun t => X t))
  have hsub (z : TupleCoord n) : φ (projSub P z) = chartVars P z := by
    unfold projSub chartVars; by_cases h : z.2 ≠ P z.1 <;> simp [φ, h]
  have hflat (r : Fin q) : φ (projFlat P r) = aeval (chartVars P) (flattenPoly T r) := by
    unfold projFlat flattenPoly
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [map_mul, map_mul, map_prod, map_prod]
    congr 1
    · simp [φ]
    · apply Finset.prod_congr rfl
      intro j _; rw [aeval_X]; exact hsub ⟨j, I j⟩
  have hpflat (r : Fin q) (z : TupleCoord n) :
      φ (projPFlat P r z) = aeval (chartVars P) (partialFlattenPoly T r z) := by
    unfold projPFlat partialFlattenPoly
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hI : I z.1 = z.2
    · rw [if_pos hI, if_pos hI, map_mul, map_mul, map_prod, map_prod]
      congr 1
      · simp [φ]
      · apply Finset.prod_congr rfl
        intro j _; rw [aeval_X]; exact hsub ⟨j, I j⟩
    · rw [if_neg hI, if_neg hI, map_zero, map_zero]
  have hG (z : TupleCoord n) : φ (projEvalG P z) = aeval (chartVars P) (projGrad T z) := by
    unfold projEvalG projGrad
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul, map_mul, hflat r, hpflat r z]
  unfold projChartEqnPoly chartEquations
  change φ _ = _
  rw [map_sub, map_mul, hG, hG]
  simp [φ]

private noncomputable def projJacPolyFull (P : Index n) :
    MvPolynomial (Index (Fin.snoc n q) ⊕ TupleCoord (Fin.snoc n q)) ℂ :=
  (Matrix.of fun s t : ChartCoord P =>
    aeval (Sum.elim (fun I => X (Sum.inl I))
        (fun z : ChartCoord P => X (Sum.inr ⟨z.1.1.castSucc, castSnocCastSucc z.1.1 z.1.2⟩)))
      (pderiv (Sum.inr t) (projChartEqnPoly P s))).det

private theorem eval_projJacPolyFull (P : Index n) (T : Tensor (Fin.snoc n q))
    (z : ∀ j : Fin (k + 1), Fin (Fin.snoc (α := fun _ => ℕ) n q j) → ℂ) :
    eval (Sum.elim T (fun (s : TupleCoord (Fin.snoc n q)) => z s.1 s.2)) (projJacPolyFull P) =
      (Matrix.of fun s t : ChartCoord P =>
        eval (fun r : ChartCoord P => z r.1.1.castSucc (castSnocCastSucc r.1.1 r.1.2))
          (pderiv t (chartEquations (projGrad T) P s))).det := by
  unfold projJacPolyFull
  rw [RingHom.map_det]
  congr 1
  ext s t
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← eval_projChartEqnPoly P T s, pderiv_subst_left]
  have hcomp :
      (aeval (Sum.elim T (fun (s : TupleCoord (Fin.snoc n q)) => z s.1 s.2))).comp
        (aeval (Sum.elim (fun I => X (Sum.inl I))
          (fun r : ChartCoord P => X (Sum.inr ⟨r.1.1.castSucc, castSnocCastSucc r.1.1 r.1.2⟩)))) =
      (aeval (fun r : ChartCoord P => z r.1.1.castSucc (castSnocCastSucc r.1.1 r.1.2))).comp
        (aeval (Sum.elim (fun I => C (T I)) (fun r : ChartCoord P => X r))) := by
    ext (I | r) <;> simp
  exact congrArg (fun φ : MvPolynomial (Index (Fin.snoc n q) ⊕ ChartCoord P) ℂ →ₐ[ℂ] ℂ =>
    φ (pderiv (Sum.inr t) (projChartEqnPoly P s))) hcomp

private theorem proj_unit_eqn (P : Index n) (r₀ : Fin q) (s : ChartCoord P) :
    chartEquations (projGrad (Pi.single (snocIndex P r₀) 1)) P s = - X s := by
  classical
  let T : Tensor (Fin.snoc n q) := Pi.single (snocIndex P r₀) 1
  have hflat (r : Fin q) : aeval (chartVars P) (flattenPoly T r) = if r = r₀ then 1 else 0 := by
    unfold flattenPoly
    rw [map_sum, Finset.sum_eq_single P]
    · by_cases hr : r = r₀
      · subst hr
        simp only [↓reduceIte, T, Pi.single_eq_same, map_one, map_prod, aeval_X, one_mul]
        exact Finset.prod_eq_one fun j _ => by simp [chartVars]
      · have hne : snocIndex P r ≠ snocIndex P r₀ := fun h => hr (snocIndex_eq_iff.mp h).2
        simp [hr, T, Pi.single_eq_of_ne hne]
    · intro I _ hI
      have hne : snocIndex I r ≠ snocIndex P r₀ := fun h => hI (snocIndex_eq_iff.mp h).1
      simp [T, Pi.single_eq_of_ne hne]
    · simp
  have hpflat (r : Fin q) (i : Fin k) (a : Fin (n i)) :
      aeval (chartVars P) (partialFlattenPoly T r ⟨i, a⟩) =
        if r = r₀ ∧ P i = a then 1 else 0 := by
    unfold partialFlattenPoly
    rw [map_sum, Finset.sum_eq_single P]
    · by_cases ha : P i = a
      · by_cases hr : r = r₀
        · subst hr
          simp only [ha, and_self, ↓reduceIte, T, Pi.single_eq_same, map_one, map_prod, aeval_X, one_mul]
          exact Finset.prod_eq_one fun j _ => by simp [chartVars]
        · have hne : snocIndex P r ≠ snocIndex P r₀ := fun h => hr (snocIndex_eq_iff.mp h).2
          simp [ha, hr, T, Pi.single_eq_of_ne hne]
      · simp [ha]
    · intro I _ hI
      have hne : snocIndex I r ≠ snocIndex P r₀ := fun h => hI (snocIndex_eq_iff.mp h).1
      by_cases ha : I i = a <;> simp [ha, T, Pi.single_eq_of_ne hne]
    · simp
  have hG (i : Fin k) (a : Fin (n i)) :
      aeval (chartVars P) (projGrad T ⟨i, a⟩) = if P i = a then 1 else 0 := by
    unfold projGrad
    rw [map_sum, Finset.sum_eq_single r₀]
    · rw [map_mul, hflat r₀, hpflat r₀ i a]; simp
    · intro r _ hr; rw [map_mul, hflat r, if_neg hr, mul_zero]
    · simp
  unfold chartEquations
  rw [hG s.1.1 s.1.2, hG s.1.1 (P s.1.1)]
  simp [Ne.symm s.2]

theorem generic_simpleCharts_proj (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (q : ℕ) (hq : 1 + ∑ i, (n i - 1) ≤ q) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) => SimpleCharts (projGrad T)) := by
  have hallP : Generically (fun T : Tensor (Fin.snoc n q) =>
      ∀ (P : Index n) (r₀ : Fin q) (z : ∀ j : Fin (k + 1), Fin (Fin.snoc (α := fun _ => ℕ) n q j) → ℂ),
        (∀ j, z j (snocIndex P r₀ j) = 1) →
        (∀ j, ∃ l : ℂ, ∀ a, contraction T z j a = l * z j a) →
        eval (Sum.elim T (fun (s : TupleCoord (Fin.snoc n q)) => z s.1 s.2)) (projJacPolyFull P) ≠ 0) := by
    apply Generically.all
    intro P
    apply Generically.all
    intro r₀
    let c := snocIndex P r₀
    have hne : aeval (Sum.elim (tensorPoly c) (fun (s : TupleCoord (Fin.snoc n q)) => point c X s.1 s.2))
        (projJacPolyFull P) ≠ 0 := by
      obtain ⟨v, hvT, hvx⟩ := tensorPoly_unit c
      intro h0
      have he := congrArg (eval v) h0
      rw [map_zero] at he
      have hcomp : (aeval v).comp
          (aeval (Sum.elim (tensorPoly c) (fun (s : TupleCoord (Fin.snoc n q)) => point c X s.1 s.2))) =
          aeval (Sum.elim (fun I => eval v (tensorPoly c I))
            (fun (s : TupleCoord (Fin.snoc n q)) => point c v s.1 s.2)) := by
        ext (I | ⟨j, a⟩)
        · simp
        · simp [point]; split_ifs <;> simp
      have he' : eval (Sum.elim (Pi.single c 1)
            (fun (s : TupleCoord (Fin.snoc n q)) => Pi.single (M := fun _ => ℂ) (c s.1) 1 s.2))
          (projJacPolyFull P) = 0 := by
        have h1 := congrArg (fun φ : MvPolynomial (Index (Fin.snoc n q) ⊕ TupleCoord (Fin.snoc n q)) ℂ →ₐ[ℂ] ℂ =>
          φ (projJacPolyFull P)) hcomp
        change eval v _ = _ at h1
        rw [hvT, hvx] at h1
        exact h1.symm.trans he
      rw [eval_projJacPolyFull P (Pi.single c 1) (fun j => Pi.single (M := fun _ => ℂ) (c j) 1)] at he'
      have hmat : (Matrix.of fun s t : ChartCoord P =>
          eval (fun r : ChartCoord P =>
            Pi.single (M := fun _ => ℂ) (c r.1.1.castSucc) 1 (castSnocCastSucc r.1.1 r.1.2))
            (pderiv t (chartEquations (projGrad (Pi.single c 1)) P s))) = -1 := by
        ext s t
        simp only [Matrix.of_apply]
        rw [proj_unit_eqn P r₀ s]
        by_cases hst : s = t
        · subst hst; simp
        · simp [hst]
      rw [hmat, Matrix.det_neg, Matrix.det_one] at he'
      simp at he'
    exact generic_incidence_poly c (projJacPolyFull P) hne
  refine (Generically.and (generic_basepoint_free n hn q hq) hallP).mono ?_
  rintro T ⟨hbp, hinc⟩ P u hu
  let x : ∀ i : Fin k, Fin (n i) → ℂ := fun i a => eval u (chartVars P ⟨i, a⟩)
  have hx1 (i : Fin k) : x i (P i) = 1 := by simp [x, chartVars]
  have hxne (i : Fin k) : x i ≠ 0 := fun h => one_ne_zero ((hx1 i).symm.trans (congrFun h (P i)))
  obtain ⟨r₀, hr₀⟩ := hbp x hxne
  let y : Fin q → ℂ := fun r => (flattenMul T x r₀)⁻¹ * flattenMul T x r
  let z := snocVec x y
  have hz1 (j : Fin (k + 1)) : z j (snocIndex P r₀ j) = 1 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [z, snocIndex_last, snocVec_last, y, inv_mul_cancel₀ hr₀]
    · simp [z, snocIndex_castSucc, snocVec_castSucc, hx1]
  have hcomp : (aeval u).comp (aeval (chartVars P)) = aeval (fun (s : TupleCoord n) => x s.1 s.2) := by
    ext s; simp [x]
  have hprop (j : Fin (k + 1)) : ∃ l : ℂ, ∀ a, contraction T z j a = l * z j a := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · refine ⟨flattenMul T x r₀, fun a => ?_⟩
      rw [← cast_uncastSnocLast a]
      dsimp only [z]
      rw [contraction_last_eq_flattenMul, snocVec_last]
      simp [y, ← mul_assoc, mul_inv_cancel₀ hr₀]
    · have hscale : ∀ a : Fin (n i),
          contraction T z i.castSucc (castSnocCastSucc i a) =
          (flattenMul T x r₀)⁻¹ *
            contraction T (snocVec x (flattenMul T x)) i.castSucc (castSnocCastSucc i a) := by
        intro a
        let sc : Fin (k + 1) → ℂ := Fin.snoc (fun _ => 1) (flattenMul T x r₀)⁻¹
        have hz_sc : z = fun j b => sc j * snocVec x (flattenMul T x) j b := by
          funext j
          refine Fin.lastCases ?_ (fun l => ?_) j <;> funext b
          · dsimp only [z, sc]
            rw [← cast_uncastSnocLast b, snocVec_last, snocVec_last, Fin.snoc_last]
          · dsimp only [z, sc]
            rw [← cast_uncastSnocCastSucc l b, snocVec_castSucc, snocVec_castSucc,
              Fin.snoc_castSucc, one_mul]
        rw [hz_sc, scale_contraction]
        congr 1
        have hlast : Fin.last k ∈ Finset.univ.erase i.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hlast]
        have hones : (∏ j ∈ (Finset.univ.erase i.castSucc).erase (Fin.last k), sc j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          have hnl : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
          rw [← Fin.castSucc_castPred j hnl]
          exact Fin.snoc_castSucc (α := fun _ => ℂ) (flattenMul T x r₀)⁻¹ (fun _ => 1) (j.castPred hnl)
        simp [sc, hones]
      refine ⟨(flattenMul T x r₀)⁻¹ * eval (fun s => x s.1 s.2) (projGrad T ⟨i, P i⟩), fun a => ?_⟩
      rw [← cast_uncastSnocCastSucc i a]
      let a' := uncastSnocCastSucc i a
      change contraction T z i.castSucc (castSnocCastSucc i a') = _ * z i.castSucc (castSnocCastSucc i a')
      rw [hscale a', ← projGrad_eval]
      dsimp only [z]
      rw [snocVec_castSucc]
      by_cases ha : a' = P i
      · rw [ha]; simp [hx1]
      · have hz := hu ⟨⟨i, a'⟩, ha⟩
        have hg (b : Fin (n i)) :
            eval u (aeval (chartVars P) (projGrad T ⟨i, b⟩)) = eval (fun s => x s.1 s.2) (projGrad T ⟨i, b⟩) :=
          congrArg (fun φ : MvPolynomial (TupleCoord n) ℂ →ₐ[ℂ] ℂ => φ (projGrad T ⟨i, b⟩)) hcomp
        simp only [chartEquations, map_sub, map_mul, eval_X, hg] at hz
        have hxu : x i a' = u ⟨⟨i, a'⟩, ha⟩ := by simp [x, chartVars, ha]
        rw [hxu, sub_eq_zero.mp hz]
        ring
  have hdet := hinc P r₀ z hz1 hprop
  rw [eval_projJacPolyFull] at hdet
  have hz_eq : (fun r : ChartCoord P => z r.1.1.castSucc (castSnocCastSucc r.1.1 r.1.2)) = u := by
    funext r
    simp [z, snocVec_castSucc, x, chartVars, r.2]
  simpa only [hz_eq] using hdet

end ProjectedSimplicity

end GenericSimplicity

/-! ### Part 4: Star-tensor single-point witness for generic independence of projected skew forms -/

section StarWitness

variable {k : ℕ}

private def zeroIdx {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) : Index n :=
  fun i => ⟨0, hn i⟩

private abbrev StarNode {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :=
  Option ((i : Fin k) × {a : Fin (n i) // a ≠ zeroIdx hn i})

private def starIdx {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) : StarNode hn → Index n
  | none => zeroIdx hn
  | some ⟨i, a, _⟩ => update (zeroIdx hn) i a

private def starWeight {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) : StarNode hn → ℂ
  | none => 1
  | some ⟨_, a, _⟩ => (a.val + 1 : ℂ)

private def testPoint {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (e : OrderedPair n) :
    TupleCoord n → ℂ :=
  fun ⟨i, t⟩ =>
    if h : i = e.1 then
      let t' : Fin (n e.1) := h ▸ t
      (if t' = e.2.1.1 then 1 else 0) + (if t' = e.2.1.2 then 1 else 0)
    else
      if t = zeroIdx hn i then 1 else 0

private theorem starNode_card {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :
    Fintype.card (StarNode hn) = 1 + ∑ i : Fin k, (n i - 1) := by
  classical
  rw [Fintype.card_option, Fintype.card_sigma, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Fintype.card_subtype_compl]

private noncomputable def starTensor {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (hn0 : ∀ i, 0 < n i) (row : StarNode hn0 ↪ Fin q) : Tensor (Fin.snoc n q) :=
  fun J =>
    let Ir := (snocIndexEquiv n q).symm J
    if h : ∃ s : StarNode hn0, starIdx hn0 s = Ir.1 ∧ row s = Ir.2 then
      starWeight hn0 h.choose
    else 0

private theorem starTensor_diag {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (hn0 : ∀ i, 0 < n i) (row : StarNode hn0 ↪ Fin q) (e₁ e₂ : OrderedPair n) :
    eval (testPoint hn0 e₁) (skewForm (projGrad (starTensor hn0 row)) e₂) =
      if e₁ = e₂ then ((e₁.2.1.1.val + 1 : ℂ) ^ 2 - (e₁.2.1.2.val + 1 : ℂ) ^ 2) else 0 := by
  classical
  let T₀ := starTensor hn0 row
  have hT₀_snoc (I : Index n) (r : Fin q) :
      T₀ (snocIndex I r) = if h : ∃ s : StarNode hn0, starIdx hn0 s = I ∧ row s = r then
        starWeight hn0 h.choose else 0 := by
    change T₀ (snocIndexEquiv n q (I, r)) = _
    simp [T₀, starTensor]
  have hT₀_star (s : StarNode hn0) : T₀ (snocIndex (starIdx hn0 s) (row s)) = starWeight hn0 s := by
    rw [hT₀_snoc, dif_pos ⟨s, rfl, rfl⟩]
    congr 1
    exact row.injective (Exists.choose_spec (⟨s, rfl, rfl⟩ : ∃ s', starIdx hn0 s' = starIdx hn0 s ∧ row s' = row s)).2
  have hT₀_zero (I : Index n) (r : Fin q) (h : ¬ ∃ s : StarNode hn0, starIdx hn0 s = I ∧ row s = r) :
      T₀ (snocIndex I r) = 0 := by
    rw [hT₀_snoc, dif_neg h]
  let x := testPoint hn0 e₁
  have hflat_val (r : Fin q) :
      eval x (flattenPoly T₀ r) =
      if h : ∃ s : StarNode hn0, row s = r then
        starWeight hn0 h.choose * ∏ j : Fin k, x ⟨j, starIdx hn0 h.choose j⟩
      else 0 := by
    unfold flattenPoly
    rw [map_sum]
    by_cases hr : ∃ s : StarNode hn0, row s = r
    · obtain ⟨s, rfl⟩ := hr
      rw [dif_pos ⟨s, rfl⟩, Finset.sum_eq_single (starIdx hn0 s)]
      · have hs_eq : (Exists.choose (⟨s, rfl⟩ : ∃ s', row s' = row s)) = s :=
          row.injective (Exists.choose_spec (⟨s, rfl⟩ : ∃ s', row s' = row s))
        rw [hs_eq, map_mul, eval_C, map_prod, hT₀_star s]
        simp
      · intro I _ hI
        have hno : ¬ ∃ s' : StarNode hn0, starIdx hn0 s' = I ∧ row s' = row s := by
          rintro ⟨s', hsI, hsr⟩
          exact hI ((row.injective hsr) ▸ hsI.symm)
        rw [hT₀_zero I (row s) hno]
        simp
      · simp
    · rw [dif_neg hr]
      apply Finset.sum_eq_zero
      intro I _
      have hno : ¬ ∃ s : StarNode hn0, starIdx hn0 s = I ∧ row s = r :=
        fun ⟨s, _, hsr⟩ => hr ⟨s, hsr⟩
      rw [hT₀_zero I r hno]
      simp
  have hpflat_val (s : StarNode hn0) (i : Fin k) (a : Fin (n i)) :
      eval x (partialFlattenPoly T₀ (row s) ⟨i, a⟩) =
      if starIdx hn0 s i = a then
        starWeight hn0 s * ∏ j ∈ Finset.univ.erase i, x ⟨j, starIdx hn0 s j⟩
      else 0 := by
    unfold partialFlattenPoly
    rw [map_sum, Finset.sum_eq_single (starIdx hn0 s)]
    · by_cases ha : starIdx hn0 s i = a
      · simp [ha, hT₀_star s]
      · simp [ha]
    · intro I _ hI
      have hno : ¬ ∃ s' : StarNode hn0, starIdx hn0 s' = I ∧ row s' = row s := by
        rintro ⟨s', hsI, hsr⟩
        exact hI ((row.injective hsr) ▸ hsI.symm)
      by_cases ha : I i = a <;> simp [ha, hT₀_zero I (row s) hno]
    · simp
  have hgrad_sum (i : Fin k) (a : Fin (n i)) :
      eval x (projGrad T₀ ⟨i, a⟩) =
      ∑ s : StarNode hn0,
        (if starIdx hn0 s i = a then
          (starWeight hn0 s) ^ 2 *
            (∏ j ∈ Finset.univ.erase i, x ⟨j, starIdx hn0 s j⟩) *
            (∏ j : Fin k, x ⟨j, starIdx hn0 s j⟩)
        else 0) := by
    unfold projGrad
    rw [map_sum]
    have hsub : (∑ r : Fin q, eval x (partialFlattenPoly T₀ r ⟨i, a⟩ * flattenPoly T₀ r)) =
        ∑ r ∈ Finset.univ.image row, eval x (partialFlattenPoly T₀ r ⟨i, a⟩ * flattenPoly T₀ r) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hnr
      rw [map_mul, hflat_val r, dif_neg]
      · simp
      · rintro ⟨s, rfl⟩; exact hnr (Finset.mem_image_of_mem row (Finset.mem_univ s))
    rw [hsub, Finset.sum_image (fun s₁ _ s₂ _ h => row.injective h)]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_mul, hpflat_val s i a, hflat_val (row s), dif_pos ⟨s, rfl⟩]
    have hs_eq : (Exists.choose (⟨s, rfl⟩ : ∃ s', row s' = row s)) = s :=
      row.injective (Exists.choose_spec (⟨s, rfl⟩ : ∃ s', row s' = row s))
    rw [hs_eq]
    by_cases ha : starIdx hn0 s i = a
    · simp [ha]; ring
    · simp [ha]
  have hx_other {j : Fin k} (hj : j ≠ e₁.1) (t : Fin (n j)) :
      x ⟨j, t⟩ = if t = zeroIdx hn0 j then 1 else 0 := by
    simp [x, testPoint, hj]
  have hx_self (t : Fin (n e₁.1)) :
      x ⟨e₁.1, t⟩ = (if t = e₁.2.1.1 then 1 else 0) + (if t = e₁.2.1.2 then 1 else 0) := by
    simp [x, testPoint]
  have hprod_star (s : StarNode hn0) :
      (∏ j : Fin k, x ⟨j, starIdx hn0 s j⟩) =
      match s with
      | none => x ⟨e₁.1, zeroIdx hn0 e₁.1⟩
      | some ⟨l, t, _⟩ => if h : l = e₁.1 then x ⟨e₁.1, h ▸ t⟩ else 0 := by
    cases s with
    | none =>
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₁.1)]
      have h1 : (∏ j ∈ Finset.univ.erase e₁.1, x ⟨j, starIdx hn0 none j⟩) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [hx_other (Finset.mem_erase.mp hj).1]; simp [starIdx]
      rw [h1, mul_one]; rfl
    | some p =>
      obtain ⟨l, t, ht⟩ := p
      by_cases hl : l = e₁.1
      · subst l
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₁.1)]
        have h1 : (∏ j ∈ Finset.univ.erase e₁.1, x ⟨j, starIdx hn0 (some ⟨e₁.1, t, ht⟩) j⟩) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hjl := (Finset.mem_erase.mp hj).1
            rw [hx_other hjl]; simp [starIdx, update_of_ne hjl]
        rw [h1, mul_one]; simp [starIdx]
      · dsimp only
        rw [dif_neg hl]
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        rw [hx_other hl]
        simp [starIdx, ht]
  obtain ⟨i, ⟨⟨a, b⟩, hab⟩⟩ := e₂
  rw [skewForm, map_sub, map_mul, map_mul, eval_X, eval_X]
  change x ⟨i, b⟩ * eval x (projGrad T₀ ⟨i, a⟩) - x ⟨i, a⟩ * eval x (projGrad T₀ ⟨i, b⟩) = _
  by_cases hi : i = e₁.1
  · subst i
    have hgrad_self (t : Fin (n e₁.1)) :
        eval x (projGrad T₀ ⟨e₁.1, t⟩) = ((t.val + 1 : ℂ) ^ 2) * x ⟨e₁.1, t⟩ := by
      rw [hgrad_sum e₁.1 t]
      by_cases ht0 : t = zeroIdx hn0 e₁.1
      · rw [Finset.sum_eq_single (none : StarNode hn0)]
        · have h1 : (∏ j ∈ Finset.univ.erase e₁.1, x ⟨j, starIdx hn0 none j⟩) = 1 :=
            Finset.prod_eq_one fun j hj => by
              rw [hx_other (Finset.mem_erase.mp hj).1]; simp [starIdx]
          rw [hprod_star none, h1, ht0]
          simp [starIdx, starWeight, zeroIdx]
        · rintro (_ | ⟨l, u, hu⟩) _ hsne
          · exact (hsne rfl).elim
          · by_cases hl : l = e₁.1
            · subst l
              have hne : starIdx hn0 (some ⟨e₁.1, u, hu⟩) e₁.1 ≠ t := by
                simp [starIdx, ht0, hu]
              simp [hne]
            · rw [hprod_star (some ⟨l, u, hu⟩)]; dsimp only; rw [dif_neg hl]; simp
        · simp
      · rw [Finset.sum_eq_single (some ⟨e₁.1, t, ht0⟩ : StarNode hn0)]
        · have h1 : (∏ j ∈ Finset.univ.erase e₁.1, x ⟨j, starIdx hn0 (some ⟨e₁.1, t, ht0⟩) j⟩) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have hji := (Finset.mem_erase.mp hj).1
              rw [hx_other hji]; simp [starIdx, update_of_ne hji]
          rw [hprod_star (some ⟨e₁.1, t, ht0⟩)]; dsimp only
          rw [dif_pos rfl, h1]
          simp [starIdx, starWeight]
        · rintro (_ | ⟨l, u, hu⟩) _ hsne
          · have hne : starIdx hn0 none e₁.1 ≠ t := fun h => ht0 h.symm
            simp [hne]
          · by_cases hl : l = e₁.1
            · subst l
              have hut : u ≠ t := fun h => hsne (by subst h; rfl)
              have hne : starIdx hn0 (some ⟨e₁.1, u, hu⟩) e₁.1 ≠ t := by simp [starIdx, hut]
              simp [hne]
            · rw [hprod_star (some ⟨l, u, hu⟩)]; dsimp only; rw [dif_neg hl]; simp
        · simp
    rw [hgrad_self a, hgrad_self b]
    have hfactor : x ⟨e₁.1, b⟩ * ((a.val + 1 : ℂ) ^ 2 * x ⟨e₁.1, a⟩) -
        x ⟨e₁.1, a⟩ * ((b.val + 1 : ℂ) ^ 2 * x ⟨e₁.1, b⟩) =
        ((a.val + 1 : ℂ) ^ 2 - (b.val + 1 : ℂ) ^ 2) * (x ⟨e₁.1, a⟩ * x ⟨e₁.1, b⟩) := by ring
    rw [hfactor]
    obtain ⟨i', ⟨⟨c, d'⟩, hcd⟩⟩ := e₁
    dsimp at a b hab hfactor hx_self ⊢
    have hprod_ab : x ⟨i', a⟩ * x ⟨i', b⟩ = if a = c ∧ b = d' then 1 else 0 := by
      rw [hx_self a, hx_self b]
      by_cases h1 : a = c ∧ b = d'
      · rcases h1 with ⟨rfl, rfl⟩
        rw [if_pos rfl, if_neg (ne_of_lt hab), if_neg (ne_of_gt hab), if_pos rfl, if_pos ⟨rfl, rfl⟩]
        ring
      · rw [if_neg h1]
        by_cases ha1 : a = c
        · have hb2 : b ≠ d' := fun hb2 => h1 ⟨ha1, hb2⟩
          have hb1 : b ≠ c := by rw [← ha1]; exact ne_of_gt hab
          rw [if_neg hb1, if_neg hb2]; ring
        · by_cases ha2 : a = d'
          · have hb1 : b ≠ c := fun hb1 => lt_asymm hab (ha2 ▸ hb1 ▸ hcd)
            have hb2 : b ≠ d' := by rw [← ha2]; exact ne_of_gt hab
            rw [if_neg hb1, if_neg hb2]; ring
          · rw [if_neg ha1, if_neg ha2]; ring
    rw [hprod_ab]
    by_cases heq : (⟨i', ⟨(c, d'), hcd⟩⟩ : OrderedPair n) = ⟨i', ⟨(a, b), hab⟩⟩
    · have hpair : a = c ∧ b = d' := by
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        have h1 := congrArg Subtype.val h2
        exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
      rw [if_pos heq, if_pos hpair, mul_one, hpair.1, hpair.2]
    · have hpair : ¬ (a = c ∧ b = d') := by
        rintro ⟨rfl, rfl⟩; exact heq rfl
      rw [if_neg heq, if_neg hpair, mul_zero]
  · have hne_pair : e₁ ≠ ⟨i, ⟨(a, b), hab⟩⟩ := fun h => hi (congrArg Sigma.fst h).symm
    rw [if_neg hne_pair]
    have hb0 : b ≠ zeroIdx hn0 i := by
      intro hb; rw [hb] at hab; exact Nat.not_lt_zero a.val hab
    have hxb : x ⟨i, b⟩ = 0 := by rw [hx_other hi]; simp [hb0]
    have hgb : eval x (projGrad T₀ ⟨i, b⟩) = 0 := by
      rw [hgrad_sum i b]
      apply Finset.sum_eq_zero
      rintro (_ | ⟨l, u, hu⟩) _
      · have hne : starIdx hn0 none i ≠ b := fun h => hb0 h.symm
        simp [hne]
      · by_cases hl : l = e₁.1
        · subst l
          have hne : starIdx hn0 (some ⟨e₁.1, u, hu⟩) i ≠ b := by
            simp [starIdx, update_of_ne hi, hb0.symm]
          simp [hne]
        · rw [hprod_star (some ⟨l, u, hu⟩)]; dsimp only; rw [dif_neg hl]; simp
    rw [hxb, hgb]; ring

/-- For generic `T : Tensor (Fin.snoc n q)` (`q ≥ b`, `n i ≥ 2`), the `c = ∑ C(n i, 2)`
projected skew polynomials `skewForm (projGrad T)` are linearly independent over `ℂ`. -/
theorem generic_skew_independent (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i)
    (q : ℕ) (hq : 1 + ∑ i, (n i - 1) ≤ q) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) =>
      LinearIndependent ℂ (skewForm (projGrad T))) := by
  classical
  have hn0 : ∀ i, 0 < n i := fun i => by have := hn i; omega
  have hcard : Fintype.card (StarNode hn0) ≤ Fintype.card (Fin q) := by
    rw [starNode_card hn0, Fintype.card_fin]; exact hq
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le hcard
  let T₀ := starTensor hn0 row
  let evalFlatPoly (x : TupleCoord n → ℂ) (r : Fin q) : MvPolynomial (Index (Fin.snoc n q)) ℂ :=
    ∑ I : Index n, X (snocIndex I r) * C (∏ j : Fin k, x ⟨j, I j⟩)
  let evalPFlatPoly (x : TupleCoord n → ℂ) (r : Fin q) (s : TupleCoord n) :
      MvPolynomial (Index (Fin.snoc n q)) ℂ :=
    ∑ I : Index n, if I s.1 = s.2 then
      X (snocIndex I r) * C (∏ j ∈ Finset.univ.erase s.1, x ⟨j, I j⟩) else 0
  let evalGradPoly (x : TupleCoord n → ℂ) (s : TupleCoord n) :
      MvPolynomial (Index (Fin.snoc n q)) ℂ :=
    ∑ r : Fin q, evalPFlatPoly x r s * evalFlatPoly x r
  let evalSkewPoly (x : TupleCoord n → ℂ) (e : OrderedPair n) :
      MvPolynomial (Index (Fin.snoc n q)) ℂ :=
    C (x ⟨e.1, e.2.1.2⟩) * evalGradPoly x ⟨e.1, e.2.1.1⟩ -
      C (x ⟨e.1, e.2.1.1⟩) * evalGradPoly x ⟨e.1, e.2.1.2⟩
  let M : Matrix (OrderedPair n) (OrderedPair n) (MvPolynomial (Index (Fin.snoc n q)) ℂ) :=
    Matrix.of fun e₁ e₂ => evalSkewPoly (testPoint hn0 e₁) e₂
  have hMeval (T : Tensor (Fin.snoc n q)) (e₁ e₂ : OrderedPair n) :
      eval T (M e₁ e₂) = eval (testPoint hn0 e₁) (skewForm (projGrad T) e₂) := by
    have h1 (r : Fin q) : eval T (evalFlatPoly (testPoint hn0 e₁) r) =
        eval (testPoint hn0 e₁) (flattenPoly T r) := by
      simp [evalFlatPoly, flattenPoly]
    have h2 (r : Fin q) (s : TupleCoord n) : eval T (evalPFlatPoly (testPoint hn0 e₁) r s) =
        eval (testPoint hn0 e₁) (partialFlattenPoly T r s) := by
      unfold evalPFlatPoly partialFlattenPoly
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro I _; by_cases hI : I s.1 = s.2 <;> simp [hI]
    simp [M, evalSkewPoly, evalGradPoly, skewForm, projGrad, h1, h2]
  have hw : (M.map (eval T₀)).det ≠ 0 := by
    have hMdiag : M.map (eval T₀) = Matrix.diagonal (fun e : OrderedPair n =>
        ((e.2.1.1.val + 1 : ℂ) ^ 2 - (e.2.1.2.val + 1 : ℂ) ^ 2)) := by
      ext e₁ e₂
      simp only [Matrix.map_apply, Matrix.diagonal_apply, hMeval T₀ e₁ e₂, T₀,
        starTensor_diag hn0 row e₁ e₂]
    rw [hMdiag, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have hlt : (e.2.1.1.val + 1 : ℕ) < e.2.1.2.val + 1 := Nat.add_lt_add_right e.2.2 1
    have hsq : (e.2.1.1.val + 1 : ℕ) ^ 2 < (e.2.1.2.val + 1 : ℕ) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by decide)
    intro h0
    have h1 : (((e.2.1.1.val + 1) ^ 2 : ℕ) : ℂ) = (((e.2.1.2.val + 1) ^ 2 : ℕ) : ℂ) := by
      push_cast; exact sub_eq_zero.mp h0
    exact (ne_of_lt hsq) (Nat.cast_injective h1)
  refine (generic_det_of_witness M T₀ hw).mono ?_
  intro T hdet
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : (M.map (eval T)) *ᵥ c = 0 := by
    ext e₁
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMeval, Pi.zero_apply]
    have he := congrArg (MvPolynomial.eval (testPoint hn0 e₁)) hc
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_zero] at he
    simpa only [mul_comm] using he
  have h0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hvec
  intro e
  exact congrFun h0 e

end StarWitness

end Arxiv220608606Stage2

namespace Arxiv220608606Stage3

open MvPolynomial
open Function (update update_self update_of_ne update_eq_self)
open scoped BigOperators Matrix
open OMA.S_arxiv_2206_08606 Arxiv220608606Stage2
open Arxiv220608606Stage1 (Index TupleCoord ChartCoord OrderedPair chartVars chartEquations SimpleCharts BlockHomogeneous SectionGrad skewForm)

/-! ### Stage 1-2 interface package (discharged by Stages 1 and 2 on merge) -/

structure Stage12Package : Prop where
  koszul_vanishing :
    ∀ {m : ℕ} {d : Fin m → ℕ} {μ : ℕ}, (μ = 1 ∨ μ = 2) → (∀ i : Fin m, 2 ≤ d i) →
      (μ = 1 → ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1)) →
      ∀ (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ), SectionGrad μ G → SimpleCharts G →
      ∀ (p : MvPolynomial (TupleCoord d) ℂ), BlockHomogeneous p (fun _ => μ) →
      (∀ (x : TupleCoord d → ℂ),
        (∀ (k : Fin m), ∃ a : Fin (d k), x ⟨k, a⟩ ≠ 0) →
        (∀ (e : OrderedPair d), eval x (skewForm G e) = 0) →
        eval x p = 0) →
      p ∈ Submodule.span ℂ (Set.range (skewForm G))
  unproj_section : ∀ {m : ℕ} {d : Fin m → ℕ} (T : Tensor d), SectionGrad 1 (unprojGrad T)
  unproj_eval : ∀ {m : ℕ} {d : Fin m → ℕ} (T : Tensor d) (x : ∀ i : Fin m, Fin (d i) → ℂ)
      (k : Fin m) (a : Fin (d k)),
      eval (fun s => x s.1 s.2) (unprojGrad T ⟨k, a⟩) = contraction T x k a
  proj_section : ∀ {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q)),
      SectionGrad 2 (projGrad T)
  proj_eval : ∀ {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
      (x : ∀ i : Fin k, Fin (n i) → ℂ) (i : Fin k) (a : Fin (n i)),
      eval (fun s => x s.1 s.2) (projGrad T ⟨i, a⟩) =
        contraction T (snocVec x (flattenMul T x)) i.castSucc (castSnocCastSucc i a)
  contraction_last : ∀ {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
      (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) (r : Fin q),
      contraction T (snocVec x y) (Fin.last k) (castSnocLast r) = flattenMul T x r
  bp_free : ∀ {k : ℕ} (n : Fin k → ℕ), (∀ i, 0 < n i) → ∀ (q : ℕ), 1 + ∑ i, (n i - 1) ≤ q →
      HoldsGenerically (fun T : Tensor (Fin.snoc n q) =>
        ∀ (x : ∀ i : Fin k, Fin (n i) → ℂ), (∀ i, x i ≠ 0) → ∃ r : Fin q, flattenMul T x r ≠ 0)
  simple_unproj : ∀ {m : ℕ} (d : Fin m → ℕ),
      HoldsGenerically (fun T : Tensor d => SimpleCharts (unprojGrad T))
  simple_proj : ∀ {k : ℕ} (n : Fin k → ℕ), (∀ i, 0 < n i) → ∀ (q : ℕ), 1 + ∑ i, (n i - 1) ≤ q →
      HoldsGenerically (fun T : Tensor (Fin.snoc n q) => SimpleCharts (projGrad T))
  skew_indep : ∀ {k : ℕ} (n : Fin k → ℕ), (∀ i, 2 ≤ n i) → ∀ (q : ℕ), 1 + ∑ i, (n i - 1) ≤ q →
      HoldsGenerically (fun T : Tensor (Fin.snoc n q) =>
        LinearIndependent ℂ (skewForm (projGrad T)))

/-! ### Part 1: Shared linear algebra, monomials, and singular-tuple bridge -/

section SharedHelpers

/-- Membership in a submodule of a finite-dimensional space via linear functionals. -/
private theorem mem_submodule_of_forall_dual {E : Type} [AddCommGroup E] [Module ℂ E]
    (V : Submodule ℂ E) (v : E)
    (h : ∀ f : E →ₗ[ℂ] ℂ, (∀ u ∈ V, f u = 0) → f v = 0) : v ∈ V := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  exact h f ((Submodule.mem_dualAnnihilator f).mp hf)

/-- Monomial Finsupp for `∏ i, X ⟨i, I i⟩`. -/
private noncomputable def indexMonom {m : ℕ} {d : Fin m → ℕ} (I : Index d) : TupleCoord d →₀ ℕ :=
  ∑ j : Fin m, Finsupp.single ⟨j, I j⟩ 1

private theorem prod_X_eq_monomial {m : ℕ} {d : Fin m → ℕ} (I : Index d) :
    (∏ j : Fin m, (X ⟨j, I j⟩ : MvPolynomial (TupleCoord d) ℂ)) = monomial (indexMonom I) 1 := by
  unfold indexMonom
  have h : ∀ (s : Finset (Fin m)),
      (∏ j ∈ s, (X ⟨j, I j⟩ : MvPolynomial (TupleCoord d) ℂ)) =
        monomial (∑ j ∈ s, Finsupp.single ⟨j, I j⟩ 1) 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  exact h Finset.univ

private theorem indexMonom_apply {m : ℕ} {d : Fin m → ℕ} (I : Index d) (j : Fin m) (a : Fin (d j)) :
    indexMonom I ⟨j, a⟩ = if a = I j then 1 else 0 := by
  unfold indexMonom
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · by_cases ha : a = I j
    · subst ha; simp
    · rw [if_neg ha, Finsupp.single_eq_of_ne]
      intro h; exact ha (eq_of_heq (Sigma.mk.inj h).2)
  · intro l _ hlj
    rw [Finsupp.single_eq_of_ne]
    intro h; exact hlj (Sigma.mk.inj h).1.symm
  · simp

private theorem indexMonom_injective {m : ℕ} {d : Fin m → ℕ} :
    Function.Injective (indexMonom (d := d)) := by
  intro I J h
  funext j
  have h1 := congrFun (congrArg DFunLike.coe h) ⟨j, I j⟩
  rw [indexMonom_apply, indexMonom_apply, if_pos rfl] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

private theorem indexMonom_add_eq_two_mul_iff {m : ℕ} {d : Fin m → ℕ}
    (I₁ I₂ I : Index d) :
    indexMonom I₁ + indexMonom I₂ = 2 • indexMonom I ↔ I₁ = I ∧ I₂ = I := by
  constructor
  · intro h
    constructor <;> funext j
    · have h1 := congrFun (congrArg DFunLike.coe h) ⟨j, I j⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indexMonom_apply] at h1
      by_contra hne
      have hne' : I j ≠ I₁ j := fun heq => hne heq.symm
      rw [if_neg hne'] at h1
      split_ifs at h1 <;> omega
    · have h1 := congrFun (congrArg DFunLike.coe h) ⟨j, I j⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indexMonom_apply] at h1
      by_contra hne
      have hne' : I j ≠ I₂ j := fun heq => hne heq.symm
      rw [if_neg hne'] at h1
      split_ifs at h1 <;> omega
  · rintro ⟨rfl, rfl⟩
    rw [two_smul]

private theorem mul_prod_erase_X {m : ℕ} {d : Fin m → ℕ} (I : Index d) (i : Fin m) (b : Fin (d i)) :
    (X ⟨i, b⟩ : MvPolynomial (TupleCoord d) ℂ) * ∏ j ∈ Finset.univ.erase i, X ⟨j, I j⟩ =
      monomial (indexMonom (update I i b)) 1 := by
  rw [← prod_X_eq_monomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]

private theorem eval_prod_X {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ i : Fin m, Fin (d i) → ℂ) (I : Index d) :
    eval (fun s => x s.1 s.2) (∏ j : Fin m, (X ⟨j, I j⟩ : MvPolynomial (TupleCoord d) ℂ)) =
      ∏ j : Fin m, x j (I j) := by
  simp

private theorem blockHomogeneous_prod_X {m : ℕ} {d : Fin m → ℕ} (I : Index d) :
    BlockHomogeneous (∏ j : Fin m, (X ⟨j, I j⟩ : MvPolynomial (TupleCoord d) ℂ)) (fun _ => 1) := by
  intro l
  let deg (j : Fin m) := if j = l then 1 else 0
  have hsum : (∑ j : Fin m, deg j) = 1 := by simp [deg]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ deg (fun j _ => by
    simpa [deg] using isWeightedHomogeneous_X ℂ (fun s : TupleCoord d => if s.1 = l then 1 else 0) ⟨j, I j⟩)

private theorem blockHomogeneous_flattenPoly {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (T : Tensor (Fin.snoc n q)) (r : Fin q) :
    BlockHomogeneous (flattenPoly T r) (fun _ => 1) := by
  intro l
  unfold flattenPoly
  apply IsWeightedHomogeneous.sum
  intro I _
  exact (blockHomogeneous_prod_X I l).C_mul _

private theorem blockHomogeneous_skewForm {m : ℕ} {d : Fin m → ℕ} {μ : ℕ} (hμ : 1 ≤ μ)
    (G : TupleCoord d → MvPolynomial (TupleCoord d) ℂ) (hG : SectionGrad μ G)
    (e : OrderedPair d) :
    BlockHomogeneous (skewForm G e) (fun _ => μ) := by
  intro l
  unfold skewForm
  have hX (t : Fin (d e.1)) :
      (X ⟨e.1, t⟩ : MvPolynomial (TupleCoord d) ℂ).IsWeightedHomogeneous
        (fun s => if s.1 = l then 1 else 0) (if e.1 = l then 1 else 0) := by
    simpa using isWeightedHomogeneous_X ℂ (fun s : TupleCoord d => if s.1 = l then 1 else 0) ⟨e.1, t⟩
  have hterm (t u : Fin (d e.1)) :
      ((X ⟨e.1, t⟩ : MvPolynomial (TupleCoord d) ℂ) * G ⟨e.1, u⟩).IsWeightedHomogeneous
        (fun s : TupleCoord d => if s.1 = l then 1 else 0) μ := by
    have hm := (hX t).mul (hG e.1 u l)
    have hdeg : (if e.1 = l then 1 else 0) + (if l = e.1 then μ - 1 else μ) = μ := by
      by_cases h : l = e.1
      · subst h; simp; omega
      · have h' : e.1 ≠ l := fun hc => h hc.symm
        simp [h, h']
    rwa [hdeg] at hm
  exact (hterm e.2.1.2 e.2.1.1).sub (hterm e.2.1.1 e.2.1.2)

private theorem scale_contraction_s3 {m : ℕ} {d : Fin m → ℕ} (T : Tensor d)
    (x : ∀ j : Fin m, Fin (d j) → ℂ) (sc : Fin m → ℂ) (i : Fin m) (a : Fin (d i)) :
    contraction T (fun j b => sc j * x j b) i a =
      (∏ j ∈ Finset.univ.erase i, sc j) * contraction T x i a := by
  unfold contraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.prod_mul_distrib]
  ring

/-- `snocVec x (flattenMul T x)` is a singular tuple whenever `x` satisfies the projected skew equations
and `flattenMul T x ≠ 0`. -/
private theorem isSingularTuple_snoc_flatten (pkg : Stage12Package)
    {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (hx : ∀ i, x i ≠ 0)
    (hy : flattenMul T x ≠ 0)
    (hskew : ∀ e : OrderedPair n, eval (fun s => x s.1 s.2) (skewForm (projGrad T) e) = 0) :
    IsSingularTuple T (snocVec x (flattenMul T x)) := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro h0
      apply hy; funext r
      have := congrFun h0 (castSnocLast r)
      simpa [snocVec_last] using this
    · intro h0
      apply hx i; funext a
      have := congrFun h0 (castSnocCastSucc i a)
      simpa [snocVec_castSucc] using this
  · intro j
    refine Fin.lastCases (fun r s => ?_) (fun i a b => ?_) j
    · rw [← cast_uncastSnocLast r, ← cast_uncastSnocLast s,
        pkg.contraction_last, pkg.contraction_last, snocVec_last, snocVec_last]
      ring
    · rw [← cast_uncastSnocCastSucc i a, ← cast_uncastSnocCastSucc i b,
        ← pkg.proj_eval, ← pkg.proj_eval, snocVec_castSucc, snocVec_castSucc]
      set a' := uncastSnocCastSucc i a
      set b' := uncastSnocCastSucc i b
      rcases lt_trichotomy a' b' with hab | hab | hba
      · have h0 := hskew ⟨i, ⟨(a', b'), hab⟩⟩
        simp only [skewForm, map_sub, map_mul, eval_X] at h0
        have := sub_eq_zero.mp h0
        linear_combination this
      · rw [hab]
      · have h0 := hskew ⟨i, ⟨(b', a'), hba⟩⟩
        simp only [skewForm, map_sub, map_mul, eval_X] at h0
        have := sub_eq_zero.mp h0
        linear_combination -this

private theorem prod_snocVec {k : ℕ} {n : Fin k → ℕ} {q : ℕ}
    (x : ∀ i : Fin k, Fin (n i) → ℂ) (y : Fin q → ℂ) (I : Index n) (r : Fin q) :
    (∏ j : Fin (k + 1), snocVec x y j (snocIndex I r j)) =
      (∏ i : Fin k, x i (I i)) * y r := by
  rw [Fin.prod_univ_castSucc]
  simp [snocIndex_castSucc, snocIndex_last, snocVec_castSucc, snocVec_last]

end SharedHelpers

/-! ### Part 2: Conjunct 2 — Generic Membership (Conjecture 6.5) -/

section GenericMembership

private theorem fin_val_dep {α : Type} {f : α → ℕ} (I : ∀ x, Fin (f x)) {x y : α} (h : x = y) :
    (I x).val = (I y).val := by
  subst h; rfl

private theorem fun_dep_cast {α : Type} {f : α → ℕ} (g : ∀ x, Fin (f x) → ℂ) {x y : α}
    (h : x = y) (a : Fin (f y)) :
    g x (a.cast (congrArg f h.symm)) = g y a := by
  subst h; rfl

/-- Index reindexing along a permutation of factors. -/
private def permIndex {k : ℕ} {n : Fin k → ℕ} (e : Fin k ≃ Fin k) (I : Index (n ∘ e)) : Index n :=
  fun j => (I (e.symm j)).cast (congrArg n (e.apply_symm_apply j))

private def permIndexEquiv {k : ℕ} (n : Fin k → ℕ) (e : Fin k ≃ Fin k) :
    Index (n ∘ e) ≃ Index n where
  toFun := permIndex e
  invFun I i := I (e i)
  left_inv I := by
    funext i; apply Fin.ext
    change (I (e.symm (e i))).val = (I i).val
    exact fin_val_dep I (e.symm_apply_apply i)
  right_inv I := by
    funext j; apply Fin.ext
    change (I (e (e.symm j))).val = (I j).val
    exact fin_val_dep I (e.apply_symm_apply j)

private theorem contraction_perm {k : ℕ} {n : Fin k → ℕ} (e : Fin k ≃ Fin k)
    (T : Tensor n) (x : ∀ i : Fin k, Fin (n i) → ℂ) (i : Fin k) (a : Fin ((n ∘ e) i)) :
    contraction (fun I => T (permIndexEquiv n e I)) (fun l b => x (e l) b) i a =
      contraction T x (e i) a := by
  unfold contraction
  rw [Finset.sum_filter, Finset.sum_filter, ← (permIndexEquiv n e).sum_comp]
  apply Finset.sum_congr rfl
  intro I _
  have hval_i : (permIndexEquiv n e I (e i)).val = (I i).val :=
    fin_val_dep I (e.symm_apply_apply i)
  have hiff : permIndexEquiv n e I (e i) = a ↔ I i = a := by
    constructor <;> intro h <;> apply Fin.ext
    · rw [← hval_i]; exact congrArg Fin.val h
    · rw [hval_i]; exact congrArg Fin.val h
  by_cases hI : I i = a
  · rw [if_pos hI, if_pos (hiff.mpr hI)]
    congr 1
    have hmap : Finset.univ.erase (e i) = (Finset.univ.erase i).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hne
        exact ⟨e.symm j, fun h => hne (by rw [← h, e.apply_symm_apply]), e.apply_symm_apply j⟩
      · rintro ⟨l, hli, rfl⟩
        exact fun h => hli (e.injective h)
    rw [hmap, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro l _
    have hval : permIndexEquiv n e I (e l) = I l :=
      Fin.ext (fin_val_dep I (e.symm_apply_apply l))
    simp [hval]
  · rw [if_neg hI, if_neg (mt hiff.mp hI)]

private theorem generic_membership_perm {k : ℕ} (n : Fin k → ℕ) (e : Fin k ≃ Fin k)
    (h : HoldsGenerically (fun T : Tensor (n ∘ e) => T ∈ singularSpan T)) :
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  obtain ⟨p, hp, hgood⟩ := h
  refine ⟨rename (permIndexEquiv n e) p, ?_, ?_⟩
  · intro h0
    apply hp
    have := congrArg (rename (permIndexEquiv n e).symm) h0
    rw [rename_rename, map_zero] at this
    have hid : (permIndexEquiv n e).symm ∘ permIndexEquiv n e = id := by
      funext I; simp
    rwa [hid, rename_id] at this
  · intro T hT
    let T' : Tensor (n ∘ e) := fun I => T (permIndexEquiv n e I)
    have hT' : eval T' p ≠ 0 := by
      have : eval T (rename (permIndexEquiv n e) p) = eval T' p := by
        rw [eval_rename]; rfl
      rwa [← this]
    have hmem' : T' ∈ singularSpan T' := hgood T' hT'
    let φ : Tensor (n ∘ e) →ₗ[ℂ] Tensor n :=
      { toFun := fun U J => U ((permIndexEquiv n e).symm J)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hφT : φ T' = T := by
      funext J; simp [φ, T']
    have hle : Submodule.map φ (singularSpan T') ≤ singularSpan T := by
      rw [singularSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      apply Submodule.subset_span
      let x : ∀ j : Fin k, Fin (n j) → ℂ :=
        fun j a => x' (e.symm j) (a.cast (congrArg n (e.apply_symm_apply j)).symm)
      have hx_eq : (fun l b => x (e l) b) = x' := by
        funext l b
        exact fun_dep_cast x' (e.symm_apply_apply l) b
      refine ⟨x, ?_, ?_⟩
      · constructor
        · intro j hj
          apply hx'.1 (e.symm j)
          funext a
          have := congrFun hj (a.cast (congrArg n (e.apply_symm_apply j)))
          simpa [x] using this
        · intro j a b
          have h1 := hx'.2 (e.symm j)
            (a.cast (congrArg n (e.apply_symm_apply j)).symm)
            (b.cast (congrArg n (e.apply_symm_apply j)).symm)
          rw [← hx_eq] at h1
          dsimp only [T'] at h1
          have hca := contraction_perm e T x (e.symm j) (a.cast (congrArg n (e.apply_symm_apply j)).symm)
          have hcb := contraction_perm e T x (e.symm j) (b.cast (congrArg n (e.apply_symm_apply j)).symm)
          have h1' : contraction T x (e (e.symm j)) (a.cast (congrArg n (e.apply_symm_apply j)).symm) *
              x (e (e.symm j)) (b.cast (congrArg n (e.apply_symm_apply j)).symm) =
            contraction T x (e (e.symm j)) (b.cast (congrArg n (e.apply_symm_apply j)).symm) *
              x (e (e.symm j)) (a.cast (congrArg n (e.apply_symm_apply j)).symm) := by
            rw [← hca, ← hcb]; exact h1
          have hc (t : Fin (n j)) :
              contraction T x (e (e.symm j)) (t.cast (congrArg n (e.apply_symm_apply j)).symm) =
                contraction T x j t :=
            fun_dep_cast (contraction T x) (e.apply_symm_apply j) t
          have hxv (t : Fin (n j)) :
              x (e (e.symm j)) (t.cast (congrArg n (e.apply_symm_apply j)).symm) = x j t :=
            fun_dep_cast x (e.apply_symm_apply j) t
          simpa [hc, hxv] using h1'
      · funext J
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Equiv.prod_comp e.symm]
        apply Finset.prod_congr rfl
        intro j _
        have hidx : J (e (e.symm j)) = (J j).cast (congrArg n (e.apply_symm_apply j)).symm :=
          Fin.ext (fin_val_dep J (e.apply_symm_apply j))
        change x' (e.symm j) (J (e (e.symm j))) = x' (e.symm j) ((J j).cast _)
        rw [hidx]
    have hmem := hle (Submodule.mem_map_of_mem hmem')
    rwa [hφT] at hmem

/-- Dropping a `1`-dimensional last factor preserves generic membership. -/
private theorem generic_membership_snoc_one {k : ℕ} (n : Fin k → ℕ)
    (h : HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T)) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n 1) => T ∈ singularSpan T) := by
  obtain ⟨p, hp, hgood⟩ := h
  let dropEquiv : Index n ≃ Index (snocN n 1) :=
    { toFun := fun I => snocIndex I (0 : Fin 1)
      invFun := fun J i => uncastSnocCastSucc i (J i.castSucc)
      left_inv := fun I => by funext i; simp [snocIndex_castSucc]
      right_inv := fun J => by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · dsimp only
          rw [snocIndex_last, ← cast_uncastSnocLast (J (Fin.last k))]
          congr 1; exact Subsingleton.elim _ _
        · dsimp only; simp [snocIndex_castSucc] }
  have hdrop (I : Index n) : dropEquiv I = snocIndex I (0 : Fin 1) := rfl
  refine ⟨rename dropEquiv p, ?_, ?_⟩
  · intro h0
    apply hp
    have := congrArg (rename dropEquiv.symm) h0
    rw [rename_rename, map_zero] at this
    have hid : dropEquiv.symm ∘ dropEquiv = id := by funext I; simp
    rwa [hid, rename_id] at this
  · intro T hT
    let T' : Tensor n := fun I => T (dropEquiv I)
    have hT' : eval T' p ≠ 0 := by
      have : eval T (rename dropEquiv p) = eval T' p := by rw [eval_rename]; rfl
      rwa [← this]
    have hmem' : T' ∈ singularSpan T' := hgood T' hT'
    let φ : Tensor n →ₗ[ℂ] Tensor (Fin.snoc n 1) :=
      { toFun := fun U J => U (dropEquiv.symm J)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hφT : φ T' = T := by funext J; simp [φ, T']
    have hle : Submodule.map φ (singularSpan T') ≤ singularSpan T := by
      rw [singularSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      apply Submodule.subset_span
      let z := snocVec x (fun _ : Fin 1 => (1 : ℂ))
      refine ⟨z, ?_, ?_⟩
      · constructor
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro h0
            have := congrFun h0 (castSnocLast (0 : Fin 1))
            simp [z, snocVec_last] at this
          · intro h0
            apply hx.1 i; funext a
            have := congrFun h0 (castSnocCastSucc i a)
            simpa [z, snocVec_castSucc] using this
        · intro j
          refine Fin.lastCases (fun a b => ?_) (fun i a b => ?_) j
          · have hab : a = b := by
              rw [← cast_uncastSnocLast a, ← cast_uncastSnocLast b]
              congr 1; exact Subsingleton.elim _ _
            subst hab; rfl
          · rw [← cast_uncastSnocCastSucc i a, ← cast_uncastSnocCastSucc i b]
            set a' := uncastSnocCastSucc i a
            set b' := uncastSnocCastSucc i b
            have hcon (t : Fin (n i)) :
                contraction T z i.castSucc (castSnocCastSucc i t) = contraction T' x i t := by
              unfold contraction
              rw [Finset.sum_filter, Finset.sum_filter, ← dropEquiv.sum_comp]
              apply Finset.sum_congr rfl
              intro I _
              have hiff : dropEquiv I i.castSucc = castSnocCastSucc i t ↔ I i = t := by
                rw [hdrop, snocIndex_castSucc, castSnocCastSucc_inj]
              by_cases hI : I i = t
              · rw [if_pos (hiff.mpr hI), if_pos hI]
                congr 1
                have hlast : Fin.last k ∈ Finset.univ.erase i.castSucc :=
                  Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
                rw [← Finset.mul_prod_erase _ _ hlast, hdrop, snocIndex_last]
                have h1 : z (Fin.last k) (castSnocLast (0 : Fin 1)) = 1 := by
                  simp [z, snocVec_last]
                rw [h1, one_mul]
                have he : (Finset.univ.erase i.castSucc).erase (Fin.last k) =
                    (Finset.univ.erase i).map Fin.castSuccEmb := by
                  ext l
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true,
                    Finset.mem_map, Fin.castSuccEmb_apply]
                  constructor
                  · rintro ⟨hnl, hni⟩
                    refine ⟨l.castPred hnl, ?_, Fin.castSucc_castPred l hnl⟩
                    intro heq; apply hni; rw [← Fin.castSucc_castPred l hnl, heq]
                  · rintro ⟨l', hli, rfl⟩
                    exact ⟨Fin.castSucc_ne_last l', fun h => hli (Fin.castSucc_injective k h)⟩
                rw [he, Finset.prod_map]
                apply Finset.prod_congr rfl
                intro l _
                simp [z, Fin.castSuccEmb_apply, snocIndex_castSucc, snocVec_castSucc]
              · rw [if_neg (mt hiff.mp hI), if_neg hI]
            rw [hcon a', hcon b']
            simp only [z, snocVec_castSucc]
            exact hx.2 i a' b'
      · funext J
        have hJ : J = snocIndex (dropEquiv.symm J) (0 : Fin 1) := by
          rw [← hdrop, Equiv.apply_symm_apply]
        conv_rhs => rw [hJ]
        rw [prod_snocVec, mul_one]
        rfl
    have hmem := hle (Submodule.mem_map_of_mem hmem')
    rwa [hφT] at hmem

/-- Base case `k = 1`: every tensor (vector) lies in its own singular span. -/
private theorem generic_membership_one (n : Fin 1 → ℕ) :
    HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  refine ⟨1, one_ne_zero, fun T _ => ?_⟩
  by_cases hT : T = 0
  · subst hT; exact Submodule.zero_mem _
  · apply Submodule.subset_span
    let x : ∀ i : Fin 1, Fin (n i) → ℂ :=
      fun i a => T (fun j => a.cast (congrArg n (Subsingleton.elim i j)))
    refine ⟨x, ?_, ?_⟩
    · constructor
      · intro i hi
        apply hT; funext J
        have := congrFun hi (J i)
        have hJ : (fun j : Fin 1 => (J i).cast (congrArg n (Subsingleton.elim i j))) = J := by
          funext j; apply Fin.ext
          have hij : i = j := Subsingleton.elim i j
          subst hij; rfl
        simpa [x, hJ] using this
      · intro i a b
        have hcon (t : Fin (n i)) : contraction T x i t = x i t := by
          unfold contraction
          have hun : Finset.univ.erase i = ∅ := by
            ext j; simp [Subsingleton.elim j i]
          rw [hun]
          let J₀ : Index n := fun j => t.cast (congrArg n (Subsingleton.elim i j))
          rw [Finset.sum_eq_single J₀]
          · simp [x, J₀]
          · intro J hJ hne
            exfalso; apply hne
            have hJi : J i = t := (Finset.mem_filter.mp hJ).2
            funext j; apply Fin.ext
            have hij : i = j := Subsingleton.elim i j
            subst hij; simpa [J₀] using congrArg Fin.val hJi
          · intro hn
            exfalso; apply hn
            simp [J₀]
        rw [hcon a, hcon b]; ring
    · funext J
      rw [Fin.prod_univ_one]
      have hJ : (fun j : Fin 1 => (J 0).cast (congrArg n (Subsingleton.elim 0 j))) = J := by
        funext j; apply Fin.ext
        have h0 : (0 : Fin 1) = j := Subsingleton.elim 0 j
        subst h0; rfl
      simp [x, hJ]

/-- Balanced case (`μ = 1`): when all triangle inequalities hold, generic tensors satisfy `T ∈ singularSpan T`. -/
private theorem generic_membership_balanced (pkg : Stage12Package) {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, 2 ≤ d i)
    (hbal : ∀ i : Fin m, d i - 1 ≤ ∑ j ∈ Finset.univ.erase i, (d j - 1)) :
    HoldsGenerically (fun T : Tensor d => T ∈ singularSpan T) := by
  refine Generically.mono (pkg.simple_unproj d) ?_
  intro T hsimple
  apply mem_submodule_of_forall_dual (singularSpan T) T
  intro f hf
  let pf : MvPolynomial (TupleCoord d) ℂ :=
    ∑ I : Index d, C (f (Pi.single I 1)) * ∏ j : Fin m, X ⟨j, I j⟩
  have hpf_hom : BlockHomogeneous pf (fun _ => 1) := by
    intro l; unfold pf
    exact IsWeightedHomogeneous.sum _ _ _ fun I _ => (blockHomogeneous_prod_X I l).C_mul _
  have hpf_eval (x : ∀ j : Fin m, Fin (d j) → ℂ) :
      eval (fun s => x s.1 s.2) pf = f (fun I => ∏ j : Fin m, x j (I j)) := by
    have hdecomp : (fun I : Index d => ∏ j : Fin m, x j (I j)) =
        ∑ I : Index d, (∏ j : Fin m, x j (I j)) • Pi.single I 1 := by
      funext J; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum]
    simp only [map_sum, map_mul, eval_C, eval_prod_X, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro I _; ring
  have hpf_mem : pf ∈ Submodule.span ℂ (Set.range (skewForm (unprojGrad T))) := by
    apply pkg.koszul_vanishing (Or.inl rfl) hd (fun _ => hbal) (unprojGrad T)
      (pkg.unproj_section T) hsimple pf hpf_hom
    intro x hx hskew
    let xv : ∀ j : Fin m, Fin (d j) → ℂ := fun j a => x ⟨j, a⟩
    have hsing : IsSingularTuple T xv := by
      constructor
      · intro j hj
        obtain ⟨a, ha⟩ := hx j
        exact ha (congrFun hj a)
      · intro j a b
        rw [← pkg.unproj_eval T xv j a, ← pkg.unproj_eval T xv j b]
        rcases lt_trichotomy a b with hab | rfl | hba
        · have h0 := hskew ⟨j, ⟨(a, b), hab⟩⟩
          simp only [skewForm, map_sub, map_mul, eval_X] at h0
          have := sub_eq_zero.mp h0
          change x ⟨j, b⟩ * _ = x ⟨j, a⟩ * _ at this
          linear_combination this
        · rfl
        · have h0 := hskew ⟨j, ⟨(b, a), hba⟩⟩
          simp only [skewForm, map_sub, map_mul, eval_X] at h0
          have := sub_eq_zero.mp h0
          change x ⟨j, a⟩ * _ = x ⟨j, b⟩ * _ at this
          linear_combination -this
    have hmem : (fun I : Index d => ∏ j : Fin m, xv j (I j)) ∈ singularSpan T :=
      Submodule.subset_span ⟨xv, hsing, rfl⟩
    change eval (fun s => xv s.1 s.2) pf = 0
    rw [hpf_eval xv]
    exact hf _ hmem
  let pairT : MvPolynomial (TupleCoord d) ℂ →ₗ[ℂ] ℂ :=
    ∑ I : Index d, T I • MvPolynomial.lcoeff ℂ (indexMonom I)
  have hpair_monom (J : Index d) : pairT (monomial (indexMonom J) 1) = T J := by
    simp only [pairT, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, lcoeff_apply, coeff_monomial]
    rw [Finset.sum_eq_single J]
    · simp
    · intro I _ hIJ
      rw [if_neg (fun h => hIJ (indexMonom_injective h).symm), mul_zero]
    · simp
  have hpair_pf : pairT pf = f T := by
    have hTdecomp : T = ∑ I : Index d, T I • Pi.single I 1 := by
      funext J; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hTdecomp, map_sum]
    simp only [pf, map_sum, ← smul_eq_C_mul, map_smul, prod_X_eq_monomial, hpair_monom, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro I _; ring
  have hpair_skew (e : OrderedPair d) : pairT (skewForm (unprojGrad T) e) = 0 := by
    obtain ⟨i, ⟨⟨a, b⟩, hab⟩⟩ := e
    have hterm (u v : Fin (d i)) :
        pairT (X ⟨i, v⟩ * unprojGrad T ⟨i, u⟩) =
          ∑ I ∈ Finset.univ.filter (fun I : Index d => I i = u), T I * T (update I i v) := by
      unfold unprojGrad
      rw [Finset.mul_sum, map_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I _
      by_cases hI : I i = u
      · rw [if_pos hI, if_pos hI]
        have hmul : (X ⟨i, v⟩ : MvPolynomial (TupleCoord d) ℂ) *
            (C (T I) * ∏ j ∈ Finset.univ.erase i, X ⟨j, I j⟩) =
            T I • monomial (indexMonom (update I i v)) 1 := by
          rw [smul_eq_C_mul, ← mul_prod_erase_X I i v]; ring
        rw [hmul, map_smul, hpair_monom, smul_eq_mul]
      · rw [if_neg hI, if_neg hI, mul_zero, map_zero]
    unfold skewForm
    rw [map_sub, hterm a b, hterm b a]
    have heq : (∑ I ∈ Finset.univ.filter (fun I : Index d => I i = a), T I * T (update I i b)) =
        ∑ I ∈ Finset.univ.filter (fun I : Index d => I i = b), T I * T (update I i a) := by
      refine Finset.sum_bij (fun I _ => update I i b) ?_ ?_ ?_ ?_
      · intro I _; simp
      · intro I₁ hI₁ I₂ hI₂ heq
        have h1 : I₁ i = a := (Finset.mem_filter.mp hI₁).2
        have h2 : I₂ i = a := (Finset.mem_filter.mp hI₂).2
        funext j
        by_cases hj : j = i
        · subst hj; rw [h1, h2]
        · have := congrFun heq j
          simpa [update_of_ne hj] using this
      · intro J hJ
        have hJb : J i = b := (Finset.mem_filter.mp hJ).2
        refine ⟨update J i a, by simp, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp [hJb]
        · simp [update_of_ne hj]
      · intro I hI
        have hIa : I i = a := (Finset.mem_filter.mp hI).2
        have hupd : update (update I i b) i a = I := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hIa]
          · simp [update_of_ne hj]
        rw [hupd, mul_comm]
    rw [heq, sub_self]
  rw [← hpair_pf]
  refine Submodule.span_induction ?_ (map_zero pairT)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hpf_mem
  rintro _ ⟨e, rfl⟩
  exact hpair_skew e

/-- Projected case (`μ = 2`): when `q ≥ 1 + ∑ (n i - 1)`, generic tensors in `Tensor (Fin.snoc n q)`
satisfy `T ∈ singularSpan T`. -/
private theorem generic_membership_projected (pkg : Stage12Package) {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i : Fin k, 2 ≤ n i) (q : ℕ) (hq : 1 + ∑ i : Fin k, (n i - 1) ≤ q) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) => T ∈ singularSpan T) := by
  have hn0 : ∀ i, 0 < n i := fun i => by have := hn i; omega
  refine (Generically.and (pkg.bp_free n hn0 q hq) (pkg.simple_proj n hn0 q hq)).mono ?_
  rintro T ⟨hbp, hsimple⟩
  apply mem_submodule_of_forall_dual (singularSpan T) T
  intro f hf
  let pf : MvPolynomial (TupleCoord n) ℂ :=
    ∑ r : Fin q,
      (∑ I : Index n, C (f (Pi.single (snocIndex I r) 1)) * ∏ j : Fin k, X ⟨j, I j⟩) *
        flattenPoly T r
  have hpf_hom : BlockHomogeneous pf (fun _ => 2) := by
    intro l; unfold pf
    apply IsWeightedHomogeneous.sum
    intro r _
    have h1 : (∑ I : Index n, C (f (Pi.single (snocIndex I r) 1)) *
        ∏ j : Fin k, (X ⟨j, I j⟩ : MvPolynomial (TupleCoord n) ℂ)).IsWeightedHomogeneous
        (fun s : TupleCoord n => if s.1 = l then 1 else 0) 1 :=
      IsWeightedHomogeneous.sum _ _ _ fun I _ => (blockHomogeneous_prod_X I l).C_mul _
    exact h1.mul (blockHomogeneous_flattenPoly T r l)
  have hpf_eval (x : ∀ i : Fin k, Fin (n i) → ℂ) :
      eval (fun s => x s.1 s.2) pf =
        f (fun J => ∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (J j)) := by
    have hdecomp : (fun J : Index (snocN n q) => ∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (J j)) =
        ∑ J : Index (snocN n q),
          (∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (J j)) • Pi.single J 1 := by
      funext J; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum, ← (snocIndexEquiv n q).sum_comp, Fintype.sum_prod_type_right]
    simp only [map_sum, map_mul, eval_C, eval_prod_X, flattenPoly, snocIndexEquiv,
      Equiv.coe_fn_mk, map_smul, smul_eq_mul, prod_snocVec]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I _
    unfold flattenMul
    ring
  have hpf_mem : pf ∈ Submodule.span ℂ (Set.range (skewForm (projGrad T))) := by
    apply pkg.koszul_vanishing (Or.inr rfl) hn (fun h => by omega) (projGrad T)
      (pkg.proj_section T) hsimple pf hpf_hom
    intro x hx hskew
    let xv : ∀ i : Fin k, Fin (n i) → ℂ := fun i a => x ⟨i, a⟩
    have hxv : ∀ i, xv i ≠ 0 := by
      intro i hi; obtain ⟨a, ha⟩ := hx i; exact ha (congrFun hi a)
    obtain ⟨r₀, hr₀⟩ := hbp xv hxv
    have hy : flattenMul T xv ≠ 0 := fun h0 => hr₀ (congrFun h0 r₀)
    have hsing := isSingularTuple_snoc_flatten pkg T xv hxv hy hskew
    have hmem : (fun J => ∏ j : Fin (k + 1), snocVec xv (flattenMul T xv) j (J j)) ∈ singularSpan T :=
      Submodule.subset_span ⟨snocVec xv (flattenMul T xv), hsing, rfl⟩
    change eval (fun s => xv s.1 s.2) pf = 0
    rw [hpf_eval xv]
    exact hf _ hmem
  let traceId : MvPolynomial (TupleCoord n) ℂ →ₗ[ℂ] ℂ :=
    ∑ I : Index n, MvPolynomial.lcoeff ℂ (2 • indexMonom I)
  have htrace_prod (I₁ I₂ : Index n) :
      traceId (monomial (indexMonom I₁) 1 * monomial (indexMonom I₂) 1) =
        if I₁ = I₂ then 1 else 0 := by
    rw [MvPolynomial.monomial_mul, mul_one]
    simp only [traceId, LinearMap.coe_sum, Finset.sum_apply, lcoeff_apply, coeff_monomial]
    by_cases h12 : I₁ = I₂
    · subst h12
      rw [if_pos rfl, Finset.sum_eq_single I₁]
      · rw [if_pos (by rw [two_smul])]
      · intro I _ hI
        rw [if_neg (fun h => hI ((indexMonom_add_eq_two_mul_iff I₁ I₁ I).mp h).1.symm)]
      · simp
    · rw [if_neg h12]
      apply Finset.sum_eq_zero
      intro I _
      rw [if_neg]
      intro h
      have h' := (indexMonom_add_eq_two_mul_iff I₁ I₂ I).mp h
      exact h12 (h'.1.trans h'.2.symm)
  have htrace_pf : traceId pf = f T := by
    have hTdecomp : T = ∑ J : Index (snocN n q), T J • Pi.single J 1 := by
      funext J; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hTdecomp, map_sum, ← (snocIndexEquiv n q).sum_comp, Fintype.sum_prod_type_right]
    unfold pf flattenPoly
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro I₁ _
    rw [Finset.sum_eq_single I₁]
    · have hterm : (C (f (Pi.single (snocIndex I₁ r) 1)) * ∏ j : Fin k, X ⟨j, I₁ j⟩) *
          (C (T (snocIndex I₁ r)) * ∏ j : Fin k, X ⟨j, I₁ j⟩) =
          (f (Pi.single (snocIndex I₁ r) 1) * T (snocIndex I₁ r)) •
            (monomial (indexMonom I₁) 1 * monomial (indexMonom I₁) 1) := by
        rw [prod_X_eq_monomial, smul_eq_C_mul, map_mul]; ring
      rw [hterm, map_smul, htrace_prod, if_pos rfl]
      simp [snocIndexEquiv, mul_comm]
    · intro I₂ _ hne
      have hterm : (C (f (Pi.single (snocIndex I₁ r) 1)) * ∏ j : Fin k, X ⟨j, I₁ j⟩) *
          (C (T (snocIndex I₂ r)) * ∏ j : Fin k, X ⟨j, I₂ j⟩) =
          (f (Pi.single (snocIndex I₁ r) 1) * T (snocIndex I₂ r)) •
            (monomial (indexMonom I₁) 1 * monomial (indexMonom I₂) 1) := by
        rw [prod_X_eq_monomial, prod_X_eq_monomial, smul_eq_C_mul, map_mul]; ring
      rw [hterm, map_smul, htrace_prod, if_neg hne.symm, smul_zero]
    · simp
  have htrace_skew (e : OrderedPair n) : traceId (skewForm (projGrad T) e) = 0 := by
    obtain ⟨i, ⟨⟨a, b⟩, hab⟩⟩ := e
    have hterm (u v : Fin (n i)) :
        traceId (X ⟨i, v⟩ * projGrad T ⟨i, u⟩) =
          ∑ r : Fin q, ∑ I ∈ Finset.univ.filter (fun I : Index n => I i = u),
            T (snocIndex I r) * T (snocIndex (update I i v) r) := by
      unfold projGrad partialFlattenPoly flattenPoly
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I₁ _
      by_cases hI₁ : I₁ i = u
      · rw [if_pos hI₁, if_pos hI₁, Finset.mul_sum, Finset.mul_sum, map_sum,
          Finset.sum_eq_single (update I₁ i v)]
        · have hmul : (X ⟨i, v⟩ : MvPolynomial (TupleCoord n) ℂ) *
              (C (T (snocIndex I₁ r)) * (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                (C (T (snocIndex (update I₁ i v) r)) * ∏ j : Fin k, X ⟨j, update I₁ i v j⟩)) =
              (T (snocIndex I₁ r) * T (snocIndex (update I₁ i v) r)) •
                (monomial (indexMonom (update I₁ i v)) 1 * monomial (indexMonom (update I₁ i v)) 1) := by
            calc (X ⟨i, v⟩ : MvPolynomial (TupleCoord n) ℂ) *
                  (C (T (snocIndex I₁ r)) * (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                    (C (T (snocIndex (update I₁ i v) r)) * ∏ j : Fin k, X ⟨j, update I₁ i v j⟩))
                = C (T (snocIndex I₁ r) * T (snocIndex (update I₁ i v) r)) *
                    ((X ⟨i, v⟩ * ∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                      ∏ j : Fin k, X ⟨j, update I₁ i v j⟩) := by rw [map_mul]; ring
              _ = (T (snocIndex I₁ r) * T (snocIndex (update I₁ i v) r)) •
                    (monomial (indexMonom (update I₁ i v)) 1 * monomial (indexMonom (update I₁ i v)) 1) := by
                  rw [mul_prod_erase_X I₁ i v, prod_X_eq_monomial, smul_eq_C_mul]
          rw [hmul, map_smul, htrace_prod, if_pos rfl, smul_eq_mul, mul_one]
        · intro I₂ _ hne
          have hmul : (X ⟨i, v⟩ : MvPolynomial (TupleCoord n) ℂ) *
              (C (T (snocIndex I₁ r)) * (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                (C (T (snocIndex I₂ r)) * ∏ j : Fin k, X ⟨j, I₂ j⟩)) =
              (T (snocIndex I₁ r) * T (snocIndex I₂ r)) •
                (monomial (indexMonom (update I₁ i v)) 1 * monomial (indexMonom I₂) 1) := by
            calc (X ⟨i, v⟩ : MvPolynomial (TupleCoord n) ℂ) *
                  (C (T (snocIndex I₁ r)) * (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                    (C (T (snocIndex I₂ r)) * ∏ j : Fin k, X ⟨j, I₂ j⟩))
                = C (T (snocIndex I₁ r) * T (snocIndex I₂ r)) *
                    ((X ⟨i, v⟩ * ∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                      ∏ j : Fin k, X ⟨j, I₂ j⟩) := by rw [map_mul]; ring
              _ = (T (snocIndex I₁ r) * T (snocIndex I₂ r)) •
                    (monomial (indexMonom (update I₁ i v)) 1 * monomial (indexMonom I₂) 1) := by
                  rw [mul_prod_erase_X I₁ i v, prod_X_eq_monomial, smul_eq_C_mul]
          rw [hmul, map_smul, htrace_prod, if_neg hne.symm, smul_zero]
        · simp
      · rw [if_neg hI₁, if_neg hI₁, zero_mul, mul_zero, map_zero]
    unfold skewForm
    rw [map_sub, hterm a b, hterm b a]
    have heq : (∑ r : Fin q, ∑ I ∈ Finset.univ.filter (fun I : Index n => I i = a),
          T (snocIndex I r) * T (snocIndex (update I i b) r)) =
        ∑ r : Fin q, ∑ I ∈ Finset.univ.filter (fun I : Index n => I i = b),
          T (snocIndex I r) * T (snocIndex (update I i a) r) := by
      apply Finset.sum_congr rfl
      intro r _
      refine Finset.sum_bij (fun I _ => update I i b) ?_ ?_ ?_ ?_
      · intro I _; simp
      · intro I₁ hI₁ I₂ hI₂ heq
        have h1 : I₁ i = a := (Finset.mem_filter.mp hI₁).2
        have h2 : I₂ i = a := (Finset.mem_filter.mp hI₂).2
        funext j
        by_cases hj : j = i
        · subst hj; rw [h1, h2]
        · have := congrFun heq j; simpa [update_of_ne hj] using this
      · intro J hJ
        have hJb : J i = b := (Finset.mem_filter.mp hJ).2
        refine ⟨update J i a, by simp, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp [hJb]
        · simp [update_of_ne hj]
      · intro I hI
        have hIa : I i = a := (Finset.mem_filter.mp hI).2
        have hupd : update (update I i b) i a = I := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hIa]
          · simp [update_of_ne hj]
        rw [hupd, mul_comm]
    rw [heq, sub_self]
  rw [← htrace_pf]
  refine Submodule.span_induction ?_ (map_zero traceId)
    (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hpf_mem
  rintro _ ⟨e, rfl⟩
  exact htrace_skew e

/-- **Conjunct 2 (Conjecture 6.5):** For every positive tensor format, a generic tensor lies in its own singular span. -/
theorem generic_membership (pkg : Stage12Package) :
    ∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
      HoldsGenerically (fun T : Tensor n => T ∈ singularSpan T) := by
  intro k
  induction k with
  | zero => intro hk; exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    intro _ n hn
    cases k with
    | zero => exact generic_membership_one n
    | succ k' =>
      by_cases h1 : ∃ i₀ : Fin (k' + 2), n i₀ = 1
      · obtain ⟨i₀, hi₀⟩ := h1
        let e : Fin (k' + 2) ≃ Fin (k' + 2) := Equiv.swap i₀ (Fin.last (k' + 1))
        apply generic_membership_perm n e
        let d : Fin (k' + 1) → ℕ := fun i => n (e i.castSucc)
        have hsnoc : n ∘ e = Fin.snoc d 1 := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [e, hi₀]
          · simp [d]
        rw [hsnoc]
        exact generic_membership_snoc_one d (ih (Nat.succ_pos k') d (fun i => hn _))
      · push Not at h1
        have hn2 : ∀ i : Fin (k' + 2), 2 ≤ n i := fun i => by
          have := hn i; have := h1 i; omega
        obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
        let e : Fin (k' + 2) ≃ Fin (k' + 2) := Equiv.swap i₀ (Fin.last (k' + 1))
        apply generic_membership_perm n e
        let d : Fin (k' + 1) → ℕ := fun i => n (e i.castSucc)
        let q : ℕ := n i₀
        have hsnoc : n ∘ e = Fin.snoc d q := by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [e, q]
          · simp [d]
        rw [hsnoc]
        have hd2 : ∀ i : Fin (k' + 1), 2 ≤ d i := fun i => hn2 _
        have hdq : ∀ i : Fin (k' + 1), d i ≤ q := fun i => hmax _ (Finset.mem_univ _)
        by_cases hqb : q ≤ 1 + ∑ i : Fin (k' + 1), (d i - 1)
        · apply generic_membership_balanced pkg (Fin.snoc d q)
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa [q] using hn2 i₀
            · simpa using hd2 i
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · have he : Finset.univ.erase (Fin.last (k' + 1)) = Finset.univ.map Fin.castSuccEmb := by
                ext l
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
                  Finset.mem_map, Fin.castSuccEmb_apply]
                exact ⟨fun h => ⟨l.castPred h, Fin.castSucc_castPred l h⟩,
                  fun ⟨i, hi⟩ => hi ▸ Fin.castSucc_ne_last i⟩
              rw [he, Finset.sum_map]
              simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last]
              omega
            · let d' : Fin (k' + 2) → ℕ := Fin.snoc d q
              have hlast : Fin.last (k' + 1) ∈ Finset.univ.erase i.castSucc :=
                Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
              have hle : d' (Fin.last (k' + 1)) - 1 ≤
                  ∑ l ∈ Finset.univ.erase i.castSucc, (d' l - 1) :=
                Finset.single_le_sum (f := fun l => d' l - 1) (fun _ _ => Nat.zero_le _) hlast
              change d' i.castSucc - 1 ≤ ∑ l ∈ Finset.univ.erase i.castSucc, (d' l - 1)
              have h1 : d' i.castSucc = d i := Fin.snoc_castSucc (α := fun _ => ℕ) q d i
              have h2 : d' (Fin.last (k' + 1)) = q := Fin.snoc_last (α := fun _ => ℕ) q d
              have := hdq i
              omega
        · exact generic_membership_projected pkg d hd2 q (by omega)

end GenericMembership

/-! ### Part 3: Conjunct 1 — Stabilization Beyond Boundary -/

section Stabilization

/-! #### 3.1 Segre-symmetric matrix space `SymSeg n` and multiquadratic pairing -/

/-- Unordered pairs with repetition in each factor: indexes the basis of `SymSeg n`. -/
abbrev UnordPair {k : ℕ} (n : Fin k → ℕ) :=
  ∀ i : Fin k, {p : Fin (n i) × Fin (n i) // p.1 ≤ p.2}

private def canonPair {k : ℕ} {n : Fin k → ℕ} (I J : Index n) : UnordPair n :=
  fun i => if h : I i ≤ J i then ⟨(I i, J i), h⟩ else ⟨(J i, I i), le_of_not_ge h⟩

private theorem canonPair_swap {k : ℕ} {n : Fin k → ℕ} (I J : Index n) (i : Fin k) :
    canonPair (update I i (J i)) (update J i (I i)) = canonPair I J := by
  funext l
  apply Subtype.ext
  unfold canonPair
  by_cases hl : l = i
  · subst hl
    simp only [update_self]
    by_cases h1 : I l ≤ J l
    · by_cases h2 : J l ≤ I l
      · have heq : I l = J l := le_antisymm h1 h2
        simp [heq]
      · simp [h1, h2]
    · have h2 : J l ≤ I l := le_of_not_ge h1
      simp [h1, h2]
  · simp [update_of_ne hl]

private theorem canonPair_self {k : ℕ} {n : Fin k → ℕ} (u : UnordPair n) :
    canonPair (fun i => (u i).1.1) (fun i => (u i).1.2) = u := by
  funext i
  apply Subtype.ext
  simp [canonPair, (u i).2]

/-- Space of `D × D` matrices invariant under swapping any single factor's row and column index. -/
def SymSeg {k : ℕ} (n : Fin k → ℕ) : Submodule ℂ (Matrix (Index n) (Index n) ℂ) where
  carrier := {M | ∀ (i : Fin k) (I J : Index n), M (update I i (J i)) (update J i (I i)) = M I J}
  zero_mem' := by simp
  add_mem' := by intro M N hM hN i I J; exact congrArg₂ (· + ·) (hM i I J) (hN i I J)
  smul_mem' := by intro r M hM i I J; exact congrArg (r * ·) (hM i I J)

/-- Subset swap of coordinates preserves entries of `M ∈ SymSeg n`. -/
private theorem symSeg_swap_subset {k : ℕ} {n : Fin k → ℕ} (M : SymSeg n)
    (S : Finset (Fin k)) (I J : Index n) :
    M.1 (fun i => if i ∈ S then J i else I i) (fun i => if i ∈ S then I i else J i) = M.1 I J := by
  classical
  induction S using Finset.induction_on generalizing I J with
  | empty => simp
  | insert a S ha ih =>
    let I₁ : Index n := fun i => if i ∈ S then J i else I i
    let J₁ : Index n := fun i => if i ∈ S then I i else J i
    have hI : (fun i => if i ∈ insert a S then J i else I i) = update I₁ a (J₁ a) := by
      funext i
      by_cases hi : i = a
      · subst hi; simp [I₁, J₁, ha]
      · simp [I₁, hi]
    have hJ : (fun i => if i ∈ insert a S then I i else J i) = update J₁ a (I₁ a) := by
      funext i
      by_cases hi : i = a
      · subst hi; simp [I₁, J₁, ha]
      · simp [J₁, hi]
    rw [hI, hJ, M.2 a I₁ J₁]
    exact ih I J

private theorem symSeg_symm {k : ℕ} {n : Fin k → ℕ} (M : SymSeg n) (I J : Index n) :
    M.1 J I = M.1 I J := by
  simpa using symSeg_swap_subset M Finset.univ I J

private theorem symSeg_canonPair {k : ℕ} {n : Fin k → ℕ} (M : SymSeg n) (I J : Index n) :
    M.1 (fun i => (canonPair I J i).1.1) (fun i => (canonPair I J i).1.2) = M.1 I J := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun i => ¬ I i ≤ J i)
  have h1 : (fun i => (canonPair I J i).1.1) = (fun i => if i ∈ S then J i else I i) := by
    funext i; simp only [canonPair, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl
  have h2 : (fun i => (canonPair I J i).1.2) = (fun i => if i ∈ S then I i else J i) := by
    funext i; simp only [canonPair, S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl
  rw [h1, h2]
  exact symSeg_swap_subset M S I J

/-- Linear isomorphism `SymSeg n ≃ₗ[ℂ] (UnordPair n → ℂ)`. -/
private def symSegEquiv {k : ℕ} (n : Fin k → ℕ) : SymSeg n ≃ₗ[ℂ] (UnordPair n → ℂ) where
  toFun M u := M.1 (fun i => (u i).1.1) (fun i => (u i).1.2)
  invFun f := ⟨fun I J => f (canonPair I J), fun i I J => by dsimp only; rw [canonPair_swap]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    apply Subtype.ext; ext I J
    exact symSeg_canonPair M I J
  right_inv f := by
    funext u
    dsimp only
    rw [canonPair_self]

private instance symSeg_finite {k : ℕ} (n : Fin k → ℕ) : Module.Finite ℂ (SymSeg n) :=
  Module.Finite.equiv (symSegEquiv n).symm

private theorem card_unordPair_factor (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2 := by
  have h2 : 2 * Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let S := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 ≤ p.2)
      have hcard : Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} = S.card := by
        rw [Fintype.card_subtype]
      rw [hcard]
      let S₁ := S.filter (fun p => p.2 ≠ Fin.last m)
      let S₂ := S.filter (fun p => p.2 = Fin.last m)
      have hdisj : Disjoint S₁ S₂ :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hunion : S₁ ∪ S₂ = S := by
        ext p; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]; tauto
      have hS₁ : S₁.card = Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij
          (fun p hp => (p.1.castPred (by
            have hpS := Finset.mem_filter.mp hp
            have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hpS.1).2
            intro h1; apply hpS.2
            exact le_antisymm (Fin.le_last p.2) (h1 ▸ hle)), p.2.castPred (Finset.mem_filter.mp hp).2))
          ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          ext
          · simpa using congrArg Fin.val h1
          · simpa using congrArg Fin.val h2
        · intro q hq
          refine ⟨(q.1.castSucc, q.2.castSucc), ?_, ?_⟩
          · simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(Finset.mem_filter.mp hq).2, Fin.castSucc_ne_last q.2⟩
          · ext <;> simp
      have hS₂ : S₂.card = m + 1 := by
        conv_rhs => rw [← Fintype.card_fin (m + 1)]
        refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (h1.trans h2.symm)
        · intro a _
          refine ⟨(a, Fin.last m), ?_, rfl⟩
          simp [S₂, S, Fin.le_last]
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hS₁, hS₂, mul_add, ih]
      ring
  omega

private theorem card_orderedPair_factor (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) / 2 := by
  have h2 : 2 * Fintype.card {p : Fin m × Fin m // p.1 < p.2} + 2 * m = m * (m + 1) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => ne_of_lt h1 h2)
    have hunion :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) =
        Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq.symm
    have hdiag : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)).card = m := by
      conv_rhs => rw [← Fintype.card_fin m]
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2))
      · intro a _; exact ⟨(a, a), by simp, rfl⟩
    have hle := card_unordPair_factor m
    rw [Fintype.card_subtype] at hle
    have hlt : Fintype.card {p : Fin m × Fin m // p.1 < p.2} =
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card := Fintype.card_subtype _
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, hdiag] at hcard
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    have h2le : 2 * (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2)).card = m * (m + 1) := by
      rw [hle]; exact Nat.mul_div_cancel' heven
    omega
  cases m with
  | zero => simp
  | succ m =>
    have : 2 * Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} = (m + 1) * m := by
      have : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      omega
    simp only [Nat.add_sub_cancel]
    omega

private theorem finrank_symSeg {k : ℕ} (n : Fin k → ℕ) :
    Module.finrank ℂ (SymSeg n) = ∏ i : Fin k, (n i * (n i + 1) / 2) := by
  rw [(symSegEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact card_unordPair_factor (n i)

private def basisSym {k : ℕ} {n : Fin k → ℕ} (u : UnordPair n) : SymSeg n :=
  (symSegEquiv n).symm (Pi.single u 1)

private noncomputable def unordMonom {k : ℕ} {n : Fin k → ℕ} (u : UnordPair n) : TupleCoord n →₀ ℕ :=
  indexMonom (fun i => (u i).1.1) + indexMonom (fun i => (u i).1.2)

private theorem unordMonom_canonPair {k : ℕ} {n : Fin k → ℕ} (I J : Index n) :
    unordMonom (canonPair I J) = indexMonom I + indexMonom J := by
  ext ⟨i, a⟩
  simp only [unordMonom, Finsupp.add_apply, indexMonom_apply, canonPair]
  by_cases h : I i ≤ J i
  · simp [h]
  · simp [h, add_comm]

private theorem unordMonom_injective {k : ℕ} {n : Fin k → ℕ} :
    Function.Injective (unordMonom (n := n)) := by
  intro u v h
  funext i
  apply Subtype.ext
  have hval (a : Fin (n i)) :
      (if a = (u i).1.1 then (1 : ℕ) else 0) + (if a = (u i).1.2 then 1 else 0) =
      (if a = (v i).1.1 then 1 else 0) + (if a = (v i).1.2 then 1 else 0) := by
    have := congrFun (congrArg DFunLike.coe h) ⟨i, a⟩
    simpa only [unordMonom, Finsupp.add_apply, indexMonom_apply] using this
  have hu := (u i).2
  have hv := (v i).2
  have h1 := hval (u i).1.1
  have h2 := hval (u i).1.2
  have h3 := hval (v i).1.1
  have h4 := hval (v i).1.2
  by_cases h12 : (u i).1.1 = (u i).1.2
  · rw [h12, if_pos rfl] at h2
    have hv1 : (u i).1.2 = (v i).1.1 := by
      by_contra hc; rw [if_neg hc] at h2
      by_cases h2' : (u i).1.2 = (v i).1.2 <;> simp [h2'] at h2
    have hv2 : (u i).1.2 = (v i).1.2 := by
      by_contra hc; rw [if_neg hc] at h2
      by_cases h1' : (u i).1.2 = (v i).1.1 <;> simp [h1'] at h2
    exact Prod.ext (h12.trans hv1) hv2
  · have hlt : (u i).1.1 < (u i).1.2 := lt_of_le_of_ne hu h12
    have h1' : (u i).1.1 = (v i).1.1 ∨ (u i).1.1 = (v i).1.2 := by
      by_contra hc; push Not at hc
      rw [if_pos rfl, if_neg h12, if_neg hc.1, if_neg hc.2] at h1; omega
    have h2' : (u i).1.2 = (v i).1.1 ∨ (u i).1.2 = (v i).1.2 := by
      by_contra hc; push Not at hc
      rw [if_neg (Ne.symm h12), if_pos rfl, if_neg hc.1, if_neg hc.2] at h2; omega
    rcases h1' with h1a | h1b <;> rcases h2' with h2a | h2b
    · exfalso; exact h12 (h1a.trans h2a.symm)
    · exact Prod.ext h1a h2b
    · exfalso; exact not_lt_of_ge hv (h1b ▸ h2a ▸ hlt)
    · exfalso; exact h12 (h1b.trans h2b.symm)

private theorem blockHomogeneous_two_mem_range_unordMonom {k : ℕ} {n : Fin k → ℕ}
    {p : MvPolynomial (TupleCoord n) ℂ} (hp : BlockHomogeneous p (fun _ => 2))
    {m : TupleCoord n →₀ ℕ} (hm : m ∈ p.support) :
    ∃ u : UnordPair n, unordMonom u = m := by
  have hsum (i : Fin k) : (∑ a : Fin (n i), m ⟨i, a⟩) = 2 := by
    have hw := hp i (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    rw [Fintype.sum_sigma] at hw
    have hfilt : (∑ j : Fin k, ∑ a : Fin (n j), m ⟨j, a⟩ * (if j = i then 1 else 0)) =
        ∑ a : Fin (n i), m ⟨i, a⟩ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · simp
    simpa [smul_eq_mul] using hfilt.symm.trans hw
  have hfac (i : Fin k) : ∃ p : {p : Fin (n i) × Fin (n i) // p.1 ≤ p.2},
      ∀ a : Fin (n i), m ⟨i, a⟩ = (if a = p.1.1 then 1 else 0) + (if a = p.1.2 then 1 else 0) := by
    have hsi := hsum i
    have hpos : ∃ a : Fin (n i), 0 < m ⟨i, a⟩ := by
      by_contra hall; push Not at hall
      have hz : (∑ a : Fin (n i), m ⟨i, a⟩) = 0 :=
        Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hall a)
      omega
    obtain ⟨a, ha⟩ := hpos
    by_cases ha2 : 2 ≤ m ⟨i, a⟩
    · have hrest : ∀ b : Fin (n i), b ≠ a → m ⟨i, b⟩ = 0 := by
        intro b hba
        have hs := Finset.add_sum_erase Finset.univ (fun c => m ⟨i, c⟩) (Finset.mem_univ a)
        have hle := Finset.single_le_sum (f := fun c => m ⟨i, c⟩) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
        omega
      have haeq : m ⟨i, a⟩ = 2 := by
        have hs := Finset.add_sum_erase Finset.univ (fun c => m ⟨i, c⟩) (Finset.mem_univ a)
        have hz : (∑ c ∈ Finset.univ.erase a, m ⟨i, c⟩) = 0 :=
          Finset.sum_eq_zero fun c hc => hrest c (Finset.mem_erase.mp hc).1
        omega
      refine ⟨⟨(a, a), le_refl a⟩, fun b => ?_⟩
      by_cases hba : b = a
      · subst hba; simp [haeq]
      · simp [hba, hrest b hba]
    · have ha1 : m ⟨i, a⟩ = 1 := by omega
      have hs := Finset.add_sum_erase Finset.univ (fun c => m ⟨i, c⟩) (Finset.mem_univ a)
      have hsum_er : (∑ c ∈ Finset.univ.erase a, m ⟨i, c⟩) = 1 := by omega
      have hpos2 : ∃ b ∈ Finset.univ.erase a, 0 < m ⟨i, b⟩ := by
        by_contra hall; push Not at hall
        have hz : (∑ c ∈ Finset.univ.erase a, m ⟨i, c⟩) = 0 :=
          Finset.sum_eq_zero fun c hc => Nat.eq_zero_of_le_zero (hall c hc)
        omega
      obtain ⟨b, hb_mem, hb_pos⟩ := hpos2
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hrest : ∀ c : Fin (n i), c ≠ a → c ≠ b → m ⟨i, c⟩ = 0 := by
        intro c hca hcb
        have hs2 := Finset.add_sum_erase (Finset.univ.erase a) (fun d => m ⟨i, d⟩) hb_mem
        have hle := Finset.single_le_sum (f := fun d => m ⟨i, d⟩) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩)
        omega
      have hb1 : m ⟨i, b⟩ = 1 := by
        have hs2 := Finset.add_sum_erase (Finset.univ.erase a) (fun d => m ⟨i, d⟩) hb_mem
        have hz : (∑ c ∈ (Finset.univ.erase a).erase b, m ⟨i, c⟩) = 0 :=
          Finset.sum_eq_zero fun c hc =>
            hrest c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
        omega
      rcases le_total a b with hab | hba_le
      · refine ⟨⟨(a, b), hab⟩, fun c => ?_⟩
        by_cases hca : c = a
        · subst hca; simp [ha1, hba.symm]
        · by_cases hcb : c = b
          · subst hcb; simp [hb1, hba]
          · simp [hca, hcb, hrest c hca hcb]
      · refine ⟨⟨(b, a), hba_le⟩, fun c => ?_⟩
        by_cases hca : c = a
        · subst hca; simp [ha1, hba.symm]
        · by_cases hcb : c = b
          · subst hcb; simp [hb1, hba]
          · simp [hca, hcb, hrest c hca hcb]
  choose u hu using hfac
  refine ⟨u, ?_⟩
  ext ⟨i, a⟩
  simp only [unordMonom, Finsupp.add_apply, indexMonom_apply]
  exact (hu i a).symm

/-- Linear map sending a functional `φ : SymSeg n →ₗ[ℂ] ℂ` to its multiquadratic polynomial. -/
private noncomputable def functionalToPoly {k : ℕ} {n : Fin k → ℕ} :
    Module.Dual ℂ (SymSeg n) →ₗ[ℂ] MvPolynomial (TupleCoord n) ℂ where
  toFun φ := ∑ u : UnordPair n, C (φ (basisSym u)) * monomial (unordMonom u) 1
  map_add' φ ψ := by
    simp only [LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [smul_eq_C_mul, mul_assoc]

/-- Linear map sending a polynomial to the functional on `SymSeg n` picking out `unordMonom` coefficients. -/
private noncomputable def polyToFunctional {k : ℕ} {n : Fin k → ℕ} :
    MvPolynomial (TupleCoord n) ℂ →ₗ[ℂ] Module.Dual ℂ (SymSeg n) where
  toFun p :=
    { toFun := fun M => ∑ u : UnordPair n, MvPolynomial.coeff (unordMonom u) p * symSegEquiv n M u
      map_add' := fun M N => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring }
  map_add' p q := by
    ext M; simp [coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    ext M
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, coeff_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring

private theorem polyToFunctional_functionalToPoly {k : ℕ} {n : Fin k → ℕ}
    (φ : Module.Dual ℂ (SymSeg n)) :
    polyToFunctional (functionalToPoly φ) = φ := by
  ext M
  have hM : M = ∑ u : UnordPair n, (symSegEquiv n M u) • basisSym u := by
    apply (symSegEquiv n).injective
    simp only [map_sum, map_smul, basisSym, LinearEquiv.apply_symm_apply]
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hM, map_sum]
  simp only [polyToFunctional, functionalToPoly, LinearMap.coe_mk, AddHom.coe_mk,
    coeff_sum, ← smul_eq_C_mul, coeff_smul, coeff_monomial, smul_eq_mul, map_smul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single u]
  · simp [mul_comm]
  · intro v _ hvu
    rw [if_neg (fun h => hvu (unordMonom_injective h)), mul_zero]
  · simp

private theorem functionalToPoly_injective {k : ℕ} {n : Fin k → ℕ} :
    Function.Injective (functionalToPoly (n := n)) :=
  Function.LeftInverse.injective polyToFunctional_functionalToPoly

private theorem functionalToPoly_polyToFunctional {k : ℕ} {n : Fin k → ℕ}
    {p : MvPolynomial (TupleCoord n) ℂ} (hp : BlockHomogeneous p (fun _ => 2)) :
    functionalToPoly (polyToFunctional p) = p := by
  ext m
  simp only [functionalToPoly, polyToFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    coeff_sum, ← smul_eq_C_mul, coeff_smul, coeff_monomial, smul_eq_mul]
  have hbasis (u : UnordPair n) :
      (∑ v : UnordPair n, coeff (unordMonom v) p * symSegEquiv n (basisSym u) v) =
        coeff (unordMonom u) p := by
    rw [Finset.sum_eq_single u]
    · simp [basisSym]
    · intro v _ hvu; simp [basisSym, Pi.single_eq_of_ne hvu]
    · simp
  simp_rw [hbasis]
  by_cases hm : m ∈ p.support
  · obtain ⟨u, rfl⟩ := blockHomogeneous_two_mem_range_unordMonom hp hm
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [if_neg (fun h => hvu (unordMonom_injective h)), mul_zero]
    · simp
  · have hz : coeff m p = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hz]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hmu : unordMonom u = m
    · rw [hmu, hz, zero_mul]
    · rw [if_neg hmu, mul_zero]

private theorem functionalToPoly_blockHomogeneous {k : ℕ} {n : Fin k → ℕ}
    (φ : Module.Dual ℂ (SymSeg n)) :
    BlockHomogeneous (functionalToPoly φ) (fun _ => 2) := by
  intro l
  unfold functionalToPoly
  apply IsWeightedHomogeneous.sum
  intro u _
  apply IsWeightedHomogeneous.C_mul
  have hm : (monomial (unordMonom u) (1 : ℂ)) =
      (∏ j : Fin k, X ⟨j, (u j).1.1⟩) * (∏ j : Fin k, X ⟨j, (u j).1.2⟩) := by
    rw [prod_X_eq_monomial, prod_X_eq_monomial, MvPolynomial.monomial_mul, mul_one]; rfl
  rw [hm]
  exact (blockHomogeneous_prod_X (fun j => (u j).1.1) l).mul
    (blockHomogeneous_prod_X (fun j => (u j).1.2) l)

/-- Outer square `u u^t` as an element of `SymSeg n`. -/
private def outerSym {k : ℕ} {n : Fin k → ℕ} (x : ∀ i : Fin k, Fin (n i) → ℂ) : SymSeg n :=
  ⟨fun I J => (∏ i : Fin k, x i (I i)) * (∏ i : Fin k, x i (J i)), by
    intro i I J
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [update_self]
    have h1 : (∏ j ∈ Finset.univ.erase i, x j (update I i (J i) j)) =
        ∏ j ∈ Finset.univ.erase i, x j (I j) :=
      Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
    have h2 : (∏ j ∈ Finset.univ.erase i, x j (update J i (I i) j)) =
        ∏ j ∈ Finset.univ.erase i, x j (J j) :=
      Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
    rw [h1, h2]; ring⟩

private theorem functionalToPoly_eval_outer {k : ℕ} {n : Fin k → ℕ}
    (φ : Module.Dual ℂ (SymSeg n)) (x : ∀ i : Fin k, Fin (n i) → ℂ) :
    eval (fun s => x s.1 s.2) (functionalToPoly φ) = φ (outerSym x) := by
  have hout : outerSym x = ∑ u : UnordPair n, (symSegEquiv n (outerSym x) u) • basisSym u := by
    apply (symSegEquiv n).injective
    simp only [map_sum, map_smul, basisSym, LinearEquiv.apply_symm_apply]
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hout, map_sum]
  simp only [functionalToPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, eval_C,
    map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hm : (monomial (unordMonom u) (1 : ℂ)) =
      (∏ j : Fin k, X ⟨j, (u j).1.1⟩) * (∏ j : Fin k, X ⟨j, (u j).1.2⟩) := by
    rw [prod_X_eq_monomial, prod_X_eq_monomial, MvPolynomial.monomial_mul, mul_one]; rfl
  rw [hm, map_mul, eval_prod_X, eval_prod_X]
  change φ (basisSym u) * ((∏ j : Fin k, x j (u j).1.1) * (∏ j : Fin k, x j (u j).1.2)) =
    ((∏ j : Fin k, x j (u j).1.1) * (∏ j : Fin k, x j (u j).1.2)) * φ (basisSym u)
  ring

private theorem polyToFunctional_monomial_prod {k : ℕ} {n : Fin k → ℕ}
    (I J : Index n) (M : SymSeg n) :
    polyToFunctional (monomial (indexMonom I) 1 * monomial (indexMonom J) 1) M = M.1 I J := by
  rw [MvPolynomial.monomial_mul, mul_one, ← unordMonom_canonPair I J]
  simp only [polyToFunctional, LinearMap.coe_mk, AddHom.coe_mk, coeff_monomial]
  rw [Finset.sum_eq_single (canonPair I J)]
  · rw [if_pos rfl, one_mul]
    exact symSeg_canonPair M I J
  · intro u _ hu
    rw [if_neg (fun h => hu (unordMonom_injective h).symm), zero_mul]
  · simp

/-! #### 3.2 Subspace `P_A`, linear map `L_A`, and generic dimension `s - c` -/

/-- The preimage span `P_A ⊆ SymSeg n` of outer squares of projected critical points. -/
private def projSpan {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q)) :
    Submodule ℂ (SymSeg n) :=
  Submodule.span ℂ {M : SymSeg n | ∃ x : ∀ i : Fin k, Fin (n i) → ℂ,
    (∀ i, x i ≠ 0) ∧
    (∀ e : OrderedPair n, eval (fun s => x s.1 s.2) (skewForm (projGrad T) e) = 0) ∧
    M = outerSym x}

/-- Linear map `L_A : SymSeg n → Tensor (Fin.snoc n q)` given by `(L_A M)_{K, r} = ∑_I A_{r, I} M_{I, K}`. -/
private def mapLA {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q)) :
    SymSeg n →ₗ[ℂ] Tensor (Fin.snoc n q) where
  toFun M J :=
    let Ir := (snocIndexEquiv n q).symm J
    ∑ I : Index n, T (snocIndex I Ir.2) * M.1 I Ir.1
  map_add' M N := by
    funext J; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    funext J
    simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _; ring

private theorem mapLA_snocIndex {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
    (M : SymSeg n) (K : Index n) (r : Fin q) :
    mapLA T M (snocIndex K r) = ∑ I : Index n, T (snocIndex I r) * M.1 I K := by
  change (let Ir := (snocIndexEquiv n q).symm (snocIndexEquiv n q (K, r));
    ∑ I : Index n, T (snocIndex I Ir.2) * M.1 I Ir.1) = _
  simp

private theorem mapLA_outer {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
    (x : ∀ i : Fin k, Fin (n i) → ℂ) :
    mapLA T (outerSym x) = fun J => ∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (J j) := by
  funext J
  obtain ⟨⟨K, r⟩, rfl⟩ := (snocIndexEquiv n q).surjective J
  change mapLA T (outerSym x) (snocIndex K r) =
    ∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (snocIndex K r j)
  rw [mapLA_snocIndex, prod_snocVec]
  unfold outerSym flattenMul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _; ring

/-- For basepoint-free `T`, `singularSpan T` is the exact image of `projSpan T` under `mapLA T`. -/
private theorem singularSpan_eq_map_projSpan (pkg : Stage12Package)
    {k : ℕ} {n : Fin k → ℕ} {q : ℕ} (T : Tensor (Fin.snoc n q))
    (hbp : ∀ x : ∀ i : Fin k, Fin (n i) → ℂ, (∀ i, x i ≠ 0) → ∃ r : Fin q, flattenMul T x r ≠ 0) :
    singularSpan T = Submodule.map (mapLA T) (projSpan T) := by
  apply le_antisymm
  · rw [singularSpan, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    let x : ∀ i : Fin k, Fin (n i) → ℂ := fun i a => z i.castSucc (castSnocCastSucc i a)
    let y : Fin q → ℂ := fun r => z (Fin.last k) (castSnocLast r)
    have hz_eq : z = snocVec x y := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> funext a
      · rw [← cast_uncastSnocLast a, snocVec_last]
      · rw [← cast_uncastSnocCastSucc i a, snocVec_castSucc]
    have hxne : ∀ i, x i ≠ 0 := by
      intro i hi; apply hz.1 i.castSucc; funext a
      rw [← cast_uncastSnocCastSucc i a]
      exact congrFun hi (uncastSnocCastSucc i a)
    have hyne : y ≠ 0 := by
      intro hy; apply hz.1 (Fin.last k); funext r
      rw [← cast_uncastSnocLast r]
      exact congrFun hy (uncastSnocLast r)
    have hr0_ex : ∃ r₀ : Fin q, y r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hyne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hr0_ex
    let lam : ℂ := flattenMul T x r₀ * (y r₀)⁻¹
    have hflat_eq (r : Fin q) : flattenMul T x r = lam * y r := by
      have h2 := hz.2 (Fin.last k) (castSnocLast r) (castSnocLast r₀)
      rw [hz_eq, pkg.contraction_last, pkg.contraction_last, snocVec_last, snocVec_last] at h2
      have := congrArg (· * (y r₀)⁻¹) h2
      rw [mul_assoc, mul_inv_cancel₀ hr₀, mul_one] at this
      rw [this]; unfold lam; ring
    obtain ⟨r₁, hr₁⟩ := hbp x hxne
    have hlam : lam ≠ 0 := by
      intro h0; rw [hflat_eq r₁, h0, zero_mul] at hr₁; exact hr₁ rfl
    have hy_eq : y = fun r => lam⁻¹ * flattenMul T x r := by
      funext r; rw [hflat_eq r, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
    have hskew (e : OrderedPair n) :
        eval (fun s => x s.1 s.2) (skewForm (projGrad T) e) = 0 := by
      obtain ⟨i, ⟨⟨a, b⟩, hab⟩⟩ := e
      have hsc (t : Fin (n i)) :
          eval (fun s => x s.1 s.2) (projGrad T ⟨i, t⟩) =
            lam * contraction T z i.castSucc (castSnocCastSucc i t) := by
        rw [pkg.proj_eval]
        let sc : Fin (k + 1) → ℂ := Fin.snoc (fun _ => 1) lam
        have hsn : snocVec x (flattenMul T x) = fun j b => sc j * z j b := by
          funext j
          refine Fin.lastCases ?_ (fun l => ?_) j <;> funext b
          · dsimp only [sc]
            rw [← cast_uncastSnocLast b, hz_eq, snocVec_last, snocVec_last, Fin.snoc_last]
            exact hflat_eq _
          · dsimp only [sc]
            rw [← cast_uncastSnocCastSucc l b, hz_eq, snocVec_castSucc, snocVec_castSucc,
              Fin.snoc_castSucc, one_mul]
        rw [hsn, scale_contraction_s3]
        congr 1
        have hlast : Fin.last k ∈ Finset.univ.erase i.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hlast]
        have hones : (∏ j ∈ (Finset.univ.erase i.castSucc).erase (Fin.last k), sc j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          have hnl : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
          rw [← Fin.castSucc_castPred j hnl]
          exact Fin.snoc_castSucc (α := fun _ => ℂ) lam (fun _ => 1) (j.castPred hnl)
        simp [sc, hones]
      simp only [skewForm, map_sub, map_mul, eval_X, hsc a, hsc b]
      have h2 := hz.2 i.castSucc (castSnocCastSucc i a) (castSnocCastSucc i b)
      change contraction T z i.castSucc (castSnocCastSucc i a) * x i b =
        contraction T z i.castSucc (castSnocCastSucc i b) * x i a at h2
      linear_combination lam * h2
    have hout_mem : outerSym x ∈ projSpan T :=
      Submodule.subset_span ⟨x, hxne, hskew, rfl⟩
    have hU : (fun J => ∏ j : Fin (k + 1), z j (J j)) = mapLA T (lam⁻¹ • outerSym x) := by
      rw [map_smul, mapLA_outer]
      funext J
      obtain ⟨⟨K, r⟩, rfl⟩ := (snocIndexEquiv n q).surjective J
      change (∏ j : Fin (k + 1), z j (snocIndex K r j)) =
        lam⁻¹ * ∏ j : Fin (k + 1), snocVec x (flattenMul T x) j (snocIndex K r j)
      rw [hz_eq, prod_snocVec, prod_snocVec, hy_eq]; ring
    rw [hU]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hout_mem)
  · rw [projSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hxne, hskew, rfl⟩, rfl⟩
    obtain ⟨r₀, hr₀⟩ := hbp x hxne
    have hy : flattenMul T x ≠ 0 := fun h0 => hr₀ (congrFun h0 r₀)
    rw [mapLA_outer]
    exact Submodule.subset_span ⟨snocVec x (flattenMul T x),
      isSingularTuple_snoc_flatten pkg T x hxne hy hskew, rfl⟩

/-- Exact dual annihilator of `projSpan T` under Koszul completeness. -/
private theorem dualAnnihilator_projSpan_eq (pkg : Stage12Package)
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i : Fin k, 2 ≤ n i) {q : ℕ}
    (T : Tensor (Fin.snoc n q)) (hsimple : SimpleCharts (projGrad T)) :
    (projSpan T).dualAnnihilator =
      Submodule.span ℂ (Set.range (fun e : OrderedPair n => polyToFunctional (skewForm (projGrad T) e))) := by
  apply le_antisymm
  · intro φ hφ
    have hpf : functionalToPoly φ ∈ Submodule.span ℂ (Set.range (skewForm (projGrad T))) := by
      apply pkg.koszul_vanishing (Or.inr rfl) hn (fun h => by omega) (projGrad T)
        (pkg.proj_section T) hsimple (functionalToPoly φ) (functionalToPoly_blockHomogeneous φ)
      intro x hx hskew
      let xv : ∀ i : Fin k, Fin (n i) → ℂ := fun i a => x ⟨i, a⟩
      have hxv : ∀ i, xv i ≠ 0 := fun i hi => by obtain ⟨a, ha⟩ := hx i; exact ha (congrFun hi a)
      change eval (fun s => xv s.1 s.2) (functionalToPoly φ) = 0
      rw [functionalToPoly_eval_outer]
      exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (outerSym xv) (Submodule.subset_span ⟨xv, hxv, hskew, rfl⟩)
    rw [← polyToFunctional_functionalToPoly φ]
    have hmap : Submodule.map polyToFunctional (Submodule.span ℂ (Set.range (skewForm (projGrad T)))) =
        Submodule.span ℂ (Set.range (fun e : OrderedPair n => polyToFunctional (skewForm (projGrad T) e))) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]
    exact Submodule.mem_map_of_mem hpf
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro M hM
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hM
    rintro _ ⟨x, _, hskew, rfl⟩
    have hhom : BlockHomogeneous (skewForm (projGrad T) e) (fun _ => 2) :=
      blockHomogeneous_skewForm (by omega) (projGrad T) (pkg.proj_section T) e
    rw [← functionalToPoly_eval_outer, functionalToPoly_polyToFunctional hhom]
    exact hskew e

/-- Under `SimpleCharts (projGrad T)` and `LinearIndependent ℂ (skewForm (projGrad T))`,
`finrank (projSpan T) = s - c` (and `c ≤ s`). -/
private theorem finrank_projSpan (pkg : Stage12Package)
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i : Fin k, 2 ≤ n i) {q : ℕ}
    (T : Tensor (Fin.snoc n q))
    (hsimple : SimpleCharts (projGrad T))
    (hind : LinearIndependent ℂ (skewForm (projGrad T))) :
    Module.finrank ℂ (projSpan T) + Fintype.card (OrderedPair n) =
      ∏ i : Fin k, (n i * (n i + 1) / 2) := by
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (projSpan T)
  rw [finrank_symSeg n] at hann
  rw [dualAnnihilator_projSpan_eq pkg hn T hsimple] at hann
  have hind' : LinearIndependent ℂ (fun e : OrderedPair n => polyToFunctional (skewForm (projGrad T) e)) := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro c hc
    apply hind c
    have hsum : ∑ e : OrderedPair n, c e • skewForm (projGrad T) e =
        functionalToPoly (∑ e : OrderedPair n, c e • polyToFunctional (skewForm (projGrad T) e)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_smul, functionalToPoly_polyToFunctional
        (blockHomogeneous_skewForm (by omega) (projGrad T) (pkg.proj_section T) e)]
    rw [hsum, hc, map_zero]
  rw [finrank_span_eq_card hind'] at hann
  exact hann

/-- Key kernel inclusion: any `M ∈ ker (mapLA T)` automatically lies in `projSpan T`. -/
private theorem ker_mapLA_le_projSpan (pkg : Stage12Package)
    {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i : Fin k, 2 ≤ n i) {q : ℕ}
    (T : Tensor (Fin.snoc n q)) (hsimple : SimpleCharts (projGrad T))
    {M : SymSeg n} (hM : mapLA T M = 0) :
    M ∈ projSpan T := by
  apply mem_submodule_of_forall_dual (projSpan T) M
  intro φ hφ
  have hφ_mem : φ ∈ (projSpan T).dualAnnihilator := (Submodule.mem_dualAnnihilator φ).mpr hφ
  rw [dualAnnihilator_projSpan_eq pkg hn T hsimple] at hφ_mem
  have hrow (r : Fin q) (K : Index n) : ∑ I : Index n, T (snocIndex I r) * M.1 K I = 0 := by
    have h0 := congrFun hM (snocIndex K r)
    rw [mapLA_snocIndex, Pi.zero_apply] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro I _
    rw [symSeg_symm M K I]
  have hgen (e : OrderedPair n) : polyToFunctional (skewForm (projGrad T) e) M = 0 := by
    obtain ⟨i, ⟨⟨a, b⟩, _⟩⟩ := e
    have hterm (u v : Fin (n i)) :
        polyToFunctional (X ⟨i, v⟩ * projGrad T ⟨i, u⟩) M = 0 := by
      unfold projGrad partialFlattenPoly flattenPoly
      rw [Finset.mul_sum, map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro r _
      rw [Finset.sum_mul, Finset.mul_sum, map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro I₁ _
      by_cases hI₁ : I₁ i = u
      · rw [if_pos hI₁, Finset.mul_sum, Finset.mul_sum, map_sum, LinearMap.sum_apply]
        have heq : (∑ I₂ : Index n,
            polyToFunctional (X ⟨i, v⟩ * (C (T (snocIndex I₁ r)) *
              (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
              (C (T (snocIndex I₂ r)) * ∏ j : Fin k, X ⟨j, I₂ j⟩))) M) =
            T (snocIndex I₁ r) * ∑ I₂ : Index n, T (snocIndex I₂ r) * M.1 (update I₁ i v) I₂ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro I₂ _
          have hmul : (X ⟨i, v⟩ : MvPolynomial (TupleCoord n) ℂ) *
              (C (T (snocIndex I₁ r)) * (∏ j ∈ Finset.univ.erase i, X ⟨j, I₁ j⟩) *
                (C (T (snocIndex I₂ r)) * ∏ j : Fin k, X ⟨j, I₂ j⟩)) =
              (T (snocIndex I₁ r) * T (snocIndex I₂ r)) •
                (monomial (indexMonom (update I₁ i v)) 1 * monomial (indexMonom I₂) 1) := by
            rw [← mul_prod_erase_X I₁ i v, prod_X_eq_monomial, smul_eq_C_mul, map_mul]; ring
          rw [hmul, map_smul, LinearMap.smul_apply, polyToFunctional_monomial_prod, smul_eq_mul]
          ring
        rw [heq, hrow r (update I₁ i v), mul_zero]
      · rw [if_neg hI₁, zero_mul, mul_zero, map_zero, LinearMap.zero_apply]
    unfold skewForm
    rw [map_sub, LinearMap.sub_apply, hterm a b, hterm b a, sub_self]
  refine Submodule.span_induction ?_ rfl
    (fun _ _ _ _ h1 h2 => by simp [h1, h2])
    (fun c _ _ h1 => by simp [h1]) hφ_mem
  rintro _ ⟨e, rfl⟩
  exact hgen e

/-! #### 3.3 Combinatorial inequalities (`b < D` and `bD - C(b, 2) < s` for `k ≥ 3, n i ≥ 2`) -/

private theorem twoE_recurrence (a b D s : ℤ) :
    2 * (a + 1) * (a + 2) * s - 4 * (b + a) * (D * (a + 1)) + 2 * (b + a) * (b + a - 1) =
      (a + 1) * (a + 2) * (2 * s - 2 * b * D + b * (b - 1)) +
        (b - 2) * (4 * a * (D - b) + a * (a - 1) * (2 * D - b - 1)) := by
  ring

private theorem comb_bounds_aux : ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 2 ≤ n i) →
    (1 ≤ k → 2 ≤ 1 + ∑ i : Fin k, (n i - 1) ∧ 1 + ∑ i : Fin k, (n i - 1) ≤ ∏ i : Fin k, n i ∧
      (0 : ℤ) ≤ 2 * ((∏ i : Fin k, (n i * (n i + 1) / 2) : ℕ) : ℤ) -
        2 * ((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) * ((∏ i : Fin k, n i : ℕ) : ℤ) +
        ((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) * (((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) - 1)) ∧
    (2 ≤ k → 3 ≤ 1 + ∑ i : Fin k, (n i - 1) ∧ 1 + ∑ i : Fin k, (n i - 1) < ∏ i : Fin k, n i) ∧
    (3 ≤ k →
      (0 : ℤ) < 2 * ((∏ i : Fin k, (n i * (n i + 1) / 2) : ℕ) : ℤ) -
        2 * ((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) * ((∏ i : Fin k, n i : ℕ) : ℤ) +
        ((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) * (((1 + ∑ i : Fin k, (n i - 1) : ℕ) : ℤ) - 1)) := by
  intro k
  induction k with
  | zero => intro _ _; exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
  | succ k ih =>
    intro n hn
    cases k with
    | zero =>
      have hn0 : 2 ≤ n 0 := hn 0
      have hdiv : 2 * (n 0 * (n 0 + 1) / 2) = n 0 * (n 0 + 1) := by
        apply Nat.mul_div_cancel'
        rcases Nat.even_or_odd (n 0) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (t + t + 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
      have hsum1 : ∑ i : Fin 1, (n i - 1) = n 0 - 1 := Fin.sum_univ_one _
      have hprod1 : ∏ i : Fin 1, n i = n 0 := Fin.prod_univ_one _
      have hprod2 : ∏ i : Fin 1, (n i * (n i + 1) / 2) = n 0 * (n 0 + 1) / 2 := Fin.prod_univ_one _
      rw [hsum1, hprod1, hprod2]
      have h1 : 1 + (n 0 - 1) = n 0 := by omega
      rw [h1]
      refine ⟨hn0, le_refl _, ?_⟩
      have hdivZ : (2 : ℤ) * ((n 0 * (n 0 + 1) / 2 : ℕ) : ℤ) = (n 0 : ℤ) * ((n 0 : ℤ) + 1) := by
        exact_mod_cast hdiv
      linarith [hdivZ, show (n 0 : ℤ) * ((n 0 : ℤ) + 1) - 2 * (n 0 : ℤ) * (n 0 : ℤ) +
        (n 0 : ℤ) * ((n 0 : ℤ) - 1) = 0 by ring]
    | succ k' =>
      let n' : Fin (k' + 1) → ℕ := fun i => n i.castSucc
      have hn' : ∀ i, 2 ≤ n' i := fun i => hn i.castSucc
      obtain ⟨ih1, ih2, _⟩ := ih n' hn'
      obtain ⟨hb2, hbD, hE0⟩ := ih1 (Nat.succ_pos k')
      set bN : ℕ := 1 + ∑ i : Fin (k' + 1), (n' i - 1)
      set DN : ℕ := ∏ i : Fin (k' + 1), n' i
      set sN : ℕ := ∏ i : Fin (k' + 1), (n' i * (n' i + 1) / 2)
      let m := n (Fin.last (k' + 1))
      have hm : 2 ≤ m := hn (Fin.last (k' + 1))
      let a : ℕ := m - 1
      have ha : 1 ≤ a := by omega
      have hma : m = a + 1 := by omega
      have hb_step : 1 + ∑ i : Fin (k' + 2), (n i - 1) = bN + a := by
        rw [Fin.sum_univ_castSucc]; dsimp only [bN, n', a, m]; omega
      have hD_step : (∏ i : Fin (k' + 2), n i) = DN * (a + 1) := by
        rw [Fin.prod_univ_castSucc, ← hma]
      have hs_step : (∏ i : Fin (k' + 2), (n i * (n i + 1) / 2)) = sN * (m * (m + 1) / 2) := by
        rw [Fin.prod_univ_castSucc]
      have hdivm : 2 * (m * (m + 1) / 2) = (a + 1) * (a + 2) := by
        have hev : 2 ∣ m * (m + 1) := by
          rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (t + t + 1), by rw [ht]; ring⟩
          · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
        rw [Nat.mul_div_cancel' hev, hma]
      have hb3 : 3 ≤ bN + a := by omega
      have hD_gt_b : bN + a < DN * (a + 1) := by
        have hD2 : 2 ≤ DN := le_trans hb2 hbD
        have hmul : a * 2 ≤ a * DN := Nat.mul_le_mul_left a hD2
        nlinarith
      have hrec : 2 * (2 * ((sN * (m * (m + 1) / 2) : ℕ) : ℤ) -
            2 * ((bN + a : ℕ) : ℤ) * ((DN * (a + 1) : ℕ) : ℤ) +
            ((bN + a : ℕ) : ℤ) * (((bN + a : ℕ) : ℤ) - 1)) =
          ((a : ℤ) + 1) * ((a : ℤ) + 2) *
            (2 * (sN : ℤ) - 2 * (bN : ℤ) * (DN : ℤ) + (bN : ℤ) * ((bN : ℤ) - 1)) +
          ((bN : ℤ) - 2) * (4 * (a : ℤ) * ((DN : ℤ) - (bN : ℤ)) +
            (a : ℤ) * ((a : ℤ) - 1) * (2 * (DN : ℤ) - (bN : ℤ) - 1)) := by
        have hdivmZ : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) := by
          exact_mod_cast hdivm
        have h4s : 4 * (sN : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) =
            2 * ((a : ℤ) + 1) * ((a : ℤ) + 2) * (sN : ℤ) := by
          calc 4 * (sN : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ)
              = 2 * (sN : ℤ) * (2 * ((m * (m + 1) / 2 : ℕ) : ℤ)) := by ring
            _ = 2 * (sN : ℤ) * (((a : ℤ) + 1) * ((a : ℤ) + 2)) := by rw [hdivmZ]
            _ = 2 * ((a : ℤ) + 1) * ((a : ℤ) + 2) * (sN : ℤ) := by ring
        have hc1 : ((sN * (m * (m + 1) / 2) : ℕ) : ℤ) = (sN : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) :=
          Nat.cast_mul _ _
        have hc2 : ((bN + a : ℕ) : ℤ) = (bN : ℤ) + (a : ℤ) := Nat.cast_add _ _
        have hc3 : ((DN * (a + 1) : ℕ) : ℤ) = (DN : ℤ) * ((a : ℤ) + 1) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hc1, hc2, hc3]
        have hcore := twoE_recurrence (a : ℤ) (bN : ℤ) (DN : ℤ) (sN : ℤ)
        linarith
      have hE_nonneg : (0 : ℤ) ≤ 2 * ((sN * (m * (m + 1) / 2) : ℕ) : ℤ) -
          2 * ((bN + a : ℕ) : ℤ) * ((DN * (a + 1) : ℕ) : ℤ) +
          ((bN + a : ℕ) : ℤ) * (((bN + a : ℕ) : ℤ) - 1) := by
        have h1 : (0 : ℤ) ≤ ((a : ℤ) + 1) * ((a : ℤ) + 2) *
            (2 * (sN : ℤ) - 2 * (bN : ℤ) * (DN : ℤ) + (bN : ℤ) * ((bN : ℤ) - 1)) :=
          mul_nonneg (by positivity) hE0
        have h2 : (0 : ℤ) ≤ ((bN : ℤ) - 2) * (4 * (a : ℤ) * ((DN : ℤ) - (bN : ℤ)) +
            (a : ℤ) * ((a : ℤ) - 1) * (2 * (DN : ℤ) - (bN : ℤ) - 1)) := by
          apply mul_nonneg (by omega)
          have hDb : (0 : ℤ) ≤ (DN : ℤ) - (bN : ℤ) := by omega
          have h2Db : (0 : ℤ) ≤ 2 * (DN : ℤ) - (bN : ℤ) - 1 := by omega
          have ha1 : (0 : ℤ) ≤ (a : ℤ) - 1 := by omega
          have ha0 : (0 : ℤ) ≤ (a : ℤ) := by omega
          exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hDb)
            (mul_nonneg (mul_nonneg ha0 ha1) h2Db)
        linarith
      rw [hb_step, hD_step, hs_step]
      refine ⟨fun _ => ⟨by omega, le_of_lt hD_gt_b, hE_nonneg⟩,
        fun _ => ⟨hb3, hD_gt_b⟩, fun hk3 => ?_⟩
      obtain ⟨hb3', hDb'⟩ := ih2 (by omega)
      have h1 : (0 : ℤ) ≤ ((a : ℤ) + 1) * ((a : ℤ) + 2) *
          (2 * (sN : ℤ) - 2 * (bN : ℤ) * (DN : ℤ) + (bN : ℤ) * ((bN : ℤ) - 1)) :=
        mul_nonneg (by positivity) hE0
      have h2 : (0 : ℤ) < ((bN : ℤ) - 2) * (4 * (a : ℤ) * ((DN : ℤ) - (bN : ℤ)) +
          (a : ℤ) * ((a : ℤ) - 1) * (2 * (DN : ℤ) - (bN : ℤ) - 1)) := by
        apply mul_pos (by omega)
        have hDb : (1 : ℤ) ≤ (DN : ℤ) - (bN : ℤ) := by omega
        have h2Db : (0 : ℤ) ≤ 2 * (DN : ℤ) - (bN : ℤ) - 1 := by omega
        have ha1 : (0 : ℤ) ≤ (a : ℤ) - 1 := by omega
        have haZ : (1 : ℤ) ≤ (a : ℤ) := by omega
        have ht1 : (0 : ℤ) < 4 * (a : ℤ) * ((DN : ℤ) - (bN : ℤ)) := by nlinarith
        have ht2 : (0 : ℤ) ≤ (a : ℤ) * ((a : ℤ) - 1) * (2 * (DN : ℤ) - (bN : ℤ) - 1) :=
          mul_nonneg (mul_nonneg (by omega) ha1) h2Db
        linarith
      linarith

private theorem boundary_lt_prod {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) :
    1 + ∑ i : Fin k, (n i - 1) < ∏ i : Fin k, n i :=
  ((comb_bounds_aux k n hn).2.1 hk).2

private theorem excess_pos {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i) :
    (1 + ∑ i : Fin k, (n i - 1)) * (∏ i : Fin k, n i) -
      (1 + ∑ i : Fin k, (n i - 1)) * ((1 + ∑ i : Fin k, (n i - 1)) - 1) / 2 <
      ∏ i : Fin k, (n i * (n i + 1) / 2) := by
  have hpos := (comb_bounds_aux k n hn).2.2 hk
  set b := 1 + ∑ i : Fin k, (n i - 1)
  set D := ∏ i : Fin k, n i
  set s := ∏ i : Fin k, (n i * (n i + 1) / 2)
  have hbD : b < D := boundary_lt_prod (by omega) n hn
  have hdiv : 2 * (b * (b - 1) / 2) = b * (b - 1) := by
    apply Nat.mul_div_cancel'
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd b' with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  have hle : b * (b - 1) / 2 ≤ b * D := by
    have h1 : b - 1 ≤ D := by omega
    have h2 : b * (b - 1) ≤ b * D := Nat.mul_le_mul_left b h1
    omega
  have hb1 : 1 ≤ b := by omega
  have h2Z : (2 : ℤ) * ((b * (b - 1) / 2 : ℕ) : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
    have hEq : ((2 * (b * (b - 1) / 2) : ℕ) : ℤ) = ((b * (b - 1) : ℕ) : ℤ) := by exact_mod_cast hdiv
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb1] at hEq
    simpa using hEq
  have hZ : ((b * D - b * (b - 1) / 2 : ℕ) : ℤ) < (s : ℤ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul]
    linarith
  exact_mod_cast hZ

/-! #### 3.4 Upper bound: `q ≥ D - 1` gives generic injectivity of `mapLA T` -/

/-- For `k ≥ 2`, `n i ≥ 2`, `q ≥ D - 1`, `mapLA T : SymSeg n → Tensor (Fin.snoc n q)` is generically injective. -/
private theorem generic_mapLA_injective {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i : Fin k, 2 ≤ n i) (q : ℕ) (hq : (∏ i : Fin k, n i) - 1 ≤ q) :
    HoldsGenerically (fun T : Tensor (Fin.snoc n q) => Function.Injective (mapLA T)) := by
  classical
  let p₀ : Index n := fun i => ⟨0, by have := hn i; omega⟩
  let p₁ : Index n := fun i => ⟨1, by have := hn i; omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hpne : p₀ ≠ p₁ := by
    intro h; have := congrArg Fin.val (congrFun h i₀); simp [p₀, p₁] at this
  let Rest := {I : Index n // I ≠ p₀ ∧ I ≠ p₁}
  have hcard_idx : Fintype.card (Index n) = ∏ i : Fin k, n i := by
    rw [Fintype.card_pi]; simp
  have hcard_opt : Fintype.card (Option Rest) ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_option, Fintype.card_subtype, Fintype.card_fin]
    have hfilt : (Finset.univ.filter (fun I : Index n => I ≠ p₀ ∧ I ≠ p₁)) =
        (Finset.univ.erase p₀).erase p₁ := by
      ext I; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_idx]
    have hD2 : 2 ≤ ∏ i : Fin k, n i := by
      have := boundary_lt_prod hk n hn; omega
    omega
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le hcard_opt
  let T₀ : Tensor (Fin.snoc n q) := fun J =>
    let Ir := (snocIndexEquiv n q).symm J
    if h : ∃ x : Option Rest, row x = Ir.2 then
      match h.choose with
      | none => (if Ir.1 = p₀ then 1 else 0) - (if Ir.1 = p₁ then 1 else 0)
      | some ⟨I₀, _⟩ => if Ir.1 = I₀ then 1 else 0
    else 0
  have hT₀_real (J : Index (snocN n q)) : star (T₀ J) = T₀ J := by
    dsimp only [T₀]
    by_cases h : ∃ x : Option Rest, row x = ((snocIndexEquiv n q).symm J).2
    · rw [dif_pos h]
      rcases h.choose with _ | ⟨I₀, _⟩
      · dsimp only; split_ifs <;> simp
      · dsimp only; split_ifs <;> simp
    · rw [dif_neg h]; simp
  have hT₀_none (I : Index n) :
      T₀ (snocIndex I (row none)) = (if I = p₀ then 1 else 0) - (if I = p₁ then 1 else 0) := by
    change T₀ (snocIndexEquiv n q (I, row none)) = _
    simp only [T₀, Equiv.symm_apply_apply]
    rw [dif_pos ⟨none, rfl⟩]
    have hc : (Exists.choose (⟨none, rfl⟩ : ∃ x : Option Rest, row x = row none)) = none :=
      row.injective (Exists.choose_spec (⟨none, rfl⟩ : ∃ x : Option Rest, row x = row none))
    rw [hc]
  have hT₀_some (x : Rest) (I : Index n) :
      T₀ (snocIndex I (row (some x))) = if I = x.1 then 1 else 0 := by
    change T₀ (snocIndexEquiv n q (I, row (some x))) = _
    simp only [T₀, Equiv.symm_apply_apply]
    rw [dif_pos ⟨some x, rfl⟩]
    have hc : (Exists.choose (⟨some x, rfl⟩ : ∃ y : Option Rest, row y = row (some x))) = some x :=
      row.injective (Exists.choose_spec (⟨some x, rfl⟩ : ∃ y : Option Rest, row y = row (some x)))
    rw [hc]
  have hT₀_inj : Function.Injective (mapLA T₀) := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    have hrest : ∀ I : Index n, I ≠ p₀ → I ≠ p₁ → ∀ K : Index n, M.1 I K = 0 := by
      intro I h0 h1 K
      have hz := congrFun hM (snocIndex K (row (some ⟨I, h0, h1⟩)))
      rw [mapLA_snocIndex, Pi.zero_apply] at hz
      simp_rw [hT₀_some ⟨I, h0, h1⟩] at hz
      simpa using hz
    have hrest_col : ∀ K : Index n, K ≠ p₀ → K ≠ p₁ → ∀ I : Index n, M.1 I K = 0 := by
      intro K h0 h1 I
      rw [symSeg_symm M K I]
      exact hrest K h0 h1 I
    have hdiff (K : Index n) : M.1 p₀ K = M.1 p₁ K := by
      have hz := congrFun hM (snocIndex K (row none))
      rw [mapLA_snocIndex, Pi.zero_apply] at hz
      simp_rw [hT₀_none, sub_mul, Finset.sum_sub_distrib] at hz
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hz
      exact sub_eq_zero.mp hz
    have hp01 : M.1 p₀ p₁ = 0 := by
      rw [← M.2 i₀ p₀ p₁]
      apply hrest
      · intro h
        have := congrArg Fin.val (congrFun h i₀)
        simp [p₀, p₁] at this
      · intro h
        have hi01 : i₁ ≠ i₀ := by intro heq; have := congrArg Fin.val heq; simp [i₀, i₁] at this
        have := congrArg Fin.val (congrFun h i₁)
        simp [update_of_ne hi01, p₀, p₁] at this
    have hp00 : M.1 p₀ p₀ = 0 := by
      rw [hdiff p₀, symSeg_symm M p₀ p₁, hp01]
    have hp10 : M.1 p₁ p₀ = 0 := by
      rw [symSeg_symm M p₀ p₁, hp01]
    have hp11 : M.1 p₁ p₁ = 0 := by
      rw [← hdiff p₁, hp01]
    apply Subtype.ext; ext I K
    by_cases hI0 : I = p₀
    · subst hI0
      by_cases hK0 : K = p₀
      · subst hK0; exact hp00
      · by_cases hK1 : K = p₁
        · subst hK1; exact hp01
        · exact hrest_col K hK0 hK1 p₀
    · by_cases hI1 : I = p₁
      · subst hI1
        by_cases hK0 : K = p₀
        · subst hK0; exact hp10
        · by_cases hK1 : K = p₁
          · subst hK1; exact hp11
          · exact hrest_col K hK0 hK1 p₁
      · exact hrest I hI0 hI1 K
  -- Build polynomial matrix `matL : Matrix (Index (snocN n q)) (UnordPair n) (MvPolynomial ... ℂ)`
  let matL : Matrix (Index (snocN n q)) (UnordPair n) (MvPolynomial (Index (snocN n q)) ℂ) :=
    Matrix.of fun J u =>
      let Kr := (snocIndexEquiv n q).symm J
      ∑ I : Index n, if canonPair I Kr.1 = u then X (snocIndex I Kr.2) else 0
  have hmatL_eval (T : Tensor (Fin.snoc n q)) (J : Index (snocN n q)) (u : UnordPair n) :
      eval T (matL J u) = mapLA T (basisSym u) J := by
    simp only [matL, Matrix.of_apply, map_sum, mapLA, LinearMap.coe_mk, AddHom.coe_mk,
      basisSym, symSegEquiv]
    apply Finset.sum_congr rfl
    intro I _
    by_cases h : canonPair I ((snocIndexEquiv n q).symm J).1 = u
    · simp [h, Pi.single_eq_same]
    · simp [h]
  have hmatL_mulVec (T : Tensor (Fin.snoc n q)) (v : UnordPair n → ℂ) :
      (matL.map (eval T)) *ᵥ v = mapLA T ((symSegEquiv n).symm v) := by
    have hv : (symSegEquiv n).symm v = ∑ u : UnordPair n, v u • basisSym u := by
      apply (symSegEquiv n).injective
      simp only [LinearEquiv.apply_symm_apply, map_sum, map_smul, basisSym]
      funext u; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    funext J
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hmatL_eval, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro u _; ring
  let Gpoly : Matrix (UnordPair n) (UnordPair n) (MvPolynomial (Index (snocN n q)) ℂ) :=
    matLᵀ * matL
  have hG_eval (T : Tensor (Fin.snoc n q)) :
      Gpoly.map (eval T) = (matL.map (eval T))ᵀ * (matL.map (eval T)) := by
    ext u v
    simp only [Gpoly, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]
  have hw : (Gpoly.map (eval T₀)).det ≠ 0 := by
    rw [hG_eval T₀]
    by_contra h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w := (matL.map (eval T₀)) *ᵥ v
    have hreal (J : Index (snocN n q)) (u : UnordPair n) :
        star (matL.map (eval T₀) J u) = matL.map (eval T₀) J u := by
      simp only [Matrix.map_apply, hmatL_eval, mapLA, LinearMap.coe_mk, AddHom.coe_mk,
        basisSym, symSegEquiv, star_sum, star_mul']
      apply Finset.sum_congr rfl
      intro I _
      rw [hT₀_real, mul_comm]
      by_cases h : canonPair I ((snocIndexEquiv n q).symm J).1 = u
      · simp [h, Pi.single_eq_same]
      · simp [h]
    have hdot : (star v) ⬝ᵥ (((matL.map (eval T₀))ᵀ * (matL.map (eval T₀))) *ᵥ v) = 0 := by
      rw [hv_ker, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
    have hstarw : (matL.map (eval T₀)) *ᵥ (star v) = star w := by
      funext J
      simp only [w, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
      apply Finset.sum_congr rfl
      intro u _
      rw [hreal J u, mul_comm]
    rw [hstarw] at hdot
    have hsum0 : ∑ J : Index (snocN n q), Complex.normSq (w J) = 0 := by
      have hre := congrArg Complex.re hdot
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      apply Finset.sum_congr rfl
      intro J _
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
      norm_cast
    have hw0 : w = 0 := by
      funext J
      have hnn : ∀ J ∈ Finset.univ, 0 ≤ Complex.normSq (w J) := fun J _ => Complex.normSq_nonneg _
      have hJ := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 J (Finset.mem_univ J)
      exact Complex.normSq_eq_zero.mp hJ
    have hM0 : mapLA T₀ ((symSegEquiv n).symm v) = 0 := by
      rw [← hmatL_mulVec]; exact hw0
    have hv0 : (symSegEquiv n).symm v = 0 := hT₀_inj (hM0.trans (map_zero _).symm)
    exact hv_ne (by simpa using congrArg (symSegEquiv n) hv0)
  refine (generic_det_of_witness Gpoly T₀ hw).mono ?_
  intro T hdet
  rw [hG_eval T] at hdet
  rw [injective_iff_map_eq_zero]
  intro M hM
  let v := symSegEquiv n M
  have hmv : (matL.map (eval T)) *ᵥ v = 0 := by
    rw [hmatL_mulVec, LinearEquiv.symm_apply_apply]; exact hM
  have hgv : ((matL.map (eval T))ᵀ * (matL.map (eval T))) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hgv
  exact (symSegEquiv n).injective (by simpa [v] using hv0)

/-! #### 3.5 Lower bound at `q = b`: surjective skew map `R_A` and `finrank (singularSpan T) < s - c` -/

private theorem generic_right_inverse_boundary
    {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i : Fin k, 2 ≤ n i) :
    let b := 1 + ∑ i : Fin k, (n i - 1)
    HoldsGenerically (fun T : Tensor (Fin.snoc n b) =>
      ∃ C : Matrix (Index n) (Fin b) ℂ,
        ∀ r s : Fin b, ∑ I : Index n, T (snocIndex I r) * C I s = if r = s then 1 else 0) := by
  classical
  intro b
  have hbD : b < ∏ i : Fin k, n i := boundary_lt_prod hk n hn
  have hcard : Fintype.card (Fin b) ≤ Fintype.card (Index n) := by
    rw [Fintype.card_fin, Fintype.card_pi]; simp; exact le_of_lt hbD
  obtain ⟨col⟩ := Function.Embedding.nonempty_of_card_le hcard
  let subMat : Matrix (Fin b) (Fin b) (MvPolynomial (Index (snocN n b)) ℂ) :=
    Matrix.of fun r s => X (snocIndex (col s) r)
  let T₀ : Tensor (Fin.snoc n b) := fun J =>
    let Ir := (snocIndexEquiv n b).symm J
    if Ir.1 = col Ir.2 then 1 else 0
  have hw : (subMat.map (eval T₀)).det ≠ 0 := by
    have h1 : subMat.map (eval T₀) = 1 := by
      ext r s
      simp only [subMat, Matrix.map_apply, Matrix.of_apply, eval_X, Matrix.one_apply]
      change T₀ (snocIndexEquiv n b (col s, r)) = _
      simp only [T₀, Equiv.symm_apply_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : col s ≠ col r := fun h => hrs (col.injective h).symm
        simp [hrs, hne]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  refine (generic_det_of_witness subMat T₀ hw).mono ?_
  intro T hdet
  let A := subMat.map (eval T)
  let B := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨Matrix.of fun I s => if h : ∃ t : Fin b, col t = I then B h.choose s else 0, ?_⟩
  intro r s
  have hsub : (∑ I : Index n, T (snocIndex I r) *
      (if h : ∃ t : Fin b, col t = I then B h.choose s else 0)) =
      ∑ I ∈ Finset.univ.image col, T (snocIndex I r) *
        (if h : ∃ t : Fin b, col t = I then B h.choose s else 0) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro I _ hni
    rw [dif_neg]
    · simp
    · rintro ⟨t, rfl⟩; exact hni (Finset.mem_image_of_mem col (Finset.mem_univ t))
  simp only [Matrix.of_apply]
  rw [hsub, Finset.sum_image (fun t₁ _ t₂ _ h => col.injective h)]
  have hsum : (∑ t : Fin b, T (snocIndex (col t) r) *
      (if h : ∃ u : Fin b, col u = col t then B h.choose s else 0)) = (A * B) r s := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [dif_pos ⟨t, rfl⟩]
    have ht : (Exists.choose (⟨t, rfl⟩ : ∃ u : Fin b, col u = col t)) = t :=
      col.injective (Exists.choose_spec (⟨t, rfl⟩ : ∃ u : Fin b, col u = col t))
    rw [ht]
    simp [A, subMat]
  rw [hsum, hAB, Matrix.one_apply]

private theorem finrank_map_lt_of_ker_ne_zero {V W : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (P : Submodule ℂ V) {v : V} (hvP : v ∈ P) (hvf : f v = 0) (hv0 : v ≠ 0) :
    Module.finrank ℂ (Submodule.map f P) < Module.finrank ℂ P := by
  let fP : P →ₗ[ℂ] W := f.comp P.subtype
  let w : LinearMap.ker fP := ⟨⟨v, hvP⟩, hvf⟩
  have hw : w ≠ 0 := fun h0 => hv0 (congrArg (fun x : LinearMap.ker fP => x.1.1) h0)
  let φ : ℂ →ₗ[ℂ] LinearMap.ker fP := LinearMap.toSpanSingleton ℂ (LinearMap.ker fP) w
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact (smul_eq_zero.mp hc).resolve_right hw
  have h1 : 1 ≤ Module.finrank ℂ (LinearMap.ker fP) := by
    simpa using LinearMap.finrank_le_finrank_of_injective hφ
  have hrn := LinearMap.finrank_range_add_finrank_ker fP
  have hrange : LinearMap.range fP = Submodule.map f P := by
    ext u; simp [fP, LinearMap.mem_range, Submodule.mem_map]
  rw [hrange] at hrn
  omega

private theorem exists_nonzero_ker_mapLA_boundary
    {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) (hn : ∀ i : Fin k, 2 ≤ n i)
    {b : ℕ} (hb : b = 1 + ∑ i : Fin k, (n i - 1))
    (T : Tensor (Fin.snoc n b))
    (C : Matrix (Index n) (Fin b) ℂ)
    (hC : ∀ r s : Fin b, ∑ I : Index n, T (snocIndex I r) * C I s = if r = s then 1 else 0) :
    ∃ M : SymSeg n, mapLA T M = 0 ∧ M ≠ 0 := by
  classical
  let SkewB := {p : Fin b × Fin b // p.1 < p.2}
  let RA : Tensor (Fin.snoc n b) →ₗ[ℂ] (SkewB → ℂ) :=
    { toFun := fun Y p =>
        ∑ I : Index n, (Y (snocIndex I p.1.1) * T (snocIndex I p.1.2) -
          T (snocIndex I p.1.1) * Y (snocIndex I p.1.2))
      map_add' := fun Y₁ Y₂ => by
        funext p; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro I _; ring
      map_smul' := fun c Y => by
        funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro I _; ring }
  have hRA_surj : Function.Surjective RA := by
    intro w
    let K : Fin b → Fin b → ℂ := fun r s =>
      if h : r < s then w ⟨(r, s), h⟩ else if h' : s < r then - w ⟨(s, r), h'⟩ else 0
    have hK_skew (r s : Fin b) : K s r = - K r s := by
      dsimp only [K]
      rcases lt_trichotomy r s with hrs | rfl | hsr
      · rw [dif_pos hrs, dif_neg (not_lt_of_gt hrs), dif_pos hrs]
      · simp
      · rw [dif_pos hsr, dif_neg (not_lt_of_gt hsr), dif_pos hsr, neg_neg]
    let Y : Tensor (Fin.snoc n b) := fun J =>
      let Ir := (snocIndexEquiv n b).symm J
      (2 : ℂ)⁻¹ * ∑ t : Fin b, K Ir.2 t * C Ir.1 t
    refine ⟨Y, ?_⟩
    funext ⟨⟨r, s⟩, hrs⟩
    have hprod (u v : Fin b) :
        ∑ I : Index n, Y (snocIndex I u) * T (snocIndex I v) = (2 : ℂ)⁻¹ * K u v := by
      have hY (I : Index n) : Y (snocIndex I u) = (2 : ℂ)⁻¹ * ∑ t : Fin b, K u t * C I t := by
        change Y (snocIndexEquiv n b (I, u)) = _; simp [Y]
      simp_rw [hY, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner (t : Fin b) :
          (∑ I : Index n, K u t * C I t * T (snocIndex I v)) = K u t * (if v = t then 1 else 0) := by
        rw [← hC v t, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro I _; ring
      simp_rw [hinner]
      rw [Finset.sum_eq_single v]
      · simp
      · intro t _ htv; rw [if_neg htv.symm, mul_zero]
      · simp
    change (∑ I : Index n, (Y (snocIndex I r) * T (snocIndex I s) -
      T (snocIndex I r) * Y (snocIndex I s))) = w ⟨(r, s), hrs⟩
    rw [Finset.sum_sub_distrib]
    have h2 : (∑ I : Index n, T (snocIndex I r) * Y (snocIndex I s)) =
        ∑ I : Index n, Y (snocIndex I s) * T (snocIndex I r) :=
      Finset.sum_congr rfl fun I _ => mul_comm _ _
    rw [h2, hprod r s, hprod s r, hK_skew r s]
    have hKrs : K r s = w ⟨(r, s), hrs⟩ := by simp [K, hrs]
    rw [hKrs]; ring
  have hrange_le : LinearMap.range (mapLA T) ≤ LinearMap.ker RA := by
    rintro _ ⟨M, rfl⟩
    rw [LinearMap.mem_ker]
    funext ⟨⟨r, s⟩, _⟩
    change (∑ I : Index n, (mapLA T M (snocIndex I r) * T (snocIndex I s) -
      T (snocIndex I r) * mapLA T M (snocIndex I s))) = 0
    simp_rw [mapLA_snocIndex, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    have heq : (∑ I : Index n, ∑ J : Index n, T (snocIndex J r) * M.1 J I * T (snocIndex I s)) =
        ∑ I : Index n, ∑ J : Index n, T (snocIndex I r) * (T (snocIndex J s) * M.1 J I) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro J _
      apply Finset.sum_congr rfl; intro I _
      rw [symSeg_symm M I J]; ring
    rw [heq, sub_self]
  have hrn_RA := LinearMap.finrank_range_add_finrank_ker RA
  rw [LinearMap.range_eq_top.mpr hRA_surj, finrank_top] at hrn_RA
  have hfin_skew : Module.finrank ℂ (SkewB → ℂ) = b * (b - 1) / 2 := by
    rw [Module.finrank_pi]; exact card_orderedPair_factor b
  have hfin_ten : Module.finrank ℂ (Tensor (Fin.snoc n b)) = b * ∏ i : Fin k, n i := by
    rw [Module.finrank_pi, ← Fintype.card_congr (snocIndexEquiv n b), Fintype.card_prod,
      Fintype.card_pi, Fintype.card_fin]
    simp [mul_comm]
  rw [hfin_skew, hfin_ten] at hrn_RA
  have hrank_LA : Module.finrank ℂ (LinearMap.range (mapLA T)) ≤ b * (∏ i : Fin k, n i) - b * (b - 1) / 2 := by
    have hle := Submodule.finrank_mono hrange_le
    omega
  have hrn_LA := LinearMap.finrank_range_add_finrank_ker (mapLA T)
  rw [finrank_symSeg n] at hrn_LA
  have hexcess := excess_pos hk n hn
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (mapLA T)) := by
    rw [← hb] at hexcess
    omega
  have hker_ne : LinearMap.ker (mapLA T) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hker_ne

/-- For `k ≥ 3`, `n i ≥ 2`, `b = 1 + ∑ (n i - 1)`, generic tensors in `Tensor (Fin.snoc n b)`
have `finrank (singularSpan T) < s - c`. -/
private theorem generic_finrank_lt_at_boundary (pkg : Stage12Package)
    {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) (hn : ∀ i : Fin k, 2 ≤ n i) :
    let b := 1 + ∑ i : Fin k, (n i - 1)
    HoldsGenerically (fun T : Tensor (Fin.snoc n b) =>
      Module.finrank ℂ (singularSpan T) <
        (∏ i : Fin k, (n i * (n i + 1) / 2)) - Fintype.card (OrderedPair n)) := by
  classical
  intro b
  have hn0 : ∀ i, 0 < n i := fun i => by have := hn i; omega
  refine (Generically.and (Generically.and (pkg.bp_free n hn0 b (le_refl b))
      (pkg.simple_proj n hn0 b (le_refl b)))
      (Generically.and (pkg.skew_indep n hn b (le_refl b))
        (generic_right_inverse_boundary (by omega) n hn))).mono ?_
  rintro T ⟨⟨hbp, hsimple⟩, ⟨hind, C, hC⟩⟩
  obtain ⟨M, hM_ker, hM_ne⟩ := exists_nonzero_ker_mapLA_boundary hk n hn rfl T C hC
  have hM_in_P : M ∈ projSpan T := ker_mapLA_le_projSpan pkg hn T hsimple hM_ker
  have hlt := finrank_map_lt_of_ker_ne_zero (mapLA T) (projSpan T) hM_in_P hM_ker hM_ne
  rw [← singularSpan_eq_map_projSpan pkg T hbp] at hlt
  have hP_dim := finrank_projSpan pkg hn T hsimple hind
  omega

/-! #### 3.6 Assembling Conjunct 1 (`SpanStabilizesBeyondBoundary`) -/

/-- **Conjunct 1:** For every `k ≥ 3` and `n i ≥ 2`, the first stabilization stage `m` satisfies
`1 + ∑ (n i - 1) < m < ∏ n i`. -/
theorem span_stabilizes_beyond_boundary (pkg : Stage12Package) :
    SpanStabilizesBeyondBoundary := by
  classical
  intro k hk n hn
  have hn0 : ∀ i, 0 < n i := fun i => by have := hn i; omega
  let b := 1 + ∑ i : Fin k, (n i - 1)
  let D := ∏ i : Fin k, n i
  let s := ∏ i : Fin k, (n i * (n i + 1) / 2)
  let c := Fintype.card (OrderedPair n)
  have hbD : b < D := boundary_lt_prod (by omega) n hn
  have hD_pos : 0 < D := by omega
  have hstab_high : ∀ q : ℕ, D - 1 ≤ q →
      HoldsGenerically (fun T : Tensor (Fin.snoc n q) => Module.finrank ℂ (singularSpan T) = s - c) := by
    intro q hq
    have hqb : b ≤ q := by omega
    refine (Generically.and (Generically.and (pkg.bp_free n hn0 q hqb) (pkg.simple_proj n hn0 q hqb))
      (Generically.and (pkg.skew_indep n hn q hqb) (generic_mapLA_injective (by omega) n hn q hq))).mono ?_
    rintro T ⟨⟨hbp, hsimple⟩, ⟨hind, hinj⟩⟩
    have hfin_eq : Module.finrank ℂ (singularSpan T) = Module.finrank ℂ (projSpan T) := by
      let fP : projSpan T →ₗ[ℂ] Tensor (Fin.snoc n q) := (mapLA T).comp (projSpan T).subtype
      have hfP_inj : Function.Injective fP := hinj.comp Subtype.val_injective
      have hrange : LinearMap.range fP = singularSpan T := by
        rw [singularSpan_eq_map_projSpan pkg T hbp]
        ext v; simp [fP, LinearMap.mem_range, Submodule.mem_map]
      rw [← hrange]
      exact (LinearEquiv.ofInjective fP hfP_inj).finrank_eq.symm
    rw [hfin_eq]
    have hP := finrank_projSpan pkg hn T hsimple hind
    omega
  have hex : ∃ q : ℕ, IsStabilizationStage n q := ⟨D - 1, s - c, hstab_high⟩
  let m := Nat.find hex
  have hm_stab : IsStabilizationStage n m := Nat.find_spec hex
  have hm_least : IsLeast {q | IsStabilizationStage n q} m :=
    ⟨hm_stab, fun q hq => Nat.find_min' hex hq⟩
  have hm_le : m ≤ D - 1 := Nat.find_min' hex ⟨s - c, hstab_high⟩
  have hm_lt_D : m < D := by omega
  have hb_lt_m : b < m := by
    by_contra hle
    push Not at hle
    obtain ⟨d, hd⟩ := hm_stab
    have hD_gen := Generically.and (hd D (le_of_lt hm_lt_D)) (hstab_high D (Nat.sub_le D 1))
    obtain ⟨T₁, h1, h2⟩ := hD_gen.exists_good
    have hd_eq : d = s - c := h1.symm.trans h2
    have hb_gen := Generically.and (hd b hle) (generic_finrank_lt_at_boundary pkg hk n hn)
    obtain ⟨T₂, h3, h4⟩ := hb_gen.exists_good
    rw [h3, hd_eq] at h4
    exact Nat.lt_irrefl (s - c) h4
  exact ⟨m, hm_least, hb_lt_m, hm_lt_D⟩

end Stabilization

end Arxiv220608606Stage3

private theorem oma_stage12Package : Arxiv220608606Stage3.Stage12Package :=
  { koszul_vanishing := fun hμ hd hbal G hG hsimple p hp hvan =>
      Arxiv220608606Stage1.unified_koszul_completeness_of_vanishing hμ hd hbal G hG hsimple p hp hvan
    unproj_section := fun T => Arxiv220608606Stage2.unprojGrad_section T
    unproj_eval := fun T x k a => Arxiv220608606Stage2.unprojGrad_eval T x k a
    proj_section := fun T => Arxiv220608606Stage2.projGrad_section T
    proj_eval := fun T x i a => Arxiv220608606Stage2.projGrad_eval T x i a
    contraction_last := fun T x y r => Arxiv220608606Stage2.contraction_last_eq_flattenMul T x y r
    bp_free := fun n hn q hq => Arxiv220608606Stage2.generic_basepoint_free n hn q hq
    simple_unproj := fun d => Arxiv220608606Stage2.generic_simpleCharts_unproj d
    simple_proj := fun n hn q hq => Arxiv220608606Stage2.generic_simpleCharts_proj n hn q hq
    skew_indep := fun n hn q hq => Arxiv220608606Stage2.generic_skew_independent n hn q hq }

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_08606.main :=
  ⟨Arxiv220608606Stage3.span_stabilizes_beyond_boundary oma_stage12Package,
   Arxiv220608606Stage3.generic_membership oma_stage12Package⟩
