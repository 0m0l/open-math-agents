import OMAStatements.S_mo_513088
namespace LP
open Matrix
open scoped MatrixGroups Classical
noncomputable section
variable {d : ℕ} {K : Type} [Field K] {i j : Fin d}

private def idx2 (h : i ≠ j) :
    (Fin 2 ⊕ ↥((Set.range (![i,j] : Fin 2 → Fin d))ᶜ : Set (Fin d))) ≃ Fin d :=
  (Equiv.sumCongr (Equiv.ofInjective (![i,j] : Fin 2 → Fin d) (by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h, h.symm])) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

variable {R S : Type} [CommRing R] [CommRing S]

private def bmat (h : i ≠ j) : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin d) (Fin d) R where
  toFun A := (fromBlocks A 0 0 1).submatrix (idx2 h).symm (idx2 h).symm
  map_one' := by rw [fromBlocks_one, submatrix_one_equiv]
  map_mul' A B := by
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp

def block (h : i ≠ j) : GL (Fin 2) R →* GL (Fin d) R :=
  Units.map (bmat h)

private lemma bmat_map (h : i ≠ j) (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (A : Matrix (Fin 2) (Fin 2) R) : (bmat h A).map f = bmat h (A.map f) := by
  simp only [bmat, MonoidHom.coe_mk, OneHom.coe_mk, ← submatrix_map, fromBlocks_map,
    Matrix.map_zero f h0, Matrix.map_one f h0 h1]

lemma block_map (h : i ≠ j) (f : R →+* S) (A : GL (Fin 2) R) :
    GeneralLinearGroup.map f (block h A) = block h (GeneralLinearGroup.map f A) :=
  Units.ext (bmat_map h f (map_zero f) (map_one f) A.val)

lemma block_pow (h : i ≠ j) (A : GL (Fin 2) K) (q : ℕ) (hq : 0 < q)
    (ha : ∀ i j, A.val i j ^ q = A.val i j) :
    ∀ i j, (block h A).val i j ^ q = (block h A).val i j := by
  have he : A.val.map (fun x => x ^ q) = A.val := Matrix.ext ha
  have hh := bmat_map h (fun x : K => x ^ q) (zero_pow hq.ne') (one_pow q) A.val
  rw [he] at hh
  exact fun a b => congrArg (fun M => M a b) hh

lemma block_unit (h : i ≠ j) (A : GL (Fin 2) K) (q : ℕ) (hq : 0 < q)
    (ha : (A.val.map (fun x => x^q))ᵀ * A.val = 1) :
    ((block h A).val.map (fun x => x^q))ᵀ * (block h A).val = 1 := by
  have ht (B : Matrix (Fin 2) (Fin 2) K) : (bmat h B)ᵀ = bmat h Bᵀ := by
    simp [bmat, fromBlocks_transpose]
  change ((bmat h A.val).map (fun x => x^q))ᵀ * bmat h A.val = 1
  rw [bmat_map h (fun x : K => x^q) (zero_pow hq.ne') (one_pow q), ht, ← map_mul, ha, map_one]

private lemma bmat_entry (h : i ≠ j) (A : Matrix (Fin 2) (Fin 2) K)
    (x y : Fin d) :
    bmat h A x y =
      if x = i then (if y = i then A 0 0 else if y = j then A 0 1 else 0)
      else if x = j then (if y = i then A 1 0 else if y = j then A 1 1 else 0)
      else if x = y then 1 else 0 := by
  let e := idx2 h
  have ei (u) : e u = i ↔ u = Sum.inl 0 := by
    change e u = e (Sum.inl 0) ↔ _
    exact e.injective.eq_iff
  have ej (u) : e u = j ↔ u = Sum.inl 1 := by
    change e u = e (Sum.inl 1) ↔ _
    exact e.injective.eq_iff
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  change (fromBlocks A 0 0 1) (e.symm (e u)) (e.symm (e v)) = _
  simp only [e.symm_apply_apply, ei, ej, e.injective.eq_iff]
  rcases u with u | u <;> rcases v with v | v
  · fin_cases u <;> fin_cases v <;> simp
  · fin_cases u <;> simp
  · simp
  · simp [Matrix.one_apply]

open Matrix.SpecialLinearGroup in
lemma generate [IsAlgClosed K] [Nontrivial (Fin d)] (H : Submonoid (PGL(d,K)))
    (hb : ∀ i j : Fin d, ∀ h : i ≠ j, ∀ A : SL(2,K),
      ProjGenLinGroup.mk (block h A.toGL) ∈ H) : H = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨p, rfl⟩ := (ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty
    (n := Fin d) (F := K)).symm.surjective g
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective p
  change ProjGenLinGroup.mk (toGL s) ∈ H
  refine diagonal_transvection_induction' (fun a => ProjGenLinGroup.mk (toGL a) ∈ H)
    s ?_ ?_ ?_
  · intro i j hij c hc
    have hm : toGL (diag2n hij c hc) = block hij (toGL (diag2 c hc)) := by
      apply Units.ext
      change (diag2n hij c hc).val = bmat hij (diag2 c hc).val
      ext x y
      rw [bmat_entry, diag2n_coe, diag2_def, diag2n_coe]
      simp [diagonal_apply]
      grind
    rw [hm]
    exact hb i j hij _
  · intro i j hij c
    have hm : toGL (SpecialLinearGroup.transvection hij c) =
        block hij (toGL (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 from zero_ne_one) c)) := by
      apply Units.ext
      change Matrix.transvection i j c = bmat hij (Matrix.transvection 0 1 c)
      ext x y
      rw [bmat_entry]
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
      grind
    rw [hm]
    exact hb i j hij _
  · intro a b ha hb'
    rw [map_mul, map_mul]
    exact H.mul_mem ha hb'
end
end LP
open Matrix
open scoped MatrixGroups

namespace LP
variable {K : Type} [Field K] [IsAlgClosed K]

-- The columns of C give a basis in which the Hermitian form becomes a multiple
-- of the alternating form. Hence every rational SL₂ matrix preserves it.
set_option maxHeartbeats 800000 in
lemma twist (p r : ℕ) [Fact p.Prime] [CharP K p] (hp : 3 < p) (hr : 0 < r) :
    ∃ C : GL (Fin 2) K, ∀ A : SL(2,K), (∀ i j, (A i j)^(p^r) = A i j) →
      let B := (C * A.toGL * C⁻¹).val
      (B.map (fun x => x^(p^r)))ᵀ * B = 1 := by
  let f := iterateFrobenius K p r
  have hq : 1 < p ^ r := one_lt_pow₀ (by omega) hr.ne'
  have h2 : (2 : K) ≠ 0 := by
    have h : (↑(2 : ℕ) : K) ≠ 0 := fun e =>
      (show ¬ p ∣ 2 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        ((CharP.cast_eq_zero_iff K p 2).mp e)
    simpa using h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < p^r + 1 by omega)
  rw [pow_succ] at hb
  change f b * b = -1 at hb
  have hb0 : b ≠ 0 := by intro e; simp [e] at hb
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < p^r - 1 by omega)
  have hc0 : c ≠ 0 := by intro e; rw [e, zero_pow (by omega)] at hc; simp at hc
  have hfc : f c = -c := by
    change c ^ (p^r) = -c
    calc
      _ = c ^ (p^r - 1 + 1) := by rw [Nat.sub_add_cancel hq.le]
      _ = -c := by rw [pow_succ, hc, neg_one_mul]
  let M : Matrix (Fin 2) (Fin 2) K := !![1, c; b, -(b*c)]
  have hM : M.det ≠ 0 := by
    have he : M.det = -(2*b*c) := by simp [M, det_fin_two]; ring
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hb0) hc0)
  let C := GeneralLinearGroup.mkOfDetNeZero M hM
  let J : Matrix (Fin 2) (Fin 2) K := !![0, 2*c; -(2*c), 0]
  have hg : (C.val.map f)ᵀ * C.val = J := by
    change (M.map f)ᵀ * M = J
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, J, Matrix.mul_apply, Fin.sum_univ_two, hfc]
    · linear_combination hb
    · linear_combination -c * hb
    · linear_combination c * hb
    · linear_combination -(c^2) * hb
  refine ⟨C, ?_⟩
  intro A hA
  have hfA : A.val.map f = A.val := by ext i j; exact hA i j
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [det_fin_two] using A.property
  have hs : A.valᵀ * J * A.val = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination 2*c * hdet
    · linear_combination -(2*c) * hdet
    · ring
  let N := (C⁻¹).val
  have hn : C.val * N = 1 := C.val_inv
  have hn' : (N.map f)ᵀ * (C.val.map f)ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, hn, Matrix.map_one _ (map_zero f) (map_one f),
      transpose_one]
  change ((C.val * A.val * N).map f)ᵀ * (C.val * A.val * N) = 1
  rw [Matrix.map_mul, Matrix.map_mul, hfA, transpose_mul, transpose_mul]
  calc
    _ = (N.map f)ᵀ * (A.valᵀ * ((C.val.map f)ᵀ * C.val) * A.val) * N := by
      simp only [mul_assoc]
    _ = 1 := by
      rw [hg, hs, ← hg, ← mul_assoc, hn', one_mul, hn]
end LP

namespace LP
variable {K : Type} [Field K]

-- Use the perfect prime-field subgroup so that every sample lies in the derived group.
lemma small (p r : ℕ) [Fact p.Prime] [CharP K p] (hp : 3 < p) (_hr : 0 < r)
    {G : Type} [Group G] (D : Subgroup G) (f : SL(2,K) →* G)
    (hf : ∀ A : SL(2,K), (∀ i j, A i j ^ (p^r) = A i j) → f A ∈ D)
    {i j : Fin 2} (hij : i ≠ j) (m : ℕ) :
    f (SpecialLinearGroup.transvection hij (m : K)) ∈ ⁅D,D⁆ := by
  let e := ZMod.castHom (dvd_refl p) K
  let g : SL(2,ZMod p) →* G := f.comp (SpecialLinearGroup.map e)
  have hg : (⊤ : Subgroup SL(2,ZMod p)).map g ≤ D := by
    rintro _ ⟨A, _, rfl⟩
    change f (SpecialLinearGroup.map e A) ∈ D
    apply hf
    intro x y
    change iterateFrobenius K p r (e (A x y)) = e (A x y)
    rw [← ZMod.natCast_zmod_val (A x y), map_natCast, map_natCast]
  have hn (n : ℕ) (h : 0 < n) (h' : n < p) : (n : ZMod p) ≠ 0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt h h' ((CharP.cast_eq_zero_iff (ZMod p) p n).mp hz)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) hp
  have hs : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro he
    apply h3
    linear_combination he
  apply Subgroup.commutator_mono hg hg
  rw [← Subgroup.map_commutator, ← _root_.commutator_def, Matrix.SL2.commutator_eq_top h2 hs]
  refine ⟨SpecialLinearGroup.transvection hij (m : ZMod p), Subgroup.mem_top _, ?_⟩
  change f (SpecialLinearGroup.map e _) = _
  congr 1
  apply Subtype.ext; apply Matrix.ext
  intro x y
  change e (Matrix.transvection i j (m : ZMod p) x y) = Matrix.transvection i j (m : K) x y
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp
end LP
namespace LP

open Matrix

-- Choose a square minor of the system over ℚ and exclude primes dividing its determinant.
lemma transfer {ι : Type} {n : ℕ} (a : ι → Fin n → ℤ)
    (h : ∀ v : Fin n → ℚ, (∀ i, ∑ j, (a i j : ℚ) * v j = 0) → v = 0) :
    ∃ N : ℕ, ∀ (K : Type) [Field K], N < ringChar K →
      ∀ v : Fin n → K, (∀ i, ∑ j, (a i j : K) * v j = 0) → v = 0 := by
  classical
  let b : ι → Fin n → ℚ := fun i j => a i j
  have hs : Submodule.span ℚ (Set.range b) = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, he⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
    obtain ⟨v, rfl⟩ := (dotProductEquiv ℚ (Fin n)).surjective f
    have hv : v = 0 := by
      apply h
      intro i
      change b i ⬝ᵥ v = 0
      rw [dotProduct_comm]
      change dotProductEquiv ℚ (Fin n) v (b i) = 0
      rw [← Submodule.mem_bot ℚ, ← he]
      exact ⟨b i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
    exact hf (by rw [hv, map_zero])
  obtain ⟨t, ht, hc, _, hl⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range b)
  have hc' : Fintype.card ↥t = n := by
    rw [hs, finrank_top, Module.finrank_pi, Fintype.card_fin] at hc
    simpa using hc
  let e : Fin n ≃ ↥t := (Fintype.equivFinOfCardEq hc').symm
  choose u hu using fun i : Fin n => (show ∃ k, b k = (e i).val from ht (e i).property)
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a (u i) j
  have hd : (A.det : ℚ) ≠ 0 := by
    rw [Int.cast_det]
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    change LinearIndependent ℚ (fun i => b (u i))
    simp_rw [hu]
    have hl' : LinearIndependent ℚ (fun x : ↥t => x.val) := hl
    exact hl'.comp e e.injective
  have hd' : A.det ≠ 0 := by intro hz; exact hd (by rw [hz, Int.cast_zero])
  refine ⟨A.det.natAbs, ?_⟩
  intro K _ hp v hv
  have hn : (A.det : K) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K (ringChar K) _).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd') hdiv)
  rw [Int.cast_det] at hn
  exact Matrix.eq_zero_of_mulVec_eq_zero hn (v := v) (funext fun i => hv (u i))

end LP

namespace LP

open Matrix
open scoped MatrixGroups

lemma global_transfer {d n : ℕ} (ρ : Rep d n)
    (h : ∀ v : Fin n → ℚ, (∀ A : GL (Fin d) ℤ,
      (ρ.act ℚ (ProjGenLinGroup.mk (GeneralLinearGroup.map (Int.castRingHom ℚ) A))).val *ᵥ v = v) →
        v = 0) :
    ∃ N : ℕ, ∀ (K : Type) [Field K], N < ringChar K →
      NoFixed ρ (⊤ : Subgroup (PGL(d,K))) := by
  let a : GL (Fin d) ℤ × Fin n → Fin n → ℤ :=
    fun ai j => ((ρ.act ℤ (ProjGenLinGroup.mk ai.1)).val - 1) ai.2 j
  have he (K : Type) [Field K] (v : Fin n → K) (A : GL (Fin d) ℤ) :
      (∀ i, ∑ j, (a (A, i) j : K) * v j = 0) ↔
        (ρ.act K (ProjGenLinGroup.mk (GeneralLinearGroup.map (Int.castRingHom K) A))).val *ᵥ v = v := by
    rw [← ρ.natural]
    let M := (ρ.act ℤ (ProjGenLinGroup.mk A)).val
    change (∀ i, ((Int.castRingHom K).mapMatrix (M - 1) *ᵥ v) i = (0 : Fin n → K) i) ↔
      (Int.castRingHom K).mapMatrix M *ᵥ v = v
    rw [← funext_iff, map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  obtain ⟨N, hN⟩ := transfer a (fun v hv => h v (fun A => (he ℚ v A).mp (fun i => hv (A,i))))
  refine ⟨N, ?_⟩
  intro K _ hp v hv
  apply hN K hp v
  rintro ⟨A,i⟩
  exact (he K v A).mpr (hv _ (Subgroup.mem_top _)) i

end LP
namespace LP
open Matrix Polynomial Filter
open scoped MatrixGroups
variable {d n : ℕ} {K : Type} [Field K] {i j : Fin d} {a b : Fin 2}

noncomputable def rootGL {R : Type} [CommRing R] (h : i ≠ j) (k : a ≠ b) (x : R) :=
  block h (SpecialLinearGroup.transvection k x).toGL

lemma root_map {R S : Type} [CommRing R] [CommRing S] (h : i ≠ j) (k : a ≠ b)
    (f : R →+* S) (x : R) :
    GeneralLinearGroup.map f (rootGL h k x) = rootGL h k (f x) := by
  unfold rootGL
  rw [block_map]
  congr 1
  apply Units.ext
  ext u v
  change f ((1 + Matrix.single a b x : Matrix _ _ R) u v) =
    (1 + Matrix.single a b (f x) : Matrix _ _ S) u v
  simp [Matrix.one_apply, Matrix.single_apply, apply_ite f]

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

-- Evaluate the integral representation once over ℤ[X] for each elementary direction.
noncomputable def polys (ρ : Rep d n) (h : i ≠ j) (k : a ≠ b) : Mat n ℤ[X] :=
  (ρ.act ℤ[X] (ProjGenLinGroup.mk (rootGL h k X))).val

def Bound (ρ : Rep d n) (N : ℕ) :=
  ∀ i j : Fin d, ∀ h : i ≠ j, ∀ a b : Fin 2, ∀ k : a ≠ b, ∀ u v,
    (polys ρ h k u v).natDegree ≤ N

lemma getBound (ρ : Rep d n) : ∃ N, 3 < N ∧ Bound ρ N := by
  have he : ∀ᶠ N in atTop, Bound ρ N := by
    unfold Bound
    repeat' (apply eventually_all.mpr; intro)
    exact eventually_ge_atTop _
  exact ((eventually_gt_atTop 3).and he).exists

def Large (K : Type) [Field K] (N : ℕ) :=
  Function.Injective (fun m : Fin (N+1) => (m.val : K))

lemma large_of_lt {N : ℕ} (h : N < ringChar K) : Large K N := by
  have aux (x y : Fin (N+1)) (he : (x.val : K) = y.val) : x.val ≤ y.val := by
    by_contra! hn
    have hz : ((↑(x.val - y.val)) : K) = 0 := by rw [Nat.cast_sub hn.le, he, sub_self]
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (show x.val - y.val < ringChar K by omega))
      ((ringChar.spec K _).mp hz)
  exact fun x y e => Fin.ext (le_antisymm (aux x y e) (aux y x e.symm))

def ClosedFor (ρ : Rep d n) (H : Submonoid (PGL(d,K))) :=
  ∀ g, (∀ f : Mat n K →ₗ[K] K, (∀ y ∈ H, f (ρ.act K y).val = f 1) →
    f (ρ.act K g).val = f 1) → g ∈ H

-- After conjugation, every linear test on the representation still has degree at most N.
lemma interpolate {ρ : Rep d n} {N : ℕ} (hN : Bound ρ N) (hl : Large K N)
    {H : Submonoid (PGL(d,K))} (hc : ClosedFor ρ H)
    (z : PGL(d,K)) (h : i ≠ j) (k : a ≠ b)
    (hm : ∀ m : ℕ, z * ProjGenLinGroup.mk (rootGL h k (m : K)) * z⁻¹ ∈ H) (x : K) :
    z * ProjGenLinGroup.mk (rootGL h k x) * z⁻¹ ∈ H := by
  apply hc
  intro f hf
  let l := f.comp (LinearMap.mulLeftRight K ((ρ.act K z).val, (ρ.act K z⁻¹).val))
  let P := polys ρ h k
  let F := Int.castRingHom K
  let Q : K[X] := (∑ u, ∑ v, (P u v).map F * C (l (Matrix.single u v 1))) - C (f 1)
  have ev (t : K) : Q.eval t =
      f (ρ.act K (z * ProjGenLinGroup.mk (rootGL h k t) * z⁻¹)).val - f 1 := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    change Q.eval t = l (ρ.act K (ProjGenLinGroup.mk (rootGL h k t))).val - f 1
    have en := ρ.natural (eval₂RingHom F t) (rootGL h k X)
    rw [root_map, coe_eval₂RingHom, eval₂_X] at en
    rw [← en, matrix_eq_sum_single (GeneralLinearGroup.map _ _).val]
    simp only [Q, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_map, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  have hd : Q.natDegree ≤ N := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_sum_le_of_forall_le _ _ fun u _ =>
      natDegree_sum_le_of_forall_le _ _ fun v _ => (natDegree_mul_le).trans ?_
    rw [natDegree_C, add_zero]
    exact natDegree_map_le.trans (hN i j h a b k u v)
  have hq := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hl
    (fun m => by rw [ev, hf _ (hm m.val), sub_self]) (by rw [Fintype.card_fin]; omega)
  exact sub_eq_zero.mp (by rw [← ev, hq, eval_zero])
end LP
namespace LP
open Matrix
open scoped MatrixGroups
variable {d n : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Nontrivial (Fin d)]

-- Each coordinate pair can use its own change of basis. Once interpolation gives
-- the whole conjugate SL₂, normality in GL₂ removes this change of basis.
lemma spread {ρ : Rep d n} {N : ℕ} (hN : Bound ρ N) (hl : Large K N)
    {H : Submonoid (PGL(d,K))} (hc : ClosedFor ρ H) (z : PGL(d,K))
    (hm : ∀ i j : Fin d, ∀ h : i ≠ j, ∃ C : GL (Fin 2) K,
      ∀ a b : Fin 2, ∀ k : a ≠ b, ∀ m : ℕ,
        let w := z * ProjGenLinGroup.mk (block h C)
        w * ProjGenLinGroup.mk (rootGL h k (m : K)) * w⁻¹ ∈ H) : H = ⊤ := by
  have ht : H.comap (MulAut.conj z).toMonoidHom = ⊤ := by
    apply generate
    intro i j h A
    obtain ⟨C, hC⟩ := hm i j h
    let w := z * ProjGenLinGroup.mk (block h C)
    let f : SL(2,K) →* PGL(d,K) := (MulAut.conj w).toMonoidHom.comp
      (ProjGenLinGroup.mk.comp ((block h).comp Matrix.SpecialLinearGroup.toGL))
    have hf (B : SL(2,K)) : f B ∈ H := by
      refine Matrix.SL2.transvection_induction (fun T => f T ∈ H) ?_ ?_ B
      · intro a b k x
        exact interpolate hN hl hc w h k (hC a b k) x
      · intro X Y hx hy
        rw [map_mul]
        exact H.mul_mem hx hy
    let T := C⁻¹ * A.toGL * C
    have hd : T.val.det = 1 := by
      unfold T
      rw [Units.val_mul, Units.val_mul, det_mul, det_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        A.property, mul_one, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    have he : (Matrix.SpecialLinearGroup.toGL (⟨T.val, hd⟩ : SL(2,K))) = T := Units.ext rfl
    have hh := hf ⟨T.val, hd⟩
    change w * ProjGenLinGroup.mk (block h (Matrix.SpecialLinearGroup.toGL (⟨T.val, hd⟩ : SL(2,K)))) * w⁻¹ ∈ H at hh
    rw [he] at hh
    change z * ProjGenLinGroup.mk (block h A.toGL) * z⁻¹ ∈ H
    convert hh using 1
    simp only [T, w, map_mul, map_inv]
    group
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := (MulAut.conj z).surjective x
  change y ∈ H.comap (MulAut.conj z).toMonoidHom
  rw [ht]
  trivial

lemma fromDerived {ρ : Rep d n} {N : ℕ} (hN : Bound ρ N) (h3 : 3 < N)
    (hp : N < ringChar K) {D : Subgroup (PGL(d,K))} (hD : FrobeniusPoints D)
    {H : Submonoid (PGL(d,K))} (hc : ClosedFor ρ H)
    (hsub : ∀ g ∈ ⁅D,D⁆, g ∈ H) : H = ⊤ := by
  obtain ⟨r,hr,t,z,hz⟩ := hD
  let p := ringChar K
  have hp3 : 3 < p := h3.trans hp
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right (by omega)⟩
  have hq : 0 < p^r := pow_pos (by omega) _
  apply spread hN (large_of_lt hp) hc z
  intro i j h
  have ex : ∃ C : GL (Fin 2) K, ∀ A : SL(2,K), (∀ i j, A i j ^ (p^r) = A i j) →
      z * ProjGenLinGroup.mk (block h (C * A.toGL * C⁻¹)) * z⁻¹ ∈ D := by
    cases t
    · refine ⟨1, fun A hA => ?_⟩
      simp only [inv_one, one_mul, mul_one]
      exact (hz _).mpr ⟨_, block_pow h A.toGL _ hq hA, rfl⟩
    · obtain ⟨C,hC⟩ := twist (K := K) p r hp3 hr
      exact ⟨C, fun A hA => (hz _).mpr ⟨_, block_unit h _ _ hq (hC A hA), rfl⟩⟩
  obtain ⟨C,hC⟩ := ex
  let w := z * ProjGenLinGroup.mk (block h C)
  let f : SL(2,K) →* PGL(d,K) := (MulAut.conj w).toMonoidHom.comp
    (ProjGenLinGroup.mk.comp ((block h).comp Matrix.SpecialLinearGroup.toGL))
  have hf (A : SL(2,K)) (ha : ∀ i j, A i j ^ (p^r) = A i j) : f A ∈ D := by
    change w * ProjGenLinGroup.mk (block h A.toGL) * w⁻¹ ∈ D
    simpa only [w, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc] using hC A ha
  exact ⟨C, fun _ _ k m => hsub _ (small p r hp3 hr D f hf k m)⟩
end LP
namespace LP
open Matrix
open scoped MatrixGroups
variable {d n : ℕ} {K : Type} [Field K]

def preserving (ρ : Rep d n) (V : Submodule K (Fin n → K)) : Submonoid (PGL(d,K)) where
  carrier := {g | ∀ v ∈ V, (ρ.act K g).val *ᵥ v ∈ V}
  one_mem' := by intro v hv; simpa using hv
  mul_mem' := by
    intro g y hg hy v hv
    rw [map_mul, Units.val_mul, ← mulVec_mulVec]
    exact hg _ (hy v hv)

def fixing (ρ : Rep d n) (v : Fin n → K) : Submonoid (PGL(d,K)) where
  carrier := {g | (ρ.act K g).val *ᵥ v = v}
  one_mem' := by change (ρ.act K 1).val *ᵥ v = v; simp
  mul_mem' := by
    intro g y hg hy
    change (ρ.act K y).val *ᵥ v = v at hy
    change (ρ.act K (g*y)).val *ᵥ v = v
    rw [map_mul, Units.val_mul, ← mulVec_mulVec, hy]
    exact hg

lemma closed_preserving (ρ : Rep d n) (V : Submodule K (Fin n → K)) :
    ClosedFor ρ (preserving ρ V) := by
  intro g hg v hv
  by_contra hn
  obtain ⟨f, hf, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hzero (w) (hw : w ∈ V) : f w = 0 := by
    have hh : f w ∈ V.map f := ⟨w,hw,rfl⟩
    rwa [he, Submodule.mem_bot] at hh
  have hh := hg (f.comp ((Matrix.mulVecBilin K K).flip v)) (by
    intro y hy
    change f ((ρ.act K y).val *ᵥ v) = f ((1 : Mat n K) *ᵥ v)
    rw [one_mulVec, hzero _ (hy v hv), hzero _ hv])
  apply hf
  exact hh.trans (by change f ((1 : Mat n K) *ᵥ v) = 0; rw [one_mulVec, hzero _ hv])

lemma closed_fixing (ρ : Rep d n) (v : Fin n → K) :
    ClosedFor ρ (fixing ρ v) := by
  intro g hg
  change (ρ.act K g).val *ᵥ v = v
  ext i
  have hh := hg ((LinearMap.proj i).comp ((Matrix.mulVecBilin K K).flip v)) (by
    intro y hy
    change (ρ.act K y).val *ᵥ v = v at hy
    change ((ρ.act K y).val *ᵥ v) i = ((1 : Mat n K) *ᵥ v) i
    rw [one_mulVec, hy])
  exact hh.trans (congrFun (one_mulVec v) i)

lemma extend_fixed (ρ : Rep d n) (f : ℚ →+* K) (v : Fin n → ℚ) (A : GL (Fin d) ℚ) :
    (ρ.act K (ProjGenLinGroup.mk (GeneralLinearGroup.map f A))).val *ᵥ (f ∘ v) = f ∘ v ↔
    (ρ.act ℚ (ProjGenLinGroup.mk A)).val *ᵥ v = v := by
  rw [← ρ.natural]
  change (ρ.act ℚ (ProjGenLinGroup.mk A)).val.map f *ᵥ (f ∘ v) = _ ↔ _
  simp only [funext_iff, ← RingHom.map_mulVec, Function.comp_apply, f.injective.eq_iff]

variable [Nontrivial (Fin d)]

-- Extend scalars to an algebraic closure to apply generation, then descend the
-- fixed-vector equations to ℚ. This avoids any generation assertion for PGL over ℚ.
lemma rational (ρ : Rep d n) (h : NoFixed ρ (⊤ : Subgroup (PGL(d,ℚ))))
    (v : Fin n → ℚ) (hv : ∀ A : GL (Fin d) ℤ,
      (ρ.act ℚ (ProjGenLinGroup.mk (GeneralLinearGroup.map (Int.castRingHom ℚ) A))).val *ᵥ v = v) :
    v = 0 := by
  let L := AlgebraicClosure ℚ
  let f := algebraMap ℚ L
  obtain ⟨N,_,hN⟩ := getBound ρ
  have hl : Large L N := fun _ _ he => Fin.ext (Nat.cast_injective he)
  have ht : fixing ρ (f ∘ v) = ⊤ := by
    apply spread hN hl (closed_fixing ρ _) 1
    intro i j hij
    refine ⟨1, fun a b k m => ?_⟩
    dsimp only
    rw [map_one, map_one, one_mul, one_mul, inv_one, mul_one]
    have he := (extend_fixed ρ f v _).mpr (hv (rootGL hij k (m : ℤ)))
    rw [root_map, root_map, map_natCast, map_natCast] at he
    exact he
  apply h v
  intro g _
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  apply (extend_fixed ρ f v A).mp
  change ProjGenLinGroup.mk (GeneralLinearGroup.map f A) ∈ fixing ρ (f ∘ v)
  rw [ht]
  trivial

lemma converse_all (ρ : Rep d n) : Converse ρ := by
  obtain ⟨N,h3,hN⟩ := getBound ρ
  refine ⟨N, ?_⟩
  intro L _ _ hp D hD V hv g _
  have he := fromDerived hN h3 hp hD (closed_preserving ρ V) hv
  change g ∈ preserving ρ V
  rw [he]
  trivial
end LP

open LP
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_513088.main := by
  intro d hd
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  refine ⟨fun _ ρ => converse_all ρ, ?_, ?_⟩
  · rintro ⟨n, ρ, hρ⟩
    exact ⟨n, ρ, hρ, converse_all ρ⟩
  intro n ρ hρ
  obtain ⟨N,h3,hN⟩ := getBound ρ
  obtain ⟨M,hM⟩ := global_transfer ρ (rational ρ hρ)
  refine ⟨max N M, ?_⟩
  intro K _ _ hp D hD v hv
  have he := fromDerived hN h3 (lt_of_le_of_lt (le_max_left _ _) hp) hD (closed_fixing ρ v) hv
  apply hM K (lt_of_le_of_lt (le_max_right _ _) hp) v
  intro g _
  change g ∈ fixing ρ v
  rw [he]
  trivial
