import OMAStatements.S_mo_327539

/-!
Source: https://mathoverflow.net/questions/327539
Credit: @Cameron-Lyons (Codex)

Theorems independence and proj_bound give the more general
interpolation and cardinality results. The proof of node_bound
specializes these to the original ranges and compares with genus.

Related partial-derivation constructions in this project include
proofs/mo-294146.lean (Left to Solve wiki 387044) and
proofs/mo-300429.lean. Here we use a polynomial presentation on a
transcendence basis and one base change of Kähler differentials
along a composite formally étale map.
-/

namespace OMA.S_mo_327539
noncomputable section
open scoped Classical
open Module

/-- Transport a partial derivative across a polynomial presentation. -/
theorem on_subalgebra {B : Type} (b : B → ℂ) (hb : AlgebraicIndependent ℚ b) (i : B) :
    ∃ d : Derivation ℚ (Algebra.adjoin ℚ (Set.range b)) ℂ,
      ∀ j, d (hb.aevalEquiv (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  let A := Algebra.adjoin ℚ (Set.range b)
  let e := hb.aevalEquiv
  let δ : Derivation ℚ (MvPolynomial B ℚ) (MvPolynomial B ℚ) :=
    MvPolynomial.mkDerivation ℚ (fun j => if j = i then 1 else 0)
  let f : A →ₗ[ℚ] ℂ := A.val.toLinearMap.comp
    (e.toLinearMap.comp (δ.toLinearMap.comp e.symm.toLinearMap))
  have hfm (x : A) : f x = algebraMap A ℂ (e (δ (e.symm x))) := rfl
  let D : Derivation ℚ A ℂ :=
    { toLinearMap := f
      map_one_eq_zero' := by simp [hfm]
      leibniz' := by
        intro x y
        rw [hfm,hfm,hfm,map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
          AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,map_add,map_mul,map_mul]
        rfl }
  refine ⟨D,fun j => ?_⟩
  change f (e (MvPolynomial.X j)) = _
  rw [hfm,AlgEquiv.symm_apply_apply]
  by_cases h : j=i <;> simp [δ,MvPolynomial.mkDerivation_X,h]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem partials {I : Type} [DecidableEq I] {f : I → ℂ} (h : AlgebraicIndependent ℚ f) (i : I) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ j, D (f j) = if j = i then 1 else 0 := by
  obtain ⟨B,hsub,hB⟩ := exists_isTranscendenceBasis_superset (R := ℚ) h.to_subtype_range
  let b : B → ℂ := Subtype.val
  let ι : I → B := fun j => ⟨f j,hsub ⟨j,rfl⟩⟩
  have hi : Function.Injective ι := fun _ _ he => h.injective (congrArg Subtype.val he)
  let A := Algebra.adjoin ℚ (Set.range b)
  let K := IntermediateField.adjoin ℚ (Set.range b)
  let _ : Algebra.IsAlgebraic K ℂ := hB.isAlgebraic_field
  let _ : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
  let _ : Algebra.FormallyEtale K ℂ := .of_isSeparable _ _
  let _ : Algebra.FormallyEtale A ℂ := .comp A K ℂ
  obtain ⟨d,hd⟩ := on_subalgebra b hB.1 (ι i)
  let g := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ A ℂ).lift d.liftKaehlerDifferential
  refine ⟨g.compDer (KaehlerDifferential.D ℚ ℂ),fun j => ?_⟩
  let u : A := hB.1.aevalEquiv (MvPolynomial.X (ι j))
  have hu : algebraMap A ℂ u = f j := by
    rw [show u = _ from rfl,AlgebraicIndependent.algebraMap_aevalEquiv,MvPolynomial.aeval_X]
  change g (KaehlerDifferential.D ℚ ℂ (f j)) = _
  rw [← hu,← KaehlerDifferential.map_D ℚ ℚ A ℂ,IsBaseChange.lift_eq,
    Derivation.liftKaehlerDifferential_comp_D]
  simpa only [hi.eq_iff] using hd (ι j)

theorem mon_jet {N r : ℕ} (D : Derivation ℚ ℂ ℂ) (t : Sym (Fin N) r) (x : Fin N → ℂ) :
    mon (R := DualNumber ℂ) t (fun i => epsPair (x i) (D (x i))) =
    epsPair (mon t x) (D (mon t x)) := by
  unfold mon
  generalize (t : Multiset (Fin N)) = s
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero,D.map_one_eq_zero]
    rfl
  | @cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,D.leibniz]
    apply TrivSqZeroExt.ext
    · rfl
    · change x i * D (s.map x).prod + D (x i) * (s.map x).prod =
        x i * D (s.map x).prod + (s.map x).prod * D (x i)
      ring

theorem chain_rule {N r : ℕ} (D : Derivation ℚ ℂ ℂ) (f : Forms N r) (x : Fin N → ℂ) :
    D (value f x) = value (fun t => D (f t)) x + differential f x (fun i => D (x i)) := by
  unfold value differential
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [mon_jet,D.leibniz]
  change f t * D (mon t x) + mon t x * D (f t) = D (f t) * mon t x + f t * D (mon t x)
  ring

theorem contact_variation {N m d : ℕ} (f : Forms N d) (g : Forms N m)
    (x : Fin N → ℂ) (hf : value f x = 0) (hg : value g x = 0)
    (a : ℂ) (ha : ∀ z, differential f x z = a * differential g x z)
    (D : Derivation ℚ ℂ ℂ) :
    value (fun t => D (f t)) x = a * value (fun t => D (g t)) x := by
  have e := chain_rule D f x
  have e' := chain_rule D g x
  rw [hf,D.map_zero,ha] at e
  rw [hg,D.map_zero] at e'
  linear_combination -e + a * e'

theorem directions {N d : ℕ} {f : Forms N d} (hf : Generic f) (p : Forms N d) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ x, value f x = 0 → value (fun t => D (f t)) x = value p x := by
  obtain ⟨t,h₁,h⟩ := hf
  choose δ hδ using partials h
  let c := fun u : {u // u ≠ t} => p u.val - p t * f u.val
  let D : Derivation ℚ ℂ ℂ := ∑ u, c u • δ u
  have hD (r : Sym (Fin N) d) : D (f r) = p r - p t * f r := by
    by_cases he : r = t
    · simp [he,h₁]
    let j : {u // u ≠ t} := ⟨r,he⟩
    let ev : Derivation ℚ ℂ ℂ →+ ℂ :=
      { toFun := fun S => S (f j.val)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ u, c u • δ u) = c j
    rw [map_sum,Finset.sum_eq_single j]
    · change (c j • δ j) (f j.val) = _
      rw [Derivation.smul_apply,hδ j j,if_pos rfl,smul_eq_mul,mul_one]
    · intro u _ hne
      change (c u • δ u) (f j.val) = _
      rw [Derivation.smul_apply,hδ u j,if_neg (Ne.symm hne),smul_zero]
    · simp
  refine ⟨D,fun x hx => ?_⟩
  have e : value (fun t => D (f t)) x = value p x - p t * value f x := by
    simp only [value,hD,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [e,hx,mul_zero,sub_zero]

def scaling {J : Type} (a : J → ℂ) : (J → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun u := fun j => a j * u j
  map_add' u w := by ext; simp [mul_add]
  map_smul' c u := by ext; simp [mul_left_comm]

theorem eval_inclusion {N d m : ℕ} {J : Type} {f : Forms N d} {g : Forms N m}
    {x : J → Fin N → ℂ} (hf : Generic f) (hc : ∀ j, Contact f g (x j)) :
    ∃ a : J → ℂ, LinearMap.range (evaluate x d) ≤
      LinearMap.range ((scaling a).comp (evaluate x m)) := by
  choose a ha using fun j => (hc j).2.2
  refine ⟨a,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨D,hD⟩ := directions hf p
  refine ⟨fun t => D (g t),?_⟩
  funext j
  change a j * value (fun t => D (g t)) (x j) = value p (x j)
  rw [← hD _ (hc j).1,contact_variation f g _ (hc j).1 (hc j).2.1 _ (ha j) D]

theorem value_smul {N r : ℕ} (p : Forms N r) (x : Fin N → ℂ) (c : ℂ) :
    value p (c • x) = c^r * value p x := by
  simp only [value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h : mon t (c • x) = c^r * mon t x := by
    unfold mon
    change ((t : Multiset _).map (fun i => c * x i)).prod = _
    rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,Sym.card_coe]
  rw [h,mul_left_comm]

abbrev E {N : ℕ} {J : Type} (x : J → Fin N → ℂ) (r : ℕ) :=
  LinearMap.range (evaluate x r)

theorem scale_le {N r : ℕ} {J : Type} [Fintype J] (x : J → Fin N → ℂ) (c : J → ℂ) :
    finrank ℂ (E (fun j => c j • x j) r) ≤ finrank ℂ (E x r) := by
  have h : evaluate (fun j => c j • x j) r =
      (scaling (fun j => c j ^ r)).comp (evaluate x r) := by
    apply LinearMap.ext
    intro p
    funext j
    exact value_smul p (x j) (c j)
  unfold E
  rw [h,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem scale_eq {N r : ℕ} {J : Type} [Fintype J] (x : J → Fin N → ℂ)
    (c : J → ℂ) (hc : ∀ j, c j ≠ 0) :
    finrank ℂ (E (fun j => c j • x j) r) = finrank ℂ (E x r) := by
  refine le_antisymm (scale_le _ _) ?_
  have h := scale_le (r := r) (fun j => c j • x j) (fun j => (c j)⁻¹)
  rwa [show (fun j => (c j)⁻¹ • c j • x j) = x from funext fun j =>
    inv_smul_smul₀ (hc j) _] at h

theorem mon_mem {N r : ℕ} {J : Type} (x : J → Fin N → ℂ) (t : Sym (Fin N) r) :
    (fun j => mon t (x j)) ∈ E x r := by
  refine ⟨fun s => if s = t then 1 else 0,?_⟩
  funext j
  simp [evaluate,value]

theorem coord_mul {N r : ℕ} {J : Type} {x : J → Fin N → ℂ} {u : J → ℂ} (hu : u ∈ E x r)
    (i : Fin N) : (fun j => x j i * u j) ∈ E x (r+1) := by
  obtain ⟨f,rfl⟩ := hu
  have h : (fun j => x j i * evaluate x r f j) =
      ∑ t, f t • (fun j => mon (Sym.cons i t) (x j)) := by
    funext j
    simp [evaluate,value,Finset.sum_apply,Finset.mul_sum,mon,Sym.coe_cons,mul_left_comm]
  rw [h]
  exact (E x (r+1)).sum_mem fun t _ => (E x (r+1)).smul_mem _ (mon_mem _ _)

theorem separate {V : Type} [AddCommGroup V] [Module ℂ V]
    {T : Type} (x : V) (y : T → V) (hy : ∀ i, y i ∉ ℂ ∙ x) (s : Finset T) :
    ∃ f : Dual ℂ V, f x = 0 ∧ ∀ i ∈ s, f (y i) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hx,hf⟩ := ih
    obtain ⟨g,hg,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hy i) inferInstance
    have gx : g x = 0 := by
      have hm : g x ∈ Submodule.map g (ℂ ∙ x) := ⟨x,Submodule.mem_span_singleton_self x,rfl⟩
      simpa [hmap] using hm
    obtain ⟨a,ha⟩ := (Finset.image (fun j => -f (y j) / g (y j)) (insert i s)).exists_notMem
    refine ⟨f + a • g,by simp [hx,gx],?_⟩
    intro j hj
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases h : g (y j) = 0
    · obtain rfl | hjs := Finset.mem_insert.mp hj
      · exact (hg h).elim
      · simpa [h] using hf j hjs
    · intro he
      exact ha (Finset.mem_image.mpr ⟨j,hj,((eq_div_iff h).mpr
        (eq_neg_of_add_eq_zero_right he)).symm⟩)

theorem split_vec {T : Type} [Fintype T] [DecidableEq T] (x : T → ℂ) :
    ∑ i, x i • (Pi.single i 1 : T → ℂ) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem eval_mono {N : ℕ} {J : Type} {x : J → Fin N → ℂ}
    (L : Dual ℂ (Fin N → ℂ)) (hL : ∀ j, L (x j) = 1) : Monotone (E x) := by
  apply monotone_nat_of_le_succ
  intro r u hu
  have h : u = ∑ i, L (Pi.single i 1) • (fun j => x j i * u j) := by
    funext j
    have e := congrArg L (split_vec (x j))
    rw [map_sum,hL] at e
    simp only [map_smul,smul_eq_mul] at e
    conv_lhs => rw [← one_mul (u j),← e,Finset.sum_mul]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_assoc,mul_left_comm]
  rw [h]
  exact (E x (r+1)).sum_mem fun i _ => (E x (r+1)).smul_mem _ (coord_mul hu i)

theorem interpolate {N : ℕ} {J : Type} [Fintype J] {x : J → Fin N → ℂ}
    (hx : Function.Injective x) (V : Submodule ℂ (J → ℂ)) (h₁ : (1 : J → ℂ) ∈ V)
    (hV : ∀ u ∈ V, ∀ k, (fun j => x j k * u j) ∈ V) : V = ⊤ := by
  have aux (j : J) (s : Finset J) (hs : j ∉ s) :
      ∃ u ∈ V, u j = 1 ∧ ∀ i ∈ s, u i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,h₁,rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨hji,hjs⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
      obtain ⟨u,hu,he,hz⟩ := ih hjs
      obtain ⟨k,hk⟩ := Function.ne_iff.mp (mt (@hx j i) hji)
      refine ⟨_,V.smul_mem (x j k - x i k)⁻¹ (V.sub_mem (hV u hu k)
        (V.smul_mem (x i k) hu)),?_,?_⟩
      · simp [he,inv_mul_cancel₀ (sub_ne_zero.mpr hk)]
      intro l hl
      obtain rfl|hl := Finset.mem_insert.mp hl
      · simp
      · simp [hz l hl]
  have basis (j : J) : (Pi.single j 1 : J → ℂ) ∈ V := by
    obtain ⟨u,hu,hj,hz⟩ := aux j (Finset.univ.erase j) (Finset.notMem_erase _ _)
    have h : u = Pi.single j 1 := by
      funext i
      by_cases h : i = j
      · simp [h,hj]
      · simp [h,hz i (by simp [h])]
    rwa [← h]
  apply top_unique
  intro u _
  rw [← split_vec u]
  exact V.sum_mem fun i _ => V.smul_mem _ (basis i)

/-- The Hilbert function of a finite set of distinct affine points
    cannot be stationary below its final value. -/
theorem saturated {N m d : ℕ} {J : Type} [Fintype J] {y : J → Fin N → ℂ}
    (hy : Function.Injective y) (L : Dual ℂ (Fin N → ℂ)) (hL : ∀ j, L (y j) = 1)
    (hmd : m < d) (h : finrank ℂ (E y d) ≤ finrank ℂ (E y m)) : E y m = ⊤ := by
  have hm := eval_mono L hL
  have e := Submodule.eq_of_le_of_finrank_le (hm hmd.le) h
  apply interpolate hy
  · apply hm (Nat.zero_le m)
    simpa [mon,Pi.one_def] using mon_mem y (Sym.nil : Sym (Fin N) 0)
  intro u hu i
  rw [e]
  exact hm hmd (coord_mul hu i)

theorem normalize_pts {N : ℕ} {J : Type} [Fintype J] (x : J → Fin N → ℂ)
    (hx : ∀ j, x j ≠ 0) (hp : Function.Injective (fun j => Projectivization.mk ℂ (x j) (hx j))) :
    ∃ (c : J → ℂ) (L : Dual ℂ (Fin N → ℂ)), (∀ j, c j ≠ 0) ∧
      Function.Injective (fun j => c j • x j) ∧ ∀ j, L (c j • x j) = 1 := by
  obtain ⟨L,_,hL⟩ := separate (0 : Fin N → ℂ) x (fun i => by simp [hx i]) Finset.univ
  let c := fun j => (L (x j))⁻¹
  have hc (j) : c j ≠ 0 := inv_ne_zero (hL j (Finset.mem_univ j))
  refine ⟨c,L,hc,?_,fun j => ?_⟩
  · intro i j he
    change c i • x i = c j • x j at he
    apply hp
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(c i)⁻¹ * c j,?_⟩
    rw [mul_smul,← he,inv_smul_smul₀ (hc i)]
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (hL j (Finset.mem_univ j))

theorem independence {N d m : ℕ} {J : Type} [Fintype J] {f : Forms N d} {g : Forms N m}
    (hmd : m < d) (hf : Generic f) (x : J → Fin N → ℂ) (hx : ∀ j, x j ≠ 0)
    (hp : Function.Injective (fun j => Projectivization.mk ℂ (x j) (hx j)))
    (hc : ∀ j, Contact f g (x j)) : Function.Surjective (evaluate x m) := by
  obtain ⟨a,ha⟩ := eval_inclusion hf hc
  rw [LinearMap.range_comp] at ha
  have h : finrank ℂ (E x d) ≤ finrank ℂ (E x m) :=
    (Submodule.finrank_mono ha).trans (Submodule.finrank_map_le _ _)
  obtain ⟨c,L,h₀,hp',hL⟩ := normalize_pts x hx hp
  have h' := saturated hp' L hL hmd (by rwa [scale_eq x c h₀,scale_eq x c h₀])
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change finrank ℂ (E x m) = _
  rw [← scale_eq x c h₀,h',finrank_top]

theorem fewer {N d m : ℕ} {J : Type} [Fintype J] {f : Forms N d} {g : Forms N m}
    (hmd : m < d) (hf : Generic f) (hg : g ≠ 0) (x : J → Fin N → ℂ) (hx : ∀ j, x j ≠ 0)
    (hp : Function.Injective (fun j => Projectivization.mk ℂ (x j) (hx j)))
    (hc : ∀ j, Contact f g (x j)) : Fintype.card J < (N + m - 1).choose m := by
  have h := LinearMap.range_eq_top.mpr (independence hmd hf x hx hp hc)
  have hk : g ∈ LinearMap.ker (evaluate x m) := by
    apply LinearMap.mem_ker.mpr
    exact funext fun j => (hc j).2.1
  have hne : (⟨g,hk⟩ : LinearMap.ker (evaluate x m)) ≠ 0 := fun he =>
    hg (congrArg Subtype.val he)
  have pos : 0 < finrank ℂ (LinearMap.ker (evaluate x m)) :=
    finrank_pos_iff.mpr ⟨⟨_,_,hne⟩⟩
  have eq := (evaluate x m).finrank_range_add_finrank_ker
  rw [h,finrank_top,finrank_pi,finrank_pi,Sym.card_sym_eq_choose,Fintype.card_fin] at eq
  omega

theorem bound {N d m : ℕ} {f : Forms N d} {g : Forms N m}
    (hmd : m < d) (hf : Generic f) (hg : g ≠ 0) :
    (locus f g).Finite ∧ (locus f g).ncard < (N + m - 1).choose m := by
  have h (s : Set (Projectivization ℂ (Fin N → ℂ))) (hs : s ⊆ locus f g) (ht : s.Finite) :
      s.ncard < (N + m - 1).choose m := by
    let := ht.fintype
    choose x hx he hc using fun j : s => (show ∃ (x : Fin N → ℂ) (hx : x ≠ 0),
      Projectivization.mk ℂ x hx = j.val ∧ Contact f g x from hs j.property)
    rw [← Set.fintypeCard_eq_ncard]
    exact fewer hmd hf hg x hx (fun i j e =>
      Subtype.ext ((he i).symm.trans (e.trans (he j)))) hc
  have fin : (locus f g).Finite := by
    by_contra hi
    obtain ⟨s,hs,ht,he⟩ := Set.Infinite.exists_subset_ncard_eq hi ((N + m - 1).choose m)
    exact (h s hs ht).ne he
  exact ⟨fin,h _ (Set.Subset.refl _) fin⟩

theorem choose_three (m : ℕ) :
    6 * (m+3).choose 3 = (m+1)*(m+2)*(m+3) := by
  have h₁ := Nat.add_one_mul_choose_eq (m+1) 1
  have h₂ := Nat.add_one_mul_choose_eq (m+2) 2
  rw [Nat.choose_one_right] at h₁
  calc
    _ = ((m+3).choose 3 * (2+1)) * 2 := by ring
    _ = (m+3) * ((m+2).choose 2 * (1+1)) := by rw [← h₂]; ring
    _ = _ := by rw [← h₁]; ring

theorem improves_genus {d m : ℕ} (hd : 5 ≤ d) (hm : 3 ≤ m) (hmd : m < d) :
    (m+3).choose 3 - 1 < 1 + d*m*(d+m-4)/2 := by
  have h : (m+2)*(m+3) ≤ 3*m*(m+1) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    ring_nf
    omega
  have e : 6 * (m+3).choose 3 ≤ 3 * (d*m*(d+m-4)) := calc
    _ = (m+1)*((m+2)*(m+3)) := by rw [choose_three,mul_assoc]
    _ ≤ d * (3*m*(d+m-4)) :=
      Nat.mul_le_mul hmd (h.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring
  omega

theorem proj_bound {N d m : ℕ} {f : Forms N d} {g : Forms N m}
    (hmd : m < d) (hf : VeryGeneral f) (hg : g ≠ 0) :
    (locus f g).Finite ∧ (locus f g).ncard < (N + m - 1).choose m := by
  obtain ⟨c,_,hc⟩ := hf
  have hs : locus f g ⊆ locus (c • f) g := by
    rintro p ⟨x,hx,he,hf',hg',a,ha⟩
    refine ⟨x,hx,he,?_,hg',c*a,fun z => ?_⟩
    · simpa [value,Finset.mul_sum,mul_assoc] using congrArg (c * ·) hf'
    · simpa [differential,Finset.mul_sum,mul_assoc] using congrArg (c * ·) (ha z)
  obtain ⟨ht,hn⟩ := bound hmd hc hg
  exact ⟨ht.subset hs,(Set.ncard_le_ncard hs ht).trans_lt hn⟩

theorem node_bound :
    ∀ (d m : ℕ), 5 ≤ d → 3 ≤ m → m < d →
    ∀ (f : Forms 4 d) (g : Forms 4 m), VeryGeneral f → Smooth f → Smooth g →
    Irred f g → Nodal f g →
    (locus f g).Finite ∧ (locus f g).ncard ≤ (m+3).choose 3 - 1 ∧
    (m+3).choose 3 - 1 < 1 + d*m*(d+m-4)/2 := by
  intro d m hd hm hmd f g hf _ hg _ _
  obtain ⟨hfin,h⟩ := proj_bound hmd hf hg.1
  rw [show 4 + m - 1 = m + 3 by omega,Nat.choose_symm_add] at h
  exact ⟨hfin,by omega,improves_genus hd hm hmd⟩

end
end OMA.S_mo_327539

open OMA.S_mo_327539

theorem OMA.solution : type_of% @OMA.S_mo_327539.main := by
  exact node_bound
