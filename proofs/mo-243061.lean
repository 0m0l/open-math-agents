import OMAStatements.S_mo_243061
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_243061

universe u

variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

open Finset

def dd (n : ℕ) (f : (Fin n → G) → A) : (Fin (n+1) → G) → A := fun g =>
  g 0 • f (fun i => g i.succ) +
    ∑ j : Fin (n+1), ((-1:ℤ)^((j:ℕ)+1)) • f (Fin.contractNth j (· * ·) g)

theorem prod_contract : ∀ {n : ℕ} (j : Fin n) (g : Fin (n+1) → G),
    (List.ofFn (Fin.contractNth j.castSucc (· * ·) g)).prod = (List.ofFn g).prod
  | 0, j, _ => j.elim0
  | n+1, j, g => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [List.ofFn_succ, List.prod_cons, ← mul_assoc]
      congr 2
    · have ih := prod_contract j' (fun k => g k.succ)
      simp only [List.ofFn_succ, List.prod_cons] at ih ⊢
      rw [← ih]
      congr 1
      all_goals first
        | (simp [Fin.contractNth]; done)
        | (congr 2
           funext k
           simp only [Fin.contractNth, Fin.val_succ, Fin.val_castSucc, Fin.succ_castSucc]
           split_ifs <;> first | rfl | omega)

theorem leibniz (p q : ℕ) (f : (Fin p → G) → A) (h : (Fin q → G) → A) (g : Fin (p+q+1) → G) :
    dd (p+q) (cupCochain f h) g =
      cupCochain (dd p f) h (fun i => g (Fin.cast (by omega) i)) +
        ((-1:ℤ)^p) • cupCochain (p := p) (q := q+1) f (dd q h) g := by
  have hs : ∀ F : Fin (p+q+1) → A, ∑ j, F j =
      ∑ i : Fin p, F (Fin.castAdd (q+1) i) + ∑ k : Fin (q+1), F (Fin.natAdd p k) :=
    fun F => Fin.sum_univ_add (a := p) (b := q+1) F
  have e1 : (fun i : Fin p => g (Fin.castAdd q i).succ) =
      fun i => g (Fin.cast (by omega) (Fin.castAdd q i.succ)) := by
    funext i; congr 1 <;> ext <;> simp <;> omega
  have e2 : (fun j : Fin q => g (Fin.natAdd p j).succ) =
      fun j => g (Fin.cast (by omega) (Fin.natAdd (p + 1) j)) := by
    funext j; congr 1 <;> ext <;> simp <;> omega
  have e3 : g (Fin.cast (by omega) (Fin.castAdd q (0 : Fin (p+1)))) = g 0 := by
    congr 1
  have e4 : ∀ i : Fin p, (fun k : Fin p =>
      (Fin.castAdd (q + 1) i).contractNth (fun x1 x2 => x1 * x2) g (Fin.castAdd q k)) =
      i.castSucc.contractNth (fun x1 x2 => x1 * x2)
        (fun k : Fin (p+1) => g (Fin.cast (by omega) (Fin.castAdd q k))) := by
    intro i; funext k
    simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_castSucc]
    split_ifs <;> (try simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at *) <;>
      first | omega | (congr 1 <;> ext <;> simp <;> omega) | (congr 1 <;> (congr 1 <;> ext <;> simp <;> omega))
  have e5 : ∀ i : Fin p, (fun j : Fin q =>
      (Fin.castAdd (q + 1) i).contractNth (fun x1 x2 => x1 * x2) g (Fin.natAdd p j)) =
      fun j => g (Fin.cast (by omega) (Fin.natAdd (p + 1) j)) := by
    intro i; funext j
    simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | (congr 1 <;> ext <;> simp <;> omega)
  have e6 : ∀ k : Fin (q+1), (fun i : Fin p =>
      (Fin.natAdd p k).contractNth (fun x1 x2 => x1 * x2) g (Fin.castAdd q i)) =
      fun i => g (Fin.castAdd (q + 1) i) := by
    intro k; funext i
    simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | (congr 1)
  have e7 : ∀ k : Fin (q+1), (fun j : Fin q =>
      (Fin.natAdd p k).contractNth (fun x1 x2 => x1 * x2) g (Fin.natAdd p j)) =
      k.contractNth (fun x1 x2 => x1 * x2) (fun j => g (Fin.natAdd p j)) := by
    intro k; funext j
    simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | (congr 1 <;> ext <;> simp <;> omega) | (congr 1 <;> (congr 1 <;> ext <;> simp <;> omega))
  have e8 : (List.ofFn fun i : Fin (p+1) => g (Fin.cast (by omega) (Fin.castAdd q i))).prod =
      (List.ofFn fun i : Fin p => g (Fin.castAdd (q+1) i)).prod * g (Fin.natAdd p (0 : Fin (q+1))) := by
    rw [List.ofFn_succ', List.prod_concat]
    congr 2
  have e9 : g 0 * (List.ofFn fun i : Fin p => g (Fin.cast (by omega) (Fin.castAdd q i.succ))).prod =
      (List.ofFn fun i : Fin (p+1) => g (Fin.cast (by omega) (Fin.castAdd q i))).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  have e10 : Fin.contractNth (Fin.last p) (fun x1 x2 => x1 * x2)
      (fun i : Fin (p+1) => g (Fin.cast (by omega) (Fin.castAdd q i))) =
      fun i => g (Fin.castAdd (q + 1) i) := by
    funext i
    simp only [Fin.contractNth, Fin.val_last, i.isLt, if_true]
    congr 1
  have e11 : (fun i : Fin q => g (Fin.natAdd p i.succ)) =
      fun j => g (Fin.cast (by omega) (Fin.natAdd (p + 1) j)) := by
    funext j; congr 1 <;> ext <;> simp <;> omega
  simp only [dd, cupCochain]
  rw [hs, Fin.sum_univ_castSucc (n := p)]
  simp only [e1, e2, e3, e4, e5, e6, e7, e10, e11, prod_contract, Fin.val_castAdd, Fin.val_natAdd,
    Fin.val_last, Fin.val_castSucc]
  rw [smul_mul', smul_smul, e9]
  have e12 : ∀ x : A, (List.ofFn fun i : Fin p => g (Fin.castAdd (q+1) i)).prod •
      g (Fin.natAdd p (0 : Fin (q+1))) • x =
      (List.ofFn fun i : Fin (p+1) => g (Fin.cast (by omega) (Fin.castAdd q i))).prod • x := by
    intro x; rw [smul_smul, e8]
  simp only [smul_add, e12, Finset.smul_sum, smul_comm (_ : G) (_ : ℤ), mul_add, Finset.mul_sum,
    mul_smul_comm, add_mul, Finset.sum_mul, smul_mul_assoc, smul_smul]
  have hneg : ((-1:ℤ)^(p+1)) = -((-1)^p) := by ring
  simp only [← pow_add, ← add_assoc, hneg, neg_smul]
  abel

open CategoryTheory groupCohomology

theorem d_apply_eq (n : ℕ) (f : (Fin n → G) → A) (g : Fin (n+1) → G) :
    (inhomogeneousCochains.d (coefficientRep G A) n).hom f g = dd n f g := by
  simp only [inhomogeneousCochains.d_hom_apply, dd]
  congr 1
  done

theorem cyc_d (n : ℕ) (z : cocycles (coefficientRep G A) n) (g : Fin (n+1) → G) :
    dd n (iCocycles (coefficientRep G A) n z) g = 0 := by
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
    (HomologicalComplex.iCycles_d (inhomogeneousCochains (coefficientRep G A)) n (n+1))) z
  rw [inhomogeneousCochains.d_def, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [← d_apply_eq, h]
  rfl


theorem iCoc_inj (n : ℕ) : Function.Injective (iCocycles (coefficientRep G A) n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem pi_surj (n : ℕ) : Function.Surjective (π (coefficientRep G A) n) :=
  (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi ((inhomogeneousCochains (coefficientRep G A)).homologyπ n)))

theorem pi_zero_of (m : ℕ) (z : cocycles (coefficientRep G A) (m+1)) (F : (Fin m → G) → A)
    (hz : ∀ g, iCocycles (coefficientRep G A) (m+1) z g = dd m F g) :
    π (coefficientRep G A) (m+1) z = 0 := by
  have e : z = (inhomogeneousCochains (coefficientRep G A)).toCycles m (m+1) F := by
    apply iCoc_inj
    have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (HomologicalComplex.toCycles_i (inhomogeneousCochains (coefficientRep G A)) m (m+1))) F
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains.d_def] at h
    change _ = (iCocycles (coefficientRep G A) (m+1)).hom _
    rw [h]
    funext g
    rw [hz, d_apply_eq]
  rw [e]
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains (coefficientRep G A)) m (m+1))) F
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem ker_exact (i n : ℕ) (hi : (ComplexShape.up ℕ).prev n = i)
    (z : cocycles (coefficientRep G A) n) (hz : π (coefficientRep G A) n z = 0) :
    ∃ F, (inhomogeneousCochains (coefficientRep G A)).toCycles i n F = z := by
  have hex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (HomologicalComplex.toCycles_comp_homologyπ
      (inhomogeneousCochains (coefficientRep G A)) i n))
    ((inhomogeneousCochains (coefficientRep G A)).homologyIsCokernel i n hi)
  exact (ShortComplex.moduleCat_exact_iff _).1 hex z hz

theorem ker0 (z : cocycles (coefficientRep G A) 0) (hz : π (coefficientRep G A) 0 z = 0) :
    z = 0 := by
  obtain ⟨F, hF⟩ := ker_exact 0 0 (by simp) z hz
  apply iCoc_inj
  rw [← hF, map_zero]
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (HomologicalComplex.toCycles_i (inhomogeneousCochains (coefficientRep G A)) 0 0)) F
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change (iCocycles (coefficientRep G A) 0).hom _ = _
  rw [h, HomologicalComplex.shape _ _ _ (by simp)]
  rfl

theorem kerS (m : ℕ) (z : cocycles (coefficientRep G A) (m+1))
    (hz : π (coefficientRep G A) (m+1) z = 0) :
    ∃ F : (Fin m → G) → A, ∀ g, iCocycles (coefficientRep G A) (m+1) z g = dd m F g := by
  obtain ⟨F, hF⟩ := ker_exact m (m+1) (by simp) z hz
  refine ⟨F, fun g => ?_⟩
  rw [← hF]
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (HomologicalComplex.toCycles_i (inhomogeneousCochains (coefficientRep G A)) m (m+1))) F
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains.d_def] at h
  change (iCocycles (coefficientRep G A) (m+1)).hom _ g = _
  rw [h, d_apply_eq]

theorem dd_smul (n : ℕ) (c : ℤ) (f : (Fin n → G) → A) (g : Fin (n+1) → G) :
    dd n (fun x => c • f x) g = c • dd n f g := by
  simp only [dd, smul_add, Finset.smul_sum, smul_comm (g 0) c, smul_smul, mul_comm]

theorem cyc_d' (n : ℕ) (z : cocycles (coefficientRep G A) n) :
    dd n (iCocycles (coefficientRep G A) n z) = 0 := funext (cyc_d n z)

theorem cup_cocycle (p q : ℕ) (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (g : Fin (p+q+1) → G) :
    dd (p+q) (cupCochain (iCocycles (coefficientRep G A) p x)
      (iCocycles (coefficientRep G A) q y)) g = 0 := by
  rw [leibniz, cyc_d' p x, cyc_d' q y]
  simp only [cupCochain, Pi.zero_apply, zero_mul, smul_zero, mul_zero, add_zero]

noncomputable def cupZ {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : cocycles (coefficientRep G A) (p+q) :=
  cocyclesMk (cupCochain (iCocycles (coefficientRep G A) p x) (iCocycles (coefficientRep G A) q y))
    (by
      apply funext
      intro g
      exact (d_apply_eq _ _ g).trans (cup_cocycle p q x y g))

theorem iCoc_cupZ {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (g : Fin (p+q) → G) :
    iCocycles (coefficientRep G A) (p+q) (cupZ x y) g =
      cupCochain (iCocycles (coefficientRep G A) p x) (iCocycles (coefficientRep G A) q y) g := by
  rw [cupZ, iCocycles_mk]

theorem cupZ_sub_left {p q : ℕ} (x x' : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : cupZ (x - x') y = cupZ x y - cupZ x' y := by
  apply iCoc_inj; funext g
  rw [map_sub, Pi.sub_apply, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ]
  simp only [cupCochain, map_sub, Pi.sub_apply, sub_mul]

theorem cupZ_sub_right {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y y' : cocycles (coefficientRep G A) q) : cupZ x (y - y') = cupZ x y - cupZ x y' := by
  apply iCoc_inj; funext g
  rw [map_sub, Pi.sub_apply, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ]
  simp only [cupCochain, map_sub, Pi.sub_apply, smul_sub, mul_sub]

theorem cupZ_add_left {p q : ℕ} (x x' : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) : cupZ (x + x') y = cupZ x y + cupZ x' y := by
  apply iCoc_inj; funext g
  rw [map_add, Pi.add_apply, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ]
  simp only [cupCochain, map_add, Pi.add_apply, add_mul]

theorem cupZ_add_right {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y y' : cocycles (coefficientRep G A) q) : cupZ x (y + y') = cupZ x y + cupZ x y' := by
  apply iCoc_inj; funext g
  rw [map_add, Pi.add_apply, iCoc_cupZ, iCoc_cupZ, iCoc_cupZ]
  simp only [cupCochain, map_add, Pi.add_apply, smul_add, mul_add]

theorem cupZ_zero_left {p q : ℕ} (y : cocycles (coefficientRep G A) q) :
    cupZ (0 : cocycles (coefficientRep G A) p) y = 0 := by
  have := cupZ_sub_left (0 : cocycles (coefficientRep G A) p) 0 y
  rwa [sub_zero, sub_self] at this

theorem cupZ_zero_right {p q : ℕ} (x : cocycles (coefficientRep G A) p) :
    cupZ x (0 : cocycles (coefficientRep G A) q) = 0 := by
  have := cupZ_sub_right x (0 : cocycles (coefficientRep G A) q) 0
  rwa [sub_zero, sub_self] at this

theorem pi_zero_of' (n m : ℕ) (hn : m + 1 = n) (z : cocycles (coefficientRep G A) n)
    (F : (Fin m → G) → A)
    (hz : ∀ g, iCocycles (coefficientRep G A) n z g = dd m F (fun i => g (Fin.cast hn i))) :
    π (coefficientRep G A) n z = 0 := by
  subst hn
  exact pi_zero_of m z F (fun g => by rw [hz]; rfl)

theorem lemA {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (hx : π (coefficientRep G A) p x = 0) :
    π (coefficientRep G A) (p+q) (cupZ x y) = 0 := by
  rcases p with _ | m
  · rw [ker0 x hx, cupZ_zero_left, map_zero]
  · obtain ⟨F, hF⟩ := kerS m x hx
    refine pi_zero_of' _ (m+q) (by omega) _ (cupCochain F (iCocycles (coefficientRep G A) q y)) ?_
    intro g
    rw [leibniz, iCoc_cupZ, cyc_d' q y]
    have e : (fun i => iCocycles (coefficientRep G A) (m+1) x i) = dd m F := funext hF
    simp only [cupCochain, Pi.zero_apply, smul_zero, mul_zero, add_zero, Fin.cast_cast, Fin.cast_eq_self]
    rw [← e]

theorem lemB {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) (hy : π (coefficientRep G A) q y = 0) :
    π (coefficientRep G A) (p+q) (cupZ x y) = 0 := by
  rcases q with _ | m
  · rw [ker0 y hy, cupZ_zero_right, map_zero]
  · obtain ⟨F, hF⟩ := kerS m y hy
    refine pi_zero_of (p+m) _
      (fun g => ((-1:ℤ)^p) • cupCochain (iCocycles (coefficientRep G A) p x) F g) ?_
    intro g
    refine (iCoc_cupZ x y g).trans ?_
    rw [dd_smul, leibniz, cyc_d' p x]
    have e : (fun i => iCocycles (coefficientRep G A) (m+1) y i) = dd m F := funext hF
    simp only [cupCochain, Pi.zero_apply, zero_mul, zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_smul]
    rw [← e]

abbrev HC (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] (n : ℕ) : Type u :=
  groupCohomology (coefficientRep G A) n

noncomputable def rep {n : ℕ} (c : HC G A n) : cocycles (coefficientRep G A) n :=
  Classical.choose (pi_surj n c)

theorem pi_rep {n : ℕ} (c : HC G A n) : π (coefficientRep G A) n (rep c) = c :=
  Classical.choose_spec (pi_surj n c)

noncomputable def mulH {p q : ℕ} (c : HC G A p) (d : HC G A q) : HC G A (p+q) :=
  π (coefficientRep G A) (p+q) (cupZ (rep c) (rep d))

theorem mulH_pi {p q : ℕ} (x : cocycles (coefficientRep G A) p)
    (y : cocycles (coefficientRep G A) q) :
    mulH (π (coefficientRep G A) p x) (π (coefficientRep G A) q y) =
      π (coefficientRep G A) (p+q) (cupZ x y) := by
  unfold mulH
  have h1 : π (coefficientRep G A) p (rep (π (coefficientRep G A) p x) - x) = 0 := by
    rw [map_sub, pi_rep, sub_self]
  have h2 : π (coefficientRep G A) q (rep (π (coefficientRep G A) q y) - y) = 0 := by
    rw [map_sub, pi_rep, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  have e : cupZ (rep (π (coefficientRep G A) p x)) (rep (π (coefficientRep G A) q y)) - cupZ x y =
      cupZ (rep (π (coefficientRep G A) p x) - x) (rep (π (coefficientRep G A) q y)) +
        cupZ x (rep (π (coefficientRep G A) q y) - y) := by
    rw [cupZ_sub_left, cupZ_sub_right]; abel
  rw [e, map_add, lemA _ _ h1, lemB _ _ h2, add_zero]

noncomputable def oneZ : cocycles (coefficientRep G A) 0 :=
  cocyclesMk (fun _ => (1 : A)) (by
    apply funext
    intro g
    refine (d_apply_eq _ _ g).trans ?_
    simp [dd, smul_one]
    rfl)

theorem iCoc_oneZ : iCocycles (coefficientRep G A) 0 oneZ = fun _ => (1 : A) := by
  rw [oneZ, iCocycles_mk]

theorem sigma_eq {n m : ℕ} (h : n = m) (z : cocycles (coefficientRep G A) n)
    (z' : cocycles (coefficientRep G A) m)
    (H : ∀ g : Fin m → G, iCocycles (coefficientRep G A) n z (fun i => g (Fin.cast h i)) =
      iCocycles (coefficientRep G A) m z' g) :
    (⟨n, π (coefficientRep G A) n z⟩ : GradedMonoid (HC G A)) = ⟨m, π (coefficientRep G A) m z'⟩ := by
  subst h
  have e : z = z' := iCoc_inj _ (funext fun g => by rw [← H g]; rfl)
  rw [e]

noncomputable def gOneHC : GradedMonoid.GOne (HC G A) := ⟨π (coefficientRep G A) 0 oneZ⟩

noncomputable def gMulHC : GradedMonoid.GMul (HC G A) := ⟨mulH⟩

noncomputable def theRing : DirectSum.GRing (HC G A) where
  mul := mulH
  one := π (coefficientRep G A) 0 oneZ
  gnpow := @GradedMonoid.GMonoid.gnpowRec ℕ (HC G A) _ gMulHC gOneHC
  gnpow_zero' := @GradedMonoid.GMonoid.gnpowRec_zero ℕ (HC G A) _ gMulHC gOneHC
  gnpow_succ' := @GradedMonoid.GMonoid.gnpowRec_succ ℕ (HC G A) _ gMulHC gOneHC
  one_mul := by
    rintro ⟨n, c⟩
    obtain ⟨x, rfl⟩ := pi_surj n c
    change (⟨0 + n, mulH (π (coefficientRep G A) 0 oneZ) (π (coefficientRep G A) n x)⟩ :
      GradedMonoid (HC G A)) = _
    rw [mulH_pi]
    refine sigma_eq (zero_add n) _ _ (fun g => ?_)
    rw [iCoc_cupZ, iCoc_oneZ]
    simp only [cupCochain, one_mul, List.ofFn_zero, List.prod_nil, one_smul]
    refine congrArg _ (funext fun j => ?_)
    congr 1 <;> ext <;> simp
  mul_one := by
    rintro ⟨n, c⟩
    obtain ⟨x, rfl⟩ := pi_surj n c
    change (⟨n + 0, mulH (π (coefficientRep G A) n x) (π (coefficientRep G A) 0 oneZ)⟩ :
      GradedMonoid (HC G A)) = _
    rw [mulH_pi]
    refine sigma_eq (add_zero n) _ _ (fun g => ?_)
    rw [iCoc_cupZ, iCoc_oneZ]
    simp only [cupCochain, mul_one, smul_one]
    congr 1
  mul_assoc := by
    rintro ⟨a, c1⟩ ⟨b, c2⟩ ⟨c, c3⟩
    obtain ⟨x, rfl⟩ := pi_surj a c1
    obtain ⟨y, rfl⟩ := pi_surj b c2
    obtain ⟨z, rfl⟩ := pi_surj c c3
    change (⟨a + b + c, mulH (mulH (π (coefficientRep G A) a x) (π (coefficientRep G A) b y))
        (π (coefficientRep G A) c z)⟩ : GradedMonoid (HC G A)) =
      ⟨a + (b + c), mulH (π (coefficientRep G A) a x)
        (mulH (π (coefficientRep G A) b y) (π (coefficientRep G A) c z))⟩
    rw [mulH_pi, mulH_pi, mulH_pi, mulH_pi]
    refine sigma_eq (add_assoc a b c) _ _ (fun g => ?_)
    rw [iCoc_cupZ, iCoc_cupZ]
    simp only [cupCochain]
    rw [iCoc_cupZ, iCoc_cupZ]
    simp only [cupCochain]
    have i1 : (fun i : Fin a => g (Fin.cast (add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)))) =
        fun i => g (Fin.castAdd (b + c) i) := by
      funext i; congr 1 <;> ext <;> simp <;> omega
    have i2 : (fun j : Fin b => g (Fin.cast (add_assoc a b c) (Fin.castAdd c (Fin.natAdd a j)))) =
        fun j => g (Fin.natAdd a (Fin.castAdd c j)) := by
      funext i; congr 1 <;> ext <;> simp <;> omega
    have i3 : (fun j : Fin c => g (Fin.cast (add_assoc a b c) (Fin.natAdd (a + b) j))) =
        fun j => g (Fin.natAdd a (Fin.natAdd b j)) := by
      funext i; congr 1 <;> ext <;> simp <;> omega
    have p1 : (List.ofFn fun i : Fin (a + b) => g (Fin.cast (add_assoc a b c) (Fin.castAdd c i))).prod =
        (List.ofFn fun i : Fin a => g (Fin.castAdd (b + c) i)).prod *
          (List.ofFn fun j : Fin b => g (Fin.natAdd a (Fin.castAdd c j))).prod := by
      rw [List.ofFn_add, List.prod_append, ← i1, ← i2]
      congr 3
    rw [i1, i2, i3, p1, smul_mul', mul_smul, mul_assoc]
  mul_zero := by
    intro i j c
    obtain ⟨x, rfl⟩ := pi_surj i c
    rw [← map_zero (π (coefficientRep G A) j).hom]
    change mulH _ _ = _
    rw [mulH_pi, cupZ_zero_right, map_zero]
  zero_mul := by
    intro i j c
    obtain ⟨x, rfl⟩ := pi_surj j c
    rw [← map_zero (π (coefficientRep G A) i).hom]
    change mulH _ _ = _
    rw [mulH_pi, cupZ_zero_left, map_zero]
  mul_add := by
    intro i j c d e
    obtain ⟨x, rfl⟩ := pi_surj i c
    obtain ⟨y, rfl⟩ := pi_surj j d
    obtain ⟨y', rfl⟩ := pi_surj j e
    rw [← map_add]
    change mulH _ _ = mulH _ _ + mulH _ _
    rw [mulH_pi, mulH_pi, mulH_pi, cupZ_add_right, map_add]
  add_mul := by
    intro i j c d e
    obtain ⟨x, rfl⟩ := pi_surj i c
    obtain ⟨x', rfl⟩ := pi_surj i d
    obtain ⟨y, rfl⟩ := pi_surj j e
    rw [← map_add]
    change mulH _ _ = mulH _ _ + mulH _ _
    rw [mulH_pi, mulH_pi, mulH_pi, cupZ_add_left, map_add]
  natCast n := n • π (coefficientRep G A) 0 oneZ
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • π (coefficientRep G A) 0 oneZ
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

theorem cupRingThm : ∀ (G A : Type u) [Group G] [Finite G] [Ring A] [MulSemiringAction G A],
    let V := coefficientRep G A
    let H : ℕ → Type u := fun n => groupCohomology V n
    ∃ S : DirectSum.GRing H,
      letI : DirectSum.GRing H := S
      (∃ z : groupCohomology.cocycles V 0,
        (∀ g, groupCohomology.iCocycles V 0 z g = (1 : A)) ∧
        groupCohomology.π V 0 z = GradedMonoid.GOne.one (A := H)) ∧
      (∀ (p q : ℕ) (x : groupCohomology.cocycles V p)
          (y : groupCohomology.cocycles V q),
        ∃ z : groupCohomology.cocycles V (p + q),
          (∀ g, groupCohomology.iCocycles V (p + q) z g =
            cupCochain (G := G) (A := A) (groupCohomology.iCocycles V p x)
              (groupCohomology.iCocycles V q y) g) ∧
          groupCohomology.π V (p + q) z =
            GradedMonoid.GMul.mul (A := H)
              (groupCohomology.π V p x) (groupCohomology.π V q y)) := by
  intro G A _ _ _ _ V H
  exact ⟨theRing, ⟨oneZ, fun g => by rw [iCoc_oneZ], rfl⟩,
    fun p q x y => ⟨cupZ x y, fun g => iCoc_cupZ x y g, (mulH_pi x y).symm⟩⟩

end OMA.S_mo_243061

theorem OMA.solution : type_of% @OMA.S_mo_243061.main := OMA.S_mo_243061.cupRingThm
