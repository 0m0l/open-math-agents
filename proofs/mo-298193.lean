import OMAStatements.S_mo_298193
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

open OMA.S_mo_298193
open scoped BigOperators Classical
namespace OMA.Proof298193
noncomputable section

variable {R G : Type} [CommRing R] [Group G]
variable (M : CoeffSys R G) (X : GSimplicialSet G)

local instance coeffAdd (H : Subgroup G) : AddCommGroup (M.obj H) := M.addCommGroup H
local instance coeffMod (H : Subgroup G) : Module R (M.obj H) := M.module H

private theorem faceMem (n) (i : Fin (n+2)) (s : X.simplex (n+1)) :
    ∀ h ∈ stab X (n+1) s, (1 : G)⁻¹ * h * 1 ∈ stab X n (X.face n i s) := by
  intro h hh
  change X.act (n+1) h s = s at hh
  change X.act n ((1 : G)⁻¹ * h * 1) (X.face n i s) = _
  rw [inv_one, one_mul, mul_one, ← X.face_act, hh]

private theorem actMem (n) (g : G) (s : X.simplex n) :
    ∀ h ∈ stab X n s, (g⁻¹)⁻¹ * h * g⁻¹ ∈ stab X n (X.act n g s) := by
  intro h hh
  change X.act n h s = s at hh
  change X.act n ((g⁻¹)⁻¹ * h * g⁻¹) (X.act n g s) = _
  rw [inv_inv, ← X.act_mul, mul_assoc (g * h), inv_mul_cancel, mul_one, X.act_mul, hh]

private def fterm (n) (i : Fin (n+2)) (s : X.simplex (n+1))
    (m : M.obj (stab X (n+1) s)) : PreBredonChain R G M X n :=
  DFinsupp.single (X.face n i s) (M.map 1 (faceMem X n i s) m)

private theorem pre_single (n) (s : X.simplex (n+1)) (m : M.obj (stab X (n+1) s)) :
    preBredonBoundary R G M X n (DFinsupp.single s m) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • fterm M X n i s m := by
  classical
  simp only [preBredonBoundary, DFinsupp.lsum_single, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, DFinsupp.lsingle_apply, fterm]

private theorem single_congr (n) {A : Subgroup G} {s t : X.simplex n} (e : s = t)
    (g : G) (hs : ∀ a ∈ A, g⁻¹*a*g ∈ stab X n s)
    (ht : ∀ a ∈ A, g⁻¹*a*g ∈ stab X n t) (m : M.obj A) :
    (DFinsupp.single s (M.map g hs m) : PreBredonChain R G M X n) =
      DFinsupp.single t (M.map g ht m) := by subst t; rfl

private theorem mk_act (n) (s : X.simplex n) (g : G) (m : M.obj (stab X n s)) :
    (orbitRelSubmodule R G M X n).mkQ (DFinsupp.single s m) =
      (orbitRelSubmodule R G M X n).mkQ
        (DFinsupp.single (X.act n g s) (M.map g⁻¹ (actMem X n g s) m)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨s,g,m,rfl⟩)

private theorem mk_face_act (n) (i : Fin (n+2)) (s : X.simplex (n+1))
    (g : G) (m : M.obj (stab X (n+1) s)) :
    (orbitRelSubmodule R G M X n).mkQ (fterm M X n i s m) =
    (orbitRelSubmodule R G M X n).mkQ
      (fterm M X n i (X.act (n+1) g s) (M.map g⁻¹ (actMem X (n+1) g s) m)) := by
  unfold fterm
  rw [mk_act M X n (X.face n i s) g]
  apply congrArg (orbitRelSubmodule R G M X n).mkQ
  rw [← M.map_comp, ← M.map_comp]
  simpa only [one_mul, mul_one] using
    (single_congr M X n (X.face_act n i g s).symm g⁻¹ _ _ m)

private def bd (n) : SingularBredonChain R G M X (n+1) →ₗ[R]
    SingularBredonChain R G M X n :=
  (orbitRelSubmodule R G M X (n+1)).liftQ
    ((orbitRelSubmodule R G M X n).mkQ.comp (preBredonBoundary R G M X n))
    (by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,g,m,rfl⟩
      change _ = 0
      simp only [LinearMap.comp_apply, map_sub, pre_single, map_sum, map_zsmul]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg ((-1 : ℤ)^i.val • ·) (mk_face_act M X n i s g m))

private theorem face_pair (n) (i j : Fin (n+2)) (h : i.val ≤ j.val)
    (s : X.simplex (n+2)) (m : M.obj (stab X (n+2) s)) :
    fterm M X n i (X.face (n+1) j.succ s)
      (M.map 1 (faceMem X (n+1) j.succ s) m) =
    fterm M X n j (X.face (n+1) i.castSucc s)
      (M.map 1 (faceMem X (n+1) i.castSucc s) m) := by
  unfold fterm
  rw [← M.map_comp, ← M.map_comp]
  exact single_congr M X _ (X.face_face n i j h s) _ _ _ m

private theorem pair_sum {A : Type} [AddCommGroup A] (n : ℕ)
    (a : Fin (n+2) → Fin (n+3) → A)
    (ha : ∀ i j : Fin (n+2), i.val ≤ j.val → a i j.succ = - a j i.castSucc) :
    (∑ i, ∑ j, a i j) = 0 := by
  let S : Finset (Fin (n+2) × Fin (n+3)) := Finset.univ.filter fun p => p.2.val ≤ p.1.val
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  apply Finset.sum_bij (fun p hp =>
    (Fin.castLT p.2 (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.1.isLt), p.1.succ))
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    simpa [S] using (show p.2.val < p.1.val + 1 by omega)
  · intro p hp q hq he
    exact Prod.ext (Fin.ext (by have := congrArg (fun z => z.2.val) he; simpa using this))
      (Fin.ext (congrArg (fun z => z.1.val) he))
  · intro p hp
    have hh : p.1.val < p.2.val := by simpa [S] using hp
    let j : Fin (n+2) := ⟨p.2.val - 1, by have := p.2.isLt; omega⟩
    refine ⟨(j, p.1.castSucc), ?_, Prod.ext rfl (Fin.ext ?_)⟩
    · simp [j]; omega
    · change p.2.val - 1 + 1 = p.2.val
      omega
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    exact (neg_eq_iff_eq_neg.mpr (ha (Fin.castLT p.2 (lt_of_le_of_lt hh p.1.isLt)) p.1 hh)).symm

private theorem pre_sq (n) (x : PreBredonChain R G M X (n+2)) :
    preBredonBoundary R G M X n (preBredonBoundary R G M X (n+1) x) = 0 := by
  have he : (preBredonBoundary R G M X n).comp (preBredonBoundary R G M X (n+1)) = 0 := by
    apply DFinsupp.lhom_ext
    intro s m
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, pre_single, map_sum, map_zsmul]
    unfold fterm
    simp only [pre_single, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply pair_sum
    intro i j hij
    change (-1 : ℤ)^j.succ.val • ((-1 : ℤ)^i.val • fterm M X n i _
      (M.map 1 (faceMem X (n+1) j.succ s) m)) =
      -((-1 : ℤ)^i.castSucc.val • ((-1 : ℤ)^j.val • fterm M X n j _
      (M.map 1 (faceMem X (n+1) i.castSucc s) m)))
    rw [face_pair M X n i j hij]
    simp only [Fin.val_succ, Fin.val_castSucc, smul_smul, pow_succ]
    rw [show (-1 : ℤ)^j.val * (-1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring,
      neg_smul]
  exact DFunLike.congr_fun he x

private def bredon : ChainComplexR R where
  obj n := SingularBredonChain R G M X n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d := bd M X
  d_sq n x := by
    obtain ⟨y, rfl⟩ := (orbitRelSubmodule R G M X (n+2)).mkQ_surjective x
    change (orbitRelSubmodule R G M X n).mkQ
      (preBredonBoundary R G M X n (preBredonBoundary R G M X (n+1) y)) = 0
    rw [pre_sq, map_zero]

section Orbit
variable (H : Subgroup G)
private abbrev orb := orbitSimplicialSet G H
private abbrev pt (g : G) : (orb H).simplex 0 := Quotient.mk (leftCosetSetoid G H) g

private def rep (n) (s : (orb H).simplex n) : G := Quotient.out s

private theorem rep_eq (n) (s : (orb H).simplex n) : pt H (rep H n s) = s :=
  Quotient.out_eq s

private theorem stab_pt : stab (orb H) 0 (pt H 1) = H := by
  ext g
  change (pt H (g * 1) = pt H 1) ↔ _
  rw [mul_one, eq_comm]
  constructor
  · intro h
    have hh : (1 : G)⁻¹ * g ∈ H := Quotient.exact h
    simpa using hh
  · intro h
    exact Quotient.sound (show (1 : G)⁻¹ * g ∈ H by simpa using h)

private theorem rep_act (n) (s : (orb H).simplex n) :
    (orb H).act n (rep H n s) (pt H 1) = s := by
  change pt H (rep H n s * 1) = s
  rw [mul_one]
  exact rep_eq H n s

private theorem out_mem (n) (s : (orb H).simplex n) :
    ∀ a ∈ stab (orb H) n s, (rep H n s)⁻¹ * a * rep H n s ∈ H := by
  intro a ha
  change (orb H).act n a s = s at ha
  have he : pt H (a * rep H n s) = pt H (rep H n s) := by
    change (orb H).act n a (pt H (rep H n s)) = _
    rw [rep_eq, ha]
  have hm : (rep H n s)⁻¹ * (a * rep H n s) ∈ H := Quotient.exact he.symm
  simpa only [mul_assoc] using hm

private def orbitEval (n) : PreBredonChain R G M (orb H) n →ₗ[R] M.obj H :=
  DFinsupp.lsum R fun s => M.map (rep H n s) (out_mem H n s)

private theorem out_compat (n) (s : (orb H).simplex n) (g : G) :
    (rep H n s)⁻¹ * (g⁻¹ * rep H n ((orb H).act n g s)) ∈ H := by
  have he : pt H (g * rep H n s) =
      pt H (rep H n ((orb H).act n g s)) := by
    change (orb H).act n g (pt H (rep H n s)) = _
    rw [rep_eq, rep_eq]
  have hm : (g * rep H n s)⁻¹ * rep H n ((orb H).act n g s) ∈ H :=
    Quotient.exact he
  simpa [mul_assoc] using hm

private def orbitEvalQ (n) : SingularBredonChain R G M (orb H) n →ₗ[R] M.obj H :=
  (orbitRelSubmodule R G M (orb H) n).liftQ (orbitEval M H n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,g,m,rfl⟩
    change orbitEval M H n _ = 0
    simp only [map_sub, orbitEval, DFinsupp.lsum_single, sub_eq_zero]
    rw [← M.map_comp]
    exact M.map_coset _ _ _ _ (out_compat H n s g) m)

private def toPt : M.obj H →ₗ[R] M.obj (stab (orb H) 0 (pt H 1)) :=
  M.map 1 (by rw [stab_pt]; simp)

private theorem eval_toPt (m : M.obj H) :
    orbitEval M H 0 (DFinsupp.single (pt H 1) (toPt M H m)) = m := by
  change (DFinsupp.lsum R (fun s : (orb H).simplex 0 => M.map (rep H 0 s) (out_mem H 0 s))) _ = _
  rw [DFinsupp.lsum_single, toPt, ← M.map_comp]
  calc
    _ = M.map (H := H) (K := H) 1 (fun h hh => by simpa using hh) m := by
      apply M.map_coset
      simp only [one_mul, mul_one]
      simpa using H.inv_mem (Quotient.exact (rep_eq H 0 (pt H 1)).symm :
        (1 : G)⁻¹ * rep H 0 (pt H 1) ∈ H)
    _ = m := M.map_id H m

private theorem repToPt (s : (orb H).simplex 0) (m : M.obj (stab (orb H) 0 s)) :
    (orbitRelSubmodule R G M (orb H) 0).mkQ (DFinsupp.single s m) =
      (orbitRelSubmodule R G M (orb H) 0).mkQ
        (DFinsupp.single (pt H 1) (toPt M H (orbitEval M H 0 (DFinsupp.single s m)))) := by
  have he : (orb H).act 0 (rep H 0 s)⁻¹ s = pt H 1 := by
    calc
      _ = (orb H).act 0 (rep H 0 s)⁻¹ ((orb H).act 0 (rep H 0 s) (pt H 1)) :=
        congrArg ((orb H).act 0 (rep H 0 s)⁻¹) (rep_act H 0 s).symm
      _ = _ := by rw [← (orb H).act_mul, inv_mul_cancel, (orb H).act_one]
  rw [mk_act M (orb H) 0 s (rep H 0 s)⁻¹, orbitEval, DFinsupp.lsum_single]
  unfold toPt
  rw [← M.map_comp]
  apply congrArg (orbitRelSubmodule R G M (orb H) 0).mkQ
  simpa only [inv_inv, mul_one] using
    (single_congr M (orb H) 0 he (rep H 0 s) _ _ m)

private def orbitEquiv : SingularBredonChain R G M (orb H) 0 ≃ₗ[R] M.obj H := by
  let f := orbitEvalQ M H 0
  let g : M.obj H →ₗ[R] SingularBredonChain R G M (orb H) 0 :=
    (orbitRelSubmodule R G M (orb H) 0).mkQ.comp ((DFinsupp.lsingle (M := fun s : (orb H).simplex 0 => M.obj (stab (orb H) 0 s)) (pt H 1)).comp (toPt M H))
  have hg : g.comp (orbitEval M H 0) = (orbitRelSubmodule R G M (orb H) 0).mkQ := by
    apply DFinsupp.lhom_ext
    intro s m
    exact (repToPt M H s m).symm
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · apply Function.LeftInverse.injective (g := g)
    intro x
    obtain ⟨y, rfl⟩ := (orbitRelSubmodule R G M (orb H) 0).mkQ_surjective x
    exact DFunLike.congr_fun hg y
  · intro m
    exact ⟨g m, eval_toPt M H m⟩

private theorem orbit_bd (n) (x : SingularBredonChain R G M (orb H) (n+1)) :
    bd M (orb H) n x = if Even (n+2) then 0 else x := by
  with_unfolding_all
   have he : preBredonBoundary R G M (orb H) n =
       (∑ i : Fin (n+2), (-1 : ℤ)^i.val) •
         (LinearMap.id : PreBredonChain R G M (orb H) n →ₗ[R] _) := by
     apply DFinsupp.lhom_ext
     intro s m
     rw [pre_single]
     change _ = (∑ i : Fin (n+2), (-1 : ℤ)^i.val) •
       (DFinsupp.single s m : PreBredonChain R G M (orb H) n)
     rw [Finset.sum_smul]
     apply Finset.sum_congr rfl
     intro i hi
     have hm : M.map (H := stab (orb H) n s) (K := stab (orb H) n s) 1
         (faceMem (orb H) n i s) m = m := M.map_id _ _
     change (-1 : ℤ)^i.val • (DFinsupp.single s (M.map 1 (faceMem (orb H) n i s) m) :
       PreBredonChain R G M (orb H) n) = _
     exact congrArg (fun z : M.obj (stab (orb H) n s) =>
       (-1 : ℤ)^i.val • (DFinsupp.single s z : PreBredonChain R G M (orb H) n)) hm
   obtain ⟨y, rfl⟩ := (orbitRelSubmodule R G M (orb H) (n+1)).mkQ_surjective x
   change (orbitRelSubmodule R G M (orb H) n).mkQ
     (preBredonBoundary R G M (orb H) n y) = _
   rw [he, Fin.sum_neg_one_pow]
   split_ifs with h
   · rw [zero_smul]
     exact map_zero (orbitRelSubmodule R G M (orb H) n).mkQ
   · rw [one_smul]
     rfl

end Orbit

section Filtration
variable {R : Type} [CommRing R]

local instance chainAdd (C : ChainComplexR R) (n : ℕ) : AddCommGroup (C.obj n) := C.addCommGroup n
local instance chainMod (C : ChainComplexR R) (n : ℕ) : Module R (C.obj n) := C.module n

private def cycles (C : ChainComplexR R) : ∀ n, Submodule R (C.obj n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (C.d n)

private theorem d_cycle (C : ChainComplexR R) (n) (x : C.obj (n+1)) :
    C.d n x ∈ cycles C n := by
  cases n with
  | zero => trivial
  | succ n => exact C.d_sq n x

private def below (FC : FilteredChainComplex R) (k : ℤ) :
    ∀ n, Submodule R (FC.C.obj n)
  | 0 => ⊤
  | n+1 => (FC.F k n).comap (FC.C.d n)

private theorem cycles_below (FC : FilteredChainComplex R) (k : ℤ) (n : ℕ) :
    cycles FC.C n ≤ below FC k n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    intro x hx
    change FC.C.d n x = 0 at hx
    change FC.C.d n x ∈ FC.F k n
    rw [hx]
    exact (FC.F k n).zero_mem

private theorem below_mono (FC : FilteredChainComplex R) {k l : ℤ} (h : k ≤ l) (n : ℕ) :
    below FC k n ≤ below FC l n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact Submodule.comap_mono (FC.F_mono h n)

private theorem rel_iff (FC : FilteredChainComplex R) (n) (x : FC.C.obj n) :
    x ∈ RelCycle FC n ↔ x ∈ FC.F n n ∧ x ∈ below FC ((n : ℤ)-1) n := by
  cases n with
  | zero => exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
  | succ n =>
    have he : ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) := by omega
    rw [he]
    exact Iff.rfl

private theorem step (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (k n : ℕ) (hne : k ≠ n) (x : FC.C.obj n)
    (hx : x ∈ FC.F k n) (hb : x ∈ below FC ((k : ℤ)-1) n) :
    ∃ y ∈ FC.F k (n+1), x - FC.C.d n y ∈ FC.F ((k : ℤ)-1) n := by
  cases n with
  | zero => exact hv.1 k hne x hx
  | succ n => exact hv.2 k n hne.symm x hx hb

private theorem descend (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (n a : ℕ) (b : ℤ) (hb : -1 ≤ b)
    (hne : ∀ k : ℕ, b < k → k ≤ a → k ≠ n)
    (x : FC.C.obj n) (hx : x ∈ FC.F a n) (hxb : x ∈ below FC b n) :
    ∃ y ∈ FC.F a (n+1), x - FC.C.d n y ∈ FC.F b n := by
  induction a generalizing x with
  | zero =>
    by_cases h : (0 : ℤ) ≤ b
    · exact ⟨0, (FC.F 0 (n+1)).zero_mem, by simpa using FC.F_mono h n hx⟩
    · obtain ⟨y, hy, hz⟩ := step FC hv 0 n (hne 0 (by omega) (by omega)) x hx
        (below_mono FC (by omega) n hxb)
      exact ⟨y, hy, FC.F_mono (by omega) n hz⟩
  | succ a ih =>
    by_cases h : ((a+1 : ℕ) : ℤ) ≤ b
    · exact ⟨0, (FC.F (a+1 : ℕ) (n+1)).zero_mem, by simpa using FC.F_mono h n hx⟩
    · obtain ⟨y, hy, hz⟩ := step FC hv (a+1) n (hne (a+1) (by omega) (by omega)) x hx
        (below_mono FC (by omega) n hxb)
      have hz' : x - FC.C.d n y ∈ FC.F a n := FC.F_mono (by omega) n hz
      have hzb : x - FC.C.d n y ∈ below FC b n :=
        (below FC b n).sub_mem hxb (cycles_below FC b n (d_cycle FC.C n y))
      obtain ⟨w, hw, hw'⟩ := ih (fun k hkb hka => hne k hkb (by omega)) _ hz' hzb
      exact ⟨y+w, (FC.F (a+1 : ℕ) (n+1)).add_mem hy (FC.F_mono (by omega) _ hw),
        by simpa only [map_add, sub_sub] using hw'⟩

private theorem killBelow (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (n : ℕ) (k : ℤ) (hk : k < n) (x : FC.C.obj n) (hx : x ∈ FC.F k n)
    (hz : x ∈ cycles FC.C n) :
    ∃ y ∈ FC.F k (n+1), FC.C.d n y = x := by
  by_cases hn : k < 0
  · have he : x = 0 := by
      rwa [FC.F_neg k hn, Submodule.mem_bot] at hx
    exact ⟨0, (FC.F k (n+1)).zero_mem, by rw [he, map_zero]⟩
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    obtain ⟨y, hy, he⟩ := descend FC hv n a (-1) (by omega)
      (fun l _ hl => by omega) x hx (cycles_below FC (-1) n hz)
    rw [FC.F_neg (-1) (by omega), Submodule.mem_bot, sub_eq_zero] at he
    exact ⟨y, hy, he.symm⟩

private def cellPre (FC : FilteredChainComplex R) (n) :
    RelCycle FC (n+1) →ₗ[R] RelCycle FC n :=
  ((FC.C.d n).domRestrict (RelCycle FC (n+1))).codRestrict _ (by
    intro x
    apply (rel_iff FC n _).2
    have hx := (rel_iff FC (n+1) x.val).1 x.prop
    exact ⟨FC.F_mono (by omega) n hx.2, cycles_below FC _ _ (d_cycle FC.C n x.val)⟩)

private theorem relBoundary_iff (FC : FilteredChainComplex R) (n) (x : RelCycle FC n) :
    x ∈ RelBoundary FC n ↔
      ∃ y ∈ FC.F n (n+1), ∃ z ∈ FC.F ((n : ℤ)-1) n, FC.C.d n y + z = x.val := by
  change x.val ∈ LinearMap.range ((FC.C.d n).domRestrict (FC.F n (n+1))) ⊔
    FC.F ((n : ℤ)-1) n ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y,rfl⟩, z, hz, he⟩
    exact ⟨y.val,y.prop,z,hz,he⟩
  · rintro ⟨y,hy,z,hz,he⟩
    exact ⟨FC.C.d n y, ⟨⟨y,hy⟩,rfl⟩,z,hz,he⟩

private def cellD (FC : FilteredChainComplex R) (n) :
    CellularChain FC (n+1) →ₗ[R] CellularChain FC n :=
  (RelBoundary FC (n+1)).liftQ ((RelBoundary FC n).mkQ.comp (cellPre FC n)) (by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).2
    obtain ⟨y, hy, z, hz, he⟩ := (relBoundary_iff FC (n+1) x).1 hx
    refine (relBoundary_iff FC n _).2 ⟨z, FC.F_mono (by omega) _ hz, 0,
      (FC.F ((n : ℤ)-1) n).zero_mem, ?_⟩
    change FC.C.d n z + 0 = FC.C.d n x.val
    rw [← he, map_add, FC.C.d_sq, zero_add, add_zero])

private def cell (FC : FilteredChainComplex R) : ChainComplexR R where
  obj := CellularChain FC
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d := cellD FC
  d_sq n x := by
    obtain ⟨y,rfl⟩ := (RelBoundary FC (n+2)).mkQ_surjective x
    change (RelBoundary FC n).mkQ (cellPre FC n (cellPre FC (n+1) y)) = 0
    rw [show cellPre FC n (cellPre FC (n+1) y) = 0 from Subtype.ext (FC.C.d_sq n y.val), map_zero]

private def boundaries (C : ChainComplexR R) (n) : Submodule R (cycles C n) :=
  (LinearMap.range (C.d n)).comap (cycles C n).subtype

private abbrev hq (C : ChainComplexR R) (n) := cycles C n ⧸ boundaries C n

private def sameQuot {A B D : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] B) (g : A →ₗ[R] D) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (he : LinearMap.ker f = LinearMap.ker g) : B ≃ₗ[R] D :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hg))

private def homEquiv (C : ChainComplexR R) (n : ℕ) :
    letI : AddCommGroup (Homology C n) := by cases n <;> exact inferInstance
    letI : Module R (Homology C n) := by cases n <;> exact inferInstance
    hq C n ≃ₗ[R] Homology C n := by
  cases n with
  | succ n => exact LinearEquiv.refl R _
  | zero =>
    let f := (boundaries C 0).mkQ
    let g := (LinearMap.range (C.d 0)).mkQ.comp (cycles C 0).subtype
    apply sameQuot f g (boundaries C 0).mkQ_surjective
    · intro z
      obtain ⟨x, rfl⟩ := (LinearMap.range (C.d 0)).mkQ_surjective z
      exact ⟨⟨x, trivial⟩, rfl⟩
    · ext x
      change (Submodule.Quotient.mk x : hq C 0) = 0 ↔
        (Submodule.Quotient.mk x.val : Homology C 0) = 0
      exact (Submodule.Quotient.mk_eq_zero (boundaries C 0)).trans
        (Submodule.Quotient.mk_eq_zero (LinearMap.range (C.d 0)) (x := x.val)).symm

private theorem cell_mk_cycle (FC : FilteredChainComplex R) (n) {x : RelCycle FC n}
    (hx : x.val ∈ cycles FC.C n) :
    (RelBoundary FC n).mkQ x ∈ cycles (cell FC) n := by
  cases n with
  | zero => trivial
  | succ n =>
    change FC.C.d n x.val = 0 at hx
    change (RelBoundary FC n).mkQ (cellPre FC n x) = 0
    rw [show cellPre FC n x = 0 from Subtype.ext hx, map_zero]

private theorem cell_same (FC : FilteredChainComplex R) (n) {x y : RelCycle FC n}
    (he : x.val - y.val ∈ FC.F ((n : ℤ)-1) n) :
    (RelBoundary FC n).mkQ x = (RelBoundary FC n).mkQ y :=
  (Submodule.Quotient.eq _).2 (Submodule.mem_sup_right he)

private theorem cell_cycle_rep (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (n : ℕ) (x : RelCycle FC n) (hx : (RelBoundary FC n).mkQ x ∈ cycles (cell FC) n) :
    ∃ y : RelCycle FC n, y.val ∈ cycles FC.C n ∧
      (RelBoundary FC n).mkQ y = (RelBoundary FC n).mkQ x := by
  cases n with
  | zero => exact ⟨x, trivial, rfl⟩
  | succ n =>
    change (RelBoundary FC n).mkQ (cellPre FC n x) = 0 at hx
    have hm := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨y, hy, z, hz, he⟩ := (relBoundary_iff FC n _).1 hm
    change FC.C.d n y + z = FC.C.d n x.val at he
    have he' : FC.C.d n (x.val - y) = z := by rw [map_sub, ← he, add_sub_cancel_left]
    have hzc : z ∈ cycles FC.C n := he' ▸ d_cycle FC.C n (x.val-y)
    obtain ⟨w, hw, hwd⟩ := killBelow FC hv n ((n : ℤ)-1) (by omega) z hz hzc
    have hw' : w ∈ FC.F n (n+1) := FC.F_mono (by omega) _ hw
    have hsum : y+w ∈ FC.F n (n+1) := (FC.F n (n+1)).add_mem hy hw'
    let u := x.val - (y+w)
    have hu : u ∈ cycles FC.C (n+1) := by
      change FC.C.d n (x.val - (y+w)) = 0
      rw [map_sub, map_add, hwd, he, sub_self]
    have huf : u ∈ FC.F (n+1 : ℕ) (n+1) :=
      (FC.F (n+1 : ℕ) (n+1)).sub_mem ((rel_iff FC _ _).1 x.prop).1
        (FC.F_mono (by omega) _ hsum)
    refine ⟨⟨u, (rel_iff FC _ _).2 ⟨huf, cycles_below FC _ _ hu⟩⟩, hu, cell_same FC _ ?_⟩
    change x.val - (y+w) - x.val ∈ FC.F (((n+1 : ℕ) : ℤ)-1) (n+1)
    rw [show x.val - (y+w) - x.val = -(y+w) by abel]
    exact (FC.F _ _).neg_mem (FC.F_mono (by omega) _ hsum)

private theorem lower_cycle (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (n : ℕ) (x : cycles FC.C n) :
    ∃ y : FC.C.obj (n+1), x.val - FC.C.d n y ∈ FC.F n n := by
  obtain ⟨a, ha⟩ := FC.F_exhaustive n x.val
  obtain ⟨y, _, hy⟩ := descend FC hv n a n (by omega) (fun k hk _ => by omega)
    x.val ha (cycles_below FC n n x.prop)
  exact ⟨y,hy⟩

private theorem boundary_compare (FC : FilteredChainComplex R) (hv : CellularVanishing FC)
    (n : ℕ) (x : RelCycle FC n) (hx : x.val ∈ cycles FC.C n) :
    (∃ y, FC.C.d n y = x.val) ↔
      ∃ q, cellD FC n q = (RelBoundary FC n).mkQ x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha⟩ := FC.F_exhaustive (n+1) y
    have hbelow : y ∈ below FC n (n+1) := by
      change FC.C.d n y ∈ FC.F n n
      rw [hy]
      exact ((rel_iff FC n _).1 x.prop).1
    obtain ⟨w,_,hw⟩ := descend FC hv (n+1) a (n+1 : ℕ) (by omega)
      (fun k hk _ => by omega) y ha (below_mono FC (by omega) _ hbelow)
    have hd : FC.C.d n (y - FC.C.d (n+1) w) = x.val := by
      rw [map_sub, FC.C.d_sq, sub_zero, hy]
    have hr : y - FC.C.d (n+1) w ∈ RelCycle FC (n+1) := by
      apply (rel_iff FC _ _).2
      refine ⟨hw, ?_⟩
      change FC.C.d n (y - FC.C.d (n+1) w) ∈ FC.F (((n+1 : ℕ) : ℤ)-1) n
      rw [hd]
      exact FC.F_mono (by omega) _ ((rel_iff FC n _).1 x.prop).1
    refine ⟨(RelBoundary FC (n+1)).mkQ ⟨_,hr⟩, ?_⟩
    exact congrArg (RelBoundary FC n).mkQ (Subtype.ext hd)
  · rintro ⟨q,hq⟩
    obtain ⟨y,rfl⟩ := (RelBoundary FC (n+1)).mkQ_surjective q
    have hm : x - cellPre FC n y ∈ RelBoundary FC n :=
      (Submodule.Quotient.eq _).1 hq.symm
    obtain ⟨w, _, z, hz, he⟩ := (relBoundary_iff FC n _).1 hm
    change FC.C.d n w + z = x.val - FC.C.d n y.val at he
    have hz' : z = x.val - FC.C.d n y.val - FC.C.d n w := by
      rw [← he, add_sub_cancel_left]
    have hzc : z ∈ cycles FC.C n := by
      rw [hz']
      exact (cycles FC.C n).sub_mem ((cycles FC.C n).sub_mem hx (d_cycle FC.C n _))
        (d_cycle FC.C n _)
    obtain ⟨v, _, hv'⟩ := killBelow FC hv n ((n : ℤ)-1) (by omega) z hz hzc
    refine ⟨y.val+w+v, ?_⟩
    rw [map_add, map_add, hv', add_assoc, he]
    abel

private abbrev source (FC : FilteredChainComplex R) (n) : Submodule R (FC.C.obj n) :=
  cycles FC.C n ⊓ FC.F n n

private def srcRel (FC : FilteredChainComplex R) (n) : source FC n →ₗ[R] RelCycle FC n :=
  Submodule.inclusion fun x hx => (rel_iff FC n x).2 ⟨hx.2, cycles_below FC _ _ hx.1⟩

private def cmpAbs (FC : FilteredChainComplex R) (n) : source FC n →ₗ[R] hq FC.C n :=
  (boundaries FC.C n).mkQ.comp (Submodule.inclusion inf_le_left)

private def cmpCell (FC : FilteredChainComplex R) (n) : source FC n →ₗ[R] hq (cell FC) n :=
  (boundaries (cell FC) n).mkQ.comp
    (((RelBoundary FC n).mkQ.comp (srcRel FC n)).codRestrict _ fun x =>
      cell_mk_cycle FC n x.prop.1)

private def cmpEquiv (FC : FilteredChainComplex R) (hv : CellularVanishing FC) (n : ℕ) :
    hq (cell FC) n ≃ₗ[R] hq FC.C n := by
  apply sameQuot (cmpCell FC n) (cmpAbs FC n)
  · intro z
    obtain ⟨c,rfl⟩ := (boundaries (cell FC) n).mkQ_surjective z
    obtain ⟨x,hx⟩ := (RelBoundary FC n).mkQ_surjective c.val
    have hc : (RelBoundary FC n).mkQ x ∈ cycles (cell FC) n := hx.symm ▸ c.prop
    obtain ⟨y,hy,he⟩ := cell_cycle_rep FC hv n x hc
    let w : source FC n := ⟨y.val, hy, ((rel_iff FC n _).1 y.prop).1⟩
    refine ⟨w, congrArg (boundaries (cell FC) n).mkQ (Subtype.ext ?_)⟩
    exact he.trans hx
  · intro z
    obtain ⟨x,rfl⟩ := (boundaries FC.C n).mkQ_surjective z
    obtain ⟨y,hy⟩ := lower_cycle FC hv n x
    let w : source FC n :=
      ⟨x.val - FC.C.d n y, (cycles FC.C n).sub_mem x.prop (d_cycle FC.C n y), hy⟩
    refine ⟨w,(Submodule.Quotient.eq _).2 ?_⟩
    change ∃ v, FC.C.d n v = x.val - FC.C.d n y - x.val
    refine ⟨-y, ?_⟩
    rw [map_neg]
    abel
  · ext x
    let y : cycles (cell FC) n :=
      ⟨(RelBoundary FC n).mkQ (srcRel FC n x), cell_mk_cycle FC n x.prop.1⟩
    let z : cycles FC.C n := ⟨x.val,x.prop.1⟩
    change (Submodule.Quotient.mk y : hq (cell FC) n) = 0 ↔
      (Submodule.Quotient.mk z : hq FC.C n) = 0
    exact (Submodule.Quotient.mk_eq_zero (boundaries (cell FC) n)).trans
      ((boundary_compare FC hv n (srcRel FC n x) x.prop.1).symm.trans
        (Submodule.Quotient.mk_eq_zero (boundaries FC.C n) (x := z)).symm)

section OrbitHomology
variable (H : Subgroup G)

private theorem orbit_range_zero : LinearMap.range (bd M (orb H) 0) = ⊥ := by
  apply le_antisymm _ bot_le
  rintro z ⟨x,rfl⟩
  exact (Submodule.mem_bot _).2 ((orbit_bd M H 0 x).trans (if_pos (by decide)))

private theorem orbitHpos (n : ℕ) (z : Homology (bredon M (orb H)) (n+1)) : z = 0 := by
  let C := bredon M (orb H)
  let B := (LinearMap.range (C.d (n+1))).comap (LinearMap.ker (C.d n)).subtype
  obtain ⟨x,rfl⟩ := B.mkQ_surjective z
  apply (Submodule.Quotient.mk_eq_zero _).2
  change ∃ y, C.d (n+1) y = x.val
  by_cases h : Even (n+2)
  · have h' : ¬ Even (n+1+2) := by
      simp only [Nat.even_iff] at h ⊢
      omega
    exact ⟨x.val, (orbit_bd M H (n+1) x.val).trans (if_neg h')⟩
  · have hx : bd M (orb H) n x.val = 0 := x.prop
    have hz : x.val = 0 := (if_neg h).symm.trans ((orbit_bd M H n x.val).symm.trans hx)
    exact ⟨0, (map_zero (C.d (n+1))).trans hz.symm⟩

end OrbitHomology
end Filtration

end
end OMA.Proof298193

open OMA.Proof298193 in
theorem OMA.solution : type_of% @OMA.S_mo_298193.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ G _ M X
    exact ⟨bredon M X, fun _ => rfl, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  · intro R _ G _ H M
    letI := M.addCommGroup H
    letI := M.module H
    refine ⟨bredon M (orb H), fun _ => rfl, fun _ _ => ⟨rfl,rfl,rfl⟩,
      ?_, orbitHpos M H⟩
    exact ⟨((LinearMap.range (bd M (orb H) 0)).quotEquivOfEqBot
      (orbit_range_zero M H)).trans (orbitEquiv M H)⟩
  · intro R _ FC hv
    refine ⟨cell FC, fun _ => rfl, ?_, ?_, ?_⟩
    · intro k x
      exact ⟨rfl,rfl,(cellPre FC k x).prop,rfl⟩
    · exact ⟨(homEquiv (cell FC) 0).symm.trans
        ((cmpEquiv FC hv 0).trans (homEquiv FC.C 0))⟩
    · intro n
      exact ⟨(homEquiv (cell FC) (n+1)).symm.trans
        ((cmpEquiv FC hv (n+1)).trans (homEquiv FC.C (n+1)))⟩
