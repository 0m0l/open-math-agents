import OMAStatements.S_arxiv_2611_22801
import Mathlib

open OMA.S_arxiv_2611_22801

namespace Proof_2611_22801

private lemma prodVars_ne_zero (k : ℕ) (m : Fin k → ℕ) : prodVars k m ≠ 0 := by
  classical
  simp only [prodVars]
  exact Finset.prod_ne_zero_iff.mpr fun x _ => MvPolynomial.X_ne_zero x

private lemma powers_le_nzd (k : ℕ) (m : Fin k → ℕ) :
    Submonoid.powers (prodVars k m) ≤ nonZeroDivisors (MvPolynomial (Coord k m) ℂ) := by
  intro x hx
  rcases hx with ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (prodVars_ne_zero k m))

private lemma algebraMap_laurent_injective (k : ℕ) (m : Fin k → ℕ) :
    Function.Injective (algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m)) :=
  IsLocalization.injective (LaurentRing k m) (powers_le_nzd k m)

private lemma laurent_isDomain (k : ℕ) (m : Fin k → ℕ) : IsDomain (LaurentRing k m) :=
  IsLocalization.isDomain_localization (powers_le_nzd k m)

private lemma rename_prodVars {k : ℕ} {m : Fin k → ℕ} (σ : WeylGrp k m) :
    MvPolynomial.rename (wAct σ) (prodVars k m) = prodVars k m := by
  simp only [prodVars, map_prod, MvPolynomial.rename_X]
  exact Equiv.prod_comp (wAct σ) (fun x : Coord k m => MvPolynomial.X x)

private lemma eval_eq_zero_of_torus_fin :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℂ),
      (∀ z : Fin n → ℂˣ, MvPolynomial.eval (fun i => (z i : ℂ)) p = 0) → p = 0
  | 0, p, h => by
    have hev := h fun i => i.elim0
    rw [MvPolynomial.eq_C_of_isEmpty p] at hev ⊢
    simp only [MvPolynomial.eval_C] at hev
    rw [hev, map_zero]
  | n + 1, p, h => by
    apply (MvPolynomial.finSuccEquiv ℂ n).injective
    rw [map_zero]
    apply Polynomial.ext
    intro d
    rw [Polynomial.coeff_zero]
    apply eval_eq_zero_of_torus_fin n
    intro z
    let q : Polynomial ℂ :=
      (MvPolynomial.finSuccEquiv ℂ n p).map (MvPolynomial.eval (fun i => (z i : ℂ)))
    have hq_zero : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot q
      have hsub : Set.range (fun c : ℕ => ((c + 1 : ℕ) : ℂ)) ⊆ { x : ℂ | q.IsRoot x } := by
        rintro _ ⟨c, rfl⟩
        show q.eval ((c + 1 : ℕ) : ℂ) = 0
        let u : ℂˣ := Units.mk0 ((c + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c))
        have hv := h (Fin.cons (α := fun _ => ℂˣ) u z)
        have hrel : q.eval ((c + 1 : ℕ) : ℂ) =
            MvPolynomial.eval (fun i => ((Fin.cons (α := fun _ => ℂˣ) u z i : ℂˣ) : ℂ)) p := by
          simp only [q, Polynomial.eval_map]
          have := MvPolynomial.eval_eq_eval_mv_eval' (fun i => (z i : ℂ)) ((c + 1 : ℕ) : ℂ) p
          have hfn : Fin.cons (α := fun _ => ℂ) ((c + 1 : ℕ) : ℂ) (fun i => (z i : ℂ)) =
              fun i => ((Fin.cons (α := fun _ => ℂˣ) u z i : ℂˣ) : ℂ) := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [u]
          rw [Polynomial.eval₂_eq_eval_map]
          have h1 := this.symm
          rw [hfn] at h1
          exact h1
        exact hrel.trans hv
      exact Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b hab => by
        have := Nat.cast_injective (R := ℂ) hab; omega)
    have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff d) hq_zero
    simpa [q, Polynomial.coeff_map] using hcoeff

private lemma eval_eq_zero_of_torus {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ)
    (h : ∀ z : σ → ℂˣ, MvPolynomial.eval (fun x => (z x : ℂ)) p = 0) : p = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  apply (MvPolynomial.renameEquiv ℂ e).injective
  rw [map_zero]
  apply eval_eq_zero_of_torus_fin
  intro z
  change MvPolynomial.eval (fun i => (z i : ℂ)) (MvPolynomial.rename e p) = 0
  rw [MvPolynomial.eval_rename]
  exact h (z ∘ e)

private noncomputable def substUV {σ : Type*} [DecidableEq σ] (u v : σ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval fun w => if w = u then MvPolynomial.X v else MvPolynomial.X w

private lemma eval_substUV {σ : Type*} [DecidableEq σ] (u v : σ) (z : σ → ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (substUV u v p) = MvPolynomial.eval (Function.update z u (z v)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [substUV]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p w hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [substUV, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    by_cases hw : w = u <;> simp [hw, Function.update]

private lemma substUV_comp_rename_swap_gen {σ : Type*} [d1 : DecidableEq σ] (d2 : DecidableEq σ)
    (u v : σ) (p : MvPolynomial σ ℂ) :
    substUV u v (MvPolynomial.rename (@Equiv.swap σ d2 u v) p) = substUV u v p := by
  have hd : d1 = d2 := Subsingleton.elim _ _
  subst hd
  have h : (substUV u v).comp (MvPolynomial.rename (Equiv.swap u v)) = substUV u v := by
    apply MvPolynomial.algHom_ext
    intro w
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, substUV, MvPolynomial.aeval_X]
    by_cases h1 : w = u
    · subst h1; simp [Equiv.swap_apply_left]
    · by_cases h2 : w = v
      · subst h2; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1]
  exact congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ => f p) h

private lemma dvd_of_substUV_eq_zero {σ : Type*} [DecidableEq σ] {u v : σ} (hne : u ≠ v)
    {p : MvPolynomial σ ℂ} (h0 : substUV u v p = 0) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℂ) ∣ p := by
  let S := { w : σ // w ≠ u }
  let e : σ ≃ Option S :=
    { toFun := fun w => if h : w = u then none else some ⟨w, h⟩
      invFun := fun o => o.elim u Subtype.val
      left_inv := fun w => by by_cases h : w = u <;> simp [h]
      right_inv := fun o => by cases o with | none => simp | some s => simp [s.property] }
  let φ : MvPolynomial σ ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial S ℂ) :=
    (MvPolynomial.renameEquiv ℂ e).trans (MvPolynomial.optionEquivLeft ℂ S)
  let proj : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial S ℂ :=
    MvPolynomial.aeval fun w =>
      if h : w = u then MvPolynomial.X ⟨v, hne.symm⟩ else MvPolynomial.X ⟨w, h⟩
  have hcomp : (Polynomial.evalRingHom (MvPolynomial.X ⟨v, hne.symm⟩)).comp φ.toRingHom =
      proj.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, proj]
    · intro w
      change Polynomial.eval (MvPolynomial.X ⟨v, hne.symm⟩) (φ (MvPolynomial.X w)) = proj (MvPolynomial.X w)
      simp only [φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        proj, MvPolynomial.aeval_X, e, Equiv.coe_fn_mk]
      by_cases h : w = u <;> simp [h, MvPolynomial.optionEquivLeft_X_none,
        MvPolynomial.optionEquivLeft_X_some]
  have hfactor : proj = proj.comp (substUV u v) := by
    apply MvPolynomial.algHom_ext
    intro w
    simp only [AlgHom.comp_apply, substUV, MvPolynomial.aeval_X, proj]
    by_cases h : w = u
    · simp [h, hne.symm]
    · simp [h]
  have hroot : Polynomial.IsRoot (φ p) (MvPolynomial.X ⟨v, hne.symm⟩) := by
    show Polynomial.eval (MvPolynomial.X ⟨v, hne.symm⟩) (φ p) = 0
    have h1 := congrArg (fun f : MvPolynomial σ ℂ →+* MvPolynomial S ℂ => f p) hcomp
    have h2 := congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial S ℂ => f p) hfactor
    change Polynomial.eval (MvPolynomial.X ⟨v, hne.symm⟩) (φ p) = proj p at h1
    rw [h1, h2, AlgHom.comp_apply, h0, map_zero]
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q, hq⟩
  refine ⟨φ.symm q, ?_⟩
  apply φ.injective
  rw [map_mul, map_sub, AlgEquiv.apply_symm_apply]
  have hXu : φ (MvPolynomial.X u) = Polynomial.X := by
    simp [φ, e, MvPolynomial.optionEquivLeft_X_none]
  have hXv : φ (MvPolynomial.X v) = Polynomial.C (MvPolynomial.X ⟨v, hne.symm⟩) := by
    simp [φ, e, hne.symm, MvPolynomial.optionEquivLeft_X_some]
  rw [hXu, hXv]
  exact hq

private lemma X_sub_X_ne_zero {σ : Type*} [DecidableEq σ] {u v : σ} (hne : u ≠ v) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun w => if w = u then (1 : ℂ) else 0) h
  simp [hne.symm] at this

private def allPairs (k : ℕ) (m : Fin k → ℕ) : Finset (Coord k m × Coord k m) :=
  Finset.univ.filter fun e => e.1.1 = e.2.1 ∧ e.1.2.val < e.2.2.val

private lemma substUV_X_sub_ne_zero {k : ℕ} {m : Fin k → ℕ}
    {e e' : Coord k m × Coord k m}
    (he : e.1.1 = e.2.1 ∧ e.1.2.val < e.2.2.val)
    (he' : e'.1.1 = e'.2.1 ∧ e'.1.2.val < e'.2.2.val)
    (hne : e' ≠ e) :
    substUV e.1 e.2 (MvPolynomial.X e'.1 - MvPolynomial.X e'.2) ≠ 0 := by
  rw [map_sub]
  simp only [substUV, MvPolynomial.aeval_X]
  have hne_vars : (if e'.1 = e.1 then e.2 else e'.1) ≠ (if e'.2 = e.1 then e.2 else e'.2) := by
    by_cases h1 : e'.1 = e.1 <;> by_cases h2 : e'.2 = e.1
    · have := congrArg (fun x : Coord k m => x.2.val) (h1.trans h2.symm); omega
    · simp only [h1, h2, ↓reduceIte]
      intro heq; exact hne (Prod.ext h1 heq.symm)
    · simp only [h1, h2, ↓reduceIte]
      intro heq
      have v1 : e'.1.2.val = e.2.2.val := congrArg (fun x : Coord k m => x.2.val) heq
      have v2 : e'.2.2.val = e.1.2.val := congrArg (fun x : Coord k m => x.2.val) h2
      omega
    · simp only [h1, h2, ↓reduceIte]
      intro heq; have := congrArg (fun x : Coord k m => x.2.val) heq; omega
  have hrew : (if e'.1 = e.1 then MvPolynomial.X e.2 else MvPolynomial.X e'.1 : MvPolynomial (Coord k m) ℂ) -
      (if e'.2 = e.1 then MvPolynomial.X e.2 else MvPolynomial.X e'.2) =
      MvPolynomial.X (if e'.1 = e.1 then e.2 else e'.1) -
      MvPolynomial.X (if e'.2 = e.1 then e.2 else e'.2) := by
    by_cases h1 : e'.1 = e.1 <;> by_cases h2 : e'.2 = e.1 <;> simp [h1, h2]
  rw [hrew]
  exact X_sub_X_ne_zero hne_vars

private lemma peel_pairs {k : ℕ} {m : Fin k → ℕ} (S : Finset (Coord k m × Coord k m))
    (hS : ∀ e ∈ S, e.1.1 = e.2.1 ∧ e.1.2.val < e.2.2.val)
    {p : MvPolynomial (Coord k m) ℂ}
    (hp : ∀ e ∈ S, substUV e.1 e.2 p = 0) :
    (∏ e ∈ S, (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Coord k m) ℂ)) ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hS' : ∀ e' ∈ S, e'.1.1 = e'.2.1 ∧ e'.1.2.val < e'.2.2.val :=
      fun e' h => hS e' (Finset.mem_insert_of_mem h)
    rcases ih hS' (fun e' h => hp e' (Finset.mem_insert_of_mem h)) with ⟨q, hq⟩
    have he_ord := hS e (Finset.mem_insert_self e S)
    have hne_e : e.1 ≠ e.2 := fun h => by
      have := congrArg (fun x : Coord k m => x.2.val) h; omega
    have hzero : substUV e.1 e.2
        ((∏ e' ∈ S, (MvPolynomial.X e'.1 - MvPolynomial.X e'.2)) * q) = 0 := by
      rw [← hq]; exact hp e (Finset.mem_insert_self e S)
    rw [map_mul, map_prod] at hzero
    have hprod_ne : (∏ e' ∈ S, substUV e.1 e.2 (MvPolynomial.X e'.1 - MvPolynomial.X e'.2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun e' he' =>
        substUV_X_sub_ne_zero he_ord (hS' e' he') (fun h => he (h ▸ he'))
    have hq_zero : substUV e.1 e.2 q = 0 := (mul_eq_zero.mp hzero).resolve_left hprod_ne
    rcases dvd_of_substUV_eq_zero hne_e hq_zero with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert he, hq, hr]
    ring

private noncomputable def delta1 (k : ℕ) (m : Fin k → ℕ) : MvPolynomial (Coord k m) ℂ :=
  ∏ e ∈ allPairs k m, (MvPolynomial.X e.1 - MvPolynomial.X e.2)

private lemma delta1_ne_zero (k : ℕ) (m : Fin k → ℕ) : delta1 k m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  have hord := (Finset.mem_filter.mp he).2
  apply X_sub_X_ne_zero
  intro h; have := congrArg (fun x : Coord k m => x.2.val) h; omega

private lemma fin_pairs_swap_prod {n : ℕ} {α : Type*} [CommRing α]
    (x : Fin n → α) {u v : Fin n} (huv : u < v) :
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let σ := Equiv.swap u v
    (∏ p ∈ pairs, (x (σ p.1) - x (σ p.2))) = -(∏ p ∈ pairs, (x p.1 - x p.2)) := by
  intro pairs σ
  let mid : Finset (Fin n) := Finset.univ.filter fun w => u < w ∧ w < v
  let midL := mid.image fun w => (u, w)
  let midR := mid.image fun w => (w, v)
  let rest := pairs.filter fun p =>
    p ≠ (u, v) ∧ ¬(p.1 = u ∧ u < p.2 ∧ p.2 < v) ∧ ¬(u < p.1 ∧ p.1 < v ∧ p.2 = v)
  have hdecomp : ∀ (f : Fin n × Fin n → α),
      ∏ p ∈ pairs, f p =
      f (u, v) * (∏ w ∈ mid, (f (u, w) * f (w, v))) * ∏ p ∈ rest, f p := by
    intro f
    have hdisj1 : Disjoint ({(u, v)} : Finset (Fin n × Fin n)) (midL ∪ midR) := by
      simp only [Finset.disjoint_left, Finset.mem_singleton, Finset.mem_union, midL, midR,
        Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro _ rfl (⟨w, ⟨_, h2⟩, h⟩ | ⟨w, ⟨h1, _⟩, h⟩)
      · exact h2.ne (congrArg Prod.snd h)
      · exact h1.ne' (congrArg Prod.fst h)
    have hdisjLR : Disjoint midL midR := by
      simp only [Finset.disjoint_left, midL, midR, Finset.mem_image, mid, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro _ ⟨w₁, ⟨h1, _⟩, rfl⟩ ⟨w₂, ⟨h2, _⟩, h⟩
      exact h2.ne' (congrArg Prod.fst h)
    have hdisj2 : Disjoint ({(u, v)} ∪ (midL ∪ midR)) rest := by
      simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_singleton, midL, midR,
        Finset.mem_image, mid, Finset.mem_filter, Finset.mem_univ, true_and, rest]
      rintro p (rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) ⟨_, h1, h2, h3⟩
      · exact h1 rfl
      · exact h2 ⟨rfl, hw.1, hw.2⟩
      · exact h3 ⟨hw.1, hw.2, rfl⟩
    have hunion : pairs = ({(u, v)} ∪ (midL ∪ midR)) ∪ rest := by
      ext ⟨i, j⟩
      simp only [pairs, Finset.mem_union, Finset.mem_singleton, midL, midR, Finset.mem_image, mid,
        Finset.mem_filter, Finset.mem_univ, true_and, rest, Prod.mk.injEq]
      constructor
      · intro hij
        by_cases h1 : i = u ∧ j = v
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : i = u ∧ u < j ∧ j < v
          · exact Or.inl (Or.inr (Or.inl ⟨j, ⟨h2.2.1, h2.2.2⟩, h2.1.symm, rfl⟩))
          · by_cases h3 : u < i ∧ i < v ∧ j = v
            · exact Or.inl (Or.inr (Or.inr ⟨i, ⟨h3.1, h3.2.1⟩, rfl, h3.2.2.symm⟩))
            · exact Or.inr ⟨hij, fun h => h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, h2, h3⟩
      · rintro ((⟨rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩) | ⟨hij, _⟩)
        · exact huv
        · exact hw.1
        · exact hw.2
        · exact hij
    rw [hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton,
      Finset.prod_union hdisjLR]
    have hL : ∏ p ∈ midL, f p = ∏ w ∈ mid, f (u, w) :=
      Finset.prod_image fun a _ b _ h => congrArg Prod.snd h
    have hR : ∏ p ∈ midR, f p = ∏ w ∈ mid, f (w, v) :=
      Finset.prod_image fun a _ b _ h => congrArg Prod.fst h
    rw [hL, hR, ← Finset.prod_mul_distrib]
  rw [hdecomp (fun p => x (σ p.1) - x (σ p.2)), hdecomp (fun p => x p.1 - x p.2)]
  have h1 : x (σ u) - x (σ v) = -(x u - x v) := by
    simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h2 : (∏ w ∈ mid, ((x (σ u) - x (σ w)) * (x (σ w) - x (σ v)))) =
      ∏ w ∈ mid, ((x u - x w) * (x w - x v)) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (Finset.mem_filter.mp hw).2
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hw'.1.ne' hw'.2.ne]
    ring
  have h3 : (∏ p ∈ rest, (x (σ p.1) - x (σ p.2))) = ∏ p ∈ rest, (x p.1 - x p.2) := by
    have hmem : ∀ p ∈ rest, (σ p.1, σ p.2) ∈ rest := by
      intro ⟨i, j⟩ hp
      simp only [rest, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hij, hne_uv, hnoL, hnoR⟩
      have hlt_iff : σ i < σ j := by
        simp only [σ]
        by_cases hi1 : i = u
        · rw [hi1, Equiv.swap_apply_left]
          by_cases hj2 : j = v
          · exact absurd (Prod.ext hi1 hj2) hne_uv
          · have hju : j ≠ u := (hi1 ▸ hij).ne'
            rw [Equiv.swap_apply_of_ne_of_ne hju hj2]
            have hnot : ¬(j < v) := fun h => hnoL ⟨hi1, hi1 ▸ hij, h⟩
            exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hj2)
        · by_cases hi2 : i = v
          · rw [hi2, Equiv.swap_apply_right]
            have hju : j ≠ u := (huv.trans (hi2 ▸ hij)).ne'
            have hjv : j ≠ v := (hi2 ▸ hij).ne'
            rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
            exact huv.trans (hi2 ▸ hij)
          · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            by_cases hj1 : j = u
            · rw [hj1, Equiv.swap_apply_left]; exact (hj1 ▸ hij).trans huv
            · by_cases hj2 : j = v
              · rw [hj2, Equiv.swap_apply_right]
                have hnot : ¬(u < i) := fun h => hnoR ⟨h, hj2 ▸ hij, hj2⟩
                exact lt_of_le_of_ne (le_of_not_gt hnot) hi1
              · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hij
      refine ⟨hlt_iff, ?_, ?_, ?_⟩
      · intro heq
        have hi : i = v := σ.injective (by have := congrArg Prod.fst heq; simpa [σ] using this)
        have hj : j = u := σ.injective (by have := congrArg Prod.snd heq; simpa [σ] using this)
        rw [hi, hj] at hij; exact not_lt.mpr huv.le hij
      · rintro ⟨hsi, _, hs2⟩
        have hi : i = v := σ.injective (by simpa [σ] using hsi)
        have hju : j ≠ u := (huv.trans (hi ▸ hij)).ne'
        have hjv : j ≠ v := (hi ▸ hij).ne'
        have hsj : σ j = j := Equiv.swap_apply_of_ne_of_ne hju hjv
        rw [hsj] at hs2; exact not_lt.mpr hs2.le (hi ▸ hij)
      · rintro ⟨hs1, _, hsj⟩
        have hj : j = u := σ.injective (by simpa [σ] using hsj)
        have hiu : i ≠ u := (hj ▸ hij).ne
        have hiv : i ≠ v := ((hj ▸ hij).trans huv).ne
        have hsi : σ i = i := Equiv.swap_apply_of_ne_of_ne hiu hiv
        rw [hsi] at hs1; exact not_lt.mpr hs1.le (hj ▸ hij)
    refine Finset.prod_bij (fun p _ => (σ p.1, σ p.2)) hmem ?_ ?_ (fun _ _ => rfl)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
    · intro q hq
      refine ⟨(σ q.1, σ q.2), hmem q hq, by simp [σ]⟩
  rw [h1, h2, h3]
  ring

private lemma rename_swap_delta1 {k : ℕ} {m : Fin k → ℕ} (a : Fin k) {u v : Fin (m a)}
    (huv : u < v) :
    MvPolynomial.rename (Equiv.swap (⟨a, u⟩ : Coord k m) ⟨a, v⟩) (delta1 k m) = -delta1 k m := by
  let blockPairs : Fin k → Finset (Coord k m × Coord k m) := fun b =>
    ((Finset.univ : Finset (Fin (m b) × Fin (m b))).filter fun p => p.1 < p.2).image
      fun p => (⟨b, p.1⟩, ⟨b, p.2⟩)
  have hdelta_eq : delta1 k m = ∏ b : Fin k, ∏ e ∈ blockPairs b,
      (MvPolynomial.X e.1 - MvPolynomial.X e.2) := by
    rw [← Finset.prod_biUnion]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext ⟨⟨b₁, i₁⟩, ⟨b₂, i₂⟩⟩
      simp only [allPairs, Finset.mem_biUnion, Finset.mem_univ, true_and, blockPairs,
        Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, Sigma.mk.injEq, Fin.lt_def]
      constructor
      · rintro ⟨hbeq, hlt⟩
        cases hbeq
        exact ⟨b₁, (i₁, i₂), hlt, ⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩
      · rintro ⟨b, ⟨j₁, j₂⟩, hlt, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
        exact ⟨rfl, by cases h1; cases h2; exact hlt⟩
    · intro b₁ _ b₂ _ hne
      simp only [Finset.disjoint_left, blockPairs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact hne (congrArg (fun p : Coord k m × Coord k m => p.1.1) h).symm
  rw [hdelta_eq, map_prod]
  have hfac : ∀ b : Fin k,
      MvPolynomial.rename (Equiv.swap (⟨a, u⟩ : Coord k m) ⟨a, v⟩)
        (∏ e ∈ blockPairs b, (MvPolynomial.X e.1 - MvPolynomial.X e.2)) =
      (if b = a then (-1 : MvPolynomial (Coord k m) ℂ) else 1) *
        ∏ e ∈ blockPairs b, (MvPolynomial.X e.1 - MvPolynomial.X e.2) := by
    intro b
    rw [map_prod]
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte, neg_one_mul]
      rw [Finset.prod_image (fun p₁ _ p₂ _ h =>
            Prod.ext (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2)
                     (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2)),
          Finset.prod_image (fun p₁ _ p₂ _ h =>
            Prod.ext (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2)
                     (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2))]
      have hswap : ∀ i : Fin (m b),
          Equiv.swap (⟨b, u⟩ : Coord k m) ⟨b, v⟩ ⟨b, i⟩ = ⟨b, Equiv.swap u v i⟩ := by
        intro i
        by_cases h1 : i = u
        · subst h1; rw [Equiv.swap_apply_left]; simp
        · by_cases h2 : i = v
          · subst h2; rw [Equiv.swap_apply_right]; simp
          · have h1' : (⟨b, i⟩ : Coord k m) ≠ ⟨b, u⟩ := fun h => h1 (eq_of_heq (Sigma.mk.inj h).2)
            have h2' : (⟨b, i⟩ : Coord k m) ≠ ⟨b, v⟩ := fun h => h2 (eq_of_heq (Sigma.mk.inj h).2)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [map_sub, MvPolynomial.rename_X, hswap]
      exact fin_pairs_swap_prod (fun i : Fin (m b) => (MvPolynomial.X ⟨b, i⟩ : MvPolynomial (Coord k m) ℂ)) huv
    · simp only [hb, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun e he => ?_
      rcases Finset.mem_image.mp he with ⟨⟨i, j⟩, _, rfl⟩
      have hfix : ∀ r : Fin (m b), Equiv.swap (⟨a, u⟩ : Coord k m) ⟨a, v⟩ ⟨b, r⟩ = ⟨b, r⟩ := by
        intro r
        apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; exact hb (congrArg Sigma.fst h))
      simp [map_sub, MvPolynomial.rename_X, hfix]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib]
  simp

private lemma wAct_update_swap {k : ℕ} {m : Fin k → ℕ} (a : Fin k) (u v : Fin (m a)) :
    wAct (Function.update (1 : WeylGrp k m) a (Equiv.swap u v)) =
    Equiv.swap (⟨a, u⟩ : Coord k m) ⟨a, v⟩ := by
  apply Equiv.ext
  rintro ⟨c, i⟩
  by_cases hc : c = a
  · subst hc
    simp only [wAct, Equiv.coe_fn_mk, Function.update_self]
    by_cases h1 : i = u
    · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : i = v
      · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have h1' : (⟨c, i⟩ : Coord k m) ≠ ⟨c, u⟩ := fun h => h1 (eq_of_heq (Sigma.mk.inj h).2)
        have h2' : (⟨c, i⟩ : Coord k m) ≠ ⟨c, v⟩ := fun h => h2 (eq_of_heq (Sigma.mk.inj h).2)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have h1' : (⟨c, i⟩ : Coord k m) ≠ ⟨a, u⟩ := fun h => hc (congrArg Sigma.fst h)
    have h2' : (⟨c, i⟩ : Coord k m) ≠ ⟨a, v⟩ := fun h => hc (congrArg Sigma.fst h)
    simp only [wAct, Equiv.coe_fn_mk, Function.update_of_ne hc, Pi.one_apply, Equiv.Perm.coe_one, id_eq]
    rw [Equiv.swap_apply_of_ne_of_ne h1' h2']

private lemma deltaRaw_eq_unit_mul_delta1_sq (k : ℕ) (m : Fin k → ℕ) :
    ∃ u : (LaurentRing k m)ˣ,
      deltaRaw k m = (u : LaurentRing k m) *
        algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) ((delta1 k m) ^ 2) := by
  let uPair : Coord k m × Coord k m → (LaurentRing k m)ˣ :=
    fun e => -(varUnit e.1)⁻¹ * (varUnit e.2)⁻¹
  refine ⟨∏ e ∈ allPairs k m, uPair e, ?_⟩
  rw [show ((∏ e ∈ allPairs k m, uPair e : (LaurentRing k m)ˣ) : LaurentRing k m) =
      ∏ e ∈ allPairs k m, (uPair e : LaurentRing k m) from map_prod (Units.coeHom _) _ _]
  have h1 : deltaRaw k m = ∏ e ∈ allPairs k m,
      ((1 - (varUnit e.1 : LaurentRing k m) * ((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ)) *
       (1 - (varUnit e.2 : LaurentRing k m) * ((varUnit e.1)⁻¹ : (LaurentRing k m)ˣ))) := by
    let blockNe : Fin k → Finset (Coord k m × Coord k m) := fun a =>
      ((Finset.univ : Finset (Fin (m a) × Fin (m a))).filter fun p => p.1 ≠ p.2).image
        fun p => (⟨a, p.1⟩, ⟨a, p.2⟩)
    let allNe : Finset (Coord k m × Coord k m) :=
      Finset.univ.filter fun e => e.1.1 = e.2.1 ∧ e.1.2.val ≠ e.2.2.val
    have hL : deltaRaw k m = ∏ e ∈ allNe,
        (1 - (varUnit e.1 : LaurentRing k m) * ((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ)) := by
      unfold deltaRaw
      have : ∀ a : Fin k,
          (∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 ≠ p.2),
            (1 - (varUnit ⟨a, p.1⟩ : LaurentRing k m) * ((varUnit ⟨a, p.2⟩)⁻¹ : (LaurentRing k m)ˣ))) =
          ∏ e ∈ blockNe a,
            (1 - (varUnit e.1 : LaurentRing k m) * ((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ)) := by
        intro a
        refine (Finset.prod_image (f := fun e : Coord k m × Coord k m => (1 - (varUnit e.1 : LaurentRing k m) * ((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ))) (g := fun p : Fin (m a) × Fin (m a) => ((⟨a, p.1⟩ : Coord k m), (⟨a, p.2⟩ : Coord k m))) fun p₁ _ p₂ _ h => ?_).symm
        exact Prod.ext (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2) (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2)
      simp_rw [this]
      rw [← Finset.prod_biUnion]
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext ⟨⟨b₁, i₁⟩, ⟨b₂, i₂⟩⟩
        simp only [allNe, Finset.mem_biUnion, Finset.mem_univ, true_and, blockNe,
          Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, Sigma.mk.injEq]
        constructor
        · rintro ⟨b, ⟨j₁, j₂⟩, hne, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
          exact ⟨rfl, by cases h1; cases h2; exact Fin.val_ne_of_ne hne⟩
        · rintro ⟨hbeq, hne⟩
          cases hbeq
          exact ⟨b₁, (i₁, i₂), Fin.ne_of_val_ne hne, ⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩
      · intro b₁ _ b₂ _ hne
        simp only [Finset.disjoint_left, blockNe, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
        exact hne (congrArg (fun p : Coord k m × Coord k m => p.1.1) h).symm
    let allGt : Finset (Coord k m × Coord k m) :=
      (allPairs k m).image fun e => (e.2, e.1)
    have hdisj : Disjoint (allPairs k m) allGt := by
      simp only [Finset.disjoint_left, allPairs, allGt, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rintro ⟨x, y⟩ ⟨_, hlt1⟩ ⟨⟨x', y'⟩, ⟨_, hlt2⟩, heq⟩
      have h1' : y' = x := congrArg Prod.fst heq
      have h2' : x' = y := congrArg Prod.snd heq
      dsimp only at hlt1 hlt2; rw [h1', h2'] at hlt2; omega
    have hunion : allNe = allPairs k m ∪ allGt := by
      ext ⟨⟨b₁, i₁⟩, ⟨b₂, i₂⟩⟩
      simp only [allNe, allPairs, allGt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hbeq, hne⟩
        cases hbeq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨rfl, hlt⟩
        · exact Or.inr ⟨(⟨b₁, i₂⟩, ⟨b₁, i₁⟩), ⟨rfl, hgt⟩, rfl, rfl⟩
      · rintro (⟨hbeq, hlt⟩ | ⟨⟨⟨c₁, j₁⟩, ⟨c₂, j₂⟩⟩, ⟨hceq, hlt⟩, heq1, heq2⟩)
        · cases hbeq
          exact ⟨rfl, by dsimp; omega⟩
        · dsimp only at hceq hlt heq1 heq2
          have v1 : j₂.val = i₁.val := congrArg (fun x : Coord k m => x.2.val) heq1
          have v2 : j₁.val = i₂.val := congrArg (fun x : Coord k m => x.2.val) heq2
          have f1 : c₂ = b₁ := congrArg Sigma.fst heq1
          have f2 : c₁ = b₂ := congrArg Sigma.fst heq2
          exact ⟨f1.symm.trans (hceq.symm.trans f2), by dsimp; omega⟩
    rw [hL, hunion, Finset.prod_union hdisj]
    rw [Finset.prod_image (fun e₁ _ e₂ _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), ← Finset.prod_mul_distrib]
  rw [h1, delta1, map_pow, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hvar : ∀ x : Coord k m, algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m)
      (MvPolynomial.X x) = (varUnit x : LaurentRing k m) := fun _ => rfl
  simp only [map_sub, hvar, uPair, Units.val_mul, Units.val_neg]
  have hu1 : (varUnit e.1 : LaurentRing k m) * ((varUnit e.1)⁻¹ : (LaurentRing k m)ˣ) = 1 :=
    Units.mul_inv _
  have hu2 : (varUnit e.2 : LaurentRing k m) * ((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ) = 1 :=
    Units.mul_inv _
  set a : LaurentRing k m := (varUnit e.1 : LaurentRing k m)
  set b : LaurentRing k m := (varUnit e.2 : LaurentRing k m)
  set ai : LaurentRing k m := (((varUnit e.1)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)
  set bi : LaurentRing k m := (((varUnit e.2)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)
  calc (1 - a * bi) * (1 - b * ai)
      = (b * bi - a * bi) * (a * ai - b * ai) := by rw [hu1, hu2]
    _ = -ai * bi * (a - b) ^ 2 := by ring

private lemma weylHom_algebraMap {k : ℕ} {m : Fin k → ℕ} (σ : WeylGrp k m)
    (p : MvPolynomial (Coord k m) ℂ) :
    weylHom σ (algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) p) =
    algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) (MvPolynomial.rename (wAct σ) p) := by
  simp [weylHom, IsLocalization.Away.liftAlgHom_apply]

private lemma evalTorus_algebraMap {k : ℕ} {m : Fin k → ℕ} (z : Torus k m)
    (p : MvPolynomial (Coord k m) ℂ) :
    evalTorus k m z (algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) p) =
    MvPolynomial.eval (fun x => (z x : ℂ)) p := by
  simp [evalTorus, IsLocalization.Away.liftAlgHom_apply, MvPolynomial.eval_eq']

private lemma evalTorus_varUnit {k : ℕ} {m : Fin k → ℕ} (z : Torus k m) (x : Coord k m) :
    evalTorus k m z (varUnit x : LaurentRing k m) = (z x : ℂ) := by
  change evalTorus k m z (algebraMap _ _ (MvPolynomial.X x)) = (z x : ℂ)
  rw [evalTorus_algebraMap, MvPolynomial.eval_X]

private lemma evalTorus_varUnit_inv {k : ℕ} {m : Fin k → ℕ} (z : Torus k m) (x : Coord k m) :
    evalTorus k m z ((varUnit x)⁻¹ : (LaurentRing k m)ˣ) = ((z x)⁻¹ : ℂˣ) := by
  have h1 : (varUnit x : LaurentRing k m) * ((varUnit x)⁻¹ : (LaurentRing k m)ˣ) = 1 :=
    Units.mul_inv _
  have h2 := congrArg (evalTorus k m z) h1
  rw [map_mul, map_one, evalTorus_varUnit] at h2
  have h3 : (z x : ℂ) * ((z x)⁻¹ : ℂˣ) = 1 := Units.mul_inv _
  exact mul_left_cancel₀ (z x).ne_zero (h2.trans h3.symm)

private lemma poly_invariant_dvd_delta1_sq {k : ℕ} {m : Fin k → ℕ}
    {p : MvPolynomial (Coord k m) ℂ}
    (hinv : ∀ σ : WeylGrp k m, MvPolynomial.rename (wAct σ) p = p)
    (hvan : ∀ z : Torus k m, IsCollision k m z → MvPolynomial.eval (fun x => (z x : ℂ)) p = 0) :
    ∃ q : MvPolynomial (Coord k m) ℂ,
      p = (delta1 k m) ^ 2 * q ∧ ∀ σ : WeylGrp k m, MvPolynomial.rename (wAct σ) q = q := by
  have hsub_p : ∀ e ∈ allPairs k m, substUV e.1 e.2 p = 0 := by
    intro e he
    have hord := (Finset.mem_filter.mp he).2
    rcases e with ⟨⟨a, u⟩, ⟨b, v⟩⟩
    dsimp only at hord ⊢
    rcases hord with ⟨rfl, hlt⟩
    apply eval_eq_zero_of_torus
    intro z
    rw [eval_substUV]
    let z' : Torus k m := Function.update z ⟨a, u⟩ (z ⟨a, v⟩)
    have hfun : Function.update (fun x => (z x : ℂ)) ⟨a, u⟩ (z ⟨a, v⟩ : ℂ) = fun x => (z' x : ℂ) := by
      ext x; by_cases hx : x = ⟨a, u⟩ <;> simp [hx, z']
    rw [hfun]
    apply hvan z'
    refine ⟨a, u, v, fun h => by have := congrArg Fin.val h; omega, ?_⟩
    have hne : (⟨a, u⟩ : Coord k m) ≠ ⟨a, v⟩ := fun h => by
      have hv : u.val = v.val := congrArg (fun x : Coord k m => x.2.val) h; omega
    simp [z', Function.update_of_ne hne.symm]
  rcases peel_pairs (allPairs k m) (fun _ h => (Finset.mem_filter.mp h).2) hsub_p with ⟨g, hg⟩
  have hsub_g : ∀ e ∈ allPairs k m, substUV e.1 e.2 g = 0 := by
    intro e he
    have hord := (Finset.mem_filter.mp he).2
    rcases e with ⟨⟨a, u⟩, ⟨b, v⟩⟩
    dsimp only at hord ⊢
    rcases hord with ⟨rfl, hlt⟩
    let σ : WeylGrp k m := Function.update (1 : WeylGrp k m) a (Equiv.swap u v)
    have hwAct : wAct σ = Equiv.swap (⟨a, u⟩ : Coord k m) ⟨a, v⟩ := wAct_update_swap a u v
    have hswap_d : MvPolynomial.rename (wAct σ) (delta1 k m) = -delta1 k m := by
      rw [hwAct]; exact rename_swap_delta1 a hlt
    have hg' : p = delta1 k m * g := hg
    have hmul : delta1 k m * MvPolynomial.rename (wAct σ) g = delta1 k m * (-g) := by
      have h1 := congrArg (MvPolynomial.rename (wAct σ)) hg'
      rw [hinv σ, map_mul, hswap_d, hg'] at h1
      linear_combination h1
    have hanti : MvPolynomial.rename (wAct σ) g = -g :=
      mul_left_cancel₀ (delta1_ne_zero k m) hmul
    rw [hwAct] at hanti
    have h2 : substUV (⟨a, u⟩ : Coord k m) ⟨a, v⟩ g = -substUV (⟨a, u⟩ : Coord k m) ⟨a, v⟩ g := by
      have hs := substUV_comp_rename_swap_gen inferInstance (⟨a, u⟩ : Coord k m) ⟨a, v⟩ g
      rw [hanti, map_neg] at hs
      exact hs.symm
    have htwo : (2 : ℂ) • substUV (⟨a, u⟩ : Coord k m) ⟨a, v⟩ g = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h2
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  rcases peel_pairs (allPairs k m) (fun _ h => (Finset.mem_filter.mp h).2) hsub_g with ⟨q, hq⟩
  have hp_eq : p = (delta1 k m) ^ 2 * q := by
    change p = delta1 k m * g at hg
    change g = delta1 k m * q at hq
    rw [hg, hq]; ring
  refine ⟨q, hp_eq, fun σ => ?_⟩
  have hsq_inv : MvPolynomial.rename (wAct σ) ((delta1 k m) ^ 2) = (delta1 k m) ^ 2 := by
    have hpair : ∀ (a : Fin k) (u v : Fin (m a)), u < v →
        MvPolynomial.rename (wAct (Function.update (1 : WeylGrp k m) a (Equiv.swap u v)))
          ((delta1 k m) ^ 2) = (delta1 k m) ^ 2 := by
      intro a u v huv
      rw [map_pow, wAct_update_swap a u v, rename_swap_delta1 a huv]; ring
    have hfactor : ∀ (S : Finset (Fin k)) (τ : WeylGrp k m),
        (∀ b, b ∉ S → τ b = 1) →
        MvPolynomial.rename (wAct τ) ((delta1 k m) ^ 2) = (delta1 k m) ^ 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro τ hτ
        have : wAct τ = Equiv.refl _ := by ext ⟨c, i⟩ <;> simp [wAct, hτ c (Finset.notMem_empty c)]
        rw [this]; simp
      | @insert a S ha ih =>
        intro τ hτ
        let τ₁ : WeylGrp k m := Function.update τ a 1
        let τ₂ : WeylGrp k m := Function.update (1 : WeylGrp k m) a (τ a)
        have hcomp : wAct τ = (wAct τ₁).trans (wAct τ₂) := by
          apply Equiv.ext; rintro ⟨c, i⟩
          by_cases hc : c = a
          · subst hc; simp [wAct, τ₁, τ₂]
          · simp [wAct, τ₁, τ₂, hc]
        rw [hcomp, Equiv.coe_trans, ← MvPolynomial.rename_rename]
        have hτ₁ : ∀ b, b ∉ S → τ₁ b = 1 := by
          intro b hb; by_cases hba : b = a
          · subst hba; simp [τ₁]
          · simp [τ₁, hba, hτ b (by simp [hba, hb])]
        have hstep2 : ∀ π : Equiv.Perm (Fin (m a)),
            MvPolynomial.rename (wAct (Function.update (1 : WeylGrp k m) a π))
              ((delta1 k m) ^ 2) = (delta1 k m) ^ 2 := by
          intro π
          induction π using Equiv.Perm.swap_induction_on with
          | one =>
            have : wAct (Function.update (1 : WeylGrp k m) a 1) = Equiv.refl _ := by
              ext ⟨c, i⟩ <;> by_cases hc : c = a <;> simp [wAct, hc]
            rw [this]; simp
          | swap_mul π x y hne ihπ =>
            have hd : wAct (Function.update (1 : WeylGrp k m) a (Equiv.swap x y * π)) =
                (wAct (Function.update (1 : WeylGrp k m) a π)).trans
                (wAct (Function.update (1 : WeylGrp k m) a (Equiv.swap x y))) := by
              ext ⟨c, i⟩
              · by_cases hc : c = a <;> simp [wAct, hc]
              · by_cases hc : c = a
                · subst hc; simp [wAct, Equiv.Perm.mul_apply]
                · simp [wAct, hc]
            rw [hd, Equiv.coe_trans, ← MvPolynomial.rename_rename, ihπ]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hpair a x y hlt
            · rw [Equiv.swap_comm]; exact hpair a y x hgt
        rw [show MvPolynomial.rename (wAct τ₁) ((delta1 k m) ^ 2) = (delta1 k m) ^ 2 from ih τ₁ hτ₁]
        exact hstep2 (τ a)
    exact hfactor Finset.univ σ (fun b hb => absurd (Finset.mem_univ b) hb)
  have hmul := congrArg (MvPolynomial.rename (wAct σ)) hp_eq
  rw [hinv σ, map_mul, hsq_inv] at hmul
  exact mul_left_cancel₀ (pow_ne_zero 2 (delta1_ne_zero k m)) (hmul.symm.trans hp_eq)

end Proof_2611_22801

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22801.main := by
  intro k m f
  constructor
  · intro hvan
    rcases IsLocalization.surj (Submonoid.powers (prodVars k m)) f.1 with ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hpf⟩
    have hM_inv : ∀ σ : WeylGrp k m, MvPolynomial.rename (wAct σ) (prodVars k m ^ n) = prodVars k m ^ n :=
      fun σ => by rw [map_pow, Proof_2611_22801.rename_prodVars]
    have hp_inv : ∀ σ : WeylGrp k m, MvPolynomial.rename (wAct σ) p = p := by
      intro σ
      apply Proof_2611_22801.algebraMap_laurent_injective k m
      have h1 := congrArg (weylHom σ) hpf
      dsimp only at hpf h1
      rw [map_mul, Proof_2611_22801.weylHom_algebraMap, Proof_2611_22801.weylHom_algebraMap,
        hM_inv σ, f.2 σ] at h1
      exact h1.symm.trans hpf
    have hp_van : ∀ z : Torus k m, IsCollision k m z → MvPolynomial.eval (fun x => (z x : ℂ)) p = 0 := by
      intro z hz
      have := congrArg (evalTorus k m z) hpf
      dsimp only at this
      rw [map_mul, Proof_2611_22801.evalTorus_algebraMap, Proof_2611_22801.evalTorus_algebraMap,
        hvan z hz, zero_mul] at this
      exact this.symm
    rcases Proof_2611_22801.poly_invariant_dvd_delta1_sq hp_inv hp_van with ⟨q, hq, _⟩
    rcases Proof_2611_22801.deltaRaw_eq_unit_mul_delta1_sq k m with ⟨u, hu⟩
    let Munit : (LaurentRing k m)ˣ :=
      (IsLocalization.Away.algebraMap_isUnit (prodVars k m)).unit ^ n
    let w : LaurentRing k m := (u⁻¹ : (LaurentRing k m)ˣ) *
      algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) q * (Munit⁻¹ : (LaurentRing k m)ˣ)
    have hfw : f.1 = deltaRaw k m * w := by
      have hM_val : (Munit : LaurentRing k m) =
          algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) (prodVars k m ^ n) := by
        simp [Munit, map_pow]
      have h1 : f.1 * (Munit : LaurentRing k m) =
          algebraMap (MvPolynomial (Coord k m) ℂ) (LaurentRing k m) ((Proof_2611_22801.delta1 k m) ^ 2 * q) := by
        rw [hM_val, ← hq]; exact hpf
      calc f.1 = f.1 * (Munit : LaurentRing k m) * (Munit⁻¹ : (LaurentRing k m)ˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = algebraMap _ _ ((Proof_2611_22801.delta1 k m) ^ 2) * algebraMap _ _ q * (Munit⁻¹ : (LaurentRing k m)ˣ) := by
              rw [h1, map_mul]
        _ = ((u : LaurentRing k m) * algebraMap _ _ ((Proof_2611_22801.delta1 k m) ^ 2)) *
              ((u⁻¹ : (LaurentRing k m)ˣ) * algebraMap _ _ q * (Munit⁻¹ : (LaurentRing k m)ˣ)) := by
              have huinv : (u : LaurentRing k m) * (u⁻¹ : (LaurentRing k m)ˣ) = 1 := Units.mul_inv _
              linear_combination -algebraMap _ _ ((Proof_2611_22801.delta1 k m) ^ 2) * algebraMap _ _ q *
                (Munit⁻¹ : (LaurentRing k m)ˣ) * huinv
        _ = deltaRaw k m * w := by rw [← hu]
    have : IsDomain (LaurentRing k m) := Proof_2611_22801.laurent_isDomain k m
    have hdelta_ne : deltaRaw k m ≠ 0 := by
      rw [hu]
      refine mul_ne_zero u.ne_zero ?_
      intro h0
      exact pow_ne_zero 2 (Proof_2611_22801.delta1_ne_zero k m)
        (Proof_2611_22801.algebraMap_laurent_injective k m (by simpa using h0))
    have hw_inv : ∀ σ : WeylGrp k m, weylHom σ w = w := by
      intro σ
      apply mul_left_cancel₀ hdelta_ne
      have h1 := congrArg (weylHom σ) hfw
      have hd_inv : weylHom σ (deltaRaw k m) = deltaRaw k m := (delta k m).2 σ
      rw [f.2 σ, map_mul, hd_inv] at h1
      exact h1.symm.trans hfw
    rw [Ideal.mem_span_singleton]
    exact ⟨⟨w, hw_inv⟩, Subtype.ext hfw⟩
  · intro hmem z ⟨a, i, j, hne, hzij⟩
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have hfval : f.1 = deltaRaw k m * q.1 := congrArg Subtype.val hq
    rw [hfval, map_mul]
    have hd0 : evalTorus k m z (deltaRaw k m) = 0 := by
      unfold deltaRaw
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩)
      rw [map_sub, map_one, map_mul, Proof_2611_22801.evalTorus_varUnit,
        Proof_2611_22801.evalTorus_varUnit_inv, hzij]
      simp
    rw [hd0, zero_mul]
