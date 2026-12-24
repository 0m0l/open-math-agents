import OMAStatements.S_mo_335942
import Mathlib

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_335942.main := by
  intro k _ _
  let gr : ℤ → Submodule k (LaurentPolynomial k) := fun p =>
    if Even p then Submodule.span k {T (p / 2)} else ⊥
  let d : LaurentPolynomial k →ₗ[k] LaurentPolynomial k := 0
  have hT_mul : ∀ m n : ℤ, (T m : LaurentPolynomial k) * T n = T (m + n) := fun m n => by
    change AddMonoidAlgebra.single m (1 : k) * AddMonoidAlgebra.single n (1 : k) =
      AddMonoidAlgebra.single (m + n) (1 : k)
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have hC_mul_T_eq : ∀ (n : ℤ) (a : k), (C a : LaurentPolynomial k) * T n =
      AddMonoidAlgebra.single n a := fun n a => (single_eq_C_mul_T a n).symm
  have hcoeff_single : ∀ (n m : ℤ) (a : k),
      (AddMonoidAlgebra.single n a : LaurentPolynomial k).coeff m = if n = m then a else 0 := by
    intro n m a
    change (Finsupp.single n a) m = if n = m then a else 0
    exact Finsupp.single_apply
  have hcoeff_add : ∀ (f g : LaurentPolynomial k) (n : ℤ),
      (f + g).coeff n = f.coeff n + g.coeff n := fun _ _ _ => rfl
  have hcoeff_zero : ∀ n : ℤ, (0 : LaurentPolynomial k).coeff n = 0 := fun _ => rfl
  have hcoeff_sum : ∀ (S : Finset ℤ) (g : ℤ → LaurentPolynomial k) (n : ℤ),
      (∑ p ∈ S, g p).coeff n = ∑ p ∈ S, (g p).coeff n := by
    intro S g n
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hcoeff_add, ih]
  have hmem_T : ∀ (n : ℤ) (c : k), (C c * T n) ∈ gr (2 * n) := by
    intro n c
    have hev : Even (2 * n) := ⟨n, by omega⟩
    dsimp only [gr]
    rw [if_pos hev]
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
    have hsmul : C c * T n = c • T n := by rw [Algebra.smul_def]; rfl
    rw [hsmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have hgr_one : (1 : LaurentPolynomial k) ∈ gr 0 := by
    have h := hmem_T 0 1
    simpa only [map_one, one_mul, T_zero, mul_zero] using h
  have hgr_mul : ∀ (p q : ℤ) {a b : LaurentPolynomial k},
      a ∈ gr p → b ∈ gr q → a * b ∈ gr (p + q) := by
    intro p q a b ha hb
    dsimp only [gr] at ha hb ⊢
    by_cases hp : Even p
    · by_cases hq : Even q
      · rw [if_pos hp] at ha; rw [if_pos hq] at hb
        obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
        have hpq : Even (p + q) := hp.add hq
        rw [if_pos hpq]
        have hdiv : (p + q) / 2 = p / 2 + q / 2 := by
          obtain ⟨m, rfl⟩ := hp; obtain ⟨n, rfl⟩ := hq; omega
        rw [hdiv, smul_mul_smul_comm, hT_mul]
        exact Submodule.mem_span_singleton.mpr ⟨ca * cb, rfl⟩
      · rw [if_neg hq, Submodule.mem_bot] at hb
        rw [hb, mul_zero]; exact Submodule.zero_mem _
    · rw [if_neg hp, Submodule.mem_bot] at ha
      rw [ha, zero_mul]; exact Submodule.zero_mem _
  have hgr_comm : ∀ (p q : ℤ) {a b : LaurentPolynomial k},
      a ∈ gr p → b ∈ gr q → a * b = if Even p ∨ Even q then b * a else -(b * a) := by
    intro p q a b ha hb
    by_cases hp : Even p
    · rw [if_pos (Or.inl hp), mul_comm]
    · dsimp only [gr] at ha
      rw [if_neg hp, Submodule.mem_bot] at ha
      subst ha; simp
  have hcoeff_mem : ∀ (p : ℤ) (a : LaurentPolynomial k), a ∈ gr p →
      ∀ n : ℤ, (2 * n ≠ p) → a.coeff n = 0 := by
    intro p a ha n hne
    dsimp only [gr] at ha
    by_cases hp : Even p
    · rw [if_pos hp] at ha
      obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
      have hdiv : p / 2 ≠ n := by
        obtain ⟨m, rfl⟩ := hp; omega
      have hsm : ca • T (p / 2) = AddMonoidAlgebra.single (p / 2) ca := by
        rw [show ca • T (p / 2) = C ca * T (p / 2) from by rw [Algebra.smul_def]; rfl, hC_mul_T_eq]
      rw [hsm, hcoeff_single, if_neg hdiv]
    · rw [if_neg hp, Submodule.mem_bot] at ha
      rw [ha]; rfl
  have hcoeff_eq : ∀ (n : ℤ) (a : LaurentPolynomial k), a ∈ gr (2 * n) →
      a = C (a.coeff n) * T n := by
    intro n a ha
    have hev : Even (2 * n) := ⟨n, by omega⟩
    dsimp only [gr] at ha
    rw [if_pos hev] at ha
    obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
    have hsm : ca • T n = AddMonoidAlgebra.single n ca := by
      rw [show ca • T n = C ca * T n from by rw [Algebra.smul_def]; rfl, hC_mul_T_eq]
    rw [hsm, hC_mul_T_eq, hcoeff_single, if_pos rfl]
  have hdecomp : ∀ r : LaurentPolynomial k,
      ∃! c : ℤ →₀ LaurentPolynomial k, (∀ p, c p ∈ gr p) ∧ c.sum (fun _ x => x) = r := by
    intro r
    let ffun : ℤ → LaurentPolynomial k := fun p =>
      if Even p then C (r.coeff (p / 2)) * T (p / 2) else 0
    have hsupp : Function.HasFiniteSupport ffun := by
      refine (r.coeff.support.image (fun n => 2 * n)).finite_toSet.subset ?_
      intro p hp
      simp only [Function.mem_support, ffun, ne_eq] at hp
      by_cases he : Even p
      · rw [if_pos he] at hp
        have hcr : r.coeff (p / 2) ≠ 0 := by
          intro h0; apply hp; rw [h0, map_zero, zero_mul]
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨p / 2, Finsupp.mem_support_iff.mpr hcr, ?_⟩
        obtain ⟨m, rfl⟩ := he; omega
      · rw [if_neg he] at hp; exact absurd rfl hp
    let c0 : ℤ →₀ LaurentPolynomial k := Finsupp.ofSupportFinite ffun hsupp
    have hc0_mem : ∀ p, c0 p ∈ gr p := by
      intro p
      change ffun p ∈ gr p
      dsimp only [ffun]
      by_cases he : Even p
      · rw [if_pos he]
        obtain ⟨m, rfl⟩ := he
        have hm : (m + m) = 2 * m := by omega
        rw [hm, show 2 * m / 2 = m by omega]
        exact hmem_T m (r.coeff m)
      · rw [if_neg he]; exact Submodule.zero_mem _
    have hc0_sum : c0.sum (fun _ x => x) = r := by
      ext n
      rw [Finsupp.sum, hcoeff_sum]
      have hterm : ∀ p ∈ c0.support, (c0 p).coeff n = if p = 2 * n then r.coeff n else 0 := by
        intro p _
        by_cases heq : p = 2 * n
        · subst heq
          rw [if_pos rfl]
          have hev : Even (2 * n) := ⟨n, by omega⟩
          change (if Even (2 * n) then C (r.coeff (2 * n / 2)) * T (2 * n / 2) else 0).coeff n = r.coeff n
          rw [if_pos hev, show 2 * n / 2 = n by omega, hC_mul_T_eq, hcoeff_single, if_pos rfl]
        · rw [if_neg heq]
          exact hcoeff_mem p (c0 p) (hc0_mem p) n (Ne.symm heq)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : 2 * n ∈ c0.support
      · rw [if_pos hmem]
      · rw [if_neg hmem]
        have h0 : c0 (2 * n) = 0 := Finsupp.notMem_support_iff.mp hmem
        have hev : Even (2 * n) := ⟨n, by omega⟩
        change (if Even (2 * n) then C (r.coeff (2 * n / 2)) * T (2 * n / 2) else 0) = 0 at h0
        rw [if_pos hev, show 2 * n / 2 = n by omega, hC_mul_T_eq] at h0
        have := congrArg (fun f : LaurentPolynomial k => f.coeff n) h0
        rw [hcoeff_single, if_pos rfl, hcoeff_zero] at this
        exact this.symm
    refine ⟨c0, ⟨hc0_mem, hc0_sum⟩, ?_⟩
    rintro c' ⟨hc'_mem, hc'_sum⟩
    apply Finsupp.ext; intro p
    by_cases he : Even p
    · obtain ⟨m, rfl⟩ := he
      have hm : m + m = 2 * m := by omega
      rw [hm]
      have hrc : r.coeff m = (c' (2 * m)).coeff m := by
        rw [← hc'_sum, Finsupp.sum, hcoeff_sum]
        have hterm : ∀ q ∈ c'.support, (c' q).coeff m = if q = 2 * m then (c' (2 * m)).coeff m else 0 := by
          intro q _
          by_cases hq : q = 2 * m
          · subst hq; rw [if_pos rfl]
          · rw [if_neg hq]; exact hcoeff_mem q (c' q) (hc'_mem q) m (Ne.symm hq)
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · rw [Finsupp.notMem_support_iff.mp hmem]; rfl
      rw [hcoeff_eq m (c' (2 * m)) (hc'_mem (2 * m)), ← hrc]
      change _ = ffun (2 * m)
      dsimp only [ffun]
      rw [if_pos ⟨m, by omega⟩, show 2 * m / 2 = m by omega]
    · have h1 : c' p = 0 := by
        have hm := hc'_mem p; dsimp only [gr] at hm; rwa [if_neg he, Submodule.mem_bot] at hm
      have h2 : c0 p = 0 := by
        change ffun p = 0; dsimp only [ffun]; rw [if_neg he]
      rw [h1, h2]
  refine ⟨LaurentPolynomial k, inferInstance, inferInstance, gr, d, hgr_one, hgr_mul, hdecomp,
    hgr_comm, fun _ _ _ => Submodule.zero_mem _, rfl,
    fun _ _ _ _ => by simp [d],
    ⟨T 1, T (-1),
      by simpa only [map_one, one_mul, mul_one] using hmem_T 1 1,
      by simpa only [map_one, one_mul, mul_neg, mul_one] using hmem_T (-1) 1,
      by rw [hT_mul]; simp, by rw [hT_mul]; simp⟩, ?_, ?_⟩
  · -- H^0(C) ≃ₗ[k] k is nontrivial
    intro Z0 B0
    have hB0 : B0 = ⊥ := by
      rw [eq_bot_iff]; intro z hz
      simp only [B0, Submodule.mem_comap, Submodule.mem_map, d, LinearMap.zero_apply] at hz
      obtain ⟨_, _, h0⟩ := hz
      exact Subtype.ext h0.symm
    let e0 : Z0 ≃ₗ[k] k :=
      LinearEquiv.ofLinearMap
        { toFun := fun z => z.1.coeff 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun a => ⟨C a, ⟨by
              have h := hmem_T 0 a
              rw [mul_zero, T_zero, mul_one] at h
              exact h, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (map_add C a b)
          map_smul' := fun r a => Subtype.ext (by
            change C (r * a) = r • C a
            rw [map_mul, Algebra.smul_def]; rfl) }
        (LinearMap.ext fun a => by
          change (C a : LaurentPolynomial k).coeff 0 = a
          have : (C a : LaurentPolynomial k) = AddMonoidAlgebra.single 0 a := by
            rw [← hC_mul_T_eq 0 a, T_zero, mul_one]
          rw [this, hcoeff_single, if_pos rfl])
        (LinearMap.ext fun z => Subtype.ext <| by
          have hz : z.1 ∈ gr 0 := z.2.1
          have := hcoeff_eq 0 z.1 (by simpa only [mul_zero] using hz)
          change C (z.1.coeff 0) = z.1
          simpa only [T_zero, mul_one] using this.symm)
    let eQ : (Z0 ⧸ B0) ≃ₗ[k] k := (Submodule.quotEquivOfEqBot B0 hB0).trans e0
    exact ⟨⟨eQ⟩, eQ.symm.injective.nontrivial⟩
  · -- Every connective cdga admitting a cdga map from C is zero, and every dg A-module is zero/acyclic
    intro A _ _ grA dA _ _ _ _ _ _ _ hconn f hfgr _
    have hx_mem : T 1 ∈ gr 2 := by simpa only [map_one, one_mul, mul_one] using hmem_T 1 1
    have hfx : f (T 1) = 0 := by
      have hm : f (T 1) ∈ grA 2 := hfgr 2 hx_mem
      rw [hconn 2 (by decide), Submodule.mem_bot] at hm
      exact hm
    have h10 : (1 : A) = 0 := by
      calc (1 : A) = f 1 := (map_one f).symm
        _ = f (T 1 * T (-1)) := by rw [hT_mul]; simp
        _ = f (T 1) * f (T (-1)) := map_mul f _ _
        _ = 0 * f (T (-1)) := by rw [hfx]
        _ = 0 := zero_mul _
    have hsubA : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    refine ⟨hsubA, fun N _ _ dN => ?_⟩
    have hsubN : ∀ n, Subsingleton (N n) := fun n =>
      ⟨fun a b => by
        calc a = (1 : A) • a := (one_smul A a).symm
          _ = (0 : A) • a := by rw [h10]
          _ = 0 := zero_smul A a
          _ = (0 : A) • b := (zero_smul A b).symm
          _ = (1 : A) • b := by rw [h10]
          _ = b := one_smul A b⟩
    refine ⟨hsubN, fun n => ?_⟩
    have := hsubN (n + 1)
    exact ⟨fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim a.1 b.1))⟩
