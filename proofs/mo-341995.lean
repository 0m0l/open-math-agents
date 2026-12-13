import OMAStatements.S_mo_341995
import Mathlib

open OMA.S_mo_341995

private lemma sum_stair (n : ℕ) : (∑ j : Fin n, stair n j) = n * (n - 1) / 2 := by
  simp only [stair, Fin.sum_univ_eq_sum_range]
  cases n with
  | zero => simp
  | succ k =>
    have h : (∑ x ∈ Finset.range (k + 1), (k + 1 - 1 - x)) = ∑ x ∈ Finset.range (k + 1), x := by
      simpa using Finset.sum_range_reflect (fun x : ℕ => x) (k + 1)
    simpa [Nat.succ_sub_one, Finset.sum_range_id] using h

private lemma alt_eq_zero_of_row_eq {K : Type*} [CommRing K] {n : ℕ} {x : Fin n → K}
    {i j : Fin n} (hij : i ≠ j) (hx : x i = x j) (c : Fin n → ℕ) :
    alt x c = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  ext k
  simp [hx]

private lemma alt_stair_mul_schur {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (ν : Fin n → ℕ) :
    alt x (stair n) * schur x ν = alt x (fun j => ν j + stair n j) := by
  by_cases h : alt x (stair n) = 0
  · rw [h, zero_mul]
    have hv : (Matrix.vandermonde x).det = 0 := by
      have hsub : alt x (stair n) = ((Matrix.vandermonde x).submatrix id Fin.revPerm).det := by
        unfold alt
        congr 1
        ext i j
        simp [Matrix.vandermonde_apply, stair, Fin.revPerm_apply, Fin.val_rev]
        congr 1
        rw [Nat.sub_sub, add_comm 1]
      rw [hsub, Matrix.det_permute'] at h
      have hu : IsUnit ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : K) :=
        (Units.isUnit _).map (Int.castRingHom K)
      exact hu.mul_right_eq_zero.mp h
    obtain ⟨i, j, hx, hij⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hv
    exact (alt_eq_zero_of_row_eq hij hx _).symm
  · unfold schur
    exact mul_div_cancel₀ _ h

private lemma alt_comp_rev {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) (c : Fin n → ℕ) :
    alt x (c ∘ Fin.rev) * alt y (c ∘ Fin.rev) = alt x c * alt y c := by
  have hx : alt x (c ∘ Fin.rev) = (Equiv.Perm.sign (Fin.revPerm (n := n)) : K) * alt x c := by
    have hsub : alt x (c ∘ Fin.rev) = ((Matrix.of fun i j => x i ^ c j).submatrix id Fin.revPerm).det := by
      unfold alt
      congr 1
    rw [hsub, Matrix.det_permute']
    rfl
  have hy : alt y (c ∘ Fin.rev) = (Equiv.Perm.sign (Fin.revPerm (n := n)) : K) * alt y c := by
    have hsub : alt y (c ∘ Fin.rev) = ((Matrix.of fun i j => y i ^ c j).submatrix id Fin.revPerm).det := by
      unfold alt
      congr 1
    rw [hsub, Matrix.det_permute']
    rfl
  rw [hx, hy]
  have hs : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : K) *
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  linear_combination (alt x c * alt y c) * hs

private lemma strictMono_gap {n : ℕ} {g : Fin n → ℕ} (hg : StrictMono g) :
    ∀ {a b : Fin n}, a ≤ b → g a + ((b : ℕ) - (a : ℕ)) ≤ g b := by
  intro a b hab
  have hrec : ∀ d : ℕ, ∀ (ha : (a : ℕ) + d < n),
      g a + d ≤ g ⟨(a : ℕ) + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro ha; simp
    | succ d ih =>
      intro ha
      have ha' : (a : ℕ) + d < n := Nat.lt_of_succ_lt ha
      have hlt : (⟨(a : ℕ) + d, ha'⟩ : Fin n) < ⟨(a : ℕ) + (d + 1), ha⟩ := by
        simp [Fin.lt_def]
      have h1 := ih ha'
      have h2 := hg hlt
      omega
  have ha : (a : ℕ) + ((b : ℕ) - (a : ℕ)) < n := by
    have : (a : ℕ) + ((b : ℕ) - (a : ℕ)) = (b : ℕ) := Nat.add_sub_of_le hab
    rw [this]
    exact b.isLt
  have hres := hrec ((b : ℕ) - (a : ℕ)) ha
  have hfin : (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), ha⟩ : Fin n) = b := by
    ext
    exact Nat.add_sub_of_le hab
  rwa [hfin] at hres

private lemma strictMono_image_inj {n N : ℕ} {f g : Fin n → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  ext i
  suffices h : ∀ k : ℕ, ∀ (hk : k < n), f ⟨k, hk⟩ = g ⟨k, hk⟩ by
    exact congrArg Fin.val (h i.1 i.2)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i₀ : Fin n := ⟨k, hk⟩
    have h1 : f i₀ ≤ g i₀ := by
      have hmem : g i₀ ∈ Finset.univ.image f := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      by_cases hji : j < i₀
      · have hfj : f j = g j := ih j.1 hji j.2
        have hlt : g j < g i₀ := hg hji
        rw [← hfj, hj] at hlt
        exact (lt_irrefl _ hlt).elim
      · have hij : i₀ ≤ j := le_of_not_gt hji
        calc f i₀ ≤ f j := hf.monotone hij
          _ = g i₀ := hj
    have h2 : g i₀ ≤ f i₀ := by
      have hmem : f i₀ ∈ Finset.univ.image g := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      by_cases hji : j < i₀
      · have hfj : f j = g j := ih j.1 hji j.2
        have hlt : f j < f i₀ := hf hji
        rw [hfj, hj] at hlt
        exact (lt_irrefl _ hlt).elim
      · have hij : i₀ ≤ j := le_of_not_gt hji
        calc g i₀ ≤ g j := hg.monotone hij
          _ = f i₀ := hj
    exact le_antisymm h1 h2

private lemma cauchy_binet {K : Type*} [CommRing K] (n N : ℕ)
    (A : Matrix (Fin n) (Fin N) K) (B : Matrix (Fin N) (Fin n) K) :
    (A * B).det = ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin N => StrictMono f),
      (Matrix.of fun i j => A i (f j)).det * (Matrix.of fun i j => B (f i) j).det := by
  classical
  rw [Matrix.det_apply']
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_c : (∑ c : Fin n → Fin N, ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : K) * ∏ i : Fin n, A (σ i) (c i) * B (c i) i) =
      ∑ c : Fin n → Fin N, (Matrix.of fun i j => A i (c j)).det * ∏ i : Fin n, B (c i) i := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  rw [hsum_c]
  have hfilter : (∑ c : Fin n → Fin N, (Matrix.of fun i j => A i (c j)).det * ∏ i : Fin n, B (c i) i) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin N => Function.Injective c),
        (Matrix.of fun i j => A i (c j)).det * ∏ i : Fin n, B (c i) i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hc
    have hdet : (Matrix.of fun a b => A a (c b)).det = 0 :=
      Matrix.det_zero_of_column_eq hij_ne fun k => by simp [hij_eq]
    simp [hdet]
  rw [hfilter]
  have hbij : (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin N => Function.Injective c),
        (Matrix.of fun i j => A i (c j)).det * ∏ i : Fin n, B (c i) i) =
      ∑ p ∈ (Finset.univ.filter (fun f : Fin n → Fin N => StrictMono f)) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (Matrix.of fun i j => A i (p.1 (p.2 j))).det * ∏ i : Fin n, B (p.1 (p.2 i)) i := by
    symm
    refine Finset.sum_bij (fun p _ => fun i => p.1 (p.2 i)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.injective.comp p.2.injective⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have himg : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨p₂.2 (p₁.2.symm i), ?_⟩
          have h := congrFun heq (p₁.2.symm i)
          simpa using h.symm
        · rintro ⟨i, rfl⟩
          refine ⟨p₁.2 (p₂.2.symm i), ?_⟩
          have h := congrFun heq (p₂.2.symm i)
          simpa using h
      have hf : p₁.1 = p₂.1 := strictMono_image_inj hp₁.1 hp₂.1 himg
      have hτ : p₁.2 = p₂.2 := Equiv.ext fun i => by
        apply hp₁.1.injective
        have h := congrFun heq i
        rwa [← hf] at h
      exact Prod.ext hf hτ
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      let S := Finset.univ.image c
      have hS : S.card = n := (Finset.card_image_of_injective Finset.univ hc).trans (Fintype.card_fin n)
      let e := S.orderIsoOfFin hS
      let f : Fin n → Fin N := fun i => S.orderEmbOfFin hS i
      have hf : StrictMono f := (S.orderEmbOfFin hS).strictMono
      let g : Fin n → Fin n := fun i => e.symm ⟨c i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hg_inj : Function.Injective g := by
        intro i₁ i₂ h
        have h' := congrArg e h
        simp only [g, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h'
        exact hc h'
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨(f, τ), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hf, trivial⟩
      · ext i
        dsimp [f, τ, g]
        rw [← Finset.coe_orderIsoOfFin_apply]
        change ((e (e.symm ⟨c i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) : Fin N) : ℕ) =
          (c i : ℕ)
        simp
    · intro p _
      rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => A i (f (τ j))).det =
        (Equiv.Perm.sign τ : K) * (Matrix.of fun i j => A i (f j)).det := by
    intro τ
    have hsub : (Matrix.of fun i j => A i (f (τ j))) =
        (Matrix.of fun i j => A i (f j)).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
  simp_rw [hperm]
  have hsum_τ : (∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : K) * (Matrix.of fun i j => A i (f j)).det) * ∏ i : Fin n, B (f (τ i)) i) =
      (Matrix.of fun i j => A i (f j)).det *
        ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : K) * ∏ i : Fin n, B (f (τ i)) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hsum_τ]
  congr 1
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]

theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro K _ n m x y t
  classical
  have hlhs1 : t ^ (n * (n - 1) / 2) * (alt x (stair n) * alt y (stair n)) *
      (∑ ν ∈ box n m, schur x ν * schur y ν * t ^ (∑ j, ν j)) =
      ∑ ν ∈ box n m, alt x (fun j => ν j + stair n j) * alt y (fun j => ν j + stair n j) *
        t ^ (∑ j, (ν j + stair n j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hst : (∑ j : Fin n, (ν j + stair n j)) = (∑ j : Fin n, ν j) + n * (n - 1) / 2 := by
      rw [Finset.sum_add_distrib, sum_stair]
    rw [hst, pow_add]
    have hx := alt_stair_mul_schur x ν
    have hy := alt_stair_mul_schur y ν
    calc t ^ (n * (n - 1) / 2) * (alt x (stair n) * alt y (stair n)) *
          (schur x ν * schur y ν * t ^ (∑ j, ν j))
        = (alt x (stair n) * schur x ν) * (alt y (stair n) * schur y ν) *
            (t ^ (∑ j, ν j) * t ^ (n * (n - 1) / 2)) := by ring
      _ = alt x (fun j => ν j + stair n j) * alt y (fun j => ν j + stair n j) *
            (t ^ (∑ j, ν j) * t ^ (n * (n - 1) / 2)) := by rw [hx, hy]
  rw [hlhs1]
  let N := n + m
  let A : Matrix (Fin n) (Fin N) K := Matrix.of fun i c => x i ^ (c : ℕ)
  let B : Matrix (Fin N) (Fin n) K := Matrix.of fun c j => (t * y j) ^ (c : ℕ)
  have hAB : (A * B) = Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range (n + m), (t * x i * y j) ^ c := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, A, B, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_pow]
    ring_nf
  rw [← hAB, cauchy_binet n N A B]
  refine Finset.sum_bij (fun ν hν => fun j : Fin n =>
      ⟨ν (Fin.rev j) + (j : ℕ), by
        simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hν
        have h1 : ν (Fin.rev j) < m + 1 := hν.1 (Fin.rev j)
        have h2 : (j : ℕ) < n := j.isLt
        omega⟩) ?_ ?_ ?_ ?_
  · intro ν hν
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hν
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    simp only [Fin.lt_def] at hab ⊢
    have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
    have hanti : ν (Fin.rev a) ≤ ν (Fin.rev b) := hν.2 (le_of_lt hrev)
    omega
  · intro ν₁ hν₁ ν₂ hν₂ heq
    ext j
    have h := congrArg Fin.val (congrFun heq (Fin.rev j))
    simp only [Fin.rev_rev] at h
    omega
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let ν : Fin n → ℕ := fun j => (f (Fin.rev j) : ℕ) - (Fin.rev j : ℕ)
    have hgap : ∀ {a b : Fin n}, a ≤ b → (f a : ℕ) + ((b : ℕ) - (a : ℕ)) ≤ (f b : ℕ) :=
      strictMono_gap (fun a b h => hf h)
    refine ⟨ν, ?_, ?_⟩
    · simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun j => ?_, fun a b hab => ?_⟩
      · have hle : Fin.rev j ≤ ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ := by
          simp [Fin.le_def]
          omega
        have hg := hgap hle
        have hlast : (f ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ : ℕ) < n + m :=
          (f _).isLt
        have h0 : (⟨0, j.pos⟩ : Fin n) ≤ Fin.rev j := Nat.zero_le _
        have hg0 := hgap h0
        simp only [Fin.val_rev, tsub_zero] at hg hg0
        dsimp [ν]
        omega
      · have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
        have hg := hgap hrev
        have h0b : (⟨0, a.pos⟩ : Fin n) ≤ Fin.rev b := Nat.zero_le _
        have h0a : (⟨0, a.pos⟩ : Fin n) ≤ Fin.rev a := Nat.zero_le _
        have hg0b := hgap h0b
        have hg0a := hgap h0a
        simp only [Fin.val_rev, tsub_zero] at hg hg0b hg0a
        dsimp [ν]
        omega
    · ext j
      have h0 : (⟨0, j.pos⟩ : Fin n) ≤ j := Nat.zero_le _
      have hg0 := hgap h0
      simp only [tsub_zero] at hg0
      dsimp [ν]
      simp only [Fin.rev_rev]
      omega
  · intro ν hν
    have hbd : ∀ j : Fin n, ν (Fin.rev j) + (j : ℕ) < N := by
      intro j
      simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hν
      have h1 : ν (Fin.rev j) < m + 1 := hν.1 (Fin.rev j)
      have h2 : (j : ℕ) < n := j.isLt
      omega
    have hdetA : (Matrix.of fun i j => A i ⟨ν (Fin.rev j) + (j : ℕ), hbd j⟩).det =
        alt x (fun j => ν (Fin.rev j) + (j : ℕ)) := rfl
    have hdetB : (Matrix.of fun i j => B ⟨ν (Fin.rev i) + (i : ℕ), hbd i⟩ j).det =
        t ^ (∑ j : Fin n, (ν (Fin.rev j) + (j : ℕ))) *
          alt y (fun j => ν (Fin.rev j) + (j : ℕ)) := by
      have hBmat : (Matrix.of fun i j => B ⟨ν (Fin.rev i) + (i : ℕ), hbd i⟩ j) =
          Matrix.of fun i j => t ^ (ν (Fin.rev i) + (i : ℕ)) * y j ^ (ν (Fin.rev i) + (i : ℕ)) := by
        ext i j
        simp [B, mul_pow]
      rw [hBmat]
      have hrow : (Matrix.of fun i j => t ^ (ν (Fin.rev i) + (i : ℕ)) * y j ^ (ν (Fin.rev i) + (i : ℕ))).det =
          (∏ i : Fin n, t ^ (ν (Fin.rev i) + (i : ℕ))) *
            (Matrix.of fun i j => y j ^ (ν (Fin.rev i) + (i : ℕ))).det := by
        rw [← Matrix.det_diagonal, ← Matrix.det_mul]
        congr 1
        ext i j
        simp [Matrix.mul_apply, Matrix.diagonal]
      rw [hrow, Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← Matrix.det_transpose]
      rfl
    rw [hdetA, hdetB]
    have hcomp : (fun j : Fin n => ν (Fin.rev j) + (j : ℕ)) =
        (fun j : Fin n => ν j + stair n j) ∘ Fin.rev := by
      ext j
      simp [stair, Fin.val_rev]
      omega
    have hsum_eq : (∑ j : Fin n, (ν (Fin.rev j) + (j : ℕ))) = ∑ j : Fin n, (ν j + stair n j) := by
      rw [hcomp]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)
    rw [hsum_eq, hcomp]
    have hswap := alt_comp_rev x y (fun j => ν j + stair n j)
    symm
    calc alt x ((fun j => ν j + stair n j) ∘ Fin.rev) *
          (t ^ (∑ j, (ν j + stair n j)) * alt y ((fun j => ν j + stair n j) ∘ Fin.rev))
        = (alt x ((fun j => ν j + stair n j) ∘ Fin.rev) *
            alt y ((fun j => ν j + stair n j) ∘ Fin.rev)) * t ^ (∑ j, (ν j + stair n j)) := by ring
      _ = alt x (fun j => ν j + stair n j) * alt y (fun j => ν j + stair n j) *
            t ^ (∑ j, (ν j + stair n j)) := by rw [hswap]
