import OMAStatements.S_mo_449184

/-!
# Proof of `OMA.S_mo_449184.main`

We prove that in `Sp₄(k)` (for any field `k`):
1. `B⁺` coincides with the subgroup of upper-triangular symplectic matrices.
2. Every Borel stabilizer `B_V` determines the symplectic flag `V` uniquely
   (`borelOfFlag V = B⁺ → V = V⁺`, proved uniformly over all fields using four explicit
   unipotent upper-triangular symplectic matrices).
3. Symplectic Bruhat decomposition on flags: any `V : SympFlag k` satisfies
   `V = g • w' • V⁺` for some `g ∈ B⁺` and `w' ∈ WeylSp4`, proved directly in two steps
   using explicit upper-triangular symplectic transvections.
4. For `V = g • w' • V⁺`, the intersection dimensions `dim (V⁺ᵢ ∩ Vⱼ)` equal
   `|{b₀,...,bᵢ₋₁} ∩ {b_{w'(0)},...,b_{w'(j-1)}}|`, which uniquely determines `w'`, yielding
   `BorelRelPos k w V ↔ FlagRelPos k w V` for every `w ∈ WeylSp4` and `V : SympFlag k`.
-/

namespace OMA.P_mo_449184

open OMA.S_mo_449184

section Helpers

lemma sympFlag_ext {k : Type} [Field k] {V W : SympFlag k}
    (h1 : V.v1 = W.v1) (h2 : V.v2 = W.v2) (h3 : V.v3 = W.v3) : V = W := by
  rcases V with ⟨_, _, _, _, _, _, _, _, _, _⟩
  rcases W with ⟨_, _, _, _, _, _, _, _, _, _⟩
  dsimp at h1 h2 h3
  congr

lemma mapFlag_one {k : Type} [Field k] (V : SympFlag k) : mapFlag (1 : Sp4 k) V = V := by
  apply sympFlag_ext <;> simp [mapFlag]

lemma mapFlag_mul {k : Type} [Field k] (a b : Sp4 k) (V : SympFlag k) :
    mapFlag (a * b) V = mapFlag a (mapFlag b V) := by
  apply sympFlag_ext <;>
    simp only [mapFlag, Subgroup.coe_mul, ← Submodule.map_comp] <;>
    rfl

lemma mapFlag_inv_cancel {k : Type} [Field k] (a : Sp4 k) (V : SympFlag k) :
    mapFlag a⁻¹ (mapFlag a V) = V := by
  rw [← mapFlag_mul, inv_mul_cancel, mapFlag_one]

lemma mapFlag_cancel_inv {k : Type} [Field k] (a : Sp4 k) (V : SympFlag k) :
    mapFlag a (mapFlag a⁻¹ V) = V := by
  rw [← mapFlag_mul, mul_inv_cancel, mapFlag_one]

lemma borelOfFlag_mapFlag {k : Type} [Field k] (h : Sp4 k) (V : SympFlag k) :
    borelOfFlag (mapFlag h V) =
      Subgroup.map (MulAut.conj h).toMonoidHom (borelOfFlag V) := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change mapFlag x (mapFlag h V) = mapFlag h V ↔
    ∃ y : Sp4 k, mapFlag y V = V ∧ h * y * h⁻¹ = x
  constructor
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    rw [mapFlag_mul, mapFlag_mul, hx, mapFlag_inv_cancel]
  · rintro ⟨y, hy, rfl⟩
    rw [mapFlag_mul, mapFlag_mul, mapFlag_inv_cancel, hy]

lemma mem_stdFlag_v1 {k : Type} [Field k] (x : Fin 4 → k) :
    x ∈ (stdFlag k).v1 ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  simp only [stdFlag, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [h1, h2, h3]

lemma mem_stdFlag_v2 {k : Type} [Field k] (x : Fin 4 → k) :
    x ∈ (stdFlag k).v2 ↔ x 2 = 0 ∧ x 3 = 0 := by
  simp only [stdFlag, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h2, h3⟩
    refine ⟨x 0, x 1, ?_⟩
    ext i; fin_cases i <;> simp [h2, h3]

lemma mem_stdFlag_v3 {k : Type} [Field k] (x : Fin 4 → k) :
    x ∈ (stdFlag k).v3 ↔ x 3 = 0 := by
  simp only [stdFlag, Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
    simp
  · intro h3
    refine ⟨x 0, _, ⟨x 1, _, ⟨x 2, rfl⟩, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [h3]

lemma mem_flagLevel_stdFlag {k : Type} [Field k] (i : Fin 5) (x : Fin 4 → k) :
    x ∈ flagLevel (stdFlag k) i ↔ ∀ l : Fin 4, (i : ℕ) ≤ l → x l = 0 := by
  fin_cases i
  · simp only [flagLevel, Submodule.mem_bot, Nat.zero_le, forall_true_left]
    exact ⟨fun hx l => by simp [hx], fun h => funext h⟩
  · simp only [flagLevel, mem_stdFlag_v1]
    constructor
    · rintro ⟨h1, h2, h3⟩ l hl
      fin_cases l <;> simp_all
    · intro h
      exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  · simp only [flagLevel, mem_stdFlag_v2]
    constructor
    · rintro ⟨h2, h3⟩ l hl
      fin_cases l <;> simp_all
    · intro h
      exact ⟨h 2 (by decide), h 3 (by decide)⟩
  · simp only [flagLevel, mem_stdFlag_v3]
    constructor
    · intro h3 l hl
      fin_cases l <;> simp_all
    · intro h
      exact h 3 (by decide)
  · simp only [flagLevel, Submodule.mem_top, true_iff]
    intro l hl
    exfalso
    omega

lemma mem_BPlus_iff_upperTriangular {k : Type} [Field k] (g : Sp4 k) :
    g ∈ BPlus k ↔ ∀ i j : Fin 4, j < i → g.1 (Pi.single j 1) i = 0 := by
  change mapFlag g (stdFlag k) = stdFlag k ↔ _
  have hle_iff : mapFlag g (stdFlag k) = stdFlag k ↔
      (∀ x ∈ (stdFlag k).v1, g.1 x ∈ (stdFlag k).v1) ∧
      (∀ x ∈ (stdFlag k).v2, g.1 x ∈ (stdFlag k).v2) ∧
      (∀ x ∈ (stdFlag k).v3, g.1 x ∈ (stdFlag k).v3) := by
    constructor
    · intro hg
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have h1 : (stdFlag k).v1.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v1 :=
          congrArg SympFlag.v1 hg
        rw [← h1]
        exact Submodule.mem_map_of_mem hx
      · intro x hx
        have h2 : (stdFlag k).v2.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v2 :=
          congrArg SympFlag.v2 hg
        rw [← h2]
        exact Submodule.mem_map_of_mem hx
      · intro x hx
        have h3 : (stdFlag k).v3.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v3 :=
          congrArg SympFlag.v3 hg
        rw [← h3]
        exact Submodule.mem_map_of_mem hx
    · rintro ⟨h1, h2, h3⟩
      have he1 : (stdFlag k).v1.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v1 :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.map_le_iff_le_comap.mpr h1)
          (by simp [LinearEquiv.finrank_map_eq, (stdFlag k).dim1])
      have he2 : (stdFlag k).v2.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v2 :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.map_le_iff_le_comap.mpr h2)
          (by simp [LinearEquiv.finrank_map_eq, (stdFlag k).dim2])
      have he3 : (stdFlag k).v3.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = (stdFlag k).v3 :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.map_le_iff_le_comap.mpr h3)
          (by simp [LinearEquiv.finrank_map_eq, (stdFlag k).dim3])
      apply sympFlag_ext
      · simp [mapFlag, he1]
      · simp [mapFlag, he2]
      · simp [mapFlag, he3]
  rw [hle_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ i j hji
    fin_cases j
    · have hm : g.1 (Pi.single 0 1) ∈ (stdFlag k).v1 :=
        h1 _ ((mem_stdFlag_v1 _).mpr (by simp))
      rw [mem_stdFlag_v1] at hm
      fin_cases i <;> simp_all
    · have hm : g.1 (Pi.single 1 1) ∈ (stdFlag k).v2 :=
        h2 _ ((mem_stdFlag_v2 _).mpr (by simp))
      rw [mem_stdFlag_v2] at hm
      fin_cases i <;> simp_all
    · have hm : g.1 (Pi.single 2 1) ∈ (stdFlag k).v3 :=
        h3 _ ((mem_stdFlag_v3 _).mpr (by simp))
      rw [mem_stdFlag_v3] at hm
      fin_cases i <;> simp_all
    · fin_cases i <;> simp at hji
  · intro hut
    have hbasis : ∀ j : Fin 4, ∀ i : Fin 4, j < i → g.1 (Pi.single j 1) i = 0 := fun j i h => hut i j h
    have hx_decomp : ∀ x : Fin 4 → k,
        x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 + x 3 • Pi.single 3 1 := by
      intro x; ext i; fin_cases i <;> simp
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_stdFlag_v1] at hx ⊢
      have hxeq : x = x 0 • Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [hx.1, hx.2.1, hx.2.2]
      rw [hxeq, map_smul]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hbasis 0 1 (by decide), hbasis 0 2 (by decide), hbasis 0 3 (by decide)]
    · intro x hx
      rw [mem_stdFlag_v2] at hx ⊢
      have hxeq : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp [hx.1, hx.2]
      rw [hxeq, map_add, map_smul, map_smul]
      refine ⟨?_, ?_⟩ <;> simp [hbasis 0 2 (by decide), hbasis 0 3 (by decide),
        hbasis 1 2 (by decide), hbasis 1 3 (by decide)]
    · intro x hx
      rw [mem_stdFlag_v3] at hx ⊢
      have hxeq : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp [hx]
      rw [hxeq, map_add, map_add, map_smul, map_smul, map_smul]
      simp [hbasis 0 3 (by decide), hbasis 1 3 (by decide), hbasis 2 3 (by decide)]

/-- Construct an upper-triangular symplectic matrix from explicit forward and inverse maps. -/
def mkBPlus {k : Type} [Field k] (f finv : (Fin 4 → k) → (Fin 4 → k))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : k) x, f (c • x) = c • f x)
    (hl : ∀ x, finv (f x) = x) (hr : ∀ x, f (finv x) = x)
    (homega : ∀ x y, omega k (f x) (f y) = omega k x y)
    (hut : ∀ i j : Fin 4, j < i → f (Pi.single j 1) i = 0) :
    { g : Sp4 k // g ∈ BPlus k } :=
  let g : Sp4 k :=
    ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul, invFun := finv, left_inv := hl, right_inv := hr },
     homega⟩
  ⟨g, (mem_BPlus_iff_upperTriangular g).mpr hut⟩

lemma omega_single_left {k : Type} [Field k] (j : Fin 4) (y : Fin 4 → k) :
    omega k (Pi.single j (1 : k)) y =
      if (j : ℕ) ≤ 1 then y (Fin.rev j) else -y (Fin.rev j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [omega, show Fin.rev (0 : Fin 4) = 3 from rfl]
  · simp [omega, show Fin.rev (1 : Fin 4) = 2 from rfl]
  · simp [omega, show Fin.rev (2 : Fin 4) = 1 from rfl]
  · simp [omega, show Fin.rev (3 : Fin 4) = 0 from rfl]

lemma eq_stdFlag_of_borel_eq {k : Type} [Field k] (V : SympFlag k)
    (hB : borelOfFlag V = BPlus k) : V = stdFlag k := by
  let f1 : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
    if i = 0 then x 0 + x 1 else if i = 1 then x 1 else if i = 2 then x 2 - x 3 else x 3
  let f2 : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
    if i = 0 then x 0 else if i = 1 then x 1 + x 2 else if i = 2 then x 2 else x 3
  let f3 : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
    if i = 0 then x 0 + x 3 else if i = 1 then x 1 else if i = 2 then x 2 else x 3
  let f4 : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
    if i = 0 then x 0 + x 2 else if i = 1 then x 1 + x 3 else if i = 2 then x 2 else x 3
  obtain ⟨g1, hg1m, hg1_app⟩ : ∃ g1 : Sp4 k, g1 ∈ BPlus k ∧ ∀ x, g1.1 x = f1 x := by
    let g := mkBPlus (k := k) f1
      (fun x i => if i = 0 then x 0 - x 1 else if i = 1 then x 1 else if i = 2 then x 2 + x 3 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f1] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f1] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f1])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f1])
      (fun x y => by simp only [omega, f1, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f1])
    exact ⟨g.1, g.2, fun _ => rfl⟩
  obtain ⟨g2, hg2m, hg2_app⟩ : ∃ g2 : Sp4 k, g2 ∈ BPlus k ∧ ∀ x, g2.1 x = f2 x := by
    let g := mkBPlus (k := k) f2
      (fun x i => if i = 0 then x 0 else if i = 1 then x 1 - x 2 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f2] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f2] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f2])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f2])
      (fun x y => by simp only [omega, f2, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f2])
    exact ⟨g.1, g.2, fun _ => rfl⟩
  obtain ⟨g3, hg3m, hg3_app⟩ : ∃ g3 : Sp4 k, g3 ∈ BPlus k ∧ ∀ x, g3.1 x = f3 x := by
    let g := mkBPlus (k := k) f3
      (fun x i => if i = 0 then x 0 - x 3 else if i = 1 then x 1 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f3] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f3] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f3])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f3])
      (fun x y => by simp only [omega, f3, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f3])
    exact ⟨g.1, g.2, fun _ => rfl⟩
  obtain ⟨g4, hg4m, hg4_app⟩ : ∃ g4 : Sp4 k, g4 ∈ BPlus k ∧ ∀ x, g4.1 x = f4 x := by
    let g := mkBPlus (k := k) f4
      (fun x i => if i = 0 then x 0 - x 2 else if i = 1 then x 1 - x 3 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f4] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f4] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f4])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f4])
      (fun x y => by simp only [omega, f4, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f4])
    exact ⟨g.1, g.2, fun _ => rfl⟩
  have hg_mem : ∀ g ∈ BPlus k, mapFlag g V = V := fun g hg => by
    rw [← hB] at hg; exact hg
  have hv1_eq : V.v1 = (stdFlag k).v1 := by
    have hne : V.v1 ≠ ⊥ := fun h => by
      have := V.dim1; rw [h, finrank_bot] at this; exact absurd this (by decide)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1_span : V.v1 = Submodule.span k {v} := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)) ?_).symm
      rw [finrank_span_singleton hv0, V.dim1]
    have hfix : ∀ (g : Sp4 k), g ∈ BPlus k →
        (∀ x, g.1 (g.1 x - x) = g.1 x - x) → g.1 v = v := by
      intro g hg hnil
      have hgv : g.1 v ∈ V.v1 := by
        have hmap : V.v1.map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) = V.v1 :=
          congrArg SympFlag.v1 (hg_mem g hg)
        rw [← hmap]; exact Submodule.mem_map_of_mem hv
      rw [h1_span, Submodule.mem_span_singleton] at hgv
      rcases hgv with ⟨c, hc⟩
      have hnil_v : g.1 (g.1 v - v) - (g.1 v - v) = 0 := by
        rw [hnil v, sub_self]
      have hgv1 : g.1 v - v = (c - 1) • v := by rw [← hc, sub_smul, one_smul]
      have hgv2 : g.1 (g.1 v - v) - (g.1 v - v) = ((c - 1) * (c - 1)) • v := by
        rw [hgv1, map_smul, ← hc, smul_smul, ← sub_smul]
        congr 1; ring
      have h2 : ((c - 1) * (c - 1)) • v = 0 := hgv2.symm.trans hnil_v
      rcases smul_eq_zero.mp h2 with hc0 | hv0'
      · have hc1 : c = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp hc0)
        simpa [hc1] using hc.symm
      · exact absurd hv0' hv0
    have hf1 := hfix g1 hg1m (fun x => by
      ext i
      simp only [hg1_app, Pi.sub_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [f1] <;> ring)
    have hf2 := hfix g2 hg2m (fun x => by
      ext i
      simp only [hg2_app, Pi.sub_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [f2] <;> ring)
    have hf3 := hfix g3 hg3m (fun x => by
      ext i
      simp only [hg3_app, Pi.sub_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [f3] <;> ring)
    have hv1 : v 1 = 0 := by
      have h := congrFun hf1 0; rw [hg1_app] at h; simp [f1] at h; exact h
    have hv2 : v 2 = 0 := by
      have h := congrFun hf2 1; rw [hg2_app] at h; simp [f2] at h; exact h
    have hv3 : v 3 = 0 := by
      have h := congrFun hf3 0; rw [hg3_app] at h; simp [f3] at h; exact h
    have hv_std : v ∈ (stdFlag k).v1 := (mem_stdFlag_v1 v).mpr ⟨hv1, hv2, hv3⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [V.dim1, (stdFlag k).dim1])
    rw [h1_span, Submodule.span_le, Set.singleton_subset_iff]
    exact hv_std
  have hv2_eq : V.v2 = (stdFlag k).v2 := by
    have hmap2 : ∀ g ∈ BPlus k, ∀ x ∈ V.v2, g.1 x ∈ V.v2 := fun g hg x hx => by
      have h2 := congrArg SympFlag.v2 (hg_mem g hg)
      rw [← h2]; exact Submodule.mem_map_of_mem hx
    by_cases h3 : ∃ v ∈ V.v2, v 3 ≠ 0
    · rcases h3 with ⟨v, hv, hv3⟩
      have he0 : Pi.single 0 (1 : k) ∈ V.v2 := by
        have hdiff : g3.1 v - v ∈ V.v2 := V.v2.sub_mem (hmap2 g3 hg3m v hv) hv
        have heq : g3.1 v - v = v 3 • Pi.single 0 1 := by
          ext i
          simp only [Pi.sub_apply, hg3_app, Pi.smul_apply, smul_eq_mul, Pi.single_apply, f3]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp
        rw [heq] at hdiff
        simpa [hv3] using V.v2.smul_mem (v 3)⁻¹ hdiff
      have he1 : Pi.single 1 (1 : k) ∈ V.v2 := by
        have hdiff : g4.1 v - v ∈ V.v2 := V.v2.sub_mem (hmap2 g4 hg4m v hv) hv
        have heq : g4.1 v - v = v 2 • Pi.single 0 1 + v 3 • Pi.single 1 1 := by
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, hg4_app, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, f4]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp
        rw [heq] at hdiff
        have hsub : v 3 • Pi.single 1 (1 : k) ∈ V.v2 := by
          simpa using V.v2.sub_mem hdiff (V.v2.smul_mem (v 2) he0)
        simpa [hv3] using V.v2.smul_mem (v 3)⁻¹ hsub
      refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [(stdFlag k).dim2, V.dim2])).symm
      rw [show (stdFlag k).v2 = Submodule.span k {Pi.single 0 1, Pi.single 1 1} from rfl,
        Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    · push Not at h3
      by_cases h2 : ∃ v ∈ V.v2, v 2 ≠ 0
      · rcases h2 with ⟨v, hv, hv2⟩
        have hv3 : v 3 = 0 := h3 v hv
        have he1 : Pi.single 1 (1 : k) ∈ V.v2 := by
          have hdiff : g2.1 v - v ∈ V.v2 := V.v2.sub_mem (hmap2 g2 hg2m v hv) hv
          have heq : g2.1 v - v = v 2 • Pi.single 1 1 := by
            ext i
            simp only [Pi.sub_apply, hg2_app, Pi.smul_apply, smul_eq_mul, Pi.single_apply, f2]
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp
          rw [heq] at hdiff
          simpa [hv2] using V.v2.smul_mem (v 2)⁻¹ hdiff
        have he0 : Pi.single 0 (1 : k) ∈ V.v2 := by
          have hdiff : g4.1 v - v ∈ V.v2 := V.v2.sub_mem (hmap2 g4 hg4m v hv) hv
          have heq : g4.1 v - v = v 2 • Pi.single 0 1 := by
            ext i
            simp only [Pi.sub_apply, hg4_app, Pi.smul_apply, smul_eq_mul, Pi.single_apply, f4]
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [hv3]
          rw [heq] at hdiff
          simpa [hv2] using V.v2.smul_mem (v 2)⁻¹ hdiff
        refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [(stdFlag k).dim2, V.dim2])).symm
        rw [show (stdFlag k).v2 = Submodule.span k {Pi.single 0 1, Pi.single 1 1} from rfl,
          Submodule.span_le]
        rintro x (rfl | rfl) <;> assumption
      · push Not at h2
        refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [V.dim2, (stdFlag k).dim2])
        intro v hv
        exact (mem_stdFlag_v2 v).mpr ⟨h2 v hv, h3 v hv⟩
  have hv3_eq : V.v3 = (stdFlag k).v3 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [V.dim3, (stdFlag k).dim3])
    intro y hy
    have he0 : Pi.single 0 (1 : k) ∈ V.v1 := by
      rw [hv1_eq]; exact (mem_stdFlag_v1 _).mpr (by simp)
    have hor := V.orth13 (Pi.single 0 (1 : k)) he0 y hy
    rw [omega_single_left 0 y] at hor
    exact (mem_stdFlag_v3 y).mpr (by simpa [show Fin.rev (0 : Fin 4) = 3 from rfl] using hor)
  exact sympFlag_ext hv1_eq hv2_eq hv3_eq

lemma flagLevel_mapFlag {k : Type} [Field k] (g : Sp4 k) (V : SympFlag k) (i : Fin 5) :
    flagLevel (mapFlag g V) i = (flagLevel V i).map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) := by
  fin_cases i
  · simp [flagLevel]
  · simp [flagLevel, mapFlag]
  · simp [flagLevel, mapFlag]
  · simp [flagLevel, mapFlag]
  · simp [flagLevel, Submodule.map_top]

lemma mem_span_single_finset {k : Type} [Field k] (S : Finset (Fin 4)) (x : Fin 4 → k) :
    x ∈ Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) '' (S : Set (Fin 4))) ↔
      ∀ l : Fin 4, l ∉ S → x l = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => ∀ l : Fin 4, l ∉ S → y l = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l, hl, rfl⟩ m hm
      simp [show l ≠ m from fun h => hm (h ▸ hl)]
    · intro l _; rfl
    · intro y z _ _ hy hz l hl
      simp [hy l hl, hz l hl]
    · intro c y _ hy l hl
      simp [hy l hl]
  · intro hx
    have hsum : x = ∑ l ∈ S, x l • Pi.single l (1 : k) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hm : m ∈ S
      · simp [hm]
      · simp [hm, hx m hm]
    rw [hsum]
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨l, hl, rfl⟩

lemma finrank_span_single_finset {k : Type} [Field k] (S : Finset (Fin 4)) :
    Module.finrank k
        (↥(Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) '' (S : Set (Fin 4))))) =
      S.card := by
  have hrange :
      ((fun l : Fin 4 => Pi.single l (1 : k)) '' (S : Set (Fin 4))) =
        Set.range (fun l : ↥S => Pi.single (M := fun _ : Fin 4 => k) l.1 (1 : k)) := by
    ext y; simp
  have hli : LinearIndependent k (fun l : ↥S => Pi.single (M := fun _ : Fin 4 => k) l.1 (1 : k)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
    have hcomp := congrFun hc l.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Pi.zero_apply] at hcomp
    simpa [Subtype.coe_inj] using hcomp
  rw [hrange]
  simpa [Fintype.card_coe] using finrank_span_eq_card hli

lemma flagLevel_stdFlag_eq {k : Type} [Field k] (i : Fin 5) :
    flagLevel (stdFlag k) i =
      Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) ''
        ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i : Finset (Fin 4)) : Set (Fin 4))) := by
  ext x
  rw [mem_flagLevel_stdFlag, mem_span_single_finset]
  simp [not_lt]

lemma flagLevel_weylRep_stdFlag {k : Type} [Field k] (w : WeylSp4) (j : Fin 5) :
    flagLevel (mapFlag (weylRep k w) (stdFlag k)) j =
      Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) ''
        (((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1 : Finset (Fin 4)) :
          Set (Fin 4))) := by
  rw [flagLevel_mapFlag, flagLevel_stdFlag_eq]
  have himg : ∀ l : Fin 4,
      (weylRep k w).1 (Pi.single l (1 : k)) = weylSign k w l • Pi.single (w.1 l) (1 : k) := by
    intro l
    ext m
    change weylSign k w (w.1.symm m) * Pi.single (M := fun _ : Fin 4 => k) l (1 : k) (w.1.symm m) =
      weylSign k w l * Pi.single (M := fun _ : Fin 4 => k) (w.1 l) (1 : k) m
    by_cases hm : w.1 l = m
    · subst hm; simp
    · have hne : l ≠ w.1.symm m := fun h => hm (by simp [h])
      simp [hm, hne]
  have hunit : ∀ l : Fin 4, weylSign k w l ≠ 0 := by
    intro l; simp only [weylSign]; split_ifs <;> simp
  ext x
  rw [mem_span_single_finset]
  simp only [Submodule.mem_map, mem_span_single_finset, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩ m hm
    have hsm : w.1.symm m ∉ Finset.univ.filter (fun l : Fin 4 => (l : ℕ) < j) := by
      intro hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hm ⟨w.1.symm m, hmem, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsm
    change weylSign k w (w.1.symm m) * y (w.1.symm m) = 0
    rw [hy (w.1.symm m) hsm, mul_zero]
  · intro hx
    refine ⟨(weylRep k w).1.symm x, ?_, by simp⟩
    intro l hl
    change weylSign k w l * x (w.1 l) = 0
    have hnotin : ¬ ∃ l' : Fin 4, (l' : ℕ) < j ∧ w.1 l' = w.1 l := by
      rintro ⟨l', hl', heq⟩
      have he : l' = l := w.1.injective heq
      omega
    rw [hx (w.1 l) hnotin, mul_zero]

lemma finrank_inter_std_weyl {k : Type} [Field k] (w : WeylSp4) (i j : Fin 5) :
    Module.finrank k
        (↥(flagLevel (stdFlag k) i ⊓ flagLevel (mapFlag (weylRep k w) (stdFlag k)) j)) =
      ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩
        (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1).card := by
  let S : Finset (Fin 4) := Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i
  let T : Finset (Fin 4) := (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1
  have hinter :
      flagLevel (stdFlag k) i ⊓ flagLevel (mapFlag (weylRep k w) (stdFlag k)) j =
        Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) '' ((S ∩ T : Finset (Fin 4)) : Set (Fin 4))) := by
    rw [flagLevel_stdFlag_eq, flagLevel_weylRep_stdFlag]
    ext x
    simp only [Submodule.mem_inf, mem_span_single_finset, Finset.mem_inter,
      not_and_or]
    constructor
    · rintro ⟨hx1, hx2⟩ l (hl | hl)
      · exact hx1 l hl
      · exact hx2 l hl
    · intro hx
      exact ⟨fun l hl => hx l (Or.inl hl), fun l hl => hx l (Or.inr hl)⟩
  rw [hinter]
  exact finrank_span_single_finset (S ∩ T)

lemma FlagRelPos_of_exists_BPlus {k : Type} [Field k] (w : WeylSp4) (V : SympFlag k)
    (hV : ∃ g ∈ BPlus k, V = mapFlag (g * weylRep k w) (stdFlag k)) :
    FlagRelPos k w V := by
  rcases hV with ⟨g, hg, rfl⟩
  intro i j
  have hg_lvl : flagLevel (stdFlag k) i =
      (flagLevel (stdFlag k) i).map (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) := by
    fin_cases i
    · simp [flagLevel]
    · exact (congrArg SympFlag.v1 hg).symm
    · exact (congrArg SympFlag.v2 hg).symm
    · exact (congrArg SympFlag.v3 hg).symm
    · simp [flagLevel, Submodule.map_top]
  have hmap_inter :
      flagLevel (stdFlag k) i ⊓ flagLevel (mapFlag (g * weylRep k w) (stdFlag k)) j =
        (flagLevel (stdFlag k) i ⊓ flagLevel (mapFlag (weylRep k w) (stdFlag k)) j).map
          (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) := by
    rw [mapFlag_mul, flagLevel_mapFlag g (mapFlag (weylRep k w) (stdFlag k)) j]
    nth_rw 1 [hg_lvl]
    exact (Submodule.map_inf (g.1 : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) g.1.injective).symm
  rw [hmap_inter, LinearEquiv.finrank_map_eq]
  exact finrank_inter_std_weyl w i j

lemma exists_BPlus_clear_v1 {k : Type} [Field k] (j₁ : Fin 4) (v₁ : Fin 4 → k)
    (hv₁_j₁ : v₁ j₁ = 1) (hv₁_max : ∀ r : Fin 4, j₁ < r → v₁ r = 0) :
    ∃ g₁ ∈ BPlus k, g₁.1 (Pi.single j₁ 1) = v₁ := by
  rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨1, (BPlus k).one_mem, ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [hv₁_j₁, hv₁_max 1 (by decide), hv₁_max 2 (by decide), hv₁_max 3 (by decide)]
  · let a := v₁ 0
    let f : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
      if i = 0 then x 0 + a * x 1 else if i = 1 then x 1 else if i = 2 then x 2 - a * x 3 else x 3
    let g := mkBPlus (k := k) f
      (fun x i => if i = 0 then x 0 - a * x 1 else if i = 1 then x 1 else if i = 2 then x 2 + a * x 3 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x y => by simp only [omega, f, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f])
    refine ⟨g.1, g.2, ?_⟩
    ext i
    change f (Pi.single 1 1) i = v₁ i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [f, a, hv₁_j₁, hv₁_max 2 (by decide), hv₁_max 3 (by decide)]
  · let a := v₁ 0; let b := v₁ 1
    let f : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
      if i = 0 then x 0 + a * x 2 else if i = 1 then x 1 + b * x 2 + a * x 3 else if i = 2 then x 2 else x 3
    let g := mkBPlus (k := k) f
      (fun x i => if i = 0 then x 0 - a * x 2 else if i = 1 then x 1 - b * x 2 - a * x 3 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x y => by simp only [omega, f, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f])
    refine ⟨g.1, g.2, ?_⟩
    ext i
    change f (Pi.single 2 1) i = v₁ i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [f, a, b, hv₁_j₁, hv₁_max 3 (by decide)]
  · let a := v₁ 0; let b := v₁ 1; let c := v₁ 2
    let f : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
      if i = 0 then x 0 - c * x 1 + b * x 2 + a * x 3 else if i = 1 then x 1 + b * x 3 else if i = 2 then x 2 + c * x 3 else x 3
    let g := mkBPlus (k := k) f
      (fun x i => if i = 0 then x 0 + c * x 1 - b * x 2 - a * x 3 else if i = 1 then x 1 - b * x 3 else if i = 2 then x 2 - c * x 3 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun r x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x y => by simp only [omega, f, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f])
    refine ⟨g.1, g.2, ?_⟩
    ext i
    change f (Pi.single 3 1) i = v₁ i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [f, a, b, c, hv₁_j₁]

lemma exists_BPlus_clear_v2 {k : Type} [Field k] (j₁ j₂ : Fin 4)
    (hj₂_ne_j₁ : j₂ ≠ j₁) (hj₂_ne_rev : j₂ ≠ Fin.rev j₁) (v₂ : Fin 4 → k)
    (hv₂_j₂ : v₂ j₂ = 1) (hv₂_j₁ : v₂ j₁ = 0) (hv₂_rev : v₂ (Fin.rev j₁) = 0)
    (hv₂_max : ∀ r : Fin 4, j₂ < r → v₂ r = 0) :
    ∃ g₂ ∈ BPlus k, g₂.1 (Pi.single j₁ 1) = Pi.single j₁ 1 ∧ g₂.1 (Pi.single j₂ 1) = v₂ := by
  rcases (show j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨1, (BPlus k).one_mem, rfl, ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [hv₂_j₂, hv₂_max 1 (by decide), hv₂_max 2 (by decide), hv₂_max 3 (by decide)]
  · have hv₂_0 : v₂ 0 = 0 := by
      rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hv₂_j₁
      · exact absurd rfl hj₂_ne_j₁
      · exact absurd rfl hj₂_ne_rev
      · exact hv₂_rev
    refine ⟨1, (BPlus k).one_mem, rfl, ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [hv₂_0, hv₂_j₂, hv₂_max 2 (by decide), hv₂_max 3 (by decide)]
  · let d := v₂ 1
    let f : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
      if i = 0 then x 0 else if i = 1 then x 1 + d * x 2 else if i = 2 then x 2 else x 3
    let g := mkBPlus (k := k) f
      (fun x i => if i = 0 then x 0 else if i = 1 then x 1 - d * x 2 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x y => by simp only [omega, f, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f])
    have hv₂_0 : v₂ 0 = 0 := by
      rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
      · exact hv₂_j₁
      · exact absurd rfl hj₂_ne_rev
      · exact absurd rfl hj₂_ne_j₁
      · exact hv₂_rev
    refine ⟨g.1, g.2, ?_, ?_⟩
    · rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
      · ext i; change f (Pi.single 0 1) i = Pi.single (M := fun _ : Fin 4 => k) 0 (1 : k) i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f]
      · exact absurd rfl hj₂_ne_rev
      · exact absurd rfl hj₂_ne_j₁
      · ext i; change f (Pi.single 3 1) i = Pi.single (M := fun _ : Fin 4 => k) 3 (1 : k) i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f]
    · ext i
      change f (Pi.single 2 1) i = v₂ i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [f, d, hv₂_0, hv₂_j₂, hv₂_max 3 (by decide)]
  · let d := v₂ 0
    let f : (Fin 4 → k) → (Fin 4 → k) := fun x i =>
      if i = 0 then x 0 + d * x 3 else if i = 1 then x 1 else if i = 2 then x 2 else x 3
    let g := mkBPlus (k := k) f
      (fun x i => if i = 0 then x 0 - d * x 3 else if i = 1 then x 1 else if i = 2 then x 2 else x 3)
      (fun x y => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun c x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f] <;> ring)
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x => by ext i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f])
      (fun x y => by simp only [omega, f, Fin.reduceEq, ↓reduceIte]; ring)
      (fun i j h => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | exfalso; omega | simp [f])
    have hv₂_12 : v₂ 1 = 0 ∧ v₂ 2 = 0 := by
      rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
      · exact absurd rfl hj₂_ne_rev
      · exact ⟨hv₂_j₁, hv₂_rev⟩
      · exact ⟨hv₂_rev, hv₂_j₁⟩
      · exact absurd rfl hj₂_ne_j₁
    refine ⟨g.1, g.2, ?_, ?_⟩
    · rcases (show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 by omega) with rfl | rfl | rfl | rfl
      · exact absurd rfl hj₂_ne_rev
      · ext i; change f (Pi.single 1 1) i = Pi.single (M := fun _ : Fin 4 => k) 1 (1 : k) i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f]
      · ext i; change f (Pi.single 2 1) i = Pi.single (M := fun _ : Fin 4 => k) 2 (1 : k) i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [f]
      · exact absurd rfl hj₂_ne_j₁
    · ext i
      change f (Pi.single 3 1) i = v₂ i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [f, d, hv₂_12.1, hv₂_12.2, hv₂_j₂]

lemma exists_bruhat_flag {k : Type} [Field k] (V : SympFlag k) :
    ∃ g ∈ BPlus k, ∃ w' : WeylSp4, V = mapFlag (g * weylRep k w') (stdFlag k) := by
  classical
  have hne1 : V.v1 ≠ ⊥ := fun h => by
    have := V.dim1; rw [h, finrank_bot] at this; exact absurd this (by decide)
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  have hex1 : ∃ j : Fin 4, v₀ j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv₀_ne (funext hall)
  let S₁ : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 => v₀ j ≠ 0
  have hS₁ : S₁.Nonempty := by rcases hex1 with ⟨j, hj⟩; exact ⟨j, by simp [S₁, hj]⟩
  obtain ⟨j₁, hj₁_ne, hj₁_max⟩ :
      ∃ j₁ : Fin 4, v₀ j₁ ≠ 0 ∧ ∀ r : Fin 4, j₁ < r → v₀ r = 0 := by
    refine ⟨S₁.max' hS₁, (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)).2, fun r hr => ?_⟩
    by_contra hr0
    have hrm : r ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
    exact absurd (Finset.le_max' S₁ r hrm) (not_le.mpr hr)
  let v₁ : Fin 4 → k := (v₀ j₁)⁻¹ • v₀
  have hv₁_mem : v₁ ∈ V.v1 := V.v1.smul_mem _ hv₀
  have hv₁_j₁ : v₁ j₁ = 1 := by simp [v₁, hj₁_ne]
  have hv₁_max : ∀ r : Fin 4, j₁ < r → v₁ r = 0 := by
    intro r hr; simp [v₁, hj₁_max r hr]
  have hg₁_exists := exists_BPlus_clear_v1 j₁ v₁ hv₁_j₁ hv₁_max
  rcases hg₁_exists with ⟨g₁, hg₁, hg₁_eq⟩
  let V' : SympFlag k := mapFlag g₁⁻¹ V
  have hej₁ : Pi.single j₁ (1 : k) ∈ V'.v1 := by
    change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ V.v1.map (g₁⁻¹ : Sp4 k).1.toLinearMap
    rw [Submodule.mem_map]
    refine ⟨v₁, hv₁_mem, ?_⟩
    rw [← hg₁_eq]
    exact (g₁.1).symm_apply_apply _
  have hV'1 : V'.v1 = Submodule.span k {Pi.single j₁ (1 : k)} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hej₁)) ?_).symm
    have hne : (Pi.single j₁ (1 : k) : Fin 4 → k) ≠ 0 := by
      intro h
      have h0 : (Pi.single j₁ (1 : k) : Fin 4 → k) j₁ = 0 := congrFun h j₁
      simp at h0
    rw [finrank_span_singleton hne, V'.dim1]
  have hV'3_orth : ∀ y ∈ V'.v3, y (Fin.rev j₁) = 0 := by
    intro y hy
    have hor := V'.orth13 (Pi.single j₁ (1 : k)) hej₁ y hy
    rw [omega_single_left] at hor
    by_cases hj : (j₁ : ℕ) ≤ 1
    · rw [if_pos hj] at hor; exact hor
    · rw [if_neg hj, neg_eq_zero] at hor; exact hor
  have hne12 : V'.v1 < V'.v2 := lt_of_le_of_ne V'.h12 fun h => by
    have := congrArg (fun S : Submodule k (Fin 4 → k) => Module.finrank k S) h
    rw [V'.dim1, V'.dim2] at this
    exact absurd this (by decide)
  obtain ⟨u, hu, hu_not⟩ := SetLike.exists_of_lt hne12
  let v₂' : Fin 4 → k := u - u j₁ • Pi.single j₁ (1 : k)
  have hv₂'_mem : v₂' ∈ V'.v2 := V'.v2.sub_mem hu (V'.v2.smul_mem _ (V'.h12 hej₁))
  have hv₂'_ne : v₂' ≠ 0 := by
    intro h0
    apply hu_not
    have heq : u = u j₁ • Pi.single j₁ (1 : k) := sub_eq_zero.mp h0
    rw [heq, hV'1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hv₂'_j₁ : v₂' j₁ = 0 := by simp [v₂']
  have hv₂'_rev : v₂' (Fin.rev j₁) = 0 := hV'3_orth v₂' (V'.h23 hv₂'_mem)
  have hex2 : ∃ j : Fin 4, v₂' j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv₂'_ne (funext hall)
  let S₂ : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 => v₂' j ≠ 0
  have hS₂ : S₂.Nonempty := by rcases hex2 with ⟨j, hj⟩; exact ⟨j, by simp [S₂, hj]⟩
  obtain ⟨j₂, hj₂_ne, hj₂_max⟩ :
      ∃ j₂ : Fin 4, v₂' j₂ ≠ 0 ∧ ∀ r : Fin 4, j₂ < r → v₂' r = 0 := by
    refine ⟨S₂.max' hS₂, (Finset.mem_filter.mp (Finset.max'_mem S₂ hS₂)).2, fun r hr => ?_⟩
    by_contra hr0
    exact absurd (Finset.le_max' S₂ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩))
      (not_le.mpr hr)
  let v₂ : Fin 4 → k := (v₂' j₂)⁻¹ • v₂'
  have hv₂_mem : v₂ ∈ V'.v2 := V'.v2.smul_mem _ hv₂'_mem
  have hv₂_j₂ : v₂ j₂ = 1 := by simp [v₂, hj₂_ne]
  have hv₂_j₁ : v₂ j₁ = 0 := by simp [v₂, hv₂'_j₁]
  have hv₂_rev : v₂ (Fin.rev j₁) = 0 := by simp [v₂, hv₂'_rev]
  have hv₂_max : ∀ r : Fin 4, j₂ < r → v₂ r = 0 := fun r hr => by simp [v₂, hj₂_max r hr]
  have hj₂_ne_j₁ : j₂ ≠ j₁ := fun h => by rw [h, hv₂_j₁] at hv₂_j₂; exact zero_ne_one hv₂_j₂
  have hj₂_ne_rev : j₂ ≠ Fin.rev j₁ := fun h => by rw [h, hv₂_rev] at hv₂_j₂; exact zero_ne_one hv₂_j₂
  have hg₂_exists := exists_BPlus_clear_v2 j₁ j₂ hj₂_ne_j₁ hj₂_ne_rev v₂
    hv₂_j₂ hv₂_j₁ hv₂_rev hv₂_max
  rcases hg₂_exists with ⟨g₂, hg₂, hg₂_1, hg₂_2⟩
  let f : Fin 4 → Fin 4 := ![j₁, j₂, Fin.rev j₂, Fin.rev j₁]
  let finv : Fin 4 → Fin 4 := fun x =>
    if x = j₁ then 0 else if x = j₂ then 1 else if x = Fin.rev j₂ then 2 else 3
  have hf_left : ∀ i : Fin 4, finv (f i) = i := by
    have hall : ∀ (a b : Fin 4), b ≠ a → b ≠ Fin.rev a → ∀ i : Fin 4,
        (fun x => if x = a then (0 : Fin 4) else if x = b then 1
          else if x = Fin.rev b then 2 else 3)
          ((![a, b, Fin.rev b, Fin.rev a] : Fin 4 → Fin 4) i) = i := by
      decide
    exact hall j₁ j₂ hj₂_ne_j₁ hj₂_ne_rev
  have hf_right : ∀ x : Fin 4, f (finv x) = x := by
    have hall : ∀ (a b : Fin 4), b ≠ a → b ≠ Fin.rev a → ∀ x : Fin 4,
        (![a, b, Fin.rev b, Fin.rev a] : Fin 4 → Fin 4)
          (if x = a then 0 else if x = b then 1 else if x = Fin.rev b then 2 else 3) = x := by
      decide
    exact hall j₁ j₂ hj₂_ne_j₁ hj₂_ne_rev
  have hf_rev : ∀ i : Fin 4, f (Fin.rev i) = Fin.rev (f i) := by
    have hall : ∀ (a b i : Fin 4),
        (![a, b, Fin.rev b, Fin.rev a] : Fin 4 → Fin 4) (Fin.rev i) =
          Fin.rev ((![a, b, Fin.rev b, Fin.rev a] : Fin 4 → Fin 4) i) := by
      decide
    exact hall j₁ j₂
  let w' : WeylSp4 := ⟨⟨f, finv, hf_left, hf_right⟩, hf_rev⟩
  let V'' : SympFlag k := mapFlag g₂⁻¹ V'
  have hV''_eq : V'' = mapFlag (weylRep k w') (stdFlag k) := by
    have hv1'' : V''.v1 = (mapFlag (weylRep k w') (stdFlag k)).v1 := by
      have hm1 : Pi.single j₁ (1 : k) ∈ V''.v1 := by
        change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ V'.v1.map (g₂⁻¹ : Sp4 k).1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single j₁ 1, hej₁, ?_⟩
        nth_rw 1 [← hg₂_1]; exact (g₂.1).symm_apply_apply _
      have hm1' : Pi.single j₁ (1 : k) ∈ (mapFlag (weylRep k w') (stdFlag k)).v1 := by
        change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ (stdFlag k).v1.map (weylRep k w').1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single 0 1, (mem_stdFlag_v1 _).mpr (by simp), ?_⟩
        have h0 : w'.1 0 = j₁ := rfl
        have hw0 : (weylRep k w').1 (Pi.single 0 (1 : k)) = weylSign k w' 0 • Pi.single j₁ 1 := by
          ext m
          change weylSign k w' (w'.1.symm m) *
              Pi.single (M := fun _ : Fin 4 => k) 0 (1 : k) (w'.1.symm m) =
            weylSign k w' 0 * Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) m
          by_cases hm : j₁ = m
          · subst hm; have hsym : w'.1.symm j₁ = 0 := hf_left 0; simp [hsym, Pi.single_apply]
          · have hsym : w'.1.symm m ≠ 0 := fun h => hm (by rw [← h0, ← h, Equiv.apply_symm_apply])
            simp [Pi.single_apply, hm, hsym]
        change (weylRep k w').1 (Pi.single 0 (1 : k)) = Pi.single j₁ (1 : k)
        rw [hw0, weylSign]; simp
      have hne : (Pi.single j₁ (1 : k) : Fin 4 → k) ≠ 0 := by
        intro h
        have h0 : (Pi.single j₁ (1 : k) : Fin 4 → k) j₁ = 0 := congrFun h j₁
        simp at h0
      have ha : V''.v1 = Submodule.span k {Pi.single j₁ (1 : k)} :=
        (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm1))
          (by rw [finrank_span_singleton hne, V''.dim1])).symm
      have hb : (mapFlag (weylRep k w') (stdFlag k)).v1 = Submodule.span k {Pi.single j₁ (1 : k)} :=
        (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm1'))
          (by rw [finrank_span_singleton hne, (mapFlag (weylRep k w') (stdFlag k)).dim1])).symm
      exact ha.trans hb.symm
    have hv2'' : V''.v2 = (mapFlag (weylRep k w') (stdFlag k)).v2 := by
      have hm1 : Pi.single j₁ (1 : k) ∈ V''.v2 := by
        apply V''.h12
        rw [hv1'']
        change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ (stdFlag k).v1.map (weylRep k w').1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single 0 1, (mem_stdFlag_v1 _).mpr (by simp), ?_⟩
        ext m
        have h0 : w'.1 0 = j₁ := rfl
        change weylSign k w' (w'.1.symm m) *
            Pi.single (M := fun _ : Fin 4 => k) 0 (1 : k) (w'.1.symm m) =
          Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) m
        by_cases hm : j₁ = m
        · subst hm; have hsym : w'.1.symm j₁ = 0 := hf_left 0; simp [hsym, weylSign, Pi.single_apply]
        · have hsym : w'.1.symm m ≠ 0 := fun h => hm (by rw [← h0, ← h, Equiv.apply_symm_apply])
          simp [Pi.single_apply, hm, hsym]
      have hm2 : Pi.single j₂ (1 : k) ∈ V''.v2 := by
        change Pi.single (M := fun _ : Fin 4 => k) j₂ (1 : k) ∈ V'.v2.map (g₂⁻¹ : Sp4 k).1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨v₂, hv₂_mem, ?_⟩
        rw [← hg₂_2]; exact (g₂.1).symm_apply_apply _
      have hm1' : Pi.single j₁ (1 : k) ∈ (mapFlag (weylRep k w') (stdFlag k)).v2 := by
        apply (mapFlag (weylRep k w') (stdFlag k)).h12
        change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ (stdFlag k).v1.map (weylRep k w').1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single 0 1, (mem_stdFlag_v1 _).mpr (by simp), ?_⟩
        ext m
        have h0 : w'.1 0 = j₁ := rfl
        change weylSign k w' (w'.1.symm m) *
            Pi.single (M := fun _ : Fin 4 => k) 0 (1 : k) (w'.1.symm m) =
          Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) m
        by_cases hm : j₁ = m
        · subst hm; have hsym : w'.1.symm j₁ = 0 := hf_left 0; simp [hsym, weylSign, Pi.single_apply]
        · have hsym : w'.1.symm m ≠ 0 := fun h => hm (by rw [← h0, ← h, Equiv.apply_symm_apply])
          simp [Pi.single_apply, hm, hsym]
      have hm2' : Pi.single j₂ (1 : k) ∈ (mapFlag (weylRep k w') (stdFlag k)).v2 := by
        change Pi.single (M := fun _ : Fin 4 => k) j₂ (1 : k) ∈ (stdFlag k).v2.map (weylRep k w').1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single 1 1, (mem_stdFlag_v2 _).mpr (by simp), ?_⟩
        ext m
        have h1 : w'.1 1 = j₂ := rfl
        change weylSign k w' (w'.1.symm m) *
            Pi.single (M := fun _ : Fin 4 => k) 1 (1 : k) (w'.1.symm m) =
          Pi.single (M := fun _ : Fin 4 => k) j₂ (1 : k) m
        by_cases hm : j₂ = m
        · subst hm; have hsym : w'.1.symm j₂ = 1 := hf_left 1; simp [hsym, weylSign, Pi.single_apply]
        · have hsym : w'.1.symm m ≠ 1 := fun h => hm (by rw [← h1, ← h, Equiv.apply_symm_apply])
          simp [Pi.single_apply, hm, hsym]
      have hli : LinearIndependent k ![Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k),
          Pi.single (M := fun _ : Fin 4 => k) j₂ (1 : k)] := by
        refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
        have hcj1 := congrFun hc j₁
        have hcj2 := congrFun hc j₂
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hcj1 hcj2
        rw [if_neg hj₂_ne_j₁.symm] at hcj1
        rw [if_neg hj₂_ne_j₁] at hcj2
        simp only [ite_true, mul_one, mul_zero, add_zero, zero_add] at hcj1 hcj2
        fin_cases i
        · exact hcj1
        · exact hcj2
      have hspan : Set.range ![Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k),
          Pi.single (M := fun _ : Fin 4 => k) j₂ (1 : k)] =
          ({Pi.single j₁ (1 : k), Pi.single j₂ (1 : k)} : Set (Fin 4 → k)) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hdim_span : Module.finrank k
          (↥(Submodule.span k ({Pi.single j₁ (1 : k), Pi.single j₂ (1 : k)} : Set (Fin 4 → k)))) = 2 := by
        rw [← hspan]; simpa using finrank_span_eq_card hli
      have ha : V''.v2 = Submodule.span k ({Pi.single j₁ (1 : k), Pi.single j₂ (1 : k)} : Set (Fin 4 → k)) := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hdim_span, V''.dim2])).symm
        rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
      have hb : (mapFlag (weylRep k w') (stdFlag k)).v2 =
          Submodule.span k ({Pi.single j₁ (1 : k), Pi.single j₂ (1 : k)} : Set (Fin 4 → k)) := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_
          (by rw [hdim_span, (mapFlag (weylRep k w') (stdFlag k)).dim2])).symm
        rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
      exact ha.trans hb.symm
    have hv3'' : V''.v3 = (mapFlag (weylRep k w') (stdFlag k)).v3 := by
      have hsub : ∀ W : SympFlag k, Pi.single j₁ (1 : k) ∈ W.v1 →
          W.v3 = Submodule.span k ((fun l : Fin 4 => Pi.single l (1 : k)) ''
            (({Fin.rev j₁}ᶜ : Finset (Fin 4)) : Set (Fin 4))) := by
        intro W hW1
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · intro y hy
          rw [mem_span_single_finset]
          intro l hl
          simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hl
          subst hl
          have hor := W.orth13 (Pi.single j₁ (1 : k)) hW1 y hy
          rw [omega_single_left] at hor
          by_cases hj : (j₁ : ℕ) ≤ 1
          · rw [if_pos hj] at hor; exact hor
          · rw [if_neg hj, neg_eq_zero] at hor; exact hor
        · rw [W.dim3, finrank_span_single_finset, Finset.card_compl, Finset.card_singleton]
          decide
      have hw1_a : Pi.single j₁ (1 : k) ∈ V''.v1 := by
        change Pi.single (M := fun _ : Fin 4 => k) j₁ (1 : k) ∈ V'.v1.map (g₂⁻¹ : Sp4 k).1.toLinearMap
        rw [Submodule.mem_map]
        refine ⟨Pi.single j₁ 1, hej₁, ?_⟩
        nth_rw 1 [← hg₂_1]; exact (g₂.1).symm_apply_apply _
      have hw1_b : Pi.single j₁ (1 : k) ∈ (mapFlag (weylRep k w') (stdFlag k)).v1 := by
        rw [← hv1'']; exact hw1_a
      exact (hsub V'' hw1_a).trans (hsub _ hw1_b).symm
    exact sympFlag_ext hv1'' hv2'' hv3''
  refine ⟨g₁ * g₂, (BPlus k).mul_mem hg₁ hg₂, w', ?_⟩
  rw [mapFlag_mul, mapFlag_mul]
  have h1 : mapFlag g₂ V'' = V' := mapFlag_cancel_inv g₂ V'
  have h2 : mapFlag g₁ V' = V := mapFlag_cancel_inv g₁ V
  rw [← hV''_eq, h1, h2]

lemma weylSp4_eq_of_flagRelPos {k : Type} [Field k] {w w' : WeylSp4} {V : SympFlag k}
    (hw : FlagRelPos k w V) (hw' : FlagRelPos k w' V) : w = w' := by
  have hcard : ∀ i j : Fin 5,
      ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩
        (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1).card =
      ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩
        (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w'.1).card :=
    fun i j => (hw i j).symm.trans (hw' i j)
  have hs1 : (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < ((1 : Fin 5) : ℕ)) = {0} := by
    decide
  have hs2 : (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < ((2 : Fin 5) : ℕ)) = {0, 1} := by
    decide
  have h0 : w'.1 0 = w.1 0 := by
    have hlt : ∀ a b : Fin 4,
        (∀ i : Fin 5,
          ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩ {a}).card =
          ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩ {b}).card) → a = b := by
      decide
    refine hlt (w'.1 0) (w.1 0) fun i => ?_
    have hc := (hcard i 1).symm
    simp only [hs1, Finset.image_singleton] at hc
    exact hc
  have h1 : w'.1 1 = w.1 1 := by
    have hlt2 : ∀ a b c0 : Fin 4, c0 ≠ a → c0 ≠ b →
        (∀ i : Fin 5,
          ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩ {c0, a}).card =
          ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩ {c0, b}).card) → a = b := by
      decide
    have hne : w.1 0 ≠ w.1 1 := fun h => by
      have := w.1.injective h; exact absurd this (by decide)
    have hne' : w'.1 0 ≠ w'.1 1 := fun h => by
      have := w'.1.injective h; exact absurd this (by decide)
    refine hlt2 (w'.1 1) (w.1 1) (w.1 0) (h0 ▸ hne') hne fun i => ?_
    have hc2 := (hcard i 2).symm
    simp only [hs2, Finset.image_insert, Finset.image_singleton, h0] at hc2
    exact hc2
  have h2 : w'.1 2 = w.1 2 := by
    rw [show (2 : Fin 4) = Fin.rev 1 from rfl, w'.2 1, w.2 1, h1]
  have h3 : w'.1 3 = w.1 3 := by
    rw [show (3 : Fin 4) = Fin.rev 0 from rfl, w'.2 0, w.2 0, h0]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

end Helpers

end OMA.P_mo_449184

open OMA.S_mo_449184 OMA.P_mo_449184 in
theorem OMA.solution : type_of% @OMA.S_mo_449184.main := by
  intro k _
  refine ⟨fun g => mem_BPlus_iff_upperTriangular g, ?_⟩
  intro w V
  constructor
  · rintro ⟨g, hg, hB⟩
    have hB' : borelOfFlag (mapFlag (g * weylRep k w)⁻¹ V) = BPlus k := by
      rw [borelOfFlag_mapFlag, hB]
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [mul_assoc] using hz
      · intro hx
        refine ⟨(MulAut.conj (g * weylRep k w)) x, ⟨x, hx, rfl⟩, ?_⟩
        simp [mul_assoc]
    have hV' := eq_stdFlag_of_borel_eq _ hB'
    have hV : V = mapFlag (g * weylRep k w) (stdFlag k) := by
      rw [← hV', mapFlag_cancel_inv]
    exact FlagRelPos_of_exists_BPlus w V ⟨g, hg, hV⟩
  · intro hFlag
    obtain ⟨g, hg, w', hV⟩ := exists_bruhat_flag V
    have hFlag' := FlagRelPos_of_exists_BPlus w' V ⟨g, hg, hV⟩
    have hw_eq : w' = w := weylSp4_eq_of_flagRelPos hFlag' hFlag
    subst hw_eq
    refine ⟨g, hg, ?_⟩
    rw [hV, borelOfFlag_mapFlag]
    rfl

