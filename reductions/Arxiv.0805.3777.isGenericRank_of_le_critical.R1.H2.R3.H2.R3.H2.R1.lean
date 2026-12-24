import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3
import Mathlib

/- Reduction of the remaining strict-interior witness problem.
Four infinite families already have spanning constructions, copied here:
the even-axis pencil surface and the four-slice super-diagonal, from
reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H2.R1.lean
(via LTS Wiki), and the even three-slice super-diagonal together with the
odd three-slice step-two family, from
reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H2.R2.lean
(via LTS Wiki). Cubes of side at least six are one remaining family.
Every other format of the target is the second. -/

-- Source: EvenAxisPencilEngine (via LTS Wiki)
namespace EvenAxisPencilEngine

open MvPolynomial

/-- Exact ceiling division characterization between consecutive multiples. -/
theorem ceiling_between {n d q : ℕ} (hd : 0 < d) (hlo : d * q < n) (hhi : n ≤ d * (q + 1)) :
    n ⌈/⌉ d = q + 1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

/-- A full-row-rank specialization gives a nonzero determinant polynomial.
Taking the product gives one specialization for a finite family of matrices. -/
theorem common_surjective {G V : Type*} [Fintype G] {I J : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (M : ∀ g, Matrix (I g) (J g) (MvPolynomial V ℂ))
    (each : ∀ g, ∃ v : V → ℂ, Function.Surjective ((M g).map (eval v)).mulVec) :
    ∃ p : V → ℂ, ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose v good using each
  choose B inverse using fun g => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (good g)
  let P (g : G) := (B g).map (C : ℂ →+* MvPolynomial V ℂ)
  let Q (g : G) := (M g * P g).det
  have spec (g : G) (u : V → ℂ) :
      eval u (Q g) = ((M g).map (eval u) * B g).det := by
    have constant : (P g).map (eval u) = B g := by ext; simp [P, Matrix.map_apply]
    change eval u (M g * P g).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, constant]
  have nz (g : G) : Q g ≠ 0 := by
    intro zero
    have atPoint := spec g (v g)
    rw [zero, map_zero, inverse g, Matrix.det_one] at atPoint
    exact zero_ne_one atPoint
  have allnz : (∏ g, Q g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => nz g
  obtain ⟨p, hp⟩ : ∃ p : V → ℂ, eval p (∏ g, Q g) ≠ 0 := by
    by_contra! vanish
    exact allnz (MvPolynomial.funext fun q => by rw [vanish q, map_zero])
  have eachnz : (∏ g, eval p (Q g)) ≠ 0 := by simpa only [map_prod] using hp
  refine ⟨p, fun g => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp eachnz g (Finset.mem_univ g)
  rw [spec] at hdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro t
  obtain ⟨s, hs⟩ := onto t
  exact ⟨(B g).mulVec s, (Matrix.mulVec_mulVec _ _ _).trans hs⟩

/-- In one block all sampled products have free variations in the last
factor, while only points assigned to the block have first two variations. -/
theorem common_tangents {A B C P G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [Fintype G] [DecidableEq G] (label : P → G) :
    let D (g : G) (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ) :=
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))
    (∀ g, ∃ x y z, D g x y z) → ∃ x y z, ∀ g, D g x y z := by
  classical
  intro D each
  let V := P × (A ⊕ (B ⊕ C))
  let M (g : G) : Matrix ((A × B) × C) V (MvPolynomial V ℂ) := fun row col => col.2.elim
    (fun i => if label col.1 = g ∧ i = row.1.1 then X (col.1, .inr (.inl row.1.2)) * X (col.1, .inr (.inr row.2)) else 0)
    (Sum.elim
      (fun j => if label col.1 = g ∧ j = row.1.2 then X (col.1, .inl row.1.1) * X (col.1, .inr (.inr row.2)) else 0)
      (fun k => if k = row.2 then X (col.1, .inl row.1.1) * X (col.1, .inr (.inl row.1.2)) else 0))
  let pack (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ) : V → ℂ :=
    fun (t, q) => q.elim (x t) (Sum.elim (y t) (z t))
  have action (g : G) (p q : V → ℂ) (i : A) (j : B) (k : C) :
      ((M g).map (eval p)).mulVec q ((i, j), k) = ∑ t,
        ((if label t = g then q (t, .inl i) * (p (t, .inr (.inl j)) * p (t, .inr (.inr k))) +
           p (t, .inl i) * (q (t, .inr (.inl j)) * p (t, .inr (.inr k))) else 0) +
           p (t, .inl i) * (p (t, .inr (.inl j)) * q (t, .inr (.inr k)))) := by
    change (∑ s : V, eval p (M g ((i, j), k) s) * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hit : label t = g <;> simp [M, hit, apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring
  have localFull (g : G) : ∃ p : V → ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x, y, z, h⟩ := each g
    refine ⟨pack x y z, ?_⟩
    intro T
    obtain ⟨u, v, w, cover⟩ := h fun i j k => T ((i, j), k)
    refine ⟨pack u v w, ?_⟩
    funext ⟨⟨i, j⟩, k⟩
    exact (action g (pack x y z) (pack u v w) i j k).trans (cover i j k).symm
  obtain ⟨p, good⟩ := common_surjective M localFull
  refine ⟨fun t i => p (t, .inl i), fun t j => p (t, .inr (.inl j)), fun t k => p (t, .inr (.inr k)), ?_⟩
  intro g T
  obtain ⟨q, hq⟩ := good g fun s => T s.1.1 s.1.2 s.2
  exact ⟨fun t i => q (t, .inl i), fun t j => q (t, .inr (.inl j)), fun t k => q (t, .inr (.inr k)),
    fun i j k => (congrFun hq ((i, j), k)).symm.trans (action g p q i j k)⟩

/-- Put each point's third vector in its assigned coordinate block to assemble
a global spanning tangent from blockwise witnesses. -/
theorem spans_of_blocks {A B C P G : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [Fintype G] [DecidableEq G] (label : P → G)
    (one : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ Z : P → G × C → ℂ,
      ∀ T : A → B → G × C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → G × C → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * Z t k) + x t i * (v t j * Z t k) + x t i * (y t j * w t k)) := by
  classical
  obtain ⟨x, y, z, good⟩ := common_tangents label one
  let Z (t : P) (p : G × C) := if label t = p.1 then z t p.2 else 0
  refine ⟨x, y, Z, ?_⟩
  intro T
  choose U V W repr using fun g => good g (fun i j k => T i j (g, k))
  refine ⟨fun t => U (label t) t, fun t => V (label t) t, fun t k => W k.1 t k.2, ?_⟩
  rintro i j ⟨g, k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t = g <;> simp [Z, hit]

/-- Reindex a full tangent plus an external-product supplement onto any
finite point set, allowing the first two variations only on its marked set. -/
theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
      T i j k = ∑ t, ((if active t then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
        X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, x', y', hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X, Y, Z, ?_⟩
  intro T
  obtain ⟨u, v, w, w', cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0, fun p => (e.symm p).elim v 0, fun p => (e.symm p).elim w w', ?_⟩
  intro i j k
  rw [cover i j k, ← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X, Y, Z, Equiv.symm_apply_apply, Sum.elim_inl, if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X, Y, Z]

/-- Choose a complementary enumeration for one group among the r points. -/
theorem pencil_group_complement {h m r : ℕ} (slots : h * m ≤ r) (g : Fin h) :
    ∃ e : (Fin m ⊕ Fin (r - m)) ≃ ((Fin h × Fin m) ⊕ Fin (r - h * m)),
      ∀ j : Fin m, e (.inl j) = .inl (g, j) := by
  classical
  let P := (Fin h × Fin m) ⊕ Fin (r - h * m)
  let f : Fin m → P := fun j => .inl (g, j)
  have finj : Function.Injective f := fun u v ev => congrArg Prod.snd (Sum.inl.inj ev)
  let front := Equiv.ofInjective f finj
  have size : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front, Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r - m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, frontSize, size])
  exact ⟨(Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),
    fun _ => rfl⟩

/-- Cyclic permutation of tensor axes preserving tangent spanning. -/
theorem tangent_cycle {A B C P : Type*} [Fintype P]
    (one : ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ,
      ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k))) :
    ∃ X : P → C → ℂ, ∃ Y : P → A → ℂ, ∃ Z : P → B → ℂ,
    ∀ T : C → A → B → ℂ, ∃ u : P → C → ℂ, ∃ v : P → A → ℂ,
    ∃ w : P → B → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, cover⟩ := one
  refine ⟨z, x, y, ?_⟩
  intro T
  obtain ⟨u, v, w, rep⟩ := cover (fun i j k => T k i j)
  refine ⟨w, u, v, ?_⟩
  intro k i j
  rw [rep i j k]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Multi-pencil gluing along the first axis of length 2h. -/
theorem many_pencil_first (a b h m r : ℕ) (slots : h * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : Fin r → Fin (2 * h) → ℂ, ∃ Y : Fin r → Fin a → ℂ, ∃ Z : Fin r → Fin b → ℂ,
    ∀ T : Fin (2 * h) → Fin a → Fin b → ℂ, ∃ u : Fin r → Fin (2 * h) → ℂ, ∃ v : Fin r → Fin a → ℂ,
    ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  classical
  apply tangent_cycle
  by_cases empty : h = 0
  · subst h
    exact ⟨0, 0, 0, fun _ => ⟨0, 0, 0, fun _ _ k => Fin.elim0 k⟩⟩
  let P := (Fin h × Fin m) ⊕ Fin (r - h * m)
  let label : P → Fin h := Sum.elim Prod.fst (fun _ => ⟨0, Nat.pos_of_ne_zero empty⟩)
  have each (g : Fin h) : ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin 2 → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ, ∃ w : P → Fin 2 → ℂ,
      ∀ i j k, T i j k = ∑ t, ((if label t = g then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
        X t i * (Y t j * w t k)) := by
    obtain ⟨e, he⟩ := pencil_group_complement slots g
    exact restricted_tangent_of_split (fun t => label t = g) e (fun s => by rw [he s]; rfl) one
  obtain ⟨x, y, z, span⟩ := spans_of_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq (by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let coords : (Fin h × Fin 2) ≃ Fin (2 * h) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t), fun t k => z (points.symm t) (coords.symm k), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t), fun t k => w (points.symm t) (coords.symm k), ?_⟩
  intro i j k
  have atRow := hcover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- A tensor annihilating the three tangent variations at each marked point
and the third variation at each exterior point detects surjectivity of their sum. -/
theorem augmented_span_of_annihilator {𝕜 I J K P Q : Type*} [Field 𝕜]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype Q]
    (x : P → I → 𝕜) (y : P → J → 𝕜) (z : P → K → 𝕜) (x' : Q → I → 𝕜) (y' : Q → J → 𝕜)
    (detect : ∀ H : I → J → K → 𝕜,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x' t i * y' t j) * H i j k = 0) → H = 0) :
    ∀ T : I → J → K → 𝕜,
      ∃ u : P → I → 𝕜, ∃ v : P → J → 𝕜, ∃ w : P → K → 𝕜, ∃ w' : Q → K → 𝕜, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let C := (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K)))
  let M : Matrix (I × J × K) C 𝕜
    | (i, j, k), .inl (t, h) => if h = i then y t j * z t k else 0
    | (i, j, k), .inr (.inl (t, h)) => if h = j then x t i * z t k else 0
    | (i, j, k), .inr (.inr (.inl (t, h))) => if h = k then x t i * y t j else 0
    | (i, j, k), .inr (.inr (.inr (t, h))) => if h = k then x' t i * y' t j else 0
  have no_rel (v : I × J × K → 𝕜) (hv : M.transpose.mulVec v = 0) : v = 0 := by
    let H (i : I) (j : J) (k : K) := v (i, j, k)
    have read (c : C) : (∑ q : I × J × K, M q c * v q) = 0 := congrFun hv c
    have zero := detect H
      (fun t i => by simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using read (.inl (t, i)))
      (fun t j => by simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using read (.inr (.inl (t, j))))
      (fun t k => by simpa [H, M, Fintype.sum_prod_type, ite_mul] using read (.inr (.inr (.inl (t, k)))))
      (fun t k => by simpa [H, M, Fintype.sum_prod_type, ite_mul] using read (.inr (.inr (.inr (t, k)))))
    funext ⟨i, j, k⟩
    exact congrFun (congrFun (congrFun zero i) j) k
  have ker : LinearMap.ker M.transpose.mulVecLin = ⊥ :=
    bot_unique fun u hu => (Submodule.mem_bot 𝕜).mpr (no_rel u hu)
  have size := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker)
  change M.transpose.rank = Module.finrank 𝕜 (I × J × K → 𝕜) at size
  rw [Matrix.rank_transpose] at size
  have onto : Function.Surjective M.mulVec := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq size)
  intro T
  obtain ⟨p, hp⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => p (.inl (t, i)), fun t j => p (.inr (.inl (t, j))),
    fun t k => p (.inr (.inr (.inl (t, k)))), fun t k => p (.inr (.inr (.inr (t, k)))), ?_⟩
  intro i j k
  refine (congrFun hp (i, j, k)).symm.trans ?_
  change (∑ q : (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K))), M (i, j, k) q * p q) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, M, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_add_distrib]
  simp only [mul_assoc, mul_comm, add_assoc]

/-- Zero-Vandermonde full-row two-slice pencil theorem using paired exterior projections. -/
theorem local_full_row_pencil {m b q : ℕ} (hm : 2 ≤ m) (hb : m ≤ b)
    (room : (b - m) * ((m + 1) / 2) ≤ q) :
    ∃ x : Fin m → Fin m → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
    ∃ x' : Fin q → Fin m → ℂ, ∃ y' : Fin q → Fin b → ℂ,
    ∀ T : Fin m → Fin b → Fin 2 → ℂ,
      ∃ u : Fin m → Fin m → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let e := b - m
  let B := Fin m ⊕ Fin e
  let eb : B ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  let P := Fin e × Fin ((m + 1) / 2)
  have enough : Fintype.card P ≤ q := by simpa [P] using room
  let put : P ⊕ Fin (q - Fintype.card P) ≃ Fin q := Fintype.equivOfCardEq (by simp; omega)
  let t1 (s : Fin ((m + 1) / 2)) : Fin m :=
    if h : 2 * s.val + 1 < m then ⟨2 * s.val, by omega⟩ else ⟨0, by omega⟩
  let t2 (s : Fin ((m + 1) / 2)) : Fin m :=
    if h : 2 * s.val + 1 < m then ⟨2 * s.val + 1, h⟩ else ⟨m - 1, by omega⟩
  have t12_ne (s : Fin ((m + 1) / 2)) : t1 s ≠ t2 s := by
    intro he
    have hv : (t1 s).val = (t2 s).val := congrArg Fin.val he
    by_cases h : 2 * s.val + 1 < m
    · simp only [t1, t2, dif_pos h] at hv; omega
    · simp only [t1, t2, dif_neg h] at hv; omega
  let x (t : Fin m) (i : Fin m) : ℂ := if i = t then 1 else 0
  let y (t : Fin m) (j : B) : ℂ := if j = Sum.inl t then 1 else 0
  let z (t : Fin m) : Fin 2 → ℂ := ![1, (t.val : ℂ)]
  let X (p : P) (i : Fin m) : ℂ :=
    (if i = t1 p.2 then 1 else 0) + (if i = t2 p.2 then 1 else 0)
  let Y (p : P) (j : B) : ℂ := if j = Sum.inr p.1 then 1 else 0
  let xp (t : Fin q) : Fin m → ℂ := (put.symm t).elim X 0
  let yp (t : Fin q) : B → ℂ := (put.symm t).elim Y 0
  have blockSpan :
      ∀ T : Fin m → B → Fin 2 → ℂ,
        ∃ u : Fin m → Fin m → ℂ, ∃ v : Fin m → B → ℂ,
        ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
            ∑ t, xp t i * (yp t j * w' t k) := by
    refine augmented_span_of_annihilator x y z xp yp ?_
    intro H yvar xvar zvar exterior
    have eq_yvar (s i : Fin m) : H i (.inl s) 0 + (s.val : ℂ) * H i (.inl s) 1 = 0 := by
      have hraw := yvar s i
      rw [Finset.sum_eq_single (.inl s)] at hraw
      · simpa [y, z, Fin.sum_univ_two] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_xvar (t : Fin m) (j : B) : H t j 0 + (t.val : ℂ) * H t j 1 = 0 := by
      have hraw := xvar t j
      rw [Finset.sum_eq_single t] at hraw
      · simpa [x, z, Fin.sum_univ_two] using hraw
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_zvar (t : Fin m) (k : Fin 2) : H t (.inl t) k = 0 := by
      have hraw := zvar t k
      rw [Finset.sum_eq_single t, Finset.sum_eq_single (.inl t)] at hraw
      · simpa [x, y] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have kill_inl (i s : Fin m) (k : Fin 2) : H i (.inl s) k = 0 := by
      by_cases his : i = s
      · subst his; exact eq_zvar i k
      · have hne : (s.val : ℂ) - (i.val : ℂ) ≠ 0 := fun hzero =>
          his (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero).symm))
        have h1 : H i (.inl s) 1 = 0 := by
          have hlin : ((s.val : ℂ) - (i.val : ℂ)) * H i (.inl s) 1 = 0 := by
            linear_combination eq_yvar s i - eq_xvar i (.inl s)
          exact (mul_eq_zero.mp hlin).resolve_left hne
        have h0 : H i (.inl s) 0 = 0 := by
          linear_combination eq_yvar s i - (s.val : ℂ) * h1
        fin_cases k <;> assumption
    have eq_ext (l : Fin e) (s : Fin ((m + 1) / 2)) (k : Fin 2) :
        H (t1 s) (.inr l) k + H (t2 s) (.inr l) k = 0 := by
      have hraw := exterior (put (.inl (l, s))) k
      simp only [xp, yp, Equiv.symm_apply_apply, Sum.elim_inl] at hraw
      have hsum : (∑ i : Fin m, ∑ j : B, X (l, s) i * Y (l, s) j * H i j k) =
          H (t1 s) (.inr l) k + H (t2 s) (.inr l) k := by
        calc (∑ i : Fin m, ∑ j : B, X (l, s) i * Y (l, s) j * H i j k)
            = ∑ i : Fin m, X (l, s) i * H i (.inr l) k := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single (.inr l)]
                · simp [Y]
                · intro j _ hj; simp [Y, hj]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = (∑ i : Fin m, if i = t1 s then H i (.inr l) k else 0) +
                ∑ i : Fin m, if i = t2 s then H i (.inr l) k else 0 := by
                simp only [X, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
          _ = H (t1 s) (.inr l) k + H (t2 s) (.inr l) k := by
                congr 1 <;> rw [Finset.sum_eq_single _ (fun i _ hi => if_neg hi)
                  (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      exact hsum.symm.trans hraw
    have kill_pair (l : Fin e) (s : Fin ((m + 1) / 2)) (k : Fin 2) :
        H (t1 s) (.inr l) k = 0 ∧ H (t2 s) (.inr l) k = 0 := by
      have hne : ((t1 s).val : ℂ) - ((t2 s).val : ℂ) ≠ 0 := fun hzero =>
        t12_ne s (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero)))
      have ht1_1 : H (t1 s) (.inr l) 1 = 0 := by
        have hlin : (((t1 s).val : ℂ) - ((t2 s).val : ℂ)) * H (t1 s) (.inr l) 1 = 0 := by
          linear_combination eq_xvar (t1 s) (.inr l) + eq_xvar (t2 s) (.inr l) -
            eq_ext l s 0 - ((t2 s).val : ℂ) * eq_ext l s 1
        exact (mul_eq_zero.mp hlin).resolve_left hne
      have ht2_1 : H (t2 s) (.inr l) 1 = 0 := by linear_combination eq_ext l s 1 - ht1_1
      have ht1_0 : H (t1 s) (.inr l) 0 = 0 := by
        linear_combination eq_xvar (t1 s) (.inr l) - ((t1 s).val : ℂ) * ht1_1
      have ht2_0 : H (t2 s) (.inr l) 0 = 0 := by
        linear_combination eq_xvar (t2 s) (.inr l) - ((t2 s).val : ℂ) * ht2_1
      fin_cases k
      · exact ⟨ht1_0, ht2_0⟩
      · exact ⟨ht1_1, ht2_1⟩
    have kill_inr (i : Fin m) (l : Fin e) (k : Fin 2) : H i (.inr l) k = 0 := by
      by_cases h : 2 * (i.val / 2) + 1 < m
      · let s : Fin ((m + 1) / 2) := ⟨i.val / 2, by omega⟩
        by_cases heven : i.val % 2 = 0
        · rw [show i = t1 s from Fin.ext (by simp only [t1, dif_pos h, s]; omega)]
          exact (kill_pair l s k).1
        · rw [show i = t2 s from Fin.ext (by simp only [t2, dif_pos h, s]; omega)]
          exact (kill_pair l s k).2
      · let s : Fin ((m + 1) / 2) := ⟨(m - 1) / 2, by omega⟩
        have hns : ¬ (2 * s.val + 1 < m) := by simp only [s]; omega
        rw [show i = t2 s from Fin.ext (by simp only [t2, dif_neg hns]; omega)]
        exact (kill_pair l s k).2
    funext i j k
    cases j with
    | inl s => exact kill_inl i s k
    | inr l => exact kill_inr i l k
  refine ⟨x, fun t j => y t (eb.symm j), z, xp, fun t j => yp t (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := blockSpan (fun i j k => T i (eb j) k)
  refine ⟨u, fun t j => v t (eb.symm j), w, w', ?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using hit i (eb.symm j) k

/-- Two-parameter even-axis exact-division pencil surface (2h, 2k, 2k + 2h - 2)
for all 2 ≤ h ≤ k. -/
theorem even_axis_exact_surface {h k : ℕ} (hh : 2 ≤ h) (hhk : h ≤ k) :
    let a := 2 * h
    let b := 2 * k
    let c := 2 * k + 2 * h - 2
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j m,
          T i j m = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t m).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t m)) := by
  dsimp only
  have hr : (2 * h) * (2 * k) * (2 * k + 2 * h - 2) ⌈/⌉
      (2 * h + 2 * k + (2 * k + 2 * h - 2) - 2) = 2 * h * k := by
    have hden : 2 * h + 2 * k + (2 * k + 2 * h - 2) - 2 = 4 * (k + h - 1) := by omega
    rw [hden]
    have hnum : (2 * h) * (2 * k) * (2 * k + 2 * h - 2) = (4 * (k + h - 1)) * (2 * h * k) := by
      zify [show 1 ≤ k + h by omega, show 2 ≤ 2 * k + 2 * h by omega]
      ring
    rw [hnum]
    let q := 2 * h * k - 1
    have hpos : 1 ≤ 2 * h * k := by nlinarith
    have hq : q + 1 = 2 * h * k := Nat.sub_add_cancel hpos
    have hlo : (4 * (k + h - 1)) * q < (4 * (k + h - 1)) * (2 * h * k) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hhi : (4 * (k + h - 1)) * (2 * h * k) ≤ (4 * (k + h - 1)) * (q + 1) := by rw [hq]
    exact (ceiling_between (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  have hslots : h * (2 * k) ≤ 2 * h * k := by nlinarith
  have hroom : ((2 * k + 2 * h - 2) - 2 * k) * ((2 * k + 1) / 2) ≤ 2 * h * k - 2 * k := by
    have hsub : (2 * k + 2 * h - 2) - 2 * k = 2 * h - 2 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hsub, hdiv]
    zify [show 2 ≤ 2 * h by omega, show 2 * k ≤ 2 * h * k by nlinarith]
    ring_nf
    exact le_rfl
  exact many_pencil_first (2 * k) (2 * k + 2 * h - 2) h (2 * k) (2 * h * k) hslots
    (local_full_row_pencil (by omega) (by omega) hroom)

/-- Four-slice super-diagonal formats (4, b, b + 1) for all 4 ≤ b. -/
theorem four_superdiagonal {b : ℕ} (hb : 4 ≤ b) :
    let r := 4 * b * (b + 1) ⌈/⌉ (4 + b + (b + 1) - 2)
    let D := 2 * (4 * b * (b + 1)) + 1
    ∃ x : Fin r → Fin 4 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin (b + 1) → Fin D,
      ∀ T : Fin 4 → Fin b → Fin (b + 1) → ℂ, ∃ u : Fin r → Fin 4 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin (b + 1) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  dsimp only
  have hr : 4 * b * (b + 1) ⌈/⌉ (4 + b + (b + 1) - 2) = 2 * b := by
    have hden : 4 + b + (b + 1) - 2 = 2 * b + 3 := by omega
    rw [hden]
    let q := 2 * b - 1
    have hq : q + 1 = 2 * b := by omega
    have hlo : (2 * b + 3) * q < 4 * b * (b + 1) := by nlinarith
    have hhi : 4 * b * (b + 1) ≤ (2 * b + 3) * (q + 1) := by nlinarith
    exact (ceiling_between (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  have hroom : ((b + 1) - b) * ((b + 1) / 2) ≤ 2 * b - b := by
    simp only [show (b + 1) - b = 1 by omega, one_mul]
    omega
  exact many_pencil_first b (b + 1) 2 b (2 * b) (by omega)
    (local_full_row_pencil (by omega) (by omega) hroom)

end EvenAxisPencilEngine

-- Source: ThreeSliceOddEvenEngine (via LTS Wiki)
namespace ThreeSliceOddEvenEngine

open MvPolynomial

/-- Ceiling division equals q + 1 when n lies strictly above d times q and
at most d times (q + 1). -/
theorem ceiling_between {n d q : ℕ} (hd : 0 < d) (hlo : d * q < n) (hhi : n ≤ d * (q + 1)) :
    n ⌈/⌉ d = q + 1 := by
  have hle : n ⌈/⌉ d ≤ q + 1 := (ceilDiv_le_iff_le_mul hd).mpr hhi
  have hgt : ¬ n ⌈/⌉ d ≤ q := by
    intro h
    have hmul := (ceilDiv_le_iff_le_mul hd).mp h
    omega
  omega

/-- A full-row-rank specialization gives a nonzero determinant polynomial.
Taking the product gives one specialization for a finite family of matrices. -/
theorem common_surjective {G V : Type*} [Fintype G] {I J : G → Type*}
    [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (M : ∀ g, Matrix (I g) (J g) (MvPolynomial V ℂ))
    (each : ∀ g, ∃ v : V → ℂ, Function.Surjective ((M g).map (eval v)).mulVec) :
    ∃ p : V → ℂ, ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose v good using each
  choose B inverse using fun g => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (good g)
  let P (g : G) := (B g).map (C : ℂ →+* MvPolynomial V ℂ)
  let Q (g : G) := (M g * P g).det
  have spec (g : G) (u : V → ℂ) :
      eval u (Q g) = ((M g).map (eval u) * B g).det := by
    have constant : (P g).map (eval u) = B g := by ext; simp [P, Matrix.map_apply]
    change eval u (M g * P g).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, constant]
  have nz (g : G) : Q g ≠ 0 := by
    intro zero
    have atPoint := spec g (v g)
    rw [zero, map_zero, inverse g, Matrix.det_one] at atPoint
    exact zero_ne_one atPoint
  have allnz : (∏ g, Q g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => nz g
  obtain ⟨p, hp⟩ : ∃ p : V → ℂ, eval p (∏ g, Q g) ≠ 0 := by
    by_contra! vanish
    exact allnz (MvPolynomial.funext fun q => by rw [vanish q, map_zero])
  have eachnz : (∏ g, eval p (Q g)) ≠ 0 := by simpa only [map_prod] using hp
  refine ⟨p, fun g => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp eachnz g (Finset.mem_univ g)
  rw [spec] at hdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro t
  obtain ⟨s, hs⟩ := onto t
  exact ⟨(B g).mulVec s, (Matrix.mulVec_mulVec _ _ _).trans hs⟩

/-- Separate local spanning witnesses over a dependent slice family share a
common complex specialization of the first two factors and block slices. -/
theorem common_dep_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [DecidableEq G] [∀ g, Fintype (C g)]
    (label : P → Option G) :
    let D (g : G) (x : P → A → ℂ) (y : P → B → ℂ) (z : P → Sigma C → ℂ) :=
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t ⟨g, k⟩) +
          x t i * (v t j * z t ⟨g, k⟩) else 0) + x t i * (y t j * w t k))
    (∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C g → ℂ,
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t k) +
          x t i * (v t j * z t k) else 0) + x t i * (y t j * w t k))) →
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → Sigma C → ℂ, ∀ g, D g x y z := by
  classical
  intro D each
  let V := (P × (A ⊕ B)) ⊕ (P × Sigma C)
  let Col (g : G) := P × (A ⊕ (B ⊕ C g))
  let M (g : G) : Matrix ((A × B) × C g) (Col g) (MvPolynomial V ℂ) := fun row col =>
    col.2.elim
      (fun i => if label col.1 = some g ∧ i = row.1.1 then
        X (.inl (col.1, .inr row.1.2)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
      (Sum.elim
        (fun j => if label col.1 = some g ∧ j = row.1.2 then
          X (.inl (col.1, .inl row.1.1)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
        (fun k => if k = row.2 then
          X (.inl (col.1, .inl row.1.1)) * X (.inl (col.1, .inr row.1.2)) else 0))
  have action (g : G) (p : V → ℂ) (q : Col g → ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i, j), k) = ∑ t,
        ((if label t = some g then
            q (t, .inl i) * (p (.inl (t, .inr j)) * p (.inr (t, ⟨g, k⟩))) +
            p (.inl (t, .inl i)) * (q (t, .inr (.inl j)) * p (.inr (t, ⟨g, k⟩)))
          else 0) +
          p (.inl (t, .inl i)) * (p (.inl (t, .inr j)) * q (t, .inr (.inr k)))) := by
    change (∑ s : Col g, eval p (M g ((i, j), k) s) * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hit : label t = some g <;>
      simp [M, hit, apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring
  have localFull (g : G) : ∃ p : V → ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x, y, z, h⟩ := each g
    let p : V → ℂ := fun s => match s with
      | .inl (t, .inl i) => x t i
      | .inl (t, .inr j) => y t j
      | .inr (t, ⟨g', k⟩) => if hg : g' = g then z t (hg ▸ k) else 0
    refine ⟨p, ?_⟩
    intro T
    obtain ⟨u, v, w, cover⟩ := h fun i j k => T ((i, j), k)
    let q : Col g → ℂ := fun (t, s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q, ?_⟩
    funext ⟨⟨i, j⟩, k⟩
    rw [action g p q i j k]
    simpa [p, q] using (cover i j k).symm
  obtain ⟨p, good⟩ := common_surjective M localFull
  refine ⟨fun t i => p (.inl (t, .inl i)), fun t j => p (.inl (t, .inr j)),
    fun t s => p (.inr (t, s)), ?_⟩
  intro g T
  obtain ⟨q, hq⟩ := good g fun s => T s.1.1 s.1.2 s.2
  exact ⟨fun t i => q (t, .inl i), fun t j => q (t, .inr (.inl j)),
    fun t k => q (t, .inr (.inr k)),
    fun i j k => (congrFun hq ((i, j), k)).symm.trans (action g p q i j k)⟩

/-- Glues dependent-width local slice witnesses into a full spanning tangent
over the dependent sum of slice coordinates. -/
theorem spans_of_dep_blocks {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [DecidableEq G] [∀ g, Fintype (C g)]
    (label : P → Option G)
    (one : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C g → ℂ,
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t k) +
          x t i * (v t j * z t k) else 0) + x t i * (y t j * w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ Z : P → Sigma C → ℂ,
      ∀ T : A → B → Sigma C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → Sigma C → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * Z t k) +
          x t i * (v t j * Z t k) + x t i * (y t j * w t k)) := by
  classical
  obtain ⟨x, y, z, good⟩ := common_dep_tangents label one
  let Z (t : P) (p : Sigma C) : ℂ := if label t = some p.1 then z t p else 0
  refine ⟨x, y, Z, ?_⟩
  intro T
  choose U V W repr using fun g => good g (fun i j k => T i j ⟨g, k⟩)
  refine ⟨fun t => match label t with | some g => U g t | none => 0,
    fun t => match label t with | some g => V g t | none => 0,
    fun t p => W p.1 t p.2, ?_⟩
  rintro i j ⟨g, k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  cases h : label t with
  | none => simp [Z, h]
  | some g' =>
    by_cases hgg : g' = g
    · subst hgg; simp [Z, h]
    · simp [Z, h, hgg]

/-- Reindexes a full tangent plus exterior third-factor variations onto a point
set with first and second variations active on the marked subset. -/
theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) + ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if active t then u t i * (Y t j * Z t k) +
          X t i * (v t j * Z t k) else 0) + X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, x', y', hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X, Y, Z, ?_⟩
  intro T
  obtain ⟨u, v, w, w', cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0, fun p => (e.symm p).elim v 0,
    fun p => (e.symm p).elim w w', ?_⟩
  intro i j k
  rw [cover i j k, ← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X, Y, Z, Equiv.symm_apply_apply, Sum.elim_inl, if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X, Y, Z]

/-- Swaps the second and third tensor axes in a spanning tangent witness. -/
theorem tangent_swap_last {A B C P : Type*} [Fintype P]
    (one : ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ,
      ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) +
          X t i * (Y t j * w t k))) :
    ∃ X : P → A → ℂ, ∃ Y : P → C → ℂ, ∃ Z : P → B → ℂ,
      ∀ T : A → C → B → ℂ, ∃ u : P → A → ℂ, ∃ v : P → C → ℂ,
      ∃ w : P → B → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) +
          X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, cover⟩ := one
  refine ⟨x, z, y, ?_⟩
  intro T
  obtain ⟨u, v, w, rep⟩ := cover (fun i j k => T i k j)
  refine ⟨u, w, v, ?_⟩
  intro i k j
  rw [rep i j k]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Any injection from Fin m into a finite type of cardinality r extends to an
equivalence with Fin m plus Fin (r - m). -/
theorem split_of_injective {P : Type*} [Fintype P] {m r : ℕ}
    (hcard : Fintype.card P = r) (f : Fin m → P) (hf : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r - m)) ≃ P, ∀ s : Fin m, e (.inl s) = f s := by
  classical
  let front := Equiv.ofInjective f hf
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front, Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r - m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, frontSize, hcard])
  exact ⟨(Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),
    fun _ => rfl⟩

/-- Glues k identical two-slice blocks onto an even middle axis of size 2k. -/
theorem many_two_slice_second (a c k m r : ℕ) (slots : k * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin c → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin c → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin (2 * k) → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin (2 * k) → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin (2 * k) → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
        T i j l = ∑ t, (u t i * (Y t j * Z t l) + X t i * (v t j * Z t l) +
          X t i * (Y t j * w t l)) := by
  classical
  let P := (Fin k × Fin m) ⊕ Fin (r - k * m)
  let C : Fin k → Type := fun _ => Fin 2
  let label : P → Option (Fin k) := Sum.elim (fun p => some p.1) (fun _ => none)
  have hcardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have each (g : Fin k) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin c → ℂ, ∃ Z : P → C g → ℂ,
        ∀ T : Fin a → Fin c → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin c → ℂ,
        ∃ w : P → C g → ℂ, ∀ i j l,
          T i j l = ∑ t, ((if label t = some g then u t i * (Y t j * Z t l) +
            X t i * (v t j * Z t l) else 0) + X t i * (Y t j * w t l)) := by
    obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m => (Sum.inl (g, s) : P))
      (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))
    apply restricted_tangent_of_split (fun t => label t = some g) e _ one
    intro s
    rw [he s]
    rfl
  obtain ⟨x, y, z, span⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq hcardP
  have hcardC : Fintype.card (Sigma C) = 2 * k := by
    simp [C, Nat.mul_comm]
  let coords : Sigma C ≃ Fin (2 * k) := Fintype.equivFinOfCardEq hcardC
  apply tangent_swap_last
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t l => z (points.symm t) (coords.symm l), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j l => T i j (coords l)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t l => w (points.symm t) (coords.symm l), ?_⟩
  intro i j l
  have atRow := hcover i j (coords.symm l)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Glues k two-slice blocks and one single-slice block onto an odd middle axis
of size 2k + 1. -/
theorem mixed_two_one_second (a c k m m₁ r : ℕ) (slots : k * m + m₁ ≤ r)
    (two : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin c → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin c → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l))
    (one : ∃ x : Fin m₁ → Fin a → ℂ, ∃ y : Fin m₁ → Fin c → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
      ∃ x' : Fin (r - m₁) → Fin a → ℂ, ∃ y' : Fin (r - m₁) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 1 → ℂ, ∃ u : Fin m₁ → Fin a → ℂ, ∃ v : Fin m₁ → Fin c → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin (2 * k + 1) → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin (2 * k + 1) → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin (2 * k + 1) → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
        T i j l = ∑ t, (u t i * (Y t j * Z t l) + X t i * (v t j * Z t l) +
          X t i * (Y t j * w t l)) := by
  classical
  let P := (Fin k × Fin m) ⊕ (Fin m₁ ⊕ Fin (r - (k * m + m₁)))
  let G := Fin k ⊕ Unit
  let C : G → Type := Sum.elim (fun _ => Fin 2) (fun _ => Fin 1)
  let _ : ∀ g : G, Fintype (C g) := fun g => by
    rcases g with _ | _ <;> dsimp [C] <;> infer_instance
  let label : P → Option G := fun p => match p with
    | .inl (g, _) => some (.inl g)
    | .inr (.inl _) => some (.inr ())
    | .inr (.inr _) => none
  have hcardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have each (g : G) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin c → ℂ, ∃ Z : P → C g → ℂ,
        ∀ T : Fin a → Fin c → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin c → ℂ,
        ∃ w : P → C g → ℂ, ∀ i j l,
          T i j l = ∑ t, ((if label t = some g then u t i * (Y t j * Z t l) +
            X t i * (v t j * Z t l) else 0) + X t i * (Y t j * w t l)) := by
    rcases g with g₀ | ⟨⟩
    · obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m => (Sum.inl (g₀, s) : P))
        (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))
      apply restricted_tangent_of_split (fun t => label t = some (.inl g₀)) e _ two
      intro s
      rw [he s]
    · obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m₁ => (Sum.inr (.inl s) : P))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      apply restricted_tangent_of_split (fun t => label t = some (.inr ())) e _ one
      intro s
      rw [he s]
  obtain ⟨x, y, z, span⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq hcardP
  have hcardC : Fintype.card (Sigma C) = 2 * k + 1 := by
    rw [Fintype.card_sigma]
    dsimp only [G]
    rw [Fintype.sum_sum_type]
    simp [C, Nat.mul_comm]
  let coords : Sigma C ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hcardC
  apply tangent_swap_last
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t l => z (points.symm t) (coords.symm l), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j l => T i j (coords l)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t l => w (points.symm t) (coords.symm l), ?_⟩
  intro i j l
  have atRow := hcover i j (coords.symm l)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- A tensor annihilating the three tangent variations at each marked point
and the third variation at each exterior point detects surjectivity of their sum. -/
theorem augmented_span_of_annihilator {𝕜 I J K P Q : Type*} [Field 𝕜]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype Q]
    (x : P → I → 𝕜) (y : P → J → 𝕜) (z : P → K → 𝕜) (x' : Q → I → 𝕜) (y' : Q → J → 𝕜)
    (detect : ∀ H : I → J → K → 𝕜,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x' t i * y' t j) * H i j k = 0) → H = 0) :
    ∀ T : I → J → K → 𝕜,
      ∃ u : P → I → 𝕜, ∃ v : P → J → 𝕜, ∃ w : P → K → 𝕜, ∃ w' : Q → K → 𝕜, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) + ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let C := (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K)))
  let M : Matrix (I × J × K) C 𝕜
    | (i, j, k), .inl (t, h) => if h = i then y t j * z t k else 0
    | (i, j, k), .inr (.inl (t, h)) => if h = j then x t i * z t k else 0
    | (i, j, k), .inr (.inr (.inl (t, h))) => if h = k then x t i * y t j else 0
    | (i, j, k), .inr (.inr (.inr (t, h))) => if h = k then x' t i * y' t j else 0
  have no_rel (v : I × J × K → 𝕜) (hv : M.transpose.mulVec v = 0) : v = 0 := by
    let H (i : I) (j : J) (k : K) := v (i, j, k)
    have read (c : C) : (∑ q : I × J × K, M q c * v q) = 0 := congrFun hv c
    have zero := detect H
      (fun t i => by
        simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using
          read (Sum.inl (t, i)))
      (fun t j => by
        simpa [H, M, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using
          read (Sum.inr (Sum.inl (t, j))))
      (fun t k => by
        simpa [H, M, Fintype.sum_prod_type, ite_mul] using
          read (Sum.inr (Sum.inr (Sum.inl (t, k)))))
      (fun t k => by
        simpa [H, M, Fintype.sum_prod_type, ite_mul] using
          read (Sum.inr (Sum.inr (Sum.inr (t, k)))))
    funext ⟨i, j, k⟩
    exact congrFun (congrFun (congrFun zero i) j) k
  have ker : LinearMap.ker M.transpose.mulVecLin = ⊥ := by
    apply bot_unique
    intro u hu
    exact (Submodule.mem_bot 𝕜).mpr (no_rel u hu)
  have size := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker)
  change M.transpose.rank = Module.finrank 𝕜 (I × J × K → 𝕜) at size
  rw [Matrix.rank_transpose] at size
  have onto : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq size)
  intro T
  obtain ⟨p, hp⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => p (.inl (t, i)), fun t j => p (.inr (.inl (t, j))),
    fun t k => p (.inr (.inr (.inl (t, k)))), fun t k => p (.inr (.inr (.inr (t, k)))), ?_⟩
  intro i j k
  refine (congrFun hp (i, j, k)).symm.trans ?_
  change (∑ q : (P × I) ⊕ ((P × J) ⊕ ((P × K) ⊕ (Q × K))), M (i, j, k) q * p q) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, M, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib]
  simp only [mul_assoc, mul_comm, add_assoc]

/-- Three exterior rank-one equations kill a pair of two-slice columns once
each row satisfies its marked pencil relation. -/
theorem three_pair_kill (H : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hrow : ∀ i : Fin 3, ∀ c : Fin 2, H i c 0 + (i.val : ℂ) * H i c 1 = 0)
    (h0 : ∀ m : Fin 2, H 1 0 m + H 2 0 m = 0)
    (h1 : ∀ m : Fin 2, H 0 1 m + H 2 1 m = 0)
    (h2 : ∀ m : Fin 2, H 0 0 m + H 0 1 m + H 1 0 m + H 1 1 m = 0) :
    ∀ i c l, H i c l = 0 := by
  have hx00 : H 0 0 0 = 0 := by simpa using hrow 0 0
  have hx10 : H 1 0 0 + H 1 0 1 = 0 := by simpa using hrow 1 0
  have hx20 : H 2 0 0 + 2 * H 2 0 1 = 0 := by simpa using hrow 2 0
  have hx01 : H 0 1 0 = 0 := by simpa using hrow 0 1
  have hx11 : H 1 1 0 + H 1 1 1 = 0 := by simpa using hrow 1 1
  have hx21 : H 2 1 0 + 2 * H 2 1 1 = 0 := by simpa using hrow 2 1
  have k10_1 : H 1 0 1 = 0 := by
    linear_combination -(hx10 + hx20 - h0 0 - 2 * h0 1)
  have k20_1 : H 2 0 1 = 0 := by linear_combination h0 1 - k10_1
  have k10_0 : H 1 0 0 = 0 := by linear_combination hx10 - k10_1
  have k20_0 : H 2 0 0 = 0 := by linear_combination hx20 - 2 * k20_1
  have k01_1 : H 0 1 1 = 0 := by
    have htwo : 2 * H 0 1 1 = 0 := by
      linear_combination -(hx01 + hx21 - h1 0 - 2 * h1 1)
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have k21_1 : H 2 1 1 = 0 := by linear_combination h1 1 - k01_1
  have k21_0 : H 2 1 0 = 0 := by linear_combination hx21 - 2 * k21_1
  have k11_0 : H 1 1 0 = 0 := by linear_combination h2 0 - hx00 - hx01 - k10_0
  have k11_1 : H 1 1 1 = 0 := by linear_combination hx11 - k11_0
  have k00_1 : H 0 0 1 = 0 := by linear_combination h2 1 - k01_1 - k10_1 - k11_1
  intro i c l
  fin_cases i <;> fin_cases c <;> fin_cases l <;> assumption

/-- Local two-slice augmented spanning witness for 3 rows and 3 + 2p columns
using 3 marked points and at least 3p exterior points via column-pair gadgets. -/
theorem local_three_even_cols (p q : ℕ) (hq : 3 * p ≤ q) :
    ∃ x : Fin 3 → Fin 3 → ℂ, ∃ y : Fin 3 → Fin (3 + 2 * p) → ℂ, ∃ z : Fin 3 → Fin 2 → ℂ,
    ∃ x' : Fin q → Fin 3 → ℂ, ∃ y' : Fin q → Fin (3 + 2 * p) → ℂ,
    ∀ T : Fin 3 → Fin (3 + 2 * p) → Fin 2 → ℂ,
      ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v : Fin 3 → Fin (3 + 2 * p) → ℂ,
      ∃ w : Fin 3 → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l) := by
  classical
  let G := Fin p
  let B := Fin 3 ⊕ (G × Fin 2)
  let eb : B ≃ Fin (3 + 2 * p) := Fintype.equivOfCardEq (by simp [B, G]; omega)
  let eq : ((G × Fin 3) ⊕ Fin (q - 3 * p)) ≃ Fin q :=
    Fintype.equivOfCardEq (by simp [G]; omega)
  let x (t : Fin 3) (i : Fin 3) : ℂ := if i = t then 1 else 0
  let y (t : Fin 3) (j : B) : ℂ := if j = Sum.inl t then 1 else 0
  let z (t : Fin 3) : Fin 2 → ℂ := ![1, (t.val : ℂ)]
  let X (r : G × Fin 3) (i : Fin 3) : ℂ :=
    match r.2 with
    | 0 => (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0)
    | 1 => (if i = 0 then 1 else 0) + (if i = 2 then 1 else 0)
    | 2 => (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
  let Y (r : G × Fin 3) (j : B) : ℂ :=
    match r.2 with
    | 0 => if j = Sum.inr (r.1, 0) then 1 else 0
    | 1 => if j = Sum.inr (r.1, 1) then 1 else 0
    | 2 => (if j = Sum.inr (r.1, 0) then 1 else 0) + (if j = Sum.inr (r.1, 1) then 1 else 0)
  have blockSpan :
      ∀ T : Fin 3 → B → Fin 2 → ℂ,
        ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v : Fin 3 → B → ℂ,
        ∃ w : Fin 3 → Fin 2 → ℂ, ∃ w' : (G × Fin 3) → Fin 2 → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ t, X t i * (Y t j * w' t l) := by
    refine augmented_span_of_annihilator x y z X Y ?_
    intro H yvar xvar zvar exterior
    have eq_yvar (s i : Fin 3) : H i (.inl s) 0 + (s.val : ℂ) * H i (.inl s) 1 = 0 := by
      have hraw := yvar s i
      rw [Finset.sum_eq_single (.inl s)] at hraw
      · simpa [y, z, Fin.sum_univ_two] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_xvar (t : Fin 3) (j : B) : H t j 0 + (t.val : ℂ) * H t j 1 = 0 := by
      have hraw := xvar t j
      rw [Finset.sum_eq_single t] at hraw
      · simpa [x, z, Fin.sum_univ_two] using hraw
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_zvar (t : Fin 3) (l : Fin 2) : H t (.inl t) l = 0 := by
      have hraw := zvar t l
      rw [Finset.sum_eq_single t, Finset.sum_eq_single (.inl t)] at hraw
      · simpa [x, y] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have kill_inl (i s : Fin 3) (l : Fin 2) : H i (.inl s) l = 0 := by
      by_cases his : i = s
      · subst his; exact eq_zvar i l
      · have hne : (s.val : ℂ) - (i.val : ℂ) ≠ 0 := by
          intro hzero
          apply his
          exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero).symm)
        have h1 : H i (.inl s) 1 = 0 := by
          have hlin : ((s.val : ℂ) - (i.val : ℂ)) * H i (.inl s) 1 = 0 := by
            linear_combination eq_yvar s i - eq_xvar i (.inl s)
          exact (mul_eq_zero.mp hlin).resolve_left hne
        have h0 : H i (.inl s) 0 = 0 := by
          linear_combination eq_yvar s i - (s.val : ℂ) * h1
        fin_cases l <;> assumption
    have kill_inr (g : G) (i : Fin 3) (c : Fin 2) (l : Fin 2) : H i (.inr (g, c)) l = 0 := by
      apply three_pair_kill (fun a b m => H a (.inr (g, b)) m)
      · intro a b; exact eq_xvar a (.inr (g, b))
      · intro m
        have hraw := exterior (g, 0) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 0) a * Y (g, 0) j * H a j m) =
            H 1 (.inr (g, 0)) m + H 2 (.inr (g, 0)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 0) a * Y (g, 0) j * H a j m)
              = ∑ a : Fin 3, X (g, 0) a * H a (.inr (g, 0)) m := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (.inr (g, 0))]
                  · simp [Y]
                  · intro j _ hj; simp [Y, hj]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 1 (.inr (g, 0)) m + H 2 (.inr (g, 0)) m := by
                  simp [X, Fin.sum_univ_three]
        exact hsum.symm.trans hraw
      · intro m
        have hraw := exterior (g, 1) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 1) a * Y (g, 1) j * H a j m) =
            H 0 (.inr (g, 1)) m + H 2 (.inr (g, 1)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 1) a * Y (g, 1) j * H a j m)
              = ∑ a : Fin 3, X (g, 1) a * H a (.inr (g, 1)) m := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (.inr (g, 1))]
                  · simp [Y]
                  · intro j _ hj; simp [Y, hj]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 0 (.inr (g, 1)) m + H 2 (.inr (g, 1)) m := by
                  simp [X, Fin.sum_univ_three]
        exact hsum.symm.trans hraw
      · intro m
        have hraw := exterior (g, 2) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 2) a * Y (g, 2) j * H a j m) =
            H 0 (.inr (g, 0)) m + H 0 (.inr (g, 1)) m +
            H 1 (.inr (g, 0)) m + H 1 (.inr (g, 1)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 2) a * Y (g, 2) j * H a j m)
              = ∑ a : Fin 3, (X (g, 2) a * H a (.inr (g, 0)) m +
                  X (g, 2) a * H a (.inr (g, 1)) m) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [Y, mul_add, add_mul, Finset.sum_add_distrib]
                  congr 1
                  · rw [Finset.sum_eq_single (.inr (g, 0))]
                    · simp
                    · intro j _ hj; simp [hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [Finset.sum_eq_single (.inr (g, 1))]
                    · simp
                    · intro j _ hj; simp [hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 0 (.inr (g, 0)) m + H 0 (.inr (g, 1)) m +
                H 1 (.inr (g, 0)) m + H 1 (.inr (g, 1)) m := by
                  simp [X, Fin.sum_univ_three]; ring
        exact hsum.symm.trans hraw
    funext i j l
    rcases j with s | ⟨g, c⟩
    · exact kill_inl i s l
    · exact kill_inr g i c l
  refine ⟨x, fun t j => y t (eb.symm j), z,
    fun t i => (eq.symm t).elim X (fun _ _ => 0) i,
    fun t j => (eq.symm t).elim Y (fun _ _ => 0) (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := blockSpan (fun i j l => T i (eb j) l)
  refine ⟨u, fun t j => v t (eb.symm j), w,
    fun t l => (eq.symm t).elim w' (fun _ _ => 0) l, ?_⟩
  intro i j l
  have hrow := hit i (eb.symm j) l
  simp only [Equiv.apply_symm_apply] at hrow
  rw [hrow]
  congr 1
  rw [← eq.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Explicit local single-slice witness spanning a 3 by c slice with m1 marked
points on the leading diagonal and exterior points covering the remaining corner. -/
theorem local_one_slice_corner (m₁ c r : ℕ) (hm : m₁ ≤ 3) (hc : m₁ ≤ c) (hr : m₁ ≤ r)
    (hcorner : (3 - m₁) * (c - m₁) ≤ r - m₁) :
    ∃ x : Fin m₁ → Fin 3 → ℂ, ∃ y : Fin m₁ → Fin c → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
    ∃ x' : Fin (r - m₁) → Fin 3 → ℂ, ∃ y' : Fin (r - m₁) → Fin c → ℂ,
    ∀ T : Fin 3 → Fin c → Fin 1 → ℂ,
      ∃ u : Fin m₁ → Fin 3 → ℂ, ∃ v : Fin m₁ → Fin c → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l) := by
  classical
  let A := Fin m₁ ⊕ Fin (3 - m₁)
  let B := Fin m₁ ⊕ Fin (c - m₁)
  let Q := (Fin (3 - m₁) × Fin (c - m₁)) ⊕ Fin (r - m₁ - (3 - m₁) * (c - m₁))
  let ea : A ≃ Fin 3 := Fintype.equivOfCardEq (by simp [A]; omega)
  let eb : B ≃ Fin c := Fintype.equivOfCardEq (by simp [B]; omega)
  let eq : Q ≃ Fin (r - m₁) := Fintype.equivOfCardEq (by simp [Q]; omega)
  let x (t : Fin m₁) (i : A) : ℂ := if i = .inl t then 1 else 0
  let y (t : Fin m₁) (j : B) : ℂ := if j = .inl t then 1 else 0
  let z (_ : Fin m₁) (_ : Fin 1) : ℂ := 1
  let X (p : Q) (i : A) : ℂ := match p with
    | .inl (a, _) => if i = .inr a then 1 else 0
    | .inr _ => 0
  let Y (p : Q) (j : B) : ℂ := match p with
    | .inl (_, b) => if j = .inr b then 1 else 0
    | .inr _ => 0
  have onSum :
      ∀ T : A → B → Fin 1 → ℂ,
        ∃ u : Fin m₁ → A → ℂ, ∃ v : Fin m₁ → B → ℂ,
        ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Q → Fin 1 → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ p, X p i * (Y p j * w' p l) := by
    intro T
    refine ⟨fun t i => T i (.inl t) 0,
      fun t j => match j with | .inl _ => 0 | .inr b => T (.inl t) (.inr b) 0,
      fun _ _ => 0,
      fun p _ => match p with | .inl (a, b) => T (.inr a) (.inr b) 0 | .inr _ => 0, ?_⟩
    intro i j l
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    have hX_inl (p : Q) (s : Fin m₁) : X p (.inl s) = 0 := by
      rcases p with ⟨a, b⟩ | _ <;> simp [A, X]
    have hY_inl (p : Q) (t : Fin m₁) : Y p (.inl t) = 0 := by
      rcases p with ⟨a, b⟩ | _ <;> simp [B, Y]
    rcases i with s | a <;> rcases j with t | b
    · simp [A, B, x, y, z, hX_inl]
    · simp [A, B, x, y, z, hX_inl]
    · simp [A, B, x, y, z, hY_inl]
    · simp only [A, B, x, y, z, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (.inl (a, b))]
      · simp [X, Y]
      · rintro (⟨a', b'⟩ | _) _ hne
        · by_cases ha : a = a'
          · subst ha
            have hb : b ≠ b' := fun h => hne (by subst h; rfl)
            simp [B, X, Y, hb]
          · simp [A, X, ha]
        · simp [X]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun t i => x t (ea.symm i), fun t j => y t (eb.symm j), z,
    fun p i => X (eq.symm p) (ea.symm i), fun p j => Y (eq.symm p) (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := onSum (fun i j l => T (ea i) (eb j) l)
  refine ⟨fun t i => u t (ea.symm i), fun t j => v t (eb.symm j), w,
    fun p l => w' (eq.symm p) l, ?_⟩
  intro i j l
  have hrow := hit (ea.symm i) (eb.symm j) l
  simp only [Equiv.apply_symm_apply] at hrow
  rw [hrow]
  congr 1
  rw [← eq.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Family A: bounded spanning tangent for even three-slice super-diagonal
formats (3, 2k, 2k + 1) with k >= 2. -/
theorem family_even_superdiag (k : ℕ) (hk : 2 ≤ k) :
    let b := 2 * k
    let c := 2 * k + 1
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let D := 2 * (3 * b * c) + 1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
          T i j l = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t l)) := by
  dsimp only
  have hr : 3 * (2 * k) * (2 * k + 1) ⌈/⌉ (3 + 2 * k + (2 * k + 1) - 2) = 3 * k := by
    have hden : 3 + 2 * k + (2 * k + 1) - 2 = 4 * k + 2 := by omega
    rw [hden]
    let q := 3 * k - 1
    have hq : q + 1 = 3 * k := by omega
    have hlo : (4 * k + 2) * q < 3 * (2 * k) * (2 * k + 1) := by nlinarith
    have hhi : 3 * (2 * k) * (2 * k + 1) ≤ (4 * k + 2) * (q + 1) := by nlinarith
    exact (ceiling_between (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  apply many_two_slice_second 3 (2 * k + 1) k 3 (3 * k) (by omega)
  have hc : 2 * k + 1 = 3 + 2 * (k - 1) := by omega
  rw [hc]
  exact local_three_even_cols (k - 1) (3 * k - 3) (by omega)

/-- Family B: bounded spanning tangent for odd three-slice step-two formats
(3, 2k + 1, 2k + 3) with k >= 2. -/
theorem family_odd_step_two (k : ℕ) (hk : 2 ≤ k) :
    let b := 2 * k + 1
    let c := 2 * k + 3
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let D := 2 * (3 * b * c) + 1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
          T i j l = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t l)) := by
  dsimp only
  have hr : 3 * (2 * k + 1) * (2 * k + 3) ⌈/⌉ (3 + (2 * k + 1) + (2 * k + 3) - 2) = 3 * k + 3 := by
    have hden : 3 + (2 * k + 1) + (2 * k + 3) - 2 = 4 * k + 5 := by omega
    rw [hden]
    have hlo : (4 * k + 5) * (3 * k + 2) < 3 * (2 * k + 1) * (2 * k + 3) := by nlinarith
    have hhi : 3 * (2 * k + 1) * (2 * k + 3) ≤ (4 * k + 5) * (3 * k + 2 + 1) := by nlinarith
    exact ceiling_between (by omega) hlo hhi
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  apply mixed_two_one_second 3 (2 * k + 3) k 3 3 (3 * k + 3) (by omega)
  · have hc : 2 * k + 3 = 3 + 2 * k := by omega
    rw [hc]
    exact local_three_even_cols k (3 * k + 3 - 3) (by omega)
  · exact local_one_slice_corner 3 (2 * k + 3) (3 * k + 3) (by omega) (by omega) (by omega)
      (by simp)

end ThreeSliceOddEvenEngine

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3_H2_R1

/-- Cubic formats of side at least six. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let r := n * n * n ⌈/⌉ (n + n + n - 2)
    let D := 2 * (n * n * n) + 1
    ∃ x : Fin r → Fin n → Fin D, ∃ y : Fin r → Fin n → Fin D, ∃ z : Fin r → Fin n → Fin D,
      ∀ T : Fin n → Fin n → Fin n → ℂ, ∃ u : Fin r → Fin n → ℂ, ∃ v : Fin r → Fin n → ℂ,
        ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- Every other format still asked for by the target. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    (c = b + (a - 3) → ∀ d : ℕ, 10 ≤ d → d % 4 = 2 → a = 2 * d + 2 → 2 * b < d * (4 * d - 1)) →
    ¬(a = b ∧ b = c) →
    ¬(a = 4 ∧ c = b + 1) →
    (∀ h k : ℕ, 2 ≤ h → h ≤ k → (a, b, c) ≠ (2 * h, 2 * k, 2 * k + 2 * h - 2)) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k + 1, 2 * k + 3)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3.H2 := by
  intro cubes rest a b c ha hab hbc hlt hsq hgap
  by_cases hcube : a = b ∧ b = c
  · obtain ⟨hab', hbc'⟩ := hcube
    subst hab'
    subst hbc'
    exact cubes a (hsq rfl)
  by_cases hfour : a = 4 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := hfour
    exact EvenAxisPencilEngine.four_superdiagonal hab
  by_cases heven : ∃ h k : ℕ, 2 ≤ h ∧ h ≤ k ∧ (a, b, c) = (2 * h, 2 * k, 2 * k + 2 * h - 2)
  · obtain ⟨h, k, hh, hhk, hEq⟩ := heven
    have ha' : a = 2 * h := congrArg Prod.fst hEq
    have hb' : b = 2 * k := congrArg (fun t => t.2.1) hEq
    have hc' : c = 2 * k + 2 * h - 2 := congrArg (fun t => t.2.2) hEq
    subst ha'
    subst hb'
    subst hc'
    exact EvenAxisPencilEngine.even_axis_exact_surface hh hhk
  by_cases hsup : ∃ k : ℕ, 2 ≤ k ∧ (a, b, c) = (3, 2 * k, 2 * k + 1)
  · obtain ⟨k, hk, hEq⟩ := hsup
    have ha' : a = 3 := congrArg Prod.fst hEq
    have hb' : b = 2 * k := congrArg (fun t => t.2.1) hEq
    have hc' : c = 2 * k + 1 := congrArg (fun t => t.2.2) hEq
    subst ha'
    subst hb'
    subst hc'
    exact ThreeSliceOddEvenEngine.family_even_superdiag k hk
  by_cases hstep : ∃ k : ℕ, 2 ≤ k ∧ (a, b, c) = (3, 2 * k + 1, 2 * k + 3)
  · obtain ⟨k, hk, hEq⟩ := hstep
    have ha' : a = 3 := congrArg Prod.fst hEq
    have hb' : b = 2 * k + 1 := congrArg (fun t => t.2.1) hEq
    have hc' : c = 2 * k + 3 := congrArg (fun t => t.2.2) hEq
    subst ha'
    subst hb'
    subst hc'
    exact ThreeSliceOddEvenEngine.family_odd_step_two k hk
  refine rest a b c ha hab hbc hlt hsq hgap hcube hfour ?_ ?_ ?_
  · intro h k hh hhk hEq
    exact heven ⟨h, k, hh, hhk, hEq⟩
  · intro k hk hEq
    exact hsup ⟨k, hk, hEq⟩
  · intro k hk hEq
    exact hstep ⟨k, hk, hEq⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R3_H2_R1
