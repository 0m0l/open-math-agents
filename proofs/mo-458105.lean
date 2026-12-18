import OMAStatements.S_mo_458105

open scoped BigOperators TensorProduct
open Mo458105Complement Mo458105Wedge OMA.S_mo_458105

namespace OMA.P_mo_458105

private lemma vec_eq_fin2 {E : Type*} (f : Fin 2 → E) : f = ![f 0, f 1] := by
  ext k
  fin_cases k <;> rfl

private lemma wedge_add_left {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    wedge (x + y) z = wedge x z + wedge y z := by
  have h1 : ![x + y, z] = Function.update ![x, z] 0 (x + y) := by
    ext k; fin_cases k <;> rfl
  have h2 : ![x, z] = Function.update ![x, z] 0 x := by
    ext k; fin_cases k <;> rfl
  have h3 : ![y, z] = Function.update ![x, z] 0 y := by
    ext k; fin_cases k <;> rfl
  rw [wedge, wedge, wedge, h1, h3, h2]
  exact (exteriorPower.ιMulti ℝ 2).map_update_add ![x, z] 0 x y

private lemma wedge_add_right {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    wedge x (y + z) = wedge x y + wedge x z := by
  have h1 : ![x, y + z] = Function.update ![x, y] 1 (y + z) := by
    ext k; fin_cases k <;> rfl
  have h2 : ![x, y] = Function.update ![x, y] 1 y := by
    ext k; fin_cases k <;> rfl
  have h3 : ![x, z] = Function.update ![x, y] 1 z := by
    ext k; fin_cases k <;> rfl
  rw [wedge, wedge, wedge, h1, h3, h2]
  exact (exteriorPower.ιMulti ℝ 2).map_update_add ![x, y] 1 y z

private lemma wedge_smul_left {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (x y : E) :
    wedge (c • x) y = c • wedge x y := by
  have h1 : ![c • x, y] = Function.update ![x, y] 0 (c • x) := by
    ext k; fin_cases k <;> rfl
  have h2 : ![x, y] = Function.update ![x, y] 0 x := by
    ext k; fin_cases k <;> rfl
  rw [wedge, wedge, h1, h2]
  exact (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 0 c x

private lemma wedge_smul_right {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (x y : E) :
    wedge x (c • y) = c • wedge x y := by
  have h1 : ![x, c • y] = Function.update ![x, y] 1 (c • y) := by
    ext k; fin_cases k <;> rfl
  have h2 : ![x, y] = Function.update ![x, y] 1 y := by
    ext k; fin_cases k <;> rfl
  rw [wedge, wedge, h1, h2]
  exact (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 1 c y

private lemma wedge_zero_left {E : Type*} [AddCommGroup E] [Module ℝ E] (y : E) :
    wedge (0 : E) y = 0 := by
  simpa using wedge_smul_left (0 : ℝ) (0 : E) y

private lemma wedge_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    wedge x (0 : E) = 0 := by
  simpa using wedge_smul_right (0 : ℝ) x (0 : E)

private lemma wedge_neg_left {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    wedge (-x) y = -wedge x y := by
  rw [← neg_one_smul ℝ x, wedge_smul_left]
  module

private lemma wedge_neg_right {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    wedge x (-y) = -wedge x y := by
  rw [← neg_one_smul ℝ y, wedge_smul_right]
  module

private lemma wedge_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    wedge (x - y) z = wedge x z - wedge y z := by
  rw [sub_eq_add_neg, wedge_add_left, wedge_neg_left, ← sub_eq_add_neg]

private lemma wedge_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    wedge x (y - z) = wedge x y - wedge x z := by
  rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, ← sub_eq_add_neg]

private lemma wedge_self {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    wedge x x = 0 := by
  rw [wedge]
  exact (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma wedge_swap {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    wedge y x = -wedge x y := by
  have h : wedge (x + y) (x + y) = 0 := wedge_self (x + y)
  rw [wedge_add_left, wedge_add_right, wedge_add_right, wedge_self, wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma wedge_sum_left {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → E) (y : E) :
    wedge (∑ i ∈ s, f i) y = ∑ i ∈ s, wedge (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, wedge_add_left, ih, Finset.sum_insert hi]

private lemma wedge_sum_right {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) (s : Finset ι) (f : ι → E) :
    wedge x (∑ i ∈ s, f i) = ∑ i ∈ s, wedge x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, wedge_add_right, ih, Finset.sum_insert hi]

private lemma symPair_comm {U : Type*} [AddCommGroup U] [Module ℝ U] (u v : U) :
    symPair u v = symPair v u := by
  simp [symPair, add_comm]

private lemma symPair_add_left {U : Type*} [AddCommGroup U] [Module ℝ U] (u₁ u₂ v : U) :
    symPair (u₁ + u₂) v = symPair u₁ v + symPair u₂ v := by
  simp only [symPair, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma symPair_add_right {U : Type*} [AddCommGroup U] [Module ℝ U] (u v₁ v₂ : U) :
    symPair u (v₁ + v₂) = symPair u v₁ + symPair u v₂ := by
  simp only [symPair, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma symPair_smul_left {U : Type*} [AddCommGroup U] [Module ℝ U] (c : ℝ) (u v : U) :
    symPair (c • u) v = c • symPair u v := by
  simp only [symPair, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

private lemma symPair_smul_right {U : Type*} [AddCommGroup U] [Module ℝ U] (c : ℝ) (u v : U) :
    symPair u (c • v) = c • symPair u v := by
  simp only [symPair, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

private lemma symPair_neg_left {U : Type*} [AddCommGroup U] [Module ℝ U] (u v : U) :
    symPair (-u) v = -symPair u v := by
  simpa using symPair_smul_left (-1 : ℝ) u v

private lemma symPair_neg_right {U : Type*} [AddCommGroup U] [Module ℝ U] (u v : U) :
    symPair u (-v) = -symPair u v := by
  simpa using symPair_smul_right (-1 : ℝ) u v

private lemma symPair_sub_left {U : Type*} [AddCommGroup U] [Module ℝ U] (u₁ u₂ v : U) :
    symPair (u₁ - u₂) v = symPair u₁ v - symPair u₂ v := by
  rw [sub_eq_add_neg, symPair_add_left, symPair_neg_left, ← sub_eq_add_neg]

private lemma symPair_sub_right {U : Type*} [AddCommGroup U] [Module ℝ U] (u v₁ v₂ : U) :
    symPair u (v₁ - v₂) = symPair u v₁ - symPair u v₂ := by
  rw [sub_eq_add_neg, symPair_add_right, symPair_neg_right, ← sub_eq_add_neg]

private lemma symPair_zero_left {U : Type*} [AddCommGroup U] [Module ℝ U] (v : U) :
    symPair (0 : U) v = 0 := by
  simp [symPair]

private lemma symPair_zero_right {U : Type*} [AddCommGroup U] [Module ℝ U] (u : U) :
    symPair u (0 : U) = 0 := by
  simp [symPair]

private lemma symPair_sum_left {U ι : Type*} [AddCommGroup U] [Module ℝ U]
    (s : Finset ι) (f : ι → U) (v : U) :
    symPair (∑ i ∈ s, f i) v = ∑ i ∈ s, symPair (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symPair_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, symPair_add_left, ih, Finset.sum_insert hi]

private lemma symPair_sum_right {U ι : Type*} [AddCommGroup U] [Module ℝ U]
    (u : U) (s : Finset ι) (f : ι → U) :
    symPair u (∑ i ∈ s, f i) = ∑ i ∈ s, symPair u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symPair_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, symPair_add_right, ih, Finset.sum_insert hi]

private noncomputable def mapBiv {n : ℕ} (g : V n ≃ₗ[ℝ] V n) : Biv n →ₗ[ℝ] Biv n :=
  exteriorPower.map 2 g.toLinearMap

private lemma mapBiv_wedge {n : ℕ} (g : V n ≃ₗ[ℝ] V n) (x y : V n) :
    mapBiv g (wedge x y) = wedge (g x) (g y) := by
  rw [mapBiv, wedge, wedge, exteriorPower.map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp only [AlternatingMap.compLinearMap_apply]
  congr 1
  ext k
  fin_cases k <;> rfl

private noncomputable def mapTensor {n : ℕ} (g : V n ≃ₗ[ℝ] V n) :
    Biv n ⊗[ℝ] Biv n →ₗ[ℝ] Biv n ⊗[ℝ] Biv n :=
  TensorProduct.map (mapBiv g) (mapBiv g)

private lemma mapTensor_symPair {n : ℕ} (g : V n ≃ₗ[ℝ] V n) (u v : Biv n) :
    mapTensor g (symPair u v) = symPair (mapBiv g u) (mapBiv g v) := by
  simp [mapTensor, symPair]

private lemma preserving_refl {n : ℕ} : Preserving (LinearEquiv.refl ℝ (V n)) := by
  intro x y; rfl

private lemma preserving_trans {n : ℕ} {h g : V n ≃ₗ[ℝ] V n}
    (hh : Preserving h) (hg : Preserving g) : Preserving (h.trans g) := by
  intro x y
  change omega n (g (h x)) (g (h y)) = omega n x y
  rw [hg, hh]

private lemma preserving_symm {n : ℕ} {g : V n ≃ₗ[ℝ] V n}
    (hg : Preserving g) : Preserving g.symm := by
  intro x y
  have := hg (g.symm x) (g.symm y)
  simpa using this.symm

private lemma mapTensor_mem {n : ℕ} {g : V n ≃ₗ[ℝ] V n} (hg : Preserving g)
    {t : Biv n ⊗[ℝ] Biv n} (ht : t ∈ SymOrbit n) :
    mapTensor g t ∈ SymOrbit n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨h, hh, i, j, rfl⟩
    rw [mapTensor_symPair, mapBiv_wedge, mapBiv_wedge]
    exact Submodule.subset_span ⟨h.trans g, preserving_trans hh hg, i, j, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private lemma mem_of_mapTensor_symPair {n : ℕ} {g : V n ≃ₗ[ℝ] V n} (hg : Preserving g)
    {x₁ y₁ x₂ y₂ : V n}
    (h : symPair (wedge x₁ y₁) (wedge x₂ y₂) ∈ SymOrbit n) :
    symPair (wedge (g x₁) (g y₁)) (wedge (g x₂) (g y₂)) ∈ SymOrbit n := by
  have h1 := mapTensor_mem hg h
  rwa [mapTensor_symPair, mapBiv_wedge, mapBiv_wedge] at h1

private def sympJ {n : ℕ} (k : Fin n) : V n ≃ₗ[ℝ] V n where
  toFun x p := match p with
    | .inl i => if i = k then -x (.inr k) else x (.inl i)
    | .inr i => if i = k then x (.inl k) else x (.inr i)
  map_add' x y := by
    ext p
    cases p with
    | inl i => by_cases h : i = k <;> (simp [h]; try ring)
    | inr i => by_cases h : i = k <;> simp [h]
  map_smul' c x := by
    ext p
    cases p with
    | inl i => by_cases h : i = k <;> simp [h]
    | inr i => by_cases h : i = k <;> simp [h]
  invFun x p := match p with
    | .inl i => if i = k then x (.inr k) else x (.inl i)
    | .inr i => if i = k then -x (.inl k) else x (.inr i)
  left_inv x := by
    ext p
    cases p with
    | inl i => by_cases h : i = k <;> simp [h]
    | inr i => by_cases h : i = k <;> simp [h]
  right_inv x := by
    ext p
    cases p with
    | inl i => by_cases h : i = k <;> simp [h]
    | inr i => by_cases h : i = k <;> simp [h]

private lemma preserving_sympJ {n : ℕ} (k : Fin n) : Preserving (sympJ k) := by
  intro x y
  change ∑ i : Fin n, ((sympJ k x) (.inl i) * (sympJ k y) (.inr i) -
      (sympJ k x) (.inr i) * (sympJ k y) (.inl i)) =
    ∑ i : Fin n, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp [sympJ]; ring
  · simp [sympJ, h]

private lemma sympJ_a_eq {n : ℕ} (k : Fin n) : sympJ k (a k) = b k := by
  ext p
  cases p with
  | inl i => by_cases h : i = k <;> simp [sympJ, a, b, h, Pi.single_apply]
  | inr i => by_cases h : i = k <;> simp [sympJ, a, b, h, Pi.single_apply]

private lemma sympJ_b_eq {n : ℕ} (k : Fin n) : sympJ k (b k) = -a k := by
  ext p
  cases p with
  | inl i => by_cases h : i = k <;> simp [sympJ, a, b, h, Pi.single_apply]
  | inr i => by_cases h : i = k <;> simp [sympJ, a, b, h, Pi.single_apply]

private lemma sympJ_a_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) : sympJ k (a i) = a i := by
  ext p
  cases p with
  | inl j =>
    by_cases hjk : j = k
    · subst hjk; simp [sympJ, a, h.symm, Pi.single_apply]
    · simp [sympJ, a, hjk, Pi.single_apply]
  | inr j =>
    by_cases hjk : j = k
    · subst hjk; simp [sympJ, a, h.symm, Pi.single_apply]
    · simp [sympJ, a, hjk, Pi.single_apply]

private lemma sympJ_b_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) : sympJ k (b i) = b i := by
  ext p
  cases p with
  | inl j =>
    by_cases hjk : j = k
    · subst hjk; simp [sympJ, b, h.symm, Pi.single_apply]
    · simp [sympJ, b, hjk, Pi.single_apply]
  | inr j =>
    by_cases hjk : j = k
    · subst hjk; simp [sympJ, b, h.symm, Pi.single_apply]
    · simp [sympJ, b, hjk, Pi.single_apply]

private def sympTab {n : ℕ} (k : Fin n) (t : ℝ) : V n ≃ₗ[ℝ] V n where
  toFun x p := match p with
    | .inl i => x (.inl i)
    | .inr i => x (.inr i) + if i = k then t * x (.inl k) else 0
  map_add' x y := by
    ext p
    cases p with
    | inl i => simp
    | inr i => by_cases h : i = k <;> (simp [h]; try ring)
  map_smul' c x := by
    ext p
    cases p with
    | inl i => simp
    | inr i => by_cases h : i = k <;> (simp [h]; try ring)
  invFun x p := match p with
    | .inl i => x (.inl i)
    | .inr i => x (.inr i) - if i = k then t * x (.inl k) else 0
  left_inv x := by
    ext p
    cases p with
    | inl i => simp
    | inr i => by_cases h : i = k <;> simp [h]
  right_inv x := by
    ext p
    cases p with
    | inl i => simp
    | inr i => by_cases h : i = k <;> simp [h]

private lemma preserving_sympTab {n : ℕ} (k : Fin n) (t : ℝ) : Preserving (sympTab k t) := by
  intro x y
  change ∑ i : Fin n, ((sympTab k t x) (.inl i) * (sympTab k t y) (.inr i) -
      (sympTab k t x) (.inr i) * (sympTab k t y) (.inl i)) =
    ∑ i : Fin n, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp [sympTab]; ring
  · simp [sympTab, h]

private lemma sympTab_a_eq {n : ℕ} (k : Fin n) (t : ℝ) :
    sympTab k t (a k) = a k + t • b k := by
  ext p
  cases p with
  | inl i => simp [sympTab, a, b, Pi.single_apply]
  | inr i => by_cases h : i = k <;> simp [sympTab, a, b, h]

private lemma sympTab_a_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) (t : ℝ) :
    sympTab k t (a i) = a i := by
  ext p
  cases p with
  | inl j => simp [sympTab, a, Pi.single_apply]
  | inr j =>
    by_cases hjk : j = k
    · subst hjk; simp [sympTab, a, h.symm]
    · simp [sympTab, a, hjk]

private def sympSaa {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) : V n ≃ₗ[ℝ] V n where
  toFun x p := match p with
    | .inl k => x (.inl k) + if k = j then t * x (.inl i) else 0
    | .inr k => x (.inr k) - if k = i then t * x (.inr j) else 0
  map_add' x y := by
    ext p
    cases p with
    | inl k => by_cases h : k = j <;> (simp [h]; try ring)
    | inr k => by_cases h : k = i <;> (simp [h]; try ring)
  map_smul' c x := by
    ext p
    cases p with
    | inl k => by_cases h : k = j <;> (simp [h]; try ring)
    | inr k => by_cases h : k = i <;> (simp [h]; try ring)
  invFun x p := match p with
    | .inl k => x (.inl k) - if k = j then t * x (.inl i) else 0
    | .inr k => x (.inr k) + if k = i then t * x (.inr j) else 0
  left_inv x := by
    ext p
    cases p with
    | inl k =>
      by_cases h : k = j
      · subst h; simp [hij]
      · simp [h]
    | inr k =>
      by_cases h : k = i
      · subst h; simp [hij.symm]
      · simp [h]
  right_inv x := by
    ext p
    cases p with
    | inl k =>
      by_cases h : k = j
      · subst h; simp [hij]
      · simp [h]
    | inr k =>
      by_cases h : k = i
      · subst h; simp [hij.symm]
      · simp [h]

private lemma preserving_sympSaa {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    Preserving (sympSaa i j hij t) := by
  intro x y
  change ∑ k : Fin n, ((sympSaa i j hij t x) (.inl k) * (sympSaa i j hij t y) (.inr k) -
      (sympSaa i j hij t x) (.inr k) * (sympSaa i j hij t y) (.inl k)) =
    ∑ k : Fin n, (x (.inl k) * y (.inr k) - x (.inr k) * y (.inl k))
  have hdiff : ∀ k : Fin n,
      ((sympSaa i j hij t x) (.inl k) * (sympSaa i j hij t y) (.inr k) -
        (sympSaa i j hij t x) (.inr k) * (sympSaa i j hij t y) (.inl k)) -
      (x (.inl k) * y (.inr k) - x (.inr k) * y (.inl k)) =
      (if k = i then t * (x (.inr j) * y (.inl i) - x (.inl i) * y (.inr j)) else 0) +
      (if k = j then t * (x (.inl i) * y (.inr j) - x (.inr j) * y (.inl i)) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [sympSaa, hij]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [sympSaa, hij.symm]; ring
      · simp [sympSaa, hki, hkj]
  have hsum :
      (∑ k : Fin n, ((sympSaa i j hij t x) (.inl k) * (sympSaa i j hij t y) (.inr k) -
        (sympSaa i j hij t x) (.inr k) * (sympSaa i j hij t y) (.inl k))) -
      (∑ k : Fin n, (x (.inl k) * y (.inr k) - x (.inr k) * y (.inl k))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  exact sub_eq_zero.mp hsum

private lemma sympSaa_a_i {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSaa i j hij t (a i) = a i + t • a j := by
  ext p
  cases p with
  | inl k =>
    by_cases hkj : k = j
    · subst hkj; simp [sympSaa, a, hij.symm]
    · simp [sympSaa, a, hkj, Pi.single_apply]
  | inr k =>
    by_cases hki : k = i
    · subst hki; simp [sympSaa, a]
    · simp [sympSaa, a, hki]

private lemma sympSaa_b_j {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSaa i j hij t (b j) = b j - t • b i := by
  ext p
  cases p with
  | inl k =>
    by_cases hkj : k = j
    · subst hkj; simp [sympSaa, b]
    · simp [sympSaa, b, hkj]
  | inr k =>
    by_cases hki : k = i
    · subst hki; simp [sympSaa, b, hij]
    · simp [sympSaa, b, hki, Pi.single_apply]

private lemma sympSaa_a_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (t : ℝ) :
    sympSaa i j hij t (a k) = a k := by
  ext p
  cases p with
  | inl l =>
    by_cases hlj : l = j
    · subst hlj; simp [sympSaa, a, hki.symm, Pi.single_apply]
    · simp [sympSaa, a, hlj, Pi.single_apply]
  | inr l =>
    by_cases hli : l = i
    · subst hli; simp [sympSaa, a]
    · simp [sympSaa, a, hli]

private lemma sympSaa_b_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j) (t : ℝ) :
    sympSaa i j hij t (b k) = b k := by
  ext p
  cases p with
  | inl l =>
    by_cases hlj : l = j
    · subst hlj; simp [sympSaa, b]
    · simp [sympSaa, b, hlj]
  | inr l =>
    by_cases hli : l = i
    · subst hli; simp [sympSaa, b, hkj.symm, Pi.single_apply]
    · simp [sympSaa, b, hli, Pi.single_apply]

private def sympSbb {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) : V n ≃ₗ[ℝ] V n :=
  ((sympJ i).symm.trans ((sympJ j).symm.trans
    ((sympSaa i j hij t).trans ((sympJ j).trans (sympJ i)))))

private lemma preserving_sympSbb {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    Preserving (sympSbb i j hij t) :=
  preserving_trans (preserving_symm (preserving_sympJ i))
    (preserving_trans (preserving_symm (preserving_sympJ j))
      (preserving_trans (preserving_sympSaa i j hij t)
        (preserving_trans (preserving_sympJ j) (preserving_sympJ i))))

private lemma sympJ_symm_a_eq {n : ℕ} (k : Fin n) : (sympJ k).symm (a k) = -b k := by
  apply (sympJ k).injective
  simp [sympJ_b_eq]

private lemma sympJ_symm_b_eq {n : ℕ} (k : Fin n) : (sympJ k).symm (b k) = a k := by
  apply (sympJ k).injective
  simp [sympJ_a_eq]

private lemma sympJ_symm_a_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) :
    (sympJ k).symm (a i) = a i := by
  apply (sympJ k).injective
  simp [sympJ_a_ne h]

private lemma sympJ_symm_b_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) :
    (sympJ k).symm (b i) = b i := by
  apply (sympJ k).injective
  simp [sympJ_b_ne h]

private lemma sympSbb_a_i {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSbb i j hij t (a i) = a i := by
  simp [sympSbb, sympJ_symm_a_eq, sympJ_symm_b_ne hij, sympSaa_b_ne hij hij,
    sympJ_b_ne hij, sympJ_b_eq]

private lemma sympSbb_b_i {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSbb i j hij t (b i) = b i + t • b j := by
  simp [sympSbb, sympJ_symm_b_eq, sympJ_symm_a_ne hij, sympSaa_a_i,
    sympJ_a_ne hij, sympJ_a_eq, sympJ_b_ne hij.symm]

private lemma sympSbb_a_j {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSbb i j hij t (a j) = a j - t • a i := by
  simp [sympSbb, sympJ_symm_a_ne hij.symm, sympJ_symm_a_eq, sympSaa_b_j,
    sympJ_b_eq, sympJ_b_ne hij, sympJ_a_ne hij.symm, sub_eq_add_neg]
  abel

private lemma sympSbb_b_j {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) :
    sympSbb i j hij t (b j) = b j := by
  simp [sympSbb, sympJ_symm_b_ne hij.symm, sympJ_symm_b_eq, sympSaa_a_ne hij hij.symm,
    sympJ_a_eq, sympJ_b_ne hij.symm]

private noncomputable def basisVec {n : ℕ} : Sum (Fin n) (Fin n) → V n
  | .inl i => a i
  | .inr i => b i

private def idx {n : ℕ} : Sum (Fin n) (Fin n) → Fin n
  | .inl i => i
  | .inr i => i

private lemma basisVec_eq_single {n : ℕ} (p : Sum (Fin n) (Fin n)) :
    basisVec p = Pi.single p 1 := by
  cases p <;> rfl

private lemma mem_ab_ab {n : ℕ} (i j : Fin n) :
    symPair (wedge (a i) (b i)) (wedge (a j) (b j)) ∈ SymOrbit n :=
  Submodule.subset_span ⟨LinearEquiv.refl ℝ (V n), preserving_refl, i, j, rfl⟩

private lemma symOrbit_neg {n : ℕ} {t : Biv n ⊗[ℝ] Biv n}
    (h : t ∈ SymOrbit n) : -t ∈ SymOrbit n := by
  convert Submodule.smul_mem (SymOrbit n) (-1 : ℝ) h using 1
  module

private lemma symOrbit_sub {n : ℕ} {x y : Biv n ⊗[ℝ] Biv n}
    (hx : x ∈ SymOrbit n) (hy : y ∈ SymOrbit n) : x - y ∈ SymOrbit n := by
  convert Submodule.add_mem (SymOrbit n) hx (symOrbit_neg hy) using 1
  module

private lemma mem_of_two_smul {n : ℕ} {t : Biv n ⊗[ℝ] Biv n}
    (h : (2 : ℝ) • t ∈ SymOrbit n) : t ∈ SymOrbit n := by
  have h1 := Submodule.smul_mem (SymOrbit n) (2⁻¹ : ℝ) h
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h1

private lemma mem_of_four_smul {n : ℕ} {t : Biv n ⊗[ℝ] Biv n}
    (h : (4 : ℝ) • t ∈ SymOrbit n) : t ∈ SymOrbit n := by
  have h1 := Submodule.smul_mem (SymOrbit n) (4⁻¹ : ℝ) h
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_smul] at h1

private lemma step1_aux {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    symPair (wedge (a i) (b i)) (wedge (a i) (b i)) +
      (2 * t) • symPair (wedge (a i) (b i)) (wedge (a j) (b i)) +
      (t * t) • symPair (wedge (a j) (b i)) (wedge (a j) (b i)) ∈ SymOrbit n := by
  have h := mem_of_mapTensor_symPair (preserving_sympSaa i j hij t) (mem_ab_ab i i)
  rw [sympSaa_a_i, sympSaa_b_ne hij hij] at h
  rw [wedge_add_left, wedge_smul_left] at h
  rw [symPair_add_left, symPair_add_right, symPair_add_right,
    symPair_smul_left, symPair_smul_right, symPair_smul_left, symPair_smul_right] at h
  have hcomm : symPair (wedge (a j) (b i)) (wedge (a i) (b i)) =
      symPair (wedge (a i) (b i)) (wedge (a j) (b i)) := symPair_comm _ _
  rw [hcomm, smul_smul] at h
  convert h using 1
  module

private lemma mem_ab_ajbi {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symPair (wedge (a i) (b i)) (wedge (a j) (b i)) ∈ SymOrbit n := by
  have hp := step1_aux hij 1
  have hm := step1_aux hij (-1)
  have hsub := symOrbit_sub hp hm
  apply mem_of_four_smul
  convert hsub using 1
  module

private lemma mem_ajbi_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symPair (wedge (a j) (b i)) (wedge (a j) (b i)) ∈ SymOrbit n := by
  have hp := step1_aux hij 1
  have h0 := mem_ab_ab i i
  have h1 := mem_ab_ajbi hij
  have hcomb : (symPair (wedge (a i) (b i)) (wedge (a i) (b i)) +
      (2 * (1 : ℝ)) • symPair (wedge (a i) (b i)) (wedge (a j) (b i)) +
      ((1 : ℝ) * 1) • symPair (wedge (a j) (b i)) (wedge (a j) (b i))) -
      symPair (wedge (a i) (b i)) (wedge (a i) (b i)) -
      (2 : ℝ) • symPair (wedge (a i) (b i)) (wedge (a j) (b i)) ∈ SymOrbit n :=
    symOrbit_sub (symOrbit_sub hp h0) (Submodule.smul_mem _ (2 : ℝ) h1)
  convert hcomb using 1
  module

private lemma mem_ab_iso_shared {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {p q : Sum (Fin n) (Fin n)} (hp : idx p = i) (hq : idx q = j) :
    symPair (wedge (a i) (b i)) (wedge (basisVec p) (basisVec q)) ∈ SymOrbit n := by
  have hbase : symPair (wedge (a i) (b i)) (wedge (b i) (a j)) ∈ SymOrbit n := by
    have h := mem_ab_ajbi hij
    rw [wedge_swap (b i) (a j), symPair_neg_right] at h
    convert symOrbit_neg h using 1
    module
  cases p with
  | inl i' =>
    simp only [idx] at hp; subst hp
    cases q with
    | inl j' =>
      simp only [idx] at hq; subst hq
      have h := mem_of_mapTensor_symPair (preserving_sympJ i') hbase
      rw [sympJ_a_eq, sympJ_b_eq, sympJ_a_ne hij.symm] at h
      rw [wedge_neg_right, wedge_swap (a i') (b i'), neg_neg, wedge_neg_left, symPair_neg_right] at h
      convert symOrbit_neg h using 1
      simp only [basisVec]
      module
    | inr j' =>
      simp only [idx] at hq; subst hq
      have h1 := mem_of_mapTensor_symPair (preserving_sympJ i') hbase
      rw [sympJ_a_eq, sympJ_b_eq, sympJ_a_ne hij.symm] at h1
      rw [wedge_neg_right, wedge_swap (a i') (b i'), neg_neg, wedge_neg_left, symPair_neg_right] at h1
      have h1' : symPair (wedge (a i') (b i')) (wedge (a i') (a j')) ∈ SymOrbit n := by
        convert symOrbit_neg h1 using 1
        module
      have h2 := mem_of_mapTensor_symPair (preserving_sympJ j') h1'
      rw [sympJ_a_ne hij, sympJ_b_ne hij, sympJ_a_eq] at h2
      simpa [basisVec] using h2
  | inr i' =>
    simp only [idx] at hp; subst hp
    cases q with
    | inl j' =>
      simp only [idx] at hq; subst hq
      simpa [basisVec] using hbase
    | inr j' =>
      simp only [idx] at hq; subst hq
      have h := mem_of_mapTensor_symPair (preserving_sympJ j') hbase
      rw [sympJ_a_ne hij, sympJ_b_ne hij, sympJ_a_eq] at h
      simpa [basisVec] using h

private lemma mem_iso_sq {n : ℕ} {p q : Sum (Fin n) (Fin n)} (hpq : idx p ≠ idx q) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec p) (basisVec q)) ∈ SymOrbit n := by
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      simp only [idx] at hpq
      have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_ajbi_sq hpq.symm)
      rw [sympJ_a_ne hpq, sympJ_b_eq, wedge_neg_right, symPair_neg_left, symPair_neg_right] at h
      convert h using 1
      simp only [basisVec]
      module
    | inr j =>
      simp only [idx] at hpq
      simpa [basisVec] using mem_ajbi_sq hpq.symm
  | inr i =>
    cases q with
    | inl j =>
      simp only [idx] at hpq
      have h := mem_ajbi_sq hpq
      rw [wedge_swap (b i) (a j), symPair_neg_left, symPair_neg_right] at h
      convert h using 1
      simp only [basisVec]
      module
    | inr j =>
      simp only [idx] at hpq
      have h := mem_of_mapTensor_symPair (preserving_sympJ i) (mem_ajbi_sq hpq.symm)
      rw [sympJ_a_eq, sympJ_b_ne hpq.symm] at h
      simpa [basisVec] using h

private lemma mem_ab_iso_disj_base {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symPair (wedge (a i) (b i)) (wedge (a k) (b j)) ∈ SymOrbit n := by
  have h := mem_of_mapTensor_symPair (preserving_sympSaa j k hjk 1) (mem_ab_ab i j)
  rw [sympSaa_a_ne hjk hij, sympSaa_b_ne hjk hik, sympSaa_a_i, sympSaa_b_ne hjk hjk] at h
  rw [one_smul, wedge_add_left, symPair_add_right] at h
  have hsub := symOrbit_sub h (mem_ab_ab i j)
  convert hsub using 1
  module

private lemma mem_ab_iso_disj {n : ℕ} {i : Fin n} {p q : Sum (Fin n) (Fin n)}
    (hip : i ≠ idx p) (hiq : i ≠ idx q) (hpq : idx p ≠ idx q) :
    symPair (wedge (a i) (b i)) (wedge (basisVec p) (basisVec q)) ∈ SymOrbit n := by
  cases p with
  | inl k =>
    cases q with
    | inl j =>
      simp only [idx] at hip hiq hpq
      have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_ab_iso_disj_base hiq hip hpq.symm)
      rw [sympJ_a_ne hiq, sympJ_b_ne hiq, sympJ_a_ne hpq, sympJ_b_eq,
        wedge_neg_right, symPair_neg_right] at h
      convert symOrbit_neg h using 1
      simp only [basisVec]
      module
    | inr j =>
      simp only [idx] at hip hiq hpq
      simpa [basisVec] using mem_ab_iso_disj_base hiq hip hpq.symm
  | inr k =>
    cases q with
    | inl j =>
      simp only [idx] at hip hiq hpq
      have h := mem_ab_iso_disj_base hip hiq hpq
      rw [wedge_swap (b k) (a j), symPair_neg_right] at h
      convert symOrbit_neg h using 1
      simp only [basisVec]
      module
    | inr j =>
      simp only [idx] at hip hiq hpq
      have h := mem_of_mapTensor_symPair (preserving_sympJ k) (mem_ab_iso_disj_base hiq hip hpq.symm)
      rw [sympJ_a_ne hip, sympJ_b_ne hip, sympJ_a_eq, sympJ_b_ne hpq.symm] at h
      simpa [basisVec] using h

private lemma mem_aiaj_aibj {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symPair (wedge (a i) (a j)) (wedge (a i) (b j)) ∈ SymOrbit n := by
  have hsq : symPair (wedge (a i) (a j)) (wedge (a i) (a j)) ∈ SymOrbit n := by
    simpa [basisVec] using mem_iso_sq (p := .inl i) (q := .inl j) hij
  have hsq2 : symPair (wedge (a i) (b j)) (wedge (a i) (b j)) ∈ SymOrbit n := by
    simpa [basisVec] using mem_iso_sq (p := .inl i) (q := .inr j) hij
  have h := mem_of_mapTensor_symPair (preserving_sympTab j 1) hsq
  rw [sympTab_a_ne hij, sympTab_a_eq, one_smul, wedge_add_right] at h
  rw [symPair_add_left, symPair_add_right, symPair_add_right] at h
  have hcomm : symPair (wedge (a i) (b j)) (wedge (a i) (a j)) =
      symPair (wedge (a i) (a j)) (wedge (a i) (b j)) := symPair_comm _ _
  rw [hcomm] at h
  have hsub := symOrbit_sub (symOrbit_sub h hsq) hsq2
  apply mem_of_two_smul
  convert hsub using 1
  module

private lemma mem_ajbi_aibj {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symPair (wedge (a j) (b i)) (wedge (a i) (b j)) ∈ SymOrbit n := by
  let g : V n ≃ₗ[ℝ] V n := (sympSaa i j hij 1).trans (sympSbb i j hij (-1))
  have hg : Preserving g :=
    preserving_trans (preserving_sympSaa i j hij 1) (preserving_sympSbb i j hij (-1))
  have h := mem_of_mapTensor_symPair hg (mem_ab_ab i j)
  have hga_i : g (a i) = (2 : ℝ) • a i + a j := by
    change sympSbb i j hij (-1) (sympSaa i j hij 1 (a i)) = _
    rw [sympSaa_a_i, one_smul, map_add, sympSbb_a_i, sympSbb_a_j]
    module
  have hgb_i : g (b i) = b i - b j := by
    change sympSbb i j hij (-1) (sympSaa i j hij 1 (b i)) = _
    rw [sympSaa_b_ne hij hij, sympSbb_b_i]
    module
  have hga_j : g (a j) = a j + a i := by
    change sympSbb i j hij (-1) (sympSaa i j hij 1 (a j)) = _
    rw [sympSaa_a_ne hij hij.symm, sympSbb_a_j]
    module
  have hgb_j : g (b j) = (2 : ℝ) • b j - b i := by
    change sympSbb i j hij (-1) (sympSaa i j hij 1 (b j)) = _
    rw [sympSaa_b_j, one_smul, map_sub, sympSbb_b_j, sympSbb_b_i]
    module
  rw [hga_i, hgb_i, hga_j, hgb_j] at h
  set U := wedge (a i) (b i)
  set W := wedge (a j) (b j)
  set P := wedge (a j) (b i)
  set Q := wedge (a i) (b j)
  have hX : wedge ((2 : ℝ) • a i + a j) (b i - b j) = (2 : ℝ) • U - W + P - (2 : ℝ) • Q := by
    rw [wedge_add_left, wedge_sub_right, wedge_sub_right, wedge_smul_left, wedge_smul_left]
    module
  have hY : wedge (a j + a i) ((2 : ℝ) • b j - b i) = -U + (2 : ℝ) • W - P + (2 : ℝ) • Q := by
    rw [wedge_add_left, wedge_sub_right, wedge_sub_right, wedge_smul_right, wedge_smul_right]
    module
  rw [hX, hY] at h
  have hUU : symPair U U ∈ SymOrbit n := mem_ab_ab i i
  have hWW : symPair W W ∈ SymOrbit n := mem_ab_ab j j
  have hUW : symPair U W ∈ SymOrbit n := mem_ab_ab i j
  have hUP : symPair U P ∈ SymOrbit n := mem_ab_ajbi hij
  have hUQ : symPair U Q ∈ SymOrbit n := by
    simpa [U, Q, basisVec] using mem_ab_iso_shared hij (p := .inl i) (q := .inr j) rfl rfl
  have hWP : symPair W P ∈ SymOrbit n := by
    have h1 := mem_ab_iso_shared hij.symm (p := .inl j) (q := .inr i) rfl rfl
    simpa [W, P, basisVec] using h1
  have hWQ : symPair W Q ∈ SymOrbit n := by
    have h1 := mem_ab_iso_shared hij.symm (p := .inr j) (q := .inl i) rfl rfl
    rw [basisVec, basisVec, wedge_swap (a i) (b j), symPair_neg_right] at h1
    convert symOrbit_neg h1 using 1
    module
  have hPP : symPair P P ∈ SymOrbit n := mem_ajbi_sq hij
  have hQQ : symPair Q Q ∈ SymOrbit n := by
    simpa [Q, basisVec] using mem_iso_sq (p := .inl i) (q := .inr j) hij
  have hrem :
      (-2 : ℝ) • symPair U U + (-2 : ℝ) • symPair W W + (5 : ℝ) • symPair U W +
      (-3 : ℝ) • symPair U P + (6 : ℝ) • symPair U Q + (3 : ℝ) • symPair W P +
      (-6 : ℝ) • symPair W Q + (-1 : ℝ) • symPair P P + (-4 : ℝ) • symPair Q Q ∈ SymOrbit n := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ hUU
    · exact Submodule.smul_mem _ _ hWW
    · exact Submodule.smul_mem _ _ hUW
    · exact Submodule.smul_mem _ _ hUP
    · exact Submodule.smul_mem _ _ hUQ
    · exact Submodule.smul_mem _ _ hWP
    · exact Submodule.smul_mem _ _ hWQ
    · exact Submodule.smul_mem _ _ hPP
    · exact Submodule.smul_mem _ _ hQQ
  have hexp : symPair ((2 : ℝ) • U - W + P - (2 : ℝ) • Q) (-U + (2 : ℝ) • W - P + (2 : ℝ) • Q) =
      ((-2 : ℝ) • symPair U U + (-2 : ℝ) • symPair W W + (5 : ℝ) • symPair U W +
      (-3 : ℝ) • symPair U P + (6 : ℝ) • symPair U Q + (3 : ℝ) • symPair W P +
      (-6 : ℝ) • symPair W Q + (-1 : ℝ) • symPair P P + (-4 : ℝ) • symPair Q Q) +
      (4 : ℝ) • symPair P Q := by
    simp only [symPair_add_left, symPair_sub_left, symPair_add_right, symPair_sub_right,
      symPair_smul_left, symPair_smul_right, symPair_neg_right,
      symPair_comm W U, symPair_comm P U, symPair_comm Q U,
      symPair_comm P W, symPair_comm Q W, symPair_comm Q P]
    module
  rw [hexp] at h
  have h4 := symOrbit_sub h hrem
  apply mem_of_four_smul
  convert h4 using 1
  module

private lemma mem_aiaj_bibj {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    symPair (wedge (a i) (a j)) (wedge (b i) (b j)) ∈ SymOrbit n := by
  have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_ajbi_aibj hij)
  rw [sympJ_a_eq, sympJ_b_ne hij, sympJ_a_ne hij, sympJ_b_eq] at h
  rw [wedge_swap (b i) (b j), wedge_neg_right, symPair_neg_left, symPair_neg_right,
    symPair_comm] at h
  convert h using 1
  module

private lemma mem_iso_same_pair {n : ℕ} {p q r s : Sum (Fin n) (Fin n)}
    (hpq : idx p ≠ idx q) (hpr : idx p = idx r) (hqs : idx q = idx s) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
  by_cases h1 : p = r
  · subst h1
    by_cases h2 : q = s
    · subst h2
      exact mem_iso_sq hpq
    · cases p with
      | inl i =>
        cases q with
        | inl j =>
          cases s with
          | inl j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
          | inr j' => simp only [idx] at hpq hqs; subst hqs; simpa [basisVec] using mem_aiaj_aibj hpq
        | inr j =>
          cases s with
          | inl j' =>
            simp only [idx] at hpq hqs; subst hqs
            rw [symPair_comm]
            simpa [basisVec] using mem_aiaj_aibj hpq
          | inr j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
      | inr i =>
        cases q with
        | inl j =>
          cases s with
          | inl j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
          | inr j' =>
            simp only [idx] at hpq hqs; subst hqs
            have h := mem_of_mapTensor_symPair (preserving_sympJ i) (mem_aiaj_aibj hpq)
            rw [sympJ_a_eq, sympJ_a_ne hpq.symm, sympJ_b_ne hpq.symm] at h
            simpa [basisVec] using h
        | inr j =>
          cases s with
          | inl j' =>
            simp only [idx] at hpq hqs; subst hqs
            rw [symPair_comm]
            have h := mem_of_mapTensor_symPair (preserving_sympJ i) (mem_aiaj_aibj hpq)
            rw [sympJ_a_eq, sympJ_a_ne hpq.symm, sympJ_b_ne hpq.symm] at h
            simpa [basisVec] using h
          | inr j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
  · by_cases h2 : q = s
    · subst h2
      rw [wedge_swap (basisVec q) (basisVec p), wedge_swap (basisVec q) (basisVec r),
        symPair_neg_left, symPair_neg_right]
      apply symOrbit_neg
      apply symOrbit_neg
      cases q with
      | inl j =>
        cases p with
        | inl i =>
          cases r with
          | inl i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1
          | inr i' => simp only [idx] at hpq hpr; subst hpr; simpa [basisVec] using mem_aiaj_aibj hpq.symm
        | inr i =>
          cases r with
          | inl i' =>
            simp only [idx] at hpq hpr; subst hpr
            rw [symPair_comm]
            simpa [basisVec] using mem_aiaj_aibj hpq.symm
          | inr i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1
      | inr j =>
        cases p with
        | inl i =>
          cases r with
          | inl i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1
          | inr i' =>
            simp only [idx] at hpq hpr; subst hpr
            have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_aiaj_aibj hpq.symm)
            rw [sympJ_a_eq, sympJ_a_ne hpq, sympJ_b_ne hpq] at h
            simpa [basisVec] using h
        | inr i =>
          cases r with
          | inl i' =>
            simp only [idx] at hpq hpr; subst hpr
            rw [symPair_comm]
            have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_aiaj_aibj hpq.symm)
            rw [sympJ_a_eq, sympJ_a_ne hpq, sympJ_b_ne hpq] at h
            simpa [basisVec] using h
          | inr i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1
    · cases p with
      | inl i =>
        cases r with
        | inl i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1
        | inr i' =>
          simp only [idx] at hpr; subst hpr
          cases q with
          | inl j =>
            cases s with
            | inl j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
            | inr j' => simp only [idx] at hpq hqs; subst hqs; simpa [basisVec] using mem_aiaj_bibj hpq
          | inr j =>
            cases s with
            | inl j' =>
              simp only [idx] at hpq hqs; subst hqs
              have h := mem_ajbi_aibj hpq
              rw [symPair_comm, wedge_swap (b i) (a j), symPair_neg_right] at h
              have h' := symOrbit_neg h
              convert h' using 1
              simp only [basisVec]
              module
            | inr j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
      | inr i =>
        cases r with
        | inl i' =>
          simp only [idx] at hpr; subst hpr
          cases q with
          | inl j =>
            cases s with
            | inl j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
            | inr j' =>
              simp only [idx] at hpq hqs; subst hqs
              have h := mem_ajbi_aibj hpq
              rw [wedge_swap (b i) (a j), symPair_neg_left] at h
              have h' := symOrbit_neg h
              convert h' using 1
              simp only [basisVec]
              module
          | inr j =>
            cases s with
            | inl j' =>
              simp only [idx] at hpq hqs; subst hqs
              rw [symPair_comm]
              simpa [basisVec] using mem_aiaj_bibj hpq
            | inr j' => simp only [idx] at hqs; subst hqs; exact absurd rfl h2
        | inr i' => simp only [idx] at hpr; subst hpr; exact absurd rfl h1

private lemma mem_aiaj_aiak {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symPair (wedge (a i) (a j)) (wedge (a i) (a k)) ∈ SymOrbit n := by
  have hsq1 : symPair (wedge (a i) (a j)) (wedge (a i) (a j)) ∈ SymOrbit n := by
    simpa [basisVec] using mem_iso_sq (p := .inl i) (q := .inl j) hij
  have hsq2 : symPair (wedge (a i) (a k)) (wedge (a i) (a k)) ∈ SymOrbit n := by
    simpa [basisVec] using mem_iso_sq (p := .inl i) (q := .inl k) hik
  have h := mem_of_mapTensor_symPair (preserving_sympSaa j k hjk 1) hsq1
  rw [sympSaa_a_ne hjk hij, sympSaa_a_i, one_smul, wedge_add_right] at h
  rw [symPair_add_left, symPair_add_right, symPair_add_right] at h
  have hcomm : symPair (wedge (a i) (a k)) (wedge (a i) (a j)) =
      symPair (wedge (a i) (a j)) (wedge (a i) (a k)) := symPair_comm _ _
  rw [hcomm] at h
  have hsub := symOrbit_sub (symOrbit_sub h hsq1) hsq2
  apply mem_of_two_smul
  convert hsub using 1
  module

private lemma mem_aiaj_bibk {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symPair (wedge (a i) (a j)) (wedge (b i) (b k)) ∈ SymOrbit n := by
  have h0 := mem_aiaj_bibj hij
  have h := mem_of_mapTensor_symPair (preserving_sympSaa k j hjk.symm 1) h0
  rw [sympSaa_a_ne hjk.symm hik, sympSaa_a_ne hjk.symm hjk,
    sympSaa_b_ne hjk.symm hij, sympSaa_b_j, one_smul, wedge_sub_right, symPair_sub_right] at h
  have hsub := symOrbit_sub h0 h
  convert hsub using 1
  module

private lemma mem_iso_share_one_same {n : ℕ} {p q s : Sum (Fin n) (Fin n)}
    (hpq : idx p ≠ idx q) (hps : idx p ≠ idx s) (hqs : idx q ≠ idx s) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec p) (basisVec s)) ∈ SymOrbit n := by
  have h1 : ∀ (i : Fin n) (q s : Sum (Fin n) (Fin n)),
      i ≠ idx q → i ≠ idx s → idx q ≠ idx s →
      symPair (wedge (a i) (basisVec q)) (wedge (a i) (basisVec s)) ∈ SymOrbit n := by
    intro i q s hij hik hjk
    cases q with
    | inl j =>
      cases s with
      | inl k =>
        simp only [idx] at hij hik hjk
        simpa [basisVec] using mem_aiaj_aiak hij hik hjk
      | inr k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ k) (mem_aiaj_aiak hij hik hjk)
        rw [sympJ_a_ne hik, sympJ_a_ne hjk, sympJ_a_eq] at h
        simpa [basisVec] using h
    | inr j =>
      cases s with
      | inl k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_aiaj_aiak hij hik hjk)
        rw [sympJ_a_ne hij, sympJ_a_eq, sympJ_a_ne hjk.symm] at h
        simpa [basisVec] using h
      | inr k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_aiaj_aiak hij hik hjk)
        rw [sympJ_a_ne hij, sympJ_a_eq, sympJ_a_ne hjk.symm] at h
        have h2 := mem_of_mapTensor_symPair (preserving_sympJ k) h
        rw [sympJ_a_ne hik, sympJ_b_ne hjk, sympJ_a_eq] at h2
        simpa [basisVec] using h2
  cases p with
  | inl i =>
    exact h1 i q s hpq hps hqs
  | inr i =>
    have h := mem_of_mapTensor_symPair (preserving_sympJ i)
      (h1 i q s hpq hps hqs)
    have hq' : sympJ i (basisVec q) = basisVec q := by
      cases q with
      | inl j => exact sympJ_a_ne hpq.symm
      | inr j => exact sympJ_b_ne hpq.symm
    have hs' : sympJ i (basisVec s) = basisVec s := by
      cases s with
      | inl k => exact sympJ_a_ne hps.symm
      | inr k => exact sympJ_b_ne hps.symm
    rw [sympJ_a_eq, hq', hs'] at h
    simpa [basisVec] using h

private lemma mem_iso_share_one_opp {n : ℕ} {p q r s : Sum (Fin n) (Fin n)}
    (hpr : idx p = idx r) (hpne : p ≠ r)
    (hpq : idx p ≠ idx q) (hps : idx p ≠ idx s) (hqs : idx q ≠ idx s) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
  have h1 : ∀ (i : Fin n) (q s : Sum (Fin n) (Fin n)),
      i ≠ idx q → i ≠ idx s → idx q ≠ idx s →
      symPair (wedge (a i) (basisVec q)) (wedge (b i) (basisVec s)) ∈ SymOrbit n := by
    intro i q s hij hik hjk
    cases q with
    | inl j =>
      cases s with
      | inl k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ k) (mem_aiaj_bibk hij hik hjk)
        rw [sympJ_a_ne hik, sympJ_a_ne hjk, sympJ_b_ne hik, sympJ_b_eq,
          wedge_neg_right, symPair_neg_right] at h
        have h' := symOrbit_neg h
        convert h' using 1
        simp only [basisVec]
        module
      | inr k =>
        simp only [idx] at hij hik hjk
        simpa [basisVec] using mem_aiaj_bibk hij hik hjk
    | inr j =>
      cases s with
      | inl k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ k) (mem_aiaj_bibk hij hik hjk)
        rw [sympJ_a_ne hik, sympJ_a_ne hjk, sympJ_b_ne hik, sympJ_b_eq,
          wedge_neg_right, symPair_neg_right] at h
        have h' : symPair (wedge (a i) (a j)) (wedge (b i) (a k)) ∈ SymOrbit n := by
          convert symOrbit_neg h using 1
          module
        have h2 := mem_of_mapTensor_symPair (preserving_sympJ j) h'
        rw [sympJ_a_ne hij, sympJ_a_eq, sympJ_b_ne hij, sympJ_a_ne hjk.symm] at h2
        simpa [basisVec] using h2
      | inr k =>
        simp only [idx] at hij hik hjk
        have h := mem_of_mapTensor_symPair (preserving_sympJ j) (mem_aiaj_bibk hij hik hjk)
        rw [sympJ_a_ne hij, sympJ_a_eq, sympJ_b_ne hij, sympJ_b_ne hjk.symm] at h
        simpa [basisVec] using h
  cases p with
  | inl i =>
    cases r with
    | inl i' => simp only [idx] at hpr; subst hpr; exact absurd rfl hpne
    | inr i' =>
      simp only [idx] at hpr; subst hpr
      exact h1 i q s hpq hps hqs
  | inr i =>
    cases r with
    | inl i' =>
      simp only [idx] at hpr; subst hpr
      rw [symPair_comm]
      exact h1 i s q hps hpq hqs.symm
    | inr i' => simp only [idx] at hpr; subst hpr; exact absurd rfl hpne

private lemma mem_ajbi_albk {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (_hjl : j ≠ l) (hkl : k ≠ l) :
    symPair (wedge (a j) (b i)) (wedge (a l) (b k)) ∈ SymOrbit n := by
  let g : V n ≃ₗ[ℝ] V n := (sympSaa k l hkl 1).trans (sympSaa i j hij 1)
  have hg : Preserving g :=
    preserving_trans (preserving_sympSaa k l hkl 1) (preserving_sympSaa i j hij 1)
  have h := mem_of_mapTensor_symPair hg (mem_ab_ab i k)
  have hga_i : g (a i) = a i + a j := by
    change sympSaa i j hij 1 (sympSaa k l hkl 1 (a i)) = _
    rw [sympSaa_a_ne hkl hik, sympSaa_a_i, one_smul]
  have hgb_i : g (b i) = b i := by
    change sympSaa i j hij 1 (sympSaa k l hkl 1 (b i)) = _
    rw [sympSaa_b_ne hkl hil, sympSaa_b_ne hij hij]
  have hga_k : g (a k) = a k + a l := by
    change sympSaa i j hij 1 (sympSaa k l hkl 1 (a k)) = _
    rw [sympSaa_a_i, one_smul, map_add, sympSaa_a_ne hij hik.symm, sympSaa_a_ne hij hil.symm]
  have hgb_k : g (b k) = b k := by
    change sympSaa i j hij 1 (sympSaa k l hkl 1 (b k)) = _
    rw [sympSaa_b_ne hkl hkl, sympSaa_b_ne hij hjk.symm]
  rw [hga_i, hgb_i, hga_k, hgb_k, wedge_add_left, wedge_add_left] at h
  rw [symPair_add_left, symPair_add_right, symPair_add_right] at h
  have h1 : symPair (wedge (a i) (b i)) (wedge (a k) (b k)) ∈ SymOrbit n := mem_ab_ab i k
  have h2 : symPair (wedge (a i) (b i)) (wedge (a l) (b k)) ∈ SymOrbit n :=
    mem_ab_iso_disj_base hik hil hkl
  have h3 : symPair (wedge (a j) (b i)) (wedge (a k) (b k)) ∈ SymOrbit n := by
    rw [symPair_comm]
    exact mem_ab_iso_disj_base hik.symm hjk.symm hij
  have hsub := symOrbit_sub (symOrbit_sub (symOrbit_sub h h1) h2) h3
  convert hsub using 1
  abel

private lemma mem_iso_disj {n : ℕ} {p q r s : Sum (Fin n) (Fin n)}
    (hpq : idx p ≠ idx q) (hpr : idx p ≠ idx r) (hps : idx p ≠ idx s)
    (hqr : idx q ≠ idx r) (hqs : idx q ≠ idx s) (hrs : idx r ≠ idx s) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
  have flip_p : ∀ {p q r s : Sum (Fin n) (Fin n)},
      idx p ≠ idx q → idx p ≠ idx r → idx p ≠ idx s →
      symPair (wedge (a (idx p)) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n →
      symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
    intro p q r s hpq hpr hps h
    cases p with
    | inl i => exact h
    | inr i =>
      simp only [idx] at hpq hpr hps h
      have h' := mem_of_mapTensor_symPair (preserving_sympJ i) h
      have hq' : sympJ i (basisVec q) = basisVec q := by
        cases q with | inl j => exact sympJ_a_ne hpq.symm | inr j => exact sympJ_b_ne hpq.symm
      have hr' : sympJ i (basisVec r) = basisVec r := by
        cases r with | inl j => exact sympJ_a_ne hpr.symm | inr j => exact sympJ_b_ne hpr.symm
      have hs' : sympJ i (basisVec s) = basisVec s := by
        cases s with | inl j => exact sympJ_a_ne hps.symm | inr j => exact sympJ_b_ne hps.symm
      rw [sympJ_a_eq, hq', hr', hs'] at h'
      simpa [basisVec] using h'
  have flip_q : ∀ {i : Fin n} {q r s : Sum (Fin n) (Fin n)},
      i ≠ idx q → idx q ≠ idx r → idx q ≠ idx s →
      symPair (wedge (a i) (b (idx q))) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n →
      symPair (wedge (a i) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
    intro i q r s hiq hqr hqs h
    cases q with
    | inr j => exact h
    | inl j =>
      simp only [idx] at hiq hqr hqs h
      have h' := mem_of_mapTensor_symPair (preserving_sympJ j) h
      have hr' : sympJ j (basisVec r) = basisVec r := by
        cases r with | inl k => exact sympJ_a_ne hqr.symm | inr k => exact sympJ_b_ne hqr.symm
      have hs' : sympJ j (basisVec s) = basisVec s := by
        cases s with | inl k => exact sympJ_a_ne hqs.symm | inr k => exact sympJ_b_ne hqs.symm
      rw [sympJ_a_ne hiq, sympJ_b_eq, hr', hs', wedge_neg_right, symPair_neg_left] at h'
      convert symOrbit_neg h' using 1
      simp only [basisVec]
      module
  have flip_r : ∀ {i j : Fin n} {r s : Sum (Fin n) (Fin n)},
      i ≠ idx r → j ≠ idx r → idx r ≠ idx s →
      symPair (wedge (a i) (b j)) (wedge (a (idx r)) (basisVec s)) ∈ SymOrbit n →
      symPair (wedge (a i) (b j)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
    intro i j r s hir hjr hrs h
    cases r with
    | inl k => exact h
    | inr k =>
      simp only [idx] at hir hjr hrs h
      have h' := mem_of_mapTensor_symPair (preserving_sympJ k) h
      have hs' : sympJ k (basisVec s) = basisVec s := by
        cases s with | inl l => exact sympJ_a_ne hrs.symm | inr l => exact sympJ_b_ne hrs.symm
      rw [sympJ_a_ne hir, sympJ_b_ne hjr, sympJ_a_eq, hs'] at h'
      simpa [basisVec] using h'
  have flip_s : ∀ {i j k : Fin n} {s : Sum (Fin n) (Fin n)},
      i ≠ idx s → j ≠ idx s → k ≠ idx s →
      symPair (wedge (a i) (b j)) (wedge (a k) (b (idx s))) ∈ SymOrbit n →
      symPair (wedge (a i) (b j)) (wedge (a k) (basisVec s)) ∈ SymOrbit n := by
    intro i j k s his hjs hks h
    cases s with
    | inr l => exact h
    | inl l =>
      simp only [idx] at his hjs hks h
      have h' := mem_of_mapTensor_symPair (preserving_sympJ l) h
      rw [sympJ_a_ne his, sympJ_b_ne hjs, sympJ_a_ne hks, sympJ_b_eq,
        wedge_neg_right, symPair_neg_right] at h'
      convert symOrbit_neg h' using 1
      simp only [basisVec]
      module
  refine flip_p hpq hpr hps ?_
  refine flip_q hpq hqr hqs ?_
  refine flip_r hpr hqr hrs ?_
  refine flip_s hps hqs hrs ?_
  exact mem_ajbi_albk hpq.symm hqs hqr hps hpr hrs.symm

private lemma mem_ab_any {n : ℕ} (i : Fin n) (r s : Sum (Fin n) (Fin n)) :
    symPair (wedge (a i) (b i)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
  by_cases hrs_eq : r = s
  · subst hrs_eq; simp [wedge_self, symPair_zero_right]
  · by_cases hrs : idx r = idx s
    · cases r with
      | inl k =>
        cases s with
        | inl k' => simp only [idx] at hrs; subst hrs; exact absurd rfl hrs_eq
        | inr k' => simp only [idx] at hrs; subst hrs; simpa [basisVec] using mem_ab_ab i k
      | inr k =>
        cases s with
        | inl k' =>
          simp only [idx] at hrs; subst hrs
          rw [basisVec, basisVec, wedge_swap (a k) (b k), symPair_neg_right]
          exact symOrbit_neg (mem_ab_ab i k)
        | inr k' => simp only [idx] at hrs; subst hrs; exact absurd rfl hrs_eq
    · by_cases hir : i = idx r
      · exact mem_ab_iso_shared (hir ▸ hrs) hir.symm rfl
      · by_cases his : i = idx s
        · rw [wedge_swap (basisVec s) (basisVec r), symPair_neg_right]
          exact symOrbit_neg (mem_ab_iso_shared (his ▸ Ne.symm hrs) his.symm rfl)
        · exact mem_ab_iso_disj hir his hrs

private lemma mem_basis_all {n : ℕ} (p q r s : Sum (Fin n) (Fin n)) :
    symPair (wedge (basisVec p) (basisVec q)) (wedge (basisVec r) (basisVec s)) ∈ SymOrbit n := by
  by_cases hpq_eq : p = q
  · subst hpq_eq; simp [wedge_self, symPair_zero_left]
  · by_cases hrs_eq : r = s
    · subst hrs_eq; simp [wedge_self, symPair_zero_right]
    · by_cases hpq : idx p = idx q
      · cases p with
        | inl i =>
          cases q with
          | inl i' => simp only [idx] at hpq; subst hpq; exact absurd rfl hpq_eq
          | inr i' => simp only [idx] at hpq; subst hpq; simpa [basisVec] using mem_ab_any i r s
        | inr i =>
          cases q with
          | inl i' =>
            simp only [idx] at hpq; subst hpq
            rw [basisVec, basisVec, wedge_swap (a i) (b i), symPair_neg_left]
            exact symOrbit_neg (mem_ab_any i r s)
          | inr i' => simp only [idx] at hpq; subst hpq; exact absurd rfl hpq_eq
      · by_cases hrs : idx r = idx s
        · rw [symPair_comm]
          cases r with
          | inl k =>
            cases s with
            | inl k' => simp only [idx] at hrs; subst hrs; exact absurd rfl hrs_eq
            | inr k' => simp only [idx] at hrs; subst hrs; simpa [basisVec] using mem_ab_any k p q
          | inr k =>
            cases s with
            | inl k' =>
              simp only [idx] at hrs; subst hrs
              rw [basisVec, basisVec, wedge_swap (a k) (b k), symPair_neg_left]
              exact symOrbit_neg (mem_ab_any k p q)
            | inr k' => simp only [idx] at hrs; subst hrs; exact absurd rfl hrs_eq
        · by_cases hpr : idx p = idx r
          · by_cases hqs : idx q = idx s
            · exact mem_iso_same_pair hpq hpr hqs
            · by_cases h1 : p = r
              · subst h1
                exact mem_iso_share_one_same hpq hrs hqs
              · exact mem_iso_share_one_opp hpr h1 hpq (hpr ▸ hrs) hqs
          · by_cases hps : idx p = idx s
            · rw [wedge_swap (basisVec s) (basisVec r), symPair_neg_right]
              apply symOrbit_neg
              by_cases hqr : idx q = idx r
              · exact mem_iso_same_pair hpq hps hqr
              · by_cases h1 : p = s
                · subst h1
                  exact mem_iso_share_one_same hpq (Ne.symm hrs) hqr
                · exact mem_iso_share_one_opp hps h1 hpq (hps ▸ Ne.symm hrs) hqr
            · by_cases hqr : idx q = idx r
              · rw [wedge_swap (basisVec q) (basisVec p), symPair_neg_left]
                apply symOrbit_neg
                by_cases h1 : q = r
                · subst h1
                  exact mem_iso_share_one_same (Ne.symm hpq) hrs hps
                · exact mem_iso_share_one_opp hqr h1 (Ne.symm hpq) (hqr ▸ hrs) hps
              · by_cases hqs : idx q = idx s
                · rw [wedge_swap (basisVec q) (basisVec p), wedge_swap (basisVec s) (basisVec r),
                    symPair_neg_left, symPair_neg_right]
                  apply symOrbit_neg
                  apply symOrbit_neg
                  by_cases h1 : q = s
                  · subst h1
                    exact mem_iso_share_one_same (Ne.symm hpq) (Ne.symm hrs) hpr
                  · exact mem_iso_share_one_opp hqs h1 (Ne.symm hpq) (hqs ▸ Ne.symm hrs) hpr
                · exact mem_iso_disj hpq hpr hps hqr hqs hrs

private lemma vec_eq_sum_basis {n : ℕ} (x : V n) :
    x = ∑ p : Sum (Fin n) (Fin n), x p • basisVec p := by
  ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec_eq_single, Pi.single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hpq; simp [hpq.symm]
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma mem_wedge_all {n : ℕ} (x y z w : V n) :
    symPair (wedge x y) (wedge z w) ∈ SymOrbit n := by
  rw [vec_eq_sum_basis x, vec_eq_sum_basis y, vec_eq_sum_basis z, vec_eq_sum_basis w]
  simp_rw [wedge_sum_left, wedge_sum_right, wedge_smul_left, wedge_smul_right,
    symPair_sum_left, symPair_sum_right, symPair_smul_left, symPair_smul_right]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (mem_basis_all p q r s))))

private lemma mem_symPair_all {n : ℕ} (u v : Biv n) :
    symPair u v ∈ SymOrbit n := by
  have hu : u ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2 (M := V n))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  have hv : v ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2 (M := V n))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨f, rfl⟩
    rw [vec_eq_fin2 f]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨g, rfl⟩
      rw [vec_eq_fin2 g]
      exact mem_wedge_all (f 0) (f 1) (g 0) (g 1)
    · simp [symPair_zero_right]
    · intro x y _ _ hx hy
      rw [symPair_add_right]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [symPair_smul_right]
      exact Submodule.smul_mem _ c hx
  · simp [symPair_zero_left]
  · intro x y _ _ hx hy
    rw [symPair_add_left]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [symPair_smul_left]
    exact Submodule.smul_mem _ c hx

private lemma symOrbit_le_symFixed (n : ℕ) : SymOrbit n ≤ symFixed (Biv n) := by
  rw [SymOrbit, Submodule.span_le]
  rintro _ ⟨g, _, i, j, rfl⟩
  change (TensorProduct.comm ℝ (Biv n) (Biv n))
      (symPair (wedge (g (a i)) (g (b i))) (wedge (g (a j)) (g (b j)))) -
    symPair (wedge (g (a i)) (g (b i))) (wedge (g (a j)) (g (b j))) = 0
  simp only [symPair, map_add, TensorProduct.comm_tmul]
  abel

private lemma symFixed_le_symOrbit (n : ℕ) : symFixed (Biv n) ≤ SymOrbit n := by
  let symMap : Biv n ⊗[ℝ] Biv n →ₗ[ℝ] Biv n ⊗[ℝ] Biv n :=
    LinearMap.id + (TensorProduct.comm ℝ (Biv n) (Biv n)).toLinearMap
  have hsym : ∀ t : Biv n ⊗[ℝ] Biv n, symMap t ∈ SymOrbit n := by
    intro t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro u v
      change symPair u v ∈ SymOrbit n
      exact mem_symPair_all u v
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  intro t ht
  have hcomm : (TensorProduct.comm ℝ (Biv n) (Biv n)) t = t := by
    change (TensorProduct.comm ℝ (Biv n) (Biv n)) t - t = 0 at ht
    exact sub_eq_zero.mp ht
  have h2 : symMap t = (2 : ℝ) • t := by
    change t + (TensorProduct.comm ℝ (Biv n) (Biv n)) t = (2 : ℝ) • t
    rw [hcomm, two_smul]
  have hm := hsym t
  rw [h2] at hm
  exact mem_of_two_smul hm

end OMA.P_mo_458105

theorem OMA.solution : type_of% @OMA.S_mo_458105.main := by
  intro n
  exact le_antisymm (OMA.P_mo_458105.symOrbit_le_symFixed n)
    (OMA.P_mo_458105.symFixed_le_symOrbit n)
