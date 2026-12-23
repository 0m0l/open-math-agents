import OMAStatements.S_mo_402224

open OMA.S_mo_402224

namespace OMA402224Counterexample

abbrev Plane := ℚ × ℚ

def vector : Fin 6 → Plane :=
  ![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]

def roots : Fin 6 ↪ Plane where
  toFun := vector
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

def form : Plane →ₗ[ℚ] Plane →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y => 2 * (x.1 * y.1 + x.2 * y.2) - (x.1 * y.2 + x.2 * y.1))
    (by intros; simp <;> ring)
    (by intros; simp [smul_eq_mul] <;> ring)
    (by intros; simp <;> ring)
    (by intros; simp [smul_eq_mul] <;> ring)

lemma form_perfect : form.IsPerfPair := by
  have hinj : Function.Injective form := by
    intro x y h
    have h₀ := congrArg (fun f : Plane →ₗ[ℚ] ℚ => f (1, 0)) h
    have h₁ := congrArg (fun f : Plane →ₗ[ℚ] ℚ => f (0, 1)) h
    simp only [form, LinearMap.mk₂_apply, mul_one, mul_zero, add_zero, zero_add] at h₀ h₁
    exact Prod.ext (by linarith) (by linarith)
  have hflip : form.flip = form := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change form y x = form x y
    simp only [form, LinearMap.mk₂_apply]
    ring
  exact LinearMap.IsPerfPair.of_injective (p := form) hinj (by
    simpa only [hflip] using hinj)

def reflectionTable (i : Fin 6) : Fin 6 → Fin 6 :=
  match i.val % 3 with
  | 0 => ![3, 2, 1, 0, 5, 4]
  | 1 => ![2, 4, 0, 5, 1, 3]
  | _ => ![4, 3, 5, 1, 0, 2]

def reflect (i : Fin 6) : Equiv.Perm (Fin 6) where
  toFun := reflectionTable i
  invFun := reflectionTable i
  left_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> decide +kernel
  right_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 4000000 in
def a2 : RootPairing (Fin 6) ℚ Plane Plane where
  toLinearMap := form
  isPerfPair_toLinearMap := form_perfect
  root := roots
  coroot := roots
  root_coroot_two i := by
    change form (vector i) (vector i) = 2
    fin_cases i <;> decide +kernel
  reflectionPerm := reflect
  reflectionPerm_root i j := by
    change vector j - form (vector j) (vector i) • vector i = vector (reflect i j)
    fin_cases i <;> fin_cases j <;> decide +kernel
  reflectionPerm_coroot i j := by
    change vector j - form (vector i) (vector j) • vector i = vector (reflect i j)
    fin_cases i <;> fin_cases j <;> decide +kernel

lemma vector_span : Submodule.span ℚ (Set.range vector) = ⊤ := by
  apply top_unique
  intro x _
  have h₀ : vector 0 ∈ Submodule.span ℚ (Set.range vector) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h₁ : vector 1 ∈ Submodule.span ℚ (Set.range vector) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hx : x.1 • vector 0 + x.2 • vector 1 = x := by
    change x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) = x
    exact Prod.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul])
  rw [← hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)

instance : a2.IsRootSystem where
  span_root_eq_top := vector_span
  span_coroot_eq_top := vector_span

set_option maxHeartbeats 4000000 in
instance : a2.IsReduced := by
  apply (RootPairing.isReduced_iff a2).2
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | left
      decide +kernel
    | right
      decide +kernel
    | exfalso
      apply h
      apply (RootPairing.linearIndependent_iff_coxeterWeight_ne_four a2).2
      decide +kernel

set_option maxHeartbeats 4000000 in
instance : a2.IsCrystallographic where
  exists_value i j := by
    refine ⟨(a2.pairing i j).num, ?_⟩
    fin_cases i <;> fin_cases j <;> decide +kernel

lemma simple_independent :
    LinearIndepOn ℚ vector (↑({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [Finset.coe_pair]
  apply (LinearIndepOn.pair_iff (R := ℚ) vector (by decide : (0 : Fin 6) ≠ 1)).2
  intro c d h
  change c • ((1, 0) : Plane) + d • ((0, 1) : Plane) = 0 at h
  constructor
  · simpa [smul_eq_mul] using congrArg (fun x : Plane => x.1) h
  · simpa [smul_eq_mul] using congrArg (fun x : Plane => x.2) h

lemma vector_mem_or_neg_mem (i : Fin 6) :
    vector i ∈ AddSubmonoid.closure (vector '' (↑({0, 1} : Finset (Fin 6)) : Set (Fin 6))) ∨
    -vector i ∈ AddSubmonoid.closure (vector '' (↑({0, 1} : Finset (Fin 6)) : Set (Fin 6))) := by
  let C := AddSubmonoid.closure (vector '' (↑({0, 1} : Finset (Fin 6)) : Set (Fin 6)))
  have h₀ : vector 0 ∈ C := AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
  have h₁ : vector 1 ∈ C := AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩
  have h₂ : vector 2 ∈ C := by
    have hadd : vector 0 + vector 1 = vector 2 := by decide +kernel
    rw [← hadd]
    exact C.add_mem h₀ h₁
  change vector i ∈ C ∨ -vector i ∈ C
  fin_cases i
  · exact Or.inl h₀
  · exact Or.inl h₁
  · exact Or.inl h₂
  · right
    change -vector 3 ∈ C
    have hneg : -vector 3 = vector 0 := by decide +kernel
    rw [hneg]
    exact h₀
  · right
    change -vector 4 ∈ C
    have hneg : -vector 4 = vector 1 := by decide +kernel
    rw [hneg]
    exact h₁
  · right
    change -vector 5 ∈ C
    have hneg : -vector 5 = vector 2 := by decide +kernel
    rw [hneg]
    exact h₂

def simpleBase : a2.Base where
  support := {0, 1}
  linearIndepOn_root := simple_independent
  linearIndepOn_coroot := simple_independent
  root_mem_or_neg_mem := vector_mem_or_neg_mem
  coroot_mem_or_neg_mem := vector_mem_or_neg_mem

def oppositeIndex : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]

def opposite : Equiv.Perm (Fin 6) where
  toFun := oppositeIndex
  invFun := oppositeIndex
  left_inv := by
    intro i
    fin_cases i <;> decide +kernel
  right_inv := by
    intro i
    fin_cases i <;> decide +kernel

def negate : Plane ≃ₗ[ℚ] Plane where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := by abel
  map_smul' c x := by
    change -(c • x) = c • (-x)
    exact (smul_neg c x).symm

lemma coxeter_comm {I : Type*} [Subsingleton I] (M : CoxeterMatrix I)
    (x y : M.Group) : Commute x y := by
  let cs := M.toCoxeterSystem
  refine cs.simple_induction (p := fun z => Commute z y) x ?_ (Commute.one_left y) ?_
  · intro i
    refine cs.simple_induction (p := fun z => Commute (cs.simple i) z) y ?_
      (Commute.one_right _) ?_
    · intro j
      obtain rfl : j = i := Subsingleton.elim _ _
      exact Commute.refl _
    · intro u v hu hv
      exact hu.mul_right hv
  · intro u v hu hv
    exact hu.mul_left hv

end OMA402224Counterexample

open OMA402224Counterexample

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  intro h
  let τ : a2.Aut := RootPairing.Equiv.mk' a2 a2 negate opposite (by
    intro i
    change -vector i = vector (opposite i)
    fin_cases i <;> decide +kernel)
  have hτindex : τ.indexEquiv = opposite := rfl
  have hτsq : τ ^ 2 = 1 := by
    apply RootPairing.Equiv.weightHom_injective a2
    rw [pow_two, map_mul, map_one]
    apply LinearEquiv.ext
    intro x
    change -(-x) = x
    exact neg_neg x
  let w : a2.weylGroup := RootPairing.weylGroup.ofIdx a2 2
  let σ : Equiv.Perm (Fin 6) := (w.val * τ).indexEquiv
  have hσ₀ : σ 0 = 1 := by
    change reflect 2 (opposite 0) = 1
    decide +kernel
  have hσ₁ : σ 1 = 0 := by
    change reflect 2 (opposite 1) = 0
    decide +kernel
  have hsupport : simpleBase.support.map σ.toEmbedding = simpleBase.support := by
    change ({0, 1} : Finset (Fin 6)).map σ.toEmbedding = {0, 1}
    rw [Finset.map_insert, Finset.map_singleton]
    change ({σ 0, σ 1} : Finset (Fin 6)) = {0, 1}
    rw [hσ₀, hσ₁, Finset.pair_comm]
  obtain ⟨e⟩ := h (Fin 6) Plane Plane a2 simpleBase τ hτsq w hsupport
  have horbit (J : Orbit a2 simpleBase σ) : J.val = ({0, 1} : Finset (Fin 6)) := by
    obtain ⟨i, hi⟩ := J.property
    change ({i.val, σ i.val} : Finset (Fin 6)) = J.val at hi
    have hm : i.val ∈ ({0, 1} : Finset (Fin 6)) := i.property
    have hv : i.val = 0 ∨ i.val = 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rw [← hi]
    rcases hv with hv | hv
    · rw [hv, hσ₀]
    · rw [hv, hσ₁, Finset.pair_comm]
  letI : Subsingleton (Orbit a2 simpleBase σ) :=
    ⟨fun i j => Subtype.ext ((horbit i).trans (horbit j).symm)⟩
  have hfixed (i : Fin 6) : reflect i ∈ fixedWeylGroup a2 τ := by
    change reflect i ∈ a2.weylGroupToPerm.range ∧
      reflect i ∈ Subgroup.centralizer {τ.indexEquiv}
    constructor
    · rw [RootPairing.range_weylGroupToPerm]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    · rw [Subgroup.mem_centralizer_singleton_iff, hτindex]
      change reflect i * opposite = opposite * reflect i
      apply Equiv.ext
      intro j
      change reflect i (opposite j) = opposite (reflect i j)
      fin_cases i <;> fin_cases j <;> decide +kernel
  let x : fixedWeylGroup a2 τ := ⟨reflect 0, hfixed 0⟩
  let y : fixedWeylGroup a2 τ := ⟨reflect 1, hfixed 1⟩
  have hc : e x * e y = e y * e x :=
    (coxeter_comm (foldedMatrix a2 simpleBase σ) (e x) (e y)).eq
  have hxy : x * y = y * x := e.injective (by simpa only [map_mul] using hc)
  have hzero := congrArg (fun g : fixedWeylGroup a2 τ => g.val (0 : Fin 6)) hxy
  change reflect 0 (reflect 1 0) = reflect 1 (reflect 0 0) at hzero
  have hne : reflect 0 (reflect 1 0) ≠ reflect 1 (reflect 0 0) := by
    decide +kernel
  exact hne hzero
