import OMAStatements.S_mo_213162
import Mathlib

theorem OMA.mo213162_prod_dvd {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (x : Fin n → R)
    (s : Finset (Fin n)) (hp : ∀ i ∈ s, Prime (x i))
    (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ x i ∣ x j) (r : R) (hr : ∀ i ∈ s, x i ∣ r) :
    ∏ i ∈ s, x i ∣ r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    obtain ⟨v, hv⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi k hk hik => hnd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk) hik)
      r (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    have hpj := hp j (Finset.mem_insert_self j s)
    have h1 : x j ∣ (∏ i ∈ s, x i) * v := hv ▸ hr j (Finset.mem_insert_self j s)
    rcases hpj.dvd_or_dvd h1 with h2 | h2
    · exfalso
      obtain ⟨i, hi, hji⟩ := (hpj.dvd_finsetProd_iff _).1 h2
      exact hnd j (Finset.mem_insert_self j s) i (Finset.mem_insert_of_mem hi)
        (fun hji' => hj (hji' ▸ hi)) hji
    · obtain ⟨w, rfl⟩ := h2
      exact ⟨w, by rw [hv]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_213162.main := by
  intro R _ _ n p h x hx hnd W e Q T
  classical
  have he0 : ∀ w, e w ≠ 0 := fun w =>
    Finset.prod_ne_zero_iff.mpr (fun i hi => (hx i (Finset.mem_sdiff.1 hi).1).ne_zero)
  have hle : ∀ (i : {i // i ∈ h}) (w : {w : W // i.val ∉ w.val}),
      Ideal.span {e w.val} ≤ Ideal.span {x i.val} := by
    intro i w
    rw [Ideal.span_singleton_le_span_singleton]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.2 ⟨i.2, w.2⟩)
  let a : (W → R) →ₗ[R] (W → R) :=
    { toFun := fun u w => e w * u w
      map_add' := by intro u v; funext w; simp [mul_add]
      map_smul' := by intro r u; funext w; simp; ring }
  let b : (W → R) →ₗ[R] Q := LinearMap.pi fun w =>
    (Submodule.mkQ (Ideal.span {e w})).comp (LinearMap.proj w)
  let c : Q →ₗ[R] T := LinearMap.pi fun i => LinearMap.pi fun w =>
    (Submodule.factor (hle i w)).comp (LinearMap.proj (R := R) (φ := fun w : W => R ⧸ Ideal.span {e w}) w.val)
  refine ⟨a, b, c, fun u w => rfl, fun u w => rfl, fun u i w => rfl, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    funext w
    exact mul_left_cancel₀ (he0 w) (congrFun huv w)
  · intro y
    constructor
    · intro hy
      have hd : ∀ w, e w ∣ y w := fun w => by
        have := congrFun hy w
        exact Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp this)
      choose v hv using hd
      exact ⟨v, funext fun w => (hv w).symm⟩
    · rintro ⟨v, rfl⟩
      funext w
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  · intro q
    choose r hr using fun w => Submodule.Quotient.mk_surjective (Ideal.span {e w}) (q w)
    exact ⟨r, funext fun w => hr w⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    funext w
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (q w)
    rw [← hr]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Ideal.mem_span_singleton]
    apply OMA.mo213162_prod_dvd x (h \ w.val) (fun i hi => hx i (Finset.mem_sdiff.1 hi).1)
      (fun i hi j hj hij => hnd i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1 hij)
    intro i hi
    have := congrFun (congrFun hq ⟨i, (Finset.mem_sdiff.1 hi).1⟩) ⟨w, (Finset.mem_sdiff.1 hi).2⟩
    have h2 : c q ⟨i, (Finset.mem_sdiff.1 hi).1⟩ ⟨w, (Finset.mem_sdiff.1 hi).2⟩ =
        Submodule.Quotient.mk r := by
      show Submodule.factor (hle ⟨i, (Finset.mem_sdiff.1 hi).1⟩ ⟨w, (Finset.mem_sdiff.1 hi).2⟩) (q w) = _
      rw [← hr]
      rfl
    rw [h2] at this
    exact Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp this)
