import OMAStatements.S_mo_446963

open OMA.S_mo_446963

namespace OMA.P_mo_446963

lemma rel : d * x = x * d + 1 := by
  have hh : weylRel
    (FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0)
    (FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 + 1) := ⟨rfl, rfl⟩
  have h := RingQuot.mkAlgHom_rel ℂ (s := weylRel) hh
  simpa only [map_mul, map_add, map_one, x, d] using h

lemma shiftX (m : ℕ) : (x*d + (m : A1))*x = x*(x*d + ((m+1 : ℕ) : A1)) := by
  calc
    _ = x*(d*x) + (m : A1)*x := by noncomm_ring
    _ = x*(x*d+1) + x*(m : A1) := by rw [rel, (Nat.cast_commute m x).eq]
    _ = _ := by push_cast; noncomm_ring

lemma shiftD (m : ℕ) : (x*d + ((m+1 : ℕ) : A1))*d = d*(x*d + (m : A1)) := by
  symm
  calc
    _ = (d*x)*d + d*(m : A1) := by noncomm_ring
    _ = (x*d+1)*d + (m : A1)*d := by rw [rel, (Nat.cast_commute m d).eq]
    _ = _ := by push_cast; noncomm_ring

lemma powShift (n : ℕ) : x^(n+1)*d = (x*d - (n : A1))*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x*(x*d - (n : A1)) = (x*d - ((n+1 : ℕ) : A1))*x := by
      have hr : x*d = d*x - 1 := by rw [rel]; abel
      calc
        _ = x*(d*x-1) - x*(n : A1) := by rw [hr, mul_sub]
        _ = x*(d*x-1) - (n : A1)*x := by rw [(Nat.cast_commute n x).eq]
        _ = _ := by
          simp only [mul_sub, sub_mul, mul_assoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_one]
          abel
    calc
      _ = x*(x^(n+1)*d) := by rw [pow_succ' x (n+1), mul_assoc]
      _ = x*(x*d - (n : A1))*x^n := by rw [ih, mul_assoc]
      _ = _ := by rw [h, mul_assoc, ← pow_succ']

def rightMap (a : A1) : A1 →ₗ[A1] A1 where
  toFun b := b*a
  map_add' b c := add_mul b c a
  map_smul' b c := mul_assoc b c a

def quotientMap (s : Set A1) (T : Submodule A1 A1) (a : A1)
    (h : ∀ b ∈ s, b*a ∈ T) : (A1 ⧸ Submodule.span A1 s) →ₗ[A1] A1 ⧸ T :=
  (Submodule.span A1 s).liftQ (T.mkQ.comp (rightMap a)) (by
    apply Submodule.span_le.mpr
    intro b hb
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero T).mpr (h b hb)))

lemma quotientMap_apply (s : Set A1) (T : Submodule A1 A1) (a : A1)
    (h : ∀ b ∈ s, b*a ∈ T) (b : A1) :
    quotientMap s T a h (Submodule.Quotient.mk b) = Submodule.Quotient.mk (b*a) := rfl

lemma step (m : ℕ) (hm : 1 ≤ m) :
    Nonempty ((A1 ⧸ Submodule.span A1 {x^(m+1), x*d+((m+1 : ℕ) : A1)}) ≃ₗ[A1]
      (A1 ⧸ Submodule.span A1 {x^m, x*d+(m : A1)})) := by
  let s : Set A1 := {x^m, x*d+(m : A1)}
  let t : Set A1 := {x^(m+1), x*d+((m+1 : ℕ) : A1)}
  let S := Submodule.span A1 s
  let T := Submodule.span A1 t
  change Nonempty ((A1 ⧸ T) ≃ₗ[A1] (A1 ⧸ S))
  have sp : x^m ∈ S := Submodule.subset_span (by simp [s])
  have sr : x*d+(m : A1) ∈ S := Submodule.subset_span (by simp [s])
  have tp : x^(m+1) ∈ T := Submodule.subset_span (by simp [t])
  have tr : x*d+((m+1 : ℕ) : A1) ∈ T := Submodule.subset_span (by simp [t])
  have hf : ∀ b ∈ t, b*d ∈ S := by
    intro b hb
    simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · rw [powShift]
      exact S.smul_mem _ sp
    · rw [shiftD]
      exact S.smul_mem _ sr
  have hg : ∀ b ∈ s, b*x ∈ T := by
    intro b hb
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · rw [← pow_succ]
      exact tp
    · rw [shiftX]
      exact T.smul_mem _ tr
  let f : (A1 ⧸ T) →ₗ[A1] A1 ⧸ S := quotientMap t S d hf
  let g : (A1 ⧸ S) →ₗ[A1] A1 ⧸ T := quotientMap s T x hg
  have hu : IsUnit (m : A1) := by
    have h : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast (show m ≠ 0 by omega))
    simpa using h.map (algebraMap ℂ A1)
  have hfg (y : A1 ⧸ S) : f (g y) = -((m : A1) • y) := by
    obtain ⟨a, rfl⟩ := S.mkQ_surjective y
    rw [eq_neg_iff_add_eq_zero]
    change f (g (Submodule.Quotient.mk a)) + S.mkQ ((m : A1)*a) = 0
    simp only [f, g, quotientMap_apply]
    change S.mkQ (a*x*d) + S.mkQ ((m : A1)*a) = 0
    rw [← map_add]
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    have hh : a*x*d + (m : A1)*a = a*(x*d+(m : A1)) := by
      rw [mul_add, mul_assoc, (Nat.cast_commute m a).eq]
    rw [hh]
    exact S.smul_mem a sr
  have hgf (y : A1 ⧸ T) : g (f y) = -((m : A1) • y) := by
    obtain ⟨a, rfl⟩ := T.mkQ_surjective y
    rw [eq_neg_iff_add_eq_zero]
    change g (f (Submodule.Quotient.mk a)) + T.mkQ ((m : A1)*a) = 0
    simp only [f, g, quotientMap_apply]
    change T.mkQ (a*d*x) + T.mkQ ((m : A1)*a) = 0
    rw [← map_add]
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    have hh : a*d*x + (m : A1)*a = a*(x*d+((m+1 : ℕ) : A1)) := by
      rw [mul_assoc, rel]
      simp only [mul_add, (Nat.cast_commute m a).eq, Nat.cast_add, Nat.cast_one, mul_one]
      abel
    rw [hh]
    exact T.smul_mem a tr
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b hab
    apply hu.smul_left_cancel.mp
    have he : g (f a) = g (f b) := congrArg g hab
    rw [hgf, hgf] at he
    exact neg_injective he
  · intro y
    obtain ⟨z, hz⟩ := hu.smul_bijective.surjective (-y)
    change (m : A1) • z = -y at hz
    exact ⟨g z, by rw [hfg, hz, neg_neg]⟩

end OMA.P_mo_446963

open OMA.P_mo_446963

theorem OMA.solution : type_of% @OMA.S_mo_446963.main := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have h : Submodule.span A1 {x^1, x*d+(1 : A1)} = Submodule.span A1 {x} := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          intro a ha
          simp only [pow_one, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact Submodule.subset_span (by simp)
          · rw [← rel]
            exact (Submodule.span A1 {x}).smul_mem d (Submodule.subset_span (by simp))
        · apply Submodule.span_le.mpr
          intro a ha
          simp only [Set.mem_singleton_iff] at ha
          subst a
          exact Submodule.subset_span (by simp)
      change Nonempty ((A1 ⧸ Submodule.span A1 {x^(0+1), x*d+((0+1 : ℕ) : A1)}) ≃ₗ[A1] A1 ⧸ Submodule.span A1 {x})
      rw [Nat.zero_add, Nat.cast_one]
      exact ⟨Submodule.quotEquivOfEq _ _ h⟩
    · obtain ⟨e⟩ := step n (by omega)
      obtain ⟨f⟩ := ih (by omega)
      exact ⟨e.trans f⟩
