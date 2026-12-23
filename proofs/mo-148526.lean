import OMAStatements.S_mo_148526
import Mathlib.Data.Nat.Find

open OMA.S_mo_148526

namespace OMA.P_mo_148526

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem stable_scalar [IsAlgClosed k] (A : Submodule k K) [FiniteDimensional k A]
    (hA : (1 : K) ∈ A) (x : K) (h : A.map (LinearMap.mulLeft k x) ≤ A) :
    x ∈ span k ({1} : Set K) := by
  letI : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro e
    rw [e, Submodule.mem_bot] at hA
    exact one_ne_zero hA)
  let f : End k A := (LinearMap.mulLeft k x).restrict fun y hy =>
    h (mem_map.mpr ⟨y, hy, rfl⟩)
  obtain ⟨r, hr⟩ := f.exists_eigenvalue
  obtain ⟨y, hy⟩ := hr.exists_hasEigenvector
  have eq : x * (y : K) = algebraMap k K r * (y : K) := by
    have eq' := congrArg (fun z : A => (z : K)) hy.apply_eq_smul
    change x * (y : K) = r • (y : K) at eq'
    rwa [Algebra.smul_def] at eq'
  have hy0 : (y : K) ≠ 0 := fun hz => hy.2 (Subtype.ext hz)
  exact mem_span_singleton.mpr ⟨r, by
    rw [Algebra.smul_def, mul_one]
    exact (mul_right_cancel₀ hy0 eq).symm⟩

theorem transform_le (A B C : Submodule k K) (h : A * B ≤ C) (x : K) :
    (A ⊔ A.map (LinearMap.mulLeft k x)) * (B ⊓ B.comap (LinearMap.mulLeft k x)) ≤ C := by
  rw [Submodule.sup_mul, sup_le_iff]
  refine ⟨Submodule.mul_le.mpr (fun a ha b hb => h (mul_mem_mul ha hb.1)), Submodule.mul_le.mpr ?_⟩
  intro y hy b hb
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
  have hb' : x * b ∈ B := hb.2
  have hm := h (mul_mem_mul ha hb')
  change (x * a) * b ∈ C
  change a * (x * b) ∈ C at hm
  rwa [mul_comm x a, mul_assoc]

theorem transform_dim (A : Submodule k K) [FiniteDimensional k A] (u : Kˣ) :
    finrank k ↥(A ⊔ A.map (LinearMap.mulLeft k (u : K))) +
        finrank k ↥(A ⊓ A.comap (LinearMap.mulLeft k (u : K))) =
      finrank k A + finrank k A := by
  let e := Units.mulLeftLinearEquiv k K u
  let f : K →ₗ[k] K := e.toLinearMap
  change finrank k ↥(A ⊔ A.map f) + finrank k ↥(A ⊓ A.comap f) = _
  have hmap : (A ⊓ A.comap f).map f = A.map f ⊓ A := by
    rw [Submodule.map_inf f e.injective, Submodule.map_comap_eq_of_surjective e.surjective]
  rw [← e.finrank_map_eq (A ⊓ A.comap f), hmap, inf_comm (A.map f) A,
    Submodule.finrank_sup_add_finrank_inf_eq, e.finrank_map_eq A]

set_option maxHeartbeats 2000000 in
theorem normalized_bound [IsAlgClosed k] (U T C : Submodule k K) [FiniteDimensional k C]
    (hU : (1 : K) ∈ U) (hT : (1 : K) ∈ T) (hUT : U * T ≤ C) :
    finrank k U + finrank k T ≤ finrank k C + 1 := by
  classical
  let d := fun X : Submodule k K => finrank k X
  let good := fun A B : Submodule k K => (1 : K) ∈ A ∧ (1 : K) ∈ B ∧ A * B ≤ C
  have gUT : good U T := ⟨hU, hT, hUT⟩
  have leC (A B : Submodule k K) (h : good A B) : A ≤ C ∧ B ≤ C :=
    ⟨fun a ha => by simpa using h.2.2 (mul_mem_mul ha h.2.1),
     fun b hb => by simpa using h.2.2 (mul_mem_mul h.1 hb)⟩
  have bound (A B : Submodule k K) (h : good A B) : d A + d B ≤ d C + d C :=
    Nat.add_le_add (finrank_mono (leC A B h).1) (finrank_mono (leC A B h).2)
  let P := fun n => ∃ A B, good A B ∧ d A + d B = n
  let m := Nat.findGreatest P (d C + d C)
  have hm : P m := Nat.findGreatest_spec (bound U T gUT) ⟨U, T, gUT, rfl⟩
  have maxSum (A B : Submodule k K) (h : good A B) : d A + d B ≤ m :=
    Nat.le_findGreatest (bound A B h) ⟨A, B, h, rfl⟩
  let Q := fun n => ∃ A B, good A B ∧ d A + d B = m ∧ d A = n
  let t := Nat.findGreatest Q (d C)
  have ht : Q t := by
    obtain ⟨A, B, h, hs⟩ := hm
    exact Nat.findGreatest_spec (finrank_mono (leC A B h).1) ⟨A, B, h, hs, rfl⟩
  obtain ⟨A, B, h, hs, ht⟩ := ht
  have maxFirst (A B : Submodule k K) (h : good A B) (hs : d A + d B = m) :
      d A ≤ t := Nat.le_findGreatest (finrank_mono (leC A B h).1) ⟨A, B, h, hs, rfl⟩
  letI : FiniteDimensional k A := Submodule.finiteDimensional_of_le (leC A B h).1
  letI : FiniteDimensional k B := Submodule.finiteDimensional_of_le (leC A B h).2
  have hline : A ⊓ B ≤ span k ({1} : Set K) := by
    intro x hx
    by_contra hn
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      exact hn (zero_mem _)
    obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
    let u := Units.mk0 x hx0
    let f := LinearMap.mulLeft k x
    let Ap := A ⊔ A.map f
    let Am := A ⊓ A.comap f
    let Bp := B ⊔ B.map f
    let Bm := B ⊓ B.comap f
    have g₁ : good Ap Bm :=
      ⟨(show A ≤ Ap from le_sup_left) h.1, ⟨h.2.1, by change x * 1 ∈ B; rw [mul_one]; exact hxB⟩, transform_le A B C h.2.2 x⟩
    have g₂ : good Am Bp :=
      ⟨⟨h.1, by change x * 1 ∈ A; rw [mul_one]; exact hxA⟩, (show B ≤ Bp from le_sup_left) h.2.1, by
        rw [mul_comm]
        exact transform_le B A C (by rw [mul_comm B A]; exact h.2.2) x⟩
    have da : d Ap + d Am = d A + d A := transform_dim A u
    have db : d Bp + d Bm = d B + d B := transform_dim B u
    have s₁ := maxSum Ap Bm g₁
    have s₂ := maxSum Am Bp g₂
    have eq₁ : d Ap + d Bm = m := by omega
    have ha : A < Ap := lt_of_le_of_ne le_sup_left (by
      intro he
      have hm' : A.map f ≤ Ap := le_sup_right
      rw [← he] at hm'
      exact hn (stable_scalar A h.1 x hm'))
    letI : FiniteDimensional k Ap := Submodule.finiteDimensional_of_le (leC Ap Bm g₁).1
    have ltA : d A < d Ap := finrank_lt_finrank_of_lt ha
    have leA := maxFirst Ap Bm g₁ eq₁
    omega
  have hd : d (A ⊓ B) ≤ 1 := by
    simpa [d, finrank_span_singleton (K := k) (one_ne_zero : (1 : K) ≠ 0)] using finrank_mono hline
  have hsup : d (A ⊔ B) ≤ d C := finrank_mono (sup_le (leC A B h).1 (leC A B h).2)
  have hab : d (A ⊔ B) + d (A ⊓ B) = d A + d B := finrank_sup_add_finrank_inf_eq A B
  have huv := maxSum U T gUT
  change d U + d T ≤ d C + 1
  omega

end OMA.P_mo_148526

theorem OMA.solution : type_of% @OMA.S_mo_148526.main := by
  classical
  intro k K _ _ _ _ V W _ _ hV hW
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let u := (Units.mk0 v hv0)⁻¹
  let e := Units.mulLeftLinearEquiv k K u
  let e₂ := Units.mulLeftLinearEquiv k K (u * u)
  let U := V.map e.toLinearMap
  let C := (V * V).map e₂.toLinearMap
  letI : FiniteDimensional k (V * V) := Submodule.finiteDimensional_of_le hW
  have h1 : (1 : K) ∈ U := Submodule.mem_map.mpr ⟨v, hv, inv_mul_cancel₀ hv0⟩
  have hprod : U * U ≤ C := Submodule.mul_le.mpr (by
    intro y hy z hz
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a * b, Submodule.mul_mem_mul ha hb, by
      change ((u : K) * (u : K)) * (a * b) = ((u : K) * a) * ((u : K) * b)
      ring⟩)
  letI : FiniteDimensional k C := Module.Finite.of_surjective _ (e₂.submoduleMap (V * V)).surjective
  have hb := OMA.P_mo_148526.normalized_bound U U C h1 h1 hprod
  change Module.finrank k (V.map e.toLinearMap) + Module.finrank k (V.map e.toLinearMap) ≤
    Module.finrank k ((V * V).map e₂.toLinearMap) + 1 at hb
  rw [e.finrank_map_eq, e₂.finrank_map_eq] at hb
  have hst := ((V * V).submoduleOf W).finrank_quotient_add_finrank
  have heq : Module.finrank k ((V * V).submoduleOf W) = Module.finrank k (V * V) :=
    (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  omega
