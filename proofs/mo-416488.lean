import OMAStatements.S_mo_416488
import Mathlib.RingTheory.Nakayama

open OMA.S_mo_416488
open Polynomial LaurentPolynomial DirectSum

namespace OMA.P_mo_416488

lemma chart_not_finite (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R[X] R[T;T⁻¹] := by
  intro h
  let I : Ideal R[X] := Ideal.span {X}
  let N : Submodule R[X] R[T;T⁻¹] := ⊤
  have hle : N ≤ I • N := by
    intro x hx
    have hm : (X : R[X]) • (T (-1) * x : R[T;T⁻¹]) ∈ I • N :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (Submodule.mem_top)
    change (Polynomial.toLaurent X) * (T (-1) * x) ∈ I • N at hm
    simpa [← mul_assoc, ← T_add, T_zero] using hm
  obtain ⟨r, hr, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I N h.fg_top hle
  have hz := hkill (1 : R[T;T⁻¹]) Submodule.mem_top
  change (Polynomial.toLaurent r : R[T;T⁻¹]) * 1 = 0 at hz
  have hr0 : r = 0 := Polynomial.toLaurent_eq_zero.mp (by simpa using hz)
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hr
  have he := congrArg (Polynomial.evalRingHom (0 : R)) hp
  simpa [hr0] using he

lemma chart_end (R : Type*) [CommRing R]
    (φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹]) :
    ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c := by
  refine ⟨φ 1, ?_, ?_⟩
  · intro x
    apply LaurentPolynomial.reduce_to_polynomial_of_mul_T x
    · intro p
      have h := φ.map_smul p (1 : R[T;T⁻¹])
      change φ (Polynomial.toLaurent p * 1) = Polynomial.toLaurent p * φ 1 at h
      simpa using h
    · intro f hf
      apply (LaurentPolynomial.isUnit_T (R := R) 1).mul_right_cancel
      have h := φ.map_smul (X : R[X]) f
      change φ (Polynomial.toLaurent X * f) = Polynomial.toLaurent X * φ f at h
      rw [Polynomial.toLaurent_X, mul_comm (T 1) f, mul_comm (T 1) (φ f), hf] at h
      simpa [mul_right_comm f] using h.symm
  · intro c hc
    simpa using (hc 1).symm

lemma concentrated_sum (k : Type*) [Field k] (M : ℕ → Type*)
    [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
    (h : ∀ n : ℕ, 1 ≤ n → Subsingleton (M n)) :
    Nonempty ((⨁ n : ℕ, M n) ≃ₗ[k] M 0) := by
  refine ⟨LinearEquiv.ofLinearMap (component k ℕ M 0) (lof k ℕ M 0) ?_ ?_⟩
  · exact component_comp_lof_same k (M := M) 0
  · apply LinearMap.ext
    intro x
    apply ext_component k
    intro n
    cases n with
    | zero =>
      change component k ℕ M 0 (lof k ℕ M 0 (component k ℕ M 0 x)) = _
      exact component.lof_self k (M := M) 0 _
    | succ n =>
      letI := h (n + 1) (by omega)
      exact Subsingleton.elim _ _

end OMA.P_mo_416488

open OMA.P_mo_416488

theorem OMA.solution : type_of% @OMA.S_mo_416488.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨chart_not_finite R, chart_end R, ?_⟩
    intro c
    exact ⟨LinearMap.mulRight R[X] c, fun _ => rfl⟩
  · intro k _ H _ _ hfin hhigh hneg q
    letI := hfin q
    have he := concentrated_sum k (fun n : ℕ => H (-(n : ℤ)) q) (fun n hn => hneg n hn q)
    change Nonempty ((⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q) at he
    obtain ⟨e⟩ := he
    exact ⟨⟨e⟩, Module.Finite.equiv e.symm, fun hq =>
      letI := hhigh q hq
      e.injective.subsingleton⟩
  · intro k _ a b P _ _ hfin hs m
    letI := hfin
    have hzero (hout : ∀ i : Finset.Icc a b, (i : ℤ) + m ∉ Finset.Icc a b) :
        Subsingleton (BoundedComplexHom k a b P m) := by
      constructor
      intro f g
      funext i
      apply LinearMap.ext
      intro x
      letI := hs ((i : ℤ) + m) (hout i)
      exact Subsingleton.elim _ _
    refine ⟨by unfold BoundedComplexHom; infer_instance, ?_, ?_⟩
    · intro hm
      apply hzero
      intro i hi
      have h := Finset.mem_Icc.mp i.property
      have h' := Finset.mem_Icc.mp hi
      omega
    · intro hm
      apply hzero
      intro i hi
      have h := Finset.mem_Icc.mp i.property
      have h' := Finset.mem_Icc.mp hi
      omega
  · intro k _
    let H : ℤ → ℕ → Type _ := fun _ _ => PEmpty.{1} → k
    have hs (n : ℤ) (q : ℕ) : Subsingleton (H n q) :=
      ⟨fun f g => funext fun i => i.elim⟩
    have hd (q : ℕ) : Subsingleton (⨁ n : ℕ, H (-(n : ℤ)) q) := by
      constructor
      intro f g
      apply DFinsupp.ext
      intro n
      letI := hs (-(n : ℤ)) q
      exact Subsingleton.elim _ _
    refine ⟨H, fun _ _ => inferInstanceAs (AddCommGroup (PEmpty.{1} → k)),
      fun _ _ => inferInstanceAs (Module k (PEmpty.{1} → k)), ?_, fun q _ => hd q,
      chart_end k[X], chart_not_finite k[X]⟩
    intro q
    letI := hd q
    infer_instance
