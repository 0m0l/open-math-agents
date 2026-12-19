import OMAStatements.S_dales_zelazko_conjecture
import Mathlib

/-!
# Reduction R1 of Dales–Żelazko conjecture (Semisimple + Finite-Codimension Radical Split)

Credit: @faddat

Splits the Dales–Żelazko conjecture into two structural halves via the Jacobson radical
`J = Ring.jacobson A`:
* `H1`: Semisimple case — every semisimple (`Ring.jacobson A = ⊥`) unital complex Banach algebra
  whose maximal left ideals are algebraically finitely generated is finite-dimensional.
* `H2`: Finite-codimension radical case — every unital complex Banach algebra whose semisimple
  quotient `A ⧸ Ring.jacobson A` is finite-dimensional and whose maximal left ideals are
  algebraically finitely generated is finite-dimensional.

Proof of `H1 → H2 → main`:
1. Every maximal left ideal of `A` is closed (`Ideal.IsMaximal.isClosed`), so `J = Ring.jacobson A`
   is a closed two-sided ideal of `A`.
2. Therefore `A ⧸ J` inherits a unital complex Banach algebra structure (`NormedRing`,
   `NormedAlgebra ℂ`, `CompleteSpace`) with `Ring.jacobson (A ⧸ J) = ⊥`.
3. Every maximal left ideal `M` of `A ⧸ J` pulls back to a maximal left ideal of `A`, hence is
   algebraically finitely generated in `A ⧸ J`.
4. Applying `H1` to `A ⧸ J` gives `Module.Finite ℂ (A ⧸ J)`, and then `H2` gives `Module.Finite ℂ A`.
-/

namespace OMA.R_dales_zelazko_conjecture_R1

open Topology Metric

/-- Semisimple Dales–Żelazko conjecture: every semisimple unital complex Banach algebra in which
every maximal left ideal is algebraically finitely generated is finite-dimensional over `ℂ`. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

/-- Finite-codimension radical Dales–Żelazko conjecture: every unital complex Banach algebra whose
semisimple quotient `A ⧸ Ring.jacobson A` is finite-dimensional over `ℂ` and whose maximal left
ideals are algebraically finitely generated is finite-dimensional over `ℂ`. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

lemma isClosed_ringJacobson (A : Type) [NormedRing A] [CompleteSpace A] :
    IsClosed (Ring.jacobson A : Set A) := by
  have hcoe : (Ring.jacobson A : Set A) = ⋂ M : {M : Ideal A // M.IsMaximal}, (M.1 : Set A) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Subtype.forall]
    change x ∈ sInf {M : Ideal A | IsCoatom M} ↔ _
    rw [Submodule.mem_sInf]
    exact ⟨fun hx M hM => hx M hM.out, fun hx M hM => hx M ⟨hM⟩⟩
  rw [hcoe]
  exact isClosed_iInter fun M => @Ideal.IsMaximal.isClosed A _ _ M.1 M.2

lemma quotient_fg_of_maximal {A : Type} [Ring A] (J : Ideal A) [J.IsTwoSided]
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (M : Ideal (A ⧸ J)) (hM : M.IsMaximal) : M.FG := by
  classical
  let q : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  let M' : Ideal A := M.comap q
  have hM' : M'.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨fun htop => hM.ne_top ?_, fun K hK => ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) ∈ M' := htop ▸ Submodule.mem_top
      simpa [M', q] using h1
    · have hle : M ≤ Ideal.map q K := by
        intro y hy
        obtain ⟨x, rfl⟩ := hsurj y
        exact Ideal.mem_map_of_mem q (hK.le hy)
      have hlt : M < Ideal.map q K := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        obtain ⟨x, hxK, hxM'⟩ := SetLike.exists_of_lt hK
        have hqx : q x ∈ M := heq ▸ Ideal.mem_map_of_mem q hxK
        exact hxM' hqx
      have htop : Ideal.map q K = ⊤ := hM.out.2 _ hlt
      rw [Ideal.eq_top_iff_one] at htop ⊢
      have hJle : J ≤ K := by
        intro z hz
        apply hK.le
        change q z ∈ M
        have : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
        rw [this]
        exact M.zero_mem
      have h1map : (1 : A ⧸ J) ∈ Ideal.map q K := htop
      rw [Ideal.map_eq_submodule_map] at h1map
      obtain ⟨x, hxK, hqx⟩ := Submodule.mem_map.mp h1map
      have hqx' : Ideal.Quotient.mk J x = 1 := hqx
      have hsub : 1 - x ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hqx', sub_self]
      have hsubK : 1 - x ∈ K := hJle hsub
      simpa using K.add_mem hsubK hxK
  obtain ⟨S, hS⟩ := hDZ M' hM'
  refine ⟨S.image q, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨x, hxS, rfl⟩ := hy
    have hxM' : x ∈ M' := hS ▸ Ideal.subset_span hxS
    exact hxM'
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    have hxM' : x ∈ Ideal.span (S : Set A) := hS.symm ▸ hy
    rw [Ideal.mem_span] at hxM' ⊢
    intro P hP
    have hcomap : (S : Set A) ⊆ (P.comap q : Set A) := by
      intro s hs
      exact hP (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hs))
    exact hxM' (P.comap q) hcomap

theorem main : H1 → H2 → type_of% @OMA.S_dales_zelazko_conjecture.main := by
  intro h1 h2 A _ _ _ hDZ
  let J : Ideal A := Ring.jacobson A
  have hJ_closed : IsClosed (J : Set A) := isClosed_ringJacobson A
  let _ : SeminormedAddCommGroup (A ⧸ J) := Submodule.Quotient.seminormedAddCommGroup J
  let _ : NormedAddCommGroup (A ⧸ J) := Submodule.Quotient.normedAddCommGroup J
  let _ : NormedRing (A ⧸ J) :=
    { (inferInstance : Ring (A ⧸ J)), (inferInstance : NormedAddCommGroup (A ⧸ J)) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := fun x y => le_of_forall_pos_le_add fun ε hε => by
        have hcont := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
          (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
        simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
        rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
        obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
        obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
        simp only [dist, abs_sub_lt_iff] at h
        specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J a]⟩
          ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J b]⟩
        calc
          ‖Submodule.Quotient.mk (p := J) a * Submodule.Quotient.mk (p := J) b‖
              = ‖Submodule.Quotient.mk (p := J) (a * b)‖ := rfl
          _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le J (a * b)
          _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
          _ ≤ ‖Submodule.Quotient.mk (p := J) a‖ * ‖Submodule.Quotient.mk (p := J) b‖ + ε :=
              (sub_lt_iff_lt_add'.mp h.1).le }
  let _ : NormedAlgebra ℂ (A ⧸ J) :=
    { Submodule.Quotient.normedSpace J ℂ, Ideal.Quotient.algebra ℂ with }
  have hfin_quot : Module.Finite ℂ (A ⧸ J) :=
    h1 (A ⧸ J) (Ring.jacobson_quotient_jacobson A) (quotient_fg_of_maximal J hDZ)
  exact h2 A hfin_quot hDZ

end OMA.R_dales_zelazko_conjecture_R1
