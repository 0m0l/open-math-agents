import OMAStatements.S_mo_343255
import Mathlib

namespace OMA343255

noncomputable def phi (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def gf (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => (1 - phi x) * (1/3) + phi x * x k

lemma phi_bd (x : Fin 3 → ℝ) (hx : x ∈ stdSimplex ℝ (Fin 3)) : phi x ≤ 1 ∧ 0 ≤ phi x := by
  obtain ⟨h0, h1⟩ := hx
  simp only [Fin.sum_univ_three] at h1
  have a := h0 0; have b := h0 1; have c := h0 2
  unfold phi; simp only [Fin.sum_univ_three]
  constructor
  · nlinarith [mul_nonneg a b, mul_nonneg b c, mul_nonneg a c]
  · positivity

lemma gf_mem (x : Fin 3 → ℝ) (hx : x ∈ stdSimplex ℝ (Fin 3)) : gf x ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨p1, p0⟩ := phi_bd x hx
  refine ⟨fun k => ?_, ?_⟩
  · have := hx.1 k
    unfold gf; nlinarith
  · have h1 := hx.2
    simp only [Fin.sum_univ_three] at h1 ⊢
    unfold gf; linear_combination (phi x) * h1

lemma gf_of_one (x : Fin 3 → ℝ) (h : phi x = 1) : gf x = x := by
  funext k; simp [gf, h]

lemma phi_swap (x : Fin 3 → ℝ) (i j : Fin 3) : phi (x ∘ Equiv.swap i j) = phi x := by
  unfold phi
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => x k ^ 2)

noncomputable def G : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3) :=
  fun x => ⟨gf x.1, gf_mem x.1 x.2⟩

lemma gf_cont : Continuous gf := by
  apply continuous_pi; intro k
  unfold gf phi; fun_prop

end OMA343255

open OMA343255 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  apply h 3
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk (gf_cont.comp continuous_subtype_val) _
  · intro i x hx
    apply Subtype.ext
    show gf x.1 = x.1
    apply gf_of_one
    rw [hx]; unfold phi
    fin_cases i <;> simp [Fin.sum_univ_three]
  · intro hs
    have hm : (![1/2, 1/2, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> simp <;> norm_num
      · simp [Fin.sum_univ_three]; norm_num
    obtain ⟨x, hx⟩ := hs ⟨_, hm⟩
    have hx' : gf x.1 = ![1/2, 1/2, 0] := congrArg Subtype.val hx
    obtain ⟨p1, p0⟩ := phi_bd x.1 x.2
    have h2 := congrFun hx' 2
    have x2 := x.2.1 2
    simp [gf] at h2
    have hp : phi x.1 = 1 := by nlinarith
    rw [gf_of_one _ hp] at hx'
    rw [hx'] at hp
    simp [phi, Fin.sum_univ_three] at hp <;> norm_num at hp
  · intro i j x y _ hy
    show gf y.1 = gf x.1 ∘ Equiv.swap i j
    rw [hy]
    funext k
    simp [gf, phi_swap]
