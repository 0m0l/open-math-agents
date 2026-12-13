import OMAStatements.S_arxiv_2111_05162
import Mathlib

namespace OMA.P_arxiv_2111_05162

open MvPolynomial

variable {ι R : Type} [CommRing R] [IsDomain R]

theorem deg_zero_of_unit {p : MvPolynomial ι R} (hp : IsUnit p) (i : ι) : degreeOf i p = 0 := by
  obtain ⟨u, rfl⟩ := hp
  have h1 : (u : MvPolynomial ι R) * ↑u⁻¹ = 1 := u.mul_inv
  have hu : (u : MvPolynomial ι R) ≠ 0 := u.ne_zero
  have hu' : ((u⁻¹ : (MvPolynomial ι R)ˣ) : MvPolynomial ι R) ≠ 0 := (u⁻¹).ne_zero
  have := degreeOf_mul_eq (n := i) hu hu'
  rw [h1] at this
  have h0 : degreeOf i (1 : MvPolynomial ι R) = 0 := by
    rw [← C_1, degreeOf_C]
  omega

theorem mem_of_deg_zero {p : MvPolynomial ι R} {i : ι} (h : degreeOf i p = 0) {m : ι →₀ ℕ}
    (hm : m ∈ p.support) : m i = 0 := by
  have := monomial_le_degreeOf i hm
  omega

theorem exists_of_deg_ne_zero {p : MvPolynomial ι R} {i : ι} (h : degreeOf i p ≠ 0) :
    ∃ m ∈ p.support, m i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have : degreeOf i p < 1 := (degreeOf_lt_iff one_pos).2 fun m hm => by
    have := hc m hm
    omega
  omega

theorem eq_C_of_deg_zero {p : MvPolynomial ι R} (h : ∀ i, degreeOf i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    have hmem : m ∈ p.support := mem_support_iff.2 hne
    apply hm
    ext i
    exact (mem_of_deg_zero (h i) hmem).symm

theorem unit_of_const {f h : MvPolynomial ι R} (c : R) (hf : f = C c * h)
    (hspan : Ideal.span (Set.range fun d => f.coeff d) = ⊤) : IsUnit (C c : MvPolynomial ι R) := by
  have hle : Ideal.span (Set.range fun d => f.coeff d) ≤ Ideal.span {c} := by
    rw [Ideal.span_le]
    rintro _ ⟨d, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    show c ∣ coeff d f
    rw [hf, coeff_C_mul]
    exact dvd_mul_right _ _
  rw [hspan, top_le_iff, Ideal.span_singleton_eq_top] at hle
  exact hle.map C

theorem coeff_prod {g h : MvPolynomial ι R}
    (hcomp : ∀ i, degreeOf i g = 0 ∨ degreeOf i h = 0) {a b : ι →₀ ℕ}
    (ha : a ∈ g.support) (hb : b ∈ h.support) :
    coeff (a + b) (g * h) = coeff a g * coeff b h := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨a', b'⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hprod
    have ha' : a' ∈ g.support := mem_support_iff.2 (left_ne_zero_of_mul hprod)
    have hb' : b' ∈ h.support := mem_support_iff.2 (right_ne_zero_of_mul hprod)
    have hae : a' = a := by
      ext i
      have hi := congrArg (fun m => m i) hab
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      rcases hcomp i with hP | hQ
      · rw [mem_of_deg_zero hP ha', mem_of_deg_zero hP ha]
      · have h1 := mem_of_deg_zero hQ hb'
        have h2 := mem_of_deg_zero hQ hb
        omega
    subst hae
    have hbe : b' = b := add_left_cancel hab
    subst hbe
    exact hne rfl
  · intro hn
    exact absurd (by rw [Finset.HasAntidiagonal.mem_antidiagonal]) hn

end OMA.P_arxiv_2111_05162

open MvPolynomial OMA.P_arxiv_2111_05162 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  intro ι R _ _ _ f hdeg hall hconn hspan
  classical
  haveI := hconn.nonempty
  obtain ⟨i0⟩ := hconn.nonempty
  have hf1 : ∀ i, degreeOf i f ≤ 1 := by
    intro i
    have : degreeOf i f < 2 := (degreeOf_lt_iff (by norm_num)).2 fun m hm => by
      have := hdeg m hm i
      omega
    omega
  have hfpos : ∀ i, 1 ≤ degreeOf i f := by
    intro i
    obtain ⟨d, hd, hdi⟩ := hall i
    have := monomial_le_degreeOf i hd
    omega
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := deg_zero_of_unit hu i0
    have := hfpos i0
    omega
  · have hg0 : g ≠ 0 := by
      rintro rfl
      have := hfpos i0
      rw [hgh, zero_mul, degreeOf_zero] at this
      omega
    have hh0 : h ≠ 0 := by
      rintro rfl
      have := hfpos i0
      rw [hgh, mul_zero, degreeOf_zero] at this
      omega
    have hsum : ∀ i, degreeOf i f = degreeOf i g + degreeOf i h := by
      intro i
      rw [hgh]
      exact degreeOf_mul_eq hg0 hh0
    by_cases hA : ∀ i, degreeOf i g = 0
    · left
      have hgc := eq_C_of_deg_zero hA
      refine hgc ▸ unit_of_const (h := h) (coeff 0 g) ?_ hspan
      rw [hgh]
      exact congrArg (· * h) hgc
    by_cases hB : ∀ i, degreeOf i h = 0
    · right
      have hhc := eq_C_of_deg_zero hB
      refine hhc ▸ unit_of_const (h := g) (coeff 0 h) ?_ hspan
      rw [hgh, mul_comm]
      exact congrArg (· * g) hhc
    exfalso
    push Not at hA hB
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ := hB
    have hPv : ¬ degreeOf v g ≠ 0 := by
      have := hsum v
      have := hf1 v
      omega
    obtain ⟨p⟩ := hconn.preconnected u v
    obtain ⟨d, -, hx, hy⟩ :=
      p.exists_boundary_dart {i | degreeOf i g ≠ 0} hu hPv
    set x := d.fst
    set y := d.snd
    have hadj := d.adj
    simp only [Set.mem_setOf_eq] at hx hy
    have hyh : degreeOf y h ≠ 0 := by
      have := hsum y
      have := hfpos y
      omega
    obtain ⟨a, ha, hax⟩ := exists_of_deg_ne_zero hx
    obtain ⟨b, hb, hby⟩ := exists_of_deg_ne_zero hyh
    have hcoeff : coeff (a + b) f = coeff a g * coeff b h := by
      rw [hgh]
      refine coeff_prod (fun i => ?_) ha hb
      by_cases hP : degreeOf i g = 0
      · exact Or.inl hP
      · right
        have := hsum i
        have := hf1 i
        omega
    have hmem : a + b ∈ f.support := by
      rw [mem_support_iff, hcoeff]
      exact mul_ne_zero (mem_support_iff.1 ha) (mem_support_iff.1 hb)
    rcases hadj.2 (a + b) hmem with h1 | h1
    · simp only [Finsupp.coe_add, Pi.add_apply] at h1
      have h1' : a x + b x = 0 := h1
      omega
    · simp only [Finsupp.coe_add, Pi.add_apply] at h1
      have h1' : a y + b y = 0 := h1
      omega
