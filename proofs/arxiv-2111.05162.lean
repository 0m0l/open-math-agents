import OMAStatements.S_arxiv_2111_05162
import Mathlib
open MvPolynomial
namespace OMA.S_arxiv_2111_05162
variable {ι R : Type} [CommRing R] [IsDomain R]

private lemma bounds {f : MvPolynomial ι R} (hm : ∀ d ∈ f.support, ∀ i, d i ≤ 1) (i : ι) : f.degreeOf i ≤ 1 := by
  exact degreeOf_le_iff.mpr (fun d hd => hm d hd i)

private lemma sep {a b : MvPolynomial ι R} (ha : a ≠ 0) (hb : b ≠ 0) (hm : ∀ d ∈ (a*b).support, ∀ i, d i ≤ 1) (i : ι) : a.degreeOf i = 0 ∨ b.degreeOf i = 0 := by
  have h := bounds hm i
  rw [degreeOf_mul_eq ha hb] at h
  omega

private lemma prodmem {a b : MvPolynomial ι R} (hs : ∀ i, a.degreeOf i = 0 ∨ b.degreeOf i = 0) {u v} (hu : u ∈ a.support) (hv : v ∈ b.support) : u+v ∈ (a*b).support := by
  classical
  rw [mem_support_iff, coeff_mul]
  rw [Finset.sum_eq_single (u,v)]
  · exact mul_ne_zero (mem_support_iff.mp hu) (mem_support_iff.mp hv)
  · rintro ⟨x,y⟩ hxy hne
    by_contra hn
    have hx := mem_support_iff.mpr (left_ne_zero_of_mul hn)
    have hy := mem_support_iff.mpr (right_ne_zero_of_mul hn)
    have he : x + y = u + v := by simpa using hxy
    change a.coeff x * b.coeff y ≠ 0 at hn
    change x ∈ a.support at hx
    change y ∈ b.support at hy
    apply hne
    apply Prod.ext <;> apply Finsupp.ext <;> intro i <;> dsimp only <;> have eqi := DFunLike.congr_fun he i <;> simp only [Finsupp.add_apply] at eqi <;> rcases hs i with hi|hi <;> first | have h1 := monomial_le_degreeOf i hx; have h2 := monomial_le_degreeOf i hu; omega | have h1 := monomial_le_degreeOf i hy; have h2 := monomial_le_degreeOf i hv; omega
  · simp

private lemma witness {a : MvPolynomial ι R} {i : ι} (h : a.degreeOf i ≠ 0) : ∃ u ∈ a.support, u i ≠ 0 := by
  by_contra! hh
  exact h (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun u hu => (hh u hu).le)))

private lemma constunit {a b : MvPolynomial ι R} (h : ∀ i, a.degreeOf i = 0) (hp : Ideal.span (Set.range fun d => (a*b).coeff d) = ⊤) : IsUnit a := by
  classical
  have he : a = C (a.coeff 0) := by
    ext u
    by_cases hu : u = 0
    · simp [hu]
    · rw [coeff_C, if_neg (Ne.symm hu)]
      by_contra hn
      apply hu
      ext i
      have hh := monomial_le_degreeOf i (mem_support_iff.mpr hn)
      simpa [h i] using hh
  have htop : Ideal.span ({a.coeff 0} : Set R) = ⊤ := by
    apply top_unique
    rw [← hp]
    apply Ideal.span_le.mpr
    rintro _ ⟨u,rfl⟩
    have hm : (a*b).coeff u = a.coeff 0 * b.coeff u := by
      rw [he]
      simp [coeff_C_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_, hm⟩
  exact he.symm ▸ (Ideal.span_singleton_eq_top.mp htop).map (C (σ := ι))
end OMA.S_arxiv_2111_05162
open OMA.S_arxiv_2111_05162

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  intro ι R _ _ _ f hm hv hc hp
  classical
  have ⟨i⟩ := hc.nonempty
  obtain ⟨d,hd,hdi⟩ := hv i
  constructor
  · intro hu
    have hz := (MvPolynomial.isUnit_iff.mp hu).2 d (by rintro rfl; simp at hdi)
    exact (mem_support_iff.mp hd) (isNilpotent_iff_eq_zero.mp hz)
  · intro a b hab
    subst f
    have hn : a*b ≠ 0 := by intro he; simp [he] at hd
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    have hs := sep ha hb hm
    by_cases hall : ∀ j, a.degreeOf j = 0
    · exact Or.inl (constunit hall hp)
    push_neg at hall
    obtain ⟨k,hk⟩ := hall
    have step : ∀ {x y}, (missingPairs (a*b)).Adj x y → a.degreeOf x ≠ 0 → a.degreeOf y ≠ 0 := by
      intro x y had hx hy
      obtain ⟨w,hw,hwy⟩ := hv y
      have hw' := monomial_le_degreeOf y hw
      rw [degreeOf_mul_eq ha hb, hy, zero_add] at hw'
      obtain ⟨v,hv',hvy⟩ := witness (show b.degreeOf y ≠ 0 by omega)
      obtain ⟨u,hu,hux⟩ := witness hx
      have hh := had.2 (u+v) (prodmem hs hu hv')
      simp only [Finsupp.add_apply] at hh
      omega
    right
    apply constunit (b := a) _ (by rwa [mul_comm])
    intro j
    apply (hs j).resolve_left
    obtain ⟨p⟩ := hc.preconnected k j
    induction p with
    | nil => exact hk
    | cons h p ih => exact ih (step h hk)
