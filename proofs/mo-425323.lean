import OMAStatements.S_mo_425323

open OMA.S_mo_425323

namespace OMA.P_mo_425323

open MvPolynomial

theorem even_of_mem {f : Ambient} (hf : f ∈ segreRing) :
    ∀ m ∈ f.support, Even (m.sum fun _ e => e) := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ij, rfl⟩ := hx
    intro m hm
    simp only [segreMonomial, X, monomial_mul, one_mul] at hm
    rw [support_monomial, if_neg one_ne_zero] at hm
    rw [Finset.mem_singleton.mp hm, Finsupp.sum_add_index' (by simp) (by simp)]
    simp
  | algebraMap r =>
    intro m hm
    rw [mem_support_iff, algebraMap_eq, coeff_C] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    exacts [hx m h, hy m h]
  | mul x y _ _ hx hy =>
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul x y hm)
    rw [Finsupp.sum_add_index' (by simp) (by simp)]
    exact (hx a ha).add (hy b hb)

theorem even_totalDegree {f : Ambient} (hf : f ∈ segreRing) : Even f.totalDegree := by
  rcases f.support.eq_empty_or_nonempty with h | h
  · simp [totalDegree, h]
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ h (fun s => s.sum fun _ e => e)
    rw [totalDegree, he]
    exact even_of_mem hf m hm

theorem isUnit_of_deg0 (p : segreRing) (hp0 : (p : Ambient) ≠ 0)
    (h : (p : Ambient).totalDegree = 0) : IsUnit p := by
  have hp := totalDegree_eq_zero_iff_eq_C.mp h
  set c := coeff 0 (p : Ambient) with hcdef
  have hc : c ≠ 0 := by
    intro hc
    apply hp0
    rw [hp, hc, C_0]
  refine IsUnit.of_mul_eq_one (a := p) ⟨algebraMap ℂ Ambient c⁻¹, Subalgebra.algebraMap_mem _ c⁻¹⟩ ?_
  apply Subtype.ext
  change (p : Ambient) * algebraMap ℂ Ambient c⁻¹ = 1
  rw [hp, algebraMap_eq, ← C_mul, mul_inv_cancel₀ hc, C_1]

theorem seg_ne_zero (ij : Bool × Bool) : segreMonomial ij ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (X_ne_zero _)

theorem seg_deg (ij : Bool × Bool) : (segreMonomial ij).totalDegree = 2 := by
  rw [segreMonomial, totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _),
    totalDegree_X, totalDegree_X]

end OMA.P_mo_425323

open OMA.P_mo_425323 in
theorem OMA.solution : type_of% @OMA.S_mo_425323.main := by
  intro hU
  let A : segreRing := ⟨segreMonomial (false, false), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  let B : segreRing := ⟨segreMonomial (false, true), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  let Cc : segreRing := ⟨segreMonomial (true, false), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  let D : segreRing := ⟨segreMonomial (true, true), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hirr : Irreducible A := by
    constructor
    · intro hu
      have h1 := hu.map segreRing.val
      have h2 := h1.map (MvPolynomial.eval (fun _ : Bool ⊕ Bool => (0 : ℂ)))
      simp [A, segreMonomial] at h2
    · intro p q hpq
      have h1 : segreMonomial (false, false) = (p : Ambient) * (q : Ambient) :=
        congrArg Subtype.val hpq
      have hp0 : (p : Ambient) ≠ 0 := by
        intro h; rw [h, zero_mul] at h1; exact seg_ne_zero _ h1
      have hq0 : (q : Ambient) ≠ 0 := by
        intro h; rw [h, mul_zero] at h1; exact seg_ne_zero _ h1
      have hdeg := congrArg MvPolynomial.totalDegree h1
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0, seg_deg] at hdeg
      obtain ⟨k, hk⟩ := even_totalDegree p.2
      obtain ⟨l, hl⟩ := even_totalDegree q.2
      rcases Nat.eq_zero_or_pos (p : Ambient).totalDegree with h | h
      · exact Or.inl (isUnit_of_deg0 p hp0 h)
      · exact Or.inr (isUnit_of_deg0 q hq0 (by omega))
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : A ∣ B * Cc := ⟨D, Subtype.ext (by simp [A, B, Cc, D, segreMonomial]; ring)⟩
  rcases hprime.dvd_or_dvd hdvd with ⟨r, hr⟩ | ⟨r, hr⟩
  · have := congrArg (fun z : segreRing => MvPolynomial.eval
      (fun i : Bool ⊕ Bool => if i = Sum.inr false then (0 : ℂ) else 1) (z : Ambient)) hr
    simp [A, B, segreMonomial] at this
  · have := congrArg (fun z : segreRing => MvPolynomial.eval
      (fun i : Bool ⊕ Bool => if i = Sum.inl false then (0 : ℂ) else 1) (z : Ambient)) hr
    simp [A, Cc, segreMonomial] at this
