import OMAStatements.S_mo_423808

open OMA.S_mo_423808
open MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_423808

abbrev P (n : ℕ) := MvPolynomial (Fin (n+1)) Complex

lemma comp_mul {n d e : ℕ} {g : P n} (hg : g.IsHomogeneous e) (r : P n) :
    homogeneousComponent d (r * g) =
      if e ≤ d then homogeneousComponent (d-e) r * g else 0 := by
  classical
  induction r using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial a rfl).mul hg),
      homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs <;> simp_all <;> omega
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, map_add]
    split_ifs <;> simp [add_mul]

lemma hom_mem_pow {n d : ℕ} {f : P n} (hf : f.IsHomogeneous d) :
    f ∈ (Ideal.span (Set.range (X : Fin (n+1) → P n))) ^ d := by
  apply (Ideal.mem_span_pow_iff_exists_isHomogeneous X f).2
  exact ⟨map C f, hf.map C, by rw [eval_map, eval₂_eta]⟩

lemma bounded (n : ℕ) (J : Ideal (P n)) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ p : P n, p.IsHomogeneous d →
      (∀ i : Fin (n+1), ∃ a : ℕ, X i ^ a * p ∈ J) → p ∈ J := by
  classical
  let S : Set (P n) := {p | (∃ d, p.IsHomogeneous d) ∧
    ∀ i : Fin (n+1), ∃ a : ℕ, X i ^ a * p ∈ J}
  let M : Ideal (P n) := Ideal.span (Set.range X)
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  have hgen (g : t) : ∃ e a : ℕ, g.val.IsHomogeneous e ∧
      M ^ a ≤ (J : Submodule (P n) (P n)).colon {g.val} := by
    obtain ⟨⟨e, he⟩, ha⟩ := ht g.property
    have hle : M ≤ ((J : Submodule (P n) (P n)).colon {g.val}).radical := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := ha i
      exact ⟨a, Submodule.mem_colon_singleton.mpr ha⟩
    obtain ⟨a, ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle M.fg_of_isNoetherianRing
    exact ⟨e, a, he, ha⟩
  choose e a hhom ha using hgen
  refine ⟨∑ g : t, (e g + a g), ?_⟩
  intro d hd p hp hloc
  have hmem : p ∈ Submodule.span (P n) (↑t : Set (P n)) := by
    rw [← he]
    exact Submodule.subset_span ⟨⟨d, hp⟩, hloc⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_finset'.mp hmem
  rw [← homogeneousComponent_eq_self hp, ← hr, map_sum]
  apply J.sum_mem
  intro g _
  have hb : e g + a g ≤ d := le_trans
    (Finset.single_le_sum (f := fun g : t => e g + a g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)) hd
  rw [show r g • g.val = r g * g.val from rfl, comp_mul (hhom g), if_pos (by omega)]
  apply Submodule.mem_colon_singleton.mp
  apply ha g
  apply Ideal.pow_le_pow_right (by omega : a g ≤ d - e g)
  exact hom_mem_pow (homogeneousComponent_isHomogeneous _ _)

end OMA.P_mo_423808

open OMA.P_mo_423808 in
theorem OMA.solution : type_of% @OMA.S_mo_423808.main := by
  classical
  intro n I hI hprime C hC
  obtain ⟨v, hv⟩ := hC
  have hnz : v ≠ 0 := hv.2
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hnz (funext h)
  have hjI : X j ∉ I := by
    intro h
    exact hj (by simpa using (mem_zeroLocus_iff.mp hv.1) _ h)
  let J := Ideal.span ({X j} : Set (P n)) ⊔ I
  obtain ⟨N, hN⟩ := bounded n J
  refine ⟨N, ?_⟩
  intro k hk hNk s hs
  choose m p hp hs using hs
  let a (i : Fin (n+1)) := m i + 1
  let q (i : Fin (n+1)) := X i * p i
  have hq (i : Fin (n+1)) : (q i).IsHomogeneous (k + a i) := by
    convert (isHomogeneous_X Complex i).mul (hp i) using 1 <;> dsimp [a] <;> omega
  have he (w : ↥C) (i : Fin (n+1)) :
      eval w.val (q i) = s w * w.val i ^ a i := by
    by_cases h : w.val i = 0
    · simp [q, a, h, pow_succ]
    · simp only [q, a, map_mul, eval_X, pow_succ]
      rw [← hs i w h]
      ring
  have hrel (i : Fin (n+1)) : X i ^ a i * q j - X j ^ a j * q i ∈ I := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Complex) I, mem_vanishingIdeal_iff]
    intro w hw
    by_cases h : w = 0
    · subst w
      simp [a, pow_succ]
    · let u : ↥C := ⟨w, hw, h⟩
      change eval u.val (X i ^ a i * q j - X j ^ a j * q i) = 0
      simp only [map_sub, map_mul, map_pow, eval_X, he]
      ring
  have red (b : ℕ) : ∀ f : P n, f.IsHomogeneous (k+b) →
      (∀ i, X i ^ a i * f - X j ^ b * q i ∈ I) →
      ∃ z : P n, z.IsHomogeneous k ∧ ∀ w : ↥C, eval w.val z = s w := by
    induction b with
    | zero =>
      intro f hf hrel
      refine ⟨f, by simpa using hf, ?_⟩
      intro w
      obtain ⟨i, hi⟩ : ∃ i, w.val i ≠ 0 := by
        by_contra! h
        exact w.property.2 (funext h)
      have hz := mem_zeroLocus_iff.mp w.property.1 _ (hrel i)
      change eval w.val (X i ^ a i * f - X j ^ 0 * q i) = 0 at hz
      simp only [map_sub, map_mul, map_pow, eval_X, pow_zero, one_mul, he] at hz
      apply mul_left_cancel₀ (pow_ne_zero (a i) hi)
      rw [mul_comm _ (s w)]
      exact sub_eq_zero.mp hz
    | succ b ih =>
      intro f hf hrel
      have hloc (i : Fin (n+1)) : ∃ l : ℕ, X i ^ l * f ∈ J := by
        refine ⟨a i, Ideal.mem_span_singleton_sup.mpr ⟨X j ^ b * q i, _, hrel i, ?_⟩⟩
        rw [pow_succ]
        ring
      obtain ⟨r, t, ht, hr⟩ := Ideal.mem_span_singleton_sup.mp
        (hN (k+b+1) (by omega) f (by convert hf using 1 <;> omega) hloc)
      let r' := homogeneousComponent (k+b) r
      have hrt : f = r' * X j + homogeneousComponent (k+b+1) t := by
        have hh := congrArg (homogeneousComponent (k+b+1)) hr
        have hf' : f.IsHomogeneous (k+b+1) := by convert hf using 1 <;> omega
        rw [map_add, comp_mul (isHomogeneous_X Complex j), if_pos (by omega),
          homogeneousComponent_eq_self hf'] at hh
        simpa [r', show k+b+1-1 = k+b by omega] using hh.symm
      apply ih r' (homogeneousComponent_isHomogeneous _ _)
      intro i
      apply (hprime.mem_or_mem (x := X j) (y := X i ^ a i * r' - X j ^ b * q i) ?_).resolve_left hjI
      have hh := I.sub_mem (hrel i) (I.mul_mem_left (X i ^ a i) (hI t ht (k+b+1)))
      rw [hrt] at hh
      convert hh using 1 <;> rw [pow_succ] <;> ring
  exact red (a j) (q j) (hq j) hrel
