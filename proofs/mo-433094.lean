import OMAStatements.S_mo_433094
import Mathlib

namespace OMA_H_S
open OMA.S_mo_433094 Filter Polynomial
variable {k : Type*} [Field k] [Infinite k] {ι D S : Type*}

theorem inf_units : Infinite kˣ := by
  classical
  have : Infinite {x : k // x ≠ 0} := (Set.finite_singleton (0:k)).infinite_compl.to_subtype
  exact Infinite.of_injective _ (unitsEquivNeZero (G₀ := k)).symm.injective

theorem closed [MulAction (ι → kˣ) S] (v : S → D → k) (hg : graphEquations (ι := ι) v)
    (a : ι → kˣ) (Q R : D → k[X])
    (h : ∀ᶠ t : kˣ in cofinite, ∃ y, represents v y (atParam Q t) ∧ represents v (a • y) (atParam R t))
    (hv : ∀ x, v x ≠ 0) (hQ : atParam Q 0 ≠ 0) (hR : atParam R 0 ≠ 0) :
    ∃ y, represents v y (atParam Q 0) ∧ represents v (a • y) (atParam R 0) := by
  have := inf_units (k := k)
  obtain ⟨E, hE⟩ := hg a
  refine (hE _ _ hQ hR).2 (fun f hf => ?_)
  have ev : ∀ s : k, (MvPolynomial.eval₂ C (Sum.elim Q R) f).eval s
      = MvPolynomial.eval (Sum.elim (atParam Q s) (atParam R s)) f := by
    intro s
    have := MvPolynomial.eval₂_comp_left (evalRingHom s) C (Sum.elim Q R) f
    rw [coe_evalRingHom] at this
    rw [this]
    have h1 : (evalRingHom s).comp C = RingHom.id k := by ext; simp
    have h2 : (fun p : k[X] => p.eval s) ∘ Sum.elim Q R = Sum.elim (atParam Q s) (atParam R s) := by
      funext i; cases i <;> rfl
    rw [h1, h2]; rfl
  have hz : MvPolynomial.eval₂ C (Sum.elim Q R) f = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hi := h.frequently
    rw [frequently_cofinite_iff_infinite] at hi
    refine Set.Infinite.mono ?_ (hi.image (Units.val_injective.injOn))
    rintro _ ⟨t, ⟨y, h1, h2⟩, rfl⟩
    have ne : ∀ z p, represents v z p → p ≠ 0 := by
      rintro z p ⟨b, hb, rfl⟩
      exact smul_ne_zero hb (hv z)
    show IsRoot _ _
    rw [IsRoot, ev]
    exact (hE _ _ (ne _ _ h1) (ne _ _ h2)).1 ⟨y, h1, h2⟩ f hf
  rw [← ev, hz, eval_zero]

theorem step [MulAction (ι → kˣ) S] [DecidableEq ι] (v : S → D → k) (hv : ∀ x, v x ≠ 0)
    (hinj : ∀ x y p, represents v x p → represents v y p → x = y)
    (hg : graphEquations (ι := ι) v) (ho : orbitTuples (ι := ι) v) (x : S) (j : ι) :
    ∃ x0 : S, (∀ s : kˣ, axis j s • x0 = x0) ∧
      (∀ b : ι → kˣ, b • x = x → b • x0 = x0) := by
  classical
  have := inf_units (k := k)
  obtain ⟨P, hP⟩ := ho x j
  obtain ⟨t0, b0, hb0, h0⟩ := hP.exists
  have hne : ∃ i, P i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply smul_ne_zero hb0 (hv (axis j t0 • x))
    rw [← h0]; funext i; simp [atParam, hc i]
  have hex : ∃ m, ∃ i, P i ≠ 0 ∧ (P i).rootMultiplicity 0 = m := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨_, i, hi, rfl⟩
  obtain ⟨i0, hi0, hm⟩ := Nat.find_spec hex
  set m := Nat.find hex
  have hdvd : ∀ i, X ^ m ∣ P i := by
    intro i
    by_cases hi : P i = 0
    · simp [hi]
    have hle : m ≤ (P i).rootMultiplicity 0 := Nat.find_min' hex ⟨i, hi, rfl⟩
    have := (le_rootMultiplicity_iff hi).1 hle
    simpa using this
  choose Q hQ using hdvd
  have hQ0 : atParam Q 0 ≠ 0 := by
    intro hc
    have h1 : X ∣ Q i0 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact congrFun hc i0
    have h2 : X ^ (m+1) ∣ P i0 := by
      rw [hQ i0, pow_succ]; exact mul_dvd_mul_left _ h1
    have := (le_rootMultiplicity_iff (a := (0:k)) (n := m+1) hi0).2 (by simpa using h2)
    omega
  have hQr : ∀ᶠ t : kˣ in cofinite, represents v (axis j t • x) (atParam Q t) := by
    refine hP.mono (fun t ht => ?_)
    obtain ⟨b, hb, h⟩ := ht
    have ht0 : ((t:k)^m) ≠ 0 := pow_ne_zero _ t.ne_zero
    refine ⟨((t:k)^m)⁻¹ * b, mul_ne_zero (inv_ne_zero ht0) hb, ?_⟩
    have : atParam P t = (t:k)^m • atParam Q t := by
      funext i; simp [atParam, hQ i]
    rw [mul_smul, ← h, this, inv_smul_smul₀ ht0]
  have hx0 : ∃ x0, represents v x0 (atParam Q 0) := by
    obtain ⟨y, hy, -⟩ := closed v hg 1 Q Q (hQr.mono (fun t ht =>
      ⟨_, ht, by rwa [one_smul]⟩)) hv hQ0 hQ0
    exact ⟨y, hy⟩
  obtain ⟨x0, hx0⟩ := hx0
  have fix : ∀ (a : ι → kˣ) (R : D → k[X]), atParam R 0 = atParam Q 0 →
      (∀ᶠ t : kˣ in cofinite, ∃ y, represents v y (atParam Q t) ∧ represents v (a • y) (atParam R t)) →
      a • x0 = x0 := by
    intro a R hR h
    obtain ⟨y, h1, h2⟩ := closed v hg a Q R h hv hQ0 (hR ▸ hQ0)
    rw [hR] at h2
    have := hinj _ _ _ h1 hx0
    subst this
    exact hinj _ _ _ h2 hx0
  refine ⟨x0, fun s => ?_, fun b hb => ?_⟩
  · refine fix _ (fun i => (Q i).comp (C (s:k) * X)) ?_ ?_
    · funext i; simp [atParam]
    have hs : ∀ᶠ t : kˣ in cofinite, represents v (axis j (s*t) • x) (atParam Q ((s*t : kˣ) : k)) :=
      (mul_right_injective s).tendsto_cofinite.eventually hQr
    refine (hQr.and hs).mono (fun t ht => ⟨_, ht.1, ?_⟩)
    have e1 : axis j s • axis j t • x = axis j (s*t) • x := by
      rw [smul_smul]; congr 1; funext i; simp only [axis, Pi.mul_apply]; split <;> simp
    have e2 : atParam (fun i => (Q i).comp (C (s:k) * X)) t = atParam Q ((s*t : kˣ) : k) := by
      funext i; simp [atParam]
    rw [e1, e2]; exact ht.2
  · refine fix b Q rfl (hQr.mono (fun t ht => ⟨_, ht, ?_⟩))
    rwa [smul_smul, mul_comm, ← smul_smul, hb]

end OMA_H_S

open OMA.S_mo_433094 in
theorem OMA.solution : type_of% @OMA.S_mo_433094.main := by
  intro k _ ι D S _ _ _ _ v hv hinj hg ho A Y _ L _ ev
  have fp : Nonempty S → ∃ x : S, ∀ a : ι → kˣ, a • x = x := by
    intro ⟨x⟩
    have key : ∀ J : Finset ι, ∃ x : S, ∀ j ∈ J, ∀ s : kˣ, axis j s • x = x := by
      intro J
      induction J using Finset.induction with
      | empty => exact ⟨x, by simp⟩
      | insert j J _ ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, h1, h2⟩ := OMA_H_S.step v hv hinj hg ho y j
        refine ⟨z, fun i hi s => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h1 s
        · exact h2 _ (hy i hi s)
    obtain ⟨y, hy⟩ := key Finset.univ
    refine ⟨y, fun a => ?_⟩
    have : a ∈ MulAction.stabilizer (ι → kˣ) y := by
      rw [← Finset.univ_prod_mulSingle a]
      refine Subgroup.prod_mem _ (fun j _ => ?_)
      have e : Pi.mulSingle j (a j) = axis j (a j) := by
        funext i
        by_cases h : j = i
        · subst h; simp [axis]
        · simp [axis, h, Ne.symm h]
      rw [e]
      exact hy j (Finset.mem_univ _) _
    exact this
  refine ⟨fp, fun free => ?_⟩
  have emp : Nonempty S → IsEmpty ι := by
    intro h
    obtain ⟨x, hx⟩ := fp h
    refine ⟨fun j => ?_⟩
    have := OMA_H_S.inf_units (k := k)
    obtain ⟨u, hu⟩ := exists_ne (1 : kˣ)
    exact hu (congrFun (free (fun _ => u) x (hx _)) j)
  refine ⟨emp, fun h f g hf => ?_⟩
  rcases h with h | h
  · have := emp h
    have e : g = Finsupp.single 0 (g 0) := by
      refine Finsupp.ext (fun χ => ?_)
      rw [Subsingleton.elim χ 0]; simp
    have : f = g 0 := by
      rw [hf]; conv_lhs => rw [e]
      rw [Finsupp.sum_single_index rfl]
    have c : ∀ χ, sectionNorm ev (g χ) = sectionNorm ev f := by
      intro χ; rw [this, Subsingleton.elim χ 0]
    simp only [c, ciSup_const]
  · have c : ∀ χ, sectionNorm ev (g χ) = sectionNorm ev f := by
      intro χ; rw [Subsingleton.elim (g χ) f]
    simp only [c, ciSup_const]
