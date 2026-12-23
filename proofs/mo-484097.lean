import OMAStatements.S_mo_484097

namespace OMA.P_mo_484097

open MvPolynomial OMA.S_mo_484097
open scoped Pointwise

abbrev Coordinates := Fin 3 × Fin 3

def veronese {F : Type} [Mul F] (u : Fin 3 → F) (ij : Coordinates) : F :=
  u ij.1 * u ij.2

noncomputable def substitute (F : Type) [Field F] :
    MvPolynomial Coordinates F →ₐ[F] MvPolynomial (Fin 3) F :=
  bind₁ (veronese X)

lemma substitute_homogeneous {F : Type} [Field F] {j : ℕ}
    {p : MvPolynomial Coordinates F} (hp : p.IsHomogeneous j) :
    (substitute F p).IsHomogeneous (2 * j) := by
  exact hp.eval₂ C (veronese X) (isHomogeneous_C _)
    (fun ij => (isHomogeneous_X _ ij.1).mul (isHomogeneous_X _ ij.2))

lemma eval_substitute {F L : Type} [Field F] [Field L] [Algebra F L]
    (u : Fin 3 → L) (p : MvPolynomial Coordinates F) :
    aeval u (substitute F p) = aeval (veronese u) p := by
  simp [substitute, aeval_bind₁, veronese]
  rfl

lemma eval_substitute_self {F : Type} [Field F]
    (u : Fin 3 → F) (p : MvPolynomial Coordinates F) :
    eval u (substitute F p) = eval (veronese u) p :=
  eval_substitute u p

def surface : Equations ℚ Coordinates :=
  {f | substitute ℚ (f.2 : MvPolynomial Coordinates ℚ) = 0}

lemma veronese_mem {L : Type} [Field L] [Algebra ℚ L] (u : Fin 3 → L) :
    veronese u ∈ cone surface := by
  intro f hf
  rw [← eval_substitute u]
  exact (congrArg (aeval u : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] L) hf).trans (map_zero _)

lemma surface_symm {L : Type} [Field L] [Algebra ℚ L]
    {x : Coordinates → L} (hx : x ∈ cone surface) (i j : Fin 3) : x (i, j) = x (j, i) := by
  let f : Σ n : ℕ, homogeneousSubmodule Coordinates ℚ (n + 1) :=
    ⟨0, ⟨X (i, j) - X (j, i), (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)⟩⟩
  have hf : f ∈ surface := by
    change substitute ℚ (X (i, j) - X (j, i)) = 0
    simp [substitute, veronese, mul_comm]
  have he := hx f hf
  change aeval x (X (i, j) - X (j, i) : MvPolynomial Coordinates ℚ) = 0 at he
  simpa [sub_eq_zero] using he

lemma surface_minor {L : Type} [Field L] [Algebra ℚ L]
    {x : Coordinates → L} (hx : x ∈ cone surface) (i j k l : Fin 3) :
    x (i, j) * x (k, l) = x (i, l) * x (k, j) := by
  let f : Σ n : ℕ, homogeneousSubmodule Coordinates ℚ (n + 1) :=
    ⟨1, ⟨X (i, j) * X (k, l) - X (i, l) * X (k, j),
      ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _)).sub
        ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _))⟩⟩
  have hf : f ∈ surface := by
    change substitute ℚ (X (i, j) * X (k, l) - X (i, l) * X (k, j)) = 0
    simp [substitute, veronese, mul_assoc, mul_left_comm, mul_comm]
  have he := hx f hf
  change aeval x (X (i, j) * X (k, l) - X (i, l) * X (k, j) :
    MvPolynomial Coordinates ℚ) = 0 at he
  simpa [sub_eq_zero] using he

lemma geometric_surface {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    {x : Coordinates → L} (hx : x ∈ cone surface) : ∃ u : Fin 3 → L, veronese u = x := by
  by_cases hd : ∃ k : Fin 3, x (k, k) ≠ 0
  · obtain ⟨k, hk⟩ := hd
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (x (k, k)) zero_lt_two
    have hc0 : c ≠ 0 := by
      intro h
      apply hk
      simp [← hc, h]
    refine ⟨fun i => x (i, k) / c, ?_⟩
    funext ij
    rcases ij with ⟨i, j⟩
    change x (i, k) / c * (x (j, k) / c) = x (i, j)
    rw [div_mul_div_comm, ← pow_two, hc, surface_symm hx j k]
    exact (div_eq_iff hk).mpr (surface_minor hx i j k k).symm
  · push Not at hd
    refine ⟨0, ?_⟩
    funext ij
    rcases ij with ⟨i, j⟩
    have h := surface_minor hx i j j i
    rw [surface_symm hx j i, hd i, hd j, zero_mul, mul_eq_zero] at h
    simpa [veronese] using h.elim id id |>.symm

lemma veronese_ones_ne_zero (F : Type) [Field F] :
    veronese (fun _ => (1 : F)) ≠ 0 := by
  intro h
  have he := congrFun h (0, 0)
  simp [veronese] at he

lemma variety_surface : IsVariety surface := by
  refine ⟨⟨veronese (fun _ => 1), veronese_mem _, veronese_ones_ne_zero _⟩, ?_⟩
  intro a b p q h
  have hz : substitute _ p.1 * substitute _ q.1 = 0 := by
    apply (substitute_homogeneous p.2).mul (substitute_homogeneous q.2)
      |>.eq_zero_of_forall_eval_eq_zero
    intro u
    rw [← map_mul, ← aeval_eq_eval, eval_substitute, aeval_eq_eval]
    exact h _ (veronese_mem u)
  rcases mul_eq_zero.mp hz with hp | hq
  · left
    intro x hx
    obtain ⟨u, rfl⟩ := geometric_surface hx
    rw [← eval_substitute_self, hp, map_zero]
  · right
    intro x hx
    obtain ⟨u, rfl⟩ := geometric_surface hx
    rw [← eval_substitute_self, hq, map_zero]

lemma map_substitute (F : Type) [Field F] (j : ℕ) :
    (homogeneousSubmodule Coordinates F j).map (substitute F).toLinearMap =
    homogeneousSubmodule (Fin 3) F (2 * j) := by
  have h₁ : (homogeneousSubmodule Coordinates F 1).map (substitute F).toLinearMap =
      (homogeneousSubmodule (Fin 3) F 1) ^ 2 := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
      homogeneousSubmodule_one_eq_span_X, pow_two, Submodule.span_mul_span]
    congr 1
    rw [← Set.range_comp]
    ext p
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨X i, ⟨i, rfl⟩, X j, ⟨j, rfl⟩, by
        simp [substitute, veronese]⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), by simp [substitute, veronese]⟩
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow,
    h₁, ← pow_mul, homogeneousSubmodule_one_pow]

lemma finrank_forms (F : Type) [Field F] (j : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin 3) F j) = (j + 2).choose 2 := by
  classical
  let s := (Finset.univ : Finset (Fin 3)).finsuppAntidiag j
  have hs : {d : Fin 3 →₀ ℕ | d.degree = j} = (↑s : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [s, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hs,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F) (↑s : Set (Fin 3 →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp_self,
    Fintype.card_of_finset' (p := (↑s : Set (Fin 3 →₀ ℕ))) s (fun _ => Iff.rfl)]
  change ((Finset.univ : Finset (Fin 3)).finsuppAntidiag j).card = _
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simpa [show 3 + j - 1 = j + 2 by omega] using
    (Nat.choose_symm_add (a := j) (b := 2))

lemma hilbert_surface (j : ℕ) : hilbert surface j = (2 * j + 2).choose 2 := by
  let F := AlgebraicClosure ℚ
  let H := homogeneousSubmodule Coordinates F j
  let a := (restriction (geometricCone surface)).domRestrict H
  let b := (substitute F).toLinearMap.domRestrict H
  have hker : LinearMap.ker a = LinearMap.ker b := by
    ext p
    change a p = 0 ↔ b p = 0
    constructor
    · intro hp
      apply (substitute_homogeneous p.2).eq_zero_of_forall_eval_eq_zero
      intro u
      rw [eval_substitute_self]
      exact congrFun hp ⟨veronese u, veronese_mem u⟩
    · intro hp
      funext x
      obtain ⟨u, hu⟩ := geometric_surface x.2
      change eval x.1 p.1 = 0
      rw [← hu, ← eval_substitute_self]
      exact (congrArg (eval u) hp).trans (map_zero _)
  change Module.finrank F (H.map _) = _
  rw [← LinearMap.range_domRestrict H, ← a.quotKerEquivRange.finrank_eq, hker,
    b.quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict, map_substitute, finrank_forms]

lemma degree_surface : HasDimDegree surface 2 4 := by
  let P : Polynomial ℚ := Polynomial.C 2 * Polynomial.X ^ 2 +
    Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  refine ⟨P, Polynomial.natDegree_quadratic (by norm_num), ?_, 0, ?_⟩
  · rw [show P.leadingCoeff = 2 from Polynomial.leadingCoeff_quadratic (by norm_num)]
    norm_num
  · intro j hj
    have hchoose : (2 * j + 2).choose 2 = (j + 1) * (2 * j + 1) := by
      rw [Nat.choose_two_right, show 2 * j + 2 - 1 = 2 * j + 1 by omega,
        show (2 * j + 2) * (2 * j + 1) = 2 * ((j + 1) * (2 * j + 1)) by ring]
      omega
    rw [hilbert_surface, hchoose]
    simp [P]
    ring

lemma positive_form_zero {F ι : Type} [Field F] {j : ℕ}
    (p : homogeneousSubmodule ι F (j + 1)) : eval 0 p.1 = 0 := by
  rw [eval_zero, constantCoeff_eq]
  by_contra h
  have hz := (mem_homogeneousSubmodule _ _).mp p.2 h
  simp at hz

lemma no_cover {l : ℕ} (Y : Fin l → Equations ℚ Coordinates)
    (hY : ∀ i, geometricCone (Y i) ⊂ geometricCone surface)
    (hcover : ∀ x ∈ cone (L := ℚ) surface, x ≠ 0 → ∃ i, x ∈ cone (L := ℚ) (Y i)) :
    False := by
  classical
  have hf : ∀ i, ∃ f ∈ Y i, substitute ℚ (f.2 : MvPolynomial Coordinates ℚ) ≠ 0 := by
    intro i
    by_contra! h
    apply (hY i).2
    intro x hx f hfy
    obtain ⟨u, rfl⟩ := geometric_surface hx
    rw [← eval_substitute, h f hfy, map_zero]
  choose f hfy hne using hf
  let g : Fin l → MvPolynomial (Fin 3) ℚ := fun i => substitute ℚ (f i).2.1
  have hg : ∀ i, (g i).IsHomogeneous (2 * ((f i).1 + 1)) :=
    fun i => substitute_homogeneous (f i).2.2
  have hprod : (∏ i, g i) = 0 := by
    apply (IsHomogeneous.prod Finset.univ g _ (fun i _ => hg i)).eq_zero_of_forall_eval_eq_zero
    intro u
    by_cases hu : veronese u = 0
    · obtain ⟨i, _⟩ := hcover _ (veronese_mem (fun _ => 1)) (veronese_ones_ne_zero ℚ)
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change eval u (substitute ℚ (f i).2.1) = 0
      rw [eval_substitute_self, hu]
      exact positive_form_zero (f i).2
    · obtain ⟨i, hi⟩ := hcover _ (veronese_mem u) hu
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change eval u (substitute ℚ (f i).2.1) = 0
      rw [eval_substitute_self, ← aeval_eq_eval]
      exact hi (f i) (hfy i)
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact hne i hi

end OMA.P_mo_484097

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484097.main) := by
  intro h
  obtain ⟨M, N, hM, hN, hc⟩ := h ℚ 2 4 (by norm_num) (by norm_num)
  obtain ⟨l, Y, hl, hy, hcover⟩ := hc OMA.P_mo_484097.Coordinates OMA.P_mo_484097.surface
    OMA.P_mo_484097.variety_surface OMA.P_mo_484097.degree_surface
  exact OMA.P_mo_484097.no_cover Y (fun i => (hy i).2.1) hcover
