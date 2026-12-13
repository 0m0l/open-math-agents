import OMAStatements.S_mo_377654

open OMA.S_mo_377654 MvPolynomial

private abbrev K := ZMod 3
private abbrev P := MvPolynomial (Fin 2) K
private abbrev D := TrivSqZeroExt K K
private abbrev T := TrivSqZeroExt D D
private def u : T := ((0,1),(1,0))
private def v : T := ((0,1),(-1,0))

private noncomputable def J : Ideal P :=
  Ideal.span {X 0 * X 1, X 0 * X 0 + X 1 * X 1}

private noncomputable def ev : P →ₐ[K] T :=
  aeval (fun i => if i = 0 then u else v)

private lemma evJ : J ≤ RingHom.ker ev.toRingHom := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · change ev (X 0 * X 1) = 0
    simp only [ev, map_mul, aeval_X, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> decide
  · change ev (X 0 * X 0 + X 1 * X 1) = 0
    simp only [ev, map_add, map_mul, aeval_X, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> decide

private abbrev A := P ⧸ J
private noncomputable def m : P →ₐ[K] A := Ideal.Quotient.mkₐ K J
private noncomputable def f : A →ₐ[K] T := Ideal.Quotient.liftₐ J ev evJ
private noncomputable def x : A := m (X 0)
private noncomputable def y : A := m (X 1)
private lemma fx : f x = u := by
  change ev (X 0) = u
  simp [ev]
private lemma fy : f y = v := by
  change ev (X 1) = v
  simp [ev]

private lemma xy : x*y = 0 := by
  rw [x,y, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J]))
private lemma yy : y*y = -(x*x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, x,y, ← map_mul, ← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J]))

private lemma xxx : x*x*x = 0 := by
  calc
    x*x*x = -(y*y)*x := by rw [yy, neg_neg]
    _ = -(y*(y*x)) := by ring
    _ = 0 := by rw [mul_comm y x, xy, mul_zero, neg_zero]
private lemma xxy : x*x*y = 0 := by rw [mul_assoc, xy, mul_zero]

private lemma normal (a : A) : ∃ r s t w : K,
    a = algebraMap K A r + algebraMap K A s*x + algebraMap K A t*y + algebraMap K A w*(x*x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J a
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0,0,?_⟩
    simp [m, ← MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    obtain ⟨r,s,t,w,hr⟩ := hp
    obtain ⟨a,b,c,d,ha⟩ := hq
    refine ⟨r+a,s+b,t+c,w+d,?_⟩
    rw [map_add,hr,ha]
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r,s,t,w,hr⟩ := hp
    fin_cases i
    · refine ⟨0,r,0,s,?_⟩
      rw [map_mul,hr]
      change (_ + _ + _ + _) * x = _
      calc
        _ = algebraMap K A r*x + algebraMap K A s*(x*x) +
            algebraMap K A t*(x*y) + algebraMap K A w*(x*x*x) := by ring
        _ = _ := by rw [xy,xxx]; simp
    · refine ⟨0,0,r,-t,?_⟩
      rw [map_mul,hr]
      change (_ + _ + _ + _) * y = _
      calc
        _ = algebraMap K A r*y + algebraMap K A s*(x*y) +
            algebraMap K A t*(y*y) + algebraMap K A w*(x*x*y) := by ring
        _ = _ := by rw [xy,yy,xxy]; simp only [map_zero,zero_mul,zero_add,add_zero,mul_zero,map_neg]; ring

private lemma nonzero : x*x ≠ 0 := by
  intro h
  have h' := congrArg f h
  rw [map_mul, fx, map_zero] at h'
  have hh := congrArg (fun a : T => a.snd.snd) h'
  exact (by decide : (u*u).snd.snd ≠ (0 : T).snd.snd) hh

private lemma coeffs (a b : K) (h : algebraMap K A a*x + algebraMap K A b*(x*x) = 0) :
    a = 0 ∧ b = 0 := by
  have hh := congrArg f h
  simp only [map_add, map_mul, map_zero, AlgHom.commutes,fx] at hh
  have h1 := congrArg (fun z : T => z.fst.snd) hh
  have h2 := congrArg (fun z : T => z.snd.snd) hh
  have test : ∀ a b : K,
      ((algebraMap K T a * u + algebraMap K T b * (u*u)).fst.snd = (0 : T).fst.snd) →
      ((algebraMap K T a * u + algebraMap K T b * (u*u)).snd.snd = (0 : T).snd.snd) →
      a = 0 ∧ b = 0 := by decide
  exact test a b h1 h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377654.main) := by
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hj : J ≤ (varIdeal K 2)^2 := by
    have hv (i : Fin 2) : (X i : P) ∈ varIdeal K 2 := Ideal.subset_span ⟨i,rfl⟩
    apply Ideal.span_le.mpr
    intro z hz
    rw [pow_two]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mul_mem_mul (hv _) (hv _)
    · exact Ideal.add_mem _ (Ideal.mul_mem_mul (hv _) (hv _)) (Ideal.mul_mem_mul (hv _) (hv _))
  haveI : Finite A := Finite.of_surjective
    (fun z : K × K × K × K => algebraMap K A z.1 + algebraMap K A z.2.1*x +
      algebraMap K A z.2.2.1*y + algebraMap K A z.2.2.2*(x*x)) (by
      intro a
      obtain ⟨r,s,t,w,h⟩ := normal a
      exact ⟨(r,s,t,w),h.symm⟩)
  have hs : socle J = K ∙ (x*x) := by
    apply le_antisymm
    · intro a ha
      obtain ⟨r,s,t,w,hr⟩ := normal a
      have h0 : x*a = 0 := ha 0
      have h1 : y*a = 0 := ha 1
      rw [hr] at h0 h1
      have hx : algebraMap K A r*x + algebraMap K A s*(x*x) = 0 := by
        have he : x * (algebraMap K A r + algebraMap K A s*x +
            algebraMap K A t*y + algebraMap K A w*(x*x)) =
            algebraMap K A r*x + algebraMap K A s*(x*x) +
              algebraMap K A t*(x*y) + algebraMap K A w*(x*x*x) := by ring
        rw [he,xy,xxx,mul_zero,mul_zero,add_zero,add_zero] at h0
        exact h0
      obtain ⟨r0,s0⟩ := coeffs r s hx
      have hy : algebraMap K A (-t)*(x*x) = 0 := by
        rw [r0,s0] at h1
        simp only [map_zero, zero_mul, zero_add] at h1
        have he : y * (algebraMap K A t*y + algebraMap K A w*(x*x)) =
            algebraMap K A t*(y*y) + algebraMap K A w*(x*x*y) := by ring
        rw [he,yy,xxy,mul_zero,add_zero] at h1
        rw [map_neg]
        calc
          _ = algebraMap K A t * -(x*x) := by ring
          _ = 0 := h1
      have ht := (coeffs 0 (-t) (by simpa using hy)).2
      rw [neg_eq_zero] at ht
      rw [hr,r0,s0,ht]
      simp only [map_zero, zero_mul, zero_add]
      apply Submodule.mem_span_singleton.mpr
      refine ⟨w,?_⟩
      exact Algebra.smul_def w (x*x)
    · apply Submodule.span_le.mpr
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      intro i
      fin_cases i
      · change x*(x*x) = 0
        rw [← mul_assoc,xxx]
      · change y*(x*x) = 0
        rw [mul_comm,xxy]
  obtain ⟨S,_,hS,hL,hLI,_⟩ := h 3 (Or.inr rfl) 2 (by decide) J hj inferInstance
    (by rw [hs]; exact finrank_span_singleton nonzero)
  obtain ⟨z,hz,hz0,hz1,_⟩ := (hL _ (hS 0) _ (hS 1)).1
  have hle : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ z := by
    intro i
    fin_cases i
    · simpa using hz0 0
    · simpa using hz1 1
  have hz' : z = Finsupp.single 0 1 + Finsupp.single 1 1 +
      (z - (Finsupp.single 0 1 + Finsupp.single 1 1)) := by
    rw [add_comm, tsub_add_cancel_of_le hle]
  apply hLI.ne_zero ⟨z,hz⟩
  change m (monomial z 1) = 0
  have hm (a b : Fin 2 →₀ ℕ) : monomial (a+b) (1 : K) = monomial a 1 * monomial b 1 := by
    rw [monomial_mul,one_mul]
  rw [hz',hm,hm,map_mul,map_mul]
  change x*y*_ = 0
  rw [xy,zero_mul]
