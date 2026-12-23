import OMAStatements.S_mo_476264

/-!
# A matrix calculation of quasiprojective cohomology

Credit: @Cameron-Lyons (Codex)

Let R = k[X]/J be the homogeneous coordinate ring of the projective
closure. Use a finite cover of the given open by D₊(fᵢ), replacing
the fᵢ by powers of equal degree D. All intersections are affine, so
ordinary alternating Čech cohomology computes Hⁱ(U, O). Its terms are
products of the degree-zero parts of the localizations at the products
of the corresponding fᵢ. These are precisely 'regular' in the statement.

Use bases of standard monomials modulo a homogeneous Gröbner basis of J.
In each summand take the monomials of degree D*q*e. A block of the
differential multiplies by ±fᵢ^e and reduces modulo J. The transition
in the summand for I multiplies by the product of the fᵢ in I. Thus a
computer algebra system can give the kernels, images, quotient bases and
transition maps at any requested stages. The full answer is their direct
limit. This is the unaugmented degree-zero version of the construction
in the Stacks Project, tags 01X8 and 0913.

For instance remove [0:0:1] from the projective plane. At exponent e
the H¹ quotient has the e² classes of Z^(a+b)/(X^a Y^b), 1 ≤ a,b ≤ e.
Indeed modulo (X^e,Y^e) the surviving monomials in degree 2e have both
X and Y exponents less than e. The transitions preserve these classes.
Even a very small input can therefore require an infinite vector-space
basis as output.
-/

namespace OMA.S_mo_476264

open MvPolynomial

variable {k σ R : Type} [Field k] [CommRing R] [Algebra k R] {m q D e r : ℕ}
    {π : MvPolynomial σ k →ₐ[k] R} {f : Fin m → R}

theorem den_delete (f : Fin m → R) (I : Face m (q+1)) (j : Fin (q+1)) :
    den f I = f (I j) * den f (deleteAt I j) :=
  Fin.prod_univ_succAbove (fun i => f (I i)) j

theorem stage_finite [Finite σ] (π : MvPolynomial σ k →ₐ[k] R) (m D q e : ℕ) :
    (stage π m D q e).FG := by
  unfold stage
  split
  · exact Submodule.fg_bot
  · exact Submodule.fg_pi fun _ => (homogeneousSubmodule_fg σ k _).map _

theorem mem_stage {p : Face m q → R} :
    p ∈ stage π m D q e ↔
      (q = 0 → p = 0) ∧ ∀ I, p I ∈ piece π (D*q*e) := by
  unfold stage
  split
  next h =>
    simp only [Submodule.mem_bot, h, true_implies]
    exact ⟨fun hp => ⟨hp, by rw [hp]; exact fun _ => Submodule.zero_mem _⟩, And.left⟩
  next h => simp [h,Submodule.mem_pi]

theorem in_piece {x : R} :
    x ∈ piece π D ↔ ∃ a, a.IsHomogeneous D ∧ π a = x := by
  simp only [piece, Submodule.mem_map, mem_homogeneousSubmodule, AlgHom.toLinearMap_apply]

theorem piece_times_pow {x y : R} {a b : ℕ}
    (hx : x ∈ piece π a) (hy : y ∈ piece π b) (r : ℕ) :
    x^r * y ∈ piece π (a*r+b) := by
  obtain ⟨u,hu,rfl⟩ := in_piece.mp hx
  obtain ⟨v,hv,rfl⟩ := in_piece.mp hy
  exact in_piece.mpr ⟨_,(hu.pow r).mul hv,by rw [map_mul,map_pow]⟩

theorem den_piece (hf : ∀ i, f i ∈ piece π D) (I : Face m q) :
    den f I ∈ piece π (D*q) := by
  choose u hu huf using fun i => in_piece.mp (hf i)
  have h := IsHomogeneous.prod Finset.univ (fun j => u (I j)) (fun _ => D)
    (fun i _ => hu (I i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at h
  exact in_piece.mpr ⟨_,h,by simp [den,huf]⟩

theorem matrix_linear (k : Type) [Field k] [Algebra k R] (f : Fin m → R) (e : ℕ) :
    IsLinearMap k (matrixD (q := q) f e) := by
  constructor
  · intro p a
    funext I
    simp [matrixD, mul_add, Finset.sum_add_distrib]
  · intro c p
    funext I
    simp [matrixD, Finset.smul_sum]

theorem advance_linear (k : Type) [Field k] [Algebra k R] (f : Fin m → R) (r : ℕ) :
    IsLinearMap k (advance (q := q) f r) := by
  constructor
  · intro p a
    funext I
    exact mul_add _ _ _
  · intro c p
    funext I
    exact mul_smul_comm _ _ _

theorem advance_mem (hf : ∀ i, f i ∈ piece π D) {p : Face m q → R}
    (hp : p ∈ stage π m D q e) (r : ℕ) :
    advance f r p ∈ stage π m D q (e+r) := by
  rw [mem_stage] at *
  refine ⟨fun he => by simp [hp.1 he, advance, funext_iff], fun I => ?_⟩
  rw [mul_add, add_comm]
  exact piece_times_pow (den_piece hf I) (hp.2 I) _

theorem matrix_mem (hf : ∀ i, f i ∈ piece π D) {p : Face m q → R}
    (hp : p ∈ stage π m D q e) : matrixD f e p ∈ stage π m D (q+1) e := by
  rw [mem_stage] at *
  refine ⟨by simp, fun I => ?_⟩
  rw [show D*(q+1)*e = D*e+D*q*e by ring]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hm := piece_times_pow (hf (I j)) (hp.2 (deleteAt I j)) e
  simpa only [map_pow, map_neg, map_one, Algebra.smul_def, mul_assoc] using
    (Submodule.smul_mem _ ((-1 : k)^j.val) hm)

theorem matrix_advance (f : Fin m → R) (e r : ℕ) (p : Face m q → R) :
    matrixD f (e+r) (advance f r p) = advance f r (matrixD f e p) := by
  funext I
  simp only [matrixD,advance,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [den_delete f I j,pow_add,mul_pow]
  ring

theorem delete_switch (I : Face m (q+2)) (i : Fin (q+2)) (j : Fin (q+1)) :
    deleteAt (deleteAt I (i.succAbove j)) (j.predAbove i) = deleteAt (deleteAt I i) j := by
  ext t : 1
  exact congrArg I (Fin.succAbove_succAbove_succAbove_predAbove i j t)

/-- The two orders of deleting a pair of vertices contribute opposite signs. -/
theorem matrix_square (f : Fin m → R) (e : ℕ) (p : Face m q → R) :
    matrixD f e (matrixD f e p) = 0 := by
  funext I
  let t (x : Fin (q+2) × Fin (q+1)) :=
    (-1 : R)^(x.1.val + x.2.val) * (f (I x.1)^e * f (I (x.1.succAbove x.2))^e) *
      p (deleteAt (deleteAt I x.1) x.2)
  have hsum : matrixD f e (matrixD f e p) I = ∑ x, t x := by
    rw [Fintype.sum_prod_type]
    simp only [matrixD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (-1 : R)^i.val * f (I i)^e *
      ((-1 : R)^j.val * f (I (i.succAbove j))^e * p (deleteAt (deleteAt I i) j)) = _
    dsimp [t]
    rw [pow_add]
    ring
  rw [hsum]
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp [t]
    rw [Fin.neg_one_pow_succAbove_add_predAbove, Fin.succAbove_succAbove_predAbove,
      delete_switch]
    ring
  · rintro ⟨i,j⟩ _ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · exact fun _ _ => Finset.mem_univ _
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

theorem frac_mul (x a : R) (e : ℕ) :
    (algebraMap R (Localization.Away x) x)^e * frac x e a = algebraMap R _ a := by
  unfold frac
  rw [mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem frac_advance (x a : R) (e r : ℕ) : frac x (e+r) (x^r * a) = frac x e a := by
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x).pow (e+r)).mul_right_inj.mp
  rw [frac_mul, map_mul, map_pow, pow_add, mul_comm (_^e), mul_assoc, frac_mul]

theorem realize_advance (f : Fin m → R) (e r : ℕ) (p : Face m q → R) :
    realize f (e+r) (advance f r p) = realize f e p := by
  funext I
  exact frac_advance _ _ _ _

theorem restrict_alg (f : Fin m → R) (I : Face m (q+1)) (j : Fin (q+1)) (a : R) :
    restrict f I j (algebraMap R _ a) = algebraMap R _ a :=
  IsLocalization.Away.lift_eq _ _ _

theorem restrict_frac (f : Fin m → R) (I : Face m (q+1)) (j : Fin (q+1)) (a : R) (e : ℕ) :
    restrict f I j (frac (den f (deleteAt I j)) e a) = frac (den f I) e (f (I j)^e * a) := by
  let A := algebraMap R (Localization.Away (den f I))
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (den f I))
    (den f I)).pow e).mul_right_inj.mp
  have h : A (den f I) = A (f (I j)) * restrict f I j
      (algebraMap R _ (den f (deleteAt I j))) := by
    rw [restrict_alg]
    change A _ = A _ * A _
    rw [← map_mul]
    exact congrArg A (den_delete f I j)
  rw [frac_mul, h, mul_pow, mul_assoc, ← map_pow (restrict f I j), ← map_mul (restrict f I j), frac_mul, restrict_alg]
  simp [A]

theorem cech_realize (f : Fin m → R) (e : ℕ) (p : Face m q → R) :
    cechD f (realize f e p) = realize f e (matrixD f e p) := by
  funext I
  simp only [cechD,realize,matrixD,restrict_frac]
  simp only [frac,map_sum,map_mul,map_pow,map_neg,map_one,Finset.sum_mul,mul_assoc]

theorem stage_regular {p : Face m q → R} (hp : p ∈ stage π m D q e) (f : Fin m → R) :
    regular π D f (realize f e p) := by
  rw [mem_stage] at hp
  refine ⟨fun h => ?_, fun I => ⟨e,p I,hp.2 I,rfl⟩⟩
  funext I
  simp [hp.1 h,realize,frac]

/-- Every finite set of local fractions can use a single exponent. -/
theorem common_stage (hf : ∀ i, f i ∈ piece π D) {z : Charts f q}
    (hz : regular π D f z) :
    ∃ e p, p ∈ stage π m D q e ∧ realize f e p = z := by
  classical
  by_cases hq : q = 0
  · exact ⟨0,0,Submodule.zero_mem _,by rw [hz.1 hq]; funext I; simp [realize,frac]⟩
  choose d p hp he using hz.2
  let e := Finset.univ.sup d
  have hle (I : Face m q) : d I ≤ e := Finset.le_sup (Finset.mem_univ I)
  let a := fun I => den f I ^ (e - d I) * p I
  refine ⟨e,a,mem_stage.mpr ⟨fun h => (hq h).elim,fun I => ?_⟩,?_⟩
  · have h := piece_times_pow (den_piece hf I) (hp I) (e - d I)
    rw [← mul_add, Nat.sub_add_cancel (hle I)] at h
    exact h
  · funext I
    have h := frac_advance (den f I) (p I) (d I) (e-d I)
    rw [Nat.add_sub_of_le (hle I), he I] at h
    exact h

/-- Equality in an individual localization is eventual equality of
numerators. This direction matters when localization kills torsion. -/
theorem eventually_equal {x a b : R} (he : frac x e a = frac x e b) :
    ∃ r : ℕ, x^r * a = x^r * b := by
  have he' : algebraMap R (Localization.Away x) a = algebraMap R _ b := by
    rw [← frac_mul x a e, ← frac_mul x b e, he]
  have h : algebraMap R (Localization.Away x) (a-b) = 0 := by
    rw [map_sub, he',sub_self]
  obtain ⟨⟨u,hu⟩,hz⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ _).mp h
  obtain ⟨r,rfl⟩ := hu
  refine ⟨r, sub_eq_zero.mp ?_⟩
  rw [← mul_sub]
  exact hz

theorem common_equality {p a : Face m q → R} (he : realize f e p = realize f e a) :
    ∃ r, advance f r p = advance f r a := by
  classical
  choose d hd using fun I => eventually_equal (congrFun he I)
  let r := Finset.univ.sup d
  have hle (I : Face m q) : d I ≤ r := Finset.le_sup (Finset.mem_univ I)
  refine ⟨r, ?_⟩
  funext I
  have h := congrArg (den f I ^ (r-d I) * ·) (hd I)
  simpa only [advance, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle I)] using h

theorem advance_add (f : Fin m → R) (r s : ℕ) (p : Face m q → R) :
    advance f r (advance f s p) = advance f (s+r) p := by
  funext I
  simp only [advance, ← mul_assoc, ← pow_add, add_comm r s]

theorem stage_cycle (hf : ∀ i, f i ∈ piece π D) {z : Charts f q}
    (hz : regular π D f z) (hd : cechD f z = 0) :
    ∃ e p, p ∈ stage π m D q e ∧ matrixD f e p = 0 ∧ realize f e p = z := by
  obtain ⟨e,p,hp,rfl⟩ := common_stage hf hz
  rw [cech_realize] at hd
  have h : realize f e (matrixD f e p) = realize f e 0 := by
    rw [hd]
    funext I
    simp [realize,frac]
  obtain ⟨r,hr⟩ := common_equality h
  refine ⟨e+r,advance f r p,advance_mem hf hp r,?_,realize_advance ..⟩
  rw [matrix_advance,hr]
  funext I
  simp [advance]

/-- Bring two representatives to a common stage, then clear any remaining
torsion on all the overlaps at once. -/
theorem stage_boundary (hf : ∀ i, f i ∈ piece π D) (e : ℕ) (p : Face m (q+1) → R) :
    (∃ y : Charts f q, regular π D f y ∧ cechD f y = realize f e p) ↔
      ∃ r a, a ∈ stage π m D q (e+r) ∧ matrixD f (e+r) a = advance f r p := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨d,b,hb,rfl⟩ := common_stage hf hy
    let a := advance f e b
    have ha : a ∈ stage π m D q (e+d) := by
      rw [add_comm e d]
      exact advance_mem hf hb _
    have heq : realize f (e+d) (matrixD f (e+d) a) = realize f (e+d) (advance f d p) := by
      rw [← cech_realize,realize_advance, ← he, add_comm e d]
      exact congrArg (cechD f) (realize_advance f d e b)
    obtain ⟨s,hs⟩ := common_equality heq
    refine ⟨d+s,advance f s a,?_,?_⟩
    · rw [← add_assoc]
      exact advance_mem hf ha _
    · rw [← add_assoc, matrix_advance, hs, advance_add]
  · rintro ⟨r,a,ha,he⟩
    exact ⟨realize f (e+r) a,stage_regular ha f, by rw [cech_realize,he,realize_advance]⟩

end OMA.S_mo_476264

open OMA.S_mo_476264

theorem OMA.solution : type_of% @OMA.S_mo_476264.main := by
  intro k σ R _ _ _ _ π m D f hf q
  refine ⟨?_, fun _ hz hd => stage_cycle hf hz hd, fun e p _ => stage_boundary hf e p⟩
  intro e r
  refine ⟨stage_finite .., matrix_linear .., advance_linear .., ?_⟩
  intro p hp
  exact ⟨matrix_mem hf hp, advance_mem hf hp r, matrix_square .., matrix_advance ..,
    stage_regular hp f, cech_realize .., realize_advance ..⟩
