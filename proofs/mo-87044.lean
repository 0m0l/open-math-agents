import OMAStatements.S_mo_87044
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.PolynomialAlgebra

-- Crux: For every universe u there exist a type B : Type u, a commutative
-- ring structure on B, a formally smooth ring homomorphism
-- h : Polynomial (ULift.{u} (ZMod 2)) →+* B, and an element x : B such
-- that x ≠ 0 and h Polynomial.X * x = 0.

open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators nonZeroDivisors
open Filter
noncomputable section

universe u

private abbrev K := ULift.{u} (ZMod 2)
private abbrev A := Polynomial K.{u}
private abbrev E (ι : Type) := ι → ℚ≥0
private abbrev S (ι : Type) := AddMonoidAlgebra K.{u} (ℕ × E ι)
private abbrev D (ι : Type) := AddMonoidAlgebra K.{u} (E ι)

open AddMonoidAlgebra

private def t (ι : Type) : S ι := single (1, 0) 1

private theorem coeff_mul_t (ι : Type) (x : S ι) :
    t ι * x = mapDomain (fun a : ℕ × E ι => (a.1 + 1, a.2)) x := by
  classical
  let f : S ι →+ S ι :=
    { toFun := fun y => t ι * y
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  let g : S ι →+ S ι :=
    { toFun := mapDomain (fun a : ℕ × E ι => (a.1 + 1, a.2))
      map_zero' := mapDomain_zero _
      map_add' := mapDomain_add _ }
  have hg : f = g := by
    apply AddMonoidAlgebra.addHom_ext'
    intro a
    apply AddMonoidHom.ext
    intro r
    change t ι * single a r = mapDomain _ (single a r)
    rw [t, single_mul_single, mapDomain_single]
    rcases a with ⟨k, e⟩
    simp [Nat.add_comm]
  exact DFunLike.congr_fun hg x

private theorem two_zero (R : Type*) [CommRing R] [Algebra K R] : (2 : R) = 0 := by
  have h : (2 : K) = 0 := by
    apply ULift.ext
    change (2 : ZMod 2) = 0
    decide
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap K R) h

private instance (ι : Type) : CharP (S ι) 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (two_zero (S ι))

private theorem square_mapDomain (ι : Type) (x : S ι) :
    x ^ 2 = mapDomain (fun a : ℕ × E ι => a + a) x := by
  let f : S ι →+ S ι := (frobenius (S ι) 2).toAddMonoidHom
  let g : S ι →+ S ι :=
    { toFun := mapDomain (fun a : ℕ × E ι => a + a)
      map_zero' := mapDomain_zero _
      map_add' := mapDomain_add _ }
  have hg : f = g := by
    apply AddMonoidAlgebra.addHom_ext'
    intro a
    apply AddMonoidHom.ext
    intro r
    change (single a r : S ι) ^ 2 = mapDomain _ (single a r)
    rw [pow_two, single_mul_single, mapDomain_single]
    congr 1
    obtain ⟨r⟩ := r
    fin_cases r <;> rfl
  exact DFunLike.congr_fun hg x

private theorem coeff_mapDomain_inj {M N : Type} (f : M → N) (hf : Function.Injective f)
    (x : AddMonoidAlgebra K.{u} M) (m : M) :
    (mapDomain f x).coeff (f m) = x.coeff m := by
  exact Finsupp.mapDomain_apply hf _ _

private theorem coeff_mapDomain_out {M N : Type} (f : M → N)
    (x : AddMonoidAlgebra K.{u} M) (n : N) (hn : n ∉ Set.range f) :
    (mapDomain f x).coeff n = 0 := by
  exact Finsupp.mapDomain_of_notMem_range x.coeff n hn

-- The two exponent maps partition the monomials by the parity of the t exponent.
private def exp (ι : Type) (r : ℕ) (a : ℕ × E ι) : ℕ × E ι :=
  (a.1 + a.1 + r, a.2 + a.2)

private theorem exp_injective (ι : Type) (r : ℕ) : Function.Injective (exp ι r) := by
  rintro ⟨m, x⟩ ⟨n, y⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [exp] at h₁ h₂
  congr 1
  · omega
  funext i
  have hi := congrFun h₂ i
  change x i + x i = y i + y i at hi
  rw [← two_mul, ← two_mul] at hi
  exact mul_left_cancel₀ (by norm_num) hi

private theorem exp_disjoint (ι : Type) (a b : ℕ × E ι) :
    exp ι 0 a ≠ exp ι 1 b := by
  intro h
  have h' := congrArg Prod.fst h
  simp only [exp] at h'
  omega

private theorem exp_cover (ι : Type) (a : ℕ × E ι) :
    a ∈ Set.range (exp ι 0) ∨ a ∈ Set.range (exp ι 1) := by
  let b : ℕ × E ι := (a.1 / 2, fun i => a.2 i / 2)
  have h (r : ℕ) (hr : a.1 % 2 = r) : exp ι r b = a := by
    apply Prod.ext
    · simp only [exp, b]
      omega
    · funext i
      change a.2 i / 2 + a.2 i / 2 = a.2 i
      exact add_halves _
  by_cases ha : a.1 % 2 = 0
  · exact Or.inl ⟨b, h 0 ha⟩
  · exact Or.inr ⟨b, h 1 (by omega)⟩

private theorem square_exp (ι : Type) (x : S ι) :
    x ^ 2 = mapDomain (exp ι 0) x := square_mapDomain ι x

private theorem t_square_exp (ι : Type) (x : S ι) :
    t ι * x ^ 2 = mapDomain (exp ι 1) x := by
  rw [square_exp, coeff_mul_t]
  apply coeff_injective
  exact Finsupp.mapDomain_comp.symm

private theorem parity (ι : Type) (x : S ι) :
    ∃! z : S ι × S ι, z.1 ^ 2 + t ι * z.2 ^ 2 = x := by
  classical
  let a := comapDomain (exp ι 0) (exp_injective ι 0) x
  let b := comapDomain (exp ι 1) (exp_injective ι 1) x
  have h0 (m : ℕ × E ι) : exp ι 0 m ∉ Set.range (exp ι 1) :=
    fun ⟨n, h⟩ => exp_disjoint ι m n h.symm
  have h1 (m : ℕ × E ι) : exp ι 1 m ∉ Set.range (exp ι 0) :=
    fun ⟨n, h⟩ => exp_disjoint ι n m h
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · change a ^ 2 + t ι * b ^ 2 = x
    rw [square_exp, t_square_exp]
    apply coeff_injective
    ext m
    obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ := exp_cover ι m
    · simp only [coeff_add, Finsupp.add_apply, add_zero, zero_add, Finsupp.comapDomain_apply, coeff_mapDomain_inj _ (exp_injective ι 0), coeff_mapDomain_out _ _ _ (h0 n),
        a, coeff_comapDomain]
    · simp only [coeff_add, Finsupp.add_apply, add_zero, zero_add, Finsupp.comapDomain_apply, coeff_mapDomain_inj _ (exp_injective ι 1), coeff_mapDomain_out _ _ _ (h1 n),
        b, coeff_comapDomain]
  · intro z hz
    change z.1 ^ 2 + t ι * z.2 ^ 2 = x at hz
    rw [square_exp, t_square_exp] at hz
    apply Prod.ext
    · apply coeff_injective
      apply Finsupp.ext
      intro n
      have he := congrArg (fun f : S ι => f.coeff (exp ι 0 n)) hz
      simpa only [coeff_add, Finsupp.add_apply, add_zero, zero_add, Finsupp.comapDomain_apply, coeff_mapDomain_inj _ (exp_injective ι 0), coeff_mapDomain_out _ _ _ (h0 n),
        a, coeff_comapDomain] using he
    · apply coeff_injective
      apply Finsupp.ext
      intro n
      have he := congrArg (fun f : S ι => f.coeff (exp ι 1 n)) hz
      simpa only [coeff_add, Finsupp.add_apply, add_zero, zero_add, Finsupp.comapDomain_apply, coeff_mapDomain_inj _ (exp_injective ι 1), coeff_mapDomain_out _ _ _ (h1 n),
        b, coeff_comapDomain] using he


private def N (n : ℕ) := 2 ^ (n + 1)
private abbrev R (n : ℕ) := S.{u} (Fin (N n))
private abbrev C := ∀ n, R.{u} n

private def toC : A.{u} →+* C.{u} :=
  RingHom.pi fun n => Polynomial.eval₂RingHom (algebraMap K.{u} (R.{u} n)) (t (Fin (N n)))

private theorem t_at (n : ℕ) : toC.{u} Polynomial.X n = t (Fin (N n)) := by
  simp [toC]

private theorem parityC (x : C.{u}) :
    ∃! p : C.{u} × C.{u}, p.1 ^ 2 + toC.{u} Polynomial.X * p.2 ^ 2 = x := by
  classical
  choose p hp hu using fun n => parity (Fin (N n)) (x n)
  refine ⟨⟨fun n => (p n).1, fun n => (p n).2⟩, ?_, ?_⟩
  · funext n
    change (p n).1 ^ 2 + toC.{u} Polynomial.X n * (p n).2 ^ 2 = x n
    rw [t_at]
    exact hp n
  · intro q hq
    have he (n : ℕ) : (q.1 n, q.2 n) = p n := by
      apply hu n
      have he' := congrFun hq n
      change q.1 n ^ 2 + toC.{u} Polynomial.X n * q.2 n ^ 2 = x n at he'
      rwa [t_at] at he'
    exact Prod.ext (funext fun n => congrArg Prod.fst (he n))
      (funext fun n => congrArg Prod.snd (he n))

private def allOne (n : ℕ) : E (Fin (N n)) := fun _ => 1

private def m (n : ℕ) : R.{u} n := single (0, allOne n) 1

private def purePower (n : ℕ) (i : Fin (N n)) : E (Fin (N n)) :=
  Pi.single i (N n : ℚ≥0)

private def xPow (n : ℕ) (i : Fin (N n)) : R.{u} n := single (0, purePower n i) 1

-- Substitute the product of all the coordinate monomials for t.
private def evalExp (n : ℕ) : ℕ × E (Fin (N n)) →+ E (Fin (N n)) where
  toFun p := p.2 + p.1 • allOne n
  map_zero' := by simp
  map_add' p q := by
    change p.2 + q.2 + (p.1 + q.1) • allOne n = (p.2 + p.1 • allOne n) + (q.2 + q.1 • allOne n)
    rw [add_nsmul]
    ac_rfl

private def evalMon (n : ℕ) : R.{u} n →+* D.{u} (Fin (N n)) :=
  mapDomainRingHom K.{u} (evalExp n)

private def pureIdeal (n : ℕ) : Ideal (D.{u} (Fin (N n))) :=
  Ideal.span (Set.range fun i => single (purePower n i) (1 : K.{u}))

private def coordIdeal (n : ℕ) : Ideal (R.{u} n) := (pureIdeal n).comap (evalMon n)

private theorem eval_t (n : ℕ) : evalMon n (t (Fin (N n))) = single (allOne n) 1 := by
  simp [evalMon, evalExp, t, mapDomainRingHom]

private theorem eval_m (n : ℕ) : evalMon n (m n) = single (allOne n) 1 := by
  simp [evalMon, evalExp, m, mapDomainRingHom]

private theorem t_add_m_mem (n : ℕ) : t (Fin (N n)) + m n ∈ coordIdeal n := by
  change evalMon n (t (Fin (N n)) + m n) ∈ pureIdeal n
  rw [map_add, eval_t, eval_m, ← two_mul, two_zero, zero_mul]
  exact Ideal.zero_mem _

private theorem xPow_mem (n : ℕ) (i : Fin (N n)) : xPow n i ∈ coordIdeal n := by
  change evalMon n (xPow n i) ∈ pureIdeal n
  have he : evalMon n (xPow n i) = single (purePower n i) 1 := by
    simp [evalMon, evalExp, xPow, mapDomainRingHom]
  rw [he]
  exact Ideal.subset_span (Set.mem_range_self i)

private theorem pow_m (n : ℕ) : m n ^ N n = ∏ i, xPow n i := by
  simp only [m, xPow, single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext i
    simp [Prod.snd_sum, purePower, Finset.sum_apply, Pi.single_apply, allOne]

private theorem n_lt_N (n : ℕ) : n < N n := by
  unfold N
  have := Nat.lt_two_pow_self (n := n + 1)
  omega

private theorem t_pow_eq (n : ℕ) :
    t (Fin (N n)) ^ N n = (t (Fin (N n)) + m n) ^ N n - ∏ i, xPow n i := by
  have h := add_pow_char_pow (p := 2) (t (Fin (N n))) (m n) (n + 1)
  change (t (Fin (N n)) + m n) ^ N n = t (Fin (N n)) ^ N n + m n ^ N n at h
  rw [h, pow_m, add_sub_cancel_right]

-- The coefficient with every exponent equal to N n - 1 survives this substitution.
private theorem t_pred_not_mem (n : ℕ) : t (Fin (N n)) ^ (N n - 1) ∉ coordIdeal.{u} n := by
  intro h
  change evalMon n (t (Fin (N n)) ^ (N n - 1)) ∈ pureIdeal n at h
  rw [map_pow, eval_t, single_pow, one_pow] at h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let e : E (Fin (N n)) := (N n - 1) • allOne n
  have he (i : Fin (N n)) : ∀ a : E (Fin (N n)), purePower n i + a ≠ e := by
    intro a ha
    have hh := congrFun ha i
    simp only [Pi.add_apply, purePower, Pi.single_eq_same, e, Pi.smul_apply, allOne, nsmul_one] at hh
    have hp : 0 < N n := by have := n_lt_N n; omega
    have hh' : (N n : ℚ≥0) ≤ (↑(N n - 1) : ℚ≥0)  := by rw [← hh]; exact le_add_right (le_refl _)
    exact (not_le.mpr (Nat.cast_lt.mpr (by omega : N n - 1 < N n))) hh'
  have hcoeff := congrArg (fun z : D.{u} (Fin (N n)) => z.coeff e) hc
  have hzero (i : Fin (N n)) :
      (c i * single (purePower n i) 1).coeff e = 0 := by
    rw [mul_comm]
    exact coeff_single_mul_of_forall_add_ne _ _ (he i)
  have hz : (∑ i, c i * single (purePower n i) 1).coeff e = 0 := by
    change (∑ i, c i * single (purePower n i) 1).coeff e = 0
    simp [coeff_sum, hzero]
  rw [hz] at hcoeff
  simpa [e] using hcoeff

private theorem ring_two_zero (R : Type*) [CommRing R] (h : K.{u} →+* R) : (2 : R) = 0 := by
  have hz : (2 : K.{u}) = 0 := by
    apply ULift.ext
    change (2 : ZMod 2) = 0
    decide
  simpa only [map_ofNat, map_zero] using congrArg h hz

-- Squaring a representative of a square-zero quotient gives a well-defined lift.
private def sqHom (R : Type*) [CommRing R] (hz : (2 : R) = 0) : R →+* R where
  toFun x := x ^ 2
  map_one' := one_pow _
  map_zero' := zero_pow (by decide)
  map_mul' x y := mul_pow x y 2
  map_add' x y := by rw [add_sq]; simp [hz]

private theorem fsOfParity {C : Type u} [CommRing C] (h : A.{u} →+* C)
    (hp : ∀ x : C, ∃! p : C × C, p.1 ^ 2 + h Polynomial.X * p.2 ^ 2 = x) :
    h.FormallySmooth := by
  letI := h.toAlgebra
  change Algebra.FormallySmooth A.{u} C
  refine Algebra.FormallySmooth.of_comp_surjective fun Q _ _ L hL f ↦ ?_
  let t : C := h Polynomial.X
  let s : Q := algebraMap A.{u} Q Polynomial.X
  let sq := sqHom Q (ring_two_zero Q ((algebraMap A.{u} Q).comp Polynomial.C))
  let σ : Q ⧸ L →+* Q := Ideal.Quotient.lift L sq (by
    intro x hx
    change x ^ 2 = 0
    have hm : x ^ 2 ∈ L ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul hx hx
    rwa [hL, Ideal.mem_bot] at hm)
  let dec (x : C) := (hp x).exists.choose
  have hdec (x : C) : (dec x).1 ^ 2 + t * (dec x).2 ^ 2 = x :=
    (hp x).exists.choose_spec
  have huniq (x : C) (a b : C) (he : a ^ 2 + t * b ^ 2 = x) : dec x = (a,b) := by
    obtain ⟨z, hz, hu⟩ := hp x
    exact (hu _ (hdec x)).trans (hu _ he).symm
  let g (x : C) : Q := σ (f (dec x).1) + s * σ (f (dec x).2)
  have gspec (a b : C) : g (a ^ 2 + t * b ^ 2) = σ (f a) + s * σ (f b) := by
    dsimp only [g]
    rw [huniq _ a b rfl]
  let sc := sqHom C (ring_two_zero C (h.comp Polynomial.C))
  have addsc (x y : C) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := sc.map_add x y
  have hσ (q : Q ⧸ L) : Ideal.Quotient.mk L (σ q) = q ^ 2 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (map_pow (Ideal.Quotient.mk L) x 2).symm
  have hs : Ideal.Quotient.mk L s = f t := (f.commutes Polynomial.X).symm
  have στ : σ (f t) = s ^ 2 := by
    rw [← hs]
    rfl
  let g' : C →+* Q :=
    { toFun := g
      map_zero' := by simpa using gspec 0 0
      map_one' := by simpa using gspec 1 0
      map_add' := by
        intro x y
        change g (x + y) = g x + g y
        rw [← hdec x, ← hdec y]
        rw [show (dec x).1 ^ 2 + t * (dec x).2 ^ 2 + ((dec y).1 ^ 2 + t * (dec y).2 ^ 2) =
          ((dec x).1 + (dec y).1) ^ 2 + t * ((dec x).2 + (dec y).2) ^ 2 by
            rw [addsc, addsc]; ring]
        simp only [gspec, map_add]
        ring
      map_mul' := by
        intro x y
        change g (x * y) = g x * g y
        rw [← hdec x, ← hdec y]
        generalize (dec x).1 = a
        generalize (dec x).2 = b
        generalize (dec y).1 = c
        generalize (dec y).2 = d
        rw [show (a ^ 2 + t * b ^ 2) * (c ^ 2 + t * d ^ 2) =
          (a * c + t * b * d) ^ 2 + t * (a * d + b * c) ^ 2 by
            rw [addsc, addsc]; ring]
        simp only [gspec, map_add, map_mul, στ]
        ring }
  have hab : g'.comp h = algebraMap A.{u} Q := by
    apply Polynomial.ringHom_ext
    · intro k
      have hk : k = 0 ∨ k = 1 := by
        obtain ⟨k⟩ := k
        fin_cases k
        · exact Or.inl (by rfl)
        · exact Or.inr (by rfl)
      rcases hk with rfl | rfl <;> simp
    · change g t = s
      simpa using gspec 0 1
  let gf : C →ₐ[A.{u}] Q :=
    { __ := g'
      commutes' x := DFunLike.congr_fun hab x }
  refine ⟨gf, AlgHom.ext fun x ↦ ?_⟩
  change Ideal.Quotient.mk L (g x) = f x
  rw [← hdec x, gspec]
  simp only [map_add, map_mul, hσ, hs, map_pow]

section LongProducts
variable {R : ℕ → Type u} [∀ n, CommRing (R n)] (I : ∀ n, Ideal (R n))

-- The factor counts tend to infinity, so both halves are again long products.
private def longProducts : Set (∀ n, R n) :=
  {x | ∃ l : ∀ n, List (R n), (∀ n, (l n).prod = x n) ∧
    (∀ n a, a ∈ l n → a ∈ I n) ∧ ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ (l n).length}

private def longIdeal : Ideal (∀ n, R n) := Ideal.span (longProducts I)

private theorem longIdeal_idem : IsIdempotentElem (longIdeal I) := by
  change longIdeal I * longIdeal I = longIdeal I
  refine le_antisymm Ideal.mul_le_left ?_
  apply Ideal.span_le.mpr
  rintro x ⟨l, hl, hm, hlg⟩
  let L (n : ℕ) := (l n).take ((l n).length / 2)
  let M (n : ℕ) := (l n).drop ((l n).length / 2)
  let a (n : ℕ) := (L n).prod
  let b (n : ℕ) := (M n).prod
  have ha : a ∈ longIdeal I := Ideal.subset_span ⟨L, fun _ => rfl,
    fun n r hr => hm n r (List.mem_of_mem_take hr), fun k => (hlg (2*k)).mono fun n hn => by
      simp [L, List.length_take]
      omega⟩
  have hb : b ∈ longIdeal I := Ideal.subset_span ⟨M, fun _ => rfl,
    fun n r hr => hm n r (List.mem_of_mem_drop hr), fun k => (hlg (2*k)).mono fun n hn => by
      simp [M, List.length_drop]
      omega⟩
  have he : a * b = x := by
    funext n
    change (L n).prod * (M n).prod = x n
    rw [← List.prod_append, List.take_append_drop, hl]
  rw [← he]
  exact Ideal.mul_mem_mul ha hb

private def eventualIdeal : Ideal (∀ n, R n) where
  carrier := {x | ∀ᶠ n in atTop, x n ∈ I n}
  zero_mem' := Eventually.of_forall fun n => (I n).zero_mem
  add_mem' ha hb := ha.mp (hb.mono fun n hb ha => (I n).add_mem ha hb)
  smul_mem' a _ hb := hb.mono fun n hb => (I n).mul_mem_left (a n) hb

private theorem longIdeal_le_eventualIdeal : longIdeal I ≤ eventualIdeal I := by
  apply Ideal.span_le.mpr
  rintro x ⟨l, hl, hm, hlg⟩
  change ∀ᶠ n in atTop, x n ∈ I n
  filter_upwards [hlg 1] with n h
  cases he : l n with
  | nil => simp [he] at h
  | cons a l' =>
    rw [← hl, he, List.prod_cons]
    exact (I n).mul_mem_right _ (hm n a (he ▸ List.mem_cons_self))

end LongProducts

private def J : Ideal C.{u} := longIdeal coordIdeal

private def z : C.{u} := fun n => t (Fin (N n)) ^ (N n - 1)

private theorem z_not_mem : z.{u} ∉ J.{u} := by
  intro hz
  have h := longIdeal_le_eventualIdeal coordIdeal hz
  change ∀ᶠ n in atTop, z n ∈ coordIdeal n at h
  obtain ⟨n, hn⟩ := h.exists
  exact t_pred_not_mem n hn

private theorem tz_mem : toC.{u} Polynomial.X * z.{u} ∈ J.{u} := by
  classical
  let a : C.{u} := fun n => (t (Fin (N n)) + m n) ^ N n
  let b : C.{u} := fun n => ∏ i, xPow n i
  have hlg (k : ℕ) : ∀ᶠ n in atTop, k ≤ N n :=
    (eventually_ge_atTop k).mono fun n hn => hn.trans (n_lt_N n).le
  have ha : a ∈ J.{u} := Ideal.subset_span ⟨fun n => List.replicate (N n)
    (t (Fin (N n)) + m n), fun n => by simp [a], fun n r hr => by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr
      exact t_add_m_mem n, fun k => by simpa using hlg k⟩
  have hb : b ∈ J.{u} := Ideal.subset_span ⟨fun n => List.ofFn (xPow n),
    fun n => by simp [b, List.prod_ofFn], fun n r hr => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact xPow_mem n i, fun k => by simpa using hlg k⟩
  have he : toC.{u} Polynomial.X * z.{u} = a - b := by
    funext n
    change toC.{u} Polynomial.X n * t (Fin (N n)) ^ (N n - 1) = a n - b n
    rw [t_at, ← pow_succ', Nat.sub_add_cancel (by have := n_lt_N n; omega)]
    exact t_pow_eq n
  rw [he]
  exact J.sub_mem ha hb

private abbrev B := C.{u} ⧸ J.{u}

private def toB : A.{u} →+* B.{u} := (Ideal.Quotient.mk J).comp toC

private theorem toB_smooth : RingHom.FormallySmooth (R := A.{u}) (S := B.{u}) toB.{u} := by
  apply (fsOfParity toC parityC).comp
  change Algebra.FormallySmooth C.{u} B.{u}
  exact (Algebra.FormallySmooth.iff_of_surjective (Ideal.Quotient.mk_surjective (I := J))).2
    (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]; exact longIdeal_idem _)

private theorem toB_torsion : ∃ x : B.{u}, x ≠ 0 ∧ toB.{u} Polynomial.X * x = 0 := by
  refine ⟨Ideal.Quotient.mk J z, fun H => z_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp H), ?_⟩
  change Ideal.Quotient.mk J (toC Polynomial.X) * Ideal.Quotient.mk J z = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr tz_mem

private theorem formallySmooth_cancel {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* S) (b : S →+* T) (ha : a.FormallyUnramified)
    (hab : (b.comp a).FormallySmooth) : b.FormallySmooth := by
  algebraize [a, b, b.comp a]
  exact Algebra.FormallySmooth.of_restrictScalars R S T

private theorem appTop_smooth {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : f.hom.FormallySmooth) : (Spec.map f).appTop.hom.FormallySmooth := by
  let eR := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv
  have hh := ((RingHom.FormallySmooth.of_bijective eR.bijective).comp hf).comp
    (RingHom.FormallySmooth.of_bijective eS.bijective)
  convert hh using 1
  apply RingHom.ext
  intro x
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) x
  apply eS.symm.injective
  change eS.symm ((Spec.map f).appTop x) = eS.symm (eS (f (eR x)))
  rw [RingEquiv.symm_apply_apply]
  exact h

private theorem spec_formallySmooth {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : f.hom.FormallySmooth) : OMA.S_mo_87044.FormallySmooth (Spec.map f) := by
  intro V hV W hW e
  let X := Spec S
  let Y := Spec R
  let π := Spec.map f
  let a := (𝟙 Y : Y ⟶ Y).appLE ⊤ V (by simp)
  let b := π.appLE V W e
  let c := (𝟙 X : X ⟶ X).appLE ⊤ W (by simp)
  have ha := ((𝟙 Y : Y ⟶ Y).etale_appLE (isAffineOpen_top Y) hV (by simp)).formallyUnramified
  have hce : c.hom.Etale := (𝟙 X : X ⟶ X).etale_appLE (isAffineOpen_top X) hW (by simp)
  have hc := ((RingHom.etale_iff_formallyUnramified_and_smooth c.hom).mp hce).2.formallySmooth
  have he : a ≫ b = π.appTop ≫ c := by
    have ha' := Scheme.Hom.appLE_comp_appLE π (𝟙 Y) ⊤ V W (by simp) e
    have hc' := Scheme.Hom.appLE_comp_appLE (𝟙 X) π ⊤ ⊤ W (by simp) (by simp)
    rw [Category.comp_id] at ha'
    rw [Category.id_comp] at hc'
    exact ha'.trans hc'.symm
  apply formallySmooth_cancel a.hom b.hom ha
  change (a ≫ b).hom.FormallySmooth
  rw [he]
  exact (appTop_smooth f hf).comp hc

private theorem polynomial_smooth {A B : Type u} [CommRing A] [CommRing B]
    (h : A →+* B) (hs : h.FormallySmooth) : (Polynomial.mapRingHom h).FormallySmooth := by
  algebraize [h, Polynomial.mapRingHom h]
  exact RingHom.FormallySmooth.isStableUnderBaseChange A B (Polynomial A) (Polynomial B) hs

private theorem spec_normal (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    OMA.S_mo_87044.NormalScheme (Spec (.of A)) := by
  intro y
  let p : PrimeSpectrum A := y
  let e := (Spec.stalkIso (CommRingCat.of A) p).symm.commRingCatIsoToRingEquiv
  letI : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ p.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors p.asIdeal)
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

private theorem coheight_two {A : Type u} [CommRing A] [IsDomain A]
    {t : A} (ht : t ≠ 0) (p : Spec (.of (Polynomial A)))
    (hx : Polynomial.X ∈ (show PrimeSpectrum (Polynomial A) from p).asIdeal)
    (htp : Polynomial.C t ∈ (show PrimeSpectrum (Polynomial A) from p).asIdeal) :
    2 ≤ Order.coheight p := by
  let r : PrimeSpectrum (Polynomial A) := p
  let q : PrimeSpectrum (Polynomial A) :=
    ⟨Ideal.span {Polynomial.X}, Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr Polynomial.prime_X⟩
  let z : PrimeSpectrum (Polynomial A) := ⟨⊥, Ideal.bot_prime⟩
  have hzq : z < q := by
    apply lt_of_le_of_ne bot_le
    intro E
    have h : Polynomial.X ∈ q.asIdeal := Ideal.subset_span (Set.mem_singleton _)
    rw [← E] at h
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  have hqr : q < r := by
    apply lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    intro E
    have hh : Polynomial.C t ∈ q.asIdeal := by
      change Polynomial.C t ∈ Ideal.span {Polynomial.X}
      rw [E]
      exact htp
    change Polynomial.C t ∈ Ideal.span {Polynomial.X} at hh
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hh
    exact ht (by simpa using hh)
  let e := primeSpectrumOrderIsoSpec (Polynomial A)
  have hpq : p < (OrderDual.ofDual (e q) : Spec (.of (Polynomial A))) := e.strictMono hqr
  have hqz : (OrderDual.ofDual (e q) : Spec (.of (Polynomial A))) < OrderDual.ofDual (e z) := e.strictMono hzq
  let L₀ : LTSeries (Spec (.of (Polynomial A))) := RelSeries.singleton _ (OrderDual.ofDual (e z))
  let L₁ := L₀.cons _ hqz
  let L := L₁.cons p hpq
  have hL := Order.length_le_coheight_head (p := L)
  exact hL

private def res (X : Scheme.{u}) {V W : X.Opens} (h : V ≤ W) :
    Γ(X, W) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem res_comp (X : Scheme.{u}) {V W T : X.Opens}
    (h : V ≤ W) (k : W ≤ T) (f : Γ(X, T)) :
    res X h (res X k f) = res X (h.trans k) f := by
  unfold res
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← X.presheaf.map_comp]
  rfl

private theorem unit_basic (X : Scheme.{u}) (hX : IsAffineOpen (⊤ : X.Opens))
    (r : Γ(X, ⊤)) : IsUnit (res X (X.basicOpen_le r) r) := by
  letI := hX.isLocalization_basicOpen r
  exact IsLocalization.map_units _ (⟨r, ⟨1, pow_one _⟩⟩ : Submonoid.powers r)

-- Glue zero on D(t) with z/s on D(s). Any global extension would make z divisible by s.
private theorem no_extension (X : Scheme.{u}) (hX : IsAffineOpen (⊤ : X.Opens))
    (t s z : Γ(X, ⊤)) (ht : t * z = 0) (hs : s ∈ Γ(X, ⊤)⁰) (hz : ¬ s ∣ z) :
    ∃ f : Γ(X, X.basicOpen t ⊔ X.basicOpen s),
      ∀ g : Γ(X, ⊤), res X le_top g ≠ f := by
  let T := X.basicOpen t
  let S := X.basicOpen s
  let L := T ⊓ S
  let V := T ⊔ S
  let htT : T ≤ ⊤ := le_top
  let hsS : S ≤ ⊤ := le_top
  letI := hX.isLocalization_basicOpen s
  let q : Γ(X, S) := IsLocalization.mk' _ z (⟨s, ⟨1, pow_one _⟩⟩ : Submonoid.powers s)
  have hq : res X hsS s * q = res X hsS z :=
    IsLocalization.mk'_spec' Γ(X,S) z (⟨s, ⟨1, pow_one _⟩⟩ : Submonoid.powers s)
  let hlT : L ≤ T := inf_le_left
  let hlS : L ≤ S := inf_le_right
  have hu : IsUnit (res X (le_top : L ≤ ⊤) t) := by
    rw [← res_comp X hlT htT]
    exact (unit_basic X hX t).map (res X hlT)
  have hzL : res X (le_top : L ≤ ⊤) z = 0 := by
    apply hu.mul_right_inj.mp
    rw [← map_mul, ht, map_zero, mul_zero]
  have hqL : res X hlS q = 0 := by
    have h := congrArg (res X hlS) hq
    rw [map_mul, res_comp, res_comp, hzL] at h
    have huS : IsUnit (res X (le_top : L ≤ ⊤) s) := by
      rw [← res_comp X hlS hsS]
      exact (unit_basic X hX s).map (res X hlS)
    exact huS.mul_right_inj.mp (h.trans (mul_zero _).symm)
  let F : Bool → X.Opens := fun i => if i then S else T
  let sec : ∀ i, Γ(X, F i)
    | false => 0
    | true => q
  have compat : TopCat.Presheaf.IsCompatible X.presheaf F sec := by
    intro i j
    cases i <;> cases j
    · rfl
    · change res X hlT 0 = res X hlS q
      rw [map_zero, hqL]
    · have H := congrArg (res X (le_of_eq (inf_comm S T) : S ⊓ T ≤ L)) hqL
      rw [res_comp, map_zero] at H
      change res X (inf_le_left : S ⊓ T ≤ S) q = res X (inf_le_right : S ⊓ T ≤ T) 0
      simpa only [map_zero] using H
    · rfl
  let inclus (i : Bool) : F i ≤ V := by
    cases i
    · exact le_sup_left
    · exact le_sup_right
  have hcover : V ≤ ⨆ i, F i :=
    sup_le (le_iSup F false) (le_iSup F true)
  obtain ⟨f, hf, -⟩ := X.sheaf.existsUnique_gluing' F V (fun i => homOfLE (inclus i)) hcover sec compat
  refine ⟨f, fun g he => hz ⟨g, ?_⟩⟩
  have hfS : res X (le_sup_right : S ≤ V) f = q := hf true
  have hgS : res X hsS g = q := by
    rw [← res_comp X (le_sup_right : S ≤ V) (le_top : V ≤ ⊤), he]
    exact hfS
  have hinj : Function.Injective (res X hsS) :=
    IsLocalization.injective Γ(X,S) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [map_mul, hgS, hq]

private theorem no_hartogs {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsNoetherianRing (Polynomial A)] [IsIntegrallyClosed (Polynomial A)]
    (h : A →+* B) (hh : h.FormallySmooth) (t : A) (ht : t ≠ 0)
    (x : B) (hx : x ≠ 0) (htx : h t * x = 0) :
    ¬ (type_of% @OMA.S_mo_87044.main.{u}) := by
  let R := CommRingCat.of (Polynomial A)
  let S := CommRingCat.of (Polynomial B)
  let Y := Spec R
  let X := Spec S
  let H := CommRingCat.ofHom (Polynomial.mapRingHom h)
  let π : X ⟶ Y := Spec.map H
  let U : Y.Opens := PrimeSpectrum.basicOpen (Polynomial.C t) ⊔ PrimeSpectrum.basicOpen Polynomial.X
  let e := (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv
  let s : Γ(X, ⊤) := e Polynomial.X
  let r : Γ(X, ⊤) := e (Polynomial.C (h t))
  let z : Γ(X, ⊤) := e (Polynomial.C x)
  have hπ : OMA.S_mo_87044.FormallySmooth π := spec_formallySmooth H (polynomial_smooth h hh)
  letI : IsNoetherian Y := isNoetherian_Spec.mpr inferInstance
  have hY : OMA.S_mo_87044.NormalScheme Y := spec_normal (Polynomial A)
  have hU (p : Y) (hp : p ∉ U) : 2 ≤ Order.coheight p := by
    change p ∉ PrimeSpectrum.basicOpen (Polynomial.C t) ⊔ PrimeSpectrum.basicOpen Polynomial.X at hp
    apply coheight_two ht p
    · by_contra hn
      exact hp (Or.inr hn)
    · by_contra hn
      exact hp (Or.inl hn)
  have hrz : r * z = 0 := by
    change e (Polynomial.C (h t)) * e (Polynomial.C x) = 0
    rw [← e.map_mul, ← Polynomial.C_mul, htx, map_zero, map_zero]
  have hs : s ∈ Γ(X, ⊤)⁰ := by
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨_, isRegular_iff_mem_nonZeroDivisors.mp Polynomial.isRegular_X, rfl⟩
  have hz : ¬ s ∣ z := by
    intro hz
    have h := map_dvd e.symm hz
    have h' : Polynomial.X ∣ Polynomial.C x := by simpa [s, z] using h
    exact hx (by simpa using Polynomial.X_dvd_iff.mp h')
  have he : π ⁻¹ᵁ U = X.basicOpen r ⊔ X.basicOpen s := by
    have hC : π ⁻¹ᵁ (PrimeSpectrum.basicOpen (Polynomial.C t) : Y.Opens) = X.basicOpen r :=
      (SpecMap_preimage_basicOpen H (Polynomial.C t)).trans
        (by
          change PrimeSpectrum.basicOpen (Polynomial.map h (Polynomial.C t)) = X.basicOpen r
          rw [Polynomial.map_C]
          exact (basicOpen_eq_of_affine (R := S) (Polynomial.C (h t))).symm)
    have hX : π ⁻¹ᵁ (PrimeSpectrum.basicOpen Polynomial.X : Y.Opens) = X.basicOpen s :=
      (SpecMap_preimage_basicOpen H Polynomial.X).trans
        (by
          change PrimeSpectrum.basicOpen (Polynomial.map h Polynomial.X) = X.basicOpen s
          rw [Polynomial.map_X]
          exact (basicOpen_eq_of_affine (R := S) Polynomial.X).symm)
    exact (Scheme.Hom.preimage_sup π).trans (congrArg₂ (· ⊔ ·) hC hX)
  intro hp
  obtain ⟨f, hf⟩ : ∃ f : Γ(X, π ⁻¹ᵁ U), ∀ g : Γ(X, ⊤), res X le_top g ≠ f := by
    rw [he]
    exact no_extension X (isAffineOpen_top X) r s z hrz hs hz
  obtain ⟨g, hg⟩ := hp X Y π hπ hY U hU f
  exact hf g hg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87044.main) := by
  obtain ⟨x, hx, htx⟩ := toB_torsion
  exact no_hartogs toB toB_smooth Polynomial.X Polynomial.X_ne_zero x hx htx
