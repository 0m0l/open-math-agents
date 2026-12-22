import OMAStatements.S_mo_499500

-- Credit: @mwbimh.
-- A single sentence can test only finitely many polynomial equations. A large
-- prime field and a noncommutative subring of a polynomial ring realize the
-- same patterns for these tests, including under repeated quantification.
open OMA.S_mo_499500 Polynomial Finset
open scoped Polynomial
noncomputable section
namespace OneVar

def disj (a b : Formula) := Formula.implies (a.implies .falsum) b

def nums : ℕ → Formula
  | 0 => .falsum
  | n+1 => disj (nums n) (.vanishes (X-C (n : ℤ)))

theorem nums_spec {R : Type} [Ring R] (n : ℕ) (x : R) :
    (nums n).Holds x ↔ ∃ k : ℕ, k < n ∧ x = k := by
  classical
  induction n with
  | zero => simp [nums,Formula.Holds]
  | succ n ih =>
    simp only [nums,disj,Formula.Holds,Polynomial.eval₂_sub,Polynomial.eval₂_X,
      Polynomial.eval₂_C,Int.coe_castRingHom,Int.cast_natCast,sub_eq_zero]
    change ((¬(nums n).Holds x) → x = (n : R)) ↔ _
    rw [ih]
    constructor
    · intro h
      by_cases he : ∃ k : ℕ, k<n ∧ x=k
      · obtain ⟨k,hk,rfl⟩ := he; exact ⟨k,by omega,rfl⟩
      · exact ⟨n,by omega,h he⟩
    · rintro ⟨k,hk,h⟩ hnot
      by_cases hkn : k=n
      · simpa [hkn] using h
      · exact (hnot ⟨k,by omega,h⟩).elim

def primeDesc (p : ℕ) : Sentence := ⟨.forallX (nums p),trivial⟩

theorem primeDesc_forces (p : ℕ) : ForcesCommutativity (primeDesc p) := by
  intro R _ hall x y
  change ∀ x : R, (nums p).Holds x at hall
  obtain ⟨i,_,rfl⟩ := (nums_spec _ _).mp (hall x)
  obtain ⟨j,_,rfl⟩ := (nums_spec _ _).mp (hall y)
  exact Nat.cast_commute i _

theorem primeDesc_field (p : ℕ) [NeZero p] : (primeDesc p).val.Holds (0 : ZMod p) := by
  intro x
  exact (nums_spec _ _).mpr ⟨x.val,x.val_lt,(ZMod.natCast_zmod_val x).symm⟩

def atoms : Formula → Finset ℤ[X]
  | .falsum => ∅
  | .vanishes f => {f}
  | .implies a b => atoms a ∪ atoms b
  | .forallX a => atoms a

def evalZ {R : Type} [Ring R] (f : ℤ[X]) (x : R) := f.eval₂ (Int.castRingHom R) x

def Matches {R S : Type} [Ring R] [Ring S] (A : Finset ℤ[X]) (x : R) (y : S) :=
  ∀ f ∈ A, evalZ f x = 0 ↔ evalZ f y = 0

theorem transfer {R S : Type} [Ring R] [Ring S] (A : Finset ℤ[X])
    (hr : ∀ x : R, ∃ y : S, Matches A x y) (hs : ∀ y : S, ∃ x : R, Matches A x y)
    (q : Formula) (hq : atoms q ⊆ A) (x : R) (y : S) (h : Matches A x y) :
    q.Holds x ↔ q.Holds y := by
  induction q generalizing x y with
  | falsum => rfl
  | vanishes f => exact h f (hq (mem_singleton_self f))
  | implies a b ia ib =>
    exact imp_congr (ia (subset_trans subset_union_left hq) _ _ h)
      (ib (subset_trans subset_union_right hq) _ _ h)
  | forallX a ih =>
    constructor
    · intro ha yy
      obtain ⟨xx,hh⟩ := hs yy
      exact (ih hq xx yy hh).mp (ha xx)
    · intro ha xx
      obtain ⟨yy,hh⟩ := hr xx
      exact (ih hq xx yy hh).mpr (ha yy)

theorem generic_residue (A : Finset ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hp : ∑ f ∈ A, f.natDegree < p) :
    ∃ y : ZMod p, ∀ f ∈ A, evalZ f y = 0 ↔ f.map (Int.castRingHom (ZMod p)) = 0 := by
  classical
  let g := fun f : ℤ[X] => f.map (Int.castRingHom (ZMod p))
  let bad := A.biUnion (fun f => (g f).roots.toFinset)
  have hcard : bad.card ≤ ∑ f ∈ A, f.natDegree := calc
    _ ≤ ∑ f ∈ A, (g f).roots.toFinset.card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun f _ => (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  have hlt : bad.card < (univ : Finset (ZMod p)).card := by simpa [ZMod.card] using hcard.trans_lt hp
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y,fun f hf => ?_⟩
  change f.eval₂ _ y = 0 ↔ g f = 0
  rw [eval₂_eq_eval_map]
  constructor
  · intro hv
    by_contra hn
    exact hy (mem_biUnion.mpr ⟨f,hf,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hv)⟩)
  · intro hz
    change (g f).eval y = 0
    simp [hz]


theorem eval_natural {R S : Type} [Ring R] [Ring S] (g : R →+* S) (f : ℤ[X]) (x : R) :
    g (evalZ f x) = evalZ f (g x) := by
  simp only [evalZ,Polynomial.hom_eval₂]
  rw [show g.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

section Model
variable {K D : Type} [Field K] [Ring D] [Nontrivial D] [NoZeroDivisors D] (i : K →+* D)

def model := i.range.comap (Polynomial.constantCoeff : D[X] →+* D)

def incl : K →+* model i := (Polynomial.C.comp i).codRestrict (model i) (by
  intro k
  change Polynomial.constantCoeff (C (i k)) ∈ i.range
  exact ⟨k,by simp⟩)

omit [Nontrivial D] [NoZeroDivisors D] in
theorem incl_val (k : K) : ((incl i k : model i) : D[X]) = C (i k) := rfl

omit [NoZeroDivisors D] in
theorem same_scalar (A : Finset ℤ[X]) (k : K) : Matches A k (incl i k) := by
  intro f _
  rw [←eval_natural (incl i),map_eq_zero_iff (incl i) (incl i).injective]

omit [Nontrivial D] [NoZeroDivisors D] in
theorem eval_comp (f : ℤ[X]) (z : D[X]) :
    evalZ f z = (f.map (Int.castRingHom D)).comp z := by
  rw [Polynomial.comp,Polynomial.eval₂_map]
  unfold evalZ
  rw [show (Polynomial.C : D →+* D[X]).comp (Int.castRingHom D) = Int.castRingHom D[X] from Subsingleton.elim _ _]

theorem nonconstant_type (z : model i) (hz : z.val.natDegree ≠ 0) (f : ℤ[X]) :
    evalZ f z = 0 ↔ f.map (Int.castRingHom K) = 0 := by
  let g := f.map (Int.castRingHom D)
  have hg : g = 0 ↔ f.map (Int.castRingHom K) = 0 := by
    have hc : g = (f.map (Int.castRingHom K)).map i := by
      rw [Polynomial.map_map]; unfold g
      rw [show i.comp (Int.castRingHom K) = Int.castRingHom D from Subsingleton.elim _ _]
    rw [hc]; exact Polynomial.map_eq_zero_iff i.injective
  have hc : ((evalZ f z : model i) : D[X]) = g.comp z.val :=
    (eval_natural (model i).subtype f z).trans (eval_comp f z.val)
  constructor
  · intro h
    apply hg.mp
    by_contra hn
    have hcomp : g.comp z.val = 0 := by rw [←hc,h]; rfl
    have hcoeff := Polynomial.coeff_comp_degree_mul_degree (p:=g) (q:=z.val) hz
    rw [hcomp,coeff_zero] at hcoeff
    have hlead : g.leadingCoeff * z.val.leadingCoeff ^ g.natDegree ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn) (pow_ne_zero _
        (Polynomial.leadingCoeff_ne_zero.mpr (fun hz0 => hz (by simp [hz0]))))
    exact hlead hcoeff.symm
  · intro h
    apply Subtype.ext
    change ((evalZ f z : model i) : D[X]) = 0
    rw [hc,hg.mpr h,Polynomial.zero_comp]

theorem match_model (A : Finset ℤ[X]) (k : K)
    (hk : ∀ f ∈ A, evalZ f k = 0 ↔ f.map (Int.castRingHom K) = 0) (z : model i) :
    ∃ y : K, Matches A y z := by
  by_cases hz : z.val.natDegree = 0
  · obtain ⟨c,hc⟩ := z.property
    have he : incl i c = z := by
      apply Subtype.ext
      rw [incl_val,Polynomial.eq_C_of_natDegree_eq_zero hz]
      exact congrArg Polynomial.C hc
    exact ⟨c,he ▸ same_scalar i A c⟩
  · exact ⟨k,fun f hf => (hk f hf).trans (nonconstant_type i z hz f).symm⟩

omit [Nontrivial D] [NoZeroDivisors D] in
theorem model_noncomm (a b : D) (hab : a*b ≠ b*a) :
    ¬ (∀ x y : model i, x*y=y*x) := by
  intro hc
  have linear (c : D) : monomial 1 c ∈ model i := by
    change constantCoeff (monomial 1 c) ∈ i.range
    simp
  let x : model i := ⟨monomial 1 a,linear a⟩
  let y : model i := ⟨monomial 1 b,linear b⟩
  have he := congrArg (fun q : model i => q.val) (hc x y)
  change monomial 1 a * monomial 1 b = monomial 1 b * monomial 1 a at he
  rw [monomial_mul_monomial,monomial_mul_monomial] at he
  exact hab ((Polynomial.monomial_injective _) he)

end Model

theorem free_pair (K : Type) [Field K] :
    ∃ a b : MonoidAlgebra K (FreeMonoid Bool), a*b ≠ b*a := by
  let u := FreeMonoid.of true
  let v := FreeMonoid.of false
  let h := MonoidAlgebra.of K (FreeMonoid Bool)
  refine ⟨h u,h v,?_⟩
  intro he
  rw [←map_mul,←map_mul] at he
  have same := (MonoidAlgebra.of_injective (R:=K) (M:=FreeMonoid Bool)) he
  have hne : u*v ≠ v*u := by change ([true,false] : List Bool) ≠ [false,true]; decide
  exact hne same

theorem no_greatest : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨q,hforce,hbest⟩
  let A := atoms q.val
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes ((∑ f ∈ A, f.natDegree)+1)
  let : Fact p.Prime := ⟨hprime⟩
  let K := ZMod p
  let D := MonoidAlgebra K (FreeMonoid Bool)
  let i : K →+* D := MonoidAlgebra.singleOneRingHom
  have hq : q.val.Holds (0 : K) :=
    hbest (primeDesc p) (primeDesc_forces p) K (primeDesc_field p)
  obtain ⟨k,hk⟩ := generic_residue A p (by omega)
  have hu : q.val.Holds (0 : model i) := by
    have h0 := same_scalar i A 0
    rw [map_zero] at h0
    exact (transfer A (fun x => ⟨incl i x,same_scalar i A x⟩) (match_model i A k hk)
      q.val Subset.rfl 0 0 h0).mp hq
  obtain ⟨a,b,hab⟩ := free_pair K
  exact model_noncomm i a b hab (hforce (model i) hu)


end OneVar

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := OneVar.no_greatest
