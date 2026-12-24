import OMAStatements.S_mo_116692

open OMA.S_mo_116692
open CategoryTheory CategoryTheory.Abelian

namespace OMA.P_mo_116692

instance : Fintype A := by change Fintype (ZMod 2 × (ZMod 2 × ZMod 2)); infer_instance
instance : DecidableEq A := by change DecidableEq (ZMod 2 × (ZMod 2 × ZMod 2)); infer_instance

lemma primeA (p q : PrimeSpectrum A) : p = q := by
  apply PrimeSpectrum.ext
  ext x
  have h (z : PrimeSpectrum A) : x ∈ z.asIdeal ↔ x.fst = 0 := by
    constructor
    · intro hx
      by_contra hn
      exact (Ideal.notMem_of_isUnit z.asIdeal
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn))) hx
    · intro hx
      apply (z.isPrime.mem_of_pow_mem 2)
      have hz : x ^ 2 = 0 := by
        rw [pow_two]
        apply TrivSqZeroExt.ext <;> simp [hx]
      rw [hz]
      exact z.asIdeal.zero_mem
  rw [h p, h q]

lemma ht (p : PrimeSpectrum R) : p.asIdeal.height = 0 := by
  letI : IsArtinianRing R := isArtinian_of_finite
  apply Ideal.height_eq_zero_iff.mpr
  rw [minimalPrimes_eq_minimals]
  refine ⟨p.isPrime, ?_⟩
  intro q hq hle
  letI : q.IsPrime := hq
  exact le_of_eq ((IsArtinianRing.isMaximal_of_isPrime q).eq_of_le p.isPrime.ne_top hle).symm

def E (b : Bool) : R := if b then (1,0) else (0,1)
lemma E_idem (b : Bool) : E b * E b = E b := by cases b <;> simp [E]
lemma E_ne (b : Bool) : E b ≠ 0 := by cases b <;> simp [E]
lemma E_orth (b c : Bool) (h : b ≠ c) : E b * E c = 0 := by
  cases b <;> cases c <;> simp_all [E]

def P (b : Bool) : Submodule R R where
  carrier := {x | E b * x = x}
  zero_mem' := mul_zero _
  add_mem' := by intro x y hx hy; change E b * x = x at hx; change E b * y = y at hy
                 change E b * (x+y) = x+y; rw [mul_add,hx,hy]
  smul_mem' := by
    intro r x hx
    change E b * x = x at hx
    change E b * (r*x) = r*x
    rw [mul_left_comm, hx]

def proj (b : Bool) : R →ₗ[R] P b where
  toFun x := ⟨E b * x, by change E b * (E b * x) = E b * x; rw [← mul_assoc,E_idem]⟩
  map_add' := by intro x y; apply Subtype.ext; exact mul_add _ _ _
  map_smul' := by intro r x; apply Subtype.ext; exact mul_left_comm _ _ _

instance (b : Bool) : Module.Projective R (P b) :=
  Module.Projective.of_split (P b).subtype (proj b) (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact x.property)

abbrev N (b : Bool) : ModuleCat R := ModuleCat.of R (P b)
instance (b : Bool) : Projective (N b) := by unfold N; infer_instance

lemma homcross (b c : Bool) (h : b ≠ c) : ¬ Nontrivial (N b ⟶ N c) := by
  apply not_nontrivial_iff_subsingleton.mpr
  refine ⟨fun f g => ?_⟩
  have hz (f : N b ⟶ N c) (x : P b) : f.hom x = 0 := by
    have hx : E b • x = x := Subtype.ext x.property
    have hy : E c * (f.hom x : R) = (f.hom x : R) := (f.hom x).property
    have hh : E b • f.hom x = f.hom x := by rw [← map_smul, hx]
    apply Subtype.ext
    change (f.hom x : R) = 0
    calc
      (f.hom x : R) = E b * (f.hom x : R) := (congrArg Subtype.val hh).symm
      _ = E b * (E c * (f.hom x : R)) := by rw [hy]
      _ = 0 := by rw [← mul_assoc, E_orth b c h, zero_mul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [hz, hz]

lemma homself (b : Bool) : Nontrivial (N b ⟶ N b) := by
  refine ⟨⟨𝟙 _, 0, ?_⟩⟩
  intro h
  let x : P b := ⟨E b, E_idem b⟩
  have hx := congrArg (fun f : N b ⟶ N b => f x) h
  exact E_ne b (congrArg Subtype.val hx)

def a : R := (TrivSqZeroExt.inr (1,0),0)
def d : R := (TrivSqZeroExt.inr (0,1),0)
def K : Ideal R := Ideal.span {a}
def T (x : R) : R := (TrivSqZeroExt.inr (0,x.1.snd.1),0)

lemma T_add (x y : R) : T (x+y) = T x + T y := by
  unfold T
  apply Prod.ext
  · apply TrivSqZeroExt.ext <;> simp
  · simp
lemma T_mul (r x : R) (h : x.1.fst = 0) : T (r*x) = r*T x := by
  apply Prod.ext
  · apply TrivSqZeroExt.ext <;> simp [T,h]
  · simp [T]

def F : K →ₗ[R] P true where
  toFun x := ⟨T x, by change E true * T x = T x; simp [E,T]⟩
  map_add' := by intro x y; apply Subtype.ext; exact T_add x y
  map_smul' := by
    intro r x
    apply Subtype.ext
    apply T_mul
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton'.mp x.property
    change x.val.1.fst = 0
    rw [← hz]
    simp [a]

lemma notinj : ¬ Injective (N true) := by
  intro hi
  letI : Injective (ModuleCat.of R (P true)) := hi
  letI : Module.Injective R (P true) := Module.injective_module_of_injective_object R _
  obtain ⟨g,hg⟩ := Module.Injective.out K.subtype K.subtype_injective F
  let x : K := ⟨a, Ideal.subset_span (by simp)⟩
  have h := hg x
  have h' : (g a : R) = d := congrArg Subtype.val h
  have hh : (g a : R) = a * (g 1 : R) := by
    have hh := g.map_smul a (1 : R)
    change g (a * 1) = a • g 1 at hh
    rw [mul_one] at hh
    exact congrArg Subtype.val hh
  have bad := congrArg (fun z : R => z.1.snd.2) (h'.symm.trans hh)
  simpa [a,d] using bad

end OMA.P_mo_116692

open OMA.P_mo_116692

theorem OMA.solution : type_of% @OMA.S_mo_116692.main := by
  classical
  let p : PrimeSpectrum A := Classical.choice inferInstance
  let e := PrimeSpectrum.primeSpectrumProd A A
  let pt := e.symm (Sum.inl p)
  let pf := e.symm (Sum.inr p)
  let b (q : PrimeSpectrum R) : Bool := (e q).isLeft
  have hb : Function.Injective b := by
    intro x y h
    apply e.injective
    change (e x).isLeft = (e y).isLeft at h
    cases hx : e x <;> cases hy : e y <;> simp_all <;> apply primeA
  have hpt : b pt = true := by simp [b,pt]
  refine ⟨inferInstance, ⟨pt,pf, ?_⟩, fun q => N (b q), ⟨pt, ?_⟩, ?_⟩
  · intro h
    have := e.apply_symm_apply (Sum.inl p)
    have hh := congrArg e h
    simp [pt,pf] at hh
  · change ¬ Injective (N (b pt))
    rw [hpt]; exact notinj
  · intro q r k
    rw [ht q]
    cases k with
    | zero =>
      rw [Ext.homEquiv₀.nontrivial_congr]
      simp only [ENat.natCast_zero, and_true]
      constructor
      · intro h
        by_contra hn
        exact homcross _ _ (fun h => hn (hb h)) h
      · rintro rfl
        exact homself _
    | succ k =>
      haveI := Ext.subsingleton_of_projective (N (b q)) (N (b r)) k
      simp [not_nontrivial]
