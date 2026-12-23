import OMAStatements.S_mo_434377
import Mathlib

open OMA.S_mo_434377
namespace OMA_Helpers
noncomputable section
open Polynomial AddMonoidAlgebra
variable {K : Type} [Field K] {n : ℕ}


def rays (d : ℕ) : Fin 3 → Lattice 2 := ![![1,0], ![0,1], ![-1,-(d : ℤ)]]

lemma fan (d : ℕ) (hd : 0 < d) : FanRays (rays d) := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨![1,0], by simp [rays]⟩
    · exact ⟨![0,1], by simp [rays]⟩
    · exact ⟨![-1,0], by simp [rays]⟩
  let h : Fin 3 → ℚ := ![0,0,(d : ℚ)+2]
  let w := fun i j => (rays d i j : ℚ)
  refine ⟨h, ?_, ⟨![1,1], ?_⟩, ?_, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℚ)).mpr ⟨(d : ℝ)+2, ?_⟩
    intro x hx
    change ∀ i, -h i ≤ w i ⬝ᵥ x at hx
    simp [Fin.forall_fin_succ,w,h,rays,dotProduct] at hx
    have dd : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have := mul_le_mul_of_nonneg_right dd hx.2.1
    apply (dist_pi_le_iff (by positivity : 0 ≤ (d : ℝ)+2)).mpr
    intro i
    have xi : 0 ≤ x i ∧ x i ≤ d+2 := by revert i; simp [Fin.forall_fin_succ]; constructor <;> constructor <;> linarith
    rw [Rat.dist_eq,Pi.zero_apply,Rat.cast_zero,sub_zero,abs_of_nonneg (show (0:ℝ) ≤ x i by exact_mod_cast xi.1)]
    exact_mod_cast xi.2
  · norm_num [Fin.forall_fin_succ,h,rays,dotProduct]
  · intro i
    fin_cases i
    · exact ⟨0, by simp [h,Fin.forall_fin_succ]; linarith, by simp [h]⟩
    · exact ⟨0, by simp [h,Fin.forall_fin_succ]; linarith, by simp [h]⟩
    · refine ⟨![(d : ℚ)+2,0], ?_, ?_⟩ <;> simp [h,rays,Fin.forall_fin_succ,dotProduct]
      linarith
  · intro x _
    let T := fun i => -h i = w i ⬝ᵥ x
    change LinearIndependent ℚ (fun i : Subtype T => w i.val)
    classical
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let b := fun j => if hj : T j then a ⟨j,hj⟩ else 0
    have hb : ∑ j, b j • w j = 0 := by
      rw [← Fintype.sum_subtype_add_sum_subtype T]
      have ez : ∑ j : {j // ¬ T j}, b j.val • w j.val = 0 := Finset.sum_eq_zero
        (fun j _ => by simp [b,j.property])
      rw [ez,add_zero,← ha]
      apply Finset.sum_congr rfl
      intro j _
      simp [b,j.property]
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp [Fin.sum_univ_succ,w,rays] at h0 h1
    have z : b 2 = 0 := by
      by_contra hn
      have ht (j) (hj : b j ≠ 0) : T j := by
        by_contra nn
        simp [b,nn] at hj
      have t0 := ht 0 (by intro e; apply hn; linarith)
      have t1 := ht 1 (by intro e; apply (mul_ne_zero (show (d : ℚ) ≠ 0 by positivity) hn); linarith)
      have t2 := ht 2 hn
      simp [T,h,w,rays,dotProduct] at t0 t1 t2
      nlinarith
    have zz : ∀ j, b j = 0 := by
      rw [z] at h0 h1
      simp at h0 h1
      intro j
      fin_cases j <;> assumption
    simpa [b,i.property] using zz i.val

lemma points (n : ℕ) : ∃ (K : Type) (_ : Field K) (p : Fin n → Fin 2 → Kˣ),
    GeneralPosition p ∧ Function.Injective (fun i => (p i 0 : K)) := by
  let R := MvPolynomial (Fin n × Fin 2) ℤ
  let L := FractionRing R
  let φ := algebraMap R L
  have inj : Function.Injective φ := IsFractionRing.injective R L
  let p := fun i j => Units.mk0 (φ (MvPolynomial.X (i,j))) (by
    exact (map_ne_zero_iff φ inj).mpr (MvPolynomial.X_ne_zero _))
  refine ⟨L, inferInstance, p, ?_, ?_⟩
  · intro F hF
    let ψ := (MvPolynomial.eval (fun ij : Fin n × Fin 2 => (p ij.1 ij.2 : L))).comp
      (MvPolynomial.map (Int.castRingHom L))
    have eq : ψ = φ := by
      ext ij
      · simp [ψ,φ]
      · simp [ψ,p]
    change ψ F ≠ 0
    rw [eq]
    exact (map_ne_zero_iff φ inj).mpr (fun e => hF (by rw [e,map_zero]))
  · intro i j hij
    exact congrArg Prod.fst (MvPolynomial.X_injective (R := ℤ) (inj hij))

abbrev B (K : Type) [Field K] := K[X][X]
def U (i : Fin 2) : Laurent K 2 := single (Pi.single i 1) 1
def ev (P : K[X]) : B K →ₐ[K] Laurent K 2 :=
  eval₂AlgHom (aeval (U 0)) (U 1 - aeval (U 0) P) (fun _ => Commute.all _ _)

def emb (d : ℕ) : Laurent K 2 →ₐ[K] Ambient K 3 n :=
  mapDomainAlgHom K K {
    toFun := fun u => (fun i => rays d i ⬝ᵥ u, 0)
    map_zero' := by simp [funext_iff]
    map_add' := by intros; simp [funext_iff,dotProduct_add]
  }

def M (d : ℕ) (D : ℤ) (b : Lattice n) (f : Laurent K 2) : Ambient K 3 n :=
  single (![0,0,D],b) 1 * emb d f

lemma sec (d : ℕ) (a : Lattice 3) (b : Lattice n) (f : Laurent K 2) :
    sectionImage (rays d) a b f = single (a,b) 1 * emb d f := by
  conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [emb]
  rfl

lemma mm {d : ℕ} {D E : ℤ} {b c : Lattice n} {f g : Laurent K 2} :
    M d D b f * M d E c g = M d (D+E) (b+c) (f*g) := by
  unfold M
  rw [map_mul,mul_mul_mul_comm,single_mul_single,one_mul]
  have e : (![0,0,D] : Lattice 3) + ![0,0,E] = ![0,0,D+E] := by
    funext j
    fin_cases j <;> simp
  simp [e]

lemma mpow (d : ℕ) (D : ℤ) (b : Lattice n) (f : Laurent K 2) (k : ℕ) :
    (M d D b f)^k = M d (k*D) (k • b) (f^k) := by
  induction k with
  | zero =>
    have e : (![0,0,0] : Lattice 3) = 0 := by funext j; fin_cases j <;> simp
    simp [M,e]
    rfl
  | succ k ih => rw [pow_succ,ih,mm,pow_succ,Nat.cast_succ,add_mul,one_mul,succ_nsmul]

def J (x : K) : Ideal (B K) := Ideal.span {C (X - C x), X}

lemma divcoeff (x : K) (t : ℕ) (F : B K) (h : F ∈ J x ^ t) (k : ℕ) :
    (X - C x)^(t-k) ∣ F.coeff k := by
  induction t generalizing F k with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (J x) t] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hb
      rw [mul_add,← mul_assoc,← mul_assoc,Polynomial.coeff_add,coeff_mul_C]
      apply dvd_add
      · have hv := ih (a*u) ((J x ^ t).mul_mem_right u ha) k
        exact dvd_trans (pow_dvd_pow _ (show t+1-k ≤ t-k+1 by omega))
          (by rw [pow_succ]; exact mul_dvd_mul hv dvd_rfl)
      · cases k with
        | zero => simp
        | succ k =>
          rw [coeff_mul_X, Nat.succ_sub_succ_eq_sub]
          exact ih (a*v) ((J x ^ t).mul_mem_right v ha) k
    · intro a b ha hb
      rw [Polynomial.coeff_add]
      exact dvd_add ha hb

def torus {R : Type} [CommRing R] (z : Fin 2 → Rˣ) :
    Multiplicative (Lattice 2) →* R where
  toFun u := ↑((z 0)^u.toAdd 0 * (z 1)^u.toAdd 1)
  map_one' := by simp
  map_mul' := by intros; simp [zpow_add]; ring

lemma extend {R : Type} [CommRing R] [Algebra K R] (q : B K →ₐ[K] R)
    (p : Fin 2 → Kˣ) (P : K[X]) (hp : P.eval (p 0 : K) = (p 1 : K))
    (t : ℕ) (F : B K) (hf : ev P F ∈ pointIdeal p ^ t)
    (hq : ∀ a ∈ J (p 0 : K) ^ t, q a = 0) : q F = 0 := by
  let I := J (p 0 : K)
  let y : Fin 2 → B K := ![C X, X + C P]
  have hy (i) : y i - algebraMap K (B K) (p i : K) ∈ I := by
    change y i - C (C (p i : K)) ∈ I
    fin_cases i
    · change C X - C (C (p 0 : K)) ∈ I
      rw [← map_sub]
      exact Ideal.subset_span (by simp)
    · change X + C P - C (C (p 1 : K)) ∈ I
      obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P - C (p 1 : K)) (p 0 : K) by simp [IsRoot,hp])
      rw [add_sub_assoc,← map_sub,hQ,map_mul]
      exact I.add_mem (Ideal.subset_span (by simp)) (I.mul_mem_right _ (Ideal.subset_span (by simp)))
  have hu (i) : IsUnit (q (y i)) := by
    have hn : IsNilpotent (q (y i) - q (algebraMap K (B K) (p i : K))) := by
      refine ⟨t, ?_⟩
      rw [← map_sub,← map_pow]
      exact hq _ (Ideal.pow_mem_pow (hy i) t)
    have h := hn.isUnit_add_left_of_commute (((p i).isUnit.map (algebraMap K (B K))).map q) (Commute.all (q (y i) - q (algebraMap K (B K) (p i : K))) (q (algebraMap K (B K) (p i : K))))
    simpa using h
  let φ : Laurent K 2 →ₐ[K] R := AddMonoidAlgebra.lift K R _ (torus (R := R) fun i => (hu i).unit)
  have he (i : Fin 2) : φ (U i) = q (y i) := by
    fin_cases i <;> simp [φ,U,lift_single,torus]
  have ec (Q : K[X]) : φ (aeval (U 0) Q) = q (C Q) := by
    induction Q using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow,aeval_C,aeval_X,AlgHom.commutes,he]
      rw [show C (C a) = algebraMap K (B K) a by rfl,AlgHom.commutes]
      rfl
  have ef : φ (ev P F) = q F := by
    clear hf
    induction F using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow,show ev P (C a) = aeval (U 0) a by simp [ev],
        show ev P X = U 1 - aeval (U 0) P by simp [ev],map_sub,he,ec]
      simp [y]
  have hm : Ideal.map φ (pointIdeal p) ≤ Ideal.map q I := by
    rw [Ideal.map_le_iff_le_comap,pointIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change φ (U i - algebraMap K _ (p i : K)) ∈ Ideal.map q I
    rw [map_sub,he,AlgHom.commutes,← q.commutes,← map_sub]
    exact Ideal.mem_map_of_mem q (hy i)
  have ht := Ideal.pow_right_mono hm t
  rw [← Ideal.map_pow,← Ideal.map_pow] at ht
  have hz := ht (Ideal.mem_map_of_mem φ hf)
  rw [ef] at hz
  have hbot : Ideal.map q (I^t) ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun a ha => Ideal.mem_bot.mpr (hq a ha)
  exact Ideal.mem_bot.mp (hbot hz)

lemma contract (p : Fin 2 → Kˣ) (P : K[X]) (hp : P.eval (p 0 : K) = (p 1 : K))
    (t : ℕ) (F : B K) (hf : ev P F ∈ pointIdeal p ^ t) :
    F ∈ J (p 0 : K) ^ t := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact extend (R := B K ⧸ (J (p 0 : K)^t)) (Ideal.Quotient.mkₐ K (J (p 0 : K)^t)) p P hp t F hf
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

def W (d : ℕ) (D : ℤ) (F : B K) :=
  ∀ k, F.coeff k ≠ 0 → ((F.coeff k).natDegree : ℤ) + (k : ℤ)*d ≤ D

lemma wadd {d : ℕ} {D : ℤ} {F G : B K} (hf : W d D F) (hg : W d D G) :
    W d D (F+G) := by
  intro k
  rw [Polynomial.coeff_add]
  intro hn
  by_cases a : F.coeff k = 0
  · rw [a,zero_add] at hn ⊢
    exact hg k hn
  by_cases b : G.coeff k = 0
  · rw [b,add_zero]
    exact hf k a
  have := natDegree_add_le (F.coeff k) (G.coeff k)
  have := hf k a
  have := hg k b
  omega

lemma wsum {ι : Type} (s : Finset ι) (G : ι → B K) (d : ℕ) (D : ℤ)
    (h : ∀ i ∈ s, W d D (G i)) : W d D (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact wadd h.1 (ih h.2)

lemma wterm (P : K[X]) (d : ℕ) (hd : P.natDegree ≤ d) (i j : ℕ) (a : K) :
    W d ((i : ℤ) + (j : ℤ)*d) (C (C a * X^i) * (X + C P)^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
    intro k hk
    cases k with
    | zero =>
      simp only [coeff_C_zero,Nat.cast_zero,zero_mul,add_zero]
      exact_mod_cast (natDegree_C_mul_le a (X^i)).trans (by simp)
    | succ k => rw [coeff_C_of_ne_zero (Nat.succ_ne_zero k)] at hk; contradiction
  | succ j ih =>
    rw [pow_succ,← mul_assoc,mul_add]
    apply wadd
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [coeff_mul_X] at hk ⊢
        push_cast
        linarith [ih k hk]
    · intro k hk
      rw [coeff_mul_C] at hk ⊢
      have h := ih k (left_ne_zero_of_mul hk)
      have := natDegree_mul_le (p := (C (C a * X^i) * (X + C P)^j : B K).coeff k) (q := P)
      push_cast
      rw [add_mul,one_mul]
      omega

lemma normal (P : K[X]) (d : ℕ) (hd : P.natDegree ≤ d) (a : Lattice 3)
    (b : Lattice n) (f : Laurent K 2)
    (hf : ∀ u ∈ f.coeff.support, ∀ i, 0 ≤ a i + rays d i ⬝ᵥ u) :
    ∃ (F : B K) (D : ℤ), W d D F ∧ ev P F = single ![a 0,a 1] 1 * f ∧
      sectionImage (rays d) a b f = M d D b (ev P F) := by
  let i := fun u : Lattice 2 => (a 0 + u 0).toNat
  let j := fun u : Lattice 2 => (a 1 + u 1).toNat
  let D := a 0 + (d : ℤ)*a 1 + a 2
  let G := fun u : Lattice 2 => C (C (f.coeff u) * X^i u) * (X + C P)^j u
  have H (u) (hu : u ∈ f.coeff.support) : (i u : ℤ) = a 0 + u 0 ∧
      (j u : ℤ) = a 1 + u 1 ∧ (i u : ℤ) + (j u : ℤ)*d ≤ D := by
    specialize hf u hu
    simp [Fin.forall_fin_succ,rays,dotProduct] at hf
    simp [i,j,Int.toNat_of_nonneg hf.1,Int.toNat_of_nonneg hf.2.1,D]
    linarith
  have e : ev P (∑ u ∈ f.coeff.support, G u) = single ![a 0,a 1] 1 * f := by
    conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have eC (q : K[X]) : ev P (C q) = aeval (U 0) q := by simp [ev]
    have eX : ev P X = U 1 - aeval (U 0) P := by simp [ev]
    simp only [G,map_mul,eC,map_pow,map_add,eX,sub_add_cancel,aeval_C,aeval_X,U,
      show algebraMap K (Laurent K 2) (f.coeff u) = single 0 _ from rfl,single_pow,single_mul_single,one_pow,mul_one,zero_add]
    congr 1
    · funext k
      fin_cases k <;> simp [(H u hu).1, (H u hu).2.1]
    · simp
  refine ⟨_,D,wsum _ G _ _ ?_,e,?_⟩
  · intro u hu k hk
    exact (wterm P d hd (i u) (j u) (f.coeff u) k hk).trans (H u hu).2.2
  rw [e,sec,M,map_mul,← mul_assoc]
  congr 1
  simp [emb]
  congr 2
  funext k
  fin_cases k <;> simp [rays,D,Matrix.vecHead,Matrix.vecTail]
  ring

variable (d : ℕ) (A : Subalgebra K (Ambient K 3 n))
lemma many (D : Fin n → ℤ) (b : Fin n → Lattice n) (f : Fin n → Laurent K 2)
    (h : ∀ i, M d (D i) (b i) (f i) ∈ A) :
    M d (∑ i, D i) (∑ i, b i) (∏ i, f i) ∈ A := by
  suffices ∀ s : Finset (Fin n), M d (∑ i ∈ s, D i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) ∈ A from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : M d 0 (0 : Lattice n) (1 : Laurent K 2) = 1 := by simpa using
      (mpow d 0 (0 : Lattice n) (1 : Laurent K 2) 0).symm
    simp [h0]
  | insert i s hi ih => simpa [hi,mm] using A.mul_mem (h i) ih

lemma ordinary (h0 : M d 1 0 1 ∈ A) (hx : M d 1 0 (U 0) ∈ A)
    (Q : K[X]) (E : ℤ) (he : (Q.natDegree : ℤ) ≤ E) : M d E 0 (aeval (U 0) Q) ∈ A := by
  have eq : Q = ∑ i ∈ Q.support, C (Q.coeff i) * X^i := Q.as_sum_support_C_mul_X_pow
  rw [eq]
  simp only [M, map_sum, Finset.mul_sum]
  apply A.sum_mem
  intro i hi
  have h := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  have hh := A.mul_mem (A.pow_mem h0 (E-i).toNat) (A.pow_mem hx i)
  rw [mpow,mpow,mm] at hh
  have e : ((E-i).toNat : ℤ) * 1 + i * 1 = E := by omega
  rw [e,one_pow,one_mul,smul_zero,smul_zero,zero_add] at hh
  rw [map_mul,aeval_C,map_pow,aeval_X,map_mul,AlgHom.commutes,map_pow]
  rw [mul_left_comm]
  exact A.mul_mem (A.algebraMap_mem _) (by simpa [M] using hh)

def e (i : Fin n) : Lattice n := Pi.single i 1
def g (x : K) : Laurent K 2 := U 0 - algebraMap K _ x

lemma generate (p : Fin n → Fin 2 → Kˣ) (P : K[X])
    (hi : Function.Injective (fun i => (p i 0 : K)))
    (hp : ∀ i, P.eval (p i 0 : K) = (p i 1 : K))
    (h0 : M d 1 0 1 ∈ A) (hx : M d 1 0 (U 0) ∈ A)
    (ht : M d d (-1) (ev P X) ∈ A)
    (he : ∀ i, M d 0 (e i) 1 ∈ A)
    (hg : ∀ i, M d 1 (-e i) (g (p i 0 : K)) ∈ A)
    (b : Lattice n) (D : ℤ) (F : B K) (hw : W d D F)
    (hf : ∀ i, ev P F ∈ pointIdeal (p i) ^ (-b i).toNat) :
    M d D b (ev P F) ∈ A := by
  have H (k) (hk : k ∈ F.support) : M d D b (ev P (C (F.coeff k) * X^k)) ∈ A := by
    let l := fun i => (-b i).toNat - k
    let L := fun i => (X - C (p i 0 : K)) ^ l i
    have Hdiv : ∏ i, L i ∣ F.coeff k := by
      apply Fintype.prod_dvd_of_coprime
      · intro i j hij
        exact (pairwise_coprime_X_sub_C hi hij).pow
      · intro i
        exact divcoeff _ _ F (contract _ P (hp i) _ F (hf i)) k
    obtain ⟨Q,hQ⟩ := Hdiv
    have hn := mem_support_iff.mp hk
    have Hdeg := hw k hn
    rw [hQ] at hn Hdeg
    have hne (i) : L i ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [natDegree_mul (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
      (right_ne_zero_of_mul hn), natDegree_prod _ _ (fun i _ => hne i)] at Hdeg
    simp only [L,natDegree_pow,natDegree_X_sub_C,mul_one,Nat.cast_add,Nat.cast_sum] at Hdeg
    let u := fun i => (b i + k).toNat
    have h1 := many d A (fun i => (l i : ℤ)) (fun i => l i • (-e i))
      (fun i => aeval (U 0) (L i)) (by
        intro i
        simpa [mpow,L,g] using A.pow_mem (hg i) (l i))
    have h2 := many d A (fun _ => 0) (fun i => u i • e i) (fun _ => 1) (by
      intro i
      simpa [mpow] using A.pow_mem (he i) (u i))
    have h3 := ordinary d A h0 hx Q (D - ∑ i, (l i : ℤ) - k*d) (by linarith)
    have h4 := A.mul_mem (A.mul_mem (A.mul_mem h1 h3) (A.pow_mem ht k)) h2
    rw [mm,mpow,mm,mm] at h4
    have eb : (∑ i, l i • (-e i)) + 0 + k • (-1 : Lattice n) + ∑ i, u i • e i = b := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply,l,u]
      omega
    rw [eb,Finset.prod_const_one,mul_one,Finset.sum_const_zero,add_zero,
      show (∑ i, (l i : ℤ)) + (D - ∑ i, (l i : ℤ) - k*d) + (k : ℤ)*d = D by ring] at h4
    have ec (q : K[X]) : ev P (C q) = aeval (U 0) q := by simp [ev]
    rw [map_mul,ec,hQ,map_mul,map_prod,map_pow]
    exact h4
  rw [F.as_sum_support_C_mul_X_pow]
  simp only [M,map_sum,Finset.mul_sum]
  exact A.sum_mem H

def ok (D : ℤ) (f : Laurent K 2) := ∀ u ∈ f.coeff.support, ∀ i,
    0 ≤ ![0,0,D] i + rays d i ⬝ᵥ u

lemma ok1 (D : ℤ) (h : 0 ≤ D) (c : K) : ok d D (single 0 c) := by
  intro u hu i
  have : u = 0 := by
    by_contra hn
    simp [hn] at hu
  subst u
  fin_cases i <;> simp [h]

lemma okx (i : ℕ) (D : ℤ) (h : (i : ℤ) ≤ D) (c : K) :
    ok d D (algebraMap K (Laurent K 2) c * U 0 ^ i) := by
  intro u hu j
  have : u = i • (Pi.single 0 1 : Lattice 2) := by
    by_contra hn
    simp [U,single_pow,Finsupp.single_apply] at hu
    apply hn
    simpa using hu.1.symm
  subst u
  fin_cases j <;> simp [rays,Matrix.vecHead,Matrix.vecTail]
  omega

lemma oksub {D : ℤ} {f g : Laurent K 2} (h : ok d D f) (j : ok d D g) : ok d D (f-g) := by
  intro u hu
  by_cases a : u ∈ f.coeff.support
  · exact h u a
  apply j
  simp at a hu ⊢
  aesop

lemma okt (P : K[X]) (hd : P.natDegree ≤ d) : ok d d (ev P X) := by
  rw [show ev P X = U 1 - aeval (U 0) P by simp [ev]]
  apply oksub
  · intro u hu i
    simp [U] at hu
    subst u
    fin_cases i <;> simp [rays]
  · rw [P.as_sum_support_C_mul_X_pow,map_sum]
    intro u hu
    simp only [Finsupp.mem_support_iff,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hu
    obtain ⟨i,hi,e'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    simp only [map_mul,aeval_C,map_pow,aeval_X] at e'
    exact okx d i d (by exact_mod_cast (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd)
      (P.coeff i) u (Finsupp.mem_support_iff.mpr e')

lemma basic (p : Fin n → Fin 2 → Kˣ) (D : ℤ) (b : Lattice n) (f : Laurent K 2)
    (h : ok d D f) (hf : ∀ i, f ∈ pointIdeal (p i) ^ (-b i).toNat) :
    M d D b f ∈ blowupCox (rays d) p :=
  Algebra.subset_adjoin ⟨_,_,_,h,hf,(sec _ _ _ _).symm⟩

lemma pm (p : Fin 2 → Kˣ) (i : Fin 2) :
    U i - algebraMap K _ (p i : K) ∈ pointIdeal p :=
  Ideal.subset_span (Set.mem_range_self i)

lemma pt (p : Fin 2 → Kˣ) (P : K[X]) (hp : P.eval (p 0 : K) = (p 1 : K)) :
    ev P X ∈ pointIdeal p := by
  rw [show ev P X = U 1 - aeval (U 0) P by simp [ev]]
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P - C (p 1 : K)) (p 0 : K) by simp [IsRoot,hp])
  have h := congrArg (aeval (U (K := K) 0)) hQ
  simp only [map_sub,aeval_C,map_mul,aeval_X] at h
  convert (pointIdeal p).sub_mem (pm p 1) ((pointIdeal p).mul_mem_right (aeval (U 0) Q) (pm p 0)) using 1
  rw [← h]
  ring

lemma fg (p : Fin n → Fin 2 → Kˣ) (P : K[X])
    (hi : Function.Injective (fun i => (p i 0 : K)))
    (hp : ∀ i, P.eval (p i 0 : K) = (p i 1 : K))
    (hd : P.natDegree ≤ d) : (blowupCox (rays d) p).FG := by
  classical
  let s : Finset (Ambient K 3 n) := {M d 1 0 1, M d 1 0 (U 0), M d d (-1) (ev P X)} ∪
    (Finset.univ.image fun i : Fin n => M d 0 (e i) 1) ∪
    (Finset.univ.image fun i : Fin n => M d 1 (-e i) (g (p i 0 : K)))
  refine ⟨s, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · intro z hz
    change z ∈ s at hz
    simp only [s,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hz
    have hu : ok d 1 (U (K := K) 0) := by simpa only [map_one,one_mul,pow_one] using okx d 1 1 (by decide) (1 : K)
    rcases hz with ((rfl|rfl|rfl)|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact basic d p _ _ _ (ok1 d _ (by decide) 1) (by simp)
    · exact basic d p _ _ _ hu (by simp)
    · exact basic d p d (-1) _ (okt d P hd) (by simpa using fun i => pt (p i) P (hp i))
    · apply basic d p 0 (e i) 1 (ok1 d 0 (by decide) 1)
      intro j
      by_cases h : j=i <;> simp [e,h]
    · apply basic d p 1 (-e i) _ (oksub d hu (ok1 d 1 (by decide) (p i 0 : K)))
      intro j
      by_cases h : j=i
      · subst j
        simpa [e,g] using pm (p i) 0
      · simp [e,h]
  · rintro _ ⟨a,b,f,hf,hj,rfl⟩
    obtain ⟨F,D,hw,heq,hs⟩ := normal P d hd a b f hf
    rw [hs]
    apply generate d _ p P hi hp
    · apply Algebra.subset_adjoin; simp [s]
    · apply Algebra.subset_adjoin; simp [s]
    · apply Algebra.subset_adjoin; simp [s]
    · intro i; apply Algebra.subset_adjoin; simp [s]
    · intro i; apply Algebra.subset_adjoin; simp [s]
    · exact hw
    · intro i
      rw [heq]
      exact Ideal.mul_mem_left _ _ (hj i)

end
end OMA_Helpers
open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434377.main) := by
  intro h
  obtain ⟨n,hn⟩ := h 2 le_rfl
  obtain ⟨K,inst,p,hg,hi⟩ := points n
  let P := Lagrange.interpolate Finset.univ (fun i => (p i 0 : K)) (fun i => (p i 1 : K))
  exact hn n le_rfl K 3 _ (fan (P.natDegree+1) (by omega)) p hg
    (fg _ p P hi (fun i => Lagrange.eval_interpolate_at_node _ hi.injOn (Finset.mem_univ i)) (by omega))
