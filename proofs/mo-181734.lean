import OMAStatements.S_mo_181734
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.MvPolynomial.Division

open OMA.S_mo_181734 MvPolynomial
namespace NodeProof

lemma pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasFiniteLocallyFreeResolution R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let P : ℕ → Type := fun
    | 0 => Fin n → R
    | 1 => LinearMap.ker f
    | _ + 2 => PUnit
  let A : ∀ i, AddCommGroup (P i) := fun
    | 0 => inferInstanceAs (AddCommGroup (Fin n → R))
    | 1 => inferInstanceAs (AddCommGroup (LinearMap.ker f))
    | _ + 2 => inferInstanceAs (AddCommGroup PUnit)
  let B : ∀ i, Module R (P i) := fun
    | 0 => inferInstanceAs (Module R (Fin n → R))
    | 1 => inferInstanceAs (Module R (LinearMap.ker f))
    | _ + 2 => inferInstanceAs (Module R PUnit)
  have C : ∀ i, Module.Projective R (P i) := fun
    | 0 => inferInstanceAs (Module.Projective R (Fin n → R))
    | 1 => inferInstanceAs (Module.Projective R (LinearMap.ker f))
    | _ + 2 => inferInstanceAs (Module.Projective R PUnit)
  have D : ∀ i, Module.Finite R (P i) := fun
    | 0 => inferInstanceAs (Module.Finite R (Fin n → R))
    | 1 => inferInstanceAs (Module.Finite R (LinearMap.ker f))
    | _ + 2 => inferInstanceAs (Module.Finite R PUnit)
  let d : ∀ i, P (i+1) →ₗ[R] P i := fun
    | 0 => (LinearMap.ker f).subtype
    | _ + 1 => 0
  refine ⟨1, P, A, B, C, D, f, d, hf, Submodule.range_subtype _, ?_, ?_⟩
  · rintro (_|i)
    · exact (LinearMap.range_zero).trans (Submodule.ker_subtype _).symm
    · have : Subsingleton (P (i+1+1)) := inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
  · rintro (_|_|i) h
    · omega
    · omega
    · exact inferInstanceAs (Subsingleton PUnit)

section
variable {R : Type} [CommRing R] {a b : R}

def DividesKer (a b : R) (M : Type) [AddCommGroup M] [Module R M] :=
  ∀ m : M, a • m = 0 → ∃ t : M, b • t = m

lemma proj (h : DividesKer a b R) (P : Type) [AddCommGroup P] [Module R P]
    [hp : Module.Projective R P] : DividesKer a b P := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hp
  intro m hm
  have he : a • s m = 0 := by rw [← map_smul, hm, map_zero]
  have hw (i : P) : ∃ t : R, b • t = s m i ∧ (s m i = 0 → t = 0) := by
    by_cases hi : s m i = 0
    · exact ⟨0, by rw [smul_zero, hi], fun _ => rfl⟩
    obtain ⟨t, ht⟩ := h (s m i) (DFunLike.congr_fun he i)
    exact ⟨t, ht, fun e => (hi e).elim⟩
  choose t ht hz using hw
  let v := Finsupp.onFinset (s m).support t (fun i hi =>
    Finsupp.mem_support_iff.mpr (mt (hz i) hi))
  have hv : b • v = s m := by
    ext i
    exact ht i
  refine ⟨Finsupp.linearCombination R (id : P → P) v, ?_⟩
  rw [← map_smul, hv]
  exact DFunLike.congr_fun hs m

def Good {P M : Type} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (a b : R) (f : P →ₗ[R] M) :=
  ∀ m : P, a • f m = 0 → ∃ t : P, b • f t = f m

lemma descend {Q P M : Type} [AddCommGroup Q] [Module R Q] [AddCommGroup P]
    [Module R P] [Module.Projective R P] [AddCommGroup M] [Module R M]
    (hab : b * a = 0) (ha : DividesKer a b R)
    (f : P →ₗ[R] M) (g : Q →ₗ[R] P) (ex : LinearMap.range g = LinearMap.ker f)
    (hg : Good b a g) : Good a b f := by
  intro m hm
  obtain ⟨u, hu⟩ : a • m ∈ LinearMap.range g := by
    rw [ex, LinearMap.mem_ker, map_smul, hm]
  obtain ⟨v, hv⟩ := hg u (by rw [hu, ← mul_smul, hab, zero_smul])
  obtain ⟨t, ht⟩ := proj ha P (m - g v) (by rw [smul_sub, hv, hu, sub_self])
  have hzero : f (g v) = 0 :=
    LinearMap.mem_ker.mp (ex ▸ (show g v ∈ LinearMap.range g from ⟨v,rfl⟩))
  exact ⟨t, by rw [← map_smul, ht, map_sub, hzero, sub_zero]⟩

lemma resolve {M : Type} [AddCommGroup M] [Module R M] (hab : a * b = 0)
    (ha : DividesKer a b R) (hb : DividesKer b a R)
    (h : HasFiniteProjectiveResolution R M) : DividesKer a b M := by
  obtain ⟨n,P,A,B,C,f,d,hf,h0,hd,hn⟩ := h
  have step (j i : ℕ) (hi : n < i + 1 + j) : Good a b (d i) ∧ Good b a (d i) := by
    induction j generalizing i with
    | zero =>
      have := hn (i+1) hi
      constructor <;> intro m hm <;>
        exact ⟨0, by rw [Subsingleton.elim m 0, map_zero, smul_zero]⟩
    | succ j ih =>
      obtain ⟨u,v⟩ := ih (i+1) (by omega)
      exact ⟨descend (by rwa [mul_comm]) ha _ _ (hd i) v, descend hab hb _ _ (hd i) u⟩
  intro m hm
  obtain ⟨t, rfl⟩ := hf m
  obtain ⟨v,hv⟩ := descend (by rwa [mul_comm]) ha f _ h0 (step n 0 (by omega)).2 t hm
  exact ⟨f v,hv⟩
end

section
variable {S R : Type} [CommRing S] [IsDomain S] [CommRing R]
    (F : S →+* R) (sur : Function.Surjective F) {x y : S}

include sur in
lemma ann (hx : x ≠ 0) (ker : ∀ t, F t = 0 ↔ x * y ∣ t) :
    DividesKer (F x) (F y) R := by
  intro r hr
  obtain ⟨t,rfl⟩ := sur r
  obtain ⟨u,hu⟩ := (ker (x*t)).mp (by rw [map_mul]; exact hr)
  rw [mul_assoc] at hu
  exact ⟨F u, by rw [smul_eq_mul, ← map_mul, mul_left_cancel₀ hx hu]⟩

omit [IsDomain S] in
include sur in
lemma mem (ker : ∀ t, F t = 0 → x ∣ t) (t : S) :
    F t ∈ Ideal.span {F x} ↔ x ∣ t := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨u,rfl⟩ := sur r
    have h := ker (t - x*u) (by rw [map_sub, map_mul, hr, sub_self])
    exact (dvd_sub_left (dvd_mul_right x u)).mp h
  · exact fun h => map_dvd F h

omit [IsDomain S] in
include sur in
lemma primeSpan (hx : Prime x) (ker : ∀ t, F t = 0 → x ∣ t) :
    (Ideal.span {F x}).IsPrime := by
  constructor
  · intro ht
    exact hx.not_isUnit (isUnit_of_dvd_one ((mem F sur ker 1).mp (by rw [ht]; trivial)))
  · intro u v
    obtain ⟨s,rfl⟩ := sur u
    obtain ⟨t,rfl⟩ := sur v
    rw [← map_mul, mem F sur ker, mem F sur ker, mem F sur ker]
    exact hx.dvd_or_dvd

end

lemma properties {R : Type} [CommRing R] (p q m : Ideal R)
    (hp : p.IsPrime) (hq : q.IsPrime) (pm : p ≤ m) (qm : q ≤ m)
    (hm : (1 : R) ∉ m) (h : p ⊓ q = ⊥) :
    IsReduced R ∧ ∀ e : R, e * e = e → e = 0 ∨ e = 1 := by
  have zero (r : R) (u : r ∈ p) (v : r ∈ q) : r = 0 := by
    have w : r ∈ p ⊓ q := ⟨u,v⟩
    rwa [h, Ideal.mem_bot] at w
  refine ⟨⟨?_⟩, ?_⟩
  · rintro r ⟨n,hn⟩
    exact zero r (hp.mem_of_pow_mem n (by rw [hn]; exact p.zero_mem))
      (hq.mem_of_pow_mem n (by rw [hn]; exact q.zero_mem))
  · intro e he
    have he' : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    have bad (u : e ∈ m) (v : e - 1 ∈ m) : False :=
      hm (by simpa using m.sub_mem u v)
    rcases hp.mem_or_mem (show e * (e-1) ∈ p by rw [he']; exact p.zero_mem) with u|u <;>
      rcases hq.mem_or_mem (show e * (e-1) ∈ q by rw [he']; exact q.zero_mem) with v|v
    · exact Or.inl (zero e u v)
    · exact (bad (pm u) (qm v)).elim
    · exact (bad (qm v) (pm u)).elim
    · exact Or.inr (sub_eq_zero.mp (zero _ u v))

lemma obstruct {R : Type} [CommRing R] {a b : R} {m : Ideal R}
    (hab : a * b = 0) (ha : DividesKer a b R) (hb : DividesKer b a R)
    (am : a ∈ m) (bm : b ∈ m) (hm : (1 : R) ∉ m) :
    ¬ HasFiniteProjectiveResolution R (R ⧸ m) := by
  intro h
  have kill (r : R) (hr : r ∈ m) (z : R ⧸ m) : r • z = 0 := by
    change Ideal.Quotient.mk m r * z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  obtain ⟨t,ht⟩ := resolve hab ha hb h 1 (kill a am 1)
  rw [kill b bm] at ht
  exact hm (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one, ht]))

end NodeProof

open NodeProof

theorem OMA.solution : type_of% @OMA.S_mo_181734.main := by
  refine ⟨pid, ?_⟩
  intro k _
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  let I := Ideal.span ({x*y} : Set (MvPolynomial (Fin 2) k))
  let F := Ideal.Quotient.mk I
  have sur : Function.Surjective F := Ideal.Quotient.mk_surjective
  have ker (t) : F t = 0 ↔ x*y ∣ t :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have kx (t) (ht : F t = 0) : x ∣ t := dvd_trans (dvd_mul_right x y) ((ker t).mp ht)
  have ky (t) (ht : F t = 0) : y ∣ t := dvd_trans (dvd_mul_left y x) ((ker t).mp ht)
  have hx : Prime x := X_prime
  have hy : Prime y := X_prime
  have nd : ¬ x ∣ y := fun h => (by decide : (0 : Fin 2) ≠ 1) (X_dvd_X.mp h)
  let p := Ideal.span ({F x} : Set (NodalCurveRing k))
  let q := Ideal.span ({F y} : Set (NodalCurveRing k))
  let m := nodalMaximalIdeal k
  have hp : p.IsPrime := primeSpan F sur hx kx
  have hq : q.IsPrime := primeSpan F sur hy ky
  have ne : p ≠ q := by
    intro e
    apply nd
    apply (NodeProof.mem F sur kx y).mp
    change F y ∈ p
    rw [e]
    exact Ideal.subset_span (Set.mem_singleton _)
  have inter : p ⊓ q = ⊥ := by
    apply eq_bot_iff.mpr
    intro r hr
    obtain ⟨t,rfl⟩ := sur r
    have u := (NodeProof.mem F sur kx t).mp hr.1
    obtain ⟨s,rfl⟩ := (NodeProof.mem F sur ky t).mp hr.2
    obtain ⟨v,hv⟩ := (hx.dvd_or_dvd u).resolve_left nd
    rw [Ideal.mem_bot, ker]
    exact ⟨v, by rw [hv, ← mul_assoc, mul_comm y x]⟩
  have am : F x ∈ m := Ideal.subset_span (Set.mem_insert _ _)
  have bm : F y ∈ m := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hm : (1 : NodalCurveRing k) ∉ m := by
    let E : NodalCurveRing k →+* k := Ideal.Quotient.lift I constantCoeff
      (by
        intro t ht
        obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp ht
        rw [hv]
        simp [x])
    have sub : m ≤ RingHom.ker E := by
      apply Ideal.span_le.mpr
      rintro t (rfl|ht)
      · change constantCoeff x = 0
        simp [x]
      · rw [Set.mem_singleton_iff] at ht
        subst t
        change constantCoeff y = 0
        simp [y]
    intro h
    exact one_ne_zero ((map_one E).symm.trans (RingHom.mem_ker.mp (sub h)))
  obtain ⟨red,idem⟩ := properties p q m hp hq
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr am)
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr bm) hm inter
  refine ⟨red, ⟨p,q,hp,hq,ne,inter⟩, idem, inferInstance, ?_⟩
  exact obstruct (by rw [← map_mul, ker]) (ann F sur hx.ne_zero ker)
    (ann F sur hy.ne_zero (by intro t; rw [mul_comm y x, ker])) am bm hm
