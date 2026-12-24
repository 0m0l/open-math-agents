import OMAStatements.S_mo_345199
theorem torsion_rec {G : Type} [AddCommGroup G] (w : ℕ → G) (k : ℕ)
    (hend : w (k+1) = 0)
    (h : ∀ i ≤ k, w (i+1) = w i + w i - (if i = 0 then 0 else w (i-1))) :
    (k+2) • w 0 = 0 := by
  have step : ∀ i ≤ k, w (i+1) = w i + w 0 := by
    intro i
    induction i with
    | zero => intro hi; simpa using h 0 hi
    | succ i ih =>
      intro hi
      rw [h _ hi, if_neg (Nat.succ_ne_zero i), Nat.succ_sub_one, ih (by omega)]
      abel
  have lin : ∀ i ≤ k+1, w i = (i+1) • w 0 := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ i ih =>
      intro hi
      rw [step i (by omega), ih (by omega), succ_nsmul (w 0) (i+1)]
  exact (lin (k+1) le_rfl).symm.trans hend

theorem no_fin_primes {R : Type} [CommRing R] (s : Set (Ideal R)) (hf : s.Finite)
    (hp : ∀ I ∈ s, I.IsPrime)
    (h : ∀ p : ℕ, p.Prime → ∃ I ∈ s, (p : R) ∈ I) : False := by
  classical
  have hh : ∀ p : Nat.Primes, ∃ I : s, (p.val : R) ∈ I.val := by
    intro p
    obtain ⟨I, hI, hm⟩ := h p.val p.property
    exact ⟨⟨I, hI⟩, hm⟩
  choose f hf' using hh
  let : Finite s := hf.to_subtype
  apply not_injective_infinite_finite f
  intro p q he
  apply Subtype.ext
  by_contra hn
  have hc := (Nat.coprime_primes p.property q.property).mpr hn
  let : (f p).val.IsPrime := hp _ (f p).property
  apply Ideal.IsPrime.notMem_of_isCoprime_of_mem (I := (f p).val) (hc.cast (R := R)) (hf' p)
  rw [he]
  exact hf' q
open OMA.S_mo_345199
open GrLC Polynomial
noncomputable section
namespace ExLC
abbrev B := Polynomial (Polynomial ℤ)
local instance : Semiring B := (inferInstance : CommRing B).toCommSemiring.toSemiring
local instance : Ring B := (inferInstance : CommRing B).toRing
def u : B := X
def v : B := C X
abbrev T := Idx 3 1
abbrev F := GrLC.Free B 3 1
def idx (a b c : ℕ) : T := (0, ![a,b,c])
def e (a b c : ℕ) : F := Finsupp.single (idx a b c) 1
abbrev D : Data B 3 where
  rank := fun _ => 1
  deg := fun k _ => 2 * (k : ℤ)
  col := fun _ _ => [(u^2,idx 2 0 0), (-(u*v),idx 1 1 0),
    (-(u*v),idx 1 1 0), (v^2,idx 0 2 0)]
  homogeneous := by
    intro k l t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> simp [idx, Fin.sum_univ_succ] <;> ring

lemma allIdx (t : T) : ∃ a b c, t = idx a b c := by
  refine ⟨t.2 0,t.2 1,t.2 2,Prod.ext (Subsingleton.elim ..) ?_⟩
  funext i
  fin_cases i <;> rfl

def rel (a b c : ℕ) : F :=
  (if 2 ≤ a then u^2 • e (a-2) b c else 0) +
  ((if 1 ≤ a ∧ 1 ≤ b then -(u*v) • e (a-1) (b-1) c else 0) +
  ((if 1 ≤ a ∧ 1 ≤ b then -(u*v) • e (a-1) (b-1) c else 0) +
  (if 2 ≤ b then v^2 • e a (b-2) c else 0)))

lemma col_eq (a b c : ℕ) : inverseCol D 0 (idx a b c) = rel a b c := by
  have le (i j : ℕ) : ![i,j,0] ≤ ![a,b,c] ↔ i ≤ a ∧ j ≤ b := by
    simp [Pi.le_def, Fin.forall_fin_succ]
  simp [inverseCol, D, idx, rel, e, le, List.sum_cons, Finsupp.smul_single]

abbrev L := LinearMap.range (differential D 0)
abbrev QuotB {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p : Submodule R M) := M ⧸ p
abbrev Q := QuotB (R := B) (M := F) L
abbrev q : F →ₗ[B] Q := L.mkQ

lemma rel_mem (a b c : ℕ) : rel a b c ∈ L := by
  refine ⟨Finsupp.single (idx a b c) 1, ?_⟩
  rw [differential, Finsupp.linearCombination_single, one_smul, col_eq]

lemma L_eq : L = Submodule.span B (Set.range (inverseCol D 0)) :=
  Finsupp.range_linearCombination _

def S (n : ℤ) : Submodule B F := slice D 0 n
abbrev H (n : ℤ) : Submodule B Q := (S n).map q
lemma comp_eq (n : ℤ) : component D 0 n = H n := by
  unfold component
  rw [show cycles D 0 = ⊤ from rfl, inf_eq_left.mpr le_top]
  rfl

def up : F →ₗ[B] F :=
  Finsupp.linearCombination B fun t : T => e (t.2 0) (t.2 1) (t.2 2 + 1)
def dn : F →ₗ[B] F :=
  Finsupp.linearCombination B fun t : T =>
    if t.2 2 = 0 then 0 else e (t.2 0) (t.2 1) (t.2 2 - 1)

@[simp] lemma up_e (a b c : ℕ) : up (e a b c) = e a b (c+1) := by
  unfold up e
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

@[simp] lemma dn_e (a b c : ℕ) : dn (e a b (c+1)) = e a b c := by
  unfold dn e
  rw [Finsupp.linearCombination_single, one_smul]
  exact if_neg (Nat.succ_ne_zero c)

@[simp] lemma dn_zero (a b : ℕ) : dn (e a b 0) = 0 := by
  unfold dn e
  rw [Finsupp.linearCombination_single, one_smul]
  exact if_pos rfl

lemma preserves (f : F →ₗ[B] F) (h : ∀ a b c, f (rel a b c) ∈ L) :
    L ≤ L.comap f := by
  conv => lhs; rw [L_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  obtain ⟨a,b,c,rfl⟩ := allIdx t
  rw [col_eq]
  exact h a b c

lemma upL : L ≤ L.comap up := by
  apply preserves
  intro a b c
  convert rel_mem a b (c+1) using 1
  simp [rel, apply_ite up]

lemma dnL : L ≤ L.comap dn := by
  apply preserves
  intro a b c
  cases c with
  | zero => simp [rel, apply_ite dn]
  | succ c =>
    convert rel_mem a b c using 1
    simp [rel, apply_ite dn]

def U : Q →ₗ[B] Q := L.mapQ L up upL
def V : Q →ₗ[B] Q := L.mapQ L dn dnL

lemma Uinj : Function.Injective U := by
  have hu : dn.comp up = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro t d
    obtain ⟨a,b,c,rfl⟩ := allIdx t
    rw [show Finsupp.single (idx a b c) d = d • e a b c by simp [e,Finsupp.smul_single]]
    simp
  apply Function.LeftInverse.injective (g := V)
  intro y
  obtain ⟨x,rfl⟩ := L.mkQ_surjective y
  exact congrArg q (DFunLike.congr_fun hu x)

lemma e_mem (a b c : ℕ) (n : ℤ) (h : -3 - ((a:ℤ)+b+c) = n) : e a b c ∈ S n := by
  apply Submodule.subset_span
  exact ⟨idx a b c, by simp [D,idx, Fin.sum_univ_succ]; omega, rfl⟩

lemma upH (n : ℤ) : ∀ x ∈ H n, U x ∈ H (n-1) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨up x, ?_, rfl⟩
  suffices S n ≤ (S (n-1)).comap up from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨a,b,c,rfl⟩ := allIdx t
  simp [D,idx, Fin.sum_univ_succ] at ht
  change up (e a b c) ∈ S (n-1)
  rw [up_e]
  apply e_mem
  omega

lemma incr : increasing (primes D 0) := by
  refine ⟨0, fun n _ => ?_⟩
  unfold primes
  rw [comp_eq, comp_eq]
  let f : H n →ₗ[B] H (n-1) := (U.comp (H n).subtype).codRestrict _ fun x => upH n x x.property
  intro I hi
  exact IsAssociatedPrime.map_of_injective f hi fun x y h =>
    Subtype.ext (Uinj (congrArg Subtype.val h))

lemma fin (n : ℤ) : (primes D 0 n).Finite := by
  unfold primes
  rw [comp_eq]
  have h : (S n).FG := by
    apply Submodule.fg_span
    let m := (-n).toNat + 1
    let f : Fin m × Fin m × Fin m → F := fun t => e t.1 t.2.1 t.2.2
    apply (Set.finite_range f).subset
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨a,b,c,rfl⟩ := allIdx t
    simp [D,idx, Fin.sum_univ_succ] at ht
    exact ⟨(⟨a,by unfold m; omega⟩,⟨b,by unfold m; omega⟩,⟨c,by unfold m; omega⟩), rfl⟩
  let : Module.Finite B (H n) := Module.Finite.iff_fg.mpr (h.map q)
  exact associatedPrimes.finite _ _

def z (a b c : ℕ) : Q := (u^(b+1)*v^(a+1)) • q (e a b c)

set_option maxHeartbeats 600000 in
lemma recZ (a b c : ℕ) :
    (if b = 0 then 0 else z (a+1) (b-1) c) =
      z a b c + z a b c - (if a = 0 then 0 else z (a-1) (b+1) c) := by
  have h : q (rel (a+1) (b+1) c) = 0 :=
    (Submodule.Quotient.mk_eq_zero L).mpr (rel_mem ..)
  have hu : u^b * v^a * u^2 = u^(b+1+1) * v^a := by ring
  have hv : u^b * v^a * v^2 = u^b * v^(a+1+1) := by ring
  have hm : u^b * v^a * (u*v) = u^(b+1) * v^(a+1) := by ring
  have hh : (u^b * v^a) • q (rel (a+1) (b+1) c) = 0 := by rw [h,smul_zero]
  simp only [rel, map_add, apply_ite q, map_zero, map_smul, smul_add,
    smul_ite_zero, ← mul_smul, hu, hv, mul_neg, hm] at hh
  simp only [neg_smul] at hh
  have key : (if a = 0 then 0 else z (a-1) (b+1) c) +
      (-z a b c + (-z a b c + (if b = 0 then 0 else z (a+1) (b-1) c))) = 0 := by
    have h2 (i : ℕ) : 2 ≤ i+1 ↔ ¬ i = 0 := by omega
    simp only [h2, show 1 ≤ a+1 ∧ 1 ≤ b+1 by omega, true_and, if_true, ite_not,
      Nat.add_sub_cancel, show a+1-2 = a-1 by omega,
      show b+1-2 = b-1 by omega] at hh
    cases a <;> cases b <;>
      simpa only [z, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] using hh
  rw [← sub_eq_zero]
  convert key using 1
  abel

lemma killed (k c : ℕ) : (k+2) • z 0 k c = 0 := by
  let w := fun i : ℕ => if i ≤ k then z i (k-i) c else 0
  have hw : w 0 = z 0 k c := by simp [w]
  rw [← hw]
  apply torsion_rec w k (by simp [w])
  intro i hi
  have h := recZ i (k-i) c
  have h1 : w (i+1) = (if k-i = 0 then 0 else z (i+1) (k-i-1) c) := by
    unfold w
    split_ifs <;> first | rfl | omega
  rw [h1, h, show w i = z i (k-i) c from if_pos hi]
  by_cases h0 : i = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, show w (i-1) = z (i-1) (k-i+1) c by
          unfold w; rw [if_pos (by omega), show k-(i-1) = k-i+1 by omega]]

/-- On the diagonal a+b=k take the coefficient of u^(b+1)v^(a+1)
with weight a+1, reduced modulo k+2. -/
def test (k a b : ℕ) : B →ₗ[ℤ] ZMod (k+2) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun d => if a+b = k then
      ((a:ZMod (k+2))+1) * ((d.coeff (b+1)).coeff (a+1) : ℤ) else 0
    map_zero' := by simp
    map_add' := by intro x y; by_cases h : a+b = k <;> simp [h, mul_add] }

def phi (k : ℕ) : F →ₗ[ℤ] ZMod (k+2) :=
  Finsupp.lsum ℤ (fun t : T => test k (t.2 0) (t.2 1))

lemma phi_e (k a b c : ℕ) (d : B) : phi k (d • e a b c) =
    if a+b = k then ((a:ZMod (k+2))+1) * ((d.coeff (b+1)).coeff (a+1) : ℤ) else 0 := by
  rw [e, Finsupp.smul_single, smul_eq_mul, mul_one, phi, Finsupp.lsum_single]
  rfl

set_option maxHeartbeats 600000 in
lemma check_rel (k a b c : ℕ) (d : B) : phi k (d • rel a b c) = 0 := by
  have hp : ((k:ZMod (k+2)) + 2) = 0 := by exact_mod_cast ZMod.natCast_self (k+2)
  have hu (x : B) (i : ℕ) : (x * u^2).coeff (i+1+1) = x.coeff i := by
    rw [u,pow_two,← mul_assoc,coeff_mul_X,coeff_mul_X]
  have hv (x : B) (i j : ℕ) :
      ((x * v^2).coeff i).coeff (j+1+1) = (x.coeff i).coeff j := by
    rw [v,pow_two,← mul_assoc,coeff_mul_C,coeff_mul_C,coeff_mul_X,coeff_mul_X]
  have huv (x : B) (i j : ℕ) :
      ((x * -(u*v)).coeff (i+1)).coeff (j+1) = - (x.coeff i).coeff j := by
    rw [u,v,mul_neg,← mul_assoc,coeff_neg,coeff_mul_C,coeff_mul_X,coeff_neg,coeff_mul_X]
  have hu0 (x : B) : (x * u^2).coeff 1 = 0 := by
    simp [u, pow_two, ← mul_assoc, coeff_mul_X]
  have hv0 (x : B) (i : ℕ) : ((x * v^2).coeff i).coeff 1 = 0 := by
    simp [v, pow_two, ← mul_assoc, coeff_mul_C, coeff_mul_X]
  have firstTerm (i j : ℕ) :
      phi k (d • (if 2 ≤ i+1 then u^2 • e (i+1-2) (j+1) c else 0)) =
      if i+j = k then (i : ZMod (k+2)) * ((d.coeff j).coeff i : ℤ) else 0 := by
    cases i with
    | zero => simp
    | succ i =>
      rw [if_pos (by omega), ← mul_smul, phi_e, hu]
      simp [Nat.add_right_comm]
      rw [Nat.add_assoc]
  have lastTerm (i j : ℕ) :
      phi k (d • (if 2 ≤ j+1 then v^2 • e (i+1) (j+1-2) c else 0)) =
      if i+j = k then ((i : ZMod (k+2))+2) * ((d.coeff j).coeff i : ℤ) else 0 := by
    cases j with
    | zero =>
      by_cases h : i = k
      · subst i; simp [hp]
      · simp [h]
    | succ j =>
      rw [if_pos (by omega), ← mul_smul, phi_e, hv]
      simp [add_assoc, one_add_one_eq_two]
      rw [Nat.add_comm 1 j]
  cases a with
  | zero =>
    simp only [rel, smul_add, map_add, smul_ite_zero, apply_ite (phi k), ← mul_smul,
      phi_e, hv0]
    simp
  | succ a =>
    cases b with
    | zero =>
      simp only [rel, smul_add, map_add, smul_ite_zero, apply_ite (phi k), ← mul_smul,
        phi_e, hu0]
      simp
    | succ b =>
      rw [rel, smul_add, smul_add, smul_add, map_add, map_add, map_add,
          firstTerm, lastTerm, if_pos (show 1 ≤ a+1 ∧ 1 ≤ b+1 by omega), ← mul_smul, phi_e, huv]
      simp only [Nat.succ_sub_one, Int.cast_neg]
      split <;> ring

lemma phi_L (k : ℕ) (x : F) (hx : x ∈ L) : phi k x = 0 := by
  rw [L_eq] at hx
  suffices ∀ d : B, phi k (d • x) = 0 by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    obtain ⟨a,b,c,rfl⟩ := allIdx t
    rw [col_eq]
    exact check_rel k a b c
  | zero => simp
  | add x y _ _ h g => intro d; rw [smul_add,map_add,h,g,add_zero]
  | smul a x _ h => intro d; rw [← mul_smul]; exact h _

lemma nz (k c : ℕ) : z 0 k c ≠ 0 := by
  intro hz
  unfold z at hz
  rw [← map_smul] at hz
  have h := phi_L k _ ((Submodule.Quotient.mk_eq_zero L).mp hz)
  rw [phi_e] at h
  let : Fact (1 < k+2) := ⟨by omega⟩
  simp [u,v] at h

lemma prime_of_torsion {R M : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] (N : Submodule R M) (p : ℕ) (y : M)
    (hy : y ∈ N) (hne : y ≠ 0) (ht : p • y = 0) :
    ∃ I ∈ associatedPrimes R N, (p:R) ∈ I := by
  let x : N := ⟨y,hy⟩
  have hx : x ≠ 0 := fun he => hne (congrArg Subtype.val he)
  have hz : (p:R) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Subtype.ext ht
  have h : (p:R) ∈ ⋃ I ∈ associatedPrimes R N, (I : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨x,hx,hz⟩
  simpa only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] using h

lemma occurs (k c : ℕ) :
    ∃ I ∈ primes D 0 (-3 - ((k:ℤ)+c)), ((k+2:ℕ):B) ∈ I := by
  let n : ℤ := -3 - ((k:ℤ)+c)
  unfold primes
  rw [comp_eq]
  have hm : z 0 k c ∈ H n := by
    apply Submodule.smul_mem
    exact ⟨_, e_mem 0 k c n (by unfold n; omega), rfl⟩
  exact prime_of_torsion (H n) (k+2) _ hm (nz k c) (killed k c)

lemma unstable : ¬ stable (primes D 0) := by
  rintro ⟨N,h⟩
  have same : ∀ t : ℕ, primes D 0 (N-t) = primes D 0 N := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N - (↑(t+1) : ℤ) = N-t-1 by omega, ← h _ (by omega), ih]
  apply no_fin_primes _ (fin N) (fun I hi => IsAssociatedPrime.isPrime hi)
  intro p hp
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p = k+2 := ⟨p-2, by have := hp.two_le; omega⟩
  subst p
  let c := (-N).toNat
  have eq : -3 - ((k:ℤ)+c) = N - ((N+3+k+c).toNat : ℤ) := by unfold c; omega
  have ht := occurs k c
  rw [eq, same] at ht
  exact ht
end ExLC
end

theorem OMA.solution : type_of% @OMA.S_mo_345199.main :=
  ⟨ExLC.B, inferInstance, inferInstance, 3, 3, 0, ExLC.D, rfl,
    fun _ h => (Nat.not_lt_zero _ h).elim, ExLC.incr, ExLC.unstable⟩
