import OMAStatements.S_mo_383584
import Mathlib

open OMA.S_mo_383584
namespace HC

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

abbrev C (k A : Type*) [Field k] [Ring A] [Algebra k A] (n : ℕ) :=
  MultilinearMap k (fun _ : Fin n => A) A

abbrev F (A : Type*) := (ℕ → A) → A

variable {m n : ℕ} {f g h u : F A}

def ev (a : C k A n) : F A := fun x => a (fun i => x i.val)

def sh (m : ℕ) (x : ℕ → A) := fun j => x (m+j)

def P (m : ℕ) (f g : F A) : F A := fun x => f x * g (sh m x)

def fc (i : ℕ) (x : ℕ → A) := fun j =>
  if j < i then x j else if j = i then x i * x (i+1) else x (j+1)

def d (n : ℕ) (f : F A) : F A := fun x =>
  x 0 * f (sh 1 x) +
  ∑ i ∈ Finset.range n, ((-1 : ℤ)^(i+1)) • f (fc i x) +
  ((-1 : ℤ)^(n+1)) • (f x * x n)

lemma cup (a : C k A m) (b : C k A n) :
    ev (hochschildCup a b) = P m (ev a) (ev b) := rfl

lemma castEv (a : C k A m) (e : m = n) :
    ev (a.domDomCongr (finCongr e)) = ev a := by
  subst n
  rfl

lemma test (a b : (Fin n → A) → A)
    (e : ∀ x : ℕ → A, a (fun i => x i.val) = b (fun i => x i.val)) : a = b := by
  funext y
  simpa using e (fun j => if hj : j < n then y ⟨j,hj⟩ else 0)

lemma diff (a : C k A n) (x : ℕ → A) :
    hochschildDiff (fun y => a y) (fun i => x i.val) = d n (ev a) x := by
  unfold hochschildDiff d
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [ev, sh, Nat.add_comm 1]
  rfl

lemma coc (a : C k A n) : IsHochschildCocycle a ↔ d n (ev a) = 0 := by
  constructor
  · intro e
    funext x
    rw [← diff, show hochschildDiff (fun y => a y) = 0 from e]
    rfl
  · intro e
    exact test _ _ fun x => by rw [diff, e]; rfl

lemma assoc (m n : ℕ) (f g h : F A) :
    P (m+n) (P m f g) h = P m f (P n g h) := by
  funext x
  simp only [P, mul_assoc]
  have e : sh (m+n) x = sh n (sh m x) := by
    funext j
    simp [sh, Nat.add_assoc]
  rw [e]

def R (k : Type*) [Field k] [Algebra k A] (n : ℕ) (f : F A) :=
  ∃ a : C k A n, ev a = f

lemma deriv (hf : R k m f) (n : ℕ) (g : F A) :
    d (m+n) (P m f g) = P (m+1) (d m f) g + (-1 : ℤ)^m • P m f (d n g) := by
  funext x
  have l (i : ℕ) (hi : i ∈ Finset.range m) : sh m (fc i x) = sh (m+1) x := by
    funext j
    simp only [sh, fc, Finset.mem_range] at *
    rw [if_neg (by omega), if_neg (by omega), show m+j+1=m+1+j by omega]
  have r (i : ℕ) : sh m (fc (m+i) x) = fc i (sh m x) := by
    funext j
    simp [sh, fc, Nat.add_assoc]
  have t : sh m (sh 1 x) = sh (m+1) x := by
    funext j
    simp [sh, Nat.add_assoc, Nat.add_left_comm]
  have v : sh 1 (sh m x) = sh (m+1) x := by
    funext j
    simp [sh, Nat.add_assoc]
  have w (i : ℕ) : f (fc (m+i) x) = f x := by
    obtain ⟨a,rfl⟩ := hf
    apply congrArg a
    funext j
    simp [fc, show j.val < m+i by omega]
  simp only [d, P, Pi.add_apply, Pi.smul_apply, Finset.sum_range_add, t, v,
    add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  simp_rw [w, r, ← pow_add]
  have L : (∑ i ∈ Finset.range m, ((-1 : ℤ)^(i+1)) • (f (fc i x) * g (sh m (fc i x)))) =
      ∑ i ∈ Finset.range m, ((-1 : ℤ)^(i+1)) • (f (fc i x) * g (sh (m+1) x)) :=
    Finset.sum_congr rfl fun i hi => by rw [l i hi]
  rw [L, pow_succ (-1 : ℤ) m]
  simp only [mul_neg_one, neg_smul, mul_assoc, Nat.add_assoc, sh]
  abel

structure Z (k : Type*) [Field k] [Algebra k A] (n : ℕ) (f : F A) : Prop where
  rep : R k n f
  cl : d n f = 0

def B (k : Type*) [Field k] [Algebra k A] (n : ℕ) (f g : F A) :=
  ∃ a : F A, R k (n-1) a ∧ d (n-1) a = f - g

lemma R.add (a : R k n f) (b : R k n g) : R k n (f+g) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x+y,rfl⟩

lemma R.neg (a : R k n f) : R k n (-f) := by
  obtain ⟨x,rfl⟩ := a
  exact ⟨-x,rfl⟩

lemma R.prod (a : R k m f) (b : R k n g) : R k (m+n) (P m f g) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨hochschildCup x y,rfl⟩

lemma da (n : ℕ) (f g : F A) : d n (f+g) = d n f + d n g := by
  funext x
  simp [d, add_mul, mul_add, smul_add, Finset.sum_add_distrib]
  abel

lemma dn (n : ℕ) (f : F A) : d n (-f) = -d n f := by
  funext x
  simp [d, Finset.sum_neg_distrib]
  abel

lemma pl (m : ℕ) (f g h : F A) : P m (f+g) h = P m f h + P m g h := by
  funext x
  simp [P, add_mul]

lemma pr (m : ℕ) (f g h : F A) : P m f (g+h) = P m f g + P m f h := by
  funext x
  simp [P, mul_add]

lemma zl (m : ℕ) (f : F A) : P m 0 f = 0 := by
  funext x
  simp [P]

lemma zr (m : ℕ) (f : F A) : P m f 0 = 0 := by
  funext x
  simp [P]

lemma ol (f : F A) : P 0 1 f = f := by
  funext x
  have e : sh 0 x = x := by funext i; simp [sh]
  simp [P,e]

lemma orr (m : ℕ) (f : F A) : P m f 1 = f := by
  funext x
  simp [P]

lemma Z.add (a : Z k n f) (b : Z k n g) : Z k n (f+g) :=
  ⟨a.rep.add b.rep, by rw [da,a.cl,b.cl,add_zero]⟩

lemma Z.prod (a : Z k m f) (b : Z k n g) : Z k (m+n) (P m f g) :=
  ⟨a.rep.prod b.rep, by rw [deriv a.rep,a.cl,b.cl,zl,zr,smul_zero,add_zero]⟩

lemma Z.one : Z k 0 (1 : F A) :=
  ⟨⟨MultilinearMap.constOfIsEmpty k _ 1,rfl⟩, by funext x; simp [d]⟩

lemma Z.zero : Z k n (0 : F A) :=
  ⟨⟨0,rfl⟩, by funext x; simp [d]⟩

lemma reflB : B k n f f :=
  ⟨0,⟨0,rfl⟩, by rw [sub_self]; funext x; simp [d]⟩

lemma B.sym (e : B k n f g) : B k n g f := by
  obtain ⟨a,r,s⟩ := e
  exact ⟨-a,r.neg,by rw [dn,s,neg_sub]⟩

lemma B.trans (e : B k n f g) (e' : B k n g h) : B k n f h := by
  obtain ⟨a,r,s⟩ := e
  obtain ⟨b,t,v⟩ := e'
  exact ⟨a+b,r.add t,by rw [da,s,v]; abel⟩

lemma B.add (e : B k n f g) (e' : B k n h u) : B k n (f+h) (g+u) := by
  obtain ⟨a,r,s⟩ := e
  obtain ⟨b,t,v⟩ := e'
  exact ⟨a+b,r.add t,by rw [da,s,v]; abel⟩

lemma B.scale (e : B k n f g) (i : ℕ) : B k n (i • f) (i • g) := by
  induction i with
  | zero => simp [reflB]
  | succ i ih => simpa only [succ_nsmul] using ih.add e

lemma B.right (e : B k m f g) (a : Z k n h) (p : 0 < m := by omega) :
    B k (m+n) (P m f h) (P m g h) := by
  obtain ⟨b,r,s⟩ := e
  unfold B
  rw [show m+n-1=m-1+n by omega]
  refine ⟨_,r.prod a.rep,?_⟩
  rw [deriv r,s,a.cl,zr,smul_zero,add_zero, Nat.sub_add_cancel p]
  funext x
  simp [P,sub_mul]

lemma B.left (e : B k n f g) (a : Z k m h) (p : 0 < n := by omega) :
    B k (m+n) (P m h f) (P m h g) := by
  obtain ⟨b,r,s⟩ := e
  unfold B
  rw [show m+n-1=m+(n-1) by omega]
  have E : d (m+(n-1)) (P m h b) = (-1 : ℤ)^m • (P m h f - P m h g) := by
    rw [deriv a.rep,a.cl,zl,zero_add,s]
    congr 1
    funext x
    simp [P,mul_sub]
  rcases neg_one_pow_eq_or ℤ m with q|q
  · exact ⟨_,a.rep.prod r,by rw [E,q,one_smul]⟩
  · exact ⟨_,(a.rep.prod r).neg,by rw [dn,E,q,neg_one_smul,neg_neg]⟩

lemma equiv (a b : C k A (n+1)) :
    Cohomologous a b ↔ B k (n+1) (ev a) (ev b) := by
  constructor
  · rintro ⟨c,e⟩
    refine ⟨_,⟨c,rfl⟩,?_⟩
    funext x
    change d n (ev c) x = _
    rw [← diff,e]
    rfl
  · rintro ⟨_,⟨c,rfl⟩,e⟩
    refine ⟨c,test _ _ fun x => ?_⟩
    rw [diff]
    exact congrFun e x

lemma B.neg (e : B k n f g) : B k n (-f) (-g) := by
  obtain ⟨a,r,s⟩ := e
  exact ⟨_,r.neg,by rw [dn,s]; abel⟩

lemma nl (m : ℕ) (f g : F A) : P m (-f) g = -P m f g := by
  funext x
  simp [P]

lemma nr (m : ℕ) (f g : F A) : P m f (-g) = -P m f g := by
  funext x
  simp [P]

lemma sr (m i : ℕ) (f g : F A) : P m f (i • g) = i • P m f g := by
  funext x
  simp only [P,Pi.smul_apply,mul_smul_comm]

lemma sl (m i : ℕ) (f g : F A) : P m (i • f) g = i • P m f g := by
  funext x
  simp only [P,Pi.smul_apply,smul_mul_assoc]

def Comm (k : Type*) [Field k] [Algebra k A] (u : F A) (m : ℕ) (f : F A) :=
  B k (m+2) (P m f u) (P 2 u f)

lemma Comm.prod (a : Comm k u m f) (b : Comm k u n g) (x : Z k m f) (y : Z k n g) :
    Comm k u (m+n) (P m f g) := by
  unfold Comm at *
  have e := b.left x
  have t := a.right y
  rw [← Nat.add_assoc, ← assoc, ← assoc, show m+2=2+m by omega] at e
  rw [show m+2=2+m by omega, assoc 2 m, show 2+m+n=m+n+2 by omega] at t
  exact e.trans t

lemma Comm.add (a : Comm k u m f) (b : Comm k u m g) : Comm k u m (f+g) := by
  unfold Comm at *
  rw [pl,pr]
  exact a.add b

section

variable {S : Type*} [CommRing S] [Algebra k S]

def L (D : S →ₗ[k] S) := ev (linToCochain1 D)

def Der (D : S →ₗ[k] S) := ∀ a b, D (a*b) = a * D b + D a * b

variable {D E T H : S →ₗ[k] S}

lemma closed (a : Der D) : Z k 1 (L D) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  funext x
  change x 0 * D (x (1+0)) + (∑ i ∈ Finset.range 1, ((-1 : ℤ)^(i+1)) • D (fc i x 0)) +
    ((-1 : ℤ)^2) • (D (x 0) * x 1) = 0
  unfold Der at a
  simp [fc,a]

lemma swap (a : Der D) (b : Der E) :
    B k 2 (P 1 (L D) (L E)) (-P 1 (L E) (L D)) := by
  refine ⟨_,(show R k 1 (L (D.comp E)) from ⟨_,rfl⟩).neg,?_⟩
  rw [dn]
  funext x
  change -(x 0 * D (E (x 1)) + (∑ i ∈ Finset.range 1, ((-1 : ℤ)^(i+1)) • D (E (fc i x 0))) +
    ((-1 : ℤ)^2) • (D (E (x 0)) * x 1)) = D (x 0) * E (x 1) - -(E (x 0) * D (x 1))
  unfold Der at a b
  simp [fc,b,a]
  ring

lemma move (a : Der D) (b : Der E) (c : Der T) :
    Comm k (P 1 (L D) (L E)) 1 (L T) := by
  have i := (swap c a).right (closed b)
  have j := ((swap c b).left (closed a)).neg
  rw [nl,assoc 1 1,assoc 1 1] at i
  rw [nr,neg_neg,← assoc 1 1 (L D) (L E)] at j
  exact i.trans j

lemma square (a : IsHasseSchmidt2 D H) (b : Der E) :
    B k 4 (P 2 (P 1 (L D) (L E)) (P 1 (L D) (L E))) 0 := by
  have s : B k 2 (P 1 (L D) (L D)) 0 := by
    refine ⟨_,(show R k 1 (L H) from ⟨_,rfl⟩).neg,?_⟩
    rw [dn,sub_zero]
    funext x
    change -(x 0 * H (x 1) + (∑ i ∈ Finset.range 1, ((-1 : ℤ)^(i+1)) • H (fc i x 0)) +
      ((-1 : ℤ)^2) • (H (x 0) * x 1)) = D (x 0) * D (x 1)
    simp [fc,a.2]
    ring
  have i := ((swap b (show Der D from a.1)).right (closed b)).left
    (closed (show Der D from a.1))
  have j := (s.right ((closed b).prod (closed b))).neg
  rw [nl, nr, assoc 1 1, assoc 1 1] at i
  rw [assoc 1 1,zl,neg_zero] at j
  rw [assoc 1 1]
  exact i.trans j

end

def Law (k : Type*) [Field k] [Algebra k A] (q : ℕ → F A) :=
  ∀ m n, B k (2*(m+n)) (P (2*m) (q m) (q n)) ((m+n).choose m • q (m+n))

def step (u : F A) (q : ℕ → F A) : ℕ → F A
  | 0 => 1
  | i+1 => q (i+1) + P 2 u (q i)

lemma extendLaw {q : ℕ → F A} (z : ∀ i, Z k (2*i) (q i)) (l : Law k q)
    (a : Z k 2 u) (s : B k 4 (P 2 u u) 0) (c : ∀ i, Comm k u (2*i) (q i)) :
    Law k (step u q) := by
  intro m n
  cases m with
  | zero => simp [step,ol,reflB]
  | succ m =>
    cases n with
    | zero => simp [step,orr,reflB]
    | succ n =>
      have t (i j : ℕ) (p : 0 < i+j) :
          B k (2+2*(i+j)) (P (2*(i+1)) (P 2 u (q i)) (q j))
            ((i+j).choose i • P 2 u (q (i+j))) := by
        rw [show 2*(i+1)=2+2*i by omega,assoc]
        simpa only [sr] using (l i j).left a (by omega)
      have v (i j : ℕ) :
          B k (2*i+2+2*j) (P (2*i) (q i) (P 2 u (q j)))
            (P (2*(i+1)) (P 2 u (q i)) (q j)) := by
        have e := B.right (show B k _ _ _ from c i) (z j)
        rw [assoc] at e
        exact e
      have w : B k (2*(m+1+(n+1))) (P (2*(m+1)) (P 2 u (q m)) (P 2 u (q n))) 0 := by
        have e := (v m n).left a
        rw [← assoc 2 (2*m), ← assoc 2 (2*(m+1)), show 2*(m+1)=2+2*m by omega,
          assoc 2 (2+2*m), assoc 2 (2*m) u (q m) (q n), ← assoc 2 2] at e
        have y := s.right ((z m).prod (z n))
        rw [zl] at y
        rw [show 4+(2*m+2*n)=2*(m+1+(n+1)) by omega] at y
        rw [show 2+(2*m+2+2*n)=2*(m+1+(n+1)) by omega] at e
        rw [← show 2*(m+1)=2+2*m by omega] at e
        exact e.trans y
      have i := v (m+1) n
      have j := t (m+1) n (by omega)
      have b := t m (n+1) (by omega)
      rw [show 2*(m+1)+2+2*n=2*(m+1+(n+1)) by omega] at i
      rw [show 2+2*(m+1+n)=2*(m+1+(n+1)) by omega, Nat.succ_add m n] at j
      rw [show 2+2*(m+(n+1))=2*(m+1+(n+1)) by omega] at b
      have res := ((l (m+1) (n+1)).add (i.trans j)).add (b.add w)
      rw [add_zero (_ • P 2 u (q (m+(n+1)))), add_assoc (_ • q _),
        ← Nat.add_assoc m n 1, Nat.succ_eq_add_one (m+n), ← add_nsmul,
        add_comm ((m+n+1).choose (m+1)), ← Nat.choose_succ_succ] at res
      have eq := step.eq_2 u q (m+1+n)
      rw [← Nat.add_assoc (m+1) n 1, eq, step,step,pl,pr,pr,nsmul_add]
      rw [Nat.succ_add m n]
      rw [← Nat.add_assoc (m+1) n 1, Nat.succ_add m n] at res
      exact res

lemma scaleEv (a : C k A n) (i : ℕ) : ev ((i : k) • a) = i • ev a := by
  funext x
  simp only [ev,smul_apply,Pi.smul_apply,Nat.cast_smul_eq_nsmul]

lemma realize (a : C k A 2) (q : ℕ → F A) (z : ∀ i, Z k (2*i) (q i))
    (o : q 0 = 1) (e : q 1 = ev a) (l : Law k q) :
    IsHochschildCocycle a ∧ HasDividedPowers a := by
  choose b hb using fun i => (z i).rep
  refine ⟨(coc a).2 (by rw [← e]; exact (z 1).cl),b,?_,?_,?_,?_⟩
  · intro i
    rw [coc,hb]
    exact (z i).cl
  · apply MultilinearMap.ext
    apply congrFun
    apply test
    intro x
    exact congrFun ((hb 0).trans o) x
  · rw [equiv,hb,e]
    exact reflB
  · intro i j p
    rw [equiv,castEv,castEv,cup,scaleEv,hb,hb,hb,Nat.sub_add_cancel (by omega : 1 ≤ 2*(i+j))]
    exact l i j

section

variable {S : Type*} [CommRing S] [Algebra k S]

lemma sums {N : ℕ} (D H E J : Fin N → S →ₗ[k] S)
    (a : ∀ i, IsHasseSchmidt2 (D i) (H i)) (b : ∀ i, IsHasseSchmidt2 (E i) (J i))
    (s : Finset (Fin N)) :
    ∃ q : ℕ → F S, (∀ i, Z k (2*i) (q i)) ∧ q 0 = 1 ∧
      q 1 = ev (∑ i ∈ s, hochschildCup (linToCochain1 (D i)) (linToCochain1 (E i))) ∧
      Law k q ∧ ∀ i r, Comm k (P 1 (L (D r)) (L (E r))) (2*i) (q i) := by
  have x (r) : Der (D r) := (a r).1
  have y (r) : Der (E r) := (b r).1
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => if i = 0 then 1 else 0,?_,rfl,?_,?_,?_⟩
    · rintro (_|i)
      · exact Z.one
      · exact Z.zero
    · rw [Finset.sum_empty]
      rfl
    · rintro (_|i) (_|j) <;> simp [ol,zl,zr,reflB]
    · rintro (_|i) r <;> simp [Comm,ol,orr,zl,zr,reflB]
  | @insert r s hr ih =>
    obtain ⟨q,z,o,e,l,c⟩ := ih
    have t := (closed (x r)).prod (closed (y r))
    refine ⟨step (P 1 (L (D r)) (L (E r))) q,?_,rfl,?_,
      extendLaw z l t (square (a r) (y r)) (fun i => c i r),?_⟩
    · rintro (_|i)
      · exact Z.one
      · apply (z (i+1)).add
        rw [show 2*(i+1)=2+2*i by omega]
        exact t.prod (z i)
    · rw [Finset.sum_insert hr,step,o,orr,e,add_comm]
      rfl
    · rintro (_|i) j
      · simp [Comm,step,ol,orr,reflB]
      · apply (c (i+1) j).add
        rw [show 2*(i+1)=2+2*i by omega]
        exact ((move (x j) (y j) (x r)).prod (move (x j) (y j) (y r))
          (closed (x r)) (closed (y r))).prod (c i j) t (z i)

end

lemma obstruction (p : ℕ) [CharP k p] (hp : 0 < p) (a : C k A 2)
    (ca : IsHochschildCocycle a) (dp : HasDividedPowers a) :
    IsHochschildCoboundary (n := 2*p-1)
      ((hochschildCupPow a p).domDomCongr (finCongr (by omega))) := by
  obtain ⟨q,z,_,e,l⟩ := dp
  have x : Z k 2 (ev a) := ⟨⟨a,rfl⟩,(coc a).1 ca⟩
  have y (i) : Z k (2*i) (ev (q i)) := ⟨⟨_,rfl⟩,(coc _).1 (z i)⟩
  have b := ((equiv _ _).1 e).sym
  have t (i : ℕ) (hi : 0 < i) :
      B k (2*i) (ev (hochschildCupPow a i)) (i.factorial • ev (q i)) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [hochschildCupPow,hochschildCupPow,cup]
      change B k 2 (P 0 1 (ev a)) (1 • ev (q 1))
      rwa [ol,one_smul]
    | succ i hi ih =>
      have w := (equiv _ _).1 (l i 1 (by omega))
      rw [castEv,castEv,cup,scaleEv,Nat.choose_succ_self_right,
        Nat.sub_add_cancel (by omega : 1 ≤ 2*(i+1))] at w
      rw [hochschildCupPow,cup,Nat.factorial_succ,Nat.mul_comm (i+1) i.factorial, mul_smul]
      have r := ih.right x
      rw [sl] at r
      exact r.trans (((b.left (y i)).trans w).scale _)
  have w := t p hp
  have h0 : (p.factorial : k) = 0 := by
    exact (CharP.cast_eq_zero_iff k p _).2 (Nat.dvd_factorial hp le_rfl)
  rw [← scaleEv,h0,zero_smul] at w
  have u := (equiv ((hochschildCupPow a p).domDomCongr
    (finCongr (by omega : 2*p = 2*p-1+1))) 0).2 (by
      rw [castEv,Nat.sub_add_cancel (by omega : 1 ≤ 2*p)]
      exact w)
  unfold Cohomologous at u
  rwa [sub_zero] at u

lemma vec (a : C k A 2) (x : ℕ → A) : ev a x = a ![x 0,x 1] := by
  apply congrArg a
  funext i
  fin_cases i <;> rfl

lemma two (a : C k A 2) : IsHochschildCocycle a ↔
    ∀ x y z : A, x * a ![y,z] - a ![x*y,z] + a ![x,y*z] - a ![x,y] * z = 0 := by
  rw [coc]
  have e (x : ℕ → A) : d 2 (ev a) x =
      x 0 * a ![x 1,x 2] - a ![x 0*x 1,x 2] + a ![x 0,x 1*x 2] - a ![x 0,x 1] * x 2 := by
    simp [d,Finset.sum_range_succ,vec,fc,sh,sub_eq_add_neg]
    abel
  constructor
  · intro h x y z
    have r := e (fun i => if i = 0 then x else if i = 1 then y else z)
    rw [h] at r
    simpa using r.symm
  · intro h
    funext x
    rw [e,h]
    rfl

lemma deform (a : C k A 2) :
    (∀ x y z : A × A, firstOrderMul a (firstOrderMul a x y) z =
      firstOrderMul a x (firstOrderMul a y z)) ↔ IsHochschildCocycle a := by
  rw [two]
  simp only [firstOrderMul,Prod.mk.injEq,mul_assoc,true_and,add_mul,mul_add]
  constructor
  · intro h x y z
    have r := h (x,0) (y,0) (z,0)
    simp only [mul_zero,zero_mul,zero_add,add_zero] at r
    linear_combination (norm := abel) -r
  · intro h x y z
    linear_combination (norm := abel) -h x.1 y.1 z.1

lemma dual (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : 0 < p) :
    IsHochschildCocycle (dualDefCocycle k) ∧ ¬ HasDividedPowers (dualDefCocycle k) := by
  have c : IsHochschildCocycle (dualDefCocycle k) := by
    rw [two]
    intro x y z
    apply TrivSqZeroExt.ext <;> simp [dualDefCocycle] <;> ring
  refine ⟨c,fun h => ?_⟩
  obtain ⟨g,b⟩ := obstruction p hp _ c h
  let t : DualNumber k := TrivSqZeroExt.inr 1
  have tt : t*t = 0 := by simp [t]
  have w (i : ℕ) : ev (hochschildCupPow (dualDefCocycle k) i) (fun _ => t) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hochschildCupPow,cup]
      change ev _ (fun _ => t) * TrivSqZeroExt.inl (t.snd * t.snd) = _
      rw [ih]
      simp [t]
  have r := diff g (fun _ => t)
  rw [b] at r
  change ev ((hochschildCupPow (dualDefCocycle k) p).domDomCongr
    (finCongr (by omega : 2*p=2*p-1+1))) (fun _ => t) = _ at r
  rw [castEv,w] at r
  have v (i : ℕ) (hi : i ∈ Finset.range (2*p-1)) : ev g (fc i (fun _ => t)) = 0 := by
    apply g.map_coord_zero ⟨i,Finset.mem_range.mp hi⟩
    simp [fc,tt]
  unfold d at r
  rw [Finset.sum_eq_zero (fun i hi => by rw [v i hi,smul_zero])] at r
  have j := congrArg TrivSqZeroExt.fst r
  simp [t] at j

end HC

theorem OMA.solution : type_of% @OMA.S_mo_383584.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k A _ _ _ a
    exact HC.deform a
  · intro k A _ _ _ p _ hp a
    exact HC.obstruction p hp a
  · intro k _ p _ hp
    exact HC.dual k p hp
  · intro k A _ _ _ N D H E J a b
    obtain ⟨q,z,o,e,l,_⟩ := HC.sums D H E J a b Finset.univ
    exact HC.realize _ q z o e l
