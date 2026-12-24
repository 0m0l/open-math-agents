import OMAStatements.S_oeis_a228885

/-!
# Determinant and rational rank of the coprime-sum matrix

Zhi-Wei Sun and Ridouane Oudra proposed the determinant formula. @Volkopat
formalized the first proof by Fourier analysis. The negation-permutation strategy
follows that proof; its sign is computed using Mathlib’s involution fixed-point theorem.
The CRT proof, rank-one calculation at a
prime and rational rank formula are by @follperson with OpenAI Codex.

The Chinese remainder theorem turns the matrix at coprime moduli into a
Kronecker product after the same permutation on both coordinates.
At a prime the change of variables x ↦ -x turns the matrix into the
all-ones matrix minus the identity. At every modulus, repeating rows
and columns from its radical preserves the rational rank.
-/

namespace CoprimeCRT

noncomputable def residueMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℤ := by
  classical
  exact fun x y => if IsUnit (x+y) then 1 else 0

noncomputable def D (n : ℕ) [NeZero n] : ℤ := (residueMatrix n).det

noncomputable def sourceEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight 1)

lemma finEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (Fin.cast_val_eq_self i).symm

lemma sourceEquiv_apply (n : ℕ) [NeZero n] (i : Fin n) :
    sourceEquiv n i = (i.val + 1 : ZMod n) := by
  simp [sourceEquiv, finEquiv_apply]

theorem det_source (n : ℕ) [NeZero n] :
    (OMA.S_oeis_a228885.coprimeMatrix n).det = D n := by
  classical
  have hm : OMA.S_oeis_a228885.coprimeMatrix n =
      (residueMatrix n).submatrix (sourceEquiv n) (sourceEquiv n) := by
    ext i j
    simp only [OMA.S_oeis_a228885.coprimeMatrix, Matrix.of_apply,
      Matrix.submatrix_apply, residueMatrix, sourceEquiv_apply]
    have he : (i.val : ZMod n)+1+((j.val : ZMod n)+1) =
        (((i.val+1)+(j.val+1) : ℕ) : ZMod n) := by push_cast; rfl
    simp only [he, ZMod.isUnit_iff_coprime]
  rw [hm]
  exact Matrix.det_submatrix_equiv_self (sourceEquiv n) (residueMatrix n)

theorem matrix_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    Matrix.reindex (ZMod.chineseRemainder h).toEquiv (ZMod.chineseRemainder h).toEquiv
      (residueMatrix (a*b)) = Matrix.kronecker (residueMatrix a) (residueMatrix b) := by
  classical
  let e := ZMod.chineseRemainder h
  ext x y
  have hu : IsUnit (e.symm x + e.symm y) ↔ IsUnit (x.1+y.1) ∧ IsUnit (x.2+y.2) := by
    have hh := (isUnit_map_iff e (e.symm x + e.symm y)).symm
    simpa only [map_add, RingEquiv.apply_symm_apply, Prod.isUnit_iff,
      Prod.fst_add, Prod.snd_add] using hh
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, residueMatrix,
    Matrix.kronecker]
  change (if IsUnit (e.symm x+e.symm y) then (1:ℤ) else 0) =
    (if IsUnit (x.1+y.1) then 1 else 0) * (if IsUnit (x.2+y.2) then 1 else 0)
  simp only [hu]
  split_ifs <;> simp_all

theorem D_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    D (a*b) = D a ^ b * D b ^ a := by
  classical
  have hd := congrArg Matrix.det (matrix_crt h)
  simpa only [Matrix.kronecker, Matrix.det_reindex_self, Matrix.det_kronecker, ZMod.card, D] using hd

end CoprimeCRT

namespace CoprimeCRT
open Finset

def F (n k : ℕ) : ℤ := Nat.totient (n.gcd k)
def A (n : ℕ) : ℤ := ∏ k ∈ Icc 1 n, F n k

lemma A_range {n : ℕ} (hn : 0 < n) : A n = ∏ k ∈ range n, F n k := by
  have hset : Icc 1 n = Ico 1 (n+1) := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  unfold A
  rw [hset,prod_Ico_succ_top (by omega : 1 ≤ n),prod_range_eq_mul_Ico _ hn]
  simp [F,mul_comm]

lemma prod_range_mul_periodic (f : ℕ → ℤ) (a b : ℕ) (hf : ∀ k, f (k+a) = f k) :
    (∏ k ∈ range (a*b), f k) = (∏ k ∈ range a, f k)^b := by
  have hs : ∀ b k, f (a*b+k) = f k := by
    intro b
    induction b with
    | zero => intro k; simp
    | succ b ih =>
      intro k
      rw [Nat.mul_succ]
      calc
        f (a*b+a+k) = f ((a*b+k)+a) := congrArg f (by omega)
        _ = f (a*b+k) := hf _
        _ = f k := ih k
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,prod_range_add,ih,pow_succ]
    congr 1
    exact prod_congr rfl (fun k _ => hs b k)

lemma F_periodic (a k : ℕ) : F a (k+a) = F a k := by simp [F]

lemma F_mul {a b : ℕ} (hab : a.Coprime b) (k : ℕ) :
    F (a*b) k = F a k * F b k := by
  have hg : (a*b).gcd k = a.gcd k * b.gcd k := by
    simpa only [Nat.gcd_comm] using Nat.Coprime.gcd_mul k hab
  have hcop : (a.gcd k).Coprime (b.gcd k) :=
    hab.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  simp only [F,hg,Nat.totient_mul hcop,Nat.cast_mul]

theorem A_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    A (a*b) = A a ^ b * A b ^ a := by
  rw [A_range (Nat.mul_pos ha hb),A_range ha,A_range hb]
  calc
    (∏ k ∈ range (a*b), F (a*b) k) =
        (∏ k ∈ range (a*b), F a k) * (∏ k ∈ range (a*b), F b k) := by
      simp only [F_mul hab,prod_mul_distrib]
    _ = (∏ k ∈ range a, F a k)^b * (∏ k ∈ range b, F b k)^a := by
      congr 1
      · exact prod_range_mul_periodic (F a) a b (F_periodic a)
      · rw [Nat.mul_comm a b]
        exact prod_range_mul_periodic (F b) b a (F_periodic b)

theorem A_prime {p : ℕ} (hp : p.Prime) : A p = (p-1 : ℕ) := by
  unfold A
  rw [prod_eq_single p]
  · simp [F,Nat.totient_prime hp]
  · intro k hk hkp
    have hk1 := (mem_Icc.mp hk).1
    have hklt : k < p := by have := (mem_Icc.mp hk).2; omega
    have hc : p.Coprime k := hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := Nat.le_of_dvd (by omega : 0 < k) hd
      omega)
    simp [F,hc.gcd_eq_one]
  · intro hnot
    exact (hnot (mem_Icc.mpr ⟨hp.one_le,le_rfl⟩)).elim

lemma sign_mod_two (k : ℕ) : (-1 : ℤ)^k = (-1 : ℤ)^(k%2) := by
  calc
    (-1 : ℤ)^k = (-1 : ℤ)^(k%2+2*(k/2)) := congrArg (fun j => (-1 : ℤ)^j) (Nat.mod_add_div k 2).symm
    _ = (-1 : ℤ)^(k%2) := by rw [pow_add,pow_mul]; norm_num

/-- This sign identity holds even without positivity or coprimality. -/
theorem sign_mul (a b : ℕ) : (-1 : ℤ)^((a*b)/2) =
    ((-1 : ℤ)^(a/2))^b * ((-1 : ℤ)^(b/2))^a := by
  have hd (x : ℕ) : x/2%2 = x%4/2 := (Nat.mod_mul_right_div_self x 2 2).symm
  have ha2 : a%2 = (a%4)%2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)).symm
  have hb2 : b%2 = (b%4)%2 := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)).symm
  have hmod : (a*b/2)%2 = ((a/2)*b+(b/2)*a)%2 := by
    rw [hd (a*b),Nat.mul_mod a b 4,Nat.add_mod,
      Nat.mul_mod (a/2) b 2,Nat.mul_mod (b/2) a 2,hd a,hd b,ha2,hb2]
    have ha4 := Nat.mod_lt a (by decide : 0 < 4)
    have hb4 := Nat.mod_lt b (by decide : 0 < 4)
    generalize a%4=x at *
    generalize b%4=y at *
    interval_cases x <;> interval_cases y <;> decide
  rw [← pow_mul,← pow_mul,← pow_add]
  exact (sign_mod_two _).trans ((congrArg (fun j => (-1 : ℤ)^j) hmod).trans (sign_mod_two _).symm)

end CoprimeCRT

namespace CoprimeCRT
open UniqueFactorizationMonoid OMA.S_oeis_a228885

def rationalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (coprimeMatrix n).map (Int.castRingHom ℚ)

lemma coprime_radical {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    x.Coprime n ↔ x.Coprime (radical n) := by
  constructor
  · exact Nat.Coprime.of_dvd_right radical_dvd_self
  · intro h
    exact Nat.Coprime.of_dvd_right (Nat.dvd_radical_pow_self hn) (h.pow_right n)

lemma coprime_mod_sum (r i j : ℕ) :
    ((i+1)+(j+1)).Coprime r ↔ ((i%r+1)+(j%r+1)).Coprime r := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime]
  have he : (((i+1)+(j+1) : ℕ) : ZMod r) =
      (((i%r+1)+(j%r+1) : ℕ) : ZMod r) := by
    push_cast
    simp only [ZMod.natCast_mod]
  rw [he]

theorem matrix_radical {n : ℕ} (hn : 0 < n) :
    rationalMatrix n = (rationalMatrix (radical n)).submatrix
      (fun i : Fin n => (⟨i.val % radical n, Nat.mod_lt _ (Nat.radical_pos n)⟩ : Fin (radical n)))
      (fun i : Fin n => (⟨i.val % radical n, Nat.mod_lt _ (Nat.radical_pos n)⟩ : Fin (radical n))) := by
  ext i j
  simp only [rationalMatrix, Matrix.map_apply, coprimeMatrix, Matrix.of_apply,
    Matrix.submatrix_apply]
  simp only [coprime_radical hn.ne', coprime_mod_sum (radical n) i.val j.val]

theorem radical_restriction {n : ℕ} (hn : 0 < n) :
    rationalMatrix (radical n) = (rationalMatrix n).submatrix
      (Fin.castLE (Nat.radical_le_self_iff.mpr hn.ne'))
      (Fin.castLE (Nat.radical_le_self_iff.mpr hn.ne')) := by
  ext i j
  simp only [rationalMatrix, Matrix.map_apply, coprimeMatrix, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.val_castLE]
  simp only [coprime_radical hn.ne']

theorem rank_reduce_radical {n : ℕ} (hn : 0 < n) :
    (rationalMatrix n).rank = (rationalMatrix (radical n)).rank := by
  apply le_antisymm
  · rw [matrix_radical hn]
    exact Matrix.rank_submatrix_le _ _ _
  · rw [radical_restriction hn]
    exact Matrix.rank_submatrix_le _ _ _

theorem rank_eq_radical {n : ℕ} (hn : 0 < n)
    (hd : (coprimeMatrix (radical n)).det ≠ 0) :
    (rationalMatrix n).rank = radical n := by
  rw [rank_reduce_radical hn]
  have hQ : (rationalMatrix (radical n)).det ≠ 0 := by
    change ((coprimeMatrix (radical n)).map (fun x : ℤ => (x : ℚ))).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hd
  simpa using Matrix.rank_of_det_ne_zero hQ

end CoprimeCRT

namespace CoprimeCRT
open Matrix

private def negPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) := Equiv.neg (Fin n)

private lemma sign_negPerm (p : ℕ) [NeZero p] (hp : p.Prime) :
    (Equiv.Perm.sign (negPerm p) : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  classical
  rcases hp.eq_two_or_odd' with rfl | ⟨t,ht⟩
  · have he : negPerm 2 = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i <;> rfl
    rw [he]
    norm_num
  let : NeZero p := ⟨hp.ne_zero⟩
  have hfix (i : Fin p) : negPerm p i = i ↔ i=0 := by
    constructor
    · intro h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change (p-i.val)%p=i.val at hv
      by_cases hi : i.val=0
      · exact hi
      rw [Nat.mod_eq_of_lt (by omega : p-i.val<p)] at hv
      omega
    · rintro rfl
      apply Fin.ext
      simp [negPerm]
  have hcard : Fintype.card (Function.fixedPoints (negPerm p)) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, (hfix 0).mpr rfl⟩, ?_⟩
    intro i
    exact Subtype.ext ((hfix i.val).mp i.property)
  have hinv : (negPerm p)^2=1 := by
    apply Equiv.ext
    intro i
    change negPerm p (negPerm p i) = i
    exact neg_neg i
  have h := Equiv.Perm.sign_of_pow_two_eq_one hinv
  rw [Fintype.card_fin, hcard] at h
  simpa using congrArg (fun u : ℤˣ => (u : ℤ)) h


private def offDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i=j then 0 else 1

private lemma det_offDiag (n : ℕ) : (offDiag n).det = (-1:ℤ)^n*(1-(n:ℤ)) := by
  let U : Matrix (Fin n) (Fin 1) ℤ := Matrix.replicateCol (Fin 1) (fun _ => -1)
  let V : Matrix (Fin 1) (Fin n) ℤ := Matrix.replicateRow (Fin 1) (fun _ => 1)
  have he : offDiag n = -(1+U*V) := by
    ext i j
    change (if i=j then (0:ℤ) else 1) = -((if i=j then 1 else 0)+∑ _ : Fin 1, (-1:ℤ)*1)
    by_cases hij : i=j <;> simp [hij]
  have hd : (1+U*V).det = 1-(n:ℤ) := by
    have hh := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun _ : Fin n => (-1:ℤ)) (fun _ : Fin n => (1:ℤ))
    convert hh using 1 <;> simp [U,V,dotProduct,sub_eq_add_neg]
    rfl
  rw [he,Matrix.det_neg,hd,Fintype.card_fin]

theorem D_one : D 1 = 1 := by
  classical
  unfold D
  rw [Matrix.det_unique]
  have hu : IsUnit ((default : ZMod 1)+default) := by
    rw [Subsingleton.elim ((default : ZMod 1)+default) 1]
    exact isUnit_one
  change (if IsUnit ((default : ZMod 1)+default) then (1:ℤ) else 0)=1
  rw [if_pos hu]

theorem D_prime (p : ℕ) (hp : p.Prime) :
    let : NeZero p := ⟨hp.ne_zero⟩
    D p = (-1:ℤ)^(p/2)*((p-1:ℕ):ℤ) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let M := (residueMatrix p).submatrix (ZMod.finEquiv p) (ZMod.finEquiv p)
  have hneg (i : Fin p) : ZMod.finEquiv p (negPerm p i) = -(ZMod.finEquiv p i) := by
    exact map_neg (ZMod.finEquiv p) i
  have hm : M.submatrix (negPerm p) id = offDiag p := by
    ext i j
    change (if IsUnit (ZMod.finEquiv p (negPerm p i)+ZMod.finEquiv p j) then (1:ℤ) else 0) =
      if i=j then 0 else 1
    simp only [hneg, isUnit_iff_ne_zero]
    by_cases hij : i=j
    · subst j; simp
    · have hn : -(ZMod.finEquiv p i)+ZMod.finEquiv p j ≠ 0 := by
        intro hh
        apply hij
        apply (ZMod.finEquiv p).injective
        linear_combination -hh
      simp [hn,hij]
  have hh := Matrix.det_permute (negPerm p) M
  rw [hm,det_offDiag,sign_negPerm p hp] at hh
  have hmD : M.det = D p := Matrix.det_submatrix_equiv_self _ _
  rw [hmD] at hh
  push_cast at hh
  have hs : (-1:ℤ)^((p-1)/2)*(-1:ℤ)^((p-1)/2)=1 := by
    rw [← pow_add,show (p-1)/2+(p-1)/2=2*((p-1)/2) by omega,pow_mul]
    norm_num
  have hpow : (-1:ℤ)^((p-1)/2+p+1)=(-1:ℤ)^(p/2) := by
    rcases hp.eq_two_or_odd' with htwo | ⟨t,ht⟩
    · subst p; norm_num
    · have hleft : (p-1)/2=t := by omega
      have hright : p/2=t := by omega
      rw [hleft,hright,show t+p+1=t+2*(t+1) by omega,pow_add,pow_mul]
      norm_num
  have hcast : 1-(p:ℤ) = -((p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub hp.one_le]
    push_cast
    ring
  calc
    D p = (-1:ℤ)^((p-1)/2)*((-1:ℤ)^((p-1)/2)*D p) := by rw [← mul_assoc,hs,one_mul]
    _ = (-1:ℤ)^((p-1)/2)*((-1:ℤ)^p*(1-(p:ℤ))) := by rw [← hh]
    _ = (-1:ℤ)^((p-1)/2+p+1)*((p-1:ℕ):ℤ) := by rw [hcast,pow_succ,pow_add]; ring
    _ = _ := by rw [hpow]

end CoprimeCRT

namespace CoprimeCRT
open OMA.S_oeis_a228885 UniqueFactorizationMonoid

private theorem pos_A {n : ℕ} (hn : 0 < n) : 0 < A n := by
  unfold A F
  exact Finset.prod_pos fun k _ => Int.natCast_pos.mpr
    (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left k hn))

private theorem triangle_sign (n : ℕ) :
    (-1 : ℤ)^(n*(n-1)/2) * (-1)^(n/2) = 1 := by
  have ev (k : ℕ) : Even (k.choose 2 + k/2) := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ih _ =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v+k+1,?_⟩
      change k.choose (Nat.succ 1) + k/2 = v+v at hv
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
      omega
  rw [←pow_add, ←Nat.choose_two_right]
  exact (ev n).neg_one_pow

theorem det_squarefree_of_local
    (one : D 1 = 1)
    (prime : ∀ p : ℕ, (hp : p.Prime) → @D p ⟨hp.ne_zero⟩ = (-1:ℤ)^(p/2)*(p-1:ℕ))
    (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    (coprimeMatrix n).det = (-1:ℤ)^(n/2) * A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let : NeZero n := ⟨hn.ne'⟩
    rw [det_source]
    by_cases n1 : n=1
    · subst n
      simpa [A,F] using one
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd n1
      obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn
        · exact hpos
      let : NeZero p := ⟨hp.ne_zero⟩
      let : NeZero m := ⟨hm.ne'⟩
      have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hpm =>
        hp.not_isUnit (hs p (mul_dvd_mul_left p hpm))
      have hmlt : m < p*m := lt_mul_of_one_lt_left hm hp.one_lt
      have hmval := ih m hmlt hm hs.of_mul_right
      rw [det_source] at hmval
      rw [D_mul hc, prime p hp, hmval, A_mul hp.pos hm hc, A_prime hp, sign_mul, mul_pow, mul_pow]
      ring

theorem finish (eval : ∀ n : ℕ, 0 < n → Squarefree n →
    (coprimeMatrix n).det = (-1:ℤ)^(n/2) * A n) :
    (∀ n : ℕ, 0 < n → (rationalMatrix n).rank = radical n) ∧
    type_of% @OMA.S_oeis_a228885.main := by
  have rankAll (n : ℕ) (hn : 0 < n) : (rationalMatrix n).rank = radical n := by
    apply rank_eq_radical hn
    rw [eval _ (Nat.radical_pos n) squarefree_radical]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (pos_A (Nat.radical_pos n)).ne'
  refine ⟨rankAll,?_⟩
  intro n hn
  by_cases hs : Squarefree n
  · rw [if_pos hs, eval n hn hs]
    refine ⟨rfl,fun _ => ?_⟩
    rw [←mul_assoc,triangle_sign,one_mul]
    exact pos_A hn
  · rw [if_neg hs,mul_zero]
    refine ⟨?_,fun h => (hs h).elim⟩
    by_contra hnonzero
    have hQ : (rationalMatrix n).det ≠ 0 := by
      change ((coprimeMatrix n).map (fun x:ℤ => (x:ℚ))).det ≠ 0
      rw [← Int.cast_det]
      exact_mod_cast hnonzero
    have hfull : (rationalMatrix n).rank = n := by simpa using Matrix.rank_of_det_ne_zero hQ
    have eq := (rankAll n hn).symm.trans hfull
    exact hs (eq ▸ squarefree_radical)

end CoprimeCRT

/-- The rational rank is the product of the distinct prime factors of the modulus. -/
theorem CoprimeCRT.rational_rank {n : ℕ} (hn : 0 < n) :
    (CoprimeCRT.rationalMatrix n).rank = UniqueFactorizationMonoid.radical n :=
  (CoprimeCRT.finish (CoprimeCRT.det_squarefree_of_local CoprimeCRT.D_one CoprimeCRT.D_prime)).1 n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a228885.main :=
  (CoprimeCRT.finish (CoprimeCRT.det_squarefree_of_local CoprimeCRT.D_one CoprimeCRT.D_prime)).2
