import OMAReductions.R_OeisA115257_conjecture_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/OeisA115257.conjecture.R1.H2.R2.H1

namespace OMA.R_OeisA115257_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ r n d : ℕ, 3 ≤ r → 2 ^ (r + 1) < n → n ≤ 3 * 2 ^ r →
    2 ≤ d → d ≤ n / 2 → d ≤ n - 2 ^ (r + 1) →
    let a : ℕ → ℕ := fun k => (Nat.centralBinom k) ^ 2 / (k + 1)
    ∀ c : ℤ, c ≠ 0 → c ∣ (a n : ℤ) →
      (∀ p : ℕ, p.Prime → p ≤ 2 * n →
        let v : ℕ → ℕ := fun k => (a k).factorization p
        ∃ u w : ℕ → ℕ, u 0 = 0 ∧ w 0 = 0 ∧
          u n = d ∧ w n = c.natAbs.factorization p ∧
          ∀ i j : ℕ, i < j → j ≤ n →
            let L := j - i
            let T := v j - v i
            (∀ k : ℕ, k ≤ n → L * v i + T * k ≤ L * v k + T * i) →
            (∀ k : ℕ, k ≤ n → L * v i + T * k = L * v k + T * i →
              i ≤ k ∧ k ≤ j) →
            ∃ b h : ℕ, u j = u i + b ∧ w j = w i + h ∧
              b ≤ L ∧ L * h = T * b) →
      ¬ ∃ G : Polynomial ℤ, G.Monic ∧ G.natDegree = d ∧ G.coeff 0 = c ∧
        G ∣ ∑ k ∈ Finset.range (n + 1), Polynomial.C (a (n - k) : ℤ) * Polynomial.X ^ k

def H2 : Prop :=
  ∀ r n d : ℕ, 3 ≤ r → 2 ^ (r + 1) < n → n ≤ 3 * 2 ^ r →
    2 ≤ d → d ≤ n / 2 → n - 2 ^ (r + 1) < d → 2 ^ r ≤ d →
    let a : ℕ → ℕ := fun k => (Nat.centralBinom k) ^ 2 / (k + 1)
    ∀ c : ℤ, c ≠ 0 → (2 : ℤ) ∣ c → c ∣ (a n : ℤ) →
      (∀ p : ℕ, p.Prime → p ≤ 2 * n →
        let v : ℕ → ℕ := fun k => (a k).factorization p
        ∃ u w : ℕ → ℕ, u 0 = 0 ∧ w 0 = 0 ∧
          u n = d ∧ w n = c.natAbs.factorization p ∧
          ∀ i j : ℕ, i < j → j ≤ n →
            let L := j - i
            let T := v j - v i
            (∀ k : ℕ, k ≤ n → L * v i + T * k ≤ L * v k + T * i) →
            (∀ k : ℕ, k ≤ n → L * v i + T * k = L * v k + T * i →
              i ≤ k ∧ k ≤ j) →
            ∃ b h : ℕ, u j = u i + b ∧ w j = w i + h ∧
              b ≤ L ∧ L * h = T * b) →
      ¬ ∃ G : Polynomial ℤ, G.Monic ∧ G.natDegree = d ∧ G.coeff 0 = c ∧
        G ∣ ∑ k ∈ Finset.range (n + 1), Polynomial.C (a (n - k) : ℤ) * Polynomial.X ^ k

open Polynomial OeisA115257 OMA.R_OeisA115257_conjecture_R1
open A115257Power A115257Lift A115257Valuation

section Helpers

private def Faces (v : ℕ → ℕ) (n d z : ℕ) : Prop :=
  ∃ u w : ℕ → ℕ, u 0 = 0 ∧ w 0 = 0 ∧
          u n = d ∧ w n = z ∧
          ∀ i j : ℕ, i < j → j ≤ n →
            let L := j - i
            let T := v j - v i
            (∀ k : ℕ, k ≤ n → L * v i + T * k ≤ L * v k + T * i) →
            (∀ k : ℕ, k ≤ n → L * v i + T * k = L * v k + T * i →
              i ≤ k ∧ k ≤ j) →
            ∃ b h : ℕ, u j = u i + b ∧ w j = w i + h ∧
              b ≤ L ∧ L * h = T * b

private noncomputable def ord (p : ℕ) (x : ℤ) := x.natAbs.factorization p

private lemma absDvd (m : ℕ) (x : ℤ) : (m : ℤ) ∣ x ↔ m ∣ x.natAbs := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.natAbs,by rw [Int.natAbs_mul,Int.natAbs_natCast]⟩
  · intro h
    have hd : (m : ℤ) ∣ (x.natAbs : ℤ) := by exact_mod_cast h
    rw [Int.natCast_natAbs] at hd
    rcases le_total 0 x with he | he
    · rwa [abs_of_nonneg he] at hd
    · rwa [abs_of_nonpos he,dvd_neg] at hd

private lemma divides {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) (m : ℕ) :
    (p : ℤ)^m ∣ x ↔ m ≤ ord p x := by
  rw [← Nat.cast_pow, absDvd]
  exact hp.pow_dvd_iff_le_factorization (by simpa using hx)

private lemma ordMul (p : ℕ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord p (x*y) = ord p x + ord p y := by
  simp only [ord, Int.natAbs_mul, Nat.factorization_mul
    (show x.natAbs ≠ 0 by simpa using hx) (show y.natAbs ≠ 0 by simpa using hy),
    Finsupp.add_apply]

private noncomputable def score (p L T : ℕ) (A : ℤ[X]) (k : ℕ) : ℤ :=
  ↑L * (ord p (A.coeff k) : ℤ) - ↑T * (k : ℤ)

private def tie (right : Bool) (k : ℕ) : ℤ := if right then -(k : ℤ) else k

private def Best (p L T : ℕ) (right : Bool) (A : ℤ[X]) (i : ℕ) : Prop :=
  A.coeff i ≠ 0 ∧ ∀ k, A.coeff k ≠ 0 →
    score p L T A i ≤ score p L T A k ∧
    (score p L T A i = score p L T A k → tie right i ≤ tie right k)

private lemma bestExists (p L T : ℕ) (r : Bool) {A : ℤ[X]} (ha : A.coeff 0 = 1) :
    ∃ i, Best p L T r A i := by
  classical
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image A.support (score p L T A)
    ⟨0, mem_support_iff.mpr (by simp [ha])⟩
  obtain ⟨j,hj,h'⟩ := Finset.exists_min_image
    (A.support.filter fun k => score p L T A i = score p L T A k)
    (tie r) ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj,e⟩ := Finset.mem_filter.mp hj
  refine ⟨j, mem_support_iff.mp hj, fun k hk => ?_⟩
  rw [← e]
  exact ⟨h k (mem_support_iff.mpr hk), fun he =>
    h' k (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hk,he⟩)⟩

-- A vertex has a unique convolution term of least order.
private def Vertex (p : ℕ) (A B : ℤ[X]) (k i : ℕ) : Prop :=
  ∃ j, i+j = k ∧ A.coeff i ≠ 0 ∧ B.coeff j ≠ 0 ∧
    ∀ x y, x+y = k → A.coeff x ≠ 0 → B.coeff y ≠ 0 →
      ord p (A.coeff x) + ord p (B.coeff y) ≤
        ord p (A.coeff i) + ord p (B.coeff j) → x = i

private noncomputable def cut (p : ℕ) (A B : ℤ[X]) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, Vertex p A B k i then h.choose else 0

private lemma cut_eq {p k i : ℕ} {A B : ℤ[X]} (h : Vertex p A B k i) :
    cut p A B k = i := by
  classical
  have ex : ∃ i, Vertex p A B k i := ⟨i,h⟩
  unfold cut
  rw [dif_pos ex]
  obtain ⟨j,e,a,b,u⟩ := h
  obtain ⟨l,f,c,d,v⟩ := ex.choose_spec
  rcases le_total (ord p (A.coeff ex.choose) + ord p (B.coeff l))
    (ord p (A.coeff i) + ord p (B.coeff j)) with hl | hl
  · exact u _ _ f c d hl
  · exact (v _ _ e a b hl).symm

private lemma bestMul {p L T i j : ℕ} {r : Bool} {A B : ℤ[X]}
    (hp : p.Prime) (hL : 0 < L) (a : Best p L T r A i) (b : Best p L T r B j) :
    Best p L T r (A*B) (i+j) ∧ cut p A B (i+j) = i ∧
    score p L T (A*B) (i+j) = score p L T A i + score p L T B j := by
  classical
  let m := ord p (A.coeff i) + ord p (B.coeff j)
  have unique : Vertex p A B (i+j) i := by
    refine ⟨j,rfl,a.1,b.1,fun x y e hx hy hm => ?_⟩
    obtain ⟨ax,tx⟩ := a.2 x hx
    obtain ⟨by',ty⟩ := b.2 y hy
    have hsum : score p L T A x + score p L T B y ≤
        score p L T A i + score p L T B j := by
      unfold score
      have h₁ : (L : ℤ) * (↑(ord p (A.coeff x)) + ↑(ord p (B.coeff y))) ≤
          (L : ℤ) * (↑(ord p (A.coeff i)) + ↑(ord p (B.coeff j))) := by
        exact_mod_cast Nat.mul_le_mul_left L hm
      have h₂ := congrArg (fun z : ℕ => (T : ℤ) * z) e
      push_cast at h₂
      linarith
    specialize tx (by omega)
    specialize ty (by omega)
    cases r <;> simp [tie] at tx ty <;> omega
  let s := Finset.HasAntidiagonal.antidiagonal (i+j)
  let term := fun z : ℕ × ℕ => A.coeff z.1 * B.coeff z.2
  have rest : (p : ℤ)^(m+1) ∣ ∑ z ∈ s.erase (i,j), term z := by
    apply Finset.dvd_sum
    rintro ⟨x,y⟩ hz
    obtain ⟨hne,hxy⟩ := Finset.mem_erase.mp hz
    have e : x+y = i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    change (p : ℤ)^(m+1) ∣ A.coeff x * B.coeff y
    by_cases hx : A.coeff x = 0
    · simp [hx]
    by_cases hy : B.coeff y = 0
    · simp [hy]
    rw [divides hp (mul_ne_zero hx hy), ordMul p hx hy]
    apply Nat.succ_le_of_lt
    by_contra! he
    obtain ⟨l,ej,_,_,hu⟩ := unique
    have ej' : l = j := by omega
    subst l
    have ex := hu x y e hx hy he
    exact hne (Prod.ext ex (show y = j by omega))
  have eq : (A*B).coeff (i+j) = term (i,j) + ∑ z ∈ s.erase (i,j), term z := by
    rw [coeff_mul]
    exact (Finset.add_sum_erase s term (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).symm
  have ht : term (i,j) ≠ 0 := mul_ne_zero a.1 b.1
  have hm : ord p (term (i,j)) = m := ordMul p a.1 b.1
  have nd : ¬ (p : ℤ)^(m+1) ∣ (A*B).coeff (i+j) := by
    rw [eq, dvd_add_left rest, divides hp ht, hm]
    omega
  have nz : (A*B).coeff (i+j) ≠ 0 := fun h => nd (h.symm ▸ dvd_zero _)
  have val : ord p ((A*B).coeff (i+j)) = m := by
    rw [divides hp nz] at nd
    refine le_antisymm (by omega) ((divides hp nz m).mp ?_)
    rw [eq]
    exact dvd_add ((divides hp ht m).mpr hm.ge)
      (dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) rest)
  have es : score p L T (A*B) (i+j) = score p L T A i + score p L T B j := by
    unfold score
    rw [val]
    unfold m
    push_cast
    ring
  refine ⟨⟨nz,fun k hk => ?_⟩,cut_eq unique,es⟩
  have ex : ∃ z ∈ Finset.HasAntidiagonal.antidiagonal k, term z ≠ 0 ∧
      ord p (term z) ≤ ord p ((A*B).coeff k) := by
    by_contra! hn
    have hd : (p : ℤ)^(ord p ((A*B).coeff k)+1) ∣ (A*B).coeff k := by
      conv_rhs => rw [coeff_mul]
      apply Finset.dvd_sum
      intro z hz
      change _ ∣ term z
      by_cases h : term z = 0
      · simp [h]
      exact (divides hp h _).mpr (hn z hz h)
    rw [divides hp hk] at hd
    omega
  obtain ⟨⟨x,y⟩,hxy,hn,hv⟩ := ex
  change A.coeff x * B.coeff y ≠ 0 at hn
  have hx := left_ne_zero_of_mul hn
  have hy := right_ne_zero_of_mul hn
  change ord p (A.coeff x * B.coeff y) ≤ _ at hv
  rw [ordMul p hx hy] at hv
  have e : x+y = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  subst k
  have hs : score p L T A x + score p L T B y ≤ score p L T (A*B) (x+y) := by
    have hh : (L : ℤ) * (↑(ord p (A.coeff x)) + ↑(ord p (B.coeff y))) ≤
        (L : ℤ) * ↑(ord p ((A*B).coeff (x+y))) := by
      exact_mod_cast Nat.mul_le_mul_left L hv
    unfold score
    push_cast
    linarith
  obtain ⟨ax,tx⟩ := a.2 x hx
  obtain ⟨by',ty⟩ := b.2 y hy
  refine ⟨by omega, fun he => ?_⟩
  specialize tx (by omega)
  specialize ty (by omega)
  cases r <;> simp [tie] at tx ty ⊢ <;> omega

private lemma sameBest {p L T i j : ℕ} {r : Bool} {A : ℤ[X]}
    (a : Best p L T r A i) (b : Best p L T r A j) : i = j := by
  obtain ⟨h,t⟩ := a.2 j b.1
  obtain ⟨g,u⟩ := b.2 i a.1
  specialize t (le_antisymm h g)
  specialize u (le_antisymm g h)
  cases r <;> simp [tie] at t u <;> omega

private lemma endpoints {p L T k : ℕ} {r : Bool} {A B : ℤ[X]}
    (hp : p.Prime) (hl : 0 < L) (a : A.coeff 0 = 1) (b : B.coeff 0 = 1)
    (h : Best p L T r (A*B) k) :
    ∃ i j, i+j = k ∧ cut p A B k = i ∧ Best p L T r A i ∧ Best p L T r B j ∧
      score p L T (A*B) k = score p L T A i + score p L T B j := by
  obtain ⟨i,ai⟩ := bestExists p L T r a
  obtain ⟨j,bj⟩ := bestExists p L T r b
  obtain ⟨c,d,e⟩ := bestMul hp hl ai bj
  have he := sameBest c h
  subst k
  exact ⟨i,j,rfl,d,ai,bj,e⟩

private lemma spanBest {p L T i j : ℕ} {A : ℤ[X]} (hl : 0 < L)
    (a : Best p L T false A i) (b : Best p L T true A j) :
    i ≤ j ∧ ord p (A.coeff i) ≤ ord p (A.coeff j) ∧
    L * (ord p (A.coeff j) - ord p (A.coeff i)) = T * (j-i) := by
  obtain ⟨h,t⟩ := a.2 j b.1
  have e := le_antisymm h (b.2 i a.1).1
  have ij : i ≤ j := by simpa [tie] using t e
  have he : L * ord p (A.coeff j) + T*i = L * ord p (A.coeff i) + T*j := by
    unfold score at e
    zify
    linarith
  have ht := Nat.mul_le_mul_left T ij
  refine ⟨ij, Nat.le_of_mul_le_mul_left (by omega : L * ord p (A.coeff i) ≤
    L * ord p (A.coeff j)) hl, ?_⟩
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

private lemma dumas {p n : ℕ} {A B : ℤ[X]} (hp : p.Prime)
    (a : A.coeff 0 = 1) (b : B.coeff 0 = 1) (deg : A.natDegree + B.natDegree = n)
    (nz : ∀ k ≤ n, (A*B).coeff k ≠ 0) :
    Faces (fun k => ord p ((A*B).coeff k)) n A.natDegree (ord p A.leadingCoeff) := by
  have zero : cut p A B 0 = 0 := by
    apply cut_eq
    exact ⟨0,rfl,by simp [a],by simp [b],fun x y e _ _ _ => by omega⟩
  have top : cut p A B n = A.natDegree := by
    apply cut_eq
    refine ⟨B.natDegree,deg,
      by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at a),
      by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at b),?_⟩
    intro x y e hx hy _
    have := le_natDegree_of_ne_zero hx
    have := le_natDegree_of_ne_zero hy
    omega
  refine ⟨cut p A B, fun k => ord p (A.coeff (cut p A B k)), zero,
    by simp [zero,a,ord], top, by dsimp only; rw [top,coeff_natDegree], ?_⟩
  intro i j hij hj L T bound maximal
  have hl : 0 < L := Nat.sub_pos_of_lt hij
  have v0 : ord p ((A*B).coeff 0) = 0 := by simp [mul_coeff_zero,a,b,ord]
  have mono : ord p ((A*B).coeff i) ≤ ord p ((A*B).coeff j) := by
    by_contra! h
    have ht : T = 0 := Nat.sub_eq_zero_of_le h.le
    have he := bound 0 (Nat.zero_le _)
    simp only [ht,v0,mul_zero,zero_mul,add_zero,nonpos_iff_eq_zero] at he
    exact (Nat.mul_pos hl (by omega : 0 < ord p ((A*B).coeff i))).ne' he
  have eq : score p L T (A*B) i = score p L T (A*B) j := by
    unfold score
    dsimp [L,T]
    rw [Nat.cast_sub hij.le, Nat.cast_sub mono]
    ring
  have aux (k : ℕ) (hk : (A*B).coeff k ≠ 0) :
      score p L T (A*B) i ≤ score p L T (A*B) k ∧
      (score p L T (A*B) i = score p L T (A*B) k → i ≤ k ∧ k ≤ j) := by
    have hk' := le_natDegree_of_ne_zero hk
    rw [natDegree_mul (show A ≠ 0 by intro h; simp [h] at a)
      (show B ≠ 0 by intro h; simp [h] at b),deg] at hk'
    have h := bound k hk'
    unfold score
    zify at h
    refine ⟨by linarith, fun e => maximal k hk' ?_⟩
    zify
    linarith
  have left : Best p L T false (A*B) i := by
    refine ⟨nz _ (by omega),fun k hk => ⟨(aux k hk).1,fun e => ?_⟩⟩
    simpa [tie] using ((aux k hk).2 e).1
  have right : Best p L T true (A*B) j := by
    refine ⟨nz _ hj,fun k hk => ?_⟩
    rw [← eq]
    exact ⟨(aux k hk).1,fun e => by simpa [tie] using ((aux k hk).2 e).2⟩
  obtain ⟨x,y,ex,cx,ax,by',_⟩ := endpoints hp hl a b left
  obtain ⟨z,t,ez,cz,az,bt,_⟩ := endpoints hp hl a b right
  obtain ⟨hx,hv,he⟩ := spanBest hl ax az
  have hy := (spanBest hl by' bt).1
  dsimp only
  rw [cx,cz]
  exact ⟨z-x,_,(Nat.add_sub_of_le hx).symm,(Nat.add_sub_of_le hv).symm,
    by dsimp [L]; omega,he⟩

private def seqA (k : ℕ) := Nat.centralBinom k ^ 2 / (k+1)

private noncomputable def rev (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n+1), C (seqA (n-k) : ℤ) * X^k

private lemma peel {R : Type*} [CommRing R] [IsDomain R] (F : R[X])
    (hf : F.Monic) (hn : 0 < F.natDegree) :
    ∃ P Q : R[X], P.Monic ∧ Q.Monic ∧ P*Q = F ∧ Irreducible P ∧ 0 < P.natDegree := by
  by_cases hi : Irreducible F
  · exact ⟨F,1,hf,monic_one,mul_one _,hi,hn⟩
  rw [hf.irreducible_iff_natDegree] at hi
  have ne : F ≠ 1 := by intro h; simp [h] at hn
  have bad := (not_and.mp hi) ne
  push Not at bad
  obtain ⟨a,b,ha,hb,e,na,nb⟩ := bad
  have ed := ha.natDegree_mul hb
  rw [e] at ed
  have lt : a.natDegree < F.natDegree := by omega
  obtain ⟨P,Q,hP,hQ,hE,hI,hD⟩ := peel a ha (by omega)
  exact ⟨P,Q*b,hP,hQ.mul hb,by rw [← mul_assoc,hE,e],hI,hD⟩
termination_by F.natDegree
decreasing_by all_goals exact lt

private lemma liftDeg (F : ℤ[X]) (hf : F.Monic) (g h : ℚ[X])
    (he : F.map (Int.castRingHom ℚ) = g*h) :
    ∃ G H : ℤ[X], G.Monic ∧ H.Monic ∧ G*H = F ∧ G.natDegree = g.natDegree := by
  let ι := Int.castRingHom ℚ
  have nz : g*h ≠ 0 := he ▸ (hf.map ι).ne_zero
  have ng := left_ne_zero_of_mul nz
  have nh := right_ne_zero_of_mul nz
  by_cases hd : F.natDegree = 0
  · have e := congrArg natDegree he
    rw [hf.natDegree_map,natDegree_mul ng nh] at e
    exact ⟨1,F,monic_one,hf,one_mul _,by rw [natDegree_one]; omega⟩
  obtain ⟨P,Q,a,b,e,irr,pos⟩ := peel F hf (by omega)
  have lt : Q.natDegree < F.natDegree := by
    rw [← e,a.natDegree_mul b]
    omega
  have ip : Irreducible (P.map ι) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast a.isPrimitive).mp irr
  have ep : P.map ι * Q.map ι = g*h := by rw [← Polynomial.map_mul,e]; exact he
  rcases ip.prime.dvd_mul.mp (show P.map ι ∣ g*h from ⟨_,ep.symm⟩) with d | d
  · obtain ⟨t,et⟩ := d
    rw [et,mul_assoc] at ep
    obtain ⟨G,H,u,v,w,z⟩ := liftDeg Q b t h (mul_left_cancel₀ ip.ne_zero ep)
    have nt : t ≠ 0 := right_ne_zero_of_mul (et ▸ ng : P.map ι * t ≠ 0)
    exact ⟨P*G,H,a.mul u,v,by rw [mul_assoc,w,e],
      by rw [a.natDegree_mul u,et,natDegree_mul ip.ne_zero nt,a.natDegree_map,z]⟩
  · obtain ⟨t,et⟩ := d
    rw [et,mul_left_comm g] at ep
    obtain ⟨G,H,u,v,w,z⟩ := liftDeg Q b g t (mul_left_cancel₀ ip.ne_zero ep)
    exact ⟨G,P*H,u,a.mul v,by rw [mul_left_comm,w,e],z⟩
termination_by F.natDegree
decreasing_by all_goals exact lt

private lemma seqNZ (k : ℕ) : (seqA k : ℤ) ≠ 0 := by
  have h : 0 < seqA k := aN_pos true k
  exact_mod_cast h.ne'

private lemma liftQ {n : ℕ} {g : ℚ[X]} (hg : g ∣ polyQ n) :
    ∃ G H : ℤ[X], G.Monic ∧ H.Monic ∧ G*H = rev n ∧ G.natDegree = g.natDegree := by
  obtain ⟨h,e⟩ := hg
  have ez : (polyQ n).coeff 0 = 1 := by
    simpa [Nat.centralBinom] using coeff_family true n 0
  rw [e,mul_coeff_zero] at ez
  have ng : g.coeff 0 ≠ 0 := by intro hh; simp [hh] at ez
  have et : (∑ k ∈ Finset.range (n+1), C ((seqA k : ℤ) : ℚ) * X^k) = polyQ n :=
    trunc_eq_family true n
  have er := reverse_trunc_eq (fun k => (seqA k : ℤ)) n (seqNZ n)
  change (∑ k ∈ Finset.range (n+1), C ((seqA k : ℤ) : ℚ) * X^k).reverse =
    (rev n).map (Int.castRingHom ℚ) at er
  rw [et,e,reverse_mul_of_domain] at er
  obtain ⟨G,H,a,b,c,d⟩ := liftDeg (rev n) (f_monic true n) _ _ er.symm
  rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr ng),Nat.sub_zero] at d
  exact ⟨G,H,a,b,c,d⟩

private theorem val_at_least_three {r k : ℕ} (hr : 1 ≤ r)
    (h₁ : 2^(r+1) < k) (h₂ : k < 2^(r+1+1)) :
    3 ≤ (Nat.centralBinom k ^ 2 / (k+1)).factorization 2 := by
  have h := aN_val true k
  change (Nat.centralBinom k ^ 2 / (k+1)).factorization 2 =
    2 * (Nat.centralBinom k).factorization 2 - (k+1).factorization 2 at h
  have hc := central_val_between (r+1) k h₁ h₂
  have hk5 : 5 ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ r+1 by omega)).trans_lt h₁
  have hv := (Nat.factorization_le_iff_dvd (by omega : k+1 ≠ 0)
    (Nat.centralBinom_ne_zero k)).mpr (Nat.succ_dvd_centralBinom k) 2
  rw [h]
  by_cases he : 2 ∣ k
  · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k+1)]
    omega
  · by_cases hc3 : 3 ≤ (Nat.centralBinom k).factorization 2
    · omega
    · have hs2 : (Nat.digits 2 k).sum = 2 := by
        rw [central_val k] at hc hc3
        omega
      rw [Nat.digits_def' (by decide) (by omega : 0 < k), List.sum_cons,
        show k%2=1 by omega] at hs2
      obtain ⟨j, hj⟩ := (digit_sum_eq_one_iff (k/2)).mp (by omega)
      have hj1 : 1 ≤ j := by
        by_contra! h
        have h0 : j = 0 := by omega
        rw [h0, pow_zero] at hj
        omega
      have he2 : 2 ∣ k / 2 := hj.symm ▸ even_pow2 j hj1
      have hk1 : k+1 = 2*(k/2+1) := by omega
      rw [hk1, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k/2+1)]
      omega


private lemma initial {r n : ℕ} (hr : 3 ≤ r) (hn : n ≤ 3*2^r) :
    (seqA (2^(r+1))).factorization 2 = 2 ∧
    ∀ k ≤ n, k ≤ 2^r * (seqA k).factorization 2 ∧
      (k = 2^r * (seqA k).factorization 2 → k = 0 ∨ k = 2^(r+1)) := by
  have ep : (seqA (2^(r+1))).factorization 2 = 2 :=
    pow2_aN_val true (r+1) (by omega)
  refine ⟨ep,fun k hk => ?_⟩
  have hs : 2^3 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  rw [pow_succ]
  by_cases h : k = 2^r*2
  · rw [pow_succ] at ep
    simp [h,ep]
  by_cases hz : k = 0
  · simp [hz]
  by_cases ho : k = 1
  · have hv : (seqA 1).factorization 2 = 1 := by
      rw [show seqA 1 = 2 by decide,Nat.prime_two.factorization_self]
    rw [ho,hv,mul_one]
    omega
  by_cases he : k < 2^r*2
  · have nz : seqA k ≠ 0 := (show 0 < seqA k from aN_pos true k).ne'
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
      (show 2^2 ∣ seqA k from aN_four_dvd_Q k (by omega))
    have := Nat.mul_le_mul_left (2^r) hv
    omega
  have lo : 2^(r+1) < k := by rw [pow_succ]; omega
  have hi : k < 2^(r+1+1) := by rw [pow_succ,pow_succ]; omega
  have hv : 3 ≤ (seqA k).factorization 2 := val_at_least_three (by omega) lo hi
  have := Nat.mul_le_mul_left (2^r) hv
  by_cases ht : k = 3*2^r
  · have ev : 2 ∣ k := ht.symm ▸ dvd_mul_of_dvd_right (even_pow2 r (by omega)) 3
    have e := aN_val true k
    change (seqA k).factorization 2 =
      2 * (Nat.centralBinom k).factorization 2 - (k+1).factorization 2 at e
    rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k+1)] at e
    have := Nat.mul_le_mul_left (2^r) (show 4 ≤ (seqA k).factorization 2 by omega)
    omega
  omega

private lemma evenTop {r n : ℕ} {A B : ℤ[X]} (hr : 3 ≤ r) (hn : n ≤ 3*2^r)
    (a : A.coeff 0 = 1) (b : B.coeff 0 = 1) (pos : 0 < A.natDegree)
    (deg : (A*B).natDegree = n) (cf : ∀ k ≤ n, (A*B).coeff k = (seqA k : ℤ)) :
    (2 : ℤ) ∣ A.leadingCoeff := by
  have h : Best 2 (2^r) 1 false (A*B) 0 := by
    have z : (A*B).coeff 0 = 1 := by simp [mul_coeff_zero,a,b]
    refine ⟨by simp [z],fun k hk => ⟨?_,by simp [tie]⟩⟩
    have kn := le_natDegree_of_ne_zero hk
    rw [deg] at kn
    have hh := ((initial hr hn).2 k kn).1
    simp [score,z,cf k kn,ord]
    <;> exact_mod_cast hh
  obtain ⟨x,y,e,_,ax,_,es⟩ := endpoints Nat.prime_two (by positivity) a b h
  have ex : x = 0 := by omega
  subst x
  have nz : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at a)
  have ineq := (ax.2 A.natDegree (by rwa [coeff_natDegree])).1
  by_contra nd
  have hv : ord 2 A.leadingCoeff = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      exact nd ((absDvd 2 A.leadingCoeff).mpr hd))
  unfold score at ineq
  rw [ex,coeff_natDegree,hv,a] at ineq
  simp [ord] at ineq
  omega

private lemma constraints {n : ℕ} {G H : ℤ[X]} (a : G.Monic) (b : H.Monic)
    (e : G*H = rev n) (pos : 0 < G.natDegree) :
    G.coeff 0 ≠ 0 ∧ G.coeff 0 ∣ (seqA n : ℤ) ∧
    (∀ p : ℕ, p.Prime → p ≤ 2*n →
      Faces (fun k => (seqA k).factorization p) n G.natDegree (ord p (G.coeff 0))) ∧
    (∀ r : ℕ, 3 ≤ r → n ≤ 3*2^r → (2 : ℤ) ∣ G.coeff 0) := by
  have rc (i : ℕ) : (rev n).coeff i = if i ≤ n then (seqA (n-i) : ℤ) else 0 :=
    f_coeff true n i
  have rd : (rev n).natDegree = n := f_deg true n
  have z := rc 0
  rw [← e,mul_coeff_zero,if_pos (Nat.zero_le _),Nat.sub_zero] at z
  have nz : G.coeff 0 * H.coeff 0 ≠ 0 := z.symm ▸ seqNZ n
  have g := left_ne_zero_of_mul nz
  have h := right_ne_zero_of_mul nz
  have dg : G.reverse.natDegree = G.natDegree := by
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr g),Nat.sub_zero]
  have dh : H.reverse.natDegree = H.natDegree := by
    rw [reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr h),Nat.sub_zero]
  have ga : G.reverse.coeff 0 = 1 := by
    rw [coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree,a.leadingCoeff]
  have hb : H.reverse.coeff 0 = 1 := by
    rw [coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree,b.leadingCoeff]
  have lc : G.reverse.leadingCoeff = G.coeff 0 := by
    rw [← coeff_natDegree,dg,coeff_reverse,revAt_le le_rfl,Nat.sub_self]
  have ds : G.reverse.natDegree + H.reverse.natDegree = n := by
    rw [dg,dh,← a.natDegree_mul b,e,rd]
  have cf (k : ℕ) (hk : k ≤ n) :
      (G.reverse*H.reverse).coeff k = (seqA k : ℤ) := by
    rw [← reverse_mul_of_domain,e,coeff_reverse,rd,revAt_le hk,rc,
      if_pos (Nat.sub_le _ _),Nat.sub_sub_self hk]
  refine ⟨g,⟨_,z.symm⟩,?_,?_⟩
  · intro p hp _
    have res := dumas hp ga hb ds (fun k hk => by rw [cf k hk]; exact seqNZ k)
    rw [dg,lc] at res
    have ev : (fun k => ord p ((G.reverse*H.reverse).coeff k)) =
        (fun k => if k ≤ n then (seqA k).factorization p else 0) := by
      funext k
      by_cases hk : k ≤ n
      · simp [cf k hk,hk,ord]
      · have hd : (G.reverse*H.reverse).natDegree = n := by
          rw [natDegree_mul (by intro he; simp [he] at ga)
            (by intro he; simp [he] at hb),ds]
        rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg hk]
        simp [ord]
    rw [ev] at res
    obtain ⟨u,w,u0,w0,un,wn,step⟩ := res
    refine ⟨u,w,u0,w0,un,wn,?_⟩
    intro i j hij hj
    specialize step i j hij hj
    simp only [if_pos hj,if_pos (hij.le.trans hj)] at step
    intro L T low mx
    apply step
    · intro k hk
      simpa only [if_pos hk] using low k hk
    · intro k hk
      simpa only [if_pos hk] using mx k hk
  · intro r hr hn
    rw [← lc]
    refine evenTop hr hn ga hb (by rw [dg]; exact pos) ?_ cf
    rw [natDegree_mul (by intro he; simp [he] at ga)
      (by intro he; simp [he] at hb),ds]

-- Low coefficients first. The checker uses only natural arithmetic.
private def plus : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::s, b::t => (a+b)::plus s t

private def times (b : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a::s => plus (b.map (a * ·)) (0::times b s)

private def zeros (p : ℕ) : List ℕ → Bool
  | [] => true
  | a::s => a % p == 0 && zeros p s

private def check (p : ℕ) : List ℕ → List ℕ → Bool
  | [], t => zeros p t
  | a::s, [] => a % p == 0 && check p s []
  | a::s, b::t => a % p == b % p && check p s t

private def raw : ℕ → List ℕ
  | 0 => [seqA 0]
  | n+1 => seqA (n+1)::raw n

variable {K : Type} [Field K]

private def ev (x : K) : List ℕ → K
  | [] => 0
  | a::s => (a : K) + x * ev x s

private lemma evPlus (x : K) (s t : List ℕ) :
    ev x (plus s t) = ev x s + ev x t := by
  induction s generalizing t with
  | nil => simp [plus,ev]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,ev]
    | cons b t => simp only [plus,ev,ih,Nat.cast_add]; ring

private lemma evTimes (x : K) (s t : List ℕ) :
    ev x (times s t) = ev x s * ev x t := by
  have scale (a : ℕ) (u : List ℕ) : ev x (u.map (a * ·)) = (a : K) * ev x u := by
    induction u with
    | nil => simp [ev]
    | cons b u ih => simp only [List.map_cons,ev,ih,Nat.cast_mul]; ring
  induction t with
  | nil => simp [times,ev]
  | cons a t ih =>
    rw [times,evPlus,scale,ev,ih,ev,Nat.cast_zero]
    ring

private lemma checked {p : ℕ} (x : K) (hp : (p : K) = 0) (s t : List ℕ)
    (h : check p s t = true) : ev x s = ev x t := by
  have red (a : ℕ) : ((a % p : ℕ) : K) = (a : K) := by
    have e := congrArg (fun i : ℕ => (i : K)) (Nat.mod_add_div a p)
    simpa [hp] using e
  induction s generalizing t with
  | nil =>
    rw [check] at h
    induction t with
    | nil => rfl
    | cons b t ih =>
      rw [zeros,Bool.and_eq_true,beq_iff_eq] at h
      have z := red b
      rw [h.1,Nat.cast_zero] at z
      simp [ev,z.symm,show ev x t = 0 from (ih h.2).symm]
  | cons a s ih =>
    cases t with
    | nil =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at h
      have z := red a
      rw [h.1,Nat.cast_zero] at z
      simp [ev,z.symm,show ev x s = 0 from ih [] h.2]
    | cons b t =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at h
      rw [ev,ev,ih t h.2,← red a,h.1,red]

private lemma productStep {p : ℕ} {x : K} (hp : (p : K) = 0) {f : List ℕ}
    (hf : ev x f = 0) (a b r q : List ℕ)
    (h : check p (times a b) (plus r (times f q)) = true) :
    ev x r = ev x a * ev x b := by
  have e := checked x hp _ _ h
  rw [evTimes,evPlus,evTimes,hf,zero_mul,add_zero] at e
  exact e.symm

private lemma bezout {p : ℕ} {x : K} (hp : (p : K) = 0) {f : List ℕ}
    (hf : ev x f = 0) (r v u : List ℕ)
    (h : check p (plus (times r v) (times f u)) (plus [1] (times [0,1] v)) = true) :
    ev x r ≠ x := by
  have e := checked x hp _ _ h
  intro eq
  simp only [evPlus,evTimes,hf,eq,ev,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,
    zero_add,mul_one,zero_mul] at e
  exact one_ne_zero (add_right_cancel (e.symm.trans (zero_add _).symm))

private lemma rawEval {p : ℕ} (φ : (ZMod p)[X] →+* K) (n : ℕ) :
    φ ((rev n).map (Int.castRingHom (ZMod p))) = ev (φ X) (raw n) := by
  induction n with
  | zero => simp [rev,raw,ev]
  | succ n ih =>
    have recE : rev (n+1) = C (seqA (n+1) : ℤ) + X * rev n := by
      unfold rev
      rw [Finset.sum_range_succ',Finset.mul_sum]
      simp only [Nat.sub_zero,pow_zero,mul_one,Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ]
      ring
    rw [recE,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      map_add,map_mul,ih,raw,ev]
    simp

private def Cert (n p : ℕ) : Prop :=
  ∀ (E : Type) [Field E] (x : E), (p : E) = 0 → ev x (raw n) = 0 →
    ∀ j : ℕ, 1 ≤ j → j ≤ n/2 → x^(p^j) ≠ x

private lemma reject {p n : ℕ} [Fact p.Prime] (cert : Cert n p)
    {G H : (ZMod p)[X]} (a : G.Monic)
    (e : G*H = (rev n).map (Int.castRingHom (ZMod p)))
    (lo : 0 < G.natDegree) (hi : G.natDegree ≤ n/2) : False := by
  classical
  obtain ⟨P,Q,hP,hQ,pq,irr,pos⟩ := peel G a lo
  have ht := hP.natDegree_mul hQ
  rw [pq] at ht
  let : Fact (Irreducible P) := ⟨irr⟩
  let φ := AdjoinRoot.mk P
  have hz : ev (φ X) (raw n) = 0 := by
    rw [← rawEval φ,← e,← pq,map_mul,map_mul]
    simp [φ,AdjoinRoot.mk_self]
  have hp : (p : AdjoinRoot P) = 0 := by
    have hv : (p : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ p
    rw [← map_natCast φ,hv,map_zero]
  have ne := cert (AdjoinRoot P) (φ X) hp hz P.natDegree pos (by omega)
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  let equiv := pb.basis.equivFun.toEquiv
  let : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ equiv.symm
  have card : Fintype.card (AdjoinRoot P) = p ^ P.natDegree := by
    rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  apply ne
  rw [← card]
  exact FiniteField.pow_card _

private lemma modularIrred {p n : ℕ} [Fact p.Prime] (cert : Cert n p) (hn : 0 < n) :
    Irreducible ((rev n).map (Int.castRingHom (ZMod p))) := by
  have hm : (rev n).Monic := f_monic true n
  have hd : ((rev n).map (Int.castRingHom (ZMod p))).natDegree = n := by
    rw [hm.natDegree_map]
    exact f_deg true n
  rw [(hm.map (Int.castRingHom (ZMod p))).irreducible_iff_natDegree]
  constructor
  · intro he
    rw [he,natDegree_one] at hd
    omega
  · intro a b ha hb e
    have hs := ha.natDegree_mul hb
    rw [e,hd] at hs
    by_contra! h
    obtain ⟨na,nb⟩ := h
    by_cases hle : a.natDegree ≤ n/2
    · exact reject cert ha e (by omega) hle
    · exact reject cert hb ((mul_comm b a).trans e) (by omega) (by omega)

private lemma small {p n : ℕ} [Fact p.Prime] (cert : Cert n p)
    {G H : ℤ[X]} (a : G.Monic) (e : G*H = rev n)
    (lo : 2 ≤ G.natDegree) (hi : G.natDegree ≤ n/2) : False := by
  have hm : (rev n).Monic := f_monic true n
  have hd : (rev n).natDegree = n := f_deg true n
  have ir := monic_int_irr_of_map hm (modularIrred cert (by omega))
  have nz : G*H ≠ 0 := by rw [e]; exact hm.ne_zero
  have hs := natDegree_mul a.ne_zero (right_ne_zero_of_mul nz)
  rw [e,hd] at hs
  rcases (irreducible_iff.mp ir).2 e.symm with h | h
  · have := natDegree_eq_zero_of_isUnit h
    omega
  · have := natDegree_eq_zero_of_isUnit h
    omega


private lemma cert5step1 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [10584, 980, 100, 12, 2, 1] = 0) :
    ev x [1, 0, 0, 3, 3] = (ev x [0, 1])^5 ∧ ev x [1, 0, 0, 3, 3] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [1, 0, 0, 3, 3] = (ev x [0, 1])^5 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 1] [1, 0, 0, 3, 3] [1] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [1, 0, 0, 3, 3] [3, 0, 4, 3, 1] [2, 2, 4, 2] (by decide)⟩

private lemma cert5step2 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [10584, 980, 100, 12, 2, 1] = 0) :
    ev x [0, 4, 0, 0, 3] = (ev x [1, 0, 0, 3, 3])^5 ∧ ev x [0, 4, 0, 0, 3] ≠ x := by
  have h0 : ev x [1, 0, 0, 3, 3] = (ev x [1, 0, 0, 3, 3])^1 := (pow_one _).symm
  have h1 : ev x [4, 1, 0, 4, 3] = (ev x [1, 0, 0, 3, 3])^2 := by
    have e := productStep hp hf [1, 0, 0, 3, 3] [1, 0, 0, 3, 3] [4, 1, 0, 4, 3] [3, 1, 0, 4] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [3, 4, 2, 2, 1] = (ev x [1, 0, 0, 3, 3])^4 := by
    have e := productStep hp hf [4, 1, 0, 4, 3] [4, 1, 0, 4, 3] [3, 4, 2, 2, 1] [2, 1, 1, 4] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 4, 0, 0, 3] = (ev x [1, 0, 0, 3, 3])^5 := by
    have e := productStep hp hf [3, 4, 2, 2, 1] [1, 0, 0, 3, 3] [0, 4, 0, 0, 3] [2, 0, 3, 3] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [0, 4, 0, 0, 3] [3, 1, 1, 0, 3] [4, 4, 3, 1] (by decide)⟩

private lemma cert5 : Cert 5 5 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [10584, 980, 100, 12, 2, 1] = raw 5 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(5^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert5step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert5step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  norm_num at hi
  interval_cases j <;> assumption

private lemma cert6step1 (x : K) (hp : (23 : K) = 0)
    (hf : ev x [121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [13, 4, 21, 15, 14, 19] = (ev x [0, 1])^23 ∧ ev x [13, 4, 21, 15, 14, 19] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 0, 0, 0, 0, 1] = (ev x [0, 1])^5 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 1] [0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [11, 11, 9, 0, 9, 4] = (ev x [0, 1])^10 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 1] [11, 11, 9, 0, 9, 4] [11, 9, 15, 21, 1] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [4, 18, 1, 0, 21, 1] = (ev x [0, 1])^11 := by
    have e := productStep hp hf [11, 11, 9, 0, 9, 4] [0, 1] [4, 18, 1, 0, 21, 1] [4] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [10, 19, 4, 9, 22, 13] = (ev x [0, 1])^22 := by
    have e := productStep hp hf [4, 18, 1, 0, 21, 1] [4, 18, 1, 0, 21, 1] [10, 19, 4, 9, 22, 13] [17, 12, 4, 17, 1] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [13, 4, 21, 15, 14, 19] = (ev x [0, 1])^23 := by
    have e := productStep hp hf [10, 19, 4, 9, 22, 13] [0, 1] [13, 4, 21, 15, 14, 19] [13] (by decide)
    rw [h6,← pow_succ] at e; exact e
  exact ⟨h7,bezout hp hf [13, 4, 21, 15, 14, 19] [14, 20, 15, 11, 5, 2] [20, 14, 11, 22, 8] (by decide)⟩

private lemma cert6step2 (x : K) (hp : (23 : K) = 0)
    (hf : ev x [121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [18, 5, 4, 8, 1, 9] = (ev x [13, 4, 21, 15, 14, 19])^23 ∧ ev x [18, 5, 4, 8, 1, 9] ≠ x := by
  have h0 : ev x [13, 4, 21, 15, 14, 19] = (ev x [13, 4, 21, 15, 14, 19])^1 := (pow_one _).symm
  have h1 : ev x [18, 8, 13, 16, 12, 3] = (ev x [13, 4, 21, 15, 14, 19])^2 := by
    have e := productStep hp hf [13, 4, 21, 15, 14, 19] [13, 4, 21, 15, 14, 19] [18, 8, 13, 16, 12, 3] [10, 13, 11, 17, 16] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [16, 18, 20, 15, 18, 18] = (ev x [13, 4, 21, 15, 14, 19])^4 := by
    have e := productStep hp hf [18, 8, 13, 16, 12, 3] [18, 8, 13, 16, 12, 3] [16, 18, 20, 15, 18, 18] [14, 16, 1, 8, 9] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [2, 15, 10, 11, 20, 4] = (ev x [13, 4, 21, 15, 14, 19])^5 := by
    have e := productStep hp hf [16, 18, 20, 15, 18, 18] [13, 4, 21, 15, 14, 19] [2, 15, 10, 11, 20, 4] [1, 20, 11, 2, 20] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [8, 16, 16, 5, 21] = (ev x [13, 4, 21, 15, 14, 19])^10 := by
    have e := productStep hp hf [2, 15, 10, 11, 20, 4] [2, 15, 10, 11, 20, 4] [8, 16, 16, 5, 21] [4, 18, 17, 13, 16] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [19, 13, 16, 14, 18, 14] = (ev x [13, 4, 21, 15, 14, 19])^11 := by
    have e := productStep hp hf [8, 16, 16, 5, 21] [13, 4, 21, 15, 14, 19] [19, 13, 16, 14, 18, 14] [7, 8, 5, 8] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [5, 21, 12, 2, 11, 8] = (ev x [13, 4, 21, 15, 14, 19])^22 := by
    have e := productStep hp hf [19, 13, 16, 14, 18, 14] [19, 13, 16, 14, 18, 14] [5, 21, 12, 2, 11, 8] [12, 12, 3, 20, 12] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [18, 5, 4, 8, 1, 9] = (ev x [13, 4, 21, 15, 14, 19])^23 := by
    have e := productStep hp hf [5, 21, 12, 2, 11, 8] [13, 4, 21, 15, 14, 19] [18, 5, 4, 8, 1, 9] [22, 7, 18, 17, 14] (by decide)
    rw [h6,← pow_succ] at e; exact e
  exact ⟨h7,bezout hp hf [18, 5, 4, 8, 1, 9] [20, 22, 12, 14, 8, 13] [14, 3, 17, 11, 21] (by decide)⟩

private lemma cert6step3 (x : K) (hp : (23 : K) = 0)
    (hf : ev x [121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [2, 1, 9, 2, 13, 21] = (ev x [18, 5, 4, 8, 1, 9])^23 ∧ ev x [2, 1, 9, 2, 13, 21] ≠ x := by
  have h0 : ev x [18, 5, 4, 8, 1, 9] = (ev x [18, 5, 4, 8, 1, 9])^1 := (pow_one _).symm
  have h1 : ev x [19, 12, 22, 16, 7, 1] = (ev x [18, 5, 4, 8, 1, 9])^2 := by
    have e := productStep hp hf [18, 5, 4, 8, 1, 9] [18, 5, 4, 8, 1, 9] [19, 12, 22, 16, 7, 1] [17, 15, 13, 17, 12] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [17, 18, 10, 21, 7, 18] = (ev x [18, 5, 4, 8, 1, 9])^4 := by
    have e := productStep hp hf [19, 12, 22, 16, 7, 1] [19, 12, 22, 16, 7, 1] [17, 18, 10, 21, 7, 18] [1, 3, 22, 12, 1] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [8, 15, 7, 13, 17, 4] = (ev x [18, 5, 4, 8, 1, 9])^5 := by
    have e := productStep hp hf [17, 18, 10, 21, 7, 18] [18, 5, 4, 8, 1, 9] [8, 15, 7, 13, 17, 4] [1, 1, 9, 10, 1] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [13, 17, 15, 13, 21, 10] = (ev x [18, 5, 4, 8, 1, 9])^10 := by
    have e := productStep hp hf [8, 15, 7, 13, 17, 4] [8, 15, 7, 13, 17, 4] [13, 17, 15, 13, 21, 10] [18, 10, 16, 12, 16] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [22, 12, 12, 16, 5, 16] = (ev x [18, 5, 4, 8, 1, 9])^11 := by
    have e := productStep hp hf [13, 17, 15, 13, 21, 10] [18, 5, 4, 8, 1, 9] [22, 12, 12, 16, 5, 16] [18, 12, 20, 19, 21] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [1, 10, 16, 13, 13, 9] = (ev x [18, 5, 4, 8, 1, 9])^22 := by
    have e := productStep hp hf [22, 12, 12, 16, 5, 16] [22, 12, 12, 16, 5, 16] [1, 10, 16, 13, 13, 9] [0, 11, 9, 16, 3] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [2, 1, 9, 2, 13, 21] = (ev x [18, 5, 4, 8, 1, 9])^23 := by
    have e := productStep hp hf [1, 10, 16, 13, 13, 9] [18, 5, 4, 8, 1, 9] [2, 1, 9, 2, 13, 21] [7, 5, 15, 10, 12] (by decide)
    rw [h6,← pow_succ] at e; exact e
  exact ⟨h7,bezout hp hf [2, 1, 9, 2, 13, 21] [8, 12, 17, 8, 13, 18] [15, 15, 8, 19, 13] (by decide)⟩

private lemma cert6 : Cert 6 23 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [121968, 10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [121968, 10584, 980, 100, 12, 2, 1] = raw 6 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(23^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert6step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert6step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  obtain ⟨e3,ne3⟩ := cert6step3 x hp hf'
  rw [e2,← pow_mul,← pow_succ] at e3
  rw [e3] at ne3
  norm_num at hi
  interval_cases j <;> assumption

private lemma cert9step1 (x : K) (hp : (71 : K) = 0)
    (hf : ev x [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [70, 40, 53, 20, 27, 5, 62, 14, 67] = (ev x [0, 1])^71 ∧ ev x [70, 40, 53, 20, 27, 5, 62, 14, 67] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 0, 0, 0, 0, 0, 0, 0, 1] = (ev x [0, 1])^8 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [7, 21, 57, 58, 56, 12, 5, 15, 35] = (ev x [0, 1])^16 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 1] [7, 21, 57, 58, 56, 12, 5, 15, 35] [6, 62, 59, 4, 11, 63, 69, 1] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [29, 31, 57, 52, 25, 49, 62, 11, 16] = (ev x [0, 1])^17 := by
    have e := productStep hp hf [7, 21, 57, 58, 56, 12, 5, 15, 35] [0, 1] [29, 31, 57, 52, 25, 49, 62, 11, 16] [35] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [68, 65, 68, 37, 43, 59, 6, 35, 66] = (ev x [0, 1])^34 := by
    have e := productStep hp hf [29, 31, 57, 52, 25, 49, 62, 11, 16] [29, 31, 57, 52, 25, 49, 62, 11, 16] [68, 65, 68, 37, 43, 59, 6, 35, 66] [17, 66, 64, 55, 0, 63, 53, 43] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [6, 24, 70, 18, 62, 44, 62, 66, 45] = (ev x [0, 1])^35 := by
    have e := productStep hp hf [68, 65, 68, 37, 43, 59, 6, 35, 66] [0, 1] [6, 24, 70, 18, 62, 44, 62, 66, 45] [66] (by decide)
    rw [h6,← pow_succ] at e; exact e
  have h8 : ev x [9, 42, 59, 43, 17, 27, 24, 45, 60] = (ev x [0, 1])^70 := by
    have e := productStep hp hf [6, 24, 70, 18, 62, 44, 62, 66, 45] [6, 24, 70, 18, 62, 44, 62, 66, 45] [9, 42, 59, 43, 17, 27, 24, 45, 60] [58, 15, 21, 19, 42, 32, 44, 37] (by decide)
    rw [h7,← pow_add] at e; exact e
  have h9 : ev x [70, 40, 53, 20, 27, 5, 62, 14, 67] = (ev x [0, 1])^71 := by
    have e := productStep hp hf [9, 42, 59, 43, 17, 27, 24, 45, 60] [0, 1] [70, 40, 53, 20, 27, 5, 62, 14, 67] [60] (by decide)
    rw [h8,← pow_succ] at e; exact e
  exact ⟨h9,bezout hp hf [70, 40, 53, 20, 27, 5, 62, 14, 67] [21, 4, 47, 61, 15, 16, 0, 28, 28] [42, 43, 43, 58, 23, 21, 64, 41] (by decide)⟩

private lemma cert9step2 (x : K) (hp : (71 : K) = 0)
    (hf : ev x [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [53, 14, 6, 16, 24, 42, 22, 45, 44] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^71 ∧ ev x [53, 14, 6, 16, 24, 42, 22, 45, 44] ≠ x := by
  have h0 : ev x [70, 40, 53, 20, 27, 5, 62, 14, 67] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^1 := (pow_one _).symm
  have h1 : ev x [0, 5, 53, 52, 68, 9, 5, 13, 27] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^2 := by
    have e := productStep hp hf [70, 40, 53, 20, 27, 5, 62, 14, 67] [70, 40, 53, 20, 27, 5, 62, 14, 67] [0, 5, 53, 52, 68, 9, 5, 13, 27] [60, 26, 28, 46, 31, 9, 69, 16] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [39, 42, 13, 28, 48, 48, 58, 37, 56] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^4 := by
    have e := productStep hp hf [0, 5, 53, 52, 68, 9, 5, 13, 27] [0, 5, 53, 52, 68, 9, 5, 13, 27] [39, 42, 13, 28, 48, 48, 58, 37, 56] [3, 58, 66, 27, 11, 19, 25, 19] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [42, 34, 0, 41, 31, 5, 66, 68, 62] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^8 := by
    have e := productStep hp hf [39, 42, 13, 28, 48, 48, 58, 37, 56] [39, 42, 13, 28, 48, 48, 58, 37, 56] [42, 34, 0, 41, 31, 5, 66, 68, 62] [61, 25, 69, 21, 39, 49, 2, 12] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [17, 47, 8, 12, 42, 9, 46, 18, 10] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^16 := by
    have e := productStep hp hf [42, 34, 0, 41, 31, 5, 66, 68, 62] [42, 34, 0, 41, 31, 5, 66, 68, 62] [17, 47, 8, 12, 42, 9, 46, 18, 10] [24, 20, 42, 38, 59, 53, 34, 10] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [68, 41, 45, 34, 42, 45, 8, 24, 66] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^17 := by
    have e := productStep hp hf [17, 47, 8, 12, 42, 9, 46, 18, 10] [70, 40, 53, 20, 27, 5, 62, 14, 67] [68, 41, 45, 34, 42, 45, 8, 24, 66] [12, 37, 26, 31, 53, 20, 6, 31] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [27, 35, 57, 40, 57, 26, 53, 53, 16] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^34 := by
    have e := productStep hp hf [68, 41, 45, 34, 42, 45, 8, 24, 66] [68, 41, 45, 34, 42, 45, 8, 24, 66] [27, 35, 57, 40, 57, 26, 53, 53, 16] [56, 70, 33, 43, 1, 66, 65, 25] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [69, 26, 21, 12, 56, 68, 18, 13, 19] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^35 := by
    have e := productStep hp hf [27, 35, 57, 40, 57, 26, 53, 53, 16] [70, 40, 53, 20, 27, 5, 62, 14, 67] [69, 26, 21, 12, 56, 68, 18, 13, 19] [62, 14, 14, 70, 18, 22, 69, 7] (by decide)
    rw [h6,← pow_succ] at e; exact e
  have h8 : ev x [3, 27, 63, 60, 3, 21, 17, 56, 6] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^70 := by
    have e := productStep hp hf [69, 26, 21, 12, 56, 68, 18, 13, 19] [69, 26, 21, 12, 56, 68, 18, 13, 19] [3, 27, 63, 60, 3, 21, 17, 56, 6] [60, 35, 44, 16, 16, 30, 56, 6] (by decide)
    rw [h7,← pow_add] at e; exact e
  have h9 : ev x [53, 14, 6, 16, 24, 42, 22, 45, 44] = (ev x [70, 40, 53, 20, 27, 5, 62, 14, 67])^71 := by
    have e := productStep hp hf [3, 27, 63, 60, 3, 21, 17, 56, 6] [70, 40, 53, 20, 27, 5, 62, 14, 67] [53, 14, 6, 16, 24, 42, 22, 45, 44] [48, 51, 31, 30, 64, 69, 50, 47] (by decide)
    rw [h8,← pow_succ] at e; exact e
  exact ⟨h9,bezout hp hf [53, 14, 6, 16, 24, 42, 22, 45, 44] [24, 0, 48, 19, 5, 70, 46, 65, 7] [65, 51, 56, 59, 68, 19, 68, 47] (by decide)⟩

private lemma cert9step3 (x : K) (hp : (71 : K) = 0)
    (hf : ev x [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [51, 63, 50, 38, 25, 68, 46, 17, 47] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^71 ∧ ev x [51, 63, 50, 38, 25, 68, 46, 17, 47] ≠ x := by
  have h0 : ev x [53, 14, 6, 16, 24, 42, 22, 45, 44] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^1 := (pow_one _).symm
  have h1 : ev x [33, 44, 18, 40, 14, 61, 18, 22, 5] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^2 := by
    have e := productStep hp hf [53, 14, 6, 16, 24, 42, 22, 45, 44] [53, 14, 6, 16, 24, 42, 22, 45, 44] [33, 44, 18, 40, 14, 61, 18, 22, 5] [65, 20, 49, 14, 8, 7, 17, 19] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [68, 42, 34, 7, 16, 23, 65, 68, 20] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^4 := by
    have e := productStep hp hf [33, 44, 18, 40, 14, 61, 18, 22, 5] [33, 44, 18, 40, 14, 61, 18, 22, 5] [68, 42, 34, 7, 16, 23, 65, 68, 20] [58, 65, 45, 37, 9, 24, 28, 25] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [67, 41, 57, 10, 34, 19, 53, 64, 38] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^8 := by
    have e := productStep hp hf [68, 42, 34, 7, 16, 23, 65, 68, 20] [68, 42, 34, 7, 16, 23, 65, 68, 20] [67, 41, 57, 10, 34, 19, 53, 64, 38] [70, 68, 48, 44, 33, 4, 3, 45] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [44, 29, 7, 57, 3, 70, 3, 41, 1] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^16 := by
    have e := productStep hp hf [67, 41, 57, 10, 34, 19, 53, 64, 38] [67, 41, 57, 10, 34, 19, 53, 64, 38] [44, 29, 7, 57, 3, 70, 3, 41, 1] [24, 56, 33, 70, 50, 50, 59, 24] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [43, 24, 17, 40, 9, 70, 37, 53, 51] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^17 := by
    have e := productStep hp hf [44, 29, 7, 57, 3, 70, 3, 41, 1] [53, 14, 6, 16, 24, 42, 22, 45, 44] [43, 24, 17, 40, 9, 70, 37, 53, 51] [26, 36, 7, 21, 53, 8, 57, 44] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [70, 54, 17, 70, 12, 15, 4, 9, 51] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^34 := by
    have e := productStep hp hf [43, 24, 17, 40, 9, 70, 37, 53, 51] [43, 24, 17, 40, 9, 70, 37, 53, 51] [70, 54, 17, 70, 12, 15, 4, 9, 51] [27, 27, 61, 32, 15, 26, 62, 45] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [13, 50, 19, 58, 46, 53, 41, 7, 67] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^35 := by
    have e := productStep hp hf [70, 54, 17, 70, 12, 15, 4, 9, 51] [53, 14, 6, 16, 24, 42, 22, 45, 44] [13, 50, 19, 58, 46, 53, 41, 7, 67] [16, 35, 65, 44, 19, 24, 49, 43] (by decide)
    rw [h6,← pow_succ] at e; exact e
  have h8 : ev x [61, 13, 70, 57, 4, 22, 37, 70, 32] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^70 := by
    have e := productStep hp hf [13, 50, 19, 58, 46, 53, 41, 7, 67] [13, 50, 19, 58, 46, 53, 41, 7, 67] [61, 13, 70, 57, 4, 22, 37, 70, 32] [19, 64, 62, 27, 54, 60, 54, 16] (by decide)
    rw [h7,← pow_add] at e; exact e
  have h9 : ev x [51, 63, 50, 38, 25, 68, 46, 17, 47] = (ev x [53, 14, 6, 16, 24, 42, 22, 45, 44])^71 := by
    have e := productStep hp hf [61, 13, 70, 57, 4, 22, 37, 70, 32] [53, 14, 6, 16, 24, 42, 22, 45, 44] [51, 63, 50, 38, 25, 68, 46, 17, 47] [1, 10, 41, 44, 9, 17, 0, 59] (by decide)
    rw [h8,← pow_succ] at e; exact e
  exact ⟨h9,bezout hp hf [51, 63, 50, 38, 25, 68, 46, 17, 47] [67, 67, 26, 7, 11, 17, 60, 53, 21] [17, 28, 63, 2, 67, 30, 49, 7] (by decide)⟩

private lemma cert9step4 (x : K) (hp : (71 : K) = 0)
    (hf : ev x [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [22, 67, 21, 1, 2, 62, 52, 10, 49] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^71 ∧ ev x [22, 67, 21, 1, 2, 62, 52, 10, 49] ≠ x := by
  have h0 : ev x [51, 63, 50, 38, 25, 68, 46, 17, 47] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^1 := (pow_one _).symm
  have h1 : ev x [21, 43, 13, 67, 51, 12, 28, 47, 39] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^2 := by
    have e := productStep hp hf [51, 63, 50, 38, 25, 68, 46, 17, 47] [51, 63, 50, 38, 25, 68, 46, 17, 47] [21, 43, 13, 67, 51, 12, 28, 47, 39] [20, 58, 27, 43, 21, 4, 20, 8] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [10, 7, 0, 38, 39, 11, 17, 41, 41] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^4 := by
    have e := productStep hp hf [21, 43, 13, 67, 51, 12, 28, 47, 39] [21, 43, 13, 67, 51, 12, 28, 47, 39] [10, 7, 0, 38, 39, 11, 17, 41, 41] [16, 19, 51, 9, 6, 16, 56, 30] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [21, 20, 66, 28, 62, 17, 58, 42, 23] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^8 := by
    have e := productStep hp hf [10, 7, 0, 38, 39, 11, 17, 41, 41] [10, 7, 0, 38, 39, 11, 17, 41, 41] [21, 20, 66, 28, 62, 17, 58, 42, 23] [54, 70, 40, 17, 24, 14, 0, 48] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [11, 70, 6, 65, 60, 54, 52, 2, 63] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^16 := by
    have e := productStep hp hf [21, 20, 66, 28, 62, 17, 58, 42, 23] [21, 20, 66, 28, 62, 17, 58, 42, 23] [11, 70, 6, 65, 60, 54, 52, 2, 63] [27, 35, 68, 10, 4, 28, 22, 32] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [38, 47, 7, 18, 62, 0, 31, 43, 66] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^17 := by
    have e := productStep hp hf [11, 70, 6, 65, 60, 54, 52, 2, 63] [51, 63, 50, 38, 25, 68, 46, 17, 47] [38, 47, 7, 18, 62, 0, 31, 43, 66] [69, 67, 12, 24, 62, 19, 0, 50] (by decide)
    rw [h4,← pow_succ] at e; exact e
  have h6 : ev x [22, 56, 20, 36, 16, 1, 19, 44, 52] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^34 := by
    have e := productStep hp hf [38, 47, 7, 18, 62, 0, 31, 43, 66] [38, 47, 7, 18, 62, 0, 31, 43, 66] [22, 56, 20, 36, 16, 1, 19, 44, 52] [49, 47, 39, 6, 37, 69, 17, 25] (by decide)
    rw [h5,← pow_add] at e; exact e
  have h7 : ev x [10, 31, 52, 69, 60, 2, 62, 66, 70] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^35 := by
    have e := productStep hp hf [22, 56, 20, 36, 16, 1, 19, 44, 52] [51, 63, 50, 38, 25, 68, 46, 17, 47] [10, 31, 52, 69, 60, 2, 62, 66, 70] [51, 61, 39, 12, 67, 19, 52, 30] (by decide)
    rw [h6,← pow_succ] at e; exact e
  have h8 : ev x [15, 28, 69, 44, 29, 43, 27, 12, 14] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^70 := by
    have e := productStep hp hf [10, 31, 52, 69, 60, 2, 62, 66, 70] [10, 31, 52, 69, 60, 2, 62, 66, 70] [15, 28, 69, 44, 29, 43, 27, 12, 14] [59, 3, 9, 36, 2, 15, 8, 1] (by decide)
    rw [h7,← pow_add] at e; exact e
  have h9 : ev x [22, 67, 21, 1, 2, 62, 52, 10, 49] = (ev x [51, 63, 50, 38, 25, 68, 46, 17, 47])^71 := by
    have e := productStep hp hf [15, 28, 69, 44, 29, 43, 27, 12, 14] [51, 63, 50, 38, 25, 68, 46, 17, 47] [22, 67, 21, 1, 2, 62, 52, 10, 49] [63, 17, 53, 69, 4, 6, 54, 19] (by decide)
    rw [h8,← pow_succ] at e; exact e
  exact ⟨h9,bezout hp hf [22, 67, 21, 1, 2, 62, 52, 10, 49] [31, 43, 2, 33, 19, 46, 70, 5, 29] [36, 19, 17, 16, 3, 66, 35, 70] (by decide)⟩

private lemma cert9 : Cert 9 71 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = raw 9 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(71^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert9step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert9step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  obtain ⟨e3,ne3⟩ := cert9step3 x hp hf'
  rw [e2,← pow_mul,← pow_succ] at e3
  rw [e3] at ne3
  obtain ⟨e4,ne4⟩ := cert9step4 x hp hf'
  rw [e3,← pow_mul,← pow_succ] at e4
  rw [e4] at ne4
  norm_num at hi
  interval_cases j <;> assumption

private lemma cert10step1 (x : K) (hp : (43 : K) = 0)
    (hf : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] = (ev x [0, 1])^43 ∧ ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 0, 0, 0, 0, 1] = (ev x [0, 1])^5 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 1] [0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [3, 39, 29, 35, 23, 37, 9, 29, 31, 41] = (ev x [0, 1])^10 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 1] [3, 39, 29, 35, 23, 37, 9, 29, 31, 41] [1] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [21, 22, 29, 13, 31, 38, 41, 9, 36, 1] = (ev x [0, 1])^20 := by
    have e := productStep hp hf [3, 39, 29, 35, 23, 37, 9, 29, 31, 41] [3, 39, 29, 35, 23, 37, 9, 29, 31, 41] [21, 22, 29, 13, 31, 38, 41, 9, 36, 1] [4, 35, 26, 34, 21, 7, 29, 40, 4] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [3, 17, 8, 21, 36, 25, 4, 27, 40, 34] = (ev x [0, 1])^21 := by
    have e := productStep hp hf [21, 22, 29, 13, 31, 38, 41, 9, 36, 1] [0, 1] [3, 17, 8, 21, 36, 25, 4, 27, 40, 34] [1] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [19, 37, 24, 28, 27, 11, 17, 3, 20, 34] = (ev x [0, 1])^42 := by
    have e := productStep hp hf [3, 17, 8, 21, 36, 25, 4, 27, 40, 34] [3, 17, 8, 21, 36, 25, 4, 27, 40, 34] [19, 37, 24, 28, 27, 11, 17, 3, 20, 34] [32, 21, 30, 14, 34, 29, 14, 21, 38] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] = (ev x [0, 1])^43 := by
    have e := productStep hp hf [19, 37, 24, 28, 27, 11, 17, 3, 20, 34] [0, 1] [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [34] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [8, 42, 30, 19, 29, 33, 39, 25, 0, 2] [28, 4, 39, 28, 13, 4, 31, 16, 10] (by decide)⟩

private lemma cert10step2 (x : K) (hp : (43 : K) = 0)
    (hf : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^43 ∧ ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] ≠ x := by
  have h0 : ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^1 := (pow_one _).symm
  have h1 : ev x [35, 10, 41, 20, 8, 25, 7, 19, 3, 40] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^2 := by
    have e := productStep hp hf [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [35, 10, 41, 20, 8, 25, 7, 19, 3, 40] [41, 16, 2, 1, 39, 27, 11, 1, 25] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [30, 28, 12, 30, 36, 33, 39, 11, 35, 13] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^4 := by
    have e := productStep hp hf [35, 10, 41, 20, 8, 25, 7, 19, 3, 40] [35, 10, 41, 20, 8, 25, 7, 19, 3, 40] [30, 28, 12, 30, 36, 33, 39, 11, 35, 13] [3, 38, 39, 9, 6, 15, 31, 7, 9] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [9, 20, 41, 14, 7, 10, 14, 42, 35, 28] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^5 := by
    have e := productStep hp hf [30, 28, 12, 30, 36, 33, 39, 11, 35, 13] [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [9, 20, 41, 14, 7, 10, 14, 42, 35, 28] [15, 1, 42, 39, 25, 12, 18, 22, 21] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [0, 21, 23, 7, 3, 14, 40, 11, 3, 9] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^10 := by
    have e := productStep hp hf [9, 20, 41, 14, 7, 10, 14, 42, 35, 28] [9, 20, 41, 14, 7, 10, 14, 42, 35, 28] [0, 21, 23, 7, 3, 14, 40, 11, 3, 9] [16, 23, 6, 17, 4, 27, 7, 5, 10] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [24, 9, 0, 15, 24, 16, 30, 20, 2, 12] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^20 := by
    have e := productStep hp hf [0, 21, 23, 7, 3, 14, 40, 11, 3, 9] [0, 21, 23, 7, 3, 14, 40, 11, 3, 9] [24, 9, 0, 15, 24, 16, 30, 20, 2, 12] [8, 28, 28, 30, 18, 25, 10, 21, 38] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [7, 11, 29, 31, 12, 17, 25, 35, 24, 19] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^21 := by
    have e := productStep hp hf [24, 9, 0, 15, 24, 16, 30, 20, 2, 12] [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [7, 11, 29, 31, 12, 17, 25, 35, 24, 19] [32, 17, 17, 36, 13, 23, 18, 23, 26] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [6, 6, 18, 42, 28, 23, 0, 10, 34, 38] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^42 := by
    have e := productStep hp hf [7, 11, 29, 31, 12, 17, 25, 35, 24, 19] [7, 11, 29, 31, 12, 17, 25, 35, 24, 19] [6, 6, 18, 42, 28, 23, 0, 10, 34, 38] [0, 8, 13, 41, 41, 5, 32, 18, 17] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] = (ev x [16, 12, 34, 10, 36, 38, 16, 14, 25, 38])^43 := by
    have e := productStep hp hf [6, 6, 18, 42, 28, 23, 0, 10, 34, 38] [16, 12, 34, 10, 36, 38, 16, 14, 25, 38] [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [36, 42, 24, 7, 29, 3, 2, 42, 25] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [23, 27, 26, 34, 10, 19, 12, 26, 22, 39] [30, 37, 41, 25, 20, 17, 37, 6, 1] (by decide)⟩

private lemma cert10step3 (x : K) (hp : (43 : K) = 0)
    (hf : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^43 ∧ ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] ≠ x := by
  have h0 : ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^1 := (pow_one _).symm
  have h1 : ev x [38, 9, 30, 9, 33, 18, 41, 4, 14, 26] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^2 := by
    have e := productStep hp hf [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [38, 9, 30, 9, 33, 18, 41, 4, 14, 26] [1, 15, 25, 23, 32, 38, 38, 15, 35] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [32, 23, 35, 36, 7, 24, 29, 27, 31, 40] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^4 := by
    have e := productStep hp hf [38, 9, 30, 9, 33, 18, 41, 4, 14, 26] [38, 9, 30, 9, 33, 18, 41, 4, 14, 26] [32, 23, 35, 36, 7, 24, 29, 27, 31, 40] [31, 36, 5, 19, 38, 30, 33, 21, 31] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [32, 7, 31, 24, 22, 12, 1, 9, 24, 13] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^5 := by
    have e := productStep hp hf [32, 23, 35, 36, 7, 24, 29, 27, 31, 40] [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [32, 7, 31, 24, 22, 12, 1, 9, 24, 13] [42, 19, 24, 37, 22, 42, 40, 26, 10] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [3, 41, 9, 0, 10, 27, 11, 32, 1, 30] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^10 := by
    have e := productStep hp hf [32, 7, 31, 24, 22, 12, 1, 9, 24, 13] [32, 7, 31, 24, 22, 12, 1, 9, 24, 13] [3, 41, 9, 0, 10, 27, 11, 32, 1, 30] [18, 3, 1, 23, 39, 3, 16, 28, 40] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [35, 35, 41, 21, 21, 28, 25, 25, 19, 32] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^20 := by
    have e := productStep hp hf [3, 41, 9, 0, 10, 27, 11, 32, 1, 30] [3, 41, 9, 0, 10, 27, 11, 32, 1, 30] [35, 35, 41, 21, 21, 28, 25, 25, 19, 32] [23, 32, 1, 16, 24, 22, 19, 23, 40] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [18, 22, 33, 24, 8, 28, 36, 38, 13, 25] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^21 := by
    have e := productStep hp hf [35, 35, 41, 21, 21, 28, 25, 25, 19, 32] [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [18, 22, 33, 24, 8, 28, 36, 38, 13, 25] [34, 22, 37, 22, 5, 39, 28, 0, 8] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [26, 33, 0, 14, 0, 33, 39, 1, 22, 37] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^42 := by
    have e := productStep hp hf [18, 22, 33, 24, 8, 28, 36, 38, 13, 25] [18, 22, 33, 24, 8, 28, 36, 38, 13, 25] [26, 33, 0, 14, 0, 33, 39, 1, 22, 37] [1, 35, 10, 14, 28, 25, 26, 2, 23] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] = (ev x [32, 21, 7, 29, 34, 13, 24, 22, 41, 11])^43 := by
    have e := productStep hp hf [26, 33, 0, 14, 0, 33, 39, 1, 22, 37] [32, 21, 7, 29, 34, 13, 24, 22, 41, 11] [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [16, 3, 26, 6, 38, 15, 27, 42, 20] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [19, 34, 9, 36, 14, 14, 3, 18, 37, 12] [26, 5, 5, 18, 17, 30, 9, 42, 14] (by decide)⟩

private lemma cert10step4 (x : K) (hp : (43 : K) = 0)
    (hf : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^43 ∧ ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] ≠ x := by
  have h0 : ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^1 := (pow_one _).symm
  have h1 : ev x [10, 5, 34, 34, 37, 41, 9, 32, 40, 35] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^2 := by
    have e := productStep hp hf [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [10, 5, 34, 34, 37, 41, 9, 32, 40, 35] [42, 28, 1, 4, 19, 39, 10, 23, 36] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [6, 10, 23, 12, 11, 8, 10, 26, 5, 38] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^4 := by
    have e := productStep hp hf [10, 5, 34, 34, 37, 41, 9, 32, 40, 35] [10, 5, 34, 34, 37, 41, 9, 32, 40, 35] [6, 10, 23, 12, 11, 8, 10, 26, 5, 38] [26, 19, 34, 25, 4, 15, 7, 6, 21] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [42, 18, 15, 34, 20, 40, 35, 19, 13, 31] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^5 := by
    have e := productStep hp hf [6, 10, 23, 12, 11, 8, 10, 26, 5, 38] [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [42, 18, 15, 34, 20, 40, 35, 19, 13, 31] [17, 7, 29, 13, 37, 6, 10, 11, 13] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [5, 41, 41, 19, 39, 12, 11, 30, 20, 8] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^10 := by
    have e := productStep hp hf [42, 18, 15, 34, 20, 40, 35, 19, 13, 31] [42, 18, 15, 34, 20, 40, 35, 19, 13, 31] [5, 41, 41, 19, 39, 12, 11, 30, 20, 8] [30, 37, 19, 41, 14, 18, 2, 2, 15] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [15, 33, 30, 15, 2, 38, 34, 37, 11] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^20 := by
    have e := productStep hp hf [5, 41, 41, 19, 39, 12, 11, 30, 20, 8] [5, 41, 41, 19, 39, 12, 11, 30, 20, 8] [15, 33, 30, 15, 2, 38, 34, 37, 11] [11, 18, 19, 6, 41, 10, 29, 20, 21] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [0, 15, 4, 42, 4, 5, 25, 42, 5, 10] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^21 := by
    have e := productStep hp hf [15, 33, 30, 15, 2, 38, 34, 37, 11] [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [0, 15, 4, 42, 4, 5, 25, 42, 5, 10] [29, 15, 9, 14, 19, 11, 23, 23] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [40, 4, 36, 38, 13, 28, 1, 5, 5, 38] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^42 := by
    have e := productStep hp hf [0, 15, 4, 42, 4, 5, 25, 42, 5, 10] [0, 15, 4, 42, 4, 5, 25, 42, 5, 10] [40, 4, 36, 38, 13, 28, 1, 5, 5, 38] [42, 0, 4, 4, 12, 1, 37, 29, 14] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] = (ev x [20, 42, 29, 16, 12, 38, 39, 18, 33, 6])^43 := by
    have e := productStep hp hf [40, 4, 36, 38, 13, 28, 1, 5, 5, 38] [20, 42, 29, 16, 12, 38, 39, 18, 33, 6] [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [26, 13, 4, 31, 6, 27, 13, 11, 13] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [2, 1, 40, 40, 6, 36, 9, 42, 15, 42] [26, 9, 13, 15, 40, 29, 14, 13, 23] (by decide)⟩

private lemma cert10step5 (x : K) (hp : (43 : K) = 0)
    (hf : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [12, 19, 19, 23, 11, 17, 21, 39, 22, 40] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^43 ∧ ev x [12, 19, 19, 23, 11, 17, 21, 39, 22, 40] ≠ x := by
  have h0 : ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^1 := (pow_one _).symm
  have h1 : ev x [11, 12, 25, 11, 28, 34, 39, 38, 27, 30] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^2 := by
    have e := productStep hp hf [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [11, 12, 25, 11, 28, 34, 39, 38, 27, 30] [39, 12, 7, 24, 27, 36, 7, 25, 13] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [36, 36, 27, 24, 0, 13, 12, 10, 37, 35] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^4 := by
    have e := productStep hp hf [11, 12, 25, 11, 28, 34, 39, 38, 27, 30] [11, 12, 25, 11, 28, 34, 39, 38, 27, 30] [36, 36, 27, 24, 0, 13, 12, 10, 37, 35] [29, 20, 40, 23, 34, 42, 8, 35, 40] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [3, 4, 30, 9, 34, 34, 1, 30, 22, 25] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^5 := by
    have e := productStep hp hf [36, 36, 27, 24, 0, 13, 12, 10, 37, 35] [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [3, 4, 30, 9, 34, 34, 1, 30, 22, 25] [0, 28, 8, 19, 39, 17, 0, 8, 31] (by decide)
    rw [h2,← pow_succ] at e; exact e
  have h4 : ev x [36, 22, 17, 36, 11, 42, 15, 20, 27, 27] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^10 := by
    have e := productStep hp hf [3, 4, 30, 9, 34, 34, 1, 30, 22, 25] [3, 4, 30, 9, 34, 34, 1, 30, 22, 25] [36, 22, 17, 36, 11, 42, 15, 20, 27, 27] [9, 40, 7, 5, 4, 36, 30, 22, 23] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [2, 26, 34, 26, 6, 29, 19, 31, 36, 8] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^20 := by
    have e := productStep hp hf [36, 22, 17, 36, 11, 42, 15, 20, 27, 27] [36, 22, 17, 36, 11, 42, 15, 20, 27, 27] [2, 26, 34, 26, 6, 29, 19, 31, 36, 8] [13, 14, 23, 15, 10, 15, 27, 0, 41] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [30, 0, 4, 17, 2, 31, 31, 12, 39, 6] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^21 := by
    have e := productStep hp hf [2, 26, 34, 26, 6, 29, 19, 31, 36, 8] [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [30, 0, 4, 17, 2, 31, 31, 12, 39, 6] [41, 30, 38, 27, 29, 33, 30, 37, 12] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [41, 9, 37, 22, 3, 29, 32, 21, 40] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^42 := by
    have e := productStep hp hf [30, 0, 4, 17, 2, 31, 31, 12, 39, 6] [30, 0, 4, 17, 2, 31, 31, 12, 39, 6] [41, 9, 37, 22, 3, 29, 32, 21, 40] [29, 13, 42, 19, 18, 29, 11, 9, 36] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [12, 19, 19, 23, 11, 17, 21, 39, 22, 40] = (ev x [18, 18, 10, 6, 35, 1, 1, 32, 17, 23])^43 := by
    have e := productStep hp hf [41, 9, 37, 22, 3, 29, 32, 21, 40] [18, 18, 10, 6, 35, 1, 1, 32, 17, 23] [12, 19, 19, 23, 11, 17, 21, 39, 22, 40] [16, 0, 41, 26, 11, 40, 11, 17] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [12, 19, 19, 23, 11, 17, 21, 39, 22, 40] [23, 27, 23, 22, 4, 12, 8, 26, 30, 35] [20, 29, 30, 28, 27, 22, 35, 13, 19] (by decide)⟩

private lemma cert10 : Cert 10 43 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = raw 10 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(43^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert10step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert10step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  obtain ⟨e3,ne3⟩ := cert10step3 x hp hf'
  rw [e2,← pow_mul,← pow_succ] at e3
  rw [e3] at ne3
  obtain ⟨e4,ne4⟩ := cert10step4 x hp hf'
  rw [e3,← pow_mul,← pow_succ] at e4
  rw [e4] at ne4
  obtain ⟨e5,ne5⟩ := cert10step5 x hp hf'
  rw [e4,← pow_mul,← pow_succ] at e5
  rw [e5] at ne5
  norm_num at hi
  interval_cases j <;> assumption

private lemma cert11step1 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [0, 0, 0, 0, 0, 1] = (ev x [0, 1])^5 ∧ ev x [0, 0, 0, 0, 0, 1] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 0, 0, 0, 0, 1] = (ev x [0, 1])^5 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 1] [0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [0, 0, 0, 0, 0, 1] [2, 1, 1, 2, 0, 0, 1, 0, 3, 2, 2] [3, 2, 2, 2, 3] (by decide)⟩

private lemma cert11step2 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [3, 2, 3, 3, 0, 1, 3, 1] = (ev x [0, 0, 0, 0, 0, 1])^5 ∧ ev x [3, 2, 3, 3, 0, 1, 3, 1] ≠ x := by
  have h0 : ev x [0, 0, 0, 0, 0, 1] = (ev x [0, 0, 0, 0, 0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = (ev x [0, 0, 0, 0, 0, 1])^2 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [2, 4, 0, 3, 0, 4, 4, 1, 2, 2] = (ev x [0, 0, 0, 0, 0, 1])^4 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [2, 4, 0, 3, 0, 4, 4, 1, 2, 2] [4, 1, 2, 0, 4, 1, 0, 2, 3, 1] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [3, 2, 3, 3, 0, 1, 3, 1] = (ev x [0, 0, 0, 0, 0, 1])^5 := by
    have e := productStep hp hf [2, 4, 0, 3, 0, 4, 4, 1, 2, 2] [0, 0, 0, 0, 0, 1] [3, 2, 3, 3, 0, 1, 3, 1] [1, 1, 3, 2] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [3, 2, 3, 3, 0, 1, 3, 1] [4, 0, 3, 4, 4, 2, 1, 0, 3, 3] [2, 2, 1, 1, 4, 2] (by decide)⟩

private lemma cert11step3 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] = (ev x [3, 2, 3, 3, 0, 1, 3, 1])^5 ∧ ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] ≠ x := by
  have h0 : ev x [3, 2, 3, 3, 0, 1, 3, 1] = (ev x [3, 2, 3, 3, 0, 1, 3, 1])^1 := (pow_one _).symm
  have h1 : ev x [2, 4, 3, 4, 2, 3, 2, 0, 4, 3, 3] = (ev x [3, 2, 3, 3, 0, 1, 3, 1])^2 := by
    have e := productStep hp hf [3, 2, 3, 3, 0, 1, 3, 1] [3, 2, 3, 3, 0, 1, 3, 1] [2, 4, 3, 4, 2, 3, 2, 0, 4, 3, 3] [1, 1, 4, 1] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [1, 1, 1, 4, 3, 0, 1, 2, 4, 0, 3] = (ev x [3, 2, 3, 3, 0, 1, 3, 1])^4 := by
    have e := productStep hp hf [2, 4, 3, 4, 2, 3, 2, 0, 4, 3, 3] [2, 4, 3, 4, 2, 3, 2, 0, 4, 3, 3] [1, 1, 1, 4, 3, 0, 1, 2, 4, 0, 3] [4, 3, 2, 2, 1, 0, 4, 0, 0, 4] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] = (ev x [3, 2, 3, 3, 0, 1, 3, 1])^5 := by
    have e := productStep hp hf [1, 1, 1, 4, 3, 0, 1, 2, 4, 0, 3] [3, 2, 3, 3, 0, 1, 3, 1] [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] [2, 3, 4, 3, 0, 3, 3] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] [3, 2, 0, 0, 4, 2, 1, 0, 3, 0, 3] [2, 1, 3, 4, 1, 1, 4, 4, 3, 4] (by decide)⟩

private lemma cert11step4 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] = (ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2])^5 ∧ ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] ≠ x := by
  have h0 : ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] = (ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2])^1 := (pow_one _).symm
  have h1 : ev x [2, 3, 2, 4, 2, 4, 0, 1, 2, 3] = (ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2])^2 := by
    have e := productStep hp hf [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] [2, 3, 2, 4, 2, 4, 0, 1, 2, 3] [2, 3, 0, 2, 3, 1, 1, 1, 4, 4] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [4, 3, 2, 2, 4, 2, 3, 1, 3, 4] = (ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2])^4 := by
    have e := productStep hp hf [2, 3, 2, 4, 2, 4, 0, 1, 2, 3] [2, 3, 2, 4, 2, 4, 0, 1, 2, 3] [4, 3, 2, 2, 4, 2, 3, 1, 3, 4] [0, 2, 4, 1, 3, 4, 4, 4] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] = (ev x [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2])^5 := by
    have e := productStep hp hf [4, 3, 2, 2, 4, 2, 3, 1, 3, 4] [4, 2, 2, 0, 4, 1, 0, 1, 2, 3, 2] [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] [1, 0, 4, 2, 1, 2, 4, 2, 3] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] [1, 0, 1, 2, 3, 1, 0, 3, 4, 3] [1, 3, 2, 1, 3, 3, 3, 2, 4] (by decide)⟩

private lemma cert11step5 (x : K) (hp : (5 : K) = 0)
    (hf : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [0, 1, 2, 1, 2, 3, 1, 0, 3, 4, 4] = (ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2])^5 ∧ ev x [0, 1, 2, 1, 2, 3, 1, 0, 3, 4, 4] ≠ x := by
  have h0 : ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] = (ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1, 3, 2, 2, 1, 3, 4, 1, 2] = (ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2])^2 := by
    have e := productStep hp hf [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] [0, 0, 1, 3, 2, 2, 1, 3, 4, 1, 2] [3, 2, 0, 2, 1, 0, 3, 1, 3, 4] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [1, 0, 3, 4, 0, 3, 4, 2, 4, 0, 1] = (ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2])^4 := by
    have e := productStep hp hf [0, 0, 1, 3, 2, 2, 1, 3, 4, 1, 2] [0, 0, 1, 3, 2, 2, 1, 3, 4, 1, 2] [1, 0, 3, 4, 0, 3, 4, 2, 4, 0, 1] [2, 4, 4, 1, 2, 4, 4, 2, 1, 4] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 1, 2, 1, 2, 3, 1, 0, 3, 4, 4] = (ev x [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2])^5 := by
    have e := productStep hp hf [1, 0, 3, 4, 0, 3, 4, 2, 4, 0, 1] [4, 4, 4, 0, 3, 3, 4, 2, 1, 4, 2] [0, 1, 2, 1, 2, 3, 1, 0, 3, 4, 4] [2, 3, 3, 2, 3, 0, 2, 0, 0, 2] (by decide)
    rw [h2,← pow_succ] at e; exact e
  exact ⟨h3,bezout hp hf [0, 1, 2, 1, 2, 3, 1, 0, 3, 4, 4] [1, 3, 4, 1, 0, 4, 4, 2, 2, 1, 3] [3, 1, 1, 1, 1, 1, 1, 2, 3, 3] (by decide)⟩

private lemma cert11 : Cert 11 5 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = raw 11 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(5^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert11step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert11step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  obtain ⟨e3,ne3⟩ := cert11step3 x hp hf'
  rw [e2,← pow_mul,← pow_succ] at e3
  rw [e3] at ne3
  obtain ⟨e4,ne4⟩ := cert11step4 x hp hf'
  rw [e3,← pow_mul,← pow_succ] at e4
  rw [e4] at ne4
  obtain ⟨e5,ne5⟩ := cert11step5 x hp hf'
  rw [e4,← pow_mul,← pow_succ] at e5
  rw [e5] at ne5
  norm_num at hi
  interval_cases j <;> assumption

private lemma cert12step1 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] = (ev x [0, 1])^67 ∧ ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] ≠ x := by
  have h0 : ev x [0, 1] = (ev x [0, 1])^1 := (pow_one _).symm
  have h1 : ev x [0, 0, 1] = (ev x [0, 1])^2 := by
    have e := productStep hp hf [0, 1] [0, 1] [0, 0, 1] [0] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [0, 0, 0, 0, 1] = (ev x [0, 1])^4 := by
    have e := productStep hp hf [0, 0, 1] [0, 0, 1] [0, 0, 0, 0, 1] [0] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [0, 0, 0, 0, 0, 0, 0, 0, 1] = (ev x [0, 1])^8 := by
    have e := productStep hp hf [0, 0, 0, 0, 1] [0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 1] [0] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [65, 26, 30, 42, 49, 17, 34, 13, 9, 64, 7, 54] = (ev x [0, 1])^16 := by
    have e := productStep hp hf [0, 0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 1] [65, 26, 30, 42, 49, 17, 34, 13, 9, 64, 7, 54] [39, 7, 59, 65, 1] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] = (ev x [0, 1])^32 := by
    have e := productStep hp hf [65, 26, 30, 42, 49, 17, 34, 13, 9, 64, 7, 54] [65, 26, 30, 42, 49, 17, 34, 13, 9, 64, 7, 54] [44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] [24, 59, 24, 30, 0, 18, 27, 32, 10, 16, 35] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [0, 44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] = (ev x [0, 1])^33 := by
    have e := productStep hp hf [44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] [0, 1] [0, 44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] [0] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [44, 18, 29, 36, 65, 26, 21, 66, 48, 49, 15, 36] = (ev x [0, 1])^66 := by
    have e := productStep hp hf [0, 44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] [0, 44, 65, 51, 40, 11, 57, 4, 24, 43, 44, 30] [44, 18, 29, 36, 65, 26, 21, 66, 48, 49, 15, 36] [13, 66, 62, 2, 12, 57, 16, 65, 9, 36, 29] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] = (ev x [0, 1])^67 := by
    have e := productStep hp hf [44, 18, 29, 36, 65, 26, 21, 66, 48, 49, 15, 36] [0, 1] [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [36] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [2, 16, 20, 36, 58, 6, 35, 9, 4, 40, 31, 59] [58, 27, 55, 21, 27, 11, 43, 57, 19, 17, 13] (by decide)⟩

private lemma cert12step2 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^67 ∧ ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] ≠ x := by
  have h0 : ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^1 := (pow_one _).symm
  have h1 : ev x [30, 53, 63, 50, 62, 60, 24, 47, 36, 17, 26, 56] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^2 := by
    have e := productStep hp hf [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [30, 53, 63, 50, 62, 60, 24, 47, 36, 17, 26, 56] [2, 51, 7, 16, 59, 37, 18, 46, 54, 46, 33] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [26, 1, 13, 43, 11, 39, 36, 27, 39, 32, 1, 60] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^4 := by
    have e := productStep hp hf [30, 53, 63, 50, 62, 60, 24, 47, 36, 17, 26, 56] [30, 53, 63, 50, 62, 60, 24, 47, 36, 17, 26, 56] [26, 1, 13, 43, 11, 39, 36, 27, 39, 32, 1, 60] [25, 16, 0, 55, 54, 24, 46, 20, 9, 57, 54] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [35, 2, 51, 5, 46, 11, 31, 32, 29, 22, 36, 58] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^8 := by
    have e := productStep hp hf [26, 1, 13, 43, 11, 39, 36, 27, 39, 32, 1, 60] [26, 1, 13, 43, 11, 39, 36, 27, 39, 32, 1, 60] [35, 2, 51, 5, 46, 11, 31, 32, 29, 22, 36, 58] [4, 21, 34, 6, 13, 8, 42, 63, 60, 22, 49] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [36, 40, 2, 56, 24, 53, 23, 24, 21, 51, 38, 23] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^16 := by
    have e := productStep hp hf [35, 2, 51, 5, 46, 11, 31, 32, 29, 22, 36, 58] [35, 2, 51, 5, 46, 11, 31, 32, 29, 22, 36, 58] [36, 40, 2, 56, 24, 53, 23, 24, 21, 51, 38, 23] [37, 60, 52, 63, 57, 56, 5, 55, 7, 61, 14] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [40, 26, 5, 32, 48, 26, 11, 31, 42, 8, 12] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^32 := by
    have e := productStep hp hf [36, 40, 2, 56, 24, 53, 23, 24, 21, 51, 38, 23] [36, 40, 2, 56, 24, 53, 23, 24, 21, 51, 38, 23] [40, 26, 5, 32, 48, 26, 11, 31, 42, 8, 12] [37, 29, 43, 26, 4, 28, 40, 46, 15, 20, 60] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [19, 0, 0, 8, 8, 52, 8, 61, 22, 31, 47, 54] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^33 := by
    have e := productStep hp hf [40, 26, 5, 32, 48, 26, 11, 31, 42, 8, 12] [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [19, 0, 0, 8, 8, 52, 8, 61, 22, 31, 47, 54] [32, 26, 7, 63, 50, 7, 32, 56, 1, 53] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [58, 8, 60, 11, 33, 40, 20, 45, 5, 33, 42, 1] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^66 := by
    have e := productStep hp hf [19, 0, 0, 8, 8, 52, 8, 61, 22, 31, 47, 54] [19, 0, 0, 8, 8, 52, 8, 61, 22, 31, 47, 54] [58, 8, 60, 11, 33, 40, 20, 45, 5, 33, 42, 1] [46, 62, 24, 37, 30, 40, 54, 43, 16, 48, 35] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] = (ev x [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10])^67 := by
    have e := productStep hp hf [58, 8, 60, 11, 33, 40, 20, 45, 5, 33, 42, 1] [60, 16, 51, 42, 26, 24, 23, 26, 28, 66, 19, 10] [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [62, 37, 55, 60, 54, 8, 61, 59, 35, 17, 10] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [19, 52, 1, 8, 2, 47, 42, 47, 21, 4, 57, 9] [33, 34, 26, 42, 21, 47, 26, 26, 16, 49] (by decide)⟩

private lemma cert12step3 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^67 ∧ ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] ≠ x := by
  have h0 : ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^1 := (pow_one _).symm
  have h1 : ev x [21, 21, 20, 2, 43, 12, 32, 26, 20, 19, 54, 15] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^2 := by
    have e := productStep hp hf [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [21, 21, 20, 2, 43, 12, 32, 26, 20, 19, 54, 15] [33, 11, 13, 9, 5, 10, 32, 47, 4] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [13, 21, 15, 8, 40, 9, 31, 13, 5, 29, 37, 44] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^4 := by
    have e := productStep hp hf [21, 21, 20, 2, 43, 12, 32, 26, 20, 19, 54, 15] [21, 21, 20, 2, 43, 12, 32, 26, 20, 19, 54, 15] [13, 21, 15, 8, 40, 9, 31, 13, 5, 29, 37, 44] [38, 55, 38, 36, 6, 62, 6, 40, 54, 31, 24] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [38, 27, 16, 37, 1, 35, 16, 3, 25, 44, 19, 3] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^8 := by
    have e := productStep hp hf [13, 21, 15, 8, 40, 9, 31, 13, 5, 29, 37, 44] [13, 21, 15, 8, 40, 9, 31, 13, 5, 29, 37, 44] [38, 27, 16, 37, 1, 35, 16, 3, 25, 44, 19, 3] [42, 3, 32, 54, 2, 42, 59, 3, 11, 54, 60] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [66, 24, 40, 57, 48, 2, 58, 37, 28, 29, 12, 51] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^16 := by
    have e := productStep hp hf [38, 27, 16, 37, 1, 35, 16, 3, 25, 44, 19, 3] [38, 27, 16, 37, 1, 35, 16, 3, 25, 44, 19, 3] [66, 24, 40, 57, 48, 2, 58, 37, 28, 29, 12, 51] [4, 0, 34, 1, 18, 43, 32, 58, 57, 29, 9] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [51, 49, 40, 36, 37, 57, 45, 58, 1, 0, 35, 35] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^32 := by
    have e := productStep hp hf [66, 24, 40, 57, 48, 2, 58, 37, 28, 29, 12, 51] [66, 24, 40, 57, 48, 2, 58, 37, 28, 29, 12, 51] [51, 49, 40, 36, 37, 57, 45, 58, 1, 0, 35, 35] [30, 32, 4, 57, 2, 50, 26, 1, 13, 42, 55] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [47, 25, 40, 3, 49, 26, 63, 29, 50, 21, 17, 63] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^33 := by
    have e := productStep hp hf [51, 49, 40, 36, 37, 57, 45, 58, 1, 0, 35, 35] [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [47, 25, 40, 3, 49, 26, 63, 29, 50, 21, 17, 63] [17, 15, 9, 25, 15, 7, 58, 28, 26, 3] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [13, 22, 40, 49, 5, 46, 10, 46, 4, 9, 61, 30] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^66 := by
    have e := productStep hp hf [47, 25, 40, 3, 49, 26, 63, 29, 50, 21, 17, 63] [47, 25, 40, 3, 49, 26, 63, 29, 50, 21, 17, 63] [13, 22, 40, 49, 5, 46, 10, 46, 4, 9, 61, 30] [9, 1, 54, 43, 57, 29, 52, 66, 64, 33, 16] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] = (ev x [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2])^67 := by
    have e := productStep hp hf [13, 22, 40, 49, 5, 46, 10, 46, 4, 9, 61, 30] [10, 7, 35, 42, 33, 61, 60, 45, 58, 64, 2] [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [33, 10, 12, 47, 14, 46, 7, 26, 46, 60] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [39, 59, 47, 52, 0, 38, 66, 42, 59, 55, 15, 60] [27, 4, 45, 5, 57, 66, 38, 19, 8, 10, 26] (by decide)⟩

private lemma cert12step4 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^67 ∧ ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] ≠ x := by
  have h0 : ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^1 := (pow_one _).symm
  have h1 : ev x [20, 14, 9, 40, 25, 14, 62, 34, 0, 5, 35, 25] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^2 := by
    have e := productStep hp hf [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [20, 14, 9, 40, 25, 14, 62, 34, 0, 5, 35, 25] [46, 35, 41, 37, 0, 1, 48, 29, 64, 19, 22] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [1, 42, 40, 30, 5, 60, 48, 35, 26, 33, 53, 34] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^4 := by
    have e := productStep hp hf [20, 14, 9, 40, 25, 14, 62, 34, 0, 5, 35, 25] [20, 14, 9, 40, 25, 14, 62, 34, 0, 5, 35, 25] [1, 42, 40, 30, 5, 60, 48, 35, 26, 33, 53, 34] [42, 17, 8, 59, 12, 0, 55, 36, 10, 31, 22] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [10, 66, 19, 21, 45, 60, 3, 6, 65, 34, 43, 43] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^8 := by
    have e := productStep hp hf [1, 42, 40, 30, 5, 60, 48, 35, 26, 33, 53, 34] [1, 42, 40, 30, 5, 60, 48, 35, 26, 33, 53, 34] [10, 66, 19, 21, 45, 60, 3, 6, 65, 34, 43, 43] [59, 48, 44, 29, 19, 39, 54, 14, 54, 19, 17] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [41, 23, 3, 23, 48, 5, 14, 7, 52, 31, 9, 2] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^16 := by
    have e := productStep hp hf [10, 66, 19, 21, 45, 60, 3, 6, 65, 34, 43, 43] [10, 66, 19, 21, 45, 60, 3, 6, 65, 34, 43, 43] [41, 23, 3, 23, 48, 5, 14, 7, 52, 31, 9, 2] [45, 20, 47, 8, 59, 42, 65, 15, 5, 0, 40] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [24, 16, 18, 36, 34, 64, 16, 51, 1, 7, 46, 56] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^32 := by
    have e := productStep hp hf [41, 23, 3, 23, 48, 5, 14, 7, 52, 31, 9, 2] [41, 23, 3, 23, 48, 5, 14, 7, 52, 31, 9, 2] [24, 16, 18, 36, 34, 64, 16, 51, 1, 7, 46, 56] [51, 14, 48, 47, 48, 34, 32, 29, 34, 28, 4] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [40, 2, 5, 23, 64, 32, 33, 21, 26, 32, 4, 24] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^33 := by
    have e := productStep hp hf [24, 16, 18, 36, 34, 64, 16, 51, 1, 7, 46, 56] [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [40, 2, 5, 23, 64, 32, 33, 21, 26, 32, 4, 24] [40, 1, 52, 36, 39, 22, 25, 38, 27, 17, 7] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [44, 42, 64, 32, 50, 13, 53, 6, 65, 47, 66, 20] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^66 := by
    have e := productStep hp hf [40, 2, 5, 23, 64, 32, 33, 21, 26, 32, 4, 24] [40, 2, 5, 23, 64, 32, 33, 21, 26, 32, 4, 24] [44, 42, 64, 32, 50, 13, 53, 6, 65, 47, 66, 20] [58, 59, 44, 30, 38, 46, 38, 25, 44, 45, 40] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] = (ev x [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42])^67 := by
    have e := productStep hp hf [44, 42, 64, 32, 50, 13, 53, 6, 65, 47, 66, 20] [51, 34, 26, 60, 19, 66, 18, 1, 62, 38, 51, 42] [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [17, 28, 55, 34, 65, 59, 8, 24, 37, 35, 36] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [13, 23, 60, 10, 12, 4, 36, 5, 40, 14, 17, 3] [49, 50, 18, 18, 1, 34, 45, 63, 61, 42, 35] (by decide)⟩

private lemma cert12step5 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^67 ∧ ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] ≠ x := by
  have h0 : ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^1 := (pow_one _).symm
  have h1 : ev x [4, 56, 51, 24, 62, 24, 54, 10, 7, 46, 9, 7] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^2 := by
    have e := productStep hp hf [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [4, 56, 51, 24, 62, 24, 54, 10, 7, 46, 9, 7] [1, 61, 1, 9, 4, 62, 13, 18, 21, 34, 17] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [12, 59, 29, 38, 10, 14, 38, 19, 9, 31, 35, 62] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^4 := by
    have e := productStep hp hf [4, 56, 51, 24, 62, 24, 54, 10, 7, 46, 9, 7] [4, 56, 51, 24, 62, 24, 54, 10, 7, 46, 9, 7] [12, 59, 29, 38, 10, 14, 38, 19, 9, 31, 35, 62] [11, 4, 23, 61, 57, 33, 2, 17, 14, 28, 49] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [34, 15, 51, 24, 39, 66, 12, 64, 60, 9, 1, 56] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^8 := by
    have e := productStep hp hf [12, 59, 29, 38, 10, 14, 38, 19, 9, 31, 35, 62] [12, 59, 29, 38, 10, 14, 38, 19, 9, 31, 35, 62] [34, 15, 51, 24, 39, 66, 12, 64, 60, 9, 1, 56] [1, 13, 48, 13, 17, 23, 37, 9, 8, 2, 25] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [5, 32, 25, 17, 29, 62, 18, 22, 53, 24, 59, 8] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^16 := by
    have e := productStep hp hf [34, 15, 51, 24, 39, 66, 12, 64, 60, 9, 1, 56] [34, 15, 51, 24, 39, 66, 12, 64, 60, 9, 1, 56] [5, 32, 25, 17, 29, 62, 18, 22, 53, 24, 59, 8] [33, 39, 27, 40, 48, 48, 34, 48, 18, 4, 54] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [21, 41, 21, 46, 27, 47, 6, 58, 56, 53, 13, 5] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^32 := by
    have e := productStep hp hf [5, 32, 25, 17, 29, 62, 18, 22, 53, 24, 59, 8] [5, 32, 25, 17, 29, 62, 18, 22, 53, 24, 59, 8] [21, 41, 21, 46, 27, 47, 6, 58, 56, 53, 13, 5] [11, 3, 4, 60, 15, 7, 49, 35, 58, 12, 64] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [52, 45, 62, 54, 44, 16, 17, 59, 44, 62, 8, 37] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^33 := by
    have e := productStep hp hf [21, 41, 21, 46, 27, 47, 6, 58, 56, 53, 13, 5] [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [52, 45, 62, 54, 44, 16, 17, 59, 44, 62, 8, 37] [49, 34, 14, 51, 10, 9, 58, 20, 51, 27, 31] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [46, 45, 2, 44, 9, 33, 47, 32, 2, 12, 45, 33] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^66 := by
    have e := productStep hp hf [52, 45, 62, 54, 44, 16, 17, 59, 44, 62, 8, 37] [52, 45, 62, 54, 44, 16, 17, 59, 44, 62, 8, 37] [46, 45, 2, 44, 9, 33, 47, 32, 2, 12, 45, 33] [40, 7, 13, 66, 66, 66, 34, 59, 20, 65, 29] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] = (ev x [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33])^67 := by
    have e := productStep hp hf [46, 45, 2, 44, 9, 33, 47, 32, 2, 12, 45, 33] [39, 46, 5, 24, 28, 44, 10, 66, 24, 43, 66, 33] [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [53, 64, 29, 40, 1, 10, 20, 5, 3, 11, 17] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [48, 38, 56, 1, 13, 28, 26, 32, 27, 30, 21, 21] [21, 64, 25, 56, 61, 35, 6, 46, 21, 48, 57] (by decide)⟩

private lemma cert12step6 (x : K) (hp : (67 : K) = 0)
    (hf : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0) :
    ev x [58, 56, 59, 58, 19, 57, 41, 54, 50, 59, 11, 64] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^67 ∧ ev x [58, 56, 59, 58, 19, 57, 41, 54, 50, 59, 11, 64] ≠ x := by
  have h0 : ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^1 := (pow_one _).symm
  have h1 : ev x [56, 3, 2, 3, 25, 35, 8, 27, 47, 44, 36, 28] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^2 := by
    have e := productStep hp hf [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [56, 3, 2, 3, 25, 35, 8, 27, 47, 44, 36, 28] [14, 21, 6, 59, 25, 31, 20, 63, 39, 63, 6] (by decide)
    rw [h0,← pow_add] at e; exact e
  have h2 : ev x [21, 26, 26, 15, 40, 64, 47, 50, 63, 15, 44, 53] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^4 := by
    have e := productStep hp hf [56, 3, 2, 3, 25, 35, 8, 27, 47, 44, 36, 28] [56, 3, 2, 3, 25, 35, 8, 27, 47, 44, 36, 28] [21, 26, 26, 15, 40, 64, 47, 50, 63, 15, 44, 53] [7, 54, 1, 14, 18, 11, 58, 35, 22, 46, 47] (by decide)
    rw [h1,← pow_add] at e; exact e
  have h3 : ev x [40, 21, 65, 15, 51, 48, 56, 28, 29, 34, 2, 31] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^8 := by
    have e := productStep hp hf [21, 26, 26, 15, 40, 64, 47, 50, 63, 15, 44, 53] [21, 26, 26, 15, 40, 64, 47, 50, 63, 15, 44, 53] [40, 21, 65, 15, 51, 48, 56, 28, 29, 34, 2, 31] [14, 25, 43, 57, 7, 4, 55, 47, 0, 51, 62] (by decide)
    rw [h2,← pow_add] at e; exact e
  have h4 : ev x [7, 46, 28, 56, 29, 12, 4, 66, 5, 24, 55, 23] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^16 := by
    have e := productStep hp hf [40, 21, 65, 15, 51, 48, 56, 28, 29, 34, 2, 31] [40, 21, 65, 15, 51, 48, 56, 28, 29, 34, 2, 31] [7, 46, 28, 56, 29, 12, 4, 66, 5, 24, 55, 23] [9, 2, 53, 30, 28, 39, 22, 28, 5, 11, 23] (by decide)
    rw [h3,← pow_add] at e; exact e
  have h5 : ev x [46, 31, 33, 16, 36, 16, 45, 8, 15, 22, 49, 51] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^32 := by
    have e := productStep hp hf [7, 46, 28, 56, 29, 12, 4, 66, 5, 24, 55, 23] [7, 46, 28, 56, 29, 12, 4, 66, 5, 24, 55, 23] [46, 31, 33, 16, 36, 16, 45, 8, 15, 22, 49, 51] [25, 28, 14, 15, 6, 13, 46, 51, 63, 65, 60] (by decide)
    rw [h4,← pow_add] at e; exact e
  have h6 : ev x [56, 37, 8, 37, 25, 27, 46, 39, 23, 35, 22, 6] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^33 := by
    have e := productStep hp hf [46, 31, 33, 16, 36, 16, 45, 8, 15, 22, 49, 51] [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [56, 37, 8, 37, 25, 27, 46, 39, 23, 35, 22, 6] [33, 6, 7, 10, 8, 17, 58, 18, 52, 42, 53] (by decide)
    rw [h5,← pow_succ] at e; exact e
  have h7 : ev x [9, 45, 31, 29, 47, 54, 41, 43, 57, 28, 64, 26] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^66 := by
    have e := productStep hp hf [56, 37, 8, 37, 25, 27, 46, 39, 23, 35, 22, 6] [56, 37, 8, 37, 25, 27, 46, 39, 23, 35, 22, 6] [9, 45, 31, 29, 47, 54, 41, 43, 57, 28, 64, 26] [40, 7, 30, 46, 26, 29, 51, 24, 21, 58, 36] (by decide)
    rw [h6,← pow_add] at e; exact e
  have h8 : ev x [58, 56, 59, 58, 19, 57, 41, 54, 50, 59, 11, 64] = (ev x [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26])^67 := by
    have e := productStep hp hf [9, 45, 31, 29, 47, 54, 41, 43, 57, 28, 64, 26] [51, 43, 15, 15, 22, 64, 10, 24, 60, 35, 62, 26] [58, 56, 59, 58, 19, 57, 41, 54, 50, 59, 11, 64] [14, 30, 42, 28, 23, 32, 39, 58, 11, 48, 6] (by decide)
    rw [h7,← pow_succ] at e; exact e
  exact ⟨h8,bezout hp hf [58, 56, 59, 58, 19, 57, 41, 54, 50, 59, 11, 64] [39, 37, 7, 32, 57, 66, 19, 26, 27, 23, 62, 40] [30, 56, 52, 21, 58, 42, 20, 40, 59, 42, 53] (by decide)⟩

private lemma cert12 : Cert 12 67 := by
  intro E inst x hp hf j lo hi
  have hf' : ev x [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = 0 := by
    rw [show [562496897872, 41469525552, 3103161776, 236390440, 18404100, 1472328, 121968, 10584, 980, 100, 12, 2, 1] = raw 12 by decide]
    exact hf
  have e0 : ev x [0,1] = x^(67^(0:ℕ) : ℕ) := by simp [ev]
  obtain ⟨e1,ne1⟩ := cert12step1 x hp hf'
  rw [e0,← pow_mul,← pow_succ] at e1
  rw [e1] at ne1
  obtain ⟨e2,ne2⟩ := cert12step2 x hp hf'
  rw [e1,← pow_mul,← pow_succ] at e2
  rw [e2] at ne2
  obtain ⟨e3,ne3⟩ := cert12step3 x hp hf'
  rw [e2,← pow_mul,← pow_succ] at e3
  rw [e3] at ne3
  obtain ⟨e4,ne4⟩ := cert12step4 x hp hf'
  rw [e3,← pow_mul,← pow_succ] at e4
  rw [e4] at ne4
  obtain ⟨e5,ne5⟩ := cert12step5 x hp hf'
  rw [e4,← pow_mul,← pow_succ] at e5
  rw [e5] at ne5
  obtain ⟨e6,ne6⟩ := cert12step6 x hp hf'
  rw [e5,← pow_mul,← pow_succ] at e6
  rw [e6] at ne6
  norm_num at hi
  interval_cases j <;> assumption

private lemma early {r n : ℕ} (hr : 1 ≤ r) (hs : r < 3)
    (hl : 2^(r+1) < n) (hu : n ≤ 3*2^r)
    {G H : ℤ[X]} (a : G.Monic) (e : G*H = rev n)
    (lo : 2 ≤ G.natDegree) (hi : G.natDegree ≤ n/2) : False := by
  interval_cases r <;> norm_num at hl hu <;> interval_cases n
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact small cert5 a e lo hi
  · let : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact small cert6 a e lo hi
  · let : Fact (Nat.Prime 71) := ⟨by decide⟩
    exact small cert9 a e lo hi
  · let : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact small cert10 a e lo hi
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact small cert11 a e lo hi
  · let : Fact (Nat.Prime 67) := ⟨by decide⟩
    exact small cert12 a e lo hi

end Helpers

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R2.H1 := by
  intro h₁ h₂ r n hr hl hu g _ lo hi splitD dv
  obtain ⟨G,H,a,b,e,deg⟩ := liftQ dv
  rw [← deg] at lo hi splitD
  by_cases hs : r < 3
  · exact early hr hs hl hu a e lo hi
  have hr3 : 3 ≤ r := by omega
  obtain ⟨nz,divs,faces,evenC⟩ := constraints a b e (by omega)
  by_cases hd : G.natDegree ≤ n - 2^(r+1)
  · exact h₁ r n G.natDegree hr3 hl hu lo hi hd (G.coeff 0) nz divs faces
      ⟨G,a,rfl,rfl,H,e.symm⟩
  · exact h₂ r n G.natDegree hr3 hl hu lo hi (by omega) (splitD.resolve_left hd)
      (G.coeff 0) nz (evenC r hr3 hu) divs faces ⟨G,a,rfl,rfl,H,e.symm⟩

end OMA.R_OeisA115257_conjecture_R1_H2_R2_H1_R1
