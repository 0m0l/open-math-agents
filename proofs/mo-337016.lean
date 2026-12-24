import OMAStatements.S_mo_337016
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic
open OMA.S_mo_337016 WittVector Finset
namespace Display
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {N M : ℕ}

lemma vanish (H : I ^ N = 0) {x : R} (hx : x ∈ I) {n : ℕ} (hn : N ≤ n) : x ^ n = 0 := by
  have h : x ^ n ∈ I ^ N := Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hx n)
  simpa [H] using h

lemma addmem {x y : WittVector p R} (hx : ∀ i, x.coeff i ∈ I)
    (hy : ∀ i, y.coeff i ∈ I) (i : ℕ) : (x+y).coeff i ∈ I := by
  let f := Ideal.Quotient.mk I
  have aux (z : WittVector p R) (hz : ∀ j, z.coeff j ∈ I) : WittVector.map f z = 0 := by
    ext j
    rw [map_coeff, zero_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz j)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← map_coeff, map_add, aux x hx, aux y hy, zero_add, zero_coeff]

lemma triple (H : I ^ 3 = 0) {x y z : R} (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) :
    x*y*z = 0 := by
  have h := Ideal.mul_mem_mul (Ideal.mul_mem_mul a b) c
  rw [← pow_two, ← pow_succ, H] at h
  exact h

lemma sqshift (H : I ^ 3 = 0) {x y z : R} (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) :
    (x-y*z)^2 = x^2 := by
  linear_combination -2 * triple H b c a + z * triple H b c b

def delta (p : ℕ) (R : Type) [CommRing R] : R := if p = 2 then 1 else 0

lemma gcube (H : I ^ 3 = 0) (x : WittVector p R) (hx : ∀ i, x.coeff i ∈ I) (n : ℕ) :
    ghostComponent (n+1) x = (p:R)^(n+1)*x.coeff (n+1) +
      (p:R)^n * (delta p R * x.coeff n ^ 2) := by
  rw [ghostComponent_apply, aeval_wittPolynomial, sum_range_succ, sum_range_succ,
    sum_eq_zero, zero_add, Nat.sub_self, pow_zero, pow_one, Nat.add_sub_cancel_left,
    pow_one, add_comm]
  · by_cases h : p = 2
    · simp [delta, h]
    · have h2 := hp.out.two_le
      simp [delta, h, vanish H (hx n) (show 3 ≤ p by omega)]
  · intro i hi
    replace hi := mem_range.mp hi
    have e : 3 ≤ p^(n+1-i) := by
      calc
        3 ≤ 2^2 := by decide
        _ ≤ p^2 := Nat.pow_le_pow_left hp.out.two_le _
        _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [vanish H (hx i) e, mul_zero]

lemma regularCube (H : I ^ 3 = 0) (reg : ∀ a : R, (p:R)*a = 0 → a = 0)
    (x y : WittVector p R) (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ I) (n : ℕ) :
    (x+y).coeff (n+1) = x.coeff (n+1)+y.coeff (n+1)-delta p R*x.coeff n*y.coeff n := by
  have cancel (k : ℕ) (a : R) (ha : (p:R)^k*a = 0) : a = 0 := by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [pow_succ', mul_assoc] at ha; exact ih (reg _ ha)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have sq : (x+y).coeff n ^ 2 = (x.coeff n+y.coeff n)^2 := by
      cases n with
      | zero => rw [add_coeff_zero]
      | succ m =>
        rw [ih m (by omega), sqshift H (I.add_mem (hx _) (hy _)) (I.mul_mem_left _ (hx m)) (hy m)]
    have e := map_add (ghostComponent (n+1)) x y
    rw [gcube H _ (addmem hx hy), gcube H x hx, gcube H y hy, sq, pow_succ] at e
    apply sub_eq_zero.mp
    apply cancel (n+1)
    rw [pow_succ]
    have d : (p:R)*delta p R = 2*delta p R := by
      by_cases h : p = 2 <;> simp [delta,h]
    linear_combination e + (p:R)^n*x.coeff n*y.coeff n*d

open MvPolynomial in
lemma cube (H : I ^ 3 = 0) (x y : WittVector p R)
    (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ I) (n : ℕ) :
    (x+y).coeff (n+1) = x.coeff (n+1)+y.coeff (n+1)-delta p R*x.coeff n*y.coeff n := by
  let A := MvPolynomial (Bool × ℕ) ℤ
  let J := idealOfVars (Bool × ℕ) ℤ
  let B := A ⧸ J^3
  let f := Ideal.Quotient.mk (J^3)
  let K := J.map f
  have HK : K^3 = 0 := by
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have reg (a : B) (ha : (p:B)*a = 0) : a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hb : (p:A)*b ∈ J^3 := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_mul, map_natCast]; exact ha)
    rw [mem_pow_idealOfVars_iff'] at hb ⊢
    intro m hm
    have e := hb m hm
    rw [← nsmul_eq_mul, coeff_smul, nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  let t (b : Bool) := WittVector.mk p fun i => f (X (b,i))
  have ht (b : Bool) (i : ℕ) : (t b).coeff i ∈ K :=
    Ideal.mem_map_of_mem f (Ideal.subset_span (Set.mem_range_self (b,i)))
  let g : A →+* R := (aeval fun a : Bool × ℕ => if a.1 then x.coeff a.2 else y.coeff a.2).toRingHom
  have gj : J.map g ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨b,i⟩,rfl⟩
    cases b <;> simp [g,hx,hy]
  have gg : J^3 ≤ RingHom.ker g := by
    have e : (J^3).map g ≤ (⊥ : Ideal R) := by
      rw [Ideal.map_pow, ← Ideal.zero_eq_bot, ← H]
      exact pow_le_pow_left' gj 3
    exact Ideal.map_le_iff_le_comap.mp e
  let l := Ideal.Quotient.lift (J^3) g gg
  have tx : WittVector.map l (t true) = x := by
    ext i
    simp [t,l,f,g]
    rw [MvPolynomial.aeval_X]
    rfl
  have ty : WittVector.map l (t false) = y := by
    ext i
    simp [t,l,f,g]
    rw [MvPolynomial.aeval_X]
    rfl
  have e := congrArg l (regularCube HK reg _ _ (ht true) (ht false) n)
  have dl : l (delta p B) = delta p R := by by_cases h : p = 2 <;> simp [delta,h]
  rw [map_sub,map_add,map_mul,map_mul,dl,← map_coeff,← map_coeff,← map_coeff,
    ← map_coeff,← map_coeff,map_add,tx,ty] at e
  exact e

def F (c a : R) := 1+a+c*a^2
def P (c : R) (x : WittVector p R) (m : ℕ) := ∏ i ∈ range m, F c (x.coeff i)

variable {c : R} {x y : WittVector p R}

lemma fm (c : R) {a : R} (ha : a ∈ I) : F c a - 1 ∈ I := by
  unfold F
  rw [add_right_comm, add_assoc, add_sub_cancel_left]
  exact I.add_mem (I.mul_mem_left _ (show a^2 ∈ I by rw [pow_two]; exact I.mul_mem_left _ ha)) ha

omit hp in
lemma pm (c : R) (hx : ∀ i, x.coeff i ∈ I) (m : ℕ) : P c x m - 1 ∈ I := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [P, prod_range_succ, ← P, show ∀ a b : R, a*b-1 = (a-1)*b+(b-1) by intros; ring]
    exact I.add_mem (I.mul_mem_right _ ih) (fm _ (hx m))

lemma absorb (H : I ^ 3 = 0) {a b u : R} (ha : a ∈ I) (hb : b ∈ I)
    (hu : u-1 ∈ I) (d : R) : d*a*b*u = d*a*b := by
  linear_combination d * triple H ha hb hu

lemma fadd (H : I ^ 3 = 0) {d a b : R} (hc : 2*c = 1+d) (ha : a ∈ I) (hb : b ∈ I) :
    F c (a+b) = F c a * F c b + d*a*b := by
  unfold F
  linear_combination a*b*hc - c*triple H ha ha hb - c*triple H hb hb ha -
    c^2*b*triple H ha ha hb

def carry (x y : WittVector p R) : ℕ → R
  | 0 => 0
  | n+1 => delta p R * x.coeff n * y.coeff n

lemma partialProd (H : I ^ 3 = 0) (hc : 2*c = 1+delta p R)
    (hx : ∀ i, x.coeff i ∈ I) (hy : ∀ i, y.coeff i ∈ I) (m : ℕ) :
    P c (x+y) m = P c x m * P c y m + carry x y m := by
  induction m with
  | zero => simp [P,carry]
  | succ m ih =>
    have step : F c ((x+y).coeff m) = F c (x.coeff m+y.coeff m) - carry x y m := by
      cases m with
      | zero => simp [carry,add_coeff_zero]
      | succ k =>
        rw [cube H _ _ hx hy,carry,F,F,sqshift H (I.add_mem (hx _) (hy _))
          (I.mul_mem_left _ (hx k)) (hy k)]
        ring
    have old : carry x y m * F c ((x+y).coeff m) = carry x y m := by
      cases m with
      | zero => simp [carry]
      | succ k => exact absorb H (hx k) (hy k) (fm c (addmem hx hy _)) _
    have adj (k : ℕ) : P c x m * P c y m * carry x y k = carry x y k := by
      cases k with
      | zero => simp [carry]
      | succ k =>
        rw [carry, mul_comm, ← mul_assoc, absorb H (hx k) (hy k) (pm c hx m),
          absorb H (hx k) (hy k) (pm c hy m)]
    have ps (z : WittVector p R) : P c z (m+1) = P c z m * F c (z.coeff m) :=
      prod_range_succ _ _
    rw [ps, ps, ps, ih, add_mul, old, step, fadd H hc (hx m) (hy m), mul_sub, adj,
      mul_add, show delta p R*x.coeff m*y.coeff m = carry x y (m+1) from rfl, adj]
    ring

omit hp in
lemma stable (c : R) (hx : HasNilpSupport p I M x) {n : ℕ} (h : M ≤ n) :
    P c x n = P c x M := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    unfold P at *
    rw [prod_range_succ,ih,hx.2 n h]
    simp [F]

lemma solveV (H : I ^ 3 = 0) (hx : ∀ i, x.coeff i ∈ I) :
    ∃ z : WittVector p R, (∀ i, z.coeff i ∈ I) ∧ x + verschiebung z = z := by
  let f : ℕ → R × R := Nat.rec (x.coeff 0,0) fun n v =>
    (x.coeff (n+1)+v.1-delta p R*x.coeff n*v.2,v.1)
  let z := WittVector.mk p fun n => (f n).1
  have hz (i : ℕ) : z.coeff i ∈ I := by
    induction i with
    | zero => exact hx 0
    | succ i ih =>
      exact I.sub_mem (I.add_mem (hx (i+1)) ih)
        (I.mul_mem_right (f i).2 (I.mul_mem_left (delta p R) (hx i)))
  have hv (i : ℕ) : (verschiebung z).coeff i = (f i).2 := by
    cases i
    · exact verschiebung_coeff_zero _
    · exact verschiebung_coeff_add_one _ _
  refine ⟨z,hz,?_⟩
  have hm (i : ℕ) : (verschiebung z).coeff i ∈ I := by
    cases i <;> simp [hz]
  ext i
  cases i with
  | zero => rw [add_coeff_zero,verschiebung_coeff_zero,add_zero]; rfl
  | succ i => rw [cube H _ _ hx hm,verschiebung_coeff_add_one,hv]; rfl

lemma invF (H : I ^ 3 = 0) (c : R) {a : R} (ha : a ∈ I) :
    F c (a-c*a^2) = 1+a ∧ (F c a = 1 → a = 0) := by
  constructor
  · rw [F, pow_two a, ← mul_assoc, sqshift H ha (I.mul_mem_left c ha) ha]
    ring
  · intro h
    unfold F at h
    linear_combination (1-c*a)*h + c^2*triple H ha ha ha

lemma cubeExact (H : I ^ 3 = 0) (hc : 2*c = 1+delta p R) (hx : HasNilpSupport p I M x) :
    IsFormalGm I (P c x M) ∧ (P c x M = 1 ↔
      ∃ z : WittVector p R, IsNilpWitt p I z ∧ x = z - verschiebung z) := by
  refine ⟨pm c hx.1 M,?_⟩
  have key (z : WittVector p R) (hz : ∀ i, z.coeff i ∈ I) (e : x+verschiebung z = z)
      (n : ℕ) (hn : M ≤ n) : F c (z.coeff n) = P c x M := by
    have hv (i : ℕ) : (verschiebung z).coeff i ∈ I := by
      cases i <;> simp [hz]
    have v : P c (verschiebung z) (n+1) = P c z n := by
      simp [P,prod_range_succ',F]
    have h := partialProd H hc hx.1 hv (n+1)
    rw [e,stable c hx (by omega : M ≤ n+1),v,carry,hx.2 n hn,mul_zero,zero_mul,add_zero,
      mul_comm (P c x M), show P c z (n+1) = P c z n * F c (z.coeff n) from prod_range_succ _ _] at h
    have u : IsUnit (P c z n) := by
      have t : IsNilpotent (P c z n - 1) := ⟨3,vanish H (pm c hz n) le_rfl⟩
      simpa using t.isUnit_one_add
    exact u.mul_left_cancel h
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := solveV H hx.1
    exact ⟨z,⟨hz,M,fun n hn => (invF H c (hz n)).2 ((key z hz e n hn).trans h)⟩,
      eq_sub_iff_add_eq.mpr e⟩
  · rintro ⟨z,⟨hz,k,hk⟩,e⟩
    rw [← key z hz (eq_sub_iff_add_eq.mp e) (M+k) (by omega),hk _ (by omega)]
    simp [F]

section
variable [Algebra ℚ R]

lemma sm {J : Ideal R} {a : R} (ha : a ∈ J) (q : ℚ) : q • a ∈ J := by
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ ha

def Near (I : Ideal R) (f : R → R) : Prop :=
  f 0 = 0 ∧ ∀ a ∈ I, ∀ b ∈ I, ∀ k : ℕ, a-b ∈ I^k → f a-f b-(a-b) ∈ I^(k+1)

omit [Algebra ℚ R] in
lemma nearMem {f : R → R} (h : Near I f) {a : R} (ha : a ∈ I) : f a ∈ I := by
  have t := h.2 a ha 0 (I.zero_mem) 0 (by simp)
  simp [h.1] at t
  simpa using I.add_mem t ha

omit [Algebra ℚ R] in
lemma liftNear (H : I ^ N = 0) {f : R → R} (h : Near I f) {b : R} (hb : b ∈ I) :
    ∃ a ∈ I, f a = b := by
  have aux (k : ℕ) : ∃ a ∈ I, f a-b ∈ I^k := by
    induction k with
    | zero => exact ⟨0,I.zero_mem,by simp⟩
    | succ k ih =>
      obtain ⟨a,ha,e⟩ := ih
      have g := I.sub_mem (nearMem h ha) hb
      refine ⟨a-(f a-b),I.sub_mem ha g,?_⟩
      have t := h.2 a ha _ (I.sub_mem ha g) k (by simpa)
      convert (I^(k+1)).neg_mem t using 1
      ring
  obtain ⟨a,ha,e⟩ := aux N
  rw [H] at e
  exact ⟨a,ha,sub_eq_zero.mp e⟩

omit [Algebra ℚ R] in
lemma zeroNear (H : I ^ N = 0) {f : R → R} (h : Near I f) {a : R} (ha : a ∈ I)
    (e : f a = 0) : a = 0 := by
  have aux (k : ℕ) : a ∈ I^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa [e,h.1] using h.2 a ha 0 (I.zero_mem) k (by simpa)
  simpa [H] using aux N

omit [Algebra ℚ R] in
lemma diffPow {a b : R} (ha : a ∈ I) (hb : b ∈ I) {k : ℕ} (e : a-b ∈ I^k)
    {n : ℕ} (hn : 2 ≤ n) : a^n-b^n ∈ I^(k+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+m = m+1+1 by omega,pow_succ a,pow_succ b, pow_succ I]
  have t : a^(m+1)-b^(m+1) ∈ I^k := by
    obtain ⟨z,hz⟩ := sub_dvd_pow_sub_pow a b (m+1)
    rw [hz]
    exact (I^k).mul_mem_right _ e
  have u : b^(m+1) ∈ I := by rw [pow_succ]; exact I.mul_mem_left _ hb
  convert (I^k*I).add_mem (Ideal.mul_mem_mul t ha) (Ideal.mul_mem_mul e u) using 1
  ring

lemma nearLog (p : ℕ) [h : Fact p.Prime] (hn : 1 ≤ N) : Near I (artinHasseLog p N) := by
  have pp := h.out.pos
  constructor
  · exact sum_eq_zero fun i _ => by simp [zero_pow (pow_pos pp i).ne']
  intro a ha b hb k e
  obtain _|n := N
  · omega
  unfold artinHasseLog
  rw [← sum_sub_distrib,sum_range_succ']
  simp only [pow_zero,pow_one,div_one,one_smul,add_sub_cancel_right]
  apply Ideal.sum_mem
  intro i _
  rw [← smul_sub]
  exact sm (diffPow ha hb e (by have := Nat.lt_pow_self (n:=i+1) h.out.one_lt; omega)) _

lemma nearExp (H : I ^ N = 0) (hn : 1 ≤ N) : Near I (fun a => truncExp N a - 1) := by
  obtain _|n := N
  · omega
  constructor
  · simp [truncExp,sum_range_succ']
  intro a ha b hb k e
  change _ - 1 - (_ - 1) - _ ∈ _
  rw [sub_sub_sub_cancel_right]
  unfold truncExp
  rw [← sum_sub_distrib,sum_range_succ']
  simp only [pow_zero,sub_self,add_zero]
  cases n with
  | zero =>
    rw [pow_one] at H
    simp [H] at ha hb
    simp [ha,hb]
  | succ n =>
    rw [sum_range_succ']
    simp only [zero_add,Nat.factorial_one,Nat.cast_one,div_one,one_smul,pow_one,add_sub_cancel_right]
    apply Ideal.sum_mem
    intro i _
    rw [← smul_sub]
    exact sm (diffPow ha hb e (by omega)) _

noncomputable def G (x : WittVector p R) (n : ℕ) :=
  (1/(p:ℚ)^n) • ghostComponent n x

noncomputable def T (p : ℕ) (a : R) (k : ℕ) := (1/(p:ℚ)^k) • a^(p^k)

lemma gp (x : WittVector p R) (n : ℕ) :
    G x n = ∑ i ∈ range (n+1), T p (x.coeff i) (n-i) := by
  rw [G,ghostComponent_apply,aeval_wittPolynomial,smul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : (p:R)^i = algebraMap ℚ R ((p:ℚ)^i) := by simp
  rw [e,← Algebra.smul_def, smul_smul,T,pow_sub₀ _ nz h]
  congr 1
  field_simp

lemma gz (H : I ^ N = 0) {a : R} (ha : a ∈ I) {k : ℕ} (hk : N ≤ k) :
    T p a k = 0 := by
  rw [T,vanish H ha (hk.trans (Nat.lt_pow_self hp.out.one_lt).le),smul_zero]

lemma gmem (hx : ∀ i, x.coeff i ∈ I) (n : ℕ) : G x n ∈ I := by
  rw [gp]
  exact Ideal.sum_mem _ fun i _ => sm (I.pow_mem_of_mem (hx i) _ (pow_pos hp.out.pos _)) _

lemma gtail (H : I ^ N = 0) (hx : HasNilpSupport p I M x) (n : ℕ) (h : M+N ≤ n) :
    G x n = 0 := by
  rw [gp]
  apply sum_eq_zero
  intro i _
  by_cases hi : M ≤ i
  · simp [T,hx.2 i hi,zero_pow (pow_pos hp.out.pos _).ne']
  exact gz H (hx.1 i) (by omega)

lemma gsum (H : I ^ N = 0) (hx : HasNilpSupport p I M x) :
    wittGhostSum p N M x = ∑ i ∈ range M, artinHasseLog p N (x.coeff i) := by
  change ∑ n ∈ range (M+N), G x n = _
  let f (n i : ℕ) := if i ≤ n then T p (x.coeff i) (n-i) else 0
  have e (n : ℕ) : G x n = ∑ i ∈ range (M+N), f n i := by
    rw [gp]
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    rotate_left 2
    · intro i hi hj
      simp [f,Nat.le_of_lt_succ (mem_range.mp hi)]
    · intro i hi hj
      simp at hj
      simp [T,hx.2 i (by omega),zero_pow (pow_pos hp.out.pos _).ne']
    · intro i hi hj
      simp at hj
      simp [f,show ¬i ≤ n by omega]
  simp_rw [e]
  rw [sum_comm]
  symm
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  rotate_left 2
  · intro i hi _
    replace hi := mem_range.mp hi
    have eq : M+N = i+(M+N-i) := by omega
    rw [eq,sum_range_add,sum_eq_zero,zero_add]
    · simp only [f, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
      change ∑ k ∈ range N, T p (x.coeff i) k = _
      apply sum_subset (range_mono (by omega : N ≤ M+N-i))
      intro k _ h
      exact gz H (hx.1 i) (by simpa using h)
    · intro j hj
      simp [f,not_le.mpr (mem_range.mp hj)]
  · intro i hi hj
    simp at hi hj
    omega
  · intro i _ hi
    simp at hi
    simp [f,T,hx.2 i hi,zero_pow (pow_pos hp.out.pos _).ne']

lemma recover (H : I ^ N = 0) (hg : ∀ i, G x i ∈ I)
    (ht : ∀ i ≥ M, G x i = 0) : HasNilpSupport p I (M+N) x := by
  have aux (n : ℕ) : x.coeff n ∈ I^(n-M+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := gp x n
      rw [sum_range_succ, Nat.sub_self,show T p (x.coeff n) 0 = x.coeff n by simp [T]] at e
      rw [eq_sub_of_add_eq' e.symm]
      apply Ideal.sub_mem
      · by_cases h : M ≤ n
        · rw [ht n h]; exact Ideal.zero_mem _
        rw [Nat.sub_eq_zero_of_le (by omega : n ≤ M),zero_add,pow_one]
        exact hg _
      apply Ideal.sum_mem
      intro i hi
      replace hi := mem_range.mp hi
      apply sm
      have u := Ideal.pow_mem_pow (ih i hi) (p^(n-i))
      rw [← pow_mul] at u
      apply Ideal.pow_le_pow_right _ u
      have h := Nat.lt_pow_self (n:=n-i) hp.out.one_lt
      rw [add_mul,one_mul]
      have := Nat.le_mul_of_pos_right (i-M) (pow_pos hp.out.pos (n-i))
      omega
  constructor
  · intro i
    exact Ideal.pow_le_self (by omega : i-M+1 ≠ 0) (aux i)
  intro n hn
  have t : x.coeff n ∈ I^N := Ideal.pow_le_pow_right (by omega) (aux n)
  simpa [H] using t

lemma ga (x y : WittVector p R) (n : ℕ) : G (x+y) n = G x n + G y n := by
  simp [G,smul_add]

lemma gv (x : WittVector p R) (n : ℕ) :
    G (verschiebung x) (n+1) = G x n := by
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [G,G,ghostComponent_verschiebung,show (p:R) = algebraMap ℚ R (p:ℚ) by simp,
    ← Algebra.smul_def,smul_smul,pow_succ]
  congr 1
  field_simp

lemma bijG : Function.Bijective (G (p:=p) (R:=R)) := by
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have u : IsUnit (p:R) := by simpa using (isUnit_iff_ne_zero.mpr nz).map (algebraMap ℚ R)
  let _ := u.invertible
  let e := ghostEquiv p R
  constructor
  · intro a b h
    apply e.injective
    funext n
    have t := congrArg (fun f : ℕ → R => (p:ℚ)^n • f n) h
    change ghostComponent n a = ghostComponent n b
    simpa [G,smul_smul,nz] using t
  · intro f
    refine ⟨e.symm (fun n => (p:ℚ)^n • f n),?_⟩
    funext n
    change (1/(p:ℚ)^n) • e (e.symm _) n = _
    rw [RingEquiv.apply_symm_apply,smul_smul]
    simp [nz]

lemma expAdd (H : I ^ N = 0) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    truncExp N (a+b) = truncExp N a * truncExp N b := by
  have t {u : R} (hu : u ∈ I) : truncExp N u = IsNilpotent.exp u := by
    rw [IsNilpotent.exp_eq_sum (vanish H hu le_rfl)]
    simp [truncExp]
  rw [t (I.add_mem ha hb),t ha,t hb]
  exact IsNilpotent.exp_add_of_commute (Commute.all _ _)
    ⟨N,vanish H ha le_rfl⟩ ⟨N,vanish H hb le_rfl⟩

lemma bound (H : I ^ N = 0) (hx : HasNilpSupport p I M x) {L : ℕ} (h : M+N ≤ L) :
    (∑ i ∈ range L, G x i) = wittGhostSum p N M x := by
  symm
  change (∑ i ∈ range (M+N), G x i) = _
  apply sum_subset (range_mono h)
  exact fun i _ hi => gtail H hx i (by simpa using hi)

lemma formula (hn : 1 ≤ N) (H : I ^ N = 0) (hx : HasNilpSupport p I M x) :
    wittExpQ p N M x = truncExp N (wittGhostSum p N M x) := by
  rw [gsum H hx]
  have h (i : ℕ) := nearMem (nearLog p hn) (hx.1 i)
  unfold wittExpQ artinHasseExp
  clear hx
  induction M with
  | zero => simpa using (sub_eq_zero.mp (nearExp H hn).1).symm
  | succ m ih =>
    rw [prod_range_succ,sum_range_succ,ih,expAdd H (Ideal.sum_mem _ (fun i _ => h i)) (h m)]

lemma qadd (hn : 1 ≤ N) (H : I ^ N = 0) (hx : HasNilpSupport p I M x)
    (hy : HasNilpSupport p I M y) :
    HasNilpSupport p I (M+2*N) (x+y) ∧
    wittExpQ p N (M+2*N) (x+y) = wittExpQ p N M x * wittExpQ p N M y := by
  have hs : HasNilpSupport p I (M+N+N) (x+y) := by
    apply recover H (gmem (addmem hx.1 hy.1))
    intro i hi
    rw [ga,gtail H hx i hi,gtail H hy i hi,zero_add]
  rw [show M+2*N = M+N+N by omega]
  refine ⟨hs,?_⟩
  rw [formula hn H hs, formula hn H hx, formula hn H hy,
    ← bound H hx (by omega : M+N ≤ M+N+N+N),← bound H hy (by omega : M+N ≤ M+N+N+N)]
  change truncExp N (∑ i ∈ range (M+N+N+N), G (x+y) i) = _
  simp_rw [ga,sum_add_distrib]
  exact expAdd H (Ideal.sum_mem _ fun i _ => gmem hx.1 i) (Ideal.sum_mem _ fun i _ => gmem hy.1 i)

lemma qker (hn : 1 ≤ N) (H : I ^ N = 0) (hx : HasNilpSupport p I M x) :
    wittExpQ p N M x = 1 ↔ ∃ z : WittVector p R, IsNilpWitt p I z ∧ x = z - verschiebung z := by
  rw [formula hn H hx]
  let s (n : ℕ) := ∑ i ∈ range (n+1), G x i
  have eq (z : WittVector p R) : x = z - verschiebung z ↔ G z = s := by
    rw [eq_sub_iff_add_eq]
    have v : G (verschiebung z) 0 = 0 := by simp [G,ghostComponent_zero_verschiebung]
    constructor
    · intro e
      funext n
      have a (k : ℕ) := (ga x (verschiebung z) k).symm.trans (congrArg (fun w => G w k) e)
      induction n with
      | zero => simpa [s,v] using (a 0).symm
      | succ n ih =>
        rw [← a (n+1),gv,ih,add_comm]
        exact (sum_range_succ _ _).symm
    · intro e
      apply bijG.1
      funext n
      rw [ga]
      cases n with
      | zero => simp [v,e,s]
      | succ n => rw [gv,e,add_comm]; exact (sum_range_succ _ _).symm
  constructor
  · intro h
    have hg : wittGhostSum p N M x ∈ I := Ideal.sum_mem _ (fun i _ => gmem hx.1 i)
    have t := zeroNear H (nearExp H hn) hg (sub_eq_zero.mpr h)
    obtain ⟨z,hz⟩ := (bijG (p:=p)).2 s
    have u : HasNilpSupport p I (M+N+N) z := by
      apply recover H
      · rw [hz]; exact fun n => Ideal.sum_mem _ fun i _ => gmem hx.1 i
      intro i hi
      rw [hz]
      exact (bound H hx (by omega : M+N ≤ i+1)).trans t
    exact ⟨z,⟨u.1,_,u.2⟩,(eq z).mpr hz⟩
  · rintro ⟨z,⟨hz,k,hk⟩,e⟩
    have a := congrFun ((eq z).mp e) (M+N+k+N)
    rw [gtail H (show HasNilpSupport p I k z from ⟨hz,hk⟩) _ (by omega)] at a
    unfold s at a
    rw [← bound H hx (by omega : M+N ≤ M+N+k+N+1),← a]
    exact sub_eq_zero.mp (nearExp H hn).1
end

lemma single (p : ℕ) {a : R} (ha : a ∈ I) : HasNilpSupport p I 1 (singleWitt p a) := by
  constructor
  · intro i
    cases i <;> simp [singleWitt,ha]
  intro i hi
  simp [singleWitt,show i ≠ 0 by omega]

lemma ch (H : I ^ 3 = 0) (hc : 2*c = 1+delta p R) {L : ℕ}
    (hl : L = M+1 ∨ L = M ∧ delta p R = 0)
    (hx : HasNilpSupport p I M x) (hy : HasNilpSupport p I M y) :
    HasNilpSupport p I L (x+y) ∧ P c (x+y) L = P c x M * P c y M := by
  have le : M ≤ L := by rcases hl with h|⟨h,_⟩ <;> omega
  refine ⟨⟨addmem hx.1 hy.1,?_⟩,?_⟩
  · rintro (_|n) h
    · rw [add_coeff_zero,hx.2 _ (by omega),hy.2 _ (by omega),zero_add]
    rw [cube H _ _ hx.1 hy.1,hx.2 _ (by omega),hy.2 _ (by omega)]
    rcases hl with rfl|⟨rfl,e⟩
    · simp [hx.2 n (by omega)]
    simp [e]
  rw [partialProd H hc hx.1 hy.1,stable c hx le,stable c hy le]
  rcases hl with rfl|⟨rfl,e⟩
  · simp [carry,hx.2 M le_rfl]
  cases L <;> simp [carry,e]

lemma law (H : I ^ 3 = 0) (hc : 2*c = 1+delta p R) {L : ℕ}
    (hl : L = 1+1 ∨ L = 1 ∧ delta p R = 0) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    P c (singleWitt p (a-c*a^2)) 1 = 1+a ∧
    P c (singleWitt p (a-c*a^2) + singleWitt p (b-c*b^2)) L - 1 = a+b+a*b := by
  have h {z : R} (hz : z ∈ I) : HasNilpSupport p I 1 (singleWitt p (z-c*z^2)) :=
    single p (I.sub_mem hz (I.mul_mem_left _ (by rw [pow_two]; exact I.mul_mem_left _ hz)))
  have e {z : R} (hz : z ∈ I) : P c (singleWitt p (z-c*z^2)) 1 = 1+z := by
    simpa [P,singleWitt] using (invF H c hz).1
  refine ⟨e ha,?_⟩
  rw [(ch H hc hl (h ha) (h hb)).2,e ha,e hb]
  ring

end Display
open Display

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_337016.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp R _ _ I N hn H
    refine ⟨?_,?_,fun _ _ _ a b => qadd hn H a b,?_,fun _ _ h => qker hn H h,?_⟩
    · intro M x hx
      refine ⟨formula hn H hx,?_⟩
      rw [formula hn H hx]
      exact nearMem (nearExp H hn) (show wittGhostSum p N M x ∈ I from
        Ideal.sum_mem _ (fun i _ => gmem hx.1 i))
    · intro m n x hx hy
      rw [formula hn H hx,formula hn H hy,← bound H hx (by omega : m+N ≤ m+n+N),
        ← bound H hy (by omega : n+N ≤ m+n+N)]
    · intro x _ e
      replace e := sub_eq_zero.mp e
      ext n
      rw [zero_coeff]
      induction n with
      | zero => rw [e,verschiebung_coeff_zero]
      | succ n ih => rw [e,verschiebung_coeff_add_one,ih]
    have sur (a : R) : ∃ z : WittVector p R, a ∈ I →
        HasNilpSupport p I 1 z ∧ wittExpQ p N 1 z = 1+a := by
      by_cases ha : a ∈ I
      · obtain ⟨b,hb,e⟩ := liftNear H (nearExp H hn) ha
        obtain ⟨d,hd,t⟩ := liftNear H (nearLog p hn) hb
        refine ⟨singleWitt p d,fun _ => ⟨single p hd,?_⟩⟩
        change truncExp N b - 1 = a at e
        simpa [wittExpQ,artinHasseExp,singleWitt,t,add_comm] using sub_eq_iff_eq_add.mp e
      exact ⟨0,fun h => (ha h).elim⟩
    choose s hs using sur
    refine ⟨s,hs,?_⟩
    intro a ha b hb
    rw [(qadd hn H (hs a ha).1 (hs b hb).1).2,(hs a ha).2,(hs b hb).2]
    ring
  · intro R _ I H
    have hc : 2*(1:R) = 1+delta 2 R := by norm_num [delta]
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hx hy
      exact ⟨add_coeff_zero _ _,fun n => by simpa [delta] using cube H x y hx hy n⟩
    · intro M x y hx hy
      simpa only [wittExp2Cube,P,F,one_mul] using ch H hc (Or.inl rfl) hx hy
    · intro M x hx
      simpa only [wittExp2Cube,P,F,one_mul] using cubeExact H hc hx
    · intro a ha b hb
      simpa only [wittExp2Cube,P,F,one_mul] using law H hc (Or.inl rfl) ha hb
  · intro p hp h R _ u hu I H
    have d : delta p R = 0 := if_neg h
    have hc : 2*u.inv = 1+delta p R := by rw [← hu,d,add_zero]; exact u.val_inv
    refine ⟨?_,fun _ _ _ hx hy => ch H hc (Or.inr ⟨rfl,d⟩) hx hy,
      fun _ _ hx => cubeExact H hc hx,fun _ ha _ hb => law H hc (Or.inr ⟨rfl,d⟩) ha hb⟩
    intro x y hx hy n
    cases n with
    | zero => exact add_coeff_zero _ _
    | succ n => simp [cube H x y hx hy n,d]
  · intro p hp
    constructor
    · rw [Ideal.span_singleton_pow,← Nat.cast_pow,ZMod.natCast_self,Ideal.span_singleton_zero]
      rfl
    intro h
    have co : Nat.Coprime 2 (p^3) :=
      ((Nat.coprime_primes Nat.prime_two hp.out).mpr h.symm).pow_right _
    exact ⟨ZMod.unitOfCoprime 2 co,by simp⟩
