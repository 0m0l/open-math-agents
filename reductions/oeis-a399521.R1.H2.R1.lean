import OMAReductions.R_oeis_a399521_R1
import Mathlib

-- Reduction oeis-a399521.R1.H2.R1 of step oeis-a399521.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a399521_R1_H2_R1


/-!
# Detecting lost periods by two color-one tests

Use the square mex recursion and the finite-state idea from OEIS A399521
(https://oeis.org/A399521), together with synchronize and the zero-mask
theorem of the parent reduction. First prove a joint repetition bound
for the first N+1 rows. A failed divisibility test then has a witness shift
q obtained by dividing that joint period by a single prime power.

At N = 2^r, put x = 2Nj + N. The preceding N colors in row N are zero.
Thus T(x,N) = 1. Whether the next two entries differ from 1 is determined
by only five tests for color 1 in rows N-1 and N-2. A shift preserving
row N must preserve both Boolean results. The two hypotheses below ask
for separation by these tests, first for powers of two, then for powers
of odd primes. They use only rows strictly below N and finite windows.

Separation is a sufficient criterion. Losing visibility in these two
cells would not on its own refute the original conjecture. Numerical
check at N = 128, S = 1935036, P = 245760, for q = P/p and p = 2,3,5:
the adjacent pair ending respectively at 1940610, 1946498 and 1937794
has color 1 in row 128, and the shifted pair has color 1 in row 127.
These examples motivate the tests and are not used in the proof.
-/
open OMA.S_oeis_a399521 OMA.R_oeis_a399521_R1



lemma mex_spec (x y : ℕ) :
    T x y ≤ y ∧
    (∀ c < T x y, ∃ d, 0 < d ∧ d ≤ min x y ∧
      T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c) ∧
    (∀ d, 0 < d → d ≤ min x y → T (x-d) y = T x y →
      T x (y-d) = T x y → T (x-d) (y-d) ≠ T x y) := by
  classical
  let m := min x y
  let S := {c : ℕ | ¬ ∃ d : Fin m, T (x-(d.val+1)) y = c ∧
    T x (y-(d.val+1)) = c ∧ T (x-(d.val+1)) (y-(d.val+1)) = c}
  have e : T x y = sInf S := by rw [T]
  have attain : ∃ c ∈ S, c ≤ m := by
    by_contra! h
    have ex : ∀ c : Fin (m+1), ∃ d : Fin m, T (x-(d.val+1)) y = c.val := by
      intro c
      by_contra! f
      have hc : c.val ∈ S := fun ⟨d,eq,_⟩ => f d eq
      exact (h _ hc).not_ge (Nat.le_of_lt_succ c.isLt)
    choose f hf using ex
    obtain ⟨i,j,ij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact ij (Fin.ext (by rw [←hf i,←hf j,eq]))
  obtain ⟨c,hc,cm⟩ := attain
  have h : T x y ∈ S := e.symm ▸ Nat.sInf_mem ⟨c,hc⟩
  refine ⟨e.le.trans ((Nat.sInf_le hc).trans (cm.trans (min_le_right _ _))),?_,?_⟩
  · intro t lt
    have f : t ∉ S := fun mem => lt.not_ge (e.le.trans (Nat.sInf_le mem))
    obtain ⟨i,eq⟩ := not_not.mp f
    exact ⟨i.val+1,by omega,i.isLt,eq⟩
  · intro d pos le a b c
    exact h ⟨⟨d-1,by unfold m;omega⟩,by simpa [Nat.sub_add_cancel pos] using And.intro a (And.intro b c)⟩

lemma repeat_window (N : ℕ) :
    ∃ S P : ℕ, N ≤ S ∧ 0 < P ∧ S+P ≤ N+(N+1)^((N+1)*N) ∧
      ∀ x, S ≤ x → x < S+N → ∀ y ≤ N, T (x+P) y = T x y := by
  let L := (N+1)^((N+1)*N)
  let state := fun i : Fin (L+1) => fun j : Fin N => fun y : Fin (N+1) =>
    (⟨T (N+i.val+j.val) y.val, lt_of_le_of_lt (mex_spec _ _).1 y.isLt⟩ : Fin (N+1))
  have small : Fintype.card (Fin N → Fin (N+1) → Fin (N+1)) < Fintype.card (Fin (L+1)) := by
    simp only [Fintype.card_fun,Fintype.card_fin,L,pow_mul]
    omega
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt state small
  obtain ⟨u,v,lt,h⟩ : ∃ u v, u < v ∧ state u = state v := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,eq⟩
    · exact ⟨j,i,l,eq.symm⟩
  have vl : v.val ≤ (N+1)^((N+1)*N) := Nat.le_of_lt_succ v.isLt
  have uv : u.val < v.val := lt
  refine ⟨N+u.val,v.val-u.val,by omega,by omega,by omega,?_⟩
  intro x lo hi y hy
  have e := congrArg Fin.val (congrFun (congrFun h (⟨x-(N+u.val),by omega⟩ : Fin N)) ⟨y,by omega⟩)
  dsimp only [state] at e
  rw [show N+u.val+(x-(N+u.val)) = x by omega,
    show N+v.val+(x-(N+u.val))=x+(v.val-u.val) by omega] at e
  exact e.symm

lemma extend_window {N S P : ℕ} (ns : N ≤ S)
    (win : ∀ x, S ≤ x → x < S+N → ∀ y ≤ N, T (x+P) y = T x y) :
    ∀ y ≤ N, ∀ x ≥ S, T (x+P) y = T x y := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    exact synchronize y P S (hy.trans ns) (fun x hx z hz => ih z hz (by omega) x hx)
      (fun x hx xu => win x hx (by omega) y hy)


lemma first_color {x y : ℕ} (pos : T x y ≠ 0) :
    T x y ≠ 1 ↔ ∃ d, 0 < d ∧ d ≤ min x y ∧
      T (x-d) y = 1 ∧ T x (y-d) = 1 ∧ T (x-d) (y-d) = 1 := by
  constructor
  · intro h
    exact (mex_spec x y).2.1 1 (by omega)
  · rintro ⟨d,hd,le,a,b,c⟩ h
    rw [←h] at a b c
    exact (mex_spec x y).2.2 _ hd le a b c

lemma signature (r j : ℕ) (hr : 2 < 2^r) :
    let N := 2^r
    let x := 2^(r+1)*j+N
    let A := T x (N-1) = 1 ∧ T (x+1) (N-1) = 1
    let B := T (x+1) (N-1) = 1 ∧ T (x+2) (N-1) = 1
    let C := T x (N-2) = 1 ∧ T (x+2) (N-2) = 1
    (T (x+1) N ≠ 1 ↔ A) ∧ (T (x+2) N ≠ 1 ↔ C ∨ (¬ A ∧ B)) := by
  let N := 2^r
  let x := 2^(r+1)*j+N
  have nx : N ≤ x := Nat.le_add_left _ _
  have high (i : ℕ) (hi : i < N) : T (x+i) N ≠ 0 := by
    rw [Ne,zero_iff]
    unfold x N
    rw [add_assoc,Nat.and_two_pow,Nat.testBit_two_pow_mul_add j (by rw [pow_succ];unfold N at hi;omega) r]
    have e : (2^r+i).testBit r = true := by
      rw [show 2^r+i=2^r*1+i by ring,Nat.testBit_two_pow_mul_add 1 hi r]
      simp
    simp [e]
  have low (i d : ℕ) (id : i < d) (dn : d ≤ N) : T (x+i-d) N = 0 := by
    have eq : x+i-d=2^(r+1)*j+(N+i-d) := by unfold x;omega
    rw [eq,zero_iff]
    unfold N at *
    rw [Nat.and_two_pow,Nat.testBit_two_pow_mul_add j (by rw [pow_succ];omega) r]
    simp [Nat.testBit_lt_two_pow (by omega : 2^r+i-d < 2^r)]
  change 2 < N at hr
  have one : T x N = 1 := by
    by_contra! no
    obtain ⟨d,hd,le,a,_⟩ := (first_color (by simpa using high 0 (by omega) : T x N ≠ 0)).mp no
    have z := low 0 d hd (by omega)
    simp [a] at z
  have second : T (x+1) N ≠ 1 ↔ T x (N-1) = 1 ∧ T (x+1) (N-1) = 1 := by
    rw [first_color (high 1 (by omega))]
    constructor
    · rintro ⟨d,p,l,a,b,c⟩
      have de : d=1 := by
        by_contra! ne
        have := low 1 d (by omega) (by omega)
        omega
      subst d
      rw [Nat.add_sub_cancel] at c
      exact ⟨c,b⟩
    · rintro ⟨u,v⟩
      exact ⟨1,by omega,by omega,by simpa using one,v,by simpa using u⟩
  refine ⟨second,?_⟩
  change T (x+2) N ≠ 1 ↔ _ ∨ (¬ (T x (N-1) = 1 ∧ T (x+1) (N-1) = 1) ∧ _)
  rw [first_color (high 2 hr),←second,not_not]
  constructor
  · rintro ⟨d,p,l,a,b,c⟩
    have de : d=1 ∨ d=2 := by
      by_contra! ne
      have := low 2 d (by omega) (by omega)
      omega
    rcases de with rfl|rfl
    · rw [show x+2-1=x+1 by omega] at a c
      exact Or.inr ⟨a,c,b⟩
    · rw [Nat.add_sub_cancel] at c
      exact Or.inl ⟨c,b⟩
  · rintro (⟨u,v⟩|⟨a,b,c⟩)
    · exact ⟨2,by omega,by omega,by simpa using one,v,by simpa using u⟩
    · exact ⟨1,by omega,by omega,by rwa [show x+2-1=x+1 by omega],c,by rwa [show x+2-1=x+1 by omega]⟩


lemma least {n S P : ℕ} (pp : 0 < P) (tail : ∀ x ≥ S, T (x+P) n = T x n) :
    0 < a n ∧ a n ∣ P ∧ ∃ M, ∀ x ≥ M, T (x+a n) n = T x n := by
  have mem : a n ∈ {p : ℕ | 1 ≤ p ∧ ∃ m, ∀ x ≥ m, T (x+p) n = T x n} :=
    Nat.sInf_mem ⟨P,pp,S,tail⟩
  exact ⟨mem.1,least_period_dvd n P pp ⟨S,tail⟩,mem.2⟩

lemma period_mult {n S P : ℕ} (tail : ∀ x ≥ S, T (x+P) n = T x n)
    (x : ℕ) (xs : S ≤ x) (j : ℕ) : T (x+P*j) n = T x n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,←add_assoc,tail _ (by omega),ih]

lemma transfer {n S P q : ℕ} (pp : 0 < P)
    (tail : ∀ x ≥ S, T (x+P) n = T x n) (hq : a n ∣ q) :
    ∀ x ≥ S, T (x+q) n = T x n := by
  obtain ⟨_,_,M,h⟩ := least pp tail
  obtain ⟨j,rfl⟩ := hq
  intro x hx
  have ml : M ≤ P*M := Nat.le_mul_of_pos_left _ pp
  rw [←period_mult tail (x+a n*j) (by omega) M,←period_mult tail x hx M,
    show x+a n*j+P*M=x+P*M+a n*j by omega, period_mult h _ (by omega)]

lemma finite_failure {n S P q : ℕ} (pp : 0 < P) (qp : 0 < q)
    (tail : ∀ x ≥ S, T (x+P) n = T x n) (fail : ¬ a n ∣ q) :
    ∃ x, S ≤ x ∧ x < S+P ∧ T (x+q) n ≠ T x n := by
  by_contra! h
  apply fail
  refine least_period_dvd _ _ qp ⟨S,fun x hx => ?_⟩
  let i := S+(x-S)%P
  let j := (x-S)/P
  have e : x=i+P*j := by
    have := Nat.mod_add_div (x-S) P
    unfold i j
    omega
  have hi : S ≤ i := Nat.le_add_right _ _
  have lt : i < S+P := Nat.add_lt_add_left (Nat.mod_lt _ pp) _
  rw [e,add_right_comm,period_mult tail _ (by omega),period_mult tail _ hi,h i hi lt]

lemma isolate {a b P : ℕ} (pos : 0 < P) (ha : a ∣ P) (hb : b ∣ P)
    (miss : ¬ a ∣ b) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ∣ P ∧ 0 < P/p^k ∧ b ∣ P/p^k ∧ ¬ a ∣ P/p^k := by
  have neg : ¬ P/b ∣ P/a := by
    intro h
    have t := (Nat.dvd_div_iff_mul_dvd ha).mp h
    have m : a*(P/b) ∣ b*(P/b) := by rwa [Nat.mul_div_cancel' hb]
    exact miss (Nat.dvd_of_mul_dvd_mul_right (Nat.div_pos (Nat.le_of_dvd pos hb) (Nat.pos_of_dvd_of_pos hb pos)) m)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at neg
  push Not at neg
  obtain ⟨p,k,pr,hb',ha'⟩ := neg
  have dp := hb'.trans (Nat.div_dvd_of_dvd hb)
  have kp : 0 < k := by
    by_contra! h
    exact ha' (by simp [show k=0 by omega])
  refine ⟨p,k,pr,kp,dp,Nat.div_pos (Nat.le_of_dvd pos dp) (pow_pos pr.pos k),?_,?_⟩
  · rw [Nat.dvd_div_iff_mul_dvd dp,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hb).mp hb'
  · intro h
    apply ha'
    rw [Nat.dvd_div_iff_mul_dvd ha,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd dp).mp h

/-- Two-adic separation by entries one and two beyond the zero run. -/
def H1 : Prop :=
  ∀ r S P k : ℕ, 7 ≤ r → 0 < k →
    let N := 2^r
    let q := P/2^k
    N ≤ S → 0 < P → S+P ≤ N+(N+1)^((N+1)*N) →
    (∀ x, S ≤ x → x < S+N → ∀ y < N, T (x+P) y = T x y) →
    2^k ∣ P → 2^(r+1) ∣ q →
    (∃ u, S ≤ u ∧ u < S+P ∧ T (u+q) (N-1) ≠ T u (N-1)) →
    let A := fun x => T x (N-1) = 1 ∧ T (x+1) (N-1) = 1
    let B := fun x => T (x+1) (N-1) = 1 ∧ T (x+2) (N-1) = 1
    let C := fun x => T x (N-2) = 1 ∧ T (x+2) (N-2) = 1
    ∃ j : ℕ, let x := 2^(r+1)*j+N
      S ≤ x ∧ x < S+P ∧
      (¬ (A x ↔ A (x+q)) ∨
       ¬ ((C x ∨ (¬ A x ∧ B x)) ↔ (C (x+q) ∨ (¬ A (x+q) ∧ B (x+q)))))

/-- Odd-primary separation by the same two Boolean tests. -/
def H2 : Prop :=
  ∀ r S P p k : ℕ, 7 ≤ r → p.Prime → Odd p → 0 < k →
    let N := 2^r
    let q := P/p^k
    N ≤ S → 0 < P → S+P ≤ N+(N+1)^((N+1)*N) →
    (∀ x, S ≤ x → x < S+N → ∀ y < N, T (x+P) y = T x y) →
    p^k ∣ P → 2^(r+1) ∣ q →
    (∃ u, S ≤ u ∧ u < S+P ∧ T (u+q) (N-1) ≠ T u (N-1)) →
    let A := fun x => T x (N-1) = 1 ∧ T (x+1) (N-1) = 1
    let B := fun x => T (x+1) (N-1) = 1 ∧ T (x+2) (N-1) = 1
    let C := fun x => T x (N-2) = 1 ∧ T (x+2) (N-2) = 1
    ∃ j : ℕ, let x := 2^(r+1)*j+N
      S ≤ x ∧ x < S+P ∧
      (¬ (A x ↔ A (x+q)) ∨
       ¬ ((C x ∨ (¬ A x ∧ B x)) ↔ (C (x+q) ∨ (¬ A (x+q) ∧ B (x+q)))))

lemma recover (h1 : H1) (h2 : H2) (r : ℕ) (hr : 7 ≤ r) :
    a (2^r-1) ∣ a (2^r) := by
  let N := 2^r
  have big : 128 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  obtain ⟨S,P,ns,pp,bound,win⟩ := repeat_window N
  have tail := extend_window ns win
  have low := tail (N-1) (by omega)
  have high := tail N le_rfl
  by_contra bad
  obtain ⟨p,k,pr,kp,dp,qp,dq,miss⟩ := isolate pp (least pp low).2.1 (least pp high).2.1 bad
  let q := P/p^k
  have dv : 2^(r+1) ∣ q := by
    have h := binaryPeriod_dvd_a N (by omega)
    rw [show N.log2=r from Nat.log2_two_pow] at h
    exact h.trans dq
  have mismatch := finite_failure pp qp low miss
  have below : ∀ x, S ≤ x → x < S+N → ∀ y < N, T (x+P) y = T x y :=
    fun x a b y c => win x a b y c.le
  have sep : ∀ p k : ℕ, p.Prime → 0 < k →
      let N := 2^r
      let q := P/p^k
      N ≤ S → 0 < P → S+P ≤ N+(N+1)^((N+1)*N) →
      (∀ x, S ≤ x → x < S+N → ∀ y < N, T (x+P) y = T x y) →
      p^k ∣ P → 2^(r+1) ∣ q →
      (∃ u, S ≤ u ∧ u < S+P ∧ T (u+q) (N-1) ≠ T u (N-1)) →
      let A := fun x => T x (N-1) = 1 ∧ T (x+1) (N-1) = 1
      let B := fun x => T (x+1) (N-1) = 1 ∧ T (x+2) (N-1) = 1
      let C := fun x => T x (N-2) = 1 ∧ T (x+2) (N-2) = 1
      ∃ j : ℕ, let x := 2^(r+1)*j+N
        S ≤ x ∧ x < S+P ∧
        (¬ (A x ↔ A (x+q)) ∨
         ¬ ((C x ∨ (¬ A x ∧ B x)) ↔ (C (x+q) ∨ (¬ A (x+q) ∧ B (x+q))))) := by
    intro ℓ i prime hi
    rcases prime.eq_two_or_odd with rfl|odd
    · exact h1 r S P i hr hi
    · exact h2 r S P ℓ i hr prime (Nat.odd_iff.mpr odd) hi
  obtain ⟨j,js,_,fail⟩ := sep p k pr kp ns pp bound below dp dv mismatch
  let x := 2^(r+1)*j+N
  obtain ⟨v,hv⟩ := dv
  have move : 2^(r+1)*(j+v)+N = x+q := by unfold x;rw [hv,mul_add];omega
  obtain ⟨u,w⟩ := signature r j (by change 2 < N;omega)
  have other := signature r (j+v) (by change 2 < N;omega)
  dsimp only at other
  rw [move] at other
  have pass := transfer pp high dq
  change S ≤ x at js
  have e (i : ℕ) : T (x+q+i) N = T (x+i) N := by
    rw [add_right_comm]
    exact pass _ (by omega)
  rcases fail with f|f
  · apply f
    exact u.symm.trans ((iff_of_eq (congrArg (fun z => z ≠ 1) (e 1).symm)).trans other.1)
  · apply f
    exact w.symm.trans ((iff_of_eq (congrArg (fun z => z ≠ 1) (e 2).symm)).trans other.2)

theorem main : H1 → H2 → OMA.R_oeis_a399521_R1.H2 := by
  intro h1 h2 n hn step _
  let r := n.log2+1
  have hr : 7 ≤ r := Nat.succ_le_succ ((Nat.le_log2 (by omega : n ≠ 0)).mpr hn)
  have eq : 2^r = n+1 := by
    have le := Nat.log2_self_le (by omega : n+1 ≠ 0)
    rw [step] at le
    have gt : n < 2^r := Nat.lt_log2_self
    exact le_antisymm le gt
  have h := recover h1 h2 r hr
  rw [eq,Nat.add_sub_cancel] at h
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(n.log2+1))
  rw [Nat.mul_div_cancel' (binaryPeriod_dvd_a n (by omega)),←mul_assoc,
    ←pow_succ,←step,Nat.mul_div_cancel' (binaryPeriod_dvd_a (n+1) (by omega))]
  exact h

end OMA.R_oeis_a399521_R1_H2_R1
