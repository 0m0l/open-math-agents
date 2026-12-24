import OMAReductions.R_oeis_a398229_R2_H1_R1

-- Reduction oeis-a398229.R2.H1.R1.H1.R1 of step oeis-a398229.R2.H1.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a398229_R2_H1_R1_H1_R1

/-!
A differential certificate for the squarefree case.

The linear-quotient theorem for irreducibles is due to Mesirov and Sweet
(J. Number Theory 27, 1987). Compare the trace method in the merged
oeis-a398229.R1.H1 and the degree criterion of @1-13rm0d. Here a
finite injection gives the required numerator for irreducible s without
computing field traces.

More generally, solve a binary linear system in b for each of the
bounded-degree parameters A, B, D below. The congruence can be tested
by reducing (A*b)^2 + B^2 + D*s'*b modulo s. Every solution with
the stated side conditions works, including for reducible s.
Indeed a bad multiplier g would produce a polynomial with zero
derivative divisible by s. It is divisible by s² by squarefreeness,
but its degree is too low. Evaluation at c then gives infinite descent.
-/

open Polynomial
open scoped Classical

/- An obstruction at one rational point. If the following differential
form vanishes, both coordinates vanish at c. Dividing by the square
of X-c repeats the same argument. -/
lemma anisotropic (A B E : (ZMod 2)[X]) (c : ZMod 2)
    (ha : A.eval c=1) (hb : B.eval c=1) (he : E.eval c=0)
    (hd : (derivative E).eval c=1) (g v : (ZMod 2)[X]) (hg : g ≠ 0) :
    (A*v)^2+(B*g)^2+derivative (E*(v*g)) ≠ 0 := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g v with
  | h n ih =>
    intro h
    have eval := congrArg (Polynomial.eval c) h
    rw [derivative_mul] at eval
    simp only [eval_add,eval_pow,eval_mul,eval_zero,ha,hb,hd,he,one_mul,zero_mul,add_zero] at eval
    have bits : ∀ x y : ZMod 2, x^2+y^2+x*y=0 → x=0 ∧ y=0 := by decide
    obtain ⟨hv,hg'⟩ := bits _ _ eval
    obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr (show v.IsRoot c from hv)
    obtain ⟨w,rfl⟩ := dvd_iff_isRoot.mpr (show g.IsRoot c from hg')
    let t := X-C c
    have ht : t ≠ 0 := X_sub_C_ne_zero c
    have hw : w ≠ 0 := (mul_ne_zero_iff.mp hg).2
    rw [natDegree_mul ht hw,natDegree_X_sub_C] at hn
    apply ih w.natDegree (by omega) w u hw rfl
    have eq : t^2*((A*u)^2+(B*w)^2+derivative (E*(u*w)))=0 := by
      change (A*(t*u))^2+(B*(t*w))^2+derivative (E*(t*u*(t*w)))=0 at h
      rw [show E*(t*u*(t*w))=t^2*(E*(u*w)) by ring,derivative_mul,derivative_pow] at h
      simp only [Nat.cast_ofNat,CharTwo.two_eq_zero,map_zero,zero_mul,zero_add] at h
      convert h using 1
      ring
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ht)

lemma dd (f : (ZMod 2)[X]) : derivative (derivative f) = 0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,Nat.cast_add,Nat.cast_one,mul_assoc]
  have hz : ∀ z : ZMod 2, (z+1+1)*(z+1)=0 := by decide
  rw [hz,mul_zero]

lemma lift {s F : (ZMod 2)[X]} (hs : Squarefree s) (hf : derivative F = 0)
    (hd : s ∣ F) : s^2 ∣ F := by
  obtain ⟨u,rfl⟩ := hd
  have hc : IsCoprime s (derivative s) := PerfectField.separable_iff_squarefree.mpr hs
  rw [derivative_mul] at hf
  have h : s ∣ derivative s*u := (dvd_add_left (dvd_mul_right s (derivative u))).mp (hf.symm ▸ dvd_zero _)
  rw [sq]
  exact mul_dvd_mul_left s (hc.dvd_of_dvd_mul_left h)

lemma vanish_mod (s A B D b g v : (ZMod 2)[X])
    (h : s ∣ (A*b)^2+B^2+D*derivative s*b) (hv : s ∣ g*b-v) :
    s ∣ (A*v)^2+(B*g)^2+derivative (D*s*(v*g)) := by
  obtain ⟨u,hu⟩ := hv
  have he : v = g*b-s*u := by rw [← hu]; ring
  obtain ⟨w,hw⟩ := h
  refine ⟨w*g^2 - 2*A^2*g*b*u + A^2*s*u^2 - D*derivative s*u*g +
    derivative D*(v*g)+D*derivative (v*g),?_⟩
  rw [derivative_mul,derivative_mul (f:=D) (g:=s)]
  have ht := congrArg (fun z => z*g^2) hw
  rw [he] at *
  linear_combination ht

lemma no_short (s A B D b : (ZMod 2)[X]) (c : ZMod 2)
    (hs : Squarefree s) (hn : 3 ≤ s.natDegree)
    (ha : A.eval c=1) (hb : B.eval c=1) (hd : D.eval c=0)
    (hd' : (derivative D).eval c=1) (hsc : s.eval c=1)
    (la : A.natDegree ≤ 2) (lb : B.natDegree ≤ 2) (ld : D.natDegree ≤ 3)
    (h : s ∣ (A*b)^2+B^2+D*derivative s*b) (g : (ZMod 2)[X]) (hg : g ≠ 0) :
    s.natDegree ≤ g.natDegree + (g*b %ₘ s).natDegree + 2 := by
  let v := g*b %ₘ s
  have hv : s ∣ g*b-v := by
    dsimp [v]
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  have h0 := anisotropic A B (D*s) c ha hb (by simp [hd]) (by simp [derivative_mul,hd,hd',hsc]) g v hg
  have hz := lift hs (F:=(A*v)^2+(B*g)^2+derivative (D*s*(v*g)))
    (by rw [map_add,dd]; simp [derivative_pow,CharTwo.two_eq_zero]) (vanish_mod s A B D b g v h hv)
  by_contra! bad
  change g.natDegree + v.natDegree + 2 < s.natDegree at bad
  have le := natDegree_le_of_dvd hz h0
  rw [natDegree_pow] at le
  have bd := natDegree_derivative_le (D*s*(v*g))
  have h₁ := natDegree_mul_le (p:=A) (q:=v)
  have h₂ := natDegree_mul_le (p:=B) (q:=g)
  have h₃ := natDegree_mul_le (p:=D*s) (q:=v*g)
  have h₄ := natDegree_mul_le (p:=D) (q:=s)
  have h₅ := natDegree_mul_le (p:=v) (q:=g)
  have xx := le.trans (natDegree_add_le ..)
  have yy := natDegree_add_le ((A*v)^2) ((B*g)^2)
  rw [natDegree_pow,natDegree_pow] at yy
  omega

lemma small {p : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n) (hp : p ∈ degreeLT (ZMod 2) n) :
    p.natDegree < n := by
  rcases eq_or_ne p 0 with rfl|h
  · simpa using hn
  rw [mem_degreeLT,degree_eq_natDegree h] at hp
  exact_mod_cast hp

lemma short {p : (ZMod 2)[X]} {n : ℕ} (hp : p.natDegree < n) :
    p ∈ degreeLT (ZMod 2) n := by
  rw [mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)

lemma sq_of_dd {f : (ZMod 2)[X]} (h : derivative f = 0) :
    (contract 2 f)^2 = f := by
  have he : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext z
    exact (show ∀ x : ZMod 2, x^2=x by decide) z
  rw [← map_frobenius_expand,he,Polynomial.map_id,expand_contract 2 h (by decide)]

lemma quotient {f D : (ZMod 2)[X]} {n : ℕ} (hn : 3 ≤ n)
    (hd : D = X*(X+1)) (hdg : D.natDegree=2)
    (hf : derivative f = 0) (hdeg : f.natDegree ≤ 2*n)
    (h0 : ∀ x : ZMod 2, f.eval x=0) :
    ∃ u : degreeLT (ZMod 2) (n-1), (D*u.val)^2=f := by
  let z := contract 2 f
  have he : z^2=f := sq_of_dd hf
  have hz : ∀ x : ZMod 2, z.eval x=0 := by
    intro x
    have := h0 x
    rw [← he,eval_pow] at this
    exact (by decide : ∀ z : ZMod 2, z^2=0 → z=0) _ this
  have hx : X ∣ z := by simpa using (dvd_iff_isRoot.mpr (show z.IsRoot 0 from hz 0))
  obtain ⟨w,hw⟩ := hx
  have h1 := hz 1
  rw [hw,eval_mul,eval_X,one_mul] at h1
  have hdw : X+1 ∣ w := by
    rw [← CharTwo.neg_eq (1 : (ZMod 2)[X]), ← sub_eq_add_neg, ← map_one (C : ZMod 2 →+* (ZMod 2)[X])]
    exact dvd_iff_isRoot.mpr h1
  obtain ⟨u,rfl⟩ := hdw
  have hzu : D*u=z := by rw [hd,hw,mul_assoc]
  have hlt : u.natDegree < n-1 := by
    rcases eq_or_ne u 0 with h|h
    · rw [h,natDegree_zero]; omega
    have hnz : D ≠ 0 := by intro e; simp [e] at hdg
    rw [← he,← hzu,natDegree_pow,natDegree_mul hnz h,hdg] at hdeg
    omega
  exact ⟨⟨u,short hlt⟩,by change (D*u)^2=f; rw [hzu,he]⟩

lemma coding (s D : (ZMod 2)[X]) (hn : 3 ≤ s.natDegree)
    (hd : D = X*(X+1)) (hdg : D.natDegree=2)
    (heval : ∀ x : ZMod 2, s.eval x=1)
    (b : (ZMod 2)[X]) (hb : b.natDegree < s.natDegree) :
    ∃ u : degreeLT (ZMod 2) (s.natDegree-1),
      (D*u.val)^2=b^2+derivative (D*s*b) := by
  apply quotient hn hd hdg
  · rw [map_add,dd]; simp [derivative_pow,CharTwo.two_eq_zero]
  · apply (natDegree_add_le ..).trans
    rw [natDegree_pow]
    have h₁ := natDegree_derivative_le (D*s*b)
    have h₂ := natDegree_mul_le (p:=D*s) (q:=b)
    have h₃ := natDegree_mul_le (p:=D) (q:=s)
    omega
  · intro x
    have hz : D.eval x=0 := by
      rw [hd,eval_mul,eval_X,eval_add,eval_X,eval_one]
      exact (by decide : ∀ z : ZMod 2, z*(z+1)=0) x
    have hder : derivative D = 1 := by
      rw [hd,derivative_mul]
      simp
      rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    rw [derivative_mul,derivative_mul (f:=D),hder]
    simp only [eval_add,eval_mul,eval_pow,hz,heval,zero_mul,one_mul,add_zero]
    exact (by decide : ∀ z : ZMod 2, z^2+z=0) _

lemma degree_card (n : ℕ) :
    Nat.card (degreeLT (ZMod 2) n) = 2^n := by
  rw [Nat.card_congr (degreeLTEquiv (ZMod 2) n).toEquiv, Nat.card_eq_fintype_card]
  simp [ZMod.card]

lemma collision (s D b c : (ZMod 2)[X]) (hs : Irreducible s)
    (hb : b^2+derivative (D*s*b)=c^2+derivative (D*s*c))
    (h : b ≠ c) (hb' : b.natDegree < s.natDegree) (hc' : c.natDegree < s.natDegree) :
    b-c = (D*derivative s)%ₘ s := by
  have ms : s.Monic := (by decide : ∀ z : ZMod 2, z ≠ 0 → z=1) _
    (leadingCoeff_ne_zero.mpr hs.ne_zero)
  have hd : s ∣ (b-c)*(b-c+D*derivative s) := by
    refine ⟨-(derivative D*(b-c)+D*(derivative b-derivative c)),?_⟩
    rw [derivative_mul,derivative_mul (f:=D),derivative_mul (f:=D*s),derivative_mul (f:=D)] at hb
    have hz : (b-c)^2=b^2-c^2 := by
      rw [sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char]
    rw [mul_add,← sq,hz]
    linear_combination hb
  have he := (hs.prime.dvd_or_dvd hd).resolve_left (fun hdiv =>
    (lt_of_le_of_lt (natDegree_sub_le b c) (max_lt hb' hc')).not_ge
      (natDegree_le_of_dvd hdiv (sub_ne_zero.mpr h)))
  rw [← CharTwo.neg_eq (D*derivative s),← sub_eq_add_neg] at he
  have hh := modByMonic_eq_of_dvd_sub ms he
  rwa [(modByMonic_eq_self_iff ms).mpr (degree_lt_degree
    (lt_of_le_of_lt (natDegree_sub_le b c) (max_lt hb' hc')))] at hh

/- The compressed form has n-1 binary coefficients. Two distinct inputs
in one fiber differ by the same polynomial. Recording one coefficient
therefore makes the map bijective, with no need for a trace formula. -/
lemma irreducible_case (s : (ZMod 2)[X]) (hs : Irreducible s)
    (hn : 3 ≤ s.natDegree) (heval : ∀ x : ZMod 2, s.eval x = 1) :
    ∃ b : (ZMod 2)[X], b.natDegree < s.natDegree ∧
      s ∣ (1*b)^2+1^2+X*(X+1)*derivative s*b := by
  let D : (ZMod 2)[X] := X*(X+1)
  have hdg : D.natDegree = 2 := by
    have h : (X+(1:(ZMod 2)[X])).natDegree=1 := by simpa using natDegree_X_add_C (1:ZMod 2)
    have ne : (X+(1:(ZMod 2)[X])) ≠ 0 := by intro hz; simp [hz] at h
    dsimp [D]
    rw [natDegree_mul X_ne_zero ne,natDegree_X,h]
  have hall := fun b : degreeLT (ZMod 2) s.natDegree =>
    coding s D hn rfl hdg heval b.val (small (by omega) b.property)
  choose key keyeq using hall
  let t := (D*derivative s)%ₘ s
  have pivot : ∃ i, t.coeff i = 0 → t = 0 := by
    by_contra! h
    exact (h 0).2 (by ext i; exact (h i).1)
  obtain ⟨i,hi⟩ := pivot
  let F := fun b : degreeLT (ZMod 2) s.natDegree => (key b,b.val.coeff i)
  have inj : Function.Injective F := by
    intro b c h
    have hkey : key b = key c := (Prod.mk.inj h).1
    have heq := keyeq b
    rw [hkey,keyeq c] at heq
    apply Subtype.ext
    by_contra hne
    have hv : b.val-c.val=t := collision s D _ _ hs heq.symm hne
      (small (by omega) b.property) (small (by omega) c.property)
    have hz : t.coeff i=0 := by rw [← hv,coeff_sub,(Prod.mk.inj h).2,sub_self]
    exact sub_ne_zero.mpr hne (hv.trans (hi hz))
  have card : Nat.card (degreeLT (ZMod 2) s.natDegree) =
      Nat.card (degreeLT (ZMod 2) (s.natDegree-1) × ZMod 2) := by
    rw [Nat.card_prod, degree_card, degree_card,Nat.card_eq_fintype_card,ZMod.card,
      ← pow_succ,Nat.sub_add_cancel (by omega)]
  let : Fintype (degreeLT (ZMod 2) s.natDegree) :=
    Fintype.ofEquiv _ (degreeLTEquiv (ZMod 2) _).toEquiv.symm
  let : Fintype (degreeLT (ZMod 2) (s.natDegree-1)) :=
    Fintype.ofEquiv _ (degreeLTEquiv (ZMod 2) _).toEquiv.symm
  have sur := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj, by simpa only [Nat.card_eq_fintype_card] using card⟩).2
  obtain ⟨u,hu⟩ := quotient (f:=(s+1)^2) hn (D:=D) rfl hdg
    (by simp [derivative_pow,CharTwo.two_eq_zero])
    (by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (by
          apply (natDegree_add_le ..).trans; simp))
    (by intro x; simp [heval,CharTwo.add_self_eq_zero])
  obtain ⟨b,hb⟩ := sur (u,0)
  refine ⟨b.val,small (by omega) b.property,?_⟩
  have hb' := keyeq b
  rw [(Prod.mk.inj hb).1,hu,add_pow_char,one_pow,derivative_mul,derivative_mul (f:=D)] at hb'
  change s ∣ (1*b.val)^2+1^2+D*derivative s*b.val
  refine ⟨s-derivative D*b.val-D*derivative b.val,?_⟩
  rw [one_mul,one_pow]
  have hz : (1:(ZMod 2)[X])+1=0 := CharTwo.add_self_eq_zero _
  linear_combination -hb' + hz

lemma sufficient (s : (ZMod 2)[X]) (hm : s.Monic) (hs : Squarefree s)
    (hn : 3 ≤ s.natDegree)
    (ht : ∃ A B D b : (ZMod 2)[X], ∃ c : ZMod 2, s.eval c=1 ∧ A.eval c=1 ∧ B.eval c=1 ∧
      D.eval c=0 ∧ (derivative D).eval c=1 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      D.natDegree ≤ 3 ∧ IsCoprime s B ∧ b.natDegree < s.natDegree ∧
      s ∣ (A*b)^2+B^2+D*derivative s*b) :
    ∃ b : (ZMod 2)[X], b ≠ 0 ∧ b.natDegree < s.natDegree ∧ IsCoprime s b ∧
    ∀ g : (ZMod 2)[X], g ≠ 0 → g.natDegree < s.natDegree →
      s.natDegree ≤ g.natDegree + (g * b %ₘ s).natDegree + 2 := by
  obtain ⟨A,B,D,b,c,hsc,ha,hb,hd,hd',la,lb,ld,co,ls,h⟩ := ht
  have cb : IsCoprime s b := by
    apply isCoprime_of_irreducible_dvd (fun hh => hs.ne_zero hh.1)
    intro p hi hps hpb
    have ht := hps.trans h
    rw [dvd_add_left (dvd_mul_of_dvd_right hpb _),
      dvd_add_right (dvd_pow (dvd_mul_of_dvd_right hpb A) (by decide : 2 ≠ 0))] at ht
    have cp := co.of_isCoprime_of_dvd_left hps
    exact hi.not_isUnit (cp.isUnit_of_dvd (hi.prime.dvd_of_dvd_pow ht))
  have hb0 : b ≠ 0 := by
    intro hz
    have hu := cb.isUnit_of_dvd (show s ∣ b by rw [hz]; exact dvd_zero _)
    have h1 := hm.natDegree_eq_zero.mpr (hm.eq_one_of_isUnit hu)
    omega
  exact ⟨b,hb0,ls,cb,fun g hg _ => no_short s A B D b c hs hn ha hb hd hd' hsc la lb ld h g hg⟩

lemma automatic (s : (ZMod 2)[X]) (hs : Irreducible s)
    (hn : 3 ≤ s.natDegree) :
    ∃ A B D b : (ZMod 2)[X], ∃ c : ZMod 2, s.eval c=1 ∧ A.eval c=1 ∧ B.eval c=1 ∧
      D.eval c=0 ∧ (derivative D).eval c=1 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      D.natDegree ≤ 3 ∧ IsCoprime s B ∧ b.natDegree < s.natDegree ∧
      s ∣ (A*b)^2+B^2+D*derivative s*b := by
  have he : ∀ x : ZMod 2, s.eval x=1 := by
    intro x
    apply (by decide : ∀ z : ZMod 2, z≠0 → z=1)
    intro h
    have he := degree_eq_one_of_irreducible_of_root hs (show s.IsRoot x from h)
    rw [degree_eq_natDegree hs.ne_zero] at he
    have : s.natDegree=1 := by exact_mod_cast he
    omega
  obtain ⟨b,bl,eq⟩ := irreducible_case s hs hn he
  refine ⟨1,1,X*(X+1),b,0,he 0,eval_one,eval_one,by simp,by simp [derivative_mul],
    by simp,by simp,?_,isCoprime_one_right,bl,eq⟩
  have h := natDegree_add_le (X : (ZMod 2)[X]) 1
  apply natDegree_mul_le.trans
  rw [natDegree_X,natDegree_one] at h
  rw [natDegree_X]
  omega

/-- Linear factors present, outside the differential construction. -/
def H1 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 3 ≤ s.natDegree → ¬ Irreducible s →
    (∃ x : ZMod 2, s.eval x = 0) →
    ¬ (∃ A B D b : (ZMod 2)[X], ∃ c : ZMod 2, s.eval c=1 ∧ A.eval c=1 ∧ B.eval c=1 ∧
      D.eval c=0 ∧ (derivative D).eval c=1 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      D.natDegree ≤ 3 ∧ IsCoprime s B ∧ b.natDegree < s.natDegree ∧
      s ∣ (A*b)^2+B^2+D*derivative s*b) →
    ∃ b : (ZMod 2)[X], b ≠ 0 ∧ b.natDegree < s.natDegree ∧ IsCoprime s b ∧
    ∀ g : (ZMod 2)[X], g ≠ 0 → g.natDegree < s.natDegree →
      s.natDegree ≤ g.natDegree + (g * b %ₘ s).natDegree + 2

/-- All irreducible factors of degree at least two, outside the construction. -/
def H2 : Prop :=
  ∀ s : (ZMod 2)[X], s.Monic → Squarefree s → 3 ≤ s.natDegree → ¬ Irreducible s →
    (∀ x : ZMod 2, s.eval x ≠ 0) →
    ¬ (∃ A B D b : (ZMod 2)[X], ∃ c : ZMod 2, s.eval c=1 ∧ A.eval c=1 ∧ B.eval c=1 ∧
      D.eval c=0 ∧ (derivative D).eval c=1 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      D.natDegree ≤ 3 ∧ IsCoprime s B ∧ b.natDegree < s.natDegree ∧
      s ∣ (A*b)^2+B^2+D*derivative s*b) →
    ∃ b : (ZMod 2)[X], b ≠ 0 ∧ b.natDegree < s.natDegree ∧ IsCoprime s b ∧
    ∀ g : (ZMod 2)[X], g ≠ 0 → g.natDegree < s.natDegree →
      s.natDegree ≤ g.natDegree + (g * b %ₘ s).natDegree + 2

theorem main : H1 → H2 → OMA.R_oeis_a398229_R2_H1_R1.H1 := by
  intro h1 h2 s hm hs hn
  suffices h : ∃ b : (ZMod 2)[X], b ≠ 0 ∧ b.natDegree < s.natDegree ∧ IsCoprime s b ∧
    ∀ g : (ZMod 2)[X], g ≠ 0 → g.natDegree < s.natDegree →
      s.natDegree ≤ g.natDegree + (g * b %ₘ s).natDegree + 2 by
    obtain ⟨b,good⟩ := h
    exact ⟨b,hm,good⟩
  by_cases cert : ∃ A B D b : (ZMod 2)[X], ∃ c : ZMod 2, s.eval c=1 ∧ A.eval c=1 ∧ B.eval c=1 ∧
      D.eval c=0 ∧ (derivative D).eval c=1 ∧ A.natDegree ≤ 2 ∧ B.natDegree ≤ 2 ∧
      D.natDegree ≤ 3 ∧ IsCoprime s B ∧ b.natDegree < s.natDegree ∧
      s ∣ (A*b)^2+B^2+D*derivative s*b
  · exact sufficient s hm hs hn cert
  have hi : ¬ Irreducible s := fun h => cert (automatic s h hn)
  by_cases root : ∃ x : ZMod 2, s.eval x = 0
  · exact h1 s hm hs hn hi root cert
  · exact h2 s hm hs hn hi (not_exists.mp root) cert

end OMA.R_oeis_a398229_R2_H1_R1_H1_R1
