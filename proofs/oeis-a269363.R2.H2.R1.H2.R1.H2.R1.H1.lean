import OMAReductions.R_oeis_a269363_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Simultaneous binary carry loops for the neighbors of powers of two plus b

We seek w with both (2^m+b)*w and c*w fibbinary for a bounded c.
Guess the carry d of b*w above bit m-1. The three streams are b*w
below bit m, c*w, and w+d. The last stream supplies the remaining
high digits of the first product. Each row describes a low word l,
a repeating word q, and a high word h in w, of widths L, P, H.
For each stream Gate verifies that the carry and the boundary digit
permit either another copy of q or termination with h. The carries
repeat, so the certified lengths L+j*P+H give every sufficiently
large exponent in the selected residue class. All 419 rows are
checked in the kernel.

The separated digit lemma is from our common neighbor proof.
-/

namespace ShiftLoop
open OMA.S_oeis_a269363

private lemma join {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (small : a < 2 ^ k) : IsFibbinary (a + 2 ^ (k+1) * b) := by
  have sm : a < 2 ^ (k+1) := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have low (j : ℕ) (hj : j < k+1) :
      (a + 2^(k+1)*b).testBit j = a.testBit j := by
    have e := Nat.testBit_mod_two_pow (a + 2^(k+1)*b) (k+1) j
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm, hj] using e.symm
  have high (j : ℕ) :
      (a + 2^(k+1)*b).testBit (j+(k+1)) = b.testBit j := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt sm, zero_add]
  intro i
  rcases lt_trichotomy i k with h|rfl|h
  · rw [low i (by omega),low (i+1) (by omega)]
    exact ha i
  · rw [low i (by omega),Nat.testBit_lt_two_pow small]
    simp
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
    rw [add_comm (k+1) j,show j+(k+1)+1=(j+1)+(k+1) by omega,high,high]
    exact hb j

private lemma unit : IsFibbinary 1 := by
  intro i
  rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by
    exact lt_of_le_of_lt (by omega : 1 ≤ i+1) Nat.lt_two_pow_self)]
  simp

private lemma pack {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (lt : 2*a < 2^k) : IsFibbinary (a + 2^k*b) := by
  cases k with
  | zero =>
    have : a = 0 := by norm_num at lt; omega
    simpa [this] using hb
  | succ k =>
    rw [pow_succ] at lt
    exact join ha hb (by omega)


private def thin (n : ℕ) : Prop := n &&& (2*n) = 0

private instance decThin (n : ℕ) : Decidable (thin n) := by unfold thin; infer_instance

private lemma iso {n : ℕ} (a : thin n) : IsFibbinary n := by
  intro i hi
  unfold thin at a
  have t := congrArg (fun x => Nat.testBit x (i+1)) a
  simp only [Nat.testBit_and, Nat.testBit_succ (2*n) i,
    show 2*n/2=n by omega, hi.1,hi.2] at t
  simp at t

private lemma glue {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (sm : a < 2^k) (ok : 2*a < 2^k ∨ b%2=0) :
    IsFibbinary (a + 2^k*b) := by
  rcases ok with t|t
  · exact pack ha hb t
  have h : IsFibbinary (b/2) := by
    intro i
    simpa only [Nat.testBit_succ] using hb (i+1)
  have e := join ha h sm
  rwa [pow_succ, mul_assoc, show 2*(b/2)=b by omega] at e

private def Part (k n r z : ℕ) : Prop :=
  n / 2^k = r ∧ thin (n%2^k) ∧ (2*(n%2^k)<2^k ∨ z%2=0)

private instance decPart (k n r z : ℕ) : Decidable (Part k n r z) := by
  unfold Part
  infer_instance

private lemma apart {k n r z : ℕ} (h : Part k n r z) :
    ∃ a : ℕ, n=a+2^k*r ∧ a<2^k ∧ IsFibbinary a ∧ (2*a<2^k ∨ z%2=0) := by
  refine ⟨n%2^k,?_,Nat.mod_lt _ (by positivity),iso h.2.1,h.2.2⟩
  rw [← h.1,Nat.mod_add_div]

private lemma thin_of {n : ℕ} (h : IsFibbinary n) : thin n := by
  unfold thin
  apply Nat.eq_of_testBit_eq
  rintro (_|i)
  · simp [Nat.testBit_zero]
  · have u := h i
    rw [Nat.testBit_and, Nat.testBit_succ (2*n) i,show 2*n/2=n by omega]
    cases a : n.testBit i <;> cases b : n.testBit (i+1) <;> simp_all

private lemma append {k p n r s z x : ℕ} (hp : 0 < p) (hn : Part k n r (r+x))
    (ht : Part p (r+x) s z) :
    Part (k+p) (n+2^k*x) s z := by
  obtain ⟨a,e,ha,fa,za⟩ := apart hn
  obtain ⟨b,v,hb,fb,zb⟩ := apart ht
  have eq : n+2^k*x = a+2^k*b + 2^(k+p)*s := by
    rw [e,add_assoc,← mul_add,v,pow_add]
    ring
  have sm : a+2^k*b < 2^(k+p) := by
    rw [pow_add]
    have := Nat.mul_le_mul_left (2^k) hb
    rw [Nat.mul_succ] at this
    omega
  have f : IsFibbinary (a+2^k*b) := by
    apply glue fa fb ha
    rcases za with t|t
    · exact Or.inl t
    have h2 : 2∣2^p := pow_dvd_pow 2 (show 1 ≤ p by omega)
    have hh := Nat.dvd_mul_right_of_dvd h2 s
    exact Or.inr (by omega)
  unfold Part
  rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt sm,
      zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  refine ⟨rfl,thin_of f,?_⟩
  rcases zb with h|h
  · rw [pow_add]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ] at h ⊢
    have d := Nat.mul_le_mul_left (2^k) (show b+1≤2^j by omega)
    rw [Nat.mul_succ] at d
    left
    nlinarith
  · exact Or.inr h

private def Gate (k n r x y : ℕ) : Prop :=
  Part k n r (r+x) ∧ Part k n r (r+y)

private instance decGate (k n r x y : ℕ) : Decidable (Gate k n r x y) := by
  unfold Gate
  infer_instance

private lemma push {k n r x y p : ℕ} (a : Gate k n r x y)
    (hp : 0 < p) (e : Gate p (r+x) r x y) :
    Gate (k+p) (n+2^k*x) r x y := ⟨append hp a.1 e.1, append hp a.1 e.2⟩

private lemma close {k n r x y : ℕ} (a : Gate k n r x y) (e : thin (r+y)) :
    IsFibbinary (n+2^k*y) := by
  obtain ⟨l,v,hl,fl,h⟩ := apart a.2
  rw [v,add_assoc,← mul_add]
  exact glue fl (iso e) hl h

private def Works (b m : ℕ) : Prop :=
  ∃ w c : ℕ, 0 < w ∧ w ≤ 2^m+b ∧ IsFibbinary ((2^m+b)*w) ∧
    0 < c ∧ c ≤ 511 ∧ IsFibbinary (w*c)

private def Cert (b L P H l q h c d r s t : ℕ) : Prop :=
  0 < L ∧ 0 < P ∧ 0 < H ∧ l%2=1 ∧ l<2^L ∧ q<2^P ∧ h<2^H ∧
  0 < c ∧ c ≤ 511 ∧
  Gate L (b*l) r (b*q) (b*h) ∧ Gate P (r+b*q) r (b*q) (b*h) ∧
  Part H (r+b*h) d (1+d) ∧
  Gate L (c*l) s (c*q) (c*h) ∧ Gate P (s+c*q) s (c*q) (c*h) ∧ thin (s+c*h) ∧
  Gate L (l+d) t q h ∧ Gate P (t+q) t q h ∧ thin (t+h)

private instance decCert (b L P H l q h c d r s t : ℕ) :
    Decidable (Cert b L P H l q h c d r s t) := by
  unfold Cert
  infer_instance

private lemma width {k p u v : ℕ} (hu : u<2^k) (hv : v<2^p) :
    u+2^k*v < 2^(k+p) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_left (2^k) hv
  rw [Nat.mul_succ] at h
  omega

private lemma twice {k : ℕ} (hk : 0 < k) (v : ℕ) : 2 ∣ 2^k*v :=
  Nat.dvd_mul_right_of_dvd (pow_dvd_pow 2 (show 1 ≤ k by omega)) v

private lemma pump {b L P H l q h c d r s t : ℕ}
    (check : Cert b L P H l q h c d r s t) (j : ℕ) :
    Works b (L+j*P+H) := by
  obtain ⟨hL,hP,hH,ho,hl,hq,hh,hc,hc',ab,bb,cb,ac,bc,cc,ad,bd,cd⟩ := check
  have mid (i : ℕ) : ∃ v : ℕ, v%2=1 ∧ v < 2^(L+i*P) ∧
      Gate (L+i*P) (b*v) r (b*q) (b*h) ∧ Gate (L+i*P) (c*v) s (c*q) (c*h) ∧
      Gate (L+i*P) (v+d) t q h := by
    induction i with
    | zero =>
      rw [zero_mul,add_zero]
      exact ⟨l,ho,hl,ab,ac,ad⟩
    | succ i ih =>
      obtain ⟨v,ov,hv,av,cv,dv⟩ := ih
      rw [Nat.succ_mul,← add_assoc]
      have even := twice (show 0<L+i*P by omega) q
      refine ⟨v+2^(L+i*P)*q,by omega,width hv hq,?_,?_,?_⟩
      · rw [mul_add,mul_left_comm b]
        exact push av hP bb
      · rw [mul_add,mul_left_comm c]
        exact push cv hP bc
      · rw [add_right_comm v _ d]
        exact push dv hP bd
  obtain ⟨v,ov,hv,av,cv,dv⟩ := mid j
  let k := L+j*P
  let w := v+2^k*h
  have odd : w%2=1 := by
    have e := twice (show 0<k by unfold k; omega) h
    unfold w
    omega
  have fit : w<2^(k+H) := width hv hh
  refine ⟨w,c,by omega,le_trans fit.le (Nat.le_add_right _ _),?_,hc,hc',?_⟩
  · have f : IsFibbinary (w+d) := by
      unfold w
      rw [add_right_comm]
      exact close dv cd
    have g : Part (k+H) (b*w) d (1+d) := by
      unfold w
      rw [mul_add,mul_left_comm b]
      exact append hH av.2 cb
    obtain ⟨a,e,ha,fa,za⟩ := apart g
    change IsFibbinary ((2^(k+H)+b)*w)
    rw [add_mul,e,show 2^(k+H)*w+(a+2^(k+H)*d)=a+2^(k+H)*(w+d) by ring]
    exact glue fa f ha (by omega)
  · unfold w
    rw [mul_comm,mul_add,mul_left_comm c]
    exact close cv cc

private abbrev DataRow := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev valid (b P i : ℕ) (u : DataRow) : Prop :=
  let L := u.1
  let H := u.2.1
  let l := u.2.2.1
  let q := u.2.2.2.1
  let h := u.2.2.2.2.1
  let c := u.2.2.2.2.2.1
  let d := u.2.2.2.2.2.2
  L+H ≤ 55 ∧ (L+H)%P=i ∧
    Cert b L P H l q h c d (b*l/2^L) (c*l/2^L) ((l+d)/2^L)

private def Span (a z : ℕ) : Prop :=
  ∀ b : ℕ, a≤b → b<z → b%4=3 → ∀ m : ℕ, 55 ≤ m → Works b m

private lemma one (b P : ℕ) (ls : Fin P → DataRow)
    (ok : 0 < P ∧ b%4=3 ∧ ∀ i : Fin P, valid b P i.val (ls i)) :
    Span b (b+4) := by
  intro u lo hi hu m hm
  obtain ⟨hp,hb,test⟩ := ok
  have same : u=b := by omega
  subst u
  let i : Fin P := ⟨m%P,Nat.mod_lt _ hp⟩
  let L := (ls i).1
  let H := (ls i).2.1
  obtain ⟨lim,eq,h⟩ := test i
  change L+H ≤ 55 at lim
  change (L+H)%P=m%P at eq
  have dv := (Nat.modEq_iff_dvd' (show L+H ≤ m by omega)).mp eq
  obtain ⟨j,hj⟩ := dv
  have e : L+j*P+H=m := by rw [mul_comm j]; omega
  rw [← e]
  exact pump h j

private lemma merge {a b z : ℕ} (x : Span a b) (y : Span b z) : Span a z := by
  intro u lo hi
  by_cases h : u < b
  · exact x u lo h
  · exact y u (by omega) hi

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block7 : Span 7 39 :=
  merge (merge (merge (one 7 2 ![(7,1,39,1,0,7,1),(6,1,19,1,0,7,1)] (by decide +kernel))
    (one 11 3 ![(10,2,283,2,2,15,6),(6,1,19,2,0,7,1),(10,1,155,1,1,15,6)] (by decide +kernel)))
    (merge (one 15 3 ![(8,1,39,1,0,15,1),(8,2,71,2,0,15,1),(10,1,159,1,0,15,1)] (by decide +kernel))
    (one 19 2 ![(8,6,83,1,4,19,1),(11,6,647,1,4,19,1)] (by decide +kernel))))
    (merge (merge (one 23 3 ![(9,3,295,4,0,7,1),(13,3,4723,4,4,7,13),(9,2,295,4,0,7,3)] (by decide +kernel))
    (one 27 6 ![(8,4,67,17,1,27,2),(8,5,67,17,1,27,1),(7,1,19,10,0,27,2),(7,2,19,10,0,27,1),(9,1,79,10,0,27,2),(9,2,79,10,0,27,1)] (by decide +kernel)))
    (merge (one 31 2 ![(11,3,671,1,0,31,1),(10,3,335,1,0,31,1)] (by decide +kernel))
    (one 35 3 ![(8,7,39,1,4,35,1),(8,2,39,1,0,35,1),(8,12,39,1,132,35,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block39 : Span 39 71 :=
  merge (merge (merge (one 39 3 ![(11,10,591,2,33,39,1),(9,10,291,4,34,39,1),(9,11,291,4,66,39,1)] (by decide +kernel))
    (one 43 2 ![(10,6,335,1,2,7,1),(10,9,335,1,18,7,1)] (by decide +kernel)))
    (merge (one 47 4 ![(10,14,551,8,580,15,1),(10,7,551,8,4,15,1),(10,4,551,8,0,15,1),(10,1,71,1,0,15,1)] (by decide +kernel))
    (one 51 3 ![(9,9,71,1,10,51,1),(8,11,147,4,40,51,1),(8,18,147,4,5160,51,1)] (by decide +kernel))))
    (merge (merge (one 55 2 ![(12,4,1343,1,0,55,1),(11,4,671,1,0,55,1)] (by decide +kernel))
    (one 59 5 ![(7,8,83,20,4,59,1),(11,5,1183,18,0,59,1),(11,6,671,10,2,59,2),(11,7,671,10,2,59,1),(7,7,83,20,4,59,2)] (by decide +kernel)))
    (merge (one 63 3 ![(14,4,4767,2,0,63,1),(15,4,9535,2,0,63,1),(14,6,4767,2,1,63,1)] (by decide +kernel))
    (one 67 2 ![(12,8,1347,1,4,67,1),(11,8,675,1,4,67,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block71 : Span 71 103 :=
  merge (merge (merge (one 71 3 ![(11,4,579,2,0,71,1),(12,4,1155,2,0,71,1),(13,4,2323,2,0,71,1)] (by decide +kernel))
    (one 75 4 ![(12,4,1107,4,0,75,1),(9,8,275,8,4,75,1),(8,6,35,2,1,75,1),(8,3,35,2,0,75,1)] (by decide +kernel)))
    (merge (one 79 2 ![(13,9,2703,1,8,79,1),(13,10,2703,1,16,79,1)] (by decide +kernel))
    (one 83 4 ![(10,18,275,4,4170,83,1),(10,15,275,4,522,83,1),(10,12,275,4,65,83,1),(11,12,551,4,65,83,1)] (by decide +kernel))))
    (merge (merge (one 87 7 ![(12,2,295,9,0,15,1),(14,1,1183,9,0,15,3),(14,2,1183,9,0,15,1),(14,3,1183,9,1,15,11),(9,2,71,18,0,15,3),(9,3,71,18,0,15,1),(12,1,295,9,0,15,3)] (by decide +kernel))
    (one 91 2 ![(10,10,339,1,18,7,1),(10,7,339,1,2,7,1)] (by decide +kernel)))
    (merge (one 95 3 ![(12,3,2331,4,4,15,54),(12,1,1175,2,0,7,13),(12,2,2331,4,0,15,13)] (by decide +kernel))
    (one 99 3 ![(10,14,291,2,168,99,1),(10,18,291,2,2692,99,1),(10,19,291,2,5380,99,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block103 : Span 103 135 :=
  merge (merge (merge (one 103 2 ![(13,5,2707,1,0,103,1),(14,5,5411,1,0,103,1)] (by decide +kernel))
    (one 107 3 ![(14,13,2319,1,82,107,1),(12,13,575,1,82,107,1),(13,13,1151,1,82,107,1)] (by decide +kernel)))
    (merge (one 111 5 ![(9,11,263,16,168,111,9),(9,7,263,16,84,111,73),(9,8,263,16,168,111,73),(12,6,519,4,42,111,73),(9,10,263,16,84,111,9)] (by decide +kernel))
    (one 115 2 ![(10,10,339,1,10,115,1),(10,11,339,1,20,115,1)] (by decide +kernel))))
    (merge (merge (one 119 3 ![(10,5,295,2,0,119,1),(12,4,595,1,0,119,1),(8,6,147,4,0,119,1)] (by decide +kernel))
    (one 123 3 ![(9,9,147,2,5,123,1),(9,13,147,2,69,123,1),(9,14,147,2,133,123,1)] (by decide +kernel)))
    (merge (one 127 2 ![(15,5,10879,1,0,127,1),(14,5,5439,1,0,127,1)] (by decide +kernel))
    (one 131 5 ![(10,5,299,9,10,131,42),(13,3,2627,10,0,131,5),(10,2,299,9,1,131,42),(10,3,299,9,1,131,21),(12,2,667,5,0,131,5)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block135 : Span 135 167 :=
  merge (merge (merge (one 135 3 ![(13,8,1155,1,2,135,1),(14,8,2323,1,2,135,1),(12,8,579,1,2,135,1)] (by decide +kernel))
    (one 139 2 ![(10,8,339,1,2,139,1),(13,8,2719,1,2,139,1)] (by decide +kernel)))
    (merge (one 143 4 ![(13,7,1103,2,1,143,1),(14,7,2215,2,1,143,1),(14,8,4383,4,2,143,1),(15,8,8783,4,2,143,1)] (by decide +kernel))
    (one 147 3 ![(17,4,18951,1,0,147,1),(18,4,37895,1,0,147,1),(22,4,607239,1,0,147,1)] (by decide +kernel))))
    (merge (merge (one 151 2 ![(11,13,679,1,72,151,1),(11,12,679,1,34,151,1)] (by decide +kernel))
    (one 155 3 ![(10,14,147,1,132,155,1),(10,9,147,1,4,155,1),(10,13,147,1,68,155,1)] (by decide +kernel)))
    (merge (one 159 5 ![(13,2,271,1,0,159,1),(14,2,543,1,0,159,1),(14,3,1039,2,0,159,1),(13,5,2127,8,0,159,1),(16,3,4175,2,0,159,1)] (by decide +kernel))
    (one 163 2 ![(11,17,679,1,1034,163,1),(11,14,679,1,132,163,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block167 : Span 167 199 :=
  merge (merge (merge (one 167 4 ![(10,18,135,2,2068,167,1),(10,23,135,2,66729,167,1),(10,20,135,2,8340,167,1),(10,17,135,2,1044,167,1)] (by decide +kernel))
    (one 171 5 ![(17,18,75899,18,35466,19,23),(21,10,1214587,18,138,19,23),(15,2,21103,20,0,7,27),(18,10,151795,18,138,19,23),(15,4,21103,20,4,7,49)] (by decide +kernel)))
    (merge (one 175 2 ![(11,11,679,1,18,7,1),(12,11,1359,1,18,7,1)] (by decide +kernel))
    (one 179 3 ![(14,22,4691,2,38181,7,1),(16,12,18771,2,37,7,1),(14,12,4691,2,37,7,1)] (by decide +kernel))))
    (merge (merge (one 183 5 ![(8,17,83,10,1193,7,1),(8,8,83,10,2,7,1),(8,24,83,10,152745,7,1),(8,10,83,10,9,7,1),(8,31,83,10,19551401,7,1)] (by decide +kernel))
    (one 187 2 ![(15,5,10867,1,2,7,13),(15,18,10867,1,19026,7,13)] (by decide +kernel)))
    (merge (one 191 3 ![(15,3,18743,4,0,7,13),(18,13,149999,4,1096,15,25),(15,2,18743,4,0,7,27)] (by decide +kernel))
    (one 195 4 ![(9,15,35,1,168,195,1),(9,20,35,1,5384,195,1),(9,21,35,1,10760,195,1),(9,14,35,1,84,195,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block199 : Span 199 231 :=
  merge (merge (merge (one 199 2 ![(16,6,21763,1,0,199,1),(15,6,10895,1,0,199,1)] (by decide +kernel))
    (one 203 3 ![(9,18,147,2,1317,203,1),(12,10,591,1,5,203,1),(9,8,147,2,1,203,1)] (by decide +kernel)))
    (merge (one 207 3 ![(12,9,2335,4,2,207,1),(17,8,37543,2,1,207,1),(14,9,9351,4,2,207,1)] (by decide +kernel))
    (one 211 2 ![(21,11,696359,1,10,211,1),(20,11,348199,1,10,211,1)] (by decide +kernel))))
    (merge (merge (one 215 4 ![(10,10,67,1,5,215,1),(13,8,2175,4,1,215,1),(10,16,67,1,325,215,1),(11,8,543,4,1,215,1)] (by decide +kernel))
    (one 219 3 ![(14,19,9375,4,2568,219,1),(15,16,4639,1,338,219,1),(14,18,9375,4,1352,219,1)] (by decide +kernel)))
    (merge (one 223 2 ![(13,9,2719,1,2,223,1),(13,6,2719,1,0,223,1)] (by decide +kernel))
    (one 227 4 ![(10,10,547,8,4,227,1),(10,15,547,8,144,227,1),(15,11,2211,1,9,227,1),(15,12,2211,1,18,227,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block231 : Span 231 263 :=
  merge (merge (merge (one 231 3 ![(9,6,147,2,0,231,1),(9,13,147,2,41,231,1),(9,8,147,2,1,231,1)] (by decide +kernel))
    (one 235 2 ![(15,9,10879,1,2,235,1),(14,9,5443,1,2,235,1)] (by decide +kernel)))
    (merge (one 239 3 ![(11,10,583,2,4,239,1),(15,10,9343,2,4,239,1),(11,6,583,2,0,239,1)] (by decide +kernel))
    (one 243 6 ![(15,9,20775,40,2,243,1),(11,14,1299,40,144,243,2),(11,9,1299,40,2,243,1),(16,5,5127,5,18,243,137),(14,8,8855,34,10,243,10),(15,8,2579,5,18,243,17)] (by decide +kernel))))
    (merge (merge (one 247 2 ![(16,6,21799,1,0,247,1),(15,6,10879,1,0,247,1)] (by decide +kernel))
    (one 251 7 ![(9,5,331,82,0,251,5),(15,7,19071,74,0,251,1),(15,8,10879,42,2,251,2),(15,9,10879,42,2,251,1),(9,9,331,82,18,251,9),(15,4,19071,74,0,251,9),(9,4,331,82,0,251,10)] (by decide +kernel)))
    (merge (one 255 4 ![(21,11,141951,1,8,255,1),(21,4,141951,1,0,255,1),(22,4,283903,1,0,255,1),(23,4,567807,1,0,255,1)] (by decide +kernel))
    (one 259 2 ![(16,12,21763,1,20,259,1),(15,12,10883,1,20,259,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block263 : Span 263 295 :=
  merge (merge (merge (one 263 3 ![(15,9,18707,4,2,263,1),(16,9,37379,4,2,263,1),(14,9,9347,4,2,263,1)] (by decide +kernel))
    (one 267 3 ![(10,11,147,1,10,267,1),(10,12,147,1,20,267,1),(10,10,147,1,4,267,1)] (by decide +kernel)))
    (merge (one 271 2 ![(16,12,21799,1,16,271,1),(17,12,43591,1,16,271,1)] (by decide +kernel))
    (one 275 3 ![(12,24,583,1,65834,275,1),(12,16,583,1,298,275,1),(12,20,583,1,4426,275,1)] (by decide +kernel))))
    (merge (merge (one 279 5 ![(10,5,67,2,2,279,18),(14,2,547,1,0,279,2),(14,3,547,1,0,279,1),(10,3,67,2,0,279,2),(10,4,67,2,0,279,1)] (by decide +kernel))
    (one 283 2 ![(15,9,10899,1,2,283,1),(14,9,5443,1,2,283,1)] (by decide +kernel)))
    (merge (one 287 3 ![(20,7,600223,4,0,287,1),(21,7,1200799,4,0,287,1),(19,7,300111,4,0,287,1)] (by decide +kernel))
    (one 291 3 ![(13,17,4675,4,522,291,1),(15,16,9379,2,261,291,1),(13,19,4675,4,2058,291,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block295 : Span 295 327 :=
  merge (merge (merge (one 295 2 ![(12,12,1363,1,18,295,1),(12,13,1363,1,32,295,1)] (by decide +kernel))
    (one 299 5 ![(11,14,131,2,69,299,1),(15,6,16879,16,34,299,161),(16,6,33763,16,34,299,161),(11,7,131,2,69,299,161),(11,8,131,2,138,299,161)] (by decide +kernel)))
    (merge (one 303 3 ![(12,9,583,1,2,303,1),(13,9,1167,1,2,303,1),(12,11,2343,4,8,303,1)] (by decide +kernel))
    (one 307 2 ![(12,18,1363,1,1098,307,1),(12,23,1363,1,35146,307,1)] (by decide +kernel))))
    (merge (merge (one 311 5 ![(12,3,135,1,0,311,1),(15,1,1087,1,0,311,5),(12,5,531,4,0,311,1),(15,3,1087,1,0,311,1),(13,6,2111,8,0,311,1)] (by decide +kernel))
    (one 315 3 ![(14,13,9379,4,32,315,1),(15,13,18751,4,32,315,1),(14,15,9379,4,130,315,1)] (by decide +kernel)))
    (merge (one 319 2 ![(17,13,43583,1,32,319,1),(17,14,43583,1,64,319,1)] (by decide +kernel))
    (one 323 3 ![(14,22,4675,2,17060,323,1),(14,20,4675,2,4264,323,1),(15,20,9347,2,4264,323,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block327 : Span 327 359 :=
  merge (merge (merge (one 327 7 ![(10,11,339,42,8,327,1),(18,4,43503,21,4,327,85),(15,8,5443,21,4,327,5),(16,8,43315,84,16,327,21),(10,15,339,42,132,327,1),(11,15,595,37,133,327,1),(11,9,595,37,133,327,85)] (by decide +kernel))
    (one 331 2 ![(17,15,43587,1,130,331,1),(12,15,1363,1,130,331,1)] (by decide +kernel)))
    (merge (one 335 4 ![(11,17,135,1,517,335,1),(11,10,135,1,4,335,1),(12,10,271,1,4,335,1),(11,16,135,1,260,335,1)] (by decide +kernel))
    (one 339 8 ![(13,3,4115,128,0,339,21),(18,7,131655,128,0,339,1),(12,6,1031,64,0,339,1),(11,8,7,1,1,339,1),(13,7,4115,128,0,339,1),(16,5,4087,16,16,339,170),(17,5,65851,128,0,339,5),(16,7,32915,128,0,339,1)] (by decide +kernel))))
    (merge (merge (one 343 2 ![(15,3,10903,1,0,7,14),(15,16,10903,1,2706,7,14)] (by decide +kernel))
    (one 347 3 ![(14,13,4687,2,37,7,1),(14,14,4687,2,165,7,3),(14,9,4687,2,5,7,3)] (by decide +kernel)))
    (merge (one 351 3 ![(22,5,600655,1,0,7,1),(29,5,76884559,1,0,7,1),(36,5,9841224271,1,0,7,1)] (by decide +kernel))
    (one 355 2 ![(16,10,21799,1,10,7,3),(19,10,174375,1,10,7,3)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block359 : Span 359 391 :=
  merge (merge (merge (one 359 3 ![(18,3,149875,4,4,7,205),(19,3,299847,4,4,15,205),(19,7,299847,4,72,15,203)] (by decide +kernel))
    (one 363 10 ![(16,24,20763,325,283274,19,6),(16,15,20763,325,554,19,6),(16,26,20763,325,1135242,19,6),(16,37,20763,325,2324976266,19,6),(16,28,20763,325,4540970,19,6),(16,39,20763,325,9299907210,19,6),(22,4,1133083,277,0,19,6),(22,15,1133083,277,553,19,6),(16,12,20763,325,69,19,6),(16,13,20763,325,138,19,6)] (by decide +kernel)))
    (merge (one 367 2 ![(17,13,43631,1,586,7,26),(17,8,43631,1,18,7,26)] (by decide +kernel))
    (one 371 3 ![(10,5,147,1,0,7,1),(10,18,147,1,1173,7,1),(17,6,37543,2,0,7,1)] (by decide +kernel))))
    (merge (merge (one 375 4 ![(15,5,4391,2,0,15,1),(12,9,1095,4,2,15,1),(12,6,1095,4,0,15,1),(15,8,4391,2,1,15,1)] (by decide +kernel))
    (one 379 2 ![(20,12,348787,1,146,7,13),(20,9,348787,1,18,7,13)] (by decide +kernel)))
    (merge (one 383 4 ![(19,1,70255,2,0,15,25),(20,1,140399,2,0,15,25),(19,11,70255,2,137,15,25),(19,8,70255,2,17,15,25)] (by decide +kernel))
    (one 387 3 ![(12,30,583,1,2785802,387,1),(12,28,583,1,696394,387,1),(12,29,583,1,1392906,387,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block391 : Span 391 423 :=
  merge (merge (merge (one 391 2 ![(13,7,2727,1,0,391,1),(18,7,87171,1,0,391,1)] (by decide +kernel))
    (one 395 4 ![(13,11,2179,4,5,395,1),(12,13,271,1,21,395,1),(12,18,271,1,674,395,1),(16,11,17427,4,5,395,1)] (by decide +kernel)))
    (merge (one 399 3 ![(15,9,9383,2,1,399,1),(16,9,18767,2,1,399,1),(13,10,4687,4,2,399,1)] (by decide +kernel))
    (one 403 2 ![(17,13,43603,1,20,403,1),(17,12,43603,1,10,403,1)] (by decide +kernel))))
    (merge (merge (one 407 3 ![(14,13,4671,2,20,407,1),(15,13,9351,2,20,407,1),(13,13,2335,2,20,407,1)] (by decide +kernel))
    (one 411 5 ![(15,5,5267,5,0,411,2),(12,4,131,1,5,411,129),(12,5,659,5,0,411,2),(12,6,659,5,0,411,1),(18,1,42099,5,0,411,33)] (by decide +kernel)))
    (merge (one 415 2 ![(19,7,174367,1,0,415,1),(20,7,348735,1,0,415,1)] (by decide +kernel))
    (one 419 5 ![(12,3,267,2,5,419,265),(12,9,267,2,325,419,266),(16,6,42231,20,2,419,17),(14,9,10563,20,2,419,2),(14,10,10563,20,2,419,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block423 : Span 423 455 :=
  merge (merge (merge (one 423 5 ![(18,2,67727,8,1,423,133),(12,4,263,2,10,423,266),(17,5,67571,16,2,423,33),(14,4,1047,2,10,423,266),(12,7,263,2,10,423,33)] (by decide +kernel))
    (one 427 2 ![(18,18,87183,1,658,427,1),(18,15,87183,1,82,427,1)] (by decide +kernel)))
    (merge (one 431 3 ![(17,10,74831,4,2,431,1),(13,9,2343,2,1,431,1),(19,10,299327,4,2,431,1)] (by decide +kernel))
    (one 435 3 ![(18,21,74823,2,5128,435,1),(20,20,150055,1,2564,435,1),(18,20,74823,2,2724,435,1)] (by decide +kernel))))
    (merge (merge (one 439 2 ![(12,10,1363,1,2,439,1),(12,7,1363,1,0,439,1)] (by decide +kernel))
    (one 443 3 ![(14,19,2335,1,1186,443,1),(14,17,2335,1,338,443,1),(14,18,2335,1,594,443,1)] (by decide +kernel)))
    (merge (one 447 7 ![(15,13,1047,4,165,447,9),(15,14,1047,4,330,447,9),(15,15,1047,4,681,447,9),(14,17,8247,64,2640,447,9),(15,10,1047,4,681,447,297),(19,7,16799,4,37,447,129),(15,12,1047,4,165,447,18)] (by decide +kernel))
    (one 451 2 ![(20,14,348835,1,42,451,1),(20,15,348835,1,84,451,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block455 : Span 455 487 :=
  merge (merge (merge (one 455 3 ![(10,11,147,1,5,455,1),(10,6,147,1,0,455,1),(12,8,2343,4,0,455,1)] (by decide +kernel))
    (one 459 3 ![(15,21,9375,2,5141,459,1),(15,22,18707,4,10282,459,1),(15,20,9375,2,2581,459,1)] (by decide +kernel)))
    (merge (one 463 2 ![(13,13,2727,1,18,463,1),(13,16,2727,1,146,463,1)] (by decide +kernel))
    (one 467 4 ![(16,12,4391,1,9,467,1),(16,9,8723,2,1,467,1),(15,15,2195,1,73,467,1),(15,12,2195,1,9,467,1)] (by decide +kernel))))
    (merge (merge (one 471 3 ![(12,12,583,1,10,471,1),(12,16,583,1,162,471,1),(14,12,2335,1,10,471,1)] (by decide +kernel))
    (one 475 2 ![(12,10,1363,1,2,475,1),(12,11,1363,1,4,475,1)] (by decide +kernel)))
    (merge (one 479 5 ![(13,7,4759,18,4,479,17),(17,4,76159,18,4,479,137),(16,6,19063,9,2,479,17),(19,4,84351,5,9,479,274),(19,5,84351,5,9,479,137)] (by decide +kernel))
    (one 483 3 ![(20,7,300291,2,0,483,1),(18,7,75043,2,0,483,1),(12,8,2343,4,0,483,1)] (by decide +kernel))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem block487 : Span 487 515 :=
  merge (merge (one 487 2 ![(19,7,174415,1,0,487,1),(14,7,5455,1,0,487,1)] (by decide +kernel))
    (merge (one 491 3 ![(16,14,9379,1,36,491,1),(16,15,18687,2,72,491,1),(17,15,37375,2,72,491,1)] (by decide +kernel))
    (one 495 4 ![(18,6,35087,2,0,495,1),(12,17,1095,4,274,495,1),(12,14,1095,4,34,495,1),(12,7,1095,4,0,495,1)] (by decide +kernel))))
    (merge (merge (one 499 2 ![(22,12,1395335,1,10,499,1),(23,12,2790675,1,10,499,1)] (by decide +kernel))
    (one 503 4 ![(12,20,2183,8,2346,503,1),(12,17,2183,8,298,503,1),(12,18,2183,8,594,503,1),(12,15,2183,8,82,503,1)] (by decide +kernel)))
    (merge (one 507 8 ![(10,14,659,164,36,507,1),(17,8,75007,146,0,507,1),(10,8,659,164,10,507,21),(10,17,659,164,340,507,1),(10,10,659,164,36,507,18),(15,6,9519,74,2,507,18),(10,12,659,164,10,507,1),(11,4,587,73,0,507,9)] (by decide +kernel))
    (one 511 2 ![(19,7,174591,1,0,511,1),(18,7,87295,1,0,511,1)] (by decide +kernel))))

private theorem covered : Span 7 515 :=
  merge (merge (merge (merge (block7)
    (block39))
    (merge (block71)
    (block103)))
    (merge (merge (block135)
    (block167))
    (merge (block199)
    (block231))))
    (merge (merge (merge (block263)
    (block295))
    (merge (block327)
    (block359)))
    (merge (merge (block391)
    (block423))
    (merge (block455)
    (block487))))

theorem solve : OMA.R_oeis_a269363_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro b m lo hi hb hm
  exact covered b lo (by omega) hb m hm

end ShiftLoop

theorem OMA.solution : OMA.R_oeis_a269363_R2_H2_R1_H2_R1_H2_R1.H1 := ShiftLoop.solve
