import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Directed first moments at odd prime powers

The p children of every residue class modulo p^k have counts congruent
modulo p^(d-k). We show that the populations modulo p are divisible by p^d.
The increment of the centered representative 2*(x mod p^k)-p^k
is p^k*(2*j+1-p) on child j. Its contribution to the directed first
moment is zero modulo p^(2*d), since the neighboring populations differ
by a multiple of p^d and the centered digits sum to zero. At level one
the wraparound term is twice p times the two endpoint populations.
Reflection in 1 on the full power shows this term vanishes.
-/
namespace PowerMoment
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]


private lemma reflected {p l : ℕ} (pp : p.Prime) (hp : 2<p)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (d : p ∣ N) (d2 : p^(l+1) ∣ N) :
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^(l+1)))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∑ z ∈ P 1, (g z.1 - g z.2)) = ((P 1).card : ZMod (p^(l+1))) := by
  let : Fact p.Prime := ⟨pp⟩
  intro f g P
  have dp : p ∣ p^(l+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  let a := ZMod.castHom dp (ZMod p)
  let A := univ.filter fun y => a y = 1
  let h := fun z : ZMod N × ZMod N => g z.1 - g z.2
  have link (z) : a (h z) = f z.1 - f z.2 := by
    change a (g z.1 - g z.2) = _
    rw [map_sub,← RingHom.comp_apply,← RingHom.comp_apply,ZMod.castHom_comp]
  have mem (z) (hz : z ∈ P 1) : h z ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(link z).trans (mem_filter.mp hz).2⟩
  have freqA (y) (hy : y ∈ A) :
      ((P 1).filter (fun z => h z=y)).card = freq g S 1 := by
    have one : a y = 1 := (mem_filter.mp hy).2
    have unit : IsUnit y := by
      have eq : (y.val:ZMod p)=1 := by rw [← map_natCast a,ZMod.natCast_zmod_val,one]
      have cp := (ZMod.isUnit_iff_coprime y.val p).mp (by rw [eq]; exact isUnit_one)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime y.val (p^(l+1))).mpr (cp.pow_right (l+1))
    rw [← equal d2 us y unit]
    unfold freq
    change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
    congr 1
    ext z
    simp only [P,mem_filter,map_sub,← link]
    change ((_ ∧ a (h z)=1) ∧ h z=y) ↔ _ ∧ h z=y
    grind
  have inv : ∑ y ∈ A, (2-y) = ∑ y ∈ A, y := by
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intros; abel
    · intros; abel
    · intros; rfl
  have mean : ∑ y ∈ A, y = (A.card : ZMod (p^(l+1))) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at inv
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr hp.ne
    have u := (ZMod.isUnit_iff_coprime 2 (p^(l+1))).mpr (cp.pow_right (l+1))
    apply u.mul_right_inj.mp
    push_cast
    linear_combination -inv
  have count : (P 1).card = A.card * freq g S 1 := by
    rw [card_eq_sum_card_fiberwise mem,← smul_eq_mul,← sum_const]
    exact sum_congr rfl freqA
  change ∑ z ∈ P 1, h z = _
  rw [← sum_fiberwise_of_maps_to mem h,count,Nat.cast_mul,mul_comm,← mean,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← freqA y hy,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => (mem_filter.mp hz).2



variable {p d : ℕ} [NeZero p]

private def levels (S : Finset (ZMod N)) (p d : ℕ) :=
  ∀ k : ℕ, k<d → ∀ i j : ℕ, i<p^(k+1) → j<p^(k+1) → i%p^k=j%p^k →
    (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
    (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)

private lemma center_sum (p : ℕ) (hp : 0<p) (m : ℕ) :
    (∑ j ∈ range p, (2*(j:ZMod m)+1-p))=0 := by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum]
  have e := congrArg (fun x : ℕ => (x:ZMod m)) (sum_range_id_mul_two p)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp,Nat.cast_one] at e
  linear_combination e

omit [NeZero p] in
private lemma transfer {k u v : ℕ}
    (h : u%p^(d-k)=v%p^(d-k)) (z : ZMod (p^(2*d))) (hz : (p:ZMod (p^(2*d)))^d*z=0) :
    (u:ZMod (p^(2*d)))*p^k*z = v*p^k*z := by
  have E : (p:ZMod (p^(2*d)))^(d-k)*p^k*z=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ d-k+k)
    rw [← pow_add,ha,pow_add,mul_right_comm,hz,zero_mul]
  have red (w : ℕ) : (w:ZMod (p^(2*d)))*p^k*z = (↑(w%p^(d-k)):ZMod (p^(2*d)))*p^k*z := by
    have e := congrArg (fun n : ℕ => (n:ZMod (p^(2*d)))) (Nat.mod_add_div w (p^(d-k)))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at e
    linear_combination - (p:ZMod (p^(2*d)))^k*z*e + (↑(w/p^(d-k)):ZMod (p^(2*d)))*E
  rw [red u,h,red v]

private def step (p d k : ℕ) (x : ZMod N) : ZMod (p^(2*d)) :=
  2*↑(x.val%p^k) - (p:ZMod (p^(2*d)))^k

omit [NeZero N] in
private lemma digit (hv : levels S p d) (W : ZMod p → ZMod (p^(2*d)))
    (hw : ∀ i, (p:ZMod (p^(2*d)))^d*W i=0)
    (k : ℕ) (lo : 0<k) :
    (∑ x ∈ S, step p d (k+1) x * W ↑x.val) =
      ∑ x ∈ S, step p d k x * W ↑x.val := by
  have hp := NeZero.pos p
  let m := p^k
  let r (x : ZMod N) := x.val % p^(k+1)
  let F (x : ZMod N) := (r x % m,r x / m)
  have size (i j : ℕ) (a : i < m) (b : j<p) : i+m*j < p^(k+1) := by
    have z := Nat.mul_le_mul_left m b
    change m*(j+1) ≤ m*p at z
    rw [Nat.mul_add,mul_one] at z
    rw [pow_succ]
    change i+m*j < m*p
    omega
  have modm (x : ZMod N) : r x%m=x.val%m := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))
  have mem : ∀ x∈S, F x∈range m ×ˢ range p := by
    intro x _
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)),mem_range.mpr ?_⟩
    change r x/m < p
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _),mul_comm]
    simpa only [m,r,pow_succ] using Nat.mod_lt x.val (pow_pos hp (k+1))
  rw [← sub_eq_zero,← sum_sub_distrib,← sum_fiberwise_of_maps_to mem,sum_product]
  refine sum_eq_zero fun i h => ?_
  have hi' := mem_range.mp h
  let U (j) := (S.filter fun x => r x=i+m*j).card
  have s (j : ℕ) (hj : j∈range p) :
      ∑ x ∈ S with F x=(i,j),
          (step p d (k+1) x * W ↑x.val - step p d k x * W ↑x.val) =
        (U 0:ZMod (p^(2*d)))*p^k*W ↑i*(2*j+1-p) := by
    have e : (S.filter fun x => F x=(i,j))=(S.filter fun x => r x=i+m*j) := by
      ext x
      simp only [mem_filter,F,Prod.mk.injEq]
      have h := Nat.mod_add_div (r x) m
      refine and_congr_right fun _ => ⟨fun ⟨a,b⟩ => by rw [← a,← b,h],fun a => ?_⟩
      rw [a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',
        Nat.add_mul_div_left _ _ (pow_pos hp _),Nat.div_eq_of_lt hi',zero_add]
      exact ⟨rfl,rfl⟩
    have val (x : ZMod N) (he : r x=i+m*j) :
        step p d (k+1) x * W ↑x.val - step p d k x * W ↑x.val =
        (p:ZMod (p^(2*d)))^k*W ↑i*(2*j+1-p) := by
      have ex : x.val % m=i := by
        rw [← modm,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi']
      have co : (x.val:ZMod p)=i := by
        rw [← ex, ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_mod_of_dvd _ (show p∣m from dvd_pow_self p (by omega))).symm
      simp only [step,co,show x.val%p^(k+1)=i+p^k*j from he,show x.val%p^k=i from ex,
        Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      ring
    have con : U j%p^(d-k)=U 0%p^(d-k) := by
      by_cases hi : k<d
      · exact hv k hi _ _ (size i j hi' (mem_range.mp hj))
          (size i 0 hi' hp) (by change _ % m=_ % m; simp)
      · simp [Nat.sub_eq_zero_of_le (not_lt.mp hi),Nat.mod_one]
    rw [e,sum_congr rfl (fun x hx => val x (mem_filter.mp hx).2),
      sum_const,nsmul_eq_mul]
    change (U j:ZMod (p^(2*d)))*_ = _
    rw [← transfer con _ (hw ↑i)]
    ring
  rw [sum_congr rfl s,← mul_sum,center_sum p hp,mul_zero]
private def w (S : Finset (ZMod N)) (i : ZMod p) :=
  (S.filter fun x => (x.val:ZMod p)=i).card

private def pairs (S : Finset (ZMod N)) (p : ℕ) [NeZero p] :=
  (S ×ˢ S).filter fun z => (z.1.val:ZMod p)-z.2.val=1

omit [NeZero N] in
private lemma form (i : ZMod p) :
    w S i=(S.filter fun x => x.val%p=i.val).card := by
  unfold w
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => ⟨fun e => by rw [← e,ZMod.val_natCast],fun e => ?_⟩
  rw [← ZMod.natCast_mod x.val p,e,ZMod.natCast_zmod_val]

omit [NeZero N] in
private lemma equal_w (hv : levels S p d) (hd : 0<d) (i j : ZMod p) :
    w S i % p^d=w S j % p^d := by
  rw [form,form]
  simpa only [zero_add,pow_one,Nat.sub_zero] using
    hv 0 hd i.val j.val (by simpa using ZMod.val_lt i) (by simpa using ZMod.val_lt j) (by simp [Nat.mod_one])

omit [NeZero N] in
private lemma directed (S : Finset (ZMod N)) (p d : ℕ) [NeZero p]
    (V : ZMod N → ZMod (p^(2*d))) :
    ∑ z ∈ pairs S p, (V z.1-V z.2) =
      ∑ x ∈ S, V x*((w S ((x.val:ZMod p)-1):ZMod (p^(2*d)))-w S ((x.val:ZMod p)+1)) := by
  rw [pairs,sum_filter,sum_product]
  have e (x y : ZMod N) :
      (if (x.val:ZMod p)-y.val=1 then V x-V y else 0)=
      (if (y.val:ZMod p)=x.val-1 then V x else 0) -
      (if (x.val:ZMod p)=y.val+1 then V y else 0) := by
    have e1 : (y.val:ZMod p)=x.val-1 ↔ (x.val:ZMod p)-y.val=1 := by
      constructor <;> intro i <;> linear_combination -i
    have e2 : (x.val:ZMod p)=y.val+1 ↔ (x.val:ZMod p)-y.val=1 := by
      constructor <;> intro i <;> linear_combination i
    simp only [e1,e2]
    split <;> simp
  simp_rw [e,sum_sub_distrib]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold w
  ring

omit [NeZero N] in
private lemma replace_moment (hv : levels S p d) (hd : 0<d) :
    (∑ z ∈ pairs S p, (step p d (2*d) z.1-step p d (2*d) z.2)) =
    ∑ z ∈ pairs S p, (step p d 1 z.1-step p d 1 z.2) := by
  let W (i : ZMod p) := (w S (i-1):ZMod (p^(2*d)))-w S (i+1)
  have hw (i : ZMod p) : (p:ZMod (p^(2*d)))^d * W i=0 := by
    have e : w S (i-1) ≡ w S (i+1) [MOD p^d] := equal_w hv hd _ _
    have c := e.mul_left' (p^d)
    rw [← pow_add,← two_mul,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_pow] at c
    unfold W
    rw [mul_sub,c,sub_self]
  rw [directed,directed]
  have ind (j : ℕ) (hj : 0<j) :
      (∑ x ∈ S, step p d j x * W ↑x.val) = ∑ x ∈ S, step p d 1 x * W ↑x.val := by
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k; rfl
      · exact (digit hv W hw k (by omega)).trans (ih (by omega))
  exact ind (2*d) (by omega)
-- Adapted from the first-power MomentWrap argument of Codex 4e1cd5b1.
private lemma val_sub_pred_val {p : ℕ} [NeZero p] (hp : p.Prime) (i : ZMod p) :
    (i.val : ZMod (p ^ (2*d))) - ((i - 1).val : ZMod (p ^ (2*d))) =
      if i = 0 then 1 - (p : ZMod (p ^ (2*d))) else 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, ZMod.val_zero, Nat.cast_zero, zero_sub, zero_sub]
    have hneg1 : (-1 : ZMod p).val = p - 1 := by
      have h1 : ((-1 : ZMod p) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hp1, Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hneg1, Nat.cast_sub hp1, Nat.cast_one]
    ring
  · rw [if_neg hi]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).mp h)
    have hlt : i.val < p := i.val_lt
    have hpred : (i - 1).val = i.val - 1 := by
      have h1 : i - 1 = ((i.val - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, Nat.cast_sub hpos, Nat.cast_one]
    ring

omit [NeZero N] in
private lemma wrap (S : Finset (ZMod N)) (hp : p.Prime) (d : ℕ) :
    (∑ z ∈ pairs S p, (step p d 1 z.1-step p d 1 z.2)) =
      2*((pairs S p).card:ZMod (p^(2*d))) -
      2*p*↑(w S (0:ZMod p)*w S (-1:ZMod p)) := by
  have point (z) (hz : z ∈ pairs S p) :
      step p d 1 z.1-step p d 1 z.2 =
        2-(if (z.1.val:ZMod p)=0 then (2:ZMod (p^(2*d)))*p else 0) := by
    have e : (z.2.val:ZMod p)=z.1.val-1 := by
      have h : (z.1.val:ZMod p)-z.2.val=1 := (mem_filter.mp hz).2
      linear_combination -h
    have h := val_sub_pred_val (d:=d) hp (z.1.val:ZMod p)
    rw [← e,ZMod.val_natCast,ZMod.val_natCast] at h
    simp only [step,pow_one]
    split_ifs at * <;> linear_combination 2*h
  have shape : ((pairs S p).filter fun z => (z.1.val:ZMod p)=0) =
      (S.filter fun x => (x.val:ZMod p)=0) ×ˢ (S.filter fun x => (x.val:ZMod p)= -1) := by
    ext z
    simp only [pairs,mem_filter,mem_product]
    have h : (z.1.val:ZMod p)=0 → ((z.1.val:ZMod p)-z.2.val=1 ↔ (z.2.val:ZMod p)= -1) := by
      intro h;rw [h,zero_sub,neg_eq_iff_eq_neg]
    grind
  rw [sum_congr rfl point,sum_sub_distrib,← sum_filter,shape,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_product]
  unfold w
  ring

private lemma high (S : Finset (ZMod N)) (hp : p.Prime) (op : 2<p) (hd : 0<d)
    (div : p^(2*d)∣N) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (∑ z ∈ pairs S p, (step p d (2*d) z.1-step p d (2*d) z.2)) =
    2*((pairs S p).card:ZMod (p^(2*d))) := by
  have dp := (dvd_pow_self p (by omega : 2*d≠0)).trans div
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom div (ZMod (p^(2*d)))
  have v : ∑ z ∈ pairs S p, (g z.1-g z.2) = ((pairs S p).card:ZMod (p^(2*d))) := by
    have h : pairs S p = (S ×ˢ S).filter fun z => f z.1-f z.2=1 := by
      have e (x : ZMod N) : (x.val:ZMod p)=f x := by rw [← map_natCast f,ZMod.natCast_zmod_val]
      simp only [pairs,e]
    rw [h]
    generalize hg : 2*d=m at div g ⊢
    cases m with
    | zero => omega
    | succ l => exact reflected hp op us dp div
  rw [← v,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e (x : ZMod N) : (x.val:ZMod (p^(2*d)))=g x := by rw [← map_natCast g,ZMod.natCast_zmod_val]
  simp only [step,ZMod.natCast_mod,e]
  ring
omit [NeZero p] in
private lemma either_dvd (hp : p.Prime) (x y : ℕ) (e : p^(2*d)∣p*(x*y)) :
    p^d∣x ∨ p^d∣y := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hp.ne_zero (mul_ne_zero hx hy))).mp e
  rw [Nat.factorization_mul hp.ne_zero (mul_ne_zero hx hy),Nat.factorization_mul hx hy,
    Finsupp.add_apply,Finsupp.add_apply,Nat.Prime.factorization_self hp] at h
  rw [hp.pow_dvd_iff_le_factorization hx,hp.pow_dvd_iff_le_factorization hy]
  omega

theorem solve :
    ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → 0<d → p^(2*d)∣N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ k : ℕ, k<d → ∀ i j : ℕ, i<p^(k+1) → j<p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)) →
    ∀ i : ℕ, p^d ∣ (S.filter fun x => x.val%p=i).card := by
  intro N p d _ _ hp op hd div S us hv i
  have equ := replace_moment (show levels S p d from hv) hd
  rw [high S hp op hd div us,wrap S hp d] at equ
  have h : p^(2*d) ∣ p*(w S (0:ZMod p)*w S (-1:ZMod p)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr op.ne
    apply ((ZMod.isUnit_iff_coprime 2 (p^(2*d))).mpr (cp.pow_right _)).mul_right_inj.mp
    rw [mul_zero,Nat.cast_ofNat,Nat.cast_mul]
    linear_combination equ
  obtain ⟨j,hj⟩ : ∃ j : ZMod p, p^d ∣ w S j := by
    rcases either_dvd hp _ _ h with r|r
    · exact ⟨0,r⟩
    · exact ⟨-1,r⟩
  by_cases hi : i<p
  · have eq : w S j ≡ w S (i:ZMod p) [MOD p^d] := equal_w hv hd _ _
    have z := (eq.dvd_iff dvd_rfl).mp hj
    rwa [form,ZMod.val_natCast,Nat.mod_eq_of_lt hi] at z
  · have e : (S.filter fun x => x.val%p=i)=∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun q => hi (q.2 ▸ Nat.mod_lt x.val hp.pos)
    simp [e]
end PowerMoment

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := PowerMoment.solve
