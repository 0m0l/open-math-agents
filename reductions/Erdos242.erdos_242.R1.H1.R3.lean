import OMAReductions.R_Erdos242_erdos_242_R1
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two prescribed endpoints for strict Erdos--Straus decompositions.
At common offset s the smallest denominator X and the largest p*N
are each decided by the same predicate on divisors of X^2 or N^2.
At 3 and 7 this gives four unconditional, exact prime-factor tests.
For surviving primes, a witness at some 7 < s < p is equivalent to a
solution. The two residual arithmetic problems are separated according
to the eligible prime factors of the cyclotomic value p^2-p+1.
No assertion that either remaining covering problem is solved.
In the eligible case two unequal divisor residues with the same cube
already suffice; the remaining hypothesis assumes cubing is injective
on the divisor residues at every eligible offset.

The elementary binary divisor identity is classical (Huang--Vaughan,
Mean value theorems for binary Egyptian fractions). No claim of priority
for that identity or for resolution of the general conjecture.
-/
namespace OMA.R_Erdos242_erdos_242_R1_H1_R3

private theorem eq_iff_residual {n x q y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (h4 : 4 * x = n + q) :
    ((4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔ q * y * z = n * x * (y + z) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  calc
    _ ↔ 4 * (x : ℚ) * y * z = n * (x * y + x * z + y * z : ℚ) := by
      field_simp [hn', hx', hy', hz']; ring_nf
    _ ↔ 4 * x * y * z = n * (x * y + x * z + y * z) := by norm_cast
    _ ↔ n * y * z + q * y * z = n * y * z + n * x * (y + z) := by rw [h4]; ring_nf
    _ ↔ _ := Nat.add_left_cancel_iff

theorem fromBlocks {n x q a b c h : ℕ} (hx : 0 < x) (hq : 0 < q) (hqn : q < n)
    (h4 : 4 * x = n + q) (ha : 0 < a) (hab : a < b)
    (hprod : n * x = a * b * c) (hsum : a + b = q * h) :
    (0 < x ∧ x < (a * c * h) ∧ (a * c * h) < (b * c * h) ∧ (4/n : ℚ) = 1/(x : ℕ) + 1/((a * c * h) : ℕ) + 1/((b * c * h) : ℕ)) := by
  have hn : 0 < n := lt_trans hq hqn
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := by
    by_contra! h
    have : c = 0 := by omega
    simp [this, hn.ne', hx.ne'] at hprod
  have hh : 0 < h := by
    by_contra! he
    have : h = 0 := by omega
    simp [this, ha.ne'] at hsum
  have hlt : x < a * c * h := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    calc
      q * x < n * x := Nat.mul_lt_mul_of_pos_right hqn hx
      _ = a * b * c := hprod
      _ < a * b * c + a * a * c := Nat.lt_add_of_pos_right (by positivity)
      _ = (a + b) * (a * c) := by ring
      _ = q * (a * c * h) := by rw [hsum]; ring
  refine ⟨hx, hlt, Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hc) hh, ?_⟩
  apply (eq_iff_residual hn hx (by positivity) (by positivity) h4).2
  calc
    _ = (q * h) * (a * b * c * c * h) := by ring
    _ = n * x * (a * c * h + b * c * h) := by rw [← hsum, hprod]; ring

theorem fixedFirstIff {n x q : ℕ} (hx : 0 < x) (hq : 0 < q) (hqn : q < n)
    (h4 : 4 * x = n + q) (hcop : q.Coprime (n * x)) :
    (∃ y z, (0 < x ∧ x < y ∧ y < z ∧ (4/n : ℚ) = 1/(x : ℕ) + 1/(y : ℕ) + 1/(z : ℕ))) ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a * b ∣ n * x ∧ q ∣ a + b := by
  constructor
  · rintro ⟨y, z, _, hxy, hyz, heq⟩
    have hy := lt_trans hx hxy
    have hz := lt_trans hy hyz
    have he := (eq_iff_residual (lt_trans hq hqn) hx hy hz h4).1 heq
    obtain ⟨g, a, b, hg, hc, hya, hzb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
    rw [hya, hzb] at hyz he
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hya
      omega
    have hh : (q * g * (a * b)) * g = (n * x * (a + b)) * g := by
      calc
        _ = q * (a * g) * (b * g) := by ring
        _ = n * x * (a * g + b * g) := he
        _ = _ := by ring
    have hh' := Nat.eq_of_mul_eq_mul_right hg hh
    have hco : (a * b).Coprime (a + b) :=
      (Nat.coprime_self_add_right.mpr hc).mul_left (Nat.coprime_add_self_right.mpr hc.symm)
    refine ⟨a, b, ha, Nat.lt_of_mul_lt_mul_right hyz, hco.dvd_of_dvd_mul_right ?_,
      hcop.dvd_of_dvd_mul_left ?_⟩
    · exact ⟨q * g, hh'.symm.trans (Nat.mul_comm _ _)⟩
    · exact ⟨g * (a * b), hh'.symm.trans (Nat.mul_assoc _ _ _)⟩
  · rintro ⟨a, b, ha, hab, ⟨c, hc⟩, ⟨h, hh⟩⟩
    exact ⟨_, _, fromBlocks hx hq hqn h4 ha hab hc hh⟩

theorem equationIff {p x y z : ℕ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z) ↔ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  calc
    _ ↔ 4 * (x : ℚ) * y * z = p * (x * y + x * z + y * z : ℚ) := by
      field_simp [hp', hx', hy', hz']; ring_nf
    _ ↔ _ := by norm_cast

theorem firstWindow {p x y z : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hw : (0 < x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/(x : ℕ) + 1/(y : ℕ) + 1/(z : ℕ))) :
    p < 4 * x ∧ 2 * x < p := by
  obtain ⟨hx, hxy, hyz, hw⟩ := hw
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have he := (equationIff hp.pos hx hy hz).mp hw
  have hlo : p < 4 * x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y * z)
    nlinarith only [he, show 0 < p * (x * y + x * z) by positivity]
  refine ⟨hlo, ?_⟩
  by_contra! hlarge
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h2 : p < 2 * x := by omega
  have hyp : y < p := by
    by_contra! h
    have hz' : p ≤ z := by omega
    nlinarith only [he, Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos hy hz),
      Nat.mul_le_mul_right (x * z) h, Nat.mul_le_mul_right (x * y) hz']
  have hpx := Nat.not_dvd_of_pos_of_lt hx (hxy.trans hyp)
  have hpy := Nat.not_dvd_of_pos_of_lt hy hyp
  have hp4 : ¬ p ∣ 4 := fun hd ↦ by
    rcases hp.dvd_mul.mp (show p ∣ 2 * 2 from hd) with h | h <;>
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) h
  have hprod : p ∣ 4 * x * y * z := ⟨_, he⟩
  have hzdiv : p ∣ z := (hp.dvd_mul.mp hprod).resolve_left fun h ↦
    (hp.dvd_mul.mp h).elim (fun h' ↦ (hp.dvd_mul.mp h').elim hp4 hpx) hpy
  obtain ⟨k, rfl⟩ := hzdiv
  have hk := Nat.pos_of_mul_pos_left hz
  let m := 4 * k - 1
  have hm : m + 1 = 4 * k := by dsimp [m]; omega
  have hc : 4 * k * (x * y) = x * y + x * (p * k) + y * (p * k) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← he]; ring)
  have hmxy : m * (x * y) = p * k * (x + y) := by
    rw [← hm] at hc
    nlinarith only [hc]
  have hpm : p ∣ m := by
    have h : p ∣ m * (x * y) := ⟨k * (x + y), hmxy.trans (Nat.mul_assoc ..)⟩
    exact (hp.dvd_mul.mp h).resolve_right (fun h' ↦ (hp.dvd_mul.mp h').elim hpx hpy)
  have hmpos : 0 < m := by omega
  have hbound := Nat.le_of_dvd hmpos hpm
  have hdiff : (p + 1) * (x + y) < 4 * (x * y) := by
    nlinarith only [Nat.mul_le_mul_right y (show p + 1 ≤ 2 * x by omega),
      Nat.mul_lt_mul_of_pos_right (show p + 1 < 2 * y by omega) hx]
  have hscale : 4 * (p * k) ≤ m * (p + 1) := by
    nlinarith only [congrArg (fun v : ℕ ↦ v * p) hm, hbound]
  nlinarith only [Nat.mul_lt_mul_of_pos_left hdiff hmpos, Nat.mul_le_mul_right (x + y) hscale,
    hmxy]

private theorem lastEq {p q M u v : ℕ} (hp : 0 < p) (hM : 4*M = q*p+1)
    (hu : 0 < u) (hv : 0 < v) :
    ((4 / p : ℚ) = 1/u + 1/v + 1/(p*M : ℕ)) ↔ q*u*v = M*(u+v) := by
  rw [equationIff hp hu hv (Nat.mul_pos hp (by omega))]
  have key : 4*u*v*(p*M) = p*(u*v + p*(q*u*v)) := by
    calc
      _ = p*((4*M)*(u*v)) := by ring
      _ = _ := by rw [hM]; ring
  rw [key, show u*v + u*(p*M) + v*(p*M) = u*v + p*(M*(u+v)) by ring,
    Nat.mul_right_inj hp.ne', Nat.add_left_cancel_iff, Nat.mul_right_inj hp.ne']

private theorem blocksOfTwo {q M u v : ℕ} (hc : Nat.Coprime q M) (hu : 0 < u) (hv : u < v)
    (he : q*u*v = M*(u+v)) : (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ M ∧ q ∣ i+j) := by
  obtain ⟨g, a, b, hg, hcop, hua, hvb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu)
  rw [hua, hvb] at hv he
  have hh : q*g*(a*b) = M*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = q*(a*g)*(b*g) := by ring
      _ = _ := he
      _ = _ := by ring
  have co : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_right.mpr hcop).mul_left (Nat.coprime_add_self_right.mpr hcop.symm)
  exact ⟨a, b, Nat.pos_of_mul_pos_right (hua ▸ hu), Nat.lt_of_mul_lt_mul_right hv,
    co.dvd_of_dvd_mul_right ⟨q*g, hh.symm.trans (Nat.mul_comm _ _)⟩,
    hc.dvd_of_dvd_mul_left ⟨g*(a*b), hh.symm.trans (Nat.mul_assoc ..)⟩⟩

theorem lastBlocksIff {p q M : ℕ} (hp : 1 < p) (hM : 4*M = q*p+1) :
    (∃ u v, (0 < u ∧ u < v ∧ v < (p*M) ∧ (4/p : ℚ) = 1/(u : ℕ) + 1/(v : ℕ) + 1/((p*M) : ℕ))) ↔ (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ M ∧ q ∣ i+j) := by
  have hMpos : 0 < M := by omega
  have hc4 : q.Coprime (4*M) := by rw [hM, Nat.coprime_mul_left_add_right]; simp
  have hc := hc4.coprime_dvd_right (Nat.dvd_mul_left M 4)
  constructor
  · rintro ⟨u, v, hu, huv, _, he⟩
    exact blocksOfTwo hc hu huv ((lastEq (by omega) hM hu (hu.trans huv)).mp he)
  · rintro ⟨a, b, ha, hab, ⟨c, hh⟩, ⟨h, hh'⟩⟩
    have hc' := Nat.pos_of_mul_pos_left (hh ▸ hMpos)
    have hpos := Nat.pos_of_mul_pos_left (show 0 < q*h by omega)
    have hb := ha.trans hab
    have hbM : b ≤ M := Nat.le_of_dvd hMpos ((Nat.dvd_mul_left b a).trans ⟨c, hh⟩)
    have hhp : h < p := by apply Nat.lt_of_mul_lt_mul_left (a := q); omega
    have hv : b*c*h < p*M := calc
      _ < b*c*p := Nat.mul_lt_mul_of_pos_left hhp (Nat.mul_pos hb hc')
      _ ≤ a*(b*c)*p := Nat.mul_le_mul_right p (Nat.le_mul_of_pos_left (b*c) ha)
      _ = _ := by rw [hh]; ring
    refine ⟨a*c*h, b*c*h, by positivity, Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hab hc') hpos, hv, (lastEq (by omega) hM
      (by positivity) (by positivity)).mpr ?_⟩
    calc
      _ = (q*h)*(a*b*c*c*h) := by ring
      _ = _ := by rw [← hh', hh]; ring

theorem reducedIff {p s X : ℕ} (hx : 0 < X) (co : s.Coprime X) :
    (∃ i j : ℕ, i ∣ X ∧ j ∣ X ∧ s ∣ p*j+i) ↔
    ∃ a b, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a*b ∣ X ∧ s ∣ p*b+a := by
  constructor
  · rintro ⟨A,B,da,db,sum⟩
    have a0 := Nat.pos_of_dvd_of_pos da hx
    have b0 := Nat.pos_of_dvd_of_pos db hx
    obtain ⟨g,a,b,hg,ab,ea,eb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left B a0)
    have ad := (show a ∣ A from ⟨g,ea⟩).trans da
    have bd := (show b ∣ B from ⟨g,eb⟩).trans db
    have gd := (show g ∣ A from ⟨a,ea.trans (mul_comm _ _)⟩).trans da
    have cancel := (co.of_dvd_right gd).dvd_of_dvd_mul_right (show s ∣ (p*b+a)*g by
      rwa [show (p*b+a)*g=p*B+A by rw [ea,eb]; ring])
    exact ⟨a,b,Nat.pos_of_dvd_of_pos ad hx,Nat.pos_of_dvd_of_pos bd hx,ab,
      ab.mul_dvd_of_dvd_of_dvd ad bd,cancel⟩
  · rintro ⟨a,b,_,_,_,d,sd⟩
    exact ⟨a,b,(Nat.dvd_mul_right a b).trans d,(Nat.dvd_mul_left b a).trans d,sd⟩

theorem sortPair {w a b : ℕ} (hw : 2 < w) (ca : a.Coprime w)
    (ha : 0 < a) (hb : 0 < b) (hit : w ∣ a+b) : (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j = (a*b) ∧ w ∣ i+j) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact ⟨a,b,ha,lt,rfl,hit⟩
  · have d : w ∣ 2 := ca.symm.dvd_of_dvd_mul_left
      (show w ∣ a*2 by simpa only [mul_two] using hit)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · exact ⟨b,a,hb,gt,mul_comm ..,add_comm a b ▸ hit⟩

theorem sortedBlocks {w n a b : ℕ} (hw : 2<w) (hn : 0<n) (co : n.Coprime w)
    (dvd : a*b ∣ n) (hit : w ∣ a+b) : (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ n ∧ w ∣ i+j) := by
  have da := (Nat.dvd_mul_right a b).trans dvd
  have db := (Nat.dvd_mul_left b a).trans dvd
  obtain ⟨x,y,hx,lt,xy,h⟩ := sortPair hw (co.of_dvd_left da) (Nat.pos_of_dvd_of_pos da hn)
    (Nat.pos_of_dvd_of_pos db hn) hit
  exact ⟨x,y,hx,lt,xy ▸ dvd,h⟩

theorem firstUnit {p s x : ℕ} (hp : p.Prime) (hs : 0 < s) (sp : s < p) (eq : 4*x=p+s) :
    s.Coprime (p*x) := by
  have cp := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs sp)).symm
  have cx : s.Coprime (4*x) := by rwa [eq,Nat.coprime_add_self_right]
  exact cp.mul_right (cx.of_dvd_right (Nat.dvd_mul_left x 4))

theorem lastUnit {p s N : ℕ} (eq : 4*N=p*s+1) : s.Coprime N :=
  (show s.Coprime (4*N) by rw [eq,mul_comm p s,Nat.coprime_mul_left_add_right]; simp).of_dvd_right
    (Nat.dvd_mul_left N 4)

theorem blocksTouch {s M : ℕ} (hs : 2 < s) (hm : 0 < M) (co : s.Coprime M) :
    (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ M ∧ s ∣ i+j) ↔ (∃ i j : ℕ, i ∣ M ∧ j ∣ M ∧ s ∣ 1*j+i) := by
  constructor
  · rintro ⟨a,b,_,_,dv,sm⟩
    exact ⟨a,b,(Nat.dvd_mul_right a b).trans dv,(Nat.dvd_mul_left b a).trans dv,
      by simpa only [one_mul,add_comm b a] using sm⟩
  · exact blocksOfReduced
where
  blocksOfReduced (h : (∃ i j : ℕ, i ∣ M ∧ j ∣ M ∧ s ∣ 1*j+i)) : (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ M ∧ s ∣ i+j) := by
    obtain ⟨a,b,_,_,_,dv,sm⟩ := (reducedIff hm co).mp h
    exact sortedBlocks hs hm co.symm dv (by simpa only [one_mul,add_comm b a] using sm)

theorem splitFirst {p s x : ℕ} (hp : p.Prime) (hs : 2 < s) (sp : s < p) (eq : 4*x=p+s) :
    (∃ y z, (0 < x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/(x : ℕ) + 1/(y : ℕ) + 1/(z : ℕ))) ↔ (∃ i j : ℕ, 0 < i ∧ i < j ∧ i*j ∣ x ∧ s ∣ i+j) ∨ (∃ i j : ℕ, i ∣ x ∧ j ∣ x ∧ s ∣ p*j+i) := by
  have hx : 0 < x := by omega
  have co := firstUnit hp (by omega) sp eq
  have cx := co.of_dvd_right (Nat.dvd_mul_left x p)
  rw [fixedFirstIff hx (by omega) sp eq co]
  constructor
  · rintro ⟨a,b,ha,lt,dv,sm⟩
    by_cases test : p ∣ a*b
    · rcases hp.dvd_mul.mp test with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · have de : p*(k*b) ∣ p*x := by rwa [← mul_assoc]
        have dx := (Nat.mul_dvd_mul_iff_left hp.pos).mp de
        exact .inr ⟨b,k,(Nat.dvd_mul_left b k).trans dx,(Nat.dvd_mul_right k b).trans dx,sm⟩
      · have de : p*(a*k) ∣ p*x := by rwa [mul_left_comm]
        have dx := (Nat.mul_dvd_mul_iff_left hp.pos).mp de
        exact .inr ⟨a,k,(Nat.dvd_mul_right a k).trans dx,(Nat.dvd_mul_left k a).trans dx,
          add_comm a (p*k) ▸ sm⟩
    · exact .inl ⟨a,b,ha,lt,(hp.coprime_iff_not_dvd.mpr test).symm.dvd_of_dvd_mul_left dv,sm⟩
  · rintro (⟨a,b,ha,lt,dv,sm⟩ | r)
    · exact ⟨a,b,ha,lt,dv.trans (Nat.dvd_mul_left ..),sm⟩
    · obtain ⟨a,b,_,_,_,dv,sm⟩ := (reducedIff hx cx).mp r
      exact sortedBlocks hs (Nat.mul_pos hp.pos hx) co.symm (a := p*b) (b := a)
        (by rw [mul_assoc,mul_comm b a]; exact Nat.mul_dvd_mul_left p dv) sm

theorem touchSquare {s M z : ℕ} (co : s.Coprime M) :
    (∃ i j : ℕ, i ∣ M ∧ j ∣ M ∧ s ∣ z*j+i) ↔ ∃ d : ℕ, d ∣ M^2 ∧ s ∣ z*d+M := by
  constructor
  · rintro ⟨a,b,⟨k,eq⟩,db,sm⟩
    refine ⟨k*b,by rw [pow_two]; exact Nat.mul_dvd_mul ⟨a,eq.trans (mul_comm ..)⟩ db,?_⟩
    rw [show z*(k*b)+M=k*(z*b+a) by rw [eq]; ring]
    exact sm.trans (Nat.dvd_mul_left ..)
  · rintro ⟨d,dd,sm⟩
    rw [pow_two] at dd
    obtain ⟨k,b,dk,db,rfl⟩ := Nat.dvd_mul.mp dd
    obtain ⟨a,eq⟩ := dk
    refine ⟨a,b,⟨k,eq.trans (mul_comm ..)⟩,db,(co.of_dvd_right (show k ∣ M from ⟨a,eq⟩)).dvd_of_dvd_mul_left ?_⟩
    simpa only [eq,show k*(z*b+a)=z*(k*b)+k*a by ring] using sm

private theorem mark {s M z d : ℕ} (co : s.Coprime M) (rel : z ≡ 4*M [MOD s]) :
    s ∣ z*d+M ↔ s ∣ 4*d+1 := by
  have eq := (rel.mul_right d).add_right M
  rw [show 4*M*d+M=M*(4*d+1) by ring] at eq
  constructor
  · intro h
    exact co.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (h.trans (Nat.dvd_mul_left ..))))

theorem firstFrame {p s x : ℕ} (hp : p.Prime) (hs : 2 < s) (sp : s < p) (eq : 4*x=p+s) :
    (∃ y z, (0 < x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/(x : ℕ) + 1/(y : ℕ) + 1/(z : ℕ))) ↔ (∃ δ : ℕ, δ ∣ x^2 ∧ (s ∣ δ+x ∨ s ∣ 4*δ+1)) := by
  have cx := (firstUnit hp (by omega) sp eq).of_dvd_right (Nat.dvd_mul_left x p)
  have phase : p ≡ 4*x [MOD s] := by rw [eq]; exact Nat.modEq_add_modulus_iff.mpr .rfl
  rw [splitFirst hp hs sp eq,blocksTouch hs (by omega) cx,touchSquare cx,touchSquare cx]
  simp only [one_mul]
  constructor
  · rintro (⟨d,dd,h⟩ | ⟨d,dd,h⟩)
    · exact ⟨d,dd,.inl h⟩
    · exact ⟨d,dd,.inr ((mark cx phase).mp h)⟩
  · rintro ⟨d,dd,h | h⟩
    · exact .inl ⟨d,dd,h⟩
    · exact .inr ⟨d,dd,(mark cx phase).mpr h⟩

theorem lastFrame {p s N : ℕ} (hp : 1 < p) (hs : 2 < s) (eq : 4*N=p*s+1) :
    (∃ a b, (0 < a ∧ a < b ∧ b < (p*N) ∧ (4/p : ℚ) = 1/(a : ℕ) + 1/(b : ℕ) + 1/((p*N) : ℕ))) ↔ (∃ δ : ℕ, δ ∣ N^2 ∧ (s ∣ δ+N ∨ s ∣ 4*δ+1)) := by
  have co := lastUnit eq
  have h : 1 ≡ 4*N [MOD s] := by rw [eq,add_comm]; exact Nat.modEq_add_mul_modulus_iff.mpr .rfl
  have same (d : ℕ) : s ∣ d+N ↔ s ∣ 4*d+1 := by simpa only [one_mul] using (mark (d := d) co h)
  rw [lastBlocksIff hp (eq.trans (by rw [mul_comm p s])),blocksTouch hs (by omega) co,touchSquare co]
  simp only [one_mul,← same,or_self]

private theorem factorTwo {a : ℕ} (mod : a%3=2) : ∃ l : ℕ, l.Prime ∧ l ∣ a ∧ l%3=2 := by
  induction a using Nat.recOnMul with
  | zero => contradiction
  | one => contradiction
  | prime r hr => exact ⟨r,hr,dvd_refl _,mod⟩
  | mul a b ha hb =>
    have table : ∀ i j : Fin 3, (i.val*j.val)%3=2 → i.val=2 ∨ j.val=2 := by decide
    rw [Nat.mul_mod] at mod
    rcases table ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩ mod with u | v
    · obtain ⟨l,p,d,m⟩ := ha u
      exact ⟨l,p,d.trans (Nat.dvd_mul_right a b),m⟩
    · obtain ⟨l,p,d,m⟩ := hb v
      exact ⟨l,p,d.trans (Nat.dvd_mul_left b a),m⟩

theorem missIff {n : ℕ} (one : n%3=1) : ¬(∃ δ : ℕ, δ ∣ n^2 ∧ (3 ∣ δ+n ∨ 3 ∣ 4*δ+1)) ↔ (∀ l : ℕ, l.Prime → l ∣ n → l%3=1) := by
  constructor
  · intro no l pr dl
    have nz : l%3 ≠ 0 := fun h ↦ by
      have eq := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans dl)
      omega
    by_contra! h
    have two : l%3=2 := by omega
    exact no ⟨l,dl.trans (dvd_pow_self _ (by decide)),.inr (by omega)⟩
  · rintro ok ⟨d,dd,sign⟩
    have dm : d%3=2 := by rcases sign with h | h <;> omega
    obtain ⟨l,pr,ld,lm⟩ := factorTwo dm
    have other := ok l pr (pr.dvd_of_dvd_pow (ld.trans dd))
    omega

private theorem prodGood {a b : ℕ} (u : (a%7=1 ∨ a%7=2 ∨ a%7=4)) (v : (b%7=1 ∨ b%7=2 ∨ b%7=4)) : ((a*b)%7=1 ∨ (a*b)%7=2 ∨ (a*b)%7=4) := by
  rw [Nat.mul_mod]
  rcases u with u | u | u <;> rcases v with v | v | v <;> simp [u,v]

private theorem whole {a : ℕ} (pos : 0<a) (h : (∀ l : ℕ, l.Prime → l ∣ a → (l%7=1 ∨ l%7=2 ∨ l%7=4))) : (a%7=1 ∨ a%7=2 ∨ a%7=4) := by
  induction a using Nat.recOnMul with
  | zero => omega
  | one => exact .inl rfl
  | prime r pr => exact h r pr (dvd_refl _)
  | mul a b ha hb =>
    exact prodGood (ha (by by_contra! hn; have e : a=0 := by omega
                           simp [e] at pos) (fun r pr d ↦ h r pr (d.trans (Nat.dvd_mul_right ..))))
      (hb (by by_contra! hn; have e : b=0 := by omega
              simp [e] at pos) (fun r pr d ↦ h r pr (d.trans (Nat.dvd_mul_left ..))))

theorem missSeven {M : ℕ} (even : 2 ∣ M) (unit : ¬7 ∣ M) :
    ¬(∃ δ : ℕ, δ ∣ M^2 ∧ (7 ∣ δ+M ∨ 7 ∣ 4*δ+1)) ↔ (∀ l : ℕ, l.Prime → l ∣ M → (l%7=1 ∨ l%7=2 ∨ l%7=4)) := by
  constructor
  · intro miss r pr dr
    by_contra bad
    have nz : r%7 ≠ 0 := fun h ↦ unit ((Nat.dvd_of_mod_eq_zero h).trans dr)
    have r2 : r ≠ 2 := by rintro rfl;exact bad (.inr (.inl rfl))
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦
      r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm)
    have dm := pow_dvd_pow_of_dvd (cp.mul_dvd_of_dvd_of_dvd even dr) 2
    have hit (k : ℕ) (dk : k ∣ (2*r)^2) (m : 7 ∣ 4*k+1) : False :=
      miss ⟨k,dk.trans dm,.inr m⟩
    rcases (show r%7=3 ∨ r%7=5 ∨ r%7=6 by omega) with a | a | a
    · exact hit (4*r) ⟨r,by ring⟩ (by omega)
    · exact hit r ⟨4*r,by ring⟩ (by omega)
    · exact hit (2*r) (dvd_pow_self _ (by decide)) (by omega)
  · intro hg
    have pos : 0<M := by omega
    have m := whole pos hg
    rintro ⟨d,dd,hit⟩
    have u := whole (Nat.pos_of_dvd_of_pos dd (pow_pos pos 2)) (fun r pr rd ↦
      hg r pr (pr.dvd_of_dvd_pow (rd.trans dd)))
    rcases hit with a | a <;> omega

theorem phaseIff {p q : ℕ} : ((p : ZMod q)^2+1=(p : ZMod q)) ↔ q ∣ p^2+1-p := by
  have e : p^2+1-p+p=p^2+1 := Nat.sub_add_cancel (by nlinarith [Nat.le_mul_self p])
  have castE := congrArg (Nat.cast : ℕ → ZMod q) e
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at castE
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h; linear_combination castE+h
  · intro h; linear_combination h-castE

private theorem normPair {K : Type*} [Field K] {a b p : K} (phase : p^2+1=p)
    (ne : a≠b) (cub : a^3=b^3) : p*b+a=0 ∨ p*a+b=0 := by
  have zero : (a-b)*(a^2+a*b+b^2)=0 := by linear_combination cub
  have norm := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne)
  apply mul_eq_zero.mp
  linear_combination p*norm+a*b*phase


/-- A certificate on either axis reconstructs a strict triple. -/
private theorem liftPair {p s X N : ℕ} (hp : p.Prime) (hs : 2<s) (sp : s<p)
    (fx : 4*X=p+s) (fz : 4*N=p*s+1)
    (h : (∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1))) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z := by
  rcases h with h | h
  · obtain ⟨y,z,t⟩ := (firstFrame hp hs sp fx).mpr h
    exact ⟨X,y,z,t⟩
  · obtain ⟨u,v,t⟩ := (lastFrame hp.one_lt hs fz).mpr h
    exact ⟨u,v,p*N,t⟩

/-- On the survivors, requiring a genuinely higher offset loses no solutions. -/
theorem higherIff {p : ℕ} (hp : p.Prime) (hm : p%24=1)
    (a : (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1)) (b : (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4))) :
    (∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4/p : ℚ) = 1/x+1/y+1/z) ↔ (∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧
      ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))) := by
  have big := hp.two_le
  have n7 : ¬7 ∣ p := fun d ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp d
    omega
  constructor
  · rintro ⟨x,y,z,t⟩
    obtain ⟨lo,hi⟩ := firstWindow hp (by omega) t
    let s := 4*x-p
    have eq : 4*x=p+s := by dsimp [s]; omega
    have sp : s<p := by omega
    have hit := (firstFrame hp (by omega : 2<s) sp eq).mp ⟨y,z,t⟩
    have s3 : s ≠ 3 := by
      intro he
      rw [he] at hit
      have xx : (p+3)/4=x := by omega
      rw [xx] at a
      exact ((missIff (by omega : x%3=1)).mpr a) hit
    have s7 : s ≠ 7 := by
      intro he
      rw [he] at hit
      have xx : (p+7)/4=x := by omega
      rw [xx] at b
      exact ((missSeven (by omega : 2 ∣ x) (by omega : ¬7 ∣ x)).mpr b) hit
    refine ⟨s,x,(p*s+1)/4,by omega,sp,eq,?_,.inl hit⟩
    have pm : p%4=1 := by omega
    have sm : s%4=3 := by omega
    have md : (p*s+1)%4=0 := by rw [Nat.add_mod, Nat.mul_mod,pm,sm]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero md)
  · rintro ⟨s,X,N,hs,sp,fx,fz,h⟩
    exact liftPair hp (by omega) sp fx fz h

/-- When a cyclotomic selector exists, a nontrivial collision under cubing
of two divisor residues gives a strict triple at that selected offset. -/
theorem cubicExit {p q a b : ℕ} (hp : p.Prime) (hm : p%24=1) (hq : q.Prime)
    (lo : 7<q) (hi : q<p) (cl : q%4=3) (phase : q ∣ p^2+1-p)
    (ax : a ∣ ((p+q)/4)) (bx : b ∣ ((p+q)/4))
    (cub : (a : ZMod q)^3=(b : ZMod q)^3) (ne : (a : ZMod q)≠(b : ZMod q)) :
    ∃ y z : ℕ, 1≤(p+q)/4 ∧ (p+q)/4<y ∧ y<z ∧
      (4/p : ℚ)=1/((p+q)/4 : ℕ)+1/y+1/z := by
  let _ : Fact q.Prime := ⟨hq⟩
  apply (splitFirst hp (by omega : 2<q) hi (by omega : 4*((p+q)/4)=p+q)).mpr
  apply Or.inr
  rcases normPair (phaseIff.mpr phase) ne cub with h | h
  · exact ⟨a,b,ax,bx,(ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)⟩
  · exact ⟨b,a,bx,ax,(ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)⟩

/-- Survivors with eligible primes but no useful cubic collision. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%24=1 →
    (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →
    (∀ q a b : ℕ, q.Prime → 7 < q → q < p → q%4=3 → q ∣ p^2+1-p →
      a ∣ ((p+q)/4) → b ∣ ((p+q)/4) → (a : ZMod q)^3=(b : ZMod q)^3 → (a : ZMod q)=(b : ZMod q)) →
    ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧
      ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

/-- Complementary survivors: cyclotomic prime selection is unavailable. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%24=1 →
    (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    ¬ (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →
    ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X=p+s ∧ 4*N=p*s+1 ∧
      ((∃ d : ℕ, d ∣ X^2 ∧ (s ∣ d+X ∨ s ∣ 4*d+1)) ∨ (∃ d : ℕ, d ∣ N^2 ∧ (s ∣ d+N ∨ s ∣ 4*d+1)))

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1.H1 := by
  intro h₁ h₂ p hp hm
  have big := hp.two_le
  have n7 : ¬7 ∣ p := fun d ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp d
    omega
  have th := @liftPair p 3 ((p+3)/4) ((3*p+1)/4) hp (by decide) (by omega)
    (by omega) (by omega)
  have se := @liftPair p 7 ((p+7)/4) ((7*p+1)/4) hp (by decide) (by omega)
    (by omega) (by omega)
  by_cases h0 : (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1)
  case neg => exact th (.inl (Classical.byContradiction (fun hn ↦ h0 ((missIff (by omega : ((p+3)/4)%3=1)).mp hn))))
  by_cases h1 : (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1)
  case neg => exact th (.inr (Classical.byContradiction (fun hn ↦ h1 ((missIff (by omega : ((3*p+1)/4)%3=1)).mp hn))))
  by_cases h2 : (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4))
  case neg => exact se (.inl (Classical.byContradiction (fun hn ↦ h2 ((missSeven (by omega : 2 ∣ ((p+7)/4)) (by omega : ¬7 ∣ ((p+7)/4))).mp hn))))
  by_cases h3 : (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4))
  case neg => exact se (.inr (Classical.byContradiction (fun hn ↦ h3 ((missSeven (by omega : 2 ∣ ((7*p+1)/4)) (by omega : ¬7 ∣ ((7*p+1)/4))).mp hn))))
  by_cases c : (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p)
  · by_cases inj : (∀ q a b : ℕ, q.Prime → 7 < q → q < p → q%4=3 → q ∣ p^2+1-p →
      a ∣ ((p+q)/4) → b ∣ ((p+q)/4) → (a : ZMod q)^3=(b : ZMod q)^3 → (a : ZMod q)=(b : ZMod q))
    · exact (higherIff hp hm h0 h2).mpr (h₁ p hp hm h0 h1 h2 h3 c inj)
    · push Not at inj
      obtain ⟨q,a,b,hq,lo,hi,cl,ph,ax,bx,cub,ne⟩ := inj
      obtain ⟨y,z,t⟩ := cubicExit hp hm hq lo hi cl ph ax bx cub ne
      exact ⟨_,y,z,t⟩
  · exact (higherIff hp hm h0 h2).mpr (h₂ p hp hm h0 h1 h2 h3 c)

end OMA.R_Erdos242_erdos_242_R1_H1_R3
