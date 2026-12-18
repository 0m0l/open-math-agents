import OMAStatements.S_mo_338963
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Dvd

-- Reduction mo-338963.R2
-- Credit: @romius. The base reduction and exact degree identities are by @mwiederrecht in PR #126706.
-- uses note #537070
-- uses note #518794
/-!
# Congruence conditions on collisions between symmetric-group character degrees

At n = 2 p^a for odd prime p, the hook degree row is disjoint from both neighboring rows.
For n = m p^a with 1 ≤ m ≤ p, a collision at a nonhook index k forces k = t p^a for
0 < t < m. Moreover, (m choose t)^2 must equal ((m-1) choose u)^2 modulo p for some u < m.
The first two Diophantine hypotheses now range only over indices satisfying these conditions
for every such odd prime divisor. For rows two and three, if n-1=m p^a, the row-three index must be a multiple
of p^a, and n=2 p^a+1 with p^a at least five is excluded by a central comparison. The earlier symmetry, monotonicity and prime-power eliminations are retained.
-/

namespace CharacterDegreeSieve

lemma unit_small {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : k ≤ n) :
    ¬ p ∣ n.choose k := by
  intro h
  have hf : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  exact (Nat.not_le_of_lt hn) (hp.dvd_factorial.mp hf)

/-- All of the binomial coefficients just below a single nonzero base-p digit are units mod p. -/
theorem hook_unit {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m ≤ p) (a k : ℕ)
    (hk : k < m*p^a) : ¬ p ∣ (m*p^a-1).choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  induction a generalizing k with
  | zero =>
    simp only [pow_zero,mul_one] at *
    exact unit_small hp (by omega) (by omega)
  | succ a ih =>
    let M := m*p^a
    have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
    have hs : m*p^(a+1) = M*p := by simp [M,pow_succ,mul_assoc]
    rw [hs] at hk ⊢
    have hpp := hp.pos
    have hd : p-1 < p := by omega
    have en : M*p-1 = (p-1)+p*(M-1) := by
      calc
        M*p-1 = ((M-1)+1)*p-1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
        _ = _ := by rw [Nat.add_mul,one_mul,Nat.mul_comm (M-1)]; omega
    have e1 : (M*p-1)%p = p-1 := by rw [en,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    have e2 : (M*p-1)/p = M-1 := by rw [en,Nat.add_mul_div_left _ _ hpp,Nat.div_eq_of_lt hd,zero_add]
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=M*p-1) (k:=k)
    rw [e1,e2] at hmod
    intro h
    rcases (hp.dvd_mul).mp ((hmod.dvd_iff (dvd_refl p)).mp h) with h0 | h1
    · exact unit_small hp hd (by have := Nat.mod_lt k hpp; omega) h0
    · exact ih (k/p) ((Nat.div_lt_iff_lt_mul hpp).mpr hk) h1

/-- A row indexed by a multiple of p^a is supported modulo p on multiples of p^a. -/
theorem sparse_row {p : ℕ} (hp : p.Prime) (a m k : ℕ) (hk : ¬ p^a ∣ k) :
    p ∣ (m*p^a).choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    let M := m*p^a
    have hs : m*p^(a+1) = p*M := by simp [M,pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    rw [hs]
    by_cases h : k%p=0
    · have ek : p*(k/p)=k := by simpa [h] using Nat.mod_add_div k p
      have hsm : ¬ p^a ∣ k/p := by
        intro hd
        apply hk
        rw [pow_succ',←ek]
        exact Nat.mul_dvd_mul_left _ hd
      have hmod := Choose.choose_mul_mul_modEq_choose_nat (p:=p) (a:=M) (b:=k/p)
      rw [ek] at hmod
      exact (hmod.dvd_iff (dvd_refl p)).mpr (ih _ hsm)
    · have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*M) (k:=k)
      have pos : 0 < k%p := Nat.pos_of_ne_zero h
      rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt pos, zero_mul] at hmod
      exact Nat.modEq_zero_iff_dvd.mp hmod

end CharacterDegreeSieve

namespace CharacterDegreeSieve

lemma offset_unit {p n d : ℕ} (hpn : p ∣ n) (hd : 0 < d) (hdp : d < p) (hdn : d ≤ n) :
    ¬ p ∣ n-d := by
  intro h
  have hd' := Nat.dvd_sub hpn h
  rw [show n-(n-d)=d by omega] at hd'
  exact (not_le_of_gt hdp) (Nat.le_of_dvd hd hd')

/-- A collision with the hook row forces the competing index onto the p^a-grid. -/
theorem collision_grid {p m a n k j d b : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmp : m ≤ p) (hn : n=m*p^a) (hj : j<n) (hd : ¬ p ∣ d)
    (heq : d*(n-1).choose j=b*n.choose k) : p^a ∣ k := by
  by_contra h
  have hdvd : p ∣ b*n.choose k := dvd_mul_of_dvd_right (hn ▸ sparse_row hp a m k h) _
  rw [← heq] at hdvd
  exact (hp.dvd_mul.mp hdvd).elim hd (hn ▸ hook_unit hp hm hmp a j (hn ▸ hj))

lemma central_larger (q j : ℕ) (hq : 1 ≤ q) :
    (2*q-1).choose j < (2*q).choose q := by
  have hb := Nat.choose_le_middle j (2*q-1)
  rw [show (2*q-1)/2=q-1 by omega] at hb
  have he := Nat.choose_succ_succ (2*q-1) (q-1)
  simp only [Nat.succ_eq_add_one] at he
  rw [show 2*q-1+1=2*q by omega, show q-1+1=q by omega] at he
  have hpos : 0 < (2*q-1).choose q := Nat.choose_pos (by omega)
  omega

lemma central2 {q j : ℕ} (hq : 4 ≤ q) :
    (2*q-1)*(2*q-1).choose j ≠ (2*q-1-q)*(q-1)*(2*q).choose q := by
  have hC := central_larger q j (by omega)
  have hcost : 2*q-1 ≤ (2*q-1-q)*(q-1) := calc
    _ ≤ 3*(q-1) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hC (by omega : 0 < 2*q-1))
    (Nat.mul_le_mul_right _ hcost)).ne

lemma central3 {q j : ℕ} (hq : 4 ≤ q) :
    2*(2*q-2)*(2*q-1).choose j ≠ (2*q-2-q)*(q-1)*(q-2)*(2*q).choose q := by
  have hC := central_larger q j (by omega)
  have hcost : 2*(2*q-2) ≤ (2*q-2-q)*(q-1)*(q-2) := calc
    _ = 2*(q-1)*2 := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hC (by omega : 0 < 2*(2*q-2)))
    (Nat.mul_le_mul_right _ hcost)).ne

lemma interior_grid {q k : ℕ} (hk : 0 < k) (hk' : k < 2*q) (h : q ∣ k) : k=q := by
  obtain ⟨t,rfl⟩ := h
  have ht : t < 2 := Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_comm] using hk' : q*t < q*2)
  interval_cases t <;> simp_all

theorem twice_no_two {p a j k : ℕ} (hp : p.Prime) (ha : 0 < a) (hq : 4 ≤ p^a)
    (hj : j < 2*p^a) (hk : 2 ≤ k) (hk' : k ≤ 2*p^a-2) :
    (2*p^a-1)*(2*p^a-1).choose j ≠ (2*p^a-1-k)*(k-1)*(2*p^a).choose k := by
  intro h
  have hpn : p ∣ 2*p^a := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') _
  have hd : ¬ p ∣ 2*p^a-1 := offset_unit hpn (by decide) hp.one_lt (by omega)
  have grid := collision_grid hp (by decide : 0 < 2) hp.two_le rfl hj hd h
  have ek := interior_grid (by omega) (by omega) grid
  subst k
  exact central2 hq h

theorem twice_no_three {p a j k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ha : 0 < a) (hq : 4 ≤ p^a)
    (hj : j < 2*p^a) (hk : 3 ≤ k) (hk' : k ≤ 2*p^a-3) :
    2*(2*p^a-2)*(2*p^a-1).choose j ≠ (2*p^a-2-k)*(k-1)*(k-2)*(2*p^a).choose k := by
  intro h
  have hpn : p ∣ 2*p^a := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') _
  have hd : ¬ p ∣ 2*(2*p^a-2) := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1|h2
    · exact hp2.not_ge (Nat.le_of_dvd (by decide) h1)
    · exact offset_unit hpn (by decide) hp2 (by omega) h2
  have grid := collision_grid hp (by decide : 0 < 2) hp.two_le rfl hj hd h
  have ek := interior_grid (by omega) (by omega) grid
  subst k
  exact central3 hq h

end CharacterDegreeSieve

namespace CharacterDegreeSieve

lemma digit_square {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p)^2=1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.choose_succ_succ' (p-1) k
    rw [Nat.sub_add_cancel hp.one_le] at e
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega : k+1≠0) hk)
    rw [e,Nat.cast_add] at hz
    have neg : ((p-1).choose (k+1) : ZMod p) = -((p-1).choose k : ZMod p) := by
      linear_combination hz
    rw [neg,neg_sq,ih (by omega)]

/-- After squaring, the hook row modulo p is drawn from a single small row, independently of a. -/
theorem hook_square {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (a k : ℕ)
    (hk : k < m*p^a) : ∃ u < m,
      (((m*p^a-1).choose k : ℕ) : ZMod p)^2 = (((m-1).choose u : ℕ) : ZMod p)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  induction a generalizing k with
  | zero => simpa using (show ∃ u < m, ((m-1).choose k : ZMod p)^2 = ((m-1).choose u : ZMod p)^2 from
        ⟨k, by simpa using hk, rfl⟩)
  | succ a ih =>
    let M := m*p^a
    have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
    have hs : m*p^(a+1) = M*p := by simp [M,pow_succ,mul_assoc]
    rw [hs] at hk ⊢
    have hpp := hp.pos
    have hd : p-1 < p := by omega
    have en : M*p-1 = (p-1)+p*(M-1) := by
      calc
        M*p-1 = ((M-1)+1)*p-1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
        _ = _ := by rw [Nat.add_mul,one_mul,Nat.mul_comm (M-1)]; omega
    have e1 : (M*p-1)%p = p-1 := by rw [en,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    have e2 : (M*p-1)/p = M-1 := by rw [en,Nat.add_mul_div_left _ _ hpp,Nat.div_eq_of_lt hd,zero_add]
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=M*p-1) (k:=k)
    rw [e1,e2] at hmod
    have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    obtain ⟨u,hu,eu⟩ := ih (k/p) ((Nat.div_lt_iff_lt_mul hpp).mpr hk)
    refine ⟨u,hu,?_⟩
    rw [he,Nat.cast_mul,mul_pow,digit_square hp _ (Nat.mod_lt _ hpp),one_mul]
    exact eu

lemma row2_square {p n j k : ℕ} (pn : p ∣ n) (pk : p ∣ k) (hk : 2 ≤ k) (hn : k ≤ n-2)
    (hn8 : 8 ≤ n)
    (e : (n-1)*(n-1).choose j = (n-1-k)*(k-1)*n.choose k) :
    ((n-1).choose j : ZMod p)^2 = (n.choose k : ZMod p)^2 := by
  have zn := (ZMod.natCast_eq_zero_iff n p).mpr pn
  have zk := (ZMod.natCast_eq_zero_iff k p).mpr pk
  have c1 : ((n-1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,zn,zero_sub]
  have ck : ((k-1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,zk,zero_sub]
  have cnk : ((n-1-k : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega),c1,zk,sub_zero]
  have he := congrArg (fun x : ℕ => (x:ZMod p)) e
  simp only [Nat.cast_mul,c1,ck,cnk] at he
  have neg : (n.choose k : ZMod p) = -((n-1).choose j : ZMod p) := by linear_combination -he
  rw [neg,neg_sq]

lemma row3_square {p n j k : ℕ} (hp : p.Prime) (hp2 : 2<p) (pn : p ∣ n) (pk : p ∣ k)
    (hk : 3 ≤ k) (hn : k ≤ n-3) (hn8 : 8 ≤ n)
    (e : 2*(n-2)*(n-1).choose j = (n-2-k)*(k-1)*(k-2)*n.choose k) :
    ((n-1).choose j : ZMod p)^2 = (n.choose k : ZMod p)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have zn := (ZMod.natCast_eq_zero_iff n p).mpr pn
  have zk := (ZMod.natCast_eq_zero_iff k p).mpr pk
  have c2 : ((n-2 : ℕ) : ZMod p) = -2 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat,zn,zero_sub]
  have ck1 : ((k-1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,zk,zero_sub]
  have ck2 : ((k-2 : ℕ) : ZMod p) = -2 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat,zk,zero_sub]
  have cnk : ((n-2-k : ℕ) : ZMod p) = -2 := by rw [Nat.cast_sub (by omega),c2,zk,sub_zero]
  have he := congrArg (fun x : ℕ => (x:ZMod p)) e
  simp only [Nat.cast_mul,Nat.cast_ofNat,c2,ck1,ck2,cnk] at he
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    exact hp2.not_ge (Nat.le_of_dvd (by decide) hdiv)
  have hcommon : ((n-1).choose j : ZMod p) = (n.choose k : ZMod p) := by
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination -he
  rw [hcommon]

end CharacterDegreeSieve

namespace CharacterDegreeSieve

lemma grid_witness {p m a n k j : ℕ} (hp : p.Prime) (hm : 0<m) (hn : n=m*p^a)
    (hj : j<n) (hk0 : 0<k) (hk : k<n) (grid : p^a ∣ k)
    (e : ((n-1).choose j : ZMod p)^2=(n.choose k : ZMod p)^2) :
    ∃ t u : ℕ, 0<t ∧ t<m ∧ u<m ∧ k=p^a*t ∧
      (((m-1).choose u : ℕ):ZMod p)^2 = ((m.choose t : ℕ):ZMod p)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,et⟩ := grid
  obtain ⟨u,hu,eu⟩ := hook_square hp hm a j (hn ▸ hj)
  rw [← hn] at eu
  have ht : 0<t := by
    by_contra h
    have ht0 : t=0 := by omega
    simp [ht0] at et
    omega
  have hlt : t<m := Nat.lt_of_mul_lt_mul_left (by simpa only [et,hn,Nat.mul_comm m] using hk : p^a*t < p^a*m)
  have hc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p:=p) (k:=a) (a:=m) (b:=t)
  have he : (n.choose k : ZMod p) = (m.choose t : ZMod p) := by
    rw [hn,et,Nat.mul_comm m]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hc
  exact ⟨t,u,ht,hlt,hu,et,eu.symm.trans (e.trans (congrArg (fun z : ZMod p => z^2) he))⟩

theorem constraints_two {n j k : ℕ} (hn8 : 8 ≤ n) (hj : j<n) (hk : 2≤k) (hk' : k≤n-2)
    (e : (n-1)*(n-1).choose j = (n-1-k)*(k-1)*n.choose k) :
    ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n=2*p^a) ∧ (∀ p m a : ℕ, p.Prime → 2<p → 0<m → m≤p → 0<a →
  n=m*p^a → ∃ t u : ℕ, 0<t ∧ t<m ∧ u<m ∧ k=p^a*t ∧
    (((m-1).choose u : ℕ):ZMod p)^2 = ((m.choose t : ℕ):ZMod p)^2) := by
  constructor
  · rintro ⟨p,a,hp,_,ha,hn⟩
    subst n
    exact twice_no_two hp ha (by omega) hj hk hk' e
  · intro p m a hp hp2 hm hmp ha hn
    have pq : p ∣ p^a := dvd_pow_self p ha.ne'
    have pn : p ∣ n := hn ▸ dvd_mul_of_dvd_right pq m
    have hd : ¬ p ∣ n-1 := offset_unit pn (by decide) hp.one_lt (by omega)
    have grid := collision_grid hp hm hmp hn hj hd e
    exact grid_witness hp hm hn hj (by omega) (by omega) grid
      (row2_square pn (dvd_trans pq grid) hk hk' hn8 e)

theorem constraints_three {n j k : ℕ} (hn8 : 8 ≤ n) (hj : j<n) (hk : 3≤k) (hk' : k≤n-3)
    (e : 2*(n-2)*(n-1).choose j = (n-2-k)*(k-1)*(k-2)*n.choose k) :
    ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n=2*p^a) ∧ (∀ p m a : ℕ, p.Prime → 2<p → 0<m → m≤p → 0<a →
  n=m*p^a → ∃ t u : ℕ, 0<t ∧ t<m ∧ u<m ∧ k=p^a*t ∧
    (((m-1).choose u : ℕ):ZMod p)^2 = ((m.choose t : ℕ):ZMod p)^2) := by
  constructor
  · rintro ⟨p,a,hp,hp2,ha,hn⟩
    subst n
    exact twice_no_three hp hp2 ha (by omega) hj hk hk' e
  · intro p m a hp hp2 hm hmp ha hn
    have pq : p ∣ p^a := dvd_pow_self p ha.ne'
    have pn : p ∣ n := hn ▸ dvd_mul_of_dvd_right pq m
    have hd : ¬ p ∣ 2*(n-2) := by
      intro h
      rcases hp.dvd_mul.mp h with h2 | h3
      · exact hp2.not_ge (Nat.le_of_dvd (by decide) h2)
      · exact offset_unit pn (by decide) hp2 (by omega) h3
    have grid := collision_grid hp hm hmp hn hj hd e
    exact grid_witness hp hm hn hj (by omega) (by omega) grid
      (row3_square hp hp2 pn (dvd_trans pq grid) hk hk' hn8 e)

end CharacterDegreeSieve

namespace CharacterDegreeSieve

lemma balanced_powers {p m a l : ℕ} (hp : p.Prime) (hm : m ≤ p) (hl : 0 < l)
    (hl' : l < m*p^a) (b : ℕ) : p^b ∣ m*p^a-l ↔ p^b ∣ l := by
  by_cases h : b ≤ a
  · have hd : p^b ∣ m*p^a := dvd_mul_of_dvd_right (pow_dvd_pow p h) m
    constructor
    · intro h1
      have hh := Nat.dvd_sub hd h1
      rwa [show m*p^a-(m*p^a-l)=l by omega] at hh
    · exact Nat.dvd_sub hd
  · have hbound : m*p^a ≤ p^b := calc
      _ ≤ p*p^a := Nat.mul_le_mul_right _ hm
      _ = p^(a+1) := (pow_succ' p a).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    constructor
    · intro h1
      have := Nat.le_of_dvd (show 0<m*p^a-l by omega) h1
      omega
    · intro h1
      have := Nat.le_of_dvd hl h1
      omega

lemma balanced_unit {p m a l A B : ℕ} (hp : p.Prime) (hm : m ≤ p) (hl : 0 < l)
    (hl' : l < m*p^a) (hA : ¬ p ∣ A) (e : A*(m*p^a-l)=B*l) : ¬ p ∣ B := by
  intro hB
  let b := l.factorization p
  have hd : p^b ∣ l := (hp.pow_dvd_iff_le_factorization hl.ne').mpr le_rfl
  have he : p^(b+1) ∣ B*l := by rw [pow_succ']; exact Nat.mul_dvd_mul hB hd
  rw [← e] at he
  have he' := ((hp.coprime_iff_not_dvd.mpr hA).pow_left (b+1)).dvd_of_dvd_mul_left he
  exact Nat.pow_succ_factorization_not_dvd hl.ne' hp ((balanced_powers hp hm hl hl' _).mp he')

lemma choose_twice_down (n l : ℕ) (hn : 2≤n) (hl : 2≤l) :
    l*(l-1)*n.choose l = n*(n-1)*(n-2).choose (l-2) := by
  have e1 := Nat.add_one_mul_choose_eq (n-1) (l-1)
  have e2 := Nat.add_one_mul_choose_eq (n-2) (l-2)
  rw [show n-1+1=n by omega,show l-1+1=l by omega] at e1
  rw [show n-2+1=n-1 by omega,show l-2+1=l-1 by omega] at e2
  calc
    _ = (l-1)*(n.choose l*l) := by ring
    _ = (l-1)*(n*(n-1).choose (l-1)) := by rw [←e1]
    _ = n*((n-1).choose (l-1)*(l-1)) := by ring
    _ = n*((n-1)*(n-2).choose (l-2)) := by rw [←e2]
    _ = _ := by ring

lemma clear_23 {n l k : ℕ} (hn : 8≤n) (hl : 2≤l)
    (e : 2*(n-2)*(n-1-l)*(l-1)*n.choose l = (n-1)*(n-2-k)*(k-1)*(k-2)*n.choose k) :
    (2*(n-2)*n*(n-2).choose (l-2))*(n-1-l)=((n-2-k)*(k-1)*(k-2)*n.choose k)*l := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1)
  calc
    _ = 2*(n-2)*(n-1-l)*(n*(n-1)*(n-2).choose (l-2)) := by ring
    _ = 2*(n-2)*(n-1-l)*(l*(l-1)*n.choose l) := by rw [choose_twice_down n l (by omega) hl]
    _ = (2*(n-2)*(n-1-l)*(l-1)*n.choose l)*l := by ring
    _ = ((n-1)*(n-2-k)*(k-1)*(k-2)*n.choose k)*l := by rw [e]
    _ = _ := by ring

lemma row3_sparse_shift {p m a n k : ℕ} (hp : p.Prime) (ha : 0<a) (hn : n=m*p^a+1)
    (hk : 3≤k) (hgrid : ¬ p^a ∣ k) : p ∣ (n-2-k)*(k-1)*(k-2)*n.choose k := by
  by_cases h : p^a ∣ k-1
  · have pk := dvd_trans (dvd_pow_self p ha.ne') h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pk _) _) _
  · have d0 := sparse_row hp a m k hgrid
    have d1 := sparse_row hp a m (k-1) h
    have ep := Nat.choose_succ_succ' (m*p^a) (k-1)
    rw [show k-1+1=k by omega,←hn] at ep
    exact dvd_mul_of_dvd_right (ep ▸ Nat.dvd_add d1 d0) _

/-- When n-1 has one nonzero base-p digit, row-three collision indices are multiples of p^a. -/
theorem grid_23 {p m a n l k : ℕ} (hp : p.Prime) (hp2 : 2<p) (ha : 0<a)
    (hm : 0<m) (hmp : m≤p) (hn : n=m*p^a+1) (hn8 : 8≤n)
    (hl : 2≤l) (hl' : l≤n-2) (hk : 3≤k)
    (e : 2*(n-2)*(n-1-l)*(l-1)*n.choose l = (n-1)*(n-2-k)*(k-1)*(k-2)*n.choose k) :
    p^a ∣ k := by
  have hP : n-1=m*p^a := by omega
  have hPm : n-2=m*p^a-1 := by omega
  have hpd : p ∣ m*p^a := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') _
  have h1 : ¬ p ∣ n := by
    intro h
    have hh := Nat.dvd_sub h hpd
    rw [show n-m*p^a=1 by omega] at hh
    exact hp.not_dvd_one hh
  have h2 : ¬ p ∣ n-2 := by
    rw [hPm]
    exact offset_unit hpd (by decide) hp.one_lt (by omega)
  have hc : ¬ p ∣ (n-2).choose (l-2) := by
    rw [hPm]
    exact hook_unit hp hm hmp a (l-2) (by omega)
  have hA : ¬ p ∣ 2*(n-2)*n*(n-2).choose (l-2) := by
    have htwo : ¬ p ∣ 2 := fun h => hp2.not_ge (Nat.le_of_dvd (by decide) h)
    simp only [hp.dvd_mul]
    tauto
  have ce := clear_23 hn8 hl e
  rw [hP] at ce
  have un := balanced_unit hp hmp (by omega : 0<l) (by omega : l<m*p^a) hA ce
  by_contra hg
  exact un (row3_sparse_shift hp ha hn hk hg)

end CharacterDegreeSieve

namespace CharacterDegreeSieve

lemma middle_product {q l : ℕ} (hq : 1≤q) (hl : 1≤l) (hl' : l≤2*q) :
    (2*q-l)*(l-1) ≤ q*(q-1) := by
  have z1 : ((2*q-l : ℕ) : ℤ)=2*(q:ℤ)-l := by rw [Nat.cast_sub hl']; push_cast; rfl
  have z2 : ((l-1 : ℕ) : ℤ)=(l:ℤ)-1 := by rw [Nat.cast_sub hl,Nat.cast_one]
  have z3 : ((q-1 : ℕ) : ℤ)=(q:ℤ)-1 := by rw [Nat.cast_sub hq,Nat.cast_one]
  have h : 0 ≤ ((l:ℤ)-q)*((l:ℤ)-q-1) := by
    by_cases h' : (l:ℤ)≤q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact_mod_cast (show (((2*q-l : ℕ):ℤ)*((l-1:ℕ):ℤ)) ≤ (q:ℤ)*((q-1:ℕ):ℤ) by
    rw [z1,z2,z3]; nlinarith only [h])

lemma central_23 {q l : ℕ} (hq : 5≤q) (hl : 2≤l) (hl' : l≤2*q) :
    2*(2*q+1-2)*(2*q+1-1-l)*(l-1)*(2*q+1).choose l ≠
      (2*q+1-1)*(2*q+1-2-q)*(q-1)*(q-2)*(2*q+1).choose q := by
  rw [show 2*q+1-1=2*q by omega,show 2*q+1-2=2*q-1 by omega,
      show 2*q-1-q=q-1 by omega]
  have hc := Nat.choose_le_middle l (2*q+1)
  rw [show (2*q+1)/2=q by omega] at hc
  have hprod := middle_product (by omega : 1≤q) (by omega : 1≤l) hl'
  have hless : 2*q-1 < (q-1)*(q-2) := calc
    _ < (q-1)*3 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hs : 2*(2*q-1)*q*(q-1) < (2*q)*(q-1)*(q-1)*(q-2) := calc
    _ = (2*q*(q-1))*(2*q-1) := by ring
    _ < (2*q*(q-1))*((q-1)*(q-2)) := Nat.mul_lt_mul_of_pos_left hless (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
    _ = _ := by ring
  have hleft : 2*(2*q-1)*(2*q-l)*(l-1) ≤ 2*(2*q-1)*q*(q-1) := calc
    _ = 2*(2*q-1)*((2*q-l)*(l-1)) := by ring
    _ ≤ 2*(2*q-1)*(q*(q-1)) := Nat.mul_le_mul_left _ hprod
    _ = _ := by ring
  exact (lt_of_le_of_lt (Nat.mul_le_mul hleft hc)
    (Nat.mul_lt_mul_of_pos_right hs (Nat.choose_pos (by omega : q≤2*q+1)))).ne

theorem twice_plus_one_23 {p a n l k : ℕ} (hp : p.Prime) (hp2 : 2<p) (ha : 0<a)
    (hn : n=2*p^a+1) (hq : 5≤p^a) (hl : 2≤l) (hl' : l≤n-2) (hk : 3≤k) (hk' : k≤n-3) :
    2*(n-2)*(n-1-l)*(l-1)*n.choose l ≠ (n-1)*(n-2-k)*(k-1)*(k-2)*n.choose k := by
  intro e
  have grid := grid_23 hp hp2 ha (by decide : 0<2) hp.two_le hn (by omega) hl hl' hk e
  have ck := interior_grid (by omega : 0<k) (by omega : k<2*p^a) grid
  subst n
  subst k
  exact central_23 hq hl (by omega) e

end CharacterDegreeSieve

namespace OMA.R_mo_338963_R2

open OMA.S_mo_338963 Finset

/-- Reduced Diophantine core for `X_1 ∩ X_2 = ∅` (Paseman's product equation, after symmetry,
Amdeberhan's prime-power exclusion, and elimination of `k = 2` and `j ≤ k + 1`). -/
def H1 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → ¬ IsPrimePow n → ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n=2*p^a) →
    (∀ p m a : ℕ, p.Prime → 2<p → 0<m → m≤p → 0<a →
  n=m*p^a → ∃ t u : ℕ, 0<t ∧ t<m ∧ u<m ∧ k=p^a*t ∧
    (((m-1).choose u : ℕ):ZMod p)^2 = ((m.choose t : ℕ):ZMod p)^2) → 3 ≤ k → k + 2 ≤ j → 2 * j ≤ n - 1 →
    (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t) ≠
      (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))

/-- Reduced Diophantine core for `X_1 ∩ X_3 = ∅` (after symmetry, odd prime-power exclusion,
and elimination of `j ≤ 1`). -/
def H2 : Prop :=
  ∀ n k j : ℕ, 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →
    ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n=2*p^a) → (∀ p m a : ℕ, p.Prime → 2<p → 0<m → m≤p → 0<a →
  n=m*p^a → ∃ t u : ℕ, 0<t ∧ t<m ∧ u<m ∧ k=p^a*t ∧
    (((m-1).choose u : ℕ):ZMod p)^2 = ((m.choose t : ℕ):ZMod p)^2) →
    3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2 * j ≤ n - 1 →
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

/-- Reduced Diophantine core for `X_2 ∩ X_3 = ∅` (after symmetry of `X_2` and elimination
of `k₂ = 2`). -/
def H3 : Prop :=
  ∀ n k₂ k₃ : ℕ, 8 ≤ n →
    (∀ p m a : ℕ, p.Prime → 2 < p → 0 < m → m ≤ p → 0 < a → n=m*p^a+1 → p^a ∣ k₃) →
    (∀ p a : ℕ, p.Prime → 2 < p → 0 < a → 5 ≤ p^a → n ≠ 2*p^a+1) →
    3 ≤ k₂ → 2 * k₂ ≤ n → 3 ≤ k₃ → k₃ ≤ n - 3 →
    2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ ≠
      (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃

lemma sub_mul_choose_eq (n k : ℕ) (hk : k < n) :
    (n - k) * n.choose k = n * (n - 1).choose k := by
  have hle : k ≤ n := hk.le
  have hle1 : k ≤ n - 1 := by omega
  have h1 : n - 1 - k + 1 = n - k := by omega
  have h2 : n - 1 + 1 = n := by omega
  have hstep := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - k)
  rw [h2, h1] at hstep
  have hs1 : n.choose (n - k) = n.choose k := Nat.choose_symm hle
  have hs2 : (n - 1).choose (n - 1 - k) = (n - 1).choose k := Nat.choose_symm hle1
  rw [hs1, hs2] at hstep
  linarith

lemma succ_mul_choose_sub (m t : ℕ) (ht : t < m) :
    (t + 1) * m.choose (t + 1) = (m - t) * m.choose t := by
  have h2 := sub_mul_choose_eq (m + 1) (t + 1) (by omega)
  have h3 : m + 1 - (t + 1) = m - t := by omega
  have h4 : m + 1 - 1 = m := by omega
  rw [h3, h4] at h2
  have h5 : (m + 1) * m.choose t = (t + 1) * (m + 1).choose (t + 1) := by
    linarith [Nat.add_one_mul_choose_eq m t]
  have hm : 0 < m + 1 := Nat.succ_pos m
  have heq : (m + 1) * ((t + 1) * m.choose (t + 1)) = (m + 1) * ((m - t) * m.choose t) := by
    have hmul : (m - t) * ((m + 1) * m.choose t) = (m - t) * ((t + 1) * (m + 1).choose (t + 1)) :=
      congrArg (fun x => (m - t) * x) h5
    calc
      (m + 1) * ((t + 1) * m.choose (t + 1))
          = (t + 1) * ((m + 1) * m.choose (t + 1)) := by ring
      _ = (t + 1) * ((m - t) * (m + 1).choose (t + 1)) := by rw [← h2]
      _ = (m - t) * ((t + 1) * (m + 1).choose (t + 1)) := by ring
      _ = (m - t) * ((m + 1) * m.choose t) := hmul.symm
      _ = (m + 1) * ((m - t) * m.choose t) := by ring
  exact Nat.eq_of_mul_eq_mul_left hm heq

lemma deg1_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((n : ℚ) - (1 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (1 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (1 - 1) : ℚ) =
      ((n - 1).choose k : ℚ) := by
  have hn0 : (n : ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hlt : k < n := by omega
  have hnat := sub_mul_choose_eq n k hlt
  have hq : ((n - k : ℕ) : ℚ) * (n.choose k : ℚ) = (n : ℚ) * ((n - 1).choose k : ℚ) := by
    exact_mod_cast hnat
  have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hlt.le
  rw [hsub] at hq
  have hc0 : (k - 1).choose (1 - 1) = 1 := by simp
  rw [hc0]
  push_cast
  have hnum : (n : ℚ) - 1 + 1 - (k : ℚ) = (n : ℚ) - (k : ℚ) := by ring
  have hden : (n : ℚ) - 1 + 1 = (n : ℚ) := by ring
  rw [hnum, hden, mul_one]
  field_simp [hn0]
  linarith

lemma deg2_mul {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    ((n - 1 : ℕ) : ℚ) *
      (((n : ℚ) - (2 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (2 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (2 - 1) : ℚ)) =
      (((n - 1 - k) * (k - 1) * n.choose k : ℕ) : ℚ) := by
  have hden_ne : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hden_eq : (n : ℚ) - (2 : ℕ) + 1 = ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hnum_eq : (n : ℚ) - (2 : ℕ) + 1 - (k : ℚ) = ((n - 1 - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hc1 : (k - 1).choose (2 - 1) = k - 1 := by simp
  rw [hnum_eq, hden_eq, hc1]
  push_cast
  field_simp [hden_ne]

lemma deg3_mul {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    ((2 * (n - 2) : ℕ) : ℚ) *
      (((n : ℚ) - (3 : ℕ) + 1 - (k : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k : ℚ) *
        ((k - 1).choose (3 - 1) : ℚ)) =
      (((n - 2 - k) * (k - 1) * (k - 2) * n.choose k : ℕ) : ℚ) := by
  have hden_ne : ((n - 2 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 2 ≠ 0 by omega)
  have hden_eq : (n : ℚ) - (3 : ℕ) + 1 = ((n - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hnum_eq : (n : ℚ) - (3 : ℕ) + 1 - (k : ℚ) = ((n - 2 - k : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hc2 : 2 * (k - 1).choose (3 - 1) = (k - 1) * (k - 2) := by
    have h1 : (k - 1).choose 2 = (k - 1) * (k - 1 - 1) / 2 := Nat.choose_two_right (k - 1)
    have h2 : k - 1 - 1 = k - 2 := by omega
    rw [show 3 - 1 = 2 by rfl, h1, h2]
    have heven : 2 ∣ (k - 1) * (k - 2) := by
      rcases Nat.even_or_odd (k - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (k - 2), by rw [ht]; ring⟩
      · have : k - 2 = 2 * t := by omega
        exact ⟨(k - 1) * t, by rw [this]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hc2q : (2 : ℚ) * ((k - 1).choose (3 - 1) : ℚ) = ((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) := by
    exact_mod_cast hc2
  rw [hnum_eq, hden_eq]
  push_cast
  field_simp [hden_ne]
  calc
    2 * ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * ((k - 1).choose (3 - 1) : ℚ)
        = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * (2 * ((k - 1).choose (3 - 1) : ℚ)) := by ring
    _ = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * (((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ)) := by
          rw [hc2q]
    _ = ((n - 2 - k : ℕ) : ℚ) * (n.choose k : ℚ) * ((k - 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) := by
          ring

lemma deg2_symm_nat {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    (n - 1 - (n - k)) * (n - k - 1) * n.choose (n - k) = (n - 1 - k) * (k - 1) * n.choose k := by
  have h1 : n - 1 - (n - k) = k - 1 := by omega
  have h2 : n - k - 1 = n - 1 - k := by omega
  rw [h1, h2, Nat.choose_symm (by omega : k ≤ n)]
  ring

lemma choose_exists_half {n k : ℕ} (hk : k ≤ n - 1) :
    ∃ j : ℕ, 2 * j ≤ n - 1 ∧ (n - 1).choose k = (n - 1).choose j := by
  by_cases h : 2 * k ≤ n - 1
  · exact ⟨k, h, rfl⟩
  · exact ⟨n - 1 - k, by omega, (Nat.choose_symm hk).symm⟩

lemma prime_dvd_choose_pow {p m k : ℕ} (hp : p.Prime) (hk0 : 1 ≤ k) (hkm : k < p ^ m) :
    p ∣ (p ^ m).choose k := by
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hkm
    omega
  have hk_ne : k ≠ 0 := by omega
  have hch_pos : 0 < (p ^ m).choose k := Nat.choose_pos hkm.le
  have hch1_pos : 0 < (p ^ m - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hmul : k * (p ^ m).choose k = p ^ m * (p ^ m - 1).choose (k - 1) := by
    have hstep := Nat.add_one_mul_choose_eq (p ^ m - 1) (k - 1)
    rw [show p ^ m - 1 + 1 = p ^ m by omega, show k - 1 + 1 = k by omega] at hstep
    linarith
  have hfk : k.factorization p < m := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ m ∣ k := (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd k p)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hkm)
  have hfac := congrArg (fun x : ℕ => x.factorization p) hmul
  rw [Nat.factorization_mul hk_ne hch_pos.ne',
      Nat.factorization_mul hpm_pos.ne' hch1_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hfac
  have hpos : 0 < ((p ^ m).choose k).factorization p := by omega
  exact hp.dvd_iff_one_le_factorization hch_pos.ne' |>.mpr hpos

lemma prime_not_dvd_choose_pow_sub_one {p m j : ℕ} (hp : p.Prime) (hj : j < p ^ m) :
    ¬ p ∣ (p ^ m - 1).choose j := by
  induction j with
  | zero =>
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ j ih =>
    have hj' : j < p ^ m := by omega
    have hprev := ih hj'
    have hpascal : (p ^ m - 1).choose j + (p ^ m - 1).choose (j + 1) = (p ^ m).choose (j + 1) := by
      have h1 := Nat.choose_succ_succ (p ^ m - 1) j
      have hpm : 1 ≤ p ^ m := pow_pos hp.pos m
      have hsucc : (p ^ m - 1).succ = p ^ m := by omega
      rw [hsucc] at h1
      exact h1.symm
    have hdvd : p ∣ (p ^ m).choose (j + 1) := prime_dvd_choose_pow hp (by omega) hj
    intro hcur
    rw [← hpascal] at hdvd
    exact hprev ((Nat.dvd_add_left hcur).mp hdvd)

lemma x1_ne_x2_of_isPrimePow {n k j : ℕ} (hn : 8 ≤ n) (hpp : IsPrimePow n)
    (hj : j < n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp, hm, hpm⟩ := hpp
  subst hpm
  intro heq
  have hdvd_rhs : p ∣ (p ^ m - 1 - k) * (k - 1) * (p ^ m).choose k :=
    dvd_mul_of_dvd_right (prime_dvd_choose_pow hp (by omega) (by omega)) _
  rw [← heq] at hdvd_rhs
  rcases hp.dvd_mul.mp hdvd_rhs with h1 | h2
  · have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    have hsub : p ∣ p ^ m - (p ^ m - 1) := Nat.dvd_sub hpm_dvd h1
    rw [show p ^ m - (p ^ m - 1) = 1 by omega] at hsub
    exact hp.not_dvd_one hsub
  · exact prime_not_dvd_choose_pow_sub_one hp hj h2

lemma x1_ne_x3_of_odd_isPrimePow {n k j : ℕ} (hn : 8 ≤ n) (hpp : IsPrimePow n)
    (hodd : ¬ 2 ∣ n) (hj : j < n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, m, hp, hm, hpm⟩ := hpp
  subst hpm
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    exact hodd (dvd_pow_self 2 (by omega))
  intro heq
  have hdvd_rhs : p ∣ (p ^ m - 2 - k) * (k - 1) * (k - 2) * (p ^ m).choose k :=
    dvd_mul_of_dvd_right (prime_dvd_choose_pow hp (by omega) (by omega)) _
  rw [← heq] at hdvd_rhs
  rcases hp.dvd_mul.mp hdvd_rhs with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
    · have hpm_dvd : p ∣ p ^ m := dvd_pow_self p (by omega)
      have hsub : p ∣ p ^ m - (p ^ m - 2) := Nat.dvd_sub hpm_dvd h2
      rw [show p ^ m - (p ^ m - 2) = 2 by omega] at hsub
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hsub)
  · exact prime_not_dvd_choose_pow_sub_one hp hj h3

lemma choose_step_le {m t : ℕ} (ht : 2 * (t + 1) ≤ m + 1) :
    m.choose t ≤ m.choose (t + 1) := by
  have h1 := succ_mul_choose_sub m t (by omega)
  have h2 : t + 1 ≤ m - t := by omega
  have h3 : (t + 1) * m.choose t ≤ (t + 1) * m.choose (t + 1) := by
    rw [h1]
    exact Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos t)

lemma choose_mono_half {m a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ m + 1) :
    m.choose a ≤ m.choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · exact (ih (by omega) (by omega)).trans (choose_step_le hb)

lemma choose_le_of_le_half_plus {n j k : ℕ} (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    (n - 1).choose j ≤ (n - 1).choose k := by
  by_cases h : 2 * k ≤ n - 1 + 1
  · exact choose_mono_half hjk h
  · omega

lemma choose_three_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    n.choose 3 ≤ n.choose k := by
  by_cases h : 2 * k ≤ n
  · exact choose_mono_half hk3 (by omega)
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_mono_half (by omega) (by omega)

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (m - 1), by rw [ht]; ring⟩
    · have : m - 1 = 2 * t := by omega
      exact ⟨m * t, by rw [this]; ring⟩
  exact Nat.mul_div_cancel' heven

lemma six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h1 := succ_mul_choose_sub n 2 (by omega)
  have h2 := two_mul_choose_two n
  have h3 : 6 * n.choose 3 = 2 * (3 * n.choose 3) := by ring
  rw [h3, h1]
  calc
    2 * ((n - 2) * n.choose 2) = (n - 2) * (2 * n.choose 2) := by ring
    _ = (n - 2) * (n * (n - 1)) := by rw [h2]
    _ = n * (n - 1) * (n - 2) := by ring

lemma x1_ne_x2_of_k_eq_2 {n j : ℕ} (hn : 8 ≤ n) (hj : 2 * j ≤ n - 1) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - 2) * (2 - 1) * n.choose 2 := by
  intro heq
  have h2 := congrArg (fun x => 2 * x) heq
  have hc2 := two_mul_choose_two n
  have h2' : 2 * (n - 1) * (n - 1).choose j = (n - 3) * (n * (n - 1)) := by
    calc
      2 * (n - 1) * (n - 1).choose j = 2 * ((n - 1) * (n - 1).choose j) := by ring
      _ = 2 * ((n - 1 - 2) * (2 - 1) * n.choose 2) := h2
      _ = (n - 3) * (2 * n.choose 2) := by
        rw [show n - 1 - 2 = n - 3 by omega, show 2 - 1 = 1 by rfl]; ring
      _ = (n - 3) * (n * (n - 1)) := by rw [hc2]
  have hcancel : 2 * (n - 1).choose j = n * (n - 3) := by
    have hpos : 0 < n - 1 := by omega
    have hmul : (n - 1) * (2 * (n - 1).choose j) = (n - 1) * (n * (n - 3)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  by_cases hj1 : j ≤ 1
  · have hle : (n - 1).choose j ≤ n - 1 := by
      interval_cases j
      · simp; omega
      · simp
    have hlt : 2 * (n - 1) < n * (n - 3) := by
      zify [show 3 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    omega
  · have hge : (n - 1).choose 2 ≤ (n - 1).choose j := choose_mono_half (by omega) (by omega)
    have hc2' := two_mul_choose_two (n - 1)
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at hc2'
    have hlt : n * (n - 3) < (n - 1) * (n - 2) := by
      zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    omega

lemma x1_ne_x2_of_j_le_k {n k j : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k)
    (hkhalf : 2 * k ≤ n) (hjk : j ≤ k) :
    (n - 1) * (n - 1).choose j ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  intro heq
  have hle : (n - 1).choose j ≤ (n - 1).choose k := choose_le_of_le_half_plus hjk hkhalf
  have hpos : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
  have hmul := congrArg (fun x => (n - k) * x) heq
  have hch := sub_mul_choose_eq n k (by omega)
  have hrhs : (n - k) * ((n - 1 - k) * (k - 1) * n.choose k) =
      (n - 1 - k) * (k - 1) * n * (n - 1).choose k := by
    calc
      (n - k) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * ((n - k) * n.choose k) := by ring
      _ = (n - 1 - k) * (k - 1) * (n * (n - 1).choose k) := by rw [hch]
      _ = (n - 1 - k) * (k - 1) * n * (n - 1).choose k := by ring
  have hlhs : (n - k) * ((n - 1) * (n - 1).choose j) ≤
      (n - k) * (n - 1) * (n - 1).choose k := by
    calc
      (n - k) * ((n - 1) * (n - 1).choose j)
          = (n - k) * (n - 1) * (n - 1).choose j := by ring
      _ ≤ (n - k) * (n - 1) * (n - 1).choose k := Nat.mul_le_mul_left _ hle
  rw [hrhs] at hmul
  have hstep1 : (n - k) * (n - 1) < (n - 1 - k) * 2 * n := by
    zify [show k ≤ n by omega, show 1 ≤ n by omega, show k ≤ n - 1 by omega]
    nlinarith
  have hstep2 : (n - 1 - k) * 2 * n ≤ (n - 1 - k) * (k - 1) * n := by
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left (n - 1 - k) (by omega))
  have hcoef : (n - k) * (n - 1) < (n - 1 - k) * (k - 1) * n := hstep1.trans_le hstep2
  have hstrict : (n - k) * (n - 1) * (n - 1).choose k <
      (n - 1 - k) * (k - 1) * n * (n - 1).choose k :=
    Nat.mul_lt_mul_of_pos_right hcoef hpos
  omega

lemma x1_ne_x2_of_j_eq_k_add_1 {n k : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k)
    (hkhalf : 2 * (k + 1) ≤ n - 1) :
    (n - 1) * (n - 1).choose (k + 1) ≠ (n - 1 - k) * (k - 1) * n.choose k := by
  intro heq
  have h1 := succ_mul_choose_sub (n - 1) k (by omega)
  have h2 := sub_mul_choose_eq n k (by omega)
  have hmul := congrArg (fun x => (k + 1) * (n - k) * x) heq
  have hlhs : (k + 1) * (n - k) * ((n - 1) * (n - 1).choose (k + 1)) =
      ((n - 1 - k) * (n - 1).choose k) * ((n - 1) * (n - k)) := by
    calc
      (k + 1) * (n - k) * ((n - 1) * (n - 1).choose (k + 1))
          = ((k + 1) * (n - 1).choose (k + 1)) * ((n - 1) * (n - k)) := by ring
      _ = ((n - 1 - k) * (n - 1).choose k) * ((n - 1) * (n - k)) := by rw [h1]
  have hrhs : (k + 1) * (n - k) * ((n - 1 - k) * (k - 1) * n.choose k) =
      ((n - 1 - k) * (n - 1).choose k) * ((k - 1) * (k + 1) * n) := by
    calc
      (k + 1) * (n - k) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * (k + 1) * ((n - k) * n.choose k) := by ring
      _ = (n - 1 - k) * (k - 1) * (k + 1) * (n * (n - 1).choose k) := by rw [h2]
      _ = ((n - 1 - k) * (n - 1).choose k) * ((k - 1) * (k + 1) * n) := by ring
  rw [hlhs, hrhs] at hmul
  have hpos : 0 < (n - 1 - k) * (n - 1).choose k :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hquad := Nat.eq_of_mul_eq_mul_left hpos hmul
  have hz : ((n : ℤ) - 1) * ((n : ℤ) - k) = ((k : ℤ) - 1) * ((k : ℤ) + 1) * (n : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hquad
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : k ≤ n),
               Nat.cast_sub (by omega : 1 ≤ k)] at this
    exact this
  have hdvd_z : (n : ℤ) ∣ (k : ℤ) := by
    refine ⟨((k : ℤ) - 1) * ((k : ℤ) + 1) - (n : ℤ) + (k : ℤ) + 1, ?_⟩
    linarith
  have hdvd : n ∣ k := Int.natCast_dvd_natCast.mp hdvd_z
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

lemma choose_ratio_prod {n k j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n - 1) :
    (n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t) =
      (n - 1).choose k * (∏ t ∈ Finset.Icc (k + 1) j, (n - t)) := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'
      simp
    · have hkj_le : k ≤ j := by omega
      have hjn' : j ≤ n - 1 := by omega
      have hprev := ih hkj_le hjn'
      rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ j + 1),
          Finset.prod_Icc_succ_top (by omega : k + 1 ≤ j + 1)]
      have hstep := succ_mul_choose_sub (n - 1) j (by omega)
      have hsub : n - 1 - j = n - (j + 1) := by omega
      rw [hsub] at hstep
      calc
        (n - 1).choose (j + 1) * ((∏ t ∈ Finset.Icc (k + 1) j, t) * (j + 1))
            = ((j + 1) * (n - 1).choose (j + 1)) * (∏ t ∈ Finset.Icc (k + 1) j, t) := by ring
        _ = ((n - (j + 1)) * (n - 1).choose j) * (∏ t ∈ Finset.Icc (k + 1) j, t) := by rw [hstep]
        _ = (n - (j + 1)) * ((n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
        _ = (n - (j + 1)) * ((n - 1).choose k * (∏ t ∈ Finset.Icc (k + 1) j, (n - t))) := by rw [hprev]
        _ = (n - 1).choose k * ((∏ t ∈ Finset.Icc (k + 1) j, (n - t)) * (n - (j + 1))) := by ring

lemma paseman_eq_of_x1_eq_x2 {n k j : ℕ} (hn : 8 ≤ n)
    (hkj : k + 2 ≤ j) (hjn : j ≤ n - 1)
    (heq : (n - 1) * (n - 1).choose j = (n - 1 - k) * (k - 1) * n.choose k) :
    (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t) =
      (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)) := by
  have hrat := choose_ratio_prod (by omega : k ≤ j) hjn
  have hch := sub_mul_choose_eq n k (by omega)
  have hpeel : (∏ t ∈ Finset.Icc (k + 1) j, (n - t)) =
      (n - 1 - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)) := by
    have hcons : Finset.Icc (k + 1) j = insert (k + 1) (Finset.Icc (k + 2) j) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (k + 2) j := by
      simp only [Finset.mem_Icc]; omega
    rw [hcons, Finset.prod_insert hnotmem, show n - (k + 1) = n - 1 - k by omega]
  rw [hpeel] at hrat
  have hmul := congrArg (fun x => (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * x) heq
  have hlhs : (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1) * (n - 1).choose j) =
      ((n - 1 - k) * (n - 1).choose k) *
        ((n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))) := by
    calc
      (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1) * (n - 1).choose j)
          = (n - 1) * (n - k) * ((n - 1).choose j * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
      _ = (n - 1) * (n - k) *
            ((n - 1).choose k * ((n - 1 - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t)))) := by
          rw [hrat]
      _ = ((n - 1 - k) * (n - 1).choose k) *
            ((n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))) := by ring
  have hrhs : (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1 - k) * (k - 1) * n.choose k) =
      ((n - 1 - k) * (n - 1).choose k) *
        ((k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by
    calc
      (n - k) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - 1 - k) * (k - 1) * n.choose k)
          = (n - 1 - k) * (k - 1) * (∏ t ∈ Finset.Icc (k + 1) j, t) * ((n - k) * n.choose k) := by
          ring
      _ = (n - 1 - k) * (k - 1) * (∏ t ∈ Finset.Icc (k + 1) j, t) * (n * (n - 1).choose k) := by
          rw [hch]
      _ = ((n - 1 - k) * (n - 1).choose k) *
            ((k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t)) := by ring
  rw [hlhs, hrhs] at hmul
  have hpos : 0 < (n - 1 - k) * (n - 1).choose k :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  exact (Nat.eq_of_mul_eq_mul_left hpos hmul).symm

lemma x1_ne_x3_of_j_le_1 {n k j : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3)
    (hj1 : j ≤ 1) :
    2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
  have hjle : (n - 1).choose j ≤ n - 1 := by
    interval_cases j
    · simp; omega
    · simp
  have hch3 : n.choose 3 ≤ n.choose k := choose_three_le hk3 hkn
  have hc3 := six_mul_choose_three n (by omega)
  have h1 : 1 ≤ n - 2 - k := by omega
  have h2 : 2 ≤ (k - 1) * (k - 2) := by
    have : 2 ≤ k - 1 := by omega
    have : 1 ≤ k - 2 := by omega
    nlinarith
  have hrhs : 2 * n.choose 3 ≤ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by
    calc
      2 * n.choose 3 ≤ 2 * n.choose k := Nat.mul_le_mul_left 2 hch3
      _ ≤ (n - 2 - k) * ((k - 1) * (k - 2)) * n.choose k := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n - 2 - k) * (k - 1) * (k - 2) * n.choose k := by ring
  have hstrict : 3 * (2 * (n - 2) * (n - 1).choose j) <
      3 * ((n - 2 - k) * (k - 1) * (k - 2) * n.choose k) := by
    have ha : 3 * (2 * (n - 2) * (n - 1).choose j) ≤ 6 * ((n - 1) * (n - 2)) := by
      have := Nat.mul_le_mul_left (6 * (n - 2)) hjle
      linarith
    have hb : n * ((n - 1) * (n - 2)) ≤ 3 * ((n - 2 - k) * (k - 1) * (k - 2) * n.choose k) := by
      have : n * ((n - 1) * (n - 2)) = 6 * n.choose 3 := by linarith
      linarith
    have hc : 6 * ((n - 1) * (n - 2)) < n * ((n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  omega

lemma x2_ne_x3_of_k2_eq_2 {n k₃ : ℕ} (hn : 8 ≤ n) (hk3 : 3 ≤ k₃) (hkn : k₃ ≤ n - 3) :
    2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2 ≠
      (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
  have hc2 := two_mul_choose_two n
  have hc3 := six_mul_choose_three n (by omega)
  have hlhs : 2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2 =
      (n - 3) * (n * (n - 1) * (n - 2)) := by
    calc
      2 * (n - 2) * (n - 1 - 2) * (2 - 1) * n.choose 2
          = (n - 2) * (n - 3) * (2 * n.choose 2) := by
            rw [show n - 1 - 2 = n - 3 by omega, show 2 - 1 = 1 by rfl]; ring
      _ = (n - 2) * (n - 3) * (n * (n - 1)) := by rw [hc2]
      _ = (n - 3) * (n * (n - 1) * (n - 2)) := by ring
  rw [hlhs]
  have hprod_pos : 0 < n * (n - 1) * (n - 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  by_cases h3 : k₃ = 3
  · subst h3
    intro heq
    have h3eq := congrArg (fun x => 3 * x) heq
    have hrhs3 : 3 * ((n - 1) * (n - 2 - 3) * (3 - 1) * (3 - 2) * n.choose 3) =
        (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) := by
      rw [show n - 2 - 3 = n - 5 by omega, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl]
      calc
        3 * ((n - 1) * (n - 5) * 2 * 1 * n.choose 3)
            = (n - 1) * (n - 5) * (6 * n.choose 3) := by ring
        _ = (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) := by rw [hc3]
    rw [hrhs3] at h3eq
    have hquad : 3 * (n - 3) < (n - 1) * (n - 5) := by
      zify [show 5 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    have hlt : 3 * (n - 3) * (n * (n - 1) * (n - 2)) <
        (n - 1) * (n - 5) * (n * (n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right hquad hprod_pos
    linarith
  · have hk4 : 4 ≤ k₃ := by omega
    have hch3 : n.choose 3 ≤ n.choose k₃ := choose_three_le hk3 hkn
    have h1 : 1 ≤ n - 2 - k₃ := by omega
    have h6 : 6 ≤ (k₃ - 1) * (k₃ - 2) := by
      have : 3 ≤ k₃ - 1 := by omega
      have : 2 ≤ k₃ - 2 := by omega
      nlinarith
    have hrhs : (n - 1) * (n * (n - 1) * (n - 2)) ≤
        (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      rw [← hc3]
      calc
        (n - 1) * (6 * n.choose 3)
            ≤ (n - 1) * (6 * n.choose k₃) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 hch3)
        _ = (n - 1) * 6 * n.choose k₃ := by ring
        _ ≤ (n - 1) * ((n - 2 - k₃) * ((k₃ - 1) * (k₃ - 2))) * n.choose k₃ := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          nlinarith
        _ = (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by ring
    have hlt : (n - 3) * (n * (n - 1) * (n - 2)) < (n - 1) * (n * (n - 1) * (n - 2)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hprod_pos
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338963.main := by
  intro h1 h2 h3 n hn i j hi hij hj
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hij_cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Pair (1, 2): X_1 ∩ X_2 = ∅
    rcases hxi with ⟨k₁, hk1l, hk1u, hx1⟩
    rcases hxj with ⟨k₂, hk2l, hk2u, hx2⟩
    rw [deg1_eq hk1l hk1u] at hx1
    have hmul := congrArg (fun z : ℚ => ((n - 1 : ℕ) : ℚ) * z) (hx1.symm.trans hx2)
    rw [deg2_mul hk2l hk2u] at hmul
    have hnat : (n - 1) * (n - 1).choose k₁ = (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ := by
      exact_mod_cast hmul
    obtain ⟨j₀, hj₀, hchj⟩ := choose_exists_half hk1u
    rw [hchj] at hnat
    have hsym_k2 : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
        (n - 1) * (n - 1).choose j₀ = (n - 1 - k) * (k - 1) * n.choose k := by
      by_cases hk2h : 2 * k₂ ≤ n
      · exact ⟨k₂, hk2l, hk2h, hnat⟩
      · refine ⟨n - k₂, by omega, by omega, ?_⟩
        rw [deg2_symm_nat hk2l hk2u]
        exact hnat
    obtain ⟨k, hk2, hkhalf, heq⟩ := hsym_k2
    by_cases hpp : IsPrimePow n
    · exact x1_ne_x2_of_isPrimePow hn hpp (by omega) hk2 (by omega) heq
    · by_cases hkeq2 : k = 2
      · subst hkeq2
        exact x1_ne_x2_of_k_eq_2 hn hj₀ heq
      · have hk3 : 3 ≤ k := by omega
        by_cases hjlek : j₀ ≤ k
        · exact x1_ne_x2_of_j_le_k hn hk3 hkhalf hjlek heq
        · by_cases hjeq : j₀ = k + 1
          · subst hjeq
            exact x1_ne_x2_of_j_eq_k_add_1 hn hk3 hj₀ heq
          · have hkj2 : k + 2 ≤ j₀ := by omega
            have hpas := paseman_eq_of_x1_eq_x2 hn hkj2 (by omega) heq
            obtain ⟨hnp,hmod⟩ := CharacterDegreeSieve.constraints_two hn (by omega) hk2 (by omega) heq
            exact h1 n k j₀ hn hpp hnp hmod hk3 hkj2 hj₀ hpas
  · -- Pair (1, 3): X_1 ∩ X_3 = ∅
    rcases hxi with ⟨k₁, hk1l, hk1u, hx1⟩
    rcases hxj with ⟨k₃, hk3l, hk3u, hx3⟩
    rw [deg1_eq hk1l hk1u] at hx1
    have hmul := congrArg (fun z : ℚ => ((2 * (n - 2) : ℕ) : ℚ) * z) (hx1.symm.trans hx3)
    rw [deg3_mul hk3l hk3u] at hmul
    have hnat : 2 * (n - 2) * (n - 1).choose k₁ =
        (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      exact_mod_cast hmul
    obtain ⟨j₀, hj₀, hchj⟩ := choose_exists_half hk1u
    rw [hchj] at hnat
    by_cases hoddpp : IsPrimePow n ∧ ¬ 2 ∣ n
    · exact x1_ne_x3_of_odd_isPrimePow hn hoddpp.1 hoddpp.2 (by omega) hk3l hk3u hnat
    · have hcond : ¬ IsPrimePow n ∨ 2 ∣ n := by tauto
      by_cases hj1 : j₀ ≤ 1
      · exact x1_ne_x3_of_j_le_1 hn hk3l hk3u hj1 hnat
      · obtain ⟨hnp,hmod⟩ := CharacterDegreeSieve.constraints_three hn (by omega) hk3l hk3u hnat
        exact h2 n k₃ j₀ hn hcond hnp hmod hk3l hk3u (by omega) hj₀ hnat
  · -- Pair (2, 3): X_2 ∩ X_3 = ∅
    rcases hxi with ⟨k₂, hk2l, hk2u, hx2⟩
    rcases hxj with ⟨k₃, hk3l, hk3u, hx3⟩
    have hlhs : ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * x =
        ((2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ : ℕ) : ℚ) := by
      rw [hx2, mul_assoc, deg2_mul hk2l hk2u]
      push_cast; ring
    have hrhs : ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) * x =
        (((n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ : ℕ) : ℚ) := by
      rw [hx3, show ((2 * (n - 2) : ℕ) : ℚ) * ((n - 1 : ℕ) : ℚ) *
          (((n : ℚ) - (3 : ℕ) + 1 - (k₃ : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k₃ : ℚ) *
            ((k₃ - 1).choose (3 - 1) : ℚ)) =
          ((n - 1 : ℕ) : ℚ) * (((2 * (n - 2) : ℕ) : ℚ) *
            (((n : ℚ) - (3 : ℕ) + 1 - (k₃ : ℚ)) / ((n : ℚ) - (3 : ℕ) + 1) * (n.choose k₃ : ℚ) *
              ((k₃ - 1).choose (3 - 1) : ℚ))) by ring, deg3_mul hk3l hk3u]
      push_cast; ring
    have hnat : 2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ =
        (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      have hq : ((2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ : ℕ) : ℚ) =
          (((n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ : ℕ) : ℚ) := by
        rw [← hlhs, ← hrhs]
      exact_mod_cast hq
    have hsym_k2 : ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
        2 * (n - 2) * (n - 1 - k) * (k - 1) * n.choose k =
          (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := by
      by_cases hk2h : 2 * k₂ ≤ n
      · exact ⟨k₂, hk2l, hk2h, hnat⟩
      · refine ⟨n - k₂, by omega, by omega, ?_⟩
        have hs := deg2_symm_nat hk2l hk2u
        calc
          2 * (n - 2) * (n - 1 - (n - k₂)) * (n - k₂ - 1) * n.choose (n - k₂)
              = 2 * (n - 2) * ((n - 1 - (n - k₂)) * (n - k₂ - 1) * n.choose (n - k₂)) := by ring
          _ = 2 * (n - 2) * ((n - 1 - k₂) * (k₂ - 1) * n.choose k₂) := by rw [hs]
          _ = 2 * (n - 2) * (n - 1 - k₂) * (k₂ - 1) * n.choose k₂ := by ring
          _ = (n - 1) * (n - 2 - k₃) * (k₃ - 1) * (k₃ - 2) * n.choose k₃ := hnat
    obtain ⟨k, hk2, hkhalf, heq⟩ := hsym_k2
    by_cases hkeq2 : k = 2
    · subst hkeq2
      exact x2_ne_x3_of_k2_eq_2 hn hk3l hk3u heq
    · apply h3 n k k₃ hn _ _ (by omega) hkhalf hk3l hk3u heq
      · intro p m a hp hp2 hm hmp ha hnm
        exact CharacterDegreeSieve.grid_23 hp hp2 ha hm hmp hnm hn hk2 (by omega) hk3l heq
      · intro p a hp hp2 ha hq hnm
        exact CharacterDegreeSieve.twice_plus_one_23 hp hp2 ha hnm hq hk2 (by omega) hk3l hk3u heq

end OMA.R_mo_338963_R2
