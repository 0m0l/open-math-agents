import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2
import Mathlib

/-! Bounds on passing exponents in an odd prime tower. -/

namespace Erdos1052H3

/- The expansion forest and its deficit estimates are from
Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H2.R1.H2. -/
abbrev Info := ℕ × Multiset ℕ

/-- Expand an odd prime through (q+1)/2 and one factor of two. Record a new terminal exponent exactly when the child contains only twos. -/
def step (q : ℕ) (prev : ∀ r, r < q → Info) : Info :=
  if h : 3 ≤ q then
    let child : Info := ((((q+1)/2).primeFactorsList.attach).map fun r =>
      prev r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega)).sum
    (child.1 + 1, if child.2 = 0 then {child.1 + 1} else child.2)
  else (1, 0)

def label : ℕ → Info := Nat.lt_wfRel.wf.fix step

def info (n : ℕ) : Info := (n.primeFactorsList.map label).sum

theorem info_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    info (a*b) = info a + info b := by
  unfold info
  rw [((Nat.perm_primeFactorsList_mul ha hb).map label).sum_eq]
  simp

@[simp] theorem info_one : info 1 = 0 := by simp [info]

theorem info_prime {q : ℕ} (hq : q.Prime) : info q = label q := by
  simp [info, Nat.primeFactorsList_prime hq]

@[simp] theorem info_two : info 2 = (1,0) := by
  rw [info_prime Nat.prime_two]
  unfold label
  rw [WellFounded.fix_eq]
  rfl

theorem info_odd {q : ℕ} (hq : q.Prime) (h : 3 ≤ q) :
    info q = ((info ((q+1)/2)).1+1,
      if (info ((q+1)/2)).2 = 0 then {(info ((q+1)/2)).1+1} else (info ((q+1)/2)).2) := by
  rw [info_prime hq]
  conv_lhs => unfold label; rw [WellFounded.fix_eq]
  simp only [step, dif_pos h, List.attach_map_val]
  rfl

def mass (n : ℕ) : ℕ := 2 ^ (info n).1

@[simp] theorem mass_one : mass 1 = 1 := by simp [mass]
@[simp] theorem mass_two : mass 2 = 2 := by simp [mass]
theorem mass_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass (a*b) = mass a * mass b := by simp [mass,info_mul ha hb,pow_add]
theorem mass_pos (n : ℕ) : 0 < mass n := by simp [mass]

def deficit (n : ℕ) : ℚ := 1 - (n : ℚ)/(mass n : ℚ)
def cost (k : ℕ) : ℚ := 2 / ((2:ℚ)^k - 2)
def budget (s : Multiset ℕ) : ℚ := (s.map cost).sum

/-- The lower bound detects each terminal. The upper bound reserves a reciprocal at the root to pay for the next expansion. -/
structure Bounds (n : ℕ) : Prop where
  le_mass : n ≤ mass n
  empty : (info n).2 = 0 → n = mass n
  prime : ∀ k ∈ (info n).2, k.Prime
  lower : ∀ k ∈ (info n).2, 1/(2:ℚ)^k ≤ deficit n
  upper : (info n).2 ≠ 0 → deficit n + 1/((n:ℚ)-1) ≤ budget (info n).2



theorem deficit_nonneg {n : ℕ} (hn : n ≤ mass n) : 0 ≤ deficit n := by
  have hm : (0:ℚ) < mass n := by exact_mod_cast mass_pos n
  simp only [deficit, sub_nonneg]
  exact (div_le_one hm).2 (by exact_mod_cast hn)

theorem deficit_mul_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    deficit (a*b) = deficit a + (a:ℚ)/mass a * deficit b := by
  simp [deficit,mass_mul ha hb, Nat.cast_mul, div_eq_mul_inv]
  ring

theorem deficit_left {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≤ mass b) :
    deficit a ≤ deficit (a*b) := by
  rw [deficit_mul_eq ha hb]
  have := deficit_nonneg h
  apply le_add_of_nonneg_right
  positivity

theorem bounds_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (A : Bounds a) (B : Bounds b) :
    Bounds (a*b) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hi := info_mul ha0 hb0
  have hm := mass_mul ha0 hb0
  have hbgt (n : ℕ) (H : Bounds n) : deficit n ≤ budget (info n).2 := by
    by_cases he : (info n).2 = 0
    · have hn := H.empty he
      have : (mass n : ℚ) ≠ 0 := by exact_mod_cast (mass_pos n).ne'
      simp only [he,budget,Multiset.map_zero,Multiset.sum_zero,deficit]
      nth_rw 1 [hn]
      simp [this]
    · have := H.upper he
      have h1 : 1 ≤ n := by
        by_contra! hh
        have : n = 0 := by omega
        simp [this,info] at he
      have h1' : (1:ℚ) ≤ n := by exact_mod_cast h1
      have : 0 ≤ 1/((n:ℚ)-1) := by positivity
      linarith
  have hD : deficit (a*b) ≤ deficit a + deficit b := by
    rw [deficit_mul_eq ha0 hb0]
    have hv := deficit_nonneg A.le_mass
    have hw := deficit_nonneg B.le_mass
    unfold deficit at hv
    nlinarith [mul_nonneg hv hw]
  refine ⟨by rw [hm]; exact Nat.mul_le_mul A.le_mass B.le_mass, ?_, ?_, ?_, ?_⟩
  · simp only [hi, Prod.snd_add, add_eq_zero, hm]
    rintro ⟨h₁,h₂⟩
    rw [← A.empty h₁, ← B.empty h₂]
  · simp only [hi, Prod.snd_add, Multiset.mem_add]
    exact fun k h => h.elim (A.prime k) (B.prime k)
  · simp only [hi, Prod.snd_add, Multiset.mem_add]
    intro k h
    rcases h with h|h
    · exact (A.lower k h).trans (deficit_left ha0 hb0 B.le_mass)
    · rw [Nat.mul_comm]
      exact (B.lower k h).trans (deficit_left hb0 ha0 A.le_mass)
  · simp only [hi, Prod.snd_add]
    intro h
    have hsum : budget ((info a).2 + (info b).2) = budget (info a).2 + budget (info b).2 := by
      simp [budget]
    rw [hsum]
    have hden (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
        1/((x:ℚ)*y-1) ≤ 1/((x:ℚ)-1) := by
      have hx' : (2:ℚ) ≤ x := by exact_mod_cast hx
      have hy' : (2:ℚ) ≤ y := by exact_mod_cast hy
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith [mul_nonneg (show (0:ℚ) ≤ x by positivity) (show (0:ℚ) ≤ y-1 by linarith)]
    push_cast
    by_cases he : (info a).2 = 0
    · have := B.upper (fun hh => h (by simp [he,hh]))
      have := hbgt a A
      have := hden b a hb ha
      rw [mul_comm (b:ℚ)] at this
      linarith
    · have := A.upper he
      have := hbgt b B
      have := hden a b ha hb
      linarith

theorem bounds_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (A : Bounds ((q+1)/2)) : Bounds q := by
  let a := (q+1)/2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hqa : q+1 = 2*a := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
    dsimp [a]; omega
  have hi := info_odd hq hq3
  change info q = ((info a).1+1, if (info a).2 = 0 then {(info a).1+1} else (info a).2) at hi
  have hm : mass q = 2*mass a := by simp [mass,hi,pow_succ,mul_comm]
  have haM : a ≤ mass a := A.le_mass
  have hle : q ≤ mass q := by omega
  have hp : (0:ℚ) < mass a := by exact_mod_cast mass_pos a
  have hqa' : (q:ℚ)+1 = 2*a := by exact_mod_cast hqa
  have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hd : deficit q = deficit a + 1/(2*(mass a:ℚ)) := by
    simp only [deficit,hm,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    nlinarith
  by_cases he : (info a).2 = 0
  · let k := (info a).1+1
    have hleaves : (info q).2 = {k} := by simp [hi,he,k]
    have hap : a = mass a := A.empty he
    have hmq : mass q = q+1 := by omega
    have hpow : 2^k = q+1 := by simpa [mass,hi,k] using hmq
    have hpow' : (2:ℚ)^k = (q:ℚ)+1 := by exact_mod_cast hpow
    have hq' : (3:ℚ) ≤ q := by exact_mod_cast hq3
    have hpk : k.Prime := Nat.Prime.of_mersenne (by simpa [mersenne,hpow] using hq)
    have hd' : deficit q = 1/((q:ℚ)+1) := by
      simp only [deficit,hmq,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    refine ⟨hle, by simp [hleaves], ?_, ?_, ?_⟩
    · simpa [hleaves] using hpk
    · simp [hleaves,hpow',hd']
    · intro _
      simp only [hleaves,budget,Multiset.map_singleton,Multiset.sum_singleton,cost,hpow',hd']
      have h₁ : 0 < (q:ℚ)-1 := by linarith
      have h₂ : 0 < (q:ℚ)+1 := by linarith
      have h₃ : (q:ℚ)+1-2 = q-1 := by ring
      rw [h₃]
      have := one_div_le_one_div_of_le h₁ (show (q:ℚ)-1 ≤ q+1 by linarith)
      simp only [div_eq_mul_inv] at *
      linarith
  · have hleaves : (info q).2 = (info a).2 := by simp [hi,he]
    refine ⟨hle, by simp [hleaves,he], by simpa [hleaves] using A.prime, ?_, ?_⟩
    · intro k hk
      have hlow := A.lower k (hleaves ▸ hk)
      rw [hd]
      linarith [show (0:ℚ) ≤ 1/(2*(mass a:ℚ)) by positivity]
    · intro _
      rw [hd,hleaves]
      have hbudget := A.upper he
      have ham' : (a:ℚ) ≤ mass a := by exact_mod_cast haM
      have hden : (q:ℚ)-1 = 2*((a:ℚ)-1) := by linarith
      have hfrac : 1/(2*(mass a:ℚ)) ≤ 1/(2*((a:ℚ)-1)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [hden]
      have hsum : 1/(2*((a:ℚ)-1)) + 1/(2*((a:ℚ)-1)) = 1/((a:ℚ)-1) := by field_simp; ring
      linarith

theorem bounds (n : ℕ) (h : 0 < n) : Bounds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; constructor <;> simp [deficit,budget]
    have h2 : 2 ≤ n := by omega
    by_cases hp : n.Prime
    · by_cases ht : n = 2
      · subst n; constructor <;> simp [deficit,budget]
      · apply bounds_prime hp (by omega)
        apply ih <;> omega
    · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq h2).1 hp
      subst n
      have ha2 : 2 ≤ a := by by_contra! hh; interval_cases a <;> simp_all
      have hb2 : 2 ≤ b := by by_contra! hh; interval_cases b <;> simp_all
      apply bounds_mul ha2 hb2
      · apply ih _ (by nlinarith) (by omega)
      · apply ih _ (by nlinarith) (by omega)



theorem cost_le {k : ℕ} (hk : 4 ≤ k) : cost k ≤ (5:ℚ)/(2*2^k) := by
  have h : (16:ℚ) ≤ 2^k := (show (2:ℚ)^4 ≤ 2^k from pow_le_pow_right₀ (by norm_num) hk)
  unfold cost
  apply (div_le_div_iff₀ (by linarith) (by positivity)).2
  linarith

/- The level and consecutive quotient identities are from
Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H2.R1.H2. -/
def level (a p i : ℕ) := (2^(a*p^i)+1)/(2^a+1)

theorem level_eq {p : ℕ} (ho : Odd p) (a i : ℕ) :
    (2^a+1)*level a p i = 2^(a*p^i)+1 := by
  have h : 2^a+1 ∣ 2^(a*p^i)+1 := by
    simpa [pow_mul] using (ho.pow (n := i)).nat_add_dvd_pow_add_pow (2^a) 1
  exact Nat.mul_div_cancel' h

theorem level_pos {p : ℕ} (ho : Odd p) (a i : ℕ) : 0 < level a p i := by
  have hh := level_eq ho a i
  by_contra! h
  have hz : level a p i = 0 := Nat.eq_zero_of_le_zero h
  rw [hz, Nat.mul_zero] at hh
  exact Nat.noConfusion hh

/-- Each consecutive quotient is an integer strictly between two powers of two. -/
theorem layer_exists {p : ℕ} (ho : Odd p) (hp : 2 ≤ p) (a i : ℕ) :
    ∃ l : ℕ, (2^(a*p^i)+1)*l = 2^(a*p^i)*2^((a*p^i)*(p-1))+1 ∧
      level a p (i+1) = level a p i * l := by
  let m := a*p^i
  let A := 2^m
  have hdvd : A+1 ∣ A^p+1 := by simpa using ho.nat_add_dvd_pow_add_pow A 1
  obtain ⟨l,hl⟩ := hdvd
  have hpow : A^p = A*2^(m*(p-1)) := by
    change (2^m)^p = 2^m*2^(m*(p-1))
    rw [← pow_mul, ← pow_add]
    congr 1
    have he : p = 1+(p-1) := by omega
    calc m*p = m*(1+(p-1)) := congrArg (m*·) he
         _ = _ := by ring
  have hs : 2^(a*p^(i+1)) = A^p := by simp [A,m,pow_succ p i,← pow_mul,Nat.mul_assoc]
  refine ⟨l, ?_, ?_⟩
  · change (A+1)*l = A*2^(m*(p-1))+1
    rw [← hl,hpow]
  · have h₁ := level_eq ho a i
    have h₂ := level_eq ho a (i+1)
    change (2^a+1)*level a p i = A+1 at h₁
    rw [hs,hl,← h₁,Nat.mul_assoc] at h₂
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^a)) h₂

/-- The budget of distinct terminal exponents has a geometric tail. -/
theorem budget_tail {s : Multiset ℕ} (hs : s.Nodup) {u : ℕ} (hu : 4 ≤ u)
    (hmin : ∀ t ∈ s, u ≤ t) : budget s ≤ (5 : ℚ) / 2^u := by
  suffices h : ∀ S : Finset ℕ, ∀ v : ℕ, 4 ≤ v →
      (∀ t ∈ S, v ≤ t) → ∑ t ∈ S, cost t ≤ (5 : ℚ) / 2^v by
    exact h ⟨s, hs⟩ u hu hmin
  intro S
  induction S using Finset.induction_on_min with
  | empty => intro v _ _; simp; positivity
  | insert t S hlt ih =>
    intro v hv h
    have hvt := h t (Finset.mem_insert_self _ _)
    have h4 : 4 ≤ t := hv.trans hvt
    have hS := ih (t+1) (by omega) (fun j hj => hlt j hj)
    have hnot : t ∉ S := fun ht => (lt_irrefl t) (hlt t ht)
    rw [Finset.sum_insert hnot]
    refine (add_le_add (cost_le h4) hS).trans ?_
    rw [pow_succ]
    calc
      (5 : ℚ)/(2*2^t) + 5/(2^t*2) = 5/2^t := by ring
      _ ≤ 5/2^v := by
        gcongr
        norm_num

/-- A common Euler period makes two consecutive candidate exponents composite. -/
theorem two_composites {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (ho : Odd p) (N : ℕ) :
    ∃ i, N ≤ i ∧ ¬ (a*p^i+1).Prime ∧ ¬ (a*p^i+2).Prime := by
  let D := (a*p+1)*(a*p+2)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨v, hv⟩ := ho
    omega
  have hc : p.Coprime D := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_mul_right_add_right p 1 a).2 (by simp)
    · apply (Nat.coprime_mul_right_add_right p 2 a).2
      exact (hp.coprime_iff_not_dvd).2 (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)
  have hD : 0 < D := by dsimp [D]; positivity
  let t := D.totient * (N+1)
  have ht : N+1 ≤ t := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hD)
  have he : p^t ≡ 1 [MOD D] := by
    simpa [t, pow_mul] using (Nat.ModEq.pow_totient hc).pow (N+1)
  have hpow : p < p^(t+1) := by
    simpa using (Nat.pow_lt_pow_right (by omega : 1 < p) (by omega : 1 < t+1))
  have composite (b : ℕ) (hb : a*p+b ∣ D) : ¬ (a*p^(t+1)+b).Prime := by
    have hmod : a*p^(t+1)+b ≡ a*p+b [MOD a*p+b] := by
      simpa [pow_succ] using (((he.of_dvd hb).mul_right p).mul_left a).add_right b
    have hdvd : a*p+b ∣ a*p^(t+1)+b :=
      Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have hlt : a*p+b < a*p^(t+1)+b :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hpow ha) _
    have hgt : 1 < a*p+b := by nlinarith
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
  exact ⟨t+1, by omega, composite 1 (dvd_mul_right _ _), composite 2 (dvd_mul_left _ _)⟩

/-- The given weights recover the mass and dominate the counts of Mersenne terminals.
An odd mark larger than the input cannot occur. -/
theorem weight_bounds (W : ℕ → ℕ → ℕ)
    (hone : ∀ r, W r 1 = 0)
    (hmul : ∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b)
    (htwo : ∀ r, W r 2 = if r = 2 then 1 else 0)
    (hprime : ∀ r q, q.Prime → 3 ≤ q →
      W r q = (if q = r then 1 else 0) + W r (1+q))
    (n : ℕ) (hn : 0 < n) :
    W 2 n = (info n).1 ∧
    (∀ t ∈ (info n).2, (2^t-1).Prime ∧ (info n).2.count t ≤ W (2^t-1) n) ∧
    (∀ r, n < r → W r n = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    by_cases h2 : n = 2
    · subst n
      refine ⟨by simp [htwo], by simp, ?_⟩
      intro r hr
      simp [htwo, show r ≠ 2 by omega]
    have hn3 : 3 ≤ n := by omega
    by_cases hp : n.Prime
    · let a := (n+1)/2
      have ha : 0 < a := by dsimp [a]; omega
      have hqa : 1+n = 2*a := by
        obtain ⟨j, hj⟩ := hp.odd_of_ne_two h2
        dsimp [a]
        omega
      obtain ⟨hmass, hcount, hzero⟩ := ih a (by dsimp [a]; omega) ha
      have hrec (r : ℕ) : W r n =
          (if n = r then 1 else 0) + (if r = 2 then 1 else 0) + W r a := by
        rw [hprime r n hp hn3, hqa, hmul _ _ _ (by decide) ha, htwo, Nat.add_assoc]
      rw [info_odd hp hn3]
      refine ⟨by simp [hrec 2, h2, hmass, a, Nat.add_comm], ?_, ?_⟩
      · intro t ht
        change t ∈ (if (info a).2 = 0 then {(info a).1+1} else (info a).2) at ht
        change (2^t-1).Prime ∧
          (if (info a).2 = 0 then {(info a).1+1} else (info a).2).count t ≤ _
        rw [hrec]
        by_cases he : (info a).2 = 0
        · rw [if_pos he] at ht ⊢
          have hte := Multiset.mem_singleton.mp ht
          have hm := (bounds a ha).empty he
          have heq : n = 2^t-1 := by
            rw [hte, pow_succ]
            change n = mass a * 2 - 1
            omega
          refine ⟨heq ▸ hp, ?_⟩
          rw [if_pos heq]
          simp [hte]
          omega
        · rw [if_neg he] at ht ⊢
          exact ⟨(hcount t ht).1, (hcount t ht).2.trans (Nat.le_add_left _ _)⟩
      · intro r hr
        rw [hrec, if_neg (by omega), if_neg (by omega), hzero r (by dsimp [a]; omega)]
    · obtain ⟨a,b,ha,hb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).1 hp
      have ha2 : 2 ≤ a := by by_contra! hh; interval_cases a <;> simp_all
      have hb2 : 2 ≤ b := by by_contra! hh; interval_cases b <;> simp_all
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      obtain ⟨hma, hca, hza⟩ := ih a (by nlinarith) ha0
      obtain ⟨hmb, hcb, hzb⟩ := ih b (by nlinarith) hb0
      rw [info_mul ha0.ne' hb0.ne']
      refine ⟨by simp [hmul _ _ _ ha0 hb0, hma, hmb], ?_, ?_⟩
      · intro t ht
        simp only [Prod.snd_add, Multiset.mem_add] at ht
        simp only [Prod.snd_add, Multiset.count_add, hmul _ _ _ ha0 hb0]
        have hle (s : Multiset ℕ) (w : ℕ) (h : t ∈ s → s.count t ≤ w) :
            s.count t ≤ w := by
          by_cases hm : t ∈ s
          · exact h hm
          · simp [Multiset.count_eq_zero.mpr hm]
        exact ⟨ht.elim (fun h => (hca t h).1) (fun h => (hcb t h).1),
          Nat.add_le_add (hle _ _ (fun h => (hca t h).2)) (hle _ _ (fun h => (hcb t h).2))⟩
      · intro r hr
        rw [hmul _ _ _ ha0 hb0, hza r (by nlinarith), hzb r (by nlinarith)]

/-- A layer at one of the selected exponents costs at least twice its size. -/
theorem layer_doubles {m d l : ℕ} (hm : 5 ≤ m) (hd : m ≤ d)
    (h₁ : ¬ (m+1).Prime) (h₂ : ¬ (m+2).Prime)
    (he : (2^m+1)*l = 2^m*2^d+1)
    (distinct : (∀ t ∈ (info l).2, m < t) → (info l).2.Nodup) :
    2*l ≤ mass l := by
  let a := 2^m
  let b := 2^d
  change (a+1)*l = a*b+1 at he
  have ha : 32 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hab : a ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hl : 0 < l := by
    by_contra! h
    have hz : l = 0 := by omega
    simp [hz] at he
  have hb : b < 2*l := by nlinarith
  have H := bounds l hl
  by_contra! h
  have hmass : mass l = b := by
    have hdom := H.le_mass
    rcases lt_trichotomy (info l).1 d with hlt | heq | hgt
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show (info l).1+1 ≤ d by omega)
      rw [pow_succ] at hpow
      change mass l * 2 ≤ b at hpow
      omega
    · simp [mass, heq, b]
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ (info l).1 by omega)
      rw [pow_succ] at hpow
      change b * 2 ≤ mass l at hpow
      have hlb : l ≤ b := by nlinarith
      omega
  have ha' : (32 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hap : (0 : ℚ) < a := by linarith
  have hbp : (0 : ℚ) < b := by linarith
  have he' : ((a : ℚ)+1)*l = a*b+1 := by exact_mod_cast he
  have hD : deficit l = ((b : ℚ)-1)/(((a : ℚ)+1)*b) := by
    simp only [deficit, hmass]
    field_simp
    nlinarith
  have hsmall : deficit l < 1/(a : ℚ) := by
    rw [hD, div_lt_div_iff₀ (by positivity) hap]
    nlinarith
  have hlarge : (5 : ℚ)/(8*a) < deficit l := by
    rw [hD, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (a : ℚ)-32 by linarith)
      (show (0 : ℚ) ≤ (b : ℚ)-32 by linarith)]
  have hmin (t : ℕ) (ht : t ∈ (info l).2) : m < t := by
    have hlow := (H.lower t ht).trans_lt hsmall
    by_contra! htm
    have hpow : (2 : ℚ)^t ≤ a := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) htm
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hpow)) hlow
  have htail := budget_tail (distinct hmin) (u := m+3) (by omega) (by
    intro t ht
    have := hmin t ht
    have ht₁ : t ≠ m+1 := fun e => h₁ (e ▸ H.prime t ht)
    have ht₂ : t ≠ m+2 := fun e => h₂ (e ▸ H.prime t ht)
    omega)
  have hnon : (info l).2 ≠ 0 := by
    intro hz
    have heq := H.empty hz
    have hne : (mass l : ℚ) ≠ 0 := by exact_mod_cast (mass_pos l).ne'
    have hzero : deficit l = 0 := by unfold deficit; nth_rw 1 [heq]; simp [hne]
    rw [hzero] at hlarge
    exact (not_lt_of_ge (by positivity : (0 : ℚ) ≤ 5/(8*a))) hlarge
  have hupper := H.upper hnon
  have hl' : (1 : ℚ) ≤ l := by exact_mod_cast hl
  have hnonneg : 0 ≤ 1/((l : ℚ)-1) := by positivity
  have hcast : (2 : ℚ)^m = a := by dsimp [a]; norm_cast
  rw [pow_add, hcast, show (2 : ℚ)^3 = 8 by norm_num, mul_comm (a : ℚ) 8] at htail
  linarith

end Erdos1052H3

open Erdos1052H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2.H3 := by
  classical
  intro W hone hmul htwo hprime c hc _ k P p hp ho
  let a := (2 : ℕ)^k
  let X := level a p
  let Pass (i : ℕ) := mass (X i) ≤ 2*mass c*X i ∧
    ∀ r, r.Prime → 3 ≤ r → W r (X i) ≤ 1 + W r c
  have ha : 0 < a := by dsimp [a]; positivity
  have hpos (i : ℕ) : 0 < X i := level_pos ho a i
  have Wbounds (n : ℕ) (hn : 0 < n) := weight_bounds W hone hmul htwo hprime n hn
  have hmass (n : ℕ) (hn : 0 < n) : 2^W 2 n = mass n := by
    rw [(Wbounds n hn).1, mass]
  have hPass (i : ℕ) : P (p^i) ↔ Pass i := by
    change (2^W 2 (X i) ≤ 2*2^W 2 c*X i ∧ _) ↔ _
    rw [hmass _ (hpos i), hmass _ hc.pos]
    rfl
  suffices h : ∃ E, ∀ e, Pass e → e ≤ E by
    obtain ⟨E, hE⟩ := h
    exact ⟨E, fun e he => hE e ((hPass e).mp he)⟩
  have hdiv {i j : ℕ} (hij : i ≤ j) : X i ∣ X j := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j _ ih =>
      obtain ⟨l, _, hstep⟩ := layer_exists ho hp.two_le a j
      exact ih.trans ⟨l, hstep⟩
  have descend {i j : ℕ} (hij : i ≤ j) (hj : Pass j) : Pass i := by
    obtain ⟨l, hl⟩ := hdiv hij
    have hl0 : 0 < l := Nat.pos_of_ne_zero (fun e => by simpa [hl, e] using hpos j)
    obtain ⟨hf, hg⟩ := hj
    rw [hl, mass_mul (hpos i).ne' hl0.ne', ← Nat.mul_assoc] at hf
    refine ⟨Nat.le_of_mul_le_mul_right ?_ hl0, ?_⟩
    · exact (Nat.mul_le_mul_left _ (bounds l hl0).le_mass).trans hf
    · intro r hr hr3
      specialize hg r hr hr3
      rw [hl, hmul r _ _ (hpos i) hl0] at hg
      exact (Nat.le_add_right _ _).trans hg
  by_contra h
  push Not at h
  have hall (i : ℕ) : Pass i := by
    obtain ⟨j, hj, hij⟩ := h i
    exact descend (by omega) hj
  have grow (j : ℕ) : ∃ i, 2^j * X i ≤ mass (X i) := by
    induction j with
    | zero => exact ⟨0, by simpa using (bounds _ (hpos 0)).le_mass⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨i, hi, h₁, h₂⟩ := two_composites ha hp ho (s+c+5)
      have carry (v : ℕ) (hsv : s ≤ v) : 2^j * X v ≤ mass (X v) := by
        induction v, hsv using Nat.le_induction with
        | base => exact hs
        | succ v _ ih =>
          obtain ⟨l, _, hstep⟩ := layer_exists ho hp.two_le a v
          change X (v+1) = X v * l at hstep
          have hl : 0 < l := Nat.pos_of_ne_zero (fun e => by simpa [hstep, e] using hpos (v+1))
          rw [hstep, mass_mul (hpos v).ne' hl.ne', ← Nat.mul_assoc]
          exact Nat.mul_le_mul ih (bounds l hl).le_mass
      have hbound := carry i (by omega)
      let m := a*p^i
      have hm : c+5 ≤ m := by
        have hpow : i < p^i := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
        have hle := Nat.le_mul_of_pos_left (p^i) ha
        dsimp [m]
        omega
      obtain ⟨l, he, hstep⟩ := layer_exists ho hp.two_le a i
      change X (i+1) = X i * l at hstep
      have hl : 0 < l := Nat.pos_of_ne_zero (fun e => by simpa [hstep, e] using hpos (i+1))
      have hgain : 2*l ≤ mass l := by
        apply layer_doubles (m := m) (d := m*(p-1)) (by omega)
          (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)) h₁ h₂ he
        intro hmin
        apply Multiset.nodup_iff_count_le_one.2
        intro t
        by_cases ht : t ∈ (info l).2
        · obtain ⟨hprime, hcount⟩ := (Wbounds l hl).2.1 t ht
          have hmt := hmin t ht
          have hpow := Nat.lt_two_pow_self (n := t)
          have hlt : c < 2^t-1 := by omega
          have hzero := (Wbounds c hc.pos).2.2 (2^t-1) hlt
          have h3 : 3 ≤ 2^t-1 := by omega
          have hb := (hall (i+1)).2 _ hprime h3
          rw [hzero, hstep, hmul _ _ _ (hpos i) hl] at hb
          omega
        · simp [Multiset.count_eq_zero.mpr ht]
      refine ⟨i+1, ?_⟩
      rw [hstep, mass_mul (hpos i).ne' hl.ne', pow_succ]
      calc
        2^j*2*(X i*l) = (2^j*X i)*(2*l) := by ring
        _ ≤ _ := Nat.mul_le_mul hbound hgain
  let j := 2*mass c+1
  obtain ⟨i, hi⟩ := grow j
  have hb := Nat.le_of_mul_le_mul_right (hi.trans (hall i).1) (hpos i)
  have hj := Nat.lt_two_pow_self (n := j)
  dsimp [j] at *
  omega
