import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1
import Mathlib

/-! Formalization of Ying Zhang, arXiv:math/0606283, §§2–3.
The binary recursion implements the Farey-triple determinant argument;
strong descent proves coverage of normalized triples. -/



namespace HalfRoots

lemma split_power {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hy : ¬ p ∣ y) (hle : y ≤ x) (hpow : p ^ k ∣ x ^ 2 - y ^ 2) :
    p ^ k ∣ x - y ∨ p ^ k ∣ x + y := by
  let d := x - y
  have hd : x = y + d := by dsimp [d]; omega
  have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
    conv_lhs => rw [hd]
    have hsum : (y + d) ^ 2 = d * (x + y) + y ^ 2 := by rw [hd]; ring
    rw [hsum, Nat.add_sub_cancel]
  rw [hfac] at hpow
  by_cases hs : p ∣ x + y
  · have hnot : ¬ p ∣ x - y := by
      intro hdvd
      have hh := Nat.dvd_sub hs hdvd
      have hh' : x + y - (x - y) = 2 * y := by omega
      rw [hh'] at hh
      rcases hp.dvd_mul.mp hh with h2 | hy'
      · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
      · exact hy hy'
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hnot).pow_left k).dvd_of_dvd_mul_left hpow)
  · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hs).pow_left k).dvd_of_dvd_mul_right hpow)

lemma below_half_ordered {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hy : 0 < y) (hycop : ¬ p ∣ y) (hle : y ≤ x) (hx : 2 * x < p ^ k)
    (hmod : y ^ 2 ≡ x ^ 2 [MOD p ^ k]) : x = y := by
  have hh : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
  rcases split_power hp hp2 hycop hle ((Nat.modEq_iff_dvd' hh).mp hmod) with h | h
  · by_contra hne
    have hh := Nat.le_of_dvd (show 0 < x-y by omega) h
    omega
  · have hh := Nat.le_of_dvd (show 0 < x+y by omega) h
    omega

theorem below_half {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (hxp : ¬ p ∣ x) (hyp : ¬ p ∣ y)
    (hxhalf : 2*x < p^k) (hyhalf : 2*y < p^k)
    (hmod : x^2 ≡ y^2 [MOD p^k]) : x = y := by
  rcases le_total x y with h | h
  · exact (below_half_ordered hp hp2 hx hxp h hyhalf hmod).symm
  · exact below_half_ordered hp hp2 hy hyp h hxhalf hmod.symm

lemma below_half_twice_ordered {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hy : 0 < y) (hycop : ¬ p ∣ y) (hle : y ≤ x) (hx : 2 * x < 2 * p ^ k)
    (hxo : Odd x) (hyo : Odd y)
    (hmod : y ^ 2 ≡ x ^ 2 [MOD 2 * p ^ k]) : x = y := by
  have hdrop : p ^ k ∣ 2 * p ^ k := dvd_mul_left _ _
  have hh : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hle 2
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2 : ¬ p ∣ 2 := by
    intro hd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hc : (2 : ℕ).Coprime (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr h2).pow_left k).symm
  rcases hxo with ⟨rx, hrx⟩
  rcases hyo with ⟨ry, hry⟩
  rcases split_power hp hp2 hycop hle ((Nat.modEq_iff_dvd' hh).mp (hmod.of_dvd hdrop)) with h | h
  · have hdiv : 2 ∣ x - y := by omega
    have ht := hc.mul_dvd_of_dvd_of_dvd hdiv h
    by_contra hne
    have hlt := Nat.le_of_dvd (show 0 < x-y by omega) ht
    omega
  · have hdiv : 2 ∣ x + y := by omega
    have ht := hc.mul_dvd_of_dvd_of_dvd hdiv h
    have hlt := Nat.le_of_dvd (show 0 < x+y by omega) ht
    omega

theorem below_half_twice {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (hxp : ¬ p ∣ x) (hyp : ¬ p ∣ y)
    (hxo : Odd x) (hyo : Odd y)
    (hxhalf : 2*x < 2*p^k) (hyhalf : 2*y < 2*p^k)
    (hmod : x^2 ≡ y^2 [MOD 2*p^k]) : x = y := by
  rcases le_total x y with h | h
  · exact (below_half_twice_ordered hp hp2 hx hxp h hyhalf hyo hxo hmod).symm
  · exact below_half_twice_ordered hp hp2 hy hyp h hxhalf hxo hyo hmod.symm

lemma square_root_coprime_factor {p m x : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hx : m ∣ x^2 + 1) : ¬ p ∣ x := by
  intro hd
  have hc : p ∣ x^2 := by rw [pow_two]; exact hd.trans (dvd_mul_right x x)
  have he := Nat.dvd_sub (hpm.trans hx) hc
  simp only [Nat.add_sub_cancel_left] at he
  exact hp.not_dvd_one he

lemma root_square_congr {m x y : ℕ} (hx : m ∣ x^2 + 1) (hy : m ∣ y^2 + 1) :
    x^2 ≡ y^2 [MOD m] := by
  have hx0 : 0 ≡ x^2 + 1 [MOD m] := Nat.modEq_of_dvd' (Nat.zero_le _) (by simpa using hx)
  have hy0 : 0 ≡ y^2 + 1 [MOD m] := Nat.modEq_of_dvd' (Nat.zero_le _) (by simpa using hy)
  exact Nat.ModEq.add_left_cancel' 1 (by simpa [Nat.add_comm] using hx0.symm.trans hy0)

theorem root_unique_prime_power {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0)
    (hx : 0 < x) (hy : 0 < y)
    (hxhalf : 2*x < p^k) (hyhalf : 2*y < p^k)
    (hxroot : p^k ∣ x^2 + 1) (hyroot : p^k ∣ y^2 + 1) : x = y := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have hpm : p ∣ p^(j+1) := by rw [pow_succ]; exact dvd_mul_left _ _
  exact below_half hp hp2 hx hy (square_root_coprime_factor hp hpm hxroot)
    (square_root_coprime_factor hp hpm hyroot) hxhalf hyhalf (root_square_congr hxroot hyroot)

theorem root_unique_twice_prime_power {p k x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0)
    (hx : 0 < x) (hy : 0 < y)
    (hxhalf : 2*x < 2*p^k) (hyhalf : 2*y < 2*p^k)
    (hxroot : 2*p^k ∣ x^2 + 1) (hyroot : 2*p^k ∣ y^2 + 1) : x = y := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hpm : p ∣ 2*p^(j+1) := by rw [pow_succ,← mul_assoc]; exact dvd_mul_left _ _
  have hx2 := square_root_coprime_factor Nat.prime_two (dvd_mul_right 2 (p^(j+1))) hxroot
  have hy2 := square_root_coprime_factor Nat.prime_two (dvd_mul_right 2 (p^(j+1))) hyroot
  have hxo : Odd x := by exact ⟨x/2, by omega⟩
  have hyo : Odd y := by exact ⟨y/2, by omega⟩
  exact below_half_twice hp hp2 hx hy (square_root_coprime_factor hp hpm hxroot)
    (square_root_coprime_factor hp hpm hyroot) hxo hyo hxhalf hyhalf (root_square_congr hxroot hyroot)

/-- Equation (8) from Zhang, without assuming the modulus is a prime power. -/
theorem root_of_markov_ratio {a b c u : ℕ} (h : a^2 + b^2 + c^2 = 3*a*b*c)
    (hc : c.Coprime a) (hu : a*u ≡ b [MOD c]) : c ∣ u^2 + 1 := by
  have hdiv : c ∣ a^2 + b^2 := by
    have hc' : c ∣ a^2 + b^2 + c^2 := h.symm ▸ dvd_mul_left c _
    have hcc : c ∣ c^2 := by rw [pow_two]; exact dvd_mul_left c _
    simpa using Nat.dvd_sub hc' hcc
  have hcon : 0 ≡ b^2 + a^2 [MOD c] :=
    Nat.modEq_of_dvd' (Nat.zero_le _) (by simpa [Nat.add_comm] using hdiv)
  have hcon' := hcon.trans ((hu.pow 2).add_right (a^2)).symm
  have hd : c ∣ (a*u)^2 + a^2 := by simpa using hcon'.dvd'
  have he : (a*u)^2 + a^2 = a^2 * (u^2+1) := by ring
  exact (hc.pow_right 2).dvd_of_dvd_mul_left (he ▸ hd)

end HalfRoots


namespace MarkovDeterminants

structure Vertex where
  mass : ℤ
  root : ℤ

def det (x y : Vertex) : ℤ := y.root * x.mass - x.root * y.mass
def markov (a b c : Vertex) : Prop :=
  a.mass^2 + b.mass^2 + c.mass^2 = 3*a.mass*b.mass*c.mass
def jump (x y z : Vertex) : Vertex :=
  ⟨3*x.mass*y.mass-z.mass, 3*x.mass*y.root-z.root⟩

lemma jump_markov_left (a b c : Vertex) (h : markov a b c) :
    markov a (jump a b c) b := by
  dsimp [markov,jump] at *
  nlinarith
lemma jump_markov_right (a b c : Vertex) (h : markov a b c) :
    markov b (jump c b a) c := by
  dsimp [markov,jump] at *
  nlinarith

lemma jump_pos (a b c : Vertex) (ha : 0 < a.mass) (hc : 0 < c.mass)
    (h : markov a b c) : 0 < (jump a b c).mass := by
  have he : c.mass * (jump a b c).mass = a.mass^2 + b.mass^2 := by
    dsimp [markov,jump] at *
    nlinarith
  have hp : 0 < a.mass^2 + b.mass^2 := by nlinarith
  exact pos_of_mul_pos_right (he.symm ▸ hp) hc.le

lemma outer_det (a b c : Vertex) (hb : 0 < b.mass) (hm : markov a b c)
    (hab : det a b = c.mass) (hbc : det b c = a.mass) :
    det a c = 3*a.mass*c.mass-b.mass := by
  have he : b.mass * det a c = a.mass^2 + c.mass^2 := by
    unfold det at *
    linear_combination a.mass * hbc + c.mass * hab
  have hf : b.mass * (3*a.mass*c.mass-b.mass) = a.mass^2+c.mass^2 := by
    unfold markov at hm
    linear_combination -hm
  exact mul_left_cancel₀ (ne_of_gt hb) (he.trans hf.symm)

theorem jump_det_left (a b c : Vertex) (hb : 0 < b.mass) (hm : markov a b c)
    (hab : det a b = c.mass) (hbc : det b c = a.mass) :
    det a (jump a b c) = b.mass ∧ det (jump a b c) b = a.mass := by
  have hac := outer_det a b c hb hm hab hbc
  unfold det jump at *
  constructor
  · linear_combination 3*a.mass*hab - hac
  · linear_combination hbc

theorem jump_det_right (a b c : Vertex) (hb : 0 < b.mass) (hm : markov a b c)
    (hab : det a b = c.mass) (hbc : det b c = a.mass) :
    det b (jump c b a) = c.mass ∧ det (jump c b a) c = b.mass := by
  have hac := outer_det a b c hb hm hab hbc
  unfold det jump at *
  constructor
  · linear_combination hab
  · linear_combination 3*c.mass*hbc - hac

theorem ratio_strict (a b : Vertex) (ha : 0 < a.mass) (hb : 0 < b.mass)
    (h : 0 < det a b) : (a.root : ℚ) / a.mass < (b.root : ℚ) / b.mass := by
  rw [div_lt_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  unfold det at h
  exact_mod_cast (show a.root * b.mass < b.root * a.mass by omega)


structure Triple where
  l : Vertex
  m : Vertex
  r : Vertex

def ratio (x : Vertex) : ℚ := (x.root : ℚ) / x.mass

def Good (t : Triple) : Prop :=
  0 < t.l.mass ∧ 0 < t.m.mass ∧ 0 < t.r.mass ∧
  markov t.l t.m t.r ∧ det t.l t.m = t.r.mass ∧ det t.m t.r = t.l.mass

def left (t : Triple) : Triple := ⟨t.l, jump t.l t.m t.r, t.m⟩
def right (t : Triple) : Triple := ⟨t.m, jump t.r t.m t.l, t.r⟩

lemma left_good {t : Triple} (h : Good t) : Good (left t) := by
  obtain ⟨hl, hm, hr, hq, hlm, hmr⟩ := h
  obtain ⟨h1,h2⟩ := jump_det_left t.l t.m t.r hm hq hlm hmr
  exact ⟨hl, jump_pos t.l t.m t.r hl hr hq, hm, jump_markov_left t.l t.m t.r hq, h1, h2⟩

lemma right_good {t : Triple} (h : Good t) : Good (right t) := by
  obtain ⟨hl, hm, hr, hq, hlm, hmr⟩ := h
  obtain ⟨h1,h2⟩ := jump_det_right t.l t.m t.r hm hq hlm hmr
  have hm' : markov t.r t.m t.l := by
    unfold markov at *
    linear_combination hq
  exact ⟨hm, jump_pos t.r t.m t.l hr hl hm', hr, jump_markov_right t.l t.m t.r hq, h1, h2⟩

lemma order {t : Triple} (h : Good t) : ratio t.l < ratio t.m ∧ ratio t.m < ratio t.r := by
  obtain ⟨hl, hm, hr, _, h1, h2⟩ := h
  exact ⟨ratio_strict t.l t.m hl hm (h1.symm ▸ hr), ratio_strict t.m t.r hm hr (h2.symm ▸ hl)⟩

def walk (t : Triple) : List Bool → Triple
  | [] => t
  | false :: p => walk (left t) p
  | true :: p => walk (right t) p

lemma walk_good {t : Triple} (h : Good t) (p : List Bool) : Good (walk t p) := by
  induction p generalizing t with
  | nil => exact h
  | cons b p ih =>
    cases b
    · exact ih (left_good h)
    · exact ih (right_good h)

lemma walk_between {t : Triple} (h : Good t) (p : List Bool) :
    ratio t.l < ratio (walk t p).m ∧ ratio (walk t p).m < ratio t.r := by
  induction p generalizing t with
  | nil => exact order h
  | cons b p ih =>
    cases b
    · obtain ⟨hl, hr⟩ := ih (left_good h)
      exact ⟨hl, hr.trans (order h).2⟩
    · obtain ⟨hl, hr⟩ := ih (right_good h)
      exact ⟨(order h).1.trans hl, hr⟩

theorem walk_ratio_injective {t : Triple} (h : Good t) :
    Function.Injective (fun p : List Bool => ratio (walk t p).m) := by
  intro p
  induction p generalizing t with
  | nil =>
    intro q he
    cases q with
    | nil => rfl
    | cons b q =>
      cases b
      · exact False.elim ((walk_between (left_good h) q).2.ne he.symm)
      · exact False.elim ((walk_between (right_good h) q).1.ne he)
  | cons b p ih =>
    intro q he
    cases q with
    | nil =>
      cases b
      · exact False.elim ((walk_between (left_good h) p).2.ne he)
      · exact False.elim ((walk_between (right_good h) p).1.ne he.symm)
    | cons c q =>
      cases b <;> cases c
      · exact congrArg (List.cons false) (ih (left_good h) he)
      · exact False.elim (((walk_between (left_good h) p).2.trans
          (walk_between (right_good h) q).1).ne he)
      · exact False.elim (((walk_between (left_good h) q).2.trans
          (walk_between (right_good h) p).1).ne he.symm)
      · exact congrArg (List.cons true) (ih (right_good h) he)

def seed : Triple := ⟨⟨1,0⟩, ⟨5,2⟩, ⟨2,1⟩⟩

theorem seed_good : Good seed := by norm_num [Good,seed,markov,det]

theorem seed_half (p : List Bool) :
    0 < ratio (walk seed p).m ∧ ratio (walk seed p).m < 1 / 2 := by
  simpa [ratio, seed] using walk_between seed_good p

end MarkovDeterminants


namespace MarkovDeterminants

def equation (a b c : ℤ) : Prop := a^2+b^2+c^2=3*a*b*c

lemma descend {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hb : 2 < b)
    (hbc : b ≤ c) (h : equation a b c) :
    let d := 3*a*b-c
    0 < d ∧ d < b ∧ b < c ∧ equation a d b := by
  dsimp
  have he : a^2 + (2-3*a)*b^2 < 0 := by
    have hs : a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b by omega)]
    by_cases h1 : a = 1
    · subst a
      nlinarith [mul_pos (show 0 < b-1 by omega) (show 0 < b+1 by omega)]
    · have h2 : 2 ≤ a := by omega
      nlinarith [mul_nonneg (show 0 ≤ 3*a-6 by omega) (sq_nonneg b),
        mul_pos (show 0 < b by omega) (show 0 < b by omega)]
  have heq : (b-c)*(b-(3*a*b-c)) = a^2+(2-3*a)*b^2 := by
    unfold equation at h
    linear_combination -h
  have hp : c*(3*a*b-c) = a^2+b^2 := by
    unfold equation at h
    linear_combination -h
  have hcp : 0 < c := by omega
  have hd : 0 < 3*a*b-c :=
    pos_of_mul_pos_right (hp.symm ▸ (by nlinarith : 0 < a^2+b^2)) hcp.le
  have hlt : b < c := by
    by_contra hn
    have heq' : b=c := by omega
    rw [heq',sub_self,zero_mul] at heq
    rw [heq'] at he
    linarith
  have hdb : 3*a*b-c < b := by
    by_contra hn
    have hh := mul_nonneg_of_nonpos_of_nonpos (show b-c ≤ 0 by omega)
      (show b-(3*a*b-c) ≤ 0 by omega)
    rw [heq] at hh
    linarith
  refine ⟨hd,hdb,hlt,?_⟩
  unfold equation at *
  linear_combination h

lemma walk_append (t : Triple) (p q : List Bool) :
    walk t (p ++ q) = walk (walk t p) q := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih _

def HasMasses (a b c : ℤ) (t : Triple) : Prop :=
  t.m.mass = c ∧ ((t.l.mass = a ∧ t.r.mass = b) ∨ (t.l.mass = b ∧ t.r.mass = a))

lemma extend_mass {a b c d : ℤ} {t : Triple} (hm : HasMasses a d b t)
    (he : d = 3*a*b-c) : ∃ bit, HasMasses a b c (walk t [bit]) := by
  obtain ⟨htm, (⟨hl,hr⟩ | ⟨hl,hr⟩)⟩ := hm
  · refine ⟨false, ?_⟩
    change HasMasses a b c (left t)
    exact ⟨by simp [left,jump,hl,hr,htm,he], Or.inl ⟨hl,htm⟩⟩
  · refine ⟨true, ?_⟩
    change HasMasses a b c (right t)
    exact ⟨by simp [right,jump,hl,hr,htm,he], Or.inr ⟨htm,hr⟩⟩

lemma swap_ends {a b c : ℤ} {t : Triple} (h : HasMasses a b c t) :
    HasMasses b a c t := ⟨h.1,h.2.symm⟩

theorem every_normalized {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 2 < c) (h : equation a b c) :
    ∃ p, HasMasses a b c (walk seed p) := by
  have aux : ∀ (n : ℕ) (a b c : ℤ), c.toNat = n → 0 < a → a ≤ b → b ≤ c →
      2 < c → equation a b c → ∃ p, HasMasses a b c (walk seed p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hn ha hab hbc hc h
      by_cases hh : b ≤ 2
      · have hb1 : 0 < b := by omega
        have ha2 : a ≤ 2 := by omega
        have hc12 : c ≤ 12 := by
          unfold equation at h
          have hp : 3*a*b*c ≤ 12*c := by
            have hprod : a*b ≤ (2:ℤ)*2 := mul_le_mul ha2 hh (by omega) (by omega)
            exact mul_le_mul_of_nonneg_right (by linarith) (by omega)
          by_contra! hgt
          nlinarith [mul_pos (show 0 < c-12 by omega) (show 0 < c by omega),
            sq_nonneg a, sq_nonneg b]
        refine ⟨[],?_⟩
        interval_cases a <;> interval_cases b <;> interval_cases c <;>
          (norm_num [equation] at h <;> norm_num [HasMasses,walk,seed])
      · let d := 3*a*b-c
        have hd := descend ha hab (by omega : 2 < b) hbc h
        have hn' : b.toNat < n := by omega
        have hp : ∃ p, HasMasses a d b (walk seed p) := by
          rcases le_total a d with had | hda
          · exact ih b.toNat hn' a d b rfl ha had hd.2.1.le (by omega) hd.2.2.2
          · have he : equation d a b := by
              have he := hd.2.2.2
              unfold equation at *
              linear_combination he
            obtain ⟨p,hp⟩ := ih b.toNat hn' d a b rfl hd.1 hda hab (by omega) he
            exact ⟨p, swap_ends hp⟩
        obtain ⟨p,hp⟩ := hp
        obtain ⟨bit,hbit⟩ := extend_mass hp (show d = 3*a*b-c from rfl)
        exact ⟨p ++ [bit], (walk_append seed p [bit]).symm ▸ hbit⟩
  exact aux c.toNat a b c rfl ha hab hbc hc h

end MarkovDeterminants


namespace MarkovDeterminants

lemma walk_root (p : List Bool) {a b c : ℕ}
    (hm : HasMasses (a : ℤ) (b : ℤ) (c : ℤ) (walk seed p))
    (hca : c.Coprime a) (hcb : c.Coprime b) :
    let u := (walk seed p).m.root.toNat
    0 < u ∧ 2*u < c ∧ c ∣ u^2+1 := by
  dsimp
  let t := walk seed p
  change 0 < t.m.root.toNat ∧ 2 * t.m.root.toNat < c ∧ c ∣ t.m.root.toNat^2+1
  have ht : Good t := walk_good seed_good p
  have hh : 0 < ratio t.m ∧ ratio t.m < 1 / 2 := seed_half p
  have hmassq : 0 < (t.m.mass : ℚ) := by exact_mod_cast ht.2.1
  have hrootq : (0 : ℚ) < t.m.root := by
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h hmassq.le)) hh.1
  have hr : 0 < t.m.root := by exact_mod_cast hrootq
  have hu : (t.m.root.toNat : ℤ) = t.m.root := Int.toNat_of_nonneg hr.le
  have hhalfq : (t.m.root : ℚ) < (1/2 : ℚ) * t.m.mass :=
    (div_lt_iff₀ hmassq).mp hh.2
  have hhalf : 2*t.m.root < t.m.mass := by exact_mod_cast (show (2:ℚ)*t.m.root < t.m.mass by linarith)
  change HasMasses (a : ℤ) (b : ℤ) (c : ℤ) t at hm
  obtain ⟨hc, (⟨hl,hr'⟩ | ⟨hl,hr'⟩)⟩ := hm
  all_goals
    refine ⟨by omega, by omega, ?_⟩
    have he := ht.2.2.2.2.1
    have hmark := ht.2.2.2.1
    unfold det at he
    unfold markov at hmark
    rw [hl,hr',hc] at he hmark
  · have hm' : a*t.m.root.toNat ≡ b [MOD c] := by
      rw [Nat.modEq_iff_dvd, Nat.cast_mul, hu]
      exact ⟨-t.l.root, by linear_combination -he⟩
    have h' : a^2+b^2+c^2=3*a*b*c := by
      exact_mod_cast (show (a:ℤ)^2+b^2+c^2=3*a*b*c by linear_combination hmark)
    exact HalfRoots.root_of_markov_ratio h' hca hm'
  · have hm' : b*t.m.root.toNat ≡ a [MOD c] := by
      rw [Nat.modEq_iff_dvd, Nat.cast_mul, hu]
      exact ⟨-t.l.root, by linear_combination -he⟩
    have h' : b^2+a^2+c^2=3*b*a*c := by
      exact_mod_cast (show (b:ℤ)^2+a^2+c^2=3*b*a*c by linear_combination hmark)
    exact HalfRoots.root_of_markov_ratio h' hcb hm'

theorem known_unique {a b a' b' c : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (ha' : 0 < a') (hab' : a' ≤ b') (hbc' : b' ≤ c)
    (h : a^2+b^2+c^2=3*a*b*c) (h' : a'^2+b'^2+c^2=3*a'*b'*c)
    (hca : c.Coprime a) (hcb : c.Coprime b) (hca' : c.Coprime a') (hcb' : c.Coprime b')
    (hroot : ∀ x y : ℕ, 0 < x → 0 < y → 2*x<c → 2*y<c →
      c ∣ x^2+1 → c ∣ y^2+1 → x=y) : a = a' ∧ b = b' := by
  by_cases hc : 2 < c
  · obtain ⟨p,hp⟩ := every_normalized
      (show (0:ℤ) < a by exact_mod_cast ha) (show (a:ℤ) ≤ b by exact_mod_cast hab)
      (show (b:ℤ) ≤ c by exact_mod_cast hbc) (show (2:ℤ) < c by exact_mod_cast hc)
      (show equation a b c by unfold equation; exact_mod_cast h)
    obtain ⟨q,hq⟩ := every_normalized
      (show (0:ℤ) < a' by exact_mod_cast ha') (show (a':ℤ) ≤ b' by exact_mod_cast hab')
      (show (b':ℤ) ≤ c by exact_mod_cast hbc') (show (2:ℤ) < c by exact_mod_cast hc)
      (show equation a' b' c by unfold equation; exact_mod_cast h')
    obtain ⟨hp0, hph, hpr⟩ := walk_root p hp hca hcb
    obtain ⟨hq0, hqh, hqr⟩ := walk_root q hq hca' hcb'
    have hroots := hroot _ _ hp0 hq0 hph hqh hpr hqr
    have hr : (walk seed p).m.root = (walk seed q).m.root := by omega
    have hmass : (walk seed p).m.mass = (walk seed q).m.mass := hp.1.trans hq.1.symm
    have he : p=q := walk_ratio_injective seed_good (by simp [ratio, hr, hmass])
    subst q
    rcases hp.2 with ⟨ha0,hb0⟩ | ⟨ha0,hb0⟩ <;>
      rcases hq.2 with ⟨ha1,hb1⟩ | ⟨ha1,hb1⟩ <;> omega
  · have all_one : ∀ x y : ℕ, 0 < x → x ≤ y → y ≤ c →
        x^2+y^2+c^2=3*x*y*c → x=1 ∧ y=1 := by
      intro x y hx hxy hy he
      have hc' : c ≤ 2 := by omega
      interval_cases c <;> interval_cases y <;> interval_cases x <;>
        (norm_num at he <;> norm_num)
    obtain ⟨rfl,rfl⟩ := all_one a b ha hab hbc h
    obtain ⟨rfl,rfl⟩ := all_one a' b' ha' hab' hbc' h'
    exact ⟨rfl,rfl⟩

theorem odd_case_roots {c : ℕ} (hodd : Odd c) (hcard : c.primeFactors.card = 1) :
    ∀ x y : ℕ, 0 < x → 0 < y → 2*x<c → 2*y<c →
      c ∣ x^2+1 → c ∣ y^2+1 → x=y := by
  obtain ⟨p,k,hp,hk,rfl⟩ :=
    (isPrimePow_nat_iff c).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have h2 : 2 ∣ 2^k := by
      obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
      rw [pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨r, hr⟩ := hodd
    omega
  exact fun _ _ => HalfRoots.root_unique_prime_power hp hp2 hk.ne'

theorem twice_case_roots {c : ℕ} (heven : Even c) (hfour : c % 4 ≠ 0)
    (hcard : (c.primeFactors.erase 2).card = 1) :
    ∀ x y : ℕ, 0 < x → 0 < y → 2*x<c → 2*y<c →
      c ∣ x^2+1 → c ∣ y^2+1 → x=y := by
  obtain ⟨r,hr⟩ := heven
  have hc : c = 2*r := by omega
  have hnr : r ≠ 0 := by omega
  have hndvd : ¬ 2 ∣ r := by omega
  have hmem : 2 ∉ r.primeFactors := by
    intro h
    exact hndvd (Nat.dvd_of_mem_primeFactors h)
  have hset : c.primeFactors.erase 2 = r.primeFactors := by
    rw [hc, Nat.primeFactors_mul (by decide) hnr, Nat.Prime.primeFactors Nat.prime_two]
    ext p
    by_cases h : p = 2
    · subst p
      simp [hmem]
    · simp [h]
  rw [hset] at hcard
  obtain ⟨p,k,hp,hk,hr'⟩ :=
    (isPrimePow_nat_iff r).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    apply hndvd
    rw [← hr']
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
    rw [pow_succ]
    exact dvd_mul_left _ _
  rw [hc, ← hr']
  exact fun _ _ => HalfRoots.root_unique_twice_prime_power hp hp2 hk.ne'


def Primitive (t : Triple) : Prop :=
  ∀ d : ℤ, d ∣ t.l.mass → d ∣ t.m.mass → d ∣ t.r.mass → d ∣ (1 : ℤ)

lemma primitive_left {t : Triple} (h : Primitive t) : Primitive (left t) := by
  intro d hl hm hr
  change d ∣ t.l.mass at hl
  change d ∣ 3*t.l.mass*t.m.mass-t.r.mass at hm
  change d ∣ t.m.mass at hr
  have hv : d ∣ 3*t.l.mass*t.m.mass := dvd_mul_of_dvd_right hr _
  have he := Int.dvd_sub hv hm
  apply h d hl hr _
  convert he using 1; ring

lemma primitive_right {t : Triple} (h : Primitive t) : Primitive (right t) := by
  intro d hl hm hr
  change d ∣ t.m.mass at hl
  change d ∣ 3*t.r.mass*t.m.mass-t.l.mass at hm
  change d ∣ t.r.mass at hr
  have hv : d ∣ 3*t.r.mass*t.m.mass := dvd_mul_of_dvd_right hl _
  have he := Int.dvd_sub hv hm
  apply h d _ hl hr
  convert he using 1; ring

lemma primitive_walk {t : Triple} (h : Primitive t) (p : List Bool) :
    Primitive (walk t p) := by
  induction p generalizing t with
  | nil => exact h
  | cons b p ih =>
    cases b
    · exact ih (primitive_left h)
    · exact ih (primitive_right h)

lemma coprime_masses {p : List Bool} {a b c : ℕ}
    (h : HasMasses (a : ℤ) (b : ℤ) (c : ℤ) (walk seed p)) :
    c.Coprime a ∧ c.Coprime b := by
  let t := walk seed p
  have hh : Primitive t := primitive_walk (fun _ hl _ _ => hl) p
  have hg : Good t := walk_good seed_good p
  have hc : t.m.mass = c := h.1
  have clear_l : ∀ m : ℕ, t.l.mass = m → c.Coprime m := by
    intro m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := c.gcd m
    have hd1 : (d:ℤ) ∣ t.l.mass := hm.symm ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c m)
    have hd2 : (d:ℤ) ∣ t.m.mass := hc.symm ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c m)
    have hd3 : (d:ℤ) ∣ t.r.mass := hg.2.2.2.2.1 ▸
      Int.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (hh d hd1 hd2 hd3))
  have clear_r : ∀ m : ℕ, t.r.mass = m → c.Coprime m := by
    intro m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := c.gcd m
    have hd3 : (d:ℤ) ∣ t.r.mass := hm.symm ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c m)
    have hd2 : (d:ℤ) ∣ t.m.mass := hc.symm ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c m)
    have hd1 : (d:ℤ) ∣ t.l.mass := hg.2.2.2.2.2 ▸
      Int.dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd3 _)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (hh d hd1 hd2 hd3))
  rcases h.2 with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact ⟨clear_l a hl, clear_r b hr⟩
  · exact ⟨clear_r a hr, clear_l b hl⟩

theorem normalized_unique_of_roots {a b a' b' c : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (ha' : 0 < a') (hab' : a' ≤ b') (hbc' : b' ≤ c)
    (h : a^2+b^2+c^2=3*a*b*c) (h' : a'^2+b'^2+c^2=3*a'*b'*c)
    (hroot : ∀ x y : ℕ, 0 < x → 0 < y → 2*x<c → 2*y<c →
      c ∣ x^2+1 → c ∣ y^2+1 → x=y) : a = a' ∧ b = b' := by
  have general : ∀ x y : ℕ, 0<x → x≤y → y≤c → x^2+y^2+c^2=3*x*y*c →
      c.Coprime x ∧ c.Coprime y := by
    intro x y hx hxy hy he
    by_cases hc : 2<c
    · obtain ⟨p,hp⟩ := every_normalized
        (show (0:ℤ) < x by exact_mod_cast hx) (show (x:ℤ) ≤ y by exact_mod_cast hxy)
        (show (y:ℤ) ≤ c by exact_mod_cast hy) (show (2:ℤ) < c by exact_mod_cast hc)
        (show equation x y c by unfold equation; exact_mod_cast he)
      exact coprime_masses hp
    · have hsmall : c ≤ 2 := by omega
      interval_cases c <;> interval_cases y <;> interval_cases x <;>
        (norm_num at he <;> decide)
  obtain ⟨hc1,hc2⟩ := general a b ha hab hbc h
  obtain ⟨hc3,hc4⟩ := general a' b' ha' hab' hbc' h'
  exact known_unique ha hab hbc ha' hab' hbc' h h' hc1 hc2 hc3 hc4 hroot


def SortedMarkov (a b c : ℕ) : Prop :=
  0<a ∧ a≤b ∧ b≤c ∧ a^2+b^2+c^2=3*a*b*c

theorem normalized_unique_odd_prime_power :
    ∀ a b c a' b' : ℕ, SortedMarkov a b c → SortedMarkov a' b' c →
      Odd c → c.primeFactors.card=1 → a=a' ∧ b=b' := by
  intro a b c a' b' h h' ho hp
  obtain ⟨ha,hab,hbc,he⟩ := h
  obtain ⟨ha',hab',hbc',he'⟩ := h'
  exact normalized_unique_of_roots ha hab hbc ha' hab' hbc' he he' (odd_case_roots ho hp)

theorem normalized_unique_twice_prime_power :
    ∀ a b c a' b' : ℕ, SortedMarkov a b c → SortedMarkov a' b' c →
      Even c → c % 4 ≠ 0 → (c.primeFactors.erase 2).card=1 → a=a' ∧ b=b' := by
  intro a b c a' b' h h' heven h4 hp
  obtain ⟨ha,hab,hbc,he⟩ := h
  obtain ⟨ha',hab',hbc',he'⟩ := h'
  exact normalized_unique_of_roots ha hab hbc ha' hab' hbc' he he' (twice_case_roots heven h4 hp)

end MarkovDeterminants


theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H2 := by
  exact MarkovDeterminants.normalized_unique_twice_prime_power
