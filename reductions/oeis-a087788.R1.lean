import OMAStatements.S_oeis_a087788
import Mathlib

-- Reduction oeis-a087788.R1
-- Credit: @para1lel
/-!
# Three-prime Carmichael numbers by normalized triples

For p < q < r, divide their predecessors by the common gcd g to get a,b,c.
Korselt forces pairwise coprimality and fixes g modulo d = abc. The bijection
`count_eq` is exact. Replacing the product by g³d and removing the first
positive residue change the count at fixed a,b,c by at most one in either
direction. H1 asks for the fixed-progression prime-tuple limit, with a
positive coefficient only for Chernick's triple.

For g > d the quotient g/d is a positive, injective index. Above the cutoff
d > log(X)^18 the spacing bound alone gives a summable majorant d^(-7/6)
after normalization. H2 is the upper-bound sieve needed below the cutoff.

For the first residue with g⁴ ≥ d³ we have (g³d)⁴ ≥ d¹³. The negative
moment of order 5/16 therefore costs at most d^(-65/64), again summable.
H3 concerns only the remaining small residues and does not require primes.
Dominated convergence gives the leading constant as the sum of the local
limits. All three analytic inputs are left open.
-/
namespace OMA.R_oeis_a087788_R1
open Finset OMA.S_oeis_a087788

open Filter
open scoped Classical

/-- A prime-tuple asymptotic on each fixed progression. Only the Chernick
shape (1,2,3) requires a strictly positive leading coefficient. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ∃ L : ℝ, (a = 1 → b = 2 → c = 3 → 0 < L) ∧
    Tendsto (fun X : ℕ =>
      (↑((Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card : ℝ) *
        (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ))) atTop (nhds L)

/-- A uniform upper-bound sieve, needed only for small coefficients. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ a b c : ℕ, 0 < a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    (↑(a*b*c) : ℝ) ≤ Real.log X ^ 18 →
    (↑((Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
        (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card : ℝ) *
      (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ C / (↑(a*b*c) : ℝ)^(7/6:ℝ)

/-- A negative moment only for small simultaneous residues. There are no
prime tests here. Each inner sum has at most one term. -/
def H3 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1/3 ∧ Summable (fun v : ℕ × ℕ × ℕ =>
    let (a,b,c) := v
    ∑ g ∈ (Icc 1 (a*b*c)).filter (fun g =>
      0 < a ∧ a < b ∧ b < c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)),
      if g^4 < (a*b*c)^3 then ((↑(g^3*(a*b*c)) : ℝ)^s)⁻¹ else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a212843.lean#L75-L111 (via LTS Wiki)
-- Adapted from @Volkopat, using the given prime and its coprime cofactor directly.
theorem predecessor {p m N : ℕ} (hp : p.Prime) (co : p.Coprime m) (e : p*m = N)
    (h : ∀ a : ℕ, a.Coprime N → a^(N-1) ≡ 1 [MOD N]) : p-1 ∣ N-1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let r := (g : ZMod p).val
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder co r 1
  have hcast : (a : ZMod p) = (g : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff a r p).mpr ha]
    exact ZMod.natCast_zmod_val _
  have ap : a.Coprime p := (ZMod.isUnit_iff_coprime a p).mp (hcast.symm ▸ g.isUnit)
  have am : a.Coprime m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hb]; exact Nat.coprime_one_left m
  have hpN : p ∣ N := ⟨m,e.symm⟩
  have he := (h a (e ▸ ap.mul_right am)).of_dvd hpN
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← hcast, ← Nat.cast_pow]
  simpa using (ZMod.natCast_eq_natCast_iff (a^(N-1)) 1 p).mpr he

private theorem tests {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) :
    (∀ a : ℕ, a.Coprime (p*q*r) → a^(p*q*r-1) ≡ 1 [MOD p*q*r]) ↔
    p-1 ∣ p*q*r-1 ∧ q-1 ∣ p*q*r-1 ∧ r-1 ∣ p*q*r-1 := by
  have hpq := (Nat.coprime_primes hp hq).mpr pq.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have hqr := (Nat.coprime_primes hq hr).mpr qr.ne
  constructor
  · intro h
    exact ⟨predecessor hp (hpq.mul_right hpr) (by ring) h,
      predecessor hq (hpq.symm.mul_right hqr) (by ring) h,
      predecessor hr (hpr.symm.mul_right hqr.symm) (by ring) h⟩
  · rintro ⟨u,v,w⟩ x hx
    have aux {d : ℕ} (prime : d.Prime) (hd : d ∣ p*q*r) (exp : d-1 ∣ p*q*r-1) :
        x^(p*q*r-1) ≡ 1 [MOD d] := by
      obtain ⟨t,ht⟩ := exp
      rw [ht,pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one prime (hx.of_dvd_right hd)).pow t
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hpr.mul_left hqr)).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨aux hp (by simp [mul_assoc]) u,
        aux hq (dvd_mul_of_dvd_left (dvd_mul_left ..) _) v⟩,aux hr (dvd_mul_left ..) w⟩

private theorem strip_iff {g a b c : ℕ} (hg : 0 < g) :
    g*a ∣ (g*a+1)*(g*b+1)*(g*c+1)-1 ↔ a ∣ g*(b*c)+(b+c) := by
  have he : (g*a+1)*(g*b+1)*(g*c+1)-1 =
      g*a*((g*b+1)*(g*c+1)) + g*(g*(b*c)+(b+c)) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]
    ring
  rw [he, Nat.dvd_add_right (dvd_mul_right _ _), Nat.mul_dvd_mul_iff_left hg]
private theorem remove_common {g a b c : ℕ} (h : a ∣ g*(b*c)+(b+c))
    (hg : ∀ d, d ∣ a → d ∣ b → d ∣ c → d ∣ 1) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp pa pb
  have hd := pa.trans h
  have pc := (Nat.dvd_add_right pb).mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pb c) g)).mp hd)
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hg p pa pb pc))

private theorem one_class {a b c g h : ℕ} (h1 : a.Coprime b) (h2 : a.Coprime c)
    (hg : a ∣ g*(b*c)+(b+c)) (hh : a ∣ h*(b*c)+(b+c)) : g ≡ h [MOD a] := by
  exact Nat.ModEq.cancel_right_of_coprime (h1.mul_right h2).gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _)
      ((Nat.modEq_zero_iff_dvd.mpr hg).trans (Nat.modEq_zero_iff_dvd.mpr hh).symm))

/-- In a normalized family every admissible common factor has the same residue. -/
theorem same_residue {a b c g h : ℕ} (hab : a.Coprime b) (hac : a.Coprime c)
    (hbc : b.Coprime c)
    (hg : a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b))
    (hh : a ∣ h*(b*c)+(b+c) ∧ b ∣ h*(a*c)+(a+c) ∧ c ∣ h*(a*b)+(a+b)) :
    g ≡ h [MOD a*b*c] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hac.mul_left hbc)).mp
  exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
    ⟨one_class hab hac hg.1 hh.1, one_class hab.symm hbc hg.2.1 hh.2.1⟩,
    one_class hac.symm hbc.symm hg.2.2 hh.2.2⟩

private def ordered (a b c : ℕ) :=
  0 < a ∧ a < b ∧ b < c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c

private def crt (a b c g : ℕ) :=
  a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)

private def value (a b c g : ℕ) := (g*a+1)*(g*b+1)*(g*c+1)

private def valid (a b c g : ℕ) := ordered a b c ∧ 0 < g ∧ crt a b c g ∧
  (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime

private theorem valid_is {a b c g : ℕ} (h : valid a b c g) : Is3Carmichael (value a b c g) := by
  obtain ⟨⟨-,ab,bc,-⟩,hg,⟨ka,kb,kc⟩,hp,hq,hr⟩ := h
  have pq := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ab hg) 1
  have qr := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left bc hg) 1
  refine ⟨⟨_,_,_,hp,hq,hr,pq,qr,rfl⟩,(tests hp hq hr pq qr).mpr ?_⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨(strip_iff hg).mpr ka,?_,?_⟩
  · rw [mul_comm (g*a+1) (g*b+1)]
    exact (strip_iff hg).mpr kb
  · rw [mul_comm _ (g*c+1), ← mul_assoc]
    exact (strip_iff hg).mpr kc

private theorem represents {m : ℕ} (hm : Is3Carmichael m) :
    ∃ a b c g, valid a b c g ∧ value a b c g = m := by
  obtain ⟨⟨p,q,r,hp,hq,hr,pq,qr,rfl⟩,h⟩ := hm
  obtain ⟨ka,kb,kc⟩ := (tests hp hq hr pq qr).mp h
  let g := Nat.gcd (Nat.gcd (p-1) (q-1)) (r-1)
  have hd : g ∣ (p-1).gcd (q-1) := Nat.gcd_dvd_left _ _
  obtain ⟨a,ha⟩ := hd.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := hd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨c,hc⟩ : g ∣ r-1 := Nat.gcd_dvd_right _ _
  have ep : p = g*a+1 := by have := hp.two_le; omega
  have eq : q = g*b+1 := by have := hq.two_le; omega
  have er : r = g*c+1 := by have := hr.two_le; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by have := hp.two_le; omega))
  have pa : 0 < a := Nat.pos_of_ne_zero (by intro h; have := hp.two_le; rw [h,mul_zero] at ha; omega)
  have u : a < b := Nat.lt_of_mul_lt_mul_left (show g*a < g*b by omega)
  have v : b < c := Nat.lt_of_mul_lt_mul_left (show g*b < g*c by omega)
  have all (d : ℕ) (da : d ∣ a) (db : d ∣ b) (dc : d ∣ c) : d ∣ 1 := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [mul_one]
    change g*d ∣ Nat.gcd (Nat.gcd (p-1) (q-1)) (r-1)
    rw [ha,hb,hc]
    exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.mul_dvd_mul_left _ da) (Nat.mul_dvd_mul_left _ db))
      (Nat.mul_dvd_mul_left _ dc)
  rw [ha,ep,eq,er] at ka
  rw [hb,ep,eq,er,mul_comm (g*a+1) (g*b+1)] at kb
  rw [hc,ep,eq,er,mul_comm _ (g*c+1),← mul_assoc] at kc
  have sa := (strip_iff hg).mp ka
  have sb := (strip_iff hg).mp kb
  have sc := (strip_iff hg).mp kc
  have ab := remove_common sa all
  have ac := (remove_common sc (fun d dc da db => all d da db dc)).symm
  have bc := (remove_common (by rw [mul_comm a b, add_comm a b] at sc; exact sc : c ∣ g*(b*a)+(b+a))
    (fun d dc db da => all d da db dc)).symm
  exact ⟨a,b,c,g,⟨⟨pa,u,v,ab,ac,bc⟩,hg,⟨sa,sb,sc⟩,ep ▸ hp,eq ▸ hq,er ▸ hr⟩,
    by unfold value; rw [← ep,← eq,← er]⟩

private theorem left_bound {p u v w : ℕ} (hp : p.Prime) (hu : u.Prime) (hv : v.Prime)
    (hw : w.Prime) (uv : u < v) (vw : v < w) (hd : p ∣ u*v*w) : u ≤ p := by
  rw [hp.dvd_mul,hp.dvd_mul,hu.dvd_iff_eq hp.ne_one,hv.dvd_iff_eq hp.ne_one,
    hw.dvd_iff_eq hp.ne_one] at hd
  omega

private theorem uniq {a b c g d e f h : ℕ} (x : valid a b c g) (y : valid d e f h)
    (he : value a b c g = value d e f h) : a = d ∧ b = e ∧ c = f ∧ g = h := by
  obtain ⟨⟨-,ab,bc,cab,-⟩,hg,-,p,q,r⟩ := x
  obtain ⟨⟨-,de,ef,cde,-⟩,hh,-,u,v,w⟩ := y
  have pq := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ab hg) 1
  have qr := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left bc hg) 1
  have uv := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left de hh) 1
  have vw := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ef hh) 1
  unfold value at he
  have pu : g*a+1 = h*d+1 := le_antisymm
    (left_bound u p q r pq qr (by rw [he]; simp [mul_assoc]))
    (left_bound p u v w uv vw (by rw [← he]; simp [mul_assoc]))
  have qv : g*b+1 = h*e+1 := by
    rw [mul_assoc,mul_assoc (h*d+1),pu] at he
    have hv := Nat.mul_left_cancel u.pos he
    have hd : g*b+1 ∣ (h*e+1)*(h*f+1) := hv ▸ dvd_mul_right _ _
    have hd' : h*e+1 ∣ (g*b+1)*(g*c+1) := hv.symm ▸ dvd_mul_right _ _
    rw [q.dvd_mul, v.dvd_iff_eq q.ne_one, w.dvd_iff_eq q.ne_one] at hd
    rw [v.dvd_mul, q.dvd_iff_eq v.ne_one, r.dvd_iff_eq v.ne_one] at hd'
    omega
  rw [pu,qv] at he
  have rw' := Nat.mul_left_cancel (Nat.mul_pos u.pos v.pos) he
  have eg : g = h := calc
    g = Nat.gcd (g*a) (g*b) := by rw [Nat.gcd_mul_left,cab.gcd_eq_one,mul_one]
    _ = Nat.gcd (h*d) (h*e) := by rw [Nat.add_right_cancel pu,Nat.add_right_cancel qv]
    _ = h := by rw [Nat.gcd_mul_left,cde.gcd_eq_one,mul_one]
  subst h
  exact ⟨Nat.mul_left_cancel hg (Nat.add_right_cancel pu),
    Nat.mul_left_cancel hg (Nat.add_right_cancel qv),Nat.mul_left_cancel hg (Nat.add_right_cancel rw'),rfl⟩

private theorem volume {a b c g : ℕ} : g^3*(a*b*c) ≤ value a b c g := by
  rw [show g^3*(a*b*c) = g*a*(g*b)*(g*c) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)

private theorem bounds {a b c g X : ℕ} (h : valid a b c g) (hX : value a b c g ≤ X) :
    a ≤ X ∧ b ≤ X ∧ c ≤ X ∧ g ≤ X := by
  obtain ⟨⟨ha,ab,bc,-⟩,hg,-⟩ := h
  have hb := ha.trans ab
  have hc := hb.trans bc
  have hs := volume.trans hX
  have hd : a*b*c ≤ X := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
  have cu : c ≤ X := (Nat.le_mul_of_pos_left _ (by positivity)).trans hd
  exact ⟨(ab.trans bc).le.trans cu,bc.le.trans cu,cu,(Nat.le_self_pow (by decide : 3 ≠ 0) g).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hs)⟩

private noncomputable def block (X : ℕ) (v : ℕ × ℕ × ℕ) :=
  let (a,b,c) := v
  (Icc 1 X).filter fun g => valid a b c g ∧ value a b c g ≤ X

private def box (X : ℕ) := range (X+1) ×ˢ range (X+1) ×ˢ range (X+1)

private theorem in_box {X a b c g : ℕ} (h : valid a b c g) (hx : value a b c g ≤ X) :
    (a,b,c) ∈ box X := by
  obtain ⟨ha,hb,hc,-⟩ := bounds h hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hb),mem_range.mpr (Nat.lt_succ_of_le hc)⟩⟩

/-- Exact count by normalized, ordered shapes. -/
theorem count_eq (X : ℕ) : Set.ncard {m : ℕ | m ≤ X ∧ Is3Carmichael m} =
    ∑ v ∈ box X, (block X v).card := by
  have hs : {m : ℕ | m ≤ X ∧ Is3Carmichael m} =
      ↑((range (X+1)).filter Is3Carmichael) := by
    ext m; simp
  rw [hs, Set.ncard_coe_finset, ← card_sigma (σ := fun _ => ℕ)]
  symm
  refine card_bij (fun t _ => value t.1.1 t.1.2.1 t.1.2.2 t.2) ?_ ?_ ?_
  · rintro ⟨⟨a,b,c⟩,g⟩ hs
    have ht : g ∈ block X (a,b,c) := (mem_sigma.mp hs).2
    obtain ⟨-,hv,hx⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),valid_is hv⟩
  · rintro ⟨⟨a,b,c⟩,g⟩ h₁ ⟨⟨d,e,f⟩,h⟩ h₂ he
    have h₁' : g ∈ block X (a,b,c) := (mem_sigma.mp h₁).2
    have h₂' : h ∈ block X (d,e,f) := (mem_sigma.mp h₂).2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := uniq (mem_filter.mp h₁').2.1 (mem_filter.mp h₂').2.1 he
    rfl
  · intro m hm
    obtain ⟨hx,h⟩ := mem_filter.mp hm
    obtain ⟨a,b,c,g,hv,rfl⟩ := represents h
    have hu := Nat.le_of_lt_succ (mem_range.mp hx)
    have ht : g ∈ block X (a,b,c) := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hv.2.1,(bounds hv hu).2.2.2⟩,hv,hu⟩
    exact ⟨⟨(a,b,c),g⟩,mem_sigma.mpr ⟨in_box hv hu,ht⟩,rfl⟩

private noncomputable def scale (X : ℕ) := Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)

private theorem series_eq (X : ℕ) :
    (∑' v, (↑(block X v).card : ℝ) * scale X) =
      (↑(Set.ncard {m : ℕ | m ≤ X ∧ Is3Carmichael m}) : ℝ) * scale X := by
  rw [count_eq, Nat.cast_sum, sum_mul]
  apply tsum_eq_sum
  rintro ⟨a,b,c⟩ h
  have he : block X (a,b,c) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨-,hv,hx⟩ := mem_filter.mp hg
    exact h (in_box hv hx)
  simp [he]

private def progress (X a b c : ℕ) :=
  (Icc 1 X).filter fun g => a*b*c < g ∧ g^3*(a*b*c) ≤ X ∧
    a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
    (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime

private def initial (a b c : ℕ) :=
  (Icc 1 (a*b*c)).filter fun g =>
    0 < a ∧ a < b ∧ b < c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)

private noncomputable def cost (s : ℝ) (v : ℕ × ℕ × ℕ) : ℝ :=
  let (a,b,c) := v
  ∑ g ∈ initial a b c, ((↑(g^3*(a*b*c)) : ℝ)^s)⁻¹

private theorem first_unique (a b c : ℕ) : (initial a b c).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro g h hg hh
  obtain ⟨ig,-,-,-,ab,ac,bc,sg⟩ := mem_filter.mp hg
  obtain ⟨ih,-,-,-,-,-,-,sh⟩ := mem_filter.mp hh
  have e := same_residue ab ac bc sg sh
  rw [mem_Icc] at ig ih
  have d : g-1 ≡ h-1 [MOD a*b*c] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rwa [Nat.sub_add_cancel ig.1,Nat.sub_add_cancel ih.1]
  change (g-1) % (a*b*c) = (h-1) % (a*b*c) at d
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at d
  omega

private theorem limited (X a b c : ℕ) :
    block X (a,b,c) \ progress X a b c ⊆ initial a b c := by
  intro g hg
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨hi,⟨⟨ha,lt,lt',ab,ac,bc⟩,hg,⟨sa,sb,sc⟩,p,q,r⟩,hu⟩ := mem_filter.mp hb
  have h : g ≤ a*b*c := le_of_not_gt fun h => hn (mem_filter.mpr
    ⟨hi,h,volume.trans hu,sa,sb,sc,p,q,r⟩)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hg,h⟩,ha,lt,lt',ab,ac,bc,sa,sb,sc⟩

private theorem shifted {X a b c : ℕ} (ho : ordered a b c) :
    (progress X a b c).card ≤ (block X (a,b,c)).card + 1 := by
  let T := progress X a b c \ block X (a,b,c)
  have aux {g h : ℕ} (hg : g ∈ T) (hh : h ∈ T) (lt : g < h) : False := by
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨hi,-,-,s,t,u,p,q,r⟩ := mem_filter.mp hp
    have hu : h^3*(a*b*c) ≤ X := (mem_filter.mp (Finset.mem_sdiff.mp hh).1).2.2.1
    apply hn
    refine mem_filter.mpr ⟨hi,⟨ho,(mem_Icc.mp hi).1,⟨s,t,u⟩,p,q,r⟩,le_trans ?_ hu⟩
    have step (x : ℕ) (hx : 0 < x) : g*x+1 ≤ h*x := Nat.mul_lt_mul_of_pos_right lt hx
    have hb := ho.1.trans ho.2.1
    rw [show h^3*(a*b*c) = h*a*(h*b)*(h*c) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (step a ho.1) (step b hb)) (step c (hb.trans ho.2.2.1))
  have ht : T.card ≤ 1 := card_le_one_iff.mpr fun {_ _} hg hh =>
    le_antisymm (le_of_not_gt (aux hh hg)) (le_of_not_gt (aux hg hh))
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ht _)

private theorem scale_pos (X : ℕ) : 0 ≤ scale X := by
  unfold scale
  have h := Real.log_natCast_nonneg X
  positivity

private theorem small_log {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℕ => Real.log X ^ 3 / (X:ℝ)^s) atTop (nhds 0) := by
  simpa only [Real.rpow_natCast,Function.comp_def] using
    (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) hs).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem local_limits (h1 : H1) (v : ℕ × ℕ × ℕ) :
    ∃ L : ℝ, (v = (1,2,3) → 0 < L) ∧
      Tendsto (fun X : ℕ => (↑(block X v).card : ℝ) * scale X) atTop (nhds L) := by
  obtain ⟨a,b,c⟩ := v
  by_cases ho : ordered a b c
  · obtain ⟨ha,ab,bc,p,q,r⟩ := ho
    obtain ⟨L,hpos,hl⟩ := h1 a b c ha ab bc p q r
    refine ⟨L,fun e => by simp only [Prod.mk.injEq] at e; exact hpos e.1 e.2.1 e.2.2,?_⟩
    change Tendsto (fun X => (↑(progress X a b c).card : ℝ) * scale X) atTop (nhds L) at hl
    have hz : Tendsto scale atTop (nhds 0) := small_log (by norm_num : (0:ℝ) < 1/3)
    have hm := hl.sub hz
    have hp := hl.add hz
    rw [sub_zero] at hm
    rw [add_zero] at hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm hp
    · intro X
      have h : (↑(progress X a b c).card : ℝ) ≤ (block X (a,b,c)).card + 1 := by
        exact_mod_cast shifted (X := X) ⟨ha,ab,bc,p,q,r⟩
      apply sub_le_iff_le_add.mpr
      simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h (scale_pos X)
    · intro X
      have h : (block X (a,b,c)).card ≤ (progress X a b c).card + 1 := by
        rw [add_comm]
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
          ((card_le_card (limited X a b c)).trans (first_unique a b c)) _)
      have h' : (↑(block X (a,b,c)).card : ℝ) ≤ (progress X a b c).card + 1 := by exact_mod_cast h
      simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h' (scale_pos X)
  · refine ⟨0,fun e => (ho (by cases e; unfold ordered; decide +kernel)).elim,?_⟩
    have he (X : ℕ) : block X (a,b,c) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ hg => ho (mem_filter.mp hg).2.1.1
    simp [he]

/-- Spacing in the single class modulo abc controls all families outside
of the logarithmic range, even after dropping the three primality tests. -/
private theorem spacing {a b c : ℕ} (ho : ordered a b c) (X : ℕ) :
    (progress X a b c).card^3 * (a*b*c)^4 ≤ X := by
  obtain ⟨ha,lt,lt',ab,ac,bc⟩ := ho
  let F := progress X a b c
  let d := a*b*c
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos ha (ha.trans lt)) ((ha.trans lt).trans lt')
  by_cases he : F.Nonempty
  · let G := F.max' he
    have hG : G ∈ F := max'_mem F he
    have hcard : F.card ≤ (Icc 1 (G/d)).card := by
      apply card_le_card_of_injOn (fun g => g/d)
      · intro g hg
        have hv := mem_filter.mp (show g ∈ F from hg)
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; exact hv.2.1.le),
          Nat.div_le_div_right (le_max' _ _ hg)⟩
      · intro g hg h hh heq
        obtain ⟨-,-,-,sa,sb,sc,-⟩ := mem_filter.mp (show g ∈ F from hg)
        obtain ⟨-,-,-,ta,tb,tc,-⟩ := mem_filter.mp (show h ∈ F from hh)
        have hr : g % d = h % d := same_residue ab ac bc ⟨sa,sb,sc⟩ ⟨ta,tb,tc⟩
        change g/d = h/d at heq
        rw [← Nat.mod_add_div g d, ← Nat.mod_add_div h d, hr, heq]
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    have hs := (Nat.le_div_iff_mul_le hd).mp hcard
    change F.card^3 * d^4 ≤ X
    calc
      _ = (F.card*d)^3*d := by ring
      _ ≤ G^3*d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hs _)
      _ ≤ _ := (mem_filter.mp hG).2.2.1
  · change F.card^3 * d^4 ≤ X
    simp [not_nonempty_iff_eq_empty.mp he]

private noncomputable def powerWeight (s : ℝ) (v : ℕ × ℕ × ℕ) : ℝ :=
  ((↑(v.1*v.2.1*v.2.2) : ℝ)^s)⁻¹

private noncomputable abbrev weight := powerWeight (7/6)

private theorem weight_sum {s : ℝ} (hs : 1 < s) : Summable (powerWeight s) := by
  let w (a : ℕ) := ((a:ℝ)^s)⁻¹
  have hw : Summable w := Real.summable_nat_rpow_inv.mpr hs
  have h0 : 0 ≤ w := fun a => by dsimp [w]; positivity
  have hp : Summable (fun v : ℕ × ℕ => w v.1 * w v.2) := hw.mul_of_nonneg hw h0 h0
  apply (hw.mul_of_nonneg hp h0 (fun v => mul_nonneg (h0 v.1) (h0 v.2))).congr
  rintro ⟨a,b,c⟩
  simp only [powerWeight, w, Nat.cast_mul, mul_assoc]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_inv, mul_inv]

private theorem outside {a b c X : ℕ} (ho : ordered a b c) (hx : 0 < X)
    (big : Real.log X ^ 18 < (↑(a*b*c) : ℝ)) :
    (↑(progress X a b c).card : ℝ) * scale X ≤ weight (a,b,c) := by
  let d : ℝ := ↑(a*b*c)
  have hn := Real.log_natCast_nonneg X
  have hd : 0 < d := lt_of_le_of_lt (by positivity) big
  have hlog : Real.log X ^ 3 ≤ d^(1/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast hd.le, show (1/6:ℝ)*(↑(6:ℕ)) = 1 by norm_num,
      Real.rpow_one]
    exact big.le
  have bound : (↑(progress X a b c).card : ℝ) * d^(4/3:ℝ) ≤ (X:ℝ)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast (by positivity),
      show (4/3:ℝ)*(↑(3:ℕ)) = ↑(4:ℕ) by norm_num, Real.rpow_natCast,
      show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num, Real.rpow_one]
    unfold d
    exact_mod_cast spacing ho X
  change _ * (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ)) ≤ (d^(7/6:ℝ))⁻¹
  rw [← mul_div_assoc, ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ bound
  rw [mul_assoc,show (4/3:ℝ) = 1/6 + 7/6 by norm_num, Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (by positivity)) (by positivity)

private theorem cost_nonneg (s : ℝ) (v : ℕ × ℕ × ℕ) : 0 ≤ cost s v := by
  obtain ⟨a,b,c⟩ := v
  exact sum_nonneg fun _ _ => by positivity

private theorem start_cost {a b c X : ℕ} {s : ℝ} (sp : 0 < s) (hx : 0 < X)
    (hs : Real.log X ^ 3 ≤ (X:ℝ)^(1/3-s)) :
    (↑(block X (a,b,c) \ progress X a b c).card : ℝ) * scale X ≤ cost s (a,b,c) := by
  let T := block X (a,b,c) \ progress X a b c
  by_cases he : T.Nonempty
  · obtain ⟨g,hg⟩ := he
    have h0 : g ∈ initial a b c := limited X a b c hg
    obtain ⟨-,⟨⟨ha,lt,lt',-⟩,hgp,-⟩,hu⟩ := mem_filter.mp (Finset.mem_sdiff.mp hg).1
    have hv : g^3*(a*b*c) ≤ X := volume.trans hu
    have hb := ha.trans lt
    have hc := hb.trans lt'
    have hd : 0 < (↑(g^3*(a*b*c)) : ℝ) := by positivity
    have hc1 : (T.card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card (limited X a b c)).trans (first_unique a b c)
    apply le_trans (mul_le_of_le_one_left (scale_pos X) hc1)
    calc
      scale X ≤ ((X:ℝ)^s)⁻¹ := by
        unfold scale
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul,
          show (1/3:ℝ) = 1/3 - s + s from (sub_add_cancel _ _).symm, Real.rpow_add (by positivity)]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ ((↑(g^3*(a*b*c)) : ℝ)^s)⁻¹ := inv_anti₀ (by positivity)
        (Real.rpow_le_rpow hd.le (by exact_mod_cast hv) sp.le)
      _ ≤ cost s (a,b,c) := single_le_sum (f := fun i : ℕ => ((↑(i^3*(a*b*c) : ℕ) : ℝ)^s)⁻¹)
        (fun _ _ => by positivity) h0
  · change (T.card:ℝ) * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    exact cost_nonneg _ _

private theorem high_residue {g d : ℕ} (hi : d^3 ≤ g^4) :
    (d:ℝ)^(65/64:ℝ) ≤ (↑(g^3*d) : ℝ)^(5/16:ℝ) := by
  have en : d^13 ≤ (g^3*d)^4 := calc
    d^13 = (d^3)^3*d^4 := by ring
    _ ≤ (g^4)^3*d^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)
    _ = (g^3*d)^4 := by ring
  have e : (d:ℝ)^13 ≤ (↑(g^3*d) : ℝ)^4 := by exact_mod_cast en
  rw [show (65/64:ℝ) = ↑(13:ℕ)*(5/64:ℝ) by norm_num,
      show (5/16:ℝ) = ↑(4:ℕ)*(5/64:ℝ) by norm_num,
      Real.rpow_natCast_mul (by positivity),Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) e (by norm_num)

private theorem cost_sum (h3 : H3) : ∃ t : ℝ, 0 < t ∧ t < 1/3 ∧ Summable (cost t) := by
  obtain ⟨s,sp,sl,hs⟩ := h3
  let t := max s (5/16)
  refine ⟨t,sp.trans_le (le_max_left _ _),max_lt sl (by norm_num),?_⟩
  refine (hs.add (weight_sum (by norm_num : (1:ℝ) < 65/64))).of_nonneg_of_le (cost_nonneg t) ?_
  rintro ⟨a,b,c⟩
  let d := a*b*c
  let F (g : ℕ) := if g^4 < d^3 then ((↑(g^3*d) : ℝ)^s)⁻¹ else 0
  let R := powerWeight (65/64) (a,b,c)
  have hR : 0 ≤ R := by unfold R powerWeight; positivity
  change (∑ g ∈ initial a b c, ((↑(g^3*d) : ℝ)^t)⁻¹) ≤ (∑ g ∈ initial a b c, F g) + R
  calc
    _ ≤ ∑ g ∈ initial a b c, (F g + R) := by
      apply sum_le_sum
      intro g hg
      obtain ⟨hp,hd⟩ := mem_Icc.mp (mem_filter.mp hg).1
      have gd : 0 < d := hp.trans hd
      have gp : 0 < g := hp
      have one : 1 ≤ (↑(g^3*d) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (pow_pos gp _) gd)
      unfold F
      split_ifs with h
      · apply le_add_of_le_of_nonneg _ hR
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le one (le_max_left _ _))
      · rw [zero_add]
        change _ ≤ ((d:ℝ)^(65/64:ℝ))⁻¹
        exact inv_anti₀ (by positivity) ((high_residue (le_of_not_gt h)).trans
          (Real.rpow_le_rpow_of_exponent_le one (le_max_right _ _)))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const,nsmul_eq_mul]
      exact add_le_add_right (mul_le_of_le_one_left hR (by exact_mod_cast first_unique a b c)) _

private theorem domination (h2 : H2) (h3 : H3) :
    ∃ B : ℕ × ℕ × ℕ → ℝ, Summable B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ v, ‖(↑(block X v).card : ℝ) * scale X‖ ≤ B v := by
  obtain ⟨C,hC,hu⟩ := h2
  obtain ⟨s,sp,sl,hcost⟩ := cost_sum h3
  have hwSum : Summable weight := weight_sum (by norm_num : (1:ℝ) < 7/6)
  refine ⟨fun v => cost s v + C * weight v,hcost.add (hwSum.mul_left C),?_⟩
  have hlog := (small_log (sub_pos.mpr sl)).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hu,hlog,eventually_ge_atTop 1] with X small log_bound pos
  have hx : 0 < X := pos
  have hs := (div_lt_one (by positivity : 0 < (X:ℝ)^(1/3-s))).mp log_bound
  rintro ⟨a,b,c⟩
  have hw : 0 ≤ weight (a,b,c) := by unfold weight powerWeight; positivity
  have hnn := mul_nonneg (zero_le_one.trans hC) hw
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos X))]
  by_cases ho : ordered a b c
  · have ht : (↑(progress X a b c).card : ℝ) * scale X ≤ C * weight (a,b,c) := by
      by_cases h : (↑(a*b*c) : ℝ) ≤ Real.log X ^ 18
      · obtain ⟨ha,ab,bc,p,q,r⟩ := ho
        rw [show C * weight (a,b,c) = C / (↑(a*b*c) : ℝ)^(7/6:ℝ) by rw [div_eq_mul_inv]; rfl]
        exact small a b c ha ab bc p q r h
      · exact (outside ho hx (lt_of_not_ge h)).trans (le_mul_of_one_le_left hw hC)
    have hc : (↑(block X (a,b,c)).card : ℝ) ≤
        (block X (a,b,c) \ progress X a b c).card + (progress X a b c).card := by
      exact_mod_cast card_le_card_sdiff_add_card
    refine (mul_le_mul_of_nonneg_right hc (scale_pos X)).trans ?_
    rw [add_mul]
    exact add_le_add (start_cost sp hx hs.le) ht
  · have he : block X (a,b,c) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ hg => ho (mem_filter.mp hg).2.1.1
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg (cost_nonneg _ _) hnn

private theorem asymptotic (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun X : ℕ =>
      (↑(Set.ncard {m : ℕ | m ≤ X ∧ Is3Carmichael m}) : ℝ) * scale X) atTop (nhds c) := by
  choose L hpos hlim using local_limits h1
  obtain ⟨B,hs,hb⟩ := domination h2 h3
  let f (X : ℕ) (v : ℕ × ℕ × ℕ) := (↑(block X v).card : ℝ) * scale X
  have hL : Summable L := hs.of_norm_bounded fun v =>
    le_of_tendsto (hlim v).norm (hb.mono fun _ h => h v)
  have nn (v) : 0 ≤ L v := ge_of_tendsto (hlim v) (Eventually.of_forall fun X =>
    mul_nonneg (Nat.cast_nonneg _) (scale_pos X))
  refine ⟨∑' v, L v,hL.tsum_pos nn (1,2,3) (hpos _ rfl),?_⟩
  exact (tendsto_tsum_of_dominated_convergence (f := f) (g := L) hs hlim hb).congr'
    (Eventually.of_forall series_eq)

open Asymptotics in
private theorem finish (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ c : ℝ, 0 < c ∧
      (fun x : ℕ => (Set.ncard {k : ℕ | k ≤ x ∧ Is3Carmichael k} : ℝ)) ~[atTop]
        fun x : ℕ => c * (x : ℝ) ^ (1 / 3 : ℝ) / Real.log x ^ 3 := by
  obtain ⟨c,hc,h⟩ := asymptotic h1 h2 h3
  refine ⟨c,hc,isEquivalent_of_tendsto_one ?_⟩
  have hd := h.div_const c
  rw [div_self hc.ne'] at hd
  apply hd.congr'
  apply Eventually.of_forall
  intro n
  simp only [Pi.div_apply,scale,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a087788.main := finish

end OMA.R_oeis_a087788_R1
