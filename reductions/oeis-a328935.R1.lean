import OMAStatements.S_oeis_a328935
import Mathlib

-- Reduction oeis-a328935.R1
-- Credit: @para1lel
/-!
Granville and Pomerance's two relative density questions.

The first limit is known in the literature. See Shallue and Webster,
https://arxiv.org/abs/2506.09903 p. 18, for the combination of Corollary 4
of Granville and Pomerance with the lower bounds for Carmichael numbers.
H1 and H2 are the inputs from those results still needed in Lean. We prove
the three-prime contribution to the upper bound here, in `sparse_triples`.

Write the primes as ga+1, gb+1, gc+1 with g the predecessor gcd. Korselt
implies pairwise coprimality of a,b,c and fixes g modulo abc. For g > abc,
indexing by the quotient gives at most X/(abc)^(4/3) possibilities up to X³.
For each fixed shape Chebyshev gives o(X). The majorant is summable.

The second limit remains conditional on H3 and H4. The lower bound uses
Chernick's three forms. In a primitive triple g is the least positive
simultaneous residue, so its shape determines the number. At X = 32^k
the shapes with abc ≤ 8^k contribute at most a constant times 16^k.
Only the larger shapes need a distribution estimate. H4 asks for one
without primality weights. The final comparison interpolates between
consecutive powers of 32768.
-/
namespace OMA.R_oeis_a328935_R1
open Finset OMA.S_oeis_a328935

open Filter
open scoped Classical

/-- A published lower bound on the full count, restricted to cubes. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop, X ≤ ((Icc 1 (X^3)).filter IsCarmichael).card

/-- Only the non-triple part of the Granville–Pomerance upper bound is needed. -/
def H2 : Prop :=
  Tendsto (fun X : ℕ => (↑((Icc 1 (X^3)).filter fun m =>
    IsCarmichael m ∧ IsImprimitive m ∧ m.primeFactors.card ≠ 3).card : ℝ) / X)
    atTop (nhds 0)

/-- A lower bound for the prime triplet in Chernick's family. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop, 32^k ≤ k^4 * ((Icc 1 (32^k / 19)).filter fun t =>
    (6*t+1).Prime ∧ (12*t+1).Prime ∧ (18*t+1).Prime).card

/-- A bound on shapes with a small positive simultaneous residue. No primality
condition is imposed. Both orders of each pair of coordinates are counted. -/
def H4 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let B := Icc 1 ((32^k)^3)
    k^5 * ((B ×ˢ B ×ˢ B).filter fun v =>
      let (a,b,c) := v
      8^k < a*b*c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      ∃ g : ℕ, 0 < g ∧ g ≤ a*b*c ∧ g^3*(a*b*c) ≤ (32^k)^3 ∧
        a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)).card ≤ 32^k

private theorem strip_factor {g a b c : ℕ} (hg : 0 < g)
    (hd : g*a ∣ (g*a+1)*(g*b+1)*(g*c+1)-1) : a ∣ g*(b*c)+(b+c) := by
  have he : (g*a+1)*(g*b+1)*(g*c+1)-1 =
      g*a*((g*b+1)*(g*c+1)) + g*(g*(b*c)+(b+c)) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]
    ring
  rw [he, Nat.dvd_add_right (dvd_mul_right _ _), Nat.mul_dvd_mul_iff_left hg] at hd
  exact hd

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

set_option maxHeartbeats 700000 in
/-- The predecessor gcd separates a triple into a pairwise coprime shape
and a common factor. The lcm is exact, including when one coordinate is 1. -/
theorem shape {m : ℕ} (hm : IsThreeCarmichael m) :
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      (a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)) ∧
      (g*a+1).Prime ∧ gVal m = g ∧ lambdaVal m = g*(a*b*c) ∧
      m = (g*a+1)*(g*b+1)*(g*c+1) := by
  obtain ⟨⟨-, -, hsq, hk⟩, hcard⟩ := hm
  obtain ⟨p,q,r,hpq,hpr,hqr,hs⟩ := card_eq_three.mp hcard
  have hp : p ∈ m.primeFactors := by simp [hs]
  have hq : q ∈ m.primeFactors := by simp [hs]
  have hr : r ∈ m.primeFactors := by simp [hs]
  have pp := (Nat.mem_primeFactors.mp hp).1
  have pq := (Nat.mem_primeFactors.mp hq).1
  have pr := (Nat.mem_primeFactors.mp hr).1
  have prod : m = p*q*r := by
    have hh := Nat.prod_primeFactors_of_squarefree hsq
    rw [hs] at hh
    simpa [hpq,hpr,hqr,mul_assoc] using hh.symm
  let g := gVal m
  obtain ⟨a,ha⟩ : g ∣ p-1 := gcd_dvd (f := fun x : ℕ => x-1) hp
  obtain ⟨b,hb⟩ : g ∣ q-1 := gcd_dvd (f := fun x : ℕ => x-1) hq
  obtain ⟨c,hc⟩ : g ∣ r-1 := gcd_dvd (f := fun x : ℕ => x-1) hr
  have ep : p = g*a+1 := by have := pp.two_le; omega
  have eq : q = g*b+1 := by have := pq.two_le; omega
  have er : r = g*c+1 := by have := pr.two_le; omega
  have hg : 0 < g := Nat.pos_of_ne_zero (by intro h; have := pp.two_le; rw [h] at ha; simp at ha; omega)
  have pa : 0 < a := Nat.pos_of_ne_zero (by intro h; have := pp.two_le; rw [h] at ha; simp at ha; omega)
  have pb : 0 < b := Nat.pos_of_ne_zero (by intro h; have := pq.two_le; rw [h] at hb; simp at hb; omega)
  have pc : 0 < c := Nat.pos_of_ne_zero (by intro h; have := pr.two_le; rw [h] at hc; simp at hc; omega)
  have all (d : ℕ) (da : d ∣ a) (db : d ∣ b) (dc : d ∣ c) : d ∣ 1 := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [mul_one]
    change g*d ∣ m.primeFactors.gcd (fun x => x-1)
    apply Finset.dvd_gcd
    intro x hx
    simp only [hs,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [ha]; exact Nat.mul_dvd_mul_left _ da
    · rw [hb]; exact Nat.mul_dvd_mul_left _ db
    · rw [hc]; exact Nat.mul_dvd_mul_left _ dc
  have ka := hk p hp
  have kb := hk q hq
  have kc := hk r hr
  rw [ep,eq,er] at prod
  rw [ha,prod] at ka
  rw [hb,prod,mul_comm (g*a+1) (g*b+1)] at kb
  rw [hc,prod,mul_comm _ (g*c+1),← mul_assoc] at kc
  have sa := strip_factor hg ka
  have sb := strip_factor hg kb
  have sc := strip_factor hg kc
  have ab := remove_common sa all
  have ac := (remove_common sc (fun d dc da db => all d da db dc)).symm
  have bc := (remove_common (by rw [mul_comm a b, add_comm a b] at sc; exact sc : c ∣ g*(b*a)+(b+a))
    (fun d dc db da => all d da db dc)).symm
  refine ⟨a,b,c,g,pa,pb,pc,hg,ab,ac,bc,⟨sa,sb,sc⟩,ep ▸ pp,rfl,?_,prod⟩
  have da : g*a ∣ lambdaVal m := ha ▸ (dvd_lcm (f := fun x : ℕ => x-1) hp : p-1 ∣ lambdaVal m)
  have db : g*b ∣ lambdaVal m := hb ▸ (dvd_lcm (f := fun x : ℕ => x-1) hq : q-1 ∣ lambdaVal m)
  have dc : g*c ∣ lambdaVal m := hc ▸ (dvd_lcm (f := fun x : ℕ => x-1) hr : r-1 ∣ lambdaVal m)
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro x hx
    simp only [hs,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [ha]; exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · rw [hb]; exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · rw [hc]; exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  · have dg := (dvd_mul_right g a).trans da
    rw [← Nat.dvd_div_iff_mul_dvd dg]
    exact (ac.mul_left bc).mul_dvd_of_dvd_of_dvd
      (ab.mul_dvd_of_dvd_of_dvd ((Nat.dvd_div_iff_mul_dvd dg).mpr da)
        ((Nat.dvd_div_iff_mul_dvd dg).mpr db)) ((Nat.dvd_div_iff_mul_dvd dg).mpr dc)

private theorem volume {a b c g : ℕ} :
    g^3*(a*b*c) ≤ (g*a+1)*(g*b+1)*(g*c+1) := by
  rw [show g^3*(a*b*c) = g*a*(g*b)*(g*c) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)

private theorem summable_weight : Summable (fun v : ℕ × ℕ × ℕ =>
    ((v.1:ℝ)^(4/3:ℝ))⁻¹ * (((v.2.1:ℝ)^(4/3:ℝ))⁻¹ * ((v.2.2:ℝ)^(4/3:ℝ))⁻¹)) := by
  let w (a : ℕ) := ((a:ℝ)^(4/3:ℝ))⁻¹
  have hw : Summable w := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hw0 : 0 ≤ w := fun a => by dsimp [w]; positivity
  have hpair : Summable (fun v : ℕ × ℕ => w v.1 * w v.2) := hw.mul_of_nonneg hw hw0 hw0
  exact hw.mul_of_nonneg hpair hw0 (fun v => mul_nonneg (hw0 v.1) (hw0 v.2))

private def family (X : ℕ) (v : ℕ × ℕ × ℕ) : Finset ℕ := by
  classical
  let (a,b,c) := v
  exact (Icc 1 X).filter fun g => 0 < a ∧ 0 < b ∧ 0 < c ∧
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    (a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)) ∧
    (g*a+1).Prime ∧ a*b*c < g ∧ g^3*(a*b*c) ≤ X^3

private theorem spacing (X a b c : ℕ) :
    (family X (a,b,c)).card^3 * (a*b*c)^4 ≤ X^3 := by
  let F := family X (a,b,c)
  let d := a*b*c
  by_cases he : F.Nonempty
  · let G := F.max' he
    have hG : G ∈ F := max'_mem F he
    obtain ⟨-,ha,hb,hc,-,-,-,-,-,-,hX⟩ := mem_filter.mp hG
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos ha hb) hc
    have hcard : F.card ≤ (Icc 1 (G/d)).card := by
      apply card_le_card_of_injOn (fun g => g/d)
      · intro g hg
        have hv := mem_filter.mp (show g ∈ F from hg)
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; exact hv.2.2.2.2.2.2.2.2.2.1.le),
          Nat.div_le_div_right (le_max' _ _ hg)⟩
      · intro g hg h hh heq
        obtain ⟨-,-,-,-,ab,ac,bc,sg,-⟩ := mem_filter.mp (show g ∈ F from hg)
        obtain ⟨-,-,-,-,-,-,-,sh,-⟩ := mem_filter.mp (show h ∈ F from hh)
        have hr : g % d = h % d := same_residue ab ac bc sg sh
        change g/d = h/d at heq
        rw [← Nat.mod_add_div g d, ← Nat.mod_add_div h d, hr, heq]
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    have hs := (Nat.le_div_iff_mul_le hd).mp hcard
    change F.card^3 * d^4 ≤ X^3
    calc
      _ = (F.card*d)^3*d := by ring
      _ ≤ G^3*d := Nat.mul_le_mul_right d (Nat.pow_le_pow_left hs _)
      _ ≤ _ := hX
  · change F.card^3 * d^4 ≤ X^3
    simp [not_nonempty_iff_eq_empty.mp he]

private theorem weight (X a b c : ℕ) :
    (↑(family X (a,b,c)).card : ℝ) / X ≤
      ((a:ℝ)^(4/3:ℝ))⁻¹ * (((b:ℝ)^(4/3:ℝ))⁻¹ * ((c:ℝ)^(4/3:ℝ))⁻¹) := by
  by_cases he : (family X (a,b,c)).Nonempty
  · obtain ⟨g,hg⟩ := he
    obtain ⟨hx,ha,hb,hc,-⟩ := mem_filter.mp hg
    have hX : 0 < X := (mem_Icc.mp hx).1.trans (mem_Icc.mp hx).2
    change 0 < a at ha
    change 0 < b at hb
    change 0 < c at hc
    rw [← mul_inv, ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (4/3:ℝ)*(↑(3:ℕ)) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast spacing X a b c
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_div]
    positivity

private theorem prime_bound (X a b c : ℕ) :
    (family X (a,b,c)).card ≤ Nat.primeCounting (X*(a+1)) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn (fun g => g*a+1)
  · intro g hg
    obtain ⟨hx,-,-,-,-,-,-,-,hp,-⟩ := mem_filter.mp (show g ∈ family X (a,b,c) from hg)
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    refine Nat.mem_primesLE.mpr ⟨?_,hp⟩
    rw [mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right a hu) (hl.trans hu)
  · intro g hg h _ heq
    have ha : 0 < a := (mem_filter.mp (show g ∈ family X (a,b,c) from hg)).2.1
    exact Nat.eq_of_mul_eq_mul_right ha (Nat.add_right_cancel heq)

private theorem one_family (a b c : ℕ) :
    Tendsto (fun X : ℕ => (↑(family X (a,b,c)).card : ℝ) / X) atTop (nhds 0) := by
  have hT : Tendsto (fun X : ℕ => (↑(X*(a+1) : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hL := (Real.tendsto_log_atTop.comp hT).const_div_atTop
    ((Real.log 4 + 1) * (↑(a+1 : ℕ) : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
  · exact Eventually.of_forall (fun X => by positivity)
  filter_upwards [hT.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    eventually_ge_atTop 1] with X hx hx1
  rw [Nat.floor_natCast] at hx
  have hp : (↑(family X (a,b,c)).card : ℝ) ≤ (Nat.primeCounting (X*(a+1)) : ℝ) := by
    exact_mod_cast prime_bound X a b c
  have hX : (0:ℝ) < X := by exact_mod_cast hx1
  apply (div_le_iff₀ hX).mpr
  refine (hp.trans hx).trans (le_of_eq ?_)
  simp only [Function.comp_apply, Nat.cast_mul]
  ring

private theorem finite_cover (X : ℕ) :
    let B := range (X+1)
    ((Icc 1 (X^3)).filter fun m => IsThreeCarmichael m ∧ IsImprimitive m).card ≤
      ∑ v ∈ B ×ˢ B ×ˢ B, (family X v).card := by
  classical
  intro B
  let F (v : ℕ × ℕ × ℕ) := (family X v).image fun g => (g*v.1+1)*(g*v.2.1+1)*(g*v.2.2+1)
  refine le_trans (b := ((B ×ˢ B ×ˢ B).biUnion F).card) (card_le_card ?_)
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  intro m hm
  obtain ⟨hx,hm,hi⟩ := mem_filter.mp hm
  obtain ⟨a,b,c,g,ha,hb,hc,hg,ab,ac,bc,hk,pp,eg,el,em⟩ := shape hm
  unfold IsImprimitive at hi
  rw [el,eg,pow_two] at hi
  have hd : a*b*c < g := lt_of_mul_lt_mul_left hi (Nat.zero_le _)
  have hs : g^3*(a*b*c) ≤ X^3 := volume.trans (em.symm.le.trans (mem_Icc.mp hx).2)
  have gu : g ≤ X := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hs)
  have bound (z : ℕ) (h : z ∣ a*b*c) : z ∈ B := mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_of_dvd (by positivity) h).trans (hd.le.trans gu)))
  apply mem_biUnion.mpr
  refine ⟨(a,b,c),mem_product.mpr ⟨bound a (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    mem_product.mpr ⟨bound b (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),bound c (dvd_mul_left _ _)⟩⟩,?_⟩
  exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_Icc.mpr ⟨hg,gu⟩,ha,hb,hc,ab,ac,bc,hk,pp,hd,hs⟩,em.symm⟩

set_option maxHeartbeats 800000 in
/-- The imprimitive three-prime contribution in Granville and Pomerance's
estimate is o(X) up to X³. Only the upper Chebyshev estimate is used. -/
theorem sparse_triples : Tendsto (fun X : ℕ =>
    (↑((Icc 1 (X^3)).filter fun m => IsThreeCarmichael m ∧ IsImprimitive m).card : ℝ) / X)
    atTop (nhds 0) := by
  classical
  let w (a : ℕ) := ((a:ℝ)^(4/3:ℝ))⁻¹
  let W (v : ℕ × ℕ × ℕ) := w v.1 * (w v.2.1 * w v.2.2)
  have hW : Summable W := summable_weight
  let f (X : ℕ) (v : ℕ × ℕ × ℕ) := (↑(family X v).card : ℝ) / X
  have h0 (X : ℕ) (v) : 0 ≤ f X v := by unfold f; positivity
  have hb (X : ℕ) (v) : f X v ≤ W v := weight X v.1 v.2.1 v.2.2
  have ht : Tendsto (fun X => ∑' v, f X v) atTop (nhds 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hW
      (fun v => one_family v.1 v.2.1 v.2.2)
      (Eventually.of_forall fun X v => by rw [Real.norm_of_nonneg (h0 X v)]; exact hb X v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro X; positivity
  intro X
  have h := (hW.of_nonneg_of_le (h0 X) (hb X)).sum_le_tsum
    (range (X+1) ×ˢ range (X+1) ×ˢ range (X+1)) (fun v _ => h0 X v)
  apply le_trans _ h
  unfold f
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast finite_cover X

private def smallShapes (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let B := Icc 1 ((32^k)^3)
  (B ×ˢ B ×ˢ B).filter fun v => v.1 * v.2.1 * v.2.2 ≤ 8^k

private noncomputable def largeShapes (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let B := Icc 1 ((32^k)^3)
  (B ×ˢ B ×ˢ B).filter fun v =>
    let (a,b,c) := v
    8^k < a*b*c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    ∃ g : ℕ, 0 < g ∧ g ≤ a*b*c ∧ g^3*(a*b*c) ≤ (32^k)^3 ∧
      a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)

/-- Only the least positive common factor in a normalized family can occur
in a primitive triple. This counts shapes even without testing primality. -/
theorem primitive_cover (k : ℕ) :
    ((Icc 1 ((32^k)^3)).filter fun m => IsThreeCarmichael m ∧ IsPrimitive m).card ≤
      (smallShapes k).card + (largeShapes k).card := by
  let S (a b c : ℕ) := {g : ℕ | 0 < g ∧ a ∣ g*(b*c)+(b+c) ∧
      b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)}
  let F (v : ℕ × ℕ × ℕ) :=
    let g := sInf (S v.1 v.2.1 v.2.2)
    (g*v.1+1)*(g*v.2.1+1)*(g*v.2.2+1)
  refine le_trans (b := (smallShapes k ∪ largeShapes k).card)
    (card_le_card_of_surjOn F ?_) (card_union_le ..)
  intro m hm
  obtain ⟨hx,hm,hi⟩ := mem_filter.mp (show m ∈ (Icc 1 ((32^k)^3)).filter
    (fun m => IsThreeCarmichael m ∧ IsPrimitive m) from hm)
  obtain ⟨a,b,c,g,ha,hb,hc,hg,ab,ac,bc,hk,-,eg,el,em⟩ := shape hm
  unfold IsPrimitive at hi
  rw [eg,el,pow_two] at hi
  have gu := Nat.le_of_mul_le_mul_left hi hg
  have gv : g ∈ S a b c := ⟨hg,hk⟩
  have gh : sInf (S a b c) = g := by
    have hh := Nat.sInf_mem (s := S a b c) ⟨g,gv⟩
    have hr := same_residue ab ac bc hh.2 hk
    have hl := Nat.sInf_le gv
    have hp := hh.1
    have eq := (Nat.ModEq.sub_right (show 1 ≤ sInf (S a b c) from hp)
      (show 1 ≤ g from hg) hr).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have hX : g^3*(a*b*c) ≤ (32^k)^3 := volume.trans (em.symm.le.trans (mem_Icc.mp hx).2)
  have pu : a*b*c ≤ (32^k)^3 := (Nat.le_mul_of_pos_left _ (by positivity)).trans hX
  have box : (a,b,c) ∈ Icc 1 ((32^k)^3) ×ˢ Icc 1 ((32^k)^3) ×ˢ Icc 1 ((32^k)^3) := by
    have bd (n : ℕ) (hn : 0 < n) (dn : n ∣ a*b*c) : n ∈ Icc 1 ((32^k)^3) :=
      mem_Icc.mpr ⟨hn,(Nat.le_of_dvd (by positivity) dn).trans pu⟩
    exact mem_product.mpr ⟨bd a ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
      mem_product.mpr ⟨bd b hb (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),bd c hc (dvd_mul_left _ _)⟩⟩
  refine ⟨(a,b,c),?_,?_⟩
  · apply mem_union.mpr
    rcases le_or_gt (a*b*c) (8^k) with hl|hl
    · exact Or.inl (mem_filter.mpr ⟨box,hl⟩)
    · exact Or.inr (mem_filter.mpr ⟨box,hl,ab,ac,bc,g,hg,gu,hX,hk⟩)
  · simpa only [F,gh] using em.symm

private theorem small_bound : ∃ C : ℝ, ∀ k : ℕ, ((smallShapes k).card : ℝ) ≤ C*16^k := by
  let w (a : ℕ) := ((a:ℝ)^(4/3:ℝ))⁻¹
  have hw0 : 0 ≤ w := fun a => by dsimp [w]; positivity
  let W (v : ℕ × ℕ × ℕ) := w v.1 * (w v.2.1 * w v.2.2)
  have hW : Summable W := summable_weight
  refine ⟨∑' v, W v, fun k => ?_⟩
  have hu := hW.sum_le_tsum (smallShapes k) (fun v _ =>
    mul_nonneg (hw0 v.1) (mul_nonneg (hw0 v.2.1) (hw0 v.2.2)))
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 16^k))
  rw [sum_mul, show (↑(smallShapes k).card : ℝ) = ∑ _v ∈ smallShapes k, (1:ℝ) by simp]
  refine sum_le_sum ?_
  rintro ⟨a,b,c⟩ h
  obtain ⟨hv,hp⟩ := mem_filter.mp h
  obtain ⟨ha,hbc⟩ := mem_product.mp hv
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have pa : 0 < a := (mem_Icc.mp ha).1
  have pb : 0 < b := (mem_Icc.mp hb).1
  have pc : 0 < c := (mem_Icc.mp hc).1
  change a*b*c ≤ 8^k at hp
  change 1 ≤ w a * (w b * w c) * (16:ℝ)^k
  unfold w
  rw [← mul_inv, ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, inv_mul_eq_div,
    le_div_iff₀ (by positivity), one_mul]
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (4/3:ℝ)*(↑(3:ℕ)) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
  have he : ((8:ℕ)^k)^4 = (16^k)^3 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 4, mul_comm k 3, pow_mul, pow_mul]
    norm_num
  exact_mod_cast (Nat.pow_le_pow_left hp 4).trans he.le

private theorem few_small : ∀ᶠ k : ℕ in atTop, k^5*(smallShapes k).card ≤ 32^k := by
  obtain ⟨C,hC⟩ := small_bound
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ)<2)).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk
  have hl : (k:ℝ)^5*C ≤ 2^k := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_comm C] at hk
    exact hk.le
  have ht : (k:ℝ)^5*(smallShapes k).card ≤ 32^k := calc
    _ ≤ (k:ℝ)^5*(C*16^k) := mul_le_mul_of_nonneg_left (hC k) (by positivity)
    _ = (k:ℝ)^5*C*16^k := (mul_assoc ..).symm
    _ ≤ 2^k*16^k := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = 32^k := by rw [← mul_pow]; norm_num
  exact_mod_cast ht

private theorem three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (a : p-1 ∣ p*q*r-1) (b : q-1 ∣ p*q*r-1)
    (c : r-1 ∣ p*q*r-1) : IsThreeCarmichael (p*q*r) := by
  have h1 : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have h2 : 1 < p*q*r := by nlinarith [hr.two_le]
  have hpq := (Nat.coprime_primes hp hq).mpr pq.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have hqr := (Nat.coprime_primes hq hr).mpr qr.ne
  have fs : (p*q*r).primeFactors = {p,q,r} := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,hq.primeFactors,hr.primeFactors]
    ext x; simp
  have hs := (Nat.squarefree_mul (hpr.mul_left hqr)).mpr
    ⟨(Nat.squarefree_mul hpq).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩,hr.prime.squarefree⟩
  refine ⟨⟨h2,Nat.not_prime_mul h1.ne' hr.ne_one,hs,?_⟩,
    card_eq_three.mpr ⟨p,q,r,pq.ne,(pq.trans qr).ne,qr.ne,fs⟩⟩
  intro z hz
  simp only [fs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

theorem chernick {t : ℕ} (ht : 0 < t) (h : (6*t+1).Prime ∧ (12*t+1).Prime ∧ (18*t+1).Prime) :
    IsThreeCarmichael ((6*t+1)*(12*t+1)*(18*t+1)) := by
  have hd : 36*t ∣ (6*t+1)*(12*t+1)*(18*t+1)-1 := by
    refine ⟨36*t^2+11*t+1,?_⟩
    rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]
    ring
  apply three h.1 h.2.1 h.2.2 (by omega) (by omega)
  · rw [Nat.add_sub_cancel]; exact dvd_trans (Nat.mul_dvd_mul_right (by decide : 6 ∣ 36) t) hd
  · rw [Nat.add_sub_cancel]; exact dvd_trans (Nat.mul_dvd_mul_right (by decide : 12 ∣ 36) t) hd
  · rw [Nat.add_sub_cancel]; exact dvd_trans (Nat.mul_dvd_mul_right (by decide : 18 ∣ 36) t) hd

private theorem denominator (h : H3) : ∀ᶠ k : ℕ in atTop,
    32^k ≤ k^4 * ((Icc 1 ((32^k)^3)).filter IsThreeCarmichael).card := by
  filter_upwards [h] with k hk
  apply le_trans hk
  apply Nat.mul_le_mul_left
  let f (t : ℕ) := (6*t+1)*(12*t+1)*(18*t+1)
  have hf : StrictMono f := by
    intro u v huv
    unfold f
    gcongr
  apply card_le_card_of_injOn f _ hf.injective.injOn
  intro t ht
  obtain ⟨hx,hp⟩ := mem_filter.mp ht
  obtain ⟨ht,hu⟩ := mem_Icc.mp hx
  have he := (Nat.le_div_iff_mul_le (by decide : 0 < 19)).mp hu
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (by unfold f; positivity),?_⟩,chernick ht hp⟩
  unfold f
  rw [pow_succ, pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

private def tally (P : ℕ → Prop) [DecidablePred P] (N : ℕ) := ((Icc 1 N).filter P).card

private theorem tally_mono (P : ℕ → Prop) [DecidablePred P] : Monotone (tally P) := by
  intro M N h
  apply card_le_card
  intro m hm
  obtain ⟨hx,hp⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans h⟩,hp⟩

private theorem bracket (N : ℕ) (h : 0 < N) :
    (32^Nat.log 32768 N)^3 ≤ N ∧ N ≤ (32^(Nat.log 32768 N + 1))^3 := by
  have e (k : ℕ) : ((32:ℕ)^k)^3 = 32768^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e,e]
  exact ⟨Nat.pow_log_le_self _ h.ne', (Nat.lt_pow_succ_log_self (by decide : 1 < 32768) N).le⟩

set_option maxHeartbeats 650000 in
private theorem transfer (P G B : ℕ → Prop) [DecidablePred P] [DecidablePred G] [DecidablePred B]
    (ex : ∀ m, ¬ G m ↔ B m)
    (d : ℕ → ℕ) (hd : Monotone d)
    (hl : ∀ᶠ k : ℕ in atTop, 32^k ≤ d k * tally P ((32^k)^3))
    (hu : Tendsto (fun k : ℕ => (↑(d k * tally (fun m => P m ∧ B m) ((32^k)^3)) : ℝ) / 32^k)
      atTop (nhds 0)) :
    Tendsto (fun N => (↑(tally (fun m => P m ∧ G m) N) : ℝ) / tally P N) atTop (nhds 1) := by
  let K := Nat.log 32768
  have ht : Tendsto K atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (32768^b),eventually_ge_atTop 1] with n hn hp
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 32768) (by omega : n ≠ 0)).mpr hn
  let A (N : ℕ) := tally (fun m => P m ∧ B m) N
  have hh : ∀ᶠ N : ℕ in atTop, 32^(K N) ≤ d (K N + 1) * tally P N := by
    filter_upwards [ht.eventually hl,eventually_ge_atTop 1] with N h hn
    exact h.trans (Nat.mul_le_mul (hd (Nat.le_succ _)) (tally_mono P (bracket N hn).1))
  have hp : ∀ᶠ N : ℕ in atTop, 0 < (tally P N : ℝ) := by
    filter_upwards [hh] with N h
    exact_mod_cast Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h)
  have hz : Tendsto (fun N => (A N : ℝ) / tally P N) atTop (nhds 0) := by
    have hv := (hu.comp ((tendsto_add_atTop_nat 1).comp ht)).const_mul 32
    rw [mul_zero] at hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    · exact Eventually.of_forall (fun N => by positivity)
    filter_upwards [hh,hp,eventually_ge_atTop 1] with N lo pos hn
    have hle : A N ≤ A ((32^(K N+1))^3) := tally_mono _ (bracket N hn).2
    change (A N : ℝ) / tally P N ≤ 32 * (↑(d (K N + 1) * A ((32^(K N + 1))^3)) / 32^(K N+1))
    rw [← mul_div_assoc, div_le_div_iff₀ pos (by positivity)]
    have step : A N * 32^(K N+1) ≤ 32*(d (K N + 1) * A ((32^(K N + 1))^3))*tally P N := calc
      _ = A N * 32^(K N)*32 := by rw [pow_succ, mul_assoc]
      _ ≤ A ((32^(K N + 1))^3) * (d (K N + 1)*tally P N)*32 := by gcongr
      _ = _ := by ring
    exact_mod_cast step
  have hsub := (tendsto_const_nhds (x := (1:ℝ))).sub hz
  rw [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards [hp] with N hn
  have ha : tally (fun m => P m ∧ G m) N + A N = tally P N := by
    have e := card_filter_add_card_filter_not (s := (Icc 1 N).filter P) G
    have ec : (((Icc 1 N).filter P).filter (fun m => ¬ G m)) = ((Icc 1 N).filter P).filter B :=
      filter_congr (fun m _ => ex m)
    rw [ec,filter_filter,filter_filter] at e
    exact e
  have he : (↑(tally (fun m => P m ∧ G m) N) : ℝ) + A N = tally P N := by exact_mod_cast ha
  change 1 - (A N : ℝ) / tally P N = _
  rw [← div_self hn.ne', ← sub_div, sub_eq_iff_eq_add.mpr he.symm]

private theorem all_upper (h : H2) :
    Tendsto (fun k : ℕ =>
      (↑(1 * tally (fun m => IsCarmichael m ∧ IsImprimitive m) ((32^k)^3)) : ℝ) / 32^k)
      atTop (nhds 0) := by
  have ht : Tendsto (fun k : ℕ => (32:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hs := (sparse_triples.add h).comp ht
  rw [add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
  · intro k; positivity
  intro k
  let X := (32:ℕ)^k
  let S := Icc 1 (X^3)
  have key : tally (fun m => IsCarmichael m ∧ IsImprimitive m) (X^3) ≤
      (S.filter fun m => IsThreeCarmichael m ∧ IsImprimitive m).card +
      (S.filter fun m => IsCarmichael m ∧ IsImprimitive m ∧ m.primeFactors.card ≠ 3).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro m hm
    obtain ⟨hm,hp,hi⟩ := mem_filter.mp hm
    by_cases h3 : m.primeFactors.card = 3
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,⟨hp,h3⟩,hi⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,hp,hi,h3⟩))
  simp only [Function.comp_apply, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast key) (by positivity)

private theorem three_upper (h : H4) :
    Tendsto (fun k : ℕ =>
      (↑(k^4 * tally (fun m => IsThreeCarmichael m ∧ IsPrimitive m) ((32^k)^3)) : ℝ) / 32^k)
      atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop 2)
  · exact Eventually.of_forall (fun k => by positivity)
  filter_upwards [few_small,h,eventually_ge_atTop 1] with k hs hl hk
  change k^5 * (largeShapes k).card ≤ 32^k at hl
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) hp]
  have hb := (Nat.mul_le_mul_left (k^5) (primitive_cover k)).trans
    ((Nat.left_distrib ..).le.trans (Nat.add_le_add hs hl))
  rw [pow_succ k 4, mul_comm (k^4), mul_assoc k, mul_comm k, ← two_mul] at hb
  exact_mod_cast hb

theorem both (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    Tendsto (fun N => (↑(tally (fun m => IsCarmichael m ∧ IsPrimitive m) N) : ℝ) /
      tally IsCarmichael N) atTop (nhds 1) ∧
    Tendsto (fun N => (↑(tally (fun m => IsThreeCarmichael m ∧ IsImprimitive m) N) : ℝ) /
      tally IsThreeCarmichael N) atTop (nhds 1) := by
  refine ⟨transfer IsCarmichael IsPrimitive IsImprimitive (fun m => not_le) (fun _ => 1)
      monotone_const ?_ (all_upper h2),
    transfer IsThreeCarmichael IsImprimitive IsPrimitive (fun m => not_lt) (fun k => k^4)
      (fun _ _ h => Nat.pow_le_pow_left h _) (denominator h3) (three_upper h4)⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 32)).eventually h1]
    with k hk
  rw [one_mul]
  exact hk

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a328935.main := both

end OMA.R_oeis_a328935_R1
