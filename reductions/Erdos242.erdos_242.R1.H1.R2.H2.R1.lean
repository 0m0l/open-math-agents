import OMAReductions.R_Erdos242_erdos_242_R1_H1_R2

/-!
# Divisor residues on two progressions

For a modulus s coprime to p, look at the divisors of X modulo s,
where 4X is either s+1 or s+p. In both cases a pair u,v of divisors
with u = -pv modulo s suffices. Complementing v in the first case
and u in the second produces a product of two divisors. Their gcd
and lcm recover the parameters of the corresponding congruence.

Without such a pair the divisor residues and their translate by -p
are disjoint. On an odd cycle of length t this allows only t/2
positions, rounded down. The counting step H1 is proved below.
H2 asks for a divisor pair only on the primes surviving all these
bounds for both progressions. The shifts 3 and 7 remove two more
classes modulo five before the counting argument is needed.
-/

open Finset

namespace OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1

/-- The translates of a set avoiding adjacent positions on a cycle. -/
def H1 : Prop :=
  ∀ (s : ℕ) [NeZero s] (r : ZMod s) (D : Finset (ZMod s)),
    IsUnit r → (∀ x ∈ D, IsUnit x) → (∀ x ∈ D, r * x ∉ D) →
    ∀ t : ℕ, t = 2 ∨ r ^ t = 1 →
      t * D.card ≤ t / 2 * s.totient

/-- The simultaneous sparse case for the two linear progressions. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 1 → p % 5 = 4 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∀ (s X : ℕ) [NeZero s], s.Coprime p → (4 * X = s + 1 ∨ 4 * X = s + p) →
      ∀ t : ℕ, t = 2 ∨ (-(p : ZMod s)) ^ t = 1 →
        t * (X.divisors.image (fun d : ℕ => (d : ZMod s))).card ≤ t / 2 * s.totient) →
    ∃ s X u v : ℕ, 0 < s ∧ s.Coprime p ∧ (4 * X = s + 1 ∨ 4 * X = s + p) ∧
      u ∣ X ∧ v ∣ X ∧ s ∣ u + p * v

private lemma cycle_count {α : Type} [DecidableEq α] (B : Finset α) (E : ℕ → Finset α)
    (hsub : ∀ i, E i ⊆ B) (hcard : ∀ i, (E i).card = (E 0).card)
    (sep : ∀ i, ∀ x ∈ E i, x ∉ E (i + 1)) (t : ℕ) (ht : t = 2 ∨ E t = E 0) :
    t * (E 0).card ≤ t / 2 * B.card := by
  let f (x : α) (i : ℕ) : ℕ := if x ∈ E i then 1 else 0
  have adj (x : α) (i : ℕ) : f x i + f x (i+1) ≤ 1 := by
    by_cases h : x ∈ E i
    · simp [f, h, sep i x h]
    · simp [f, h]; split <;> decide
  have bound (x : α) : ∑ i ∈ range t, f x i ≤ t / 2 := by
    rcases ht with rfl | he
    · simpa [sum_range_succ] using adj x 0
    have last : f x t = f x 0 := by simp [f, he]
    have shift : ∑ i ∈ range t, f x (i+1) = ∑ i ∈ range t, f x i := by
      have h := sum_range_succ' (f x) t
      rw [sum_range_succ, last] at h
      omega
    have h := sum_le_sum (s := range t) (fun i _ => adj x i)
    rw [sum_add_distrib, shift] at h
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
    omega
  have row (i : ℕ) : ∑ x ∈ B, f x i = (E 0).card := by
    simp only [f, sum_boole, Nat.cast_id]
    rw [show B.filter (fun x => x ∈ E i) = E i from by
      ext x
      exact mem_filter.trans ⟨And.right, fun h => ⟨hsub i h, h⟩⟩, hcard]
  calc
    t * (E 0).card = ∑ i ∈ range t, ∑ x ∈ B, f x i := by simp [row]
    _ = ∑ x ∈ B, ∑ i ∈ range t, f x i := sum_comm
    _ ≤ ∑ _x ∈ B, t / 2 := sum_le_sum (fun x _ => bound x)
    _ = _ := by simp [mul_comm]

theorem orbit_bound : H1 := by
  intro s _ r D hr hu hd t ht
  let B := (univ : Finset (ZMod s)ˣ).image (fun z : (ZMod s)ˣ => (z : ZMod s))
  let E := fun i : ℕ => D.image (fun z => r ^ i * z)
  have bc : B.card = s.totient := by
    rw [show B.card = Fintype.card (ZMod s)ˣ by
      exact (card_image_of_injective _ Units.val_injective).trans card_univ]
    exact ZMod.card_units_eq_totient s
  have ec (i : ℕ) : (E i).card = D.card :=
    card_image_of_injective _ (fun _ _ h => (hr.pow i).mul_left_cancel h)
  rw [← bc, ← ec 0]
  apply cycle_count B E _ (fun i => (ec i).trans (ec 0).symm)
  · intro i x hx hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, eq⟩ := mem_image.mp hy
    rw [pow_succ, mul_assoc] at eq
    exact hd b hb (by rw [(hr.pow i).mul_left_cancel eq]; exact ha)
  · exact ht.imp_right fun h => by simp [E, h]
  · intro i x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu'⟩ := (hr.pow i).mul (hu a ha)
    exact mem_image.mpr ⟨u, mem_univ _, hu'⟩

private lemma parameters {X a b : ℕ} (hx : 0 < X) (ha : a ∣ X) (hb : b ∣ X) :
    ∃ g d c : ℕ, 0 < g ∧ 0 < d ∧ 0 < c ∧ X = g * d * c ∧ a * b = g * g * d := by
  have pa := Nat.pos_of_dvd_of_pos ha hx
  have pb := Nat.pos_of_dvd_of_pos hb hx
  have pg := Nat.gcd_pos_of_pos_left b pa
  have pl := Nat.lcm_pos pa pb
  obtain ⟨d, hd⟩ := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  obtain ⟨c, hc⟩ := Nat.lcm_dvd ha hb
  refine ⟨a.gcd b, d, c, pg, Nat.pos_of_dvd_of_pos ⟨_, hd.trans (mul_comm _ _)⟩ pl,
    Nat.pos_of_dvd_of_pos ⟨_, hc.trans (mul_comm _ _)⟩ hx, ?_, ?_⟩
  · rw [← hd, ← hc]
  · rw [← Nat.gcd_mul_lcm, hd, mul_assoc]

private lemma transport_dvd {a b c : ℕ} (h : a ∣ b) (e : b = c) : a ∣ c := e ▸ h

private lemma first {s X p u v : ℕ} (hx : 4 * X = s + 1)
    (hu : u ∣ X) (hv : v ∣ X) (h : s ∣ u + p * v) :
    ∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a := by
  obtain ⟨w, hw⟩ := hv
  have hprod : s ∣ p + 4 * (u * w) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left s p)).mpr
    refine transport_dvd (h.mul_left (4*w)) ?_
    rw [hw] at hx
    nlinarith only [congrArg (fun n : ℕ => p * n) hx]
  obtain ⟨a,d,c,ha,hd,hc,e,f⟩ := parameters (show 0 < X by omega) hu
    (show w ∣ X from ⟨v, by rw [hw, mul_comm]⟩)
  have eq : 4 * a * c * d = s + 1 := by rw [← hx,e]; ring
  refine ⟨a,c,d,ha,hc,hd,?_⟩
  rw [eq, Nat.add_sub_cancel]
  apply (Nat.dvd_add_iff_left (dvd_mul_left s a)).mpr
  refine transport_dvd (hprod.mul_left c) ?_
  rw [f]
  nlinarith only [congrArg (fun n : ℕ => a * n) eq]

private lemma second {s X p u v : ℕ} (hs : 0 < s) (hp : s.Coprime p)
    (hx : 4 * X = s + p) (hu : u ∣ X) (hv : v ∣ X) (h : s ∣ u + p * v) :
    ∃ c d k q : ℕ, 0 < c ∧ 0 < d ∧ k * q = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + q := by
  obtain ⟨w, hw⟩ := hu
  have hprod : s ∣ 4 * (v * w) + 1 := by
    apply hp.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_refl s)).mpr
    refine transport_dvd (h.mul_left (4*w)) ?_
    rw [hw] at hx
    nlinarith only [hx]
  obtain ⟨c,d,a,hc,hd,_,e,f⟩ := parameters (show 0 < X by omega) hv
    (show w ∣ X from ⟨u, by rw [hw, mul_comm]⟩)
  obtain ⟨k, hk⟩ := hprod
  refine ⟨c,d,k,s,hc,hd,?_,a,?_⟩
  · rw [mul_comm k, ← hk, f]
    ring
  · rw [add_comm, ← hx, e]
    ring

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R2.H2 := by
  intro h₁ h₂ p hp hm h5 hbase
  have hp2 := hp.two_le
  have h0 : p % 5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  by_cases h : p % 5 = 2
  · exact Or.inr ⟨1,5,7,3,by decide,by decide,by decide,by omega⟩
  by_cases h' : p % 5 = 3
  · exact Or.inr ⟨1,5,3,7,by decide,by decide,by decide,by omega⟩
  suffices ∃ s X u v : ℕ, 0 < s ∧ s.Coprime p ∧ (4 * X = s + 1 ∨ 4 * X = s + p) ∧
      u ∣ X ∧ v ∣ X ∧ s ∣ u + p * v by
    obtain ⟨s,X,u,v,hs,co,hx,hu,hv,hdiv⟩ := this
    rcases hx with hx | hx
    · exact Or.inl (first hx hu hv hdiv)
    · exact Or.inr (second hs co hx hu hv hdiv)
  by_contra miss
  apply miss
  apply h₂ p hp hm (by omega) hbase
  intro s X _ co hx
  have unit : IsUnit (p : ZMod s) := by
    rw [← ZMod.coe_unitOfCoprime p co.symm]
    exact Units.isUnit _
  have ux : IsUnit (X : ZMod s) := by
    apply isUnit_of_mul_isUnit_left (y := (4 : ZMod s))
    rw [mul_comm, show (4 : ZMod s) = ((4 : ℕ) : ZMod s) by norm_num, ← Nat.cast_mul]
    rcases hx with hx | hx
    · simp [hx]
    · simpa [hx] using unit
  apply h₁ s _ _ unit.neg
  · intro x hx'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx'
    obtain ⟨b,hb⟩ := (Nat.mem_divisors.mp hd).1
    rw [hb, Nat.cast_mul] at ux
    exact isUnit_of_mul_isUnit_left ux
  · intro x hx' hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
    obtain ⟨u,hu,eq⟩ := mem_image.mp hy
    apply miss
    refine ⟨s,X,u,v,NeZero.pos s,co,hx,(Nat.mem_divisors.mp hu).1,
      (Nat.mem_divisors.mp hv).1,?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, eq, neg_mul, neg_add_cancel]

end OMA.R_Erdos242_erdos_242_R1_H1_R2_H2_R1
