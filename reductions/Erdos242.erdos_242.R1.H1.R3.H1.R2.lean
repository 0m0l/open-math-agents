import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3
import Mathlib

/-!
# Factor counts at the two endpoints

Write D(M) for the residues of the divisors of M modulo s. A missing
residue r limits the number of factors, counted with multiplicity, whose
powers reach r. Each such factor must add at least one new residue to
the running divisor set, even when the initial cofactor Y is large.

At the first endpoint the forbidden ratios are -1 and -p, at the last
endpoint just -1. Each gives a packing bound in the unit group. When
s divides p²-p+1 three translates are disjoint at the first endpoint.
The resulting tests use ordinary factors of the two linear forms, and
allow composite moduli and repeated or grouped factors.

The first step is the general growth lemma, proved below. The remaining
arithmetic question asks for a linear divisor congruence under the
simultaneous factor bounds.
-/

namespace OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R2
open Finset
open OMA.R_Erdos242_erdos_242_R1_H1_R3

/-- Factor growth from a cofactor with arbitrary divisor support. -/
def H1 : Prop :=
  ∀ (s : ℕ) [NeZero s] (M Y : ℕ) (L : List ℕ) (T : Set (ZMod s)),
    0 < M → L.prod * Y ∣ M →
    (∀ d : ℕ, d ∣ M → (d : ZMod s) ∉ T) →
    (∀ a ∈ L, ∃ k : ℕ, (a : ZMod s) ^ k ∈ T) →
    L.length + (Y.divisors.image (fun d : ℕ => (d : ZMod s))).card ≤
      (M.divisors.image (fun d : ℕ => (d : ZMod s))).card

/-- The covering problem restricted by cofactor size and factor counts. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 1 →
    (∀ l : ℕ, l.Prime → l ∣ ((p+3)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((3*p+1)/4) → l%3=1) →
    (∀ l : ℕ, l.Prime → l ∣ ((p+7)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∀ l : ℕ, l.Prime → l ∣ ((7*p+1)/4) → (l%7=1 ∨ l%7=2 ∨ l%7=4)) →
    (∃ q : ℕ, q.Prime ∧ 7 < q ∧ q < p ∧ q%4=3 ∧ q ∣ p^2+1-p) →
    (∀ (s X N : ℕ) [NeZero s], 7 < s → s < p → 4*X = p+s → 4*N = p*s+1 →
      ∀ M : ℕ, M = X ∨ M = N → ∀ (L : List ℕ) (Y : ℕ), L.prod * Y ∣ M →
      (∀ a ∈ L, ∃ k : ℕ, (a : ZMod s)^k = -1 ∨ (M = X ∧ (a : ZMod s)^k = -(p : ZMod s))) →
      let w := L.length + (Y.divisors.image (fun d : ℕ => (d : ZMod s))).card
      2*w ≤ s.totient ∧ (M = X → s ∣ p^2+1-p → 3*w ≤ s.totient)) →
    ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X = p+s ∧ 4*N = p*s+1 ∧
      ((∃ u v : ℕ, u ∣ X ∧ v ∣ X ∧ (s ∣ v+u ∨ s ∣ p*v+u)) ∨
       (∃ u v : ℕ, u ∣ N ∧ v ∣ N ∧ s ∣ v+u))

theorem factor_growth : H1 := by
  intro s _ M Y L T hm hdiv hmiss hpow
  let D (n : ℕ) := n.divisors.image (fun d : ℕ => (d : ZMod s))
  have mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : D a ⊆ D b := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1.trans h,hb.ne'⟩,rfl⟩
  suffices L.length + (D Y).card ≤ (D (L.prod * Y)).card from
    this.trans (card_le_card (mono hdiv hm))
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, mul_assoc] at hdiv ⊢
    let b := L.prod * Y
    have hab : 0 < a*b := Nat.pos_of_dvd_of_pos hdiv hm
    have db : b ∣ a*b := dvd_mul_left _ _
    have hb := Nat.pos_of_dvd_of_pos db hab
    have prev := ih (db.trans hdiv) (fun u hu => hpow u (List.mem_cons_of_mem _ hu))
    have step : (D b).card < (D (a*b)).card := by
      apply card_lt_card
      refine ⟨mono db hab, ?_⟩
      intro back
      obtain ⟨k,hk⟩ := hpow a (by simp)
      have closed (i : ℕ) : (a : ZMod s)^i ∈ D b := by
        induction i with
        | zero =>
          rw [pow_zero]
          exact mem_image.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hb.ne'⟩,Nat.cast_one⟩
        | succ i hi =>
          obtain ⟨d,hd,e⟩ := mem_image.mp hi
          apply back
          refine mem_image.mpr ⟨a*d,Nat.mem_divisors.mpr
            ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hd).1,hab.ne'⟩,?_⟩
          rw [Nat.cast_mul,e,pow_succ']
      obtain ⟨d,hd,e⟩ := mem_image.mp (closed k)
      exact hmiss d ((Nat.mem_divisors.mp hd).1.trans (db.trans hdiv)) (e.symm ▸ hk)
    rw [List.length_cons]
    change L.length + (D Y).card ≤ (D b).card at prev
    change L.length + 1 + (D Y).card ≤ (D (a*b)).card
    omega

-- Counting translates by summing adjacent indicators along each orbit.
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

private lemma packing (s : ℕ) [NeZero s] (r : ZMod s) (D : Finset (ZMod s))
    (hr : IsUnit r) (hu : ∀ x ∈ D, IsUnit x) (hd : ∀ x ∈ D, r * x ∉ D)
    (t : ℕ) (ht : t = 2 ∨ r ^ t = 1) :
    t * D.card ≤ t / 2 * s.totient := by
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

private lemma endpoint_bound (grow : H1) {p s M X : ℕ} [NeZero s]
    (co : s.Coprime M) (cp : s.Coprime p) (hm : 0 < M)
    (avoid : ∀ u v : ℕ, u ∣ M → v ∣ M → ¬ s ∣ v+u ∧ (M = X → ¬ s ∣ p*v+u))
    (L : List ℕ) (Y : ℕ) (hdiv : L.prod * Y ∣ M)
    (hpow : ∀ a ∈ L, ∃ k : ℕ, (a : ZMod s)^k = -1 ∨ (M = X ∧ (a : ZMod s)^k = -(p : ZMod s))) :
    let w := L.length + (Y.divisors.image (fun d : ℕ => (d : ZMod s))).card
    2*w ≤ s.totient ∧ (M = X → s ∣ p^2+1-p → 3*w ≤ s.totient) := by
  let D := M.divisors.image (fun d : ℕ => (d : ZMod s))
  let T : Set (ZMod s) := {r | r = -1 ∨ (M = X ∧ r = -(p : ZMod s))}
  have sep (r : ZMod s) (hr : r ∈ T) (x : ZMod s) (hx : x ∈ D) : r*x ∉ D := by
    intro he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,e⟩ := mem_image.mp he
    have h := avoid u v (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1
    rcases hr with rfl | ⟨hx,rfl⟩
    · apply h.1
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, e, neg_one_mul, add_neg_cancel]
    · apply h.2 hx
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, e, neg_mul, add_neg_cancel]
  have units (x : ZMod s) (hx : x ∈ D) : IsUnit x := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [← ZMod.coe_unitOfCoprime d (co.of_dvd_right (Nat.mem_divisors.mp hd).1).symm]
    exact Units.isUnit _
  have miss (d : ℕ) (hd : d ∣ M) : (d : ZMod s) ∉ T := by
    intro hr
    have ho : (1 : ZMod s) ∈ D :=
      mem_image.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,Nat.cast_one⟩
    apply sep _ hr 1 ho
    rw [mul_one]
    exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,rfl⟩
  have lower := grow s M Y L T hm hdiv miss hpow
  constructor
  · have h := packing s (-1) D isUnit_one.neg units (sep _ (Or.inl rfl)) 2 (.inl rfl)
    exact (Nat.mul_le_mul_left 2 lower).trans (by simpa using h)
  · intro eq phase
    have up : IsUnit (p : ZMod s) := by
      rw [← ZMod.coe_unitOfCoprime p cp.symm]
      exact Units.isUnit _
    have cube : (-(p : ZMod s))^3 = 1 := by
      have h := phaseIff.mpr phase
      linear_combination -((p : ZMod s) + 1) * h
    have h := packing s (-(p : ZMod s)) D up.neg units
      (sep _ (Or.inr ⟨eq,rfl⟩)) 3 (.inr cube)
    exact (Nat.mul_le_mul_left 3 lower).trans (by simpa using h)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1_H1_R3.H1 := by
  intro grow cover p hp hm a b c d eligible _
  suffices ∃ s X N : ℕ, 7 < s ∧ s < p ∧ 4*X = p+s ∧ 4*N = p*s+1 ∧
      ((∃ u v : ℕ, u ∣ X ∧ v ∣ X ∧ (s ∣ v+u ∨ s ∣ p*v+u)) ∨
       (∃ u v : ℕ, u ∣ N ∧ v ∣ N ∧ s ∣ v+u)) by
    obtain ⟨s,X,N,lo,hi,ex,en,h⟩ := this
    refine ⟨s,X,N,lo,hi,ex,en,?_⟩
    have hs : 2 < s := by omega
    rcases h with ⟨u,v,hu,hv,h⟩ | ⟨u,v,hu,hv,h⟩
    · left
      apply (firstFrame hp hs hi ex).mp
      apply (splitFirst hp hs hi ex).mpr
      rcases h with h | h
      · left
        have co := (firstUnit hp (by omega) hi ex).of_dvd_right (Nat.dvd_mul_left X p)
        exact (blocksTouch hs (by omega) co).mpr ⟨u,v,hu,hv,by simpa using h⟩
      · exact Or.inr ⟨u,v,hu,hv,h⟩
    · right
      obtain ⟨z,hz,he⟩ := (touchSquare (z := 1) (lastUnit en)).mp
        ⟨u,v,hu,hv,by simpa using h⟩
      exact ⟨z,hz,Or.inl (by simpa using he)⟩
  by_contra miss
  apply miss
  apply cover p hp hm a b c d eligible
  intro s X N _ lo hi ex en M hM L Y hdiv hpow
  have co := firstUnit hp (by omega) hi ex
  have cm : s.Coprime M := by
    rcases hM with rfl | rfl
    · exact co.of_dvd_right (Nat.dvd_mul_left _ _)
    · exact lastUnit en
  refine endpoint_bound grow cm (co.of_dvd_right (Nat.dvd_mul_right p X))
    (by omega) ?_ L Y hdiv hpow
  intro u v hu hv
  constructor
  · intro h
    apply miss
    refine ⟨s,X,N,lo,hi,ex,en,?_⟩
    rcases hM with rfl | rfl
    · exact Or.inl ⟨u,v,hu,hv,Or.inl h⟩
    · exact Or.inr ⟨u,v,hu,hv,h⟩
  · rintro rfl h
    exact miss ⟨s,_,N,lo,hi,ex,en,Or.inl ⟨u,v,hu,hv,Or.inr h⟩⟩

end OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R2
