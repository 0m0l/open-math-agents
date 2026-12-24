import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate unweighted prime representations from the cutoff on the product of
the two Goldbach summands. Write the summands as c−u and c+u. Their product
is c²−u². Small centers automatically meet the cutoff, while larger centers
require a quantitatively unbalanced split. Both open conditions follow from
the original target, as proved in the converse below. -/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R1

/-- The first 3000 even inputs beyond the established finite range. -/
def H1 : Prop := ∀ n : ℕ, 4000<n → n≤10000 → Even n →
  (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
    (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime

/-- After removing the product cutoff, find a prime offset and a distinct odd
Goldbach split at the same center. -/
def H2 : Prop := ∀ n : ℕ, 10000<n → Even n → (n-1).Prime ∨
  ∃ c u : ℕ, 0<u ∧ 2<c-u ∧ (c-u).Prime ∧ (c+u).Prime ∧
    (n+1-2*c).Prime ∧ (4*c-1).Prime

/-- If unweighted centers exist but every such center is large, one of them
admits a split farther from its midpoint than the indicated square root. -/
def H3 : Prop := ∀ n : ℕ, 10000<n → Even n → ¬(n-1).Prime →
  let good := fun (c u : ℕ) => 0<u ∧ 2<c-u ∧ (c-u).Prime ∧ (c+u).Prime ∧
    (n+1-2*c).Prime ∧ (4*c-1).Prime
  (∃ c u, good c u) → (∀ c u, good c u → n≤c^2) →
  ∃ c u, good c u ∧ Nat.sqrt (c^2-n)<u

theorem cutoff (n c u : ℕ) (hcu : u≤c) :
    (c-u)*(c+u)<n ↔ c^2<n ∨ Nat.sqrt (c^2-n)<u := by
  have e : (c-u)*(c+u)+u^2=c^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hcu
    rw [Nat.add_sub_cancel_left]; ring
  rw [Nat.sqrt_lt']
  omega

private theorem prime_test (x : ℕ) (hx : 2≤x ∧ x≤10000 ∧
    (if x≤100 then x.Prime else x.Coprime (Nat.factorial 100))) : x.Prime := by
  obtain ⟨lo,hi,h⟩ := hx
  split_ifs at h with small
  · exact h
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega) np
  have bd : x.minFac≤100 := by nlinarith
  have pr := Nat.minFac_prime (show x≠1 by omega)
  have d := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial pr.pos bd)
  exact pr.not_dvd_one (h.gcd_eq_one ▸ d)

private theorem block (b : ℕ) (table : Array ℕ) (test : ∀ j : Fin 50,
    let ok := fun x : ℕ => 2≤x ∧ x≤10000 ∧
      (if x≤100 then x.Prime else x.Coprime (Nat.factorial 100))
    let n:=4002+2*(b+j.val)
    let s:=table[j.val]!
    if s=0 then ok (n-1) else ok s ∧ 5<s ∧ 5*s<n ∧ ok (n-(5+s-1)) ∧ ok (2*(5+s-1)+1)) :
    ∀ i : ℕ, b≤ i → i<b+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime := by
  intro i lo hi
  let j : Fin 50 := ⟨i-b,by omega⟩
  have eq : b+j.val=i := by dsimp [j]; omega
  have T := test j
  dsimp only at T
  rw [eq] at T
  by_cases empty : table[j.val]! = 0
  · rw [if_pos empty] at T; exact Or.inl (prime_test _ T)
  · rw [if_neg empty] at T
    obtain ⟨hs,gt,small,p,q⟩ := T
    exact Or.inr ⟨5,_,by decide,prime_test _ hs,by decide,gt,small,prime_test _ p,prime_test _ q⟩

set_option maxRecDepth 16000 in
private theorem b0 : ∀ i : ℕ, 0≤ i → i<0+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 0 #[0,0,59,0,17,7,0,11,7,0,0,7,19,0,7,7,11,11,7,17,11,19,29,17,0,0,29,31,0,7,7,11,11,7,17,11,0,59,17,0,29,7,31,11,7,0,0,19,37,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b50 : ∀ i : ℕ, 50≤ i → i<50+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 50 #[7,7,11,11,7,0,11,19,101,17,7,29,11,0,0,17,0,59,7,0,11,7,31,11,7,19,0,19,0,0,19,7,29,7,7,11,11,19,0,17,19,47,29,7,29,11,31,59,17,19] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b100 : ∀ i : ℕ, 100≤ i → i<100+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 100 #[0,47,109,47,29,0,71,11,0,0,7,19,11,7,0,0,11,31,17,7,0,0,11,151,17,7,0,11,11,0,0,7,19,11,7,0,0,11,31,17,7,0,11,11,0,17,7,19,0,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b150 : ∀ i : ℕ, 150≤ i → i<150+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 150 #[37,11,19,7,17,11,37,29,17,19,29,31,61,0,29,31,47,59,0,0,11,79,59,7,0,11,11,79,0,7,19,0,79,7,17,11,0,101,11,19,29,7,19,11,29,0,17,19,0,47] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b200 : ∀ i : ℕ, 200≤ i → i<200+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 200 #[7,37,11,7,0,11,19,151,17,7,0,0,31,61,17,7,7,11,11,79,0,17,19,0,37,0,29,11,0,47,7,0,11,7,19,11,7,31,11,19,0,0,19,37,29,7,0,11,11,277] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b250 : ∀ i : ℕ, 250≤ i → i<250+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 250 #[17,7,19,0,59,61,0,19,0,0,11,0,29,7,7,11,7,19,11,17,19,17,19,0,0,29,31,29,7,7,0,11,79,0,17,7,47,11,7,29,11,0,59,17,19,0,7,31,0,29] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b300 : ∀ i : ℕ, 300≤ i → i<300+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 300 #[7,0,11,7,59,11,7,29,11,19,0,17,19,101,29,7,47,11,0,0,17,0,59,7,0,0,7,31,0,7,7,0,11,7,17,11,0,29,11,0,29,7,19,11,7,0,11,19,31,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b350 : ∀ i : ℕ, 350≤ i → i<350+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 350 #[7,0,11,31,109,17,7,61,11,37,0,0,19,61,0,7,0,11,11,7,17,7,19,11,17,0,17,19,31,0,7,31,11,31,7,17,11,109,71,17,19,0,31,0,0,29,0,59,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b400 : ∀ i : ℕ, 400≤ i → i<400+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 400 #[0,7,19,11,7,7,0,11,0,17,17,7,29,7,37,0,17,19,17,19,7,47,11,31,29,17,19,59,37,127,0,29,31,47,79,0,71,11,0,59,7,19,11,7,0,11,19,31,17,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b450 : ∀ i : ℕ, 450≤ i → i<450+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 450 #[37,0,31,241,0,19,7,179,11,0,29,11,19,47,7,0,0,29,0,17,7,0,11,7,37,0,7,19,0,19,7,17,11,0,0,11,0,29,7,7,11,7,31,0,17,19,0,19,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b500 : ∀ i : ℕ, 500≤ i → i<500+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 500 #[11,0,29,11,0,0,7,19,11,7,0,0,11,31,17,7,7,11,11,0,17,17,19,71,7,0,11,29,31,0,7,37,11,61,7,17,11,61,0,17,0,29,31,0,47,7,31,11,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b550 : ∀ i : ℕ, 550≤ i → i<550+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 550 #[0,19,79,0,7,7,0,11,7,0,11,7,71,11,7,29,11,19,47,17,19,59,29,0,47,29,0,71,7,37,11,7,61,0,19,0,17,19,7,0,7,61,11,17,0,17,11,79,0,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b600 : ∀ i : ℕ, 600≤ i → i<600+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 600 #[19,11,31,7,0,11,31,59,17,7,29,11,109,0,17,0,0,61,0,47,7,7,11,7,19,11,17,19,17,19,0,29,29,31,29,7,0,11,37,0,0,7,919,11,7,7,11,11,0,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b650 : ∀ i : ℕ, 650≤ i → i<650+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 650 #[17,0,29,7,0,11,7,31,11,7,37,0,19,127,17,19,0,29,11,109,29,7,19,0,37,0,17,19,7,47,7,37,11,17,19,17,19,439,71,29,0,29,31,0,107,7,0,11,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b700 : ∀ i : ℕ, 700≤ i → i<700+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 700 #[11,7,79,0,7,61,0,19,0,0,11,7,29,7,7,0,11,19,0,17,0,0,11,7,0,7,7,11,11,7,17,11,19,47,17,0,29,29,0,0,7,0,11,7,7,11,7,61,11,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b750 : ∀ i : ℕ, 750≤ i → i<750+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 750 #[0,0,19,0,29,7,7,11,7,0,0,17,19,0,7,0,11,11,7,17,7,19,11,17,19,17,19,31,0,29,31,0,31,7,0,11,0,71,11,7,0,7,19,11,17,0,17,11,31,179] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b800 : ∀ i : ℕ, 800≤ i → i<800+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 800 #[7,19,11,31,37,17,19,31,107,47,37,0,31,61,107,37,7,59,11,0,0,17,19,0,7,0,0,11,0,0,7,7,11,7,0,11,11,19,17,7,19,0,29,31,0,19,0,101,11,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b850 : ∀ i : ℕ, 850≤ i → i<850+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 850 #[0,7,19,11,17,0,17,11,0,47,7,19,11,7,37,11,19,31,0,19,0,0,31,7,0,7,7,11,11,7,17,11,19,47,17,19,29,29,31,0,29,0,71,47,7,0,7,109,11,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b900 : ∀ i : ℕ, 900≤ i → i<900+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 900 #[0,17,11,0,137,7,0,11,7,37,0,7,31,0,19,7,17,11,7,0,11,0,29,17,0,0,7,31,0,7,0,11,11,0,0,7,19,11,7,0,0,11,31,17,7,7,11,11,0,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b950 : ∀ i : ℕ, 950≤ i → i<950+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 950 #[17,0,59,7,37,11,7,31,11,19,37,0,19,0,29,31,7,29,7,0,11,17,19,17,7,79,0,29,31,17,19,7,59,11,109,29,17,19,47,37,0,101,29,0,47,7,37,11,7,127] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1000 : ∀ i : ℕ, 1000≤ i → i<1000+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1000 #[11,19,79,0,19,0,29,31,7,29,7,151,11,17,0,17,19,79,0,7,31,0,31,0,17,11,0,71,7,19,11,7,19,0,19,31,0,19,7,0,11,7,29,11,0,0,11,19,47,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1050 : ∀ i : ℕ, 1050≤ i → i<1050+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1050 #[0,11,11,31,17,7,0,11,47,37,0,7,31,11,37,0,0,11,61,47,7,0,11,11,79,0,7,19,11,109,7,0,11,31,137,17,0,29,11,109,47,7,19,11,107,37,17,19,0,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1100 : ∀ i : ℕ, 1100≤ i → i<1100+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1100 #[47,0,29,7,7,0,7,61,0,17,0,17,11,7,0,7,19,11,17,7,17,11,31,0,17,19,29,31,0,59,11,0,59,7,0,0,7,61,0,7,7,11,11,0,17,11,19,29,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1150 : ∀ i : ℕ, 1150≤ i → i<1150+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1150 #[0,29,31,17,7,0,11,11,0,17,7,0,11,7,0,11,7,31,0,7,37,0,19,7,17,11,0,29,11,0,0,7,19,0,7,7,0,11,7,0,11,7,29,11,0,29,11,19,0,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1200 : ∀ i : ℕ, 1200≤ i → i<1200+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1200 #[19,11,29,7,17,11,31,59,17,19,0,31,61,0,29,7,71,11,7,47,11,19,131,17,0,0,29,31,101,7,7,11,11,37,0,17,0,149,47,7,0,7,31,11,17,0,17,11,127,47] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1250 : ∀ i : ℕ, 1250≤ i → i<1250+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1250 #[7,19,11,31,37,17,19,31,227,47,0,29,31,127,0,7,61,11,61,7,17,11,61,0,17,0,0,31,7,107,7,0,11,11,0,0,7,19,0,7,0,11,11,7,17,7,19,11,17,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1300 : ∀ i : ℕ, 1300≤ i → i<1300+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1300 #[17,19,31,0,7,31,11,31,7,0,11,151,59,17,7,29,11,61,0,17,19,59,61,7,47,11,0,71,17,0,0,7,109,11,7,7,0,11,37,0,17,7,29,11,0,0,11,19,131,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1350 : ∀ i : ℕ, 1350≤ i → i<1350+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1350 #[0,0,11,31,0,7,7,11,11,0,17,11,19,71,7,19,0,29,0,17,19,7,179,7,37,11,17,19,17,19,0,0,29,31,29,7,7,11,11,0,0,17,19,47,7,0,0,11,31,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1400 : ∀ i : ℕ, 1400≤ i → i<1400+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1400 #[7,0,11,11,127,17,7,19,11,37,37,0,19,0,0,37,0,29,7,7,0,7,19,11,17,7,17,11,0,29,17,0,29,7,0,0,7,31,11,7,7,0,11,61,17,17,7,29,11,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1450 : ∀ i : ℕ, 1450≤ i → i<1450+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1450 #[29,17,19,0,7,0,11,29,0,17,7,37,11,7,19,11,19,61,17,19,31,29,31,0,0,31,79,149,7,0,0,11,79,0,7,0,11,11,0,17,7,0,11,7,19,0,7,31,0,19] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1500 : ∀ i : ℕ, 1500≤ i → i<1500+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1500 #[0,17,11,7,29,7,0,11,17,0,17,7,31,0,7,31,11,19,7,0,11,0,29,17,7,29,7,61,0,17,19,17,19,7,0,11,31,29,17,0,59,11,211,71,7,19,11,79,37,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1550 : ∀ i : ℕ, 1550≤ i → i<1550+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1550 #[19,0,59,47,0,29,7,151,11,7,0,11,19,0,0,7,61,11,7,7,11,11,151,17,17,0,29,31,127,0,7,31,11,37,7,17,11,211,0,17,19,29,31,0,59,11,0,71,7,19] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1600 : ∀ i : ℕ, 1600≤ i → i<1600+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1600 #[11,7,211,0,19,0,0,19,7,0,7,7,11,11,0,17,11,19,0,7,19,0,29,0,17,11,0,59,7,19,11,7,19,11,19,31,17,19,31,29,31,0,29,31,79,59,7,79,0,59] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1650 : ∀ i : ℕ, 1650≤ i → i<1650+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1650 #[61,17,19,0,0,11,151,29,7,7,0,11,79,17,17,0,0,11,37,29,7,7,11,11,0,0,17,19,47,7,7,11,11,31,0,17,19,179,127,7,29,11,31,101,17,19,0,59,61,47] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1700 : ∀ i : ℕ, 1700≤ i → i<1700+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1700 #[29,7,71,11,37,0,17,19,0,47,7,71,11,7,179,11,0,101,17,19,107,7,31,11,29,0,17,19,0,0,7,109,11,7,7,11,11,61,0,17,0,29,31,0,0,7,31,11,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1750 : ∀ i : ℕ, 1750≤ i → i<1750+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1750 #[11,11,109,0,7,19,11,31,0,17,11,0,71,7,0,11,7,211,0,7,0,11,19,0,0,7,61,11,7,0,0,11,151,17,7,7,0,11,0,17,17,0,59,7,0,0,7,19,11,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1800 : ∀ i : ℕ, 1800≤ i → i<1800+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1800 #[7,0,11,0,17,17,7,29,7,79,0,17,19,17,19,7,47,11,31,0,17,0,59,37,0,59,7,31,11,7,19,11,19,61,0,19,0,29,31,7,0,7,61,0,17,0,17,11,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1850 : ∀ i : ℕ, 1850≤ i → i<1850+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1850 #[7,0,11,17,7,17,7,31,0,17,19,0,19,0,137,11,7,29,7,19,0,17,19,17,19,7,0,11,0,0,17,7,59,7,7,11,11,19,17,17,19,107,29,31,0,29,0,101,37,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1900 : ∀ i : ℕ, 1900≤ i → i<1900+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1900 #[71,7,61,11,17,19,17,19,0,59,29,0,29,7,0,11,7,79,11,7,0,11,19,127,17,7,0,11,31,367,17,7,109,0,37,79,0,19,0,0,11,0,29,7,7,11,7,19,11,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b1950 : ∀ i : ℕ, 1950≤ i → i<1950+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 1950 #[0,17,19,0,29,7,31,11,7,0,11,19,241,0,7,61,0,31,0,17,11,7,59,7,0,0,17,19,17,7,7,0,11,31,17,17,7,71,11,109,29,17,19,47,37,37,0,29,31,47] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2000 : ∀ i : ℕ, 2000≤ i → i<2000+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2000 #[47,7,101,11,0,0,17,19,0,7,7,11,11,7,17,11,19,131,17,0,29,29,31,107,7,31,0,59,37,0,19,7,179,11,0,29,11,19,137,7,0,11,29,0,0,7,0,11,7,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2050 : ∀ i : ℕ, 2050≤ i → i<2050+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2050 #[0,7,109,11,17,0,17,11,0,29,7,0,11,7,37,11,7,31,11,19,37,17,19,0,29,31,61,29,7,229,0,37,61,0,19,0,47,11,7,0,7,19,11,17,7,0,11,31,47,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2100 : ∀ i : ℕ, 2100≤ i → i<2100+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2100 #[7,29,11,37,0,17,19,101,47,0,0,11,31,101,7,0,0,11,0,17,7,0,11,7,37,11,7,19,11,19,37,0,19,31,0,31,0,29,11,7,47,7,19,0,17,0,0,19,0,59] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2150 : ∀ i : ℕ, 2150≤ i → i<2150+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2150 #[7,7,11,7,19,0,17,19,0,19,7,29,11,7,0,11,19,59,17,7,47,11,31,47,17,19,0,59,37,59,29,0,71,11,0,71,7,19,0,7,61,11,19,0,0,11,37,29,7,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2200 : ∀ i : ℕ, 2200≤ i → i<2200+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2200 #[11,11,109,17,17,19,47,59,37,0,29,0,59,37,0,0,7,79,11,7,7,0,11,0,17,17,7,29,7,37,0,17,19,0,19,7,47,11,7,29,11,19,59,17,19,59,29,31,47,29] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2250 : ∀ i : ℕ, 2250≤ i → i<2250+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2250 #[0,71,59,37,59,7,0,11,47,127,0,7,61,0,59,7,17,11,0,0,11,0,29,7,7,11,7,31,11,17,19,0,19,37,29,29,0,29,11,37,0,7,19,11,47,7,17,11,0,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2300 : ∀ i : ℕ, 2300≤ i → i<2300+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2300 #[17,19,29,7,0,11,11,31,17,7,19,0,59,0,0,19,7,59,7,7,0,11,19,0,17,7,107,11,7,29,11,0,149,17,0,59,7,31,0,7,0,11,19,7,0,7,0,11,17,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2350 : ∀ i : ℕ, 2350≤ i → i<2350+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2350 #[17,7,61,0,7,19,0,19,7,0,11,7,29,11,7,0,11,19,0,17,0,47,11,0,47,7,0,11,7,19,0,7,31,11,19,7,17,11,37,0,17,0,29,31,7,47,7,31,11,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2400 : ∀ i : ℕ, 2400≤ i → i<2400+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2400 #[19,0,19,0,59,29,7,29,7,0,0,17,19,17,7,0,11,11,0,0,7,19,11,7,0,11,11,31,17,7,0,0,31,0,17,7,7,11,7,37,11,17,19,0,19,109,0,29,7,29] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2450 : ∀ i : ℕ, 2450≤ i → i<2450+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2450 #[11,7,71,11,19,47,17,19,47,29,31,0,29,31,0,61,0,71,11,7,0,7,19,11,17,0,17,11,31,107,7,0,11,31,0,0,7,31,11,7,7,11,11,61,17,17,19,29,31,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2500 : ∀ i : ℕ, 2500≤ i → i<2500+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2500 #[0,29,31,0,7,0,0,11,7,17,7,7,11,11,0,17,17,19,71,7,0,0,29,31,0,7,7,11,11,0,17,11,19,0,7,19,11,29,7,17,11,31,71,17,19,0,31,79,131,29] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2550 : ∀ i : ℕ, 2550≤ i → i<2550+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2550 #[7,0,11,37,0,17,7,71,11,7,59,11,19,0,17,19,0,29,0,107,11,7,101,7,19,0,17,19,0,19,0,101,11,7,29,7,0,11,17,19,0,7,31,0,29,7,17,11,7,0] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2600 : ∀ i : ℕ, 2600≤ i → i<2600+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2600 #[11,0,29,17,0,47,7,31,11,7,0,11,19,0,17,7,31,11,7,0,0,19,61,17,7,7,11,11,0,17,17,19,59,7,79,11,29,31,0,19,0,0,61,7,29,7,0,11,11,19] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2650 : ∀ i : ℕ, 2650≤ i → i<2650+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2650 #[17,7,19,11,29,0,17,19,31,0,7,0,11,31,7,17,7,151,0,17,0,0,19,7,0,7,7,11,11,7,17,11,19,71,17,0,29,29,0,137,7,31,11,7,37,0,19,109,0,19] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2700 : ∀ i : ℕ, 2700≤ i → i<2700+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2700 #[7,0,11,7,29,11,0,71,11,0,0,7,19,11,7,0,0,11,0,0,7,7,11,7,7,11,11,19,17,17,0,0,29,0,29,7,0,11,7,0,11,7,19,11,7,0,11,19,0,17] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2750 : ∀ i : ℕ, 2750≤ i → i<2750+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2750 #[7,37,11,7,109,0,19,79,17,19,0,29,11,61,29,7,0,11,37,0,17,7,31,0,7,0,11,19,7,17,7,127,11,17,19,17,19,61,101,29,31,29,31,0,47,37,79,59,7,277] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2800 : ∀ i : ℕ, 2800≤ i → i<2800+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2800 #[0,61,211,17,19,7,0,11,151,0,17,0,71,11,0,0,7,19,11,7,7,0,11,31,0,17,7,29,11,7,0,11,19,131,17,7,47,11,0,0,17,19,59,7,0,11,11,31,0,7] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2850 : ∀ i : ℕ, 2850≤ i → i<2850+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2850 #[19,11,59,7,17,11,31,179,17,0,0,31,61,47,7,7,0,11,37,0,17,0,269,11,0,29,7,19,11,7,19,11,19,0,0,19,31,29,7,7,0,11,61,0,17,0,47,11,7,29] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2900 : ∀ i : ℕ, 2900≤ i → i<2900+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2900 #[7,0,11,17,19,0,7,31,0,29,7,17,11,7,0,11,0,29,17,0,47,7,31,11,7,0,11,19,0,0,7,31,11,7,7,0,11,61,17,17,7,0,11,0,29,17,7,59,7,37] (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem b2950 : ∀ i : ℕ, 2950≤ i → i<2950+50 →
    let n:=4002+2*i
    (n-1).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime :=
  block 2950 #[0,17,19,0,19,7,59,11,7,29,11,0,71,17,0,0,7,31,11,7,0,11,11,37,0,7,19,11,31,7,17,11,31,0,17,19,0,31,7,47,11,7,59,11,19,47,17,19,71,29] (by decide +kernel)

theorem first_range : H1 := by
  intro n low high evenN
  obtain ⟨t,ht⟩ := evenN
  let i := t-2001
  have eq : n=4002+2*i := by dsimp [i]; omega
  have cap : i<3000 := by dsimp [i]; omega
  rw [eq]
  by_cases h0_3000 : i<1500
  · by_cases h0_1500 : i<750
    · by_cases h0_750 : i<350
      · by_cases h0_350 : i<150
        · by_cases h0_150 : i<50
          · exact b0 i (by omega) (by omega)
          · by_cases h50_150 : i<100
            · exact b50 i (by omega) (by omega)
            · exact b100 i (by omega) (by omega)
        · by_cases h150_350 : i<250
          · by_cases h150_250 : i<200
            · exact b150 i (by omega) (by omega)
            · exact b200 i (by omega) (by omega)
          · by_cases h250_350 : i<300
            · exact b250 i (by omega) (by omega)
            · exact b300 i (by omega) (by omega)
      · by_cases h350_750 : i<550
        · by_cases h350_550 : i<450
          · by_cases h350_450 : i<400
            · exact b350 i (by omega) (by omega)
            · exact b400 i (by omega) (by omega)
          · by_cases h450_550 : i<500
            · exact b450 i (by omega) (by omega)
            · exact b500 i (by omega) (by omega)
        · by_cases h550_750 : i<650
          · by_cases h550_650 : i<600
            · exact b550 i (by omega) (by omega)
            · exact b600 i (by omega) (by omega)
          · by_cases h650_750 : i<700
            · exact b650 i (by omega) (by omega)
            · exact b700 i (by omega) (by omega)
    · by_cases h750_1500 : i<1100
      · by_cases h750_1100 : i<900
        · by_cases h750_900 : i<800
          · exact b750 i (by omega) (by omega)
          · by_cases h800_900 : i<850
            · exact b800 i (by omega) (by omega)
            · exact b850 i (by omega) (by omega)
        · by_cases h900_1100 : i<1000
          · by_cases h900_1000 : i<950
            · exact b900 i (by omega) (by omega)
            · exact b950 i (by omega) (by omega)
          · by_cases h1000_1100 : i<1050
            · exact b1000 i (by omega) (by omega)
            · exact b1050 i (by omega) (by omega)
      · by_cases h1100_1500 : i<1300
        · by_cases h1100_1300 : i<1200
          · by_cases h1100_1200 : i<1150
            · exact b1100 i (by omega) (by omega)
            · exact b1150 i (by omega) (by omega)
          · by_cases h1200_1300 : i<1250
            · exact b1200 i (by omega) (by omega)
            · exact b1250 i (by omega) (by omega)
        · by_cases h1300_1500 : i<1400
          · by_cases h1300_1400 : i<1350
            · exact b1300 i (by omega) (by omega)
            · exact b1350 i (by omega) (by omega)
          · by_cases h1400_1500 : i<1450
            · exact b1400 i (by omega) (by omega)
            · exact b1450 i (by omega) (by omega)
  · by_cases h1500_3000 : i<2250
    · by_cases h1500_2250 : i<1850
      · by_cases h1500_1850 : i<1650
        · by_cases h1500_1650 : i<1550
          · exact b1500 i (by omega) (by omega)
          · by_cases h1550_1650 : i<1600
            · exact b1550 i (by omega) (by omega)
            · exact b1600 i (by omega) (by omega)
        · by_cases h1650_1850 : i<1750
          · by_cases h1650_1750 : i<1700
            · exact b1650 i (by omega) (by omega)
            · exact b1700 i (by omega) (by omega)
          · by_cases h1750_1850 : i<1800
            · exact b1750 i (by omega) (by omega)
            · exact b1800 i (by omega) (by omega)
      · by_cases h1850_2250 : i<2050
        · by_cases h1850_2050 : i<1950
          · by_cases h1850_1950 : i<1900
            · exact b1850 i (by omega) (by omega)
            · exact b1900 i (by omega) (by omega)
          · by_cases h1950_2050 : i<2000
            · exact b1950 i (by omega) (by omega)
            · exact b2000 i (by omega) (by omega)
        · by_cases h2050_2250 : i<2150
          · by_cases h2050_2150 : i<2100
            · exact b2050 i (by omega) (by omega)
            · exact b2100 i (by omega) (by omega)
          · by_cases h2150_2250 : i<2200
            · exact b2150 i (by omega) (by omega)
            · exact b2200 i (by omega) (by omega)
    · by_cases h2250_3000 : i<2600
      · by_cases h2250_2600 : i<2400
        · by_cases h2250_2400 : i<2300
          · exact b2250 i (by omega) (by omega)
          · by_cases h2300_2400 : i<2350
            · exact b2300 i (by omega) (by omega)
            · exact b2350 i (by omega) (by omega)
        · by_cases h2400_2600 : i<2500
          · by_cases h2400_2500 : i<2450
            · exact b2400 i (by omega) (by omega)
            · exact b2450 i (by omega) (by omega)
          · by_cases h2500_2600 : i<2550
            · exact b2500 i (by omega) (by omega)
            · exact b2550 i (by omega) (by omega)
      · by_cases h2600_3000 : i<2800
        · by_cases h2600_2800 : i<2700
          · by_cases h2600_2700 : i<2650
            · exact b2600 i (by omega) (by omega)
            · exact b2650 i (by omega) (by omega)
          · by_cases h2700_2800 : i<2750
            · exact b2700 i (by omega) (by omega)
            · exact b2750 i (by omega) (by omega)
        · by_cases h2800_3000 : i<2900
          · by_cases h2800_2900 : i<2850
            · exact b2800 i (by omega) (by omega)
            · exact b2850 i (by omega) (by omega)
          · by_cases h2900_3000 : i<2950
            · exact b2900 i (by omega) (by omega)
            · exact b2950 i (by omega) (by omega)

theorem to_center {n r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (rlarge : 2<r) (ordered : r<s) (p : (n-(r+s-1)).Prime)
    (q : (2*(r+s-1)+1).Prime) :
    ∃ c u : ℕ, 0<u ∧ 2<c-u ∧ (c-u).Prime ∧ (c+u).Prime ∧
      (n+1-2*c).Prime ∧ (4*c-1).Prime ∧ c-u=r ∧ c+u=s := by
  obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hs.odd_of_ne_two (by omega)
  let c := i+j+1
  let u := j-i
  have one : c-u=r := by dsimp [c,u]; omega
  have two : c+u=s := by dsimp [c,u]; omega
  have eqp : n+1-2*c=n-(r+s-1) := by dsimp [c]; omega
  have eqq : 4*c-1=2*(r+s-1)+1 := by dsimp [c]; omega
  exact ⟨c,u,by dsimp [u]; omega,one ▸ rlarge,one ▸ hr,two ▸ hs,eqp ▸ p,eqq ▸ q,one,two⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA234809_conjecture_R1_H2_R1.H1 := by
  intro finite_case unweighted long_case n hn he
  by_cases finite : n≤10000
  · exact finite_case n hn finite he
  by_cases pr : (n-1).Prime
  · exact Or.inl pr
  let good := fun c u : ℕ => 0<u ∧ 2<c-u ∧ (c-u).Prime ∧ (c+u).Prime ∧
    (n+1-2*c).Prime ∧ (4*c-1).Prime
  have exists_good : ∃ c u, good c u := (unweighted n (by omega) he).resolve_left pr
  have usable : ∃ c u, good c u ∧ (c^2<n ∨ Nat.sqrt (c^2-n)<u) := by
    by_cases short : ∃ c u, good c u ∧ c^2<n
    · obtain ⟨c,u,g,small⟩ := short
      exact ⟨c,u,g,Or.inl small⟩
    · push Not at short
      obtain ⟨c,u,g,large_gap⟩ := long_case n (by omega) he pr exists_good short
      exact ⟨c,u,g,Or.inr large_gap⟩
  obtain ⟨c,u,⟨up,lo,hp,hq,P,Q⟩,quality⟩ := usable
  have cut := (cutoff n c u (by omega)).mpr quality
  refine Or.inr ⟨c-u,c+u,hp,hq,lo,by omega,cut,?_,?_⟩
  · rwa [show n-((c-u)+(c+u)-1)=n+1-2*c by omega]
  · rwa [show 2*((c-u)+(c+u)-1)+1=4*c-1 by omega]

theorem converse (h : OMA.R_OeisA234809_conjecture_R1_H2_R1.H1) : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun n hn _ he => h n hn he,?_,?_⟩
  · intro n hn he
    rcases h n (by omega) he with pr|⟨r,s,rp,sp,lo,le,_,p,q⟩
    · exact Or.inl pr
    obtain ⟨c,u,up,lo,rp,sp,p,q,_⟩ := to_center rp sp lo le p q
    exact Or.inr ⟨c,u,up,lo,rp,sp,p,q⟩
  · intro n hn he pr
    dsimp only
    intro _ all_large
    obtain ⟨r,s,rp,sp,lo,le,small,p,q⟩ := (h n (by omega) he).resolve_left pr
    obtain ⟨c,u,up,lo,rp,sp,p,q,cr,cs⟩ := to_center rp sp lo le p q
    have good := And.intro up (And.intro lo (And.intro rp (And.intro sp (And.intro p q))))
    have long := all_large c u good
    have cut := (cutoff n c u (by omega)).mp (show (c-u)*(c+u)<n by rwa [cr,cs])
    exact ⟨c,u,good,cut.resolve_left (by omega)⟩

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R1
