import OMAStatements.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

/-! # A finite octal game with a nonperiodic nim-sequence

This formalizes the counterexample of Charlie Eggimann and Leon Grigoruk,
*A Counterexample to Guy's Periodicity Conjecture for Octal Games*,
Hexagon 2612.02164v1, https://hexagonmath.org/abs/2612.02164v1.
The proof uses their labelled power-of-four construction and octal game,
with independently generated and kernel-checked finite certificates.
Arithmetic after the finite prefix is proved symbolically.
-/

namespace GuyPowers

theorem pow_eq_mul {a b : ℕ} (h : a ≤ b) :
    (4 : ℕ)^b = 4^a * 4^(b-a) := by
  rw [← pow_add, Nat.add_sub_of_le h]

theorem quatre_div {s : ℕ} (hs : 0 < s) : 4 ∣ (4 : ℕ)^s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact ⟨4^k, by rw [pow_succ, Nat.mul_comm]⟩

theorem norm_unique {a b x y : ℕ} (hx : ¬ 4 ∣ x) (hy : ¬ 4 ∣ y)
    (h : 4^a * x = 4^b * y) : a = b ∧ x = y := by
  have le_aux : ∀ a b x y : ℕ, ¬ 4 ∣ x → 4^a * x = 4^b * y → b ≤ a := by
    intro a b x y hx' h'
    by_contra hn
    have hlt : a < b := by omega
    rw [pow_eq_mul (Nat.le_of_lt hlt), Nat.mul_assoc] at h'
    have hpow : 0 < (4 : ℕ)^a := Nat.pow_pos (by decide)
    have hxy : x = 4^(b-a) * y := Nat.eq_of_mul_eq_mul_left hpow h'
    have hdiv : 4 ∣ 4^(b-a) := quatre_div (by omega)
    exact hx' (hxy ▸ Nat.dvd_mul_right_of_dvd hdiv y)
  have hab : a = b := by
    have hba := le_aux a b x y hx h
    have hab := le_aux b a y x hy h.symm
    omega
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h⟩

theorem normalize_lt {a b x y : ℕ} (hab : a < b) :
    4^a * x + 4^b * y = 4^a * (x + 4^(b-a) * y) := by
  rw [Nat.mul_add, pow_eq_mul (Nat.le_of_lt hab), Nat.mul_assoc]

end GuyPowers

namespace GuyPowers

private theorem rem_pair {s x y : ℕ} (hs : 0 < s) :
    (x + 4^s*y) % 4 = x % 4 := by
  obtain ⟨k,hk⟩ := quatre_div hs
  rw [hk, Nat.mul_assoc]
  omega

private theorem not_dvd_of_mod {x r : ℕ} (hx : x % 4 = r) (hr : r ≠ 0) : ¬ 4 ∣ x := by
  intro h
  exact hr (hx ▸ Nat.mod_eq_zero_of_dvd h)

private theorem shapeOne_diff {a b c d : ℕ} (hab : a < b) :
    ¬ (4^a*2 + 4^b*2 = 4^c*1 + 4^d*3) := by
  intro h
  have hL : (2 + 4^(b-a)*2) % 4 = 2 := rem_pair (by omega)
  have hL' := not_dvd_of_mod hL (by decide)
  rw [normalize_lt hab] at h
  by_cases hcd : c = d
  · subst d
    rw [← Nat.mul_add, show (1 : ℕ) + 3 = 4 by decide, ← pow_succ, ← Nat.mul_one (4^(c+1))] at h
    have := (norm_unique hL' (by decide : ¬ 4 ∣ (1 : ℕ)) h).2
    omega
  · rcases Nat.lt_or_gt_of_ne hcd with hlt | hgt
    · rw [normalize_lt hlt] at h
      have hR : (1 + 4^(d-c)*3) % 4 = 1 := rem_pair (by omega)
      have := (norm_unique hL' (not_dvd_of_mod hR (by decide)) h).2
      omega
    · rw [Nat.add_comm (4^c*1) _, normalize_lt hgt] at h
      have hR : (3 + 4^(c-d)*1) % 4 = 3 := rem_pair (by omega)
      have := (norm_unique hL' (not_dvd_of_mod hR (by decide)) h).2
      omega

theorem shapeOne {a b c d : ℕ} (h : 4^a*2 + 4^b*2 = 4^c*1 + 4^d*3) :
    ∃ m : ℕ, 4^a*2 + 4^b*2 = 4^(m+1) := by
  by_cases hab : a = b
  · subst b
    exact ⟨a, by rw [← Nat.mul_add, pow_succ]⟩
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact False.elim (shapeOne_diff hlt h)
    · exact False.elim (shapeOne_diff hgt (by simpa only [Nat.add_comm (4^a*2) (4^b*2)] using h))

end GuyPowers

namespace GuyPowers

private theorem norm26 (c d : ℕ) :
    ∃ k t : ℕ, 4^c*2 + 4^d*6 = 4^k*t ∧ t % 4 = 2 := by
  by_cases hcd : c = d
  · subst d
    refine ⟨c+1,2,?_,by decide⟩
    rw [← Nat.mul_add, pow_succ, Nat.mul_assoc]
  · rcases Nat.lt_or_gt_of_ne hcd with hlt | hgt
    · exact ⟨c,2+4^(d-c)*6,normalize_lt hlt,rem_pair (by omega)⟩
    · exact ⟨d,6+4^(c-d)*2,by rw [Nat.add_comm, normalize_lt hgt],rem_pair (by omega)⟩

private theorem shapeTwo_diff {a b c d : ℕ} (hab : a < b) :
    ¬ (4^a*1 + 4^b*1 = 4^c*2 + 4^d*6) := by
  intro h
  obtain ⟨k,t,he,ht⟩ := norm26 c d
  rw [normalize_lt hab, he] at h
  have hL : (1+4^(b-a)*1) % 4 = 1 := rem_pair (by omega)
  have := (norm_unique (not_dvd_of_mod hL (by decide)) (not_dvd_of_mod ht (by decide)) h).2
  omega

theorem shapeTwo {a b c d : ℕ} (h : 4^a*1 + 4^b*1 = 4^c*2 + 4^d*6) :
    ∃ m : ℕ, 4^a*1 + 4^b*1 = 4^m*2 := by
  by_cases hab : a = b
  · subst b
    exact ⟨a, by rw [← Nat.mul_add]⟩
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact False.elim (shapeTwo_diff hlt h)
    · exact False.elim (shapeTwo_diff hgt (by simpa only [Nat.add_comm (4^a*1) (4^b*1)] using h))

end GuyPowers

namespace GuyPowers

private theorem norm12 (a b : ℕ) :
    ∃ k t : ℕ, 4^a*1+4^b*2 = 4^k*t ∧
      ((a = b ∧ k = a ∧ t = 3) ∨ (a < b ∧ k = a ∧ t%4 = 1) ∨ (b < a ∧ k = b ∧ t%4 = 2)) := by
  by_cases h : a = b
  · subst b
    exact ⟨a,3,by rw [← Nat.mul_add],Or.inl ⟨rfl,rfl,rfl⟩⟩
  · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact ⟨a,1+4^(b-a)*2,normalize_lt hlt,Or.inr (Or.inl ⟨hlt,rfl,rem_pair (by omega)⟩)⟩
    · exact ⟨b,2+4^(a-b)*1,by rw [Nat.add_comm, normalize_lt hgt],
        Or.inr (Or.inr ⟨hgt,rfl,rem_pair (by omega)⟩)⟩

private theorem shapeThree_diff {a b c d : ℕ} (hcd : c < d) :
    ¬ (4^a*1 + 4^b*2 = 4^c*6 + 4^d*6) := by
  intro h
  obtain ⟨k,t,ht,hs⟩ := norm12 a b
  have hu : (6+4^(d-c)*6)%4 = 2 := rem_pair (by omega)
  have htn : ¬ 4 ∣ t := by
    rcases hs with ⟨_,_,rfl⟩ | ⟨_,_,hm⟩ | ⟨_,_,hm⟩
    · decide
    · exact not_dvd_of_mod hm (by decide)
    · exact not_dvd_of_mod hm (by decide)
  have h' := h
  rw [ht, normalize_lt hcd] at h'
  obtain ⟨hkc,heq⟩ := norm_unique htn (not_dvd_of_mod hu (by decide)) h'
  have ht2 : t%4 = 2 := heq ▸ hu
  have hbc : b = c := by rcases hs with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  rw [← hbc] at h hcd
  simp only [Nat.mul_one] at h
  have hrest : 4^a = 4^(b+1)+4^d*6 := by rw [pow_succ]; omega
  have hfactor : 4^a*1 = 4^(b+1)*(1+4^(d-(b+1))*6) := by
    simp only [Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← pow_eq_mul (show b+1 ≤ d by omega)]
    exact hrest
  have hn : ¬ 4 ∣ 1+4^(d-(b+1))*6 := by
    intro ⟨q,hq⟩
    omega
  have he := (norm_unique (by decide : ¬ 4 ∣ (1 : ℕ)) hn hfactor).2
  have hpos : 0 < (4 : ℕ)^(d-(b+1)) := Nat.pow_pos (by decide)
  omega

theorem shapeThree {a b c d : ℕ} (h : 4^a*1 + 4^b*2 = 4^c*6 + 4^d*6) :
    ∃ m : ℕ, 4^a*1 + 4^b*2 = 4^(m+1)*3 := by
  by_cases hcd : c = d
  · subst d
    exact ⟨c,by rw [h, ← Nat.mul_add, pow_succ, Nat.mul_assoc]⟩
  · rcases Nat.lt_or_gt_of_ne hcd with hlt | hgt
    · exact False.elim (shapeThree_diff hlt h)
    · exact False.elim (shapeThree_diff hgt (by simpa only [Nat.add_comm (4^c*6) (4^d*6)] using h))

private theorem shapeSix_diff {a b c d : ℕ} (hcd : c < d) :
    ¬ (4^a*1+4^b*2 = 4^c*3+4^d*3) := by
  intro h
  obtain ⟨k,t,ht,hs⟩ := norm12 a b
  have hu : (3+4^(d-c)*3)%4 = 3 := rem_pair (by omega)
  have htn : ¬ 4 ∣ t := by
    rcases hs with ⟨_,_,rfl⟩ | ⟨_,_,hm⟩ | ⟨_,_,hm⟩
    · decide
    · exact not_dvd_of_mod hm (by decide)
    · exact not_dvd_of_mod hm (by decide)
  rw [ht,normalize_lt hcd] at h
  have heq := (norm_unique htn (not_dvd_of_mod hu (by decide)) h).2
  have ht3 : t%4 = 3 := heq ▸ hu
  have ht3' : t = 3 := by rcases hs with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  have hpos : 0 < (4 : ℕ)^(d-c) := Nat.pow_pos (by decide)
  omega

theorem shapeSix {a b c d : ℕ} (h : 4^a*1+4^b*2 = 4^c*3+4^d*3) :
    ∃ m : ℕ, 4^a*1+4^b*2 = 4^m*6 := by
  by_cases hcd : c = d
  · subst d
    exact ⟨c,by rw [h, ← Nat.mul_add]⟩
  · rcases Nat.lt_or_gt_of_ne hcd with hlt | hgt
    · exact False.elim (shapeSix_diff hlt h)
    · exact False.elim (shapeSix_diff hgt (by simpa only [Nat.add_comm (4^c*3) (4^d*3)] using h))

theorem shapeTwoExact {a b c d : ℕ}
    (h : 4^a*1 + 4^b*1 = 4^c*2 + 4^d*6) :
    ∃ m : ℕ, 4^a*1 + 4^b*1 = 4^(m+1)*2 := by
  obtain ⟨k,hk⟩ := shapeTwo h
  by_cases hcd : c = d
  · subst d
    exact ⟨c,by rw [h, ← Nat.mul_add, pow_succ, Nat.mul_assoc]⟩
  · have hR : 4^c*2 + 4^d*6 = 4^k*2 := h.symm.trans hk
    rcases Nat.lt_or_gt_of_ne hcd with hlt | hgt
    · rw [normalize_lt hlt] at hR
      have hr : (2+4^(d-c)*6)%4 = 2 := rem_pair (by omega)
      have he := (norm_unique (not_dvd_of_mod hr (by decide)) (by decide) hR).2
      have hp : 0 < (4 : ℕ)^(d-c) := Nat.pow_pos (by decide)
      omega
    · rw [Nat.add_comm, normalize_lt hgt] at hR
      have hr : (6+4^(c-d)*2)%4 = 2 := rem_pair (by omega)
      have he := (norm_unique (not_dvd_of_mod hr (by decide)) (by decide) hR).2
      omega


end GuyPowers

namespace GuyCertA
/-- Arithmetic labels from Eggimann–Grigoruk, Hexagon 2612.02164 v1, Table 6.1. -/
def w : Array ℕ := #[1,2,1,1,2,2,3,6]
def z : Array ℤ := #[-960,-954,-589,-709,-1309,-1285,-1837,-1525]
def l : Array (ℕ × ℕ) := #[(1,1),(0,0),(1,1),(1,1),(0,0),(0,0),(0,1),(0,1)]
def r : Array (ℕ × ℕ) := #[(2,6),(4,7),(3,6),(2,6),(5,7),(4,7),(7,7),(6,6)]
def modulus : ℤ := 1296
def off (p : ℕ × ℕ) : ℤ := z[p.1]! + z[p.2]!
def delta (side : Array (ℕ × ℕ)) (i : ℕ) : ℤ := z[i]! - off side[i]!
def residues (side : Array (ℕ × ℕ)) (i : ℕ) (p : ℕ × ℕ) : ℤ :=
  (delta side i + off p) % modulus
def ij : List ℕ := List.range 8
def pairs : List (ℕ × ℕ) := (ij.product ij).filter (fun p => p.1 ≤ p.2)
def entries : List (ℕ × (ℕ × ℕ)) := ij.product pairs
def check (i : ℕ) : Bool :=
  pairs.all fun p => entries.all fun jp =>
    if residues l i p = residues r jp.1 jp.2 then
      decide (i = jp.1 ∧ p = l[i]! ∧ jp.2 = r[i]!)
    else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem checkA : ij.all check = true := by decide

theorem labels_nonnegative : ij.all (fun i => decide (0 ≤ modulus * w[i]! + z[i]!)) = true := by
  decide
theorem shifts_positive :
    ij.all (fun i => decide (0 < delta l i ∧ 0 < delta r i)) = true := by decide

theorem no_accidental_overlap {i j : ℕ} {p q : ℕ × ℕ}
    (hi : i < 8) (hj : j < 8)
    (hp : p.1 ≤ p.2) (hp₂ : p.2 < 8) (hq : q.1 ≤ q.2) (hq₂ : q.2 < 8)
    (h : residues l i p = residues r j q) :
    i = j ∧ p = l[i]! ∧ q = r[i]! := by
  have hi' : i ∈ ij := by simpa [ij] using hi
  have hj' : j ∈ ij := by simpa [ij] using hj
  have hp' : p ∈ pairs := by
    rcases p with ⟨a,b⟩
    simp [pairs, ij, List.mem_product, hp, hp₂, lt_of_le_of_lt hp hp₂]
  have hq' : q ∈ pairs := by
    rcases q with ⟨a,b⟩
    simp [pairs, ij, List.mem_product, hq, hq₂, lt_of_le_of_lt hq hq₂]
  have hjq : (j,q) ∈ entries := by simp [entries, hj', hq']
  have hci : check i = true := List.all_eq_true.mp checkA i hi'
  unfold check at hci
  have hcp := List.all_eq_true.mp hci p hp'
  have hh := List.all_eq_true.mp hcp (j,q) hjq
  simpa [h] using hh

end GuyCertA

/- The exact labelled arithmetic from Eggimann–Grigoruk, Hexagon 2612.02164 v1,
   Lemma 4.1 and Table 6.1. -/
namespace GuyCertA

def atom (i a : ℕ) : ℤ := modulus * ↑(4^a*w[i]!) + z[i]!
def Seed (n : ℤ) : Prop := ∃ i < 8, w[i]! ≠ 6 ∧ n = atom i 0
def PowSet (n : ℤ) : Prop := ∃ i < 8, ∃ a, n = atom i a
def Gate (side : Array (ℕ × ℕ)) (n : ℤ) : Prop :=
  ∃ i < 8, ∃ p q : ℕ, p ≤ q ∧ q < 8 ∧ ∃ a b, n = atom p a + atom q b + delta side i

theorem atom_mod (i a : ℕ) : atom i a % modulus = z[i]! % modulus := by
  unfold atom
  rw [Int.add_comm, Int.mul_comm]
  exact Int.add_mul_emod_self_right _ _ _

private theorem atom_res (side : Array (ℕ × ℕ)) (i p q a b : ℕ) :
    (atom p a+atom q b+delta side i)%modulus = residues side i (p,q) := by
  dsimp only [atom, residues, off]
  rw [show modulus * ↑(4^a*w[p]!) + z[p]! + (modulus * ↑(4^b*w[q]!) + z[q]!) +
      delta side i = (delta side i + (z[p]! + z[q]!)) +
      (↑(4^a*w[p]!) + ↑(4^b*w[q]!))*modulus by ring]
  exact Int.add_mul_emod_self_right _ _ _

private theorem shaped {i a b c d : ℕ} (hi : i < 8) (h :
    4^a*w[(l[i]!).1]! + 4^b*w[(l[i]!).2]! =
    4^c*w[(r[i]!).1]! + 4^d*w[(r[i]!).2]!) :
    ∃ e, 4^a*w[(l[i]!).1]! + 4^b*w[(l[i]!).2]! = 4^e*w[i]! := by
  interval_cases i
  all_goals simp only [w,l,r] at *
  all_goals first
  | obtain ⟨m,hm⟩ := GuyPowers.shapeOne h
    refine ⟨m+1,?_⟩
    change 4^a*2+4^b*2 = 4^(m+1)*1
    simpa only [Nat.mul_one] using hm
  | obtain ⟨m,hm⟩ := GuyPowers.shapeTwoExact h
    exact ⟨m+1,hm⟩
  | obtain ⟨m,hm⟩ := GuyPowers.shapeThree h
    exact ⟨m+1,hm⟩
  | exact GuyPowers.shapeSix h

private theorem atom_gate (side : Array (ℕ × ℕ)) (i a b : ℕ) :
    atom (side[i]!).1 a+atom (side[i]!).2 b+delta side i =
      modulus * ↑(4^a*w[(side[i]!).1]! + 4^b*w[(side[i]!).2]!) + z[i]! := by
  simp only [atom, delta, off, Int.natCast_add]
  ring

theorem forward {n : ℤ} (hL : Gate l n) (hR : Gate r n) : PowSet n := by
  obtain ⟨i,hi,p,q,hpq,hq,a,b,hL⟩ := hL
  obtain ⟨j,hj,u,v,huv,hv,c,d,hR⟩ := hR
  have hres : residues l i (p,q) = residues r j (u,v) := by
    rw [← atom_res l i p q a b, ← atom_res r j u v c d, ← hL, ← hR]
  obtain ⟨rfl,hl,hr⟩ := no_accidental_overlap hi hj hpq hq huv hv hres
  have hp : p = (l[i]!).1 := congrArg Prod.fst hl
  have hq' : q = (l[i]!).2 := congrArg Prod.snd hl
  have hu : u = (r[i]!).1 := congrArg Prod.fst hr
  have hv' : v = (r[i]!).2 := congrArg Prod.snd hr
  subst p q u v
  rw [atom_gate] at hL hR
  have heq := hL.symm.trans hR
  unfold modulus at heq
  have hnat : 4^a*w[(l[i]!).1]! + 4^b*w[(l[i]!).2]! =
      4^c*w[(r[i]!).1]! + 4^d*w[(r[i]!).2]! := by exact_mod_cast (show
      ((4^a*w[(l[i]!).1]! + 4^b*w[(l[i]!).2]! : ℕ) : ℤ) =
      ((4^c*w[(r[i]!).1]! + 4^d*w[(r[i]!).2]! : ℕ) : ℤ) by omega)
  obtain ⟨e,he⟩ := shaped hi hnat
  exact ⟨i,hi,e,by rw [hL, he]; rfl⟩

private theorem gateOfRow (side : Array (ℕ × ℕ)) {i a b e : ℕ} (hi : i < 8)
    (hp : (side[i]!).1 ≤ (side[i]!).2) (hq : (side[i]!).2 < 8)
    (h : 4^a*w[(side[i]!).1]! + 4^b*w[(side[i]!).2]! = 4^e*w[i]!) :
    Gate side (atom i e) := by
  refine ⟨i,hi,_,_,hp,hq,a,b,?_⟩
  rw [atom_gate, h]
  rfl

private theorem bothRow {i a b c d e : ℕ} (hi : i < 8)
    (hl : 4^a*w[(l[i]!).1]! + 4^b*w[(l[i]!).2]! = 4^e*w[i]!)
    (hr : 4^c*w[(r[i]!).1]! + 4^d*w[(r[i]!).2]! = 4^e*w[i]!) :
    Gate l (atom i e) ∧ Gate r (atom i e) := by
  have ht : ∀ j < 8, (l[j]!).1 ≤ (l[j]!).2 ∧ (l[j]!).2 < 8 ∧
      (r[j]!).1 ≤ (r[j]!).2 ∧ (r[j]!).2 < 8 := by
    intro j hj
    interval_cases j <;> decide
  obtain ⟨hl₁,hl₂,hr₁,hr₂⟩ := ht i hi
  exact ⟨gateOfRow l hi hl₁ hl₂ hl,gateOfRow r hi hr₁ hr₂ hr⟩

theorem backward {n : ℤ} (h : PowSet n) : Seed n ∨ (Gate l n ∧ Gate r n) := by
  obtain ⟨i,hi,e,rfl⟩ := h
  by_cases hw : w[i]! = 6
  · have i7 : i = 7 := by interval_cases i <;> simp_all [w]
    subst i
    right
    apply bothRow (a:=e+1) (b:=e) (c:=e) (d:=e) (by decide)
    · change 4^(e+1)*1+4^e*2 = 4^e*6
      rw [pow_succ]; omega
    · change 4^e*3+4^e*3 = 4^e*6
      omega
  · cases e with
    | zero => exact Or.inl ⟨i,hi,hw,rfl⟩
    | succ m =>
      right
      interval_cases i
      all_goals try (exfalso; apply hw; decide)
      all_goals first
      | apply bothRow (a:=m) (b:=m) (c:=m) (d:=m) (by decide)
        all_goals simp only [w,l,r]
        all_goals simp [pow_succ]
        all_goals omega
      | apply bothRow (a:=m+1) (b:=m+1) (c:=m) (d:=m) (by decide)
        all_goals simp only [w,l,r]
        all_goals simp [pow_succ]
        all_goals omega

theorem fixedPoint (n : ℤ) : PowSet n ↔
    (Seed n ∨ Gate l n) ∧ (Seed n ∨ Gate r n) := by
  constructor
  · intro h
    rcases backward h with hs | ⟨hl,hr⟩
    · exact ⟨Or.inl hs,Or.inl hs⟩
    · exact ⟨Or.inr hl,Or.inr hr⟩
  · rintro ⟨hL,hR⟩
    have hs : Seed n → PowSet n := fun ⟨i,hi,_,hn⟩ => ⟨i,hi,0,hn⟩
    rcases hL with hS | hl
    · exact hs hS
    rcases hR with hS | hr
    · exact hs hS
    · exact forward hl hr

theorem atom_nonneg {i : ℕ} (hi : i < 8) (a : ℕ) : 0 ≤ atom i a := by
  have hi' : i ∈ ij := by simpa [ij] using hi
  have hbase : 0 ≤ modulus * w[i]! + z[i]! := by
    simpa using List.all_eq_true.mp labels_nonnegative i hi'
  have hp : 1 ≤ (4 : ℕ)^a := Nat.pow_pos (by decide)
  have hc : w[i]! ≤ 4^a*w[i]! := by
    simpa using Nat.mul_le_mul_right w[i]! hp
  have hz : (w[i]! : ℤ) ≤ (↑(4^a*w[i]!) : ℤ) := by exact_mod_cast hc
  unfold atom modulus at *
  omega

theorem recognize_powers (a : ℕ) : PowSet (1296*(a : ℤ)-960) ↔ ∃ m : ℕ, a = 4^m := by
  constructor
  · rintro ⟨i,hi,m,hm⟩
    have hr := congrArg (fun x : ℤ => x % modulus) hm
    change (1296*(a : ℤ)-960)%modulus = (atom i m)%modulus at hr
    rw [atom_mod] at hr
    have hs : (1296*(a : ℤ)-960)%modulus = 336 := by dsimp [modulus]; omega
    rw [hs] at hr
    have hi0 : i = 0 := by
      interval_cases i <;> first | rfl | exact absurd hr (by decide)
    subst i
    change (1296:ℤ)*a-960 = 1296 * ((4^m*1 : ℕ):ℤ)-960 at hm
    simp only [Nat.mul_one] at hm
    have hz : (a : ℤ) = ((4^m : ℕ) : ℤ) := by omega
    exact ⟨m,by exact_mod_cast hz⟩
  · rintro ⟨m,rfl⟩
    refine ⟨0,by decide,m,?_⟩
    change 1296*((4^m : ℕ):ℤ)-960 = 1296*((4^m*1 : ℕ):ℤ)-960
    rw [Nat.mul_one]

end GuyCertA

namespace GuyPrefix
def value (n : ℕ) : ℕ :=
  match n with
  | 512 => 1
  | 513 => 0
  | 1025 => 512
  | 1536 => 512
  | 1537 => 513
  | 2048 => 513
  | 2049 => 514
  | 2560 => 518
  | 4608 => 524
  | 6656 => 530
  | 8704 => 539
  | 10752 => 558
  | 12800 => 589
  | n => n % 512

def aux : List ℕ := [533,547,549,551,553,563,567,569,571,575,579,581,583,585,591,595,597,599,601,603,605,615,617,619,621,623,625,627,629,633,635,637,639,643,645,647,649,651,653,655,661,663,665,667,669,671,673,675,679,681,683,687,689,695,697,701,703,705,707,709,711,713,715,717,721,723,725,727,729,733,735,741,743,745,747,749,751,753,755,757,759,761,763,765,767,769,773,775,777,779,781,783,785,787,789,791,793,801,803,807,809,811,815,819,821,823,825,827,829,831,833,835,837,839,845,847,849,853,855,857,861,863,865,867,869,871,873,879,881,883,887,889,893,897,899,901,903,905,907,909,911,913,915,917,921,927,931,933,935,937,939,941,945,11699,10677,953,955,957,8639,961,965,967,969,2507,973,975,10193,9171,981,983,985,987,993,6627,999,1003,6125,5103,3057,4083,1013,2551,2041,1019,1021]
def cert : List (ℕ × ℕ × ℕ × ℕ) := [
  (2560,1,547,238),
  (2560,514,1021,514),
  (2560,515,1021,2),
  (2560,516,1019,516),
  (2560,517,1019,4),
  (3583,0,533,245),
  (4608,512,1021,1538),
  (4608,513,2041,7),
  (4608,514,1021,1025),
  (4608,515,1019,1029),
  (4608,516,2041,518),
  (4608,517,1019,1536),
  (4608,518,2041,519),
  (4608,519,2041,1030),
  (4608,520,1013,1546),
  (4608,521,2551,520),
  (4608,522,1013,1025),
  (4608,523,1013,1536),
  (6656,512,1021,2049),
  (6656,513,2041,2055),
  (6656,514,1021,1025),
  (6656,515,1019,2560),
  (6656,516,2041,2049),
  (6656,517,1019,1536),
  (6656,518,2041,1025),
  (6656,519,1013,1035),
  (6656,520,1013,2049),
  (6656,521,3057,1039),
  (6656,522,1013,1025),
  (6656,523,4083,13),
  (6656,524,3057,1550),
  (6656,525,4083,1036),
  (6656,526,3057,1025),
  (6656,527,3057,1536),
  (6656,528,5103,528),
  (6656,529,5103,16),
  (8704,512,1021,2049),
  (8704,513,4083,13),
  (8704,514,1021,1025),
  (8704,515,3057,1039),
  (8704,516,2041,2049),
  (8704,517,2551,1545),
  (8704,518,2041,1025),
  (8704,519,1003,1045),
  (8704,520,1013,2049),
  (8704,521,3057,2560),
  (8704,522,1013,1025),
  (8704,523,999,1049),
  (8704,524,3057,2049),
  (8704,525,993,1055),
  (8704,526,3057,1025),
  (8704,527,3057,1536),
  (8704,528,6125,530),
  (8704,529,5103,1536),
  (8704,530,6125,531),
  (8704,531,993,3103),
  (8704,532,1003,1025),
  (8704,533,999,3097),
  (8704,534,1003,2049),
  (8704,535,5103,1041),
  (8704,536,999,1025),
  (8704,537,993,2560),
  (8704,538,999,2049),
  (10752,512,1021,2049),
  (10752,513,4083,2061),
  (10752,514,999,1049),
  (10752,515,3057,3087),
  (10752,516,993,1055),
  (10752,517,2551,3593),
  (10752,518,2041,1025),
  (10752,519,1003,3093),
  (10752,520,1013,2049),
  (10752,521,3057,2560),
  (10752,522,1013,1025),
  (10752,523,999,3097),
  (10752,524,3057,2049),
  (10752,525,993,3103),
  (10752,526,1003,1045),
  (10752,527,3057,1536),
  (10752,528,6125,2049),
  (10752,529,5103,1536),
  (10752,530,6125,1025),
  (10752,531,993,4608),
  (10752,532,1003,1025),
  (10752,533,999,4608),
  (10752,534,1003,2049),
  (10752,535,5103,2560),
  (10752,536,999,1025),
  (10752,537,993,2560),
  (10752,538,999,2049),
  (10752,539,6627,1565),
  (10752,540,993,2049),
  (10752,541,6627,1536),
  (10752,542,993,1025),
  (10752,543,993,1536),
  (10752,544,965,1083),
  (10752,545,973,3123),
  (10752,546,967,1081),
  (10752,547,975,3121),
  (10752,548,961,1087),
  (10752,549,969,3127),
  (10752,550,985,1025),
  (10752,551,2507,1589),
  (10752,552,973,1075),
  (10752,553,965,3131),
  (10752,554,975,1073),
  (10752,555,967,3129),
  (10752,556,969,1079),
  (10752,557,961,3135),
  (12800,512,1021,2049),
  (12800,513,6125,19),
  (12800,514,999,3097),
  (12800,515,5103,1041),
  (12800,516,993,3103),
  (12800,517,981,1067),
  (12800,518,2041,1025),
  (12800,519,983,1065),
  (12800,520,1013,2049),
  (12800,521,985,1063),
  (12800,522,1013,1025),
  (12800,523,987,1061),
  (12800,524,3057,2049),
  (12800,525,993,5151),
  (12800,526,1003,3093),
  (12800,527,3057,1536),
  (12800,528,6125,2049),
  (12800,529,961,1087),
  (12800,530,6125,1025),
  (12800,531,993,4608),
  (12800,532,1003,1025),
  (12800,533,965,1083),
  (12800,534,1003,2049),
  (12800,535,967,1081),
  (12800,536,999,1025),
  (12800,537,969,1079),
  (12800,538,999,2049),
  (12800,539,6627,2560),
  (12800,540,993,2049),
  (12800,541,973,1075),
  (12800,542,993,1025),
  (12800,543,975,1073),
  (12800,544,965,3131),
  (12800,545,973,5171),
  (12800,546,967,3129),
  (12800,547,975,5169),
  (12800,548,961,3135),
  (12800,549,969,5175),
  (12800,550,985,1025),
  (12800,551,2507,3637),
  (12800,552,973,3123),
  (12800,553,965,5179),
  (12800,554,975,3121),
  (12800,555,967,5177),
  (12800,556,969,3127),
  (12800,557,961,5183),
  (12800,558,2507,1589),
  (12800,559,10193,1070),
  (12800,560,973,2049),
  (12800,561,969,2560),
  (12800,562,973,1025),
  (12800,563,961,4608),
  (12800,564,969,2049),
  (12800,565,967,4608),
  (12800,566,969,1025),
  (12800,567,965,4608),
  (12800,568,965,2049),
  (12800,569,961,2560),
  (12800,570,965,1025),
  (12800,571,965,1536),
  (12800,572,961,2049),
  (12800,573,965,2560),
  (12800,574,961,1025),
  (12800,575,961,1536),
  (12800,576,933,3163),
  (12800,577,913,1135),
  (12800,578,935,3161),
  (12800,579,915,1133),
  (12800,580,953,2049),
  (12800,581,917,1131),
  (12800,582,931,3165),
  (12800,583,939,5205),
  (12800,584,941,3155),
  (12800,585,921,1127),
  (12800,586,10677,75),
  (12800,587,935,5209),
  (12800,588,937,3159)
]
def good (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,b,k,a) := r
  decide (k ∈ aux ∧ 0 < a ∧ k + a < n ∧ value a ^^^ value (n - k - a) = b)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkWitnesses : cert.all good = true := by decide

theorem correct {n b k a : ℕ} (h : (n,b,k,a) ∈ cert) :
    k ∈ aux ∧ 0 < a ∧ k + a < n ∧ value a ^^^ value (n - k - a) = b := by
  have hc := List.all_eq_true.mp checkWitnesses (n,b,k,a) h
  simpa [good] using hc
end GuyPrefix

namespace GuyPrefix

def Unary (k : ℕ) : Prop := 0 < k ∧ k < 2048 ∧ k % 512 ≠ 0 ∧ k ≠ 511

theorem value_regular {x : ℕ} (hx : 2 ≤ x % 512) : value x = x % 512 := by
  unfold value
  split <;> omega

/-- All ordinary lower values other than 0 and 1 are attained by one unary move.
This leaves only two small tags and the listed exceptional heaps in the prefix certificate. -/
theorem ordinary_lower {n b : ℕ} (hb : 2 ≤ b) (hr : b < n % 512) :
    ∃ k, Unary k ∧ k < n ∧ value (n - k) = b := by
  let k := n % 512 - b
  have hk : 1 ≤ k ∧ k ≤ 509 := by dsimp [k]; omega
  have hn : k < n := by dsimp [k]; omega
  have hrem : (n - k) % 512 = b := by dsimp [k]; omega
  refine ⟨k, ⟨by omega, by omega, ?_, by omega⟩, hn, ?_⟩
  · omega
  · rw [value_regular (by simpa [hrem] using hb), hrem]

end GuyPrefix

namespace GuyRules
open GuyPrefix

def Anchor : List (ℕ × ℕ) :=
  [(1025,0),(1536,0),(1537,1),(2048,1),(2049,2),(2560,6),(4608,12),
   (6656,18),(8704,27),(10752,46),(12800,77)]
def F : ℕ × ℕ := (30766,192)
def N : ℕ × ℕ := (31244,192)
def X : ℕ × ℕ := (31244,298)
def C : ℕ × ℕ := (61799,260)
def D : ℕ × ℕ := (92458,264)
def Variable : List (ℕ × ℕ) := [F,N,X,C,D]
def Types : List (ℕ × ℕ) := Anchor ++ Variable
def Take (n : ℕ) : Prop := (0 < n ∧ n ≤ 512) ∨ n ∈ ([4608,6656,8704,10752,12800] : List ℕ)
instance (n : ℕ) : Decidable (Take n) := by unfold Take; infer_instance

def residue (v w : ℕ × ℕ) (k : ℕ) : ℕ := (v.1%512+1024-w.1%512-k%512)%512
def Hit (v w : ℕ × ℕ) (k : ℕ) : Prop := (v.1+w.1+k)%512 = v.2 ^^^ w.2
def Conflict (v w : ℕ × ℕ) (k : ℕ) : Prop :=
  residue v w k = v.2 ^^^ w.2 ∨ (residue v w k < 2 ∧ v.2 ^^^ w.2 < 2)
instance (v w : ℕ × ℕ) (k : ℕ) : Decidable (Hit v w k) := by unfold Hit; infer_instance
instance (v w : ℕ × ℕ) (k : ℕ) : Decidable (Conflict v w k) := by unfold Conflict; infer_instance

def auxSafe (k : ℕ) : Bool :=
  decide (512 < k ∧ k ≤ 15360 ∧ k%2 = 1 ∧ 3 ≤ k%512 ∧ k%512 ≤ 509) &&
  Types.all (fun v => Types.all (fun w => decide (¬ Hit v w k))) &&
  Variable.all (fun v => Types.all (fun w => decide (¬Conflict v w k))) &&
  Anchor.all (fun v => Anchor.all (fun w => decide (¬Conflict v w k ∨ v.1 ≤ w.1+k)))



theorem anchorValue {v : ℕ × ℕ} (hv : v ∈ Anchor) : value v.1 = 512+v.2 := by
  have h : Anchor.all (fun v => decide (value v.1 = 512+v.2)) = true := by decide
  simpa using List.all_eq_true.mp h v hv

theorem xorDecompose {a b : ℕ} (ha : a < 512) (hb : b < 512) :
    a ^^^ b < 512 ∧ (512+a) ^^^ b = 512+(a ^^^ b) ∧
    (512+a) ^^^ (512+b) = a ^^^ b := by
  have ht : a ^^^ b < 512 := Nat.xor_lt_two_pow (n:=9) ha hb
  have h₁ : ((512+a) ^^^ b)%512 = a ^^^ b := by
    change ((512+a) ^^^ b)%2^9 = a ^^^ b
    rw [Nat.xor_mod_two_pow]
    change ((512+a)%512) ^^^ (b%512) = a ^^^ b
    rw [Nat.mod_eq_of_lt hb, show (512+a)%512 = a by omega]
  have h₂ : ((512+a) ^^^ b)/512 = 1 := by
    change ((512+a) ^^^ b)/2^9 = 1
    rw [Nat.xor_div_two_pow]
    change ((512+a)/512) ^^^ (b/512) = 1
    rw [show (512+a)/512 = 1 by omega, show b/512 = 0 by omega]
    decide
  have h₃ : ((512+a) ^^^ (512+b))%512 = a ^^^ b := by
    change ((512+a) ^^^ (512+b))%2^9 = a ^^^ b
    rw [Nat.xor_mod_two_pow]
    change ((512+a)%512) ^^^ ((512+b)%512) = a ^^^ b
    rw [show (512+a)%512 = a by omega,show (512+b)%512 = b by omega]
  have h₄ : ((512+a) ^^^ (512+b))/512 = 0 := by
    change ((512+a) ^^^ (512+b))/2^9 = 0
    rw [Nat.xor_div_two_pow]
    change ((512+a)/512) ^^^ ((512+b)/512) = 0
    rw [show (512+a)/512 = 1 by omega,show (512+b)/512 = 1 by omega]
    decide
  exact ⟨ht,by omega,by omega⟩

theorem noOrdinaryHit {x y k : ℕ} (hk : k%2 = 1)
    (hr₁ : 3 ≤ k%512) (hr₂ : k%512 ≤ 509)
    (hx : x = 512 ∨ x = 513 ∨ value x = x%512)
    (hy : y = 512 ∨ y = 513 ∨ value y = y%512) :
    value x ^^^ value y ≠ (x+y+k)%512 := by
  have mode : ∀ x y : ℕ, (x%512) ^^^ (y%512) ≠ (x+y+k)%512 := by
    intro a b h
    have hm := Nat.xor_mod_two_eq (m:=a%512) (n:=b%512)
    omega
  have mode₁ : ∀ y : ℕ, 1 ^^^ (y%512) ≠ (512+y+k)%512 := by
    intro b h
    rw [Nat.xor_comm] at h
    by_cases he : Even (b%512)
    · rw [Nat.xor_one_of_even he] at h
      omega
    · have ho : Odd (b%512) := Nat.not_even_iff_odd.mp he
      have hb : 0 < b%512 := by obtain ⟨i,hi⟩ := ho; omega
      rw [Nat.xor_one_of_odd ho] at h
      omega
  have mode₀ : ∀ y : ℕ, 0 ^^^ (y%512) ≠ (513+y+k)%512 := by
    intro b h
    rw [Nat.zero_xor] at h
    omega
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · change 1 ^^^ 1 ≠ (512+512+k)%512
    simp only [Nat.xor_self]
    omega
  · change 1 ^^^ 0 ≠ (512+513+k)%512
    simp only [Nat.xor_zero]
    omega
  · rw [hy]
    exact mode₁ y
  · change 0 ^^^ 1 ≠ (513+512+k)%512
    simp only [Nat.zero_xor]
    omega
  · change 0 ^^^ 0 ≠ (513+513+k)%512
    simp only [Nat.zero_xor]
    omega
  · rw [hy]
    exact mode₀ y
  · rw [hx, Nat.xor_comm, Nat.add_comm x 512]
    exact mode₁ x
  · rw [hx, Nat.xor_comm, Nat.add_comm x 513]
    exact mode₀ x
  · rw [hx,hy]
    exact mode x y

end GuyRules

namespace GuyRules
open GuyPrefix

def RawOption (f : ℕ → ℕ) (Split : ℕ → Prop) (n v : ℕ) : Prop :=
  (Take n ∧ v = 0) ∨ (∃ k, Unary k ∧ k < n ∧ f (n-k) = v) ∨
    (∃ k a, Split k ∧ 0 < a ∧ k+a < n ∧ f a ^^^ f (n-k-a) = v)

instance (k : ℕ) : Decidable (Unary k) := by unfold Unary; infer_instance

def isUnary (n b a : ℕ) : Bool :=
  decide (0 < a ∧ a < n ∧ Unary (n-a) ∧ value a = b)

def specialTake (n b : ℕ) : Bool := decide (Take n ∧ b = 0)
def fromCert (n b : ℕ) : Bool :=
  cert.any fun row => decide (row.1 = n ∧ row.2.1 = b)

def near (n b : ℕ) : List ℕ :=
  [(n/512)*512+b, (n/512-1)*512+b, (n/512-2)*512+b, (n/512-3)*512+b, (n/512-4)*512+b,
   512, 513]
def loCoverage (n b : ℕ) : Bool :=
  decide (value n ≤ b) || specialTake n b || (near n b).any (isUnary n b) ||
  decide (n = 3583 ∧ b = 0)

def exceptionalCoverage (n b : ℕ) : Bool :=
  specialTake n b || (near n b).any (isUnary n b) ||
  Anchor.any (fun a => isUnary n b a.1) || fromCert n b

private theorem optionOfUnary {n b a : ℕ} (h : isUnary n b a = true) :
    RawOption value (· ∈ aux) n b := by
  have ⟨ha,han,hU,he⟩ : 0 < a ∧ a < n ∧ Unary (n-a) ∧ value a = b := by
    simpa [isUnary] using h
  exact Or.inr (Or.inl ⟨n-a,hU,by omega,by rw [show n-(n-a) = a by omega,he]⟩)

private theorem optionOfTake {n b : ℕ} (h : specialTake n b = true) :
    RawOption value (· ∈ aux) n b := Or.inl (by simpa [specialTake] using h)

private theorem optionOfCert {n b : ℕ} (h : fromCert n b = true) :
    RawOption value (· ∈ aux) n b := by
  obtain ⟨⟨u,v,k,a⟩,hm,he⟩ := List.any_eq_true.mp h
  have he' : u = n ∧ v = b := by simpa using he
  obtain ⟨rfl,rfl⟩ := he'
  exact Or.inr (Or.inr ⟨k,a,correct hm⟩)

theorem lowCoverage_sound {n b : ℕ} (hb : b < value n) (hc : loCoverage n b = true) :
    RawOption value (· ∈ aux) n b := by
  simp only [loCoverage, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((hh | ht) | hu) | ⟨rfl,rfl⟩
  · omega
  · exact optionOfTake ht
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hu
    exact optionOfUnary ha
  · exact optionOfCert (by decide)

theorem exceptionalCoverage_sound {n b : ℕ} (hc : exceptionalCoverage n b = true) :
    RawOption value (· ∈ aux) n b := by
  simp only [exceptionalCoverage, Bool.or_eq_true] at hc
  rcases hc with ((ht | hu) | ha) | hs
  · exact optionOfTake ht
  · obtain ⟨a,_,h⟩ := List.any_eq_true.mp hu
    exact optionOfUnary h
  · obtain ⟨a,_,h⟩ := List.any_eq_true.mp ha
    exact optionOfUnary h
  · exact optionOfCert hs

def loBlock (q : ℕ) : Bool :=
  (List.range 512).all fun r => loCoverage (512*q+r) 0 && loCoverage (512*q+r) 1

def exceptionalBlock (n off : ℕ) : Bool :=
  (List.range 64).all fun t => decide (value n ≤ 64*off+t) || exceptionalCoverage n (64*off+t)



end GuyRules

namespace GuyRules
open GuyPrefix

theorem valueCases (n : ℕ) :
    (∃ v ∈ Anchor, v.1 = n ∧ value n = 512+v.2) ∨
    (n = 512 ∧ value n = 1) ∨ (n = 513 ∧ value n = 0) ∨ value n = n%512 := by
  unfold value
  split
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact Or.inl ⟨(1025,0),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(1536,0),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(1537,1),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(2048,1),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(2049,2),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(2560,6),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(4608,12),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(6656,18),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(8704,27),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(10752,46),by decide,rfl,rfl⟩
  · exact Or.inl ⟨(12800,77),by decide,rfl,rfl⟩
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem anchorBounds {v : ℕ × ℕ} (hv : v ∈ Anchor) :
    1024 < v.1 ∧ v.1 ≤ 12800 ∧ v.2 < 512 ∧ v.1%512 < 2 := by
  have ht : Anchor.all (fun v => decide (1024 < v.1 ∧ v.1 ≤ 12800 ∧ v.2 < 512 ∧ v.1%512 < 2)) = true := by decide
  simpa using List.all_eq_true.mp ht v hv

theorem regularAtSpecialExclude {n : ℕ} (hn : 0 < n) (h : value n = n%512)
    (ht : n ≤ 512) : value n ≠ 0 := by
  intro hz
  have hn512 : n = 512 := by omega
  subst n
  change (1:ℕ) = 0 at hz
  omega

theorem value_not_take {n : ℕ} (ht : Take n) : value n ≠ 0 := by
  rcases ht with ⟨hn,hn'⟩ | hn
  · rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨rfl,hval⟩ | ⟨rfl,hval⟩ | hval
    · have hvb := anchorBounds hv
      omega
    · norm_num [hval]
    · omega
    · exact regularAtSpecialExclude hn hval hn'
  · have hh := show ([4608,6656,8704,10752,12800] : List ℕ).all
        (fun n => decide (value n ≠ 0)) = true by decide
    simpa using List.all_eq_true.mp hh n hn

private theorem anchors_no_unary {v w : ℕ × ℕ} (hv : v ∈ Anchor) (hw : w ∈ Anchor)
    (heq : v.2 = w.2) (hvw : w.1 < v.1) : ¬ Unary (v.1-w.1) := by
  have hch : Anchor.all (fun v => Anchor.all (fun w =>
      decide (v.2 ≠ w.2 ∨ v.1 ≤ w.1 ∨ ¬ Unary (v.1-w.1)))) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hch v hv) w hw
  rw [decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact False.elim (h heq)
  · omega
  · exact h

private theorem noUnaryToSwap0 {n k : ℕ} (hk : Unary k) (hnk : k < n)
    (hn : 0 = value n) (hmod : value n = n%512) (h : n-k = 513) : False := by
  obtain ⟨hk0,hk4,hkm,hka⟩ := hk
  have hD : 513 < n ∧ n ≤ 2560 ∧ n%512 = 0 := by omega
  have hv : n = 1024 ∨ n = 1536 ∨ n = 2048 ∨ n = 2560 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · omega
  · change 0 = 512 at hn; omega
  · change 0 = 513 at hn; omega
  · change 0 = 518 at hn; omega

private theorem noUnaryToSwap1 {n k : ℕ} (hk : Unary k) (hnk : k < n)
    (hn : 1 = value n) (hmod : value n = n%512) (h : n-k = 512) : False := by
  obtain ⟨hk0,hk4,hkm,hka⟩ := hk
  have hD : 512 < n ∧ n ≤ 2559 ∧ n%512 = 1 := by omega
  have hv : n = 513 ∨ n = 1025 ∨ n = 1537 ∨ n = 2049 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · change 1 = 0 at hn; omega
  · change 1 = 512 at hn; omega
  · change 1 = 513 at hn; omega
  · change 1 = 514 at hn; omega

theorem prefixUnaryNo {n k : ℕ} (hk : Unary k) (hnk : k < n) :
    value (n-k) ≠ value n := by
  intro heq
  have ⟨hk0,hk4,hkm,hka⟩ := hk
  rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨hn,hval⟩ | ⟨hn,hval⟩ | hval
  · rcases valueCases (n-k) with ⟨w,hw,hwn,hval'⟩ | ⟨_,hval'⟩ | ⟨_,hval'⟩ | hval'
    · exact anchors_no_unary hv hw (by omega) (by omega) (by
        rw [show v.1-w.1 = k by omega]; exact hk)
    · omega
    · omega
    · omega
  · rcases valueCases (n-k) with ⟨w,hw,hwn,hval'⟩ | ⟨hn',hval'⟩ | ⟨hn',hval'⟩ | hval'
    all_goals omega
  · rcases valueCases (n-k) with ⟨w,hw,hwn,hval'⟩ | ⟨hn',hval'⟩ | ⟨hn',hval'⟩ | hval'
    all_goals try omega
    have h512 : n-k = 512 := by omega
    rw [h512] at heq
    change 1 = value n at heq
    omega
  · rcases valueCases (n-k) with ⟨w,hw,hwn,hval'⟩ | ⟨hn',hval'⟩ | ⟨hn',hval'⟩ | hval'
    · omega
    · exact noUnaryToSwap1 hk hnk (by omega) hval hn'
    · exact noUnaryToSwap0 hk hnk (by omega) hval hn'
    · omega

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

def seeds : List ℕ := (ij.filter (fun i => decide (w[i]! ≠ 6))).map
  (fun i => (atom i 0).toNat)

def shifts (side : Array (ℕ × ℕ)) : List ℕ :=
  ij.map (fun i => (delta side i).toNat)

theorem seed_spec (s : ℕ) : s ∈ seeds ↔ Seed s := by
  simp only [seeds, Seed, List.mem_map, List.mem_filter, List.mem_range, ij, decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,hw⟩,rfl⟩
    exact ⟨i,hi,hw,Int.toNat_of_nonneg (atom_nonneg hi 0)⟩
  · rintro ⟨i,hi,hw,h⟩
    exact ⟨i,⟨hi,hw⟩,by simpa using (congrArg Int.toNat h).symm⟩

private theorem delta_pos {i : ℕ} (hi : i < 8) : 0 < delta l i ∧ 0 < delta r i := by
  have hm : i ∈ ij := by simpa [ij] using hi
  simpa using List.all_eq_true.mp shifts_positive i hm

theorem natGate_spec (side : Array (ℕ × ℕ)) (hs : side = l ∨ side = r) (n : ℕ) :
    Gate side n ↔ ∃ s ∈ shifts side, ∃ a b : ℕ,
      PowSet a ∧ PowSet b ∧ n = a+b+s := by
  have hd (i : ℕ) (hi : i < 8) : 0 ≤ delta side i := by
    have h := delta_pos hi
    rcases hs with rfl | rfl <;> omega
  constructor
  · rintro ⟨i,hi,p,q,hpq,hq,x,y,he⟩
    have hp : p < 8 := by omega
    have ha := Int.toNat_of_nonneg (atom_nonneg hp x)
    have hb := Int.toNat_of_nonneg (atom_nonneg hq y)
    have hc := Int.toNat_of_nonneg (hd i hi)
    refine ⟨(delta side i).toNat, List.mem_map.mpr ⟨i,by simpa [ij] using hi,rfl⟩,
      (atom p x).toNat,(atom q y).toNat,⟨p,hp,x,ha⟩,⟨q,hq,y,hb⟩,?_⟩
    exact_mod_cast (show (n:ℤ) = ((atom p x).toNat:ℤ) + ((atom q y).toNat:ℤ) +
      ((delta side i).toNat:ℤ) by omega)
  · rintro ⟨s,hs',a,b,⟨p,hp,x,ha⟩,⟨q,hq,y,hb⟩,he⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs'
    have hi' : i < 8 := by simpa [ij] using hi
    have hc := Int.toNat_of_nonneg (hd i hi')
    have hz : (n:ℤ) = atom p x + atom q y + delta side i := by
      rw [he]
      push_cast
      rw [ha,hb,hc]
    by_cases h : p ≤ q
    · exact ⟨i,hi',p,q,h,hq,x,y,hz⟩
    · exact ⟨i,hi',q,p,by omega,hp,y,x,by omega⟩

structure Row where
  part₁ : ℕ × ℕ
  part₂ : ℕ × ℕ
  target : ℕ × ℕ
  indices : List ℕ
deriving DecidableEq

def rows : List Row :=
  [⟨(10752,46),(1025,0),F,seeds⟩,⟨(4608,12),(1025,0),X,seeds⟩,
   ⟨X,C,F,shifts l⟩,⟨C,D,X,shifts r⟩,⟨X,(12800,77),C,[0]⟩,
   ⟨C,(10752,46),D,[0]⟩]

def gateK (row : Row) (s : ℕ) : ℕ :=
  row.target.1+2560*s-row.part₁.1-row.part₂.1

def gates : List ℕ := rows.flatMap fun row => row.indices.map (gateK row)

def ExactPair (row : Row) (v u : ℕ × ℕ) : Prop :=
  (v = row.part₁ ∧ u = row.part₂) ∨ (v = row.part₂ ∧ u = row.part₁)
instance (row : Row) (v u : ℕ × ℕ) : Decidable (ExactPair row v u) := by unfold ExactPair; infer_instance

def gateMod (row : Row) : ℕ := (row.target.1%512+1024-row.part₁.1%512-row.part₂.1%512)%512

def gateSafety (row : Row) : Bool :=
  let k := gateMod row
  row.indices.all (fun s => decide (15360 < gateK row s ∧ gateK row s%512 = k)) &&
  decide (k%2 = 1 ∧ 3 ≤ k ∧ k ≤ 509) &&
  Types.all (fun v => Types.all (fun u => decide (Hit v u k ↔ ExactPair row v u))) &&
  Variable.all (fun v => Types.all (fun u => decide (¬ Conflict v u k)))

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem gateCheck : rows.all gateSafety = true := by decide

theorem gate_safe {row : Row} (hr : row ∈ rows) {s : ℕ} (hs : s ∈ row.indices) :
    let k := gateK row s
    15360 < k ∧ k%2 = 1 ∧ 3 ≤ k%512 ∧ k%512 ≤ 509 ∧
      (∀ v ∈ Types, ∀ u ∈ Types, Hit v u k ↔ ExactPair row v u) ∧
      (∀ v ∈ Variable, ∀ u ∈ Types, ¬ Conflict v u k) := by
  dsimp only
  have hc := List.all_eq_true.mp gateCheck row hr
  simp only [gateSafety, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hk,hm⟩,hPairs⟩,hConflict⟩ := hc
  have ⟨hbig,hres⟩ : 15360 < gateK row s ∧ gateK row s%512 = gateMod row := by
    simpa using List.all_eq_true.mp hk s hs
  have hodd : gateK row s%2 = 1 := by omega
  refine ⟨hbig,hodd,by omega,by omega,?_,?_⟩
  · intro v hv u hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp hPairs v hv) u hu
    rw [decide_eq_true_eq] at h
    have heq : Hit v u (gateK row s) ↔ Hit v u (gateMod row) := by
      unfold Hit
      omega
    exact heq.trans h
  · intro v hv u hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp hConflict v hv) u hu
    rw [decide_eq_true_eq] at h
    simpa only [Conflict,residue,hres, Nat.mod_eq_of_lt (by omega : gateMod row < 512)] using h

theorem gates_spec (k : ℕ) : k ∈ gates ↔ ∃ row ∈ rows, ∃ s ∈ row.indices, k = gateK row s := by
  simp only [gates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨row,hr,s,hs,he⟩
    exact ⟨row,hr,s,hs,he.symm⟩
  · rintro ⟨row,hr,s,hs,he⟩
    exact ⟨row,hr,s,hs,he.symm⟩

end GuyRules

namespace GuyRules

def auxBits : ℕ := 2234632954808128628265600203212383099133383933858185979225725368293262548835056368616964339502775969954838055956861679636128279494738831536779628162056192
def minima : Array ℕ := #[
  15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361,
  15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361,
  15361, 533, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361,
  15361, 15361, 15361, 15361, 15361, 547, 15361, 549, 15361, 551,
  15361, 553, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 15361,
  15361, 563, 15361, 15361, 15361, 567, 15361, 569, 15361, 571,
  15361, 15361, 15361, 575, 15361, 15361, 15361, 579, 15361, 581,
  15361, 583, 15361, 585, 15361, 15361, 15361, 15361, 15361, 591,
  15361, 15361, 15361, 595, 15361, 597, 15361, 599, 15361, 601,
  15361, 603, 15361, 605, 15361, 15361, 15361, 15361, 15361, 15361,
  15361, 15361, 15361, 615, 15361, 617, 15361, 619, 15361, 621,
  15361, 623, 15361, 625, 15361, 627, 15361, 629, 15361, 15361,
  15361, 633, 15361, 635, 15361, 637, 15361, 639, 15361, 15361,
  15361, 643, 15361, 645, 15361, 647, 15361, 649, 15361, 651,
  15361, 653, 15361, 655, 15361, 15361, 15361, 15361, 15361, 661,
  15361, 663, 15361, 665, 15361, 667, 15361, 669, 15361, 671,
  15361, 673, 15361, 675, 15361, 15361, 15361, 679, 15361, 681,
  15361, 683, 15361, 15361, 15361, 687, 15361, 689, 15361, 15361,
  15361, 15361, 15361, 695, 15361, 697, 15361, 15361, 15361, 701,
  15361, 703, 15361, 705, 15361, 707, 15361, 709, 15361, 711,
  15361, 713, 15361, 715, 15361, 717, 15361, 15361, 15361, 721,
  15361, 723, 15361, 725, 15361, 727, 15361, 729, 15361, 15361,
  15361, 733, 15361, 735, 15361, 15361, 15361, 15361, 15361, 741,
  15361, 743, 15361, 745, 15361, 747, 15361, 749, 15361, 751,
  15361, 753, 15361, 755, 15361, 757, 15361, 759, 15361, 761,
  15361, 763, 15361, 765, 15361, 767, 15361, 769, 15361, 15361,
  15361, 773, 15361, 775, 15361, 777, 15361, 779, 15361, 781,
  15361, 783, 15361, 785, 15361, 787, 15361, 789, 15361, 791,
  15361, 793, 15361, 15361, 15361, 15361, 15361, 15361, 15361, 801,
  15361, 803, 15361, 15361, 15361, 807, 15361, 809, 15361, 811,
  15361, 15361, 15361, 815, 15361, 15361, 15361, 819, 15361, 821,
  15361, 823, 15361, 825, 15361, 827, 15361, 829, 15361, 831,
  15361, 833, 15361, 835, 15361, 837, 15361, 839, 15361, 15361,
  15361, 15361, 15361, 845, 15361, 847, 15361, 849, 15361, 15361,
  15361, 853, 15361, 855, 15361, 857, 15361, 15361, 15361, 861,
  15361, 863, 15361, 865, 15361, 867, 15361, 869, 15361, 871,
  15361, 873, 15361, 15361, 15361, 15361, 15361, 879, 15361, 881,
  15361, 883, 15361, 15361, 15361, 887, 15361, 889, 15361, 15361,
  15361, 893, 15361, 15361, 15361, 897, 15361, 899, 15361, 901,
  15361, 903, 15361, 905, 15361, 907, 15361, 909, 15361, 911,
  15361, 913, 15361, 915, 15361, 917, 15361, 15361, 15361, 921,
  15361, 15361, 15361, 15361, 15361, 927, 15361, 15361, 15361, 931,
  15361, 933, 15361, 935, 15361, 937, 15361, 939, 15361, 941,
  15361, 15361, 15361, 945, 15361, 11699, 15361, 10677, 15361, 15361,
  15361, 953, 15361, 955, 15361, 957, 15361, 8639, 15361, 961,
  15361, 15361, 15361, 965, 15361, 967, 15361, 969, 15361, 2507,
  15361, 973, 15361, 975, 15361, 10193, 15361, 9171, 15361, 981,
  15361, 983, 15361, 985, 15361, 987, 15361, 15361, 15361, 15361,
  15361, 993, 15361, 6627, 15361, 15361, 15361, 999, 15361, 15361,
  15361, 1003, 15361, 6125, 15361, 5103, 15361, 3057, 15361, 4083,
  15361, 1013, 15361, 2551, 15361, 2041, 15361, 1019, 15361, 1021,
  15361, 15361
]

end GuyRules

namespace GuyRules
open GuyPrefix

def auxSmall (k : ℕ) : Bool :=
  decide (512 < k ∧ k ≤ 15360 ∧ k%2 = 1 ∧ 3 ≤ k%512 ∧ k%512 ≤ 509) &&
  auxBits.testBit (k%512) && decide (minima[k%512]! ≤ k)

def diffSig (v u : ℕ × ℕ) (t : ℕ) : ℕ := (v.1%512+1024-u.1%512-t)%512
def hitSig (v u : ℕ × ℕ) : ℕ := ((v.2 ^^^ u.2)+1024-v.1%512-u.1%512)%512

def conflictSig (v u : ℕ × ℕ) : List ℕ :=
  diffSig v u (v.2 ^^^ u.2) ::
    if v.2 ^^^ u.2 < 2 then [diffSig v u 0,diffSig v u 1] else []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem smallAuxCheck : aux.all auxSmall = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highPairCheck : Types.all (fun v => Types.all (fun u => !(auxBits.testBit (hitSig v u)))) = true := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem variablePairCheck : Variable.all (fun v => Types.all (fun u =>
    (conflictSig v u).all (fun s => !(auxBits.testBit s)))) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem anchorPairCheck : Anchor.all (fun v => Anchor.all (fun u =>
    (conflictSig v u).all (fun s => decide (v.1 ≤ u.1+minima[s]!)))) = true := by decide

private theorem tagBound {u : ℕ × ℕ} (hu : u ∈ Types) : u.2 < 512 := by
  have h : Types.all (fun u => decide (u.2 < 512)) = true := by decide
  simpa using List.all_eq_true.mp h u hu

private theorem anchorType {u : ℕ × ℕ} (hu : u ∈ Anchor) : u ∈ Types := by
  simp [Types,hu]

private theorem variableType {u : ℕ × ℕ} (hu : u ∈ Variable) : u ∈ Types := by
  simp [Types,hu]

theorem hit_eq_sig {v u : ℕ × ℕ} {k : ℕ} (hv : v.2 < 512) (hu : u.2 < 512)
    (h : Hit v u k) : k%512 = hitSig v u := by
  have ht := (xorDecompose hv hu).1
  unfold Hit at h
  unfold hitSig
  omega

private theorem conflict_eq_sig {v u : ℕ × ℕ} {k : ℕ} (hv : v.2 < 512) (hu : u.2 < 512)
    (h : Conflict v u k) : k%512 ∈ conflictSig v u := by
  have ht := (xorDecompose hv hu).1
  have he (t : ℕ) (hT : t < 512) (hR : residue v u k = t) : k%512 = diffSig v u t := by
    unfold residue at hR
    unfold diffSig
    omega
  rcases h with h | ⟨hr,ht'⟩
  · unfold conflictSig
    exact List.mem_cons.mpr (Or.inl (he _ ht h))
  · have hm : residue v u k = 0 ∨ residue v u k = 1 := by omega
    unfold conflictSig
    rw [if_pos ht']
    rcases hm with hm | hm
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (he _ (by decide) hm))))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (he _ (by decide) hm))))))
 
theorem auxiliary_safe {k : ℕ} (hk : k ∈ aux) :
    (512 < k ∧ k ≤ 15360 ∧ k%2 = 1 ∧ 3 ≤ k%512 ∧ k%512 ≤ 509) ∧
    (∀ v ∈ Types, ∀ u ∈ Types, ¬ Hit v u k) ∧
    (∀ v ∈ Variable, ∀ u ∈ Types, ¬ Conflict v u k) ∧
    (∀ v ∈ Anchor, ∀ u ∈ Anchor, ¬ Conflict v u k ∨ v.1 ≤ u.1+k) := by
  have hc := List.all_eq_true.mp smallAuxCheck k hk
  simp only [auxSmall,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hK,hBit⟩,hm⟩ := hc
  refine ⟨hK,?_,?_,?_⟩
  · intro v hv u hu h
    have hb := List.all_eq_true.mp (List.all_eq_true.mp highPairCheck v hv) u hu
    rw [← hit_eq_sig (tagBound hv) (tagBound hu) h,hBit] at hb
    exact Bool.false_ne_true hb
  · intro v hv u hu h
    have hb := List.all_eq_true.mp (List.all_eq_true.mp variablePairCheck v hv) u hu
    have hs := conflict_eq_sig (tagBound (variableType hv)) (tagBound hu) h
    have hF := List.all_eq_true.mp hb (k%512) hs
    rw [hBit] at hF
    exact Bool.false_ne_true hF
  · intro v hv u hu
    by_cases h : Conflict v u k
    · right
      have hb := List.all_eq_true.mp (List.all_eq_true.mp anchorPairCheck v hv) u hu
      have hs := conflict_eq_sig (tagBound (anchorType hv)) (tagBound (anchorType hu)) h
      have hmin : v.1 ≤ u.1+minima[k%512]! := by simpa using List.all_eq_true.mp hb (k%512) hs
      omega
    · exact Or.inl h

end GuyRules

namespace GuyRules

def p1025 : Array ℕ := #[
  1024,512
]

def p1536 : Array ℕ := #[
  513,1
]

def p1537 : Array ℕ := #[
  1024,512,1536
]

def p2048 : Array ℕ := #[
  513,1,1025
]

def p2049 : Array ℕ := #[
  1024,512,1536,2048
]

def p2560 : Array ℕ := #[
  513,33006,1025,1537,3031554,3031042,3015172,3014660
]

def p4608 : Array ℕ := #[
  0,3585,3032578,2998279,3032065,3015685,2998790,3016192,2998791,2999302,2967050,2982408,2966529,2967040
]

def p6656 : Array ℕ := #[
  0,5633,3033089,3000327,3032065,3017216,3000321,3016192,2999297,2966539,2967553,2933775,2966529,2949133,2934286,2950156,2933761,2934272,2916880,2916368
]

def p8704 : Array ℕ := #[
  0,7681,3033089,2949133,3032065,2933775,3000321,2983433,2999297,2884629,2967553,2935296,2966529,2868249,2934785,2835487,2933761,2934272,2900498,2917888,2900499,2837535,2884609,2870297,2885633,2917393,2868225,2836992,2869249
]

def p10752 : Array ℕ := #[
  0,9729,3033089,2951181,2868249,2935823,2835487,2985481,2999297,2886677,2967553,2935296,2966529,2870297,2934785,2837535,2884629,2934272,2902017,2917888,2900993,2839040,2884609,2871808,2885633,2918912,2868225,2836992,2869249,2852381,2836481,2852352,2835457,2835968,2638907,
  2706483,2655289,2722865,2622527,2673719,2802689,2688565,2704435,2640955,2720817,2657337,2671671,2624575
]

def p12800 : Array ℕ := #[
  0,11777,3033089,2899987,2870297,2917393,2837535,2769963,2999297,2786345,2967553,2802727,2966529,2819109,2934785,2839583,2886677,2934272,2902017,2622527,2900993,2839040,2884609,2638907,2885633,2655289,2868225,2671671,2869249,2853376,2836481,2704435,2835457,2720817,2640955,
  2708531,2657337,2724913,2624575,2675767,2802689,2690613,2706483,2643003,2722865,2659385,2673719,2626623,2688565,2737198,2705409,2673152,2704385,2626048,2672641,2658816,2671617,2642432,2639873,2624000,2638849,2639360,2623489,2640384,2622465,2622976,2427995,2327663,2444377,2344045,
  2557953,2360427,2411613,2479189,2493523,2376807,2539595,2446425,2460759
]

end GuyRules

namespace GuyRules
open GuyPrefix

theorem latePrefixLowCandidate {q b : ℕ} (hq : 7 ≤ q) (hq' : q ≤ 30) (hb : b < 2) :
    value (512*(q-1)+b) = b ∨ value (512*(q-2)+b) = b := by
  interval_cases q <;> interval_cases b <;> decide

private theorem useUnaryAt {n b a : ℕ} (ha : 0 < a) (han : a < n)
    (hu : Unary (n-a)) (hv : value a = b) : RawOption value (· ∈ aux) n b :=
  Or.inr (Or.inl ⟨n-a,hu,by omega,by rw [show n-(n-a) = a by omega,hv]⟩)

theorem smallOrdinaryLower {n b : ℕ} (hn : n ≤ 15360) (hb : b < 2) (hr : b < n%512)
    (hv : value n = n%512) : RawOption value (· ∈ aux) n b := by
  by_cases hbig : 7 ≤ n/512
  · obtain h | h := latePrefixLowCandidate hbig (by omega : n/512 ≤ 30) hb
    · let a := 512*(n/512-1)+b
      have ha : 0 < a := by dsimp [a]; omega
      have hd : 513 ≤ n-a ∧ n-a ≤ 1023 ∧ (n-a)%512 ≠ 0 := by dsimp [a]; omega
      exact useUnaryAt ha (by omega) ⟨by omega,by omega,hd.2.2,by omega⟩ h
    · let a := 512*(n/512-2)+b
      have ha : 0 < a := by dsimp [a]; omega
      have hd : 1025 ≤ n-a ∧ n-a ≤ 1535 ∧ (n-a)%512 ≠ 0 := by dsimp [a]; omega
      exact useUnaryAt ha (by omega) ⟨by omega,by omega,hd.2.2,by omega⟩ h
  have hq : n/512 ≤ 6 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · have hcases : n < 512 ∨ 512 ≤ n ∧ n < 1024 ∨ 1024 ≤ n ∧ n < 1536 ∨ 1536 ≤ n ∧ n < 3072 ∨
        3072 ≤ n ∧ n < 3583 ∨ n = 3583 := by omega
    rcases hcases with h | ⟨h,hn'⟩ | ⟨h,hn'⟩ | ⟨h,hn'⟩ | ⟨h,hn'⟩ | rfl
    · exact Or.inl ⟨Or.inl ⟨by omega,by omega⟩,rfl⟩
    · have hne : n ≠ 513 := by
        intro h
        subst n
        change (0:ℕ) = 1 at hv
        omega
      apply useUnaryAt (a:=513) (by decide) (by omega) _ (by decide)
      exact ⟨by omega,by omega,by omega,by omega⟩
    · by_cases hs : n = 1535
      · subst n
        exact useUnaryAt (a:=513) (by decide) (by decide) (by decide) (by decide)
      · exact useUnaryAt (a:=1024) (by decide) (by omega)
          ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact useUnaryAt (a:=1024) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact useUnaryAt (a:=3072) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact exceptionalCoverage_sound (by decide)
  · have hcases : n < 2048 ∨ 2048 ≤ n ∧ n < 2560 ∨ 2560 ≤ n ∧ n < 3072 ∨ 3072 ≤ n ∧ n < 3584 := by
      omega
    rcases hcases with h | ⟨h,hn'⟩ | ⟨h,hn'⟩ | ⟨h,hn'⟩
    · exact useUnaryAt (a:=1) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact useUnaryAt (a:=512) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact useUnaryAt (a:=2561) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)
    · exact useUnaryAt (a:=3073) (by decide) (by omega)
        ⟨by omega,by omega,by omega,by omega⟩ (by decide)

theorem anchor_mid_lower {n b : ℕ} (hn : 1024 < n) (hr : n%512 < 2)
    (hb : 2 ≤ b) (hb' : b < 512) : RawOption value (· ∈ aux) n b := by
  by_cases h : n%512 = 1 ∧ b = 2
  · let a := 512*(n/512-2)+b
    have ha : 0 < a := by dsimp [a]; omega
    have hka : n-a = 1023 := by dsimp [a]; omega
    have hra : a%512 = b := by dsimp [a]; omega
    have hv : value a = b := (value_regular (by omega : 2 ≤ a%512)).trans hra
    refine useUnaryAt ha (by omega) ?_ hv
    rw [hka]
    decide
  · let a := 512*(n/512-1)+b
    have ha : 0 < a := by dsimp [a]; omega
    have hka : 0 < n-a ∧ n-a ≤ 510 := by dsimp [a]; omega
    have hra : a%512 = b := by dsimp [a]; omega
    have hv : value a = b := (value_regular (by omega : 2 ≤ a%512)).trans hra
    exact useUnaryAt ha (by omega) ⟨hka.1,by omega,by omega,by omega⟩ hv

def bCode (b : ℕ) : ℕ := if b < 2 then b else b-510
def fromCode (b : ℕ) : ℕ := if b < 2 then b else b+510

private theorem code_inverts {b : ℕ} (hb : b < 2 ∨ 512 ≤ b) : fromCode (bCode b) = b := by
  rcases hb with h | h
  · simp [bCode,fromCode,h]
  · have hn : ¬ b < 2 := by omega
    have hn' : ¬ b-510 < 2 := by omega
    simp [bCode,fromCode,hn,hn']
    omega

def prefixWitness (n : ℕ) : Array ℕ :=
  match n with
  | 1025 => p1025 | 1536 => p1536 | 1537 => p1537 | 2048 => p2048
  | 2049 => p2049 | 2560 => p2560 | 4608 => p4608 | 6656 => p6656
  | 8704 => p8704 | 10752 => p10752 | 12800 => p12800 | _ => #[]

def witnessGood (n b : ℕ) : Bool :=
  let w := (prefixWitness n)[bCode b]!
  if w = 0 then specialTake n b
  else if w < 16384 then isUnary n b w
  else
    let i := w/16384-1
    let a := w%16384
    let k := aux[i]!
    decide (i < aux.length ∧ 0 < a ∧ a+k < n ∧ value a ^^^ value (n-k-a) = b)

theorem prefixWitnessSound {n b : ℕ} (h : witnessGood n b = true) :
    RawOption value (· ∈ aux) n b := by
  let w := (prefixWitness n)[bCode b]!
  change (if w = 0 then specialTake n b else if w < 16384 then isUnary n b w else _) = true at h
  by_cases hz : w = 0
  · have ht : Take n ∧ b = 0 := by simpa [hz,specialTake] using h
    exact Or.inl ht
  by_cases hs : w < 16384
  · have hu : isUnary n b w = true := by simpa [hz,hs] using h
    have ⟨ha,han,hU,hv⟩ : 0 < w ∧ w < n ∧ Unary (n-w) ∧ value w = b := by
      simpa [isUnary] using hu
    exact useUnaryAt ha han hU hv
  let i := w/16384-1
  let a := w%16384
  let k := aux[i]!
  have ⟨hi,ha,han,hxor⟩ : i < aux.length ∧ 0 < a ∧ a+k < n ∧ value a ^^^ value (n-k-a) = b := by
    simp only [if_neg hz,if_neg hs,decide_eq_true_eq] at h
    exact h
  have hk : k ∈ aux := by
    dsimp only [k]
    rw [getElem!_pos aux i hi]
    exact List.getElem_mem _
  exact Or.inr (Or.inr ⟨k,a,hk,ha,by omega,hxor⟩)

-- Each of the eleven anchors has one short directly verified witness array.
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem checksAnchor {v : ℕ × ℕ} (hv : v ∈ Anchor) :
    (List.range (value v.1-510)).all (fun i => witnessGood v.1 (fromCode i)) = true := by
  simp only [Anchor,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem prefixLower {n b : ℕ} (hn : n ≤ 15360) (hb : b < value n) :
    RawOption value (· ∈ aux) n b := by
  rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨hn',hval⟩ | ⟨hn',hval⟩ | hval
  · rw [← hvn] at hb ⊢
    have hAnchor := anchorBounds hv
    have hHigh : 512 ≤ value v.1 := by rw [anchorValue hv]; omega
    by_cases hm : 2 ≤ b ∧ b < 512
    · exact anchor_mid_lower hAnchor.1 hAnchor.2.2.2 hm.1 hm.2
    · have hbCode : bCode b < value v.1-510 := by unfold bCode; split <;> omega
      have hInv : fromCode (bCode b) = b := code_inverts (by omega)
      have hW := List.all_eq_true.mp (checksAnchor hv) (bCode b) (List.mem_range.mpr hbCode)
      rw [hInv] at hW
      exact prefixWitnessSound hW
  · have hb0 : b = 0 := by omega
    subst n b
    exact Or.inl ⟨by decide,rfl⟩
  · omega
  · by_cases hsmall : b < 2
    · exact smallOrdinaryLower hn hsmall (by omega) hval
    · obtain ⟨k,hk,hkn,he⟩ := ordinary_lower (by omega : 2 ≤ b) (by omega : b < n%512)
      exact Or.inr (Or.inl ⟨k,hk,hkn,he⟩)

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

def Left (j : ℕ) : Prop := Seed j ∨ Gate l j
def Right (j : ℕ) : Prop := Seed j ∨ Gate r j
def Active (v : ℕ × ℕ) (j : ℕ) : Prop :=
  (v ∈ Anchor ∧ j = 0) ∨
  (v = F ∧ Left j) ∨ (v = N ∧ Right j ∧ ¬ Left j) ∨
  (v = X ∧ PowSet j) ∨ (v = C ∧ PowSet j) ∨ (v = D ∧ PowSet j)

def Here (v : ℕ × ℕ) (n : ℕ) : Prop :=
  ∃ j, Active v j ∧ n = v.1+2560*j

theorem pow_iff (j : ℕ) : PowSet j ↔ Left j ∧ Right j := fixedPoint j

theorem activeTypes {v : ℕ × ℕ} {j : ℕ} (h : Active v j) : v ∈ Types := by
  rcases h with ⟨ha,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · simp [Types,ha]
  all_goals decide

theorem variableBounds {v : ℕ × ℕ} (hv : v ∈ Variable) :
    30720 < v.1 ∧ v.2 < 512 := by
  have h : Variable.all (fun v => decide (30720 < v.1 ∧ v.2 < 512)) = true := by decide
  simpa using List.all_eq_true.mp h v hv

theorem typeTag_lt {v : ℕ × ℕ} (hv : v ∈ Types) : v.2 < 512 := by
  have h : Types.all (fun v => decide (v.2 < 512)) = true := by decide
  simpa using List.all_eq_true.mp h v hv

theorem variable_eq_base {v w : ℕ × ℕ} (hv : v ∈ Variable) (hw : w ∈ Variable)
    (h : v.1%512 = w.1%512) : v.1 = w.1 := by
  have ht : Variable.all (fun v => Variable.all (fun w =>
      decide (v.1%512 ≠ w.1%512 ∨ v.1 = w.1))) = true := by decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht v hv) w hw
  simpa [h] using hh

private theorem variable_same_base {v w : ℕ × ℕ} (hv : v ∈ Variable) (hw : w ∈ Variable)
    (h : v.1 = w.1) : v = w ∨ (v = N ∧ w = X) ∨ (v = X ∧ w = N) := by
  have ht : Variable.all (fun v => Variable.all (fun w =>
      decide (v.1 ≠ w.1 ∨ v = w ∨ (v = N ∧ w = X) ∨ (v = X ∧ w = N)))) = true := by decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht v hv) w hw
  simpa [h] using hh

private theorem distinctAnchors {v w : ℕ × ℕ} (hv : v ∈ Anchor) (hw : w ∈ Anchor)
    (h : v.1 = w.1) : v = w := by
  have ht : Anchor.all (fun v => Anchor.all (fun w => decide (v.1 ≠ w.1 ∨ v = w))) = true := by decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht v hv) w hw
  simpa [h] using hh

theorem active_small_or_large {v : ℕ × ℕ} {j : ℕ} (hv : Active v j) :
    (v ∈ Anchor ∧ j = 0) ∨ v ∈ Variable := by
  rcases hv with hv | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl hv
  all_goals exact Or.inr (by decide)

theorem activeF (j : ℕ) : Active F j ↔ Left j := by simp [Active,Anchor,F,N,X,C,D]
theorem activeN (j : ℕ) : Active N j ↔ Right j ∧ ¬ Left j := by simp [Active,Anchor,F,N,X,C,D]
theorem activeX (j : ℕ) : Active X j ↔ PowSet j := by simp [Active,Anchor,F,N,X,C,D]
theorem activeC (j : ℕ) : Active C j ↔ PowSet j := by simp [Active,Anchor,F,N,X,C,D]
theorem activeD (j : ℕ) : Active D j ↔ PowSet j := by simp [Active,Anchor,F,N,X,C,D]

theorem activeAnchor {v : ℕ × ℕ} (hv : v ∈ Anchor) (j : ℕ) : Active v j ↔ j = 0 := by
  have ha : Anchor.all (fun v => decide (v ≠ F ∧ v ≠ N ∧ v ≠ X ∧ v ≠ C ∧ v ≠ D)) = true := by decide
  have h : v ≠ F ∧ v ≠ N ∧ v ≠ X ∧ v ≠ C ∧ v ≠ D := by simpa using List.all_eq_true.mp ha v hv
  simp [Active,hv,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem uniqueness {v w : ℕ × ℕ} {i j : ℕ}
    (hv : Active v i) (hw : Active w j) (h : v.1+2560*i = w.1+2560*j) : v = w ∧ i = j := by
  rcases active_small_or_large hv with ⟨ha,rfl⟩ | hV <;>
    rcases active_small_or_large hw with ⟨hb,rfl⟩ | hW
  · exact ⟨distinctAnchors ha hb (by omega),rfl⟩
  · have hV := anchorBounds ha; have hW' := variableBounds hW; omega
  · have hV' := variableBounds hV; have hW' := anchorBounds hb; omega
  · have hb := variable_eq_base hV hW (by omega)
    have hij : i = j := by omega
    subst j
    rcases variable_same_base hV hW hb with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact False.elim (((activeN i).mp hv).2 ((pow_iff i).mp ((activeX i).mp hw)).1)
    · exact False.elim (((activeN i).mp hw).2 ((pow_iff i).mp ((activeX i).mp hv)).1)

theorem sameHere {v w : ℕ × ℕ} {n : ℕ} (hv : Here v n) (hw : Here w n) : v = w := by
  obtain ⟨i,hi,he⟩ := hv
  obtain ⟨j,hj,hf⟩ := hw
  exact (uniqueness hi hj (he.symm.trans hf)).1

noncomputable def intended (n : ℕ) : ℕ := by
  classical
  exact if n ≤ 15360 then value n else if Here F n then 704 else if Here N n then 704
    else if Here X n then 810 else if Here C n then 772 else if Here D n then 776
    else n%512

theorem intended_prefix {n : ℕ} (hn : n ≤ 15360) : intended n = value n := by
  simp [intended,hn]

theorem intended_tail_base {n : ℕ} (hn : 15360 < n) : value n = n%512 := by
  rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨he,_⟩ | ⟨he,_⟩ | hr
  · have hb := anchorBounds hv
    omega
  · omega
  · omega
  · exact hr

theorem intended_low {n : ℕ} (hn : intended n < 512) : intended n = value n := by
  by_cases hp : n ≤ 15360
  · exact intended_prefix hp
  · rw [intended_tail_base (by omega)]
    unfold intended at *
    simp only [if_neg hp] at *
    split at * <;> try omega
    split at * <;> try omega
    split at * <;> try omega
    split at * <;> try omega
    split at * <;> try omega
    simp_all

theorem intended_here {n : ℕ} {v : ℕ × ℕ} (h : Here v n) : intended n = 512+v.2 := by
  obtain ⟨j,hj,hv⟩ := h
  rcases active_small_or_large hj with ⟨ha,rfl⟩ | hVariable
  · have hb := anchorBounds ha
    rw [intended_prefix (by omega), show n = v.1 by omega, anchorValue ha]
  · have hn : ¬ n ≤ 15360 := by have h := variableBounds hVariable; omega
    have hh (u : ℕ × ℕ) (hu : u ≠ v) : ¬ Here u n := fun h =>
      hu (sameHere h ⟨j,hj,hv⟩)
    simp only [Variable,List.mem_cons,List.not_mem_nil,or_false] at hVariable
    unfold intended
    rw [if_neg hn]
    rcases hVariable with rfl | rfl | rfl | rfl | rfl
    · rw [if_pos ⟨j,hj,hv⟩]; rfl
    · rw [if_neg (hh F (by decide)),if_pos ⟨j,hj,hv⟩]; rfl
    · rw [if_neg (hh F (by decide)),if_neg (hh N (by decide)),if_pos ⟨j,hj,hv⟩]; rfl
    · rw [if_neg (hh F (by decide)),if_neg (hh N (by decide)),if_neg (hh X (by decide)),
        if_pos ⟨j,hj,hv⟩]; rfl
    · rw [if_neg (hh F (by decide)),if_neg (hh N (by decide)),if_neg (hh X (by decide)),
        if_neg (hh C (by decide)),if_pos ⟨j,hj,hv⟩]; rfl

theorem intended_high {n : ℕ} (hn : 512 ≤ intended n) :
    ∃ v, Here v n ∧ intended n = 512+v.2 := by
  by_cases hp : n ≤ 15360
  · rw [intended_prefix hp] at hn
    rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨_,hval⟩ | ⟨_,hval⟩ | hval
    · exact ⟨v,⟨0,(activeAnchor hv 0).mpr rfl,by omega⟩,by rw [intended_prefix hp,hval]⟩
    all_goals omega
  · unfold intended at hn
    simp only [if_neg hp] at hn
    by_cases hF : Here F n
    · exact ⟨F,hF,intended_here hF⟩
    by_cases hN : Here N n
    · exact ⟨N,hN,intended_here hN⟩
    by_cases hX : Here X n
    · exact ⟨X,hX,intended_here hX⟩
    by_cases hC : Here C n
    · exact ⟨C,hC,intended_here hC⟩
    by_cases hD : Here D n
    · exact ⟨D,hD,intended_here hD⟩
    simp only [if_neg hF,if_neg hN,if_neg hX,if_neg hC,if_neg hD] at hn
    omega

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

def Split (k : ℕ) : Prop := k ∈ aux ∨ k ∈ gates
instance (k : ℕ) : Decidable (Split k) := by unfold Split; infer_instance

def digits (k : ℕ) : ℕ :=
  (if Take k then 1 else 0)+(if Unary k then 2 else 0)+(if Split k then 4 else 0)

theorem digit_facts (k : ℕ) : digits k < 8 ∧
    ((digits k).testBit 0 = true ↔ Take k) ∧
    ((digits k).testBit 1 = true ↔ Unary k) ∧
    ((digits k).testBit 2 = true ↔ Split k) := by
  by_cases ht : Take k <;> by_cases hu : Unary k <;> by_cases hs : Split k
  all_goals simp [digits,ht,hu,hs] <;> decide

theorem gateCodesBound {k : ℕ} (hk : k ∈ gates) : k ≤ 5378427 := by
  have h : gates.all (fun k => decide (k ≤ 5378427)) = true := by decide
  simpa using List.all_eq_true.mp h k hk

theorem split_safe {k : ℕ} (hk : Split k) :
    (k%2 = 1 ∧ 3 ≤ k%512 ∧ k%512 ≤ 509) ∧
    (∀ v ∈ Variable, ∀ u ∈ Types, ¬ Conflict v u k) := by
  rcases hk with ha | hg
  · obtain ⟨⟨_,_,h₂,h₃,h₄⟩,_,hc,_⟩ := auxiliary_safe ha
    exact ⟨⟨h₂,h₃,h₄⟩,hc⟩
  · obtain ⟨row,hr,s,hs,rfl⟩ := (gates_spec k).mp hg
    obtain ⟨_,h₂,h₃,h₄,_,hc⟩ := gate_safe hr hs
    exact ⟨⟨h₂,h₃,h₄⟩,hc⟩

theorem smallLow {n : ℕ} (h : intended n < 512) :
    n = 512 ∨ n = 513 ∨ value n = n%512 := by
  rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨hn,_⟩ | ⟨hn,_⟩ | hval
  · have he := intended_low h
    omega
  · exact Or.inl hn
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr hval)

theorem lowSelector {n : ℕ} (h : intended n < 512) :
    intended n = n%512 ∨ (n%512 < 2 ∧ intended n < 2) := by
  have he := intended_low h
  rcases smallLow h with hn | hn | ho
  · subst n
    right
    rw [he]
    decide
  · subst n
    right
    rw [he]
    decide
  · exact Or.inl (he.trans ho)

theorem splitHit_two_high {k a b : ℕ} (hk : Split k)
    (h : intended a ^^^ intended b = (a+b+k)%512) :
    512 ≤ intended a ∧ 512 ≤ intended b := by
  obtain ⟨⟨ho,h₁,h₂⟩,_⟩ := split_safe hk
  by_cases hA : intended a < 512 <;> by_cases hB : intended b < 512
  · rw [intended_low hA,intended_low hB] at h
    exact False.elim (noOrdinaryHit ho h₁ h₂ (smallLow hA) (smallLow hB) h)
  · obtain ⟨v,⟨j,hv,he⟩,hV⟩ := intended_high (by omega : 512 ≤ intended b)
    have ht := typeTag_lt (activeTypes hv)
    rw [hV,Nat.xor_comm, (xorDecompose ht hA).2.1] at h
    omega
  · obtain ⟨v,⟨j,hv,he⟩,hV⟩ := intended_high (by omega : 512 ≤ intended a)
    have ht := typeTag_lt (activeTypes hv)
    rw [hV, (xorDecompose ht hB).2.1] at h
    omega
  · omega

def GateHit (n : ℕ) : Prop :=
  ∃ row ∈ rows, ∃ s ∈ row.indices, ∃ i j : ℕ,
    Active row.part₁ i ∧ Active row.part₂ j ∧ n = row.target.1+2560*(i+j+s)

def HitOption (n : ℕ) : Prop :=
  ∃ k a b, Split k ∧ 0 < a ∧ 0 < b ∧ n = a+b+k ∧ intended a ^^^ intended b = n%512

private theorem active_size_pos {v : ℕ × ℕ} {i : ℕ} (h : Active v i) :
    0 < v.1+2560*i := by
  rcases active_small_or_large h with ⟨ha,_⟩ | hv
  · have hb := anchorBounds ha; omega
  · have hb := variableBounds hv; omega

theorem hits_exactly_gated (n : ℕ) : HitOption n ↔ GateHit n := by
  constructor
  · rintro ⟨k,a,b,hk,ha,hb,he,hh⟩
    have hh' : intended a ^^^ intended b = (a+b+k)%512 := by rwa [← he]
    obtain ⟨hA,hB⟩ := splitHit_two_high hk hh'
    obtain ⟨v,⟨i,hi,hai⟩,hV⟩ := intended_high hA
    obtain ⟨u,⟨j,hj,hbj⟩,hU⟩ := intended_high hB
    have hv := activeTypes hi
    have hu := activeTypes hj
    have htv := typeTag_lt hv
    have htu := typeTag_lt hu
    rw [hV,hU,(xorDecompose htv htu).2.2] at hh'
    have hHit : Hit v u k := by unfold Hit; omega
    rcases hk with ha' | hg
    · exact False.elim ((auxiliary_safe ha').2.1 v hv u hu hHit)
    · obtain ⟨row,hr,s,hs,rfl⟩ := (gates_spec k).mp hg
      have hsafe := gate_safe hr hs
      have hPair := (hsafe.2.2.2.2.1 v hv u hu).mp hHit
      have hK : row.part₁.1+row.part₂.1+gateK row s = row.target.1+2560*s := by
        have hbig := hsafe.1
        unfold gateK at *
        omega
      rcases hPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨row,hr,s,hs,i,j,hi,hj,by omega⟩
      · exact ⟨row,hr,s,hs,j,i,hj,hi,by omega⟩
  · rintro ⟨row,hr,s,hs,i,j,hi,hj,he⟩
    let a := row.part₁.1+2560*i
    let b := row.part₂.1+2560*j
    have hA : intended a = 512+row.part₁.2 := intended_here ⟨i,hi,rfl⟩
    have hB : intended b = 512+row.part₂.2 := intended_here ⟨j,hj,rfl⟩
    have hsafe := gate_safe hr hs
    have hK : row.part₁.1+row.part₂.1+gateK row s = row.target.1+2560*s := by
      have hbig := hsafe.1
      unfold gateK at *
      omega
    have hv := activeTypes hi
    have hu := activeTypes hj
    have hHit := (hsafe.2.2.2.2.1 _ hv _ hu).mpr (Or.inl ⟨rfl,rfl⟩)
    refine ⟨gateK row s,a,b,Or.inr ((gates_spec _).mpr ⟨row,hr,s,hs,rfl⟩),
      active_size_pos hi,active_size_pos hj,?_,?_⟩
    · dsimp [a,b]; omega
    · rw [hA,hB,(xorDecompose (typeTag_lt hv) (typeTag_lt hu)).2.2]
      unfold Hit at hHit
      omega

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

def TailSignal (n : ℕ) : Prop :=
  (∃ j, n = F.1+2560*j ∧ Left j) ∨ (∃ j, n = X.1+2560*j ∧ Right j) ∨
  (∃ j, n = C.1+2560*j ∧ PowSet j) ∨ (∃ j, n = D.1+2560*j ∧ PowSet j)

theorem gateSignal (n : ℕ) : GateHit n ↔ TailSignal n := by
  constructor
  · rintro ⟨row,hr,s,hs,i,j,hi,hj,he⟩
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hi0 : i = 0 := (activeAnchor (by decide) i).mp hi
      have hj0 : j = 0 := (activeAnchor (by decide) j).mp hj
      subst i j
      exact Or.inl ⟨s,by simpa using he,Or.inl ((seed_spec s).mp hs)⟩
    · have hi0 : i = 0 := (activeAnchor (by decide) i).mp hi
      have hj0 : j = 0 := (activeAnchor (by decide) j).mp hj
      subst i j
      exact Or.inr (Or.inl ⟨s,by simpa using he,Or.inl ((seed_spec s).mp hs)⟩)
    · exact Or.inl ⟨i+j+s,he,Or.inr ((natGate_spec l (Or.inl rfl) _).mpr
          ⟨s,hs,i,j,(activeX i).mp hi,(activeC j).mp hj,rfl⟩)⟩
    · exact Or.inr (Or.inl ⟨i+j+s,he,Or.inr ((natGate_spec r (Or.inr rfl) _).mpr
          ⟨s,hs,i,j,(activeC i).mp hi,(activeD j).mp hj,rfl⟩)⟩)
    · have h0 : s = 0 := by simpa using hs
      have hj0 : j = 0 := (activeAnchor (by decide) j).mp hj
      subst s j
      exact Or.inr (Or.inr (Or.inl ⟨i,by simpa using he,(activeX i).mp hi⟩))
    · have h0 : s = 0 := by simpa using hs
      have hj0 : j = 0 := (activeAnchor (by decide) j).mp hj
      subst s j
      exact Or.inr (Or.inr (Or.inr ⟨i,by simpa using he,(activeC i).mp hi⟩))
  · rintro (⟨x,hx,hS | hG⟩ | ⟨x,hx,hS | hG⟩ | ⟨x,hx,hZ⟩ | ⟨x,hx,hZ⟩)
    · refine ⟨⟨(10752,46),(1025,0),F,seeds⟩,by decide,x,(seed_spec x).mpr hS,
        0,0,(activeAnchor (by decide) 0).mpr rfl,(activeAnchor (by decide) 0).mpr rfl,?_⟩
      simpa using hx
    · obtain ⟨s,hs,i,j,hi,hj,rfl⟩ := (natGate_spec l (Or.inl rfl) x).mp hG
      exact ⟨⟨X,C,F,shifts l⟩,by decide,s,hs,i,j,(activeX i).mpr hi,(activeC j).mpr hj,hx⟩
    · refine ⟨⟨(4608,12),(1025,0),X,seeds⟩,by decide,x,(seed_spec x).mpr hS,
        0,0,(activeAnchor (by decide) 0).mpr rfl,(activeAnchor (by decide) 0).mpr rfl,?_⟩
      simpa using hx
    · obtain ⟨s,hs,i,j,hi,hj,rfl⟩ := (natGate_spec r (Or.inr rfl) x).mp hG
      exact ⟨⟨C,D,X,shifts r⟩,by decide,s,hs,i,j,(activeC i).mpr hi,(activeD j).mpr hj,hx⟩
    · refine ⟨⟨X,(12800,77),C,[0]⟩,by decide,0,by decide,
        x,0,(activeX x).mpr hZ,(activeAnchor (by decide) 0).mpr rfl,?_⟩
      simpa using hx
    · refine ⟨⟨C,(10752,46),D,[0]⟩,by decide,0,by decide,
        x,0,(activeC x).mpr hZ,(activeAnchor (by decide) 0).mpr rfl,?_⟩
      simpa using hx

theorem signalOfHere {n : ℕ} {v : ℕ × ℕ} (hn : 15360 < n) (h : Here v n) :
    TailSignal n := by
  obtain ⟨j,hj,hv⟩ := h
  rcases hj with ⟨ha,rfl⟩ | ⟨rfl,h⟩ | ⟨rfl,h,_⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have h := anchorBounds ha; omega
  · exact Or.inl ⟨j,hv,h⟩
  · exact Or.inr (Or.inl ⟨j,hv,h⟩)
  · exact Or.inr (Or.inl ⟨j,hv,((pow_iff j).mp h).2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j,hv,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j,hv,h⟩))

theorem hereOfSignal {n : ℕ} (h : TailSignal n) : ∃ v, Here v n := by
  rcases h with ⟨j,hn,h⟩ | ⟨j,hn,h⟩ | ⟨j,hn,h⟩ | ⟨j,hn,h⟩
  · exact ⟨F,j,(activeF j).mpr h,hn⟩
  · by_cases hl : Left j
    · exact ⟨X,j,(activeX j).mpr ((pow_iff j).mpr ⟨hl,h⟩),hn⟩
    · exact ⟨N,j,(activeN j).mpr ⟨h,hl⟩,hn⟩
  · exact ⟨C,j,(activeC j).mpr h,hn⟩
  · exact ⟨D,j,(activeD j).mpr h,hn⟩

theorem hit_iff_high {n : ℕ} (hn : 15360 < n) : HitOption n ↔ 512 ≤ intended n := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hereOfSignal ((gateSignal n).mp ((hits_exactly_gated n).mp h))
    have he := intended_here hv
    omega
  · intro h
    obtain ⟨v,hv,_⟩ := intended_high h
    exact (hits_exactly_gated n).mpr ((gateSignal n).mpr (signalOfHere hn hv))

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

theorem hit_no_prefix {n : ℕ} (hn : n ≤ 15360) : ¬ HitOption n := by
  intro h
  obtain ⟨row,hr,s,hs,i,j,hi,hj,he⟩ := (hits_exactly_gated n).mp h
  have hbig := (gate_safe hr hs).1
  unfold gateK at hbig
  omega

private theorem forcedConflict {v u : ℕ × ℕ} {i j a b k : ℕ}
    (hn : v.1+2560*i = a+b+k) (ha : a = u.1+2560*j)
    (hu : u.2 < 512) (hb : intended b < 512)
    (hv : intended a = 512+u.2)
    (h : intended a ^^^ intended b = 512+v.2) : Conflict v u k := by
  rw [hv,(xorDecompose hu hb).2.1] at h
  have he : u.2 ^^^ intended b = v.2 := by omega
  have ht : intended b = v.2 ^^^ u.2 := by
    rw [← he, Nat.xor_comm u.2 _, Nat.xor_xor_cancel_right]
  have hr : residue v u k = b%512 := by unfold residue; omega
  unfold Conflict
  rw [hr,← ht]
  rcases lowSelector hb with he | hsw
  · exact Or.inl he.symm
  · exact Or.inr hsw

theorem highSplitVariableNo {v : ℕ × ℕ} (hv : v ∈ Variable) {i a b k : ℕ}
    (hn : v.1+2560*i = a+b+k) (hk : Split k) :
    intended a ^^^ intended b ≠ 512+v.2 := by
  intro h
  have hc := (split_safe hk).2 v hv
  by_cases hA : intended a < 512 <;> by_cases hB : intended b < 512
  · have hh := (xorDecompose hA hB).1
    omega
  · obtain ⟨u,⟨j,hj,he⟩,hU⟩ := intended_high (by omega : 512 ≤ intended b)
    have hu := activeTypes hj
    rw [Nat.xor_comm] at h
    exact hc u hu (forcedConflict (by omega : v.1+2560*i = b+a+k) he (typeTag_lt hu) hA hU h)
  · obtain ⟨u,⟨j,hj,he⟩,hU⟩ := intended_high (by omega : 512 ≤ intended a)
    have hu := activeTypes hj
    exact hc u hu (forcedConflict hn he (typeTag_lt hu) hB hU h)
  · obtain ⟨u,hu,hU⟩ := intended_high (by omega : 512 ≤ intended a)
    obtain ⟨w,hw,hW⟩ := intended_high (by omega : 512 ≤ intended b)
    obtain ⟨x,hU',_⟩ := hu
    obtain ⟨y,hW',_⟩ := hw
    have hlt := (xorDecompose (typeTag_lt (activeTypes hU')) (typeTag_lt (activeTypes hW'))).1
    rw [hU,hW,(xorDecompose (typeTag_lt (activeTypes hU')) (typeTag_lt (activeTypes hW'))).2.2] at h
    omega

private theorem small_high_anchor {n : ℕ} (hn : n ≤ 15360) {v : ℕ × ℕ}
    (hv : Here v n) : v ∈ Anchor ∧ v.1 = n := by
  obtain ⟨j,hj,he⟩ := hv
  rcases active_small_or_large hj with ⟨ha,rfl⟩ | hb
  · exact ⟨ha,by omega⟩
  · have hd := variableBounds hb
    omega

theorem highSplitAnchorNo {v : ℕ × ℕ} (hv : v ∈ Anchor) {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : v.1 = a+b+k) (hk : k ∈ aux) :
    intended a ^^^ intended b ≠ 512+v.2 := by
  intro h
  have hbnd := anchorBounds hv
  have hc := (auxiliary_safe hk).2.2.2 v hv
  by_cases hA : intended a < 512 <;> by_cases hB : intended b < 512
  · have hh := (xorDecompose hA hB).1
    omega
  · obtain ⟨u,hu,hU⟩ := intended_high (by omega : 512 ≤ intended b)
    have ⟨hAn,he⟩ := small_high_anchor (by omega : b ≤ 15360) hu
    rw [Nat.xor_comm] at h
    have hconf := forcedConflict (by omega : v.1+2560*0 = b+a+k)
      (by omega : b = u.1+2560*0) (anchorBounds hAn).2.2.1 hA hU h
    rcases hc u hAn with hd | hl
    · exact hd hconf
    · omega
  · obtain ⟨u,hu,hU⟩ := intended_high (by omega : 512 ≤ intended a)
    have ⟨hAn,he⟩ := small_high_anchor (by omega : a ≤ 15360) hu
    have hconf := forcedConflict (by omega : v.1+2560*0 = a+b+k)
      (by omega : a = u.1+2560*0) (anchorBounds hAn).2.2.1 hB hU h
    rcases hc u hAn with hd | hl
    · exact hd hconf
    · omega
  · obtain ⟨u,hu,hU⟩ := intended_high (by omega : 512 ≤ intended a)
    obtain ⟨w,hw,hW⟩ := intended_high (by omega : 512 ≤ intended b)
    obtain ⟨x,hU',_⟩ := hu
    obtain ⟨y,hW',_⟩ := hw
    have hlt := (xorDecompose (typeTag_lt (activeTypes hU')) (typeTag_lt (activeTypes hW'))).1
    rw [hU,hW,(xorDecompose (typeTag_lt (activeTypes hU')) (typeTag_lt (activeTypes hW'))).2.2] at h
    omega

theorem prefixNo {n : ℕ} (hn : n ≤ 15360) : ¬ RawOption intended Split n (intended n) := by
  intro h
  rw [intended_prefix hn] at h
  rcases h with ⟨ht,he⟩ | ⟨k,hk,hkn,he⟩ | ⟨k,a,hk,ha,hkan,he⟩
  · exact value_not_take ht he
  · rw [intended_prefix (by omega)] at he
    exact prefixUnaryNo hk hkn he
  let b := n-k-a
  have hb : 0 < b := by dsimp [b]; omega
  have hnb : n = a+b+k := by dsimp [b]; omega
  change intended a ^^^ intended b = value n at he
  rcases hk with hAux | hGate
  · rcases valueCases n with ⟨v,hv,hvn,hval⟩ | ⟨hn',_⟩ | ⟨hn',_⟩ | hr
    · rw [hval] at he
      exact highSplitAnchorNo hv ha hb (by omega) hAux he
    · have hbig := (auxiliary_safe hAux).1.1
      omega
    · have hbig := (auxiliary_safe hAux).1.1
      omega
    · exact hit_no_prefix hn ⟨k,a,b,Or.inl hAux,ha,hb,hnb,he.trans hr⟩
  · obtain ⟨row,hr,s,hs,rfl⟩ := (gates_spec k).mp hGate
    have hbig := (gate_safe hr hs).1
    omega

theorem prefixCoverage {n b : ℕ} (hn : n ≤ 15360) (hb : b < intended n) :
    RawOption intended Split n b := by
  rw [intended_prefix hn] at hb
  rcases prefixLower hn hb with h | ⟨k,hk,hkn,he⟩ | ⟨k,a,hk,ha,hkan,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨k,hk,hkn,by rwa [intended_prefix (by omega)]⟩)
  · exact Or.inr (Or.inr ⟨k,a,Or.inl hk,ha,hkan,
      by rwa [intended_prefix (by omega),intended_prefix (by omega)]⟩)

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

private theorem low_aboveAnchors {n : ℕ} (hn : 12800 < n) (h : intended n < 512) :
    intended n = n%512 := by
  rcases lowSelector h with he | he
  · exact he
  · rw [intended_low h]
    rcases smallLow h with hs | hs | hs
    · omega
    · omega
    · exact hs

private theorem nearNotTwoHigh {a b : ℕ} (ha : 12800 < a) (hb : 12800 < b)
    (h : a = b+512) : intended a < 512 ∨ intended b < 512 := by
  by_contra! hnot
  obtain ⟨v,⟨i,hi,ha'⟩,_⟩ := intended_high hnot.1
  obtain ⟨w,⟨j,hj,hb'⟩,_⟩ := intended_high hnot.2
  rcases active_small_or_large hi with ⟨hAv,rfl⟩ | hV
  · have h := anchorBounds hAv
    omega
  rcases active_small_or_large hj with ⟨hAw,rfl⟩ | hW
  · have h := anchorBounds hAw
    omega
  have hbase := variable_eq_base hV hW (by omega : v.1%512 = w.1%512)
  omega

theorem tailLowOther {n b : ℕ} (hn : 15360 < n) (hb : b < 512)
    (hne : b ≠ n%512) : RawOption intended Split n b := by
  let d := (n+512-b)%512
  have hd : 0 < d ∧ d < 512 := by dsimp [d]; omega
  let k₁ := 512+d
  let k₂ := 1024+d
  have hk₁ : Unary k₁ := by unfold Unary k₁; omega
  have hk₂ : Unary k₂ := by unfold Unary k₂; omega
  have hrem₁ : (n-k₁)%512 = b := by dsimp [k₁,d]; omega
  have hrem₂ : (n-k₂)%512 = b := by dsimp [k₂,d]; omega
  have hbig₁ : 12800 < n-k₁ := by dsimp [k₁]; omega
  have hbig₂ : 12800 < n-k₂ := by dsimp [k₂]; omega
  have hdif : n-k₁ = (n-k₂)+512 := by dsimp [k₁,k₂]; omega
  rcases nearNotTwoHigh hbig₁ hbig₂ hdif with h | h
  · exact Or.inr (Or.inl ⟨k₁,hk₁,by omega,(low_aboveAnchors hbig₁ h).trans hrem₁⟩)
  · exact Or.inr (Or.inl ⟨k₂,hk₂,by omega,(low_aboveAnchors hbig₂ h).trans hrem₂⟩)

theorem tailLowFromHit {n : ℕ} (hh : HitOption n) : RawOption intended Split n (n%512) := by
  obtain ⟨k,a,b,hk,ha,hb,he,hv⟩ := hh
  exact Or.inr (Or.inr ⟨k,a,hk,ha,by omega,by rw [show n-k-a = b by omega,hv]⟩)

theorem tailOrdinaryNo {n : ℕ} (hn : 15360 < n) (hnot : ¬ HitOption n) :
    ¬ RawOption intended Split n (n%512) := by
  rintro (⟨ht,_⟩ | ⟨k,hk,hkn,hv⟩ | ⟨k,a,hk,ha,hkan,hv⟩)
  · have h : ∀ x, Take x → x ≤ 12800 := by
      intro x hx
      rcases hx with ⟨_,h⟩ | h
      · omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        omega
    have := h n ht
    omega
  · obtain ⟨hk0,hk2,hkm,hk511⟩ := hk
    have hb : 12800 < n-k := by omega
    have hl : intended (n-k) < 512 := by omega
    rw [low_aboveAnchors hb hl] at hv
    omega
  · exact hnot ⟨k,a,n-k-a,hk,ha,by omega,by omega,hv⟩

end GuyRules

/- Witnesses for Eggimann–Grigoruk (5.6), independently generated and Lean-checked. -/
namespace GuyRules
def highF : Array (ℕ × ℕ) := #[
  (10,172),(5,3),(8,0),(5,4),(0,4),(1,4),(0,3),(1,3),(0,2),(1,2),(0,1),(1,1),(10,176),(5,1),(10,175),(5,2),(8,1),(9,177),(8,2),(9,178),(10,168),(6,0),(10,167),(7,4),(0,0),(1,0),(4,0),(7,2),(8,3),(9,183),(8,4),(5,0),
  (8,179),(7,183),(8,180),(7,184),(8,177),(7,181),(8,178),(7,182),(8,183),(7,179),(8,184),(7,180),(8,181),(7,177),(8,182),(7,178),(0,184),(1,184),(0,183),(1,183),(0,182),(1,182),(0,181),(1,181),(0,180),(1,180),(0,179),(1,179),(0,178),(1,178),(0,177),(1,177),
  (0,176),(1,176),(0,175),(1,175),(4,174),(5,175),(0,174),(1,174),(4,173),(7,167),(0,173),(1,173),(0,172),(1,172),(4,172),(6,175),(4,171),(5,169),(0,171),(1,171),(0,170),(1,170),(0,169),(1,169),(0,168),(1,168),(0,167),(1,167),(0,166),(1,166),(0,165),(1,165),
  (0,164),(1,164),(0,163),(1,163),(0,162),(1,162),(0,161),(1,161),(0,160),(1,160),(4,160),(5,159),(0,159),(1,159),(0,158),(1,158),(0,157),(1,157),(0,156),(1,156),(0,155),(1,155),(4,155),(5,157),(0,154),(1,154),(0,153),(1,153),(0,152),(1,152),(4,152),(5,154),
  (0,151),(1,151),(0,150),(1,150),(0,149),(1,149),(0,148),(1,148),(0,147),(1,147),(0,146),(1,146),(4,145),(5,146),(0,145),(1,145),(8,146),(6,141),(8,147),(5,144),(0,144),(1,144),(4,144),(6,142),(0,143),(1,143),(0,142),(1,142),(0,141),(1,141),(0,140),(1,140),
  (0,139),(1,139),(0,138),(1,138),(0,137),(1,137),(0,136),(1,136),(0,135),(1,135),(0,134),(1,134),(0,133),(1,133),(4,133),(5,135),(0,132),(1,132),(4,132),(5,131),(0,131),(1,131),(0,130),(1,130),(4,129),(5,127),(0,129),(1,129),(0,128),(1,128),(0,127),(1,127)
]

def highX : Array (ℕ × ℕ) := #[
  (8,178),(7,182),(8,179),(6,184),(8,176),(7,180),(8,177),(7,181),(8,182),(5,184),(8,183),(7,179),(4,184),(7,176),(0,184),(1,184),(0,183),(1,183),(0,182),(1,182),(0,181),(1,181),(0,180),(1,180),(0,179),(1,179),(0,178),(1,178),(0,177),(1,177),(0,176),(1,176),
  (0,175),(1,175),(4,175),(5,174),(0,174),(1,174),(4,174),(5,175),(0,173),(1,173),(0,172),(1,172),(8,168),(5,172),(8,169),(5,173),(0,171),(1,171),(0,170),(1,170),(0,169),(1,169),(0,168),(1,168),(0,167),(1,167),(0,166),(1,166),(0,165),(1,165),(0,164),(1,164),
  (0,163),(1,163),(0,162),(1,162),(0,161),(1,161),(0,160),(1,160),(4,159),(5,157),(0,159),(1,159),(0,158),(1,158),(0,157),(1,157),(0,156),(1,156),(0,155),(1,155),(4,154),(5,155),(0,154),(1,154),(0,153),(1,153),(0,152),(1,152),(4,151),(5,152),(0,151),(1,151),
  (0,150),(1,150),(0,149),(1,149),(0,148),(1,148),(0,147),(1,147),(0,146),(1,146),(4,146),(5,145),(0,145),(1,145),(4,145),(5,146),(4,144),(5,143),(0,144),(1,144),(4,143),(5,144),(0,143),(1,143),(0,142),(1,142),(0,141),(1,141),(0,140),(1,140),(0,139),(1,139),
  (0,138),(1,138),(0,137),(1,137),(0,136),(1,136),(0,135),(1,135),(0,134),(1,134),(0,133),(1,133),(4,132),(5,133),(0,132),(1,132),(4,131),(6,127),(0,131),(1,131),(0,130),(1,130),(4,130),(6,128),(0,129),(1,129),(0,128),(1,128),(0,127),(1,127),(4,127),(5,129),
  (4,126),(5,124),(0,126),(1,126),(0,125),(1,125),(0,124),(1,124),(0,123),(1,123),(0,122),(1,122),(0,121),(1,121),(0,120),(1,120),(4,119),(5,117),(0,119),(1,119),(0,118),(1,118),(0,117),(1,117),(4,116),(5,114),(0,116),(1,116),(0,115),(1,115),(0,114),(1,114),
  (0,0),(5,112),(8,103),(5,113),(0,113),(1,113),(0,112),(1,112),(0,111),(1,111),(0,110),(1,110),(0,109),(1,109),(0,108),(1,108),(0,107),(1,107),(0,106),(1,106),(0,105),(1,105),(0,104),(1,104),(0,103),(1,103),(4,103),(5,102),(0,102),(1,102),(4,102),(5,103),
  (0,101),(1,101),(0,100),(1,100),(0,99),(1,99),(4,99),(5,101),(0,98),(1,98),(0,97),(1,97),(8,94),(5,97),(8,95),(5,98),(4,96),(5,94),(0,96),(1,96),(0,95),(1,95),(0,94),(1,94),(0,93),(1,93),(0,92),(1,92),(0,91),(1,91),(0,90),(1,90),
  (0,89),(1,89),(0,88),(1,88),(0,87),(1,87),(0,86),(1,86),(4,85),(5,83),(0,85),(1,85),(0,84),(1,84),(0,83),(1,83),(0,82),(1,82),(0,81),(1,81),(0,80),(1,80),(0,79),(1,79),(0,78),(1,78),(0,77),(1,77),(0,76),(1,76),(0,75),(1,75),
  (0,74),(1,74),(0,73),(1,73),(0,72),(1,72),(0,71),(1,71),(8,68),(5,69)
]

def highC : Array (ℕ × ℕ) := #[
  (5,122),(4,123),(1,124),(0,123),(1,123),(0,122),(1,122),(0,121),(1,121),(0,120),(1,120),(3,120),(2,119),(0,119),(1,119),(0,118),(1,118),(0,117),(1,117),(3,117),(2,116),(0,116),(1,116),(0,115),(1,115),(0,114),(1,114),(3,114),(5,114),(4,113),(2,113),(0,113),
  (1,113),(0,112),(1,112),(0,111),(1,111),(0,110),(1,110),(0,109),(1,109),(0,108),(1,108),(0,107),(1,107),(0,106),(2,105),(0,105),(1,105),(0,104),(1,104),(0,103),(1,103),(3,103),(2,102),(0,102),(1,102),(3,102),(2,101),(0,101),(1,101),(0,100),(1,100),(0,99),
  (1,99),(3,99),(2,98),(0,98),(1,98),(0,97),(1,97),(3,97),(5,96),(8,94),(6,97),(8,95),(2,96),(0,96),(1,96),(0,95),(1,95),(0,94),(1,94),(0,93),(1,93),(0,92),(1,92),(0,91),(1,91),(0,90),(1,90),(0,89),(1,89),(0,88),(1,88),(0,87),
  (1,87),(0,86),(1,86),(3,86),(2,85),(0,85),(1,85),(0,84),(1,84),(0,83),(1,83),(0,82),(1,82),(0,81),(1,81),(0,80),(1,80),(0,79),(1,79),(0,78),(1,78),(0,77),(1,77),(0,76),(1,76),(0,75),(1,75),(0,74),(1,74),(0,73),(1,73),(0,72),
  (1,72),(0,71),(1,71),(3,71),(5,71),(4,70),(2,70),(0,70),(1,70),(0,69),(1,69),(3,69),(2,68),(0,68),(1,68),(0,67),(1,67),(0,66),(1,66),(0,65),(1,65),(0,64),(1,64),(3,64),(2,63),(0,63),(1,63),(0,62),(1,62),(0,61),(1,61),(0,60),
  (1,60),(0,59),(1,59),(0,58),(1,58),(0,57),(1,57),(0,56),(1,56),(0,55),(1,55),(3,55),(2,54),(0,54),(1,54),(0,53),(1,53),(3,53),(6,49),(8,56),(2,52),(0,52),(1,52),(0,51),(1,51),(3,51),(2,50),(0,50),(1,50),(0,49),(1,49),(0,48),
  (1,48),(3,48),(2,47),(0,47),(1,47),(0,46),(1,46),(0,45),(1,45),(0,44),(1,44),(0,43),(1,43),(0,42),(1,42),(0,41),(1,41),(0,40),(1,40),(3,40),(5,40),(4,39),(2,39),(0,39),(1,39),(0,38),(1,38),(0,37),(1,37),(0,36),(1,36),(0,35),
  (1,35),(0,34),(1,34),(0,33),(1,33),(3,33),(2,32),(0,32),(1,32),(0,31),(1,31),(0,30),(1,30),(0,29),(1,29),(3,29),(2,28),(0,28),(1,28),(0,27),(1,27),(0,26),(1,26),(0,25),(1,25),(0,24),(1,24),(0,23),(1,23),(0,22),(1,22),(0,21),
  (1,21),(3,21),(6,18),(8,14)
]

def highD : Array (ℕ × ℕ) := #[
  (4,99),(5,98),(0,99),(1,99),(4,98),(5,99),(0,98),(1,98),(0,97),(1,97),(4,97),(6,98),(8,93),(7,89),(8,94),(5,97),(0,96),(1,96),(0,95),(1,95),(0,94),(1,94),(0,93),(1,93),(0,92),(1,92),(0,91),(1,91),(0,90),(1,90),(0,89),(1,89),
  (0,88),(1,88),(0,87),(1,87),(0,86),(1,86),(4,86),(5,88),(0,85),(1,85),(0,84),(1,84),(0,83),(1,83),(3,82),(1,82),(0,81),(1,81),(0,80),(1,80),(0,79),(1,79),(0,78),(1,78),(0,77),(1,77),(0,76),(1,76),(0,75),(1,75),(0,74),(1,74),
  (0,73),(1,73),(0,72),(1,72),(0,71),(1,71),(4,71),(5,73),(4,70),(6,71),(0,70),(1,70),(0,69),(1,69),(4,69),(6,72),(0,68),(1,68),(0,67),(1,67),(0,66),(1,66),(0,65),(1,65),(0,64),(1,64),(4,64),(5,63),(0,63),(1,63),(0,62),(1,62),
  (0,61),(1,61),(0,60),(1,60),(0,59),(1,59),(0,58),(1,58),(0,57),(1,57),(0,56),(1,56),(0,55),(1,55),(4,55),(5,57),(0,54),(1,54),(0,53),(1,53),(10,77),(5,53),(8,55),(5,54),(0,52),(1,52),(0,51),(1,51),(4,50),(5,51),(0,50),(1,50),
  (0,49),(1,49),(0,48),(1,48),(4,47),(5,48),(0,47),(1,47),(0,46),(1,46),(0,45),(1,45),(0,44),(1,44),(0,43),(1,43),(0,42),(1,42),(0,41),(1,41),(0,40),(1,40),(4,40),(5,42),(4,39),(5,37),(0,39),(1,39),(0,38),(1,38),(0,37),(1,37),
  (0,36),(1,36),(0,35),(1,35),(0,34),(1,34),(0,33),(1,33),(4,32),(5,30),(0,32),(1,32),(0,31),(1,31),(0,30),(1,30),(0,29),(1,29),(4,29),(5,28),(0,28),(1,28),(0,27),(1,27),(0,26),(1,26),(0,25),(1,25),(0,24),(1,24),(0,23),(1,23),
  (0,22),(1,22),(0,21),(1,21),(10,46),(5,21),(10,45),(5,22),(8,17),(5,19),(8,18),(5,20),(0,20),(1,20),(0,19),(1,19),(0,18),(1,18),(0,17),(1,17),(0,16),(1,16),(0,15),(1,15),(4,14),(6,16),(0,14),(1,14),(10,42),(5,14),(10,41),(6,17),
  (0,13),(1,13),(0,12),(1,12),(0,11),(1,11),(0,10),(1,10),(4,9),(5,8),(0,9),(1,9),(4,8),(5,9),(0,8),(1,8),(0,7),(1,7),(0,6),(1,6),(4,5),(5,6),(0,5),(1,5),(8,12),(7,9),(8,13),(6,5),(8,10),(6,7),(8,11),(6,6),
  (0,4),(1,4),(0,3),(1,3),(0,2),(1,2),(0,1),(1,1)
]
end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

def HighTargets : List (ℕ × ℕ) := [F,X,C,D]
def wData (v : ℕ × ℕ) : Array (ℕ × ℕ) :=
  if v = F then highF else if v = X then highX else if v = C then highC else highD

def wCheck (v : ℕ × ℕ) (t : ℕ) : Bool :=
  if v = X ∧ t = 192 then true else
  let pr := (wData v)[t]!
  let u := Anchor[pr.1]!
  let k := aux[pr.2]!
  let r := residue v u k
  decide (pr.1 < Anchor.length ∧ pr.2 < aux.length ∧
    r ∉ Types.map (fun u => u.1%512) ∧ r ≥ 2 ∧ u.2 ^^^ r = t)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
theorem wChecked : HighTargets.all (fun v => (List.range v.2).all (wCheck v)) = true := by decide

private theorem no_special_residue {n : ℕ} (hn : 2 ≤ n%512)
    (h : n%512 ∉ Types.map (fun u => u.1%512)) :
    intended n = n%512 := by
  by_cases hl : intended n < 512
  · rcases lowSelector hl with he | he
    · exact he
    · omega
  · obtain ⟨u,⟨j,hj,he⟩,_⟩ := intended_high (by omega : 512 ≤ intended n)
    exact False.elim (h (List.mem_map.mpr ⟨u,activeTypes hj,by omega⟩))

theorem highLowerTags {v : ℕ × ℕ} (hv : v ∈ HighTargets) {t i : ℕ}
    (ht : t < v.2) (hn : ¬ (v = X ∧ t = 192)) :
    RawOption intended Split (v.1+2560*i) (512+t) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp wChecked v hv) t (List.mem_range.mpr ht)
  simp only [wCheck,if_neg hn,decide_eq_true_eq] at hh
  let q := (wData v)[t]!
  let u := Anchor[q.1]!
  let k := aux[q.2]!
  have ⟨hu',hk',hR,hR2,hX⟩ :
      q.1 < Anchor.length ∧ q.2 < aux.length ∧
      residue v u k ∉ Types.map (fun u => u.1%512) ∧ 2 ≤ residue v u k ∧ u.2 ^^^ residue v u k = t := hh
  have hu : u ∈ Anchor := by
    dsimp only [u]
    rw [getElem!_pos Anchor q.1 hu']
    exact List.getElem_mem _
  have hk : k ∈ aux := by
    dsimp only [k]
    rw [getElem!_pos aux q.2 hk']
    exact List.getElem_mem _
  have hv' : v ∈ Variable := by
    simp only [HighTargets,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hvb := variableBounds hv'
  have hub := anchorBounds hu
  have hkb := (auxiliary_safe hk).1
  let b := v.1+2560*i-k-u.1
  have hb : 0 < b := by dsimp [b]; omega
  have hr : b%512 = residue v u k := by unfold b residue; omega
  have hLow : intended b = b%512 := no_special_residue (hr.symm ▸ hR2) (hr.symm ▸ hR)
  have hHigh : intended u.1 = 512+u.2 := intended_here ⟨0,(activeAnchor hu 0).mpr rfl,by omega⟩
  refine Or.inr (Or.inr ⟨k,u.1,Or.inl hk,by omega,by omega,?_⟩)
  change intended u.1 ^^^ intended b = 512+t
  rw [hHigh,hLow,(xorDecompose hub.2.2.1 (Nat.mod_lt _ (by decide))).2.1,hr,hX]

end GuyRules

namespace GuyRules
open GuyPrefix GuyCertA

private theorem smallStepSameTag {v u : ℕ × ℕ} (hv : v ∈ Variable) (hu : u ∈ Variable)
    {k i j : ℕ} (hk : Unary k) (hSize : v.1+2560*i = u.1+2560*j+k)
    (hTag : v.2 = u.2) : v = N ∧ u = F ∧ i = j ∧ k = 478 := by
  let δ (v u : ℕ × ℕ) := (v.1%2560+2560-u.1%2560)%2560
  have hδ : k = δ v u := by
    obtain ⟨hk0,hk4,_,_⟩ := hk
    unfold δ
    omega
  have test : Variable.all (fun v => Variable.all (fun u =>
      decide (v.2 ≠ u.2 ∨ ¬ Unary (δ v u) ∨ (v = N ∧ u = F ∧ δ v u = 478)))) = true := by
    decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp test v hv) u hu
  simp only [decide_eq_true_eq] at hh
  rw [← hδ] at hh
  have he : v = N ∧ u = F ∧ k = 478 := by simpa [hTag,hk] using hh
  obtain ⟨rfl,rfl,rfl⟩ := he
  change 31244+2560*i = 30766+2560*j+478 at hSize
  exact ⟨rfl,rfl,by omega,rfl⟩

theorem tailHighNo {n : ℕ} (hn : 15360 < n) (h : 512 ≤ intended n) :
    ¬ RawOption intended Split n (intended n) := by
  obtain ⟨v,⟨i,hi,hnv⟩,hval⟩ := intended_high h
  have hv : v ∈ Variable := by
    rcases active_small_or_large hi with ⟨hA,rfl⟩ | hv
    · have hb := anchorBounds hA
      omega
    · exact hv
  rintro (⟨ht,he⟩ | ⟨k,hk,hkn,he⟩ | ⟨k,a,hk,ha,hkan,he⟩)
  · omega
  · obtain ⟨u,⟨j,hj,hnu⟩,hU⟩ := intended_high (by omega : 512 ≤ intended (n-k))
    have hu : u ∈ Variable := by
      rcases active_small_or_large hj with ⟨hA,rfl⟩ | hu
      · have hb := anchorBounds hA
        have hvb := variableBounds hv
        obtain ⟨_,hK,_,_⟩ := hk
        omega
      · exact hu
    obtain ⟨rfl,rfl,rfl,_⟩ := smallStepSameTag hv hu (i:=i) (j:=j) hk (by omega) (by omega)
    exact ((activeN i).mp hi).2 ((activeF i).mp hj)
  · have hSize : v.1+2560*i = a+(n-k-a)+k := by omega
    exact highSplitVariableNo hv hSize hk (he.trans hval)

private theorem tag192ForX (j : ℕ) (hj : PowSet j) :
    RawOption intended Split (X.1+2560*j) 704 := by
  have hL := ((pow_iff j).mp hj).1
  have hF : Here F (F.1+2560*j) := ⟨j,(activeF j).mpr hL,rfl⟩
  refine Or.inr (Or.inl ⟨478,by decide,?_,?_⟩)
  · change 478 < 31244+2560*j
    omega
  · have he : X.1+2560*j-478 = F.1+2560*j := by change 31244+2560*j-478 = 30766+2560*j; omega
    rw [he,intended_here hF]
    rfl

theorem tailHighLower {n b : ℕ} (hn : 15360 < n) (h : 512 ≤ intended n) (hb : b < intended n) :
    RawOption intended Split n b := by
  by_cases hl : b < 512
  · by_cases he : b = n%512
    · rw [he]
      exact tailLowFromHit ((hit_iff_high hn).mpr h)
    · exact tailLowOther hn hl he
  · let t := b-512
    have hbt : b = 512+t := by dsimp [t]; omega
    obtain ⟨v,⟨i,hi,hv⟩,hval⟩ := intended_high h
    have ht : t < v.2 := by omega
    rcases hi with ⟨hA,rfl⟩ | ⟨rfl,hL⟩ | ⟨rfl,hR,hNL⟩ | ⟨rfl,hX⟩ | ⟨rfl,hC⟩ | ⟨rfl,hD⟩
    · have hB := anchorBounds hA
      omega
    · rw [hv,hbt]
      apply highLowerTags (by decide : F ∈ HighTargets) ht
      intro h
      exact (by decide : F ≠ X) h.1
    · rw [hv,hbt]
      have ht' : t < X.2 := by
        change t < 192 at ht
        change t < 298
        omega
      have hn' : ¬ (X = X ∧ t = 192) := by
        change t < 192 at ht
        omega
      have he : N.1 = X.1 := rfl
      rw [he]
      exact highLowerTags (by decide : X ∈ HighTargets) ht' hn'
    · rw [hv]
      by_cases ht' : t = 192
      · have he : b = 704 := by omega
        rw [he]
        exact tag192ForX i hX
      · rw [hbt]
        exact highLowerTags (by decide : X ∈ HighTargets) ht (fun hh => ht' hh.2)
    · rw [hv,hbt]
      exact highLowerTags (by decide : C ∈ HighTargets) ht (fun hh => (by decide : C ≠ X) hh.1)
    · rw [hv,hbt]
      exact highLowerTags (by decide : D ∈ HighTargets) ht (fun hh => (by decide : D ≠ X) hh.1)

theorem tail_no {n : ℕ} (hn : 15360 < n) : ¬ RawOption intended Split n (intended n) := by
  by_cases h : 512 ≤ intended n
  · exact tailHighNo hn h
  · have he := (intended_low (by omega : intended n < 512)).trans (intended_tail_base hn)
    rw [he]
    exact tailOrdinaryNo hn ((hit_iff_high hn).not.mpr h)

theorem tail_lower {n b : ℕ} (hn : 15360 < n) (hb : b < intended n) :
    RawOption intended Split n b := by
  by_cases h : 512 ≤ intended n
  · exact tailHighLower hn h hb
  · have he := (intended_low (by omega : intended n < 512)).trans (intended_tail_base hn)
    exact tailLowOther hn (by omega) (by omega)

end GuyRules

namespace GuyMex
open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

def Moves (d g : ℕ → ℕ) (n v : ℕ) : Prop :=
  (1 ≤ n ∧ (d n).testBit 0 = true ∧ v = 0) ∨
  (∃ k, 1 ≤ k ∧ k < n ∧ (d k).testBit 1 = true ∧ g (n-k) = v) ∨
  (∃ k a, 1 ≤ a ∧ k+a < n ∧ (d k).testBit 2 = true ∧
    g a ^^^ g (n-k-a) = v)

private theorem mex_eq_of_options {s : Finset ℕ} {v : ℕ}
    (hno : v ∉ s) (hall : ∀ u < v, u ∈ s) : mex s = v := by
  unfold mex
  apply Nat.le_antisymm
  · exact Nat.find_min' _ hno
  · by_contra! h
    have h₁ := Nat.find_spec (p:=fun m => m ∉ s)
      ⟨s.sup id + 1, fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)⟩
    exact h₁ (hall _ h)

theorem mex_induction {d g : ℕ → ℕ}
    (hno : ∀ n, ¬ Moves d g n (g n)) (hall : ∀ n u, u < g n → Moves d g n u) :
    ∀ n, nimValue d n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [nimValue.eq_def]
    apply mex_eq_of_options
    all_goals
      have hm (u : ℕ) : u ∈
        ((if 1 ≤ n ∧ (d n).testBit 0 then ({0}:Finset ℕ) else ∅) ∪
        ((Finset.Ico 1 n).filter (fun k => (d k).testBit 1)).image
          (fun k => if n-k < n then nimValue d (n-k) else 0) ∪
        ((Finset.range n ×ˢ Finset.range n).filter
          (fun p => (d p.1).testBit 2 ∧ 1 ≤ p.2 ∧ p.1+p.2 < n)).image
          (fun p => (if p.2 < n then nimValue d p.2 else 0) ^^^
            (if n-p.1-p.2 < n then nimValue d (n-p.1-p.2) else 0))) ↔ Moves d g n u := by
        simp only [Moves, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico,
          Finset.mem_product, Finset.mem_range, Prod.exists]
        constructor
        · rintro ((hz | ⟨k,⟨⟨hk,hkn⟩,hd⟩,hv⟩) | ⟨k,a,⟨⟨_,_⟩,hd,ha,hkan⟩,hv⟩)
          · left
            split at hz
            · simp_all
            · simp at hz
          · right; left
            rw [if_pos (by omega), ih _ (by omega)] at hv
            exact ⟨k,hk,hkn,hd,hv⟩
          · right; right
            rw [if_pos (by omega), if_pos (by omega), ih _ (by omega), ih _ (by omega)] at hv
            exact ⟨k,a,ha,hkan,hd,hv⟩
        · rintro (⟨hn,hd,rfl⟩ | ⟨k,hk,hkn,hd,hv⟩ | ⟨k,a,ha,hkan,hd,hv⟩)
          · left; left
            simp [hn,hd]
          · left; right
            refine ⟨k,⟨⟨hk,hkn⟩,hd⟩,?_⟩
            rw [if_pos (by omega), ih _ (by omega), hv]
          · right
            refine ⟨k,a,⟨⟨by omega,by omega⟩,hd,ha,hkan⟩,?_⟩
            rw [if_pos (by omega), if_pos (by omega), ih _ (by omega), ih _ (by omega), hv]
    · exact fun h => hno n ((hm _).mp h)
    · exact fun u hu => (hm _).mpr (hall n u hu)

end GuyMex

namespace GuyPeriodic

/-- An affine subsequence that recognizes the powers of four obstructs every eventual period.
This is the final implication in Eggimann--Grigoruk, Section 6, independently formalized. -/
theorem aperiodic (f : ℕ → ℕ) (C D v : ℕ) (hC : 0 < C)
    (hpow : ∀ a : ℕ, 1 ≤ a →
      (f (D + C * (a - 1)) = v ↔ ∃ m : ℕ, a = 4 ^ m)) :
    ¬ ∃ p, 0 < p ∧ ∃ N, ∀ n, N ≤ n → f (n + p) = f n := by
  rintro ⟨p, hp, N, h⟩
  let m := N + p + 1
  let a := 4 ^ m
  have bound : ∀ j : ℕ, j + 1 ≤ (4 : ℕ) ^ j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have ha : 1 ≤ a := le_trans (by omega : 1 ≤ m + 1) (bound m)
  have hn : N ≤ D + C * (a - 1) := by
    have hmul : a - 1 ≤ C * (a - 1) := by
      simpa using Nat.mul_le_mul_right (a - 1) (by omega : 1 ≤ C)
    have := bound m
    change m + 1 ≤ a at this
    dsimp [m] at this
    omega
  have hiter (n : ℕ) (hn : N ≤ n) (k : ℕ) : f (n + k * p) = f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, h (n + k * p) (by omega), ih]
  have hfa : f (D + C * (a - 1)) = v := (hpow a ha).2 ⟨m, rfl⟩
  have hea : D + C * (a + p - 1) = D + C * (a - 1) + C * p := by
    rw [show a + p - 1 = (a - 1) + p by omega, Nat.mul_add, Nat.add_assoc]
  have hfb : f (D + C * (a + p - 1)) = v := by
    rw [hea, hiter _ hn C, hfa]
  obtain ⟨j, hj⟩ := (hpow (a + p) (by omega)).1 hfb
  have hjm : m < j := by
    by_contra hh
    have hle : (4 : ℕ)^j ≤ 4^m := Nat.pow_le_pow_right (by decide) (by omega)
    change (4 : ℕ)^j ≤ a at hle
    omega
  have hnext : (4 : ℕ)^(m+1) ≤ 4^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hnext
  change a * 4 ≤ 4^j at hnext
  have hbound := bound m
  change m + 1 ≤ a at hbound
  dsimp [m] at hbound
  omega

end GuyPeriodic

namespace GuyRules
open GuyPrefix GuyCertA
open OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic

theorem digitsFinite : IsFiniteOctal digits := by
  constructor
  · intro k
    exact (digit_facts k).1
  · refine (Finset.range 5378428).finite_toSet.subset ?_
    intro k hk
    change digits k ≠ 0 at hk
    change k ∈ Finset.range 5378428
    rw [Finset.mem_range]
    by_contra! hbig
    have ht : ¬ Take k := by
      rintro (⟨_,ht⟩ | h)
      · omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        omega
    have hu : ¬ Unary k := by unfold Unary; omega
    have hs : ¬ Split k := by
      rintro (h | h)
      · have := (auxiliary_safe h).1.2.1
        omega
      · have := gateCodesBound h
        omega
    exact hk (by simp [digits,ht,hu,hs])

theorem moves_iff (n v : ℕ) :
    GuyMex.Moves digits intended n v ↔ RawOption intended Split n v := by
  unfold GuyMex.Moves RawOption
  simp only [(digit_facts n).2.1, (fun k => (digit_facts k).2.2.1),
    (fun k => (digit_facts k).2.2.2)]
  have hT : Take n → 1 ≤ n := by
    rintro (⟨h,_⟩ | h)
    · omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
  constructor
  · rintro (⟨_,ht,hv⟩ | ⟨k,_,hkn,hU,he⟩ | ⟨k,a,ha,hkan,hS,he⟩)
    · exact Or.inl ⟨ht,hv⟩
    · exact Or.inr (Or.inl ⟨k,hU,hkn,he⟩)
    · exact Or.inr (Or.inr ⟨k,a,hS,ha,hkan,he⟩)
  · rintro (⟨ht,hv⟩ | ⟨k,hU,hkn,he⟩ | ⟨k,a,hS,ha,hkan,he⟩)
    · exact Or.inl ⟨hT ht,ht,hv⟩
    · exact Or.inr (Or.inl ⟨k,hU.1,hkn,hU,he⟩)
    · exact Or.inr (Or.inr ⟨k,a,ha,hkan,hS,he⟩)

theorem exactNim (n : ℕ) : nimValue digits n = intended n := by
  apply GuyMex.mex_induction
  · intro a h
    have h' := (moves_iff _ _).mp h
    by_cases ha : a ≤ 15360
    · exact prefixNo ha h'
    · exact tail_no (by omega) h'
  · intro a b h
    apply (moves_iff _ _).mpr
    by_cases ha : a ≤ 15360
    · exact prefixCoverage ha h
    · exact tail_lower (by omega) h

theorem tag298Only {v : ℕ × ℕ} (hv : v ∈ Types) (ht : v.2 = 298) : v = X := by
  have hs : Types.all (fun v => decide (v.2 ≠ 298 ∨ v = X)) = true := by decide
  have hb := List.all_eq_true.mp hs v hv
  simpa [ht] using hb

theorem mainTag (j : ℕ) : intended (X.1+2560*j) = 810 ↔ PowSet j := by
  constructor
  · intro h
    obtain ⟨v,⟨i,hi,hSize⟩,hVal⟩ := intended_high (by omega :
      512 ≤ intended (X.1+2560*j))
    have hv : v = X := tag298Only (activeTypes hi) (by omega)
    subst v
    have he : i = j := by omega
    subst i
    exact (activeX j).mp hi
  · intro h
    have he := intended_here ⟨j,(activeX j).mpr h,rfl⟩
    exact he

theorem recognizeNim (a : ℕ) (ha : 1 ≤ a) :
    nimValue digits (31244+2560*336+(1296*2560)*(a-1)) = 810 ↔ ∃ m : ℕ, a = 4^m := by
  let j := 336+1296*(a-1)
  have he : 31244+2560*336+(1296*2560)*(a-1) = X.1+2560*j := by
    change 31244+2560*336+(1296*2560)*(a-1) = 31244+2560*(336+1296*(a-1))
    omega
  have hj : (j:ℤ) = 1296*(a:ℤ)-960 := by dsimp [j]; omega
  rw [he,exactNim,mainTag,hj,recognize_powers]

end GuyRules

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_are_the_nim_sequences_of_all_finite_octal_games_eventually_periodic.main) := by
  intro h
  have hp := h GuyRules.digits GuyRules.digitsFinite
  exact GuyPeriodic.aperiodic _ (1296*2560) (31244+2560*336) 810 (by decide)
    GuyRules.recognizeNim hp
