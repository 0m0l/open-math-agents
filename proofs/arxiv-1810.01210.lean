import OMAStatements.S_arxiv_1810_01210
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-1810.01210.R2.

/-!
Reduction of Grytczuk's (k+2)-conjecture on k-Thue sequences (arXiv:1810.01210).
Credit: @bigdegenenergy

H1 (special case, provable now): k = 1, i.e. Thue's classical theorem that there are
square-free ternary words of every length (e.g. via the Thue / Thue–Morse morphism).
H2 (open remainder): every k ≥ 2 (the cited paper settles 2 ≤ k ≤ 8; k ≥ 9 is open).
Combination: case split on k = 1 versus k ≥ 2.
-/

namespace OMA.R_arxiv_1810_01210_R2

/-- k = 1: arbitrarily long square-free words over three symbols (Thue). -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ x : ℕ → Fin 3, OMA.S_arxiv_1810_01210.IsKThue 1 n x

/-- Open remainder: k + 2 symbols suffice for k-Thue sequences whenever k ≥ 2. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, ∃ x : ℕ → Fin (k + 2), OMA.S_arxiv_1810_01210.IsKThue k n x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1810_01210.main := by
  intro h1 h2 k hk n
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by omega
    subst hk1
    exact h1 n
  · exact h2 k hge n

end OMA.R_arxiv_1810_01210_R2

-- Adapted from proofs/arxiv-1810.01210.R2.H1.lean.
namespace Child0

/-!
Step H1 of reduction R2 for arXiv:1810.01210: there are square-free ternary words of every length (Thue).
Credit: @bigdegenenergy

Proof: the Thue–Morse word `tm` (tm(2k) = tm k, tm(2k+1) = ¬ tm k) is overlap-free
(strong induction on the period: an even period halves, an odd period meets an
equal adjacent pair at an even index). The ternary word X n records the
pair (tm n, tm (n+1)), so equal pairs collapse to one symbol. A square in X yields
either an overlap in tm or three equal consecutive letters of tm.
-/

namespace OMA.ThueH1Aux

def tm : ℕ → Bool
  | 0 => false
  | n + 1 => xor ((n + 1) % 2 == 1) (tm ((n + 1) / 2))
decreasing_by omega

theorem tm_even (k : ℕ) : tm (2 * k) = tm k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, tm]
    have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    simp

theorem tm_odd (k : ℕ) : tm (2 * k + 1) = !tm k := by
  rw [tm]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]
  simp

theorem tm_pair (k : ℕ) : tm (2 * k + 1) ≠ tm (2 * k) := by
  rw [tm_odd, tm_even]; cases tm k <;> decide

theorem E_odd {a : ℕ} (h : tm a = tm (a + 1)) : a % 2 = 1 := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd h.symm (tm_pair k)
  · omega

theorem no3 (a : ℕ) (h1 : tm a = tm (a + 1)) (h2 : tm (a + 1) = tm (a + 2)) : False := by
  have := E_odd h1
  have := E_odd h2
  omega

theorem L5 (n : ℕ) : ∃ m, n ≤ m ∧ m ≤ n + 3 ∧ tm m = tm (m + 1) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, n ≤ 2 * k + 1 ∧ 2 * k + 1 ≤ n + 1 := ⟨n / 2, by omega, by omega⟩
  by_cases h1 : tm (2 * k + 1) = tm (2 * k + 1 + 1)
  · exact ⟨2 * k + 1, by omega, by omega, h1⟩
  by_cases h2 : tm (2 * k + 3) = tm (2 * k + 3 + 1)
  · exact ⟨2 * k + 3, by omega, by omega, h2⟩
  exfalso
  have e1 : tm (2 * k + 1 + 1) = tm (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tm_even]
  have e2 : tm (2 * k + 3) = !tm (k + 1) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, tm_odd]
  have e3 : tm (2 * k + 3 + 1) = tm (k + 2) := by
    rw [show 2 * k + 3 + 1 = 2 * (k + 2) by ring, tm_even]
  rw [tm_odd, e1] at h1
  rw [e2, e3] at h2
  apply no3 k
  · revert h1; cases tm k <;> cases tm (k + 1) <;> simp
  · revert h2; cases tm (k + 1) <;> cases tm (k + 2) <;> simp

theorem ovl (p : ℕ) : 1 ≤ p → ∀ i, ¬ ∀ j, j ≤ p → tm (i + j) = tm (i + j + p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp i H
  rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
  · have hq : 1 ≤ q := by omega
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · apply ih q (by omega) hq m
      intro j hj
      have := H (2 * j) (by omega)
      rw [show 2 * m + 2 * j = 2 * (m + j) by ring,
        show 2 * (m + j) + 2 * q = 2 * (m + j + q) by ring, tm_even, tm_even] at this
      exact this
    · apply ih q (by omega) hq m
      intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        have := H 0 (by omega)
        rw [show 2 * m + 1 + 0 = 2 * m + 1 by ring,
          show 2 * m + 1 + 2 * q = 2 * (m + q) + 1 by ring, tm_odd, tm_odd] at this
        simpa using this
      · have := H (2 * j - 1) (by omega)
        rw [show 2 * m + 1 + (2 * j - 1) = 2 * (m + j) by omega,
          show 2 * (m + j) + 2 * q = 2 * (m + j + q) by ring, tm_even, tm_even] at this
        exact this
  · have key : ∃ j, j < 2 * q + 1 ∧
        (tm (i + j) = tm (i + j + 1) ∨ tm (i + j + (2 * q + 1)) = tm (i + j + (2 * q + 1) + 1)) := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        have h := H 0 (by omega)
        refine ⟨0, by omega, Or.inl ?_⟩
        simpa using h
      · obtain ⟨m, hm1, hm2, hm⟩ := L5 i
        by_cases hmp : m < i + (2 * q + 1)
        · refine ⟨m - i, by omega, Or.inl ?_⟩
          rw [show i + (m - i) = m by omega]; exact hm
        · refine ⟨0, by omega, Or.inr ?_⟩
          rw [show i + 0 + (2 * q + 1) = m by omega]; exact hm
    obtain ⟨j, hj, hE⟩ := key
    have h1 := H j (by omega)
    have h2 := H (j + 1) (by omega)
    rw [show i + (j + 1) = i + j + 1 by ring,
      show i + j + 1 + (2 * q + 1) = i + j + (2 * q + 1) + 1 by ring] at h2
    have hA : tm (i + j) = tm (i + j + 1) := by
      rcases hE with h | h
      · exact h
      · rw [h1, h2]; exact h
    have hB : tm (i + j + (2 * q + 1)) = tm (i + j + (2 * q + 1) + 1) := by
      rw [← h1, ← h2]; exact hA
    have := E_odd hA
    have := E_odd hB
    omega

def X (n : ℕ) : Fin 3 := if tm n = tm (n + 1) then 1 else if tm n then 0 else 2

theorem step {a b : ℕ} (h : X a = X b) (e : tm a = tm b) : tm (a + 1) = tm (b + 1) := by
  revert h e; unfold X
  cases tm a <;> cases tm (a + 1) <;> cases tm b <;> cases tm (b + 1) <;> decide

theorem step2 {a b : ℕ} (h : X a = X b) (e : tm a ≠ tm b) :
    tm a = tm (a + 1) ∧ tm b = tm (b + 1) := by
  revert h e; unfold X
  cases tm a <;> cases tm (a + 1) <;> cases tm b <;> cases tm (b + 1) <;> decide

theorem sqf (i p : ℕ) (hp : 1 ≤ p) (H : ∀ j, j < p → X (i + j) = X (i + j + p)) : False := by
  by_cases h0 : tm i = tm (i + p)
  · apply ovl p hp i
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ihj =>
      have := step (H j (by omega)) (ihj (by omega))
      rw [show i + (j + 1) = i + j + 1 by ring, show i + j + 1 + p = i + j + p + 1 by ring]
      exact this
  · have H0 := H 0 (by omega)
    simp only [add_zero] at H0
    obtain ⟨hA, hB⟩ := step2 H0 h0
    rcases Nat.eq_or_lt_of_le hp with hp1 | hp2
    · subst hp1
      exact no3 i hA hB
    · have H1 := H 1 (by omega)
      have hne : tm (i + 1) ≠ tm (i + 1 + p) := by
        intro h
        apply h0
        rw [hA, h, show i + 1 + p = i + p + 1 by ring, ← hB]
      obtain ⟨hC, _⟩ := step2 H1 hne
      exact no3 i hA hC

end OMA.ThueH1Aux

theorem result : OMA.R_arxiv_1810_01210_R2.H1 := by
  unfold OMA.R_arxiv_1810_01210_R2.H1
  intro n
  refine ⟨OMA.ThueH1Aux.X, ?_⟩
  unfold OMA.S_arxiv_1810_01210.IsKThue
  intro d hd i _ t ht _ hall
  have hd1 : d = 1 := by
    rw [Finset.mem_Icc] at hd; omega
  subst hd1
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  apply OMA.ThueH1Aux.sqf i t ht1
  intro j hj
  have := hall j (Finset.mem_range.mpr hj)
  rw [mul_one, mul_one, ← add_assoc] at this
  exact this

end Child0

-- Adapted from proofs/arxiv-1810.01210.R2.H2.lean.
namespace Child1
-- StepRows construction from https://github.com/lefttosolve2/open-math-agents/pull/263558 by @asieke.

/-!
# Grytczuk’s conjecture for k-Thue sequences

The problem is Conjecture 1 of Lužar, Mockovčiaková, Ochem, Pinlou
and Soták, arXiv 1810.01210. The construction starts with the classical
ternary word of differences of consecutive Thue–Morse bits. A row of
width L interlaces a window of the smaller word of width L/2+1, its
missing letter and some fixed letters. Projection along moving columns
and the missing-letter columns rules out squares at all steps below L.

For L ≥ 3 put g = ⌊L/2⌋ and m = g+1. In row r the active letters are
the symbol missing from the child window [r,r+m), followed by the child
letters at r+g, …, r+1. All other symbols mark individual columns.
Only at L = 7 do we change the order, moving the last active column
to the right end. All indices in this proof are nonnegative.

Here is a guide to the argument.
* `restrict_step` uses columns and the missing-letter property to
  force divisibility of the displacement by L. A whole column then
  projects to a repetition in the child unless the step is large and
  coprime to L. Width seven has its own alignment lemma.
* `ternary_clean` and `two_clean` handle widths two and three,
  including the simultaneous repetition test for the ternary word
  and its companion at step two.
* For L ≥ 34, `second_alignment` forces the next divisibility.
  Small common factors are treated by `aligned_residual`. For the
  remaining steps, `RangeData.wide` uses centered residues to show
  that either two or three levels suffice to cover a full square.
  The finite divisor checks come from eliminating the width between
  two congruences. No upper bound on the width is imposed here.
  The induction step is `large_clean`.
* For widths 4 through 33, `verify_sound` justifies a certificate
  for each remaining step. It checks periodic marker locations and
  projections covering two intervals of offsets. This works for
  arbitrary starting positions and lengths. The kernel checks the
  finite tables in `checked`.
* `exists_layout` constructs the words by strong induction.
  Restriction to a finite prefix gives the stated result.
-/

/- Rows -/

namespace StepRows

def Block (x : ℕ → ℕ) (i d t : ℕ) : Prop :=
  ∀ j < t, x (i + j * d) = x (i + (j + t) * d)

def Clean (k : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i d t, 0 < d → d ≤ k → 0 < t → ¬ Block x i d t

def row (g L : ℕ) (a F : ℕ → ℕ) (z : ℕ) : ℕ :=
  if z % L = 0 then F (z / L)
  else if z % L ≤ g then a (z / L + (g + 1 - z % L))
  else z % L + 1

variable {g L i d t : ℕ} {a F : ℕ → ℕ}

lemma column {b q : ℕ} (hL : 0 < L) (hb : 0 < b)
    (he : b = L.gcd d) (hq : q * b = L) (hq2 : 2 ≤ q) (i : ℕ) :
    ∃ j < q, 0 < (i+j*d)%L ∧ (i+j*d)%L ≤ b := by
  have hbl : b ∣ L := he.symm ▸ Nat.gcd_dvd_left L d
  have hbd : b ∣ d := he.symm ▸ Nat.gcd_dvd_right L d
  have hq' : q = L / L.gcd d := by
    rw [← he, ← hq, Nat.mul_div_cancel _ hb]
  let u (j : ℕ) := (i+j*d)%L
  have hu (j : ℕ) : u j % b = i % b := by
    dsimp [u]
    rw [Nat.mod_mod_of_dvd _ hbl]
    obtain ⟨w,hw⟩ := hbd
    rw [hw, ← mul_assoc, mul_comm j b, mul_assoc, Nat.add_mul_mod_self_left]
  let f (j : Fin q) : Fin q :=
    ⟨u j / b, (Nat.div_lt_iff_lt_mul hb).2 (by rw [hq]; exact Nat.mod_lt _ hL)⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : u x / b = u y / b := congrArg Fin.val h
    have e' : u x = u y := by
      have hx := Nat.div_add_mod (u x) b
      have hy := Nat.div_add_mod (u y) b
      rw [e, hu] at hx
      rw [hu] at hy
      exact hx.symm.trans hy
    have hmod : i + x.val*d ≡ i + y.val*d [MOD L] := e'
    rw [mul_comm x.val, mul_comm y.val] at hmod
    apply Fin.ext
    exact ((hmod.add_left_cancel' i).cancel_left_div_gcd hL).eq_of_lt_of_lt
      (hq' ▸ x.isLt) (hq' ▸ y.isLt)
  let v : Fin q := ⟨if i % b = 0 then 1 else 0, by split <;> omega⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj v
  have heq : u j / b = (if i % b = 0 then 1 else 0) := congrArg Fin.val hj
  have expr := Nat.div_add_mod (u j) b
  rw [heq, hu] at expr
  refine ⟨j,j.isLt,?_⟩
  change 0 < u j ∧ u j ≤ b
  have hi := Nat.mod_lt i hb
  split at expr <;> simp only [mul_zero, mul_one] at expr <;> omega

lemma project {q r h j : ℕ} (hL : 0 < L)
    (he : q * d = L * r) (hj : j < q)
    (hc : 0 < (i+j*d)%L) (hg : (i+j*d)%L ≤ g)
    (hs : Block (row g L a F) i d (q*h)) :
    Block a ((i+j*d)/L + (g+1-(i+j*d)%L)) r h := by
  have step (v : ℕ) :
      row g L a F (i+(j+q*v)*d) =
      a ((i+j*d)/L + (g+1-(i+j*d)%L) + v*r) := by
    have ev : i+(j+q*v)*d = i+j*d + L*(v*r) := by
      calc
        _ = i+j*d + v*(q*d) := by ring
        _ = _ := by rw [he]; ring
    rw [ev]
    unfold row
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hL, if_neg hc.ne', if_pos hg]
    congr 1
    omega
  intro v hv
  have jv : j+q*v < q*h := by
    have hl := Nat.mul_le_mul_left q hv
    rw [Nat.mul_succ] at hl
    omega
  rw [← step, ← step, hs _ jv, Nat.mul_add, ← add_assoc]

lemma aligned (hL : 0 < L) (hLg : L ≤ 2*g+1)
    (ha : Clean g a) (hd : 0 < d) (hdL : d < L) (ht : 0 < t)
    (hs : Block (row g L a F) i d t) (hm : L ∣ t*d) :
    g < d ∧ L.Coprime d := by
  let b := L.gcd d
  let q := L / b
  let r := d / b
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hL
  have hq : q * b = L := Nat.div_mul_cancel (Nat.gcd_dvd_left L d)
  have hr : r * b = d := Nat.div_mul_cancel (Nat.gcd_dvd_right L d)
  have hr0 : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at hr
    exact hd.ne hr
  have hqr : r < q := (Nat.mul_lt_mul_right hb).1 (by omega)
  have hq2 : 2 ≤ q := by omega
  have hbg : b ≤ g := by
    have := Nat.mul_le_mul_right b hq2
    omega
  have hred : q ∣ t := by
    have hc : q.Coprime r := Nat.coprime_div_gcd_div_gcd hb
    apply hc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hb).1
    rw [mul_comm b q, hq, ← mul_assoc, mul_comm b r, hr, mul_comm d]
    exact hm
  obtain ⟨h,rfl⟩ := hred
  obtain ⟨j,hj,hc,hcol⟩ := column hL hb rfl hq hq2 i
  have eh : q*d = L*r := by
    calc
      _ = q*(r*b) := by rw [hr]
      _ = (q*b)*r := by ring
      _ = _ := by rw [hq]
  have pr := project hL eh hj hc (hcol.trans hbg) hs
  have hlarge : g < r := by
    by_contra! hh
    have hh0 : 0 < h := by
      by_contra! hh'
      have : h = 0 := by omega
      simp [this] at ht
    exact ha _ _ _ hr0 hh hh0 pr
  have hb1 : b = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_left r (show 2 ≤ b by omega)
    omega
  change g < d ∧ b = 1
  rw [hb1,mul_one] at hr
  exact ⟨by omega,hb1⟩

structure Data (g : ℕ) (a F : ℕ → ℕ) : Prop where
  bounded : ∀ u, a u < g+2
  spare : ∀ u, F u < g+2
  left : ∀ u v, v ≤ g → F u ≠ a (u+v)
  clean : Clean g a

lemma data_of_clean (ha : Clean g a) (hab : ∀ u, a u < g+2) :
    ∃ F, Data g a F := by
  have ex (u : ℕ) : ∃ y, y < g+2 ∧ ∀ v ≤ g, y ≠ a (u+v) := by
    let s := (Finset.range (g+1)).image fun v => a (u+v)
    have hl : s.card < (Finset.range (g+2)).card := by
      rw [Finset.card_range]
      exact (Finset.card_image_le.trans_eq (Finset.card_range _)).trans_lt (by omega)
    obtain ⟨y, hy, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    refine ⟨y, Finset.mem_range.mp hy, fun v hv he => hn ?_⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_range.mpr (by omega),he.symm⟩
  choose F hF using ex
  exact ⟨F,hab,fun u => (hF u).1,fun u => (hF u).2,ha⟩

lemma Data.apart (D : Data g a F) {x y : ℕ}
    (hxy : x < y) (hgap : y ≤ x + g) : a x ≠ a y := by
  intro h
  apply D.clean x (y-x) 1 (by omega) (by omega) (by omega)
  intro j hj
  have : j = 0 := by omega
  simpa [this,Nat.add_sub_of_le hxy.le] using h

lemma Data.bounded_row (D : Data g a F) (hg : g < L) (z : ℕ) :
    row g L a F z < L+1 := by
  have := Nat.mod_lt z (show 0 < L by omega)
  unfold row
  split
  · exact (D.spare _).trans_le (by omega)
  split
  · exact (D.bounded _).trans_le (by omega)
  omega

lemma Data.active (D : Data g a F) {x y : ℕ}
    (h : row g L a F x = row g L a F y) (hne : x%L ≠ y%L) :
    x%L ≤ g ∧ y%L ≤ g := by
  have bx := D.spare (x/L)
  have by' := D.spare (y/L)
  have cx := D.bounded (x/L + (g+1-x%L))
  have cy := D.bounded (y/L + (g+1-y%L))
  unfold row at h
  split_ifs at h <;> omega

lemma live (D : Data g a F) (hs : Block (row g L a F) i d t)
    (hm : ¬ L ∣ t*d) (j : ℕ) (hj : j < 2*t) :
    (i+j*d)%L ≤ g := by
  have pair (v : ℕ) (hv : v < t) :
      (i+v*d)%L ≤ g ∧ (i+(v+t)*d)%L ≤ g := by
    apply D.active (hs v hv)
    intro h
    rw [Nat.add_mul, ← add_assoc] at h
    have e : (i+v*d)+0 ≡ (i+v*d)+t*d [MOD L] := by rw [Nat.add_zero]; exact h
    have e' : t*d ≡ 0 [MOD L] := (e.add_left_cancel' _).symm
    apply hm
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using e')
  by_cases h : j < t
  · exact (pair j h).1
  have hh := (pair (j-t) (by omega)).2
  rwa [Nat.sub_add_cancel (by omega : t ≤ j)] at hh

lemma same_row (D : Data g a F) {x y : ℕ}
    (h : row g L a F x = row g L a F y)
    (hs : x/L = y/L) (hc : x%L < y%L) : False := by
  obtain ⟨hx,hy⟩ := D.active h hc.ne
  unfold row at h
  rw [hs,if_neg (by omega : y%L ≠ 0), if_pos hy] at h
  by_cases hz : x%L = 0
  · rw [if_pos hz] at h
    exact D.left _ _ (by omega) h
  rw [if_neg hz, if_pos hx] at h
  exact D.apart (x := y/L+(g+1-y%L)) (y := y/L+(g+1-x%L))
    (by omega) (by omega) h.symm

lemma nowrap (D : Data g a F) (hL : g+d < L)
    (hd : 0 < d) (ht : 0 < t)
    (hs : Block (row g L a F) i d t) (hm : ¬ L ∣ t*d) : False := by
  have seq (j : ℕ) (hj : j ≤ t) :
      (i+j*d)%L = i%L+j*d ∧ (i+j*d)/L = i/L := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hx,hy⟩ := ih (by omega)
      have hc := live D hs hm j (by omega)
      have ha := Nat.mod_add_div (i+j*d) L
      have hb : i+(j+1)*d = (i+j*d)%L + d + L*(i/L) := by
        rw [hy] at ha
        rw [Nat.succ_mul]; omega
      have hl : (i+j*d)%L + d < L := by omega
      rw [hb,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt hl,Nat.succ_mul]
      constructor <;> omega
  obtain ⟨hc,hq⟩ := seq t le_rfl
  have he := hs 0 ht
  simp only [zero_mul,add_zero,zero_add] at he
  have hp := Nat.mul_pos ht hd
  exact same_row D he hq.symm (by omega)

lemma downstep (hL : d < L) (hgd : g < d)
    {z : ℕ} (hz : (z+d)%L ≤ g) :
    z%L = (z+d)%L + (L-d) ∧ (z+d)/L = z/L+1 := by
  have ha := Nat.mod_add_div z L
  have h0 : 0 < L := by omega
  have hc := Nat.mod_lt z h0
  have hw : L ≤ z%L + d := by
    by_contra! h
    have he : z+d = z%L+d+L*(z/L) := by omega
    rw [he,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h] at hz
    omega
  have he : z+d = z%L+d-L + L*(z/L+1) := by rw [Nat.mul_succ]; omega
  have hl : z%L+d-L < L := by omega
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h0,Nat.mod_eq_of_lt hl,
    Nat.div_eq_of_lt hl]
  constructor <;> omega

lemma wrap (D : Data g a F) (hdL : d < L) (hgd : g < d) (ht : 0 < t)
    (hs : Block (row g L a F) i d t) (hm : ¬ L ∣ t*d) : False := by
  have seq (j : ℕ) (hj : j < 2*t) :
      i%L = (i+j*d)%L + j*(L-d) ∧ (i+j*d)/L = i/L+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hx,hy⟩ := ih (by omega)
      have hb := live D hs hm (j+1) hj
      rw [Nat.succ_mul,← add_assoc] at hb
      obtain ⟨hc,hq⟩ := downstep hdL hgd hb
      rw [Nat.succ_mul, ← add_assoc, Nat.succ_mul]
      constructor <;> omega
  let u := t-1
  have hut : u+1 = t := by dsimp [u]; omega
  obtain ⟨hcx,hqx⟩ := seq u (by omega)
  obtain ⟨hcy,hqy⟩ := seq (u+t) (by omega)
  rw [Nat.add_mul u t (L-d)] at hcy
  have hstep : u ≤ u*(L-d) := by
    simpa using Nat.mul_le_mul_left u (by omega : 1 ≤ L-d)
  have hstep' := Nat.mul_pos ht (show 0 < L-d by omega)
  have h0 := live D hs hm 0 (by omega)
  simp only [zero_mul,add_zero] at h0
  let x := i+u*d
  let y := i+(u+t)*d
  have hxy : row g L a F x = row g L a F y := hs u (by omega)
  have hx : 0 < x%L := by dsimp [x]; omega
  have hxl : x%L ≤ g := by dsimp [x]; omega
  have hyl : y%L ≤ g := by dsimp [y]; omega
  unfold row at hxy
  rw [if_neg hx.ne', if_pos hxl] at hxy
  by_cases hy : y%L = 0
  · rw [if_pos hy] at hxy
    have low : y/L ≤ x/L + (g+1-x%L) := by dsimp [x,y]; omega
    have high : x/L + (g+1-x%L) ≤ y/L + g := by dsimp [x,y]; omega
    have hne := D.left (y/L) (x/L+(g+1-x%L)-y/L) (by omega)
    rw [Nat.add_sub_of_le low] at hne
    exact hne hxy.symm
  rw [if_neg hy,if_pos hyl] at hxy
  apply D.apart (x := x/L+(g+1-x%L)) (y := y/L+(g+1-y%L)) _ _ hxy
  · dsimp [x,y]; omega
  · dsimp [y] at hy; dsimp [x,y]; omega

end StepRows

/- Mid -/

namespace StepRows

variable {g L i d t : ℕ} {a F : ℕ → ℕ}

def Marked (g : ℕ) (a F : ℕ → ℕ) : Prop :=
  ∀ r, ∃ v ≤ g, ∀ s, a (r+v) ≠ F s

lemma mark_from_fixed {b : ℕ} {A B : ℕ → ℕ} (hb : b + 2 ≤ g)
    (he : a = row b (g+1) A B) (D : Data g a F) : Marked g a F := by
  have mark (r : ℕ) : ∃ v < g, b < (r+v)%(g+1) := by
    have hu := Nat.mod_lt r (Nat.succ_pos g)
    by_cases h : b < r%(g+1)
    · exact ⟨0, by omega, by simpa⟩
    let v := b+1-r%(g+1)
    have c : r%(g+1)+v = b+1 := by dsimp [v]; omega
    have h1 := Nat.mod_add_div r (g+1)
    have h2 : r+v = b+1+(g+1)*(r/(g+1)) := by omega
    refine ⟨v,by omega,?_⟩
    rw [h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : b+1 < g+1)]
    omega
  intro r
  obtain ⟨v,hv,hm⟩ := mark r
  refine ⟨v,hv.le,fun s => ?_⟩
  let w := ((r+v)%(g+1) + (g+1) - s%(g+1))%(g+1)
  have hw : w ≤ g := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have c : (s+w)%(g+1) = (r+v)%(g+1) := by
    let z := (r+v)%(g+1) + (g+1) - s%(g+1)
    have hs : s % (g+1) < g+1 := Nat.mod_lt s (by omega)
    have e : s%(g+1) + z = (r+v)%(g+1) + (g+1) := by dsimp [z]; omega
    rw [Nat.add_mod]
    change (s%(g+1) + (z%(g+1))%(g+1))%(g+1) = _
    rw [Nat.mod_mod, Nat.add_mod_mod, e, Nat.add_mod_right, Nat.mod_mod]
  have cs : a (s+w) = a (r+v) := by
    rw [he]
    unfold row
    rw [c,if_neg (by omega : (r+v)%(g+1) ≠ 0),if_neg (by omega : ¬ (r+v)%(g+1) ≤ b)]
    simp [show (r+v)%(g+1) ≠ 0 by omega,show ¬ (r+v)%(g+1) ≤ b by omega]
  rw [← cs]
  exact (D.left s w hw).symm

lemma mid (D : Data g a F) (M : Marked g a F) (hg : 0 < g) (ht : 0 < t)
    (hs : Block (row g (2*g) a F) i g t) (hm : ¬ 2*g ∣ t*g) : False := by
  let L := 2*g
  let r := i/L
  let c := i%L
  have hL : 0 < L := by dsimp [L]; omega
  have ic : i = c+L*r := (Nat.mod_add_div _ _).symm
  have hc : c ≤ g := by simpa [L,c] using live D hs hm 0 (by omega)
  have casesC : c = 0 ∨ c = g := by
    by_contra! h
    have h1 := live D hs hm 1 (by omega)
    rw [one_mul] at h1
    change (i+g)%L ≤ g at h1
    have he : i+g = c+g+L*r := by omega
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by dsimp [L]; omega : c+g < L)] at h1
    omega
  have heven (v : ℕ) :
      row g L a F (i+2*v*g) = if c = 0 then F (r+v) else a (r+v+1) := by
    have he : i+2*v*g = c+L*(r+v) := by
      rw [ic, Nat.mul_add]
      dsimp [L]; ring
    unfold row
    rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt (show c < L by dsimp [L]; omega),
      Nat.mod_eq_of_lt (show c < L by dsimp [L]; omega),zero_add,if_pos hc]
    rcases casesC with hz|hz
    · simp [hz]
    simp [hz]
  have hodd (v : ℕ) :
      row g L a F (i+(2*v+1)*g) = if c = 0 then a (r+v+1) else F (r+v+1) := by
    rcases casesC with hz|hz
    · have he : i+(2*v+1)*g = g+L*(r+v) := by
        rw [ic,hz]; dsimp [L]; ring
      unfold row
      rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL,
        Nat.div_eq_of_lt (show g < L by dsimp [L]; omega),
        Nat.mod_eq_of_lt (show g < L by dsimp [L]; omega)]
      simp [hz,hg.ne']
    · have he : i+(2*v+1)*g = L*(r+v+1) := by
        rw [ic,hz]; dsimp [L]; ring
      unfold row
      rw [he,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hL]
      simp [hz,hg.ne']
  let u := t/2
  have tu : t = 2*u+1 := by
    by_contra h
    have he : t = 2*u := by dsimp [u] at *; omega
    exact hm ⟨u, by rw [he]; ring⟩
  have evenEq (v : ℕ) (hv : v ≤ u) :
      (if c = 0 then F (r+v) else a (r+v+1)) =
      (if c = 0 then a (r+(v+u)+1) else F (r+(v+u)+1)) := by
    rw [← heven,← hodd]
    have he : 2*(v+u)+1 = 2*v+t := by omega
    rw [he]
    exact hs _ (by omega)
  have oddEq (v : ℕ) (hv : v < u) :
      (if c = 0 then a (r+v+1) else F (r+v+1)) =
      (if c = 0 then F (r+(v+u+1)) else a (r+(v+u+1)+1)) := by
    rw [← hodd,← heven]
    have he : 2*(v+u+1) = 2*v+1+t := by omega
    rw [he]
    exact hs _ (by omega)
  by_cases hl : g ≤ u
  · obtain ⟨v,hv,hv'⟩ := M (r+1)
    by_cases hz : c = 0
    · by_cases hvu : v < u
      · apply hv' (r+(v+u+1))
        simpa [hz,show r+1+v = r+v+1 by omega] using oddEq v hvu
      apply hv' r
      simpa [hz,show r+1+v = r+u+1 by omega] using (evenEq 0 (by omega)).symm
    apply hv' (r+(v+u)+1)
    simpa [hz,show r+1+v = r+v+1 by omega] using evenEq v (by omega)
  by_cases hz : c = 0
  · apply D.left r (u+1) (by omega)
    simpa [hz,Nat.add_assoc] using evenEq 0 (by omega)
  by_cases hu : u = 0
  · apply D.left (r+1) 0 (by omega)
    simpa [hu,hz] using (evenEq 0 (by omega)).symm
  apply D.left (r+1) (u+1) (by omega)
  have ho := oddEq 0 (by omega)
  rw [if_neg hz,if_neg hz] at ho
  convert ho using 2
  omega

end StepRows

/- Scope -/

namespace StepRows

variable {g L i d t : ℕ} {a F : ℕ → ℕ}

/-- Every repetition in the constructed row word is aligned and must have
a step larger than half the row width and coprime to it. -/
theorem restrict_step (D : Data g a F)
    (hw : 2*g ≤ L) (hw' : L ≤ 2*g+1) (M : L = 2*g → Marked g a F)
    (hd : 0 < d) (hdL : d < L) (ht : 0 < t)
    (hs : Block (row g L a F) i d t) :
    g < d ∧ L.Coprime d ∧ L ∣ t := by
  have hm : L ∣ t*d := by
    by_contra hn
    by_cases h : g+d < L
    · exact nowrap D h hd ht hs hn
    by_cases h' : g < d
    · exact wrap D hdL h' ht hs hn
    have he : L = 2*g := by omega
    have he' : d = g := by omega
    have hm' := M he
    subst L d
    exact mid D hm' hd ht hs hn
  obtain ⟨hle,hco⟩ := aligned (by omega) hw' D.clean hd hdL ht hs hm
  exact ⟨hle,hco,hco.dvd_of_dvd_mul_right hm⟩

end StepRows

/- Base -/

namespace StepRows

def bit (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 0 then bit (n/2) else 1 - bit (n/2)
termination_by n
decreasing_by all_goals omega

lemma bit_bound (n : ℕ) : bit n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bit]
    split
    · omega
    split
    · exact ih _ (by omega)
    omega

lemma bit_even (n : ℕ) : bit (2*n) = bit n := by
  by_cases hz : n = 0
  · simp [hz]
  rw [bit,if_neg (by omega : 2*n ≠ 0),if_pos (by omega : (2*n)%2 = 0),
    show 2*n/2 = n by omega]

lemma bit_odd (n : ℕ) : bit (2*n+1) = 1 - bit n := by
  rw [bit,if_neg (by omega : 2*n+1 ≠ 0),if_neg (by omega : (2*n+1)%2 ≠ 0),
    show (2*n+1)/2 = n by omega]

lemma bit_pair {n : ℕ} (hn : n%2 = 0) : bit n + bit (n+1) = 1 := by
  obtain ⟨k,hk⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  rw [hk,bit_even,bit_odd]
  have := bit_bound k
  omega

lemma no_overlap (p i : ℕ) (hp : 0 < p) :
    ¬ ∀ j ≤ p, bit (i+j) = bit (i+j+p) := by
  induction p using Nat.strong_induction_on generalizing i with
  | h p ih =>
    intro rep
    by_cases hev : p%2 = 0
    · obtain ⟨q,rfl⟩ : 2 ∣ p := Nat.dvd_of_mod_eq_zero hev
      apply ih q (by omega) (i/2) (by omega)
      intro j hj
      have h := rep (2*j) (by omega)
      by_cases hai : i%2 = 0
      · rw [show i+2*j = 2*(i/2+j) by omega,show 2*(i/2+j)+2*q = 2*(i/2+j+q) by omega,
          bit_even,bit_even] at h
        exact h
      rw [show i+2*j = 2*(i/2+j)+1 by omega,
        show 2*(i/2+j)+1+2*q = 2*(i/2+j+q)+1 by omega,bit_odd,bit_odd] at h
      have := bit_bound (i/2+j)
      have := bit_bound (i/2+j+q)
      omega
    have alt (j : ℕ) (hj : j < p) : bit (i+j)+bit (i+j+1) = 1 := by
      by_cases he : (i+j)%2 = 0
      · exact bit_pair he
      rw [rep _ hj.le, Nat.add_assoc i j 1, rep (j+1) hj,
        show i+(j+1)+p = i+j+p+1 by omega]
      exact bit_pair (by omega)
    have ev (q : ℕ) (hq : 2*q ≤ p) : bit (i+2*q) = bit i := by
      induction q with
      | zero => simp
      | succ q iq =>
        have ha := alt (2*q) (by omega)
        have hb := alt (2*q+1) (by omega)
        rw [show i+(2*q+1) = i+2*q+1 by omega,
            show i+2*q+1+1 = i+2*(q+1) by omega] at hb
        have hh := iq (by omega)
        omega
    have q0 := ev (p/2) (by omega)
    have q1 := alt (2*(p/2)) (by omega)
    rw [show i+2*(p/2)+1 = i+p by omega] at q1
    have h0 := rep 0 (by omega)
    simp only [Nat.add_zero] at h0
    omega

def ternary (n : ℕ) := 1 + bit (n+1) - bit n

lemma ternary_bound (n : ℕ) : ternary n < 3 := by
  unfold ternary
  have := bit_bound (n+1)
  omega

lemma bit_transport {i p t : ℕ}
    (he : ∀ j < t, ternary (i+j) = ternary (i+j+p))
    (j : ℕ) (hj : j ≤ t) :
    bit (i+j) + bit (i+p) = bit (i+j+p) + bit i := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    have h := he j hj
    have h' := ih (by omega)
    unfold ternary at h
    rw [show i+j.succ = i+j+1 by omega,show i+j+1+p = i+j+p+1 by omega]
    have := bit_bound (i+j)
    have := bit_bound (i+j+p)
    omega

theorem ternary_clean : Clean 1 ternary := by
  intro i d t hd hd1 ht hb
  have : d = 1 := by omega
  subst d
  have he (j : ℕ) (hj : j < t) : ternary (i+j) = ternary (i+j+t) := by
    simpa [Nat.add_assoc] using hb j hj
  have ht' := bit_transport he t le_rfl
  have := bit_bound (i+t+t)
  have := bit_bound i
  have heq : bit i = bit (i+t) := by omega
  apply no_overlap t i ht
  intro j hj
  have := bit_transport he j hj
  omega

end StepRows

/- Companion -/
namespace StepRows

variable {F : ℕ → ℕ} {i t : ℕ}

lemma complement_sum (D : Data 1 ternary F) (i : ℕ) :
    ternary i + ternary (i+1) + F i = 3 := by
  have h0 := D.left i 0 (by omega)
  rw [add_zero] at h0
  have h1 := D.left i 1 (by omega)
  have h2 := D.apart (x := i) (y := i+1) (by omega) (by omega)
  have h3 := D.spare i
  have h4 := D.bounded i
  have h5 := D.bounded (i+1)
  omega

lemma companion_pair (D : Data 1 ternary F) (hf : Block F i 2 t)
    (j : ℕ) (hj : j < t) :
    ternary (i+2*j) + ternary (i+2*j+1) =
    ternary (i+2*j+2*t) + ternary (i+2*j+2*t+1) := by
  have h := hf j hj
  rw [mul_comm j, Nat.add_mul, mul_comm j, mul_comm t, ← add_assoc] at h
  have := complement_sum D (i+2*j)
  have := complement_sum D (i+2*j+2*t)
  omega

lemma double_eq (hs : Block ternary i 2 t) (j : ℕ) (hj : j < t) :
    ternary (i+2*j) = ternary (i+2*j+2*t) := by
  have h := hs j hj
  rw [mul_comm j, Nat.add_mul, mul_comm j, mul_comm t, ← add_assoc] at h
  exact h

lemma no_right_companion (D : Data 1 ternary F) (ht : 0 < t)
    (hs : Block ternary i 2 t) (hf : Block F i 2 t) : False := by
  apply ternary_clean i 1 (2*t) (by omega) le_rfl (by omega)
  intro j hj
  rw [mul_one,mul_one,← add_assoc]
  have h0 := double_eq hs (j/2) (by omega)
  have h1 := companion_pair D hf (j/2) (by omega)
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
  · convert h0 using 2 <;> omega
  have : ternary (i+2*(j/2)+1) = ternary (i+2*(j/2)+2*t+1) := by omega
  convert this using 2 <;> omega

lemma left_partial (D : Data 1 ternary F)
    (hs : Block ternary (i+2) 2 t) (hf : Block F i 2 t)
    (j : ℕ) (hj : j < 2*t-1) :
    ternary (i+2+j) = ternary (i+2+j+2*t) := by
  have h0 := double_eq hs (j/2) (by omega)
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
  · convert h0 using 2 <;> omega
  have h1 := companion_pair D hf (j/2+1) (by omega)
  rw [show i+2*(j/2+1) = i+2+2*(j/2) by omega] at h1
  have : ternary (i+2+2*(j/2)+1) = ternary (i+2+2*(j/2)+2*t+1) := by omega
  convert this using 2 <;> omega

lemma bits_of_three {x p t : ℕ} (ht : 2 ≤ t)
    (he : ∀ j < t, ternary (x+j) = ternary (x+j+p)) :
    bit x = bit (x+p) := by
  have hi := bit_bound x
  have hj := bit_bound (x+p)
  have ha := bit_transport he 1 (by omega)
  have hb := bit_transport he 2 (by omega)
  have := bit_bound (x+1)
  have := bit_bound (x+1+p)
  have := bit_bound (x+2)
  have := bit_bound (x+2+p)
  by_cases h : x%2 = 0
  · have := bit_pair h
    omega
  have h' := bit_pair (by omega : (x+1)%2 = 0)
  rw [show x+1+1 = x+2 by omega] at h'
  omega

lemma no_left_companion (D : Data 1 ternary F) (ht : 0 < t)
    (hs : Block ternary (i+2) 2 t) (hf : Block F i 2 t) : False := by
  have hsum := companion_pair D hf 0 ht
  simp only [mul_zero,add_zero] at hsum
  by_cases h : t = 1
  · subst t
    have hx := D.apart (x := i) (y := i+1) (by omega) (by omega)
    have hy := D.apart (x := i+2) (y := i+2+1) (by omega) (by omega)
    have hz := D.apart (x := i+1) (y := i+2) (by omega) (by omega)
    have := ternary_bound i
    have := ternary_bound (i+1)
    have := ternary_bound (i+2)
    have := ternary_bound (i+2+1)
    norm_num at hsum
    apply ternary_clean i 1 2 (by omega) le_rfl (by omega)
    intro j hj
    interval_cases j <;> norm_num <;> rw [show i+2+1 = i+3 by omega] at * <;> omega
  have htrans := left_partial D hs hf
  have hx := bits_of_three (by omega : 2 ≤ 2*t-1) htrans
  have hi : bit i = bit (i+2*t) := by
    unfold ternary at hsum
    rw [show i+1+1 = i+2 by omega,show i+2*t+1+1 = i+2+2*t by omega] at hsum
    have := bit_bound i
    have := bit_bound (i+1)
    have := bit_bound (i+2*t)
    have := bit_bound (i+2*t+1)
    omega
  have hi1 : bit (i+1) = bit (i+1+2*t) := by
    by_cases h0 : i%2 = 0
    · have := bit_pair h0
      have h2 := bit_pair (by omega : (i+2*t)%2 = 0)
      rw [show i+2*t+1 = i+1+2*t by omega] at h2
      omega
    have h1 := bit_pair (by omega : (i+1)%2 = 0)
    have h2 := bit_pair (by omega : (i+1+2*t)%2 = 0)
    rw [show i+1+1 = i+2 by omega] at h1
    rw [show i+1+2*t+1 = i+2+2*t by omega] at h2
    omega
  apply no_overlap (2*t) (i+1) (by omega)
  intro j hj
  by_cases h0 : j = 0
  · simpa [h0] using hi1
  have htr := bit_transport htrans (j-1) (by omega)
  rw [show i+2+(j-1) = i+1+j by omega] at htr
  omega

end StepRows

/- Small -/

namespace StepRows

variable {L g d i : ℕ} {a F : ℕ → ℕ}

lemma project_spare {q r h j : ℕ} (hL : 0 < L)
    (he : q * d = L * r) (hj : j < q)
    (hc : (i+j*d)%L = 0)
    (hs : Block (row g L a F) i d (q*h)) :
    Block F ((i+j*d)/L) r h := by
  have step (v : ℕ) :
      row g L a F (i+(j+q*v)*d) = F ((i+j*d)/L + v*r) := by
    have ev : i+(j+q*v)*d = i+j*d + L*(v*r) := by
      calc
        _ = i+j*d + v*(q*d) := by ring
        _ = _ := by rw [he]; ring
    rw [ev]
    unfold row
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hL, if_pos hc]
  intro v hv
  have jv : j+q*v < q*h := by
    have hl := Nat.mul_le_mul_left q hv
    rw [Nat.mul_succ] at hl
    omega
  rw [← step, ← step, hs _ jv, Nat.mul_add, ← add_assoc]

lemma two_clean (D : Data 1 ternary F) : Clean 2 (row 1 3 ternary F) := by
  intro i d t hd hdl ht hs
  obtain ⟨hh,_,ht'⟩ := restrict_step D (by decide) (by decide)
    (by intro h; omega) hd (by omega) ht hs
  have he : d = 2 := by omega
  subst d
  obtain ⟨v,rfl⟩ := ht'
  have hv : 0 < v := by omega
  have aux (j : ℕ) (hj : j < 3) (hc : (i+j*2)%3 = 0) :
      Block F ((i+j*2)/3) 2 v :=
    project_spare (by omega) rfl hj hc hs
  have mainCol (j : ℕ) (hj : j < 3) (hc : (i+j*2)%3 = 1) :
      Block ternary ((i+j*2)/3+1) 2 v := by
    have h := project (r := 2) (j := j) (by omega) rfl hj
      (by omega : 0 < (i+j*2)%3) (by omega) hs
    rw [hc] at h
    exact h
  have hmod : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  rcases hmod with h|h|h
  · apply no_left_companion (i := (i+0*2)/3) D hv _ (aux 0 (by omega) (by omega))
    convert mainCol 2 (by omega) (by omega) using 1
    omega
  · apply no_right_companion D hv (mainCol 0 (by omega) (by omega))
    convert aux 1 (by omega) (by omega) using 1
    omega
  · apply no_right_companion D hv (mainCol 1 (by omega) (by omega))
    convert aux 2 (by omega) (by omega) using 1
    omega

end StepRows

/- Next -/

namespace StepRows

variable {g L d i t : ℕ} {a F : ℕ → ℕ}

def nextOffset (g c : ℕ) : ℕ :=
  if c = 0 then 0 else g+2 - min c (g+1)

def nextSpare (g L : ℕ) (a : ℕ → ℕ) (z : ℕ) : ℕ :=
  a (z/L + nextOffset g (z%L))

lemma Data.next_left (D : Data g a F) (hL : 0 < L)
    (z v : ℕ) (hv : v < L) :
    nextSpare g L a z ≠ row g L a F (z+v) := by
  unfold nextSpare row
  have h0 := Nat.mod_lt z hL
  have h1 := Nat.mod_add_div z L
  have hb := D.bounded (z/L + nextOffset g (z%L))
  by_cases hn : z%L+v < L
  · have he : z+v = z%L+v+L*(z/L) := by omega
    rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL,
      Nat.mod_eq_of_lt hn,Nat.div_eq_of_lt hn,zero_add]
    split
    · rename_i h
      rw [show z%L = 0 by omega]
      simp only [nextOffset,if_true,add_zero]
      simpa using (D.left (z/L) 0 (by omega)).symm
    split
    · by_cases hz : z%L = 0
      · apply D.apart
        · simp only [nextOffset,hz,if_true]; omega
        · simp only [nextOffset,hz,if_true]; omega
      apply Ne.symm
      apply D.apart <;> simp only [nextOffset,if_neg hz] <;> omega
    omega
  have hz : z%L ≠ 0 := by omega
  have he : z+v = z%L+v-L + L*(z/L+1) := by rw [Nat.mul_succ]; omega
  have hc : z%L+v-L < L := by omega
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL,
    Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,zero_add]
  split
  · have hoff : 1 ≤ nextOffset g (z%L) ∧ nextOffset g (z%L) ≤ g+1 := by
      simp only [nextOffset,if_neg hz]; omega
    have hne := D.left (z/L+1) (nextOffset g (z%L)-1) (by omega)
    rw [show z/L+1+(nextOffset g (z%L)-1) = z/L+nextOffset g (z%L) by omega] at hne
    exact hne.symm
  split
  · apply D.apart <;> simp only [nextOffset,if_neg hz] <;> omega
  omega

lemma Data.next (D : Data g a F) (hw : g < L)
    (h : Clean (L-1) (row g L a F)) :
    Data (L-1) (row g L a F) (nextSpare g L a) where
  clean := h
  bounded z := (D.bounded_row hw z).trans_le (by omega)
  spare z := (D.bounded _).trans_le (by omega)
  left z v hv := D.next_left (by omega) z v (by omega)

lemma next_project {q r h : ℕ} (hL : 0 < L)
    (he : q * d = L * r) (hq : 0 < q)
    (hs : Block (nextSpare g L a) i d (q*h)) :
    Block a (i/L + nextOffset g (i%L)) r h := by
  have step (v : ℕ) :
      nextSpare g L a (i+q*v*d) = a (i/L + nextOffset g (i%L) + v*r) := by
    have ev : i+q*v*d = i + L*(v*r) := by
      calc
        _ = i + v*(q*d) := by ring
        _ = _ := by rw [he]; ring
    unfold nextSpare
    rw [ev,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL]
    congr 1
    omega
  intro v hv
  rw [← step,← step,hs (q*v) (Nat.mul_lt_mul_of_pos_left hv hq),Nat.mul_add]

lemma next_large (ha : Clean g a) (hL : 0 < L)
    (hd : 0 < d) (ht : 0 < t) (hdv : L ∣ t*d)
    (hs : Block (nextSpare g L a) i d t) :
    g < d / L.gcd d := by
  let b := L.gcd d
  let q := L/b
  let r := d/b
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hL
  have hq : q*b = L := Nat.div_mul_cancel (Nat.gcd_dvd_left L d)
  have hr : r*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_right L d)
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hL (Nat.gcd_dvd_left _ _)) hb
  have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hb
  have hred : q ∣ t := by
    have hc : q.Coprime r := Nat.coprime_div_gcd_div_gcd hb
    apply hc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hb).1
    rw [mul_comm b q,hq,← mul_assoc,mul_comm b r,hr,mul_comm d]
    exact hdv
  obtain ⟨h,rfl⟩ := hred
  have he : q*d = L*r := by
    calc
      _ = q*(r*b) := by rw [hr]
      _ = (q*b)*r := by ring
      _ = _ := by rw [hq]
  have hh : 0 < h := Nat.pos_of_mul_pos_left ht
  change g < r
  by_contra! hr'
  exact ha _ _ _ hr0 hr' hh (next_project hL he hq0 hs)

end StepRows

/- Interval -/

namespace StepRows

variable {x a : ℕ → ℕ} {i d t N T f S : ℕ}

lemma Block.sample (h : Block x i d t) {z : ℕ} (hl : i ≤ z) (hr : z < i+t*d)
    (hm : i ≡ z [MOD d]) : x z = x (z+t*d) := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hl).mp hm
  rw [mul_comm] at hj
  have hpos : z = i+j*d := by omega
  have hjt : j < t := by
    by_contra! hf
    have := Nat.mul_le_mul_right d hf
    omega
  rw [hpos,h _ hjt, Nat.add_mul,← add_assoc]

lemma sample_shift (h : Block x i d t) {z : ℕ}
    (hl : i+S ≤ z) (hr : z < i+S+t*d)
    (hm : i+S ≡ z [MOD d]) : x (z-S) = x (z+t*d-S) := by
  have he : S+i ≡ S+(z-S) [MOD d] := by
    rw [add_comm S i, Nat.add_sub_of_le (by omega : S ≤ z)]
    exact hm
  have hh := h.sample (by omega : i ≤ z-S) (by omega) (he.add_left_cancel' S)
  rwa [show z-S+t*d = z+t*d-S by omega] at hh

/-- At this offset every sampled position is a copy of a position in the
smaller word. The translation S lets all indices remain natural numbers. -/
def CopyAt (x a : ℕ → ℕ) (N S e : ℕ) : Prop :=
  ∀ y, S ≤ N*y+e → x (N*y+e-S) = a y

def Hit (x a : ℕ → ℕ) (N S d i y e : ℕ) : Prop :=
  CopyAt x a N S e ∧ i+S ≡ N*y+e [MOD d]

lemma Hit.aligned {y e : ℕ} (hc : Hit x a N S d i y e)
    (hs : Block x i d t) (he : t*d = N*T)
    (hl : i+S ≤ N*y+e) (hr : N*y+e < i+S+N*T) : a y = a (y+T) := by
  have h := sample_shift hs hl (by rw [he]; exact hr) hc.2
  rw [he,show N*y+e+N*T = N*(y+T)+e by ring] at h
  rw [hc.1 y (by omega),hc.1 (y+T) (by rw [Nat.mul_add]; omega)] at h
  exact h

lemma interval_start (a b n : ℕ) (hn : 0 < n) (hb : b ≤ a) :
    ∃ z, a ≤ n*z+b ∧ n*z+b < a+n := by
  let v := a+n-1-b
  have h1 := Nat.div_add_mod v n
  have h2 := Nat.mod_lt v hn
  exact ⟨v/n,by dsimp [v] at *; omega,by dsimp [v] at *; omega⟩

lemma offset_in_class (start b : ℕ) (hf : 0 < f) :
    ∃ w < f, start+w ≡ b [MOD f] := by
  let z := b%f+f-start%f
  refine ⟨z%f,Nat.mod_lt _ hf,?_⟩
  have he : start%f+z = b%f+f := by
    have := Nat.mod_lt start hf
    dsimp [z]; omega
  change (start+z%f)%f = b%f
  rw [Nat.add_mod_mod,← Nat.mod_add_mod,he,Nat.add_mod_right,Nat.mod_mod]

/-- Two separated ranges of column offsets that hit one prescribed class
yield a whole square at the smaller scale, including both boundary rows. -/
theorem interval_test (hs : Block x i d t) (he : t*d = N*T)
    (hN : 0 < N) (ht : 0 < T) (hf : 0 < f) (hfT : f ∣ T)
    {lo cut hi b k : ℕ} (hcut : cut ≤ i+S) (hspan : hi ≤ lo+N*T)
    (hcov : ∀ y, y ≡ b [MOD f] →
      (∃ e, lo ≤ e ∧ e ≤ cut ∧ Hit x a N S d i y e) ∧
      (∃ e, cut ≤ e ∧ e ≤ hi ∧ Hit x a N S d i y e))
    (ha : Clean k a) (hk : f ≤ k) : False := by
  obtain ⟨start,h0,h1⟩ := interval_start (i+S) cut N hN hcut
  have whole (y : ℕ) (hs' : start ≤ y) (he' : y < start+T)
      (hc : y ≡ b [MOD f]) : a y = a (y+T) := by
    obtain ⟨⟨e,he1,he2,hleft⟩,⟨e',he3,he4,hright⟩⟩ := hcov y hc
    by_cases hb : N*y+hi < i+S+N*T
    · have hle := Nat.mul_le_mul_left N hs'
      exact hright.aligned hs he (by omega) (by omega)
    have hlt := Nat.mul_le_mul_left N he'
    rw [Nat.mul_add,Nat.mul_succ] at hlt
    exact hleft.aligned hs he (by omega) (by omega)
  obtain ⟨w,hw,hw'⟩ := offset_in_class start b hf
  obtain ⟨h,rfl⟩ := hfT
  have hp : 0 < h := Nat.pos_of_mul_pos_left ht
  apply ha (start+w) f h hf hk hp
  intro j hj
  have hlt := Nat.mul_le_mul_right f hj
  rw [Nat.succ_mul, mul_comm h] at hlt
  have hc : start+w+j*f ≡ b [MOD f] := by
    change (start+w+j*f)%f = b%f
    rw [Nat.add_mul_mod_self_right]
    exact hw'
  rw [Nat.add_mul,← add_assoc,mul_comm h f]
  exact whole _ (by omega) (by omega) hc

end StepRows

/- Linear -/

namespace StepRows

variable {x a F : ℕ → ℕ} {i d t g L N T f S : ℕ}

lemma linear_window {A B m : ℕ} (hd : 0 < d)
    (hab : A ≡ B [MOD d.gcd m]) (u : ℕ) :
    ∃ c, u < c ∧ c ≤ u+d/d.gcd m ∧ A+m*c ≡ B [MOD d] := by
  let b := d.gcd m
  let q := d/b
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hd
  have hq : q*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
  have hb1 : b ∣ d := Nat.gcd_dvd_left d m
  have hb2 : b ∣ m := Nat.gcd_dvd_right d m
  let R (j : ℕ) := (A+m*(u+1+j))%d
  have rem (j : ℕ) : R j % b = B%d%b := by
    dsimp [R]
    rw [Nat.mod_mod_of_dvd _ hb1,Nat.mod_mod_of_dvd _ hb1]
    obtain ⟨w,hw⟩ := hb2
    rw [hw,mul_assoc,Nat.add_mul_mod_self_left]
    exact hab
  let π (j : Fin q) : Fin q :=
    ⟨R j / b, (Nat.div_lt_iff_lt_mul hb).2 (by rw [hq]; exact Nat.mod_lt _ hd)⟩
  have inj : Function.Injective π := by
    intro x y h
    have e : R x / b = R y / b := congrArg Fin.val h
    have hv : A+m*(u+1+x.val) ≡ A+m*(u+1+y.val) [MOD d] := by
      change R x = R y
      have hx := Nat.div_add_mod (R x) b
      have hy := Nat.div_add_mod (R y) b
      rw [e,rem] at hx
      rw [rem] at hy
      exact hx.symm.trans hy
    have hc := ((hv.add_left_cancel' A).cancel_left_div_gcd hd).add_left_cancel' (u+1)
    apply Fin.ext
    exact hc.eq_of_lt_of_lt x.isLt y.isLt
  let target : Fin q :=
    ⟨B%d/b, (Nat.div_lt_iff_lt_mul hb).2 (by rw [hq]; exact Nat.mod_lt _ hd)⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj target
  refine ⟨u+1+j.val,by omega,?_,?_⟩
  · change u+1+j.val ≤ u+q
    omega
  have ej : R j / b = B%d/b := congrArg Fin.val hj
  have hx := Nat.div_add_mod (R j) b
  rw [ej,rem] at hx
  change R j = B%d
  exact hx.symm.trans (Nat.div_add_mod _ _)

lemma moving_copy (hL : g < L) {c : ℕ} (hc : 0 < c) (hg : c ≤ g) :
    CopyAt (row g L a F) a L (L*(g+1)) ((L+1)*c) := by
  intro y hy
  have hk : g+1 ≤ y+c := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left L (show y+c ≤ g by omega)
    rw [Nat.mul_add] at hh
    rw [Nat.mul_succ, Nat.succ_mul] at hy
    omega
  have eq : L*y+(L+1)*c-L*(g+1) = c+L*(y+c-(g+1)) := by
    rw [Nat.mul_sub,Nat.mul_add L y c,Nat.succ_mul]
    have := Nat.mul_le_mul_left L hk
    rw [Nat.mul_add L y c] at this
    omega
  have hlt : c < L := by omega
  unfold row
  rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
    Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt,if_neg hc.ne',if_pos hg]
  congr 1
  omega

lemma class_for_row (hf : 0 < f) (hfd : f ∣ L+1) (z : ℕ) :
    ∃ b, ∀ y, y ≡ b [MOD f] → L*y ≡ z [MOD f] := by
  have hc : f.gcd L = 1 := by
    have hd := Nat.gcd_dvd_right f L
    have he := dvd_trans (Nat.gcd_dvd_left f L) hfd
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr he)
  have he : 0 ≡ z [MOD f.gcd L] := by rw [hc]; exact Nat.modEq_one
  obtain ⟨b,_,_,hb⟩ := linear_window hf he 0
  rw [zero_add] at hb
  exact ⟨b, fun _ hy => (hy.mul_left L).trans hb⟩

/-- A large common divisor automatically yields enough moving columns
to lift an entire smaller square, even at the two ends of the interval. -/
lemma large_common (ha : Clean g a) (hw : g < L) (hw' : L ≤ 2*g+1)
    (hd : 0 < d) (hdL : d < L) (hgd : g+1 < d) (ht : 0 < t)
    (hs : Block (row g L a F) i d t) (hdv : L ∣ t)
    (hf : 4 ≤ d.gcd (L+1)) : False := by
  let b := d.gcd (L+1)
  let q := d/b
  have hbd : b ∣ d := Nat.gcd_dvd_left d _
  have hbl : b ∣ L+1 := Nat.gcd_dvd_right _ _
  have hb : 4 ≤ b := hf
  have hq : q*b = d := Nat.div_mul_cancel hbd
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hbd) (by omega)
  have hq2 : 2*q ≤ g := by
    have hh := Nat.mul_le_mul_left q hb
    omega
  have hbg : b ≤ g := by
    by_contra! hl
    have hqe : q = 1 := by
      by_contra hne
      have hh := Nat.mul_le_mul_right b (by omega : 2 ≤ q)
      omega
    rw [hqe,one_mul] at hq
    obtain ⟨w,hw⟩ := hbl
    rcases w with _|_|w
    · simp at hw
    · simp at hw; omega
    · have := Nat.mul_le_mul_left b (show 2 ≤ w+1+1 by omega)
      omega
  obtain ⟨h,rfl⟩ := hdv
  have hh : 0 < h := Nat.pos_of_mul_pos_left ht
  have hT : g+1 ≤ h*d := by
    have := Nat.mul_le_mul_right d hh
    omega
  have hcap : (L+1)*g ≤ L*(g+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]; omega
  have hcut : (L+1)*q ≤ L*(g+1) :=
    (Nat.mul_le_mul_left (L+1) (by omega : q ≤ g)).trans hcap
  obtain ⟨b0,hb0⟩ := class_for_row (by omega : 0 < b)
    hbl (i+L*(g+1))
  apply interval_test (N := L) (T := h*d) (S := L*(g+1)) (f := b)
    (lo := 0) (cut := (L+1)*q) (hi := (L+1)*g) (b := b0)
    hs (by ring) (by omega) (by omega) (by omega) (dvd_mul_of_dvd_right hbd h)
    (by omega) (by rw [zero_add]; exact hcap.trans (Nat.mul_le_mul_left _ hT)) _ ha hbg
  intro y hy
  have cover (v : ℕ) (hv : v ≤ q) :
      ∃ c, v < c ∧ c ≤ v+q ∧
        Hit (row g L a F) a L (L*(g+1)) d i y ((L+1)*c) := by
    obtain ⟨c,h1,h2,h3⟩ := linear_window hd (hb0 y hy) v
    change c ≤ v+q at h2
    exact ⟨c,h1,h2,moving_copy hw (by omega) (by omega),h3.symm⟩
  obtain ⟨j,hj,hj',hjt⟩ := cover 0 (by omega)
  obtain ⟨k,hk,hk',hkt⟩ := cover q le_rfl
  exact ⟨⟨_,Nat.zero_le _,Nat.mul_le_mul_left (L+1) (by omega : j ≤ q),hjt⟩,
    ⟨_,Nat.mul_le_mul_left (L+1) hk.le,Nat.mul_le_mul_left (L+1) (by omega : k ≤ g),hkt⟩⟩

end StepRows

/- Double -/

namespace StepRows

variable {x a b F G : ℕ → ℕ} {i d t g L m s N T : ℕ}

lemma CopyAt.comp {M e f S R : ℕ} (hx : CopyAt x a N S e)
    (hy : CopyAt a b M R f) (hN : 0 < N) (he : e ≤ S) :
    CopyAt x b (N*M) (S+N*R) (e+N*f) := by
  intro y h
  have hl : R ≤ M*y+f := by
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [Nat.mul_add,← mul_assoc]
    omega
  have heq : N*(M*y+f-R)+e - S = N*M*y+(e+N*f)-(S+N*R) := by
    rw [Nat.mul_sub,Nat.mul_add,← mul_assoc]
    have hh := Nat.mul_le_mul_left N hl
    rw [Nat.mul_add,← mul_assoc] at hh
    omega
  rw [← heq,hx,hy _ hl]
  rw [Nat.mul_sub,Nat.mul_add,← mul_assoc]
  omega

lemma coprime_previous {a q : ℕ} (h : q ∣ a+1) : q.Coprime a := by
  have hd := Nat.gcd_dvd_right q a
  have he := dvd_trans (Nat.gcd_dvd_left q a) h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr he)

lemma cap {c : ℕ} (hw : g < L) (hc : c ≤ g) : (L+1)*c ≤ L*(g+1) := by
  have hh := Nat.mul_le_mul_left (L+1) hc
  rw [Nat.succ_mul L g] at hh
  rw [Nat.mul_succ L g]
  omega

/-- Two successive column choices suffice when gcd(d,L+1) is 2 or 3
and the displacement is aligned at both levels. -/
theorem double_common
    (hw : g < L) (hw' : L ≤ 2*g+1) (hm : m = g+1) (hsm : s < m)
    (hb : Clean s b) (hd : 0 < d) (hdL : d < L)
    (he : t*d = L*m*T) (hT : s+1 ≤ T)
    (hs : Block (row g L (row s m b G) F) i d t)
    (hf : 2 ≤ d.gcd (L+1)) (hfg : 2*d.gcd (L+1) ≤ s) : False := by
  let ell := d.gcd (L+1)
  let χ := ell.gcd (L*(m+1))
  let S := L*(g+1)+L*(m*(s+1))
  let cut := L*(g+1)+L*((m+1)*ell)
  let hi := L*(g+1)+L*((m+1)*s)
  let lo := L*(m+1)
  have hl : 2 ≤ ell := hf
  have hls : 2*ell ≤ s := hfg
  have h0 : 0 < ell := by omega
  have hp : 0 < χ := Nat.gcd_pos_of_pos_left _ h0
  have hcl : χ ∣ ell := Nat.gcd_dvd_left _ _
  have hch : χ ≤ ell := Nat.le_of_dvd h0 hcl
  have hcd : χ ∣ d := dvd_trans hcl (Nat.gcd_dvd_left _ _)
  have hcf : χ ∣ L+1 := dvd_trans hcl (Nat.gcd_dvd_right _ _)
  have hcm : χ ∣ m+1 :=
    (coprime_previous hcf).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have hcT : χ ∣ T := by
    have hh := dvd_mul_of_dvd_right hcd t
    rw [he,mul_assoc] at hh
    exact (coprime_previous hcm).dvd_of_dvd_mul_left
      ((coprime_previous hcf).dvd_of_dvd_mul_left hh)
  have hcut : cut ≤ i+S := by
    have := Nat.mul_le_mul_left L (cap hsm (show ell ≤ s by omega))
    dsimp [cut,S]; omega
  have hspan : hi ≤ lo+L*m*T := by
    have hh := Nat.mul_le_mul_left (L*m) hT
    have hk : hi ≤ lo+L*m*(s+1) := by
      have HA := Nat.mul_le_mul_left L (show s ≤ m by omega)
      dsimp [hi,lo]
      rw [← hm]
      nlinarith
    omega
  have hq : d/ell ≤ g := by
    have hq' : d/ell*ell = d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have := Nat.mul_le_mul_left (d/ell) hl
    omega
  obtain ⟨b₁,hb₁⟩ := class_for_row hp hcf (i+S)
  obtain ⟨b₂,hb₂⟩ := class_for_row hp hcm b₁
  apply interval_test (N := L*m) (T := T) (S := S) (f := χ)
    (lo := lo) (cut := cut) (hi := hi) (b := b₂) hs he
    (by have : 0 < m := by omega
        have : 0 < L := by omega
        positivity)
    (by omega) hp hcT hcut hspan _ hb (by omega)
  intro y hy
  have hb' : L*m*y ≡ i+S [MOD χ] := by
    rw [mul_assoc]; exact hb₁ _ (hb₂ y hy)
  have cover (v : ℕ) (hv : v ≤ ell) :
      ∃ p c, v < p ∧ p ≤ v+ell ∧ c ≤ g ∧
      Hit (row g L (row s m b G) F) b (L*m) S d i y ((L+1)*c+L*((m+1)*p)) := by
    obtain ⟨p,hp1,hp2,hp3⟩ := linear_window h0 hb' v
    have hlim : p ≤ v+ell := hp2.trans (Nat.add_le_add_left (Nat.div_le_self _ _) _)
    have hps : p ≤ s := by omega
    obtain ⟨c,hc1,hc2,hc3⟩ := linear_window hd hp3 0
    have hcg : c ≤ g := hc2.trans (by simpa using hq)
    refine ⟨p,c,hp1,hlim,hcg,?_,?_⟩
    · exact (moving_copy hw hc1 hcg).comp (moving_copy hsm (by omega) hps)
        (by omega) (cap hw hcg)
    · rw [show L*m*y+((L+1)*c+L*((m+1)*p)) = L*m*y+L*(m+1)*p+(L+1)*c by ring]
      exact hc3.symm
  obtain ⟨p,c,hp1,hp2,hc,hpc⟩ := cover 0 (by omega)
  obtain ⟨p',c',hp1',hp2',hc',hpc'⟩ := cover ell le_rfl
  constructor
  · refine ⟨_,?_,?_,hpc⟩
    · have hh := Nat.mul_le_mul_left (L*(m+1)) hp1
      simp only [Nat.succ_eq_add_one,zero_add,mul_one,mul_assoc] at hh
      dsimp [lo]; omega
    have := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (m+1) (show p ≤ ell by omega))
    have := cap hw hc
    dsimp [cut]; omega
  refine ⟨_,?_,?_,hpc'⟩
  · have hh := Nat.mul_le_mul_left (L*(m+1)) hp1'
    rw [Nat.mul_succ,mul_assoc L (m+1) ell,mul_assoc L (m+1) p'] at hh
    have hm' := Nat.mul_le_mul_left L (show g+1 ≤ m+1 by omega)
    dsimp [cut]; omega
  have := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (m+1) (show p' ≤ s by omega))
  have := cap hw hc'
  dsimp [hi]; omega

end StepRows

/- Residual -/

namespace StepRows

/-- The first two aligned levels force both a coprime step and a coprime
successor of the outer width. Here s is the number of moving columns in
the inner word. -/
theorem aligned_residual {s m L i d h : ℕ} {a F : ℕ → ℕ}
    (D : Data s a F) (hs : 6 ≤ s) (hsm : s < m)
    (hm : 2*s ≤ m) (hm' : m ≤ 2*s+1)
    (hL : 2*(m-1) ≤ L) (hL' : L ≤ 2*(m-1)+1)
    (hd : 0 < d) (hdl : d < L) (hh : 0 < h)
    (ha : Clean (m-1) (row s m a F))
    (hb : Block (row (m-1) L (row s m a F) (nextSpare s m a)) i d (L*h))
    (hv : m ∣ h*d) :
    m < d ∧ L.Coprime d ∧ d.Coprime (L+1) ∧ s < d / m.gcd d := by
  have DN := D.next hsm ha
  have hmarker : Marked (m-1) (row s m a F) (nextSpare s m a) := by
    apply mark_from_fixed (b := s) (A := a) (B := F) (by omega) _ DN
    rw [Nat.sub_add_cancel (by omega)]
  have hl0 : 0 < L := by omega
  obtain ⟨hgd,hco,-⟩ := restrict_step DN hL hL' (fun _ => hmarker)
    hd hdl (Nat.mul_pos hl0 hh) hb
  have hzero : i ≡ 0 [MOD L.gcd d] := by
    change L.gcd d = 1 at hco
    rw [hco]; exact Nat.modEq_one
  obtain ⟨c,hc1,hc2,hc3⟩ := linear_window hl0 hzero 0
  have hf : (i+c*d)%L = 0 := by
    rw [mul_comm c d]
    change (i+d*c)%L = 0%L at hc3
    simpa using hc3
  have hc : c ≤ L := hc2.trans (by simpa using Nat.div_le_self L (L.gcd d))
  have phase : ∃ j < L, (i+j*d)%L = 0 := by
    by_cases he : c < L
    · exact ⟨c,he,hf⟩
    have : c = L := by omega
    rw [this,Nat.add_mul_mod_self_left] at hf
    exact ⟨0,hl0,by simpa using hf⟩
  obtain ⟨j,hj,hj0⟩ := phase
  have proj := project_spare (r := d) hl0 rfl hj hj0 hb
  have hr := next_large D.clean (by omega) hd hh hv proj
  have hmd : m < d := by
    by_contra! hl
    have eq : d = m := by omega
    rw [eq,Nat.gcd_self,Nat.div_self (by omega)] at hr
    omega
  refine ⟨hmd,hco,?_,hr⟩
  by_contra hbad
  have hgf : 2 ≤ d.gcd (L+1) := by
    change d.gcd (L+1) ≠ 1 at hbad
    have := Nat.gcd_pos_of_pos_left (L+1) hd
    omega
  have hg : m-1 < L := by omega
  have hm1 : m-1+1 = m := by omega
  by_cases hbig : 4 ≤ d.gcd (L+1)
  · exact large_common ha hg hL' hd hdl (by omega) (Nat.mul_pos hl0 hh) hb
      (dvd_mul_right L h) hbig
  obtain ⟨v,hv⟩ := hv
  have hv' : s+1 ≤ v := by
    let b := m.gcd d
    let q := m/b
    let r := d/b
    have hb0 : 0 < b := Nat.gcd_pos_of_pos_left _ (by omega)
    have heq : q*b = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have her : r*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hcop : q.Coprime r := Nat.coprime_div_gcd_div_gcd hb0
    have hmul : q*v = h*r := by
      apply Nat.eq_of_mul_eq_mul_right hb0
      calc
        _ = q*b*v := by ring
        _ = h*(r*b) := by rw [heq,her,hv]
        _ = _ := by ring
    have hdv : r ∣ v :=
      hcop.symm.dvd_of_dvd_mul_left (show r ∣ q*v by rw [hmul]; exact dvd_mul_left _ _)
    have hp : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ Nat.mul_pos hh hd : 0 < m*v)
    exact le_trans hr (Nat.le_of_dvd hp hdv)
  apply double_common hg hL' hm1.symm hsm D.clean hd hdl _ hv' hb hgf (by omega)
  rw [mul_assoc,hv,mul_assoc]

end StepRows

/- Diameter -/

namespace StepRows

private lemma centered_eq {a b d D : ℤ} (hd : 2*D < d)
    (ha : -D ≤ a) (ha' : a ≤ D) (hb : 2*|b| ≤ d) (h : a ≡ b [ZMOD d]) :
    a = b := by
  have hv := abs_le.mp (show |b| ≤ d/2 by omega)
  rcases lt_trichotomy a b with hl | he | hg
  · have := Int.le_of_dvd (show 0 < b-a by omega) h.dvd
    omega
  · exact he
  have := Int.le_of_dvd (show 0 < a-b by omega) h.symm.dvd
  omega

private lemma integer_run {a x D d B : ℤ} {M : ℕ}
    (hd : 2*D < d) (hx : 2*|x| ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ D) (hm : a ≡ B [ZMOD d])
    (cover : ∀ j : ℕ, j ≤ M → ∃ u : ℤ, 0 ≤ u ∧ u ≤ D ∧ u ≡ B+j*x [ZMOD d]) :
    0 ≤ a+M*x ∧ a+M*x ≤ D := by
  induction M with
  | zero => simpa using And.intro ha ha'
  | succ m ih =>
    obtain ⟨hl,hr⟩ := ih (fun j hj => cover j (by omega))
    obtain ⟨u,hu,hu',hum⟩ := cover (m+1) le_rfl
    have eq : u - (a+m*x) = x := by
      apply centered_eq hd (by omega) (by omega) hx
      have sub := hum.sub (hm.add (Int.ModEq.refl (m*x)))
      rw [show B+((m+1 : ℕ) : ℤ)*x-(B+m*x) = x by push_cast; ring] at sub
      exact sub
    push_cast
    rw [add_mul,one_mul,← add_assoc]
    omega

/-- If a rectangle of residues lies in an interval of diameter strictly
less than half the modulus, the two centered increments lift consistently. -/
theorem rectangle {x y B D d : ℤ} {M N : ℕ}
    (hd : 2*D < d) (hx : 2*|x| ≤ d) (hy : 2*|y| ≤ d)
    (cover : ∀ j k : ℕ, j ≤ M → k ≤ N →
      ∃ u : ℤ, 0 ≤ u ∧ u ≤ D ∧ u ≡ B+j*x+k*y [ZMOD d]) :
    |x| *M+|y| *N ≤ D := by
  obtain ⟨a,ha,ha',hm⟩ := cover 0 0 (by omega) (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero] at hm
  have vx : 0 ≤ a+M*x ∧ a+M*x ≤ D := by
    apply integer_run hd hx ha ha' hm
    intro j hj
    simpa using cover j 0 hj (by omega)
  have vy : 0 ≤ a+N*y ∧ a+N*y ≤ D := by
    apply integer_run hd hy ha ha' hm
    intro j hj
    simpa using cover 0 j (by omega) hj
  have vz : 0 ≤ a+M*x+N*y ∧ a+M*x+N*y ≤ D := by
    apply integer_run hd hy vx.1 vx.2 (hm.add (Int.ModEq.refl (M*x)))
    intro k hk
    exact cover M k le_rfl hk
  rcases le_total 0 x with h1|h1 <;> rcases le_total 0 y with h2|h2
  · rw [abs_of_nonneg h1,abs_of_nonneg h2]; linarith
  · rw [abs_of_nonneg h1,abs_of_nonpos h2]; linarith
  · rw [abs_of_nonpos h1,abs_of_nonneg h2]; linarith
  · rw [abs_of_nonpos h1,abs_of_nonpos h2]; linarith

/-- A missing moving column restricts the translated residues to a short interval. -/
lemma missing_interval {B d g : ℤ} (hd : 0 < d)
    (h : ∀ c : ℤ, 1 ≤ c → c ≤ g → ¬ B ≡ c [ZMOD d]) :
    ∃ u : ℤ, 0 ≤ u ∧ u ≤ d-g-1 ∧ u ≡ -B [ZMOD d] := by
  have h1 := Int.emod_nonneg (-B) hd.ne'
  have h2 := Int.emod_lt_of_pos (-B) hd
  refine ⟨(-B)%d,h1,?_,by simp [Int.ModEq]⟩
  by_contra! hc
  apply h (d-(-B)%d) (by omega) (by omega)
  have hx : -B ≡ (-B)%d [ZMOD d] := by simp [Int.ModEq]
  have hy : d ≡ 0 [ZMOD d] := by simp [Int.ModEq]
  simpa using (hy.symm.sub hx)

end StepRows

/- Resultant -/
namespace StepRows

/-- The first elimination needs no modular division. -/
theorem eliminate_two {L d m δ y w : ℤ} (hL : L = 2*m-δ)
    (hy : L*(m+1) ≡ y*(L+1) [ZMOD d]) (hw : L*m ≡ w*(L+1) [ZMOD d]) :
    let q := y-w
    d ∣ 2*(1-q)*y-q*((δ+2)*(1-q)+q) := by
  let q := y-w
  have hc : d ∣ q*(L+1)-L := by
    rw [show q*(L+1)-L = (y*(L+1)-L*(m+1))-(w*(L+1)-L*m) by dsimp [q]; ring]
    exact dvd_sub hy.dvd hw.dvd
  let k := 2*(1-q)*(m+1-y)+q
  change d ∣ 2*(1-q)*y-q*((δ+2)*(1-q)+q)
  rw [show 2*(1-q)*y-q*((δ+2)*(1-q)+q) =
      2*(1-q)^2*(y*(L+1)-L*(m+1))-k*(q*(L+1)-L) by dsimp [k]; rw [hL]; ring]
  exact dvd_sub (dvd_mul_of_dvd_right hy.dvd (2*(1-q)^2)) (dvd_mul_of_dvd_right hc k)

end StepRows

/- Slopes -/

namespace StepRows

variable {a F : ℕ → ℕ} {s m d i t ρ : ℕ}

/-- At an unaligned stride m+ρ the active columns increase while the row
number increases by one. When ρ > 1, every possible start has column zero. -/
lemma rising_start (D : Data s a F) (hρ : 1 < ρ) (hm : s+ρ < m)
    (hd : d = m+ρ) (ht : 0 < t)
    (hs : Block (row s m a F) i d t) (hn : ¬ m ∣ t*d) :
    i%m = 0 := by
  have seq (j : ℕ) (hj : j < 2*t) :
      (i+j*d)%m = i%m+j*ρ ∧ (i+j*d)/m = i/m+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hl := live D hs hn j (by omega)
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hsmall : (i+j*d)%m+ρ < m := by omega
      have eq : i+(j+1)*d = (i+j*d)%m+ρ + m*((i+j*d)/m+1) := by
        rw [Nat.succ_mul,Nat.mul_succ]
        have := Nat.mod_add_div (i+j*d) m
        omega
      rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.mod_eq_of_lt hsmall,Nat.div_eq_of_lt hsmall,Nat.succ_mul]
      constructor <;> omega
  by_contra h
  obtain ⟨hc,hq⟩ := seq t (by omega)
  have hj := live D hs hn t (by omega)
  have h0 : i%m ≤ s := by simpa using live D hs hn 0 (by omega)
  have hh := hs 0 ht
  simp only [zero_mul,add_zero,zero_add] at hh
  unfold row at hh
  rw [if_neg h,if_pos h0,if_neg (by omega : (i+t*d)%m ≠ 0),if_pos hj] at hh
  have hlt := Nat.mul_lt_mul_of_pos_left hρ ht
  rw [Nat.mul_one] at hlt
  exact D.apart (x := (i+t*d)/m+(s+1-(i+t*d)%m)) (y := i/m+(s+1-i%m))
    (by omega) (by omega) hh.symm

/-- At stride 2m−ρ the row number increases by two. Any unaligned square
must start in one of the top two active columns. -/
lemma falling_start (D : Data s a F) (hρ : 2 ≤ ρ) (hm : s+ρ < m)
    (hd : d+ρ = 2*m) (ht : 0 < t)
    (hs : Block (row s m a F) i d t) (hn : ¬ m ∣ t*d) :
    s ≤ i%m+1 ∧ i%m ≤ s := by
  have seq (j : ℕ) (hj : j < 2*t) :
      i%m = (i+j*d)%m+j*ρ ∧ (i+j*d)/m = i/m+2*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hl := live D hs hn (j+1) hj
      have h0 := Nat.mod_add_div (i+j*d) m
      have h1 := Nat.mod_lt (i+j*d) (by omega : 0 < m)
      have h2 : ρ ≤ (i+j*d)%m := by
        by_contra! h
        have eq : i+(j+1)*d = (i+j*d)%m+m-ρ+m*((i+j*d)/m+1) := by
          rw [Nat.succ_mul,Nat.mul_succ]; omega
        rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hl
        omega
      have eq : i+(j+1)*d = (i+j*d)%m-ρ+m*((i+j*d)/m+2) := by
        rw [Nat.succ_mul, Nat.mul_add m]; omega
      have hsmall : (i+j*d)%m-ρ < m := by omega
      rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.mod_eq_of_lt hsmall,Nat.div_eq_of_lt hsmall,Nat.succ_mul]
      constructor <;> omega
  have h0 : i%m ≤ s := by simpa using live D hs hn 0 (by omega)
  refine ⟨?_,h0⟩
  obtain ⟨hc,hq⟩ := seq t (by omega)
  have hj := live D hs hn t (by omega)
  have hpos := Nat.mul_pos ht (show 0 < ρ by omega)
  have hh := hs 0 ht
  simp only [zero_mul,add_zero,zero_add] at hh
  unfold row at hh
  rw [if_neg (by omega : i%m ≠ 0),if_pos h0] at hh
  have hbig : s < t*ρ+2*t := by
    by_contra! hsmall
    by_cases hz : (i+t*d)%m = 0
    · rw [if_pos hz] at hh
      let v := i/m+(s+1-i%m)-(i+t*d)/m
      have hv : v ≤ s := by dsimp [v]; omega
      have hne := D.left ((i+t*d)/m) v hv
      rw [show (i+t*d)/m+v = i/m+(s+1-i%m) by dsimp [v]; omega] at hne
      exact hne hh.symm
    rw [if_neg hz,if_pos hj] at hh
    exact D.apart (x := i/m+(s+1-i%m)) (y := (i+t*d)/m+(s+1-(i+t*d)%m))
      (by omega) (by omega) hh
  have hx := (seq (t+(t-1)) (by omega)).1
  rw [Nat.add_mul t (t-1) ρ] at hx
  have hu := Nat.mul_le_mul_left (t-1) hρ
  omega

end StepRows

/- Narrow -/

namespace StepRows

private lemma mod_short {X Y M : ℤ} (h : X ≡ Y [ZMOD M])
    (h₀ : Y-M < X) (h₁ : X < Y+M) : X = Y := by
  rcases lt_trichotomy X Y with hl|he|hg
  · have := Int.le_of_dvd (show 0 < Y-X by omega) h.dvd
    omega
  · exact he
  have := Int.le_of_dvd (show 0 < X-Y by omega) h.symm.dvd
  omega

private lemma jump_ordered {X Y d m a b k : ℤ}
    (h : X ≡ Y [ZMOD d]) (hx : -d < X) (hy : Y < d)
    (hm : m+k < d) (hm' : d+k < 2*m) (hc : -k ≤ b-a) (hc' : b-a ≤ k)
    (hx' : X ≡ a [ZMOD m]) (hy' : Y ≡ b [ZMOD m]) : Y ≤ X := by
  by_contra! hh
  have hl := Int.le_of_dvd (show 0 < Y-X by omega) h.dvd
  have hmod : Y-X ≡ d [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    exact dvd_sub (dvd_refl _) h.dvd
  have he := mod_short hmod (by omega) (by omega)
  have h1 := hy'.sub hx'
  rw [he] at h1
  have h2 : d ≡ b-a+m [ZMOD m] := by
    exact h1.trans (by simp [Int.ModEq])
  have h3 := mod_short h2 (by omega) (by omega)
  omega

private lemma jump_equal {X Y d m a b k : ℤ}
    (h : X ≡ Y [ZMOD d]) (hx : -d < X ∧ X < d) (hy : -d < Y ∧ Y < d)
    (hm : m+k < d) (hm' : d+k < 2*m) (hc : -k ≤ b-a) (hc' : b-a ≤ k)
    (hx' : X ≡ a [ZMOD m]) (hy' : Y ≡ b [ZMOD m]) : X = Y := by
  exact le_antisymm
    (jump_ordered h.symm hy.1 hx.2 hm hm' (by omega) (by omega) hy' hx')
    (jump_ordered h hx.1 hy.2 hm hm' hc hc' hx' hy')

/-- Four consecutive moving columns suffice to rule out a narrow set of
starting residues. The signed row increments X, Y, Z all solve the same
linear congruence modulo d. For a constant start set take k = 0, for two
adjacent columns take k = 2. -/
theorem narrow_increments {X Y Z d m a b c k : ℤ}
    (hm0 : 12 ≤ m) (hk : 0 ≤ k) (hm : m+k < d) (hm' : d+k < 2*m)
    (hxy : X ≡ Y [ZMOD d]) (hyz : Y ≡ Z [ZMOD d])
    (hx : -d < X ∧ X < d) (hy : -d < Y ∧ Y < d) (hz : -d < Z ∧ Z < d)
    (hr : -d ≤ X+Y+Z ∧ X+Y+Z ≤ d)
    (ha : X ≡ a [ZMOD m]) (hb : Y ≡ b [ZMOD m]) (hc : Z ≡ c [ZMOD m])
    (ha' : 0 ≤ a ∧ a ≤ 2) (hab : -k ≤ b-a ∧ b-a ≤ k)
    (hbc : -k ≤ c-b ∧ c-b ≤ k) (hs : 2 ≤ a+b+c ∧ a+b+c ≤ 4) :
    X = 1 := by
  have h1 := jump_equal hxy hx hy hm hm' hab.1 hab.2 ha hb
  have h2 := jump_equal hyz hy hz hm hm' hbc.1 hbc.2 hb hc
  have h3 := mod_short ha (by omega) (by omega)
  have h4 := mod_short ((ha.add hb).add hc) (by omega) (by omega)
  omega

/-- The exceptional decreasing step d = 2m−2 has L = d+1. -/
lemma exceptional_fall {X d m a : ℤ} (h : 6 ≤ m) (hd : d = 2*m-2)
    (hx : -d < X ∧ X < d) (ha : 0 ≤ a ∧ a ≤ 2)
    (hc : X ≡ a [ZMOD m]) (hdx : X ≡ -1 [ZMOD d]) : False := by
  by_cases h1 : X < d-1
  · have h2 := mod_short hdx (by omega) (by omega)
    have := mod_short hc (by omega) (by omega)
    omega
  have h2 : X = d-1 := by omega
  have hm : X ≡ a+m [ZMOD m] := hc.trans (by simp [Int.ModEq])
  have := mod_short hm (by omega) (by omega)
  omega

end StepRows

/- Visits -/

namespace StepRows

variable {L m s i d h c a b : ℕ} {x F : ℕ → ℕ}

lemma cancel_integer {u v : ℤ} (hco : L.Coprime d)
    (he : (L : ℤ)*u ≡ L*v [ZMOD d]) : u ≡ v [ZMOD d] := by
  obtain ⟨z,hz⟩ := Int.mod_coprime hco
  have hh := he.mul_right z
  rw [mul_right_comm,mul_right_comm (L : ℤ) v] at hh
  simpa using ((hz.symm.mul_right u).trans (hh.trans (hz.mul_right v)))

lemma short_eq {u v d : ℤ} (he : u ≡ v [ZMOD d]) (hl : v-d < u)
    (hr : u < v+d) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · have := Int.le_of_dvd (show 0 < v-u by omega) he.dvd
    omega
  · exact h
  have := Int.le_of_dvd (show 0 < u-v by omega) he.symm.dvd
  omega

/-- Row and child column of the first visit to each moving column.
The first inequality records the span of the visits in the parent word. -/
structure Visits (L m d : ℕ) (R Y : ℕ → ℤ) : Prop where
  jump : ∀ c b : ℕ, 1 ≤ c → 0 < b → c+b < m →
    let X := R (c+b) - R c;
    -(d : ℤ) < X ∧ X < d ∧ (L : ℤ)*X ≡ -(b : ℤ) [ZMOD d] ∧
      X ≡ Y (c+b) - Y c + b [ZMOD m]

lemma first_visits (hg : m < d) (hd : d < L)
    (hc : L.Coprime d) (hs : Block (row (m-1) L x F) i d (L*h)) :
    ∃ (R Y : ℕ → ℤ) (z : ℕ → ℕ), Visits L m d R Y ∧
      ∀ c, 1 ≤ c → c < m → Y c = ↑(z c % m) ∧ Block x (z c) d h := by
  have hL : 0 < L := by omega
  have aux (c : ℕ) : ∃ j < L, i+j*d ≡ c [MOD L] := by
    have he : i ≡ c [MOD L.gcd d] := by
      rw [hc.gcd_eq_one]; exact Nat.modEq_one
    obtain ⟨j,_,hj',hj⟩ := linear_window hL he 0
    rw [hc.gcd_eq_one,Nat.div_one,zero_add] at hj'
    rw [mul_comm d] at hj
    by_cases hjl : j < L
    · exact ⟨j,hjl,hj⟩
    have : j = L := by omega
    rw [this] at hj
    refine ⟨0,hL,?_⟩
    simpa [Nat.ModEq] using hj
  choose j hj hmod using aux
  let r (c : ℕ) := (i+j c*d)/L
  let z (c : ℕ) := r c+(m-c)
  let Y (c : ℕ) : ℤ := ↑(z c%m)
  have col (c : ℕ) (hcm : c < m) : (i+j c*d)%L = c :=
    (show (i+j c*d)%L = c%L from hmod c).trans (Nat.mod_eq_of_lt (by omega))
  have span (c : ℕ) (hcm : c < m) :
      i ≤ L*r c+c ∧ L*r c+c < i+L*d ∧ (L : ℤ)*r c+c ≡ i [ZMOD d] := by
    have eq : L*r c+c = i+j c*d := by
      have he := Nat.div_add_mod (i+j c*d) L
      rw [col c hcm] at he
      exact he
    have hm : L*r c+c ≡ i [MOD d] := by
      rw [eq]; simp [Nat.ModEq]
    have := Int.natCast_modEq_iff.mpr hm
    push_cast at this
    refine ⟨?_,?_,this⟩
    · rw [eq]; omega
    rw [eq]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (hj c) (by omega)) i
  have ymod (c : ℕ) (hcm : c < m) : Y c ≡ (r c : ℤ) - c [ZMOD m] := by
    have hh : Y c ≡ z c [ZMOD m] :=
      Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
    apply hh.trans
    dsimp [z]
    rw [Int.natCast_sub hcm.le]
    rw [show (r c : ℤ) + ((m : ℤ)-c) = (r c : ℤ)-c+m by ring]
    exact Int.add_modEq_right
  refine ⟨fun c => ↑(r c),Y,z,⟨?_⟩,?_⟩
  · intro c b hcp hbp hcb
    dsimp only
    obtain ⟨hl,hr,hm⟩ := span c (by omega)
    obtain ⟨hl',hr',hm'⟩ := span (c+b) hcb
    have hdiff : (L : ℤ)*((r (c+b) : ℤ)-r c) ≡ -(b : ℤ) [ZMOD d] := by
      have hsub := (hm'.sub hm).sub (Int.ModEq.refl (b : ℤ))
      push_cast at hsub
      convert hsub using 1 <;> ring
    have h1 : r c ≤ r (c+b)+d := by
      by_contra! hn
      have hmul := Nat.mul_le_mul_left L hn
      rw [Nat.mul_succ, Nat.mul_add] at hmul
      omega
    have h2 : r (c+b) < r c+d := by
      by_contra! hn
      have hmul := Nat.mul_le_mul_left L hn
      rw [Nat.mul_add] at hmul
      omega
    have h3 : r c ≠ r (c+b)+d := by
      intro h
      have he : (r (c+b) : ℤ)-r c = -(d : ℤ) := by omega
      rw [he] at hdiff
      have hz : (L : ℤ)*(-(d : ℤ)) ≡ 0 [ZMOD d] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_refl _)) _
      have := short_eq (hdiff.symm.trans hz) (by omega) (by omega)
      omega
    refine ⟨by omega,by omega,hdiff,?_⟩
    have hh := ((ymod (c+b) hcb).sub (ymod c (by omega))).add (Int.ModEq.refl (b : ℤ))
    push_cast at hh
    convert hh.symm using 1
    ring
  intro c hcp hcm
  have cc := col c hcm
  have hh := project (r := d) hL rfl (hj c) (by omega) (by omega) hs
  rw [cc,Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
  exact ⟨rfl,hh⟩

end StepRows

/- Thin -/

namespace StepRows

variable {L d m s : ℕ} {R Y : ℕ → ℤ}

lemma no_one_jump {X : ℤ} (hL : L+1 ≤ 2*m) (hg : m < d)
    (hd : d < L) (h : (L : ℤ)*X ≡ -1 [ZMOD d]) (he : X = 1) : False := by
  rw [he,mul_one] at h
  have hdv : (d : ℤ) ∣ (L : ℤ)+1 := by simpa using h.symm.dvd
  have hi := Int.le_of_dvd (by omega : 0 < (L : ℤ)+1-d) (dvd_sub hdv (dvd_refl _))
  omega

/-- If the starting residues lie in a singleton or two neighboring columns,
three successive row increments force an impossible stride. -/
lemma Visits.no_thin (V : Visits L m d R Y) (hm : 12 ≤ m) (hL : L+1 ≤ 2*m)
    (hg : m < d) (hd : d < L) (hc : L.Coprime d)
    {B W : ℤ} (hw : 0 ≤ W ∧ W ≤ 1)
    (hgap : (m : ℤ)+2*W < d) (hgap' : (d : ℤ)+2*W < 2*m)
    (hy : ∀ c, 1 ≤ c → c < m → B ≤ Y c ∧ Y c ≤ B+W) : False := by
  obtain ⟨h1,h1',hx,hx'⟩ := V.jump 1 1 le_rfl (by decide) (by omega)
  obtain ⟨h2,h2',hy0,hy'⟩ := V.jump 2 1 (by decide) (by decide) (by omega)
  obtain ⟨h3,h3',hz,hz'⟩ := V.jump 3 1 (by decide) (by decide) (by omega)
  obtain ⟨h4,h4',-⟩ := V.jump 1 3 le_rfl (by decide) (by omega)
  norm_num at hx hx' hy0 hy' hz hz' h4 h4'
  have y1 := hy 1 le_rfl (by omega)
  have y2 := hy 2 (by decide) (by omega)
  have y3 := hy 3 (by decide) (by omega)
  have y4 := hy 4 (by decide) (by omega)
  apply no_one_jump hL hg hd hx
  exact narrow_increments (by omega) (by omega) hgap hgap'
    (cancel_integer hc (hx.trans hy0.symm)) (cancel_integer hc (hy0.trans hz.symm))
    ⟨h1,h1'⟩ ⟨h2,h2'⟩ ⟨h3,h3'⟩ (by constructor <;> omega)
    hx' hy' hz' (by constructor <;> omega) (by constructor <;> omega)
    (by constructor <;> omega) (by constructor <;> omega)

/-- When d = m+1, jumping b = 2d−L columns changes the visited row by
1 modulo d. The child column then decreases by at least b−1. -/
lemma Visits.no_rise (V : Visits L m d R Y) (hm : 18 ≤ m)
    (hL : 2*m ≤ L+2) (hL' : L+1 ≤ 2*m) (hd : d = m+1)
    (hc : L.Coprime d) (hs : 2*s ≤ m)
    (hy : ∀ c, 1 ≤ c → c < m → 0 ≤ Y c ∧ Y c ≤ s) : False := by
  let b := 2*d-L
  have eqb : L+b = 2*d := by dsimp [b]; omega
  have hb : b = 3 ∨ b = 4 := by omega
  have dec (c : ℕ) (h1 : 1 ≤ c) (h2 : c+b < m) :
      Y (c+b) + b ≤ Y c + 1 := by
    obtain ⟨hl,hr,hx,hx'⟩ := V.jump c b h1 (by omega) h2
    have hbase : (L : ℤ) * 1 ≡ -(b : ℤ) [ZMOD d] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-2,by omega⟩
    have he := cancel_integer hc (hx.trans hbase.symm)
    have v1 := hy c h1 (by omega)
    have v2 := hy _ (by omega) h2
    by_cases h : 1-(d : ℤ) < R (c+b)-R c
    · have hh := short_eq he h (by omega)
      rw [hh] at hx'
      have := short_eq hx' (by omega) (by omega)
      omega
    have hh : R (c+b)-R c = -(m : ℤ) := by omega
    rw [hh] at hx'
    have hzero : -(m : ℤ) ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr
      (dvd_neg.mpr (dvd_refl _))
    have := short_eq (hzero.symm.trans hx') (by omega) (by omega)
    omega
  have walk (j : ℕ) (hj : 1+j*b < m) :
      Y (1+j*b)+(j : ℤ)*(b-1 : ℤ) ≤ Y 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← add_assoc] at hj ⊢
      have h1 := dec (1+j*b) (by omega) hj
      have h2 := ih (by omega)
      push_cast
      rw [add_mul,one_mul]
      omega
  let j := (m-2)/b
  have hlow : 1+j*b < m := by
    have := Nat.div_mul_le_self (m-2) b
    dsimp [j]; omega
  have h1 := walk j hlow
  have h2 := hy _ (by omega) hlow
  have h3 := hy 1 le_rfl (by omega)
  have hj : (j : ℤ)*(b-1 : ℤ) ≤ s := by omega
  dsimp only [j] at hj
  rcases hb with h|h <;> rw [h] at hj <;> norm_num at hj <;> omega

end StepRows

/- Alignment -/

namespace StepRows

variable {L d m s i h : ℕ} {R Y : ℕ → ℤ} {a F G : ℕ → ℕ}

lemma Visits.large_factor (V : Visits L m d R Y)
    (hm : m = 2*s) (hs : 4 ≤ s) (hd : d = 3*s)
    (hy : ∀ c, 1 ≤ c → c < m → Y c = 0 ∨ Y c = s) :
    4 ≤ d.gcd (L+1) := by
  obtain ⟨_,_,hx,hx'⟩ := V.jump 1 1 le_rfl (by decide) (by omega)
  let X := R (1+1) - R 1
  have hsm : (s : ℤ) ∣ m := ⟨2, by omega⟩
  have hsd : (s : ℤ) ∣ d := ⟨3, by omega⟩
  have hz (c : ℕ) (hc : 1 ≤ c) (hc' : c < m) : Y c ≡ 0 [ZMOD s] := by
    rcases hy c hc hc' with h0|h0
    · rw [h0]
    rw [h0]; exact Int.modulus_modEq_zero
  have hX : X ≡ 1 [ZMOD s] := by
    have hi := ((hz (1+1) (by decide) (by omega)).sub (hz 1 le_rfl (by omega))).add
      (Int.ModEq.refl (1 : ℤ))
    exact (Int.ModEq.of_dvd hsm hx').trans (by simpa only [Nat.cast_one,sub_self,zero_add] using hi)
  have h1 := (hX.symm.mul_left L).trans (Int.ModEq.of_dvd hsd hx)
  have h2 : (s : ℤ) ∣ ↑(L+1) := by simpa using h1.symm.dvd
  exact hs.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hsd) (Int.natCast_dvd_natCast.mp h2)))

lemma Visits.no_fall (V : Visits L m d R Y)
    (hm : 18 ≤ m) (hL : L+1 ≤ 2*m)
    (hd : d < L) (hs : m ≤ 2*s+1) (hs' : 2*s ≤ m)
    (hd' : m+s < d) (hc : L.Coprime d)
    (hy : ∀ c, 1 ≤ c → c < m → (s : ℤ)-1 ≤ Y c ∧ Y c ≤ s) : False := by
  by_cases he : d = 2*m-2
  · obtain ⟨hl,hr,hx,hx'⟩ := V.jump 1 1 le_rfl (by decide) (by omega)
    have hmod : (L : ℤ) ≡ 1 [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩
    have hxx := (hmod.symm.mul_right _).trans hx
    norm_num only [one_mul,Nat.cast_one] at hxx
    have ha := hy (1+1) (by decide) (by omega)
    have hb := hy 1 le_rfl (by omega)
    exact exceptional_fall (by omega) (by omega) ⟨hl,hr⟩ (by constructor <;> omega) hx' hxx
  apply V.no_thin (B := (s : ℤ)-1) (W := 1) (by omega) hL (by omega) hd hc
    (by constructor <;> omega) (by omega) (by omega)
  simpa using hy

/-- The second row width divides the displacement after one projection.
Only the four-column residue argument and the monotone steps are needed,
even for the alternating middle case. -/
theorem second_alignment (D : Data s a F)
    (hm : 18 ≤ m) (hs : 2*s ≤ m) (hs' : m ≤ 2*s+1)
    (hL : 2*m ≤ L+2) (hL' : L+1 ≤ 2*m)
    (hd : m ≤ d) (hdl : d < L) (hc : L.Coprime d) (hh : 0 < h)
    (ha : Clean (m-1) (row s m a F))
    (hb : Block (row (m-1) L (row s m a F) G) i d (L*h)) :
    m ∣ h*d := by
  by_contra hn
  have hg : m < d := by
    by_contra! he
    have : d = m := by omega
    exact hn (this ▸ dvd_mul_left _ _)
  obtain ⟨R,Y,z,V,hz⟩ := first_visits hg hdl hc hb
  have hy (c : ℕ) (h1 : 1 ≤ c) (h2 : c < m) : 0 ≤ Y c ∧ Y c ≤ s := by
    obtain ⟨he,hb⟩ := hz c h1 h2
    have hu : z c%m ≤ s := by simpa using live D hb hn 0 (by omega)
    omega
  by_cases hr : d = m+1
  · exact V.no_rise hm hL hL' hr hc hs hy
  by_cases hup : s+(d-m) < m
  · apply V.no_thin (B := 0) (W := 0) (by omega) hL' hg hdl hc
      (by constructor <;> omega) (by omega) (by omega)
    intro c h1 h2
    obtain ⟨he,hb⟩ := hz c h1 h2
    have := rising_start D (by omega) hup (by omega) hh hb hn
    constructor <;> omega
  by_cases hdn : s+(2*m-d) < m
  · apply V.no_fall hm hL' hdl hs' hs (by omega) hc
    intro c h1 h2
    obtain ⟨he,hb⟩ := hz c h1 h2
    have := falling_start D (by omega) hdn (by omega) hh hb hn
    constructor <;> omega
  have hem : m = 2*s := by omega
  have hed : d = 3*s := by omega
  apply large_common ha (by omega) (by omega) (by omega) hdl
    (by omega) (Nat.mul_pos (by omega) hh) hb (dvd_mul_right _ _)
  apply V.large_factor hem (by omega) hed
  intro c h1 h2
  obtain ⟨he,hb⟩ := hz c h1 h2
  have hy0 := hy c h1 h2
  have hl := live D hb hn 1 (by omega)
  by_contra! hn'
  have hd1 : d = s+m := by omega
  rw [one_mul, hd1,← add_assoc,Nat.add_mod_right,← Nat.mod_add_mod,
    Nat.mod_eq_of_lt (show z c%m + s < m by omega)] at hl
  omega

end StepRows

/- Coverage -/

namespace StepRows

variable {d L m i t S A B C g M N : ℕ} {u v : ℤ}

def Scaled (L d A : ℕ) (u : ℤ) : Prop :=
  2*|u| ≤ d ∧ (A : ℤ) ≡ u*(↑L+1) [ZMOD d]

lemma Scaled.zero (L d : ℕ) : Scaled L d 0 0 := by
  simp [Scaled]

lemma scale_exists (hd : 0 < d) (hc : d.Coprime (L+1)) (A : ℕ) :
    ∃ u, Scaled L d A u := by
  obtain ⟨w,hw⟩ := Int.mod_coprime hc.symm
  let x := w*A
  let u := (x + (d : ℤ)/2)%d - (d : ℤ)/2
  have hd' : (0 : ℤ) < d := by omega
  have lo := Int.emod_nonneg (x+(d : ℤ)/2) hd'.ne'
  have hi := Int.emod_lt_of_pos (x+(d : ℤ)/2) hd'
  have hu : u ≡ x [ZMOD d] := by
    simpa [u] using (Int.mod_modEq (x+(d : ℤ)/2) (d : ℤ)).sub
      (Int.ModEq.refl ((d : ℤ)/2))
  refine ⟨u,?_,?_⟩
  · rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]; dsimp [u]; omega
    rw [abs_of_nonpos h]; dsimp [u]; omega
  apply Int.ModEq.trans _ (hu.symm.mul_right _)
  rw [Nat.cast_add,Nat.cast_one] at hw
  dsimp [x]
  convert hw.symm.mul_right A using 1 <;> ring

/-- If the total spread is too large for the omitted columns, every
target residue is hit by one of the projected positions. -/
theorem rectangular_hit (hd : 0 < d) (hgap : d < 2*m)
    (hc : d.Coprime (L+1)) (hu : Scaled L d A u) (hv : Scaled L d B v)
    (hwide : (d : ℤ)-m < |u| * M + |v| * N) (target base : ℕ) :
    ∃ c j k : ℕ, 1 ≤ c ∧ c < m ∧ j ≤ M ∧ k ≤ N ∧
      target ≡ base + (L+1)*c + A*j + B*k [MOD d] := by
  obtain ⟨z,hz⟩ := Int.mod_coprime hc.symm
  rw [Nat.cast_add,Nat.cast_one] at hz
  let T : ℤ := (↑base - target)*z
  have hd' : (0 : ℤ) < d := by omega
  by_contra! bad
  apply (not_le.mpr hwide)
  apply rectangle (by omega : 2*((d : ℤ)-m) < d) hu.1 hv.1
  intro j k hj hk
  let Z : ℤ := T + j*u + k*v
  have missing (c : ℤ) (h1 : 1 ≤ c) (h2 : c ≤ (m : ℤ)-1)
      (h : -Z ≡ c [ZMOD d]) : False := by
    have hbase : ((L : ℤ)+1)*T ≡ (↑base - target : ℤ) [ZMOD d] := by
      dsimp [T]
      convert hz.mul_right ((base : ℤ)-target) using 1 <;> ring
    have hju := hu.2.symm.mul_right j
    have hkv := hv.2.symm.mul_right k
    have e : (L+1 : ℤ)*Z ≡ (↑base - target : ℤ) + A*j + B*k [ZMOD d] := by
      convert (hbase.add hju).add hkv using 1
      dsimp [Z]
      ring
    have ee : (target : ℤ) ≡ (base : ℤ) + (↑L+1)*c + A*j + B*k [ZMOD d] := by
      have h0 : (0 : ℤ) ≡ (↑base - target : ℤ) + A*j + B*k + (↑L+1)*c [ZMOD d] := by
        have e' := e.symm.add (h.symm.mul_left (↑L+1))
        convert e'.symm using 1
        ring
      convert h0.add (Int.ModEq.refl (target : ℤ)) using 1 <;> ring
    apply bad c.toNat j k (by omega) (by omega) hj hk
    apply Int.natCast_modEq_iff.mp
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ c)]
    exact ee
  obtain ⟨a,ha,hb,hc⟩ := missing_interval hd' missing
  refine ⟨a,ha,by omega,?_⟩
  simpa only [neg_neg] using hc

end StepRows

/- Bands -/

namespace StepRows

variable {d i t L m s n u c p j N S T A g : ℕ}
variable {a x F G H : ℕ → ℕ}

lemma band_test (hs : Block x i d t) (he : t*d = N*T)
    (hN : 0 < N) (hg : 2 ≤ g) (hT : g+1 ≤ T)
    (hspan : A*g ≤ N*(g+1)) (hS : N*(g+1) ≤ S)
    (hcov : ∀ y v : ℕ, v+g/2 ≤ g →
      ∃ e, A*(v+1) ≤ e ∧ e ≤ A*(v+g/2+1) ∧ Hit x a N S d i y e)
    (ha : Clean g a) : False := by
  have hcut := Nat.mul_le_mul_left A (show g/2+1 ≤ g by omega)
  have hmax := Nat.mul_le_mul_left N hT
  apply interval_test (f := 1) (b := 0) (lo := A) (cut := A*(g/2+1)) (hi := A*(g+1))
    (S := S) hs he hN (by omega) (by decide) (one_dvd _)
    (by omega) (by rw [Nat.mul_succ A]; omega) _ ha (by omega)
  intro y _
  obtain ⟨e,hl,hr,h⟩ := hcov y 0 (by omega)
  obtain ⟨e',hl',hr',h'⟩ := hcov y (g/2) (by omega)
  have hle := Nat.mul_le_mul_left A (show g/2+g/2+1 ≤ g+1 by omega)
  exact ⟨⟨e,by simpa using hl,by simpa using hr,h⟩, ⟨e',hl',hr'.trans hle,h'⟩⟩

def shiftTwo (L m s : ℕ) := L*m+L*(m*(s+1))

def offsetTwo (L m c p : ℕ) := (L+1)*c+L*(m+1)*p

def shiftThree (L m n u : ℕ) := shiftTwo L m (n-1) + L*m*(n*(u+1))

lemma copy_two (hm : 1 ≤ m) (hL : m ≤ L) (hsm : s < m)
    (hc : 1 ≤ c) (hc' : c < m) (hp : 1 ≤ p) (hp' : p ≤ s) :
    CopyAt (row (m-1) L (row s m a G) F) a (L*m) (shiftTwo L m s)
      (offsetTwo L m c p) := by
  have hw : m-1 < L := by omega
  have hcg : c ≤ m-1 := by omega
  have h := (moving_copy (F := F) hw hc hcg).comp (moving_copy (a := a) (F := G) hsm hp hp')
    (by omega) (cap hw hcg)
  rw [Nat.sub_add_cancel hm,← mul_assoc L (m+1)] at h
  exact h

lemma double_bound (hL : m ≤ L) (hsm : s < m)
    (hc : c < m) (hp : p ≤ s) :
    offsetTwo L m c p ≤ shiftTwo L m s := by
  have hl := cap (L := L) (g := m-1) (c := c) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hl
  have hr := Nat.mul_le_mul_left L (cap hsm hp)
  rw [← mul_assoc L (m+1)] at hr
  exact Nat.add_le_add hl hr

lemma copy_three (hL : m ≤ L) (hsm : n-1 < m) (hun : u < n)
    (hc : 1 ≤ c) (hc' : c < m) (hp : 1 ≤ p) (hp' : p < n)
    (hj : 1 ≤ j) (hj' : j ≤ u) :
    CopyAt (row (m-1) L (row (n-1) m (row u n a H) G) F) a
      (L*m*n) (shiftThree L m n u) (offsetTwo L m c p+L*m*(n+1)*j) := by
  have hpn : p ≤ n-1 := by omega
  have h1 := copy_two (F := F) (G := G) (by omega) hL hsm hc hc' hp hpn
    (a := row u n a H)
  have h2 := moving_copy (a := a) (F := H) hun hj hj'
  have hl : 0 < L*m := Nat.mul_pos (by omega) (by omega)
  have h := h1.comp h2 hl (double_bound hL hsm hc' hpn)
  rw [← mul_assoc (L*m) (n+1)] at h
  exact h

lemma two_cover (hd : 0 < d) (hgap : d < 2*m)
    (hL : m ≤ L) (hsm : s < m) (hc : d.Coprime (L+1))
    {y : ℤ} (hy : Scaled L d (L*(m+1)) y)
    (hwide : (d : ℤ)-m < |y| * ↑(s/2-1 : ℕ))
    (hs : Block (row (m-1) L (row s m a G) F) i d t)
    (he : t*d = L*m*T) (ht : s+1 ≤ T) (hs2 : 2 ≤ s)
    (ha : Clean s a) : False := by
  have hl : 0 < L := by omega
  have hm : 0 < m := by omega
  apply band_test (A := L*(m+1)) (S := shiftTwo L m s)
    hs he (Nat.mul_pos hl hm) hs2 ht _ _ _ ha
  · rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (cap hsm le_rfl)
  · dsimp [shiftTwo]; rw [mul_assoc]; omega
  intro b v hv
  let base := L*m*b + L*(m+1)*(v+1)
  obtain ⟨c,j,k,hc1,hc2,hj,hk,heq⟩ := rectangular_hit
    (N := 0) (M := s/2-1) hd hgap hc hy (Scaled.zero L d)
    (by simpa using hwide) (i+shiftTwo L m s) base
  let p := v+1+j
  have hp1 : v+1 ≤ p := by dsimp [p]; omega
  have hp2 : p ≤ v+s/2 := by dsimp [p]; omega
  have hx := cap (L := L) (g := m-1) (c := c) (by omega) (by omega)
  rw [Nat.sub_add_cancel hm] at hx
  refine ⟨offsetTwo L m c p,?_,?_,copy_two hm hL hsm hc1 hc2 (by omega) (by omega),?_⟩
  · dsimp [offsetTwo]
    have := Nat.mul_le_mul_left (L*(m+1)) hp1
    omega
  · have h1 := Nat.mul_le_mul_left (L*(m+1)) hp2
    have h2 := Nat.mul_le_mul_left L (show m ≤ m+1 by omega)
    dsimp [offsetTwo]
    rw [Nat.mul_succ (L*(m+1))]
    omega
  convert heq using 1
  dsimp [offsetTwo,base,p]
  ring

end StepRows

/- Triple -/

namespace StepRows

variable {d i t L m s n u N S T A g : ℕ}
variable {a x F G H : ℕ → ℕ}

/-- Ternary-depth window. The last free column has coefficient Lm(n+1)
because both its physical index and its row shift contribute. -/
lemma three_cover (hd : 0 < d) (hgap : d < 2*m)
    (hL : m ≤ L) (hsm : n-1 < m) (hun : u < n) (hc : d.Coprime (L+1))
    {y z : ℤ} (hy : Scaled L d (L*(m+1)) y) (hz : Scaled L d (L*m*(n+1)) z)
    (hwide : (d : ℤ)-m < |y| * ↑(n-2 : ℕ) + |z| * ↑(u/2-1 : ℕ))
    (hs : Block (row (m-1) L (row (n-1) m (row u n a H) G) F) i d t)
    (he : t*d = L*m*n*T) (ht : u+1 ≤ T) (hu2 : 2 ≤ u)
    (ha : Clean u a) : False := by
  have hl : 0 < L := by omega
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hLM := Nat.mul_pos hl hm
  apply band_test (A := L*m*(n+1)) (S := shiftThree L m n u)
    hs he (Nat.mul_pos hLM hn) hu2 ht _ _ _ ha
  · rw [mul_assoc (L*m),mul_assoc (L*m)]
    exact Nat.mul_le_mul_left _ (cap hun le_rfl)
  · dsimp [shiftThree]; rw [mul_assoc (L*m) n]; omega
  intro b v hv
  let base := L*m*n*b + L*(m+1) + L*m*(n+1)*(v+1)
  obtain ⟨c,k,r,hc1,hc2,hk,hr,heq⟩ := rectangular_hit
    hd hgap hc hy hz hwide (i+shiftThree L m n u) base
  let p := 1+k
  let j := v+1+r
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hp2 : p ≤ n-1 := by dsimp [p]; omega
  have hj1 : v+1 ≤ j := by dsimp [j]; omega
  have hj2 : j ≤ v+u/2 := by dsimp [j]; omega
  have h1 : offsetTwo L m c p ≤ L*m*(n+1) := by
    apply (double_bound hL hsm hc2 hp2).trans
    dsimp [shiftTwo]
    rw [Nat.sub_add_cancel hn, ← mul_assoc, Nat.mul_succ (L*m)]
    exact le_of_eq (add_comm _ _)
  refine ⟨offsetTwo L m c p+L*m*(n+1)*j,?_,?_,
    copy_three hL hsm hun hc1 hc2 hp1 (by omega) (by omega) (by omega),?_⟩
  · have := Nat.mul_le_mul_left (L*m*(n+1)) hj1
    omega
  · have := Nat.mul_le_mul_left (L*m*(n+1)) hj2
    rw [Nat.mul_succ (L*m*(n+1))]
    omega
  convert heq using 1
  dsimp [offsetTwo,base,p,j]
  ring

end StepRows

/- Markers -/

namespace StepRows

variable {n u a lo hi J r : ℕ}

/-- A run in a prescribed interval of columns, allowing the initial
segment to meet one copy of the interval only near its right edge. -/
lemma run_between (hlo : lo+r ≤ hi) (hhi : hi ≤ n)
    (hn : 0 < n) (hr : 0 < r)
    (hlen : n+lo+2*r ≤ hi+1+J) (a : ℕ) :
    ∃ b, a ≤ b ∧ b+r ≤ a+J ∧
      ∀ j < r, lo ≤ (b+j)%n ∧ (b+j)%n < hi := by
  have h0 := Nat.mod_lt a hn
  have h1 := Nat.mod_add_div a n
  have aux (x q : ℕ) (hx : lo ≤ x) (hx' : x+r ≤ hi)
      (ha : a ≤ x+n*q) (hb : x+n*q+r ≤ a+J) :
      ∃ b, a ≤ b ∧ b+r ≤ a+J ∧ ∀ j < r, lo ≤ (b+j)%n ∧ (b+j)%n < hi := by
    refine ⟨x+n*q,ha,hb,fun j hj => ?_⟩
    rw [show x+n*q+j = x+j+n*q by omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show x+j < n by omega)]
    constructor <;> omega
  by_cases h : a%n < lo
  · exact aux lo (a/n) le_rfl hlo (by omega) (by omega)
  by_cases h' : a%n+r ≤ hi
  · exact aux (a%n) (a/n) (by omega) h' (by omega) (by omega)
  exact aux lo (a/n+1) le_rfl hlo (by rw [Nat.mul_succ]; omega)
    (by rw [Nat.mul_succ]; omega)

variable {L m d t s K W i c p y P T : ℕ} {x F G H : ℕ → ℕ}

lemma window_width (hw : m ≤ L) (hc : c < m) (hsm : s < m)
    (hk : 1 ≤ K) (hK : K ≤ s) (hp : 1 ≤ p) (hp' : p = 1 ∨ p < K) :
    L*(m+1) ≤ offsetTwo L m c p ∧ offsetTwo L m c p ≤ L*(m+1)+L*m*K := by
  have hcap := cap (L := L) (g := m-1) (c := c) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hcap
  dsimp [offsetTwo]
  constructor
  · have h := Nat.mul_le_mul_left (L*(m+1)) hp
    rw [mul_one] at h
    omega
  rcases hp' with rfl|h
  · have h := Nat.mul_le_mul_left (L*m) hk
    rw [mul_one] at h ⊢
    omega
  have h1 := Nat.mul_le_mul_left (L*m) h
  rw [Nat.mul_succ] at h1
  have h2 := Nat.mul_le_mul_left L (show p ≤ m+1 by omega)
  rw [show L*(m+1)*p = L*m*p+L*p by ring]
  omega

/-- Within a common window for W choices of the second column, the
residue bound hits any block of r consecutive candidate indices. -/
theorem sample_run
    (hw : m ≤ L) (hsm : s < m) (hd : 0 < d) (hgap : d < 2*m)
    (hc : d.Coprime (L+1)) (hW : 1 ≤ W) (hk : 1 ≤ K) (hK : K ≤ s)
    (hp : W = 1 ∨ W < K) (hr : 0 < r) (ht : P ≤ T)
    (hs : Block (row (m-1) L (row s m x G) F) i d t) (he : t*d = L*m*T)
    {y w : ℤ} (hy : Scaled L d (L*(m+1)) y) (hw' : Scaled L d (L*m) w)
    (hwide : (d : ℤ)-m < |y| * ↑(W-1 : ℕ) + |w| * ↑(r-1 : ℕ))
    (hn : 0 < n) (hlo : lo+r ≤ hi) (hhi : hi ≤ n)
    (hlen : n+lo+2*r ≤ hi+1+(P-K)) (hP : K ≤ P) :
    ∃ v, lo ≤ v%n ∧ v%n < hi ∧ x v = x (v+T) := by
  have hm : 0 < m := by omega
  have hL : 0 < L := by omega
  have hLm := Nat.mul_pos hL hm
  have hle : L*(m+1) ≤ i+shiftTwo L m s := by
    have hmx := Nat.mul_le_mul_left L (show 1 ≤ m*(s+1) from Nat.mul_pos hm (Nat.succ_pos _))
    rw [mul_one] at hmx
    dsimp [shiftTwo]
    rw [Nat.mul_succ L m]
    omega
  obtain ⟨a,ha,ha'⟩ := interval_start _ _ _ hLm hle
  obtain ⟨b,hb,hb',good⟩ := run_between hlo hhi hn hr hlen a
  let base := L*m*b + L*(m+1)
  obtain ⟨c,j,k,hc1,hc2,hj,hk',heq⟩ := rectangular_hit
    hd hgap hc hy hw' hwide (i+shiftTwo L m s) base
  let p := 1+j
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have hp2 : p ≤ W := by dsimp [p]; omega
  have hps : p ≤ s := by omega
  let v := b+k
  have hv := good k (by omega)
  have hit : Hit (row (m-1) L (row s m x G) F) x (L*m) (shiftTwo L m s) d i v
      (offsetTwo L m c p) := by
    refine ⟨copy_two hm hw hsm hc1 hc2 hp1 hps,?_⟩
    convert heq using 1
    dsimp [offsetTwo,base,p,v]
    ring
  obtain ⟨hoff,hoff'⟩ := window_width hw hc2 hsm hk hK hp1 (by omega)
  refine ⟨v,hv.1,hv.2,hit.aligned hs he ?_ ?_⟩
  · have := Nat.mul_le_mul_left (L*m) (show a ≤ v by dsimp [v]; omega)
    omega
  have hmax := Nat.mul_le_mul_left (L*m)
    (show v+K+1 ≤ a+T by dsimp [v]; omega)
  rw [Nat.mul_succ, Nat.mul_add (L*m) v K, Nat.mul_add (L*m) a T] at hmax
  omega

end StepRows

/- Force -/

namespace StepRows

variable {n s m u d t L i T P : ℕ} {a F G H : ℕ → ℕ}

def spanRows (P d s : ℕ) := if P = d then s else 1
def spanCols (P d s : ℕ) := if P = d then s-1 else 1
def markerSize (P d s u : ℕ) :=
  min (s-u) ((P-spanRows P d s-u)/2)

lemma marker_lower (hm : 18 ≤ m) (hs : m ≤ 2*s+1) (hs' : 2*s ≤ m)
    (hu : 2*u ≤ s+1) (hd : m < d) (hP : s < P) : 2 ≤ markerSize P d s u := by
  unfold markerSize spanRows
  split <;> omega

lemma force_next (D : Data u a H) (hn : n = s+1)
    (hm : 18 ≤ m) (hL : m ≤ L) (hsm : 2*s ≤ m) (hsm' : m ≤ 2*s+1)
    (hu : 2*u ≤ n) (hu' : n ≤ 2*u+1)
    (hd : m < d) (hgap : d < 2*m) (hc : d.Coprime (L+1))
    (hP : s < P) (ht : P ≤ T)
    (hs : Block (row (m-1) L (row s m (row u n a H) G) F) i d t)
    (he : t*d = L*m*T)
    {y w : ℤ} (hy : Scaled L d (L*(m+1)) y) (hw : Scaled L d (L*m) w)
    (hwide : (d : ℤ)-m < |y| * ↑(spanCols P d s-1 : ℕ) +
      |w| * ↑(markerSize P d s u-1 : ℕ)) :
    ∃ v, T = n*v ∧ u+1 ≤ v := by
  let W := spanCols P d s
  let K := spanRows P d s
  let r := markerSize P d s u
  have h1 : 1 ≤ W ∧ 1 ≤ K ∧ K ≤ s ∧ (W = 1 ∨ W < K) := by
    dsimp [W,K,spanCols,spanRows]
    split <;> omega
  have hr : 2 ≤ r := marker_lower hm hsm' hsm (by omega) hd hP
  have h2 : r ≤ s-u ∧ 2*r+u ≤ P-K := by
    have heq : r = min (s-u) ((P-K-u)/2) := rfl
    omega
  have hit {lo hi : ℕ} (hlo : lo+r ≤ hi) (hhi : hi ≤ n)
      (hlen : n+lo+2*r ≤ hi+1+(P-K)) :=
    sample_run hL (by omega) (by omega) hgap hc h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      (by omega : 0 < r) ht hs he hy hw hwide (by omega : 0 < n) hlo hhi hlen (by omega)
  have hdiv : n ∣ T := by
    obtain ⟨b,hb,_,heq⟩ := hit (lo := u+1) (hi := n) (by omega) le_rfl (by omega)
    have hmod : b ≡ b+T [MOD n] := by
      by_contra hn'
      have := (D.active heq hn').1
      omega
    exact Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_left_cancel' b (by simpa using hmod.symm))
  obtain ⟨v,he'⟩ := hdiv
  refine ⟨v,he',?_⟩
  obtain ⟨b,hb,hb',heq⟩ := hit (lo := 1) (hi := u+1) (by omega) (by omega) (by omega)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < n*v by omega)
  have hn0 : 0 < n := by omega
  unfold row at heq
  rw [he',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hn0,
    if_neg (by omega : b%n ≠ 0), if_pos (by omega : b%n ≤ u),
    if_neg (by omega : b%n ≠ 0), if_pos (by omega : b%n ≤ u)] at heq
  by_contra! h
  exact D.apart (by omega : b/n+(u+1-b%n) < b/n+v+(u+1-b%n)) (by omega) heq

end StepRows

/- Numerics -/

namespace StepRows

def allNat (n : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.rec true (fun j ok => test j && ok) n

lemma allNat_spec {n j : ℕ} {f : ℕ → Bool} (ok : allNat n f = true) (h : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allNat n f) = true at ok
    obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with hj|hj
    · exact hj.symm ▸ hn
    exact ih ht hj

def allDivisors (r : ℕ) (good : ℕ → Bool) :=
  allNat 64 fun j => if r % (j+1) = 0 then good (j+1) && good (r/(j+1)) else true

lemma allDivisors_spec {r d : ℕ} {good : ℕ → Bool}
    (h : allDivisors r good = true) (hr : 0 < r) (hr' : r ≤ 4096)
    (hd : d ∣ r) : good d = true := by
  have at_pair (b : ℕ) (hb : 0 < b) (hb' : b ≤ 64) (hv : b ∣ r) :
      good b = true ∧ good (r/b) = true := by
    have hh := allNat_spec (n := 64) h (by omega : b-1 < 64)
    rw [Nat.sub_add_cancel hb, if_pos (Nat.mod_eq_zero_of_dvd hv)] at hh
    exact Bool.and_eq_true_iff.mp hh
  have hd0 := Nat.pos_of_dvd_of_pos hd hr
  by_cases hl : d ≤ 64
  · exact (at_pair d hd0 hl hd).1
  obtain ⟨b,rfl⟩ := hd
  have hb : b ≤ 64 := by
    by_contra! ht
    have := Nat.mul_le_mul (show 65 ≤ d by omega) (show 65 ≤ b by omega)
    omega
  have hp := Nat.pos_of_mul_pos_left hr
  have hh := (at_pair b hp hb (dvd_mul_left _ _)).2
  rwa [Nat.mul_div_cancel _ hp] at hh

def elimW (δ y w : ℤ) :=
  let q := y-w
  2*(1-q)*y-q*((δ+2)*(1-q)+q)

def elimZ (δ e y z : ℤ) :=
  let A := 2-δ-2*y
  let B := -δ+(δ-1)*y
  let p := 2*y-2
  let q := y*(1-δ)+δ
  let U := q+p*e-4*z-(y-1)*A
  let V := q*e-2*z*(1-δ)-(y-1)*B
  2*V^2-A*U*V+B*U^2

def calcY (L m : ℕ) := L*(m+1)

def residueOK (L d coef : ℕ) (y : ℤ) :=
  (coef + y.natAbs*(L+1)) % d == (y+y.natAbs).toNat*(L+1) % d

def startOK (L m d : ℕ) (y : ℤ) :=
  18 ≤ m && m < d && d < L && residueOK L d (calcY L m) y &&
  L.gcd d == 1 && d.gcd (L+1) == 1 && m/2 < d/m.gcd d

def checkM (δ d : ℕ) (y : ℤ) (more : ℕ → ℕ → Bool) :=
  if d ≤ 18 ∨ d%2 = 0 then true
  else allNat (d/2) fun b =>
    let m := d/2+1+b
    let L := 2*m-δ
    !(startOK L m d y && more L m)

def numericalW (δ : ℕ) (y w : ℤ) :=
  let r := (elimW δ y w).natAbs
  if r = 0 then (y-w == 0 || y-w == 2) else
  r ≤ 4096 && allDivisors r fun d => checkM δ d y fun L m =>
    let s := m/2
    let P := d/m.gcd d
    let u := (s+1)/2
    residueOK L d (L*m) w &&
    y.natAbs*(s/2-1) ≤ d-m &&
    y.natAbs*(spanCols P d s-1) + w.natAbs*(markerSize P d s u-1) ≤ d-m

def numericalZ (δ e : ℕ) (y z : ℤ) :=
  let r := (elimZ δ e y z).natAbs
  if r = 0 then (y == 0 && z == 0 || δ == 1 && e == 3 && y == 1 && z == 1) else
  r ≤ 4096 && allDivisors r fun d => checkM δ d y fun L m =>
    let s := m/2
    let n := s+1
    let u := n/2
    2*(n+1) == m+e && residueOK L d (L*m*(n+1)) z &&
      y.natAbs*(n-2) + z.natAbs*(u/2-1) ≤ d-m

end StepRows

/- Enumeration -/

namespace StepRows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma checkedW (δ : ℕ) (h0 : 1 ≤ δ) (h1 : δ ≤ 2) (y : ℤ)
    (hl : -5 ≤ y) (hr : y ≤ 5) :
    (allNat 33 fun l => numericalW δ y (l-16 : ℤ)) = true := by
  interval_cases δ <;> interval_cases y <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma checkedZ (δ e k : ℕ) (h0 : 1 ≤ δ) (h1 : δ ≤ 2) (he0 : 3 ≤ e) (he1 : e ≤ 4)
    (hk : k < 7) (y : ℤ) (hy : y = -1 ∨ y = 1) :
    (allNat 3 fun j => numericalZ δ e y (3*(k : ℤ)+j-10)) = true := by
  rcases hy with rfl|rfl <;> interval_cases δ <;> interval_cases e <;>
    interval_cases k <;> decide +kernel

end StepRows

/- Sound -/

namespace StepRows

variable {L m d δ A e n : ℕ} {y w z : ℤ}

structure RangeData (L m d : ℕ) : Prop where
  mlarge : 18 ≤ m
  width : 2*m ≤ L+2
  width' : L+1 ≤ 2*m
  stride : m < d
  stride' : d < L
  left : L.Coprime d
  right : d.Coprime (L+1)
  period : m/2 < d/m.gcd d

lemma RangeData.odd (D : RangeData L m d) : d%2 = 1 := by
  have h0 := D.left.gcd_eq_one
  have h1 := D.right.gcd_eq_one
  by_contra h
  have hd : 2 ∣ d := by omega
  by_cases hl : 2 ∣ L
  · have := Nat.dvd_gcd hl hd
    rw [h0] at this
    omega
  have := Nat.dvd_gcd hd (show 2 ∣ L+1 by omega)
  rw [h1] at this
  omega

lemma residue_sound (h : Scaled L d A y) : residueOK L d A y = true := by
  unfold residueOK
  rw [beq_iff_eq]
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [Int.toNat_of_nonneg (by linarith [neg_le_abs y] : 0 ≤ y + |y|)]
  convert h.2.add (Int.ModEq.refl (|y| *(↑L+1))) using 1
  ring

lemma RangeData.check (D : RangeData L m d) (hy : Scaled L d (L*(m+1)) y)
    (hδ : L+δ = 2*m) {more : ℕ → ℕ → Bool}
    (h : checkM δ d y more = true) : more L m ≠ true := by
  have hm := D.mlarge
  have hd := D.stride
  have hdL := D.stride'
  have hodd := D.odd
  have hlow : d/2 < m := by omega
  have hidx : m-(d/2+1) < d/2 := by omega
  unfold checkM at h
  rw [if_neg (by omega)] at h
  have hh := allNat_spec h hidx
  dsimp only at hh
  rw [Nat.add_sub_of_le hlow,show 2*m-δ = L by omega] at hh
  have start : startOK L m d y = true := by
    simp [startOK,calcY,hm,hd,hdL,residue_sound hy,D.left.gcd_eq_one,D.right.gcd_eq_one,
      D.period]
  intro hmore
  simp [start,hmore] at hh

lemma divisor_cert {r : ℤ} {good : ℕ → Bool}
    (h : (decide (r.natAbs ≤ 4096) && allDivisors r.natAbs good) = true)
    (hne : r.natAbs ≠ 0) (hd : (d : ℤ) ∣ r) : good d = true := by
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp h
  exact allDivisors_spec hh (by omega) (of_decide_eq_true hs)
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))

lemma RangeData.marker_nonzero (D : RangeData L m d)
    (hy : Scaled L d (L*(m+1)) y) (hw : Scaled L d (L*m) w)
    (hδ : L+δ = 2*m) (h : numericalW δ y w = true)
    (hd : (d : ℤ) ∣ elimW δ y w)
    (hsmall : y.natAbs*(m/2/2-1) ≤ d-m) :
    let s := m/2
    let P := d/m.gcd d
    let u := (s+1)/2
    d-m < y.natAbs*(spanCols P d s-1) + w.natAbs*(markerSize P d s u-1) := by
  unfold numericalW at h
  dsimp only at h
  split at h
  · have hq : y-w = 0 ∨ y-w = 2 := by simpa using h
    have hc := hy.2.sub hw.2
    push_cast at hc
    rw [show (L : ℤ)*(m+1)-L*m = L by ring,← sub_mul] at hc
    have hm := D.mlarge
    have h1 := D.stride
    have h2 := D.stride'
    have h3 := D.width'
    rcases hq with hq|hq
    · rw [hq,zero_mul] at hc
      have hdiv := Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hc)
      have hh := Nat.dvd_gcd hdiv (dvd_refl d)
      rw [D.left.gcd_eq_one] at hh
      have := Nat.eq_one_of_dvd_one hh
      omega
    rw [hq] at hc
    have hdiv := hc.dvd
    have := Int.le_of_dvd (by omega : 0 < 2*((L : ℤ)+1)-L-d) (dvd_sub hdiv (dvd_refl _))
    omega
  rename_i hne
  have hi := D.check hy hδ (divisor_cert h hne hd)
  dsimp only
  by_contra! hbad
  exact hi (by simp [residue_sound hw,hsmall,hbad])

end StepRows

/- Elimination -/

namespace StepRows

/-- Third-stage elimination with the two row shifts included.
Here the variable N is the row width n plus one. -/
lemma eliminateZ {L m N δ e y z d : ℤ}
    (hL : L = 2*m-δ) (hN : 2*N = m+e)
    (hy : L*(m+1) ≡ y*(L+1) [ZMOD d]) (hz : L*m*N ≡ z*(L+1) [ZMOD d]) :
    d ∣ elimZ δ e y z := by
  let A := 2-δ-2*y
  let B := -δ+(δ-1)*y
  let p := 2*y-2
  let q := y*(1-δ)+δ
  let U := q+p*e-4*z-(y-1)*A
  let V := q*e-2*z*(1-δ)-(y-1)*B
  have ha : d ∣ 2*m^2+A*m+B := by
    rw [show 2*m^2+A*m+B = L*(m+1)-y*(L+1) by dsimp [A,B]; rw [hL]; ring]
    exact hy.symm.dvd
  have hb : d ∣ (p*m+q)*(m+e)-2*z*(L+1) := by
    rw [show (p*m+q)*(m+e)-2*z*(L+1) =
        2*(L*m*N-z*(L+1))-(m+e)*(L*(m+1)-y*(L+1)) by dsimp [p,q]; rw [← hN,hL]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hz.symm.dvd 2)
      (dvd_mul_of_dvd_right hy.symm.dvd (m+e))
  have hu : d ∣ U*m+V := by
    rw [show U*m+V = ((p*m+q)*(m+e)-2*z*(L+1))-(y-1)*(2*m^2+A*m+B) by
          dsimp only [U,V,p]; rw [hL]; ring]
    exact dvd_sub hb (dvd_mul_of_dvd_right ha (y-1))
  change d ∣ 2*V^2-A*U*V+B*U^2
  rw [show 2*V^2-A*U*V+B*U^2 =
      U^2*(2*m^2+A*m+B)+(2*(V-U*m)-A*U)*(U*m+V) by ring]
  exact dvd_add (dvd_mul_of_dvd_right ha (U^2))
    (dvd_mul_of_dvd_right hu (2*(V-U*m)-A*U))

variable {L m d δ e n : ℕ} {y z : ℤ}

lemma RangeData.small_y (D : RangeData L m d)
    (hy : y.natAbs*(m/2/2-1) ≤ d-m) : y.natAbs ≤ 5 := by
  have := D.mlarge
  have := D.width'
  have := D.stride'
  by_contra! hn
  have := Nat.mul_le_mul_right (m/2/2-1) hn
  omega

lemma RangeData.small_w (D : RangeData L m d) {w : ℤ}
    (hw : w.natAbs*(markerSize (d/m.gcd d) d (m/2) ((m/2+1)/2)-1) ≤ d-m) :
    w.natAbs ≤ 16 := by
  let v := m.gcd d
  let P := d/v
  have h0 := D.mlarge
  have h1 := D.width'
  have h2 := D.stride'
  have hd := D.stride
  have hP : m/2 < P := D.period
  have hv : P*v = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
  have h3 : v ≤ 3 := by
    by_contra! hn
    have := Nat.mul_le_mul_left P hn
    omega
  have h4 := Nat.mul_le_mul_left P h3
  by_contra! hn
  let r := markerSize P d (m/2) ((m/2+1)/2)
  have h5 : 17*(r-1) ≤ d-m := (Nat.mul_le_mul_right (r-1) hn).trans hw
  dsimp only [r,markerSize,spanRows] at h5
  split at h5 <;> omega

lemma RangeData.small_z (D : RangeData L m d) (hn : n = m/2+1)
    (hz : y.natAbs*(n-2)+z.natAbs*(n/2/2-1) ≤ d-m) (hy : y ≠ 0) :
    z.natAbs ≤ 10 := by
  have := D.mlarge
  have := D.width'
  have := D.stride'
  by_contra! ht
  have := Nat.mul_le_mul_right (n-2) (show 1 ≤ y.natAbs by omega)
  have := Nat.mul_le_mul_right (n/2/2-1) ht
  omega

end StepRows

/- Exceptions -/

namespace StepRows

variable {L m d n : ℕ} {y z : ℤ}

/-- A slope of absolute value two can fit only at the extreme odd
stride. There its supporting congruence has no solution. -/
lemma RangeData.no_two (D : RangeData L m d) (hn : n = m/2+1)
    (hy : Scaled L d (L*(m+1)) y) (hs : y.natAbs*(n-2) ≤ d-m) :
    y.natAbs ≤ 1 := by
  have hm := D.mlarge
  have hL := D.width
  have hL' := D.width'
  have hd := D.stride
  have hd' := D.stride'
  have ho := D.odd
  by_contra! ht
  have h3 : y.natAbs ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right (n-2) h
    omega
  have ha : y.natAbs = 2 := by omega
  rw [ha] at hs
  have dd : d = 2*m-3 := by omega
  let b : ℤ := (L : ℤ)-d
  have hb : b = 1 ∨ b = 2 := by dsimp [b]; omega
  have hmod : (L : ℤ) ≡ b [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [b]; ring⟩
  have h5 : 2*((m : ℤ)+1) ≡ 5 [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩
  have h2 := hy.2.mul_right 2
  push_cast at h2
  rw [mul_assoc,mul_comm ((m : ℤ)+1)] at h2
  have herr := ((hmod.mul h5).symm.trans h2).trans
    (((Int.ModEq.refl y).mul (hmod.add (Int.ModEq.refl 1))).mul_right 2)
  rcases hb with hb|hb <;> rw [hb] at herr <;>
    have := short_eq herr (by omega) (by omega) <;> omega

/-- If y = 0 then d = m+1. In that modulus the last slope cannot
have absolute value zero or one. -/
lemma RangeData.no_zero (D : RangeData L m d) (hn : n = m/2+1)
    (hy : Scaled L d (L*(m+1)) 0) (hz : Scaled L d (L*m*(n+1)) z)
    (hs : z.natAbs*(n/2/2-1) ≤ d-m) : False := by
  have hm := D.mlarge
  have hL := D.width
  have hL' := D.width'
  have hd := D.stride
  have hy' := hy.2
  rw [zero_mul] at hy'
  have hdv := Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hy')
  have hdv' := D.left.symm.dvd_of_dvd_mul_left hdv
  have dd : d = m+1 := by
    have := Nat.le_of_dvd (Nat.succ_pos _) hdv'
    omega
  have hz1 := Nat.mul_le_mul_left z.natAbs (show 1 ≤ n/2/2-1 by omega)
  rw [mul_one] at hz1
  let b : ℤ := 2*d-(L : ℤ)
  have hb : b = 3 ∨ b = 4 := by dsimp [b]; omega
  let t : ℤ := 2*((n : ℤ)+1)-d
  have ht : t = 2 ∨ t = 3 := by dsimp [t]; omega
  have hmo : (m : ℤ) ≡ -1 [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-1,by omega⟩
  have hbo : (L : ℤ) ≡ -b [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-2,by dsimp [b]; ring⟩
  have hto : 2*((n : ℤ)+1) ≡ t [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-1,by dsimp [t]; ring⟩
  have hh := hz.2.mul_right 2
  push_cast at hh
  rw [mul_assoc ((L : ℤ)*m),mul_comm ((n : ℤ)+1)] at hh
  have herr := (((hbo.mul hmo).mul hto).symm.trans hh).trans
    (((Int.ModEq.refl z).mul (hbo.add (Int.ModEq.refl 1))).mul_right 2)
  rcases hb with hb|hb <;> rcases ht with ht|ht <;> rw [hb,ht] at herr <;>
    have := short_eq herr (by omega) (by omega) <;> omega

lemma RangeData.no_ones (D : RangeData L m d) (hn : n = m/2+1)
    (hy : Scaled L d (L*(m+1)) 1) (hz : Scaled L d (L*m*(n+1)) 1)
    (hs : (n-2)+(n/2/2-1) ≤ d-m) : False := by
  have hm := D.mlarge
  have hL := D.width
  have hL' := D.width'
  have hd := D.stride
  have hy' := hy.2
  have hz' := hz.2
  push_cast at hy' hz'
  rw [one_mul,mul_add,mul_one,add_comm (L : ℤ)] at hy'
  rw [one_mul] at hz'
  have he := hy'.add_right_cancel' (L : ℤ)
  have hi := (he.symm.mul_right (↑n+1)).trans hz'
  rw [one_mul] at hi
  have := Int.le_of_dvd (show 0 < (L : ℤ)+1-((n : ℤ)+1) by omega) hi.dvd
  omega

end StepRows

/- Wide -/

namespace StepRows

variable {L m d δ e n : ℕ} {y w z : ℤ}

lemma RangeData.large_marker (D : RangeData L m d)
    (hy : Scaled L d (L*(m+1)) y) (hw : Scaled L d (L*m) w)
    (hsmall : y.natAbs*(m/2/2-1) ≤ d-m) :
    let s := m/2
    let P := d/m.gcd d
    let u := (s+1)/2
    d-m < y.natAbs*(spanCols P d s-1) + w.natAbs*(markerSize P d s u-1) := by
  dsimp only
  by_contra! hbad
  let δ := 2*m-L
  have h1 := D.width
  have h2 := D.width'
  have hδ : L+δ = 2*m := by dsimp [δ]; omega
  have hY := D.small_y hsmall
  have hW := D.small_w (w := w) (by omega)
  have he := checkedW δ (by omega) (by omega) y (by omega) (by omega)
  have result := allNat_spec he (show (w+16).toNat < 33 by omega)
  rw [show (↑(w+16).toNat-16 : ℤ) = w by omega] at result
  have div : (d : ℤ) ∣ elimW δ y w := by
    have h := hy.2
    have h' := hw.2
    push_cast at h h'
    exact eliminate_two (by omega : (L : ℤ) = 2*m-δ) h h'
  exact (not_le.mpr (D.marker_nonzero hy hw hδ result div hsmall)) hbad

lemma RangeData.large_third (D : RangeData L m d) (hn : n = m/2+1)
    (hy : Scaled L d (L*(m+1)) y) (hz : Scaled L d (L*m*(n+1)) z) :
    d-m < y.natAbs*(n-2) + z.natAbs*(n/2/2-1) := by
  by_contra! hbad
  have hy1 := D.no_two hn hy (by omega)
  have hne : y ≠ 0 := by
    rintro rfl
    exact D.no_zero hn hy hz (by omega)
  have hy' : y = -1 ∨ y = 1 := by omega
  have hz1 := D.small_z hn hbad hne
  let δ := 2*m-L
  let e := 2*(n+1)-m
  have h1 := D.width
  have h2 := D.width'
  have hδ : L+δ = 2*m := by dsimp [δ]; omega
  have he : 2*(n+1) = m+e := by dsimp [e]; omega
  let k := (z+10).toNat/3
  let j := (z+10).toNat%3
  have hc := checkedZ δ e k (by omega) (by omega) (by omega) (by omega)
    (by dsimp [k]; omega) y hy'
  have result := allNat_spec hc (show j < 3 by dsimp [j]; omega)
  rw [show (3*(k : ℤ)+j-10) = z by dsimp [k,j]; omega] at result
  have div : (d : ℤ) ∣ elimZ δ e y z := by
    have h := hy.2
    have h' := hz.2
    push_cast at h h'
    exact eliminateZ (by omega : (L : ℤ) = 2*m-δ)
      (by omega : 2*((n : ℤ)+1) = m+e) h h'
  unfold numericalZ at result
  dsimp only at result
  split at result
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at result
    rcases result with h|⟨⟨⟨_,_⟩,rfl⟩,rfl⟩
    · exact hne h.1
    exact D.no_ones hn hy hz (by simpa using hbad)
  rename_i hnr
  apply D.check hy hδ (divisor_cert result hnr div)
  rw [hn] at hz he hbad
  simpa [residue_sound hz,he] using hbad

/-- The congruences give either a complete second-level interval, or
both the fixed and moving markers and a complete third-level interval. -/
theorem RangeData.wide (D : RangeData L m d) (hn : n = m/2+1)
    (hy : Scaled L d (L*(m+1)) y) (hw : Scaled L d (L*m) w)
    (hz : Scaled L d (L*m*(n+1)) z) :
    let s := m/2
    let P := d/m.gcd d
    let u := n/2
    (d : ℤ)-m < |y| * ↑(s/2-1 : ℕ) ∨
      ((d : ℤ)-m < |y| * ↑(spanCols P d s-1 : ℕ) + |w| * ↑(markerSize P d s u-1 : ℕ)) ∧
      ((d : ℤ)-m < |y| * ↑(n-2 : ℕ) + |z| * ↑(u/2-1 : ℕ)) := by
  dsimp only
  have hd := D.stride
  have lift (j k : ℕ) (a b : ℤ) (h : d-m < a.natAbs*j + b.natAbs*k) :
      (d : ℤ)-m < |a| * j + |b| * k := by
    have h' := Int.ofNat_lt.mpr h
    push_cast at h'
    rwa [Int.natCast_sub hd.le] at h'
  by_cases h : y.natAbs*(m/2/2-1) ≤ d-m
  · refine Or.inr ⟨?_,lift _ _ _ _ (D.large_third hn hy hz)⟩
    rw [hn]
    exact lift _ _ _ _ (D.large_marker hy hw h)
  exact Or.inl (by simpa using lift (m/2/2-1) 0 y 0 (by omega))

end StepRows

/- Large -/

namespace StepRows

variable {L m d i h s n u T : ℕ} {a H G F : ℕ → ℕ}

lemma period_le (hm : 0 < m) (hd : 0 < d) (hh : 0 < h) (he : h*d = m*T) :
    d/m.gcd d ≤ T := by
  let b := m.gcd d
  let q := m/b
  let r := d/b
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hm
  have heq : q*b = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  have her : r*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_right m d)
  have hcop : q.Coprime r := Nat.coprime_div_gcd_div_gcd hb
  have hmul : q*T = h*r := by
    apply Nat.eq_of_mul_eq_mul_right hb
    calc
      _ = q*b*T := by ring
      _ = h*(r*b) := by rw [heq,her,he]
      _ = _ := by ring
  have hp : 0 < T := Nat.pos_of_mul_pos_left (he ▸ Nat.mul_pos hh hd : 0 < m*T)
  exact Nat.le_of_dvd hp (hcop.symm.dvd_of_dvd_mul_left
    (show r ∣ q*T by rw [hmul]; exact dvd_mul_left _ _))

lemma exclude_aligned (D : Data u a H)
    (hD : Data s (row u n a H) G)
    (hm : 18 ≤ m) (hL : m ≤ L) (hs : s = m/2)
    (hn : n = s+1) (hu : u = n/2)
    (R : RangeData L m d) (hh : 0 < h) (he : h*d = m*T)
    (hb : Block (row (m-1) L (row s m (row u n a H) G) F) i d (L*h)) :
    False := by
  have hd := R.stride
  have hd0 : 0 < d := by omega
  have hgap : d < 2*m := by have := R.width'; have := R.stride'; omega
  have hc := R.right
  have hT := period_le (by omega) hd0 hh he
  have hP : s < d/m.gcd d := hs.symm ▸ R.period
  have heq : L*h*d = L*m*T := by rw [mul_assoc,he,mul_assoc]
  obtain ⟨y,hy⟩ := scale_exists hd0 hc (L*(m+1))
  obtain ⟨w,hw⟩ := scale_exists hd0 hc (L*m)
  obtain ⟨z,hz⟩ := scale_exists hd0 hc (L*m*(n+1))
  have wide := R.wide (by omega : n = m/2+1) hy hw hz
  dsimp only at wide
  rw [← hs,← hu] at wide
  rcases wide with h1|⟨h2,h3⟩
  · exact two_cover hd0 hgap hL (by omega) hc hy h1 hb heq (by omega) (by omega) hD.clean
  obtain ⟨v,hv,hv'⟩ := force_next D hn hm hL (by omega) (by omega) (by omega) (by omega)
    hd hgap hc hP hT hb heq hy hw h2
  have hvd : L*h*d = L*m*n*v := by rw [heq,hv,← mul_assoc]
  have hh' : s = n-1 := by omega
  rw [hh'] at hb
  exact three_cover hd0 hgap hL (by omega) (by omega) hc hy hz h3 hb hvd hv'
    (by omega) D.clean

/-- Induction step for every row width at least 34. -/
theorem large_clean (D : Data u a H) (D₁ : Data s (row u n a H) G)
    (hclean : Clean (m-1) (row s m (row u n a H) G))
    (hw : 34 ≤ L) (hm : m = L/2+1) (hs : s = m/2)
    (hn : n = s+1) (hu : u = n/2) :
    Clean (L-1) (row (m-1) L (row s m (row u n a H) G) (nextSpare s m (row u n a H))) := by
  have DM := D₁.next (by omega : s < m) hclean
  have hmark : Marked (m-1) (row s m (row u n a H) G) (nextSpare s m (row u n a H)) := by
    apply mark_from_fixed (b := s) (A := row u n a H) (B := G) (by omega) _ DM
    rw [Nat.sub_add_cancel (by omega)]
  intro i d t hd hdL ht hb
  obtain ⟨hgd,hco,hdiv⟩ := restrict_step DM (by omega) (by omega) (fun _ => hmark)
    hd (by omega) ht hb
  obtain ⟨h,rfl⟩ := hdiv
  have hh : 0 < h := Nat.pos_of_mul_pos_left ht
  have al := second_alignment D₁ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hco hh hclean hb
  obtain ⟨hl,hc,hc',hp⟩ := aligned_residual D₁ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd (by omega) hh hclean hb al
  obtain ⟨T,he⟩ := al
  have R : RangeData L m d := ⟨by omega,by omega,by omega,hl,by omega,hc,hc',by omega⟩
  exact exclude_aligned D D₁ (by omega) (by omega) hs hn hu R hh he hb

end StepRows

/- BackInterval -/

namespace StepRows

variable {x a : ℕ → ℕ} {N i d t T f b g e lo hi cut : ℕ}

/-- A copy indexed from the right end of its available child window. -/
def Back (x a : ℕ → ℕ) (N e : ℕ) : Prop :=
  ∀ y, e ≤ N*y → x (N*y-e) = a y

def Reach (x a : ℕ → ℕ) (N d i y e : ℕ) : Prop :=
  Back x a N e ∧ i+e ≡ N*y [MOD d]

lemma Reach.eq {y : ℕ} (h : Reach x a N d i y e)
    (hs : Block x i d t) (he : t*d = N*T)
    (hl : i+e ≤ N*y) (hr : N*y < i+e+N*T) : a y = a (y+T) := by
  have hh := sample_shift (z := N*y) hs hl (by rw [he]; exact hr) h.2
  rw [he,← Nat.mul_add,h.1 y (by omega),h.1 (y+T) (by rw [Nat.mul_add]; omega)] at hh
  exact hh

/-- For smaller widths we allow the two bands to miss each other by a
whole step. Choose the first possible large-offset hit as the start. -/
theorem backward_interval
    (hs : Block x i d t) (he : t*d = N*T) (hN : 0 < N) (hT : 0 < T)
    (hf : 0 < f) (hfT : f ∣ T) (hfg : f ≤ g)
    (hspan : hi ≤ lo+N*T)
    (hc : ∀ y, y ≡ b [MOD f] →
      (∃ e, lo ≤ e ∧ e ≤ cut+N*f ∧ e ≤ hi ∧ Reach x a N d i y e) ∧
      (∃ e, lo ≤ e ∧ cut ≤ e ∧ e ≤ hi ∧ Reach x a N d i y e))
    (ha : Clean g a) : False := by
  classical
  let good (y : ℕ) := y ≡ b [MOD f] ∧
    ∃ e, lo ≤ e ∧ cut ≤ e ∧ e ≤ hi ∧ Reach x a N d i y e ∧ i+e ≤ N*y
  have ex : ∃ y, good y := by
    obtain ⟨w,_,hw⟩ := offset_in_class (i+hi) b hf
    obtain ⟨e,h1,h2,h3,hr⟩ := (hc _ hw).2
    have hlt := Nat.mul_le_mul_right (i+hi+w) (show 1 ≤ N from hN)
    rw [one_mul] at hlt
    exact ⟨_,hw,e,h1,h2,h3,hr,by omega⟩
  let start := Nat.find ex
  obtain ⟨hstart,e0,hl0,hc0,hh0,hr0,he0⟩ := (show good start from Nat.find_spec ex)
  obtain ⟨q,hq⟩ := hfT
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left (by rwa [← hq] : 0 < f*q)
  apply ha start f q hf hfg hq0
  intro j hj
  rw [Nat.add_mul,← add_assoc,mul_comm q f,← hq]
  let y := start+j*f
  change a y = a (y+T)
  have hy : y ≡ b [MOD f] := by
    dsimp [y]; simpa [Nat.ModEq] using hstart
  have hy' : y < start+T := by
    have := Nat.mul_lt_mul_of_pos_right hj hf
    dsimp [y]
    rw [hq,mul_comm f q]; omega
  obtain ⟨⟨e,hl,hc',hh,hr⟩,⟨e',hl',hc'',hh',hr'⟩⟩ := hc _ hy
  have ur : N*y < i+e'+N*T := by
    by_contra! hn
    have hTy : T ≤ y := by
      apply Nat.le_of_mul_le_mul_left _ hN
      omega
    have eq : y = (y-T)+T := (Nat.sub_add_cancel hTy).symm
    have hm : y-T ≡ b [MOD f] := by
      have hmod : y ≡ y-T [MOD f] := by
        conv_lhs => rw [eq,hq]
        simp [Nat.ModEq,hq]
      exact hmod.symm.trans hy
    have hm' : N*y ≡ N*(y-T) [MOD d] := by
      rw [show N*y = N*(y-T)+N*T by rw [← Nat.mul_add, Nat.sub_add_cancel hTy]]
      rw [← he]; simp [Nat.ModEq]
    have eq' : N*y = N*(y-T)+N*T := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hTy]
    have hgood : good (y-T) :=
      ⟨hm,e',hl',hc'',hh',⟨hr'.1,hr'.2.trans hm'⟩,by omega⟩
    have : start ≤ y-T := Nat.find_min' ex hgood
    omega
  by_cases hz : j = 0
  · have heq : y = start := by simp [y,hz]
    by_cases hu : N*y < i+e0+N*T
    · rw [heq] at hu ⊢
      exact hr0.eq hs he he0 hu
    exact hr'.eq hs he (by omega) ur
  have hlower : i+e ≤ N*y := by
    have hyf : start+f ≤ y := by
      have := Nat.mul_le_mul_right f (show 1 ≤ j by omega)
      dsimp [y]; omega
    have := Nat.mul_le_mul_left N hyf
    rw [Nat.mul_add] at this
    omega
  by_cases hu : N*y < i+e+N*T
  · exact hr.eq hs he hlower hu
  exact hr'.eq hs he (by omega) ur

end StepRows

/- Layout -/

namespace StepRows

variable {L m i j c : ℕ} {a F : ℕ → ℕ}

/-- At width seven move the last moving column past the three markers.
The rank is the column number before this move. -/
def rankCol (L c : ℕ) :=
  if L = 7 then if c = 6 then 3 else if c ≤ 2 then c else c+1 else c

def backCol (L c : ℕ) :=
  if c = 0 then 0 else L/2+2 - min c (if L = 7 then 3 else L/2+1)

def draw (L : ℕ) (a F : ℕ → ℕ) (z : ℕ) :=
  let c := z%L
  if c = 0 then F (z/L)
  else if rankCol L c ≤ L/2 then a (z/L+(L/2+1-rankCol L c))
  else rankCol L c+1

def reserve (L : ℕ) (a : ℕ → ℕ) (z : ℕ) :=
  a (z/L+backCol L (z%L))

lemma draw_eq (hl : L ≠ 7) : draw L a F = row (L/2) L a F := by
  funext z
  simp [draw,rankCol,hl,row]

lemma reserve_eq (hl : L ≠ 7) : reserve L a = nextSpare (L/2) L a := by
  funext z
  simp [reserve,backCol,hl,nextSpare,nextOffset]

lemma rank_range (_hl : 3 ≤ L) (hc : c < L) :
    rankCol L c < L ∧ (rankCol L c = 0 ↔ c = 0) := by
  unfold rankCol
  split_ifs <;> constructor
  all_goals first | omega | (constructor <;> intro <;> first | contradiction | omega)

lemma rank_inj (hc : i < L) (hj : j < L) (he : rankCol L i = rankCol L j) :
    i = j := by
  unfold rankCol at he
  split_ifs at he <;> omega

lemma draw_bounded (hL : 3 ≤ L) (D : Data (L/2) a F) (z : ℕ) : draw L a F z < L+1 := by
  have hh := (rank_range hL (Nat.mod_lt z (by omega))).1
  unfold draw
  dsimp only
  split
  · exact (D.spare _).trans_le (by omega)
  split
  · exact (D.bounded _).trans_le (by omega)
  omega

lemma draw_marker (hL : 3 ≤ L) (D : Data (L/2) a F)
    (hc : L/2 < rankCol L (i%L)) (h : draw L a F i = draw L a F j) :
    i%L = j%L := by
  have h1 := Nat.mod_lt i (show 0 < L by omega)
  have h2 := Nat.mod_lt j (show 0 < L by omega)
  have hn : i%L ≠ 0 := by have := (rank_range hL h1).2; omega
  have a1 := D.spare (j/L)
  have a2 := D.bounded (j/L+(L/2+1-rankCol L (j%L)))
  unfold draw at h
  dsimp only at h
  rw [if_neg hn,if_neg (by omega : ¬ rankCol L (i%L) ≤ L/2)] at h
  apply rank_inj h1 h2
  split_ifs at h <;> omega

lemma seven_left (D : Data 3 a F) (i v : ℕ) (hv : v ≤ 6) :
    reserve 7 a i ≠ draw 7 a F (i+v) := by
  let c := i%7
  let r := i/7
  let c' := (i+v)%7
  let r' := (i+v)/7
  have hx : c < 7 ∧ c' < 7 := by dsimp [c,c']; omega
  have step : (r' = r ∧ c ≤ c') ∨ (r' = r+1 ∧ c' < c) := by
    dsimp [r,r',c,c']; omega
  have hf : c' = 0 → r' ≤ r+backCol 7 c ∧ r+backCol 7 c ≤ r'+3 := by
    intro hh
    norm_num [backCol]
    split_ifs <;> omega
  have ha : c' ≠ 0 → rankCol 7 c' ≤ 3 →
      (r+backCol 7 c < r'+(4-rankCol 7 c') ∧ r'+(4-rankCol 7 c') ≤ r+backCol 7 c+3) ∨
      (r'+(4-rankCol 7 c') < r+backCol 7 c ∧ r+backCol 7 c ≤ r'+(4-rankCol 7 c')+3) := by
    intro h1 h2
    norm_num [backCol,rankCol] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega
  change a (r+backCol 7 c) ≠
    if c' = 0 then F r' else if rankCol 7 c' ≤ 3 then a (r'+(4-rankCol 7 c')) else rankCol 7 c'+1
  split
  · rename_i hz
    have := hf hz
    have h := D.left r' (r+backCol 7 c-r') (by omega)
    rw [Nat.add_sub_of_le this.1] at h
    exact h.symm
  rename_i hn
  split
  · rename_i hu
    rcases ha hn hu with h|h
    · exact D.apart h.1 h.2
    exact (D.apart h.1 h.2).symm
  have := D.bounded (r+backCol 7 c)
  omega

lemma draw_data (hL : 3 ≤ L) (D : Data (L/2) a F)
    (hs : Clean (L-1) (draw L a F)) : Data (L-1) (draw L a F) (reserve L a) := by
  by_cases h : L = 7
  · subst L
    refine ⟨fun z => (draw_bounded hL D z).trans_le le_rfl,?_,seven_left D,hs⟩
    intro z
    exact (D.bounded _).trans_le (by decide)
  rw [draw_eq h] at hs ⊢
  rw [reserve_eq h]
  exact D.next (by omega) hs

lemma marked_draw (hL : 3 ≤ L) (D : Data (L/2) a F) :
    Marked (L-1) (draw L a F) (reserve L a) := by
  let k := if L = 7 then 3 else L/2+1
  have hk : k < L ∧ L/2 < rankCol L k := by
    unfold rankCol
    dsimp [k]
    split_ifs <;> omega
  intro r
  obtain ⟨v,hv,hv'⟩ := offset_in_class r k (by omega : 0 < L)
  refine ⟨v,by omega,fun j => ?_⟩
  have he : (r+v)%L = k := Eq.trans hv' (Nat.mod_eq_of_lt hk.1)
  have hn : k ≠ 0 := by dsimp [k]; split <;> omega
  unfold draw reserve
  dsimp only
  rw [he,if_neg hn,if_neg (by omega : ¬ rankCol L k ≤ L/2)]
  have := D.bounded (j/L+backCol L (j%L))
  omega

end StepRows

/- Seven -/

namespace StepRows

variable {L i j d t : ℕ} {a F : ℕ → ℕ}

section
variable {x : ℕ → ℕ}

/-- An occurrence of a symbol identifying its column forces alignment.
Without alignment the offending square ends before that occurrence. -/
lemma marker_bound (hs : Block x i d t) (hn : ¬ L ∣ t*d)
    (hc : ∀ z, x z = x (i+j*d) → z ≡ i+j*d [MOD L]) :
    2*t ≤ j := by
  have impossible (v : ℕ) (hv : v < t) (he : v = j ∨ v+t = j) : False := by
    have hm : i+(v+t)*d ≡ i+v*d [MOD L] := by
      rcases he with h|h
      · subst j
        exact hc _ (hs v hv).symm
      subst j
      exact (hc _ (hs v hv)).symm
    rw [Nat.add_mul,← add_assoc] at hm
    apply hn
    apply Nat.dvd_of_mod_eq_zero
    have hzero : i+v*d+t*d ≡ i+v*d+0 [MOD L] := by rw [add_zero]; exact hm
    have hzero' := hzero.add_left_cancel' (i+v*d)
    simpa [Nat.ModEq] using hzero'
  by_contra! hj
  by_cases h : j < t
  · exact impossible j h (Or.inl rfl)
  exact impossible (j-t) (by omega) (Or.inr (by omega))

end

lemma draw_live (hL : 3 ≤ L) (D : Data (L/2) a F) (hs : Block (draw L a F) i d t)
    (hn : ¬ L ∣ t*d) (j : ℕ) (hj : j < 2*t) : rankCol L ((i+j*d)%L) ≤ L/2 := by
  by_contra! hf
  apply (not_le.mpr hj)
  apply marker_bound hs hn
  intro z hz
  exact (draw_marker hL D hf hz.symm).symm

lemma seven_apart (D : Data 3 a F) (hij : i < j) (hji : j < i+7) :
    draw 7 a F i ≠ draw 7 a F j := by
  intro h
  have hm : i%7 ≠ j%7 := by omega
  have hi : rankCol 7 (i%7) ≤ 3 := by
    by_contra! ht
    exact hm (draw_marker (by decide) D ht h)
  have hj : rankCol 7 (j%7) ≤ 3 := by
    by_contra! ht
    exact hm (draw_marker (by decide) D ht h.symm).symm
  have hv (k : ℕ) (hk : rankCol 7 (k%7) ≤ 3) :
      k%7 = 0 ∧ rankCol 7 (k%7) = 0 ∨
      k%7 = 1 ∧ rankCol 7 (k%7) = 1 ∨
      k%7 = 2 ∧ rankCol 7 (k%7) = 2 ∨
      k%7 = 6 ∧ rankCol 7 (k%7) = 3 := by
    unfold rankCol at hk ⊢
    split_ifs at hk ⊢ <;> omega
  have hi' := hv _ hi
  have hj' := hv _ hj
  change (if i%7 = 0 then F (i/7) else if rankCol 7 (i%7) ≤ 3 then
      a (i/7+(4-rankCol 7 (i%7))) else rankCol 7 (i%7)+1) =
    (if j%7 = 0 then F (j/7) else if rankCol 7 (j%7) ≤ 3 then
      a (j/7+(4-rankCol 7 (j%7))) else rankCol 7 (j%7)+1) at h
  rw [if_pos hi,if_pos hj] at h
  by_cases h0 : i%7 = 0
  · rw [if_pos h0,if_neg (by omega : j%7 ≠ 0)] at h
    have hr : j/7 = i/7 := by omega
    rw [hr] at h
    exact D.left _ _ (by omega) h
  rw [if_neg h0] at h
  by_cases h1 : j%7 = 0
  · rw [if_pos h1] at h
    have hr : i/7 + (4-rankCol 7 (i%7)) = j/7+(3-rankCol 7 (i%7)) := by omega
    rw [hr] at h
    exact D.left _ _ (by omega) h.symm
  rw [if_neg h1] at h
  by_cases he : j/7 = i/7
  · exact D.apart (x := j/7+(4-rankCol 7 (j%7))) (y := i/7+(4-rankCol 7 (i%7)))
      (by omega) (by omega) h.symm
  exact D.apart (x := i/7+(4-rankCol 7 (i%7))) (y := j/7+(4-rankCol 7 (j%7)))
    (by omega) (by omega) h

lemma seven_pattern : ∀ c d : Fin 7, 0 < d.val →
    (∀ j : Fin 4, rankCol 7 ((c.val+j.val*d.val)%7) ≤ 3) →
      (d.val = 1 ∨ d.val = 6 ∧ c.val = 2) ∧
      3 < rankCol 7 ((c.val+4*d.val)%7) := by decide

lemma seven_aligned (D : Data 3 a F) (hd : 0 < d) (hd' : d < 7) (ht : 0 < t)
    (hs : Block (draw 7 a F) i d t) : 7 ∣ t*d := by
  by_contra hn
  have eq := hs 0 ht
  simp only [zero_mul,add_zero,zero_add] at eq
  have hi : 7 ≤ t*d := by
    by_contra! hl
    exact seven_apart D (by have := Nat.mul_pos ht hd; omega) (by omega) eq
  have ht' : 2 ≤ t := by
    by_contra! h
    rw [show t = 1 by omega,one_mul] at hi
    omega
  have live' (j : ℕ) (hj : j < 2*t) : rankCol 7 ((i%7+j*d)%7) ≤ 3 := by
    rw [Nat.mod_add_mod]
    exact draw_live (by decide) D hs hn j hj
  obtain ⟨ha,hb⟩ := seven_pattern ⟨i%7,by omega⟩ ⟨d,hd'⟩ hd
    (fun j => live' j (by omega))
  have ht2 : t = 2 := by
    by_contra! hu
    exact (not_le.mpr hb) (live' 4 (by omega))
  change d = 1 ∨ d = 6 ∧ i%7 = 2 at ha
  subst t
  rcases ha with rfl|⟨rfl,hc⟩
  · omega
  have he : i+2*6 = 7*(i/7+2) := by omega
  unfold draw at eq
  simp only [he,hc,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0 < 7)] at eq
  have hh : a (i/7+2) = F (i/7+2) := eq
  exact D.left _ 0 (by decide) (by simpa using hh.symm)

end StepRows

/- Shape -/

namespace StepRows

/-- A drawn word, with square-freeness already established for its
descendants. Nothing about repetitions in the root is assumed. -/
inductive Shape : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop where
  | base {F} : Data 1 ternary F → Shape 2 ternary F
  | step {L a F} : 3 ≤ L → Shape (L/2+1) a F → Data (L/2) a F →
      Shape L (draw L a F) (reserve L a)

variable {x F a G : ℕ → ℕ} {L k i z t : ℕ}

lemma Shape.children (S : Shape L x F) (hl : 3 ≤ L) :
    ∃ a G, Shape (L/2+1) a G ∧ Data (L/2) a G ∧
      x = draw L a G ∧ F = reserve L a := by
  cases S with
  | base => omega
  | step _ S D => exact ⟨_,_,S,D,rfl,rfl⟩

lemma Shape.marked (S : Shape L x F) (hl : 3 ≤ L) : Marked (L-1) x F := by
  obtain ⟨a,G,_,D,rfl,rfl⟩ := S.children hl
  exact marked_draw hl D

def readLetter (x F : ℕ → ℕ) (sp : Bool) : ℕ → ℕ := if sp then F else x

def lower (L : ℕ) (sp : Bool) (z : ℕ) : Option (Bool × ℕ) :=
  let c := z%L
  if sp then some (false,z/L+backCol L c)
  else if c = 0 then some (true,z/L)
  else if rankCol L c ≤ L/2 then some (false,z/L+(L/2+1-rankCol L c))
  else none

def width : ℕ → ℕ → ℕ
  | L, 0 => L
  | L, k+1 => width (L/2+1) k

def scale : ℕ → ℕ → ℕ
  | _, 0 => 1
  | L, k+1 => L * scale (L/2+1) k

def room : ℕ → ℕ → Bool
  | _, 0 => true
  | L, k+1 => decide (3 ≤ L) && room (L/2+1) k

def tracePos : ℕ → ℕ → Bool → ℕ → Option (Bool × ℕ)
  | _, 0, sp, z => some (sp,z)
  | L, k+1, sp, z =>
    match lower L sp z with
    | none => none
    | some (tag,val) => tracePos (L/2+1) k tag val

lemma lower_sound (hL : 0 < L) {sp tag : Bool}
    (h : lower L sp i = some (tag,z)) (j : ℕ) :
    readLetter (draw L a G) (reserve L a) sp (i+L*j) =
      readLetter a G tag (z+j) := by
  cases sp
  · simp only [lower,Bool.false_eq_true,if_false] at h
    change draw L a G (i+L*j) = _
    unfold draw
    dsimp only
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL]
    split_ifs at h ⊢ <;> simp_all only [Option.some.injEq,Prod.mk.injEq,
      readLetter,if_true]
    rw [add_right_comm,h.2,← h.1]
    rfl
  simp only [lower,if_true,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  change reserve L a (i+L*j) = a _
  unfold reserve
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hL,add_right_comm]

lemma scale_pos (h : room L k = true) : 0 < scale L k := by
  induction k generalizing L with
  | zero => simp [scale]
  | succ k ih =>
    simp only [room,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [scale]
    exact Nat.mul_pos (by omega) (ih h.2)

def Descends (L k : ℕ) (x F a G : ℕ → ℕ) :=
  ∀ sp i tag z, tracePos L k sp i = some (tag,z) → ∀ j,
    readLetter x F sp (i+scale L k*j) = readLetter a G tag (z+j)

lemma Shape.descend (S : Shape L x F) (h : room L k = true) :
    ∃ a G, Shape (width L k) a G ∧ (0 < k → Data (width L k-1) a G) ∧
      Descends L k x F a G := by
  induction k generalizing L x F with
  | zero =>
    refine ⟨x,F,S,by omega,?_⟩
    intro sp i tag z he j
    simp only [tracePos,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [scale]
  | succ k ih =>
    simp only [room,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨b,H,S',D,rfl,rfl⟩ := S.children h.1
    obtain ⟨c,I,T,D',pass⟩ := ih S' h.2
    have data : Data (width (L/2+1) k-1) c I := by
      by_cases hk : 0 < k
      · exact D' hk
      have hk0 : k = 0 := by omega
      subst k
      have e0 (z : ℕ) : b z = c z := by
        have he := pass false z false z rfl 0
        simpa [readLetter] using he
      have e1 (z : ℕ) : H z = I z := by
        have he := pass true z true z rfl 0
        simpa [readLetter] using he
      rw [← funext e0,← funext e1]
      exact D
    refine ⟨c,I,T,fun _ => data,?_⟩
    intro sp i tag z he j
    rw [tracePos] at he
    cases hh : lower L sp i with
    | none => simp [hh] at he
    | some v =>
      obtain ⟨s,y⟩ := v
      rw [hh] at he
      rw [scale,mul_assoc,lower_sound (by omega) hh]
      exact pass s y tag z he j

end StepRows

/- Certificates -/

namespace StepRows

variable {L k i d y z N m t f p T e : ℕ} {x F a G : ℕ → ℕ}

lemma period_dvd (hN : 0 < N) (he : t*d = N*T) : d/N.gcd d ∣ T := by
  let b := N.gcd d
  let q := N/b
  let r := d/b
  have hb : 0 < b := Nat.gcd_pos_of_pos_left _ hN
  have heq : q*b = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N d)
  have her : r*b = d := Nat.div_mul_cancel (Nat.gcd_dvd_right N d)
  have hcop : q.Coprime r := Nat.coprime_div_gcd_div_gcd hb
  have hmul : q*T = t*r := by
    apply Nat.eq_of_mul_eq_mul_right hb
    calc
      _ = q*b*T := by ring
      _ = t*(r*b) := by rw [heq,her,he]
      _ = _ := by ring
  exact hcop.symm.dvd_of_dvd_mul_left (show r ∣ q*T by rw [hmul]; exact dvd_mul_left _ _)

lemma pass_class {b : ℕ} (hf : p ∣ N*f) (h : y ≡ b [MOD f]) :
    N*y ≡ N*b [MOD p] := by
  apply Nat.ModEq.of_dvd hf
  exact Nat.ModEq.mul_left' N h

def supported (L k e : ℕ) :=
  let N := scale L k
  let b := (e+N-1)/N
  tracePos L k false (N*b-e) == some (false,b)

lemma support_sound (pass : Descends L k x F a G) (hn : 0 < scale L k)
    (h : supported L k e = true) : Back x a (scale L k) e := by
  let N := scale L k
  let b := (e+N-1)/N
  have hN : 0 < N := hn
  have he : tracePos L k false (N*b-e) = some (false,b) := eq_of_beq h
  have h1 : e ≤ N*b := by
    have hx := Nat.div_add_mod (e+N-1) N
    have ht := Nat.mod_lt (e+N-1) hN
    dsimp [b]; omega
  intro y hy
  change e ≤ N*y at hy
  have h2 : b ≤ y := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hN).mpr
    rw [Nat.succ_mul,mul_comm y N]; omega
  have hz := pass _ _ _ _ he (y-b)
  have h3 : N*b-e+N*(y-b) = N*y-e := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left N h2
    omega
  change x (N*b-e+N*(y-b)) = a (b+(y-b)) at hz
  rw [h3,Nat.add_sub_of_le h2] at hz
  exact hz

/-- A residue class of suitable offsets and the two overlapping or
nearly adjacent intervals used to cover it. -/
structure Bucket where
  residue : ℕ
  low : ℕ
  cut : ℕ
  offsets : List ℕ

def bucketOK (L k d f p : ℕ) (b : Bucket) :=
  let N := scale L k
  let r := d/N.gcd d
  b.offsets.all (fun e => b.low ≤ e && e ≤ b.low+N*r && supported L k e) &&
    allNat (d/d.gcd p) fun j =>
      let z := (b.residue+p*(j+1))%d
      (b.offsets.any fun e => e%d == z && e ≤ b.cut+N*f) &&
        (b.offsets.any fun e => e%d == z && b.cut ≤ e)

def arcOK (L k d f : ℕ) (bs : List Bucket) :=
  let N := scale L k
  let p := d.gcd (N*f)
  let g := p.gcd N
  0 < f && f < width L k && decide (f ∣ d/N.gcd d) &&
    bs.all (bucketOK L k d f p) &&
      allNat g fun i => bs.any fun b => (i+b.residue)%g == 0

lemma bucket_sound {b : Bucket}
    (pass : Descends L k x F a G) (hn : 0 < scale L k) (hd : 0 < d)
    (hb : bucketOK L k d f p b = true)
    (hy : i+b.residue ≡ scale L k*y [MOD p]) (hp : p ∣ d) :
    let N := scale L k
    let hi := b.low+N*(d/N.gcd d)
    (∃ e, b.low ≤ e ∧ e ≤ b.cut+N*f ∧ e ≤ hi ∧ Reach x a N d i y e) ∧
    (∃ e, b.low ≤ e ∧ b.cut ≤ e ∧ e ≤ hi ∧ Reach x a N d i y e) := by
  let N := scale L k
  have hg : d.gcd p = p := Nat.gcd_eq_right hp
  obtain ⟨j,hj,hj',hm⟩ := linear_window (m := p) hd
    (show i+b.residue ≡ N*y [MOD d.gcd p] by rw [hg]; exact hy) 0
  have hj0 : j-1 < d/d.gcd p := by omega
  unfold bucketOK at hb
  dsimp only at hb
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hb
  have he := allNat_spec hc hj0
  rw [Nat.sub_add_cancel hj] at he
  have choice (e : ℕ) (hem : e ∈ b.offsets) (hz : e%d = (b.residue+p*j)%d) :
      b.low ≤ e ∧ e ≤ b.low+N*(d/N.gcd d) ∧ Reach x a N d i y e := by
    have h := List.all_eq_true.mp hs e hem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hh : e ≡ b.residue+p*j [MOD d] := hz
    rw [add_assoc] at hm
    exact ⟨h.1.1,h.1.2,support_sound pass hn h.2,(hh.add_left i).trans hm⟩
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨e,hem,hz,ht⟩,⟨e',hem',hz',ht'⟩⟩ := he
  obtain ⟨h1,h2,h3⟩ := choice e hem hz
  obtain ⟨h4,h5,h6⟩ := choice e' hem' hz'
  exact ⟨⟨e,h1,ht,h2,h3⟩,⟨e',h4,ht',h5,h6⟩⟩

lemma arc_sound {bs : List Bucket}
    (hs : Block x i d t) (hd : 0 < d) (ht : 0 < t)
    (he : t*d = scale L k*T) (hr : room L k = true)
    (pass : Descends L k x F a G) (ha : Clean (width L k-1) a)
    (h : arcOK L k d f bs = true) : False := by
  let N := scale L k
  let p := d.gcd (N*f)
  let g := p.gcd N
  let r := d/N.gcd d
  have hn : 0 < N := scale_pos hr
  have hp : 0 < p := Nat.gcd_pos_of_pos_left _ hd
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  unfold arcOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hf,hf'⟩,hfr⟩,hall⟩,hc⟩ := h
  have hh := allNat_spec hc (Nat.mod_lt i hg)
  obtain ⟨b,hb,hz⟩ := List.any_eq_true.mp hh
  have hbase : 0 ≡ i+b.residue [MOD p.gcd N] := by
    change ((i%g+b.residue)%g == 0) = true at hz
    rw [beq_iff_eq,Nat.mod_add_mod] at hz
    exact (show i+b.residue ≡ 0 [MOD g] by simpa [Nat.ModEq] using hz).symm
  obtain ⟨z,_,_,h0⟩ := linear_window hp hbase 0
  rw [zero_add] at h0
  have hT : 0 < T := Nat.pos_of_mul_pos_left (he ▸ Nat.mul_pos ht hd : 0 < N*T)
  have hdv : r ∣ T := period_dvd hn he
  apply backward_interval (b := z) (lo := b.low) (cut := b.cut) (hi := b.low+N*r)
    hs he hn hT hf (dvd_trans hfr hdv) (by omega) _ _ ha
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left N (Nat.le_of_dvd hT hdv)) _
  intro y hy
  have h1 := pass_class (N := N) (p := p) (Nat.gcd_dvd_right _ _) hy
  exact bucket_sound pass hn hd (hall b hb) (h0.symm.trans h1.symm) (Nat.gcd_dvd_left _ _)

end StepRows

/- Sweeps -/

namespace StepRows

/-- Each one bit represents a position of a marker in a period. -/
def indicator (xs : List ℕ) := xs.foldr (fun p b => (1 <<< p) ||| b) 0

def entire (M : ℕ) := (1 <<< M)-1

def sweep (M d q B : ℕ) : ℕ :=
  Nat.rec 0 (fun _ S => B ||| (((S >>> d) ||| (S <<< (M-d))) &&& entire M)) q

def coversAll (M A : ℕ) := (A &&& entire M) == entire M

variable {M d q i A : ℕ} {xs : List ℕ}

lemma indicator_sound (h : (indicator xs).testBit i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [indicator] at h
  | cons x xs ih =>
    change ((1 <<< x) ||| indicator xs).testBit i = true at h
    simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · simp [h]
    exact List.mem_cons_of_mem _ (ih h)

lemma coversAll_sound (h : coversAll M A = true) (hi : i < M) : A.testBit i = true := by
  have he := congrArg (fun x : ℕ => x.testBit i) (eq_of_beq h)
  simp [entire,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi] at he
  exact he

/-- Circular shifts account for starts close to either end of a row. -/
lemma sweep_sound (hd : d ≤ M)
    (h : (sweep M d q (indicator xs)).testBit i = true) :
    ∃ j < q, ∃ p ∈ xs, i+j*d ≡ p [MOD M] := by
  induction q generalizing i with
  | zero => simp [sweep] at h
  | succ q ih =>
    let S := sweep M d q (indicator xs)
    change (indicator xs ||| (((S >>> d) ||| (S <<< (M-d))) &&& entire M)).testBit i =
      true at h
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,_⟩
    · exact ⟨0,by omega,i,indicator_sound h,by simp [Nat.ModEq]⟩
    obtain ⟨l,hl,hmod⟩ : ∃ l, S.testBit l = true ∧ i+d ≡ l [MOD M] := by
      rcases h with h|⟨h,h'⟩
      · exact ⟨d+i,h,by rw [add_comm]⟩
      refine ⟨i-(M-d),h',?_⟩
      rw [show i+d = i-(M-d)+M by omega]
      simp [Nat.ModEq]
    obtain ⟨j,hj,p,hp,hpi⟩ := ih hl
    refine ⟨j+1,by omega,p,hp,?_⟩
    rw [Nat.succ_mul,add_comm (j*d),← add_assoc]
    exact (hmod.add_right _).trans hpi

end StepRows

/- Hits -/

namespace StepRows

variable {x F a G : ℕ → ℕ} {L k z u y T d t i j p q l N : ℕ}

lemma pair_hit (hs : Block x i d t) (he : t*d = N*T) (hj : j < 2*t) :
    ∃ z, x z = x (z+N*T) ∧ (i+j*d = z ∨ i+j*d = z+N*T) := by
  by_cases h : j < t
  · refine ⟨i+j*d,?_,Or.inl rfl⟩
    simpa only [Nat.add_mul,he,← add_assoc] using hs j h
  have ha : i+j*d = i+(j-t)*d+N*T := by
    rw [← he,add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  refine ⟨i+(j-t)*d,?_,Or.inr ha⟩
  simpa only [Nat.add_mul,he,← add_assoc] using hs (j-t) (by omega)

/-- A visit to a specified position modulo the product of the widths
finds its partner in the same copy of the descendant. -/
lemma trace_pair {tag : Bool} (pass : Descends L k x F a G)
    (hp : tracePos L k false (p%scale L k) = some (tag,y))
    (he : x z = x (z+scale L k*T)) (hu : u = z ∨ u = z+scale L k*T)
    (hmod : u ≡ p [MOD scale L k*l]) :
    readLetter a G tag (y+z/scale L k) = readLetter a G tag (y+z/scale L k+T) ∧
    (y+u/scale L k)%l = (y+p/scale L k)%l := by
  let N := scale L k
  have h1 : z%N = p%N := by
    have h2 : u%N = p%N := hmod.of_dvd (dvd_mul_right _ _)
    rw [← h2]
    rcases hu with rfl|rfl
    · rfl
    rw [Nat.add_mul_mod_self_left]
  have h3 : u/N ≡ p/N [MOD l] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self p]
    exact congrArg (· / N) hmod
  refine ⟨?_,h3.add_left _⟩
  have h4 := pass false _ tag y hp (z/N)
  have h5 := pass false _ tag y hp (z/N+T)
  change x (p%N+N*(z/N)) = _ at h4
  change x (p%N+N*(z/N+T)) = _ at h5
  rw [← h1,Nat.mod_add_div] at h4
  rw [← h1,Nat.mul_add,← add_assoc,Nat.mod_add_div,← add_assoc y] at h5
  exact h4.symm.trans (he.trans h5)

def lockAt (L k : ℕ) (tag : Bool) (p : ℕ) : Bool :=
  let N := scale L k
  let l := width L k
  match tracePos L k false (p%N) with
  | some (b,y) =>
    let c := (y+p/N)%l
    b == tag && (if tag then c == l-1 else decide (l/2 < rankCol l c))
  | none => false

lemma marker_hit (S : Shape (width L k) a G) (hl : 3 ≤ width L k)
    (hN : 0 < scale L k) (pass : Descends L k x F a G)
    (hs : Block x i d t) (he : t*d = scale L k*T) (hj : j < 2*t)
    (hmod : i+j*d ≡ p [MOD scale L k*width L k])
    (h : lockAt L k false p = true) : width L k ∣ T := by
  obtain ⟨z,hz,hu⟩ := pair_hit hs he hj
  unfold lockAt at h
  dsimp only at h
  split at h
  · rename_i tag y hp
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.false_eq_true,if_false,
      decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨heq,hc⟩ := trace_pair pass hp hz hu hmod
    rw [← hc] at h
    obtain ⟨b,H,_,D,rfl,rfl⟩ := S.children hl
    let w := y+z/scale L k
    have hm : w ≡ w+T [MOD width L k] := by
      rcases hu with hu|hu
      · rw [hu] at h
        exact draw_marker hl D h heq
      rw [hu,Nat.add_mul_div_left _ _ hN,← add_assoc] at h
      exact (draw_marker hl D h heq.symm).symm
    exact Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_left_cancel' w (by simpa using hm.symm))
  contradiction

lemma spare_edge (S : Shape l a G) (hl : 3 ≤ l) (h7 : l ≠ 7)
    (hu : u%l = l-1) : G u ≠ G (u+(l+1)) := by
  obtain ⟨b,H,_,D,rfl,rfl⟩ := S.children hl
  have h0 : 0 < l := by omega
  have h1 : u+(l+1) = l*(u/l+2) := by
    have := Nat.div_add_mod u l
    rw [Nat.mul_add]; omega
  have h2 : backCol l (l-1) = 1 := by
    simp only [backCol,if_neg h7,if_neg (by omega : l-1 ≠ 0)]
    omega
  unfold reserve
  rw [hu,h2,h1,Nat.mul_div_cancel_left _ h0,Nat.mul_mod_right]
  exact D.apart (by simp [backCol]) (by simp [backCol]; omega)

lemma edge_hit (S : Shape (width L k) a G) (hl : 3 ≤ width L k)
    (h7 : width L k ≠ 7) (pass : Descends L k x F a G)
    (hs : Block x i d t) (he : t*d = scale L k*(width L k+1)) (hj : j < t)
    (hmod : i+j*d ≡ p [MOD scale L k*width L k])
    (h : lockAt L k true p = true) : False := by
  have hz : x (i+j*d) = x (i+j*d+scale L k*(width L k+1)) := by
    simpa only [Nat.add_mul,he,← add_assoc] using hs j hj
  unfold lockAt at h
  dsimp only at h
  split at h
  · rename_i tag y hp
    simp only [Bool.and_eq_true,beq_iff_eq,if_true] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨heq,hc⟩ := trace_pair pass hp hz (Or.inl rfl) hmod
    exact spare_edge S hl h7 (hc.trans h) heq
  contradiction

end StepRows

/- Locks -/

namespace StepRows

variable {x F a G : ℕ → ℕ} {L k T d t i N M q : ℕ}

/-- At the least possible multiple of the already known period, some
phases may need a missing-letter check in place of a fixed marker. -/
structure Lock where
  markers : List ℕ
  edges : List ℕ

def lockOK (L k d : ℕ) (w : Lock) :=
  let N := scale L k
  let l := width L k
  let M := N*l
  let r := d/N.gcd d
  let q := N/N.gcd d
  let A := indicator w.markers
  let B := indicator w.edges
  decide (l ∣ r) ||
    (3 ≤ l && d ≤ M && w.markers.all (lockAt L k false) &&
    (coversAll M (sweep M d (2*q) A) ||
      (r == l+1 && decide (l ≠ 7) && w.edges.all (lockAt L k true) &&
        coversAll M (sweep M d (4*q) A) &&
        coversAll M ((sweep M d (2*q) A) ||| (sweep M d q B)))))

lemma period_cases (hn : 0 < N) (hd : 0 < d) (ht : 0 < t) (he : t*d = N*T) :
    2*(N/N.gcd d) ≤ t ∨ (t = N/N.gcd d ∧ T = d/N.gcd d) := by
  have hdv : N/N.gcd d ∣ t := by
    rw [Nat.gcd_comm]
    exact period_dvd hd (show T*N = d*t by rw [mul_comm,← he,mul_comm])
  have hq := Nat.le_of_dvd ht hdv
  by_cases h : t = N/N.gcd d
  · refine Or.inr ⟨h,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hn
    have hg : 0 < N.gcd d := Nat.gcd_pos_of_pos_left _ hn
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [← he,h,mul_right_comm _ d, Nat.div_mul_cancel (Nat.gcd_dvd_left N d),
      mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right N d)]
  have := Nat.le_of_dvd (by omega : 0 < t-N/N.gcd d) (Nat.dvd_sub hdv (dvd_refl _))
  omega

lemma locate {xs : List ℕ} {P : ℕ → Bool} (hd : d ≤ M)
    (ha : xs.all P = true)
    (h : (sweep M d q (indicator xs)).testBit (i%M) = true) :
    ∃ j < q, ∃ p, i+j*d ≡ p [MOD M] ∧ P p = true := by
  obtain ⟨j,hj,p,hp,hm⟩ := sweep_sound hd h
  exact ⟨j,hj,p,by simpa only [Nat.ModEq,Nat.mod_add_mod] using hm,List.all_eq_true.mp ha p hp⟩

lemma lock_sound {w : Lock} (S : Shape (width L k) a G)
    (hN : 0 < scale L k) (pass : Descends L k x F a G)
    (hs : Block x i d t) (hd : 0 < d) (ht : 0 < t)
    (he : t*d = scale L k*T) (h : lockOK L k d w = true) :
    width L k ∣ T := by
  let N := scale L k
  let l := width L k
  let M := N*l
  let q := N/N.gcd d
  let A := indicator w.markers
  unfold lockOK at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with h|⟨⟨⟨hl,hdM⟩,hm⟩,hh⟩
  · exact dvd_trans h (period_dvd hN he)
  have hi := Nat.mod_lt i (show 0 < M from hd.trans_le hdM)
  have hit {u : ℕ} (hu : u ≤ 2*t) (hc : (sweep M d u A).testBit (i%M) = true) :
      l ∣ T := by
    obtain ⟨j,hj,p,hp,hp'⟩ := locate hdM hm hc
    exact marker_hit S hl hN pass hs he (hj.trans_le hu) hp hp'
  have hcases : 2*q ≤ t ∨ t = q ∧ T = d/N.gcd d := period_cases hN hd ht he
  rcases hh with hc|⟨⟨⟨⟨hr,h7⟩,hb⟩,hc⟩,hc'⟩
  · exact hit (by change 2*q ≤ 2*t; omega) (coversAll_sound hc hi)
  rcases hcases with h2|⟨h1,hT⟩
  · exact hit (by change 4*q ≤ 2*t; omega) (coversAll_sound hc hi)
  have hbit := coversAll_sound hc' hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hbit
  rcases hbit with hbit|hbit
  · exact hit (by change 2*q ≤ 2*t; omega) hbit
  obtain ⟨j,hj,p,hp,hp'⟩ := locate hdM hb hbit
  rw [hT,hr] at he
  exact (edge_hit S hl h7 pass hs he (h1.symm ▸ hj) hp hp').elim

end StepRows

/- Ladder -/

namespace StepRows

variable {x F : ℕ → ℕ} {L k d t i : ℕ}

inductive Certificate where
  | finish (f : ℕ) (buckets : List Bucket)
  | down (lock : Lock) (next : Certificate)

def valid (L d k : ℕ) : Certificate → Bool
  | .finish f bs => room L k && arcOK L k d f bs
  | .down w c => room L k && lockOK L k d w && valid L d (k+1) c

lemma scale_next (L k : ℕ) : scale L (k+1) = scale L k*width L k := by
  induction k generalizing L with
  | zero => simp [scale,width]
  | succ k ih => rw [scale,ih,← mul_assoc]; rfl

lemma valid_sound (S : Shape L x F) (hs : Block x i d t) (hd : 0 < d) (ht : 0 < t)
    (hk : 0 < k) (hal : scale L k ∣ t*d) {c : Certificate} (h : valid L d k c = true) :
    False := by
  induction c generalizing k with
  | finish f bs =>
    obtain ⟨T,he⟩ := hal
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a,G,_,D,pass⟩ := S.descend h.1
    exact arc_sound hs hd ht he h.1 pass (D hk).clean h.2
  | down w c ih =>
    obtain ⟨T,he⟩ := hal
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨a,G,R,_,pass⟩ := S.descend h.1.1
    have ha := lock_sound R (scale_pos h.1.1) pass hs hd ht he h.1.2
    apply ih (by omega : 0 < k+1) _ h.2
    rw [scale_next,he]
    exact Nat.mul_dvd_mul_left _ ha

def verify (L : ℕ) (cs : List (ℕ × Certificate)) : Bool :=
  cs.all (fun p => valid L p.1 1 p.2) &&
    allNat L fun d =>
      !(0 < d && (L == 7 || (L/2 < d && L.gcd d == 1))) ||
        cs.any fun p => p.1 == d

theorem verify_sound (hL : 4 ≤ L) (S : Shape L x F)
    {cs : List (ℕ × Certificate)} (h : verify L cs = true) : Clean (L-1) x := by
  intro i d t hd hd' ht hs
  have hh : L ∣ t*d ∧ (L = 7 ∨ L/2 < d ∧ L.gcd d = 1) := by
    obtain ⟨a,G,R,D,rfl,rfl⟩ := S.children (by omega)
    by_cases h7 : L = 7
    · subst L
      exact ⟨seven_aligned D hd (by omega) ht hs,Or.inl rfl⟩
    rw [draw_eq h7] at hs
    have hm : Marked (L/2) a G := R.marked (by omega)
    obtain ⟨h1,h2,h3⟩ := restrict_step D (by omega) (by omega) (fun _ => hm)
      hd (by omega) ht hs
    exact ⟨dvd_mul_of_dvd_left h3 _,Or.inr ⟨h1,h2⟩⟩
  obtain ⟨hcs,hall⟩ := Bool.and_eq_true_iff.mp h
  have hu := allNat_spec hall (by omega : d < L)
  have hb : (0 < d && (L == 7 || (L/2 < d && L.gcd d == 1))) = true := by
    simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using And.intro hd hh.2
  rw [hb,Bool.not_true,Bool.false_or] at hu
  obtain ⟨⟨e,c⟩,hmem,he⟩ := List.any_eq_true.mp hu
  have he' : e = d := eq_of_beq he
  subst e
  exact valid_sound S hs hd ht (by decide : 0 < 1)
    (by simpa [scale] using hh.1) (List.all_eq_true.mp hcs _ hmem)

end StepRows

/- Tables -/

namespace StepRows

/-- For each surviving step we list the markers required to descend
and the final sets of offsets. All offsets and both coverage conditions
are checked against the word recursion. -/
def tables : ℕ → List (ℕ × Certificate)
  | 4 =>
    [(3,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,4,4,[4]⟩,⟨2,20,20,[20]⟩]))]
  | 5 =>
    [(3,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,13,13,[13]⟩,⟨2,5,5,[5]⟩])),
     (4,.finish 2 [⟨1,3,3,[3,9]⟩])]
  | 6 =>
    [(5,.down ⟨[1,8,15],[]⟩ (.down ⟨[3,12],[]⟩ (.finish 1 [⟨0,3,3,[27,41,54,63,70]⟩])))]
  | 7 =>
    [(1,.finish 1 [⟨0,1,1,[1]⟩]),
     (2,.finish 2 [⟨1,1,1,[1]⟩]),
     (3,.finish 3 [⟨1,1,1,[1]⟩]),
     (4,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,61,61,[61]⟩,⟨2,26,26,[26]⟩,⟨3,7,7,[7]⟩])),
     (5,.down ⟨[1,9,20],[21]⟩ (.down ⟨[6,14],[]⟩ (.finish 1 [⟨0,1,1,[29,40,63,71,82]⟩]))),
     (6,.down ⟨[1,20],[]⟩ (.down ⟨[],[]⟩ (.finish 1 [⟨0,12,12,[12]⟩,⟨1,1,1,[1]⟩,⟨2,20,20,[20]⟩,⟨3,63,63,[63]⟩,⟨4,40,40,[40]⟩,⟨5,29,29,[29]⟩])))]
  | 8 =>
    [(5,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,16,16,[16]⟩,⟨2,37,37,[37]⟩,⟨3,8,8,[8]⟩,⟨4,64,64,[64]⟩])),
     (7,.down ⟨[1,2,10,11],[]⟩ (.down ⟨[4,16,34],[]⟩ (.finish 1 [⟨0,13,13,[44,62,71,88,108,117,126]⟩])))]
  | 9 =>
    [(5,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,86,86,[86]⟩,⟨2,32,32,[32]⟩,⟨3,18,18,[18]⟩,⟨4,9,9,[9]⟩])),
     (7,.down ⟨[1,2,11,21,31],[]⟩ (.down ⟨[4,18,28,38],[]⟩ (.finish 1 [⟨0,25,25,[60,70,99,122,132,142,152]⟩]))),
     (8,.finish 4 [⟨1,5,5,[5,25]⟩])]
  | 10 =>
    [(7,.down ⟨[1,2,13,24,35],[50]⟩ (.down ⟨[5,20,42],[]⟩ (.finish 1 [⟨0,5,5,[130,177,188,199,210,225,236]⟩]))),
     (9,.down ⟨[1,2,12],[]⟩ (.finish 3 [⟨0,0,0,[0]⟩,⟨1,10,10,[10]⟩,⟨2,20,20,[20]⟩]))]
  | 11 =>
    [(6,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,193,193,[193]⟩,⟨2,116,116,[116]⟩,⟨3,39,39,[39]⟩,⟨4,22,22,[22]⟩,⟨5,11,11,[11]⟩])),
     (7,.down ⟨[1,2,13,14],[]⟩ (.down ⟨[5,22,34,46],[]⟩ (.finish 1 [⟨0,6,6,[96,195,207,219,231,248,260]⟩]))),
     (8,.finish 4 [⟨2,6,6,[30,42]⟩]),
     (9,.finish 3 [⟨0,6,6,[6,18,30]⟩]),
     (10,.down ⟨[1,2,13,14],[]⟩ (.finish 1 [⟨0,0,99,[116,128,140,152,164]⟩,⟨1,0,99,[51,63,75,87,99,193,205,217,241]⟩]))]
  | 12 =>
    [(7,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,57,57,[57]⟩,⟨2,44,44,[44]⟩,⟨3,31,31,[31]⟩,⟨4,18,18,[18]⟩,⟨5,96,96,[96]⟩,⟨6,83,83,[83]⟩])),
     (11,.down ⟨[2,3,4,15,16],[]⟩ (.down ⟨[6,24,37],[]⟩ (.finish 1 [⟨0,6,6,[103,116,129,225,238,251,264,288,300,318,331]⟩])))]
  | 13 =>
    [(7,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,267,267,[267]⟩,⟨2,163,163,[163]⟩,⟨3,143,143,[143]⟩,⟨4,130,130,[130]⟩,⟨5,117,117,[117]⟩,⟨6,20,20,[20]⟩])),
     (8,.finish 4 [⟨3,7,7,[7,35]⟩]),
     (9,.down ⟨[2,3,4,16,17,18,32],[]⟩ (.finish 3 [⟨2,0,0,[104,191,233]⟩])),
     (10,.down ⟨[2,3,4,16,17,18,30],[]⟩ (.finish 2 [⟨0,0,0,[48,62,76,104,130]⟩])),
     (11,.down ⟨[2,3,4,16,17],[]⟩ (.down ⟨[6,26,40,54],[]⟩ (.finish 1 [⟨0,112,112,[168,325,345,359,373,387,401,415,429,449,463]⟩]))),
     (12,.finish 6 [⟨1,7,7,[7,49]⟩])]
  | 14 =>
    [(9,.finish 3 [⟨1,7,7,[7,22,37]⟩]),
     (11,.down ⟨[1,2,3,16,17,18,31,32],[]⟩ (.finish 1 [⟨0,0,168,[63,78,93,108,189,204,219,234,249,264,279,294,375,390,405]⟩])),
     (13,.down ⟨[1,2,3,16,17,18],[]⟩ (.down ⟨[6,7,21,28,87,88],[]⟩ (.finish 1 [⟨0,7,7,[276,350,378,414,429,444,459,474,489,504,525,540,555]⟩])))]
  | 15 =>
    [(8,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,473,473,[473]⟩,⟨2,338,338,[338]⟩,⟨3,203,203,[203]⟩,⟨4,68,68,[68]⟩,⟨5,45,45,[45]⟩,⟨6,30,30,[30]⟩,⟨7,15,15,[15]⟩])),
     (11,.down ⟨[1,2,3,17,18,19,33,49,65],[]⟩ (.finish 1 [⟨0,0,148,[30,68,84,100,116,132,203,219,235,251,267,283,299,315,386,402,418]⟩])),
     (13,.down ⟨[1,2,3,17,18,19,33],[]⟩ (.finish 1 [⟨0,0,164,[0,68,84,100,116,132,148,203,219,235,251,267,283,299,315,370,386,402,418,434]⟩])),
     (14,.down ⟨[1,2,3,18,19,34],[]⟩ (.finish 1 [⟨0,0,180,[84,100,116,132,148,164,180,338,354,370,386,402,434]⟩,⟨1,0,180,[203,219,235,251,267,283,299]⟩]))]
  | 16 =>
    [(9,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,64,64,[64]⟩,⟨2,173,173,[173]⟩,⟨3,48,48,[48]⟩,⟨4,139,139,[139]⟩,⟨5,32,32,[32]⟩,⟨6,105,105,[105]⟩,⟨7,16,16,[16]⟩,⟨8,224,224,[224]⟩])),
     (11,.down ⟨[1,2,3,4,18,19,20,21,38],[]⟩ (.finish 1 [⟨0,0,48,[16,32,48,64,88,105,122,139,156,173,190,384,544]⟩])),
     (13,.down ⟨[1,2,3,4,18,19,20,21,35,36,37,38],[]⟩ (.down ⟨[7,8,24,32],[]⟩ (.finish 1 [⟨0,8,8,[296,313,330,464,520,588,605,622,639,656,680,697,714]⟩]))),
     (15,.down ⟨[1,2,3,4,18,20,21],[]⟩ (.down ⟨[],[]⟩ (.finish 1 [⟨0,330,330,[330]⟩,⟨1,76,76,[76]⟩,⟨2,152,152,[152]⟩,⟨3,93,93,[93]⟩,⟨4,169,169,[169]⟩,⟨5,110,110,[110]⟩,⟨6,186,186,[186]⟩,⟨7,127,127,[127]⟩,⟨8,8,8,[8]⟩,⟨9,639,639,[639]⟩,⟨10,25,25,[25]⟩,⟨11,296,296,[296]⟩,⟨12,42,42,[42]⟩,⟨13,313,313,[313]⟩,⟨14,59,59,[59]⟩])))]
  | 17 =>
    [(9,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,604,604,[604]⟩,⟨2,434,434,[434]⟩,⟨3,264,264,[264]⟩,⟨4,94,94,[94]⟩,⟨5,68,68,[68]⟩,⟨6,51,51,[51]⟩,⟨7,34,34,[34]⟩,⟨8,17,17,[17]⟩])),
     (10,.finish 2 [⟨1,9,63,[9,27,45,63,81,99,117,135]⟩]),
     (11,.down ⟨[1,2,3,4,19,20,21,37,38,39],[]⟩ (.finish 1 [⟨0,0,166,[94,112,130,148,166,184,202,264,282,300,318,336,354,372,390]⟩])),
     (12,.finish 6 [⟨3,9,9,[81,99]⟩]),
     (13,.down ⟨[1,2,3,4,19,20,21],[]⟩ (.finish 1 [⟨0,0,184,[94,112,130,148,166,184,202,220,264,282,300,318,336,354,372,390,408,452]⟩])),
     (14,.down ⟨[1,2,3,4,19,20,21,22,37,38,39,40],[]⟩ (.finish 2 [⟨0,0,0,[130,148,220,238,264,282,300]⟩])),
     (15,.finish 3 [⟨0,9,45,[9,27,45,63,81,99,117]⟩]),
     (16,.finish 8 [⟨1,9,9,[9,81]⟩])]
  | 18 =>
    [(11,.down ⟨[1,2,3,4,20,21,22],[]⟩ (.down ⟨[8,9,27,36,55,74,92],[]⟩ (.finish 1 [⟨0,9,9,[576,894,913,932,951,970,989,1008,1035,1054,1073]⟩]))),
     (13,.down ⟨[1,2,3,4,20,21,22,23,39],[]⟩ (.finish 1 [⟨0,0,194,[54,99,118,137,156,175,194,213,297,316,335,354,373,392,411,430,449,468,552]⟩])),
     (17,.down ⟨[1,2,3,4,20,22,23,41],[]⟩ (.finish 1 [⟨0,0,354,[0,232,251,270,297,316,335,354,373,392,411,430,449,468,495,514,533,552,571,590,693,712,731,929]⟩]))]
  | 19 =>
    [(10,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,941,941,[941]⟩,⟨2,732,732,[732]⟩,⟨3,523,523,[523]⟩,⟨4,314,314,[314]⟩,⟨5,105,105,[105]⟩,⟨6,76,76,[76]⟩,⟨7,57,57,[57]⟩,⟨8,38,38,[38]⟩,⟨9,19,19,[19]⟩])),
     (11,.down ⟨[1,2,3,4,21,22,23,41,42],[]⟩ (.down ⟨[8,9,28,58,77],[]⟩ (.finish 1 [⟨0,10,10,[589,944,964,984,1004,1024,1044,1064,1093,1113,1133]⟩]))),
     (12,.finish 4 [⟨2,10,10,[30,50,70]⟩]),
     (13,.down ⟨[1,2,3,4,21,23,24,41,44,64],[]⟩ (.finish 1 [⟨0,0,494,[105,125,314,334,523,543,563,583,603,623,643,663,683,703,892,912,1101]⟩])),
     (14,.down ⟨[1,2,3,4,21,22,41,42],[]⟩ (.finish 1 [⟨0,0,225,[0,314,334,354,374,394,414,434]⟩,⟨1,0,225,[165,185,205,225,245,265,285,543,563,583]⟩])),
     (15,.finish 5 [⟨0,10,10,[50,70,90]⟩]),
     (16,.finish 8 [⟨2,10,10,[90,130]⟩]),
     (17,.down ⟨[1,2,3,4,22,23,24,42,43,44,62],[]⟩ (.finish 1 [⟨0,0,394,[225,245,265,314,334,354,374,394,414,434,454,474,494,523,543,563,583,603,623,643,663,752,772,792]⟩])),
     (18,.down ⟨[1,2,3,4,23,24,43,44],[]⟩ (.finish 3 [⟨4,0,0,[334,394,454]⟩,⟨5,0,0,[125,245,563]⟩]))]
  | 20 =>
    [(11,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,100,100,[100]⟩,⟨2,277,277,[277]⟩,⟨3,80,80,[80]⟩,⟨4,235,235,[235]⟩,⟨5,60,60,[60]⟩,⟨6,193,193,[193]⟩,⟨7,40,40,[40]⟩,⟨8,151,151,[151]⟩,⟨9,20,20,[20]⟩,⟨10,340,340,[340]⟩])),
     (13,.down ⟨[1,2,3,4,5,22,23,24,25,44,45,46],[]⟩ (.finish 1 [⟨0,0,319,[130,151,172,193,370,391,412,433,454,475,496,517,538,559,580,757,778]⟩])),
     (17,.down ⟨[1,2,3,4,5,22,23,24,25,26,43,44,45,46,47,64,65,66],[]⟩ (.finish 1 [⟨0,0,298,[130,151,172,193,214,235,256,277,298,370,391,412,433,454,475,496,517,538,559,580,652,673,694,715,736]⟩])),
     (19,.down ⟨[1,2,3,4,5,22,25,26,46],[]⟩ (.finish 1 [⟨0,0,517,[130,151,172,193,214,235,370,391,412,433,454,475,610,631,652,673,694,715,736,757,778,799,820,955,976,997,1018,1039,1060,1195,1216]⟩]))]
  | 21 =>
    [(11,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,1145,1145,[1145]⟩,⟨2,893,893,[893]⟩,⟨3,641,641,[641]⟩,⟨4,389,389,[389]⟩,⟨5,137,137,[137]⟩,⟨6,105,105,[105]⟩,⟨7,84,84,[84]⟩,⟨8,63,63,[63]⟩,⟨9,42,42,[42]⟩,⟨10,21,21,[21]⟩])),
     (13,.down ⟨[1,2,3,4,5,23,24,25,45],[]⟩ (.finish 1 [⟨0,0,357,[63,137,159,389,411,433,455,477,499,521,543,565,587,609,839,861]⟩])),
     (16,.finish 8 [⟨3,11,11,[11,99]⟩]),
     (17,.down ⟨[1,2,3,4,5,23,24],[]⟩ (.finish 1 [⟨0,0,477,[291,313,389,411,433,455,477,499,521,543,565,587,609,641,663,685,707,729,751,773,795,937,959]⟩])),
     (19,.down ⟨[1,2,3,4,5,25,26,27,47,48,49,69,70],[]⟩ (.finish 1 [⟨0,0,389,[137,159,181,203,225,247,269,291,389,411,433,455,477,499,521,543,565,587,609,707,729,751,773,795,817,839,861]⟩])),
     (20,.finish 10 [⟨1,11,11,[11,121]⟩])]
  | 22 =>
    [(13,.down ⟨[1,2,3,4,5,24,25,26,27,49],[]⟩ (.down ⟨[8,9,10,31,32,54,55],[]⟩ (.finish 1 [⟨0,11,11,[241,1574,1597,1620,1643,1666,1689,1712,1735,1758,1781,1804,1837]⟩]))),
     (15,.down ⟨[1,2,3,4,5,24,27,28,47,51,74],[]⟩ (.finish 5 [⟨0,0,0,[0]⟩,⟨7,22,22,[22]⟩,⟨14,44,44,[44]⟩])),
     (17,.down ⟨[1,2,3,4,5,24,25,26,48,49],[]⟩ (.finish 1 [⟨0,0,350,[143,166,189,212,235,258,281,304,429,452,475,498,521,544,567,590,613,636,659,682,807,830,853,876,899]⟩])),
     (19,.down ⟨[1,2,3,4,5,24,25,26,27,28,47,48,49,50,51,70,71,72],[]⟩ (.finish 1 [⟨0,0,613,[44,143,166,189,212,235,429,452,475,498,521,715,738,761,784,807,830,853,876,899,922,945,968,1162,1185,1208,1231,1254,1448,1471]⟩])),
     (21,.down ⟨[1,2,3,4,5,24,27,28,50,51],[]⟩ (.finish 1 [⟨0,0,807,[327,636,738,807,876,945,1047,1116,1287,1356]⟩,⟨1,0,807,[613,682,715,784,853,922,1024,1093,1162,1333,1642]⟩,⟨2,0,807,[659,761,830,899,968,1001,1070,1139,1310]⟩]))]
  | 23 =>
    [(12,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,1645,1645,[1645]⟩,⟨2,1346,1346,[1346]⟩,⟨3,1047,1047,[1047]⟩,⟨4,748,748,[748]⟩,⟨5,449,449,[449]⟩,⟨6,150,150,[150]⟩,⟨7,115,115,[115]⟩,⟨8,92,92,[92]⟩,⟨9,69,69,[69]⟩,⟨10,46,46,[46]⟩,⟨11,23,23,[23]⟩])),
     (13,.down ⟨[1,2,3,4,5,25,26,27,49,50,51,74],[]⟩ (.down ⟨[8,9,10,32,33],[]⟩ (.finish 1 [⟨0,12,12,[12,1646,1670,1694,1718,1742,1766,1790,1814,1838,1862,1886,1921]⟩]))),
     (14,.down ⟨[1,2,3,4,5,25,26,27,28,52],[]⟩ (.finish 1 [⟨0,0,318,[270,294,318,342,366,390,414,844,868]⟩,⟨1,0,318,[449,473,497,521,545,569,593]⟩])),
     (15,.finish 3 [⟨0,12,60,[12,36,60,84,108,132,156]⟩]),
     (16,.finish 8 [⟨4,12,12,[156,180]⟩]),
     (17,.down ⟨[1,2,3,4,5,25,26,27,28,29,51],[]⟩ (.down ⟨[8,9,10,33,34,57,69],[]⟩ (.finish 1 [⟨0,12,12,[690,989,1288,1587,1622,1646,1670,1694,1718,1742,1766,1790,1814,1838,1862,1886,1921]⟩]))),
     (18,.finish 6 [⟨0,12,12,[84,108,132]⟩]),
     (19,.down ⟨[1,2,3,4,5,25,26,27,28],[]⟩ (.down ⟨[8,9,10,32,56],[]⟩ (.finish 1 [⟨0,299,299,[391,690,989,1288,1587,1886,1921,1945,1969,1993,2017,2041,2065,2089,2113,2137,2161,2185,2220]⟩]))),
     (20,.finish 4 [⟨0,12,36,[12,36,60,84,108,132]⟩]),
     (21,.finish 3 [⟨0,12,108,[12,36,60,84,108,132,156,180,204,228,252]⟩]),
     (22,.down ⟨[1,2,3,4,5,28,29,52,53,76],[]⟩ (.finish 1 [⟨0,0,414,[174,198,222,246,270,294,318,342,366,390,414,748,772,796,820,844,868,892,916,940,988]⟩,⟨1,0,414,[449,473,497,521,545,569,593,617,641,665,689]⟩]))]
  | 24 =>
    [(13,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,144,144,[144]⟩,⟨2,405,405,[405]⟩,⟨3,120,120,[120]⟩,⟨4,355,355,[355]⟩,⟨5,96,96,[96]⟩,⟨6,305,305,[305]⟩,⟨7,72,72,[72]⟩,⟨8,255,255,[255]⟩,⟨9,48,48,[48]⟩,⟨10,205,205,[205]⟩,⟨11,24,24,[24]⟩,⟨12,480,480,[480]⟩])),
     (17,.down ⟨[1,2,3,4,5,6,26,27,28,30,31],[]⟩ (.finish 1 [⟨0,0,405,[180,205,230,255,280,305,330,355,516,541,566,591,616,641,666,691,716,741,766,791,816,977,1002,1027,1052]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,26,27,28],[]⟩ (.down ⟨[9,10,11,34,35,36,59,60,84],[]⟩ (.finish 1 [⟨0,12,12,[456,792,1128,1464,1800,1836,1861,1886,1911,1936,1961,1986,2011,2036,2061,2086,2111,2136,2172]⟩]))),
     (23,.down ⟨[1,2,3,4,5,6,26,30,31,55,56],[]⟩ (.finish 1 [⟨0,0,741,[180,205,230,255,280,305,330,516,541,566,591,616,641,666,852,877,902,927,952,977,1002,1027,1052,1077,1102,1127,1152,1338,1363,1388,1413,1438,1463,1488,1674,1699,1724]⟩]))]
  | 25 =>
    [(13,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,1938,1938,[1938]⟩,⟨2,1588,1588,[1588]⟩,⟨3,1238,1238,[1238]⟩,⟨4,888,888,[888]⟩,⟨5,538,538,[538]⟩,⟨6,188,188,[188]⟩,⟨7,150,150,[150]⟩,⟨8,125,125,[125]⟩,⟨9,100,100,[100]⟩,⟨10,75,75,[75]⟩,⟨11,50,50,[50]⟩,⟨12,25,25,[25]⟩])),
     (14,.finish 2 [⟨1,13,143,[13,39,65,91,117,143,169,195,221,247,273,299]⟩]),
     (16,.finish 8 [⟨5,13,13,[13,117]⟩]),
     (17,.down ⟨[1,2,3,4,5,6,27,28,29,30,31,32,58],[]⟩ (.finish 1 [⟨0,0,824,[188,214,240,538,564,590,888,914,940,966,992,1018,1044,1070,1096,1122,1148,1174,1200,1498,1524,1550,1848]⟩])),
     (18,.finish 6 [⟨1,13,39,[13,91,169,247]⟩]),
     (19,.down ⟨[1,2,3,4,5,6,27,28,29,30,31,32,53,54,55],[]⟩ (.finish 1 [⟨0,0,370,[188,214,240,266,292,318,344,370,396,422,448,474,538,564,590,616,642,668,694,720,746,772,798,824,850,914]⟩])),
     (21,.down ⟨[1,2,3,4,5,6,27,28,29,30,31],[]⟩ (.finish 3 [⟨2,0,0,[188,266,344,590,668,824,914]⟩])),
     (22,.down ⟨[1,2,3,4,5,6,27,28,29,30,31,32,55,56],[]⟩ (.finish 2 [⟨0,0,0,[240,266,292,448,474,500,538,564,590,616,642]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,30,31,32,56,57,58,82,83,84,108,109],[]⟩ (.finish 1 [⟨0,0,668,[75,370,396,422,448,538,564,590,616,642,668,694,720,746,772,798,824,850,888,914,940,966,992,1018,1044,1070,1096,1122,1148,1290,1316,1342,1368]⟩])),
     (24,.finish 12 [⟨1,13,13,[13,169]⟩])]
  | 26 =>
    [(15,.finish 3 [⟨1,13,67,[13,40,67,94,121,148,175]⟩]),
     (17,.down ⟨[1,2,3,4,5,6,31,32,33,58,85],[]⟩ (.finish 1 [⟨0,0,519,[195,222,249,276,303,585,612,639,666,693,720,747,774,801,828,855,882,909,936,1218,1245,1272]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,28,29,30,31,32,33,56,57],[]⟩ (.finish 1 [⟨0,0,519,[130,195,222,249,276,303,330,585,612,639,666,693,720,747,774,801,828,855,882,909,936,1191,1218,1245,1272,1299]⟩])),
     (21,.finish 3 [⟨1,13,121,[13,40,67,94,121,148,175,202,229,256,283]⟩]),
     (23,.down ⟨[1,2,3,4,5,6,28,29,30,31,32,33,55,56,57,58,59,60,84],[]⟩ (.finish 1 [⟨0,0,720,[52,411,438,465,585,612,639,666,693,720,747,774,801,828,855,882,909,936,975,1002,1029,1056,1083,1110,1137,1164,1191,1218,1245,1446,1473,1500]⟩])),
     (25,.down ⟨[1,2,3,4,5,6,28,32,33,59,60,86],[]⟩ (.finish 5 [⟨3,0,0,[438,828,1218,1473,1608]⟩]))]
  | 27 =>
    [(14,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,2633,2633,[2633]⟩,⟨2,2228,2228,[2228]⟩,⟨3,1823,1823,[1823]⟩,⟨4,1418,1418,[1418]⟩,⟨5,1013,1013,[1013]⟩,⟨6,608,608,[608]⟩,⟨7,203,203,[203]⟩,⟨8,162,162,[162]⟩,⟨9,135,135,[135]⟩,⟨10,108,108,[108]⟩,⟨11,81,81,[81]⟩,⟨12,54,54,[54]⟩,⟨13,27,27,[27]⟩])),
     (16,.finish 8 [⟨6,14,14,[126,182]⟩]),
     (17,.down ⟨[1,2,3,4,5,6,29,30,31,32,58],[]⟩ (.finish 1 [⟨0,0,427,[203,231,259,287,315,343,371,399,427,608,636,664,692,720,748,776,804,832,860,888,916,944,972,1153,1181]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,29,30,31,32,33,34,57,62,85,90,113],[]⟩ (.finish 1 [⟨0,0,539,[203,231,259,287,315,343,371,608,636,664,692,720,748,776,804,832,860,888,916,944,972,1209,1237,1265,1293,1321]⟩])),
     (20,.finish 4 [⟨2,14,42,[14,42,70,98,126,154]⟩]),
     (22,.down ⟨[1,2,3,4,5,6,29,30,31,32,33,34,57,58],[]⟩ (.finish 1 [⟨0,0,483,[162,608,636,664,692,720,748,776,804,832,860,888]⟩,⟨1,0,483,[287,315,343,371,399,427,455,483,511,539,567,1013,1041,1069,1097,1125,1153,1181]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,29,30,31,32,33],[]⟩ (.finish 1 [⟨0,0,511,[203,231,259,287,315,343,371,399,427,455,483,511,608,636,664,692,720,748,776,804,832,860,888,916,944,972,1069,1097,1125,1153,1181,1209,1237,1265]⟩])),
     (25,.down ⟨[1,2,3,4,5,6,32,33,34,60,61,62,88,89,90,116,117,118,144],[]⟩ (.finish 5 [⟨0,0,0,[860,1125,1265,1530,1670]⟩])),
     (26,.down ⟨[1,2,3,4,5,6,33,34,61,62,89,90],[]⟩ (.finish 1 [⟨0,0,567,[608,636,664,692,720,748,776,804,832,860,888,916,944]⟩,⟨1,0,567,[231,259,287,315,343,371,399,427,455,483,511,539,567,1013,1041,1069,1097,1125,1153,1181,1209,1237,1265,1293,1349]⟩]))]
  | 28 =>
    [(15,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,196,196,[196]⟩,⟨2,557,557,[557]⟩,⟨3,168,168,[168]⟩,⟨4,499,499,[499]⟩,⟨5,140,140,[140]⟩,⟨6,441,441,[441]⟩,⟨7,112,112,[112]⟩,⟨8,383,383,[383]⟩,⟨9,84,84,[84]⟩,⟨10,325,325,[325]⟩,⟨11,56,56,[56]⟩,⟨12,267,267,[267]⟩,⟨13,28,28,[28]⟩,⟨14,644,644,[644]⟩])),
     (17,.down ⟨[1,2,3,4,5,6,7,30,31,32,33,34],[]⟩ (.finish 1 [⟨0,0,196,[56,112,168,238,267,296,325,354,383,412,441,470,499,528,557,586,615,644,860,889]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,7,30,31,32,33,34,35,36,65],[]⟩ (.finish 1 [⟨0,0,112,[0,28,56,84,112,140,168,196,238,267,296,325,354,383,412,441,470,499,528,1034,1063,1092,1482]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,7,31,32,33,34],[]⟩ (.down ⟨[12,13,14,41,42,56,70,113,141,142],[]⟩ (.finish 1 [⟨0,362,362,[1876,2295,2324,2743,2772,3191,3220,3262,3291,3320,3349,3378,3407,3436,3465,3494,3523,3552,3581,3610,3639,3668,3710]⟩]))),
     (25,.down ⟨[1,2,3,4,5,6,7,30,31,32,33,34,35,36,59,60,62,63,64,65],[]⟩ (.finish 5 [⟨0,0,0,[0]⟩,⟨6,56,56,[56]⟩,⟨12,112,112,[112]⟩,⟨3,28,28,[28]⟩,⟨9,84,84,[84]⟩])),
     (27,.down ⟨[1,2,3,4,5,6,7,30,35,36,64,65,93],[]⟩ (.finish 3 [⟨6,0,0,[267,744,1221]⟩,⟨4,0,0,[238,715,1192]⟩,⟨8,0,0,[296,773,1250]⟩]))]
  | 29 =>
    [(15,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,3031,3031,[3031]⟩,⟨2,2567,2567,[2567]⟩,⟨3,2103,2103,[2103]⟩,⟨4,1639,1639,[1639]⟩,⟨5,1175,1175,[1175]⟩,⟨6,711,711,[711]⟩,⟨7,247,247,[247]⟩,⟨8,203,203,[203]⟩,⟨9,174,174,[174]⟩,⟨10,145,145,[145]⟩,⟨11,116,116,[116]⟩,⟨12,87,87,[87]⟩,⟨13,58,58,[58]⟩,⟨14,29,29,[29]⟩])),
     (16,.finish 8 [⟨7,15,15,[15,135]⟩]),
     (17,.down ⟨[1,2,3,4,5,6,7,32,33,34],[]⟩ (.finish 1 [⟨0,0,667,[247,277,307,711,741,771,801,831,861,891,921,951,981,1011,1041,1071,1101,1131,1535,1565]⟩])),
     (18,.finish 6 [⟨3,15,15,[105,135,165]⟩]),
     (19,.down ⟨[1,2,3,4,5,6,7,31,32,33,34,35,36,63,64,65,66],[]⟩ (.finish 1 [⟨0,0,1205,[203,667,1131,1175,1205,1235,1265,1295,1325,1355,1385,1415,1445,1475,1505,1535,1565,1595,1639,1669,2103,2567,3031]⟩])),
     (20,.finish 10 [⟨5,15,15,[255,285]⟩]),
     (21,.finish 3 [⟨0,15,135,[15,45,75,105,135,165,195,225,255,285,315]⟩]),
     (22,.down ⟨[1,2,3,4,5,6,7,31,32,33,34,35],[]⟩ (.finish 2 [⟨1,0,0,[517,547,577,607,637,711,741,771,801,831,861]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,7,31,32,33,34,35,36,37,61,62,63,64,65],[]⟩ (.finish 1 [⟨0,0,891,[517,547,711,741,771,801,831,861,891,921,951,981,1011,1041,1071,1101,1131,1175,1205,1235,1265,1295,1325,1355,1385,1415,1445,1475,1505,1759,1789]⟩])),
     (24,.finish 12 [⟨3,15,15,[255,315]⟩]),
     (25,.finish 5 [⟨0,15,15,[15,45,75,105,135]⟩]),
     (26,.down ⟨[1,2,3,4,5,6,7,31,34,35,36,37,64],[]⟩ (.finish 2 [⟨1,0,0,[397,427,457,487,517,547,577,711,741,771,801,831,861]⟩])),
     (27,.finish 9 [⟨6,15,15,[15,105,195]⟩]),
     (28,.finish 14 [⟨1,15,15,[15,225]⟩])]
  | 30 =>
    [(17,.down ⟨[1,2,3,4,5,6,7,32,33,34,35,63,64,65],[]⟩ (.down ⟨[12,13,14,15,43,44,60,74,75,90,91,105,121],[]⟩ (.finish 1 [⟨0,15,15,[2369,3830,3861,3892,3923,3954,3985,4016,4047,4078,4109,4140,4185,4216,4247,4278,4309]⟩]))),
     (19,.down ⟨[1,2,3,4,5,6,7,32,33,34,35,36],[]⟩ (.finish 1 [⟨0,0,410,[255,286,317,348,379,410,441,472,503,534,565,596,627,658,765,796,827,858,889,920,951,982,1013,1044]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,7,32,33,34,35,36,37,38,63,64,65],[]⟩ (.finish 1 [⟨0,0,596,[255,286,317,348,379,410,441,472,503,534,565,596,765,796,827,858,889,920,951,982,1013,1044,1075,1106,1137,1168,1199,1230,1399,1430,1461,1492,1523,1554]⟩])),
     (29,.down ⟨[1,2,3,4,5,6,7,32,37,38,68,69,99,100],[]⟩ (.finish 1 [⟨0,0,1461,[565,1075,1106,1137,1168,1199,1230,1275,1306,1337,1368,1399,1430,1461,1492,1523,1554,1585,1616,1647,1678,1709,1740,1785,1816,1847,1878,1909,1940,1971,2002,2033,2064,2095,2126,2295,2326,2357,2388,2419,2450,2960]⟩]))]
  | 31 =>
    [(16,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,3953,3953,[3953]⟩,⟨2,3426,3426,[3426]⟩,⟨3,2899,2899,[2899]⟩,⟨4,2372,2372,[2372]⟩,⟨5,1845,1845,[1845]⟩,⟨6,1318,1318,[1318]⟩,⟨7,791,791,[791]⟩,⟨8,264,264,[264]⟩,⟨9,217,217,[217]⟩,⟨10,186,186,[186]⟩,⟨11,155,155,[155]⟩,⟨12,124,124,[124]⟩,⟨13,93,93,[93]⟩,⟨14,62,62,[62]⟩,⟨15,31,31,[31]⟩])),
     (17,.down ⟨[1,2,3,4,5,6,7,33,34,35,65,66,67,97,98,99,130],[]⟩ (.down ⟨[12,13,14,15,44,45,46,77],[]⟩ (.finish 1 [⟨0,16,16,[2542,3958,3990,4022,4054,4086,4118,4150,4182,4214,4246,4278,4325,4357,4389,4421,4453]⟩]))),
     (18,.finish 6 [⟨4,16,48,[16,112,208,304]⟩]),
     (19,.down ⟨[1,2,3,4,5,6,7,33,34,35,36,65,66,67,68],[]⟩ (.finish 1 [⟨0,0,744,[264,296,328,360,791,823,855,887,919,951,983,1015,1047,1079,1111,1143,1175,1207,1239,1271,1702,1734,1766]⟩])),
     (20,.finish 4 [⟨0,16,48,[16,48,80,112,144,176]⟩]),
     (21,.down ⟨[1,2,3,4,5,6,7,33,34,37,38,39,66,71,103],[]⟩ (.finish 7 [⟨2,0,0,[1941,2963,3187]⟩])),
     (22,.down ⟨[1,2,3,4,5,6,7,33,34,65,66,97,98,130],[]⟩ (.finish 1 [⟨0,0,616,[424,456,488,520,552,584,616,648,680,712,744,1414,1446,1478,1510,1542,1574]⟩,⟨1,0,616,[791,823,855,887,919,951,983,1015,1047,1079,1111]⟩])),
     (23,.down ⟨[1,2,3,4,5,6,7,33,34,35,36,65,67,68],[]⟩ (.finish 1 [⟨0,0,616,[62,186,264,296,328,360,392,424,456,488,520,552,791,823,855,887,919,951,983,1015,1047,1079,1111,1143,1175,1207,1239,1271,1510,1542,1574,1606,1638,1670,1702]⟩])),
     (24,.finish 8 [⟨0,16,16,[176,208,240]⟩]),
     (25,.down ⟨[1,2,3,4,5,6,7,33,34,35,36,37,38,39,65,66,67],[]⟩ (.finish 5 [⟨2,0,0,[1382,1542,1877,2037,2372]⟩])),
     (26,.down ⟨[1,2,3,4,5,6,7,34,35,36,37,38,39,66,67,68,69,70,71,98,99,100],[]⟩ (.finish 1 [⟨0,0,616,[360,392,424,456,488,520,552,584,616,648,680,712,744,1478,1510,1542,1574,1606,1638,1670,1702]⟩,⟨1,0,616,[31,155,791,823,855,887,919,951,983,1015,1047,1079,1111,1143,1175]⟩])),
     (27,.down ⟨[1,2,3,4,5,6,7,35,36,37],[]⟩ (.finish 3 [⟨2,0,0,[584,791,887,983,1079,1175,1271,1382,1478]⟩])),
     (28,.finish 4 [⟨0,16,112,[16,48,80,112,144,176,208,240,272,304]⟩]),
     (29,.down ⟨[1,2,3,4,5,6,7,37,38,39,69,70,71,101,102,103,133,134,135,165,166,167,197],[]⟩ (.finish 1 [⟨0,0,1047,[520,552,584,616,648,791,823,855,887,919,951,983,1015,1047,1079,1111,1143,1175,1207,1239,1271,1318,1350,1382,1414,1446,1478,1510,1542,1574,1606,1638,1670,1702,1734,1766,1798,1941,1973,2005,2037,2069]⟩])),
     (30,.down ⟨[1,2,3,4,5,6,7,38,39,70,71,102,103,134],[]⟩ (.finish 5 [⟨0,0,0,[1350,1510,1670]⟩,⟨7,0,0,[1877,2037,2197]⟩]))]
  | 32 =>
    [(17,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,256,256,[256]⟩,⟨2,733,733,[733]⟩,⟨3,224,224,[224]⟩,⟨4,667,667,[667]⟩,⟨5,192,192,[192]⟩,⟨6,601,601,[601]⟩,⟨7,160,160,[160]⟩,⟨8,535,535,[535]⟩,⟨9,128,128,[128]⟩,⟨10,469,469,[469]⟩,⟨11,96,96,[96]⟩,⟨12,403,403,[403]⟩,⟨13,64,64,[64]⟩,⟨14,337,337,[337]⟩,⟨15,32,32,[32]⟩,⟨16,832,832,[832]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,7,8,35,36,37,38],[]⟩ (.finish 1 [⟨0,0,469,[304,337,370,403,436,469,502,535,568,601,634,667,700,733,880,913,946,979,1012,1045,1078,1111,1144,1177]⟩])),
     (21,.finish 3 [⟨1,16,148,[16,49,82,115,148,181,214,247,280,313,346]⟩]),
     (23,.down ⟨[1,2,3,4,5,6,7,8,34,35,36,37,38,40,41],[]⟩ (.finish 1 [⟨0,0,766,[64,192,304,337,370,403,436,469,502,880,913,946,979,1012,1045,1078,1111,1144,1177,1210,1243,1276,1309,1342,1375,1408,1786,1819,1852,1885,1918,1951]⟩])),
     (25,.down ⟨[1,2,3,4,5,6,7,8,34,35,36,37,38,39],[]⟩ (.finish 5 [⟨0,0,0,[1375,2065,2230,2395,2560]⟩])),
     (27,.finish 9 [⟨7,16,16,[16,115,214]⟩]),
     (29,.down ⟨[1,2,3,4,5,6,7,8,34,35,36,37,38,39,40,41,71,72,73],[]⟩ (.down ⟨[13,14,15,16,46],[]⟩ (.finish 1 [⟨0,16,16,[1335,1368,1434,2110,2192,2225,2752,2880,2976,3552,4128,4308,4341,4374,4407,4440,4473,4506,4539,4572,4605,4638,4671,4704,4752,4785,4818,4851,4884]⟩]))),
     (31,.down ⟨[1,2,3,4,5,6,7,8,34,40,41,73,74,106,107],[]⟩ (.finish 1 [⟨0,0,1309,[304,337,370,403,436,469,502,535,568,880,913,946,979,1012,1045,1078,1111,1144,1456,1489,1522,1555,1588,1621,1654,1687,1720,1753,1786,1819,1852,1885,1918,1951,1984,2296,2329,2362,2395,2428,2461,2494,2527,2560,2872,2905,2938,2971,3004]⟩]))]
  | 33 =>
    [(17,.down ⟨[],[]⟩ (.finish 1 [⟨0,0,0,[0]⟩,⟨1,4472,4472,[4472]⟩,⟨2,3878,3878,[3878]⟩,⟨3,3284,3284,[3284]⟩,⟨4,2690,2690,[2690]⟩,⟨5,2096,2096,[2096]⟩,⟨6,1502,1502,[1502]⟩,⟨7,908,908,[908]⟩,⟨8,314,314,[314]⟩,⟨9,264,264,[264]⟩,⟨10,231,231,[231]⟩,⟨11,198,198,[198]⟩,⟨12,165,165,[165]⟩,⟨13,132,132,[132]⟩,⟨14,99,99,[99]⟩,⟨15,66,66,[66]⟩,⟨16,33,33,[33]⟩])),
     (19,.down ⟨[1,2,3,4,5,6,7,8,37,38],[]⟩ (.finish 1 [⟨0,0,264,[33,132,231,314,348,382,416,450,484,518,552,586,620,654,688,722,756,790,824,858,1044,1078]⟩])),
     (20,.finish 10 [⟨7,17,17,[17,187]⟩]),
     (23,.down ⟨[1,2,3,4,5,6,7,8,35,36,37,41,42,69,75,103],[]⟩ (.finish 1 [⟨0,0,790,[165,314,348,382,416,450,484,518,552,908,942,976,1010,1044,1078,1112,1146,1180,1214,1248,1282,1316,1350,1384,1418,1452,1808,1842,1876,1910,1944,1978]⟩])),
     (25,.down ⟨[1,2,3,4,5,6,7,8,35,36,37,70],[]⟩ (.finish 5 [⟨1,0,0,[1876,2096,2266,2436,2606]⟩])),
     (26,.down ⟨[1,2,3,4,5,6,7,8,35,36,37],[]⟩ (.finish 2 [⟨0,0,0,[450,484,756,790,824,858,908,942,976,1010,1044,1078,1112]⟩])),
     (28,.finish 14 [⟨3,17,17,[17,255]⟩]),
     (29,.down ⟨[1,2,3,4,5,6,7,8,38,39],[]⟩ (.finish 1 [⟨0,0,2164,[264,790,824,858,1384,1418,1452,1978,2012,2046,2096,2130,2164,2198,2232,2266,2300,2334,2368,2402,2436,2470,2504,2538,2572,2606,2640,2690,2724,2758,2792,2826,3284,3318,3352,3878,3912,3946,4472,4506,4540]⟩])),
     (31,.down ⟨[1,2,3,4,5,6,7,8,40,41,42,74,75,76,108,109,110,142,143,144,176,177,178,210,211],[]⟩ (.finish 1 [⟨0,0,1146,[314,348,382,416,450,484,518,552,586,620,654,688,908,942,976,1010,1044,1078,1112,1146,1180,1214,1248,1282,1502,1536,1570,1604,1638,1672,1706,1740,1774,1808,1842,1876,1910,1944,1978,2012,2046,2266,2300,2334,2368,2402,2436,2470,2504,2538]⟩])),
     (32,.finish 16 [⟨1,17,17,[17,289]⟩])]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem checked (L : ℕ) (h : 4 ≤ L) (h' : L ≤ 33) : verify L (tables L) = true := by
  interval_cases L <;> decide +kernel

end StepRows

namespace StepRows

variable {L : ℕ} {x F : ℕ → ℕ}

lemma beyond_tables (S : Shape L x F) (hl : 34 ≤ L) : Clean (L-1) x := by
  obtain ⟨a,G,S₁,D₁,rfl,rfl⟩ := S.children (by omega)
  obtain ⟨b,H,S₂,D₂,rfl,rfl⟩ := S₁.children (by omega)
  obtain ⟨c,I,_,D₃,rfl,rfl⟩ := S₂.children (by omega)
  have h₀ : L ≠ 7 := by omega
  have h₁ : L/2+1 ≠ 7 := by omega
  have h₂ : (L/2+1)/2+1 ≠ 7 := by omega
  rw [draw_eq h₀,draw_eq h₁,draw_eq h₂,reserve_eq h₁]
  rw [draw_eq h₁,draw_eq h₂] at D₁
  rw [draw_eq h₂] at D₂
  exact large_clean D₃ D₂ D₁.clean hl rfl rfl rfl rfl

lemma shape_clean (S : Shape L x F) : Clean (L-1) x := by
  by_cases hl : 34 ≤ L
  · exact beyond_tables S hl
  by_cases h4 : 4 ≤ L
  · exact verify_sound h4 S (checked _ h4 (by omega))
  cases S with
  | base D => exact D.clean
  | @step L a G h R D =>
    have he : L = 3 := by omega
    subst L
    rw [draw_eq (by decide)]
    cases R with
    | base _ => exact two_clean D
    | step h _ _ => omega

/-- One infinite word and its companion at every width. The companion
at position i is absent from the ordinary word's next L letters. -/
theorem exists_layout (L : ℕ) (hl : 2 ≤ L) :
    ∃ x F, Shape L x F ∧ Data (L-1) x F := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h : L = 2
    · subst L
      obtain ⟨F,D⟩ := data_of_clean ternary_clean ternary_bound
      exact ⟨ternary,F,.base D,D⟩
    obtain ⟨a,G,S,D⟩ := ih (L/2+1) (by omega) (by omega)
    have h3 : 3 ≤ L := by omega
    have R := Shape.step h3 S D
    exact ⟨_,_,R,draw_data h3 D (shape_clean R)⟩

end StepRows


/-- Choose the word before the length, so every prefix uses the same witness. -/
private theorem uniformWord (k : ℕ) (hk : 2 ≤ k) :
    ∃ y : ℕ → Fin (k + 2), ∀ n, OMA.S_arxiv_1810_01210.IsKThue k n y := by
  obtain ⟨x, F, _, D⟩ := StepRows.exists_layout (k + 1) (by omega)
  refine ⟨fun i => ⟨x i, D.bounded i⟩, ?_⟩
  intro n d hd i _ t ht _ h
  obtain ⟨hd₁, hdk⟩ := Finset.mem_Icc.mp hd
  apply D.clean i d t hd₁ hdk (Finset.mem_Icc.mp ht).1
  intro j hj
  exact congrArg Fin.val (h j (Finset.mem_range.mpr hj))

theorem result : OMA.R_arxiv_1810_01210_R2.H2 := by
  intro k hk
  obtain ⟨y, hy⟩ := uniformWord k hk
  exact fun n => ⟨y, hy n⟩

end Child1

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_01210.main := OMA.R_arxiv_1810_01210_R2.main Child0.result Child1.result
