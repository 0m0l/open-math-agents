import OMAStatements.S_mo_159600
import Mathlib

namespace OMA.Aux159600
open OMA.S_mo_159600
open Finset
lemma getDigit {I : Type*} [Fintype I] (w : I → ℕ) (B : ℕ) (hB : Fintype.card I < B)
    (k : ℕ) :
    (∑ i, B^(w i)) / B^k % B = (Finset.univ.filter fun i => w i = k).card := by
  classical
  have hpos : 0 < B := by omega
  have hp : 0 < B^k := pow_pos hpos _
  let lo := Finset.univ.filter (fun i => w i < k)
  let eqs := Finset.univ.filter (fun i => w i = k)
  let hi := Finset.univ.filter (fun i => k < w i)
  let l := ∑ i ∈ lo, B^(w i)
  let h := ∑ i ∈ hi, B^(w i - (k+1))
  have hbnd : eqs.card < B := lt_of_le_of_lt (Finset.card_le_univ _) hB
  have hl : l < B^k := by
    cases k with
    | zero => simp [l,lo]
    | succ k =>
      calc
        l ≤ ∑ i ∈ lo, B^k := by
          apply Finset.sum_le_sum
          intro i hmem
          exact Nat.pow_le_pow_right hpos (Nat.le_of_lt_succ (Finset.mem_filter.mp hmem).2)
        _ = lo.card * B^k := by simp
        _ < B * B^k := Nat.mul_lt_mul_of_pos_right ((Finset.card_le_univ _).trans_lt hB) (pow_pos hpos _)
        _ = _ := by rw [pow_succ']
  have hsum : (∑ i, B^w i) = l + B^k * (eqs.card + B*h) := by
    have hbreak : (∑ i, B^w i) = (∑ i ∈ lo, B^w i) + (∑ i ∈ eqs, B^w i) + ∑ i ∈ hi, B^w i := by
      simp only [lo, eqs, hi, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> omega
    rw [hbreak]
    have ee : (∑ i ∈ eqs, B^w i) = eqs.card * B^k := by
      calc
        _ = ∑ i ∈ eqs, B^k := Finset.sum_congr rfl fun i hmem => congrArg (B^·) (Finset.mem_filter.mp hmem).2
        _ = _ := by simp
    have eh : (∑ i ∈ hi, B^w i) = B^(k+1) * h := by
      rw [show h = ∑ i ∈ hi, B^(w i - (k+1)) from rfl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hm
      have := (Finset.mem_filter.mp hm).2
      rw [← pow_add]
      congr 1
      omega
    rw [ee,eh,pow_succ]
    dsimp only [l]
    ring
  rw [hsum, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hbnd]

noncomputable def bitsEquiv (k : ℕ) : Fin (2^k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun (v : Fin (2^k)) (d : Fin k) => v.val.testBit d.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hlt : i < k
      · exact congrFun h ⟨i,hlt⟩
      · have hi : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le hi), Nat.testBit_eq_false_of_lt (b.isLt.trans_le hi)]
    · simp)
def other {n k : ℕ} (p : Cell n) (d : Fin k) :
    Option (Cell n × Fin k) :=
  (neighbor p d.val).bind fun q => if h : opposite d.val < k then some (q, ⟨_,h⟩) else none
def compatible {n k : ℕ} (b : Cell n → Fin k → Bool) := ∀ p d,
  b p d = ((other p d).map (fun s => b s.1 s.2)).getD false
lemma solution_iff {n k : ℕ} (b : Cell n → Fin k → Bool) :
    IsSolution b ↔ Function.Bijective b ∧ compatible b := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro d
  have hx : (∃ (q : Cell n) (e : Fin k),
      neighbor p d.val = some q ∧ e.val = opposite d.val ∧ b q e = true) ↔
      ((other p d).map (fun s => b s.1 s.2)).getD false = true := by
    cases he : neighbor p d.val with
    | none => simp [other,he]
    | some q =>
      by_cases hh : opposite d.val < k
      · simp only [other, he, Option.bind_some, dif_pos hh, Option.map_some, Option.getD_some,
          Option.some.injEq]
        constructor
        · rintro ⟨_, e, rfl, h, hb⟩
          have ee : e = ⟨_,hh⟩ := Fin.ext h
          simpa [ee] using hb
        · intro hb
          exact ⟨_, _, rfl, rfl, hb⟩
      · simp [other,he,hh]
        grind
  rw [hx]
  exact Bool.eq_iff_iff.symm
lemma digits_unique (B : ℕ) (hB : 0 < B) {n : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B)
    (h : (∑ i, f i * B ^ i.val) = ∑ i, g i * B^i.val) : f = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at h
    have hz := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf _), Nat.mod_eq_of_lt (hg _)] at hz
    rw [hz, Nat.add_left_cancel_iff, Nat.mul_left_inj hB.ne'] at h
    have ht := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (fun i => hf _) (fun i => hg _) h
    funext i
    exact Fin.cases hz (fun i => congrFun ht i) i

abbrev Site := Cell 16 × Fin 8
abbrev Bin := Fin 256 ⊕ Site
def loc : Bin ≃ Fin 2304 :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv
def slot (s : Site) : ℕ := 257^(256 + 8*(16*s.1.1.val+s.1.2.val)+s.2.val)
lemma locL (t : Fin 256) : (loc (.inl t)).val = t.val := rfl
lemma locR (s : Site) : 257^(loc (.inr s)).val = slot s := by
  unfold slot
  congr 1
  change 256 + (s.2.val + 8*(s.1.2.val+16*s.1.1.val)) = _
  omega
def move (s : Site) : Site := (other s.1 s.2).getD s
def boundary (s : Site) := (other s.1 s.2).isNone
lemma moving0 (c : Fin 16) (d : Fin 8) :
    move (move (((0 : Fin 16),c),d)) = (((0 : Fin 16),c),d) ∧
      boundary (move (((0 : Fin 16),c),d)) = boundary (((0 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving1 (c : Fin 16) (d : Fin 8) :
    move (move (((1 : Fin 16),c),d)) = (((1 : Fin 16),c),d) ∧
      boundary (move (((1 : Fin 16),c),d)) = boundary (((1 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving2 (c : Fin 16) (d : Fin 8) :
    move (move (((2 : Fin 16),c),d)) = (((2 : Fin 16),c),d) ∧
      boundary (move (((2 : Fin 16),c),d)) = boundary (((2 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving3 (c : Fin 16) (d : Fin 8) :
    move (move (((3 : Fin 16),c),d)) = (((3 : Fin 16),c),d) ∧
      boundary (move (((3 : Fin 16),c),d)) = boundary (((3 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving4 (c : Fin 16) (d : Fin 8) :
    move (move (((4 : Fin 16),c),d)) = (((4 : Fin 16),c),d) ∧
      boundary (move (((4 : Fin 16),c),d)) = boundary (((4 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving5 (c : Fin 16) (d : Fin 8) :
    move (move (((5 : Fin 16),c),d)) = (((5 : Fin 16),c),d) ∧
      boundary (move (((5 : Fin 16),c),d)) = boundary (((5 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving6 (c : Fin 16) (d : Fin 8) :
    move (move (((6 : Fin 16),c),d)) = (((6 : Fin 16),c),d) ∧
      boundary (move (((6 : Fin 16),c),d)) = boundary (((6 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving7 (c : Fin 16) (d : Fin 8) :
    move (move (((7 : Fin 16),c),d)) = (((7 : Fin 16),c),d) ∧
      boundary (move (((7 : Fin 16),c),d)) = boundary (((7 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving8 (c : Fin 16) (d : Fin 8) :
    move (move (((8 : Fin 16),c),d)) = (((8 : Fin 16),c),d) ∧
      boundary (move (((8 : Fin 16),c),d)) = boundary (((8 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving9 (c : Fin 16) (d : Fin 8) :
    move (move (((9 : Fin 16),c),d)) = (((9 : Fin 16),c),d) ∧
      boundary (move (((9 : Fin 16),c),d)) = boundary (((9 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving10 (c : Fin 16) (d : Fin 8) :
    move (move (((10 : Fin 16),c),d)) = (((10 : Fin 16),c),d) ∧
      boundary (move (((10 : Fin 16),c),d)) = boundary (((10 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving11 (c : Fin 16) (d : Fin 8) :
    move (move (((11 : Fin 16),c),d)) = (((11 : Fin 16),c),d) ∧
      boundary (move (((11 : Fin 16),c),d)) = boundary (((11 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving12 (c : Fin 16) (d : Fin 8) :
    move (move (((12 : Fin 16),c),d)) = (((12 : Fin 16),c),d) ∧
      boundary (move (((12 : Fin 16),c),d)) = boundary (((12 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving13 (c : Fin 16) (d : Fin 8) :
    move (move (((13 : Fin 16),c),d)) = (((13 : Fin 16),c),d) ∧
      boundary (move (((13 : Fin 16),c),d)) = boundary (((13 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving14 (c : Fin 16) (d : Fin 8) :
    move (move (((14 : Fin 16),c),d)) = (((14 : Fin 16),c),d) ∧
      boundary (move (((14 : Fin 16),c),d)) = boundary (((14 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma moving15 (c : Fin 16) (d : Fin 8) :
    move (move (((15 : Fin 16),c),d)) = (((15 : Fin 16),c),d) ∧
      boundary (move (((15 : Fin 16),c),d)) = boundary (((15 : Fin 16),c),d) := by
  fin_cases c <;> revert d <;> decide +kernel
lemma move_aux (r c : Fin 16) (d : Fin 8) :
    move (move ((r,c),d)) = ((r,c),d) ∧ boundary (move ((r,c),d)) = boundary ((r,c),d) := by
  fin_cases r
  · exact moving0 c d
  · exact moving1 c d
  · exact moving2 c d
  · exact moving3 c d
  · exact moving4 c d
  · exact moving5 c d
  · exact moving6 c d
  · exact moving7 c d
  · exact moving8 c d
  · exact moving9 c d
  · exact moving10 c d
  · exact moving11 c d
  · exact moving12 c d
  · exact moving13 c d
  · exact moving14 c d
  · exact moving15 c d
lemma move_back (s : Site) : move (move s) = s := (move_aux s.1.1 s.1.2 s.2).1
lemma move_boundary (s : Site) : boundary (move s) = boundary s := (move_aux s.1.1 s.1.2 s.2).2
def turn : Site ≃ Site := { toFun := move, invFun := move, left_inv := move_back, right_inv := move_back }
def lit (a : Cell 16 → Fin 256) (s : Site) : ℕ := if (a s.1).val.testBit s.2.val then 1 else 0
def extra (a : Cell 16 → Fin 256) (s : Site) : ℕ := if boundary s then 1 else 1-lit a s
def coeff (a : Cell 16 → Fin 256) : Bin → ℕ
  | .inl t => (Finset.univ.filter fun p => a p = t).card
  | .inr s => lit a s + extra a (move s)
def weight (p : Cell 16) (t : Fin 256) : ℕ :=
  257 ^ t.val + (∑ d : Fin 8,
    let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
    match neighbor p d.val with
    | none => (bit + 1) * slot (p,d)
    | some q => bit * slot (p,d) + (1 - bit) * 257^(256 + 8*(16*q.1.val+q.2.val)+opposite d.val))
lemma oppLt (d : Fin 8) : opposite d.val < 8 := by fin_cases d <;> decide
lemma at_cell (a : Cell 16 → Fin 256) (p : Cell 16) :
    weight p (a p) = 257^(a p).val + ∑ d : Fin 8,
      (lit a (p,d) * slot (p,d) + extra a (p,d) * slot (move (p,d))) := by
  unfold weight
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  cases hh : neighbor p d.val with
  | none =>
    simp [lit,extra,boundary,move,other,hh,add_mul]
  | some q =>
    simp [lit,extra,boundary,move,other,hh,oppLt,slot]
lemma total (a : Cell 16 → Fin 256) :
    (∑ p, weight p (a p)) = ∑ j : Bin, coeff a j * 257^(loc j).val := by
  simp only [at_cell,Finset.sum_add_distrib,Fintype.sum_sum_type,locL,locR,coeff,add_mul]
  apply congrArg₂ (· + ·)
  · symm
    calc
      _ = ∑ t : Fin 256, ∑ p : Cell 16, if a p = t then 257^t.val else 0 := by
        simp [← Finset.sum_filter]
      _ = _ := by rw [Finset.sum_comm]; simp
  · apply congrArg₂ (· + ·)
    · exact (Fintype.sum_prod_type (fun s : Site => lit a s * slot s)).symm
    apply Eq.trans (Fintype.sum_prod_type (fun s : Site => extra a s * slot (move s))).symm
    let h := fun s : Site => extra a (move s) * slot s
    have he := Equiv.sum_comp turn h
    simpa only [h, turn, Equiv.coe_fn_mk, move_back] using he
def target16 := ∑ j : Fin 2304, (257 : ℕ)^j.val
lemma bounded_coeff (a : Cell 16 → Fin 256) (j : Bin) : coeff a j < 257 := by
  cases j with
  | inl t =>
    exact Nat.lt_of_le_of_lt (Finset.card_le_univ _) (by simp [Cell])
  | inr s =>
    have hl (v : Site) : lit a v ≤ 1 := by unfold lit; split <;> decide
    have hh : extra a (move s) ≤ 1 := by unfold extra; split <;> omega
    change lit a s + extra a (move s) < 257
    have := hl s
    omega
lemma exponent_eq (a : Cell 16 → Fin 256) :
    (∑ p, weight p (a p)) = target16 ↔ ∀ j, coeff a j = 1 := by
  rw [total]
  have hr := Equiv.sum_comp loc (fun j : Fin 2304 => coeff a (loc.symm j) * 257^j.val)
  simp only [Equiv.symm_apply_apply] at hr
  rw [hr]
  constructor
  · intro h
    have hh := digits_unique 257 (by decide) (fun j : Fin 2304 => coeff a (loc.symm j)) (fun _ => 1)
      (fun j => bounded_coeff a _) (fun _ => by decide) (by simpa only [one_mul, target16] using h)
    intro j
    simpa using congrFun hh (loc j)
  · intro h; simp [h,target16]
lemma site_valid (a : Cell 16 → Fin 256) (s : Site) :
    coeff a (.inr s) = 1 ↔ (bitsEquiv 8 (a s.1)) s.2 =
      ((other s.1 s.2).map (fun t => (bitsEquiv 8 (a t.1)) t.2)).getD false := by
  change lit a s + extra a (move s) = 1 ↔ _ = _
  unfold extra
  rw [move_boundary]
  cases he : other s.1 s.2 with
  | none =>
    simp only [boundary, he, Option.isNone_none, reduceIte, Option.map_none, Option.getD_none]
    change (if (a s.1).val.testBit s.2.val then 1 else 0) + 1 = 1 ↔ _ = false
    change _ ↔ (a s.1).val.testBit s.2.val = false
    cases (a s.1).val.testBit s.2.val <;> decide
  | some z =>
    simp only [boundary, he, Option.isNone_some, Bool.false_eq_true, reduceIte, Option.map_some, Option.getD_some]
    simp only [lit, move, he, Option.getD_some]
    change _ ↔ (a s.1).val.testBit s.2.val = (a z.1).val.testBit z.2.val
    cases (a s.1).val.testBit s.2.val <;> cases (a z.1).val.testBit z.2.val <;> decide
lemma is_encoding (a : Cell 16 → Fin 256) :
    (∑ p, weight p (a p)) = target16 ↔ IsSolution ((bitsEquiv 8) ∘ a) := by
  rw [exponent_eq,solution_iff]
  have hInv : (∀ t, coeff a (.inl t) = 1) ↔ Function.Bijective a := by
    rw [Function.bijective_iff_existsUnique]
    simp [coeff,Finset.card_eq_one_iff_existsUnique]
  have hEq : Function.Bijective ((bitsEquiv 8) ∘ a) ↔ Function.Bijective a :=
    (bitsEquiv 8).bijective.of_comp_iff' a
  rw [hEq, ← hInv]
  constructor
  · intro h; exact ⟨fun t => h (.inl t), fun p d => (site_valid a (p,d)).mp (h _)⟩
  · rintro ⟨h,hs⟩ (t|s)
    · exact h t
    · exact (site_valid a s).mpr (hs _ _)
def digitValue {P T : Type} [Fintype P] [Fintype T] (B : ℕ) (w : P → T → ℕ) (k : ℕ) :=
  (∏ p, ∑ t, B ^ w p t) / B^k % B
lemma wordFormula {P T : Type} [Fintype P] [Fintype T] [DecidableEq P] (B : ℕ) (w : P → T → ℕ) (k : ℕ)
    (h : Fintype.card (P → T) < B) :
    digitValue B w k = (Finset.univ.filter (fun a : P → T => (∑ p, w p (a p)) = k)).card := by
  unfold digitValue
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  exact getDigit _ _ h k
lemma bound16 : Fintype.card (Cell 16 → Fin 256) < 2^2049 := by
  simp only [Fintype.card_fun,Fintype.card_fin,Cell,Fintype.card_prod]
  change (2^8)^(16*16) < (2:ℕ)^2049
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by decide)
def withBase (b : ℕ) : ℕ :=
  let base : ℕ := b
  let slot (p : Cell 16) (d : ℕ) : ℕ :=
    257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
  let weight (p : Cell 16) (t : Fin 256) : ℕ :=
    257 ^ t.val + (∑ d : Fin 8,
      let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
      (let_mvar% ?bit := bit; (by exact diagonalCountValue.match_1 (fun _ => ℕ) (neighbor p d.val) (fun _ => (bit + 1) * slot p d.val) (fun q => bit * slot p d.val + (1 - bit) * slot q (opposite d.val)) : ℕ)))
  let target : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val
  ((∏ p : Cell 16, ∑ t : Fin 256, base ^ weight p t) / base ^ target) % base
lemma val_base : diagonalCountValue = withBase (2^2049) := by exact Eq.refl _
lemma formula_base (b : ℕ) : withBase b = digitValue b weight target16 := by
  unfold withBase digitValue target16
  dsimp only
  apply congrArg (fun z : ℕ => z / b^(∑ i : Fin 2304, (257 : ℕ)^i.val) % b)
  apply Finset.prod_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun n : ℕ => b^n)
  rfl
lemma value_eq : diagonalCountValue = digitValue (2^2049) weight target16 := val_base.trans (formula_base _)
lemma large_count : solutionCount 16 8 = diagonalCountValue := by
  classical
  let e : (Cell 16 → Fin 256) ≃ (Cell 16 → Fin 8 → Bool) := Equiv.arrowCongr (Equiv.refl _) (bitsEquiv 8)
  have he : Fintype.card {a : Cell 16 → Fin 256 // (∑ p, weight p (a p)) = target16} =
      solutionCount 16 8 := Fintype.card_congr (e.subtypeEquiv (fun a => is_encoding a))
  calc
    _ = _ := he.symm
    _ = _ := Fintype.card_subtype _
    _ = _ := (wordFormula _ weight target16 bound16).symm
    _ = _ := value_eq.symm
end OMA.Aux159600

namespace OMA.Aux159600
def wire (i d : ℕ) : ℕ :=
  match d with
  | 0 => if i < 4 then 24 else 12 + (i-4)
  | 1 => if i ≥ 12 then 24 else 12 + i
  | 2 => if i%4 = 0 then 24 else 3*(i/4) + (i%4-1)
  | _ => if i%4 = 3 then 24 else 3*(i/4) + i%4
def ones (n : ℕ) : ℕ := (1 <<< n)-1
def truth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j =>
    let w := 2^n
    if j = n then ones w <<< w
    else let m := truth n j; m ||| (m <<< w)
def fastVar (j : ℕ) := (ones (2^18) / ((1 <<< (2^j))+1)) <<< (2^j)
def inputMask (h j : ℕ) : ℕ :=
  if j < 18 then fastVar j else
    if j < 24 && h.testBit (j-18) then ones (2^18) else 0
def different (h i j : ℕ) : ℕ :=
  let diff := fun d => inputMask h (wire i d) ^^^ inputMask h (wire j d)
  diff 0 ||| diff 1 ||| diff 2 ||| diff 3
def validMask (h : ℕ) :=
  (List.range 16).foldl (fun acc i =>
    (List.range i).foldl (fun acc j => acc &&& different h i j) acc) (ones (2^18))
lemma ones_bit (n j : ℕ) : (ones n).testBit j = decide (j<n) := by simp [ones,Nat.shiftLeft_eq]
lemma truth_spec (n j i : ℕ) : (truth n j).testBit i = (decide (i < 2^n) && i.testBit j) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i = 0 <;> simp [truth,hi]
  | succ n ih =>
    rw [truth,pow_succ]
    by_cases hj : j = n
    · subst j; simp only [if_pos rfl, Nat.testBit_shiftLeft, ones_bit]
      by_cases ha : i < 2^n
      · rw [Nat.testBit_lt_two_pow ha]; simp [Nat.not_le_of_lt ha]
      · by_cases hb : i < 2^n * 2
        · have hbit : i.testBit n = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by simpa [pow_succ] using hb)
          simp [ones_bit, hbit, hb, show 2^n ≤ i by omega, show i-2^n < 2^n by omega]
        · simp [ones_bit,hb, show ¬ i - 2^n < 2^n by omega]
    · simp only [if_neg hj,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
      by_cases ha : i < 2^n
      · simp [ha, Nat.not_le_of_lt ha, show i < 2^n * 2 by omega]
      · by_cases hb : i < 2^n*2
        · have hl : i-2^n < 2^n := by omega
          have hrep : i = 2^n * 1 + (i-2^n) := by omega
          have hbits := Nat.testBit_two_pow_mul_add 1 hl j
          rw [← hrep] at hbits
          by_cases hjn : j < n
          · simp [ha,hb,hl,show 2^n ≤ i by omega, hbits, hjn]
          · have hm : n+1 ≤ j := by omega
            have h1 : (i-2^n).testBit j = false := Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
            have h2 : i.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa [pow_succ] using hb : i < 2^(n+1)) (Nat.pow_le_pow_right (by decide) hm))
            simp [ha,hb,hl,h1,h2]
        · simp [ha,hb,show ¬ i-2^n < 2^n by omega]

abbrev Config := Fin 64 × Fin (2^18)
def code (q : Config) : Fin (2^24) := (@finProdFinEquiv 64 (2^18)) q
def value (q : Config) (j : ℕ) := if j < 24 then (code q).val.testBit j else false
lemma fast_truth (j : ℕ) (hj : j < 18) : fastVar j = truth 18 j := by
  interval_cases j <;> decide +kernel
lemma mask_value (q : Config) (j : ℕ) :
    (inputMask q.1.val j).testBit q.2.val = value q j := by
  have hrep : (code q).val = 2^18*q.1.val+q.2.val := Nat.add_comm _ _
  unfold inputMask value
  rw [hrep,Nat.testBit_two_pow_mul_add _ q.2.isLt]
  by_cases hj : j < 18
  · simp [hj,show j < 24 by omega,fast_truth _ hj,truth_spec,q.2.isLt]
  · by_cases hk : j < 24
    · cases hh : q.1.val.testBit (j-18) <;> simp [hj,hk,hh,ones_bit,q.2.isLt]
    · simp [hj,hk]
def colored (q : Config) (i d : ℕ) := value q (wire i d)
lemma different_spec (q : Config) (i j : ℕ) :
    (different q.1.val i j).testBit q.2.val = true ↔
      ¬ ∀ d : Fin 4, colored q i d.val = colored q j d.val := by
  simp only [different,Nat.testBit_or,Nat.testBit_xor,mask_value,colored]
  simp [Fin.forall_fin_succ]
  grind
lemma fold_mask {α : Type*} (l : List α) (f : α → ℕ) (acc k : ℕ) :
    (l.foldl (fun v a => v &&& f a) acc).testBit k = true ↔
      acc.testBit k = true ∧ ∀ a ∈ l, (f a).testBit k = true := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, and_assoc]
lemma valid_spec (q : Config) :
    (validMask q.1.val).testBit q.2.val = true ↔
      Function.Injective (fun (i : Fin 16) (d : Fin 4) => colored q i.val d.val) := by
  have hh (l : List ℕ) (acc : ℕ) :
      (l.foldl (fun v i => (List.range i).foldl (fun w j => w &&& different q.1.val i j) v) acc).testBit q.2.val = true ↔
        acc.testBit q.2.val = true ∧ ∀ i ∈ l, ∀ j < i, ¬∀ d : Fin 4, colored q i d = colored q j d := by
    induction l generalizing acc with
    | nil => simp
    | cons i l ih =>
      simp [ih,fold_mask,different_spec,and_assoc]
  rw [validMask,hh]
  simp only [ones_bit, decide_eq_true_eq, q.2.isLt, true_and,List.mem_range]
  constructor
  · intro h i j he
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact False.elim (h _ j.isLt _ h₁ (fun d => congrFun he.symm d))
    · exact h₁
    · exact False.elim (h _ i.isLt _ h₁ (fun d => congrFun he d))
  · intro h i hi j hj he
    have e := h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj.trans hi⟩) (funext he)
    exact (Nat.ne_of_gt hj) (congrArg Fin.val e)
def known : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [259803,259806,259827,259830,259995,259998,260019,260022,261339,261342,261363,261366,261531,261534,261555,261558]
  | 4 => []
  | 5 => []
  | 6 => [259515,259518,259899,259902,260539,260542]
  | 7 => [128499,128502,128699,128702,129523,129526,130363,130366,228763,243134,244158,245177,251323,251638,252347,253372,255707,257462]
  | 8 => []
  | 9 => [261747,261750,261835,261838,261843,261846]
  | 10 => [260043,260046,260595,260598,261435,261438,261723,261726]
  | 11 => [196051,196054,196067,196070,196251,196254,196403,196406,229067,229075,229147,243407,243446,243518,244175,244214,245489,245561,251611,251623,251707,252379,252391,253366,253660,253756,257435,257750,257766,257846]
  | 12 => []
  | 13 => [253558,253654,257691,257739]
  | 14 => [251382,255419,255947,257627]
  | 15 => [120254,120307,120510,120563,122356,122612,191902,191955,191971,192158,192211,192227,224667,224715,224923,224971,234998,235254,237044,237300,239055,239079,239311,239335,241081,241084,241337,241340,247223,247227,247255,247259,247479,247483,247511,247515,249270,249274,249302,249306,249526,249530,249558,249562]
  | 16 => []
  | 17 => [260043,260046,260051,260054,261723,261726,261811,261814]
  | 18 => []
  | 19 => [127963,127966,128635,128638,130531,130534,130867,130870,196379,196382,196499,196502,196515,196518,227062,228955,229259,229267,242639,242678,243419,244862,245135,245174,245369,245681,250843,250855,253051,253339,253351,253564,253852,257654,257942,257958]
  | 20 => []
  | 21 => [128923,128926,130291,130294,244926,251862,253115,255947,257627]
  | 22 => [245177]
  | 23 => [95934,97747,111550,113086,114161,123867,124539,125403,126422,126886,192115,192286,218870,220571,224859,225051,234486,236022,238543,238567,239323,240079,240103,241078,241273,241276,241465,241468,246743,246747,248279,248283,249462,249466,249654,249658]
  | 24 => []
  | 25 => []
  | 26 => [243295,243443]
  | 27 => [122167,122270,210527,210558,210647,210678,218831,218855,235227,236982,241039,241063,249143,249147,249239,249243]
  | 28 => []
  | 29 => [120734,120787,122046,122099,236790,239503,240871,247703,247707,248951,248955,249015,249019]
  | 30 => [237044,239199,239291,241081,241084,241126]
  | 31 => [87742,89555,105916,105958,118078,118183,118234,175422,175527,183607,183703,202486,206431,206495,206567,214647,214711,214735,216475,231131,232886]
  | 32 => []
  | 33 => []
  | 34 => [259035,259038,259547,259550,259707,259710,261307,261310]
  | 35 => [127739,127742,128251,128254,130171,130174,227035,228790,242430,242942,243449,245147,250619,251131,251644,255734]
  | 36 => []
  | 37 => [228766]
  | 38 => [227774,254939,255611]
  | 39 => [96758,97598,123643,190195,211359,211390,212379,212410,220601,220604,222939,224694,239353,239356,246519,246523,247542,247546]
  | 40 => []
  | 41 => [228979,229150]
  | 42 => [194459,194462,195827,195830,226294,227283,227830,228670,229067,250619,251868,252155,255958,257211]
  | 43 => [120572,163302,163638,177854,179667,186043,209879,209910,211415,211446,212571,212602,212763,212794,218063,218087,218843,219599,219623,220598,220793,220796,220985,220988,224886,225078,234459,235995,239350,241051]
  | 44 => []
  | 45 => [220630]
  | 46 => [190366,190419,191678,191731,218102,223131,224971,246519,246523,247766,247770,249078,249082]
  | 47 => [86974,89585,89588,116474,173758,175571,181943,181991,201718,204274,204276,205727,205799,208283,208316,208355,208475,208508,213943,213967,214747,216502,216505,216526,216694,216697,230363,231158,232921,232922]
  | 48 => []
  | 49 => [227059,227278,227286,229043,229262,229270]
  | 50 => [242939,243166,243673,244923,245150,245657]
  | 51 => [95486,97766,98102,112091,163510,163750,179995,180115,210143,210174,210391,210422,210651,210682,210899,210930,212127,212158,212375,212406,212635,212666,212883,212914,218575,218599,218873,218876,220559,220583,220857,220860,222966,223206,224950,225190,234971,235481,236955,237465]
  | 52 => []
  | 53 => [95931,96158,97523,97750,212127,212367,219094,220347]
  | 54 => [212410,239577,239580,239867]
  | 55 => [79771,79802,80287,80318,81363,81394,93430,94118,109019,174035,202738,202740,203254,204187,206555,206588,206819,207071,207335,208310,208667,208700,214774,214777,214990,215287,215503,216886,216889,231385,231386,231899]
  | 56 => []
  | 57 => [210527,210647,218747,218831]
  | 58 => [177851,178078,179443,179670,210555,210639,210930,235257,235467,239574,240827]
  | 59 => [87801,87804,88011,89278,89399,104409,145055,145086,145183,145214,146647,146678,153487,154855,169883,202459,204214,206582,208031,208159,208295,216247,216375,216463,232859]
  | 60 => []
  | 61 => [87795,87966,89331,89502,206431,206495,206735,207967,208031,208271,214651,214715,214735,214935,216187,216251,216271,216471]
  | 62 => [173811,173982,175347,175518,202723,202738,202740,204259,204274,204276,206459,206543,206780,206822,207995,208079,208316,208358,231161,231162,231371,231382,232697,232698,232907,232918]
  | 63 => [71610,71612,71635,71654,73146,73148,73171,73190,83705,83774,83879,83915,85241,85310,85415,85451,100302,100313,100314,101838,101849,101850,140990,141015,141118,141223,142526,142551,142654,142759,149175,149223,149303,150711,150759,150839,198363,198366,198387,198390,198555,198558,198579,198582,199899,199902,199923,199926,200091,200094,200115,200118]
  | _ => []
def listed (xs : List ℕ) := (xs.map fun x => (1 : ℕ) <<< x).sum
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
lemma allBlocks (h : Fin 64) : validMask h.val = listed (known h.val) := by
  fin_cases h <;> decide +kernel
open OMA.S_mo_159600
def addr (p : Cell 4) (d : Fin 4) : Option (Fin 24) :=
  let j := wire (finProdFinEquiv p).val d.val
  if h : j < 24 then some ⟨j,h⟩ else none
def sample (j : Fin 24) : Cell 4 × Fin 4 :=
  if hj : j.val < 12 then ((⟨j.val / 3,by omega⟩,⟨j.val % 3,by omega⟩),3)
  else ((⟨(j.val-12)/4,by omega⟩,⟨(j.val-12)%4, by omega⟩),1)
lemma addr_sample (j : Fin 24) : addr (sample j).1 (sample j).2 = some j := by
  fin_cases j <;> decide +kernel
lemma addr_other (p : Cell 4) (d : Fin 4) :
    (other p d).bind (fun s => addr s.1 s.2) = addr p d := by
  obtain ⟨r,c⟩ := p
  fin_cases r <;> fin_cases c <;> fin_cases d <;> decide +kernel
lemma sample_rule (p : Cell 4) (d : Fin 4) :
    (addr p d = none → other p d = none) ∧
      ((p,d) = sample ((addr p d).getD 0) ∨ other p d = some (sample ((addr p d).getD 0)) ∨ addr p d = none) := by
  obtain ⟨r,c⟩ := p
  fin_cases r <;> fin_cases c <;> revert d <;> decide +kernel
def paint (v : Fin 24 → Bool) (p : Cell 4) (d : Fin 4) := ((addr p d).map v).getD false
lemma paint_ok (v : Fin 24 → Bool) : compatible (paint v) := by
  intro p d
  have hh := addr_other p d
  cases he : other p d with
  | none =>
    simp only [he, Option.bind_none] at hh
    simp [paint,he,← hh]
  | some s =>
    simp only [he, Option.bind_some] at hh
    simp [paint,he,hh]
def colors : (Fin 24 → Bool) ≃ {b : Cell 4 → Fin 4 → Bool // compatible b} where
  toFun v := ⟨paint v, paint_ok v⟩
  invFun b j := b.val (sample j).1 (sample j).2
  left_inv v := by funext j; simp [paint,addr_sample]
  right_inv b := by
    apply Subtype.ext
    funext p d
    have hs := sample_rule p d
    cases ha : addr p d with
    | none =>
      have ht := hs.1 ha
      simpa [paint,ha,ht] using (b.2 p d).symm
    | some j =>
      have hh := hs.2
      simp only [ha,Option.getD_some,Option.some_ne_none,or_false] at hh
      simp only [paint,ha,Option.map_some,Option.getD_some]
      rcases hh with hs|hs
      · rw [← hs]
      · simpa [hs] using (b.2 p d).symm
noncomputable def fromConfig : Config ≃ {b : Cell 4 → Fin 4 → Bool // compatible b} :=
  ((@finProdFinEquiv 64 (2^18)).trans (bitsEquiv 24)).trans colors
lemma from_apply (q : Config) (p : Cell 4) (d : Fin 4) :
    (fromConfig q).val p d = colored q (finProdFinEquiv p).val d.val := by
  change ((addr p d).map ((bitsEquiv 24) (code q))).getD false = _
  simp only [addr,colored,value]
  split <;> rfl
def bitOK (q : Config) : Prop := (validMask q.1.val).testBit q.2.val = true
noncomputable def boardEquiv : {q : Config // bitOK q} ≃ {b : Cell 4 → Fin 4 → Bool // IsSolution b} := by
  let pred := fun b : {b : Cell 4 → Fin 4 → Bool // compatible b} => Function.Bijective b.val
  have hc : ∀ q, bitOK q ↔ pred (fromConfig q) := by
    intro q
    rw [bitOK,valid_spec]
    change Function.Injective _ ↔ Function.Bijective (fromConfig q).val
    rw [Fintype.bijective_iff_injective_and_card]
    have hs : Fintype.card (Cell 4) = Fintype.card (Fin 4 → Bool) := by simp [Cell]
    rw [and_iff_left hs]
    have he : (fromConfig q).val = (fun (i : Fin 16) (d : Fin 4) => colored q i.val d.val) ∘ finProdFinEquiv :=
      funext (fun p => funext (from_apply q p))
    rw [he]
    exact (Function.Injective.of_comp_iff' _ (@finProdFinEquiv 4 4).bijective).symm
  refine (fromConfig.subtypeEquiv hc).trans ?_
  exact { toFun := fun b => ⟨b.val.val, (solution_iff _).mpr ⟨b.2,b.val.2⟩⟩
          invFun := fun b => ⟨⟨b.val, ((solution_iff b.val).mp b.2).2⟩, ((solution_iff b.val).mp b.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
lemma known_props (h : Fin 64) :
    (known h.val).SortedLT ∧ ∀ k ∈ known h.val, k < 2^18 := by
  fin_cases h <;> decide +kernel
lemma bit_known (q : Config) : bitOK q ↔ q.2.val ∈ known q.1.val := by
  unfold bitOK
  rw [allBlocks, ← Nat.mem_bitIndices]
  have he (xs : List ℕ) : listed xs = (xs.map (fun i => 2^i)).sum := by
    simp [listed,Nat.shiftLeft_eq]
  rw [he,Nat.bitIndices_sum_map_two_pow (known_props q.1).1]
def byRows : {q : Config // bitOK q} ≃ (Σ h : Fin 64, ↥(known h.val).toFinset) where
  toFun q := ⟨q.val.1, q.val.2.val, List.mem_toFinset.mpr ((bit_known q.val).mp q.2)⟩
  invFun p :=
    ⟨(p.1, ⟨p.2.val, (known_props p.1).2 _ (List.mem_toFinset.mp p.2.2)⟩), (bit_known _).mpr (List.mem_toFinset.mp p.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma rowSum : (∑ h : Fin 64, (known h.val).length) = 652 := by decide +kernel
lemma small_count : solutionCount 4 4 = 652 := by
  classical
  calc
    _ = Fintype.card {q : Config // bitOK q} := (Fintype.card_congr boardEquiv).symm
    _ = _ := Fintype.card_congr byRows
    _ = ∑ h : Fin 64, (known h.val).length := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro h _
      rw [Fintype.card_coe, List.toFinset_card_of_nodup (known_props h).1.pairwise.nodup]
    _ = _ := rowSum
end OMA.Aux159600

theorem OMA.solution : type_of% @OMA.S_mo_159600.main := by
  exact ⟨OMA.Aux159600.small_count, OMA.Aux159600.large_count⟩
