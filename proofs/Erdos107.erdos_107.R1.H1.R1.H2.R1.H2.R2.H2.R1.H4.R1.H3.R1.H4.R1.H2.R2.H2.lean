import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2
import Mathlib.Data.Finset.Card
-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4.R1.H2.R2.H2
-- Credit: @sdphadke
-- Resolution-certificate proof (3030 rows, 16 sections)
namespace E
abbrev MC := Nat × Nat
def Sat (v : Nat → Bool) (c : MC) : Prop :=
  ∃ i, (Nat.testBit c.1 i ∧ v i = true) ∨ (Nat.testBit c.2 i ∧ v i = false)
def comb2 (n : Nat) : Nat := n * (n - 1) / 2
def comb3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
def vid (a b c : Nat) : Nat :=
  comb3 16 - comb3 (16 - a) + comb2 (15 - a) - comb2 (16 - b) + (c - b - 1) + 1
def triples : List (Nat × Nat × Nat) :=
  (List.range 16).flatMap fun a =>
    (List.range 16).flatMap fun b =>
      (List.range 16).filterMap fun c =>
        if a < b ∧ b < c then some (a, b, c) else none
theorem triples_get_vid : ∀ a b c : Fin 16, a < b → b < c →
    triples[vid a.val b.val c.val - 1]? = some (a.val, b.val, c.val) := by
  decide +kernel
def gval (g : Fin 16 → Fin 16 → Fin 16 → Bool) (n : Nat) : Bool :=
  match triples[n]? with
  | some (a, b, c) =>
      if ha : a < 16 then if hb : b < 16 then if hc : c < 16 then
        g ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ else false else false else false
  | none => false
theorem gv_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {a b c : Fin 16}
    (hab : a < b) (hbc : b < c) :
    gval g (vid a.val b.val c.val - 1) = g a b c := by
  unfold gval
  rw [triples_get_vid a b c hab hbc]
  simp [a.isLt, b.isLt, c.isLt]
def litMask (l : Int) : MC :=
  if l < 0 then (0, 1 <<< (l.natAbs - 1)) else (1 <<< (l.natAbs - 1), 0)
def clo_ (lits : List Int) : MC :=
  lits.foldl (fun acc l => let m := litMask l; (acc.1 ||| m.1, acc.2 ||| m.2)) (0, 0)
theorem testBit_one_shiftLeft_self (n : Nat) : Nat.testBit (1 <<< n) n = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp
theorem foldl_clause_bit {l : Int} :
    ∀ (lits : List Int) (acc : MC), l ∈ lits →
      (0 < l → Nat.testBit (lits.foldl
        (fun acc l => let m := litMask l; (acc.1 ||| m.1, acc.2 ||| m.2)) acc).1
        (l.natAbs - 1) = true) ∧
      (l < 0 → Nat.testBit (lits.foldl
        (fun acc l => let m := litMask l; (acc.1 ||| m.1, acc.2 ||| m.2)) acc).2
        (l.natAbs - 1) = true) := by
  intro lits
  induction lits with
  | nil => intro acc h; cases h
  | cons x xs IH =>
    intro acc h
    simp only [List.foldl_cons]
    cases h with
    | head =>
      constructor
      · intro hl
        have hbit : Nat.testBit (acc.1 ||| (litMask l).1) (l.natAbs - 1) = true := by
          rw [Nat.testBit_or]
          have : (litMask l).1 = 1 <<< (l.natAbs - 1) := by
            unfold litMask
            rw [if_neg (by omega : ¬ l < 0)]
          rw [this, testBit_one_shiftLeft_self]
          simp
        have hpres : ∀ (ys : List Int) (a2 : MC),
            Nat.testBit a2.1 (l.natAbs - 1) = true →
            Nat.testBit (ys.foldl
              (fun acc l => let m := litMask l; (acc.1 ||| m.1, acc.2 ||| m.2)) a2).1
              (l.natAbs - 1) = true := by
          intro ys
          induction ys with
          | nil => intro a2 h2; exact h2
          | cons y ys IH2 =>
            intro a2 h2
            simp only [List.foldl_cons]
            apply IH2
            show Nat.testBit (a2.1 ||| (litMask y).1) (l.natAbs - 1) = true
            rw [Nat.testBit_or, h2]
            simp
        exact hpres xs _ hbit
      · intro hl
        have hbit : Nat.testBit (acc.2 ||| (litMask l).2) (l.natAbs - 1) = true := by
          rw [Nat.testBit_or]
          have : (litMask l).2 = 1 <<< (l.natAbs - 1) := by
            unfold litMask
            rw [if_pos hl]
          rw [this, testBit_one_shiftLeft_self]
          simp
        have hpres : ∀ (ys : List Int) (a2 : MC),
            Nat.testBit a2.2 (l.natAbs - 1) = true →
            Nat.testBit (ys.foldl
              (fun acc l => let m := litMask l; (acc.1 ||| m.1, acc.2 ||| m.2)) a2).2
              (l.natAbs - 1) = true := by
          intro ys
          induction ys with
          | nil => intro a2 h2; exact h2
          | cons y ys IH2 =>
            intro a2 h2
            simp only [List.foldl_cons]
            apply IH2
            show Nat.testBit (a2.2 ||| (litMask y).2) (l.natAbs - 1) = true
            rw [Nat.testBit_or, h2]
            simp
        exact hpres xs _ hbit
    | tail _ hmem => exact IH _ hmem
theorem sco_ {v : Nat → Bool} {lits : List Int} {l : Int}
    (hl : l ∈ lits)
    (h : (0 < l ∧ v (l.natAbs - 1) = true) ∨ (l < 0 ∧ v (l.natAbs - 1) = false)) :
    Sat v (clo_ lits) := by
  refine ⟨l.natAbs - 1, ?_⟩
  rcases h with ⟨hpos, hv⟩ | ⟨hneg, hv⟩
  · left
    exact ⟨(foldl_clause_bit lits (0, 0) hl).1 hpos, hv⟩
  · right
    exact ⟨(foldl_clause_bit lits (0, 0) hl).2 hneg, hv⟩
theorem mp_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {S : Fin 16 → Prop} {t : Bool}
    (hpacket : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (hchain : ∀ a, S a → ∀ b, S b → ∀ c, S c → a < b → b < c →
      (∀ x, S x → a < x → x < c → x = b) → g a b c = t)
    {a b c : Fin 16} (ha : S a) (hb : S b) (hc : S c)
    (hab : a < b) (hbc : b < c) : g a b c = t := by
  suffices H : ∀ n m : Nat, m ≤ n → ∀ a b c : Fin 16, S a → S b → S c →
      a < b → b < c → c.val - a.val = m → g a b c = t from
    H _ _ (Nat.le_refl _) a b c ha hb hc hab hbc rfl
  intro n
  induction n with
  | zero =>
    intro m hm a b c ha hb hc hab hbc hn
    omega
  | succ n IHn =>
    intro m hm a b c ha hb hc hab hbc hn
    have IH : ∀ m : Nat, m < c.val - a.val → ∀ a b c : Fin 16, S a → S b → S c →
        a < b → b < c → c.val - a.val = m → g a b c = t := by
      intro m' hm' a' b' c' ha' hb' hc' hab' hbc' hn'
      exact IHn m' (by omega) a' b' c' ha' hb' hc' hab' hbc' hn'
    by_cases hconsec : ∀ x, S x → a < x → x < c → x = b
    · exact hchain a ha b hb c hc hab hbc hconsec
    · have hex : ∃ x, S x ∧ a < x ∧ x < c ∧ x ≠ b := by
        apply Classical.byContradiction
        intro h
        apply hconsec
        intro x hx hax hxc
        by_cases hxb : x = b
        · exact hxb
        · exact absurd ⟨x, hx, hax, hxc, hxb⟩ h
      obtain ⟨d, hdS, had, hdc, hdb⟩ := hex
      have quad : ∀ {w x y z : Fin 16}, w < x → x < y → y < z →
          g w x y = t → g x y z = t → g w x z = t ∧ g w y z = t := by
        intro w x y z hwx hxy hyz h1 h2
        rcases hpacket w x y z hwx hxy hyz with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨e1 ▸ h1, e2 ▸ e1 ▸ h1⟩
        · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
        · exact ⟨e1 ▸ e2 ▸ h2, e2 ▸ h2⟩
      have hv1 : a.val < b.val := hab
      have hv2 : b.val < c.val := hbc
      have hv3 : a.val < d.val := had
      have hv4 : d.val < c.val := hdc
      by_cases hdb' : d < b
      · have e1 : g a d b = t :=
          IH (b.val - a.val) (by omega) a d b ha hdS hb had hdb' rfl
        have e2 : g d b c = t :=
          IH (c.val - d.val) (by omega) d b c hdS hb hc hdb' hbc rfl
        exact (quad had hdb' hbc e1 e2).2
      · have hbd : b < d := by
          have h1 : d.val ≠ b.val := fun h => hdb (Fin.ext h)
          have h2 : ¬ d.val < b.val := hdb'
          show b.val < d.val
          omega
        have e1 : g a b d = t :=
          IH (d.val - a.val) (by omega) a b d ha hb hdS hab hbd rfl
        have e2 : g b d c = t :=
          IH (c.val - b.val) (by omega) b d c hb hdS hc hbd hdc rfl
        exact (quad hab hbd hdc e1 e2).1
def SortedL : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ SortedL xs
theorem sortedL_filter {p : Nat → Bool} :
    ∀ l : List Nat, SortedL l → SortedL (l.filter p)
  | [], _ => trivial
  | x :: xs, h => by
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · rw [if_pos hp]
      constructor
      · intro y hy
        exact h.1 y (List.mem_filter.mp hy).1
      · exact sortedL_filter xs h.2
    · rw [if_neg hp]
      exact sortedL_filter xs h.2
def elems (mask : Nat) : List Nat :=
  (List.range 16).filter (fun i => (mask >>> i) &&& 1 = 1)
theorem mem_elems {mask i : Nat} :
    i ∈ elems mask ↔ i < 16 ∧ (mask >>> i) &&& 1 = 1 := by
  unfold elems
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem sortedL_range16 : SortedL (List.range 16) := by
  show SortedL [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  unfold SortedL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩ <;> intro y hy <;> simp at hy <;> omega
theorem sortedL_elems (mask : Nat) : SortedL (elems mask) :=
  sortedL_filter _ sortedL_range16
def cv_ : List Nat → List Nat
  | a :: b :: c :: rest => vid a b c :: cv_ (b :: c :: rest)
  | _ => []
theorem le_of_mem_sorted_tail {x : Nat} {xs : List Nat} (h : SortedL (x :: xs))
    {y : Nat} (hy : y ∈ x :: xs) : x ≤ y := by
  cases hy with
  | head => exact Nat.le_refl x
  | tail _ hy => exact Nat.le_of_lt (h.1 y hy)
theorem consec_mem_of_chain : ∀ (l : List Nat) (a b c : Nat), SortedL l →
    a ∈ l → b ∈ l → c ∈ l → a < b → b < c →
    (∀ x ∈ l, a < x → x < c → x = b) → vid a b c ∈ cv_ l
  | [], a, b, c, _, ha, _, _, _, _, _ => by cases ha
  | [x], a, b, c, _, ha, hb, _, hab, _, _ => by
    cases ha with
    | head => cases hb with
      | head => omega
      | tail _ h => cases h
    | tail _ h => cases h
  | [x, y], a, b, c, _, ha, hb, hc, hab, hbc, _ => by
    have hmem : ∀ z ∈ [x, y], z = x ∨ z = y := by
      intro z hz
      cases hz with
      | head => exact Or.inl rfl
      | tail _ hz => cases hz with
        | head => exact Or.inr rfl
        | tail _ hz => cases hz
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl <;>
      rcases hmem c hc with rfl | rfl <;> omega
  | x :: y :: z :: rest, a, b, c, h, ha, hb, hc, hab, hbc, hbetween => by
    have hxy : x < y := h.1 y (by simp)
    have hxz : x < z := h.1 z (by simp)
    have hyz : y < z := h.2.1 z (by simp)
    by_cases hax : a = x
    · subst hax
      have hyb : y ≤ b := le_of_mem_sorted_tail h.2 (by
        cases hb with
        | head => exfalso; omega
        | tail _ hb => exact hb)
      have hby : b = y := by
        by_cases h' : y < b
        · have := hbetween y (by simp) hxy (by omega)
          omega
        · omega
      subst hby
      have hzc : z ≤ c := le_of_mem_sorted_tail h.2.2 (by
        cases hc with
        | head => exfalso; omega
        | tail _ hc => cases hc with
          | head => exfalso; omega
          | tail _ hc => exact hc)
      have hcz : c = z := by
        by_cases h' : z < c
        · have := hbetween z (by simp) hxz h'
          omega
        · omega
      subst hcz
      exact List.Mem.head _
    · -- a, b, c all in the tail y :: z :: rest
      have hxa : x ≤ a := le_of_mem_sorted_tail h ha
      have ha' : a ∈ y :: z :: rest := by
        cases ha with
        | head => exact absurd rfl hax
        | tail _ ha => exact ha
      have hb' : b ∈ y :: z :: rest := by
        cases hb with
        | head => exfalso; omega
        | tail _ hb => exact hb
      have hc' : c ∈ y :: z :: rest := by
        cases hc with
        | head => exfalso; omega
        | tail _ hc => exact hc
      have ih := consec_mem_of_chain (y :: z :: rest) a b c h.2 ha' hb' hc' hab hbc
        (fun w hw haw hwc => hbetween w (List.Mem.tail x hw) haw hwc)
      exact List.Mem.tail _ ih
theorem not_sat_clauseOf {v : Nat → Bool} {lits : List Int}
    (h : ¬ Sat v (clo_ lits)) :
    ∀ l ∈ lits, (0 < l → v (l.natAbs - 1) = false) ∧
                 (l < 0 → v (l.natAbs - 1) = true) := by
  intro l hl
  constructor
  · intro hpos
    cases hv : v (l.natAbs - 1) with
    | false => rfl
    | true => exact absurd (sco_ hl (Or.inl ⟨hpos, hv⟩)) h
  · intro hneg
    cases hv : v (l.natAbs - 1) with
    | true => rfl
    | false => exact absurd (sco_ hl (Or.inr ⟨hneg, hv⟩)) h
def moc_ (sgn mask : Nat) : MC :=
  clo_ ((cv_ (elems mask)).map
    (fun v : Nat => if sgn = 1 then (v : Int) else -(v : Int)))
def joc_ (ma mb : Nat) : MC :=
  clo_ ((cv_ (elems ma)).map (fun v : Nat => (v : Int)) ++
            (cv_ (elems mb)).map (fun v : Nat => -(v : Int)))
theorem chain_of_consec {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {mask : Nat} {t : Bool}
    (hconsec : ∀ a b c : Fin 16, a < b → b < c →
      vid a.val b.val c.val ∈ cv_ (elems mask) → g a b c = t) :
    ∀ a, Nat.testBit mask a.val = true → ∀ b, Nat.testBit mask b.val = true →
      ∀ c, Nat.testBit mask c.val = true → a < b → b < c →
      (∀ x, Nat.testBit mask x.val = true → a < x → x < c → x = b) →
      g a b c = t := by
  intro a ha b hb c hc hab hbc hbetween
  apply hconsec a b c hab hbc
  have hmem : ∀ x : Fin 16, Nat.testBit mask x.val = true → x.val ∈ elems mask := by
    intro x hx
    rw [mem_elems]
    refine ⟨x.isLt, ?_⟩
    unfold Nat.testBit at hx
    simpa using hx
  apply consec_mem_of_chain (elems mask) a.val b.val c.val (sortedL_elems mask)
    (hmem a ha) (hmem b hb) (hmem c hc) hab hbc
  intro x hx hax hxc
  rw [mem_elems] at hx
  have := hbetween ⟨x, hx.1⟩ (by
    show Nat.testBit mask x = true
    unfold Nat.testBit
    simpa using hx.2) hax hxc
  exact congrArg Fin.val this
theorem smc_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {sgn mask : Nat} (hsgn : sgn = 0 ∨ sgn = 1)
    (hpacket : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (hcontra : (∀ a b c : Fin 16,
        Nat.testBit mask a.val = true → Nat.testBit mask b.val = true →
        Nat.testBit mask c.val = true → a < b → b < c →
        g a b c = (if sgn = 1 then false else true)) → False) :
    Sat (gval g) (moc_ sgn mask) := by
  apply Classical.byContradiction
  intro hnot
  apply hcontra
  intro a b c ha hb hc hab hbc
  have hchain := chain_of_consec (mask := mask)
    (t := if sgn = 1 then false else true) (by
      intro a' b' c' hab' hbc' hvid
      have hlit : (if sgn = 1 then (vid a'.val b'.val c'.val : Int)
                   else -(vid a'.val b'.val c'.val : Int)) ∈
          (cv_ (elems mask)).map
            (fun v : Nat => if sgn = 1 then (v : Int) else -(v : Int)) :=
        List.mem_map_of_mem hvid
      have hvals := not_sat_clauseOf hnot _ hlit
      have hvidpos : 0 < vid a'.val b'.val c'.val := by
        have h1 : a'.val < b'.val := hab'
        have h2 : b'.val < c'.val := hbc'
        have h3 := a'.isLt
        have h4 := b'.isLt
        have h5 := c'.isLt
        unfold vid comb2 comb3
        omega
      rcases hsgn with rfl | rfl
      · simp only [if_neg (by decide : ¬ (0 : Nat) = 1)] at hvals ⊢
        have hv := hvals.2 (by omega)
        rw [Int.natAbs_neg, Int.natAbs_natCast] at hv
        rw [gv_ hab' hbc'] at hv
        exact hv
      · have e1 : (if (1 : Nat) = 1 then (vid a'.val b'.val c'.val : Int)
            else -(vid a'.val b'.val c'.val : Int)) =
            (vid a'.val b'.val c'.val : Int) := if_pos rfl
        have e2 : (if (1 : Nat) = 1 then false else true) = false := if_pos rfl
        rw [e1] at hvals
        rw [e2]
        have hv := hvals.1 (by omega)
        rw [Int.natAbs_natCast] at hv
        rw [gv_ hab' hbc'] at hv
        exact hv)
  exact mp_ hpacket hchain ha hb hc hab hbc
theorem sjc_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {ma mb : Nat}
    (hcontra :
      (∀ a, Nat.testBit ma a.val = true → ∀ b, Nat.testBit ma b.val = true →
        ∀ c, Nat.testBit ma c.val = true → a < b → b < c →
        (∀ x, Nat.testBit ma x.val = true → a < x → x < c → x = b) →
        g a b c = false) →
      (∀ a, Nat.testBit mb a.val = true → ∀ b, Nat.testBit mb b.val = true →
        ∀ c, Nat.testBit mb c.val = true → a < b → b < c →
        (∀ x, Nat.testBit mb x.val = true → a < x → x < c → x = b) →
        g a b c = true) → False) :
    Sat (gval g) (joc_ ma mb) := by
  apply Classical.byContradiction
  intro hnot
  apply hcontra
  · apply chain_of_consec
    intro a b c hab hbc hvid
    have hlit : (vid a.val b.val c.val : Int) ∈
        (cv_ (elems ma)).map (fun v : Nat => (v : Int)) ++
        (cv_ (elems mb)).map (fun v : Nat => -(v : Int)) :=
      List.mem_append_left _ (List.mem_map_of_mem hvid)
    have hv := (not_sat_clauseOf hnot _ hlit).1 (by
      have h1 : a.val < b.val := hab
      have h2 : b.val < c.val := hbc
      have h3 := a.isLt
      have h4 := b.isLt
      have h5 := c.isLt
      unfold vid comb2 comb3
      omega)
    rw [Int.natAbs_natCast, gv_ hab hbc] at hv
    exact hv
  · apply chain_of_consec
    intro a b c hab hbc hvid
    have hlit : (-(vid a.val b.val c.val : Int)) ∈
        (cv_ (elems ma)).map (fun v : Nat => (v : Int)) ++
        (cv_ (elems mb)).map (fun v : Nat => -(v : Int)) :=
      List.mem_append_right _ (List.mem_map_of_mem hvid)
    have hv := (not_sat_clauseOf hnot _ hlit).2 (by
      have h1 : a.val < b.val := hab
      have h2 : b.val < c.val := hbc
      have h3 := a.isLt
      have h4 := b.isLt
      have h5 := c.isLt
      unfold vid comb2 comb3
      omega)
    rw [Int.natAbs_neg, Int.natAbs_natCast, gv_ hab hbc] at hv
    exact hv
def stc_ (x y z k : Nat) : MC :=
  if k % 2 = 0 then clo_ [-(x:Int), (y:Int), -(z:Int)]
  else clo_ [(x:Int), -(y:Int), (z:Int)]
theorem vp_ : ∀ a b c : Fin 16, a < b → b < c → 0 < vid a.val b.val c.val := by
  decide +kernel
theorem sat_stripe3 {v : Nat → Bool} {x y z k : Nat} {px py pz : Bool}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hvx : v (x - 1) = px) (hvy : v (y - 1) = py) (hvz : v (z - 1) = pz)
    (h : ¬ (px = true ∧ py = false ∧ pz = true) ∧
         ¬ (px = false ∧ py = true ∧ pz = false)) :
    Sat v (stc_ x y z k) := by
  unfold stc_
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    cases px <;> cases py <;> cases pz <;> simp_all <;>
      first
        | exact sco_ (l := -(x:Int)) (by simp) (Or.inr ⟨by omega, by simpa using hvx⟩)
        | exact sco_ (l := (y:Int)) (by simp) (Or.inl ⟨by omega, by simpa using hvy⟩)
        | exact sco_ (l := -(z:Int)) (by simp) (Or.inr ⟨by omega, by simpa using hvz⟩)
  · rw [if_neg hk]
    cases px <;> cases py <;> cases pz <;> simp_all <;>
      first
        | exact sco_ (l := (x:Int)) (by simp) (Or.inl ⟨by omega, by simpa using hvx⟩)
        | exact sco_ (l := -(y:Int)) (by simp) (Or.inr ⟨by omega, by simpa using hvy⟩)
        | exact sco_ (l := (z:Int)) (by simp) (Or.inl ⟨by omega, by simpa using hvz⟩)
theorem sst_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {a b c d : Fin 16} {k : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hk : k < 8)
    (hpacket : (g a b c = g a b d ∧ g a b d = g a c d) ∨
               (g a b c = g a b d ∧ g a c d = g b c d) ∨
               (g a b d = g a c d ∧ g a c d = g b c d)) :
    Sat (gval g)
      (match k / 2 with
       | 0 => stc_ (vid a.val b.val c.val) (vid a.val b.val d.val)
              (vid a.val c.val d.val) k
       | 1 => stc_ (vid a.val b.val c.val) (vid a.val b.val d.val)
              (vid b.val c.val d.val) k
       | 2 => stc_ (vid a.val b.val c.val) (vid a.val c.val d.val)
              (vid b.val c.val d.val) k
       | _ => stc_ (vid a.val b.val d.val) (vid a.val c.val d.val)
              (vid b.val c.val d.val) k) := by
  have hbd : b < d := by have h1 : b.val < c.val := hbc; have h2 : c.val < d.val := hcd; show b.val < d.val; omega
  have hac : a < c := by have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc; show a.val < c.val; omega
  have had : a < d := by have h1 : a.val < b.val := hab; have h2 : b.val < d.val := hbd; show a.val < d.val; omega
  have hexcl : ∀ px py pz : Bool,
      ((px, py, pz) = (g a b c, g a b d, g a c d) ∨
       (px, py, pz) = (g a b c, g a b d, g b c d) ∨
       (px, py, pz) = (g a b c, g a c d, g b c d) ∨
       (px, py, pz) = (g a b d, g a c d, g b c d)) →
      ¬ (px = true ∧ py = false ∧ pz = true) ∧
      ¬ (px = false ∧ py = true ∧ pz = false) := by
    intro px py pz hsel
    cases px <;> cases py <;> cases pz <;>
      cases hp : g a b c <;> cases hq : g a b d <;> cases hr : g a c d <;>
      cases hs : g b c d <;> simp_all
  have hk2 : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2 ∨ k / 2 = 3 := by omega
  rcases hk2 with h2 | h2 | h2 | h2 <;> rw [h2]
  · exact sat_stripe3 (vp_ a b c hab hbc) (vp_ a b d hab hbd)
      (vp_ a c d hac hcd) (gv_ hab hbc) (gv_ hab hbd)
      (gv_ hac hcd) (hexcl _ _ _ (Or.inl rfl))
  · exact sat_stripe3 (vp_ a b c hab hbc) (vp_ a b d hab hbd)
      (vp_ b c d hbc hcd) (gv_ hab hbc) (gv_ hab hbd)
      (gv_ hbc hcd) (hexcl _ _ _ (Or.inr (Or.inl rfl)))
  · exact sat_stripe3 (vp_ a b c hab hbc) (vp_ a c d hac hcd)
      (vp_ b c d hbc hcd) (gv_ hab hbc) (gv_ hac hcd)
      (gv_ hbc hcd) (hexcl _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  · exact sat_stripe3 (vp_ a b d hab hbd) (vp_ a c d hac hcd)
      (vp_ b c d hbc hcd) (gv_ hab hbd) (gv_ hac hcd)
      (gv_ hbc hcd) (hexcl _ _ _ (Or.inr (Or.inr (Or.inr rfl))))
def ac_ (i : Nat) : MC :=
  match i with
  | 0 => clo_ [(vid 6 7 8 : Int)]
  | 1 => clo_ [(vid 6 7 9 : Int)]
  | 2 => clo_ [-(vid 6 8 9 : Int)]
  | 3 => clo_ [-(vid 7 8 9 : Int)]
  | 4 => clo_ [(vid 4 5 6 : Int)]
  | 5 => clo_ [-(vid 9 10 11 : Int)]
  | 6 => clo_ [-(vid 11 12 13 : Int)]
  | 7 => clo_ [-(vid 2 3 4 : Int)]
  | 8 => clo_ [-(vid 6 8 10 : Int)]
  | 9 => clo_ [-(vid 5 7 9 : Int)]
  | _ => clo_ [-(vid 2 3 4 : Int)]
theorem sa_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {i : Nat} (hi : i < 10)
    (h1 : g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false)
    (h2 : g 4 5 6 = true ∧ g 9 10 11 = false)
    (h3 : g 11 12 13 = false ∧ g 2 3 4 = false)
    (h6810 : g 6 8 10 = false)
    (hq : g 5 7 9 = false) :
    Sat (gval g) (ac_ i) := by
  have key : ∀ (a b c : Fin 16) (hab : a < b) (hbc : b < c) (t : Bool),
      g a b c = t →
      Sat (gval g) (clo_ [if t then (vid a.val b.val c.val : Int)
                             else -(vid a.val b.val c.val : Int)]) := by
    intro a b c hab hbc t ht
    cases t
    · simp only [Bool.false_eq_true, if_false]
      exact sco_ (l := -(vid a.val b.val c.val : Int)) (by simp) (Or.inr ⟨by
        have := vp_ a b c hab hbc; omega, by
        simpa [gv_ hab hbc] using ht⟩)
    · simp only [if_true]
      exact sco_ (l := (vid a.val b.val c.val : Int)) (by simp) (Or.inl ⟨by
        have := vp_ a b c hab hbc; omega, by
        simpa [gv_ hab hbc] using ht⟩)
  match i, hi with
  | 0, _ => exact key 6 7 8 (by decide) (by decide) true h1.1
  | 1, _ => exact key 6 7 9 (by decide) (by decide) true h1.2.1
  | 2, _ => exact key 6 8 9 (by decide) (by decide) false h1.2.2.1
  | 3, _ => exact key 7 8 9 (by decide) (by decide) false h1.2.2.2
  | 4, _ => exact key 4 5 6 (by decide) (by decide) true h2.1
  | 5, _ => exact key 9 10 11 (by decide) (by decide) false h2.2
  | 6, _ => exact key 11 12 13 (by decide) (by decide) false h3.1
  | 7, _ => exact key 2 3 4 (by decide) (by decide) false h3.2
  | 8, _ => exact key 6 8 10 (by decide) (by decide) false h6810
  | 9, _ => exact key 5 7 9 (by decide) (by decide) false hq
  | _ + 10, hi => omega
def dm_ (code : Nat) : MC :=
  let ty := code &&& 7
  if ty = 0 then
    let a := (code >>> 3) &&& 15
    let b := (code >>> 7) &&& 15
    let c := (code >>> 11) &&& 15
    let d := (code >>> 15) &&& 15
    let k := (code >>> 19) &&& 7
    match k / 2 with
    | 0 => stc_ (vid a b c) (vid a b d) (vid a c d) k
    | 1 => stc_ (vid a b c) (vid a b d) (vid b c d) k
    | 2 => stc_ (vid a b c) (vid a c d) (vid b c d) k
    | _ => stc_ (vid a b d) (vid a c d) (vid b c d) k
  else if ty = 2 then
    moc_ ((code >>> 3) &&& 1) ((code >>> 4) &&& 65535)
  else if ty = 3 then
    joc_ ((code >>> 3) &&& 65535) ((code >>> 19) &&& 65535)
  else
    ac_ ((code >>> 3) &&& 15)
def vc_ (code : Nat) : Bool :=
  let ty := code &&& 7
  if ty = 0 then
    let a := (code >>> 3) &&& 15
    let b := (code >>> 7) &&& 15
    let c := (code >>> 11) &&& 15
    let d := (code >>> 15) &&& 15
    let k := (code >>> 19) &&& 7
    decide (a < b ∧ b < c ∧ c < d ∧ d < 16 ∧ k < 8)
  else if ty = 2 then
    let sgn := (code >>> 3) &&& 1
    let mask := (code >>> 4) &&& 65535
    decide (sgn ≤ 1 ∧ ((sgn = 0 ∧ 5 ≤ (elems mask).length) ∨
                        (sgn = 1 ∧ 6 ≤ (elems mask).length)))
  else if ty = 3 then
    let ma := (code >>> 3) &&& 65535
    let mb := (code >>> 19) &&& 65535
    decide ((((elems ma).length = 4 ∧ (elems mb).length = 4) ∨
              ((elems ma).length = 5 ∧ (elems mb).length = 3)) ∧
            (elems ma).head? = (elems mb).head? ∧
            (elems ma).getLast? = (elems mb).getLast?)
  else if ty = 4 then
    decide ((code >>> 3) &&& 15 < 10)
  else
    false
def NT (c : MC) : Prop :=
  ∀ i, ¬ (Nat.testBit c.1 i ∧ Nat.testBit c.2 i)
theorem naz_ {c : MC} (h : c.1 &&& c.2 = 0) :
    NT c := by
  intro i ⟨h1, h2⟩
  have : Nat.testBit (c.1 &&& c.2) i = true := by
    rw [Nat.testBit_and, h1, h2]
    rfl
  rw [h] at this
  rw [Nat.zero_testBit] at this
  exact absurd this (by decide)
theorem sd_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {code : Nat}
    (hvalid : vc_ code = true)
    (hpacket : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (hanchor1 : g 6 7 8 = true ∧ g 6 7 9 = true ∧
                g 6 8 9 = false ∧ g 7 8 9 = false)
    (hanchor2 : g 4 5 6 = true ∧ g 9 10 11 = false)
    (hanchor3 : g 11 12 13 = false ∧ g 2 3 4 = false)
    (h6810 : g 6 8 10 = false)
    (hq : g 5 7 9 = false)
    (hcontraMono : ∀ sgn mask : Nat, sgn ≤ 1 →
      ((sgn = 0 ∧ 5 ≤ (elems mask).length) ∨
       (sgn = 1 ∧ 6 ≤ (elems mask).length)) →
      (∀ a b c : Fin 16,
        Nat.testBit mask a.val = true → Nat.testBit mask b.val = true →
        Nat.testBit mask c.val = true → a < b → b < c →
        g a b c = (if sgn = 1 then false else true)) → False)
    (hcontraJoined : ∀ ma mb : Nat,
      (((elems ma).length = 4 ∧ (elems mb).length = 4) ∨
       ((elems ma).length = 5 ∧ (elems mb).length = 3)) →
      (elems ma).head? = (elems mb).head? →
      (elems ma).getLast? = (elems mb).getLast? →
      (∀ a, Nat.testBit ma a.val = true → ∀ b, Nat.testBit ma b.val = true →
        ∀ c, Nat.testBit ma c.val = true → a < b → b < c →
        (∀ x, Nat.testBit ma x.val = true → a < x → x < c → x = b) →
        g a b c = false) →
      (∀ a, Nat.testBit mb a.val = true → ∀ b, Nat.testBit mb b.val = true →
        ∀ c, Nat.testBit mb c.val = true → a < b → b < c →
        (∀ x, Nat.testBit mb x.val = true → a < x → x < c → x = b) →
        g a b c = true) → False) :
    Sat (gval g) (dm_ code) := by
  unfold vc_ at hvalid
  unfold dm_
  by_cases hty0 : code &&& 7 = 0
  · rw [if_pos hty0] at hvalid ⊢
    rw [decide_eq_true_eq] at hvalid
    obtain ⟨hab, hbc, hcd, hd, hk⟩ := hvalid
    have ha : (code >>> 3) &&& 15 < 16 := by omega
    have hb : (code >>> 7) &&& 15 < 16 := by omega
    have hc : (code >>> 11) &&& 15 < 16 := by omega
    exact sst_ (a := ⟨(code >>> 3) &&& 15, ha⟩)
      (b := ⟨(code >>> 7) &&& 15, hb⟩) (c := ⟨(code >>> 11) &&& 15, hc⟩)
      (d := ⟨(code >>> 15) &&& 15, hd⟩) hab hbc hcd hk
      (hpacket _ _ _ _ hab hbc hcd)
  · rw [if_neg hty0] at hvalid ⊢
    by_cases hty2 : code &&& 7 = 2
    · rw [if_pos hty2] at hvalid ⊢
      rw [decide_eq_true_eq] at hvalid
      exact smc_ (by omega) hpacket
        (hcontraMono _ _ hvalid.1 hvalid.2)
    · rw [if_neg hty2] at hvalid ⊢
      by_cases hty3 : code &&& 7 = 3
      · rw [if_pos hty3] at hvalid ⊢
        rw [decide_eq_true_eq] at hvalid
        obtain ⟨hlen, hhead, hlast⟩ := hvalid
        exact sjc_ (hcontraJoined _ _ hlen hhead hlast)
      · rw [if_neg hty3] at hvalid ⊢
        by_cases hty4 : code &&& 7 = 4
        · rw [if_pos hty4] at hvalid
          rw [decide_eq_true_eq] at hvalid
          exact sa_ hvalid hanchor1 hanchor2 hanchor3 h6810 hq
        · rw [if_neg hty4] at hvalid
          exact absurd hvalid (by decide)
def clearBit (x p : Nat) : Nat := x ^^^ (x &&& p)
def resolveAt (a b : MC) (j : Nat) : MC :=
  (clearBit (a.1 ||| b.1) (2 ^ j), clearBit (a.2 ||| b.2) (2 ^ j))
def rm_ (a b : MC) : MC :=
  let common := (a.1 &&& b.2) ||| (a.2 &&& b.1)
  if common = 0 then a
  else
    let p := common - (common &&& (common - 1))
    (clearBit (a.1 ||| b.1) p, clearBit (a.2 ||| b.2) p)
theorem testBit_clearBit_pow {x j i : Nat} (hij : i ≠ j) :
    Nat.testBit (clearBit x (2 ^ j)) i = Nat.testBit x i := by
  unfold clearBit
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  simp [Ne.symm hij]
theorem testBit_clearBit_pow_self {x j : Nat} :
    Nat.testBit (clearBit x (2 ^ j)) j = false := by
  unfold clearBit
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  simp
theorem resolveAt_sound {v : Nat → Bool} {a b : MC} {j : Nat}
    (ha : Sat v a) (hb : Sat v b)
    (hna : NT a) (hnb : NT b)
    (hconf : (Nat.testBit a.1 j ∧ Nat.testBit b.2 j) ∨
             (Nat.testBit a.2 j ∧ Nat.testBit b.1 j)) :
    Sat v (resolveAt a b j) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := hb
  have survives : ∀ {c : MC} {m : Nat},
      (Nat.testBit c.1 m ∧ v m = true) ∨ (Nat.testBit c.2 m ∧ v m = false) →
      m ≠ j → (c = a ∨ c = b) → Sat v (resolveAt a b j) := by
    intro c m hm hmj hc
    refine ⟨m, ?_⟩
    rcases hm with ⟨hbit, hv⟩ | ⟨hbit, hv⟩
    · left
      constructor
      · show Nat.testBit (clearBit (a.1 ||| b.1) (2 ^ j)) m
        rw [testBit_clearBit_pow hmj, Nat.testBit_or]
        rcases hc with rfl | rfl
        · simp [hbit]
        · simp [hbit]
      · exact hv
    · right
      constructor
      · show Nat.testBit (clearBit (a.2 ||| b.2) (2 ^ j)) m
        rw [testBit_clearBit_pow hmj, Nat.testBit_or]
        rcases hc with rfl | rfl
        · simp [hbit]
        · simp [hbit]
      · exact hv
  by_cases hij : i = j
  · by_cases hkj : k = j
    · -- Both witnesses at pivot: derive contradiction via conflict + non-taut.
      subst hij; subst hkj
      rcases hi with ⟨hai, hvi⟩ | ⟨hai, hvi⟩ <;> rcases hk with ⟨hbk, hvk⟩ | ⟨hbk, hvk⟩
      · -- a pos j, b pos j: conflict gives a.2 j or b.2 j, contradicting non-taut.
        rcases hconf with ⟨-, hb2⟩ | ⟨ha2, -⟩
        · exact absurd ⟨hbk, hb2⟩ (hnb k)
        · exact absurd ⟨hai, ha2⟩ (hna k)
      · rw [hvi] at hvk; exact absurd hvk (by decide)
      · rw [hvk] at hvi; exact absurd hvi (by decide)
      · rcases hconf with ⟨ha1, -⟩ | ⟨-, hb1⟩
        · exact absurd ⟨ha1, hai⟩ (hna k)
        · exact absurd ⟨hb1, hbk⟩ (hnb k)
    · exact survives hk hkj (Or.inr rfl)
  · exact survives hi hij (Or.inl rfl)
theorem testBit_zero_even (m : Nat) : Nat.testBit (2 * m) 0 = false := by
  simp [Nat.testBit]
theorem testBit_zero_odd (m : Nat) : Nat.testBit (2 * m + 1) 0 = true := by
  simp [Nat.testBit]
theorem testBit_two_mul_succ (m i : Nat) :
    Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
  rw [Nat.testBit_succ]
  congr 1
  omega
theorem testBit_two_mul_add_one_succ (m i : Nat) :
    Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
  rw [Nat.testBit_succ]
  congr 1
  omega
theorem lowbit : ∀ x : Nat, x ≠ 0 →
    ∃ j, x - (x &&& (x - 1)) = 2 ^ j ∧ Nat.testBit x j = true := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro hx
    by_cases hodd : x % 2 = 1
    · -- x = 2m+1, x &&& (x-1) = x-1
      obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
      have hmask : (2 * m + 1) &&& (2 * m + 1 - 1) = 2 * m := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases i with
        | zero => simp [testBit_zero_odd, testBit_zero_even]
        | succ i =>
          have e1 : 2 * m + 1 - 1 = 2 * m := by omega
          rw [e1, testBit_two_mul_add_one_succ, testBit_two_mul_succ]
          simp
      refine ⟨0, ?_, testBit_zero_odd m⟩
      rw [hmask]
      simp
    · -- x = 2y, y ≠ 0, y < x
      have heven : x % 2 = 0 := by omega
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy : y ≠ 0 := by
        intro h; apply hx; rw [h]
      have hylt : y < 2 * y := by omega
      obtain ⟨j, hj, hbit⟩ := ih y hylt hy
      have hmask : (2 * y) &&& (2 * y - 1) = 2 * (y &&& (y - 1)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases i with
        | zero => simp [testBit_zero_even]
        | succ i =>
          rw [testBit_two_mul_succ, testBit_two_mul_succ, Nat.testBit_and,
            Nat.testBit_succ]
          have e : (2 * y - 1) / 2 = y - 1 := by omega
          rw [e]
      refine ⟨j + 1, ?_, ?_⟩
      · rw [hmask]
        have hle : y &&& (y - 1) ≤ y := Nat.and_le_left
        have : 2 * y - 2 * (y &&& (y - 1)) = 2 * (y - (y &&& (y - 1))) := by omega
        rw [this, hj]
        rw [Nat.pow_succ]
        omega
      · rw [testBit_two_mul_succ]
        exact hbit
def cm_ (a b : MC) : Nat := (a.1 &&& b.2) ||| (a.2 &&& b.1)
theorem conflict_of_testBit_common {a b : MC} {j : Nat}
    (h : Nat.testBit (cm_ a b) j = true) :
    (Nat.testBit a.1 j = true ∧ Nat.testBit b.2 j = true) ∨
    (Nat.testBit a.2 j = true ∧ Nat.testBit b.1 j = true) := by
  unfold cm_ at h
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and] at h
  cases h1 : Nat.testBit a.1 j <;> cases h2 : Nat.testBit b.2 j <;>
    cases h3 : Nat.testBit a.2 j <;> cases h4 : Nat.testBit b.1 j <;>
    simp_all
theorem resolveM_eq_resolveAt {a b : MC} (hcommon : cm_ a b ≠ 0) :
    ∃ j, rm_ a b = resolveAt a b j ∧
      ((Nat.testBit a.1 j = true ∧ Nat.testBit b.2 j = true) ∨
       (Nat.testBit a.2 j = true ∧ Nat.testBit b.1 j = true)) ∧
      cm_ a b - (cm_ a b &&& (cm_ a b - 1)) = 2 ^ j := by
  obtain ⟨j, hj, hbit⟩ := lowbit (cm_ a b) hcommon
  refine ⟨j, ?_, conflict_of_testBit_common hbit, hj⟩
  have hne : ¬ ((a.1 &&& b.2) ||| (a.2 &&& b.1)) = 0 := hcommon
  unfold rm_ resolveAt
  rw [if_neg hne]
  dsimp only
  unfold cm_ at hj
  rw [hj]
theorem rms_ {v : Nat → Bool} {a b : MC}
    (ha : Sat v a) (hb : Sat v b) (hna : NT a) (hnb : NT b)
    (hcommon : cm_ a b ≠ 0) : Sat v (rm_ a b) := by
  obtain ⟨j, heq, hconf, -⟩ := resolveM_eq_resolveAt hcommon
  rw [heq]
  exact resolveAt_sound ha hb hna hnb hconf
theorem nontaut_resolveAt {a b : MC} {j : Nat}
    (hna : NT a) (hnb : NT b) (hcommon : cm_ a b = 2 ^ j) :
    NT (resolveAt a b j) := by
  intro i ⟨hpos, hneg⟩
  unfold resolveAt at hpos hneg
  dsimp only at hpos hneg
  by_cases hij : i = j
  · subst hij
    rw [testBit_clearBit_pow_self] at hpos
    exact absurd hpos (by decide)
  · rw [testBit_clearBit_pow hij, Nat.testBit_or] at hpos
    rw [testBit_clearBit_pow hij, Nat.testBit_or] at hneg
    have hcommon_i : Nat.testBit (cm_ a b) i = false := by
      rw [hcommon, Nat.testBit_two_pow]
      simp [Ne.symm hij]
    unfold cm_ at hcommon_i
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and] at hcommon_i
    cases h1 : Nat.testBit a.1 i <;> cases h2 : Nat.testBit b.1 i <;>
      cases h3 : Nat.testBit a.2 i <;> cases h4 : Nat.testBit b.2 i <;>
      first | exact hna i ⟨h1, h3⟩ | exact hnb i ⟨h2, h4⟩ | simp_all
theorem nrm_ {a b : MC}
    (hna : NT a) (hnb : NT b)
    (hcommon : cm_ a b ≠ 0)
    (hsingle : cm_ a b &&& (cm_ a b - 1) = 0) :
    NT (rm_ a b) := by
  obtain ⟨k, heq, -, hlow⟩ := resolveM_eq_resolveAt hcommon
  rw [heq]
  apply nontaut_resolveAt hna hnb
  rw [hsingle] at hlow
  simpa using hlow
def nl_ : List MC → Nat → MC
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nl_ xs k
theorem nthClause_mem : ∀ (l : List MC) (idx : Nat),
    idx < l.length → nl_ l idx ∈ l
  | [], idx, h => by simp at h
  | x :: xs, 0, _ => List.Mem.head xs
  | x :: xs, k + 1, h => by
    have h' : k < xs.length := by
      simp only [List.length_cons] at h
      omega
    exact List.Mem.tail x (nthClause_mem xs k h')
def ng_ {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => ng_ d xs k
theorem nthGen_mem {α : Type} {d : α} : ∀ (l : List α) (i : Nat),
    i < l.length → ng_ d l i ∈ l
  | [], i, h => by simp at h
  | x :: xs, 0, _ => List.Mem.head xs
  | x :: xs, k + 1, h => by
    have h' : k < xs.length := by
      simp only [List.length_cons] at h
      omega
    exact List.Mem.tail x (nthGen_mem xs k h')
def co_ : Nat → List MC → List (List MC)
  | 0, _ => []
  | _, [] => []
  | n + 1, l => l.take 16 :: co_ n (l.drop 16)
def nc_ (cs : List (List MC)) (i : Nat) : MC :=
  nl_ (ng_ [] cs (i / 16)) (i % 16)
theorem nthChunk_mem : ∀ (fuel : Nat) (l : List MC) (i : Nat),
    i < l.length → l.length ≤ fuel * 16 →
    nc_ (co_ fuel l) i ∈ l
  | 0, l, i, hi, hlen => by omega
  | fuel + 1, [], i, hi, _ => by simp at hi
  | fuel + 1, x :: xs, i, hi, hlen => by
    have hchunks : co_ (fuel + 1) (x :: xs) =
        (x :: xs).take 16 :: co_ fuel ((x :: xs).drop 16) := rfl
    by_cases hi16 : i < 16
    · have hdiv : i / 16 = 0 := Nat.div_eq_of_lt hi16
      have hmod : i % 16 = i := Nat.mod_eq_of_lt hi16
      unfold nc_
      rw [hchunks, hdiv, hmod]
      show nl_ (ng_ [] ((x :: xs).take 16 ::
        co_ fuel ((x :: xs).drop 16)) 0) i ∈ x :: xs
      simp only [ng_]
      apply List.mem_of_mem_take
      apply nthClause_mem
      rw [List.length_take]
      simp only [List.length_cons] at hi ⊢
      omega
    · have hi' : i - 16 < ((x :: xs).drop 16).length := by
        rw [List.length_drop]
        simp only [List.length_cons] at hi ⊢
        omega
      have hlen' : ((x :: xs).drop 16).length ≤ fuel * 16 := by
        rw [List.length_drop]
        simp only [List.length_cons] at hlen ⊢
        omega
      have hrec := nthChunk_mem fuel ((x :: xs).drop 16) (i - 16) hi' hlen'
      have hdiv : i / 16 = (i - 16) / 16 + 1 := by omega
      have hmod : i % 16 = (i - 16) % 16 := by omega
      unfold nc_ at hrec ⊢
      rw [hchunks, hdiv, hmod]
      show nl_ (ng_ [] ((x :: xs).take 16 ::
        co_ fuel ((x :: xs).drop 16)) ((i - 16) / 16 + 1))
        ((i - 16) % 16) ∈ x :: xs
      simp only [ng_]
      exact List.mem_of_mem_drop hrec
def rc_ (prem saved : List (List MC)) (derived : List MC)
    (tag idx : Nat) : MC :=
  if tag = 0 then nc_ prem idx
  else if tag = 1 then nc_ saved idx
  else nl_ derived idx
def ro_ (premLen savedLen : Nat) (derived : List MC)
    (tag idx : Nat) : Bool :=
  decide ((tag = 0 ∧ idx < premLen) ∨
          (tag = 1 ∧ idx < savedLen) ∨
          (tag = 2 ∧ idx < derived.length))
def fr_ : Nat → Nat → List (List MC) → Nat →
    List (List MC) → Nat → List MC →
    MC → Bool → Bool → Nat × MC × Bool
  | 0, s, _, _, _, _, _, acc, _, ok => (s, acc, ok)
  | k + 1, s, prem, premLen, saved, savedLen, derived, acc, started, ok =>
    let tag := if s &&& 1 = 0 then 0 else if s &&& 2 = 0 then 1 else 2
    let tb := if tag = 0 then 1 else 2
    let s1 := s >>> tb
    let pw := if tag = 0 then 1 else 0
    let iw := if tag = 0 then (if s1 &&& 1 = 0 then 7 else 10)
              else if tag = 1 then 9 else 8
    let idx := (s1 >>> pw) &&& (2 ^ iw - 1)
    let cl := rc_ prem saved derived tag idx
    let ok' := ok && ro_ premLen savedLen derived tag idx &&
      (if started then
        decide (cm_ acc cl ≠ 0 ∧
                cm_ acc cl &&& (cm_ acc cl - 1) = 0)
       else true)
    fr_ k (s >>> (tb + pw + iw)) prem premLen saved savedLen derived
      (if started then rm_ acc cl else cl) true ok'
def rr_ : Nat → Nat → List (List MC) → Nat →
    List (List MC) → Nat → List MC →
    Bool → List MC × Bool
  | 0, _, _, _, _, _, derived, ok => (derived, ok)
  | fuel + 1, s, prem, premLen, saved, savedLen, derived, ok =>
    let cnt := s &&& 127
    match fr_ cnt (s >>> 7) prem premLen saved savedLen derived
        (0, 0) false (ok && decide (0 < cnt)) with
    | (s', cl, ok') =>
      rr_ fuel s' prem premLen saved savedLen (cl :: derived) ok'
theorem refClause_sat {v : Nat → Bool}
    {prem saved : List (List MC)} {premLen savedLen : Nat}
    {derived : List MC}
    (hprem : ∀ i, i < premLen →
      Sat v (nc_ prem i) ∧ NT (nc_ prem i))
    (hsaved : ∀ i, i < savedLen →
      Sat v (nc_ saved i) ∧ NT (nc_ saved i))
    (hderived : ∀ c ∈ derived, Sat v c ∧ NT c)
    {tag idx : Nat} (hok : ro_ premLen savedLen derived tag idx = true) :
    Sat v (rc_ prem saved derived tag idx) ∧
    NT (rc_ prem saved derived tag idx) := by
  unfold ro_ at hok
  rw [decide_eq_true_eq] at hok
  unfold rc_
  rcases hok with ⟨htag, hidx⟩ | ⟨htag, hidx⟩ | ⟨htag, hidx⟩
  · rw [if_pos htag]
    exact hprem _ hidx
  · rw [if_neg (by omega), if_pos htag]
    exact hsaved _ hidx
  · rw [if_neg (by omega), if_neg (by omega)]
    exact hderived _ (nthClause_mem derived _ hidx)
theorem foldRefs_ok_imp : ∀ (k : Nat) (s : Nat)
    (prem : List (List MC)) (premLen : Nat)
    (saved : List (List MC)) (savedLen : Nat)
    (derived : List MC) (acc : MC)
    (started ok : Bool) (s' : Nat) (cl : MC),
    fr_ k s prem premLen saved savedLen derived acc started ok =
      (s', cl, true) → ok = true
  | 0, s, _, _, _, _, _, acc, _, ok, s', cl, h => by
    simp only [fr_] at h
    exact (Prod.mk.inj (congrArg Prod.snd h)).2
  | k + 1, s, prem, premLen, saved, savedLen, derived, acc, started, ok,
    s', cl, h => by
    simp only [fr_] at h
    have hok' := foldRefs_ok_imp k _ prem premLen saved savedLen derived
      _ true _ s' cl h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok'
    exact hok'.1.1
theorem foldRefs_sound {v : Nat → Bool} :
    ∀ (k : Nat) (s : Nat) (prem : List (List MC)) (premLen : Nat)
      (saved : List (List MC)) (savedLen : Nat)
      (derived : List MC) (acc : MC) (started ok : Bool),
    (∀ i, i < premLen →
      Sat v (nc_ prem i) ∧ NT (nc_ prem i)) →
    (∀ i, i < savedLen →
      Sat v (nc_ saved i) ∧ NT (nc_ saved i)) →
    (∀ c ∈ derived, Sat v c ∧ NT c) →
    (started = true → Sat v acc ∧ NT acc) →
    (k = 0 → started = true) →
    ∀ (s' : Nat) (cl : MC),
    fr_ k s prem premLen saved savedLen derived acc started ok =
      (s', cl, true) →
    Sat v cl ∧ NT cl
  | 0, s, _, _, _, _, _, acc, started, ok,
    _, _, _, hacc, hstarted, s', cl, h => by
    simp only [fr_] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (congrArg Prod.snd h)
    exact hacc (hstarted rfl)
  | k + 1, s, prem, premLen, saved, savedLen, derived, acc, started, ok,
    hprem, hsaved, hderived, hacc, _, s', cl, h => by
    simp only [fr_] at h
    have hok' := foldRefs_ok_imp k _ prem premLen saved savedLen derived
      _ true _ s' cl h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok'
    obtain ⟨⟨-, hrefok⟩, hstep⟩ := hok'
    have hcl := refClause_sat hprem hsaved hderived hrefok
    apply foldRefs_sound k _ prem premLen saved savedLen derived _ true _
      hprem hsaved hderived _ (fun _ => rfl) s' cl h
    intro _
    cases started with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact hcl
    | true =>
      simp only [if_true] at hstep ⊢
      rw [decide_eq_true_eq] at hstep
      have hacc' := hacc rfl
      exact ⟨rms_ hacc'.1 hcl.1 hacc'.2 hcl.2 hstep.1,
             nrm_ hacc'.2 hcl.2 hstep.1 hstep.2⟩
theorem runRows_ok_imp : ∀ (fuel : Nat) (s : Nat)
    (prem : List (List MC)) (premLen : Nat)
    (saved : List (List MC)) (savedLen : Nat)
    (derived : List MC) (ok : Bool) (derived' : List MC),
    rr_ fuel s prem premLen saved savedLen derived ok =
      (derived', true) → ok = true
  | 0, s, _, _, _, _, derived, ok, derived', h => by
    simp only [rr_] at h
    exact (Prod.mk.inj h).2
  | fuel + 1, s, prem, premLen, saved, savedLen, derived, ok, derived', h => by
    simp only [rr_] at h
    cases hfold : fr_ (s &&& 127) (s >>> 7) prem premLen saved savedLen
        derived (0, 0) false (ok && decide (0 < s &&& 127)) with
    | mk s' clok =>
      obtain ⟨cl, ok'⟩ := clok
      rw [hfold] at h
      have hok' : ok' = true :=
        runRows_ok_imp fuel s' prem premLen saved savedLen (cl :: derived)
          ok' derived' h
      rw [hok'] at hfold
      have hok := foldRefs_ok_imp (s &&& 127) (s >>> 7) prem premLen saved
        savedLen derived (0, 0) false _ s' cl hfold
      rw [Bool.and_eq_true] at hok
      exact hok.1
theorem runRows_sound {v : Nat → Bool} :
    ∀ (fuel : Nat) (s : Nat) (prem : List (List MC)) (premLen : Nat)
      (saved : List (List MC)) (savedLen : Nat)
      (derived : List MC) (ok : Bool),
    (∀ i, i < premLen →
      Sat v (nc_ prem i) ∧ NT (nc_ prem i)) →
    (∀ i, i < savedLen →
      Sat v (nc_ saved i) ∧ NT (nc_ saved i)) →
    (∀ c ∈ derived, Sat v c ∧ NT c) →
    ∀ (derived' : List MC),
    rr_ fuel s prem premLen saved savedLen derived ok =
      (derived', true) →
    ∀ c ∈ derived', Sat v c ∧ NT c
  | 0, s, _, _, _, _, derived, ok, _, _, hderived, derived', h => by
    simp only [rr_] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact hderived
  | fuel + 1, s, prem, premLen, saved, savedLen, derived, ok,
    hprem, hsaved, hderived, derived', h => by
    simp only [rr_] at h
    cases hfold : fr_ (s &&& 127) (s >>> 7) prem premLen saved savedLen
        derived (0, 0) false (ok && decide (0 < s &&& 127)) with
    | mk s' clok =>
      obtain ⟨cl, ok'⟩ := clok
      rw [hfold] at h
      have hok' : ok' = true :=
        runRows_ok_imp fuel s' prem premLen saved savedLen (cl :: derived)
          ok' derived' h
      rw [hok'] at hfold
      have hok := foldRefs_ok_imp (s &&& 127) (s >>> 7) prem premLen saved
        savedLen derived (0, 0) false _ s' cl hfold
      rw [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hcl : Sat v cl ∧ NT cl :=
        foldRefs_sound (s &&& 127) (s >>> 7) prem premLen saved savedLen
          derived (0, 0) false _ hprem hsaved hderived
          (fun hstarted => absurd hstarted (by decide))
          (fun hcnt => by omega) s' cl hfold
      apply runRows_sound fuel s' prem premLen saved savedLen (cl :: derived)
        ok' hprem hsaved _ derived' h
      intro c hc
      cases hc with
      | head => exact hcl
      | tail _ hc => exact hderived c hc
def dc_ (v : Nat) : MC :=
  let cnt := v &&& 31
  let rec go : Nat → Nat → MC → MC
    | 0, _, acc => acc
    | k + 1, w, acc =>
      let code := w &&& 2047
      let var := code / 2
      let bit := 1 <<< (var - 1)
      go k (w >>> 11)
        (if code % 2 = 1 then (acc.1, acc.2 ||| bit)
         else (acc.1 ||| bit, acc.2))
  go cnt (v >>> 5) (0, 0)
def po_ (premCodes : List Nat) : Bool :=
  premCodes.all (fun code =>
    vc_ code && ((dm_ code).1 &&& (dm_ code).2 == 0))
def cs_ (rows : Nat) (premCodes savedPacks : List Nat) (stream : Nat)
    (savedIdx savedOutPacks : List Nat) : Bool :=
  match rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | (derived, ok) =>
    ok && decide (derived.length = rows) &&
    savedIdx.all (fun i => decide (i < rows)) &&
    decide (savedIdx.map (nl_ derived) =
            savedOutPacks.map dc_) &&
    decide (premCodes.length ≤ 1600 ∧ savedPacks.length ≤ 1600) &&
    po_ premCodes
def cf_ (premCodes savedPacks : List Nat) (stream : Nat)
    (rows : Nat) : Bool :=
  match rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | (derived, ok) =>
    ok && decide (derived.head? = some (0, 0)) &&
    decide (premCodes.length ≤ 1600 ∧ savedPacks.length ≤ 1600) &&
    po_ premCodes
theorem pc_ {rows : Nat} {premCodes savedPacks : List Nat}
    {stream : Nat} {savedIdx savedOutPacks : List Nat}
    (h : cs_ rows premCodes savedPacks stream savedIdx
      savedOutPacks = true) : po_ premCodes = true := by
  unfold cs_ at h
  cases hrun : rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | mk derived ok =>
    rw [hrun] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.2
theorem pf_ {premCodes savedPacks : List Nat}
    {stream rows : Nat}
    (h : cf_ premCodes savedPacks stream rows = true) :
    po_ premCodes = true := by
  unfold cf_ at h
  cases hrun : rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | mk derived ok =>
    rw [hrun] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.2
theorem ps_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {premCodes : List Nat} (hok : po_ premCodes = true)
    (hpacket : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (hanchor1 : g 6 7 8 = true ∧ g 6 7 9 = true ∧
                g 6 8 9 = false ∧ g 7 8 9 = false)
    (hanchor2 : g 4 5 6 = true ∧ g 9 10 11 = false)
    (hanchor3 : g 11 12 13 = false ∧ g 2 3 4 = false)
    (h6810 : g 6 8 10 = false)
    (hq : g 5 7 9 = false)
    (hcontraMono : ∀ sgn mask : Nat, sgn ≤ 1 →
      ((sgn = 0 ∧ 5 ≤ (elems mask).length) ∨
       (sgn = 1 ∧ 6 ≤ (elems mask).length)) →
      (∀ a b c : Fin 16,
        Nat.testBit mask a.val = true → Nat.testBit mask b.val = true →
        Nat.testBit mask c.val = true → a < b → b < c →
        g a b c = (if sgn = 1 then false else true)) → False)
    (hcontraJoined : ∀ ma mb : Nat,
      (((elems ma).length = 4 ∧ (elems mb).length = 4) ∨
       ((elems ma).length = 5 ∧ (elems mb).length = 3)) →
      (elems ma).head? = (elems mb).head? →
      (elems ma).getLast? = (elems mb).getLast? →
      (∀ a, Nat.testBit ma a.val = true → ∀ b, Nat.testBit ma b.val = true →
        ∀ c, Nat.testBit ma c.val = true → a < b → b < c →
        (∀ x, Nat.testBit ma x.val = true → a < x → x < c → x = b) →
        g a b c = false) →
      (∀ a, Nat.testBit mb a.val = true → ∀ b, Nat.testBit mb b.val = true →
        ∀ c, Nat.testBit mb c.val = true → a < b → b < c →
        (∀ x, Nat.testBit mb x.val = true → a < x → x < c → x = b) →
        g a b c = true) → False) :
    ∀ c ∈ premCodes.map dm_, Sat (gval g) c ∧ NT c := by
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨code, hcode, rfl⟩ := hc
  unfold po_ at hok
  rw [List.all_eq_true] at hok
  have h := hok code hcode
  rw [Bool.and_eq_true] at h
  exact ⟨sd_ h.1 hpacket hanchor1 hanchor2 hanchor3 h6810 hq
           hcontraMono hcontraJoined,
         naz_ (by simpa using h.2)⟩
theorem ss_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {rows : Nat} {premCodes savedPacks savedIdx savedOutPacks : List Nat} {stream : Nat}
    (hcheck : cs_ rows premCodes savedPacks stream savedIdx
      savedOutPacks = true)
    (hprem : ∀ c ∈ premCodes.map dm_, Sat (gval g) c ∧ NT c)
    (hsaved : ∀ c ∈ savedPacks.map dc_,
      Sat (gval g) c ∧ NT c) :
    ∀ c ∈ savedOutPacks.map dc_, Sat (gval g) c ∧ NT c := by
  unfold cs_ at hcheck
  cases hrun : rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | mk derived ok =>
    rw [hrun] at hcheck
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨⟨hok, hlen⟩, hidx⟩, heq⟩, hbound⟩, -⟩ := hcheck
    rw [decide_eq_true_eq] at hlen heq hbound
    rw [hok] at hrun
    have hderived := runRows_sound rows stream _ _ _ _ [] true
      (fun i hi => hprem _ (nthChunk_mem 100 _ i
        (by rw [List.length_map]; exact hi)
        (by rw [List.length_map]; omega)))
      (fun i hi => hsaved _ (nthChunk_mem 100 _ i
        (by rw [List.length_map]; exact hi)
        (by rw [List.length_map]; omega)))
      (fun c hc => by cases hc) derived hrun
    intro c hc
    rw [← heq] at hc
    rw [List.mem_map] at hc
    obtain ⟨idx, hidxmem, rfl⟩ := hc
    rw [List.all_eq_true] at hidx
    have hlt : idx < derived.length := by
      have := hidx idx hidxmem
      rw [decide_eq_true_eq] at this
      omega
    exact hderived _ (nthClause_mem derived idx hlt)
theorem fs_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {premCodes savedPacks : List Nat} {stream rows : Nat}
    (hcheck : cf_ premCodes savedPacks stream rows = true)
    (hprem : ∀ c ∈ premCodes.map dm_, Sat (gval g) c ∧ NT c)
    (hsaved : ∀ c ∈ savedPacks.map dc_,
      Sat (gval g) c ∧ NT c) : False := by
  unfold cf_ at hcheck
  cases hrun : rr_ rows stream (co_ 100 (premCodes.map dm_))
      premCodes.length (co_ 100 (savedPacks.map dc_))
      savedPacks.length [] true with
  | mk derived ok =>
    rw [hrun] at hcheck
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨hok, hhead⟩, hbound⟩, -⟩ := hcheck
    rw [decide_eq_true_eq] at hhead hbound
    rw [hok] at hrun
    have hderived := runRows_sound rows stream _ _ _ _ [] true
      (fun i hi => hprem _ (nthChunk_mem 100 _ i
        (by rw [List.length_map]; exact hi)
        (by rw [List.length_map]; omega)))
      (fun i hi => hsaved _ (nthChunk_mem 100 _ i
        (by rw [List.length_map]; exact hi)
        (by rw [List.length_map]; omega)))
      (fun c hc => by cases hc) derived hrun
    have hmem : (0, 0) ∈ derived := by
      cases derived with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        rw [← hhead]
        exact List.Mem.head xs
    have hsat := (hderived (0, 0) hmem).1
    obtain ⟨i, hi⟩ := hsat
    rcases hi with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rw [Nat.zero_testBit] at h1 <;> exact absurd h1 (by decide)
theorem nodup_of_sortedL : ∀ (l : List Nat), SortedL l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons]
    constructor
    · intro hx
      have := h.1 x hx
      omega
    · exact nodup_of_sortedL xs h.2
theorem head_le_of_mem_sorted {x : Nat} {xs : List Nat}
    (h : SortedL (x :: xs)) {y : Nat} (hy : y ∈ x :: xs) : x ≤ y :=
  le_of_mem_sorted_tail h hy
theorem getLast?_mem : ∀ (l : List Nat) (z : Nat),
    l.getLast? = some z → z ∈ l
  | [], z, h => by simp at h
  | [x], z, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [← h]
    exact List.Mem.head []
  | x :: y :: xs, z, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.Mem.tail x (getLast?_mem (y :: xs) z h)
theorem mem_le_getLast_sorted : ∀ (l : List Nat) (y z : Nat), SortedL l →
    y ∈ l → l.getLast? = some z → y ≤ z
  | [], y, z, _, hy, _ => by cases hy
  | [x], y, z, _, hy, hz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    cases hy with
    | head => omega
    | tail _ hy => cases hy
  | x :: y :: xs, w, z, h, hw, hz => by
    have hz' : (y :: xs).getLast? = some z := by
      rw [List.getLast?_cons_cons] at hz
      exact hz
    have hmem : z ∈ y :: xs := getLast?_mem (y :: xs) z hz'
    cases hw with
    | head =>
      have hxz : x < z := h.1 z hmem
      omega
    | tail _ hw => exact mem_le_getLast_sorted (y :: xs) w z h.2 hw hz'
theorem head_lt_getLast_sorted {x z : Nat} {xs : List Nat}
    (h : SortedL (x :: xs)) (hlen : 2 ≤ (x :: xs).length)
    (hz : (x :: xs).getLast? = some z) : x < z := by
  have hmem : z ∈ x :: xs := getLast?_mem (x :: xs) z hz
  cases hmem with
  | head =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x < y := h.1 y (by simp)
      have hle := mem_le_getLast_sorted (x :: y :: ys) y x h
        (by simp) hz
      omega
  | tail _ hmem => exact h.1 z hmem
def finList (mask : Nat) : List (Fin 16) :=
  (elems mask).pmap (fun i hi => ⟨i, (mem_elems.mp hi).1⟩) (fun i hi => hi)
theorem mem_finList {mask : Nat} {x : Fin 16} :
    x ∈ finList mask ↔ Nat.testBit mask x.val = true := by
  unfold finList
  rw [List.mem_pmap]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_elems] at hi
    unfold Nat.testBit
    simpa using hi.2
  · intro hx
    refine ⟨x.val, ?_, Fin.ext rfl⟩
    rw [mem_elems]
    refine ⟨x.isLt, ?_⟩
    unfold Nat.testBit at hx
    simpa using hx
theorem finList_length (mask : Nat) :
    (finList mask).length = (elems mask).length := by
  unfold finList
  rw [List.length_pmap]
theorem finList_nodup (mask : Nat) : (finList mask).Nodup := by
  unfold finList
  apply List.Nodup.pmap _ (nodup_of_sortedL _ (sortedL_elems mask))
  intro a _ b _ h
  exact congrArg Fin.val h
def finSetOf (mask : Nat) : Finset (Fin 16) := (finList mask).toFinset
theorem mem_finSetOf {mask : Nat} {x : Fin 16} :
    x ∈ finSetOf mask ↔ Nat.testBit mask x.val = true := by
  unfold finSetOf
  rw [List.mem_toFinset]
  exact mem_finList
theorem finSetOf_card (mask : Nat) :
    (finSetOf mask).card = (elems mask).length := by
  unfold finSetOf
  rw [List.toFinset_card_of_nodup (finList_nodup mask), finList_length]
theorem hcm_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hnotTrue5 : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true)
    (hnotFalse6 : ¬ ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false) :
    ∀ sgn mask : Nat, sgn ≤ 1 →
      ((sgn = 0 ∧ 5 ≤ (elems mask).length) ∨
       (sgn = 1 ∧ 6 ≤ (elems mask).length)) →
      (∀ a b c : Fin 16,
        Nat.testBit mask a.val = true → Nat.testBit mask b.val = true →
        Nat.testBit mask c.val = true → a < b → b < c →
        g a b c = (if sgn = 1 then false else true)) → False := by
  intro sgn mask _ hcase hall
  rcases hcase with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
  · apply hnotTrue5
    refine ⟨((finList mask).take 5).toFinset, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup
        (List.Sublist.nodup (List.take_sublist 5 _) (finList_nodup mask)), List.length_take,
        finList_length]
      omega
    · intro a ha b hb c hc hab hbc
      rw [List.mem_toFinset] at ha hb hc
      have ha' : a ∈ finList mask := List.mem_of_mem_take ha
      have hb' : b ∈ finList mask := List.mem_of_mem_take hb
      have hc' : c ∈ finList mask := List.mem_of_mem_take hc
      have := hall a b c (mem_finList.mp ha') (mem_finList.mp hb')
        (mem_finList.mp hc') hab hbc
      simpa using this
  · apply hnotFalse6
    refine ⟨((finList mask).take 6).toFinset, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup
        (List.Sublist.nodup (List.take_sublist 6 _) (finList_nodup mask)), List.length_take,
        finList_length]
      omega
    · intro a ha b hb c hc hab hbc
      rw [List.mem_toFinset] at ha hb hc
      have ha' : a ∈ finList mask := List.mem_of_mem_take ha
      have hb' : b ∈ finList mask := List.mem_of_mem_take hb
      have hc' : c ∈ finList mask := List.mem_of_mem_take hc
      have := hall a b c (mem_finList.mp ha') (mem_finList.mp hb')
        (mem_finList.mp hc') hab hbc
      simpa using this
theorem hcj_ {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hnot44 : ¬ ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 4 ∧ B.card = 4)
    (hnot53 : ¬ ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 5 ∧ B.card = 3) :
    ∀ ma mb : Nat,
      (((elems ma).length = 4 ∧ (elems mb).length = 4) ∨
       ((elems ma).length = 5 ∧ (elems mb).length = 3)) →
      (elems ma).head? = (elems mb).head? →
      (elems ma).getLast? = (elems mb).getLast? →
      (∀ a, Nat.testBit ma a.val = true → ∀ b, Nat.testBit ma b.val = true →
        ∀ c, Nat.testBit ma c.val = true → a < b → b < c →
        (∀ x, Nat.testBit ma x.val = true → a < x → x < c → x = b) →
        g a b c = false) →
      (∀ a, Nat.testBit mb a.val = true → ∀ b, Nat.testBit mb b.val = true →
        ∀ c, Nat.testBit mb c.val = true → a < b → b < c →
        (∀ x, Nat.testBit mb x.val = true → a < x → x < c → x = b) →
        g a b c = true) → False := by
  intro ma mb hlen hhead hlast hchainA hchainB
  have hma_ne : elems ma ≠ [] := by
    intro h
    rcases hlen with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h] at h1 <;> simp at h1
  obtain ⟨loV, xs, hma⟩ : ∃ loV xs, elems ma = loV :: xs := by
    cases h : elems ma with
    | nil => exact absurd h hma_ne
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hheadV : (elems ma).head? = some loV := by rw [hma]; rfl
  have hmb_head : (elems mb).head? = some loV := by rw [← hhead, hheadV]
  have hlenA : 2 ≤ (elems ma).length := by
    rcases hlen with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  obtain ⟨hiV, hlastV⟩ : ∃ hiV, (elems ma).getLast? = some hiV := by
    cases h : (elems ma).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      exact absurd h hma_ne
    | some z => exact ⟨z, rfl⟩
  have hmb_last : (elems mb).getLast? = some hiV := by
    rw [← hlast, hlastV]
  have hlo_mem_a : loV ∈ elems ma := by rw [hma]; exact List.Mem.head xs
  have hhi_mem_a : hiV ∈ elems ma := getLast?_mem _ _ hlastV
  have hlo_lt16 : loV < 16 := (mem_elems.mp hlo_mem_a).1
  have hhi_lt16 : hiV < 16 := (mem_elems.mp hhi_mem_a).1
  have hlo_mem_b : loV ∈ elems mb := by
    cases h : elems mb with
    | nil => rw [h] at hmb_head; simp at hmb_head
    | cons y ys =>
      rw [h] at hmb_head
      simp only [List.head?_cons, Option.some.injEq] at hmb_head
      rw [← hmb_head]
      exact List.Mem.head ys
  have hhi_mem_b : hiV ∈ elems mb := getLast?_mem _ _ hmb_last
  have hlo_hi : loV < hiV := by
    have hs : SortedL (loV :: xs) := by
      rw [← hma]; exact sortedL_elems ma
    have hlen' : 2 ≤ (loV :: xs).length := by
      rw [← hma]; exact hlenA
    have hz' : (loV :: xs).getLast? = some hiV := by
      rw [← hma]; exact hlastV
    exact head_lt_getLast_sorted hs hlen' hz'
  have tb : ∀ {m v : Nat}, v ∈ elems m → Nat.testBit m v = true := by
    intro m v hv
    rw [mem_elems] at hv
    unfold Nat.testBit
    simpa using hv.2
  have bounds : ∀ {m v : Nat}, (elems m).head? = some loV →
      (elems m).getLast? = some hiV → v ∈ elems m →
      loV ≤ v ∧ v ≤ hiV := by
    intro m v hh hl hv
    constructor
    · cases h : elems m with
      | nil => rw [h] at hv; cases hv
      | cons y ys =>
        rw [h] at hh hv
        simp only [List.head?_cons, Option.some.injEq] at hh
        rw [← hh]
        have hs : SortedL (y :: ys) := by
          rw [← h]; exact sortedL_elems m
        exact le_of_mem_sorted_tail hs hv
    · exact mem_le_getLast_sorted _ _ _ (sortedL_elems m) hv hl
  have witness : ∀ n m : Nat, (elems ma).length = n →
      (elems mb).length = m →
      ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
          (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
          (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
        A.card = n ∧ B.card = m := by
    intro n m hn hm
    refine ⟨⟨loV, hlo_lt16⟩, ⟨hiV, hhi_lt16⟩, finSetOf ma, finSetOf mb,
      hlo_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_finSetOf]; exact tb hlo_mem_a
    · rw [mem_finSetOf]; exact tb hlo_mem_b
    · rw [mem_finSetOf]; exact tb hhi_mem_a
    · rw [mem_finSetOf]; exact tb hhi_mem_b
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [mem_finSetOf] at hx
        have hv : x.val ∈ elems ma := by
          rw [mem_elems]
          refine ⟨x.isLt, ?_⟩
          unfold Nat.testBit at hx
          simpa using hx
        exact bounds hheadV hlastV hv
      · rw [mem_finSetOf] at hx
        have hv : x.val ∈ elems mb := by
          rw [mem_elems]
          refine ⟨x.isLt, ?_⟩
          unfold Nat.testBit at hx
          simpa using hx
        exact bounds hmb_head hmb_last hv
    · intro a ha b hb c hc hab hbc hbetween
      rw [mem_finSetOf] at ha hb hc
      exact hchainA a ha b hb c hc hab hbc (fun x hx hax hxc =>
        hbetween x (by rw [mem_finSetOf]; exact hx) hax hxc)
    · intro a ha b hb c hc hab hbc hbetween
      rw [mem_finSetOf] at ha hb hc
      exact hchainB a ha b hb c hc hab hbc (fun x hx hax hxc =>
        hbetween x (by rw [mem_finSetOf]; exact hx) hax hxc)
    · rw [finSetOf_card, hn]
    · rw [finSetOf_card, hm]
  rcases hlen with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hnot44 (witness 4 4 h1 h2)
  · exact hnot53 (witness 5 3 h1 h2)
def up_ : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s =>
    let ty := s &&& 7
    let w := if ty = 0 then 22 else if ty = 2 then 20
             else if ty = 3 then 35 else 7
    (s &&& (2 ^ w - 1)) :: up_ k (s >>> w)
theorem sA {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {A B : List Nat}
    (hA : ∀ c ∈ A.map dc_, Sat (gval g) c ∧ NT c)
    (hB : ∀ c ∈ B.map dc_, Sat (gval g) c ∧ NT c) :
    ∀ c ∈ (A ++ B).map dc_, Sat (gval g) c ∧ NT c := by
  intro c hc
  rw [List.map_append, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hA c hc
  · exact hB c hc
def ui_ : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s => (s &&& 255) :: ui_ k (s >>> 8)
def uw_ : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, w, s => (s &&& (2 ^ w - 1)) :: uw_ k w (s >>> w)
def ml_ : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => (if m.testBit k then [k] else []) ++ ml_ k m
def uo_ : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, s =>
    let w := 5 + 11 * (s &&& 31)
    (s &&& (2 ^ w - 1)) :: uo_ k (s >>> w)
def sb_ (A B : List Nat) : Bool := B.all (fun v => A.contains v)
theorem sB {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    {A B : List Nat}
    (h : ∀ c ∈ A.map dc_, Sat (gval g) c ∧ NT c)
    (hsub : sb_ A B = true) :
    ∀ c ∈ B.map dc_, Sat (gval g) c ∧ NT c := by
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  apply h
  apply List.mem_map_of_mem
  unfold sb_ at hsub
  rw [List.all_eq_true] at hsub
  exact List.contains_iff_mem.mp (hsub v hv)
def P0 := uw_ 256 19 0x1b952ed50ef5baccba55b90cfb72d32983b76410a86ed509b2191543232865b2e9fee5c2d9760ca426dd95ee5b5ba86bb7526a5d6dd4c7ba98b92cb765d464bb5dc75f30c97a5d5d4ba9b987bb70e36ea0a98835310b50caa5d84dd4387543aa864e5482d431974322a82099481eda9fdcba6eca565d51ee5ab76530ca87a1d9254bb15210b72e6b25da43a19ca878ea82dd0c94bb1853216a6401d4cb43b1b76507752b9950b32a1b5321772eae5d514b997b9731b930372a2ee5c3954014e6460c85d318bb5418ea86dd882e53a86531ac642eea414bb15ba74aea857fb655c319dba772e43f729f54195b95450c64e55056541aba83b6a42b6a0c19080cb867b92af6a5e76dcdfe54f90eb32ea1dd3b59532bf2e82950ef6dbded9726420cc84365d47db9598c86d5081ee52ddb54d974b7b6d56e4c2dca990ca65d8c9a10817643774a450c41e53adfb95597482550ebb19286319f95172e9fedcbbb950974edd50853a18b541052c63772e8aa10a652128420d8c854b193dcb79b9317b72d431089632686436a5d632a1cc876f752eae5d8b190db975775296ea5eee5cbba9772ea0aa5da43191db9799530f6e5f4321bdc97394eab6e6032995edc954ea976552f6aa28630b6a8425d0d654c3764276ea5ee9d16d4c5fecb12c8776e5c3190887436a420ee54ddd3a4c863772a88c84276e4b952176a433b6e9dcba3db52bb6eb65509ee53cda76686215d90d3218d3210b6ec9ee5d1edaa5ed9554ea4edd406d4bcca764ea873b72af6e50da989b9517b6a6ecba6dca8774a8ee549dd3ab542159750b6ea0654c08643bdb732190d6e544fedcbb95372dd6dcba5ba75
def P1 := uw_ 256 19 0x730a6e5d4d32a1ddcb27b9656ea49dd497a862f30c5a5d8b43b148762b2ea4e5d4a32a126542ba865710cada195a432b2864e50cac21938432308655d0cab219164326a864eea47cba8b97516eca3d0c86a1909a874350c93aa53cb29da987aeca6d90c0b210964313b96b54c80ca884654192e86b294f64a9ddcb44ea656ea4c3a98f952014ea76a1cf6529dba7390ea7a1d95d3a84b8734ea6294c866429cd9536c6416e54d3a982a520752e77ad4d6c31cc732794e598c40b1081db5350c40a1cc84b90fdca912c4255082d4b9c753212a429d4855390c973212a642d4c8ee43ca752f2e812dd4e63a99c763f74eaa9cc8ca9037320a86419d50dcc39a972194e65e5d4acba9953210ea43e5d4da1901dcba10c43218c4c310d6310aec615d9025c309a32134c426a085d43088631575026d084dc10acb815b702dd50065c1176506ec83e61d74bb2ca87676a806d502baa00863232ea832a08caa05a532f52e918c86f4a15e9749fb7498c42c9083dba76c842e9d502108775428ea842e989ca080b752ea643d50c465d42cba310ca6a58c154c1aca935b9072194bbb21ca832b6a83f6dd4ca90bdca83b52eed441dba8bda95590c73b6a7edd31db76950873b661ecba3db74d5306b260ef654fdc9774ea5dd4c86dcbc8642b4a84add4865bb1b752774e5fb5d6d3a92643099526fb6d6ff5af7642b2e85aa10e7ee537421bfb92ae9daedc2bda9454ea7b2e5a53aa3b421db94c72996da991ba65bdaea6190ef6d2aba647fdb6ed94a7dd45eda4bd2a97e551da9029543590c2994c6ebb24fedb14e8772e556d3a35431372a4ee9425321cca7416ea8e5508dd291ca97
def P2 := uw_ 256 19 0xf70e9261083a906a952772437ae5d6dd1deb5490e856d909db10adc961974d7fb246d3afdca5b974cf5486edd31a532575082e98fe5c35b9723b4ca772a6f6d90db95f0c87771506aa15ed52bfdb93550bedaa5cb529972c36e5a76cb5cb87d952d5d90aeaa129621fb93032e60dcc22cb827db653a9dbfed4a8310bfaa97721d65c9acb83fb0ebf729afdbad5210d52a8edc857e546fba8792e8fb71b6e4b5db52b9724f6e4a65d30a8325b6a5fb698edcafba843950b7b2996e49a86415b728b6e936e4c4d984f2a857ae9a6cba5fe955b5297950bdbb12b753f6ca52d9086e433ca7438ea95d0872a102cb5214ea53714a6dd2bba53394a8f6ddbdba91b542a8420aa60af6546d974b72c9b2e99baa13a63236ea86e9d94b21acb86db7286990c53aa3b720bb74ae50c765a9ab831b970b3ee96edba1db54572a932e567dcacecb97aea5b6dd6cba0197201b529fb6e56dcb5cb65d96a8ed4cbda99196329b75036e614b98cc864d972a6e9515398bdc86d0ca77f6d54a18ffdb972e41298c6654b3a96112c6332990dd3acca5476ca1b2992ba90698430ec862d90cdd393963272c85f2e1edb21dfdcb3fb967b72dee5d7dcb9bd752f6ea6e5d4bcba939753f72deee5bdea873b50f72a1edd43dd9873b30e7261fee5b5dcb6f752d6ea58ed433ca863950d7261adcc34d9761b2ed325da5cbb0b976152ed361d8643b7dcb5bb96b6a616fcbabe9757b2eb725d5e4bafa875750eb76594e4b2db965b52cbea194ebb2da76534ecaf72d3dd4a5ba94750e8e61d3d4325a864750c966191cc326976452ec8a1d92632a4b65494ca9219503b2a3a863b30c6e618e43b1a8763
def P3 := uw_ 172 19 0xf4ea8fb693d3995ea75bfd48f69d15c21bda757b242e950ae4b24a64296c87e54c85d3b5d942db94bf7216ed4a5a974bb4ca369daba9928742b94cb3b6a03190253200c6217b1d6ed3aaa984f72a8b6a55dcb9cb743bf729dd50d6531d865232e657b64adba95fda9cca653218af6da2b8527b682b6dd76c3aaa7439f970dd506f6ca5a754fb4ea2a5535cb97cba70a42065c8521085ca7439529765cdd41978632bfd73ea611653a4feba56ec6e60caedb2fa983bf72ef2a56ba90995424a420ae98efecb8ba83953093aa633b219cb757aa8772dd2eaa18d853dd94e9d0c1eca95dc643b8a9f6e58da90a7420d0e6425ccaaa108b542bb92e6e55153b129743bfb68b2e60aa18d954172a2172a5454993dc94552867ae5deda8a621032843ffae55ca9054212ec43f2e56fdaa3ca94eca650c842fecadca977d6a8edd00f6da9b96459528a610ee4c26ca9852861320cbed4adeda7bd74e7b6e96d49fca9650c84655076dbb1edca36a832a551cb20bb6414e4211d4413a884fdc8db52d3f6e7e54c7fecbf9751f72a2febabb951772c97f9d776dd0a983
def P4 := uw_ 256 17 0xe6000e28100ef806b803b80cd1a2418a10061a0d88380d2b090360384d42630089901318068c0b120d0902227b00bc1a28308c28cc844dc32a0d410e2218a4506250288c34b0f9000183800dc5b007c1048a30f0437a20b650425286c2309460e061a28603b01c240d820cb019063188c03853e802194816443c507e006039414c403640853059430a33936001a303850148c1d504e0c6f4030f608750c6b0002f000a700278043c028ee02680aa8183400b611491a8408a600316011b049c15420694924b01652588d2e280171008a18d89251301c300c6804a60142f80379a88020deca10051a101dd146149807600418c25c01c4808cc07101d5120349032482c600a09e0c944708568006160904f02978d84192c2ec41ea001b02f884669436c40051c3a0462c1809a40386085282518114608a60053402b2014b0a8c074402ca0161875024054dec0114d070a03c2820e301a18028680659d0c1e205865809261d061e025f41271c0018b06940122c006982e107610b860006396600ea108e221ac002898248c3418c45286290183870600932129803448041dc706051901d08032c0b30002b4363080a7388c3e8000a27ba504d88611700ccc8ca4008de2960644804ac19c00293014c80c6400559e08011580e2405920cc6118986c8015c01a600e4a08a2c27401d44173002a603a806ea00cd0076003a087c6005d006a8019300d1803700034c006e00c7004b836802d4006980e8a08e603c401ca00
def P5 := uw_ 256 17 0x1a4401d8c2a30068f0ac4004fc087e103f06c4001ff804fd405e2129b1142530694502870823801b5d007021701839984a0c0ee806f11159110048e050733034331a081e7408741158a1b6210e108111d5b020688804b1441b59440c2904836f003c8a1e4928e430f0586805ed480c8b0832a0309e190fd6007308412d022a88827901bc646045280cb486654a05e20ac2217b403d089e2216431874102252058692833964a412582a12d140342838292a8a00cacb4524d853c4290c9814581a0d202ca60ccb2280b1405529a234b4166086ed40b30c8611672c019149c82680c69086e902f0166014dc582830946624ba30450684c3026480a251206e906b4a9498680c0e00d28244a201bf20d249144710186641858515091480a540e08f704304aa3412dd0c39143023b8545c9218228a6a105450c2a1e602f0706054c03a9256c10a35846e462a023181606145201298704b06d0175054b01f0218ea0b3505e0c2fc017a10f700430e095438aa1bb00cc700c94318a41c48c30cecc4338a188cc02a4e6ac172a09cb04071879410c8c1f105e046341836a08c2600730055717042158c38c6586301ac7018d8b00056722b19d08c2ac62d802ac01f00f881ad0276226d01d4025de010100f00c388560119d064c162204961a210005712261c421c04701171b0341294d047c823928c0b2c26230110d112c16500c40fe620f00b426c1d2006294f112780e22170104d0a1c0286e463064a4bb0240c343160
def P6 := uw_ 256 17 0x72406d105a4406860e8a4864a14c201330748052241c821500f8227b82418460c6100c17e103f80c012a81454440bc33521935140d558011160448c14941a8201919c410051653801a0a0b8804cb0ba485085e507082179a0c1a2c2222c0256020d8225e450c6611b6080609fe020129402858cc20304cc807922a00c58488c182a600bc406c60b0c027b068cd832c04f346496164d13351492948700acca52d06008cb9a4a76087a880190a710832901183061427810024a9d04b343498a64c8d25469348cc0a5188b3d00b0c4a0e052a0d244374a34812d00a581837028d061ac4a286c20b600440dcc511819924d013280036e68a0c825818d300f295190079182503d431549883c8556620d71529741063505e812f029007a3c02ce382f049f80486a64e0727059b824a2680146403a40513330411b00507938a4e1603085ac561821d89071a22051a311c8333044618454b142a1d184670074070c95b218c88d61c4bc225a75052076d541c2a18c4510a96154775408c4305418cac108783c30406a80c26303c9c1a514282a1462259950d8a86154b12c81164028af0d803488132212ac21c470e859c5849818f05114861f0860ac6341402b5803b0aa86091c3a05f15068a86015c421d9558428f20c4c1c0603610cac2145b083d815e42b2001af02a78256018b015a00eb0c00fd007e141f260c6118c88ce00bf201f8962352828c180c4c5418c3118328838079a18c6310e20804781e3040d2e2b43
def P7 := uw_ 256 17 0x117004b820b20859009c8016c041e0458801d400ba04b08058c22c103608071400ea007306ca53252a529230a4546510680392c2349c6442c7271195a101526518287053828d9458d0a3729230c2d940ecc076207b70301816ce343007b16281314031361a1b225581d1c48b7c4133a2881a6c0c76419be0a19e10c8876c03b14260195dd206819b65889107180aed1a10a4de10cc7014901f604c06d878060d01845050c610470815841a421261019148c0c28c2164401ac6c91062858a0700a76071b090e0706ce066828c70180d03053081761182c044704238209c0a262116c2876061c1c420ad84c6c2451b222d814703e22807b08cd8343096c27443101f888701438051f0363851603236407b0a8d811ec0ab601bbe2819642e88c6174328c40e8138408e20403a98554c4aa6455342a98117d884e11a703939449c07c0c463340792d0cc686019f042f86d0c4ac6112c01b4311559281b0801928109c0265022702c328407a8857a180a8b0f40c7084f9027b23082158329b1075a2138a520454400d624a400558019c650d350ce2602889a0e12450c1a4948a4f3600650431823980be441684408259980f3090a82696514b24bc035e812e11945430452d2a92b019c4930550d068500478026c6c25218c0517430db80674d086484151100c46a823cc840582402c65908141b7828a419d8d08341944464220e27083311428db806d019300d18c31ac945360864195a09a041e9508020b9232b4a10
def P8 := uw_ 256 17 0x250a3816598179059c294854a0615048a4482b9928018a8b079228a0649c8a481897661483490c5084c14211a6f004fa02f3013e409ea06b882dc41b8a0e95072a83554156a08f504e68257410fa0dc305c9826cc12e6096b078382e1c1c8e0d4705a382c9c134e0dd084f2421f213550dc184f0c25c61c2b0d15854ac315613e089e24595226a918d4896a443d221d513838b7024f812f1093c849ac243e126a890f449e124e8938549a2a4b15254a9265494aa49552456921b4938648ab24359278293894874a4e1521ca91554871a60ad2856922b4895a42ad27819390c878643a321c99254c91a642d321c5982aca15648ab206d9e01cb40e4b0738439621c990e528721c39311c868e4c27251390c9ca14e48a721539285c862e4297206b980dca06e483734079603ca41e490f21879823ca11e488f3f0057a029f016e08af0453a2297114e28b8545a2a2b15154a8a65458aa2a5514aa8a1d4515a291d142e8af0253a1297094e24a1d253832871960aca856522b2895942aca1d1582aaa15548aab700d78069d034b81a710d0e8687234e09a1c4d82a6a15348a9a154d03a681b34e05a056d034e81577007b403d601ec40f5207a503d0c1ec10f5087a443d0a1e848f40c7a113d029e806f600fa807d203e881f420fa047d6e01c152ce0561c2bc01dd00ee207770077803c151d0a8e454738138709c381f45808ac0256018700a38082d0116804b40c0e0507018380a1c030e024700a38031c042e0
def P9 := uw_ 256 17 0x2236c419c90e1506522383119780cae3417032b8b0580db0298130c32134189598800ca399221c28a6920183a928602a3a50b05606a51952a2ae42531091142a8424e0472c52d06354921514560cac9241a28b2c1062168a24ac8210e103304112612a4a45060a96c4635831bd100602ea419c8524944d483aa54352333c810da0002519231a51950a56ec117228b4a202c54d4180c15128303027a42c28952c8489888146a4c352c1309490332004858860cd8609423d4460a19028d0224c00c2c260c708878c053300aa205a400a8184919e0c13454ec080206c412f01a5282c181600c16a027d20a0521ee9097224da2025411a0608c482813f49003212e4402a525c01fa149c6401b200a952282c03153818c94184624021b720818c524e203602281b4c860e069112a0615022a850941817e508d92461963212a18150a0985848121a025910a1ec4a9e8404a4400954c895a218306a4d090442c282bf10c430683284089a3212c322e38242c301a42c52491460e980992653292a90b0ca5d302f082e301c680a51164d0b26519d820018dc10ee584b09495146680d6c07082359065ca860a94331a4b01ac906e15140c2bb82101158d099181a09852a0b3c059091a08a90b1325a20e814c51a4aa3330600c8a441c0826ec519108d1a12d90b2c90b2a2c83190a06f504b1113300dcc8b282942835814d0590809342c8c88c50416822347680f0480c06843144a258d18108d681970a4a5248152406214
def P10 := uw_ 186 17 0x2458182c0c3400d9022c8124c0c864ca006058d0301906045a03115628030431a5009098d02b50383094102e0430a21862b18628b2340f3207828bcc4a0424c11260ca8190d3e100e424884b08458c10fa20784259a09e250c048d324a582c7d121e20cc143f48c24258312408d2212903a082ca004961a091c92119243092044b16090760290d410a4e69071185125407280321864928017b4120a290a01bc149ca251b0100cb2a417412a4084e8c30305346144514d316484138d40448a2c20ef908768422c60222e95134d21a590dc286991348a3ac920c89068481c2400532150e852770c2004a61451161368a1b4195090d030c91861150da813b48422332ac10d20814636c28a032a50a40344a08dbc44d60c8704340a4c8a121a09741a4d22b4515a292891a0b22ad408e033994949310853062446c504304dc825342a9251f9812913009340d09d90cac5250c493211d08cfb0259606a11d5321ac1a502956443589200c92a03395454ca2a89888233891c39806846dc226e111ca85b406da232a0a611c111465
def P11 := uw_ 256 32 0x682041600a010ca120182c280025003b082108d100a100cd602052a020182a88482062a020183148e2009a002218288868805280060104b104320446061804a8201834880a180c8828182488282032a020382a080a0108b1024a0306060105a104920446008700c9280420cc8d00e10000a200d6202220ca8820e0a0082208c600a200ce04a4050c04a2044a0614050c0822089a8280e4800a0108270624050c08210893060404b42210349004a80518080608ca008600da8220e420c0209a20280424a48210e8100a040c348030e21008980d088700e1008210e41022042834a020d8208030a890283022908030a290203032908030e0904030689042204ca042104c90183010d01824110c481066101430115048207420180414a404a8045804a4045408240c4c0294024c0a040c648030c890481064900055004b08c80b0808240b14482066208820f0200061005b421060b010c8150828302490403060d0e080948020c831080a040c8c2030351020303450222029a0422074200ca0096000a5008b0a0108a514a01160181014b00254030c0601042700b1008700a100d500b1008d082108c520382c08a200ea0028203160602046a00a180c481818128800b200c608380b08083808c808180cc800a100c7182016a0ca00960000a3009908240d0c0601041722102c9022302450202422942a403440149011500c30095065005900602056208220e8208820e420249030502a40314008240cc404d0071008140a2c189011501830119080308a9008240b0c0821089500a1009b18301510221024b0203030d00821084b1848150800a600ca22302c10e2009600009600ca0c1809484810623018301610181816080065004bb080c48028c034402830245008c80d0800a6009a40306610282031a068804680242830480a300c5008380d080a100cb022182c08470071008c00f40008380c881c2011600a010c3122102c3000a100cb00a100d300b2008e2820346020302a90202420cc0a040ca4482064600a300950403062904d007100180410cc1890161020302a500614044c40304a9008d00d10222031a024883048183012501830145000b1008b8030e81060205a20602058a0aa00d20008380a8808380a4818a01160282036204210649008240c940a040c9408240a94082408d40494044c20303490688054800a040c2c4210643048c064404a40644028103610203028d004a4044c428074808280e880ac00d400cc00b40028c03140222034a0181814881830115020302c9060c05440183014900a300c901830129000a100970294030c20303610282034a08a00f200482064a0a200d60022202ca06a00560000b200ca0494050c0624044c08300cd04a007600ca00b200422064a0602054a0a200da008a00e60008240a4c082408cc00b400cc
def P12 := uw_ 256 32 0x6240544008210ca108210a914a40544008b00a502430311028103150122811482228304826083048282824482c1030502014222c22902c100415040b009100cb008d00c320d03110243030502c2030a00601041b28303050182811488220c8a048906110242821488210c83014301190483061101418118808140c8c0421044b08280cc80245020b8810f01030302190261021500221021b0a24084c182812481828144800aa00d206880458180414640251020b0a01081b4a1061100805082b0a040c4c08050a311814104c180412940145010b08210a150805081b180412a408300d9000a500c9024a031208980b0828103230060405a422042c240426041a20b02c104220712018101630182014e008210aa1021102a5101412a400b100c9122411441824128420242a0c28c026400601042d00b100c3006500530211022d021102b10618058806280588061005b000b100c508180aa840184c884018628820182c88060104330031002f201828c80432044a22202960021102a90a1808a804a104072a20216080188a8840184a888018a288060105070a1809482018328882108c900206023a28042234c0109a100212022ee10099000a020c260a020c32025203061484110c08030a251804150c202220c660c0514028182448062204462218244808220c0e029203060213020d00a5009908120a2600a3008d180212862444300c0152010e2284300c061204461284110c082208d208220a860087009900a300c90684050c1818144810b0151014c0194018301310a020d0a008c40c0c0602049aa020e8208820e220082208ca04a2044628302250123014501804125448207220403052902804360408060ca20806083a0622044a8820c4a0022102170a240c440a0408ac28a031202810349060105a100434044c081408cc24a021605240644008060a8a182411140606044a0684044c0c14084c24a0306008140ca4482070a00a0108170486044a185013101890145008240c540066005a0821088708240a54284826082210319024183048060105312418288808b00d10223028902024224c603042902c40314008380c48c020a8a08810e410601056100211022b0604052c20242c142830311024302150e02081602890311020303150482061a04810741008240c8c08240ca41850151040306490422054a00a2408548030c2901828148862007600403048d00205021b08a4084c18c0164008240a8c48304290403064501a2014a00a01083518041494082108174a407040202428c41850161020302b100151010b20242a140215020b0095008b221028b020a8304808220b0a0498070828182608221034300c18098820302c500c24084c22302850e010861040c07440e020862028a021606880458008940a0c0252030a0601042b18181188
def P13 := uw_ 256 32 0x22a0342021a0342028603420226034202160342020e034202c2021a007200560072004e01c101070071004d0071004b007100470017001d4204603442046414203830480a010c85060204aa22042434642051208210c89048a061200602052aa500d1008210e09060a051208280cc8006040534021102278280ac8042806c802c203060a010d210a010e210042a044606010493281024b048107210220220a6220424a40602050e8810869028102690243028902202242600aa00c608120a2a08110a230492044a081208c608060a2a0a0208a682208ca024902150060204a68810e2108820a4a01884140c10c4140c0053004d20222a12a880c480281823082418284806020526421061300602053200a3009508540c0c708046800113010d08220b120413040d0a020ca2020302390222030e2484300c0a020c860063004d0a020c9208340c0c028a0306c020962008220c4610c4120c08220c86148411140292024604c4060c0822084e0292020e08030a3148104630009500c9123014902484210c283021901218144850c04940a020c8a048c05140624051401844140c20222846180210c608980a48e4009c000063005904c4050c082208960252020e1802128a1802129208220a16482054a008220c921a04140c8820b0a0a02098a02604300c02070219181815080803083908210a1308220a92b200c60008220a460093008d1444110cc080b48050c0614008220a4a0602044e0a0108a38880e480283034102230249022142444223030509600e200882094a0a01098302a10215024242114a900d100285023102884211460c052400234030c182411440606050a8820d0a0d200a600068404542024360408d00b10602054602814244428c03240060104870023003b1890151004a40514488074800a0108874204648408940b0440304a50403072101214144448c05440189012500426050a1024125408b00c502830231000a600d2482071201424111408060c8a0688051808050a2360204ca00826088a08340d04002500372a10311020243484022102870486050a48c062400286024a0161010718141304188411140286030ac900b10008210a070226021a24a029202204242c6420582022042c1408300cb0481060b008140c2c4c2061200811082718241484289032100a040c542804225408a4085408140cc424c03140009300c908060a3250c0644020242854015101070292030a0216024a0426044a0286021a2a2024a020242254181414440246021a0a0408b40246030a0624045408240d1402510207c02094a018241054006100572430291020b030500c3009900205023922042864060404ac0a04086c2804246408b00950289021500601050b420859082a10305008380948280424942220316028202ca00205023322042894
def P14 := uw_ 256 32 0x221038302030383018101550103015501810135008500f1008300f1008300e9008300e500a100d5008900d5008300d5008300e304018780822083908201838882028254820182548202823482018234820183828102815481018154808280f0808280e8808180e8808280e4808180e4808280d4808180d4808280b4808180b4808180e280608056822043c0428043a0420243a0420143a042204388420243884202438442204382420243824201438242014380c2804301c2204301c2024301c2204241c2204209c2024209c101415441204109c1804103c08240f0408240e8408140e8408240e4408240d4408140d4408140e2408440e1408240e1408240e0c08140e0c06810445043806480a01084b04320506180111a10a040c1c08240c1c08240a1c0824091c0a04089c0824089c0a04085c0824085c0a04083c0824083c060405640484056406040554042405540604054c0484054c0424054c0414054c0604051c0484051c0424051c0604049c0604045c0484045c0424045c0604043c022403540224038c0284034c0224034c0214034c0284031c0224031c0224029c00a400dc009400dc008c00dc08220e8208220e1208220e060a02081e0822081e04820552042205520602054a0602041e020603a20222034a0212034a0206034a021203460222021e00a2009e0062005e0a01081d0821081d0803081d06010549060105450601041d021103a1021103450221021d0203021d0211034300a1009d0061005d0023003de2008e00d2008e00e0808380d0808380b0808380c880838070804380688043805880438064804380548043803480238082c0e04042c0704042c0584042c0644042c0544042c0614042c0514042c04940704045406840454058404540624045405240454060c0454050c045406840434060c0434022c0384022c0344022c02c4022c0324022c0314022c02940324025402a40254030c0254028c0254022c0254030c0234028c0234024c0234012c01c4012c019401c4015401a40154018c0154012c0154018c0134014c013400ac00e400ac00d402c2038202a20382024a038202430381008d00e10069005500630055004b0055008c80e0808980e0808580e0808380e08068805480628054804a805480618054804980548043805480298038802380388029803480238034802c8032802c8031822843804203438041824101c08c40e0408940e0408340e04082c0e04068405440624054404a405440614054404940544060c0544048c0544042c054404a4041c0294034402340344028c0344022c034402c4031402c4030c02c4021c01c4011c01a4011c0164011c0154011c014c011c00b4009c08260e0206120542060a0542048a0542042a0542041a054206060542048605420426054204160542040e0542028a0342
def P15 := uw_ 256 32 0x22402b4021402b4021402ac00a400ec280222a2201222a2200622a2180212a208220aa208120aa208060aa2060205a206020586021202b2020602b2021202aa020602aa021202a6020602a608050aa1020502b1020302b1020502a9022102a5020302a5021102a3020502a3e02082a0702042a0682042a0342022a0322022a00630059004b0059004a40584061405841804144c1a1011901804148c0a040994303021501804128c180110351c8015802850251008c80a180115010b0191010b10d0151070204620682046200601048d248831080894084c42805c80089409448210a430043805882810343018101590203024d00821088d2818340808210c0d2608310806010585060104550a01085504a8058842105430049805880209022d2202302a22082c880a010c0d0a020c2a0205028d282025a00a010c250481044d180112a10601044d0023002f0065004d04890407088c0c24180c128422183088101415240126010e00a6008e401852280429040740186228220c2884201431448018e808280c248401490107180c160404860682180c1484082c0c84082c0a4460204660202c26040485044304310445201828a8083108450a01082b0a1009b00432040e088a0a1208a809480203022d0221028d1810169004c8070808210a4508210a0d2a0825080065004702890207082c0d0410181588401864880811080f181011b0101812a800a900c3281021b020183608082c08c4082c0b04202c2a0408a40c440429044300a900c5009100cd0a01088d00aa008e220c2c04202c2c048018c8288018c228401868280211028d0601050d0161010d0151010d8018a2288018e2088018a82800a900870211020f00a1008f0251020d082c0a84401842a8801882a808110a290066004e201822a88018e028401846884b0071000051004f0a180c280601044b023203060069004708980c2808a108070a0109070a12084a1a2011600061004fc800f800c200ba00a200ce00c2009e00a2009e0062007a0062006e0062005e0032003e0026003e00c080b8808280b88042807880488063806080538022803c80248039802280398028803380288027801880178040c0784040c04d4022403c4020c03c402240394020c039402840354020c0354020c02d402840334020c033401840174010c0174008c00f40c020b82048207820422078206020456022203c2028203a202220392020a03920222038a022203860282025602220256028202360182013a01820156012201560182013600c200ea00a200ea008a00ea008600ea00a200d6008a00d608210b8108030b810421078104030781022103c1020303c1028103a1020303a10221039102030391024103890221038902030389022103850203038502810255022102550203025502810235020302350
def P16 := uw_ 256 32 0x403460248810c8304820562014241094309023102488301802050299480460a4100610ca00a200da44c070401424105422903050c020986020242c4428883108401460c40216030a402460c4e0409440c0209460202434441484105408210c1528902310083408c41844120c320825081844130440304b1040244b04181412444024505418241504181415041814120c20c825080146011a40245114402449140a300990422070601a04105440246604182412140a90095040244a142204282c2428290820142c240431040b20a02c60201420cca0109890082408b40605040b22042c0c2014224c421070501814102c1024128c121014b03004321448c070404024484c4014424c14901310202426446090541028502610402440cc08060c92209831080446050a0a84085408220cc24c40704008210847c020b1204024621418101650181416041a10115008240a2c20142c0c0425040b08140c4c08110a2540146824421070301824104cc240b040a2409840e04098404024609410301650c010a830205831084890621018841054c020b0604024605440244854402462840a14084cc840b04004c805182610311020c832086410511022203620048a0452008500d3048a0512009900c30225020b4030519028103190222828482204284c042a04520429041360805c8080c0e84008050a852804244c08840ca40628045808a80c4810b011502830215040c06c40229031102204302c2414280c28183088601058308220992008380988622041600a0409a42804248c0614048c0601043520242234082409a422882c082024228c2038290824282188028a031224183088289034102c103110202828c816101150601054302a1024900205028b0601048b2a2030a02204288c0221028b02210295020d02432610305000a500c30205022b060104a5008500cb0821081b2098260820d023104c1070101a2011a04610611048104690481062900821088b188810584c1061108820a460482054600161010b803088d08880b180184816081801101b301821881c2014a054106110482068a00a900c500a01085308050a2900a900930805088b188814488880958048806580608055802880358022803580a020c2a08820c2a0c020a2a08820a2a0a02092a0882092a0c0208aa0a0208aa0c02086a0882086a0602062a0502062a0422062a040a062a0482052a060204aa048204aa0482046a0602045a04820626060205260482060e0482050e0602048e028203320222032a0282026a028203260282030e0302024e0282024e00a200da0601042b0481042b0421042b0301022b0281022b0221022b0203022b0181012b00a100ab008300ab0600442a4480442a4280422a4201422a40a040aa408240aa408140aa406040594042405940604058c0424058c
def P17 := uw_ 256 32 0x44c0704044a05062022289224c0324008220b062818224820982a0864204160220224320a020c8a22022892060304310223020d262030a0280224922038244818021232322021608030e410060104a308a20846212430440602048e08120c264018642842104c302424214410521a022184300c1424110c28022286280230268a00d60008440b14a010e030202222922818228820222c1202210293048a044624243044020302350a0208360a010833422061a0201830c822182488060204360222029610c415040282024e10381508401860c808210c91203825082824300c02070249403068500684051440304d1014301310c020a4a040307410141812482604210c18481308181813081818124808030a192620306022243044222421441802148a08220a8a121814881802149244c06140143012505240614046406140c600b2008a00b60008210899180214861230115010221492a080cc80080308c98880d48028302510a080d48020302d104a405140202222461244140ce0808c80e080928040304c500291020d2a10251020c43104602064a020c4220c20c4240ce080868008220d06180214a210301690544061409a00c60008840a4c2244300c40306250264031402284210c080708c120303250aa0096004a4061401284141408220c4a4830541008a80c18600448a460045484222420549240e0408820aa2080308a500805082728043054a240d040a240944052404c409240c84060044254c240984020942c0460c0584020942844220428540886084a220428a4221428440c24085428903050a020e220180210ca1224104c8640e0401284104c20062232a200e600101414c41450131008c80c18188814182006288a00a5009308920a0a180410d4180114258820d420302420948820946030242114242420548880f08030242054283020d0602058602a04205418441114a020d12020242914182410c4609052102022209a2024324408580d088c40e040288420542024284c2024288c109815082024309410581508105816086840464008460a0a70404640b040c4402814250408340b040834090c0826090a1888130808860a0a0023003710c816082022310a2030331068805180281423041904120c10c2120a202228c21814108c0894090c0821090708940a442508301810b01450080708310454050c200620ca18011027201428c4a840d040624058408a40d04020242c8428503210684054402024289420242a4408260d022814260418881508201430c4202430c408340a0c10c813088820e120282420542024305408260a0a8820e060a020c4a04830425048306410c240a440080608aa22883018e200d20008050839480464841224105448044254009100c78030d0900415050920582908608074808a40b040a240b040
def P18 := uw_ 256 32 0xc820a4204804621444906110ca00a600480460342c0830480a140c0c40146424181414848810c430442061a028242114248421142430219028103250289026102804243422203460008b00d16004503442044c842c20312008060c2a42107410141411842430309018041434220420ac222821480c2809480a04094c10381148241421840a140c8428142484221421842414228416201160004d0047180110173018248821a03060421061900c1409440c2409440492050a22043424601064902014348442104c5020a831081824124420142c840612044a0a020c4aa0109a106010589008940c4422082c2820062c2204230419220434842804348408340c4424142844222428442424284422242444181811280192014620a43044e01084900211028b048a0506c010a61008120c8a008b00c506020496241828288210a49020982908221029308210a8902818212824182908201222262012222a2124300c2424300c28a0306008980c480a020932008300cd08120a860612048608120c86142811481a0811482810263002050293021102870a140c440a1408a412241444061404a40212028e0203029524a02860642050608280e18020a4300c182414442824244408180ca80434050c2018344820122c220423040d22282c0822022c0a0431040d22022c1220182c4860105490201220c610a4180c601050b02428284808920846060204b2282824880811082d122814480207022920b0311000470059006500590a020c46042a044a8280d88064405140042504190a04095408070d0118041164142411442418218822182188322024a018181228401856082012220e18021426340822881802140e08060c260212030e18021432180212260c900950062204861884110c22022886060304250222029a20222c06229028500a020c161414110c0a84090c20222286128819081224110c2230215008840b1444c051408880e1801604110c1214110c10d01610103014d0202220d220c82a08684051401804130c2430229020d02610284825080492050628022486280224a2283030901094110c2228244808120c460a0208b20a01089322022c060207023100a300d1241822880602043a243028500c24090c0c84090c1904140c010701192022290620222a06464051402022288620d02a1001a2010e0162010e229024500812082e040704191c04110c08a4090ca600d200008700d100270039228820385a005600a020d42008140d0c682044a0303025102804228c30302290280222261024150c0416044aaa00e20000b200962012282660105290180210361054140c1034140c2012288620842a1408220a0ea020c6200047004d0192010e203822880492040e5820416008c40d049880c48008c40b04088a0a06280222321801103328182508
def P19 := uw_ 53 32 0x4204611442046094209830484204442c0c140984401461240c84082c282830482084213420842834e020982021283048211830480c14082c241428240c140924242428140606042a8220a4a08220e0a022102990220429142204249460905110103818482006222a2202242a0603041924142904241428840602051a420448342c202160c820b0201484103414141124188410341814142418141124421054905420612024a0312022043034a820d02028142124280430a44804642442046824402464148220d0a0509061102288304822183048
def P20 := uw_ 10 4 0x418963527
def PA := [P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14, P15, P16, P17, P18, P19, P20]
def a0 := (uw_ 209 13 0xeb975c3addd6ceb575a3acdd64eb17583abdd5cead7563aadd54ea97543a9dd4cea57523a8dd44ea17503a7dd3ce9d74e3a6dd34e9974c3a5dd2ce9574a3a4dd24e917483a3dd1ce8d7463a2dd14e897443a1dd0ce857423a0dd04e8174039fdcfce7d73e39edcf4e7973c39ddcece7573a39cdce4e7173839bdcdce6d73639adcd4e69734399dccce65732398dcc4e61730397dcbce5d72e396dcb4e5972c395dcace5572a394dca4e51728393dc9ce4d726392dc94e49724391dc8ce45722390dc84e4172038fdc7ce3d71e38edc74e3971c38ddc6ce3571a38cdc64e3171838bdc5ce2d71638adc54e29714389dc4ce25712388dc44e21710387dc3ce1d70e386dc34e1970c385dc2ce1570a384dc24e11708383dc1ce0d706382dc14e09704381dc0ce05702380dc04e0170037fdbfcdfd6fe37edbf4df96fc37ddbecdf56fa37cdbe5409a045012807402a03d006801406).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def v0 : List Nat := []
def t0 := 0x8684080867c0808674080866c0808664080865c0808654080864c0808644080863c0800634080062c0800624080061c0800614080060c080060408005fc08085f408085ec08085e408085dc08085d408085cc08085c408085bc08105b408285ac08105a4081059c0810594080858c0808584080857c0808574080856c0808564082055c0820554082054c0808544080853c0800534080052c0800524080851c0828514081050c081050408104fc08104f408084ec08084e408084dc08084d408084cc08084c408004bc08004b408084ac08284a4081049c0808494080848c0810484080847c0808474080846c0820464082045c0828454082844c0828444082843c0828434082842c0828424082841c0828414082840c08184040819fc040cfc02067d01033e00819ec040cf402067901003c00801dc0400ec02007501003a00801cc0400e4020471010238008300cde03066e01033680819b0040cd602066a01003480801a00400ce0200660100019940608c80204630102310081984040cc002005f01002f00801740400065c01822d8081168041006590180019600618ae020c5601062a80831500410a6020052010028808014004109e02084e010426808213004009602004a010024808012004008e0200460105228082910040886020442010320808190004187e020c3e01011e80820f004107602083a01041c80800e004006e02003601001a80800d004006602003201001880808c004085e02042e01021680810b0040c5602062a0101018a406041028018113808089804044a020224010111808208804004202002001000f808007804003a02001c01000d808006804003202001801020b808105804082a0204140102098081048040822020610010707808383804201a020e0c010705808382804041202
def w0 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u0 := uo_ 200 0x1ff5f48c0670d7d23019c35e08b8670d7222c19ff5ac8a8670d6b22a19ff58c8a0670d6322819ff568898670d5a22619fd6346e0678d8d1b819fd5806906705601a419fd4a4638678d2918e19c14a463866b52918e19fd5c48b0678d7122c19c15c48b067f56a22a19fd5888a0678d6222819c15888a067f55922619bf58069066fd3119019e14a463866fd2918e19ab4a463867857022c19bf5c08b066fd6922a19bb57c8a0669d5f228199157c8a0649de414419275dc438649cfe0e01963464350649d190d4194758042064956010819614a43c86585180d418e1654478648d290f2190f4a43c86385290f2190f39c368648d170d4191f4543506475140d418ad46407861c51901e181546407862ad2903c18ab39c09062ad1801e18596541a06164e7024186d45c07860451701e185926402861a51501e186745007860251301e1c6186b100717e18c401c617daff0717df4bfc1c5d7ceff07165f1bfc1c5b7cefe87155f0bfa1c517befe87125ecbfa1c457aefe8710debbf81bd38c0ed06f462d3ae1bd18a0e986f46243a01bd1888e786f460b38a1bd1824e206f46063861c5b75f0107155d4c041c5174f01070d5cbc041c3172b0106fb5bec041be96f70107155d4bfa1bed6fafe86f3dd309e7c4273c379f0f1ce0de7c2e728379f041c40de7c0a70c385ee56010e14b9380437cedee010df0b79804379f0084f9dbdbf81be16f2fe06f65bbbf81bcd874e706f36043861c3b73b000709dc9c001bdf6f30006f360009efb797ec37aedddfb0de5b9013cb7fc287ad55af0e14b4b6bc37b2cbdaf0dacab360836f2afd770de4ad35803692ac5600d97aad58036f2945400d6ba2b500358e8a5400d5aa275003792995290da4a434a4365e8fd290d77a2f4a435aa8ad290d59a274a435a68ad310d58a274c435a68ad290d58a274a434a2ce9200d28ae0458379e785090d5c9a342436be70d1a0dbc9cd3f835ae69cfe0d5a9a33f8348e634fe0de49e139c36926fce70d979bb39c35de6ace70d6a9a739c3502654e70d3399139c348a634e70d979bb46035a669ce70d589a339c34ca644e70d2198d39c339ab80d40ce6a72324339a8b847351609959bb45836366e5160d609a545834a663d160d569a34543386364b00d7790f26435023e4990d338f5264348a3c4990d188ef26433fa384990cf18dd2643382364990cd68d7264332e354990d328f526434863c4990d178ef26433c2374990cdf8d9264335635c990cca8d526432628b8770c839a41ac320e6386a0c3d8de00430a26380f0c288f200830a2368010c6b80303c3
set_option maxRecDepth 100000 in
theorem c0 : cs_ 200 a0 v0 t0 w0 u0 = true := by decide +kernel
def a1 := (uw_ 534 13 0x9b60610302cdcabc0b500eac817f2bf82aeac4966c61630a82d0c2805f009ad55eb455c26d2c456a855b05990416a6ca926cafdc898b1f5842e589b00b22ad1564c26b1058395600bc4d72ab9358014b0630900117ec4d56542fd48324d426982c431855605810d48f2bf43bdac3c81e77a587329c15e4d25ca807160ab0422590617287796531554c224d158f1de0aa85537ac9548aa255023c00bd72618b02e862994a61026802b83121880c38619eb060f307017000460d6522fccc187775c910d030ab527abae457e444a5f8ad448eeca37ab06103061820c086002fe0ad3059dd80b617e0be8169eaa17c65105eceea7740560165ea80ab3b99dc8ee27703b7b2842f4ca05f8153c03654e267bd4d93ef522671db82f2f510001535ea076d5a80161e9ec9e2a605e169ef4e0bb9db169c76b2a5952883e5493b505d82ea1743b4bd35e98f4b7a53d25e90f477a33d15e88f437a13d05e80f3f79f3cf5e78f3b79d3ce5e70f3779b3cd5e68f337993cc5e60f2f7973cb5e58f2b7953ca5e50f277933c95e48f237913c85e40f1f78f3c75e38f1b78d3c65e30f1778b3c55e28f137893c45e20f0f7873c35e18f0b7853c25e10f077833c15e08f037813c05e00eff77f3bf5df8efb77d3be5df0ef777b3bd5de8ef37793bc5de0eef7773bb5dd8eeb7753ba5dd0ee77733b95dc8ee37713b85dc0edf76f3b75db8edb76d3b65db0ed776b3b55da8ed37693b45da0ecf7673b35d98ecb7653b25d90ec77633b15d88ec37613b05d80ebf2a4182961ac9d02b951d66ac9c0b9ae4099a4cc2029518a8a0aa2a21824a86ebe5f7932c83c40e64dafb88ecb1d2a10158a8240458e00682e4b4d58191d481abed02a815086641720eafb083854023a14fc806beb22491209941715861da09924733041320c0e17023902a498e60675eacd098c43230285bd7d4b33238ae3ca7cebc3021d9c2dcc9a75d9d99d7443126294f4eca40c00491c082c4472379118c0660229e02a00a6c9905393100a44c329dae397d240b5c694e8a725383009308ec84c10b694dcec6762300130097e4be205029897a05129b2e30bfe46e2ff1d84a6a4bc20017f593005021817f17160a52fd97e8a68409204013c9765f92fc12e897244529994c8804be85c514c480e40625c1054bee53029781388024b729710528124b625a97da8064b4a005022803407a035016805404).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s1_0 := (ui_ 21 0x55548a8d8b873f392e23436572413d04014f536662).map (ng_ 0 u0)
def v1 := s1_0
def t1 := 0x300802000bb9d08810006380a2d3a127948f404d85685284e84a242236761171191a0c050180404080805fd8c25200e11a7b23ac442112711f1250292fa83e83a7612341b1a0606020202fe28401e85cc5e5064c42de26e82e26600e0aaf05f45ed04c5445f08942f626226a0a1c0c0500800040a0404082281e46790aaa06a05817c600605c0940740517501f00d88360004042009ff803a01b1e85e45b4ff45ac3410047f601dfc82860280404080818c7ee2ee7ea01fc0947e67e200e63c43ef1753ed3eb1693e91808141e8f9c5c414a0807040009abfbe53e3050c05008080008081407c22ce66006f4363df3dd3db02924000817317116f14313f16d600b59ec9eb8b4868400800600b006b2090f06200900dea9e98859e89e78c33a3cd14b14d3cb10d25300cc2927922ce78e2cd00600810000b1e0c8620096014006880700580ef1401bc300178277e2ca77a2a677631cdb82f80e424bb9050c0d02004003009050641631615d040058f2e057c114ae8ad9dbaf856455c59400708039c0c0d00004080b1e0c8620091c300905028a2c62c2ba3b51100776628eb815f3b1270ae8adb20ebc56455d8400da8eb4eaca5ba91552974e29e2ddd28a9828100010163c190c4012c02400d261d1d1803303a139f39d39b251cc9cb9d8e54e4cd42a229e7223ce3ce34e2c53452ce24942921000020f0a39c3938e14e0c95890e020830800008285e280c84bc9018440209c090f81e1d2106070200c584c28a3c170b164220396fe4023120fe04080701034000a1784f44ec30241414070d4431be8c88c25a6f66f225600dbb9ba8a19b98a089fb4835e7138cc8237113960150600008020407b50440c830241c0787484181784f44ed002843130201c681b79380c5b6a097cbc13936b250884dc4d44cc4c4a4380008020084bc8c480a1b49b39b281e83906b643c0b096895818c6f3405ad8c6438180a010682810101b09af80883ed74d6c44c01b59036d5cd55986a62c1c0c05068100200010045702810101a89189054572b0039112d0c8bc58151a79a6aa8e8a808601a11433634b129127770929a49a3af048cd14b82000042b110484540533ca411f34334111d33f33d3b08d88c88b8a06010100008130238471c34360f9385233b0b098024f1604000101d9c99b8032e13fd4e81e1c1101280e454cd4181000021f0a31e105333086833132f32d4c0b0cac1c3814120202000020a2d12c11ed83094491c1200fc879b8686c1f2302c2600d01201400c5389c02e0e088094b04546065264e980f1a0b438180a0306810020001004570281010118905401502d9299199098f807ac31d113006444b4322f160545655110e87254023fc04e8447cd838a67d3e144f6340405e059a18d806860e0602804080001028ba4b03b632184a248e0903170677021e62a3400d301c0c05020040002008ae050202024150c4c07b1130f0175c202fe00e01ad160545630d22268e461605e988436250c0104808080004098180471c7e761b8683e4e084858d423cf043441cc256060e407318280082160660221646100002148bfc0fad160ac443900f1808b403f6c08140e0604808080100004450bf4becb8482a0818035f25ee5ea5e65e25de5dab6291758848584c01a026d0419e083ac9605d25ce402e51052e30011bd7087b5be04d6e9987030141a0400800041030115c0a040404602f5cac1017f00b5a2db2d92c0a8acaa221d0e4a87e00700d087f9b0714cfa7c289ec59e8a45116b82060280408020005410103c9e0ee502786c42100e060480802040000445020540c1f803f61b8686c1f270a49a460584c01a0256aa2807500004032e0bfd4e825000108838de6e368b4db0d62d10f0b0d0304c08020200f80008302a120c8a0e41c0787459e59a03280e600e5038141202020000201502228960169818152512470480038e721b8686c1f2302c2600d012d400a0062878e22cb701648b8441c6f0b1b8da18361ac58e1e341a86020340402e04002c50c09020521914110866a0e0f81e1d21060d2650034e411619608b858222104010200018400a098d02bf0e1999c1a3457a576572cc05120200b0204000adcad4accac43055e382ad3f1559f19455254e16133205c2c110d02048a940c1010546060c1a2a1030c0d14f818014e810014d810114c810114b810114a8100149810114881011478101000a340c08005160600512040050e040050a0424506042450204004fe04004fa04004f604244f204244ee04244ea04004e6040c4e204004de04004da04004d604004d2040c4ce040c4ca040c4c604144c204144be04144ba04144b60414022590300257020025502002530206251020024f020024d020024b02002490200247020024502062430206241020a23f021223d020623b0206239020a237020223502022330202231020222f020622d020622b02002290200227020022502002230200221020021f020021d020021b02002190200217020021502002130200211020020f020020d020620b02062090206207020a205020a203020020102001ff02061fd02061fb020a1f902021f702021f502021f302021f102061ef02061ed02061eb02021e902001e702001e502001e302061e102061df020a1dd020a1db02001d902061d702061d502021d302021d102021cf02021cd02021cb02061c902061c7020a1c5020a1c302021c102061bf02001bd02001bb02001b902001b702001b502001b302001b102001af02001ad02001ab02001a9020e1a7020e1a5020e1a3020e1a1020e19f020e19d020619b020e199020e197020219502021930202191020218f020618d020618b0202189020218702021850202183020218102
def w1 := ml_ 200 0xffffffff7ffffffffffffffffffffffffffff20800867ca1bb
def u1 := uo_ 166 0x113a3346e8ecc7a504e414197330322f2a2dc6072274668dd1d85065c645e53778b71822131199916ef1820f4290b8f61eba4010d43980902832e660645e53778b4b4668e51dbf3322f2a2d46042274668e42832e322f29bbc5a32b00608c616a39322f2a2d442792644e8bd1ba3947636c7998f04814197330322f2dc8bc6d98f04907a213893a3b4c907a04c6087423a223ce4a2745e8dd1d8260a0cb8c8bcb8851821db113a2f0a0cb8c8c28885181ea454500644e41a1d10010061a83606d85055a1a100086a0d81b60286f180100400c3508e9bb1b473761415643a22271bc3cd39427724ad4e01913868710e2883180322b57cca998108333b0b1d0bbd0b190c598c116870e62e4261c378b10f870e62943a1c378a50e870d62d4261c358a90f070d62843a1c2f87428430e84fc62e3de1bd38b8f786f462d3de1be3868fe06fb6183f61bcf874f506f66043be1bcf810ef86f86173f61be1840fc86f7e0f3f21b7f8b4e986dfe1f3fe1b97874e706df61d39c1b97810e186df6043861ba98850006df6214001b7d878ff86ea6173f61b7d85cfd86e9e0f3f21b7b83cfc86de5f909b8c5c6bc36c7169af0da8c5a6bc36db0118d0da7c3a6a836c3099a50da7c0867c366b0219f0da7bde660369ee99900db0c02634369f0098d0db0bf863436befd9950dafc00634369b0018d0dafbf663436aaf21960da5bc86583662f21960d90bc86583696ff98d0d98bfe63435f3171820d5ec5c60835ef169820d5dc5a60835eb0e97d0d5cc3a5f4360f099780d5cc265e035eb021720d5cc085c835fef796b0d7abde5ac3572f796b0d7aba658c3572e99630d83c0258035eb009600d5cc02580360efe1600d5cbf858035ead795a0d5cb5e568360b001600d5bc00580360afd9600d63bf25c0356afc9700d5abc85a4356ae41610d78bfe58035aeff9600d5abfe580356ad21580d1cc5a52c350f0213b0d1bbde4d03497009290d1bc024a43496fe1290d1bbf84a4346ed79230d24c004a4346b001290d23bf24e4348ef21320d19bc84c8348ee412a0d19b904a8348eff9290d19bfe4a4348efd1290d19bf44a43502c691e0d01c3a410342b098ff0ce3c263fc3367098ff0d01bde3c8338ef78f20ce3ba63a83406d78e10ce3b5e3843366d78e10cd9a96330342ac311a0d01b0c468338ec311a0d01afe4603406b69150ce3ada4543363000e70d00ad84543426ad9130ce1bf23dc3386f20f00cd7bc83c03386e40e80ce1bfe39c335eff8e70cd7b4837c33aabb8d50ce1aee3543386a00ca0cd7a803283
set_option maxRecDepth 100000 in
theorem c1 : cs_ 200 a1 v1 t1 w1 u1 = true := by decide +kernel
def a2 := (uw_ 1012 13 0x33b03d4cea02021781c41e8b8b33a01c0fcc036339b3183ac57f3f299c8ce2fcf2bf1f90ce0b3f0ea8750afa49327b83ccfc6b3727b3314cde7e22492dc59887e13372e389eabeb336bf39f9a66c00412456e066b001074c3a47e02be1f7c1e4fcc078adbdf96fca27a3f25658c123ef07449e60353eeb044cd40f022119a57561d02ff13c885cfc807793c4cd04907e3999caf606f03715e8fb81cf0009f6df8c7da7e2b30cccc1ce0e6bf10fb21cc0e5805891e7d83eb9f58af2fc32781f54cca06d7e13040af0baa5b703b88b80ed5b6adb0cc87d43e99f480d80ec3e883ad7520ea220acacfa0b2a607bf05f801ca074b03803a4d158f00d1750ba7247123574c4ef33183a0cc4fbf3e792319847ce5b5922df7c66159f072439006b7de871ccc045b7de33056d4cc07ddbee8cbeb2932f3ee56341c63e6bee01ce0e60729f309140e4606bedc38ac0c32ebed8388fb50e18708cb8b287da1f2cf9406a2202da485ab6832dbecccb4b3d5d2838cf924ee5d21f208b4ba3244b02d97e7c758c801c9da1c13e330289d8c092602fa0cb27c55b387017440002bb86fd8107c432c0038aecfb22a82c608b2fb13e1995c1c45755d086f8f845520deac5d97c5512161f05f607c060399581c24cc3df9954f7cb660de3018f7acbd5b2b2f098afaf58899501c01bb2441ef01beb6406f32eca9843f59e2ced64eb262ba1eec90efae3298034ca40692b99ee80660dd06e01a1f5ab637d606e8372fab7d506e0f7265132806dc36c7b87d4993d9747b77d406d4368c055d006cc1540db7d3b2e5f4cfa53db32e03641b17d200c996efa3275ae51f444863273e84f6a4ea7d0017490a4583269ed0360c9d206be7df3cf9d0d79ecc35c01c2b92ce9f38f9b0d693a4ae2b1c7cd32d8c98ca97cc9364f64b5302f804cc241ac2b80368f627b00d59ebcf5cf983d69eb0f56f977cb3e54f54ca8325be516a0f935f82c94c944e87c90365f22f903249ea40365387c795bd73e6487c732d48ae4e7581191c03e45621f1398814b163232cd0908f8d2a700c40604e55f92c2d808455322ad88a9660058aac50906b92272300cf5056e5b0ad80856b5f5922ce596848230503618046443d3990c1ae00c06b2c4cf4cf8c7c59908c827a560090a964645421e938c9027a406a9e8c8a6b0e27106a8c80b5e65992f0c7e63e25c956c352b543d118f41a84e100f3e28f4263c5ae9570c764da2a9be25f10f8731d3e18aa8b0a29e11498000d3237be15f080d20d42e78c7256d5ceace01a26380d398dc8a21a600186948304d30d2068d6067a05ffac4961ab363cf95b1f06f8223918d9f02b100d118d59386347c0120002a63300a151d7ee44c58fbdfc1680d023b1325efc1a17bebdf0340f7b23715ad9640523cf1e748364297bd3de5ef0b5c2b5067c86ab950571381eeef7626f98c889679c3cdbdd573854f318acd419ecb12b4819cc600ce31798b88fef7406695a16b643c316833019647e5cd98b0f347990cf06743380ca658066cf3062b5ad11e0c546293141e5c8764283cb189c84e7952131e5019243a2b3936014cb9a7b9ad657fc0c87b911f48f8b0806394f5ee2f705879575732b072669041edeb227b72e340140c605797e97e8c980cd326c8324c83c9aff59426263c91e448eaf6d657933c9bc0b55c991ecaccb017b618948a0b580cc91e886242506290908467903c78660acaf6b3c71e34f18b097b53da4f161975a8908800ccae0cb1890c46f687b38654ac84335902fe5ecc1940333d9400a55a3c5113c188789223ac1889cf64311158c9aa5462a1064ca6cbf505813280a26215a9329c8725592a0b280a745342992d5cac4f635fc2ff169e4213c41880834cad7b1013c3240a806195840c0f613c3902082c4cb00210797dccac02c0179ec005359994cd6acbea2092e60f0c0c229c83057f64dd3c283003227843c186400ca18f58e9e08c2841d2a1afbcbfa544207ac15608f5f2ab32ac840f5e29891d08225603c09e00abeb005a681680c8f5d20e10c89aef5c206134882a4bd05f9dfc0c640b25d2e2881c4d402b112417c44525c2c848e0bec22310e0c3e00b202bd6d94a4be21a18780b20bd05e187417618e30818701744bb202186c0c4b8c2af02e489a77e20b9318806caa2ab9310a8a53f297102482861a2ac11e40aa4b630c82e00b643726102dd72f40329b94d486077d30c02d97f400902b9004ef840026e134031a52f2a40150c1e40720301408045f9a0310d8c2a6172fc185896e04e25a94c28025f6a0492d2811404a02d01e801402).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s2_0 := (ui_ 49 0x4a1dc54555a59b2c468183b9894757495c5027668c03413c3b90853a42914074863d48297724542a30643953653f624f43).map (ng_ 0 u0)
def s2_1 := (ui_ 66 0x223d6b253c237c2a79476e3992315f9973754f2e915d5e2f50428e3734385130825496a3290d67a43268a05c8c902b9c629b9a86977e60a19f8f8195989ea2a5269d).map (ng_ 0 u1)
def v2 := (s2_0 ++ s2_1)
def t2 := 0x1302004fce393f95f8c7ac7144870000c0801002eb0589a17015fe15409114f87df7dd7db02ed05bed47d91832cf7d74577d515904c03fa68d2442353f45f3c4051859830af9a596bc7cb4417c92237c77c57c343d7c17bf3706000b08403804122df2e3340c1802eb058ae0e082934a2d6f7a82017eec307dcbdbbdabd9bd8bd7bd685e80eb74b6c01fab4757a92cd46d7a746b7a52e17a32e2c2105c6172404b851cd1c51bc24b084171a33bd0880a3a970a39a38a3785800200c2d682340c196f85681f7837a615e7de74b746956d85af9b13979966218a36a358d03020140009002eb058ae030098018aa4324aa1a7972dd43f1a541b2db131f2a82793663c88e0200810f8015516fa01e01a1d03901c14c632232215e0c2a2fa2e880a2da2c8b8200839421f4516f1ef1a8ca37203f8b7890060a634911910a21af1e1de14615e0c40464210ede05dfc60c2b629af119c6144042c1010024651b9fa0158216b0298c6446442bc46145f45d77d45b459140a0e508061d04761ca2b8c1a2aa298584028080203000bfa1619902b0bcaa060f9dec01b910723a517bc84b36a4832040a0309808000417b0beb1543e2816c8e8b5cb54b4c405e0a1fc93083b002b161c002e702704c0b406eee00c90f9c12428c512f777521f20977362150ec7c66c77120176f76d14376b39040302000202f0601b5688a68c9973a2783ae23b48b9d9c074032a4493b2238c76544d1ed7630402050181004002b1543e280803000c369202485143e41231e5418d360cdbb0887b986ca4bafb89cc08040a0300008200a2b1543e6f08f42e42a4f2ebaeb64c3001700aa05b23a2d72d52d32210680740600c548950a3145d64aac87dd5c824dc5d55a0ea6ea214bd3dd35d2cc8000802051601006562a87c502d91d16b96a969b68645d24405e0c0901b568ba38a6a27ba28049b1896e86286e8272ee7e940dd2a29b44d4452b0a0001010060113040143000f16562a87cde10e85caa48559c500c1aa897e7a352e76102025000184912a1441ea752ab21f7392a76839b806f352d260102808060400098200a1800580516560306caa1f140bc1812225b99836ad114373122f18f00654892764472431ae5ee5a536e5688a0c0c0e28228af4aecae443a0f2b72b52b31352b112e4f90020501958aa1f0d041c5f41b43492060303800580e502020d752c67462e0d0ab405941450ff8f3b94907aa07f4a7dc9c5f5c94a445e47a403b91210c00d0ebf09bc050a140e504010001879198028192f2dc84f1dc7dc75c6dc65c5c447281020d65c55c4dc441c080800030b0870728405b342e3588c32d3f3a6d370b4fe13339970f02fc34e4e16ae18f0ac07fe2e9c2456783b828d69200b5e3d13435055698b3dc0c164f0515c04845bfd0dc03807bf507c6a621965b7db7ca20a19b7bb31bd5bcd0fd0f5bc5bbd28100c00161122f1a14c51e1430846949c89ba168fba1aa179609668a02018002c21c082f1a14c0b2787c6ed6eb103017ba5b9c7d5b944dc5420943e68760521408584281c1ca0008030484ccb15403a2c3061d0239e0684761c89f8a29679e7907032004aca19155241392111372521b8faa1aa19960a189668d580359685edc685a51e34ace0840cb244ec1000040602098745a3dd3db6e2808cfe1a171b409c1b43afc5d37080bf46df6dd069072bcfa09e7fb7712109b6cb1cebcff47cd786d64ca02b0ac03ed96d7423006d8dccd2429361378210342742517b050600163b6a8d0b88322e4291034276d317b4254233f33a12a51d92993d91502161060701000122e11874da20be98104f30b31c7820e78241451f925149b6789e9b2b669898c08ae816038064dc7dcafc3443651085b2d07ca35b25b1c4841c010420683a5920ba4edb145dd00c4e5b0db043401afc5c6228210341d41b05d276d7a2ee20a1a042c2140e09098000403099962a807458682a0c3a0233c0d0d86649f81f4801938e18488e3c12848486c4f4f4c6058001c032ba86504d044b019aed05c6ac75c755dc0e0827a3028322e4174108180095d59227620a2ee1c10580001808022d370fa4685c6b1188845602d0eae87ec01b41638135e7d028a25039421235c9058f9b5b91010b08303874a604134c2ceb53c0e73c120fc8a2928a4c01eb309dd62d5ed5a33a64104f4604574d0eab6a914319d57e43616042c21412130000c0407099962a807458682a0c3a0f0664686c02c9f80c9200732d285151c7813d6a71471813095f00095d00d0da0990ca08960008aea52c125320351b5095f8a18500018082ea682130a0383011e80d2594bc242877c0480010140803008379c6742c0b00287d4e0a109185123e6f13c86b08c1740a02d098bf8f280f2e64420d00702d1081207282c8440274fa07b4e9601028085804000394585801cbf80b142131e527109183e6f10b90a90296830a4181d1a6da65a5cde4019534a9d826749a06b48b4794810280004030205cc581427109183e6f00342e42a42640a00a2cfe1192431a940f40d00924ec83df095d1a0ed1030ba9ff8af080c0405008100027109183e6f14058181d28827a9d40b44203b45a0481cde1088032a6893b1f8b439001018084e1d0a2908014e1fc11f428b6b419501d47abed6813eb3d567f710b99f59ed9e4fbc7018080a0e50e000200400a29a7109183e6f14058180a2902c2828a2bd2bb2b920f5433b95b95a959958807a229d06907301c81cabd1055224ed003d2c601aa5401e7567302e07b608003389eb9569d8540e1c08012a05fd9bc2443080dfc4050b04050183943810000104b00a2397e9c42460f8a02c0c05148381350265051457a57657241ecda56e56a56656202c03a21af301b98a8184b9f8cd65c141ca0422a0c04040001ccd2a800510d38848c1f0b0300d20e733903a00b32957a2198d9840f72f9506ed974d8cb6cb2caecaaca680600ca8ec3021c500b289f2b278cab3040053864d64b17324b8820100c0e0102000506476455400287658180a05883401d103483940e80255e88191c86d003d4000d52ac8254ec7e7ee55a761513800101c080e5a80b0b05fd8f4244bc8068a63800080803058582ac032fe2ea7fe20c604010040009018b429c9a83300a17a71082c346a45100b4415f20d00f8ec94f83fd639006a94235fa9058448092ba7f63521fa90ca000080601138842c0c051483a6d31bb1a9fd804a0b640428397f28863329918dc622a62f1c0405018040800138848c1f14058180b090aac7ac124288690738b4824a5d105521020f5018ac6f4a9d8a4fdd89cec2a2504090000406512500143ea7108a2589588d8845814520e02c05ff110c3e072fd47ac484a61d18902f0d83cbf300e5c00cc28f57e2546542c321fb85c57499cc01845c7b4fbc0770ab099508bdb08889b07b4834000cc1a21e546c160229f45ec24101000030ba8b030142a560916300e543367660710f281605603006a8ca843f5338ae8d021501d5f69f5b0083020029c13daffb885c0e04042c07284001445a3e91606028a4005381d0c0e865e34ed0006484a7c2feafd9419d9c42a171f090820284c02040009c42460f858183e706907a03503afc8032a19b3b0c090f071402bee7ca7c6beabe63e0800a70be27c23de2e7104040e79c9700800020501010060e6dc01c815818550a87c500062cc63f0c6824920369931490e1406380004010280c08562a87c501017830b00a130b83438b107420be938836abf2c241cb0490d2bac42ced480443583e01830600013461a00708c03dc7f099af7af6bb0f7c3c08504139e717d29f060600160041ca105c420d07c403bc3141450ff9e08f38fe832bbf29f6c1488be8f48bc82f00c64bbd3bb1f0e0200950b03b95eb5e917d403b710b1fb0611c0c00040103940868461551d371fc5a205057407667ba2e6bcebca0d2f6cdf440578c482da6f65e7d02fbc2f821033402875df165039ba5e2ee9ecaed9702020040005072831b87c45816005a4270618cea3f2e0842a28304da229d151460f8a0de3d73d55d95d70072cb61c311913eeaa2974cb44fe1c27bc80c25b8d16d330005019183e2828803dd15cf08ea5c9fc098e061790002020040e3704b26ab9a73eb9604c072c0b002d21382818633a8a6c844e6b9238a2a04d50240245a286b8e00fb09ec10528a6448b8a0d203620a5ca540f6e18a89ef5c139b2d228e4200002372df8c0126dea2048b76b723dab6e4fa2f620002c21c04010201406155230d0f1403ee16801db53cd5b37a1a1d827ea605e16490784a3d33d129333d1f95d1e7af818741752e2ce4cdd6c4f24974cecbc100c1402e9c4e8c1838b01ca080601000d0d143fea81fd1795af27333f0a1e6864bcb04ef256b4f1c9756ad6a569c70180058010728403726a3e20ad7068841d93c5016f0c505143fe7823fa0ca5e4efdb05223d201c03192ef4eec84380802542c0ee569568c5b50042cedc184fd8704008ed4ec568567c186e8202058418001223371fc5a3b3016ec567403d3003f46a09fb600b8d0907dc9451a75a36085e0514a12028401808b3675eb32b2e4be10b008030b087010040009169b85c420aaacaac9b588c03fd0d027ea60593c016484a59113d28f58f58d58b00ff8ba1fb1f916900f60eb43451a3ee5c002c21c08031a14c0b278d428505d756276b122722ee7522bae9c7248074a2ca4dc7d468b087028001204018d0a60593c06069b0d42851993ab13b0012722ee7522bae9c72480b0e74a2b24dc7d48018000234020855032556e824100c080117108341d2c0a2cbcfa05142121448f9929f00525d4e8d614a1d6c39650a405833a11655815d2bfabe9ceabdabcabbaba930ab99502020001ca04063310164d4e7cdc3e22c0b002d21383065ac6751f9704a6424b0a8a0c136885456c401c328111945a01e28b44fe3de00cc012620484a57156f1ed0454fa73a6c10ada4f6840414a56b122b48f581e839ace1a394f49cdab28a885020702800060202074da310413c280f088183c4e2680ba7956356155f39955d55b39555955700e1b85640184b003266801531310b0cb1c2fc06a654e5c53cc40814120007288030341c11078ac702771cd1c11e65da013a8a09038040a13000080631278789c4d1c89ca840181a0f057362421801a60807f8a10360026cc34402aa9c09dc73448c43a826010280004040401814cd8383224d180f3949ec4c6aa600cb02c38005ce11b0a0607f8e63591d12711f5510ce46478c5c22e4d2b4385115125690f08899813028240001160207406068279b120441e006882beee0ee324ee9c98ed90b324c02050480006080303412cd890860e0781fc7064bc308e4c4858036a042e0c74d683ae3aaee1f0e010282426000100c624f0f1389a08030341e12f096c8f07900b72201c470ccef36260809014430f360330f2a805cc4c401c01379c49c048c3bb002050000c040413040143019940262100607064281c00289e95b8f3877408892723a5414f24711f1df16b14d1eb8833ee4172a78a5aa69b152c6e49acbc081412020200006080304bc4b45c4c81c110a0dc05c0b01c58014b77e5c1c78a8ad8444654034a4e40a791010282404040180010060978968b899038221401b04c0700c5859e31f9524e345443840694f640f810282400020183940f00c80309632096840181a0e0883c805472b1c09dc4a47046792e804ea3e1c0205048000604040181a017b022129624f0f1389a78136895990381e140c0a42def6420948cb30ed872c8001d192096126d4cd4401f01b7b50724744d24d34085a81010382254534b1c716925b54326154125f53f0e04040584bf508c9bf1252571bd0a020001039418c81c11078501000640142732711c5331c58aca8049ab098a6054c9646c084c0a09000181a53d241884acc83016f7b09488b221c02050484c0002018200c12f12d17131278789c4d3c9e0640d0785007cd8908601698200a180cc3caa01731310070043d379c49c06392309ebc384c02050480006021909806c802860332804c4200c0d0d890861a12511bb31278789c4d3c9e01c190a02c00a019861d8c5540006020029c080283fdc05b5d02223ee9d9500c740d8a7201b4dd4d590366a66a6270ea5ea5ac40f549e2e720a591890384c0205000080808030099b1893c3c4e269e47a12f12d171780959903832181485bdec25203c868032c0b0e00173846c281817e1985647449c47c6b4139193751708b8f1934ad0e14454495a43c2226804c0a09008000631095bd8200c0d00f3624218c81c0f00700e39e8192f0702c212137f600da8109d33831d75a3b875498384c0a09000046212b16f1297b040600c0d00b36242193c3c4e269e4647003b4de2463a4c12010281c0600160c49e1e27134f23d191e010060978968b8807256f616f129006434e81a1b120441e220afbb817fa064b811dd37f1db186b83804002c040a474181e89b43822190785010e9586aa32404b510638c96fa3ba3a23b62fce93048000a0700810060e56216735f35d4f0f1389a791e9e04da640803034a521c1907873ce4ae5c00ad2700528b49548c5b4ded484de4d5d47c33486a8e83762041ca0c2ce28080e9b4941416a4906ba36a3211c0b3222aec801b900aa3732b2b0d010280026070100c9213f28ca10050981006070441e1b1bb8a3601a115733132928a8b8dd99480334239400eca8a958e0a260ad9281b6d26ce46639a21260040a0201994100607064281c0029b6904c8ce049ee81111aea81ea62c77c67dc8c4170a591e9b06e48ec9ad44478c9008140e1300010043d248d41006070643a6d0c0e852057644c65a04e6c04cb02c38005ce11b0a0604d81e0391d12711f1ad50f11937536d1171e30065c4d64d23beb42a08a922b4844ce9b9a868928f082010280008080303822190a058d3034cb9cc33a2a2f51af00d661b31b1006426858f087ea6715d1e020e0a142458541c3f5258ef9b14146e4300814080803044323128191059d014ff1b13710f260102824002c040181a1b1210c921107803a20afbb8018c93ba6de3b63a225cd130081404080306c1c110c828e01c710661c5a489c059226010282400030d0764db4200c0d0d8901c0f0038e0c978610169211056027e800cfb4f94f734f1727a9ada798e9ad075c755dc504c0a0003804040f1a8f8464804018360e08864145838071cc8492461d3c45a4095329b59b4a778036ce6ca9da68227b3acd1c9d188e99b19b0b481428240001018106216735f35d08030341c190e79c95cb811d2724d4029119d29ced630f16935b31d0293a29ca61a2d662e26304b4661859505048000e0102039440a430351f1240c0d070642ce1e0d931200ce79c95cb83590059c619ad5c7c28240e010980006080c0f80c0d070641e140d890860068c9012d441071c192f028ec222910560000df1185008100002040a430060704432141268b02c38005ce30711b0a060498ce6cc6c4479165ce600658d3033a2a1af1651a730510d5430336084a4b1612f2605020080c1b08e89388f92388cb9045cc046ad384454a8d2245113150207000081ca0c6a3e250442800e400bc5164ca0063a4e281f2b2982b12c8a98d0202824020001839420409405764ca70078441c080303411c61604c14027962e0d1009be3866aa563819a83f38232eb62000721639a661092e0205048000e02020d47c08030341c11078503a6d0c0a40be11644c69ba5a07621a4013b61cb200031602fd42326fc4946f495ca808141200018200c0d360442523c464825803b533511ad34534f4db00736472535cd346c08101c110e3a6a8b49a59a4807140408110948f0dfa69a68a678cb9a385821a292da6693092f830909800060d02f686ec4cb4c1a099f92e803460e999298e1938498a67a6766724b666e340004041b858160c1f8542b614040a09000081ca10064a040181a0e0883c280d615b700f200a0605402ec99409c031d27142c2b27e2b0ad8a9a609649c0008060e508100db861604c4b0e18033440158c9c704cd48032e21621266180002020dc16005ea0ff7024a5deb612523295c3c1808081071930b070e31748a48501028240e020001006351f0200c0d07860524200363636e9866324aa901993156a3b1b03a1c02000101010181b8d47c1406c98900fd89800658160c1f8542b62e100a090080006080c001f62603c220e0303403d49082c201d205548c1d2ccd2098219248d7cc2121c04bf23080504804000f08838100606805a921058401980a003cbd23199a4048c484c850201823a0a4cc92a8380010106626e1605801461d47e5c1298a8cbc56d6c401bf11937a9762c100432d0ed1605020e5064925059c501002e64409d90037201546e656561202050001c04031612401c806dd601426040181c190785097260016684cc2ae4a237665200cd08e500563272f1325109661199402019943800510d209919c093dd02220fd500447a98b2fd19f72310bec5c47e47a2965f26c23b1d02000101c06100506444570032ae0128d5d0561002191908a0c7d2dc03412e80dc85000100c200a0a684f445700484ec7c300814120701000080308a88030341f2c74d47c3d07044320f0c0e8520176463696a96636e96295e632d63174825698aa5580762662200f5044654810b0f30d4a74a54a34a1412d198616724846d445527d680a0006471115c28e612782311b5021161c0a09008000608148600c0d07caff1a5351f1241c110c83c2824d0d931201c66a2115ab801c7064bc0a3b088a4415800037c52140406051c004d728c3b2089489d7c18140800010a430060b02c38005ce30711b0a06068c924055c807e40d98d880b01f98019508f8d788e8b28b18d3982886aa1819b0425258b095800101000a702c0c0032e11b0b0d192480a91919d117105981ad24749d7211f98080e9ab245115113690f8008090f03726c151057c0264c8ae8d487ea430801a0674069c1008141200010100e03040181a0f95fe34a7a4925125c3822190785007ec8434401402e098b0d18d080ab9062957006880128d5d0562b0e02018014e1947a10d00e904e0e81112a07a81133e5fa92a00cc597db108fc5c47a9265f26c23b1e04670e1244655cc5e60e0c040400039480305ee980065c33a2a2f515948f2b08801798878ad8cd82800100c580e50e10050987a1a11ca00bb4ac5e246e2b2cc39246862b00ab9988d4424884663a240e000100c083d08688030b026328342aa91691290e3325de4621e2018b0d1001da3a5769c0809610b2eb330cb8849280010394200c200c1b85490ac63f241a40a3f8a98ca870ae91302050180800041a92810060a00590714d19322f1910b0c78a8806e400480688c60e129229e3a0c040406e9070b1178c7a3e8605431a8f645a29a540056c0065c8f22968eee41806020838e0b9d88e218b1490902070000c6a3e1e9241c110c83c28080c0a41b262435519201a2335108ad5c00e38325e051d8445220ac0001be250a0203028e00c55ca30e44e44abe0b
def w2 := ml_ 200 0x20460001088000000000000008000067c00003441a80029283
def u2 := uo_ 30 0x4007fc9486008022ad8b71260041e8c0ff9ea2504a6c008ab62dc008c0cc1a53924a094cc73c96004660e492818e722af9132c17bca0040100f0cd398e7a2b5e2839d7a875590a1bcc60660140c0799840031c940acc2302be6c0944294543b308851815aa290e0de5d045448027946ee2146056ad243418e4521c1bc8ee892f61ffc0284607ef0f6223cc6c0ad103560842e56a8b60f9a54a2df5235613c618206961eb90502b0dffaa213480d0355b099ffa298c0ae6008686fa8c52bc3c876d8508a62134b8c0ac52bc5440027968a6210d88c0ac4c7068812cb968a6302b10d8ea1e799e5c600d0cb9ea15e58508c0cb95934f7a878b6ffe218e2d3ca8c01a088be2d26679643771695605022274a1169efc002a398b7099ffa6471102630a113a2f0a107a21252322f46e63556191850ffe2146065ca376141564608a85
set_option maxRecDepth 100000 in
theorem c2 : cs_ 200 a2 v2 t2 w2 u2 = true := by decide +kernel
def a3 := (uw_ 449 13 0x248028891c1d624612289104860f105883a01d224212081800a405012008fc47c23d11e08ec4740e011c88e046e23611a88d04660ec11908c44600f011788b818c0e5116815845822b115016045222811382ec44c22507108901cc22311108840b40ea110087c43c0e710e887043621a06d886443021710b08544280531098848422210107838c41c20d106082c4140ce05b082441020710308141aa20410188084022000ff87f81980b902c87f43f81fb0fd07e43f01f70fb02943ea1f40f987c81741f10f807bc3dc1ed0f607ac3d40f30f487a03ce1e606103503ca0f50f2035c3c61e206d07843c01df0ef07740b604f5bab084d1257d270926001849721facec8a4bb36102c9c900b015812c98804436226925801240500290003b81db7ed2cd49f8c1f60f1fb8fda4133442ec8b12b907ec959cb104b85d2bf6183a42d59783e892a58701c1070fd8c1c6672ce8d0e076586306d668ccd60d1a1968842f03811148e20752309a14b0c5663f5939981eb1858d9a109f6b715ba10f8d060747eb9a081b07ea7eb1315faa6812c29a0199801620a123c86867f7ea01cc9f47e927cad0c3b4b9260c9fa01f20dd2bcac241f04f059200d96b64556081915754b6e5b115e08b849460c3f4d72cccb5b9aec56e4b5f59fbf48ade00801bb05d684b9b0ec832c1ee0725ac19f89f06642722ec175efd17e81539806584000876098c0bd065332968258306c99f49ae4763f3ac181ec67c33dac4175c45920419e9992b1c5971210b04b4002b8384abeb1666403d0816bad03319e4ac00ee076adb56d841100f924c9ec022010924998e4b4230117c9bab2d241b05980856826d91f966ec1560a32d4c604490270310192b5d580160560e0172c0006880805421c10289720cd5d613dc1821d725d00808bc4b721e100d6284572132e6084ab1525f101c9b067822e93a4886b8a05e02dc9a0b632652d3d8264da33bac44ad24c4067d00c9924b6266930896b406a00d022813400a01501680f404).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s3_0 := (ui_ 17 0xa4745ba555c6c202c0204a1d3746384f43).map (ng_ 0 u0)
def s3_1 := (ui_ 16 0x6a688c93500b0645796b91908f38348e).map (ng_ 0 u1)
def s3_2 := (ui_ 7 0x407081d1c1915).map (ng_ 0 u2)
def v3 := ((s3_0 ++ s3_1) ++ s3_2)
def t3 := 0x70204006fe040c6fa040c6f6040c6f2040c6ee040c6ea040c6e604006e204006de040c6da040c6d604006d204006ce04006ca040cd602063630206361020a2d7c0828b5d020a2d6c0828c2010516b204147f80870d5c0870d540870d4c0870d4408704340800d3c0800d3408017c040c696040c692042068e042068a04206860420682041c67e041c67a04046760404672040466e040466a04046660404662040465e040465a040465604048202024301011948105193810519281051918100190810018f81001a00818c74082cb1b02043190204317020431502043130204311020430f020430d02043801020d00810c2c0811a8040861204145838105160a041558181055602041557f810555fa041557d810817c810817b810455ea04117000822af30208abc40800bbc0818bb40818bac0818ba40828ae7021c2e502102e302102e102102df020e2dd020e2db020e2d902022d702022d5020a107020a2d302042d102042cf020c2cd020c2cb020c2c9020c2c7020c2c502102c302102c1020e2bf020e2bd0202310105084810515d810515c8105956e040856a04115800822ab3020c2b1020c2af020c2ad02002ab02002a902062a702062a502102a3020e2a1020229f020229d020a29b020a299020429702042950208a3c04185260418522041851e041051a04105160410512041050e041050a0410506041050204104fe04104fa04104f604104f204104ee04104ea04104e604104e204104de04104da04104d60410cc02062690202267020426502042630208a984082097c0820974082096c081096408229b0101028800210c724211844443c019f12b9088010295494c7880151288828b8000844443c42c93da4083044624d24b6d124b610020648e00f409142c4867a03d48247e47a4764723c0042201d058dc101237235091c0510a010010c72423188cd044610d09e42c225708c44248bcfc0ade08813ad845a45645244e44a05c839119108131221f0067443a42200409e1d1bc2c1508290da0086440c404dc3004000514401e85c24ee233c9e002c0700ca885484c0da113e0a810f083cec41aec20b3e1049e82c160040ee0723881502901b99d40814401fcfc2017d03c9ff1fd7c3d81f7d074761fb15088100088783f003127e3e81e7e07e5ec3e7a0fbba0441000023f0fa9c005f90f9bc07c3e200df07bcf43da161eb130c00111dc78763a9d0e61e9720f3b88795c076100c1e31e11df1603a86001d10880746f0b07cdc6d0ee8ed838ec0ec8eb8ea888000808060702034281304874dac13274458721cf1cd1cb02e09807a8381c9650e382e9c5039386382b61bf01edc37a3763724e000200650d20160d4db8076e0a00020083412130dab3848160a000106824132503663626c680d7858481a0008010104c0da3412380d68d58d4b204834e16373380d4980008100c0303808cc0d04869450346a800eb0ca1c1b07802ca85800041a0909868467c48160900140e867466c66465d901000020d0484c32a326240b0481018144001142808c608932231e31a31631212a61c614015786806224446900500946044381b078d06a18024d53081a41682e07e203080e019919860c6040a4bf8be9905ec074bc8bb940e8081408a14400c02ea2e62e22de200256a0a2c05b45ad5c2d2ac1670652ca2c69a440b0a7857c57456d742b2bc1571552406010101140014c4061141c080441e18308095a8135a03036600a9ae17cbc5d0a89680199010b30a78a69916803a044a5ac852451c5c5814b8102816c10a51450d385217058000808060450a07050441e0c0d8014d0bc112ac282542d0033201927e66322d04f40540893b59260840808060450a0895c00da22b1509c0ba4014110786018312c15c27226eac53290059351334b251242625026231208e4514000228590aa040c050181c040511404daa0491831097804b00029a178225704b55025625200249c645853291445a007404a241493c2e1254e0918429214d1901010114280c0e2c08028220f0c0304e2b15001cc2592892291409090251311c8c450f010100c00270503023e8811d11b1708c88b930454942264813
def w3 := ml_ 200 0x28f55089ffffffffffffffffffffffffffffffffffffffffff
def u3 := uo_ 181 0x85f0a050be130a1f42b143c852287908450ea138a1d41f142683e282302850460409ffbf413ff7e427cef804f9def09f0bde13d579427aaf204f2de40a023db13d87862800f5c4f59e089ff3d513d477e27f0f3c4f39e189e63c113ca77e27e4f244ebdd409d7ba613a974c273ae484e75c809d038b1400712273ce244ff9ce89fb39513f4726279ee584f3dbe09cbb7c13cd728279ade84e55bd09e5b9213cb6f02726de04f25c809e4b7613916ec2786e284f05c409c4b7a13676c026ced784d85af09a5b4813f269227a4d4c4f41a889e833713ce69e279ccd44f31a689e633313ca6962794cc44f21a489e432f134865e267acb84cbd9509cb34f139469a2698c8c4e49a589c8349133d63c267ac684cd1928998321137665e265cc7c4c1d82097daf012fb5dc25e2bb84b55680969ad012e358825c6b004b15600970ac212e15802586b004b496189612bf12d05822580afc4b4d560958aac13235902642b184c7d62098dac012bf55824ea948495d290939a5212554a424a8944498929893125112524a22486900490d1f0928a3c123f47824788a448f1138914227121b424242a8484824fe08ff9fc11f13a423de7404780e888e81cd11de39e23bc7344784dd08df9ba11bb370237069446e0d188d21a3123636624686c448c8d789181ad122e356245c65446a8ca89161a9122c326235064c48a8d3891519111a6322245069448a0c788d218f1226346244c6344688c688b19601134262228a488448c8f088f91c10ef1ac21de350435c6a083686810690cc200401221c5a4a0638c81a2660f25132b5795172241a78002008ab621a504a6cc1e4a2749a284089e2434a568080e01156a5044ee21c50f238048871692825331c640d14604c5a8c06e860122d4607148995f2b43c5a32118132122d1a28c089c10162d4605a46988008022ad88716ca008024607fce4929a51582b44e1a266f2c004012303fe4a2d815a9c344e9
set_option maxRecDepth 100000 in
theorem c3 : cs_ 200 a3 v3 t3 w3 u3 = true := by decide +kernel
def a4 := (uw_ 209 13 0x85f42f21750b885b42d21650b085742b21550a885342921450a084f427213509884b42521250908474232115088843421210508083f41f20f507883b41d20e507083741b20d506883341920c506082f41720b505882b41520a5050827413209504882341120850404c525c207ca5c57826c152cca66293209908aa655431692d8a8253225c94e4c6253a29994c4cf462b31b9580cb081e3289980c8081d40e18bd03681a40c9954cce62730fa06102e65c2bc98e102c81540a194102681229a1804a7860740897f0c3666a40814d4aba4cd407a038a5e4b531e19b497c530406a030aa265d405a0290126182afa02100e806402a011006802400a000ffe7fe3fe9ff0c7c63f30e9308cc67fb3fd1340ff264b30192d0ff060e2fd97dcfee7f629e9fd4c4467026219ecfe85453171fccfe46873f89fc0fde24c12581781f424a0680198493403a00d026805408a00501e809405).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s4_0 := (ui_ 1 0x8f).map (ng_ 0 u1)
def v4 := s4_0
def t4 := 0x1a1020019f020019d0200050cd81801332042032e042032a04043260404322041431e040431a04143160404312041430e040030a0400306040030204002fe04002fa04142f604002f204002ee04002ea04042e604042e204042de04142da04042d604142d204142ce04042ca04142c604002c204002be04002ba04002b604202b2041c2ae04042aa04002a6041c2a2040029e040c29a040c296040c292040c28e040c28a040c286040c282040c27e040c27a040c276040c272040c26e040c26a040c266040c262040c25e040c25a040c256040c252040c24e040c24a040c2460404242040423e041423a04140211b03021190202117020211502001130200111020010f020010d020010b020010902001070200050828181081810108081013f80829f80400fa02007c01003d80801e80404f202027801053b80809d80414ea02007401003980801c80400e202027001053780801b8040cda02066c01033580819a8040cd202066801033380809980404ca02026401013180829880400c202006001002f80801780404ba020a5c01002d80839680400b202025801052b80839580400aa02045401022980811480408a2020450010227808113804089a02044c0102258081128040892020448010623808311804188a020c44010221808110804088202044001021f80820f804107a02083c01041d80820e804107202083801041b80820d804106a02083401021980810c804086202043001021780810b804185a020c2c01021580830a8041052020828010413808209804084a020424010211808108804184202082001060f808107804083a020c1c01060d8082068040832020c1801040b808105804082a0208140106098082048041022020210010107808083804041a02020c010105808082804041202
def w4 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u4 := uo_ 200 0x3ca8584786f2a1511e1bca8504786f208f0a0032a23c3654fe08f0d953f423c38b4c10890e1310e5e03878bb8870def2d62143790b48850c8335e5683690419580d561067a43558f40830d563ce20c3558419e60d563ca20c37903d1320d1f0f07a4347cf40780d1f3ce1e038b8848720e2d2121c8384c380ff0e1e1fc1c037bc370f20de40dc3c037207406d0c6c35e3843690360df0de91ba1b037a06e86c0de71ba1b037946e86c0d951ba1b036346e06c0c6b1ae60831ac689560c6a25231c31a88f8c60d8b2381a8346cc506a0d892361a836148c86a0d842321a8360c8c86a0d7d2301a835f08b86a0d7b22e1a835e88b86a0d7822e1a835c88b06a0d7022c1a835ac8a86a0d6922a1a8357c8a06a0d132bc1a8344cae86a0d5c2261a8344cad86a0d132b41a8344cac06a0e2d0c08c038b5098560e2a0aa87838742a85171af0701c5a0e0d786cc0343de1bd00d10e061a21b3ce1c340d0f3861a1e642e1bca0d10b06f2a150681bca0d10a06f20340a2d05c608384c161780c2835e56830a0d21580d560507a43558141e80d5605079c3558f28280e2d02e424384c0a8ff0de40263c03044d78e10c111be6903044f48dd0c113d03743044f38dd0de502237430406b9820c102ee3543040ab0d10c0f316470303c8d98a0c0f30a464303cc21190c0f2f845c303cbd9170c0f22656838b8050bb0e2d0142ec384c040b10c0435e24c3010d20910c043d223c3010f408f0c043ce23c37940208f0c03304224300cbb8870c032ac20c3008948790c0223e1e03004848720c011fc1c030047386d0c011ba1b03872f4450dde78a1abcf143179a285ef3450b5e58a15bcb1429796284ef2c5095e48a11bc91421792283ef24505de18a09bc114117822812efc4f4d5f89e7abf13cd57e2796afc4f255f89dab2513b1646275ec8c4ea59089d3b2113a163e273ec7c4e758f89c5b1b1389636270ec6c4f4d2889e8a5113cf4a2279a9444f2d2889e4a5113c14a2277e9444afd14895fa29132344e264289c4c7d13898da2713cf39a279a7344f2ce689e49cd12bf34a263668c4944c789e693113c9262257e42449447989138ef11cd1b6239a36c468c6b89e787b13c90f6244e0e447341288d1821110700e28b915c515a298a2d455145a8a228a9144510e1e0a21c3a143d8742
set_option maxRecDepth 100000 in
theorem c4 : cs_ 200 a4 v4 t4 w4 u4 = true := by decide +kernel
def a5 := (uw_ 207 13 0x1324aac8ea2ac23a51d08e7327a3989b44d7472a390a848e32631510c548e22a3a3851c065425d19f8ab48df29f956ccac55e46f23751b88db46d1928c048d933123611ae54632615211ac56825ba3551a88d34692344cf28d0467957119c55731923351988cb342a328ab28c932f2320c6c8c746319a118a62146218e4c4c617461a3091828c045fa2f917a63445e22eccee67d45d22e51708b745b22d51688b333999e11648b1335a2c115e8ae456a2b0d088ab45515a51528a8453a29914a67c452228d1448a1450227cc8c89e44ea27113689a44ca26112e89644aa2511266764492244ce8890447a23911a682446222d114675444a22110e886442a211106882440a2010fe87e43ea1f10f687a43ca1e10ee87643a9598d12874439991cd0687233621c50e086f43721b4c4a61e43621ad0d4869434219d0cc865432218d0c4861430500e803406a01500280b404).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s5_0 := (ui_ 3 0x908e8f).map (ng_ 0 u1)
def v5 := s5_0
def t5 := 0x33a040c336040c3320400061970306000ca81800c981030006440c2063c08200031a06003160400312040c30e040c30a040c001830300181020017f020017d020217b020217902021770202175020217302021710202000b781810b681010b581010b481010b381030085940c18042c6060c021610306010af81800ae81060ad81060185640c0055c0800554080054c08049510201253c080494d02060092960600292041028e041028a0410286041428204140613f0300a4f4080293b0200a4e408029370200a4d4080280099818052620401497810009681000958100094810300049c0c0049408300c246061024204140611f030011d020011b02001190200117020611502001130202111020210f020210d020210b02021090202107020210502021030202030808183001fc0600fc02087d01043e00821ec0410f4020a033c80c01e00404067701803b00801d40400e80206730103001c80600e202007001001de020c033700c21b40414066c01803580801a80400d202006801003380809980404ca02026401013180809880404c202026001012f808080cbc030037404006e008016c0410b402085901002c008015c0400ac02065501002a008194c0410a4020051010328008093c04049c02024d010126008092c040094020049010324008191c040c8c020845010422008290c04148402004101032000808fc04047c02023d01011e00828ec0408740204390102000e006086e02043601021a80810d00408660204031900c10c404086002042f01021700810b404085802042b01021500810a404085002042701020289806084a020424010211808108804084202042001020f808107804083a02041c01020d808106804083202041801020b808105804082a0204010a00c004c0400240206000880c004004001e02000e010306808003004041602020a010104808082004040e02
def w5 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u5 := uo_ 200 0x22d4268c038c11521e0e1d4508bc38b50e850e9e40a2d3be8103874e40516a214001c3a7fc28b5181af0e2d42669436910f22b0da44548783874d204cc22e3de1c5a660f786cb9ea43a1c6079d0d07179e64301c5a7990b86f2a154581c567950a07151e54281c267942791132110de44488403889079e40e213c883c3880f2050f9e40a1e3c8143a790277ccaa040d954287e837e4ca84c822e3a61c5a640e986c7a1d39c1c5a85ce506e42244201c4283ce4070f1c809c331a8103635122010d8d44280036350f1ff0d8d4287e837e4c685181f637c1c5a7ccde87161bc3e21c566f0f807151bc3e01bde6f02890f61bb0e213d66ec38b5181820e2e4265e038b5099780e1d2ee12d47a90e86fc9680a212c080037e4b005171af2b41c5a568d786aca1d3541ab084cd286ac1a443c1aac660f786ab21c3d01aac79d0d86ab1e74341aac7990c06ab2173cc1aac7950b06ab1e542a1aac7950a06f21560a1d2801256874e70694a244021c424a50006ff9294401a52878ff86fc9290a2d35e48c37908f84899af2b41c5a8c0848716a131fe1c543f90f070e8fe0a2d1e47bc37a878a1d0e211de80037e47785108e74001bf239c28b8d78e10e2d1c26bc3874d50e00e131be69436606e9ef0cdd4387a03374f3a1b0e1a1ba79c3374f32180cdd3cc85c37946ea160de542a37437950a0dd0de41ba1400374ca86ca8dd3fe1b2074c6e070018d1b81b1a7fc6e07168d73041c3a358be86f796b1a61bc85a46986691633a61b90348b087000d22c019a26bcad06689a42b01aac344f486ab1e81a21aac79c6886ab0d13cc1aac794688665a1d28c19928109d86fc8c927219907909906639c82541a528046386ff8c72521a527f06386948c73f4198c48cd78663121348198c7a48f86631e823e198c79c8f86631e523e198c6348f071811b3121c54464c186c11190a1e2fa46038708b97b0e1a22e5e8385c8b9790d7822e85435dc8b848b2082e61ae27fc8b068a9f32d81be0454b586f516a22a1bd05a48a86f396922a1bca5a48a86ea1142c61b9c450b1068a1613921ac0450257ce01140d5f37e450357cdf1140d5f378450344cae9b80d1336e570344cdb15c0d1336656c344cd915a0d13362568344cd815a0dac22656436a8899590d13352560344cd41580d1334e560344cd29580d56226145a8c05d8716a131621c3a2c028b8d78930e2d35e24c384c489a50da443c2443660479ef0e1c3d023c386cf388f0e1a3ce23c37990c08f0de642e23c3
set_option maxRecDepth 100000 in
theorem c5 : cs_ 200 a5 v5 t5 w5 u5 = true := by decide +kernel
def a6 := (uw_ 545 13 0x41d012acad60a41b22b90a5694477201904567249c82ab0384bc25d58c897178425b82a1004824b1e5e0ade80ce90b21080884b410948515da0a6451484c14888c4cc5a493dc9362595d0af004b0ce867395488120002ce967177eb28594b3999cac304841a6e0a2ba5597b074ae6108483a418af469a6724140d32ce334c1a5cb12c2f827b3899c304e34b1620a0c69503eb0b84aeb79826c1308be256616841d6a690508324119c02555a0337c20a104825a40c85607c230966e094b784812ef81be0de5b6117985849327b332d6e6b1434a1a4e09290182412384a84fb823ad2208c9005dec115830cde12989498568ff585ad9181e07b2068316088692821b3759b9042008040d662b1c2829081778b770811a44b3407361541051fcb5d5a181e84a210134416651fa03247e1a408e268f08003fca0849a347094162acdb66d093c0e40fe820093885cb4766cc0fd1f6481614ac191f403c47c81e485a49781f30a11f043a59e003890e4842bb96611ee8f666c335ca06024613a3d59ad03d232c0f0ae503b66ac0e99a868d5af10ccb0e07861000ee07303881bc0da06b034819c0ca063030817c0ba05b02c815c0aa052bf7814409d7f3026812c091725023811408604101f80f4076038bec80dc06a03301880bc059714cbc80ac052027012808c04201f00e806b31e01900b65632aa015009804401d990cb98034016008cc2801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff07f7bfb9fdacbb7f62fa195efeb7f53fa5fd0cba7f3bf99fcac047f23f8dfc4fe17f03f7dfbccad6573f75fb940047a140889e4645ddae7c074b555dd23ccb02023479110c9328f121390b080e40820d309968cb1703b918d6604ca24423c0b2ec25126ae5965ac16669aec48825012cb300175a03526e16559a4b512ca003c014cd1477b0918464452c981b083ec225d72ff8b2465722eacb00160132222dd51dcb0259316019a0bb95dc3f6cae854c07e91fd62c4595dbacb8b22039591304d80ebb6010afed6748ed00094009feb7600bb05176a590591b33d6b258f3461398900b0a21facec84a68b00d13881f858e2c6adb561241321796309fcbb45cf1089636b18593ac1d6200155aa113163eb0834510989fa0065a2a3b0b16b72202960c03e4fa20811f17588eb07d90f96020055b19148b144282312c0089a40420510097f84322002d3c81602021b2dc4871405).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s6_0 := (ui_ 53 0x453402ae0c0e0aa751af6566b3c61f377e2047c3393e2ba614c7b53da83ac2c5b9b8b7aaa942413f4f1d5943bf5d48b1535474a549).map (ng_ 0 u0)
def s6_1 := (ui_ 38 0x5d5e36265a357a060737505c0b512a6a0923818378396b013802448c68349190595857568e8f).map (ng_ 0 u1)
def s6_2 := (ui_ 2 0x419).map (ng_ 0 u2)
def s6_3 := (ui_ 50 0x93517f564a111d425e5972920694600d4454a11e1b3c5c58037c7a55a33705702da46e6f020b6236179f43080c832e82710e).map (ng_ 0 u3)
def s6_4 := (ui_ 39 0x2844506c753c2f3f7e6a2723262425122187510f020e4b11791d05014386807b40703047683682).map (ng_ 0 u4)
def s6_5 := (ui_ 57 0xaca9b1911f212c111249404eab1dc493b02b8a268f6e16768d251aaa71beb3723e3b6a88b4573998ae8615320ea36dbd105f35b81b20592363).map (ng_ 0 u5)
def v6 := (((((s6_0 ++ s6_1) ++ s6_2) ++ s6_3) ++ s6_4) ++ s6_5)
def t6 := 0x3b92a1118824ea080c1b17dddac3f43d43b43943743543300760e443142f42d42b42942720212a71743c4484684283e83a83683282eba0982a82682276303d0343476174816143b96d0826d580a6079f9532a7556ad536ad35c49b14eac9604994ab100880fe9b980e781471311cbad02dd4c05191d2a35806383b1b6c013ff00eff401afed79b0b282d7f64e358a401fc9485a550186689d7ee7ea083254ad71c8587e64e2594ac9b150b9a91f88738119c1f5725f520a80b2850019e900ae140aae1b235132abd602fbd2868145112d84c56271c08365f45031ab92ca2c634161280034f2047da18a77444801032e85f5834be92f973b4c2c2607ce7ca4ca8c7c62be7030176171f08368f1ef8ad9616d081e521e7020b97d140beae4b19ee8d0584a04aa1dac13680f3c2867b629a28216081eca9f20060030ca9006a4dfe0869eb932ad1062f544d5e99e8930a31e79c0f3442c424b05e58784555479278e7864419f01a0e118bc53c33014c2f04efcef4f8b40f7025f450ae4d04f4a0776772122500cacd480300b1524fc03c41db9da89c930806ecc40ec020e882d92c56211c0b2089240c2fd4b299442b5276040b0208e6d4d8b25100067a402b709a85086e2558b0632c94d6b5ed34b68401f52a03a254f2ec404502e6516a2965a566e06c00d889572d657c5645c583501e3af0c1e6375442eb4e44c0098b52ba592c112b2535ad34e49091eac475670230b8885a0d4078e44608bd2ba5922e45a980809d482a92b1c4ea180ecd8881af5dae2558b06326b4da96d0802e54408f2100ad8a79d38132c27163b703600e17440ac572b54502f800c8b9d28aeba33a139f39d1592c15e6d5c8b9b15510739906712ac583194e2c76e06c03cacb3ed34c8830683872203b8d00ed0e5ce54e4c55c65c88aa994a6ea82a6520729629265299aa0a99481cda9511b11027504100a7900bc088e2558d34a6884b904852c524118b1652a871e521b200979d47ab658a8068754eaa51a1b566d97362de5c69c5976a01103c0a39f0e471270e52a235c28c8e0ce04865d82750b817a2d926e05cbea41140067a5c280515b64302dfcd457adf4514d0b05b088ac4986813572681f201af9032038104b8103cbe8a15c9a1e8c548287cad99e1430652826f610031f0401c1333795a0c016ae4d0e05e88f5bb87caf9122500ca401801861ba9b98bad9191e827e92187025f450ae49e94001b71020584ecdbc2a5329117ecb09c8404028fc56b4814a48660ac7e821c0bd16c93734562ad24dab4d5ecd8a7564a425b6976a0110061e04d44400adac85450806db410165b4808602aaeca02304e971b3878a42e900184cd609a2056ca105b4d48567e54ca9d54aab4da9b14eac95bca114027f4dc92f20525a03db190680eb1b6105288c75b8b5f27105ad7401961b0a0938271ad8899b6b593572b6b88ab552714a990280eaa536a9d5ad76a61beb532753fab7b0554ade54ca3d5b2c55a2ba08487288d44502a23d4a6b4f34d006a54c849cd2cd242644a9253473453431312c3a5609189088e898900d04214c9f954ade49790292d4314eac6bb530c94dca753fa6c5009b554203aa6cfc1467a6eac75b8a7105bec00cb0c44e0b46766da46cce4aba963acdc9c6104559a999938464646624a2952432f12932d32b09125665264e2c7e54eb19422b6bb530c94dca753faafb055328f56cb157414928a03a95ac11f0068804a6d4ca9d56d82a753fac94dcaaebb530c651eb15741f9422d929201d714a816942ac948d190938030a31d22a0b5382192991910d864211a4941cfca9d6328462a514faa9947ae85b2a5aed4c1b552ac7cc755c3a560919c89424223e23a236282c6cc64884031731511905189931a950a5b42013b3d51a14222512119e93ca9062207cbe83d1819502d878f880e4f4a01c522da4e09ed22e0fac34454c000d3cb0b3093073052a6cad849c91330305692d149287081828366a4b68414691128905cf4a4044a6950acf4280997d183010014aa794879aeaff01e05afd00699580a616b2084429e14f21943e83521a21621226abecbe554d4302f34c00d3c8815ee5ea06a0e579bf8bc441cbbca047b11613dc03210eeb1181502e2ed07d0f3d45bad543a9d90e29953ec8078c041c99d0dabac1a5749738c0b9470eaad962a3e5718828988653e2f925a065a89d15c25fa0d532855a61439a725a6a4e9d5175dab65a4b1568a4a4929090c240c8c7005d0e3410405963260a02df171b03c0aa404819e8516e828b3909a124228411c33533a7156d96c8ccb01662b6532d21132f2bc52a83d5ae382b541c902d37f01c8355a2fc2cf27908d84a93529a4b684018019bda4265062487887c23a3f56697aa5d233f40c4c0b1a92da10061911a0e0c6aed05cda9b14eac95b818f82cb0260180e5862ac450b5a05164996805021f36adc182c73290e510a0b14035072a2d91a425929b936adc4ea6c50f63201a0614222c748a95016fb228b0cb4052591ead9f415088ac105002f8108afcaf53421aaec8800e80ae48020b382c04822b72b536082861c19935ac8538cf0b8ab331df2140281c3dd8ca3d5b2c55b05421209482f8110849c4d10074d496d08030c88d070634cca6d482694075622c315042c4586b0155e4ca5e578b0900c384040e811749f48295576f720b03270022dd5d3b401a159f072ed2fa3032aab4aac904d0b052da10061911a18d4d20df00f85007f781c4cac0530afd1fa038068f47cbf17c86154a600454e127414a4100cca97d146e188c004c0b1600e30ce80502acc5ead40132849a786813060104808667612ecb004b2090a942ccee2151a08025268060140ab31a8d094130f03d508084853e12753a0ccc029d5f05a9b29973390a5ca54a4ca44c851e9228d28b0091c90408f10068f52a2e93a2d902612302c1a6657897d181952da10061911a18de01f0a1bc0e18909d88c000f7011972f2904c2a55da0b00351202287022300d9754b27450ac84421908246b179b0ca2832e0e17d1824130abb5748055c209861408074fece470033c6b178b953eb18b84f64f24ee35984ea4a3a40895520805303202f25f4609cda04e24a27801f5001a6f690926d26b269267265054c64c24be4ba8e055c2915874a3a043f3892638b8cc65178934f096c4c225e52c848088c2452ea744aec8255452218c862f2104824b771094d78c22511c30104492245c2458024f2d004df0904d20a3d5b2fc49abc005160010401058d54960435524810d548e0435522810d54860400482040047e040047a04004760400472040046e040046a04004660400462040045e040045a04004560400452040044e040044a04004460400442040043e040043a04004360400432043550b810ed42a043b509810d94220436507810d941a043c505810010481001038100102810ed4060436500810d93fe04364fe81000fd810d93f204001d2080039410007082000dd04354fb81000fa81000f981000f881000f781000f681000f581000f481000f3810d53ca04003c604003c204354ef81000ee81000ed81000ec81000eb81000ea81000e981000e881000e781000e681000e5810d539204354e3810d538a04354e1810d5382040037e040037a040037604364dc81000db81000da81000d981000d881000d781000d681000d5810d535204354d381000d281000d181000d081000cf81000ce81000cd81000cc81000cb810d532a04003260400322040031e040031a04003160400312040030e040030a040030604354c081000bf81000be81000bd81000bc81000bb810d52ea04354b9810d52e204354b7810d52da04354b58116916702
def w6 := ml_ 200 0xfdfffcfffffffffffffefffffffffc1020010b20030008500d
def u6 := uo_ 129 0x24424a0f21b00ee5720895e9c335663a303d6745b7950f60f8f3456aece198e710de630b00100455b168910a2d02231c959eb18023c98683b95dbce30027910d1690f51ac998c8206a9c37a8b4deb8f34ac8ad0008022ad88648b4f0a302d0568898c00802252580632102d2890ad1e52960420890ad1a522634438b49496018c840b49aa4486bca8871692818e8c2f7de44494002876638d13a757cf2e240ad6970e168ad534ee57cd291fac1214d24178f143e58011186f8e244021c44800fb47109f0c001c4279f00070e1e836f1c386caf4070d9e73711c366caf386f321936f1bcc6cb0c86f29b8c2c1bca6df0b06f22123711bc8848d9470d1e736d1c3479cda470d1b1bce1c3479cd4470d1e73371bcc860db46d8de64301bca854db46f2a153631bc8844db46f21b1c221b2a6db01070d1b1b961b94860db46d8df637c1b637d0de86de1b6be21b6185cfd86d85e642e1b4f7990b86f21b0c201b6185ce506d85f337a1b617b0dd86d7e0f3c81b5f7acdd86d55e409a5bc813317902642f204ca9ff34b1aac7a0c4c6ab184bd01aac7a0bdc6ab186bce1aac60ef386ab1e72f51aac79cae46ab1e63051ab55a0ff86ab1e52f11aac794ad46ab177b2a1bca4668f866e9e822119ba7a085c66e90abce19ba79c6cc684de61ba19ba7986c46f28dd1ff1bca3866e86f28d79ba1b2a3747f46699681fd19a65a070467f4c826219c13209886ab0d11bf1aac3446ac6630d5a3e198c3768f06f38bc91e1bce22e4786f387491e19777984786f289391e1bca2264786f287291e1b2a2c24786584ef0dc1aac20c43c6ab0830e1190f47c3c068f8708f019ba21e36066e8708d81bca0d01c46ab0280591aac0a00ac6ab0280111a3e0740ac6088369ba18220b26e86088089ba18080b247860201591e1c557c30107185e936d1c5b7a0d9c6f41b0c551c4379cd5c6d3617bce1aad65eb406d25312431a625de8bc66ed979de19ab5de77871411335e5684
set_option maxRecDepth 100000 in
theorem c6 : cs_ 200 a6 v6 t6 w6 u6 = true := by decide +kernel
def a7 := (uw_ 751 13 0x16dd2b644120d9170878b6d29b2cb582cc4658aac2ca02022145124e12b094584aea0d7c48e144c24ccccb98042a5692b2288288a561a245105e8c248108b18848943c032957848344488411b688046a11ecd68470465a1f08d35e9af21189564aab1157a108b2b90a1e114c066871aeda1a118324c2261100431432550d75087232c21a10a6b95a380a8d71084142a54d2a4d0c841b42d99e57784142056989515e78a10c7b08008b845807600e4a841fd29e6b7685253a0fcd0983e96d85064132da845529a48b83e41ed29800d4a592412940e46840a0929307a5b38a0570c9486838a0128f0795c296d128c50e225b3496a2bce83c2ddcb34c0c13f820d8881142752ca4cb40325e6b418b3907735b34140844a6621b10928a27e089844a0ed07508189f44f85b383a16c810507307b3339992bed088b07565e56783934104f694435aa50da06d02020afe0a94d014a125048d494027cb104adcb1635a00a4834b845ba95f173c49822eaea568c6b349fc1c527c55568041c0d6506f13d24f415693c24b96c60dc0402d809e52761106202f316ac93a67fb0fd87cb8383689e0d624a500d33f979610613b89da0d8ce067eae09272cca35809d5270274216aec4cb6937357c1ad26c6ae35689cd26a6ac5a030f5878cfc13930ec9f893424609c59f6bca67d1aad26706a499043d262bbb04093fd6202705c0939cd54930137a4bd25ccf983480e84dc26d34941a187408067c330d25acf75b3162407868134b00a003d0675bb16360cccf64964194cde69a832131c4d8697303418c4d626a134aed4938b72223109d9a600883124ad2550612d79658b5c5ad2d624a5632b800872ed17285ab2522d259a0cf5494143485c2682d5140d64acf42d4b3cd744b7f5e4899c9a8c3961c09981f8c3759f30060c06a9081009d790927013417c97e92649290cc8560015ba1aa09cc01f49216a17e892382f196578eb956632d4d24402f598248421acf26602d78b4eb6b61189949804545d192260bab2c82e33c586c5a65e330b96046436782da0a18b4208610644c8920285ad7186acef24d1a6123e2632389255758c3401fae4cb4a4852289071640bc1131416d23c10159f8984b48cc52d1b3b8d4ebf660a00f99be0186769a9923abb82d116848584a348e246c9b8cec229b3acb2a4f15942d6967a4865d29a94d48bff24dad8482abc52512468d46b385bf16808622605be81ad65650a085af10038cda0360045682b1766c9a89866b3559712849a2b1b67524659d201d212adf123042f26f01de0b4b2a658923574e917007a45882006759a10849f407812f800122a6a12ceac192286a006b194886a108272ac2885469f34f2da9642c212c913557eab8d21d30c96f606901ea44c93250548911a40144a061891a1222cb23222d616f44f7284a4400f6508599103584847622d2c69786418211902000e42982cac148c649f03f81c08cf05827f008486e466085167e0ae416487938d63a0044871138b3c69d27a800883e576486941c83a45859d116c80eb0f21eacd96184840031640886b1e31413ed606b045a59a7004643034a915c82e42403f16448064115872c360ac47a20f005d6244fd207ac8d62648258090309c44282b9ae7c87cb6320493a521849e24eac017f840022b124889ab7160990e169e58a21c904880440a222800cd1a40120710d880c020).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s7_0 := (ui_ 71 0x7c37028113c5b5b2a3ab421417c70aacaac164a6b0afbfae61b1b4bc5dbd3e5ca941153f27575873534e4d6665474948bb834f620d1ea7395152c2b3c60cb9b70ea54a3d16433a).map (ng_ 0 u0)
def s7_1 := (ui_ 46 0x72394b10554a1c40707c71368a4f1b6043643f5f5c736662757e9986874e6f28225e265a5d373401232125273802).map (ng_ 0 u1)
def s7_2 := (ui_ 11 0x15111c140a0c0e0d0f1a19).map (ng_ 0 u2)
def s7_3 := (ui_ 61 0x3e5493444147588b7436602e186b4a2f485c853c645d698767735684717a709d0e82907f75b109831e111a591b7e6f40430d6ea637522d244515a47ba3).map (ng_ 0 u3)
def s7_4 := (ui_ 49 0x1227255142312b2e322f852c0914763b6f7c68400046504c7f69847d7a486b49443f7b43363e6c1538752111131d0e796d).map (ng_ 0 u4)
def s7_5 := (ui_ 72 0x93c5732a101a2e3e30360f5b1e355a115e380e586c1d1f23241b1c5d756b8c9a55c6bab7b0b69dbb12163d1526141732497239404ea519ae6f2bb118203fa8989b574ab2ac703aa9).map (ng_ 0 u5)
def s7_6 := (ui_ 26 0x304292a1172772c2d4410157c63454e5d5079487e7b467f807a).map (ng_ 0 u6)
def v7 := ((((((s7_0 ++ s7_1) ++ s7_2) ++ s7_3) ++ s7_4) ++ s7_5) ++ s7_6)
def t7 := 0x1192d2bba9a1cd0a0fbb55e2bbceb514cf561a525db1d5004ed78a01dd95d73d1432705ca554be672d05223754c452a98301987f4e8dd313dba2b9e616b9a5da68cc82eeb96b92b8efe6c2e28aadc33400d729552e976aeb5e8a19382f945aee488bb10816f0a27cb0f5009081f70488c43c0c4c80391d017356df903ad7a21148ac01d006b7a3220711d4d50aeb5dc8a1ee90b10d142dd9fc992dc88e808cd51cb94aa9d6bb9143b5222ec67cb0f13d7a2864e140412b8586e2184adb98680700edaad9940c2c0159078869635b11651cd0ab94aa89edaf6508eae161261aeb57cdad1f9b56b5226a7dcc8253b67a9d59bd98b694dac94d7612b04537531941b00d208158e31b4108d985b184b824b4e19e7b0211e4ba0612b0536b3154a38f22d90ca1840b8a203b3900c491862ec4d17a407e02542eb05192d28a4a4c9c933a5e6d1978ad0acface8eba68909b365feb32b2eb2a38ab9780d99b7b024cd4bb19584a618eb2b6c9bd017610c4d1227017f63fd35eb8032c89418b0615b2c2536b6966203b3900c2ec9991aa04e0b3502600d39668c140a404c08c84248cc6984a7d2e58f772c686699b421ec7a3d84e52804f870098415838a26d16061612cc530d8b4418eb2b7d1624177b90849ca400883db426116ff58397e9284169e9c94c371e2b74bb64a9b598ced9ea106801601c7d4823e4109ed2f54615830363048c0561d6c38c2560a6d74acc4713c5b219430d85056ce44ead5285835813e900c49186268bd2022542eb051494c537a5e4a29bcd7f11b1530fd4cbce44ad142174669703ced0848e158f12bd84ac164a9b598cf5160071f5208f9afa0423647ac2d3da992b02e2df30314f301095af6c81615795772e91b31e327144869b458d9676b42c01009c78956c2560b8174ada598cf53aa389e0650c2b445350d4f781f672274269417faba8f59f4a53e12f40706d94806b157296a8b8dd48d84a85d84b90ae61235c46074c24a6a1a9ef2c107c0b9c08612fa529f042b5bc7557e9188c03b4488e9052394036526e5bad6d64070d392e18582a0692c8d2fe0bb402e56b096125350d4f79609eb016ca428a3d0063769ad312e5692c04aeb3206012259848061766294511b1cb425ace2a6ae5650c6129f4b86ad58c3352da60953572b085b09502fb63cd5f48daba2a60bb56c5cae0dd1ac25309954ad0bb564fa5286d7e056d2f46021972364f6960502e13f1eb095d6640c02447106c2560c36c9536b319db3d4ea8011882088298569762884605636ab59126c594816b429e5837516a3557d8036721b468ca1d0e32ab9a696d38732e8b8d4ad16a32557c8e0295ce97d00cb8816e657baaa87a7318f05da063915e60eb162892517d01c48695cc8c2a5ae70b5aa6b855154f2fb006ce4369a1422a6aa5b2128351064a965902b02c7d36ea9201c348d12da30c65471e90b56bab0a5b2d6a28df803a86295054fd4f40cdb92ec896526a568cb192abe47a401971a76262565394817b891b14e631e0bd40c182f3088a2c2536e20700592506500c49186268bd0babc52b4bc910c297584b31892bc4e4ada6e0ba5c19be8232e41a3d8a7c6c4ca4a4f59daf78ae139d500231220219886192a554dada458038129a8289f54f2018158e32a644a21a0ae2998191844c2710382865724e4e0a1088163095820b9510158e329612ac556b4c54bc5c72b4b40981e78c03ad0a7a958649e5006ca59ab755d6a5292abbc1a5aeb913ed768e09d5aa796db27693988707a1411bd1e7391a4a1a01b35c02eb2cd92a2d4349e50c29185a79943275887a5484f437a3ce182e151f2e31410e2a284a0563eac95d25ce5caa3aa36a32c0335503275e9d8a2e282a2aa52b4a265c6185112e11e71c58b43cb04d389926686a858b6a84a839288629a912b1e5495922cf6828349c0605d3ad035013090c62071100e2274ff4fd4fb3114acf956003ee4f705d18323700a946584931989340c7d9e8232346420a612c94216004c0a80f3d401cf338d90a5845ec6937e09a5b5c487398296e87030c940f8e2054a8a3ea6d6d20f84f1d63c9e109d09a144a01c5b25be5a190ef8589864a05c6d02a9b4134ba07a3f2434893633c403abd5ba00d6da778d6ced4690aa5cbe8b9564692cad7869d63ce7496e82ac6935a2e56d84b09c40e00b31a572fa4c58430971b214b0b31f480e056408b58d339c13718e24385b452f30e1742ac2592a6d6d2d9450cc7d2038071f4a880ac718f31d40f0a2274269e110d14038b64b4321df0b13b881c07083820a1b2b254dada4308e00ac718da6a418039e31e10061459721a8d3394134c81c162b49c6369e5b6ad70a980141c487168703be15a315a8a05938537cb5c2a600507121c5aa5a1c26e8a7852cdb129eacbb310c3254db3b4ea80028a94ed84356319618194309270a10fcd8e0f000d07b8412a52ca654ad626c82b825201701d2ec513ba522a14e88e4910ab401891a6c5d2ca684eaa6b846c412769aaea3a0a384ecd34a0ceaab4d14cf2fd99a3ae9969925966f331cb25314b1d30d305492e9dd2816525352fcbc97a744bb2cd2fd11af0972062c111662c94290c00c3707b8412a037c018432a6d161d90100724694a891117d08d5a60d3052006cd7006ed2dd2d52ccab6582350851c71d2c48ad2bc4940a994ad1112a908d5a60e7567ab3103e70c94290c09dc14807b8412a034d819552f9150800ed936ced08340034ba774a4540a8565274448c5246155b978501234d8c3174d09d52b908d956741d314519d39e39639a56656aae2b14a94a73797f3b5a01064a143ab3d5988173894a8604704002a53b60c03dc2095296532a56b0037c0187c8e05b48a0ec9689bb45a94601d7e806ca42890b14250a4f8ccc9d1cd49b1cf1011d31804689158657e74a0692c99142a865432af4972cf08d222ea4954930804226560b3dd411a199886192852180983dc2095296532a56b003432aa5f22a14da815deac513188aaa40f9c00e01bcd3133070ae80208d8ba244e2f248966a479583d01be0701b2468af95e8ec95d94ec5169a2351075c754e828e32322c5d5658e49bc98d59291258e90e90a9613d216621864a14860160f708254a5962a22aa9701b032aa5f246570210b03401801b7d312404e811b17561960b38afc57520c244fc8c0a01e80d5429ec57caf4aed204a75a6c610aa2355c8a48e98a38c2ab71758fe8fa281d11cf1451cd1cb2b52b32b15723da3c9bca32c0213f68c39c0a7c2405d4a1ab08d3320ee49eaa9b310c26d9da754008c410442c10e1bb0154490d8e0f0410c0882911dc8941383ea9cabc714a654ad60074bb1448f386522a14e49111d4ab51cd1c4454aad4c8a143006a352827eea1e14589e9ea5d386502ca580c6f165bc091e04983079a88da40107226d6d2cc4589d40b8d600d9a85148012a180524691c71e1085198860e2946b418ce1039136b695020baa32a1017147a46546314376258019c12e2a00c8c1c982a9292309081458a9c87d17c4fc01a81a32a94ca520043766eb508ba38e52211003c8b62c1838a51ad04e1951950a2ca28f4286ec006704b8a8032304a60504a48ae402122a8782180981823310c4536e2f9dc6525e55022aa61af030038c3418a289e340f0b9ad29f0f0d0115020821b248c0592851c89b598842c1134058062489a5a4b29b5450c283912c652ec1180a632f224c490d0bc88a8c68c5a238ae8036528ddf0c2ba050d6a22878680810142de86c1cde7711aa2891417621a20a90ac0789e754000846d2ab250a11f28987e9eacc4313b4f84887a3a139151ae87e0d9271013a949830b494e62660f25f61d80725dacb514e200da696dba1372d37e8e43926f04662186921e5a0b255224dada458018121b828c353458665c4601850ee8469b405806ca59adf0f0894f2dc688bd0f8a9b06840c1338de98815304d47b54e940859eb3b4ff3aa00040661193935d7c150907c4aac942847c01a5d8a23fa4122142990bce87d8821883cb417c1509075400084dacc4580181217828bb2169700c8c17324f2311074f7104f59da75400080ac1b2726bacc490947c150e87c64a146d20580e344d24e2774af3726721a6d10ad0a401b2966a7b6f8983c2a540a9729d3d09a94d831d500231220203807a656721b434c274206064c9801c8b3d6da4accd6128dda1183806ca6f864463c80342b2081026d6d2a64a5d084f483eec18713149074801c204ab105a89951b96d1d0a54c066a559291a071d147940c9428cc43010b0006200c240526de34952209b000f34341848cca53cb453065c1c3a28f280907c64a1400d2ebb194df09193ec1b05d09bbc24a03e3250a36514006348323ba1777813601434c18c74f24940543a2558807026d0d372da503e892c34ea80010584624432d36cf579a5587ec055124363809082f8a28801c034fe3c4170170f4e076e431d3683e07892285a44d1d36e8c22408c05eab9136b313418932900c48a251762696936682a36ab8016ce49d9468ba93d28728b4a3a87180c59b62f224a11329384bca054c362d4740197878110ad8092543d3aa0004161e692112f3d4b74624454490d80dc5144381c89b59881e2434a4d689a5a4988da89a89f807342891b35c0036724ed282eaa1c4f4be20c13165902b02b4d00d9c93b4a0ba979a241140f40d0f0626d66298620de1428b28f15902d20b80c5ea0db019ea539d50002118910b043aa2486c02e2cbd579b6c5e4494e0069e57881250a80e7836019a8402113b87894176033d4a33aa0004231221608354490d803c598929c5ea97440f5598f437001d30d88d7994830948d69418d10143c4a4fb319ea09ee0d5a4912550754008c488082c0fe6c00ed867d1c79a485145102080680250207f90d825e7fe7fa4a64ae4aa4c815368b13a806fed154980412f35368b13e980bd500d3f8f0fe468423f7189593f0cd5b0a40086a5c0bc740c3cd4da2c4fa4f640abd4034f2a32fd490021a91a75e1f9ac880422770f0b26d1608180bd54aacc7a1b87e23ba3488660abbf9f80230199c0a63354a1290c66836359d500231220208b64a149eacc4307c24139151f0d757aa303b8a28802c938809d4185a4a7313308501dacb514e200da696dba13729ce471059378225d68a14594861a48794da3d3cc112983ca5c4b6a614416aa97c5952e959202e754008c4883fa6d01da8d156736825a00c484dcd36e846d85b4cfa38112e8ee20764f566218e21d50023122021928512aa6d03c484dc6949ad134d182edc09984280e018d1348f4a126201c9a81b392ca674ac90058826841b5f7a11444ce2ea212ebb028b290c712d9c833e400071001c0b4ca882fb45b6384bc4b4fad6833230975d814594863881e468fa47753182ea60998f28852e25b530a2099d25f1654ba56480d7212ebb028b29880071040b2da96d1cb412d0e0f2ce4ce803262180814e3c018f9c1f5f29f19b03d30965125f0938d8786a01826208697be2da3025e8e25912d5a0cd92b9b095494c3ca87c40ac9428cc4309b45801901a480ed043c81028c4568b445ee970f6c0c30486621810017c4020790a203bb1ec9703538b0288bd71973d53354a23c24ac9867a30a8bd518f8243310c08388d04030222028bd33b127971180614100754da2c2a1f102b250a30198f44d801c0379e67af344ac4ca881598d8600817aa4d33124250f8c94289540b01cd0847962526721b434b35840c38063c98492b22048e1a3c93c727166a65c7844440074960681580664e832e32a0e2644ce4f0a02d098b20e00f68f14038c0c9834410da1a610303264c007c032231e40249590733578630e7821e053aa0004161189101f64a147226d6633b67a842c001a690e6f1df9691448e1a0650c2ef4775dd8939dc82ea01607c76e0b25a5229da848eccacb0f3532a3b04d4c209a5d02d80aa0d896440ec44946359887a62cebcac01d219d69d58033418923901e59501e078bd4c391b80b2ca1e1c961dc1850409a955928508f9989214005a5120a86a3f3a905574e74a7467422ba01b2d73e20080cb290a248c8f41026a3b161e6a551439d006c0550e04b2484e6cf544110cc0c201fc061577e1ccbe89072e7dae554351c91b9c99c88789026a5564a1423e241514041cbd686a31c7b690071a4227163b34430620169db3d4ea80278a397a2f05e2bf2068c615b0986a0fc1122ed03501703c84807a033e760c540a8e27801c31a125d4e24884e1cc85c28c81242284170646a63ae055c3c322127a28e490a3317f10f191bf9288416fa812c740c9e0830949b3c672bb984248487803492dec5dc9149c81098c42da0620b48e8c8581081d85a885048084c0f04678b0986af45dc8074067cec18a8151c1813794316ee2ea245ed086a8604048642d48222089173511cc0d46a8a4c25e8a2977282420d01404e01d019f2dd4c658a8159e17f16b4297e2dcc0948d8c10951888ca04b712bb9142117a3542524c48188292042c8350e9400abf99e16b3f104a814606420d6b09a9731b02d7c8d282886dc5089cb483aa00782fc9eaf15e8a2977282676a310407330442e281203806a4073a46a0159f2386e36f11942550c261089e057488bcdb48c262191692174d2008e61286420dac5bc2883ada4d9c565b29b1a0cb610e00ab0562ba445e9f28caa500aa9e0b38b2b40d7c58c5847fc7f48a7286f483aa00782fc9eaf157ca397728267690288d748b40ba118220048b890b50e80f588c1596162700580e8f40fac35b3590074067cec1b9024a4a2b3573553533226351010be8a8855f240002484e80f51cc0d772d3c5ecd345f4524a8b71213e5a589a395f240002484e80f588cb20891735206a35452422ee420d01434900e01d527c94d6e15b14968e68a3e494948192063020d2020e5ec8755406be4800f8d27abc57a2ee6769d50023104071138885881207b01823d928a895346a0160197954007a62131e10a9b93f52af945a88cc34813c680cf9d837089a02b430f0bb9a099f9108ba89a1f3d1772059153708987901448405087486c11049d500020b897c8d0393940fa4102893d5e2bd1452ee676920e8547c2809091301603806a49f20e5a884b999e90c9b085d3f60094142a9a2130b5f2402264125c4f1500d119d888b28344611d06ad49f3374f8a6c8c0a840b78513e508a810046083aa00782fc5f2349eaf15e8a299e3395dcbdd41280676a0577a494f981b612fd49090f0168449892921a4810b01081882907906a1d7fa054713c01e7001931885b40c512b3902d66e66a3210902966676835e8841a05020e7f25accc4fc41298106b584d57a907bb9c40abe468f15e8bb94020840ea214164123c6b0980640b3014612fd502a19040700700c0aa1d60ba420a7c2564c802d7a931018b3808f6669a0d416920132f32d32b207206521c13d64e272c94fc408c8c8144c641351ac2502a19080a1f6b33e8fa483870055f2b05d21053e12b264006bd5018b39ec965680b19008ff8b08fe8fa309a81142b940a75400f05f8ef492b213ddce2059eaf157ccf17733b48003b017b2f566801a1101a4c4968012527ec57cc7cc74c6c046322065fb309615d20d0815b1011f91827480962f05f8ef4929f565102af91a3d19caee50082039982c7f1e692100bf86424008564c5cf24ab98a8f1f45ea1023ac4601f73133112878af05f8ef492af9201f5651049f32051a3b9402483a151f0a0242bd40091d04071193866e9f14d91820
def w7 := ml_ 200 0x2a020104000802500010010d000002050184048500000a8f
def u7 := uo_ 32 0x20fa2d7ad1555abe13002008ab55f3778a860083562da5183f184c9460fa2c1c1f8c2ad516bd67da600401156a50244283c89929460580cb96943c868f516df600bff84c7fd62c377da6e21daa0f4603750261d44479c755b109e48ef4a66423043c45291de94e2abfe45258843bcc84607a91516b36042ad6ee94e309ba87902a1f32e48ef4a718608229280483c3b8c6252802cb96a2b24851821e4507a8e00910a0f0ee4a4b01ff1c0244283c3b92918e300255b109e48ee452639afab156a0891fc604541a16bae287b288508114ab58c01a1bcc544aef295108c74606f3150ddba74ae3cd200a1018e57b181690d8692e85e529bbb2e6550f0dd14012ad8850787722931d18158ab98788a83437d8126ee06421e22b79ebedea1a0f2bd5a50ea2240986a755b1091498e6c1181588227a81a22a2e30c35876f2c90f5294606c0638a0121e8ee4a4ad2301c26c088b70f5c41a2634ad2309c0143d37707daf822799180e1360545b4a10f56b18e7100895dbcc8c2a
set_option maxRecDepth 100000 in
theorem c7 : cs_ 200 a7 v7 t7 w7 u7 = true := by decide +kernel
def a8 := (uw_ 968 13 0x9b31a81fb1100371bbe21ed5b4c944385866bd07ca64621a2c25dc146a2189908858b045805b5251b569ab26ee4c7b1a4b3110a4c72f76212519088b1a18cf1088839bb4dd8c3f4c6ad09ab0d5737584d5aacd556aa4418d62cfd58b319857e41c882b54cae85b135526302681336a9174531698a2151151aa29895cc30da208988881c408264d50603804a2022be15ec4005790ff04843f8dd44165b0353d30f0fd2e81289a9cc020479ba5a9b0fc6a643ecb0259358604c494849d87d352c260c6587cb4461f02bb5c4a61977298563243dda949842c790221ecc635c43189a92b3201300b0a202ba374260d8c30f587a43cd6aa04760e2eb93044ae58d2d2c9a69816a40ae61e50f1047142c0690f06a39af8ac608d097aec0dce6e68778ae1a8cd452379179796b135ee31800524780971461a88bdb87704b61da12c87643ada0c2b703f1b961d4c3b15b04ada86d426a0af409984c33723500dc70e928baf0056a4e062fa6005690e84bfc39da7e4a1031c3989ba97e872c3921c62b38711b8a1c26e18700aca1be6e0158b4f92fb0de86ec3716c84ad5a70ac12f90db69e9ab855e97b28b25e855cc2c0951b7d2f22ad86d34f1a764ac4bc25dc5590d986c34e82526de00980516ea1282a800921aeb1b86b0aad68e2aa86ab4e61a82a915425d96cb0d34ba849d2e82a760c0a99686b7286934e09d02a522f902a1a25a109304961a01245c292818bcc5d4b994156ee08c2ce810811697269bb4d8a22bda69aadbc9e4971600973cd5f0cf35991e45486dd5e41438d46c5c26a1b718b70ce2da43357404d509192f0a70ca386617396330cb62d2d421945cd4b80488b990c9864431da68cf11518a889c447564f25bd8b2b115d5acf5a666db2d5a5b9a64d316779278b52b3167825b5616bb135130cc0830c627525b17e444f28115d4db4083862aefd2d665f150aca48c4d3036cafa8db02a014fa5aa188c582a48a797646d76668a74b38b9e5ce34bcc485804b4b4b85380c06138a6cc58968236b3a618629a348c30a182c23860172e17e2992cf0a601146d614b803cdab0be85e9aa1a5a967011124d6f041b214c2f1654b3f14b42ec8230ba5b6b118b22b9666f00f4924b2414ab4b1a56c574b30194b9441e23dad6424200461325957045004b242e5a540ef69480302405b614a16a9a504ab680c2e1a4eb4903ab159a4c496281b4948d85c95ecad1177458622c9ab56944c04b1b490526b140231b5216ec3223401c41126d361e934616cbd8218ae0e16a0332e425889db0b4859c2c822c00859e0a4984a0795ebb48da4456b0029b4808a694349940570e4aa2e38a46162c5531daff8da2b170009664952b76368315052010958342c1a42b5d4b0c2be15c28f4b0348023f0ad68f96312bec5321cb3ada1040c34e30496ce453354c2b08cc57c5821ad96a46b914742ae154007602ad5964a5c6854b4797acb8662911dc828d0d60893958a25655978a340ec5945a411f58a10a85cf804214f0a6367920a14b0a420f84109f468a22080a0d9c58d22e100c878417582915c87c42c85197149364952e21b34b8602b62794309ac10c8511b309bc5c2277ae9d2bcb1e5bdb4756f458e23e121c110ba8365af0408807c3651b24b820382e0347023d0a15971b20afa4fc8503088c6a4eb68db068022b4c34f80ec062bd52d40a3093040d00c2c2801c10728a96fca0eb220033139a34451670b078840c382c1911a13e686145808483abac2441098004bd4203b1340866c75e996f88664a868cae9a13cb455c0c275a306c603eb45c8d44606261b1563056d00d1b112babfb68b312e13840f08590f4b7a44b22011088f403061bacce13600a3619694d84484221ad8d76ed1584d16f0d8201501cb1298924ff28a2d0165abb52c5926a132c4884c1038832003590916d84869e5a0937ca26445087425c8090962caac48c38b102469140898b1f23190b88d2b3b24b90b57665125a330a4ac25bb21b904d610b9d238847576cb0258490c960e4e1593b450844c2e2c510908fe48c2222cb1646590593002d6f2bd22dd1af0850b0020596e56d058460da57090ab6921d821c2386996239008900b5723396e1a26b3003bb0b49b844d2109204d80423213906887e43a2290000b2440625380356d64012c12e2c80a4122082c0562a43401f90008d642535f808010c436).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s8_0 := (ui_ 69 0xbcb157b58347275f78595e5b2b614626455a21224abaa6be513407481a314301521fa7191db349a5c2afc558647365665354155cbb623e7442402c3d3f414f5d76c0c62002).map (ng_ 0 u0)
def s8_1 := (ui_ 52 0x7c1f7371867674783b5e13707b11033c376d7a066b283980793868095007026a647d3f1748464f7e5153605c2354818c0e5a1634).map (ng_ 0 u1)
def s8_2 := (ui_ 8 0x1110181708051219).map (ng_ 0 u2)
def s8_3 := (ui_ 67 0x2318791c70762f6d66961272534a2e39b11f52ad7793196c8d2711909fa9aa9d608c7c7548678471892a368b643a5c436b7b823b4e7d8f4f834251a46e000d2d444101).map (ng_ 0 u3)
def s8_4 := (ui_ 72 0x2c48800434332ac410246f70af4f66053a7b1938170f031c392818377e3682527409774914457265843f1e0b7344686a867850471f4c204007710201110e4376271d25792112266d).map (ng_ 0 u4)
def s8_5 := (ui_ 76 0x37580e1b5c175b5fa55d59604e884c9e9f10c008aab193b42b95c2b7b82ebdb3a0ae353885c68b9b807d7a484582c78f7c6b8c367f46c447446d518da3637b0d79868126901f9798a9ac57b0).map (ng_ 0 u5)
def s8_6 := (ui_ 52 0x1118351e32345a6b5c055d6266494e58565b0a6e60747073614a6a38143f33430f2f27283e3c263d41772e42133945507e79463b).map (ng_ 0 u6)
def s8_7 := (ui_ 15 0x1b000503110c100f01141a1e1d1c1f).map (ng_ 0 u7)
def v8 := (((((((s8_0 ++ s8_1) ++ s8_2) ++ s8_3) ++ s8_4) ++ s8_5) ++ s8_6) ++ s8_7)
def t8 := 0x4560400126bc50ea313a722d0fd5daee44300dd2914b48d6512988a444644e746820f9f1e306f1af16f12f0e8813d5ddf0a08a0f43040f06f02efe32600b081af7d611621f91e5fcc250ebb97125ecbc7bd87ea3129189d289710502076cc341ff0779036bd5acd4505ca28593c3881ba874099010a81ec2d6f2381ddeee03c0ce100326181105c5a4ccd1e042ddd4444221d772ebddcddc4604f0260843ae2486f6f76d6290d0b9513c089bb58dcb6d3b042f543aee5c4c27da46a5542ceaeb955352fa03324c23ad1811a098f02a14614b25713078529ce192022cece607657637611097423a39857ed5973e7637d1770cd34875dcaf15db640ea46cc452221180d0e04ec0b2ead77620490ebb964a3f4bfbafa07682d14411a41b05c228600366a0663cb6d7c611328d082925265412520d5c89d7bae9e05c75a6462fa5baeb6eb252bd584a1d64abc576c06bf538cd5a6a5453b6aa81e019800724875dcbc2a893026981369085aad8c01b610a3d5c34eaa9a173a981acb31297717910a9b87600f51317601d48b8217a9515353274f74d17d621e967f25e587668d84734518539c320fbb0bb83b45180810ebb95e2bb7a4ac81d48dba3948d7c88c884602e4016daece8a66aeac9c70ac40b9aee8450c035752c23835b0851e861a7414d0e85e4945cfcb44f43aee592b895e2c15768fd45a74e2fec12e6cf3810002d4500fba55e078845a46b3cf489dcece8d04743531d901cea8064073207a824e840d9d1880b1819879cb9ba18afd62a30ee6a73e68e3ea66ae66123d773a4713215cbaa92405f9882cf2f39d4e566a61cfa4828808484ddce92f83cbc325143411019248078261142a8639680366a065b6ce57c39d0d0b0892835ba3094487e10bb9d230164a287cabf67684d1223401da13020a5ce37600db0f2b4d394ae92ce4e2e14d7a301c95c8dc8484b8f1f71d71b3b5e3229e667170e0f29b28a686afd5d6127151453e92c27e4b281c4c7f5341a206827cc2ccc257cbf448ced12ef6d82468040bd0eb891fa5ec5fce6ce3853888200df80132039970f549e1a01dacda9e16a8a0678480328a0f5159784c48ce0e4c235eb4e782880e612fae060ca2020875dcaf15db641f21d48db80b7f8e060dfa346fb03d566f93930071052240a432743555e9c0b984329f5e2bb4c0875dc9fb38f3bdc0282c734e4ef73a09e80369e43a1834d1b5dea3c2f3c9bcc8bc85dbc57177781845c85409d12f15da6043adbae2848195e791988d3e21e0b591790b88bae2830b21d772e24bd9189b30a01001217769cb8d491597cabd466eb006bd5ac9c55a9a72e54b140642cc9309ba41f4d04c78237e32150ebb964abc576d903a91b361d060342052b02cee739338d5090633503371672f9117ad0783c098fd2f645a522d04408ad3d5198800ce2ad4b913350324a5f150468494b08210b451834169c080043ac9450ee5a8b895e2bb6c9041f21d48d8c92460a38180b8ac00c31b940d5f8e3caf4076c0553c38b5a276ce509acd469385178330777191bbfa0c6c3d494a8481908cf81000fc00f70b6fa808511a6dd5c5067b1c68e29e1136569c251a2ae9832784fdc5a768765c282b8260b80ec9596c1508e08c358737957280684d5c588915b6c96c684e14e25b64ec246a7af65c1b6bb38e1c4646c48c9590a154a3c5822b968683ef25969114e234d019b26c9e2293dd88247487b282cc85dddaa526d338938740d42c78504f02c0f2428d02000ba9c0dfc8a4e157870634a6b2894c4523f93066ba01ce4b51b458c1621d748c646841ed9ed9ad9616682ee806e24b7d92200a56f644e62c84be890f38208368db5b78a999aa1f3590e90ea18d06c70913764241c0860c487bb14c94881d9c87ebf81e83592b2d86a8440b8738d4f84c00c8084d5c58849468442c6869eb1d672cc4f361b608d898cd25b482c8d7b64a03c39c6a4c41a7c812cb570ebf435423435e4b396fe2c4e23ad01360074975e96eb1d5810b3612935d9adaeea1f1076b96b70b0aab5a9533978a109e2d93824946f7282cc85ddd661ac961aa11792208d3724f89b842510758949777402c48e1e37e4985e485bd28971050bab578175ab0d5b8b569be9c4bb964e04f55b5489b9814e422a610c13536701e4042a8c37b37900e019c1e044da9c6e7529d8adc4c490f210452ea31336a137769f3b1b99c8dd4382045429503b4eb4d80366ba65015fcb773753730e86ae2538d356d6d2e2f20f0d5c4d523cd3566a1a1abb96a248a62dc4b555b0a1752512e2106d234c79d2a6ded2666a674b4600bfd6dad226d6d1e2eed1a09a055b4bd018d16d126ced0e263656850a5d062e681363153601ab8c99fd9f59ecd9570a350ba8b0a34080022225311b0948d7c88c884fe5ae80f392d41376303a98d1a0077139e4c0bba11431a000c5e9631c0b981ea71203356dab19c8408a852e77173675271ce666ade7389b6a6f46103886a296df5be2425a01da2cbbb7b571ae19bc018bda4a70cda07b9ac40cd26b63a66719081155292cecca86463318428d1014b6d1b6e6165f19d21f1730e96b21ca180ea2cd02675ddbdab64d5c5cb82db0b964007725a8879cba08163226026e65b3f5a534972c83cf14fc2804002201359b0f50d9a89f2b2577287438701103a8700700c483c422686576550e1cc394d6c1ba8592b50200584a426043643287ac9566e51355006064dade96a6740f4367e2406a287af9470d3c864a34b0b49e299af3c958c9e7434d1e32690bb25b24818ccc45c982d63c1e48a9df647661c46450dd10884ac0894501209e25c40018116259010aa3084c0fb4b026e2590a151225164e4301e835969f2b896d01e829b141e00c5a99532912b105ece7330f42de362610688cb2082bc7e063741a7c78a9381278804d0989366710688cb1e8fc8a38ecb1d84e9365b5c5c4b2142a94120c160b35a12d2c91811706471c91d86ce73306c676c6ec6a232c66c6200cca8c984a9233d92dec5e4c16d2641a7c78ae256097d402685a48fc8fee2d1d962b0e712c8448b250aa51609011b022e19e9c0281c07314878644bee608086a9f73491f313b128d0e65c461a27f50a2e04002e21cb25772e0140750e5e0788458840183d262387108a8a55e32f61f61d1a87201891a16c1666119b86c7d429dee1930192820c0b08c4428d5a31b216146721c06d60b8966ac84bed09582401717a09ac563af85e6bed67eae3794b6e1701f8d49842cca585401d051829c00a73c385c83e35263390e3892fab0643436f09b12b641e3139ccc006574d14d0584d8441a5c89c41a2322d20cc1e3c24c3432240d70a56b0d1d8342c061fb1e100632462f11a29a19a0838923fc7182c5bc5b4980cb159f8b6b896427d850080067a1411070305d09c35a73c44c4c60b059ad09712c84f70a010001d70487040c70322cdc82480d9ccc10d33b500d082c7cc0ec0a2da5bc982da2d6221170312b390e3391151a1c063e0695a64e16916302c23110489e2778521cb25772446a07548006e8c02bfe27474c0758521cb256a01000287cace4383000d9683c840e0ac66e41240621a66aa1268bfa1c019bf65e129255333062fc9317dc0c2d622e54738521cb256a2e02283d0c1311c131c40f22f48adf51152f10396b9b02e5989c8cbd7cd7c57bc7540b2d1d1079081c2d0814ac8820350966acad7b5ec06110fc906f810004453b6700780ee2686b219b224980071645a87194b822091d65af24d843d405e82cca3d9bbb9012b7ac95c4b2142a9478a24a1a5f6784047dc6cbd21627ca02e0140e0af8b6e52f82cbcec85e55d0e4e21cd5192b82f03c00c48fa57699ab6d1ad0bc620a5d266b39434e0913b546961691b50088891067b390e0362b4ee88999480f713434bacd92fab0480065a403c31e6adf16707564e08017784999c871c497d58241c81c488a6cb21a1a658ad226a2a6548a8b6102b69415d00e5541d4069892ae7c3f8c610f5017a0b328017209c9f25a4b2990b19c871c497d58241c81c686a99ac16910f4305859d7742177d2800c3afe3193e5908b2854b21385a4f9a0e8434c7c119c8708fa70a35009105f8521c9ff325772d40ea9034390388061022a03973ba2c694360e8af40887244ed5c214b0ca325a577420b3022514048270c94489daa34b0b48da80430462227885000925da97929e00e1c9ff01ef9592ddb0e089764d8bae36a6464ced59c87148cf5a2a4445785008007134366c97d58241c89341c6ea80322a1001c3a80d7c3f8c6501145057a6357b2014f58ad98e93974c5746a6e8ae799055d7359416640b2a7cb66721c7125f5609072071a1b445da9561453384ac16910f07d860b09859c1000c3afe3193e5908b2854b21385a51b892eb434d0434ae58f8f874b96286f80c6730e5807fcc95dcdc90a52207508360d058c3946961684827c08001046d9da03ab54d2ea5ee8a1703c5b8e88293c83592b2d30a6e5c9a02a15dac5929261e13b714264bebd9b8612ac757056fc01cd90c3075bd1a53de61a6166123dab766ffc3a63ae28e08a34b08c2963c65636e448104ed5233d5691b497022514048177860f5510c6c14000703f0328d48ad10c807845512f45e4bcd0c3d050440ea64426b191e2e0dc2b21a00e101e5f0032a6b92c5d8010c472c255b6dd3096502e87f534903c2e37c79228322489da136da98a838a2510f343adc0d08d1e8bb52ca53ccc11c18241c1e52adb66985b114d502d7a587f5749a2821a56171f9384f4bd16b401830b292b4a0e83be96adb03a0421c080046b44322a10e115c408181a90b803c785c4073e6b52165a715f0911432564285528f15898033e26e10944131b756d297ead197d97cad0acf9dab317906b8b92ed598aa6ceacdacc848f188838ef50aa51e2d97595006dc32262589ac98c2903f61e3bd42a9478a7e420b6090fba808c2607d4d02e2c44a947b02000c083f72431765da815b226614930f1ef30d30b3091ed58f2718019a121c22a65440f54770200020019f358d0b2c58af834891b121410350564ac759090b00d01cab8f58ac8aa8ce9992ba5fe2122b6b0ebab3e4f497b97a817061655e65e220e681c22a1032a20183d51cc080077a05862c2884983ac18f882884d012606808a081982992b1db925d406bb5b02afeafa3de00cac807af6af252236bb8700cac8838ababa8f6be15cc1c67020011ad10c8a840ca713660e62181a901400cc08175c44c0ea225dcd6f4d932066188c6b86026e2ff56d4fd323104c698910a2b8815fa2aaad63d65f630abe53e4f497b97a803061655e65e220e435a559c41d594105b02000c085634ac609b584289b2c946071488827ae21469611852c78c2b81128a0240bbca74913b5691b5113c42800532a5708f82526e07dabe1a062ae8990c1604e985e8bc979a4d4f41407504c797c02dda95355b5c900d9ab6d9ca49576ae8892000679d308410519172b01742e4b05aeb092acaab8a8aaa95c8b86428a143c2e37cbc3cd7a2489daa34b0b48db3c54894f33070243ce9817d6a2b4401b356db39492d532e95d13eb9c4146ecb95ccba192587945342944a21e6875b828d2c2d2369e1e491278be0688c2963c6244ed6a2400f6400754410942b0e953c4ac734d8065a3e939760cd670a97c0d1da9792cad80654d006cd672d4b5a02039e4b5144dc2189df2e30715c2087d15801992485155245cac3f2709558e5863a1435477c2a296f96e8bad4335118b6d504784b6477c0c5ae66b4fc494505e1402002e6bbd42a09806941e53d091e2971b6101342e4cd976bfc661d51d72cb1491471d31d9d21c00e9d8ee8ed96aa9c8194dd7169a8628576a59699803a623b69b2b54c941844194bc5a406ad331d00e968ec8184464a61536481bf8b3c75c46958b8db168961fca523aa59a59e20616ef50a83604001cb006941e091e2971681015c99b2ed7f8cc3aa59a59629228e3a63272ca04170a006cd58abc1a4e9ca440ea103a23c5a083bd04c290c5389b30166401c02d250691c2c11cf040b680772650ee43a980f07459225639a064e1fa6c103bd00a38a4676a59419ec57ef85211437e03a980f074592fa1cd6c270966416939657a576a3e9bb366e2b257734741e4881d438840186028a5651b171f861905a4070a01000b1cb1544586a320da7400c34ac10425050ced4b2fc018afdec32af4aed366e2ab9033d81cf2820d38bb18522a4167aca5089746f06d3e82502c03542b751738d93325664ab52b312f5c1042ac5d455e55ab3a525d0aab761548aa81e0b5b2aa71275155132f33d18c6167a5405c1c8d633b294ba7941090509175a8b8900c16cd5923345b2d956f2065d09bf1f1a22a1e38204250a875151bb94344cd42d4244bd41cb4cb4631859e9501307270c63c01a5934e19c633ca084828465317522b517128f4d79406b59768299ca490424d54493d8dcab99454580e9409da8189c9429698f1840f04a9f46317d94a5d3ca084828467b17522b894628f6904c4f8d700ed012a51b12794ca9d497807542b738d92b33664ab52b35c1042ac5d455e9fe55ab3a5267ea7d9d0aab7615480305ad9553893a7c8b0cf74f54f34f14ef438ba9153ca76a75a748dc8aece74e54e34e10c3ca082fe30a414252118b3d2a00e0e45b3864818f26d33900c16b65b2a49d602b266904c518c6167a54073314a091ec5d712299f1ae01d54a4e2de594cc104b9654050272342996f18594a418bac95189e5040003b05c1b00c00cdf6f1a4b956faeb6bedbd6cade40cba128bd83ea50537455550938a6d88fbb85466ca6b8a0ce430c50fcaf2ce30a416521b827175c49e50400047f04b94620186598a514e3a1122628ce4c15f18520b290cc0f04cf28200021cc112dc28071c0b27256e65ec8962339b213b5b5b0b354cd40cdb12820baa7de84655c61653c0536462cf4a879410000fd28a002fa84d313f13d530478bae254ca086f4a5d0000dd4b398a420e0a68ac04edccdc28758599e46b334cd5bcdad99607d4e8a1324a54a4dd06f1859eb918fb226d28197426fc0194263827ec57dea4c528d7409c7d6f32c630b29546ee1a328f099864ea9826cbbc0a794100026e2eb251403e1bc617029acec52080600778d25cabad6cade40c94597e3eb2f4a85dc284bb061972922225d18c6167a543ca084a2809013f45d712000afc12e433a6026ce6280186598a71d08364985e794100009c1702c0cc61653c0a823167a544a2809013f5300f672de40728335753305c2c5d64a504019c747030cb74bd96a53ef405d966b632c4a74bc8f0acf2820001182603819f2461653c05364654118b3d2a251404809fa9805b396f2019419ac514ca086f52bd0852e38a95a3868012d58255b712a4e954aad6f4149999168c6280f84f185aea3f1392914a748ddc059b0470e0a104a2ea2d242a032514389f04b94db0c65ada994a946826552318594b3d7231f650a44da5b432c40ca8f3a10b2514d8bb86fd1c27a4ca5037a00fb1d493e51ae81d93a936e8499043ca080001e3dc616bb17522f202b36e0031ca600f25c01aa1c6c9992aa0dcc4d2ce6c1254a04524a6a7f40109e5040007747b175c48175c09c00a45e41b7470da928a00136a26bca035a6726edcc51651227637250e33e4c601d3ea4992f942a48930940e68f62eb8901eb81180148bc836e8e1b501f18594d10d98d8a47932a8333900d50e364aa81732c1674a48554fe802335e5027d139041ac0700e30b298bac953d8f885125b2b6ccca967323413645894a5942cd6ccc9d6c32241c634631859e950f282120a11aac5d48ae242305e3005e4d0726ac03f209b98123530935006a89332553c810a776b243921e507c5f8bae2630b3d01f269ab027186aa08482844625407201a45e4137302468450c26548526126a2003d4b269d9451ed700eb9d6a2a09069022c47f1ad589ac2773397331f51ec9a466467d1e51dc1263a9ea7302d92365422c7306010c716b05017182002e2bc616aa9052cc5d64ae25189e504000030031bdbc692e56be80ed940c84507a4cc9d49cc18262381458dae20415e46b469451c8b395918594c5d45a48519dc08ca07b236c8c89884633398c28be2317522c5d45b2a1c68602c4b8c2ca52ea3167a543ca08482844b317522b8990b548b28ae5446525e66b1e638a8003c9a0941c82105a6ad15514dac6cb1455089e89a89689288e88a8868826023c616bb1b62eb89aa46566adb4038024590aa88e2a06527941000e06e2a06a563640c3f3393b18520801de37d87a6ca4a5388487e8c630b3d2a1e504241423294b317522b51682d176820540c02b4930ec4e49aa5d060681180669c0e6c4c3933586e8f2db638a6f2555026d02105ace758d94d28a0a59435433350ee30b293ca084a30c40036018013da0782638f2820001bc6170aca6990c409806cd49280f15496894910ce30b814d64631f6c2c2f3394d285ab030ac0d61065c4230b5d8db008f2db638925346dc4556730a4044d289e991427128c2ca5a4b7dafb094de494c231a312d0b6eadc59a9296da4b50841d269a14114865c99c181f47b175a899b41f281329b4c758e307467c98c67506d06498497c4c1b47b175a8c61652039390c19b24926a344ba10245da3453ca084828482ea441541341135981e81a6ca7b605a0480080701c0c40b80a03a0b601a009ff8cc9fe9b0bfb0294ae67185aec6d803596ab175928a1299fc8c89fb8959fa819b07e624d1460203ca0804e30a41423298bad451ea397e27de00c0003c694b623e26a49434672d34918c98ebed3eb3e9081a2b3d04a4c5f39f289492ca2c8635849c66c0840ea571991568a301001718594c5d64a8b4500181946a4b632b49a23e300132e02a48418a03f0cb4568203a318c2cf4a917516be12a86801c5924a32a3264a6672004918c88909f0808a514553663d5e52799a92924b15439e504569adb90514b1964acb5008861ed6586b0e50891d635c720998d24944944a92d1440b89a934f7c9048e55c40748601201a5c92c44164547a7ba7b67a3d90050ec64c6a24a254967ae64b0e71abd5249435422474834f88761e9b1239e9b50f4462cf3c8dc8d4485e692280680650486796792012f1c905115e294b25acb5d58ca3f23d3c33c123b3bf271de802bbb3b93b7103ca08adb906b4b258738e590a1587a8858c80165a624c74039e3314666531048e98b2391e9ae27320b25642854c498e9e50456dad30e71cb1986a8448e90ec3d002cb4d9a8c7a5000d94c4131676a46e3d28d48648f88ca3c82c961eb2142a624c771e940d8794115b6b4c39c738d58cc354224748358ac3130eaca825d991988ad61c62ec4614814c1988a5
def w8 := ml_ 200 0x80001040010008000000800000004000000c010001804819
def u8 := uo_ 17 0x125355b185ea1402b2f3848a0782e21cacc10cbe212281e0b10a01597c4347e375efa2838021e4cbdec443375121e539f4c616f310e1a90013c91acaede743430021acad5e7bc8280220c6ea232b042cf28e6e8ff4428b441e470dd70d783f0a4d29c011cf0d23b9161401004100447ac6929b2f7aa65591822d0d5605065c35588ae2d45c56a5
set_option maxRecDepth 100000 in
theorem c8 : cs_ 200 a8 v8 t8 w8 u8 = true := by decide +kernel
def a9 := (uw_ 837 13 0x4b320800505ec2f517a1498bba7028c40014e02b462091461644b082251121afc5dc58fb5f4d20b714df9494242c696338258bb6d7c625adc9616b4801710fc5e61498c382558ea6c66929c018e804c01a93ec938c20179315daa69be8c3149137a5236bd9489af4d7961426f01126ce8c284163089bb037460c22e6b801d84d02664a3695460a3029ba8c035e090e9b98bfc5f81086ff5f2b4ae2fb17c8bda6e1aee2f117826ddaa2b82177a6da2f51792099064dfc9b517745e22ee12267e0bb593e6238bb45d62e8c412b70bb024c50d37e8bad813173687916c5d51728b885216925c8233103579ed7660513d0128b7f174ae198a51708b78021634b2c23f9b8d62ec5f36e0ba1aea12b5c0851e2dcb1d21ac5b568ed4323245b0df801008f2c6d3682e75ba024e2d6d748b502485cc14600b1011ae6d728b4976a2d02e58b38060df62e45dc9be9656c731719a758682e22b645993666656b88b85706be46b834858051656b7c590aff16317045888cb1614d926c62c02df8af964e2bd15d8ae16b136115b8ad1ba135eb78231c564a429ae8ac161a2ae5ca6a2800805006416f0b74b7b1566390b701040d209017305b61458aa9689a5c2da16cc55011e2d82e0a6b42889ac2e3a6ad3551534d4b5ba2a5151638c54135114f8a7107c9f2c4c68d84bcbb26e7638003893e04b23b8b5e29b14c4d3b4fe29714a2d72ebd34d14960800d8286b6c8a42f6e28f1466b6b0b0284d6c04680885ac67216ac5162891438a1450628047801480659fc14100896ec17c11d220906ca02b8724a44fcc9a2d40a035ad60403722f9bb027ed6a89f0b4e27a2d289e44ed34a4ad5d844ea273138168c4de26c6f929044d62689a4899c4ca26260416804f9347130897c4b9a7a05d6ac2f2e25a9a26b494518aa9a12459b308480302dc1ade258d685832ded8de6f82c1147d89e4b22462f8e25643e2ec1478baf12a2eb44a5aced6636b00e027ac6659310ec8a4d543582f508d29a089435418341360642f899f65002742e10122b7d20aaf30a1e431587138da845123722c3185a49d2200b3d8c8c562041755a94b8863135257466f7597175024e4f55a63539a445a45d6c49c95cd02368c498b6ed294cfb3fe24b124891b596244b7e276b1b9a72d64233b45e24312059680ce23ec486b184aa23c6e51672f0d7882cd37b302dac4d61166267a23ad3e88e1b2d76a99d6b02f1964041c88d80762342cb5ac44662305c4165137582ed2337a8b2580651d16404f222e99c2222ef8276d5f36094417345b921a35789fabb3593ad0160e5175ee96b5336b3c5ac90b0de8c3e2761bcd8c0b030251bc961e99a4cc9288d405ba63191b16149980869ba458f1165be04e98d41395f0a65c58cd1d59c31508ba42888aacc02384916ae9bc4dbe45133f81cd67f1145db2c4d682b4b214b45827050e2e68105a8f1135849bc0878b145b715ac0886c0230966c0d613120496f09424385f02f7d76e5192b09bad7b250a20c01d0b80433636929085448963400ae22440a61491a88b840c2702c14ac6bc25cc9180a3807158b10e480240009bae01676d5c28d974c954c6c024af798d64a9588812080a5c91629b3404e00c4cb313400ebc762496f9a48b360059125632b615952c496944a869d91616f311160cac916c4d14362ada085cb605e9acc8ba4b7022b174532a6d2162115c82cb0d5e2914089a9945d52d6c81645a201108c04cb23016ad11894b0421390749c842622f2ce5a26b540109151a304b1236800000640f01e93c16bec1b5e912c09d64a7257821c906d19216901cb8a51624ab11c024422201915482242124791f8b08481242970c8565c24c9925c07e4175c59b2960240e21d1018834b155b5803482842558010d810c46b).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s9_0 := (ui_ 58 0x605e9074849358472d1e27757361b5667765a664575d49c57a37af516c67357b20a7c0c22122c6563132014346531c4f555434835c62aebaa548).map (ng_ 0 u0)
def s9_1 := (ui_ 44 0x77508c8171707e8d751a4e65558586735c3c34165a15020a720618283707330919386c4a795247396b12667c).map (ng_ 0 u1)
def s9_2 := (ui_ 11 0xe140b0c0f0a1312150807).map (ng_ 0 u2)
def s9_3 := (ui_ 67 0x7962774b1685b118b36d666b6e701797678478718c349e2f072ea5864a03507a548e639b7451839da2952da6a38f60aa44a91c436f197fab7b5f1f9a680d2a72a48275).map (ng_ 0 u3)
def s9_4 := (ui_ 55 0x7b55825e89af04c68c5786888d02007f7d4c3144393549281c09290e876da94f0a245a217a48403f194227810f76798347431817843625).map (ng_ 0 u4)
def s9_5 := (ui_ 69 0xa363b41502100eb80801bd0b041b1c6936b3bf4d0f435a0c495b315e6058574a891f88644e4f6e4ca5b2c69794a4a6b9b79baca99d9987b592b0b6c7beab98c46b62ba0a5d).map (ng_ 0 u5)
def s9_6 := (ui_ 35 0x260707c7d5c221e322f3667686c5b633409694b07494e4d656f47506e5d59064a2b5f).map (ng_ 0 u6)
def s9_7 := (ui_ 11 0x9060b17070e1c0d1f0a13).map (ng_ 0 u7)
def s9_8 := (ui_ 9 0xb0d0906080510040a).map (ng_ 0 u8)
def v9 := ((((((((s9_0 ++ s9_1) ++ s9_2) ++ s9_3) ++ s9_4) ++ s9_5) ++ s9_6) ++ s9_7) ++ s9_8)
def t9 := 0x5423046490f29d4c0c55c2d500a5a4aa5528b01f06c0085cb4566a534494c87eb2650cbd3000ed1407b3b007a1d66742888af9275ca91b39d22a6e34346070af53ab46a28272c5a09c046c4352e48986808468bd64e42e552a954ead500a2c18ab8d06d0272a51c01b3f17b67f13a939f4a756aaa11839ed2b59e88bb3c88cb3b9212d4729042e5a2d14019216750310427465a9115f072c9d72a804e748a9b8d0d181c25968b114254596201b41381968898108d339998d41b82408cad712347388a082b75cde612ce485484d4f59facc9cb16766d0c192a756a805941690c55c2a118243cc34b09307f5302fa0449180bcd6cd2142b14492a4035cb254ffb3390042d4e5c2b706aa514231570a7568c7971a42c0180103b328b29c043598cc7598597d9746572d8b3a9426cb241a2120aa8460815481191170c953ab5402ca0089231212a954a2c10c032c667acae63671ac7c6530a84608c921e18ab802a484a756a805940112460fc0f5032954ca408c88b854e551692d1622ccc94ca656606d60e5133b0160001c0366273ae648a9979cab71c193d189010d2e94dec9aa6b92cca5924cacf250e4711b01ee864eb8322888b218109130c18ab801d508c102a9023222e05f2088a860c55c0078fcce4058261d9bb1e885a40e95b83543e3b11b49dc72c6e2ca66a0ee24c8b9953ab471a90a9d290b16533733511b6333a11ba40235423040aa408c88b864a9d5aa014b4887968b116664a260aeb1880366273ae648a9979cab71c11865ac5e226c5a0638ad4d595994938d9533287149c8aa11820552031570a7584b0d03c0189c85589484ce146890962320d62100ec9401821b816749d4240c3001c1a1120920f167046466425d282c844824c6459c214cca1722a84608154829d5a201821b811149d1c3645eb272a954aa756a805162d161a44c40c434e06f2078063064ac3ec3ac36402422c3241e22238a6591b0b803c2a2ca41e71b26709974a0b0c712365b9844355c28d121264241a5d2c7c82d83c8243dbacc0bea9d5aa01462ae1508c119243c985ca0a5c0c95923cc63a57a40c434635c0df5bc8066246cb0131b1ff60d29710b60b6093706aa891b81c34484822714c2b153ab5582b0dafa8f5eac7d8a36840a4e201e44c855e2c0f398aa2ae05091c0600cc2b111eb2367a4604aeb132353ab5579606eb65700a26dff0907d4eb117aa8447a815426288c94a365f804136ad161aaa552a60580db522c83102d7282957201ba2fe848334236844060c65c4bf661eba2b4c0c94a365f804284a9d622f55080dad14daaa5528b01701c14b5df20a172a71b445161a7f530bf240600c1f4044dbee4a0a572a077a298c81ba342faa20c5c2d4eb0d6a459062c55d8b454cc4901c4801df3742a030237c47edc0be04892ad54eb0d6a45962a80c01d2d3be40e2a149600ffb6113c23f6a87418b828518f062c0d4a626b2d0437c129c6d114530ac63ebd5192946cbf00829d5aab4586cc2bedef525bda5ca0a6f5956fa22c83100d78b03ce62a8aac4cc44574f58f493aad8b20c53699d47a815144a584a806e8120cd68440602d78948587ae859869019005255a428c6a756aad1552a9464a52f4a60a8667afa0440344041cd16115f480628bd00a306c02c05da8815152903000e58d79c2414201970ad8b0515f41fca78aa9969515e5147592f1a8eae906241c14748816de89792ed72979479616125f500d4552ad500a2c08231384800d84bf05c2b62c5c100be97843bff0a7aef8aaaee9ae9517e8ae850850838ccae9bb61012725b280809954a2c5a23401c531422461a3fe00dae8292ae1411142242fad4588b0d3de5f61fcf6e007bada35e897991cab5cb1e574dd910730b5d70b12d54aa553ab54028b1508c117b5f408089015f2d1622325287f527a3d38af5522a10a805b097e0b97545828afa5d37f2809431c732d3928c00e58c99947092e8a6eac331506240c70c019e31fb6f3a0307b73d73572dc4f60c2e483bd5082330072d4c2ba0eb71c64362b8a105c2e18cc8508d7d020203f9029d62321bd5421511edc12a954ab54028b0b098386295f2d1192008cc3bb7e386b7a05cb1add910e8125b90071d466975b6e60ada471256265b54d5a336cd6c56bcd51001f30128297b219eaf91107156803ae50536b4d000c6110b56b5227e542301238ab47aaa942d4e0ad3ab04cba1bf51527eb4ab4630107b3066d09538c001f52b04ca233a6cf860a7de0f66408a890c151bd86859026780404ea7586d7d0202064ad118aaa552ad500a2c86c236a260e2c6d8adea94b0bdb0481281024140076e201990a0840764da4eb84ad7552d44ea12a336b2ba0a49658403e32420a7586d7d02021688c5552a956a805164260db5003063cc6d30797afa0404037204043ea7588b095aa015eaa5088b446832462aa954a2c83c170812013281613072a11822f4af8004f407a11680a3916749b457405ae500db69c1881d73050c0ec89585a990fc9d29d5a366c2000ecc8c82e6cb8fc898959655b41cb45848f040bfc64b264e6262880c05af10fcb68ac20664c64c82008b44684e4c35a80a6c898763363cda6a0c5461d01e842a791f0d754cd593e1bd1e701804dc9a438681433a8f821606442fd083e62a03afa0002020736a205454b4d6b20c5ca52a05a6988ad9536a231711591c9f8472c6a2c8310a14d0a101d3acb092ac596cbbd7731a60ad51442272b122de1d2037082c48eac38216142b560bc301dd0067dd60d6055fd5f506bdabc8de90eabb8b8b010788a726a8b7cc46ba8b8abea01d800171ab98f2ab887badeb635d503194f896aab6ab58f196e8f0ac4adb2d90015aead25a6372582f0ef848775805a22a2cd2cf2eafa04040ced3418d64548156a2fb80038014c0059cd4ca726584945ccb65dac157421b11f00e018012d61db59c4747dd59584ac6523584fdaa5b2b95e8a6142da48a96a328abe082709050aba36abd45b47956cbfc7dc6e6ac8f98cbb5725571590ed0a2db5900ad36be800380404031a8bd61811d86b110ee384140c4282844803970ad8b1f4bc14f006544555243b63e25fa2a2651aa0544b5d2725ee0cf18a75f4080869a0c000703f0cc1f6b2015a8c708281885050891188e9c23fd02b554904faba42a4c0ec4034439a6c2441a026104e140035f63de052378a04cd53202a89ab4d061213828448c4586861fed720a80e7b6f1b8c000753d5b6a6972d4b16930d34189c2a6212102af56110d34185033a2427050d71a4af95713ea1e0809b95b2a600d0054a925e62aeadad74c99b1db1f32f10461aff50aa9d222288650151c0180e285de2b25da35d7594dbd04cdbaf164720a53ea50a1d7c8e8a547d44c27e5222ae37a6baa4d51431a8c708281885050b1161ad26be810109744680e01970ad958af000648544a04b2b5d142f71c2200e5341a709050002bd4674bcc6c5788787cc4dd50c66c541ed8202012d46384140c4288c474e1030ff5a6d7d00620b6aa09638da9ae8074fc6e54f41644e9ed53b1591f17785089a8d395372ed5355332eb130aba98851e8132801c05b1161b5f4080807da6830001c6c10111f061ac80502a855af8c2f3697a96a95a94a939139148bc80311b494965198848f4572999502f35a6830032c7f0aa8f8883a91974d2114311e1046080938a98bbd15ca665e6b4d0664020cd92040ba4a9883a8f87826d36be803b09f5ac8055d20e010100c692d45a39c27f57895145d1e2e727902e3803960a7a86d1d51b1ed5190065b508483a2e6aaa1196441016d459b69b5f4001cec27d692bc478b9c9e4038e10551551351150f21d3de36c0732f25e68aef09924e686a858b14242abe800080823297d0758d3da12c7d7d001c505e22d09392b4572807872ec00e58494ed6a88012dea0a2b114e4b0d4da9a4307951340f5c229a00354a0602ee94044622ad5392c3538da228a6d7ab5f4034eb2c33a584ae94d459aa1eb5693d212b154a58f39786e22b118a33fcb55689c961a9c6d142536a6938b5f500ec000185c63ca89a03ae114d2df4fd55003b64fb1e32dd1e14f91c95895b6be2d92d70915aa5a6582f0ef8ee8494cc0141151689679669c44561a28a80298921a22ad15920a4f702165b7c10bbbd538b5f400040400e73532b0d392b456aae54c32c2e60607002bd123ddaba16876ce49200129608120a0b2c52401cf519279ab2cf12a5caf4530916203b236a75c56449c55bebe80008080cd2e82601b0d5a2234181cfc17168556992446001c45e12c850d81e17cef43549a955b09051e9d32d75f400fc42b02d06b0101dfab30e04024b3740368acf4573a9353b4b0445cd50b0d4233619d99253620b4567a2f8a86aafd7d00010100c0e170b04053c4e888f8cb962a758e78903f0d5268615bafa8076005a0d5a2c05f8af106c037eb0f4e108a4330909252012f37750694500f57ca834899d0c4ca26ade2632b338aa1aad105da0d05232b246c0a19d992544a69ed9d2226a1f2af567a0f497a7397ca07394f75900198b4e34e14df2ad18f235a35f5172fcf0a49baca6b1258713c195f40009c39763fd53dea9c502020181c1a112b8b429b24680014a20588d01cce8078824140cb3eb1d36cb96b06fc15e697b1272e908936be810100c2212529b0d543003f1792289b2f22c54d708900ccebf53828f1bf3544f4dbc979af0993340a1847a914e2a154eebe80008080ec2300d86a355a2b5438014b85828a5a0b3f850d405969474612483e409bab0c0c481af0afce412293aa8e5fea254828f4e9922a15afa80760fc5789d97a1bb02e8358082603bf5aba705842100cd4bb90758ec2290cc3aa57a9a620430713749aad8b0428de31330c580b610a970b040537770afc74440861ad4fd3aa63a1f668955b18216678e78ba395e2765e86ec896be9b02869c676649a51ed862cd598949b61c541d00d8ef71616010333532cf7668ce264a63a62ae890e2a0ea2557285a875ec9d52bd32261a6080397e9c290f0aed941c4bd4f0b4001ab1214d00712ecaed04343e916c04e8af13b2f47929051e9d357d6732e4f3612bc0bba64cf99a17555d78b2dcb057296a63b2cc5856a0fa71c744add2c52bd2b46b52ad2a529d29528d8c9eb284b830d8afa0002023b01cfc170b051440532678ff0a1996c6003366e24f83c8052059276c9d49b1cf42193242ce64b95b95aa4aa49802d90402e18afa044034439a45deaa3d0002102ae1082b302d760068d568c91030388c4e48f7e0b94c562fa1cb190a08e483a881578d88ccd61b8051606112a275f400f240f91a99205c0007360076c2e48b1a97c244a43a0eaf990a844832a9433784d4ab46346448580cdddc10218514c396ea304b013a2f02ee9a1753c544a5ba8c1532578881e4a0f5f4000404030388c2e16088c811c725d0719baaac3e63fa6840781a44acd598c7d14138a8f68f20e32d0da64463d07594c7718d2492a94d1641e3405d1ca156c1b3061fe9fef54e2d7d0001010778e60db0d6228d568ad54207068015682c4402e09c750060a50cbd983267d1404aa9d1cc541200e60386382342ea2a57b060a8cd51a8b11071568c35eaf31a02802e38803382ea2a11808d72b04c8de3013f1bf2e59d2018c14fbc1ecc80f5324d67209021c55a571eab11421c961b1b4547229d5a3d0a6d5826299550611ade02d0549d8f9e48d2e0467092c91436e8ca52e3a295293130de94889850ce825052f6429d5222156c1b306118a25afafc5789d97a1bb1b5056fd42341ac9580d5d381d1581218c607deea8746131d8be0bbdc50a06d4789ec5d02e0993b45b41103e0681603bc52723e530a2cb181a54689ea72c57455006be629a28a27a26a25a2489919809d1ce133c111d11510c2210cc4a64a209356209584ad0fca0d0f41e1daaa859372088a49aa8b13d10146a1cb1821048a1984ec405160c1961b8780ebeaa07a983035a41f21a8510cd0c4c485e1c0f14041face185a232bc5e4bf10c57d00010104a5d80e0d0783d615a1148664290612013d0062884e3468a0054f21227742528905708dd4504210e159f12bb8107c96401490890e11483a836b21b74191d140889b52f13b2f443af648ca156c1b3061fea25afa1434e33a6c34a263324269edb058506c137baa1c4158e92d05dee28532103e0b80308c07521a271054a0c6ac6bcc116c131b105935e0af750ed7d02201a2021500dc11006387e40f055e4672068940b24f4091af40740980a9c4031e200b2832be93b1f0e88a5ff9fe8c29fd93e8d58d6870fe5ac50220bc498d857fa12628875ec8253b2f40c225afa3d5fba0060c0d5884b4c88027ca00e00363a68c9fddc356347200f0a29ec3c502743af6412a2178bf53f30b07848407501a91891a202c108af133a4c6bebfd34e34a09b60b0a140931443af64129b030000202094bb01c1a0f07a82125a443004f8018053464fe7e24fa34720071c27b281621d7b209510756bea790b13b89080e01bef1a13ed3eb0e280a0521a1f491dba904303e712d395cac13268e80f019f29f18f00c7b0c1175f40004042055c21005a64cec0ac1361ac44e4ad10607068442414007052864cf8037c2633566a95046f5588a110c99f15014ad10614090441a30d6a309100f07332275531ef8cc98a8175027218255740fbd5622847ba0c3fd42a019b135af6c6a46343988458699d2d1612c14403c323d93d7531398989ea9388cd937900018a3909b4664245cb101871135b68ac447c3a3e380c04d226e0f5f40880688f4cf44181ddf89fd7ea09a0d6027024203add78afe61148661026e807a834a2807abe541a41c267431889944d5bc4c6566715a0d3804508c929330a0ca8d0897ea834e0bc440765f8862beaa088482811130e24b0c79edc3cd00e018f578a4a730984f2d555e48e8f878e603c54d97864a834e0496beaa29065c604fc62662aa9d0d0be18065497c4cc4d048a0cb8e8685f0c032a4be26614bc440fc463afa0002020948181c1a0f088481ea44610cc4ba4b6201c090a593c12571330414aa77e4a62624a277a9abb4562632608062be810101433a01ad11a0960857e8e33a0a5eca05afa040405012bbb3b93b71b1208fa9933b5041708605b403b0a21fd5e2466649ed11c2b5baf15f681e8fc05ea17a83d25e5f3a46400e018e1d9b5940521a01f7d26250470f767893c91462c0d930f1a012b748c8297b35f58838d61a1f483f0418b75e29f9052f66beaa08ea4702efc762343e975e8217d1a147226b75e29b2649ed23267414bd90a3d5afaa846245e01d169d68c28035ea9340f49797ceb34838644f1258c88c78c6924a68e80f098fca473ab3f022dd78a7b6beaa11b8808d4ea407bdd02f50bd5f283d5f3a46400662ce9ce94e8c60033c293419445626245089a3385667021f9486072e84116ebc5afa048003573e47aa0291218c4a68af55612f11573a246c9927b420bc44067414bd90a0314823ea0b570bd5afa0454110905073622261cc802d1f8bf886b994f09691ea80387e397181109521a0c2a68a3b12b39500ee4ce44f85c7803cc38d1d1f0685808e4e2ce24fa0060c3f4f88cd040cbc4408dc4046a70e70a01d199c187ec0062f1101b26499d0a57d541f146270245e6fe01deee6082806406fa45a3022fe7e4f0c9ed01e70785222b17f37b65080aed6f2600d803107ebf1bb829d1f0c06ea3d25f4dcc1c4079414bd904b5f494818341e1407a8216e21fa5f4dbcdb4dac681c280b01ef56be81010f45e697b2e503aba66699943e3c2774ecb692292273675856ca6c600ceabd32044c61790f900ab55e4cc9784d131d12ee7a2b94ccbcd5c2101000e01bc9992f09a0f5a2640612711028f578a345ba5d44444a0f5f400040458139b30392b456acb0929b09af8b9818f056cbbd76a064919ae9ad80702a044909ac9ab803446aa25c5535dca2135516f00d23a942f10f9a9878b5121d3076aec56cd7d0007002a1b3b25047c02400a72485ad882da4321db315a788e9a6b08d2c3a5a48e2d55a2715d6cc12d60e005432002e872041a3abc8f
def w9 := ml_ 200 0x20048000000001480000280820200008100000084860400141
def u9 := uo_ 22 0x1aad376cbe30c437947792899e74341a85006ab4ddb2f8c2f3cc7306d4487400215ead66c51612f3e1c0d457af40a008792ad8c0cbcdd3ce38021e518197a263746910a4493848a6213ca680283c8521842973e390e00929aad376400494d56b2e2460158f85a590013cf344f206b14dd43d8891549181f9c3d79907d5a36034488c10d55aad28b458c0fcde445a245b72710c70f60fc57862fcca70d5aad583e8b62abe1381f346a095a923033034e9455c994852de5000929aad8c24
set_option maxRecDepth 100000 in
theorem c9 : cs_ 200 a9 v9 t9 w9 u9 = true := by decide +kernel
def a10 := (uw_ 790 13 0x6509f8596b6b814f1cd4fb9222398b8e267123425c3272232c31674dad048472c0c29f6238472864c5a0017adf93ea0148e4b6b13e8c333960c94b660232ccacd4e5672a1920c8c6443216a20c8063e156025927d9dcba62898c7991eb4e8e430d5a9eb028e383440b84c7394c719ac09f32f811e160a15539401196e67278e28c746389f218db14daca03c013a7c4634c3d6d5a7c176cb2b585c71188e5be047b536386daa046ade46321542f7b6a40bec8e28a054db50b302c70c623851c14f781f5766d406d3a7ba3809ed2301b25898c4f0a936980264964f605456f049a6112d0cd1d1bf3931c9406803e5b2a7ac0c4b246d2c6f862e01f8dec6f02a09ea6d2030c62c490094b68e376b9759d90fd91a02c8dd17ba3724373922c95956570296113db44c2f8dc11899c472321027a4e445ed5de0c553d031404fad713ce54a6d09c858384362a6a798626648189279636f1b61888c413c91b58da12fce40b2629130f18b2c8c04b359861ed701870c353c69e24f08c31b40bbb8d9c6ca3631b08d7b18429ed7b8d71bf002030b2e3b12e35b1ac5a4367d8d31ab18513059b8d9e5baa7823543096331070610d566ceaf9cbae0d358790793be139183ae913bc71f8d49c79b3813d5a512bcad41415e22f08e3ac0b645b0f813c3062f646a17c49dd595469e34cc8a182c695b36d9a8d22d096405ff6ccc68e34471c18212458d03030014685b30d97230b6596c09dc5e29c6c818b39208b22578cd9521eb2216d4415590b5e4ac4b5920c1190a3ab845e62f74a0ac87016b5e234071a6ca1ab176e9db8cfa76829c0884ec924887cd5e27eb099ab6c4118135f633cb820592e3233ab936c991a0e32ba78ce276006f19b26f168d626bdc4eb80618949d68cd2c4860212d059c6640129d523180e57364d65ec109ca571984ea465c94e5a46c90c00bd6d9103e321813ac8538c36413a6be937100785fe2fe2f546596c8c840a6827232ac8301d109169ab6600797a59044094e914180ecd8f4e8b205720d8e0030530e004ac2c380ad998d8d4e80bf5860bbd5aaad1570214b012acc89dab7604935f1acf19464036318cf1934e79741b164a3005b1d0e2e0075d1ac1081e01b17e17a1b142fb38b179d7ca6ff22717597c2d896c44648e2a714244af0ca464222f310ac890b032f290509289ce5ba2c449dc71363f80d4a322fa8c8a7349f91908c7a730e247116c39084a7671000884e0dc118e2201c3cbc8b876c32c508822f963f1bb53964722f1b614136c255eb9c38bc42f8386974ce185e126c92a0134bae4e52cd17cc2f75972725636c7d4e42c2808f18d4e3a718294b1c58c1c2d856c752f016c00804a58c61480e14d8459e177ce12509638ac6566c09902410a8b8a45a04c115183e4386ae1c0571318b24631a805242c2254629aae46723a34548a04ef290930c850ba8209a71412e50b21327109feb46282184ce104ab5c4165c8b31892c5911088eb4001231f1b06d822ec1194a54d8128e1778806406591ac580089c34e12cddb00c6c2922f05382c7b61d8054864499383b1e800a58c3832ee88f8c792291494a3cb0d024946d696b6120394a497a4082262d756884f82572f8d38068b635ac78bb87052472c0171e44363c31dca245db58494588dcd7f202947c81c04c5b497740d4c76025107d60eb70255000c8d4b7a00c805c01000002680488d6b0138210bc00252820900b887640423dac20e0652620d2c7d7bc51729394617c043a20592a481446c2082f7c80243425911b4846b1020012cc9624b0).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s10_0 := (ui_ 77 0x2605434aa7c5465f1b4445ba2f49be817f5b1fc01d21a07892603a7e59a1bbb5b93d394241298faa2eada2514836c23f9e825758736a5d696e6d5e906264655c27835a535554849347a52d1e4f).map (ng_ 0 u0)
def s10_1 := (ui_ 40 0x60407b6e256f28428009066d0701023c7a2d6b265c3d6a34370b396938508645477e7375894e7170).map (ng_ 0 u1)
def s10_2 := (ui_ 3 0x20408).map (ng_ 0 u2)
def s10_3 := (ui_ 55 0x9f7c3a521b9875832d12624454189920a953596f3c828b0a431aa03119b18c5660807f515b570fa5a8b33872a77113a674af706d666b6e).map (ng_ 0 u3)
def s10_4 := (ui_ 73 0x6478119438797e2427219016029218c6c4200897ba993c61bcb41d0bc00d2dafa8ab5c4a0639281c8a9193820ca95d41b0485a434488585540498dc747ac25898b8cc5563f36190501).map (ng_ 0 u4)
def s10_5 := (ui_ 56 0x9b992b143fa968ac9695a13cb793294065a3b8ae49988651674ea52615aa128863ad08034216b2b900b605c70e0cbe18b0c4c0b402b1b31a).map (ng_ 0 u5)
def s10_6 := (ui_ 32 0x74514d62541e076449704e1f2c01765c58664a245d5b0b50206d216a6e60025e).map (ng_ 0 u6)
def s10_7 := (ui_ 4 0x1b1c0705).map (ng_ 0 u7)
def s10_8 := (ui_ 1 0xb).map (ng_ 0 u8)
def s10_9 := (ui_ 6 0x120507131514).map (ng_ 0 u9)
def v10 := (((((((((s10_0 ++ s10_1) ++ s10_2) ++ s10_3) ++ s10_4) ++ s10_5) ++ s10_6) ++ s10_7) ++ s10_8) ++ s10_9)
def t10 := 0x952dd634ab17723cc569eaae55ac3d8cacc61ae2916101c0861c019276273a1748989dd000f297b8891c690af51251d92f96251311bb276eb1a4793d63296186a7669eaf238a67901a224b0929952dd634ab17722825b88d88449d87d8759800e388309299f8ecb0d8caae52e37e0eb8e78e38e8970b0cb0b9111d426b740e549f1f4b758d2875d8871e8184e000071009250b392c30a8f9b09803c223823f6c1e7038351467a30a9426ac1666227ac12c0e3e27baca5814a8949ad13f60304892dd634aa0f8a1d8ea76700990c2ccfcc3cb540c163358e332720038f3484cc019c138167a30a4d514c61af16298fc7417fcdf5e0a2204a4b0b3127ebfa6760f3d6329292c2474a3b3b3d9bf61315a960faa1ba82166afd4cab95583404e30286a0100f107525eb900700c18745238fdab06cbf23e98081291bd5602b7597b1a502c42fb994d40d3afaab17ccc8c018b1b97c464bde267bc484c7c6ecc857b4640ed440a7c63a9d961f28b78304aa0687bcac54e90172ac54cab352cb757aa95438f40c272f59159d0f44017a579d1401c48ce5794019fb632f18d97852e4daaef993517746b55458592edaec9e0210975c814f8a1d5831d4ecaf6c05945fc183550821428065daa90e29f2dd5b2734ea85874cfb51b02a44b343a081dc488064e0ae54a6d73b284f8d754abe909c0b55aee5e6b350d19c28c0213258c80ce9a16663c601ea4806505754476e9ae8ae7ae68fc968cdc77ccbc48060d98e27dcd5e6ce17732d492dcb48966e39248272221691ba4ec3d56b354ad73aa55dc8d14619d666b9265a264a93e221210860e31249490cc571d714504c944848edc32d1978fc81877d1c46c9f72606e549f1cebc90400d5200eef670cb1903f17eaa68064c4b65f0a309e8ceb2d1851a7d4ef670cb12e2cac504716e089c8b493b1f301f6fd6f4064f88916ec2f7316e44656489f8d80d52026e7410881413007a73456dba70d3527224626e00e26cc9080b06097a2b124b0db55b3171d01f90b0f4960a64852605d4978839d14130092a4f92c640903124ec019f55b1115064713ee01c9cad2e2cacc0c50538332bac20fa8f488ca116bc481b21e549f1cea854aaaa5d8871e8183964e11174ab856ead902ab0032002c2fc3aad01d34e1b5a24712d5ad489f8e090d21369d695b8b4637bc0225a11351b9a9a7cc4c4b64ca47c4d04b21c10b3532ac901a01bedb3e6e1e70c53a4010d48ac5ca80ea09050784a00e01830200bc4d24a45a29d2007e99566a4901cf39b8f1698c0136a141801e49fef53a0c9c7c666ca59a1827715674c54a74801bae51401148b3552a49722d2cda009b50a0c00716370c8d0b3200ecbac90c1a1e36595482c9822e5141e1284c022c958ab340b49a0030362c89a163ca346156898cc1a70166113c9bcdae51413008a857ed8d2b132acd4009102c0d49287646a618b82162d624bed0059299189cad01b63a03c0bb0e2aa00cba8fd20a743de7432131f2b2e2e51413008a7480b1566a004814184a00349a0030361a161560cc653c844ce69649013da6c58143094868218980790033e35fc9f42057fabe82927ca04d7b26563a2e2fd4c2e5141314e90158b1566a0048924036227c262c48456c4cc3f50782830af222e6363da00142bb91a40b82826011002425eaea2ea6a4f0ab998d828006329e4a2112995563174015fa9843b236b898a80700da15bcd82521a0fd860c099d0c95b44f4f842ab020bf530a7480b35899f4c80036227c24847fc341fa80414182c08bab58f680050e21b25e2ea78414322c09e8a98a19f08a0e2722b00040ef5001b9d23656060dc33d23f5d421d504450405e8c3c0112815c499431c413ad2782ef6a4a0d7e359c01c4d1f332711594059eb0b23eb0f002b18dca38c343d696ac7ea0580f1f4b4802386e43d4032c1154c9a5a7acc344184878d6149d08c14c2c2ca64c92c11507abe33b57556d564374f598489d8b05a64c91f1b11c0808c1f43ba406c08784a02fa8492d460e10a0340389b324202c18259484e5a88e31250e9612d2c147942c3ba99207c5102d418617822e00e18506c16298fc64aec09ba485c4f490ea238c49582fa50e92b1adaaeaaa00ea99612553f26e2154553d53524a9680162d0f9670444c0c9d8d21a0a285175084cda0a927e24554c2c07582fa50eb01691faa39a8e40b034f8acd4cab9564ab30868a8a3ce01a205049f299f13714517028554674bfc9ec5a511be1a86d629b05950a55708d1143b95fa7e07d21f18ea8752a870309c74ab856caf5032007e54153f0e62149a80ae8190342667e2afd1269ea98e44b02ca7699250222635395372af5355332b542081052533615c0301dced297db4c4b95b08b2883b48c9112a2c5f608a544fa4a66c7c5488823cc7575a7c43b234101fa30f00430e05c12a5f01d7e322407061251230cd5ce32201d159eb2086a6a400441d2be43769797ba96a95a90af50e57c2ee4989a8214eb2d5cab24bf920035b0b2920510bb824c4da5220944400853205c7101d4690f0073d4c0d1da939ca4ea4a5e60005ec0da3e28c9887b0d4ce9a1ce1e31a5221e50dd149025a653464c08e15e67c04ec014b9564ab1204b403420ca68ca9226b01f034f094022312c86eeb4f8fa4f88823a82124b5102a1d53394a46a425e3b018434118271468f8034401713664840583052c710223146d1d12710f0070d67ad1da923cce1db2ef51b47d8d2674211c002f14c368314d811184ac674d0aed1e30dd22098e3124408751001c359ea3c4f26263496990a4b4b7d1c23e18a304a0102c7c4411d4104adc00f2674f0a8c93cb384bc0346145d454f96f144d903ccef88886cc02888dc71a1e902043c23041434c8a16a12c80165840786b41c3cce1898fb1a4b499d002f14708f8031ab474ed977821b4980c54a883818f11304096a603144011184ac674ccaed2eb1dd2e909a0a32e99210160d518347440217eae5592d04c00d6c180d58d28bb45a30352861290d0929503cf8a91104798eaeb50ea215c2cf56ead91a228a0602a575dca9146ae577a49c13b2270fc7e340472476c0399500e8c9251231d92e71919eacc61a8719fecc2e51cd1d77e1718e88e38e7a7e97096d9dbe013601d7435cc061a2ee441945ae064710810f1715133ec018f13cc692d2b7d1c5a218ab3c5059a313d61a871cc2cb2dd11d074aa1c74a0181576afb67caa8890e2855ba75474c205b257570a5574aec4f8c7575a7c502c85a6dc3a901c3072c9c02c0c8001281d04df89c90d003a32334918c8d153a224071e04f71cd4f52db4f32d91cf337c4f1300e6a1a8710c634648b0908265018b5c1c3e2208eac85aa66aa05699d4ad92ba955d2a1d5c2fc0c1cb2700ca7d0000e348e39000c789e4c49693928e2d111f0c559e182b3410282d9eacc61a84517ab2c474b253bc71c2970a752c2bd8440a6f8201ab45692cc0600d36016805ceb017433748d963966afd4ca41c70c7157c4e22d407a82c500668122bd0410a0b9741bf46038f403d5a0501d008350639d5fa7146db0174337410b1c70cd2406a6523620ebe27116a01d4162950386e33b53acad53a5445a2880e139cdb5618376ab589ca9c637e0eb180c4e10992163226ad2406b9d4ca0d41846c41d7c402bf4e2966c0d032206d8141806020890d10d4e0b0cd54bc8c7a6f889a6e9608cea6d91b80feb30d80d418d14d343aa040a081adccaa070c8422bf0360f8a904c0b122bd04100c391816225636cd94d71c324152d057cb3500d66a6d71ad755da286dd354616699c4ab9110ea2a6688eeccf4cd4cb1b34c939512331cacc3456ab70a9540e1bac6956268a0187230d405c73415f2cd5c887598a59a9b5c6b5d5768a1b7000c2b8998657238298250e97e70b2f52eca2d2e46cbf43aa015c1ab45701fd01c0b15aadc2a55038423758d2d2406a690634104080791967aafd4ca294e001870091804d2cb70a140acd65aa5983acb14af2b53813668a0004889d5663226da4d4e8ec8801896a81c2b124169203608e04c32b52accc36035063452cd0ea810282017144611004263500795200c48800826844646ad08c04a735962a4859abf62129528c97650a4fa86b506d669618b35893a37a55ac4096a211bac69101c178ec1e00f5800e7a9618ca3d029bf5417eb40d88dea210d4bce01488dd8c142690414b8d3994a95441b08061e4d949889976841898c0e9655038423716624506a0c6829050ea8102a5593255e0c271e8e866a0008299d143721201603acd2c2df403556781b51b73794f25c6bcab5880984345424a823758d270760f0039ea58632896e2bf41f55636a04c0f86b24c68cdb40702d52aa801aed5525466aa264ab1013c64911b31b148f0791a54eaa3c0219335591603de154216552082ed283106489101551e01116fe0c6a43a429538809b6c358800ea955400d76aa12a33551324d8920d8c9020810b063266aaa851fcbb532988102809422058faa81b11af440d69989792068f6a41091054794775d23a89a41692036088f5028ce0881a298700353e12a205ae90692034634830447a279e14c8081c701fd68ada41a82148f800c12a5153a03a974202fe48473361653184b6d12388c0b00bea9b46f36532e85300a029d421a732fd8da64906088f44b3c2514c9a2a1d0e22098045044506a0c03cc11ac6ad175478d288c820890031130d67a8f02345a30352864591c273024d40ab357e80668c219f091146040b0359870760068b4606a50c1c1a7297295026d8576a931381a20682c6935d34611b0d4bcba1f0a91522848e68a875100d4180797b42233a32a2a9831a511928f185235082248c600e24b591131846650d546a0117d3d544945a2e879302c2540b03566afd68600caa1a9a1448e0ec00c61414d1881170e0035da9bdd86aa5e42188454104d62268b60cd150ea2124b51411141b04d66c496b2664685004000f1040321a50e50a9fa5d626995024fe8b2506c445189a382c2254093f842a7744943aa088a9060814bc0418ae00cb3a98587ca44403943114062aa298d4495dbb092161f2911006509fb14513c5c626a148f8968922e243c101c97102c0d48304661b0030a081c227d200906858022b82ce6624540a1044868c21953e533e33ad827b490eb88e7c33e4a34543a8840b03541115c07f41a83041114705e4433b0cd88680b0fa664d02db44800071053c8793d538a1e8e03ca34829dd1057c8223d185e13a8031e16932e8529b49cd0fc461ccf54e24d26623887a876108e70065464cd5537a1c976b10a09b41086e4d686abe433431402f09a45598d46179a6b80fe9b01a831a4b4568287570b3d5b2bd59c8a00abf1f03864161421092cd5facd6901d4309c7a01900041121a0e00180e075804486abcaeb350eb0b48d5e88c4308b514c2b42942722531684a243312b68460e374322312216fe3c0828818e90916159a687642115d423355fb480ea1800d76c1f7620e8b2b3186b06d5a4229015d0c48c6bf840c4147c848b0acd341c0aeafda42119aa214ce43b064c400c83932ae863d05ccc61aff1318828c68818e18b040a15a4389015d20a8c4bf828f29e12c22924c2ae16341301100ab3572ac9b600d2b20a0c0b288b19cfcc1906d88b0d00285608a591d5f001607ad18628cd0760880c869fc063b801810a8742be2b296ccd6ea31006e445e4aa4ae4a62ba0ca2a078b6a068b85660591483809001e158a5849855c3ca01408db16480d2b20a0fe2d9491630c00f8124325cc00588c113aa84c5940952fa0389ca5d4054031717d16eced0215216c012113ff06d7fa2de7f666024012ce60018327856480d5cab1566820030e010a8742be3022b2fe496c1a4a4ced7ee7ea380060cb0d4b2f03118227550aadd5ea055f99f89f79169f6834806face44ae4aa2ba4a60ca6aa29473e9170b6830be73e57b049e15fb065307e4f69e95920348002401314c0b9562b2d642b34f28057fa7c5028561c0218720d1510d8135c3e33e11730065ecb5678c1d04a60461570306f23df4a1ee992e0f8bfd00c1293999a08506bdb4d3d807676ae9e4207741ec8a8be88dc5bc8d41568069fe9f53a2d0c08c85a401cd0885fc864f5cf54915e82fa4867a67a28528ec58f8859f25c0032e2fa4e979e2a679a7962fa7921d095febc73c53c33c117d3bf3bd3bb4e9f60c3da7a4f0ac901a404a249e49a012005cab15909e5042f012a0d04cba9259248037722f676e82b0766a81d4829a2419480e5dd394bca80c97e0a8f6a5124f24d1e158a02400bc04a8340f2ea4964923d2b240690172b213ca014079a1118a807395daa8055cc0b424723d4e1f831d472a223f2a41a915e842290d386889048fcecc5dce847a4764720bbf0a0125e02541a0397502176203a16504baf790b998af11d68032e2fa7211bba08d45bd400aa6a109552a2756f85002884d752e47b05c0974e74a09210f89e15fb065307e56480d5cab3570add5ea0d826b801d80ad59ba8cd0740cb1904a18ee6f1189128032e22f3a35c3d092c05b4e84e42d60a78566ae0f8afd832985cab17992c1401543e0c0d1cf8a5ac88b4c641280e01913d0e75702d6721e736b039939722304572a0fe4726b816b3902add5c27c4f0ae5aca87401b0182a0640e8637838129e15cab14f69e9e60a00aa2b0d1c8bb05458a81d221107eb08151a043c2b2406809000313dabe4a684171e01d88b0d003044e8754a80e4085c612019472294b1c6bb889c18716033e060ae24e1ce14e0c9c1eb81781bf822f93c2b2406809002fd59a8160680edf53641cb7b170b48a8045ea01a01602bc51380ca2137906112bb87d7cb771e15cabf6582802a88c386ea42217251b99109b890f89380fe8355f20240078562806540200edbc87459c09482f10d80eb6d2190500d70af502a038e034095e33550a9768580a85dd842a5da14089e1592034b2804801629e500a0c4b1ab85855743f0cc49d44000e005098abad00181098543a21115f36b02d40a7da524a2cb270da457483d3c282d9d344ad90198addaaa0b6a0b6513d0c7856480d0a1ed3d2400120098a603ca016d8b9566a0b3fde800e5c6c69e0061c02131068a80581e7d72ac55c2b756cd5506ca78587f40a4a6889bc240600c913e2ff4f0acd5c2c901a143da7a48056402401314c079402db172a0b03e9404c3804261500302c075a1927855cdcb43ed9c279a15524266a09190a99b93099228f8bfd3c2b3570b9562ca00332371f680fcc1c0949c82103ad84ba790d7c81d005ae8a8861f96b67fa7d4e87c5ac90289c935321f1f4920a2961ace22032011ff155cab856ead9aaa53c534019fd58381bc240600c8f3e2018d00aad56ae3607296b26e0d811629e1aa9a99a89a7aaaad129e02a53434296b21b091b82258099e159a05ae2ae811592034287b4f49000480262981629e500b5c2927f2b05a69a59fa9a1f8b6260bedaabb45a4b00851c54d81d0c8005a49f4be528a01cb801be168ed63454a248dda18a18b0b09205682b01436b1f085abb5c3c2af6ac801a8274aaa54020b
def w10 := ml_ 200 0x130a68c925000000020014010004001281000400c0a0211
def u10 := uo_ 32 0xc6c46184e89d9511f79063917c5a7beb5a21b801aad65d185e53ce44e94de418f500355a6ee30bca4a647de4a0019bb65d185e53ce44c785d07e2a11d57e6495a8421b48b5772c0191f83e6395f229324ad4e1a72720b00694e0811f83f151283608427f1c8ac01bce7930d16083839c71b1185e74428030fe10c2f384fcd4361ea4428b4f5e1fbf75a6699b122b5bd444cf5cc711f1a861b1185a718e4a450063606aa745acbb969927400355a6ee30bca79e68c300d283df44f000c00da535444eb48d11068851692f296901e79201c7a127380355a6ed97920f22986b0f21bbed8124212bb7d888b44d078e60da452e1a303ce79647c041d3802351c00deb22645b07a1107a3989406e0da1dcb09c44606690d5e518e1e49d6014426f60232369613888c10d5e53fe010b8a22279850ae5a00cd14224a0b0a3033431c9d5e645b1c8499afc547a268447306d0ee58518213b3032c9d601443010de5ecc22111e852fb6184016f2df5cf2a302bd88463dd001e6c0f85bca60f460660af56b429861005f025e4c6086af286a2b58b478c0f3e143ff588ac5ce1d1346079ef2a2d0d434607951688f11e4a26463185e73cb1a87
set_option maxRecDepth 100000 in
theorem c10 : cs_ 200 a10 v10 t10 w10 u10 = true := by decide +kernel
def a11 := (uw_ 844 13 0x6464885682d7e23212a803243804bb1c96787442920d5088122051eb5a413c0690a61d0ce3007f1a9c87d8725f00072dccdcca3c1a90d446a121e04b4874e8434f51db605b12b44641ad316c042b629b23408ebd30a1c872436a3a1a7486a43321868030da42eb2c51c9ac98e66fe5c19cb090ca385e4009ce8234d2d910be42cd0402ac856429213390c848e1f21190836b98e034c1a5b71641e4ad2f79178258b2d5d7a8dd46d20e90693908d0b376cc0d280d0a350ab1d01468a336e2119405470b693b3e4b9920c1a49ad5464c951a41c9cc4120b6e1c82990a4415af9cfd684dc264783fd46273e904a8c145e73d308ace241120751728b468e53b01e8d196552060881534dee1001a28d11a8ca2c902c81240634339e00580c2cb41a12cd5456b8261e000d7fea2a901363e4024ee5e22e91656341514c80191273b8ffc7f8bd4a285f9ac800961405e347f4680ba9012c7f1b1663a6c0289c0db1fb6e0ad9067edc08fd3614e74d953948cf944d1f95f13608a0833d19e47e23ee33b20ac7d8e72a2551231089971f58fa2f4422433a225288c114d6419cc7cca104bf8f947c63e04d98f7ac463dc7385c81448a7c3385110cdd70ab568f6a8863d8dbf39bc7ac2bcc400510cd944001e5ba0cd4022dbe0212cc567c4f18f51299b7aca66de287ce6cb3d8f48cd093c15d50f3250a58c938f4479d43a5e919997b4a0eb295ad479a3ca4626001c8ca1600450e0240e404542d1826143671a6ca307d8fe5dd6189c20e6a4a150d4791ae802650cb0a9430b1c2238534a1aa1750b478c142734239af006645dc209a8563c4153008367c9acc2828f2e4401e09c205b021ad45e42d2974ce240466c3a85174c5135bc962142670658f9130d6857e0ae00a006c4e750930856ca15b0ad2dc00e84918f0af957c2d848f0477d9144221989cccbac3300aa97d407cdbb2572845b751de60ab1ec65ea102d82c08b40c8022f83dd8f4db95b71220878c7e6dc36dc2b27321971cc483a0802382df16751dd6520104e60d7129193a541e72b5072834e5e5858ee1815916c0e6d594842b005c50611556c4bcb6622fa4838bc26b5af157871db38daef88c241a2a1adf4914a0b218ae54bc244e6d1ad4d41432d6c7138c87b1da6db47654120a05e6321c6591d86bb3030ac85ee5f7475d65051a5a32f4091642a58536863ac70c5e6a8223aa5060899cba3a85e26da92b0af606f0981769b684f35c0324a3a6dac615ad1411cb47647111140eb1b58c1494bb650c50314896cc4205ae1c14110d9028c00540284275c42ef570ea050a4967c00404c22b00fd66051b2f5b65c84c51d0178100e50a0427c31e4e1a32b0ab81f8654db3501b6914044c104db6b57d6c6e0a796cc0880072d39cb5b4e48f64331b14031d22a0136cbe84352f9ae5d400c6d01691217ce4d22f414b63a2b0e01610788324248e802b18fa09f387042a39eda96d932457424046d8ac5c98eb8c261acd1b60072004ac50a123296cd80200f4d8d04a91a97c65e723017648fc9ff38b00756fcbc75d6af5d648b5b8e7183013a4ce014ace566cb16640a7f8a1e43920c12a58f8d8304d15553fa08464836bd7cc46e2941048a4eb4e642107c05c7030158264906bfa5c6a7f081e5df2f627ec836b032f30070be4526597ac2c85c5f1202b22000c4672108114864b092952e25b3443a5ee178161eb0424e2c488e4b4b58d01281225e503512ed63abd8026ac1969a52b4fd10d08e8b0c5ac11616644ab63b91b48a0410290125160abe0257903482202358991b18f004822c947d71cb01597129482c429009105c9504bd2b510048d65e324c90c18ec403586800481851c23b1b6089240a204ac0081c423200110c8760002ef1021afe4282592e3d7be4b04fc9018a5240200b90509664b1).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s11_0 := (ui_ 69 0x6b2f5e6abe6426252b2c066f6e5d001b338f5751459e545b63653e9b4129182888aab9839a8c999c9f66a549aebb484fbf72535c9361628474943d393f242ead435fa12105).map (ng_ 0 u0)
def s11_1 := (ui_ 41 0xb0609455a34943e305c79526b4739991e4f62644d518673898a88667c684c8c4124262c2e075e3738).map (ng_ 0 u1)
def s11_2 := (ui_ 7 0x1b0a1612080306).map (ng_ 0 u2)
def s11_3 := (ui_ 57 0xa891a0b138741999305104030f5a0e43277bb483935fa6987210871b8c81856c1a3c5c3660319d1377b3a3827a7545324112446f2d3aa57170).map (ng_ 0 u3)
def s11_4 := (ui_ 81 0xc7ac0cc56705b036034abd154114c328c45925ab1bb4a976c1bb871863165648bf601cbc4762895511943b089d953c648444ae1a5f86043726465b3f5a4943888b8d9398994042199bc2a8ba2479211d27).map (ng_ 0 u4)
def s11_5 := (ui_ 55 0x6668bc05190e2416146b4aa7a6af4e879992b6be8f0cc6c78c8d9d0fa218070ab7ba1a6d100bc4bd867602b1a939b0b8ac9cae989bb4aa).map (ng_ 0 u5)
def s11_6 := (ui_ 19 0x15b3b0700576e085d4e50595f6a621d1c4a60).map (ng_ 0 u6)
def s11_7 := (ui_ 7 0x1508071f051202).map (ng_ 0 u7)
def s11_8 := (ui_ 8 0x801040507061114).map (ng_ 0 u9)
def s11_9 := (ui_ 27 0xb08090a13010c050604030f02180014191a0e121c1d1e1f171016).map (ng_ 0 u10)
def v11 := (((((((((s11_0 ++ s11_1) ++ s11_2) ++ s11_3) ++ s11_4) ++ s11_5) ++ s11_6) ++ s11_7) ++ s11_8) ++ s11_9)
def t11 := 0x804d4483982d865c800d89b9ba0e87c486a5da5c08dc2891e603c21125d60b58aa2dd2c6762c34eec553aaa7480b7d2f181a541417201a719123c042171610ad6e18624d2610001b0977af9a44444023420e4a0b50892ebb1600b9302f080b05ac55104ae561a766609d501f47803120010e90081c9422016489a284ac8fa0432fe799d08ddd018c0811a348fd66770000e965ee8692ca2ae4d3801ad4b8dec081150a0191ba2c25be511dc581b97a194a1a24d803dc39d0e873856856833b15147403092dd5405b8888aa6a3f501c00f95d8b0d3bb154ae81017a1f006e0c7ece044350820222e080bf188b7adfd8cc21693f2e881869f1df5c37d42681077caec4499fc138b904076a2e5563b15bafc504bc961a7762a9d583ac03a2b571201f3e80308287c40c00bc3094a1f518910d4208088f8b8b72556ad33d9238ae81fcf2b7a5ad8ca3a525887e167611a1d15a9d59939dc0f8b9d6086a3e561a7762a9d5426cea172202ba040361050f8008740b9fb21088b8202b7a5ad8ca3a5a588ba1673f308840815b8b3dd0d2594ec56ea69792c34eec553ca7c47bc603c04f9cce240b9f1121030012803a653873a16ba70a6f62627637d09347403706b033b381630285a48657ca42445c1017e380686e9886fe283f308f8f84cc5406604d3805ba58cec5f8bc961adf4bc603050533881300d58aadcde9ab01668e6d08335b81724e6691e0ea80f604322d6ccec651d61600c88b8202fc1a1ccac4141f859d842e86d7cf266314915032a93e0617086c1504b0d7db9847c5a06762c03a2f0287672f89b8f0c352c9d54266f6262172df4070021d006445c1011a13e142c05ad8ca3a5a588ba1673f30895ab90daf940cba0c2194cdcb612ec5869d5122f57db6b439373e5c01d583a706a88228cd3d0924c4e8578c0362cf59642e440d05324c0e5743049954fa40178ca6ca2b8b93c89f2bb1412f2586cb59724048cb26bf87cc96c925a6475a0101267ce453e1c86c8257232b95eb91aac7ba1a4b29d89d93aa043ca7fe61bc81f6eeb028941303cc0195b0d4c7e01c0341e1e3010b8c70820046b9646ab186c531e964b1db1cb1b93f9b7b1abb839e33dc17025813cb986f26ee3b2f74349650160398032b61a87550097646aa14d380762f254ed15c6600ea8820249d117294601c56313a1b82dd58bcb572ab1eec8191274cb2d695669b4909003393e1083ceaa012eae591aac762c34f15356a907878764bc602174c50a0dd172242c27c020017c6e1c7b2b9646ab150a69c03b1792c3660a9d6c34465c9013ae0037336b7f0ac952b6d1b520adc401cbd0ca506c363369353b8dbc847c62d1473675c101da2970fc6ca60b74b1880ff0acb15b149529b5762db4a865cb6b361004b57b344500a69c0209792c354e98313b129b48a3bb988cd9c0182229680b3405a143f0d94d8cfc5c12710ae08337dcbb0204062202341ac059a85547ac6538c3504c7938258a603668243a102d82bd501c307400c2116658c5134e1c1a521516d29241447587c65c145c3f582b2d2c64e3198aa734d0a9cb617c399c82be76071298755cc36c323162f1f4939628948d985c85414a220b0c05c7938278500c8d3a20c0061039e963144ae8e10a8a8990140bb854a04b4c26ba19d194034c57b1e4e0c058aac8444f20900001952e184479c6c254c00c2882d83c30763d04201c1a2a2dc0e2b852c1c111e4e0cad41a42631a6bec1633e66201b05c1234aa26070c3028e91f4dd894939b7814332b58f9598c69069afbf8af63c9c180a80646e03127804544576e018760502054bfe7a0c0d970185db4f60408774ec93657c9402d8284577a49558422bfa2c480f154bf64ba019a090454ffbd83c41e3da912c35728e05caf0380825c95828dc003e0b0af8c8ee9015ec0941af47f0ac803a920b9af0c57b2b4c89d961ab941fec1b31f374028e85137e408185a0927923caf94894b02774811555ec0944030af66c088064683f7dc2004e12d4974ad4c019a090455d09b1382440c415400f3416cb72a59757b026a4c25060100769b206b2bea5723e4038c060d8ba16babe69bb555aaaf88ca719f269550115ec09a927a612acd72a3d66e9a55400653d574288c93a455ec099fb3e5608c93a14bde6b623662a185c5332a6c09dd8aa76418c381186a09762602c480f0039a091534ff9d08e1786c4283c4e0b23790030c570387e452c524544e3c3b22c23f21dadc0c2fc81512146b6bda28e5f210bdc8db027762aabd812478104ba9201b4d0034c6b21d228005e14a805e0357412f5be90567eca19ebe03ee5d6bd2bce1cb79578d78577d18922c34505774d5576cc20e8313c8d657ca474ad4ccdcbbabd813525dcc25b02774807948b3e23de66a2ae3c2b05105c0207e48022455d0dd91adbae0cc311c3437540d9ed69a0ac0fba602ef001b4f35100fe082b04b0b9c7648742ee4f0ac12b6ba241240e406b9e07cc8ec68e1f094aa890ee4f0ac1612f040606ce00fa052f334b5cd15b5cb2092075c9349190bbb93d2a140b2b66a269e0e5b5f42a628294a01cf50e08286ab209dab093d2b8e2a6b8a94a1cf0c250c1a12847090e848abb983a7755ec092ae58224bc00705602b1b412c295d7e19f9885b570c7f464416865bd18071e89bd9094311c2aa22aaf604d4977278560823c0638b969a03c0b00dd87001d029a58ad9049039a49a38c87d5ec099eb705f437a62070e1c0d4a055bf0584a188e2bd8136f4384c87dcc4943f418af604dbb432dc8feadb9e8db55b35b12df50d32070ed881a15ec09a9278560a00787b4e44bb6c0e00e7b5019e0ccc01802f001609f482acc5e065eb5e3a454f29148a288cdad670d0c153822ad8974d03c22a78560e415ec09a92ee449ec1ba2e411054d7d03e2dc9684aaf604831cacdd00ed59613f7d0535554394055ca30b1274a7828555ec09a92e54d2aa0ca9dcc617da7ecf9583cd5728c1ada1848db6d49d6802d3948b45442d29008ea5f235009d94417018af443b020461ab95e4a0978ab75d898158d0c282c13703e0006c0f34123d87fce8470bc0a01603c05e221900e18c24fa908b82963e072c0cd349fd34133f33d212d18fd841c1044705c9810e1f950db423ee14801e0dd3ea7c21032bd72a75c644d2d9f0215003806465683e2d077a0a7829674cecdf4f84cc541366c56514b321c05902a34e9944d97369b2a6721076542890f990cdb5782380471051d907d0b1b201b0577a58f81f327dec2ad0d83a764f283798b262e266e3d6003644366c09dd201f11ef3352bd81255c78560a20b80c4f283a0191a3d82f094f4ac5773f03e27b4b99969da8160392184806182aa8e1a138e2764801eca47a442454cc9cc94f48aa817727c4b9890c24089a162fc0f5800abd81278560a00f69c8cad6c0e33358f1451e558d4909eac9055989880865e27227eb16482857ae566e9a50bd5018f4bb583a7b596962c253d63ba4057b024f0ac1576b12ea2c007243097832b2003055561c684e389d92001b291e91091533273252657b024f0ac1b2585312869391903870b063b6b02afe37e21220e26e566e8475f41110c35d8963e0724a893e82070afc2d3c9d7604088d459b0841df4f06a9e11e332128880a74032346757a0c8da09a0d602cd42ab2d4e24ec35049191d11c1646140600f00c2073d144bc95d1c380ce8f3949745a57b5792c70d1ca518aaad5e401dc001a914148aeeaea0e5c1e85420c844bc34ae65ee63ab81c060547a0b4035c55bc6cada0e2bd570d4ab5853953aa29e29a63ead270072b38aea90f3821595702a3d0614863a1a153be0258135f61081ab3c102793c23c624c5357b026c8880648dac6e00b128a3571ae14ee9004b0ae12bad04e0ac05636ac2abe39a54007209a0a129574ea6493e408c60a698c8e286176b1317912d3ba2ee483d2adaac9889879c4c53d309566d5768003340118e11592060f29003c725b0049451071484aaf604a5100ceabd0534c6555438bb68092d4631736d1a1257b0267ecf958231b6806e01a2918b9d28daaa25a23662a0861a79841e30b128cf0407843f812c0ec0ef86a87eaf604d911ab8d91a1b82f074eea2190e16a98e48e0d51045514dd74209c82a785094a9a4ea5e44b57380333b52c90669c60499973b1862602ea48c803c9100e7a94131130f38923264e19728eeaa3971920c244fce24e0858d15eaa8a34e386a869ea655869858526d92b5044e54fc774c24907124fc7042d5ec09a7a581c94dd70a0fb95a7660e022c4f61bf13d5394f540070c876c5a0e8315eb0d4d2b74c0c1c283c0370140724537310baa9a8706f4a060ae221925e6136740332582999818a58a48a88cd11f6149d9392989818908d69b848d4bc8d43586d2d2bd80a0c301d92e1d701f4ac755e8702900700d403425e602732642ebfcbf47c6fa542660cc3403500d180a9484b6fa217f97e8476fa10ca986a018c2fb4507149ddc56e19a6d4b44a01caf6a8820ba8c8b950caf60483128c813a610ea4b695ba6055e14006e01a291414944dc8d2312d2f91470591a2c492be57a8357021040741ac059a85565a9c34d86a094227454847068f969831474326d88061039ea6b46cb445156b9e4181ab5c17b8a8707a0a160357021057aaf96c32351ab8d70a7760e9d58ab900cc2706e0a8067e4bba8ca8b974ad1d492540609815ea286a634249a8787342f4e2a8a978a89a8896143d43542cc60a915a124642546ae372092407a0a019433c298d072cf2d062adb505150c230c29d2818e6970a80a7f96caaad01382f34fd2d71cb2ed17b119284567da0ae811ab8dc8249401355b00b740063c720bd012f030a03ac132af117b490e58838a28eda27c8600cc2ac27e8f2d4aef5403a33a8ac9ee660c5544f99ea1e2ed4f31193969e21e2c06ae0420af55f32351ab8d70a724706a8823c1375759849c70bd9de5d29da01e489433c0e28c6ceb2e75900326a282322e51c313d4e94e74e5242718c493f3895c63826298670a6fa6ea6d96e89d92020df9c2985173644ba605003066c97096f89ea6b89da6a89c8de8c93d52134d344705ba5b65b299e5ae3a7541ab81082bd57cb6191a96586ae55ba60562d5580f04dc604072de042a1b8b4cdf6d68062f5e074b524d4e4a82d11234cd28090868a478b3c7c2662a050922e4989e0c242c89a9b695669195252a97d59699616a2c589452488760408c15b88a26482b57a0c2e12502e83580b350aa8f586ae54131e4e08ad59204cdc88fa63a886dcde46005ba262803084592933948ea61961a6084892f1a32c7343420c1bb4bf115006e01a292912f42d359608d0b14101830441b916d20a23e36e5469760fa01840948bc9712931f65c88e8e92dd2d52cc3436a96295e5863bd4202a11d0dd88b88a88da56960a55868dd690a3c3d828e3b06cb4314654b88afdc824e94e084a53b03818946942ae2bd2ab1ab1a92a549f2a749d2a91c0f03092a4d9b88a1829dd3b3583c2bb551788166bc2c5a093424ab9020569ad0066e46cd26447cb36886dd25c30e83a0d1a903436a92a56eee2a60b58aa1e0ee8e3b06c5c80e493006c3572b72284ad181e392a0ad448ca64485674d36d22aac44b4d94684b648842bd902019b348f48d48b079124857b026a4c85903d856636291256225a6d2d9557a43868a02692522c8506d90660a2c5fad857a835232a7c9041335e68481049040ad35a02d06b350aa8f586ae553600dd11fc1053807f3156b900b4e11f4a7550d42058a249c105560c47b4792a91ab1a92a72a53aea2a347712b47507d8e68e234e082694cc00c204a45d63e9d237a36a35b51cc2db1a441469508be8e849c1182c6754553eac35d8caaa0418c624a8c222b17cbc586ae5e829d29b3a2a068c48ca6401f3391a8384522e9c96749091d114b8600e3cd996020c084ba0d602c75868690af481941f04a01a018b6b1a518b010b5528139268358681022930179400622446a8919f0e08a4c04ccc930118108f60283586b1d0d3a405c182a41282944171aca0965a8f6c0a3946a2c6400e106731663ac590a510265c085aab458ae2e31545b629a288039a0a14994894aa279a89694aa89a8967820624a239c111510c5a6209a8c3f2952930c46ac81604526016980726640d90e8357281180b0d63a1a74807825462142c1414a3165a156c0c552019b00ed3668281029143d01913b0ed3034221a00d16a8f09968b0e4a2cc45468c29b96586e86a8668626930bc25546a168542b11f117429427311042cc448c2542342141f0d03c083db0141ac358e869d20060941497104b2d0ab6061ec498e3104208a5169004482122e30a163459a0a03896183a5164de1024d41b34183282e4a682a5c03ca0031608911aa2467c217eaf90b2dce202105a1e1cc4940a8a42c8895fa2c1035b1d0d283504b19b020409d008260c4e01e039629801c518aa3850696085308042ab01a5a66ca1d04d2c0a1b13c9428641103138af500b2dd8111422791b4406742800e2895d1c4b09a010aac0506d2d33650e81e961b142a06a0599e8d0dea808b2d6025361ccc1029b00ccb040281680506a0963215512c6903d3043c0580e0021600e28c558ca16541a049409b0216cacf14569808203a809fc56602a01a008aa9517fe9db135fea16c311b9fdb50bd06806006321569691274a1230bf970089910c41fb9b16549591a8220696c590a8345908b235043ed2d67221008556028361e94d872449854140b40000d10d06a095cac6580d8108a4c07c185c00d0cbf50473943cc5d662622cbf3331360390811144378584fa4f6421f8360c4e301422d009211498c158e86941a82572b190aacd6c08169821e332072502224c6881604898444d0c0010b19319126905d64006108b3144cb870474fc4525919319133108a4c43b15480514889ddb423607afbc8e41d403661876f0bf8c493e988bed22727b3eb1191e5cac36709d43831e4a23164f2dc24f0b03c1819b01422d009211498c7434a0d412c66c08121ec398921036100072c0913b8009c401e50c18609d5bc0a237d2a643d08441892845a01242293358139394e64da0a4e378cc2883504c3d0810180c39364410632d16422781c4402822e4e200f2860c304de7ce22a65234373483cc061c9b106a0987a10882c95909816b09ca6d1417ca9c120a8cc32a4d67c622a7c21a3df1b08a4c08d8e86941a82572b0d6036040803a197ba31e4d20c201ca1300e694942201652f92e92d92c988ce54ce7b608145293b44ae4e83504b0187b1042099c1d80a116804908a4c0dac7434a0d412c358c85562a0405c4840c002164ca01e509821e07264c504c6880654c22264be861913d90610bac800c2ca5d3d725b4e12c9889874e12fe7aa081494aeda3d31457a279e4aa4a67e83504ae561a15580a058a263c944634102218b44d613b849e31230e28c161ec39893104204449640a14481b4a01854c00ba20060e5268a0f34925114c43d2243940b40496da4490a291401c454862fa492272f2c306c3c93c7351239e28c21528260c904f0c8f4f041351d84c3d08441422d009211498604efdac48a27290c854a0ce12091f91e9b0cc09ad44762fe77a36c0508b40248452620d4122cd811142278bf57caf50820f41c8351013d4e2392621ec39082052fa776183332938d613977246e0620b750edced48d4b6c0810ee9d92057d4035e4f0abd2e40903c133fa0a412d8dd23b33b10b17882102cf4acd9a00f2882a01aed5d24d519a00949693103a5ec203f2280e7a566cd0fac359baebc8959486288d004665d25e44b4bb80e8a04052c68b172ae15baeb4b649492580132612c46214019101185ab56000ec0d7daf2af604970f0810f2d7584a7a486968c29ae3988425c409ca13043d05609a002c070000500cb0eac7b564acdce22f0a1169d4890aa21aa4ae9c5023a05600c89b2e94284800564ba322f0557b02609094869629e158268022c445a923a1401158030010b585ce1ed2ea01a4c81ae7d624e1f1582243db9c233615148849ce9cd9cc8b988391380490b035f6bcd753d2796b8e62109713fd57b024f0ac12e030ee900ec9d583a048324155b602a25415ca16f41181b04446804d902c072060025002806ae510a00b9756962af604c052de0616241595caab0b930b12001572e45005c79c683bfdc8115442ac2242da0008
def w11 := ml_ 200 0x80400002214000402000000020000110a01800600004057
def u11 := uo_ 23 0x38c0899e537779eb49afab580310d600d9746044cd2a1037786900d15ad2426ad1a00d974604a6639133ca7928a5e7a2b386c65d181e52b1840dde1a22b884479400d569bb4a6f29e4bce3c1e8ab15e184018526006ab4dda5344e5006361974604a663915bcb20cf3e1e3d4631a8b6f31b09001c6044e8adaa1ce790ad08325952be84ef21af1948aab04c91a61a8b8c0cc15f1944a269df042957298c03688319651c021d42c66d8979116d5a9940e2b592a9091a89006ab4dda5331e565cad515c427b0d84d1806a22d57d0d55aa2b7951692cb958c42456f61a79801aad377184836213448484eb86a3548a4018e71d68a8bc1b079292c044d1086a19973cb23d168800d56a5479041cc8c1f4668
set_option maxRecDepth 100000 in
theorem c11 : cs_ 200 a11 v11 t11 w11 u11 = true := by decide +kernel
def a12 := (uw_ 866 13 0x99060b94629bdbbc01b267afc56a0ddd23c8dd57fb28b6ee4a28c3528965810557aaa6e536822d91275762d008c15ab569444a1db6d2862b1173a50a7309422c665064733ab3288130bdc3aa9d514d928294094386e8ddb02694f8e6edbf5f805899672802e7857a4fe54f649a9ae4fc47764394b16987536ed1d488eb27d5999384a44c755989d45bb24205ce11f404927c613911c1b8750291c9ece9eb4853533618ae5cb28bb1964f46a6021a9a4e9ca6868600646e6a67221299a4f274d38894a0a4ec7f93c49de4ecb222eb8dca4ea11868716b8b420120a29aed7a83715e90dc14ca50d295a990947274685376197eb475b52e124e727207916988245aa531b2e01041611b79c70baad0b6eb8db8df6b610472d264e200c1b6a9894c249663229824e126f05110c090ca5f5b3914d744d07253310d8844cb6eb2e5c26a5086763241922c0d64bc9b97db26d65bb7564d836c1b58490b8ca5e935c9a802236a20cb2514bb2699340da54b8db352dc99e4cd265580499192a3689318290100a5a6ea01124c5261637c9824bf25e92ec97003925b6794969b632596da9c94bb4b8020fb101ba6dd201d2cbd6fb2586bbaea64aec346049ce64aca593a22f894b12556a40d9d4ae71438a81a0b4eda052b2ce1634b83585a9564a80920a5afe828c5040241d30952525636c94e4a40166b9b5c9686d5d248ad2a4a2a5404f05114a6a5260cafcc6cc365528802429c5212342de16543646e0c94093f24f6941268284bdb696adea49d24d52801b46c6c70384c931916c1725736ece0ec6e6e236e5ada73c6c4305573648d92593c18fca4f09f92b5b70db71b129381f0baa5b105408bcbb0267370991eb4e925321249254059cb21813adc06429ce800448e6c936306c26f9924054a48ea4d63949196f866e922ac25660c3f6ccb6440c40250ae1cb6488a4c39d91d188d2432f5011c6c0bbe04b94906bec8c0a5490991b2416402c4577ac7958510ac6bccb639c14596e0b329201a0247e4d239e828ca2a5f13a5b0496de74a62e48fa47a01867aad5e47923b6ceb745ba0619640b221b9ebb26e71c899aedcd6e60d7592c35c2d49088d745e821611a57b44f391d1290a04be63a4ac224727482d1292cb5a5ac5e780286b6013222163d7732383463350b30d266e592ed79c4a05ae15918b609c525000587447091bb2f646c0a127a48d6468db40069060a52dca1ad48cd49241303d04f0afc4ee0acb1d174874352414a8e3e7131ac9c798e2d9c6398d6148e0935e515fc9ec35737ec8c8adea46918c8c1b1522f0a8c8b89f241d253b425604dc958f371645ad93522c8b0e800405d7b1dc9f04db59baf4c2b122b01b91556dc73f1ab36c1684b6c2391194bc603e233939d7cabe164517ace3235558a183565722a5af90457aed962cdb20cbd8a4402648a4be400e2052d1089c5f338ea90c9beb0d0b02e44e8ebde29bc8a08b449b6e42c849560bf2969c2880ebb42541d1800ac5666aac1d64e408280112d792dc7016005ce4843704d320964b2279132c396fea42912920563abd16bd1c5d62eb0401699c48d4d6320580d0bb251b6dd012ce4c597252b71827d2240aa12648c65e12f201e08364266d2b1e88c26f0520925191c02b2321128bcac7c2a4b1acbb04a291190157705f50078124e5eb4d21e979883cb0f20712b17c8b3f284b6198f6be05b9af8c8fcb5b01436a94806f521390a170e5ef24e0264094008236947813e49d27f10b88cc43b2079d04e645f020201142b44ec2ef923c8be7332db800085e02a51f93bc8b8da620d12a88900b8204801971e48a21c90a812a5d40ad918082eb055922c498ec0915f3900086a45820617d000e00b241ac8147c43c3822c0482840191112c8842b542ef10a48ac4162f011ac8924af29031e17b00030af9d148a0b0328d00b8a384035c4179ca3abdf206900884646c20312c09664b1).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s12_0 := (ui_ 80 0x582788738c2d054083b547bbae64afbd74b19f9a2ab9aa4142b73a3f3e393d2ec36166bf714f825784371d20c4c51f68c21ea7865aa0526e53559e7e79807c7d51c04a21be785b92a5495465935c4862).map (ng_ 0 u0)
def s12_1 := (ui_ 42 0x141e48605154757c7e8c814f64205c226266738b86357109069279456d0201387a7f3a076f396b34370a).map (ng_ 0 u1)
def s12_2 := (ui_ 3 0x41d08).map (ng_ 0 u2)
def s12_3 := (ui_ 59 0x88af6b4f834e1b8b2f143db136172eb2078f2c6c2416055c48184146214a4585a3b3757a9c996f9ba5a74372a0707b952d7433446212a613827138).map (ng_ 0 u3)
def s12_4 := (ui_ 91 0x9c52b911b70986959978c0b5551eb6540b8ea25bad312eaea3a5a7682f0201301dafa4a6843b961c3e94be9d53089397989aba198f4a8845431a3744262b5628392ca8ab22058a8d792729488baaacc48921365ac7474925403fa9).map (ng_ 0 u4)
def s12_5 := (ui_ 103 0x8b7f807d7c7a8d8186317b7e0d79823e3b1fc413625e3622546b615d5a1c585b55526d5f5935602157564b1b0b758c3d74728f1107c624030a9b42c7ba430f060099a72827b2aa26b1a5b7666faf19b0a6920940901412168897941898a9acabb665410c23be0e).map (ng_ 0 u5)
def s12_6 := (ui_ 43 0xd191b123e2343383f3a39371f423c18160e2d2f341e320663555c6f716e4a0b590852535d4c6b4e500749).map (ng_ 0 u6)
def s12_7 := (ui_ 7 0x518170a16071f).map (ng_ 0 u7)
def s12_8 := (ui_ 3 0x20e0f).map (ng_ 0 u8)
def s12_9 := (ui_ 5 0x907040306).map (ng_ 0 u9)
def s12_10 := (ui_ 9 0x7030d0a1b151a0e02).map (ng_ 0 u10)
def s12_11 := (ui_ 22 0x11010d02000f050a060b0c0e09100804121415161307).map (ng_ 0 u11)
def v12 := (((((((((((s12_0 ++ s12_1) ++ s12_2) ++ s12_3) ++ s12_4) ++ s12_5) ++ s12_6) ++ s12_7) ++ s12_8) ++ s12_9) ++ s12_10) ++ s12_11)
def t12 := 0x6c35b15ca50bb2c76dac3d5a2019c527b796f0e81872655d2b9524acfcce5b04cc61e1426810fe871dafcc7daf5aec889cb311bb6b95b5793404df968ac9fe6b7036bc5ba81162016e5492e3228018308491d1156b56b31c96b16af6ad449d22425aadaa5a9da95a35a0b51b50b4f9698d2e34e9408f500c8c99bb4d998c85a65a5c6b4388e8de9d8e952bb2f369311b085e2cf5117449c90160cd2221201e8f2fd0cb6b0f7468d18c8a68b006d05a25a1d0026a3742b41b42e814002c415c1ad32367f05b65b587ab450cde1bbba061ce7d2d0b09d2b9524a0cf633f00f1400c8e8deb3d959b3c8d3308ab3bb3e90905b62df73a898e736792120e11a61152d7467b62b9447285d95bacf50d4df949adabc93fab24e18e00d83178cec18a5b9d407ce20066f006bc5ba9c9625e3368b8b358b7b3499ab3396db15cb786ee995f86656636611e5cbecba182fdb13fa0d8a96ba098319d8314b73ad815f2cb605dcabb9cb24c2bc0fce18e0ca4b94a176492b396332ba28284104b40f5e2dd45a9a76551e101f29b2880336ec9e74aec5998c5838db26b25807c92c8e0b91590c464cdccd47772083ac9625b13fa1c666392232c7e23665a176c572de1bba657e1f40f6c4fed1131a7e32506b627f71eb1d83141430876c57284650bb2c76dabc9a02ba568a2983b746eae6972aac48045c0fad5252cc40806c0303c0738e001c11b9300928eca5952b648eb1c998454cbd9848184c1d24a8a6e8e6972a09c5336b915a245d6c574dd5201f95ca50bb2c76dabc9a020391b6370066dd995c4b85ce2624bc51b0d00e0998caccbc7158d5d2435b15ca50bb2c76dabc9a02b2596988bc738806705d24e38e299589903300da993825b15ca50bb2c76dabc9a03055be811c66ce2c0e938c4714bc6122611db13faba6ea900399a6e8c1d3f2b257280660404b6af25be9c362f3291c0e08819818b58ad984be8ece65182494082a31d0018d892b19632286d58a4c9caf446cc5cc54c4ccc080f9bf5b57936c4febd17aa1806f5c80eda454c31b9b4d561705aa502c94434b44c82526ec6e47056781000b923d4de8fdc4ec4a64672a49590b1001e231131bd62142d3aacd9846587d874101702027ae6d8aedb6ab4514c1dcd39b6d6b95b8a7c48ba3066c434c800d6a92937637204001c892501cdbb32dc18539672eb112f51faccc36c411331f2d04ed8ae959207eb95db6d514dad3e266cc8c328c669b8b074fc9fdae37dc2ec2ab8309610e13665cc25f4304a8080031d125636c66218cb08b07985b0688998b98a98998c1d24ab45ca9175bd7600782c69468cc30372caf532ac12cbac443f587b1058fcb0d5b159b07492e07395b7a8a564c1922a22600f10c2d8146d580d0357ae592f6d60adb16fb8057fd7f57ed6e57a9955f95f719374078076d5e4db16fa943d2174d69d182396570dad72b034c2815043091428d52abda8a4c6025cac055482e09c4110381d36a694da555b6040fc02ff0f2fa9758708d1c25f376087a0480e0c00d217c4b9d68402fa1819580f746ba0ea29fd0c131549115ef5ed1b16555f6bd6187e6b6d513219d0a18383d453faba5529bf5c53b57590da5668fcd511c2484ce9839659e29300c8f7d245c309758a888413e288b262a91bc536d22783605c40917a4b4c8c1c29501c5a8117eaf640355b79c68592480ae11a534500290b3a447a2df021ad535455daaf6aebed4861000ae91ab0aa8a866bcde55e311dd5b666f0aca8a03c47152318ff514feae57caef728b052c11e5df5dd0169000376c018617aaec88c915bae0a00e75f2d0538a6bc6cc147777a03be5012c81fa2d87ec1401dd5545603016e9ae8972e511e0f94800168b005b4dcf5cd64d5e27fa6bd72c6cd7c38a92e4ba2af7030cc3714c6f262a9a8ab942388121183852a03ced4aa045ec80610f41116061e1916afd5788a96ba35d453fa058308480f605fc86171888ae3890ce4c5520dc4070680ad18480bc54b5d54ac0551572896bfd803fb7140142005af116a045fabd901c1842403b02183625fabe1112fb5c36b556be43e4d3ae0adfade83511ba2ad3421f36ec185ba8ac06b89315481f101c12023152d75b4ae50fca15a42eae9433196c8d8d5b6b725a0300b5ee2165beb6eb120398f007604e69017e2d56da8cead96a55c42d5c454b695ead536cd6c48fcc46d785d45602af506d4db0b6b56adaa4879f6e1065455ca50ad27f5768888e018b03a94808a16aa384b53a07aa504db4d7d4c22a5ae85f51572be97caf8728da92f13923cb4ebc10d02c18bc21369463c039b35a31c55e6b61b15f2d095788280767c100a3715320020080090bbace977acd8bcbf8e482d455cb66565dfcb2a08052c98bcac88b993578a003c5778005dc51768d7ac7a82847c2b835a57eb1a0a018a96ba0f877515769fd5caaf4d1a19a8724831568f17596974c2579482e9001356341bd455caa941bc0235262a9602af5149f9adb555eebc1562b946a4487a19f00f62c90b1200e26a30028429ca373455ce20243c3cc22805c33a8ab96aaae5235262a97ba6a4f433e00d20f0490a9700bb5e4991101b0e1e1ab2e35851c0bc98f76c1ac09cad455caa97015fd5f4ae5549a93d2a8ab55c278248adaac722d753f28a4feae9200700f89a8c00a1001d78809022d0af67b20190b6b15be1457931adad0a8a7f574d752007180d772d71a70a2ba8cc8878cb96e895456034e6b6ab145390403065730a2b8b1e9992c91972dd11432b6d906a2b01ae34e6b6ab1452b94a15a42eb1d533596a49a563dde2285b2d9a61e49a31915615ae582060a04037514febd17aa1805c90a54036d22a4f4ac2b796aa7cd5d21abc32156d6d1c1ad6346ab28c1fa1079a3e4d0af88817260275a559ce551aaa9880e0cf969ab2891514febd10c57180ae954a8a4fcd55aa35355099d01e434b4558d5849433659e53ac859a02e26a30028429c80ea24b0c64cf3403216d62b1cf15629cd45602b2cf16af8cc9648cbaae84d456034e54cd5b54978ab1d8e56297abcd32a3265861ef24c8aac9609e2852429501ea2b01a820569ec329c8411831e0bbd6d22a4f4d3537aafc63c2409b5548f0d17d3e836bc404b49aae03b0805c074401e05c32aa864a5d152985887f4d2d530060c5e175061dcd05a5a3c468a8d74aec6a88dcd4f54d54b3b5a9236a5cd51c62d51550d5054fc98d4f4eb868105bdaa0bb4903b0804c034400eda67c8b54c34ec72cbc40b192c42d64ba7f4c28668a96ba3169ca18eb68898d2e29b9f8a0544d355330f520e1a23c480a08c074aec55e8114c4aed4bd4b54ade45720e3a956e316a5256a843a472b4130e48a3c5ca1f6af0d14c0f692076100580e018ae7ac2572b0d2d20346a8701d78e51a1b551ece0fcf0d12da481d84006eb690a6502185430628c91aa41cac4c4603911a21fa45d7b1b5a0b812be202e73044c270a08a4e312a4a5724be56e752ad548ccd78d212ae0ce7cd1dd7ada5749fd1ba066b8a162aaad14b0cd723b46908688c9a3ea3aa3654aa323120e0e1a2e70b4548843e1a0401d2eb695cb3e42f00d103a4728f0c3878069743f6c20761006689b86b699f215d31153195aead01837688972b65e7ae94648d15034b5d0d0f5b0bfa86a859599cac11cefb08481142541c3b562550ed3ef0d0202f41405ced01c03440e91cad04c3a81878493ca71a026133fc384e9972b0d2d20346a8ca437b41f8b3af67e86e8d99f6444f90b0bf6aa3d97a03817383f29553af0d021850c95620ac03440d9a533dd3d4abd3cc0c141a18a41d3c49c6779c88d173260ce5572f4118b03da08234da0020a00e8680d032c34483e9b482801c36328d500d84969d92b940be7a381b000d555a7223451e8cd9da71a9b482934ed59c1f9e1a31464907016cd40700e38830d4826e26758f02ecd403022e56fa5ec60c604e24bf8d8c10c8089d218245287a4f68303c64a6d20a4d200a4299786b01129ad02c0348baf6fae19703c74f0405ce5549c2aa72ab1be1a045cadf4bd8c18c08818bf8bea083041036909a9a4ae25c2a00bdb8eae548b39ce04f0404aacaa4a9c440319231786c65a4204bda942ae8b347672b5eaa54e36356fb049c2040c12dc376a81388f1517d2eb696ba2a530b613fb3e40e9e90ac048b50225b51c06c131c003d003861f94167ad115469be5e007374016f0a85466a0a7ca745cc5a4be7ad055e2f80a0405c8012c1dd171090b7946a6dbf0694d0cd929b4d74d5400baf197a01830baac9f89a69a203333c14087f0008b0bc848342ee99a2b2f6e0a5cdd4f4dd14a9703017a944a9682d600c02a3d51978291790a85020004b0249962460ebc52e9fd6b22a5ae881b8b79403bb664bf001861f941688967541478a8a96ba5d531c0c5c066c207454b699f27a408c705a96d0094ba7f574b594c2d7408876b0ecaa01638001b2628070c3f282cf59e34455197801805986a3268660af0a855053e53a2e62d2633d5baaf17c0405c97116f265152d0694d0cbf29b4bd4bb4b9299400a3696ba2a5aca5d5d27f45a96d4f93d20463801801bacbd9c297735b848d065d14a97030162947385496eb416b6a0b1a5aa8ca934b32914b14af4ad79255838f0121694a90010a355e33e4f4881b8a01b06eda2bf8d44a77312c60e3f252a88967541478a8662a5b081dc828170d6d33e4f4f116caa1c9652e9fd5cad65ae8110ed61d9c56a9b5632a852d141819a7417a1a065f01408160131c000d00185d4fe31a9f49ec9e53f53bbb89d49cc9c49bd804cc8a54da4d64d27f19454b699f27a52e9fd02c3065403b000e2c1c974feae5382671657d251be0a2c2854b699f27a52cb594bb284a34594284cec9f49d3506851ce0242a5aec655a031b6b694bb2f6c926d70b60b1a9264a2c342c292ef62893824a891a498b82b4e3e232a1910491351a1364b048f19d91a0c1c102a82ee92ce240d8a9e1ada67c9e94bbc45b2a8736103ad7632ad019a75aca5950a506e2a95676e41408feae5daa0439e05c131c1b0d00185d4fe31a9f49ed4053ca7ea777713a9aaa7327126f601332295369359349d2559db1967c9e94b20386245a7a9959e2015f0019c133be8595f04cab4150b9eb489772439c05428e0e95676cbdb85b00390a4a258c54d45a1c0585ec1f1e4c120d2051fc1440cb500d9272d8274860e00174cbe0508d0008196c7d351b24e5b009d0c1c131b4cc7b0ee2bc4786ed50223d3f3135078d291594b0d68205a4d5e2d35a4c794774d23a840076399e800c87a2388074015f46f0071b45a635a648cef08d2f21495abc4afa33b18a6146509000b450a4758c64be780eae461451d7b864a8c5f4898ba12c351ecbd45292654c6519c06a702345ab000e3698dc3b2e64a94d4810414dc4aa4da480db290e2f43430d01a6c0027008876b0ecaa02ecd69948c32b865a94902c030f22644a88d9833752e92d92ca70a572556114a61129442c49e1a24d2cc32b84c28203ea43189d005961a034d801ca15223545b4590914662ba45e166111a1948ec32b84c28225a94961a034d892d1c4a98009c29be07445715d15920f0b067326111a761248e85961a034d800022456829829a054030f21d446cdd4ba4b64b24ae4aac23cc94a8ac94c8a42251292886893c9348530534c28211d98680d00690d892c0443b5876551d001f80ac8ae9108c82c43e300d22a924916bb1444062740c463895330d01a6c000100e8410b859441cd59c4963846299118a8830f239694f1b0ba8c516a0d920c073500c6018a18f0c88544ab84f8617a00812c344301a004e23d99282408915a0c698e28a4cf4046d0bcad81b64ac852380f064c306f8228a48c4f4d901e30951044f25020422c4d4d55247d902584032db20de4953004dc12a8896964491496e302bdda13f2a25810880c40388e8fa60d8b80444456c1d8b400884508c94ad860a001e30c43020033a362f8c416b3610fc4e57f770541696d27e3e6d86e10d0f44472031be27c3a740ac9370a0224568259c6d04cad98684e034011950cc714528351ecd00f0600f0ed354fea4899129be04822201d0a040b02c67a01d0379b155060c2380716f521c8b851522994710630de6185d26d932023310dd34772aa3b85cc229144808915a0c6d02d8680d000459e0065461a87703a3d2183ef0238cc018c340680266811208f08550cd7d61889da48d00a480e949d8b0bca80a04314c2d160b8cf7a8891ecd008915a0c6d00c179931950ca414533146003900f21d660c2b048d2806521c5e86861a034008fc03a1d26093850748523f6bead87803d276943900edf163a019331e242c5d2a2142869127e45147dc5045c54c34068011c8281084e2c0919ef505a058db1a500c3406800a6c250650da4403ae484678007244f874db30848447a83e4760a0420e84906d0641a4b8f60ff922050cae429ac3406802fadf13c133239050208dc581233dea138ca8f65ea299520443b58765511a9550968b42b2964e0e0006c9326840200e3698dc3b2e64a94d4810414dc4aa4da4812d102ea310b2b045a8d4aaa32b0d4120d82786628ae196b4c312614b4949436d00220b80f01e5097d46a00d488cc0c5598463c8d1b88c4ce55415700c8ace605c32b8688c350494d262826504113a11cd420780360b0345648c48bc64c228b43481632c34135671308a274792a2812e4bc880e29e80ae5a3d06c906003a802d20aba01a2cc512568c37a4ef811203c2188870c97544b14570ba0f90054c30b2b411d0062ffcac2527fa7f6426072ce4b85946a554c36389f100ecd4a9a9948c32b84c2e91300829a055d001a2b2b3888a52c708a27225223151061e472d29e47cc7f2442323f721f4ad3020b3f53f31f5720685d4623040a0550e93049c285c3884fae197e239aa445d25625204a51608b586a094532a41088184b31632cb582969292fbdca5f68038db874a69b8534c30d41208582881614ca421b61944a079e92193eb3e9475302f9ce802c075671252806f95c8781c94f20d3e32fd7c208c350c90482160a7bcf7dc8440c0f8a025a0986512b0d4120842cbdd217511828800700e50bdb370be979e061542a4227b241242625e7ae93a7186a09652534f39039089ea9e99e89079019069e78c98446882cf34f2cf24f1cf14f0cf046506c90607c3ca77e4439c5012f05577a2ea4b4824eec81c81480cee478cedced45e32c698e2834088743f4046d0bca5938009328047fc0bae124276603c0764ac8498b06c91a06f0c180704ec58c2544113c76208a1454852401c9509aa896049dc60565ac75e75a28e091c6611b6684d41c00cb4ef527aa06f0c18076294d2a27f53c08a5238cc03924644bab5f56c1451e01ec858ba1428675274e2822e138d2803a0a1b07d40364ac87597c78eec1c8e94e8c08272dc5fd0833c74273ebf3224d5f54333891b3426a3f607ae4be2c749e9ce8b4c893f27363c07242c5d28a0a1431411f7170db0d8e2834080b4b896d2d27d5b427e3e627ad85f103d08a10ac9370173073201c0e83906ae5d20403276272062442ca5463eca15058658a4f6b4acb14858418ca0885744a114202d60ae55b6758447069529b1e5b834ac937209926e12aa0776cca08854459351f1260a6910f7b6cb9321350e03da303910060c293a40a661c78b858607cce38d048dac350482171610309633b7582a117126c1eb2109998aa15d0006e1c74623a54989b86a36b0d1021142209042c140370a3d2db31d4883986a09042c14411b6388060cd8279cdc191b58688108a10a2a09042c1634a0106c90607c3cace280978969c1b8cb8137f37d1e337b3791e1bb8a09f8cac36f6a5230dd51662892b6bd8c2dcc0800d38008ba4a40a412de93c2901741208440c25829df37107e2bc4786ed5022e95dac040ef095e20272875cd040a0dc55032103ba03db78908507d40302adb449c006d66d220125235e39468016748aa06420580a0013faba57280e47c045b0248e660ea80301a2c00367350918ed8ec9b28801c447f5749f95f205901b183876cd842929188b3b4400d43b26be6ba5ea2a2a8190816028004eb902aed5ca7e5307440540723e022248e660ea80301a2c0035b3517eb591d5d2b9500af93a620357355083f2744b9529188a3b4400546a35335134f2f51cbc728d0c800969a5da7f574ae53f3134e7b82ae12423a0a0fa9cd701696dfa47dbe5a4b7a9cb08002871a3800142000168a1234327
def w12 := ml_ 200 0x210010000000002b0201e1921
def u12 := uo_ 17 0x55894cddc428c109a143ff65e3686a2d562538c10ed7d43473e01d7ac3c56663d8ab200c6084d0a1ffb2f7ac3686a43b79cc00694cddc6065c55586ec6b37b8c11121d19879c95591121d40979c55591821432e8a85558cb8830c01a53377181e51401a5337710c800c6c4438b64006ab44ab4dd0058763841dc3c39ba31894802c033fd10ce3612944231c44a50ee000d2945b8863
set_option maxRecDepth 100000 in
theorem c12 : cs_ 200 a12 v12 t12 w12 u12 = true := by decide +kernel
def a13 := (uw_ 631 13 0x3121528a9337a16e8d8e11a3a34b8c85ea922839cd895a0493612a4490a5c335fcb89a0b2e19702fd99cc38c24f8050dbc45520b9024ae20816f74b7c85ab1720c2c7561c63396f4b74ebe38b2e01b419f0dd55e54b7000e01158d33cc71441b2e805ad5212db61d2d78018dd496d05a818eb1396c91925b03895478e2163801e1c3b3765af2d63af05a65aaded2791d565a92d36a92a3a5a4d685e6941a5a32d0967b50489e1689673471bb2c502dcaa3659a3863709d3d64cb48580cb31604b27243972d60e024019ae7183cdcf63116c9b9cdec6f5b7765960a29654b25518385045b584708d752e884a0ad841e6ef1066590565963cb18706b0c5801168858407021819484aa8b234cb149fc74e5ee91b0704c962e92daa5892c362a4b095143812d32ed1a58c492b697557a8bd25c24b055120a39601bccb9c0126b12c6495eb4a3a9ae50112b4c228b14a57ec0a95f4af5bb414895e0e000306f6586821810e02e1bf97a4e6ac586f51189bd2a88543caed50cddb95d4ae550b2b85422fbe56e37e95b1c400584900b39b6e56a44795a15c18712b31beaa0c1292b26ec0df1504a816f41d74d872b15404ac1bce75c288a9fe55f2ae2d7b799bca48253f4ab6558c5d53e9cc5b5e01b62e2ff5bb8439955b24c6f6d1e9554aa48545f129599a6550dbd5944a9d922a7c6f234e8846c9039729ed97cdbc04db74a54c04d952afc42ae75b69b0229a687029520de8eb4379091a9e86f0c053a6b72022a5b501e29e57ceb912e24a8db86a7829301bd8fb2a26e691016d24ab5f336ca54237795014a4eac4a5004ca7d67ca7721480a8148b770b3000653c49e2e1125653a6ee2dc29d827400b24010102cb29c23d378da3529b62f4a680c8dc72e6b55653249b69012b198245b6ad18249132985ec9031608bd65c34a5c2c4b9a2743788b9e479269b4cd6144755df9d1d76408c0002ef08265ee53a9d6588ac97018ae157c8c9962da9d08a65c694b3209ba0c392fa9cd094cc92539ac2c9e729527a4a509144cf3791d2d6a052d5390591bc2d6e538ca4d6524bc94917518b44c10021120db451323d9b54af72916992eacea252c5c49bbc0f6b1594810fd89c596288129c834c4d00696fe51ebce5ea9820896b6f5b3ca38a18de028fb77ceb057a6eb2dfe51a0a0538146808a5f339f10f4eae74a2252c880604102091d416100035ef16516584ea5a094288cc4152dd90cc9d6c5962fb4bd64640536790809404b35e49059ba2dbe5a280409ca0a127617d088447d294149c8e65150b1ae64db20163621ba8126b0322c2cc400c40f59290dcbc4ba00ae821428eb9d5a92c8481c4df25891bc05a6d7215b1456663760b0ad5c9904985b410d481abda5b59d21b9646e21d91fc8484440b012c09c05ed21716f482874523592c884440120311b4800402).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s13_0 := (ui_ 47 0xa9b6aa3d490a3a0b392b742c734753b5015495884c9fb93e409a42413f2e7076bb6661bd648357659d5a5c62054f2d).map (ng_ 0 u0)
def s13_1 := (ui_ 25 0x2e040838347d05538c86955b5485512c4f226481487c8a4d7e).map (ng_ 0 u1)
def s13_2 := (ui_ 9 0x90f05180008060301).map (ng_ 0 u2)
def s13_3 := (ui_ 53 0xa3a5b02d1c3c116f251905281e2745413f778385615c431707362f6e787447711f48752e9d3a4e642a1aa63b6b0f2b494f708b8288).map (ng_ 0 u3)
def s13_4 := (ui_ 66 0x6e3e797587b26fa18647784db14c2f367172481e0e9f018406999d9b3d9693539894a64b09401f00b3a45b4aa720ae498fa09eb9a5659552b8b519b725083f1d4344).map (ng_ 0 u4)
def s13_5 := (ui_ 51 0x773d39b624b083c78f72476dbd864881449d5b5a350ea285ba7c8280848ec5758b336b0bc646530abf7a7f8cc47b8d797d0d9b).map (ng_ 0 u5)
def s13_6 := (ui_ 26 0x754e30423c3a403343310c2f392e1837193e26171a1b41023f38).map (ng_ 0 u6)
def s13_7 := (ui_ 3 0x41905).map (ng_ 0 u7)
def s13_8 := (ui_ 9 0x9070c000e01040302).map (ng_ 0 u8)
def s13_9 := (ui_ 9 0xb0a020600100f0d0c).map (ng_ 0 u9)
def s13_10 := (ui_ 2 0x1114).map (ng_ 0 u10)
def s13_11 := (ui_ 3 0xe1103).map (ng_ 0 u11)
def s13_12 := (ui_ 15 0xa010e00020f060b090507080d100c).map (ng_ 0 u12)
def v13 := ((((((((((((s13_0 ++ s13_1) ++ s13_2) ++ s13_3) ++ s13_4) ++ s13_5) ++ s13_6) ++ s13_7) ++ s13_8) ++ s13_9) ++ s13_10) ++ s13_11) ++ s13_12)
def t13 := 0x60c5c825fc5a825ec588291e768148673c0a3f9d604b5861051bce9028cc8b8145e8040a2b9ce0513ce50288e7181436754094b1420a1322a04a1ce1024fc8e824ec708280cb0093324604fb8c013ef37c09270b209239ba048d9b0122e5c0489cdb0277e6c813af35c09d79aa048385104e5cd3023fc4c823ec56823de68811e6d404df92011d617411ce12413676c04d7bd013569004d39250268c50099fc40266dd00997c00264e678117e134131768045bc5104c1ccd025fe658115717412ee7dc097399204b7cc70226ff8089798a0449cc30223e60811172fc088743a0441cbd021fe5d810defa410cf2e4086396e04378d90435be5042ba1f0214e5a8109e85c084b9660423cb10210d1b14d234133c50f83f0ee578377e205402d41801e9840b42a8750c80544aa24a48a900120cf8ca85d42624a00e5684c8ad01dbc9a0a0993a0554f830242a36694b2ac126e92a529c7d4a590e921443229e21b18b21931994a8627a3e4832a1743b3e31665181928527c304b46c02a190dc4c8ad3414193a9367c0324c881ae125c46c9092a2122a8788e8b86e9850486615bf102a011805e6640b5127e58aca1902f84908f8c9349148f09938311343e1c923522c4558ed11d086d22478486521d214c656a16898868242f09df8815008c1a8635ee8068550ea1900a894a48a990668001ecc810302edb23f8faa070493e27044c987323001363e9485e1fa1e6350485611bf102a0124609d0880683544c7b2173158f242a2428ee32a84d1d4284928172227c5b82665cb117c4731158e27446f2940c3741c3b42ccca0909c1f7e205402302466a1fd03cb91b51ac83c285068e07d42481603a090a500c50cc8d244a8c372328441342066819997aa0fa0b01e136339089982818179fe3640f3c27e4508959824ef3dc2b3ecccbd505e72da2328d090782693d24232a285068e07d424816019f101c4cc6320b2033110a2824287c09d22a90f740a40e22318489431d6119f193a265e8b2018895b913459de0f8d921a785028507c50184c8a38ceb06cf1a2fa728601e4cc5d22508018266d9c73a64cbcd61af25449490a28762d8fa8f6c591e93cb15d15514d144785d113d134e0896321e03de28202cce8201cee8200cec8231ccb33c1027c952aac94b4a214d2582f205b396c2cf420447db12403ae91cc6b4c20d45e80d4c08d00e48c03ab065848b24111ca44648d52ea4022e62e288a3da88659a654486a639866580ecf44b92ac9510806ba46767210040de035302340881138bed6c2d35609692c441440e0a1f884a8d59a2c87a37e1bb0eca0c331c4792ac9510806b1590b3927e5233d7da10582cb516870b9041ea6e41e4a71922f4068b0e89837687271a88bb2fcc310e4ab254d288596a2d292554101c0018508d748ce984088c9020b018fd01f04c0759a6c752f05d8805083f049c9840d22d0ff91786e22223d10d50cc019f31f1401452dcbf75287596a2564a7bcc1618a1788ba16a15869665b9760587725596949000360817c088101764a885748ae6b4b48c134a892aa4800c204401a88d2260ff84ab62148d19e980c440911a417c14c264271e9425322bcb70de4a9552400ecb4a480017040b60440809b254428963ec2344900a01853097c2767a2c0d38812c4255966098071f624a1d6620143392ac9510ae913c102b81d1a18122665a5240004408079553ca7a42141f22f2c20232bca70bc112540f14c0881192a21784a08001acd752f050e8d177a843d62e51956080ae4a816278119410008f065a5240003b25442ba4472d2302aa4800d0e805662ef57e9f911b5407ebad122345d8843ce3b63fa483d080b620eb08474c4a327ca709c112540712c08811e0cb4a48000364a885748865a4601c87ae660e9c0feb10c063cc458822457cbb20d8ee92946cb54490d1e20c9669c3106f46742c9b25c9f07e4ab2d2920064a88516a2504070b83c3603609d50008500703a018794c0d006a06103a39482e66b5c43aee5312e4d9260dc9565a524008b4385c1e1b01703ca6c50de9191fb2dd2730540142104c4c272c61d24c8f25c100bc9565a524008b4385c1e1b01302ea8044086f48c8fda089e04744e43c80687402afd3f238ea80fd8eaeb5da89123e762924c1392acb4e6c0f011e08b59297d2a26659ac217036876b2b6a001bb0e488fa06ab0be57ac413a4391e07c9564ab4596a2d0440b4091f74074054034013ff3fd3fb1322c0b92acb54497d02204a422d292c96369e0d6887a201e4e0e05fca56bb00353c2003530114469b5531010643bf700f255969490e1f5091fa998bb55eafcd587e223e7de23a283d90601c9565a8b410fc5a08a341156c0054a8b4526a26e243b8f60815c3b0ad92969442a14b01181106a01a8117ad658124164813ec70b38b2bb060383b8e63d820533528954486e138360141f2aa8b4e28700005acd3600e0c052fb4147d600cf98f8a00a2940378ee39870335d20808c1b13cd4a255120b80501d668060c052143ae76271400724e2ba06036ac9510a614a189bc39078890bc9ef1d11ed1d3790ec958fa5cc7ce643583eec410259a944aa242f04d0cb2536b74541eb1de446b19c6f11ce2800106a512a890ac1b03c02826984aa9ad0e12003060290a610c69f28d88ef8f49f1888900ce318d60b95524020433528954484e05805681c50001e6d592a214c29431378720f11201d5d2038d10cbe13ad2d2304d21cba103462e07048d8037be7bac27009a9073db780e73ce7033851ec8f28af920887ae212303d523060c678cbc5e9820be019b564a88530a50c4de1c83c448075d4add70b0f60eacd0f2e0383a050343c2663d15f118785716d929692c2d14426b5f8c395b2d05bec0d6ab0d576bcf07959b803be79a143cb5b218c1d85a87402ad510201b3d7223e6f8234e68d79d2cd979239678e3ba5ef14d078638638276ca4be3c10890a3bf0d1de87096278a66f48c80f35aeec6d5749890acd4a2d04071dc9db9da9d99d89d7842c9175a372984088bd756bc251d48ec9d08811201d02d0c80574e00c180a5d29d1828e851c5cf8eb8ea9ce8e988b8e89cd9cca14b973953936e1c8a0896279b54a3a1102245d26b6e9703621f48a8030a38f15938d11138b1cf2a1c49c38cae570a7067022260a2188e6b4d4ae1512665ceb9984adfce55c0df4dec454de444d235bb9ba9184445c3f0ec4306cd4a2d512894101c9125caa1d0d28beb251e2215a26c00d628e91eae445eb216521e4e68c6846b56c8a43966e63924e1fb25442dc5184be850074c20a4d094720f11201d00c3c8d02b6de43a86402b7906571b9706da38e34a42c6046235ba4c402830206e1464ab4510c612fa684c6bf15b2d05beb6b590501e5b4ac08c02ce2807c8321652b540343a015bcb42b870c3452367365363361282a2d15afa5a8464a884484b43a8ed7021c2b64ab4630b5d35b1a92192db588421d5b8246b22161a1107c270448565b1b4a487902d40ac16c2cf5ac9c13ed59a6fc01b571bd242d90348086e835323551b74f238d4c842365a52562a8270a05ac9bb38d5831b43c97d3726a28e0069841a9a0db9a79a68da8d98d88c8404741f1d2ca5c498d9b364042114d78502e098372163687965a8b4a4a898c25f4101c0010d40087966b8100dc2b80c8d2c2883b602e07502c489840e9a06803a54320167a8302026cb544b4919970b68701ab347230581ecb4a4800879c090d2cd35a8da1e516a8944b184be98d7e2df6c82868ab007512321406acd0d380a3410d2b8de50eb4567e6e1a910b561500e05b3d0300c076760601c6905344aab254d22584e059464d81102006974070ba65cce59e91024a2122b60b8460392e044082393e16668b252d2cb5448619c83096189064983e01926044082193616668b254425e53496965aa24aaac94ba9559b82e8c04063c9e602a1d00acd412522aa90da69cd84eaccc66ccc4882a0659832f32d11195a58395949939929a8361fcd11e500ca85d00d62b39582d359eb699ca10223ed092740c3234114ca459aa156068dd32645253464ff190a284144b4c7cc74664a43b9a23c32a176800bb2d0a2675929695133c5700180134a636d8059aa0e08298c83053ab1022043462de6c2b9402451b30551484931262e43aa8698dd598c11a8040b0c54035899889879869ccd165a524000986ea24bec033807811025202680655c183420c2c2cc42d34596949004000fce016044091061260e57a19a892fb4809b3551499f3051e278ae028a3554a1255099d531818bf95cab56021b3f8336cc2ff00e6650e9292212500c38cd17e97d97c9b85f34596a892fa0580e044094809a38332962382b09b34596a352fa2f608b341c0a00c279a2635f8b41952bdda00c2b11c23268b2530211b50c8a212f25a4aa97d8c2098f6398594c20441a9a00b32e5ea6034d6c2cf5acaf318306105a0e424d103020f62994ba95554855ee4c02e8c1788369632ef00e3246a9952ed2eb1932e92e72ad00d72834cf171970a1adf2dd7616d96c82ad71852d53715a65a259e59af22cb0a01c674c20b8de16668c619d2c951097965a894aa8068a4f8924ae8813cc059ca87402aa1e02f0301253a96b25d4aaaa4a819660174c88c78c68838c5964818b058e58a212a22c32c12bf3704e68c619d2cb5129554730050086402f20308612e85d57a57606460a81f34630ce96da3ca01959ca17430019d15c800ec02cb692c21c6f08395b97080532a74829148491b3054c4950b410ea1930e82240d3b5b28315a814ab36b1781734630ce9a04e50c19165a5240700c00ac4d359eb590abdc7da12608a65548c92021ba61464fe4f0c195790cd165a524078c33a541389aa8a672860bea256404d0a28d5449e152849542cc3022f255a2fe53a646ca5dc367f0485559548be8bd822cd070aa68b2d29201c619d2a09c4d5453394305f512b2026a3531afc606a9d5321259e979000bbbf0a9ca9411668384334592a212f26045b3122b89e9841a84e01b3969ad845ec3016b024820162a34815094aa9f4c06a8392eae22912e6f61712558130853a53653256118ae25811020a734592a69442cb4a4800c28c916031fa0168a4f8924ae8813ca954db0150e805522107e0bc2562627501c1320141680253908ea2970070c222957a1499a83d9629128f28d059a27c4925744027a7943b015789d4a8a5443022c9510cdd940d120210b02e2587f34596949001851922c063f40220411d92a69442605449554728f600a010e805f831098098169c01c80a2c0e7d896546f500322223d05bca245b49d4b49917d47aa4543992a212f2cb512a852832817906ac006ea0201192a210220465aa2600b1016807c4402252aa5852aa59f017551a23ef3b85b45ac5a46992a212e2504fe580861e68b254420186e158110232d513005880b4408e50ea3d9bb286ba344805442180cc2706a0442f9a2c9542a212d201a8117ad6632b024858164813ec70b38b2bb0603534592a218c213b210bc234e298534b2d292005c0b0188168a4f8924ae8813ca6d80a87402af0ae89858c9d4a8038094e750035474018602a62b62c25627d7316853454453cd534a212da9ec842be5a079a201a293e2492ba2009d3ca1d80abc4ea5406d3895d0054329b63083e07592a212aa182827914113d25d56210700b8cd0627715b6b13a950460bcd164a88630836c85702c0625a5399389969490026107d34a2547300528a1900bc82b205a2002cab83003830aa8149531802801ab0a4b98b44de2a229e29a6334600a3943a9959294b6d1368a1b709653593487221544600b2a2671452652631472610b64a88596a25803c805a8e402a194a2075309652aa5852ea5900f889552f92e8a48a38a280706029da050a1903fde023900a8650094520b2544250282582b37896db800c19b49c25551184b22a049a2d552695d10059a2c9510cdd12081a8879a2cb4a4cd54527c4925744095c9540069a3668b25442cb512ccdc83216520f8267400d9cb4917a4fcd05480966ca530214a230078011c6c01b99b344ac8f1278aa8160740743a014998c4e0068a4049409e806843504eccc5fca4d24b245d62492365a8b520a3dd4040069434891c4e491490c90406478265362803bf547e9a2c9510ccd642cb512a3966a8a728108600d2813300947a8412713123b12f239660fb2d46afc5a0a31d0455452545a29371291352370151e05ccd9a2cb51694944aa09aa8d48a5199a081129a048a44007084300694099918804a2f421168988978968030033d7da8ad0425619231514954d5452cb512c00f089d9c252cc0c124e43acd4732d2928959ce5000cd4f0875988a9a2cb512ccdc832928ac9510b211e2254c943a86402cc53a0011c4c14e223630988842f65e9c
def w13 := ml_ 200 0x4001003c800010001002be801fffffffffffffffffff
def u13 := uo_ 94 0x18e356231c6b44638df886e1e40e2315a370f20df60dc3d0331c7f450d9010e01c341c080870e0702041c561c88507150722141c581c885868a4778915ad3122d1de24508b448de01091bbf8123d1e2247ac6c48f4c6891f8f1132f47e2486d3dc50c6b8f234e33763c86c8dea18e6ec31e6964463d2d8879a5b13c94ca2502654489d588913ab3122d5822452b044359691a61a2b5aa245ebbc4358d52f418d6354bd86358d52f818d65f46b06359831ae18d635cc206358d730a18d6364c486358da3161a4369221b0d28df0e21ac08b4632104486a8b49af262a0d86c07088361b01c21c3d8c0639b0106c1c26c431b0709b20c6c3703903462e197d8daab8648a344ee195a8cc73863fe344ee215b8d22b57710346ee22080daca457143874e704b89708a0fae112337fc231cff85005fb0a01bf81449842284312c508e268a1daad377181970d630d6884b49771a228d6581081a43fe29b988436871822145a1c601ad10c6fc82954294c2ab1ea1ba890cb8a3658d0da1c6065cab21ebcb28d4081e080408030c60806e9d7cad4811049ec218d32f79f185e8c427107
set_option maxRecDepth 100000 in
theorem c13 : cs_ 200 a13 v13 t13 w13 u13 = true := by decide +kernel
def a14 := (uw_ 474 13 0xd42c11245b56556732e996ccb2656df19952aca65332869b8495a6b32736e9d74d913261d33798eb2c453adcc95bcadd70090064a14bd16e9aac4ec03a55581be26480279918e926453216f391cd67d32098fcc7a63a52d1d1cc70b3f31b1d14c6a63248a0012dbd55f3180212ab988731732737a262c3a11d0172810639f5568e7873a39c98a96d9bc13146efaab1644de4989cc48062c586f537a662211f1cdaaac21f3105552aa661f30e986cc318a05bf5542d4873530b985378554edeb984ae157aac975ceac8579caa698431741465155ab8e6581047d0b391016d250359eb52ce9200c0192e24b3cc65983cc199da47a5e7b3aa60acf46f830197a130425084dc90400d2812e85780ce867381d4b34c2a981cc098aa16c980aded6201191cc318e6012ff97f10c9b50ce36e331865fa4685a591ec006aa50130e5c72d2fc0994bed6100385edad0d9b6d3c21882325f52f964a4be001ece561837b95480fe97b858d9ee0462bab4c585eda297b4bd5546aa228c8e55b94b7d61ab6787292f459c106014016401280a8e986ab979cbc8d1e752369cbc489c50f581aa84806456208cbc16ecd6c69c2d949ea52a5e3cbbe5dc6a564a8e4cb623920b28e457332ed64d2c558c0b866273789abe5c85502a7c9300395aaaf2881606354f01e47205c95cd2f642cc38f2e905a885a6fa68910248b64303ae2c3cea92ec1c713c97444865bfb144b0ad30975accc8dea9d54e30340fe7589752f6953613b28402155345ab5a4929082ca99974aa619c85f22481109bde69b668906486e75e594cba177eb512b88028228cf60b5cb9c89eb25002125977842020aac6d65eb1a2da106d52edc95c0adf25cc08154b33e9ade42568fb0c882e40f589adf8d492e59722e001285112e0af59bda40c5e485a5bd875a2d7b0dc9445bc6a62ee986247c2029d7c02ab6658711988d2bbb1c6acc8d4e0a95d01298886bc862f057c020d035ad2ca0826b45598b1116eebe4000b78c1f65140521bc481c40422eac60b50a95209104192c40636a103493adcc002af348a64015af128084849e2310000804400).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s14_0 := (ui_ 38 0x834c66ae4b1374122b5c6247bb10c6c3090a114fb5bfa60bb3c2a849c548a5080f8e9b969798).map (ng_ 0 u0)
def s14_1 := (ui_ 33 0x637e61667c0f867d4f4362648584814460421d0c01415e025f1b8c510008380934).map (ng_ 0 u1)
def s14_2 := (ui_ 55 0x8a6a8b75ac594d4c356581ae3a644f3b4e3d2e0777b3361e522d5c1c26aa292719223c1f25a37a7ba55887706f1a1ba61760738205711d).map (ng_ 0 u3)
def s14_3 := (ui_ 35 0x3d0b3b2e8401002009491d062c424b0482778675533c7944373f480e4036433e4e4f4c).map (ng_ 0 u4)
def s14_4 := (ui_ 68 0x2eb76213c5504ac62dc3c1ba8c786b0ac437380d7936345d1f59355710bd40322baa15b8ad0864b36d8d2fb1ae39860f116118261229164ea9abac230e1449c76ebe3f76).map (ng_ 0 u5)
def s14_5 := (ui_ 14 0x2c3826181160584a634e254f7876).map (ng_ 0 u6)
def s14_6 := (ui_ 3 0xa0205).map (ng_ 0 u7)
def s14_7 := (ui_ 1 0x7).map (ng_ 0 u8)
def s14_8 := (ui_ 3 0x90e06).map (ng_ 0 u9)
def s14_9 := (ui_ 1 0x7).map (ng_ 0 u11)
def s14_10 := (ui_ 5 0x403020100).map (ng_ 0 u12)
def s14_11 := (ui_ 94 0x580122561f213523413d1b00590708555d4b4c0c0620475257545b2453442613292b433f511a4e492d33341c380e325c402e1d0f1e152f124510314d3a482a30461137254217181427194f5a160d4a5036283c2c3e393b0a0b0403050902).map (ng_ 0 u13)
def v14 := (((((((((((s14_0 ++ s14_1) ++ s14_2) ++ s14_3) ++ s14_4) ++ s14_5) ++ s14_6) ++ s14_7) ++ s14_8) ++ s14_9) ++ s14_10) ++ s14_11)
def t14 := 0xf3fc200c1312c000c133ea081356c7c8304c3b25d40100f54c868302c8f1720c073e208073ddc88300c7b3bdd98200e1389506039960dbb10401cdf75e06038de89c90200697b8d06418e633a56359b6318b605976018271d43493533d69aef5a2a5d0e27b48aa49fa539007e178ba688cf118eb4544eacea5316baba721574a7467425c2d08cb9f39d3101cb711dcd820062b966e64100744c280c0343c400d131bc5345c5713c8f3cdba81f1d434b3d692ef5a2a5d22b0769caf2782400d0a9e228b8232e5ce553023a583932d1221e8992e7b89605c7567a974a83e5c3a7dbacd190dc89c780371a1231c7167123027a06499e61f88e8780f1d59e91598a5451fcd111abc9a0612e95038b87385006426b8b832817023c4788e2588615a1601c7567a2348aaf268ef52ed399e1507cb774bb7f4c1be9c091b431bd8e1ce21a06839c6318662f87657b759203f2800dea91914d13d389112b5489383d3098912e9092969637914f0e3088cff28cf332c7f40c2f16c3737c5f39c1bade50dd64003e21bb9ba9b988680622568ce1b8848215b78a79b69b5a58da4f2484b6736536307287564f8ee7f9b61d90d3c480a68a4970d843b53c93b092b6d616be585392a7b9462b84e1d88e7d8a63f9de09d5edd470d74cc01dc2ad55a2443d22e48890d6b66b281d2ece0a852d34120600328e98357109502d54d4cac9f3dc2b1c1373814f32c8635134f17078d34d2d1b482913ac9b22ccf3ccdb06c8702e51074a488b989146010b00e0184040b4956968e2025154594714334513f141200bc1b0ac9b35c175056568668228aa1ca18a089f879ce719be13996759170759f9beb113eb753ca18124a5ac35659e9bcb3b3393371012723471846638d6659ce5d91e05c91baa15abb346171f2616ac8900378acd44f4381fb1c6666623807876339c66f906638b6dd50ad5d1f309985ab2241eacbd344bac81d0cb44ec3c53c9390ed26e5c471959949f764e460d8ae5fb25040acbf7dc1856534105651821061392e0a4184e07956c8c1027902082387a081f9b2081f3c208233ba08233b208233aa082b04d908185f08410570e4104e5b4104e07b1f0308c6363a0611836c6c0c2305d8c8184e27b17030ace8820bc3762a06178d6dc41856594105e4f4105650410573a4104f554104efd8208d73041180ec4c0c1f4ea082339a0823852082386a0823aa20823a2a082378c1046ed820eea6820ddb6820cdb4820bdb2820adb08209dae8208dac8207daa8206d388205ce48204c748203c728202da88201d368200d348208da0b452526e52ca6583a0487b204e082607c7567aca5a6b49782ef52ea09492a1d39a22a3b1100f5249289196801a15141e160c3d1024261a61661260e23e060518289898198089797f97e8999c83ed152c82ec3d4102cdcc818eacf40f69a01d4925687aef594a0950d58f0524d118c1c14fe101c400125a09290226537b31668875362fb751192f528be44d4bdc0c0a2f5243b049c4a4bcce41b68a6e61e80f1d5dea774559f61e40b294129fab20ebc169a92688c600b67a1c400980fa964e0b41252043dd48bc4bbc8e470aed13312d2eb1d01801a15141e174a215149883c92f3701c1768a6e6408071d59e8715225987aef594a094ed58d34f31c24b4740601ebfd412563829bc20949e0a49a231815a8e573a0e80130b946f662a4e1d57197096f89396e9980605826d14e2c216824a409045b65b2a7a4c4c2005ae1ba480703da2a593826e640c3d6824a409074d484675c7567aca5a4bc177a97504a5e99d392a1251232d00342a283c45160b55102420c2d32d111f2cf11d2cd2cb2c92c7431900605b45373205a09290203f1d594a0987aef52f5625938295c21e0b3d4ba54092895a49a939d7337b316689698dab14b0cb044057e402bd6715d830ae48dab72b511b3201da29b99030f5a09290225949a8450e9b556624d0aab12af26e5969ac3562e5aaad2e601aab4b12fb4c69692000aa5a0d27f214c7954e42255242825769c6200a0d6c9a29b9902d050e9b5a53497c9b02430a646a1071ae4540bb255412926a0403c038ea1a59eb2984244c8249ed15a428faf177a2087a1b59ca5138a826ac950692943a6b48c888a080821e36347499364071a10d3d954a20a100515199a8061c436a090023e3455097ba333a48394f938a7442477c1d5366620861c91189ad64a874690a55f54299135242cb54b860a54a4d466728d952251e0051522e51a282b0545a007058618201d92929022a09aa1d31c8a8d499601c750d2ca6109132250924f68ad2143d449b0ee4805d9c35ac950e9a931c690a494a112228210f10d51d2167cad844a484604bd191c287182fc731dc4742a4d5d0cd987a0996141212510bcd43a845269296a7a00e8121cc210402903c0b100500700e14821f0321220b96e280d2a0e85800989268a8650834456b96b0050a50654d4082e841101853f9f95d1a1013213e93da8683d5bd64cb58daa78d5c83d0d81000130308519eb4242ea79220d9357430f66cc2d83a9dd8c4ea140b94e64ec6880276d052129d241c9c2a33a710210abc13797882108a2883ac8568a6d26b34128903a26922d38030818b9948da1c0b29ba673f0a084d0a1526a319662c523b0c0bc51cb1d000b14ca33a282bb1f422c1d852084e010531968910b1984c23fe369d0c8334380c4be4ed2e92d8a0ad0a9357433645f2aa080ac1f562515549314cc2d5820dc39842058802803c4d332b1438c64a74bca0aaf2d52ca009fa572712a803e400170a532517027eac9192f433c20d22e89962ac2462bb524070a10521528aa6616ab114293cad54ea4d3097a2c4680db060ba59d29bdd0913e52582092415672a471e55207c212a30e4532aa0842a5154cc2d582c352280b89ab14397c26d2352c1aa66100aa038994a2417a9d0e00c00e7e89d07271a430bd28435f60255cf84827e140215106ae45c33e50a9455330b55cb0947e762f8c04993ec188f4704767e140ba1528aa66168a156ac24b8ec5f07b90322d1a4f40e9d66551c8292143a8340ec210527c01c41ac32006a84108d080991484fd64a3e8dd4c7a0411aa1a8519ea094f21d41a07610806144662528449aba187a1d93185a8c435a2f299f822d33278c29456fe4ed187e114a74ce544efa2252378223021f804292854eb20c58a4d43b122b05004e100d80bad5c264482bf57cad944213a2857a82d89b2166e9c10f90ea1aa1b025ae03224fb10c8a0a47f0bcaa820909357430f50892941a6003ac08420a552c7d8da5872b0b60ea99a042933c60702b0bcc88ee0796141212510bcd43a84494fa00e810b6c21044d987b20414cc52d31b4d92f4c2cb948e5aa160580e200a220032ea97c910430d50b8b294ebc110b60ef9214a157805cb714000426087109b9622d7b89c4c4cd42247a83c57cd509a83470d92f5c8f0da2f14720861af71272ca5d5d134666c1dec26119d4416e84c94a240870620922de62076e10290191cc52d31b46f163b0c08e576800589466363e97986a584025d307456a33a07fc41f30d1c65541009cc13fa3125b610c8103d589454524c5ba49ae52d31b6269b3792f518c9130b2e5172eae896a7dc2d46a3f80e200a220fd803303c83f20012170f11c1c09631e45497d22e56841d45d9525e4c38f24870074524596989b1b779244bac1d85a6da3143cf328ab74fb80314a7d40e652840bb90cb942488f3274f98f89c1264bf92a7bc8b419b83da3d6244850e8293e15e5961aed248ec3585d64699216a10f4a14922fc57166a00065971913214b6c8100d14bad1fd6c96914313498a648508929052608faa94f91b4a72c16572b0d616e93411e614a10ac753ce3ca32c208f1c50a86f1040b2c2825128494424a5a95003a04873084100a40783a0195d042b5568911b878c479264008a107387845673018401a0ef9028f0ee8ed8ecb2869c6d0e3459a75c7540f56490236e40463050406c040ee22857106a88549a9552420804f1074c74473c73407a1155a5154cc2d02da88001e1cc2100f097806a72c6814313562873017c8d27241813a0c6b00e4783f9c73240a854a2a9985ab06e0714d02e0615ada2268f0385d835b21a0a13d03b194e18221528aa6616ac18831862e94127a7056037e8726f45444c94d57aae4dd9d4de097ba5c0d16c682b50c44db40707859d9129b91b742936a085242705e20a158b201ab155a51554ba58aaa662894127b0b6c10e54e899142404044d36636235e0624e44e9ad1ab02d86a1834572b1124786a4ac9084711620d509aba187a4c50e92941a3803acc87308414aa53e00ea840b042265f48d2a001c3534e04b0c50d30d28d18d0a9067c640f0b60e80ea668867466ce7614a19180463150a9d042c8090b60ea99332a21973121492d32a1821906c6a1504c580da95522a350892941b095049800e925242c08424768064c5c83a58732e55029911c81aff4140581afe41c057ea0a02bf105015f682802f8414157ba0a0098f028226340a0098b0281a6240a0098702812064140902a0a009850280260c0a00981028025fc0a0097d028025ec0a009790280280414012ee05004ba814013fa0a0097302832a2414152e205054b7814152da05054b58140550a0a009690280259c0a009650282258c0a009610280257c0a0095d028027e4140d2b605034ac814012ae05014088280a03414050120a049550280a01414050020a0095302
def w14 := ml_ 200 0x80084002480000000000000000040e001448220160001f8b2f
def u14 := uo_ 33 0x99862485be057d05aa057a05a7059a859785a1857485d7860886300558856984c68477856484d5852d85bc05bb04fe04b00455061d849919710d61566b062ac6e1e2182000e2156360e00c6b2b03443
set_option maxRecDepth 100000 in
theorem c14 : cs_ 200 a14 v14 t14 w14 u14 = true := by decide +kernel
def a15 := (uw_ 44 13 0x99a2ae5a2045d3b04cce664df0637aded60c4306f8aae17acab71d5aca0e541685d5acc56b4ab655ab11167a16c59f0ea87533311d41984e853301d3ccbd56811b22137bd9244f1).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s15_0 := (ui_ 2 0xae13).map (ng_ 0 u0)
def s15_1 := (ui_ 5 0x4b498a6264).map (ng_ 0 u1)
def s15_2 := (ui_ 3 0x771926).map (ng_ 0 u3)
def s15_3 := (ui_ 4 0x90e4b3b).map (ng_ 0 u4)
def s15_4 := (ui_ 1 0x10).map (ng_ 0 u5)
def s15_5 := (ui_ 3 0x34542d).map (ng_ 0 u13)
def s15_6 := (ui_ 33 0x161b080f0e0612001c0d11150c141f0b1007180a1d1a1702040103190920051e13).map (ng_ 0 u14)
def v15 := ((((((s15_0 ++ s15_1) ++ s15_2) ++ s15_3) ++ s15_4) ++ s15_5) ++ s15_6)
def t15 := 0xe0186e32558140715d500c0702c2481020063140c8301c148201c46800180e1b8a9520401c1302a0c070ed400c030dd380c0303c4b4c0401c4e8994a0401c4884e9008038c117a8c0803866104180e2745ca20200e0b4100e20448a102006094100e2c41c8300c2c805062644e8160981e1d41711a2d410803e00d0820002240030f27806038b115a0c03102164e810548a500c5085d03c4e89912a0389102c4688910a2043e8790ea1243882106a0c4e0080da114349b0d064301700e960a8502602d24110803c01a10470340ca0018061160a048200e02907a02408180a3f02c2e84018550b200418550a208268490603
set_option maxRecDepth 100000 in
theorem c15 : cf_ a15 v15 t15 30 = true := by decide +kernel
end E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2.H2 := by
  intro g
  show (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
    (g 4 5 6 = true ∧ g 9 10 11 = false) →
    (g 11 12 13 = false ∧ g 2 3 4 = false) →
    g 6 8 10 = false →
    g 5 7 9 = false →
    (∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true) ∨ (∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false) ∨ (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 4 ∧ B.card = 4) ∨ (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 5 ∧ B.card = 3)
  intro hpacket ha1 ha2 ha3 h6810 hq
  by_cases hm5 : ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true
  · exact Or.inl hm5
  by_cases hm6 : ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = false
  · exact Or.inr (Or.inl hm6)
  by_cases h44 : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 4 ∧ B.card = 4
  · exact Or.inr (Or.inr (Or.inl h44))
  by_cases h53 : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
        (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
        (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
      A.card = 5 ∧ B.card = 3
  · exact Or.inr (Or.inr (Or.inr h53))
  exfalso
  have hcm := E.hcm_ hm5 hm6
  have hcj := E.hcj_ h44 h53
  have h0 : ∀ c ∈ E.v0.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := by
    intro c hc; cases hc
  have p0 := E.ps_ (E.pc_ E.c0) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o0 := E.ss_ E.c0 p0 h0
  have h1 : ∀ c ∈ E.v1.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sB (B := E.s1_0) o0 (by decide +kernel)
  have p1 := E.ps_ (E.pc_ E.c1) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o1 := E.ss_ E.c1 p1 h1
  have h2 : ∀ c ∈ E.v2.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sB (B := E.s2_0) o0 (by decide +kernel)) (E.sB (B := E.s2_1) o1 (by decide +kernel))
  have p2 := E.ps_ (E.pc_ E.c2) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o2 := E.ss_ E.c2 p2 h2
  have h3 : ∀ c ∈ E.v3.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sB (B := E.s3_0) o0 (by decide +kernel)) (E.sB (B := E.s3_1) o1 (by decide +kernel))) (E.sB (B := E.s3_2) o2 (by decide +kernel))
  have p3 := E.ps_ (E.pc_ E.c3) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o3 := E.ss_ E.c3 p3 h3
  have h4 : ∀ c ∈ E.v4.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sB (B := E.s4_0) o1 (by decide +kernel)
  have p4 := E.ps_ (E.pc_ E.c4) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o4 := E.ss_ E.c4 p4 h4
  have h5 : ∀ c ∈ E.v5.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sB (B := E.s5_0) o1 (by decide +kernel)
  have p5 := E.ps_ (E.pc_ E.c5) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o5 := E.ss_ E.c5 p5 h5
  have h6 : ∀ c ∈ E.v6.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s6_0) o0 (by decide +kernel)) (E.sB (B := E.s6_1) o1 (by decide +kernel))) (E.sB (B := E.s6_2) o2 (by decide +kernel))) (E.sB (B := E.s6_3) o3 (by decide +kernel))) (E.sB (B := E.s6_4) o4 (by decide +kernel))) (E.sB (B := E.s6_5) o5 (by decide +kernel))
  have p6 := E.ps_ (E.pc_ E.c6) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o6 := E.ss_ E.c6 p6 h6
  have h7 : ∀ c ∈ E.v7.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s7_0) o0 (by decide +kernel)) (E.sB (B := E.s7_1) o1 (by decide +kernel))) (E.sB (B := E.s7_2) o2 (by decide +kernel))) (E.sB (B := E.s7_3) o3 (by decide +kernel))) (E.sB (B := E.s7_4) o4 (by decide +kernel))) (E.sB (B := E.s7_5) o5 (by decide +kernel))) (E.sB (B := E.s7_6) o6 (by decide +kernel))
  have p7 := E.ps_ (E.pc_ E.c7) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o7 := E.ss_ E.c7 p7 h7
  have h8 : ∀ c ∈ E.v8.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s8_0) o0 (by decide +kernel)) (E.sB (B := E.s8_1) o1 (by decide +kernel))) (E.sB (B := E.s8_2) o2 (by decide +kernel))) (E.sB (B := E.s8_3) o3 (by decide +kernel))) (E.sB (B := E.s8_4) o4 (by decide +kernel))) (E.sB (B := E.s8_5) o5 (by decide +kernel))) (E.sB (B := E.s8_6) o6 (by decide +kernel))) (E.sB (B := E.s8_7) o7 (by decide +kernel))
  have p8 := E.ps_ (E.pc_ E.c8) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o8 := E.ss_ E.c8 p8 h8
  have h9 : ∀ c ∈ E.v9.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s9_0) o0 (by decide +kernel)) (E.sB (B := E.s9_1) o1 (by decide +kernel))) (E.sB (B := E.s9_2) o2 (by decide +kernel))) (E.sB (B := E.s9_3) o3 (by decide +kernel))) (E.sB (B := E.s9_4) o4 (by decide +kernel))) (E.sB (B := E.s9_5) o5 (by decide +kernel))) (E.sB (B := E.s9_6) o6 (by decide +kernel))) (E.sB (B := E.s9_7) o7 (by decide +kernel))) (E.sB (B := E.s9_8) o8 (by decide +kernel))
  have p9 := E.ps_ (E.pc_ E.c9) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o9 := E.ss_ E.c9 p9 h9
  have h10 : ∀ c ∈ E.v10.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s10_0) o0 (by decide +kernel)) (E.sB (B := E.s10_1) o1 (by decide +kernel))) (E.sB (B := E.s10_2) o2 (by decide +kernel))) (E.sB (B := E.s10_3) o3 (by decide +kernel))) (E.sB (B := E.s10_4) o4 (by decide +kernel))) (E.sB (B := E.s10_5) o5 (by decide +kernel))) (E.sB (B := E.s10_6) o6 (by decide +kernel))) (E.sB (B := E.s10_7) o7 (by decide +kernel))) (E.sB (B := E.s10_8) o8 (by decide +kernel))) (E.sB (B := E.s10_9) o9 (by decide +kernel))
  have p10 := E.ps_ (E.pc_ E.c10) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o10 := E.ss_ E.c10 p10 h10
  have h11 : ∀ c ∈ E.v11.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s11_0) o0 (by decide +kernel)) (E.sB (B := E.s11_1) o1 (by decide +kernel))) (E.sB (B := E.s11_2) o2 (by decide +kernel))) (E.sB (B := E.s11_3) o3 (by decide +kernel))) (E.sB (B := E.s11_4) o4 (by decide +kernel))) (E.sB (B := E.s11_5) o5 (by decide +kernel))) (E.sB (B := E.s11_6) o6 (by decide +kernel))) (E.sB (B := E.s11_7) o7 (by decide +kernel))) (E.sB (B := E.s11_8) o9 (by decide +kernel))) (E.sB (B := E.s11_9) o10 (by decide +kernel))
  have p11 := E.ps_ (E.pc_ E.c11) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o11 := E.ss_ E.c11 p11 h11
  have h12 : ∀ c ∈ E.v12.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s12_0) o0 (by decide +kernel)) (E.sB (B := E.s12_1) o1 (by decide +kernel))) (E.sB (B := E.s12_2) o2 (by decide +kernel))) (E.sB (B := E.s12_3) o3 (by decide +kernel))) (E.sB (B := E.s12_4) o4 (by decide +kernel))) (E.sB (B := E.s12_5) o5 (by decide +kernel))) (E.sB (B := E.s12_6) o6 (by decide +kernel))) (E.sB (B := E.s12_7) o7 (by decide +kernel))) (E.sB (B := E.s12_8) o8 (by decide +kernel))) (E.sB (B := E.s12_9) o9 (by decide +kernel))) (E.sB (B := E.s12_10) o10 (by decide +kernel))) (E.sB (B := E.s12_11) o11 (by decide +kernel))
  have p12 := E.ps_ (E.pc_ E.c12) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o12 := E.ss_ E.c12 p12 h12
  have h13 : ∀ c ∈ E.v13.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s13_0) o0 (by decide +kernel)) (E.sB (B := E.s13_1) o1 (by decide +kernel))) (E.sB (B := E.s13_2) o2 (by decide +kernel))) (E.sB (B := E.s13_3) o3 (by decide +kernel))) (E.sB (B := E.s13_4) o4 (by decide +kernel))) (E.sB (B := E.s13_5) o5 (by decide +kernel))) (E.sB (B := E.s13_6) o6 (by decide +kernel))) (E.sB (B := E.s13_7) o7 (by decide +kernel))) (E.sB (B := E.s13_8) o8 (by decide +kernel))) (E.sB (B := E.s13_9) o9 (by decide +kernel))) (E.sB (B := E.s13_10) o10 (by decide +kernel))) (E.sB (B := E.s13_11) o11 (by decide +kernel))) (E.sB (B := E.s13_12) o12 (by decide +kernel))
  have p13 := E.ps_ (E.pc_ E.c13) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o13 := E.ss_ E.c13 p13 h13
  have h14 : ∀ c ∈ E.v14.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s14_0) o0 (by decide +kernel)) (E.sB (B := E.s14_1) o1 (by decide +kernel))) (E.sB (B := E.s14_2) o3 (by decide +kernel))) (E.sB (B := E.s14_3) o4 (by decide +kernel))) (E.sB (B := E.s14_4) o5 (by decide +kernel))) (E.sB (B := E.s14_5) o6 (by decide +kernel))) (E.sB (B := E.s14_6) o7 (by decide +kernel))) (E.sB (B := E.s14_7) o8 (by decide +kernel))) (E.sB (B := E.s14_8) o9 (by decide +kernel))) (E.sB (B := E.s14_9) o11 (by decide +kernel))) (E.sB (B := E.s14_10) o12 (by decide +kernel))) (E.sB (B := E.s14_11) o13 (by decide +kernel))
  have p14 := E.ps_ (E.pc_ E.c14) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o14 := E.ss_ E.c14 p14 h14
  have h15 : ∀ c ∈ E.v15.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s15_0) o0 (by decide +kernel)) (E.sB (B := E.s15_1) o1 (by decide +kernel))) (E.sB (B := E.s15_2) o3 (by decide +kernel))) (E.sB (B := E.s15_3) o4 (by decide +kernel))) (E.sB (B := E.s15_4) o5 (by decide +kernel))) (E.sB (B := E.s15_5) o13 (by decide +kernel))) (E.sB (B := E.s15_6) o14 (by decide +kernel))
  have p15 := E.ps_ (E.pf_ E.c15) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  exact E.fs_ E.c15 p15 h15
