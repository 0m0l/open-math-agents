import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2
import Mathlib.Data.Finset.Card
-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4.R1.H2.R2.H1
-- Credit: @sdphadke
-- Resolution-certificate proof (3392 rows, 17 sections)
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
  | 9 => clo_ [(vid 5 7 9 : Int)]
  | _ => clo_ [-(vid 2 3 4 : Int)]
theorem sa_ {g : Fin 16 → Fin 16 → Fin 16 → Bool} {i : Nat} (hi : i < 10)
    (h1 : g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false)
    (h2 : g 4 5 6 = true ∧ g 9 10 11 = false)
    (h3 : g 11 12 13 = false ∧ g 2 3 4 = false)
    (h6810 : g 6 8 10 = false)
    (hq : g 5 7 9 = true) :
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
  | 9, _ => exact key 5 7 9 (by decide) (by decide) true hq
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
    (hq : g 5 7 9 = true)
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
    (hq : g 5 7 9 = true)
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
def P0 := uw_ 256 19 0x32c656a595caa039542f52e976dd27e5d34310b970db2e595498bb7201b9533fb694b18ecb746c862fb6dd4318cd964db92ce58c8cb219cba992ea56ea5243aa6d964994c8a1952ba9009643baecb772e454b1e654232c84f2a55e5436dca8f72a4aa4c94a98aa921970ece61c2432a36432f752cd8c85ca90ddcb776ca1dd94add4b3dcb5572eb9950c3190c654228420f72dcdbb2db7652a864ea19743a98b975b30cae6195caa0fba9596a84dd886baa0ddb975b6ecf729ce53abdb76796eb72e1d54b12c8626ea21a18c96541dfba79f950fb5d465cc3421052a8618c41edb92a9647b9524c84199084a9549b93179d5265baf75426a6213faeae5aa3b521996eced085d4b94a974bd6cb7b69d6e4c1b5424ca637ad5364322ca94286202190d5cc1bb87076ec8b6a606e4335210aea87eea5ef6e597632bd6ed3b722dd4c4a9634ca42edd4c2990b9621772e0eea5da190dba97950857f9d119082a982730a4a10c365d45d752bdb7236e6343292edca9db9565ccb76dd5eda6774e95d5086dd417532b6ec9ee55054a186521372e95484254a1bb750752e0edc85ba90bdc75d0ca77fb6dba10adb989952d75d51dd393b9729d9757ae9ef6aa5db54bdaea5d5086e542dca9552c72a0ca76542c863bfb6eaa50ef6db8dc9890c8694c8299084cba890ca65508065d4375416ea817ae5d4321db742b952f6dd4a7f6dddb75d0c87ee95254b2154216a8437add6ff65b75209b9513fb2a76dd6a8435530836a62dbaa498435b750b721aee4bddca9774ea32a62654c39652bdb942550e6431aa9837b6eaedd4aba994fedc7952f2a10e6421aca9876ea8b72a2e5cbacba8
def P1 := uw_ 256 19 0x7b968eea51cc3a5a864f30c966191cc3268764d2ea8a1d52632a4a65414ca8a59504b2a08654eeca81d951dd49fa863730c6a5d4fbb29ddcb27b964eea4bcc3939872730c5a5d8a4bb129762d2ea4a5d4932a15d432b6865690c9d2195943272864650c9c21918432ae864dd0c8ba1956432aa864d50c9ee58b987192ea2dd947a190d4321750e0dd942653b596327b6a82594ce4c34965434ecaea59532a18653152ec925d51bb2929763330c7a1d50b2197ba948ca82a5d5232a1cf863b30a16e140cc381b8703b972b2e4e64b1ca9539b0c76e60d4310acb739d52694c844ba9854213752bdd50d32189532052a4258840b1906a95295304660cadd49dba9572c402a54a65cc2962150ca6d4c803210d5310d52a76dd4fdca99ba74952a4258874ba849540d2e60a54c2c329acb862a642d4c8531908a9322c642e4c85b9904a9326c640d0c8254b10a9625952465505cc3aca8765b949ee996daa15fb65b952dedd52d3b14edc73b6eb75d92d3a96edb7b8ea5b2e96ed4bdfeb5ea841a60c9dba8ddb877b8ecb21816c31ac983595262a60cdba95b721552a4a950ddc38fdca9bd6e8a14cad2a12dca3fb950e5946dba0887327daecb720e5ba8bba71990640c8415d41c9742f74e8b2e925ba95ed947b8e4dd5096dd35d762b2ca4ee594ed32cdba8595086e5caa1081742096ea8add52ff3aab97254ea8f2a5afdcbda972ae42132192f6cbadb75b6e4175d09e432b9642d972a98c4241908a954bb74d7729bee534eda814a876dcca6429bd972370cb6a550b9084ca954e6417fade6d325b9739952936151dd3809743b72caa590e7431dcba72ea86d50c7dcb25dba7
def P2 := uw_ 256 19 0x32c437b25ecb90b9710b52e8edc43e5cbb9721570e4614c952903a320ea843dd087ff5bdcb969b530b2e616d42ba621d0a84ee5c5e54a2da95db92aed506e3a16b751bd74bb218bc32128421d6ea97b724dcb2ada83dfdb698c83dba08953273065ea54dd4a9c3210950a8f5d4a4329365214c861a1909edb8eba8559747edd0a7e4c4a972bdb7532a1165c21ca92374e436e106dd25e97248620ee5cf53b15eb725b909e5c856dd268743770cbadd0a5b90a9720bdb68ff5d26549ffe74526213b69a7d4c69643fdaeb7f994f6badb642bd94d3729bf6dcd9642590c2761966e4aded96bb6e525c865b901ca65eea656d94adca95e7523b9536dd0f6e532cb949b94b7b21431905ea96574c932e5a5d324ecb6d52e9371526daa6cb64592c932152ff6bfdca4d9486a98c43aa1b7420bb70de5509cb20de74290620e18c054b24ea9472e41dd90caa18ba63254a633614c63aa1dc759d509b29914218997322ea436e54f6d2a6a964192a9b2952f5d3375311b5296ea11cb21cc964992a9b72977e546cb979d750fb6e365d3cc643b72a96e9d2dcb266531d530bed949db107ba76f74c87729ca9880d954b2a867b6ddcaa1ccba7f52a8dcc43db90a943172ca7bb72a64a19b532b6c876d50df65b854312c862594c9f6e59edcbfb975772e9ee5d7dcb97b97376ea5edd49dba979753f72e3dd4c3ba98fb96f76a1ce5439c9873730ff72daee5b3dcb67752d7aa1ae5431ca86b750c6ea1adcc31b986b530cb65d86cbb4c976192ec2e5da54bb2a976152ed321d96cbacc975952ea2a5d66c3acc875570ea2e1d6d432f9865beecb79d94f3b2bd7653aecb71d95dbb2da765
def P3 := uw_ 150 19 0xbaa05d9727b52ef25cbe5b96a98450a877b6c9ed90aba84d4c857b2a0b210f7632bb4ca769d7bb216a98377508d5042edb2dcb727fdafe594eff2a2dc96b6ec53aa58edcbfdc9859308ee14a7541deda85aec9fb69debb25fb75bb95176dda76bb5da967aa42bb2dce5cbadc7676ca476ddaf54bded87cea85a18846d3b5edc7b96a57ee96f6b97ba753b6e4fb69d6cb1dc965bd6a42150e6c219d754fb6a8b258efed3bda753b6cb3b5d6653acedb7b92a9b2a567652ccb95f2c8532e99b9083fedbd30876550aeda97dc858c642a0c854390fb7626a840e99495321ca942d52c6ae90c21081db956e642148434b212b982972c42e60a7edd4e862b6ea26a5d2feba698425db6e55041cb1899631d9087372a56cc1ea842eea43f2a60c2a14c8427b6e9ee15032995cb654a420329d932983dc973b90f3b7264c29fb752bfb6b3b2e7aa18a9640d6ea4dd4c2ee431ba65730a7a14c9d4b899854d5286edd0efbaa1a631
def P4 := uw_ 256 17 0x8037ba040c541804f6c080b21100ee10772a48045acd1204c88312403130a2975143160a09233a242381848278455c9831c14314a40e22052601ec148b1b418dd206cd030e3188a6005e00370831834183821a032c0507088c8051c5430a0acb5201d041b2006c401093118c064c946183043d1340ca20e490b188062a06a20030d00a998332516928ac866641c280c94019a0a0d06260d4201116088d0c3210c90c0a5e5800d982184fda809413d1320e090ad00030d0c290d143006e1053fa087d023114a4458d82c6142fe8818b0a069102c181644005bc056448b0871034500052c04cc68c074125a821d00be0b0f060014588c9005150306b229249900897912c052a0a490726098a200568516086180c6401918228cea808453c51281167064c74800058c02ca1c30734051c41d06124b00e283a2826d09325033424053432601b1034280185849a023187300098a030b06908198410c6029a03128089c184a0a6100638092c0053851631d10345251461e400131830a418c21d0c17600328405890649036908a980a9920a1ae0a4b580064619a0071400d18005586a101628109c0c520389018b00a64070603a103681931801cc04a3026500a2c00599d400115823843c101b800110d4e8019c00ed01f280e980058c031a0e1404b8006c21660017080d2805c402960f400130c05941c6001518038c09920ae005d0036801cc00ea00c700760005861aa0006580d240dc00343016485a803c401ca00
def P5 := uw_ 256 17 0xe8080115845450a302037862c08859814d603808838089ce2202710090b39041e0206807b02c064a06830d1401516582c0394054501843d84c1d4033644f12018a33802f53104053ca2a050700613704a4a21fc50969103228085606070c08796843a212d10b86500543d5a13b109c095e8241aa423450c0b2a32834292616028a3a04bd029ec4a030d02928092a032a074849a28031b2628462480c8507029e10024980a85192923034121a0c25100decd21683490951ca42e9217284a45644928063408cba40bc9829d10030a58a0b0e293414b0c9cb304006d0106f18c40515c989089883560883c0514801771c24145208528039468e08670c48e0f04908c7e540d5a061c2b20ab8a23302c6d04d60a5a7305e182d50312b02470c3296914b01aa3c08c3896144f122c00d28b9821d0b01746450de282f04301a60358007601c0f0e61823c1ea0219272e819d40de2064c283e809cb04c910416706347c00c32c6249838319c48c3a4604f0c8b0d38015300a190e812e409d542000da05197041c019c009e60a6d8840a3402292321802078049c686061180807bc020021e005b008d9912004cae260a8a40449800d6305815280a8c0c284311858a01b04022166264b4b05c29228700c87aa881c300d509e0a00c1c1221f514988b48343182d2228660ac8c522a2c2694934c0198812993104f0cd4865a5805e9169024d06564305e113768b0b013c8869007760d07042c14685610016a70180da0a448c
def P6 := uw_ 256 17 0x6254b051f201f102f95100d0a0406c0c168887b441c142c482c1145019d42cb2c1903324ae080aa33550958501542c1a146c19ea049b02caa1ac2a02a25a58412920c1302097d05a4d1325940641815143024e421670301688202ae0d1418862143c096e6c29209bb4466025e821a4512286811428d0902a4c8b0910528cc80606cd442c29b20c54301a18981825781693611c04df220e8c1400db889530a16ec09023b813505c80502fe814e5426809fe90113306460094c06920085b901dc9428907948cc892a08950702b261218a643952d02b624ca7184237222a4305cc4566c840f061603cb27040750f029482b872643872143700750716406c81cc97805803c83a5200f40076045e440ee44940c5c9530d14500ce0602be070c49a045603861b9041a18661506825c73044a90ccc102567c10545105ac1034b87195d88282921c426c48421e170c140b39c58405c811cb38e0b070c53105c4388a59c42d8510f121f810f0706838612e011701470dd182704b4e81930307018494801714470c0c391d0301c60073f8246428cb8219c50fe2022c0c018e20a302ac00a1c00bd80d6158104298b8818859c087e1c270c338a1a0207f70233604004fc00fe51a90316306a44a182a0c36402b3076283ac0008b69b04143112610e04813843a08bd00d704470514a98bc047d408038491910b210190c3409c44b0041eb0480d82184918a105b00030c874104258e108001780a1cc18d02632513790202a12
def P7 := uw_ 256 17 0x6a410d204690134802d4103a041d004e801cc03510074804e402ca00d8809c4035201a300399a1329139814a11150c129902dc834e416489909499682cb2b060434c11b28659072d83160cc8031dd430cda22413b109d812ed02b7d0630e0d8662c833618a71252112908438148f103df91051418e110440e0346c489fa5030e298711d89164c8400af84a3360462858a0b18c232c2460c640ca9a454f92075503a0a9846ac4198149b120e1462d29162ac3032781a3c30ae111f0a0f820fcd8c231276829f068408f601bb0d0d8196c0d96189b1a42042ec22b61c8b21455d405c582113b2a245c4846890069b08cd8516c0caf007b00eda01ec80f60c58083d888701838403f801fa00fc1a4f2c0872045418eca0614681a220127c07c0129812981a48f805a6c2006490c4a01c1861a94458310c31440320ce810198a4a953b0c1d410685850560a0b052185043d224e916519441a820cc110c600d0ea28618911116588a3944c00c1c914763046411da28b9145070c04574349be30188c6a2581621062c928c810a88852402563603b82092910a6082a44066361c20d108690400b48a29a022e0ca6c4537a00e224a2c2681974c8c14165a093f0324c19bb40031412b484323a6888544412862d021c125021715136831a120e6096ce0417020c16500576c41744203290710874414091cc48dac0831317028e101e99103103d3192e00f91480943c8a1e39802c5074c0530c1560064304a840106c1036
def P8 := uw_ 256 17 0x2b60b8707238351c1c4e09a706338299c12ce09d4863a429d212e9087c84d5421ea1b83097184ba226a910f48872c4e0e21c71f804dd025e8127c09b884bc424ea131d094e8497424ae121f09354495a243d1370493a24a7124b8921e49386492b2455921ac9c0e4d0725839261c988e4a4724a39219c92e14878a4e15270690e34bc064e8325c190f0c9c4643a322b19384c92a6435327059036ca076483b211d9681c9c0e590726839621ca90e4a8725239151c868e48c7226390b1cb04e4c2725139229c854e5217250b9425c912e4497214b9035cc06e5037241b910dc826e700f34079883c941e430f284790a3c849e40cf3017940bc905e442f20979f802bd014f80af1053a82c74153a0a5d050f42dc115e08a74452e229c514e18a1cc5156286b17038b41c560e298716238a91c528e286715e04a5c25389287494394a7065b806bc034e81a710d0e8687234e09a1c4d80e6a0734839a11cd0e1687077007b403d601e980f6207a903d281e8a0f4307a143d091ec04f5027a413d089e842f4037b007d403e901f440fa107d00bebd00cf8061e8330e1dc02ce81701cb40e5e00ee8076c03b881dc04ed0277700778039d01ce20e1d073823c071d038e41c708e39c09c0d4e01d7380799600ab00358016c0315014a8065402aa00d5011a804d4016a0056801b4013a042b010d8046c0c0e0507018380a1c030e044701238051c018e022700938029c042e006c8115404aa00d5002d8103c08a901548
def P9 := uw_ 256 17 0x28668646d6280b410144c146370a1b150d2266e9041981ac50d088751436a21ad10d3286e4435450491607018080b818548a60c682c458054a04a5032469541f4a426058244c241add0c2e145c0c594b15a22ad123c096918b4893b360020b6c05b7809a084ec892d82201915512504170341b2a0ae10d6093a05b514a1414d6682c941da9825a0840aec8862512044b562268a0ca64201832305179027081e01364a8ae9425d112c299b110305565a1219338287da0830332130a294103290d8923282140b0b0185815018f28263842d031f81602454580c381415449861438211819a385004bafb006446058906283f0880806c510a1885032a02a15e8410a382843f5a02d4291a1219864ac3244d92c8c940d180680534301b8a0719028063760a8522414509016b20b5b142d822e488cc0ac8389168400a268a858a89091b22837051b96164444c20aca285983643069c14b142a108b1106850d9c88ce045c41a83144aa103b205222eec21428b8d44041684234821bcb40e44a15129221ba05ad086f948062619858ea1925199430a19264a0afc8c1e0158a510325624548ca4a055d21b295196605f1080322e3114302a6448f2a4261992895920d19832209a88cc922512a1681374a2ce44a7221612b01a0a0a0684834419768648525cc82811ad0255188519287d1c1fa00f7005f8039d01ae80b7405e6031f01f8409f205d5027a8173409da04dd031e814f4097a05e8837141130a7012ce98266c1
def P10 := uw_ 217 17 0x230c348814a6591938d090d2c8909851241669e2058a13164404a0c9261a38211261a2200d34a30a2d801c909748022542c90094a966309914048d0452874403920188c0e4209430144a3824091a9e440218a18291c0c360c444656235318a95888506a780d2506751181a2a5a05a244c2ca4cb0808a18c128a50832600b15230a481460ca1360c3b1036099c8a10d0d2590750279813c092c418fe0878343ea01e6a19e82074201984058695038048580c2c121a08578c0be829e310fe007810d8062c0516440b006bc095f402fe027992a42618b0305448340c06059c5035a402288832aa4a284a62984c1a240b1805504022b00634b0600a8600c3b428a14b0294454601a0ca820e8cb09449da18a64c5a826f0154833a94302a52ac480293a0e2862329b00a8c2090ad2c16a1981a06b1127a813d411c325b904bb208301b40c645165e01391260d28a91300a2ef1042a28aca080cb28467549102e0848c68651da08e2a18c826a4536a097e14130a6b41200554ac10161118aa4296a22622b24f5014b21a98a03464a68432421c407c8481a13550c01837e482a9134c89aa460d240149812c11c147541815074c83b41476444121c202cf861028369863780ca950d0a6686334d81a5860
def P11 := uw_ 256 32 0x182411140226030a0684045420842c248a00e60008840c4c20842c140286022a0292024a0286030a08840d240284033480c0e84028a0312080a0e820e040944008840b0c80a0ca202c4031400464050c40b04a100614044c0212032640a06a2028042624282034602804261440c0564040a0626018a0126040a064604090661040a0742024a03120281032902a10311008840c6408840a2c18041624180412646840544004d00710c020a8a044c06240601060b00225020b0055004b48104690008500cb08140ca40232024a081408ac0025003b289031108030c8900126011a28502510082408d40216024a8880d480c8809480c0809a8040c0664020c8250800a100cb2a2030602a2031200624044c009100ab180110b18030a0d040304a508880b48060a0416028182608a8809480028102330232024608980a4818011681881088b08030e09004b00710026203068810e41006840524002700390a300d10283032106840464008840a6448c0524028a0306048a0612010d01510282034a01850131040c0724024c03240482064a040c0744024a03060462061200294030c20a02b2008840b2420842a2408840a4c20b02a1020b0291040306a1030c0264040a0706008980d080281021708810a6120b0311004c80708289021304a20612030a021600061005b10c815088d00e1004030625024a021604820626028a021602248310820982c08082408cc40a066208880b2800281024b0281024758804680008600da1830145060c05440026803180286021a08d00d1028102690602052600284026c28303110189016104880718018041684481074100294024c4030689020b02c1026403140209036100624050c8880d28010b013102030325018901130181016302a403140803088d020a03260203030d020302a5020a02c60183012501c201160a080d88002810227203028d01818160828203160008600ba60c0464020a02a600264030c0284032c04a4050c1850151028302510283026108030e810262030600226024a60c0524070804680203033100614050c185016102030361008b00c5008a80d08403048d020c8310848c06240b080c4800234024c488056800226021a1a20116020a0362008300cd018a0162028c034400066005a28302310285031102820266028c026406a00560018181508e0809480688046804d00710008b00a502620216020a0316018a011608880e28048807280aa00d20018301310a080d280183016108c00f400e2009a008880f08014a0116016201160282032601820166020d03110ac00d40010b0151020c03640403060d0e0808680ca00b20008b00b1008b00d10608056808880e48060805a8020a0346068805480183015101810169028c03240cc00b40018c016402880368028c031404880668048807480
def P12 := uw_ 256 32 0x805081b0231020b080508a902a803181804160c1828124848106490022a025202a8025808680a1820d0291002a4031408a40c140454050c08810a1518481608183010d048806580180110a5103016501814160468804580c0209a20028102534820526000a1009b28803580180110e100a100c70821084b322021601818122810901630201828a802a1020b02a10207088109612a2021602018360828103230401860a8401848a802a4030c0281020f081108b128a034200232020e280420d45840464008680c18600458840162011a1814124408060d0a0806083a080608ca18901510a01098309880c48020242a14080608aa2084285408940d0410981508c010a8302030351044a06120482054a024c03140180414a460105830881086908700e1004700710010b016108030a89048106290888096809500e100688051808880c680a020d82020b02610a010a0b08880e18014301310a080c680a020d0a08820e0a0602058a0082208c61418112822182908022a02462224300c20902c30624051400213020d20182a48a900d1000212030e08c40c0c0234030c4030631022443104046205060644050c2244240c48c0614002860262068404642820362008810863182412140264031480a0e0600282032608060a4ac080968008840a5440246214e2009600008300b90246030a409060b040146244081108870606044a40a056201424105450c0464062405840a200d60080c0f0402888212820b034104c205120c010a0b008810a13b040c4408a00f20080a08a6008820a322c203060c080aa80a200da00208429240a500d101884103408a80a1840c0714080a0a860008500b3148811280a14090c0881081748a0506008840c341484112420d0231028042264180410cc10a01660a880c48004c805181804124c203028b02810263008840a344b00710004a4044c2804230c40a0686048c064408090ca1008d00b1008a40a0c18a014604a0076004a40644040a04a608820e060605052104820706008580d0810d0161004a807080125010b08240d0c0161010b02290213081408cc0214032c481062300494044c00a10097006100570215020b201428a4180416140065004b01a1010b08240c4ce020816008a4090c20d02c1002a402542a08250828502310403066105420612008810a251848150810c4140c0292022652206120081108a524a032201824124408210817149011300281022b48206620e080988012a01160009100a708810a3108a40a4402a4024c08980c4818181248481048b0081208aa48206460c880a480602058606880528020a02d202084286420b02310b200c60002920246022502190282024e8810c49008840d0c20b025100282030e020702190146011a0684050c0446050a08840c540186011a0286024aa0809a80
def P13 := uw_ 256 32 0x870099008700a960a054202418212820902a308880a680080608a608030839008700d110c4120c20302b10180210a61884140c080308a5281821280283023122302c102084243460405a400125011920842a14a0c0d0400a440c0c80c0e240101816880811088d06120446049204460881083308820c32c900b1001424110c08810a23062204460053004d006300598d00d10060c051408d00b10008820a622604210c04a205062244290480a0aa2080a0e220028302151844140c1884110c0882092620a029600282022e08820c261604110c1244140c009200ae08820a2608c40d0408a40c0c2304300c0281026302830225223029100882086608820c46e4009c0008240cc41414124428a03220524061404c4061404a40614008060c8a04a80518280421340805089924142124022302190262021a0806089a480446841414112420c830180622050a209831082a083408208424642424205408840b1480c0e4400462041a026102070606050a2084310c40c059402084224c2084226410b01450c020a860308420342484212428302450161011501884122408a209062604300c2444300c08060a2a028202562084344480a0e420180110878b00e1002244300c08820a46008b00b10206032a80c0e1400684044c205831080486050a008500a708860a0a1884105440c06940408460540282026606880518221831082a403440401460a40282025a18241414182410541a04105408810a0740846604142411140216030a48a06220a840d0406240544080a0a26028a02460280436042830341008a80c1840a058608c40e0402804206c2804212ce04098408090e810062405142084342422502c1008840c2c0282031a0294022c08940a4408810827225034100285020b08a80b080884086cc840b040180414644250641048a0642080a0c26006880458068804684850621020d02a1026103050008500b9188811284a106110183011500881083518181148409064301a10143020142a244090741018841124089809480221021b10d0131020a831082804224c0262030a280423242828260828043284180410b468204160281034904a1064100a04086c1804106c0604046c08050a0b060a0452028a023280a0c8600805088b0281026508a80a4802980328280425244a407040028102350181011b225031100095008b088108650085009b0281021b008500ab283022500894090c08940c0c20d0321028903210a080d48068105410603052101828130818081648180413241804130c182816085090621048406640209825081814120c182815080145010b180415244890461008940a0c08050827181016500261020b0805084b202420cc249032100805082b082108e1a8409440483046108820c4a0482044e04490621008240c54080508b1
def P14 := uw_ 256 32 0x22203520282034a028203460282021e0182011e0142011e00a2009e0062005e0032003e002a003e0026003e0a010e8108810e8108210e8108110e8108810e2108110e050881081d0821081d0803081d02810361028103450281021d0221021d0181011d0121011d00a1009d0083009d0061005d0023003de2008e00e0808380d0808380b0808380c880838070804380688043805880438064804380548043803480238082c0e040a0c0834042c0704042c0644042c061406840454058404540624045405240454060c0454050c045406440434060c0434044c0434022c0384022c0344022c02c4022c0314022c02940324025402a40254030c0254028c0254022c025403440234030c0234028c0234024c0234012c019401c4015401a4015401640154018c0154012c0154018c0134014c013400ac00e4009c00e400ac00d4006c0074022a0382006a005602250381020d0381020b0381020702c102070321020702a102070311020702510107016101070151008d00e1008b00e1008700e1008700d1008700b1004700710069005500630055002b003500270035008c80e0808a80e0808980e0808380e08068805480628054806180548049805480438054802a80348029803480238034802c803183404201c2c04201c2884201c2824201c1884101c1284101c1824101c08c40e0408a40e0408940e0408340e04090c0e04088c0e04082c0e040a84081c0a24081c08a4081c06840544062405440614054404940544060c05440684041c0624041c04a4041c0464041c02a403440294034402340344028c0344022c034402c4031402c4030c02a4021c0264021c01c4011c01a4011c0164011c0074005c08860e0204260542028a0342022a0342021a03420286034202260342021603420072004e08070e0102850341028303410071004d0071004b00710047201428c450c0624010581508080508a398808680180414542450231008940b04482054608840e14020242894a0209860a02098a09840c44020c824182006288a18881418124814182024285418481418202420d410c814182006284a08240c94208432442804348448c054400246021a28043224200620ca041404ac202432141884121408060a62c01088b0409048b0c080b280602046608810f0100468051820843054080608b2064805180426044a8030d090081108a30812082e0223020d209028b0281028b0201828c808220d06283020d048c0464008c80d0860304890548062808820d4208820d0a04820742020302d1020d02510a010d810482070a028182308081208c6081208a61284104c8820f0208820e42064805280280420cc0464060c2802224668405240280424641802122660a052200162010e209829081802168204a4060c180210c604c4060c202220c6008700c9
def P15 := uw_ 256 32 0x2090343008910845082c08c48030c85008210a0d0821088d10c81608082c08a48018e808280c26048018c828181810a808980c28009100ad0281022d082108c50811080f022902078018e088208c2c040231020758204160023102458018c0a808810a45023102430161010d01a1010d0229024300a100cd0091008f4018682808180ca8081108a90281024d08980a28801888a80281030d02a1020d0031002fc800f800c200ba00a200ce00c2009e0062005e00c080b880c0808e80a0808e8088808e80608078804280788060804e80488063806080538022803c8028803a8028802e802880338028802780188017800c800f804240784040c0784040c04e4040c0654040c04d4020c03c4020c03a4020c02e4020c03940284035402240354020c0354020c02d4020c0334020c02b4020c027401840174010c017400c400f4008c00f40c020b82080a0b82080a08e2080a0836040a0782040a04e20602045604820456020a03c2020a03a2020a02e20302038a020a038a020a038602820256020a025602820236020a023601820156010a015601820136010a013600c200e6008a00e6008a00d6008a00b60c010b8108090b8108030b81080908e1080308e1082108550409078104030781040904e1040304e1020903c1020303a1020902e1020302e102030391020303890203038502210255030103830281038302030383008300f100c100e9008900e9008900e5008300e5008300d5008900e308018b80820182e0820183908201838882018382808180e8808280e4808180e4808880d4808280d4808180d4808880e2808180e28028803684084780440844e04280438842084388420243884201438842084384420243844208425442804234420843824201438242804301c2204301c2084301c2084281c2024281c2084241c2084221c2804211c2024209c2804205c2084205c2024205c2804203c2084203c180415441804141c1084141c1804121c1804111c1084111c1804109c1804105c1084105c1024105c1804103c08240f0408840e8408140e84080c0e8408840e4408240e4408140e4408840d4408840e2408140e2408840e1408240e1408840e0c08240e0c08140e0c08840c1c08240c1c08840a1c0a04091c0884091c0884089c0824089c0a04085c0884085c0824085c0a04083c0884083c0824083c0484054c0414054c0604051c0484051c0604045c0484045c0424045c0604043c0484043c02840364049806480061004f028403540284034c0284031c0224031c0284025c0224025c0284023c020c023c0184013c00a400dc00a400bc2802201e1802101e08820e8208120e8208060e8208820e4208120e2208060e2208820e1208060e1208120e0a08060e0a08820e060882081e0822081e0812081e0482041e0282036202820352
def P16 := uw_ 256 32 0x1604103440906a100292022a188411142c20216016101130409061304888610822303050148411140129011310a8130808a809180185011308c80b080a280c180a8808680205028b048a04520425040b6210541028a0226080a0f020180112858a10e01008c80c1828882068285034108300f1002824240c0485040b80b0a41020b02450114816080281033180a0e1202a2034200415040b0216022a044a0512208828680612044a08940c44181414440426050a4c20702018141124261021508c20b02020a829081a1015102084290c0a24090c0a280d082a102150084a0a12024a031220a82c0820842c0c2c203120022a03124c206120c820b020408448340185010b261031104088606840c06a400881082b08050a850628045842907010485070105200760040a04c6008840964422069201a201460020502330205022b42204c601488106840a065200219024340a072200281030b0894084c0881081b1814102c0481041b08810c154a2070201414102c421070501248150804a1040b20c82c08a080e8800494050c2828224808050a61026203122828250820a82608284825082804250c2848260820c8260860205460601054902804260c082108a59080e48030902610245031101888106842407440009100cb260830482828230828482308281028d0020d024308140a2c103014d020c8340814901310489054108030a850a02094601828121830502310483060901814110c080508c5281027101830149060805580c020c0e0c020a0e0a020a0e08820a0e0882090e0c02088e0a02088e0882088e0602060e0482060e040a060e0602050e0482050e0602048e0602044e0282030e020a030e0282024e0182014e0280420e4180410e4200620e2180210e2082208e2080608e2008600ea080508e1008500e9008300e5008500e3e0808580c88085801c80158042a0642022a0342022a02c2022a0292022a0306022a0286022a0216028a020e00aa00c600aa0096002a8023802a4023402a4022c01a4013401a4012c02a2025202a2030a02a2024a02a2021a02a2030602a2024602a2021602a2020e01a2011a01a2010e02a1021502a1021301a10107008700e1403058502024284c011a013218481308321025101804150c402440cc2890341020282a481414104c08140c4c00a400ec24902310080508a5082808d80821081b20883608202836080281031520d0341008810a0d8030c0d002810255a880868010c813082850261028142604189014302888320802a1024508210a45180114611144104c08810c4508810a29402462440221024d08110a07180c10a4180c1604042904070291022510a41604201830a81824160408110827049104078018a0a804910443029102071604114452204160022902450291024540a0546004310445
def P17 := uw_ 256 32 0x86209060882090e04a2040e281824480482044e20822c120432044620822c0a0413040d62205060280220c68820b420b080c28010a4140c08c40a0c280220a6aa00c60000a200d608540c0c2424210c0a020c2608030a850864090c60a0486060a04c20a240d0402224210ca500d10020222846180212860a0208661224110c2022288628022606008700b10283020d0431040d40a051604a20506060a05060283021501214110c2082242664205060048304192082222648a0512002820332209029501884104c288430146420416001830119202220a62082206608830845602056204a4051401444110c208431142084244c64405140ac00e400208222460882091608140c8c1882102a8090b210181814480132010e0093008d14241144088209461604104c1882104640a0496040a0616040b0541018a013201084150cc080b48054406140108413248d00a90000650059008300cd02830245028a0246020b0245209026302884300c028302232304280c04a20446040704191904140c1a04140c60c05840010701192082290620822a060a240c0ca080ca802230251018181128049805282884210c40186248029203062424300c008300b502070249004700590b040c0c028302191c04110c20822c060434050c0215024920822846088208360283024908640c0c028202362b0035000a440d042904300cc080a9802444280c14181148480446241608111812281118008b00d11802128a0884094c08060a52480466041006160a260821181488111826083018020b02512c10213008060a1a0206031a0213024908940a848810c8908280e88042806c802508301808860a12006500530285022301850149088508192c08310808860c0a2014340c040e060a224834080254030c2084262408810c613084205424842064284421140a8408641884106428842414188416041084145440844a24320825080261021520243604c0409a402a083108209035104084621440b068100886081a2084314440b0701008240a540a840854e040864020582508188414144084485440845054c0c0b040c0a0a82028a0232048c07040148410540242031a4084606406440514c0c09140408454444c40704008a4084c2848310808a40c44243031102484211488a0e0202a0420542884211428242114068204462448301808060a8a020b02310a0108870206025a009600aa224830181a0815080486042a88c0e04028842054281831080a840c1418441114c0c086404850641040c06c40c0c0944040b06410002500372824205440c05c400684051428a026202824241400850097208436040881084708a40a142814244408940a2428842124281421245080668080a0d220521061101a1011304084503440905610181414241610123040846a041a041034
def P18 := uw_ 256 32 0x208429140882083a14241214445062108820c46048407440282420c42424224420a4224420b02250a480d0808820a4602424221428503210a020c8602804245420a42214c84094403080368008240d1418041254401468244810465044a06060480444a4480460a48810e11024142244682048a0280425142804264480c0d4402082285248044434c420b02020a42904280420b460a05120248420342804303428042234622051208c20d020a080968018901150682051200416044a0416050a224828180482051a2248290820842c4406010427020502271801102706010487040b043102050287020302870494064420a02660600448a414a012602804243420843224a01088b0a820d0201c10115022502910c0c098402058290826203120a420d02014841034208428342084303464205120280424a420142a4408a10807010b01490141011702810307048104471801101708050887184412146080598008a4091404a1040722842814222428141084126460505410c0a0982040845424026103114018524840184a4800a200ce101814c8201830c808120a46180210b218011093301822480a480c1820942c0412501c1060a05820062404542804216418181308082208d20252030680a0d8200426041a008700a520842254281822480822084e1802126208030a150822096218021162081208ca024a0306c010c830401860c8401848c824182248281024b0a010e03020183248201228a26010529028182508483044904030691020302c500452050620c42504203026502028264860904610180216121802160a2802260a280226121802121610b01250c880b0804830701048306210221425043018250804b0065028023282280221162802268252206060c500b100d080a28050c06140c880868020c4240c1824140cb080868040304b102484220c08220c86e080928020c4300c0a140c0cc02098a000a100d9180214462444220c1802124a201228860a140d04081208b220c4310406120506080308b10231020d0803089520c4220c20a4300c18021246180110a308220a46141812481802160608180cc808120ca208980b08080308a9280222262804222c6820506044a0506018021126303023101224140c1114140c8820d220c020e820403050d0243023101884120c280224461444120c2802224a68205420682050a0d080868000a200da2090325009140c0c50c04a40082208561304140ca020926018441504180214260a040c648a40e0402802206608030a89180210660a010c25280224260603042560c04c4060c04940060204661824110c22022826208222860c24084c0282032a248831082488212828902610201826880812088e40a04d201284112460a04a2048a060600a3009508030ca104a4054400282031620b02850
def P19 := uw_ 174 32 0x4940684280432441006141a480462840805089318041134480464840232030a24482818680442840806085a08060b0a08060b22200628620123011920062a2220062a122082284a2006261208060c4a022302496004528460045a042006228a1c08111820062c0a0602043a2204286422042c240c8408540c24085404c4050c08220d0a181415048880b180544062404024511430242094882094609480e080882094a09440e040082108930292030a50306210d080a480c840a440d040a440480450540822085a082108c90805085940244a144024521440144a44180112131802103a303026108840e440305026108820b060a840c4408820b0a0280430542024309408140cc4601050b0201430c4202430c408460a0a7040464018011261302422140414052c080608d20252030a08060ca24024491430242114302420548820d0605050621030502510102410d4202430542814230460044684180410d41814130410241454209429042804268418041514480464441804131450c06440480450a42084232408060c1aa0c0c4401814122440344824c020b220180110c9301422441230151010a81418308422241848121812281418086809181848111808260c0a08680d080826090a0a24091414241094c480b080042404d4401460c41424124420c8230860807180e02088a088c09440489062104030721040246094c440b0404804445404a404542024245448046054602068a0402440d440246054c020986028142504209425048030e050202428c4243022502094260414501310242421148880d1802024311420242914245032108820a4a0a440d04020a4211404a405142430321060905210449052104850521020b03210a020c8a060044854a020e0a0284036402024288c10a4188418041644180210ca280430a4401448a41804123460045824180414349420e02080c0b1400846090a
def P20 := uw_ 10 4 0x1904387652
def PA := [P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14, P15, P16, P17, P18, P19, P20]
def a0 := (uw_ 209 13 0xf1d78e3c6de34f1978c3c5de2cf1578a3c4de24f117883c3de1cf0d7863c2de14f097843c1de0cf057823c0de04f017803bfddfcefd77e3beddf4ef977c3bdddecef577a3bcdde4ef17783bbdddceed7763baddd4ee97743b9ddccee57723b8ddc4ee17703b7ddbcedd76e3b6ddb4ed976c3b5ddaced576a3b4dda4ed17683b3dd9cecd7663b2dd94ec97643b1dd8cec57623b0dd84ec17603afdd7cebd75e3aedd74eb975c3addd6ceb575a3acdd64eb17583abdd5cead7563aadd54ea97543a9dd4cea57523a8dd44ea17503a7dd3ce9d74e3a6dd34e9974c3a5dd2ce9574a3a4dd24e917483a3dd1ce8d7463a2dd14e897443a1dd0ce857423a0dd04e8174039fdcfce7d73e39edcf4e7973c39ddcece7573a39cdce4e7173839bdcdce6d73639adcd4e69734399dccce65732398dcc4e61730397dcbce5d72e396dcb4e5972c395dcad407a01501680d409a025006801403).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def v0 : List Nat := []
def t0 := 0x8684080867c0800674080066c0800664080065c0800654080064c0800644080063c0800634080062c0800624081061c0810614081060c081060408105fc08105f408105ec08105e408105dc08105d408105cc08005c408005bc08005b408005ac08085a4080859c0808594080858c0808584080057c0800574080056c0800564080055c0800554080054c0800544081053c0810534081052c0810524081051c0810514080050c080050408004fc08084f408084ec08004e408004dc08004d408004cc08004c408004bc08004b408004ac08104a4083049c0830494083048c0830484083047c0830474083046c0830464083045c0830454082044c0808444082043c0820434082042c0818424081841c0818414081840c08184040819fc0404fc02027d01013e0083810f603087a01043c80821e00410ee02067601033a80819d0040ce60206043900c09c40404e002026f01013700821b4040cd802066b01033500819a4040c0868018133808099804080865018204190060c0863018102188061cc202066001072f8083978041cba020a5c01052d80829680414b2020a5801052b80829580408aa02045401020294c0614a4020a51010528008193c040c9c02024d01010293006089602044a0102248081120040c8e0206460103228081910040c86020242010120808090004107e02003e01001e80800f004007602003a01001c80800e004086e02043601021a80810d004086602043201021880800c004005e02002e01031680818b0040c5602062a01031480800a004004e0200260100128080890040446020222010110808088004103e02081e01000e80800700400101b01800d008006404000a1801820b808185804042a0202140101098080848040422020210010507808103804041a02020c010505808282804141202
def w0 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u0 := uo_ 200 0x1e158069067852918e19e15c08b066fd7022c19e15848a066fd6122819e156089866555822619df55c89866ed5f22819bb55889865e51b0d419774683506525e414419137905106395e414419497204d0644da412218e569048865257710e18e55dc438644d400f818e55003e06524fe0e01949464350649d190d41913464350651d180d4194563447065156010819235804206515290f2194539c3686515170d4194345835064cd160d4191f4543506475140d4190744c35063c5130d418d944c35062b5e408e189379023861c5e408e185d790238624da406c185d3f80a8624d1901e187146407860551901e188f634198623ce7024188f45c07861b51701e188d45807861ad1601e186945407860351501e186745007860251301e1c6186b1007185f6bfc1c5f7d2ff07175f3bfc1c597c6ff0716df3bfa1c557c2fe87145efbfa1c497b2fe87115ebbfa1c437aefe06f4e303b41bef6faff06f462d3ae1bd1890e806f460b38a1c557530107145d3c041c3572f01070c5cac041bed6fb0106fa5bdc041c49742fe86fb5bebfa1bdb6eefe86f3dd309e7c4273c379f0f1ce0de7c10710379f029c30e17b958043852e4e010df3b7b80437c2de6010de7c02144373efe06f9dbdbf81be16f2fe06f65bbbf81bcd810e1870edcec001c27727000707dc8c001bdf6f30006f360009efb797ec37aedddfb0de5b9013bf7202796ff84f25f909e7b2d6bc3792cb58d0dcbac360836faafd820d9aaad608364b0f17d0d92c2e5e4364b0a1780d92c105cc364b009710d91c1e5dc3647001710dbcabf5dc3662ab5770d90aee13217fcb886c85fa2e01b1f7e4b806f2569ac01b49562b006cb556ac01b1d58026f2945400d98a3f50035ae8ad400d5aa275003792995290da4a434a435de8bd290d6aa2b4a4356689d290d96a3f4a435a68ad290d58a274a434a2b81160e21a0b46c387a8251b0df09e546c36c270d1b0def9e5468379a7851a0daf9c346836f2734fe0d989bb3f835ae69cfe0d5a9a33f834ee64cfe0d349913f8348e634fe0de59e146436966fd190d989bb4643792784e70da49bf39c35de6ace70d6a9a739c3502654e70de49e146036926fd180d979bb460363e6e5180d969bb39c35a669ce70d589a339c34ca644e70d2198d39c339ab80d40ce6a72324365a6ed170d8e9b945c339a8b04cacdda2c1b1b3728b0668d1408f28dd2c03382364990d328f526434863c4990d178ef26433c2374990cdf8d9264335635c990c8398e1a831ca00c550cf08270f8328a0343e0c2898e03c30a23c8020c288da0043
set_option maxRecDepth 100000 in
theorem c0 : cs_ 200 a0 v0 t0 w0 u0 = true := by decide +kernel
def a1 := (uw_ 327 13 0x128cf0256803a05d4ace47a20290409ce56666a05d09cc4a2669ac0d6f640f5bd30688f2565585928561463900218e0f001733bfaed0efc0023beac98c6ebb33be15909ca63631a958cac440e2021280c6817205c9dec17063320198c8ef4cd224fac9480256124f15802e21703bcbf5dfacfd57ea3f4dfa4fd17e83f3df9cfcd7e63f2df94fc97e43f1df8cfc57e23f0df84fc17e03efdf7cfbd7de3eedf74fb97dc3eddf6cfb57da3ecdf64fb17d83ebdf5cfad7d63eadf54fa97d43e9df4cfa57d23e8df44fa17d03e7df3cf9d7ce3e6df34f997cc3e5df2cf957ca3e4df24f917c83e3df1cf8d7c63e2df14f897c43e1df0cf857c23e0df04f817c03dfdefcf7d7be3dedef4f797bc3dddeecf757ba3dcdee4f717b83dbdedcf6d7b63daded4f697b43d9deccf657b23d8dec4f617b03d7debcf5d7ae3d6deb4f597ac3d5deacf557aa3d4dea4f517a83d3de9cf4d7a63d2de94f497a43d1de8cf457a23d0de84f417a03cfde7cf3d79e3cede74f3979c3cdde6cf3579a3ccde64f317983cbde5cf2d7963cade54f297943c9de4cf257923c8de44f2179018c4abe4e4271ac256004e2206ac68ef055e3bbac64eeccd178f800cc60c192aeaec8062b7978f127576203023c15700a60732ad9385666bb02701000ab54072ac9270ab0b182abac5c9beb24201126caac0720389268c5e43322a11dcc5c07026f1030c5a02f2aa95509ba4dca02d01a811400a02500e805401).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s1_0 := (ui_ 9 0x402b063f9b00389557).map (ng_ 0 u0)
def v1 := s1_0
def t1 := 0xa01000004602c012a34707c190e8085e0881e1782030141a0900088088c008d458048d08056080c05008001a09000900b8202c480512801a8c00c0ea891f14392b50a73d373c28313238a049fc9f4cc4f68c212291086201584e180a0001004220d04800440034602c7e4913c8512805c0c8169dcd04ea4e601c0374131389378f89b48f9e0d8487226b381b8a8280002001180b004c12003c921812f4cce0486a26919133988994c84c64c24be1c25d25b1d0803e180a000480048020460c0580247908900a0a896495c88343d00abb12b4213239188a4421880440406c30140009000900408c180b0048191e42209004aa7e0a16801951299289f0a87a24f1d1b0f034221d893815421310093492cac28040000102260581414001ba0f8879e1248d8382424739128e04c37138d848a3a1c02246706a2431b0301e180a0001004220d04800440034602c0125c2c0a170bc46c0348200ad05623f330d0a438c9064643111816180a0200800220d04800480206023d23b23920ebc46c508bae0f730170b08dcb45823523323122f22d00e8ac8a489c894ac44600d108a887c874a84364321e217215213350214148384220a0441e41a2828138384c25048503882c0c189041206184820703022050202203020020102001ff02001fd02021fb02001f902001f702001f502021f302021f102001ef020e1ed020e1eb02021e902021e702001e5020e1e3020e1e1020e1df020e000ee81810ed81010ec81000eb81030ea81030e981010e881010e781000e681010e581030e481030e381030e281030e181040e081040df81040de81040dd81040dc81040006dc0c200036a06043660404362040035e041035a04043560400352040c34e040c34a04043460404342040033e040433a04043360404332040c32e040c32a04103260410322040c31e040c31a04103160410312040030e040030a040c306041030204042fe04042fa04042f604002f204002ee040c2ea04042e604042e204002de04002da04042d604042d204002ce04002ca04042c604042c204042be040c2ba04042b604042b204042ae04002aa04002a604002a2040029e040029a040c2960400292040428e040028a04042860404282040427e040027a04002760400272040c26e040c26a040c2660400262040025e041025a04042560400252040424e040424a04042460404242040423e040423a040c2360410232040422e040422a04082260408222040821e040821a04082160408212040820e040820a040820604082020408fe02047e01023e80811f0040cf602047a01023c80811e00408ee02047601023a80811d00408e602047201023880801c00400de02006e01003680801b00400d602006a01033480801a00400ce02006601003280801900400c602006201023080811800408be02045e01022e80811700408b602045a01022c80811600408ae02045601022a8081950040ca6020452010228808114004089e02044e010226808113004109602
def w1 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffe107
def u1 := uo_ 191 0x1a88ad8d2ac1e641e0fb310a090040186a1fd11c418c008020061a83606d198d38881224a21b31332a0bbd0b190c598c116870e62e4261c378b10f870e62943a1c358a10e86fc62e3de1bf1880f206fbe203c81be5880f206fb62d3de1bd18b4f786fb61f3c81be3868fe06fb6183f61bcf874f506f86133ca1be1878f206f86173f61be1840fc86f7e0f3f21bd57e42733169d30dbfc5a74c36ff0f9c80dbfc4880436ff0f9ff0dbec3a73836fb099c90dbec3c72036fb021c30dd4c42800372f10a000dbec4280036fb0f1ff0dbec2e7ec36fb0a1fa0dbec207e4374f079f90dbdc1e7e4373afc84de5f909b8c5c6bc3673171af0d9cc406903672ff18d0d9bc5a6bc366f0f9a40db6c0463436c70118d0d9ac3a6a8366b099a50d9ac3c69036cef79980d9abde660366ae99900db0c02634366b0098d0db0bf8634366afe18d0dafc0063436670018d0dafbf66343666fd98d0daab906383662e418e0d98bfe6343662fd18d0d8bc5c60835bf171820d5ec5c60835bf101770d5ec405dc35f3019600d6ec5a6083577169820d6ec3e5dc35770f9770d6dc3a5f43573099780d6dc3c5dc35730f1770d5cc085c83572f796b0d5cba658c35eb009600d86b5e568360ed795a0d5cb5e568356afc9700d7dbc85a435aef21690d6bb90584356ae41610d5abfe58035aed21580d1dc5c52c346f0f1400d1bc084ec346ef79340d1bb5e48c3466f21320d23b904a83466e412a0d34bfe4a4348eff9290d19bfe4a434d2d21210d19b4848434cac691e0cf5c5a42433d70f8fe0d0abde3c833d2f78f20ce3bde3c83366f78f20cf4ba63a8338ee98ea0cf4c0239c342afe0e70cf4b5e3843366d78e10d0ab0c4683406c311a0cf4b0c46833d2c19190ce3b0646433d2bf9180cf4af445c342aba1160ce3ada454342ab29140cf4aca450338eb29140d0aab844c33d2ae1130d09c0039c3426bf1180cf3afc4603426bc9170d09ae645833ceb99160d09ad84543426b21140cf3ac8450338ab21140d09ab644c3386fc8f70cf2bc83c0335ef20f00cccbc83c033cae40e80ce1b903a0335ee40e80cf2bfe39c33cad20df0cd7b4837c33cabb8d50ce1aee35433caa00ca0ce1a80328335ea00ca0cf2afa4603386be9180cf2af045c33feb91160cf2ae445833cab59150ce1ad645433feb19140cf2ac64503386b19140cffab444c33caad1130ce1ab444c33c6948c70cd6a5231c33fab89160cf1ae245833fab11140cf1ac44503382b11140cfeab244c33c6ac9130cf0b1a3703
set_option maxRecDepth 100000 in
theorem c1 : cs_ 200 a1 v1 t1 w1 u1 = true := by decide +kernel
def a2 := (uw_ 941 13 0xe70129a0586c4bd22201060504bc2859a0186a7e10d830d0a140e607299fc9765090722f281c64ba2842da17924b907110c41c259f234141cfc050620d06bc35c1ad0d6119c8ccb975cb1f7c970bc867b33d4a0ab9533f409c0b2086228ae501c01ab042ae4c1be7de67a19f586650406f2e4986467c5b3940ca0467b813037604a7dd25bb3ce048b162cf30c59e4084678ae4604646501230c0cf47dc81110640227db25b2d981b859d20c408402067933c19de040b4b3ed30bc106b3033b06a99e101f25ab3bd7204a02b0119178f01e2442d29692b4880e914089e675597918c0804626772c2086000f6170208fb27d85b294040b04b401f910cb387d780e30b58584b33eb113968eb463eaae3cb3608167699d085e461339808c1b701b3ea2cb83527d35969668fa47d15a2ac54ce44602171f40b325002cc13fcf9e7ce2cb99c4b2c5950d42d90f9a1a7011036a0350193e630acf961a667619c178c66f67592c8cdc7ca80c13f834acea3e480f971c5943e42d10348c2a3e3868cb264b15960364cda03d3361f183441a12c930a4ac803c80b801cf8a0d831b9f1185066b3e1accc9fa0803e10038cd41a0243af1602c7c180a867d9d24fc80a2de99d059103f86789f619d2c819a602619c06bc04a02301006b403c1aac275bd808404019b807066a01b00c805c02a0130082580664330bc45e1b39cab04fa3e011dccd0bb1333c01cccd00606a00be00a1970cb06543281933df98cc3247be2c795796c70048019ef60047bc257af0a0030007ff9eeccca6643dd3ff8f727b83319570c6cbb32ad9989ffa1915838640f6e7b63da98d4f680572c716340767b303f13e49f0ce65b12c5088445f220ad0c9ee661069d0140740d25c6ad09656b8c5e0ae2c31e42d3302d04cbeb23226963168042c32f2c888bcbc0226112c1a27b2672ae288ba44a2c5b39003058a22e01f490c18e3d89ec002e45b03e13d81a04853d7962584c4ae3d72ca88f2bbf7fe01ed9c665d211833c9ea7ad612b389ff658861213d095a7ac2c3bfe9ff2b612422c848805865df10fd77a45a22cae25846b882561eacb0a43e27980596c07aa215961031a18c611160cf5218b5de2cfd614bbb32e3fe0cb618a0c49ea0f4ece15c3b084cb407a279196402aff77fb1089feaff40673080f4c188066861c30c65801cb380caecd35dd1599fe67a52c11284198cdf2c080c0f48b5f66f1e8d9a21850c22d789561830c12e18b004aa32b195567c4583d12ee4ca8b133d080196407a032999496ba0793cf832d67a57f3cf3fc9fe279d278832887a1815ae3375678b020649944afc48359d9e700ac57d21e337082e6507f810a819040b59d2e140284f00059084c9e57c214ae10904b390c0336d6f2b830bf85f99b4fef3273fb99b264d7f6bfb1fd6b8259c3fa8952fe97f43f9cf36fe623c00c4c6064c063ac7c85064b2bd815400a79a3251925fca4202bd2c7882c48159b8318f32b0658900e1702b053cc2c11770b5b594ad69fc843b3242c7565041f21d10e48700c50be81e093a41500513bcaf25782bbad64f2e4ee0be3f8d76ec1f2bb2ed88ae796323aec09c0b2631798e49c44040bdb0797004ed213920086e47f58895d5fc479520a2c416b00013ca007d638b7f01b831166cb5706190789d84a22ab2df8f26b563c91e4583a5572ba1124ae6cd82ac91509c64df60e158c0264e15879074c8c47e27593a96fa40a03b83096305680bd2d559ae6455be191176a5627f0939c0a64a32b900d806ab0e3c81158ae278f2b390d8890b54321990895078e2049e342f257001a10d5fc01787efbf7884c4472aa11f40ec00920980cc94e0c13c62c9cac24a6038907161a6415a9990093855523e2c641804122b782fcf16032252906c01afdd05f0030f140bd31fb351618b1758dbf7166a55a05e1094adc78920882ec934fdb66b13a481ab1a2b695b0868fda20818f884847b3c41290c7ab3402a05dd616b253c398f28084e803a927c8100730019e1880656b2b2bf6480ab030022d48f0a40723d18ecad4cd50bb2c0481e4332011e11612b0031d10380046313c19e08c5c569203306dfb0b24000501c80040c22a939080207031681c81744dc2af937680d400a01d006805408).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s2_0 := (ui_ 63 0x190c56277111d98914b92135e6a97104c856714be933cab2e429c8f0223c1a91a193d00958dbdc33944379a29202b2a28992d173a943f4140609b1b381857).map (ng_ 0 u0)
def s2_1 := (ui_ 44 0xd3310159a9764a46d67a6705f6b8f4b5bb872b96558551dbc7a51565777b27f7bbd7c5475bbbabe76534c59).map (ng_ 0 u1)
def v2 := (s2_0 ++ s2_1)
def t2 := 0x112f8968958dca188b889424b291100010130bca18a38a288482c8f0b02b7ac80090149278b04038a90ba92401ce1e89768d4b1543d3112008000b280112121c01d2b9d5c444c3112473150f080209044400040aa2002c2728628e28a2120b23c2c0e0c0904e5d1b5d551ac70462407ea6ea25074f00644e9a24312d38e964c1000010c4cf0008919be92ae3e9260b89758704000044be6617000c90490c9c121c01d118b0ae111158dd9304cd6437a301022200041201b28628e28a2120b23c2c3407024d4351404ec73c5a5a401db9d1c018d170b44c4c76c5ac3e61a91bd020082220000c1728e28a2120b238d4280e7b4850c3c2c35167978c4686704897d1bc704b34b9a350f937ee8a7d6466e862de4e100400088830b2b401328e28a2120b238d4283a0b9fb9eb9d8e7b483952984850c3c2c3509d8b489b9678569277392f189cdc038a962ae6a34a2e799b98a0bb978031a2e3969898d0b6083d3382438259a46ae5637ee5246633a5bc34200822248000551001651c51442416471a8501cf6904850c3c2c3509d8b48d29a097d1bc604828dae4e8d62d31081627a01c68b862600cb5968895b9296aa3490280cb25a630c104010444000400ca38a288482c8e350a039ed2090a1878586a2cb2f188d09e1c12c92357a0df9189198b7953e46b2721469260a120004441059418044e41671b032f771f2594596f03115db0dc2ff2a3f994da2922910c415901e6309189085fe21cb1cd0d52e2cccdadc742d8a623847c6dc640f999e2e03c3285d5f24a2e2a7871371100603e82028a8b87a205018002ca040c2a229bcdc6d138965b017a3d46c8f12e6e1ae16e12e0e2a2747057037016ff6fd6fb6f96f73112200165e217139a8a7022f8bba33b7aa88019023297eb799f005ba11750ed03e60e0744636f16ef23f0cd2e6400004011481c48195dda14a13eeb11d0c00165e217139a1e45374b805dd19d4402c81195b9cbf43a4177c3c0031da03ee56e31a026e115148261185b7c1c01143b22eadba98463381d0240008020d5520712065452e80238a623a1a5976db6cbe11041410140611100010b2f10b88615035779b8da1050f1481c4ae8a583f8c0c39456909163809545ddb5cb464016402630b1413e36a925941b4c5d5b45b3d208ba8c261200d87986a0897496ce4cc8e98be786cd0560e60a8225d25b050401088965000d515a954b464710b88e5e017729038302f61c247495d145568ba02c328a900c98655859879869f0a02ea6128225d25b2900020081439a396520722841c5049400d80b65b648f0e89044945b152cac3cc35e43327206040108896524003885c472f00bb9481c1817b0e123a4ae8a180032619561660e60a7c280ba984a0897496c84000802120c072ca40e450838a092801b012c3f05c8b682481e078d8e2ec1cc15e4332720500020080c240522a8b2b864dc5930345706151fcca6f371b420a1e02ebdc9c4b2d82ff02605f10b88d58429039b15601a2bb6c324360a28852e835f86c9c96bd700e3909b5d9c28035ba5d2d7288a32a94dadc41cd889e28289a9a458aa0002008595481c1aa9014b14c47472471d1443675a8030ca2a617b59b588caeaf25310744f360a0a26a6880100424001481c3023719560220e581416ad7e26844daac5c6c1b31b1291170600008597885c46a9cb451489c81a66490c4fd3c1aa4e01ba36452e83b9c03b24862e2d0bbb53b52bf1a8c5d5a8530d3e7c17344b69d230884c4030cba6d12511da64cc906058697447050600010042cbc42e2354e68e5948a95a5449da4c715a442b4688a520e09adfc505f43c4033473a1748684488a3c6d1ed1a47e26a5cc33540301000222142ca0420c30a852357bcdc6d221b218c24624220a1e0c17f938965b0b612900f104d0d1687e406d125be402d0e02a324628068b415b00afd0a20260f2889706a594110fc5c55298871480d06a26812390c0a12018042ca0020268c7bde6e3684143c0c2a33f92ba28a4ca581f9fc8462e6560bd15a580ec1b05c0f87627237231bc000cc019528b3e97a927a1e9810e472440cf6cf2cee5facea7c437281d965020021d8c69316732f3300c8c39100036c645278655a5a3e190a0862b54372276716b0d9201030883cb43566f5133697d8037aa7a6cd65a0f022b36b09791395895a957b3491485020080387003201300aa2e240004556604332a72552d1904b4aa4f037202a07f90b8f04894e477e77a2c0002165242bb3021992a968c825a2563728622e2250164c4bd4600ca5400042ca5815acc9e1893b22e18de00273848a48602ee0f7c4cc6ec0393900619527a0aaf999c749060582f36656635f0383116924960be414180424165000ad31203ce1228e492197da79242c2700f27238e00cc019523a17a169310ac44504293e104212eb2db42d66100e18010c182c8ee2d0300056a452fb65f1c942b260e39404446e7c4290e06011169248b880ad717c8e18e88c58430884bc6ec8ac98266b21bd150a00018594ae821670ff79b8da1050f1585815a5cc2f480830a8520c329607e2f7350938b498507e1281301c328a94a2822cba17303c4e4bd493d07d8420e00d788bcc1d41b24d0b55de84e832cb6772cb42132ca1382800b285018482ba0884a0dc316030a404afef371b420a1e2a148307e7f2119386027a8800e4e44c5084bcc4d595d07cb6d8420e00d788bcc1d41b24d0b54965de5da832d665535004b2d084ca6ca2d6431e795eb27bb030b88172c5e1c35108b472782a70a2ca0024030808699345a44780f05c607258bc9a56a140d85a64a600cc019528b24b238d4411b89a9f682010005c42549690296a83800280c021650c7f05692717d7e0077043a621792e391504c93492c93d0557c16264001406020b2810ae9016f371b420a1e06150a418651f801b13219788bc971c8282649a4965de5da48e57e9c63f63d63b2500010b2cf0569271752c350b4e3963700619454c1140f249201238a010913c81a3040b13d4400b2e238625600c68065c412f31a8df807084e4bac4d48008b1c8e564f4231050800008080624e380021c0ec272124c9a6601302c8090222c6614b302dad820681200c7802450e3162f217a1110401000100021c2124c2062d09dc5660250484d5a19c27e84027a4c52c4e2821300673e25623790cc9c88c000046871d005d20c100a000100c0200e004380d909260a2b0cc921b5006fec3c47a35e0b240c15572973951d08020a20a404e211b73310712525c6356701e53a339d7d2e086587ce6d87485ccc184440008080100087084930e86d48c143308f8484d5a09c27e112855b028115356f01317061b1130cb40d9d5c2ae4a1408000180804c848909a8011817b0a2b0d4412c2e47a2065ce8125c280e02c031e1af0590aab94a8e80510126dc3f790884ed44a4b8ce02fa43e3c2a13b73b329f3b13a14e9d69d79b00020085c280e212004504fda080a7017d21f1e2019508037429d1d361516040d14f888c7478c52584d84471428281000030115847a2065ce1c310008c050018f0d782c8555cac1e5474306828809c1636e1fbc8442c122525c629654643e2f277643643a77280243275675242e5e00080200093f680a59518bc90da808543018444b28002008023416e800891396c40e02dff89f8449232d96c09088196f9009bd95c91d89480760121c0100e801a608970be6076052a020208880018d040e4e089d82b957301b0082e9c51812993fd0802abf12092291f9218d1650611108000100193f2d910323b00118341382276080cfe4b8459d6c2525be5ba7fe246242842070e048c4962f007a221110aff8e28c08b18fc9179a8824a64176fe9fe82aa412db23f5fb1273953a0605000fec3c47a0b240c8ec24180004040008c1384fc2256cb6040c80c8048ecfe480221022208240300038ac090eb761256431841ab0b682c8f0449607f0fe58694bcd4721a8a030227626e6c065300574408c1701df9602d24f458cfc401abd321f1bb0fdc2640b26278abf27448000301010121370657e16927a5ae2c600230304409da180582e03960800010444008c07024103f5370c38c28d09f98a690984beeb45f515000401048060909b832980008c1f9602d31026227a7c2421636b0a800200806111121370652761120046001df313d3f7169be27e081fa8c38c28d09f9af7b097b4716b80b78030802090001acd37616d0591e2b0671c04e694242c3509db50a06c1370653002605af2890845e96001181e71f95eb1632d73f1006b5470c8144d4255f795b909ac6508863c3580196b3ef1352104810968b891caf4954af3af29ae848001044418224008c0685a4b83b66e440419400c9a9699f691b8a1391c32d112b047a1650004010480211106090575617eec2da0b23c2c026d426e0ca6059e58a8422f5e32cb0e178c414c44901001186713869cb04874704b353cbc246abbe7d637ebba03eed84003ff1f87e576510592466f416f2313e7006f95642e27d28e8058e26a2d6080004040093c122cb001183935d75d5169885d35d12c97a1189f38037cab25cf3e319402c73e13c70430e30629a400408111040000821ab0ab7616d0591e16210226e6ad972c63d5824ac8631618008a03b0ad985c7ba58a7b601ee4ae3968c8864e090abf5c55c35c1006f7c13b713100020081bc3270484e88c00228661700f223d9262dfac85bc6f4f5c4cc5c20444100024010a30edd85b41647822558580cc008a161ab049590c6046cc2e3dd2c53db4f2116f40f80e79c0192102b3856e500800010008a1985c0bd187401c888bd6ecf656e55c25e4c36d590b78de9eb8998c96508020000422219ab09b7616d0591e160008a161ab049590c6036cc2e1012c1089422b6e00c90ce218f5488d6d4f84a10041110612000040022866170271c091187457e226600f107f1f96cd942c2058690ca6000eb8834b001d30b4456b62643d3590978de8dd89997010013cc022d5af5ad4e1e8ad5ad4a18f3caf569ca1c40015c41a58261688acc8b4ab20a080000800448244f18979e6b002820000200112370c18c89318079a16107a010184473824b85a35a159f60099832ac0dd9f82034267ebe2731608021e844418480215d000892c01f0801a00438301c102ce95d898f2448432ab31912b9181b910105800302a0393116b1e759b3cb2b76b097913acc95895aacb9579416548a4ab4d808444968aca2308db267c08083d090000411106010449213226e082c000460f24194c1105661c01526278e2d6b2200d14ac7ac6ac59589e29578979211155ab127867c58722358543113b582c20087a11100030080045024556b06b0260241068c2834ad04019591605812d12b2a93c11b93bf17112abf9de9c88c200802111003d0068010e0e2be94dabdb486d55e4d844650663513460792bb8959539e05a4740810222000a0201800467ac3b092b218c246242aea74aae60e0c0503812270d389a909264d3301382605b11529108c6840d7138f12956f38114b380be95190fba078776ada542772ad651676e00dda9d394f9d9ab494e9d0ec4025d79d68dba3a1d21b17921939f3ab3a9217080820f39956729b3a721b070811100020080c0022dd61d849590c61231210909a870849307134cc03603ba50a2b2803e600d10bf03aa31eac62ba25bd070151240f29d1ab09d091840b8391cf90a9ce840d5f55d00943236eab673642e7c1015d089ccaac94db486d4d8484c058200800060a6ec722aae00eaa80f461b51972155530fd0aa145505018000455154f271049a8175cb82a87d5454d12739500fcc01a755d00f201d4b0fda92a8e361443a949552a28282107836b931815514c8380121749838d3602ce9043d0200802000700043842669984a130484d43f763910a3386a4507162ca0dc1b21a03dc4968c802c80902ba71e980716c0f211a070e42601c03f83c0bfa085c66e0c7f4cdc78a8674060002008004384248986900362f854117f1b31707800100400228667d0d59c14fc1c47908d026d1708020200400030484d40b21a0021c21247ca5c501405e03b33e8d24a543f4328063c35e0a2155507a1013a6d17020401004000010e1a953d0909a8064340f9407042669982264a13027760a08090ba4c3e0e34d82fe0b207478b408d905c8253b3c29c8686cd4dc6c4bde81004010000c06ca059411bb000870d49c587042669984a130484d4519c4e1a721120f06d04dc4968c803c80900d2574a4d30a6a0cae1cd85821353301601aa0d73d63fa3c481d066c64cede800040100087084a50519c70afc53120b383411e045e80004010b2800871284c1467297a968cf3d623cfea95a40e83363262c0802000200c121350021c2124c20240348655814089928346aa801b1196cd594fc29120b1b31e0800010040da09a110010e10923e52e280909a8a199f4356702951932930653d6416585295277e0f04000080206d41e0021c21247ca5c50260909a8a00bae007e0667d2928b8a548c3a06526244581577e19791010101000030484d506968c80da380021c21334cc113250982820242e81a549a61f02fc32b6030e5161f8416823c0686cc6c4a44a888820200006010a0424484d40080f58761256431848c485c84126a05d00c786bc1642ab812a0cf8288fd420004010b2a918b0dfc137e078fa3a200341c0c080202844401ec161c11068360604038003541810535a09d479469a059c7fc3f9f101e45d4854001ed853b7d207541bca98475bba8f9ba9b98029554a13c93a803624b391d4402108091b2852e3b034c23615a1af8a9944a3118000c0a0b0308823a484009b0e0c003d18403a28951d155a36a326de50ebe26088688883028000401058180021c1dcd48ff8506c34220e0642125026250030ec96c001b9224141888ae8da434c40452328e3655174a0633463da676bc27f51528b281480f06749f456453ce79040416d1315520501927245890802088830280016063d820aa1ad1670de7c4a3c7fcd051a3800120a301c1b0d088406a000f6c25dbe9009bda889bc9bb88eb7537312100a555284f24ea00d892cea2010846cb81a61231682a67800020016027723080747250f26350d371771ac9a29ada90dbd1c6dabe110b911060501004f60b0415435a2ce19c308832140a8806584124af8a788c8cf80c990605088811a142dec16082a86b459c31860a0dac01f6391424534a911060500008020b03000438425284cf6082a86b459c2f941478ff9468506c34220c81192d8000724482831115d1b48698808b1c6ce6ca12cfba5178a0e3463da5162b29019d1e1c03028000401058180021c21247c4c280a0d86422a8c20380f48cb898f83106ac0653788978a4470ab90830280004111020b030004408838270d38a48ae7c40fd0501eac1fc069fb4a0072c22be23200d8140ddc1eca87c073404475b18a2cff5127e8f7968402800060208896115f1190f62c10370300046038361a0e0c4960ce543e03922ea853280984804211b2e069846c2b435f153289461584028080600088ab006ca2d863c3b8b040dc13c300046038361a0e049e20033be3ba5e763a863431a7b1012a18b2851f08a88b885aa14ca01f320109e82363125c46068d8181400111020e62c0c001101b0d088383006f2a1f085aa14c23a484807407c8898a41e128777080a851ef115240605000080211110c4716060008705020361a11064212279409847c45e20ae83f00c8aa3080743d232e263e032a03244bc520832a1f2389bc55cbc1814000200844458180021c3ee3464a13043361a11064922831110459406e543e00f00ba1ed470031a220a0001004063530b0300043847428361902b6a24febc19b480f067456453d3ec9f4a046cada7cbc8664e40a10060500800041111606000870373529ee6ae180e04043c6c341c13869c1dcf5026dc560be034fda50019614f315f10123201d892c34a5e096543e03922ea8532809853c53bc804235d35b11b4ed2e275868507093a5683ea2a622a8c4808050100c001115600d9406e7ed6c31e16c58206e06618002301c1b0d0701df10019df1dd2f3b1d431a11da593d880950fa8c58f845445c42d50a6500f990084f411b1892e23034720c0a000888ae2c0c0011010f1b0d08838300532a1f085aa14c23a48700403a006444c1e100e4050012f8d0c9ccd641409489ceee1f51ef115070605000080204e0f846d5c2c0c0010e10f1a1106426a15ce510d0cf882ba3ee34606c0322201c04ce3202220c0a000100416060008708491f130a028101908aa3080743d232e263e0221950199c2bc5213585b4d22a0fd8e2506050000802111160600087084913140d0649211101e543e0171c00c68d55002b6360c0a0001004160600087128d4c4742867a34190036a2bc19519b4124056c783fa33a9be2b29ba3c0c0a00010042ca1606000871284c3619f4db1d14d914f390f135de45024fe4fa320c0a0001004222543e0b030004384252828343395d134be056c5fd044d630444280004010b2830004384c104d507637a934c0649c9fb03e18284441801fb05820aa060c899c0588f8810c7850000c041d71c05818002414c8525cc012017a053c44200c0a02000444eb8581800230f6082a83821e361a1107032017344104b08af9a7a6788c9a681eccd0199962024f40700d581180de61554a017624b17807950f80e4c588baa14c29a3e640213d046c58cb83f21a4c92710353128c470a02018043816134f34d1013215f119019160601881d3aa98e33e05a50e6170a1111006133996a62995814940a4858401814000200844458180021c187b041541c1b0d0883819033c415d0253ee986982e61554a0d1a5fa5e82f02cef8ee979d8ea18d34b0210324e4809f500e0b806544f63e18b11710b54298455403e640213d0c94624b88c0d230400008002301c1871831a13415013c900843b65c0d30918b41531502109281d301d3c3491d13470d0ada0030000c0a111020b0307c40044043c6c34220e007ab00b6000e543e10b542984753b890e01c8403a10d4bb2714b90067851c4c345111a19581080b294b71ef1150600011b8004c18d09a08c893b890a75390807496aee5213044b85f19f9398b830888b0408830a64e2a1f04830280004010888b030004382867a21e361a0c84d484940e988693292844c05c9088a598cf99d8032a2711f25899ca397832a95e824ad390ad937a55a00cdc349522b294e6808020500018003240e2505001c00f6ae8342b23d633a3c481d066c64c5c8885000180022066a94af21993905911000201814020b0305066621299443c4d4868008a04128c6422a8c201d136a508f48cb898f8135a4f8ca80cde24e8894893600ca89a51c66258cbc64c55d264100925d25499d24ccb52444b4a04a595a4780cf5291742ae20113c050888302808240000879c75c2c0c00114081107032380a880892502d2003c8d37158034aa803242054c888e952459200008004f2920044e88c202635c3b8443c6a41e13233291200010009192132249944551852498c0264386840100c0a000888b0300040894b3211c082b190c07020441df1dd2f3b121403db15863c034c6b984058b80363e2a1f0c5a41993a408858a6908c94805c5106862518661000021b8004603830e30a30630229a4c242323200edba8b81a47f462d054c60280002030888223e85818002282a23b22fa2966423ae3810518080c85ec4258d8f11ec4358f8a87c00c04c79740a78ea80294d47717f730bc8e898e868b810000025f4424f0c6c302f629620ac645251d540e41d31791011fa7451ccc5c348e2801a
def w2 := ml_ 200 0x8a00000000000020061800812008081043285840a7da02843
def u2 := uo_ 38 0x3308c2955f02b95841a0e008023308c2c68ddaad8b48004011984616346ee0f9dea46188c9e15f2bb56b04128a40100403c3004c6c111ba6f8570cab63022d0d10120537d42bd794f321dc6084d0c15f37c4aad66307a3022d4aabea2106657f0056f21ef41e8c019a00c506f881aaab55eb3183d180dda3f4aa1a2213f7452d55aaf598c1e8c08b52aafa0d110914c0162bd790f7a0f46057d0062837c48d555aaed98c1e8c30422125545afb1629bb452e57b08161c487e08a4cae5e44604a2fcd5f3e17b4fd9af0705abd56b169afc208c0b0dbc229481e83cf7d61b79280204035560ab5576f21e61bb83d169782e06bf185bc25157d264107d7746058ef59f0c497e69004af55ab3083ebba303e17ac35a24bf362b5576f5230a5188cdf15f200233083e945bc960fc3f8c310a10b96728de5980687c2b6346ea2d822711092309c0f31a65effe212548b46390c69981bb0a1111c82b185d18113a8c74428b50d1cb377386f8d0f51981bb0a110a2d2ac3802638cc20f45a890add82abe720a37affe212276962421fc41856b55c5c5a60021aaffdc4c3f75e368e009c4a5455889cd59ce5628004355a42545584246d1d8d3ff710f7a0f050693108dfb9c7191811faac722783cf7a00c500a0cd0eab0838937e0d2a244200a08456c687989284e1720f4436629
set_option maxRecDepth 100000 in
theorem c2 : cs_ 200 a2 v2 t2 w2 u2 = true := by decide +kernel
def a3 := (uw_ 516 13 0x3801c8454229114089c44c2251120324446222110836444021f10f087443821b10d086443021710b0854428213109034c190211108083c41c20d106082c414209104081c40c20506f881040620206008044001ff07307f83fa1fc0fd87e83f21f80fb83943ec1f50fa07cc3e41f10f807bc3dc1ed0f607ac3d40bd0f483183d01e70f307943c81e30f107843c01df07387781940dc06207743b81db0ed07643b01d70eb07543a81d30e907443a00d00e7873839a1cc0e587283921c8038871c1a41c621801e4030488261b10d698b9c21e1a95610c422b6341cd4857d2d71fb4d46d065cdacca062bd527e071489e08d28a2f51a0ad0420595a808cd0368115b585c4202c59fb2060d0121711201d848628996b4d446a12542f4cb586a05e902316bed0067fb3f96a6c272bb11b085867b81790083880db6109a7d6d6cfd261310566e08b5a32de89c04612c92e68d3c1c33f5b0d008a1c20e091f08ac69d5e881109c45ab34e3100b08c3f61f2f40b54b823f5107d73269b5e7b07d67269a61e96a4b500eb5e71fa4fd102e5b5144979b02d0451f9c90a69934c1a5c832b3167e2ca8982b160448220d2c5a734aaedcfccb3b22a1a509c6433349ad0095440758930d98784bd59e2e6084e0c161a93e03804e70df962a0586793f295e837c4b05911424d2459b81599c0b30c3b3489a40b1ab2607533ed8745a63f21a3d620cfa235c0a885e4322cb0160980c3928886f48760bb67cac64a204df010143c3781bb67c10a484241e2b89028fc607625b1f8803468e0749054d1a5a5241c0a483042b58b9044ae403600486e8086c315df86e41c64bb2d2159cadeb3459e968c86cb072c41068aeec3820b11a89ec05a346102494e4695e61a2c3704875b495c017c4062d11a2897e689012106c36e45258115d49e26732bd80119ee50e3441a0097cb8120e2c14912bcb21200080105932589020016b0d27c809c8080e20db12e8b42687343021c8f002628696740020cf23c93a836a5a02bf16308b857958d100082eb0307406d09ba07d01106ccd0a04232886c8946b522cc90148284bc2b486c4a1800f201b0dc8aac1b26e100570d40506895ac9d647a05c002890257821e9a1017eb01272006406a0bc341ac000060baa039a0a81207ea02031e801402a035006807408).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s3_0 := (ui_ 16 0x5d11be19373b38c6c4c3013914574495).map (ng_ 0 u0)
def s3_1 := (ui_ 15 0xb98f5f6bb803155b1c178008007cba).map (ng_ 0 u1)
def s3_2 := (ui_ 6 0xf0e23212425).map (ng_ 0 u2)
def v3 := ((s3_0 ++ s3_1) ++ s3_2)
def t3 := 0x880e040880a041e6018107980204807fe04807fa04107f604107f204107ee04089002043f502043f3020e3f1020e3ef020e3ed020e3eb020e3e9020e3e7020a3e5020a3e3020a3e102123df02123dd02123db02123d902123d702123d502123d302123d102163cf02163cd02083cb02041b01001e481001e38100030080040040078a040078604105e08104177e04105de81041776041c772041cf2020a3b7020a179020a0c0106976a041a5d981069762041a5d78106975a041a5d581069752041a5d38106974a041a4e881069746041a4e381041d081021d00810e7c0810e740900e6c0838e640828e5c0828e540828e4c08485a40858e440800e3c08004d40800c804106980820b8d02082e2c0818e240818e1c0818e14081872c0818e0c0818e0408187c040ca8020637f020d2df40818dec0810de40838ddc0828dd40849f404006e604105b8810696de040c6da040c54020617d020836b0208369020436702403650240363020a361021235f021235d021235b020035902003570200355020d2d4c083492d0206351020634f020634d020234b02023490202347020234502023430202341020233f020233d020233b020233902023370202335020233302023310202450101197810119681010a80820cac0900ca40800c9c0834b2502063601011918101190810118f8107963a0480636041a58c8103010104580e58b83ab151e1c87c10aac321cd07124262662261e00d869858e8c2464201a58398298198097f97e84069020b03ab70de97d8389275710847cac1a040820c00020201a458744be4e076085220567c073584a243c12001a41478720a358181000f085eeca2f5006dc5e63a07539e2c28e2f12ef2ed2eb2e92e7310820010a44073584a24330781c1b71c94117281e8358e2e32e1190e7968734745be5ba0e2b6cb64b5c7c2080010100601034a81c0ec01b5474100d87837208c918a870c0e4969c8285aaa8530f8181001e6fc70472c03ad30e0a00f9c911d1c711b330d98e28032e02e195084ac4a449c6d5483620c26bc745a2d12cf400d22c38a35635224234e0e10400080806906010580d923150e180738225a37e502cd381d8036a8e820a3c54298e43e370e81840356192b81b56588f817501a4080d5649638de9084a54858a586161041800043b042910133e039ac25121e09027006d51d07837624a660165c00db8740c2b04afc4ac84a4220802020830001a408079f0429101cd6128904e00e5c26237666280d6a18494e07600daa3a0806c3c1b939051aca853030201c1b72bd0060d432a12084ac4a449c6d46cd4836257635e0c2b43a641f000102c0c08158ae4adc0391b11d0b00030200816280d6a18494e001c918302035656a3520ba69caccac44840191f11d0e08d8d89125e55e11a10001c0600926ce01982e01bd2e970785a2c860c6056055a1e17f1502030001025ce01782648141614821488a820634009be13645c116f0f800c80808825fe1191a51f04010000c08100e028540466c1a4c090024cf80b00ff03c967c026fb0d188c9558d095482c85554ea221000101808080a0b0401a109107121486801242cd054a2e66a1a51401290f1a31a12a30074033a222a219b2102030505854253e53a536a20900010200c33e14160803421220e24180c694c8a14052e21e33a232222a27b0cdbe042c3c381408000081c0821894490048c1788c00a5400d10f4ba0d77052a785b2d01240cd9369d4e05808a89993044ca4cb052251e5014000102010402f43985c8a2f0a88c64062512434009185f08b82293f5e1469f009a8b289017803200662443450032664dcc211511319719519319118f3000040080808253c52c6822e0c4a249d800c868a0a1c064ccb0845444c65c65464c64463c6c001031650a033a45068c500b394093f93e86800200800ac82de3018d7a0a140316312222033b821e3227b130009011f40129e49dc9d4179872736e1388680004ac09e8868a0124c09812040002018339c0048604021488218a090a82c26f1032901f2ca00c80808825053a0fe750ac9a89b5106815b0f028f71f05dca008000403080319c03f144f2713410ad830a06d1009806482c290d8349800901d8813412cb1a83c682206360b582b30e2f60c040608516ce01b8a279389a360c281344016342ea6026b04e9a499c99498c019831810f0bf8ec400b0468da6c22010080c0a02050a82fa1a1339030e226116d270bd8af8aeb8001a5f25d3112d80aa591712570312163c0c163037895494c944057f10849e49a181402070000c0408e7008c5058200d084883882890a410a445410313170024bc83020501551532d00320202209416829d0463f8d4687e07892ddc4922ee48e48a48648247e47aec23b390a00008240403068289e4e268d805fe8482c290806c98131700251c81301c036204d04b2c6a0f1a08800080129846e093e80e040a070000c0479098b8660a279389a100d8349812350181023517500f1c00c788cd2cf82317b117916915b188a4fc44ec422522322121f2d00020302043a2e67e0e040200aa1b17104000200496f00fe80421c20000a070100cf213170ccd47203128920c042f10b6bc09c906721801a60a4b311c28ec82196310bb11dc42a1e26000203020801801f1c311098b5a303020820480002323a0bc460052c6e6153b05c8a01e8802c032a229a2d2d2211463a9bc2ce41e3c1408204040b000017a1cc2e4500b2ca462200741a5e1519058c4c416e41611a0601810711399c2be4122bae0006988431328c0de15b145159411039028ab9019009a02371b003ac02ae3fe0e683214160181b4d84404050208701004002f0a9ac266a170300c0814055454cb403c0700ca88a78a68a5b48064feb407ec7e47dc50c7d48c000816060409cce4313108292cc650a3b218cc4610f98707c50428a2e00040604100301430e04000101810400c0fc1c080404100005460604064282c0400c0fc1c0e0a04100009180852213b1391370114a2404480e01bd1e16c3de580152c140004068024617c3da08a4fd785813d3e00a940f588850101c020b000104448852213b1391370114a24006809260c09a91801440a21e974b83c0f4ad968b200158580998f38f28f19095c561e11df1311703e9dd12f1db1d91d71d51d337
def w3 := ml_ 200 0x400a12140414fffffffffffffffffffffffffffffffffffff
def u3 := uo_ 158 0xf55e409e5bc814027b227acf044f31e089e53bf13af750275ee984ea5d309ceb92139d7202726e405011d18a0039f1400712273ce244ff9ce89ce38713f47262724e1c4fc9c889e7b7c13976f8279ae504e55bd09c9b7813c97202792dd84e45bb09e0b8813bf70c26c2d784d55a509e7b3413cd6982796cc04d2d9809e4b48134965c2786d084f05a009dfb30133f660267ac684c7d8d099db1c133b634263ac684e019c89bf337133664e26f8cd44df192899a325137a66626f0cc44de1908998321137665e265cc7c4c1d82097daf012fb5dc25e2bb84b4d680971ac012e158425c2b004b0d6009612bf12d058225a4ac44b495689582ad12d055e25a0ab44ab9568991ac8131f588258aac84c7561098eab012c35602636b004c6d570960aae12bf558257eab04a0d40093aa5612554a424a894449091f8931241125147c24788a448f1138914227121b424242a84847fcfe08f79e011e13bc23a27384780e888f01cd11d039a23c06fc4780dd88df1bb11cd37423766e046e0d288dc1a311a4346246c6cc48c8d789181ad123032e245c6ac48b8ca88d5195122c326235064c48a8d3891519111a6322245069448a0c788d218f1226346244c6344688c688bc9761145284228847c447c8e088e10710ef1ac21de350435c6a084888c108f11820d21984008023d46366ee2d4437e512201a51452c008c6e2d4436f100d712b54ea9008cc11322d7e4f88c008023308c307cddc5a8848004f50d13761ac5008b44ddc547bf109f12314509004011984616345008cc1e41ba83cb04c618e8b4e462e4484a88a1a43d983c83743660f2ad8b4e46241aa044b008d2a0f9074a83c8ccc2309ba6c0088a0118d2500463c8acc18d442559169c41a23b3037510956c5a0446
set_option maxRecDepth 100000 in
theorem c3 : cs_ 200 a3 v3 t3 w3 u3 = true := by decide +kernel
def a4 := (uw_ 208 13 0x42e216d0b485942c215d0ac85542a214d0a4851428213d09c84d426212d094849424211d08c845422210cab48424209584ac4648327958d0806432b61970c8467733d1954cbc83f32515e8ca458a2bb1558aaa55726fa0f8d0e83d32d15c0ca057541e20eccc06a02c220e907283841ba0d906a63b41a20cd06483141820bd05c82d41620ad05463441499ad0508272b4191904c825412208d044821410207d03c81d40e206d03481940c205ccf057b31e95a902c81540a204d024811408203d01c80d406202d01480933e2020ca6654403a01900a80440195a49b88022c91994acc55426ea004ce28003ff9ff8ffa7fc3fd9a44b327fa3fc9fe0ade7f731d1fd8fea6893fa1984fe658c2bb9a10c8e56b3419fc8fe264b3f81a18ae468b3f79fb80fa23911c08dc46c23511a037846623211888c045e0e811708b40f222c115833018407ea00501e813408a00d00e80d402).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s4_0 := (ui_ 2 0xb8ba).map (ng_ 0 u1)
def v4 := s4_0
def t4 := 0xa67c0818674081866c0810664081065c0810654081064c0810644081063c0810634081062c0810624081061c0810614081060c081060408105fc08105f408105ec08105e408105dc08105d408105cc08105c408105bc08105b408005ac08005a40818002ce06002ca04002c6040c2c2040c2be040c2ba041c0615b030015902001570206155020015302001510200a53c080294d0200a52c08029490200a51c08029450200a50c0802941020013f020013d020613b02001390206137020013502001330200131020012f020612d020012b02061290200a49c08029250200a48c0800484081847c0810474081046c0810464081045c0810454081044c0810444080043c0800434080042c0800424081841c080041408029030200a4040802ff01005fc02007d01033e00839ec041cf40200be40400f002067701005ec020a7501053a00829cc0414e402087101043800821bc0410dc02086d01043600821ac0410d4020a69010534008319c0410cc020865010432008218c0410c40200384040070008097c0404bc02025d01012e008096c0404b402025901012c008095c0404ac02025501012a008094c0404a4020251010128008293c04109c02084d010426008292c04189402003240404900202470101230080914040488020243010421008210404108002083f010017c02002f404005e00828ec04187402002e404047002023701011b00808d404186802002cc041064020c31010016002022f01011700828b404185802002ac040454020c290100150020227010014c02022501011200800a301011100800a1010110008009f01010f008007404003802001b01000d008006404003002001701000b0080054040c280206130103090081844040c2002000f0103070081834040c1802000b0100050080024040c1002
def w4 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u4 := uo_ 200 0x6f06e06c0d770d635431a8a00ca0d8b2381a836288d86a0d892361a836188d06a0d852321a836108c86a0d832321a835f88c06a0d7d2301a835e08b86a0d7222c1a83454b786a0d152dc1a83454b686a0d152d61a8358c8a06a0d5f2281a8344caf06a0d132ba1a8344cae06a0d132b61a8344cad06a0d132ac1a838b4302300c564268b438742a84f7a2d0921bca84c2386f222008e1bc887c2386f221e08e1bf20f828b81c1af0e2d0706bc36910f0360d980687bc3640199d30dbf0667e036f8199f70df60666f837cc199bd0dbc0667c836f0f88330df03780cc37a8dd8330e2d05c60837bc1516b0de42d20a830a0ad1af0c282b069038b80b9090e2d02e4243055098ff0def0263c83790780130c111c26bc3690088df0c113803703044df8dc0c1137837030406b9820d77020354303cc591c0c0f31446c303cc491b0c0f30a464303c8a96f0c0f22a5b8303c899560e2e0142ec38b4050bb0c084262c43018f78a40de41440183010d78930c043802383010df88e0c0437c2383010de08e0c0330422435dc018870c032c02103008948790c0223c1e03004848720c011fc1c030046e06c0e17bcd1429796284ef2c507de48a1abcf143179a285ef3450a5e58a13bcb14237922842f24507de489e5abf13c957e277eafc4f455689e7aad13cd55a2796ab44f255689e1aad13c155a276ac944ec59189d7b2313a9642274ec844e8d8f89d0b1f139f63e273ac7c4e5d8e89cab1d139363a2722c744e2d8d89c4b1b138763627929444f3d1f89e6a3f13c947e257e8a44afd148956a27132544e264689c4c8513898fa27131d44e263689c4f3cdd89e69bb13cb37627926ec4f0cdd89e09bb13bf376257e6944afcd289569a31325346264668c4c74d1898d9a3125131e247e6344f248f895f90912ad20e263a41c4c6c8389288f312511e6247e3c4489c7788e68db11bb1b2234635c4ab428898e851131b0a2247e0ec489c1c88dd82311a3042223e024441c038a2d455145a8a228a9144510e1e0a21c3a143d874285f0a050be130a14c26143c852287908450a2108a1d41f142683e28230284ffdfa09ffbf213f57e427cef804f9def09f0bde13d57942
set_option maxRecDepth 100000 in
theorem c4 : cs_ 200 a4 v4 t4 w4 u4 = true := by decide +kernel
def a5 := (uw_ 206 13 0xcc857d48099c8afc5712af164ccd890047f9390cac8fe47ea3f0b1665f47d9a491f48f947c23dccae65847b23d51e88f347923c51e08ef34a1a691dc662476a3b11d68ea474a3a11ce8e6472a3911c68e2470a3811be8de46ea3711b68da46ca360b108d746b23551a859d4699a211a48d1468233d19c8cd466232d1948c94641a4118e8c6342a314d3a8c4461a3091828c045fa2f917a8bc45d9a391748b945c1a2916e8b645aa2d11668b2458a2c115e8ae4569a351588ab45522a51508a7453229514859b451a288d2e8a145019fd13e89e44ea27113689a44ca26112e69944b22551286934499a91124891448223d11c88d446222d114889341222110e886442a211106882440a2010fe87e43ea1f10f687a43ca1e10ee87643aa1d10e6872438a1c10de86e436a1b10d686a434a1a0cd486743321950c886343121850c085f42f217680b400a025006805403).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s5_0 := (ui_ 2 0xb9b8).map (ng_ 0 u1)
def v5 := s5_0
def t5 := 0x43360404332040432e040832a04083260408322040431e040c31a040c3160410312041030e0410041850300260c0800981020025fc080097d020025ec0800810bc818012ee04004ba810012e604004b8810012de04004b681010b581010b481010b381020b281020b181020b0810501057c0c185740820082b606042b204042ae04082aa04082a604042a2040829e040c29a04100414b03041490202147020414502021430202141020213f02040109e818109d810109c810109b810209a81020998102098810509781050104b40c184ac08204a408200824e060424a04042460404242040823e040823a04082360404232040422e040822a040c226040c222040c21e04004868100121604004848100120e040048281001206040048081001fe02027e01023e80811f00408f602027a01023c80809e00408ee02027601013a80811d00408e602027201023880802f001013780811b8040cda02066c01013580811a80410d202003a004007380800e60100328080004c803006301003100801840400c002005f0100011780600ba02005c01002d80801680400b202005801002b80801580400aa02005401002980801480400a2020050010027808013804009a02004c010025808012804000849018024008011c04008c020045010022008010c04008402004101002000800fc04007c02003d01001e00800ec04007402003901001c00800dc04006c02003501001a00800cc04006402023101011800810045e03022e01011680810b004085602042a0104010a406045002022701011300810940404480202230102110081884040c40020027c04004f008009d0100138020026c04004d0080099010013002021701020b0080854040828020413010109008104404042002020f010107008083404081802040b01010500810240400440080087010010c02
def w5 := ml_ 200 0xffffffffffffffffffffffffffffffffffffffffffffffffff
def u5 := uo_ 200 0xc822e3a61b208b4e986c72133921b906391006e418e43e1b906390f06c6a043861b1a8850006c6a1e3fe1b1a85cfd86c6a143f41bf263428c0fb1be0e2d3e66f436f0f8a2c0e2b3e06f038a8f81bc0def37813da6ed1307121ec3761c427acdd86f52203761bd487cdd86f521e3761c5a6091807169ef2d61bca84cb486f22202d21bc887cb486f221e2d21bf25a02885001600df92c0145c568d7871695a35e1ab06910f86d215843c1b30558f786f221e2641c428009486fc92909c8228584344cad1af0d1334856038b5181090e131fe8b833fd16a130e1d1fc145c7bc7907169ef1e41bca84c7806f22201e01bc83c10f86f221e1e01c283bcfd06fc8ef0a211ce800339d0a1fa0df91ce145c384d787168e135e1b4a84c6f86d20df43e1b488786f866f1f933a1b30374f786c80dc3a61b1c370e406c6a011b81b1a3710006c68dc3fe1bf0370df86df1f71b81bec6f86e06f98dc37a1be4370de066e1f13781be0370de06f50dc3761c5a35cc106bba1e1aa1bf25c06a06f20d32d21ac6348e986e40d22c219a2568d786689583481c5a330a586652132821c3c328a006fc93919219907bc9a06f20c826419908009886639d3258198e4a8e40663a01252198e7fc9486631af246198c6909086c68c623c198c6fc8f06631be23c198c6f08f07151832321b0446428908c17f0e212305f838688b97a0e1822e5e435e08ba140d7722e140a458b907001162e21ae27fc8b06b81fc22c1bf6458b806b81fa22c1bec454b6868a9f32d81ad67c08a86f51152d41bce454b486f29152d21a2875cb2068a1d52c61a28750b186e71142c41b98450b086e59142c21b94450b086e49142c21ac0450257c8a1c00dbf2be450357c8a1be0d5f2286f436f0af9140dbb2be450344cdc15d0d1336e570344cdb15c0d132b46c8344cd895a0d1336056836a8899590d133505603694899580d9f2ae44c3674ab9130d132ac670366c899560d133345583664899560d982265583558899970e2d4602ec384d168b10e1d160145a7bc5206f2a131441bc88805106f221f1441bc88785106fc8990a2e35e24c38b4d78930da542624436910f0910d9811e7bc3640e988e0dc831c23836350008e0d8d3fe23837e0df88e0df737c23837d8df08e0df337a23836f0f908e0df137823837c0de08e0dea37623838b4c10890d7743c21c37bc4296b0de410a5a43720421610c832b46bc320cd21580e2e2121c838b4848720e130e03fc37bc370f20de41e01b83720368e80c6c35e3843690360df0dc01b81b036fc6e06c0dbe1b81b03
set_option maxRecDepth 100000 in
theorem c5 : cs_ 200 a5 v5 t5 w5 u5 = true := by decide +kernel
def a6 := (uw_ 485 13 0x2b841ace16462422dbb49000c0832569135660b2059711512480f707b16d81ead232daa48da449228412d69658b21204124571c000207ac5c8464a25dd12a6102d216901451894d1f58492418924ba68f420171444c5a5310d740b49005c1fd24224168e946491eb7083f1ab52404e835612d59de445120009123f07d68e346d23cd1a68c88fda30cfb5e92f6447c46a5b79a3d9f402a07a2f608cab12589acf168450962441f1a2eb415cf917978048e047c1eda2cd15020b45123a91c246a46ccde91a83d33c000456e5dc1aaca304c135500a49e20f33549191a264182873449a230792d315e160ab9e20e2cc96d0b6e00410a047a5b407941e0816d100472f28ceab2f02012f8a2f0772d9ae7086091967741d99cb07583a41ce0e507183841be0dd06d83641ae0d5069834419da07066832c1920c7062830c1820bf05e82ec1719c8d0782dc16a0b305882bc1599d505582a414e0a5051828413e09d04d60fc132096cfc67bc1299e8c31824b355837048823c11a08b044821c10a08304081fc0fa07b03c81dc0e99bacdc61b40e607091848ba45922a6412b2a4512269122afa44680a910487a43921a90c485a429212908483a418cdc90548215b485448c5a22d84908c3c687904c8ba44a21280a173a4492d2811d6b8c4781b96b97af0362782d1447903523180c891650528b10c6068bc781990c885e515235905d6805b25b6b119a1c23b23fac457a2d0d03c2c216d8c24340b430b424242012d6089047a25f88e88320332d893118570325e7acec8080f1277b398950502285240c1e05b021600141de05b2861aa2808b29206005566890222b2c1963040e58aac7563641a255122978cce223f104562042d2752c0188ad0b622105091240661a91e4044d0a22812d8b5eb16684aca8d4e0ee2279188d4a0182442d316b6b85252ad51618410211000482443d621105819600a591140c86c415236ad75606b1e2038151a1044b21011708364270022f2d67abbf200ac0883c0ed27592ed70c4c3a0001d4806b0425e1148b48bd6284100160240a013adf480a40d25e92b8b4644420493e68020360049a9a80448127c115406b408).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s6_0 := (ui_ 23 0x525d658501676a4e603666c35e404cbe585744391b1411).map (ng_ 0 u0)
def s6_1 := (ui_ 27 0x647c9a65353a185b702d97292aa46d9ba015951067a68f5fb9bab8).map (ng_ 0 u1)
def s6_2 := (ui_ 13 0x161e191512110b2513080f2221).map (ng_ 0 u2)
def s6_3 := (ui_ 31 0x5f3c7130936e258422790605802f3f001960940864077a0a0b4a49530d0c0e).map (ng_ 0 u3)
def s6_4 := (ui_ 43 0x948d253a0f01394193371922ad9b3c261c4ba1299a9da35c1505918e4e892d4d0849245a0a992000423b98).map (ng_ 0 u4)
def s6_5 := (ui_ 37 0xa2af37b3c2b2bcc47044344fc6407a877e8b6085793e8d55867b4184b63a382d505f044e9d).map (ng_ 0 u5)
def v6 := (((((s6_0 ++ s6_1) ++ s6_2) ++ s6_3) ++ s6_4) ++ s6_5)
def t6 := 0x22143a124908642a451232b866604febc9215141709b8181852361e3a30f14f0cd478277eee18f0063401d98684ef467de09247240c81854f298f141f9100722f99cc499948120788b64f27a183bb0f77218b1898e08824fe9251a3b700e01903b124900c24b1e1a33b53f3c0eccf48e1a76201c12093fa58460baf00640ec492403090c7868d4bf81911c243e591a0a4cb18781873192043f2200e436088fc2306cfe80e01a0556aeb4700926c28379fd07c64810fc880390b8223b05c036e181aed0491d4725c0c426eac09b30d089f8d91799f6a2012401c0f75217a674e9c66c3d54a0d6a039ee04193a805c087e4401c83c11199fdacd048ce475b80399d19b0067645cd073da80cc9d29d19d08cb9cf860e74e6d201eae65dc72e4e476119c073705039517739339138f0b4224071a0527645c999197080c170369fda9ce0834ec8b96e4ee4343c88c60e2ce24e1dc01e2224ac5771ab1b5c03282383851e92e031a03b5f03904b8312b5a67c5986c25a0920c40ae04dfdb46fa1e324087e4401c7dc110d9893c4471789e474c29d037600167d4b98b88c954472425f3440411481d00c3498156aa95cdbda9840510f8b0faa397bc2007410a4523a61514d50baa093131056103b0165bca988d4818808036ee0f2386ea2965bdb99335c37136f431b69b585aaa3127e4c6a6f51238102da4d9cd942c557e80d10c64810c49e0fc88038f58220f3a056c085c591191d30a494032e2077e884a2030108d0bc98d3db2c722371432a1d26f434b631932002680ed84644584c03f19204312783f2200e3ce0882ce813b02131643e474c2925302079112fa282e030302a7a9cc02db11845cca80737a1a6613c2de326400550a213628019511913f1af9e91c6e625aea50386b60ad823a617a8ac2018b450c79ac871a424401c8394840e2c0ea198c9021893c1f910071db043fe7406cb29fd9fc368d1882d158614fd90061c831a6ae6e0e017e05b0888c0ad043c5fc5ec2b4be9aa8bc9a9b79d06a28634f340bc64810c49e0fc88038eb821fb3a02e5a4c48b0a9d882b080038060584933261c48e20e0e806158c9021893c1f910071d3043ee7404d4eab080584c0bfe2c23a6151c970181873db02a7a918e618b7122838d212200e41caa864a9d5a3de3009c08624f07e4401c73c10f99d00f5610129102c2a94b69693121a203a0500c24987720c19a69a5b790c6922eae858152011c208fecd6614a94b28c9021f910071c70418907c500c153cce4710c19b838e05b0c08bf8032fab434717b34517922503431773416f0baa181deb163ee474c2d2e059f52e62e232239212dda20208a40e80644f41813f2fb867e542b8085854ea99226e029f101f70440daa74be970181a4b78033aa604a4908343daa9b3d6d0ad0ed8676da0450aa64529e92e0423a484ce9113525f49aa3932a338764a4957210800d385543db515049c684fa106bff870d81dd6723e4352a8912ca24b904d26a49abc19b8f2b3517d472714ca95151a784889c14e2a55998330805656528a6d35a98548bb0909d05b58c09f585741f02d203c01ca85800caf998850b10dcb72d62d22aad196701ecbc6e58824ad81365a06784d696d2512b244420cac07950b00596b16915500d9b2ce24434b2803373804ecb19f83c12ca4c9d7c1e042c22be64a1438037218d695d6609992480e19919909886e4231f13531d24e6e4294d34103636372c40c704d0f04e25f51c9952623524d49288ea558415151a4441c9c338104978ee9600322e3614d2ba6322a31702db25d1d1b062a2b2626ca1572a3ba4752ac21888dab0f02d373b02b661a2b22a1575d32844e09a1e09c52aa3932aa8061ad681c020b0b160a4900ac9097d4726548690922232408d1b2e4c0431e05a70aa9a80184111ac03aa241094f245388e4cab519314060a98a38a280303a841fa634ecaf0815318161260e13acc362f6374a19d75038e544c14c0cb022c5b2e6241f2424348491190c48c10030822358c040741e94f14d0794614b186bfc6e44c8955fa5f6bc1f242444be83632408c993010bf82f1f8918212550ac3a3938a654033aa604a4909441a1d15f25ee763e0a397a8a8514bd960e68c179949892425f43042441c0c2220b8c90231e4c042f609c762458324bf0f6006665206c24580788b518bc4bbb4177976860f85d65d22c292425f51c9c51411104c648118b260217703d48ec33a5149d846832371230459d7f23af391318932a4946805961738032868000e364a08e493f3209cb50dfae52e3325c2d22df22d27a0a3433a514be8a1484ec23418a14888c9022dd2db0d9392f4d01393f08d96c860b5c649097d1411101c648117f260216b00d48234184dc49542ae68e4ca951f198680d5392f4d01352d51332023aebdc227472654989780e4e19c03ab4c4bccccc1b02058500a01854642d12cf1c9ca12d12b1e2426a49a97d222674648664a4957200bb01395c04d501000d789850249c6851ca0e0112708897d33a07aa0206a49a92511d30a99486a7d4da98438ba170b358c59600d2848c03d213f592ac540fe113c9055f0225091a900d53ad62a01d63930b146808b0c6b5300c8e9854caf02fa8e4e29953524d48890d3829c4d00bbb160a7027abf026a80800e01a6d4c2484e85c2bd243198823e9a110de98308644025923a576232621b9621b418912f18822a572362adc9252b700c11ce09a092a6923a6153294101c689849ecb1c847d88221bd4ba60c2191009648e8039a11b119600dca0be2b52b32b11b90a344189175e0da91502d362e049228d69390da4408954d49352fa44528aaf2ad5d036af014aa0881049a8bb812488534aaacaa4a9c60d092121a424be91133a32408625434dc9844c2c041314bee04b423602700bb21154625168206d895ac0033021001c5018222b42903a90f2a514085951886812b203a085228de4a5209403a88b223d23a614c08405018520cd0ea9850140858782f5c4e0c9021212229b93010958b0c497d33a474c28061004c1818332902120ea41c50b05003ea60828908f8e160a85f84e484bea3932acf826a7ca74a6d5c5324e24e9998921a4248e9851920757805a22b064aa22946b50a610310100e5452e00dcf52a2823152918b0c4a514994883c8e1183989eb8a40d32338fe28f5004b51a46079120751b1624e474c29250c212881d4bc98d280715169e289183f0b45821e5d17162466042028060603a94280980e2349e0694a2d066a16b02a3240848488a3e4c041892fa474c29192228706d9c11503c0750a1a121419208b5193400c0efd0c064401b51b2fa444c0843e00cf60695029827f2013ea50411721a424be8c920a07403441911498034fa05f44a41134f60da5f418840d24047e979984b1009e5281e1953b810654ea04195398105d4e204175378105d4da04175358105d4d204175338105d4ca04175318105d4c2041752f8105d4ba041752d8105d4b2041752b8105d4aa04175298105d4a204175278105d49a04175258105d49204175238105d48a04175218105d482041751f8105d47a041751d8105d472041751b8105d46a04175198105d46204195178106545a041951581065452040044e04000320800894080088c0800884080087c0800874080086c082ea19020021702002150200213020001504000220800034100108810010781001068100004820020b02002090200207020020502002030200201020000504184ff810613fa041840082001fb02001f902001f702001f502001f302001f102001ef02001ed020c27ac08309e902001e702001e502001e302001e1020c277c08309dd020ba76c082e9d9020a1d702121d5020a090e981850e881050e781090e681090e581090e4810902871c0c28714084870c7040c286fc08481437a07e437605e40a1b9033e1b7023e050da819f0d981090f86c40c487c35e06243e1ad030a1ab020a1a9020a1a7020a1a502
def w6 := ml_ 200 0xffffffbd7fffffffffffffffffbf0000240400001588215283
def u6 := uo_ 124 0x101118e6f0ad1af180201f661180dd98e83c8a47737844cb004011981bb4523b9bc9de441e8b6de5f094013308b6de55c9941ad15617a4023308c06ed2ac1e4523ba2d24010046606ee0f94011bb884ff8c93d64e87661180ddb48720c6a2242e44e1414f523045a57f108b1820fb908b4c68b1822d37857aad5fc2be3802008cc230906c1a96f0ad55f4003487661185c41ba820f8dbc9dea461318ab60f9b88b4f85f1a286f2b890f8e010e004447da3884f86000dbf3f06e236f8fb9b88dbe3ee6de36cafa9bd0dbc3e46e236f0f91b78dbc3e46ca37d8df1b68df63636f837d8df19b8df436d6f436c6fa1bd0dbc3e26da36ecf69b68dbb3637b436c2f99bd0df33356f436c2f61bb0deb35f6ec36f86e10a8d099b86f436f83a48e0cbbb7a23836f049c8e0dbc0e523831ba8f0780c330c16f436f01c4330dbc06605e307409d1e0c1100d370301009c8e0e30bed80c37c7166030df0c558083876f56000e243587a2379ed785109e7b561b54878f3c6cfa053cf1b2275cf3c6c81d43cf1b1a79ee286cc5f0b7c1b1a79ae206c79ce3cb1b1a796e186f258d0956ac0123f4a4247eb81160d1fa28584347eac1130cdd9ce11bb5c06a066ed611a419a2376ac066ed3919219bb31c9506630dda4219bb45c2376689570cc61bb48033768b0447d61108191f4e43d869507911f18ee45c47c647cf70de191f3a0368647c6b1aa18d423e65068b08f8ee18d423e64860188706918020d23806010348f618020d2378600c6e8661c5a8c109871822a43c1c5a87427bd16a300de545a84c37911621f0de445687837911521e0e1d3c813be8b50207101f90a2d46074c3874e40516a214001c3a7fc28b50b9fb0e133f4141e884fc87101f90a1f3f2143c7e428b5181af0da54268b43660f7a2e0d983de8b43
set_option maxRecDepth 100000 in
theorem c6 : cs_ 200 a6 v6 t6 w6 u6 = true := by decide +kernel
def a7 := (uw_ 852 13 0x2da31a894c52b6af80941e05b013697417e0d5e85f256c21c95a85ea564d305cf0449a6c4d895858435758d30bc4abb570dab0bb634010578ed135f7a558cd20f66ad9b512aa5ce13589a81e8c6785d42e5ab46d336942e04d2d596ac355c4d10b74aa42d84ce26685a94aa168b9408691a216610c85942c5aacd5513289921609534a9001cb4e0eb85782202162631311a540970ae28489844c00ec04e42b4838d54368ac596c80846a9a545aa50ac6a8ae3cb9ad502e62fb92a0d4f08531984bf0ab04db5396cebed2172c297d800c85516d98ca04a3681b3c212beb5de14a59e2bea2e58269a9a4612d742a61500370198361a98b5f6a589798c90a74a7b52929c58512eb0b529ab6022809717a65116a480380c241b04c80f0b945835cc318d29894b12d80a44b46ce2e483b84b25a88532d5d8c494a294352214b0a4851896021094912bc2896e6586293b184892be9580308c18ad472671b352901076a309589ca02008335144aabe86a22c2d63e4285a61b3020a4f75b0921214240e5dfc28213e5b52c7124568709e5a42ee5864c604a3adfc96e4b404c00bd28d09d6a19720b8e5c66a142718bf09b12a1a8d670032238c268d9601568e122d8bcc5d00f1714d940972153171a829453649b2099ad4012991292885184a1c266130d3f2838948a4cc5b5c50945a2509784b4256128d0c5f3908d7b0c5a2e211492846c726600a1282b5058a82589126c669f33f5882b310820254206b0769eae1d774102128020c20224f0801b15a780445f3007528052512730e58b224d49f970c08a93e849c2480b0b3269d9b1004c0ff62c129184e4f604642457cad0067fb3f976a5b35c124f4a1a0fe66c24f0d58b1d49dc24094a02b62312b8a28094847c2381de6a7265b0bc89a01c5a591517c8be35a7c234d86060361006c91c4ca5cb24e97c4b102920930d826c05d2b4e8126b0135f892da7293949c34e1a6ed3669aa4de11908b20ca4d9a6800f008ae7960ad335b9148c494d3235f24d4b5e249002b4c4d7ac2c0032d38966be12c09af18ae24807e9aec940d30291422979e57c123a4d17c05ac34e42241d4bdf03983f184493307d82049c243b35d014c8749322909709262c5612334bcd722450491704cfac3322f9a988b0b8d5c63154870411250817d67e05e5892e458602442e042212604942649ae210ec5422303b41e24be622912c8b84c326434b8b7e4452df2c840165202112e901d2cf81219adc8fc05b843161c8e0b1820c03e925e50e5e62dc487ebde35b163579c5125ee931ca3ec3d243acb4ab24a22de9a5890a4f85a4ad040744b55ee314d65e45358e119d8a451e02490bd25c92d2de1ad4d684ba5edb4b4034b3b23502456ca5a15e8b4b166c51d25593e974605d5df4214a3892c5aa91f08b6c5125c965a1086b35af2cf881e47b282314168440760e922989eb0f59590c4d64b3a5c2b109256bd62d22dac8d644326124a8d624ee23c91e163205a61d11bd66e4bb5b691301204325b7b139252c4d01a1099a56b3300424a17109275ed12c924c5bb21c83e566a4146952c9c80c4f92842d1098c5b2000ac3481646c67699d188000459712fc980b1a58311a4af24935c32c5d6044b623713f57360485c5ac949c0ba2694aeed6f441e00690d578245720b11fd62241d622342c88e6b03461abcb4a464594ac8c9020022dd16e40fed2800b90a4b54b4d61015fc866413009ae85a1047a61f83e1672b6900c9080d5cc4c00f946c02c42b21a2df0a3440858490357a4042045ac0d896b4702e107c87c424589901160842132d904806c00903e2c91650b0e2139028a0a4bd2081430946bcb2d1800da4e49258d90dc82e59020a90b480600a27793c56184c52dc10049204ea222249586e4a769310688aa4092551094804405206000097844001a940da4a400).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s7_0 := (ui_ 50 0x6f274950105a6c311f1ec07d4a95134345c5c10a629dc73c3d3a09071a0c0bc69a1dc255bd41254b85c3605e3b38374cbe01).map (ng_ 0 u0)
def s7_1 := (ui_ 56 0x380631bb04ada2b60524161d0e79890b5da18aae6e6f631975711b6c59091484977b7f769c6db277ac529b004f1c17081faf8fa4102a927c).map (ng_ 0 u1)
def s7_2 := (ui_ 17 0x200d0405071d02031f1a1e190118170f21).map (ng_ 0 u2)
def s7_3 := (ui_ 52 0x6c567894398371254b8d4893505a4a0f109c70425f8a8c61309d66924d737e22436e1d1a3c3e842f6f853f0214047d7a7957640e).map (ng_ 0 u3)
def s7_4 := (ui_ 84 0x49442a06606563514e5526506e615f918a533e73a63fa86b747295a78e09088f9c9e0e390f9d9f0296aa382e1e5d769225054b15235c4d88948d5a4224893d1b876a181f008c20703aa0a1999bad2219373b3c41).map (ng_ 0 u4)
def s7_5 := (ui_ 69 0x4d4f50517e6392c04b4c62455b4899805a469a47355d9e412f9c2e32319330c6ae964eab6ba4bb33603e44828c7d798d557c40845872659baf7abc86717564683443b6042d).map (ng_ 0 u5)
def s7_6 := (ui_ 39 0x393a3311161b1531102c14463569554c7154340338783b5659652b282e4e3775362d6f76797a7b).map (ng_ 0 u6)
def v7 := ((((((s7_0 ++ s7_1) ++ s7_2) ++ s7_3) ++ s7_4) ++ s7_5) ++ s7_6)
def t7 := 0xdf33c2b424193ea5e45883dc708e048c5a3a03d992be04c10a51226a33a9d455148dd0c211165481ba89a840d112223d628e1600794d4a20e42ed463c50d763414e2d421c20f34b3218903fd45a1f816e0c03b4171a5bc04040e0428a552bf96425cc824295a0c5594a2c3f26e6d3e6e270234acf44d16a55b3281c184222ca34320be1113834e0a39a0e9d1070b25292d70242e41e6fe1c194a302489916a21c9a6c5dd2965eb41d321632d16f0c1656041370110687020608dfc44455485c4825a7810a5181244c8a5168dd66e252f833f1f133840a8d212b4222d2e6622e49c93280365e600bd37a8ab2947eae10a9098bae95010d1b30decf7749950213e28d9d2df4e55288ddf814d2290fae081244c87518b3007be0060c7286c20ed22bc38d8a1793ca3674b7d0b94528b4279c12920e5c1df63252803c8de5a3cdec25410854044266ee2ea685ca5181244c8a510606b694b2f5e296d252105c1df63346b4590a800bd5a2484cde45d7439bb810043d884216114a2d8328d6b4d092324253a8064c5415cc9f1718c8eb5c5b38000437e3ded0ad06802614253e9446ed69b32465089ba8af909406405948d484e227e96114a2d4620847c8813e68111113567f1471051e59c11028c059f43841e4c51b36874b3462cc4528b5e34a23f85e2c54a919b233a4277a0479c00f3d884a4ca20c19e4075c85845b529740246825c4fb400dac80482c1dc756c682193021b4808486657bbecba1d462cc27c7b0ac58d91232a5674846f407e0c9f52f29f28a5288211c00ea959097334194a2c2ba0181d9325a5afb3b85aad14a294127f3155b99b88cee8048000fc58462c6c8bae464974a2374a7832a44d2914826d964c80794602d05ad8941a6decea5873320f25e29613e07c9924dd328d8b43a8c598379750fc584b5b287107c58d9104238232a567482f0259ea511bb065489a522945a6a4072c39cd9c4f1737b368119acdb59a599c57403006656636612d0982d440e41069b7b2fb98b07ea74a487ed044680e195ccf56da04042c3e478a5c47a5902f31410078b1b22498211c386bda1d462cc20c5f232a567480ef400d14a2d4a2883001d724a5d0091a0a05410005bcdacd6440c083260cc08da4485764514a2d7865d65b169405642d04aca52b6141008382d60424ac8b3d4528b528a990fad556c678c759b3344849b3b2c83a89726456bc57e20000c499c11cb6810fb5a8905a814469ecaecaa7cb94cd0ca0fd8b49a08b59ee811a581021b320d6b43a8c5983989f6a5288dd0c066ad42f0af4024001f3149036fe6029734c1161619daf15b281701c03212932907f6bd671bc2bb521843a8c5982585e13893400005e02bf9982585e2ab52e6162511ba7cc5253b5b281300df8a9d402452c8652aa568300558bfd45a0780eab5b1a093a4105559c02120b69059f6bbb528a516bf531339554b531850410f012da9fd3ed13241f0da94528b60cb4f647289e993c7800db08119345647d5407cafb5a6b30f3487b259a49a3b248c78e8102f2d6c8ec8aa03cdce3edc86159042a71f9abb1e82a296432b652aa568282429410a0363b6396376352cf18925a386ba8214b521819c5765d4f43a8c5981982e07e80002404dfea754ab6440b6cb2648687140e3025d4ca8211c00ed04031629d11a52670961f23c52e23d2c81798a2f12a8752841a8ec79096bec6640a3c0b15e8e7896ca208285ae90188275b228a516a5144181ad9c858529656bc56825c4d647bc084b78700882010aa9988905d454e313571eb528a5e18bc7ec5a58b4fe5908b0c2cdd98329487b15885974b149ee9f95b5c4e14b44081a43a8c5980f807066d49671ff0619ea355435a712adc9094aaf03b2b22249e001e8434c833326486a07181c4632a0847081588414223193134a188850e1f2032f8336a4b38ff948e1d0619ea295321f60eccd6aab631d66ce1b1d900017124f08681303df88060802016e34c89091fd3f5312951489d7e2805066d49671ff41d0c4f08680f7c224533344c6bc58ea1f516b533514d575a01e1934f1f5501f2bed69a696c2e79ad159c692c2a68e31e5784d84443cfb707a8010a2080260d60b345185ce16d3ed133403fac122d631381c3df0c8dc0a732604ca99db01809265e6e01021949f2b43103c6b736441a999a28a66687db527ec5a4d04615ee90f5b5bfea2040822945a9446eb051033f48d67207c597f57ec7e5326fc99e8177042501d4a91903c84b317d2234f8803932604be881bee5a244528b528a20c14894b304b690b3353ddbeacc1f73330209004268a516c2553a9446e8800b01d469097d2234f8803932524bc9f71b1eec50859e4984528b528a20c14894b304b690b041eee60fb81048021160ad04f897c086b8821cc8104b054ab6c4a2374410651a9093e0213da952544c424221a229446e88182a2945b0654ccb90fb6c662c753da7337cc544047ba01a9523398041860b2a52ab9175a1062510868fa8c19f2be10433b5f1325114a237440ce506548b3728712922945a25626829012c8d7bcc8498d7b529656e5260deb5e95e71d2f28b690b33528d2127ccf76f1b3068c524ccc043e2662245e11755e07a293dd3f4a26a6ef88b92e84f3824028004d9901cb08400ee89f478244b1bb07a7a9774ec24b7863e683702965e31d32f1e25873d76ca8f8e0181095ea234bd9ec8811ecca51013487aaf446eb3d2b3645b2dad6ea380e3764abc3c2c66823074771b0ecbae36a36e00d80c5c4c62ac83c978a585306318240010df23710e73a5e6a41889480fc07d68e92ea940889a82a26b49192132965ec8d65a23a0002cb084c41051db32b00e216505b6e98211343ca991d300652cacee8d9744754526e78901e5c87d801ef045035a6cc9193760c2755a286658d41ca4a54a2376e680f5ba7c0061f60e80e424e66548827804081955cb17193a88f3640144ad994b0972571cad68d4194aa065a97102c07ad29d6c8a199639495a465428857a4252da10625c517026811cc881b86b82b7e25a40448469553a87d83a7b4e665495101020c4a2171938ad828e1192ade89ad16460f2c856ec5cb72b6e115065295d502c8b6a9325a4431d31d0f3522983f664232c212e89f47858c01a014050550414cc3b086dd4f45e14fad98839d8496d898f9a0dc151978c74c0b5e965ad5ab2b3520c13c1b07d080b8d2e83ce21315990fcc342d288dd58ab055e9191f2424b3a585956a57cb4eb4a03c0bec00730527b0070da79cbc3cab465faac4b8b0414796d08f0888c0428c6d50146a660a4f606d3ce5e1e51b32fd60616c147ad67c038457be0296bc1e1112a81410c1cb94005808518daa01c03ba0f38804434d9d1eb086435a500b1421a906036343ad288dd07ed4b09365b364f258cd893acf42f44a4028d3abc2d68712cb64478e801ce0900a027e7a029352632ee74003605c18b83a930a28d8884b15641e4bc52c2d8318c12000869b162628ab3294143502cbbe86343dd06a4183426db6d9549993ad94e358ab0588abd23248484e30493c0010d29e3c62ae01fb801f8250c3cc34006a81448c2c6bcc0400d93052c8aa063563cc4563431e0ca136d6090957a4f40700d87986800d50283bc05757fa50aa554b165d62fe2927a42c9ab0b1af5892fd002bccb3561d6142803b52c25275529b2d834992b2099a90622520539b02afe02b38a835a4ae88ea01e01c4aa802be8068611e57b172bcabb834865aea27ab8c16570ab9ab89681e6a418894804199694510602c203a80f02c576b5a48cb213ad99964c09b80742620af898ae9c49006d1e1353a2704740001a93d8004f3978c1c794c14bf4d9981998110d213834420162d694ea4dcc84a2e46829c40ebc2793429e7c06100d6f834815de56f0f15094ada2a35ad5a4e66b3ab2b0158cb4d58499f888402c5ad3235909440ebc2785c0a258453c19668f84ea464a2b91a0a713017708e2daa0202981110c3b20247583520c44a401ccbb4a2375c8b95f814d0deb1560abd2127408cb188abe03eaeaf80380678c41538bc1e155b0316025fa6c37eab28a5572a72a5ba511bbf029abe2c1212744daaf5daac5722eb582a253520c98291de801867d17e97d9539dcb6971a47570005f22063ae801c51353c3554734303ba4f57966b04849dd3b558ac169c80d0c33823a4140000d7b861001e10314a72339a94d21b81e2fd530113a27430a57891bbf1105da8030184abbc134769d31d5192ac5f76a09e20ed8af9609093a26d58a4655eb9175a9446ed51305ac1a9062252054f320c0bfd3077a01a93d95350cfa2fd2fb2f2a5aa49dcb9d74351d5144757077c10a86240017c8818eba006044d4f092d39a181dd27b096294ec8582424ee88cbb5722eb58280d0c201af70c2015043c29a40c002c51980ed85b7e1a94d2158a610a7e3a2a7aa76a723b25ea0000604407a6e3ae2ea82ba26abcd000b4d471c044a9968926978bf9f85de5da3861da134ea8e98812e25ac12127458a4655eb9175a9446e881ca9a9062252000f4ccd964ec99a625b65cea5e1e7d3d03027a018d148bad4b460c5249a9b2a85fd4ad4a549cba4bdc8bad5ce1e0c09eba18280d02a0d9355ca2ba5ae082d9301a4a3922ae5c6a46a425c2a3e3447886b04849d16291911cd483112901f8c1646a55722eb5288dd1018b3203b01a1b9d151d0071368db794643c5be4a5175152d539d762e656e96d820c4c05135111cb50f1d9a1a6ac148b58a4659060582424e81b80d0bd6ca858a2886fc91a955c8bad4a23744062d58183a1d484e0f82610624d0b8f80a20181e05c955aea1239e282724b547658ac523207b112ad071012d30060464aa52829cc9cb60083a1853f8fe61184d70386efc91a5c0a3347c00e103520c74b40c7343f980034a399c001654e38089532d12cb7f3f056cc27095c164e64895d01109342e1cb3e02eacf50113d9fe0b256c0185559a9fa2727241025245658200df9234e28ac8e18aba7d964a685c7c05158e00c80b095cc0309733fc4a42958a30b0c485824a2bf1c72fd2a688097e48d4cb3e471456470c55c554b25342e3e028ac700640584ae60184b99fe25214ac51a586242c12515fa7b97e9534404c2526b22550c40225c742137f02982a5515d288dd1004926203b992a29ea4a4f30e5214f7d188e74280e12537732940ae544b4a2377e0534e440338240281c0f4a82880533c4bd6617c1838dbc12d9de9da2f62533ac1155e970d96748b06fc90474a2374d483166ac96c2df6a6d51923512ad996c36d685b2ced3906210469e8a6aab4aac9844309ed08168a4028350126d42c22e3dae26738070c5a0de95d8995255cba06dcacc6e4adc019c975215c2ce54e34e1053aa1c0401ad1d2035a82158ec92d0d5159ad4680310cd30d39592956d96652c8161400201ac557a464312c3763a21c9be2965e4dd7b26d8e6a3aa2b35a8d006217b1d01c286c524b42b26cca55b6041f42511bb535b1675beb6106a4fcad451450d364e04dca6ba6a8e0806189a6601315daa4ab92c15bad29c961700e300e2cd14cf4cd4cb4c909925a159ad46803135a3564a2376a6b6164d9905b31cdf5b0a4d212d7560aa113f2b51a900f314de6618030c1bd132a4f415988a9c14f686ccdc038c0761bb1bd10d84dca60a5f8dba5e92ed49761303869c301faa26a566b51a00c4194e4694d41b35a3565936652adb020fa1288dda9ad8b3a0b648d852c8168a40283d06a024da859dcec117141751ba8399769725c14900ed065b8032c2125a8a3ae8495792ccac570366604b20d916ca50cabc12a8a4d76115747414eaa4930d394d8480021be46e240035a3a406b5042d5159ad468031a7234a6a05ac9b32956d8ab4aad65648db5b080e6c414552962003d400d012bd2b52aca9cb15b492123a465528012c9525e4a7162c8bc1b2ca5090d7886f80dcca34a1bd4d6c2af5518a28a08a1ac8961086d45b1d59ad46803135a3564a2376a6b6016c92a8ac949a42524b5d582a845044fc0a4d4bb9d8ea29f1151faec747417084a92a744449869ca6c240010d362b8606c3a0295322128058220d4a453f34c4ffb01c2189168a518a2d90307606b59642cd5aa90e35a218fb1e63a8761b8d9841a5016d0650b589048201b190a19b6a01352e0e49f49d0c92a022c8c8e090482886189c280071642bd40709e94ba38c69936b41516926564b126744ecb052a3678220c96e0716aa30978968485f08862364e07f57cc2147207b1992e50a50650292a3365828f6c2498c9a81401668ca445062b2440387003d658d26691e91a916b4469aeb224685188dad3643ac8c5201ba8d13d2935a2429688f6c493b026a5454b20f8828c9064e60920445449d1b521ac2668fe3428fa5268f61908862364e07f57c9f1862723c8a0d44175228cb16547b6064d40261c00f5963499a3ba3aa39a38a37a368cfb911a6ba9a134d4c9c8b2078a18aa352ea4804e03c6b13d46933eb4131696249d8032a722bea8b19d2c0d2894692c3981139164071431546b19c1ba8d13d46933eb4132329696249d8032a722bea8b19d2c0ca892752c3981220a32baa19048a24544464a1003701f007086887318c4469214274fa8428e4e07f57cd8550e03d8ca8528328119b1391b3609ec648c202cf00862a5000e380955917c9fc8120018a1a299927f19727945d4ee04e2e8a9641d16d164645648ae2a5810e8d61aab0511c24e480705d3eac29f1384551fd5f29c04cf119628a7b0071c5645319945119715d8459323154e17500e2868b184cca278cb93ca2ea770065489ae444b449139174ea88ee61390462a9c00cd911510dc82a5811310514afb0fc540a703fabe51ac358a2ac2211b370be9278c91c142409388c41af2788b35d5189cc1d14c0d66ac8518c310320740b7234100eb2ad58830f4654084c9a1da1c828446e12f2321b8db4145303590a2d4627f61893726b1a092a1a9348c8ab8b3d26a1c4624001910290cd0c49bc9b4721793893793682431a445503237514c0d6428b55801c2d26b1a0929348c899cd7120b0ac7c2030a43f499a13a12933a11932998ed2289111c310328a516c0d642374403dc608c88f99880674da45101cf04d14a2d3f3075c109606b3546306531a10c4d3e421021ae307c502a26141d18f41b184528b4fcc1d7042586206606b211ba201ce3047ccc52f92d8feaf98620d2811b37113ab8990f82845a3e8a60c92e9414862a18035a3a481b5042b1d44a7f57c8df0c60bac14c4d48302304d2c95007ac5582af6b480e01931423883e4d095c48c04488bf468c67804ac915ea6162900076321c0c0c98931160a9808f565a34256234c6b681e454115ea616280103d9487064883840d50413321343718ab25841e0648716aa3097896888b70c6989a9063912d80e816b155ed69a62a0030e565e21a091808a0d602340a24b540dd32b4d313520c8830f6088088d0030a23d5411797ea3340f232068a2d50030c45281628230968440d5040932134370a15956aa3097896861a9062252031d12ec14c4feaf906d10c072594054034012a3783005d5e8066824a87295c48d4e488bf468c67804ac8e9888f6005c1358b0d4948d483080c14401fc62b0af4c2988ac143a954703fabe5ff80f02c500191d53902291d0a522a21c05fa9d8cc35562604343a954c14feaf90ac959fe94801bfb471fc890b808e4bf4b4351026298a533f72511871896d017170d494a98876c144019c6130864feaf9352fd4fcc94c634944854c4b68fc40991d539022055248a10a51aa20fbcc0490984a435712091f942b0feaf93f200502a702b4563a211142231274712040e07f57cc0d5022111b1a1b8c54be9278c87886aac144710f92050d48308017d82989fd5f2374d6ab02b58ac455ed3003341253ed24d3eb12320d61b4e580afd7d21a24b3e7701f29f191d9f09ef9ee8c3918948570c40cd313520c203051ba2008e307e6c013abd4c1816f0615830a412f6d4c542c53163fabe48c9ec88f8c481b3a20530e00c8ea9c81102a9248945048e853b8882453d73017aa24261264486ae24123f3d3f35830a40b4c542014c3d330509ce14c4feaf97a203d1e9495840b30604c5001d51e7b70f343c476bcb1b22888fca60c0b783079278e85bb800ca8f14f0c6c2fe1ef04efcef4eec6c0aee4edc8ec8e5b86028dced550123a408bb34295fb100d4c322352332312fd45e0e47c464af5608dd45a7621ca2884bb800f690848ea9c80d283af3ad143fabe400c31159148a089c64127f57cbab3a90e174e44a44610374feaf93f307606a81109c046c686e3a52f52fa2322f6323a30c05087c5a989a95e2b26a8d3d74201e0c8053ea018b0bc804b9f4151b25dc35608b9d39b39955dab355576ec1cb8688a1ca90805aa353574ac93e2e4c45ce447b572ae119a875486c38f21b2716ead9846b3505d4e34e2d52498e24e1c1c5aa8ca8a86490035a3a481b5042d3d3520c59ad4685391a5355934c696d29a4ab1560abd4c52122a192140e001843851a
def w7 := ml_ 200 0x42000000240810018241c01c0000001b081b1800080000a35
def u7 := uo_ 34 0x4012309e17fe5005185140ef884b4cf0bc94004663185130ef820b658dad73c2b0e0f3f547cf7de011989ba8c28a077c108bec6cf0c1f58046626ea30a281df16d8d20010048c3168916a0f2c75dc40088a20fa43636e44ccc51445a83effd8d18010048c23b88009988ee586ac4112ef83e88c2199ef43b87ae42104437fe900401230a29233144cb022d388280483d1096998e722fb1582ee480437507a2118e44e6e5c8bec562a0083ba0f4424a450083b9e48c020ee7909497743e30028c2f21e53ff7bee24e72ee5e0d2c6cbe23c290608c1e43ca7ff0a96914010043763794f321dc600cd09a1837c433145abe92ac1e8c116d5faad0cd0056cc5e422d7bd07a302be720ab55ec015bca7bc9543331c8b46008cc517a814ab07cc008023301c604a26e1f2c5a2c6038507dc83e17ad1258d22300d96f0afe0fb908b4763915d61b9285d178dc1dea460374c695622b85d1512a18e714f31ecb598460374631e44428b47
set_option maxRecDepth 100000 in
theorem c7 : cs_ 200 a7 v7 t7 w7 u7 = true := by decide +kernel
def a8 := (uw_ 811 13 0x262009c0a514b94e4b0510d88613c852c0a4885815e214c00641b2096fe1264c3948c24a12401db5f98385ed2e3af35afab77580c424ae810d4c31bd01125ec6be048d902b5124c0a556ec0376bdb5e9af2b466402f65af043206d31fc529108883affcb9641188335285269852f58a4a20b1048819b4009a4a04c204889601215c7b1f9aee120881047e20310087f82e61fd0fd628c3f023cb7987dc3e823ad7687caff800a291379c3e0a4ed75379042a1ef0f60232e8cc88c612e697a93066f187a9ae18fa5c587a1b261e6ba13781b2c0c90f214843c53046ef4c08040ddd0f008e17a488a98063e34e61de11b147c3ba1da97f2f40a38dda6ec08d35d0bcec7b375b5ccdd40902929ba4a3cbfd04e179851ad725f214e003c28c5caad040280015d412bd7f90ec87594dd658b21145c3a8dd0d713738431ae0d3569b1b997f6d5f874b1e85146bf69c43a051297e6b7801e1ce97d085b5ba1cc04708c9b95ada28868f2c5568a422025ac19a68d6c872b5ad74e0424be1b1c898b94872004804e2875fd438c9fa6e42f28a19ad4c796a72db850a4b3371af201086e20702e4c860b2714217052f6c78141a5e89a90e24bc8a08dc297821a0a04dc0d1508c438450002f4bb90ba1c10df4bb134ca6d0de01ec3761b807a5ab845cd810db36f9b79a58bf986d34a587e0f85e8a5d58eebf82f21b3e1b29744b98355760b0735d01f08a05e32f1013163848e2f0a5c8da897136ec361ad206086b81744fe41e5f6afc0d8c5b424b973c98242004990b1ad053525094758ec5e02e41604d78b316b392dc82cc754b8435a1ab0d4230afdc02cc2d13f359a1a60fc5a114d022c5335efc3484fb0d15f7354a1a0d4f5e295f0b9296f13e12781320a36a3c33c4f627a0511618034bf60172c018ac1154b711c4bbe96d26609e619c46626925b174cc7420589e219b0cc6b293084ee96b36e35700c6114639ac20846b1e63910412d401d2d81b092d2bd7599044ca64c3713b2d70a62b6b6991adca0e42f26413452d001c695b54c83a02d003117e19627501997797d6b8c368a59ca1059c07a99140746db02c82840942745f51b68b982735bf14c0bba9666b200b09361022ee3535874b6d2681028a48b5e361a594b5ec410042c46194b02629acbc134b3627ab1c48484ca213b1c0db2c6f5f01488224b982411b4e19251c6b1a5916c06d813916e08e827136b89c1628963637176e1909625a811cc4dec6d4b0b4dd7de46b863933d6ea0045e9103414026e599924166eb4e228a580d664a6008ae196ca049863027d6cebbc01fc314d760fd2ed349d6e65d9084257e188d62243b5149dabbb07face40904146aa90996e90c3012946c88cbf563616c97b8b045f0b58403e40200492ae184449088a578a5e5216ae90a163e5d821e975cb6c5be5f11258bac46801cae5880e0e12eab0b16f443823caed8d8a08b35b128cdaa50c58e9b058ce4193592cf882640624a9b3577c52e635c30618044036b1339744b974ae94b52b801b20935808e4435223ad656d211023e3578872405229b1a8b724c52e812d88fac6429401897e845b29600c5616020587b4a0888b5622bb0758ae4bc2270171712b19236160d844ba55be1708ba800d0878030934c1e01a10f97e6bcb592b368b6a42b5c02ef48b24ef594105d69eb6f631174d7105d223712e886244221690e9614b0d21f90ed79e40020ac2fc9760175c22fc97e2d2658992f4808b4d20190040fe41a698b11013c429221acd48b4421233ad5490000e04eae357b4590587107c970506000102094e43320790dc8125d1592141495450323d9154818d25240927c06a40e).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s8_0 := (ui_ 56 0xfa822233d0d00b4aa073a08542672704ec44a1c3060711f27324948131e45c5c177626c95010cc7099e9d1a4b9a373c385a4150526fc310).map (ng_ 0 u0)
def s8_1 := (ui_ 53 0xa84a8abb7301b2495d6e896c11b14b0f288112380526049b163b1d758b0b9c00248c681b84591976b7719a96b39d778f149785940e).map (ng_ 0 u1)
def s8_2 := (ui_ 9 0x61f201a02210405).map (ng_ 0 u2)
def s8_3 := (ui_ 47 0x5e7c2143261b4578934e27533983234c25135446027e49980f924a9d719c3e416f6e2f354b37481d6a3f57663c1a8b).map (ng_ 0 u3)
def s8_4 := (ui_ 66 0x747c16aa0aa77b3f0e0f5c025b904c525615126663556d10650d094d57226e8b54a93b181f738795a6a2410196ada860065a444726484f51086a6b8e71508f49534b).map (ng_ 0 u4)
def s8_5 := (ui_ 50 0xadaeab91596f7d8a7fbb984c3f41856997954e2c884b48429b313294756baa6ea3afac2f4692446864584d507e61434f3040).map (ng_ 0 u5)
def s8_6 := (ui_ 17 0x142d113e173a184f387810373615134b35).map (ng_ 0 u6)
def s8_7 := (ui_ 20 0x140d0e1a1211130f100715181c060c1d1e20211f).map (ng_ 0 u7)
def v8 := (((((((s8_0 ++ s8_1) ++ s8_2) ++ s8_3) ++ s8_4) ++ s8_5) ++ s8_6) ++ s8_7)
def t8 := 0x56006494687078264c84e1d829b88af051c72a897bb9748e365073dd296c6d690b94d1b4a2c7d22b5cca293b103ca0f9fd01f207278dd81059c44c5000cd0068c052148068503e043a1c66b1f5109de6c4a3d111ac00c2704296418d42970c52b2c9ac96c9270674626a3f214878f187b39e54a4b2b06476450a39cd85e488456428063469a381c71a1e0e432e106b9066021d934646510861068f9566411e12c63ca3d642c9d22b10b412573249b630062cc82edb0cb12552287438ec25cc49d0649c210033825faf66c0cc7429a63f63d1bb1650a26a21ae8ccc9a650100d7c078c767421a45642c7128e960b170bd947e340311aa4d443471e51eb2164e915885a1a0cec699b1296cec1792247d35a24e43a8347c9b101e09ca53631871c951ec00cd29cf9ceb1b9cda3a8c5613787320c79120885b1a927b1998c8543b2952128543158c2ae49a8e9a6220034fa176c81b865722c623c38d38f1832d28df71792685300dbb8d0786131c16bdcb87319c9b99289ba8a2816de04293d700b8b58aca34191590b274c68bf36252d9d82f24441a3e403c5234a73e73ac4e8ea31584b9b063c8e658952871189c8f1874857031f48ad71089766c4a5b3b05e488b0c425ca04e4eb41c07947ac42d0db5c841a3e51082e8563afc1487072e0c1372a172ab403c3f9419138d8ba664c880edfdacd425569062b91613e4712f000696c91c634cb9c29c392b9c0a3a4b5e1be8ca89c829c08e806e2d7cc3e72a7264b6c3a18ac26f04e5e432a20e5c4941f17dca9c992d89c862b09bc790ca869632b2508961242c9d22ad07024524e41a3e49aa213c23770db0c9c882eba1b2370d3992968ab097c65d85d8557cc26c22302c1e0d2e3d834384b8b8d25d60b2a05894c6a5c6e091156073128cd894b6760bc910c7908ac242c7d22b5ce41873810dc03f62a1c0a25e782c3ee3262be2c10322d740328d907a174c0b018918eabe144f51199849bf2e90b2748ab41c0e04f28f524e23246e8fb5ce420d1f28849f02d3e85d742ff70089ed90cbaff807941911935fd1a93066d25f2bf64ae3ae00c586967a9992eebf28c5f75f51371ad22abe6be2bdebdabd6bd2766a68040cdec19410962f38fbaf28a48f171a483e6bc6bc222abbebba30a2b21529910a80cb4ca00731e90b2748ab41c0845607947ac42d11f6b9c87028347ca2124c17941911937400b162591a572b174cc990c8b511c0cb9680182171626ebe6b12ab49a8722c2462b89781c39c28ac92b9c19c089a8d0bc23c92807ac19adfc955a4d413724739161a31525aedbc8df46544e4508edf03bbb2091f6b9c8326322945011f8819169bd85e82516a0f4b001a430d504233478992ebaea9f174d146f2ba0df74468b9e6137344bd72c66630a1429250ec5c8d119a6400dc6c5d3320d7c06463078062d3c326e48c6dc73613791251943ad1c9e46040eafd9e3608a1250a6fb2164e8f694c4021e442a121aca624d00603a813966ee342511e184c705af72e0dd5cc6e63a74d714039d13712510c561370c41c0c458e6945a021b824f36f5c15bf309266d20c3c63a6b7a3a20623148383a0d1f258c359b1296cec1792218f48593a455a0e030e7027947a927119237442d0db51f5129012b05f6d63c209dca8169f42eba17fa676c880ac189be2151492526be01c928d0789f35bb007402eeb72a62a2db9b39b4adaa10416b646a2c35d359240c29b3a596cc60c32d88232eea64f55406422b090b274c690eb7d01ddea81383491cb0f1486b5e3264084ad6a81dc48a00daa9248d1186136ac4add48e5a921126ae870c906ca2628da4b4adbec854228ec4cc584838d06a68613d48e211f1383162628da666304ac65496ad3ae86868b424a305b1807b4a72201d3320a823b174712590b274c690e81603ba1a9924ad1ad09258689e6c04a1826e36a6aeb20824adf64289605806624e832520998b09071b1741af80c89e0e0af04d4634c29294b2cfba1146c224a3e2384e1bf31a191cae0d04cfc25068f95648593a455a0e010c594017a104074fa175d0bfdb2202b08d4626f84a4d7c019251a35d35b0f14816258d6460c6156749dab85cd9b2390447a1634b20d1f2a0c63d2164e91568380f28f5885a0c690ea1148a00dc4b5535324959935146083af80c4849a7bb891cd3468613d425e8e12b211f174b2e3862c13118b12d46d68d2c914df4588347cab108ac08ac8506c0777aa04e0d243c5218c88ec4244cc58ee24003b2aea74184cb0d0e15123d211f1388a131036686124bd1cba18b34546d2fa4b51825626179b2c99be8b1068f9562115811590a345a125b2203cc49d064a4133161200580e01cb0c2c59bc24120e8103347233125181b001d5fa250ec52c7a78de1208321d423e27048d1447e9da059e0503e6c79ca4afdb1ab00747a422b090a0df3118ae162c8bc2d407502701e2644763362c131450033430925e8e5d0c59a2a3697d25a8c12b2243ae159e8948202694e65c1a19a0ac4ac399f91c908ac118917998a42a1d1a2d092806624e8325227058b0a8a4ed3c38567a25244079b1d7292bf458d8039e51eb2164e9156833b1b118738124e23246e422059b1296cec179222c2216844a874a2fb150cf05857c5808203b391815833371235810069f6bf82ed92be91a8c2abd920cd4ccd5e460cdcb048c896bb90eb3700e6c6faf8aeaea240e8b0966a666ae6e82335711bf125031b02fd3401f311899891799048c8b46040f451bd024c13ca3d65ebde99b253ba85a3945304061f538c575aada4168904b04de6aad2635bd074008145c1401ea55e28068c08dd6c166adf83e1522a97f36170c403fc4652a1f09083295493581c1e51ea7b420e427e8d3f46ba3fc2500e2892156d56b1f1348d498e8c02d3ca3d60054ad2de21b32f21d5670b11db4807075df982388e2b54d3c60502aaad0ed2305a2437a0497a7db253ba5141b880a810fc1e0dd1f9822182d122511c36d5ab1f5b8b6937a0497aed9eec94ee9e51ea7f41be0105361159711240b89a9e6b280352ad86b189cc3d7de20f10785f45c2f6ac21455f06165668b563e90502d1225189a9e553a88de7808ac7f5b08a418015b8b6958ac94eec81938405c41000d19c41e17d13d17b55d4410b298f89df10900173171918505d556c2a6086e386da6f4092f5cf44ceb03f808ad124f28f53fad85c229060050ae38a394cad476a8a489c0b448b54c33eb0464a7754005a9578a03a31e001b9d7ae20fe0bf9948f9b00c248145593a3ca3d6ab82c95542e72001969038b9554314a9e51ea7f5b0b81c1f144a5e1550a55300111850185979968f954553c5fd534107213f0b672609e51ea7f4036c2e01f37a0497ae1a0e6fb253bb2006c41000817f1606d039821382d122d58fa386e2da4f28f537a0497adf9b68e608c94eeaa11e2546ea07b610da0193987a725db883c41e17d1709e8bd851b40c2cad52d524b84c313fe608460b4480586d52a0b8e1508f12a2d58fa924af37a0497add9ae8a4187947aa39823253baca55801d18f000ce4baf10760482631313d0a368184f951c594b84c342aa85c474c545448f831f115c101679cc105c1689070a8478951ba9bd024bd6bccb4520c00ab563eb716d2c94eec804003a818ae10033d2463f389514c9c3c2faa8688a5c45c2f6a8288247c1650999026da4073be6082d120e1508f12a006a062ab563eb25431ab8e26f4092f4c7472995a8db5daa29227249a7e42a3a13eb14f8d3d2250ad1d24245717ca0bbc5a41415288c78143f0b4a70ba9089919305ccf4de81260cbd69ceb30e494ec7a4fc16d1cc102c711c4e737a0497a5fa394cad46daed514913816890e8da56a92e7947ac103830041673352630f51889403a950dabc0a00688c284b2184f859482c985c32dc31d6335408cd806da438cd4df37a049832f4b74520c5aa741813100aa021f00ad4fc2e459b66f4093065eb2e59a394cad44520c592b15929ddcc2457aaa482ae74848b613a5d52a0f816102861030d53900f0740c806a64529795370f21c8fd41a582c00c8008da9aa99990a989b2ac1a5ea5a41aa568734a549c412ea9528a63e6aaac69282ad235212990a1af11b2a5a3e5d243224359a3a2ad558580f672065b2f2000984ba850b0b210063f6488a11e2a56024422821f203120cac1863d28d803532294bc910880d192770c2db2668b8bc88085032ce47ec911423c54a5e488545487c48189754a96d1e586a6cd44d444a858f848224b79e48765c44260cbd5dcbb37a0424c6b0ec074baa553aa2906245862d56878b691cac573a424b4992bd57fa934bb82e805a1aa1610342541c72541483d0823ea06121713f21fa3c4a92450006064cf98a8a10992c8012d2165385d4504226224c1734441e260f000c3d40487c480bd018b294063554520c48ae7616a394cad45be64aa47aa7d4f28f5822c93ba0da956c2955389993c55e4ff15527358812c0c002d604f80e4081434fd13f2eb35d00c98c2101c0b8530950e83aa1b31d151038908f8ed929dd3fad85c0170840743a00e14c250ea86c282a0612423e13842a648d98d98ba7d98c94990ca7c9ac8b12a2748d90c98d98c98b83b253bac141d45096430a0b1f0495523a6aabc0a2a11c25448f803123150f142e2a31314090a7b8507c132584acf516d06874b69aab253ba7947c8078c55b07428100aa2028a211f50eb55472b1484969229063253bb200ba014407ec69c104db0c12215006d44280023a112a84789512a11f4902a99f315142132590025a42ca70ba8a0844c44982e6648751ccf30ed202dd1a3610b880b9228278874aa100e778d09318a74c19d168fa8747800e24ed10d140913ac594034d2244ea939449d22483d0861e9ce9ca0b38c54240f19c25da0c3fb2582aa40bcde81260cbd4ec57472995a88a418774f2c9567ac1d064234bb37ca5448944175db374224b780f0a2e74db2a59b202c0369b2466ba18984b0af6932559eac945201840a1840c346bdf441a9aa864d34d11f54cf1361661299a9962c25ac180288199284044520c48b01592a91fe9dd5cb00646cc74c515d56330cd1660a5f8401000d84a5e97f9a09a00a2350497d8225d52a8a41891602d518cb257fac447b0564ab0733d73aa43ba7946059c7844f5828ac8821810280064c1123b57e80cc71606142cf07000851c02c64a4f40336660267324646aa50a08516c49769724baa54028810fb080e4b72e30517ba38aff16f2091216cde81260cbd45c334520c48b016a8c6592bfd6223d73a059e51ea8e60887438cd40352a664bc5db1c460080a13127abf4284b200430ee0f859482c985c3001e5a85737a049832f5130bd14830f2806bb64096f4015f65b241200a550f43a1c66ac447a018a66f4093065e8568a418c9460082624f402af928049805ee1e2fc96622a9620f2804f37a049832f50b09d14830fab253bb983ca3d55a9e72012f51413ed02d249d016a00492bcf0528c22748f978acb43680e018008e8b92b52ac5457992704d039c8c44b37a049832f50708d14831929ddcc2b57da03a49403c19d20b448944aabe5822726607fc706008292466607fdb863ac66a829989e51eabd52a4ae5589411012011e72b54520c64a77522ba17aaa473a198265b40040a5e28125ad29d0340f1f2cb52aa01e08061d4388a179a00184d58d4a52a44b05e24520c40a8125ac474c94eeca34a12ef00e2008006546107e527c80c534a05d4e9768a127526d264197588d952ae90456adc92e00aa9556fd02020127947aa0110132556aff42b28e3fa4520c48b01548b24eed5188c64035ce92a54acb47cce96e3c100a8055b24c10107d248994c8f48d2d71f52a56ac9460082624f42e80591640371358a48f94a21b48cee2607fc51929ddcc24d61322483508a2190a5148a8f97f28763ebf17da4cae0f2438b497280f01d24c791c1d0191c4fa853184d4029fb430030040086918f0e212141b090a552d02e1353ea1c90618020b396d971870a3240a3f911a0842e10692ba247947ac858fa457f84644c8fa43a8347ca2164a915febd55be28201850fea40bd318885ba0ba18432c7b030300163c8fd8fca190821a0d2000e0c010b6d1dc57455c90594858e30063a8587dcb651cc1942e8a41a3e48ac856e0071e4e80c00af34988006039068f96e1e51ea40445642b257faf554807947330030000e0c8e200b3c2623030f349085d400464a845fcc6f1e51eb2163e915fe1191dd62006305db3c1628d3b022b2236bd018556840a7a35a348fa96b9023d64a4c49e8618cef43b23284bf525a1750010bb97b304de856c44f58c1501c700e4c71542138465c06d6a969a31a3080b45a3e5784e566ab0b2cb25b401c03586801f12c545f3215a1f32a3ca3d51cc137859445c0062e9908a3a4d543a8d4f28f5040358b6602c72d08b959b791647c4c77715463254af97a0fb11a81c903d6a9698f68f29578c1304172e1eb03638e02a18e25847458b3550e9e51ea6f54aad11132cf0161459a596592da00e8c5809c58e7e1171ef1cd3c6f00357a802bb2c50e95a3a0e02028ab1043a21d3ca3d41ab150405592602000077845c38769009d938004281ec44c1304072e1bd022c9572552adc1897b50392744524f9e51eab0445cafc7bdbcda0593da00d168f978a4e62b9619687c515500046e18ed518cad26e5e816c46a0724c1304032e2295823de0b27b4b14b08e69bd57eda45313b4d543aa54b1a2882a85162a3a4389c57a7e2bb1e134c125c076227ac6000cde81164ab92a956e0c0e238cbda81c92c205a745569ab1f50e933f81455a3ba202f089980a5551938444a84fc89e3d289a56a3c44b222248ed8eca238011141c043122188a959a20a1fa1e8ad8e2c3b1e52b14405a743ca3d4f38a09003487237a2765ea0a4b80004109ab1f48f9828348a8f92610e1400d578f29b813480426ac7d982454984590614fe2ad0f10ecbd3ca6f40821ce1902400c3001ff801553e22201cc1505568f258457c714ad803462a93c360485488510f43b62ae001d907011482ba173040afc3184d4833ba22637a040c10f1023e91586e41a3e510cbd5e30d4079e329b4333d2728070c405c2f00f9c44a84604140054e3bea2074431f50e9d7680ac82490d0003808a46a06a253c242a6f408189824563ea1d1dcad88582385a856a230d3bed20014a8385d78cc1f81bd020623e9151e131068f91cc030930a470552a1389e80a9885813093563ecc122a4c1ac630a04640601dd1131bd024e10c1e59028850e80660a828147905b882962be546443d088950a128eda11a1080107c1c041d9520ae974d58fb3048a9306717c280f9018079640ce137a04432441e4bd01c03a60b119074f0d8120e9ed2047d982454988446329a836832092544e482e53e82a296781113e2098a19c53a02cd2f137a049ab1f660915260be2b850179c21821e3cb2050c910788347ca2143aec82281e166701350e81a22201ca88e2948b4054d4421600d4d910f42aa8162ae3229940907000754a3c5039a7273d01cf02aa6124880ad80837a040c10f10260a0d1f245510c7d43a2b8431184443d35803806124ad8eb8ac8868001c04523507cde810313048ac7d43a29953157155299297140d0c274900ca541c004011d53ff510c9d34dd3a22aa09254c18f6cd58fa3c262a1182931cd390200024681449e042ca4473d4451e2b3565e9bd0221922661f6cc111c3f22a8440379aab498bf5001cd3306071cbb545a78341604338a34ec03a11590fc4a79fe9fd980a89828347cab0de8110c9108abf90860fd023cb050826000d0ac75516741c0a68dc866347ee20e36ac04f9826087e1b9bd021101b762115820d1f2ac22b3540b00ca88a78a69900946072417800e581e9090d1fa8e2a6cbf3289249824566a8766e5882965fa01ba308fc4b84e49993c644d3388403b942922e4549092d0033061349e323388403b942921c609ab2f4de81089987da1980634381c7300c8524be57083507200663ef0226938ca210e180de810893542f982494032a229e29a6402507c848e29438e19f492903afb45c2b9826f4086e4bf403743eb610e08df97cae106a006602268c8ca210b1b920e36a0c48ea850641a3e558a0c45459905daf041301e3a8150c4c0da8829508066005a3437a5ea0a4000836bc4e03424a9ecfa4f9c48400086227d27f0d5da0198140816e2068484de8000a410317680e094306dc018c150800829f2cc062ed00c12860db8e03424a46407983e50c23af84dd80011769b9620a597492123a0004a08620613f8db8da88ca7d4c13d899159aa7947ac715ca445ee8b236cb0818037c67c26001d0425249e4526a9011472e17b2c003a347be21a2a5ea09982796669e13ea775eea64cc5544a1339eda5cac553a98409a0502f18f64b7568a9573a4253b803032414d993abd89cc104e210145293c2b55eaadd73a774faad900deb8d8880bd17aa35a923d328093d12d55a2b354e809592b15e79e69e59c810286792101af2c154aaf47ebc77f0d69e2936808a6f3c33c1299703bf3bd3bb233c2774fa9e51eaae55abb91412b179aab53a9db9399389e4a016e2007cbc578201aa9081ab015f44d1336fc2027e352fa46954aed49bc04406a6d26b2693bd7661d335d49e9992d498aa89832f65ca9d012ee5d89daa674a0fc9e13ca3d4fecb59624095a01fc1484f45c140018caebc994ec5783b54a9a319d271b098542684bc80015d49f93c2774fa81e01af14a80f205422008103e2eb71020087b54abad1a7481328482034a7561e3841da68c68401a80cf87493b26300133a4e260cc930066c007d01402ba93d2d43caa75309d29e13ba3875274e332952e85cea9952a76472c81d284097c10f60e1c025d001f420
def w8 := ml_ 200 0x20000000018a4800000000028000003000020000811b80f
def u8 := uo_ 23 0x2634e44c62ac852795139a268116e0fb0012ac44e6892a1ab346087e79513c42345168e00a2a33104c9958d241559180dd1e544f1086b38013316351821fc421ad169000a2a3313c23b81331a5591852008f08ee6350f53a2e24e4ab230bec84c7959ab80fa74712bbcd59630c347da3004e455644884e90d138f23ca52449ad77e0b4da43d8d46166a8a60f2b18847004ab12a227356ac4c009989e1482791f0b8982c3dd2008020a3041e66b024f002658f10962ba873ab8c0df4f00267970061e39773896631811331a83cff62d1d133c883ecd61e15133c883ece62014013311dcc6d569e57e87663181e431b55a7959ab1c8002394f218d8226fb07971b1c88488c0ffda43e05605
set_option maxRecDepth 100000 in
theorem c8 : cs_ 200 a8 v8 t8 w8 u8 = true := by decide +kernel
def a9 := (uw_ 923 13 0x1c54c086036e3aeb181a2c94e112523069c138a15fe304dc68c0b714e2718064c27000d87124dfb25da86c0c4df1c44a90bfa259951d37ac7f0a1b71192cc956e185088580295cb9105b845e258e18093789bb02601ad728dc16e010f086060164a02a4a8c71016418000d42c716326e88d01032ff93402829b94dc36fe2feb7d6df10d964450022436f62fcbcc8be902d8165450348b14dcedbc8be45ed36f17a16245e536c2c38bc0b085824c13878b0136a2bf26126d0d3c6ce2f09c3857d1772ff45d93666b43869734e189b28bab6ee2e82bd2f426c5360c936dd16e4578db94d78aee2e6db86dba6ba2e45fd8b893f4bc85dd2271abe2e0db624836d4280db45d58aea2df16e5ee36cdb649ad385ac99b62b60214ad9968e00e2a22f362dac6726280588729ac611ae65b6116c09fc5ad744daf2671c28e126d24d5c5a8e11169383925d81413e15ca6a9b5d1684d493216225304d41c1934f1672eda69a2cc05036d045457063f15b84f456cc928b2a695b5a52a4d204f0a391640510ad5a8cd618b1addc5691626d645845662b24d1c5822be2b16d5911c5605e0641457855ecd94d1268427715d4d04570e0ac786d5456e2b4b066b8c565b52b2d5c8179a2b0da88abc558274da78aab24533e0d764835b22a813915726796285fc156a6758127044ce020191eda68a9c5489fec645a99229a28c4f595acf9860beb8a88ab13362ab6d2c540a1514f245b69229c2aa8a6936024514c09c452e2951498a4368c26e1012fd940962c2a9679451e28c99a696b68a28ad596abb1398a4b015e391fc5511448a1ad2d91cd3a2a1c5096ec021153c506280d5b89f8a99af4da11529b8426cda02fd44f805d13d58044f2276be420f44e9332c8d5ff44e57e0d7663644e226f136152003c8385f96aa44d4bda11305233a0b224f24cc367cbf1134899b6780d012120c265cb380532709468b1c098366017c20ac3d899160815113189816e225e5f76ce91f132c2a3640929183c4c76ce1c0c26ad9b8970294544d9a896c4b08464826cc8a84ba8c6b59b2ef49aed9809a3020bec4692fa8a8132ad97603afbd7d84992a11c08a82d9620511da2565f489544a49651285ba04ccbb246c2e7449c14f12614f82456505bb22d907e24a46121d2e21b2a50d09911b8e027002f9c49224629e0100248a700dd23a8a7624499428eb188b9013109800bc8fa511097ae32242b32639afed8e499336e44813240060970470a6456026a019c25b11f6ca10d623d11d88e11797feb1088daeaa23412c59d906c20d1195e42645b2606001c2640a8029c294c461af06ff25304ad71ebdf63f445d722b425c192785364ed2479b91b24b0c6c8ac6d746d905c4adc4a6abda04fae9cbe4c8c5b7445803e0075d800b16dabf45891bf9916d8f6c7263e22a420020b63531cc8a6c61bf4b446fc5b5012131ac8937d94117f098c268b62d7e6c7a5a711118de0a65c584a8be201c14d3019640b1e00111ac8c0c4c5f736297fb114602b12c0240085faacbc0ccd676442de5808bc26c4ae6da665ec6be0a649eab7c208b5ed90e4fc6c42d9009603b2de16b4046cdb37d00356d31135f904a490ed6f2ba4448db65395c2116560e04e221915ca0206502e9358a48b6b0941ab88806f9643361c0aab0f006262e22200020e919d6106f86c314ac868b0420b14bd7c4d856269484810d84629b4a805aba8213360d73cb052ef11cc960bea4c510ad64ab8037bac28b3c50688810340c445a62baea5b04c856c091a88a65f026211d1312010887b210dec52302b00158065318871010de8298217b6016aa4f75a61b108e4b1d29faccca7cb5e2f7b008ba0bdb2032d18866b7f6bc97b821e43f26a94f4dd2b735e09068832446219132803442461d900ca4e049581905566e4a759a94f0a765345fb1bd57c6be825590e190003129d12358d2d7f20112617c25d1088afc496e034232901ca66027213806d648127589b00564eb3f2e0804c85c6d66beac3882404f5812fb5ac6b8d00bacc493e40c296105087cd6023d90c4ba645524d102480a480216ae9413cb4d2099084ba44375a880e492a43d04e9004800417).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s9_0 := (ui_ 62 0xa68ca24fb02434357cb1b8b5b3375f696f807d7ec527c63331043a0e382c155e1d1216be2f1f5a6a60626c10c3b74a5049134b9d95000921c1453d1e1a23).map (ng_ 0 u0)
def s9_1 := (ui_ 58 0x989b849e96b36a1f132c29129ab43d07373e2324ad05169f7b48459c2e5c038c6d19b6213914349706a1890eb28a5d008b010b751d1b768f4b77).map (ng_ 0 u1)
def s9_2 := (ui_ 5 0x17180d0306).map (ng_ 0 u2)
def s9_3 := (ui_ 47 0x98204b3b1a3e3182391d23528c3d46212a677e6d2f29266b24375322923619834a496a6c93541e301b9d719c6f6e66).map (ng_ 0 u3)
def s9_4 := (ui_ 65 0x5c43b27c8008ae4415706d47604f6b1c2266ac3f6f8e65033c1a574c4a545563109d5b5a11125113624e6e2d493b484b0650534d41022031aa8f2f957b01ad0d1f).map (ng_ 0 u4)
def s9_5 := (ui_ 40 0x18f173c24052851422b5f985299413d2c554363949b7809066471759396aebb2e807e7330312faf).map (ng_ 0 u5)
def s9_6 := (ui_ 27 0x4a6723220b404f4918172e315f163a2b3037142d36111015381378).map (ng_ 0 u6)
def s9_7 := (ui_ 3 0x160817).map (ng_ 0 u7)
def s9_8 := (ui_ 16 0xa0d0e100c0301121106040f09131416).map (ng_ 0 u8)
def v9 := ((((((((s9_0 ++ s9_1) ++ s9_2) ++ s9_3) ++ s9_4) ++ s9_5) ++ s9_6) ++ s9_7) ++ s9_8)
def t9 := 0x22914a126e8f24cd8a0af2e0bd44716086027d4538d28846060335fa0571000402ab6329014a016bd58695170ae6a00cbc8a0a2591b12799b9892ef2f25d39372d391026ea476a5f3ad56bd4311a416bb1c400010825507d4809fb0b1302471e8e1971c901003141208683170e8a2e0d7c072654af4dfdcadca52f79388587a8e5e23812b5eabc91af2624cb9e4a64688a0fa5f0ed75a34273ea405286040860223c69442c11818c40007c806059cb52148114b4695fa80556c652f228277791a26a2591af2624f216308a98fb8fb8e92eb8d9c9a5ab91006ea476a5f3ad3cdddc4e32e2ee2ae26e22e1e5c688a28fa87600d219b0f906c10c0634a21608c0c08080a292c2fd3f2412a82b61626048e3dc3465c5fdc2c0404c03e122da22a1e01eea476a97361599b30546a30482fd45a1992525b1231991156300be0e71a00e5acb1716e0a2c01e8381b8092e9c487887dfe663530f1472dfa0dbed38df2ee37b6f76f51352396f30a5fa05516b01042214937890f82320a24a4b624633222ac6006e34ccdde1e3bb43b5f0e2dbacf43938e26e91cd037b9ce943afd02a7d480a292c22d5f2000403f195d0b99772f0772a70894d6941b800edbcdb5b8db85104ec9cd3abb7cd8cbd4b58a780f3fa39a866dd6db007b65b5c64bc6d56d3125379335fa8b649b440b92506002fd772894a0b99e24e0fa9014525860a8d46090742e24f040a82180a33100b806e7562ae8283237d0a521b20d9e163876cd700d0665b2d8cac43d1f296489ce14e0c0e474995010908ec8859c0b6487283d6fe24408d2bf5e0a215f25648a400ee512941b83999c1617866cbd40301e486830e3e66ea6fa2fe36826a11942493d2462366e63ee12bf5ccf1310964f0510af92b2003b944a5067005516b01040b00724a2424b624621600cccb18701088c42576c7701b8a405442432e6f6023d073791950452aa0840588a3164b17470af5602bf7180548ab99782ef5bba70884ff807913042525ac174e8c7532007b14154289734391c2570494a6c321318156ed82346bf49174ad2bed7a40ed762920c18470e3192c5d5fae675ca707fc03bc1442ee512f100aa296028c57aeb731104003108c16a506e1ad4dd4b3461cdcd244b200cd0eb312125510b36b2573717024054424d625967a37d6cbf459abc1275689189092a8445d452be592afd772894d6eab395d5221286af0510b916de6dad4e3f239b2a7528b5b519298e49c5d426fba7da74484f44aad366d64ba65a5da540d63b49b48b478e0e8d24323f088dba2da248fc90c17439f4e852b1482366d06032226c9f52023f88edc6690c47653b02417932cc46e826f057a40d020ab9fc0580717580b754624d36967d35d1b937a47ce373d9b29b6a73eaaf43c92d6794d980315403602dd518da59dc6e73a9c6bed1a2286c22a4149c8d39468243185aff5148dae73671006c457988b86c9a123ecdecdacd671249fec01322e81102a3d66905d27aa00b3642f662853345128ec624ccd0c6e233b1509d7cb4100cc8a3d3371b130a267339c2b8164a17546e6566306029985065e09a149643635a46c3572fa44a5365d1a92326fb96cf48a367359b215c3023092c057ccd204e596576552a9512dc54e9890c67d58a81608001192305ae531a5332186b6ca20a6f1e494101dc0b25832f04ac8036da175728cbb27b2680847c46d09529a28df5b39e8e918af562264d92dc023e49246e65a30e920c3ea40500b591935d3809259255854a3e450d7cfb652e47119b20fc3017092dd580cd0573ea405ee8812882aa4d4198224f01007622cd40322e641a123e842a3722a0eb79c866ca6c648a4b227208af8f28c4aed66ac7e90a0598d0b3eaf742a81ec066c82f344a28330449e023756830c13c8091d006444d2322c7a2d2e42a12b65eb6cc76c722c66c2c6ec6ac664964c7d480bdd0aa05b019b209cd128a0cc11278082591d32f41569ac627c280644b7110411c5e6ea934d0544a9d8634962d2ed01d25b15b14b1382989401e2335f18d2450f9c423ae4926852462d87d035ae8299dc3ade61b619059b203cd204b7153a6250c0fcfa9013f317482c051f282632c69322f848d8f93054617590086823aa03ecc2a00c104644ec66709b08b7983c34559057bad2cc4c1a0a1b85e07bc08001afd0e35735536dc161815816f0206092bd0ccfa9019b27e4fec5d20a4e4c41f2fc60098f070d39b0a79c0e982471a50066dd907fbd032222239b29e660d34cae052956ba6152649493d93fb01803562d0d804f96ff842dfd1632ad74bd92099cafdafc93eafbbb0281f09cfa816c057e80e08466d1ad9a7839bc432c959482d19b1a4c9afa910b000c00d646cfa901245d0517cd7c4326f79cf32a1f37b57ad2847bdd10071ab9aa9acb690e098367d480cd93f27f62e9051f280632c697e2654c79f09931791f1b098b010c688ebd8d44a666091c018700722001358c8af49eebf968e7ead4dc8621a35e73415e508567668abc667abc267e711e440b427a7bbc004079b209c5d31e6c27e47c9058d27c0211d7b1a894ccc019403ae32afc5ae8161c6ca01822efaee941aed9a79f6ef2ec9928b39588c57d23042975d75574d744b9a6c5d31e6c27f5239009057c262c634d34825eeb4b3495cf311a3ae6ae59a2860806ac5a19f4be568210b72571ccfccf5714ced70c9149882c5d7c262ca55ae985195412804bd921920ae091fadfade99caddadcadb8a80e7d4c8a3d33729164b175aca8d6028b582afd26070216d56cd6c56bc2f45c8b500e4cc9d1636b4cc4e0bd4c05985da62642b35260202056c891526358cdab161485b526a5a71891c7d480cd906e690c666662312476512115428a50c22844eb22e8cbd695196348508d88284902cc289513368d68567c187920197230aeb22f2f17a8e1609543600c0045d6751d42892d1c3cd5eb7c1b602824648dd66d6648e4606cb84816c05c007d4785950591164cf2403b01415e1192372f565a30e2da180022e7ba15426d166d302a917059b20c0fd8044c0740b2e006f057a400e2795fb403fa4449c9883046ab2296509321db030044c039717395a89149363d63562c7d480ee129848cb364188c45f4c75624a44188c2f54038f20b4c09a048306b0e46a28050b8a58b82de9478195968705e2f5b0a13c7160cdc64e2bdd6109297d4614626aaad581364181c51e4f2bf5a8d81502607f4888f92fa3046646a08ce15fd2c5626c24eafa33a99b3c487d480a490cd81b84a32960089a6c83013502b563c8801698157b340b38c1abc8a0142e25c00e5bc0199e008ea5ddac9617f286e32b14e6143c1c13ebd5780617e1232b03000782d3069b2927711e5a0145c3214613eb2957732e582b606000b05a4820061838411e66cd753dd2f35ccc9c61408006f192820018f95e3233c939848cb8005a60c927711e5a0145c3214613e92080183ea405286051a57ad71006454c7c444f26b7ab68a08b1307c12592b58d06c2dad02a3ea40482921ad2121e0f98bf9b068962a91b3403c1fc24698cac003b80122924fa9019b21c5fad44828f970440f82450472b3ac8042fe344b2809b00700d88f74ba823d04ed594c5cc24ac559bd56356155f04604d90e2799823361232a092262fa63aa855d31b31900e007e4757b24b589892806ac58a89384699d05282a09b20c6222f661e4e2c3556c084a0c2c6ed565ac1d848cb365801c4f3304135063663269b55d2c365014665fa9d6aaa34913553006ac58b98aa7e88d6260a1272e27cd611a311c93004497d4699b20c6222f661e4e2c3408585807045512e154f54d54b54954730954526d00ea18b7aa0a9fa9e911842d3b1429c8dda9ba9a9497153353152f04b03d9a5a10210fa9019b20c1a3b15b452c157e9611a81518240a01419e4cb3105d92b2910101609716eacd8c2183a2b59ea4c45dc5d54ac8401ce08bc5e4144b6a61688652844a0fb256948035ea89c54486887a9390b91599ebf6823860a1e570a3a10985d08b4dbf30610030f5416b070063e4b4af0ef144c12452510751083292e1012b505abb4684c962cd23100e818932cc57ea2d5ea03841b83399f5211330063c11ca38e9010e088a00434ee9768a2d99ca3e25eea450d487af564a0a416a014f28260a8c4028e9768c13e4cb3150d7eb0545aec3ea4057c898ef438bdc10aa11928a03de0b356489b83c85536a60600c88702d2572a14bfcbd543a8d8b1b3083411551f5606693364184051496182a3518240a0bf40a88ec044b4bb68ca8b9728f900e98038a0a18dc879d8a2a51242cd50297e8d4822c1a60a12b3722cbd8cc28b5130a0fd335faef530a2b33d742656828b4f4534bb944a1c60a4c02a7d480cd922a09911088075ead14cf2a25a45c688a87a309d2868e08bc5cc5b6108652800c8790ba85824f319a3921a42a2ee4a509065fa455deba132b414c28b48b58293020018f024f318b841731c230c9d4522c22c66a045bc20d2fb2ff1f45667b41c019715a861c05138461452a0a6721d1f60b40c994bf48abb944a15bbd741326c9f52028a4b08d460900a0152827ec1392d27527310900cb4af0504898243483a88997e815762f500d6081e1d829317ebbd741153622664c28b42126598b350c280cb74b6c5c56a038f0033565faa025f67c5e0229e9fe35a3a18024fd0e176c0022f560a4c5faef5d0454d8899a4cb315f25ee0e5508c94522d082012e1010063c9f61c11101f3e50021aaf5768a03074d81316715a897a28a9d050c6bc038069dd3dd4cea0093a1ab180d6871ef384b29034f5660326d2f5180e811009715ac991c111402f043576a70516cd853279ba93c47454e778af41798b08a024d93ccfa9014525860a8d460900a030a0bf40abb069941dd92b291002d582b7566cf50cc011d6768bb8ba90811b701302d2eaaf2b3e03c01d7a91e544039d65e29d2944e74b0868a9394b5ce9f883c4b408f36f81878038e0968517e06903fcfc035b23cf80e0a9ac5c079eaca41f004752ea422fd02a64102d13ea40488400c02d5de60336510a2112990139821650063e4a8a1d0f652d7c024e34217896ca5043c3bab9eaca4011d4ba908c0510c10b289488168aef2f500cb9828c2070b4c3c30175ea004424e574cf59c225337c8b420c9440b4414b298eabf40a82d5da566412a89b27d480a292c30546a3048051f883c0455afa0063c9ba304db1df1e14d907539d589919070444bade04e2e08b2a4d74d53e10486b2510001688296531d4fa901224698ca0b66c8d2698e28e1a6890057584a595d228237e99e8c29b4cd2c2658035629347199292bac44a5a4c74c54c33f0084b4f8a15ae4c5992bd5ab298eac9440b4414a00df816ae94d91a22198200c7ca1d5f1138a58088952fc5d928816882940255652bd4035beae4bd4c51a4fd2ecb441209a040c400c3258d319416cd9061f52028a4b0c151a8c120505fa05516a490fc101bb70234a32e40f8068f47caf196bc996e96a1e0490632ccac4a4b1491fe4af2e77e130b942429e95a956364a97a0e88e99e4d905adc49a564b8992a09a83293ea4051496182a3518240289257a80f80dc16f2e12801a62102c92250558f2478926c9f0491cb21cf1a0d929da0f422316d1d32e30f0e88882d6e22d0822948b2947d480da25180328328527d080e21b5284d7ab01442c192a09544656528b514dc00b08a01a60fb8584b84961254fa9019b2343e090a7ac86800d59207f9dcfc330f4bd05493a28b64f1f01c152f07a41d94b60a9948b48fa2c807c130548e2230d1412086c81a22b0322d083258d2c0510b0413502006016cd993644291a87c505c89040fd24f178bd40700ed1265b85c2161b13073c24493664ba4a80736051e049f20b0f882b258cbb09265da7b4aec8547ac2c2d64c0c141207f21a5251e8f978b4492218c5b01442c192a095402d60b364183491e38a53a38691a61212403564818e2483da85434d7196941916161052619824ee2405ac966c8d244a46a1f14120a16331302490e5325be404c1d21305a20652c96c11d5688a14a8906405243501206881020e5614718260c8512926a75419641939204524d440e8fe45364183d9f52028a4b0c151a8c120505fa8b57cb15263c177a1c082218fa0dd90b1d0013902d1886140a5eab7476c038071d42ec7b2db440f882df47e010229558f28ee66bf40ab1532037200c7d768b34ae82cc750118cc73091bd7ebc1442158009cae92ae3ea40488ee4848396877ac14980558aa018ea6490007b459a5741679004b64712244200272ba494b01821f52024445a105fa0566c91542203c7c95143a2d22965a20593101ef8044368de29b084329400643c85cb64124b294a3942a21a4a2d521306b616710d0634461219e2cd95862a64162ce8da4a46b5f16ba34909887808545aa21a29a94467153ea4048800252bf48aa113700a99180a218213945a109b28a4b0c151a8c120145ea05845263ecbc0e0fe878124d78b28030ab194b4610605a658884004e5749297e20f010ec8049e1006b44c118c77df48c259e29278d17cb445cb1a2e906be8b44b3c78c1cc800272d84163de0a3ac09afc0200f16cf841240e8b22b68ae00ca915514d144d43313c4b5a858410eda269a858475512cb44969833854d445086aab5b08086bf5dc909072d089516b0526041e0cd93ea405149611a8c12014061400ab012837004d88a3140a40659a5ea078160801c2293100d8484916201390aa8faa4912455d11d11510cd822a315ea7857e8821615520139052fd22a8b42080c8c5108159b2346c290a99f10fc7bc2c59680201481c85449bc7c12470087fd0f4ae4cc2a14d1e723443224f28afa30bb5487f521422c75bc0cda2c915d2321d81057c1d16b05260417e870fa90145258602ec412b06a801ed0aea1c9194c3402163a1ba1a986c330f96a521388232afd0e209aa11928a5831a4fa901772894a09fb1095a1e0a2145ac14981077ac066c846083f246220ad88588180f1f2f1618820c2f2c55d0510b44340b262516158033c00fb02a2ed582707d480dd1849074294c17203d3ea2ae167884e84a3603920a0d36561948485828462125429a8423ce360c45ac1498108d2c051040cbf438826a88a5dca25283705f2f05109591095a17a81fa49e0169c262039f700641de49e27c40d5c855c7d4a4f0afc381641f055ea8844336578891407cc4f4d1242aa722bd10541d1f141b1b0f6bc8543d63c4196c1769b8d319500cd96c290a99f105c7bcaec2c3da80480c85447c1214f010f58f495c8d85429a3ce3872d485227022213ca27360542824152ed5d22856e7a10d26a6800d0e8f9206d82e57c0312962624882621252504478d03c8291584e6a14850c40ca7d034d4153646994256761f52020c3f27f62e9052423f47ca018cb1a560b8220a0a032060848168120ed0cc7910100169c7341669400b2e4613a2b5202380293824f201db801c81fe7e1b1f91f317632cd9063b1609f52031a482a8190848f2d0282012e38220208c270201d0149c71c1006864808304c41459ab850299f13509e51c786c29168b0f02b56a0869dd0a3384bd14720b6039015c28227e8c2d2029610080619364fa9018bb1a482a8190848f2d00a1003082550a940b4411c3e46570441009f91f248502810230837013003f159a3aad125aac40a403903fcfc2e43264102d18f2105baabc03806acf218156894809fa1e11df134336c3c401361ff8ee9699cf02e0a9f05567a451f076cff44c40b4486806fec78d436358b414764a8c4a4ebbd9a84e181a875428fa90120a7cb21a22ea09a84d90628190848f2d02847150243f23e46805d801001ad9903dc7f2663f77a1fa8e98e892c5dd24d90a12100c9d9539f98f1686c1cf2e1548d9a023364684f46f478662a7790e6a782a6c9f520241540c842479680522ec65412a854a28a4327e47cd22b072c284e47d5210d27a586a1f891050cac042a32a13514f939f5203176349053e590d0049b20c50321091e5a0508e100e4a32b80e3904aa1f78168816a891009f91f2814e294e8e1803004755a20a4e09015c28237e42a4fd185365a2c3c0f88e2f4563a8bb3646801d83480804a80ae2994dd7da27e661e952ed047127176915852a4e4714013d3eb3e913b3e70206c5d412a88d241449195c1103f23e502cd91a650193a403422f94f8ca4ddc7c28c2a44188dacc7be381257ba51e281bd3db1353d91bb462b0f5d3c7aa3ca0857ce97645d5827d480c6920aa064210fecd9060d3284ac3f68030412804fc8f922207bc166939310075629840181577a1caa13711936a7a6502e628d011e41b9113b1d0516512c83d13cf391c9291b7641e695c81d26e50e79650a79278e18c47845d3428b31a482890fc8f92227d480cd9060d09883564a831e178a00d5cbb59da444ce346400059ba6cc98c89e082500e41e18db9e089480ed509b9df8da9de9408d293f8d980281958a9f4eedd84f677276e3717500ce92e2b53fb3641834ca12b0fda00c23290570440909f520209a0d02aef5dc930c84753c803221c272a27445d4025c56a6441350232455d8b0502cd926a36226601d3ba993cea1d03004406bb513104028ecc4bc9c4019e0d78c0024d68d59429330ec4ebc6a59c8a07741153ea4062ec6920aa06421088c65703ad1f91f348144e14e10de81a712d1a57313a9d5939938884e60914400dc89bd90623a92bd081d1368c0b5d39d28e86009176349051246570440fa9019b23400c88704d64d28c2ae5daba33139099c68ce8401400a6539f26339d4dd736403992b149175009715a9a14593fb3641834ca12b0fda00c0fc8f93eb35558a611294d199b1543067d3c33a24e72e72ac821
def w9 := ml_ 200 0x48020000000100a801a0000001000010008f8e04b03
def u9 := uo_ 27 0xdf99e13caf222131b7d88b1200d989e13cb1862db1b8a90d116a8019e13caf2197c10884c6d9d3ec7388b58e41e8029d1391ee66ce5e8f22082264a6fb20f145802cd9cb8d447e64c8f38019e5790cbe213ec7390793a3361b06e4110d57003662784f2c618b6c6d5620f0c10582e5d1683930036f2784f2c61792683cce53ac5a8230fda544243d431cde1eb9cc386600516a21434798358d6b791b6955c83e3600266116a2118c71035918a5248027e67396b1ae5606f90bbda690a005151988df99e08c1169e41598ac16347921fc5a33795c679230c432bf31dc794e8c273503d86da22a1e18c0e04f2c436386e11181c09e5886c72139b83ab18c0ce62145a2c617bd10cdc390841004ecc6139aa376466318556c2958b0adc89a541e11dc35cf4c017926f6082281b2a1dd004f2b1c450b0dff1bd1b291dc51562b9183e5
set_option maxRecDepth 100000 in
theorem c9 : cs_ 200 a9 v9 t9 w9 u9 = true := by decide +kernel
def a10 := (uw_ 774 13 0x7b1dc30d90fca9edf117b2f709a8c7930d02b5be01534f6b1dce687338edb0a45ea2f439911648467314f6043a3b51d98ec0bcce605dc5d3b2423af1d68eac751ac81178e9c749bde2f2083c7458c71d08e79cbe39c9eb8e6a7a8cd11cc6f705480b20324f49cb9bda4716f637acc324fb212acb56ea40b20800788ccc115cb93353d09e75a5ac193cc2f15f21b8c0021513969cb1bd51cb5c9b2340de2f04f2a7905dedc62cfad882a02ee8e51860c2ede94f1c724832de830b1135660ba66c597945da6158e41801b431c78e32c2a38a2ec175c71095eda38e1c7081209e2175111a382bfb63947002825d230a117d922dc28df9cadbce14f58046f85d272a2d48ba05ce9e16f327818511bd2d546f19c0ce12d41ca4102d48652017d8e2c75394277d8351bb6f2b790b8e4f46f18b989d2b536f118c8cc71ba0a746e48b612e09584d05cacdf1720b8d3bc9dd8dc46de36c0998da8b898ac2e11700536368b8f6f0ac7a366de016f80f991ed944ee377ce231b25f5b778e4e7265c60b7811b1b158a46c08311af6dd12cc5bab9f4ed9c9490614c5f42c058964b227ab1fe35c06b5cf145a35a45e5cdb1a42962dc582806c0351ac16daf4cb789da5c5c6ace2861365184f190606e01db1d99aed302e483e8c251aa3798b6a3531a84ecb2893b02d95dd8b6234e2d716b0b54866bb36eeb1c05a870b053c6996721102e5b2253aeca161f050a34adad6ee4691b8049758880218205e24eb31813aac204ea1114bfe49429c180ce211a364c01a4e251a2295815cc227242762df8bbabf25c4963d9411a1308376d3a67233912e016069d224b1769684b67269369c14a14a377977c844b70390c68233f19e8cec6723362d38cd01a85a49d18cca7417f8c05607aeaa330b4a5962c55bb4c9f08b273c972be9003ac1db32d508cb85258ccc5136caec593c1488cb2d8092a41101637641589ce30797b1758b2b001376172244429494e9b3ec0d216a734838bc12308b445a05323014655baeb045843250c02bee03337589ac00564e9c81baa42929ec652326c974e614a088e71f5b2b52e3251912a714b232118f6cb0b3c8582ce38a851db8eb123074638e3cbc25c900e40ce60d22d327014644e256272d7f2b950558b34bd318d38eac7c85518c8c58b30c18531228a728894b4f6ea374c06048200b16556aeb195d902693920fb5ef975428cb7601fa720836bdb2181519728db90552d997dab3f5d18128e389c75af17d893649c5f0326ce365ac4e31126314dd28c494f97c6d9720332688ec6fe28d82980d8b8302793980985362e50514c16b5058991c8596dd14e2c620a9aba2262b74230ebc50a2373d6b8bef35cafb0930b3321c2c808780a9013920085edce213c6198de00d2142c9c84cb1c20518109ae4415811c697ea9c45f99828971185206b1b575071920f90e8a4401f5cb01b48ee2ca6e692ad77d1846e62d1ca0247530490517084355ab2d640204f33042e20078b3623991a082c5f523a303938600e2a22cd48dc40122193f8baebf122bb72db9460701a3030a98b985f081d093a065209901c82eb0d2021008e3043b60413788a6c9537b11a561cb4d221102180e4672fc370d814dc9303108482ac8b20611ec80adc15a7326564a41a38baca1b1cb7c21c9100a8e7166c12f69616b4c2079364c0a5415d290ac80654b00bb214a844310061529648dc80249038848400009ac3c83aba92a410dc87c4125b2000081254924c935486853c).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s10_0 := (ui_ 53 0x1a234578494a51485a777b2431033b18b4403d8eac6c8dba6062108b17a7afb237aaa6383c06c7b9c6c1b0abc59fbe8c15c3134ba2).map (ng_ 0 u0)
def s10_1 := (ui_ 55 0x71b78cb068949c14818d12859a9db36cbb735db1015c6d0eb289a19e8a0b9f757dac4b7f84764c534d591906001d1b04961e9b2197778f).map (ng_ 0 u1)
def s10_2 := (ui_ 2 0xc17).map (ng_ 0 u2)
def s10_3 := (ui_ 35 0x5e688d2e7f96567e6d833e726f377d98446c1254423d293c6e7111936a9c499d194a66).map (ng_ 0 u3)
def s10_4 := (ui_ 56 0xd1a2f0b1c0f510608560e5c4e4c54017c646362485a4f97b9b8b6b378aa15534d02504a3141c2b786c48174183f7b1680ae4b43b22d3b49).map (ng_ 0 u4)
def s10_5 := (ui_ 40 0xfac26a3201f1dc5bb7f0002278a110e21a4abae198001c63128aaa151c025640b302f43247e173c).map (ng_ 0 u5)
def s10_6 := (ui_ 23 0x1512384a786a0a17130f2e140b37323611225f23682b10).map (ng_ 0 u6)
def s10_7 := (ui_ 3 0xd1914).map (ng_ 0 u7)
def s10_8 := (ui_ 5 0x40f0c0e).map (ng_ 0 u8)
def s10_9 := (ui_ 14 0x608070305001618171415131a19).map (ng_ 0 u9)
def v10 := (((((((((s10_0 ++ s10_1) ++ s10_2) ++ s10_3) ++ s10_4) ++ s10_5) ++ s10_6) ++ s10_7) ++ s10_8) ++ s10_9)
def t10 := 0x25062568c163a5003415662125acbc52328c0c1e11b2545c24b508a01bb1d0f88296887a67428a8539e8c02304b506e4f0446a082af148c861b8975369ed38a4c9210139a845b0a05cad2cccc71c54c0e44ec0a576e234922f0169a5dc835f260300e904036aa70a4247ecf03d2995a993ae012e12313108a05885bfeb2053d2082264c8885bfa28e4f210125c17ec1400daa9c2bbd212f21e9462222255739e17e4d4c486884557e582d1c6b518bc820c2afba0abc53c23648c9dd422cbc4843a662d67b0474b0125c063455d7c13b7d477d7cd6828a00da28f9af8b397bcf85bef6af5935e900633411a86a233ad0c10630216f39a69a7875e53e1a8af18ce8418c5e108569e69a167b4dc8d582af148c810b885508ac94b0da934b317721d491e4502e569666a2da4525e32ed2577cf045ebba70ad1c1155ca44fcdc8d5160001880f074d48a03880692416b618ead42a62b25f20e2df2db5db5d91982a464a8ff558b80ccfc414868009b8a67860a9191fa364e2bc502490308c080f09890202a9419816fa45175c0140325286ca8252baaee3f211407205006830f104ba60524657862015f49f582a1d5e29190c370e28f008901fa1039a7846ce300324361048a01ccc39230850069c9030f072d045e029bc267d3055e29dd652ec08fe0ca16078830f0d04c441e5e2111209c47263055e2919b632311f0b018cd0e28f00004481b91aa5c1fa10461cd3c23652b0cc0b2529446a54122190642f4da03bb50e14380625c400c948d0aff33d5d118734292b9e45a30e08794dc8d582af148c810b83f4208c0c5f115990476e699dae58d999c81c8f53c050a940ee420ec1538a59c1d5e2861b800022407e842d8734580c486961b1921816486c32101d368070f43850206e022771115f115991980a1d07a96916b3315c9600641539ad8642f1430dc1fa10020b018800169396c224c0142e3839714695c9e401a8a570c0c3c3117978b820523d608144c844441538a4c1fa1078a774580c400c560cb59ec11d2fab065038cb43c4ceb2b016c7536df0072c006d147cd6fc625c4b7a30e45a5000765bb3435b91ab78080911912851a95b7271f01012232250723a3f421055e282d05c649601878b6a625b32f3c0844d0483c4c580c41f82af148cdb268714780002240dc8d52e1307e84118734f08d926277508b3f10540d080b816a0244300f832cc5ac9294a581516c4039e54da01bb50e3375af700cf8c4b899c3c14515f5ad5ab22f1875a933d22d26534369d6951cf29b91ab055e2919021711818be22b3208eb3b1b33390391ea780a152804b508320b59c8908eb37070341578a46430dc5cacd4ccc286d1914ad0913bc967c71d674c6536b314392b054e28f000f148c811218c42220dc8d52e1e11b2774580c597890874c5598b59ec11d2c17d580abb28cb477c3c4ce94532b59b1a9599271b2e00ef9654405e044a446640b4d03241811e2a3030fa4505340157092d282104866201e3280e40a00d43206157d2ca5d8f0652c9878a190304800c8ec38d086e46a9c9622924c00b620619cd78a2598505ef406d7a8a0a6802c5170a810fbe007a595da2dc11b22b1e01d0d91ed8d006e75cca006043c708602161b0063eb1663a27e42a722b4c0903ac48108500a8874265448018218019921e246b0e32249438dc8d5101c0710c442b0a5429e0a8a2f51d20878a735249c95a26e407ea1f07cb273a186807402e60dae4538802562ee15a319c3e32775110e85108be89370e4538801811d1c3086148b21450dc8d50d3ac10530710cb060dae45d8be18390bac09283b5d095001b931ca70bc131d2084729249c82d1aa724c06f52299108d859ca213a203a595da379953b2532c2592abfabe9400198157b57921357757516128912d1832e6728808cd00c2a35cd5c42f4609251c0c88212468056f11392b4524b393a25f7703a410007a1851cd48a2c321b91b203f507cd6d3a206a800315b5ac82c4ad5a4804e213e3d1b0a21472764c259290183ef51100da211a04846ce44e09c30a80c211d18492ce4e8bc537a9146a8691bc388dd5c38843e3417b7c018702422a2ea6b38bbc54920b4b337235582812d818461719188f8034b2a8599594a0240e53a2e85ccb39253b0145632a07c92d5613a210db6af933c50218524937a914af37236403d600e2829a5c2a043e247c198b213e1d6870c3c50c37118714985777873416a13a87c1f2e881bf45027090bf4305f60622006a5180719cbc50c37008c14e682d02c4801ae12da5e12f280910c23b5741c2ace4d00c01ae4fa661f01c12b84b05b4874bc25e0cc06ad9c8e6170871f01cdc92e3bbc539aec1aa724c1104920b568991081d4530ad7ac50134b2bb40f00d003021e38021802f932ac7ce85ceb1d2510a89f94235463564499b91aae65cab40be86e65552ae9c431322d24e62aaae5fa01a1b3111295555531b00a47e3003042616018433248c64492aa89878b0c3440dc8d5101c0710ca9e9e4110c9858b03176800c86e46a869660807153434a96a9232a4cce852885c4848f4ea5598b4517a8e90407539a9240064372039f138801812b1c2a3aa28bb8c286d0fabe5b18400dd082674e4ad12fa2b7708823a0e2853b145ea1d5e29b91aa1a758a7c203aea62070e2a1807c417b19d54112153f53d11f006745d0b17303016c041b4c1969dcba31b3192815b8c31a58c5e5740ad68604368a1bb4ec745d0c0900c36d391830d168ab4fd7e04a54dd4d5dca66636ba3191678a735d2a509f90b8cea9898ba9790a8628c09c74820dc8d625bb06a9c9304412493905ab440064423393a25f4174b2bb4ca82601a00604ac43cc25003802146ce4e8800c8d054a3040bc4315313006604c4484c60c58445b0a215d249c2f59c9d100c1098580610cc92319124a3430f161868a361442ba4938407016a688616185a96a082e6783c6e97f5329581085492d8510af1a52672745769954b21a59820a4e3b64261a52530517f1810b5a4634620c6e00b05e54845d47ce4ad1492ce4e897ddc2956c28868fa8e8748203a9cd000b0c86e46a8d900cf89c400c095a8d8bb98483e8ad38361106148eb089d24b393a2d85e81d5e293948a1a7582001c6ee20bd8908c697900660436ad28c94eae945c58c47c554894c4e017b9058568a92c1752760e0edf00d9c9d11dad85e84e4b9a8a8a8a98c14bc236341cd17d2032f32f107e7f5803b63a161430ff97688c97597491144c84dc88611bc54920b400354081846171b8078a0074b2cc00f603e5d05fce85ced03b90838d0732e55748e524e240701c506e43b06ce28f000f1408904924c2bbbc41a46060e682d37a3640b9063094a51502400c20303e0318003523032452ca25260228543b8bfc1c0442288ab0b405343d78232266e43304de2861b8354085c4920b400d859ca213a201a59660e52fe243a09387cae9d8340e1b90bc0f78a186e24938a4c2bbbc41a460103a9cd05a6f400841b32001d78844018417e8607c0600d60291251b088242fb272ca4e5435857408a1aac50b029a12bc66038507c09104928d82c121078b801e2812407149924202924aeef1069181d4e682d37a72522a10e68be80308200607ca0e0627b00da0a60221288d180448a0016165272a0574085a1bf36091d823a55c1c280912940c88a029fe2329fa3692416a29760d53926088139001910eacd5f29f64b2ce41b162038061c572ae1502051a1c892506d32280448c841716292566b3943a9656a9bd48a5cc54407af1c892f28177900a7c9806801a0c30098b180a72568a4959ace4e897ddc0a50436143a9656e93905b3dc814058ddc417b0061a490840634bc8073021b569742c623e2aa44a62700bdc82c2b454960ba982cd672745b0a2143a96416a1238c6dea271c6a006046cbd4702ee30a2b7088823a322c48d9049039b02b454960ba84a0524959ace4e880e3b452821b0a1d4b2b656a82d3929167a8b98a897a978804e069a611b00680d3cd3c47fd3bc6fc88c09d15e65e23fac02ef2011ff5517688c9759748b13b44168a4959ace4e897d6c20b4093ad3a45e673a00ac92eb39538c7f41a6708988b1b9892734e2a0540dfcbf123cf09311b2348002126216cec8067d546be9140051214f35d0ea59d37c1265820524828082212ead49cdcc4922cf08d93fd54bdd2326c200ae87a191fa1042a844e28f06aa5d12c236ba5bc284a80f836a85c1f91f74dd11701607b526d84aae700f6400d3483510ae2422add337009de815f2d917173039cd20e12d307ac455c80e144b783088911de04248a9728b88535d2de4ba734074d20d4f59c4807c82e24c59042ae32e54d91fb2572652a9748a83fb273042ac72e30453d221270a7a4fd96b932f413aae1136ba715c027483ba057c5c535c455cc58a5a62129aa3d22548892692de424845082af4b88778a18564a0a08888a38886d4e8292ea6d552f748c9b080f1430844e6bf13723543a859092e02233c03df085108203b5270444b7d34dd000d5cb755aa08a542b2784d12dd1b14cf1f91f759210b14faa66a6584a9174c94c72db4c54c32d94c14bf3d0ea124208592ca42422889582af4838b4cbd1b71715ae9769723ea547308b8a0b45c832f842c9114221d5c0464e29cd22006ae5baad504513254783798532dcb8e81f91f70950c245d2d4455698d6b9850e42322075092104e6bf19e1c52ce102845c0aa5ee9b080594848453e21126b483ac157a41c509669622e245ca85c2d1743912bdcc4c735f88750933c0b2f148c860f08d93ba815fc9c5372354e781009b5270444ac2a700b6b7529a502cb2b405cab1094ca0f4faa5488580731a94e00e52ab87b4af567966b51546928d284b04b48493e93a36e59e08974033da93657a0f4f7885aa8b342af81242c93d581134992c16d0f7ad02464ba4aa30b2ce2649a48898750927652e8467846cbc5221bb1d02968123288c1f3150f89ba9093de91e91a3ce3da9164f2b2c234dc8f9e11b2aa5ee91936100c3432735f89311a21542283564a586d49a5a4875542e1ae9eb16f16d150f1959700a20180e455225c868298112a6c921c215638229e93854eb2142620f090670ab141155c87373124a7552f74332326c200fd083c50c010e6bf1262343c2364ee9c51e0d5760b0000c5fa80e7d546be9902140058fe1235dde260a01c00da93829afc27b5c5814b6d006830f28ada08459e13c6ba4c554bdd2331f49fde885a735f88d1faa908815c250a3f018788214d620293aabc1b1603121a586373124e693efc42b26234003f5762a97ba464d8401fa1078a18021e11b2841aa11a6d03d31a000da938222561514eb756ba534ee8b2941f9600e13d5847b4791132c16d1903d4b58b49e91939afc4988d1faa6d02d31a04127846c910e9300a0f500e3b9aeb812a1132b338b834e8ea6fb1ccc8407846c910e8464e6bf1262347ea9b4074c680283d4b4a60825e28100bfe02003641ab37d8e25c46f2b1016b1af11313d0873502bf99a2a97ba414fc780ace22e1fe81efc2c250caf440cadc50f08d9221d1369e539a815fccd1e291902481f89311a3f5552f7482a36ab00a6358038d28ce2a1134652b0f06f4b88c68c28be7fade4b580bb0321f8afc424b09430715e94795c8819b11136bf56ea01a094c7f341300a1091eac82d28ba35e4ca3ce2673502bf99a2a97ba414fc780ac5765c3fd00df8534a195c88189c5b4594572b70416031003b0dcc491ed54bdd01c8c9b0803f420f1430043c2364ee9cd7e271498354169392bacf449bc27b5c4c006d42228aa5615210b5d280716052db401a56c7940c3c217e08dc8c910f3a12cc0a4ae15854842d74f2bf914d145703c6226e6249cd1cdf8a057f27146a9c949a924c1b83820b49cc404913c63c0982e0752ea5156a2800a555aeaad0ea59c1642f2ca0922044150da0507008220d11f95aa58038d92b201ab12af4e0805354c8d8b71002fd54a2680a9332b344b2b154a5144a5155212678aac97450d742caad2aa9640756255e9c100a6806c0a42ad0012e945548499e2ab25d00bb4142ad53a7649ea248cfaa9687b31888e02b11510cb088287e87a8768d2a8c792cc392a907d27a86ea4079109249c9b91aa724c1124e68befc554fa21a919a198c5a189ae836201c15533d27a6000934e09b98927345b7e29241689130354e49802f1429d6ba0b88070347eaa9c039d51b20db32178039c46529aa5cdb47c945d82a5682a22097306d23e76018271429d14c006e6249cd7e2354e4981ae81e201c0d1faaa710d2a5075421dd24937aaa5eea5902de90b52036100076a4e0a68060852a3e2933006003418c12482d121bd52ab4ac30006830609c7e15d570332b6546246e6249cd12df88d5392601435d01c40381a3f50ea714790ac015269c14920b4489837aa5522aa97ba44724c029184068f9392061cb41150814de0f18eaae10a509d094525a0370b40064373124e688efc52482d123c51aa048a0e903c1005940421a60043c806836954a51448a1ae9b91aa20380e0603466341b4aa528a392c80f08cd9423ed88b4c0696450d76169b91aa54c1b49e8f8b4a406953e53a2a2203ae8421c0d1fa81152006a0c4d60f8a6a9b41d41b5d10c192855d0d18b19f8a6c5344001269c1373124e6856fc52482d1226154bdd1aacf4fe94554a0b971e86c200067546ca9903ecc52e6a1590f96bbb06825373124e684efc52482d122a967b05c6f52c8060852a3e2932910c006830b046aa4dc8d539260892735f8a4905a24003d1ee9b0812002d2c970b099e9bd52b5800c0694b3020ab48b08263e2d039045ac7c15f2922259552f7400f4361019e93d16139060c0d09a5385755c2b63c281e3be3a600daec70ac9468397051e3a2420a4a01c81a5840b28b5c042496c2cf4002c49a705306f54ab90e93001a74c3e56052419024a8345414081074558b828d28b47014a004d24b3d3fa5155293d000b0c86e6249cd7e20b4484e46a9c9303c542201021570e90401636550c0700ed42a651250e53ad74ee8030421a6029a100c805c20381550c2009a0cc0e447fe3b6532cc3b20c9259e9fd78a04282915fe89eb61272a54e6bf14b268c019530710daa1cd74f8b40d2a1475ca0c4d4ebed223fb1511d1fc8ea8e9ae0fdc744a0430dcc4938a4c1e3c51aa379e12624647e8d902492d84ec107ea20203fa0329393f327f18b12d363f13597de5412907d48f941001a8d7d23b94f2b38a7da3865129941e9c110b6a13baa82cdcc4938a4c78a3391992101b61310d502173d87846cd11a6e40790b40f522a35f4805382fac53c0193719b33146e05df4824cb0ca8cb9288010a1cf52010645155eca7d27327535373124e2931e28c6466484040b7d253ca44e094d28d85a3f421ec021e11b34469a9bd901e3dd36100073f294403a41e0c898873472ca432a32ed21c93e548461044557b29f49a46f4dc0680129604ba40afa4fac2d1fa103ba71498f14006944349090291f39889ec9e4787ca4aa01a3c5289c9947c615e2ea4f571042d37235624bc515c8cfb0c98085c1fa10276b61e11b29c544c81c51e1cd03c9b8cd925998b5902cf2a6d01c24cb1f09ef9ee94480671470cf6ca450a9941ebe508a70442c088c26b2776a13aaa89cc8e49b4f64a05fb5524acc49094911d6210268158362c7e8405800062909a290a484a5d6722c292063340d0b4dc8d5892f1447233ec32638a4c92101021707e840f08d94e24dea264078735ee9051b0801ba6d38e7ae09c0338a3867aa5226507a9f5f29c110b3d326d021f0bd14a0df9e7935b506f49a4e5369e5620366ec743e20b80e9a7480d7f00185168242532bcd3cb14941413c9147044da7b6d1287c21440704006424849338f4bc08a861201242930fc10700f640f287c212428175e39e29e1a3816488bc13bf007f821a3e484bbd2673bb3b93c1db9da9d98dc82a9c36236e08a9e4226d961b53b1269d2105fc3af3ad680283d53aa65682145919c4b234e2a78863f47564c609a1265801845082d452f86ca0a081e9473a93a7067baf140871499242026c2001e9b5d28f290542d1fa1069a735d8e8c2c001a5031482918878742ce03973e36601ce894c05945473f80a52d8d08d8ac098401ac1ce8d79cd9a26d741ad3991011413293890325d1433970c863f44c672a202b02713564c27264be4ba86a96c6a5fc8e114da9a5a4e901aaa3f0d147ce81c88283d4d392c990d05c7932a57143c2714980b530a5d672cf5c68580034a621a30319038b1416712a80700d26a189a1d0748e2c1298149a12066a94514419dd67b5c49e6720b6b001ba1c8b001a6849340a4d11c22f1618fd330cd4788257128a39470e70a7068e0ea21b989235403043115c09bf8486e92c4dd134506e46a9c93024d3831031e4926f624bc56fa27e39a201c03605806964728e107d238c80026a04d17a1bd9bc8706e6249c51e3c51b2019d903a0db7729076b7524913b019041395209e8cfaa8dccf6630664055044978a640001603866e24a36f0301c768e926a040533a0228ec342720a042764813929020306da06300068b89a6e46a880711241b26e662dac66c01524d132071478f161680e964ea8e51c2745eaa4532d65291cda4d9c025b289a82866401c5d02c08f4521899963294a20052092a85372354403839260492f140f7054010038606e9d148a6524d5f04863322667a201a51002904954ea3f3c539a646c647a6c24766be47264af3461b91aa724c003b82a0081b2015269c149271478f15aea984c51446e027b0cb8ca8b864ca4792900a00128806d6c644006909800934e0c40c7924bc58b3154c69ac85a4937a10183574510d137206e52292f512248d546a88a2088238f423318b10
def w10 := ml_ 200 0xa5020c1192000000850030018280000000000002a30021de7
def u10 := uo_ 37 0xd4790e4600bed28ae2529a001b318c03518d227326521f043c7dae218cc4f2c601a8c686c2ac8b664ca445459e58c03519d3c87fe36214be147d07ce7252682ab8a2c0f2c601a8ffdf09ce4a4ab8deaee5a6b006cc6300d4634361139487d9155400e3043b1b0fb21e1455a6d2406a2f3a0144c7b547b313be796300d463489e2d9924803662784f28d52b314a7169efc586346634e19f6c576450492db3541e13249d06c2ac8790a213a2648036627963018e4a716d8d2ac7c2a502c7a1d9e355a0361e14566a97e678571b907dadf4ccc556ae38aa08cd51e984ed2916a801b313c2796309598b3a1b0521efc588221f20b26931a5158f206a25287c4790cbe2d31a7fee44c9b894a69790cf11e99232043806a5231a93c2f219d0d4822f7d1f25255c63151698d38664496e0845966e8663185e445a634360c925344ccddaa243884d662ab449c29326e453a9dc8c27850cd169bec1a83695624f0bc8634e46240d445078c2f220844275cc6a04a727d90f2052296443519abc019e165ec693a4097d90286aa5c4a50326035299630bc8884c69393ec4523519ab8983cb1a8e255808f21264d299c019e18208b5cb8db45078c2f2a283de7eafb4cde630c3b7eb0d4cb19239a844cfb1be0d420037908994c2e07eb0d1bf1ef1aaa
set_option maxRecDepth 100000 in
theorem c10 : cs_ 200 a10 v10 t10 w10 u10 = true := by decide +kernel
def a11 := (uw_ 852 13 0x5c3b2c996215c709800c8e0316292b848b123155cd48ea472314189ae0a47000e21daf95932bc53118074e9ab1a6581cd145b23762e327246c74c91a918cc440b1516384646801291981424643125981d2d95e621597adba463230917c8b9c20e0f21b383a45a5e56b5166a458e0d915b151a323112630055456b1870601ae454b2d0323051826b62914c8a0aa24be2a8136c2a12272499d28b3eb3a18828a80172265149c8461ed220219af574d22551402c0e92cae2488c38e5808538e985244922303a8c342b653791130bda84cad5a4b01d81ac436ee003cc412219102dc1c1721f026a89c83230c58b13596e846a208a898bfa7485a8b611b4405d2dd31398a4a252f4040243cd5835a85188d042c0042c7084c5d12a29d1ce8c7455121bc8a96c6a5119d10de25ea90eb5c0bace0a185825144521c6b5c86c61521a6ab31ea4325e490c1c0e42e6ea90b1c21442a205bac85543e5e7608b73061321450f0c2143a6003a1c84d439212908c84143720f50d28658f8124247107c24654e2414838a68b6050c2c018ccde76f3151ce8415a18395cc60c112182a85ce5320d263c83023120b63cc82a412bca0028c108b32085d52e78042a16903ac1800ee0926928554292065d2284dc1044529f14a80cc15930fc814c1edd92fc4810a7aca1269b18dbb67065a428482a2dcf901a84565603e647afcd626a103a0b1e141eb3f2174809bb052d00e0c0c914a0e506ae59bd86fa900801891606f3071d01c0eb1f220984db30e0690047fc8c11fe6e93194996049229809c25e05520b1cfc9eed7f50647f56fce05181015c88e6596e42ef419c03d2c2b1c164a07a6a6017d614b2663ab795bc8a0b60d47f1bc4a0a5048c05b24bb53332ec4e5e04a0a49570e60cac64ead64cce438056c7ecb1e153614c7ea3f2bb30438c023f11f76f847d98b11f52493810e7c158655b80d820be659713e85fe2fe5cfa8219551f48f9b808e7ab78503902d6291f20ab8558e786175b18051c020af654c7c5934a066541178b8844c5a22d6d788c9f8f80554c2d1ef5aa2c24c3cc508f747b540add12361510a74a046263134a811ec018c7adc00dff29db7f9406a028f52fed8e60f750091b9ba0a0026d0bf5aa22fc8f4c7a0e66dfd8f3b1ed3fe72d8f31820e56420279b2916d42fb0182fa5bf89fe5d5adc484e14864dae2560a41c2a327f57d00172992ceca2b1e52191808d7c731223304883413d00f80a409c6e239127f0020b4525c182972eb4f027aeb16c242839db7116a061901d14c5bbcddf5b3901975c71a5b6986c1584496f893513f6b655f89771bc6144638b7ec9364775ab9378a94ca024a93b1bf51e4653b7e4896ba001427e975ab206532c6cc3aca5237b72dbf041827db03db951e34fc8109bee5fe39d2cc93f11e2669024cdcb1e108a01a8e0a9f75f62ca174443a20b8be9b9242f64982a580a541235b6f0964b042112cce3c042921cb5d48ec7184fb2d388ce7320122c3882645126b9010156b925c9917c28ab076e690ac8e4b3559b2c6593c49c5d9127486a4e622bb038e48df66fab7d23be7390150be5bd29f54fa01485f11de383b1b88cc54c2a79029620b0121e108d7c4b215b210505ee0ae08213141420655a1ac9c07261125613b493ed685ab123c15467622e984089ec2a2269601618b292369ce1be71dd4f9819d90a4d0010181d62a5ca23a9110026c0858eae8c87e60d29b11ec89c4966f91cdc8e69f2208181882a43e218ac3c80e480645ae017e445a01e2c2c806c0c23480296465420991008842dda2a6a7c486800c30d2e1084a40f39b10a89fc60c036987019ade02ec10356587192a42c3481261820027c02a800126c910883604838b84b08804584f791d1604605202902000005139a9005752b2438b2c0c83a4122a4a7b89324d520710dca7840c).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s11_0 := (ui_ 65 0x8167bf865d8375798289857a767d7c716f5a5f647204a8bb3b03bc18b98e6a665ec6c360459dc110c5137b776278a54baba28ca33daaafb437ba4006ac3aa6383c).map (ng_ 0 u0)
def s11_1 := (ui_ 67 0xa7809226184191a5a6a40d31655faa199766947a32307c886407adb6960f0c040b02b586b324210e055e53a09bb189acb016149a9c810006b71159718f5d7584767768).map (ng_ 0 u1)
def s11_2 := (ui_ 2 0x1e).map (ng_ 0 u2)
def s11_3 := (ui_ 54 0x63747b997595302f791b643a7e877a2d5842772c836d1832823539973112205f723d6c4a6a7d7f164919111737546f4666619d9c716e).map (ng_ 0 u3)
def s11_4 := (ui_ 82 0x3d4558595ec77f03325d12431713511c446c57556367687d5066074f69650e6253567ebf74bc83b63c4a4e156a4906400079547b4d2db126480f773b5c5ba94c5a424b41b37cb43f010db98216c3a61aaeb7).map (ng_ 0 u4)
def s11_5 := (ui_ 55 0x9b3c6d363937b313b83a1b042dbcbfb61ec5bdc0be3b7e8393962a7543959208290611250e2f30036431072700bb18af2b26aca31024aa).map (ng_ 0 u5)
def s11_6 := (ui_ 48 0x3b3f000d560b0e6257595e4604630766082e032831320123344416404f35413e4243183a3c11784a1e37221536173810).map (ng_ 0 u6)
def s11_7 := (ui_ 4 0x40209).map (ng_ 0 u7)
def s11_8 := (ui_ 4 0x7080400).map (ng_ 0 u8)
def s11_9 := (ui_ 5 0xb0a0c1206).map (ng_ 0 u9)
def s11_10 := (ui_ 28 0x1213060f0911100e0d08191a0c151c14171b1d202118051e221f2324).map (ng_ 0 u10)
def v11 := ((((((((((s11_0 ++ s11_1) ++ s11_2) ++ s11_3) ++ s11_4) ++ s11_5) ++ s11_6) ++ s11_7) ++ s11_8) ++ s11_9) ++ s11_10)
def t11 := 0xd268ccdd0fb082829ca6d4030000e283a0d844e536acca3337628de13da28a266a76a55935187b49844e53826d55ab75ac2ed5d2505a85a7c7f4cc653a754666eb1986a9a43e8015028a6017a6cb824e412d65a65a5c01ae58637474ab4997aad9fcd22b9ba3da3504e20f1a880cdac8048a590d166da76d2504d199bac65caae1d12d0e8235f59342b88d44066ae8a0071c7418ae9b6ad91c402c81b653a059fc946d6cfacf6cf2cee1346506cdd4dbc00667530533d67335338901ad91ccde5bb9b401e6b669209c820118cceccacc6c804027611e97eb352cce11f341616b458224781f72628d89b8b9844749cd97c4241002ec2d8d63a10203aeb00620cba40a4072dae0b6534565935d6570fd5944500d893e2a036d72aa0994dcc156f6f99456e42451661451ed31b051fdc095f385a2b3559a96682a3d1f21a4089c807615ab7558a17ef18c98aad907d6ad85afb6342007800fd9881d4f4ed19cb27990e0616101353171bd5815c64d64b1bd01cf6b4f6497839801dadc8e292a0278d9147fc3cc866d2600558cd9c7ac039e53d2c82662c5420c0d84d446cc7e00ed6e3d742809e31ff63b0f140da4f022d9c7ad8e4794f4a86b31e863709b0acd4507402c9a97001f53b87b47af819b9b28fef20fcad68f12926c62ccd4507423b09608b453e63b33f6809f95b5827331a9adb198ff8036963da3c5a4bc0d8d6c4a4876dad69a68e40606c2c6265eb62a0c5e7862d0962a637158ecf83a87b4391fbc8230a7b14856add568c21987f558e435f4117079d8a589dc400f98214fcc21080652c57078a55879ae9ad841d4ee1f53e27b4749fb62578311b10b0f9ac98916cc56add6b079dc43fa5c2c13c2823048472378d159aaf1381f50380900a1387586d864d4c2e54061c2ac2600c514e400c48426e59d8b0614102f2ae6110e51e1db60f34a1243c2390cc702f4a6475626c1a21208007084b06155c6ae1e355453059a99888989407947378e07048a8cb5aa8d896cd4c79458262ae0f070ff385a2b3559204802c505e34827616bed8d08006003f6626070753d22064343581e03416e0fb8a1a7a9f533f633a090b5207e0535106e6097a7c4d3cc1d394f2c09655f42004b1b6147b9c3095a2acd4b34153900ec2b56ea0380780c364c1dc69a696c023e63b33f680dff5fd1f93495fb3475f95adbee4f6648eda13ee7410b1434f53ea9fa7cc61d909d21d4ee5f53451d59f238728374c3ad49491b1ce70b458d24f424afa10b0acd56488181990d0ce03a581be6e034105fb83ee741433b19f83acf53eac6240030ae5e94710711918145f13315a9e80466aad5ba941562f7b80366d2ded4210ca58ee179570f985367a0033b1455eb41dbd23233ce166b45696af00900ec2b527ebce3a263599ac2d7db1b795066f1979820cd40b8370358877db46729ab346bc91d64680b4a440c83b6276b03b804c48c05784bfc07ddf2fd00615ddd32b1ad64e48300f786abe00cf0cbd3e5db05561260083ba6b6ec97c8030aa90cc09a1dd24b0bbaebaa481d9059ba6604d0eeae8851c528e06c193d06e2e833a5cf3375a123a766e6a78f522ee50ea9870d3a2cd4ccd0649fac298d9c2d159ab2d5991058102ee5b684f42401dd8cc41d6788072f4838a38c04647acedc932f1f11802a6149174e284b32c865a9c2cd68ab915acd59a2ca501694816ec39b174071200641c51c60b8eb8a64a3de656481d6529ab3859aced97a7bd656e192e99398f992980c8434485918c2615c12495bf5bd5bb32313b1c9642b7297ac7c3d30a48ba714ce890ef89e93b090be70b4502007146c491d1c163ab1acc28a3da6361f6dd6d40b9354dd43215ce166a04802c502d10c64b85826f4031453900310da9b957b394207acc347a5616c6f4040c8b02c5db8b6662a573056d8ad7b996b4be6e84f38696c110d2044e2b56eb4c3a3d2c6c7584332b1c8821e71e1712eeb1335289140f36ac142ca622501e500694b52b4e61e3c61e2a08ed2ad1898ab83c0cd163493d4dd66a01c0d00032749b50eb39586ad0ac2d8d61664090deb81325d050cc24c0362bec9060eb3e812866ecc500ec6b80e824764c9520a66aad5ba941560507854c60a13374139c2cd4090027eb1ae06062c600ec4d9d1b523e21374e807ce166a01ef18a8a368c4160593f4ddb0a20b03b83a382be84270b4500f684f4c4124c5992ec521601e70b35a2b375c0e49b277cc83a2199ab346bcc05a524ed3344932580948bfcec5fa98ac400e609dd300d8859482fb1d91ad5f24f4a4eda02d9b182ccacbacaac9abacbd481771ad3b2b222063a7d01d22807236c78807541c5422d9ad195ead24217f48022f03707c17d600e985fcb49d80d11cb3504052569af2f73d2389d156139e00d6eab89d04d794800dfcec11c976cd433d6022569af2f73d2389d156108b6348b48ed8b0101b0e01f302069723869234a25891093a6b0eb0ab065207eb0b74fa040bc170e2a13aa562bc4334665a909963295196046a55fcab5549d32e300603af95c200abd430afa95a38495ed816bc8701296ca1aee5be080184655925067265fcb35d80929c080f80ebc91a4cc0db35a33005aab814c2d24691e428996baab9803782f445ec95d45712e728526e4616d18238ad2b35515eabfd18a335f075c6856c8da32e054eb2d7caee41726645a705e28d2880ea46c224a88c1c1392ed16dc02f8ade3535b4bccff577ab5ab483067c48c9148a7d45a405a48d7cb465c0b91692098171a5101d4449511838272ad2626a801bc103e54ae52c0e39f0684eb864d6dcc2e9264fa4003c07442918eaa9646d197028b4a838ad359d594f9568225184e4846929854eb2d66abc401bad35a5aed267028582dab6c4bcbbcb64ff55a7d2048da32d25f2a915a22d02c034408946139189772e04a8385da5d68d21d5f0e44e4ab19f0923060d3ab0b30ba48d3e9000791b465aab356931f52e941702707e3c17a22f542ea1738c49370b1182ed4715a654d50e09728b19c00d65960696a8d5f3e0d0a991b465c0806f47504dc305e0b91aba50ecc1a119275c4246d1949ad559ab498fa974a0d5b38924a316ab2aae33b594e1b404dcf04bed55553185e011394821d3ea2d23a218461c54275409807544c566153d535b03a65c67f28d68cca0617f652d4b5495d002ca1922e12df5472f9a8a521f907484e0101f03cd09788b48e816935fccf3608e59ab4108b2664e832805f403d6139e5ba00da48d1025554354155d4ae306a7e0f4f47454ed4e4780b46486c9906040e0e68b646933469421355190ea985a48d02805d1d162e0033967835264a801429cd16d7aa4bd4dc7a46be5772b540180228ad31c93e1154d47345b5ead335310691acd68cb498fad5516c6938a5a20ea205dc933389b02a000e82e2cf3dd3125b41338678215c952563327e9793ea2d2052d48d8d28453afd59ad1938a0eacb530b4976b1b54c81747458b800cb0b6c7054acfc4e5807a525867da14a4ea4a39e1e52352151f12f2d93d539a00451a3aa367d2d13e90246d197028b4a9475a4a915a67003782f46a4c95a32001b1429c7189582c95171a4fa4091b465c0a2d2a3497caa456872cb5cb543c52a4c4724625f0d152d3513000d8b038e369f4812359ad196931f52eb5545b1a4e29689daa617021d440a853b958a522b471360543a0858b87c7baf000ce19e08bd92a039c12b33d9256582333a40a2e521191201a7d2048da3258ce38900349702a4568df41878a22783254caac70066c500c125aa81a7829f4812368c961a4bb9522b459e3126946dd51403aa3564375855287a48974fa4091acd68cb498fa98546bb95606e5f749434b3414a163224c089c10d16eb0bc9c28cbc17035240305d8a951658d844e0f06a4eb1de9705c800bcd196aa2d59ab498fafc50a62530bd17721c1a050b896d00c95a8eea09795951462bd546059f003163555da86783525de9705c8012e8bd5654003376a12303515a0f56838904b4512eab7505551e497da06d05012b50a37e9fe162ed421c1e0d4977a5c172002f3465a4bf142989702f4403a3a2cd42c92b27e860d51362c0d179a32d54e0f05de9705a8b966ad263ea5d7e285312e054497565a2f41807cfb0c137e56540f8f000cdc9589d8aaf68090a02faae554582bb2b2f3465aab356931f52eb8102c609bf1f27c9e150561c05e831e0d4977a5c1720016afc50a625dc86501f48019859ee37636e3033d4d004c96940b0139e657a57e0870782ef4b82e4bcd194c21437a04e7886179a32d24c6ac71c05e831e0d4977a5c172006aa2d59ac7d4bafc50a62530a892eacb5dcac53cd3616d1a501e14586d22c14ef00603abf1b94ed5f1792b5e2d4d9d69d29ce0b525de9705c802729595041657a00cc29bb181576682c09695c89050c938cadd549c22fb37da09ba56a1470783525de9705c800bcd196aa2d59ab498faa24bab2d7e2857725c4b692b28100d598dc9589dabb1162aca84db2af681227d2c1b7672a2ded0c8b48ea3d2817e9a4682268d2846ea0821a222402a9610435eac7534b4972ac651ad1922a4349a8c084890380981e88a8336528bc4d74d51910179873a990da830aac6cc2b4d8a69b349292ad006da44888d912014b4950a409692629f3a160ae966894e951953952a69b32ad0217aa692523626923021b4673a9b52ab4cf1911aa2d55263a9e48e809960a913b9c666800aa71ad4cb27199275b31ce6452aa50064c98a546986752a645944ab022a24a339b50acc14bf09510688d280042f5692454484368ca6d46a9a48691ea91601479b4c85321b5063189b365d362cd2728cb8924a3164ca1c1af191190a8cbd66518559a0a11a500080bd7ab4922a60c1849a87048e54848c086d196eb8445a204869088f48e8562c09c2307c9801a27986f80262480100a48586ac5eac6459786924368ca3545a475517445afe4bb19d49115a392e52000e5b818cb54b34b11ab01f204029f5eb20a3aa042c6934651aa6903c0795e6d313448cad3609380300aa85204b4a9f1ab3a160a4a4404e954eae0a6c89ca5ce75227511b2aca4d2a41404cb0b380092910127174201805143126539b17094a53653252e12ae74b29661ae6490a8d362e01858d494600c04cb04e967001b81ad1014a10f24f9cc89900b274a5425493a4d8bb6912249ca54015cc88d93252692e154648ed398aa79e612d201201400b9945e192540864063d240ad26504368ca6d46a9a51691d522c028f36989a75b62e9649265d901811ab49348151a00ae64e1407f8d20800d7ab4926a1c72a424604368ca2d0ea840661187b0e404e0900201482af1368b4a03dc690ea204d0800411d020cee05c8a4d4c2d2537834c798db1f6809942b06e48936892910a0c214449508a9183801c386843491e0a0794fe00c9944212d95c6c8d27d289061459c22d8d21d4cc850cb4d49f046c9ec48467c182461c3845a22518688d280a007501c0334623ebf23916c690ea2802c8f8322d10a4551a44091d263d23a806a2c1834e31acc2791051250e33a326088b634875102a142832a7c277117121275062458918cb938a448901e5017e348204b6931e5329a1001a680985c8811ba90f22d6fae411cd1a9ea2141940842a308a8070e0d0281e53f803212585c69913e830ad969a927b12119b060337d45a01c752aa640c1a718d6613c85a77117121275060cd831404f8d2080eda4c6d0d2e0516875420262c2a00669447c6cbea503749ae05169404b4201e2c2a273469043498da1a5308104091d34601cd086921c140f201932897d484aa1b2c852345a6654e59691d11b19f0745a2048e8064c7a5f58eaa83619d1930c45a65520d4e48ba2891d48127109280771a41013b498fa97434a2d0ea93537930b81021a1ba90f08140389b02a1d042c7c780469b40990903c0302c07523854d1fcd253087068140f344bb2a4240b45a9740b23600d31947a02f1d4522d0ea4803c8ca3ea3d83a2d280571a4100bb498fa974033420034d023c9c0bc08ea4d9e2610225325119b26b0603c80e144be1a2010247596b653324b2a61976504a2d10201e50cb8078ee0e8b43a91da63b0ca88b83c75282398c98247d4badf5c80c3c15dc9acb438348e20a26b0791e8f413226284692224e07d3128de02520d0dd487b088b43aa69219a32454869351810972070c7a3899c0580f1b4888d6940a08aa34a8919c1e4b2803632de6f119464518c188c2cb25662f9c00e8b6348751818f26710da328f4898888c48101a63cc5d0714b31d638955caa648b60c45918d1ca3262c995944c8544346918472d84368ca3d226222312042111680698c2cc6328a73fcb25e1b0c66f4c6d351a4d0dd487886b908ad194010d022c078063a085b269f18c951c92648ae0c14d8aa8a6c81c45a4771ce3d48a25b5549ad65a4a552fe0d2bd592b35682089852503d31ad11442c206fa44f31147a89a03b12c0a6249148090924245d420084474e222930b000180221b119162081c9092ee49a87e6e2db61e9eb495ea1159a81d0129444a86404436c5d45a47526cf1b0a4930249e87665a03a3924503d9a1050070e50dd4a50335a2b0d45850cc8ec5450c50bd0b429a4af566a0741ce32190ad1046a158f43b692bd422821a0b350d2915ac97f22d23a936798e4a009a516d30f63281d2e6064295001ce30be8a4c274256221180b6a297d08507c9748c461c038071852d92c9b2b245a47432880bda701444890461428f8dc01c184545a47526cf0f095d0753828a204aa0cb06d4d47a5316f183175419061c825ed4d42885d4a218d257ab35a2a8b48ea4d9e36149260493cd15a0b256ba915ac97f3554832c09242420084e20b8f0d448381f2fa82a2f62f28268220b25dc0785502f100e5a683d66201cd084a4d40f40d2116ecd68ab4568241492c14426a11125acc84b981b495eacd68ab4568380816121822cc6204924872f545a47520849104e0f002592c5d46628301c0580f0158807201b701ac03401247196825c45bcffc91c5d44f59eb3948a07aff4fec4e475317f26e16d171050416b3216e3f717317116f0392da7eac40c45a47520849104e0f0cd68a8450128fc54cfcc9444b8404111a00c46e03c1320a4c123d801dd54866631641ea265b3448207a131ee3947b4648693544b454881c7e204c000fcc00387a074182c294668a90d7de2634b5f6822beb4c010ca51ca2d23ae470225c2340888850c90943a10404e001ea51f491f9f3bc9342a62c6081050160a403065a081be88f4f94f8cf854a62088cdc8606e5840e51d91c9e32964b45510a37007184c235155122214a7d90c7be07245b88ccf740d5029ed834c011455a0442d6163214620663524371303a8ca2d23b49496c55c6203809002018058925a57c2610a4a4a586a2f121265f03c5189af657c26055eac668cd1521a444324251a8031689607404cb02700c8198a8a2f0304a22d5d304a2b49007c53203f4651088e11da11a81d960090534548691000bd40fba01608400806015eb89283101cb38dd2101346510da112886a357aa892f4df86c4a248f4520c4a4814af161a884487e08a4d879eb83cd2271010da3207518b1d00cb2816fa28ed1521a44002f563286484a2d23a8356c8e3cb621883c97f3f1f48a3c73c501f87517a014d19a2a43488004324251691d183c3315782fc11900ddf802a2961bf02f46512fe1debe8886d0c44afa8aa0f21df43bb01d0128940a6c9e40800f7950b9dc8ae9828152c676e44600dda9d99108a5921513b13af3ad30df8060120a57a94f1612134512855d1004aead0c75200d848192b22b674e43643e43a2ee95f043e74643a6a21b3a115b1590aa3207404a25432a2a4348886484915061e21c82601e0900a005789052b4668a90d682218c4395ea444324246057c0182100a854bc49519443182be873e4080071150b90a8ae9828155e2984222439f7b1ce9cd8aa8a68c2218c43903a0257a94f11173200d78fb090984268a250a68aba21105cb9caa18064ad8ac8db933910152ae602844554e3c228cc395fb454089530095ea877d0e34445c58a89c49c39c280370641e70241a6fe00252c414d14f0095f203a0b37d00603402a092f117e486040a68a59049bd9bc9bb9039ba9b99029b88736f61904bd68cd1521a444324270ad80198461ec3901383704805002bc48294
def w11 := ml_ 200 0x18000080000001000000100c4021838000100004a1
def u11 := uo_ 19 0x660784c618e3243ca300d844e6e9494c6c31a644709f0be565f02e2245558031b87846ac601b0898ecc2300d855b168dd19980d855ac6e2dc553747660370c94601b0ab48331a3c916e2aad981921b0ab58d4278ab1090cc06c2ad7e7156211ba380366221a8f2440146ea2658043c11846e455218c00b1559d34a1e266627822ab1a241e8031562bc3085267e6521ea2ac47c351ff8d845b1822a193820d04e72520f890a4de5efb7d8aefb61eb1d3b318c0ab55cabd85d0020237c57cb096cc5ef0082904
set_option maxRecDepth 100000 in
theorem c11 : cs_ 200 a11 v11 t11 w11 u11 = true := by decide +kernel
def a12 := (uw_ 785 13 0x62726a1132511287615ca189160067060cc650a5c6530a980660cec3130000a6e05b39e3301c5259431092b4aa0a5f9421ca25064d2246133c65e32e9414a059cf28093fc9f9768cbf38e1d1cd5432d52f16a4ec276052e80a48800b552e0cb1a7864c5d7c9f4948e2852d8cac98e32a713b4fdc4c16193e1465c4ac59712123d4b4b4593db88e4f4cac64ec9e408b2785fb825d9bc32900c0ca1c452775d03759c42b0a01c2f524eca59002acbc8fe44127349d64e92730089229c40cbe3a0a96185d272079920c0d275f29501b09b4a57193c9c5c3ee1e52b49c16a0a55287c9bd4a832660612114a64b920798941ac4ec5bf29482a8cb227a1184c703255a9c9ba4dacb12272e1c90abe959414b8904016279907d94860865eae65816b3c00681854a254c19249b24d6c9b69785396ec75e24c150e4d52695281d764d126793349964c85f0191c98c286cab2688070a7f26293096697cd2606fc801d6c8e090acc97cc3e72361c0038872caf6244979942a4f61f150149ce040588c8897ca4d70ec975c3832165e3178c4925c70dadb24b614c92d05824b207b526496002ab7b92b8560a8c00f92b4955bec15770d32a8c4125465dc94cdd0156053016486ac50282019e4a471e6e2c945930c9a389af54bfea4b70c8c8028f25018f945d9746a92623444eb8d1a28b386080451526b2c59c1b24f9272c50bf8c9418f4935926010217b16980ec106048c754944c86971119a804235c81324b80b4462a317c98cb7423893357ce52022191c965854d65c93f9be724c92580796b60b42549120c2673b7030229830612059a925944c17925292148eb70223b85d63ec195a6002015a60e3a01108639249041019a490c9723b1098e40b1c6ea857d48c597700986012c0552030c6c0424e95e837742b80a818d16f584c5b330d92b0e84a4521f82b02b45735ef1844e9acb86fe32dcc1ab1918cace410ec9e923c91976a03021d9710a8ab02703914588a45d6cd8578eb642e285ac1d7312455afb2d8c1eb4738d92d4910a4470b380d73ec2a392c911486e0230b01aa48604352137d4868702644b21825ab7230c8c6182cb62218180648400264a81d0baadbb65ab7e0d5606b5e1951c0ca5412fa8c5c0a4ba9520919089646b5ec2e840da42a52028fd656e15920c900eb4a3e91f9d64892e142b21d608eea3d5a190d96d0c133ab8138eacba400e9404996a3c2612c8565cbab5b893e8154a3b5b72c21660c082222eb0eaac96237811964c03c214b26405c7545ce1cf8e7a738037ac48c084a80202c408a462251d02356c6dd758f48f8a7a41901510c489abd92a5ace8834b5802248f4e96bdd91e185490cb3b3048051680b6165a28e579261a5b532cc164c585d911e1c0a7536922d294704c32491cd5634e1360aacf404461026d981dbe8c0d5d6ad9969c42b6c7987173ab132a41818c3c00c5bc11288e003e5aa127575c4e558e953c938b495cd2c80ea442425894f9622b2d208913d6a4b0458d80109264202109254a8441d2a9a8dd46d23b5aea8d56b405a26f28d084e5f658c1548a9ca335191d4570675023190f1670b1720b104c86440b584917001641559495749ce55860728c546002621611888bc47459528bd702b0d3a7ad2171c5c339b160083054930e997562a40e311907880a499591ac182ba46d201b29482edf239b91d4a7800121111588384502091034810b3426b904002449b203902960a739517103003200a2d02c0484ab0c591100081240120a000c8d274e20dac009aab03).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s12_0 := (ui_ 49 0xa16277adb6746640aea0aba3173706aa1a3896bb79a4758ca29fa60565816b8a885dbe6a68876dbf1085c7c3c1c5605ec6).map (ng_ 0 u0)
def s12_1 := (ui_ 33 0x9c72ac519a705b676b654c7aa74e877e180d8e5f699796a4a5ab30a68f9200807c).map (ng_ 0 u1)
def s12_2 := (ui_ 3 0x141e22).map (ng_ 0 u2)
def s12_3 := (ui_ 37 0x95815892618e7e8c302e3312153d6a5942847473726f22111a3c7d1b376e642c89492d797a).map (ng_ 0 u3)
def s12_4 := (ui_ 68 0xeb0ad7a0fc43a2bc32385c6014eb54839b2b7b3b13c1abf2c7bc0bebcba83b6bb74c159bdc576afb4403f188d195843321742124a7e49c720055d5c5a004d4b3b411516).map (ng_ 0 u4)
def s12_5 := (ui_ 66 0xc522c1c3a4c2aa15131a1e0d0b0e1c23a511643921c6b4bab912143638b617bfb73c897b7e098d040305858776552d2b9b607d0a16797c3e8a867a408884bca2bdc0).map (ng_ 0 u5)
def s12_6 := (ui_ 40 0x8460371271d2d36201e3f785d5600026405090460283207312b11212310226c6b47376d6952382e).map (ng_ 0 u6)
def s12_7 := (ui_ 4 0x4030002).map (ng_ 0 u7)
def s12_8 := (ui_ 1 0xe).map (ng_ 0 u8)
def s12_9 := (ui_ 1 0x11).map (ng_ 0 u9)
def s12_10 := (ui_ 7 0xb01070a020004).map (ng_ 0 u10)
def s12_11 := (ui_ 13 0xd040c11030f0e090b020a1012).map (ng_ 0 u11)
def v12 := (((((((((((s12_0 ++ s12_1) ++ s12_2) ++ s12_3) ++ s12_4) ++ s12_5) ++ s12_6) ++ s12_7) ++ s12_8) ++ s12_9) ++ s12_10) ++ s12_11)
def t12 := 0x2299d30a4c4cdd2aab03ccf6b406a920f8025ea85e6d618af51ea51430a0736722d3614d85acbc755ccdd30a10902aa552a5968b114090e56eab59d25b4aa965c4206db0997c3eb20760bcf30e9f07940336b0963c8617e22d2e6b17885455cdc14386c88482c5658650b4d846585c4892a2c3129c3a892594f90f4fc985084814b2b755aad1b8734ed80b01cee8902c68201ce0c4b0a8b8184db415da6f52d8c19aebb9215af82887c19462d1b89670995ab088073ae0ca7fc975781850a8b855c416eab74017c264cbc0c6f4c19781c4abb07b068a6b05849a13c25952cd40f98beb049b29278cfa12a1d1ddc0e03c81f92ca8a674c29313374aaac0d33dad0240097aa4840f36b0963c895862bd64e8f57fa185e8d9d8148b50d8d85c50b75180c535ac89a8b96b62266ae590daa954abc5a309e228110ace9853374b8b056201e76700ac17fcf15fe9cd92a184908b4bdafeafd80bf0006f86e1d55a0a18f288cfc2324423615942d5d7e49e55299655500a593849560a61421205548c168b3a679266fbaa1415b290dafaaf9803142a8446be2bde282634d8c8d52bf95d219429b4bdabd631a6c615375ea9218f2255f9b07a33111942d360c60ac49ba6142120554a5988a045baad67495533a09afb3612cf7a407be0ea816038067364ab7090b4bce1431e430a233f1169192216b0d8bc85a564b599af28e88c5240b1a0ce2f18c483097061a137b0950e8c19b87346292176b41ee28d35f29521f6d0328509b4556b1c55da4a8b1768392e18935d4e242c250a0653fe43eee2bd143db3cbc22417d5df0c543a90aba4281946305552a9514ce9853374aaac0ab3db774d0241c97b2025fa8617aa4851697212c7912afc6b6d83d19690d88c972e90d85c42f6eda16ea0a6dd90b96b22266ae5f11408ad674cdd2aa804ac97d24cfaaa13e2c157c860c92050a2588e001e03191988020f9e9112a5407463094c011bf102d008434a9c15039bc04006865046aa206532a830a6c3727285ca64b3824dd22c4388a043eaa84f887e3c60b3a400c80640105c449e9cc1592fa18902855f26456a55500846fc5ac83601a0108695382a07378089a17f611aa8b3a0885c864ce6e8763c222790c01e018800c58094a9b99ba555008819a91801b4d35113930abae422985d5362e9b210c48eba2652b9e5c268c38c0bc81f738154a860aaa016a6c05cd2995c24e4c2a60d8c65cb5c9103e255500ee0239a1ad865c709542fc4fab059d200064011e1592fa7c4312050abe4c8ad5a781f11201a0109382a6f08f43242e27259ca650fc2e28f886171302722d544a9930e6a6b86162e63ce2ce93eaa84f8836004261e1152227960abe4c8185baad4aaa0156182429bd02f00844734039e92be6a230e2c2213880e5c10068042020a84458441e2ca963003c599c10135053eac1674aa13e20980019005903c2aa8077007cd0d9a184a749f55427c40f002b24298182832009c54261e1113caf9322dd56a555008a969e0e0167a4af9f6806804215378089a11117f20f61258594ac54872df93c8079c572100b2deadda58324087d2ca302532d0c475a49a5849f10c155402d1d6e5b8b6e9a2a6081655580a4274d11538b11cb6a702f95f4cd1b6627a3cfab055f2649ba7c430a86228116eab59d25550085e0034660074636c509616889305af2959236b47800c8d8f5b1834980169a74915ea5ab187106a24c2841f560b3a66eab588a045427c57c84e003419030b74aaa0108c8d8076b3244f58f034c600730112835b8185a9222b25f4312050a4e546da71e92f2d290a864dd3e255500ce93eac157c9915ac45022a107c006806cfeb7871509a1c890889e4c4b314e9c13ca56182429bd01cb18107800d088c1886860604340fa584adb09ba7c4feb793a4007d582a4d53a6c4071a2a605da35a11156b34222b3edc17f10f1e921a3c20f1814b06cddb3a60abe4c8442c6042091e0073d230b3668ab3296119ba7c43046c7d54e9b951da688688e8b16966925b3206cb82965564c42c566eb4720d27e1088834d147a4211556b4c4023ee9a23069b82fe6a5911e9686b1e1e444f255580a40c93a688b044eb1ab16b12b0eb0a3da7a444a893c58329502d18c2522a00cd0607d24e5a9304634158157f30d2d561eafa622553a59fbf9000fa82c5f4740a11f007a8af667259acf4419d8f6abcabb96a85325753c112ab9807340072c303e9272d498231a0883e5ae26a230233f7f2001f65882c740a17d56f11f722b6968d6b2cdad267a676672d415873124c4cdd2aa805a2a5954aac417422356208f9125675b158bd0b26b28e98131b201a01ab36a185169c0a281e8211c4954a07c0dac01d552964aaa017c00e6d518c790c32445a70d603d0a23000e50286b1ab08a98e95555f15355d04892a940781b5803aaa52c955402b46e1550061852ab994baf851aa9019460824544474cdc6d169c35956c0f4288c056a090692a623a2d255e66e5522a2ab20ca744974abdd22e0c28e422a9562a952cc4502439892ad66e9554027c87a278460bf6191981212924a581ec0b36a8c61289585a184c07ed9045a4b5958e0882f616c0700c4155c0816070889b084aaa54152a98819ca593be13e51335510c6c081525e41c07375588860582ea961c890949606f58a4941900591d830a10903124aaa012da038654c05328e66a8a42d4f2b1e29fd58201a2de85215eb950454d08172b14b2555008b623ed05497907054dd5a1554027057c9422e200b573124f9374c284240b4582aac552c45024399d30a4004045d45cc2066a40ea96467d2669351e24a55247e40736b0963c8950c2cccfc92172a3a469ef0075146c480d22760f464a2ee0e3235d320c84f0b0c7d1c1db50da42ee63aa8222a63663262eba0e2da785e067a02984ce0eaa552a5988a04872ad66e9554020b9a3b0242524c4878f00780e059b584a184c08b4969c110b8256d60c06842401be0734d4c4026c23150d46260f0e4486830a10902aa52c955402195301473321558f14feae0959f0ed06081434a63e06b3868552965a29554037c1bdc834a63e0671b4fc0c8032454b0e4484a7b06830a10902aa52cac07b6812d00cda8950c2f445a882de22e6a0ee8c3f240a949496d3c1a898463dd78a399fd3f219124f90f554aa588a04872ad674c299ba554005d47d45cc81cc247cc079b584b1e63e8950c2fca7a45a45c019512e121252a76d80174e46dc6c85acc4cbc53572a59d20022e581752a9852554b8b500180e70d643e2a6e3a16f690f68a8f1012534909156c348cb422483b82a22412f2c553a4aabd57816924131007bbd0f00090727e4e85ca6a1bcb4493e43d9ba6142120554ab154a966228121cab52aa804b8af93207e17831919812401252494b0158266d518c2512b0b430980fd8d99045a4b5958e0882f603d938392c6093340b2f200c40081636108a82a103413be652942a021c1028a48204014a28b59705442055634cdf003c50a8a626c4cd860a9baac41b88a040ad52c39121292c02e4941900590be4c85c4c284240a592aa805680792d78a18516a20bd80bc43270720803979007b40a065be4a0c75e7052640a28e0410308032949ca0ab814515170840a96496bc50c28845aa949496158d2f1097c296a50200ca14ca6d0a4955a2a5872242525830a109029655801c852120a4a032918c1850848168b05674955402ac98b214988284d4194407057c04390ade101a3e89514a42c1a6ec450201f3a614af9a56a522e261421205a2c15562a950a800808fabf85cc20132184b805bf24801d275e0d8901a1289591bb07a1ef3251774890e3235d320c84c6228126e9618fa38e07485dcc7549401c2585a454c6cc64c5d7426555eabc1201958382921444790fef00d7c990b8985084814825e58a954aa54b30e55aa152aa80427061a049004949319210f1e01702df0038d00336b094309811692d38221704adac182d30a10902965a2ad00b6e065c605242fb096bc54406122424dc5a0a18fab0c42c1d2cd3291ba8804d0463d96a061a4245a706c2a25ab1305032932aa806f87fc73c300d47c7f5702d612a7ec1952c39121293418508481552b03ee680d1ec86145a45c03d1d220033f246350b68b784a9f11c54a4a560d0a363ee1a5115892513aaa4077a12160aa322d6622226a2e616a851551351130f50f30d0653cac3048584a14780650e255569695c286985aa01d7c971552a95a2ce92aa002ea3eafe1732c04cb091f30612e1710272401ce1ac942c741ea01c2512a455a83e2d216f5014861421205a2c152da78065a120a1ef5073075055031ed105851154aa59d30a40700de9404d09fe7ab3f51f4e93ed009f22269ee2a485828b588f889981a0074113a44aa797aa5a5709ea803031d051558f33f5eaa4028ef3a4c4cdd2b24032e9e611d4e9f55427c5828cd0c11198e0d02794924c761493614ea3141324312d0964ee678ac0484a941f40f140e2b93bdec02cf180801a9f4ed1cb1e14eb2cf3759a2be0a15d2cb72274803442b1c1e562a73980874e54e32c9301049d2764a8c56ca8488434e1341ee4df13b4dd069ba555008667d466b8098734564f8863409d4bec8142a70a49d85022279312cc60a64526aa153a6c4813a4000c1205e098f1d0324848a038389638848a35a038206f2969b62220fa10792b047a538cd900735ca744457f94cc49d335534d34533c54123335842ce5fe996a84c94c74c54c311d51a4cfab059d23245038c41f149a2038e12c838d49470066954acc17b044e51e895d2fd193ea42438324507c4889e526880e3bc823c7553200c3e88d2ca79b843d25a74e725fa64889ca2912ba10abf42a6e95932262598444f33a400c141818d027512036e06c2464aaa015f22fb2050a6657b94099521e3c016684031a4bd0c0b188397a9799788a5977976975820ba4b9cb94724b8cb84b7c2067aadd1115b651a7a4b64b5cb54b4d066e95932262598444f2c141818d02751202e6833abed3a40329e21a3d63ce3ca561803ecbb1e367008b4407961229d2455a13e48887d51279c226e955402be443c564c8989661113cce90030506063409d4480797d90285332bdca05c0657a8434018d06058c41cbd4bccbc452cbbcbb4bac105d25ce5ca3925c65c29725be1033d56e888adb27d3d25b25ae5aa5a67dd49ba564c8989661113cb0506063409d44805ce9f81e71e52b0c01f4f1808019612bf2d11e1671678facd15f050ae965b912dc0194d4b54b310b2c90d58e0f2b14b0c42c1674cb11c52713d2b04f35e4abf4af1e14ad0c9ba402aa804b69854b2174205026271b0a650463c7402601a111aaf04688f95661ca1b4d4ad84fd184c20c416c1d55a9568425f1d31dd5a2549558a8832a5d0c274529c98cce6e85d263454120f940aaa014e10078e803d482c6c30552c8119d26258867c0580e86620a04421d49d8ad95e82cd725287128c28053284018213b23e45082984dd68a82458175b0a5931b27c41476c8493a0e49b4224ca4ba4aa498d875c1952e8613aa2e580e130a13a41aabb0a12a8e18154ae35d0b24e456ca04424480501e3a1b09327497119360144c51c302a95c6ba1649c8ad940884b4dd68ae44b208400d900de08f90dbe819375a2b90112449b52c880efa479013a4010360a85d0619966006d60aa8503801d0eab913521991a00f2922c19720974309d522318a15b8999e2839d25c7c84c418662bc50f37480175b0bb0a0d1506a094d29658cce93133c64497801a3312243874c713ba18a9950cced90a0431029e9063e2b5280828ed83894d1e0c98ac8aba40a3f8ec8db8eb8d81952e8613aa44631c4dd0baec68a55500a70e78613c4a0614209648103403422355e0b051f2acc39436ced5628faac14f0694c2554abcab454c47474caac5441952e8613a25528f65c17408ce92800398d75d8d14aaa014e1cf0c1c90552cb19200d27294f1090902cc7914d2809c9800552ad03a12b50cc412cdd2aa49449c94fc0012dc173ea7c582c05602184800700418485c05fb1c54e00292d0ef4629d3ea335c1374f891202b054a2934c09554024028131d91dc5249c6c23c39a18ae8192281c6209180f6d2ee407625a23aac8a947454634600d98924e295094f910c731cb47146f46d46b373ea6054ba3480cc67253570e5a329da8b80ac141052d18c724a7518401c2086c5f45d29b0e2a14729b1070460a335c13749901480501e3a0648a07048d882121c2aa805385242033638ef210729913114735d03316ca5ccc38a8b28ae3d3844e4fa5093b88505374aaa012b25f4b6b457228345b48312622c0102046a48aa75207b051a2896298d78d482ac6228882b6948a058063e6d84fc13416c695220a26fcc2278d7a31135145238d7626fca3c01c6989609aa541c8928db11d11510c542883d52688287e87a27a87687286e14354a1b00e354087cc69b604d13374b6a91d4c6588a0489285520b454128151e9553e1231bb12127f43dfa5a13e8dc80480e70d0d43886603c50974984a2d0c401c2f44d8442d3792026d48e572a1d6c2b10529124d28f221092a3428acc61e016d752d1504a05286c039d85271a01c5145882a1391a9453791faa1d094a24e84d4233a151250e84235a8bb07cde44c520e85906ce74d6834450225200c499bad15029411554020d9014190322c8d505fd16c27e8aa1140f46203806081c20b69069c6f4e960b942a0aa2690327c039d2a2830418267421e2ab4540a40455500806081c20f4d38de8e0a14e3626902aa804a1b00e75c6950e0a0ca050442d8295540201821c80f6f8e653029828d572a704980ad1502901031049592fae447cb8d28681e1640d4507c450225200c499bad1504fe0aaa011019b20003064511aac14b0875be8d91cbe88168c1370f981271a6fd13603a028de927e13d92900624cdd68a814bc955882003e1bb43dfa1b9279277006e25bea4239c04ea35377f11262281129004a0a01a00a20a7f27d27b34540a6edf47fe03cbc9f21e9b92792774294e6872ff4fec00e20170d6f10961892f0060e7a0fe49a4fddc036e7ea1ea6c7e685afc4fbcfb4facde5cb4540a0045a01a710f136636a7d26f2f9cf943516a6f26d26b37936aba1291704cdd68a81614a5388588e3e33e10ed7be4ea7ba7b670a6cc6c4c4c1784bd85a5da2a058529cc002e2be5c0ff138ab0584de4dabc37d3624d684a9a4f64de4978b974325d412cdd68a21a2b127001e47e129c428224a2aa804cb98cbd723b03ee048247e47a47219aca53005a29523d5161b4bd31ab006c435e4223549ba30dc51ba0eb497a279e79a66a468b0558005504a052ea094088e932232aaa3cb3c97d1b6806dc5908b070f1c2801af1463c70aaa40c581a809f80a1e18fc8e1e0917ae08c46b43caab194834582ac002a62c80594a052ea0940881fcca030d6eac24b07f4d580b00c0280e6db8b21045202155402b884284b81503815a03093fa20402e06cb21496a43513326400d863bf36d77a26c64006acc5639e04ce3f2226e901a29554025b4a04c4e3614ca05d48da4031aad95828d11ca4dc864086a51804310776b613f2807083105a884d3a10ee4edc98ca26e931a2a09520b18c9010297504a044ca988058060246ea1902021881f1408849d9da93092f9d9a2869507414c192660e25d25b42208ec4a912cdd26591482c20361763af5a12c8e914141a30e2a8d752492180801a1988133282c08852bbd8eb49549446744f46849512b19756f013d1f94ae3427524aa8819d281108e9ba4c68a816c840280f1d0d85d9055048112e231464d80e8283461c551d3bd8d740aba53012992889e8d0803ae24f19f13b24d22151375d189c8ce94088434dd68a55500a71c84c282052ea09408c0d0002398203364035d1b292c924018d560a4dc867d0084f4dd2014078e82aa80538e42641540a0c3326400d48e8656210914e84e7c1c140e00343a90d0449a808865ac93312f4112971f241098897a5c8156b340129424a9ba5550096d08d0ab812091f91e8cb8b495d19ad5594b9d2611d80c9613ea8e4c000d088d52ca345a8b4d62ac9590b9b2372354a903ad24608cc4b4e65035cb9ca9895d032c002a334fab4541a825028112c255500b2963265407b10032400e0251498ab259e2f0968c99c98fb4167ae45024c8918aa88bc7e7c0e3cc97b835885740cb000a8cd3ea044900259cb1564ac8578e34e2c01b894f19a92d22d38738518f3833811ca837f37d00d32231e6628b4634cb45155402ca65280e0034760f001f32804b4c25bd8fe8d0959703064a57a8c869948085658e98b319a23793156ee013d000ac44f001f3280c3584ce1264a5003f2749421515893800f2129c424a9ba5566c9f53e2c1602b010c2426ac01e01232291210317eb7511f11d0c92363db3c6e644e6e23d23157cb6f36d22536b3692b
def w12 := ml_ 200 0x380002003041010000000c8080003000010001002000080a23
def u12 := uo_ 24 0xc6a3cc45b10e302b957ae49f028018d437710e30226636e450350ddc60636de1fc99238031b87863022663461a889929b5e57cdddbc44c7d2499400cf08d4377108acc06a0da634c71564617c08660ab0853e424617c2e59f1b792bd4884ad55dc6188caf93c3e34a2a884aed5ebf787ef856b2be728f894cc06a2bd8c0f85f119e42b957b0063041e7c1089f12d650031b8784dd119803855868e2d41e60a94e10aee3a09506d2b170031b87846a90c74614e707dc53f665c84d993636caf65bbb5e62738b4de208c2b7ee7660fc88f3e2233044c9ce2145a5c06370ddd144428b4de0ccc0c64603746e0df0e4562f21142c37e7109addd143e1889154acc2301ba3706f958bc8450b0e2145b7c0c
set_option maxRecDepth 100000 in
theorem c12 : cs_ 200 a12 v12 t12 w12 u12 = true := by decide +kernel
def a13 := (uw_ 582 13 0x256033f9579b60a58a8637aaa15b1ada59574ab655811d19f18f0c924275422a0cb844875411ac0b44c24955aa05a1c4fc5bcb204a42a809551c314fea7e3801be4a6854c3a211554faa7c53da9e94f24a02869bf0a22a782f029dc0504ae71b0cf409a02353b1da49b002c6638599772617687b6adc6a76819e4aa48201655a301488deb0958617bd7ce4f065a05909d00d4314a9d4922d863b3caa088a4419539144998c9205036996e6c00269ad44a7601b008812c93cb3759f1074024c559530189b14bfd5d51341614a74539b1edbd0c9153929c654b2a453835958dc5fa08d29bc2c613819d91d1628010951922c99ac0a65498316de04f2ef01597f2c8c2cf4a8813e4725fd14e4232b9521f0ce9778339034058a5432a004e8278274dff7001510e8a74826491c653ea6e5d091488d443271a10796e84d65bb9171654b166fbb7f94da4bf2d317f4e8c73a249ac0160460505a02d484529e5bdb8ce53a6232ca9045c50ca260bb89da30e265af9d81c647613952fdc12ecd603738c408046239300b887875e3111d6c0304db0af130ceaae2264b2dd8930c163a92d4d4d8a6b5c891fa5387560a7af24ea04485b41d4497202b62e9899c2929b2879d9a53404566338c198b29930ab2e48464a95354a6252e75994b38bceb0baf225ad216ba0635973854eaea69215132ceb4cc0714b295668b5b5a0ac11988cae5b1b238a4048a36f80941606256f59bdc918b4019c29a14ce62836e8cdcdf044233f3008b98b2c94a9024012b4322c2cfd4ccbae94a19354cb29319b35c96ea5e6003ae9569a04771710696b85be2332fd58d04d25323751c5ad746c2b7a895e11b63e182c84d2923b2aed8ba729127b0cd5c585c620c980d9864189483060aa602121813a651eb6c217989c81473f5ac2ee012a4705bc388d60e463212ca3a51ab3830eacc0b7e01e3109650d5ab8d5b0ad508da00b5ad38ad4c603a009ac3d864b272141118902cc223013289b44cf601aea0668b312532d5a518e2a201817066606d23610056400022012c40032c0e3a780f964675358dace8e9cb72581ac8598251e2469194a5ac6c59a9d92516c882173049bdeb6b9450cc88425fe30e1d756444f43aa000c0de0065d6102cec647a015121163e52624b00b5ae645323990dd6ce4d9221a989752499202100000247760c95749aab2959591d58025fb27fb0f169e42d944aff08dc43821000002bab1720b111163c7012199d8806e4152a4acf56104d72060051ba652724d2d656aa417580b0ec824b0e21e94e96165d9209903d61a051203901880a49523490d481c408).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s13_0 := (ui_ 36 0x6163c6c5bd1d4b463e101f565a78bfc35349c11e45b63868876d6abea36062bb068caea2).map (ng_ 0 u0)
def s13_1 := (ui_ 35 0x65965a9ab39d971d340e16810b850006047601847a4c746d6251607c614e5f5ba4728f).map (ng_ 0 u1)
def s13_2 := (ui_ 5 0x181e1b2015).map (ng_ 0 u2)
def s13_3 := (ui_ 41 0x530e901d1e40566d2f227037469c6a4a8b4f9d711b2c42013a323111306e848958791561927e1a7a64).map (ng_ 0 u3)
def s13_4 := (ui_ 58 0x7020065c99a1086a32486e4fa9030c505a1a14972b23c405c54b3512b2bf3b3c41c185be752c84ad16c017393a76b401b3b115b642af007ab543).map (ng_ 0 u4)
def s13_5 := (ui_ 48 0xb6b8c5a05c7fc0bb4030312f81750a1692098395827a44799086847e0634643e2da55e11211422a6a2bc0caf2b151d12).map (ng_ 0 u5)
def s13_6 := (ui_ 33 0x7763691a1c6a3019504f3734386b20230002222d10701e03322831522b462e5136).map (ng_ 0 u6)
def s13_7 := (ui_ 4 0x20020b0a).map (ng_ 0 u7)
def s13_8 := (ui_ 5 0xb15050109).map (ng_ 0 u8)
def s13_9 := (ui_ 4 0x4010d0c).map (ng_ 0 u9)
def s13_10 := (ui_ 5 0x108040a09).map (ng_ 0 u11)
def s13_11 := (ui_ 17 0xb03021109050610080a121416170c1513).map (ng_ 0 u12)
def v13 := (((((((((((s13_0 ++ s13_1) ++ s13_2) ++ s13_3) ++ s13_4) ++ s13_5) ++ s13_6) ++ s13_7) ++ s13_8) ++ s13_9) ++ s13_10) ++ s13_11)
def t13 := 0x131c8b0297d5c8293e44814a721c0a4f90a0525c830291e40814871fc0a3f8fa051dc7b028ee3c8146f1dc0a338ea0517c730287e38814371bc0a178da0509c6b0284e348141f19c0a0b4c0283c900a0b8ca0503c630280d07813ff18409fb64027dca0813e717c09ef8ba04f5c5b0279e2c813c715c09df8aa04ed90f0275e8009d38a604e7c510272e278138f13409c340a04dfc4b026ee248136f11c09b318026bcc98135711409a788604cf8e013371040997480264e1f8131f0f4098b87604c1c390260e1b812ff7004bd84012e60c04b5c35025ce10825be0e8259e19812be74c095f86204ad9f30254d08812a70bc09532e0253dfe8252e168128f0ac093725a093f852049dc27024de128126708c092f8420495c1f0249e0e8124650c091f300246ce48122f03412274062ac0032c94321687a66eb52a82e714e085110a8041a312086f0d0d404d5ab9971a084584c40800c07d4120e6aa954aac42eb45057dc06f215078368322764ac07e0681059bab716bafc120000328643682edc510abf943242e42aa2053fd2326aac4087c44acd744834003f10490d95850cfe50c90b90aa8854fb3dc9c9008f9354ab4062a84d0c7a0903130001354091c111143ccf734b0547e48dbad3d21c42041a841c80dbc34230037ca3c68330a0a0990089f89e8ffa70138a0feb6846511e64e48b935a0315426864113d0483c0c00207a06a71b82477856be5eaaad44dd693534a154e89812aa05aa080bf5184f1cc911ca80e705ac8064839aaa552ab0fc0b6b204a03b80de431be739c96da0c3ee3ea422762405aebe911a687ea7a439014f9478d06620f13f13d4034e00c9299a1190c4013ff1373fd2438c1f5f2ab50775a114c0a5502ce29c10a28041ade13b0c278e65c6bb10422c00c082801ce1be30e0681bcaa94166eadc490d75f9a8123fb00289b89a207220a9b67fbad9e38d2620413126aa04959ae89068000c3f1049fc8f7958487eed43f520751111343a679a66b9353c2607aa555080c08006fcc41d74763409e3f13ef0c1029f69f58c09f49f39f28ab9f18f19669a10181c3d27bbadde1a118309e3e57623c40668330a090089f89e8ffa70018a0fe8e09529193f6646d1119e4ec4e47993501c080189068003f60c1376e1f09ef991b42665bdd3db4897e2c83f2da0831ceb75a4d540937061e83454a764fb590f6475c75440bf2ecc3302954aa9a585215ec0999eba20bad09c13392a811adb5b0901201a018106ba7dcd47d27d47cc059c100c9380f0d2c022540404b49872ae14ceb58d0241e14053be6a5f977187aa852954aa806f4c7c4f444b47ac4479e3da6d290245dbcd0d030f2c7bc1a58048792106b1e38696ed74449dd2a080954f4872504a4f140546849c01b0040f94ed9a0cc88a5de19b2ce26810af2ae1482e09c6360624979d6a5578226634a1549285b03ce285110a8077e082d1a80180e05e900840164c0f68f4920c43ce4e6049c9e303e10a34aa20860906930000609a8f58e2870444389f8a620b008903bd1350e0493e4d80fb075b0a40312c3a98925e8824cc6049c923072508477625216040988f2880d404010cd831147721a3b7430134a4bec1d6a552aaed4d35d9870903327142888120221500ec410904c1a8454f4b48c43ce364992f0a658114aa8c007542a75d78c3900eb5741021447e8e0598c00c3a901d58f28090c5d4a0c90f1f24d4e8e9302d34b90648c80845c44478308723e14cb0606049c95534016674c4bad38e0cc979cc9e307d2239525a00d50405d388098d638568331d28f08ef894c05532484e41916df418ec43c8203ab998527c4581b90008019c10424ad005ae92069a8862647f1ec87852e64584002066555d19be831d0960774ec438f94948ed830cc1a1253b26439f1d71d51e20c7f1ecd0954d493938637a74ce74114dc9a50aa6053cbcd0ca1c436b5169a5c52a90061993761e39b10d202e64494e5c0985137201c08018a1ca8829d128d39e72672271e0c2e34734d8289990ca03816147b1ea6dd0b5488691668024b10d9a1e8c1dcda86579a414849d128d716321cf38906170e6038538338137f150a281621bd199042c1be8b07349f5bd80072d101f217901bda6999202604b83c6a23a48d839286f2c664058415bb810018a0d79ba82e88ea24d640d88075e1ab66003021151131ad1900b921a900081a161007320418c8e91072c0021a34a34ecc095e12119f11f0416e14cb1429c93731b118045302954cebad38e00d50d84809996badc4485a6a21b79b69b59b48e29b39b287e81535ad8c346c26be24e6ba9a05954278ae29bad312601a31c46429960c12a9a927270cd6c6942a84524a0ddac8180b8511b2b402e300188603999d20100f1e26d4d5c9085aa85070440980412c4f463ad0ec238a67310585c022406fc1047054ca1211c4b75a624c036568346388c33a604d0b5169a5c6b39c00d40e20b0c414480df8de870f434607c003e5700382020e50a89c4311cd06ec6e43d4dbb48041e26d49085ad5505424e80d99890f4a04d6a66a269e69a0a1f99575a624c0346388c8532c18123072502c00e3040020a02b04e299c5c02020e50a8743b32b28163ad312601a31c6966924619d1d246c605a8b4d2e199ce0f3206c4099af006bc01c8c808d1c45c454125a2b1844c6b43b5a18c847c6ad24242cc000d49886e4748802c4869c00cc1a5090ccca9232e17801951a09819467e67a041a327dc2000c92426cec1056008342c21211908f8cf85056474881210d0003640c8b4d6a23a48d8032320211711563089872990ce8858cc80110922f0b34d6a3881419b10b199026008827d31abc67292020c984240d83e624c0eb61484530a354708124037470018d92225a10f160a02e0dbad1aa288520430a624c03463801bd58c210cb807081950cd8a1622008582e020909150f0260b985302d34b8334b00f568b0421970f0c882065454881092e0a8270c66e12220004341c0b03d9a8c0b556a2d34b8ccc42c334b064c0007ab45833121078644102a1091801c0b65e060180ecb40c038220a1c8460f96961308103193e00e5f520a3931e652634864c58030a1b300cd4bc3900d1c8365a41f612203e17d31e31a43262cce520b490232b3454eaca40d51eb11fe10717964e64a6462eac845fdf8b6248724d4f082e5a41b612203e31dbe5e210c65f0b155f2f56090003c29802e20195ec4592afd30a63e7bacd5a0940d96c70389a431d7218d99eb193172e8720b826c2610c640b0a6017cbd52d220824009c90510310114d60a7cbe5e19c80e502d666ac5401b133e1988256c3dd4ac445bcc05e8dc0c18325587207816c2610c64030a600b8af97aa5a44104801f2f97862a4d596c253601902aca592b216c18930f382d88e1caf97aa0396902d84882090027241440c404535829353c27c63b7cbc4218cb152dbfc30e61aba301b83d900d00c44c2985870c24c1cac60a90af7640b037e186b013287203806c249c96920a20620229ac17f974603707b2be5ea88209003e1353c2545e8aff2fd5fa5f63065f25ee5ea5e65e23025de5da5d62fefc5b15ae900e093cbcd5f2904243926b1a61ac6541ae75c91845b2827105d3aa4147a8e56ad623e8517aae70ad192a0f87b1f005ae53b5b0169130be8bd9229792e3006035e0ac03743b170860a610cb7de85ba5b64c217c87b6b0bd4b2ad927171a834b0c3501c989c5ae5aab03b100d78a6d5da3156981cad12cf2696fab340c5965922ea4456cb1c0d63c84f21ed86ab14b0c5f45ed5c432035229792c13c000afc0d7c0af4105764caae498460ab73b15a9d0761c941deb8d732795248bd08c7705c070a2b32b1006525d28013d2787925dcabc746e2e900a71491d574bc93a177063ca275248bd872ef5cca0d1324472a0394974a007b87a4f16400d74fd14074b4552987038014aa9b85cdd8b41c0a984399872ef44c911caa0d4a24d548ba456fd14074aa540e001aad590b8a38da1c2d3130814049dae2e56c038725077a2fa493caaadf05527c0061454e4ba2852caa52a31592a129f29d031536012a648157480152e52a3d2a4c7852205aa3c945ec3500ca4bc50027a4f04c4e175251469748051ea45d29450270ae932b8b95b028a09245eb9d7220d8725541302c035d2a4702015d28016e770f4f60b98f070b23c1b41b2b2e64aa911caa5549279506a51fa1d145aa00180140ab95448049714714c385307a438782ceb20290c0396d139e237d492794a6941dcc35f87b1f00195102cf0ed499602b0d4b78384c002b94316d24d2d6283bd49203939e237d71a535dcbf14385e9f93cb0d40cab142812fb010be03801bb503aa0d602d250278130b293f93ebd0915d0ec56e3548b852859c9c2627b57004831d88613c8b2bd0413b93a93980e848d319630b9d7243587209a4147a8e56aad9ac051388070cd409bc9b44f568add15258c2e4b090c80d45a8d514a2516a9ac9a499c5140195d38290525c84ca4c628e602c510a314c24be4ba4b6a40826ab65e8b54295886aeb403362a05681902a4f5688a92c62c243203516a2944a2952c81895ce02be2ba4aa44287c87b504a0d86a87564acd4a602256c01f539894493c93486406a4b3c3c0e84927624721548a3890c9051b406a15f03c1d8e8131a632c61732834f29f53f31762c9418aa7f41f00c288fc285649593a93d200562b91e614b1b8b2835cc9f53f25062a9fd06e1cc513ca275ceb91c6a0986a264a8888e541347a02ca4a1174a007b87a51dba803a391b0ab80329e3ba5348dc74e8532a8705e51402955235373a1d82a63809742475289c090e5ceb9106b993ea7e62c9418aa7f40f8a30d4a88071324472a7944eb8d412a429e27a534945044d4e0066c3a552a0704c00946640bd4a674162c923a00500ac5723cc296107f44c9f93ea795c6c3526a784f8a31381c49b0f6a2f521169c294922b229227006e0402a250016e1471e912a88c884515c848795284e788df49a9e1262775b0b055ea1f4493b2754809143a0a03
def w13 := ml_ 200 0x84001000042390401000010100e17fffffffffffffffffffff
def u13 := uo_ 104 0x6621a4720d090e410f231e24a43dc1e0c7ba7b10f74f221ee9dc43dd3a89398f712ac1ea1406c7470067187d1ac6a0623cf70de19d21b424463d8c9886f193127532624e664c464d3c88c9a7711934ea2348358338cd22c61ac31ac6996e0d6d0d634c31ac6996b0c6b1a60d2311e6a86b0c6b30435c31acc18d70c6b1ae61031ac6b8388c6b0c136037dccd0dd0d823343743606cc06c1ba18d805e7086361b81c8188f3a03686370f205d18dc3c8f906370f23e218dc3c8f786370f202f18dc7c07906371f81ea1c5a1cc8687180742201a2d1de245e3bc48c47789198ef12351de247a3c448f4c689208f112431e224a63cc463d29892998f12ac56289cd5a542aac44e6892a1ab2a631ea24c664449947a89408f9119550225263ec4689560d61b308b6de4ca42f8aa3595ca15f1a41ac3584358d20d14c4283ccc4ddc6145aab562c10576fb12ab5781aa1ac35f4358d60c6b1ae61431acc48d90c6b1b262831ac6d18b0c6c46038cdb08360e336e1bd41b87886371f31e619e14503bd69c428c2f24ecc20031b7c06e8a78621391345181983cc58237600a9e442257eb8a2895e622f3866aa283788bcdbd07862139144d1806e1968c007fc794d4abf1ae7884e44d14607950ede62c18006ed14acf0c4272289a30331339123b0ed56b3c7389561e3354b3187700556c5128dc83cf2200c507bc7a0f1806e41e374f2200c507bccd120782010200c2cc0c62b100a8a1c88e58428660f244f322d2b5576e45bc35f8048a528be302b557ab0dbc41e453169310dc83df6f24
set_option maxRecDepth 100000 in
theorem c13 : cs_ 200 a13 v13 t13 w13 u13 = true := by decide +kernel
def a14 := (uw_ 648 13 0x60c01125d4aa565faed016e16a0b48d6d8812e92a90d6982aaa471014006b261f9740238b62dae5ea4b9d66470d9732f0dc7a513059b3406b04865c08d5c2c0b5255194e154409b5ff125c0483560132a846aa4c75d7aeae5cb2e429816dd5403541a9adc06a43515a52a7c2d005023230256c4d8871e0d41692a9e2a8aa75c76164971859d6685203162e908de62b26dcb89c14d935e22cb65c2e3a656949984c470008acdc08ec035fd14e5ada59154e2dd49b454a608b6a869ec8c2f94b81c16d1d624cb7c854ccf667333483accc0b1ac50a16b8265e93388b6c615a3b2ccbd4c5954db0d164c52e5ccb2bcba92de96eb8e4c1206c3b64b71698c8263b1d7d7c004a641b5f80dcbc254d35982c402854cb0956420122a7813894854e65c32dc8b25356ce384a5b6dfd1a74b68eca5f796caf965b0cb01a68d3195644e96bcb5800ee25712332dc2e51a04c307093cd62044028c69634a08fb1dda3f2d5336aa60212cac269b52561472731f2a5d7d471f36f4b5014ea960164b4d52a349635b7ec6912d2257b281c54bfc23984802a400e01fafe65a202b6c02c58808cc43822f559d244501690cd680628660ada1684b835ad2f9d6cc0862fe2c497544d05b7b3ce5a0ca33b5b2480a26fb967b218a56a9496738b967ebfd2fd301564f2cd37f827068e3469662d2d8280c30520158100d8705104799c72cb9652d549612c9549aa48a152c86c89c38a76a91287cb1cb305fb2d693fc95c4eb28a161d52013101b1d8951e4ca2e7049c68b2c69629c24e14a8e54697bcdfa4625c580e0906b0259e2ede588bce0190d108da343059332960d2c324991fa584e382254b040c2bd76341198bc60145463210ece51c30934ec816c0b5e8016808a04620fadb00524405459284a3adce22a146427e62971bb3e49592c05ef4afd64644795f2d8d6f048f6cd2ed97f003d59b4af4bb52bc25a38656fe04c3b48000b9e62a01290d56e4c0005011b8a36c026dbaddd9eabe395db154a3c4375c90031514b51291b5a6574c046c1cae4840cbe65d922564400d02c02d95120fe258ad1485c4743772c7c8b076a214b2d8a205ab580af4c0bc4855b8947ca2449095c37ea56ec3924210eca512b65b2948a56a4571a113608e45365abac91510043002946084842b210923990e4152f810688cacc2230123083cb2a277124889eb18664ae748ac45d6099251626b041a090e564a40000cad3582e47c5e62f7573401d004adcd7e845a21d4ad1bdd2b32212c6497eb4f229901c88cb0f587008d82441b9592cb960a45003bac24b132b15ab12586804d9585802c0020522d02d19622b3100400dc0d048d20e10d96344c05b490fc8284085ac804c870428220afd881a47d54397ac81e409034ac70824bad20c908980cb152292c0161a42c20990d1990003586059480cc01002002881c443581900c85a4762131040830425015100481443d).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s14_0 := (ui_ 33 0xf13745d7f758543495c0d3b371a22383c093d3ac7101dc3c64b46c5bfc145be00).map (ng_ 0 u0)
def s14_1 := (ui_ 39 0x3ea65b781f5f9ba5067a890e0b311a0d338f16777e1c807f00a768acb07597969ab3763c9d8499).map (ng_ 0 u1)
def s14_2 := (ui_ 4 0x2251120).map (ng_ 0 u2)
def s14_3 := (ui_ 47 0x2c430313546f7b934d4c6d196e2f368622830121757626705d3d3c2b1c79661a1d9d566a5b379c6c1b897a641e0e09).map (ng_ 0 u3)
def s14_4 := (ui_ 43 0x30584e491e28312f2e2d1d05504d033c393f1808221a411f0b3b3d0600426048209d4b5a15a65c99a16e6f).map (ng_ 0 u4)
def s14_5 := (ui_ 44 0x7bc3383c1c3e7c7973c237848d586d72bc7a883161857fbb5c71a2a3aa7764b7bf86a8407e302f2da0c0493a).map (ng_ 0 u5)
def s14_6 := (ui_ 27 0x507710455530c3f3b3d36122e4838672b302d10376928311c1a74).map (ng_ 0 u6)
def s14_7 := (ui_ 4 0x1040017).map (ng_ 0 u7)
def s14_8 := (ui_ 4 0xe050f03).map (ng_ 0 u8)
def s14_9 := (ui_ 7 0x90204100f0e0d).map (ng_ 0 u9)
def s14_10 := (ui_ 1 0x3).map (ng_ 0 u10)
def s14_11 := (ui_ 1 0x6).map (ng_ 0 u11)
def s14_12 := (ui_ 2 0xf0e).map (ng_ 0 u12)
def s14_13 := (ui_ 71 0x646263365f18381560350a491e5b501b194e1d3f401c3c4a2b2a461a5a4f2c32312008094c4d5544163b3e1421420b3437332d1f544523413a610c030f122e130d521104060705).map (ng_ 0 u13)
def v14 := (((((((((((((s14_0 ++ s14_1) ++ s14_2) ++ s14_3) ++ s14_4) ++ s14_5) ++ s14_6) ++ s14_7) ++ s14_8) ++ s14_9) ++ s14_10) ++ s14_11) ++ s14_12) ++ s14_13)
def t14 := 0x11f6909d5a09e99627d2eaa1e9a4ed6e10d496f60fa1aa16a129b290541cd4a0a11454b8908a8cc76145f02e3ed213ab21021b138b05a014930b2664e8e281a80a6a9e99608152a9e419139b534a5963cdc71c6007fcff1227e9c87968fde00e019a1129b0d4ea4fb6e2769554f93560a8c53dc9445a4082ae986d329e014f413d53cdec924f1616436172aff677a76a75905886a434e94c59ce412162787e08e714c4f36a694b29554721fb61001790430843b8fa07ba57623658ab050254fa0121b194b1968a40546a510060b9774e52b502c07504643acc0d010da8d9a7d8ae81d2811d8a9103cfe8bb883a71901e43428aa47670af32a1636a3669b62b1e6c724051006820e98091233157c874226b8861fa390bc2b8fad84005e410c2137a694b29cd1e7d0273602e98546f21948160190d7c1d0b62eb2a210fd1c856d84005e410c2134c3b1e026a34d296509e3ef21949cd37bf408cd89840768a804019b95127c02b400601ea8a2a45c05a83fa0849a624df1731a1b8146c4d26e8a9738e9b67fa8cc994ba9b93653410ad4bb9249279239a2cd7152dfb6e6aa78141a6d63cd5f1c666921c8ff42941a451a1b8089a649e42a22ea2a4cbf0ac274720b8266f7e8079b0f80562cc7d6c2002f2086109a52cac65e08866880321af84cf4cd362d32a212ed1c826d8400c942708c0f8fa7c02b1658cbc3a932d32444488448d04defd00b360f2800c1c1790430851e9a52ca6c403aa28a8060849a4966237263a68cf662a618baad3672ff4a8fe5ca494c12476f0a965868f34fc7199a4872026146e2450a34a594fb9f8043c3646424165fa5e8a495afc071a52cae9ae06881d02051212ec417e01f55a8e29c1303c0b8fad0552502a67e2314b2544c14b4866d0170b1028c91e89d13e600cb980704527b45417151542aa518941848f9984b91a1dc093a25cc7740896eda5152e210695c31a2044b2f3556870bae64d2bad2ce226e21b94b2ec2bb39ac156c452c217d5aac17a3f196aa81724c133bb3381e019d950aa053ea3f4b34671f48a81d9ac89a52cb104a4a714ea9e4c29d560aea468b352232764cea280181e47d1c143585bd2c4a495e9ab344ce80e7a52b40f55144655803f44e3c010f610d48697b31654b3129d29528c114eda50a4fa28c9d3c1791053a8d1d64d58facd4b78a4985932c8538b0534a59437c849b0424ca7125d2f486a417b0cf3da272384dd3c203495231a31f59a96f0307075750c15b734a5963cc7599a63920cbf44e3c010926261e3650d167710dca6d97d1f831b51fcd29654726f44b8fa38062c1772238868f5b08019286e5b40fa3d23b7a1ae82e9a46cb1560a40448ca58cb2d4c2059d3105c01c030ea8dc45480e8239079a12bb5d0c91527dc46a91e91a748f549e4ec20084cf3b947891dc438fa8e4de9a5772b043f1c0303b6c20064a1782e8f48ede803c6c9012cac1448ca596806c6530b5d36a5b43091691201d340743598b1190e2d6260762a9a4e9882e48500720c1d51c91ba8493113a4091aa3fa7f24a4f2761011f4151e9a52ca7c1e01552459c4240031232963298519bb0cb498108f6ee4ef3c7421408cd9b917be07875029b505cb685f47215c7d1c030de9a5772b042708db0800fea3d2ca07891948162c40344674a3658ac793010d3cc2025acc46869d3a0802124553cee4770759bcf0706403c7d47a7f40b123194c2694b2b292f2086109f0303c02aa48b3d800c5ca2f73250780a360e13c2a4d6858ca615827358097b22d19d0164163a9148b1a80c7322b108e21846f46d042f208610b251c47d34a594dcb0517ac84f8181e6400a8422cce1189e0c777830443d48d600d17b99283c360e05497d2ac18d28ce3822d1e2328b2915914a808b11d1c8271f4700c37a695dcac103c0b36a5963cc7599b30490d76318284c77a2463298407282742018d962a8020303c6116b1a9622c3686d093a45f740b81c436c5d45716c89c994c0a2c9c1b53e060781002b15d15514d164f101c511652406113c4429280d21889a400fde80834a59554943140a29a08c52cb093aac14b487cae152490873a312c4c083bd9c225449137730e1a52ce1670390c0430665c55b1a2364e29c905e238f843c0562c9700303b4c484163459d7ec45177325c46c862218689c521e1e065001794b2985578c1cd34aac57caad3121ea575e6c754461a44143f43d06187600e2003c394372211012886a2ca2c63c0f13821d21f0853d2cc623a8ed86687cb88d90c1c938a986210c43a403e442f42d2212652d0ad0a4704b88d91e0614b55dd37ec72c270067884a3816321f0e143a2b08d08507d0754146eff03836345309ad4b26e4b88d94726f4da85d7326950d90cb89c036257574af57dddf55a642c25da078166d54c701a942e9f2a883601c035815f41915d2f12b682e2b29ea843a335d25c46cc323905504c84d406a0b95cea127ac110f36205ac0af8ae86a95b4f52b23a2105cf1604701f10689b979cb09769a55d2644b2575569b573d0d8d8971e021926135a99c612e8d90bae663acfd81e01e069c06a50ba7ca15006b02be2ba1aa56d3d4ac8e8845f0c8e3ed4269eab9430d14b2ab4b8f01cc9a59233c4496e61518a3d932de4a886e13add820078c2967128e628b69141bf11058f48440b1ef14d181479baa090202cd18b792ca8f423d61eb17528205066834c6985933a817b275289458fb2c05d26a3949e6ace99a267413144b903c0307a408429fb890aa84479da46a20f20d3033a0c1c47d6f25963cc71801220bde0c519bb06214f006e2422855d267107a76cc541a40e3ca416ca4092091571ff407155405403401286f314610b31f0019571a1a8525b8ce1554ed40e1effce5464bfd4ed0a04302d97f626a0a5d4a08153a5bc8b0ec8677f22727ee9bafd480c380b0647d26d1e9401b462de4b2a0d31b8428a68153602f82c7e2010a0a883b18b1e601b07dca78030a20d5709275a1f989f8073fe7e2343ef4d0989f69fb7d67d27ce648f4a9918b7928341f85443176053c66610be0033427f5b824089813f3e52e1920603c8f462de5b2aa1461652a26164ca3d28a7f8955c20502080c07ecf8c580e021009f93e10b19caf7c01e30a59ee9ed9c4a393ea29a9031451f9bada54120221bb220d49ec9eba6cb622d18b7912a059f67ec7e42c4088056aa3540a086ca1c2c180407dca8518544c2c9947a03a39912018c13e2da6c1ea99b7a609b38543d11a31f514d3cf3cd4a57128bcdd9b31454120796663c911092316f2d9550a311e8ce7cc7c4f1c0f42cb6ef144acf0c4b4447f462de4a8aa130b2651e85eb74a10400d0aa55c614b389473145b48a3f044161d33c1420f78f69773a243cc8a0603bf3bd1371d53bb1d748256ac1ed18b792ca8f42bd61eb145542ee4834c6985933a817b27528c7d063b99629140138605007a4d47277cd59a2674033d220421712114f3b4964cc00eedcbcce8bd8fb2c063792cb1e63accd9924800dda9d9807942e2422855d2670a3b30ec531420e44f29d7990eb477ceacea4e9c91bc8b994641a852410d067026cbd28e18cc28ecc041d289878d941018462de4b2a3d3038496a514d0c05f0cc8171e660c000700ca09d18e69d09cf9ce9cd8999cc8f09cb8981027a72a39e64262284ece4c9c528c5bc8b92ca8f4a1a50e45906a38f131260204cc9c3813d13b37e78455c6807046164e9cb1009aa10ae10a220cab8b2316f25951e9434c1881410061441aae1ba5a191143be27ebc1309e939702764c1b463085c49f0e34ee8eda48b85c3ad0e14484356e8b0ec9c1a10d0b238137f1390c11cb8994b2f656992289d730198755f826e3a66fa6f63627a316f2d94b29515426164ca3d45a5f8955c0d128b54036f2c63773898a2cc32a142d1787444b6186f91140dd48c4b462de44a9763446a48c8056aa055426164ca3d41a634a287e058605001c896e69722d56cca526a6e23e92518b7970a5951ea4547200c24b5c05f1689cf241b7990db5886d68a4796d26ce26625a23600d7b5cc588ad6ca4c3633611312713de2e84ac9cb81c5260387e8c5bc8952bc688056ab654a0a9b61652a2a84c2c9947a8b5208272240b324318072403b5f11d1c7471ae9ad80325ad64d5d2c4cf95ae2540d5520842f80dd822d462d4c734d44d3d2a4384d093294978219141a30b02f02b5a0072842284169a25e1acc69669225e0815a315420fb796ca255282a49bb60d0a898593a8f516a0d31a8e40184c05f00707a72c01b470c1a28c8d0cc06828e11d2541a226c00e41f842400e8c5bc89524c68b54c49252396ca948c2a145b1d59f80b3200647ccf470446c0f8358426918aa139223e311d5bcb6512a9440ac82428a0356766724e3375e24695462de500c4532c4492712908462de44a90e345aa6249291cb851536c40b10181c308925266a00ce39999904b514256bc331271307147d18b7912a418d100a391808925224e30db2a2d5e2d16a98924a386882352464a15165e820060d596ae847d704c224728d4919b2c2165602d948e0993890ae9701a8c5bcb6512a941523ddb068544c2c993035845a5f4bc83192ac946dc08488968c2123e23a23664635a00c8003da120b359092b1f111690c5e0c0336592323578c74b46360e514a48a611c2d552d840354aa8452b5d8a3074aeb596d28437e6aaf4232422a64bc8277013982a741f85ad944f2da834a2a300f272094848d78d985844cc64f48459010464a640b6b2014b8019ab1bd2c90220841192152edb8b5985ad94baa292c070c69c0c8122e62e62a4230548180362662261e37261a624652163cc2c888ca42c1216b652831f418b04d84551d60804101808282761233e05b5c58a500f552d8616b650fca4d61839d05c8a203b6d6d200141ae6d8b0899829818948224490f2158080337a5fe022fd22452580e2fb4813765f262220dc888bdc3007552d85d1086b050512c2d0dc069498fa0c583488200003200a0882c36e36180d361744212228f31d638c00902c7e276141410f1a1f0085ea5e6281794928a03aa55422955e95d55a825b29b553003272094d99e8ad50882d12415424457035538885789779be9b12ed000c71013886815d8083008008034b0955022836a80b93904a01a1d412de4c9a36aeb2b98d2ac556a1921a1436013a839052e93e91dc16ab0cb8cc84ca2038b4129a71af1091390fd02bb18055408d50405c50696d5ce2a2595b2991708c34a03c0342ad65b88050525c5619b1ad1ab2115ca2c0720aae31034357cab84883522166eb195982534e34a462e0b48218424241da0520e102df0110695501d6e96d881184d180334233e8bb5c5b25ae12ab54b4c244516558674f033656a19033dd689c82468863d156b8ac59e16601001158aada2581795c0e1052cd2215866465c40aa811aa01e15a05760200694928b582b2054032a2595b281603ae160d84c880ed41b8b6d743f14800228956da4caa26ad1659398b08008034b094941264c06558aad882534ae9875100075ac91012c77f04696038b1461460d1261c97d17f202b2054b855408d502340aec1000d292545b2ac118ac00db09912c35429863ce87e2580e4457242131aa41ce4054000890d510b04afca808805b290e62c20292624ac556c4129a61c2268871abd0092c07081800aec4050f7f8614ae460cadd0e4c08bfa1a97d232925161894127b0b554b653fad8614c2554aa8442b5d84240fc41d6b306402a109ca9d6aa01b820a9353f27d4bd911792b5411532acc1604c0d05025fa82802f8414017ba0a00bd905005ea82802ac40a00aaf02802ab40a00aab02802aa40a04aa702812a940a008010500551814016a20a00b4d0500550814013e20a00b49050054f8140153a050054d81401532050054b8140152a0500549814015220500547814013da0a00a8d02812a2c0a04a890280aa1c0a04a8502802a0c0a00a81028029fc0a00a7d028029ec0a00a79028029dc0a00931050053a814014e605015e482802f14140124a0a00a7102802ed414012420a02a6f028029b40a00a6b028029a40a00a67028029940a00a63028029840a00a5f028029740a00a5b028029640a00a57028029540a00a5302
def w14 := ml_ 200 0xff7f77fffffff9ebe0000200000000002a00005014180823cf
def u14 := uo_ 80 0x4427206e86b3307ef169f121ea1ba1ac7095a31a88d151f0b886c0b2663ddc48e213903751846b2417d83711185c841f66243c3108dd0d724428c2f85bbbe37ec63bf108dd46155a3c9f93777c6e5a2437d1bafddd108dd46155a3c9fbb966eede1f1c3f822c1e470a2a3e1634e21bea788209884e40dd46183c53c3108dd46021ba8b6ab62a3f26eee507722d7eea8c0de210b777ca3bcc6ea303308aafb0a6ea303303483ca1ec447eefb55f3947c0c3c3109c88e213f3634c887818c483185981ba1ac018d3a548a83720c886b434842b48df3ae3bf38c2cc0d22ef7c0fb2081bb57effd710913320791002112bf58eb892cc0c62b1450e4472c21398c694cea2a8f12c5a8850d1e63904aade46d8d635af8d6cc22d4427108c4c60d64a488a8cc4435803886c02310d801221b06e8138c288da106939836861a47008348de10ab1b070066e06c08ddc427acff93a19230d837c0ac623c6c1be1b541b07006360609c41b683883606d986c1c418d838cdb06370559e218dc3cc30467f0700a1a2021c034523bc495479892a98f12b20a03ec66886b2b419a257035866895d0d619a21acaf06d806c1c21b621b07086d906c1c21bd41ac689bb11bc1cc1b436f87306d0d98aad6363b8f2bf430d6892cc20fbd68c0af5f0bf356abb9635810898db7c3740888088c6886e3ee3d038c0371f61e820dc7d87a06781e50dc18dc04e23c00ac6e0cf00111b833c0f386e0cf03cc1b833c0f206e0d0a4561c838a8850720e2c0e442c3
set_option maxRecDepth 100000 in
theorem c14 : cs_ 200 a14 v14 t14 w14 u14 = true := by decide +kernel
def a15 := (uw_ 749 13 0x77572a92897744a93ba2e299953516024d40be64970b780ba69e5292a94d3982b34d58f38e9ca8cb5031954269812a5b138f5586c5e03b2b0870134b1bf82d88d0051601b235984c74716b94e69451523ab949780c5a5609018912b772a2ab01620b5860b8df957e4f271930600dd349718aaf8ab6abd59cb08669037d9a3afd011851021d2d8d6be37c3b9cd198b6537266911499813972881358ca16755e2ebdc5f3451bdb8ad57602d9a22ae9c72c5f9a18de9ca134255c81a09a6d6e24002855713415c902149800641bc80ccbbee085fc4d006f04fb2f6b1b4be837799fccf86ed33d99e0dd667650626d04d991133a60b393c2dc52f55bcce5aeecaa68b96fe67045099b938997f336682adba66b33459e36f8d42ab62542da0a16b0255a9d7029637499983c9921332998803da13330997af2965edac99710b024c3736300391a04d105dbaad008c533996ccb265732a559cca49820f99944c9e64cb9b992af55a0c4762132c71b48c00651b21c8f0ab21b92d296904a502a4c91c3005b604cc8d562ab01b8b886645321557aab974eb18008859977203b70fb305c3c09699013c19687723b8b938a9acad23212206e001d98f82b8bcecbc726cc7a63a16d1b7989195d31c5ffcc6e634c9c00a9b2a632e0f2eb1546630e1c3b24c5c2b6d440b6393262d3150a6cc517cad202260dba627312988b92c6da5ee6d48db1a42aad98838ec6d730f9872ab261abd798613255566eb985b928ed0b4171b0da804330a01602bd98e7495b6b8d5642aaa554b925c90c4f248acf82d41697070098c52b1a5b536f486043c6ad4c2482c5c5256acea610b902379d28a4ac5c983b2e56e636939737b4ed4c0a5ed90f8038b955ff2d38be2e475904c196704325934c1483ec281b40189688b856664c11c8ce4571c333598c4b45c9ada5996010028330d820ca965932c5a7ab8722714c26073026ce97dc92c4c62e0007a602e4409db04660036797fcbf969eda85d4136c00ab3d24191fc034d9e5a00d98a872fd1b2cbf25f608f2814be8830bd468232ed73862a5f83624010b1200c01825f247059711f96e0b50596cbe155051922a154d748b5d97bcbd8d4448f274190175c36422eaa9d7ccbd697acbd173ac7e29fae81894c4997981842c32f2584af125e2bc3668304e5e00a8977811d6ea4609772cc8016e4360a33165daca863e90d194c625623b33ca34b0b05bad4979c08a225b21009e5172012f6491836300cac1c9b2b4628f8219b404cf721175c26ebc82312db16600b01b12ed096eb1601c02cc90c4632250d846c062868512c56a8b5c97617a571c5075a58050ee0cc455332f9c8276f5a1903c91c0775c09400862ba600132288fa35f226931084601b5ec4bac86e45f58897e5c3435e22785a0a26bad04a2d14edc42a2021d8c2d6b7259510d88a4411720001d628c065b78d7581ee3f5beac30892441272b8f8c58ca7583340405646d5bc000563e458232ad34046b0065d110d636cce6009db480eb0501116dcde0bc658193608504085879075644492594acc561041c00198ac24ae10586ac100000522002c0400cb51277104cbe4456009112180444258aac8c82e471228b3248b842558e90b8008bf658b989c82040521694b49a242258700a86b841e20d80a0816414200925199040d589809081c4092468178818009005102882443d).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s15_0 := (ui_ 44 0x87686b6743136d377a783879c63a5f60c1c3c57b497710625a8a2c662d736585bd5b8384475d4cbe5c414b09).map (ng_ 0 u0)
def s15_1 := (ui_ 54 0x42932fa46121479c8d0ea874003f4f7c161e9a2e2b120b404415768185a595336b3265200a5b705f97ac350d103667a71a9b46778f7e).map (ng_ 0 u1)
def s15_2 := (ui_ 8 0x1f100e090a191e1c).map (ng_ 0 u2)
def s15_3 := (ui_ 49 0x5191692249928a4c9a7a881f816a137e1c5437198c708f6d4a89655f9b87470e2130626893644053662f6f839d281b3d2c).map (ng_ 0 u3)
def s15_4 := (ui_ 59 0x38379458514e27529197920248115c5d5a5bad0712534b8fa9499a50159da52603214d2899a1329b3c3b3136354a053a42411f2019390f332f2e2d).map (ng_ 0 u4)
def s15_5 := (ui_ 56 0x587a8c8d792b7e387b118b787d7f0765af7c3e7285869b2f559731a96da776c3b4b7b1b53ca2362d373948b0b3493ab93bb6b874bbc2bc68).map (ng_ 0 u5)
def s15_6 := (ui_ 47 0x6b4658544f1f5550393803785d322f60615a6400672d71736a690504590657635b5c36726230292a07372b2e0c2831).map (ng_ 0 u6)
def s15_7 := (ui_ 3 0x50b09).map (ng_ 0 u7)
def s15_8 := (ui_ 2 0x20e).map (ng_ 0 u8)
def s15_9 := (ui_ 4 0x9071104).map (ng_ 0 u9)
def s15_10 := (ui_ 2 0x1603).map (ng_ 0 u10)
def s15_11 := (ui_ 2 0x4).map (ng_ 0 u11)
def s15_12 := (ui_ 6 0x6040e0d0f01).map (ng_ 0 u12)
def s15_13 := (ui_ 61 0x5f4a1b30003e65403c27133d1a4c23471c663f364503153b412435601959555d61425c5648584f214d372e5738280e101725530a524e3216441d312d49).map (ng_ 0 u13)
def s15_14 := (ui_ 54 0xa42340e121141220c0b082c3332294946383b003c192b132e141b10312f1628021524170d361a18353e4c011d443f454b4a4d4e374f).map (ng_ 0 u14)
def v15 := ((((((((((((((s15_0 ++ s15_1) ++ s15_2) ++ s15_3) ++ s15_4) ++ s15_5) ++ s15_6) ++ s15_7) ++ s15_8) ++ s15_9) ++ s15_10) ++ s15_11) ++ s15_12) ++ s15_13) ++ s15_14)
def t15 := 0x5a816aab7b2131b3e55ed611203a85cf2108d35164e9933515ad8282d0c2b151a81ba17e5f0030a0712928b5a6aed229699bb2862d1bae401851ac34fb246d3375574d54ba214b1b0538a4f9bd37237d51063e1c43ab42b5202206f5027362e66c9134008a43ed8901d4ec296ba5e4889b2e78bba12c1586b3c4ccaf2f01858031a262e6a098c584ae599cf1616bdb5c2027c26522f1615c90adc622a584b5edc73075c53452633ab64b830235240d07dccc4daa26c6c8004521f6c49c57c3887569bd442703e0e20a816196e1ae09b0dc5a6b7e00c87a0ea626600ee497d5a2bda340eb4e070930a105baa2a79160c05d49034133636401c38e65a4be1c42703e0e20a97500db7a63a71756962c6811a971403bdae04c20167a9ea760ab7633aa7a114720c537c3886a88300f5240d381f071057c86f70805b992320cb63403e2412dc9317b6b93958397b852af93456e5b75b55b35b16bd52a19c07f37a27be1c435441805a92069f071055659a080ee64e2ead2c1274812d9b8406c0077b5c0985d6b5e60646c15396d6ad5981980ad483ab156ad74f8700a9b8e621be1c435443f59313450004521f6c484601b5d2f26c33e7e33667eae5cba34340fb650fea88de999c003992f74ad8f8afc389ca3c376320db657a44d0eea8ac9140011487db12a452f1adf0e212c030deda7050c89001e208b51382b292389b3975c1354680186556e505c9576e64815d63408d44c5c52e64011f0849cc8140be26867545648a0008a43e99123d57ac1a31be1c420c37a03806614195417c8660986252610ad5726c0ab12b32548c5f0bdf0e21b1a9c02e76c31148fb21720b66f40b6ca70766102789a15d5159228002290fb62548be1c420c372f57896340784b0c66cc30889f4c0401dedd135c5e25ea54344c2ff5a541202c2d5fa108b9c11487db1229846f871096019544de9b91c420f8a5616921103652f6c31c034f811100bfd7157e95c8a1910371341faa2b2450004521f6c49c544c4f7c3887569bd37201c296ba5e4c09b0cfa12bf1842f767ed50ccb82afb57380284808b0938360c04e208b41789b545648a0008a43ed896329a50f12df0e2137a884e04ad843e0e1f8aa00f32017476b04153a4070caa0401dc92fbccbda345ab42f2316b46082181e058260c8822d89b545648a0008a43ed8937a839c3087c1c3e1c42fc40700e8ed608294f98caa2d08e2ead02271a8a6d67c996e291f0c1006756741fb040c2807d510fce07c1c2912320cb63789044c5edcbb395779798a4217bb3f6a8bed5c5f25ee486a051f61b80ef8710971255007136a8ac9140011487db12b977892959b050cfa685e469474897b7895cb325ea5e65e25ded1290037c20c0ccde9b93ddccbf0d6ab156b525ae9c0f8539757f254546e2db2ec53804d1aca976955af86f444401780d4aa79b053939d45c9162d710ae504090d0cf538a59652ba46443a4ad68c4a66d6241b2e02e38144050e01f816c9a70ded01d30c015ce00ec6dc90cbcca8281579f2d8135a55a6e77b05cea242e1a0e48b5642886c8968b6c04b8b1c402c2309f572971a4970ba193922d4eb60a41a5925609c5ca7143b68c4b88407c0b384b6e75120265c336b12b94c868042552d3476b1b8b0201d8db92196a0a02324a45fdb0587245ae75442b45d6027b238a9cb01671b05cea2402cb80f8b967a9547b39388407140712e8e006ae91a0102d4e2b212e251570ae4dc5deab04fa01a61df300573863a2a674045ca5c6925c2e8bf3a80e6fb051dcd0516e4ef558090b80d8b967a954e4e2100c501c4bab85714b8a4d040b538a5a68eadd5158c58f58d2d76e95b24fb7780ed51321577eaf9bcad42d3bd6b4c616a871aec146f3922d52c92b0262e538a1db419b589c4b9d57299028ad4d024046217b28d40b00f0296d684e1b1b72432bd5a82828e919252dc17f581d82d1723856af651a9a79d572851829a048083922d4ec92d5be28ace6e4b400b00c2ec11388949c3922d4cf60b9d4102e55abd946a383b2b7cce4d0516e4b400719d2ca554a24f6c59269695ba4e37e541a8e8716d8b7b8a044d2584616c96b950b956af651a89d4e37e400f34e48b5cea7676eed9dab6242642ad255f3794089b561d6141c0bb04232594a38b093900760c4a5f0222d558157f57d56959b9774a2157b1102986c1502a395fa7833249217a90119d7a8916eed5106161f095de440d05d12ac952313450004521f6c48161c42894936415af22ea8a00eaa5d05c3608b9b8b4d7b59ab826a8d2bbaba80321e83aeeb9968ae2dc99ba804c0129eacf0a0fb624bb60a08ceb77492af6d7156f09502db838b760a118233ad5102d648a2268011487db12a4512a901903522f50ae962ee9e10292711d1973708c832d8d01fa15b4d89e56b61d83201d12115a5056b397d655632e2b082530c4b0ee116c32d59232a1055b0505c119d4b00caa3775487873263c6b6ac81ea36ae9e900ec4c6910b57c635044d14ec14130467531eaa20c2c016a36aea9206b99562524939b8554988918cb9f878bbbc85fb8640700eaeba156cd8ab259aaaeaaab83504acd5355154f54d2ec32a954c31ac2acc4328d065dda96a92a8ee8545360d0aa1966aa0dc1a822b34fca8cb8264da9206b0504675732ac4a4927370cb8d6d593c5dde42fd42b4f54ec61d4e54dd025659b120e85350076263489153aa66bdab1cb14b0cb04a698625845969952c92c72c52c32c10a5fa8e4e29260f9f54828d5b2ef9bc20da25592c76268a0008a43ed8903cb001cc961af748d8ad84ba6257ea5e22e22aa5a36510a4c208eac6d2b2b05d888367177ca35bc205be1bc16018b2451134008a43ed8932247aaf58358aa9144abf4fad2911e7840a14320710a2039b304aa14d900d5da1901621975c135468ae5ccb8b72500adc9823e021733c326a4e24a32abda1438a290fb624aa94945a48510bda49464d7c862b5652c0a95566842b15c92cb2451134008a43ed895faab50eef18ab6540a41b056428873a913036b9448686526c0a190b90160080e19540a654800f02ad2e4f32a0abcf96c088d55a5e514a0dc9e004ceac7588afd40a044e471609f692a91828889352ba49088eec151c806575484864e2ef924646a78642f64d6ab1a933340f9a20c7c213bf2f0a340b0a390a48517f2544908a6e01bdb62555892a8f954952fd1cd8281e8c403592c54c88514756476ed51bc39d48980b5ca247fac942a850b94177aa71a97f560696b4aa711151b243c3056437e4d89a94da6b6a480f54418f84988918030a3903894945afe490a8c8a6dedac5891a4d0f18f55d3d37e536ccde430d7ea46d7d4c6a8b842d4554a5c2a35f1a2aa26545114e0c67523a2406319e17e9c551a0b9c9a1ebbb5479009a25633134008a43ed8900e64bdd23606d7045c4546ca21498411d58da1a442f9e1468267240f89a004521f6c4b1944a0caa2bf50eef2ac8528580b8822d2926c7e2a84a800c2c9494d1f68d2894257b72ea708aa83a82a819655116c280c8822d2926c322fd4435820a53ee20066141a53f8c1a808c5b2ead14eae4cff1b5fa814089c6a29b081b8a47c60c8031618726ee9716f1861494d27e9f68d09caf6cfb0dbba27b997e1872b17d2a5c5254a828c35eed514994894794683c801516ddaa24a1ca14657ea0512c1f44ac758cc4d002290fb62407aa2587c21c428474f748d88c832d8d00d7045c45508a21e61b4c312bd3bb551549f29ee13134008a43ed8962a8957ea8d43bbc40a21b054439d489972981090d014432474b84f413360065341667a939480caa05329e6dd33c4b4b92a97e97b07ec173a890b8b94c814344ef1132054435802c32a8003bab3b4b401f71796e4951581a84eb3e59d2d80617a3b4a42623ac54a2941a0b7278174442215a532e4a79055fa5ec19b05cea242e2e50a31140a04d0271a91c9ce0c3715604449ad39414500bd772dd14ea4e660249505e109c128d0acf001ddd7c338ce64c3838cc5562a5cc35eed514a94994894794683c801516ddaa24a1ca14717ea8d43bbcab28142760b9d572a8318109028649c24321348e8754221c49ecdf2b19ba0daf35ecd8941a0f9b00b7a05901cc2832bd50d2a0502a427f27d1830069edb421b36d749b2dd335cd09aab92ed84cd317d6d098bd10cf3506bd9b1a9c682675d522b44452fd51a877780db05124d11a0c090c93d42b6899e03de6a0d7b2b94288456a99102816195eaa80074f600ee4939a85d94eea6119dc27917f5812a2d86d030d218340bcaeaee599a2625f41d72b099962fa26b3244c66393b886bd1233b8da4c5581a46c030932f679a8358289026ae50a58dd0342eaee525b44494af5825d10e271a89bc186e291127527330124a7a61a60938890dcd0bb2fd7265e839715a05e41665db70e825c8889378a11d412005639d57ea05dbbb676a855a4abe6c6813409b52dd9f4030a32d49ad2cc46561444d21b21c28e3e1357a915da299d2c41c0f944de9d9372d3a8987a4581f2145abc1043b191a445905dc01a06004ac07d23fc3c32d657b2e849a0275c9944052b2b4e3528b590a08762d7536ea5d43ad4749076cd4c25daaf6b09016b21410ec48897743d91ac851280655b46b5d562e7536861789c9792f0624a8154a7d8025091e91d0a786788ec0197510b45254a53a52929a519289f04354e6509e2967402dc9005f93e52a7e5305c6cad93a49a93649680f0400d75788f24c91e886c971071693bd2d61a3da85cf2108d3515449bd3721783605806ab752ea1ce3ad52387fd032c2ae281a1ec2bdee5615c278073ea0b8570f408378eea173c84234d4597aa24de9b905afc562ad4aa9b0930a00888b676de96f64100cd28588f08066497b4ce915a28aca9d8e7d92ad32b468696d77249a48ae08b03c231be24c3d37a6e458202614222db94c601d56ea5d43ad478806af4b492958478bb6c0721ea6301142e7908469a8aa2408a61163535d6691cfba16478b9a46888401e2415811f9218dcbd1613222d9d2deb7b906dc8ce304100397128937a6e61e8105f2a68d50b9e4211a6a2c9db12a0416ab156a01e91cfbb26782c47914201992165c12f69991625a620b55abb91613222db91cabc00e1e8105b18d42e7908469a8a6f4dc8f9d6489487100786674cad16612d48525f19580379a02604e1e8105717e2480e59401880e88424d56e71d6a3340b041337a554e84e2b0738eb53da95d5852e95e90f2310e02e1e8104f15e248e5160c110d7820042bd01d56ea1cdbad47890590641600d0fa9699da63646408f47f47d695b2281411434bd1613222d9d2deb7b90403892203fb5344f182081cabc87a0411d42e7908469a8b27540a8937a6e416c7b2b58f2082ee47840333a6762cf10ab48d007cc019897cca1e810433ab0e44b892a0554aa55126f4dcc4151a1c8ab2e43073548c4d940000b8ee21e266a028051d4974404b63f31cd1c51bd1b48cc449224f00e019d1085043fb8948f31c73ee81cc0d1ce3a963b235b2920cfaa57608d912a24ec96501524011276cfba07111a46cc8874467140828d0c44d0045539b285230f4090e4385ac1b9d50fd42e7908469a8b125449bd372034276e378f601e7d65acb1472d22df740a95cc0d927a212bc02c404c280cd18b11410c421ab72ec4071e1674651001300d299c75aed46ac63461401bcd024b852da04d2ca00e962f83c5d45b0d58b2ce45716d5ad4b2132c4ae7636c8aa2820d0f4090e4b594686226c530022a9cd942915126f4dc84e54d1a7542f50b9e4211a6a2c49502764728b060a552f0404c2802222db902d4ac5144f16938d200f003d23a1524a7842c915608a2e94a2534ad4a249e21a2224d24b4352b9818a3658843478513512d0000dd6b8575340ce111bc8d5892289432b11cde654d01d29051117548a892a68d3aaa04089034c2228b1b48e85fe44324965d20291da04031e1675822891442c4048680220f892091fa811050fdaf61e9423d2350068887687247686e108dc71d0d5af4228d0c44d0043d024390e01e0ba85cf2108d3514032ca86647244a02be094bae478662ec3d0201609c49513104ec8b06088098500401588b0c4046dc9630067154b5113cc4691384885ecfba07108846e00ed6c2d42b4292350f071d584e84a3928463820d0e40701b1073a8b9c926acb95388b119831248e5195c36d403d6b5851893c9700b9d61081ec495121cb6172849b541f41d41b4195b194305d6b60a8a43d37a6e50f1bf34826a745aadd6bb6a56ca6d826d4ba8738e6d1d304441c8bc5840e40cda506bac40b81e2be00e468316400f03499629535614f21205a04a03ad0ea980a2b20ed9472b200357b00d584af95cea0520340121155dd415f3ff3fd2071596a9162da8937a6e4fb2a68d50b9e4211a6a2c9db131254c9e50fdfd9e87767019e904074420360981e019f157aab6b0ea5d439b5fc8ae929a7516959ee2b8767942fd21d1080b816a2624a85cf2108d3516c49bd37254d1b2754cbd27007bf70079f742bf51096a1461b14da9c46009c95d32a908748922050b9e4211a6a29bd373ac00d56ea5d439b4aebb1a75f99168b1e5d2285cf2108d3514de9b905afc563264612574cad1a1a8ac77c8a45544ad5242c56da56d9f6b08c07cabd2a6ce26c536a7192ad874cab168b30c0fc488da04d1bd372fbd34d5bac7dacfba14e89183000d66a71fc6a1f43eb1344e7d248331e087418177ce26445b3a56561508748922008c3fcd26fa85cf2108d351544815022059230003be559900d64aad436ce39b4788cd7c660091f09ef9ee95855c60d0284cf6cc5449233e8f950b9e4211a6a282d43242e742ad74ca25361661572b340981118b9bd1c288403911ec8344902c4005408a10e8a173c84234d4593aa64177a4e1449bd3726995346a1f04e90d0af021243a460563073b8c7ae6025183104e6b349233e8f900d64aad436cda3c581f8302b0d89ea9e9ac8bd11643242e42a566993033109840170f4081398e6f4aaa585142c76271ce39b49b803742c52a6ac29e4aa8101b105608fd3dbaa6c8d6179e3d2af5e68037214b56988b708c18d2b104debcb19129626a0c0d9bd3725d95142e7908469a8b27624a99512d94728b060af0407405c0b00f42909461c823150309c20f00eab5e4906b52a4350f1c7cc04580b1b28c104ce912440a173c84234d4537a6e47ceb00355ba9750e6dec3c569dd42b9422ac29e4e1e5d202d412562ad64c8c0a8a4ab334c8c892d94582037a6e4af2a285cf2108d35164ea9951205408807a14849e1b208c540c2718c41e6000e834e65081712440056ca9563e4033623d7368f11da82c8cc60c089e5d22b193230c6495666991270d8041240e78255ba56c8a4336a053bf2030d5126f4dc93e54d1a75624c3d552a94149d951a18522398803316adc5deb4013a011ef02e09a9571a05c8d6405e78407d239f7428067eceeca8f0bb93b701976a8f2f83fe76604af016a7546bb114f0e97c0616adc54e921b6b95cfa3a5f07fc53c08590ebd245d6803ae31d5d59d49d38fe8bba53a31fd3a10416aa3431134010f544e501791a0db206449532f4fa28d0c14d1dd8fa8c16b22642c4d002915126e4a9a361ed8d50241c3020203a3a5cf9cab914c122409ed1fb1eb016a54fc9ce9c6c7901f2e8dd00cc1e83ee7363ea687a4e64c4781e7053aa3ca303971f71f5068baa05449b902240cc0441f339539305ff8302b1c8b449f11d338f38d156baa863ea305aa9d51a1889a0087aa25b2866414395c599003806e24f829ed0ae1d9070a7063de3a40d300339f4f682a8d0c1013813e02c490fc40a343113401154e6ca148a8937a6e46b2a68d6fe3aaa6540930e88428445b0a1784e534385e8777e81183ea56328c00f02f3ee85fe4613d601f2e8dd00d88df47a4f030240ee8f19291e5e37b1e7241e012949e5479481e305cc0c51b2c46f23c21aaddd9c3be1475491806db9f730315880198158e2466a51ba9dd47522a55ba9c0b7337136f00e2400f40d718db1c4ed92876441b686894b0371233528df5bac6d3b63b21194981d70c9fe65dd12754ac300a8baa173c84234d89512304e59b58a4a68046603460221b4b42fe1b38c0f05624344b651d31c892a6544b6500e328c1b198831742c61c82a0e7be841468622680224a99513306c2d0a744a8c8233e873c306235f1303c99116c2c413a1cd1410912440a3431134011743b3aaa24ec815022c001c919f710886ba00ce589d9adb40d71b026fcd6472471cd5ca4ecb6501c608438ac622060d548c0c48386c067d6a612622b89af220e09a88628d0c44d002910aceaa85cf3164e8d7d8930f54480d37b146585158469e16010918070ad961ce7d76070136e3306db7852ad35ec702038064f451cdf4df97c8007057c696692223471bd57168a1112540a89686682b6575ae2cfc505e8a4231b8b3d3796760801c3d8a2048721c37a2c6caec51a1889a00f213f1bb02ea2620ba00b67203c5eaf013ae2e4ad26e5e088a50df036e490f6288121c870de8b1b2bb1448272c2467d51a1889a00f213f1bb14545539b285231254080d882cdc01ba00766a02d784dc07b92bcb75ad250c6e5114dbbe0c1b8b6dbc33333132f7b2416c65aaebe8ae2cac5043e1ec51024390e1bd163657628d0c44d007909f80b503105d00180f5a4daa22f82e0ca5743924901b313d32705513105d06c44d5e00224ec6bc4e55c5b4b251ad3231108285cf2108930f54080d8827273a8b93560122d538d6d0206190a380158f8409f458d9407ce39b49b8037231d56988b18b84f931b5853ca91729c736c4137b594c4cf5ac29e4500587a7245a8121c872d85ca124d46a433289bd3727172ae4dc8b9a724d5106162c869c6c536a714eac6c6b4e0b5d6c3576acd49b41401001d5570665cc2c659772c933773b0c5ca72ae51c9b92722d51b22716c208ea1bd37254061a731554d36a9b5ae941084c3626b6a49a926262600280c838f4589a5100798e6a2b59c6b608a3112e0d1aa09a130f12f30d12d35
def w15 := ml_ 200 0x10400080200400010000000010000000000000000000201b
def u15 := uo_ 12 0xf0c601acaf6134306f873c307a3039155853c26e8510cdd0db55a35df91b8890f8deb22d1c8c886e41afa2721e188421acde15cbe02390377181980d67e7079be445572af5fbbde68d77e4b88e190dd8d77e4b8997962139c8c0691fbb79452e51f0a5bc45e7c43
set_option maxRecDepth 100000 in
theorem c15 : cs_ 200 a15 v15 t15 w15 u15 = true := by decide +kernel
def a16 := (uw_ 616 13 0x26736bd97ab6a65b302d966bd0583ceb40880950492ebd970bdd65baeadb685351ca84c17144880472b62758d1b2f9925dc8edb856bb16c2df3ab00e1178294516212003c83009b2d894396ee0040414ea967804c5b31879b6b3a95fb94b96513a85a92e6968f3a760a803674c76b23b2b5982470f1ca1785b7ec8056ace9563acba2632e80164e3c5a5112a74845d28c15449a213e1c99321c80e46722ce8c1693a205b0e48722390233ce84d913a025c4e7d9ec60b666952e73c5db9ce82d5c88e3460782ae73854a56a38fc71ead32f1acb083438e5d3925160cb9d6d92d2563046f5694e6e73404b568ce649265c31c6ce60d6251f09496f55a0db66c836c5b2a43b5e68075634cb02f5903cddb3979cb4e56728743567ab3a7273929c8ce40dcd38f0088e3159ab761c5b01271d38d5664e32716e4f726b87597938a5ce113cc4838a9c48e247104b53a64e2070f3879c34e1670838609ab12a70738267599382be08f68b4e067005339bfcdfa6fab3820432d578d37c3b9ac88082b129bdaf01596b9f3102cf66f407b9bccde0b2e16d5dc15b9996553271b095c67377686cdd8d3f3759ba4dcd5940155a081419a04cb36bb1189933729b8cdc26df36e71f2b2598136d5bc30518ba6262384db0aa07669b58078eeae556634da9c6136903202bc70a38463eb9059504280219245c87368230311dc90e499b3b33e6cd3653b7394407e43803c0e0d6b4614585acf986602305b813404c1405b8cd91c6e7742f890c883841e5af2c0965401724490acc553639b116ec88045b21c8059b6043a5cc96aca204296650555a824316673908eda4cc22300b42665262229bb1590c9f00d924082b36124c8e088124562679040250d8c21faf788b20190211301612ac76c097d08ccc1624305b8a800b105711049893606f0affdc9853f9af98acb7535e37017b8d50b2070b1548034e1b9aeb9518705f99ae2c4405c60a6244d6d79240623ead6c002ac658a329e6b43816629dc0edeba65a8394d8e935965300956604b4595cd61c9444c72590816e4b8e691ac3c8b041b2922c1483ebad59a0121998c8a21f4d5c8265d85ba36cc86ce2c24291688e645321e2b148c652f289af5962f3563b92ded63616c58611900c73555c280adca0b903162df495b354647331c94ab485ae9231742b58236b93961c45122fad0d75c76c9a9914080247123a92495885129a92c5403043028badb0844b1024c05ac85446559191349b0423000169d80c41972901716a2012206ace8a86e115a2101c83a40369f105880402202f11208187710032dac84209102010448080032058150884b312071050004b01212ac7965246a66411b169648d229002998644b584118885a051209105d992400004901487a40a).map (fun j => let c := j >>> 8; ((ng_ 0 (ng_ [] PA c) (j &&& 255)) <<< 3) ||| (if c < 4 then 0 else if c < 11 then 2 else if c < 20 then 3 else 4))
def s16_0 := (ui_ 25 0x366a376e59855d7b5f10b5386f725a6867814e4dbd60be6277).map (ng_ 0 u0)
def s16_1 := (ui_ 40 0x7e23227a9d25a3a58050965b07a90297b35f908fa46d298e7c722627106183829c9443770d65669a).map (ng_ 0 u1)
def s16_2 := (ui_ 2 0x1e1f).map (ng_ 0 u2)
def s16_3 := (ui_ 48 0x7d1b3b6e016f89494b835c48541c4279723d7a75194a396a383534323160406255649d8a921e5266657e6129958c0e21).map (ng_ 0 u3)
def s16_4 := (ui_ 74 0x462f458e061a92163f4f5d5e158f264808096b605c4d2822006a1c49656953ab5a0405342d294a4e359a913b12a3a4a0411e43421f8d942101023c4bad9b333a20113937a1323831190f).map (ng_ 0 u4)
def s16_5 := (ui_ 69 0x90587b9f70676b637e81739357549b8d7c6a86607a8c726c978e44855356344095466484796675712d92555298c02f36a9a7bc484e38218bc64ab9af2b3739c7a6a574a2b6).map (ng_ 0 u5)
def s16_6 := (ui_ 47 0x3d05246d06546904452646494f355034253b423e410829706b5d6400144e566e012b624d59150337362d783031282e).map (ng_ 0 u6)
def s16_7 := (ui_ 2 0x41b).map (ng_ 0 u7)
def s16_8 := (ui_ 2 0xe05).map (ng_ 0 u8)
def s16_9 := (ui_ 1 0xc).map (ng_ 0 u9)
def s16_10 := (ui_ 2 0x705).map (ng_ 0 u11)
def s16_11 := (ui_ 5 0xf00010706).map (ng_ 0 u12)
def s16_12 := (ui_ 49 0x494b1c31672336392762342935302f442e32035e381d565f4328600242191e515737664a1a0026180148172d255222534d).map (ng_ 0 u13)
def s16_13 := (ui_ 49 0x3d0f48491e473a462043421f3904414021031c0607232a05092d132f2600191635140102312530242715171b0d361a182e).map (ng_ 0 u14)
def s16_14 := (ui_ 12 0x801020300070405060a090b).map (ng_ 0 u15)
def v16 := ((((((((((((((s16_0 ++ s16_1) ++ s16_2) ++ s16_3) ++ s16_4) ++ s16_5) ++ s16_6) ++ s16_7) ++ s16_8) ++ s16_9) ++ s16_10) ++ s16_11) ++ s16_12) ++ s16_13) ++ s16_14)
def t16 := 0x160197f33c100b16c0399a08058768440c0b07c0f996080785643cc90402c530fe6382016179230302c2f10d198201e13a010303c679820c0b5e2080b11c6798a0807b762383e598af9e438163188730c101b0bcf80c1b0ac100c1b01cd00c1b01c2746a080f90e0d91e1023b5208271cc4f46e08118de21cc10407c6b10e5f8203e179010611907584184e0d8f50611b3d040f989040f985041789ebfcbd040ad7b47206158472ec0c2706e5c8184619a3b0308d768207d308206ce28206c4fb5a0c1712eda8304c47b620c0f10e948303c3f47a06098068fc0c130dd2081826a18fd0609a7f86418267241026998e0181e97d790605d6d0403981040198d0571403048f81f364074c32dd6847ea71128ba360598d3035b6bc8e0e4e199aa3f52091f91e9b94a6d69c54c27551d91ca5a8c2989ac32cc8dd2c56a51aa578b8ba63e9c3732569198e3a558e2a549600e01a2f7166cda551298653ad0ca52715ca3403cea08fb43d0342c5f03d34ca50a22d474bc97f2cf4768031aaf525b846baa451e080588e5120a1babfd8c20393251aac9ff007c4462fe32980367428f4164c17a1683816cf428e35100905b16a4b65280078394503a5babf9aea0193250a4f9f29b16f2955fea456cb01736e71447da0e7ba06039b167a1471a88048de54e8b57fa3a5ba8ae4b6528007839450915b2af51630164eb08bc9be326d58940068c52c803aa6cebd15a067f8066c59e851c6a20123794aa2d5fe8e96ea4b522b6514e5280078fe6bacbdcdb994d9f67f89e884bc88f5b4703e4373328c550ac984a0432a13b297eaf808c1b04260e0a49b320b81f93403cd35d64c9f8e610814139f67b89621d6daf209890333328c47011b29542f85920f82e084c2493836640ba636140377a0393006a03dc30c97495140ba9179f2c93093bcf310c3b0accca311c036ca550be2b6ac905c0f04261249c1b32058074c726981522884bcba1f6d9592291e892ef4c868c1091a2813330d2158759de08adad84003c0a1600328041178c81764585922644a9846d21cec0e54d31293b21470e777a8b4b80732e5d94c906912816908c38ce703c2fada01821309243707d64aa17c01638653095189994425e4debe91423d7c95c4c9204340842191a50aeb4c516b30a20280e4eba40961d8b821a60719be198575b41b592a840b7c00f094088c5b080078f65206070ca91af2884bc98f1fd1f4854e07847b47922b4774751d912542191a87d5d698c810a301ee8071cc70e4375686da2535e23e9e399431b6d8400f6696df14c4f0111c51bc8ac6824a8dac0a40d335c0f5426641f30213d6d6c20024e1e291af2884bc862a958242f0949149297c5bed7d1a421aea01a8512227225375232264896010b3794463f67cb646359819e698460dd6d6c20002d50d61797c51886090f04425e4cca51bed7d1a48da62148435d514894aa90940860493878a44715e4037c27044a87447c89c8944644c4326010b3dd44642e436b23975d196679bd05eb683e18243c1b080007543585e5f14425e4cca51bed7d1a48da63086ba92955212812bca21040a0019c330b794e6598e606b6b61001272e18d2344d144208141eca1321f0f0708950e90da5ac6765d4327bb6450b8e9866382e07d6d6c2004426fcdb500704d943f75a814b75228e108140c2a3280b00c11a556898442d9a5b18c4240d56ad758c28be4e61b6548a624c2d71302a4510d0101ab6bd9480266e50a883868019b910520917d9445d20f20d125059246c0ada5039059197f4b4e5b1ca4536a616b89c93d903d10c5b21321120f20d6058b20b248c82c824da5038c9775b40b442d84008040a6ca91470840a0b44c0a91a0203242a880515d15514d14513cda70285921289a896b2284b72cc07b8b3656080224a23a6eab535a5d522861b0855100109b4e22432a7bcd35c91145b621a98d8daea195eac410066827de89df282bcb387e00d109797443d65936e2026aa3c61da1c966c37435122acaf02e5885116a3a59ee3525a91440d9448b25e2b7522200de6c3375256cb010c3142f1211c25cab27ca716b845e4b3d0a38d4402478a3a5babb51cb945e86c5bca9d25a915b2af5162901da9a4612a489803cab480930b50ad0a448544be3340a55984e3fe84a624d94e518b5c22f259e851c6a20123c51d2dd5da8e5ca2f425a915b2ac554329611826c211210bd83e0a41d04918d114601ac19ab716b68626c9f4425e5d01b9ed047114906cfc9425c082f060c814e45b12474203fa06ca2d6d77a9882e9e00da5a444ee644d711a421aea4c05d18c250201f05403d20ee870d31d801872a046cccb0b0c6099e48da629c0a54d28693b08104b8067b5236a045454acaed6088e103d6146d31b8499d63b544a700e479164747f410722881c8d310a0b092bb1a4006894e1034e6488508fb59a48162a1d2287c8126c54d2aade0d4036575a91450851fc7720c14b8500a10722c070808ea029d04b6e2cd901a6b448ea60195eba53f21bb4b6ba82f004059994e245d9264880e1ca83ff11501eff5595fd803b0a7dc7d4e658bd08d9d0c957f27ee7ea7e62e2123d99922e57b7166cab925a3a3f1310f39f7887ab2bed271f5aa69fb4953aa21a7d2423e71a1cc8c8d69f9080489155cb4d723e516dc9b4c6c2b9d7c635245d926489f73993ea01ea0019a540a7c4f84f7d4c3e67ba08a005ed9ec938e6454f5d594f99ea8228772a43cdc3e20835dc59b291420e4572374a62e41433a212f225b81b8059a13d23d622633a6d4f4c0198dadad95c6921b0aa14a3c17811b7d91b5f468786311cd099d3de2263da3d63d2b8b3655aa8507a0c70e911006ac556a8d782a92026c2d65e88e9604f2a48ce0878f183a9e11db3814c278bef3c4879a40aa94f39c486511c148d970a794f2d3870278c784505b15c3f70371109793be0acc0d6daf238522486c29039a06ccca3154309528bc0237dafa0b8d00b91a3ca43c91dd531aca1478e01c6a806a75e29e19bac8978277ea21d3171de9b379776381d10414e10d75332940730954cd6d48181522c03b6903214ec9d875cee47544354476e3a62e3b51b13c4b11eb6921280e4cab61302a46bc9b1aeb71a635d428038d500ce13b5bace9322588e656b6b6136371aea73d904c0a9144bec3a2c7ba94dd89842c5047adad84e79d9980ec464640baf131d69d59d4870877b5d3a7159648e941c3b0fdd18e6ab6a40c0a911c3a136537aa039f18548b5c40b00ef88d00773a20e60512649b0ece5b1c985ae272491678bc2e47de61c71c510539b3993971c3130cdb2985ae2a54e08dfab6b6d31ae54e4c4240d5c8abab6971e2419b6548a624c2d71302a46806f55b5b09b1c68dd8dc8b8e2c41c4153c1a17dbdae253870e361585e884bcba2e2cd92ea0400d38dd1b09b07056915a6806a3666e3536391aed311613a89ad29154292007120074c5ae8d16b26dc6c2e2d54e8e14e0ca05c0ab2b7f0318e26d440cdf58c5bd8f84601b930ee2dc538653e82d8f2de40a5bb93cb753731b1b89b78d988193a8cdc4adb4641b05c1f10621c3b865b58168291929e4d91d6389b3103369275c2a501b6a2315b392296d2434d4e224809b2860b630404cb48203cb28202cb08201cae8200cac82d13a04f2c0d87a504334da2d59ec6d5ea985082c4aaa301b1400f586fadcdc022f4639a7d230d5dab20966001b610b1afbf8d74d6d8454e8181a17b3d4c201dcd17b34ab3a245aaf51628c05c518045f8c3f8b7a274604b534a3d65a78a22d656e7f8d5cd548f448562d57a8b14602628fc68181a994d38d2896a513e20780640984615831dbfa675f06a633e8b2685515001613b410268916abd458a300f140c05ce813ea7c750e9d29b7f6aadd536249203806897d0ce62499335134f1a1a691e8908c5aaf5162301724a4d699ea456926ac6a461c8c02c50534d8b40c153ca50404f83d86bd1c0432cda1a1a59a491e8907c5aaf51628c01c50d1c2e4949ad33d48ad24d58d492ce813a37241908684c0d68a9a7d27281d8927f448362d57a8b14600628187e340c0d4ca69c6947c580b2914a2f74ed4532a346981a146163ba64cf9a1be0d04cfc8b4482e2d57a8b11833d4c3a04e8dc98d2546a8c0d40201dcdb7a2f7e91952e9dd67aa03844fec4d676ea3392000c072003d027c74481e2d57a8b118201bb303528b377c214b3d4b24a4ceaeaf41a066c65c664640b68b0468204d027c7448b55ea2c460806ecc2967a964948b93ca50606ea1d3a536eaf41a066ccd464466465c65403b33006897d0ce62499318b33133565e31e5fa04f8e8901c5aaf516230403765a0644794a0809f6470c6a59a065a6562c537448062d57a8b118429d02794a0b2932715d32518f18d33501262de88925b40c0d3d276528e894821c13c3000b8b15427a4207816524eadcdc021797300e2b65001a3d1618927270cf98128afcc553c511b733d48ea83b84fdc0646a9b3859087e8911c30904017162a83f4840700ceae0109ededcd0468187a794c8b40809d302e0b08f4f144706b1f31d2106f44a4110c0171431a0408a034ab0119a243f0c241005c58aa0bd2104460a2b25d0303439044f2ee298c3d3e27451090158c6c8c6128100b02a57c4417fc91245895598b0d0a3192c0b78c3a96899da00f1858b8c18c2970682f62f262ac1201a25c272054c5d2ee6262fe8a024ada38c445f4c3c60581586985850a021b02daf00a94521f40a215642502231d121986120802e2c5502e90c3d3b3145080881b4c4f2991c0b4306081a007f225500d848c0c1cb8032c145861a143022fea5a5f45ede02f244a5dc2a5a2215623187a7a4f8ac18ee99bfacc64858886701b6a545ec4592888559094090f4ecc514240da62794f8b2d65229581aa2a2560298ab8881818ee9905e486f4484e1848200b8a51592e8181a1c3a37241908684c1d3d2764f2a5140a504bfc882ea06c173aa05dcdc022b4072e6942fd18150105f600c9a9dda92be48f4f14457badcaf52827cf0204ce17303680d395e65e2222ef27204d3514bb4934eed01080d8170940fd02746e483210d0983a88d121848200b8a51592c0d0e41187a794f8810803bc1528a64171006054881c590aeb5fd5d24925bc601525b4105c0b817a04e8dc906421a13075110f4ece890c45142241005c53d2794f8991c0b40818160c774cdfd920075162c8a5ec671a89d73972a40d409a04e8dc906421a1307511a2520802e2860f281140245602284c8b4080166031a04e8dc906421a1307511a2430904017162a9d98a25a4794f880d26a5c6322d004841906082ab0bfa039d584ab8404b7b8056f80347b8054480b596ebb93d5809d3c5119eb787b859c5acb6d20540b3e2b0bfa746e483210d0983a766289691e9562016c96b910b01bd259cb54a8ec48169968aa09cd1208d030f4f48af180fc333aa8c61280f0a500b19802cf35003bf3736deacd1628aacb135a027f626f53608606d3162ab247c500dd93cbb88531245b2520488680b0c37a10e5a0b1c5c58ae647390024e05675740c3d3b21baf52c64209fa2410794a0f11485c03efadc1b9b6f69e81677403161605f2c23c746e483210d093d287751a400e287c5868134d778594b04d86e23913b4478060e8dc906421a1287750497469f53cacc2a16564329bc16e7cc09290f4ecaf52c64253d2534069ca35222bf0a65843a12a3145a4c6068720881208402be00e2805c09a6a4094c0da627959809abd139119220062c622c34290c4aeaf8e10a795d8a9f13a28650ec450e28a438152531881a1c822797714c61e9f13e2b900f12458c4586850aca96899da2b75e500d12ab52b3095862ac4d855e44024ad8a68a9b60ab4aad7b4a5954852f5cc1293ca504f89d143287622aa709144aa94a8c1c4ab888c249d9b1435508baf5cc1293ca7c4a894f8a8565ac26eba2896ee87153a221102c96af508f44823409d1b920c843424f2941022ac40209d2a8854d94c892a1911a8754baf4d29d421552ad2006a4ca44a3ca34a2c7c5122a2a4337a50ab05602019f0ab9b0a1ca1549461e53e2a0ccca32a0418172724f740c0d0e689041eda4284616a913f9f8099d510cf0df2dca8003b836f67a86d21b782623a4f939b026d0c4d2220536813e3a2413a43034384e49e9ed85aa47e01e1f889bca846f89f478442c2526283411188220482103404cc0253d8aa8a9af080f3e53ca04d1d8a2770069d577686947273271342a2272204a79889bc1f68ca6d26b2692670791b104a693297e8067c2964c6292a1a9842d2f92e8a48a3aee85022be50487509a2411a04e8dc906421a130761e9e940ba14eac2507c0b85280600a84b601c03b9b6f680e028a9353c048841528a090f4f4c01a87c500dd98527d7397561cb421896495c43409d1b920c8434260ee2344823429d504c0384a4c4f2a9198059481a1c8227d4f290139706e6dbd9f3a36049532001e50a1a110c3fb8ca027e4c12d3c435a236e680a80ee93d632110c18746e483210d0983a5047957aa5512d253883eb9800ee0dcdb7ba34585424b94c81e21ad112436e68091d501dd27e27ac64f98640984293a37241908684c1dc41e53e2048241564009c2431ba21c4884649d89ca869509b8ce890468584a757409d1b920c8434260e9e900e16c29801352a004b220ae0009734ce890468584a754f6e813a37241908684c1d4a64a222a93d41606872089e93b279549065f803407be1e12236e54001902e09cb836f67ad019f21b67e9dd8124bd78b431095ad842432801b0592b8eedc80d3b24cc9340259105409706decf50da1a486de098ac0749f292c4bc016d89255c48eb21c3aba06089d1b920c81b71522896ae93e4e840b840948639b706deb12d968256cfa19400905b25b99eb60ae21
set_option maxRecDepth 100000 in
theorem c16 : cf_ a16 v16 t16 192 = true := by decide +kernel
end E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2.H1 := by
  intro g
  show (∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) →
    (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
    (g 4 5 6 = true ∧ g 9 10 11 = false) →
    (g 11 12 13 = false ∧ g 2 3 4 = false) →
    g 6 8 10 = false →
    g 5 7 9 = true →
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
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s11_0) o0 (by decide +kernel)) (E.sB (B := E.s11_1) o1 (by decide +kernel))) (E.sB (B := E.s11_2) o2 (by decide +kernel))) (E.sB (B := E.s11_3) o3 (by decide +kernel))) (E.sB (B := E.s11_4) o4 (by decide +kernel))) (E.sB (B := E.s11_5) o5 (by decide +kernel))) (E.sB (B := E.s11_6) o6 (by decide +kernel))) (E.sB (B := E.s11_7) o7 (by decide +kernel))) (E.sB (B := E.s11_8) o8 (by decide +kernel))) (E.sB (B := E.s11_9) o9 (by decide +kernel))) (E.sB (B := E.s11_10) o10 (by decide +kernel))
  have p11 := E.ps_ (E.pc_ E.c11) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o11 := E.ss_ E.c11 p11 h11
  have h12 : ∀ c ∈ E.v12.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s12_0) o0 (by decide +kernel)) (E.sB (B := E.s12_1) o1 (by decide +kernel))) (E.sB (B := E.s12_2) o2 (by decide +kernel))) (E.sB (B := E.s12_3) o3 (by decide +kernel))) (E.sB (B := E.s12_4) o4 (by decide +kernel))) (E.sB (B := E.s12_5) o5 (by decide +kernel))) (E.sB (B := E.s12_6) o6 (by decide +kernel))) (E.sB (B := E.s12_7) o7 (by decide +kernel))) (E.sB (B := E.s12_8) o8 (by decide +kernel))) (E.sB (B := E.s12_9) o9 (by decide +kernel))) (E.sB (B := E.s12_10) o10 (by decide +kernel))) (E.sB (B := E.s12_11) o11 (by decide +kernel))
  have p12 := E.ps_ (E.pc_ E.c12) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o12 := E.ss_ E.c12 p12 h12
  have h13 : ∀ c ∈ E.v13.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s13_0) o0 (by decide +kernel)) (E.sB (B := E.s13_1) o1 (by decide +kernel))) (E.sB (B := E.s13_2) o2 (by decide +kernel))) (E.sB (B := E.s13_3) o3 (by decide +kernel))) (E.sB (B := E.s13_4) o4 (by decide +kernel))) (E.sB (B := E.s13_5) o5 (by decide +kernel))) (E.sB (B := E.s13_6) o6 (by decide +kernel))) (E.sB (B := E.s13_7) o7 (by decide +kernel))) (E.sB (B := E.s13_8) o8 (by decide +kernel))) (E.sB (B := E.s13_9) o9 (by decide +kernel))) (E.sB (B := E.s13_10) o11 (by decide +kernel))) (E.sB (B := E.s13_11) o12 (by decide +kernel))
  have p13 := E.ps_ (E.pc_ E.c13) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o13 := E.ss_ E.c13 p13 h13
  have h14 : ∀ c ∈ E.v14.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s14_0) o0 (by decide +kernel)) (E.sB (B := E.s14_1) o1 (by decide +kernel))) (E.sB (B := E.s14_2) o2 (by decide +kernel))) (E.sB (B := E.s14_3) o3 (by decide +kernel))) (E.sB (B := E.s14_4) o4 (by decide +kernel))) (E.sB (B := E.s14_5) o5 (by decide +kernel))) (E.sB (B := E.s14_6) o6 (by decide +kernel))) (E.sB (B := E.s14_7) o7 (by decide +kernel))) (E.sB (B := E.s14_8) o8 (by decide +kernel))) (E.sB (B := E.s14_9) o9 (by decide +kernel))) (E.sB (B := E.s14_10) o10 (by decide +kernel))) (E.sB (B := E.s14_11) o11 (by decide +kernel))) (E.sB (B := E.s14_12) o12 (by decide +kernel))) (E.sB (B := E.s14_13) o13 (by decide +kernel))
  have p14 := E.ps_ (E.pc_ E.c14) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o14 := E.ss_ E.c14 p14 h14
  have h15 : ∀ c ∈ E.v15.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s15_0) o0 (by decide +kernel)) (E.sB (B := E.s15_1) o1 (by decide +kernel))) (E.sB (B := E.s15_2) o2 (by decide +kernel))) (E.sB (B := E.s15_3) o3 (by decide +kernel))) (E.sB (B := E.s15_4) o4 (by decide +kernel))) (E.sB (B := E.s15_5) o5 (by decide +kernel))) (E.sB (B := E.s15_6) o6 (by decide +kernel))) (E.sB (B := E.s15_7) o7 (by decide +kernel))) (E.sB (B := E.s15_8) o8 (by decide +kernel))) (E.sB (B := E.s15_9) o9 (by decide +kernel))) (E.sB (B := E.s15_10) o10 (by decide +kernel))) (E.sB (B := E.s15_11) o11 (by decide +kernel))) (E.sB (B := E.s15_12) o12 (by decide +kernel))) (E.sB (B := E.s15_13) o13 (by decide +kernel))) (E.sB (B := E.s15_14) o14 (by decide +kernel))
  have p15 := E.ps_ (E.pc_ E.c15) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  have o15 := E.ss_ E.c15 p15 h15
  have h16 : ∀ c ∈ E.v16.map E.dc_,
      E.Sat (E.gval g) c ∧ E.NT c := E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sA (E.sB (B := E.s16_0) o0 (by decide +kernel)) (E.sB (B := E.s16_1) o1 (by decide +kernel))) (E.sB (B := E.s16_2) o2 (by decide +kernel))) (E.sB (B := E.s16_3) o3 (by decide +kernel))) (E.sB (B := E.s16_4) o4 (by decide +kernel))) (E.sB (B := E.s16_5) o5 (by decide +kernel))) (E.sB (B := E.s16_6) o6 (by decide +kernel))) (E.sB (B := E.s16_7) o7 (by decide +kernel))) (E.sB (B := E.s16_8) o8 (by decide +kernel))) (E.sB (B := E.s16_9) o9 (by decide +kernel))) (E.sB (B := E.s16_10) o11 (by decide +kernel))) (E.sB (B := E.s16_11) o12 (by decide +kernel))) (E.sB (B := E.s16_12) o13 (by decide +kernel))) (E.sB (B := E.s16_13) o14 (by decide +kernel))) (E.sB (B := E.s16_14) o15 (by decide +kernel))
  have p16 := E.ps_ (E.pf_ E.c16) hpacket ha1 ha2 ha3 h6810 hq hcm hcj
  exact E.fs_ E.c16 p16 h16
