import OMAReductions.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1
import Mathlib

open Turing StateTransition
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

namespace OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3Proof

/-! ### Part 1: Pure Specification, Binary Encoding, and Graph Characterization Lemmas -/

private noncomputable def selectRoute (route₁ route₂ : RoutingInput → List (List ℕ))
    (I : RoutingInput) : List (List ℕ) := by
  classical
  exact
    let c₁ := if Feasible I (route₁ I) then route₁ I else []
    let c₂ := if Feasible I (route₂ I) then route₂ I else []
    if c₁.length < c₂.length then c₂ else c₁

private lemma feasible_nil (I : RoutingInput) : Feasible I [] :=
  ⟨fun _ hp => by simp at hp, by simp⟩

private lemma selectRoute_spec (route₁ route₂ : RoutingInput → List (List ℕ)) (I : RoutingInput) :
    Feasible I (selectRoute route₁ route₂ I) ∧
      (Feasible I (route₁ I) → (route₁ I).length ≤ (selectRoute route₁ route₂ I).length) ∧
      (Feasible I (route₂ I) → (route₂ I).length ≤ (selectRoute route₁ route₂ I).length) := by
  classical
  unfold selectRoute
  dsimp only
  by_cases h1 : Feasible I (route₁ I) <;> by_cases h2 : Feasible I (route₂ I) <;>
    simp only [h1, h2, ↓reduceIte]
  · split_ifs with hlt
    · exact ⟨h2, fun _ => by omega, fun _ => le_rfl⟩
    · exact ⟨h1, fun _ => le_rfl, fun _ => by omega⟩
  · split_ifs with hlt
    · exact ⟨feasible_nil I, fun _ => by omega, fun h => h.elim⟩
    · exact ⟨h1, fun _ => le_rfl, fun h => h.elim⟩
  · split_ifs with hlt
    · exact ⟨h2, fun h => h.elim, fun _ => le_rfl⟩
    · exact ⟨feasible_nil I, fun h => h.elim, fun _ => by omega⟩
  · split_ifs with hlt
    · exact ⟨feasible_nil I, fun h => h.elim, fun h => h.elim⟩
    · exact ⟨feasible_nil I, fun h => h.elim, fun h => h.elim⟩

private lemma encodeNat_bits_zero : Computability.encodeNat 0 = [] := rfl

private lemma encodeNat_bits_inj : Function.Injective Computability.encodeNat :=
  Computability.encodingNatBool.encode_injective

private lemma encodeNat_bits_ne_nil {n : ℕ} (hn : 0 < n) :
    Computability.encodeNat n ≠ [] := by
  intro h
  have := encodeNat_bits_inj (h.trans encodeNat_bits_zero.symm)
  omega

private lemma encodeNat_bits_bit0 {n : ℕ} (hn : 0 < n) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  have hcast : ((2 * n : ℕ) : Num) = Num.bit0 (n : Num) := by
    rw [Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0]
  change Computability.encodeNum ((2 * n : ℕ) : Num) = false :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases h : (n : Num) with
  | zero =>
    exfalso
    have : Computability.encodeNat n = [] := by
      change Computability.encodeNum (n : Num) = []
      rw [h]; rfl
    exact encodeNat_bits_ne_nil hn this
  | pos p => rfl

private lemma encodeNat_bits_bit1 (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  have hcast : ((2 * n + 1 : ℕ) : Num) = Num.bit1 (n : Num) := by
    rw [Nat.cast_add, Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0, Nat.cast_one]
    cases (n : Num) <;> rfl
  change Computability.encodeNum ((2 * n + 1 : ℕ) : Num) = true :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases (n : Num) with
  | zero => rfl
  | pos p => rfl

private def predBits : List Bool → List Bool
  | [] => []
  | false :: xs => true :: predBits xs
  | true :: [] => []
  | true :: x :: xs => false :: x :: xs

private lemma predBits_encodeNat_succ (n : ℕ) :
    predBits (Computability.encodeNat (n + 1)) = Computability.encodeNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      cases k with
      | zero => rfl
      | succ m =>
        have h1 : m + 1 + (m + 1) + 1 = 2 * (m + 1) + 1 := by omega
        have h2 : m + 1 + (m + 1) = 2 * (m + 1) := by omega
        rw [h1, h2, encodeNat_bits_bit1, encodeNat_bits_bit0 (by omega)]
        cases hne : Computability.encodeNat (m + 1) with
        | nil => exact absurd hne (encodeNat_bits_ne_nil (by omega))
        | cons x xs => rfl
    · subst hk
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, encodeNat_bits_bit0 (by omega), encodeNat_bits_bit1]
      dsimp only [predBits]
      rw [ih k (by omega)]

private def cmpBits : List Bool → List Bool → Ordering → Ordering
  | [], [], acc => acc
  | [], _ :: _, _ => .lt
  | _ :: _, [], _ => .gt
  | x :: xs, y :: ys, acc =>
      let acc' := match x, y with
        | false, true => .lt
        | true, false => .gt
        | _, _ => acc
      cmpBits xs ys acc'

private lemma cmpBits_acc (xs ys : List Bool) (acc : Ordering) :
    cmpBits xs ys acc = match cmpBits xs ys .eq with | .eq => acc | o => o := by
  induction xs generalizing ys acc with
  | nil =>
    cases ys <;> simp [cmpBits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [cmpBits]
    | cons y ys =>
      cases x <;> cases y
      · simpa [cmpBits] using ih ys acc
      · simp only [cmpBits]
        rw [ih ys .lt]
        cases cmpBits xs ys .eq <;> rfl
      · simp only [cmpBits]
        rw [ih ys .gt]
        cases cmpBits xs ys .eq <;> rfl
      · simpa [cmpBits] using ih ys acc

private lemma cmpBits_encodeNat (a b : ℕ) :
    cmpBits (Computability.encodeNat a) (Computability.encodeNat b) .eq = compare a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        rw [encodeNat_bits_zero]
        cases hne : Computability.encodeNat (b' + 1) with
        | nil => exact absurd hne (encodeNat_bits_ne_nil (by omega))
        | cons y ys =>
          simp [cmpBits, compare, compareOfLessAndEq]
    | succ a' =>
      cases b with
      | zero =>
        rw [encodeNat_bits_zero]
        cases hne : Computability.encodeNat (a' + 1) with
        | nil => exact absurd hne (encodeNat_bits_ne_nil (by omega))
        | cons x xs =>
          simp [cmpBits, compare, compareOfLessAndEq]
      | succ b' =>
        have ha_lt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
        have hrec := ih ((a' + 1) / 2) ha_lt ((b' + 1) / 2)
        have ha_mod : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
        have hb_mod : (b' + 1) % 2 = 0 ∨ (b' + 1) % 2 = 1 := by omega
        rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
        · have ha_pos : 0 < (a' + 1) / 2 := by omega
          have hb_pos : 0 < (b' + 1) / 2 := by omega
          have hae : a' + 1 = 2 * ((a' + 1) / 2) := by omega
          have hbe : b' + 1 = 2 * ((b' + 1) / 2) := by omega
          rw [hae, hbe, encodeNat_bits_bit0 ha_pos, encodeNat_bits_bit0 hb_pos]
          dsimp only [cmpBits]
          rw [hrec]
          simp only [compare, compareOfLessAndEq]
          split_ifs <;> first | rfl | omega
        · have ha_pos : 0 < (a' + 1) / 2 := by omega
          have hae : a' + 1 = 2 * ((a' + 1) / 2) := by omega
          have hbe : b' + 1 = 2 * ((b' + 1) / 2) + 1 := by omega
          rw [hae, hbe, encodeNat_bits_bit0 ha_pos, encodeNat_bits_bit1]
          dsimp only [cmpBits]
          rw [cmpBits_acc, hrec]
          simp only [compare, compareOfLessAndEq]
          split_ifs <;> first | rfl | omega
        · have hb_pos : 0 < (b' + 1) / 2 := by omega
          have hae : a' + 1 = 2 * ((a' + 1) / 2) + 1 := by omega
          have hbe : b' + 1 = 2 * ((b' + 1) / 2) := by omega
          rw [hae, hbe, encodeNat_bits_bit1, encodeNat_bits_bit0 hb_pos]
          dsimp only [cmpBits]
          rw [cmpBits_acc, hrec]
          simp only [compare, compareOfLessAndEq]
          split_ifs <;> first | rfl | omega
        · have hae : a' + 1 = 2 * ((a' + 1) / 2) + 1 := by omega
          have hbe : b' + 1 = 2 * ((b' + 1) / 2) + 1 := by omega
          rw [hae, hbe, encodeNat_bits_bit1, encodeNat_bits_bit1]
          dsimp only [cmpBits]
          rw [hrec]
          simp only [compare, compareOfLessAndEq]
          split_ifs <;> first | rfl | omega

private lemma cmpBits_encodeNat_lt (a b : ℕ) :
    (cmpBits (Computability.encodeNat a) (Computability.encodeNat b) .eq == .lt) = decide (a < b) := by
  rw [cmpBits_encodeNat]
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> simp_all

/-! ### Part 1B: Encoding and Adjacency Matrix Lookup Lemmas -/

private def natBits (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

private lemma encodeNat_eq_natBits (n : ℕ) :
    encodeNat n = natBits n ++ [.comma] := rfl

private lemma natBits_inj : Function.Injective natBits := by
  intro a b h
  have hmap : Computability.encodeNat a = Computability.encodeNat b :=
    List.map_injective_iff.mpr (fun _ _ h' => Computability.Γ'.bit.inj h') h
  exact encodeNat_bits_inj hmap

private lemma natBits_no_comma (n : ℕ) : .comma ∉ natBits n := by
  simp [natBits]

private lemma natBits_no_bra (n : ℕ) : .bra ∉ natBits n := by
  simp [natBits]

private lemma encodeNat_no_bra (n : ℕ) : .bra ∉ encodeNat n := by
  simp [encodeNat]

private lemma adjMatrix_def (I : RoutingInput) :
    (List.ofFn fun u : Fin I.order =>
      List.ofFn fun v : Fin I.order => Computability.Γ'.bit (I.adjacency u v)).flatten.length =
      I.order * I.order := by
  rw [List.length_flatten]
  have h : (List.map List.length (List.ofFn fun u : Fin I.order =>
      List.ofFn fun v : Fin I.order => Computability.Γ'.bit (I.adjacency u v))) =
      List.replicate I.order I.order := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [h, List.sum_replicate, smul_eq_mul]

private lemma adjMatrix_getElem (I : RoutingInput) (u v : Fin I.order) :
    ((List.ofFn fun u : Fin I.order =>
      List.ofFn fun v : Fin I.order => Computability.Γ'.bit (I.adjacency u v)).flatten)[u.val * I.order + v.val]? =
      some (Computability.Γ'.bit (I.adjacency u v)) := by
  have hflat : ∀ (n : ℕ) (f : Fin n → List Alphabet) (m : ℕ),
      (∀ i, (f i).length = m) → ∀ (u : Fin n) (k : ℕ) (hk : k < m),
        (List.ofFn f).flatten[u.val * m + k]? = (f u)[k]? := by
    intro n
    induction n with
    | zero => intro _ _ _ u; exact u.elim0
    | succ n ih =>
      intro f m hlen u k hk
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hlen 0]; exact hk)]
      · intro u'
        have hidx : u'.succ.val * m + k = m + (u'.val * m + k) := by
          simp only [Fin.val_succ, Nat.succ_mul]
          omega
        rw [hidx, List.getElem?_append_right (by rw [hlen 0]; omega), hlen 0, Nat.add_sub_cancel_left]
        exact ih (fun i => f i.succ) m (fun i => hlen i.succ) u' k hk
  have h := hflat I.order
    (fun u : Fin I.order => List.ofFn fun v : Fin I.order => Computability.Γ'.bit (I.adjacency u v))
    I.order (fun _ => by simp) u v.val v.isLt
  rw [h]
  simp

private lemma adj_iff_adjacency (I : RoutingInput) (u v : Fin I.order) :
    I.graph.Adj u v ↔ I.adjacency u v = true := by
  rfl

private lemma disjoint_pathEdges_iff (p q : List ℕ) :
    Disjoint (pathEdges p) (pathEdges q) ↔
      ∀ a b, (a, b) ∈ p.zip p.tail →
        ∀ c d, (c, d) ∈ q.zip q.tail → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  rw [Set.disjoint_left]
  constructor
  · intro h a b hab c d hcd hor
    have hp : (a, b) ∈ pathEdges p := Or.inl hab
    have hq : (a, b) ∈ pathEdges q := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hcd
      · exact Or.inr hcd
    exact h hp hq
  · intro h ⟨a, b⟩ hp hq
    rcases hp with hab | hba <;> rcases hq with hcd | hdc
    · exact h a b hab a b hcd (Or.inl ⟨rfl, rfl⟩)
    · exact h a b hab b a hdc (Or.inr ⟨rfl, rfl⟩)
    · exact h b a hba a b hcd (Or.inr ⟨rfl, rfl⟩)
    · exact h b a hba b a hdc (Or.inl ⟨rfl, rfl⟩)

/-! ### Part 2: Concrete Standalone Selector Machine `selTM` -/

namespace SelTM

private inductive SelK
  | inp | out | p1 | p2 | nBits | nUnary | adj | dem
  | pDelim | curPath | curPathBak
  | numA | numB | numC | numD
  | cnt1 | cnt2 | tmp1 | tmp2 | tmp3
  deriving DecidableEq

private instance : Fintype SelK :=
  Fintype.ofList
    [.inp, .out, .p1, .p2, .nBits, .nUnary, .adj, .dem, .pDelim, .curPath, .curPathBak,
     .numA, .numB, .numC, .numD, .cnt1, .cnt2, .tmp1, .tmp2, .tmp3]
    (fun x => by cases x <;> decide)

private instance instFintypeAlphabet : Fintype Alphabet :=
  Fintype.ofList [.blank, .bit false, .bit true, .bra, .ket, .comma]
    (fun x => by cases x with | bit b => cases b <;> decide | _ => decide)

private instance instFintypeOrdering : Fintype Ordering :=
  Fintype.ofList [.lt, .eq, .gt] (fun x => by cases x <;> decide)

private inductive MainL
  | p0_nBits1 | p0_nBits2 | p0_nUnary
  | p0_adjPrep1 | p0_adjPrep2 | p0_adjOuter | p0_adjRestore
  | p0_skipDemLen | p0_dem1 | p0_dem2
  | p0_p1_1 | p0_p1_2 | p0_p2_1 | p0_p2_2
  | p1_start | p1_dupP | p1_skipNumPaths
  | p1_parseLoop | p1_parseLen | p1_parseUnary | p1_parseVerts
  | p1_pathLoop | p1_pathDup
  | c1_start | c1_firstDup | c1_lastLoop | c1_lastRead1 | c1_lastRead2
  | c1_demLoop | c1_demD1 | c1_demReadD2 | c1_demD2 | c1_demEq1 | c1_demEq2
  | c1_demUpd | c1_demDrainD | c1_demDone | c1_drainB | c1_restore1 | c1_restore2
  | c2_outer | c2_inner | c2_cmp | c2_afterCmp | c2_drainA | c2_restore1 | c2_restore2
  | c3_start | c3_first | c3_loop | c3_readB | c3_ltA | c3_chkA | c3_chkB
  | c3_skipRows | c3_rowRest | c3_dupB | c3_bUnary | c3_skipCols | c3_drainCnt2 | c3_restAdj
  | c3_adv1 | c3_adv2 | c3_adv3 | c3_restore1 | c3_restore2
  | c4_start | c4_edgeLoop | c4_qOuter | c4_qInner
  | c4_eqAC | c4_eqBD | c4_chk1 | c4_eqBC | c4_chk2
  | c4_qAdv1 | c4_qAdv2 | c4_adv1 | c4_adv2 | c4_adv3
  | p1_finish | p1_pushP1 | p1_pushP2
  | p2_len1_1 | p2_len1_2 | p2_len1_3
  | p2_len2_1 | p2_len2_2 | p2_len2_3 | p2_lt
  | p2_d1 | p2_d2 | p2_d3 | p2_d4 | p2_d5 | p2_d6
  | p2_choose | p2_outP2_1 | p2_outP1_1 | p2_out2 | p2_halt
  deriving DecidableEq

private def mainLList : List MainL :=
  [.p0_nBits1, .p0_nBits2, .p0_nUnary,
   .p0_adjPrep1, .p0_adjPrep2, .p0_adjOuter, .p0_adjRestore,
   .p0_skipDemLen, .p0_dem1, .p0_dem2,
   .p0_p1_1, .p0_p1_2, .p0_p2_1, .p0_p2_2,
   .p1_start, .p1_dupP, .p1_skipNumPaths,
   .p1_parseLoop, .p1_parseLen, .p1_parseUnary, .p1_parseVerts,
   .p1_pathLoop, .p1_pathDup,
   .c1_start, .c1_firstDup, .c1_lastLoop, .c1_lastRead1, .c1_lastRead2,
   .c1_demLoop, .c1_demD1, .c1_demReadD2, .c1_demD2, .c1_demEq1, .c1_demEq2,
   .c1_demUpd, .c1_demDrainD, .c1_demDone, .c1_drainB, .c1_restore1, .c1_restore2,
   .c2_outer, .c2_inner, .c2_cmp, .c2_afterCmp, .c2_drainA, .c2_restore1, .c2_restore2,
   .c3_start, .c3_first, .c3_loop, .c3_readB, .c3_ltA, .c3_chkA, .c3_chkB,
   .c3_skipRows, .c3_rowRest, .c3_dupB, .c3_bUnary, .c3_skipCols, .c3_drainCnt2, .c3_restAdj,
   .c3_adv1, .c3_adv2, .c3_adv3, .c3_restore1, .c3_restore2,
   .c4_start, .c4_edgeLoop, .c4_qOuter, .c4_qInner,
   .c4_eqAC, .c4_eqBD, .c4_chk1, .c4_eqBC, .c4_chk2,
   .c4_qAdv1, .c4_qAdv2, .c4_adv1, .c4_adv2, .c4_adv3,
   .p1_finish, .p1_pushP1, .p1_pushP2,
   .p2_len1_1, .p2_len1_2, .p2_len1_3,
   .p2_len2_1, .p2_len2_2, .p2_len2_3, .p2_lt,
   .p2_d1, .p2_d2, .p2_d3, .p2_d4, .p2_d5, .p2_d6,
   .p2_choose, .p2_outP2_1, .p2_outP1_1, .p2_out2, .p2_halt]

private instance : Fintype MainL :=
  Fintype.ofList mainLList (fun x => by cases x <;> decide)

private inductive SelPrim
  | drain (s : SelK)
  | move (src dst : SelK)
  | dup (src d1 d2 : SelK)
  | skipUntil (d : Alphabet) (src : SelK)
  | moveUntil (d : Alphabet) (src dst : SelK)
  | moveUntilKeep (d : Alphabet) (src dst : SelK)
  | copyUntil (d : Alphabet) (src dst bak : SelK)
  | popN (cnt cntBak src dst : SelK)
  | eqScan (s1 s2 b1 b2 : SelK)
  | ltScan (s1 s2 b1 b2 : SelK)
  | eqRestore (s1 s2 b1 b2 : SelK)
  | b2uDec (bin tmp un : SelK)
  | b2uRev (bin tmp un : SelK)
  deriving DecidableEq

private def selPrimEquiv :
    SelPrim ≃
      SelK ⊕ (SelK × SelK) ⊕ (SelK × SelK × SelK) ⊕
      (Alphabet × SelK) ⊕ (Alphabet × SelK × SelK) ⊕ (Alphabet × SelK × SelK) ⊕
      (Alphabet × SelK × SelK × SelK) ⊕ (SelK × SelK × SelK × SelK) ⊕
      (SelK × SelK × SelK × SelK) ⊕ (SelK × SelK × SelK × SelK) ⊕
      (SelK × SelK × SelK × SelK) ⊕ (SelK × SelK × SelK) ⊕ (SelK × SelK × SelK) where
  toFun
    | .drain s => .inl s
    | .move a b => .inr (.inl (a, b))
    | .dup a b c => .inr (.inr (.inl (a, b, c)))
    | .skipUntil d a => .inr (.inr (.inr (.inl (d, a))))
    | .moveUntil d a b => .inr (.inr (.inr (.inr (.inl (d, a, b)))))
    | .moveUntilKeep d a b => .inr (.inr (.inr (.inr (.inr (.inl (d, a, b))))))
    | .copyUntil d a b c => .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, a, b, c)))))))
    | .popN a b c d => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d))))))))
    | .eqScan a b c d => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d)))))))))
    | .ltScan a b c d => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d))))))))))
    | .eqRestore a b c d => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d)))))))))))
    | .b2uDec a b c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c))))))))))))
    | .b2uRev a b c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a, b, c))))))))))))
  invFun
    | .inl s => .drain s
    | .inr (.inl (a, b)) => .move a b
    | .inr (.inr (.inl (a, b, c))) => .dup a b c
    | .inr (.inr (.inr (.inl (d, a)))) => .skipUntil d a
    | .inr (.inr (.inr (.inr (.inl (d, a, b))))) => .moveUntil d a b
    | .inr (.inr (.inr (.inr (.inr (.inl (d, a, b)))))) => .moveUntilKeep d a b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, a, b, c))))))) => .copyUntil d a b c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d)))))))) => .popN a b c d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d))))))))) => .eqScan a b c d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d)))))))))) => .ltScan a b c d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, d))))))))))) => .eqRestore a b c d
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c)))))))))))) => .b2uDec a b c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a, b, c)))))))))))) => .b2uRev a b c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨d, a⟩ | ⟨d, a, b⟩ | ⟨d, a, b⟩ | ⟨d, a, b, c⟩ |
      ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rfl

private instance : Fintype SelPrim := Fintype.ofEquiv _ selPrimEquiv.symm

private abbrev SelL := MainL ⊕ SelPrim

private structure Ctrl where
  phase : Bool := false
  ok : Bool := true
  found : Bool := false
  flag : Bool := false
  b1 : Bool := false
  deriving DecidableEq

private def ctrlEquiv : Ctrl ≃ Bool × Bool × Bool × Bool × Bool where
  toFun c := (c.phase, c.ok, c.found, c.flag, c.b1)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨a, b, c, d, e⟩; rfl

private instance : Fintype Ctrl := Fintype.ofEquiv _ ctrlEquiv.symm

private structure Reg where
  ctrl : Ctrl := {}
  ret : MainL := .p0_nBits1
  ord : Ordering := .eq
  o1 : Option Alphabet := none
  o2 : Option Alphabet := none
  deriving DecidableEq

private def regEquiv : Reg ≃ Ctrl × MainL × Ordering × Option Alphabet × Option Alphabet where
  toFun r := (r.ctrl, r.ret, r.ord, r.o1, r.o2)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv t := by rcases t with ⟨a, b, c, d, e⟩; rfl

private instance : Fintype Reg := Fintype.ofEquiv _ regEquiv.symm

private abbrev SelStmt := TM2.Stmt (fun _ : SelK => Alphabet) SelL Reg

private def stepOrd (ord : Ordering) (x y : Alphabet) : Ordering :=
  match x, y with
  | .bit false, .bit true => .lt
  | .bit true, .bit false => .gt
  | _, _ => ord

private def retFromPrim : SelStmt :=
  .load (fun v => { v with ord := .eq, o1 := none, o2 := none })
    (.goto (fun v => .inl v.ret))

private def callPrim (p : SelPrim) (ret : MainL) : SelStmt :=
  .load (fun v => { v with ret := ret, ord := .eq, o1 := none, o2 := none })
    (.goto (fun _ => .inr p))

private def callPrimWith (f : Ctrl → Ctrl) (p : SelPrim) (ret : MainL) : SelStmt :=
  .load (fun v => { ctrl := f v.ctrl, ret := ret, ord := .eq, o1 := none, o2 := none })
    (.goto (fun _ => .inr p))

private def callEq (s1 s2 b1 b2 : SelK) (ret : MainL) : SelStmt :=
  callPrimWith (fun c => { c with flag := true }) (.eqScan s1 s2 b1 b2) ret

private def jumpMain (next : MainL) : SelStmt :=
  .load (fun v => { v with ret := next, ord := .eq, o1 := none, o2 := none })
    (.goto (fun _ => .inl next))

private def jumpMainWith (f : Ctrl → Ctrl) (next : MainL) : SelStmt :=
  .load (fun v => { ctrl := f v.ctrl, ret := next, ord := .eq, o1 := none, o2 := none })
    (.goto (fun _ => .inl next))

private def primStmt : SelPrim → SelStmt
  | .drain s =>
    .pop s (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.goto (fun _ => .inr (.drain s)))
        retFromPrim)
  | .move src dst =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push dst (fun v => v.o1.getD .blank)
          (.goto (fun _ => .inr (.move src dst))))
        retFromPrim)
  | .dup src d1 d2 =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push d1 (fun v => v.o1.getD .blank)
          (.push d2 (fun v => v.o1.getD .blank)
            (.goto (fun _ => .inr (.dup src d1 d2)))))
        retFromPrim)
  | .skipUntil d src =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.branch (fun v => v.o1 == some d)
          retFromPrim
          (.goto (fun _ => .inr (.skipUntil d src))))
        retFromPrim)
  | .moveUntil d src dst =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.branch (fun v => v.o1 == some d)
          retFromPrim
          (.push dst (fun v => v.o1.getD .blank)
            (.goto (fun _ => .inr (.moveUntil d src dst)))))
        retFromPrim)
  | .moveUntilKeep d src dst =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push dst (fun v => v.o1.getD .blank)
          (.branch (fun v => v.o1 == some d)
            retFromPrim
            (.goto (fun _ => .inr (.moveUntilKeep d src dst)))))
        retFromPrim)
  | .copyUntil d src dst bak =>
    .pop src (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push bak (fun v => v.o1.getD .blank)
          (.branch (fun v => v.o1 == some d)
            retFromPrim
            (.push dst (fun v => v.o1.getD .blank)
              (.goto (fun _ => .inr (.copyUntil d src dst bak))))))
        retFromPrim)
  | .popN cnt cntBak src dst =>
    .pop cnt (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push cntBak (fun v => v.o1.getD .blank)
          (.pop src (fun v o => { v with o2 := o })
            (.push dst (fun v => v.o2.getD .blank)
              (.goto (fun _ => .inr (.popN cnt cntBak src dst))))))
        retFromPrim)
  | .eqScan s1 s2 b1 b2 =>
    .pop s1 (fun v o => { v with o1 := o })
      (.pop s2 (fun v o => { v with o2 := o })
        (.branch (fun v => v.o1.isSome)
          (.branch (fun v => v.o2.isSome)
            (.push b1 (fun v => v.o1.getD .blank)
              (.push b2 (fun v => v.o2.getD .blank)
                (.load (fun v => { v with ctrl := { v.ctrl with flag := v.ctrl.flag && (v.o1 == v.o2) } })
                  (.goto (fun _ => .inr (.eqScan s1 s2 b1 b2))))))
            (.push s1 (fun v => v.o1.getD .blank)
              (.load (fun v => { v with ctrl := { v.ctrl with flag := false } })
                (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2))))))
          (.branch (fun v => v.o2.isSome)
            (.push s2 (fun v => v.o2.getD .blank)
              (.load (fun v => { v with ctrl := { v.ctrl with flag := false } })
                (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2)))))
            (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2))))))
  | .ltScan s1 s2 b1 b2 =>
    .pop s1 (fun v o => { v with o1 := o })
      (.pop s2 (fun v o => { v with o2 := o })
        (.branch (fun v => v.o1.isSome)
          (.branch (fun v => v.o2.isSome)
            (.push b1 (fun v => v.o1.getD .blank)
              (.push b2 (fun v => v.o2.getD .blank)
                (.load (fun v => { v with ord := stepOrd v.ord (v.o1.getD .blank) (v.o2.getD .blank) })
                  (.goto (fun _ => .inr (.ltScan s1 s2 b1 b2))))))
            (.push s1 (fun v => v.o1.getD .blank)
              (.load (fun v => { v with ctrl := { v.ctrl with flag := false } })
                (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2))))))
          (.branch (fun v => v.o2.isSome)
            (.push s2 (fun v => v.o2.getD .blank)
              (.load (fun v => { v with ctrl := { v.ctrl with flag := true } })
                (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2)))))
            (.load (fun v => { v with ctrl := { v.ctrl with flag := (v.ord == .lt) } })
              (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2)))))))
  | .eqRestore s1 s2 b1 b2 =>
    .pop b1 (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push s1 (fun v => v.o1.getD .blank)
          (.pop b2 (fun v o => { v with o2 := o })
            (.push s2 (fun v => v.o2.getD .blank)
              (.goto (fun _ => .inr (.eqRestore s1 s2 b1 b2))))))
        retFromPrim)
  | .b2uDec bin tmp un =>
    .pop bin (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1 == some (.bit false))
        (.push tmp (fun _ => .bit true)
          (.goto (fun _ => .inr (.b2uDec bin tmp un))))
        (.branch (fun v => v.o1 == some (.bit true))
          (.peek bin (fun v o => { v with o2 := o })
            (.push un (fun _ => .blank)
              (.branch (fun v => v.o2.isSome)
                (.push tmp (fun _ => .bit false)
                  (.goto (fun _ => .inr (.b2uRev bin tmp un))))
                (.goto (fun _ => .inr (.b2uRev bin tmp un))))))
          retFromPrim))
  | .b2uRev bin tmp un =>
    .pop tmp (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.push bin (fun v => v.o1.getD .blank)
          (.goto (fun _ => .inr (.b2uRev bin tmp un))))
        (.goto (fun _ => .inr (.b2uDec bin tmp un))))

private def mainStmt : MainL → SelStmt
  -- Phase 0: Parse encodeInput I, P1, P2
  | .p0_nBits1 => callPrim (.moveUntil .comma .inp .tmp1) .p0_nBits2
  | .p0_nBits2 => callPrim (.dup .tmp1 .nBits .numA) .p0_nUnary
  | .p0_nUnary => callPrim (.b2uDec .numA .tmp1 .nUnary) .p0_adjPrep1
  | .p0_adjPrep1 => callPrim (.move .nUnary .tmp1) .p0_adjPrep2
  | .p0_adjPrep2 => callPrim (.dup .tmp1 .nUnary .cnt1) .p0_adjOuter
  | .p0_adjOuter =>
    .pop .cnt1 (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.popN .nUnary .cnt2 .inp .tmp1) .p0_adjRestore)
        (callPrim (.move .tmp1 .adj) .p0_skipDemLen))
  | .p0_adjRestore => callPrim (.move .cnt2 .nUnary) .p0_adjOuter
  | .p0_skipDemLen => callPrim (.skipUntil .comma .inp) .p0_dem1
  | .p0_dem1 => callPrim (.moveUntil .bra .inp .tmp1) .p0_dem2
  | .p0_dem2 => callPrim (.move .tmp1 .dem) .p0_p1_1
  | .p0_p1_1 => callPrim (.moveUntil .bra .inp .tmp1) .p0_p1_2
  | .p0_p1_2 => callPrim (.move .tmp1 .p1) .p0_p2_1
  | .p0_p2_1 => callPrim (.move .inp .tmp1) .p0_p2_2
  | .p0_p2_2 => callPrim (.move .tmp1 .p2) .p1_start
  -- Phase 1: Check feasibility of P1 (phase=false) or P2 (phase=true)
  | .p1_start =>
    .branch (fun v => v.ctrl.phase)
      (callPrimWith (fun c => { c with ok := true }) (.move .p2 .tmp1) .p1_dupP)
      (callPrimWith (fun c => { c with ok := true }) (.move .p1 .tmp1) .p1_dupP)
  | .p1_dupP =>
    .branch (fun v => v.ctrl.phase)
      (callPrim (.dup .tmp1 .p2 .inp) .p1_skipNumPaths)
      (callPrim (.dup .tmp1 .p1 .inp) .p1_skipNumPaths)
  | .p1_skipNumPaths => callPrim (.skipUntil .comma .inp) .p1_parseLoop
  | .p1_parseLoop =>
    .peek .inp (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .inp .tmp1) .p1_parseLen)
        (callPrim (.move .tmp2 .pDelim) .p1_pathLoop))
  | .p1_parseLen => callPrim (.move .tmp1 .numA) .p1_parseUnary
  | .p1_parseUnary => callPrim (.b2uDec .numA .tmp1 .cnt1) .p1_parseVerts
  | .p1_parseVerts =>
    .pop .cnt1 (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntilKeep .comma .inp .tmp2) .p1_parseVerts)
        (.push .tmp2 (fun _ => .bra) (jumpMain .p1_parseLoop)))
  | .p1_pathLoop =>
    .peek .pDelim (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .bra .pDelim .tmp1) .p1_pathDup)
        (jumpMain .p1_finish))
  | .p1_pathDup => callPrim (.dup .tmp1 .curPath .curPathBak) .c1_start
  -- Check 1: Demand check
  | .c1_start =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .tmp1) .c1_firstDup)
        (jumpMainWith (fun c => { c with ok := false }) .p1_pathLoop))
  | .c1_firstDup => callPrim (.dup .tmp1 .numA .numB) .c1_lastLoop
  | .c1_lastLoop =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.drain .numB) .c1_lastRead1)
        (jumpMainWith (fun c => { c with found := false }) .c1_demLoop))
  | .c1_lastRead1 => callPrim (.moveUntil .comma .curPath .tmp1) .c1_lastRead2
  | .c1_lastRead2 => callPrim (.move .tmp1 .numB) .c1_lastLoop
  | .c1_demLoop =>
    .peek .dem (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.copyUntil .comma .dem .tmp1 .tmp2) .c1_demD1)
        (callPrim (.move .tmp2 .dem) .c1_demDone))
  | .c1_demD1 => callPrim (.move .tmp1 .numC) .c1_demReadD2
  | .c1_demReadD2 => callPrim (.copyUntil .comma .dem .tmp1 .tmp2) .c1_demD2
  | .c1_demD2 => callPrim (.move .tmp1 .numD) .c1_demEq1
  | .c1_demEq1 => callEq .numA .numC .tmp1 .tmp3 .c1_demEq2
  | .c1_demEq2 =>
    callPrimWith (fun c => { c with b1 := c.flag, flag := true })
      (.eqScan .numB .numD .tmp1 .tmp3) .c1_demUpd
  | .c1_demUpd =>
    callPrimWith (fun c => { c with found := c.found || (c.b1 && c.flag) })
      (.drain .numC) .c1_demDrainD
  | .c1_demDrainD => callPrim (.drain .numD) .c1_demLoop
  | .c1_demDone =>
    callPrimWith (fun c => { c with ok := c.ok && c.found }) (.drain .numA) .c1_drainB
  | .c1_drainB => callPrim (.drain .numB) .c1_restore1
  | .c1_restore1 => callPrim (.move .curPathBak .tmp1) .c1_restore2
  | .c1_restore2 => callPrim (.dup .tmp1 .curPath .curPathBak) .c2_outer
  -- Check 2: Nodup check
  | .c2_outer =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .numA) .c2_inner)
        (jumpMain .c2_restore1))
  | .c2_inner =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.copyUntil .comma .curPath .numB .tmp2) .c2_cmp)
        (callPrim (.move .tmp2 .curPath) .c2_drainA))
  | .c2_cmp => callEq .numA .numB .tmp1 .tmp3 .c2_afterCmp
  | .c2_afterCmp =>
    callPrimWith (fun c => { c with ok := c.ok && !c.flag }) (.drain .numB) .c2_inner
  | .c2_drainA => callPrim (.drain .numA) .c2_outer
  | .c2_restore1 => callPrim (.move .curPathBak .tmp1) .c2_restore2
  | .c2_restore2 => callPrim (.dup .tmp1 .curPath .curPathBak) .c3_start
  -- Check 3: Adjacency check
  | .c3_start =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .tmp1) .c3_first)
        (jumpMain .c3_restore1))
  | .c3_first => callPrim (.move .tmp1 .numA) .c3_loop
  | .c3_loop =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .tmp1) .c3_readB)
        (callPrim (.drain .numA) .c3_restore1))
  | .c3_readB => callPrim (.move .tmp1 .numB) .c3_ltA
  | .c3_ltA => callPrim (.ltScan .numA .nBits .tmp1 .tmp2) .c3_chkA
  | .c3_chkA =>
    .branch (fun v => v.ctrl.flag)
      (callPrim (.ltScan .numB .nBits .tmp1 .tmp2) .c3_chkB)
      (jumpMainWith (fun c => { c with ok := false }) .c3_adv1)
  | .c3_chkB =>
    .branch (fun v => v.ctrl.flag)
      (callPrim (.b2uDec .numA .tmp1 .cnt1) .c3_skipRows)
      (jumpMainWith (fun c => { c with ok := false }) .c3_adv1)
  | .c3_skipRows =>
    .pop .cnt1 (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.popN .nUnary .cnt2 .adj .tmp2) .c3_rowRest)
        (callPrim (.move .numB .tmp1) .c3_dupB))
  | .c3_rowRest => callPrim (.move .cnt2 .nUnary) .c3_skipRows
  | .c3_dupB => callPrim (.dup .tmp1 .numB .numC) .c3_bUnary
  | .c3_bUnary => callPrim (.b2uDec .numC .tmp1 .cnt1) .c3_skipCols
  | .c3_skipCols => callPrim (.popN .cnt1 .cnt2 .adj .tmp2) .c3_drainCnt2
  | .c3_drainCnt2 =>
    .peek .adj (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1 == some (.bit true))
        (callPrim (.drain .cnt2) .c3_restAdj)
        (callPrimWith (fun c => { c with ok := false }) (.drain .cnt2) .c3_restAdj))
  | .c3_restAdj => callPrim (.move .tmp2 .adj) .c3_adv1
  | .c3_adv1 => callPrim (.drain .numA) .c3_adv2
  | .c3_adv2 => callPrim (.move .numB .tmp1) .c3_adv3
  | .c3_adv3 => callPrim (.move .tmp1 .numA) .c3_loop
  | .c3_restore1 => callPrim (.move .curPathBak .tmp1) .c3_restore2
  | .c3_restore2 => callPrim (.move .tmp1 .curPath) .c4_start
  -- Check 4: Edge-disjointness with remaining paths in pDelim
  | .c4_start =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .numA) .c4_edgeLoop)
        (jumpMain .p1_pathLoop))
  | .c4_edgeLoop =>
    .peek .curPath (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (callPrim (.moveUntil .comma .curPath .numB) .c4_qOuter)
        (callPrim (.drain .numA) .p1_pathLoop))
  | .c4_qOuter =>
    .peek .pDelim (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1.isSome)
        (.branch (fun v => v.o1 == some .bra)
          (.pop .pDelim (fun v _ => v)
            (.push .tmp2 (fun _ => .bra) (jumpMain .c4_qOuter)))
          (callPrim (.copyUntil .comma .pDelim .numC .tmp2) .c4_qInner))
        (callPrim (.move .tmp2 .pDelim) .c4_adv1))
  | .c4_qInner =>
    .peek .pDelim (fun v o => { v with o1 := o })
      (.branch (fun v => v.o1 == some .bra)
        (.pop .pDelim (fun v _ => v)
          (.push .tmp2 (fun _ => .bra) (callPrim (.drain .numC) .c4_qOuter)))
        (.branch (fun v => v.o1.isSome)
          (callPrim (.copyUntil .comma .pDelim .numD .tmp2) .c4_eqAC)
          (callPrim (.drain .numC) .c4_qOuter)))
  | .c4_eqAC => callEq .numA .numC .tmp1 .tmp3 .c4_eqBD
  | .c4_eqBD =>
    callPrimWith (fun c => { c with b1 := c.flag, flag := true })
      (.eqScan .numB .numD .tmp1 .tmp3) .c4_chk1
  | .c4_chk1 =>
    callPrimWith (fun c => { c with ok := c.ok && !(c.b1 && c.flag), flag := true })
      (.eqScan .numA .numD .tmp1 .tmp3) .c4_eqBC
  | .c4_eqBC =>
    callPrimWith (fun c => { c with b1 := c.flag, flag := true })
      (.eqScan .numB .numC .tmp1 .tmp3) .c4_chk2
  | .c4_chk2 =>
    callPrimWith (fun c => { c with ok := c.ok && !(c.b1 && c.flag) })
      (.drain .numC) .c4_qAdv1
  | .c4_qAdv1 => callPrim (.move .numD .tmp1) .c4_qAdv2
  | .c4_qAdv2 => callPrim (.move .tmp1 .numC) .c4_qInner
  | .c4_adv1 => callPrim (.drain .numA) .c4_adv2
  | .c4_adv2 => callPrim (.move .numB .tmp1) .c4_adv3
  | .c4_adv3 => callPrim (.move .tmp1 .numA) .c4_edgeLoop
  -- End of Phase 1
  | .p1_finish =>
    .branch (fun v => v.ctrl.phase)
      (.branch (fun v => v.ctrl.ok)
        (jumpMain .p2_len1_1)
        (callPrim (.drain .p2) .p1_pushP2))
      (.branch (fun v => v.ctrl.ok)
        (jumpMainWith (fun c => { c with phase := true }) .p1_start)
        (callPrim (.drain .p1) .p1_pushP1))
  | .p1_pushP1 =>
    .push .p1 (fun _ => .comma)
      (jumpMainWith (fun c => { c with phase := true }) .p1_start)
  | .p1_pushP2 =>
    .push .p2 (fun _ => .comma) (jumpMain .p2_len1_1)
  -- Phase 2: Compare lengths and output winner
  | .p2_len1_1 => callPrim (.copyUntil .comma .p1 .tmp1 .tmp2) .p2_len1_2
  | .p2_len1_2 => callPrim (.move .tmp2 .p1) .p2_len1_3
  | .p2_len1_3 => callPrim (.move .tmp1 .numA) .p2_len2_1
  | .p2_len2_1 => callPrim (.copyUntil .comma .p2 .tmp1 .tmp2) .p2_len2_2
  | .p2_len2_2 => callPrim (.move .tmp2 .p2) .p2_len2_3
  | .p2_len2_3 => callPrim (.move .tmp1 .numB) .p2_lt
  | .p2_lt => callPrim (.ltScan .numA .numB .tmp1 .tmp2) .p2_d1
  | .p2_d1 => callPrim (.drain .numA) .p2_d2
  | .p2_d2 => callPrim (.drain .numB) .p2_d3
  | .p2_d3 => callPrim (.drain .nBits) .p2_d4
  | .p2_d4 => callPrim (.drain .nUnary) .p2_d5
  | .p2_d5 => callPrim (.drain .adj) .p2_d6
  | .p2_d6 => callPrim (.drain .dem) .p2_choose
  | .p2_choose =>
    .branch (fun v => v.ctrl.flag)
      (callPrim (.drain .p1) .p2_outP2_1)
      (callPrim (.drain .p2) .p2_outP1_1)
  | .p2_outP2_1 => callPrim (.move .p2 .tmp1) .p2_out2
  | .p2_outP1_1 => callPrim (.move .p1 .tmp1) .p2_out2
  | .p2_out2 => callPrim (.move .tmp1 .out) .p2_halt
  | .p2_halt => .load (fun _ => {}) .halt

private def selTM : FinTM2 where
  K := SelK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Alphabet
  Λ := SelL
  main := .inl .p0_nBits1
  ΛFin := inferInstance
  σ := Reg
  initialState := {}
  σFin := inferInstance
  Γk₀Fin := instFintypeAlphabet
  m
    | .inl l => mainStmt l
    | .inr p => primStmt p

/-! ### Part 3: Stack Record, `ReachesLe`, and Reusable Primitive Lemmas -/

private structure Stks where
  inp : List Alphabet := []
  out : List Alphabet := []
  p1 : List Alphabet := []
  p2 : List Alphabet := []
  nBits : List Alphabet := []
  nUnary : List Alphabet := []
  adj : List Alphabet := []
  dem : List Alphabet := []
  pDelim : List Alphabet := []
  curPath : List Alphabet := []
  curPathBak : List Alphabet := []
  numA : List Alphabet := []
  numB : List Alphabet := []
  numC : List Alphabet := []
  numD : List Alphabet := []
  cnt1 : List Alphabet := []
  cnt2 : List Alphabet := []
  tmp1 : List Alphabet := []
  tmp2 : List Alphabet := []
  tmp3 : List Alphabet := []

private def Stks.toFun (S : Stks) : SelK → List Alphabet
  | .inp => S.inp | .out => S.out | .p1 => S.p1 | .p2 => S.p2 | .nBits => S.nBits
  | .nUnary => S.nUnary | .adj => S.adj | .dem => S.dem | .pDelim => S.pDelim
  | .curPath => S.curPath | .curPathBak => S.curPathBak
  | .numA => S.numA | .numB => S.numB | .numC => S.numC | .numD => S.numD
  | .cnt1 => S.cnt1 | .cnt2 => S.cnt2 | .tmp1 => S.tmp1 | .tmp2 => S.tmp2 | .tmp3 => S.tmp3

private def Stks.set (S : Stks) : SelK → List Alphabet → Stks
  | .inp, l => { S with inp := l }
  | .out, l => { S with out := l }
  | .p1, l => { S with p1 := l }
  | .p2, l => { S with p2 := l }
  | .nBits, l => { S with nBits := l }
  | .nUnary, l => { S with nUnary := l }
  | .adj, l => { S with adj := l }
  | .dem, l => { S with dem := l }
  | .pDelim, l => { S with pDelim := l }
  | .curPath, l => { S with curPath := l }
  | .curPathBak, l => { S with curPathBak := l }
  | .numA, l => { S with numA := l }
  | .numB, l => { S with numB := l }
  | .numC, l => { S with numC := l }
  | .numD, l => { S with numD := l }
  | .cnt1, l => { S with cnt1 := l }
  | .cnt2, l => { S with cnt2 := l }
  | .tmp1, l => { S with tmp1 := l }
  | .tmp2, l => { S with tmp2 := l }
  | .tmp3, l => { S with tmp3 := l }

private lemma update_stks (S : Stks) (k : SelK) (xs : List Alphabet) :
    Function.update S.toFun k xs = (S.set k xs).toFun := by
  funext k'
  cases k <;> cases k' <;> rfl

private def cleanCfg (l : MainL) (c : Ctrl) (S : SelK → List Alphabet) : selTM.Cfg :=
  ⟨some (.inl l), { ctrl := c, ret := l, ord := .eq, o1 := none, o2 := none }, S⟩

private def primCfg (p : SelPrim) (c : Ctrl) (ret : MainL) (ord : Ordering)
    (o1 o2 : Option Alphabet) (S : SelK → List Alphabet) : selTM.Cfg :=
  ⟨some (.inr p), { ctrl := c, ret := ret, ord := ord, o1 := o1, o2 := o2 }, S⟩

private def ReachesLe (a b : selTM.Cfg) (bound : ℕ) : Prop :=
  ∃ t, t ≤ bound ∧ (flip bind selTM.step)^[t] (some a) = some b

private lemma ReachesLe.refl (a : selTM.Cfg) : ReachesLe a a 0 :=
  ⟨0, le_rfl, rfl⟩

private lemma ReachesLe.step {a b : selTM.Cfg} (h : selTM.step a = some b) :
    ReachesLe a b 1 :=
  ⟨1, le_rfl, h⟩

private lemma ReachesLe.trans {a b d : selTM.Cfg} {m n : ℕ}
    (h1 : ReachesLe a b m) (h2 : ReachesLe b d n) : ReachesLe a d (m + n) := by
  rcases h1 with ⟨t1, ht1, he1⟩
  rcases h2 with ⟨t2, ht2, he2⟩
  refine ⟨t1 + t2, Nat.add_le_add ht1 ht2, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, he1, he2]

private lemma ReachesLe.mono {a b : selTM.Cfg} {m n : ℕ}
    (h : ReachesLe a b m) (hle : m ≤ n) : ReachesLe a b n := by
  rcases h with ⟨t, ht, he⟩
  exact ⟨t, le_trans ht hle, he⟩

private lemma run_drain (s : SelK) (ret : MainL) (c : Ctrl)
    (ord : Ordering) (o1 o2 : Option Alphabet) (S : SelK → List Alphabet) :
    ReachesLe (primCfg (.drain s) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update S s []))
      ((S s).length + 1) := by
  generalize hrem : S s = rem
  induction rem generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.drain s)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hrem, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, cleanCfg]
    rfl
  | cons x xs ih =>
    have hstep : selTM.step (primCfg (.drain s) c ret ord o1 o2 S) =
        some (primCfg (.drain s) c ret ord (some x) o2 (Function.update S s xs)) := by
      change some (TM2.stepAux (primStmt (.drain s)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hrem, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, primCfg]
      rfl
    have hrec := ih (some x) (Function.update S s xs) (by rw [Function.update_self])
    rw [Function.update_idem] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_move (src dst : SelK) (hne : src ≠ dst) (ret : MainL) (c : Ctrl)
    (ord : Ordering) (o1 o2 : Option Alphabet) (S : SelK → List Alphabet) :
    ReachesLe (primCfg (.move src dst) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)))
      ((S src).length + 1) := by
  generalize hrem : S src = rem
  induction rem generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.move src dst)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hrem, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append, cleanCfg]
    congr 1
    funext k
    by_cases hk : k = dst
    · subst hk; rw [Function.update_self, Function.update_of_ne hne.symm]
    · rw [Function.update_of_ne hk]
  | cons x xs ih =>
    have hstep : selTM.step (primCfg (.move src dst) c ret ord o1 o2 S) =
        some (primCfg (.move src dst) c ret ord (some x) o2
          (Function.update (Function.update S src xs) dst (x :: S dst))) := by
      change some (TM2.stepAux (primStmt (.move src dst)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hrem, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg]
      congr 2
      rw [Function.update_of_ne hne.symm]
    let S1 := Function.update (Function.update S src xs) dst (x :: S dst)
    have hrec := ih (some x) S1 (by dsimp only [S1]; rw [Function.update_of_ne hne, Function.update_self])
    have heq : Function.update (Function.update S1 src []) dst (xs.reverse ++ S1 dst) =
        Function.update (Function.update S src []) dst ((x :: xs).reverse ++ S dst) := by
      funext k
      dsimp only [S1]
      by_cases h1 : k = dst
      · subst h1; simp [List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_dup (src d1 d2 : SelK) (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet) (S : SelK → List Alphabet) :
    ReachesLe (primCfg (.dup src d1 d2) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update (Function.update S src []) d1
        ((S src).reverse ++ S d1)) d2 ((S src).reverse ++ S d2)))
      ((S src).length + 1) := by
  generalize hrem : S src = rem
  induction rem generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.dup src d1 d2)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hrem, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append, cleanCfg]
    congr 1
    funext k
    by_cases hk2 : k = d2
    · subst hk2; rw [Function.update_self, Function.update_of_ne h2.symm]
    · rw [Function.update_of_ne hk2]
      by_cases hk1 : k = d1
      · subst hk1; rw [Function.update_self, Function.update_of_ne h1.symm]
      · rw [Function.update_of_ne hk1]
  | cons x xs ih =>
    let S1 := Function.update (Function.update (Function.update S src xs) d1 (x :: S d1)) d2 (x :: S d2)
    have hstep : selTM.step (primCfg (.dup src d1 d2) c ret ord o1 o2 S) =
        some (primCfg (.dup src d1 d2) c ret ord (some x) o2 S1) := by
      change some (TM2.stepAux (primStmt (.dup src d1 d2)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hrem, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
      congr 1
      funext k
      by_cases hk2 : k = d2
      · subst hk2
        simp [Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h2.symm]
      · by_cases hk1 : k = d1
        · subst hk1
          simp [Function.update_of_ne hk2, Function.update_self, Function.update_of_ne h1.symm]
        · simp [Function.update_of_ne hk2, Function.update_of_ne hk1]
    have hrec := ih (some x) S1 (by
      dsimp only [S1]
      rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self])
    have heq : Function.update (Function.update (Function.update S1 src []) d1 (xs.reverse ++ S1 d1))
        d2 (xs.reverse ++ S1 d2) =
        Function.update (Function.update (Function.update S src []) d1 ((x :: xs).reverse ++ S d1))
        d2 ((x :: xs).reverse ++ S d2) := by
      funext k
      dsimp only [S1]
      by_cases hk2 : k = d2
      · subst hk2; simp [List.reverse_cons, List.append_assoc]
      · by_cases hk1 : k = d1
        · subst hk1; simp [hk2, List.reverse_cons, List.append_assoc]
        · by_cases hks : k = src
          · subst hks; simp [hk2, hk1]
          · simp [hk2, hk1, hks]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_skipUntil (d : Alphabet) (src : SelK) (ret : MainL) (c : Ctrl)
    (ord : Ordering) (o1 o2 : Option Alphabet) (S : SelK → List Alphabet)
    (pref rest : List Alphabet) (hno : d ∉ pref) (hs : S src = pref ++ d :: rest) :
    ReachesLe (primCfg (.skipUntil d src) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update S src rest))
      (pref.length + 1) := by
  induction pref generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.skipUntil d src)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hs, List.nil_append, List.head?_cons,
      List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true, cleanCfg]
    rfl
  | cons x xs ih =>
    have hxd : x ≠ d := fun h => hno (h ▸ List.mem_cons_self)
    have hno' : d ∉ xs := fun h => hno (List.mem_cons_of_mem x h)
    have hstep : selTM.step (primCfg (.skipUntil d src) c ret ord o1 o2 S) =
        some (primCfg (.skipUntil d src) c ret ord (some x) o2 (Function.update S src (xs ++ d :: rest))) := by
      change some (TM2.stepAux (primStmt (.skipUntil d src)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hs, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, primCfg]
      have hbeq : (some x == some d) = false := by simp [hxd]
      rw [hbeq]
      rfl
    have hrec := ih (some x) (Function.update S src (xs ++ d :: rest)) hno' (by rw [Function.update_self])
    rw [Function.update_idem] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_moveUntil (d : Alphabet) (src dst : SelK) (hne : src ≠ dst)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (pref rest : List Alphabet)
    (hno : d ∉ pref) (hs : S src = pref ++ d :: rest) :
    ReachesLe (primCfg (.moveUntil d src dst) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update S src rest) dst (pref.reverse ++ S dst)))
      (pref.length + 1) := by
  induction pref generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.moveUntil d src dst)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hs, List.nil_append, List.head?_cons,
      List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true,
      List.reverse_nil, List.nil_append, cleanCfg]
    congr 1
    funext k
    by_cases hk : k = dst
    · subst hk; rw [Function.update_self, Function.update_of_ne hne.symm]
    · rw [Function.update_of_ne hk]
  | cons x xs ih =>
    have hxd : x ≠ d := fun h => hno (h ▸ List.mem_cons_self)
    have hno' : d ∉ xs := fun h => hno (List.mem_cons_of_mem x h)
    let S1 := Function.update (Function.update S src (xs ++ d :: rest)) dst (x :: S dst)
    have hstep : selTM.step (primCfg (.moveUntil d src dst) c ret ord o1 o2 S) =
        some (primCfg (.moveUntil d src dst) c ret ord (some x) o2 S1) := by
      change some (TM2.stepAux (primStmt (.moveUntil d src dst)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hs, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, primCfg, S1]
      have hbeq : (some x == some d) = false := by simp [hxd]
      rw [hbeq]
      simp only [Bool.cond_false, Option.getD_some]
      congr 2
      rw [Function.update_of_ne hne.symm]
    have hrec := ih (some x) S1 hno' (by dsimp only [S1]; rw [Function.update_of_ne hne, Function.update_self])
    have heq : Function.update (Function.update S1 src rest) dst (xs.reverse ++ S1 dst) =
        Function.update (Function.update S src rest) dst ((x :: xs).reverse ++ S dst) := by
      funext k
      dsimp only [S1]
      by_cases h1 : k = dst
      · subst h1; simp [List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_moveUntilKeep (d : Alphabet) (src dst : SelK) (hne : src ≠ dst)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (pref rest : List Alphabet)
    (hno : d ∉ pref) (hs : S src = pref ++ d :: rest) :
    ReachesLe (primCfg (.moveUntilKeep d src dst) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update S src rest) dst ((pref ++ [d]).reverse ++ S dst)))
      (pref.length + 1) := by
  induction pref generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.moveUntilKeep d src dst)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hs, List.nil_append, List.head?_cons,
      List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, beq_self_eq_true,
      List.reverse_singleton, List.singleton_append, cleanCfg]
    congr 2
    rw [Function.update_of_ne hne.symm]
  | cons x xs ih =>
    have hxd : x ≠ d := fun h => hno (h ▸ List.mem_cons_self)
    have hno' : d ∉ xs := fun h => hno (List.mem_cons_of_mem x h)
    let S1 := Function.update (Function.update S src (xs ++ d :: rest)) dst (x :: S dst)
    have hstep : selTM.step (primCfg (.moveUntilKeep d src dst) c ret ord o1 o2 S) =
        some (primCfg (.moveUntilKeep d src dst) c ret ord (some x) o2 S1) := by
      change some (TM2.stepAux (primStmt (.moveUntilKeep d src dst)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hs, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
      have hbeq : (some x == some d) = false := by simp [hxd]
      rw [hbeq]
      simp only [Bool.cond_false]
      congr 2
      rw [Function.update_of_ne hne.symm]
    have hrec := ih (some x) S1 hno' (by dsimp only [S1]; rw [Function.update_of_ne hne, Function.update_self])
    have heq : Function.update (Function.update S1 src rest) dst ((xs ++ [d]).reverse ++ S1 dst) =
        Function.update (Function.update S src rest) dst (((x :: xs) ++ [d]).reverse ++ S dst) := by
      funext k
      dsimp only [S1]
      by_cases h1 : k = dst
      · subst h1; simp [List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = src
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_copyUntil (d : Alphabet) (src dst bak : SelK)
    (h1 : src ≠ dst) (h2 : src ≠ bak) (h12 : dst ≠ bak)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (pref rest : List Alphabet)
    (hno : d ∉ pref) (hs : S src = pref ++ d :: rest) :
    ReachesLe (primCfg (.copyUntil d src dst bak) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update (Function.update S src rest) dst
        (pref.reverse ++ S dst)) bak ((pref ++ [d]).reverse ++ S bak)))
      (pref.length + 1) := by
  induction pref generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.copyUntil d src dst bak)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hs, List.nil_append, List.head?_cons,
      List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, beq_self_eq_true,
      List.reverse_nil, List.reverse_singleton, List.singleton_append, cleanCfg]
    congr 1
    funext k
    by_cases hkb : k = bak
    · subst hkb; simp [Function.update_self, Function.update_of_ne h2.symm]
    · by_cases hkd : k = dst
      · subst hkd; simp [hkb, Function.update_of_ne h1.symm]
      · simp [hkb, hkd]
  | cons x xs ih =>
    have hxd : x ≠ d := fun h => hno (h ▸ List.mem_cons_self)
    have hno' : d ∉ xs := fun h => hno (List.mem_cons_of_mem x h)
    let S1 := Function.update (Function.update (Function.update S src (xs ++ d :: rest))
      dst (x :: S dst)) bak (x :: S bak)
    have hstep : selTM.step (primCfg (.copyUntil d src dst bak) c ret ord o1 o2 S) =
        some (primCfg (.copyUntil d src dst bak) c ret ord (some x) o2 S1) := by
      change some (TM2.stepAux (primStmt (.copyUntil d src dst bak)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hs, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
      have hbeq : (some x == some d) = false := by simp [hxd]
      rw [hbeq]
      simp only [Bool.cond_false]
      congr 1
      funext k
      by_cases hkb : k = bak
      · subst hkb; simp [Function.update_of_ne h12.symm, Function.update_of_ne h2.symm]
      · by_cases hkd : k = dst
        · subst hkd; simp [hkb, Function.update_of_ne h1.symm]
        · simp [hkb, hkd]
    have hrec := ih (some x) S1 hno' (by
      dsimp only [S1]; rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self])
    have heq : Function.update (Function.update (Function.update S1 src rest)
        dst (xs.reverse ++ S1 dst)) bak ((xs ++ [d]).reverse ++ S1 bak) =
        Function.update (Function.update (Function.update S src rest)
        dst ((x :: xs).reverse ++ S dst)) bak (((x :: xs) ++ [d]).reverse ++ S bak) := by
      funext k
      dsimp only [S1]
      by_cases hkb : k = bak
      · subst hkb; simp [List.reverse_cons, List.append_assoc]
      · by_cases hkd : k = dst
        · subst hkd; simp [hkb, List.reverse_cons, List.append_assoc]
        · by_cases hks : k = src
          · subst hks; simp [hkb, hkd]
          · simp [hkb, hkd, hks]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_popN (cnt cntBak src dst : SelK)
    (h12 : cnt ≠ cntBak) (h13 : cnt ≠ src) (h14 : cnt ≠ dst)
    (h23 : cntBak ≠ src) (h24 : cntBak ≠ dst) (h34 : src ≠ dst)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (pref rest : List Alphabet)
    (hcnt : (S cnt).length = pref.length) (hsrc : S src = pref ++ rest) :
    ReachesLe (primCfg (.popN cnt cntBak src dst) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update (Function.update (Function.update S cnt [])
        cntBak ((S cnt).reverse ++ S cntBak)) src rest) dst (pref.reverse ++ S dst)))
      (pref.length + 1) := by
  generalize hcs : S cnt = cs at hcnt ⊢
  induction cs generalizing pref S o1 o2 with
  | nil =>
    cases pref with
    | cons _ _ => simp at hcnt
    | nil =>
      apply ReachesLe.step
      change some (TM2.stepAux (primStmt (.popN cnt cntBak src dst)) _ S) = _
      congr 1
      simp only [primStmt, retFromPrim, TM2.stepAux, hcs, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append, cleanCfg]
      congr 1
      funext k
      by_cases k4 : k = dst
      · subst k4; simp [Function.update_of_ne h14.symm]
      · by_cases k3 : k = src
        · subst k3; simp [k4, hsrc, Function.update_of_ne h13.symm]
        · by_cases k2 : k = cntBak
          · subst k2; simp [k4, k3, Function.update_of_ne h12.symm]
          · simp [k4, k3, k2]
  | cons u us ih =>
    cases pref with
    | nil => simp at hcnt
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcnt
      let S1 := Function.update (Function.update (Function.update (Function.update S cnt us)
        cntBak (u :: S cntBak)) src (xs ++ rest)) dst (x :: S dst)
      have hstep : selTM.step (primCfg (.popN cnt cntBak src dst) c ret ord o1 o2 S) =
          some (primCfg (.popN cnt cntBak src dst) c ret ord (some u) (some x) S1) := by
        change some (TM2.stepAux (primStmt (.popN cnt cntBak src dst)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hcs, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
        have hsrc1 : Function.update (Function.update S cnt us) cntBak (u :: Function.update S cnt us cntBak) src = x :: (xs ++ rest) := by
          rw [Function.update_of_ne h23.symm, Function.update_of_ne h13.symm, hsrc]; rfl
        rw [hsrc1]
        simp only [List.head?_cons, List.tail_cons, Option.getD_some]
        congr 1
        funext k
        by_cases k4 : k = dst
        · subst k4; simp [Function.update_of_ne h34.symm, Function.update_of_ne h24.symm,
            Function.update_of_ne h14.symm]
        · by_cases k3 : k = src
          · subst k3; simp [k4]
          · by_cases k2 : k = cntBak
            · subst k2; simp [k4, k3, Function.update_of_ne h12.symm]
            · simp [k4, k3, k2]
      have hrec := ih (some u) (some x) S1 xs
        (by dsimp only [S1]; rw [Function.update_of_ne h34, Function.update_self])
        (by dsimp only [S1]; rw [Function.update_of_ne h14, Function.update_of_ne h13,
          Function.update_of_ne h12, Function.update_self])
        hcnt
      have heq : Function.update (Function.update (Function.update (Function.update S1 cnt [])
          cntBak (us.reverse ++ S1 cntBak)) src rest) dst (xs.reverse ++ S1 dst) =
          Function.update (Function.update (Function.update (Function.update S cnt [])
          cntBak ((u :: us).reverse ++ S cntBak)) src rest) dst ((x :: xs).reverse ++ S dst) := by
        funext k
        dsimp only [S1]
        by_cases k4 : k = dst
        · subst k4; simp [List.reverse_cons, List.append_assoc]
        · by_cases k3 : k = src
          · subst k3; simp [k4]
          · by_cases k2 : k = cntBak
            · subst k2; simp [k4, k3, List.reverse_cons, List.append_assoc]
            · by_cases k1 : k = cnt
              · subst k1; simp [k4, k3, k2]
              · simp [k4, k3, k2, k1]
      rw [heq] at hrec
      exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_eqRestore (s1 s2 b1 b2 : SelK)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (hlen : (S b1).length = (S b2).length) :
    ReachesLe (primCfg (.eqRestore s1 s2 b1 b2) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update (Function.update (Function.update S b1 [])
        b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2)))
      ((S b1).length + 1) := by
  generalize hb1 : S b1 = l1 at hlen ⊢
  generalize hb2 : S b2 = l2 at hlen ⊢
  induction l1 generalizing l2 S o1 o2 with
  | nil =>
    cases l2 with
    | cons _ _ => simp at hlen
    | nil =>
      apply ReachesLe.step
      change some (TM2.stepAux (primStmt (.eqRestore s1 s2 b1 b2)) _ S) = _
      congr 1
      simp only [primStmt, retFromPrim, TM2.stepAux, hb1, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append, cleanCfg]
      congr 1
      funext k
      by_cases k2 : k = s2
      · subst k2; simp [Function.update_of_ne h23]
      · by_cases k1 : k = s1
        · subst k1; simp [k2, Function.update_of_ne h13]
        · by_cases k4 : k = b2
          · subst k4; simp [k2, k1, hb2, Function.update_of_ne h34.symm]
          · simp [k2, k1, k4]
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      let S1 := Function.update (Function.update (Function.update (Function.update S b1 xs)
        b2 ys) s1 (x :: S s1)) s2 (y :: S s2)
      have hstep : selTM.step (primCfg (.eqRestore s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) c ret ord (some x) (some y) S1) := by
        change some (TM2.stepAux (primStmt (.eqRestore s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hb1, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
        have hb2' : Function.update (Function.update S b1 xs) s1 (x :: Function.update S b1 xs s1) b2 = y :: ys := by
          rw [Function.update_of_ne h14.symm, Function.update_of_ne h34.symm, hb2]
        rw [hb2']
        simp only [List.head?_cons, List.tail_cons, Option.getD_some]
        congr 1
        funext k
        by_cases k2 : k = s2
        · subst k2; simp [Function.update_of_ne h24, Function.update_of_ne h12.symm,
            Function.update_of_ne h23]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, Function.update_of_ne h14, Function.update_of_ne h13]
          · by_cases k4 : k = b2
            · subst k4; simp [k2, k1]
            · simp [k2, k1, k4]
      have hrec := ih (some x) (some y) S1
        (by dsimp only [S1]; rw [Function.update_of_ne h23.symm, Function.update_of_ne h13.symm,
          Function.update_of_ne h34, Function.update_self])
        ys
        (by dsimp only [S1]; rw [Function.update_of_ne h24.symm, Function.update_of_ne h14.symm,
          Function.update_self])
        hlen
      have heq : Function.update (Function.update (Function.update (Function.update S1 b1 [])
          b2 []) s1 (xs.reverse ++ S1 s1)) s2 (ys.reverse ++ S1 s2) =
          Function.update (Function.update (Function.update (Function.update S b1 [])
          b2 []) s1 ((x :: xs).reverse ++ S s1)) s2 ((y :: ys).reverse ++ S s2) := by
        funext k
        dsimp only [S1]
        by_cases k2 : k = s2
        · subst k2; simp [List.reverse_cons, List.append_assoc]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, List.reverse_cons, List.append_assoc]
          · by_cases k4 : k = b2
            · subst k4; simp [k2, k1]
            · by_cases k3 : k = b1
              · subst k3; simp [k2, k1, k4]
              · simp [k2, k1, k4, k3]
      rw [heq] at hrec
      exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_eqScan_aux (s1 s2 b1 b2 : SelK)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (hlen : (S b1).length = (S b2).length) :
    ReachesLe (primCfg (.eqScan s1 s2 b1 b2) c ret ord o1 o2 S)
      (cleanCfg ret { c with flag := c.flag && decide (S s1 = S s2) }
        (Function.update (Function.update (Function.update (Function.update S b1 [])
          b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2)))
      (min (S s1).length (S s2).length + (min (S s1).length (S s2).length + (S b1).length) + 2) := by
  generalize hs1 : S s1 = l1
  generalize hs2 : S s2 = l2
  induction l1 generalizing l2 c o1 o2 S with
  | nil =>
    cases l2 with
    | nil =>
      have hstep : selTM.step (primCfg (.eqScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) c ret ord none none S) := by
        change some (TM2.stepAux (primStmt (.eqScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, primCfg]
        have hs2' : Function.update S s1 [] s2 = [] := by rw [Function.update_of_ne h12.symm, hs2]
        rw [hs2']
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
        congr 1
        funext k
        by_cases k2 : k = s2
        · subst k2; simp [hs2]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, hs1]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret c ord none none S hlen
      rw [hs1, hs2] at hrest
      have hflag : { c with flag := c.flag && decide ([] = ([] : List Alphabet)) } = c := by
        cases c; simp
      rw [hflag]
      exact (ReachesLe.step hstep |>.trans hrest).mono (by
        change 1 + ((S b1).length + 1) ≤ min 0 0 + (min 0 0 + (S b1).length) + 2; omega)
    | cons y ys =>
      have hstep : selTM.step (primCfg (.eqScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) { c with flag := false } ret ord none (some y) S) := by
        change some (TM2.stepAux (primStmt (.eqScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, primCfg]
        have hs2' : Function.update S s1 [] s2 = y :: ys := by rw [Function.update_of_ne h12.symm, hs2]
        rw [hs2']
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 1
        funext k
        by_cases k2 : k = s2
        · subst k2; simp [hs2]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, hs1]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
        { c with flag := false } ord none (some y) S hlen
      rw [hs1, hs2] at hrest
      simp only [List.nil_eq, reduceCtorEq, decide_false, Bool.and_false]
      exact (ReachesLe.step hstep |>.trans hrest).mono (by
        change 1 + ((S b1).length + 1) ≤ min 0 (y :: ys).length + (min 0 (y :: ys).length + (S b1).length) + 2; omega)
  | cons x xs ih =>
    cases l2 with
    | nil =>
      have hstep : selTM.step (primCfg (.eqScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) { c with flag := false } ret ord (some x) none S) := by
        change some (TM2.stepAux (primStmt (.eqScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg]
        have hs2' : Function.update S s1 xs s2 = [] := by rw [Function.update_of_ne h12.symm, hs2]
        rw [hs2']
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
        congr 1
        funext k
        by_cases k1 : k = s1
        · subst k1; simp [hs1, Function.update_of_ne h12]
        · by_cases k2 : k = s2
          · subst k2; simp [k1, hs2]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
        { c with flag := false } ord (some x) none S hlen
      rw [hs1, hs2] at hrest
      simp only [reduceCtorEq, decide_false, Bool.and_false]
      exact (ReachesLe.step hstep |>.trans hrest).mono (by
        change 1 + ((S b1).length + 1) ≤ min (x :: xs).length 0 + (min (x :: xs).length 0 + (S b1).length) + 2; omega)
    | cons y ys =>
      let S1 := Function.update (Function.update (Function.update (Function.update S s1 xs)
        s2 ys) b1 (x :: S b1)) b2 (y :: S b2)
      let c1 := { c with flag := c.flag && (some x == some y) }
      have hstep : selTM.step (primCfg (.eqScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqScan s1 s2 b1 b2) c1 ret ord (some x) (some y) S1) := by
        change some (TM2.stepAux (primStmt (.eqScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1, c1]
        have hs2' : Function.update S s1 xs s2 = y :: ys := by rw [Function.update_of_ne h12.symm, hs2]
        rw [hs2']
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 1
        funext k
        by_cases k4 : k = b2
        · subst k4; simp [Function.update_of_ne h34.symm, Function.update_of_ne h24.symm,
            Function.update_of_ne h14.symm]
        · by_cases k3 : k = b1
          · subst k3; simp [k4, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
          · simp [k4, k3]
      have hlen1 : (S1 b1).length = (S1 b2).length := by
        dsimp only [S1]
        rw [Function.update_of_ne h34, Function.update_self, Function.update_self]
        simp [hlen]
      have hrec := ih c1 (some x) (some y) S1 hlen1
        (by dsimp only [S1]; rw [Function.update_of_ne h14, Function.update_of_ne h13,
          Function.update_of_ne h12, Function.update_self])
        ys
        (by dsimp only [S1]; rw [Function.update_of_ne h24, Function.update_of_ne h23,
          Function.update_self])
      have hflag : { c1 with flag := c1.flag && decide (xs = ys) } =
          { c with flag := c.flag && decide (x :: xs = y :: ys) } := by
        dsimp only [c1]
        congr 1
        cases c.flag <;> by_cases hxy : x = y <;> by_cases hxs : xs = ys <;> simp [hxy, hxs]
      have hstk : Function.update (Function.update (Function.update (Function.update S1 b1 [])
          b2 []) s1 ((S1 b1).reverse ++ xs)) s2 ((S1 b2).reverse ++ ys) =
          Function.update (Function.update (Function.update (Function.update S b1 [])
          b2 []) s1 ((S b1).reverse ++ x :: xs)) s2 ((S b2).reverse ++ y :: ys) := by
        funext k
        dsimp only [S1]
        by_cases k2 : k = s2
        · subst k2; simp [List.reverse_cons, List.append_assoc]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, h34, List.reverse_cons, List.append_assoc]
          · by_cases k4 : k = b2
            · subst k4; simp [k2, k1]
            · by_cases k3 : k = b1
              · subst k3; simp [k2, k1, k4]
              · simp [k2, k1, k4, k3]
      rw [hflag, hstk] at hrec
      have hb1_len : (S1 b1).length = (S b1).length + 1 := by
        dsimp only [S1]; rw [Function.update_of_ne h34, Function.update_self]; simp
      rw [hb1_len] at hrec
      exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_eqScan (s1 s2 b1 b2 : SelK)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (hb1 : S b1 = []) (hb2 : S b2 = []) :
    ReachesLe (primCfg (.eqScan s1 s2 b1 b2) { c with flag := true } ret ord o1 o2 S)
      (cleanCfg ret { c with flag := decide (S s1 = S s2) } S)
      (2 * min (S s1).length (S s2).length + 2) := by
  have h := run_eqScan_aux s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
    { c with flag := true } ord o1 o2 S (by rw [hb1, hb2])
  have hstk : Function.update (Function.update (Function.update (Function.update S b1 [])
      b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2) = S := by
    funext k
    by_cases k2 : k = s2
    · subst k2; simp [hb2]
    · by_cases k1 : k = s1
      · subst k1; simp [k2, hb1]
      · by_cases k4 : k = b2
        · subst k4; simp [k2, k1, hb2]
        · by_cases k3 : k = b1
          · subst k3; simp [k2, k1, k4, hb1]
          · simp [k2, k1, k4, k3]
  rw [hstk, hb1] at h
  simp only [Bool.true_and, List.length_nil, Nat.add_zero] at h
  exact h.mono (by omega)

private lemma run_ltScan_aux (s1 s2 b1 b2 : SelK)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (hlen : (S b1).length = (S b2).length)
    (bs1 bs2 : List Bool) (hs1 : S s1 = bs1.map .bit) (hs2 : S s2 = bs2.map .bit) :
    ReachesLe (primCfg (.ltScan s1 s2 b1 b2) c ret ord o1 o2 S)
      (cleanCfg ret { c with flag := (cmpBits bs1 bs2 ord == .lt) }
        (Function.update (Function.update (Function.update (Function.update S b1 [])
          b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2)))
      (min bs1.length bs2.length + (min bs1.length bs2.length + (S b1).length) + 2) := by
  induction bs1 generalizing bs2 ord o1 o2 S with
  | nil =>
    cases bs2 with
    | nil =>
      have hstep : selTM.step (primCfg (.ltScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) { c with flag := (ord == .lt) } ret ord none none S) := by
        change some (TM2.stepAux (primStmt (.ltScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.map_nil, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, primCfg]
        have hs2' : Function.update S s1 [] s2 = [] := by
          rw [Function.update_of_ne h12.symm, hs2]; rfl
        rw [hs2']
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
        congr 1
        funext k
        by_cases k2 : k = s2
        · subst k2; simp [hs2]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, hs1]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
        { c with flag := (ord == .lt) } ord none none S hlen
      exact (ReachesLe.step hstep |>.trans hrest).mono (by simp; omega)
    | cons y ys =>
      have hstep : selTM.step (primCfg (.ltScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) { c with flag := true } ret ord none (some (.bit y)) S) := by
        change some (TM2.stepAux (primStmt (.ltScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.map_nil, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, primCfg]
        have hs2' : Function.update S s1 [] s2 = .bit y :: ys.map .bit := by
          rw [Function.update_of_ne h12.symm, hs2]; rfl
        rw [hs2']
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 1
        funext k
        by_cases k2 : k = s2
        · subst k2; simp [hs2]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, hs1]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
        { c with flag := true } ord none (some (.bit y)) S hlen
      exact (ReachesLe.step hstep |>.trans hrest).mono (by simp; omega)
  | cons x xs ih =>
    cases bs2 with
    | nil =>
      have hstep : selTM.step (primCfg (.ltScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.eqRestore s1 s2 b1 b2) { c with flag := false } ret ord (some (.bit x)) none S) := by
        change some (TM2.stepAux (primStmt (.ltScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.map_cons, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg]
        have hs2' : Function.update S s1 (xs.map .bit) s2 = [] := by
          rw [Function.update_of_ne h12.symm, hs2]; rfl
        rw [hs2']
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
        congr 1
        funext k
        by_cases k1 : k = s1
        · subst k1; simp [hs1, Function.update_of_ne h12]
        · by_cases k2 : k = s2
          · subst k2; simp [k1, hs2]
          · simp [k1, k2]
      have hrest := run_eqRestore s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret
        { c with flag := false } ord (some (.bit x)) none S hlen
      exact (ReachesLe.step hstep |>.trans hrest).mono (by simp; omega)
    | cons y ys =>
      let S1 := Function.update (Function.update (Function.update (Function.update S s1 (xs.map .bit))
        s2 (ys.map .bit)) b1 (.bit x :: S b1)) b2 (.bit y :: S b2)
      let ord1 := stepOrd ord (.bit x) (.bit y)
      have hstep : selTM.step (primCfg (.ltScan s1 s2 b1 b2) c ret ord o1 o2 S) =
          some (primCfg (.ltScan s1 s2 b1 b2) c ret ord1 (some (.bit x)) (some (.bit y)) S1) := by
        change some (TM2.stepAux (primStmt (.ltScan s1 s2 b1 b2)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hs1, List.map_cons, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1, ord1]
        have hs2' : Function.update S s1 (xs.map .bit) s2 = .bit y :: ys.map .bit := by
          rw [Function.update_of_ne h12.symm, hs2]; rfl
        rw [hs2']
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 1
        funext k
        by_cases k4 : k = b2
        · subst k4; simp [Function.update_of_ne h34.symm, Function.update_of_ne h24.symm,
            Function.update_of_ne h14.symm]
        · by_cases k3 : k = b1
          · subst k3; simp [k4, Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
          · simp [k4, k3]
      have hlen1 : (S1 b1).length = (S1 b2).length := by
        dsimp only [S1]
        rw [Function.update_of_ne h34, Function.update_self, Function.update_self]
        simp [hlen]
      have hrec := ih ord1 (some (.bit x)) (some (.bit y)) S1 hlen1 ys
        (by dsimp only [S1]; rw [Function.update_of_ne h14, Function.update_of_ne h13,
          Function.update_of_ne h12, Function.update_self])
        (by dsimp only [S1]; rw [Function.update_of_ne h24, Function.update_of_ne h23,
          Function.update_self])
      have hord_eq : cmpBits (x :: xs) (y :: ys) ord = cmpBits xs ys ord1 := by
        cases x <;> cases y <;> rfl
      have hstk : Function.update (Function.update (Function.update (Function.update S1 b1 [])
          b2 []) s1 ((S1 b1).reverse ++ S1 s1)) s2 ((S1 b2).reverse ++ S1 s2) =
          Function.update (Function.update (Function.update (Function.update S b1 [])
          b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2) := by
        funext k
        dsimp only [S1]
        by_cases k2 : k = s2
        · subst k2; simp [h24, h23, hs2, List.reverse_cons, List.append_assoc]
        · by_cases k1 : k = s1
          · subst k1; simp [k2, h14, h13, h34, hs1, List.reverse_cons, List.append_assoc]
          · by_cases k4 : k = b2
            · subst k4; simp [k2, k1]
            · by_cases k3 : k = b1
              · subst k3; simp [k2, k1, k4]
              · simp [k2, k1, k4, k3]
      rw [← hord_eq, hstk] at hrec
      have hb1_len : (S1 b1).length = (S b1).length + 1 := by
        dsimp only [S1]; rw [Function.update_of_ne h34, Function.update_self]; simp
      rw [hb1_len] at hrec
      exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_ltScan (s1 s2 b1 b2 : SelK)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (ret : MainL) (c : Ctrl) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (hb1 : S b1 = []) (hb2 : S b2 = [])
    (a b : ℕ) (hs1 : S s1 = natBits a) (hs2 : S s2 = natBits b) :
    ReachesLe (primCfg (.ltScan s1 s2 b1 b2) c ret .eq o1 o2 S)
      (cleanCfg ret { c with flag := decide (a < b) } S)
      (2 * min (natBits a).length (natBits b).length + 2) := by
  have h := run_ltScan_aux s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret c .eq o1 o2 S
    (by rw [hb1, hb2]) (Computability.encodeNat a) (Computability.encodeNat b) hs1 hs2
  have hstk : Function.update (Function.update (Function.update (Function.update S b1 [])
      b2 []) s1 ((S b1).reverse ++ S s1)) s2 ((S b2).reverse ++ S s2) = S := by
    funext k
    by_cases k2 : k = s2
    · subst k2; simp [hb2]
    · by_cases k1 : k = s1
      · subst k1; simp [k2, hb1]
      · by_cases k4 : k = b2
        · subst k4; simp [k2, k1, hb2]
        · by_cases k3 : k = b1
          · subst k3; simp [k2, k1, k4, hb1]
          · simp [k2, k1, k4, k3]
  rw [hstk, hb1, cmpBits_encodeNat_lt] at h
  exact h.mono (by simp [natBits]; omega)

private lemma run_b2uRev (bin tmp un : SelK) (h12 : bin ≠ tmp)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) :
    ReachesLe (primCfg (.b2uRev bin tmp un) c ret ord o1 o2 S)
      (primCfg (.b2uDec bin tmp un) c ret ord none o2
        (Function.update (Function.update S tmp []) bin ((S tmp).reverse ++ S bin)))
      ((S tmp).length + 1) := by
  generalize hrem : S tmp = rem
  induction rem generalizing S o1 with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.b2uRev bin tmp un)) _ S) = _
    congr 1
    simp only [primStmt, TM2.stepAux, hrem, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, List.reverse_nil, List.nil_append, primCfg]
    congr 1
    funext k
    by_cases hk : k = bin
    · subst hk; rw [Function.update_self, Function.update_of_ne h12]
    · rw [Function.update_of_ne hk]
  | cons x xs ih =>
    let S1 := Function.update (Function.update S tmp xs) bin (x :: S bin)
    have hstep : selTM.step (primCfg (.b2uRev bin tmp un) c ret ord o1 o2 S) =
        some (primCfg (.b2uRev bin tmp un) c ret ord (some x) o2 S1) := by
      change some (TM2.stepAux (primStmt (.b2uRev bin tmp un)) _ S) = _
      congr 1
      simp only [primStmt, TM2.stepAux, hrem, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, primCfg, S1]
      congr 2
      rw [Function.update_of_ne h12]
    have hrec := ih (some x) S1 (by dsimp only [S1]; rw [Function.update_of_ne h12.symm, Function.update_self])
    have heq : Function.update (Function.update S1 tmp []) bin (xs.reverse ++ S1 bin) =
        Function.update (Function.update S tmp []) bin ((x :: xs).reverse ++ S bin) := by
      funext k
      dsimp only [S1]
      by_cases k1 : k = bin
      · subst k1; simp [List.reverse_cons, List.append_assoc]
      · by_cases k2 : k = tmp
        · subst k2; simp [k1]
        · simp [k1, k2]
    rw [heq] at hrec
    exact (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)

private lemma run_b2uDec_step (bin tmp un : SelK) (h12 : bin ≠ tmp) (h13 : bin ≠ un) (h23 : tmp ≠ un)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (bs : List Bool) (htrue : true ∈ bs)
    (hbin : S bin = bs.map .bit) :
    ∃ o2', ReachesLe (primCfg (.b2uDec bin tmp un) c ret ord o1 o2 S)
      (primCfg (.b2uDec bin tmp un) c ret ord none o2'
        (Function.update (Function.update (Function.update S bin ((S tmp).reverse ++ (predBits bs).map .bit))
          tmp []) un (.blank :: S un)))
      (2 * bs.length + (S tmp).length + 2) := by
  induction bs generalizing S o1 o2 with
  | nil => simp at htrue
  | cons b bs ih =>
    cases b with
    | false =>
      have htrue' : true ∈ bs := by simpa using htrue
      let S1 := Function.update (Function.update S bin (bs.map .bit)) tmp (.bit true :: S tmp)
      have hstep : selTM.step (primCfg (.b2uDec bin tmp un) c ret ord o1 o2 S) =
          some (primCfg (.b2uDec bin tmp un) c ret ord (some (.bit false)) o2 S1) := by
        change some (TM2.stepAux (primStmt (.b2uDec bin tmp un)) _ S) = _
        congr 1
        simp only [primStmt, TM2.stepAux, hbin, List.map_cons, List.head?_cons, List.tail_cons,
          beq_self_eq_true, Bool.cond_true, primCfg, S1]
        congr 2
        rw [Function.update_of_ne h12.symm]
      obtain ⟨o2', hrec⟩ := ih (some (.bit false)) o2 S1 htrue'
        (by dsimp only [S1]; rw [Function.update_of_ne h12, Function.update_self])
      have heq : Function.update (Function.update (Function.update S1 bin
          ((S1 tmp).reverse ++ (predBits bs).map .bit)) tmp []) un (.blank :: S1 un) =
          Function.update (Function.update (Function.update S bin
          ((S tmp).reverse ++ (predBits (false :: bs)).map .bit)) tmp []) un (.blank :: S un) := by
        funext k
        dsimp only [S1, predBits]
        by_cases k3 : k = un
        · subst k3; simp [Function.update_of_ne h23.symm, Function.update_of_ne h13.symm]
        · by_cases k2 : k = tmp
          · subst k2; simp [k3]
          · by_cases k1 : k = bin
            · subst k1; simp [k3, k2, List.reverse_cons, List.append_assoc]
            · simp [k3, k2, k1]
      rw [heq] at hrec
      have htmp1 : (S1 tmp).length = (S tmp).length + 1 := by
        dsimp only [S1]; rw [Function.update_self]; simp
      rw [htmp1] at hrec
      exact ⟨o2', (ReachesLe.step hstep |>.trans hrec).mono (by simp; omega)⟩
    | true =>
      cases bs with
      | nil =>
        let S1 := Function.update (Function.update S bin []) un (.blank :: S un)
        have hstep : selTM.step (primCfg (.b2uDec bin tmp un) c ret ord o1 o2 S) =
            some (primCfg (.b2uRev bin tmp un) c ret ord (some (.bit true)) none S1) := by
          change some (TM2.stepAux (primStmt (.b2uDec bin tmp un)) _ S) = _
          congr 1
          simp only [primStmt, TM2.stepAux, hbin, List.map_cons, List.map_nil, List.head?_cons,
            List.tail_cons, beq_self_eq_true, Bool.cond_true, Function.update_self,
            List.head?_nil, Option.isSome_none, Bool.cond_false, primCfg, S1]
          have hne_bf : (some (Computability.Γ'.bit true) == some (Computability.Γ'.bit false)) = false := by decide
          rw [hne_bf]
          simp only [Bool.cond_false]
          congr 2
          rw [Function.update_of_ne h13.symm]
        have hrev := run_b2uRev bin tmp un h12 ret c ord (some (.bit true)) none S1
        have heq : Function.update (Function.update S1 tmp []) bin ((S1 tmp).reverse ++ S1 bin) =
            Function.update (Function.update (Function.update S bin
              ((S tmp).reverse ++ (predBits [true]).map .bit)) tmp []) un (.blank :: S un) := by
          funext k
          dsimp only [S1, predBits]
          by_cases k3 : k = un
          · subst k3; simp [h13.symm, h23.symm]
          · by_cases k1 : k = bin
            · subst k1; simp [k3, h12, h12.symm, h23]
            · by_cases k2 : k = tmp
              · subst k2; simp [k3, k1]
              · simp [k3, k1, k2]
        have htmp1 : (S1 tmp).length = (S tmp).length := by
          dsimp only [S1]; rw [Function.update_of_ne h23, Function.update_of_ne h12.symm]
        rw [heq, htmp1] at hrev
        exact ⟨none, (ReachesLe.step hstep |>.trans hrev).mono (by simp; omega)⟩
      | cons b2 bs2 =>
        let S1 := Function.update (Function.update (Function.update S bin ((b2 :: bs2).map .bit))
          un (.blank :: S un)) tmp (.bit false :: S tmp)
        have hstep : selTM.step (primCfg (.b2uDec bin tmp un) c ret ord o1 o2 S) =
            some (primCfg (.b2uRev bin tmp un) c ret ord (some (.bit true)) (some (.bit b2)) S1) := by
          change some (TM2.stepAux (primStmt (.b2uDec bin tmp un)) _ S) = _
          congr 1
          simp only [primStmt, TM2.stepAux, hbin, List.map_cons, List.head?_cons, List.tail_cons,
            primCfg, S1]
          have hne_bf : (some (Computability.Γ'.bit true) == some (Computability.Γ'.bit false)) = false := by decide
          rw [hne_bf]
          simp only [Bool.cond_false, beq_self_eq_true, Bool.cond_true, Function.update_self,
            List.head?_cons, Option.isSome_some]
          congr 1
          funext k
          by_cases k2 : k = tmp
          · subst k2; simp [Function.update_of_ne h23, Function.update_of_ne h12.symm]
          · by_cases k3 : k = un
            · subst k3; simp [k2, Function.update_of_ne h13.symm]
            · simp [k2, k3]
        have hrev := run_b2uRev bin tmp un h12 ret c ord (some (.bit true)) (some (.bit b2)) S1
        have heq : Function.update (Function.update S1 tmp []) bin ((S1 tmp).reverse ++ S1 bin) =
            Function.update (Function.update (Function.update S bin
              ((S tmp).reverse ++ (predBits (true :: b2 :: bs2)).map .bit)) tmp []) un (.blank :: S un) := by
          funext k
          dsimp only [S1, predBits]
          by_cases k3 : k = un
          · subst k3; simp [h13.symm, h23.symm]
          · by_cases k1 : k = bin
            · subst k1; simp [k3, h12, List.reverse_cons, List.append_assoc]
            · by_cases k2 : k = tmp
              · subst k2; simp [k3, k1]
              · simp [k3, k1, k2]
        have htmp1 : (S1 tmp).length = (S tmp).length + 1 := by
          dsimp only [S1]; rw [Function.update_self]; simp
        rw [heq, htmp1] at hrev
        exact ⟨some (.bit b2), (ReachesLe.step hstep |>.trans hrev).mono (by simp; omega)⟩

private lemma true_mem_encodeNat_succ (n : ℕ) : true ∈ Computability.encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : k + k + 1 = 2 * k + 1 := by omega
      rw [h1, encodeNat_bits_bit1]
      exact List.mem_cons_self
    · subst hk
      have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, encodeNat_bits_bit0 (by omega)]
      exact List.mem_cons_of_mem false (ih k (by omega))

private lemma length_encodeNat_mono {a b : ℕ} (h : a ≤ b) :
    (Computability.encodeNat a).length ≤ (Computability.encodeNat b).length := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    cases a with
    | zero => simp [encodeNat_bits_zero]
    | succ a' =>
      have hb : 0 < b := by omega
      have ha_lt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le : (a' + 1) / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hrec := ih ((a' + 1) / 2) ha_lt hdiv_le
      have ha_len : (Computability.encodeNat (a' + 1)).length =
          (Computability.encodeNat ((a' + 1) / 2)).length + 1 := by
        rcases Nat.even_or_odd (a' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hkpos : 0 < k := by omega
          have h1 : a' + 1 = 2 * k := by omega
          have h2 : (a' + 1) / 2 = k := by omega
          rw [h2, h1, encodeNat_bits_bit0 hkpos]; simp
        · have h1 : a' + 1 = 2 * k + 1 := by omega
          have h2 : (a' + 1) / 2 = k := by omega
          rw [h2, h1, encodeNat_bits_bit1]; simp
      have hb_len : (Computability.encodeNat b).length =
          (Computability.encodeNat (b / 2)).length + 1 := by
        rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hkpos : 0 < k := by omega
          have h1 : b = 2 * k := by omega
          have h2 : b / 2 = k := by omega
          rw [h2, h1, encodeNat_bits_bit0 hkpos]; simp
        · have h1 : b = 2 * k + 1 := by omega
          have h2 : b / 2 = k := by omega
          rw [h2, h1, encodeNat_bits_bit1]; simp
      omega

private lemma run_b2u (bin tmp un : SelK) (h12 : bin ≠ tmp) (h13 : bin ≠ un) (h23 : tmp ≠ un)
    (ret : MainL) (c : Ctrl) (ord : Ordering) (o1 o2 : Option Alphabet)
    (S : SelK → List Alphabet) (n : ℕ) (hbin : S bin = natBits n) (htmp : S tmp = []) :
    ReachesLe (primCfg (.b2uDec bin tmp un) c ret ord o1 o2 S)
      (cleanCfg ret c (Function.update (Function.update S bin []) un (List.replicate n .blank ++ S un)))
      (n * (2 * (natBits n).length + 2) + 1) := by
  induction n generalizing S o1 o2 with
  | zero =>
    apply ReachesLe.step
    change some (TM2.stepAux (primStmt (.b2uDec bin tmp un)) _ S) = _
    congr 1
    simp only [primStmt, retFromPrim, TM2.stepAux, hbin, natBits, encodeNat_bits_zero,
      List.map_nil, List.head?_nil, List.tail_nil, List.replicate_zero, List.nil_append, cleanCfg]
    have hf1 : (none == some (Computability.Γ'.bit false)) = false := rfl
    have hf2 : (none == some (Computability.Γ'.bit true)) = false := rfl
    rw [hf1, hf2]
    simp only [Bool.cond_false]
    congr 1
    funext k
    by_cases k3 : k = un
    · subst k3; rw [Function.update_self, Function.update_of_ne h13.symm]
    · rw [Function.update_of_ne k3]
  | succ n ih =>
    obtain ⟨o2', hstep⟩ := run_b2uDec_step bin tmp un h12 h13 h23 ret c ord o1 o2 S
      (Computability.encodeNat (n + 1)) (true_mem_encodeNat_succ n) hbin
    rw [htmp, List.reverse_nil, List.nil_append, predBits_encodeNat_succ] at hstep
    let S1 := Function.update (Function.update (Function.update S bin (natBits n)) tmp [])
      un (.blank :: S un)
    have hrec := ih none o2' S1
      (by dsimp only [S1]; rw [Function.update_of_ne h13, Function.update_of_ne h12, Function.update_self])
      (by dsimp only [S1]; rw [Function.update_of_ne h23, Function.update_self])
    have heq : Function.update (Function.update S1 bin []) un (List.replicate n .blank ++ S1 un) =
        Function.update (Function.update S bin []) un (List.replicate (n + 1) .blank ++ S un) := by
      funext k
      dsimp only [S1]
      by_cases k3 : k = un
      · subst k3
        simp only [Function.update_self]
        rw [List.replicate_succ']
        simp [List.append_assoc]
      · by_cases k1 : k = bin
        · subst k1; simp [k3]
        · by_cases k2 : k = tmp
          · subst k2; simp [k3, k1, htmp]
          · simp [k3, k1, k2]
    rw [heq] at hrec
    have hlen_le : (natBits n).length ≤ (natBits (n + 1)).length := by
      simp only [natBits, List.length_map]
      exact length_encodeNat_mono (by omega)
    have hmul_le : n * (2 * (natBits n).length + 2) ≤ n * (2 * (natBits (n + 1)).length + 2) :=
      Nat.mul_le_mul_left n (by omega)
    refine (hstep.trans hrec).mono ?_
    simp only [List.length_nil, Nat.add_zero]
    have hlen_eq : (Computability.encodeNat (n + 1)).length = (natBits (n + 1)).length := by
      simp [natBits]
    rw [hlen_eq]
    have hring : (n + 1) * (2 * (natBits (n + 1)).length + 2) + 1 =
        (2 * (natBits (n + 1)).length + 2) + (n * (2 * (natBits (n + 1)).length + 2) + 1) := by ring
    omega

/-! ### Part 4: High-Level Call Helpers and Phase-by-Phase Correctness of `selTM` -/

private abbrev scfg (l : MainL) (c : Ctrl) (S : Stks) : selTM.Cfg :=
  cleanCfg l c S.toFun

private lemma call_drain {l ret : MainL} {s : SelK}
    (hm : mainStmt l = callPrim (.drain s) ret) (c : Ctrl) (S : Stks) :
    ReachesLe (scfg l c S) (scfg ret c (S.set s [])) ((S.toFun s).length + 2) := by
  have h1 : selTM.step (scfg l c S) = some (primCfg (.drain s) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have h2 := run_drain s ret c .eq none none S.toFun
  rw [update_stks] at h2
  exact (ReachesLe.step h1 |>.trans h2).mono (by omega)

private lemma call_drain_with {l ret : MainL} {s : SelK} {f : Ctrl → Ctrl}
    (hm : mainStmt l = callPrimWith f (.drain s) ret) (c : Ctrl) (S : Stks) :
    ReachesLe (scfg l c S) (scfg ret (f c) (S.set s [])) ((S.toFun s).length + 2) := by
  have h1 : selTM.step (scfg l c S) = some (primCfg (.drain s) (f c) ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have h2 := run_drain s ret (f c) .eq none none S.toFun
  rw [update_stks] at h2
  exact (ReachesLe.step h1 |>.trans h2).mono (by omega)

private lemma call_move {l ret : MainL} {src dst : SelK} (hne : src ≠ dst)
    (hm : mainStmt l = callPrim (.move src dst) ret) (c : Ctrl) (S : Stks) :
    ReachesLe (scfg l c S)
      (scfg ret c ((S.set src []).set dst ((S.toFun src).reverse ++ S.toFun dst)))
      ((S.toFun src).length + 2) := by
  have h1 : selTM.step (scfg l c S) = some (primCfg (.move src dst) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have h2 := run_move src dst hne ret c .eq none none S.toFun
  rw [update_stks, update_stks] at h2
  exact (ReachesLe.step h1 |>.trans h2).mono (by omega)

private lemma call_dup {l ret : MainL} {src d1 d2 : SelK}
    (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (hm : mainStmt l = callPrim (.dup src d1 d2) ret) (c : Ctrl) (S : Stks) :
    ReachesLe (scfg l c S)
      (scfg ret c (((S.set src []).set d1 ((S.toFun src).reverse ++ S.toFun d1)).set d2
        ((S.toFun src).reverse ++ S.toFun d2)))
      ((S.toFun src).length + 2) := by
  have hs : selTM.step (scfg l c S) = some (primCfg (.dup src d1 d2) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_dup src d1 d2 h1 h2 h12 ret c .eq none none S.toFun
  rw [update_stks, update_stks, update_stks] at hr
  exact (ReachesLe.step hs |>.trans hr).mono (by omega)

private lemma call_skipUntil {l ret : MainL} {d : Alphabet} {src : SelK}
    (hm : mainStmt l = callPrim (.skipUntil d src) ret) (c : Ctrl) (S : Stks)
    (pref rest : List Alphabet) (hno : d ∉ pref) (hs : S.toFun src = pref ++ d :: rest) :
    ReachesLe (scfg l c S) (scfg ret c (S.set src rest)) (pref.length + 2) := by
  have h1 : selTM.step (scfg l c S) = some (primCfg (.skipUntil d src) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have h2 := run_skipUntil d src ret c .eq none none S.toFun pref rest hno hs
  rw [update_stks] at h2
  exact (ReachesLe.step h1 |>.trans h2).mono (by omega)

private lemma call_moveUntil {l ret : MainL} {d : Alphabet} {src dst : SelK} (hne : src ≠ dst)
    (hm : mainStmt l = callPrim (.moveUntil d src dst) ret) (c : Ctrl) (S : Stks)
    (pref rest : List Alphabet) (hno : d ∉ pref) (hs : S.toFun src = pref ++ d :: rest) :
    ReachesLe (scfg l c S)
      (scfg ret c ((S.set src rest).set dst (pref.reverse ++ S.toFun dst)))
      (pref.length + 2) := by
  have h1 : selTM.step (scfg l c S) = some (primCfg (.moveUntil d src dst) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have h2 := run_moveUntil d src dst hne ret c .eq none none S.toFun pref rest hno hs
  rw [update_stks, update_stks] at h2
  exact (ReachesLe.step h1 |>.trans h2).mono (by omega)

private lemma call_copyUntil {l ret : MainL} {d : Alphabet} {src dst bak : SelK}
    (h1 : src ≠ dst) (h2 : src ≠ bak) (h12 : dst ≠ bak)
    (hm : mainStmt l = callPrim (.copyUntil d src dst bak) ret) (c : Ctrl) (S : Stks)
    (pref rest : List Alphabet) (hno : d ∉ pref) (hs : S.toFun src = pref ++ d :: rest) :
    ReachesLe (scfg l c S)
      (scfg ret c (((S.set src rest).set dst (pref.reverse ++ S.toFun dst)).set bak
        ((pref ++ [d]).reverse ++ S.toFun bak)))
      (pref.length + 2) := by
  have hst : selTM.step (scfg l c S) = some (primCfg (.copyUntil d src dst bak) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_copyUntil d src dst bak h1 h2 h12 ret c .eq none none S.toFun pref rest hno hs
  rw [update_stks, update_stks, update_stks] at hr
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

private lemma call_popN {l ret : MainL} {cnt cntBak src dst : SelK}
    (h12 : cnt ≠ cntBak) (h13 : cnt ≠ src) (h14 : cnt ≠ dst)
    (h23 : cntBak ≠ src) (h24 : cntBak ≠ dst) (h34 : src ≠ dst)
    (hm : mainStmt l = callPrim (.popN cnt cntBak src dst) ret) (c : Ctrl) (S : Stks)
    (pref rest : List Alphabet)
    (hcnt : (S.toFun cnt).length = pref.length) (hsrc : S.toFun src = pref ++ rest) :
    ReachesLe (scfg l c S)
      (scfg ret c ((((S.set cnt []).set cntBak ((S.toFun cnt).reverse ++ S.toFun cntBak)).set src rest).set dst
        (pref.reverse ++ S.toFun dst)))
      (pref.length + 2) := by
  have hst : selTM.step (scfg l c S) = some (primCfg (.popN cnt cntBak src dst) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_popN cnt cntBak src dst h12 h13 h14 h23 h24 h34 ret c .eq none none S.toFun
    pref rest hcnt hsrc
  rw [update_stks, update_stks, update_stks, update_stks] at hr
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

private lemma call_eq {l ret : MainL} {s1 s2 b1 b2 : SelK}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (hm : mainStmt l = callEq s1 s2 b1 b2 ret) (c : Ctrl) (S : Stks)
    (hb1 : S.toFun b1 = []) (hb2 : S.toFun b2 = []) :
    ReachesLe (scfg l c S)
      (scfg ret { c with flag := decide (S.toFun s1 = S.toFun s2) } S)
      (2 * min (S.toFun s1).length (S.toFun s2).length + 3) := by
  have hst : selTM.step (scfg l c S) =
      some (primCfg (.eqScan s1 s2 b1 b2) { c with flag := true } ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_eqScan s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret c .eq none none S.toFun hb1 hb2
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

private lemma call_eq_with {l ret : MainL} {s1 s2 b1 b2 : SelK} {f : Ctrl → Ctrl}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (hm : mainStmt l = callPrimWith (fun c => { f c with flag := true }) (.eqScan s1 s2 b1 b2) ret)
    (c : Ctrl) (S : Stks) (hb1 : S.toFun b1 = []) (hb2 : S.toFun b2 = []) :
    ReachesLe (scfg l c S)
      (scfg ret { f c with flag := decide (S.toFun s1 = S.toFun s2) } S)
      (2 * min (S.toFun s1).length (S.toFun s2).length + 3) := by
  have hst : selTM.step (scfg l c S) =
      some (primCfg (.eqScan s1 s2 b1 b2) { f c with flag := true } ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_eqScan s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret (f c) .eq none none S.toFun hb1 hb2
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

private lemma call_lt {l ret : MainL} {s1 s2 b1 b2 : SelK}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ b1) (h14 : s1 ≠ b2)
    (h23 : s2 ≠ b1) (h24 : s2 ≠ b2) (h34 : b1 ≠ b2)
    (hm : mainStmt l = callPrim (.ltScan s1 s2 b1 b2) ret) (c : Ctrl) (S : Stks)
    (hb1 : S.toFun b1 = []) (hb2 : S.toFun b2 = [])
    (a b : ℕ) (hs1 : S.toFun s1 = natBits a) (hs2 : S.toFun s2 = natBits b) :
    ReachesLe (scfg l c S)
      (scfg ret { c with flag := decide (a < b) } S)
      (2 * min (natBits a).length (natBits b).length + 3) := by
  have hst : selTM.step (scfg l c S) =
      some (primCfg (.ltScan s1 s2 b1 b2) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_ltScan s1 s2 b1 b2 h12 h13 h14 h23 h24 h34 ret c none none S.toFun hb1 hb2 a b hs1 hs2
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

private lemma call_b2u {l ret : MainL} {bin tmp un : SelK}
    (h12 : bin ≠ tmp) (h13 : bin ≠ un) (h23 : tmp ≠ un)
    (hm : mainStmt l = callPrim (.b2uDec bin tmp un) ret) (c : Ctrl) (S : Stks)
    (n : ℕ) (hbin : S.toFun bin = natBits n) (htmp : S.toFun tmp = []) :
    ReachesLe (scfg l c S)
      (scfg ret c ((S.set bin []).set un (List.replicate n .blank ++ S.toFun un)))
      (n * (2 * (natBits n).length + 2) + 2) := by
  have hst : selTM.step (scfg l c S) =
      some (primCfg (.b2uDec bin tmp un) c ret .eq none none S.toFun) := by
    change some (TM2.stepAux (mainStmt l) _ S.toFun) = _; rw [hm]; rfl
  have hr := run_b2u bin tmp un h12 h13 h23 ret c .eq none none S.toFun n hbin htmp
  rw [update_stks, update_stks] at hr
  exact (ReachesLe.step hst |>.trans hr).mono (by omega)

/-! #### Encoding Shorthands & Size Bounds -/

private def adjList (I : RoutingInput) : List Alphabet :=
  (List.ofFn fun u : Fin I.order =>
    List.ofFn fun v : Fin I.order => Computability.Γ'.bit (I.adjacency u v)).flatten

private def demList (I : RoutingInput) : List Alphabet :=
  I.demands.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val)

private def pathEnc (p : List ℕ) : List Alphabet :=
  p.flatMap encodeNat

private def pathsDelim (ps : List (List ℕ)) : List Alphabet :=
  ps.flatMap (fun p => pathEnc p ++ [.bra])

private lemma encodeInput_eq (I : RoutingInput) :
    encodeInput I = natBits I.order ++ [.comma] ++ adjList I ++
      natBits I.demands.length ++ [.comma] ++ demList I := by
  simp [encodeInput, encodeNat, natBits, adjList, demList, List.append_assoc]

private lemma demList_no_bra (I : RoutingInput) : .bra ∉ demList I := by
  simp [demList, encodeNat]

private lemma encodePaths_no_bra (ps : List (List ℕ)) : .bra ∉ encodePaths ps := by
  simp [encodePaths, encodeNat]

private lemma pathEnc_no_bra (p : List ℕ) : .bra ∉ pathEnc p := by
  simp [pathEnc, encodeNat]

private lemma order_le_encodeInput (I : RoutingInput) :
    I.order ≤ (encodeInput I).length ∧ I.order * I.order ≤ (encodeInput I).length ∧
    (natBits I.order).length ≤ (encodeInput I).length ∧
    (demList I).length ≤ (encodeInput I).length := by
  have hlen : (encodeInput I).length =
      (natBits I.order).length + 1 + (adjList I).length +
      (natBits I.demands.length).length + 1 + (demList I).length := by
    rw [encodeInput_eq]; simp; omega
  have hadj : (adjList I).length = I.order * I.order := adjMatrix_def I
  have hord : I.order ≤ I.order * I.order := by
    cases h : I.order with
    | zero => simp
    | succ k => nlinarith
  omega

private lemma length_pathEnc_ge (p : List ℕ) : p.length ≤ (pathEnc p).length := by
  induction p with
  | nil => simp [pathEnc]
  | cons a ps ih =>
    have h : (pathEnc (a :: ps)).length = (natBits a).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [List.length_cons]
    omega

private lemma length_pathsDelim_le (ps : List (List ℕ)) :
    (pathsDelim ps).length ≤ (encodePaths ps).length := by
  have hsub : ∀ qs : List (List ℕ),
      (pathsDelim qs).length ≤ (qs.flatMap (fun p => encodeNat p.length ++ pathEnc p)).length := by
    intro qs
    induction qs with
    | nil => simp [pathsDelim]
    | cons p qs ih =>
      have h1 : (pathsDelim (p :: qs)).length = (pathEnc p).length + 1 + (pathsDelim qs).length := by
        simp [pathsDelim]; omega
      have h2 : ((p :: qs).flatMap (fun p => encodeNat p.length ++ pathEnc p)).length =
          (natBits p.length).length + 1 + (pathEnc p).length +
          (qs.flatMap (fun p => encodeNat p.length ++ pathEnc p)).length := by
        simp [encodeNat_eq_natBits]; omega
      omega
  have h1 := hsub ps
  simp only [encodePaths, List.length_append]
  change (pathsDelim ps).length ≤ (encodeNat ps.length).length +
    (ps.flatMap (fun p => encodeNat p.length ++ pathEnc p)).length
  omega

private lemma sum_path_lengths_le (ps : List (List ℕ)) :
    (ps.map List.length).sum ≤ (encodePaths ps).length := by
  have h : (ps.map List.length).sum ≤ (pathsDelim ps).length := by
    induction ps with
    | nil => simp [pathsDelim]
    | cons p qs ih =>
      have h1 : (pathsDelim (p :: qs)).length = (pathEnc p).length + 1 + (pathsDelim qs).length := by
        simp [pathsDelim]; omega
      simp only [List.map_cons, List.sum_cons]
      have := length_pathEnc_ge p
      omega
  exact le_trans h (length_pathsDelim_le ps)

/-! #### Phase 0 Proof -/

private lemma run_p0_adjOuter (n m : ℕ) (c : Ctrl) (S : Stks) (pref rest : List Alphabet)
    (hcnt1 : S.cnt1 = List.replicate m .blank)
    (hnU : S.nUnary = List.replicate n .blank)
    (hcnt2 : S.cnt2 = [])
    (hinp : S.inp = pref ++ rest)
    (hlen : pref.length = m * n) :
    ReachesLe (scfg .p0_adjOuter c S)
      (scfg .p0_skipDemLen c
        { S with cnt1 := [], inp := rest, tmp1 := [], adj := S.tmp1.reverse ++ pref ++ S.adj })
      (m * (2 * n + 6) + (pref.length + S.tmp1.length + 2)) := by
  induction m generalizing S pref with
  | zero =>
    have hp : pref = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hp
    have h1 : selTM.step (scfg .p0_adjOuter c S) =
        some (primCfg (.move .tmp1 .adj) c .p0_skipDemLen .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .p0_adjOuter) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rw [update_stks]
      congr 1; funext k; cases k <;> simp [Stks.toFun, Stks.set, hcnt1]
    have h2 := run_move .tmp1 .adj (by decide) .p0_skipDemLen c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    dsimp only [Stks.toFun] at h2
    have hst : ((S.set .tmp1 []).set .adj (S.tmp1.reverse ++ S.adj)) =
        { S with cnt1 := [], inp := rest, tmp1 := [], adj := S.tmp1.reverse ++ [] ++ S.adj } := by
      cases S; simp only [Stks.set, List.append_nil, List.nil_append] at hcnt1 hinp ⊢
      subst hcnt1; subst hinp; rfl
    rw [hst] at h2
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp; omega)
  | succ m ih =>
    have hlen_ge : n ≤ pref.length := by rw [hlen, Nat.succ_mul]; omega
    let p1 := pref.take n
    let p2 := pref.drop n
    have hp_eq : pref = p1 ++ p2 := (List.take_append_drop n pref).symm
    have hp1_len : p1.length = n := List.length_take_of_le hlen_ge
    have hp2_len : p2.length = m * n := by
      have : p2.length = pref.length - n := List.length_drop
      rw [hlen, Nat.succ_mul] at this
      omega
    let S1 := { S with cnt1 := List.replicate m .blank }
    have h1 : selTM.step (scfg .p0_adjOuter c S) =
        some (primCfg (.popN .nUnary .cnt2 .inp .tmp1) c .p0_adjRestore .eq none none S1.toFun) := by
      change some (TM2.stepAux (mainStmt .p0_adjOuter) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.replicate_succ, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, callPrim, primCfg]
      rw [update_stks]; rfl
    have h2 := run_popN .nUnary .cnt2 .inp .tmp1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      .p0_adjRestore c .eq none none S1.toFun p1 (p2 ++ rest)
      (by simp [S1, Stks.toFun, hnU, hp1_len])
      (by simp [S1, Stks.toFun, hinp, ← List.append_assoc, ← hp_eq])
    rw [update_stks, update_stks, update_stks, update_stks] at h2
    let S2 : Stks := { S with
      cnt1 := List.replicate m .blank, nUnary := [],
      cnt2 := List.replicate n .blank, inp := p2 ++ rest, tmp1 := p1.reverse ++ S.tmp1 }
    have hS2 : ((((S1.set .nUnary []).set .cnt2 ((S1.toFun .nUnary).reverse ++ S1.toFun .cnt2)).set
        .inp (p2 ++ rest)).set .tmp1 (p1.reverse ++ S1.toFun .tmp1)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, hnU, hcnt2]
    rw [hS2] at h2
    have h3 := call_move (l := .p0_adjRestore) (ret := .p0_adjOuter) (src := .cnt2) (dst := .nUnary)
      (by decide) rfl c S2
    let S3 : Stks := { S with
      cnt1 := List.replicate m .blank, nUnary := List.replicate n .blank,
      cnt2 := [], inp := p2 ++ rest, tmp1 := p1.reverse ++ S.tmp1 }
    have hS3 : ((S2.set .cnt2 []).set .nUnary ((S2.toFun .cnt2).reverse ++ S2.toFun .nUnary)) = S3 := by
      simp [S2, S3, Stks.set, Stks.toFun]
    rw [hS3] at h3
    have hrec := ih S3 p2 rfl rfl rfl rfl hp2_len
    have hfin : { S3 with cnt1 := [], inp := rest, tmp1 := [], adj := S3.tmp1.reverse ++ p2 ++ S3.adj } =
        { S with cnt1 := [], inp := rest, tmp1 := [], adj := S.tmp1.reverse ++ pref ++ S.adj } := by
      simp only [S3, List.reverse_append, List.reverse_reverse, List.append_assoc]
      rw [hp_eq]
      simp [List.append_assoc, hnU, hcnt2]
    rw [hfin] at hrec
    have hcomb := (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans hrec)
    refine hcomb.mono ?_
    simp only [S2, S3, Stks.toFun, List.length_replicate, List.length_append, List.length_reverse]
    have : pref.length = p1.length + p2.length := by rw [hp_eq, List.length_append]
    have hring : (m + 1) * (2 * n + 6) = m * (2 * n + 6) + (2 * n + 6) := by ring
    omega

private def baseStks (I : RoutingInput) (P1 P2 : List Alphabet) : Stks :=
  { p1 := P1, p2 := P2, nBits := natBits I.order, nUnary := List.replicate I.order .blank,
    adj := adjList I, dem := demList I }

private lemma run_phase0 (I : RoutingInput) (ps1 ps2 : List (List ℕ)) :
    ReachesLe (scfg .p0_nBits1 {} { inp := encodeInput I ++ [.bra] ++ encodePaths ps1 ++ [.bra] ++ encodePaths ps2 })
      (scfg .p1_start {} (baseStks I (encodePaths ps1) (encodePaths ps2)))
      (10 * ((encodeInput I).length + 1) ^ 2 + 10 * ((encodePaths ps1).length + (encodePaths ps2).length + 1) + 40) := by
  let P1 := encodePaths ps1
  let P2 := encodePaths ps2
  let S0 : Stks := { inp := encodeInput I ++ [.bra] ++ P1 ++ [.bra] ++ P2 }
  let rest0 := adjList I ++ natBits I.demands.length ++ [.comma] ++ demList I ++ [.bra] ++ P1 ++ [.bra] ++ P2
  have hinp0 : S0.toFun .inp = natBits I.order ++ .comma :: rest0 := by
    simp only [S0, Stks.toFun, encodeInput_eq, rest0, List.append_assoc, List.cons_append, List.nil_append]
  have h1 := call_moveUntil (l := .p0_nBits1) (ret := .p0_nBits2) (d := .comma) (src := .inp) (dst := .tmp1)
    (by decide) rfl {} S0 (natBits I.order) rest0 (natBits_no_comma I.order) hinp0
  let S1 : Stks := { inp := rest0, tmp1 := (natBits I.order).reverse }
  have hS1 : ((S0.set .inp rest0).set .tmp1 ((natBits I.order).reverse ++ S0.toFun .tmp1)) = S1 := by
    simp [S0, S1, Stks.set, Stks.toFun]
  rw [hS1] at h1
  have h2 := call_dup (l := .p0_nBits2) (ret := .p0_nUnary) (src := .tmp1) (d1 := .nBits) (d2 := .numA)
    (by decide) (by decide) (by decide) rfl {} S1
  let S2 : Stks := { inp := rest0, nBits := natBits I.order, numA := natBits I.order }
  have hS2 : (((S1.set .tmp1 []).set .nBits ((S1.toFun .tmp1).reverse ++ S1.toFun .nBits)).set
      .numA ((S1.toFun .tmp1).reverse ++ S1.toFun .numA)) = S2 := by
    simp [S1, S2, Stks.set, Stks.toFun]
  rw [hS2] at h2
  have h3 := call_b2u (l := .p0_nUnary) (ret := .p0_adjPrep1) (bin := .numA) (tmp := .tmp1) (un := .nUnary)
    (by decide) (by decide) (by decide) rfl {} S2 I.order rfl rfl
  let S3 : Stks := { inp := rest0, nBits := natBits I.order, nUnary := List.replicate I.order .blank }
  have hS3 : ((S2.set .numA []).set .nUnary (List.replicate I.order .blank ++ S2.toFun .nUnary)) = S3 := by
    simp [S2, S3, Stks.set, Stks.toFun]
  rw [hS3] at h3
  have h4 := call_move (l := .p0_adjPrep1) (ret := .p0_adjPrep2) (src := .nUnary) (dst := .tmp1)
    (by decide) rfl {} S3
  let S4 : Stks := { inp := rest0, nBits := natBits I.order, tmp1 := List.replicate I.order .blank }
  have hS4 : ((S3.set .nUnary []).set .tmp1 ((S3.toFun .nUnary).reverse ++ S3.toFun .tmp1)) = S4 := by
    simp [S3, S4, Stks.set, Stks.toFun]
  rw [hS4] at h4
  have h5 := call_dup (l := .p0_adjPrep2) (ret := .p0_adjOuter) (src := .tmp1) (d1 := .nUnary) (d2 := .cnt1)
    (by decide) (by decide) (by decide) rfl {} S4
  let S5 : Stks :=
    { inp := rest0, nBits := natBits I.order,
      nUnary := List.replicate I.order .blank, cnt1 := List.replicate I.order .blank }
  have hS5 : (((S4.set .tmp1 []).set .nUnary ((S4.toFun .tmp1).reverse ++ S4.toFun .nUnary)).set
      .cnt1 ((S4.toFun .tmp1).reverse ++ S4.toFun .cnt1)) = S5 := by
    simp [S4, S5, Stks.set, Stks.toFun]
  rw [hS5] at h5
  let rest5 := natBits I.demands.length ++ [.comma] ++ demList I ++ [.bra] ++ P1 ++ [.bra] ++ P2
  have h6 := run_p0_adjOuter I.order I.order {} S5 (adjList I) rest5 rfl rfl rfl
    (by simp [S5, rest0, rest5, List.append_assoc]) (adjMatrix_def I)
  let S6 : Stks :=
    { inp := rest5, nBits := natBits I.order,
      nUnary := List.replicate I.order .blank, adj := adjList I }
  have hS6 : { S5 with cnt1 := [], inp := rest5, tmp1 := [], adj := S5.tmp1.reverse ++ adjList I ++ S5.adj } = S6 := by
    simp [S5, S6]
  rw [hS6] at h6
  let rest6 := demList I ++ [.bra] ++ P1 ++ [.bra] ++ P2
  have h7 := call_skipUntil (l := .p0_skipDemLen) (ret := .p0_dem1) (d := .comma) (src := .inp)
    rfl {} S6 (natBits I.demands.length) rest6 (natBits_no_comma I.demands.length)
    (by simp [S6, Stks.toFun, rest5, rest6, List.append_assoc])
  let S7 : Stks := { S6 with inp := rest6 }
  have h8 := call_moveUntil (l := .p0_dem1) (ret := .p0_dem2) (d := .bra) (src := .inp) (dst := .tmp1)
    (by decide) rfl {} S7 (demList I) (P1 ++ [.bra] ++ P2) (demList_no_bra I)
    (by simp [S7, Stks.toFun, rest6, List.append_assoc])
  let S8 : Stks := { S6 with inp := P1 ++ [.bra] ++ P2, tmp1 := (demList I).reverse }
  have hS8 : ((S7.set .inp (P1 ++ [.bra] ++ P2)).set .tmp1 ((demList I).reverse ++ S7.toFun .tmp1)) = S8 := by
    simp [S7, S8, S6, Stks.set, Stks.toFun]
  rw [hS8] at h8
  have h9 := call_move (l := .p0_dem2) (ret := .p0_p1_1) (src := .tmp1) (dst := .dem) (by decide) rfl {} S8
  let S9 : Stks := { S6 with inp := P1 ++ [.bra] ++ P2, dem := demList I }
  have hS9 : ((S8.set .tmp1 []).set .dem ((S8.toFun .tmp1).reverse ++ S8.toFun .dem)) = S9 := by
    simp [S8, S9, S6, Stks.set, Stks.toFun]
  rw [hS9] at h9
  have h10 := call_moveUntil (l := .p0_p1_1) (ret := .p0_p1_2) (d := .bra) (src := .inp) (dst := .tmp1)
    (by decide) rfl {} S9 P1 P2 (encodePaths_no_bra ps1)
    (by simp [S9, Stks.toFun])
  let S10 : Stks := { S9 with inp := P2, tmp1 := P1.reverse }
  have hS10 : ((S9.set .inp P2).set .tmp1 (P1.reverse ++ S9.toFun .tmp1)) = S10 := by
    simp [S9, S10, S6, Stks.set, Stks.toFun]
  rw [hS10] at h10
  have h11 := call_move (l := .p0_p1_2) (ret := .p0_p2_1) (src := .tmp1) (dst := .p1) (by decide) rfl {} S10
  let S11 : Stks := { S9 with inp := P2, p1 := P1 }
  have hS11 : ((S10.set .tmp1 []).set .p1 ((S10.toFun .tmp1).reverse ++ S10.toFun .p1)) = S11 := by
    simp [S10, S11, S9, S6, Stks.set, Stks.toFun]
  rw [hS11] at h11
  have h12 := call_move (l := .p0_p2_1) (ret := .p0_p2_2) (src := .inp) (dst := .tmp1) (by decide) rfl {} S11
  let S12 : Stks := { S9 with inp := [], p1 := P1, tmp1 := P2.reverse }
  have hS12 : ((S11.set .inp []).set .tmp1 ((S11.toFun .inp).reverse ++ S11.toFun .tmp1)) = S12 := by
    simp [S11, S12, S9, S6, Stks.set, Stks.toFun]
  rw [hS12] at h12
  have h13 := call_move (l := .p0_p2_2) (ret := .p1_start) (src := .tmp1) (dst := .p2) (by decide) rfl {} S12
  have hS13 : ((S12.set .tmp1 []).set .p2 ((S12.toFun .tmp1).reverse ++ S12.toFun .p2)) = baseStks I P1 P2 := by
    simp [S12, S9, S6, baseStks, Stks.set, Stks.toFun]
  rw [hS13] at h13
  have hcomb := h1.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7
    |>.trans h8 |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13
  refine hcomb.mono ?_
  have hord := order_le_encodeInput I
  have hdemlen : (natBits I.demands.length).length ≤ (encodeInput I).length := by
    rw [encodeInput_eq]; simp; omega
  have hadj : (adjList I).length = I.order * I.order := adjMatrix_def I
  simp only [S1, S3, S4, S5, S8, S10, S11, S12, Stks.toFun, List.length_reverse,
    List.length_replicate, List.length_nil, hadj]
  nlinarith

/-! #### Step 1A: Parse `encodePaths ps` into `pathsDelim ps` -/

private lemma run_p1_parseVerts (c : Ctrl) (S : Stks) (p : List ℕ) (rest : List Alphabet)
    (hcnt1 : S.cnt1 = List.replicate p.length .blank)
    (hinp : S.inp = pathEnc p ++ rest) :
    ReachesLe (scfg .p1_parseVerts c S)
      (scfg .p1_parseLoop c { S with cnt1 := [], inp := rest, tmp2 := .bra :: (pathEnc p).reverse ++ S.tmp2 })
      ((pathEnc p).length + 2 * p.length + 1) := by
  induction p generalizing S with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (mainStmt .p1_parseVerts) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.length_nil, List.replicate_zero,
      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, jumpMain, scfg, cleanCfg,
      pathEnc, List.flatMap_nil, List.reverse_nil]
    rw [update_stks, update_stks]
    congr 1; funext k; cases k <;> simp [Stks.toFun, Stks.set, hinp, pathEnc]
  | cons a p ih =>
    let S1 := { S with cnt1 := List.replicate p.length .blank }
    have h1 : selTM.step (scfg .p1_parseVerts c S) =
        some (primCfg (.moveUntilKeep .comma .inp .tmp2) c .p1_parseVerts .eq none none S1.toFun) := by
      change some (TM2.stepAux (mainStmt .p1_parseVerts) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.length_cons, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, callPrim, primCfg]
      rw [update_stks]; rfl
    have h2 := run_moveUntilKeep .comma .inp .tmp2 (by decide) .p1_parseVerts c .eq none none S1.toFun
      (natBits a) (pathEnc p ++ rest) (natBits_no_comma a)
      (by simp [S1, Stks.toFun, hinp, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S2 : Stks := { S with
      cnt1 := List.replicate p.length .blank
      inp := pathEnc p ++ rest
      tmp2 := (encodeNat a).reverse ++ S.tmp2 }
    have hS2 : ((S1.set .inp (pathEnc p ++ rest)).set .tmp2
        ((natBits a ++ [Computability.Γ'.comma]).reverse ++ S1.toFun .tmp2)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, encodeNat_eq_natBits]
    rw [hS2] at h2
    have hrec := ih S2 rfl rfl
    have hfin :
        { S2 with
          cnt1 := []
          inp := rest
          tmp2 := Computability.Γ'.bra :: (pathEnc p).reverse ++ S2.tmp2 } =
        { S with
          cnt1 := []
          inp := rest
          tmp2 := Computability.Γ'.bra :: (pathEnc (a :: p)).reverse ++ S.tmp2 } := by
      simp [S2, pathEnc, List.reverse_append, List.append_assoc]
    rw [hfin] at hrec
    refine (ReachesLe.step h1 |>.trans h2 |>.trans hrec).mono ?_
    simp only [pathEnc, List.flatMap_cons, List.length_append, encodeNat_eq_natBits,
      List.length_cons]
    omega

private lemma run_p1_parseLoop (c : Ctrl) (S : Stks) (ps : List (List ℕ))
    (hinp : S.inp = ps.flatMap (fun p => encodeNat p.length ++ pathEnc p))
    (htmp1 : S.tmp1 = []) (hnumA : S.numA = []) (hcnt1 : S.cnt1 = []) (hpD : S.pDelim = []) :
    ReachesLe (scfg .p1_parseLoop c S)
      (scfg .p1_pathLoop c { S with inp := [], tmp2 := [], pDelim := S.tmp2.reverse ++ pathsDelim ps })
      (4 * (S.inp.length + 1) ^ 2 + S.tmp2.length + 10) := by
  induction ps generalizing S with
  | nil =>
    have h1 : selTM.step (scfg .p1_parseLoop c S) =
        some (primCfg (.move .tmp2 .pDelim) c .p1_pathLoop .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .p1_parseLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hinp, List.flatMap_nil, List.head?_nil,
        Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_move .tmp2 .pDelim (by decide) .p1_pathLoop c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    have hfin : ((S.set .tmp2 []).set .pDelim ((S.toFun .tmp2).reverse ++ S.toFun .pDelim)) =
        { S with inp := [], tmp2 := [], pDelim := S.tmp2.reverse ++ pathsDelim [] } := by
      cases S; simp only [Stks.set, Stks.toFun, pathsDelim, List.flatMap_nil, List.append_nil] at hinp hpD ⊢
      simp [hinp, hpD]
    rw [hfin] at h2
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun]; omega)
  | cons p ps ih =>
    let rest := ps.flatMap (fun q => encodeNat q.length ++ pathEnc q)
    have hne_inp : (S.toFun .inp).head?.isSome = true := by
      simp only [Stks.toFun, hinp, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits p.length <;> simp
    have h1 : selTM.step (scfg .p1_parseLoop c S) =
        some (primCfg (.moveUntil .comma .inp .tmp1) c .p1_parseLen .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .p1_parseLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne_inp, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .inp .tmp1 (by decide) .p1_parseLen c .eq none none S.toFun
      (natBits p.length) (pathEnc p ++ rest) (natBits_no_comma p.length)
      (by simp [Stks.toFun, hinp, rest, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with inp := pathEnc p ++ rest, tmp1 := (natBits p.length).reverse }
    have hS1 : ((S.set .inp (pathEnc p ++ rest)).set .tmp1 ((natBits p.length).reverse ++ S.toFun .tmp1)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1]
    rw [hS1] at h2
    have h3 := call_move (l := .p1_parseLen) (ret := .p1_parseUnary) (src := .tmp1) (dst := .numA)
      (by decide) rfl c S1
    let S2 := { S with inp := pathEnc p ++ rest, numA := natBits p.length }
    have hS2 : ((S1.set .tmp1 []).set .numA ((S1.toFun .tmp1).reverse ++ S1.toFun .numA)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hnumA]
    rw [hS2] at h3
    have h4 := call_b2u (l := .p1_parseUnary) (ret := .p1_parseVerts) (bin := .numA) (tmp := .tmp1) (un := .cnt1)
      (by decide) (by decide) (by decide) rfl c S2 p.length rfl htmp1
    let S3 := { S with inp := pathEnc p ++ rest, cnt1 := List.replicate p.length .blank }
    have hS3 : ((S2.set .numA []).set .cnt1 (List.replicate p.length .blank ++ S2.toFun .cnt1)) = S3 := by
      simp [S2, S3, Stks.set, Stks.toFun, hnumA, hcnt1]
    rw [hS3] at h4
    have h5 := run_p1_parseVerts c S3 p rest rfl rfl
    let S4 : Stks := { S with inp := rest, tmp2 := (Computability.Γ'.bra) :: (pathEnc p).reverse ++ S.tmp2 }
    have hS4 : { S3 with cnt1 := [], inp := rest, tmp2 := .bra :: (pathEnc p).reverse ++ S3.tmp2 } = S4 := by
      cases S; simp only [S3, S4] at hcnt1 ⊢; subst hcnt1; rfl
    rw [hS4] at h5
    have hrec := ih S4 rfl htmp1 hnumA hcnt1 hpD
    have hfin : { S4 with inp := [], tmp2 := [], pDelim := S4.tmp2.reverse ++ pathsDelim ps } =
        { S with inp := [], tmp2 := [], pDelim := S.tmp2.reverse ++ pathsDelim (p :: ps) } := by
      simp [S4, pathsDelim, List.reverse_append, List.append_assoc]
    rw [hfin] at hrec
    have hcomb := (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans hrec)
    refine hcomb.mono ?_
    have hlen_inp : S.inp.length = (natBits p.length).length + 1 + (pathEnc p).length + rest.length := by
      rw [hinp]; simp [rest, encodeNat_eq_natBits]; omega
    have hplen : p.length ≤ (pathEnc p).length := length_pathEnc_ge p
    have hS4_inp : S4.inp.length = rest.length := rfl
    have hS4_tmp2 : S4.tmp2.length = (pathEnc p).length + 1 + S.tmp2.length := by
      simp [S4]; omega
    have hS1_len : (S1.toFun .tmp1).length = (natBits p.length).length := by simp [S1, Stks.toFun]
    rw [hS1_len, hS4_inp, hS4_tmp2]
    nlinarith

/-! #### Check 1: Demand Check (`c1_start` → `c2_outer`) -/

private def hasDemand (I : RoutingInput) (a b : ℕ) : Bool :=
  I.demands.any (fun d => decide (a = d.1.val ∧ b = d.2.val))

private lemma hasDemand_eq_true (I : RoutingInput) (a b : ℕ) :
    hasDemand I a b = true ↔ ∃ d ∈ I.demands, a = d.1.val ∧ b = d.2.val := by
  simp [hasDemand]

private lemma run_c1_lastLoop (c : Ctrl) (S : Stks) (a : ℕ) (p : List ℕ)
    (hcur : S.curPath = pathEnc p) (hnumB : S.numB = natBits a) (htmp1 : S.tmp1 = []) :
    ReachesLe (scfg .c1_lastLoop c S)
      (scfg .c1_demLoop { c with found := false }
        { S with curPath := [], numB := natBits ((a :: p).getLast (by simp)) })
      (3 * (pathEnc p).length + (natBits a).length + 4 * p.length + 1) := by
  induction p generalizing a S with
  | nil =>
    refine (ReachesLe.step ?_).mono (by omega)
    change some (TM2.stepAux (mainStmt .c1_lastLoop) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
      List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMainWith, scfg, cleanCfg,
      List.getLast_singleton]
    congr 1; funext k; cases k <;> simp [Stks.toFun, hcur, hnumB, pathEnc]
  | cons b ps ih =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits b <;> simp
    have h1 : selTM.step (scfg .c1_lastLoop c S) =
        some (primCfg (.drain .numB) c .c1_lastRead1 .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c1_lastLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_drain .numB .c1_lastRead1 c .eq none none S.toFun
    rw [update_stks] at h2
    let S1 := { S with numB := [] }
    have h3 := call_moveUntil (l := .c1_lastRead1) (ret := .c1_lastRead2) (d := .comma)
      (src := .curPath) (dst := .tmp1) (by decide) rfl c S1 (natBits b) (pathEnc ps)
      (natBits_no_comma b) (by simp [S1, Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    let S2 := { S with curPath := pathEnc ps, numB := [], tmp1 := (natBits b).reverse }
    have hS2 : ((S1.set .curPath (pathEnc ps)).set .tmp1 ((natBits b).reverse ++ S1.toFun .tmp1)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1]
    rw [hS2] at h3
    have h4 := call_move (l := .c1_lastRead2) (ret := .c1_lastLoop) (src := .tmp1) (dst := .numB)
      (by decide) rfl c S2
    let S3 := { S with curPath := pathEnc ps, numB := natBits b }
    have hS3 : ((S2.set .tmp1 []).set .numB ((S2.toFun .tmp1).reverse ++ S2.toFun .numB)) = S3 := by
      cases S; simp only [S2, S3, Stks.set, Stks.toFun, List.reverse_reverse, List.append_nil] at htmp1 ⊢
      subst htmp1; rfl
    rw [hS3] at h4
    have hrec := ih S3 b rfl rfl htmp1
    have hlast : (b :: ps).getLast (by simp) = (a :: b :: ps).getLast (by simp) := rfl
    rw [hlast] at hrec
    have hfin : { S3 with curPath := [], numB := natBits ((a :: b :: ps).getLast (by simp)) } =
        { S with curPath := [], numB := natBits ((a :: b :: ps).getLast (by simp)) } := by
      simp [S3]
    rw [hfin] at hrec
    refine (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans hrec).mono ?_
    simp only [S2, Stks.toFun, hnumB, pathEnc, List.flatMap_cons, List.length_append,
      encodeNat_eq_natBits, List.length_reverse, List.length_cons]
    omega

private lemma run_c1_demLoop (c : Ctrl) (S : Stks) (a b : ℕ) (ds : List (Fin n × Fin n))
    (hnumA : S.numA = natBits a) (hnumB : S.numB = natBits b)
    (hdem : S.dem = ds.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val))
    (hnumC : S.numC = []) (hnumD : S.numD = [])
    (htmp1 : S.tmp1 = []) (htmp3 : S.tmp3 = []) :
    ∃ b1' flag', ReachesLe (scfg .c1_demLoop c S)
      (scfg .c1_demDone
        { c with
          found := c.found || ds.any (fun d => decide (a = d.1.val ∧ b = d.2.val)),
          b1 := b1', flag := flag' }
        { S with dem := S.tmp2.reverse ++ S.dem, tmp2 := [] })
      (10 * S.dem.length + S.tmp2.length + 30 * ds.length + 2) := by
  induction ds generalizing c S with
  | nil =>
    refine ⟨c.b1, c.flag, ?_⟩
    have h1 : selTM.step (scfg .c1_demLoop c S) =
        some (primCfg (.move .tmp2 .dem) c .c1_demDone .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c1_demLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hdem, List.flatMap_nil, List.head?_nil,
        Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_move .tmp2 .dem (by decide) .c1_demDone c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    have hfin : ((S.set .tmp2 []).set .dem ((S.toFun .tmp2).reverse ++ S.toFun .dem)) =
        { S with dem := S.tmp2.reverse ++ S.dem, tmp2 := [] } := by
      simp [Stks.set, Stks.toFun]
    rw [hfin] at h2
    have hc : { c with
        found := c.found || [].any (fun d : Fin n × Fin n => decide (a = d.1.val ∧ b = d.2.val))
        b1 := c.b1
        flag := c.flag } = c := by cases c; simp
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun]; omega)
  | cons d ds ih =>
    let rest := ds.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val)
    have hne : (S.toFun .dem).head?.isSome = true := by
      simp only [Stks.toFun, hdem, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits d.1.val <;> simp
    have h1 : selTM.step (scfg .c1_demLoop c S) =
        some (primCfg (.copyUntil .comma .dem .tmp1 .tmp2) c .c1_demD1 .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c1_demLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_copyUntil .comma .dem .tmp1 .tmp2 (by decide) (by decide) (by decide)
      .c1_demD1 c .eq none none S.toFun (natBits d.1.val) (encodeNat d.2.val ++ rest)
      (natBits_no_comma d.1.val)
      (by simp [Stks.toFun, hdem, rest, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks, update_stks] at h2
    let S1 : Stks := { S with
      dem := encodeNat d.2.val ++ rest
      tmp1 := (natBits d.1.val).reverse
      tmp2 := (encodeNat d.1.val).reverse ++ S.tmp2 }
    have hS1 : (((S.set .dem (encodeNat d.2.val ++ rest)).set .tmp1
        ((natBits d.1.val).reverse ++ S.toFun .tmp1)).set .tmp2
        ((natBits d.1.val ++ [Computability.Γ'.comma]).reverse ++ S.toFun .tmp2)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1, encodeNat_eq_natBits]
    rw [hS1] at h2
    have h3 := call_move (l := .c1_demD1) (ret := .c1_demReadD2) (src := .tmp1) (dst := .numC)
      (by decide) rfl c S1
    let S2 : Stks := { S with
      dem := encodeNat d.2.val ++ rest
      numC := natBits d.1.val
      tmp2 := (encodeNat d.1.val).reverse ++ S.tmp2 }
    have hS2 : ((S1.set .tmp1 []).set .numC ((S1.toFun .tmp1).reverse ++ S1.toFun .numC)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hnumC]
    rw [hS2] at h3
    have h4 := call_copyUntil (l := .c1_demReadD2) (ret := .c1_demD2) (d := .comma)
      (src := .dem) (dst := .tmp1) (bak := .tmp2) (by decide) (by decide) (by decide)
      rfl c S2 (natBits d.2.val) rest (natBits_no_comma d.2.val)
      (by simp [S2, Stks.toFun, encodeNat_eq_natBits, List.append_assoc])
    let S3 : Stks := { S with
      dem := rest
      numC := natBits d.1.val
      tmp1 := (natBits d.2.val).reverse
      tmp2 := (encodeNat d.2.val).reverse ++ (encodeNat d.1.val).reverse ++ S.tmp2 }
    have hS3 : (((S2.set .dem rest).set .tmp1 ((natBits d.2.val).reverse ++ S2.toFun .tmp1)).set .tmp2
        ((natBits d.2.val ++ [Computability.Γ'.comma]).reverse ++ S2.toFun .tmp2)) = S3 := by
      simp [S2, S3, Stks.set, Stks.toFun, htmp1, encodeNat_eq_natBits, List.append_assoc]
    rw [hS3] at h4
    have h5 := call_move (l := .c1_demD2) (ret := .c1_demEq1) (src := .tmp1) (dst := .numD)
      (by decide) rfl c S3
    let S4 : Stks := { S with
      dem := rest
      numC := natBits d.1.val
      numD := natBits d.2.val
      tmp2 := (encodeNat d.2.val).reverse ++ (encodeNat d.1.val).reverse ++ S.tmp2 }
    have hS4 : ((S3.set .tmp1 []).set .numD ((S3.toFun .tmp1).reverse ++ S3.toFun .numD)) = S4 := by
      simp [S3, S4, Stks.set, Stks.toFun, htmp1, hnumD]
    rw [hS4] at h5
    have h6 := call_eq (l := .c1_demEq1) (ret := .c1_demEq2) (s1 := .numA) (s2 := .numC)
      (b1 := .tmp1) (b2 := .tmp3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c S4 htmp1 htmp3
    have heq1 : decide (S4.toFun .numA = S4.toFun .numC) = decide (a = d.1.val) := by
      simp only [S4, Stks.toFun, hnumA]
      exact decide_eq_decide.mpr natBits_inj.eq_iff
    rw [heq1] at h6
    let c1 := { c with flag := decide (a = d.1.val) }
    have h7 := call_eq_with (l := .c1_demEq2) (ret := .c1_demUpd) (s1 := .numB) (s2 := .numD)
      (b1 := .tmp1) (b2 := .tmp3) (f := fun c => { c with b1 := c.flag })
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c1 S4 htmp1 htmp3
    have heq2 : decide (S4.toFun .numB = S4.toFun .numD) = decide (b = d.2.val) := by
      simp only [S4, Stks.toFun, hnumB]
      exact decide_eq_decide.mpr natBits_inj.eq_iff
    rw [heq2] at h7
    let c2 := { c with b1 := decide (a = d.1.val), flag := decide (b = d.2.val) }
    have hc2 : { (fun c : Ctrl => { c with b1 := c.flag }) c1 with flag := decide (b = d.2.val) } = c2 := rfl
    rw [hc2] at h7
    have h8 := call_drain_with (l := .c1_demUpd) (ret := .c1_demDrainD) (s := .numC)
      (f := fun c => { c with found := c.found || (c.b1 && c.flag) }) rfl c2 S4
    let c3 := { c2 with found := c.found || (decide (a = d.1.val) && decide (b = d.2.val)) }
    let S5 := { S4 with numC := [] }
    have h9 := call_drain (l := .c1_demDrainD) (ret := .c1_demLoop) (s := .numD) rfl c3 S5
    let S6 : Stks := { S with
      dem := rest
      tmp2 := (encodeNat d.2.val).reverse ++ (encodeNat d.1.val).reverse ++ S.tmp2 }
    have hS6 : S5.set .numD [] = S6 := by
      simp [S5, S4, S6, Stks.set, hnumC, hnumD]
    rw [hS6] at h9
    obtain ⟨b1', flag', hrec⟩ := ih c3 S6 hnumA hnumB rfl hnumC hnumD htmp1 htmp3
    have hdem_eq : S6.tmp2.reverse ++ S6.dem = S.tmp2.reverse ++ S.dem := by
      simp [S6, hdem, rest, List.reverse_append, List.append_assoc]
    have hfin_c :
        { c3 with
          found := c3.found || ds.any (fun d => decide (a = d.1.val ∧ b = d.2.val))
          b1 := b1'
          flag := flag' } =
        { c with
          found := c.found || (d :: ds).any (fun d => decide (a = d.1.val ∧ b = d.2.val))
          b1 := b1'
          flag := flag' } := by
      cases c; simp [c3, c2, Bool.or_assoc]
    have hfin_s : { S6 with dem := S6.tmp2.reverse ++ S6.dem, tmp2 := [] } =
        { S with dem := S.tmp2.reverse ++ S.dem, tmp2 := [] } := by
      rw [hdem_eq]
    rw [hfin_c, hfin_s] at hrec
    refine ⟨b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5
      |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans hrec).mono ?_⟩
    have hdem_len : S.dem.length = (natBits d.1.val).length + 1 + (natBits d.2.val).length + 1 + rest.length := by
      rw [hdem]; simp [rest, encodeNat_eq_natBits]; omega
    have hS6_tmp2 : S6.tmp2.length = (natBits d.2.val).length + 1 + (natBits d.1.val).length + 1 + S.tmp2.length := by
      simp [S6, encodeNat_eq_natBits]; omega
    have hS6_dem : S6.dem.length = rest.length := rfl
    rw [hS6_tmp2, hS6_dem]
    simp only [S1, S3, S4, S5, Stks.toFun, List.length_reverse, List.length_cons]
    omega

private def checkDemandBool (I : RoutingInput) (p : List ℕ) : Bool :=
  match p with
  | [] => false
  | a :: ps => hasDemand I a ((a :: ps).getLast (by simp))

private lemma checkDemandBool_iff (I : RoutingInput) (p : List ℕ) :
    checkDemandBool I p = true ↔
      ∃ d ∈ I.demands, p.head? = some d.1.val ∧ p.getLast? = some d.2.val := by
  cases p with
  | nil => simp [checkDemandBool]
  | cons a ps =>
    simp only [checkDemandBool, hasDemand_eq_true, List.head?_cons, Option.some.injEq,
      List.getLast?_eq_some_getLast (List.cons_ne_nil a ps)]

private lemma run_check1 (I : RoutingInput) (c : Ctrl) (S : Stks) (p : List ℕ)
    (hcur : S.curPath = pathEnc p) (hbak : S.curPathBak = pathEnc p)
    (hdem : S.dem = demList I)
    (hnumA : S.numA = []) (hnumB : S.numB = []) (hnumC : S.numC = []) (hnumD : S.numD = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    match p with
    | [] =>
      ReachesLe (scfg .c1_start c S) (scfg .p1_pathLoop { c with ok := false } S) 1
    | _ :: _ =>
      ∃ found' b1' flag', ReachesLe (scfg .c1_start c S)
        (scfg .c2_outer { c with ok := c.ok && checkDemandBool I p, found := found', b1 := b1', flag := flag' } S)
        (10 * (pathEnc p).length + 40 * (demList I).length + 30) := by
  cases p with
  | nil =>
    apply ReachesLe.step
    change some (TM2.stepAux (mainStmt .c1_start) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
      List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMainWith, scfg, cleanCfg]
    rfl
  | cons a ps =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits a <;> simp
    have h1 : selTM.step (scfg .c1_start c S) =
        some (primCfg (.moveUntil .comma .curPath .tmp1) c .c1_firstDup .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c1_start) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .tmp1 (by decide) .c1_firstDup c .eq none none S.toFun
      (natBits a) (pathEnc ps) (natBits_no_comma a)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc ps, tmp1 := (natBits a).reverse }
    have hS1 : ((S.set .curPath (pathEnc ps)).set .tmp1 ((natBits a).reverse ++ S.toFun .tmp1)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1]
    rw [hS1] at h2
    have h3 := call_dup (l := .c1_firstDup) (ret := .c1_lastLoop) (src := .tmp1) (d1 := .numA) (d2 := .numB)
      (by decide) (by decide) (by decide) rfl c S1
    let S2 := { S with curPath := pathEnc ps, numA := natBits a, numB := natBits a }
    have hS2 : (((S1.set .tmp1 []).set .numA ((S1.toFun .tmp1).reverse ++ S1.toFun .numA)).set .numB
        ((S1.toFun .tmp1).reverse ++ S1.toFun .numB)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hnumA, hnumB]
    rw [hS2] at h3
    have h4 := run_c1_lastLoop c S2 a ps rfl rfl htmp1
    let lastV := (a :: ps).getLast (by simp)
    let S3 := { S with curPath := [], numA := natBits a, numB := natBits lastV }
    have hS3 : { S2 with curPath := [], numB := natBits lastV } = S3 := by
      simp [S2, S3]
    rw [hS3] at h4
    obtain ⟨b1', flag', h5⟩ := run_c1_demLoop { c with found := false } S3 a lastV I.demands
      rfl rfl hdem hnumC hnumD htmp1 htmp3
    let c4 := { c with found := hasDemand I a lastV, b1 := b1', flag := flag' }
    have hc4 :
        { c with
          found := false || I.demands.any (fun d => decide (a = d.1.val ∧ lastV = d.2.val)),
          b1 := b1', flag := flag' } = c4 := by
      simp [c4, hasDemand]
    have hS3' : { S3 with dem := S3.tmp2.reverse ++ S3.dem, tmp2 := [] } = S3 := by
      simp [S3, htmp2]
    rw [hc4, hS3'] at h5
    have h6 := call_drain_with (l := .c1_demDone) (ret := .c1_drainB) (s := .numA)
      (f := fun c => { c with ok := c.ok && c.found }) rfl c4 S3
    let c5 := { c4 with ok := c.ok && hasDemand I a lastV }
    let S4 := { S with curPath := [], numB := natBits lastV }
    have hS4 : S3.set .numA [] = S4 := by
      cases S; simp only [S3, S4, Stks.set] at hnumA ⊢; subst hnumA; rfl
    rw [hS4] at h6
    have h7 := call_drain (l := .c1_drainB) (ret := .c1_restore1) (s := .numB) rfl c5 S4
    let S5 := { S with curPath := [] }
    have hS5 : S4.set .numB [] = S5 := by
      cases S; simp only [S4, S5, Stks.set] at hnumB ⊢; subst hnumB; rfl
    rw [hS5] at h7
    have h8 := call_move (l := .c1_restore1) (ret := .c1_restore2) (src := .curPathBak) (dst := .tmp1)
      (by decide) rfl c5 S5
    let S6 := { S with curPath := [], curPathBak := [], tmp1 := (pathEnc (a :: ps)).reverse }
    have hS6 : ((S5.set .curPathBak []).set .tmp1 ((S5.toFun .curPathBak).reverse ++ S5.toFun .tmp1)) = S6 := by
      simp [S5, S6, Stks.set, Stks.toFun, hbak, htmp1]
    rw [hS6] at h8
    have h9 := call_dup (l := .c1_restore2) (ret := .c2_outer) (src := .tmp1) (d1 := .curPath) (d2 := .curPathBak)
      (by decide) (by decide) (by decide) rfl c5 S6
    have hS7 : (((S6.set .tmp1 []).set .curPath ((S6.toFun .tmp1).reverse ++ S6.toFun .curPath)).set
        .curPathBak ((S6.toFun .tmp1).reverse ++ S6.toFun .curPathBak)) = S := by
      cases S; simp only [S6, Stks.set, Stks.toFun, List.reverse_reverse, List.append_nil] at hcur hbak htmp1 ⊢
      subst hcur; subst hbak; subst htmp1; rfl
    rw [hS7] at h9
    refine ⟨hasDemand I a lastV, b1', flag',
      (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5
        |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9).mono ?_⟩
    have hdem_cnt : I.demands.length ≤ (demList I).length := by
      have : ∀ ds : List (Fin I.order × Fin I.order),
          ds.length ≤ (ds.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val)).length := by
        intro ds
        induction ds with
        | nil => simp
        | cons d ds ih => simp [encodeNat_eq_natBits]; omega
      exact this I.demands
    have hlast_le : (natBits lastV).length ≤ (pathEnc (a :: ps)).length := by
      have hmem : lastV ∈ a :: ps := List.getLast_mem (by simp)
      have hsub : ∀ (q : List ℕ) (x : ℕ), x ∈ q → (natBits x).length ≤ (pathEnc q).length := by
        intro q x hx
        induction q with
        | nil => simp at hx
        | cons y ys ih =>
          have hq : (pathEnc (y :: ys)).length = (natBits y).length + 1 + (pathEnc ys).length := by
            simp [pathEnc, encodeNat_eq_natBits]; omega
          rcases List.mem_cons.mp hx with rfl | hmem'
          · omega
          · have := ih hmem'; omega
      exact hsub (a :: ps) lastV hmem
    have hps_len : ps.length ≤ (pathEnc ps).length := length_pathEnc_ge ps
    have hp_eq : (pathEnc (a :: ps)).length = (natBits a).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [S1, S3, S4, S5, S6, Stks.toFun, hdem, hbak, htmp2, List.length_reverse, List.length_nil]
    omega

/-! #### Check 2: Nodup Check (`c2_outer` → `c3_start`) -/

private lemma run_c2_inner (c : Ctrl) (S : Stks) (a : ℕ) (ps : List ℕ)
    (hnumA : S.numA = (natBits a).reverse) (hcur : S.curPath = pathEnc ps)
    (hnumB : S.numB = []) (htmp1 : S.tmp1 = []) (htmp3 : S.tmp3 = []) :
    ∃ flag', ReachesLe (scfg .c2_inner c S)
      (scfg .c2_drainA { c with ok := c.ok && decide (a ∉ ps), flag := flag' }
        { S with curPath := S.tmp2.reverse ++ pathEnc ps, tmp2 := [] })
      (6 * (pathEnc ps).length + S.tmp2.length + 12 * ps.length + 2) := by
  induction ps generalizing c S with
  | nil =>
    refine ⟨c.flag, ?_⟩
    have h1 : selTM.step (scfg .c2_inner c S) =
        some (primCfg (.move .tmp2 .curPath) c .c2_drainA .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c2_inner) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
        List.head?_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_move .tmp2 .curPath (by decide) .c2_drainA c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    have hfin : ((S.set .tmp2 []).set .curPath ((S.toFun .tmp2).reverse ++ S.toFun .curPath)) =
        { S with curPath := S.tmp2.reverse ++ pathEnc [], tmp2 := [] } := by
      simp [Stks.set, Stks.toFun, hcur]
    rw [hfin] at h2
    have hc : { c with ok := c.ok && decide (a ∉ ([] : List ℕ)), flag := c.flag } = c := by cases c; simp
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun]; omega)
  | cons b qs ih =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits b <;> simp
    have h1 : selTM.step (scfg .c2_inner c S) =
        some (primCfg (.copyUntil .comma .curPath .numB .tmp2) c .c2_cmp .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c2_inner) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_copyUntil .comma .curPath .numB .tmp2 (by decide) (by decide) (by decide)
      .c2_cmp c .eq none none S.toFun (natBits b) (pathEnc qs) (natBits_no_comma b)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks, update_stks] at h2
    let S1 : Stks := { S with
      curPath := pathEnc qs
      numB := (natBits b).reverse
      tmp2 := (encodeNat b).reverse ++ S.tmp2 }
    have hS1 : (((S.set .curPath (pathEnc qs)).set .numB ((natBits b).reverse ++ S.toFun .numB)).set
        .tmp2 ((natBits b ++ [Computability.Γ'.comma]).reverse ++ S.toFun .tmp2)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, hnumB, encodeNat_eq_natBits]
    rw [hS1] at h2
    have h3 := call_eq (l := .c2_cmp) (ret := .c2_afterCmp) (s1 := .numA) (s2 := .numB)
      (b1 := .tmp1) (b2 := .tmp3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c S1 htmp1 htmp3
    have heq_ab : decide (S1.toFun .numA = S1.toFun .numB) = decide (a = b) := by
      simp only [S1, Stks.toFun, hnumA]
      exact decide_eq_decide.mpr (List.reverse_injective.eq_iff.trans natBits_inj.eq_iff)
    rw [heq_ab] at h3
    let c1 := { c with flag := decide (a = b) }
    have h4 := call_drain_with (l := .c2_afterCmp) (ret := .c2_inner) (s := .numB)
      (f := fun c => { c with ok := c.ok && !c.flag }) rfl c1 S1
    let c2 := { c1 with ok := c.ok && !decide (a = b) }
    let S2 := { S with curPath := pathEnc qs, tmp2 := (encodeNat b).reverse ++ S.tmp2 }
    have hS2 : S1.set .numB [] = S2 := by
      cases S; simp only [S1, S2, Stks.set] at hnumB ⊢; subst hnumB; rfl
    rw [hS2] at h4
    obtain ⟨flag', hrec⟩ := ih c2 S2 hnumA rfl hnumB htmp1 htmp3
    have hok_eq : (c.ok && !decide (a = b) && decide (a ∉ qs)) = (c.ok && decide (a ∉ b :: qs)) := by
      by_cases hab : a = b <;> by_cases hmem : a ∈ qs <;> simp [hab, hmem]
    have hcur_eq : S2.tmp2.reverse ++ pathEnc qs = S.tmp2.reverse ++ pathEnc (b :: qs) := by
      simp [S2, pathEnc, List.reverse_append, List.append_assoc]
    have hfin_c : { c2 with ok := c2.ok && decide (a ∉ qs), flag := flag' } =
        { c with ok := c.ok && decide (a ∉ b :: qs), flag := flag' } := by
      cases c; simp only [c2, c1, hok_eq]
    have hfin_s : { S2 with curPath := S2.tmp2.reverse ++ pathEnc qs, tmp2 := [] } =
        { S with curPath := S.tmp2.reverse ++ pathEnc (b :: qs), tmp2 := [] } := by
      rw [hcur_eq]
    rw [hfin_c, hfin_s] at hrec
    refine ⟨flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans hrec).mono ?_⟩
    have hlen : (pathEnc (b :: qs)).length = (natBits b).length + 1 + (pathEnc qs).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    have hS2_tmp2 : S2.tmp2.length = (natBits b).length + 1 + S.tmp2.length := by
      simp [S2, encodeNat_eq_natBits]; omega
    simp only [S1, Stks.toFun, List.length_reverse, List.length_cons]
    omega

private lemma run_c2_outer (c : Ctrl) (S : Stks) (p : List ℕ)
    (hcur : S.curPath = pathEnc p) (hnumA : S.numA = []) (hnumB : S.numB = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    ∃ flag', ReachesLe (scfg .c2_outer c S)
      (scfg .c2_restore1 { c with ok := c.ok && decide p.Nodup, flag := flag' } { S with curPath := [] })
      (20 * ((pathEnc p).length + 1) ^ 2 + 2) := by
  induction p generalizing c S with
  | nil =>
    refine ⟨c.flag, (ReachesLe.step ?_).mono (by omega)⟩
    change some (TM2.stepAux (mainStmt .c2_outer) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
      List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMain, scfg, cleanCfg,
      List.nodup_nil, decide_true, Bool.and_true]
    congr 1
    funext k; cases k <;> simp [Stks.toFun, hcur, pathEnc]
  | cons a ps ih =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits a <;> simp
    have h1 : selTM.step (scfg .c2_outer c S) =
        some (primCfg (.moveUntil .comma .curPath .numA) c .c2_inner .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c2_outer) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .numA (by decide) .c2_inner c .eq none none S.toFun
      (natBits a) (pathEnc ps) (natBits_no_comma a)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc ps, numA := (natBits a).reverse }
    have hS1 : ((S.set .curPath (pathEnc ps)).set .numA ((natBits a).reverse ++ S.toFun .numA)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, hnumA]
    rw [hS1] at h2
    obtain ⟨flag1, h3⟩ := run_c2_inner c S1 a ps rfl rfl hnumB htmp1 htmp3
    have hS1' : { S1 with curPath := S1.tmp2.reverse ++ pathEnc ps, tmp2 := [] } = S1 := by
      cases S; simp only [S1] at htmp2 ⊢; subst htmp2; rfl
    rw [hS1'] at h3
    let c1 := { c with ok := c.ok && decide (a ∉ ps), flag := flag1 }
    have h4 := call_drain (l := .c2_drainA) (ret := .c2_outer) (s := .numA) rfl c1 S1
    let S2 := { S with curPath := pathEnc ps }
    have hS2 : S1.set .numA [] = S2 := by
      cases S; simp only [S1, S2, Stks.set] at hnumA ⊢; subst hnumA; rfl
    rw [hS2] at h4
    obtain ⟨flag2, hrec⟩ := ih c1 S2 rfl hnumA hnumB htmp1 htmp2 htmp3
    have hfin_c : { c1 with ok := c1.ok && decide ps.Nodup, flag := flag2 } =
        { c with ok := c.ok && decide (a :: ps).Nodup, flag := flag2 } := by
      cases c; simp only [c1, List.nodup_cons, Bool.and_assoc]
      by_cases h1 : a ∈ ps <;> by_cases h2 : ps.Nodup <;> simp [h1, h2]
    have hfin_s : { S2 with curPath := [] } = { S with curPath := [] } := rfl
    rw [hfin_c, hfin_s] at hrec
    refine ⟨flag2, (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans hrec).mono ?_⟩
    have hlen : (pathEnc (a :: ps)).length = (natBits a).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    have hps_le : ps.length ≤ (pathEnc ps).length := length_pathEnc_ge ps
    simp only [S1, Stks.toFun, htmp2, List.length_nil, List.length_reverse]
    nlinarith

private lemma run_check2 (c : Ctrl) (S : Stks) (p : List ℕ)
    (hcur : S.curPath = pathEnc p) (hbak : S.curPathBak = pathEnc p)
    (hnumA : S.numA = []) (hnumB : S.numB = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    ∃ flag', ReachesLe (scfg .c2_outer c S)
      (scfg .c3_start { c with ok := c.ok && decide p.Nodup, flag := flag' } S)
      (20 * ((pathEnc p).length + 1) ^ 2 + 2 * (pathEnc p).length + 6) := by
  obtain ⟨flag', h1⟩ := run_c2_outer c S p hcur hnumA hnumB htmp1 htmp2 htmp3
  let c1 := { c with ok := c.ok && decide p.Nodup, flag := flag' }
  let S1 := { S with curPath := [] }
  have h2 := call_move (l := .c2_restore1) (ret := .c2_restore2) (src := .curPathBak) (dst := .tmp1)
    (by decide) rfl c1 S1
  let S2 := { S with curPath := [], curPathBak := [], tmp1 := (pathEnc p).reverse }
  have hS2 : ((S1.set .curPathBak []).set .tmp1 ((S1.toFun .curPathBak).reverse ++ S1.toFun .tmp1)) = S2 := by
    simp [S1, S2, Stks.set, Stks.toFun, hbak, htmp1]
  rw [hS2] at h2
  have h3 := call_dup (l := .c2_restore2) (ret := .c3_start) (src := .tmp1) (d1 := .curPath) (d2 := .curPathBak)
    (by decide) (by decide) (by decide) rfl c1 S2
  have hS3 : (((S2.set .tmp1 []).set .curPath ((S2.toFun .tmp1).reverse ++ S2.toFun .curPath)).set
      .curPathBak ((S2.toFun .tmp1).reverse ++ S2.toFun .curPathBak)) = S := by
    cases S; simp only [S2, Stks.set, Stks.toFun, List.reverse_reverse, List.append_nil] at hcur hbak htmp1 ⊢
    subst hcur; subst hbak; subst htmp1; rfl
  rw [hS3] at h3
  refine ⟨flag', (h1.trans h2 |>.trans h3).mono ?_⟩
  simp only [S1, S2, Stks.toFun, hbak, List.length_reverse]
  omega

/-! #### Check 3: Adjacency Check (`c3_start` → `c4_start`) -/

private def checkEdgeBool (I : RoutingInput) (a b : ℕ) : Bool :=
  if h1 : a < I.order then
    if h2 : b < I.order then I.adjacency ⟨a, h1⟩ ⟨b, h2⟩ else false
  else false

private def checkAdjBool (I : RoutingInput) (p : List ℕ) : Bool :=
  (p.zip p.tail).all (fun e => checkEdgeBool I e.1 e.2)

private lemma checkEdgeBool_iff (I : RoutingInput) (a b : ℕ) :
    checkEdgeBool I a b = true ↔
      ∃ u v : Fin I.order, u.val = a ∧ v.val = b ∧ I.graph.Adj u v := by
  unfold checkEdgeBool
  split_ifs with h1 h2
  · constructor
    · intro hadj; exact ⟨⟨a, h1⟩, ⟨b, h2⟩, rfl, rfl, hadj⟩
    · rintro ⟨u, v, rfl, rfl, hadj⟩; exact hadj
  · constructor
    · intro h; cases h
    · rintro ⟨u, v, rfl, rfl, _⟩; exact (h2 v.isLt).elim
  · constructor
    · intro h; cases h
    · rintro ⟨u, _, rfl, _, _⟩; exact (h1 u.isLt).elim

private lemma checkAdjBool_iff (I : RoutingInput) (p : List ℕ) :
    checkAdjBool I p = true ↔
      ∀ a b, (a, b) ∈ p.zip p.tail →
        ∃ u v : Fin I.order, u.val = a ∧ v.val = b ∧ I.graph.Adj u v := by
  simp only [checkAdjBool, List.all_eq_true, Prod.forall]
  constructor
  · intro h a b hab; exact (checkEdgeBool_iff I a b).mp (h a b hab)
  · intro h a b hab; exact (checkEdgeBool_iff I a b).mpr (h a b hab)

private lemma take_drop_step {α : Type*} (l : List α) (k n : ℕ) (h : k + n ≤ l.length) :
    (l.drop k).take n ++ l.drop (k + n) = l.drop k ∧
      ((l.drop k).take n).reverse ++ (l.take k).reverse = (l.take (k + n)).reverse := by
  have h1 : (l.drop k).take n ++ l.drop (k + n) = l.drop k := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop k)
  have h2 : l.take k ++ (l.drop k).take n = l.take (k + n) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : k ≤ l.length),
          List.getElem_take, List.getElem_drop]
        congr 1; omega
  exact ⟨h1, by rw [← List.reverse_append, h2]⟩

private lemma run_c3_skipRows (I : RoutingInput) (m k : ℕ) (c : Ctrl) (S : Stks)
    (hle : k + m ≤ I.order)
    (hcnt1 : S.cnt1 = List.replicate m .blank)
    (hnU : S.nUnary = List.replicate I.order .blank)
    (hcnt2 : S.cnt2 = [])
    (hadj : S.adj = (adjList I).drop (k * I.order))
    (htmp1 : S.tmp1 = [])
    (htmp2 : S.tmp2 = ((adjList I).take (k * I.order)).reverse) :
    ReachesLe (scfg .c3_skipRows c S)
      (scfg .c3_dupB c
        { S with
          cnt1 := []
          numB := []
          tmp1 := S.numB.reverse
          adj := (adjList I).drop ((k + m) * I.order)
          tmp2 := ((adjList I).take ((k + m) * I.order)).reverse })
      (m * (2 * I.order + 6) + S.numB.length + 2) := by
  induction m generalizing k S with
  | zero =>
    have h1 : selTM.step (scfg .c3_skipRows c S) =
        some (primCfg (.move .numB .tmp1) c .c3_dupB .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c3_skipRows) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.replicate_zero, List.head?_nil,
        List.tail_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rw [update_stks]
      congr 1; funext x; cases x <;> simp [Stks.toFun, Stks.set, hcnt1]
    have h2 := run_move .numB .tmp1 (by decide) .c3_dupB c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    have hfin : ((S.set .numB []).set .tmp1 ((S.toFun .numB).reverse ++ S.toFun .tmp1)) =
        { S with
          cnt1 := []
          numB := []
          tmp1 := S.numB.reverse
          adj := (adjList I).drop ((k + 0) * I.order)
          tmp2 := ((adjList I).take ((k + 0) * I.order)).reverse } := by
      cases S; simp only [Stks.set, Stks.toFun, Nat.add_zero] at hcnt1 hadj htmp1 htmp2 ⊢
      simp [hcnt1, hadj, htmp1, htmp2]
    rw [hfin] at h2
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun]; omega)
  | succ m ih =>
    have hlen_adj : (adjList I).length = I.order * I.order := adjMatrix_def I
    have hk_le : k * I.order + I.order ≤ (adjList I).length := by
      rw [hlen_adj]
      have : (k + 1) * I.order ≤ I.order * I.order := Nat.mul_le_mul_right _ (by omega)
      linarith
    let row := ((adjList I).drop (k * I.order)).take I.order
    have hrow_len : row.length = I.order := by
      simp only [row, List.length_take, List.length_drop]
      omega
    have ⟨hdrop_eq, htake_eq⟩ := take_drop_step (adjList I) (k * I.order) I.order hk_le
    have hsucc_mul : k * I.order + I.order = (k + 1) * I.order := by ring
    let S1 := { S with cnt1 := List.replicate m .blank }
    have h1 : selTM.step (scfg .c3_skipRows c S) =
        some (primCfg (.popN .nUnary .cnt2 .adj .tmp2) c .c3_rowRest .eq none none S1.toFun) := by
      change some (TM2.stepAux (mainStmt .c3_skipRows) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcnt1, List.replicate_succ, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, callPrim, primCfg]
      rw [update_stks]; rfl
    have h2 := run_popN .nUnary .cnt2 .adj .tmp2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      .c3_rowRest c .eq none none S1.toFun row ((adjList I).drop ((k + 1) * I.order))
      (by simp [S1, Stks.toFun, hnU, hrow_len])
      (by simp [S1, Stks.toFun, hadj, ← hsucc_mul, row, hdrop_eq])
    rw [update_stks, update_stks, update_stks, update_stks] at h2
    let S2 : Stks := { S with
      cnt1 := List.replicate m .blank
      nUnary := []
      cnt2 := List.replicate I.order .blank
      adj := (adjList I).drop ((k + 1) * I.order)
      tmp2 := ((adjList I).take ((k + 1) * I.order)).reverse }
    have hS2 : ((((S1.set .nUnary []).set .cnt2 ((S1.toFun .nUnary).reverse ++ S1.toFun .cnt2)).set
        .adj ((adjList I).drop ((k + 1) * I.order))).set .tmp2 (row.reverse ++ S1.toFun .tmp2)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, hnU, hcnt2, htmp2, ← hsucc_mul, row, htake_eq]
    rw [hS2] at h2
    have h3 := call_move (l := .c3_rowRest) (ret := .c3_skipRows) (src := .cnt2) (dst := .nUnary)
      (by decide) rfl c S2
    let S3 : Stks := { S with
      cnt1 := List.replicate m .blank
      nUnary := List.replicate I.order .blank
      cnt2 := []
      adj := (adjList I).drop ((k + 1) * I.order)
      tmp2 := ((adjList I).take ((k + 1) * I.order)).reverse }
    have hS3 : ((S2.set .cnt2 []).set .nUnary ((S2.toFun .cnt2).reverse ++ S2.toFun .nUnary)) = S3 := by
      simp [S2, S3, Stks.set, Stks.toFun]
    rw [hS3] at h3
    have hrec := ih (k + 1) S3 (by omega) rfl rfl rfl rfl htmp1 rfl
    have hadd : k + 1 + m = k + (m + 1) := by omega
    rw [hadd] at hrec
    have hfin : { S3 with
          cnt1 := []
          numB := []
          tmp1 := S3.numB.reverse
          adj := (adjList I).drop ((k + (m + 1)) * I.order)
          tmp2 := ((adjList I).take ((k + (m + 1)) * I.order)).reverse } =
        { S with
          cnt1 := []
          numB := []
          tmp1 := S.numB.reverse
          adj := (adjList I).drop ((k + (m + 1)) * I.order)
          tmp2 := ((adjList I).take ((k + (m + 1)) * I.order)).reverse } := by
      simp [S3, hnU, hcnt2]
    rw [hfin] at hrec
    refine (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans hrec).mono ?_
    have hS2_len : (S2.toFun .cnt2).length = I.order := by simp [S2, Stks.toFun]
    have hS3_numB : S3.numB.length = S.numB.length := rfl
    rw [hrow_len, hS2_len, hS3_numB]
    have hring : (m + 1) * (2 * I.order + 6) = m * (2 * I.order + 6) + (2 * I.order + 6) := by ring
    omega

private lemma run_c3_loop (I : RoutingInput) (c : Ctrl) (S : Stks) (a : ℕ) (ps : List ℕ)
    (hcur : S.curPath = pathEnc ps) (hnumA : S.numA = natBits a) (hnumB : S.numB = [])
    (hnumC : S.numC = []) (hnB : S.nBits = natBits I.order)
    (hnU : S.nUnary = List.replicate I.order .blank) (hadj : S.adj = adjList I)
    (hcnt1 : S.cnt1 = []) (hcnt2 : S.cnt2 = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) :
    ∃ flag', ReachesLe (scfg .c3_loop c S)
      (scfg .c3_restore1 { c with ok := c.ok && checkAdjBool I (a :: ps), flag := flag' }
        { S with curPath := [], numA := [] })
      (ps.length * (10 * ((encodeInput I).length + 1) ^ 2 + 40) + 12 * (pathEnc ps).length + (natBits a).length + 4) := by
  induction ps generalizing a c S with
  | nil =>
    refine ⟨c.flag, ?_⟩
    have h1 : selTM.step (scfg .c3_loop c S) =
        some (primCfg (.drain .numA) c .c3_restore1 .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c3_loop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
        List.head?_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_drain .numA .c3_restore1 c .eq none none S.toFun
    rw [update_stks] at h2
    have hfin : S.set .numA [] = { S with curPath := [], numA := [] } := by
      cases S; simp only [Stks.set] at hcur ⊢; simp [hcur, pathEnc]
    rw [hfin] at h2
    have hc : { c with ok := c.ok && checkAdjBool I [a], flag := c.flag } = c := by
      cases c; simp [checkAdjBool]
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun, hnumA]; omega)
  | cons b qs ih =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits b <;> simp
    have h1 : selTM.step (scfg .c3_loop c S) =
        some (primCfg (.moveUntil .comma .curPath .tmp1) c .c3_readB .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c3_loop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .tmp1 (by decide) .c3_readB c .eq none none S.toFun
      (natBits b) (pathEnc qs) (natBits_no_comma b)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc qs, tmp1 := (natBits b).reverse }
    have hS1 : ((S.set .curPath (pathEnc qs)).set .tmp1 ((natBits b).reverse ++ S.toFun .tmp1)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1]
    rw [hS1] at h2
    have h3 := call_move (l := .c3_readB) (ret := .c3_ltA) (src := .tmp1) (dst := .numB)
      (by decide) rfl c S1
    let S2 := { S with curPath := pathEnc qs, numB := natBits b }
    have hS2 : ((S1.set .tmp1 []).set .numB ((S1.toFun .tmp1).reverse ++ S1.toFun .numB)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hnumB]
    rw [hS2] at h3
    have h4 := call_lt (l := .c3_ltA) (ret := .c3_chkA) (s1 := .numA) (s2 := .nBits)
      (b1 := .tmp1) (b2 := .tmp2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c S2 htmp1 htmp2 a I.order hnumA hnB
    -- Now branch on a < I.order and b < I.order to reach c3_adv1!
    have hadv : ∃ flag1 numA_mid, (numA_mid = natBits a ∨ numA_mid = []) ∧
        ReachesLe (scfg .c3_chkA { c with flag := decide (a < I.order) } S2)
          (scfg .c3_adv1 { c with ok := c.ok && checkEdgeBool I a b, flag := flag1 }
            { S2 with numA := numA_mid })
          (9 * ((encodeInput I).length + 1) ^ 2 + 5 * (natBits b).length + 30) := by
      by_cases ha : a < I.order
      · have h5 : selTM.step (scfg .c3_chkA { c with flag := decide (a < I.order) } S2) =
            some (primCfg (.ltScan .numB .nBits .tmp1 .tmp2) { c with flag := true } .c3_chkB .eq none none S2.toFun) := by
          change some (TM2.stepAux (mainStmt .c3_chkA) _ S2.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, ha, decide_true, Bool.cond_true, callPrim, primCfg]
          rfl
        have h6 := run_ltScan .numB .nBits .tmp1 .tmp2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          .c3_chkB { c with flag := true } none none S2.toFun htmp1 htmp2 b I.order rfl hnB
        by_cases hb : b < I.order
        · have h7 : selTM.step (scfg .c3_chkB { c with flag := decide (b < I.order) } S2) =
              some (primCfg (.b2uDec .numA .tmp1 .cnt1) { c with flag := true } .c3_skipRows .eq none none S2.toFun) := by
            change some (TM2.stepAux (mainStmt .c3_chkB) _ S2.toFun) = _
            congr 1
            simp only [mainStmt, TM2.stepAux, hb, decide_true, Bool.cond_true, callPrim, primCfg]
            rfl
          have h8 := run_b2u .numA .tmp1 .cnt1 (by decide) (by decide) (by decide)
            .c3_skipRows { c with flag := true } .eq none none S2.toFun a hnumA htmp1
          rw [update_stks, update_stks] at h8
          let S3 : Stks := { S2 with numA := [], cnt1 := List.replicate a .blank }
          have hS3 : ((S2.set .numA []).set .cnt1 (List.replicate a .blank ++ S2.toFun .cnt1)) = S3 := by
            simp [S2, S3, Stks.set, Stks.toFun, hcnt1]
          rw [hS3] at h8
          have h9 := run_c3_skipRows I a 0 { c with flag := true } S3 (by omega) rfl hnU hcnt2
            (by simp [S3, S2, hadj]) htmp1 (by simp [S3, S2, htmp2])
          let S4 : Stks := { S2 with
            numA := []
            numB := []
            tmp1 := (natBits b).reverse
            adj := (adjList I).drop (a * I.order)
            tmp2 := ((adjList I).take (a * I.order)).reverse }
          have hS4 : { S3 with
              cnt1 := []
              numB := []
              tmp1 := S3.numB.reverse
              adj := (adjList I).drop ((0 + a) * I.order)
              tmp2 := ((adjList I).take ((0 + a) * I.order)).reverse } = S4 := by
            simp [S3, S4, S2, hcnt1]
          rw [hS4] at h9
          have h10 := call_dup (l := .c3_dupB) (ret := .c3_bUnary) (src := .tmp1) (d1 := .numB) (d2 := .numC)
            (by decide) (by decide) (by decide) rfl { c with flag := true } S4
          let S5 : Stks := { S4 with tmp1 := [], numB := natBits b, numC := natBits b }
          have hS5 : (((S4.set .tmp1 []).set .numB ((S4.toFun .tmp1).reverse ++ S4.toFun .numB)).set
              .numC ((S4.toFun .tmp1).reverse ++ S4.toFun .numC)) = S5 := by
            simp [S4, S5, S2, Stks.set, Stks.toFun, hnumC]
          rw [hS5] at h10
          have h11 := call_b2u (l := .c3_bUnary) (ret := .c3_skipCols) (bin := .numC) (tmp := .tmp1) (un := .cnt1)
            (by decide) (by decide) (by decide) rfl { c with flag := true } S5 b rfl rfl
          let S6 : Stks := { S4 with tmp1 := [], numB := natBits b, cnt1 := List.replicate b .blank }
          have hS6 : ((S5.set .numC []).set .cnt1 (List.replicate b .blank ++ S5.toFun .cnt1)) = S6 := by
            simp [S5, S6, S4, S2, Stks.set, Stks.toFun, hcnt1, hnumC]
          rw [hS6] at h11
          have hidx_le : a * I.order + b ≤ (adjList I).length := by
            have hadj_len : (adjList I).length = I.order * I.order := adjMatrix_def I
            rw [hadj_len]
            have : (a + 1) * I.order ≤ I.order * I.order := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          let col := ((adjList I).drop (a * I.order)).take b
          have hcol_len : col.length = b := by
            simp only [col, List.length_take, List.length_drop]; omega
          have ⟨hcdrop, hctake⟩ := take_drop_step (adjList I) (a * I.order) b hidx_le
          have h12 := call_popN (l := .c3_skipCols) (ret := .c3_drainCnt2)
            (cnt := .cnt1) (cntBak := .cnt2) (src := .adj) (dst := .tmp2)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rfl { c with flag := true } S6 col ((adjList I).drop (a * I.order + b))
            (by simp [S6, Stks.toFun, hcol_len]) (by simp [S6, S4, Stks.toFun, col, hcdrop])
          let S7 : Stks := { S2 with
            numA := []
            cnt2 := List.replicate b .blank
            adj := (adjList I).drop (a * I.order + b)
            tmp2 := ((adjList I).take (a * I.order + b)).reverse }
          have hS7 : ((((S6.set .cnt1 []).set .cnt2 ((S6.toFun .cnt1).reverse ++ S6.toFun .cnt2)).set
              .adj ((adjList I).drop (a * I.order + b))).set .tmp2 (col.reverse ++ S6.toFun .tmp2)) = S7 := by
            simp [S6, S7, S4, S2, Stks.set, Stks.toFun, hcnt1, hcnt2, htmp1, col, hctake]
          rw [hS7] at h12
          have hhead : S7.adj.head? = some (Computability.Γ'.bit (I.adjacency ⟨a, ha⟩ ⟨b, hb⟩)) := by
            simp only [S7]
            rw [List.head?_drop]
            exact adjMatrix_getElem I ⟨a, ha⟩ ⟨b, hb⟩
          let c_after := { c with ok := c.ok && I.adjacency ⟨a, ha⟩ ⟨b, hb⟩, flag := true }
          have h13 : selTM.step (scfg .c3_drainCnt2 { c with flag := true } S7) =
              some (primCfg (.drain .cnt2) c_after .c3_restAdj .eq none none S7.toFun) := by
            change some (TM2.stepAux (mainStmt .c3_drainCnt2) _ S7.toFun) = _
            congr 1
            cases hadj_val : I.adjacency ⟨a, ha⟩ ⟨b, hb⟩
            · simp only [mainStmt, TM2.stepAux, Stks.toFun, hhead, hadj_val, callPrimWith, primCfg, c_after]
              have hne_ft : (some (Computability.Γ'.bit false) == some (Computability.Γ'.bit true)) = false := by decide
              rw [hne_ft]
              simp only [Bool.cond_false, Bool.and_false]
              rfl
            · simp only [mainStmt, TM2.stepAux, Stks.toFun, hhead, hadj_val, beq_self_eq_true,
                Bool.cond_true, callPrim, primCfg, c_after, Bool.and_true]
              rfl
          have h14 := run_drain .cnt2 .c3_restAdj c_after .eq none none S7.toFun
          rw [update_stks] at h14
          let S8 : Stks := { S7 with cnt2 := [] }
          have h15 := call_move (l := .c3_restAdj) (ret := .c3_adv1) (src := .tmp2) (dst := .adj)
            (by decide) rfl c_after S8
          have hS9 : ((S8.set .tmp2 []).set .adj ((S8.toFun .tmp2).reverse ++ S8.toFun .adj)) =
              { S2 with numA := [] } := by
            cases S; simp only [S8, S7, S2, Stks.set, Stks.toFun, List.reverse_reverse,
              List.take_append_drop] at hadj hcnt2 htmp2 ⊢
            simp [hadj, hcnt2, htmp2]
          rw [hS9] at h15
          have hce : checkEdgeBool I a b = I.adjacency ⟨a, ha⟩ ⟨b, hb⟩ := by
            simp [checkEdgeBool, ha, hb]
          refine ⟨true, [], Or.inr rfl, ?_⟩
          rw [hce]
          refine (ReachesLe.step h5 |>.trans h6 |>.trans (ReachesLe.step h7) |>.trans h8
            |>.trans h9 |>.trans h10 |>.trans h11 |>.trans h12
            |>.trans (ReachesLe.step h13) |>.trans h14 |>.trans h15).mono ?_
          have hord := order_le_encodeInput I
          have hna_le : (natBits a).length ≤ (natBits I.order).length := by
            simp only [natBits, List.length_map]; exact length_encodeNat_mono (by omega)
          have hnb_le : (natBits b).length ≤ (natBits I.order).length := by
            simp only [natBits, List.length_map]; exact length_encodeNat_mono (by omega)
          have hS3_nb : S3.numB.length = (natBits b).length := rfl
          have hS4_t1 : (S4.toFun .tmp1).length = (natBits b).length := by simp [S4, Stks.toFun]
          have hS7_c2 : (S7.toFun .cnt2).length = b := by simp [S7, Stks.toFun]
          have hS8_t2 : (S8.toFun .tmp2).length = a * I.order + b := by
            simp only [S8, S7, Stks.toFun, List.length_reverse, List.length_take]
            omega
          rw [hS3_nb, hS4_t1, hcol_len, hS7_c2, hS8_t2]
          have hab_mul : a * I.order ≤ I.order * I.order := Nat.mul_le_mul_right _ (by omega)
          have hab_nb : a * (2 * (natBits a).length + 2) ≤ I.order * (2 * (encodeInput I).length + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hbb_nb : b * (2 * (natBits b).length + 2) ≤ I.order * (2 * (encodeInput I).length + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hmin_b : min (natBits b).length (natBits I.order).length ≤ (natBits b).length := Nat.min_le_left _ _
          nlinarith
        · have h7 : selTM.step (scfg .c3_chkB { c with flag := decide (b < I.order) } S2) =
              some (scfg .c3_adv1 { c with ok := false, flag := false } S2) := by
            change some (TM2.stepAux (mainStmt .c3_chkB) _ S2.toFun) = _
            congr 1
            simp only [mainStmt, TM2.stepAux, hb, decide_false, Bool.cond_false, jumpMainWith, scfg, cleanCfg]
            rfl
          have hce : checkEdgeBool I a b = false := by simp [checkEdgeBool, ha, hb]
          refine ⟨false, natBits a, Or.inl rfl, ?_⟩
          rw [hce, Bool.and_false]
          have hS2_eq : { S2 with numA := natBits a } = S2 := by simp [S2, hnumA]
          rw [hS2_eq]
          refine (ReachesLe.step h5 |>.trans h6 |>.trans (ReachesLe.step h7)).mono ?_
          have hmin_b : min (natBits b).length (natBits I.order).length ≤ (natBits b).length := Nat.min_le_left _ _
          nlinarith
      · have h5 : selTM.step (scfg .c3_chkA { c with flag := decide (a < I.order) } S2) =
            some (scfg .c3_adv1 { c with ok := false, flag := false } S2) := by
          change some (TM2.stepAux (mainStmt .c3_chkA) _ S2.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, ha, decide_false, Bool.cond_false, jumpMainWith, scfg, cleanCfg]
          rfl
        have hce : checkEdgeBool I a b = false := by simp [checkEdgeBool, ha]
        refine ⟨false, natBits a, Or.inl rfl, ?_⟩
        rw [hce, Bool.and_false]
        have hS2_eq : { S2 with numA := natBits a } = S2 := by simp [S2, hnumA]
        rw [hS2_eq]
        exact (ReachesLe.step h5).mono (by omega)
    obtain ⟨flag1, numA_mid, hmid, h5⟩ := hadv
    let c1 := { c with ok := c.ok && checkEdgeBool I a b, flag := flag1 }
    let Smid := { S2 with numA := numA_mid }
    have h6 := call_drain (l := .c3_adv1) (ret := .c3_adv2) (s := .numA) rfl c1 Smid
    let S_a1 := { S2 with numA := [] }
    have hSa1 : Smid.set .numA [] = S_a1 := rfl
    rw [hSa1] at h6
    have h7 := call_move (l := .c3_adv2) (ret := .c3_adv3) (src := .numB) (dst := .tmp1)
      (by decide) rfl c1 S_a1
    let S_a2 := { S with curPath := pathEnc qs, numA := [], tmp1 := (natBits b).reverse }
    have hSa2 : ((S_a1.set .numB []).set .tmp1 ((S_a1.toFun .numB).reverse ++ S_a1.toFun .tmp1)) = S_a2 := by
      simp [S_a1, S2, S_a2, Stks.set, Stks.toFun, hnumB, htmp1]
    rw [hSa2] at h7
    have h8 := call_move (l := .c3_adv3) (ret := .c3_loop) (src := .tmp1) (dst := .numA)
      (by decide) rfl c1 S_a2
    let S_a3 := { S with curPath := pathEnc qs, numA := natBits b }
    have hSa3 : ((S_a2.set .tmp1 []).set .numA ((S_a2.toFun .tmp1).reverse ++ S_a2.toFun .numA)) = S_a3 := by
      simp [S_a2, S_a3, Stks.set, Stks.toFun, htmp1]
    rw [hSa3] at h8
    obtain ⟨flag2, hrec⟩ := ih c1 S_a3 b rfl rfl hnumB hnumC hnB hnU hadj hcnt1 hcnt2 htmp1 htmp2
    have hfin_c : { c1 with ok := c1.ok && checkAdjBool I (b :: qs), flag := flag2 } =
        { c with ok := c.ok && checkAdjBool I (a :: b :: qs), flag := flag2 } := by
      cases c; simp [c1, checkAdjBool, Bool.and_assoc]
    have hfin_s : { S_a3 with curPath := [], numA := [] } = { S with curPath := [], numA := [] } := rfl
    rw [hfin_c, hfin_s] at hrec
    refine ⟨flag2, (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4
      |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans hrec).mono ?_⟩
    have hlen_p : (pathEnc (b :: qs)).length = (natBits b).length + 1 + (pathEnc qs).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    have hmid_len : (Smid.toFun .numA).length ≤ (natBits a).length := by
      rcases hmid with rfl | rfl <;> simp [Smid, Stks.toFun]
    have hS1_t1 : (S1.toFun .tmp1).length = (natBits b).length := by simp [S1, Stks.toFun]
    have hSa1_nb : (S_a1.toFun .numB).length = (natBits b).length := rfl
    have hSa2_t1 : (S_a2.toFun .tmp1).length = (natBits b).length := by simp [S_a2, Stks.toFun]
    have hord := order_le_encodeInput I
    have hmin_a : min (natBits a).length (natBits I.order).length ≤ (natBits I.order).length := Nat.min_le_right _ _
    rw [hS1_t1, hSa1_nb, hSa2_t1]
    simp only [List.length_cons]
    nlinarith

private lemma run_check3 (I : RoutingInput) (c : Ctrl) (S : Stks) (p : List ℕ)
    (hcur : S.curPath = pathEnc p) (hbak : S.curPathBak = pathEnc p)
    (hnumA : S.numA = []) (hnumB : S.numB = []) (hnumC : S.numC = [])
    (hnB : S.nBits = natBits I.order) (hnU : S.nUnary = List.replicate I.order .blank)
    (hadj : S.adj = adjList I) (hcnt1 : S.cnt1 = []) (hcnt2 : S.cnt2 = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) :
    ∃ flag', ReachesLe (scfg .c3_start c S)
      (scfg .c4_start { c with ok := c.ok && checkAdjBool I p, flag := flag' }
        { S with curPathBak := [] })
      (p.length * (10 * ((encodeInput I).length + 1) ^ 2 + 40) + 16 * (pathEnc p).length + 20) := by
  cases p with
  | nil =>
    have h1 : selTM.step (scfg .c3_start c S) = some (scfg .c3_restore1 c S) := by
      change some (TM2.stepAux (mainStmt .c3_start) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
        List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMain, scfg, cleanCfg]
      rfl
    have h2 := call_move (l := .c3_restore1) (ret := .c3_restore2) (src := .curPathBak) (dst := .tmp1)
      (by decide) rfl c S
    have hS2 : ((S.set .curPathBak []).set .tmp1 ((S.toFun .curPathBak).reverse ++ S.toFun .tmp1)) =
        { S with curPathBak := [] } := by
      simp [Stks.set, Stks.toFun, hbak, htmp1, pathEnc]
    rw [hS2] at h2
    have h3 := call_move (l := .c3_restore2) (ret := .c4_start) (src := .tmp1) (dst := .curPath)
      (by decide) rfl c { S with curPathBak := [] }
    have hS3 : (({ S with curPathBak := [] }.set .tmp1 []).set .curPath
        (({ S with curPathBak := [] }.toFun .tmp1).reverse ++ { S with curPathBak := [] }.toFun .curPath)) =
        { S with curPathBak := [] } := by
      simp [Stks.set, Stks.toFun, htmp1]
    rw [hS3] at h3
    have hc : { c with ok := c.ok && checkAdjBool I [], flag := c.flag } = c := by
      cases c; simp [checkAdjBool]
    refine ⟨c.flag, ?_⟩
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2 |>.trans h3).mono (by simp [Stks.toFun, hbak, htmp1, pathEnc])
  | cons a ps =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits a <;> simp
    have h1 : selTM.step (scfg .c3_start c S) =
        some (primCfg (.moveUntil .comma .curPath .tmp1) c .c3_first .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c3_start) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .tmp1 (by decide) .c3_first c .eq none none S.toFun
      (natBits a) (pathEnc ps) (natBits_no_comma a)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc ps, tmp1 := (natBits a).reverse }
    have hS1 : ((S.set .curPath (pathEnc ps)).set .tmp1 ((natBits a).reverse ++ S.toFun .tmp1)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1]
    rw [hS1] at h2
    have h3 := call_move (l := .c3_first) (ret := .c3_loop) (src := .tmp1) (dst := .numA)
      (by decide) rfl c S1
    let S2 := { S with curPath := pathEnc ps, numA := natBits a }
    have hS2 : ((S1.set .tmp1 []).set .numA ((S1.toFun .tmp1).reverse ++ S1.toFun .numA)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hnumA]
    rw [hS2] at h3
    obtain ⟨flag', h4⟩ := run_c3_loop I c S2 a ps rfl rfl hnumB hnumC hnB hnU hadj hcnt1 hcnt2 htmp1 htmp2
    let c1 := { c with ok := c.ok && checkAdjBool I (a :: ps), flag := flag' }
    let S3 := { S with curPath := [] }
    have hS3 : { S2 with curPath := [], numA := [] } = S3 := by simp [S2, S3, hnumA]
    rw [hS3] at h4
    have h5 := call_move (l := .c3_restore1) (ret := .c3_restore2) (src := .curPathBak) (dst := .tmp1)
      (by decide) rfl c1 S3
    let S4 := { S with curPath := [], curPathBak := [], tmp1 := (pathEnc (a :: ps)).reverse }
    have hS4 : ((S3.set .curPathBak []).set .tmp1 ((S3.toFun .curPathBak).reverse ++ S3.toFun .tmp1)) = S4 := by
      simp [S3, S4, Stks.set, Stks.toFun, hbak, htmp1]
    rw [hS4] at h5
    have h6 := call_move (l := .c3_restore2) (ret := .c4_start) (src := .tmp1) (dst := .curPath)
      (by decide) rfl c1 S4
    have hS5 : ((S4.set .tmp1 []).set .curPath ((S4.toFun .tmp1).reverse ++ S4.toFun .curPath)) =
        { S with curPathBak := [] } := by
      cases S; simp only [S4, Stks.set, Stks.toFun, List.reverse_reverse, List.append_nil] at hcur htmp1 ⊢
      simp [hcur, htmp1]
    rw [hS5] at h6
    refine ⟨flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6).mono ?_⟩
    have hlen : (pathEnc (a :: ps)).length = (natBits a).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [S1, S3, S4, Stks.toFun, hbak, List.length_reverse, List.length_cons]
    nlinarith

/-! #### Check 4: Edge-Disjointness with Remaining Paths (`c4_start` → `p1_pathLoop`) -/

private def edgeMatchBool (a b u v : ℕ) : Bool :=
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

private def disjEdgePath (a b : ℕ) (q : List ℕ) : Bool :=
  (q.zip q.tail).all (fun e => !edgeMatchBool a b e.1 e.2)

private def disjEdgePaths (a b : ℕ) (qs : List (List ℕ)) : Bool :=
  qs.all (disjEdgePath a b)

private def disjPathPaths (p : List ℕ) (qs : List (List ℕ)) : Bool :=
  (p.zip p.tail).all (fun e => disjEdgePaths e.1 e.2 qs)

private lemma disjPathPaths_iff (p : List ℕ) (qs : List (List ℕ)) :
    disjPathPaths p qs = true ↔ ∀ q ∈ qs, Disjoint (pathEdges p) (pathEdges q) := by
  simp only [disjPathPaths, disjEdgePaths, disjEdgePath, edgeMatchBool,
    List.all_eq_true, Prod.forall, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h q hq
    rw [disjoint_pathEdges_iff]
    intro a b hab u v huv hor
    have := h a b hab q hq u v huv
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases this.1 with h' | h' <;> exact h' rfl
    · rcases this.2 with h' | h' <;> exact h' rfl
  · intro h a b hab q hq u v huv
    have hd := (disjoint_pathEdges_iff p q).mp (h q hq) a b hab u v huv
    constructor
    · by_cases h1 : a = u
      · right; intro h2; exact hd (Or.inl ⟨h1, h2⟩)
      · exact Or.inl h1
    · by_cases h1 : a = v
      · right; intro h2; exact hd (Or.inr ⟨h1, h2⟩)
      · exact Or.inl h1

private lemma run_c4_qInner (c : Ctrl) (S : Stks) (a b u : ℕ) (qs : List ℕ) (rest : List Alphabet)
    (hnumA : S.numA = (natBits a).reverse) (hnumB : S.numB = (natBits b).reverse)
    (hnumC : S.numC = (natBits u).reverse) (hnumD : S.numD = [])
    (hpD : S.pDelim = pathEnc qs ++ [Computability.Γ'.bra] ++ rest)
    (htmp1 : S.tmp1 = []) (htmp3 : S.tmp3 = []) :
    ∃ b1' flag', ReachesLe (scfg .c4_qInner c S)
      (scfg .c4_qOuter { c with ok := c.ok && disjEdgePath a b (u :: qs), b1 := b1', flag := flag' }
        { S with
          numC := []
          pDelim := rest
          tmp2 := (pathEnc qs ++ [Computability.Γ'.bra]).reverse ++ S.tmp2 })
      (16 * (pathEnc qs).length + 6 * (natBits u).length + 30 * qs.length + 3) := by
  induction qs generalizing u c S with
  | nil =>
    refine ⟨c.b1, c.flag, ?_⟩
    let S1 : Stks := { S with pDelim := rest, tmp2 := Computability.Γ'.bra :: S.tmp2 }
    have h1 : selTM.step (scfg .c4_qInner c S) =
        some (primCfg (.drain .numC) c .c4_qOuter .eq none none S1.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_qInner) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hpD, pathEnc, List.flatMap_nil, List.nil_append,
        List.singleton_append, List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true,
        callPrim, primCfg]
      rw [update_stks, update_stks]; rfl
    have h2 := run_drain .numC .c4_qOuter c .eq none none S1.toFun
    rw [update_stks] at h2
    have hc : { c with ok := c.ok && disjEdgePath a b [u], b1 := c.b1, flag := c.flag } = c := by
      cases c; simp [disjEdgePath]
    have hfin : S1.set .numC [] =
        { S with numC := [], pDelim := rest, tmp2 := (pathEnc [] ++ [Computability.Γ'.bra]).reverse ++ S.tmp2 } := by
      simp [S1, Stks.set, pathEnc]
    rw [hfin] at h2
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [S1, Stks.toFun, hnumC, pathEnc]; omega)
  | cons v vs ih =>
    have hhead_ne_bra : (S.toFun .pDelim).head? ≠ some .bra ∧ (S.toFun .pDelim).head?.isSome = true := by
      simp only [Stks.toFun, hpD, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases hnb : natBits v with
      | nil => simp
      | cons x xs =>
        have hx : x ≠ .bra := fun h => natBits_no_bra v (by rw [hnb, h]; exact List.mem_cons_self)
        simp [hx]
    have h1 : selTM.step (scfg .c4_qInner c S) =
        some (primCfg (.copyUntil .comma .pDelim .numD .tmp2) c .c4_eqAC .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_qInner) _ S.toFun) = _
      congr 1
      have hbeq : ((S.toFun .pDelim).head? == some .bra) = false := by simp [hhead_ne_bra.1]
      simp only [mainStmt, TM2.stepAux, hbeq, Bool.cond_false, hhead_ne_bra.2, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_copyUntil .comma .pDelim .numD .tmp2 (by decide) (by decide) (by decide)
      .c4_eqAC c .eq none none S.toFun (natBits v) (pathEnc vs ++ [Computability.Γ'.bra] ++ rest)
      (natBits_no_comma v)
      (by simp [Stks.toFun, hpD, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks, update_stks] at h2
    let S1 : Stks := { S with
      pDelim := pathEnc vs ++ [Computability.Γ'.bra] ++ rest
      numD := (natBits v).reverse
      tmp2 := (encodeNat v).reverse ++ S.tmp2 }
    have hS1 : (((S.set .pDelim (pathEnc vs ++ [Computability.Γ'.bra] ++ rest)).set .numD
        ((natBits v).reverse ++ S.toFun .numD)).set .tmp2
        ((natBits v ++ [Computability.Γ'.comma]).reverse ++ S.toFun .tmp2)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, hnumD, encodeNat_eq_natBits]
    rw [hS1] at h2
    have h3 := call_eq (l := .c4_eqAC) (ret := .c4_eqBD) (s1 := .numA) (s2 := .numC)
      (b1 := .tmp1) (b2 := .tmp3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c S1 htmp1 htmp3
    have heq_au : decide (S1.toFun .numA = S1.toFun .numC) = decide (a = u) := by
      simp only [S1, Stks.toFun, hnumA, hnumC]
      exact decide_eq_decide.mpr (List.reverse_injective.eq_iff.trans natBits_inj.eq_iff)
    rw [heq_au] at h3
    let c1 := { c with flag := decide (a = u) }
    have h4 := call_eq_with (l := .c4_eqBD) (ret := .c4_chk1) (s1 := .numB) (s2 := .numD)
      (b1 := .tmp1) (b2 := .tmp3) (f := fun c => { c with b1 := c.flag })
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c1 S1 htmp1 htmp3
    have heq_bv : decide (S1.toFun .numB = S1.toFun .numD) = decide (b = v) := by
      simp only [S1, Stks.toFun, hnumB]
      exact decide_eq_decide.mpr (List.reverse_injective.eq_iff.trans natBits_inj.eq_iff)
    rw [heq_bv] at h4
    let c2 := { c with b1 := decide (a = u), flag := decide (b = v) }
    have hc2 : { (fun c : Ctrl => { c with b1 := c.flag }) c1 with flag := decide (b = v) } = c2 := rfl
    rw [hc2] at h4
    have h5 := call_eq_with (l := .c4_chk1) (ret := .c4_eqBC) (s1 := .numA) (s2 := .numD)
      (b1 := .tmp1) (b2 := .tmp3) (f := fun c => { c with ok := c.ok && !(c.b1 && c.flag) })
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c2 S1 htmp1 htmp3
    have heq_av : decide (S1.toFun .numA = S1.toFun .numD) = decide (a = v) := by
      simp only [S1, Stks.toFun, hnumA]
      exact decide_eq_decide.mpr (List.reverse_injective.eq_iff.trans natBits_inj.eq_iff)
    rw [heq_av] at h5
    let c3 := { c with ok := c.ok && !(decide (a = u) && decide (b = v)), b1 := decide (a = u), flag := decide (a = v) }
    have hc3 : { (fun c : Ctrl => { c with ok := c.ok && !(c.b1 && c.flag) }) c2 with flag := decide (a = v) } = c3 := rfl
    rw [hc3] at h5
    have h6 := call_eq_with (l := .c4_eqBC) (ret := .c4_chk2) (s1 := .numB) (s2 := .numC)
      (b1 := .tmp1) (b2 := .tmp3) (f := fun c => { c with b1 := c.flag })
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl c3 S1 htmp1 htmp3
    have heq_bu : decide (S1.toFun .numB = S1.toFun .numC) = decide (b = u) := by
      simp only [S1, Stks.toFun, hnumB, hnumC]
      exact decide_eq_decide.mpr (List.reverse_injective.eq_iff.trans natBits_inj.eq_iff)
    rw [heq_bu] at h6
    let c4 := { c3 with b1 := decide (a = v), flag := decide (b = u) }
    have hc4 : { (fun c : Ctrl => { c with b1 := c.flag }) c3 with flag := decide (b = u) } = c4 := rfl
    rw [hc4] at h6
    have h7 := call_drain_with (l := .c4_chk2) (ret := .c4_qAdv1) (s := .numC)
      (f := fun c => { c with ok := c.ok && !(c.b1 && c.flag) }) rfl c4 S1
    let c5 := { c4 with ok := c.ok && !edgeMatchBool a b u v }
    have hc5 : { c4 with ok := c4.ok && !(c4.b1 && c4.flag) } = c5 := by
      cases c; simp [c5, c4, c3, edgeMatchBool, Bool.not_or, Bool.and_assoc]
    rw [hc5] at h7
    let S2 := { S1 with numC := [] }
    have h8 := call_move (l := .c4_qAdv1) (ret := .c4_qAdv2) (src := .numD) (dst := .tmp1)
      (by decide) rfl c5 S2
    let S3 := { S2 with numD := [], tmp1 := natBits v }
    have hS3 : ((S2.set .numD []).set .tmp1 ((S2.toFun .numD).reverse ++ S2.toFun .tmp1)) = S3 := by
      simp [S2, S1, S3, Stks.set, Stks.toFun, htmp1]
    rw [hS3] at h8
    have h9 := call_move (l := .c4_qAdv2) (ret := .c4_qInner) (src := .tmp1) (dst := .numC)
      (by decide) rfl c5 S3
    let S4 : Stks := { S with
      numC := (natBits v).reverse
      pDelim := pathEnc vs ++ [Computability.Γ'.bra] ++ rest
      tmp2 := (encodeNat v).reverse ++ S.tmp2 }
    have hS4 : ((S3.set .tmp1 []).set .numC ((S3.toFun .tmp1).reverse ++ S3.toFun .numC)) = S4 := by
      simp [S3, S2, S1, S4, Stks.set, Stks.toFun, hnumD, htmp1]
    rw [hS4] at h9
    obtain ⟨b1', flag', hrec⟩ := ih c5 S4 v hnumA hnumB rfl hnumD rfl htmp1 htmp3
    have hfin_c : { c5 with ok := c5.ok && disjEdgePath a b (v :: vs), b1 := b1', flag := flag' } =
        { c with ok := c.ok && disjEdgePath a b (u :: v :: vs), b1 := b1', flag := flag' } := by
      cases c; simp [c5, c4, c3, disjEdgePath, Bool.and_assoc]
    have hfin_s :
        { S4 with
          numC := []
          pDelim := rest
          tmp2 := (pathEnc vs ++ [Computability.Γ'.bra]).reverse ++ S4.tmp2 } =
        { S with
          numC := []
          pDelim := rest
          tmp2 := (pathEnc (v :: vs) ++ [Computability.Γ'.bra]).reverse ++ S.tmp2 } := by
      simp [S4, pathEnc, List.reverse_append, List.append_assoc]
    rw [hfin_c, hfin_s] at hrec
    refine ⟨b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4
      |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9 |>.trans hrec).mono ?_⟩
    have hlen : (pathEnc (v :: vs)).length = (natBits v).length + 1 + (pathEnc vs).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [S1, S2, S3, Stks.toFun, hnumC, List.length_reverse, List.length_cons]
    omega

private lemma run_c4_qOuter (c : Ctrl) (S : Stks) (a b : ℕ) (qs : List (List ℕ))
    (hnumA : S.numA = (natBits a).reverse) (hnumB : S.numB = (natBits b).reverse)
    (hnumC : S.numC = []) (hnumD : S.numD = [])
    (hpD : S.pDelim = pathsDelim qs) (htmp1 : S.tmp1 = []) (htmp3 : S.tmp3 = []) :
    ∃ b1' flag', ReachesLe (scfg .c4_qOuter c S)
      (scfg .c4_adv1 { c with ok := c.ok && disjEdgePaths a b qs, b1 := b1', flag := flag' }
        { S with pDelim := S.tmp2.reverse ++ pathsDelim qs, tmp2 := [] })
      (60 * (pathsDelim qs).length + S.tmp2.length + 2) := by
  induction qs generalizing c S with
  | nil =>
    refine ⟨c.b1, c.flag, ?_⟩
    have h1 : selTM.step (scfg .c4_qOuter c S) =
        some (primCfg (.move .tmp2 .pDelim) c .c4_adv1 .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_qOuter) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hpD, pathsDelim, List.flatMap_nil,
        List.head?_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_move .tmp2 .pDelim (by decide) .c4_adv1 c .eq none none S.toFun
    rw [update_stks, update_stks] at h2
    have hfin : ((S.set .tmp2 []).set .pDelim ((S.toFun .tmp2).reverse ++ S.toFun .pDelim)) =
        { S with pDelim := S.tmp2.reverse ++ pathsDelim [], tmp2 := [] } := by
      simp [Stks.set, Stks.toFun, hpD]
    rw [hfin] at h2
    have hc : { c with ok := c.ok && disjEdgePaths a b [], b1 := c.b1, flag := c.flag } = c := by
      cases c; simp [disjEdgePaths]
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun]; omega)
  | cons q qs ih =>
    cases q with
    | nil =>
      let S1 := { S with pDelim := pathsDelim qs, tmp2 := Computability.Γ'.bra :: S.tmp2 }
      have h1 : selTM.step (scfg .c4_qOuter c S) = some (scfg .c4_qOuter c S1) := by
        change some (TM2.stepAux (mainStmt .c4_qOuter) _ S.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, Stks.toFun, hpD, pathsDelim, List.flatMap_cons,
          pathEnc, List.flatMap_nil, List.nil_append, List.singleton_append, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true, jumpMain, scfg, cleanCfg]
        rw [update_stks, update_stks]; rfl
      obtain ⟨b1', flag', hrec⟩ := ih c S1 hnumA hnumB hnumC hnumD rfl htmp1 htmp3
      have hfin_c : { c with ok := c.ok && disjEdgePaths a b qs, b1 := b1', flag := flag' } =
          { c with ok := c.ok && disjEdgePaths a b ([] :: qs), b1 := b1', flag := flag' } := by
        cases c; simp [disjEdgePaths, disjEdgePath]
      have hfin_s : { S1 with pDelim := S1.tmp2.reverse ++ pathsDelim qs, tmp2 := [] } =
          { S with pDelim := S.tmp2.reverse ++ pathsDelim ([] :: qs), tmp2 := [] } := by
        simp [S1, pathsDelim, pathEnc, List.append_assoc]
      rw [hfin_c, hfin_s] at hrec
      refine ⟨b1', flag', (ReachesLe.step h1 |>.trans hrec).mono ?_⟩
      have hlen : (pathsDelim ([] :: qs)).length = 1 + (pathsDelim qs).length := by
        simp [pathsDelim, pathEnc]; omega
      have hS1_t2 : S1.tmp2.length = S.tmp2.length + 1 := by simp [S1]
      rw [hS1_t2]; omega
    | cons u us =>
      have hhead_ne_bra : (S.toFun .pDelim).head? ≠ some .bra ∧ (S.toFun .pDelim).head?.isSome = true := by
        simp only [Stks.toFun, hpD, pathsDelim, List.flatMap_cons, pathEnc, encodeNat_eq_natBits, List.append_assoc]
        cases hnb : natBits u with
        | nil => simp
        | cons x xs =>
          have hx : x ≠ .bra := fun h => natBits_no_bra u (by rw [hnb, h]; exact List.mem_cons_self)
          simp [hx]
      have h1 : selTM.step (scfg .c4_qOuter c S) =
          some (primCfg (.copyUntil .comma .pDelim .numC .tmp2) c .c4_qInner .eq none none S.toFun) := by
        change some (TM2.stepAux (mainStmt .c4_qOuter) _ S.toFun) = _
        congr 1
        have hbeq : ((S.toFun .pDelim).head? == some .bra) = false := by simp [hhead_ne_bra.1]
        simp only [mainStmt, TM2.stepAux, hhead_ne_bra.2, Bool.cond_true, hbeq, Bool.cond_false, callPrim, primCfg]
        rfl
      have h2 := run_copyUntil .comma .pDelim .numC .tmp2 (by decide) (by decide) (by decide)
        .c4_qInner c .eq none none S.toFun (natBits u) (pathEnc us ++ [Computability.Γ'.bra] ++ pathsDelim qs)
        (natBits_no_comma u)
        (by simp [Stks.toFun, hpD, pathsDelim, pathEnc, encodeNat_eq_natBits, List.append_assoc])
      rw [update_stks, update_stks, update_stks] at h2
      let S1 : Stks := { S with
        pDelim := pathEnc us ++ [Computability.Γ'.bra] ++ pathsDelim qs
        numC := (natBits u).reverse
        tmp2 := (encodeNat u).reverse ++ S.tmp2 }
      have hS1 : (((S.set .pDelim (pathEnc us ++ [Computability.Γ'.bra] ++ pathsDelim qs)).set .numC
          ((natBits u).reverse ++ S.toFun .numC)).set .tmp2
          ((natBits u ++ [Computability.Γ'.comma]).reverse ++ S.toFun .tmp2)) = S1 := by
        simp [S1, Stks.set, Stks.toFun, hnumC, encodeNat_eq_natBits]
      rw [hS1] at h2
      obtain ⟨b1_1, flag1, h3⟩ := run_c4_qInner c S1 a b u us (pathsDelim qs) hnumA hnumB rfl hnumD rfl htmp1 htmp3
      let c1 := { c with ok := c.ok && disjEdgePath a b (u :: us), b1 := b1_1, flag := flag1 }
      let S2 : Stks := { S with
        pDelim := pathsDelim qs
        tmp2 := (pathEnc us ++ [Computability.Γ'.bra]).reverse ++ (encodeNat u).reverse ++ S.tmp2 }
      have hS2 : { S1 with
          numC := []
          pDelim := pathsDelim qs
          tmp2 := (pathEnc us ++ [Computability.Γ'.bra]).reverse ++ S1.tmp2 } = S2 := by
        cases S; simp only [S1, S2, List.append_assoc] at hnumC ⊢; simp [hnumC]
      rw [hS2] at h3
      obtain ⟨b1', flag', hrec⟩ := ih c1 S2 hnumA hnumB hnumC hnumD rfl htmp1 htmp3
      have hfin_c : { c1 with ok := c1.ok && disjEdgePaths a b qs, b1 := b1', flag := flag' } =
          { c with ok := c.ok && disjEdgePaths a b ((u :: us) :: qs), b1 := b1', flag := flag' } := by
        cases c; simp [c1, disjEdgePaths, Bool.and_assoc]
      have hfin_s : { S2 with pDelim := S2.tmp2.reverse ++ pathsDelim qs, tmp2 := [] } =
          { S with pDelim := S.tmp2.reverse ++ pathsDelim ((u :: us) :: qs), tmp2 := [] } := by
        simp [S2, pathsDelim, pathEnc, List.reverse_append, List.append_assoc]
      rw [hfin_c, hfin_s] at hrec
      refine ⟨b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans hrec).mono ?_⟩
      have hlen : (pathsDelim ((u :: us) :: qs)).length =
          (natBits u).length + 1 + (pathEnc us).length + 1 + (pathsDelim qs).length := by
        simp [pathsDelim, pathEnc, encodeNat_eq_natBits]; omega
      have hus_le : us.length ≤ (pathEnc us).length := length_pathEnc_ge us
      have hS2_t2 : S2.tmp2.length = (pathEnc us).length + 1 + ((natBits u).length + 1) + S.tmp2.length := by
        simp [S2, encodeNat_eq_natBits]; omega
      rw [hS2_t2]; omega

private lemma run_c4_edgeLoop (c : Ctrl) (S : Stks) (a : ℕ) (ps : List ℕ) (qs : List (List ℕ))
    (hcur : S.curPath = pathEnc ps) (hnumA : S.numA = (natBits a).reverse)
    (hnumB : S.numB = []) (hnumC : S.numC = []) (hnumD : S.numD = [])
    (hpD : S.pDelim = pathsDelim qs)
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    ∃ b1' flag', ReachesLe (scfg .c4_edgeLoop c S)
      (scfg .p1_pathLoop { c with ok := c.ok && disjPathPaths (a :: ps) qs, b1 := b1', flag := flag' }
        { S with curPath := [], numA := [] })
      (ps.length * (60 * (pathsDelim qs).length + 12) + 4 * (pathEnc ps).length + (natBits a).length + 3) := by
  induction ps generalizing a c S with
  | nil =>
    refine ⟨c.b1, c.flag, ?_⟩
    have h1 : selTM.step (scfg .c4_edgeLoop c S) =
        some (primCfg (.drain .numA) c .p1_pathLoop .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_edgeLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
        List.head?_nil, Option.isSome_none, Bool.cond_false, callPrim, primCfg]
      rfl
    have h2 := run_drain .numA .p1_pathLoop c .eq none none S.toFun
    rw [update_stks] at h2
    have hfin : S.set .numA [] = { S with curPath := [], numA := [] } := by
      cases S; simp only [Stks.set] at hcur ⊢; simp [hcur, pathEnc]
    rw [hfin] at h2
    have hc : { c with ok := c.ok && disjPathPaths [a] qs, b1 := c.b1, flag := c.flag } = c := by
      cases c; simp [disjPathPaths]
    rw [hc]
    exact (ReachesLe.step h1 |>.trans h2).mono (by simp [Stks.toFun, hnumA]; omega)
  | cons b ps ih =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits b <;> simp
    have h1 : selTM.step (scfg .c4_edgeLoop c S) =
        some (primCfg (.moveUntil .comma .curPath .numB) c .c4_qOuter .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_edgeLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .numB (by decide) .c4_qOuter c .eq none none S.toFun
      (natBits b) (pathEnc ps) (natBits_no_comma b)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc ps, numB := (natBits b).reverse }
    have hS1 : ((S.set .curPath (pathEnc ps)).set .numB ((natBits b).reverse ++ S.toFun .numB)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, hnumB]
    rw [hS1] at h2
    obtain ⟨b1_1, flag1, h3⟩ := run_c4_qOuter c S1 a b qs hnumA rfl hnumC hnumD hpD htmp1 htmp3
    let c1 := { c with ok := c.ok && disjEdgePaths a b qs, b1 := b1_1, flag := flag1 }
    have hS1' : { S1 with pDelim := S1.tmp2.reverse ++ pathsDelim qs, tmp2 := [] } = S1 := by
      simp [S1, htmp2, hpD]
    rw [hS1'] at h3
    have h4 := call_drain (l := .c4_adv1) (ret := .c4_adv2) (s := .numA) rfl c1 S1
    let S2 := { S1 with numA := [] }
    have h5 := call_move (l := .c4_adv2) (ret := .c4_adv3) (src := .numB) (dst := .tmp1)
      (by decide) rfl c1 S2
    let S3 := { S2 with numB := [], tmp1 := natBits b }
    have hS3 : ((S2.set .numB []).set .tmp1 ((S2.toFun .numB).reverse ++ S2.toFun .tmp1)) = S3 := by
      simp [S2, S1, S3, Stks.set, Stks.toFun, htmp1]
    rw [hS3] at h5
    have h6 := call_move (l := .c4_adv3) (ret := .c4_edgeLoop) (src := .tmp1) (dst := .numA)
      (by decide) rfl c1 S3
    let S4 := { S with curPath := pathEnc ps, numA := (natBits b).reverse }
    have hS4 : ((S3.set .tmp1 []).set .numA ((S3.toFun .tmp1).reverse ++ S3.toFun .numA)) = S4 := by
      simp [S3, S2, S1, S4, Stks.set, Stks.toFun, hnumB, htmp1]
    rw [hS4] at h6
    obtain ⟨b1', flag', hrec⟩ := ih c1 S4 b rfl rfl hnumB hnumC hnumD hpD htmp1 htmp2 htmp3
    have hfin_c : { c1 with ok := c1.ok && disjPathPaths (b :: ps) qs, b1 := b1', flag := flag' } =
        { c with ok := c.ok && disjPathPaths (a :: b :: ps) qs, b1 := b1', flag := flag' } := by
      cases c; simp [c1, disjPathPaths, Bool.and_assoc]
    have hfin_s : { S4 with curPath := [], numA := [] } = { S with curPath := [], numA := [] } := rfl
    rw [hfin_c, hfin_s] at hrec
    refine ⟨b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4
      |>.trans h5 |>.trans h6 |>.trans hrec).mono ?_⟩
    have hlen : (pathEnc (b :: ps)).length = (natBits b).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [S1, S2, S3, Stks.toFun, hnumA, htmp2, List.length_reverse, List.length_nil, List.length_cons]
    have hring : (ps.length + 1) * (60 * (pathsDelim qs).length + 12) =
        ps.length * (60 * (pathsDelim qs).length + 12) + (60 * (pathsDelim qs).length + 12) := by ring
    omega

private lemma run_check4 (c : Ctrl) (S : Stks) (p : List ℕ) (qs : List (List ℕ))
    (hcur : S.curPath = pathEnc p) (hnumA : S.numA = []) (hnumB : S.numB = [])
    (hnumC : S.numC = []) (hnumD : S.numD = []) (hpD : S.pDelim = pathsDelim qs)
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    ∃ b1' flag', ReachesLe (scfg .c4_start c S)
      (scfg .p1_pathLoop { c with ok := c.ok && disjPathPaths p qs, b1 := b1', flag := flag' }
        { S with curPath := [] })
      (p.length * (60 * (pathsDelim qs).length + 12) + 5 * (pathEnc p).length + 5) := by
  cases p with
  | nil =>
    refine ⟨c.b1, c.flag, (ReachesLe.step ?_).mono (by omega)⟩
    change some (TM2.stepAux (mainStmt .c4_start) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hcur, pathEnc, List.flatMap_nil,
      List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMain, scfg, cleanCfg,
      disjPathPaths, List.tail_nil, List.zip_nil_right, List.all_nil, Bool.and_true]
    congr 1
    funext k; cases k <;> simp [Stks.toFun, hcur, pathEnc]
  | cons a ps =>
    have hne : (S.toFun .curPath).head?.isSome = true := by
      simp only [Stks.toFun, hcur, pathEnc, List.flatMap_cons, encodeNat_eq_natBits, List.append_assoc]
      cases natBits a <;> simp
    have h1 : selTM.step (scfg .c4_start c S) =
        some (primCfg (.moveUntil .comma .curPath .numA) c .c4_edgeLoop .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .c4_start) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .comma .curPath .numA (by decide) .c4_edgeLoop c .eq none none S.toFun
      (natBits a) (pathEnc ps) (natBits_no_comma a)
      (by simp [Stks.toFun, hcur, pathEnc, encodeNat_eq_natBits, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with curPath := pathEnc ps, numA := (natBits a).reverse }
    have hS1 : ((S.set .curPath (pathEnc ps)).set .numA ((natBits a).reverse ++ S.toFun .numA)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, hnumA]
    rw [hS1] at h2
    obtain ⟨b1', flag', h3⟩ := run_c4_edgeLoop c S1 a ps qs rfl rfl hnumB hnumC hnumD hpD htmp1 htmp2 htmp3
    have hfin : { S1 with curPath := [], numA := [] } = { S with curPath := [] } := by
      simp [S1, hnumA]
    rw [hfin] at h3
    refine ⟨b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3).mono ?_⟩
    have hlen : (pathEnc (a :: ps)).length = (natBits a).length + 1 + (pathEnc ps).length := by
      simp [pathEnc, encodeNat_eq_natBits]; omega
    simp only [List.length_cons]
    nlinarith

/-! #### Path Loop, Phase 1, Phase 2, and `selTM_spec` -/

private def feasibleBool (I : RoutingInput) : List (List ℕ) → Bool
  | [] => true
  | p :: qs =>
    checkDemandBool I p && decide p.Nodup && checkAdjBool I p && disjPathPaths p qs && feasibleBool I qs

private lemma feasibleBool_iff (I : RoutingInput) (ps : List (List ℕ)) :
    feasibleBool I ps = true ↔ Feasible I ps := by
  induction ps with
  | nil => simp [feasibleBool, feasible_nil]
  | cons p qs ih =>
    simp only [feasibleBool, Bool.and_eq_true, decide_eq_true_eq,
      checkDemandBool_iff, checkAdjBool_iff, disjPathPaths_iff, ih]
    simp only [Feasible, RoutesDemand, List.forall_mem_cons, List.pairwise_cons]
    tauto

private lemma run_pathLoop (I : RoutingInput) (B : ℕ) (c : Ctrl) (S : Stks) (ps : List (List ℕ))
    (hB : (pathsDelim ps).length ≤ B)
    (hpD : S.pDelim = pathsDelim ps)
    (hnB : S.nBits = natBits I.order) (hnU : S.nUnary = List.replicate I.order .blank)
    (hadj : S.adj = adjList I) (hdem : S.dem = demList I)
    (hcur : S.curPath = []) (hbak : S.curPathBak = [])
    (hnumA : S.numA = []) (hnumB : S.numB = []) (hnumC : S.numC = []) (hnumD : S.numD = [])
    (hcnt1 : S.cnt1 = []) (hcnt2 : S.cnt2 = [])
    (htmp1 : S.tmp1 = []) (htmp2 : S.tmp2 = []) (htmp3 : S.tmp3 = []) :
    ∃ found' b1' flag', ReachesLe (scfg .p1_pathLoop c S)
      (scfg .p1_finish { c with ok := c.ok && feasibleBool I ps, found := found', b1 := b1', flag := flag' }
        { S with pDelim := [] })
      ((pathsDelim ps).length * (50 * ((encodeInput I).length + 1) ^ 2 + 120 * (B + 1) + 200) + 1) := by
  induction ps generalizing c S with
  | nil =>
    refine ⟨c.found, c.b1, c.flag, (ReachesLe.step ?_).mono (by omega)⟩
    change some (TM2.stepAux (mainStmt .p1_pathLoop) _ S.toFun) = _
    congr 1
    simp only [mainStmt, TM2.stepAux, Stks.toFun, hpD, pathsDelim, List.flatMap_nil,
      List.head?_nil, Option.isSome_none, Bool.cond_false, jumpMain, scfg, cleanCfg,
      feasibleBool, Bool.and_true]
    congr 1
    funext k; cases k <;> simp [Stks.toFun, hpD, pathsDelim]
  | cons p qs ih =>
    have hlen_pD : (pathsDelim (p :: qs)).length = (pathEnc p).length + 1 + (pathsDelim qs).length := by
      simp [pathsDelim]; omega
    have hne : (S.toFun .pDelim).head?.isSome = true := by
      simp only [Stks.toFun, hpD, pathsDelim, List.flatMap_cons, List.append_assoc]
      cases pathEnc p <;> simp
    have h1 : selTM.step (scfg .p1_pathLoop c S) =
        some (primCfg (.moveUntil .bra .pDelim .tmp1) c .p1_pathDup .eq none none S.toFun) := by
      change some (TM2.stepAux (mainStmt .p1_pathLoop) _ S.toFun) = _
      congr 1
      simp only [mainStmt, TM2.stepAux, hne, Bool.cond_true, callPrim, primCfg]
      rfl
    have h2 := run_moveUntil .bra .pDelim .tmp1 (by decide) .p1_pathDup c .eq none none S.toFun
      (pathEnc p) (pathsDelim qs) (pathEnc_no_bra p)
      (by simp [Stks.toFun, hpD, pathsDelim, List.append_assoc])
    rw [update_stks, update_stks] at h2
    let S1 := { S with pDelim := pathsDelim qs, tmp1 := (pathEnc p).reverse }
    have hS1 : ((S.set .pDelim (pathsDelim qs)).set .tmp1 ((pathEnc p).reverse ++ S.toFun .tmp1)) = S1 := by
      simp [S1, Stks.set, Stks.toFun, htmp1]
    rw [hS1] at h2
    have h3 := call_dup (l := .p1_pathDup) (ret := .c1_start) (src := .tmp1) (d1 := .curPath) (d2 := .curPathBak)
      (by decide) (by decide) (by decide) rfl c S1
    let S2 : Stks := { S with pDelim := pathsDelim qs, curPath := pathEnc p, curPathBak := pathEnc p }
    have hS2 : (((S1.set .tmp1 []).set .curPath ((S1.toFun .tmp1).reverse ++ S1.toFun .curPath)).set
        .curPathBak ((S1.toFun .tmp1).reverse ++ S1.toFun .curPathBak)) = S2 := by
      simp [S1, S2, Stks.set, Stks.toFun, htmp1, hcur, hbak]
    rw [hS2] at h3
    cases p with
    | nil =>
      have h4 := run_check1 I c S2 [] rfl rfl hdem hnumA hnumB hnumC hnumD htmp1 htmp2 htmp3
      dsimp only at h4
      have hS2_eq : S2 = { S with pDelim := pathsDelim qs } := by
        simp [S2, pathEnc, hcur, hbak]
      rw [hS2_eq] at h3 h4
      obtain ⟨found', b1', flag', hrec⟩ := ih { c with ok := false } { S with pDelim := pathsDelim qs }
        (by omega) rfl hnB hnU hadj hdem hcur hbak hnumA hnumB hnumC hnumD hcnt1 hcnt2 htmp1 htmp2 htmp3
      have hfin_c : { c with ok := false && feasibleBool I qs, found := found', b1 := b1', flag := flag' } =
          { c with ok := c.ok && feasibleBool I ([] :: qs), found := found', b1 := b1', flag := flag' } := by
        cases c; simp [feasibleBool, checkDemandBool]
      have hfin_s : { { S with pDelim := pathsDelim qs } with pDelim := [] } = { S with pDelim := [] } := rfl
      rw [hfin_c, hfin_s] at hrec
      refine ⟨found', b1', flag', (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4 |>.trans hrec).mono ?_⟩
      simp only [S1, Stks.toFun, pathEnc, List.flatMap_nil, List.length_nil, List.length_reverse] at hlen_pD ⊢
      nlinarith
    | cons a p' =>
      have h4 := run_check1 I c S2 (a :: p') rfl rfl hdem hnumA hnumB hnumC hnumD htmp1 htmp2 htmp3
      dsimp only at h4
      obtain ⟨found1, b1_1, flag1, h4⟩ := h4
      let c1 := { c with ok := c.ok && checkDemandBool I (a :: p'), found := found1, b1 := b1_1, flag := flag1 }
      obtain ⟨flag2, h5⟩ := run_check2 c1 S2 (a :: p') rfl rfl hnumA hnumB htmp1 htmp2 htmp3
      let c2 := { c1 with ok := c1.ok && decide (a :: p').Nodup, flag := flag2 }
      obtain ⟨flag3, h6⟩ := run_check3 I c2 S2 (a :: p') rfl rfl hnumA hnumB hnumC hnB hnU hadj hcnt1 hcnt2 htmp1 htmp2
      let c3 := { c2 with ok := c2.ok && checkAdjBool I (a :: p'), flag := flag3 }
      let S3 := { S2 with curPathBak := [] }
      obtain ⟨b1_2, flag4, h7⟩ := run_check4 c3 S3 (a :: p') qs rfl hnumA hnumB hnumC hnumD rfl htmp1 htmp2 htmp3
      let c4 := { c3 with ok := c3.ok && disjPathPaths (a :: p') qs, b1 := b1_2, flag := flag4 }
      let S4 := { S with pDelim := pathsDelim qs }
      have hS4 : { S3 with curPath := [] } = S4 := by simp [S3, S2, S4, hcur, hbak]
      rw [hS4] at h7
      obtain ⟨found', b1', flag', hrec⟩ := ih c4 S4 (by omega) rfl hnB hnU hadj hdem
        hcur hbak hnumA hnumB hnumC hnumD hcnt1 hcnt2 htmp1 htmp2 htmp3
      have hfin_c : { c4 with ok := c4.ok && feasibleBool I qs, found := found', b1 := b1', flag := flag' } =
          { c with ok := c.ok && feasibleBool I ((a :: p') :: qs), found := found', b1 := b1', flag := flag' } := by
        cases c; simp [c4, c3, c2, c1, feasibleBool, Bool.and_assoc]
      have hfin_s : { S4 with pDelim := [] } = { S with pDelim := [] } := rfl
      rw [hfin_c, hfin_s] at hrec
      refine ⟨found', b1', flag',
        (ReachesLe.step h1 |>.trans h2 |>.trans h3 |>.trans h4
          |>.trans h5 |>.trans h6 |>.trans h7 |>.trans hrec).mono ?_⟩
      have hord := order_le_encodeInput I
      have hp_le_B : (pathEnc (a :: p')).length + 1 ≤ B := by omega
      have hqs_le_B : (pathsDelim qs).length ≤ B := by omega
      have hlen_ge : (a :: p').length ≤ (pathEnc (a :: p')).length := length_pathEnc_ge (a :: p')
      have hS1_t1 : (S1.toFun .tmp1).length = (pathEnc (a :: p')).length := by simp [S1, Stks.toFun]
      rw [hS1_t1]
      have hmul1 : ((pathEnc (a :: p')).length + 1) ^ 2 ≤ ((pathEnc (a :: p')).length + 1) * (B + 1) := by
        rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (a :: p').length * (10 * ((encodeInput I).length + 1) ^ 2 + 40) ≤
          ((pathEnc (a :: p')).length + 1) * (10 * ((encodeInput I).length + 1) ^ 2 + 40) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul3 : (a :: p').length * (60 * (pathsDelim qs).length + 12) ≤
          ((pathEnc (a :: p')).length + 1) * (60 * (B + 1) + 12) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmul4 : (demList I).length ≤ ((pathEnc (a :: p')).length + 1) * ((encodeInput I).length + 1) ^ 2 := by
        have h1' : (demList I).length ≤ ((encodeInput I).length + 1) ^ 2 := by nlinarith
        exact le_trans h1' (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith

private lemma run_phase1_pass (I : RoutingInput) (phase : Bool) (c : Ctrl)
    (ps1 ps2 : List (List ℕ)) (hph : c.phase = phase) :
    let curPs := if phase then ps2 else ps1
    let c1' := if !phase then (if feasibleBool I ps1 then ps1 else []) else ps1
    let c2' := if phase then (if feasibleBool I ps2 then ps2 else []) else ps2
    let nextL : MainL := if phase then .p2_len1_1 else .p1_start
    ∃ c', c'.phase = true ∧
      ReachesLe (scfg .p1_start c (baseStks I (encodePaths ps1) (encodePaths ps2)))
        (scfg nextL c' (baseStks I (encodePaths c1') (encodePaths c2')))
        ((encodePaths curPs).length * (50 * ((encodeInput I).length + 1) ^ 2 + 130 * ((encodePaths curPs).length + 1) + 220) + 40) := by
  intro curPs c1' c2' nextL
  let P1 := encodePaths ps1
  let P2 := encodePaths ps2
  let S0 := baseStks I P1 P2
  -- Step 1: copy P1 (phase=false) or P2 (phase=true) onto inp while preserving P1, P2
  have hcopy : ReachesLe (scfg .p1_start c S0)
      (scfg .p1_skipNumPaths { c with ok := true } { S0 with inp := encodePaths curPs })
      (2 * (encodePaths curPs).length + 6) := by
    cases phase
    · simp only [curPs, Bool.false_eq_true, ↓reduceIte]
      have h1 : selTM.step (scfg .p1_start c S0) =
          some (primCfg (.move .p1 .tmp1) { c with ok := true } .p1_dupP .eq none none S0.toFun) := by
        change some (TM2.stepAux (mainStmt .p1_start) _ S0.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, hph, Bool.cond_false, callPrimWith, primCfg]
        rfl
      have h2 := run_move .p1 .tmp1 (by decide) .p1_dupP { c with ok := true } .eq none none S0.toFun
      rw [update_stks, update_stks] at h2
      let S1 := { S0 with p1 := [], tmp1 := P1.reverse }
      have hS1 : ((S0.set .p1 []).set .tmp1 ((S0.toFun .p1).reverse ++ S0.toFun .tmp1)) = S1 := by
        simp [S0, S1, baseStks, Stks.set, Stks.toFun]
      rw [hS1] at h2
      have h3 : selTM.step (scfg .p1_dupP { c with ok := true } S1) =
          some (primCfg (.dup .tmp1 .p1 .inp) { c with ok := true } .p1_skipNumPaths .eq none none S1.toFun) := by
        change some (TM2.stepAux (mainStmt .p1_dupP) _ S1.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, hph, Bool.cond_false, callPrim, primCfg]
        rfl
      have h4 := run_dup .tmp1 .p1 .inp (by decide) (by decide) (by decide)
        .p1_skipNumPaths { c with ok := true } .eq none none S1.toFun
      rw [update_stks, update_stks, update_stks] at h4
      have hS2 : (((S1.set .tmp1 []).set .p1 ((S1.toFun .tmp1).reverse ++ S1.toFun .p1)).set
          .inp ((S1.toFun .tmp1).reverse ++ S1.toFun .inp)) = { S0 with inp := P1 } := by
        simp [S1, S0, baseStks, Stks.set, Stks.toFun]
      rw [hS2] at h4
      exact (ReachesLe.step h1 |>.trans h2 |>.trans (ReachesLe.step h3) |>.trans h4).mono
        (by simp [S0, S1, baseStks, Stks.toFun, P1]; omega)
    · simp only [curPs, ↓reduceIte]
      have h1 : selTM.step (scfg .p1_start c S0) =
          some (primCfg (.move .p2 .tmp1) { c with ok := true } .p1_dupP .eq none none S0.toFun) := by
        change some (TM2.stepAux (mainStmt .p1_start) _ S0.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, hph, Bool.cond_true, callPrimWith, primCfg]
        rfl
      have h2 := run_move .p2 .tmp1 (by decide) .p1_dupP { c with ok := true } .eq none none S0.toFun
      rw [update_stks, update_stks] at h2
      let S1 := { S0 with p2 := [], tmp1 := P2.reverse }
      have hS1 : ((S0.set .p2 []).set .tmp1 ((S0.toFun .p2).reverse ++ S0.toFun .tmp1)) = S1 := by
        simp [S0, S1, baseStks, Stks.set, Stks.toFun]
      rw [hS1] at h2
      have h3 : selTM.step (scfg .p1_dupP { c with ok := true } S1) =
          some (primCfg (.dup .tmp1 .p2 .inp) { c with ok := true } .p1_skipNumPaths .eq none none S1.toFun) := by
        change some (TM2.stepAux (mainStmt .p1_dupP) _ S1.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, hph, Bool.cond_true, callPrim, primCfg]
        rfl
      have h4 := run_dup .tmp1 .p2 .inp (by decide) (by decide) (by decide)
        .p1_skipNumPaths { c with ok := true } .eq none none S1.toFun
      rw [update_stks, update_stks, update_stks] at h4
      have hS2 : (((S1.set .tmp1 []).set .p2 ((S1.toFun .tmp1).reverse ++ S1.toFun .p2)).set
          .inp ((S1.toFun .tmp1).reverse ++ S1.toFun .inp)) = { S0 with inp := P2 } := by
        simp [S1, S0, baseStks, Stks.set, Stks.toFun]
      rw [hS2] at h4
      exact (ReachesLe.step h1 |>.trans h2 |>.trans (ReachesLe.step h3) |>.trans h4).mono
        (by simp [S0, S1, baseStks, Stks.toFun, P2]; omega)
  -- Step 2: skipNumPaths + parseLoop + pathLoop
  let tailP := curPs.flatMap (fun p => encodeNat p.length ++ pathEnc p)
  have hskip := call_skipUntil (l := .p1_skipNumPaths) (ret := .p1_parseLoop) (d := .comma) (src := .inp)
    rfl { c with ok := true } { S0 with inp := encodePaths curPs }
    (natBits curPs.length) tailP (natBits_no_comma curPs.length)
    (by simp [Stks.toFun, encodePaths, encodeNat_eq_natBits, tailP, pathEnc, List.append_assoc])
  let S_parse := { S0 with inp := tailP }
  have hparse := run_p1_parseLoop { c with ok := true } S_parse curPs rfl rfl rfl rfl rfl
  let S_delim := { S0 with pDelim := pathsDelim curPs }
  have hS_delim : { S_parse with inp := [], tmp2 := [], pDelim := S_parse.tmp2.reverse ++ pathsDelim curPs } = S_delim := by
    simp [S_parse, S_delim, S0, baseStks]
  rw [hS_delim] at hparse
  obtain ⟨found', b1', flag', hloop⟩ := run_pathLoop I (pathsDelim curPs).length
    { c with ok := true } S_delim curPs le_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let c_fin := { c with ok := feasibleBool I curPs, found := found', b1 := b1', flag := flag' }
  have hc_fin : { c with ok := true && feasibleBool I curPs, found := found', b1 := b1', flag := flag' } = c_fin := by
    simp [c_fin]
  have hS0' : { S_delim with pDelim := [] } = S0 := rfl
  rw [hc_fin, hS0'] at hloop
  -- Step 3: p1_finish
  have hfin : ∃ c', c'.phase = true ∧
      ReachesLe (scfg .p1_finish c_fin S0)
        (scfg nextL c' (baseStks I (encodePaths c1') (encodePaths c2')))
        ((encodePaths curPs).length + 4) := by
    cases phase
    · simp only [curPs, c1', c2', nextL, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at c_fin ⊢
      cases hok : feasibleBool I ps1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : selTM.step (scfg .p1_finish c_fin S0) =
            some (primCfg (.drain .p1) c_fin .p1_pushP1 .eq none none S0.toFun) := by
          change some (TM2.stepAux (mainStmt .p1_finish) _ S0.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, c_fin, curPs, hph, hok, Bool.false_eq_true, ↓reduceIte,
            Bool.cond_false, callPrim, primCfg]
          rfl
        have hf2 := run_drain .p1 .p1_pushP1 c_fin .eq none none S0.toFun
        rw [update_stks] at hf2
        let S_d := S0.set .p1 []
        have hf3 : selTM.step (scfg .p1_pushP1 c_fin S_d) =
            some (scfg .p1_start { c_fin with phase := true } (baseStks I (encodePaths []) P2)) := by
          change some (TM2.stepAux (mainStmt .p1_pushP1) _ S_d.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, jumpMainWith, scfg, cleanCfg]
          rw [update_stks]
          congr 1
        refine ⟨{ c_fin with phase := true }, rfl,
          (ReachesLe.step hf1 |>.trans hf2 |>.trans (ReachesLe.step hf3)).mono ?_⟩
        simp [S0, baseStks, Stks.toFun, P1]; omega
      · simp only [↓reduceIte]
        have hf1 : selTM.step (scfg .p1_finish c_fin S0) =
            some (scfg .p1_start { c_fin with phase := true } S0) := by
          change some (TM2.stepAux (mainStmt .p1_finish) _ S0.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, c_fin, curPs, hph, hok, Bool.false_eq_true, ↓reduceIte,
            Bool.cond_false, Bool.cond_true, jumpMainWith, scfg, cleanCfg]
          rfl
        exact ⟨{ c_fin with phase := true }, rfl, (ReachesLe.step hf1).mono (by omega)⟩
    · simp only [curPs, c1', c2', nextL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at c_fin ⊢
      cases hok : feasibleBool I ps2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : selTM.step (scfg .p1_finish c_fin S0) =
            some (primCfg (.drain .p2) c_fin .p1_pushP2 .eq none none S0.toFun) := by
          change some (TM2.stepAux (mainStmt .p1_finish) _ S0.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, c_fin, curPs, hph, hok, ↓reduceIte, Bool.cond_true,
            Bool.cond_false, callPrim, primCfg]
          rfl
        have hf2 := run_drain .p2 .p1_pushP2 c_fin .eq none none S0.toFun
        rw [update_stks] at hf2
        let S_d := S0.set .p2 []
        have hf3 : selTM.step (scfg .p1_pushP2 c_fin S_d) =
            some (scfg .p2_len1_1 c_fin (baseStks I P1 (encodePaths []))) := by
          change some (TM2.stepAux (mainStmt .p1_pushP2) _ S_d.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, jumpMain, scfg, cleanCfg]
          rw [update_stks]
          congr 1
        refine ⟨c_fin, hph,
          (ReachesLe.step hf1 |>.trans hf2 |>.trans (ReachesLe.step hf3)).mono ?_⟩
        simp [S0, baseStks, Stks.toFun, P2]; omega
      · simp only [↓reduceIte]
        have hf1 : selTM.step (scfg .p1_finish c_fin S0) =
            some (scfg .p2_len1_1 c_fin S0) := by
          change some (TM2.stepAux (mainStmt .p1_finish) _ S0.toFun) = _
          congr 1
          simp only [mainStmt, TM2.stepAux, c_fin, curPs, hph, hok, ↓reduceIte, Bool.cond_true,
            jumpMain, scfg, cleanCfg]
          rfl
        exact ⟨c_fin, hph, (ReachesLe.step hf1).mono (by omega)⟩
  obtain ⟨c', hc', hfin⟩ := hfin
  refine ⟨c', hc', (hcopy.trans hskip |>.trans hparse |>.trans hloop |>.trans hfin).mono ?_⟩
  have hpD_le : (pathsDelim curPs).length ≤ (encodePaths curPs).length := length_pathsDelim_le curPs
  have hlen_ep : (encodePaths curPs).length = (natBits curPs.length).length + 1 + tailP.length := by
    simp [encodePaths, encodeNat_eq_natBits, tailP, pathEnc]; omega
  have hS_parse_inp : S_parse.inp.length = tailP.length := rfl
  have hS_parse_t2 : S_parse.tmp2.length = 0 := rfl
  rw [hS_parse_inp, hS_parse_t2]
  have hmul_pD : (pathsDelim curPs).length * (50 * ((encodeInput I).length + 1) ^ 2 + 120 * ((pathsDelim curPs).length + 1) + 200) ≤
      (encodePaths curPs).length * (50 * ((encodeInput I).length + 1) ^ 2 + 120 * ((encodePaths curPs).length + 1) + 200) :=
    Nat.mul_le_mul hpD_le (by omega)
  have hsq : (tailP.length + 1) ^ 2 ≤ ((encodePaths curPs).length) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith

private lemma run_phase2 (I : RoutingInput) (c : Ctrl) (c1 c2 : List (List ℕ)) :
    ReachesLe (scfg .p2_len1_1 c (baseStks I (encodePaths c1) (encodePaths c2)))
      (haltList selTM (encodePaths (if c1.length < c2.length then c2 else c1)))
      (12 * (encodePaths c1).length + 12 * (encodePaths c2).length + 4 * (encodeInput I).length + 60) := by
  let P1 := encodePaths c1
  let P2 := encodePaths c2
  let t1 := c1.flatMap (fun p => encodeNat p.length ++ pathEnc p)
  let t2 := c2.flatMap (fun p => encodeNat p.length ++ pathEnc p)
  let S0 := baseStks I P1 P2
  have h1 := call_copyUntil (l := .p2_len1_1) (ret := .p2_len1_2) (d := .comma)
    (src := .p1) (dst := .tmp1) (bak := .tmp2) (by decide) (by decide) (by decide)
    rfl c S0 (natBits c1.length) t1 (natBits_no_comma c1.length)
    (by simp [S0, baseStks, Stks.toFun, P1, encodePaths, encodeNat_eq_natBits, t1, pathEnc, List.append_assoc])
  let S1 : Stks := { S0 with p1 := t1, tmp1 := (natBits c1.length).reverse, tmp2 := (encodeNat c1.length).reverse }
  have hS1 : (((S0.set .p1 t1).set .tmp1 ((natBits c1.length).reverse ++ S0.toFun .tmp1)).set .tmp2
      ((natBits c1.length ++ [Computability.Γ'.comma]).reverse ++ S0.toFun .tmp2)) = S1 := by
    simp [S0, S1, baseStks, Stks.set, Stks.toFun, encodeNat_eq_natBits]
  rw [hS1] at h1
  have h2 := call_move (l := .p2_len1_2) (ret := .p2_len1_3) (src := .tmp2) (dst := .p1) (by decide) rfl c S1
  let S2 : Stks := { S0 with tmp1 := (natBits c1.length).reverse }
  have hS2 : ((S1.set .tmp2 []).set .p1 ((S1.toFun .tmp2).reverse ++ S1.toFun .p1)) = S2 := by
    simp [S1, S2, S0, baseStks, Stks.set, Stks.toFun, P1, encodePaths, t1, pathEnc]
  rw [hS2] at h2
  have h3 := call_move (l := .p2_len1_3) (ret := .p2_len2_1) (src := .tmp1) (dst := .numA) (by decide) rfl c S2
  let S3 : Stks := { S0 with numA := natBits c1.length }
  have hS3 : ((S2.set .tmp1 []).set .numA ((S2.toFun .tmp1).reverse ++ S2.toFun .numA)) = S3 := by
    simp [S2, S3, S0, baseStks, Stks.set, Stks.toFun]
  rw [hS3] at h3
  have h4 := call_copyUntil (l := .p2_len2_1) (ret := .p2_len2_2) (d := .comma)
    (src := .p2) (dst := .tmp1) (bak := .tmp2) (by decide) (by decide) (by decide)
    rfl c S3 (natBits c2.length) t2 (natBits_no_comma c2.length)
    (by simp [S3, S0, baseStks, Stks.toFun, P2, encodePaths, encodeNat_eq_natBits, t2, pathEnc, List.append_assoc])
  let S4 : Stks := { S3 with p2 := t2, tmp1 := (natBits c2.length).reverse, tmp2 := (encodeNat c2.length).reverse }
  have hS4 : (((S3.set .p2 t2).set .tmp1 ((natBits c2.length).reverse ++ S3.toFun .tmp1)).set .tmp2
      ((natBits c2.length ++ [Computability.Γ'.comma]).reverse ++ S3.toFun .tmp2)) = S4 := by
    simp [S3, S4, S0, baseStks, Stks.set, Stks.toFun, encodeNat_eq_natBits]
  rw [hS4] at h4
  have h5 := call_move (l := .p2_len2_2) (ret := .p2_len2_3) (src := .tmp2) (dst := .p2) (by decide) rfl c S4
  let S5 : Stks := { S3 with tmp1 := (natBits c2.length).reverse }
  have hS5 : ((S4.set .tmp2 []).set .p2 ((S4.toFun .tmp2).reverse ++ S4.toFun .p2)) = S5 := by
    simp [S4, S5, S3, S0, baseStks, Stks.set, Stks.toFun, P2, encodePaths, t2, pathEnc]
  rw [hS5] at h5
  have h6 := call_move (l := .p2_len2_3) (ret := .p2_lt) (src := .tmp1) (dst := .numB) (by decide) rfl c S5
  let S6 : Stks := { S0 with numA := natBits c1.length, numB := natBits c2.length }
  have hS6 : ((S5.set .tmp1 []).set .numB ((S5.toFun .tmp1).reverse ++ S5.toFun .numB)) = S6 := by
    simp [S5, S6, S3, S0, baseStks, Stks.set, Stks.toFun]
  rw [hS6] at h6
  have h7 := call_lt (l := .p2_lt) (ret := .p2_d1) (s1 := .numA) (s2 := .numB)
    (b1 := .tmp1) (b2 := .tmp2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl c S6 rfl rfl c1.length c2.length rfl rfl
  let c1_f := { c with flag := decide (c1.length < c2.length) }
  have hd1 := call_drain (l := .p2_d1) (ret := .p2_d2) (s := .numA) rfl c1_f S6
  let Sd1 : Stks := { S0 with numB := natBits c2.length }
  have hd2 := call_drain (l := .p2_d2) (ret := .p2_d3) (s := .numB) rfl c1_f Sd1
  have hd3 := call_drain (l := .p2_d3) (ret := .p2_d4) (s := .nBits) rfl c1_f S0
  let Sd3 : Stks := { S0 with nBits := [] }
  have hd4 := call_drain (l := .p2_d4) (ret := .p2_d5) (s := .nUnary) rfl c1_f Sd3
  let Sd4 : Stks := { Sd3 with nUnary := [] }
  have hd5 := call_drain (l := .p2_d5) (ret := .p2_d6) (s := .adj) rfl c1_f Sd4
  let Sd5 : Stks := { Sd4 with adj := [] }
  have hd6 := call_drain (l := .p2_d6) (ret := .p2_choose) (s := .dem) rfl c1_f Sd5
  let Sd6 : Stks := { p1 := P1, p2 := P2 }
  have hSd6 : Sd5.set .dem [] = Sd6 := by simp [Sd5, Sd4, Sd3, S0, baseStks, Sd6, Stks.set]
  rw [hSd6] at hd6
  have hchoose : ReachesLe (scfg .p2_choose c1_f Sd6)
      (haltList selTM (encodePaths (if c1.length < c2.length then c2 else c1)))
      (3 * P1.length + 3 * P2.length + 10) := by
    by_cases hlt : c1.length < c2.length
    · simp only [hlt, ↓reduceIte]
      have hc1 : selTM.step (scfg .p2_choose c1_f Sd6) =
          some (primCfg (.drain .p1) c1_f .p2_outP2_1 .eq none none Sd6.toFun) := by
        change some (TM2.stepAux (mainStmt .p2_choose) _ Sd6.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, c1_f, hlt, decide_true, Bool.cond_true, callPrim, primCfg]
        rfl
      have hc2 := run_drain .p1 .p2_outP2_1 c1_f .eq none none Sd6.toFun
      rw [update_stks] at hc2
      let Sc2 : Stks := { p2 := P2 }
      have hc3 := call_move (l := .p2_outP2_1) (ret := .p2_out2) (src := .p2) (dst := .tmp1) (by decide) rfl c1_f Sc2
      let Sc3 : Stks := { tmp1 := P2.reverse }
      have hSc3 : ((Sc2.set .p2 []).set .tmp1 ((Sc2.toFun .p2).reverse ++ Sc2.toFun .tmp1)) = Sc3 := by
        simp [Sc2, Sc3, Stks.set, Stks.toFun]
      rw [hSc3] at hc3
      have hc4 := call_move (l := .p2_out2) (ret := .p2_halt) (src := .tmp1) (dst := .out) (by decide) rfl c1_f Sc3
      let Sc4 : Stks := { out := P2 }
      have hSc4 : ((Sc3.set .tmp1 []).set .out ((Sc3.toFun .tmp1).reverse ++ Sc3.toFun .out)) = Sc4 := by
        simp [Sc3, Sc4, Stks.set, Stks.toFun]
      rw [hSc4] at hc4
      have hc5 : selTM.step (scfg .p2_halt c1_f Sc4) = some (haltList selTM P2) := by
        change some (TM2.stepAux (mainStmt .p2_halt) _ Sc4.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, haltList, selTM]
        congr 1
        funext k; cases k <;> (simp [Sc4, Stks.toFun]; try rfl)
      refine (ReachesLe.step hc1 |>.trans hc2 |>.trans hc3 |>.trans hc4 |>.trans (ReachesLe.step hc5)).mono ?_
      simp [Sd6, Sc2, Sc3, Stks.toFun]; omega
    · simp only [hlt, ↓reduceIte]
      have hc1 : selTM.step (scfg .p2_choose c1_f Sd6) =
          some (primCfg (.drain .p2) c1_f .p2_outP1_1 .eq none none Sd6.toFun) := by
        change some (TM2.stepAux (mainStmt .p2_choose) _ Sd6.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, c1_f, hlt, decide_false, Bool.cond_false, callPrim, primCfg]
        rfl
      have hc2 := run_drain .p2 .p2_outP1_1 c1_f .eq none none Sd6.toFun
      rw [update_stks] at hc2
      let Sc2 : Stks := { p1 := P1 }
      have hc3 := call_move (l := .p2_outP1_1) (ret := .p2_out2) (src := .p1) (dst := .tmp1) (by decide) rfl c1_f Sc2
      let Sc3 : Stks := { tmp1 := P1.reverse }
      have hSc3 : ((Sc2.set .p1 []).set .tmp1 ((Sc2.toFun .p1).reverse ++ Sc2.toFun .tmp1)) = Sc3 := by
        simp [Sc2, Sc3, Stks.set, Stks.toFun]
      rw [hSc3] at hc3
      have hc4 := call_move (l := .p2_out2) (ret := .p2_halt) (src := .tmp1) (dst := .out) (by decide) rfl c1_f Sc3
      let Sc4 : Stks := { out := P1 }
      have hSc4 : ((Sc3.set .tmp1 []).set .out ((Sc3.toFun .tmp1).reverse ++ Sc3.toFun .out)) = Sc4 := by
        simp [Sc3, Sc4, Stks.set, Stks.toFun]
      rw [hSc4] at hc4
      have hc5 : selTM.step (scfg .p2_halt c1_f Sc4) = some (haltList selTM P1) := by
        change some (TM2.stepAux (mainStmt .p2_halt) _ Sc4.toFun) = _
        congr 1
        simp only [mainStmt, TM2.stepAux, haltList, selTM]
        congr 1
        funext k; cases k <;> (simp [Sc4, Stks.toFun]; try rfl)
      refine (ReachesLe.step hc1 |>.trans hc2 |>.trans hc3 |>.trans hc4 |>.trans (ReachesLe.step hc5)).mono ?_
      simp [Sd6, Sc2, Sc3, Stks.toFun]; omega
  have hS6_d : S6.set .numA [] = Sd1 := rfl
  have hSd1_d : Sd1.set .numB [] = S0 := rfl
  rw [hS6_d] at hd1; rw [hSd1_d] at hd2
  refine (h1.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7
    |>.trans hd1 |>.trans hd2 |>.trans hd3 |>.trans hd4 |>.trans hd5 |>.trans hd6 |>.trans hchoose).mono ?_
  have hord := order_le_encodeInput I
  have hadj_len : (adjList I).length = I.order * I.order := adjMatrix_def I
  have hnb1 : (natBits c1.length).length ≤ P1.length := by
    simp [P1, encodePaths, encodeNat_eq_natBits]
  have hnb2 : (natBits c2.length).length ≤ P2.length := by
    simp [P2, encodePaths, encodeNat_eq_natBits]
  simp only [S0, S1, S2, S4, S5, S6, Sd1, Sd3, Sd4, Sd5, baseStks, Stks.toFun, P1, P2,
    encodeNat_eq_natBits, List.length_reverse, List.length_append, List.length_singleton,
    List.length_replicate, hadj_len] at hnb1 hnb2 ⊢
  omega

private noncomputable def selPoly : Polynomial ℕ :=
  Polynomial.C 400 * Polynomial.X ^ 3 + Polynomial.C 600 * Polynomial.X ^ 2 +
    Polynomial.C 600 * Polynomial.X + Polynomial.C 400

private lemma selTM_spec (I : RoutingInput) (ps1 ps2 : List (List ℕ)) :
    let inp := encodeInput I ++ [.bra] ++ encodePaths ps1 ++ [.bra] ++ encodePaths ps2
    let c1 := if feasibleBool I ps1 then ps1 else []
    let c2 := if feasibleBool I ps2 then ps2 else []
    let ans := if c1.length < c2.length then c2 else c1
    ∃ steps, steps ≤ selPoly.eval inp.length ∧
      (flip bind selTM.step)^[steps] (some (initList selTM inp)) = some (haltList selTM (encodePaths ans)) := by
  intro inp c1 c2 ans
  have hinit : initList selTM inp = scfg .p0_nBits1 {} { inp := inp } := by
    simp only [initList, scfg, cleanCfg, selTM]
    congr 1
    funext k; cases k <;> (simp [Stks.toFun]; try rfl)
  have h0 := run_phase0 I ps1 ps2
  obtain ⟨c_mid, hcm, h1a⟩ := run_phase1_pass I false {} ps1 ps2 rfl
  simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at h1a
  obtain ⟨c_end, _, h1b⟩ := run_phase1_pass I true c_mid c1 ps2 hcm
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1b
  have h2 := run_phase2 I c_end c1 c2
  have htot := h0.trans h1a |>.trans h1b |>.trans h2
  have hc1_le : (encodePaths c1).length ≤ (encodePaths ps1).length + 1 := by
    dsimp only [c1]
    split_ifs
    · omega
    · simp [encodePaths, encodeNat, encodeNat_bits_zero]
  have hc2_le : (encodePaths c2).length ≤ (encodePaths ps2).length + 1 := by
    dsimp only [c2]
    split_ifs
    · omega
    · simp [encodePaths, encodeNat, encodeNat_bits_zero]
  have hinp_len : inp.length = (encodeInput I).length + 1 + (encodePaths ps1).length + 1 + (encodePaths ps2).length := by
    change (encodeInput I ++ [Computability.Γ'.bra] ++ encodePaths ps1 ++ [Computability.Γ'.bra] ++ encodePaths ps2).length = _
    simp only [List.length_append, List.length_singleton]
  have hbound :
      (10 * ((encodeInput I).length + 1) ^ 2 + 10 * ((encodePaths ps1).length + (encodePaths ps2).length + 1) + 40) +
      ((encodePaths ps1).length * (50 * ((encodeInput I).length + 1) ^ 2 + 130 * ((encodePaths ps1).length + 1) + 220) + 40) +
      ((encodePaths ps2).length * (50 * ((encodeInput I).length + 1) ^ 2 + 130 * ((encodePaths ps2).length + 1) + 220) + 40) +
      (12 * (encodePaths c1).length + 12 * (encodePaths c2).length + 4 * (encodeInput I).length + 60) ≤
      selPoly.eval inp.length := by
    have hpoly : selPoly.eval inp.length =
        400 * inp.length ^ 3 + 600 * inp.length ^ 2 + 600 * inp.length + 400 := by
      simp [selPoly]
    rw [hpoly]
    generalize hM : inp.length = M at hinp_len ⊢
    have hL0 : (encodeInput I).length + 1 ≤ M := by omega
    have hL1 : (encodePaths ps1).length ≤ M := by omega
    have hL2 : (encodePaths ps2).length ≤ M := by omega
    have hsq0 : ((encodeInput I).length + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hL0 2
    have hmul1 : (encodePaths ps1).length * (50 * ((encodeInput I).length + 1) ^ 2 + 130 * ((encodePaths ps1).length + 1) + 220) ≤
        M * (50 * M ^ 2 + 130 * M + 350) :=
      Nat.mul_le_mul hL1 (by omega)
    have hmul2 : (encodePaths ps2).length * (50 * ((encodeInput I).length + 1) ^ 2 + 130 * ((encodePaths ps2).length + 1) + 220) ≤
        M * (50 * M ^ 2 + 130 * M + 350) :=
      Nat.mul_le_mul hL2 (by omega)
    have hexp : M * (50 * M ^ 2 + 130 * M + 350) = 50 * M ^ 3 + 130 * M ^ 2 + 350 * M := by ring
    rw [hexp] at hmul1 hmul2
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    omega
  have hfin := htot.mono hbound
  rw [hinit]
  exact hfin

end SelTM

/-! ### Part 5: Sequential 3-Submachine Combiner and Final Proof of `H3` -/

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushBound q := by
  induction q generalizing v S with
  | push s f q ih =>
    dsimp only [TM2.stepAux, stmtPushBound]
    have h1 := ih v (Function.update S s (f v :: S s))
    by_cases hks : k = s
    · subst hks; rw [Function.update_self, List.length_cons] at h1; omega
    · rw [Function.update_of_ne hks] at h1; omega
  | peek s f q ih => exact ih (f v (S s).head?) S
  | pop s f q ih =>
    dsimp only [TM2.stepAux, stmtPushBound]
    have h1 := ih (f v (S s).head?) (Function.update S s (S s).tail)
    by_cases hks : k = s
    · subst hks; rw [Function.update_self, List.length_tail] at h1; omega
    · rw [Function.update_of_ne hks] at h1; exact h1
  | load f q ih => exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]; have h := ih₂ v S; omega
    · simp only [Bool.cond_true]; have h := ih₁ v S; omega
  | goto _ => dsimp only [TM2.stepAux, stmtPushBound]; omega
  | halt => dsimp only [TM2.stepAux, stmtPushBound]; omega

private def maxPush (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l => stmtPushBound (tm.m l))

private lemma step_stk_length_le (tm : FinTM2) {cfg cfg' : tm.Cfg}
    (h : tm.step cfg = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + maxPush tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      have h1 := @stepAux_stk_length_le tm.K tm.kDecidableEq tm.Γ tm.Λ tm.σ (tm.m l) v S k
      have h2 : stmtPushBound (tm.m l) ≤ maxPush tm :=
        Finset.le_sup (f := fun l => stmtPushBound (tm.m l)) (Finset.mem_univ l)
      dsimp only
      omega

private lemma iterate_flip_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_trans {α : Type*} {f : α → Option α} {a b d : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[m + n] (some a) = some d := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma iterate_one {α : Type*} {f : α → Option α} {a b : α}
    (h : f a = some b) : (flip bind f)^[1] (some a) = some b := h

private lemma iterate_succ_of_step {α : Type*} {f : α → Option α} {a b d : α} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = some d) :
    (flip bind f)^[n + 1] (some a) = some d := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some d
  rw [h1]
  exact h2

private lemma iterate_stk_length_le (tm : FinTM2) (n : ℕ) {cfg cfg' : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some cfg) = some cfg') (k : tm.K) :
    (cfg'.stk k).length ≤ (cfg.stk k).length + n * maxPush tm := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step cfg) = some cfg' at h
    cases hstep : tm.step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      have h1 := step_stk_length_le tm hstep k
      have h2 := ih h
      have hmul : (n + 1) * maxPush tm = n * maxPush tm + maxPush tm := by ring
      omega

private lemma length_eqMpr {α : Type} {F : α → Type} {a b : α} (h : a = b) (l : List (F b)) :
    ((congrArg (fun k => List (F k)) h).mpr l).length = l.length := by
  subst h; rfl

private lemma tm2_output_length_le {route : RoutingInput → List (List ℕ)}
    (c : TM2ComputableInPolyTime encodeInput encodePaths route) (I : RoutingInput) :
    (encodePaths (route I)).length ≤
      (encodeInput I).length + c.time.eval (encodeInput I).length * maxPush c.tm := by
  have hrun := c.outputsFun I
  have hlen := iterate_stk_length_le c.tm hrun.steps hrun.evals_in_steps c.tm.k₁
  have hhalt : ((haltList c.tm (List.map c.outputAlphabet.invFun (encodePaths (route I)))).stk c.tm.k₁).length =
      (encodePaths (route I)).length := by
    dsimp only [haltList]; rw [dif_pos rfl]; simp
  have hinit : ((initList c.tm (List.map c.inputAlphabet.invFun (encodeInput I))).stk c.tm.k₁).length ≤
      (encodeInput I).length := by
    dsimp only [initList]
    by_cases h : c.tm.k₁ = c.tm.k₀
    · rw [dif_pos h, length_eqMpr (F := c.tm.Γ) h _, List.length_map]
    · rw [dif_neg h]; simp
  have hmul : hrun.steps * maxPush c.tm ≤ c.time.eval (encodeInput I).length * maxPush c.tm :=
    Nat.mul_le_mul_right _ hrun.steps_le_m
  rw [hhalt] at hlen
  omega

namespace Combine

private inductive SubId
  | sub1 | sub2 | sel
  deriving DecidableEq

private instance : Fintype SubId :=
  Fintype.ofList [.sub1, .sub2, .sel] (fun x => by cases x <;> decide)

private inductive AuxK
  | xOrig | p1 | p2 | buf | out
  deriving DecidableEq

private instance : Fintype AuxK :=
  Fintype.ofList [.xOrig, .p1, .p2, .buf, .out] (fun x => by cases x <;> decide)

private inductive AuxL
  | loadRev1 | loadSub1 | unloadRev1 | unloadDst1
  | loadRev2 | loadSub2 | unloadRev2 | unloadDst2
  | selP2Rev | selP2Load | selP1Rev | selP1Load | selInpRev | selInpLoad
  | unloadSelRev | unloadSelOut
  deriving DecidableEq

private instance : Fintype AuxL :=
  Fintype.ofList
    [.loadRev1, .loadSub1, .unloadRev1, .unloadDst1,
     .loadRev2, .loadSub2, .unloadRev2, .unloadDst2,
     .selP2Rev, .selP2Load, .selP1Rev, .selP1Load, .selInpRev, .selInpLoad,
     .unloadSelRev, .unloadSelOut]
    (fun x => by cases x <;> decide)

private structure Bundle where
  route₁ : RoutingInput → List (List ℕ)
  route₂ : RoutingInput → List (List ℕ)
  c₁ : TM2ComputableInPolyTime encodeInput encodePaths route₁
  c₂ : TM2ComputableInPolyTime encodeInput encodePaths route₂

private abbrev Bundle.tm (B : Bundle) : SubId → FinTM2
  | .sub1 => B.c₁.tm
  | .sub2 => B.c₂.tm
  | .sel => SelTM.selTM

private def Bundle.inA (B : Bundle) : (i : SubId) → (B.tm i).Γ (B.tm i).k₀ ≃ Alphabet
  | .sub1 => B.c₁.inputAlphabet
  | .sub2 => B.c₂.inputAlphabet
  | .sel => Equiv.refl Alphabet

private def Bundle.outA (B : Bundle) : (i : SubId) → (B.tm i).Γ (B.tm i).k₁ ≃ Alphabet
  | .sub1 => B.c₁.outputAlphabet
  | .sub2 => B.c₂.outputAlphabet
  | .sel => Equiv.refl Alphabet

private abbrev WrapK (B : Bundle) := (Σ i : SubId, (B.tm i).K) ⊕ AuxK
private abbrev WrapΛ (B : Bundle) := (Σ i : SubId, (B.tm i).Λ) ⊕ AuxL
private abbrev SubVar (B : Bundle) := ∀ i : SubId, (B.tm i).σ
private abbrev Wrapσ (B : Bundle) := SubVar B × Option Alphabet

private abbrev liftΓ (B : Bundle) : WrapK B → Type
  | .inl ⟨i, k⟩ => (B.tm i).Γ k
  | .inr _ => Alphabet

private def initSub (B : Bundle) : SubVar B := fun i => (B.tm i).initialState
private def emptySub (B : Bundle) : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k) := fun _ _ => []

private def unloadLabel : SubId → AuxL
  | .sub1 => .unloadRev1
  | .sub2 => .unloadRev2
  | .sel => .unloadSelRev

private def liftStmt (B : Bundle) (i : SubId) :
    TM2.Stmt (B.tm i).Γ (B.tm i).Λ (B.tm i).σ → TM2.Stmt (liftΓ B) (WrapΛ B) (Wrapσ B)
  | .push k f q => .push (.inl ⟨i, k⟩) (fun v => f (v.1 i)) (liftStmt B i q)
  | .peek k f q => .peek (.inl ⟨i, k⟩) (fun v o => (Function.update v.1 i (f (v.1 i) o), v.2)) (liftStmt B i q)
  | .pop k f q => .pop (.inl ⟨i, k⟩) (fun v o => (Function.update v.1 i (f (v.1 i) o), v.2)) (liftStmt B i q)
  | .load a q => .load (fun v => (Function.update v.1 i (a (v.1 i)), v.2)) (liftStmt B i q)
  | .branch f q₁ q₂ => .branch (fun v => f (v.1 i)) (liftStmt B i q₁) (liftStmt B i q₂)
  | .goto f => .goto (fun v => .inl ⟨i, f (v.1 i)⟩)
  | .halt => .goto (fun _ => .inr (unloadLabel i))

private def auxStmt (B : Bundle) : AuxL → TM2.Stmt (liftΓ B) (WrapΛ B) (Wrapσ B)
  | .loadRev1 =>
    .pop (.inr .xOrig) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .loadRev1)))
        (.goto (fun _ => .inr .loadSub1)))
  | .loadSub1 =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .xOrig) (fun v => v.2.getD .blank)
          (.push (.inl ⟨.sub1, (B.tm .sub1).k₀⟩) (fun v => (B.inA .sub1).invFun (v.2.getD .blank))
            (.goto (fun _ => .inr .loadSub1))))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inl ⟨.sub1, (B.tm .sub1).main⟩))))
  | .unloadRev1 =>
    .pop (.inl ⟨.sub1, (B.tm .sub1).k₁⟩) (fun v o => (v.1, o.map (B.outA .sub1)))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadRev1)))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inr .unloadDst1))))
  | .unloadDst1 =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .p1) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadDst1)))
        (.goto (fun _ => .inr .loadRev2)))
  | .loadRev2 =>
    .pop (.inr .xOrig) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .loadRev2)))
        (.goto (fun _ => .inr .loadSub2)))
  | .loadSub2 =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .xOrig) (fun v => v.2.getD .blank)
          (.push (.inl ⟨.sub2, (B.tm .sub2).k₀⟩) (fun v => (B.inA .sub2).invFun (v.2.getD .blank))
            (.goto (fun _ => .inr .loadSub2))))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inl ⟨.sub2, (B.tm .sub2).main⟩))))
  | .unloadRev2 =>
    .pop (.inl ⟨.sub2, (B.tm .sub2).k₁⟩) (fun v o => (v.1, o.map (B.outA .sub2)))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadRev2)))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inr .unloadDst2))))
  | .unloadDst2 =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .p2) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadDst2)))
        (.goto (fun _ => .inr .selP2Rev)))
  | .selP2Rev =>
    .pop (.inr .p2) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .selP2Rev)))
        (.goto (fun _ => .inr .selP2Load)))
  | .selP2Load =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun v => v.2.getD .blank)
          (.goto (fun _ => .inr .selP2Load)))
        (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun _ => .bra)
          (.goto (fun _ => .inr .selP1Rev))))
  | .selP1Rev =>
    .pop (.inr .p1) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .selP1Rev)))
        (.goto (fun _ => .inr .selP1Load)))
  | .selP1Load =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun v => v.2.getD .blank)
          (.goto (fun _ => .inr .selP1Load)))
        (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun _ => .bra)
          (.goto (fun _ => .inr .selInpRev))))
  | .selInpRev =>
    .pop (.inr .xOrig) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .selInpRev)))
        (.goto (fun _ => .inr .selInpLoad)))
  | .selInpLoad =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun v => v.2.getD .blank)
          (.goto (fun _ => .inr .selInpLoad)))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inl ⟨.sel, (B.tm .sel).main⟩))))
  | .unloadSelRev =>
    .pop (.inl ⟨.sel, (B.tm .sel).k₁⟩) (fun v o => (v.1, o.map (B.outA .sel)))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadSelRev)))
        (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inr .unloadSelOut))))
  | .unloadSelOut =>
    .pop (.inr .buf) (fun v o => (v.1, o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .out) (fun v => v.2.getD .blank) (.goto (fun _ => .inr .unloadSelOut)))
        (.load (fun _ => (initSub B, none)) .halt))

private instance instDecEqWrapK (B : Bundle) : DecidableEq (WrapK B) := by
  letI : ∀ i : SubId, DecidableEq (B.tm i).K := fun i => (B.tm i).kDecidableEq
  infer_instance

private instance instFintypeWrapK (B : Bundle) : Fintype (WrapK B) := by
  letI : ∀ i : SubId, Fintype (B.tm i).K := fun i => (B.tm i).kFin
  infer_instance

private instance instFintypeWrapΛ (B : Bundle) : Fintype (WrapΛ B) := by
  letI : ∀ i : SubId, Fintype (B.tm i).Λ := fun i => (B.tm i).ΛFin
  infer_instance

private instance instFintypeWrapσ (B : Bundle) : Fintype (Wrapσ B) := by
  letI : ∀ i : SubId, Fintype (B.tm i).σ := fun i => (B.tm i).σFin
  letI : Fintype Alphabet := SelTM.instFintypeAlphabet
  infer_instance

private abbrev wrapTM (B : Bundle) : FinTM2 where
  K := WrapK B
  kDecidableEq := instDecEqWrapK B
  kFin := instFintypeWrapK B
  k₀ := .inr .xOrig
  k₁ := .inr .out
  Γ := liftΓ B
  Λ := WrapΛ B
  main := .inr .loadRev1
  ΛFin := instFintypeWrapΛ B
  σ := Wrapσ B
  initialState := (initSub B, none)
  σFin := instFintypeWrapσ B
  Γk₀Fin := SelTM.instFintypeAlphabet
  m
    | .inl ⟨i, l⟩ => liftStmt B i ((B.tm i).m l)
    | .inr l => auxStmt B l

private def mkStk (B : Bundle)
    (sub : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k))
    (aux : AuxK → List Alphabet) : ∀ k', List (liftΓ B k')
  | .inl ⟨i, k⟩ => sub i k
  | .inr a => aux a

private def mkAux (x p1 p2 buf out : List Alphabet) : AuxK → List Alphabet
  | .xOrig => x | .p1 => p1 | .p2 => p2 | .buf => buf | .out => out

private def singleK0 (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite _ (k = tm.k₀) (tm.kDecidableEq k tm.k₀) (fun h => h ▸ w) (fun _ => [])

private def singleK1 (tm : FinTM2) (w : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite _ (k = tm.k₁) (tm.kDecidableEq k tm.k₁) (fun h => h ▸ w) (fun _ => [])

private lemma singleK0_self (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : singleK0 tm w tm.k₀ = w := by
  dsimp only [singleK0]; rw [dif_pos rfl]

private lemma singleK1_self (tm : FinTM2) (w : List (tm.Γ tm.k₁)) : singleK1 tm w tm.k₁ = w := by
  dsimp only [singleK1]; rw [dif_pos rfl]

private lemma update_singleK0 (tm : FinTM2) (w w' : List (tm.Γ tm.k₀)) :
    @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (singleK0 tm w) tm.k₀ w' =
      singleK0 tm w' := by
  let _ := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₀
  · subst h; rw [Function.update_self, singleK0_self]
  · rw [Function.update_of_ne h]; dsimp only [singleK0]; rw [dif_neg h, dif_neg h]

private lemma update_singleK1 (tm : FinTM2) (w w' : List (tm.Γ tm.k₁)) :
    @Function.update tm.K (fun k => List (tm.Γ k)) tm.kDecidableEq (singleK1 tm w) tm.k₁ w' =
      singleK1 tm w' := by
  let _ := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₁
  · subst h; rw [Function.update_self, singleK1_self]
  · rw [Function.update_of_ne h]; dsimp only [singleK1]; rw [dif_neg h, dif_neg h]

private lemma singleK0_nil (tm : FinTM2) : singleK0 tm [] = fun _ => [] := by
  let _ := tm.kDecidableEq
  funext k; dsimp only [singleK0]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleK1_nil (tm : FinTM2) : singleK1 tm [] = fun _ => [] := by
  let _ := tm.kDecidableEq
  funext k; dsimp only [singleK1]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleK0_eq_initList (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    singleK0 tm w = (initList tm w).stk := by
  let _ := tm.kDecidableEq
  funext k; dsimp only [singleK0, initList]
  by_cases h : k = tm.k₀
  · subst h; rw [dif_pos rfl, dif_pos rfl]; rfl
  · rw [dif_neg h, dif_neg h]

private lemma singleK1_eq_haltList (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    singleK1 tm w = (haltList tm w).stk := by
  let _ := tm.kDecidableEq
  funext k; dsimp only [singleK1, haltList]
  by_cases h : k = tm.k₁
  · subst h; rw [dif_pos rfl, dif_pos rfl]; rfl
  · rw [dif_neg h, dif_neg h]

private lemma update_mkStk_sub (B : Bundle)
    (sub : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k))
    (aux : AuxK → List Alphabet) (i : SubId) (k : (B.tm i).K) (xs : List ((B.tm i).Γ k)) :
    @Function.update (WrapK B) (fun k' => List (liftΓ B k')) (instDecEqWrapK B)
        (mkStk B sub aux) (.inl ⟨i, k⟩) xs =
      mkStk B (Function.update sub i
        (@Function.update (B.tm i).K (fun k' => List ((B.tm i).Γ k')) (B.tm i).kDecidableEq
          (sub i) k xs)) aux := by
  let _ := instDecEqWrapK B
  let _ : ∀ j : SubId, DecidableEq (B.tm j).K := fun j => (B.tm j).kDecidableEq
  funext k'
  rcases k' with ⟨j, s⟩ | a
  · by_cases hij : j = i
    · subst hij
      by_cases hsk : s = k
      · subst hsk; rw [Function.update_self]; dsimp only [mkStk]; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (by simp [hsk])]; dsimp only [mkStk]; rw [Function.update_self, Function.update_of_ne hsk]
    · rw [Function.update_of_ne (by simp [hij])]; dsimp only [mkStk]; rw [Function.update_of_ne hij]
  · rw [Function.update_of_ne (by simp)]; rfl

private lemma update_mkStk_aux (B : Bundle)
    (sub : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k))
    (aux : AuxK → List Alphabet) (a : AuxK) (xs : List Alphabet) :
    @Function.update (WrapK B) (fun k' => List (liftΓ B k')) (instDecEqWrapK B)
        (mkStk B sub aux) (.inr a) xs =
      mkStk B sub (Function.update aux a xs) := by
  let _ := instDecEqWrapK B
  funext k'
  rcases k' with ⟨j, s⟩ | b
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases hba : b = a
    · subst hba; rw [Function.update_self]; dsimp only [mkStk]; rw [Function.update_self]
    · rw [Function.update_of_ne (by simp [hba])]; dsimp only [mkStk]; rw [Function.update_of_ne hba]

private lemma update_mkAux_x (x p1 p2 b o l : List Alphabet) :
    Function.update (mkAux x p1 p2 b o) .xOrig l = mkAux l p1 p2 b o := by funext a; cases a <;> rfl
private lemma update_mkAux_p1 (x p1 p2 b o l : List Alphabet) :
    Function.update (mkAux x p1 p2 b o) .p1 l = mkAux x l p2 b o := by funext a; cases a <;> rfl
private lemma update_mkAux_p2 (x p1 p2 b o l : List Alphabet) :
    Function.update (mkAux x p1 p2 b o) .p2 l = mkAux x p1 l b o := by funext a; cases a <;> rfl
private lemma update_mkAux_buf (x p1 p2 b o l : List Alphabet) :
    Function.update (mkAux x p1 p2 b o) .buf l = mkAux x p1 p2 l o := by funext a; cases a <;> rfl
private lemma update_mkAux_out (x p1 p2 b o l : List Alphabet) :
    Function.update (mkAux x p1 p2 b o) .out l = mkAux x p1 p2 b l := by funext a; cases a <;> rfl

private def auxCfg (B : Bundle) (l : AuxL) (o : Option Alphabet)
    (sub : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k))
    (aux : AuxK → List Alphabet) : (wrapTM B).Cfg :=
  ⟨some (.inr l), (initSub B, o), mkStk B sub aux⟩

private def liftCfg (B : Bundle) (aux : AuxK → List Alphabet) (o : Option Alphabet) (i : SubId)
    (cfg : (B.tm i).Cfg) : (wrapTM B).Cfg where
  l := match cfg.l with
    | some l => some (.inl ⟨i, l⟩)
    | none => some (.inr (unloadLabel i))
  var := (Function.update (initSub B) i cfg.var, o)
  stk := mkStk B (Function.update (emptySub B) i cfg.stk) aux

private lemma stepAux_liftStmt (B : Bundle) (aux : AuxK → List Alphabet) (o : Option Alphabet) (i : SubId)
    (q : TM2.Stmt (B.tm i).Γ (B.tm i).Λ (B.tm i).σ)
    (s : (B.tm i).σ) (S : ∀ k : (B.tm i).K, List ((B.tm i).Γ k)) :
    @TM2.stepAux (WrapK B) (liftΓ B) (WrapΛ B) (Wrapσ B) (instDecEqWrapK B)
        (liftStmt B i q) (Function.update (initSub B) i s, o)
        (mkStk B (Function.update (emptySub B) i S) aux) =
      liftCfg B aux o i (@TM2.stepAux (B.tm i).K (B.tm i).Γ (B.tm i).Λ (B.tm i).σ
        (B.tm i).kDecidableEq q s S) := by
  let _ := instDecEqWrapK B
  let _ := (B.tm i).kDecidableEq
  induction q generalizing s S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self]
    rw [update_mkStk_sub]
    simp only [Function.update_self, Function.update_idem]
    exact ih s (Function.update S k (f s :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self, Function.update_idem]
    exact ih (f s (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, Function.update_self, Function.update_idem]
    rw [update_mkStk_sub]
    simp only [Function.update_self, Function.update_idem]
    exact ih (f s (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux, Function.update_self, Function.update_idem]
    exact ih (f s) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, Function.update_self]
    cases f s
    · exact ih₂ s S
    · exact ih₁ s S
  | goto f => simp only [liftStmt, TM2.stepAux, liftCfg, Function.update_self]
  | halt => rfl

private lemma step_liftCfg (B : Bundle) (aux : AuxK → List Alphabet) (o : Option Alphabet) (i : SubId)
    {cfg cfg' : (B.tm i).Cfg} (h : (B.tm i).step cfg = some cfg') :
    (wrapTM B).step (liftCfg B aux o i cfg) = some (liftCfg B aux o i cfg') := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      exact congrArg some (stepAux_liftStmt B aux o i ((B.tm i).m l) v S)

private lemma iterate_liftCfg (B : Bundle) (aux : AuxK → List Alphabet) (o : Option Alphabet) (i : SubId)
    (n : ℕ) {cfg cfg' : (B.tm i).Cfg}
    (h : (flip bind (B.tm i).step)^[n] (some cfg) = some cfg') :
    (flip bind (wrapTM B).step)^[n] (some (liftCfg B aux o i cfg)) =
      some (liftCfg B aux o i cfg') := by
  induction n generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h ⊢
    rw [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (B.tm i).step)^[n] ((B.tm i).step cfg) = some cfg' at h
    cases hstep : (B.tm i).step cfg with
    | none => rw [hstep, iterate_flip_bind_none] at h; cases h
    | some cfg₁ =>
      rw [hstep] at h
      change (flip bind (wrapTM B).step)^[n] ((wrapTM B).step (liftCfg B aux o i cfg)) = _
      rw [step_liftCfg B aux o i hstep]
      exact ih h

private lemma run_revX (B : Bundle) (lRev lSub : AuxL)
    (hl : auxStmt B lRev =
      .pop (.inr .xOrig) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr lRev)))
          (.goto (fun _ => .inr lSub))))
    (rem p1 p2 buf : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B lRev o (emptySub B) (mkAux rem p1 p2 buf []))) =
      some (auxCfg B lSub none (emptySub B) (mkAux [] p1 p2 (rem.reverse ++ buf) [])) := by
  induction rem generalizing buf o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lRev) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, update_mkAux_x, List.reverse_nil, List.nil_append, auxCfg]
  | cons a rem ih =>
    have hstep : (wrapTM B).step (auxCfg B lRev o (emptySub B) (mkAux (a :: rem) p1 p2 buf [])) =
        some (auxCfg B lRev (some a) (emptySub B) (mkAux rem p1 p2 (a :: buf) [])) := by
      change some (TM2.stepAux (auxStmt B lRev) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, update_mkAux_x, update_mkAux_buf, auxCfg]
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: buf) (some a)

private lemma run_loadSub (B : Bundle) (i : SubId) (lSub : AuxL)
    (hl : auxStmt B lSub =
      .pop (.inr .buf) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .xOrig) (fun v => v.2.getD .blank)
            (.push (.inl ⟨i, (B.tm i).k₀⟩) (fun v => (B.inA i).invFun (v.2.getD .blank))
              (.goto (fun _ => .inr lSub))))
          (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inl ⟨i, (B.tm i).main⟩)))))
    (rem acc p1 p2 : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B lSub o
        (Function.update (emptySub B) i (singleK0 (B.tm i) (acc.map (B.inA i).invFun)))
        (mkAux acc p1 p2 rem []))) =
      some (liftCfg B (mkAux (rem.reverse ++ acc) p1 p2 [] []) none i
        (initList (B.tm i) ((rem.reverse ++ acc).map (B.inA i).invFun))) := by
  let _ := (B.tm i).kDecidableEq
  induction rem generalizing acc o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lSub) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, update_mkAux_buf, liftCfg, initList, List.reverse_nil,
      List.nil_append]
    have hvar : Function.update (initSub B) i (B.tm i).initialState = initSub B :=
      Function.update_eq_self i (initSub B)
    rw [hvar]
    congr 1; congr 1; congr 1
    exact singleK0_eq_initList (B.tm i) (acc.map (B.inA i).invFun)
  | cons a rem ih =>
    have hstep : (wrapTM B).step
        (auxCfg B lSub o
          (Function.update (emptySub B) i (singleK0 (B.tm i) (acc.map (B.inA i).invFun)))
          (mkAux acc p1 p2 (a :: rem) [])) =
        some (auxCfg B lSub (some a)
          (Function.update (emptySub B) i (singleK0 (B.tm i) ((a :: acc).map (B.inA i).invFun)))
          (mkAux (a :: acc) p1 p2 rem [])) := by
      change some (TM2.stepAux (auxStmt B lSub) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, update_mkAux_buf, update_mkAux_x,
        update_mkStk_sub, Function.update_self, Function.update_idem, singleK0_self,
        update_singleK0, List.map_cons, auxCfg]
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: acc) (some a)

private lemma run_unloadRev (B : Bundle) (i : SubId) (lU lDst : AuxL)
    (hl : auxStmt B lU =
      .pop (.inl ⟨i, (B.tm i).k₁⟩) (fun v o => (v.1, o.map (B.outA i)))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr lU)))
          (.load (fun _ => (initSub B, none)) (.goto (fun _ => .inr lDst)))))
    (vsub : (B.tm i).σ) (rem x p1 p2 buf : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some ⟨some (.inr lU), (Function.update (initSub B) i vsub, o),
        mkStk B (Function.update (emptySub B) i (singleK1 (B.tm i) (rem.map (B.outA i).invFun)))
          (mkAux x p1 p2 buf [])⟩) =
      some (auxCfg B lDst none (emptySub B) (mkAux x p1 p2 (rem.reverse ++ buf) [])) := by
  let _ := (B.tm i).kDecidableEq
  induction rem generalizing buf o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lU) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, mkAux, Function.update_self, List.map_nil,
      List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
      update_mkStk_sub, Function.update_idem, singleK1_nil,
      List.reverse_nil, List.nil_append, auxCfg]
    congr 1; congr 1
    funext j; by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      funext k; by_cases hk : k = (B.tm j).k₁ <;> simp [hk, emptySub]
    · rw [Function.update_of_ne hj]
  | cons a rem ih =>
    have hstep : (wrapTM B).step
        ⟨some (.inr lU), (Function.update (initSub B) i vsub, o),
          mkStk B (Function.update (emptySub B) i (singleK1 (B.tm i) ((a :: rem).map (B.outA i).invFun)))
            (mkAux x p1 p2 buf [])⟩ =
        some ⟨some (.inr lU), (Function.update (initSub B) i vsub, some a),
          mkStk B (Function.update (emptySub B) i (singleK1 (B.tm i) (rem.map (B.outA i).invFun)))
            (mkAux x p1 p2 (a :: buf) [])⟩ := by
      change some (TM2.stepAux (auxStmt B lU) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, mkAux, Function.update_self, singleK1_self, List.map_cons,
        List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_sub, Function.update_idem, update_singleK1,
        update_mkStk_aux, update_mkAux_buf]
      simp
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: buf) (some a)

private lemma run_moveBufToAux (B : Bundle) (lDst lNext : AuxL) (dst : AuxK)
    (hl : auxStmt B lDst =
      .pop (.inr .buf) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr dst) (fun v => v.2.getD .blank) (.goto (fun _ => .inr lDst)))
          (.goto (fun _ => .inr lNext))))
    (hdst : dst ≠ .buf) (aux : AuxK → List Alphabet) (rem : List Alphabet) (o : Option Alphabet)
    (hbuf : aux .buf = rem) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B lDst o (emptySub B) aux)) =
      some (auxCfg B lNext none (emptySub B)
        (Function.update (Function.update aux .buf []) dst (rem.reverse ++ aux dst))) := by
  induction rem generalizing aux o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lDst) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, hbuf, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, List.reverse_nil, List.nil_append, auxCfg]
    congr 1; congr 1; funext a
    by_cases ha : a = dst
    · subst ha; rw [Function.update_self, Function.update_of_ne hdst]
    · rw [Function.update_of_ne ha]
  | cons a rem ih =>
    let aux1 := Function.update (Function.update aux .buf rem) dst (a :: aux dst)
    have hstep : (wrapTM B).step (auxCfg B lDst o (emptySub B) aux) =
        some (auxCfg B lDst (some a) (emptySub B) aux1) := by
      change some (TM2.stepAux (auxStmt B lDst) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, hbuf, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, auxCfg, aux1]
      congr 2; rw [Function.update_of_ne hdst]
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    have hrec := ih aux1 (some a) (by dsimp only [aux1]; rw [Function.update_of_ne hdst.symm, Function.update_self])
    have heq : Function.update (Function.update aux1 .buf []) dst (rem.reverse ++ aux1 dst) =
        Function.update (Function.update aux .buf []) dst ((a :: rem).reverse ++ aux dst) := by
      funext k; dsimp only [aux1]
      by_cases k1 : k = dst
      · subst k1; simp [List.reverse_cons, List.append_assoc]
      · by_cases k2 : k = .buf
        · subst k2; simp [k1]
        · simp [k1, k2]
    rw [heq] at hrec; exact hrec

private lemma run_moveAuxToBuf (B : Bundle) (lRev lNext : AuxL) (src : AuxK)
    (hl : auxStmt B lRev =
      .pop (.inr src) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .buf) (fun v => v.2.getD .blank) (.goto (fun _ => .inr lRev)))
          (.goto (fun _ => .inr lNext))))
    (hsrc : src ≠ .buf) (sub : ∀ i : SubId, ∀ k : (B.tm i).K, List ((B.tm i).Γ k))
    (aux : AuxK → List Alphabet) (rem : List Alphabet) (o : Option Alphabet)
    (hs : aux src = rem) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B lRev o sub aux)) =
      some (auxCfg B lNext none sub
        (Function.update (Function.update aux src []) .buf (rem.reverse ++ aux .buf))) := by
  induction rem generalizing aux o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lRev) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, hs, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, List.reverse_nil, List.nil_append, auxCfg]
    congr 1; congr 1; funext a
    by_cases ha : a = .buf
    · subst ha; rw [Function.update_self, Function.update_of_ne hsrc.symm]
    · rw [Function.update_of_ne ha]
  | cons a rem ih =>
    let aux1 := Function.update (Function.update aux src rem) .buf (a :: aux .buf)
    have hstep : (wrapTM B).step (auxCfg B lRev o sub aux) =
        some (auxCfg B lRev (some a) sub aux1) := by
      change some (TM2.stepAux (auxStmt B lRev) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, hs, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, auxCfg, aux1]
      congr 2; rw [Function.update_of_ne hsrc.symm]
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    have hrec := ih aux1 (some a) (by dsimp only [aux1]; rw [Function.update_of_ne hsrc, Function.update_self])
    have heq : Function.update (Function.update aux1 src []) .buf (rem.reverse ++ aux1 .buf) =
        Function.update (Function.update aux src []) .buf ((a :: rem).reverse ++ aux .buf) := by
      funext k; dsimp only [aux1]
      by_cases k1 : k = .buf
      · subst k1; simp [List.reverse_cons, List.append_assoc]
      · by_cases k2 : k = src
        · subst k2; simp [k1]
        · simp [k1, k2]
    rw [heq] at hrec; exact hrec

private lemma run_selLoadBra (B : Bundle) (lLoad lNext : AuxL)
    (hl : auxStmt B lLoad =
      .pop (.inr .buf) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun v => v.2.getD .blank)
            (.goto (fun _ => .inr lLoad)))
          (.push (.inl ⟨.sel, (B.tm .sel).k₀⟩) (fun _ => .bra)
            (.goto (fun _ => .inr lNext)))))
    (x p1 p2 rem acc : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B lLoad o
        (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) (acc.map (B.inA .sel).invFun)))
        (mkAux x p1 p2 rem []))) =
      some (auxCfg B lNext none
        (Function.update (emptySub B) .sel
          (singleK0 (B.tm .sel) ((Computability.Γ'.bra :: (rem.reverse ++ acc)).map (B.inA .sel).invFun)))
        (mkAux x p1 p2 [] [])) := by
  let _ := (B.tm .sel).kDecidableEq
  induction rem generalizing acc o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B lLoad) _ _) = _
    rw [hl]; congr 1
    simp only [TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, update_mkAux_buf, update_mkStk_sub, Function.update_self,
      Function.update_idem, singleK0_self, update_singleK0, List.reverse_nil, List.nil_append,
      List.map_cons, auxCfg]
    rfl
  | cons a rem ih =>
    have hstep : (wrapTM B).step
        (auxCfg B lLoad o (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) (acc.map (B.inA .sel).invFun)))
          (mkAux x p1 p2 (a :: rem) [])) =
        some (auxCfg B lLoad (some a)
          (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) ((a :: acc).map (B.inA .sel).invFun)))
          (mkAux x p1 p2 rem [])) := by
      change some (TM2.stepAux (auxStmt B lLoad) _ _) = _
      rw [hl]; congr 1
      simp only [TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, update_mkAux_buf, update_mkStk_sub,
        Function.update_self, Function.update_idem, singleK0_self, update_singleK0, List.map_cons, auxCfg]
      rfl
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: acc) (some a)

private lemma run_selInpLoad (B : Bundle) (rem acc : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B .selInpLoad o
        (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) (acc.map (B.inA .sel).invFun)))
        (mkAux [] [] [] rem []))) =
      some (liftCfg B (mkAux [] [] [] [] []) none .sel
        (initList (B.tm .sel) ((rem.reverse ++ acc).map (B.inA .sel).invFun))) := by
  let _ := (B.tm .sel).kDecidableEq
  induction rem generalizing acc o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B .selInpLoad) _ _) = _
    congr 1
    simp only [auxStmt, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, update_mkAux_buf, liftCfg, initList, List.reverse_nil,
      List.nil_append]
    have hvar : Function.update (initSub B) .sel (B.tm .sel).initialState = initSub B :=
      Function.update_eq_self .sel (initSub B)
    rw [hvar]
    congr 1; congr 1; congr 1
    exact singleK0_eq_initList (B.tm .sel) (acc.map (B.inA .sel).invFun)
  | cons a rem ih =>
    have hstep : (wrapTM B).step
        (auxCfg B .selInpLoad o
          (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) (acc.map (B.inA .sel).invFun)))
          (mkAux [] [] [] (a :: rem) [])) =
        some (auxCfg B .selInpLoad (some a)
          (Function.update (emptySub B) .sel (singleK0 (B.tm .sel) ((a :: acc).map (B.inA .sel).invFun)))
          (mkAux [] [] [] rem [])) := by
      change some (TM2.stepAux (auxStmt B .selInpLoad) _ _) = _
      congr 1
      simp only [auxStmt, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, update_mkAux_buf, update_mkStk_sub,
        Function.update_self, Function.update_idem, singleK0_self, update_singleK0, List.map_cons, auxCfg]
      rfl
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: acc) (some a)

private lemma run_unloadSelOut (B : Bundle) (rem acc : List Alphabet) (o : Option Alphabet) :
    (flip bind (wrapTM B).step)^[rem.length + 1]
      (some (auxCfg B .unloadSelOut o (emptySub B) (mkAux [] [] [] rem acc))) =
      some (haltList (wrapTM B) (rem.reverse ++ acc)) := by
  induction rem generalizing acc o with
  | nil =>
    refine iterate_one ?_
    change some (TM2.stepAux (auxStmt B .unloadSelOut) _ _) = _
    congr 1
    simp only [auxStmt, TM2.stepAux, mkStk, mkAux, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, update_mkStk_aux, update_mkAux_buf, haltList, List.reverse_nil, List.nil_append]
    congr 1
    funext k'
    rcases k' with ⟨j, s⟩ | a
    · rw [dif_neg (by simp)]; rfl
    · cases a <;> simp [mkStk, mkAux]
  | cons a rem ih =>
    have hstep : (wrapTM B).step (auxCfg B .unloadSelOut o (emptySub B) (mkAux [] [] [] (a :: rem) acc)) =
        some (auxCfg B .unloadSelOut (some a) (emptySub B) (mkAux [] [] [] rem (a :: acc))) := by
      change some (TM2.stepAux (auxStmt B .unloadSelOut) _ _) = _
      congr 1
      simp only [auxStmt, TM2.stepAux, mkStk, mkAux, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.cond_true, Option.getD_some, update_mkStk_aux, update_mkAux_buf, update_mkAux_out, auxCfg]
    rw [List.length_cons, Nat.add_right_comm]
    refine iterate_succ_of_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: acc) (some a)

private lemma emptySub_eq_update_nil (B : Bundle) (i : SubId) :
    emptySub B = Function.update (emptySub B) i (singleK0 (B.tm i) ([].map (B.inA i).invFun)) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, List.map_nil, singleK0_nil]; rfl
  · rw [Function.update_of_ne hj]

private lemma selectRoute_eq_bool (route₁ route₂ : RoutingInput → List (List ℕ)) (I : RoutingInput) :
    selectRoute route₁ route₂ I =
      let c1 := if SelTM.feasibleBool I (route₁ I) then route₁ I else []
      let c2 := if SelTM.feasibleBool I (route₂ I) then route₂ I else []
      if c1.length < c2.length then c2 else c1 := by
  classical
  unfold selectRoute
  have h1 : (if Feasible I (route₁ I) then route₁ I else []) =
      (if SelTM.feasibleBool I (route₁ I) then route₁ I else []) := by
    by_cases h : Feasible I (route₁ I)
    · simp [h, (SelTM.feasibleBool_iff I (route₁ I)).mpr h]
    · have hf : SelTM.feasibleBool I (route₁ I) = false := by
        cases hfb : SelTM.feasibleBool I (route₁ I)
        · rfl
        · exact (h ((SelTM.feasibleBool_iff I (route₁ I)).mp hfb)).elim
      simp [h, hf]
  have h2 : (if Feasible I (route₂ I) then route₂ I else []) =
      (if SelTM.feasibleBool I (route₂ I) then route₂ I else []) := by
    by_cases h : Feasible I (route₂ I)
    · simp [h, (SelTM.feasibleBool_iff I (route₂ I)).mpr h]
    · have hf : SelTM.feasibleBool I (route₂ I) = false := by
        cases hfb : SelTM.feasibleBool I (route₂ I)
        · rfl
        · exact (h ((SelTM.feasibleBool_iff I (route₂ I)).mp hfb)).elim
      simp [h, hf]
  simp only [h1, h2]

private noncomputable def combinePoly (B : Bundle) : Polynomial ℕ :=
  let Q : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X +
      Polynomial.C (maxPush B.c₁.tm) * B.c₁.time +
      Polynomial.C (maxPush B.c₂.tm) * B.c₂.time + Polynomial.C 2
  Polynomial.C 10 * Q + B.c₁.time + B.c₂.time + SelTM.selPoly.comp Q + Polynomial.C 30

private noncomputable def evalsOfExists {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m : ℕ}
    (h : ∃ steps, steps ≤ m ∧ (flip bind f)^[steps] (some a) = b) : EvalsToInTime f a b m :=
  { steps := Classical.choose h
    evals_in_steps := (Classical.choose_spec h).2
    steps_le_m := (Classical.choose_spec h).1 }

private lemma combine_stage12 (B : Bundle) (I : RoutingInput) :
    let X := encodeInput I
    let P1 := encodePaths (B.route₁ I)
    let P2 := encodePaths (B.route₂ I)
    ∃ steps, steps ≤ 4 * X.length + 2 * P1.length + 2 * P2.length +
        B.c₁.time.eval X.length + B.c₂.time.eval X.length + 10 ∧
      (flip bind (wrapTM B).step)^[steps]
        (some (initList (wrapTM B) (X.map (Equiv.refl Alphabet).invFun))) =
        some (auxCfg B .selP2Rev none (emptySub B) (mkAux X P1 P2 [] [])) := by
  intro X P1 P2
  have hinit : initList (wrapTM B) (X.map (Equiv.refl Alphabet).invFun) =
      auxCfg B .loadRev1 none (emptySub B) (mkAux X [] [] [] []) := by
    simp only [initList, auxCfg]
    congr 1; funext k'
    rcases k' with ⟨j, s⟩ | a
    · rw [dif_neg (by simp)]; rfl
    · cases a <;> simp [mkStk, mkAux]
  have h1a := run_revX B .loadRev1 .loadSub1 rfl X [] [] [] none
  simp only [List.append_nil] at h1a
  have h1b := run_loadSub B .sub1 .loadSub1 rfl X.reverse [] [] [] none
  rw [← emptySub_eq_update_nil B .sub1, List.reverse_reverse, List.append_nil] at h1b
  have hr1 := B.c₁.outputsFun I
  have h1c := iterate_liftCfg B (mkAux X [] [] [] []) none .sub1 hr1.steps hr1.evals_in_steps
  have h1c_end : liftCfg B (mkAux X [] [] [] []) none .sub1
      (haltList B.c₁.tm (P1.map B.c₁.outputAlphabet.invFun)) =
      ⟨some (.inr .unloadRev1), (Function.update (initSub B) .sub1 B.c₁.tm.initialState, none),
        mkStk B (Function.update (emptySub B) .sub1 (singleK1 (B.tm .sub1) (P1.map (B.outA .sub1).invFun)))
          (mkAux X [] [] [] [])⟩ := by
    simp only [liftCfg, haltList, unloadLabel, Bundle.tm, Bundle.outA]
    congr 1; congr 1; congr 1
    exact (singleK1_eq_haltList B.c₁.tm (P1.map B.c₁.outputAlphabet.invFun)).symm
  rw [h1c_end] at h1c
  have h1d := run_unloadRev B .sub1 .unloadRev1 .unloadDst1 rfl B.c₁.tm.initialState P1 X [] [] [] none
  simp only [List.append_nil] at h1d
  have h1e := run_moveBufToAux B .unloadDst1 .loadRev2 .p1 rfl (by decide)
    (mkAux X [] [] P1.reverse []) P1.reverse none rfl
  have h1e_aux : Function.update (Function.update (mkAux X [] [] P1.reverse []) .buf []) .p1
      (P1.reverse.reverse ++ mkAux X [] [] P1.reverse [] .p1) = mkAux X P1 [] [] [] := by
    rw [update_mkAux_buf, update_mkAux_p1]; simp [mkAux]
  rw [h1e_aux] at h1e
  have h2a := run_revX B .loadRev2 .loadSub2 rfl X P1 [] [] none
  simp only [List.append_nil] at h2a
  have h2b := run_loadSub B .sub2 .loadSub2 rfl X.reverse [] P1 [] none
  rw [← emptySub_eq_update_nil B .sub2, List.reverse_reverse, List.append_nil] at h2b
  have hr2 := B.c₂.outputsFun I
  have h2c := iterate_liftCfg B (mkAux X P1 [] [] []) none .sub2 hr2.steps hr2.evals_in_steps
  have h2c_end : liftCfg B (mkAux X P1 [] [] []) none .sub2
      (haltList B.c₂.tm (P2.map B.c₂.outputAlphabet.invFun)) =
      ⟨some (.inr .unloadRev2), (Function.update (initSub B) .sub2 B.c₂.tm.initialState, none),
        mkStk B (Function.update (emptySub B) .sub2 (singleK1 (B.tm .sub2) (P2.map (B.outA .sub2).invFun)))
          (mkAux X P1 [] [] [])⟩ := by
    simp only [liftCfg, haltList, unloadLabel, Bundle.tm, Bundle.outA]
    congr 1; congr 1; congr 1
    exact (singleK1_eq_haltList B.c₂.tm (P2.map B.c₂.outputAlphabet.invFun)).symm
  rw [h2c_end] at h2c
  have h2d := run_unloadRev B .sub2 .unloadRev2 .unloadDst2 rfl B.c₂.tm.initialState P2 X P1 [] [] none
  simp only [List.append_nil] at h2d
  have h2e := run_moveBufToAux B .unloadDst2 .selP2Rev .p2 rfl (by decide)
    (mkAux X P1 [] P2.reverse []) P2.reverse none rfl
  have h2e_aux : Function.update (Function.update (mkAux X P1 [] P2.reverse []) .buf []) .p2
      (P2.reverse.reverse ++ mkAux X P1 [] P2.reverse [] .p2) = mkAux X P1 P2 [] [] := by
    rw [update_mkAux_buf, update_mkAux_p2]; simp [mkAux]
  rw [h2e_aux] at h2e
  have hchain :=
    iterate_trans h1a <| iterate_trans h1b <| iterate_trans h1c <| iterate_trans h1d <|
    iterate_trans h1e <| iterate_trans h2a <| iterate_trans h2b <| iterate_trans h2c <|
    iterate_trans h2d h2e
  rw [← hinit] at hchain
  refine ⟨_, ?_, hchain⟩
  have hr1_le : hr1.steps ≤ B.c₁.time.eval X.length := hr1.steps_le_m
  have hr2_le : hr2.steps ≤ B.c₂.time.eval X.length := hr2.steps_le_m
  simp only [List.length_reverse]
  omega

private lemma combine_stage3 (B : Bundle) (I : RoutingInput) :
    let X := encodeInput I
    let P1 := encodePaths (B.route₁ I)
    let P2 := encodePaths (B.route₂ I)
    let selInp := X ++ [Computability.Γ'.bra] ++ P1 ++ [Computability.Γ'.bra] ++ P2
    ∃ steps, steps ≤ 2 * X.length + 4 * P1.length + 4 * P2.length +
        SelTM.selPoly.eval selInp.length + 12 ∧
      (flip bind (wrapTM B).step)^[steps]
        (some (auxCfg B .selP2Rev none (emptySub B) (mkAux X P1 P2 [] []))) =
        some (haltList (wrapTM B) (List.map (Equiv.refl Alphabet).invFun (encodePaths (selectRoute B.route₁ B.route₂ I)))) := by
  intro X P1 P2 selInp
  let c1 := if SelTM.feasibleBool I (B.route₁ I) then B.route₁ I else []
  let c2 := if SelTM.feasibleBool I (B.route₂ I) then B.route₂ I else []
  let ans := if c1.length < c2.length then c2 else c1
  have hans_eq : selectRoute B.route₁ B.route₂ I = ans := selectRoute_eq_bool B.route₁ B.route₂ I
  have h3a := run_moveAuxToBuf B .selP2Rev .selP2Load .p2 rfl (by decide) (emptySub B)
    (mkAux X P1 P2 [] []) P2 none rfl
  have h3a_aux : Function.update (Function.update (mkAux X P1 P2 [] []) .p2 []) .buf
      (P2.reverse ++ mkAux X P1 P2 [] [] .buf) = mkAux X P1 [] P2.reverse [] := by
    rw [update_mkAux_p2, update_mkAux_buf]; simp [mkAux]
  rw [h3a_aux] at h3a
  have h3b := run_selLoadBra B .selP2Load .selP1Rev rfl X P1 [] P2.reverse [] none
  rw [← emptySub_eq_update_nil B .sel, List.reverse_reverse, List.append_nil] at h3b
  let subP2 := Function.update (emptySub B) .sel
    (singleK0 (B.tm .sel) ((Computability.Γ'.bra :: P2).map (B.inA .sel).invFun))
  have h3c := run_moveAuxToBuf B .selP1Rev .selP1Load .p1 rfl (by decide) subP2
    (mkAux X P1 [] [] []) P1 none rfl
  have h3c_aux : Function.update (Function.update (mkAux X P1 [] [] []) .p1 []) .buf
      (P1.reverse ++ mkAux X P1 [] [] [] .buf) = mkAux X [] [] P1.reverse [] := by
    rw [update_mkAux_p1, update_mkAux_buf]; simp [mkAux]
  rw [h3c_aux] at h3c
  have h3d := run_selLoadBra B .selP1Load .selInpRev rfl X [] [] P1.reverse (Computability.Γ'.bra :: P2) none
  rw [List.reverse_reverse] at h3d
  let subP12 := Function.update (emptySub B) .sel
    (singleK0 (B.tm .sel) ((Computability.Γ'.bra :: (P1 ++ Computability.Γ'.bra :: P2)).map (B.inA .sel).invFun))
  have h3e := run_moveAuxToBuf B .selInpRev .selInpLoad .xOrig rfl (by decide) subP12
    (mkAux X [] [] [] []) X none rfl
  have h3e_aux : Function.update (Function.update (mkAux X [] [] [] []) .xOrig []) .buf
      (X.reverse ++ mkAux X [] [] [] [] .buf) = mkAux [] [] [] X.reverse [] := by
    rw [update_mkAux_x, update_mkAux_buf]; simp [mkAux]
  rw [h3e_aux] at h3e
  have h3f := run_selInpLoad B X.reverse (Computability.Γ'.bra :: (P1 ++ Computability.Γ'.bra :: P2)) none
  rw [List.reverse_reverse] at h3f
  have hselInp_eq : ((X ++ Computability.Γ'.bra :: (P1 ++ Computability.Γ'.bra :: P2)).map (B.inA .sel).invFun) =
      selInp := by
    simp only [selInp, Bundle.inA, List.append_assoc, List.cons_append, List.nil_append]
    exact List.map_id _
  rw [hselInp_eq] at h3f
  have hselSpec := SelTM.selTM_spec I (B.route₁ I) (B.route₂ I)
  dsimp only at hselSpec
  obtain ⟨selSteps, hselSteps, hselRun⟩ := hselSpec
  have h3g := iterate_liftCfg B (mkAux [] [] [] [] []) none .sel selSteps hselRun
  have h3g_end : liftCfg B (mkAux [] [] [] [] []) none .sel (haltList SelTM.selTM (encodePaths ans)) =
      ⟨some (.inr .unloadSelRev), (Function.update (initSub B) .sel SelTM.selTM.initialState, none),
        mkStk B (Function.update (emptySub B) .sel
          (singleK1 (B.tm .sel) ((encodePaths ans).map (B.outA .sel).invFun)))
          (mkAux [] [] [] [] [])⟩ := by
    simp only [liftCfg, haltList, unloadLabel, Bundle.tm, Bundle.outA]
    congr 1; congr 1; congr 1
    have hmid : (List.map (Equiv.refl Alphabet).invFun (encodePaths ans) : List (SelTM.selTM.Γ SelTM.selTM.k₁)) =
        encodePaths ans := List.map_id _
    rw [hmid]
    exact (singleK1_eq_haltList SelTM.selTM (encodePaths ans)).symm
  rw [h3g_end] at h3g
  have h3h := run_unloadRev B .sel .unloadSelRev .unloadSelOut rfl SelTM.selTM.initialState
    (encodePaths ans) [] [] [] [] none
  simp only [List.append_nil] at h3h
  have h3i := run_unloadSelOut B (encodePaths ans).reverse [] none
  simp only [List.reverse_reverse, List.append_nil] at h3i
  have hchain :=
    iterate_trans h3a <| iterate_trans h3b <| iterate_trans h3c <| iterate_trans h3d <|
    iterate_trans h3e <| iterate_trans h3f <| iterate_trans h3g <| iterate_trans h3h h3i
  have hout_eq : List.map (Equiv.refl Alphabet).invFun (encodePaths (selectRoute B.route₁ B.route₂ I)) =
      encodePaths ans := by
    rw [hans_eq]; simp
  refine ⟨_, ?_, by rw [hout_eq]; exact hchain⟩
  have hans_len : (encodePaths ans).length ≤ P1.length + P2.length + 1 := by
    have hc1_le : (encodePaths c1).length ≤ P1.length + 1 := by
      dsimp only [c1]; split_ifs
      · exact Nat.le_succ _
      · simp [encodePaths, encodeNat, encodeNat_bits_zero]
    have hc2_le : (encodePaths c2).length ≤ P2.length + 1 := by
      dsimp only [c2]; split_ifs
      · exact Nat.le_succ _
      · simp [encodePaths, encodeNat, encodeNat_bits_zero]
    dsimp only [ans]; split_ifs <;> omega
  change selSteps ≤ SelTM.selPoly.eval selInp.length at hselSteps
  simp only [List.length_reverse]
  omega

private lemma combine_outputs_exists (B : Bundle) (I : RoutingInput) :
    ∃ steps, steps ≤ (combinePoly B).eval (encodeInput I).length ∧
      (flip bind (wrapTM B).step)^[steps]
        (some (initList (wrapTM B) (List.map (Equiv.refl Alphabet).invFun (encodeInput I)))) =
        Option.map (haltList (wrapTM B))
          (some (List.map (Equiv.refl Alphabet).invFun (encodePaths (selectRoute B.route₁ B.route₂ I)))) := by
  let X := encodeInput I
  let P1 := encodePaths (B.route₁ I)
  let P2 := encodePaths (B.route₂ I)
  let selInp := X ++ [Computability.Γ'.bra] ++ P1 ++ [Computability.Γ'.bra] ++ P2
  obtain ⟨s1, hs1, hr1⟩ := combine_stage12 B I
  obtain ⟨s2, hs2, hr2⟩ := combine_stage3 B I
  refine ⟨s1 + s2, ?_, ?_⟩
  · let Q : Polynomial ℕ :=
      Polynomial.C 3 * Polynomial.X +
        Polynomial.C (maxPush B.c₁.tm) * B.c₁.time +
        Polynomial.C (maxPush B.c₂.tm) * B.c₂.time + Polynomial.C 2
    have hP1 : P1.length ≤ X.length + B.c₁.time.eval X.length * maxPush B.c₁.tm :=
      tm2_output_length_le B.c₁ I
    have hP2 : P2.length ≤ X.length + B.c₂.time.eval X.length * maxPush B.c₂.tm :=
      tm2_output_length_le B.c₂ I
    have hQ_eval : Q.eval X.length =
        3 * X.length + maxPush B.c₁.tm * B.c₁.time.eval X.length +
          maxPush B.c₂.tm * B.c₂.time.eval X.length + 2 := by
      simp [Q]
    have hsel_len : selInp.length = X.length + 1 + P1.length + 1 + P2.length := by
      simp only [selInp, List.length_append, List.length_singleton]
    have hsel_le_Q : selInp.length ≤ Q.eval X.length := by
      rw [hQ_eval, hsel_len]
      have hm1 : B.c₁.time.eval X.length * maxPush B.c₁.tm = maxPush B.c₁.tm * B.c₁.time.eval X.length :=
        Nat.mul_comm _ _
      have hm2 : B.c₂.time.eval X.length * maxPush B.c₂.tm = maxPush B.c₂.tm * B.c₂.time.eval X.length :=
        Nat.mul_comm _ _
      omega
    have hsel_poly : SelTM.selPoly.eval selInp.length ≤ (SelTM.selPoly.comp Q).eval X.length := by
      rw [Polynomial.eval_comp]
      exact poly_eval_mono SelTM.selPoly hsel_le_Q
    have htot_poly : (combinePoly B).eval X.length =
        10 * Q.eval X.length + B.c₁.time.eval X.length + B.c₂.time.eval X.length +
          (SelTM.selPoly.comp Q).eval X.length + 30 := by
      simp [combinePoly, Q]
    change s1 ≤ 4 * X.length + 2 * P1.length + 2 * P2.length +
      B.c₁.time.eval X.length + B.c₂.time.eval X.length + 10 at hs1
    change s2 ≤ 2 * X.length + 4 * P1.length + 4 * P2.length +
      SelTM.selPoly.eval selInp.length + 12 at hs2
    change s1 + s2 ≤ (combinePoly B).eval X.length
    rw [htot_poly]
    omega
  · simp only [Option.map_some]
    exact iterate_trans hr1 hr2

private noncomputable def combinePolyTime (B : Bundle) :
    TM2ComputableInPolyTime encodeInput encodePaths (selectRoute B.route₁ B.route₂) where
  tm := wrapTM B
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := combinePoly B
  outputsFun I := evalsOfExists (combine_outputs_exists B I)

end Combine

end OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3Proof

theorem OMA.solution : OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3 := by
  intro route₁ route₂ ⟨c₁⟩ ⟨c₂⟩
  refine ⟨OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3Proof.selectRoute route₁ route₂,
    ⟨OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3Proof.Combine.combinePolyTime
      ⟨route₁, route₂, c₁, c₂⟩⟩,
    OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H3Proof.selectRoute_spec route₁ route₂⟩

