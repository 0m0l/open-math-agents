import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H2_R1

/-!
# Circuit-Consistency Lies in NP (`ComplexityTheory.P_ne_NP.R3.H2.R1.H1`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H1` by constructing:
1. A unary-indexed circuit witness encoding `encCircuit` of quadratic size
   `≤ 3 * z.length ^ 2 + 10 * z.length + 8`.
2. A pure functional verifier `verify : List Bool × List Bool → Bool` equivalent to
   `consistProp` under the quadratic witness length bound.
3. A single direct 9-stack `FinTM2` verifier `M` computing `verify` in cubic time
   in `|bitEncode (z, w)|`, yielding `IsPolyTime verify` and thus `consistLang ∈ NP`.
-/

namespace R3H2R1H1

open BitstringEncoding Computability ComplexityTheory StateTransition Turing

/- ## Section 1: Pure Specification and Functional Verifier -/

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Cir := List Gate × ℕ

def cirValid (n : ℕ) (c : Cir) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def cirRun (c : Cir) (x : List Bool) : Bool :=
  (evalWires c.1 x)[c.2]?.getD false

def encUnary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

def encConsist (n s : ℕ) (pairs : List (List Bool × Bool)) : List Bool :=
  encUnary n ++ encUnary s ++ pairs.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]

def lut4 (b0 b1 b2 b3 x y : Bool) : Bool :=
  cond x (cond y b3 b2) (cond y b1 b0)

lemma lut4_eq (f : Bool → Bool → Bool) :
    lut4 (f false false) (f false true) (f true false) (f true true) = f := by
  funext x y
  cases x <;> cases y <;> rfl

def encGate (g : Gate) : List Bool :=
  [g.1 false false, g.1 false true, g.1 true false, g.1 true true] ++
    encUnary g.2.1 ++ encUnary g.2.2

def encCircuit (c : Cir) : List Bool :=
  c.1.flatMap (fun g => true :: encGate g) ++ [false] ++ encUnary c.2

def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

lemma parseUnary_encUnary (k : ℕ) (rest : List Bool) :
    parseUnary (encUnary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : encUnary (k + 1) ++ rest = true :: (encUnary k ++ rest) := by
        simp [encUnary, List.replicate_succ]
      rw [h, parseUnary, ih]
      rfl

lemma parseUnary_eq_some_iff :
    ∀ {l : List Bool} {k : ℕ} {rest : List Bool},
      parseUnary l = some (k, rest) ↔ l = encUnary k ++ rest
  | [], k, rest => by
      constructor
      · intro h; simp [parseUnary] at h
      · intro h; cases k <;> simp [encUnary] at h
  | false :: xs, k, rest => by
      constructor
      · intro h
        simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      · intro h
        cases k with
        | zero => simp [encUnary] at h; simp [parseUnary, h]
        | succ k => simp [encUnary, List.replicate_succ] at h
  | true :: xs, k, rest => by
      constructor
      · intro h
        simp only [parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨k', r'⟩, h1, h2⟩
        simp only [Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        rw [(parseUnary_eq_some_iff.mp h1)]
        simp [encUnary, List.replicate_succ]
      · intro h
        cases k with
        | zero => simp [encUnary] at h
        | succ k =>
            simp only [encUnary, List.replicate_succ, List.cons_append, List.cons.injEq,
              true_and] at h
            simp only [parseUnary, parseUnary_eq_some_iff.mpr h, Option.map_some]

def parseGates (wireCnt : ℕ) : ℕ → List Bool → Option (List Gate × List Bool)
  | _, [] => none
  | _, false :: rest => some ([], rest)
  | 0, true :: _ => none
  | s + 1, true :: b0 :: b1 :: b2 :: b3 :: rest =>
      match parseUnary rest with
      | none => none
      | some (u, rest1) =>
          if u < wireCnt then
            match parseUnary rest1 with
            | none => none
            | some (v, rest2) =>
                if v < wireCnt then
                  (parseGates (wireCnt + 1) s rest2).map fun p =>
                    ((lut4 b0 b1 b2 b3, u, v) :: p.1, p.2)
                else none
          else none
  | _ + 1, true :: _ => none

def parseCircuit (n s : ℕ) (w : List Bool) : Option Cir :=
  match parseGates n s w with
  | none => none
  | some (gs, rest) =>
      match parseUnary rest with
      | some (out, []) => if out < n + gs.length then some (gs, out) else none
      | _ => none

lemma parseGates_sound :
    ∀ {wireCnt s : ℕ} {w : List Bool} {gs : List Gate} {rest : List Bool},
      parseGates wireCnt s w = some (gs, rest) →
      gs.length ≤ s ∧
      w = gs.flatMap (fun g => true :: encGate g) ++ false :: rest ∧
      ∀ i (hi : i < gs.length), gs[i].2.1 < wireCnt + i ∧ gs[i].2.2 < wireCnt + i
  | _, _, [], _, _, h => by simp [parseGates] at h
  | _, _, false :: xs, gs, rest, h => by
      simp only [parseGates, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le _, rfl, fun i hi => by simp at hi⟩
  | _, 0, true :: _, _, _, h => by simp [parseGates] at h
  | _, _ + 1, [true], _, _, h => by simp [parseGates] at h
  | _, _ + 1, [true, _], _, _, h => by simp [parseGates] at h
  | _, _ + 1, [true, _, _], _, _, h => by simp [parseGates] at h
  | _, _ + 1, [true, _, _, _], _, _, h => by simp [parseGates] at h
  | wireCnt, s + 1, true :: b0 :: b1 :: b2 :: b3 :: r0, gs, rest, h => by
      simp only [parseGates] at h
      cases hu : parseUnary r0 with
      | none => simp [hu] at h
      | some pu =>
          rcases pu with ⟨u, r1⟩
          simp only [hu] at h
          split_ifs at h with hult
          cases hv : parseUnary r1 with
          | none => simp [hv] at h
          | some pv =>
              rcases pv with ⟨v, r2⟩
              simp only [hv] at h
              split_ifs at h with hvlt
              simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨gs', rest'⟩, hrec, hpair⟩
              simp only [Prod.mk.injEq] at hpair
              rcases hpair with ⟨rfl, rfl⟩
              obtain ⟨hlen, hw, hval⟩ := parseGates_sound hrec
              have hr0 := parseUnary_eq_some_iff.mp hu
              have hr1 := parseUnary_eq_some_iff.mp hv
              refine ⟨by simp; omega, ?_, ?_⟩
              · rw [hr0, hr1, hw]
                simp [encGate, lut4, List.append_assoc]
              · intro i hi
                cases i with
                | zero => exact ⟨hult, hvlt⟩
                | succ i =>
                    have hi' : i < gs'.length := by simp at hi; omega
                    have hv' := hval i hi'
                    simpa [Nat.add_assoc, Nat.add_comm 1 i] using hv'

lemma parseGates_complete :
    ∀ (wireCnt s : ℕ) (gs : List Gate) (rest : List Bool),
      gs.length ≤ s →
      (∀ i (hi : i < gs.length), gs[i].2.1 < wireCnt + i ∧ gs[i].2.2 < wireCnt + i) →
      parseGates wireCnt s (gs.flatMap (fun g => true :: encGate g) ++ false :: rest) =
        some (gs, rest)
  | _, _, [], _, _, _ => by simp [parseGates]
  | _, 0, _ :: _, _, hlen, _ => by simp at hlen
  | wireCnt, s + 1, g :: gs, rest, hlen, hval => by
      have h0 : g.2.1 < wireCnt ∧ g.2.2 < wireCnt := hval 0 (by simp)
      have hrest_val : ∀ i (hi : i < gs.length),
          gs[i].2.1 < (wireCnt + 1) + i ∧ gs[i].2.2 < (wireCnt + 1) + i := by
        intro i hi
        have hv := hval (i + 1) (by simp; try omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hv
      have hrec := parseGates_complete (wireCnt + 1) s gs rest (by simp at hlen; omega) hrest_val
      have hflat :
          (g :: gs).flatMap (fun g => true :: encGate g) ++ false :: rest =
            true :: g.1 false false :: g.1 false true :: g.1 true false :: g.1 true true ::
              (encUnary g.2.1 ++ (encUnary g.2.2 ++
                (gs.flatMap (fun g => true :: encGate g) ++ false :: rest))) := by
        simp [encGate, List.append_assoc]
      rw [hflat]
      simp only [parseGates, parseUnary_encUnary, h0.1, h0.2, ↓reduceIte, hrec, Option.map_some,
        lut4_eq]

lemma parseCircuit_sound {n s : ℕ} {w : List Bool} {c : Cir}
    (h : parseCircuit n s w = some c) :
    cirValid n c ∧ c.1.length ≤ s ∧ w = encCircuit c := by
  unfold parseCircuit at h
  cases hg : parseGates n s w with
  | none => simp [hg] at h
  | some pg =>
      rcases pg with ⟨gs, rest⟩
      simp only [hg] at h
      cases ho : parseUnary rest with
      | none => simp [ho] at h
      | some po =>
          rcases po with ⟨out, tail⟩
          cases tail with
          | cons _ _ => simp [ho] at h
          | nil =>
              simp only [ho] at h
              split_ifs at h with hout
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨hlen, hw, hval⟩ := parseGates_sound hg
              have hrest := parseUnary_eq_some_iff.mp ho
              refine ⟨⟨hout, hval⟩, hlen, ?_⟩
              rw [hw, hrest]
              simp [encCircuit, List.append_assoc]

lemma parseCircuit_complete {n s : ℕ} {c : Cir}
    (hval : cirValid n c) (hlen : c.1.length ≤ s) :
    parseCircuit n s (encCircuit c) = some c := by
  unfold parseCircuit encCircuit
  have h1 : c.1.flatMap (fun g => true :: encGate g) ++ [false] ++ encUnary c.2 =
      c.1.flatMap (fun g => true :: encGate g) ++ false :: encUnary c.2 := by
    simp [List.append_assoc]
  rw [h1, parseGates_complete n s c.1 (encUnary c.2) hlen hval.2]
  dsimp only
  have h2 : encUnary c.2 = encUnary c.2 ++ [] := by simp
  rw [h2, parseUnary_encUnary]
  simp [hval.1]

def checkPairs (n : ℕ) (c : Cir) : List Bool → Bool
  | [false] => true
  | true :: rest =>
      if n + 1 ≤ rest.length then
        let x := rest.take n
        let b := (rest.drop n).headD false
        if cirRun c x == b then checkPairs n c (rest.drop (n + 1)) else false
      else false
  | _ => false
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

lemma checkPairs_iff (n : ℕ) (c : Cir) :
    ∀ l : List Bool,
      checkPairs n c l = true ↔
        ∃ pairs : List (List Bool × Bool),
          (∀ p ∈ pairs, p.1.length = n) ∧
          l = pairs.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false] ∧
          ∀ p ∈ pairs, cirRun c p.1 = p.2 := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ len ih =>
      cases l with
      | nil =>
          simp only [checkPairs, Bool.false_eq_true, false_iff]
          rintro ⟨pairs, _, heq, _⟩
          cases pairs <;> simp at heq
      | cons hd tl =>
          cases hd with
          | false =>
              cases tl with
              | nil =>
                  simp only [checkPairs, true_iff]
                  exact ⟨[], by simp, rfl, by simp⟩
              | cons _ _ =>
                  simp only [checkPairs, Bool.false_eq_true, false_iff]
                  rintro ⟨pairs, _, heq, _⟩
                  cases pairs <;> simp at heq
          | true =>
              rw [checkPairs]
              constructor
              · intro h
                split_ifs at h with hlen
                dsimp only at h
                split_ifs at h with hrun
                have hlt : (tl.drop (n + 1)).length < len := by
                  simp only [List.length_drop, ← hn, List.length_cons]; omega
                obtain ⟨pairs, hp_len, hp_eq, hp_run⟩ := (ih _ hlt _ rfl).mp h
                set x := tl.take n
                set b := (tl.drop n).headD false
                have hx_len : x.length = n := by
                  simp only [x, List.length_take]; omega
                have htl_split : tl = x ++ [b] ++ tl.drop (n + 1) := by
                  have h1 : tl = tl.take n ++ tl.drop n := (List.take_append_drop n tl).symm
                  have hdn_pos : 0 < (tl.drop n).length := by simp; omega
                  cases hdn : tl.drop n with
                  | nil => simp [hdn] at hdn_pos
                  | cons b0 rest0 =>
                      have hb : b = b0 := by simp [b, hdn]
                      have hdrop1 : tl.drop (n + 1) = rest0 := by
                        rw [← List.drop_drop, hdn]; rfl
                      rw [hb, hdrop1]
                      simpa [x, hdn, List.append_assoc] using h1
                refine ⟨(x, b) :: pairs, ?_, ?_, ?_⟩
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hm
                  · exact hx_len
                  · exact hp_len p hm
                · simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
                  rw [← hp_eq]
                  simpa [List.append_assoc] using congrArg (true :: ·) htl_split
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hm
                  · simpa using hrun
                  · exact hp_run p hm
              · rintro ⟨pairs, hp_len, hp_eq, hp_run⟩
                cases pairs with
                | nil => simp at hp_eq
                | cons p ps =>
                    rcases p with ⟨x, b⟩
                    have hx_len : x.length = n := hp_len (x, b) (List.mem_cons_self ..)
                    simp only [List.flatMap_cons, List.cons_append, List.append_assoc,
                      List.cons.injEq, true_and] at hp_eq
                    have hlen : n + 1 ≤ tl.length := by
                      rw [hp_eq]; simp [hx_len]
                    have htake : tl.take n = x := by
                      rw [hp_eq, List.take_left' hx_len]
                    have hdrop : tl.drop n = b :: (ps.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]) := by
                      rw [hp_eq, List.drop_left' hx_len]; rfl
                    have hb : (tl.drop n).headD false = b := by rw [hdrop]; rfl
                    have hdrop1 : tl.drop (n + 1) = ps.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false] := by
                      rw [← List.drop_drop, hdrop]; rfl
                    have hrun : (cirRun c x == b) = true := by
                      simp [hp_run (x, b) (List.mem_cons_self ..)]
                    rw [if_pos hlen]
                    dsimp only
                    rw [htake, hb, if_pos hrun, hdrop1]
                    have hlt : (tl.drop (n + 1)).length < len := by
                      simp only [List.length_drop, ← hn, List.length_cons]; omega
                    rw [← hdrop1]
                    exact (ih _ hlt _ rfl).mpr ⟨ps,
                      fun q hq => hp_len q (List.mem_cons_of_mem _ hq),
                      hdrop1,
                      fun q hq => hp_run q (List.mem_cons_of_mem _ hq)⟩

def verify (p : List Bool × List Bool) : Bool :=
  match parseUnary p.1 with
  | none => false
  | some (n, z1) =>
      match parseUnary z1 with
      | none => false
      | some (s, z2) =>
          match parseCircuit n s p.2 with
          | none => false
          | some c => checkPairs n c z2

lemma encCircuit_length_le {n s : ℕ} {c : Cir} (hval : cirValid n c) (hlen : c.1.length ≤ s) :
    (encCircuit c).length ≤ (s + 1) * (2 * (n + s) + 7) := by
  have hgate : ∀ (gs : List Gate) (k : ℕ),
      (∀ i (hi : i < gs.length), gs[i].2.1 < k + i ∧ gs[i].2.2 < k + i) →
      (gs.flatMap (fun g => true :: encGate g)).length ≤ gs.length * (2 * (k + gs.length) + 7) := by
    intro gs
    induction gs with
    | nil => intro _ _; simp
    | cons g gs ih =>
        intro k hv
        have h0 : g.2.1 < k ∧ g.2.2 < k := hv 0 (by simp)
        have hrec := ih (k + 1) (fun i hi => by
          have := hv (i + 1) (by simp; try omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        have hlen_g : (true :: encGate g).length = 7 + g.2.1 + g.2.2 := by
          simp [encGate, encUnary]; omega
        rw [List.flatMap_cons, List.length_append, hlen_g, List.length_cons]
        have hbound : gs.length * (2 * (k + 1 + gs.length) + 7) =
            gs.length * (2 * (k + (gs.length + 1)) + 7) := by ring_nf
        have hhead : 7 + g.2.1 + g.2.2 ≤ 2 * (k + (gs.length + 1)) + 7 := by omega
        have hrhs : (2 * (k + (gs.length + 1)) + 7) + gs.length * (2 * (k + (gs.length + 1)) + 7) =
            (gs.length + 1) * (2 * (k + (gs.length + 1)) + 7) := by ring
        omega
  have h1 := hgate c.1 n hval.2
  have h2 : c.1.length * (2 * (n + c.1.length) + 7) ≤ s * (2 * (n + s) + 7) := by
    exact Nat.mul_le_mul hlen (by omega)
  have h3 : c.2 < n + s := by have := hval.1; omega
  simp only [encCircuit, List.length_append, List.length_singleton, encUnary, List.length_replicate]
  calc (c.1.flatMap fun g => true :: encGate g).length + 1 + (c.2 + 1)
      ≤ s * (2 * (n + s) + 7) + (2 * (n + s) + 7) := by omega
    _ = (s + 1) * (2 * (n + s) + 7) := by ring

noncomputable def witPoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X + Polynomial.C 8

lemma verify_spec (z : List Bool) :
    (∃ n s : ℕ, ∃ pairs : List (List Bool × Bool),
        (∀ p ∈ pairs, p.1.length = n) ∧ z = encConsist n s pairs ∧
        ∃ c : Cir, cirValid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ pairs, cirRun c p.1 = p.2) ↔
      ∃ w : List Bool, w.length ≤ witPoly.eval z.length ∧ verify (z, w) = true := by
  constructor
  · rintro ⟨n, s, pairs, hp_len, rfl, c, hc_val, hc_len, hc_run⟩
    refine ⟨encCircuit c, ?_, ?_⟩
    · have hz_ge : n + s + 3 ≤ (encConsist n s pairs).length := by
        simp [encConsist, encUnary]; omega
      have hw := encCircuit_length_le hc_val hc_len
      have h1 : (s + 1) * (2 * (n + s) + 7) ≤
          ((encConsist n s pairs).length + 1) * (2 * (encConsist n s pairs).length + 7) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hpoly : witPoly.eval (encConsist n s pairs).length =
          3 * (encConsist n s pairs).length ^ 2 + 10 * (encConsist n s pairs).length + 8 := by
        simp [witPoly]
      rw [hpoly]
      nlinarith
    · unfold verify encConsist
      simp only [List.append_assoc]
      rw [parseUnary_encUnary]
      dsimp only
      rw [parseUnary_encUnary]
      dsimp only
      rw [parseCircuit_complete hc_val hc_len]
      dsimp only
      exact (checkPairs_iff n c _).mpr ⟨pairs, hp_len, rfl, hc_run⟩
  · rintro ⟨w, _, hv⟩
    unfold verify at hv
    cases h1 : parseUnary z with
    | none => simp [h1] at hv
    | some p1 =>
        rcases p1 with ⟨n, z1⟩
        simp only [h1] at hv
        cases h2 : parseUnary z1 with
        | none => simp [h2] at hv
        | some p2 =>
            rcases p2 with ⟨s, z2⟩
            simp only [h2] at hv
            cases h3 : parseCircuit n s w with
            | none => simp [h3] at hv
            | some c =>
                simp only [h3] at hv
                obtain ⟨hc_val, hc_len, _⟩ := parseCircuit_sound h3
                obtain ⟨pairs, hp_len, hz2, hp_run⟩ := (checkPairs_iff n c z2).mp hv
                refine ⟨n, s, pairs, hp_len, ?_, c, hc_val, hc_len, hp_run⟩
                rw [parseUnary_eq_some_iff.mp h1, parseUnary_eq_some_iff.mp h2, hz2]
                simp [encConsist, List.append_assoc]

/- ## Section 2: Direct 9-Stack `FinTM2` Verifier -/

inductive K
  | io | z | w | wBuf | n | nBuf | s | wires | wiresBuf
  deriving DecidableEq

instance : Fintype K :=
  ⟨⟨([K.io, .z, .w, .wBuf, .n, .nBuf, .s, .wires, .wiresBuf] : List K), by decide⟩,
   fun k => by cases k <;> decide⟩

structure Reg where
  b0 : Bool := false
  b1 : Bool := false
  b2 : Bool := false
  b3 : Bool := false
  val : Bool := false
  ans : Bool := false
  cur : Option Bool := none
  deriving DecidableEq

instance : Fintype Reg :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × Bool × Option Bool)
    { toFun := fun ⟨b0, b1, b2, b3, val, ans, cur⟩ => ⟨b0, b1, b2, b3, val, ans, cur⟩
      invFun := fun r => ⟨r.b0, r.b1, r.b2, r.b3, r.val, r.ans, r.cur⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

inductive Lab
  | unpackZ | revZ | unpackW | revW
  | parseN | parseS
  | valGateLoop | valTT | valU | valURestore | valV | valVRestore | valOut
  | clearWiresVal | clearWiresBufVal | restoreWVal
  | pairLoop | readX | restoreN | revX
  | evalGateLoop | evalReadU | evalRestoreU | evalReadV | evalAppend1 | evalAppend2 | evalOut
  | clearWiresPair | clearWiresBufPair | restoreWPair
  | accept | reject
  | cleanZ | cleanW | cleanWBuf | cleanN | cleanNBuf | cleanS | cleanWires | cleanWiresBuf
  | finish
  deriving DecidableEq

def Lab.toFin : Lab → Fin 41
  | .unpackZ => 0 | .revZ => 1 | .unpackW => 2 | .revW => 3
  | .parseN => 4 | .parseS => 5
  | .valGateLoop => 6 | .valTT => 7 | .valU => 8 | .valURestore => 9
  | .valV => 10 | .valVRestore => 11 | .valOut => 12
  | .clearWiresVal => 13 | .clearWiresBufVal => 14 | .restoreWVal => 15
  | .pairLoop => 16 | .readX => 17 | .restoreN => 18 | .revX => 19
  | .evalGateLoop => 20 | .evalReadU => 21 | .evalRestoreU => 22 | .evalReadV => 23
  | .evalAppend1 => 24 | .evalAppend2 => 25 | .evalOut => 26
  | .clearWiresPair => 27 | .clearWiresBufPair => 28 | .restoreWPair => 29
  | .accept => 30 | .reject => 31
  | .cleanZ => 32 | .cleanW => 33 | .cleanWBuf => 34 | .cleanN => 35
  | .cleanNBuf => 36 | .cleanS => 37 | .cleanWires => 38 | .cleanWiresBuf => 39
  | .finish => 40

def Lab.ofFin : Fin 41 → Lab
  | ⟨0, _⟩ => .unpackZ | ⟨1, _⟩ => .revZ | ⟨2, _⟩ => .unpackW | ⟨3, _⟩ => .revW
  | ⟨4, _⟩ => .parseN | ⟨5, _⟩ => .parseS
  | ⟨6, _⟩ => .valGateLoop | ⟨7, _⟩ => .valTT | ⟨8, _⟩ => .valU | ⟨9, _⟩ => .valURestore
  | ⟨10, _⟩ => .valV | ⟨11, _⟩ => .valVRestore | ⟨12, _⟩ => .valOut
  | ⟨13, _⟩ => .clearWiresVal | ⟨14, _⟩ => .clearWiresBufVal | ⟨15, _⟩ => .restoreWVal
  | ⟨16, _⟩ => .pairLoop | ⟨17, _⟩ => .readX | ⟨18, _⟩ => .restoreN | ⟨19, _⟩ => .revX
  | ⟨20, _⟩ => .evalGateLoop | ⟨21, _⟩ => .evalReadU | ⟨22, _⟩ => .evalRestoreU | ⟨23, _⟩ => .evalReadV
  | ⟨24, _⟩ => .evalAppend1 | ⟨25, _⟩ => .evalAppend2 | ⟨26, _⟩ => .evalOut
  | ⟨27, _⟩ => .clearWiresPair | ⟨28, _⟩ => .clearWiresBufPair | ⟨29, _⟩ => .restoreWPair
  | ⟨30, _⟩ => .accept | ⟨31, _⟩ => .reject
  | ⟨32, _⟩ => .cleanZ | ⟨33, _⟩ => .cleanW | ⟨34, _⟩ => .cleanWBuf | ⟨35, _⟩ => .cleanN
  | ⟨36, _⟩ => .cleanNBuf | ⟨37, _⟩ => .cleanS | ⟨38, _⟩ => .cleanWires | ⟨39, _⟩ => .cleanWiresBuf
  | ⟨40, _⟩ => .finish
  | ⟨_ + 41, h⟩ => absurd h (by omega)

instance : Fintype Lab :=
  Fintype.ofEquiv (Fin 41)
    { toFun := Lab.ofFin
      invFun := Lab.toFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Reg
  | .unpackZ =>
      .pop .io (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.pop .io (fun r _ => r) <|
         .pop .io (fun r _ => r) <|
         .pop .io (fun r o => { r with cur := o }) <|
         .push .wBuf (fun r => r.cur.getD false) <|
         .pop .io (fun r _ => r) <|
         .pop .io (fun r _ => r) <|
         .goto fun _ => .unpackZ)
        (.goto fun _ => .revZ)
  | .revZ =>
      .pop .wBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .z (fun r => r.cur.getD false) <| .goto fun _ => .revZ)
        (.goto fun _ => .unpackW)
  | .unpackW =>
      .pop .io (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.pop .io (fun r o => { r with cur := o }) <|
         .push .wBuf (fun r => r.cur.getD false) <|
         .pop .io (fun r _ => r) <|
         .goto fun _ => .unpackW)
        (.goto fun _ => .revW)
  | .revW =>
      .pop .wBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .w (fun r => r.cur.getD false) <| .goto fun _ => .revW)
        (.goto fun _ => .parseN)
  | .parseN =>
      .pop .z (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .n (fun _ => true) <| .push .wires (fun _ => true) <| .goto fun _ => .parseN)
        (.branch (fun r => r.cur == some false)
          (.goto fun _ => .parseS)
          (.goto fun _ => .reject))
  | .parseS =>
      .pop .z (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .s (fun _ => true) <| .goto fun _ => .parseS)
        (.branch (fun r => r.cur == some false)
          (.goto fun _ => .valGateLoop)
          (.goto fun _ => .reject))
  | .valGateLoop =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .s (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.goto fun _ => .valTT)
           (.goto fun _ => .reject))
        (.branch (fun r => r.cur == some false)
          (.push .wBuf (fun _ => false) <| .goto fun _ => .valOut)
          (.goto fun _ => .reject))
  | .valTT =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wBuf (fun r => r.cur.getD false) <|
         .pop .w (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.push .wBuf (fun r => r.cur.getD false) <|
            .pop .w (fun r o => { r with cur := o }) <|
            .branch (fun r => r.cur.isSome)
              (.push .wBuf (fun r => r.cur.getD false) <|
               .pop .w (fun r o => { r with cur := o }) <|
               .branch (fun r => r.cur.isSome)
                 (.push .wBuf (fun r => r.cur.getD false) <| .goto fun _ => .valU)
                 (.goto fun _ => .reject))
              (.goto fun _ => .reject))
           (.goto fun _ => .reject))
        (.goto fun _ => .reject)
  | .valU =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.push .wiresBuf (fun r => r.cur.getD false) <| .goto fun _ => .valU)
           (.goto fun _ => .reject))
        (.branch (fun r => r.cur == some false)
          (.push .wBuf (fun _ => false) <|
           .peek .wires (fun r o => { r with cur := o }) <|
           .branch (fun r => r.cur.isSome)
             (.goto fun _ => .valURestore)
             (.goto fun _ => .reject))
          (.goto fun _ => .reject))
  | .valURestore =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wires (fun r => r.cur.getD false) <| .goto fun _ => .valURestore)
        (.goto fun _ => .valV)
  | .valV =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.push .wiresBuf (fun r => r.cur.getD false) <| .goto fun _ => .valV)
           (.goto fun _ => .reject))
        (.branch (fun r => r.cur == some false)
          (.push .wBuf (fun _ => false) <|
           .peek .wires (fun r o => { r with cur := o }) <|
           .branch (fun r => r.cur.isSome)
             (.goto fun _ => .valVRestore)
             (.goto fun _ => .reject))
          (.goto fun _ => .reject))
  | .valVRestore =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wires (fun r => r.cur.getD false) <| .goto fun _ => .valVRestore)
        (.push .wires (fun _ => true) <| .goto fun _ => .valGateLoop)
  | .valOut =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.push .wiresBuf (fun r => r.cur.getD false) <| .goto fun _ => .valOut)
           (.goto fun _ => .reject))
        (.branch (fun r => r.cur == some false)
          (.push .wBuf (fun _ => false) <|
           .peek .wires (fun r o => { r with cur := o }) <|
           .branch (fun r => r.cur.isSome)
             (.peek .w (fun r o => { r with cur := o }) <|
              .branch (fun r => r.cur.isNone)
                (.goto fun _ => .clearWiresVal)
                (.goto fun _ => .reject))
             (.goto fun _ => .reject))
          (.goto fun _ => .reject))
  | .clearWiresVal =>
      .pop .wires (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.goto fun _ => .clearWiresVal)
        (.goto fun _ => .clearWiresBufVal)
  | .clearWiresBufVal =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.goto fun _ => .clearWiresBufVal)
        (.goto fun _ => .restoreWVal)
  | .restoreWVal =>
      .pop .wBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .w (fun r => r.cur.getD false) <| .goto fun _ => .restoreWVal)
        (.goto fun _ => .pairLoop)
  | .pairLoop =>
      .pop .z (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.goto fun _ => .readX)
        (.branch (fun r => r.cur == some false)
          (.peek .z (fun r o => { r with cur := o }) <|
           .branch (fun r => r.cur.isNone)
             (.goto fun _ => .accept)
             (.goto fun _ => .reject))
          (.goto fun _ => .reject))
  | .readX =>
      .pop .n (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .nBuf (fun _ => true) <|
         .pop .z (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.push .wiresBuf (fun r => r.cur.getD false) <| .goto fun _ => .readX)
           (.goto fun _ => .reject))
        (.pop .z (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.isSome)
           (.load (fun r => { r with ans := r.cur.getD false }) <| .goto fun _ => .restoreN)
           (.goto fun _ => .reject))
  | .restoreN =>
      .pop .nBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .n (fun _ => true) <| .goto fun _ => .restoreN)
        (.goto fun _ => .revX)
  | .revX =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wires (fun r => r.cur.getD false) <| .goto fun _ => .revX)
        (.goto fun _ => .evalGateLoop)
  | .evalGateLoop =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .w (fun r o => { r with b0 := o.getD false }) <|
         .push .wBuf (fun r => r.b0) <|
         .pop .w (fun r o => { r with b1 := o.getD false }) <|
         .push .wBuf (fun r => r.b1) <|
         .pop .w (fun r o => { r with b2 := o.getD false }) <|
         .push .wBuf (fun r => r.b2) <|
         .pop .w (fun r o => { r with b3 := o.getD false }) <|
         .push .wBuf (fun r => r.b3) <|
         .goto fun _ => .evalReadU)
        (.push .wBuf (fun _ => false) <| .goto fun _ => .evalOut)
  | .evalReadU =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .push .wiresBuf (fun r => r.cur.getD false) <|
         .goto fun _ => .evalReadU)
        (.push .wBuf (fun _ => false) <|
         .peek .wires (fun r o => { r with val := o.getD false }) <|
         .goto fun _ => .evalRestoreU)
  | .evalRestoreU =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wires (fun r => r.cur.getD false) <| .goto fun _ => .evalRestoreU)
        (.goto fun _ => .evalReadV)
  | .evalReadV =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .push .wiresBuf (fun r => r.cur.getD false) <|
         .goto fun _ => .evalReadV)
        (.push .wBuf (fun _ => false) <|
         .peek .wires (fun r o =>
           { r with val := lut4 r.b0 r.b1 r.b2 r.b3 r.val (o.getD false) }) <|
         .goto fun _ => .evalAppend1)
  | .evalAppend1 =>
      .pop .wires (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wiresBuf (fun r => r.cur.getD false) <| .goto fun _ => .evalAppend1)
        (.push .wires (fun r => r.val) <| .goto fun _ => .evalAppend2)
  | .evalAppend2 =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .wires (fun r => r.cur.getD false) <| .goto fun _ => .evalAppend2)
        (.goto fun _ => .evalGateLoop)
  | .evalOut =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur == some true)
        (.push .wBuf (fun _ => true) <|
         .pop .wires (fun r o => { r with cur := o }) <|
         .push .wiresBuf (fun r => r.cur.getD false) <|
         .goto fun _ => .evalOut)
        (.push .wBuf (fun _ => false) <|
         .peek .wires (fun r o => { r with cur := o }) <|
         .branch (fun r => r.cur.getD false == r.ans)
           (.goto fun _ => .clearWiresPair)
           (.goto fun _ => .reject))
  | .clearWiresPair =>
      .pop .wires (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.goto fun _ => .clearWiresPair)
        (.goto fun _ => .clearWiresBufPair)
  | .clearWiresBufPair =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.goto fun _ => .clearWiresBufPair)
        (.goto fun _ => .restoreWPair)
  | .restoreWPair =>
      .pop .wBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome)
        (.push .w (fun r => r.cur.getD false) <| .goto fun _ => .restoreWPair)
        (.goto fun _ => .pairLoop)
  | .accept =>
      .load (fun r => { r with ans := true }) <| .goto fun _ => .cleanZ
  | .reject =>
      .load (fun r => { r with ans := false }) <| .goto fun _ => .cleanZ
  | .cleanZ =>
      .pop .z (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanZ) (.goto fun _ => .cleanW)
  | .cleanW =>
      .pop .w (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanW) (.goto fun _ => .cleanWBuf)
  | .cleanWBuf =>
      .pop .wBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanWBuf) (.goto fun _ => .cleanN)
  | .cleanN =>
      .pop .n (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanN) (.goto fun _ => .cleanNBuf)
  | .cleanNBuf =>
      .pop .nBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanNBuf) (.goto fun _ => .cleanS)
  | .cleanS =>
      .pop .s (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanS) (.goto fun _ => .cleanWires)
  | .cleanWires =>
      .pop .wires (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanWires) (.goto fun _ => .cleanWiresBuf)
  | .cleanWiresBuf =>
      .pop .wiresBuf (fun r o => { r with cur := o }) <|
      .branch (fun r => r.cur.isSome) (.goto fun _ => .cleanWiresBuf) (.goto fun _ => .finish)
  | .finish =>
      .push .io (fun r => r.ans) <| .load (fun _ => {}) <| .halt

def M : FinTM2 where
  K := K
  k₀ := .io
  k₁ := .io
  Γ := fun _ => Bool
  Λ := Lab
  main := .unpackZ
  σ := Reg
  initialState := {}
  m := prog

/- ## Section 3: Stack Helpers & Execution Engine -/

def mkStk (io z w wBuf n nBuf s wires wiresBuf : List Bool) : K → List Bool
  | .io => io | .z => z | .w => w | .wBuf => wBuf
  | .n => n | .nBuf => nBuf | .s => s | .wires => wires | .wiresBuf => wiresBuf

def mkCfg (l : Option Lab) (r : Reg)
    (io z w wBuf n nBuf s wires wiresBuf : List Bool) : M.Cfg :=
  ⟨l, r, mkStk io z w wBuf n nBuf s wires wiresBuf⟩

def Runs (c₁ c₂ : M.Cfg) (t : ℕ) : Prop :=
  ∃ k ≤ t, (flip bind M.step)^[k] (some c₁) = some c₂

lemma runs_refl (c : M.Cfg) : Runs c c 0 := ⟨0, le_rfl, rfl⟩

lemma runs_one {c₁ c₂ : M.Cfg} (h : M.step c₁ = some c₂) : Runs c₁ c₂ 1 :=
  ⟨1, le_rfl, h⟩

lemma runs_trans {c₁ c₂ c₃ : M.Cfg} {t₁ t₂ : ℕ}
    (h₁ : Runs c₁ c₂ t₁) (h₂ : Runs c₂ c₃ t₂) : Runs c₁ c₃ (t₁ + t₂) := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩
  rcases h₂ with ⟨k₂, hk₂, he₂⟩
  refine ⟨k₁ + k₂, by omega, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, he₁, he₂]

lemma runs_mono {c₁ c₂ : M.Cfg} {t₁ t₂ : ℕ}
    (h : Runs c₁ c₂ t₁) (hle : t₁ ≤ t₂) : Runs c₁ c₂ t₂ := by
  rcases h with ⟨k, hk, he⟩
  exact ⟨k, le_trans hk hle, he⟩

lemma runs_step {c₁ c₂ c₃ : M.Cfg} {t : ℕ}
    (h1 : M.step c₁ = some c₂) (h2 : Runs c₂ c₃ t) : Runs c₁ c₃ (t + 1) :=
  runs_mono (runs_trans (runs_one h1) h2) (by omega)

lemma initList_eq (s : List Bool) :
    initList M s = mkCfg (some .unpackZ) {} s [] [] [] [] [] [] [] [] := by
  simp only [initList, M, mkCfg]
  congr 1
  funext k; cases k <;> rfl

lemma haltList_eq (s : List Bool) :
    haltList M s = mkCfg none {} s [] [] [] [] [] [] [] [] := by
  simp only [haltList, M, mkCfg]
  congr 1
  funext k; cases k <;> rfl

/- ## Section 4: Phase-by-Phase Simulation Lemmas -/

-- Cleanup phase: from .accept or .reject, empties all 8 auxiliary stacks and halts with [ans].
lemma run_cleanWiresBuf (r : Reg) (wb : List Bool) :
    Runs (mkCfg (some .cleanWiresBuf) r [] [] [] [] [] [] [] [] wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] []) (wb.length + 2) := by
  induction wb generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanWiresBuf) r [] [] [] [] [] [] [] [] []) =
          some (mkCfg (some .finish) { r with cur := none } [] [] [] [] [] [] [] [] []) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      have h2 : M.step (mkCfg (some .finish) { r with cur := none } [] [] [] [] [] [] [] [] []) =
          some (mkCfg none {} [r.ans] [] [] [] [] [] [] [] []) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_step h1 (runs_one h2)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanWiresBuf) r [] [] [] [] [] [] [] [] (x :: xs)) =
          some (mkCfg (some .cleanWiresBuf) { r with cur := some x } [] [] [] [] [] [] [] [] xs) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanWires (r : Reg) (ws wb : List Bool) :
    Runs (mkCfg (some .cleanWires) r [] [] [] [] [] [] [] ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] []) (ws.length + wb.length + 3) := by
  induction ws generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanWires) r [] [] [] [] [] [] [] [] wb) =
          some (mkCfg (some .cleanWiresBuf) { r with cur := none } [] [] [] [] [] [] [] [] wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanWiresBuf { r with cur := none } wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanWires) r [] [] [] [] [] [] [] (x :: xs) wb) =
          some (mkCfg (some .cleanWires) { r with cur := some x } [] [] [] [] [] [] [] xs wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanS (r : Reg) (ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanS) r [] [] [] [] [] [] ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] []) (ss.length + ws.length + wb.length + 4) := by
  induction ss generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanS) r [] [] [] [] [] [] [] ws wb) =
          some (mkCfg (some .cleanWires) { r with cur := none } [] [] [] [] [] [] [] ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanWires { r with cur := none } ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanS) r [] [] [] [] [] [] (x :: xs) ws wb) =
          some (mkCfg (some .cleanS) { r with cur := some x } [] [] [] [] [] [] xs ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanNBuf (r : Reg) (nb ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanNBuf) r [] [] [] [] [] nb ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] [])
      (nb.length + ss.length + ws.length + wb.length + 5) := by
  induction nb generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanNBuf) r [] [] [] [] [] [] ss ws wb) =
          some (mkCfg (some .cleanS) { r with cur := none } [] [] [] [] [] [] ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanS { r with cur := none } ss ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanNBuf) r [] [] [] [] [] (x :: xs) ss ws wb) =
          some (mkCfg (some .cleanNBuf) { r with cur := some x } [] [] [] [] [] xs ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanN (r : Reg) (ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanN) r [] [] [] [] ns nb ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] [])
      (ns.length + nb.length + ss.length + ws.length + wb.length + 6) := by
  induction ns generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanN) r [] [] [] [] [] nb ss ws wb) =
          some (mkCfg (some .cleanNBuf) { r with cur := none } [] [] [] [] [] nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanNBuf { r with cur := none } nb ss ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanN) r [] [] [] [] (x :: xs) nb ss ws wb) =
          some (mkCfg (some .cleanN) { r with cur := some x } [] [] [] [] xs nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanWBuf (r : Reg) (wbuf ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanWBuf) r [] [] [] wbuf ns nb ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] [])
      (wbuf.length + ns.length + nb.length + ss.length + ws.length + wb.length + 7) := by
  induction wbuf generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanWBuf) r [] [] [] [] ns nb ss ws wb) =
          some (mkCfg (some .cleanN) { r with cur := none } [] [] [] [] ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanN { r with cur := none } ns nb ss ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanWBuf) r [] [] [] (x :: xs) ns nb ss ws wb) =
          some (mkCfg (some .cleanWBuf) { r with cur := some x } [] [] [] xs ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanW (r : Reg) (wk wbuf ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanW) r [] [] wk wbuf ns nb ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] [])
      (wk.length + wbuf.length + ns.length + nb.length + ss.length + ws.length + wb.length + 8) := by
  induction wk generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanW) r [] [] [] wbuf ns nb ss ws wb) =
          some (mkCfg (some .cleanWBuf) { r with cur := none } [] [] [] wbuf ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanWBuf { r with cur := none } wbuf ns nb ss ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanW) r [] [] (x :: xs) wbuf ns nb ss ws wb) =
          some (mkCfg (some .cleanW) { r with cur := some x } [] [] xs wbuf ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_cleanZ (r : Reg) (zk wk wbuf ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .cleanZ) r [] zk wk wbuf ns nb ss ws wb)
      (mkCfg none {} [r.ans] [] [] [] [] [] [] [] [])
      (zk.length + wk.length + wbuf.length + ns.length + nb.length + ss.length + ws.length + wb.length + 9) := by
  induction zk generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .cleanZ) r [] [] wk wbuf ns nb ss ws wb) =
          some (mkCfg (some .cleanW) { r with cur := none } [] [] wk wbuf ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_cleanW { r with cur := none } wk wbuf ns nb ss ws wb)) (by simp; try omega)
  | cons x xs ih =>
      have h1 : M.step (mkCfg (some .cleanZ) r [] (x :: xs) wk wbuf ns nb ss ws wb) =
          some (mkCfg (some .cleanZ) { r with cur := some x } [] xs wk wbuf ns nb ss ws wb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (ih { r with cur := some x })) (by simp; try omega)

lemma run_accept (r : Reg) (zk wk wbuf ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .accept) r [] zk wk wbuf ns nb ss ws wb)
      (haltList M ([true] : List Bool))
      (zk.length + wk.length + wbuf.length + ns.length + nb.length + ss.length + ws.length + wb.length + 10) := by
  have h1 : M.step (mkCfg (some .accept) r [] zk wk wbuf ns nb ss ws wb) =
      some (mkCfg (some .cleanZ) { r with ans := true } [] zk wk wbuf ns nb ss ws wb) := by
    simp [M, TM2.step, TM2.stepAux, prog, mkCfg]; rfl
  rw [haltList_eq]
  exact runs_mono (runs_step h1 (run_cleanZ { r with ans := true } zk wk wbuf ns nb ss ws wb)) (by omega)

lemma run_reject (r : Reg) (zk wk wbuf ns nb ss ws wb : List Bool) :
    Runs (mkCfg (some .reject) r [] zk wk wbuf ns nb ss ws wb)
      (haltList M ([false] : List Bool))
      (zk.length + wk.length + wbuf.length + ns.length + nb.length + ss.length + ws.length + wb.length + 10) := by
  have h1 : M.step (mkCfg (some .reject) r [] zk wk wbuf ns nb ss ws wb) =
      some (mkCfg (some .cleanZ) { r with ans := false } [] zk wk wbuf ns nb ss ws wb) := by
    simp [M, TM2.step, TM2.stepAux, prog, mkCfg]; rfl
  rw [haltList_eq]
  exact runs_mono (runs_step h1 (run_cleanZ { r with ans := false } zk wk wbuf ns nb ss ws wb)) (by omega)

-- Phase 0: Unpack bitEncode (z, w) = delimit (bitEncode z) ++ bitEncode w
lemma bitEncode_listBool (l : List Bool) :
    bitEncode l = l.flatMap (fun b => [true, b, false]) := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
      show (delimit [b] ++ bitEncode xs) = _
      rw [ih]; rfl

lemma delimit_bitEncode_listBool (l rest : List Bool) :
    delimit (bitEncode l) ++ rest =
      l.flatMap (fun b => [true, true, true, b, true, false]) ++ false :: rest := by
  induction l with
  | nil => rfl
  | cons b xs ih =>
      have h : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
        rw [bitEncode_listBool]; simp [bitEncode_listBool]
      rw [h]
      simp only [delimit, List.cons_append, List.flatMap_cons, List.nil_append]
      rw [ih]

lemma run_unpackZ (z rest acc : List Bool) (r : Reg) :
    ∃ r', Runs (mkCfg (some .unpackZ) r (delimit (bitEncode z) ++ rest) [] [] acc [] [] [] [] [])
      (mkCfg (some .revZ) r' rest [] [] (z.reverse ++ acc) [] [] [] [] [])
      (z.length + 1) := by
  induction z generalizing acc r with
  | nil =>
      refine ⟨{ r with cur := some false }, runs_one (by
        rw [bitEncode_listBool]; simp [delimit, M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]
        congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have heq : delimit (bitEncode (b :: xs)) ++ rest =
          true :: true :: true :: b :: true :: false :: (delimit (bitEncode xs) ++ rest) := by
        rw [delimit_bitEncode_listBool, delimit_bitEncode_listBool]
        simp [List.flatMap_cons]
      rw [heq]
      have h1 : M.step (mkCfg (some .unpackZ) r
          (true :: true :: true :: b :: true :: false :: (delimit (bitEncode xs) ++ rest))
          [] [] acc [] [] [] [] []) =
          some (mkCfg (some .unpackZ) { r with cur := some b }
            (delimit (bitEncode xs) ++ rest) [] [] (b :: acc) [] [] [] [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih (b :: acc) { r with cur := some b }
      refine ⟨r', ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)

lemma run_revZ (io acc dst : List Bool) (r : Reg) :
    ∃ r', Runs (mkCfg (some .revZ) r io dst [] acc [] [] [] [] [])
      (mkCfg (some .unpackW) r' io (acc.reverse ++ dst) [] [] [] [] [] [] [])
      (acc.length + 1) := by
  induction acc generalizing dst r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .revZ) r io dst [] (b :: xs) [] [] [] [] []) =
          some (mkCfg (some .revZ) { r with cur := some b } io (b :: dst) [] xs [] [] [] [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih (b :: dst) { r with cur := some b }
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_unpackW (w z acc : List Bool) (r : Reg) :
    ∃ r', Runs (mkCfg (some .unpackW) r (bitEncode w) z [] acc [] [] [] [] [])
      (mkCfg (some .revW) r' [] z [] (w.reverse ++ acc) [] [] [] [] [])
      (w.length + 1) := by
  induction w generalizing acc r with
  | nil =>
      exact ⟨{ r with cur := none }, runs_one (by
        rw [bitEncode_listBool]; simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]
        congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have heq : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
        rw [bitEncode_listBool]; simp [bitEncode_listBool]
      rw [heq]
      have h1 : M.step (mkCfg (some .unpackW) r (true :: b :: false :: bitEncode xs) z [] acc [] [] [] [] []) =
          some (mkCfg (some .unpackW) { r with cur := some b } (bitEncode xs) z [] (b :: acc) [] [] [] [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih (b :: acc) { r with cur := some b }
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_revW (z acc dst : List Bool) (r : Reg) :
    ∃ r', Runs (mkCfg (some .revW) r [] z dst acc [] [] [] [] [])
      (mkCfg (some .parseN) r' [] z (acc.reverse ++ dst) [] [] [] [] [] [])
      (acc.length + 1) := by
  induction acc generalizing dst r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .revW) r [] z dst (b :: xs) [] [] [] [] []) =
          some (mkCfg (some .revW) { r with cur := some b } [] z (b :: dst) xs [] [] [] [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih (b :: dst) { r with cur := some b }
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_phase0 (z w : List Bool) :
    ∃ r', Runs (initList M (bitEncode (z, w)))
      (mkCfg (some .parseN) r' [] z w [] [] [] [] [] [])
      (2 * z.length + 2 * w.length + 4) := by
  rw [initList_eq]
  change ∃ r', Runs (mkCfg (some .unpackZ) {} (delimit (bitEncode z) ++ bitEncode w) [] [] [] [] [] [] [] []) _ _
  obtain ⟨r1, h1⟩ := run_unpackZ z (bitEncode w) [] {}
  simp only [List.append_nil] at h1
  obtain ⟨r2, h2⟩ := run_revZ (bitEncode w) z.reverse [] r1
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  obtain ⟨r3, h3⟩ := run_unpackW w z [] r2
  simp only [List.append_nil] at h3
  obtain ⟨r4, h4⟩ := run_revW z w.reverse [] r3
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  exact ⟨r4, runs_mono (runs_trans (runs_trans (runs_trans h1 h2) h3) h4) (by omega)⟩

-- Phase 1: parseN and parseS
lemma run_parseN (z w nAcc : List Bool) (r : Reg) :
    match parseUnary z with
    | some (n, z1) =>
        ∃ r', Runs (mkCfg (some .parseN) r [] z w [] nAcc [] [] nAcc [])
          (mkCfg (some .parseS) r' [] z1 w [] (List.replicate n true ++ nAcc) [] []
            (List.replicate n true ++ nAcc) []) (n + 1)
    | none =>
        Runs (mkCfg (some .parseN) r [] z w [] nAcc [] [] nAcc [])
          (haltList M ([false] : List Bool)) (3 * z.length + w.length + 2 * nAcc.length + 11) := by
  induction z generalizing nAcc r with
  | nil =>
      simp only [parseUnary]
      have h1 : M.step (mkCfg (some .parseN) r [] [] w [] nAcc [] [] nAcc []) =
          some (mkCfg (some .reject) { r with cur := none } [] [] w [] nAcc [] [] nAcc []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_reject _ [] w [] nAcc [] [] nAcc [])) (by simp; try omega)
  | cons b xs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          exact ⟨{ r with cur := some false }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
      | true =>
          have h1 : M.step (mkCfg (some .parseN) r [] (true :: xs) w [] nAcc [] [] nAcc []) =
              some (mkCfg (some .parseN) { r with cur := some true } [] xs w []
                (true :: nAcc) [] [] (true :: nAcc) []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          have hrec := ih (true :: nAcc) { r with cur := some true }
          cases hp : parseUnary xs with
          | none =>
              simp only [parseUnary, hp, Option.map_none]
              simp only [hp] at hrec
              exact runs_mono (runs_step h1 hrec) (by simp; try omega)
          | some p =>
              rcases p with ⟨n, z1⟩
              simp only [parseUnary, hp, Option.map_some]
              simp only [hp] at hrec
              obtain ⟨r', hr⟩ := hrec
              refine ⟨r', ?_⟩
              have hrep : List.replicate (n + 1) true ++ nAcc =
                  List.replicate n true ++ (true :: nAcc) := by
                rw [List.replicate_succ', List.append_assoc]; rfl
              rw [hrep]
              exact runs_mono (runs_step h1 hr) (by omega)

lemma run_parseS (z1 w nStk sAcc : List Bool) (r : Reg) :
    match parseUnary z1 with
    | some (s, z2) =>
        ∃ r', Runs (mkCfg (some .parseS) r [] z1 w [] nStk [] sAcc nStk [])
          (mkCfg (some .valGateLoop) r' [] z2 w [] nStk [] (List.replicate s true ++ sAcc) nStk [])
          (s + 1)
    | none =>
        Runs (mkCfg (some .parseS) r [] z1 w [] nStk [] sAcc nStk [])
          (haltList M ([false] : List Bool)) (2 * z1.length + w.length + 2 * nStk.length + sAcc.length + 11) := by
  induction z1 generalizing sAcc r with
  | nil =>
      simp only [parseUnary]
      have h1 : M.step (mkCfg (some .parseS) r [] [] w [] nStk [] sAcc nStk []) =
          some (mkCfg (some .reject) { r with cur := none } [] [] w [] nStk [] sAcc nStk []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_reject _ [] w [] nStk [] sAcc nStk [])) (by simp; try omega)
  | cons b xs ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          exact ⟨{ r with cur := some false }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
      | true =>
          have h1 : M.step (mkCfg (some .parseS) r [] (true :: xs) w [] nStk [] sAcc nStk []) =
              some (mkCfg (some .parseS) { r with cur := some true } [] xs w []
                nStk [] (true :: sAcc) nStk []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          have hrec := ih (true :: sAcc) { r with cur := some true }
          cases hp : parseUnary xs with
          | none =>
              simp only [parseUnary, hp, Option.map_none]
              simp only [hp] at hrec
              exact runs_mono (runs_step h1 hrec) (by simp; try omega)
          | some p =>
              rcases p with ⟨s, z2⟩
              simp only [parseUnary, hp, Option.map_some]
              simp only [hp] at hrec
              obtain ⟨r', hr⟩ := hrec
              refine ⟨r', ?_⟩
              have hrep : List.replicate (s + 1) true ++ sAcc =
                  List.replicate s true ++ (true :: sAcc) := by
                rw [List.replicate_succ', List.append_assoc]; rfl
              rw [hrep]
              exact runs_mono (runs_step h1 hr) (by omega)

-- Generic dump helpers
lemma run_valURestore (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .valURestore) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .valV) r' [] z w wBuf nStk [] sStk (wsb.reverse ++ ws) [])
      (wsb.length + 1) := by
  induction wsb generalizing ws r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .valURestore) r [] z w wBuf nStk [] sStk ws (b :: xs)) =
          some (mkCfg (some .valURestore) { r with cur := some b } [] z w wBuf nStk [] sStk (b :: ws) xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b } (b :: ws)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_valVRestore (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .valVRestore) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .valGateLoop) r' [] z w wBuf nStk [] sStk (true :: (wsb.reverse ++ ws)) [])
      (wsb.length + 1) := by
  induction wsb generalizing ws r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .valVRestore) r [] z w wBuf nStk [] sStk ws (b :: xs)) =
          some (mkCfg (some .valVRestore) { r with cur := some b } [] z w wBuf nStk [] sStk (b :: ws) xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b } (b :: ws)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

-- Phase 2 helpers: valU, valV, valOut, valGateLoop
lemma run_valU_loop (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    match parseUnary w with
    | some (u, wRest) =>
        if u < ws.length then
          ∃ r', Runs (mkCfg (some .valU) r [] z w wBuf nStk [] sStk ws wsb)
            (mkCfg (some .valV) r' [] z wRest ((encUnary u).reverse ++ wBuf) nStk [] sStk
              (wsb.reverse ++ ws) []) (2 * u + wsb.length + 2)
        else
          Runs (mkCfg (some .valU) r [] z w wBuf nStk [] sStk ws wsb)
            (haltList M ([false] : List Bool))
            (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12)
    | none =>
        Runs (mkCfg (some .valU) r [] z w wBuf nStk [] sStk ws wsb)
          (haltList M ([false] : List Bool))
          (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12) := by
  induction w generalizing wBuf ws wsb r with
  | nil =>
      simp only [parseUnary]
      have h1 : M.step (mkCfg (some .valU) r [] z [] wBuf nStk [] sStk ws wsb) =
          some (mkCfg (some .reject) { r with cur := none } [] z [] wBuf nStk [] sStk ws wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_reject _ z [] wBuf nStk [] sStk ws wsb)) (by simp; try omega)
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          cases ws with
          | nil =>
              simp only [List.length_nil, lt_self_iff_false, ↓reduceIte]
              have h1 : M.step (mkCfg (some .valU) r [] z (false :: rest) wBuf nStk [] sStk [] wsb) =
                  some (mkCfg (some .reject) { r with cur := none } [] z rest (false :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              exact runs_mono (runs_step h1 (run_reject _ z rest (false :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
          | cons wh wt =>
              simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
              have h1 : M.step (mkCfg (some .valU) r [] z (false :: rest) wBuf nStk [] sStk (wh :: wt) wsb) =
                  some (mkCfg (some .valURestore) { r with cur := some wh } [] z rest (false :: wBuf)
                    nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              obtain ⟨r', hr⟩ := run_valURestore { r with cur := some wh } z rest (false :: wBuf) nStk sStk (wh :: wt) wsb
              exact ⟨r', runs_mono (runs_step h1 hr) (by simp)⟩
      | true =>
          cases ws with
          | nil =>
              have h1 : M.step (mkCfg (some .valU) r [] z (true :: rest) wBuf nStk [] sStk [] wsb) =
                  some (mkCfg (some .reject) { r with cur := none } [] z rest (true :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrej : Runs (mkCfg (some .valU) r [] z (true :: rest) wBuf nStk [] sStk [] wsb)
                  (haltList M ([false] : List Bool))
                  (z.length + 2 * (true :: rest).length + wBuf.length + nStk.length + sStk.length + ([] : List Bool).length + wsb.length + 12) :=
                runs_mono (runs_step h1 (run_reject _ z rest (true :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
              cases hp : parseUnary rest with
              | none => simp only [parseUnary, hp, Option.map_none]; exact hrej
              | some p => simp only [parseUnary, hp, Option.map_some, List.length_nil, Nat.not_lt_zero, ↓reduceIte]; exact hrej
          | cons wh wt =>
              have h1 : M.step (mkCfg (some .valU) r [] z (true :: rest) wBuf nStk [] sStk (wh :: wt) wsb) =
                  some (mkCfg (some .valU) { r with cur := some wh } [] z rest (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrec := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb)
              cases hp : parseUnary rest with
              | none =>
                  simp only [parseUnary, hp, Option.map_none]
                  simp only [hp] at hrec
                  exact runs_mono (runs_step h1 hrec) (by simp; try omega)
              | some p =>
                  rcases p with ⟨u, wRest⟩
                  simp only [parseUnary, hp, Option.map_some]
                  simp only [hp] at hrec
                  by_cases hlt : u < wt.length
                  · have hlt' : u + 1 < (wh :: wt).length := by simp; omega
                    simp only [hlt] at hrec
                    simp only [hlt', ↓reduceIte]
                    obtain ⟨r', hr⟩ := hrec
                    refine ⟨r', ?_⟩
                    have hwb : (encUnary (u + 1)).reverse ++ wBuf = (encUnary u).reverse ++ (true :: wBuf) := by
                      simp [encUnary, List.replicate_succ, List.reverse_cons, List.append_assoc]
                    have hws : wsb.reverse ++ (wh :: wt) = (wh :: wsb).reverse ++ wt := by
                      simp [List.reverse_cons, List.append_assoc]
                    rw [hwb, hws]
                    exact runs_mono (runs_step h1 hr) (by simp; try omega)
                  · have hlt' : ¬ (u + 1 < (wh :: wt).length) := by simp; omega
                    simp only [hlt, ↓reduceIte] at hrec
                    simp only [hlt', ↓reduceIte]
                    exact runs_mono (runs_step h1 hrec) (by simp; try omega)

lemma run_valV_loop (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    match parseUnary w with
    | some (v, wRest) =>
        if v < ws.length then
          ∃ r', Runs (mkCfg (some .valV) r [] z w wBuf nStk [] sStk ws wsb)
            (mkCfg (some .valGateLoop) r' [] z wRest ((encUnary v).reverse ++ wBuf) nStk [] sStk
              (true :: (wsb.reverse ++ ws)) []) (2 * v + wsb.length + 2)
        else
          Runs (mkCfg (some .valV) r [] z w wBuf nStk [] sStk ws wsb)
            (haltList M ([false] : List Bool))
            (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12)
    | none =>
        Runs (mkCfg (some .valV) r [] z w wBuf nStk [] sStk ws wsb)
          (haltList M ([false] : List Bool))
          (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12) := by
  induction w generalizing wBuf ws wsb r with
  | nil =>
      simp only [parseUnary]
      have h1 : M.step (mkCfg (some .valV) r [] z [] wBuf nStk [] sStk ws wsb) =
          some (mkCfg (some .reject) { r with cur := none } [] z [] wBuf nStk [] sStk ws wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_reject _ z [] wBuf nStk [] sStk ws wsb)) (by simp; try omega)
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          cases ws with
          | nil =>
              simp only [List.length_nil, lt_self_iff_false, ↓reduceIte]
              have h1 : M.step (mkCfg (some .valV) r [] z (false :: rest) wBuf nStk [] sStk [] wsb) =
                  some (mkCfg (some .reject) { r with cur := none } [] z rest (false :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              exact runs_mono (runs_step h1 (run_reject _ z rest (false :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
          | cons wh wt =>
              simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
              have h1 : M.step (mkCfg (some .valV) r [] z (false :: rest) wBuf nStk [] sStk (wh :: wt) wsb) =
                  some (mkCfg (some .valVRestore) { r with cur := some wh } [] z rest (false :: wBuf)
                    nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              obtain ⟨r', hr⟩ := run_valVRestore { r with cur := some wh } z rest (false :: wBuf) nStk sStk (wh :: wt) wsb
              exact ⟨r', runs_mono (runs_step h1 hr) (by simp)⟩
      | true =>
          cases ws with
          | nil =>
              have h1 : M.step (mkCfg (some .valV) r [] z (true :: rest) wBuf nStk [] sStk [] wsb) =
                  some (mkCfg (some .reject) { r with cur := none } [] z rest (true :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrej : Runs (mkCfg (some .valV) r [] z (true :: rest) wBuf nStk [] sStk [] wsb)
                  (haltList M ([false] : List Bool))
                  (z.length + 2 * (true :: rest).length + wBuf.length + nStk.length + sStk.length + ([] : List Bool).length + wsb.length + 12) :=
                runs_mono (runs_step h1 (run_reject _ z rest (true :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
              cases hp : parseUnary rest with
              | none => simp only [parseUnary, hp, Option.map_none]; exact hrej
              | some p => simp only [parseUnary, hp, Option.map_some, List.length_nil, Nat.not_lt_zero, ↓reduceIte]; exact hrej
          | cons wh wt =>
              have h1 : M.step (mkCfg (some .valV) r [] z (true :: rest) wBuf nStk [] sStk (wh :: wt) wsb) =
                  some (mkCfg (some .valV) { r with cur := some wh } [] z rest (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrec := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb)
              cases hp : parseUnary rest with
              | none =>
                  simp only [parseUnary, hp, Option.map_none]
                  simp only [hp] at hrec
                  exact runs_mono (runs_step h1 hrec) (by simp; try omega)
              | some p =>
                  rcases p with ⟨v, wRest⟩
                  simp only [parseUnary, hp, Option.map_some]
                  simp only [hp] at hrec
                  by_cases hlt : v < wt.length
                  · have hlt' : v + 1 < (wh :: wt).length := by simp; omega
                    simp only [hlt] at hrec
                    simp only [hlt', ↓reduceIte]
                    obtain ⟨r', hr⟩ := hrec
                    refine ⟨r', ?_⟩
                    have hwb : (encUnary (v + 1)).reverse ++ wBuf = (encUnary v).reverse ++ (true :: wBuf) := by
                      simp [encUnary, List.replicate_succ, List.reverse_cons, List.append_assoc]
                    have hws : wsb.reverse ++ (wh :: wt) = (wh :: wsb).reverse ++ wt := by
                      simp [List.reverse_cons, List.append_assoc]
                    rw [hwb, hws]
                    exact runs_mono (runs_step h1 hr) (by simp; try omega)
                  · have hlt' : ¬ (v + 1 < (wh :: wt).length) := by simp; omega
                    simp only [hlt, ↓reduceIte] at hrec
                    simp only [hlt', ↓reduceIte]
                    exact runs_mono (runs_step h1 hrec) (by simp; try omega)

lemma run_restoreWVal (r : Reg) (z w wBuf nStk sStk : List Bool) :
    ∃ r', Runs (mkCfg (some .restoreWVal) r [] z w wBuf nStk [] sStk [] [])
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (wBuf.length + 1) := by
  induction wBuf generalizing w r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .restoreWVal) r [] z w (b :: xs) nStk [] sStk [] []) =
          some (mkCfg (some .restoreWVal) { r with cur := some b } [] z (b :: w) xs nStk [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b } (b :: w)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_clearWiresBufVal (r : Reg) (z w wBuf nStk sStk wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .clearWiresBufVal) r [] z w wBuf nStk [] sStk [] wsb)
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (wsb.length + wBuf.length + 2) := by
  induction wsb generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .clearWiresBufVal) r [] z w wBuf nStk [] sStk [] []) =
          some (mkCfg (some .restoreWVal) { r with cur := none } [] z w wBuf nStk [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := run_restoreWVal { r with cur := none } z w wBuf nStk sStk
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .clearWiresBufVal) r [] z w wBuf nStk [] sStk [] (b :: xs)) =
          some (mkCfg (some .clearWiresBufVal) { r with cur := some b } [] z w wBuf nStk [] sStk [] xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b }
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_clearWiresVal (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .clearWiresVal) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (ws.length + wsb.length + wBuf.length + 3) := by
  induction ws generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .clearWiresVal) r [] z w wBuf nStk [] sStk [] wsb) =
          some (mkCfg (some .clearWiresBufVal) { r with cur := none } [] z w wBuf nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := run_clearWiresBufVal { r with cur := none } z w wBuf nStk sStk wsb
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .clearWiresVal) r [] z w wBuf nStk [] sStk (b :: xs) wsb) =
          some (mkCfg (some .clearWiresVal) { r with cur := some b } [] z w wBuf nStk [] sStk xs wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b }
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_valOut_loop (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    match parseUnary w with
    | some (out, []) =>
        if out < ws.length then
          ∃ r', Runs (mkCfg (some .valOut) r [] z w wBuf nStk [] sStk ws wsb)
            (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
            (2 * w.length + wBuf.length + ws.length + wsb.length + 4)
        else
          Runs (mkCfg (some .valOut) r [] z w wBuf nStk [] sStk ws wsb)
            (haltList M ([false] : List Bool))
            (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12)
    | _ =>
        Runs (mkCfg (some .valOut) r [] z w wBuf nStk [] sStk ws wsb)
          (haltList M ([false] : List Bool))
          (z.length + 2 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 12) := by
  induction w generalizing wBuf ws wsb r with
  | nil =>
      simp only [parseUnary]
      have h1 : M.step (mkCfg (some .valOut) r [] z [] wBuf nStk [] sStk ws wsb) =
          some (mkCfg (some .reject) { r with cur := none } [] z [] wBuf nStk [] sStk ws wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      exact runs_mono (runs_step h1 (run_reject _ z [] wBuf nStk [] sStk ws wsb)) (by simp; try omega)
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          cases rest with
          | nil =>
              cases ws with
              | nil =>
                  simp only [List.length_nil, lt_self_iff_false, ↓reduceIte]
                  have h1 : M.step (mkCfg (some .valOut) r [] z [false] wBuf nStk [] sStk [] wsb) =
                      some (mkCfg (some .reject) { r with cur := none } [] z [] (false :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  exact runs_mono (runs_step h1 (run_reject _ z [] (false :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
              | cons wh wt =>
                  simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
                  have h1 : M.step (mkCfg (some .valOut) r [] z [false] wBuf nStk [] sStk (wh :: wt) wsb) =
                      some (mkCfg (some .clearWiresVal) { r with cur := none } [] z [] (false :: wBuf)
                        nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  obtain ⟨r', hr⟩ := run_clearWiresVal { r with cur := none } z [] (false :: wBuf) nStk sStk (wh :: wt) wsb
                  refine ⟨r', ?_⟩
                  simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)
          | cons rh rt =>
              cases ws with
              | nil =>
                  have h1 : M.step (mkCfg (some .valOut) r [] z (false :: rh :: rt) wBuf nStk [] sStk [] wsb) =
                      some (mkCfg (some .reject) { r with cur := none } [] z (rh :: rt) (false :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  exact runs_mono (runs_step h1 (run_reject _ z (rh :: rt) (false :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
              | cons wh wt =>
                  have h1 : M.step (mkCfg (some .valOut) r [] z (false :: rh :: rt) wBuf nStk [] sStk (wh :: wt) wsb) =
                      some (mkCfg (some .reject) { r with cur := some rh } [] z (rh :: rt) (false :: wBuf) nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  exact runs_mono (runs_step h1 (run_reject _ z (rh :: rt) (false :: wBuf) nStk [] sStk (wh :: wt) wsb)) (by simp; try omega)
      | true =>
          cases ws with
          | nil =>
              have h1 : M.step (mkCfg (some .valOut) r [] z (true :: rest) wBuf nStk [] sStk [] wsb) =
                  some (mkCfg (some .reject) { r with cur := none } [] z rest (true :: wBuf) nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrej : Runs (mkCfg (some .valOut) r [] z (true :: rest) wBuf nStk [] sStk [] wsb)
                  (haltList M ([false] : List Bool))
                  (z.length + 2 * (true :: rest).length + wBuf.length + nStk.length + sStk.length + ([] : List Bool).length + wsb.length + 12) :=
                runs_mono (runs_step h1 (run_reject _ z rest (true :: wBuf) nStk [] sStk [] wsb)) (by simp; try omega)
              cases hp : parseUnary rest with
              | none => simp only [parseUnary, hp, Option.map_none]; exact hrej
              | some p =>
                  rcases p with ⟨out, tail⟩
                  cases tail with
                  | nil => simp only [parseUnary, hp, Option.map_some, List.length_nil, Nat.not_lt_zero, ↓reduceIte]; exact hrej
                  | cons _ _ => simp only [parseUnary, hp, Option.map_some]; exact hrej
          | cons wh wt =>
              have h1 : M.step (mkCfg (some .valOut) r [] z (true :: rest) wBuf nStk [] sStk (wh :: wt) wsb) =
                  some (mkCfg (some .valOut) { r with cur := some wh } [] z rest (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrec := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb)
              cases hp : parseUnary rest with
              | none =>
                  simp only [parseUnary, hp, Option.map_none]
                  simp only [hp] at hrec
                  exact runs_mono (runs_step h1 hrec) (by simp; try omega)
              | some p =>
                  rcases p with ⟨out, tail⟩
                  cases tail with
                  | cons _ _ =>
                      simp only [parseUnary, hp, Option.map_some]
                      simp only [hp] at hrec
                      exact runs_mono (runs_step h1 hrec) (by simp; try omega)
                  | nil =>
                      simp only [parseUnary, hp, Option.map_some]
                      simp only [hp] at hrec
                      by_cases hlt : out < wt.length
                      · have hlt' : out + 1 < (wh :: wt).length := by simp; omega
                        simp only [hlt, ↓reduceIte] at hrec
                        simp only [hlt', ↓reduceIte]
                        obtain ⟨r', hr⟩ := hrec
                        refine ⟨r', ?_⟩
                        simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)
                      · have hlt' : ¬ (out + 1 < (wh :: wt).length) := by simp; omega
                        simp only [hlt, ↓reduceIte] at hrec
                        simp only [hlt', ↓reduceIte]
                        exact runs_mono (runs_step h1 hrec) (by simp; try omega)

lemma run_valGateLoop (z nStk : List Bool) :
    ∀ (sStk w wBuf ws : List Bool) (r : Reg),
      match parseGates ws.length sStk.length w with
      | some (gs, rest) =>
          match parseUnary rest with
          | some (out, []) =>
              if out < ws.length + gs.length then
                ∃ r' sRem, sRem.length ≤ sStk.length ∧
                  Runs (mkCfg (some .valGateLoop) r [] z w wBuf nStk [] sStk ws [])
                    (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sRem [] [])
                    (4 * w.length + wBuf.length + ws.length + 10)
              else
                Runs (mkCfg (some .valGateLoop) r [] z w wBuf nStk [] sStk ws [])
                  (haltList M ([false] : List Bool))
                  (z.length + 4 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + 20)
          | _ =>
              Runs (mkCfg (some .valGateLoop) r [] z w wBuf nStk [] sStk ws [])
                (haltList M ([false] : List Bool))
                (z.length + 4 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + 20)
      | none =>
          Runs (mkCfg (some .valGateLoop) r [] z w wBuf nStk [] sStk ws [])
            (haltList M ([false] : List Bool))
            (z.length + 4 * w.length + wBuf.length + nStk.length + sStk.length + ws.length + 20) := by
  intro sStk w
  induction hw_len : w.length using Nat.strong_induction_on generalizing sStk w with
  | _ len ih =>
      intro wBuf ws r
      subst hw_len
      cases w with
      | nil =>
          simp only [parseGates]
          have h1 : M.step (mkCfg (some .valGateLoop) r [] z [] wBuf nStk [] sStk ws []) =
              some (mkCfg (some .reject) { r with cur := none } [] z [] wBuf nStk [] sStk ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          exact runs_mono (runs_step h1 (run_reject _ z [] wBuf nStk [] sStk ws [])) (by simp; try omega)
      | cons hd tl =>
          cases hd with
          | false =>
              simp only [parseGates, List.length_nil, Nat.add_zero]
              have h1 : M.step (mkCfg (some .valGateLoop) r [] z (false :: tl) wBuf nStk [] sStk ws []) =
                  some (mkCfg (some .valOut) { r with cur := some false } [] z tl (false :: wBuf) nStk [] sStk ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hout := run_valOut_loop { r with cur := some false } z tl (false :: wBuf) nStk sStk ws []
              cases hp : parseUnary tl with
              | none =>
                  simp only [hp] at hout
                  exact runs_mono (runs_step h1 hout) (by simp; try omega)
              | some p =>
                  rcases p with ⟨out, tail⟩
                  cases tail with
                  | cons _ _ =>
                      simp only [hp] at hout
                      exact runs_mono (runs_step h1 hout) (by simp; try omega)
                  | nil =>
                      simp only [hp] at hout
                      by_cases hlt : out < ws.length
                      · simp only [hlt, ↓reduceIte] at hout
                        simp only [hlt, ↓reduceIte]
                        obtain ⟨r', hr⟩ := hout
                        refine ⟨r', sStk, le_rfl, ?_⟩
                        simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)
                      · simp only [hlt, ↓reduceIte] at hout
                        simp only [hlt, ↓reduceIte]
                        exact runs_mono (runs_step h1 hout) (by simp; try omega)
          | true =>
              cases sStk with
              | nil =>
                  simp only [List.length_nil, parseGates]
                  have h1 : M.step (mkCfg (some .valGateLoop) r [] z (true :: tl) wBuf nStk [] [] ws []) =
                      some (mkCfg (some .reject) { r with cur := none } [] z tl (true :: wBuf) nStk [] [] ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  exact runs_mono (runs_step h1 (run_reject _ z tl (true :: wBuf) nStk [] [] ws [])) (by simp; try omega)
              | cons sh st =>
                  have hstep_g : M.step (mkCfg (some .valGateLoop) r [] z (true :: tl) wBuf nStk [] (sh :: st) ws []) =
                      some (mkCfg (some .valTT) { r with cur := some sh } [] z tl (true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  -- Match 4 truth-table bits from tl
                  match tl with
                  | [] =>
                      simp only [List.length_cons, parseGates]
                      have h2 : M.step (mkCfg (some .valTT) { r with cur := some sh } [] z [] (true :: wBuf) nStk [] st ws []) =
                          some (mkCfg (some .reject) { r with cur := none } [] z [] (true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                      exact runs_mono (runs_step hstep_g (runs_step h2 (run_reject _ z [] (true :: wBuf) nStk [] st ws []))) (by simp; try omega)
                  | [b0] =>
                      simp only [List.length_cons, parseGates]
                      have h2 : M.step (mkCfg (some .valTT) { r with cur := some sh } [] z [b0] (true :: wBuf) nStk [] st ws []) =
                          some (mkCfg (some .reject) { r with cur := none } [] z [] (b0 :: true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                      exact runs_mono (runs_step hstep_g (runs_step h2 (run_reject _ z [] (b0 :: true :: wBuf) nStk [] st ws []))) (by simp; try omega)
                  | [b0, b1] =>
                      simp only [List.length_cons, parseGates]
                      have h2 : M.step (mkCfg (some .valTT) { r with cur := some sh } [] z [b0, b1] (true :: wBuf) nStk [] st ws []) =
                          some (mkCfg (some .reject) { r with cur := none } [] z [] (b1 :: b0 :: true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                      exact runs_mono (runs_step hstep_g (runs_step h2 (run_reject _ z [] (b1 :: b0 :: true :: wBuf) nStk [] st ws []))) (by simp; try omega)
                  | [b0, b1, b2] =>
                      simp only [List.length_cons, parseGates]
                      have h2 : M.step (mkCfg (some .valTT) { r with cur := some sh } [] z [b0, b1, b2] (true :: wBuf) nStk [] st ws []) =
                          some (mkCfg (some .reject) { r with cur := none } [] z [] (b2 :: b1 :: b0 :: true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                      exact runs_mono (runs_step hstep_g (runs_step h2 (run_reject _ z [] (b2 :: b1 :: b0 :: true :: wBuf) nStk [] st ws []))) (by simp; try omega)
                  | b0 :: b1 :: b2 :: b3 :: r0 =>
                      have h2 : M.step (mkCfg (some .valTT) { r with cur := some sh } [] z (b0 :: b1 :: b2 :: b3 :: r0) (true :: wBuf) nStk [] st ws []) =
                          some (mkCfg (some .valU) { r with cur := some b3 } [] z r0 (b3 :: b2 :: b1 :: b0 :: true :: wBuf) nStk [] st ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                      set wb1 := b3 :: b2 :: b1 :: b0 :: true :: wBuf
                      have hu_run := run_valU_loop { r with cur := some b3 } z r0 wb1 nStk st ws []
                      simp only [List.length_cons, parseGates]
                      cases hu : parseUnary r0 with
                      | none =>
                          simp only [hu] at hu_run ⊢
                          exact runs_mono (runs_step hstep_g (runs_step h2 hu_run)) (by simp [wb1]; omega)
                      | some pu =>
                          rcases pu with ⟨u, r1⟩
                          simp only [hu] at hu_run ⊢
                          by_cases hult : u < ws.length
                          · simp only [hult, ↓reduceIte] at hu_run ⊢
                            obtain ⟨rU, hrU⟩ := hu_run
                            simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hrU
                            set wb2 := (encUnary u).reverse ++ wb1
                            have hr0_eq := parseUnary_eq_some_iff.mp hu
                            have hv_run := run_valV_loop rU z r1 wb2 nStk st ws []
                            cases hv : parseUnary r1 with
                            | none =>
                                simp only [hv] at hv_run ⊢
                                have hlen_r0 : r0.length = u + 1 + r1.length := by
                                  rw [hr0_eq]; simp [encUnary]; omega
                                exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU hv_run)))
                                  (by simp [wb2, wb1, encUnary]; omega)
                            | some pv =>
                                rcases pv with ⟨v, r2⟩
                                simp only [hv] at hv_run ⊢
                                by_cases hvlt : v < ws.length
                                · simp only [hvlt, ↓reduceIte] at hv_run ⊢
                                  obtain ⟨rV, hrV⟩ := hv_run
                                  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hrV
                                  set wb3 := (encUnary v).reverse ++ wb2
                                  have hr1_eq := parseUnary_eq_some_iff.mp hv
                                  have hlen_r0 : r0.length = u + 1 + (v + 1 + r2.length) := by
                                    rw [hr0_eq, hr1_eq]; simp [encUnary]; omega
                                  have hr2_lt : r2.length < (true :: b0 :: b1 :: b2 :: b3 :: r0).length := by simp; omega
                                  have hrec := ih r2.length hr2_lt st r2 rfl wb3 (true :: ws) rV
                                  simp only [List.length_cons] at hrec
                                  have hwb3_rev : wb3.reverse ++ r2 =
                                      wBuf.reverse ++ (true :: b0 :: b1 :: b2 :: b3 :: r0) := by
                                    rw [hr0_eq, hr1_eq]
                                    simp [wb3, wb2, wb1, List.append_assoc]
                                  cases hg : parseGates (ws.length + 1) st.length r2 with
                                  | none =>
                                      simp only [hg, Option.map_none] at hrec ⊢
                                      exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU (runs_trans hrV hrec))))
                                        (by simp [wb3, wb2, wb1, encUnary]; omega)
                                  | some pg =>
                                      rcases pg with ⟨gs', rest'⟩
                                      simp only [hg, Option.map_some, List.length_cons] at hrec ⊢
                                      cases ho : parseUnary rest' with
                                      | none =>
                                          simp only [ho] at hrec ⊢
                                          exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU (runs_trans hrV hrec))))
                                            (by simp [wb3, wb2, wb1, encUnary]; omega)
                                      | some po =>
                                          rcases po with ⟨out, tail⟩
                                          cases tail with
                                          | cons _ _ =>
                                              simp only [ho] at hrec ⊢
                                              exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU (runs_trans hrV hrec))))
                                                (by simp [wb3, wb2, wb1, encUnary]; omega)
                                          | nil =>
                                              simp only [ho] at hrec ⊢
                                              by_cases hout : out < ws.length + 1 + gs'.length
                                              · have hout' : out < ws.length + (gs'.length + 1) := by omega
                                                simp only [hout, ↓reduceIte] at hrec
                                                simp only [hout', ↓reduceIte]
                                                obtain ⟨r', sRem, hsRem, hr'⟩ := hrec
                                                rw [hwb3_rev] at hr'
                                                refine ⟨r', sRem, by omega, runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU (runs_trans hrV hr')))) ?_⟩
                                                simp [wb3, wb2, wb1, encUnary]
                                                omega
                                              · have hout' : ¬ (out < ws.length + (gs'.length + 1)) := by omega
                                                simp only [hout, ↓reduceIte] at hrec
                                                simp only [hout', ↓reduceIte]
                                                exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU (runs_trans hrV hrec))))
                                                  (by simp [wb3, wb2, wb1, encUnary]; omega)
                                · simp only [hvlt, ↓reduceIte] at hv_run ⊢
                                  have hlen_r0 : r0.length = u + 1 + r1.length := by
                                    rw [hr0_eq]; simp [encUnary]; omega
                                  exact runs_mono (runs_step hstep_g (runs_step h2 (runs_trans hrU hv_run)))
                                    (by simp [wb2, wb1, encUnary]; omega)
                          · simp only [hult, ↓reduceIte] at hu_run ⊢
                            exact runs_mono (runs_step hstep_g (runs_step h2 hu_run)) (by simp [wb1]; omega)

-- Phase 3 helpers: evaluating a valid circuit on wires
lemma run_evalRestoreU (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .evalRestoreU) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .evalReadV) r' [] z w wBuf nStk [] sStk (wsb.reverse ++ ws) [])
      (wsb.length + 1) ∧ r'.b0 = r.b0 ∧ r'.b1 = r.b1 ∧ r'.b2 = r.b2 ∧ r'.b3 = r.b3 ∧ r'.val = r.val ∧ r'.ans = r.ans := by
  induction wsb generalizing ws r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .evalRestoreU) r [] z w wBuf nStk [] sStk ws (b :: xs)) =
          some (mkCfg (some .evalRestoreU) { r with cur := some b } [] z w wBuf nStk [] sStk (b :: ws) xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, h0, h1', h2, h3, hv, ha⟩ := ih { r with cur := some b } (b :: ws)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega),
        h0, h1', h2, h3, hv, ha⟩

lemma run_evalReadU (u : ℕ) (r : Reg) (z wRest wBuf nStk sStk ws wsb : List Bool)
    (hu : u < ws.length) :
    ∃ r', Runs (mkCfg (some .evalReadU) r [] z (encUnary u ++ wRest) wBuf nStk [] sStk ws wsb)
      (mkCfg (some .evalReadV) r' [] z wRest ((encUnary u).reverse ++ wBuf) nStk [] sStk (wsb.reverse ++ ws) [])
      (2 * u + wsb.length + 2) ∧
      r'.b0 = r.b0 ∧ r'.b1 = r.b1 ∧ r'.b2 = r.b2 ∧ r'.b3 = r.b3 ∧
      r'.val = ws[u]?.getD false ∧ r'.ans = r.ans := by
  induction u generalizing ws wsb wBuf r with
  | zero =>
      cases ws with
      | nil => simp at hu
      | cons wh wt =>
          have h1 : M.step (mkCfg (some .evalReadU) r [] z (false :: wRest) wBuf nStk [] sStk (wh :: wt) wsb) =
              some (mkCfg (some .evalRestoreU) { r with cur := some false, val := wh } [] z wRest (false :: wBuf) nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          obtain ⟨r', hr, h0, h1', h2, h3, hv, ha⟩ := run_evalRestoreU { r with cur := some false, val := wh } z wRest (false :: wBuf) nStk sStk (wh :: wt) wsb
          exact ⟨r', runs_mono (runs_step h1 hr) (by simp), h0, h1', h2, h3, by simpa using hv, ha⟩
  | succ u ih =>
      cases ws with
      | nil => simp at hu
      | cons wh wt =>
          have h1 : M.step (mkCfg (some .evalReadU) r [] z (true :: (encUnary u ++ wRest)) wBuf nStk [] sStk (wh :: wt) wsb) =
              some (mkCfg (some .evalReadU) { r with cur := some wh } [] z (encUnary u ++ wRest) (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          obtain ⟨r', hr, h0, h1', h2, h3, hv, ha⟩ := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb) (by simp at hu; omega)
          have hwb : (encUnary (u + 1)).reverse ++ wBuf = (encUnary u).reverse ++ (true :: wBuf) := by
            simp [encUnary, List.replicate_succ, List.reverse_cons, List.append_assoc]
          have hws : wsb.reverse ++ (wh :: wt) = (wh :: wsb).reverse ++ wt := by
            simp [List.reverse_cons, List.append_assoc]
          refine ⟨r', ?_, h0, h1', h2, h3, by simpa using hv, ha⟩
          rw [hwb, hws]
          exact runs_mono (runs_step h1 hr) (by simp; try omega)

lemma run_evalAppend2 (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .evalAppend2) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .evalGateLoop) r' [] z w wBuf nStk [] sStk (wsb.reverse ++ ws) [])
      (wsb.length + 1) ∧ r'.ans = r.ans := by
  induction wsb generalizing ws r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl), rfl⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .evalAppend2) r [] z w wBuf nStk [] sStk ws (b :: xs)) =
          some (mkCfg (some .evalAppend2) { r with cur := some b } [] z w wBuf nStk [] sStk (b :: ws) xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := ih { r with cur := some b } (b :: ws)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega), ha⟩

lemma run_evalAppend1 (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .evalAppend1) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .evalGateLoop) r' [] z w wBuf nStk [] sStk ((wsb.reverse ++ ws) ++ [r.val]) [])
      (2 * ws.length + wsb.length + 2) ∧ r'.ans = r.ans := by
  induction ws generalizing wsb r with
  | nil =>
      have h1 : M.step (mkCfg (some .evalAppend1) r [] z w wBuf nStk [] sStk [] wsb) =
          some (mkCfg (some .evalAppend2) { r with cur := none } [] z w wBuf nStk [] sStk [r.val] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := run_evalAppend2 { r with cur := none } z w wBuf nStk sStk [r.val] wsb
      exact ⟨r', by simpa using runs_mono (runs_step h1 hr) (by simp; try omega), ha⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .evalAppend1) r [] z w wBuf nStk [] sStk (b :: xs) wsb) =
          some (mkCfg (some .evalAppend1) { r with cur := some b } [] z w wBuf nStk [] sStk xs (b :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := ih { r with cur := some b } (b :: wsb)
      refine ⟨r', ?_, ha⟩
      simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)

lemma run_evalReadV (v : ℕ) (r : Reg) (z wRest wBuf nStk sStk ws wsb : List Bool)
    (hv : v < ws.length) :
    ∃ r', Runs (mkCfg (some .evalReadV) r [] z (encUnary v ++ wRest) wBuf nStk [] sStk ws wsb)
      (mkCfg (some .evalGateLoop) r' [] z wRest ((encUnary v).reverse ++ wBuf) nStk [] sStk
        ((wsb.reverse ++ ws) ++ [lut4 r.b0 r.b1 r.b2 r.b3 r.val (ws[v]?.getD false)]) [])
      (2 * ws.length + wsb.length + 3) ∧ r'.ans = r.ans := by
  induction v generalizing ws wsb wBuf r with
  | zero =>
      cases ws with
      | nil => simp at hv
      | cons wh wt =>
          have h1 : M.step (mkCfg (some .evalReadV) r [] z (false :: wRest) wBuf nStk [] sStk (wh :: wt) wsb) =
              some (mkCfg (some .evalAppend1)
                { r with cur := some false, val := lut4 r.b0 r.b1 r.b2 r.b3 r.val wh }
                [] z wRest (false :: wBuf) nStk [] sStk (wh :: wt) wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          obtain ⟨r', hr, ha⟩ := run_evalAppend1
            { r with cur := some false, val := lut4 r.b0 r.b1 r.b2 r.b3 r.val wh }
            z wRest (false :: wBuf) nStk sStk (wh :: wt) wsb
          exact ⟨r', runs_mono (runs_step h1 hr) (by simp), ha⟩
  | succ v ih =>
      cases ws with
      | nil => simp at hv
      | cons wh wt =>
          have h1 : M.step (mkCfg (some .evalReadV) r [] z (true :: (encUnary v ++ wRest)) wBuf nStk [] sStk (wh :: wt) wsb) =
              some (mkCfg (some .evalReadV) { r with cur := some wh } [] z (encUnary v ++ wRest) (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          obtain ⟨r', hr, ha⟩ := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb) (by simp at hv; omega)
          have hwb : (encUnary (v + 1)).reverse ++ wBuf = (encUnary v).reverse ++ (true :: wBuf) := by
            simp [encUnary, List.replicate_succ, List.reverse_cons, List.append_assoc]
          have hws : wsb.reverse ++ (wh :: wt) = (wh :: wsb).reverse ++ wt := by
            simp [List.reverse_cons, List.append_assoc]
          refine ⟨r', ?_, ha⟩
          rw [hwb, hws]
          exact runs_mono (runs_step h1 hr) (by simp [encUnary, List.replicate_succ]; omega)

lemma run_restoreWPair (r : Reg) (z w wBuf nStk sStk : List Bool) :
    ∃ r', Runs (mkCfg (some .restoreWPair) r [] z w wBuf nStk [] sStk [] [])
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (wBuf.length + 1) := by
  induction wBuf generalizing w r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .restoreWPair) r [] z w (b :: xs) nStk [] sStk [] []) =
          some (mkCfg (some .restoreWPair) { r with cur := some b } [] z (b :: w) xs nStk [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b } (b :: w)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_clearWiresBufPair (r : Reg) (z w wBuf nStk sStk wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .clearWiresBufPair) r [] z w wBuf nStk [] sStk [] wsb)
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (wsb.length + wBuf.length + 2) := by
  induction wsb generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .clearWiresBufPair) r [] z w wBuf nStk [] sStk [] []) =
          some (mkCfg (some .restoreWPair) { r with cur := none } [] z w wBuf nStk [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := run_restoreWPair { r with cur := none } z w wBuf nStk sStk
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .clearWiresBufPair) r [] z w wBuf nStk [] sStk [] (b :: xs)) =
          some (mkCfg (some .clearWiresBufPair) { r with cur := some b } [] z w wBuf nStk [] sStk [] xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b }
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_clearWiresPair (r : Reg) (z w wBuf nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .clearWiresPair) r [] z w wBuf nStk [] sStk ws wsb)
      (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ w) [] nStk [] sStk [] [])
      (ws.length + wsb.length + wBuf.length + 3) := by
  induction ws generalizing r with
  | nil =>
      have h1 : M.step (mkCfg (some .clearWiresPair) r [] z w wBuf nStk [] sStk [] wsb) =
          some (mkCfg (some .clearWiresBufPair) { r with cur := none } [] z w wBuf nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := run_clearWiresBufPair { r with cur := none } z w wBuf nStk sStk wsb
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .clearWiresPair) r [] z w wBuf nStk [] sStk (b :: xs) wsb) =
          some (mkCfg (some .clearWiresPair) { r with cur := some b } [] z w wBuf nStk [] sStk xs wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr⟩ := ih { r with cur := some b }
      exact ⟨r', runs_mono (runs_step h1 hr) (by simp; try omega)⟩

lemma run_evalOut (out : ℕ) (r : Reg) (z wBuf nStk sStk ws wsb : List Bool)
    (hout : out < ws.length) :
    if ws[out]?.getD false == r.ans then
      ∃ r', Runs (mkCfg (some .evalOut) r [] z (encUnary out) wBuf nStk [] sStk ws wsb)
        (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ encUnary out) [] nStk [] sStk [] [])
        (2 * out + ws.length + wsb.length + wBuf.length + 5)
    else
      Runs (mkCfg (some .evalOut) r [] z (encUnary out) wBuf nStk [] sStk ws wsb)
        (haltList M ([false] : List Bool))
        (z.length + 2 * out + wBuf.length + nStk.length + sStk.length + ws.length + wsb.length + 14) := by
  induction out generalizing ws wsb wBuf r with
  | zero =>
      cases ws with
      | nil => simp at hout
      | cons wh wt =>
          simp only [List.getElem?_cons_zero, Option.getD_some]
          by_cases heq : (wh == r.ans) = true
          · simp only [heq, ↓reduceIte]
            have h1 : M.step (mkCfg (some .evalOut) r [] z [false] wBuf nStk [] sStk (wh :: wt) wsb) =
                some (mkCfg (some .clearWiresPair) { r with cur := some wh } [] z [] (false :: wBuf) nStk [] sStk (wh :: wt) wsb) := by
              simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk, heq]; congr 1; congr 1; funext k; cases k <;> rfl
            obtain ⟨r', hr⟩ := run_clearWiresPair { r with cur := some wh } z [] (false :: wBuf) nStk sStk (wh :: wt) wsb
            refine ⟨r', ?_⟩
            simpa [encUnary, List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)
          · have hne : (wh == r.ans) = false := Bool.eq_false_iff.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have h1 : M.step (mkCfg (some .evalOut) r [] z [false] wBuf nStk [] sStk (wh :: wt) wsb) =
                some (mkCfg (some .reject) { r with cur := some wh } [] z [] (false :: wBuf) nStk [] sStk (wh :: wt) wsb) := by
              simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk, hne]; congr 1; congr 1; funext k; cases k <;> rfl
            exact runs_mono (runs_step h1 (run_reject _ z [] (false :: wBuf) nStk [] sStk (wh :: wt) wsb)) (by simp [encUnary]; omega)
  | succ out ih =>
      cases ws with
      | nil => simp at hout
      | cons wh wt =>
          have h1 : M.step (mkCfg (some .evalOut) r [] z (true :: encUnary out) wBuf nStk [] sStk (wh :: wt) wsb) =
              some (mkCfg (some .evalOut) { r with cur := some wh } [] z (encUnary out) (true :: wBuf) nStk [] sStk wt (wh :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          have hrec := ih { r with cur := some wh } (true :: wBuf) wt (wh :: wsb) (by simp at hout; omega)
          simp only [List.getElem?_cons_succ]
          by_cases heq : (wt[out]?.getD false == r.ans) = true
          · simp only [heq, ↓reduceIte] at hrec ⊢
            obtain ⟨r', hr⟩ := hrec
            refine ⟨r', ?_⟩
            simpa [encUnary, List.replicate_succ, List.reverse_cons, List.append_assoc] using
              runs_mono (runs_step h1 hr) (by simp; try omega)
          · simp only [heq, ↓reduceIte] at hrec ⊢
            exact runs_mono (runs_step h1 hrec) (by simp [encUnary, List.replicate_succ]; omega)

lemma run_evalGates (z nStk sStk : List Bool) (out : ℕ) :
    ∀ (gs : List Gate) (wBuf ws : List Bool) (r : Reg),
      (∀ i (hi : i < gs.length), gs[i].2.1 < ws.length + i ∧ gs[i].2.2 < ws.length + i) →
      out < ws.length + gs.length →
      let wRem := gs.flatMap (fun g => true :: encGate g) ++ false :: encUnary out
      if (evalWires gs ws)[out]?.getD false == r.ans then
        ∃ r', Runs (mkCfg (some .evalGateLoop) r [] z wRem wBuf nStk [] sStk ws [])
          (mkCfg (some .pairLoop) r' [] z (wBuf.reverse ++ wRem) [] nStk [] sStk [] [])
          (gs.length * (4 * (ws.length + gs.length) + 10) + 2 * out + (ws.length + gs.length) + (wBuf.length + wRem.length) + 10)
      else
        Runs (mkCfg (some .evalGateLoop) r [] z wRem wBuf nStk [] sStk ws [])
          (haltList M ([false] : List Bool))
          (z.length + gs.length * (4 * (ws.length + gs.length) + 10) + 2 * out + (wBuf.length + wRem.length) + nStk.length + sStk.length + (ws.length + gs.length) + 20) := by
  intro gs
  induction gs with
  | nil =>
      intro wBuf ws r _ hout
      simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.add_zero, evalWires, List.foldl_nil] at hout ⊢
      have h1 : M.step (mkCfg (some .evalGateLoop) r [] z (false :: encUnary out) wBuf nStk [] sStk ws []) =
          some (mkCfg (some .evalOut) { r with cur := some false } [] z (encUnary out) (false :: wBuf) nStk [] sStk ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      have ho := run_evalOut out { r with cur := some false } z (false :: wBuf) nStk sStk ws [] hout
      by_cases heq : (ws[out]?.getD false == r.ans) = true
      · simp only [heq, ↓reduceIte] at ho ⊢
        obtain ⟨r', hr⟩ := ho
        refine ⟨r', ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega)
      · simp only [heq, ↓reduceIte] at ho ⊢
        exact runs_mono (runs_step h1 ho) (by simp; try omega)
  | cons g gs ih =>
      intro wBuf ws r hval hout
      have h0 : g.2.1 < ws.length ∧ g.2.2 < ws.length := hval 0 (by simp)
      set wRest := gs.flatMap (fun g => true :: encGate g) ++ false :: encUnary out
      have hw_eq : (g :: gs).flatMap (fun g => true :: encGate g) ++ false :: encUnary out =
          true :: g.1 false false :: g.1 false true :: g.1 true false :: g.1 true true ::
            (encUnary g.2.1 ++ (encUnary g.2.2 ++ wRest)) := by
        simp [encGate, wRest, List.append_assoc]
      set wb1 := g.1 true true :: g.1 true false :: g.1 false true :: g.1 false false :: true :: wBuf
      set r1 : Reg := { r with cur := some true, b0 := g.1 false false, b1 := g.1 false true, b2 := g.1 true false, b3 := g.1 true true }
      have hstep1 : M.step (mkCfg (some .evalGateLoop) r [] z
          (true :: g.1 false false :: g.1 false true :: g.1 true false :: g.1 true true ::
            (encUnary g.2.1 ++ (encUnary g.2.2 ++ wRest))) wBuf nStk [] sStk ws []) =
          some (mkCfg (some .evalReadU) r1 [] z (encUnary g.2.1 ++ (encUnary g.2.2 ++ wRest)) wb1 nStk [] sStk ws []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨rU, hrU, hb0, hb1, hb2, hb3, hvu, haU⟩ :=
        run_evalReadU g.2.1 r1 z (encUnary g.2.2 ++ wRest) wb1 nStk sStk ws [] h0.1
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hrU
      set wb2 := (encUnary g.2.1).reverse ++ wb1
      obtain ⟨rV, hrV, haV⟩ := run_evalReadV g.2.2 rU z wRest wb2 nStk sStk ws [] h0.2
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hrV
      have hbit : lut4 rU.b0 rU.b1 rU.b2 rU.b3 rU.val (ws[g.2.2]?.getD false) =
          g.1 (ws[g.2.1]?.getD false) (ws[g.2.2]?.getD false) := by
        rw [hb0, hb1, hb2, hb3, hvu]
        exact congrFun (congrFun (lut4_eq g.1) _) _
      rw [hbit] at hrV
      set ws' := ws ++ [g.1 (ws[g.2.1]?.getD false) (ws[g.2.2]?.getD false)]
      set wb3 := (encUnary g.2.2).reverse ++ wb2
      have hws'_len : ws'.length = ws.length + 1 := by simp [ws']
      have hval' : ∀ i (hi : i < gs.length), gs[i].2.1 < ws'.length + i ∧ gs[i].2.2 < ws'.length + i := by
        intro i hi
        have := hval (i + 1) (by simp; try omega)
        rw [hws'_len]; simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
      have hout' : out < ws'.length + gs.length := by rw [hws'_len]; simp at hout; omega
      have hrec := ih wb3 ws' rV hval' hout'
      have hwb3_rev : wb3.reverse ++ wRest =
          wBuf.reverse ++ ((g :: gs).flatMap (fun g => true :: encGate g) ++ false :: encUnary out) := by
        rw [hw_eq]; simp [wb3, wb2, wb1, List.append_assoc]
      have hwb3_len : wb3.length + wRest.length =
          wBuf.length + ((g :: gs).flatMap (fun g => true :: encGate g) ++ false :: encUnary out).length := by
        rw [hw_eq]; simp [wb3, wb2, wb1]; omega
      have heval_eq : evalWires (g :: gs) ws = evalWires gs ws' := rfl
      have hstep_comb : Runs (mkCfg (some .evalGateLoop) r [] z
          ((g :: gs).flatMap (fun g => true :: encGate g) ++ false :: encUnary out) wBuf nStk [] sStk ws [])
          (mkCfg (some .evalGateLoop) rV [] z wRest wb3 nStk [] sStk ws' [])
          (1 + (2 * g.2.1 + 2) + (2 * ws.length + 3)) := by
        rw [hw_eq]
        exact runs_mono (runs_step hstep1 (runs_trans hrU hrV)) (by omega)
      have hstep_le : 1 + (2 * g.2.1 + 2) + (2 * ws.length + 3) ≤
          4 * (ws.length + (gs.length + 1)) + 10 := by
        have := h0.1; omega
      have hmul_le : gs.length * (4 * (ws'.length + gs.length) + 10) + (4 * (ws.length + (gs.length + 1)) + 10) =
          (gs.length + 1) * (4 * (ws.length + (gs.length + 1)) + 10) := by
        rw [hws'_len]; ring
      dsimp only
      rw [heval_eq]
      have hr1_ans : r1.ans = r.ans := rfl
      rw [haV, haU, hr1_ans] at hrec
      by_cases heq : ((evalWires gs ws')[out]?.getD false == r.ans) = true
      · simp only [heq, ↓reduceIte] at hrec ⊢
        obtain ⟨r', hr'⟩ := hrec
        rw [hwb3_rev] at hr'
        refine ⟨r', runs_mono (runs_trans hstep_comb hr') ?_⟩
        simp only [List.length_cons]
        have : ws'.length + gs.length = ws.length + (gs.length + 1) := by omega
        omega
      · simp only [heq, ↓reduceIte] at hrec ⊢
        refine runs_mono (runs_trans hstep_comb hrec) ?_
        simp only [List.length_cons]
        have : ws'.length + gs.length = ws.length + (gs.length + 1) := by omega
        omega

-- Phase 3 outer loop: readX, restoreN, revX, pairLoop
lemma run_revX (r : Reg) (z w nStk sStk ws wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .revX) r [] z w [] nStk [] sStk ws wsb)
      (mkCfg (some .evalGateLoop) r' [] z w [] nStk [] sStk (wsb.reverse ++ ws) [])
      (wsb.length + 1) ∧ r'.ans = r.ans := by
  induction wsb generalizing ws r with
  | nil => exact ⟨{ r with cur := none }, runs_one (by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl), rfl⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .revX) r [] z w [] nStk [] sStk ws (b :: xs)) =
          some (mkCfg (some .revX) { r with cur := some b } [] z w [] nStk [] sStk (b :: ws) xs) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := ih { r with cur := some b } (b :: ws)
      exact ⟨r', by simpa [List.reverse_cons, List.append_assoc] using runs_mono (runs_step h1 hr) (by simp; try omega), ha⟩

lemma run_restoreN (r : Reg) (z w nStk nBuf sStk wsb : List Bool) :
    ∃ r', Runs (mkCfg (some .restoreN) r [] z w [] nStk nBuf sStk [] wsb)
      (mkCfg (some .evalGateLoop) r' [] z w [] (List.replicate nBuf.length true ++ nStk) [] sStk wsb.reverse [])
      (nBuf.length + wsb.length + 2) ∧ r'.ans = r.ans := by
  induction nBuf generalizing nStk r with
  | nil =>
      have h1 : M.step (mkCfg (some .restoreN) r [] z w [] nStk [] sStk [] wsb) =
          some (mkCfg (some .revX) { r with cur := none } [] z w [] nStk [] sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := run_revX { r with cur := none } z w nStk sStk [] wsb
      exact ⟨r', by simpa using runs_mono (runs_step h1 hr) (by simp; try omega), ha⟩
  | cons b xs ih =>
      have h1 : M.step (mkCfg (some .restoreN) r [] z w [] nStk (b :: xs) sStk [] wsb) =
          some (mkCfg (some .restoreN) { r with cur := some b } [] z w [] (true :: nStk) xs sStk [] wsb) := by
        simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
      obtain ⟨r', hr, ha⟩ := ih { r with cur := some b } (true :: nStk)
      refine ⟨r', ?_, ha⟩
      have hrep : List.replicate (xs.length + 1) true ++ nStk =
          List.replicate xs.length true ++ (true :: nStk) := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [List.length_cons, hrep]
      exact runs_mono (runs_step h1 hr) (by omega)

lemma run_readX (k : ℕ) (r : Reg) (z w nBuf sStk wsb : List Bool) :
    if k + 1 ≤ z.length then
      ∃ r', Runs (mkCfg (some .readX) r [] z w [] (List.replicate k true) nBuf sStk [] wsb)
        (mkCfg (some .evalGateLoop) r' [] (z.drop (k + 1)) w []
          (List.replicate (k + nBuf.length) true) [] sStk (wsb.reverse ++ z.take k) [])
        (3 * k + nBuf.length + wsb.length + 3) ∧ r'.ans = (z.drop k).headD false
    else
      Runs (mkCfg (some .readX) r [] z w [] (List.replicate k true) nBuf sStk [] wsb)
        (haltList M ([false] : List Bool))
        (2 * z.length + w.length + k + nBuf.length + sStk.length + wsb.length + 12) := by
  induction k generalizing z nBuf wsb r with
  | zero =>
      cases z with
      | nil =>
          simp only [Nat.zero_add, List.length_nil, Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte]
          have h1 : M.step (mkCfg (some .readX) r [] [] w [] [] nBuf sStk [] wsb) =
              some (mkCfg (some .reject) { r with cur := none } [] [] w [] [] nBuf sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          exact runs_mono (runs_step h1 (run_reject _ [] w [] [] nBuf sStk [] wsb)) (by simp; try omega)
      | cons b zRest =>
          simp only [Nat.zero_add, List.length_cons, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte,
            List.drop_succ_cons, List.drop_zero, List.take_zero, List.append_nil, List.headD_cons]
          have h1 : M.step (mkCfg (some .readX) r [] (b :: zRest) w [] [] nBuf sStk [] wsb) =
              some (mkCfg (some .restoreN) { r with cur := some b, ans := b } [] zRest w [] [] nBuf sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          obtain ⟨r', hr, ha⟩ := run_restoreN { r with cur := some b, ans := b } zRest w [] nBuf sStk wsb
          exact ⟨r', by simpa using runs_mono (runs_step h1 hr) (by omega), ha⟩
  | succ k ih =>
      cases z with
      | nil =>
          simp only [List.length_nil, show ¬ (k + 1 + 1 ≤ 0) by omega, ↓reduceIte]
          have h1 : M.step (mkCfg (some .readX) r [] [] w [] (true :: List.replicate k true) nBuf sStk [] wsb) =
              some (mkCfg (some .reject) { r with cur := none } [] [] w [] (List.replicate k true) (true :: nBuf) sStk [] wsb) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          exact runs_mono (runs_step h1 (run_reject _ [] w [] (List.replicate k true) (true :: nBuf) sStk [] wsb))
            (by simp; try omega)
      | cons b zRest =>
          have h1 : M.step (mkCfg (some .readX) r [] (b :: zRest) w [] (true :: List.replicate k true) nBuf sStk [] wsb) =
              some (mkCfg (some .readX) { r with cur := some b } [] zRest w [] (List.replicate k true) (true :: nBuf) sStk [] (b :: wsb)) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          have hrec := ih { r with cur := some b } zRest (true :: nBuf) (b :: wsb)
          by_cases hlen : k + 1 ≤ zRest.length
          · have hlen' : k + 1 + 1 ≤ (b :: zRest).length := by simp; omega
            simp only [hlen, ↓reduceIte] at hrec
            simp only [hlen', ↓reduceIte]
            obtain ⟨r', hr, ha⟩ := hrec
            refine ⟨r', ?_, by simpa using ha⟩
            have hadd : k + 1 + nBuf.length = k + (true :: nBuf).length := by simp; omega
            have hws : wsb.reverse ++ (b :: zRest).take (k + 1) = (b :: wsb).reverse ++ zRest.take k := by
              simp [List.reverse_cons, List.append_assoc]
            rw [hadd, hws]
            exact runs_mono (runs_step h1 hr) (by simp only [List.length_cons] at *; omega)
          · have hlen' : ¬ (k + 1 + 1 ≤ (b :: zRest).length) := by simp; omega
            simp only [hlen, ↓reduceIte] at hrec
            simp only [hlen', ↓reduceIte]
            exact runs_mono (runs_step h1 hrec) (by simp only [List.length_cons] at *; omega)

lemma run_pairLoop (n : ℕ) (c : Cir) (sStk : List Bool)
    (hval : cirValid n c) :
    ∀ (z : List Bool) (r : Reg),
      let w := encCircuit c
      let B := (c.1.length + 1) * (4 * (n + c.1.length) + 12) + 4 * w.length + 4 * n + sStk.length + 30
      Runs (mkCfg (some .pairLoop) r [] z w [] (List.replicate n true) [] sStk [] [])
        (haltList M ([checkPairs n c z] : List Bool))
        ((z.length + 1) * B + z.length + 20) := by
  intro z
  induction hz_len : z.length using Nat.strong_induction_on generalizing z with
  | _ len ih =>
      intro r
      subst hz_len
      let w := encCircuit c
      let B := (c.1.length + 1) * (4 * (n + c.1.length) + 12) + 4 * w.length + 4 * n + sStk.length + 30
      have hout_le : c.2 ≤ w.length := by
        simp [w, encCircuit, encUnary]; omega
      cases z with
      | nil =>
          simp only [checkPairs]
          have h1 : M.step (mkCfg (some .pairLoop) r [] [] w [] (List.replicate n true) [] sStk [] []) =
              some (mkCfg (some .reject) { r with cur := none } [] [] w [] (List.replicate n true) [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
          exact runs_mono (runs_step h1 (run_reject _ [] w [] (List.replicate n true) [] sStk [] []))
            (by dsimp only [w]; simp; omega)
      | cons hd tl =>
          cases hd with
          | false =>
              cases tl with
              | nil =>
                  simp only [checkPairs]
                  have h1 : M.step (mkCfg (some .pairLoop) r [] [false] w [] (List.replicate n true) [] sStk [] []) =
                      some (mkCfg (some .accept) { r with cur := none } [] [] w [] (List.replicate n true) [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  exact runs_mono (runs_step h1 (run_accept _ [] w [] (List.replicate n true) [] sStk [] []))
                    (by dsimp only [w]; simp; omega)
              | cons th tt =>
                  simp only [checkPairs]
                  have h1 : M.step (mkCfg (some .pairLoop) r [] (false :: th :: tt) w [] (List.replicate n true) [] sStk [] []) =
                      some (mkCfg (some .reject) { r with cur := some th } [] (th :: tt) w [] (List.replicate n true) [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
                  have h1B : B ≤ ((false :: th :: tt).length + 1) * B := Nat.le_mul_of_pos_left B (by simp)
                  refine runs_mono (runs_step h1 (run_reject _ (th :: tt) w [] (List.replicate n true) [] sStk [] [])) ?_
                  simp only [List.length_cons, List.length_nil, List.length_replicate] at h1B ⊢
                  dsimp only [B, w] at h1B ⊢
                  omega
          | true =>
              rw [checkPairs]
              have hstep1 : M.step (mkCfg (some .pairLoop) r [] (true :: tl) w [] (List.replicate n true) [] sStk [] []) =
                  some (mkCfg (some .readX) { r with cur := some true } [] tl w [] (List.replicate n true) [] sStk [] []) := by simp [M, TM2.step, TM2.stepAux, prog, mkCfg, Function.update, mkStk]; congr 1; congr 1; funext k; cases k <;> rfl
              have hrx := run_readX n { r with cur := some true } tl w [] sStk []
              by_cases hlen : n + 1 ≤ tl.length
              · simp only [hlen, ↓reduceIte] at hrx ⊢
                obtain ⟨r1, hr1, ha1⟩ := hrx
                simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] at hr1
                set x := tl.take n
                set b := (tl.drop n).headD false
                have hx_len : x.length = n := by simp [x]; omega
                have hval_x : ∀ i (hi : i < c.1.length), c.1[i].2.1 < x.length + i ∧ c.1[i].2.2 < x.length + i := by
                  rw [hx_len]; exact hval.2
                have hout_x : c.2 < x.length + c.1.length := by rw [hx_len]; exact hval.1
                have hw_eq : w = c.1.flatMap (fun g => true :: encGate g) ++ false :: encUnary c.2 := by
                  simp [w, encCircuit, List.append_assoc]
                have hev := run_evalGates (tl.drop (n + 1)) (List.replicate n true) sStk c.2 c.1 [] x r1 hval_x hout_x
                dsimp only at hev
                rw [ha1] at hev
                rw [← hw_eq] at hev
                by_cases hrun : (cirRun c x == b) = true
                · have hrun' : ((evalWires c.1 x)[c.2]?.getD false == b) = true := hrun
                  simp only [hrun, ↓reduceIte]
                  simp only [hrun', ↓reduceIte, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hev
                  obtain ⟨r2, hr2⟩ := hev
                  have hlt : (tl.drop (n + 1)).length < (true :: tl).length := by simp
                  have hrec := ih _ hlt (tl.drop (n + 1)) rfl r2
                  have hcomb := runs_step hstep1 (runs_trans hr1 (runs_trans hr2 hrec))
                  refine runs_mono hcomb ?_
                  have hdrop_len : (tl.drop (n + 1)).length + 1 ≤ (true :: tl).length := by simp
                  have hmul_step : ((tl.drop (n + 1)).length + 1) * B + B ≤ ((true :: tl).length + 1) * B := by
                    calc ((tl.drop (n + 1)).length + 1) * B + B
                        = ((tl.drop (n + 1)).length + 2) * B := by ring
                      _ ≤ ((true :: tl).length + 1) * B := Nat.mul_le_mul_right B (by omega)
                  have hone_iter : (3 * n + 3) + (c.1.length * (4 * (x.length + c.1.length) + 10) + 2 * c.2 + (x.length + c.1.length) + w.length + 10) + 1 ≤ B := by
                    have hmul_c : c.1.length * (4 * (x.length + c.1.length) + 10) ≤ c.1.length * (4 * (n + c.1.length) + 12) :=
                      Nat.mul_le_mul_left _ (by omega)
                    have hB_exp : B = c.1.length * (4 * (n + c.1.length) + 12) + (4 * (n + c.1.length) + 12) + 4 * w.length + 4 * n + sStk.length + 30 := by
                      dsimp only [B]; ring
                    omega
                  dsimp only [B, w] at hmul_step hone_iter ⊢
                  omega
                · have hrun' : ¬ (((evalWires c.1 x)[c.2]?.getD false == b) = true) := hrun
                  simp only [hrun, ↓reduceIte]
                  simp only [hrun', ↓reduceIte, List.length_nil, Nat.zero_add] at hev
                  have hcomb := runs_step hstep1 (runs_trans hr1 hev)
                  refine runs_mono hcomb ?_
                  have hmul_c : c.1.length * (4 * (x.length + c.1.length) + 10) ≤ c.1.length * (4 * (n + c.1.length) + 12) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have hB_exp : B = c.1.length * (4 * (n + c.1.length) + 12) + (4 * (n + c.1.length) + 12) + 4 * w.length + 4 * n + sStk.length + 30 := by
                    dsimp only [B]; ring
                  have h1B : B ≤ ((true :: tl).length + 1) * B := Nat.le_mul_of_pos_left B (by simp)
                  simp only [List.length_drop, List.length_replicate, List.length_cons] at hcomb h1B ⊢
                  dsimp only [B, w] at h1B hB_exp hout_le ⊢
                  omega
              · simp only [hlen, ↓reduceIte] at hrx ⊢
                have hcomb := runs_step hstep1 hrx
                refine runs_mono hcomb ?_
                have h2B : 2 * B ≤ ((true :: tl).length + 1) * B := Nat.mul_le_mul_right B (by simp)
                have htl_le : tl.length ≤ n := by omega
                simp only [List.length_nil, Nat.add_zero, List.length_cons] at hcomb h2B ⊢
                dsimp only [B, w] at h2B ⊢
                omega

/- ## Section 5: Master Polynomial-Time Bound & `IsPolyTime verify` -/

noncomputable def timePoly : Polynomial ℕ :=
  Polynomial.C 20 * Polynomial.X ^ 3 + Polynomial.C 40 * Polynomial.X ^ 2 +
    Polynomial.C 60 * Polynomial.X + Polynomial.C 100

lemma bitEncode_pair_length (z w : List Bool) :
    (bitEncode (z, w)).length = 6 * z.length + 3 * w.length + 1 := by
  have h1 : bitEncode (z, w) = delimit (bitEncode z) ++ bitEncode w := rfl
  rw [h1, List.length_append, length_delimit]
  have hl : ∀ l : List Bool, (bitEncode l).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b xs ih =>
        rw [bitEncode_listBool] at ih ⊢
        simp [List.flatMap_cons] at ih ⊢
        omega
  rw [hl z, hl w]
  omega

lemma run_full (z w : List Bool) :
    Runs (initList M (bitEncode (z, w)))
      (haltList M ([verify (z, w)] : List Bool))
      (timePoly.eval (bitEncode (z, w)).length) := by
  set N := (bitEncode (z, w)).length
  have hN : N = 6 * z.length + 3 * w.length + 1 := bitEncode_pair_length z w
  have hzN : z.length ≤ N := by omega
  have hwN : w.length ≤ N := by omega
  have hT : timePoly.eval N = 20 * N ^ 3 + 40 * N ^ 2 + 60 * N + 100 := by
    simp [timePoly]
  rw [hT]
  obtain ⟨r0, hph0⟩ := run_phase0 z w
  have hpn := run_parseN z w [] r0
  unfold verify
  cases hp1 : parseUnary z with
  | none =>
      simp only [hp1] at hpn ⊢
      exact runs_mono (runs_trans hph0 hpn) (by simp only [List.length_nil]; nlinarith)
  | some p1 =>
      rcases p1 with ⟨n, z1⟩
      simp only [hp1, List.append_nil] at hpn ⊢
      obtain ⟨r1, hr1⟩ := hpn
      have hz_eq := parseUnary_eq_some_iff.mp hp1
      have hn_le : n + 1 + z1.length = z.length := by rw [hz_eq]; simp [encUnary]; omega
      have hps := run_parseS z1 w (List.replicate n true) [] r1
      cases hp2 : parseUnary z1 with
      | none =>
          simp only [hp2] at hps ⊢
          exact runs_mono (runs_trans (runs_trans hph0 hr1) hps) (by simp only [List.length_replicate, List.length_nil]; nlinarith)
      | some p2 =>
          rcases p2 with ⟨s, z2⟩
          simp only [hp2, List.append_nil] at hps ⊢
          obtain ⟨r2, hr2⟩ := hps
          have hz1_eq := parseUnary_eq_some_iff.mp hp2
          have hs_le : s + 1 + z2.length = z1.length := by rw [hz1_eq]; simp [encUnary]; omega
          have hvg := run_valGateLoop z2 (List.replicate n true) (List.replicate s true) w [] (List.replicate n true) r2
          simp only [List.length_replicate, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hvg
          unfold parseCircuit
          cases hpg : parseGates n s w with
          | none =>
              simp only [hpg] at hvg ⊢
              exact runs_mono (runs_trans (runs_trans (runs_trans hph0 hr1) hr2) hvg) (by nlinarith)
          | some pg =>
              rcases pg with ⟨gs, rest⟩
              simp only [hpg] at hvg ⊢
              cases hpo : parseUnary rest with
              | none =>
                  simp only [hpo] at hvg ⊢
                  exact runs_mono (runs_trans (runs_trans (runs_trans hph0 hr1) hr2) hvg) (by nlinarith)
              | some po =>
                  rcases po with ⟨out, tail⟩
                  cases tail with
                  | cons _ _ =>
                      simp only [hpo] at hvg ⊢
                      exact runs_mono (runs_trans (runs_trans (runs_trans hph0 hr1) hr2) hvg) (by nlinarith)
                  | nil =>
                      simp only [hpo] at hvg ⊢
                      by_cases hout : out < n + gs.length
                      · simp only [hout, ↓reduceIte] at hvg ⊢
                        obtain ⟨r3, sRem, hsRem_le, hr3⟩ := hvg
                        have hpc : parseCircuit n s w = some (gs, out) := by
                          simp [parseCircuit, hpg, hpo, hout]
                        obtain ⟨hc_val, hc_len, hw_enc⟩ := parseCircuit_sound hpc
                        have hpl := run_pairLoop n (gs, out) sRem hc_val z2 r3
                        rw [← hw_enc] at hpl
                        refine runs_mono (runs_trans (runs_trans (runs_trans (runs_trans hph0 hr1) hr2) hr3) hpl) ?_
                        have hgs_le : gs.length ≤ s := hc_len
                        have hB_le : ((gs.length + 1) * (4 * (n + gs.length) + 12) + 4 * w.length + 4 * n + sRem.length + 30) ≤
                            10 * N ^ 2 + 20 * N + 50 := by
                          nlinarith
                        nlinarith
                      · simp only [hout, ↓reduceIte] at hvg ⊢
                        exact runs_mono (runs_trans (runs_trans (runs_trans hph0 hr1) hr2) hvg) (by nlinarith)

theorem isPolyTime_verify : IsPolyTime verify := by
  refine ⟨{ tm := M
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := timePoly
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨z, w⟩
  exact Classical.choice (by
    obtain ⟨k, hk, he⟩ := run_full z w
    refine ⟨⟨⟨k, ?_⟩, hk⟩⟩
    have h1 : List.map (Equiv.refl Bool : M.Γ M.k₀ ≃ Bool).invFun (bitEncode (z, w)) =
        (bitEncode (z, w) : List (M.Γ M.k₀)) := List.map_id _
    have h2 : List.map (Equiv.refl Bool : M.Γ M.k₁ ≃ Bool).invFun (bitEncode (verify (z, w))) =
        ([verify (z, w)] : List (M.Γ M.k₁)) := List.map_id _
    exact (congrArg (fun l : List (M.Γ M.k₀) => (flip bind M.step)^[k] (some (initList M l))) h1).trans
      (he.trans (congrArg (fun l : List (M.Γ M.k₁) => some (haltList M l)) h2.symm)))

theorem consistLang_mem_NP :
    let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
    let valid := fun (n : ℕ) (c : Circuit) =>
      c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
        let g := c.1[i]
        g.2.1 < n + i ∧ g.2.2 < n + i
    let run := fun (c : Circuit) (x : List Bool) =>
      let wires := c.1.foldl (fun (w : List Bool) g =>
        w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
      wires[c.2]?.getD false
    let enc := fun (n s : ℕ) (pairs : List (List Bool × Bool)) =>
      List.replicate n true ++ [false] ++ List.replicate s true ++ [false] ++
        pairs.flatMap (fun p => true :: (p.1 ++ [p.2])) ++ [false]
    let P : List Bool → Prop := fun z =>
      ∃ n s : ℕ, ∃ pairs : List (List Bool × Bool),
        (∀ p ∈ pairs, p.1.length = n) ∧ z = enc n s pairs ∧
        ∃ c : Circuit, valid n c ∧ c.1.length ≤ s ∧ ∀ p ∈ pairs, run c p.1 = p.2
    (fun z => @decide (P z) (Classical.propDecidable _)) ∈ NP := by
  refine ⟨witPoly, verify, isPolyTime_verify, fun z => ?_⟩
  simp only [decide_eq_true_eq]
  simpa [encConsist, encUnary, cirValid, cirRun, evalWires, List.append_assoc] using verify_spec z

end R3H2R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H2_R1.H1 :=
  R3H2R1H1.consistLang_mem_NP
