import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H1`

Constructs the `(2 * (n + 1)^4 + 1)`-dimensional truth-table cube using five disjoint control
blocks of size `m = (n - r) / 5` among the `n - r` high address bits.
-/

namespace CubeEdits

open Finset

private lemma getLastD_eq_getLast?_getD {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getLast?.getD d := by
  cases l with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys _ => simp [List.getLastD, List.getLast?]

/- ### Part 1: Big-endian bit encodings -/

private def fromBits (l : List Bool) : ℕ :=
  l.foldl (fun j b => 2 * j + cond b 1 0) 0

private def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => toBits n (j / 2) ++ [decide (j % 2 = 1)]

private lemma length_toBits (n j : ℕ) : (toBits n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [toBits, ih]

private lemma fromBits_foldl_shift (l : List Bool) (init : ℕ) :
    l.foldl (fun j b => 2 * j + cond b 1 0) init = init * 2 ^ l.length + fromBits l := by
  induction l generalizing init with
  | nil => simp [fromBits]
  | cons b l ih =>
    simp only [fromBits, List.foldl_cons, List.length_cons]
    rw [ih (2 * init + cond b 1 0), ih (2 * 0 + cond b 1 0)]
    rw [pow_succ']
    ring

private lemma fromBits_append (l₁ l₂ : List Bool) :
    fromBits (l₁ ++ l₂) = fromBits l₁ * 2 ^ l₂.length + fromBits l₂ := by
  simp only [fromBits, List.foldl_append]
  exact fromBits_foldl_shift l₂ (fromBits l₁)

private lemma fromBits_cons (b : Bool) (l : List Bool) :
    fromBits (b :: l) = cond b 1 0 * 2 ^ l.length + fromBits l := by
  change fromBits ([b] ++ l) = _
  rw [fromBits_append]
  have hb : fromBits [b] = cond b 1 0 := by cases b <;> rfl
  rw [hb]

private lemma fromBits_lt (l : List Bool) : fromBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    rw [fromBits_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma fromBits_toBits (n j : ℕ) (hj : j < 2 ^ n) : fromBits (toBits n j) = j := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hj
    subst hj
    rfl
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by rw [pow_succ'] at hj; omega
    simp only [toBits, fromBits_append, ih (j / 2) hj2, List.length_singleton, pow_one]
    by_cases h : j % 2 = 1
    · simp only [h, decide_true, fromBits, List.foldl_cons, List.foldl_nil, Bool.cond_true]
      omega
    · simp only [h, decide_false, fromBits, List.foldl_cons, List.foldl_nil, Bool.cond_false]
      omega

private lemma toBits_fromBits (l : List Bool) : toBits l.length (fromBits l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, toBits, fromBits_append]
    simp only [List.length_singleton, pow_one]
    have hbit : fromBits [b] = cond b 1 0 := by cases b <;> rfl
    rw [hbit]
    cases b with
    | false =>
      have hdiv : (fromBits l * 2 + 0) / 2 = fromBits l := by omega
      have hmod : (fromBits l * 2 + 0) % 2 = 0 := by omega
      simp only [Bool.cond_false]
      rw [hdiv, hmod]
      simp [ih]
    | true =>
      have hdiv : (fromBits l * 2 + 1) / 2 = fromBits l := by omega
      have hmod : (fromBits l * 2 + 1) % 2 = 1 := by omega
      simp only [Bool.cond_true]
      rw [hdiv, hmod]
      simp [ih]

private lemma fromBits_eq_zero_iff (l : List Bool) :
    fromBits l = 0 ↔ ∀ k (hk : k < l.length), l[k] = false := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    rw [fromBits_cons]
    have hpow : 0 < 2 ^ l.length := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro h k hk
      cases b with
      | true =>
        simp only [Bool.cond_true, one_mul] at h
        omega
      | false =>
        simp only [Bool.cond_false, zero_mul, zero_add] at h
        cases k with
        | zero => rfl
        | succ k => exact (ih.mp h) k (by simpa using hk)
    · intro h
      have hb : b = false := h 0 (Nat.succ_pos _)
      have hl : fromBits l = 0 := ih.mpr (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
      subst hb
      simp [hl]

private lemma fromBits_eq_max_iff (l : List Bool) :
    fromBits l + 1 = 2 ^ l.length ↔ ∀ k (hk : k < l.length), l[k] = true := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    rw [fromBits_cons]
    have hpow : 2 ^ (b :: l).length = 2 * 2 ^ l.length := by rw [List.length_cons, pow_succ']
    rw [hpow]
    have hl_lt : fromBits l < 2 ^ l.length := fromBits_lt l
    constructor
    · intro h k hk
      cases b with
      | false =>
        simp only [Bool.cond_false, zero_mul, zero_add] at h
        omega
      | true =>
        simp only [Bool.cond_true, one_mul] at h
        have hlmax : fromBits l + 1 = 2 ^ l.length := by omega
        cases k with
        | zero => rfl
        | succ k => exact (ih.mp hlmax) k (by simpa using hk)
    · intro h
      have hb : b = true := h 0 (Nat.succ_pos _)
      have hlmax : fromBits l + 1 = 2 ^ l.length :=
        ih.mpr (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
      subst hb
      simp only [Bool.cond_true, one_mul]
      omega

/- ### Part 2: NAND circuit encoding, evaluation, and input permutation invariance -/

private def evalCircuit (input : List Bool × List Bool) : Bool :=
  let bits := input.1
  let addr := input.2
  let w := 4 * (addr.length + 1)
  let read := fun start : ℕ =>
    ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
  let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
    let a := (wires[read (2 * w * g)]?).getD false
    let b := (wires[read (2 * w * g + w)]?).getD false
    wires ++ [!(a && b)]) (false :: true :: addr)
  if bits.length % (2 * w) = 0 then wires.getLastD false else false

private def bitOf (t a : List Bool) : Bool :=
  (t[fromBits a]?).getD false

private def fitsBudget (n b : ℕ) (t : List Bool) : Prop :=
  ∃ c : List Bool, c.length ≤ b ∧ ∀ a : List Bool, a.length = n → evalCircuit (c, a) = bitOf t a

private def nandGates (gs : List (ℕ × ℕ)) (init : List Bool) : List Bool :=
  gs.foldl (fun wires p => wires ++ [!(wires[p.1]?.getD false && wires[p.2]?.getD false)]) init

private lemma nandGates_append (gs₁ gs₂ : List (ℕ × ℕ)) (init : List Bool) :
    nandGates (gs₁ ++ gs₂) init = nandGates gs₂ (nandGates gs₁ init) :=
  List.foldl_append

private lemma nandGates_prefix (gs : List (ℕ × ℕ)) (init : List Bool) :
    ∃ suf : List Bool, suf.length = gs.length ∧ nandGates gs init = init ++ suf := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp [nandGates]⟩
  | append_singleton gs p ih =>
    obtain ⟨suf, hsuf_len, hsuf⟩ := ih
    rw [nandGates_append, hsuf]
    simp only [nandGates, List.foldl_cons, List.foldl_nil]
    refine ⟨suf ++ [!((init ++ suf)[p.1]?.getD false && (init ++ suf)[p.2]?.getD false)],
      by simp [hsuf_len], by simp [List.append_assoc]⟩

private lemma length_nandGates (gs : List (ℕ × ℕ)) (init : List Bool) :
    (nandGates gs init).length = init.length + gs.length := by
  obtain ⟨suf, hsuf_len, hsuf⟩ := nandGates_prefix gs init
  rw [hsuf, List.length_append, hsuf_len]

private lemma nandGates_drop_init (gs : List (ℕ × ℕ)) (init : List Bool) :
    init ++ (nandGates gs init).drop init.length = nandGates gs init := by
  obtain ⟨suf, _, hsuf⟩ := nandGates_prefix gs init
  rw [hsuf, List.drop_left]

private lemma nandGates_getElem?_of_lt (gs : List (ℕ × ℕ)) (W : List Bool) (i : ℕ)
    (hi : i < W.length) :
    (nandGates gs W)[i]? = W[i]? := by
  obtain ⟨s, _, hs⟩ := nandGates_prefix gs W
  rw [hs, List.getElem?_append_left hi]

private def readAt (bits : List Bool) (w start : ℕ) : ℕ :=
  fromBits ((bits.drop start).take w)

private def decodeGates (w : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (List.range (bits.length / (2 * w))).map
    (fun g => (readAt bits w (2 * w * g), readAt bits w (2 * w * g + w)))

private lemma evalCircuit_eq_nandGates (bits addr : List Bool)
    (hdiv : bits.length % (2 * (4 * (addr.length + 1))) = 0) :
    evalCircuit (bits, addr) =
      (nandGates (decodeGates (4 * (addr.length + 1)) bits) (false :: true :: addr)).getLastD false := by
  simp only [evalCircuit, hdiv, ↓reduceIte, nandGates, decodeGates, readAt, fromBits, List.foldl_map]

private def encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) : List Bool :=
  (gs.map (fun p => toBits w p.1 ++ toBits w p.2)).flatten

private lemma length_encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) :
    (encodeGates w gs).length = 2 * w * gs.length := by
  induction gs with
  | nil => simp [encodeGates]
  | cons p gs ih =>
    simp only [encodeGates, List.map_cons, List.flatten_cons, List.length_append,
      length_toBits, List.length_cons] at ih ⊢
    rw [ih]
    ring

private lemma drop_encodeGates (w : ℕ) (gs : List (ℕ × ℕ)) (g : ℕ) (hg : g < gs.length) :
    (encodeGates w gs).drop (2 * w * g) =
      toBits w gs[g].1 ++ toBits w gs[g].2 ++ encodeGates w (gs.drop (g + 1)) := by
  induction gs generalizing g with
  | nil => simp at hg
  | cons p gs ih =>
    cases g with
    | zero =>
      simp [encodeGates, List.append_assoc]
    | succ g =>
      have hlen : (toBits w p.1 ++ toBits w p.2).length = 2 * w := by
        simp [length_toBits]; omega
      simp only [encodeGates, List.map_cons, List.flatten_cons]
      have hidx : 2 * w * (g + 1) = (toBits w p.1 ++ toBits w p.2).length + 2 * w * g := by
        rw [hlen]; ring
      rw [hidx, List.drop_append]
      simp only [List.drop_eq_nil_of_le (by omega : (toBits w p.1 ++ toBits w p.2).length ≤
        (toBits w p.1 ++ toBits w p.2).length + 2 * w * g), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih g (by simpa using hg)

private lemma decodeGates_encodeGates (w : ℕ) (hw : 0 < w) (gs : List (ℕ × ℕ))
    (hbound : ∀ p ∈ gs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    decodeGates w (encodeGates w gs) = gs := by
  have hlen : (encodeGates w gs).length / (2 * w) = gs.length := by
    rw [length_encodeGates]
    exact Nat.mul_div_right gs.length (by omega)
  apply List.ext_getElem
  · simp [decodeGates, hlen]
  · intro g hg1 hg2
    simp only [decodeGates, List.getElem_map, List.getElem_range]
    have hdrop := drop_encodeGates w gs g hg2
    have h1 : readAt (encodeGates w gs) w (2 * w * g) = gs[g].1 := by
      unfold readAt
      rw [hdrop, List.append_assoc, List.take_left' (length_toBits w _)]
      exact fromBits_toBits w gs[g].1 (hbound _ (List.getElem_mem hg2)).1
    have h2 : readAt (encodeGates w gs) w (2 * w * g + w) = gs[g].2 := by
      unfold readAt
      rw [← List.drop_drop, hdrop]
      rw [List.append_assoc, List.drop_left' (length_toBits w _),
        List.take_left' (length_toBits w _)]
      exact fromBits_toBits w gs[g].2 (hbound _ (List.getElem_mem hg2)).2
    ext <;> [exact h1; exact h2]

private lemma evalCircuit_encodeGates (n : ℕ) (gs : List (ℕ × ℕ))
    (hbound : ∀ p ∈ gs, p.1 < 2 ^ (4 * (n + 1)) ∧ p.2 < 2 ^ (4 * (n + 1)))
    (a : List Bool) (ha : a.length = n) :
    evalCircuit (encodeGates (4 * (n + 1)) gs, a) =
      (nandGates gs (false :: true :: a)).getLastD false := by
  have hw : 0 < 4 * (n + 1) := by omega
  have hdiv : (encodeGates (4 * (n + 1)) gs).length % (2 * (4 * (n + 1))) = 0 := by
    rw [length_encodeGates]
    exact Nat.mul_mod_right _ _
  rw [evalCircuit_eq_nandGates _ _ (by rw [ha]; exact hdiv), ha,
    decodeGates_encodeGates _ hw gs hbound]

private lemma pow_four_le_two_pow_four (n : ℕ) : (n + 1) ^ 4 ≤ 2 ^ (4 * (n + 1)) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  calc (n + 1) ^ 4
      ≤ (2 ^ (n + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = 2 ^ ((n + 1) * 4) := (pow_mul 2 (n + 1) 4).symm
    _ = 2 ^ (4 * (n + 1)) := by ring_nf

private lemma add_two_lt_pow_four (n : ℕ) (hn : 2 ≤ n) : n + 2 < 2 ^ (4 * (n + 1)) := by
  have h1 := pow_four_le_two_pow_four n
  have h2 : n + 2 < (n + 1) ^ 4 := by
    have hsq : 9 ≤ (n + 1) ^ 2 := by nlinarith
    have hpow : (n + 1) ^ 4 = ((n + 1) ^ 2) ^ 2 := by ring
    nlinarith
  omega

private def permuteList {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List Bool) (ha : a.length = n) :
    List Bool :=
  List.ofFn (fun k : Fin n => a[(π k).val]'(by rw [ha]; exact (π k).isLt))

private lemma length_permuteList {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List Bool) (ha : a.length = n) :
    (permuteList π a ha).length = n := by
  simp [permuteList]

private def remapPermWire {n : ℕ} (π : Equiv.Perm (Fin n)) (u : ℕ) : ℕ :=
  if h : 2 ≤ u ∧ u < n + 2 then 2 + (π ⟨u - 2, by omega⟩).val else u

private lemma nandGates_remapPerm {n : ℕ} (π : Equiv.Perm (Fin n))
    (gs : List (ℕ × ℕ)) (a : List Bool) (ha : a.length = n) :
    nandGates (gs.map (fun p => (remapPermWire π p.1, remapPermWire π p.2))) (false :: true :: a) =
      (false :: true :: a) ++
        (nandGates gs (false :: true :: permuteList π a ha)).drop (n + 2) := by
  set init₁ := false :: true :: permuteList π a ha
  set init₂ := false :: true :: a
  have hlen₁ : init₁.length = n + 2 := by simp [init₁, length_permuteList]
  have hlen₂ : init₂.length = n + 2 := by simp [init₂, ha]
  induction gs using List.reverseRecOn with
  | nil => simp [nandGates, hlen₁]
  | append_singleton gs p ih =>
    simp only [List.map_append, List.map_singleton]
    rw [nandGates_append, ih]
    set w₁ := nandGates gs init₁
    set suf := w₁.drop (n + 2)
    have hw₁_eq : init₁ ++ suf = w₁ := by
      have := nandGates_drop_init gs init₁
      simpa [hlen₁, suf] using this
    have hlookup : ∀ u : ℕ, (init₂ ++ suf)[remapPermWire π u]? = w₁[u]? := by
      intro u
      unfold remapPermWire
      split_ifs with h
      · have hlt : 2 + (π ⟨u - 2, by omega⟩).val < init₂.length := by rw [hlen₂]; omega
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        have hu1 : u < init₁.length := by rw [hlen₁]; omega
        rw [← hw₁_eq, List.getElem?_append_left hu1, List.getElem?_eq_getElem hu1]
        cases u with
        | zero => omega
        | succ u =>
          cases u with
          | zero => omega
          | succ j =>
            have hfin : (⟨j + 2 - 2, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
            have hadd : 2 + (π ⟨j + 2 - 2, by omega⟩).val = (π ⟨j, by omega⟩).val + 2 := by
              rw [hfin]; omega
            simp only [init₁, init₂, permuteList, List.getElem_cons_succ, List.getElem_ofFn, hadd]
      · by_cases h0 : u = 0
        · subst h0; rw [← hw₁_eq]; simp [init₁, init₂]
        · by_cases h1 : u = 1
          · subst h1; rw [← hw₁_eq]; simp [init₁, init₂]
          · have hge : n + 2 ≤ u := by omega
            rw [List.getElem?_append_right (by omega : init₂.length ≤ u),
                ← hw₁_eq, List.getElem?_append_right (by omega : init₁.length ≤ u),
                hlen₁, hlen₂]
    have hstep_r :
        (nandGates (gs ++ [p]) init₁).drop (n + 2) =
          suf ++ [!(w₁[p.1]?.getD false && w₁[p.2]?.getD false)] := by
      rw [nandGates_append]
      change (w₁ ++ [!(w₁[p.1]?.getD false && w₁[p.2]?.getD false)]).drop (n + 2) = _
      have hw₁_ge : n + 2 ≤ w₁.length := by rw [length_nandGates, hlen₁]; omega
      rw [List.drop_append_of_le_length hw₁_ge]
    rw [hstep_r]
    simp only [nandGates, List.foldl_cons, List.foldl_nil, hlookup, List.append_assoc]

private lemma fits_perm {n b : ℕ} (hn : 2 ≤ n) (hb : 16 * (n + 1) ≤ b)
    (π : Equiv.Perm (Fin n)) (t t' : List Bool)
    (heq : ∀ a : List Bool, (ha : a.length = n) → bitOf t' a = bitOf t (permuteList π a ha)) :
    fitsBudget n b t → fitsBudget n b t' := by
  rintro ⟨c, hclen, hceval⟩
  set w := 4 * (n + 1)
  have hw_pos : 0 < w := by omega
  have hn2 : n + 2 < 2 ^ w := add_two_lt_pow_four n hn
  by_cases hdiv : c.length % (2 * w) = 0
  · set gs := decodeGates w c
    have hgs_len : 2 * w * gs.length = c.length := by
      simp only [gs, decodeGates, List.length_map, List.length_range]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    have hgs_bound : ∀ p ∈ gs, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
      intro p hp
      simp only [gs, decodeGates, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨g, _, rfl⟩
      constructor
      · have h1 := fromBits_lt ((c.drop (2 * w * g)).take w)
        have h2 : ((c.drop (2 * w * g)).take w).length ≤ w := List.length_take_le _ _
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
      · have h1 := fromBits_lt ((c.drop (2 * w * g + w)).take w)
        have h2 : ((c.drop (2 * w * g + w)).take w).length ≤ w := List.length_take_le _ _
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    by_cases hgs_nil : gs = []
    · let u := (π ⟨n - 1, by omega⟩).val + 2
      let gs' : List (ℕ × ℕ) := [(u, u), (n + 2, n + 2)]
      have hbound' : ∀ p ∈ gs', p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
        intro p hp
        simp only [gs', List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · have : u < n + 2 := by dsimp [u]; omega
          exact ⟨by omega, by omega⟩
        · exact ⟨hn2, hn2⟩
      refine ⟨encodeGates w gs', ?_, ?_⟩
      · rw [length_encodeGates]
        simp only [gs', List.length_cons, List.length_nil]
        omega
      · intro a ha
        rw [evalCircuit_encodeGates n gs' hbound' a ha, heq a ha,
          ← hceval (permuteList π a ha) (length_permuteList π a ha),
          evalCircuit_eq_nandGates c _ (by rw [length_permuteList]; exact hdiv)]
        have hdec : decodeGates (4 * ((permuteList π a ha).length + 1)) c = [] := by
          rw [length_permuteList]; exact hgs_nil
        rw [hdec]
        set val := a[(π ⟨n - 1, by omega⟩).val]'(by rw [ha]; exact (π ⟨n - 1, by omega⟩).isLt)
        have hget_u : (false :: true :: a)[u]? = some val := by
          simp only [u, List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by rw [ha]; exact (π ⟨n - 1, by omega⟩).isLt), val]
        have hstep1 : nandGates [(u, u)] (false :: true :: a) = (false :: true :: a) ++ [!val] := by
          simp [nandGates, hget_u]
        have hstep2 : nandGates gs' (false :: true :: a) = ((false :: true :: a) ++ [!val]) ++ [val] := by
          change nandGates ([(u, u)] ++ [(n + 2, n + 2)]) (false :: true :: a) = _
          rw [nandGates_append, hstep1]
          simp only [nandGates, List.foldl_cons, List.foldl_nil]
          have hget_n2 : ((false :: true :: a) ++ [!val])[n + 2]? = some !val := by
            rw [List.getElem?_append_right (by simp [ha])]
            simp [ha]
          rw [hget_n2]
          simp
        rw [hstep2]
        have hLHS : (((false :: true :: a) ++ [!val]) ++ [val]).getLastD false = val := by
          rw [getLastD_eq_getLast?_getD, List.getLast?_concat]
          rfl
        have hRHS : (nandGates [] (false :: true :: permuteList π a ha)).getLastD false = val := by
          simp only [nandGates, List.foldl_nil, getLastD_eq_getLast?_getD]
          have hne : permuteList π a ha ≠ [] := by
            intro h
            have := congrArg List.length h
            simp [length_permuteList] at this
            omega
          have h1 : (false :: true :: permuteList π a ha).getLast? = (permuteList π a ha).getLast? := by
            cases hp : permuteList π a ha with
            | nil => exact absurd hp hne
            | cons x xs => simp
          rw [h1, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [length_permuteList]; omega)]
          simp [permuteList, val]
        rw [hLHS, hRHS]
    · let gs' := gs.map (fun p => (remapPermWire π p.1, remapPermWire π p.2))
      have hbound' : ∀ p ∈ gs', p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
        intro p hp
        simp only [gs', List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        obtain ⟨hq1, hq2⟩ := hgs_bound q hq
        constructor <;> (unfold remapPermWire; split_ifs <;> omega)
      refine ⟨encodeGates w gs', ?_, ?_⟩
      · rw [length_encodeGates]
        simp only [gs', List.length_map]
        omega
      · intro a ha
        rw [evalCircuit_encodeGates n gs' hbound' a ha, heq a ha,
          ← hceval (permuteList π a ha) (length_permuteList π a ha),
          evalCircuit_eq_nandGates c _ (by rw [length_permuteList]; exact hdiv)]
        have hdec : decodeGates (4 * ((permuteList π a ha).length + 1)) c = gs := by
          rw [length_permuteList]
        rw [hdec]
        rw [show gs' = gs.map (fun p => (remapPermWire π p.1, remapPermWire π p.2)) from rfl,
          nandGates_remapPerm π gs a ha]
        set suf := (nandGates gs (false :: true :: permuteList π a ha)).drop (n + 2)
        have hsuf_ne : suf ≠ [] := by
          intro h
          have hlen := congrArg List.length h
          simp only [suf, List.length_drop, length_nandGates, List.length_cons,
            length_permuteList, List.length_nil] at hlen
          have hpos : 0 < gs.length := List.length_pos_iff.mpr hgs_nil
          omega
        have hdrop_eq : (false :: true :: permuteList π a ha) ++ suf =
            nandGates gs (false :: true :: permuteList π a ha) := by
          have := nandGates_drop_init gs (false :: true :: permuteList π a ha)
          simpa [length_permuteList, suf] using this
        rw [← hdrop_eq]
        simp only [getLastD_eq_getLast?_getD, List.getLast?_append_of_ne_nil _ hsuf_ne]
  · refine ⟨c, hclen, ?_⟩
    intro a ha
    rw [heq a ha, ← hceval (permuteList π a ha) (length_permuteList π a ha)]
    have hdiv1 : c.length % (2 * (4 * (a.length + 1))) ≠ 0 := by rw [ha]; exact hdiv
    have hdiv2 : c.length % (2 * (4 * ((permuteList π a ha).length + 1))) ≠ 0 := by
      rw [length_permuteList]; exact hdiv
    simp only [evalCircuit, hdiv1, hdiv2, ↓reduceIte]

/- ### Part 3: Building the NAND circuit for `cube ∅` -/

private def orBlockGates (base startWire : ℕ) : ℕ → List (ℕ × ℕ) × ℕ
  | 0 => ([], 0)
  | m + 1 =>
    let (gs, acc) := orBlockGates base startWire m
    let off := base + gs.length
    let u := startWire + m
    (gs ++ [(acc, acc), (u, u), (off, off + 1)], off + 2)

private lemma orBlockGates_len (base startWire m : ℕ) :
    (orBlockGates base startWire m).1.length = 3 * m := by
  induction m with
  | zero => simp [orBlockGates]
  | succ m ih => simp [orBlockGates, ih]; omega

private lemma orBlockGates_out_lt (base startWire m : ℕ) (hpos : 0 < base) :
    (orBlockGates base startWire m).2 < base + (orBlockGates base startWire m).1.length := by
  cases m with
  | zero => simpa [orBlockGates] using hpos
  | succ m =>
    simp only [orBlockGates, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma orBlockGates_bound (base startWire m : ℕ) (hpos : 0 < base)
    (hin : ∀ k < m, startWire + k < base) :
    ∀ p ∈ (orBlockGates base startWire m).1,
      p.1 < base + (orBlockGates base startWire m).1.length ∧
      p.2 < base + (orBlockGates base startWire m).1.length := by
  induction m with
  | zero => simp [orBlockGates]
  | succ m ih =>
    have hih := ih (fun k hk => hin k (Nat.lt_succ_of_lt hk))
    have hout := orBlockGates_out_lt base startWire m hpos
    have hu : startWire + m < base := hin m (Nat.lt_succ_self m)
    intro p hp
    simp only [orBlockGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [orBlockGates, List.length_append, List.length_cons, List.length_nil]
    rcases hp with hp_old | rfl | rfl | rfl
    · have := hih p hp_old; omega
    · omega
    · omega
    · omega

private lemma orBlockGates_eval (base startWire m : ℕ) (W : List Bool) (hW : W.length = base)
    (h0 : W[0]? = some false) (hin : ∀ k < m, startWire + k < base) :
    (nandGates (orBlockGates base startWire m).1 W)[(orBlockGates base startWire m).2]? =
      some (decide (∃ k < m, W[startWire + k]? = some true)) := by
  induction m with
  | zero =>
    simpa [orBlockGates, nandGates] using h0
  | succ m ih =>
    have hih := ih (fun k hk => hin k (Nat.lt_succ_of_lt hk))
    set gs := (orBlockGates base startWire m).1
    set acc := (orBlockGates base startWire m).2
    set off := base + gs.length
    set u := startWire + m
    set W₁ := nandGates gs W
    have hW₁_len : W₁.length = off := by rw [length_nandGates, hW]
    have hW₁_u : W₁[u]? = W[u]? :=
      nandGates_getElem?_of_lt gs W u (by rw [hW]; exact hin m (Nat.lt_succ_self m))
    have hu_lt : u < W.length := by rw [hW]; exact hin m (Nat.lt_succ_self m)
    obtain ⟨bu, hbu⟩ : ∃ b : Bool, W[u]? = some b := ⟨W[u], List.getElem?_eq_getElem hu_lt⟩
    set b_acc := decide (∃ k < m, W[startWire + k]? = some true)
    have hW₁_acc : W₁[acc]? = some b_acc := hih
    simp only [orBlockGates, nandGates_append]
    change (nandGates [(acc, acc), (u, u), (off, off + 1)] W₁)[off + 2]? = _
    simp only [nandGates, List.foldl_cons, List.foldl_nil]
    set W₂ := W₁ ++ [!(W₁[acc]?.getD false && W₁[acc]?.getD false)]
    have hW₂_len : W₂.length = off + 1 := by simp [W₂, hW₁_len]
    have hstep1_u : W₂[u]? = some bu := by
      rw [List.getElem?_append_left (by rw [hW₁_len]; have := hin m (Nat.lt_succ_self m); omega), hW₁_u, hbu]
    have hstep1_off : W₂[off]? = some !b_acc := by
      rw [List.getElem?_append_right (by omega : W₁.length ≤ off)]
      simp [hW₁_len, hW₁_acc]
    set W₃ := W₂ ++ [!(W₂[u]?.getD false && W₂[u]?.getD false)]
    have hW₃_off : W₃[off]? = some !b_acc := by
      rw [List.getElem?_append_left (by rw [hW₂_len]; omega), hstep1_off]
    have hW₃_off1 : W₃[off + 1]? = some !bu := by
      rw [List.getElem?_append_right (by omega : W₂.length ≤ off + 1)]
      simp [hW₂_len, hstep1_u]
    have hW₃_len : W₃.length = off + 2 := by simp [W₃, hW₂_len]
    rw [List.getElem?_append_right (by omega : W₃.length ≤ off + 2)]
    simp only [hW₃_len, Nat.sub_self, List.getElem?_cons_zero, hW₃_off, hW₃_off1, Option.getD_some]
    congr 1
    have hor : (!(!b_acc && !bu)) = (b_acc || bu) := by cases b_acc <;> cases bu <;> rfl
    rw [hor]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, b_acc, decide_eq_true_eq]
    constructor
    · rintro (⟨k, hk, hwk⟩ | hbu_t)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hwk⟩
      · exact ⟨m, Nat.lt_succ_self m, by rw [hbu, hbu_t]⟩
    · rintro ⟨k, hk, hwk⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, hwk⟩
      · have hkeq : k = m := by omega
        subst hkeq
        rw [hbu] at hwk
        exact Or.inr (Option.some.inj hwk)

private lemma nand_and_eval (W : List Bool) (u v : ℕ) (bu bv : Bool)
    (hu : W[u]? = some bu) (hv : W[v]? = some bv) :
    let off := W.length
    (nandGates [(u, v), (off, off)] W)[off + 1]? = some (bu && bv) ∧
    (nandGates [(u, v), (off, off)] W).getLastD false = (bu && bv) := by
  set off := W.length
  simp only [nandGates, List.foldl_cons, List.foldl_nil, hu, hv, Option.getD_some]
  have h1 : (W ++ [!(bu && bv)])[off]? = some !(bu && bv) := by
    rw [List.getElem?_append_right (le_refl _)]
    simp
  rw [h1]
  simp only [Option.getD_some, Bool.and_self, Bool.not_not]
  constructor
  · rw [List.getElem?_append_right (by simp [off])]
    simp [off]
  · rw [getLastD_eq_getLast?_getD, List.getLast?_concat]
    rfl

private def liftXWire (n r gLen u : ℕ) : ℕ :=
  if u < 2 then u
  else if u < r + 2 then (n - r) + u
  else if u < r + 2 + gLen then (n - r) + u
  else 0

private lemma nandGates_liftX (n r M : ℕ) (hr : r ≤ n) (gs : List (ℕ × ℕ)) (hM : gs.length ≤ M)
    (a : List Bool) (ha : a.length = n) :
    nandGates (gs.map (fun p => (liftXWire n r M p.1, liftXWire n r M p.2))) (false :: true :: a) =
      (false :: true :: a) ++ (nandGates gs (false :: true :: a.drop (n - r))).drop (r + 2) := by
  set init₁ := false :: true :: a.drop (n - r)
  set init₂ := false :: true :: a
  have hlen₁ : init₁.length = r + 2 := by simp [init₁, ha]; omega
  have hlen₂ : init₂.length = n + 2 := by simp [init₂, ha]
  induction gs using List.reverseRecOn with
  | nil => simp [nandGates, hlen₁]
  | append_singleton gs p ih =>
    have hM1 : gs.length ≤ M := by simp at hM; omega
    have hih := ih hM1
    simp only [List.map_append, List.map_singleton]
    rw [nandGates_append, hih]
    set w₁ := nandGates gs init₁
    set suf := w₁.drop (r + 2)
    have hw₁_len : w₁.length = r + 2 + gs.length := by rw [length_nandGates, hlen₁]
    have hw₁_eq : init₁ ++ suf = w₁ := by
      have := nandGates_drop_init gs init₁
      simpa [hlen₁, suf] using this
    have hlookup : ∀ u : ℕ,
        (init₂ ++ suf)[liftXWire n r M u]?.getD false = w₁[u]?.getD false := by
      intro u
      unfold liftXWire
      split_ifs with h1 h2 h3
      · cases u with
        | zero => rw [← hw₁_eq]; simp [init₁, init₂]
        | succ u =>
          cases u with
          | zero => rw [← hw₁_eq]; simp [init₁, init₂]
          | succ _ => omega
      · have hlt2 : n - r + u < init₂.length := by rw [hlen₂]; omega
        have hlt1 : u < init₁.length := by rw [hlen₁]; omega
        rw [List.getElem?_append_left hlt2, ← hw₁_eq, List.getElem?_append_left hlt1]
        cases u with
        | zero => omega
        | succ u =>
          cases u with
          | zero => omega
          | succ j =>
            have hidx : n - r + (j + 2) = (n - r + j) + 2 := by omega
            rw [hidx]
            simp only [init₁, init₂, List.getElem?_cons_succ, List.getElem?_drop]
      · by_cases h4 : u < r + 2 + gs.length
        · have hge2 : init₂.length ≤ n - r + u := by rw [hlen₂]; omega
          have hge1 : init₁.length ≤ u := by rw [hlen₁]; omega
          rw [List.getElem?_append_right hge2, ← hw₁_eq, List.getElem?_append_right hge1]
          have hsub : n - r + u - init₂.length = u - init₁.length := by rw [hlen₁, hlen₂]; omega
          rw [hsub]
        · have hsuf_len : suf.length = gs.length := by simp [suf, hw₁_len]
          rw [List.getElem?_eq_none (by rw [List.length_append, hlen₂, hsuf_len]; omega),
              List.getElem?_eq_none (by omega)]
      · have h0lt : 0 < init₂.length := by rw [hlen₂]; omega
        rw [List.getElem?_append_left h0lt, List.getElem?_eq_none (l := w₁) (by rw [hw₁_len]; omega)]
        rfl
    have hstep_r :
        (nandGates (gs ++ [p]) init₁).drop (r + 2) =
          suf ++ [!(w₁[p.1]?.getD false && w₁[p.2]?.getD false)] := by
      rw [nandGates_append]
      change (w₁ ++ [!(w₁[p.1]?.getD false && w₁[p.2]?.getD false)]).drop (r + 2) = _
      rw [List.drop_append_of_le_length (by omega)]
    rw [hstep_r]
    simp only [nandGates, List.foldl_cons, List.foldl_nil, hlookup, List.append_assoc]

private def fiveOrAndGates (b0 m wx : ℕ) : List (ℕ × ℕ) :=
  let o0 := orBlockGates b0 (0 * m + 2) m
  let o1 := orBlockGates (b0 + 3 * m) (1 * m + 2) m
  let o2 := orBlockGates (b0 + 6 * m) (2 * m + 2) m
  let o3 := orBlockGates (b0 + 9 * m) (3 * m + 2) m
  let o4 := orBlockGates (b0 + 12 * m) (4 * m + 2) m
  let b5 := b0 + 15 * m
  o0.1 ++ o1.1 ++ o2.1 ++ o3.1 ++ o4.1 ++
    [(o0.2, o1.2), (b5, b5),
     (o2.2, o3.2), (b5 + 2, b5 + 2),
     (b5 + 1, b5 + 3), (b5 + 4, b5 + 4),
     (b5 + 5, o4.2), (b5 + 6, b5 + 6),
     (b5 + 7, wx), (b5 + 8, b5 + 8)]

private lemma length_fiveOrAndGates (b0 m wx : ℕ) :
    (fiveOrAndGates b0 m wx).length = 15 * m + 10 := by
  simp only [fiveOrAndGates, List.length_append, orBlockGates_len, List.length_cons,
    List.length_nil]
  omega

private lemma fiveOrAndGates_bound (b0 m wx : ℕ) (hm : 5 * m + 2 ≤ b0) (hwx : wx < b0) :
    ∀ p ∈ fiveOrAndGates b0 m wx,
      p.1 < b0 + 15 * m + 10 ∧ p.2 < b0 + 15 * m + 10 := by
  unfold fiveOrAndGates
  dsimp only
  have ho0 : (orBlockGates b0 (0 * m + 2) m).2 < b0 + 3 * m := by
    have := orBlockGates_out_lt b0 (0 * m + 2) m (by omega)
    rw [orBlockGates_len] at this; exact this
  have ho1 : (orBlockGates (b0 + 3 * m) (1 * m + 2) m).2 < b0 + 6 * m := by
    have := orBlockGates_out_lt (b0 + 3 * m) (1 * m + 2) m (by omega)
    rw [orBlockGates_len] at this; omega
  have ho2 : (orBlockGates (b0 + 6 * m) (2 * m + 2) m).2 < b0 + 9 * m := by
    have := orBlockGates_out_lt (b0 + 6 * m) (2 * m + 2) m (by omega)
    rw [orBlockGates_len] at this; omega
  have ho3 : (orBlockGates (b0 + 9 * m) (3 * m + 2) m).2 < b0 + 12 * m := by
    have := orBlockGates_out_lt (b0 + 9 * m) (3 * m + 2) m (by omega)
    rw [orBlockGates_len] at this; omega
  have ho4 : (orBlockGates (b0 + 12 * m) (4 * m + 2) m).2 < b0 + 15 * m := by
    have := orBlockGates_out_lt (b0 + 12 * m) (4 * m + 2) m (by omega)
    rw [orBlockGates_len] at this; omega
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
  · have := orBlockGates_bound b0 (0 * m + 2) m (by omega) (fun k hk => by omega) p hp
    rw [orBlockGates_len] at this; omega
  · have := orBlockGates_bound (b0 + 3 * m) (1 * m + 2) m (by omega) (fun k hk => by omega) p hp
    rw [orBlockGates_len] at this; omega
  · have := orBlockGates_bound (b0 + 6 * m) (2 * m + 2) m (by omega) (fun k hk => by omega) p hp
    rw [orBlockGates_len] at this; omega
  · have := orBlockGates_bound (b0 + 9 * m) (3 * m + 2) m (by omega) (fun k hk => by omega) p hp
    rw [orBlockGates_len] at this; omega
  · have := orBlockGates_bound (b0 + 12 * m) (4 * m + 2) m (by omega) (fun k hk => by omega) p hp
    rw [orBlockGates_len] at this; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma andFive_eval (W5 : List Bool) (i0 i1 i2 i3 i4 wx : ℕ)
    (v0 v1 v2 v3 v4 bx : Bool) (b5 : ℕ)
    (hW5_len : W5.length = b5)
    (hi2 : i2 < b5) (hi3 : i3 < b5) (hi4 : i4 < b5) (hwx : wx < b5)
    (h0 : W5[i0]? = some v0) (h1 : W5[i1]? = some v1) (h2 : W5[i2]? = some v2)
    (h3 : W5[i3]? = some v3) (h4 : W5[i4]? = some v4) (hx : W5[wx]? = some bx) :
    (nandGates
      [(i0, i1), (b5, b5),
       (i2, i3), (b5 + 2, b5 + 2),
       (b5 + 1, b5 + 3), (b5 + 4, b5 + 4),
       (b5 + 5, i4), (b5 + 6, b5 + 6),
       (b5 + 7, wx), (b5 + 8, b5 + 8)] W5).getLastD false =
      ((((v0 && v1) && (v2 && v3)) && v4) && bx) := by
  have hand_split :
      [(i0, i1), (b5, b5), (i2, i3), (b5 + 2, b5 + 2),
       (b5 + 1, b5 + 3), (b5 + 4, b5 + 4), (b5 + 5, i4), (b5 + 6, b5 + 6),
       (b5 + 7, wx), (b5 + 8, b5 + 8)] =
      [(i0, i1), (b5, b5)] ++
      [(i2, i3), (b5 + 2, b5 + 2)] ++
      [(b5 + 1, b5 + 3), (b5 + 4, b5 + 4)] ++
      [(b5 + 5, i4), (b5 + 6, b5 + 6)] ++
      [(b5 + 7, wx), (b5 + 8, b5 + 8)] := rfl
  rw [hand_split]
  simp only [nandGates_append]
  generalize hA1 : nandGates [(i0, i1), (b5, b5)] W5 = A1
  have hA1_len : A1.length = b5 + 2 := by rw [← hA1, length_nandGates, hW5_len]; rfl
  have hA1_out : A1[b5 + 1]? = some (v0 && v1) := by
    have h := (nand_and_eval W5 i0 i1 v0 v1 h0 h1).1
    rw [hW5_len, hA1] at h; exact h
  have hA1_i2 : A1[i2]? = some v2 := by
    rw [← hA1, nandGates_getElem?_of_lt _ W5 _ (by rw [hW5_len]; omega), h2]
  have hA1_i3 : A1[i3]? = some v3 := by
    rw [← hA1, nandGates_getElem?_of_lt _ W5 _ (by rw [hW5_len]; omega), h3]
  have hA1_i4 : A1[i4]? = some v4 := by
    rw [← hA1, nandGates_getElem?_of_lt _ W5 _ (by rw [hW5_len]; omega), h4]
  have hA1_wx : A1[wx]? = some bx := by
    rw [← hA1, nandGates_getElem?_of_lt _ W5 _ (by rw [hW5_len]; omega), hx]
  generalize hA2 : nandGates [(i2, i3), (b5 + 2, b5 + 2)] A1 = A2
  have hA2_len : A2.length = b5 + 4 := by rw [← hA2, length_nandGates, hA1_len]; rfl
  have hA2_out : A2[b5 + 3]? = some (v2 && v3) := by
    have h := (nand_and_eval A1 i2 i3 v2 v3 hA1_i2 hA1_i3).1
    rw [hA1_len, hA2] at h; exact h
  have hA2_b1 : A2[b5 + 1]? = some (v0 && v1) := by
    rw [← hA2, nandGates_getElem?_of_lt _ A1 _ (by rw [hA1_len]; omega), hA1_out]
  have hA2_i4 : A2[i4]? = some v4 := by
    rw [← hA2, nandGates_getElem?_of_lt _ A1 _ (by rw [hA1_len]; omega), hA1_i4]
  have hA2_wx : A2[wx]? = some bx := by
    rw [← hA2, nandGates_getElem?_of_lt _ A1 _ (by rw [hA1_len]; omega), hA1_wx]
  generalize hA3 : nandGates [(b5 + 1, b5 + 3), (b5 + 4, b5 + 4)] A2 = A3
  have hA3_len : A3.length = b5 + 6 := by rw [← hA3, length_nandGates, hA2_len]; rfl
  have hA3_out : A3[b5 + 5]? = some ((v0 && v1) && (v2 && v3)) := by
    have h := (nand_and_eval A2 (b5 + 1) (b5 + 3) _ _ hA2_b1 hA2_out).1
    rw [hA2_len, hA3] at h; exact h
  have hA3_i4 : A3[i4]? = some v4 := by
    rw [← hA3, nandGates_getElem?_of_lt _ A2 _ (by rw [hA2_len]; omega), hA2_i4]
  have hA3_wx : A3[wx]? = some bx := by
    rw [← hA3, nandGates_getElem?_of_lt _ A2 _ (by rw [hA2_len]; omega), hA2_wx]
  generalize hA4 : nandGates [(b5 + 5, i4), (b5 + 6, b5 + 6)] A3 = A4
  have hA4_len : A4.length = b5 + 8 := by rw [← hA4, length_nandGates, hA3_len]; rfl
  have hA4_out : A4[b5 + 7]? = some (((v0 && v1) && (v2 && v3)) && v4) := by
    have h := (nand_and_eval A3 (b5 + 5) i4 _ _ hA3_out hA3_i4).1
    rw [hA3_len, hA4] at h; exact h
  have hA4_wx : A4[wx]? = some bx := by
    rw [← hA4, nandGates_getElem?_of_lt _ A3 _ (by rw [hA3_len]; omega), hA3_wx]
  have hA5 := (nand_and_eval A4 (b5 + 7) wx _ _ hA4_out hA4_wx).2
  rw [hA4_len] at hA5
  exact hA5

private lemma fiveOrAndGates_eval (b0 m wx : ℕ) (W0 a : List Bool) (bx : Bool)
    (hW0_len : W0.length = b0) (hm : 5 * m + 2 ≤ b0) (hwx : wx < b0)
    (h0 : W0[0]? = some false) (hW0_wx : W0[wx]? = some bx)
    (hW0_a : ∀ idx < 5 * m, W0[idx + 2]? = a[idx]?) :
    (nandGates (fiveOrAndGates b0 m wx) W0).getLastD false =
      (decide (∀ d : Fin 5, ∃ k < m, a[d.val * m + k]? = some true) && bx) := by
  unfold fiveOrAndGates
  dsimp only
  simp only [nandGates_append]
  set b1 := b0 + 3 * m
  set b2 := b0 + 6 * m
  set b3 := b0 + 9 * m
  set b4 := b0 + 12 * m
  set b5 := b0 + 15 * m
  generalize ho0_def : orBlockGates b0 (0 * m + 2) m = o0
  generalize ho1_def : orBlockGates b1 (1 * m + 2) m = o1
  generalize ho2_def : orBlockGates b2 (2 * m + 2) m = o2
  generalize ho3_def : orBlockGates b3 (3 * m + 2) m = o3
  generalize ho4_def : orBlockGates b4 (4 * m + 2) m = o4
  have ho0_len : o0.1.length = 3 * m := by rw [← ho0_def, orBlockGates_len]
  have ho1_len : o1.1.length = 3 * m := by rw [← ho1_def, orBlockGates_len]
  have ho2_len : o2.1.length = 3 * m := by rw [← ho2_def, orBlockGates_len]
  have ho3_len : o3.1.length = 3 * m := by rw [← ho3_def, orBlockGates_len]
  have ho4_len : o4.1.length = 3 * m := by rw [← ho4_def, orBlockGates_len]
  have ho0 : o0.2 < b1 := by rw [← ho0_def]; have := orBlockGates_out_lt b0 (0 * m + 2) m (by omega); rw [orBlockGates_len] at this; omega
  have ho1 : o1.2 < b2 := by rw [← ho1_def]; have := orBlockGates_out_lt b1 (1 * m + 2) m (by omega); rw [orBlockGates_len] at this; omega
  have ho2 : o2.2 < b3 := by rw [← ho2_def]; have := orBlockGates_out_lt b2 (2 * m + 2) m (by omega); rw [orBlockGates_len] at this; omega
  have ho3 : o3.2 < b4 := by rw [← ho3_def]; have := orBlockGates_out_lt b3 (3 * m + 2) m (by omega); rw [orBlockGates_len] at this; omega
  have ho4 : o4.2 < b5 := by rw [← ho4_def]; have := orBlockGates_out_lt b4 (4 * m + 2) m (by omega); rw [orBlockGates_len] at this; omega
  have hblk : ∀ (d : Fin 5) (base : ℕ) (W : List Bool),
      W.length = base → (∀ i < b0, W[i]? = W0[i]?) → b0 ≤ base →
      (nandGates (orBlockGates base (d.val * m + 2) m).1 W)[(orBlockGates base (d.val * m + 2) m).2]? =
        some (decide (∃ k < m, a[d.val * m + k]? = some true)) := by
    intro d base W hWl hWeq hble
    have hWz : W[0]? = some false := by rw [hWeq 0 (by omega), h0]
    have hin : ∀ k < m, d.val * m + 2 + k < base := by
      intro k hk
      have hd : d.val ≤ 4 := by omega
      have : d.val * m + k < 5 * m := by nlinarith
      omega
    rw [orBlockGates_eval base (d.val * m + 2) m W hWl hWz hin]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor <;> (rintro ⟨k, hk, h⟩; refine ⟨k, hk, ?_⟩)
    · have hd : d.val ≤ 4 := by omega
      have hlt : d.val * m + k < 5 * m := by nlinarith
      have hidx : d.val * m + 2 + k = (d.val * m + k) + 2 := by omega
      rw [hidx, hWeq _ (by omega), hW0_a _ hlt] at h
      exact h
    · have hd : d.val ≤ 4 := by omega
      have hlt : d.val * m + k < 5 * m := by nlinarith
      have hidx : d.val * m + 2 + k = (d.val * m + k) + 2 := by omega
      rw [hidx, hWeq _ (by omega), hW0_a _ hlt]
      exact h
  generalize hW1 : nandGates o0.1 W0 = W1
  have hW1_len : W1.length = b1 := by rw [← hW1, length_nandGates, hW0_len, ho0_len]
  have hW1_0 : ∀ i < b0, W1[i]? = W0[i]? := fun i hi => by
    rw [← hW1]; exact nandGates_getElem?_of_lt o0.1 W0 i (by rw [hW0_len]; exact hi)
  generalize hW2 : nandGates o1.1 W1 = W2
  have hW2_len : W2.length = b2 := by rw [← hW2, length_nandGates, hW1_len, ho1_len]; omega
  have hW2_0 : ∀ i < b0, W2[i]? = W0[i]? := fun i hi => by
    rw [← hW2]; exact (nandGates_getElem?_of_lt o1.1 W1 i (by rw [hW1_len]; omega)).trans (hW1_0 i hi)
  generalize hW3 : nandGates o2.1 W2 = W3
  have hW3_len : W3.length = b3 := by rw [← hW3, length_nandGates, hW2_len, ho2_len]; omega
  have hW3_0 : ∀ i < b0, W3[i]? = W0[i]? := fun i hi => by
    rw [← hW3]; exact (nandGates_getElem?_of_lt o2.1 W2 i (by rw [hW2_len]; omega)).trans (hW2_0 i hi)
  generalize hW4 : nandGates o3.1 W3 = W4
  have hW4_len : W4.length = b4 := by rw [← hW4, length_nandGates, hW3_len, ho3_len]; omega
  have hW4_0 : ∀ i < b0, W4[i]? = W0[i]? := fun i hi => by
    rw [← hW4]; exact (nandGates_getElem?_of_lt o3.1 W3 i (by rw [hW3_len]; omega)).trans (hW3_0 i hi)
  generalize hW5 : nandGates o4.1 W4 = W5
  have hW5_len : W5.length = b5 := by rw [← hW5, length_nandGates, hW4_len, ho4_len]; omega
  have hW5_0 : ∀ i < b0, W5[i]? = W0[i]? := fun i hi => by
    rw [← hW5]; exact (nandGates_getElem?_of_lt o4.1 W4 i (by rw [hW4_len]; omega)).trans (hW4_0 i hi)
  let v (d : Fin 5) : Bool := decide (∃ k < m, a[d.val * m + k]? = some true)
  have hW1_o0 : W1[o0.2]? = some (v 0) := by
    rw [← hW1, ← ho0_def]; exact hblk 0 b0 W0 hW0_len (fun _ _ => rfl) (le_refl _)
  have hW2_o1 : W2[o1.2]? = some (v 1) := by
    rw [← hW2, ← ho1_def]; exact hblk 1 b1 W1 hW1_len hW1_0 (by omega)
  have hW3_o2 : W3[o2.2]? = some (v 2) := by
    rw [← hW3, ← ho2_def]; exact hblk 2 b2 W2 hW2_len hW2_0 (by omega)
  have hW4_o3 : W4[o3.2]? = some (v 3) := by
    rw [← hW4, ← ho3_def]; exact hblk 3 b3 W3 hW3_len hW3_0 (by omega)
  have hW5_o4 : W5[o4.2]? = some (v 4) := by
    rw [← hW5, ← ho4_def]; exact hblk 4 b4 W4 hW4_len hW4_0 (by omega)
  have hW5_o0 : W5[o0.2]? = some (v 0) := by
    rw [← hW5, nandGates_getElem?_of_lt o4.1 W4 _ (by rw [hW4_len]; omega),
        ← hW4, nandGates_getElem?_of_lt o3.1 W3 _ (by rw [hW3_len]; omega),
        ← hW3, nandGates_getElem?_of_lt o2.1 W2 _ (by rw [hW2_len]; omega),
        ← hW2, nandGates_getElem?_of_lt o1.1 W1 _ (by rw [hW1_len]; omega), hW1_o0]
  have hW5_o1 : W5[o1.2]? = some (v 1) := by
    rw [← hW5, nandGates_getElem?_of_lt o4.1 W4 _ (by rw [hW4_len]; omega),
        ← hW4, nandGates_getElem?_of_lt o3.1 W3 _ (by rw [hW3_len]; omega),
        ← hW3, nandGates_getElem?_of_lt o2.1 W2 _ (by rw [hW2_len]; omega), hW2_o1]
  have hW5_o2 : W5[o2.2]? = some (v 2) := by
    rw [← hW5, nandGates_getElem?_of_lt o4.1 W4 _ (by rw [hW4_len]; omega),
        ← hW4, nandGates_getElem?_of_lt o3.1 W3 _ (by rw [hW3_len]; omega), hW3_o2]
  have hW5_o3 : W5[o3.2]? = some (v 3) := by
    rw [← hW5, nandGates_getElem?_of_lt o4.1 W4 _ (by rw [hW4_len]; omega), hW4_o3]
  have hW5_wx : W5[wx]? = some bx := (hW5_0 wx hwx).trans hW0_wx
  rw [andFive_eval W5 o0.2 o1.2 o2.2 o3.2 o4.2 wx (v 0) (v 1) (v 2) (v 3) (v 4) bx b5
    hW5_len (by omega) (by omega) (by omega) (by omega) hW5_o0 hW5_o1 hW5_o2 hW5_o3 hW5_o4 hW5_wx]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, v, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hh0, hh1⟩, ⟨hh2, hh3⟩⟩, hh4⟩ d
    fin_cases d <;> assumption
  · intro hh
    exact ⟨⟨⟨hh 0, hh 1⟩, ⟨hh 2, hh 3⟩⟩, hh 4⟩

private lemma fits_cube_empty (n r : ℕ) (hn : 10 ≤ n) (hr : r + r ≤ n) (x : List Bool)
    (hx_fit : fitsBudget r ((r + 1) * n ^ 3) x) :
    let m := (n - r) / 5
    let allOn := fun (a : List Bool) =>
      ∀ d : Fin 5, ∃ k < m, a[d.val * m + k]? = some true
    let T0 : List Bool := List.ofFn (fun j : Fin (2 ^ n) =>
      let a := toBits n j.val
      decide (allOn a) && bitOf x (a.drop (n - r)))
    fitsBudget n ((n + 1) ^ 4) T0 := by
  intro m allOn T0
  obtain ⟨cx, hcx_len, hcx_eval⟩ := hx_fit
  set wr := 4 * (r + 1)
  set wn := 4 * (n + 1)
  have hbitT0 : ∀ a : List Bool, a.length = n →
      bitOf T0 a = (decide (allOn a) && bitOf x (a.drop (n - r))) := by
    intro a ha
    have hlt : fromBits a < 2 ^ n := by rw [← ha]; exact fromBits_lt a
    have hlenT0 : T0.length = 2 ^ n := by simp [T0]
    change T0[fromBits a]?.getD false = _
    rw [List.getElem?_eq_getElem (by rw [hlenT0]; exact hlt), Option.getD_some]
    simp only [T0, List.getElem_ofFn]
    have htb : toBits n (fromBits a) = a := by rw [← ha]; exact toBits_fromBits a
    rw [htb]
  by_cases hdiv : cx.length % (2 * wr) = 0
  · set gsx := decodeGates wr cx
    have hgsx_len : gsx.length ≤ n ^ 3 / 8 := by
      have h1 : gsx.length = cx.length / (2 * wr) := by simp [gsx, decodeGates]
      rw [h1]
      have h2 : cx.length ≤ (r + 1) * n ^ 3 := hcx_len
      have h3 : 2 * wr = 8 * (r + 1) := by dsimp [wr]; omega
      rw [h3]
      have h4 : (r + 1) * n ^ 3 / (8 * (r + 1)) = n ^ 3 / 8 := by
        rw [Nat.mul_comm 8 (r + 1), Nat.mul_div_mul_left _ _ (Nat.succ_pos r)]
      exact (Nat.div_le_div_right h2).trans_eq h4
    let gsx' := gsx.map (fun p => (liftXWire n r gsx.length p.1, liftXWire n r gsx.length p.2))
    let wx : ℕ :=
      if 0 < gsx.length then n + 2 + (gsx.length - 1)
      else if r = 0 then 1
      else n + 1
    let b0 := n + 2 + gsx'.length
    let allGs : List (ℕ × ℕ) := gsx' ++ fiveOrAndGates b0 m wx
    have h0b : b0 = n + 2 + gsx.length := by simp [b0, gsx']
    have hglen : allGs.length = gsx.length + 15 * m + 10 := by
      simp only [allGs, List.length_append, gsx', List.length_map, length_fiveOrAndGates]
      omega
    have hm5 : 5 * m ≤ n - r := Nat.mul_div_le (n - r) 5
    have htotal_bits : (encodeGates wn allGs).length ≤ (n + 1) ^ 4 := by
      rw [length_encodeGates, hglen]
      have h1 : 8 * (gsx.length + 15 * m + 10) ≤ n ^ 3 + 24 * n + 80 := by omega
      have h2 : n ^ 3 + 24 * n + 80 ≤ (n + 1) ^ 3 := by nlinarith
      have h3 : 2 * wn * (gsx.length + 15 * m + 10) =
          (n + 1) * (8 * (gsx.length + 15 * m + 10)) := by dsimp [wn]; ring
      rw [h3, pow_succ']
      exact Nat.mul_le_mul_left (n + 1) (le_trans h1 h2)
    have hwire_lt_pow : b0 + 15 * m + 10 < 2 ^ wn := by
      have hpow : (n + 1) ^ 4 ≤ 2 ^ wn := pow_four_le_two_pow_four n
      have hgs_le : gsx.length ≤ n ^ 3 := le_trans hgsx_len (Nat.div_le_self _ _)
      have hm_le : m ≤ n := by omega
      have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      have hsq : 16 * n + 12 < 3 * n ^ 2 + 3 * n + 1 := by nlinarith
      have hstep1 : b0 + 15 * m + 10 < (n + 1) ^ 3 := by rw [h0b, hcube]; omega
      have hstep2 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hwx_lt : wx < b0 := by dsimp [wx]; rw [h0b]; split_ifs <;> omega
    have hallGs_bound : ∀ p ∈ allGs, p.1 < 2 ^ wn ∧ p.2 < 2 ^ wn := by
      intro p hp
      simp only [allGs, List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [gsx', List.mem_map] at hp
        rcases hp with ⟨q, _, rfl⟩
        constructor <;> (unfold liftXWire; split_ifs <;> omega)
      · have := fiveOrAndGates_bound b0 m wx (by omega) hwx_lt p hp
        omega
    refine ⟨encodeGates wn allGs, htotal_bits, ?_⟩
    intro a ha
    rw [evalCircuit_encodeGates n allGs hallGs_bound a ha, hbitT0 a ha]
    simp only [allGs, nandGates_append]
    set W0 := nandGates gsx' (false :: true :: a)
    have hW0_len : W0.length = b0 := by rw [length_nandGates]; simp [ha, b0]
    have hW0_0 : W0[0]? = some false :=
      nandGates_getElem?_of_lt gsx' (false :: true :: a) 0 (by simp)
    have hW0_a : ∀ idx < 5 * m, W0[idx + 2]? = a[idx]? := by
      intro idx hidx
      rw [nandGates_getElem?_of_lt gsx' (false :: true :: a) (idx + 2) (by simp [ha]; omega)]
      rfl
    have hW0_wx : W0[wx]? = some (bitOf x (a.drop (n - r))) := by
      have hadrop_len : (a.drop (n - r)).length = r := by simp [ha]; omega
      have hcx_val : bitOf x (a.drop (n - r)) =
          (nandGates gsx (false :: true :: a.drop (n - r))).getLastD false := by
        rw [← hcx_eval (a.drop (n - r)) hadrop_len,
          evalCircuit_eq_nandGates cx _ (by rw [hadrop_len]; exact hdiv)]
        simp [gsx, wr, hadrop_len]
      rw [hcx_val]
      have hlift := nandGates_liftX n r gsx.length (by omega) gsx (le_refl _) a ha
      dsimp only [W0, gsx']
      rw [hlift]
      dsimp only [wx]
      split_ifs with hpos hr0
      · rw [List.getElem?_append_right (by simp [ha])]
        have hsub : n + 2 + (gsx.length - 1) - (false :: true :: a).length = gsx.length - 1 := by
          simp [ha]
        rw [hsub, List.getElem?_drop]
        have htot : (nandGates gsx (false :: true :: a.drop (n - r))).length = r + 2 + gsx.length := by
          rw [length_nandGates]; simp [hadrop_len]
        have hidx : r + 2 + (gsx.length - 1) = (nandGates gsx (false :: true :: a.drop (n - r))).length - 1 := by
          omega
        rw [hidx, getLastD_eq_getLast?_getD, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · have hnil : gsx = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hdrop0 : a.drop (n - r) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil, hdrop0]
        rfl
      · have hnil : gsx = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil]
        rw [List.getElem?_append_left (by simp [ha])]
        have h1 : (false :: true :: a)[n + 1]? = some (a[n - 1]'(by omega)) := by
          have : n + 1 = (n - 1) + 2 := by omega
          rw [this]
          simp [List.getElem?_eq_getElem (by omega : n - 1 < a.length)]
        rw [h1]
        simp only [nandGates, List.foldl_nil, getLastD_eq_getLast?_getD]
        have hne : a.drop (n - r) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [ha] at this; omega
        cases hd : a.drop (n - r) with
        | nil => exact absurd hd hne
        | cons z zs =>
          have hlast : (false :: true :: z :: zs).getLast? = (a.drop (n - r)).getLast? := by
            rw [hd]; simp
          rw [hlast, List.getLast?_eq_getElem?, List.getElem?_drop]
          have hidx : n - r + ((a.drop (n - r)).length - 1) = n - 1 := by rw [hadrop_len]; omega
          rw [hidx, List.getElem?_eq_getElem (by omega : n - 1 < a.length), Option.getD_some]
    exact fiveOrAndGates_eval b0 m wx W0 a _ hW0_len (by omega) hwx_lt hW0_0 hW0_wx hW0_a
  · refine ⟨[false], by simp only [List.length_singleton]; exact Nat.one_le_pow 4 (n + 1) (by omega), ?_⟩
    intro a ha
    have h1 : ([false] : List Bool).length % (2 * (4 * (a.length + 1))) ≠ 0 := by
      rw [List.length_singleton, Nat.mod_eq_of_lt (by omega)]
      decide
    have h2 : cx.length % (2 * (4 * ((a.drop (n - r)).length + 1))) ≠ 0 := by
      have : (a.drop (n - r)).length = r := by simp [ha]; omega
      rw [this]; exact hdiv
    rw [hbitT0 a ha, ← hcx_eval (a.drop (n - r)) (by simp [ha]; omega)]
    simp only [evalCircuit, h1, h2, ↓reduceIte, Bool.and_false]

/- ### Part 4: Control-block permutations and edge-characterization lemmas -/

private def ctrlIdx (m : ℕ) (c : Fin 5 → Fin m) (d : Fin 5) : ℕ :=
  d.val * m + (c d).val

private lemma ctrlIdx_lt {n r m : ℕ} (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) (d : Fin 5) :
    ctrlIdx m c d < n - r := by
  unfold ctrlIdx
  have hd : d.val ≤ 4 := by omega
  have hc : (c d).val < m := (c d).isLt
  nlinarith

private lemma ctrlIdx_div {m : ℕ} (c : Fin 5 → Fin m) (d : Fin 5) :
    ctrlIdx m c d / m = d.val := by
  unfold ctrlIdx
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by have := (c d).isLt; omega)
  rw [Nat.mul_comm d.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (c d).isLt, add_zero]

private lemma ctrlIdx_inj {m : ℕ} (c : Fin 5 → Fin m) : Function.Injective (ctrlIdx m c) := by
  intro d₁ d₂ h
  have hdiv := congrArg (· / m) h
  rw [ctrlIdx_div, ctrlIdx_div] at hdiv
  exact Fin.ext hdiv

private lemma ctrlIdx_distinct_choices {m : ℕ} {c₁ c₂ : Fin 5 → Fin m} (hne : c₁ ≠ c₂) :
    ∃ d : Fin 5, ∀ d' : Fin 5, ctrlIdx m c₁ d ≠ ctrlIdx m c₂ d' := by
  have hex : ∃ d : Fin 5, c₁ d ≠ c₂ d := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, fun d' heq => ?_⟩
  have hdiv := congrArg (· / m) heq
  rw [ctrlIdx_div, ctrlIdx_div] at hdiv
  have hdd' : d = d' := Fin.ext hdiv
  subst hdd'
  simp only [ctrlIdx, add_right_inj] at heq
  exact hd (Fin.ext heq)

private noncomputable def buildPerm {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r)
    (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) : Equiv.Perm (Fin n) :=
  let ctrl : Fin 5 → Fin n := fun d => ⟨ctrlIdx m c d, by have := ctrlIdx_lt hm5 c d; omega⟩
  have hctrl_inj : Function.Injective ctrl := fun d₁ d₂ h =>
    ctrlIdx_inj c (congrArg Fin.val h)
  let Chosen : Finset (Fin n) := Finset.univ.image ctrl
  let High : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < n - r)
  let Top : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < n - r - 5)
  let RestHigh : Finset (Fin n) := High \ Chosen
  have hChosen_sub : Chosen ⊆ High := by
    intro k hk
    simp only [Chosen, Finset.mem_image, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨d, rfl⟩
    simp only [High, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ctrlIdx_lt hm5 c d
  have hChosen_card : Chosen.card = 5 := by
    rw [Finset.card_image_of_injective _ hctrl_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_lt : ∀ t ≤ n, (Finset.univ.filter (fun k : Fin n => k.val < t)).card = t := by
    intro t ht
    let f : Fin t → {k : Fin n // k ∈ Finset.univ.filter (fun k : Fin n => k.val < t)} :=
      fun j => ⟨⟨j.val, by omega⟩, by simp [j.isLt]⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => Fin.ext (by simpa [f] using congrArg (fun x => x.val.val) h), ?_⟩
      rintro ⟨⟨k, hk⟩, hmem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨⟨k, hmem⟩, rfl⟩
    have hcard := Fintype.card_of_bijective hf
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  have hTop_card : Top.card = n - r - 5 := hcard_lt (n - r - 5) (by omega)
  have hHigh_card : High.card = n - r := hcard_lt (n - r) (by omega)
  have hRest_card : RestHigh.card = n - r - 5 := by
    rw [Finset.card_sdiff_of_subset hChosen_sub, hHigh_card, hChosen_card]
  let eTop : {k : Fin n // k ∈ Top} ≃ {k : Fin n // k ∈ RestHigh} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hTop_card, hRest_card])
  { toFun := fun k =>
      if h1 : k.val < n - r - 5 then (eTop ⟨k, by simp [Top, h1]⟩).val
      else if h2 : k.val < n - r then ctrl ⟨k.val - (n - r - 5), by omega⟩
      else k
    invFun := fun k =>
      if h1 : k.val < n - r then
        if h2 : k ∈ Chosen then ⟨n - r - 5 + k.val / m, by
          simp only [Chosen, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with ⟨d, rfl⟩
          change n - r - 5 + ctrlIdx m c d / m < n
          rw [ctrlIdx_div]
          omega⟩
        else (eTop.symm ⟨k, by simp [RestHigh, High, h1, h2]⟩).val
      else k
    left_inv := fun k => by
      dsimp only
      by_cases h1 : k.val < n - r - 5
      · rw [dif_pos h1]
        have hmem : (eTop ⟨k, by simp [Top, h1]⟩).val ∈ RestHigh := (eTop _).property
        simp only [RestHigh, Finset.mem_sdiff, High, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        rw [dif_pos hmem.1, dif_neg hmem.2]
        exact congrArg Subtype.val (eTop.symm_apply_apply ⟨k, by simp [Top, h1]⟩)
      · rw [dif_neg h1]
        by_cases h2 : k.val < n - r
        · rw [dif_pos h2]
          have hlt : (ctrl ⟨k.val - (n - r - 5), by omega⟩).val < n - r := ctrlIdx_lt hm5 c _
          have hch : ctrl ⟨k.val - (n - r - 5), by omega⟩ ∈ Chosen :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [dif_pos hlt, dif_pos hch]
          apply Fin.ext
          change n - r - 5 + ctrlIdx m c ⟨k.val - (n - r - 5), by omega⟩ / m = k.val
          rw [ctrlIdx_div]
          dsimp
          omega
        · rw [dif_neg h2, dif_neg h2]
    right_inv := fun k => by
      dsimp only
      by_cases h1 : k.val < n - r
      · rw [dif_pos h1]
        by_cases h2 : k ∈ Chosen
        · rw [dif_pos h2]
          have hch : k ∈ Chosen := h2
          simp only [Chosen, Finset.mem_image, Finset.mem_univ, true_and] at hch
          rcases hch with ⟨d, rfl⟩
          have hdiv : (ctrl d).val / m = d.val := ctrlIdx_div c d
          have hnot1 : ¬ (n - r - 5 + (ctrl d).val / m < n - r - 5) := by omega
          have hlt2 : n - r - 5 + (ctrl d).val / m < n - r := by rw [hdiv]; omega
          rw [dif_neg hnot1, dif_pos hlt2]
          apply Fin.ext
          change ctrlIdx m c ⟨n - r - 5 + (ctrl d).val / m - (n - r - 5), _⟩ = ctrlIdx m c d
          have hd_eq : (⟨n - r - 5 + (ctrl d).val / m - (n - r - 5), by rw [hdiv]; omega⟩ : Fin 5) = d := by
            apply Fin.ext; dsimp; rw [hdiv]; omega
          rw [hd_eq]
        · rw [dif_neg h2]
          have hmem : (eTop.symm ⟨k, by simp [RestHigh, High, h1, h2]⟩).val ∈ Top :=
            (eTop.symm _).property
          simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [dif_pos hmem]
          exact congrArg Subtype.val (eTop.apply_symm_apply ⟨k, by simp [RestHigh, High, h1, h2]⟩)
      · rw [dif_neg h1]
        have hnot1 : ¬ (k.val < n - r - 5) := by omega
        rw [dif_neg hnot1, dif_neg h1] }

private lemma buildPerm_low {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r)
    (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) (k : Fin n) (hk : n - r ≤ k.val) :
    buildPerm hr h5 hm5 c k = k := by
  simp only [buildPerm, Equiv.coe_fn_mk, dif_neg (by omega : ¬ k.val < n - r - 5),
    dif_neg (by omega : ¬ k.val < n - r)]

private lemma buildPerm_mid {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r)
    (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) (d : Fin 5) :
    (buildPerm hr h5 hm5 c ⟨n - r - 5 + d.val, by omega⟩).val = ctrlIdx m c d := by
  simp only [buildPerm, Equiv.coe_fn_mk,
    dif_neg (by omega : ¬ n - r - 5 + d.val < n - r - 5),
    dif_pos (by omega : n - r - 5 + d.val < n - r)]
  have hd : (⟨n - r - 5 + d.val - (n - r - 5), by omega⟩ : Fin 5) = d := by
    apply Fin.ext; dsimp; omega
  exact congrArg (ctrlIdx m c) hd

private lemma buildPerm_top {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r)
    (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) (k : Fin n) (hk : k.val < n - r - 5) :
    (buildPerm hr h5 hm5 c k).val < n - r ∧
    ∀ d : Fin 5, (buildPerm hr h5 hm5 c k).val ≠ ctrlIdx m c d := by
  simp only [buildPerm, Equiv.coe_fn_mk, dif_pos hk]
  have hprop : ∀ (s : {x : Fin n // x ∈ Finset.univ.filter (fun k : Fin n => k.val < n - r) \
      Finset.univ.image (fun d : Fin 5 => (⟨ctrlIdx m c d, by have := ctrlIdx_lt hm5 c d; omega⟩ : Fin n))}),
      s.val.val < n - r ∧ ∀ d : Fin 5, s.val.val ≠ ctrlIdx m c d := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists] at hx
    exact ⟨hx.1, fun d heq => hx.2 d (Fin.ext heq.symm)⟩
  exact hprop _

private lemma buildPerm_symm_rest {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r)
    (hm5 : 5 * m ≤ n - r) (c : Fin 5 → Fin m) (k : Fin n)
    (hk : k.val < n - r) (hnot : ∀ d : Fin 5, k.val ≠ ctrlIdx m c d) :
    ((buildPerm hr h5 hm5 c).symm k).val < n - r - 5 := by
  by_contra hge
  push Not at hge
  set π := buildPerm hr h5 hm5 c
  set p := π.symm k
  have hp : π p = k := π.apply_symm_apply k
  by_cases hlt : p.val < n - r
  · let d : Fin 5 := ⟨p.val - (n - r - 5), by omega⟩
    have hp_eq : p = ⟨n - r - 5 + d.val, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    have hmid := buildPerm_mid hr h5 hm5 c d
    rw [← hp_eq] at hmid
    have : k.val = ctrlIdx m c d := by rw [← hp]; exact hmid
    exact hnot d this
  · have hlow := buildPerm_low hr h5 hm5 c p (by omega)
    rw [hp] at hlow
    have : k.val = p.val := congrArg Fin.val hlow
    omega

private def isActive (n r m : ℕ) (c : Fin 5 → Fin m) (a : List Bool) : Prop :=
  (∀ d : Fin 5, a[ctrlIdx m c d]? = some true) ∧
  (∀ k < n - r, (∀ d : Fin 5, k ≠ ctrlIdx m c d) → a[k]? = some false)

private lemma isActive_disjoint {n r m : ℕ} (hm5 : 5 * m ≤ n - r)
    {c₁ c₂ : Fin 5 → Fin m} (hne : c₁ ≠ c₂) {a : List Bool}
    (h1 : isActive n r m c₁ a) (h2 : isActive n r m c₂ a) : False := by
  obtain ⟨d, hd⟩ := ctrlIdx_distinct_choices hne
  have ht := h1.1 d
  have hf := h2.2 (ctrlIdx m c₁ d) (ctrlIdx_lt hm5 c₁ d) hd
  rw [ht] at hf
  cases hf

private lemma permuteList_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (a : List Bool)
    (ha : a.length = n) (k : Fin n) :
    (permuteList π.symm a ha)[(π k).val]'(by rw [length_permuteList]; exact (π k).isLt) =
      a[k.val]'(by rw [ha]; exact k.isLt) := by
  simp [permuteList]

private lemma toBits_split_high_low {n r : ℕ} (hr : r ≤ n) (j : ℕ) (hj : j < 2 ^ n) :
    let a := toBits n j
    fromBits (a.drop (n - r)) = j % 2 ^ r ∧
    fromBits (a.take (n - r)) = j / 2 ^ r := by
  intro a
  have ha : a.length = n := length_toBits n j
  have hsplit : a = a.take (n - r) ++ a.drop (n - r) := (List.take_append_drop (n - r) a).symm
  have hlen_d : (a.drop (n - r)).length = r := by simp [ha]; omega
  have hval : fromBits (a.take (n - r)) * 2 ^ r + fromBits (a.drop (n - r)) = j := by
    have hf : fromBits a = j := fromBits_toBits n j hj
    rw [hsplit, fromBits_append, hlen_d] at hf
    exact hf
  have hrem_lt : fromBits (a.drop (n - r)) < 2 ^ r := by
    simpa [hlen_d] using fromBits_lt (a.drop (n - r))
  constructor
  · rw [← hval, Nat.mul_comm _ (2 ^ r), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  · rw [← hval, Nat.mul_comm _ (2 ^ r), Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hrem_lt, add_zero]

private lemma toBits_split_top_mid {n r : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r) (j : ℕ) (hj : j < 2 ^ n) :
    let a := toBits n j
    fromBits (a.take (n - r - 5)) * 32 +
      fromBits ((a.drop (n - r - 5)).take 5) = j / 2 ^ r := by
  intro a
  have ha : a.length = n := length_toBits n j
  have hdiv := (toBits_split_high_low hr j hj).2
  have hcat : a.take (n - r) = a.take (n - r - 5) ++ (a.drop (n - r - 5)).take 5 := by
    apply List.ext_getElem
    · simp [ha]; omega
    · intro k hk1 _
      by_cases hk : k < n - r - 5
      · rw [List.getElem_append_left (by simp [ha]; omega)]; simp
      · rw [List.getElem_append_right (by simp [ha]; omega)]
        simp only [List.getElem_take, List.getElem_drop]
        congr 1
        simp only [List.length_take, ha]
        omega
  have hmid_len : ((a.drop (n - r - 5)).take 5).length = 5 := by simp [ha]; omega
  rw [← hdiv, hcat, fromBits_append, hmid_len]
  rfl

private lemma perm_drop_eq {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r) (hm5 : 5 * m ≤ n - r)
    (c : Fin 5 → Fin m) (a : List Bool) (ha : a.length = n) :
    (permuteList (buildPerm hr h5 hm5 c).symm a ha).drop (n - r) = a.drop (n - r) := by
  apply List.ext_getElem
  · simp [length_permuteList, ha]
  · intro k hk1 _
    rw [List.getElem_drop, List.getElem_drop]
    have hidx : n - r + k < n := by simp only [List.length_drop, length_permuteList] at hk1; omega
    have hlow := buildPerm_low hr h5 hm5 c ⟨n - r + k, hidx⟩ (by dsimp; omega)
    have hsymm : (buildPerm hr h5 hm5 c).symm ⟨n - r + k, hidx⟩ = ⟨n - r + k, hidx⟩ := by
      rw [Equiv.symm_apply_eq]; exact hlow.symm
    simp [permuteList, hsymm]

private lemma perm_pad_all_false {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r) (hm5 : 5 * m ≤ n - r)
    (hm_pos : 0 < m) (c : Fin 5 → Fin m) (j : ℕ) (hj : j < 2 ^ n) (hpad : j < 31 * 2 ^ r) :
    let a := toBits n j
    let a' := permuteList (buildPerm hr h5 hm5 c).symm a (length_toBits n j)
    ∃ d : Fin 5, ∀ k < m, a'[d.val * m + k]? = some false := by
  intro a a'
  set π := buildPerm hr h5 hm5 c
  have ha : a.length = n := length_toBits n j
  have ha' : a'.length = n := length_permuteList π.symm a ha
  have htm : fromBits (a.take (n - r - 5)) * 32 + fromBits ((a.drop (n - r - 5)).take 5) = j / 2 ^ r :=
    toBits_split_top_mid hr h5 j hj
  have hdiv_lt : j / 2 ^ r < 31 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hpad
  have htop0 : fromBits (a.take (n - r - 5)) = 0 := by omega
  have hmid_lt31 : fromBits ((a.drop (n - r - 5)).take 5) < 31 := by omega
  have htop_all_f := (fromBits_eq_zero_iff (a.take (n - r - 5))).mp htop0
  have hlen5 : ((a.drop (n - r - 5)).take 5).length = 5 := by simp [ha]; omega
  have hnot_all_t : ¬ ∀ k (hk : k < ((a.drop (n - r - 5)).take 5).length),
      ((a.drop (n - r - 5)).take 5)[k] = true := by
    intro hall
    have hmax := (fromBits_eq_max_iff _).mpr hall
    rw [hlen5] at hmax; omega
  push Not at hnot_all_t
  obtain ⟨d0, hd0_lt, hd0_f⟩ := hnot_all_t
  let d : Fin 5 := ⟨d0, by omega⟩
  have hd_false : a[n - r - 5 + d.val]'(by omega) = false := by
    have h := hd0_f
    simp only [List.getElem_take, List.getElem_drop] at h
    exact Bool.eq_false_iff.mpr h
  refine ⟨d, fun k hk => ?_⟩
  have hk_lt : d.val * m + k < n - r := by
    have hd4 : d.val ≤ 4 := by omega
    nlinarith
  rw [List.getElem?_eq_getElem (by rw [ha']; omega)]
  by_cases hkc : d.val * m + k = ctrlIdx m c d
  · have hmid := buildPerm_mid hr h5 hm5 c d
    have hval := permuteList_symm_apply π a ha ⟨n - r - 5 + d.val, by omega⟩
    have hidx_eq : (π ⟨n - r - 5 + d.val, by omega⟩).val = d.val * m + k := by
      rw [hmid, ← hkc]
    have hget : a'[d.val * m + k]'(by rw [ha']; omega) = a[n - r - 5 + d.val]'(by omega) := by
      simpa [a', π, hidx_eq] using hval
    rw [hget, hd_false]
  · have hnot_any : ∀ d' : Fin 5, d.val * m + k ≠ ctrlIdx m c d' := by
      intro d' heq
      have hdiv_e := congrArg (· / m) heq
      rw [ctrlIdx_div] at hdiv_e
      have hdiv_l : (d.val * m + k) / m = d.val := by
        rw [Nat.mul_comm d.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hk, add_zero]
      rw [hdiv_l] at hdiv_e
      have : d = d' := Fin.ext hdiv_e
      subst this; exact hkc heq
    have hsymm_lt := buildPerm_symm_rest hr h5 hm5 c ⟨d.val * m + k, by omega⟩ hk_lt hnot_any
    have ha_f : a[(π.symm ⟨d.val * m + k, by omega⟩).val]'(by rw [ha]; exact (π.symm _).isLt) = false := by
      have := htop_all_f (π.symm ⟨d.val * m + k, by omega⟩).val (by simp [ha]; omega)
      simpa using this
    simp [a', π, permuteList, ha_f]

private lemma perm_mid_isActive {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r) (hm5 : 5 * m ≤ n - r)
    (c : Fin 5 → Fin m) (j : ℕ) (hj : j < 2 ^ n)
    (hlo : 31 * 2 ^ r ≤ j) (hhi : j < 32 * 2 ^ r) :
    let a := toBits n j
    let a' := permuteList (buildPerm hr h5 hm5 c).symm a (length_toBits n j)
    isActive n r m c a' := by
  intro a a'
  set π := buildPerm hr h5 hm5 c
  have ha : a.length = n := length_toBits n j
  have ha' : a'.length = n := length_permuteList π.symm a ha
  have htm : fromBits (a.take (n - r - 5)) * 32 + fromBits ((a.drop (n - r - 5)).take 5) = j / 2 ^ r :=
    toBits_split_top_mid hr h5 j hj
  have hdiv_eq : j / 2 ^ r = 31 := by
    have h1 : 31 ≤ j / 2 ^ r := (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
    have h2 : j / 2 ^ r < 32 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi
    omega
  have hmid_lt : fromBits ((a.drop (n - r - 5)).take 5) < 32 := by
    have hlen5 : ((a.drop (n - r - 5)).take 5).length = 5 := by simp [ha]; omega
    have := fromBits_lt ((a.drop (n - r - 5)).take 5)
    simpa [hlen5] using this
  have htop0 : fromBits (a.take (n - r - 5)) = 0 := by omega
  have hmid31 : fromBits ((a.drop (n - r - 5)).take 5) = 31 := by omega
  have htop_all_f := (fromBits_eq_zero_iff (a.take (n - r - 5))).mp htop0
  have hmid_all_t : ∀ k (hk : k < ((a.drop (n - r - 5)).take 5).length),
      ((a.drop (n - r - 5)).take 5)[k] = true := by
    apply (fromBits_eq_max_iff _).mp
    have hlen5 : ((a.drop (n - r - 5)).take 5).length = 5 := by simp [ha]; omega
    rw [hlen5, hmid31]
    rfl
  constructor
  · intro d
    have hlt := ctrlIdx_lt hm5 c d
    rw [List.getElem?_eq_getElem (by rw [ha']; omega)]
    have hmid := buildPerm_mid hr h5 hm5 c d
    have hval := permuteList_symm_apply π a ha ⟨n - r - 5 + d.val, by omega⟩
    have ha_t : a[n - r - 5 + d.val]'(by omega) = true := by
      have h := hmid_all_t d.val (by simp [ha]; omega)
      simpa using h
    have hget : a'[ctrlIdx m c d]'(by rw [ha']; omega) = true := by
      have h1 : a'[(π ⟨n - r - 5 + d.val, by omega⟩).val]'(by rw [ha']; exact (π _).isLt) = true := by
        rw [← ha_t]; exact hval
      have hidx : (π ⟨n - r - 5 + d.val, by omega⟩).val = ctrlIdx m c d := hmid
      simpa [hidx] using h1
    rw [hget]
  · intro k hk hnot
    rw [List.getElem?_eq_getElem (by rw [ha']; omega)]
    have hsymm_lt := buildPerm_symm_rest hr h5 hm5 c ⟨k, by omega⟩ hk hnot
    have ha_f : a[(π.symm ⟨k, by omega⟩).val]'(by rw [ha]; exact (π.symm _).isLt) = false := by
      have := htop_all_f (π.symm ⟨k, by omega⟩).val (by simp [ha]; omega)
      simpa using this
    simp [a', π, permuteList, ha_f]

private lemma perm_tail_not_active {n r m : ℕ} (hr : r ≤ n) (h5 : 5 ≤ n - r) (hm5 : 5 * m ≤ n - r)
    (c : Fin 5 → Fin m) (j : ℕ) (hj : j < 2 ^ n) (htail : 32 * 2 ^ r ≤ j) :
    let a := toBits n j
    let a' := permuteList (buildPerm hr h5 hm5 c).symm a (length_toBits n j)
    ¬ isActive n r m c a' := by
  intro a a' hact
  set π := buildPerm hr h5 hm5 c
  have ha : a.length = n := length_toBits n j
  have ha' : a'.length = n := length_permuteList π.symm a ha
  have htm : fromBits (a.take (n - r - 5)) * 32 + fromBits ((a.drop (n - r - 5)).take 5) = j / 2 ^ r :=
    toBits_split_top_mid hr h5 j hj
  have hdiv_ge : 32 ≤ j / 2 ^ r := (Nat.le_div_iff_mul_le (by positivity)).mpr htail
  have hmid_lt : fromBits ((a.drop (n - r - 5)).take 5) < 32 := by
    have hlen5 : ((a.drop (n - r - 5)).take 5).length = 5 := by simp [ha]; omega
    have := fromBits_lt ((a.drop (n - r - 5)).take 5)
    simpa [hlen5] using this
  have htop_ne : fromBits (a.take (n - r - 5)) ≠ 0 := by omega
  have hex_top : ∃ k, ∃ (hk : k < n - r - 5), a[k]'(by omega) = true := by
    by_contra h
    push Not at h
    apply htop_ne
    apply (fromBits_eq_zero_iff _).mpr
    intro k hk
    have hk' : k < n - r - 5 := by simp [ha] at hk; omega
    simp only [List.getElem_take]
    exact Bool.eq_false_iff.mpr (h k hk')
  obtain ⟨k0, hk0, ha_k0⟩ := hex_top
  obtain ⟨hlt_pi, hnot_ctrl⟩ := buildPerm_top hr h5 hm5 c ⟨k0, by omega⟩ hk0
  have hf := hact.2 (π ⟨k0, by omega⟩).val hlt_pi hnot_ctrl
  have hval := permuteList_symm_apply π a ha ⟨k0, by omega⟩
  rw [List.getElem?_eq_getElem (by rw [ha']; exact (π _).isLt), hval, ha_k0] at hf
  cases hf

end CubeEdits

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2.H1 := by
  classical
  refine ⟨4000000, ?_⟩
  intro n r hn hr x y hxlen hylen hxy hxfit
  set b := (n + 1) ^ 4
  set m := (n - r) / 5
  have hrle : r ≤ n := by omega
  have h5 : 5 ≤ n - r := by omega
  have hm5 : 5 * m ≤ n - r := Nat.mul_div_le (n - r) 5
  have hm_ge : 400000 ≤ m := by omega
  have hcard_le : 2 * b + 1 ≤ m ^ 5 := by
    have hn1 : n + 1 ≤ 20 * m := by omega
    have hpow4 : (n + 1) ^ 4 ≤ (20 * m) ^ 4 := Nat.pow_le_pow_left hn1 4
    have h20 : (20 * m) ^ 4 = 160000 * m ^ 4 := by ring
    have hpow5 : m ^ 5 = m * m ^ 4 := by rw [pow_succ']
    have hm4_pos : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    have hmul : 400000 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right (m ^ 4) hm_ge
    dsimp only [b]
    nlinarith
  let eChoice : (Fin 5 → Fin m) ≃ Fin (m ^ 5) :=
    (Fintype.equivFin (Fin 5 → Fin m)).trans
      (Fin.castOrderIso (by simp)).toEquiv
  let choice : Fin (2 * b + 1) → (Fin 5 → Fin m) := fun i =>
    eChoice.symm ⟨i.val, lt_of_lt_of_le i.isLt hcard_le⟩
  have hchoice_inj : Function.Injective choice := by
    intro i j h
    have h1 := congrArg Fin.val (eChoice.symm.injective h)
    exact Fin.ext h1
  let allOn : List Bool → Prop := fun a =>
    ∀ d : Fin 5, ∃ k < m, a[d.val * m + k]? = some true
  let cube : Finset (Fin (2 * b + 1)) → List Bool := fun A =>
    List.ofFn (fun j : Fin (2 ^ n) =>
      let a := CubeEdits.toBits n j.val
      if ∃ i ∈ A, CubeEdits.isActive n r m (choice i) a then
        CubeEdits.bitOf y (a.drop (n - r))
      else if allOn a then
        CubeEdits.bitOf x (a.drop (n - r))
      else
        false)
  have hbit_cube : ∀ (A : Finset (Fin (2 * b + 1))) (a : List Bool), a.length = n →
      CubeEdits.bitOf (cube A) a =
        if ∃ i ∈ A, CubeEdits.isActive n r m (choice i) a then
          CubeEdits.bitOf y (a.drop (n - r))
        else if allOn a then
          CubeEdits.bitOf x (a.drop (n - r))
        else
          false := by
    intro A a ha
    have hlt : CubeEdits.fromBits a < 2 ^ n := by rw [← ha]; exact CubeEdits.fromBits_lt a
    have hcl : (cube A).length = 2 ^ n := by simp [cube]
    change (cube A)[CubeEdits.fromBits a]?.getD false = _
    rw [List.getElem?_eq_getElem (by rw [hcl]; exact hlt), Option.getD_some]
    simp only [cube, List.getElem_ofFn]
    have htb : CubeEdits.toBits n (CubeEdits.fromBits a) = a := by
      rw [← ha]; exact CubeEdits.toBits_fromBits a
    rw [htb]
  refine ⟨cube, ?_, ?_, ?_⟩
  · -- Condition 1: distinct subsets produce distinct truth tables
    intro A B hAB
    have hdiff : (∃ i ∈ A, i ∉ B) ∨ (∃ i ∈ B, i ∉ A) := by
      by_contra h
      push Not at h
      exact hAB (Finset.ext fun i => ⟨fun hi => h.1 i hi, fun hi => h.2 i hi⟩)
    have hxy_idx : ∃ l, ∃ hl : l < 2 ^ r, x[l]'(by omega) ≠ y[l]'(by omega) := by
      by_contra h
      push Not at h
      apply hxy
      apply List.ext_getElem (by omega)
      intro l hl _
      exact h l (by omega)
    obtain ⟨l, hl, hxy_l⟩ := hxy_idx
    have mkWitness : ∀ (i : Fin (2 * b + 1)),
        ∃ a : List Bool, a.length = n ∧
          CubeEdits.isActive n r m (choice i) a ∧
          allOn a ∧
          CubeEdits.bitOf x (a.drop (n - r)) = x[l]'(by omega) ∧
          CubeEdits.bitOf y (a.drop (n - r)) = y[l]'(by omega) := by
      intro i
      let a : List Bool := List.ofFn (fun k : Fin n =>
        if hk : k.val < n - r then
          decide (∃ d : Fin 5, k.val = CubeEdits.ctrlIdx m (choice i) d)
        else
          (CubeEdits.toBits r l)[k.val - (n - r)]'(by rw [CubeEdits.length_toBits]; omega))
      have hal : a.length = n := by simp [a]
      have hadrop : a.drop (n - r) = CubeEdits.toBits r l := by
        apply List.ext_getElem
        · simp [a, CubeEdits.length_toBits]; omega
        · intro k hk1 hk2
          rw [List.getElem_drop]
          simp only [a, List.getElem_ofFn]
          have hnot : ¬ (n - r + k < n - r) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hact : CubeEdits.isActive n r m (choice i) a := by
        constructor
        · intro d
          have hlt := CubeEdits.ctrlIdx_lt hm5 (choice i) d
          rw [List.getElem?_eq_getElem (by rw [hal]; omega)]
          simp only [a, List.getElem_ofFn, hlt, ↓reduceDIte, Option.some.injEq, decide_eq_true_eq]
          exact ⟨d, rfl⟩
        · intro k hk hnot
          rw [List.getElem?_eq_getElem (by rw [hal]; omega)]
          simp only [a, List.getElem_ofFn, hk, ↓reduceDIte, Option.some.injEq, decide_eq_false_iff_not,
            not_exists]
          exact hnot
      have hon : allOn a := fun d => ⟨(choice i d).val, (choice i d).isLt, hact.1 d⟩
      have hbx : CubeEdits.bitOf x (a.drop (n - r)) = x[l]'(by omega) := by
        rw [hadrop, CubeEdits.bitOf, CubeEdits.fromBits_toBits r l hl,
            List.getElem?_eq_getElem (by omega)]
        rfl
      have hby : CubeEdits.bitOf y (a.drop (n - r)) = y[l]'(by omega) := by
        rw [hadrop, CubeEdits.bitOf, CubeEdits.fromBits_toBits r l hl,
            List.getElem?_eq_getElem (by omega)]
        rfl
      exact ⟨a, hal, hact, hon, hbx, hby⟩
    rcases hdiff with ⟨i, hiA, hiB⟩ | ⟨i, hiB, hiA⟩
    · obtain ⟨a, hal, hact, hon, hbx, hby⟩ := mkWitness i
      refine ⟨a, hal, ?_⟩
      change CubeEdits.bitOf (cube A) a ≠ CubeEdits.bitOf (cube B) a
      rw [hbit_cube A a hal, hbit_cube B a hal]
      have hA : ∃ j ∈ A, CubeEdits.isActive n r m (choice j) a := ⟨i, hiA, hact⟩
      have hB : ¬ ∃ j ∈ B, CubeEdits.isActive n r m (choice j) a := by
        rintro ⟨j, hjB, hjact⟩
        have hne : choice i ≠ choice j := fun h => hiB (hchoice_inj h ▸ hjB)
        exact CubeEdits.isActive_disjoint hm5 hne hact hjact
      simp only [hA, ↓reduceIte, hB, hon, hbx, hby]
      exact hxy_l.symm
    · obtain ⟨a, hal, hact, hon, hbx, hby⟩ := mkWitness i
      refine ⟨a, hal, ?_⟩
      change CubeEdits.bitOf (cube A) a ≠ CubeEdits.bitOf (cube B) a
      rw [hbit_cube A a hal, hbit_cube B a hal]
      have hB : ∃ j ∈ B, CubeEdits.isActive n r m (choice j) a := ⟨i, hiB, hact⟩
      have hA : ¬ ∃ j ∈ A, CubeEdits.isActive n r m (choice j) a := by
        rintro ⟨j, hjA, hjact⟩
        have hne : choice i ≠ choice j := fun h => hiA (hchoice_inj h ▸ hjA)
        exact CubeEdits.isActive_disjoint hm5 hne hact hjact
      simp only [hA, ↓reduceIte, hB, hon, hbx, hby]
      exact hxy_l
  · -- Condition 2: `ok (cube ∅)`
    have h0 := CubeEdits.fits_cube_empty n r (by omega) hr x hxfit
    have hcube0 : cube ∅ = List.ofFn (fun j : Fin (2 ^ n) =>
        let a := CubeEdits.toBits n j.val
        decide (allOn a) && CubeEdits.bitOf x (a.drop (n - r))) := by
      apply List.ext_getElem (by simp [cube])
      intro j hj1 _
      simp only [cube, List.getElem_ofFn, Finset.notMem_empty, false_and, exists_false, ↓reduceIte]
      by_cases h : allOn (CubeEdits.toBits n j) <;> simp [h]
    change CubeEdits.fitsBudget n b (cube ∅)
    rw [hcube0]
    exact h0
  · -- Condition 3: every edge `A ↦ insert i A` permutes to `(pad ++ x ++ t, pad ++ y ++ t)`
    intro A i hiA
    let π := CubeEdits.buildPerm hrle h5 hm5 (choice i)
    let TA : List Bool := List.ofFn (fun j : Fin (2 ^ n) =>
      CubeEdits.bitOf (cube A)
        (CubeEdits.permuteList π.symm (CubeEdits.toBits n j.val) (CubeEdits.length_toBits n j.val)))
    let TB : List Bool := List.ofFn (fun j : Fin (2 ^ n) =>
      CubeEdits.bitOf (cube (insert i A))
        (CubeEdits.permuteList π.symm (CubeEdits.toBits n j.val) (CubeEdits.length_toBits n j.val)))
    have hbitTA : ∀ (a : List Bool) (ha : a.length = n),
        CubeEdits.bitOf TA a = CubeEdits.bitOf (cube A) (CubeEdits.permuteList π.symm a ha) := by
      intro a ha
      have hlt : CubeEdits.fromBits a < 2 ^ n := by rw [← ha]; exact CubeEdits.fromBits_lt a
      have hlTA : TA.length = 2 ^ n := by simp [TA]
      simp only [CubeEdits.bitOf, List.getElem?_eq_getElem (by rw [hlTA]; exact hlt), Option.getD_some]
      simp only [TA, List.getElem_ofFn]
      have htb : CubeEdits.toBits n (CubeEdits.fromBits a) = a := by
        rw [← ha]; exact CubeEdits.toBits_fromBits a
      congr 1
      apply List.ext_getElem
      · simp [CubeEdits.length_permuteList]
      · intro k hk1 _
        simp only [CubeEdits.permuteList, List.getElem_ofFn]
        congr 1
    have hbitTB : ∀ (a : List Bool) (ha : a.length = n),
        CubeEdits.bitOf TB a = CubeEdits.bitOf (cube (insert i A)) (CubeEdits.permuteList π.symm a ha) := by
      intro a ha
      have hlt : CubeEdits.fromBits a < 2 ^ n := by rw [← ha]; exact CubeEdits.fromBits_lt a
      have hlTB : TB.length = 2 ^ n := by simp [TB]
      simp only [CubeEdits.bitOf, List.getElem?_eq_getElem (by rw [hlTB]; exact hlt), Option.getD_some]
      simp only [TB, List.getElem_ofFn]
      have htb : CubeEdits.toBits n (CubeEdits.fromBits a) = a := by
        rw [← ha]; exact CubeEdits.toBits_fromBits a
      congr 1
      apply List.ext_getElem
      · simp [CubeEdits.length_permuteList]
      · intro k hk1 _
        simp only [CubeEdits.permuteList, List.getElem_ofFn]
        congr 1
    have hbitTA_inv : ∀ (a : List Bool) (ha : a.length = n),
        CubeEdits.bitOf (cube A) a = CubeEdits.bitOf TA (CubeEdits.permuteList π a ha) := by
      intro a ha
      rw [hbitTA (CubeEdits.permuteList π a ha) (CubeEdits.length_permuteList π a ha)]
      congr 1
      apply List.ext_getElem
      · simp [CubeEdits.length_permuteList, ha]
      · intro k hk1 _
        simp [CubeEdits.permuteList]
    have hbitTB_inv : ∀ (a : List Bool) (ha : a.length = n),
        CubeEdits.bitOf (cube (insert i A)) a = CubeEdits.bitOf TB (CubeEdits.permuteList π a ha) := by
      intro a ha
      rw [hbitTB (CubeEdits.permuteList π a ha) (CubeEdits.length_permuteList π a ha)]
      congr 1
      apply List.ext_getElem
      · simp [CubeEdits.length_permuteList, ha]
      · intro k hk1 _
        simp [CubeEdits.permuteList]
    have h16 : 16 * (n + 1) ≤ b := by
      dsimp [b]
      have h2 : 16 ≤ (n + 1) ^ 2 := by nlinarith
      have h3 : 16 * (n + 1) ≤ (n + 1) ^ 3 := by
        rw [pow_succ]; nlinarith
      rw [pow_succ]
      nlinarith
    have hokA : CubeEdits.fitsBudget n b (cube A) ↔ CubeEdits.fitsBudget n b TA :=
      ⟨CubeEdits.fits_perm (by omega) h16 π.symm (cube A) TA hbitTA,
       CubeEdits.fits_perm (by omega) h16 π TA (cube A) hbitTA_inv⟩
    have hokB : CubeEdits.fitsBudget n b (cube (insert i A)) ↔ CubeEdits.fitsBudget n b TB :=
      ⟨CubeEdits.fits_perm (by omega) h16 π.symm (cube (insert i A)) TB hbitTB,
       CubeEdits.fits_perm (by omega) h16 π TB (cube (insert i A)) hbitTB_inv⟩
    let pad := List.replicate (31 * 2 ^ r) false
    let t := TA.drop (32 * 2 ^ r)
    have h32_le : 32 * 2 ^ r ≤ 2 ^ n := by
      have h32 : 32 = 2 ^ 5 := by decide
      rw [h32, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hTA_eq : TA = pad ++ x ++ t := by
      apply List.ext_getElem
      · simp [TA, pad, t, hxlen]; omega
      · intro j hj1 hj2
        have hj : j < 2 ^ n := by simpa [TA] using hj1
        set a := CubeEdits.toBits n j
        have ha : a.length = n := CubeEdits.length_toBits n j
        set a' := CubeEdits.permuteList π.symm a ha
        have ha' : a'.length = n := CubeEdits.length_permuteList π.symm a ha
        have hLHS : TA[j] = CubeEdits.bitOf (cube A) a' := by simp [TA, a', a]
        rw [hLHS, hbit_cube A a' ha']
        by_cases h1 : j < 31 * 2 ^ r
        · obtain ⟨d, hblk_f⟩ := CubeEdits.perm_pad_all_false hrle h5 hm5 (by omega) (choice i) j hj h1
          have hnot_on : ¬ allOn a' := by
            intro hon; obtain ⟨k, hk, hkt⟩ := hon d; rw [hblk_f k hk] at hkt; cases hkt
          have hnot_act : ¬ ∃ i' ∈ A, CubeEdits.isActive n r m (choice i') a' := by
            rintro ⟨i', _, hact'⟩
            have ht := hact'.1 d
            unfold CubeEdits.ctrlIdx at ht
            rw [hblk_f (choice i' d).val (choice i' d).isLt] at ht
            cases ht
          simp only [hnot_act, ↓reduceIte, hnot_on]
          rw [List.getElem_append_left (by simp [pad, hxlen]; omega),
              List.getElem_append_left (by simp [pad]; exact h1)]
          simp [pad]
        · by_cases h2 : j < 32 * 2 ^ r
          · have hact_i := CubeEdits.perm_mid_isActive hrle h5 hm5 (choice i) j hj (by omega) h2
            have hon : allOn a' := fun d => ⟨(choice i d).val, (choice i d).isLt, hact_i.1 d⟩
            have hnot_A : ¬ ∃ i' ∈ A, CubeEdits.isActive n r m (choice i') a' := by
              rintro ⟨i', hi'A, hact'⟩
              have hne : choice i ≠ choice i' := fun h => hiA (hchoice_inj h ▸ hi'A)
              exact CubeEdits.isActive_disjoint hm5 hne hact_i hact'
            have hdrop := CubeEdits.perm_drop_eq hrle h5 hm5 (choice i) a ha
            have hmod := (CubeEdits.toBits_split_high_low hrle j hj).1
            have hrem_eq : j % 2 ^ r = j - 31 * 2 ^ r := by
              have hdiv_eq : j / 2 ^ r = 31 := by
                have hlo' : 31 ≤ j / 2 ^ r := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
                have hhi' : j / 2 ^ r < 32 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h2
                omega
              have := Nat.div_add_mod j (2 ^ r)
              rw [hdiv_eq] at this; omega
            simp only [hnot_A, ↓reduceIte, hon]
            rw [hdrop, CubeEdits.bitOf, hmod, hrem_eq,
                List.getElem?_eq_getElem (by omega : j - 31 * 2 ^ r < x.length), Option.getD_some,
                List.getElem_append_left (by simp [pad, hxlen]; omega),
                List.getElem_append_right (by simp [pad]; omega)]
            simp [pad]
          · rw [List.getElem_append_right (by simp [pad, hxlen]; omega)]
            simp only [t, List.getElem_drop, pad, List.length_append, List.length_replicate, hxlen]
            have hidx : 32 * 2 ^ r + (j - (31 * 2 ^ r + 2 ^ r)) = j := by omega
            simp only [hidx, TA, List.getElem_ofFn, hbit_cube A a' ha', a', a]
    have hTB_eq : TB = pad ++ y ++ t := by
      apply List.ext_getElem
      · simp [TB, pad, t, hylen, TA]; omega
      · intro j hj1 hj2
        have hj : j < 2 ^ n := by simpa [TB] using hj1
        set a := CubeEdits.toBits n j
        have ha : a.length = n := CubeEdits.length_toBits n j
        set a' := CubeEdits.permuteList π.symm a ha
        have ha' : a'.length = n := CubeEdits.length_permuteList π.symm a ha
        have hLHS : TB[j] = CubeEdits.bitOf (cube (insert i A)) a' := by simp [TB, a', a]
        rw [hLHS, hbit_cube (insert i A) a' ha']
        by_cases h1 : j < 31 * 2 ^ r
        · obtain ⟨d, hblk_f⟩ := CubeEdits.perm_pad_all_false hrle h5 hm5 (by omega) (choice i) j hj h1
          have hnot_on : ¬ allOn a' := by
            intro hon; obtain ⟨k, hk, hkt⟩ := hon d; rw [hblk_f k hk] at hkt; cases hkt
          have hnot_act : ¬ ∃ i' ∈ insert i A, CubeEdits.isActive n r m (choice i') a' := by
            rintro ⟨i', _, hact'⟩
            have ht := hact'.1 d
            unfold CubeEdits.ctrlIdx at ht
            rw [hblk_f (choice i' d).val (choice i' d).isLt] at ht
            cases ht
          simp only [hnot_act, ↓reduceIte, hnot_on]
          rw [List.getElem_append_left (by simp [pad, hylen]; omega),
              List.getElem_append_left (by simp [pad]; exact h1)]
          simp [pad]
        · by_cases h2 : j < 32 * 2 ^ r
          · have hact_i := CubeEdits.perm_mid_isActive hrle h5 hm5 (choice i) j hj (by omega) h2
            have hin_ins : ∃ i' ∈ insert i A, CubeEdits.isActive n r m (choice i') a' :=
              ⟨i, Finset.mem_insert_self i A, hact_i⟩
            have hdrop := CubeEdits.perm_drop_eq hrle h5 hm5 (choice i) a ha
            have hmod := (CubeEdits.toBits_split_high_low hrle j hj).1
            have hrem_eq : j % 2 ^ r = j - 31 * 2 ^ r := by
              have hdiv_eq : j / 2 ^ r = 31 := by
                have hlo' : 31 ≤ j / 2 ^ r := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
                have hhi' : j / 2 ^ r < 32 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h2
                omega
              have := Nat.div_add_mod j (2 ^ r)
              rw [hdiv_eq] at this; omega
            simp only [hin_ins, ↓reduceIte]
            rw [hdrop, CubeEdits.bitOf, hmod, hrem_eq,
                List.getElem?_eq_getElem (by omega : j - 31 * 2 ^ r < y.length), Option.getD_some,
                List.getElem_append_left (by simp [pad, hylen]; omega),
                List.getElem_append_right (by simp [pad]; omega)]
            simp [pad]
          · have hnot_act_i := CubeEdits.perm_tail_not_active hrle h5 hm5 (choice i) j hj (by omega)
            have hiff_act : (∃ i' ∈ insert i A, CubeEdits.isActive n r m (choice i') a') ↔
                (∃ i' ∈ A, CubeEdits.isActive n r m (choice i') a') := by
              constructor
              · rintro ⟨i', hi', hact'⟩
                rcases Finset.mem_insert.mp hi' with rfl | hi'A
                · exact absurd hact' hnot_act_i
                · exact ⟨i', hi'A, hact'⟩
              · rintro ⟨i', hi'A, hact'⟩
                exact ⟨i', Finset.mem_insert_of_mem hi'A, hact'⟩
            rw [List.getElem_append_right (by simp [pad, hylen]; omega)]
            simp only [t, List.getElem_drop, pad, List.length_append, List.length_replicate, hylen]
            have hidx : 32 * 2 ^ r + (j - (31 * 2 ^ r + 2 ^ r)) = j := by omega
            simp only [hidx, TA, List.getElem_ofFn, hbit_cube A a' ha', a', a, hiff_act]
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [← hTA_eq]; simp [TA]
    · change CubeEdits.fitsBudget n b (cube A) ↔ CubeEdits.fitsBudget n b (pad ++ x ++ t)
      rw [← hTA_eq]; exact hokA
    · change CubeEdits.fitsBudget n b (cube (insert i A)) ↔ CubeEdits.fitsBudget n b (pad ++ y ++ t)
      rw [← hTB_eq]; exact hokB
