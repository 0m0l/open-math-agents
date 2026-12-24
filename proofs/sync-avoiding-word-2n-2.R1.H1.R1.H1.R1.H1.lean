import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1

/-!
# Proof of `sync-avoiding-word-2n-2.R1.H1.R1.H1.R1.H1`

Credit: @GusEllerm

We prove `OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1.H1`: in a five-state
layer sequence `D : Fin 6 → Finset (Finset (Fin 5))` where every set in `D 1`
containing `q` has size at most `3`, there is at most one triple in `D 1`
containing `q`.

By `Equiv.Perm (Fin 5)` symmetry, if two distinct triples `A, B ∈ D 1` contain
`q`, we may assume `q = 0`, `A = {0, 1, 2}`, and either `B = {0, 3, 4}` or
`B = {0, 1, 3}`. Since `D 0 ⊆ D i` contains all 16 subsets missing `0`, each
layer `D i` is encoded by a 16-bit structure `M16` recording membership of the
16 subsets containing `0`. Each rank-≥4 map `f : Fin 5 → Fin 5` induces a
16-entry pullback operator `Map16`. A sound recursive search over downward-closed
extensions refutes all 11 candidate first layers `D 1` by kernel reduction.
-/

namespace SyncAvoidH1

/-- The 16 subsets of `Fin 5` containing `0`, indexed by `u : Fin 16`. -/
private def toSet (u : Fin 16) : Finset (Fin 5) :=
  match u.val with
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {0, 1, 2}
  | 4 => {0, 3}
  | 5 => {0, 1, 3}
  | 6 => {0, 2, 3}
  | 7 => {0, 1, 2, 3}
  | 8 => {0, 4}
  | 9 => {0, 1, 4}
  | 10 => {0, 2, 4}
  | 11 => {0, 1, 2, 4}
  | 12 => {0, 3, 4}
  | 13 => {0, 1, 3, 4}
  | 14 => {0, 2, 3, 4}
  | _ => {0, 1, 2, 3, 4}

private lemma zero_mem_toSet (u : Fin 16) : (0 : Fin 5) ∈ toSet u := by
  fin_cases u <;> simp [toSet]

/-- Code of a subset `S` of `Fin 5`: `16` if `0 ∉ S`, else its `Fin 16` index. -/
private def setCode (S : Finset (Fin 5)) : Nat :=
  if (0 : Fin 5) ∈ S then
    (if (1 : Fin 5) ∈ S then 1 else 0) +
    (if (2 : Fin 5) ∈ S then 2 else 0) +
    (if (3 : Fin 5) ∈ S then 4 else 0) +
    (if (4 : Fin 5) ∈ S then 8 else 0)
  else 16

private lemma setCode_toSet (u : Fin 16) : setCode (toSet u) = u.val := by
  fin_cases u <;> simp [setCode, toSet]

private lemma toSet_inj : Function.Injective toSet := by
  intro u v h
  exact Fin.ext ((setCode_toSet u).symm.trans ((congrArg setCode h).trans (setCode_toSet v)))

private lemma setCode_lt_16 {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ S) :
    setCode S < 16 := by
  unfold setCode; simp only [h0, ↓reduceIte]
  split_ifs <;> omega

private lemma setCode_eq_16_of_notMem {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∉ S) :
    setCode S = 16 := by
  unfold setCode; simp [h0]

private lemma toSet_setCode {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∈ S) :
    toSet ⟨setCode S, setCode_lt_16 h0⟩ = S := by
  by_cases h1 : (1 : Fin 5) ∈ S <;>
  by_cases h2 : (2 : Fin 5) ∈ S <;>
  by_cases h3 : (3 : Fin 5) ∈ S <;>
  by_cases h4 : (4 : Fin 5) ∈ S <;>
  · ext x
    fin_cases x <;> simp [setCode, toSet, h0, h1, h2, h3, h4]

private lemma exists_toSet (S : Finset (Fin 5)) (h0 : (0 : Fin 5) ∈ S) :
    ∃ u : Fin 16, toSet u = S :=
  ⟨⟨setCode S, setCode_lt_16 h0⟩, toSet_setCode h0⟩

/-- 16-bit mask recording membership of `toSet 0 .. toSet 15`. -/
private structure M16 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  deriving DecidableEq

private def M16.empty : M16 :=
  ⟨false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false⟩

private def M16.get (m : M16) (u : Fin 16) : Bool :=
  match u.val with
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3
  | 4 => m.b4 | 5 => m.b5 | 6 => m.b6 | 7 => m.b7
  | 8 => m.b8 | 9 => m.b9 | 10 => m.b10 | 11 => m.b11
  | 12 => m.b12 | 13 => m.b13 | 14 => m.b14 | _ => m.b15

private def M16.hit (m : M16) (v : Nat) : Bool :=
  match v with
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3
  | 4 => m.b4 | 5 => m.b5 | 6 => m.b6 | 7 => m.b7
  | 8 => m.b8 | 9 => m.b9 | 10 => m.b10 | 11 => m.b11
  | 12 => m.b12 | 13 => m.b13 | 14 => m.b14 | 15 => m.b15
  | _ => true

private def M16.sub (a b : M16) : Bool :=
  (!a.b0 || b.b0) && (!a.b1 || b.b1) && (!a.b2 || b.b2) && (!a.b3 || b.b3) &&
  (!a.b4 || b.b4) && (!a.b5 || b.b5) && (!a.b6 || b.b6) && (!a.b7 || b.b7) &&
  (!a.b8 || b.b8) && (!a.b9 || b.b9) && (!a.b10 || b.b10) && (!a.b11 || b.b11) &&
  (!a.b12 || b.b12) && (!a.b13 || b.b13) && (!a.b14 || b.b14) && (!a.b15 || b.b15)

private def M16.or (a b : M16) : M16 :=
  ⟨a.b0 || b.b0, a.b1 || b.b1, a.b2 || b.b2, a.b3 || b.b3,
   a.b4 || b.b4, a.b5 || b.b5, a.b6 || b.b6, a.b7 || b.b7,
   a.b8 || b.b8, a.b9 || b.b9, a.b10 || b.b10, a.b11 || b.b11,
   a.b12 || b.b12, a.b13 || b.b13, a.b14 || b.b14, a.b15 || b.b15⟩

private def M16.pop (m : M16) : Nat :=
  m.b0.toNat + m.b1.toNat + m.b2.toNat + m.b3.toNat +
  m.b4.toNat + m.b5.toNat + m.b6.toNat + m.b7.toNat +
  m.b8.toNat + m.b9.toNat + m.b10.toNat + m.b11.toNat +
  m.b12.toNat + m.b13.toNat + m.b14.toNat + m.b15.toNat

private def M16.isDC (m : M16) : Bool :=
  (!m.b1 || m.b0) &&
  (!m.b2 || m.b0) &&
  (!m.b3 || m.b1) && (!m.b3 || m.b2) &&
  (!m.b4 || m.b0) &&
  (!m.b5 || m.b1) && (!m.b5 || m.b4) &&
  (!m.b6 || m.b2) && (!m.b6 || m.b4) &&
  (!m.b7 || m.b3) && (!m.b7 || m.b5) && (!m.b7 || m.b6) &&
  (!m.b8 || m.b0) &&
  (!m.b9 || m.b1) && (!m.b9 || m.b8) &&
  (!m.b10 || m.b2) && (!m.b10 || m.b8) &&
  (!m.b11 || m.b3) && (!m.b11 || m.b9) && (!m.b11 || m.b10) &&
  (!m.b12 || m.b4) && (!m.b12 || m.b8) &&
  (!m.b13 || m.b5) && (!m.b13 || m.b9) && (!m.b13 || m.b12) &&
  (!m.b14 || m.b6) && (!m.b14 || m.b10) && (!m.b14 || m.b12) &&
  (!m.b15 || m.b7) && (!m.b15 || m.b11) && (!m.b15 || m.b13) && (!m.b15 || m.b14)

private lemma M16.sub_iff (a b : M16) :
    M16.sub a b = true ↔ ∀ u : Fin 16, a.get u = true → b.get u = true := by
  constructor
  · intro h u hu
    simp only [M16.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    have imp : ∀ {x y : Bool}, (x = false ∨ y = true) → x = true → y = true := by
      intro x y hxy hx; rcases hxy with h | h <;> [exact absurd hx (by simp [h]); exact h]
    fin_cases u
    · exact imp h0 hu
    · exact imp h1 hu
    · exact imp h2 hu
    · exact imp h3 hu
    · exact imp h4 hu
    · exact imp h5 hu
    · exact imp h6 hu
    · exact imp h7 hu
    · exact imp h8 hu
    · exact imp h9 hu
    · exact imp h10 hu
    · exact imp h11 hu
    · exact imp h12 hu
    · exact imp h13 hu
    · exact imp h14 hu
    · exact imp h15 hu
  · intro h
    simp only [M16.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    have mk : ∀ (x y : Bool), (x = true → y = true) → x = false ∨ y = true := by
      intro x y hxy; cases x <;> simp_all
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mk _ _ (h 0), mk _ _ (h 1)⟩, mk _ _ (h 2)⟩, mk _ _ (h 3)⟩,
      mk _ _ (h 4)⟩, mk _ _ (h 5)⟩, mk _ _ (h 6)⟩, mk _ _ (h 7)⟩, mk _ _ (h 8)⟩,
      mk _ _ (h 9)⟩, mk _ _ (h 10)⟩, mk _ _ (h 11)⟩, mk _ _ (h 12)⟩, mk _ _ (h 13)⟩,
      mk _ _ (h 14)⟩, mk _ _ (h 15)⟩

private lemma M16.or_get (a b : M16) (u : Fin 16) :
    (M16.or a b).get u = (a.get u || b.get u) := by
  fin_cases u <;> rfl

private lemma M16.pop_le_of_sub {a b : M16} (h : M16.sub a b = true) :
    a.pop ≤ b.pop := by
  have h1 := (M16.sub_iff a b).mp h
  have le_b : ∀ (x y : Bool), (x = true → y = true) → x.toNat ≤ y.toNat := by
    intro x y hxy; cases x <;> cases y <;> simp_all
  have := le_b a.b0 b.b0 (h1 0); have := le_b a.b1 b.b1 (h1 1)
  have := le_b a.b2 b.b2 (h1 2); have := le_b a.b3 b.b3 (h1 3)
  have := le_b a.b4 b.b4 (h1 4); have := le_b a.b5 b.b5 (h1 5)
  have := le_b a.b6 b.b6 (h1 6); have := le_b a.b7 b.b7 (h1 7)
  have := le_b a.b8 b.b8 (h1 8); have := le_b a.b9 b.b9 (h1 9)
  have := le_b a.b10 b.b10 (h1 10); have := le_b a.b11 b.b11 (h1 11)
  have := le_b a.b12 b.b12 (h1 12); have := le_b a.b13 b.b13 (h1 13)
  have := le_b a.b14 b.b14 (h1 14); have := le_b a.b15 b.b15 (h1 15)
  unfold M16.pop; omega

private lemma M16.or_sub {a b c : M16} (ha : M16.sub a c = true) (hb : M16.sub b c = true) :
    M16.sub (M16.or a b) c = true := by
  rw [M16.sub_iff] at ha hb ⊢
  intro u hu
  rw [M16.or_get, Bool.or_eq_true] at hu
  exact hu.elim (ha u) (hb u)

private lemma M16.eq_of_get (a b : M16) (h : ∀ u : Fin 16, a.get u = b.get u) : a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12; have h13 := h 13; have h14 := h 14; have h15 := h 15
  simp only [M16.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  congr

/-- Encoding of a layer `X : Finset (Finset (Fin 5))` into `M16`. -/
private def encM (X : Finset (Finset (Fin 5))) : M16 :=
  ⟨decide (toSet 0 ∈ X), decide (toSet 1 ∈ X), decide (toSet 2 ∈ X), decide (toSet 3 ∈ X),
   decide (toSet 4 ∈ X), decide (toSet 5 ∈ X), decide (toSet 6 ∈ X), decide (toSet 7 ∈ X),
   decide (toSet 8 ∈ X), decide (toSet 9 ∈ X), decide (toSet 10 ∈ X), decide (toSet 11 ∈ X),
   decide (toSet 12 ∈ X), decide (toSet 13 ∈ X), decide (toSet 14 ∈ X), decide (toSet 15 ∈ X)⟩

private lemma get_encM (X : Finset (Finset (Fin 5))) (u : Fin 16) :
    (encM X).get u = decide (toSet u ∈ X) := by
  fin_cases u <;> rfl

private lemma hit_encM_setCode (X : Finset (Finset (Fin 5)))
    (h0 : ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S ∈ X) (S : Finset (Fin 5)) :
    (encM X).hit (setCode S) = true ↔ S ∈ X := by
  by_cases hs : (0 : Fin 5) ∈ S
  · have hlt := setCode_lt_16 hs
    have heq := toSet_setCode hs
    have hhit : (encM X).hit (setCode S) = (encM X).get ⟨setCode S, hlt⟩ := by
      generalize setCode S = v at hlt ⊢
      match v with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | n + 16 => omega
    rw [hhit, get_encM, decide_eq_true_eq, heq]
  · rw [setCode_eq_16_of_notMem hs]
    exact ⟨fun _ => h0 S hs, fun _ => rfl⟩

private lemma encM_D0 (X : Finset (Finset (Fin 5))) (h0 : ∀ S, S ∈ X ↔ (0 : Fin 5) ∉ S) :
    encM X = M16.empty := by
  apply M16.eq_of_get
  intro u
  rw [get_encM]
  have hn : toSet u ∉ X := fun hm => ((h0 _).mp hm) (zero_mem_toSet u)
  rw [decide_eq_false hn]
  fin_cases u <;> rfl

private lemma sum_fin16 (f : Fin 16 → Nat) :
    ∑ u : Fin 16, f u =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have h : (Finset.univ : Finset (Fin 16)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by
    ext u; fin_cases u <;> simp
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

private lemma card_filter_fin16 (p : Fin 16 → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin 16)).filter p).card =
      (decide (p 0)).toNat + (decide (p 1)).toNat + (decide (p 2)).toNat + (decide (p 3)).toNat +
      (decide (p 4)).toNat + (decide (p 5)).toNat + (decide (p 6)).toNat + (decide (p 7)).toNat +
      (decide (p 8)).toNat + (decide (p 9)).toNat + (decide (p 10)).toNat + (decide (p 11)).toNat +
      (decide (p 12)).toNat + (decide (p 13)).toNat + (decide (p 14)).toNat + (decide (p 15)).toNat := by
  rw [Finset.card_filter, sum_fin16]
  have h1 : ∀ (q : Prop) [Decidable q], (if q then 1 else 0) = (decide q).toNat := by
    intro q _; by_cases hq : q <;> simp [hq]
  simp only [h1]

private lemma card_encM (X : Finset (Finset (Fin 5)))
    (h0 : ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S ∈ X) :
    X.card = 16 + (encM X).pop := by
  have hpart : X = X.filter (fun S => (0 : Fin 5) ∉ S) ∪ X.filter (fun S => (0 : Fin 5) ∈ S) := by
    ext S; by_cases h : (0 : Fin 5) ∈ S <;> simp [h]
  have hdisj : Disjoint (X.filter (fun S => (0 : Fin 5) ∉ S))
      (X.filter (fun S => (0 : Fin 5) ∈ S)) := by
    rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h1 h2
  have hleft : X.filter (fun S => (0 : Fin 5) ∉ S) =
      (Finset.univ.erase (0 : Fin 5)).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    exact ⟨fun h => ⟨Finset.subset_univ S, h.2⟩, fun h => ⟨h0 S h.2, h.2⟩⟩
  have hcard_left : ((Finset.univ.erase (0 : Fin 5)).powerset).card = 16 := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hright : X.filter (fun S => (0 : Fin 5) ∈ S) =
      ((Finset.univ : Finset (Fin 16)).filter (fun u => toSet u ∈ X)).image toSet := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hS, hz⟩
      obtain ⟨u, rfl⟩ := exists_toSet S hz
      exact ⟨u, hS, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, zero_mem_toSet u⟩
  calc X.card
      = (X.filter (fun S => (0 : Fin 5) ∉ S) ∪ X.filter (fun S => (0 : Fin 5) ∈ S)).card :=
        congrArg Finset.card hpart
    _ = (X.filter (fun S => (0 : Fin 5) ∉ S)).card + (X.filter (fun S => (0 : Fin 5) ∈ S)).card :=
        Finset.card_union_of_disjoint hdisj
    _ = 16 + ((Finset.univ : Finset (Fin 16)).filter (fun u => toSet u ∈ X)).card := by
        rw [hleft, hcard_left, hright, Finset.card_image_of_injective _ toSet_inj]
    _ = 16 + (encM X).pop := by
        rw [card_filter_fin16]; rfl

private lemma isDC_encM (X : Finset (Finset (Fin 5)))
    (hd : ∀ S ∈ X, ∀ T, T ⊆ S → T ∈ X) : (encM X).isDC = true := by
  have step : ∀ u v : Fin 16, toSet v ⊆ toSet u →
      (!(decide (toSet u ∈ X)) || decide (toSet v ∈ X)) = true := by
    intro u v huv
    by_cases hu : toSet u ∈ X
    · simp [hu, hd (toSet u) hu (toSet v) huv]
    · simp [hu]
  simp only [M16.isDC, encM, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact step _ _ (by intro x hx; fin_cases x <;> simp [toSet] at hx ⊢)

private lemma sub_encM {X Y : Finset (Finset (Fin 5))} (h : X ⊆ Y) :
    M16.sub (encM X) (encM Y) = true := by
  rw [M16.sub_iff]
  intro u hu
  rw [get_encM, decide_eq_true_eq] at hu ⊢
  exact h hu

private lemma ne_encM_of_ssubset {X Y : Finset (Finset (Fin 5))}
    (h0 : ∀ S, (0 : Fin 5) ∉ S → S ∈ X) (h : X ⊂ Y) : encM X ≠ encM Y := by
  obtain ⟨S, hSY, hSX⟩ := Finset.exists_of_ssubset h
  have hz : (0 : Fin 5) ∈ S := by
    by_contra hn; exact hSX (h0 S hn)
  obtain ⟨u, rfl⟩ := exists_toSet S hz
  intro heq
  have := congrArg (fun m => m.get u) heq
  rw [get_encM, get_encM, decide_eq_false hSX, decide_eq_true hSY] at this
  exact Bool.false_ne_true this

/-- 5-bit subset representation used for fast map table construction. -/
private structure B5 where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool

private def B5.bit (k : Nat) : B5 :=
  match k with
  | 0 => ⟨true, false, false, false, false⟩
  | 1 => ⟨false, true, false, false, false⟩
  | 2 => ⟨false, false, true, false, false⟩
  | 3 => ⟨false, false, false, true, false⟩
  | _ => ⟨false, false, false, false, true⟩

private def B5.or (a b : B5) : B5 :=
  ⟨a.x0 || b.x0, a.x1 || b.x1, a.x2 || b.x2, a.x3 || b.x3, a.x4 || b.x4⟩

private def B5.code (a : B5) : Nat :=
  if a.x0 then
    (if a.x1 then 1 else 0) + (if a.x2 then 2 else 0) +
    (if a.x3 then 4 else 0) + (if a.x4 then 8 else 0)
  else 16

private def B5.get (a : B5) (x : Fin 5) : Bool :=
  match x.val with
  | 0 => a.x0 | 1 => a.x1 | 2 => a.x2 | 3 => a.x3 | _ => a.x4

private lemma B5.bit_spec (y : Fin 5) (x : Fin 5) :
    (B5.bit y.val).get x = decide (x ∈ ({y} : Finset (Fin 5))) := by
  fin_cases y <;> fin_cases x <;> decide

private lemma B5.or_spec {S : Finset (Fin 5)} {y : Fin 5} {a : B5}
    (ha : ∀ x : Fin 5, a.get x = decide (x ∈ S)) (x : Fin 5) :
    (a.or (B5.bit y.val)).get x = decide (x ∈ insert y S) := by
  have h1 := ha x
  have h2 := B5.bit_spec y x
  have hor : (a.or (B5.bit y.val)).get x = (a.get x || (B5.bit y.val).get x) := by
    fin_cases x <;> rfl
  rw [hor, h1, h2]
  by_cases hx : x = y <;> by_cases hxs : x ∈ S <;> simp [hx, hxs]

private lemma B5.code_spec {S : Finset (Fin 5)} {a : B5}
    (ha : ∀ x : Fin 5, a.get x = decide (x ∈ S)) : a.code = setCode S := by
  have h0 : a.x0 = decide ((0 : Fin 5) ∈ S) := ha 0
  have h1 : a.x1 = decide ((1 : Fin 5) ∈ S) := ha 1
  have h2 : a.x2 = decide ((2 : Fin 5) ∈ S) := ha 2
  have h3 : a.x3 = decide ((3 : Fin 5) ∈ S) := ha 3
  have h4 : a.x4 = decide ((4 : Fin 5) ∈ S) := ha 4
  unfold B5.code setCode
  rw [h0, h1, h2, h3, h4]
  by_cases c0 : (0 : Fin 5) ∈ S <;>
  by_cases c1 : (1 : Fin 5) ∈ S <;>
  by_cases c2 : (2 : Fin 5) ∈ S <;>
  by_cases c3 : (3 : Fin 5) ∈ S <;>
  by_cases c4 : (4 : Fin 5) ∈ S <;>
  simp [c0, c1, c2, c3, c4]

/-- 16-entry image table of a map `f : Fin 5 → Fin 5` on `toSet 0 .. toSet 15`. -/
private structure Map16 where
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  i5 : Nat
  i6 : Nat
  i7 : Nat
  i8 : Nat
  i9 : Nat
  i10 : Nat
  i11 : Nat
  i12 : Nat
  i13 : Nat
  i14 : Nat
  i15 : Nat

private def Map16.get (g : Map16) (u : Fin 16) : Nat :=
  match u.val with
  | 0 => g.i0 | 1 => g.i1 | 2 => g.i2 | 3 => g.i3
  | 4 => g.i4 | 5 => g.i5 | 6 => g.i6 | 7 => g.i7
  | 8 => g.i8 | 9 => g.i9 | 10 => g.i10 | 11 => g.i11
  | 12 => g.i12 | 13 => g.i13 | 14 => g.i14 | _ => g.i15

private def Map16.pull (g : Map16) (m : M16) : M16 :=
  ⟨m.hit g.i0, m.hit g.i1, m.hit g.i2, m.hit g.i3,
   m.hit g.i4, m.hit g.i5, m.hit g.i6, m.hit g.i7,
   m.hit g.i8, m.hit g.i9, m.hit g.i10, m.hit g.i11,
   m.hit g.i12, m.hit g.i13, m.hit g.i14, m.hit g.i15⟩

private lemma Map16.pull_get (g : Map16) (m : M16) (u : Fin 16) :
    (g.pull m).get u = m.hit (g.get u) := by
  fin_cases u <;> rfl

private def mkMap16 (a b c d e : Nat) : Map16 :=
  let ba := B5.bit a; let bb := B5.bit b; let bc := B5.bit c; let bd := B5.bit d; let be := B5.bit e
  let m0 := ba
  let m1 := m0.or bb; let m2 := m0.or bc; let m3 := m1.or bc
  let m4 := m0.or bd; let m5 := m1.or bd; let m6 := m2.or bd; let m7 := m3.or bd
  let m8 := m0.or be; let m9 := m1.or be; let m10 := m2.or be; let m11 := m3.or be
  let m12 := m4.or be; let m13 := m5.or be; let m14 := m6.or be; let m15 := m7.or be
  ⟨m0.code, m1.code, m2.code, m3.code, m4.code, m5.code, m6.code, m7.code,
   m8.code, m9.code, m10.code, m11.code, m12.code, m13.code, m14.code, m15.code⟩

private lemma mkMap16_get (f : Fin 5 → Fin 5) (u : Fin 16) :
    (mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).get u =
      setCode ((toSet u).image f) := by
  have h0 := B5.bit_spec (f 0)
  have h1 := B5.or_spec h0 (y := f 1)
  have h2 := B5.or_spec h0 (y := f 2)
  have h3 := B5.or_spec h1 (y := f 2)
  have h4 := B5.or_spec h0 (y := f 3)
  have h5 := B5.or_spec h1 (y := f 3)
  have h6 := B5.or_spec h2 (y := f 3)
  have h7 := B5.or_spec h3 (y := f 3)
  have h8 := B5.or_spec h0 (y := f 4)
  have h9 := B5.or_spec h1 (y := f 4)
  have h10 := B5.or_spec h2 (y := f 4)
  have h11 := B5.or_spec h3 (y := f 4)
  have h12 := B5.or_spec h4 (y := f 4)
  have h13 := B5.or_spec h5 (y := f 4)
  have h14 := B5.or_spec h6 (y := f 4)
  have h15 := B5.or_spec h7 (y := f 4)
  fin_cases u <;> simp only [mkMap16, Map16.get]
  · rw [B5.code_spec h0]; simp [toSet]
  · rw [B5.code_spec h1]; congr 1; ext y; simp [toSet, or_comm]
  · rw [B5.code_spec h2]; congr 1; ext y; simp [toSet, or_comm]
  · rw [B5.code_spec h3]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h4]; congr 1; ext y; simp [toSet, or_comm]
  · rw [B5.code_spec h5]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h6]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h7]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h8]; congr 1; ext y; simp [toSet, or_comm]
  · rw [B5.code_spec h9]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h10]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h11]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h12]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h13]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h14]; congr 1; ext y; simp [toSet, or_comm, or_assoc]
  · rw [B5.code_spec h15]; congr 1; ext y; simp [toSet, or_comm, or_assoc]

private def isRank4 (a b c d e : Nat) : Bool :=
  let c1 := if b != a then 1 else 0
  let c2 := if c != a && c != b then 1 else 0
  let c3 := if d != a && d != b && d != c then 1 else 0
  let c4 := if e != a && e != b && e != c && e != d then 1 else 0
  3 ≤ c1 + c2 + c3 + c4

private lemma isRank4_of_card (f : Fin 5 → Fin 5)
    (hf : 4 ≤ (Finset.univ.image f).card) :
    isRank4 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val = true := by
  have huniv : Finset.univ.image f = {f 4, f 3, f 2, f 1, f 0} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; fin_cases x <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  rw [huniv] at hf
  have hcard : ({f 4, f 3, f 2, f 1, f 0} : Finset (Fin 5)).card =
      1 + (if f 1 ≠ f 0 then 1 else 0) +
      (if f 2 ≠ f 0 ∧ f 2 ≠ f 1 then 1 else 0) +
      (if f 3 ≠ f 0 ∧ f 3 ≠ f 1 ∧ f 3 ≠ f 2 then 1 else 0) +
      (if f 4 ≠ f 0 ∧ f 4 ≠ f 1 ∧ f 4 ≠ f 2 ∧ f 4 ≠ f 3 then 1 else 0) := by
    have h4 : ({f 4, f 3, f 2, f 1, f 0} : Finset (Fin 5)).card =
        ({f 3, f 2, f 1, f 0} : Finset (Fin 5)).card +
        (if f 4 ≠ f 0 ∧ f 4 ≠ f 1 ∧ f 4 ≠ f 2 ∧ f 4 ≠ f 3 then 1 else 0) := by
      by_cases h : f 4 ∈ ({f 3, f 2, f 1, f 0} : Finset (Fin 5))
      · rw [Finset.insert_eq_of_mem h]
        have hn : ¬ (f 4 ≠ f 0 ∧ f 4 ≠ f 1 ∧ f 4 ≠ f 2 ∧ f 4 ≠ f 3) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
        simp [hn]
      · rw [Finset.card_insert_of_notMem h]
        have hy : f 4 ≠ f 0 ∧ f 4 ≠ f 1 ∧ f 4 ≠ f 2 ∧ f 4 ≠ f 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; tauto
        simp [hy]
    have h3 : ({f 3, f 2, f 1, f 0} : Finset (Fin 5)).card =
        ({f 2, f 1, f 0} : Finset (Fin 5)).card +
        (if f 3 ≠ f 0 ∧ f 3 ≠ f 1 ∧ f 3 ≠ f 2 then 1 else 0) := by
      by_cases h : f 3 ∈ ({f 2, f 1, f 0} : Finset (Fin 5))
      · rw [Finset.insert_eq_of_mem h]
        have hn : ¬ (f 3 ≠ f 0 ∧ f 3 ≠ f 1 ∧ f 3 ≠ f 2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
        simp [hn]
      · rw [Finset.card_insert_of_notMem h]
        have hy : f 3 ≠ f 0 ∧ f 3 ≠ f 1 ∧ f 3 ≠ f 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; tauto
        simp [hy]
    have h2 : ({f 2, f 1, f 0} : Finset (Fin 5)).card =
        ({f 1, f 0} : Finset (Fin 5)).card +
        (if f 2 ≠ f 0 ∧ f 2 ≠ f 1 then 1 else 0) := by
      by_cases h : f 2 ∈ ({f 1, f 0} : Finset (Fin 5))
      · rw [Finset.insert_eq_of_mem h]
        have hn : ¬ (f 2 ≠ f 0 ∧ f 2 ≠ f 1) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
        simp [hn]
      · rw [Finset.card_insert_of_notMem h]
        have hy : f 2 ≠ f 0 ∧ f 2 ≠ f 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; tauto
        simp [hy]
    have h1 : ({f 1, f 0} : Finset (Fin 5)).card =
        1 + (if f 1 ≠ f 0 then 1 else 0) := by
      by_cases h : f 1 = f 0
      · simp [h]
      · rw [Finset.card_insert_of_notMem (by simp [h])]; simp [h]
    omega
  unfold isRank4
  simp only [decide_eq_true_eq, bne_iff_ne, Bool.and_eq_true, ne_eq, Fin.val_inj, and_assoc]
  simp only [ne_eq] at hcard
  omega

/-- 4-way unrolled list helpers to keep kernel recursion depth well below 512. -/
private def filterMap4 {α β : Type} (f : α → Option β) : List α → List β → List β
  | [], acc => acc
  | [a], acc => match f a with | some b => b :: acc | none => acc
  | [a, b], acc =>
    let acc := match f a with | some x => x :: acc | none => acc
    match f b with | some x => x :: acc | none => acc
  | [a, b, c], acc =>
    let acc := match f a with | some x => x :: acc | none => acc
    let acc := match f b with | some x => x :: acc | none => acc
    match f c with | some x => x :: acc | none => acc
  | a :: b :: c :: d :: rest, acc =>
    let acc := match f a with | some x => x :: acc | none => acc
    let acc := match f b with | some x => x :: acc | none => acc
    let acc := match f c with | some x => x :: acc | none => acc
    let acc := match f d with | some x => x :: acc | none => acc
    filterMap4 f rest acc

private lemma mem_filterMap4_acc {α β : Type} {f : α → Option β} :
    ∀ (xs : List α) (acc : List β) {y : β}, y ∈ acc → y ∈ filterMap4 f xs acc
  | [], acc, _, hy => hy
  | [a], acc, _, hy => by
    dsimp only [filterMap4]
    cases f a <;> simp [hy]
  | [a, b], acc, _, hy => by
    dsimp only [filterMap4]
    cases f a <;> cases f b <;> simp [hy]
  | [a, b, c], acc, _, hy => by
    dsimp only [filterMap4]
    cases f a <;> cases f b <;> cases f c <;> simp [hy]
  | a :: b :: c :: d :: rest, acc, y, hy => by
    dsimp only [filterMap4]
    let acc1 := match f a with | some x => x :: acc | none => acc
    let acc2 := match f b with | some x => x :: acc1 | none => acc1
    let acc3 := match f c with | some x => x :: acc2 | none => acc2
    let acc4 := match f d with | some x => x :: acc3 | none => acc3
    have h1 : y ∈ acc1 := by dsimp only [acc1]; cases f a <;> simp [hy]
    have h2 : y ∈ acc2 := by dsimp only [acc2]; cases f b <;> simp [h1]
    have h3 : y ∈ acc3 := by dsimp only [acc3]; cases f c <;> simp [h2]
    have h4 : y ∈ acc4 := by dsimp only [acc4]; cases f d <;> simp [h3]
    exact mem_filterMap4_acc rest acc4 h4

private lemma mem_filterMap4_of {α β : Type} {f : α → Option β} :
    ∀ (xs : List α) (acc : List β) {a : α} {y : β},
      a ∈ xs → f a = some y → y ∈ filterMap4 f xs acc
  | [], _, _, _, ha, _ => by cases ha
  | [x1], acc, a, y, ha, hfa => by
    simp only [List.mem_singleton] at ha; subst ha
    simp [filterMap4, hfa]
  | [x1, x2], acc, a, y, ha, hfa => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    dsimp only [filterMap4]
    rcases ha with rfl | rfl
    · rw [hfa]; cases f x2 <;> simp
    · rw [hfa]; simp
  | [x1, x2, x3], acc, a, y, ha, hfa => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    dsimp only [filterMap4]
    rcases ha with rfl | rfl | rfl
    · rw [hfa]; cases f x2 <;> cases f x3 <;> simp
    · rw [hfa]; cases f x3 <;> simp
    · rw [hfa]; simp
  | x1 :: x2 :: x3 :: x4 :: rest, acc, a, y, ha, hfa => by
    simp only [List.mem_cons] at ha
    dsimp only [filterMap4]
    rcases ha with rfl | rfl | rfl | rfl | hrest
    · rw [hfa]
      apply mem_filterMap4_acc rest
      cases f x2 <;> cases f x3 <;> cases f x4 <;> simp
    · rw [hfa]
      apply mem_filterMap4_acc rest
      cases f x3 <;> cases f x4 <;> simp
    · rw [hfa]
      apply mem_filterMap4_acc rest
      cases f x4 <;> simp
    · rw [hfa]
      apply mem_filterMap4_acc rest
      simp
    · exact mem_filterMap4_of rest _ hrest hfa

private def any4 {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | [a] => p a
  | [a, b] => p a || p b
  | [a, b, c] => p a || p b || p c
  | a :: b :: c :: d :: rest =>
    if p a || p b || p c || p d then true else any4 p rest

private lemma any4_eq_false {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, any4 p xs = false → ∀ {a : α}, a ∈ xs → p a = false
  | [], _, _, ha => by cases ha
  | [x1], h, a, ha => by
    simp only [List.mem_singleton] at ha; subst ha
    exact h
  | [x1, x2], h, a, ha => by
    simp only [any4, Bool.or_eq_false_iff] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h.1
    · exact h.2
  | [x1, x2, x3], h, a, ha => by
    simp only [any4, Bool.or_eq_false_iff] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  | x1 :: x2 :: x3 :: x4 :: rest, h, a, ha => by
    dsimp only [any4] at h
    split at h
    · exact absurd h (by decide)
    · rename_i hneg
      have hne : (p x1 || p x2 || p x3 || p x4) = false := Bool.eq_false_iff.mpr hneg
      simp only [Bool.or_eq_false_iff] at hne
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | rfl | hrest
      · exact hne.1.1.1
      · exact hne.1.1.2
      · exact hne.1.2
      · exact hne.2
      · exact any4_eq_false h hrest

private def all4 {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | [a] => p a
  | [a, b] => p a && p b
  | [a, b, c] => p a && p b && p c
  | a :: b :: c :: d :: rest =>
    if p a && p b && p c && p d then all4 p rest else false

private lemma all4_eq_true {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, all4 p xs = true → ∀ {a : α}, a ∈ xs → p a = true
  | [], _, _, ha => by cases ha
  | [x1], h, a, ha => by
    simp only [List.mem_singleton] at ha; subst ha
    exact h
  | [x1, x2], h, a, ha => by
    simp only [all4, Bool.and_eq_true] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h.1
    · exact h.2
  | [x1, x2, x3], h, a, ha => by
    simp only [all4, Bool.and_eq_true] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  | x1 :: x2 :: x3 :: x4 :: rest, h, a, ha => by
    dsimp only [all4] at h
    split at h
    · rename_i hpos
      simp only [Bool.and_eq_true] at hpos
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | rfl | hrest
      · exact hpos.1.1.1
      · exact hpos.1.1.2
      · exact hpos.1.2
      · exact hpos.2
      · exact all4_eq_true h hrest
    · exact absurd h (by decide)

private def foldOr4 (acc : M16) : List (Map16 × M16) → M16
  | [] => acc
  | [p] => M16.or acc p.2
  | [p, q] => M16.or (M16.or acc p.2) q.2
  | [p, q, r] => M16.or (M16.or (M16.or acc p.2) q.2) r.2
  | p :: q :: r :: s :: rest =>
    foldOr4 (M16.or (M16.or (M16.or (M16.or acc p.2) q.2) r.2) s.2) rest

private lemma M16.sub_or_left (a b : M16) : M16.sub a (M16.or a b) = true := by
  rw [M16.sub_iff]; intro u hu; rw [M16.or_get, hu]; rfl

private lemma M16.sub_or_right (a b : M16) : M16.sub b (M16.or a b) = true := by
  rw [M16.sub_iff]; intro u hu; rw [M16.or_get, hu]; simp

private lemma M16.sub_trans {a b c : M16} (hab : M16.sub a b = true) (hbc : M16.sub b c = true) :
    M16.sub a c = true := by
  rw [M16.sub_iff] at hab hbc ⊢; exact fun u hu => hbc u (hab u hu)

private lemma sub_foldOr4_acc : ∀ (acc : M16) (xs : List (Map16 × M16)),
    M16.sub acc (foldOr4 acc xs) = true
  | acc, [] => by rw [foldOr4, M16.sub_iff]; exact fun _ h => h
  | acc, [p] => M16.sub_or_left acc p.2
  | acc, [p, q] => M16.sub_trans (M16.sub_or_left acc p.2) (M16.sub_or_left _ q.2)
  | acc, [p, q, r] =>
    M16.sub_trans (M16.sub_trans (M16.sub_or_left acc p.2) (M16.sub_or_left _ q.2))
      (M16.sub_or_left _ r.2)
  | acc, p :: q :: r :: s :: rest =>
    M16.sub_trans
      (M16.sub_trans (M16.sub_trans (M16.sub_trans (M16.sub_or_left acc p.2)
        (M16.sub_or_left _ q.2)) (M16.sub_or_left _ r.2)) (M16.sub_or_left _ s.2))
      (sub_foldOr4_acc _ rest)

private lemma sub_foldOr4_mem : ∀ (acc : M16) {xs : List (Map16 × M16)} {p : Map16 × M16},
    p ∈ xs → M16.sub p.2 (foldOr4 acc xs) = true
  | _, [], _, hp => by cases hp
  | acc, [x1], p, hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact M16.sub_or_right acc p.2
  | acc, [x1, x2], p, hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    dsimp only [foldOr4]
    rcases hp with rfl | rfl
    · exact M16.sub_trans (M16.sub_or_right acc p.2) (M16.sub_or_left _ x2.2)
    · exact M16.sub_or_right _ p.2
  | acc, [x1, x2, x3], p, hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    dsimp only [foldOr4]
    rcases hp with rfl | rfl | rfl
    · exact M16.sub_trans (M16.sub_trans (M16.sub_or_right acc p.2)
        (M16.sub_or_left _ x2.2)) (M16.sub_or_left _ x3.2)
    · exact M16.sub_trans (M16.sub_or_right _ p.2) (M16.sub_or_left _ x3.2)
    · exact M16.sub_or_right _ p.2
  | acc, x1 :: x2 :: x3 :: x4 :: rest, p, hp => by
    simp only [List.mem_cons] at hp
    dsimp only [foldOr4]
    rcases hp with rfl | rfl | rfl | rfl | hrest
    · exact M16.sub_trans (M16.sub_trans (M16.sub_trans (M16.sub_or_right acc p.2)
        (M16.sub_or_left _ x2.2)) (M16.sub_or_left _ x3.2))
        (M16.sub_trans (M16.sub_or_left _ x4.2) (sub_foldOr4_acc _ rest))
    · exact M16.sub_trans (M16.sub_trans (M16.sub_or_right _ p.2)
        (M16.sub_or_left _ x3.2)) (M16.sub_trans (M16.sub_or_left _ x4.2) (sub_foldOr4_acc _ rest))
    · exact M16.sub_trans (M16.sub_or_right _ p.2)
        (M16.sub_trans (M16.sub_or_left _ x4.2) (sub_foldOr4_acc _ rest))
    · exact M16.sub_trans (M16.sub_or_right _ p.2) (sub_foldOr4_acc _ rest)
    · exact sub_foldOr4_mem _ hrest

/-- Stepwise generator of all 168 downward-closed `M16` masks. -/
private def stepBit (cond : M16 → Bool) (set : M16 → M16) : List M16 → List M16 → List M16
  | [], acc => acc
  | [m], acc => if cond m then set m :: m :: acc else m :: acc
  | [m1, m2], acc =>
    let acc := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    if cond m2 then set m2 :: m2 :: acc else m2 :: acc
  | [m1, m2, m3], acc =>
    let acc := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    let acc := if cond m2 then set m2 :: m2 :: acc else m2 :: acc
    if cond m3 then set m3 :: m3 :: acc else m3 :: acc
  | m1 :: m2 :: m3 :: m4 :: rest, acc =>
    let acc := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    let acc := if cond m2 then set m2 :: m2 :: acc else m2 :: acc
    let acc := if cond m3 then set m3 :: m3 :: acc else m3 :: acc
    let acc := if cond m4 then set m4 :: m4 :: acc else m4 :: acc
    stepBit cond set rest acc

private lemma mem_stepBit_acc {cond : M16 → Bool} {set : M16 → M16} :
    ∀ (xs acc : List M16) {x : M16}, x ∈ acc → x ∈ stepBit cond set xs acc
  | [], _, _, hx => hx
  | [m], acc, _, hx => by dsimp only [stepBit]; split <;> simp [hx]
  | [m1, m2], acc, x, hx => by
    dsimp only [stepBit]
    let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp [hx]
    change x ∈ if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
    split <;> simp [h1]
  | [m1, m2, m3], acc, x, hx => by
    dsimp only [stepBit]
    let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
    have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp [hx]
    have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
    change x ∈ if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
    split <;> simp [h2]
  | m1 :: m2 :: m3 :: m4 :: rest, acc, x, hx => by
    dsimp only [stepBit]
    let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
    let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
    let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
    let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
    have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp [hx]
    have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
    have h3 : x ∈ a3 := by dsimp only [a3]; split <;> simp [h2]
    have h4 : x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
    exact mem_stepBit_acc rest a4 h4

private lemma mem_stepBit_same {cond : M16 → Bool} {set : M16 → M16} :
    ∀ (xs acc : List M16) {x : M16}, x ∈ xs → x ∈ stepBit cond set xs acc
  | [], _, _, hx => by cases hx
  | [m], acc, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx
    dsimp only [stepBit]; split <;> simp
  | [m1, m2], acc, x, hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp
      change x ∈ if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      split <;> simp [h1]
    · split <;> simp
  | [m1, m2, m3], acc, x, hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl | rfl
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp
      have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
      change x ∈ if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      split <;> simp [h2]
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond x then set x :: x :: a1 else x :: a1
      have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp
      change x ∈ if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      split <;> simp [h2]
    · split <;> simp
  | m1 :: m2 :: m3 :: m4 :: rest, acc, x, hx => by
    simp only [List.mem_cons] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl | rfl | rfl | hrest
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h1 : x ∈ a1 := by dsimp only [a1]; split <;> simp
      have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
      have h3 : x ∈ a3 := by dsimp only [a3]; split <;> simp [h2]
      have h4 : x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond x then set x :: x :: a1 else x :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h2 : x ∈ a2 := by dsimp only [a2]; split <;> simp
      have h3 : x ∈ a3 := by dsimp only [a3]; split <;> simp [h2]
      have h4 : x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond x then set x :: x :: a2 else x :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h3 : x ∈ a3 := by dsimp only [a3]; split <;> simp
      have h4 : x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond x then set x :: x :: a3 else x :: a3
      have h4 : x ∈ a4 := by dsimp only [a4]; split <;> simp
      exact mem_stepBit_acc rest a4 h4
    · exact mem_stepBit_same rest _ hrest

private lemma mem_stepBit_set {cond : M16 → Bool} {set : M16 → M16} :
    ∀ (xs acc : List M16) {x : M16}, x ∈ xs → cond x = true → set x ∈ stepBit cond set xs acc
  | [], _, _, hx, _ => by cases hx
  | [m], acc, x, hx, hc => by
    simp only [List.mem_singleton] at hx; subst hx
    dsimp only [stepBit]; simp [hc]
  | [m1, m2], acc, x, hx, hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      have h1 : set x ∈ a1 := by dsimp only [a1]; simp [hc]
      change set x ∈ if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      split <;> simp [h1]
    · simp [hc]
  | [m1, m2, m3], acc, x, hx, hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl | rfl
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      have h1 : set x ∈ a1 := by dsimp only [a1]; simp [hc]
      have h2 : set x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
      change set x ∈ if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      split <;> simp [h2]
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond x then set x :: x :: a1 else x :: a1
      have h2 : set x ∈ a2 := by dsimp only [a2]; simp [hc]
      change set x ∈ if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      split <;> simp [h2]
    · simp [hc]
  | m1 :: m2 :: m3 :: m4 :: rest, acc, x, hx, hc => by
    simp only [List.mem_cons] at hx
    dsimp only [stepBit]
    rcases hx with rfl | rfl | rfl | rfl | hrest
    · let a1 := if cond x then set x :: x :: acc else x :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h1 : set x ∈ a1 := by dsimp only [a1]; simp [hc]
      have h2 : set x ∈ a2 := by dsimp only [a2]; split <;> simp [h1]
      have h3 : set x ∈ a3 := by dsimp only [a3]; split <;> simp [h2]
      have h4 : set x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond x then set x :: x :: a1 else x :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h2 : set x ∈ a2 := by dsimp only [a2]; simp [hc]
      have h3 : set x ∈ a3 := by dsimp only [a3]; split <;> simp [h2]
      have h4 : set x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond x then set x :: x :: a2 else x :: a2
      let a4 := if cond m4 then set m4 :: m4 :: a3 else m4 :: a3
      have h3 : set x ∈ a3 := by dsimp only [a3]; simp [hc]
      have h4 : set x ∈ a4 := by dsimp only [a4]; split <;> simp [h3]
      exact mem_stepBit_acc rest a4 h4
    · let a1 := if cond m1 then set m1 :: m1 :: acc else m1 :: acc
      let a2 := if cond m2 then set m2 :: m2 :: a1 else m2 :: a1
      let a3 := if cond m3 then set m3 :: m3 :: a2 else m3 :: a2
      let a4 := if cond x then set x :: x :: a3 else x :: a3
      have h4 : set x ∈ a4 := by dsimp only [a4]; simp [hc]
      exact mem_stepBit_acc rest a4 h4
    · exact mem_stepBit_set rest _ hrest hc

private def allDC : List M16 :=
  let s0 := stepBit (fun _ => true) (fun m => { m with b0 := true }) [M16.empty] []
  let s1 := stepBit (fun m => m.b0) (fun m => { m with b1 := true }) s0 []
  let s2 := stepBit (fun m => m.b0) (fun m => { m with b2 := true }) s1 []
  let s3 := stepBit (fun m => m.b1 && m.b2) (fun m => { m with b3 := true }) s2 []
  let s4 := stepBit (fun m => m.b0) (fun m => { m with b4 := true }) s3 []
  let s5 := stepBit (fun m => m.b1 && m.b4) (fun m => { m with b5 := true }) s4 []
  let s6 := stepBit (fun m => m.b2 && m.b4) (fun m => { m with b6 := true }) s5 []
  let s7 := stepBit (fun m => m.b3 && m.b5 && m.b6) (fun m => { m with b7 := true }) s6 []
  let s8 := stepBit (fun m => m.b0) (fun m => { m with b8 := true }) s7 []
  let s9 := stepBit (fun m => m.b1 && m.b8) (fun m => { m with b9 := true }) s8 []
  let s10 := stepBit (fun m => m.b2 && m.b8) (fun m => { m with b10 := true }) s9 []
  let s11 := stepBit (fun m => m.b3 && m.b9 && m.b10) (fun m => { m with b11 := true }) s10 []
  let s12 := stepBit (fun m => m.b4 && m.b8) (fun m => { m with b12 := true }) s11 []
  let s13 := stepBit (fun m => m.b5 && m.b9 && m.b12) (fun m => { m with b13 := true }) s12 []
  let s14 := stepBit (fun m => m.b6 && m.b10 && m.b12) (fun m => { m with b14 := true }) s13 []
  stepBit (fun m => m.b7 && m.b11 && m.b13 && m.b14) (fun m => { m with b15 := true }) s14 []

private lemma mem_allDC {m : M16} (hm : m.isDC = true) : m ∈ allDC := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  simp only [M16.isDC, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3a⟩, h3b⟩, h4⟩, h5a⟩, h5b⟩, h6a⟩, h6b⟩,
    h7a⟩, h7b⟩, h7c⟩, h8⟩, h9a⟩, h9b⟩, h10a⟩, h10b⟩, h11a⟩, h11b⟩, h11c⟩, h12a⟩, h12b⟩,
    h13a⟩, h13b⟩, h13c⟩, h14a⟩, h14b⟩, h14c⟩, h15a⟩, h15b⟩, h15c⟩, h15d⟩
  have imp : ∀ {x : Bool}, (true = false ∨ x = true) → x = true :=
    fun h => h.resolve_left Bool.false_ne_true.symm
  unfold allDC
  let s0 := stepBit (fun _ => true) (fun m => { m with b0 := true }) [M16.empty] []
  let s1 := stepBit (fun m => m.b0) (fun m => { m with b1 := true }) s0 []
  let s2 := stepBit (fun m => m.b0) (fun m => { m with b2 := true }) s1 []
  let s3 := stepBit (fun m => m.b1 && m.b2) (fun m => { m with b3 := true }) s2 []
  let s4 := stepBit (fun m => m.b0) (fun m => { m with b4 := true }) s3 []
  let s5 := stepBit (fun m => m.b1 && m.b4) (fun m => { m with b5 := true }) s4 []
  let s6 := stepBit (fun m => m.b2 && m.b4) (fun m => { m with b6 := true }) s5 []
  let s7 := stepBit (fun m => m.b3 && m.b5 && m.b6) (fun m => { m with b7 := true }) s6 []
  let s8 := stepBit (fun m => m.b0) (fun m => { m with b8 := true }) s7 []
  let s9 := stepBit (fun m => m.b1 && m.b8) (fun m => { m with b9 := true }) s8 []
  let s10 := stepBit (fun m => m.b2 && m.b8) (fun m => { m with b10 := true }) s9 []
  let s11 := stepBit (fun m => m.b3 && m.b9 && m.b10) (fun m => { m with b11 := true }) s10 []
  let s12 := stepBit (fun m => m.b4 && m.b8) (fun m => { m with b12 := true }) s11 []
  let s13 := stepBit (fun m => m.b5 && m.b9 && m.b12) (fun m => { m with b13 := true }) s12 []
  let s14 := stepBit (fun m => m.b6 && m.b10 && m.b12) (fun m => { m with b14 := true }) s13 []
  have hbase : M16.empty ∈ ([M16.empty] : List M16) := by simp
  have p0 : (⟨b0, false, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s0 := by
    cases b0
    · exact mem_stepBit_same _ _ hbase
    · exact mem_stepBit_set _ _ hbase rfl
  have p1 : (⟨b0, b1, false, false, false, false, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s1 := by
    cases b1
    · exact mem_stepBit_same _ _ p0
    · exact mem_stepBit_set _ _ p0 (imp h1)
  have p2 : (⟨b0, b1, b2, false, false, false, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s2 := by
    cases b2
    · exact mem_stepBit_same _ _ p1
    · exact mem_stepBit_set _ _ p1 (imp h2)
  have p3 : (⟨b0, b1, b2, b3, false, false, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s3 := by
    cases b3
    · exact mem_stepBit_same _ _ p2
    · exact mem_stepBit_set _ _ p2 (by simp [imp h3a, imp h3b])
  have p4 : (⟨b0, b1, b2, b3, b4, false, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s4 := by
    cases b4
    · exact mem_stepBit_same _ _ p3
    · exact mem_stepBit_set _ _ p3 (imp h4)
  have p5 : (⟨b0, b1, b2, b3, b4, b5, false, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s5 := by
    cases b5
    · exact mem_stepBit_same _ _ p4
    · exact mem_stepBit_set _ _ p4 (by simp [imp h5a, imp h5b])
  have p6 : (⟨b0, b1, b2, b3, b4, b5, b6, false,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s6 := by
    cases b6
    · exact mem_stepBit_same _ _ p5
    · exact mem_stepBit_set _ _ p5 (by simp [imp h6a, imp h6b])
  have p7 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      false, false, false, false, false, false, false, false⟩ : M16) ∈ s7 := by
    cases b7
    · exact mem_stepBit_same _ _ p6
    · exact mem_stepBit_set _ _ p6 (by simp [imp h7a, imp h7b, imp h7c])
  have p8 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, false, false, false, false, false, false, false⟩ : M16) ∈ s8 := by
    cases b8
    · exact mem_stepBit_same _ _ p7
    · exact mem_stepBit_set _ _ p7 (imp h8)
  have p9 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, false, false, false, false, false, false⟩ : M16) ∈ s9 := by
    cases b9
    · exact mem_stepBit_same _ _ p8
    · exact mem_stepBit_set _ _ p8 (by simp [imp h9a, imp h9b])
  have p10 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, false, false, false, false, false⟩ : M16) ∈ s10 := by
    cases b10
    · exact mem_stepBit_same _ _ p9
    · exact mem_stepBit_set _ _ p9 (by simp [imp h10a, imp h10b])
  have p11 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, false, false, false, false⟩ : M16) ∈ s11 := by
    cases b11
    · exact mem_stepBit_same _ _ p10
    · exact mem_stepBit_set _ _ p10 (by simp [imp h11a, imp h11b, imp h11c])
  have p12 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, b12, false, false, false⟩ : M16) ∈ s12 := by
    cases b12
    · exact mem_stepBit_same _ _ p11
    · exact mem_stepBit_set _ _ p11 (by simp [imp h12a, imp h12b])
  have p13 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, b12, b13, false, false⟩ : M16) ∈ s13 := by
    cases b13
    · exact mem_stepBit_same _ _ p12
    · exact mem_stepBit_set _ _ p12 (by simp [imp h13a, imp h13b, imp h13c])
  have p14 : (⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, b10, b11, b12, b13, b14, false⟩ : M16) ∈ s14 := by
    cases b14
    · exact mem_stepBit_same _ _ p13
    · exact mem_stepBit_set _ _ p13 (by simp [imp h14a, imp h14b, imp h14c])
  cases b15
  · exact mem_stepBit_same _ _ p14
  · exact mem_stepBit_set _ _ p14 (by simp [imp h15a, imp h15b, imp h15c, imp h15d])

/-- Map generators: `f 0 = 0` (264 maps) plus 24 maps per 3-set in `d1`. -/
private def n5 : List Nat := [0, 1, 2, 3, 4]
private def n4 : List Nat := [1, 2, 3, 4]

private def mapsZeroB (b : Nat) : List Map16 :=
  n5.foldl (fun acc c =>
    n5.foldl (fun acc d =>
      n5.foldl (fun acc e =>
        if isRank4 0 b c d e then mkMap16 0 b c d e :: acc else acc) acc) acc) []

private def mapsZero : List Map16 :=
  mapsZeroB 0 ++ (mapsZeroB 1 ++ (mapsZeroB 2 ++ (mapsZeroB 3 ++ mapsZeroB 4)))

private def perms43 : List (Nat × Nat × Nat) :=
  n4.foldl (fun acc x =>
    n4.foldl (fun acc y =>
      n4.foldl (fun acc z =>
        if x != y && x != z && y != z then (x, y, z) :: acc else acc) acc) acc) []

private def mapsFor3 (u : Nat) : List Map16 :=
  match u with
  | 3 => perms43.foldl (fun acc (x, y, z) => mkMap16 x y z 0 0 :: acc) []
  | 5 => perms43.foldl (fun acc (x, y, z) => mkMap16 x y 0 z 0 :: acc) []
  | 6 => perms43.foldl (fun acc (x, y, z) => mkMap16 x 0 y z 0 :: acc) []
  | 9 => perms43.foldl (fun acc (x, y, z) => mkMap16 x y 0 0 z :: acc) []
  | 10 => perms43.foldl (fun acc (x, y, z) => mkMap16 x 0 y 0 z :: acc) []
  | _ => perms43.foldl (fun acc (x, y, z) => mkMap16 x 0 0 y z :: acc) []

private def initMaps3 (d1 : M16) : List Map16 :=
  (if d1.b3 then mapsFor3 3 else []) ++
  ((if d1.b5 then mapsFor3 5 else []) ++
  ((if d1.b6 then mapsFor3 6 else []) ++
  ((if d1.b9 then mapsFor3 9 else []) ++
  ((if d1.b10 then mapsFor3 10 else []) ++
  ((if d1.b12 then mapsFor3 12 else []) ++ mapsZero)))))

private lemma mem_foldl_cons {α β : Type} {f : List β → α → List β}
    (hmono : ∀ acc x y, y ∈ acc → y ∈ f acc x) :
    ∀ (xs : List α) (acc : List β) {y : β}, y ∈ acc → y ∈ xs.foldl f acc
  | [], _, _, hy => hy
  | x :: xs, acc, _, hy => mem_foldl_cons hmono xs (f acc x) (hmono acc x _ hy)

private lemma mem_foldl_step {α β : Type} {f : List β → α → List β}
    (hmono : ∀ acc x y, y ∈ acc → y ∈ f acc x) :
    ∀ (xs : List α) (acc : List β) {a : α} {y : β},
      a ∈ xs → (∀ acc', y ∈ f acc' a) → y ∈ xs.foldl f acc
  | [], _, _, _, ha, _ => by cases ha
  | x :: xs, acc, a, y, ha, hstep => by
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact mem_foldl_cons hmono xs (f acc a) (hstep acc)
    · exact mem_foldl_step hmono xs (f acc x) hrest hstep

private lemma mem_n5 (x : Fin 5) : x.val ∈ n5 := by
  fin_cases x <;> simp [n5]

private lemma mem_n4 {x : Fin 5} (hx : x ≠ 0) : x.val ∈ n4 := by
  fin_cases x <;> simp_all [n4]

private lemma mem_mapsZero {b c d e : Fin 5}
    (hr : isRank4 0 b.val c.val d.val e.val = true) :
    mkMap16 0 b.val c.val d.val e.val ∈ mapsZero := by
  have hb_in : mkMap16 0 b.val c.val d.val e.val ∈ mapsZeroB b.val := by
    unfold mapsZeroB
    have hme : ∀ acc (e' : Nat) y, y ∈ acc →
        y ∈ (if isRank4 0 b.val c.val d.val e' then mkMap16 0 b.val c.val d.val e' :: acc else acc) := by
      intro acc e' y hy; split <;> simp [hy]
    have hmd : ∀ acc (c' d' : Nat) y, y ∈ acc →
        y ∈ n5.foldl (fun acc e' =>
          if isRank4 0 b.val c' d' e' then mkMap16 0 b.val c' d' e' :: acc else acc) acc := by
      intro acc c' d' y hy
      exact mem_foldl_cons (fun a x z hz => by split <;> simp [hz]) n5 acc hy
    have hmc : ∀ acc (c' : Nat) y, y ∈ acc →
        y ∈ n5.foldl (fun acc d' =>
          n5.foldl (fun acc e' =>
            if isRank4 0 b.val c' d' e' then mkMap16 0 b.val c' d' e' :: acc else acc) acc) acc := by
      intro acc c' y hy
      exact mem_foldl_cons (fun a x z hz => hmd a c' x z hz) n5 acc hy
    refine mem_foldl_step hmc n5 [] (mem_n5 c) (fun acc1 => ?_)
    refine mem_foldl_step (fun a x z hz => hmd a c.val x z hz) n5 acc1 (mem_n5 d) (fun acc2 => ?_)
    refine mem_foldl_step hme n5 acc2 (mem_n5 e) (fun acc3 => ?_)
    simp [hr]
  unfold mapsZero
  simp only [List.mem_append]
  fin_cases b
  · exact Or.inl hb_in
  · exact Or.inr (Or.inl hb_in)
  · exact Or.inr (Or.inr (Or.inl hb_in))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hb_in)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hb_in)))

private lemma mem_perms43 {x y z : Fin 5} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x.val, y.val, z.val) ∈ perms43 := by
  unfold perms43
  have hm3 : ∀ (a b : Nat) acc (c : Nat) p, p ∈ acc →
      p ∈ (if a != b && a != c && b != c then (a, b, c) :: acc else acc) := by
    intro a b acc c p hp; split <;> simp [hp]
  have hm2 : ∀ (a : Nat) acc (b : Nat) p, p ∈ acc →
      p ∈ n4.foldl (fun acc c => if a != b && a != c && b != c then (a, b, c) :: acc else acc) acc := by
    intro a acc b p hp; exact mem_foldl_cons (hm3 a b) n4 acc hp
  have hm1 : ∀ acc (a : Nat) p, p ∈ acc →
      p ∈ n4.foldl (fun acc b =>
        n4.foldl (fun acc c => if a != b && a != c && b != c then (a, b, c) :: acc else acc) acc) acc := by
    intro acc a p hp; exact mem_foldl_cons (hm2 a) n4 acc hp
  refine mem_foldl_step hm1 n4 [] (mem_n4 hx) (fun acc1 => ?_)
  refine mem_foldl_step (hm2 x.val) n4 acc1 (mem_n4 hy) (fun acc2 => ?_)
  refine mem_foldl_step (hm3 x.val y.val) n4 acc2 (mem_n4 hz) (fun acc3 => ?_)
  have hcond : (x.val != y.val && x.val != z.val && y.val != z.val) = true := by
    simp [bne_iff_ne, Fin.val_inj, hxy, hxz, hyz]
  simp [hcond]

private lemma mem_mapsFor3_fold {fn : Nat × Nat × Nat → Map16} {p : Nat × Nat × Nat}
    (hp : p ∈ perms43) :
    fn p ∈ perms43.foldl (fun acc q => fn q :: acc) [] := by
  exact mem_foldl_step (fun acc q y hy => List.mem_cons_of_mem _ hy) perms43 [] hp (fun acc => List.mem_cons_self)

private lemma mem_initMaps3 {d1 : M16} {f : Fin 5 → Fin 5}
    (hr : 4 ≤ (Finset.univ.image f).card)
    (hp : M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull M16.empty) d1 = true)
    (h7 : d1.b7 = false) (h11 : d1.b11 = false) (h13 : d1.b13 = false)
    (h14 : d1.b14 = false) (h15 : d1.b15 = false) :
    mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val ∈ initMaps3 d1 := by
  by_cases hf0 : f 0 = 0
  · have hrank := isRank4_of_card f hr
    rw [hf0] at hrank ⊢
    have hm : mkMap16 0 (f 1).val (f 2).val (f 3).val (f 4).val ∈ mapsZero := mem_mapsZero hrank
    unfold initMaps3
    simp only [List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))
  · -- f 0 ≠ 0: let U = {x | f x ≠ 0}; |U| ≥ 3 and U ∈ d1, so U is one of the 6 triples
    let U : Finset (Fin 5) := Finset.univ.filter fun x => f x ≠ 0
    have h0U : (0 : Fin 5) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩
    have hcardU : 3 ≤ U.card := by
      have inc : Finset.univ.image f ⊆ insert (0 : Fin 5) (U.image f) := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx : f x = 0
        · exact Finset.mem_insert.mpr (Or.inl hx)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩))
      have h1 := hr.trans (Finset.card_le_card inc)
      have h2 := Finset.card_insert_le (0 : Fin 5) (U.image f)
      have h3 : (U.image f).card ≤ U.card := Finset.card_image_le
      omega
    obtain ⟨u, hu⟩ := exists_toSet U h0U
    have h0not : (0 : Fin 5) ∉ (toSet u).image f := by
      rw [hu]; intro hm
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp hx).2 hfx
    have hget : d1.get u = true := by
      have hsub := (M16.sub_iff _ _).mp hp u
      rw [Map16.pull_get, mkMap16_get, setCode_eq_16_of_notMem h0not] at hsub
      exact hsub rfl
    have hUcard : 3 ≤ (toSet u).card := by rw [hu]; exact hcardU
    have hf_inj3 : ∀ a b c : Fin 5, U = {a, b, c} →
        f a ≠ 0 ∧ f b ≠ 0 ∧ f c ≠ 0 ∧ f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
      intro a b c hUeq
      have hfa : f a ≠ 0 := (Finset.mem_filter.mp (hUeq.symm ▸ by simp : a ∈ U)).2
      have hfb : f b ≠ 0 := (Finset.mem_filter.mp (hUeq.symm ▸ by simp : b ∈ U)).2
      have hfc : f c ≠ 0 := (Finset.mem_filter.mp (hUeq.symm ▸ by simp : c ∈ U)).2
      have him : Finset.univ.image f ⊆ {0, f a, f b, f c} := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hx : f x = 0
        · simp [hx]
        · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          rw [hUeq] at hxU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxU ⊢
          rcases hxU with rfl | rfl | rfl <;> simp
      have hc4 : 4 ≤ ({(0 : Fin 5), f a, f b, f c} : Finset (Fin 5)).card :=
        hr.trans (Finset.card_le_card him)
      refine ⟨hfa, hfb, hfc, ?_, ?_, ?_⟩
      · intro heq
        have hle : ({(0 : Fin 5), f a, f b, f c} : Finset (Fin 5)).card ≤ 3 := by
          rw [heq]
          have : ({(0 : Fin 5), f b, f b, f c} : Finset (Fin 5)) = {0, f b, f c} := by ext z; simp
          rw [this]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        omega
      · intro heq
        have hle : ({(0 : Fin 5), f a, f b, f c} : Finset (Fin 5)).card ≤ 3 := by
          rw [heq]
          have : ({(0 : Fin 5), f c, f b, f c} : Finset (Fin 5)) = {0, f b, f c} := by ext z; simp
          rw [this]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        omega
      · intro heq
        have hle : ({(0 : Fin 5), f a, f b, f c} : Finset (Fin 5)).card ≤ 3 := by
          rw [heq]
          have : ({(0 : Fin 5), f a, f c, f c} : Finset (Fin 5)) = {0, f a, f c} := by ext z; simp
          rw [this]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        omega
    have hnot : ∀ x : Fin 5, x ∉ U → f x = 0 := by
      intro x hx
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    fin_cases u
    · exfalso; simp [toSet] at hUcard
    · exfalso; simp [toSet] at hUcard
    · exfalso; simp [toSet] at hUcard
    · -- u = 3: U = {0, 1, 2}
      have hUeq : U = {0, 1, 2} := by simpa [toSet] using hu.symm
      have hf3 : f 3 = 0 := hnot 3 (by rw [hUeq]; decide)
      have hf4 : f 4 = 0 := hnot 4 (by rw [hUeq]; decide)
      obtain ⟨h0, h1, h2, h01, h02, h12⟩ := hf_inj3 0 1 2 hUeq
      have hm : mkMap16 (f 0).val (f 1).val (f 2).val 0 0 ∈ mapsFor3 3 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x y z 0 0) (mem_perms43 h0 h1 h2 h01 h02 h12)
      rw [hf3, hf4]
      have hb : d1.b3 = true := hget
      unfold initMaps3; simp [hb, hm]
    · exfalso; simp [toSet] at hUcard
    · -- u = 5: U = {0, 1, 3}
      have hUeq : U = {0, 1, 3} := by simpa [toSet] using hu.symm
      have hf2 : f 2 = 0 := hnot 2 (by rw [hUeq]; decide)
      have hf4 : f 4 = 0 := hnot 4 (by rw [hUeq]; decide)
      obtain ⟨h0, h1, h3, h01, h03, h13⟩ := hf_inj3 0 1 3 hUeq
      have hm : mkMap16 (f 0).val (f 1).val 0 (f 3).val 0 ∈ mapsFor3 5 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x y 0 z 0) (mem_perms43 h0 h1 h3 h01 h03 h13)
      rw [hf2, hf4]
      have hb : d1.b5 = true := hget
      unfold initMaps3; simp [hb, hm]
    · -- u = 6: U = {0, 2, 3}
      have hUeq : U = {0, 2, 3} := by simpa [toSet] using hu.symm
      have hf1 : f 1 = 0 := hnot 1 (by rw [hUeq]; decide)
      have hf4 : f 4 = 0 := hnot 4 (by rw [hUeq]; decide)
      obtain ⟨h0, h2, h3, h02, h03, h23⟩ := hf_inj3 0 2 3 hUeq
      have hm : mkMap16 (f 0).val 0 (f 2).val (f 3).val 0 ∈ mapsFor3 6 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x 0 y z 0) (mem_perms43 h0 h2 h3 h02 h03 h23)
      rw [hf1, hf4]
      have hb : d1.b6 = true := hget
      unfold initMaps3; simp [hb, hm]
    · exfalso; simp [M16.get, h7] at hget
    · exfalso; simp [toSet] at hUcard
    · -- u = 9: U = {0, 1, 4}
      have hUeq : U = {0, 1, 4} := by simpa [toSet] using hu.symm
      have hf2 : f 2 = 0 := hnot 2 (by rw [hUeq]; decide)
      have hf3 : f 3 = 0 := hnot 3 (by rw [hUeq]; decide)
      obtain ⟨h0, h1, h4, h01, h04, h14⟩ := hf_inj3 0 1 4 hUeq
      have hm : mkMap16 (f 0).val (f 1).val 0 0 (f 4).val ∈ mapsFor3 9 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x y 0 0 z) (mem_perms43 h0 h1 h4 h01 h04 h14)
      rw [hf2, hf3]
      have hb : d1.b9 = true := hget
      unfold initMaps3; simp [hb, hm]
    · -- u = 10: U = {0, 2, 4}
      have hUeq : U = {0, 2, 4} := by simpa [toSet] using hu.symm
      have hf1 : f 1 = 0 := hnot 1 (by rw [hUeq]; decide)
      have hf3 : f 3 = 0 := hnot 3 (by rw [hUeq]; decide)
      obtain ⟨h0, h2, h4, h02, h04, h24⟩ := hf_inj3 0 2 4 hUeq
      have hm : mkMap16 (f 0).val 0 (f 2).val 0 (f 4).val ∈ mapsFor3 10 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x 0 y 0 z) (mem_perms43 h0 h2 h4 h02 h04 h24)
      rw [hf1, hf3]
      have hb : d1.b10 = true := hget
      unfold initMaps3; simp [hb, hm]
    · exfalso; simp [M16.get, h11] at hget
    · -- u = 12: U = {0, 3, 4}
      have hUeq : U = {0, 3, 4} := by simpa [toSet] using hu.symm
      have hf1 : f 1 = 0 := hnot 1 (by rw [hUeq]; decide)
      have hf2 : f 2 = 0 := hnot 2 (by rw [hUeq]; decide)
      obtain ⟨h0, h3, h4, h03, h04, h34⟩ := hf_inj3 0 3 4 hUeq
      have hm : mkMap16 (f 0).val 0 0 (f 3).val (f 4).val ∈ mapsFor3 12 :=
        mem_mapsFor3_fold (fn := fun (x, y, z) => mkMap16 x 0 0 y z) (mem_perms43 h0 h3 h4 h03 h04 h34)
      rw [hf1, hf2]
      have hb : d1.b12 = true := hget
      unfold initMaps3; simp [hb, hm]
    · exfalso; simp [M16.get, h13] at hget
    · exfalso; simp [M16.get, h14] at hget
    · exfalso; simp [M16.get, h15] at hget

/-- Recursive refutation engine and its soundness proof. -/
private def hasDeadPair (hi lo : M16) (valid : List (Map16 × M16)) : Bool :=
  (hi.b0 && !lo.b0 && !(any4 (fun p => lo.hit p.1.i0) valid)) ||
  (hi.b1 && !lo.b1 && !(any4 (fun p => lo.hit p.1.i1) valid)) ||
  (hi.b2 && !lo.b2 && !(any4 (fun p => lo.hit p.1.i2) valid)) ||
  (hi.b3 && !lo.b3 && !(any4 (fun p => lo.hit p.1.i3) valid)) ||
  (hi.b4 && !lo.b4 && !(any4 (fun p => lo.hit p.1.i4) valid)) ||
  (hi.b5 && !lo.b5 && !(any4 (fun p => lo.hit p.1.i5) valid)) ||
  (hi.b6 && !lo.b6 && !(any4 (fun p => lo.hit p.1.i6) valid)) ||
  (hi.b7 && !lo.b7 && !(any4 (fun p => lo.hit p.1.i7) valid)) ||
  (hi.b8 && !lo.b8 && !(any4 (fun p => lo.hit p.1.i8) valid)) ||
  (hi.b9 && !lo.b9 && !(any4 (fun p => lo.hit p.1.i9) valid)) ||
  (hi.b10 && !lo.b10 && !(any4 (fun p => lo.hit p.1.i10) valid)) ||
  (hi.b11 && !lo.b11 && !(any4 (fun p => lo.hit p.1.i11) valid)) ||
  (hi.b12 && !lo.b12 && !(any4 (fun p => lo.hit p.1.i12) valid)) ||
  (hi.b13 && !lo.b13 && !(any4 (fun p => lo.hit p.1.i13) valid)) ||
  (hi.b14 && !lo.b14 && !(any4 (fun p => lo.hit p.1.i14) valid)) ||
  (hi.b15 && !lo.b15 && !(any4 (fun p => lo.hit p.1.i15) valid))

private lemma hasDeadPair_sound {hi lo : M16} {valid : List (Map16 × M16)}
    (h : hasDeadPair hi lo valid = true) :
    ∃ u : Fin 16, hi.get u = true ∧ lo.get u = false ∧
      ∀ p ∈ valid, lo.hit (p.1.get u) = false := by
  simp only [hasDeadPair, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15)
  · exact ⟨0, h0.1.1, h0.1.2, fun p hp => any4_eq_false h0.2 hp⟩
  · exact ⟨1, h1.1.1, h1.1.2, fun p hp => any4_eq_false h1.2 hp⟩
  · exact ⟨2, h2.1.1, h2.1.2, fun p hp => any4_eq_false h2.2 hp⟩
  · exact ⟨3, h3.1.1, h3.1.2, fun p hp => any4_eq_false h3.2 hp⟩
  · exact ⟨4, h4.1.1, h4.1.2, fun p hp => any4_eq_false h4.2 hp⟩
  · exact ⟨5, h5.1.1, h5.1.2, fun p hp => any4_eq_false h5.2 hp⟩
  · exact ⟨6, h6.1.1, h6.1.2, fun p hp => any4_eq_false h6.2 hp⟩
  · exact ⟨7, h7.1.1, h7.1.2, fun p hp => any4_eq_false h7.2 hp⟩
  · exact ⟨8, h8.1.1, h8.1.2, fun p hp => any4_eq_false h8.2 hp⟩
  · exact ⟨9, h9.1.1, h9.1.2, fun p hp => any4_eq_false h9.2 hp⟩
  · exact ⟨10, h10.1.1, h10.1.2, fun p hp => any4_eq_false h10.2 hp⟩
  · exact ⟨11, h11.1.1, h11.1.2, fun p hp => any4_eq_false h11.2 hp⟩
  · exact ⟨12, h12.1.1, h12.1.2, fun p hp => any4_eq_false h12.2 hp⟩
  · exact ⟨13, h13.1.1, h13.1.2, fun p hp => any4_eq_false h13.2 hp⟩
  · exact ⟨14, h14.1.1, h14.1.2, fun p hp => any4_eq_false h14.2 hp⟩
  · exact ⟨15, h15.1.1, h15.1.2, fun p hp => any4_eq_false h15.2 hp⟩

private def hasDeadLayer (seq : List M16) (valid : List (Map16 × M16)) : Bool :=
  match seq with
  | hi :: lo :: rest => hasDeadPair hi lo valid || hasDeadLayer (lo :: rest) valid
  | _ => false

private def noUseful (dk : M16) (valid : List (Map16 × M16)) : Bool :=
  all4 (fun p => M16.sub p.2 dk) valid

private def refuteH1 : Nat → Nat → List M16 → List Map16 → List M16 → Bool
  | 0, _, seq, active, _ =>
    let valid := filterMap4 (fun g => some (g, M16.empty)) active []
    hasDeadLayer seq valid
  | fuel + 1, k, seq, active, dc =>
    match seq with
    | [] => false
    | dk :: _ =>
      let cap := 8 + k
      let valid := filterMap4 (fun g =>
        let p := g.pull dk
        if (M16.or dk p).pop ≤ cap then some (g, p) else none) active []
      if hasDeadLayer seq valid then true
      else if noUseful dk valid then true
      else
        let reach := foldOr4 dk valid
        let cands := filterMap4 (fun nxt =>
          if M16.sub dk nxt && (nxt != dk) && (nxt.pop ≤ cap) && M16.sub nxt reach
          then some nxt else none) dc []
        all4 (fun nxt =>
          let nextActive := filterMap4 (fun p =>
            if M16.sub p.2 nxt then some p.1 else none) valid []
          refuteH1 fuel (k + 1) (nxt :: seq) nextActive dc) cands

private def initActive (d1 : M16) : List Map16 :=
  let f := fun g : Map16 =>
    let p := g.pull d1
    if (M16.or d1 p).pop ≤ 9 then some g else none
  let acc := filterMap4 f (mapsZeroB 0) []
  let acc := filterMap4 f (mapsZeroB 1) acc
  let acc := filterMap4 f (mapsZeroB 2) acc
  let acc := filterMap4 f (mapsZeroB 3) acc
  let acc := filterMap4 f (mapsZeroB 4) acc
  let acc := if d1.b3 then filterMap4 f (mapsFor3 3) acc else acc
  let acc := if d1.b5 then filterMap4 f (mapsFor3 5) acc else acc
  let acc := if d1.b6 then filterMap4 f (mapsFor3 6) acc else acc
  let acc := if d1.b9 then filterMap4 f (mapsFor3 9) acc else acc
  let acc := if d1.b10 then filterMap4 f (mapsFor3 10) acc else acc
  if d1.b12 then filterMap4 f (mapsFor3 12) acc else acc

private lemma mem_mapsZero_split {g : Map16} (hz : g ∈ mapsZero) :
    g ∈ mapsZeroB 0 ∨ g ∈ mapsZeroB 1 ∨ g ∈ mapsZeroB 2 ∨
    g ∈ mapsZeroB 3 ∨ g ∈ mapsZeroB 4 := by
  simpa only [mapsZero, List.mem_append] using hz

private lemma mem_initActive {d1 : M16} {g : Map16}
    (hg : g ∈ initMaps3 d1)
    (hpop : (M16.or d1 (g.pull d1)).pop ≤ 9) :
    g ∈ initActive d1 := by
  let f := fun g : Map16 =>
    let p := g.pull d1
    if (M16.or d1 p).pop ≤ 9 then some g else none
  have hfg : f g = some g := by dsimp only [f]; simp [hpop]
  have hlift : ∀ (c : Bool) (xs acc : List Map16), g ∈ acc →
      g ∈ (if c then filterMap4 f xs acc else acc) := by
    intro c xs acc ha; split <;> [exact mem_filterMap4_acc xs acc ha; exact ha]
  unfold initActive
  change g ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
  unfold initMaps3 at hg
  simp only [List.mem_append] at hg
  rcases hg with h3 | h5 | h6 | h9 | h10 | h12 | hz
  · split at h3
    · rename_i hb3
      apply hlift; apply hlift; apply hlift; apply hlift; apply hlift
      rw [if_pos hb3]; exact mem_filterMap4_of _ _ h3 hfg
    · cases h3
  · split at h5
    · rename_i hb5
      apply hlift; apply hlift; apply hlift; apply hlift
      rw [if_pos hb5]; exact mem_filterMap4_of _ _ h5 hfg
    · cases h5
  · split at h6
    · rename_i hb6
      apply hlift; apply hlift; apply hlift
      rw [if_pos hb6]; exact mem_filterMap4_of _ _ h6 hfg
    · cases h6
  · split at h9
    · rename_i hb9
      apply hlift; apply hlift
      rw [if_pos hb9]; exact mem_filterMap4_of _ _ h9 hfg
    · cases h9
  · split at h10
    · rename_i hb10
      apply hlift
      rw [if_pos hb10]; exact mem_filterMap4_of _ _ h10 hfg
    · cases h10
  · split at h12
    · rename_i hb12
      rw [if_pos hb12]; exact mem_filterMap4_of _ _ h12 hfg
    · cases h12
  · have hzb := mem_mapsZero_split hz
    apply hlift; apply hlift; apply hlift; apply hlift; apply hlift; apply hlift
    rcases hzb with h0 | h1 | h2 | h3 | h4
    · exact mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _
        (mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h0 hfg))))
    · exact mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _
        (mem_filterMap4_of _ _ h1 hfg)))
    · exact mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h2 hfg))
    · exact mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h3 hfg)
    · exact mem_filterMap4_of _ _ h4 hfg

private def checkH1 (d1 : M16) : Bool :=
  let dc := filterMap4 (fun m => if M16.sub d1 m && (m.pop ≤ 12) then some m else none) allDC []
  refuteH1 4 1 [d1, M16.empty] (initActive d1) dc

private def SeqMatch (D : Fin 6 → Finset (Finset (Fin 5))) : Nat → List M16 → Prop
  | 0, [m0] => m0 = encM (D 0)
  | k + 1, mk :: rest => ∃ (hk : k + 1 < 6), mk = encM (D ⟨k + 1, hk⟩) ∧ SeqMatch D k rest
  | _, _ => False

private lemma hasDeadLayer_sound {D : Fin 6 → Finset (Finset (Fin 5))}
    {k : Nat} {seq : List M16} {valid : List (Map16 × M16)}
    (hseq : SeqMatch D k seq)
    (hdead : hasDeadLayer seq valid = true) :
    ∃ (j : Fin 5) (u : Fin 16),
      (encM (D j.succ)).get u = true ∧ (encM (D j.castSucc)).get u = false ∧
      ∀ p ∈ valid, (encM (D j.castSucc)).hit (p.1.get u) = false := by
  induction k generalizing seq with
  | zero =>
    cases seq with
    | nil => cases hseq
    | cons m0 rest =>
      cases rest with
      | nil => simp [hasDeadLayer] at hdead
      | cons _ _ => cases hseq
  | succ k ih =>
    cases seq with
    | nil => cases hseq
    | cons mk rest =>
      obtain ⟨hk, rfl, hrest⟩ := hseq
      cases rest with
      | nil =>
        cases k <;> cases hrest
      | cons mprev tail =>
        have hprev_eq : mprev = encM (D (⟨k, by omega⟩ : Fin 5).castSucc) := by
          cases k with
          | zero =>
            cases tail with
            | nil => exact hrest
            | cons _ _ => cases hrest
          | succ k' =>
            obtain ⟨_, heq, _⟩ := hrest
            exact heq
        simp only [hasDeadLayer, Bool.or_eq_true] at hdead
        rcases hdead with hhere | hrec
        · obtain ⟨u, hu1, hu2, hno⟩ := hasDeadPair_sound hhere
          refine ⟨⟨k, by omega⟩, u, ?_, ?_, ?_⟩
          · exact hu1
          · rw [← hprev_eq]; exact hu2
          · rw [← hprev_eq]; exact hno
        · exact ih hrest hrec

private lemma refuteH1_sound
    (D : Fin 6 → Finset (Finset (Fin 5)))
    (h0 : ∀ S, S ∈ D 0 ↔ (0 : Fin 5) ∉ S)
    (hcap : ∀ i : Fin 6, (D i).card ≤ 23 + i.val)
    (hdown : ∀ i : Fin 6, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (hstep : ∀ i : Fin 5, D i.castSucc ⊂ D i.succ)
    (hmaps : ∀ i : Fin 5, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ)
    (dc : List M16)
    (hdc : ∀ m : M16, m.isDC = true → M16.sub (encM (D 1)) m = true → m.pop ≤ 12 → m ∈ dc) :
    ∀ (fuel k : Nat) (seq : List M16) (active : List Map16),
      fuel + k = 5 → 1 ≤ k →
      SeqMatch D k seq →
      (∀ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card →
        (∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
        mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val ∈ active) →
      refuteH1 fuel k seq active dc = true → False := by
  have hmono : ∀ a b : Fin 6, a ≤ b → D a ⊆ D b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hgen : ∀ (n : Nat) (x : Fin 6) (hx : x.val + n < 6), D x ⊆ D ⟨x.val + n, hx⟩ := by
      intro n
      induction n with
      | zero => intro x hx; exact subset_rfl
      | succ n ih =>
        intro x hx
        exact (ih x (by omega)).trans (hstep ⟨x.val + n, by omega⟩).1
    have := hgen d a (by omega)
    have hbe : (⟨a.val + d, by omega⟩ : Fin 6) = b := Fin.ext (by dsimp only; omega)
    rwa [hbe] at this
  have hzero_all : ∀ i : Fin 6, ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S ∈ D i := by
    intro i S hS
    exact hmono 0 i (Fin.zero_le i) ((h0 S).mpr hS)
  have hpull_sub : ∀ (f : Fin 5 → Fin 5) (j : Fin 5),
      (∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
      M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull
        (encM (D j.castSucc))) (encM (D j.succ)) = true := by
    intro f j hfj
    rw [M16.sub_iff]
    intro u hu
    rw [Map16.pull_get, mkMap16_get, hit_encM_setCode _ (hzero_all j.castSucc)] at hu
    rw [get_encM, decide_eq_true_eq]
    exact hfj (toSet u) hu
  intro fuel
  induction fuel with
  | zero =>
    intro k seq active hfk hk1 hseq hact href
    dsimp only [refuteH1] at href
    obtain ⟨j, u, hu1, hu2, hno⟩ := hasDeadLayer_sound hseq href
    rw [get_encM, decide_eq_true_eq] at hu1
    rw [get_encM, decide_eq_false_iff_not] at hu2
    obtain ⟨f, hrf, hsf, hfv⟩ := hmaps j (toSet u) hu1 hu2
    have hg : mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val ∈ active :=
      hact f hrf hfv
    have hmem := mem_filterMap4_of (f := fun g => some (g, M16.empty)) active [] hg rfl
    have hfalse := hno _ hmem
    rw [mkMap16_get] at hfalse
    have htrue : (encM (D j.castSucc)).hit (setCode ((toSet u).image f)) = true :=
      (hit_encM_setCode _ (hzero_all j.castSucc) _).mpr hsf
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  | succ fuel ih =>
    intro k seq active hfk hk1 hseq hact href
    have hk_lt5 : k < 5 := by omega
    cases seq with
    | nil => cases k <;> cases hseq
    | cons dk rest =>
      have hdk : dk = encM (D ⟨k, by omega⟩) := by
        cases k with
        | zero => omega
        | succ k' => obtain ⟨_, heq, _⟩ := hseq; exact heq
      dsimp only [refuteH1] at href
      set cap := 8 + k
      set valid := filterMap4 (fun g =>
        let p := g.pull dk
        if (M16.or dk p).pop ≤ cap then some (g, p) else none) active []
      have hvalid_of : ∀ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card →
          (∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
          (mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val,
            (mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull dk) ∈ valid := by
        intro f hrf hfv
        have hg := hact f hrf hfv
        have hpsub : M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull dk)
            (encM (D ⟨k + 1, by omega⟩)) = true := by
          rw [hdk]
          exact hpull_sub f ⟨k, hk_lt5⟩ (hfv ⟨k, hk_lt5⟩)
        have hdksub : M16.sub dk (encM (D ⟨k + 1, by omega⟩)) = true := by
          rw [hdk]
          exact sub_encM (hstep ⟨k, hk_lt5⟩).1
        have hor := M16.or_sub hdksub hpsub
        have hpop1 := M16.pop_le_of_sub hor
        have hcard := hcap ⟨k + 1, by omega⟩
        have henc_card := card_encM (D ⟨k + 1, by omega⟩) (hzero_all ⟨k + 1, by omega⟩)
        dsimp only at hcard
        have hpop_le : (M16.or dk ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull dk)).pop ≤ cap := by
          dsimp only [cap]; omega
        exact mem_filterMap4_of active [] hg (by simp [hpop_le])
      by_cases hdead : hasDeadLayer (dk :: rest) valid = true
      · obtain ⟨j, u, hu1, hu2, hno⟩ := hasDeadLayer_sound hseq hdead
        rw [get_encM, decide_eq_true_eq] at hu1
        rw [get_encM, decide_eq_false_iff_not] at hu2
        obtain ⟨f, hrf, hsf, hfv⟩ := hmaps j (toSet u) hu1 hu2
        have hfalse := hno _ (hvalid_of f hrf hfv)
        rw [mkMap16_get] at hfalse
        have htrue := (hit_encM_setCode _ (hzero_all j.castSucc) _).mpr hsf
        exact Bool.false_ne_true (hfalse.symm.trans htrue)
      · rw [if_neg hdead] at href
        by_cases hnou : noUseful dk valid = true
        · -- Every map in valid has pull ⊆ dk, contradicting D k ⊂ D (k+1)
          obtain ⟨S, hS1, hS0⟩ := Finset.exists_of_ssubset (hstep ⟨k, hk_lt5⟩)
          have h0S : (0 : Fin 5) ∈ S := by
            by_contra hn; exact hS0 (hzero_all ⟨k, by omega⟩ S hn)
          obtain ⟨u, rfl⟩ := exists_toSet S h0S
          obtain ⟨f, hrf, hsf, hfv⟩ := hmaps ⟨k, hk_lt5⟩ (toSet u) hS1 hS0
          have hmem := hvalid_of f hrf hfv
          have hsub := all4_eq_true hnou hmem
          have hgetu := (M16.sub_iff _ _).mp hsub u
          rw [Map16.pull_get, mkMap16_get, hdk,
            hit_encM_setCode _ (hzero_all ⟨k, by omega⟩)] at hgetu
          have ht : (encM (D ⟨k, by omega⟩)).get u = true := hgetu hsf
          rw [get_encM, decide_eq_true_eq] at ht
          exact hS0 ht
        · rw [if_neg hnou] at href
          set reach := foldOr4 dk valid
          set nxt := encM (D ⟨k + 1, by omega⟩)
          have hnxt_dc : nxt ∈ dc := by
            apply hdc nxt (isDC_encM _ (hdown _))
            · exact sub_encM (hmono 1 ⟨k + 1, by omega⟩ (by show 1 ≤ k + 1; omega))
            · have hc := hcap ⟨k + 1, by omega⟩
              have hec := card_encM (D ⟨k + 1, by omega⟩) (hzero_all ⟨k + 1, by omega⟩)
              dsimp only [nxt] at hc ⊢; omega
          have hnxt_sub : M16.sub dk nxt = true := by
            rw [hdk]; exact sub_encM (hstep ⟨k, hk_lt5⟩).1
          have hnxt_ne : (nxt != dk) = true := by
            rw [bne_iff_ne, hdk]
            exact (ne_encM_of_ssubset (hzero_all ⟨k, by omega⟩) (hstep ⟨k, hk_lt5⟩)).symm
          have hnxt_pop : nxt.pop ≤ cap := by
            have hc := hcap ⟨k + 1, by omega⟩
            have hec := card_encM (D ⟨k + 1, by omega⟩) (hzero_all ⟨k + 1, by omega⟩)
            dsimp only [cap, nxt] at hc ⊢; omega
          have hnxt_reach : M16.sub nxt reach = true := by
            rw [M16.sub_iff]
            intro u hu
            rw [get_encM, decide_eq_true_eq] at hu
            by_cases hduk : toSet u ∈ D ⟨k, by omega⟩
            · have hget_dk : dk.get u = true := by rw [hdk, get_encM, decide_eq_true hduk]
              exact (M16.sub_iff _ _).mp (sub_foldOr4_acc dk valid) u hget_dk
            · obtain ⟨f, hrf, hsf, hfv⟩ := hmaps ⟨k, hk_lt5⟩ (toSet u) hu hduk
              have hmem := hvalid_of f hrf hfv
              have hsub_r := sub_foldOr4_mem dk hmem
              apply (M16.sub_iff _ _).mp hsub_r u
              rw [Map16.pull_get, mkMap16_get, hdk,
                hit_encM_setCode _ (hzero_all ⟨k, by omega⟩)]
              exact hsf
          have hnxt_in : nxt ∈ filterMap4 (fun nxt' =>
              if M16.sub dk nxt' && (nxt' != dk) && (nxt'.pop ≤ cap) && M16.sub nxt' reach
              then some nxt' else none) dc [] := by
            exact mem_filterMap4_of dc [] hnxt_dc (by simp [hnxt_sub, hnxt_ne, hnxt_pop, hnxt_reach])
          have href_next := all4_eq_true href hnxt_in
          refine ih (k + 1) (nxt :: dk :: rest) _ (by omega) (by omega)
            ⟨by omega, rfl, hseq⟩ ?_ href_next
          intro f hrf hfv
          have hmem := hvalid_of f hrf hfv
          have hpsub : M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull dk)
              nxt = true := by
            rw [hdk]
            exact hpull_sub f ⟨k, hk_lt5⟩ (hfv ⟨k, hk_lt5⟩)
          exact mem_filterMap4_of valid [] hmem (by simp [hpsub])

/-- The 11 candidate masks for `D 1` after symmetry normalization. -/
private def h1d0 : M16 := ⟨true, true, true, true, true, false, false, false, true, false, false, false, true, false, false, false⟩
private def h1d1 : M16 := ⟨true, true, true, true, true, false, false, false, true, false, true, false, true, false, false, false⟩
private def h1d2 : M16 := ⟨true, true, true, true, true, false, false, false, true, true, false, false, true, false, false, false⟩
private def h1d3 : M16 := ⟨true, true, true, true, true, false, true, false, true, false, false, false, true, false, false, false⟩
private def h1d4 : M16 := ⟨true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false⟩
private def h1d5 : M16 := ⟨true, true, true, true, true, true, false, false, true, false, false, false, false, false, false, false⟩
private def h1d6 : M16 := ⟨true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, false⟩
private def h1d7 : M16 := ⟨true, true, true, true, true, true, false, false, true, false, true, false, false, false, false, false⟩
private def h1d8 : M16 := ⟨true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false⟩
private def h1d9 : M16 := ⟨true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false⟩
private def h1d10 : M16 := ⟨true, true, true, true, true, true, true, false, true, false, false, false, false, false, false, false⟩

private def h1D1List : List M16 :=
  filterMap4 (fun m =>
    if (m.pop ≤ 8) && !m.b7 && !m.b11 && !m.b13 && !m.b14 && !m.b15 &&
       m.b3 && (m.b12 || m.b5) then some m else none) allDC []

private theorem h1D1List_sub :
    all4 (fun m =>
      m == h1d0 || m == h1d1 || m == h1d2 || m == h1d3 || m == h1d4 || m == h1d5 ||
      m == h1d6 || m == h1d7 || m == h1d8 || m == h1d9 || m == h1d10) h1D1List = true := by
  decide

private lemma mem_take_or_drop {α : Type} (xs : List α) (n : Nat) {x : α} (hx : x ∈ xs) :
    x ∈ xs.take n ∨ x ∈ xs.drop n := by
  rw [← List.take_append_drop n xs, List.mem_append] at hx
  exact hx

private def initValidA (d1 : M16) : List (Map16 × M16) :=
  let f := fun g : Map16 =>
    let p := g.pull d1
    if (M16.or d1 p).pop ≤ 9 then some (g, p) else none
  let acc := filterMap4 f (mapsZeroB 0) []
  let acc := filterMap4 f (mapsZeroB 1) acc
  filterMap4 f (mapsZeroB 2) acc

private def initValidB (d1 : M16) : List (Map16 × M16) :=
  let f := fun g : Map16 =>
    let p := g.pull d1
    if (M16.or d1 p).pop ≤ 9 then some (g, p) else none
  let acc := filterMap4 f (mapsZeroB 3) []
  let acc := filterMap4 f (mapsZeroB 4) acc
  let acc := if d1.b3 then filterMap4 f (mapsFor3 3) acc else acc
  let acc := if d1.b5 then filterMap4 f (mapsFor3 5) acc else acc
  let acc := if d1.b6 then filterMap4 f (mapsFor3 6) acc else acc
  let acc := if d1.b9 then filterMap4 f (mapsFor3 9) acc else acc
  let acc := if d1.b10 then filterMap4 f (mapsFor3 10) acc else acc
  if d1.b12 then filterMap4 f (mapsFor3 12) acc else acc

private lemma mem_initValidAB {d1 : M16} {g : Map16}
    (hg : g ∈ initMaps3 d1)
    (hpop : (M16.or d1 (g.pull d1)).pop ≤ 9) :
    (g, g.pull d1) ∈ initValidA d1 ∨ (g, g.pull d1) ∈ initValidB d1 := by
  let f := fun g : Map16 =>
    let p := g.pull d1
    if (M16.or d1 p).pop ≤ 9 then some (g, p) else none
  have hfg : f g = some (g, g.pull d1) := by dsimp only [f]; simp [hpop]
  have hlift : ∀ (c : Bool) (xs : List Map16) (acc : List (Map16 × M16)),
      (g, g.pull d1) ∈ acc →
      (g, g.pull d1) ∈ (if c then filterMap4 f xs acc else acc) := by
    intro c xs acc ha; split <;> [exact mem_filterMap4_acc xs acc ha; exact ha]
  unfold initMaps3 at hg
  simp only [List.mem_append] at hg
  rcases hg with h3 | h5 | h6 | h9 | h10 | h12 | hz
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h3
    · rename_i hb3
      apply hlift; apply hlift; apply hlift; apply hlift; apply hlift
      rw [if_pos hb3]; exact mem_filterMap4_of _ _ h3 hfg
    · cases h3
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h5
    · rename_i hb5
      apply hlift; apply hlift; apply hlift; apply hlift
      rw [if_pos hb5]; exact mem_filterMap4_of _ _ h5 hfg
    · cases h5
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h6
    · rename_i hb6
      apply hlift; apply hlift; apply hlift
      rw [if_pos hb6]; exact mem_filterMap4_of _ _ h6 hfg
    · cases h6
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h9
    · rename_i hb9
      apply hlift; apply hlift
      rw [if_pos hb9]; exact mem_filterMap4_of _ _ h9 hfg
    · cases h9
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h10
    · rename_i hb10
      apply hlift
      rw [if_pos hb10]; exact mem_filterMap4_of _ _ h10 hfg
    · cases h10
  · right; unfold initValidB
    change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
    split at h12
    · rename_i hb12
      rw [if_pos hb12]; exact mem_filterMap4_of _ _ h12 hfg
    · cases h12
  · rcases mem_mapsZero_split hz with h0 | h1 | h2 | h3 | h4
    · left; unfold initValidA
      exact mem_filterMap4_acc _ _ (mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h0 hfg))
    · left; unfold initValidA
      exact mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h1 hfg)
    · left; unfold initValidA
      exact mem_filterMap4_of _ _ h2 hfg
    · right; unfold initValidB
      change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
      apply hlift; apply hlift; apply hlift; apply hlift; apply hlift; apply hlift
      exact mem_filterMap4_acc _ _ (mem_filterMap4_of _ _ h3 hfg)
    · right; unfold initValidB
      change (g, g.pull d1) ∈ (if d1.b12 then filterMap4 f (mapsFor3 12) _ else _)
      apply hlift; apply hlift; apply hlift; apply hlift; apply hlift; apply hlift
      exact mem_filterMap4_of _ _ h4 hfg

private def dcOfH1 (d1 : M16) : List M16 :=
  filterMap4 (fun m => if M16.sub d1 m && (m.pop ≤ 12) then some m else none) allDC []

private def h1d4Reach1 : M16 :=
  ⟨true, true, true, true, true, true, true, true,
   true, true, true, false, true, false, false, false⟩

private def checkReachChunk (d1 target : M16) (xs : List Map16) : Bool :=
  all4 (fun g =>
    let p := g.pull d1
    !decide ((M16.or d1 p).pop ≤ 9) || M16.sub p target) xs

private theorem h1d4_reach_z0 : checkReachChunk h1d4 h1d4Reach1 (mapsZeroB 0) = true := by decide
private theorem h1d4_reach_z1 : checkReachChunk h1d4 h1d4Reach1 (mapsZeroB 1) = true := by decide
private theorem h1d4_reach_z2 : checkReachChunk h1d4 h1d4Reach1 (mapsZeroB 2) = true := by decide
private theorem h1d4_reach_z3 : checkReachChunk h1d4 h1d4Reach1 (mapsZeroB 3) = true := by decide
private theorem h1d4_reach_z4 : checkReachChunk h1d4 h1d4Reach1 (mapsZeroB 4) = true := by decide
private theorem h1d4_reach_3 : checkReachChunk h1d4 h1d4Reach1 (mapsFor3 3) = true := by decide
private theorem h1d4_reach_5 : checkReachChunk h1d4 h1d4Reach1 (mapsFor3 5) = true := by decide

private lemma h1d4_pull_sub_reach {g : Map16} (hg : g ∈ initMaps3 h1d4)
    (hpop : (M16.or h1d4 (g.pull h1d4)).pop ≤ 9) :
    M16.sub (g.pull h1d4) h1d4Reach1 = true := by
  have fromChunk : ∀ {xs : List Map16}, checkReachChunk h1d4 h1d4Reach1 xs = true → g ∈ xs →
      M16.sub (g.pull h1d4) h1d4Reach1 = true := by
    intro xs hchk hgx
    have h := all4_eq_true hchk hgx
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h.resolve_left (not_not.mpr hpop)
  unfold initMaps3 at hg
  simp only [h1d4, List.mem_append, ↓reduceIte, Bool.false_eq_true, List.not_mem_nil, false_or] at hg
  rcases hg with h3 | h5 | hz
  · exact fromChunk h1d4_reach_3 h3
  · exact fromChunk h1d4_reach_5 h5
  · rcases mem_mapsZero_split hz with h0 | h1 | h2 | h3 | h4
    · exact fromChunk h1d4_reach_z0 h0
    · exact fromChunk h1d4_reach_z1 h1
    · exact fromChunk h1d4_reach_z2 h2
    · exact fromChunk h1d4_reach_z3 h3
    · exact fromChunk h1d4_reach_z4 h4

private def h1d4_cands2 : List M16 :=
  filterMap4 (fun nxt =>
    if M16.sub h1d4 nxt && (nxt != h1d4) && (nxt.pop ≤ 9) && M16.sub nxt h1d4Reach1
    then some nxt else none) (dcOfH1 h1d4) []

private def checkH1Step2 (d1 nxt : M16) : Bool :=
  let dc := dcOfH1 d1
  let f := fun p : Map16 × M16 => if M16.sub p.2 nxt then some p.1 else none
  let nextActive := filterMap4 f (initValidA d1) (filterMap4 f (initValidB d1) [])
  refuteH1 3 2 [nxt, d1, M16.empty] nextActive dc

private def checkH1D2List (d1 : M16) (xs : List M16) : Bool :=
  all4 (checkH1Step2 d1) xs

private theorem check_h1d0 : checkH1 h1d0 = true := by decide
private theorem check_h1d1 : checkH1 h1d1 = true := by decide
private theorem check_h1d2 : checkH1 h1d2 = true := by decide
private theorem check_h1d3 : checkH1 h1d3 = true := by decide
private theorem check_h1d4_0 : checkH1D2List h1d4 (h1d4_cands2.take 8) = true := by decide
private theorem check_h1d4_1 : checkH1D2List h1d4 ((h1d4_cands2.drop 8).take 8) = true := by decide
private theorem check_h1d4_2 : checkH1D2List h1d4 ((h1d4_cands2.drop 16).take 8) = true := by decide
private theorem check_h1d4_3 : checkH1D2List h1d4 (h1d4_cands2.drop 24) = true := by decide
private lemma check_h1d4_all : ∀ nxt ∈ h1d4_cands2, checkH1Step2 h1d4 nxt = true := by
  intro nxt hnxt
  rcases mem_take_or_drop h1d4_cands2 8 hnxt with h0 | r0
  · exact all4_eq_true check_h1d4_0 h0
  rcases mem_take_or_drop _ 8 r0 with h1 | r1
  · exact all4_eq_true check_h1d4_1 h1
  rw [List.drop_drop] at r1
  rcases mem_take_or_drop _ 8 r1 with h2 | r2
  · exact all4_eq_true check_h1d4_2 h2
  rw [List.drop_drop] at r2
  exact all4_eq_true check_h1d4_3 r2
private theorem check_h1d5 : checkH1 h1d5 = true := by decide
private theorem check_h1d6 : checkH1 h1d6 = true := by decide
private theorem check_h1d7 : checkH1 h1d7 = true := by decide
private theorem check_h1d8 : checkH1 h1d8 = true := by decide
private theorem check_h1d9 : checkH1 h1d9 = true := by decide
private theorem check_h1d10 : checkH1 h1d10 = true := by decide

private lemma checkH1_of_mem {m : M16} (hm : m ∈ h1D1List) :
    checkH1 m = true ∨ m = h1d4 := by
  have h := all4_eq_true h1D1List_sub hm
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact Or.inl check_h1d0
  · exact Or.inl check_h1d1
  · exact Or.inl check_h1d2
  · exact Or.inl check_h1d3
  · exact Or.inr rfl
  · exact Or.inl check_h1d5
  · exact Or.inl check_h1d6
  · exact Or.inl check_h1d7
  · exact Or.inl check_h1d8
  · exact Or.inl check_h1d9
  · exact Or.inl check_h1d10

/-- Construct a permutation of `Fin 5` from five pairwise distinct elements. -/
private lemma exists_perm_of_distinct (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    ∃ σ : Equiv.Perm (Fin 5),
      σ v0 = 0 ∧ σ v1 = 1 ∧ σ v2 = 2 ∧ σ v3 = 3 ∧ σ v4 = 4 := by
  let g : Fin 5 → Fin 5 := fun i =>
    match i.val with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    all_goals first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
      exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14 |
      exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
      exact absurd hij.symm h04 | exact absurd hij.symm h12 | exact absurd hij.symm h13 |
      exact absurd hij.symm h14 | exact absurd hij.symm h23 | exact absurd hij.symm h24 |
      exact absurd hij.symm h34
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ.symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact τ.symm_apply_eq.mpr rfl
  · exact τ.symm_apply_eq.mpr rfl
  · exact τ.symm_apply_eq.mpr rfl
  · exact τ.symm_apply_eq.mpr rfl
  · exact τ.symm_apply_eq.mpr rfl

/-- Normalize `(q, A, B)` with `A ≠ B` to `(0, {0,1,2}, {0,3,4})` or `(0, {0,1,2}, {0,1,3})`. -/
private lemma exists_perm_H1 (q : Fin 5) (A B : Finset (Fin 5))
    (hqA : q ∈ A) (hcA : A.card = 3) (hqB : q ∈ B) (hcB : B.card = 3) (hne : A ≠ B) :
    ∃ σ : Equiv.Perm (Fin 5),
      σ q = 0 ∧ A.image σ = toSet 3 ∧ (B.image σ = toSet 12 ∨ B.image σ = toSet 5) := by
  let A' := A.erase q
  let B' := B.erase q
  have hcA' : A'.card = 2 := by rw [Finset.card_erase_of_mem hqA, hcA]
  have hcB' : B'.card = 2 := by rw [Finset.card_erase_of_mem hqB, hcB]
  have hqA' : q ∉ A' := Finset.notMem_erase q A
  have hqB' : q ∉ B' := Finset.notMem_erase q B
  have hne' : A' ≠ B' := by
    intro h; apply hne
    dsimp only [A', B'] at h
    rw [← Finset.insert_erase hqA, ← Finset.insert_erase hqB, h]
  by_cases hinter : (A' ∩ B').Nonempty
  · obtain ⟨x, hx⟩ := hinter
    have hxA' : x ∈ A' := (Finset.mem_inter.mp hx).1
    have hxB' : x ∈ B' := (Finset.mem_inter.mp hx).2
    have hqx : q ≠ x := fun h => hqA' (h ▸ hxA')
    have hcA'' : (A'.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxA', hcA']
    have hcB'' : (B'.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxB', hcB']
    obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hcA''
    obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hcB''
    have ha_er : a ∈ A'.erase x := haeq.symm ▸ Finset.mem_singleton_self a
    have hb_er : b ∈ B'.erase x := hbeq.symm ▸ Finset.mem_singleton_self b
    have haA' : a ∈ A' := Finset.mem_of_mem_erase ha_er
    have hbB' : b ∈ B' := Finset.mem_of_mem_erase hb_er
    have hqa : q ≠ a := fun h => hqA' (h ▸ haA')
    have hqb : q ≠ b := fun h => hqB' (h ▸ hbB')
    have hxa : x ≠ a := (Finset.mem_erase.mp ha_er).1.symm
    have hxb : x ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    have hAeq : A = {q, x, a} := by
      rw [← Finset.insert_erase hqA, show A.erase q = A' from rfl,
        ← Finset.insert_erase hxA', haeq]
    have hBeq : B = {q, x, b} := by
      rw [← Finset.insert_erase hqB, show B.erase q = B' from rfl,
        ← Finset.insert_erase hxB', hbeq]
    have hab : a ≠ b := by
      intro h; apply hne; rw [hAeq, hBeq, h]
    have h4 : (Finset.univ \ ({q, x, a, b} : Finset (Fin 5))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {q, x, a, b} := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hc5 := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc5
      have hc4 : ({q, x, a, b} : Finset (Fin 5)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      omega
    obtain ⟨c, hc⟩ := h4
    rw [Finset.mem_sdiff] at hc
    have hcn : c ∉ ({q, x, a, b} : Finset (Fin 5)) := hc.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, _⟩ := exists_perm_of_distinct q x a b c
      hqx hqa hqb (Ne.symm hcn.1) hxa hxb (Ne.symm hcn.2.1) hab (Ne.symm hcn.2.2.1) (Ne.symm hcn.2.2.2)
    refine ⟨σ, hσ0, ?_, Or.inr ?_⟩
    · rw [hAeq]; simp [toSet, hσ0, hσ1, hσ2]
    · rw [hBeq]; simp [toSet, hσ0, hσ1, hσ3]
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    obtain ⟨a1, a2, ha12, hA'eq⟩ := Finset.card_eq_two.mp hcA'
    obtain ⟨b1, b2, hb12, hB'eq⟩ := Finset.card_eq_two.mp hcB'
    have hqa1 : q ≠ a1 := fun h => hqA' (hA'eq.symm ▸ h ▸ by simp)
    have hqa2 : q ≠ a2 := fun h => hqA' (hA'eq.symm ▸ h ▸ by simp)
    have hqb1 : q ≠ b1 := fun h => hqB' (hB'eq.symm ▸ h ▸ by simp)
    have hqb2 : q ≠ b2 := fun h => hqB' (hB'eq.symm ▸ h ▸ by simp)
    have hdisj : ∀ x ∈ A', ∀ y ∈ B', x ≠ y := by
      intro x hx y hy hxy
      have : x ∈ A' ∩ B' := Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩
      rw [hinter] at this; exact Finset.notMem_empty x this
    have ha1b1 : a1 ≠ b1 := hdisj a1 (hA'eq.symm ▸ by simp) b1 (hB'eq.symm ▸ by simp)
    have ha1b2 : a1 ≠ b2 := hdisj a1 (hA'eq.symm ▸ by simp) b2 (hB'eq.symm ▸ by simp)
    have ha2b1 : a2 ≠ b1 := hdisj a2 (hA'eq.symm ▸ by simp) b1 (hB'eq.symm ▸ by simp)
    have ha2b2 : a2 ≠ b2 := hdisj a2 (hA'eq.symm ▸ by simp) b2 (hB'eq.symm ▸ by simp)
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4⟩ := exists_perm_of_distinct q a1 a2 b1 b2
      hqa1 hqa2 hqb1 hqb2 ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12
    have hAeq : A = {q, a1, a2} := by
      rw [← Finset.insert_erase hqA, show A.erase q = A' from rfl, hA'eq]
    have hBeq : B = {q, b1, b2} := by
      rw [← Finset.insert_erase hqB, show B.erase q = B' from rfl, hB'eq]
    refine ⟨σ, hσ0, ?_, Or.inl ?_⟩
    · rw [hAeq]; simp [toSet, hσ0, hσ1, hσ2]
    · rw [hBeq]; simp [toSet, hσ0, hσ3, hσ4]

/-- Normalized version of `H1` with `q = 0`, `toSet 3 ∈ D 1`, and `toSet 12 ∈ D 1 ∨ toSet 5 ∈ D 1`. -/
private lemma h1_normalized
    (D : Fin 6 → Finset (Finset (Fin 5)))
    (h0 : ∀ S, S ∈ D 0 ↔ (0 : Fin 5) ∉ S)
    (hcap : ∀ i : Fin 6, (D i).card ≤ 23 + i.val)
    (hdown : ∀ i : Fin 6, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (hstep : ∀ i : Fin 5, D i.castSucc ⊂ D i.succ)
    (hmaps : ∀ i : Fin 5, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ)
    (hsmall : ∀ S ∈ D 1, (0 : Fin 5) ∈ S → S.card ≤ 3)
    (hA : toSet 3 ∈ D 1)
    (hB : toSet 12 ∈ D 1 ∨ toSet 5 ∈ D 1) : False := by
  let d1 := encM (D 1)
  have hzero1 : ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S ∈ D 1 :=
    fun S hS => (hstep 0).1 ((h0 S).mpr hS)
  have hd1_dc : d1.isDC = true := isDC_encM (D 1) (hdown 1)
  have hd1_pop : d1.pop ≤ 8 := by
    have hc := hcap 1
    have hec := card_encM (D 1) hzero1
    change (D 1).card ≤ 24 at hc
    dsimp only [d1]
    omega
  have hno4 : ∀ u : Fin 16, 3 < (toSet u).card → d1.get u = false := by
    intro u hgt
    rw [get_encM, decide_eq_false_iff_not]
    intro hm
    have := hsmall (toSet u) hm (zero_mem_toSet u)
    omega
  have hb7 : d1.b7 = false := hno4 7 (by decide)
  have hb11 : d1.b11 = false := hno4 11 (by decide)
  have hb13 : d1.b13 = false := hno4 13 (by decide)
  have hb14 : d1.b14 = false := hno4 14 (by decide)
  have hb15 : d1.b15 = false := hno4 15 (by decide)
  have hb3 : d1.b3 = true := by
    change d1.get 3 = true; rw [get_encM, decide_eq_true hA]
  have hb12_or_5 : (d1.b12 || d1.b5) = true := by
    rw [Bool.or_eq_true]
    rcases hB with h12 | h5
    · left; change d1.get 12 = true; rw [get_encM, decide_eq_true h12]
    · right; change d1.get 5 = true; rw [get_encM, decide_eq_true h5]
  have hd1_mem : d1 ∈ h1D1List := by
    exact mem_filterMap4_of allDC [] (mem_allDC hd1_dc)
      (by simp [hd1_pop, hb7, hb11, hb13, hb14, hb15, hb3, hb12_or_5])
  have hzero2 : ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S → S ∈ D 2 :=
    fun S hS => (hstep 1).1 (hzero1 S hS)
  have hvalid_map : ∀ f : Fin 5 → Fin 5, 4 ≤ (Finset.univ.image f).card →
      (∀ j : Fin 5, ∀ T : Finset (Fin 5), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
      mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val ∈ initMaps3 d1 ∧
      M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull d1) (encM (D 2)) = true ∧
      (M16.or d1 ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull d1)).pop ≤ 9 := by
    intro f hrf hfv
    have hm0 : mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val ∈ initMaps3 d1 := by
      apply mem_initMaps3 hrf _ hb7 hb11 hb13 hb14 hb15
      rw [M16.sub_iff]
      intro u hu
      rw [Map16.pull_get, mkMap16_get, ← encM_D0 (D 0) h0,
        hit_encM_setCode (D 0) (fun S hS => (h0 S).mpr hS)] at hu
      rw [get_encM, decide_eq_true_eq]
      exact hfv 0 (toSet u) hu
    have hpull1 : M16.sub ((mkMap16 (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val).pull d1)
        (encM (D 2)) = true := by
      rw [M16.sub_iff]
      intro u hu
      rw [Map16.pull_get, mkMap16_get, hit_encM_setCode (D 1) hzero1] at hu
      rw [get_encM, decide_eq_true_eq]
      exact hfv 1 (toSet u) hu
    have hd1_sub : M16.sub d1 (encM (D 2)) = true := sub_encM (hstep 1).1
    have hpop1 := M16.pop_le_of_sub (M16.or_sub hd1_sub hpull1)
    have hc2 := hcap 2
    have hec2 := card_encM (D 2) hzero2
    change (D 2).card ≤ 25 at hc2
    exact ⟨hm0, hpull1, by omega⟩
  rcases checkH1_of_mem hd1_mem with hcheck | hd1_eq4
  · unfold checkH1 at hcheck
    refine refuteH1_sound D h0 hcap hdown hstep hmaps _ ?_ 4 1 [d1, M16.empty] _
      (by decide) (by decide) ?_ ?_ hcheck
    · intro m hm hsub hpop
      exact mem_filterMap4_of allDC [] (mem_allDC hm) (by simp [d1, hsub, hpop])
    · exact ⟨by decide, rfl, (encM_D0 (D 0) h0).symm⟩
    · intro f hrf hfv
      obtain ⟨hm0, _, hpop9⟩ := hvalid_map f hrf hfv
      exact mem_initActive hm0 hpop9
  · -- d1 = h1d4: step directly to k = 2 via initValidA / initValidB
    set d2 := encM (D 2)
    have hd2_sub : M16.sub d1 d2 = true := sub_encM (hstep 1).1
    have hd2_ne : (d2 != d1) = true := by
      rw [bne_iff_ne]; exact (ne_encM_of_ssubset hzero1 (hstep 1)).symm
    have hd2_pop : d2.pop ≤ 9 := by
      have hc2 := hcap 2
      have hec2 := card_encM (D 2) hzero2
      change (D 2).card ≤ 25 at hc2
      dsimp only [d2]; omega
    have hd2_dc : d2 ∈ dcOfH1 d1 :=
      mem_filterMap4_of allDC [] (mem_allDC (isDC_encM (D 2) (hdown 2)))
        (by change (if M16.sub d1 d2 && decide (d2.pop ≤ 12) then some d2 else none) = some d2
            simp [hd2_sub, show d2.pop ≤ 12 by omega])
    have hd2_reach : M16.sub d2 h1d4Reach1 = true := by
      rw [M16.sub_iff]
      intro u hu
      rw [get_encM, decide_eq_true_eq] at hu
      by_cases hu1 : toSet u ∈ D 1
      · have hg : h1d4.get u = true := by rw [← hd1_eq4, get_encM, decide_eq_true hu1]
        have hsub : M16.sub h1d4 h1d4Reach1 = true := by decide
        exact (M16.sub_iff _ _).mp hsub u hg
      · obtain ⟨f, hrf, hsf, hfv⟩ := hmaps 1 (toSet u) hu hu1
        obtain ⟨hm0, _, hpop9⟩ := hvalid_map f hrf hfv
        rw [hd1_eq4] at hm0 hpop9
        have hsub := h1d4_pull_sub_reach hm0 hpop9
        apply (M16.sub_iff _ _).mp hsub u
        rw [Map16.pull_get, mkMap16_get, ← hd1_eq4, hit_encM_setCode (D 1) hzero1]
        exact hsf
    have hd2_in : d2 ∈ h1d4_cands2 := by
      rw [hd1_eq4] at hd2_dc hd2_sub hd2_ne
      exact mem_filterMap4_of (dcOfH1 h1d4) [] hd2_dc (by simp [hd2_sub, hd2_ne, hd2_pop, hd2_reach])
    have hstep2 : checkH1Step2 d1 d2 = true := by
      rw [hd1_eq4]
      exact check_h1d4_all d2 hd2_in
    unfold checkH1Step2 at hstep2
    refine refuteH1_sound D h0 hcap hdown hstep hmaps (dcOfH1 d1) ?_ 3 2
      [d2, d1, M16.empty] _ (by decide) (by decide) ?_ ?_ hstep2
    · intro m hm hsub hpop
      exact mem_filterMap4_of allDC [] (mem_allDC hm) (by simp [d1, hsub, hpop])
    · exact ⟨by decide, rfl, ⟨by decide, rfl, (encM_D0 (D 0) h0).symm⟩⟩
    · intro f hrf hfv
      obtain ⟨hm0, hpull1, hpop9⟩ := hvalid_map f hrf hfv
      rcases mem_initValidAB hm0 hpop9 with hA' | hB'
      · exact mem_filterMap4_of (initValidA d1) _ hA' (by simp [hpull1])
      · exact mem_filterMap4_acc (initValidA d1) _ (mem_filterMap4_of (initValidB d1) [] hB' (by simp [hpull1]))

end SyncAvoidH1

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H1_R1.H1 := by
  intro q D h0 hcap hdown hstep hmaps hsmall A hA hqA hcA B hB hqB hcB
  by_contra hne
  obtain ⟨σ, hσq, hσA, hσB⟩ := SyncAvoidH1.exists_perm_H1 q A B hqA hcA hqB hcB hne
  let imgσ : Finset (Fin 5) → Finset (Fin 5) := Finset.image σ
  let imgσ' : Finset (Fin 5) → Finset (Fin 5) := Finset.image σ.symm
  have himg_inv : ∀ S : Finset (Fin 5), imgσ (imgσ' S) = S := by
    intro S; simp [imgσ, imgσ', Finset.image_image]
  have himg_inv' : ∀ S : Finset (Fin 5), imgσ' (imgσ S) = S := by
    intro S; simp [imgσ, imgσ', Finset.image_image]
  have himg_inj : Function.Injective imgσ := fun S T h => by
    have := congrArg imgσ' h; rwa [himg_inv', himg_inv'] at this
  let D' : Fin 6 → Finset (Finset (Fin 5)) := fun i => (D i).image imgσ
  have hmemD' : ∀ i S, S ∈ D' i ↔ imgσ' S ∈ D i := by
    intro i S
    constructor
    · intro h
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
      rwa [himg_inv']
    · intro h
      exact Finset.mem_image.mpr ⟨imgσ' S, h, himg_inv S⟩
  refine SyncAvoidH1.h1_normalized D' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro S
    rw [hmemD', h0]
    constructor
    · intro hn h0S
      exact hn (Finset.mem_image.mpr ⟨0, h0S, by rw [← hσq, Equiv.symm_apply_apply]⟩)
    · intro hn hqS
      obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hqS
      have : y = 0 := by rw [← hσq, ← hyq, Equiv.apply_symm_apply]
      exact hn (this ▸ hy)
  · intro i
    rw [Finset.card_image_of_injective _ himg_inj]
    exact hcap i
  · intro i S hS T hTS
    rw [hmemD'] at hS ⊢
    exact hdown i (imgσ' S) hS (imgσ' T) (Finset.image_subset_image hTS)
  · intro i
    constructor
    · intro S hS
      rw [hmemD'] at hS ⊢
      exact (hstep i).1 hS
    · intro hback
      apply (hstep i).2
      intro S hS
      have h1 : imgσ S ∈ D' i.succ := (hmemD' _ _).mpr (by rwa [himg_inv'])
      have h2 := hback h1
      rw [hmemD', himg_inv'] at h2
      exact h2
  · intro i S hS1 hS0
    rw [hmemD'] at hS1 hS0
    obtain ⟨f, hrf, hsf, hfv⟩ := hmaps i (imgσ' S) hS1 hS0
    refine ⟨fun x => σ (f (σ.symm x)), ?_, ?_, ?_⟩
    · have him : Finset.univ.image (fun x => σ (f (σ.symm x))) =
          (Finset.univ.image f).image σ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨f (σ.symm x), ⟨σ.symm x, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨w, rfl⟩, rfl⟩; exact ⟨σ w, by simp⟩
      rw [him, Finset.card_image_of_injective _ σ.injective]
      exact hrf
    · rw [hmemD']
      have heq : imgσ' (S.image fun x => σ (f (σ.symm x))) = (imgσ' S).image f := by
        simp [imgσ', Finset.image_image, Function.comp_def]
      rwa [heq]
    · intro j T hT
      rw [hmemD'] at hT ⊢
      have heq : imgσ' (T.image fun x => σ (f (σ.symm x))) = (imgσ' T).image f := by
        simp [imgσ', Finset.image_image, Function.comp_def]
      rw [heq] at hT
      exact hfv j (imgσ' T) hT
  · intro S hS h0S
    rw [hmemD'] at hS
    have hqS : q ∈ imgσ' S := Finset.mem_image.mpr ⟨0, h0S, by rw [← hσq, Equiv.symm_apply_apply]⟩
    have hc := hsmall (imgσ' S) hS hqS
    rwa [Finset.card_image_of_injective _ σ.symm.injective] at hc
  · rw [← hσA]
    exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
  · rcases hσB with h12 | h5
    · left; rw [← h12]; exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
    · right; rw [← h5]; exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
