import Mathlib

/-!
# State complexity of the bounded Turing-machine halting problem

Source: https://mathoverflow.net/questions/338447
The model is a deterministic, one-tape machine with a fixed alphabet of
blank, 0 and 1. States are counted apart from the two labelled halting
outcomes. A candidate decider takes a unary-delimited transition table and
decides whether that table's machine halts on the blank tape.
-/
namespace OMA.S_mo_338447

abbrev Table (n : ℕ) :=
  Fin n → Fin 3 → Bool ⊕ (Fin n × Fin 3 × Bool)

structure Config (n : ℕ) where
  state : Fin n
  tape : ℤ → Fin 3
  head : ℤ

def writeStep {n : ℕ} (M : Table n) (config : Config n) : Bool ⊕ Config n :=
  match M config.state (config.tape config.head) with
  | .inl output => .inl output
  | .inr (state, symbol, right) =>
    .inr ⟨state, (fun i => if i = config.head then symbol else config.tape i),
      config.head + if right then 1 else -1⟩

def advance {n : ℕ} (M : Table n) (input : Bool ⊕ Config n) : Bool ⊕ Config n :=
  match input with
  | .inl output => .inl output
  | .inr config => writeStep M config

def encodeNat (m : ℕ) : List (Fin 3) :=
  List.replicate m 2 ++ [1]

def encode {n : ℕ} (M : Table n) : List (Fin 3) :=
  encodeNat n ++ (List.finRange n).flatMap (fun s =>
    (List.finRange 3).flatMap (fun a =>
      match M s a with
      | .inl output => encodeNat 0 ++ encodeNat output.toNat
      | .inr (p, b, right) =>
        encodeNat 1 ++ encodeNat p.val ++ encodeNat b.val ++ encodeNat right.toNat))

def starts {n : ℕ} (positive : 0 < n) (input : List (Fin 3)) : Config n :=
  ⟨⟨0, positive⟩, (fun i => if 0 ≤ i then input[i.toNat]?.getD 0 else 0), 0⟩

def Returns {n : ℕ} (positive : 0 < n) (M : Table n) (input : List (Fin 3)) (out : Bool) : Prop :=
  ∃ t : ℕ, (advance M)^[t] (.inr (starts positive input)) = .inl out

def DecidesThrough {m : ℕ} (hm : 0 < m) (D : Table m) (n : ℕ) : Prop :=
  ∀ (s : ℕ) (hs : 0 < s), s ≤ n → ∀ M : Table s,
    (∃ out : Bool, Returns hm D (encode M) out) ∧
    (Returns hm D (encode M) true ↔ ∃ out : Bool, Returns hs M [] out)

theorem main :
    ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ) (hm : 0 < m) (D : Table m),
      DecidesThrough hm D n → c ^ n ≤ (m : ℝ) := by
  sorry

end OMA.S_mo_338447
