import FormalConjectures.Arxiv.«0912.2382».CurlingNumberConjecture
import Mathlib

/-!
Reduction to binary seeds and exclusion of recurrent large outputs.
Credit: @Qwert-ly

The two hypotheses remain open. The bridge proves that an orbit eventually
appending only 2 and 3 can restart on a nonempty seed over those two letters.
This does not assert termination or a bound on its time.

The transient-symbol cropping argument is adapted from @para1lel's submitted
proof in PR #222059, with attribution retained at the lemma below.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2

open Arxiv.«0912.2382»

-- Source: @para1lel, PR #222059, committed proof
-- proofs/Arxiv.0912.2382.curling_number_conjecture.R1.H2.R2.H1.lean
private theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T := by
  set L := P ++ [c] ++ T with hL
  have hT : T ≠ [] := by
    intro h
    simp [h] at hlen
  have htail : T <:+ L := List.suffix_append _ _
  apply le_antisymm
  · by_cases htwo : 2 ≤ k L
    · obtain ⟨X, Y, hY, hrep⟩ := k_attained (htail.ne_nil hT)
      let R := (List.replicate (k L) Y).flatten
      have hR : R <:+ L := ⟨X, hrep.symm⟩
      have htotal : L.length = P.length + 1 + T.length := by
        rw [hL, List.length_append, List.length_append, List.length_singleton]
      have hlength := congrArg List.length hrep
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate_nat] at hlength
      have hsize : Y.length ≤ T.length := by
        have hcopies := Nat.mul_le_mul_right Y.length htwo
        omega
      have hlast : Y <:+ R := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k L ≠ 0 by omega)
        dsimp [R]
        rw [hr, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact List.suffix_append _ _
      have hyT : Y <:+ T := List.suffix_of_suffix_length_le (hlast.trans hR) htail hsize
      have hRc : c ∉ R := by
        intro h
        obtain ⟨Z, hZ, hcZ⟩ := List.mem_flatten.mp h
        have hZY := (List.mem_replicate.mp hZ).2
        exact hc (hyT.subset (hZY ▸ hcZ))
      have hRT : R <:+ T := by
        apply List.suffix_of_suffix_length_le hR htail
        by_contra! hlarge
        have hcut : c :: T <:+ L := by
          rw [hL, List.append_assoc]
          exact List.suffix_append P (c :: T)
        have hcutR : c :: T <:+ R :=
          List.suffix_of_suffix_length_le hcut hR (by simpa using hlarge)
        exact hRc (hcutR.subset (by simp))
      obtain ⟨W, hW⟩ := hRT
      exact le_csSup (bddAbove_exponents T) ⟨W, Y, hY, hW.symm⟩
    · have hone := one_le_k hT
      omega
  · obtain ⟨X, Y, hY, hrep⟩ := k_attained hT
    have hrepT : (List.replicate (k T) Y).flatten <:+ T := ⟨X, hrep.symm⟩
    obtain ⟨W, hW⟩ := hrepT.trans htail
    exact le_csSup (bddAbove_exponents L) ⟨W, Y, hY, hW.symm⟩

private theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]

private theorem split_last_bad (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, x = 2 ∨ x = 3) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (c ≠ 2 ∧ c ≠ 3) ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : a = 2 ∨ a = 3
    · have hW' : ¬ ∀ x ∈ W, x = 2 ∨ x = 3 := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩

/-- An eventually binary output trajectory restarts exactly on a binary seed. -/
private theorem binary_restart (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3) :
    ∃ j T, T ≠ [] ∧ (∀ x ∈ T, x = 2 ∨ x = 3) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, x = 2 ∨ x = 3
  · exact ⟨N, S L N, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, x = 2 ∨ x = 3) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, x = 2 ∨ x = 3) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact (ih.2 c hm).elim hc.1 hc.2
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.«0912.2382».S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S, Nat.add_assoc]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact ((inv m).2 c hm).elim hc.1 hc.2)).symm

/-- Termination for nonempty seeds over the alphabet consisting of 2 and 3. -/
def H1 : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ x ∈ L, x = 2 ∨ x = 3) → ∃ m, k (S L m) = 1

/-- An orbit avoiding 1 eventually has no output greater than 3. -/
def H2 : Prop :=
  ∀ L : List ℤ, L ≠ [] → (∀ m, k (S L m) ≠ 1) →
    ∃ N : ℕ, ∀ m ≥ N, k (S L m) ≤ 3

theorem main : H1 → H2 → type_of% @Arxiv.«0912.2382».curling_number_conjecture := by
  intro binary upper L hL
  by_contra! never
  obtain ⟨N, hN⟩ := upper L hL never
  have hb (n : ℕ) (hn : N ≤ n) :
      (k (S L n) : ℤ) = 2 ∨ (k (S L n) : ℤ) = 3 := by
    have hlow := one_le_k (S_ne_nil hL n)
    have hhigh := hN n hn
    have hne := never n
    omega
  obtain ⟨j, T, ht, hT, same⟩ := binary_restart L hL N hb
  obtain ⟨m, hm⟩ := binary T ht hT
  exact never (j + m) ((same m).symm.trans hm)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R2
