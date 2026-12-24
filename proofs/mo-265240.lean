import OMAStatements.S_mo_265240
import Mathlib

-- Problem: mo-265240
-- Upstream: https://mathoverflow.net/questions/265240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_265240
namespace OMA.Aux_mo_265240
variable {V R : Type} [CommRing R]

def E (f : List V → R) : SimpChain V R → R
  | [] => 0
  | (c,s) :: l => c * f s + E f l

lemma app (f : List V → R) (p q : SimpChain V R) :
    E f (p ++ q) = E f p + E f q := by
  induction p with
  | nil => simp [E]
  | cons a l ih => obtain ⟨c,s⟩ := a; simp [E, ih, add_assoc]

lemma scale (f : List V → R) (r : R) (p : SimpChain V R) :
    E f (chainScale r p) = r * E f p := by
  unfold chainScale
  induction p with
  | nil => simp [E]
  | cons a l ih => obtain ⟨c,s⟩ := a; simp [E, ih, mul_add, mul_assoc]

lemma subE (f : List V → R) (p q : SimpChain V R) :
    E f (chainSub p q) = E f p - E f q := by
  have h : chainNeg q = chainScale (-1) q := by simp [chainNeg, chainScale]
  simp [chainSub, app, h, scale, sub_eq_add_neg]

def F (f : List V → R) (s : List V) : Nat → R
  | 0 => 0
  | k+1 => altSign k * f (removeAt k s) + F f s k

def D (f : List V → R) (s : List V) := F f s s.length

lemma sign (k : Nat) : altSign (R := R) (k+1) = -altSign k := by
  unfold altSign
  split_ifs <;> first | omega | simp

lemma shift (f : List V → R) (w : V) (s : List V) (k : Nat) :
    F f (w::s) (k+1) = f s - F (fun t => f (w::t)) s k := by
  induction k with
  | zero => simp [F, altSign, removeAt]
  | succ k ih => rw [F, ih, F, removeAt, sign]; ring

lemma consD (f : List V → R) (w : V) (s : List V) :
    D f (w::s) = f s - D (fun t => f (w::t)) s := shift f w s _

lemma diff (f g : List V → R) (s : List V) :
    D (fun t => f t - g t) s = D f s - D g s := by
  unfold D
  generalize s.length = k
  induction k with
  | zero => simp [F]
  | succ k ih => simp only [F, ih]; ring

lemma doubleD (f : List V → R) (s : List V) : D (D f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons w s ih =>
    rw [consD]
    simp only [consD, diff, ih, sub_zero, sub_self]

def Z (f : List V → R) (s : List V) := if s = [] then 0 else f s

lemma aux (f : List V → R) (c : R) (s : List V) (k : Nat) :
    E f (simplexBdryAux c s k) = c * F f s k := by
  induction k with
  | zero => simp [simplexBdryAux, E, F]
  | succ k ih => simp [simplexBdryAux, E, F, ih, mul_add, mul_assoc]

lemma truncF (f : List V → R) (s : List V) (hs : 1 < s.length) (k : Nat) :
    F (Z f) s k = F f s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : removeAt k s ≠ [] := by
      match s, k with
      | [], _ => simp at hs
      | [_], _ => simp at hs
      | _::_::_, 0 => simp [removeAt]
      | _::_::_, _+1 => simp [removeAt]
    rw [F, F, ih, Z, if_neg hn]

lemma bd (f : List V → R) (p : SimpChain V R) :
    E f (chainBdry p) = E (D (Z f)) p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,s⟩ := a
    rw [chainBdry, app, ih, E, simplexBdry]
    split
    · rename_i h
      match s with
      | [] => simp [E, D, F]
      | [_] => simp [E, Z, D, F, removeAt]
      | _::_::_ => simp at h
    · rename_i h
      rw [aux, D, truncF f s (by omega)]

lemma stellar (f : List V → R) (w : V) (c : R) (s : List V) (k : Nat) :
    E f (stellarSubdivAux w c s k) = c * F (fun t => f (w::t)) s k := by
  induction k with
  | zero => simp [stellarSubdivAux, E, F]
  | succ k ih => simp [stellarSubdivAux, E, F, ih, mul_add, mul_assoc]

lemma cone (f : List V → R) (L : List (V × R × List V))
    (h : ∀ t ∈ L, 1 ≤ t.2.2.length) :
    E f (L.map Prod.snd) - E f (chainStellarSubdiv L) =
      E (D (Z f)) (chainStellarCone L) := by
  induction L with
  | nil => simp [E, chainStellarSubdiv, chainStellarCone]
  | cons a l ih =>
    obtain ⟨w,c,s⟩ := a
    simp only [List.forall_mem_cons] at h
    have hn : s ≠ [] := by intro he; subst s; simp at h
    specialize ih h.2
    rw [List.map_cons, E, chainStellarSubdiv, app, stellarSubdiv, stellar,
      chainStellarCone, E, consD]
    simp only [Z, hn, List.cons_ne_nil, if_false, D]
    linear_combination ih

variable [DecidableEq V]
def delta (t s : List V) : R := if s = t then 1 else 0

lemma ev (p : SimpChain V R) (t : List V) : chainEval p t = E (delta t) p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,s⟩ := a
    simp [chainEval, E, delta, ih, mul_ite]

omit [DecidableEq V] in
lemma total (f : List V → R) (p : SimpChain V R) :
    E f p = ∑ i : Fin p.length, p[i].1 * f p[i].2 := by
  induction p with
  | nil => simp [E]
  | cons a l ih =>
    obtain ⟨c,s⟩ := a
    simp [Fin.sum_univ_succ, E, ih]

end OMA.Aux_mo_265240
open OMA.Aux_mo_265240

theorem OMA.solution : type_of% @OMA.S_mo_265240.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V R _ _ p t
    rw [ev, bd, bd, ev, E]
    have hz (f : List V → R) : Z (D f) = D f := by
      funext s
      cases s <;> simp [Z, D, F]
    rw [hz]
    generalize Z (delta (R := R) t) = f
    induction p with
    | nil => rfl
    | cons a l ih => obtain ⟨c,s⟩ := a; simp [E, doubleD, ih]
  · intro V R _ _ K h t
    obtain ⟨pair, hinv, hne, hs, hc⟩ := h
    rw [ev, total, ev, E]
    refine Finset.sum_involution (fun i _ => pair i) ?_ (fun i _ _ => hne i)
      (fun _ _ => Finset.mem_univ _) (fun i _ => hinv i)
    intro i _
    rw [hc i, hs i, neg_mul, add_neg_cancel]
  · intro V R _ _ L h t
    rw [ev, subE, ev, bd]
    exact cone _ L h
  · intro A n
    let _ := A.instC n
    let _ := A.instC (n+1)
    refine ⟨fun p => ⟨0, ?_⟩, ?_, ?_⟩
    · rw [A.d_zero, sub_self]
    · rintro p q ⟨c,h⟩
      exact ⟨-c, by rw [A.d_neg, ← h, neg_sub]⟩
    · rintro p q s ⟨c,h⟩ ⟨d,k⟩
      exact ⟨c+d, by rw [A.d_add, ← h, ← k, sub_add_sub_cancel]⟩
  · intro A B f g h n z hz he h0
    let _ := A.instC n
    let _ := B.instC (n+1)
    dsimp only at hz he h0
    exact ⟨h (n+1) z, by rw [he, hz, h0, add_zero]⟩
  · intro V R _ _ r p q c hp hq
    constructor
    · intro t
      specialize hp t
      rw [ev, bd, ev, E] at hp
      rw [ev, bd, scale, hp, mul_zero, ev, E]
    · intro t
      specialize hq t
      rw [ev, subE, ev, bd] at hq
      rw [ev, subE, scale, scale, ← mul_sub, hq, ev, bd, scale]
  · intro m hm k
    rcases le_or_gt k 0 with h|h
    · have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m) h
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ m by omega)
      omega
