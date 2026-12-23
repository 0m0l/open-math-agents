import OMAStatements.S_mo_406294
import Mathlib

-- Problem: mo-406294
-- Upstream: https://mathoverflow.net/questions/406294
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_406294
open OMA.S_mo_406294

def readBit (n : Nat) : ContTree Bool := .query n .ret

def chain (t : ContTree Bool) (k : Bool → ContTree Bool) : ContTree Bool :=
  match t with
  | .ret b => k b
  | .query n g => .query n (fun b => chain (g b) k)

lemma runChain (t : ContTree Bool) (k : Bool → ContTree Bool) (f : BinSeq) :
    evalCont (chain t k) f = evalCont (k (evalCont t f)) f := by
  induction t with
  | ret => rfl
  | query n g ih => simp only [chain, evalCont, ih]

def sub (H : Nat → ContTree Bool) : ContTree Bool → ContTree Bool
  | .ret b => .ret b
  | .query n g => chain (H n) (fun b => sub H (g b))

lemma runSub (H : Nat → ContTree Bool) (t : ContTree Bool) (f : BinSeq) :
    evalCont (sub H t) f = evalCont t (fun n => evalCont (H n) f) := by
  induction t with
  | ret => rfl
  | query n g ih => simp only [sub, runChain, evalCont, ih]

lemma oddOK {f : BinSeq} (h : AtMostOneFalse f) (z : ∃ k, f (2*k) = false) :
    ∀ k, f (2*k+1) = true := by
  obtain ⟨i, hi⟩ := z
  intro k
  cases hk : f (2*k+1) with
  | true => rfl
  | false => have := h _ _ hi hk; omega

lemma chooseSide {f : BinSeq} {b : Bool} (h : AtMostOneFalse f)
    (s : lpoProb.spec (fun k => f (2*k)) b) : llpoProb.spec f (!b) := by
  constructor
  · intro hb
    exact s.2.mp (by simpa using hb)
  · intro hb
    exact oddOK h (s.1.mp (by simpa using hb))

def one : BinSeq := fun _ => true
def flipAt (i : Nat) : BinSeq := fun j => decide (j ≠ i)

lemma stable (t : ContTree Bool) :
    ∃ N, ∀ i ≥ N, evalCont t (flipAt i) = evalCont t one := by
  induction t with
  | ret => exact ⟨0, fun _ _ => rfl⟩
  | query n g ih =>
    obtain ⟨N,h⟩ := ih true
    refine ⟨N+n+1, fun i hi => ?_⟩
    have e : flipAt i n = true := by simp [flipAt, show n ≠ i by omega]
    simp only [evalCont, e]
    exact h i (by omega)

lemma impossible (H : Nat → ContTree Bool) (K : Bool → ContTree Bool)
    (r : ∀ f : BinSeq, AtMostOneFalse (fun n => evalCont (H n) f) ∧
      ∀ b, llpoProb.spec (fun n => evalCont (H n) f) b →
        lpoProb.spec f (evalCont (K b) f)) : False := by
  obtain ⟨N,hN⟩ := stable (K false)
  obtain ⟨M,hM⟩ := stable (K true)
  let g := fun f n => evalCont (H n) f
  have bad (i : Nat) (hi : N+M ≤ i) (b : Bool)
      (u : llpoProb.spec (g one) b) (v : llpoProb.spec (g (flipAt i)) b) : False := by
    have a := ((r one).2 b u).2.mpr (fun _ => rfl)
    have c := ((r (flipAt i)).2 b v).1.mpr ⟨i, by simp [flipAt]⟩
    have e : evalCont (K b) (flipAt i) = evalCont (K b) one := by
      cases b
      · exact hN i (by omega)
      · exact hM i (by omega)
    simp [e,a] at c
  have side (f : BinSeq) : ∃ b, llpoProb.spec (g f) b := by
    by_cases h : ∀ k, g f (2*k) = true
    · exact ⟨false, fun _ => h, by simp⟩
    · push Not at h
      obtain ⟨k,hk⟩ := h
      exact ⟨true, by simp, fun _ => oddOK (r f).1 ⟨k, by simpa using hk⟩⟩
  by_cases z : ∃ n, g one n = false
  · obtain ⟨n,hn⟩ := z
    obtain ⟨L,hL⟩ := stable (H n)
    let i := N+M+L
    have hz : g (flipAt i) n = false := (hL i (by unfold i; omega)).trans hn
    obtain ⟨b,hb⟩ := side one
    have keep (j : Nat) (hj : g one j = true) : g (flipAt i) j = true := by
      cases he : g (flipAt i) j with
      | true => rfl
      | false =>
        have eq := (r (flipAt i)).1 j n he hz
        rw [eq,hn] at hj
        contradiction
    exact bad i (by unfold i; omega) b hb
      ⟨fun h k => keep _ (hb.1 h k), fun h k => keep _ (hb.2 h k)⟩
  · push Not at z
    obtain ⟨b,hb⟩ := side (flipAt (N+M))
    have allT (j) : g one j = true := by simpa using z j
    exact bad _ le_rfl b ⟨fun _ _ => allT _, fun _ _ => allT _⟩ hb

def embed : ContTree Bool → OracleTree
  | .ret b => .ret b
  | .query n g => .askInput n (fun b => embed (g b))

lemma runEmbed (t : ContTree Bool) (E : BinSeq → Bool) (f : BinSeq) :
    evalOracle E (embed t) f = evalCont t f := by
  induction t with
  | ret => rfl
  | query n g ih => simp only [embed, evalOracle, evalCont, ih]

end OMA.Aux_mo_406294

open OMA.S_mo_406294 OMA.Aux_mo_406294

theorem OMA.solution : type_of% @OMA.S_mo_406294.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro E h f
    cases e : E f with
    | false => exact Or.inl ((h f).1.mp e)
    | true => exact Or.inr ((h f).2.mp e)
  · intro l
    constructor
    · intro f
      rcases l f with ⟨n,hn⟩ | h
      · exact Or.inr (fun a => by simp [a n] at hn)
      · exact Or.inl h
    · intro f h
      exact (l (fun k => f (2*k))).elim (fun z => Or.inr (oddOK h z)) Or.inl
  · intro E h
    constructor
    · intro f
      refine ⟨(h f).2, ?_⟩
      rw [← (h f).2]
      simp
    · exact ⟨fun f => !(E (fun k => f (2*k))), fun _ hf => chooseSide hf (h _)⟩
  · rintro ⟨t,h⟩
    obtain ⟨N,hN⟩ := stable t
    have a := (h one).2.mpr (fun _ => rfl)
    have b := (h (flipAt N)).1.mpr ⟨N, by simp [flipAt]⟩
    simp [hN N le_rfl,a] at b
  · rintro ⟨t,h⟩
    obtain ⟨N,hN⟩ := stable t
    have unique (i) : AtMostOneFalse (flipAt i) := by
      intro j k
      simp [flipAt]
      exact fun a b => a.trans b.symm
    cases e : evalCont t one with
    | false =>
      have := (h _ (unique (2*N))).1 ((hN _ (by omega)).trans e) N
      simp [flipAt] at this
    | true =>
      have := (h _ (unique (2*N+1))).2 ((hN _ (by omega)).trans e) N
      simp [flipAt] at this
  · intro P
    exact ⟨readBit, .ret, fun _ hf => ⟨hf, fun _ hb => hb⟩⟩
  · rintro P Q R ⟨H,K,h⟩ ⟨G,L,g⟩
    refine ⟨fun n => sub H (G n), fun b => chain (sub H (L b)) K, ?_⟩
    intro f hf
    obtain ⟨d,s⟩ := h f hf
    obtain ⟨e,u⟩ := g _ d
    simp only [runChain, runSub]
    exact ⟨e, fun b hb => s _ (u b hb)⟩
  · exact ⟨fun n => readBit (2*n), fun b => .ret (!b),
      fun _ h => ⟨trivial, fun _ hb => chooseSide h hb⟩⟩
  · rintro ⟨H,K,r⟩
    exact impossible H K (fun f => r f trivial)
  · intro k P
    induction P with
    | clopen t =>
      exact ⟨embed t, fun E _ f => by rw [runEmbed, evalArith]⟩
    | existsNeg g ih =>
      choose t ht using ih
      let neg := fun n => OracleTree.askOracle (fun _ => t n) (fun b => .ret (!b))
      refine ⟨.askOracle neg .ret, ?_⟩
      intro E h f
      have aux (n) : evalOracle E (neg n) f = false ↔ ¬ evalArith (g n) f := by
        simp only [neg, evalOracle, Bool.not_eq_false', (h _).2, ← ht n E h f]
        simp
      simp only [evalOracle, (h _).1, aux, evalArith]
  · exact fun c => ⟨embed c, runEmbed c⟩
  · refine ⟨.askOracle (fun n => .askInput n .ret) .ret,
      .askOracle (fun n => .askInput (2*n) .ret) (fun b => .ret (!b)), ?_⟩
    intro E h
    exact ⟨h, fun _ hf => chooseSide hf (h _)⟩
