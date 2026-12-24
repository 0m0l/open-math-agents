import OMAStatements.S_mo_278086
import Mathlib

-- Problem: mo-278086
-- Upstream: https://mathoverflow.net/questions/278086
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_278086 Function

namespace OMA.Aux_mo_278086

variable {n : ℕ} [NeZero n] {c : ZMod n → ℕ} {m e f : ZMod n × ℕ}

lemma closed (hc : IsKupischSeries c) (_hm : IsIndec c m)
    (h : syzygyStep c (some m) = some e) : IsIndec c e := by
  have bound (i : ZMod n) (l : ℕ) : c i ≤ c (i + l) + l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ, ← add_assoc i]
      have := (hc (i + l)).2
      omega
  obtain ⟨i,l⟩ := m
  rw [syzygyStep] at h
  split at h
  · cases h
    change 1 ≤ c i - l ∧ c i - l ≤ c (i + l)
    have := bound i l
    omega
  · contradiction

lemma zeroIter (c : ZMod n → ℕ) (k : ℕ) : (syzygyStep c)^[k] none = none :=
  iterate_fixed (show syzygyStep c none = none from rfl) k

lemma descend (hc : IsKupischSeries c) {a b : ℕ} (hab : a ≤ b)
    (h : InOmegaK c b m) : InOmegaK c a m := by
  induction hab with
  | refl => exact h
  | step _ ih =>
    obtain ⟨x,hx,he⟩ := h
    rw [iterate_succ_apply] at he
    cases hs : syzygyStep c (some x) with
    | none => rw [hs, zeroIter] at he; contradiction
    | some y => exact ih ⟨y, closed hc hx hs, by rwa [hs] at he⟩

lemma nextImage (c : ZMod n → ℕ) (k : ℕ) (y : ZMod n × ℕ) :
    InOmegaK c (k+1) y ↔ ∃ x, InOmegaK c k x ∧ syzygyStep c (some x) = some y := by
  constructor
  · rintro ⟨x,hx,h⟩
    rw [iterate_succ_apply'] at h
    cases he : (syzygyStep c)^[k] (some x) with
    | none => rw [he, syzygyStep] at h; contradiction
    | some z => exact ⟨z, ⟨x,hx,he⟩, by rwa [he] at h⟩
  · rintro ⟨z,⟨x,hx,h⟩,hz⟩
    exact ⟨x,hx,by rw [iterate_succ_apply', h, hz]⟩

lemma periodic {p : ℕ} (hc : IsKupischSeries c) (hm : IsIndec c m)
    (hp : 1 ≤ p) (h : (syzygyStep c)^[p] (some m) = some m) :
    (∀ k, InOmegaK c k m) ∧ HasInfinitePdim c m := by
  have rep (k : ℕ) : (syzygyStep c)^[p*k] (some m) = some m := by
    rw [iterate_mul]
    exact iterate_fixed h k
  have le (k : ℕ) : k ≤ p*k := Nat.le_mul_of_pos_left k hp
  refine ⟨fun k => descend hc (le k) ⟨m,hm,rep k⟩, ?_⟩
  intro k hk
  have hh := rep k
  rw [← Nat.sub_add_cancel (le k), iterate_add_apply, hk, zeroIter] at hh
  contradiction

lemma uniqueHull (h : IsInjHull c m e) (g : IsInjHull c m f) : e = f := by
  have hs := h.2.trans g.2.symm
  have hl := le_antisymm (g.1.2 e h.1.1 hs) (h.1.2 f g.1.1 hs.symm)
  unfold socle at hs
  rw [hl] at hs
  exact Prod.ext (add_right_cancel hs) hl

lemma ks2 : IsKupischSeries kupisch34 := by unfold IsKupischSeries; decide
lemma ks5 : IsKupischSeries kupisch23321 := by unfold IsKupischSeries; decide

lemma two (x : ZMod 2 × ℕ) (hx : IsIndec kupisch34 x) :
    (syzygyStep kupisch34)^[2] (some x) = none ∨
    (syzygyStep kupisch34)^[2] (some x) = some (1,2) := by
  have test : ∀ i : ZMod 2, ∀ l : Fin 5, IsIndec kupisch34 (i,l.val) →
      (syzygyStep kupisch34)^[2] (some (i,l.val)) = none ∨
      (syzygyStep kupisch34)^[2] (some (i,l.val)) = some (1,2) := by
    unfold IsIndec
    decide
  have b : ∀ i, kupisch34 i < 5 := by decide
  exact test x.1 ⟨x.2, lt_of_le_of_lt hx.2 (b _)⟩ hx

def hull (s : ZMod 5) : ZMod 5 × ℕ :=
  match s.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,2)
  | 3 => (1,3)
  | _ => (2,3)

lemma small (x : ZMod 5 × ℕ) (hx : IsIndec kupisch23321 x) : x.2 < 4 :=
  lt_of_le_of_lt hx.2 ((show ∀ i, kupisch23321 i < 4 by decide) x.1)

lemma canonical (x : ZMod 5 × ℕ) : IsInjHull kupisch23321 x (hull (socle x)) := by
  have valid : ∀ s, IsIndec kupisch23321 (hull s) ∧ socle (hull s) = s := by
    unfold IsIndec
    decide
  have test : ∀ i : ZMod 5, ∀ l : Fin 4, IsIndec kupisch23321 (i,l.val) →
      l.val ≤ (hull (socle (i,l.val))).2 := by
    unfold IsIndec
    decide
  refine ⟨⟨(valid _).1, ?_⟩, (valid _).2⟩
  intro y hy he
  rw [(valid _).2] at he
  rw [← he]
  exact test y.1 ⟨y.2,small y hy⟩ hy

def coStep : Option (ZMod 5 × ℕ) → Option (ZMod 5 × ℕ)
  | none => none
  | some x =>
    let e := hull (socle x)
    if x.2 < e.2 then some (e.1,e.2-x.2) else none

lemma computeCo {x y : ZMod 5 × ℕ} {j : ℕ} (h : IsCosyzygyPow kupisch23321 j x y) :
    coStep^[j] (some x) = some y := by
  induction j generalizing y with
  | zero => rw [IsCosyzygyPow] at h; rw [h]; rfl
  | succ j ih =>
    rw [IsCosyzygyPow] at h
    obtain ⟨z,hz,e,he,lt,rfl⟩ := h
    obtain rfl := uniqueHull he (canonical z)
    rw [iterate_succ_apply', ih hz]
    simp only [coStep, if_pos lt]

end OMA.Aux_mo_278086

open OMA.Aux_mo_278086

theorem OMA.solution : type_of% @OMA.S_mo_278086.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨ks2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n inst c hc m y hm h
    exact closed hc hm h
  · intro n inst c hc k m h
    exact descend hc (Nat.le_succ k) h
  · intro n inst c k h j
    induction j with
    | zero => intro m; rfl
    | succ j ih =>
      intro m
      rw [← Nat.add_assoc, nextImage]
      simp only [ih]
      exact (nextImage c k m).symm.trans (h m)
  · intro n inst c m p hc hm hp h
    exact periodic hc hm hp h
  · intro n inst c m e f h g
    exact uniqueHull h g
  · rintro n inst c m a b ⟨e,he,_,rfl⟩ ⟨f,hf,_,rfl⟩
    rw [uniqueHull he hf]
  · intro x hx
    rcases two x hx with h | h
    · exact Or.inl h
    right
    intro k hk
    have fix : syzygyStep kupisch34 (some (1,2)) = some (1,2) := by decide
    have bad : (syzygyStep kupisch34)^[k+2] (some x) = none := by
      rw [Nat.add_comm, iterate_add_apply, hk, zeroIter]
    rw [iterate_add_apply, h, iterate_fixed fix] at bad
    contradiction
  · unfold HasPdimAtMost
    decide
  · exact ⟨(1,3), by unfold IsIndec; decide, by decide⟩
  · rintro ⟨x,hx,h⟩
    rcases two x hx with g | g <;> rw [g] at h <;> revert h <;> decide
  · intro k hk m
    constructor
    · intro h
      obtain ⟨x,hx,g⟩ := descend ks2 hk h
      rcases two x hx with e | e <;> rw [e] at g
      · contradiction
      exact (Option.some.inj g).symm
    · rintro rfl
      exact ⟨(1,2), by unfold IsIndec; decide, iterate_fixed (by decide) k⟩
  have globalBound (x : ZMod 5 × ℕ) (hx : IsIndec kupisch23321 x) :
      HasPdimAtMost kupisch23321 3 x := by
    have test : ∀ i : ZMod 5, ∀ l : Fin 4, IsIndec kupisch23321 (i,l.val) →
        HasPdimAtMost kupisch23321 3 (i,l.val) := by
      unfold IsIndec HasPdimAtMost
      decide
    exact test x.1 ⟨x.2,small x hx⟩ hx
  refine ⟨ks5, globalBound, ?_, ?_, fun e he => globalBound e he.1, ?_, ?_⟩
  · unfold HasPdimAtMost
    decide
  · rintro i ⟨y,h⟩
    have test : ∀ a : ZMod 5, coStep^[4] (some (a,kupisch23321 a)) = none := by decide
    have g := computeCo h
    rw [test i] at g
    contradiction
  · intro i j hj m e h he
    have : j = 0 := by omega
    subst j
    rw [IsCosyzygyPow] at h
    subst m
    rw [uniqueHull he (canonical _)]
    have test : ∀ a : ZMod 5, HasPdimAtMost kupisch23321 0
        (hull (socle (a,kupisch23321 a))) := by
      unfold HasPdimAtMost
      decide
    exact test i
  · intro h
    have bad : ¬ HasPdimAtMost kupisch23321 1 (1,2) := by
      unfold HasPdimAtMost
      decide
    apply bad
    apply h 3 1 (by decide) (2,1) (1,2)
    · rw [IsCosyzygyPow]
      refine ⟨(3,kupisch23321 3), ?_, hull (socle (3,kupisch23321 3)), canonical _, ?_, ?_⟩
      · rw [IsCosyzygyPow]
      · decide
      · decide
    · exact canonical (2,1)
