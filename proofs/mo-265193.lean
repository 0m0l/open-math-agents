import OMAStatements.S_mo_265193
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Fin.Basic

open OMA.S_mo_265193

namespace OMA.P_mo_265193

def unfoldTree {A B X : Type} (step : X → B × (A → X)) (x : X) (p : List A) : B :=
  List.rec (motive := fun _ => X → B) (fun y => (step y).1)
    (fun a _ r y => r ((step y).2 a)) p x

theorem fc_inj (s t : FinCofin) (h : ∀ k, fcMem s k ↔ fcMem t k) : s = t := by
  rcases s with ⟨b,n⟩
  rcases t with ⟨c,m⟩
  have hn : n.testBit (n+m) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_le_of_lt (by omega) (show n+m < 2^(n+m) from Nat.lt_two_pow_self))
  have hm : m.testBit (n+m) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_le_of_lt (by omega) (show n+m < 2^(n+m) from Nat.lt_two_pow_self))
  have hbc : b = c := by
    have hh := h (n+m)
    cases b <;> cases c <;> simp_all [fcMem]
  subst c
  have he : n = m := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hh := h k
    cases b <;> cases hnk : n.testBit k <;> cases hmk : m.testBit k <;>
      simp_all [fcMem]
  subst m
  rfl

theorem decode_inj : Function.Injective fcDecode := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (x % 2 == 1) = (y % 2 == 1) at h1
  change x / 2 = y / 2 at h2
  have he : x % 2 = y % 2 := by
    by_cases hx : x % 2 = 1
    · have hy : y % 2 = 1 := by simpa [hx] using h1.symm
      omega
    · have hy : y % 2 ≠ 1 := by simpa [hx] using h1.symm
      omega
  omega

theorem decode_surj : Function.Surjective fcDecode := by
  rintro ⟨b,n⟩
  cases b
  · refine ⟨2*n, ?_⟩
    have h1 : 2*n % 2 = 0 := by omega
    have h2 : 2*n / 2 = n := by omega
    simp [fcDecode, h1, h2]
  · refine ⟨2*n+1, ?_⟩
    have h1 : (2*n+1) % 2 = 1 := by omega
    have h2 : (2*n+1) / 2 = n := by omega
    simp [fcDecode, h1, h2]

theorem compl_spec (s : FinCofin) (k : Nat) : fcMem (fcCompl s) k ↔ ¬ fcMem s k := by
  rcases s with ⟨b,n⟩
  cases b <;> cases h : n.testBit k <;> simp [fcMem, fcCompl, h]

theorem union_spec (s t : FinCofin) (k : Nat) : fcMem (fcUnion s t) k ↔
    (fcMem s k ∨ fcMem t k) := by
  rcases s with ⟨b,n⟩
  rcases t with ⟨c,m⟩
  cases b <;> cases c <;> cases hn : n.testBit k <;> cases hm : m.testBit k <;>
    simp [fcUnion, fcMem, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, hn, hm]

end OMA.P_mo_265193

open OMA.P_mo_265193

theorem OMA.solution : type_of% @OMA.S_mo_265193.main := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,compl_spec,union_spec,?_,?_,?_,?_⟩
  · intro S A B ⟨a⟩ ⟨b⟩ ⟨f,hf⟩
    obtain ⟨x,hx⟩ := hf (b, fun _ s => ¬ (f s).2 a s)
    have he := congrArg (fun p : B × (A → S → Prop) => p.2 a x) hx
    exact iff_not_self (Iff.of_eq he)
  · intro A B ha
    refine ⟨⟨fun b => (b,fun a => (ha a).elim), Prod.fst, ?_, ?_⟩⟩
    · intro b
      rfl
    · rintro ⟨b,f⟩
      apply Prod.ext
      · rfl
      · funext a
        exact (ha a).elim
  · intro A B
    constructor
    · refine ⟨⟨coalgStep, fun q p => List.casesOn p q.1 (fun a l => q.2 a l), ?_, ?_⟩⟩
      · intro t
        funext p
        cases p <;> rfl
      · rintro ⟨b,f⟩
        rfl
    · intro X step
      refine ⟨unfoldTree step, fun x => rfl, ?_⟩
      intro h hh
      funext x p
      induction p generalizing x with
      | nil => exact congrArg Prod.fst (hh x)
      | cons a p ih =>
        have he := congrArg (fun q : B × (A → CoalgTree A B) => q.2 a p) (hh x)
        exact he.trans (ih ((step x).2 a))
  · intro U mem h
    obtain ⟨s,hs⟩ := h (fun x => ¬ mem x x)
    exact iff_not_self (hs s)
  · intro S A B P ev ⟨a⟩ ⟨b⟩ hp ⟨e⟩
    obtain ⟨p,hp⟩ := hp (fun x => ¬ ev ((e x).2 a) x)
    obtain ⟨x,hx⟩ := e.surjective (b,fun _ => p)
    have hh := hp x
    have he := congrArg (fun q : B × (A → P) => q.2 a) hx
    rw [he] at hh
    exact iff_not_self hh
  · intro y z h
    exact decode_inj (fc_inj (fcDecode y) (fcDecode z) h)
  · refine ⟨1, ?_, ?_⟩
    · intro x
      simp [univMem,fcDecode,fcMem]
    · simp [univMem,fcDecode,fcMem]
  · intro k
    simp [fcEmpty,fcMem]
  · intro k
    simp [fcUniv,fcMem]
  · intro s t k
    simp only [fcInter, compl_spec, union_spec]
    push_neg
    rfl
  · intro j k
    simp [fcSingle,fcMem,Nat.testBit_two_pow,eq_comm]
  · refine ⟨fun k => ¬ univMem k k, ?_⟩
    intro s h
    obtain ⟨x,hx⟩ := decode_surj s
    have hh := h x
    rw [← hx] at hh
    exact iff_not_self hh
  · let e := Equiv.boolProdNatEquivNat
    let f : FinCofin × FinCofin ≃ Nat := (Equiv.prodCongr e e).trans Nat.pairEquiv
    exact ⟨Nat.pairEquiv.symm.trans (Equiv.prodCongr (Equiv.refl Nat)
      (f.symm.trans (finTwoArrowEquiv FinCofin).symm))⟩
