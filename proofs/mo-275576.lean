import OMAStatements.S_mo_275576

namespace OMA.P_mo_275576

open OMA.S_mo_275576
open Encodable Denumerable

section Coding

variable {α : Type} [Primcodable α]

private theorem prImpl {p q : α → Fml} (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun a => impl (p a) (q a)) :=
  Nat.Partrec.Code.primrec₂_pair.comp hp hq

private theorem prNeg {p : α → Fml} (hp : Primrec p) :
    Primrec (fun a => neg (p a)) :=
  prImpl hp (Primrec.const bot)

private theorem prConj {p q : α → Fml} (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun a => conj (p a) (q a)) :=
  prNeg (prImpl hp (prNeg hq))

private theorem prIff {p q : α → Fml} (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun a => iffF (p a) (q a)) :=
  prConj (prImpl hp hq) (prImpl hq hp)

private theorem prAll {i : α → ℕ} {p : α → Fml} (hi : Primrec i) (hp : Primrec p) :
    Primrec (fun a => all (i a) (p a)) :=
  Nat.Partrec.Code.primrec₂_prec.comp ((Primrec.ofNat Fml).comp hi) hp

private theorem prEx {i : α → ℕ} {p : α → Fml} (hi : Primrec i) (hp : Primrec p) :
    Primrec (fun a => ex (i a) (p a)) :=
  prNeg (prAll hi (prNeg hp))

private theorem prBase {i : α → ℕ} {p : α → Fml} (hi : Primrec i) (hp : Primrec p) :
    Primrec (fun a => base (i a) (p a)) :=
  Nat.Partrec.Code.primrec_rfind'.comp
    (Nat.Partrec.Code.primrec₂_pair.comp ((Primrec.ofNat Fml).comp hi) hp)

private theorem prReduct {p : α → Fml} (hp : Primrec p) :
    Primrec (fun a => reduct (p a)) :=
  Nat.Partrec.Code.primrec_rfind'.comp
    (Nat.Partrec.Code.primrec₂_comp.comp (Primrec.const Nat.Partrec.Code.zero) hp)

private theorem prAtom {s : α → ℕ} {xs : α → List ℕ} (hs : Primrec s) (hxs : Primrec xs) :
    Primrec (fun a => atom (s a) (xs a)) :=
  Nat.Partrec.Code.primrec₂_comp.comp ((Primrec.ofNat Fml).comp hs)
    ((Primrec.ofNat Fml).comp (Primrec.encode.comp hxs))

private theorem prMem {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => mem (i a) (j a)) :=
  prAtom (Primrec.const 1) (Primrec.list_cons.comp hi
    (Primrec.list_cons.comp hj (Primrec.const [])))

private theorem prEquals {i j : α → ℕ} (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => equals (i a) (j a)) :=
  prAtom (Primrec.const 0) (Primrec.list_cons.comp hi
    (Primrec.list_cons.comp hj (Primrec.const [])))

private theorem prAdd {n : α → ℕ} (hn : Primrec n) (k : ℕ) :
    Primrec (fun a => n a + k) :=
  Primrec.nat_add.comp hn (Primrec.const k)

private theorem prSeparation {n : α → ℕ} {p : α → Fml} (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun a => separation (n a) (p a)) := by
  unfold separation separationBody
  repeat first
    | exact hn
    | exact hp
    | apply prEx
    | apply prAll
    | apply prIff
    | apply prConj
    | apply prMem
    | apply prBase
    | apply prAdd
    | apply Primrec.const

private theorem prReplacement {n : α → ℕ} {p : α → Fml} (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun a => replacement (n a) (p a)) := by
  dsimp only [replacement]
  repeat first
    | exact hn
    | exact hp
    | apply prEx
    | apply prAll
    | apply prImpl
    | apply prIff
    | apply prConj
    | apply prMem
    | apply prEquals
    | apply prBase
    | apply prAdd
    | apply Primrec.const

private theorem prSkolem {n : α → ℕ} {p : α → Fml} (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun a => skolem (n a) (p a)) := by
  have hb := prBase (prAdd hn 1) hp
  have hargs : Primrec (fun a => (List.range (n a)).map Nat.succ) :=
    Primrec.list_map (Primrec.list_range.comp hn) (Primrec.succ.comp Primrec.snd)
  have hg : Primrec (fun a => graph (encode (p a)) 0 ((List.range (n a)).map Nat.succ)) :=
    prAtom (prAdd (Primrec.encode.comp hp) 2) (Primrec.list_cons.comp (Primrec.const 0) hargs)
  exact prImpl (prEx (Primrec.const 0) hb)
    (prAll (Primrec.const 0) (prImpl hg hb))

/-- Every witness request can be compiled into an input for the single selector. -/
private theorem computableWitnessRequest :
    Computable (fun q : ℕ × (Fml × List ℕ) => (encode (selectAt q.1 q.2.1), q.2.2)) := by
  apply Primrec.to_comp
  apply Primrec.pair
  · exact Primrec.encode.comp (Nat.Partrec.Code.primrec_rfind'.comp
      (Nat.Partrec.Code.primrec₂_prec.comp ((Primrec.ofNat Fml).comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))
  · exact Primrec.snd.comp Primrec.snd

end Coding

private theorem prZFC : Primrec zfc := by
  have hn : Primrec (fun q : ℕ × (ℕ × Fml) => q.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun q : ℕ × (ℕ × Fml) => q.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0))
    ((Primrec.list_getD (impl bot bot)).comp (Primrec.const finiteZFC) hn)
    (Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 1))
      (prSeparation (prAdd hn 2) hp) (prReplacement (prAdd hn 2) hp))

private theorem computableExtended : Computable extended :=
  Primrec.to_comp (Primrec.cond Primrec.fst
    (prSkolem (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (prReduct (prZFC.comp Primrec.snd)))

section Semantics

variable {E : Member} {f : Functions} {ρ : ℕ → ℕ}

private theorem satImpl (p q : Fml) :
    sat E (impl p q) f ρ ↔ (sat E p f ρ → sat E q f ρ) :=
  Iff.rfl

private theorem satAll (i : ℕ) (p : Fml) :
    sat E (all i p) f ρ ↔ ∀ x, sat E p f (Function.update ρ i x) := by
  simp only [all, sat, encode_ofNat]

private theorem satEx (i : ℕ) (p : Fml) :
    sat E (ex i p) f ρ ↔ ∃ x, sat E p f (Function.update ρ i x) := by
  classical
  simp [ex, neg, satImpl, satAll, bot, sat]

private theorem satGraph (s out : ℕ) (args : List ℕ) :
    sat E (graph s out args) f ρ ↔ f (s, args.map ρ) = ρ out := by
  simp only [graph, atom, sat, encode_ofNat, encodek, Option.getD_some]
  rfl

private theorem satMem (i j : ℕ) :
    sat E (mem i j) f ρ ↔ E (ρ i) (ρ j) := by
  simp only [mem, atom, sat, encode_ofNat, encodek, Option.getD_some]
  rfl

private theorem satBase (n : ℕ) (p : Fml) :
    sat E (base n p) f ρ ↔ setSat E p ((List.range n).map ρ) := by
  simp only [base, sat, encode_ofNat, setSat]
  have h : (fun i => if i < n then ρ i else 0) =
      (fun i => ((List.range n).map ρ).getD i 0) := by
    funext i
    by_cases hi : i < n <;> simp [hi, List.getD_eq_getElem?_getD]
  rw [h]

private def params (ρ : ℕ → ℕ) (n : ℕ) : List ℕ :=
  ((List.range n).map Nat.succ).map ρ

private theorem paramsUpdate (n y : ℕ) :
    params (Function.update ρ 0 y) n = params ρ n := by
  simp [params, List.map_map, Function.comp_def]

private theorem rangeUpdate (n y : ℕ) :
    (List.range (n + 1)).map (Function.update ρ 0 y) = y :: params ρ n := by
  rw [List.range_succ_eq_map, List.map_cons, Function.update_self]
  rw [← params, paramsUpdate]

private theorem paramsOfList (xs : List ℕ) :
    params (fun i => (0 :: xs).getD i 0) xs.length = xs := by
  apply List.ext_getElem
  · simp [params]
  · intro i hi hx
    simp [params, getElem?_pos xs i hx]

private theorem satSkolem (n : ℕ) (p : Fml) :
    sat E (skolem n p) f ρ ↔
      ((∃ y, setSat E p (y :: params ρ n)) →
        setSat E p (f (encode p, params ρ n) :: params ρ n)) := by
  simp only [OMA.S_mo_275576.skolem, satImpl, satEx, satAll, satGraph, Function.update_self,
    satBase, rangeUpdate]
  change ((_ → ∀ y, f (encode p, params (Function.update ρ 0 y) n) = y →
      setSat E p (y :: params ρ n)) ↔ _)
  simp only [paramsUpdate]
  refine ⟨fun h hex => h hex _ rfl, ?_⟩
  intro h hex y hy
  rw [← hy]
  exact h hex

private theorem originalAxioms (h : SatTheory extended E f) : IsZFC E := by
  intro q ρ
  exact h (false, q) ρ

private theorem skolemWitnesses (h : SatTheory extended E f) (p : Fml) (xs : List ℕ)
    (hex : ∃ y, setSat E p (y :: xs)) :
    setSat E p (f (encode p, xs) :: xs) := by
  let ρ : ℕ → ℕ := fun i => (0 :: xs).getD i 0
  have hs : sat E (skolem xs.length p) f ρ := h (true, 0, xs.length, p) ρ
  have hw := (satSkolem xs.length p).mp hs
  rw [show params ρ xs.length = xs from paramsOfList xs] at hw
  exact hw hex

private noncomputable def pickWitness (E : Member) (q : ℕ × List ℕ) : ℕ := by
  classical
  exact if h : ∃ y, setSat E (ofNat Fml q.1) (y :: q.2) then Classical.choose h else 0

private theorem expandedModel (h : IsZFC E) : SatTheory extended E (pickWitness E) := by
  rintro ⟨b, tag, n, p⟩ ρ
  cases b with
  | false => exact h (tag, n, p) ρ
  | true =>
      change sat E (skolem n p) (pickWitness E) ρ
      apply (satSkolem n p).mpr
      intro hex
      classical
      simpa only [pickWitness, ofNat_encode, dif_pos hex] using Classical.choose_spec hex

private theorem evalSelectAt (i : ℕ) (p : Fml) (xs : List ℕ) (y : ℕ) :
    setSat E (selectAt i p) (y :: xs) ↔
      sat E p (fun _ => 0) (Function.update (fun j => xs.getD j 0) i y) := by
  simp only [setSat, selectAt, sat, encode_ofNat, List.getD_cons_zero, List.getD_cons_succ]

private theorem requestedWitnesses (h : SatTheory extended E f) : ComputesWitnesses E f := by
  have hz := originalAxioms h
  have finite (j : ℕ) (xs : List ℕ) :
      sat E (finiteZFC.getD j (impl bot bot)) (fun _ => 0) (fun k => xs.getD k 0) :=
    hz (0, j, bot) _
  have useSelector (i : ℕ) (p : Fml) (xs : List ℕ)
      (hex : sat E (ex i p) (fun _ => 0) (fun j => xs.getD j 0)) :
      witnessAt E f i p xs := by
    obtain ⟨y, hy⟩ := (satEx i p).mp hex
    exact (evalSelectAt i p xs _).mp
      (skolemWitnesses h (selectAt i p) xs ⟨y, (evalSelectAt i p xs y).mpr hy⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    apply useSelector
    have hreg : sat E (impl (ex 1 (mem 1 0)) (ex 1 (regularAt 0 1 2)))
        (fun _ => 0) (fun j => [a].getD j 0) := finite 6 [a]
    apply (satImpl _ _).mp hreg
    obtain ⟨b, hb⟩ := ha
    refine (satEx 1 (mem 1 0)).mpr ⟨b, (satMem 1 0).mpr ?_⟩
    simpa using hb
  · intro a p xs
    apply useSelector
    exact hz (1, xs.length, p) _
  · intro a b
    exact useSelector 2 (pairAt 2 0 1 3) [a, b] (finite 2 [a, b])
  · intro a
    exact useSelector 1 (unionAt 1 0 2 3) [a] (finite 3 [a])
  · intro a
    exact useSelector 1 (powerAt 1 0 2 3) [a] (finite 4 [a])
  · intro a
    exact useSelector 1 wellOrderAt [a] (finite 7 [a])

end Semantics

theorem solve : type_of% @OMA.S_mo_275576.main := by
  intro hZFC A hA
  obtain ⟨E₀, h₀⟩ := hZFC
  obtain ⟨E, f, hmodel, hmem, hf⟩ :=
    hA extended computableExtended ⟨E₀, pickWitness E₀, expandedModel h₀⟩
  exact ⟨E, f, originalAxioms hmodel, hmem, Primrec.to_comp Primrec.beq, hf,
    requestedWitnesses hmodel⟩

end OMA.P_mo_275576

theorem OMA.solution : type_of% @OMA.S_mo_275576.main :=
  OMA.P_mo_275576.solve
