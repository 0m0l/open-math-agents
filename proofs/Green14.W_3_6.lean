import FormalConjectures.GreensOpenProblems.«14»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/857317f8ff235edc167ac585df4013b58ff6970c/proofs/Green14.W_3_6.lean
/- Exact mixed van der Waerden numbers as tabulated by Ahmed, Kullmann and Snevily,
https://arxiv.org/abs/1102.5433, Appendix A.
The order and certificate bridge below are adapted from Dominic
Dabish’s Apache-2.0 Green14 proofs, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf
of https://github.com/DomTheDeveloper/formal-conjectures. Credit: @Deldor14. -/

open Set
open scoped Classical

namespace Green14

theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  refine Or.imp ?_ ?_ (hM restricted)
  all_goals
    rintro ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
theorem W_ge_succ_of_not_mem (k r N : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

end Green14

open Set
open scoped Classical

namespace Green14.FunctionCertificateBridge

/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
private def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j+1 => starts m d j &&& (m >>> ((j+1)*d))

private theorem start_bit {m d a j : Nat}
    (h : ∀ i ≤ j, m.testBit (a + i*d) = true) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero => simpa [starts] using h 0 le_rfl
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (Nat.le_succ_of_le hi), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

private def clear (N k m : Nat) : Bool :=
  (List.range ((N-1)/(k-1))).all fun d => starts m (d+1) (k-1) == 0

private lemma mismatch {N k m : Nat} (hk : 2 ≤ k) (hc : clear N k m = true)
    {a d : Nat} (hd : 0 < d) (he : a + (k-1)*d < N) :
    ∃ i < k, m.testBit (a+i*d) = false := by
  by_contra! h
  have hmul : d*(k-1) ≤ N-1 := by rw [Nat.mul_comm]; omega
  have hle := (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).mpr hmul
  have hz := List.all_eq_true.mp hc (d-1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d by omega)] at hz
  have H := start_bit (a := a) (j := k-1) (m := m) (d := d) (by
    intro i hi
    simpa using h i (by omega))
  simp [hz] at H

def boolColor : Bool → Fin 2
  | false => 0
  | true => 1

lemma boolColor_injective : Function.Injective boolColor := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolColor]

def certificateColoring (N : Nat) (coloring : Nat → Bool) : Icc 1 N → Fin 2 :=
  fun x => boolColor (coloring (x.1 - 1))

private lemma mem_coe_finset_set_iff {N : Nat} {s : Finset (Icc 1 N)} {z : Nat} :
    z ∈ ({(x : Nat) | x ∈ s} : Set Nat) ↔ ∃ x ∈ s, (x : Nat) = z := by
  simp

lemma no_monoAP_of_hasAP_eq_false
    {N k mask : Nat} {coloring : Nat → Bool} {color : Bool}
    (hk : 2 ≤ k) (hcheck : clear N k mask = true)
    (hmask : ∀ i < N, coloring i = color → mask.testBit i = true) :
    ¬ ∃ s : Finset (Icc 1 N),
        ({(x : Nat) | x ∈ s}).IsAPOfLength k ∧
          ∀ x ∈ s, certificateColoring N coloring x = boolColor color := by
  rintro ⟨s, hAP, hmono⟩
  rcases hAP with ⟨start, step, hWith⟩
  let T : Set Nat := {(x : Nat) | x ∈ s}
  have hT : T.IsAPOfLengthWith k start step := hWith
  have term_mem (i : Nat) (hi : i < k) : start + i * step ∈ T := by
    rw [hT.2]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
  have start_mem : start ∈ T := by simpa using term_mem 0 (by omega)
  have last_mem : start + (k - 1) * step ∈ T := term_mem (k - 1) (by omega)
  rcases (mem_coe_finset_set_iff.mp start_mem) with ⟨x0, hx0s, hx0⟩
  rcases (mem_coe_finset_set_iff.mp last_mem) with ⟨xlast, hxlasts, hxlast⟩
  have hstart_lo : 1 ≤ start := by simpa [hx0] using x0.2.1
  have hstart_hi : start ≤ N := by simpa [hx0] using x0.2.2
  have hlast_hi : start + (k - 1) * step ≤ N := by simpa [hxlast] using xlast.2.2
  have hstep_pos : 0 < step := by
    by_contra hnot
    have hstep : step = 0 := Nat.eq_zero_of_not_pos hnot
    have hTsingle : T = {start} := by
      rw [hT.2]
      ext z
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hstep]
      · intro hz
        have hz' : z = start := by simpa using hz
        subst z
        refine ⟨0, ?_, by simp [hstep]⟩
        exact_mod_cast (show 0 < k by omega)
    have hcard : (k : ℕ∞) = 1 := by
      rw [← hT.1, hTsingle]
      simp
    have : k = 1 := by exact_mod_cast hcard
    omega
  have hend0 : start - 1 + (k - 1) * step < N := by omega
  obtain ⟨i, hi, hmismatch⟩ :=
    mismatch hk hcheck hstep_pos hend0
  have hiterm : start + i * step ∈ T := term_mem i hi
  rcases (mem_coe_finset_set_iff.mp hiterm) with ⟨x, hxs, hx⟩
  have hxindex : x.1 - 1 = start - 1 + i * step := by
    have hxval : x.1 = start + i * step := hx
    omega
  have hcolor := hmono x hxs
  have hbool : coloring (start - 1 + i * step) = color := by
    apply boolColor_injective
    simpa [certificateColoring, hxindex] using hcolor
  have hbound := Nat.mul_le_mul_right step (show i ≤ k-1 by omega)
  have ht := hmask _ (by omega) hbool
  simp_all

end Green14.FunctionCertificateBridge

open Green14.FunctionCertificateBridge
namespace OMA.VDW
open Set Green14
private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)

private def clauses (N k : Nat) (b : Bool) : List (Std.Sat.CNF.Clause Nat) :=
  (List.range N).flatMap fun j =>
    (List.range (N-(k-1)*(j+1))).map fun a =>
      (List.range k).map fun i => (a+i*(j+1),b)

private def formula (N r : Nat) : Std.Sat.CNF Nat :=
  ⟨(clauses N 3 true ++ clauses N r false).toArray⟩

private lemma block_forces {N k : Nat} (c : Icc 1 N → Fin 2) (b : Bool) (v : Fin 2)
    (bits : Nat → Bool)
    (hc : ∀ i (hi : i < N), bits i ≠ b → c ⟨i+1,by constructor <;> omega⟩ = v)
    (bad : ¬ ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = v) :
    ∀ C ∈ clauses N k b, Std.Sat.CNF.Clause.eval bits C = true := by
  intro C hC
  obtain ⟨j,_,a,ha,rfl⟩ := (by simpa [clauses] using hC :
    ∃ j < N, ∃ a < N-(k-1)*(j+1), (List.range k).map (fun i => (a+i*(j+1),b)) = C)
  by_contra h
  apply bad
  apply progression_at (d := j+1) (a := a) (by omega) c v
  · intro i
    have hle := Nat.mul_le_mul_right (j+1) (show i.val ≤ k-1 by omega)
    omega
  · intro i hi
    apply hc _ hi
    intro heq
    apply h
    apply List.any_eq_true.mpr
    exact ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,by simpa using heq⟩

private theorem of_unsat {N r : Nat} (hu : (formula N r).Unsat) :
    N ∈ Green14.mixedMonoAPGuaranteeSet 3 r := by
  intro c
  by_contra h
  rw [not_or] at h
  let bits (i : Nat) := if hi : i < N then decide (c ⟨i+1,by constructor <;> omega⟩ = 1) else false
  have hb (i : Nat) (hi : i < N) : bits i = decide (c ⟨i+1,by constructor <;> omega⟩ = 1) := by simp [bits,hi]
  have hval : (formula N r).eval bits = true := by
    apply Array.all_eq_true'.mpr
    intro C hC
    have hmem : C ∈ clauses N 3 true ∨ C ∈ clauses N r false := by simpa [formula] using hC
    rcases hmem with hr | hb'
    · apply block_forces c true 0 bits ?_ h.1 C hr
      intro i hi hn
      rw [hb i hi] at hn
      have hne : c ⟨i+1,by constructor <;> omega⟩ ≠ 1 := by simpa using hn
      exact (show ∀ x : Fin 2, x ≠ 1 → x = 0 by decide) _ hne
    · apply block_forces c false 1 bits ?_ h.2 C hb'
      intro i hi hn
      rw [hb i hi] at hn
      simpa using hn
  simpa [hu bits] using hval

end OMA.VDW

namespace OMA.VDW
open Std.Sat

/-- The positive and negative literals of a clause are two bit sets. -/
private abbrev Masks := Nat × Nat
private def holds (v : Nat → Bool) (c : Masks) : Prop :=
  ∃ i, (if v i then c.1 else c.2).testBit i = true

private def masks : CNF.Clause Nat → Masks
  | [] => (0,0)
  | (i,s)::xs =>
    let c := masks xs
    if s then (c.1 ||| 2^i,c.2) else (c.1,c.2 ||| 2^i)

private lemma literal_in_masks {x : Nat × Bool} {C : CNF.Clause Nat} (hx : x ∈ C) :
    (if x.2 then (masks C).1 else (masks C).2).testBit x.1 = true := by
  induction C with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · cases x with | mk i b => cases b <;> simp [masks,Nat.testBit_two_pow]
    · have hh := ih ht
      obtain ⟨i,b⟩ := y
      obtain ⟨j,c⟩ := x
      cases b <;> cases c <;> simp_all [masks]

/- The input encoding and the 31-site coloring are retained from the previous proof.
The 32-site upper bound uses a new finite search. Each branch tries both values
of one site. A branch ends only after an original progression clause has all
of its literals falsified. The kernel checks all 3,003 actions. -/

/-- A pair records which variables have already been set true and false. -/
private def agrees (v : Nat → Bool) (s : Masks) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧
    (∀ i, s.2.testBit i = true → v i = false)

private def splitState (s : Masks) (i : Nat) (b : Bool) : Masks :=
  if b then (s.1 ||| 2^i, s.2) else (s.1, s.2 ||| 2^i)

private theorem agrees_split (v : Nat → Bool) (s : Masks) (h : agrees v s) (i : Nat) :
    agrees v (splitState s i (v i)) := by
  obtain ⟨ht,hf⟩ := h
  cases hi : v i <;> simp only [agrees,splitState,if_true,if_false,Bool.false_eq_true]
  · refine ⟨ht,fun j hj => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with H|rfl
    · exact hf _ H
    · exact hi
  · refine ⟨fun j hj => ?_,hf⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with H|rfl
    · exact ht _ H
    · exact hi

private def conflict (s c : Masks) : Bool :=
  decide (c.1 &&& s.2 = c.1 ∧ c.2 &&& s.1 = c.2)

private theorem consistent {s c : Masks} {v : Nat → Bool}
    (h : agrees v s) (hc : holds v c) : conflict s c = false := by
  apply decide_eq_false
  rintro ⟨ht,hf⟩
  obtain ⟨i,hi⟩ := hc
  cases hv : v i with
  | false =>
    have ha := congrArg (fun n : Nat => n.testBit i) hf
    simp [hv] at hi
    simp [Nat.testBit_and,hi] at ha
    simpa [hv] using h.1 i ha
  | true =>
    have ha := congrArg (fun n : Nat => n.testBit i) ht
    simp [hv] at hi
    simp [Nat.testBit_and,hi] at ha
    simpa [hv] using h.2 i ha

/-- A small opcode splits on that variable. A larger one closes the current
branch with the indicated input clause. -/
private def advance (n : Nat) (rows : Array Masks) (op : Nat) : List Masks → List Masks
  | [] => []
  | s :: todo =>
    if op < n then splitState s op false :: splitState s op true :: todo
    else if h : op-n < rows.size then
      if conflict s rows[op-n] then todo else s :: todo
    else s :: todo

-- Six bits encode a split, ten bits encode a leaf. A leaf names one
-- specific clause, so conflict checking never searches through clauses.
private def decode (c : Nat) : Nat :=
  if c%2 = 0 then (c/2)%32 else 32+(c/2)%512

private def run (n : Nat) (rows : Array Masks) : Nat → Nat → List Masks → List Masks
  | 0, _, states => states
  | k+1, code, states => run n rows k (code >>> (if code%2 = 0 then 6 else 10)) (advance n rows (decode code) states)

private theorem run_sound {n : Nat} {rows : Array Masks} {v : Nat → Bool}
    (allrows : ∀ j (hj : j < rows.size), holds v rows[j]) (k code : Nat) (states : List Masks)
    (live : ∃ s ∈ states, agrees v s) : ∃ s ∈ run n rows k code states, agrees v s := by
  induction k generalizing code states with
  | zero => exact live
  | succ k ih =>
    apply ih
    obtain ⟨s,hm,hs⟩ := live
    cases states with
    | nil => simp at hm
    | cons first more =>
      let op := decode code
      change ∃ t ∈ advance n rows op (first::more), agrees v t
      by_cases hx : op < n
      · simp only [advance,if_pos hx,List.mem_cons] at *
        rcases hm with rfl|hm
        · exact ⟨_, by cases h : v op <;> simp [h], agrees_split v s hs op⟩
        · exact ⟨s,Or.inr (Or.inr hm),hs⟩
      · simp only [advance,if_neg hx]
        split
        next h =>
          rcases List.mem_cons.mp hm with rfl|hm
          · simp only [consistent hs (allrows _ h),Bool.false_eq_true,if_false]
            exact ⟨s,by simp,hs⟩
          · split <;> exact ⟨s,by simp [hm],hs⟩
        next => exact ⟨s,hm,hs⟩

private def rows32 : Array Masks := (formula 32 6).clauses.map masks

private def tape : Nat := 0x1f97ee298b66b91cdd1047280f40e974fde067c82bb2e627c5dc6a983d97101292e856cfa37442bc612d23943c93520155169363fa1c9bcac6d7c67782c481354427d8366f18eab9a5b17148059f655c650f24d4805545945d1372825a264770444c9187f62b8be65935a558d9280924df1849301149062fe5e48b185e17309493e41a249dd2e6dfe67fa2cca13d64947d9393027aa8936876d7c37c62c481354427f83e71196cc1a7b9735025a78564851f64e4c09eaa145d137281759847f244ce9a539ce2385e855c520169e159211dc0dd1186cfa41c220d43947d9393061b0259a89965f826353fe6c1b3396baba7274696c021ba048339461fa5d4451f64e4c186c0966a143c935204f48176163cee3a5091a7de278ae69914db0845200d38c96cfbd865c029aac61fa5d44a181d10926836c7836c22b4412503141c133181349492e3da1499c2a6cfa66f62bc612d23a857966d125031b33987a3a5974554450704cc604d25143c93520239a446ee43ca5a4f8ae5550704cc62b4420ce125051b1e139a0c88e757be7b66f641c202ca3a8750f24d4843ca36c259a9114ffb0717c6c784e68326b7966d4e6836c23143c935210f2965974554450704cc620ce50f3b8e940239a430ea2ed26a519ae338fe7f626af165d155111130fde2469c249fa25e8b941c133184d40155949aded81539a111907500c76fe4cd437d01a198ce639a5b1306dd386e406a4453fe50540bf2c0a69c264c649fa3ce425e8b8c3a8bb481759a9c67982e334068ca418864536c2591f6901a3253fe3ffa2976c2198859368669c249fa46d633f625e8b9d121b543c6c784140205232199fc8131261785cc250704cc6135005565145d137285fa8239263c6c39ce6227fe2d8c66793da760db30292ce1204b38135125ecab987e9751169465da0dab18d3e867bb2687c63402d4c14585149e13b3829b2a93e896dfe38482cca13d64a818467319eec9a9c1755845afa56ca52784ece0a6ca947d939301961a48744550a2518b65750f24d482bc6215012d259b3e93ba92d00e8d66b81e6565484a7c0c74c27f4e4c4874407ca1b3e92d00e6ec26ac650d6ca757ae7313d64947d9393121d285afa56ca52784ece2670a8f3b8e9401961a316c2f5492559d625866875cd4096be95b291fc8df19a6d7c424421564149e13b3863b827a2a9b5ef7c513687708e4d5622258fe439bdabc843286d1c7f9b3e93ba92d000d30e6d7c677842443a5a215640c5b0bd5025a2499e6f7ae1d36d632178de61407ca11190db58c4b4037441dc83a1da240d30e6d7c456842442c48215641ab192bf89bb3272f669ee0a1d7ae834464414031a3f98f0967d885416627c5dc652784ece18ee09e8a945d137285150196983d703ad29a5581df18861190dab1b266f64b40034c3981d1091105eca49fa3f783cdab8c5b0bd50239a48865d9ccfbd8c592c70fa5eee2949e13b38cbc8c3685f9aa9b645045403ce4163c95308eb98e120bb69292e65a2581d109100f480d31066f64eea4b403a1b924e990df19098e057bde14b4002ca3929f0e94246ec26ac60c740beec9b1e15db0c6a4430ea2ed26995214ff94150f59b0946214dca3d703ad217ea08e498f1b0e738515019698246822d689c93e557bdf19f6479ee13537c49fa0b6cb9b1e19bd94ffa24b5c1d4601a91107088f99a5ff202ca3a038964702ca3985e17308ffea65062466c43482d5c2b44225a516140c9a306674395632318d66b91dab70df407b3066ec25fcec8b32889504f59a96e05a35b7f8917286bca66ce3eecda058f68373c670cae925e0fbd869d2c585053fe50543268c163c95308bb6a27d669394c12ce5a8391e816bf6364010ce2933887b30661785cc2434804d60450519fe8eb7095b08f6a64fee4c4449f58962996463b827a265ff23a47a05afd8d900ab084738a4fee4c4404504a498ee8325eea1b1e0ad104940c8366b66ced953093fb931101141250704cc632f217e68919b10d214886259cc5f9a26bf65eee2a6b9ce8d8ee875b7c4654b1db89b7a3e72c26bca27f0d9cfe9abc87b3064fee4c443ae638484949e13b39c966714e4c32700a6ca279537c4fd219f20aecba6b7be1b4c4438481ecc49abc8df4067be87456842444193194df13f4867c82bb2e52784ece716be95b28c3888f988951a3e743bd6aa4d94e2980e610b70b193195ba88951a69c2537c4fd2b9afd93798a80e178c66199daf28d7f86bcb669c2537c4fd20b70b88694064444978b27151744dca256c98efa8e53017681551681671884e5588148c8ed85e1730941c133190d201559451744dca23da99ed9e599d10500c866854de636402941c133190d208969469c2537c4fd249fa46d6ba6b866137b6855070364051c121b13386bf629a7093f4927eae627c5dc63e743bd632f230da17e6a8f1b0e73a230682e50155c62537d65959745544466c4348124c0452519de161c15100b9610896299dc63aa66cfa5ff2394df13f48fde2e94cf3b8e9408f988951a9be77826313fe6c23f87e433640511d60ff9b0537c3f7828f4ba1787d9160469404978465433742566b1cf19b33ba74fe6bf61fd02a179f47f29060f65c404fee4c4412ce04d44a1f3a5023e6225413d205d86943c93520efa8e53161768165c086292094657816079fdf1995710153890b1924bd01dc8097d3129f031d306cfa235891f38ce590c74c189f17718dd1184edc48f645d234fa32e224e4a99728f7a3257ee2dd63a2389e6d7c647845b1e163c9530a260f65c401ec6493558411009288717c337424ea1868917dc0c92deb7b68b694022e25997c97bb80718a6b746570385221f185e8373786f74110b18e1204729257ee4eea4b402dd6396df15d30c591c806773df21970a28394e8d68fe63c22dce594970a1cb8627c5dc648f60aee0a68a99110f1888d908749852fa4f50b2018be4d13500556624d97e656b48357c1a70d1a501a3f98f08b7381561652fa4f500aeeb25d87683215059ab18d3e867bb27a6756570216df14be93d402bbac52784ece2d4c14587123d9174aa8ce379b5ad21814342d4c22d61458726d9d68b8767f54c245ea49d571a558073446c4c2872e1d1f1add07d38852fa4f503ef63c58b141c1331a291e6f50f24d482dce04d25a674bc2124c0452426d876759fdb130fdbb860f65c4058f254c249d1f135587d38878e194d562a401f4e219de13db12f0849301149050704cc68965d15510bd7093a88d6243b6838ca52539662f7ce4503ce499de1655093aa46b485158d1b5f13db12f0907ce27906459c5add0a90045308d9b5f13db12f080f3906dfe67fa42c64a6f4dca21d260f7c8ed5027a8259287c6679be373de826ecc9d7e9cbd82875771949e13b3923d827a2a51744dca2364620999d97292bfb28de81515840fed149e13b3923d89392a6d7c4f6c4bc24568424442678660f7a6814f6c41bd11ad2103fb46af2193b3923daa61785cc23b6838ca2f642d4c145850f5c0eb49c31ee2fd616e29a4d8065331ee9997c95ba8e350b348a8be339a5a9117d3302c4821d21354613db12f08df19094cf3b8e94093a88d6249a6717b61f37583a198e66340fea91398dd60e4bc237c61e4a421f8e64167fa992f080f3906dfe45ea42c62cca21d849c901ad209dbb473786a70121f7b68544e641c239911169e08749862fe5e4852fa4f5019700a6ab2233a5024ea2358186c09669147d93930f7c8ed52815e214d606dc6a4d94ded7be798454be925e02baac69c2414023646199d17dc00920c5bfe57ce537c4fd231e6b9afd997c8e350a966078266778531110b181151265ca5fce4afe0cf6c9b5f08f6a66b48664c3e6ad1f38668573fa6ff6190d20e3284931480e793e7419f2a8e990df188951a5bfe57ce537c4fd231e6b961c151013db12f08b96107ce699c6393e6a276ed1d9f1cde0487d79214be93d4125e029aac51f64e4c23e66a0b9a5993348e68351dad94be93d4125e0959ac6dfe4fee4c4445ea42c648f7c8ed50c9c0c1605d92880e6f87ce3507f40a8e583d971013fb931110b181351250f24d48235891eb9dd97c8a85e834d64213fb931110b1887612694052fa4f5049784654b26985e117ae834fee49bf19af2b66b7421a5013d4125e2c61fa5d443df23b54327030581764a0efa8e530bf98b7385369607e2075c81e

set_option maxRecDepth 8000 in
private theorem exhausted : run 32 rows32 3003 tape [(0,0)] = [] := by decide +kernel

private theorem forced : 32 ∈ Green14.mixedMonoAPGuaranteeSet 3 6 := by
  apply of_unsat
  intro v
  by_contra hv
  have H : (formula 32 6).eval v = true := by simpa using hv
  have allrows (i : Nat) (hi : i < rows32.size) : holds v rows32[i] := by
    have hj : i < (formula 32 6).clauses.size := by simpa [rows32] using hi
    obtain ⟨⟨j,b⟩,hm,he⟩ := List.any_eq_true.mp ((Array.all_eq_true.mp H) i hj)
    have hb : v j = b := by simpa using he
    refine ⟨j,?_⟩
    simpa [rows32,hb] using (literal_in_masks hm)
  have start : ∃ s ∈ ([(0,0)] : List Masks), agrees v s :=
    ⟨(0,0),by simp,by simp [agrees]⟩
  have live := run_sound (n := 32) allrows 3003 tape _ start
  rw [exhausted] at live
  simpa using live
end OMA.VDW

namespace OMA.GreenCertificate
private def red : Nat := 0x30620d0
private def blue : Nat := (2^31-1) ^^^ red
private def coloring (i : Nat) : Bool := !(red.testBit i)
end OMA.GreenCertificate

open OMA.GreenCertificate in
theorem OMA.solution : type_of% @Green14.W_3_6 := by
  apply le_antisymm (Nat.sInf_le OMA.VDW.forced)
  apply Green14.W_ge_succ_of_not_mem 3 6 31 (by decide) (by decide) ⟨_,OMA.VDW.forced⟩
  intro h
  rcases h (certificateColoring 31 coloring) with hr | hb
  · apply no_monoAP_of_hasAP_eq_false (k := 3) (color := false) (mask := red)
      (by decide) (by decide +kernel) ?_ hr
    intro i _ hi
    simpa [coloring] using hi
  · apply no_monoAP_of_hasAP_eq_false (k := 6) (color := true) (mask := blue)
      (by decide) (by decide +kernel) ?_ hb
    intro i hi hc
    change (((2^_ - 1 : Nat) ^^^ red).testBit i) = true
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi] <;> first | simpa [coloring] using hc | assumption
