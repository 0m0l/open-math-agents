import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @joshuaburkhart
-- H1 := ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →     (∀ v, C.degree v ≤ 6) →     (∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17))) →     (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →     (∀ i j : Fin 17, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →     ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →       (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-! A finite covering argument. A labelled part of a triangle-free graph on 17 vertices is extended
by one vertex with neighbourhood S; inside S all old edges must be absent. For every template and
every S a checked instruction either embeds the nine-vertex graph into the complement, or exhibits
8 pairwise non-adjacent vertices (excluded by hypothesis), or maps all remaining edges into a
template with one more label. A relabelling of a template that keeps its edges carries covered
neighbourhoods to covered neighbourhoods, so each template lists generators of such relabellings and
only one neighbourhood per orbit needs an instruction. The covering framework follows the merged proof
of `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2`. The search starts from the
11 labels the hypotheses describe (7 and 4, each independent). -/
namespace OMA.TriangleCover
open SimpleGraph

private def allI (k : Nat) (p : Fin k → Bool) := (List.finRange k).all p

private theorem takeI {k : Nat} {p : Fin k → Bool} (h : allI k p=true) (i : Fin k) :
    p i=true := List.all_eq_true.mp h i (List.mem_finRange i)

private def bit (graph i j : Nat) : Bool := graph.testBit (16*i+j)

private def expanded (k graph lo hi i j : Nat) : Bool :=
  if i=k then if j=k then false else hi.testBit j
  else if j=k then hi.testBit i
  else bit graph i j && !(lo.testBit i && lo.testBit j)

-- Labels take four bits in an instruction word while they fit, five at the last level.
private def dw (k : Nat) : Nat := if k<16 then 4 else 5

private def digit (k word i : Nat) : Fin (k+1) :=
  Fin.ofNat (k+1) ((word >>> (dw k*i)) % 2^(dw k))

private def distinct {k h : Nat} (d : Fin k → Fin h) :=
  allI k fun i => allI k fun j => decide (i=j) || decide (d i ≠ d j)

private theorem inj {k h : Nat} {d : Fin k → Fin h} (ok : distinct d=true) :
    Function.Injective d := by
  intro i j eq
  have test := takeI (takeI ok i) j
  simpa [eq] using test

private def Found {N : Nat} (n pattern : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ g : Fin n ↪ Fin N, ∀ i j, i<j → pattern.testBit (i.val*n+j.val)=false →
    ¬ C.Adj (g i) (g j)

-- Either the graph embeds in the complement, or q vertices are pairwise non-adjacent.
private def Done {N : Nat} (n pattern q : Nat) (C : SimpleGraph (Fin N)) : Prop :=
  Found n pattern C ∨ Found q 0 C

private def Good (N n pattern q k host : Nat) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 →
  ∀ l : Fin k ↪ Fin N, (∀ i j, C.Adj (l i) (l j) → bit host i.val j.val=true) →
    Done n pattern q C

private def closes (n pattern k host lo hi word : Nat) : Bool :=
  let d (i : Fin n) := digit k word i.val
  distinct d && allI n fun i => allI n fun j =>
    !decide (i<j) || pattern.testBit (i.val*n+j.val) ||
      !expanded k host lo hi (d i).val (d j).val

private theorem closes_sound {N n pattern k host lo hi word : Nat}
    (pass : closes n pattern k host lo hi word=true)
    (C : SimpleGraph (Fin N)) (l : Fin (k+1) ↪ Fin N)
    (cover : ∀ i j, C.Adj (l i) (l j) → expanded k host lo hi i.val j.val=true) :
    Found n pattern C := by
  obtain ⟨perm,check⟩ := Bool.and_eq_true_iff.mp pass
  let d : Fin n ↪ Fin (k+1) := ⟨fun i => digit k word i.val, inj perm⟩
  refine ⟨d.trans l,?_⟩
  intro i j lt missing edge
  have xy := cover (d i) (d j) edge
  have tst := takeI (takeI check i) j
  change expanded k host lo hi (d i).val (d j).val = true at xy
  change ((!decide (i<j) || pattern.testBit (i.val*n+j.val)) ||
    !expanded k host lo hi (d i).val (d j).val)=true at tst
  simp [lt,missing,xy] at tst

private def moves (k host lo hi word : Nat) (targets : List Nat) : Bool :=
  let d (i : Fin (k+1)) := digit k word i.val
  match targets[word >>> (dw k*(k+1))]? with
  | none => false
  | some next => distinct d && allI (k+1) fun i => allI (k+1) fun j =>
      !expanded k host lo hi i.val j.val || bit next (d i).val (d j).val

private def instruction (n pattern q k host lo hi w : Nat) (targets : List Nat) : Bool :=
  if w.testBit 0 then
    if w.testBit 1 then closes q 0 k host lo hi (w >>> 2) else closes n pattern k host lo hi (w >>> 2)
  else moves k host lo hi (w >>> 1) targets

private theorem instruction_sound {N n pattern q k host lo hi w : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (pass : instruction n pattern q k host lo hi w targets=true)
    (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (l : Fin (k+1) ↪ Fin N)
    (cover : ∀ i j, C.Adj (l i) (l j) → expanded k host lo hi i.val j.val=true) :
    Done n pattern q C := by
  unfold instruction at pass
  split at pass
  · split at pass
    · exact Or.inr (closes_sound pass C l cover)
    · exact Or.inl (closes_sound pass C l cover)
  · unfold moves at pass
    dsimp only at pass
    split at pass
    · contradiction
    · rename_i h idx
      obtain ⟨perm,check⟩ := Bool.and_eq_true_iff.mp pass
      let d (i : Fin (k+1)) := digit k (w >>> 1) i.val
      let p : Fin (k+1) ≃ Fin (k+1) := Equiv.ofBijective d
        ⟨inj perm,Finite.surjective_of_injective (inj perm)⟩
      apply rest h (List.mem_of_getElem? idx) C ht (p.symm.toEmbedding.trans l)
      intro a b adj
      have xy := cover (p.symm a) (p.symm b) adj
      have tst := takeI (takeI check (p.symm a)) (p.symm b)
      change (!expanded k host lo hi (p.symm a).val (p.symm b).val ||
        bit h (p (p.symm a)).val (p (p.symm b)).val)=true at tst
      simpa [xy] using tst

private def Fits (k s lo hi : Nat) : Prop := ∀ i : Fin k,
  (lo.testBit i.val=true → s.testBit i.val=true) ∧
  (s.testBit i.val=true → hi.testBit i.val=true)

-- The s-th bit records whether the membership choices in s fit the box.
-- Doubling the truth table allows either value of the next membership bit.
private def cube (lo hi : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let half := 2^k
    let inner := cube lo hi k % 2^half
    (if lo.testBit k then 0 else inner) ||| (if hi.testBit k then inner <<< half else 0)

private theorem cube_sound (lo hi k s : Nat) (hs : s < 2^k)
    (hit : (cube lo hi k).testBit s=true) : Fits k s lo hi := by
  induction k generalizing s with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    by_cases low : s < 2^k
    · have ss := Nat.testBit_lt_two_pow low
      have good : lo.testBit k=false ∧ (cube lo hi k).testBit s=true := by
        cases l : lo.testBit k <;> cases h : hi.testBit k <;>
          simp_all [cube,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.not_le_of_gt low]
      intro i
      induction i using Fin.lastCases with
      | last => simp [ss,good.1]
      | cast i => exact ih s low good.2 i
    · let t := s - 2^k
      have tl : t<2^k := by dsimp [t]; rw [pow_succ] at hs; omega
      have sk := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt low) hs
      have good : hi.testBit k=true ∧ (cube lo hi k).testBit t=true := by
        cases l : lo.testBit k <;> cases h : hi.testBit k <;>
          simp_all [cube,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.le_of_not_lt low,show s-2^k<2^k from tl,t]
      have same (i : Fin k) : s.testBit i.val=t.testBit i.val := by
        conv_lhs => rw [show s=2^k*1+t by dsimp [t]; omega]
        rw [Nat.testBit_two_pow_mul_add _ tl,if_pos i.isLt]
      intro i
      induction i using Fin.lastCases with
      | last => simp [sk,good.1]
      | cast i => simpa only [Fin.val_castSucc,same] using ih t tl good.2 i

private def Enough (n pattern q k host : Nat) (targets : List Nat) (mask : Nat) : Prop :=
  ∀ s, s < 2^k → mask.testBit s=true → ∃ lo hi w, Fits k s lo hi ∧
    instruction n pattern q k host lo hi w targets=true

private theorem merge {n pattern q k host targets a b} (x : Enough n pattern q k host targets a)
    (y : Enough n pattern q k host targets b) : Enough n pattern q k host targets (a ||| b) := by
  intro s small hit
  rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hit) with h | h
  · exact x s small h
  · exact y s small h

private theorem grow {N n pattern q k host total : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (ready : Enough n pattern q k host targets total) (small : k<N := by decide)
    (full : total=2^(2^k)-1 := by decide +kernel) :
    Good N n pattern q k host := by
  classical
  intro C ht l covered
  obtain ⟨v,hv⟩ : ∃ x, x ∉ Set.range l := by
    by_contra! sur
    have card := Fintype.card_le_of_surjective l (fun x => sur x)
    simp only [Fintype.card_fin] at card
    omega
  let hood (i : Fin k) := decide (C.Adj v (l i))
  let vbits := BitVec.ofBoolListLE (List.ofFn hood)
  let s : Fin (2^k) := ⟨vbits.toNat,by simpa [vbits] using vbits.isLt⟩
  have chosen (i : Fin k) : s.val.testBit i.val = decide (C.Adj v (l i)) := by
    change (BitVec.ofBoolListLE (List.ofFn hood)).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [hood,i.isLt]
  obtain ⟨lo,hi,w,fit,pass⟩ := ready s.val s.isLt (by simp [full,s.isLt])
  have lower (i : Fin k) (mem : lo.testBit i.val=true) : C.Adj v (l i) :=
    of_decide_eq_true ((chosen i).symm ▸ (fit i).1 mem)
  have upper (i : Fin k) (adj : C.Adj v (l i)) : hi.testBit i.val=true :=
    (fit i).2 (by simp [chosen,adj])
  apply instruction_sound rest pass C ht (Fin.Embedding.snoc l hv)
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt j.isLt] using upper j
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt i.isLt]
        using (fun h : C.Adj (l i) v => upper i h.symm)
    | cast j =>
      rw [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
      intro adj
      have no : ¬(lo.testBit i.val=true ∧ lo.testBit j.val=true) := fun hh =>
        C.isIndepSet_neighborSet_of_triangleFree ht v (lower i hh.1) (lower j hh.2) adj.ne adj
      cases a : lo.testBit i.val <;> cases b : lo.testBit j.val <;>
        simp_all [expanded,ne_of_lt i.isLt,ne_of_lt j.isLt]

-- A trit of zero leaves the new vertex's adjacency unrestricted.
-- One requires adjacency and two forbids it.
private def tritBounds : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | k+1, code =>
    let (lo,hi) := tritBounds k (code / 3)
    (2*lo + (if code%3=1 then 1 else 0),
     2*hi + (if code%3=2 then 0 else 1))

private def tritWidth (k : Nat) := (3^k-1).log2 + 1
private def firstBox (k stream : Nat) : Nat × Nat :=
  if stream.testBit 0 then
    let mask := (stream >>> 2) % 2^k
    if stream.testBit 1 then (0, (2^k-1) ^^^ mask) else (mask, 2^k-1)
  else tritBounds k ((stream >>> 1) % 2^(tritWidth k))
private def nextBox (k stream : Nat) :=
  stream >>> (if stream.testBit 0 then 2+k else 1+tritWidth k)

private def choices (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | count+1, s =>
    cube (firstBox k s).1 (firstBox k s).2 k ||| choices k count (nextBox k s)

private def mapWidth (bits : Nat) := bits%128
private def mapValue (bits prior : Nat) := prior + (bits >>> 7) % (2^(mapWidth bits))
private def mapTail (bits : Nat) := bits >>> (7+mapWidth bits)

private def checkBatch (n pattern q k host : Nat) (targets : List Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | count+1, shapes, bits, prior =>
    let word := mapValue bits prior
    instruction n pattern q k host (firstBox k shapes).1 (firstBox k shapes).2 word targets &&
      checkBatch n pattern q k host targets count (nextBox k shapes) (mapTail bits) word

private theorem batch_sound {n pattern q k host : Nat} {targets : List Nat}
    (count shapes bits prior : Nat)
    (ok : checkBatch n pattern q k host targets count shapes bits prior=true) :
    Enough n pattern q k host targets (choices k count shapes) := by
  induction count generalizing shapes bits prior with
  | zero =>
    intro s small hit
    simp [choices] at hit
  | succ c ih =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp ok
    apply merge
    · intro s small hit
      exact ⟨_,_,_,cube_sound _ _ _ _ small hit,current⟩
    · exact ih _ _ _ tail

private theorem certify (n pattern q k host : Nat) (targets : List Nat)
    (count shapes bits : Nat)
    (ok : checkBatch n pattern q k host targets count shapes bits 0=true) :
    Enough n pattern q k host targets (choices k count shapes) := batch_sound _ _ _ _ ok

-- ===== Symmetry =====
-- A relabelling of the k labels that keeps the template turns a covered neighbourhood into a
-- covered neighbourhood. The table of covered neighbourhoods (bit s = neighbourhood s) is closed
-- under generators of such relabellings; exchanging two labels moves table entries by a shift.

private theorem split_bit (u a : Nat) : ∃ q r, u = 2^(a+1) * q + r ∧ r < 2^(a+1) ∧ r.testBit a = u.testBit a :=
  ⟨u / 2^(a+1), u % 2^(a+1), (Nat.div_add_mod u (2^(a+1))).symm, Nat.mod_lt _ (Nat.two_pow_pos _), by
    rw [Nat.testBit_mod_two_pow]; simp⟩

-- Adding 2^a to a number whose bit a is clear sets that bit and changes no other.
private theorem add_pow_bits {u a : Nat} (h : u.testBit a = false) (i : Nat) :
    (u + 2^a).testBit i = (decide (i = a) || u.testBit i) := by
  obtain ⟨q, r, rfl, rlt, ra⟩ := split_bit u a
  rw [h] at ra
  have rsmall : r < 2^a := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases e : j = a
    · subst e; exact ra
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le rlt (Nat.pow_le_pow_right (by omega) (by omega)))
  have p2 : 2^(a+1) = 2 * 2^a := by rw [Nat.pow_succ]; omega
  have sum : 2^(a+1) * q + r + 2^a = 2^(a+1) * q + (2^a + r) := by omega
  have slt : 2^a + r < 2^(a+1) := by omega
  rw [sum, Nat.testBit_two_pow_mul_add q slt i, Nat.testBit_two_pow_mul_add q rlt i]
  by_cases c : i < a+1
  · simp only [c, if_true]
    by_cases e : i = a
    · subst e; simp [Nat.testBit_two_pow_add_eq, ra]
    · have lt : i < a := by omega
      simp [Nat.testBit_two_pow_add_gt lt, e]
  · have ne : i ≠ a := by omega
    simp [c, ne]

-- Subtracting 2^a from a number whose bit a is set clears that bit and changes no other.
private theorem sub_pow_bits {u a : Nat} (h : u.testBit a = true) (i : Nat) :
    (u - 2^a).testBit i = (!decide (i = a) && u.testBit i) := by
  obtain ⟨q, r, rfl, rlt, ra⟩ := split_bit u a
  rw [h] at ra
  have rbig : 2^a ≤ r := Nat.ge_two_pow_of_testBit ra
  have p2 : 2^(a+1) = 2 * 2^a := by rw [Nat.pow_succ]; omega
  have diff : 2^(a+1) * q + r - 2^a = 2^(a+1) * q + (r - 2^a) := by omega
  have dlt : r - 2^a < 2^(a+1) := by omega
  have dsmall : r - 2^a < 2^a := by omega
  have back : r = 2^a + (r - 2^a) := by omega
  rw [diff, Nat.testBit_two_pow_mul_add q dlt i, Nat.testBit_two_pow_mul_add q rlt i]
  by_cases c : i < a+1
  · simp only [c, if_true]
    by_cases e : i = a
    · subst e; simp [Nat.testBit_lt_two_pow dsmall]
    · have lt : i < a := by omega
      rw [back, Nat.testBit_two_pow_add_gt lt]
      simp [e, ← back]
  · have ne : i ≠ a := by omega
    simp [c, ne]

private def sw (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

private theorem sw_sw (a b i : Nat) : sw a b (sw a b i) = i := by
  unfold sw
  repeat' split
  all_goals omega

-- With bit a set and bit b clear, adding 2^b - 2^a exchanges the two bits.
private theorem swap_bits {u a b : Nat} (ab : a < b) (ha : u.testBit a = true) (hb : u.testBit b = false)
    (i : Nat) : (u + (2^b - 2^a)).testBit i = u.testBit (sw a b i) := by
  have le : 2^a ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
  have e : u + (2^b - 2^a) = (u + 2^b) - 2^a := by omega
  have mid : (u + 2^b).testBit a = true := by
    rw [add_pow_bits hb]; simp [ha]
  rw [e, sub_pow_bits mid, add_pow_bits hb]
  unfold sw
  by_cases ia : i = a
  · subst ia; simp [hb]
  · by_cases ib : i = b
    · subst ib; simp [ia, ha]
    · simp [ia, ib]


private theorem moved_small {k a b s t : Nat} (ak : a < k) (bk : b < k) (hs : s < 2^k)
    (h : ∀ i, t.testBit i = s.testBit (sw a b i)) : t < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have fix : sw a b i = i := by
    unfold sw
    repeat' split
    all_goals omega
  rw [h i, fix]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hi))

-- The table of M with labels a < b exchanged.
private def swapT (k a b M : Nat) : Nat :=
  if decide (a < b) && decide (b < k) then
    ((M &&& cube (2^a) ((2^k-1) ^^^ 2^b) k) <<< (2^b - 2^a)) |||
    ((M >>> (2^b - 2^a)) &&& cube (2^a) ((2^k-1) ^^^ 2^b) k) |||
    (M &&& (cube 0 ((2^k-1) ^^^ (2^a ||| 2^b)) k ||| cube (2^a ||| 2^b) (2^k-1) k))
  else 0

private theorem swapT_sound {k a b M s : Nat} (hs : s < 2^k)
    (hit : (swapT k a b M).testBit s = true) :
    ∃ t, t < 2^k ∧ M.testBit t = true ∧ ∀ i, t.testBit i = s.testBit (sw a b i) := by
  unfold swapT at hit
  split at hit
  · rename_i g
    have ab : a < b := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
    have bk : b < k := of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
    have ak : a < k := by omega
    have le : 2^a ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
    have inA : ∀ t, t < 2^k → (cube (2^a) ((2^k-1) ^^^ 2^b) k).testBit t = true →
        t.testBit a = true ∧ t.testBit b = false := by
      intro t tk h
      have fit := cube_sound _ _ _ _ tk h
      refine ⟨(fit ⟨a, ak⟩).1 (by simp [Nat.testBit_two_pow_self]), ?_⟩
      cases e : t.testBit b
      · rfl
      · have bad := (fit ⟨b, bk⟩).2 e
        simp [bk, Nat.testBit_two_pow_self] at bad
    rw [Nat.testBit_or, Nat.testBit_or] at hit
    rcases Bool.or_eq_true_iff.mp hit with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · rw [Nat.testBit_shiftLeft] at h1
        obtain ⟨ge, h1⟩ := Bool.and_eq_true_iff.mp h1
        have ge' : s ≥ 2^b - 2^a := of_decide_eq_true ge
        rw [Nat.testBit_and] at h1
        obtain ⟨m, hA⟩ := Bool.and_eq_true_iff.mp h1
        have tk : s - (2^b - 2^a) < 2^k := by omega
        obtain ⟨ta, tb⟩ := inA _ tk hA
        refine ⟨s - (2^b - 2^a), tk, m, ?_⟩
        intro i
        have key := swap_bits ab ta tb (sw a b i)
        have back : s - (2^b - 2^a) + (2^b - 2^a) = s := by omega
        rw [back, sw_sw] at key
        exact key.symm
      · rw [Nat.testBit_and, Nat.testBit_shiftRight] at h2
        obtain ⟨m, hA⟩ := Bool.and_eq_true_iff.mp h2
        obtain ⟨sa, sb⟩ := inA s hs hA
        have bits : ∀ i, (2^b - 2^a + s).testBit i = s.testBit (sw a b i) := by
          intro i
          rw [Nat.add_comm]
          exact swap_bits ab sa sb i
        exact ⟨2^b - 2^a + s, moved_small ak bk hs bits, m, bits⟩
    · rw [Nat.testBit_and, Nat.testBit_or] at h3
      obtain ⟨m, hE⟩ := Bool.and_eq_true_iff.mp h3
      refine ⟨s, hs, m, ?_⟩
      have same : s.testBit a = s.testBit b := by
        rcases Bool.or_eq_true_iff.mp hE with e | e
        · have fit := cube_sound _ _ _ _ hs e
          have na : s.testBit a = false := by
            cases c : s.testBit a
            · rfl
            · have bad := (fit ⟨a, ak⟩).2 c
              simp [ak, Nat.testBit_two_pow_self] at bad
          have nb : s.testBit b = false := by
            cases c : s.testBit b
            · rfl
            · have bad := (fit ⟨b, bk⟩).2 c
              simp [bk, Nat.testBit_two_pow_self] at bad
          rw [na, nb]
        · have fit := cube_sound _ _ _ _ hs e
          have pa := (fit ⟨a, ak⟩).1 (by simp [Nat.testBit_two_pow_self])
          have pb := (fit ⟨b, bk⟩).1 (by simp [Nat.testBit_two_pow_self])
          rw [pa, pb]
      intro i
      unfold sw
      split
      · rename_i e
        subst e
        exact same
      · split
        · rename_i e
          subst e
          exact same.symm
        · rfl
  · simp at hit

-- A relabelling is a word of exchanges, one byte each (a + 16 b with a < b), read from the low end.
private def permI : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | f+1, g, i => if g % 256 = 0 then i else permI f (g >>> 8) (sw (g % 16) ((g >>> 4) % 16) i)

private def permT (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, M => M
  | f+1, g, M =>
    if g % 256 = 0 then M else permT k f (g >>> 8) (swapT k (g % 16) ((g >>> 4) % 16) M)

private theorem permT_sound {k : Nat} : ∀ (f g M s : Nat), s < 2^k →
    (permT k f g M).testBit s = true →
    ∃ t, t < 2^k ∧ M.testBit t = true ∧ ∀ i, t.testBit i = s.testBit (permI f g i)
  | 0, _, _, s, hs, hit => ⟨s, hs, hit, fun _ => rfl⟩
  | f+1, g, M, s, hs, hit => by
    unfold permT at hit
    split at hit
    · rename_i z
      exact ⟨s, hs, hit, fun i => by simp [permI, z]⟩
    · rename_i z
      obtain ⟨t', tk', m', b'⟩ := permT_sound f _ _ s hs hit
      obtain ⟨t, tk, m, b⟩ := swapT_sound tk' m'
      refine ⟨t, tk, m, fun i => ?_⟩
      rw [b i, b' (sw _ _ i)]
      simp [permI, z]

private def pd (p i : Nat) : Nat := (p >>> (4*i)) % 16

-- The word g acts on the labels as the table p (four bits per label), injectively, inside the
-- k labels, and keeps the template.
private def autOK (k host g p : Nat) : Bool :=
  allI k fun i => (permI k g i.val == pd p i.val) && decide (pd p i.val < k) && allI k fun j =>
    (decide (i=j) || decide (pd p i.val ≠ pd p j.val)) &&
      (bit host i.val j.val == bit host (pd p i.val) (pd p j.val))

private def EnoughS (n pattern q k host : Nat) (targets : List Nat) (mask : Nat) : Prop :=
  ∀ s, s < 2^k → mask.testBit s=true → ∃ lo hi w, ∃ f : Fin k → Fin k,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j : Fin k, bit host i.val j.val = bit host (f i).val (f j).val) ∧
    (∀ i : Fin k, lo.testBit i.val=true → s.testBit (f i).val=true) ∧
    (∀ i : Fin k, s.testBit (f i).val=true → hi.testBit i.val=true) ∧
    instruction n pattern q k host lo hi w targets=true

private theorem plainS {n pattern q k host targets mask}
    (h : Enough n pattern q k host targets mask) : EnoughS n pattern q k host targets mask := by
  intro s small hit
  obtain ⟨lo, hi, w, fit, pass⟩ := h s small hit
  exact ⟨lo, hi, w, id, fun _ _ e => e, fun _ _ => rfl, fun i => (fit i).1, fun i => (fit i).2, pass⟩

private theorem mergeS {n pattern q k host targets a b} (x : EnoughS n pattern q k host targets a)
    (y : EnoughS n pattern q k host targets b) : EnoughS n pattern q k host targets (a ||| b) := by
  intro s small hit
  rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using hit) with h | h
  · exact x s small h
  · exact y s small h

private theorem moveS {n pattern q k host targets mask g p} (ok : autOK k host g p=true)
    (h : EnoughS n pattern q k host targets mask) :
    EnoughS n pattern q k host targets (permT k k g mask) := by
  intro s small hit
  obtain ⟨t, tk, m, b⟩ := permT_sound k g mask s small hit
  obtain ⟨lo, hi, w, f, inj, aut, lower, upper, pass⟩ := h t tk m
  have row (i : Fin k) := Bool.and_eq_true_iff.mp (takeI ok i)
  have eqp (i : Fin k) : permI k g i.val = pd p i.val :=
    eq_of_beq (Bool.and_eq_true_iff.mp (row i).1).1
  have lt (i : Fin k) : permI k g i.val < k := by
    rw [eqp i]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (row i).1).2
  have pair (i j : Fin k) := Bool.and_eq_true_iff.mp (takeI (row i).2 j)
  refine ⟨lo, hi, w, fun i => ⟨permI k g (f i).val, lt (f i)⟩, ?_, ?_, ?_, ?_, pass⟩
  · intro i j e
    apply inj
    have val : permI k g (f i).val = permI k g (f j).val := congrArg Fin.val e
    rw [eqp, eqp] at val
    have test := (pair (f i) (f j)).1
    simpa [val] using test
  · intro i j
    rw [aut i j]
    show bit host (f i).val (f j).val = bit host (permI k g (f i).val) (permI k g (f j).val)
    rw [eqp, eqp]
    exact beq_iff_eq.mp (pair (f i) (f j)).2
  · intro i mem
    have := lower i mem
    rwa [b] at this
  · intro i mem
    apply upper i
    rwa [b]

private def closeOnce (k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], M => M
  | g::gs, M => closeOnce k gs (M ||| permT k k g.1 M)

private def closeN (k : Nat) (gens : List (Nat × Nat)) : Nat → Nat → Nat
  | 0, M => M
  | r+1, M => closeN k gens r (closeOnce k gens M)

private theorem closeOnce_sound {n pattern q k host targets} : ∀ (gens : List (Nat × Nat)),
    gens.all (fun g => autOK k host g.1 g.2)=true → ∀ M, EnoughS n pattern q k host targets M →
    EnoughS n pattern q k host targets (closeOnce k gens M)
  | [], _, _, h => h
  | g::gs, ok, M, h => by
    have okg : autOK k host g.1 g.2=true := List.all_eq_true.mp ok g (by simp)
    have okr : gs.all (fun g => autOK k host g.1 g.2)=true :=
      List.all_eq_true.mpr fun q hq => List.all_eq_true.mp ok q (by simp [hq])
    exact closeOnce_sound gs okr _ (mergeS h (moveS okg h))

private theorem certifyS {n pattern q k host targets total} (gens : List (Nat × Nat)) (rounds : Nat)
    (h : Enough n pattern q k host targets total)
    (ok : gens.all (fun g => autOK k host g.1 g.2)=true := by decide +kernel) :
    EnoughS n pattern q k host targets (closeN k gens rounds total) := by
  have all : ∀ r M, EnoughS n pattern q k host targets M →
      EnoughS n pattern q k host targets (closeN k gens r M) := by
    intro r
    induction r with
    | zero => exact fun _ h => h
    | succ r ih => exact fun M h => ih _ (closeOnce_sound gens ok M h)
  exact all rounds total (plainS h)

private theorem growS {N n pattern q k host total : Nat} {targets : List Nat}
    (rest : ∀ h∈targets, Good N n pattern q (k+1) h)
    (ready : EnoughS n pattern q k host targets total) (small : k<N := by decide)
    (full : total=2^(2^k)-1 := by decide +kernel) :
    Good N n pattern q k host := by
  classical
  intro C ht l covered
  obtain ⟨v,hv⟩ : ∃ x, x ∉ Set.range l := by
    by_contra! sur
    have card := Fintype.card_le_of_surjective l (fun x => sur x)
    simp only [Fintype.card_fin] at card
    omega
  let hood (i : Fin k) := decide (C.Adj v (l i))
  let vbits := BitVec.ofBoolListLE (List.ofFn hood)
  let s : Fin (2^k) := ⟨vbits.toNat,by simpa [vbits] using vbits.isLt⟩
  have chosen (i : Fin k) : s.val.testBit i.val = decide (C.Adj v (l i)) := by
    change (BitVec.ofBoolListLE (List.ofFn hood)).getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    simp [hood,i.isLt]
  obtain ⟨lo,hi,w,f,inj,aut,lower,upper,pass⟩ := ready s.val s.isLt (by simp [full,s.isLt])
  obtain ⟨m,hm⟩ : ∃ m : Fin k ↪ Fin N, ∀ i, m i = l (f i) :=
    ⟨⟨fun i => l (f i),fun i j e => inj i j (l.injective e)⟩,fun _ => rfl⟩
  have hw : v ∉ Set.range m := by
    rintro ⟨x,hx⟩
    exact hv ⟨f x,(hm x).symm.trans hx⟩
  have low (i : Fin k) (mem : lo.testBit i.val=true) : C.Adj v (m i) := by
    rw [hm]
    exact of_decide_eq_true ((chosen (f i)).symm ▸ lower i mem)
  have up (i : Fin k) (adj : C.Adj v (m i)) : hi.testBit i.val=true := by
    rw [hm] at adj
    exact upper i (by simp [chosen,adj])
  have edges (i j : Fin k) (adj : C.Adj (m i) (m j)) : bit host i.val j.val=true := by
    rw [hm,hm] at adj
    rw [aut i j]
    exact covered (f i) (f j) adj
  clear hm lower upper covered aut chosen inj hv
  apply instruction_sound rest pass C ht (Fin.Embedding.snoc m hw)
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt j.isLt] using up j
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [Fin.Embedding.snoc_last,Fin.Embedding.snoc_castSucc,expanded,ne_of_lt i.isLt]
        using (fun h : C.Adj (m i) v => up i h.symm)
    | cast j =>
      rw [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_castSucc]
      intro adj
      have edge := edges i j adj
      have no : ¬(lo.testBit i.val=true ∧ lo.testBit j.val=true) := fun hh =>
        C.isIndepSet_neighborSet_of_triangleFree ht v (low i hh.1) (low j hh.2) adj.ne adj
      clear low up edges
      cases a : lo.testBit i.val <;> cases b : lo.testBit j.val <;>
        simp_all [expanded,ne_of_lt i.isLt,ne_of_lt j.isLt]

abbrev P : Nat := 2251801971660822
def hosts17 : List Nat := []
theorem level17 : ∀ h∈hosts17, Good 17 9 P 8 17 h := by
  simp [hosts17]

abbrev t16_0 : Nat := 0x40e020d010b007f00878071407220740878178017801780f080d900ba007c00
abbrev c16_0 := certify 9 P 8 16 t16_0 hosts17
def b16_0_0 := c16_0 9 0x4e034780f20c31030401b78071c02c1280c4800d 0xffef67eff10598bc047f9ed8b287610002238051bd462c510038302fd415cda27f687bc0e17490dc55083f99bdd40b20115a63906ab (by decide +kernel)
theorem h16_0 : Good 17 9 P 8 16 t16_0 := growS level17 (certifyS [(101,0xfedcba9875643210),(84,0xfedcba9876453210),(0xdb8732,0xfebcda9786542310),(0xed9821,0xfdecba8976543120),(0xfea910,0xefdcb9a876543201)] 2 b16_0_0)
abbrev t16_1 : Nat := 0x60d020f030b007f02878072e87020740878178017801780f080d9007c00f800
abbrev c16_1 := certify 9 P 8 16 t16_1 hosts17
def b16_1_0 := c16_1 10 0x784c0e078072ca00502aec20190187c04410067c0841 0xe0f86dc778513e1e9f4cf4c5b16ba30f5226fc3b00f9ff8ae805b0883d0785fb135e15ef94014bf8e0021dd2841086e01112638caab (by decide +kernel)
theorem h16_1 : Good 17 9 P 8 16 t16_1 := growS level17 (certifyS [(101,0xfedcba9875643210),(84,0xfedcba9876453210),(0xfda821,0xdefcb89a76543120),(0xdb8732,0xfebcda9786542310),(0xc9b3d2f1e0,0x10293ac87654bdfe)] 2 b16_1_0)
abbrev t16_2 : Nat := 0x41e020d010b007f00878061407220740878178017809380f080d900ba007c00
abbrev c16_2 := certify 9 P 8 16 t16_2 hosts17
def b16_2_0 := c16_2 19 0x40491380cb0634780f0187085cc81d3042040241600141837080240221006ec107b10074200d80064027f 0x1e8a7be737c15c5b50fe2210577474b01ba00b21240dff8fb16785e1868a12c1e945cebb02c807a2d42a1354081b9e08a108b7d0844de08c1df03a2aefbaa268825821eecbe117fa4edf6408aa400f5c0e59e9021188a0e9305e80a2bf7040f7c41f7801f07201120638caab (by decide +kernel)
theorem h16_2 : Good 17 9 P 8 16 t16_2 := growS level17 (certifyS [(101,0xfedcba9875643210),(0xdb8732,0xfebcda9786542310),(0xed9821,0xfdecba8976543120)] 2 b16_2_0)
abbrev t16_3 : Nat := 0x42d021d010b007f00878052406220740878178093805580f080d9003e00f800
abbrev c16_3 := certify 9 P 8 16 t16_3 hosts17
def b16_3_0 := c16_3 11 0x1460310024400510144186700904023f00c0400f70287c0411 0x780010a007f619c9e4a43938859845cf7a5f0c5b004612f02015d000ca002fd1eac80e780b117a10c00000ac00a468290eac (by decide +kernel)
theorem h16_3 : Good 17 9 P 8 16 t16_3 := growS level17 (certifyS [(0xfea954,0xefdcb9a876453210),(0xdb8732,0xfebcda9786542310),(0xdab9f8e7435260,0x87ac9dbfe0234516)] 1 b16_3_0)
abbrev t16_4 : Nat := 0x42e021d010b007f00878051406220740878178093805580f080d900ba007c00
abbrev c16_4 := certify 9 P 8 16 t16_4 hosts17
def b16_4_0 := c16_4 20 0x5180c9e030073d118b2234c0241401140901022042011003bc0221200250031003dc20150287d0015200340809 0x2ffffefbfbf164189acfcd2916dfb000cfcc4ff0843ff8022a9bd9bfd308fa3dcb22944d13bff843be2691b47782aef084d8041e2835c0c026b004103e117bbbef89e10aa07bd0761ffff87e512258b6356039d776108843ff8aabefc82a83c00803920000f07201112638caab (by decide +kernel)
theorem h16_4 : Good 17 9 P 8 16 t16_4 := growS level17 (certifyS [(0xdb8732,0xfebcda9786542310),(0xfea95410,0xefdcb9a876453201)] 1 b16_4_0)
abbrev t16_5 : Nat := 0x42a021e0119007f00878055406120660878178093807480f0805d00d9003e00
abbrev c16_5 := certify 9 P 8 16 t16_5 hosts17
def b16_5_0 := c16_5 13 0x146034780f0e03080140241220ec101100884804120084007f8087e0009 0xffa1fbefefc59ff8009d3a8644e16916fbf92e4fed0abffc7ffe10600001480020945fe882fff8ba3e1ef8fbccec625a4202fdc117fe8aab8220aa0119e53906ab (by decide +kernel)
theorem h16_5 : Good 17 9 P 8 16 t16_5 := growS level17 (certifyS [(0xd9e86453,0xf89cbade74365210),(0xdb874231,0xfebcda9786521430)] 2 b16_5_0)
abbrev t16_6 : Nat := 0x434022a0119007f0087804b4055206608781780d180b28074809b005d003e00
abbrev c16_6 := certify 9 P 8 16 t16_6 hosts17
def b16_6_0 := c16_6 8 0x100244e038858c0321003be021f200140419 0x108ff0fe843883f23ee48c5b4614781ce905bdfac21072a302b7e1060000274000052013c68218eab (by decide +kernel)
theorem h16_6 : Good 17 9 P 8 16 t16_6 := growS level17 (certifyS [(0xfea94321,0xefdcb9a876534120),(0xed985410,0xfdecba8976453201),(0xdb874231,0xfebcda9786521430)] 3 b16_6_0)
abbrev t16_7 : Nat := 0x8f008f078b007f008f207420742074e870178017801780f800df00f800f800
abbrev c16_7 := certify 9 P 8 16 t16_7 hosts17
def b16_7_0 := c16_7 9 0x5e03e060c81d310034182f0090404c10067c0411 0x1077be0015e8b21a103ffd4216620e72606482cbf9fffe1d8a6e9041df7c7ee90417e9f1783bfa01ef872010c88314eab (by decide +kernel)
theorem h16_7 : Good 17 9 P 8 16 t16_7 := growS level17 (certifyS [(254,0xefdcba9876543210),(235,0xfbdcea9876543210),(169,0xfedcb9a876543210),(152,0xfedcba8976543210),(101,0xfedcba9875643210),(84,0xfedcba9876453210),(49,0xfedcba9876541230),(16,0xfedcba9876543201),(0xfae9b8d7635140,0xa97c8febd3106254)] 2 b16_7_0)
abbrev t16_8 : Nat := 0x1b0042e021d010b008740512062904488480780c201a402708069005a103c20
abbrev c16_8 := certify 9 P 8 16 t16_8 hosts17
def b16_8_0 := c16_8 5 0x48730220403010097c0085 0x806729a1f28ae1e780000002b85dc7ffd11480020ac009067798aac (by decide +kernel)
theorem h16_8 : Good 17 9 P 8 16 t16_8 := growS level17 (certifyS [(0xf6a594,0x6edcb5487fa93210),(0xcb8732,0xfedbca9786542310),(0xeda95410,0xfdecb9a876453201),(0xb3c2d1e0,0xf0123a987654bcde),(0xbaf876c59342e1,0x81d5ab3f67c294e0)] 1 b16_8_0)
abbrev t16_9 : Nat := 0x938042e021d010b808740512062904408780780c281a482f08069005a103c20
abbrev c16_9 := certify 9 P 8 16 t16_9 hosts17
def b16_9_0 := c16_9 12 0x686e060f2001401d70139c104102404030100884083f00124480d 0xe7290a7f7136004f9e2ff66a28abefffe02f382b83841180018ae1d7f9b27fc2bb0000c401159e97a3008a30b3d880458005ffd9e985800aa013cc91b0eab (by decide +kernel)
theorem h16_9 : Good 17 9 P 8 16 t16_9 := growS level17 (certifyS [(0xeda95410,0xfdecb9a876453201),(0xb3c2d1e0,0xf0123a987654bcde),(0xcaf786b54392e1,0x71da5c26f8b349e0)] 1 b16_9_0)
abbrev t16_10 : Nat := 0x78408434822a81198087404b20551066087887806181528234844b082d101e20
abbrev c16_10 := certify 9 P 8 16 t16_10 hosts17
def b16_10_0 := c16_10 5 0x2037f00e040361181440439 0x8d7f400033a175017dfc18e28bbbb645ed7059885f39004f8b2013868798eab (by decide +kernel)
theorem h16_10 : Good 17 9 P 8 16 t16_10 := growS level17 (certifyS [(0xc9d863f2,0x2e89bacd73546f10),(0xeda94321,0xfdecb9a876534120),(0xcb874231,0xfedbca9786521430),(0xe6958472,0xf6dcba542e983710),(0xdc985410,0xfecdba8976453201)] 3 b16_10_0)
abbrev t16_11 : Nat := 0x38440c34822a8119c083404b2055106608788780618152823484c3082d101e20
abbrev c16_11 := certify 9 P 8 16 t16_11 hosts17
def b16_11_0 := c16_11 10 0x2c30c20d38804504114059d2005300340249112340439 0x82108a5c009e000370d902f1f27164ffffc0179b16d002a01f980f7e616727f051b10c4104b9f10d17d1dd07a019c4f321cab (by decide +kernel)
theorem h16_11 : Good 17 9 P 8 16 t16_11 := growS level17 (certifyS [(0xd6a58371,0xfe6cb5931da48270),(0xdc985410,0xfecdba8976453201),(0xfeca97d564b28130,0xef5a2c7194d60b83),(0xebc9d8a763f25140,0x2b89e7cda3106f54)] 2 b16_11_0)
abbrev t16_12 : Nat := 0x5b00b90187068b0187107410742878784087804702c700d1042e08b820f800
abbrev c16_12 := certify 9 P 8 16 t16_12 hosts17
def b16_12_0 := c16_12 10 0x4702c014f40014160f021040501024040441004fc0089 0x1429169132ac5b7f371f579d0b3f67ff0877e611801bc21c7cc1df83ff0b7defc3cd08a4e67c318868000856010ce6410aab (by decide +kernel)
theorem h16_12 : Good 17 9 P 8 16 t16_12 := growS level17 (certifyS [(219,0xfebcda9876543210),(169,0xfedcb9a876543210),(0xfe6571,0xefdcba9815643270),(0xdab9c8756140,0xfea89dbc51703264)] 1 b16_12_0)
abbrev t16_13 : Nat := 0x3190003b8027860b0197107410748868886807836780ce0051842e0878407840
abbrev c16_13 := certify 9 P 8 16 t16_13 hosts17
def b16_13_0 := c16_13 8 0x8074c01050087c200d02204003102044010d 0x2020c195a722bc3920bb10f859e3a05e40229801ff0421a1fd5400f7b27ff837812010c8f394cab (by decide +kernel)
theorem h16_13 : Good 17 9 P 8 16 t16_13 := growS level17 (certifyS [(169,0xfedcb9a876543210),(135,0xfedcba9786543210),(16,0xfedcba9876543201),(0xedf342,0x3decba987652f410),(0xcba89743f2,0x2edbc87a96534f10),(0xb5d4e2a190,0xf24c510876bd3ea9)] 2 b16_13_0)
abbrev t16_14 : Nat := 0x70b0f180978070b6087d064d064f0840978268326836087f0840f1898709870
abbrev c16_14 := certify 9 P 8 16 t16_14 hosts17
def b16_14_0 := c16_14 6 0x969048a0b00884021f010c4443d 0x217562cdca1166096600340016f1cb790cd1ec4209847ec44e06201246d620eab (by decide +kernel)
theorem h16_14 : Good 17 9 P 8 16 t16_14 := growS level17 (certifyS [(169,0xfedcb9a876543210),(215,0xfe7cba98d6543210),(226,0xf2dcba9876543e10),(101,0xfedcba9875643210),(252,0xcedfba9876543210),(131,0xfedcba9376548210),(180,0xfedc4a98765b3210),(16,0xfedcba9876543201),(0xfbdae897c432,0xb8a4fd7e965c2310),(0xfac98653e120,0xa1d9bfc6783450e2)] 2 b16_14_0)
abbrev t16_15 : Nat := 0x1a90021b0097840b81071074c0640878a06807830783e50051842e0878607860
abbrev c16_15 := certify 9 P 8 16 t16_15 hosts17
def b16_15_0 := c16_15 8 0x42004065b10014058101086101f000c4018d 0x1303bfeff0a15cd7c1c06f09b5ef6f45cd85549f310b4f285bd06561a88243d4880e5f64ff087a010c8f394cab (by decide +kernel)
theorem h16_15 : Good 17 9 P 8 16 t16_15 := growS level17 (certifyS [(101,0xfedcba9875643210),(16,0xfedcba9876543201),(0xeb98f342,0x3bdcea897652f410),(0xdca743f2,0x2ecdb798a6534f10),(0xecdba987f4,0x4cbed9a7865f3210),(0xdab9e8c76150,0xf8a79dbec1043265)] 1 b16_15_0)
def hosts16 : List Nat := [t16_0,t16_1,t16_2,t16_3,t16_4,t16_5,t16_6,t16_7,t16_8,t16_9,t16_10,t16_11,t16_12,t16_13,t16_14,t16_15]
theorem level16 : ∀ h∈hosts16, Good 17 9 P 8 16 h := by
  intro h hh
  simp only [hosts16,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16_0
  · exact h16_1
  · exact h16_2
  · exact h16_3
  · exact h16_4
  · exact h16_5
  · exact h16_6
  · exact h16_7
  · exact h16_8
  · exact h16_9
  · exact h16_10
  · exact h16_11
  · exact h16_12
  · exact h16_13
  · exact h16_14
  · exact h16_15

abbrev t15_0 : Nat := 0x7f010f007f0187007f007f2870087857805780578076807e007e007e00
abbrev c15_0 := certify 9 P 8 15 t15_0 hosts16
def b15_0_0 := c15_0 8 0x2d0186035001a21e30c32806ec033e0221 0x1225bc1ab11c36bb6bca12c39beffec4730df4cf211f898567188a21fa000023fb8f785e04690caea3 (by decide +kernel)
theorem h15_0 : Good 17 9 P 8 15 t15_0 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(33,0xedcba9876543120),(16,0xedcba9876543201),(236,0xcdeba9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210),(0xb8d7625140,0xe7c8a9bd2103654)] 2 b15_0_0)
abbrev t15_1 : Nat := 0x7f010b007f0087007f007f2074087857805780578076805f007e007e00
abbrev c15_1 := certify 9 P 8 15 t15_1 hosts16
def b15_1_0 := c15_1 17 0x58c13c018f00c30221e030c06806ec033e034140e988044518a06c14006809fc08a20631 0x47fdcb0cd41ff8c1c8f067f86e797d8563a59a3da238a8ee41ba25fffd20b40250a86c47fbff216800821ff5a9ea0fe05cf65d824983c0831c001c16e0000159f06f05e04690caea3 (by decide +kernel)
theorem h15_1 : Good 17 9 P 8 15 t15_1 := growS level16 (certifyS [(236,0xcdeba9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(84,0xedcba9876453210),(0xdb8732,0xebcda9786542310)] 2 b15_1_0)
abbrev t15_2 : Nat := 0x8f018b007f008f007f007f207468701780178017807e005f007e007e00
abbrev c15_2 := certify 9 P 8 15 t15_2 hosts16
def b15_2_0 := c15_2 20 0x62086107a80608c1ec019f00d000a01eb40e988046400b200d00d780904303a04c100cfa0034047e0411 0x3fced63d445156f74e711c27fe7be84701f1610711e01f8018aabd00da425bde4280d482c8279847001043ffddfe01fc043bf3c049ffddea1ab8f210b61e1d606a702846f5f2e0c400010f707785f80004604690caea3 (by decide +kernel)
theorem h15_2 : Good 17 9 P 8 15 t15_2 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(49,0xedcba9876541230),(16,0xedcba9876543201),(202,0xedabc9876543210),(169,0xedcb9a876543210),(235,0xbdcea9876543210)] 2 b15_2_0)
abbrev t15_3 : Nat := 0x20d010b007f0087007f40722074087817801780178074805d003e007c00
abbrev c15_3 := certify 9 P 8 15 t15_3 hosts16
def b15_3_0 := c15_3 21 0x1b41692da0a7c09008b3682e65b41734da07a314104ac0650090914e062c2192200580e58802401f602c10320809fc20fa0631 0x13fffec0007bc000103b30e3c37f841c8c906ffffd00000000001073c81f200008dce3b9ffff60000000000815db97efe3eb0d1bf83e27a7d8738001d100280008921af078a709620001fc82387f8d0312c4fef0811c00c1fcf29406207fd10c420fbcb0ee1d2c366424a000015af06f05e04690caea3 (by decide +kernel)
theorem h15_3 : Good 17 9 P 8 15 t15_3 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(202,0xedabc9876543210),(0xed9821,0xdecba8976543120),(0xdb8732,0xebcda9786542310)] 2 b15_3_0)
abbrev t15_4 : Nat := 0x20f030b007f0287007f68702074087817801780178074805d007c007c00
abbrev c15_4 := certify 9 P 8 15 t15_4 hosts16
def b15_4_0 := c15_4 25 0x1b2e3acda07a31d80ca02aa19328e08073c21a220058862a074e0022201100dd82cec20ea024105c788034219a061f080e8067c10820221 0x5eb388cfffff742140d01498d7937174fa6174a6e458624abf375bb4490be80ca011e4733e06b4f2cc70e5fe6814eef7e606e36e3dc9a2380003e0040f8483f6754492eb26f873d3ffc803dfc61fffe22fa03c21984544419ed5ee0b413d8018a00011bead44315242216a686f05e04692caea3 (by decide +kernel)
theorem h15_4 : Good 17 9 P 8 15 t15_4 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(16,0xedcba9876543201),(202,0xedabc9876543210),(0xdb8732,0xebcda9786542310)] 2 b15_4_0)
abbrev t15_5 : Nat := 0x97010f007f0187007f007f2870486817801780570036807e007e007e00
abbrev c15_5 := certify 9 P 8 15 t15_5 hosts16
def b15_5_0 := c15_5 13 0x18416b01b680f0346800510f1a00840c76188d04168067c05020221 0x2217ee17c23842c84bb0491240be0f44b03dcc2b0f37f79809200008443dfb9a62486f7288788e100ef10e47a74083707fe10bff803a0486d0eaa3 (by decide +kernel)
theorem h15_5 : Good 17 9 P 8 15 t15_5 := growS level16 (certifyS [(33,0xedcba9876543120),(16,0xedcba9876543201),(101,0xedcba9875643210),(202,0xedabc9876543210),(169,0xedcb9a876543210),(0xed8743,0xdecba9786534210)] 2 b15_5_0)
abbrev t15_6 : Nat := 0x21d010b007f0087007f40622074087817801780558074805d003e007c00
abbrev c15_6 := certify 9 P 8 15 t15_6 hosts16
def b15_6_0 := c15_6 36 0xda0aa76d053e3682aa5b414f4da0b9a6d03d18a08250112b01c43054327001108c8e062c2312a14f50b184336008a200901c08434503a608814439841c404822011100280884036e0877050f84076002a0809 0x4ffffb0000f0000040b00004ffff100000419ffff60001e00000817e000bdffe20001e833fffec0000000001029fdcbe8f227c88f2c38c7c7e839e5e012f92429c51155be0d58b12c0001f00307f06ffe06a0080fbe20e2f0f43bc3801cfd321e401177ffe0a1cb2569398411f016863c259f324457ef0e862d2b050666159541ba00011c003c083900212fd211f80000003f21dc4e0dff1ec61888a6057a17d7008906e800047fc9577d0452700f0620492ce6aa3 (by decide +kernel)
theorem h15_6 : Good 17 9 P 8 15 t15_6 := growS level16 (certifyS [(101,0xedcba9875643210),(202,0xedabc9876543210),(0xdb8732,0xebcda9786542310)] 1 b15_6_0)
abbrev t15_7 : Nat := 0x7f009f007f009f007f007f007f2860578057807f007f007f007f007f00
abbrev c15_7 := certify 9 P 8 15 t15_7 hosts16
def b15_7_0 := c15_7 19 0x780c780604710079803ac04ce00e7021c801ec192a0435003b83234049e00cf020e800fd44020381 0xdf7fa05f335a43e90963d14817fffffff0f7ef082687a3df6617f0ce175d1142f8900cec96d9e87a2a2c230e65f14018fda1db3d114ec944c371efc20bf785cb837fc600528ef8bdb1feeeeeeee21eca86421a1 (by decide +kernel)
theorem h15_7 : Good 17 9 P 8 15 t15_7 := growS level16 (certifyS [(236,0xcdeba9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210),(152,0xedcba8976543210),(219,0xebcda9876543210),(101,0xedcba9875643210),(67,0xedcba9876534210),(50,0xedcba9876542310)] 2 b15_7_0)
abbrev t15_8 : Nat := 0x9f009f007f009f007f007f007f6860178017807f007f007f007f007f00
abbrev c15_8 := certify 9 P 8 15 t15_8 hosts16
def b15_8_0 := c15_8 11 0x26040b039c032f01803cca11aa00d080e82074083a003f 0x3ffc00003d01863a738921f1ce17ccd8cfeec2587a4aec9c49fdffe16c6da818390005c0017fc600520486deeaa3 (by decide +kernel)
theorem h15_8 : Good 17 9 P 8 15 t15_8 := growS level16 (certifyS [(67,0xedcba9876534210),(50,0xedcba9876542310),(33,0xedcba9876543120),(16,0xedcba9876543201),(101,0xedcba9875643210),(237,0xdecba9876543210),(219,0xebcda9876543210),(202,0xedabc9876543210)] 3 b15_8_0)
abbrev t15_9 : Nat := 0xbf00bf007f00bf007f007f007f684017807f007f007f007f007f007f00
abbrev c15_9 := certify 9 P 8 15 t15_9 hosts16
def b15_9_0 := c15_9 12 0xce019780c03c601c7041c810e44072007b040e81074403a003f 0x87c7385eaadabfea896fefffef107c77c5838470005f68004a0fdd0066217a2c60238002fb400257de80520486fecaa3 (by decide +kernel)
theorem h15_9 : Good 17 9 P 8 15 t15_9 := growS level16 (certifyS [(84,0xedcba9876453210),(67,0xedcba9876534210),(50,0xedcba9876542310),(33,0xedcba9876543120),(237,0xdecba9876543210),(219,0xebcda9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210)] 3 b15_9_0)
abbrev t15_10 : Nat := 0x7f0119007f0087007f007f2066087857805780768076805f005f007e00
abbrev c15_10 := certify 9 P 8 15 t15_10 hosts16
def b15_10_0 := c15_10 9 0x78030c048780c300a200900bda066c0702027f 0x77e1b8a1c9e3f615f000758505108712df8fba68424d508c70d400c108988b68108e049ece6aa3 (by decide +kernel)
theorem h15_10 : Good 17 9 P 8 15 t15_10 := growS level16 (certifyS [(236,0xcdeba9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210),(67,0xedcba9876534210),(33,0xedcba9876543120),(101,0xedcba9875643210),(0xdb874231,0xebcda9786521430)] 2 b15_10_0)
abbrev t15_11 : Nat := 0x7f007f087d1082007f007f007f087d778077807780778077806f007780
abbrev c15_11 := certify 9 P 8 15 t15_11 hosts16
def b15_11_0 := c15_11 16 0xf018178403c600eb0170831c401e60ce910338119404ca0c1d001f808d4c4022009 0xaaaee7b6625b3e60c19d454040390000e86826ad508eab490835f6a51dc1eff527070f70006d4e01f81c800068ee88e6030840003a27cf7b7b23dddddddc416ca86421a2 (by decide +kernel)
theorem h15_11 : Good 17 9 P 8 15 t15_11 := growS level16 (certifyS [(237,0xdecba9876543210),(218,0xeacbd9876543210),(169,0xedcb9a876543210),(152,0xedcba8976543210),(199,0xed7ba98c6543210),(101,0xedcba9875643210),(84,0xedcba9876453210),(67,0xedcba9876534210)] 3 b15_11_0)
abbrev t15_12 : Nat := 0xa70119007f00a7007f007f2066485817805f00368036805f005f007e00
abbrev c15_12 := certify 9 P 8 15 t15_12 hosts16
def b15_12_0 := c15_12 15 0x3405b00618091e0186014081320099002805ec4032819b007d80a7d000a00154c 0x83693a83e25a1b601595823c81dfbc70299895bfac04b221ffcf011fff800007bb8afa09c4504597c1aa5b81219bff3643112dd011d11c00010f336985e046adee8a3 (by decide +kernel)
theorem h15_12 : Good 17 9 P 8 15 t15_12 := growS level16 (certifyS [(82,0xedcba9876243510),(33,0xedcba9876543120),(67,0xedcba9876534210),(235,0xbdcea9876543210),(202,0xedabc9876543210),(169,0xedcb9a876543210)] 2 b15_12_0)
abbrev t15_13 : Nat := 0x60d010b007f00874072407220740878178017801780708059003e007800
abbrev c15_13 := certify 9 P 8 15 t15_13 hosts16
def b15_13_0 := c15_13 25 0x1b54a741f0190045ac0f818b00dda074e002301cb1004c60c4402228090110a806431ae8005100a80904047e08c10c04c0055001a0849 0x40864e2d51b8c77970a98c99e07712cd6681f8503bc47c259dd6f92588fc3102b984500007ffff7f787a0060ff47f3de2115a07e018800078087f8cbb77c3ddd59e84622fe00efd0f40000018800000310bf04033401383ab80bc035716a84729eaa062000013a000705e0492ce6aa3 (by decide +kernel)
theorem h15_13 : Good 17 9 P 8 15 t15_13 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(169,0xedcb9a876543210),(0xdb8732,0xebcda9786542310)] 2 b15_13_0)
abbrev t15_14 : Nat := 0x21e0119007f0087007f40612066087817801780748074805d005d003e00
abbrev c15_14 := certify 9 P 8 15 t15_14 hosts16
def b15_14_0 := c15_14 13 0x1b41560da0aaf14024ac060881441d840e4044201bb0344809fc100a0419 0x27fffd8000787878205aedcbf7f25ef7e05c4f1f00954941294c89ac159361ba0001180103e025d843510d182c111e81e2018c000015800004e0490ce6aa3 (by decide +kernel)
theorem h15_14 : Good 17 9 P 8 15 t15_14 := growS level16 (certifyS [(101,0xedcba9875643210),(67,0xedcba9876534210),(33,0xedcba9876543120),(202,0xedabc9876543210),(0xd9e86453,0x89cbade74365210),(0xdb874231,0xebcda9786521430)] 2 b15_14_0)
abbrev t15_15 : Nat := 0x2e70410b007f4087400f400f2074087851805180518036801f003e003e00
abbrev c15_15 := certify 9 P 8 15 t15_15 hosts16
def b15_15_0 := c15_15 10 0x36a753040c1040682045406201bb819d809040c3e019f 0x35852601bd17a2d75850ec02103b1d2ffffd11c043ff3f84710ffd7d511cba33be1c86c07f8f88fbbc184357fb5086204a7fc8ca3 (by decide +kernel)
theorem h15_15 : Good 17 9 P 8 15 t15_15 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xdb8732,0xebcda9786542310),(0xecb3d2a190,0xc2e31087654bda9)] 2 b15_15_0)
abbrev t15_16 : Nat := 0x22a0119007f0087007f40552066087817805580368074801f005d003e00
abbrev c15_16 := certify 9 P 8 15 t15_16 hosts16
def b15_16_0 := c15_16 24 0xda0a746d0464b682d25b41188da08e46d05398a20250112b01a868f02a61151088a80c040e022011100294164027e00f70248c087c203a0419 0x27fffd8000000000205f8002f80000000020d21fbb20d0122cdf40c410459832eda321419c0036df2060b9f48122eb2759a30a0df9713c004000e4f2fb0ae53e6ff7212ddffff9a2080203ffffd000e604f27010807fc39fffe2238e245c8288fbe559f9c45d81842e1eef001f06f800046519aae0e500008ffce1e1908a0490ce6aa3 (by decide +kernel)
theorem h15_16 : Good 17 9 P 8 15 t15_16 := growS level16 (certifyS [(202,0xedabc9876543210),(0xed985410,0xdecba8976453201),(0xdb874231,0xebcda9786521430)] 2 b15_16_0)
abbrev t15_17 : Nat := 0x81007f007f007f007f007f007f407e3f803f803f803f803f803f807f00
abbrev c15_17 := certify 9 P 8 15 t15_17 hosts16
def b15_17_0 := c15_17 31 0x780c038e03c106708078c01ce02e100e98035c05a20cc900e58033c1b8b00730138803ac00de0269006d830e404b2003f011c831d418da0c5d061ec080479a30005 0x44704a0aa12c0003a16094dd423caa1260d4317ff00ec0003af39e03c3d0c5ffc03b0000eb02d6db0f5dd09a86a20bff0076e0f6fec3dc206483022de81fec3997cf01e1ed05ff84390000efcae781f11515eae0ce0052461cf7f00940003b68743b43dfffe000022ff00000d7800005a8d1d9a11f8889114395554cc83bcca86421a2 (by decide +kernel)
theorem h15_17 : Good 17 9 P 8 15 t15_17 := growS level16 (certifyS [(220,0xecdba9876543210),(203,0xedbca9876543210),(186,0xedcab9876543210),(169,0xedcb9a876543210),(152,0xedcba8976543210),(101,0xedcba9875643210),(84,0xedcba9876453210)] 3 b15_17_0)
abbrev t15_18 : Nat := 0x8f008f007f008f007f007f007f68701780178017807f007f007f007f00
abbrev c15_18 := certify 9 P 8 15 t15_18 hosts16
def b15_18_0 := c15_18 19 0x6cca0d3e10605810e208330738065e03507988035400a0c8d2e0e8067c403a015f00092c001fc047e043d 0xfbfd974f9f169ef7f891873148189200081080878427387623f7d69c0d43e39c2f10f64ba704b07b87833414f0ef211dffde7de624b6b42b8390f311033000023f7fe01687e10978006f38cf05b80004604690caea3 (by decide +kernel)
theorem h15_18 : Good 17 9 P 8 15 t15_18 := growS level16 (certifyS [(202,0xedabc9876543210),(169,0xedcb9a876543210),(152,0xedcba8976543210),(237,0xdecba9876543210),(219,0xebcda9876543210),(50,0xedcba9876542310),(33,0xedcba9876543120),(101,0xedcba9875643210),(16,0xedcba9876543201)] 3 b15_18_0)
abbrev t15_19 : Nat := 0x878008f008f4187007f007f0878387047804780478077003e003e003e00
abbrev c15_19 := certify 9 P 8 15 t15_19 hosts16
def b15_19_0 := c15_19 14 0x39c26d8c3df018609443c702bb0c0683134119a024100cf8160608820421 0xc3b32c4311658579cdc24e5e5ca7084969685e07092246d0dc4124244503384753700083b80c02304f07863fdc0417e00011fa0ee0b7b00085a04690caea3 (by decide +kernel)
theorem h15_19 : Good 17 9 P 8 15 t15_19 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(33,0xedcba9876543120),(16,0xedcba9876543201),(220,0xecdba9876543210),(232,0x8dcba9e76543210),(169,0xedcb9a876543210),(0xedc8b7625140,0xde87a9cb2103654)] 2 b15_19_0)
abbrev t15_20 : Nat := 0x50d030b007f0187407220746870087817801780178070805a003c007800
abbrev c15_20 := certify 9 P 8 15 t15_20 hosts16
def b15_20_0 := c15_20 15 0x7ef0f4a8c41fe03070390014801a200540e9880240376024110068067c08820221 0xdee2d8f667ff999aa1642e10fa2dc25b017ff0200e66c4b80032cb726c876bff1e503124713fbc64470000ff20fc041fd5ca2487ef317f08efcb40c357dbffc3372222169f06f05e04690caea3 (by decide +kernel)
theorem h15_20 : Good 17 9 P 8 15 t15_20 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(0xeda921,0xdecb9a876543120),(0xdb9732,0xebcda7896542310)] 2 b15_20_0)
abbrev t15_21 : Nat := 0x878030b007f4087007f20742074087857805780578074801f003c003c00
abbrev c15_21 := certify 9 P 8 15 t15_21 hosts16
def b15_21_0 := c15_21 11 0x780c1c0e500500e7a074c1b4e80054006810440882043f 0x4a85305ad69e192023e44762ac88e414414282391b5b05a88e00415e2223ff0000001140fed00cfffa005a80260507c9eea3 (by decide +kernel)
theorem h15_21 : Good 17 9 P 8 15 t15_21 := growS level16 (certifyS [(152,0xedcba8976543210),(231,0x7dcba98e6543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(84,0xedcba9876453210),(202,0xedabc9876543210),(0xdbe98732,0x9bcdae786542310)] 2 b15_21_0)
abbrev t15_22 : Nat := 0x8f078b007f008f207420742074687017801780178078005f0078007800
abbrev c15_22 := certify 9 P 8 15 t15_22 hosts16
def b15_22_0 := c15_22 11 0x7f70f432721b340e9833ac801a200d0120806bc0982019f 0x3ff6e5d45e637382ce25002a2f91ed1e12451b1831447069677e7892620621783fa2019fcf0105f3e8348357af9706204a7ee8ca3 (by decide +kernel)
theorem h15_22 : Good 17 9 P 8 15 t15_22 := growS level16 (certifyS [(169,0xedcb9a876543210),(152,0xedcba8976543210),(49,0xedcba9876541230),(16,0xedcba9876543201),(101,0xedcba9875643210),(84,0xedcba9876453210),(235,0xbdcea9876543210),(0xdca6958472,0xecdb6542a983710)] 2 b15_22_0)
abbrev t15_23 : Nat := 0x40e021d010b00874071206210740878078007802582708069005a103c00
abbrev c15_23 := certify 9 P 8 15 t15_23 hosts16
def b15_23_0 := c15_23 12 0xdaea34478dd3c3fe043a0c388024110301c7842b80904400a013f 0x59dfb7312aa0a2b7587f0ee1210fd7974861a24cc836f14e258878d05e943e0200239fdfec1981ae7eea88f0010460060040623ff50981311406c9f2a2a4 (by decide +kernel)
theorem h15_23 : Good 17 9 P 8 15 t15_23 := growS level16 (certifyS [(101,0xedcba9875643210),(0xcb8732,0xedbca9786542310),(0xeca820,0xcdeb89a76543012),(0xb3c2d1e0,0x123a987654bcde)] 1 b15_23_0)
abbrev t15_24 : Nat := 0x7e040d020b0187207210740878087847814781478171806a005c003870
abbrev c15_24 := certify 9 P 8 15 t15_24 hosts16
def b15_24_0 := c15_24 12 0x2004820442c360e0f400280885831621ab10f19074c058208c1 0x6117a8faa24986d4180115a4606820470022c1a64066d9daeb1445e40b21685c0eae488ffffbc2d17ca7543be01fc16a8367a4d2a5 (by decide +kernel)
theorem h15_24 : Good 17 9 P 8 15 t15_24 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(135,0xedcba9786543210),(0xdca921,0xecdb9a876543120),(0xb3c2d1e0,0x123a987654bcde)] 2 b15_24_0)
abbrev t15_25 : Nat := 0x1f040d020b0187207210740878087807810781478071806a005c007860
abbrev c15_25 := certify 9 P 8 15 t15_25 hosts16
def b15_25_0 := c15_25 24 0xf80190026381e5e0320029200404c321c350d1c00248336038104c0a852c8042c0cb100480b0411822085034090214107e1009 0x15d6b7fd00928ae2994d124389c3034473fea0169f14a30d5ddfce34847596d8078228cf0d886e0f0efe0e7ac83ab415e01fc16fffdfec0f7ef117f908a0ecefe0e400410805f00fe0b6006614cb2b52fbc4933f02f00fff987f3008a80260527094ea3 (by decide +kernel)
theorem h15_25 : Good 17 9 P 8 15 t15_25 := growS level16 (certifyS [(135,0xedcba9786543210),(101,0xedcba9875643210),(0xdca921,0xecdb9a876543120)] 1 b15_25_0)
abbrev t15_26 : Nat := 0x42d021d010b00874052206210740878078143802580708069001e007840
abbrev c15_26 := certify 9 P 8 15 t15_26 hosts16
def b15_26_0 := c15_26 14 0x36bb2e97e07ef05b830f43061e230820806dc400a1857012080c1410120a1f 0x1e7f6dd3ca371385be1fbabfc0c3f61f774220929df40b3023d26cc7dd1176f27c24f12fd6e1181ced82bde07ff842c00045324c100df002b9c20241bf9f100b40327ea8ea4 (by decide +kernel)
theorem h15_26 : Good 17 9 P 8 15 t15_26 := growS level16 (certifyS [(0xeda954,0xdecb9a876453210),(0xcb8732,0xedbca9786542310),(0xcab9e8d7435260,0x87a9cbed0234516)] 1 b15_26_0)
abbrev t15_27 : Nat := 0x42e021d010b00874051206210740878078043812582708069005a103c20
abbrev c15_27 := certify 9 P 8 15 t15_27 hosts16
def b15_27_0 := c15_27 21 0x1aadeb2dacefa6d75943fa077e13ad2bc787c4442200504808076c92a60341243988045019a0881005f81244058a180d 0x400000000000000010a1777800000000000224cfedba78fd3864bdc4934c10744134c62203b11f95f90820e1fbcc444dda11b9982286d0ddc0f7a7a0da43ffd8147e411e00a10b3352b839000023d6972470ff0add1d708a56508187780004639c5e61a238076f7de88e05074d2ea3 (by decide +kernel)
theorem h15_27 : Good 17 9 P 8 15 t15_27 := growS level16 (certifyS [(0xcb8732,0xedbca9786542310),(0xb3c2d1e0,0x123a987654bcde),(0xeda95410,0xdecb9a876453201)] 1 b15_27_0)
abbrev t15_28 : Nat := 0x40e020d010b00874071207210740878078007800780708069005a003c00
abbrev c15_28 := certify 9 P 8 15 t15_28 hosts16
def b15_28_0 := c15_28 7 0x7f80e3c3fa0c301a0c071c400a033f 0x67f6dd3cca817af5e0d1268d52209a8cca215023feff80b400c1f817945fb89204deae68a3 (by decide +kernel)
theorem h15_28 : Good 17 9 P 8 15 t15_28 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(0xdc9821,0xecdba8976543120),(0xeda910,0xdecb9a876543201),(0xcb8732,0xedbca9786542310),(0xb3c2d1e0,0x123a987654bcde)] 2 b15_28_0)
abbrev t15_29 : Nat := 0x9e048d028b0187207210740878786007810781470171006a005c003870
abbrev c15_29 := certify 9 P 8 15 t15_29 hosts16
def b15_29_0 := c15_29 19 0x7f01fe086a601100682044382e0681070390814043e0045d0c1a066e0012c0cb1104809ec030a0985 0x32a6a65d71268c3b5b9624dc31fd2e21ef202906ffc3ffcc045eb4fd54222b48e53e0f5a102ff0efb066d86ac001d4b9b40d4229032fda0f43b829c370fffefe011c5e17265024ff6fff50115fff1801c86d9f0ef08e05270caea3 (by decide +kernel)
theorem h15_29 : Good 17 9 P 8 15 t15_29 := growS level16 (certifyS [(101,0xedcba9875643210),(0xcb9832,0xedbca8976542310),(0xdca921,0xecdb9a876543120)] 2 b15_29_0)
abbrev t15_30 : Nat := 0x3890440d420b4107207210740878406e07810781470131802a801c803870
abbrev c15_30 := certify 9 P 8 15 t15_30 hosts16
def b15_30_0 := c15_30 18 0x36ba6d8fe070440c2106180f0201800f80215e7061c170210c08e5039620090310806fc008a017b 0x83cc85daad385318f0ecc4c94b8238802e96758b83d0000ed2e0fb41da00075096ca98c472d8720b904b800a83c4247c88fd6bf3ff62380082106d89daa093a684eac8456000001aad177e10f426dde0a8a4 (by decide +kernel)
theorem h15_30 : Good 17 9 P 8 15 t15_30 := growS level16 (certifyS [(101,0xedcba9875643210),(0xcb9832,0xedbca8976542310),(0xdca921,0xecdb9a876543120)] 2 b15_30_0)
abbrev t15_31 : Nat := 0x42a021e01190087405520611066087807804380348070802d0069001e00
abbrev c15_31 := certify 9 P 8 15 t15_31 hosts16
def b15_31_0 := c15_31 18 0x3fc07ee077f41ef90e4387214784a9824040482483b080880884804200bf00afc087e00120805 0x2e7f6dd3c5371486be27877f608208683c3c441287f5e6f826a59ff9a1d86888048049087f17fc09338bf7c35ff3ffc1aa0001180103f863b08667e7d0867bba69c83d18b5c6073fdda709045278070620492ce6aa3 (by decide +kernel)
theorem h15_31 : Good 17 9 P 8 15 t15_31 := growS level16 (certifyS [(0xc9d86453,0xe89bacd74365210),(0xcb874231,0xedbca9786521430)] 2 b15_31_0)
abbrev t15_32 : Nat := 0x434022a01190087404b20551066087807806181528234844b082d101e20
abbrev c15_32 := certify 9 P 8 15 t15_32 hosts16
def b15_32_0 := c15_32 11 0x4bac9603dffb5d698fe81cf38f067e2301038080c84c0a20649 0x400000000000000010a1777800000000000226cfedba78fd3864bdc48e548640f58e8dd8f08bcae47c03096d000c003d809e816ce85089e04990e39f3f09209cd046ea3 (by decide +kernel)
theorem h15_32 : Good 17 9 P 8 15 t15_32 := growS level16 (certifyS [(0xeda94321,0xdecb9a876534120),(0xdc985410,0xecdba8976453201),(0xcb874231,0xedbca9786521430),(0xb6a29180,0xedc62107b543a98)] 4 b15_32_0)
abbrev t15_33 : Nat := 0x3b0187060b0187107410742878287807834780478051842e0878407840
abbrev c15_33 := certify 9 P 8 15 t15_33 hosts16
def b15_33_0 := c15_33 16 0x705180d057c471c2f830b90015c1a641d300188804540de216f042081518d005820621 0x1575428ca11f13dd469047ea82fc331747208f893004653cdbbee24bf4000318491b38731967761b861d82f008e7c90056d83700672da1932e126270a486a06a46a876064eb308a3 (by decide +kernel)
theorem h15_33 : Good 17 9 P 8 15 t15_33 := growS level16 (certifyS [(219,0xebcda9876543210),(169,0xedcb9a876543210),(84,0xedcba9876453210),(16,0xedcba9876543201),(135,0xedcba9786543210),(0xd5b4e2a190,0x25c410876db3ea9)] 1 b15_33_0)
abbrev t15_34 : Nat := 0xb90187068b0187107410742878784007834702470251042e0838707840
abbrev c15_34 := certify 9 P 8 15 t15_34 hosts16
def b15_34_0 := c15_34 13 0x1b5de0c0e15c107c2c4e1ac7001881304084208410486848bc089200c9 0x33fb72ea19177cd0bf160eafadee2384585aaf88e1c507b077b56c5866930a13c0022019b36178ad0492e3a1c3c11ffee1a00447227b5062800680660e6944b2a3 (by decide +kernel)
theorem h15_34 : Good 17 9 P 8 15 t15_34 := growS level16 (certifyS [(219,0xebcda9876543210),(169,0xedcb9a876543210),(84,0xedcba9876453210),(112,0xedcba9806543217),(0xa7d5b4e290,0x25c4708a6db3e19),(0xdab9c8756140,0xea89dbc51703264)] 1 b15_34_0)
abbrev t15_35 : Nat := 0x2a384187060b4187107450442878287807834583458351842e0838703870
abbrev c15_35 := certify 9 P 8 15 t15_35 hosts16
def b15_35_0 := c15_35 11 0x134448b060b070580b140d820901100684044281e021f 0x5af2ba5820f79184bd88e5fc3856af1223c1fdc62ed5688eeef1240e43c44d43012eed8885a0ef3e00e7c1fd486a0f055fd2a3 (by decide +kernel)
theorem h15_35 : Good 17 9 P 8 15 t15_35 := growS level16 (certifyS [(219,0xebcda9876543210),(84,0xedcba9876453210),(135,0xedcba9786543210),(16,0xedcba9876543201),(0xe68574a3c2d1b0,0x61203954e87acdb)] 1 b15_35_0)
abbrev t15_36 : Nat := 0x2390187060b0187107450442878287807834582458251842e0838707840
abbrev c15_36 := certify 9 P 8 15 t15_36 hosts16
def b15_36_0 := c15_36 15 0x7840c4c8200491002820c62c264005890780b045186201104808041503c64021 0x44582cc0e24b315c1e07fc683670e5c6d9b3a208ff56727117314d38375ff8d07811fc79ea60eef51e2d3847d815903321cdc7c3b2f01e03310b6e18511e0001086bb3816ca5 (by decide +kernel)
theorem h15_36 : Good 17 9 P 8 15 t15_36 := growS level16 (certifyS [(219,0xebcda9876543210),(84,0xedcba9876453210),(135,0xedcba9786543210),(0xd5b4e2a0,0x25c409876db3e1a)] 1 b15_36_0)
abbrev t15_37 : Nat := 0x2b80187068b0187107450442878784007834503450351042e0838703870
abbrev c15_37 := certify 9 P 8 15 t15_37 hosts16
def b15_37_0 := c15_37 13 0x4502609830c5186480140f184106203e08110617800c6241e122f 0x1770ef5ee22cb50eeac449681685203fde003d0defe00011dcc1be18cae0e8d2449fec0ef7f87786ea2180564daa78660034b8660f51e526a3 (by decide +kernel)
theorem h15_37 : Good 17 9 P 8 15 t15_37 := growS level16 (certifyS [(219,0xebcda9876543210),(84,0xedcba9876453210),(16,0xedcba9876543201),(0xa7d5b4e2,0x25c4798a6db3e10)] 1 b15_37_0)
abbrev t15_38 : Nat := 0x81b01870e0b5184107410742878287807830783478051842e0870607060
abbrev c15_38 := certify 9 P 8 15 t15_38 hosts16
def b15_38_0 := c15_38 12 0x42c00161c264005b0d1e064d838600310417a003410822221 0x1135e716b0925de6864c45bb7b270dc25dd7a1a24cef0ee0d45921036c470bb7959311e63031b5224800192000efd691206e0f516526a3 (by decide +kernel)
theorem h15_38 : Good 17 9 P 8 15 t15_38 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(179,0xedc3a987654b210),(101,0xedcba9875643210),(0xd4e2a190,0x24cb108765d3ea9)] 1 b15_38_0)
abbrev t15_39 : Nat := 0x2a184187060b4187107450642878287807830783458351842e0838703870
abbrev c15_39 := certify 9 P 8 15 t15_39 hosts16
def b15_39_0 := c15_39 15 0x614208346138b09c506c0f02c1a30018b058d03c6200d0808820440442021f 0x169c8da8e092cf14b24d125b96e9607ac4691b9087c4ef7478459960534622851c829ff9d71c1e82ac800508e1e229a1809776c442d3ec0001a907c23c392f17d0620f055fd2a3 (by decide +kernel)
theorem h15_39 : Good 17 9 P 8 15 t15_39 := growS level16 (certifyS [(219,0xebcda9876543210),(101,0xedcba9875643210),(135,0xedcba9786543210),(16,0xedcba9876543201),(0xead6b5c3928170,0xa635e210db4c987)] 1 b15_39_0)
abbrev t15_40 : Nat := 0xa190187060b4186107450642878287807830783458251842e0838707060
abbrev c15_40 := certify 9 P 8 15 t15_40 hosts16
def b15_40_0 := c15_40 24 0x2154b850c538e4801400280214804a30674433898040c8202490c1783ec2f22c0e400501c4c483d0023002160b18260483a62229 0x8266ba8c08e5b96ff03d61e45863447b20077bc43c0c4802a15ac0e43d01e981ee0925c76d0d1068017806b928813b8b1f031887514c3b261f7cf422be20214f1968bd11c37d9eec3f674c74ce2285ef2f10f456ec8a87a0ab2c0142384f7085e1f91a09f8960f516526a3 (by decide +kernel)
theorem h15_40 : Good 17 9 P 8 15 t15_40 := growS level16 (certifyS [(135,0xedcba9786543210),(101,0xedcba9875643210),(0xd4e2a0,0x24cb098765d3e1a)] 1 b15_40_0)
abbrev t15_41 : Nat := 0xa980187068b4107107450642878706007830783450351042e0838703870
abbrev c15_41 := certify 9 P 8 15 t15_41 hosts16
def b15_41_0 := c15_41 16 0xdaee643850d568600454531c582c0b4a24051008826042082182f880f830bc0063120f 0x185eb88de305dc97e18b2dac70a1e826d711704932f0638723ff3ef1423ad7c55a87e00f197c423a493bed711459214424470b032b0e11e6280d26424e215ca19f8007286ea2180564daa78660fd1f254a3 (by decide +kernel)
theorem h15_41 : Good 17 9 P 8 15 t15_41 := growS level16 (certifyS [(101,0xedcba9875643210),(16,0xedcba9876543201),(0xa7d4e2,0x24cb798a65d3e10),(0xdab9c8746150,0xea89dbc41073265)] 1 b15_41_0)
abbrev t15_42 : Nat := 0x10b50187460a0187107410742878684807834702470211856e0838706848
abbrev c15_42 := certify 9 P 8 15 t15_42 hosts16
def b15_42_0 := c15_42 17 0xe183d09188096344e24210212c702c118200c960d1a874d81c600311008804148c2e105b80 0xbdb5654c41c3fd401aab13bde61141f75b24c473cc6ad5443029ae4d88217f9e79f1266199686a964d999c450f42225211ddeed706a112905714aec2d56d67803b9f8168ee093c2a30a40f891ea2a4 (by decide +kernel)
theorem h15_42 : Good 17 9 P 8 15 t15_42 := growS level16 (certifyS [(219,0xebcda9876543210),(169,0xedcb9a876543210),(84,0xedcba9876453210),(112,0xedcba9806543217),(0xa7d5b4c3e28190,0x2534701a6dbce89)] 1 b15_42_0)
abbrev t15_43 : Nat := 0x11b40187460b018710741074684868480783460b460b11b46e0838703870
abbrev c15_43 := certify 9 P 8 15 t15_43 hosts16
def b15_43_0 := c15_43 11 0x3864c704620051d208230483a6084d0408820be0063006d 0x6340f6f3624c35e4fa441c15de91e11ff07740f847a7d48062215d79bc09600064529c0ac0028006a45d432076092fc506a3 (by decide +kernel)
theorem h15_43 : Good 17 9 P 8 15 t15_43 := growS level16 (certifyS [(219,0xebcda9876543210),(227,0x3dcba987654e210),(16,0xedcba9876543201),(135,0xedcba9786543210),(197,0xed5ba9876c43210),(84,0xedcba9876453210),(169,0xedcb9a876543210),(0xd8b762e130,0x18c7a9db25406e3)] 2 b15_43_0)
abbrev t15_44 : Nat := 0xb38070b070b4087307470447044087807834483448370840f0838703870
abbrev c15_44 := certify 9 P 8 15 t15_44 hosts16
def b15_44_0 := c15_44 19 0x68ac784620050026803159986a0d30018c0304078205012208860bc20220c118907c0084145e510d 0x1dd76ad9511cffa805a839dfa076b77be0c1057a71081024d1dfcf0d636c21488fe9541de00011f787785f9c5100c43beabf4012fc6bc42f3fffec333d284f87380028067941f0a600d6386a0cf5c784a3 (by decide +kernel)
theorem h15_44 : Good 17 9 P 8 15 t15_44 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201),(220,0xecdba9876543210),(84,0xedcba9876453210),(0xa69584b372d1c0,0xe1036542a98b7dc)] 1 b15_44_0)
abbrev t15_45 : Nat := 0x12b003b070b0087107410745054087807836680278070840f0878407840
abbrev c15_45 := certify 9 P 8 15 t15_45 hosts16
def b15_45_0 := c15_45 34 0x380a6484170819850c060241938010ce80e080208811e11a00853c0622010408910541a0205054012c854c804201f3127182514400a160f022080984308218cf0257810c4245e0281 0x4682a62155785124384385a19e5de43dda25c2bc9d21e9611cab7f64370d480dc111c0581418fdffc05f5b6da58763b3f3803d001005351b59866129c8ca823de079ecc41136315a1ebb87ef4841b6adb1c911c1fff603847dffda01adab06000f4567358d824f3784761dfc88d95908f54ef98679838883566d3a48723fe7c035c00d403380500526bafc2da88885206eb4912a3 (by decide +kernel)
theorem h15_45 : Good 17 9 P 8 15 t15_45 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201)] 1 b15_45_0)
abbrev t15_46 : Nat := 0x12b003f070b0087107410745054087807836680278070802f0078407840
abbrev c15_46 := certify 9 P 8 15 t15_46 hosts16
def b15_46_0 := c15_46 24 0xa0c99864e080280214f019850d008301530082900140a02000b6000f98801409be18cf022081044245e02410140822040c3e0811 0xcb3fff439705f0d140937b63a68763b3f3803d97b05f868920006436ff1007a9fd9c2dfde65e6c22f3fff100f43d26d85447be221291c0c54c08ffb78920c23e9be429c0000033fe0009cd75f85b3029057c015a49c60bea2b1d86b000046050728aea3 (by decide +kernel)
theorem h15_46 : Good 17 9 P 8 15 t15_46 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201)] 1 b15_46_0)
abbrev t15_47 : Nat := 0xb48003f070b4087107450345034087844832780278070802f0038403840
abbrev c15_47 := certify 9 P 8 15 t15_47 hosts16
def b15_47_0 := c15_47 13 0x60d3022080416017640058057c483c199e0221012084044207e0411 0x86999f2b08e683c399c23e3319e031171b04fb83fe723d82422d08c89a1dee80280391ed110bf00fff0cc6f8f886a05f3006780260547c90ea3 (by decide +kernel)
theorem h15_47 : Good 17 9 P 8 15 t15_47 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201),(84,0xedcba9876453210),(0xdce7b69584a2,0x7cd6254eb983a10)] 1 b15_47_0)
abbrev t15_48 : Nat := 0x11b007b070b0087107410745064087827802780668070840f0878007800
abbrev c15_48 := certify 9 P 8 15 t15_48 hosts16
def b15_48_0 := c15_48 18 0x3c02721c38002c010480124021a04f80a0483a619ab10028333c401a046f0c8082104027e0411 0x436ed3b9509a2fa00a43aff783c47a303416bb6bd0839c3537a40fc0000006a4c52c0c42aacf50e24f410e110f7f700000047000000337f82f863ffb4017e1ee205e3723f0c76488886a0470ce8aa3 (by decide +kernel)
theorem h15_48 : Good 17 9 P 8 15 t15_48 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(0xdca6958472,0xecdb6542a983710)] 1 b15_48_0)
abbrev t15_49 : Nat := 0xb28001f070b4087107450545054087807834483278070802f0038603860
abbrev c15_49 := certify 9 P 8 15 t15_49 hosts16
def b15_49_0 := c15_49 25 0x14475d8a12995005390602811002a328c440224af0220a0014436641052010802142083120f05178317e08020221801084044207e0411 0x43803bab9b3dd4127746742f88a006084c13a40ce2ccc5e0edfdb150cd26296e2c476000001a9bb113b688e9ac6559445df87e3c1e8a12aa19449228dcb2e11fdcd1892c473aaaa78739ca3786742b3f70e4003c02f010009f4b3ba0cc004e757d886b80260547c90ea3 (by decide +kernel)
theorem h15_49 : Good 17 9 P 8 15 t15_49 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201)] 1 b15_49_0)
abbrev t15_50 : Nat := 0x3b0037060b0187107410740878087807836780678051842e0878407840
abbrev c15_50 := certify 9 P 8 15 t15_50 hosts16
def b15_50_0 := c15_50 14 0x2c910e00301c020b848c400a22010110a380c1c0e8011830b807cf001a02c1 0x1bfdb974f58dc141878b19851c3d11ca3ee9aea24db69dd3d1145919975c47297e88073fa33fbc0458618616e07a47a1ddd3d7386f2eac85091243a4d6fc712da056806a0e6944b2a3 (by decide +kernel)
theorem h15_50 : Good 17 9 P 8 15 t15_50 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(84,0xedcba9876453210),(0xedcba89732,0xdebc87a96542310)] 1 b15_50_0)
abbrev t15_51 : Nat := 0x3d001f060b0187107410740878087807834782678071806e0038607840
abbrev c15_51 := certify 9 P 8 15 t15_51 hosts16
def b15_51_0 := c15_51 12 0x10048381c1d0280058b05a00240c3e60d3103f76009041022083f 0x860dbc5b8494000e8bf12830f561037ff04700107cb71fd86baaac1c6c238e61979b08f1ebe18ed1248f23b20efffd005a052709eea3 (by decide +kernel)
theorem h15_51 : Good 17 9 P 8 15 t15_51 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(0xcba89732,0xedbc87a96542310),(0x64b3c2e1d0,0x1023a987456bced)] 1 b15_51_0)
abbrev t15_52 : Nat := 0x7d000f060b0187107410740878087847824782478271806e0038707800
abbrev c15_52 := certify 9 P 8 15 t15_52 hosts16
def b15_52_0 := c15_52 10 0x1c0e80058b05a00240442201110f181904047e0249 0x45f8e4187ab081bff82380083f3d9fe867a30cbcc823ffa8621992b6bc5208f1992da6e125802a0e655092a3 (by decide +kernel)
theorem h15_52 : Good 17 9 P 8 15 t15_52 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(101,0xedcba9875643210),(84,0xedcba9876453210),(0xcba89732,0xedbc87a96542310),(0xb3c2e1d0,0x1023a987654bced)] 2 b15_52_0)
abbrev t15_53 : Nat := 0x7b0077060b0187107410740878087867806780678051842e0878007800
abbrev c15_53 := certify 9 P 8 15 t15_53 hosts16
def b15_53_0 := c15_53 14 0x3d006800511008582d1c0608114008807cc400a0641036782304097e1811 0x43cb46f8412c8a19bc9c47fff659a622e4cf2d0d6ff03500ec3fec02f98337ff809240817697127f63c8bc84730fd100de000000cd51e030cd60fd85a04694cb2a3 (by decide +kernel)
theorem h15_53 : Good 17 9 P 8 15 t15_53 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(84,0xedcba9876453210),(0xedcba89732,0xdebc87a96542310)] 2 b15_53_0)
abbrev t15_54 : Nat := 0xb48003b070b4087107450345034087844832780278070840f0838403840
abbrev c15_54 := certify 9 P 8 15 t15_54 hosts16
def b15_54_0 := c15_54 25 0x1b58f447789900172c06030146918e4ac08830e174002807ce81a72011012088014020a02df0b0784044145f102f82008088600420c11 0x18be588dc3b3d34f098bd4b1716e11f11ccc20e24ee7d286611688e0010ecae9401010ffd87b4808a6e8f9f082380000031bfa7ec7c11c71139c9847003009eeffe00cc8f0ef1304740000033f271007011c6fbb310ef5db085b3de5090e6a14b2a1cffa804e020013d187f819a4fb2806e04693cb0a3 (by decide +kernel)
theorem h15_54 : Good 17 9 P 8 15 t15_54 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201),(84,0xedcba9876453210)] 1 b15_54_0)
abbrev t15_55 : Nat := 0xb5000f060b0187107410740878484807834702470231806e0038707840
abbrev c15_55 := certify 9 P 8 15 t15_55 hosts16
def b15_55_0 := c15_55 18 0x882b82b8100c702e80320421230b80885858603011008883cc440220050408810fc0a1a023f 0x35c67665823ee4d240d60e0a5e6447029e52b511c6972290ef9586e5608ba8b5bb61fdb55d8b108f0a0f9e077ec0fc40e460582188f055f26214cedfdba8849fdfd61362290057fff3806a0e6551f2a3 (by decide +kernel)
theorem h15_55 : Good 17 9 P 8 15 t15_55 := growS level16 (certifyS [(169,0xedcb9a876543210),(84,0xedcba9876453210),(0xc8d7a594e261b0,0x278054cd1a93e6b)] 1 b15_55_0)
abbrev t15_56 : Nat := 0x2290017060b0187107450540878087807834582278051842e0838607840
abbrev c15_56 := certify 9 P 8 15 t15_56 hosts16
def b15_56_0 := c15_56 32 0xa0a180c0483264021d081b840d4246110104808858dc1869a23100484204440218a74002b584c102316134705a0044800a901140048187e241e02410130c020443a60139 0x81f80290dff0001e867e8806fde1e09e045ffe009c384385a80036000b86ffa000f78ff5f00ee4e36ebe08b5336721bffff600d5bc6c3303f3f90fe9011da7a98a8208e20b3dd116221add07bf9004750efd835d00442be1ae8e1aa3fffc7b08e081dc1e1f9e33a40d719b5cf0ed7c404ba67a0a5e03f82288a6db3b9c3d0e405401ec8567c2b8a5 (by decide +kernel)
theorem h15_56 : Good 17 9 P 8 15 t15_56 := growS level16 (certifyS [(135,0xedcba9786543210)] 1 b15_56_0)
abbrev t15_57 : Nat := 0x22b0037060b0187107450540878087807836580278051842e0878407840
abbrev c15_57 := certify 9 P 8 15 t15_57 hosts16
def b15_57_0 := c15_57 22 0x8dbfc11301c08ee1a3142c718811100a60ad21020221048a80c360142201100527c058bc305e200d042081904113e0031 0x177b7f180432a3f63e989213079b90239600769f39930ee381ea2708aaeab92077fffe803589662c70fc23aa628d12e043adce20e23ac83c116008da55d9a0f42a9d396f12cfffb00cc004ff02600cc8f01200effff500370050052052708aea3 (by decide +kernel)
theorem h15_57 : Good 17 9 P 8 15 t15_57 := growS level16 (certifyS [(135,0xedcba9786543210),(16,0xedcba9876543201),(0xa9e5c4d38170,0x534b9a106ecd287)] 1 b15_57_0)
abbrev t15_58 : Nat := 0x81b001f0e0b5184107410740878087807830783678071802e0070607060
abbrev c15_58 := certify 9 P 8 15 t15_58 hosts16
def b15_58_0 := c15_58 16 0x90c257026064002380b0e059200441c600f320ef8483c105e008d01108090410222011 0x69f6da43212222d72e2d0c7c0fc08afb4ab1cc23b3f102941cfaaae2287bf795782587000000f70006001cc9275737449e85f981abdddabc1dc7f78031bf2a016d126920d7fff005a0527096ea3 (by decide +kernel)
theorem h15_58 : Good 17 9 P 8 15 t15_58 := growS level16 (certifyS [(135,0xedcba9786543210),(101,0xedcba9875643210),(16,0xedcba9876543201),(169,0xedcb9a876543210),(0xdbc4e38170,0x3b4da91065ce287)] 1 b15_58_0)
abbrev t15_59 : Nat := 0x2250017060b0387107458500878087807834582278011846c0838607840
abbrev c15_59 := certify 9 P 8 15 t15_59 hosts16
def b15_59_0 := c15_59 31 0x1c07c1067201d08188c044022a12308808858d41c79a038c15c40bc401a104140028585c8012901140048386c9012022103209078e8386182f052082324821a0031 0x11853c21711c33250e1c93bae62c04910e7e10df6805180ec1fcba0374001b1f5ee1699d7d3e04186da13b022bffcdf2c218fff7000f4004f004c3c2f9b10470f6b47e6228481de40f524b310704700c39f30fde49b0ae00010d3d6d019b0d1c431979d965c22c9260101da788980e025cd3d6c31407f4433974674c3b1f2768620547092ea3 (by decide +kernel)
theorem h15_59 : Good 17 9 P 8 15 t15_59 := growS level16 (certifyS [(135,0xedcba9786543210),(0xed5491,0xdecba1876453290)] 1 b15_59_0)
abbrev t15_60 : Nat := 0xa19000f060b4186107450640878087807830783458271802e0038707060
abbrev c15_60 := certify 9 P 8 15 t15_60 hosts16
def b15_60_0 := c15_60 27 0xa050022a8630820840444c02182f0408c20053c0648012004c185c800b160b400480887830641b38010c80044366008520e9c01040092023f 0x179fb380083a8308dc84540133ab5d58e11ff08033808bffe2c035dc01f803b0941affc22dc2b83039605ac21a807f0000f7bf38506b00008561035c104700107ee34940cddaedda588a88cf2835d3b8f203b076109c4bab101c83cb604188e31b4e287600787b3e934825f870a706e0e6551f2a3 (by decide +kernel)
theorem h15_60 : Good 17 9 P 8 15 t15_60 := growS level16 (certifyS [(135,0xedcba9786543210),(101,0xedcba9875643210)] 1 b15_60_0)
abbrev t15_61 : Nat := 0x2390017060b0187107450440878087807834582658051842e0838607840
abbrev c15_61 := certify 9 P 8 15 t15_61 hosts16
def b15_61_0 := c15_61 29 0x100c530b1b820e010228c310e188044400b940b110080884401210410840a0105000a06812400c584d1c1640094008900150012061f0480860bc01120261 0xad21a0c0c49de2bde21ec01401586ccf8d0f65ee614d00075a45a14d2fbcff8117f620130ec06f7f987a6d9c66ae23b4dbf60d5d9cd85ad2244a8772cd5074107ffa600cc3b8dccd88b99d9de07750efd8353813cff0c2be1ae8e1aac20738288e78ce9035864c388c22a96721b7825fe034019c7f08f86e0f294470a3 (by decide +kernel)
theorem h15_61 : Good 17 9 P 8 15 t15_61 := growS level16 (certifyS [(135,0xedcba9786543210)] 1 b15_61_0)
abbrev t15_62 : Nat := 0x2a1003d060b0187107450540878485807836502278231802e0018707840
abbrev c15_62 := certify 9 P 8 15 t15_62 hosts16
def b15_62_0 := c15_62 26 0x24267c60303808901410228e07ca05a0044801204214a07c0804152e0a4130a1a010403c601730082d034c4022043f8002808fc01120249 0xe34b039711600c10c18c38824497f0d628611c8e8c93708aafd0105886dc1c84351f0c598723811608769abb6f0e7c1b87fe88bdfba0603d400212bdf46b31114000cecdfc501d88ffe786fc001d0e67f7f80921e10010e6372670e424801ffffbc035400a801e0e655092a3 (by decide +kernel)
theorem h15_62 : Good 17 9 P 8 15 t15_62 := growS level16 (certifyS [(0xcba89732,0xedbc87a96542310)] 1 b15_62_0)
abbrev t15_63 : Nat := 0x1803000f46084184107410740878087807830783078331802e0060706070
abbrev c15_63 := certify 9 P 8 15 t15_63 hosts16
def b15_63_0 := c15_63 7 0x1864f038600c512008087c049a2011 0x85e8810788e17971b8761d7d959e8975f3000c40e04a00eee775306a052f7906a3 (by decide +kernel)
theorem h15_63 : Good 17 9 P 8 15 t15_63 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(84,0xedcba9876453210),(0xedb3c2,0xde23a987654bc10),(0xdbe38170,0x3bcda910654e287),(0xcba89732,0xedbc87a96542310)] 2 b15_63_0)
abbrev t15_64 : Nat := 0x2690017060b0187107450140878087845824582278051842e0838607800
abbrev c15_64 := certify 9 P 8 15 t15_64 hosts16
def b15_64_0 := c15_64 14 0x401220054002c584e083e061f012080e044022081114c3900142102086f 0x28ad2eb03d1e36e070826995a2dc4587188d3843f1ca955222e34caae1df8dbe3a1dae1ece421166fe0400efbb93941cbeec118d09df1408e2d5f69a61261282d5eaa4 (by decide +kernel)
theorem h15_64 : Good 17 9 P 8 15 t15_64 := growS level16 (certifyS [(101,0xedcba9875643210),(135,0xedcba9786543210),(0x8675e4a3c2b1d0,0x4021396587eacbd)] 1 b15_64_0)
abbrev t15_65 : Nat := 0xe19001d060b4186506450640878087807830783618271802e0018707060
abbrev c15_65 := certify 9 P 8 15 t15_65 hosts16
def b15_65_0 := c15_65 24 0xe041d084d700e26010110860bc401206410408a00143c2e40052004a00452c170801030fc0014c3466193103b806140092023f 0x5270ff107a1902be050970c3ce4682381c8d30d4002bc667a17bfff2201db9219a06e16017d5c4565c76261ec713703158e7088111f3fc30ae35c9818807f805e38ced035ca830403b694b493c22976af580f42f37c9fc249b3563c608ff724304423f870a706e0e6551f2a3 (by decide +kernel)
theorem h15_65 : Good 17 9 P 8 15 t15_65 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(101,0xedcba9875643210)] 1 b15_65_0)
abbrev t15_66 : Nat := 0x2a10017060b0187107450540878485807834502278011842e0838607840
abbrev c15_66 := certify 9 P 8 15 t15_66 hosts16
def b15_66_0 := c15_66 17 0x1852db64d41a860c40220901d0318410421022009021089024152f008120e1a0104020a0831 0x143efa106c9fe0aceb123469e9bf1245fb3e0370ff8ef0dccffdfbe2080203fadbfcb076905ba474455fc6c0b0430d874780830f0eed16125a228be908bbc08e403d1e2e2168e7784ea19f96160960547092ea3 (by decide +kernel)
theorem h15_66 : Good 17 9 P 8 15 t15_66 := growS level16 (certifyS [(0xa987e510,0x5dcb9a786e43201),(0xc4d38170,0xe34ba91065cd287)] 1 b15_66_0)
abbrev t15_67 : Nat := 0x2450037060b0387107458300878087845822780278011846c0838407800
abbrev c15_67 := certify 9 P 8 15 t15_67 hosts16
def b15_67_0 := c15_67 28 0xf801e848d304f182b0820c2005000a16174f018385d0023160b4004d070c83c601eb100481b6c80124005018082906000a0031041f8404402120221 0x39c5e29031256ccec7e88bb7800800863ffdec03dfff7cd8822f1000000f43dad1f988a0431cc352bea161ae7038f01dac98f6fe08e0020fe8de78f088f1d0fc10e4c764161c8009cc1af54b04980000063c0000003d8003c033efe56ad822d1a93481d87a9da19d4594619a0098009ff6804e046eb128a3 (by decide +kernel)
theorem h15_67 : Good 17 9 P 8 15 t15_67 := growS level16 (certifyS [(135,0xedcba9786543210),(84,0xedcba9876453210)] 1 b15_67_0)
abbrev t15_68 : Nat := 0x2b00097060b0187107450440878684807834503650011842e0838603860
abbrev c15_68 := certify 9 P 8 15 t15_68 hosts16
def b15_68_0 := c15_68 25 0x21635441a860cc18624011c11a0104400a161b072580214800a09010c17c010408be10414006808840843101f04088217c20220031 0xcf6404e1dcbdcc290d400c01ecafbc848114ff5b74b10c1500280047534aeae883c082fa304501dfffbe11f8fcfd287b7e3fc83566ca6fbe22a96721b78259f744c81def79085ffe8047fe3bd4350009853d17d82da1542c1aff6077731205bfe8046782e85605271c8ea3 (by decide +kernel)
theorem h15_68 : Good 17 9 P 8 15 t15_68 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_68_0)
abbrev t15_69 : Nat := 0x2490037060b0187107450340878087845822780278051842e0838407800
abbrev c15_69 := certify 9 P 8 15 t15_69 hosts16
def b15_69_0 := c15_69 27 0x2004680a701017091a60af281680054f01c503d001202413073c870e004220090497c086c8012101104088017c0212400580028430411820231 0xb38b4292000eb211cb18c49a3f3b1fa22ffb90590f5d311a7dc472503113422d35409c621f847168d117b898fb0ef27de1d9c47ba2e01695809941dd42dfe0d47ff2c61e24e361fb7011405a25a1cb1d33d30f4001765168524001d34000003bfbda57a622805ae5a1d80000006ed0ef6f076070548f2a3 (by decide +kernel)
theorem h15_69 : Good 17 9 P 8 15 t15_69 := growS level16 (certifyS [(84,0xedcba9876453210),(135,0xedcba9786543210)] 1 b15_69_0)
abbrev t15_70 : Nat := 0x2590037060b0187107450240878087845822780658051842e0838407800
abbrev c15_70 := certify 9 P 8 15 t15_70 hosts16
def b15_70_0 := c15_70 27 0x3850c04428005630dc20053c078e030b0bc584d002306178b0580a041022201104338838c03c6015708208017c0482200520028424402120031 0x79800a8208ae000b7e22382e1aa7b1177970986b70ae0c0e5806b006b997a4e8777c8025b6f80e1af0a7470d561041c1047ee263f03b96ab3b3e2281ae4fa988e11cabb3423ed67ed8393fec02b7c1c02e88257a260876ecfc250000ef810dd0d117e9e99f788a03a3de0823f5c23d81d801004e05270a8ea3 (by decide +kernel)
theorem h15_70 : Good 17 9 P 8 15 t15_70 := growS level16 (certifyS [(135,0xedcba9786543210)] 1 b15_70_0)
abbrev t15_71 : Nat := 0x2c40037060b0387107458300878483845032780278011846c0838403840
abbrev c15_71 := certify 9 P 8 15 t15_71 hosts16
def b15_71_0 := c15_71 20 0x77e9e848e28569e032680a001483c740e31008c838c20822005036b80414243e0441820f800c408420221 0xc4f25c8008a012dc0c5931e31ab08f3d200b02238028070d7748e77c10d7c11e3c824ff00219894460dc312c1700470000403333f0bcfc11ffe1803008a4003c035ee7cb3fa22d48b15c1d9c4df50d44d35d0ceb2d030cff8004a046eb128a3 (by decide +kernel)
theorem h15_71 : Good 17 9 P 8 15 t15_71 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(0x98c6e3,0x3d6ba897c54e210)] 1 b15_71_0)
abbrev t15_72 : Nat := 0x2d00037060b0187107450240878482845032780650011842e0838403840
abbrev c15_72 := certify 9 P 8 15 t15_72 hosts16
def b15_72_0 := c15_72 27 0x26c0dc726e1231c11c506c1c9601d3008288014800a182f022fc01040882800d090f84204208208818400800c40443003f003f8204420220421 0x2563ff79c2385c161e408e53b3b31a2387f2899484901dfff5511de595b4d224904e21b441ff5b5bf222fff00202117c10b13088a907780076007fdb04d0d4040002f99e1441a98044293ede12f57310b546784ac06213b73a0419bc39c29ed20ec009ec110120469ceb0a3 (by decide +kernel)
theorem h15_72 : Good 17 9 P 8 15 t15_72 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_72_0)
abbrev t15_73 : Nat := 0x12110017440a0187107440640878087807830783658011852e0838606868
abbrev c15_73 := certify 9 P 8 15 t15_73 hosts16
def b15_73_0 := c15_73 26 0x210298230440ec08c208202211004888049c260e1b0808940061003160b40049381d000a061f8002809064326801160e1800c410be4009 0x95fec001d95872c5b8495dc74540fd25dc606b2db33758455fc4c040433e4dbdf022841769bf88ef1c085004e7904b86b8007c0355841b97b11c0041f00eeff10fc00010fe4b6619801f2509628769a8e99584500107e4830da0ec6752a03752a6b8f1c4b800042124f9508a3 (by decide +kernel)
theorem h15_73 : Good 17 9 P 8 15 t15_73 := growS level16 (certifyS [(135,0xedcba9786543210),(101,0xedcba9875643210)] 1 b15_73_0)
abbrev t15_74 : Nat := 0x1e100017400b4187406440640878087807830783618011842e0838603860
abbrev c15_74 := certify 9 P 8 15 t15_74 hosts16
def b15_74_0 := c15_74 8 0x107188014030a0a0f010f80884801a1011 0x455844844249b2b4534425ca4bdc80c49cfee42bfc65a1073c8588c35000042052f5d08a3 (by decide +kernel)
theorem h15_74 : Good 17 9 P 8 15 t15_74 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(0xdc43e2,0x2cdba9876534e10),(0xc4d38170,0xe34ba91065cd287)] 1 b15_74_0)
abbrev t15_75 : Nat := 0xe180037061b4187506450640878087807832780718051842e0838403840
abbrev c15_75 := certify 9 P 8 15 t15_75 hosts16
def b15_75_0 := c15_75 15 0x48fa7400602010550b1e380e0c16061b4002c074c0442021f10068090411020031 0x34fbed43b9208a756b1745a357876ebeedb6e12575eb57b824b0e9257a08effd002d62a0d000ff4e4a17e44709af0e5384bccee42b6686d80732fcc00c7b45cc837048005205270a8ea3 (by decide +kernel)
theorem h15_75 : Good 17 9 P 8 15 t15_75 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(0xcba897e342,0x3dbc87a9652e410)] 1 b15_75_0)
abbrev t15_76 : Nat := 0x12110037440a0187107440640878087807832780658011852e0838406848
abbrev c15_76 := certify 9 P 8 15 t15_76 hosts16
def b15_76_0 := c15_76 16 0x4d019384c9c1680118b05818840503219300848041420230005002f8204411024009 0xa6eab82ee25d103e30d772c3006ab0635e562380583edb110021fa6a366c41164237bb0ec48ce35bc12d2695e987b987a13fef00960006fc4e976988b496a5e87605290b8ea3 (by decide +kernel)
theorem h15_76 : Good 17 9 P 8 15 t15_76 := growS level16 (certifyS [(135,0xedcba9786543210),(0xecb543d291a0,0xc2e501876b34d9a)] 1 b15_76_0)
abbrev t15_77 : Nat := 0x12900037440b0187107440640878486807832780650011842e0838403840
abbrev c15_77 := certify 9 P 8 15 t15_77 hosts16
def b15_77_0 := c15_77 27 0x3e00dc307960398119384d000a0e4b032b8041403c620050c17c01040902028181008487c208208812006800c40443003f003f8204420220421 0x469ef1e1624ddf2fbcf114945d94d10f15e896d047dd245e0843d32dd0e222ffeff970f59af9f4788a3ff938a6238ccc4d95849f811646311d20ef100efe787f06bfda802d915e12cd00a20d5ff0014f57310b646784a806213b73a0419bc39c29ed20ec009ec110120469ceb0a3 (by decide +kernel)
theorem h15_77 : Good 17 9 P 8 15 t15_77 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_77_0)
abbrev t15_78 : Nat := 0x32c04037440b0187107440370878483845032780278011842e083a403a40
abbrev c15_78 := certify 9 P 8 15 t15_78 hosts16
def b15_78_0 := c15_78 21 0x100bb10029a40f10028805a0008041602022011907190016205f02010367c107c2022121f0820800c4017e0421 0x20f8abe41fa55ed09fc496e802800826c6f05d6239739e4e4c25c2bc4c20f679084aaf65056188b4e4c238d09a226449e71f37fa228378185ecbfd4003d86cc616a009e58c74314dd4016808004f2465106750308560470afc8a3 (by decide +kernel)
theorem h15_78 : Good 17 9 P 8 15 t15_78 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(217,0xe9cbad876543210)] 1 b15_78_0)
abbrev t15_79 : Nat := 0x12d00037440b0187107440270878482845032780650011842e083a403a40
abbrev c15_79 := certify 9 P 8 15 t15_79 hosts16
def b15_79_0 := c15_79 30 0x328464e1334319860e020221635481814042202088140209008484a6025720698074c40220905140290014295f0041890780a0408821041001880886007e1011 0x115330f5409395640b90453cc0d8d8821c004003dfde012fb3c881108e0b3a057a5c9f21bd421c261dc6277cbf849090fb6f911c6f27f180476a09416ea57db06effd005600037ec544dc1ffafe8ff8114253d6c4c47e59fd81e2282fcf00d68fb0be0ed03208e0099aa1c8f5c82c39609109eb9ca20cde1ce1480203e0469ceb4a3 (by decide +kernel)
theorem h15_79 : Good 17 9 P 8 15 t15_79 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_79_0)
abbrev t15_80 : Nat := 0x1e100037402b4187406440640878087807833780618011842e0838403840
abbrev c15_80 := certify 9 P 8 15 t15_80 hosts16
def b15_80_0 := c15_80 11 0x79e4c0c3701e30082820bc043e010d04088220400620221 0xdbfedc86c664ec33dc5f18e49fc88e0860f50e23c9c48488849106faf0724e95c107607f68067bdd402d0480052e1631866046eb1c8a3 (by decide +kernel)
theorem h15_80 : Good 17 9 P 8 15 t15_80 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(0xdc43e2,0x2cdba9876534e10),(0xedb5c2a190,0xde2510876b43ca9)] 1 b15_80_0)
abbrev t15_81 : Nat := 0x12a0119070b0087107410747044087807834681268270840f0858503860
abbrev c15_81 := certify 9 P 8 15 t15_81 hosts16
def b15_81_0 := c15_81 31 0x7040c8042030120c9b034c1282802111008f08d0802081141108782c345620050c1782904495600490282a10840ca3021f400290035432605114020c870c026a063f 0x878dbfa0f42ff7ae1cff00e15d59bdfa04190f2273822d403fb9211781ac02f0682ea6c11f470502f941f2dd0ff0006f6020f25394507f4cb0000e65967ee87b7dfc8066e350020e6abd5eee08aa826057ecfad435d3bbc140fc2a6c111c47be2a29c3b0000420000fa6c4d4d5117ff882087a9d07e5077f401d9bf1cb0729dba1ee98960e7f4512a3 (by decide +kernel)
theorem h15_81 : Good 17 9 P 8 15 t15_81 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xed5410,0xdecba9876453201)] 1 b15_81_0)
abbrev t15_82 : Nat := 0x22a14918070b208710745054306448580783450a268330a40f0818705850
abbrev c15_82 := certify 9 P 8 15 t15_82 hosts16
def b15_82_0 := c15_82 16 0x444b8043785a7a5c8f008a28681e485600492a028120443a6101104178088401128021 0x7ca8fe30ee8f8c15f08a1c000003df6147e5011c9b2766c447b0bb3e4a2280503e5fe20e0423dffe2019b629e6cd115409770f212f9d1a606becb9e81bbefdd85ec00200660e7b4530a3 (by decide +kernel)
theorem h15_82 : Good 17 9 P 8 15 t15_82 := growS level16 (certifyS [(0xeb5291,0xbdcea1876243590),(0x87b5c4d3e2a0,0x234509786bcde1a)] 1 b15_82_0)
abbrev t15_83 : Nat := 0x3f00408b408b4087407440744078387007830783078331040e0838703870
abbrev c15_83 := certify 9 P 8 15 t15_83 hosts16
def b15_83_0 := c15_83 10 0x8823c2360028878c801a08118200c08bc285e0031 0x337a7722a12514be393e24b09b7ee00490fbc4c1cc4b8000306232b842d3fabd033d8fd0a072a81085607055cf2a3 (by decide +kernel)
theorem h15_83 : Good 17 9 P 8 15 t15_83 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(220,0xecdba9876543210),(169,0xedcb9a876543210),(113,0xedcba9816543270),(16,0xedcba9876543201),(0xdac9b876325140,0xea98dcb67102354)] 2 b15_83_0)
abbrev t15_84 : Nat := 0x3190978070b2087107450647084097826832683648270840f0818705860
abbrev c15_84 := certify 9 P 8 15 t15_84 hosts16
def b15_84_0 := c15_84 16 0xc10b9001415521a0708208919c010b219300189870d0442102f0408820bc00920621 0x18000422cb0b5ff8975a337403ddda605365678b8c45400012eaca2eeb08e1704138a33b2ac88e3d13aedc127fc53d24047d8b9681ae8d30296000efb28fa06e0f5b0526a3 (by decide +kernel)
theorem h15_84 : Good 17 9 P 8 15 t15_84 := growS level16 (certifyS [(215,0xe7cba98d6543210),(131,0xedcba9376548210),(101,0xedcba9875643210),(0xb4e2a0,0x2dc4098765b3e1a)] 1 b15_84_0)
abbrev t15_85 : Nat := 0xf180978070b6087506450647084097826832683608770840f1818701870
abbrev c15_85 := certify 9 P 8 15 t15_85 hosts16
def b15_85_0 := c15_85 10 0x3c7a639c3412080115141640050408820bc043e0431 0x1dfdb97503dcd1c27b8b6763adc422c317fe8008fda13c9ca23ff742b90f6036b2a1612f469814e897cf06e9d908b076052f1da6a3 (by decide +kernel)
theorem h15_85 : Good 17 9 P 8 15 t15_85 := growS level16 (certifyS [(169,0xedcb9a876543210),(215,0xe7cba98d6543210),(16,0xedcba9876543201),(131,0xedcba9376548210),(226,0x2dcba9876543e10),(101,0xedcba9875643210),(180,0xedc4a98765b3210),(0xdbe674528130,0x6bcda914e270583)] 1 b15_85_0)
abbrev t15_86 : Nat := 0x2290119070b0087107450543064087807834582268270840f0818707840
abbrev c15_86 := certify 9 P 8 15 t15_86 hosts16
def b15_86_0 := c15_86 30 0x2223c103201080c0581a6424508a09901424839a034f01950044402802104208919c0a0a1c2b1004a100420920e2b220481046043e80052006a010643860249 0x26d73f2511243c6dfd07a17fbd70e6adddfde2087916fe0f5ffffe4e88ae410c9b0861c4b857445d7be2a83b0fffa40dc1341fc63fffc3b6a000a5043cd0118ca22fffe600011480004ac42c7421f8000119b699831b115983364d017073f984757445cff0c2bfa69d1c3b0000420000fcafcf5e0117e803a9f5b90b48960e694512a3 (by decide +kernel)
theorem h15_86 : Good 17 9 P 8 15 t15_86 := growS level16 (certifyS [(0xed9854,0xdecba8976453210)] 1 b15_86_0)
abbrev t15_87 : Nat := 0x1270095060b0187107410744858286807834680270211846e0858507840
abbrev c15_87 := certify 9 P 8 15 t15_87 hosts16
def b15_87_0 := c15_87 24 0x84a82acc28621c3100882404434700819004e848d00820841cd0180884440300054417822043c2f41c301c08187d000a0031 0x41d8027d638b7a611f00170ae8003a0ff1d01bff40e1593c12b904108752a1ad587b61980240293675081aa5777a571144a128d0ed7c3d82f5002c4072fff1dfc023a0a011877300ed08f780be50c23a006015a7aea199425f40c80317dc005210654eb2a3 (by decide +kernel)
theorem h15_87 : Good 17 9 P 8 15 t15_87 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xc4d380,0xe34ba90765cd218)] 1 b15_87_0)
abbrev t15_88 : Nat := 0x1350195060b0187107410746848286807834682660a11946e0818707840
abbrev c15_88 := certify 9 P 8 15 t15_88 hosts16
def b15_88_0 := c15_88 35 0x2207405601091018af519d2c3064021c030e602d701718271002c483e704619010110810841062800510068b06401180846930045620f04458920ecf0c208187ccb8e264ec8216982164019200b9 0x8335239d114008805b9dc7831823c8c0a341da5007500c5e542080180293e25daec22d1dc7060f68fc3d06a000047ffd0fc00875816a06045001423058642c8835b2d4e87700004692553d0e400010d4448031d2bd0f8622cb9d02911c0434e13dd87704fd3803d5fd64143b61d67f61efc000080116e3b064e44786000001e8ebd026808f1bf2437e1245e78a437ffef806210654eb2a3 (by decide +kernel)
theorem h15_88 : Good 17 9 P 8 15 t15_88 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xc5e370,0x3d5ba9806c4e217)] 1 b15_88_0)
abbrev t15_89 : Nat := 0x3290404f4c2811871047404f0878486827801187410733802e302e302e30
abbrev c15_89 := certify 9 P 8 15 t15_89 hosts16
def b15_89_0 := c15_89 12 0x905d812066186b1631871822b60a36208d820f900840a02004d 0x5135f23f08a3f9b61b412778001007afd2b496d096a2631ca1fc803f2918490f9e379911ff77ffa1c8db74431e654006217ac006604879ccea3 (by decide +kernel)
theorem h15_89 : Good 17 9 P 8 15 t15_89 := growS level16 (certifyS [(217,0xe9cbad876543210),(181,0xedc5a9876b43210),(33,0xedcba9876543120),(16,0xedcba9876543201),(0xc8e6a4,0x6d8b49c7e5a3210),(0xdbe8c69573,0x8b6da5e3c947210)] 2 b15_89_0)
abbrev t15_90 : Nat := 0x1270097060b0187107410744858286807834680270011846e0878407840
abbrev c15_90 := certify 9 P 8 15 t15_90 hosts16
def b15_90_0 := c15_90 24 0xdaeccf7820d020ba10330a18858f424680415071a708d040222010f0d880344022105f5021698187c0502022120068210404de0031 0x6632926d231e4a2e862c1a6a58988b9b6fbe4823871dfe20f45fffd8372ef24b208200900a4ad60206aa70775d445000100bff80027c1443cab8938ba3c2e6238eaa6660f472e49abc47be2212c77e5c7dc49400abc6c5c3166e30d87300008443b4b837005805206e54a92a3 (by decide +kernel)
theorem h15_90 : Good 17 9 P 8 15 t15_90 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xed8754,0xdecba9786453210)] 1 b15_90_0)
abbrev t15_91 : Nat := 0x1650097060b0187107410744818286846824682270011846e0838607800
abbrev c15_91 := certify 9 P 8 15 t15_91 hosts16
def b15_91_0 := c15_91 28 0x40029954e0303a0631002e700d38471a0b8515a0824401a08410210826060022038160e1a004448020441024b8204404ae015720028017e000a0189 0x6a8858c088a4e46317623c39d3a06f1e316303d2fe767d822abfe4e01dbc88853f88f3ffae00e40041f924c0283b06007f007234f08a7b7f730107c1f611608a284fc903d66daf0d2229ffc84e8f6cc06633b961a61243103c4482482bd815ee7e98039df8812817804e0676057f533323045d77f40072070b48d2a3 (by decide +kernel)
theorem h15_91 : Good 17 9 P 8 15 t15_91 := growS level16 (certifyS [(101,0xedcba9875643210),(169,0xedcb9a876543210)] 1 b15_91_0)
abbrev t15_92 : Nat := 0x2190095060b0187107450640878286807830783650251842e0818707860
abbrev c15_92 := certify 9 P 8 15 t15_92 hosts16
def b15_92_0 := c15_92 19 0x6c08e84a6088108608900440121617200281086283680054100c483c14aea1a330e18804400628041 0x30b46020023d100ca32116a1b2860ee6618de108b7fcfff80874e71a8f623e6993706eb24f5cf887b72428664e481503df08ded1a22f6fd2e61df8dfd4c1dad4e1588117807f85b401541ebc21ac7052f41dca9d787a4a5 (by decide +kernel)
theorem h15_92 : Good 17 9 P 8 15 t15_92 := growS level16 (certifyS [(101,0xedcba9875643210),(0xedcba89732,0xdebc87a96542310)] 1 b15_92_0)
abbrev t15_93 : Nat := 0x21b0097060b0187107450640878286807830783650051842e0878607860
abbrev c15_93 := certify 9 P 8 15 t15_93 hosts16
def b15_93_0 := c15_93 13 0x19f98dc1002940062c260a5b070b846041022026f0210800c420de0441 0x7ff6e5d4330e86094e2c81067ab88bb96616076b31a44d823fff003c0f56a70ace08aa92fa0c209640002f0e6104fe93c27455adb073008046094f2506a3 (by decide +kernel)
theorem h15_93 : Good 17 9 P 8 15 t15_93 := growS level16 (certifyS [(101,0xedcba9875643210),(16,0xedcba9876543201),(0xedcba89732,0xdebc87a96542310),(0xdab9e8c76150,0x8a79dbec1043265)] 1 b15_93_0)
abbrev t15_94 : Nat := 0x1a50097060b018710741074485868480783460a270011a46e0838607840
abbrev c15_94 := certify 9 P 8 15 t15_94 hosts16
def b15_94_0 := c15_94 18 0x1384624010c179184c102202d301808096c10820441044080a8489a62229800a8187c01120031 0x400410bcbf278a08fe36edf4e23b563b0b77752aa1c9000768f7614e203a3987eeb5490c6ba5ab70ecc1500af731c4948470653eb1b8921001f870126003500cd002a7fe080660e655092a3 (by decide +kernel)
theorem h15_94 : Good 17 9 P 8 15 t15_94 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xd8b7c56231e0,0x857a9db2c4163e)] 1 b15_94_0)
abbrev t15_95 : Nat := 0x222a4095060b0187107450540878286807834581270251842e0858503860
abbrev c15_95 := certify 9 P 8 15 t15_95 hosts16
def b15_95_0 := c15_95 14 0x1e675218051b0618a2ac04422289820fc483c009301d34e6bc401515002a8425 0x63571ca8d87bdd74387d6397f6511e39300d2c24f16bd9a87ef8fe01788c6da0708ffffc01e0455f1012bbfc55e01149201087dbba6c8498c81b0ef09268d887876114fa526a3 (by decide +kernel)
theorem h15_95 : Good 17 9 P 8 15 t15_95 := growS level16 (certifyS [(0xb5e2a1,0x2dc519876b43ea0),(0xc4d380,0xe34ba90765cd218),(0xedcba897543210,0xdebc87a96452301)] 1 b15_95_0)
abbrev t15_96 : Nat := 0x2290095060b0187107450540878286807834582270251842e0818707840
abbrev c15_96 := certify 9 P 8 15 t15_96 hosts16
def b15_96_0 := c15_96 20 0x28080c06c0a7a1031200a780c800a04218a0d9002500228005032b81a050403120f01188874d00820135 0x8002eb946f56106ab8041908b8db23d204507efc907216f02747125649eb9f10f6e4850cc8e31a41ce7f8615dd58f7e1de8a6f72e115002be7ffafc3dedfa5cc3baccaa221eb85cc01d1153a202a0ee6fc6ec1cc8567c0b8a5 (by decide +kernel)
theorem h15_96 : Good 17 9 P 8 15 t15_96 := growS level16 (certifyS [(0xedcba8975432,0xdebc87a96452310)] 1 b15_96_0)
abbrev t15_97 : Nat := 0x2390095060b0187107450440878286807834582650251842e0818707840
abbrev c15_97 := certify 9 P 8 15 t15_97 hosts16
def b15_97_0 := c15_97 32 0xa0c9b820c210221c312008802528569a0b0110a0104208288a71002860bc01125001262090016100204210808c382c102240094008a001624368201030f8295c05020901 0x2112c6b30238d4cd0b436956987b2bd33d2045bfe7ffc043b6d8ee0dd806b40cd10510aed679aa388ab3da060e4bd962d07a0026da42d741f92b36540f4b5bb74388bc78d8c0776008c41ba5b0980021dc67e7c39df1010bc90e0406a804005608efce0e73fc30aeeac7bf0efb636fce08b002de21b9e33a40d7705a3a87a80002568898fa222ca9b92566a5 (by decide +kernel)
theorem h15_97 : Good 17 9 P 8 15 t15_97 := grow level16 b15_97_0
abbrev t15_98 : Nat := 0x22b0097060b0187107450540878286807834580270051842e0878407840
abbrev c15_98 := certify 9 P 8 15 t15_98 hosts16
def b15_98_0 := c15_98 14 0x2202042123098185e04a601f3100880c041082400d011081204113e0031 0x8cbcc49044909025c1d892cc3102dd967ae073c4b005a02380098d6ffef808f1e319b69126877a383780643063bc0a361bb7c38c4390050052052708aea3 (by decide +kernel)
theorem h15_98 : Good 17 9 P 8 15 t15_98 := growS level16 (certifyS [(16,0xedcba9876543201),(0xedcba8975432,0xdebc87a96452310)] 1 b15_98_0)
abbrev t15_99 : Nat := 0x2a20095060b0187107450540878684807834501270211842e0858503860
abbrev c15_99 := certify 9 P 8 15 t15_99 hosts16
def b15_99_0 := c15_99 27 0x614b6d8021211018040d044dc20661431008a848e1003a063082088124804210811002c0025281e1a8b011082aac010a88118a0b8041483860079 0x83571ca912d94f91f89801f501a9560fa01dc758b7961140853bfdc47d8400043bc345c2b07f2e80dcae909002089b8b306e0080f8002815ea83fe41dd7e40294a3164a222fff19fe0219f4011f684a71c116cc1bcd0ec89c682f50035c072ffb50a41ac2b81447bbcf48bb11c32f8d007a9f5d0b6d0960e655092a3 (by decide +kernel)
theorem h15_99 : Good 17 9 P 8 15 t15_99 := growS level16 (certifyS [(0xc4d380,0xe34ba90765cd218)] 1 b15_99_0)
abbrev t15_100 : Nat := 0x2a10097060b0187107450540878684807834502270011842e0838607840
abbrev c15_100 := certify 9 P 8 15 t15_100 hosts16
def b15_100_0 := c15_100 25 0x1411302809064cc012201150918410641c640218c15a0024314f02010420808860103016300849070c0602010580028187c04de0031 0x3800361bfe4003d198bbb3083776e16a44507f2e80dcd100bd420eafe00c1dc00021f817f0d22286c3a57841bbc02b44228a5a2216449f1bbc783bf3b09043b58eb6b2022d1226021d8ef784e197ca803d40ec016e000da7bf4ce4225cb4952199c040019fd5804e0e655092a3 (by decide +kernel)
theorem h15_100 : Good 17 9 P 8 15 t15_100 := grow level16 b15_100_0
abbrev t15_101 : Nat := 0x6d005b0e381187104710470878087867805182318471804e102e206e00
abbrev c15_101 := certify 9 P 8 15 t15_101 hosts16
def b15_101_0 := c15_101 17 0xdda0b23100b106d830318c30120d780d00128005c305824206084fe208870031081cbc823e4051 0xc3fec8a82c09dc081c5f6e9c1f21160fc5fa010e2bc6b570470ef0440dc2db2819c24d801005f0de4243569671e41e87831027c25c99609f34490e000001ecaf0e70399fefe01ac02100310048052058906cea3 (by decide +kernel)
theorem h15_101 : Good 17 9 P 8 15 t15_101 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(0xed5421,0xdecba9876453120),(0xcba897524130,0xedbc87a96210543)] 1 b15_101_0)
abbrev t15_102 : Nat := 0xe180095060b4187506450640878286807830783610251842e0818703860
abbrev c15_102 := certify 9 P 8 15 t15_102 hosts16
def b15_102_0 := c15_102 17 0x185a12986204400a20e32010890041302086f0705840440882003160e180884043e0049 0x1f27ff89011ecb9cf2f88bff4d3e21fec4f0298003285536138455ea6736611e724d02420f49f048088eaf0823c1fa77ffd86e943f40f845d58ad603b5354b3d444bccee42b7c9e238720912e744a3 (by decide +kernel)
theorem h15_102 : Good 17 9 P 8 15 t15_102 := growS level16 (certifyS [(101,0xedcba9875643210),(169,0xedcb9a876543210),(0x87d4e210,0x24cba97865d3e01)] 1 b15_102_0)
abbrev t15_103 : Nat := 0x1864005b461841831047104708780878678041833184318446182e202e20
abbrev c15_103 := certify 9 P 8 15 t15_103 hosts16
def b15_103_0 := c15_103 9 0x41ff0f07a00170c160805a03f909fc0e020071 0x370ac9211897b4a93c1bb4bd8340f4003c1437d85bc4e1c4b867f09c3d82a007a01de1e07605c70c8ea3 (by decide +kernel)
theorem h15_103 : Good 17 9 P 8 15 t15_103 := growS level16 (certifyS [(169,0xedcb9a876543210),(181,0xedc5a9876b43210),(194,0xed2ba9876543c10),(67,0xedcba9876534210),(16,0xedcba9876543201),(135,0xedcba9786543210),(0xedb453c120,0xde14a98763b50c2),(0xcba897524130,0xedbc87a96210543)] 1 b15_103_0)
abbrev t15_104 : Nat := 0x12b00097440b0187107440440878684807834503650011842e0838603860
abbrev c15_104 := certify 9 P 8 15 t15_104 hosts16
def b15_104_0 := c15_104 15 0x20805c10661832010cc08c22021081072580214800a122f880f8217c20220031 0x7c4c79a988ad06010877ffe21de1ff802ae841148003a08abf24023888108e1c49e3f3f4a1eeb180c01dbfc9bf66025d2aa660d77b0d05bfe8046782e85605271c8ea3 (by decide +kernel)
theorem h15_104 : Good 17 9 P 8 15 t15_104 := growS level16 (certifyS [(16,0xedcba9876543201),(0xdca7b543e2,0x2cd5798a6b34e10)] 1 b15_104_0)
abbrev t15_105 : Nat := 0x1e100095400b4187406440640878286807830783610211842e0818703860
abbrev c15_105 := certify 9 P 8 15 t15_105 hosts16
def b15_105_0 := c15_105 13 0x18954118802541462005107190084390b100105078087c08420049 0x1f46c3ec411f0003bb23c0a436276207bb13c0a6000ccce0c120049bcaec15984bc36cb843bcfee42b283400335797a38720912e744a3 (by decide +kernel)
theorem h15_105 : Good 17 9 P 8 15 t15_105 := growS level16 (certifyS [(169,0xedcb9a876543210),(101,0xedcba9875643210),(0xc4d380,0xe34ba90765cd218),(0xdc43e271,0x2cdba9816534e70)] 1 b15_105_0)
abbrev t15_106 : Nat := 0x1a900097440b4107107440640878606807830783650011842e0838603860
abbrev c15_106 := certify 9 P 8 15 t15_106 hosts16
def b15_106_0 := c15_106 20 0xfbc9ec08d50c650010533880149c27160b05408392c800ac1a3011081086203e0811042f84044111a0031 0xfefdcba7dfe7f5e25c5ff507f8008f861145b423e61d9eee21af4a0c21d8896ae2711614000f210e75deeb508b0e421971059e180143f5bf5b66022aa08bb4b425f45f60b68550b06bfd81ddcc4816ffa011bc17429000005205271c8ea3 (by decide +kernel)
theorem h15_106 : Good 17 9 P 8 15 t15_106 := growS level16 (certifyS [(16,0xedcba9876543201),(101,0xedcba9875643210),(0xdca743e2,0x2cdb798a6534e10)] 1 b15_106_0)
abbrev t15_107 : Nat := 0x25900b5060b0187107450a408782a4845822702650251842e0818707800
abbrev c15_107 := certify 9 P 8 15 t15_107 hosts16
def b15_107_0 := c15_107 13 0x12501b049c683c04422009100281486083e0b01110081204072e0a31 0x187366760fc737614ce24c20efe0d6e9b383288a8ab23cc3d80223fd7561e23872b3a0888f7847846c23d34aa5387e4d382207723f867ef12406e92ca2a4 (by decide +kernel)
theorem h15_107 : Good 17 9 P 8 15 t15_107 := growS level16 (certifyS [(0xedcba8976532,0xdebc87a95642310),(0xecdba685937241,0xcbed6352a819740)] 1 b15_107_0)
abbrev t15_108 : Nat := 0x5b00b9068b0187107410740878384047802702670071040e0858207800
abbrev c15_108 := certify 9 P 8 15 t15_108 hosts16
def b15_108_0 := c15_108 27 0x7e78fc8061a2b0e15a306d040261972100807cc07c600e7006b90014401220054002821040c3e050104808110404de00310210804fc10220089 0x19bfd974f589b5d83b8b6f90e97d84b1f3f89873fc660dcc45084e55f411ddf0f0af08a1cf9f0522387a9c241d85e0b08008f34f9c8f1078000006b000678c06a7c08bc0000003df9e202e011fc04a2188fe9f85fe376e17f0ff097bbe3941cfff800b401601496798a19ef713e0d47d904a7826046ed08aa3 (by decide +kernel)
theorem h15_108 : Good 17 9 P 8 15 t15_108 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xed6571,0xdecba9815643270)] 1 b15_108_0)
abbrev t15_109 : Nat := 0x2f0850872f085087507450745074287807830783078350872f0828782878
abbrev c15_109 := certify 9 P 8 15 t15_109 hosts16
def b15_109_0 := c15_109 7 0x1037c049200c5167183104983e4411 0x15ded3e1af3a89031e01fbff222ac2bc30d51aaae5e689b7f7ff8660f055d92a3 (by decide +kernel)
theorem h15_109 : Good 17 9 P 8 15 t15_109 := growS level16 (certifyS [(101,0xedcba9875643210),(84,0xedcba9876453210),(236,0xcdeba9876543210),(194,0xed2ba9876543c10),(219,0xebcda9876543210),(113,0xedcba9816543270),(169,0xedcb9a876543210),(152,0xedcba8976543210),(0xeac9d6b54382,0xa695ec27db34810)] 2 b15_109_0)
abbrev t15_110 : Nat := 0x3e0040b5400b4187407440740878284807832702270211842e0818703840
abbrev c15_110 := certify 9 P 8 15 t15_110 hosts16
def b15_110_0 := c15_110 14 0xf3c6942bc0088382c878601f30c2080414141e220d01108087c00920031 0xb37275d782581d793ed049f191708e22e8c681d808e25fa0607675f6a9fa23fc608e4c08e0dd52d5e238000d80007733b90ad8003a7fe000660e6551d2a3 (by decide +kernel)
theorem h15_110 : Good 17 9 P 8 15 t15_110 := growS level16 (certifyS [(169,0xedcb9a876543210),(84,0xedcba9876453210),(0xc3e28170,0x2d3ba910654ce87),(0xd6a59482e1,0x16cb5427da938e0)] 1 b15_110_0)
abbrev t15_111 : Nat := 0x1e1000b5400b4187406440640878284807832702610211842e0818703840
abbrev c15_111 := certify 9 P 8 15 t15_111 hosts16
def b15_111_0 := c15_111 28 0x30a18838c400ad80b1004a50ac348e220101808382c0c3682012004812060c0e0617080882204800a0441b0d9804362002041f01108087c08420049 0x4387ff807bc001d63fb5fb82287381a0d790fc0d610c36fc106447be6c485b11e09a014cfe2dadc41cfee42bca834003b5f4600bc40069807a3f2300c5ffa005ac080b28768000473abfec350000001aa1ffefc611457e165df12fc64db3088b12794d077a3311c35ccee42b283400335797a38720912e744a3 (by decide +kernel)
theorem h15_111 : Good 17 9 P 8 15 t15_111 := growS level16 (certifyS [(169,0xedcb9a876543210)] 1 b15_111_0)
abbrev t15_112 : Nat := 0x3210290060b0187107470444858286807834482250311840e0818705850
abbrev c15_112 := certify 9 P 8 15 t15_112 hosts16
def b15_112_0 := c15_112 21 0x140d302208868c40121c2b1002b184d282e1081890d8140602c60901402080535040204210018a483c04420089 0x115110e0de0897c0488a93ea6f9423c8572f41d9bc46860f77183099c47561bf95882b59c301be731ae4b115e6f206588bbbba4443d0e00c001e85f784e2246f32d897cef4d394453bf3fc03bd4aae83366babc335be202b155b878720b51a526a3 (by decide +kernel)
theorem h15_112 : Good 17 9 P 8 15 t15_112 := growS level16 (certifyS [(0xcba897e53210,0x5dbc87a96e42301)] 1 b15_112_0)
abbrev t15_113 : Nat := 0x2a10195060b0187107450542868684807834502260a11942e0818707840
abbrev c15_113 := certify 9 P 8 15 t15_113 hosts16
def b15_113_0 := c15_113 20 0xa089a010444022401d081a860c084202211006821041d0e108100448187c152e010502809134e01020079 0x287007e010655de2a1c803b829a8b030682287000000f4b02ffaa447ff21fe202281350f10410871199989339a4ec3540002356b709fd4b3218afa40101db5a3bda6849d807cb872ca07d00e400f8f2ce74b8920e655092a3 (by decide +kernel)
theorem h15_113 : Good 17 9 P 8 15 t15_113 := growS level16 (certifyS [(0xcb98a7e5d43210,0x54bc789a6ed2301)] 1 b15_113_0)
abbrev t15_114 : Nat := 0x25204290060b0187505430644858286807834283250311840e0818701870
abbrev c15_114 := certify 9 P 8 15 t15_114 hosts16
def b15_114_0 := c15_114 10 0x488260e30360c382c008a030110e181085203e0031 0x1fdd3dbe222835d5c74a258018dcb87fefc3e943d759e658222866e8910f54272e18912e8778e06a37db05605471daea3 (by decide +kernel)
theorem h15_114 : Good 17 9 P 8 15 t15_114 := growS level16 (certifyS [(16,0xedcba9876543201),(0xeda98754,0xdecb9a786453210),(0xcba89732,0xedbc87a96542310),(0x98b5c4d3e2,0x2345a8976bcde10)] 1 b15_114_0)
abbrev t15_115 : Nat := 0x2a111132e081087107450542064485807834502268010870f0828686848
abbrev c15_115 := certify 9 P 8 15 t15_115 hosts16
def b15_115_0 := c15_115 34 0x603440b22079086c80b6421728009031c900235634020ab08e41c7a0a31d13a00146c4e002d201490094151e048100e9900c400720411022f8187c2023000501208097c0c9e0089 0x310bbb143db1f9816b3200e01ddbc9029683e11e1e9a6784ecbcb610e641edf41cc25deadf115c81d7c37296c5003b787da28723dc02539f971022280000031dc000001e9e4339f3c495404001af0000000f7fefff5908bf9802576ec159e22824b3756c4908481830fe477d78382495560a19bf40214013f80010632136c867ba9070c5fa010e21b9586e0b09258ea3 (by decide +kernel)
theorem h15_115 : Good 17 9 P 8 15 t15_115 := growS level16 (certifyS [(179,0xedc3a987654b210)] 1 b15_115_0)
abbrev t15_116 : Nat := 0x32911132e081087107450546044087807834482268050860f0828686840
abbrev c15_116 := certify 9 P 8 15 t15_116 hosts16
def b15_116_0 := c15_116 15 0x1086e8096440f204b8041404422005001490084050241e300188204404be0089 0xb100300398ba5f581eb37c0661d847804fd1cb1ead124e2bc3e62084fab1d0f680bc02fffc1fa2422dec91f5108f40150ee7b02304bbda1a41aeb327d06e0ae52990a3 (by decide +kernel)
theorem h15_116 : Good 17 9 P 8 15 t15_116 := growS level16 (certifyS [(0xeda754c3b29180,0xde32710a645cb98)] 1 b15_116_0)
abbrev t15_117 : Nat := 0x11a811136e001087107410746044485007834603268840170f0828682868
abbrev c15_117 := certify 9 P 8 15 t15_117 hosts16
def b15_117_0 := c15_117 14 0x372be42d30042981840e02002580efd054cb41e041181008187c08be0811 0xd874b20f6f3842fc8c5ed0ed552c49a620e6e082053ff0c023de6427804168be1a3a092da58250e647d2e2ee24cfe9805f337b0e1b987d5f61dbf402181804205093d8ea3 (by decide +kernel)
theorem h15_117 : Good 17 9 P 8 15 t15_117 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xdb8742,0xebcda9786523410),(0xb4c3d2a190,0xe234108765bcda9)] 1 b15_117_0)
abbrev t15_118 : Nat := 0x2a20291060b0187107470440878684807834501250211840e0858503860
abbrev c15_118 := certify 9 P 8 15 t15_118 hosts16
def b15_118_0 := c15_118 15 0x55218436ba831c053100881104821b60c3052b802140213214380a98870d00820301 0xe6f4cf7887fc21fa2146dbfe4fbc2dbba55c480183f024846f040eed36bf7c08a1e60ff7409680002557bd518222ee6e2910f487b785a19bc2443d222de16c000dc8bc56f86a5 (by decide +kernel)
theorem h15_118 : Good 17 9 P 8 15 t15_118 := growS level16 (certifyS [(0xed5410,0xdecba9876453201),(0xa987d5e4,0x45cb9a786de3210),(0xcba89732,0xedbc87a96542310)] 1 b15_118_0)
abbrev t15_119 : Nat := 0x3210291060b0187107470444858286807834482250211840e0818707840
abbrev c15_119 := certify 9 P 8 15 t15_119 hosts16
def b15_119_0 := c15_119 20 0xaa4308080454247a063201084104704e1acf04188295c0503414380b180c0483860901402080414c00a00c9 0x55b8ea2f822c03077c4c110c811115defebcc2080103e02408372eec248623e9404191ba71a1efcc0c4c988e800025758936c2228ef710b45fbc270cbf1401e8f5710b42fbc27a000e82bf738888e1def1b45896090b264ea3 (by decide +kernel)
theorem h15_119 : Good 17 9 P 8 15 t15_119 := growS level16 (certifyS [(0xed8754,0xdecba9786453210),(0xa9d5e410,0x45cb9a876de3201)] 1 b15_119_0)
abbrev t15_120 : Nat := 0x3d0042b0420b4087407430444078284807832503250311840e0818701870
abbrev c15_120 := certify 9 P 8 15 t15_120 hosts16
def b15_120_0 := c15_120 18 0x1f1c708271002868ac28830e0b0022ca30cc1e629c31100c1007000288010110a407c00621011 0x120547a4611c91b7878112f543ef5488a7440bf5845613fceeb11fdf87d287b7a75dc96239e87aec1dada3a0198024c4310f824d7644b33888e1ac7632158959fde1ddfe00d0d46fb60ad509805a0531db4ea3 (by decide +kernel)
theorem h15_120 : Good 17 9 P 8 15 t15_120 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(0xcba89732,0xedbc87a96542310)] 1 b15_120_0)
abbrev t15_121 : Nat := 0x2a20891060b2106107450540878604807834501270211840e0958503064
abbrev c15_121 := certify 9 P 8 15 t15_121 hosts16
def b15_121_0 := c15_121 31 0x7040c0a02618320c99890c80422011e0299001540031c071200810842083000919078204404428c0f04208a0bd0c36400990a18041602a601e3402080c0432030081 0x5832805a19b66483d23edc16d5d683f07ea29bf9877ffbbf5a1f87702406f62963e244576bd60c42286edc5cb116c82874372e4a6083b07da02bbcb61e0dcfa008f4efa42888a283dcc076af2d170e4d377a787abce000877a77820044580004392fbe2e02380e800b403bc270dde0221e88f784f000368334ca43de15e416622a964d87cea5 (by decide +kernel)
theorem h15_121 : Good 17 9 P 8 15 t15_121 := grow level16 b15_121_0
abbrev t15_122 : Nat := 0x2b40b90060b2007107470402068604807834503640b11944c0818701870
abbrev c15_122 := certify 9 P 8 15 t15_122 hosts16
def b15_122_0 := c15_122 23 0x6d442cb634e63838a1588014208206530022812040e02008530618870c05a601d31008a2004183e0421821788035203e0031 0x11184d266ae83aecd61dce8ec7342490bc7feb44908e48d82092e57861bc45683ea583be000ed12522287fa5c0a0c47f5905bba48445a23bff401586ed0310f4bf3c271d2ad93011e3971bdfa24dfa4a031dff402b42204103b00307f17a0706a35fb05605471b2ea3 (by decide +kernel)
theorem h15_122 : Good 17 9 P 8 15 t15_122 := growS level16 (certifyS [(16,0xedcba9876543201),(0x98c5e3,0x3d5ba8976c4e210)] 1 b15_122_0)
abbrev t15_123 : Nat := 0x1d800b90420b6007407430646068606807830783240b11940e0818701870
abbrev c15_123 := certify 9 P 8 15 t15_123 hosts16
def b15_123_0 := c15_123 12 0xc29830c84a680410030a08041022182f440081885203e0031 0x16ff7b6fc2286e1fe20f78878277b78706144b52bef8cfc4b503002b78c7606200467ba54a0efa5a960cd001005a05471daea3 (by decide +kernel)
theorem h15_123 : Good 17 9 P 8 15 t15_123 := growS level16 (certifyS [(135,0xedcba9786543210),(16,0xedcba9876543201),(101,0xedcba9875643210),(0xeda9c4,0xde4b9a8765c3210),(0xdce4b38170,0x4cd3a91065eb287)] 1 b15_123_0)
abbrev t15_124 : Nat := 0xe2801e4001f41874054405428182818260b601317a051c03e0018601860
abbrev c15_124 := certify 9 P 8 15 t15_124 hosts16
def b15_124_0 := c15_124 6 0x3c3e6a863010f8088404828011 0x1ade5d90c052a69db38b8637c94642680016e01ddf7500b70942906a052709aea3 (by decide +kernel)
theorem h15_124 : Good 17 9 P 8 15 t15_124 := growS level16 (certifyS [(169,0xedcb9a876543210),(135,0xedcba9786543210),(16,0xedcba9876543201),(0xc5d3e2,0x235ba9876c4de10),(0xeda897b632,0xdec687a9b542310),(0xdc64538170,0xecdba9104365287)] 2 b15_124_0)
def hosts15 : List Nat := [t15_0,t15_1,t15_2,t15_3,t15_4,t15_5,t15_6,t15_7,t15_8,t15_9,t15_10,t15_11,t15_12,t15_13,t15_14,t15_15,t15_16,t15_17,t15_18,t15_19,t15_20,t15_21,t15_22,t15_23,t15_24,t15_25,t15_26,t15_27,t15_28,t15_29,t15_30,t15_31,t15_32,t15_33,t15_34,t15_35,t15_36,t15_37,t15_38,t15_39,t15_40,t15_41,t15_42,t15_43,t15_44,t15_45,t15_46,t15_47,t15_48,t15_49,t15_50,t15_51,t15_52,t15_53,t15_54,t15_55,t15_56,t15_57,t15_58,t15_59,t15_60,t15_61,t15_62,t15_63,t15_64,t15_65,t15_66,t15_67,t15_68,t15_69,t15_70,t15_71,t15_72,t15_73,t15_74,t15_75,t15_76,t15_77,t15_78,t15_79,t15_80,t15_81,t15_82,t15_83,t15_84,t15_85,t15_86,t15_87,t15_88,t15_89,t15_90,t15_91,t15_92,t15_93,t15_94,t15_95,t15_96,t15_97,t15_98,t15_99,t15_100,t15_101,t15_102,t15_103,t15_104,t15_105,t15_106,t15_107,t15_108,t15_109,t15_110,t15_111,t15_112,t15_113,t15_114,t15_115,t15_116,t15_117,t15_118,t15_119,t15_120,t15_121,t15_122,t15_123,t15_124]
theorem level15 : ∀ h∈hosts15, Good 17 9 P 8 15 h := by
  intro h hh
  simp only [hosts15,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h15_0
  · exact h15_1
  · exact h15_2
  · exact h15_3
  · exact h15_4
  · exact h15_5
  · exact h15_6
  · exact h15_7
  · exact h15_8
  · exact h15_9
  · exact h15_10
  · exact h15_11
  · exact h15_12
  · exact h15_13
  · exact h15_14
  · exact h15_15
  · exact h15_16
  · exact h15_17
  · exact h15_18
  · exact h15_19
  · exact h15_20
  · exact h15_21
  · exact h15_22
  · exact h15_23
  · exact h15_24
  · exact h15_25
  · exact h15_26
  · exact h15_27
  · exact h15_28
  · exact h15_29
  · exact h15_30
  · exact h15_31
  · exact h15_32
  · exact h15_33
  · exact h15_34
  · exact h15_35
  · exact h15_36
  · exact h15_37
  · exact h15_38
  · exact h15_39
  · exact h15_40
  · exact h15_41
  · exact h15_42
  · exact h15_43
  · exact h15_44
  · exact h15_45
  · exact h15_46
  · exact h15_47
  · exact h15_48
  · exact h15_49
  · exact h15_50
  · exact h15_51
  · exact h15_52
  · exact h15_53
  · exact h15_54
  · exact h15_55
  · exact h15_56
  · exact h15_57
  · exact h15_58
  · exact h15_59
  · exact h15_60
  · exact h15_61
  · exact h15_62
  · exact h15_63
  · exact h15_64
  · exact h15_65
  · exact h15_66
  · exact h15_67
  · exact h15_68
  · exact h15_69
  · exact h15_70
  · exact h15_71
  · exact h15_72
  · exact h15_73
  · exact h15_74
  · exact h15_75
  · exact h15_76
  · exact h15_77
  · exact h15_78
  · exact h15_79
  · exact h15_80
  · exact h15_81
  · exact h15_82
  · exact h15_83
  · exact h15_84
  · exact h15_85
  · exact h15_86
  · exact h15_87
  · exact h15_88
  · exact h15_89
  · exact h15_90
  · exact h15_91
  · exact h15_92
  · exact h15_93
  · exact h15_94
  · exact h15_95
  · exact h15_96
  · exact h15_97
  · exact h15_98
  · exact h15_99
  · exact h15_100
  · exact h15_101
  · exact h15_102
  · exact h15_103
  · exact h15_104
  · exact h15_105
  · exact h15_106
  · exact h15_107
  · exact h15_108
  · exact h15_109
  · exact h15_110
  · exact h15_111
  · exact h15_112
  · exact h15_113
  · exact h15_114
  · exact h15_115
  · exact h15_116
  · exact h15_117
  · exact h15_118
  · exact h15_119
  · exact h15_120
  · exact h15_121
  · exact h15_122
  · exact h15_123
  · exact h15_124

abbrev t14_0 : Nat := 0x7f007f0087007f007f007f087837803780378037803f003f003f00
abbrev c14_0 := certify 9 P 8 14 t14_0 hosts15
def b14_0_0 := c14_0 61 0x91293e9129aa8c7e1291c2d491c12491c11e91c2cefe03de1f91e50491e57091e4ce91e31e8c7e188651c286573e91182891189491c37091c30491bb7291c0ee91c35e91c2f291b25a91b1ee86eb8886f1041cc11c611c0d01db05789405cd03c10cc501bb0577bc21e305e102e104ed0578d80c6524c506c522c5246506652265039f04dd027f047d0c5d065d00143e0015ee0c3d063d201d 0x4b00014add1f530ecf5f003df00fffffffdcf333d870000b4fffffb01de21ef3cbb80005e752911a0f19828c7de000000200000007bfffddccd4432ef000118569778088798883d870000b7fff864497785f588682b4b3338d1103eee0001b9fff5e9e81786168000527773d4d72f0c110f7c000467ffffd7fff88871e5dde000376000009fa221de47be00023ffe000efff1f003af000096003ff41ffc2200777778000dc765d452ef64933dec0041f00b00c33111a0c3384b2cff09d2417da1ca87150b58533321ca9ea6660f459fc148058edf488f003084a37160cff7f085ae38046284ea4876b4a69371043c01e0cee7eb5c1cfd484a141143c03c0cce60b401cffa30d9108ebc02017a000e0b600000acd0dd0ac0041ffc81bc000216e80c0940041f2f81511a436ca86421a2 (by decide +kernel)
theorem h14_0 : Good 17 9 P 8 14 t14_0 := growS level15 (certifyS [(220,0xcdba9876543210),(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(33,0xdcba9876543120),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210)] 4 b14_0_0)
abbrev t14_1 : Nat := 0x8f007f008f007f007f007f28701780178017803f003f003f003f00
abbrev c14_1 := certify 9 P 8 14 t14_1 hosts15
def b14_1_0 := c14_1 30 0x8f3a5091275e9107a2fdc391c12491c2f291e2b291e498fe038c592e91a16891bb728c7e841cc1a0f304cd200d2cc5a00525c50dc5001efc0c4d064d5c1d019f001258023f043d03c1 0x10003fffc443bdcd3e8846c2c0eef0ccccff3f83d4000000000f7078000000087000204fffffb020d4cef3ca8400013f7874c44fe0000000000000007d4f2d10feef0cef07b5bb4bb985bb54ca1fd6000009fa21fbe87f3ffffebffffc838f36dc5be78887977e7dafd192d38af6bb57b10fe61de44b87f8803396546433512ad283b3b74be8d11c00610800021f25b14e311c3a4fa43447d96898633f49361b87b8881983c6885fa20782d80002317c0a88d22eca86421a1 (by decide +kernel)
theorem h14_1 : Good 17 9 P 8 14 t14_1 := growS level15 (certifyS [(50,0xdcba9876542310),(33,0xdcba9876543120),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210),(219,0xbcda9876543210),(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 3 b14_1_0)
abbrev t14_2 : Nat := 0x9f007f009f007f007f007f2860178017803f003f003f003f003f00
abbrev c14_2 := certify 9 P 8 14 t14_2 hosts15
def b14_2_0 := c14_2 10 0x91e210fd83fe03027300f3201d081d041d003f0381 0x10000000000000003e8000000000000001f7edcba922e255605c08f7d205e21b1c71b126270885a000bfe7002917de78c922eca86421a1 (by decide +kernel)
theorem h14_2 : Good 17 9 P 8 14 t14_2 := growS level15 (certifyS [(67,0xdcba9876534210),(50,0xdcba9876542310),(33,0xdcba9876543120),(16,0xdcba9876543201),(101,0xdcba9875643210),(219,0xbcda9876543210),(202,0xdabc9876543210),(169,0xdcb9a876543210)] 3 b14_2_0)
abbrev t14_3 : Nat := 0x10b007f0087007f007f2074087817801780178036801f003e003e00
abbrev c14_3 := certify 9 P 8 14 t14_3 hosts15
def b14_3_0 := c14_3 34 0x2368668f8f8ede1f915c3e915aa05e3f915cda914bca2535b8915ce09154ee91e570fe0358251a25a18fa19359c108cd01cf08d1200518c5019f81d3201102c118550261183d027f087d0a3d0631 0x8000000000000000fe0007fff8266579a7d7fff0000fb3350cd027fffd800f780079e7301824d12a7ece1ee4fe8032dde012a9ec7f404380007bc0ebe02f9f1fffe1103bb000050000000003d9ffff600000001e79600009fffffffe27b0000000000000003ef6e5d419ea25c04df4d3ec770ec42d2fe7112c59e39c1c8604065888f60302178de4ea0d69e39901cbfccc29de2fcd0deb36d0e03f00a40a1411c0081f6957a8330c36f203b8ec71ca20930f0e3835a9eb106280000569a1bc1780003e04690caea3 (by decide +kernel)
theorem h14_3 : Good 17 9 P 8 14 t14_3 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(202,0xdabc9876543210),(169,0xdcb9a876543210),(0xdb8732,0xbcda9786542310)] 2 b14_3_0)
abbrev t14_4 : Nat := 0x7f087d1082007f007f007f087d378037803780378037802f003780
abbrev c14_4 := certify 9 P 8 14 t14_4 hosts15
def b14_4_0 := c14_4 10 0xfe03de0b21c31035083504350077003f02352009 0x200f3fffc11110b03f9ecd7a8e28eca55dc1d0b3f4f00490005c0017aa8ac2ba14fd10df0006d2d7cd4d2476ca86421a2 (by decide +kernel)
theorem h14_4 : Good 17 9 P 8 14 t14_4 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(32,0xdcba9876543012),(199,0xd7ba98c6543210),(218,0xacbd9876543210)] 3 b14_4_0)
abbrev t14_5 : Nat := 0x10f007f0187007f007f2870087817801780178036803e003e003e00
abbrev c14_5 := certify 9 P 8 14 t14_5 hosts15
def b14_5_0 := c14_5 19 0x91e50490f668915c6efbc3fe03a1b321e301bb079b184d0a4d182d08cd086d019f044102c1083d0221 0x8780007800000001f5701fad9551fbbc3ccdfe0222d5709a21f7f807ffc3fffc400fbb72ea2f323a4666f61f81ee20124441ff3aa249ad937c390c62de2e11c0081f0ff0ae0def109906bf84025fce80862e04442d3bb402bdc41a1680083e04690caea3 (by decide +kernel)
theorem h14_5 : Good 17 9 P 8 14 t14_5 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(33,0xdcba9876543120),(16,0xdcba9876543201),(202,0xdabc9876543210),(169,0xdcb9a876543210),(0xb8d7625140,0x7c8a9bd2103654)] 2 b14_5_0)
abbrev t14_6 : Nat := 0x119007f0087007f007f2066087817801780368036801f001f003e00
abbrev c14_6 := certify 9 P 8 14 t14_6 hosts15
def b14_6_0 := c14_6 27 0x915b08915b06915c3a91559091e3c0fe03915b3c915af6a1930989198501d718a92009188d0a8d246720050261017b819b038108f902a11839081d027f 0x2f7ffdf80f870f79e68400103f83c7844fa7fffd8000000001e6c00014000000000fa0000000000000003f82800014043bc01e813807eda43d8aec0f345e4d659eec32db60400401037c45a401a9567dafa88e45e99961f8f681186fc259ba1b80103f8072c7fc452c4ab91711c3c03c0cf6f8bd8888b54231c3500607d46e6618c07f043130dcda0de001a041c8743961908e049cce6aa3 (by decide +kernel)
theorem h14_6 : Good 17 9 P 8 14 t14_6 := growS level15 (certifyS [(67,0xdcba9876534210),(33,0xdcba9876543120),(202,0xdabc9876543210),(169,0xdcb9a876543210),(101,0xdcba9875643210),(0xdb874231,0xbcda9786521430)] 2 b14_6_0)
abbrev t14_7 : Nat := 0x7f007f007f007f007f007f007f3f803f803f803f803f803f803f80
abbrev c14_7 := certify 9 P 8 14 t14_7 hosts15
def b14_7_0 := c14_7 240 0x91dd6891dd5891df3891df3c91df4891df6c91dfd891e30491e30891e31491e33891e3a491e4e89113209116ec91183091189c9118c09118cc9118d091de0c91de3091de3c91de4091dda091df5091df7491df8091df8491dfe091dfec91dff091e01091e01491e02091e31c91e34091e34c91e35091e3ac91e3b891e3bc91e3dc91e3e091e3ec91e4f091e4fc91e50091e52091e52491e53091e58c91e59091e59c91e5c08f45ce8f499a8f4ade8f4b4a8f4b6e8f4b7a8f4b7e91e51e91e4fa91e4ee91e4ea91e58a91e3da91e3b691e3aa91e3a691e34a91e33e91e33a91e31a91e31691e30a91e00e91dfea91dfde91dfda91df7e91df7291df6e91df4e91df4a91df3e91de3a91de2e91de2a91de0a91de0691ddfa91dd9e91dd9a91dd8e91dd6a91113a91127e9112ea91130e91131a91131e91164a9116b69116da9116e69116ea9117fa91181e91182a91182e91188a91189691189a9118ba9118be9118ca91aaca91aaee91aafa91aafe91aa5e91ac0e91ac3291ac3e91ac4291ac9e91acaa91acae91acce91acd291acde91afda91affe91b00a91b00e91b06a91b07691b07a91b09a91b09e91b0aa91b1ae91b1ba91b1be91b1de91b1e291b1ee91b24a91b24e91b25a91b27e91ab0091ac4491acb091acd491ace091ace491b01091b07c91b0a091b0ac91b0b091b1c091b1e491b1f091b1f491b25091b25c91b26091b28091b28491b2901f811f411f211f111f091f051ec11ea11e911e891e851e611e511e491e451e311e291e251e191e151e0d07e107d107c907c507b1077106f107a9076906e907a5076506e50799075906d9073906b906790795075506d5073506b50675078d074d06cd072d06ad066d071d069d065d063dfe0301ffff01fe81fe41fe21fe11fe09fe0503fd 0x1d885e77a00af82f802ad000fb400029da31111af05f0055a001f6800053480000c666aa8cc18aaa220fbc0000067c00002d680009f8001f2c032d047666dd4666666e38f000df0055a0fbde623c20002be001be00ab41ecdf313f0055a0fde987da0f2c033b9bc8635e001be00ab41ecdf313f0055a0fde987da0f2c033bbd4317f0055a0fde987da0f2c03255918a5a0f2c032d0008667566e5555ccb38f000000d5a00002fe00009cb0010b4019a422662a64199999bce7c0037c015683ef7988f08000af8006f802ad07b37cc4fc015683f7a61f683cb00cee6f218d78006f802ad07b37cc4fc015683f7a61f683cb00ceef50c5fc015683f7a61f683cb00c9564629683cb00cb40021d1332458caab9967be00002be00012b4003fc00b9611ddeef51af000095a001fe005cb08b33bd45ed000ff002e584777ea27e005cb08956a212c22d00643bbf3aaaaaae69cf8006f802ad07def311e100015f000df0055a0f66f989f802ad07ef4c3ed0796019dcde431af000df0055a0f66f989f802ad07ef4c3ed0796019ddea18bf802ad07ef4c3ed07960192ac8c52d0796019680043d59dde29955732cf7c000057c0002568007f80172c23bbddea35e00012b4003fc00b96116677a8bda001fe005cb08eefd44fc00b96112ad4425845a00cefd952f981b669b58101c0701c0701ffe03a0380e0380fff41d01c0701fff03a0380fffc1d01c0001f1112a6ea44bffffe001effffff00f7ff800007b8003fc4045fffe001afff000b77800f807bfffc0035ffe0016eef02000f7fff8006bffc002ddde203e022ffff000d7ff8005bc003c035ffe0016ffff00b6ef811007bfffc0035ffe0016f000f00d7ff8005bfffc02dfbbe044022ffff000d7ff8005bc003c035ffe0016ffff00b6f808806bffc002dfffe016f00000b51a3733e3fddddddc3b33333341e80e0380e0380e03ccccccc021eca86421a1 (by decide +kernel)
def b14_7_1 := c14_7 99 0x91109891110491112891113491113891124891126c91127891127c9112d89112e49112e891130891130c9113189116149116389116449116489116a49116b09116b49116d49116d89116e49117e89117f49117f891181891181c9118289118849118889118949118b891e5d891e5d491e5c891e5a491e53891e3f491e02891dd5291dd5691dd6291dd8691ddf291df3691e30279a5f679a9c279ab0679ab7279ab9679aba279aba691b29291b29691b28691b26291b1f691b0b291ace691e53691e53291e52691e50291e5a291e59e91e59291e5c691e5c291e5d291e3f291e3ee91e3e291e3be91e35291e02691e02291e01691dff291df8691de4289ddd889e1a489e2e889e35489e37889e38489e38891ddf491ddf891de0491de2891dd8891dd8c91dd9891dd64 0x1e00023e000eb402fc07eef7a0b78003ad00bf01eccf413b402fc07ef103fc07960196667220df8003ad00bf01eccf413b402fc07ef103fc0796019dde220bda017e03f7881fe03cb00c9562829e03cb00cb400211dbbcaa7999a8887be0be00ab4003fc00013960000316800000737fffffc50888889e782f802ad000ff00004e580000c5a000001cebddddea400000079e000000721c0000665800056940046d00370c26a48110e8800000720782f084f8003ad00013f000005e5800000e44333629444ccc9cf82f802ad000fd88889782f802ab110ff05ec42f3bd0057c17c01568007da00014ed18888d782f802ad000fb400029a400006267555da44665de0f65800000e5a000018d200029e000421c03694271554463bbc4421c782f802ad000fd88889782f802ab110fb1654320beda9c8741 (by decide +kernel)
theorem h14_7 : Good 17 9 P 8 14 t14_7 := growS level15 (certifyS [(220,0xcdba9876543210),(203,0xdbca9876543210),(186,0xdcab9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210)] 6 (merge b14_7_0 b14_7_1))
abbrev t14_8 : Nat := 0x81007f007f007f007f007f207e1f801f801f801f801f801f803f00
abbrev c14_8 := certify 9 P 8 14 t14_8 hosts15
def b14_8_0 := c14_8 10 0xfe037e0781c3103908390439007b003f02398005 0x184b780000000003d02f2fb6a37a7e6d7830732cfd3d012400170005c451d05a816fc10e70006ce9fcd4d247aca86421a2 (by decide +kernel)
theorem h14_8 : Good 17 9 P 8 14 t14_8 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(33,0xdcba9876543120),(203,0xdbca9876543210),(186,0xdcab9876543210)] 3 b14_8_0)
abbrev t14_9 : Nat := 0x87d087d3082007f007f007f087d378037803780378037800f003780
abbrev c14_9 := certify 9 P 8 14 t14_9 hosts15
def b14_9_0 := c14_9 10 0xfe03de0b21c3083504350077003f403502352009 0x88177a5fffffe0713952dda1f1d94adb83a167ea60092000bd545615d0a7e886e000650006d2d7cd4d2476ca86421a2 (by decide +kernel)
theorem h14_9 : Good 17 9 P 8 14 t14_9 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(32,0xdcba9876543012),(220,0xcdba9876543210),(169,0xdcb9a876543210)] 3 b14_9_0)
abbrev t14_10 : Nat := 0x7f007f0083007f007f007f087c378037803780378037803f003f00
abbrev c14_10 := certify 9 P 8 14 t14_10 hosts15
def b14_10_0 := c14_10 10 0x8c7df4fe03de0f21c30871047100f300770271200d 0x69907785778874d3ce1a0e21daaa22188ffef63d4713ddea1260443a009a0248002efcd00568c13417e000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h14_10 : Good 17 9 P 8 14 t14_10 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(220,0xcdba9876543210),(202,0xdabc9876543210),(169,0xdcb9a876543210)] 3 b14_10_0)
abbrev t14_11 : Nat := 0x87c087c3083007f007f007f087c378037803780378037800f000f00
abbrev c14_11 := certify 9 P 8 14 t14_11 hosts15
def b14_11_0 := c14_11 10 0x8c7df4fe034e0f21c30871047100f300770271200d 0x7ddfa21680000081ec676bd3fdc30eda260f37acfc7012c43a009a0248002efcd00568c13417e000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h14_11 : Good 17 9 P 8 14 t14_11 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(220,0xcdba9876543210),(199,0xd7ba98c6543210),(169,0xdcb9a876543210)] 3 b14_11_0)
abbrev t14_12 : Nat := 0x8f008f0187007f007f0878387007800780078037003e003e003e00
abbrev c14_12 := certify 9 P 8 14 t14_12 hosts15
def b14_12_0 := c14_12 29 0xde1f913ac09154ee81ae98fe03d8c3e1a3c1b3200519c108e101db400d48c521e34021c00501bb079b073b182d08cd086d019f024104c1023f083d0421 0x8265fc2120000000813fffec000000438f2bef000c14000000107803c41e40001be47d675ed3e6f456b2edff7700d59d12c0200270e31ff0011cfda00ae00b802fff96e833299c760730cf0ad0e42d4b7d3847000042ffeeeef107c843af984735b1ef873fe001386b06ff708fb8848835fc2012fe7804318fe2216f834029d421c16a0001180003e04690caea3 (by decide +kernel)
theorem h14_12 : Good 17 9 P 8 14 t14_12 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(33,0xdcba9876543120),(16,0xdcba9876543201),(220,0xcdba9876543210),(169,0xdcb9a876543210)] 2 b14_12_0)
abbrev t14_13 : Nat := 0x30b007f0087007f20742074087817801780178034801f003c003c00
abbrev c14_13 := certify 9 P 8 14 t14_13 hosts15
def b14_13_0 := c14_13 36 0xde1f8ff61291e570902954902162fe0391c3205c2f5021a19301cf10e1800510d150c5019f21e3802181d320110dab0d3b2005107512350ccf0d1f10cd105d0241023f103d04c104510c110631 0x8000000000000001f4487c2c000003c00fafe7089f7ffff8f8204fffb000000001e3cc71e3bdf132d0bf3dfb3c3ec41d9a5c66813b72e9d965caaf6f02bda9d683d98631db98921961e638238c0f31c39ff4409c7382f037e10f000deb3750e43fe148162c2280003ffffbbf83d00207c51ed02cc477f00053cb808403d1fd100be802bfb7c044023fef804fe02100c7f440278000006300260027456cc1788010686e7a1ba1780083e04690caea3 (by decide +kernel)
theorem h14_13 : Good 17 9 P 8 14 t14_13 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(152,0xdcba8976543210),(202,0xdabc9876543210)] 2 b14_13_0)
abbrev t14_14 : Nat := 0x117008f0187007f007f2868187007800780268017003e003e003e00
abbrev c14_14 := certify 9 P 8 14 t14_14 hosts15
def b14_14_0 := c14_14 21 0x868a80915b2afe03de1f18a1c1c3a19b09a1a17308e5200521e34021063b188d082d400d098d019f02410281 0x447fe448bbbc000ebb6e34954e6fbd1110795c77ab15442ef0f6743ce4b84ba6de0e04fef2cc8d12f9084886b9fee417ef1003707ffd47fc00451691283300ea4ae611c000108877f7350490e0e410e11fc03bc8377c63841abb80783106708433060ef0bf86f905a0468f0caa3 (by decide +kernel)
theorem h14_14 : Good 17 9 P 8 14 t14_14 := growS level15 (certifyS [(33,0xdcba9876543120),(16,0xdcba9876543201),(101,0xdcba9875643210),(169,0xdcb9a876543210),(0xdc8743,0xcdba9786534210)] 2 b14_14_0)
abbrev t14_15 : Nat := 0x28b008f0187007f20740878387007800780078035001e003c003c00
abbrev c14_15 := certify 9 P 8 14 t14_15 hosts15
def b14_15_0 := c14_15 25 0x81ae98fdc3fe03902162900728a19301cf400d10d1200550c581d34011201101bb073b10750441078f10cd0c1f101d019f02410421 0xb37cfc1f7ffee8b0814883080060011732835bea6fdefff44453effff0000000003cef320177d00ed2d21bf8658798e08f421a1b0e6815605aff340a7783f30371b71de4d11c0041f01c241fd7aa249b58b7c39e7ffe401efe20f000114e88f006a0800806613dbe17800011fef4c8318fe2216970ef05e04690caea3 (by decide +kernel)
theorem h14_15 : Good 17 9 P 8 14 t14_15 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xdb9832,0xbcda8976542310)] 2 b14_15_0)
abbrev t14_16 : Nat := 0x70b007f0087207420742074087817801780178030801f0038003800
abbrev c14_16 := certify 9 P 8 14 t14_16 hosts15
def b14_16_0 := c14_16 21 0x91e5705e0340090e2b4021a193019f21e3802181d30ceb200582250ccf200d04c104110241023f0c41800d 0x5bb72ea1585c9af5f0ae8c0a8674c70030773d042598631db9892595de63823f0a40b161140001ffffddfc1e8a3e286288fcc000003dffc2562622fdeed4ed1160000018bfbffc311fdd00bfa083b0026ffe900c72978a86a04bace86a3 (by decide +kernel)
theorem h14_16 : Good 17 9 P 8 14 t14_16 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201)] 2 b14_16_0)
abbrev t14_17 : Nat := 0xf38007f2087204720472047087817803080308030801f001f001f00
abbrev c14_17 := certify 9 P 8 14 t14_17 hosts15
def b14_17_0 := c14_17 10 0xde1f91be304061040d050101db839b811f00df0261 0xebdf7ff67d978aa481f1d9752a0f9be7df832c11c033ff0010bc3e3f89c624ab6339c1d8740f70d08f9f03017837f085e046cfaa8a3 (by decide +kernel)
theorem h14_17 : Good 17 9 P 8 14 t14_17 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(33,0xdcba9876543120),(16,0xdcba9876543201),(0xdcb6a29180,0xcd62107b543a98)] 2 b14_17_0)
abbrev t14_18 : Nat := 0x60b007f0187207420740878087817801780178031801e0038003800
abbrev c14_18 := certify 9 P 8 14 t14_18 hosts15
def b14_18_0 := c14_18 15 0xfe039e174015a19301cf40d181d320112005189f02210241078f40cd083f 0x2b9b572faf45daffb85000000072295eccbc12432c3cc7047a78e628723aa5da9e2380103e4758618423fee8ff0008effff0067ffcc02d1a43c41a8400403187f38062052709cea3 (by decide +kernel)
theorem h14_18 : Good 17 9 P 8 14 t14_18 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdba89732,0xbcd87a96542310)] 2 b14_18_0)
abbrev t14_19 : Nat := 0x20f020f0387007f38700878087807800780078035803c003c003c00
abbrev c14_19 := certify 9 P 8 14 t14_19 hosts15
def b14_19_0 := c14_19 12 0xf7c3fe03e1a321e301bb079b10cd102d0841019f02c10221 0xadddd140b2f12220fe75b972e3b919212f850fc17750892220ff8d5124d6cbbe1c8720800808ffb0025ffea016fe70043106fe10bf718705a04692caea3 (by decide +kernel)
theorem h14_19 : Good 17 9 P 8 14 t14_19 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(33,0xdcba9876543120),(16,0xdcba9876543201),(220,0xcdba9876543210),(135,0xdcba9786543210),(0xb9d8c7625140,0x879abdc2103654)] 2 b14_19_0)
abbrev t14_20 : Nat := 0x20d010b0087007f20721074087807800780078034802d001e003c00
abbrev c14_20 := certify 9 P 8 14 t14_20 hosts15
def b14_20_0 := c14_20 23 0x9029509021629027149028ae1e3f91e570de1ffe0303926890183a90294ec18b10c9200501bb81cb200902c1122d0261027f107d0631 0x7fff800000000007746aaf47f47b9154d03fffbffff0880001e5088999e6001755a7f3848808640007bc103fff6000a00000007d3bdc63de3fffc220836645077fffb99a1dc77938867fff88f1ec433bbcc0003b88eb0213a7cd2cefe41bf880007f188e3fc6817ae2f94cc4100c409d611c0081f6957e4331373d8ba11ff92cf14c47f201e01a8000015af06f05e04690caea3 (by decide +kernel)
theorem h14_20 : Good 17 9 P 8 14 t14_20 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdc9821,0xcdba8976543120),(0xcb8732,0xdbca9786542310)] 2 b14_20_0)
abbrev t14_21 : Nat := 0x21d010b0087007f20621074087807800780258034802d001e003c00
abbrev c14_21 := certify 9 P 8 14 t14_21 hosts15
def b14_21_0 := c14_21 37 0x90276a90271490276e902710902950902162613f6cfe038005619380111191c18b1189614f616310cd90c980312009038110d141d380510881487310711055024120112005022101b708770a1f101d0809 0x9dff9e003de001e79620061ffc21ffe27bfffe00007800001dd80007fffe2000007ff2adbff3ffd14d4f270911c00c002eb2d07700010000000000206cedba8bccb2add9c0873873c3900007c0081fe1bffa1a80183ef8838bc3d0ef0e0073f488790045377c6c43bcf110340ff43498307a3e02d0c784b45e488afde1e0c40001f68dc243340bbaa0dc00008dfffe001c80103e00225fa423f00000007e43b89c1bfe3d9c31114c0af42fae01120dc00008ffa51f0908a0492ce6aa3 (by decide +kernel)
theorem h14_21 : Good 17 9 P 8 14 t14_21 := growS level15 (certifyS [(101,0xdcba9875643210),(0xcb8732,0xdbca9786542310)] 1 b14_21_0)
abbrev t14_22 : Nat := 0x40d020b0187207210740878087807810781078131802a001c003870
abbrev c14_22 := certify 9 P 8 14 t14_22 hosts15
def b14_22_0 := c14_22 32 0xabe3291e4d291f5b091f3cafe070abed491ee18ffc3915c9c8f8f500a8b9291e5701e3f4009085148011e13161b06210a31e2050265a1a321ab21e3402180dbc0cb200902c108c10641 0x8000000000000001f400000000000000040ebb80f001ee74423da23f87ff08c5df1d4def0000affffff840c823a43a60003df0819719ffffffe4e887b7801f97c266de067bb3ba23c2d4485649fcc0fdbb9b4446ee7408d4e8796fff8ab79f60642edb861f7a977feece11e011de26204a024a881b6fd11687b02a0ef817ef06ac00025496ea10111fe0329543fc5cf5d03b5ba163da228783d9c390b81e5b911cc055801cfffe850d43b81e43700207c02f807f05a5dbc9e0423825ab06cea5 (by decide +kernel)
theorem h14_22 : Good 17 9 P 8 14 t14_22 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(135,0xdcba9786543210),(0xdca921,0xcdb9a876543120)] 2 b14_22_0)
abbrev t14_23 : Nat := 0x878007f2187007f007f0878087837803780378037801e001e001e00
abbrev c14_23 := certify 9 P 8 14 t14_23 hosts15
def b14_23_0 := c14_23 16 0x84bd2e74854cfe038c7e1291e570560f080d05789421e309e101f31865066f02610621201d 0x221f28821d4d58802060e57fd90819a9ac35a01a5e4c443c3a0f3c1f31db010e10040a3b1ea2b5d3a887efe80000067377e041712442c76fa047801043a96390c4707a770ee5ba4384424df5ffe19fd3bc4312f81511a436ca86421a2 (by decide +kernel)
theorem h14_23 : Good 17 9 P 8 14 t14_23 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(33,0xdcba9876543120),(16,0xdcba9876543201),(216,0x8cba9d76543210),(135,0xdcba9786543210),(202,0xdabc9876543210),(169,0xdcb9a876543210)] 3 b14_23_0)
abbrev t14_24 : Nat := 0x21e01190087007f20611066087807800780348034802d002d001e00
abbrev c14_24 := certify 9 P 8 14 t14_24 hosts15
def b14_24_0 := c14_24 11 0x90277c90277afe03c1870881483b1039022101bb027f0805 0x7fff80001e1e1e0770def03ffff0f0f1042ecedba8bd4d06bb5c1877168e5225b85dcd86e0000460040fe14ec219888340e888e80000560492ce6aa3 (by decide +kernel)
theorem h14_24 : Good 17 9 P 8 14 t14_24 := growS level15 (certifyS [(101,0xdcba9875643210),(67,0xdcba9876534210),(33,0xdcba9876543120),(0xc9d86453,0x89bacd74365210),(0xcb874231,0xdbca9786521430)] 2 b14_24_0)
abbrev t14_25 : Nat := 0x22a01190087007f20551066087807802580168034800f002d001e00
abbrev c14_25 := certify 9 P 8 14 t14_25 hosts15
def b14_25_0 := c14_25 20 0x9027049023ae9028ae9023a49027029023e4fe0361a3c15311511115030120112005013f00f7026102c1821f101d 0x3fffc00000000003bcf004f0000000003d8419841a02459be790a89281a6630c12d0247b5b848b0b4041e52d63ebc02801d6720c33b6ea2f3b41c6e70aeffffce10400c1ffffe80073024001c0402248e24548288ff958ebf845de003e0dc0df8418f01e4199ce0e400008c03a946cea4 (by decide +kernel)
theorem h14_25 : Good 17 9 P 8 14 t14_25 := growS level15 (certifyS [(0xdc985410,0xcdba8976453201),(0xcb874231,0xdbca9786521430)] 2 b14_25_0)
abbrev t14_26 : Nat := 0x48d028b0187207210740878387007810781078131002a001c003870
abbrev c14_26 := certify 9 P 8 14 t14_26 hosts15
def b14_26_0 := c14_26 20 0x4baece91f3ca91f5b091ee184baf70910764fdc391a118a40504610e078205021f024580dbc0cb200920c504c11c39 0x380000000f77ffc9e47fffffff0880039ec8f7800040000003a0dfffffffffffffa1ed1100232b5ddeed620eebb7caa5443968640f7798858fffe9089f448c21aa57c5c392fb5a3ca5cc452968e5f511e9110ef0edfeeb0ad0003b7da1a0a42387703c86e0040f9009a85f2e2c5be6125a7f510fe47530e6421a2 (by decide +kernel)
theorem h14_26 : Good 17 9 P 8 14 t14_26 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(112,0xdcba9806543217),(0xdca921,0xcdb9a876543120),(0xcb9832,0xdbca8976542310)] 2 b14_26_0)
abbrev t14_27 : Nat := 0x187060b0187107410742878287807830783078311842e0838703870
abbrev c14_27 := certify 9 P 8 14 t14_27 hosts15
def b14_27_0 := c14_27 72 0x71402881ab4a8be3468bf424253ce48c8de49149568c7d0a915a34253afe91e31a91f3f47c45ca8178088c7e3e7c465c5bd698158f2c3b670a7bac061505dab983e9234841580199a3264142651841a055a84520c56035ba0f3e2ba20126210a65e80568255e1b158ef42b4f28c1a3e1932080802ac122d181e309c130b89841d303c166c7c87c67c401cd06e140cd00f5163f1c3f0456ee04bda8602da00d284d08cd01ab7e054634222d02cde031 0x8000000000000001f4000000000000000fa0000000000000007d0000000000000003e8000000000000001f4000000000000000fb41cdc254cffac37fcbe323dab300543d8000000000000001f4000000000000000fa0000000000000007d83733837c0004cd0831a627fd3d7fb41c1fcca77527ff557305a0c474ceaf532cb9a77e010eefffe20036cacb32d43bbdf441f6a799a5788840783c984337c380007bbcfe868887f08000780207635da35a44ffd6bcba58285e778f85661f6057bef80f8087c3005c0845000240e1ef5efcef71157fe80487a7ab8e5877bc43c0c514230a07a52ae24a8456a60206369597e076b94b7556239497ea19bde3ffc04113f502b1981ab3c22d2000000f4294eba8e24cd82a15e923dd61d845a72d388ee8b7a867b77b986642fa88076800046310042dfab802bc00023b4b4016ebf50946081106a6a44640e700708e9a8a1486a565bd025f0f7085e28f28f877ffc000c482f9818ffe8005e4001dfc058033d6096a1a9ff6001981a21e19e8207419a9f9389a41b96ca865a2 (by decide +kernel)
theorem h14_27 : Good 17 9 P 8 14 t14_27 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(219,0xbcda9876543210),(101,0xdcba9875643210),(84,0xdcba9876453210)] 2 b14_27_0)
abbrev t14_28 : Nat := 0x87c087c3183007f007f087c087c378037803780378037800e000e00
abbrev c14_28 := certify 9 P 8 14 t14_28 hosts15
def b14_28_0 := c14_28 7 0x56034e03460700f300770631180d 0x7ff804a1c21c2d561ae3da44b4609a0bc44386f7e24962bfd1a41b9530e21a2 (by decide +kernel)
theorem h14_28 : Good 17 9 P 8 14 t14_28 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(220,0xcdba9876543210),(200,0xd8ba9c76543210),(16,0xdcba9876543201),(135,0xdcba9786543210)] 3 b14_28_0)
abbrev t14_29 : Nat := 0x70b070b0087307430743074087807830783078330840f0838703870
abbrev c14_29 := certify 9 P 8 14 t14_29 hosts15
def b14_29_0 := c14_29 32 0x865708817a0086f0ce86f2b48c5aa8e3138cac3c4265406d0abedc054610446504c52c45243506712b4f28a193e1a30ae0a881d303c121e305c101cd0cd100f52235244d441dc40d018952 0xccf34b15303ab0dea66daa38651802a207ffffffffe3e00007fd50ccc390ef9294f2328795323b8d8fa2c39700e0b601fda7d8478000235c0eafae8927a52417aca514e688f8000467879a001077f106b0ee4d0019808b739954d845dac182b8e0c3e83b09c5d49711c4afa7a0ef00008fa43bc2f800023375f6e1ada8d5503966ae05240fc3644127e48fd5c4479e1150bf6906486a98a1b8660e731d44a3 (by decide +kernel)
theorem h14_29 : Good 17 9 P 8 14 t14_29 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(220,0xcdba9876543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xa69584b372d1c0,0x1036542a98b7dc)] 2 b14_29_0)
abbrev t14_30 : Nat := 0xf070b0087107410741074087807830783078330802f0038703870
abbrev c14_30 := certify 9 P 8 14 t14_30 hosts15
def b14_30_0 := c14_30 30 0x91e57091c32091b24091e4dc0c41ba0b9a0f382f1a2bac0f9e033c23200922010c11802104c5045521b361931b18781048b041d325e84021e302e14265023f402d024d 0x6aac4797a5765f6740d54ee1a56a264264ff077ffff780017f8205bd96c7b4059bc9f7f68a797da22fd640970101f59f30483b089817e611efeffe0cfff80418c950c05edd9f530e77fe55e1cf310754b0328b0476a356c5883509b6cac23870545166b9a8470c12e16a5007695190ac35f305bff7c00c429397f30479c56486709200008400004a06f09524a3 (by decide +kernel)
theorem h14_30 : Good 17 9 P 8 14 t14_30 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201)] 2 b14_30_0)
abbrev t14_31 : Nat := 0x1b070b0087107410741074087807830783278030840f0838603860
abbrev c14_31 := certify 9 P 8 14 t14_31 hosts15
def b14_31_0 := c14_31 47 0x91c1548657aa91b07a91e3b691e31a91e3aa91e3bc41ff42a5402dba23ba0bb82b9a0f382fac0f4c219e035c010e810c850c413c231c810c112009800922010d810e2b8021058504c5a1930ae0a821d381d3a1c303a50c510641126f02cd0271068d043102bd 0x925e1ef3971be003d99b6889544928f4010e0000000000000003ff00000100efff039bf3fff80087800dfb80c0003fbb8840f7edcb637a62dfe4fbff7ff4f9008fc4587803daa414aa911c0078148009fd240970101f0dffe3f811f409902f4bb6683300107f409942f7fbe0520345017fcff80b600c10fe3fe0b48b0a05be1fc0a5b37aae1cd7ef3ec397dd6d0339e6212a9605d1588e6026057ab1f7b1823b220da5007648f02a0eff801f9fe3803352f848efc4b5e04ba0df6c1bc21cc74281580103ea6090a600001481883e06e528b0a3 (by decide +kernel)
theorem h14_31 : Good 17 9 P 8 14 t14_31 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 2 b14_31_0)
abbrev t14_32 : Nat := 0x1f070b0087107410741074087807830783278030802f0038603860
abbrev c14_32 := certify 9 P 8 14 t14_32 hosts15
def b14_32_0 := c14_32 38 0x8657aa91c15491e39881ad9c91e570ba23ba0b9a0fac0f4c219e030e810c413c231c812009800922010d810e2b8021058504c503a121b31b189c619341df42a1187b0c8506a5185f02410411023f402d028d 0x60000000000000007f508fea221de68c7821ffffffbc0000067edc3000120ee2103ebb72d8fbe3425686fe003c0a7eb204a1bfffff823e813205e976cd067a24cc1798cd205ff3fe02d8030431f42417f87f0296cdeab8735fbcfb0e5f75b40ce79884aa5817456239809815ea3e721a88e159fc21bf034fa884a2cf73183124270016804738bce1e0ffc87f0807a022013feb7007008f87f08066d304857e841d0023802606e528b0a3 (by decide +kernel)
theorem h14_32 : Good 17 9 P 8 14 t14_32 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 2 b14_32_0)
abbrev t14_33 : Nat := 0x3b070b0087107410741074087807832780278030840f0838403840
abbrev c14_33 := certify 9 P 8 14 t14_33 hosts15
def b14_33_0 := c14_33 45 0x8653dec3df91bd8891c29091a16091e58291dff08cb0e091e4f2e3d3ba23ba0b9a0f1a2bac0f9e030f010c413c231d01800922011e2380210545036560f7400d402101f318eb20050d050725033504c10ccf126f02c1070d064104310271032d0c11 0x507bd110df342400fa5f085dde510fb80205ffffffffc4000007f67e839c369a9ff7883da5baec50f101688837f38400084fbbfc1022e3c2661d7b9dba7df6787b337d88c4cd0276e5b1b52874423e0429d986ad12c007814fd6409567e8160ec22605f9847bfbff833a24cc168c669031f9ff016c01421cdc0f0bdb37aae1cf00074039003d4b15e99c47eb40d66711fb888d1f88a31fead0e4854b2b07bbffb803518a6621e093cc3f8403d40000033011009d8017f92e008011c50fd100ee9c5ec0ce3a140aed82c27ff0009c020014f41074b3ce40cf7806806a0470af28a3 (by decide +kernel)
theorem h14_33 : Good 17 9 P 8 14 t14_33 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 2 b14_33_0)
abbrev t14_34 : Nat := 0x3f070b0087107410741074087807832780278030802f0038403840
abbrev c14_34 := certify 9 P 8 14 t14_34 hosts15
def b14_34_0 := c14_34 26 0x8653de91c29091e570ba23ba0b1a2b9e033c231d0180092201802160d320f3419f0541402101f3200503250ccf04c104110241023f0c41 0x8000000000780001f6c487d110f1742c010a7b758c7e10410b4385001e052b472bd07612100fc823fff008318028439b81e17b66f55c39e000f007220631db2097f0c0fee97ee807fbd804400456a595833fdffdc01e91c0c54408e69d1a067fb058b9823bfdffe198fee805fd041d801351d2b0620690b524a3 (by decide +kernel)
theorem h14_34 : Good 17 9 P 8 14 t14_34 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 2 b14_34_0)
abbrev t14_35 : Nat := 0x7b070b0087107410741074087827802780278030840f0838003800
abbrev c14_35 := certify 9 P 8 14 t14_35 hosts15
def b14_35_0 := c14_35 17 0x91c29091e582220161b3619b21e341d340210ceb20050ccf200d04c10261c00d027f0451 0x6800011112eefec010addb96c823847f75f85992bb676893c260250eb0de1011fff7f85afac75c0e464830ad024f3000000f7f74000004780000062fefff0c5d3e140ce291ee0cc3378906b00000560470ce8aa3 (by decide +kernel)
theorem h14_35 : Good 17 9 P 8 14 t14_35 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xdca6958472,0xcdb6542a983710)] 2 b14_35_0)
abbrev t14_36 : Nat := 0xf060b0187107410740878087807830783078331802e0038703870
abbrev c14_36 := certify 9 P 8 14 t14_36 hosts15
def b14_36_0 := c14_36 56 0x7c57108bf4248c8de491e32c91ee2491f5b691f3d091f5bc91f3d68c8dd87c460091ee1effc391e570613e8e5bd69891b22e7c465c3b670a064162456055604d2251220d26050a316a05a205ce0f9e1b5e1b80156e01158ef40ac5026541b35126f461935bec7820c57197d841d303c125e8400578e882c582d1201d041284c00d023f024d80cde031 0x60000000000000007f0000000000000001fe0000000000000007f8000000000000001ff1d3f003b7fba7c4a0d6d730cd3ef29a8774e673555b5c6b473e8037fffffc080001f47eaaa219e98dc51edbe3bffb13b059eca0cc3c3dd8dfffc1f27f7551629dffeac8c7b19a57f8182660842831a3fe52443bfe221fd246acd1532cd9a77ef30cb50ef05b107b06879a9a887e1353eefffbcffff14335fcca792a2f8abb9381000703873fbc140004500007cafacfc87a9d53c14045a6565c3322dd107f11f616b560ee666ee2010c5e25b7d88a8fbbbc35a06202be000201ad9e3ce439190e16e1eb3e0a8ca88ecf5b358769d36d99c4507b38521be21e1b87fc3f3488f18898562c7f870769ab1c2dc013a52a42b0c14c16f8c6ad83945ba30bc3998dd1c12f4861286b0ede486697e78035400a8bc49e41d9878bc9241b96ca865a2 (by decide +kernel)
theorem h14_36 : Good 17 9 P 8 14 t14_36 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcba89732,0xdbc87a96542310)] 2 b14_36_0)
abbrev t14_37 : Nat := 0x17060b0187107410740878087807830783278011842e0838603860
abbrev c14_37 := certify 9 P 8 14 t14_37 hosts15
def b14_37_0 := c14_37 79 0x7487688124a491498c914a2c915524914a1a915a34915b3084bede915ad0915ad6914a2691eda091f37c253ba091f352915a8e915b2a55e48a47df236e4e91f37691b0862535ee23689c8f8de0613fd2613f305bd7dc5bd73a51074e4637747c465ce793f9838134b048a106c1402d389148616e92c25821ba0f02219a232005188518c1ce0f961f9e1b5e1b480d0b850ac54a45199181e37c67c45127f0c1c309c13b8818099501b548c540b504be3818510a9d0a5108cd424d0e8d038d0831098de071 0x8000000000000001f5000000000000000408000000000000000fe0000000000000003fa6c1ea03bda3d1d8ff27c2bf884b85c51e40000000000000007f0b0798ffff8f4673ef4f867000070b993d8000000000000001f4d4007c2fb3afc49eccaffe0f413140ee7f0000000000000001fe8d25e0010040b39edcb687ffbfefd327766695bdda599ea1d03c00080003bff80e6abad4744b4542cca04bbbc87780003c00fb0f5d3ffa01dc003bc0945fffd9f2ba719fc5cfffe306a33a80c11e739040eaf0ffa9caca50cc9385b50773e4e699562cd63206801ffffeeff9801effac2444441583787f7d5e000027ea21bcc5334d1328d31277df788800168019e596dda5dde1c220fb3cc4d4d442c81a9e7e732c8be6ba300cc08777ef7f08e94000003d74226b20fd1f340c00471b167570ff878377b88a9d683481faf1b029c427c0333d499a9c22aa3bbab0f7ffc805aa99a290e6004d5a398e9c477730024022e253b05e1e91e435a06202b61da000ddcdfd9e504700107f58c0600ed351fb2d88b23e08b077c026418085a003a03008624084a489178673faee03507921db511e803a5a9e248118005008e09e1a066ca54b0c4000027407f4433a1de8e0df7c80c83716f017073487f4835c006016977cc0d241b96ca865a2 (by decide +kernel)
theorem h14_37 : Good 17 9 P 8 14 t14_37 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(0xc4d38170,0x34ba91065cd287)] 1 b14_37_0)
abbrev t14_38 : Nat := 0x1d060b0187107410740878087807830783278231802e0018703860
abbrev c14_38 := certify 9 P 8 14 t14_38 hosts15
def b14_38_0 := c14_38 55 0x308ef08a26d2914a2c2ffadc3094a22dfa4e91f47291b08891b08c2aa3fc30616091f5b491f3d091eec0ffc391ee1e60a286614d5c613c4cc7d3268106c12405388538892409182f200da885868580116e011e1796070e850b890789960b35fe940e890221838582c50b850ac541b3619321891b810785023f028d0249818d80cd 0x3c941bc11def62147d8000000000000001fc80007877b800001ed16de25d01309dec7f0e253ffce48c2e5a837fffffffe800000f3bbbcee21b51bc8c7da612b3c3d3b1c121fc0008f7ffb000781efa5bcb38082c881ce9494679967978fc40b07bfffe7dc3750ef03ff36f2d74b5e8f72b3fffffffc4cd3bfc89f426cab4b05c41a74a90d652d2ad7481df9ececf0703e353effeb3bc69fff87be81ac6398d61b3f41cf0267aef720126500a900ef10133cfc47812ebf85f7c23a9607819f1cbf01992d69cc0f75198241c9010ee90117873f02f9875b7073f449858762e960c1b9fea11abd8941008e5640e0674bfcc0c7ffe185a06a0faf4a0a19b17c41b0f40041ffff77f8720020face56d421143e7d7c375015e16d94a96c3936f81f7211c1991da7e12c802a0078ba49c41d800804e05a906aea3 (by decide +kernel)
theorem h14_38 : Good 17 9 P 8 14 t14_38 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(101,0xdcba9875643210),(0xcba89732,0xdbc87a96542310)] 1 b14_38_0)
abbrev t14_39 : Nat := 0x87c087c3383007f087c087c087c378037803780378037800c000c00
abbrev c14_39 := certify 9 P 8 14 t14_39 hosts15
def b14_39_0 := c14_39 12 0x1e030e0b0e0701e300eb00e700f3007b007706610631100d 0x30816c17fff0094449abf6a12c60aa0afff804a21773ecc239b05505fffc02510871bdf8921c00001b962bfd1a41b9530e21a2 (by decide +kernel)
theorem h14_39 : Good 17 9 P 8 14 t14_39 := growS level15 (certifyS [(220,0xcdba9876543210),(201,0xd9bac876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(67,0xdcba9876534210)] 3 b14_39_0)
abbrev t14_40 : Nat := 0x37060b0187107410740878087807832780278011842e0838403840
abbrev c14_40 := certify 9 P 8 14 t14_40 hosts15
def b14_40_0 := c14_40 83 0x748768810dde1fbf348113908124a484bede9145c091465091566891570a915764915c0c60a3cc914b62810e6e91570491130e91ebba809c8640cdbc55e48aff13409a8c8f8eba915c6691f18891b1c291ebe4e7d391ebde6142fce9e338ef46df59013e278005220102219a23982720059841ca41ce0f5e1b58054f01881186510955190560f7400d2b4b044021000b6001f380d1201189411941835107414a450b45410548150b15163f1c3f0ecf04bda80a5108c102c1070d0e411a410831094d1811091d 0x20000000000000007d0000000000000003e8000000000000001f4000000000000000fa0000000000000007d8000000000000001fc000000000000000fa0000000000000007d0000000000000003e8000000000000000fe80000000003c000106150000edefebf127d20001e1dfee00007b658f205907aaf773e80ff4b53bbbb0003dfd42ceefd0e4000effa0d111500b1003bc21b06651557e0079382dcf33cba33b39ff734cbffeb6006772da1ffef0bf4c9dd40003b7c72fc49cc7ffffffffb80001ed0e2570ff9e11ade40d7a884ece110d3ec819fc5d0003d06a33a8081af6720be66b9f71c4b9a64378ae527f827c1dd83fffe20083efbcd5606f5e53bd0382fa1063cb87a963060c62e02c45fe040041eaf3ec8ecc498b6ba53a2280000006ef15976077a3bcab0e7ffc805aa999f90e6008e0098c49539588fe64ef6304554e0ee1af4bf3c86ef8638a0e673ad860ef69ed1c37159ff2a3092a25797c3dd94d59c2228c7fab439538054c3bde4a81873bcbefc359e4212801e0044237ffc004758e682b1fa9c560fd55aa0acb1669de20c5f7a819faa7087e08e934b34c3d8003c033e59f6c2222f0f7085e9150f0661fdb8087797fad86680fe8867dfc1fc1b880f8106f01fb801b83807831df20e20df7f9805ad96e186600260472aec8a3 (by decide +kernel)
theorem h14_40 : Good 17 9 P 8 14 t14_40 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 1 b14_40_0)
abbrev t14_41 : Nat := 0x490e381187104710470878087827801187118731860e380e382e30
abbrev c14_41 := certify 9 P 8 14 t14_41 hosts15
def b14_41_0 := c14_41 27 0x2ffc2030940030a504613baa60a43260a4360259824d39a3026106415e13ce07180522c1404b0831e660815940d9c41b20ed402086c0411f02d9841f00dd8239 0x8000000000000000817fda98e6ff21d961fe88fa615d36bf004a0c12aaac4d522169a90a552ad7d99e754d6c31674c33933c58e0428402711ab9a3b092dec6d578455262348e11e67970f708b51e02035878fb301ec94b7564849fdf7a16f7450681dc9b4ce77c498ff380629cfed0661deb42de41a02ba3c3883329e53083ba0dc9303b0c04216bfdf09421a78cf0a4 (by decide +kernel)
theorem h14_41 : Good 17 9 P 8 14 t14_41 := growS level15 (certifyS [(181,0xdc5a9876b43210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(135,0xdcba9786543210),(194,0xd2ba9876543c10),(33,0xdcba9876543120),(0xcba897524130,0xdbc87a96210543)] 2 b14_41_0)
abbrev t14_42 : Nat := 0x3d060b0187107410740878087807832782278231802e0018703840
abbrev c14_42 := certify 9 P 8 14 t14_42 hosts15
def b14_42_0 := c14_42 43 0x914b6e91182c91f5b491afe88a26d291b1ce91f3ce91f00491f0a6ffc391ee1e60a3ca614ea0613d9047d7240539092409182f200da845864580116e011e171e419607960b35fe940221834582c50b450ac1070528c540f325dcf060d3023f0249814d80cd 0x39b07a7fff86f4763fee7f0b0000d417148183ce803b4f73ec69fffd32619c0056400fa0166cf31fff4c007dd3fffffffffb834103013150d6b9569e8f60166f30dff1b4007d991fffffffdee69df6417a136599d82e20d3a5486b29a556ba40efcf67678039f1a9f7ff59de34fffc3df40d631cc6d693d992781cd99696f892ebf65f8223ab607819f1cbf01992d69cc0f75198261c9010ee90117873ec2f9875b7073f4498587680000035dd2c18335830fffd11fffe185abda9d066c5f10703d00007fffde001c80003fa1735cb445ab47744222ebc30a01d83394306e177d02d0ee04de0c4b400a8bc49c41d801e05a906aea3 (by decide +kernel)
theorem h14_42 : Good 17 9 P 8 14 t14_42 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(84,0xdcba9876453210),(0xcba89732,0xdbc87a96542310)] 1 b14_42_0)
abbrev t14_43 : Nat := 0x3f060b0187107410740878087807832780278031802e0038403840
abbrev c14_43 := certify 9 P 8 14 t14_43 hosts15
def b14_43_0 := c14_43 21 0xff0391eb9c91eb96614ea06142fc27019e2bce0f5e1b801560d380d101f3201120050221024106cf814d80cd083f 0x8d7fdde722a69bd1f7d1035dfa0de2414a0f19f35581b8c94ef40a500000004b00003de0be841d842de218c1e690100188e1f5a20f11255383b86bc00040359d2f65ce8920000f8ebed9c608f00448e05e95c47fe31fde011fff9805a3887c835fffe016801e07f38066052709cea3 (by decide +kernel)
theorem h14_43 : Good 17 9 P 8 14 t14_43 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(0xcba89732,0xdbc87a96542310)] 1 b14_43_0)
abbrev t14_44 : Nat := 0x10f070b0187107410743870087807830783078330802e0038703870
abbrev c14_44 := certify 9 P 8 14 t14_44 hosts15
def b14_44_0 := c14_44 26 0xfbc390e5388f28c6917eec90f618184108550e0b0c2b3b88181b18781048b041d325e84021e322250265381501ab6c800d060f200d042f003f004d1a31 0x2553b87a4a8980993ff20fcfffe20031fff0de030002e003dfbb4facb888712ce8110238d5dbe964d6be92a48a14849d6d4aaee22f00000039642928320922dcfb50761825c2d4a00ed2a321586be60b47e4440c424f0e710b41023e40447f68058ec22fff1000d6fbc84bbf22870e6ebc84affd00568001d67adc9e243530e6421a2 (by decide +kernel)
theorem h14_44 : Good 17 9 P 8 14 t14_44 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(129,0xdcba9176543280),(16,0xdcba9876543201)] 2 b14_44_0)
abbrev t14_45 : Nat := 0x77060b0187107410740878087827802780278011842e0838003800
abbrev c14_45 := certify 9 P 8 14 t14_45 hosts15
def b14_45_0 := c14_45 28 0x915c0cfe1391e624800502219a23982b5e1761b3619b80d121e381c141d3402101f320112005400518410641198f023110bf06cf083108c10851 0x7ef184cd33641003c808bc0428000000010eb95b72f2785a38038530cdf2e1efff900b6a66be43709e06a6f092292ffb4612784c04a1c1e1ed023a1cea80d40001ffddfe16beb1d7039dffdc01ac0112040bb2b893ffc0800845fb1dc7dc2280f8105ffdefe0c62fff00cd43a250cc9e3fd0cc101c00cf7f2005ad8f890660472ce8aa3 (by decide +kernel)
theorem h14_45 : Good 17 9 P 8 14 t14_45 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(135,0xdcba9786543210),(169,0xdcb9a876543210)] 2 b14_45_0)
abbrev t14_46 : Nat := 0x7d060b0187107410740878087827822782278231802e0018703800
abbrev c14_46 := certify 9 P 8 14 t14_46 hosts15
def b14_46_0 := c14_46 24 0xffc391f3ce91f5b491ee1c24052409182f200d80116e011e179607960b35fe94022182c50ac141b341d360d30641023f024980cd 0x78bf4aa55f21dbeba0fffffffffcfb8001ef7e035dfa10e6c14a0d72b6e5e552c32c7f0aeca1bffa23f1cbf01992d69cc0f49ebebcf08b30eb6e0e7e8930b0ec5d2c18375830fffd11fffe185abda9d066c5f50703dffff80072d57aa680450d9ec5d811ee015401c90f72e8288f1992da7e125002a2f127907605a906aea3 (by decide +kernel)
theorem h14_46 : Good 17 9 P 8 14 t14_46 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xcba89732,0xdbc87a96542310)] 2 b14_46_0)
abbrev t14_47 : Nat := 0x918070b2087107410743064087807830783268330840f0818701870
abbrev c14_47 := certify 9 P 8 14 t14_47 hosts15
def b14_47_0 := c14_47 24 0x2ffae091c15490f596918f56e3d39e033c2318411e230a45098504c5960b0e85e1b30811082f088d084d0411028d02218021018d 0xf903491348901333a159221d865660a57aa0ffffff5e000000c07f9ec4a6f26593a887b1ecde434b9d22e70e1c3a7feff0478038435b4d9a077e24471e0876024ff0e698c0b8088a2670de1423e14040407e8c58733c455526cebc04bd2260524001d0005e5307286a0036001baf583c31bf7fec33b21cf987207b2d14aa3 (by decide +kernel)
theorem h14_47 : Good 17 9 P 8 14 t14_47 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(0x87c4d3b2a190,0x342107865cdba9)] 1 b14_47_0)
abbrev t14_48 : Nat := 0x119070b0087107410743064087807830783268230840f0818703860
abbrev c14_48 := certify 9 P 8 14 t14_48 hosts15
def b14_48_0 := c14_48 79 0x915ad6914a2c91279060a2868bf2e091c15691b0ac8f8d84915ad09116ec915ad29149f89149f691b0769149f29116b6f9a358814c81bc031aa11a278021b80b220118891a85162b08493c231c81184184011e070a414a850a954aa10ba148a9098948a5098508c520091e0b9a0b18110c110a2f1a2b0e890831089d9885a00544a9058904c9246704852845043146890699821f400d028d2b4f28a19321d30f8181d3a1c338858815888d063f0249 0x12f0039d00dec81bc800077ffb800001ec082b989b5f598e640deffdb2014f2035c92eb02bd2eb4d4792f0039d00dec81bc7fffffffb800001eca342c9e5a2b5a35d0a4001a3ffdc00000f704fff737e4d8c0e6d4482b35ec339e5943a0001e1df5fe02079affff0f005010003e86202313bfc108bf41feffd1ffc6ba81b689cb328b072fe2ec0d83fbfc804900107e1b25e6688a801803076c62b286601e0fe27d3a06e00c0f8098be13833e85bacbc4319f26bea22fcff80b600c1080f9b81a17feff00b68f40160eca8b89703fc00c23c8c4bfe883000046ffd000077000047fe7c003580002300107d8c252843ffc8c2365a530bc02c1f3fffec3372f303872fd0046703005700780a65d09e10eec1cda00ec2d7f2687b3ffc5a5445800023301302bf57d6a1a9000094f0f340020b7e27161dea98e374117204c0aff8b7b70ec00010e00011b5ad09cf1176b060aff083b6841140e5c15e2c1cff003f4c82123e127fac8bb4447d6a60526532fe0e5000005a0e694512a3 (by decide +kernel)
theorem h14_48 : Good 17 9 P 8 14 t14_48 := growS level15 (certifyS [(169,0xdcb9a876543210),(101,0xdcba9875643210)] 1 b14_48_0)
abbrev t14_49 : Nat := 0x68b068b0187307430740878387007830783078331040e0838703870
abbrev c14_49 := certify 9 P 8 14 t14_49 hosts15
def b14_49_0 := c14_49 34 0x4915188bf23e8bf42491c1008cce6858413e230a69e23845381518552c154c450cc501bc90162be1a34cc105c187378c21e309c101cd2435284d085d484d008908122f01f00c01895204cd007d1c31 0x2700000016000000843b8aa4bb56a93e7568100cb310d28b96d4d023254c85d9172125dc39d9fcebb449714f23f222c5d000b6254017f047fffffe83b00607ff00f10cfc486e8788b800047c3a0af50450980c16c3442fc7114204fe6b4477f4d5903bf412a16f005a0b500008cddfdb86a446e2b93127e03c8b48478701a0627105e067b35678351d972c1aaa80215d3ffe019ec8d038392d86c2b67edc9a243530e6421a2 (by decide +kernel)
theorem h14_49 : Good 17 9 P 8 14 t14_49 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(220,0xcdba9876543210),(169,0xdcb9a876543210),(113,0xdcba9816543270),(16,0xdcba9876543201),(0xdac9b876325140,0xa98dcb67102354)] 2 b14_49_0)
abbrev t14_50 : Nat := 0x938070b2087107410743044087807832683268330840f0818701870
abbrev c14_50 := certify 9 P 8 14 t14_50 hosts15
def b14_50_0 := c14_50 42 0x9123c890f596918f561fb3cee3d391bd881de67ee1f34b01490539e39e035c012201162b3c23184184011a0b182b200519050a45054500c5960b58054c0545f364f32b7e440811082f090d084d0411821f400d02218021062f024d 0x39ff0de00a2e18327de9069136910b265842a5077c9e8d32796341d1971aa59d5b79b1f6c3e1dcc9bff919cfaaf64d605552b154f7e000000020000007d1c6756cc3a677f13e1effeffa010f2a749074474b67868422800021a005ff0dffffcf8010c680033e88b007087370342fc03130d043d826053e0884503db79bb03371247187359e0b0004500007c4ce1bc2847bb709f80fff0804b6624af9e23a5742219f0000001d87a788bbe25e9130290000e8001994c1ca1aff8b000d400010b1183c31bf7fec33da78052a58f8560e694512a3 (by decide +kernel)
theorem h14_50 : Good 17 9 P 8 14 t14_50 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 1 b14_50_0)
abbrev t14_51 : Nat := 0x978070b2087107410743084097826832683268330840f0818701870
abbrev c14_51 := certify 9 P 8 14 t14_51 hosts15
def b14_51_0 := c14_51 36 0x84585a90f59679deeac3df918f561de67e1fb3ce3d835841486158212221a201962b1a0b5805200518454c251da318c100c54a45659345b31b7efc61c3007d120f862f442d480d0811082f084d0621 0x4000000000000000fbf7e3000d40004b12852a0a331333ff21bc833d6519b31801266502357f5853a0004cf085fe49e516288767788352a0ef3e29143c270200ffe00086bf0f8903d30fb02b4287d28c22d99d7181dff9ff00021f6dc4ab4117f8010007bb14c0a70006c27fd0007b1778d8784520c48c8723ab26b03d279786d011da1c839108a7c180561c4dd29423beaa11874bb3c188f2d8d8c8d1259da2606a000000c7136d02f4000ee9130294000efb28fa06e0f5b0526a3 (by decide +kernel)
theorem h14_51 : Good 17 9 P 8 14 t14_51 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(131,0xdcba9376548210),(169,0xdcb9a876543210),(16,0xdcba9876543201),(215,0x7cba98d6543210)] 2 b14_51_0)
abbrev t14_52 : Nat := 0x783070b0087307430743074287807830783078310840f0838703870
abbrev c14_52 := certify 9 P 8 14 t14_52 hosts15
def b14_52_0 := c14_52 20 0x86f0cee123e1131a2b1e0b0546101c2704c544c10cc122c141c321c301e305c101d304f102e500cd6031 0x23c8ead988ea6cd9dc387ff7f86ed7abf85b1242593ffe847fff2c16df2011aca5151e88ee4829ecc12400580037fb202168940b681deff1097ff800ae0006c27bc2707b995c3bf56e7033800023195ff22764bb96ca865a2 (by decide +kernel)
theorem h14_52 : Good 17 9 P 8 14 t14_52 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(214,0x6cba987d543210),(101,0xdcba9875643210),(84,0xdcba9876453210)] 2 b14_52_0)
abbrev t14_53 : Nat := 0x95060b0187107410740878286807830783270211842e0818703860
abbrev c14_53 := certify 9 P 8 14 t14_53 hosts15
def b14_53_0 := c14_53 120 0x74876884bede914a28912800915a34915ad6300b869116ea915c12915c1826710c91c10091b08c2e3e342aa39091c19c8f7cdc9127ee236e4e47df91b0869116d8253ba02fd880914a1691eee48f8ec6915b2c614d1691f3f491f49691f4ba30724091afea81891e60b47467d72535ee55e48a5c80a0614e3455e2a48f7cd691c1a291bbf0613f305bd73a51074e4637748f8de0613fd223689c28d63e8f8dda8178085bd7dcf98399ab40a9c06944a105a118c13891289948616e8b2a5821a03902219c233a813a411a919c0720051885940f09850ca5098908c90523e09c0b284908312a89882f088d88491851043104ad0cc50c61078548491e5748452b4f28c1a319911b817c67c45127f0c1c309c105c101c901b901b548a5842504cd058d404d046900791849e071 0x60000000000000007f8000000000000001fc800077ffb800001edbfffc4002400000fa0000000000000007d0000000000000003e90000efff7000003db7fff88004800001f4000000000000000fb0f2898ffaffc8e43ff0d76700500371c3df00000f00f0000398ffffffff7000003dfff478000ffec01d410170f106102803c8ffffffff7000003d9837977b817a77c1f545d7dbba98a6e20fa694d5fc2ff12401e45aea80f303b70077a62eb3078941f1f3effe94bfff4015c0ef127317e7d8cefd1e7b08d042703d0bb9eda74ff9378b7604020c90b8000c7799fb7a0dffc37bffe3804c0fbffc840003ffb40e69d3fffce0df81227d0000000000000003eb0700098f8f4f673d8fbf1bb0651f6e5681b8b8553d1856c72d02b9abc3cfe4647f3bed827bb51f5f5090fecf121de0000f003ba7f69ba7bc42cb879f45641388776a90f3c3c87780003c3ce7cbbb7887fffc3c4f6fe02000000f00003fa967a8774c57f58a811fffffffee000007b1578002a60bd9c2903eb89d0f7f773d37106924566899966cd3befbc44000b400cf2cb6ed2eef0e1107db33f0001ea305ce3efffbffffc7ff00079602ffd1ae823e14f202220016ffe1ee47d33f500cde2e88083ef24379ab3c90f6f3dc056431a63c62491f46e318de38b215befbfbe2562087a3badc0e40400272d7212073000047c7cb2e1e23a7c78b43900807d3acc6703fde2e05380500067210862a1f903fe644115f3008ed7b6c2f01c3dd9221c80e93b0d5f6a10c00011fff17f4021d3d2ec8211569b3ac1c89670b60f5907b0adcb3c95c3fbea182b00ac283307f0a48725d94bd0769cc60d0e480004bb06b0a7c8ff6287bb725eb4c4551c5b3873da23e2877eeeff107781ec64f845fff8e601ead7d66c393c368143b59ccf76422cd82a15881f7a06f7001000e5af811c1c9060216800e80c021eff805378440561de1e01b8002e2e1bffc42386819fbac25d4b52831e8170062cbf6803538090033fa4009d52694e1c9f4c7dbe41b96ca865a2 (by decide +kernel)
theorem h14_53 : Good 17 9 P 8 14 t14_53 := growS level15 (certifyS [(169,0xdcb9a876543210),(101,0xdcba9875643210),(0xc4d380,0x34ba90765cd218)] 1 b14_53_0)
abbrev t14_54 : Nat := 0x4f0e381187104710470878087827801187118731802e302e302e30
abbrev c14_54 := certify 9 P 8 14 t14_54 hosts15
def b14_54_0 := c14_54 62 0x1fc4447c492c8f8f64205c2491e89681b0ea91e89060b54691e87e56749c55daa0540d8456746684b4bede1f55dad6868210b68348c142c5c82539a33e83ba23026106215a4106411945594189255805ca458a251a25c1c16df74cb0c322c10f0f18404b080b74e021e320c509c590e331e66081c580cdc065084d453b073b471b40cd980d105a7820ed44411f181d881d9921 0x198a5333760002c0103b90a198445ffd2ce85842466ca8cd37553ef16ae22d08ed11248186c443cda349cb93e8010000b28057b01f516b00ce24e1bdc450a370e380b83334443fe6555fb316ee626681412543b404cc5449ffb8080007ff4000eb887f77ff8010000f7a4044861ffb77a75969d5610f99b6f2d026bfcbe873ff99787d0ef20e001ffe0003ea0f1f16df7b3396efc83e5803d9363333311fdf03f61cae886886115b81f47608a9cb40c35a7dbc2b2c659dc1ea47f63d008e00004606cd3035bf065887205026ea1fbaa482a4115be0023404715d22a03b80004375f5fee023c49f1306e61fd82d00607cb3e205b43fc8561c01d67c31033000c12c2ce9b06eebf4e807627f40a6273a14c09e01583356e3488e005780076287cb2ed1276e30270e00e825a163188e2cda4d876889a230762c2c257e442317ea806336636179b81b8e241b752ca87a2 (by decide +kernel)
theorem h14_54 : Good 17 9 P 8 14 t14_54 := growS level15 (certifyS [(33,0xdcba9876543120),(16,0xdcba9876543201),(135,0xdcba9786543210),(169,0xdcb9a876543210),(181,0xdc5a9876b43210),(84,0xdcba9876453210)] 2 b14_54_0)
abbrev t14_55 : Nat := 0x97060b0187107410740878286807830783270011842e0838603860
abbrev c14_55 := certify 9 P 8 14 t14_55 hosts15
def b14_55_0 := c14_55 149 0x7bab9a8111aa914a2c912800915ad09116ec915a3491b08c8f8d848189c0915c0c91bbf091c19c8f7cdc5718b61fa2842fd8805ee5de91c1a2914a1a7140287130f891c100914a1c81027a91498c9127ee915b307140ca91f352606f46611a0e91eda0614cf040cc788c8d4291e2788f7ca68a258e2ba5fc5c80ac5c80a65c4da0614e348f7cca3b67ac8f8dde21fff983c84144a180c58641a8852ac1588140560058213e2782052401a20135dcd49c2382211c813a819a810ea10ca588c128458c85884588154e818a110d85c01503a14a9186910e912a910b9182d10781165b1a5b1e1b0ac54685444506c50b854805422522250e8506a51a850aa55bf794c1a341e305a141851b8181e37c67c4c1c309c105c1838130b89881852285208d198528950995a00d888d0851089d08cd842d04cd04ad145f185f1c1f801d0a610189ac005644061f400d026f0461028d0031188d0c8d0c411841848d058d098d 0x8000000000000000fe000000000000000204800077ffb800079edbfffc40023fffc4fa40003bffdc00000f6720d221e04de7ec7d1b7caff883486051fcae7ff588a0365a7715f800b567e69987b3e3fffe41c2c01cf20000000000000003f8000000000000001f47fffffffb800001ee3c443dfdc4a2481ed93cb48a00e1ee077e6efb4a2df65ace7b3b0a1dc6c1bf541df000000008ffff13cccd2b83b4b33d431f47205af8858b7f09ecc8eecadf03a1131ee6e2269a1f8bdf33cb92244c097858f9cfff7886383ff78891204f57fff89008a07740c44e99de0442a31e812b45a5f9ac966d27bd422aef353ddc841fd7591105306a8801ec0787690fb078801ecc1bc4bdc0bd3bd8facd0266c3a5558147d82bc6620aaa95b39fd2ff6effff17f911ee802000ef1000003cd09d9964ee6cedf3dc00000003ffffffcff5b600a715f6eac7514a099dce51b17f9ffbf96a98356800a67fc03ffffffffffe27b8e0013fff07ede73ccfdbb0400f63227b803516684bb680ab42e0852f04f334759a8165c665ca649a3743ecfd18c6908df38c78109deddee22a6c42240f7843c37c10c0803806bb77c6bc845dfc984622286702000f44c67b4375e108e00fc400000373d8432c42280000006e7159f6077fffc0035d1768d0733c8425c013ffe802bffc4016f002eb23a968a23dfe0015b4b77761da9a575744107f0670732e9836877ff6a1388b1dd6e11673ad850ee98bb21b10d3b22b0378b3b0ad222c7a2a2587feea95435152ac2bd5d632872802641a402dbe5c02b39cd2be0fda1590af800cf82940a1ddf915f0d5e39b818e000db0281881dc919f30d4c1500af738485ae2bd386660a805783e42500607d28edab408bc07fd2076608800da158f85f041db5f005839e0137ac042030087bfe014800004fe4110a618ee1484d7ff6288f00268ffdcf61fcb57c709849400023ff3bb57c22fc00dbb8abc319255a863baa3817f9618819d4b52831795fb862d97d8066d0ac857c0064000002ff0128862d4e582da81642b2c00e80113807803380138023f42013df029006e0020fcd00a50d787b842f03cec90df004f8100106a052b08cea3 (by decide +kernel)
theorem h14_55 : Good 17 9 P 8 14 t14_55 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 1 b14_55_0)
abbrev t14_56 : Nat := 0x191070b0087107410743064286807830783260a10940f0818703860
abbrev c14_56 := certify 9 P 8 14 t14_56 hosts15
def b14_56_0 := c14_56 54 0x236e4e91b09a8189de915ad62535ee133888253ba091c15691c1548f7cdc91c1ae1503f41505da47df8f8d8491b0ac8178ca91b0769149f814fe4223689c8f7ca64691588144a1bc031a27220120051a85342b122f0aa54aa10ba1088948a5098520091a0f18110e2b08310431a1c321d31b810589018d0859441d0459063f068d 0x58ff000ffc6fe5a3c96dffffd06902a83db1fb084a6369fbb3df15484c62e99aef9f6ea8514234eb170ebc29db63ee72c06a7d205dff83a1fbe083eaf80010c0877e7fc2147fffffffb800001ee8c54bb75a83b343a0c5ea95cd0eafab4440837ffffffc800001f44109d2601b8ed47763821feca26f0020833fffffffec00000f3ff80000071000003f9225b0056af081d52150001efefaff0013cd9a78f479dfff473d90c8289700007fd9f41320022988002f8fb9dcb63a757e9813bff67e32ad117ac3f8403f49678d1c22abfe5761ddf365486ea9540a5fff100cdf98078a10f8fb8da43fb252380a229fc43583980002386240003bce10001ac00011b50488d07ecea040c5805027a1e81ac3b08000168620047788f53cdc06e23877807839ad9f7d8733ef94424127fff8000ec0ea98c6424856f6886e0000253aa1190dc800005a0e6b4512a3 (by decide +kernel)
theorem h14_56 : Good 17 9 P 8 14 t14_56 := growS level15 (certifyS [(169,0xdcb9a876543210),(101,0xdcba9875643210),(0xdb4281,0xbcda9176523480)] 1 b14_56_0)
abbrev t14_57 : Nat := 0x195070b0187107410743860286807830783260a10942e0818703860
abbrev c14_57 := certify 9 P 8 14 t14_57 hosts15
def b14_57_0 := c14_57 85 0x1fd5c08f8d84300b8691e3c8819cb679deea1e08a491bba891c0ee91bb3c91c19c91c15a8f7cdc91c15467d790d3d487c05c5c80a0e3d390d45887af7e8f7ca691b07a8cb0e0f98340a944a55881bc0b82011e233a8122052405b42bac270aa9088d0c856a210989288509851e0b1811982b200918895829a00598851e53165b08511c1f1c57145f00311627446507851841086148455805480d1a850aa502ad4c1502e5428da1f3c1f37c67e81b81018d8815142f8405061f440d0049122f068d 0x28970751a53b1e74f688dde1ced633551e6ee44466193994c3cff19c97d1549e8e0feaf8d9799fedb1eaa0676cce6393a132e3a0d7132f7c48894a3ca0d0000fffff00000040ffff800008000001f6d80a1dbfa10045cfb42ab3c9d4ce4049e7aa986c5f637f7388ffffffff7000003d871c344c5b61a253dd4b69090aaa7c3d0fe76ecd1937b5a270f76f1778288539b4cf700f8875778466d8f73ea2c44532e37443fef5524014d57c36921573e2f147f170814fa0754acff91dfc37e77e6ad1011b8c10ffaf358da78afbd76f60c80168045cf9e323222f70fe8d711642a6a2708b222bd866e78202d34f309eff7e8837e00aaf9e0df021ff00ff001147808806be18025a401b3f88700730bafeb077a2a0c03540002364d7b9e0ff00508d295750cc0081f80bad927143b2916c6a1ec05994f363c1155e9c279dc01800438e9f890dda00cabd384eba96243582fe12f006018397ffc2313fb79872fc88057e086c038457ca4ec3356b709eea9490cc0181f481109defd3c18a00e2201dec482f86e89f6154c456710f0bf263bc4374da84243ba36d9d120920806c11212558a001880003edeef10c400010800009501842037a0088520e6b4512a3 (by decide +kernel)
theorem h14_57 : Good 17 9 P 8 14 t14_57 := growS level15 (certifyS [(169,0xdcb9a876543210),(128,0xdcba9076543218),(101,0xdcba9875643210)] 1 b14_57_0)
abbrev t14_58 : Nat := 0x5b0e381187104710470878087827801187318431840e382e202e20
abbrev c14_58 := certify 9 P 8 14 t14_58 hosts15
def b14_58_0 := c14_58 48 0x7c49bc4ba7c891e95c914bdc914bcafe9391e3bc8c7bfc91e3ac91ea9291e95691462a91dfe28c819c91461a91ddfa91dfd091446a6147a05bdfaa8c763a91e8b440c89840c892713ceec51f823c905183d222b1238529850f81ce0f609520b503a522a50fad18208d8195229502b5427f818d026120887002ad870d 0x8040f3c47bffb003dbfdf861dc2002801f4555a75f69fba8cc20c003fffffffffc00fb4ca4d68b2ef5e89a065ed6e22da3763c690bffee000001f20007d78046f08088447b9fe1719801ae21600020c7261c6eff0bc3c9ecfe5d61117f49991ec707d68a4dbf0a887f5c0d5ccf4ed1d3d3ed6d2574090cf29a79b3fffff7f69f9873e9800001012c0cf2790000000000000003ea3ffddea08388873dfff9000001600003dffe220dee0010039d93b29ef107005004198d11c75d7ccccc841a2251868f26a568ef3ab751753086eae7d08f826248249595583a4000003b8219ea03b9c0b8fee22c4042019fc131b9c88e5370f487761d9c61c453c8d66fe892d08f8e0e66e5889608b0228057fa28180045afd50062289a2052125b4cd020ee00208fc7f888008a6f0a7035990f1903b0002001add06e219a7b1890641b90ec421a2 (by decide +kernel)
theorem h14_58 : Good 17 9 P 8 14 t14_58 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(16,0xdcba9876543201),(181,0xdc5a9876b43210),(194,0xd2ba9876543c10),(0xd6a4938170,0x6cb4310d5a9287),(0xcba897524130,0xdbc87a96210543)] 1 b14_58_0)
abbrev t14_59 : Nat := 0x100a20050783087c087c087c087c0783078307832781178228741878
abbrev c14_59 := certify 9 P 8 14 t14_59 hosts15
def b14_59_0 := c14_59 4 0x6c141c301d3c00d 0x30cd2c287683d7c2d1a8251f0a4bb9530e21a2 (by decide +kernel)
theorem h14_59 : Good 17 9 P 8 14 t14_59 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(182,0xdc6a987b543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdc3210,0xcdba9876542301),(0xba9685743120,0xdcab6549871032)] 2 b14_59_0)
abbrev t14_60 : Nat := 0x387070b0387107438703870287807830783078310842c0838703870
abbrev c14_60 := certify 9 P 8 14 t14_60 hosts15
def b14_60_0 := c14_60 24 0xb0151e131e23c1a3e19320808081e341d37c67c4304d500d140f060f042f240d041f044d220d424d026d403d007d00cd1231 0xf021e8e821bc003f439957dffae893a48f758761169cb4e23ab3f6f01d87f7085fc06542d0f210aaa44bfe7fa16c722b286ed00f0a42f810ae000ccd2f0950003ab3e3b21bfe8060b401304c0ec1fee086a0001dacf3cc3362c4960e43530e6421a2 (by decide +kernel)
theorem h14_60 : Good 17 9 P 8 14 t14_60 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(219,0xbcda9876543210),(152,0xdcba8976543210),(129,0xdcba9176543280),(16,0xdcba9876543201)] 2 b14_60_0)
abbrev t14_61 : Nat := 0xb000d0783087c087c087c087c0783078307833780178228743870
abbrev c14_61 := certify 9 P 8 14 t14_61 hosts15
def b14_61_0 := c14_61 6 0x463106c141c301e301d3c00d 0x6d60e03a012f0a43e50ec305305bffc0251a8255cae4bb9530e21a2 (by decide +kernel)
theorem h14_61 : Good 17 9 P 8 14 t14_61 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(182,0xdc6a987b543210),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdcba9685742130,0xcdab6549870123)] 2 b14_61_0)
abbrev t14_62 : Nat := 0xb5060b0187107410740878284807832702270211842e0818703840
abbrev c14_62 := certify 9 P 8 14 t14_62 hosts15
def b14_62_0 := c14_62 149 0x7487681338be915668809c96915c18915c12913a5291071691bdd091a0b891a0b291070460b4747f352887afb491f02861163e91576061494a91f0ca91f0ee91f5d88f8ec6809c928f6d0691f6987ecf46614e34919ed28168d88136328136382fd4b4306e74e7d361492445acde5c80a08cf53891bd3491bdd687afae8f8a0e8f070646395a6142fc8166f2e9e3e1f312ff4521814559013b012919a039820124017a011c2702219c231d013a41582198279c0720059841942b142f940f0d25094968090523e09c0b2849359810357650182f24090d092b09882f090d884988112a194c4105c55809c0190431052d84598c450c6146db430910c5d420c9c8461748110705105b803a111b110b1948491a9f0ecf480d580508c11c410127a84845c9411b41190523f360f763c743e71b3ac8412540352b4b0480f1c0710549a0710d45185145050d150831801508598425c00d404d046900c900790c49844d1849 0x8000000000000001f60000000000000007fa5b9e9efaaabd3a50378277a1f5551a173f9c600f9ff963ff63d8000000000000001f72486ec1037d8851eefdffe21e3d200007f7ffffffff0880001fc72e625d6a26ea8040d3175983ba50f8f9f6ceb361d074f6703c92bcd13e5b75c910810bb4aad318ae0af102b555dd94b23a7ad3fd8a8000c5079fb79f7c0037bffc0004c0fbffc84003fffb40e64eafffe76efc0913fced10f616f0c6b9d5cc4bbc27665ce527f38c0013ff2c7fec7b3e77a53aa6c897a7b18310b58ab26ed0d031c86ec1034d8851e5c9b551c4aab3433cf4332a9f755dc954ff6a78aaaa320d0e2a060cd5df17f2323f9ed4c1bd7bba4c54b3cb7c47fa800b7fd81f7dbe3a6f00b3ca63c8b89899428a933c0813b8b9a60f788f467bc4ed6381e631659de16099105e1871f1eca1216f0708f06388c70008ff783ff73db0d3c43cdab6179281ffffffffffc83801fca07401d64028794fac5453feb0b75f065079bc04c30ef77cb4f6446076608a0fe0a204067a0025c59fb807fa8aabce59b623371fd9471d31deebc0177f1e621c2443940dfedc439cef21fc2280060020f733c01000474000003344c1530dfcce95da2086c9c64d114d2b3fc0edf16900cc43d57b0ef00008df3008f00100ad17b302fae3c2d0df8ccaa06a5826fb508700008f8a05fe610fda03bac200307759df19604515802421eb767fef87fff2880c6fa860ac02b0a0cf1b3e01889f5815f00574ad8f03740b2e8a7d83b4ee306872000025e035853ff6a13fff8805e5e47797c456165a33c432f78e8c3b0db73643b165cca43b5145b3873faf00a7c5669007a2fcb8574cfbb90445019ae6872c7328cc3dbab0c0bc7b084a80270047862614b3cad0b5000000cff9100afcc5f3807a45f50b0e614b950cc0000001ceb4fb0b5e2940a1ca1d69f61d98a60286e669e1866d97acc2045200bfc03b9588a4a1eec42e9f21163c2ef0cf86a0618b7094159d27e206e16f23c357fffe862a7033187617702b8761ffc000023b540fe70f737e0341cea81ea187ffda21b2e23f0cf343180236f9000c7cdbea7908a02703d077334254359e5f941aabfc00199c048019c011fa1009d162b8c1cfc0000b72f7085a0912e744a3 (by decide +kernel)
theorem h14_62 : Good 17 9 P 8 14 t14_62 := growS level15 (certifyS [(169,0xdcb9a876543210),(84,0xdcba9876453210)] 1 b14_62_0)
abbrev t14_63 : Nat := 0x5f0e381187104710470878087827801187318031802e202e202e20
abbrev c14_63 := certify 9 P 8 14 t14_63 hosts15
def b14_63_0 := c14_63 57 0x81124a9155c68c7ffefe8391e7f491e7ee1af4d091e7dcde1f84b4be1dc26c5675aa540e9255db425675084056bc1fc3001f8fbe8682101df5ae55dbe4b9c33f1d2e40566c3ea3ba6340d2746a8126818a850e85580521bb608581a580ad39738165190509850fad18417b471b455b067b208d810d806d411f4021080d0261030102ad068d06219961 0x126fe35a42d885dc1febfff387ffee78d3cb232ddccccce16a3dd1ccffac3b6b7083d95fce4c6f0705c4ee9bc07afda8a87b0e859126afdff5000003ef9f4321ee0a1110ee8ee6a6aca60ccd4f63a662338915221cf6e86e5f4bd91a099a0542b370ac52cf5127f32fcfffe01fdef3acefffd1200220003db6bfffefffef2113dfcb9f64b524cd110fe0101ffd2fd000003fab403694094000df50b04d6876c000e6035a9d94fc640007d283a7aa4f2b0b0bbe95eff110f78807786ad44fa7b445e0f01033df0ff033423e36e411f7ffa806acdc8f035400023bbf4bb4c2291c9df5f04988ffe000833bac247045813c02becf406c022a002600d715eec40ecdc30206bd15b017893e965584970e702bc05f09cf484270aa0ca1211ed870dc1cbf60029a04c016bfe00297ff10063f7ffe17c7d850b4332002f7afe0539f400179a349c0e41b752ca87a2 (by decide +kernel)
theorem h14_63 : Good 17 9 P 8 14 t14_63 := growS level15 (certifyS [(33,0xdcba9876543120),(16,0xdcba9876543201),(135,0xdcba9786543210),(67,0xdcba9876534210),(169,0xdcb9a876543210),(181,0xdc5a9876b43210)] 2 b14_63_0)
abbrev t14_64 : Nat := 0xf000f0783087c087c087c087c0783078307833780378038703870
abbrev c14_64 := certify 9 P 8 14 t14_64 hosts15
def b14_64_0 := c14_64 12 0xff100e1334e030e410e07464541c303c101d306d1c031c00d 0x2ae54dead1d5eddb4e25d66d6cd824a000759b5a05a31c71e03d950ec16909380036566582df62d42872330817c2497334882db9530e21a2 (by decide +kernel)
theorem h14_64 : Good 17 9 P 8 14 t14_64 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(220,0xcdba9876543210),(16,0xdcba9876543201),(50,0xdcba9876542310),(182,0xdc6a987b543210),(101,0xdcba9875643210),(84,0xdcba9876453210)] 2 b14_64_0)
abbrev t14_65 : Nat := 0xb9068b0187107410740878384007832702270231040e0818703840
abbrev c14_65 := certify 9 P 8 14 t14_65 hosts15
def b14_65_0 := c14_65 50 0x91f02891570691f0ca8bef108f89b487c0588f6c9a91a0b891d3f491acc091d3acf9e3e5d31e2380219c0b1a2b39092409941b4809861b050d1ae308c116271ac70031074504c10421023f0811030d1e170c4160f742052b4b044021002d8001f320051905090d8005122f0849044900c9 0x12d80a88f2d0001c821e9ff42000c0015e07f9ffe1bc5ffffe22083800a21ff5ffe7c07b41b6689fb560ea07b104c6e23cbc8db39feba33bda37b77524fa3c061fdff9c03e0f6e1faf01080dfe107d3c32441b2b3618b9fd334b3359b4ca4bca0c5bd974f5e1b3028f870aa2dad744b291c7dc3b790c979311ff67a0ac8348d0cfd8eb1837fc3328662280078086e9c73261bdfff3001ddfe955c5114f8ffc4020ef70ea0d44890f60ee6ad8b0cce6142700007e001100cf8005006a802700447d4c20cd2fc8806b65c1b39e238c7f9343953806cc3bde1a81873be3ee435bc9c231d3e959e09280000067fb88057ff0fade423c2843c314405b0bfff8785a800680660e6944b2a3 (by decide +kernel)
theorem h14_65 : Good 17 9 P 8 14 t14_65 := growS level15 (certifyS [(169,0xdcb9a876543210),(112,0xdcba9806543217),(84,0xdcba9876453210)] 1 b14_65_0)
abbrev t14_66 : Nat := 0xb38070b2087107430443044087807832483248330840f0818701870
abbrev c14_66 := certify 9 P 8 14 t14_66 hosts15
def b14_66_0 := c14_66 51 0x905bd0902378904b28e3d3c3df9112ea9123c8904af28cb0e01a2b1e0b8c013cc322010e2b024502c104ef54213c23200510411501050d004d054500c59a1b8e1b5305072513250f4164f34c014dc30c41e81b187821e32b7e44182f05461010110c11981f8c1f920f500d80210a2f0431 0x513106d326e35ae54876fff000052300003eef7cebbfff7064c9f461728887bc6d06a7fb1f472ef0ac782cb42b04377ff6b98ff2341c8800972300dd35e10f07ff880ff801f58f5a4a21712d9fb7f1a3a05042280003f14c52987779e0a06699f08646000ac4aed0ad2640000047609600bfffe805a7fd002d877e816e713f0316b1ab2073d60b401bfbed030393c40500083e11dfc0845fc2012d8e23781d8bdef540f7002aefac544045ee29f5c0228b4d7e8393ffbc0335f4e7e1a9b8211f002e296a1b0761e25ed978960009417f19a70b4ffffb0cc7df5ea1cfe1009768f5418800804f78018066a51f0a4200005a0e655b12a3 (by decide +kernel)
theorem h14_66 : Good 17 9 P 8 14 t14_66 := growS level15 (certifyS [(152,0xdcba8976543210),(84,0xdcba9876453210),(16,0xdcba9876543201)] 1 b14_66_0)
abbrev t14_67 : Nat := 0x1b001d0783087c087c087c087c0783078337803780178228643860
abbrev c14_67 := certify 9 P 8 14 t14_67 hosts15
def b14_67_0 := c14_67 33 0xff1a24bc0865bf8623b88a05bf86821ffa173580f55e5a8d80b9c03078146914621158ec40e814e030e0b0e070e210e1106898619063982694261c285c1e33b8860a1931b177c403dc00d 0x1de25155000989c7e428788000043b7478effc6ffffef510bfcf7c453a2b3c3ccae0204477fffffffffc3cfabd6eb3c9666b31bbc9e55ea211515af8887a56f20560eb583982386d1de8d88e0060fd014010d47e3da21c84e2b0b56c7542f4818816fff00958003a000bf8e22ee1dac9c770488e5e57e835cc3c83c3b000000bc2aa5120ed85ce99a88ad79860353ea21296e970b66cbd85d8249206e513e49b9530e21a2 (by decide +kernel)
theorem h14_67 : Good 17 9 P 8 14 t14_67 := growS level15 (certifyS [(182,0xdc6a987b543210),(101,0xdcba9875643210),(67,0xdcba9876534210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210)] 3 b14_67_0)
abbrev t14_68 : Nat := 0x1f001f0783087c087c087c087c0783078337803780378038603860
abbrev c14_68 := certify 9 P 8 14 t14_68 hosts15
def b14_68_0 := c14_68 12 0x91b2407c68267c682cd80f46150e070e11078506b501bf0671c00d 0x8a99cac662eceaead0e22dcd159d1332b7907bd6eb56580604ebb86f1ea9f0493c27c20730001d1aee0ee1eb45b5e3608fe32d89d91243ac4ee4e24ab6474a241b9530e21a2 (by decide +kernel)
theorem h14_68 : Good 17 9 P 8 14 t14_68 := growS level15 (certifyS [(182,0xdc6a987b543210),(101,0xdcba9875643210),(67,0xdcba9876534210),(50,0xdcba9876542310),(220,0xcdba9876543210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(0xb46352d1c0,0x104a98732b65dc)] 2 b14_68_0)
abbrev t14_69 : Nat := 0x1194260b0187107410742868286807830783260b11942e0818701870
abbrev c14_69 := certify 9 P 8 14 t14_69 hosts15
def b14_69_0 := c14_69 32 0x915c50916d72f9e3300b8a91f42a91e3c891f61091f4ba8d176430a54a018567c39e2326011e81962b1981062108e5182b0e850a65084d0811082f088d02ad02cd068d026d0231007d 0x4433d377d20b876350adb9c993c2cda33cf6eb8f0f10a694121e46f590ced2e8a8c020c4b563772c8bc5a250a0c5c8b37724e378f7f8786efffcb78912057d3f90bb0347fbba0ea6ddde6a366f003c9b61baa036acac3170f8a4f58f845bd42099011e0000018c0000019fedff00021d60e6e77115bc82c86a58ce4cc3d6b6c2fd0fe2c010003f00080022892fbcddb078960006443ac0ac8003b9bc73c1ba5f9e019f5696306e0e54df0e4048180005e06f29b44a3 (by decide +kernel)
theorem h14_69 : Good 17 9 P 8 14 t14_69 := growS level15 (certifyS [(169,0xdcb9a876543210),(211,0x3cba987654d210),(16,0xdcba9876543201),(101,0xdcba9875643210),(135,0xdcba9786543210),(196,0xd4ba98765c3210),(0xd8c65473b2a190,0x86210d3c457ba9)] 1 b14_69_0)
abbrev t14_70 : Nat := 0x195060b0187107410742868286807830783260a11942e0818703860
abbrev c14_70 := certify 9 P 8 14 t14_70 hosts15
def b14_70_0 := c14_70 105 0x914a2c91b08891e3c89116ec60a3cc60a1e691e28a9116ea9116da87c05c91ef0e915a6a915c4e613d8c614ea091f4ba91f42a91e31a91f4c091e3bc91f41e91e3b691af482aa39087af7e90d3d490d3c290d3ce90d4588c7ee0613f305bd73a7c46fe91b07a28d63e8ce4227c47a067c32670f06035289920b970fec43a819c27260122053885942f0ea10e892229200d2a8928654e4f484118410ec11e1b1e531e8106a91c1f1c570bc10a990a95038903850ac9404906c92a4982590ac50a8d0231008980061f068d8a450a61c1f381cf2a8737f85bf6ce0f8182c980cd06e107d7209501c901f501bd085908cd805d824d026902cd00790869e071 0x19993643bc01ccc4683a83637738fe6d6bd033e1ec31fcbb45b3b81eef7760bb1f3f1f4000000003c00000fb5acc25449c5f1553fa458a33c05c0e7cef41861001e6664f1e75ce4b24a9ff303e7fa152d54bbf68774502208040d9adb2db92852401e4001abfde4f2b9e025f7fd96c00f601887681ffea4f83ffd778976fa76b003ddf130eccdfcf4c448167b9e0e022fbb9cf282000183dfd7fe4f77dd6eedea9e69273f80800041f7f7ffa795daa6259699dfe8f24a8ddf0c56e96b1e5fe93ffffde14c077ff35a7b22d84b3c1fe244caad21297da3ce0121200017e6c2791bf1edfffe819207b975ae90ef5caae1dec4d4fac8775afa790bf20a61ffffe05627d6491595a6659b34f3b8c083ffff8b834f61eb5ccc3b138daba07a11aa9e8e93fb9cfb6b660193943c83a7d5fc1ffffffce1e07bdf631cbf26e038ddda0000007bd6a47641fd159d2f411600008df7aaed308b78d0b06721cb041bb55ab03154320537c84f835dbc37ec843bf120df02280113ed0411542e062d4ac40c68de0070ec9915fc87a308ae28c453fffc003b438782c3b7e8fb90dec5e0dc376803240000035581709e86ea51910da00cc54d14e911690f2f303ffe00128766a681dd34ac6c39ea01b043b1dae3b0df0006ec3e5801cf38290039ec537143ba01fe41af533c85ffeba017960074802b64e518076a7cb8568a3adf3c453bc208872c3df7866dfd20035615a6c0dc3294205847800423df32121a8eb7911908ec1d9ce0e51f131907a03ba3c1b87e00000049ef767fea22c9805619a96d7f06e6fd900668001dfde009cffd000cd162b8c1c9fc4f94241b96ca865a2 (by decide +kernel)
theorem h14_70 : Good 17 9 P 8 14 t14_70 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(101,0xdcba9875643210),(0xcba897d43210,0x4bc87a965d2301)] 1 b14_70_0)
abbrev t14_71 : Nat := 0x8b0e381187104710470878287007801187118731040e382e302e30
abbrev c14_71 := certify 9 P 8 14 t14_71 hosts15
def b14_71_0 := c14_71 19 0x86821055daa02365de566eb451abe81e3f82410b4109453b883c3cb06420e308e302c101e300c58065032f9921 0x8f54346a932755679ee020011ffcf003ae21fddfee0041003d8000000000000001f7e4c2640c6aef665c0f6be3a75049596100eb11f0006ff0000442249ccf930d75e303d0efbf0c27c001b84768538001d0620006011e6ca76f2c24aee60dfe41b752ca87a2 (by decide +kernel)
theorem h14_71 : Good 17 9 P 8 14 t14_71 := growS level15 (certifyS [(194,0xd2ba9876543c10),(16,0xdcba9876543201),(169,0xdcb9a876543210),(181,0xdc5a9876b43210),(84,0xdcba9876453210),(0x87d3c120,0x31ba978654d0c2)] 2 b14_71_0)
abbrev t14_72 : Nat := 0x6980e381187304730470878286007801187310731070e380e380e38
abbrev c14_72 := certify 9 P 8 14 t14_72 hosts15
def b14_72_0 := c14_72 21 0x90d472717030713cee0ffeb8823c80c5133ea30ff8d00f05072533e30f31b0180d0c2d048d006d041f011f009d003d8701 0xccdf7cf705f90f55a14348f288eb9b53277007ffffff8000001ffe53dc8c25de860dc0c96e40b62864bba0474bfffe01e9181dde6625c000de4a18e2d88e5800000773172f8ee1240181ff8bfc16f8450106fa96f4d0e49f3e14900074000c98fc871a41b90ec421a2 (by decide +kernel)
theorem h14_72 : Good 17 9 P 8 14 t14_72 := growS level15 (certifyS [(169,0xdcb9a876543210),(181,0xdc5a9876b43210),(194,0xd2ba9876543c10),(33,0xdcba9876543120),(67,0xdcba9876534210),(16,0xdcba9876543201),(0xbad87695,0x8cab5d67943210)] 2 b14_72_0)
abbrev t14_73 : Nat := 0xf81070b2006307430743074207807830783078310840f0918703074
abbrev c14_73 := certify 9 P 8 14 t14_73 hosts15
def b14_73_0 := c14_73 12 0x8759d0c3db1a0b440504450c270c0f0415042f81e3201d2229 0x11b34e8ade887956e83132deb552e59482bea29ef85c849e00400073ccee13e007f186e0ba40a7e7f814aeb7f8ad4490fe60a5644b328cbde2437530e621a2 (by decide +kernel)
theorem h14_73 : Good 17 9 P 8 14 t14_73 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(128,0xdcba9076543218),(0xdcb371,0xcd3a981654b270)] 2 b14_73_0)
abbrev t14_74 : Nat := 0x100b27800087107410741074187807830783078320840f0828702870
abbrev c14_74 := certify 9 P 8 14 t14_74 hosts15
def b14_74_0 := c14_74 24 0x4d0c41b80f9a0f382f4c010c1120091e0b80090546101c2722010e2b8021065504c52b4f28a19341d3a1c302e542310431 0x1fe9efdf022aaf4c94d11402f0101f0e20000011cff1fe06a458502de8fe0520000ffef960b6f9008d92bc621cefccabc399e62128953bd4388e00ca7d2887ab18e6e023ff4ce158a3112f508eedd305643323e8761f5ed9970970f0485606e55912a3 (by decide +kernel)
theorem h14_74 : Good 17 9 P 8 14 t14_74 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210)] 2 b14_74_0)
abbrev t14_75 : Nat := 0x11832e081087107410742074287807830783078310870f0828782878
abbrev c14_75 := certify 9 P 8 14 t14_75 hosts15
def b14_75_0 := c14_75 39 0x517d808658ee7184788f6d8a7f35a88f3a4880cfb8913adc717ec681ae5291079ab983087138e304c184253865283558550c552c658c152435235faa5e0b5a1b561b18c16c2ff400ed1c414c61085d128e0620c554460f03f03403cd5c11 0xa317fe31245fed80215e3d6c10496481cce87e65a0efb1d4f0b00429285aa0a6a219a64ffb78378c00008c00f611f87fdde97001c70dc56aad9965ace7f531bfa2a5ddd34c9fc5f66eca935596007fd6ce62332aecb39de5630c6bd1189ad77e2f0e89043fd44c3ec11e000000cece04aa2047fe001c804330dd1f072cb7b2e077e325e69445dd5c10bf0198380ec080182fd4ca1cd422e8017001db679c29fe0012e19913b488f71daff0765108128760caee6e2239e59e85f31fe52e61243cf7e01ce103485ed001dd45709fcccda18f2cfd852419530e421a2 (by decide +kernel)
theorem h14_75 : Good 17 9 P 8 14 t14_75 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(179,0xdc3a987654b210),(169,0xdcb9a876543210),(113,0xdcba9816543270),(16,0xdcba9876543201),(0xbad87693c25140,0x82ab3d67109c54)] 2 b14_75_0)
abbrev t14_76 : Nat := 0x110926820087107410742074187807830783078320860f0818782870
abbrev c14_76 := certify 9 P 8 14 t14_76 hosts15
def b14_76_0 := c14_76 73 0x2aa5402ffc0e6beae4915a347c232e2ffa3a614e7c6bb8447bf08e60f9be60f9bc6c0e7a2feb94612cec6093382e1e42c04d0455047118418c4124512055200d22091a2f3a2b3a27bc038021162f362b36274809a4091c270a9cb88c1108e920292819085d9815a005483108cd04e904c5680506c90659821f65a604c209024dc193e1836193a1930cc120c940f06841d301c566c7c8a1c325e84009c10578e848c108d180c520c5 0x4a8e72c5d6127cda7f21de3fb174b2270d0302adf19d767da7ad07fb86b2b4577b9a75a6352345e8b27d8f4284616ec1bf9c6404fe5fefde122db37e67d374b121515ffde6542bc5b59c161339c1141da0e61a62a220258fff5e269622214ddcf67f10de1f0000bee3fc0078037fc004004fe00f00d200ffff003ff087c8beef0ec14eeb13eb00c09d6d6bb9ff90000f41b4ac6c3fddc567b82280083f3f9e001b80353627cef88b7a3070661e12720e72a3827fe0012ed0f80b601010eee35720f72a3827fe0012ff1ffa601157f1cc06b55e682dbd6e09c93a5b087a7911137086e6127421fb5470ac39b6d60d83b979d6403b9e5f610ddc549f06b74b9678773dfc1c004504a44b0dce225f5020f0ca2c0d116b05b0aff8b7a70ef804fe201f000012b40464f0114382b5ffe9e1bf0343fb9181447f940e168c5ea1e1d906784f80153bb802bd7cc128160dbf907479bb85ae190e17a15680b47708886a3bfe13a8c057b86a5 (by decide +kernel)
theorem h14_76 : Good 17 9 P 8 14 t14_76 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(113,0xdcba9816543270)] 2 b14_76_0)
abbrev t14_77 : Nat := 0x290060b0187107430640878286807830783250311840e0818701870
abbrev c14_77 := certify 9 P 8 14 t14_77 hosts15
def b14_77_0 := c14_77 35 0x2ea52a912800307256293d348f499a30a59291f3f42681a4417481982b200584c106c104c5161b941b148506858193058101855bf74c01d38201182f0421842f048d0031821f920f028d0221804d 0x10000000000000001fc2be00005be397fe10b835dc01b2011dc10856aa23ff0e10e2312831fffffffee000007b12f4eebfef4a0073c1ada00080b23f5b61ffe37c987b99f7fc04454269815111fff980007bb8bb438623b3e02001de1a86f61dd4dcedc1db409fff10080f4a0ffa61cd5474d6f88f000360001d0ee67387329128c876a39d8e2009704149c0e7aeed5037b7ab9833113502b7d80052cdf1b867c0263e2025340002b95db87872094fa526a3 (by decide +kernel)
theorem h14_77 : Good 17 9 P 8 14 t14_77 := growS level15 (certifyS [(16,0xdcba9876543201),(101,0xdcba9875643210),(0xcba89732,0xdbc87a96542310)] 1 b14_77_0)
abbrev t14_78 : Nat := 0x291060b0187107430640878286807830783250211840e0818703860
abbrev c14_78 := certify 9 P 8 14 t14_78 hosts15
def b14_78_0 := c14_78 89 0x8c7bf88bc00c912800914a2891b08c8bf2dc9128029127fa8c8ca07140ca91b08691e3c89116ec91e3ca9116e691276091e32891c1009127f0914a1671513e91274e9127ee91f4de8f499a91f4ba8a258e91f37c9127ea91e3b891f43c55e48a91b07c91e6348c7e3e613f301af8545bd73a3b67ac9116b606c12681864124516c8162892cc130c5289120952035608d3e273a813241222920492a89244522052c8514412ca10cc504610e910ac90a5701bd0c0189d00a85023106a502ad05812b4f285bf74c21c301d3018582c180c5163f288d026902cd00790449e071 0x2a626445bdd9599cf68eecddd20f553147d0000000000000003ea1e00000001e0000815ffd1ffff1ffae07b4005c03c1c00a40f264003bc3d9c003cf65e1c44a92ea66fc507feeedfffbff3127500b4bb47ebf4c00f31cd47112abf2eee7d321e61d9ece1e1e7b9bc33c4c263c400f322e71da00e09d2756c7fffffff57fcb9fe42bfc487caa4f01ece90dd9106fb1913c9036f226f0024ef641fc6c7c0f2bc572279e2ad481544442bc9fe1e4d035fb1d9a03cd8c09f9f7c5a0e73de755a907a6a885794180bcc6f00802449d4ff80010fbff7ef1eedfe831dc1413b81ece7f6c18908fc8527f13a6c07110a8c31dcb852cb76b2867c9edf000de08ff0010a40a7e4e96932e3d499a149e798a6e5a386fbd0ac104877773cc800f6f0855e999088e89207bd50b33fef8bb8ea42a1b354cac3569e43407fb000b8480eba2200024001fa007d5c84b5b66280d953ed0f9c273426bf3ed810ef00f072c7a60087684d23b210644f47b788a1c1c82dd7679b03b1840ea7b904039200ab9c02ec04114082e08831981fc708771697907603933fb7b888eb3848180870fffce0e77f808087bfffc0035d609f98723dcbe2a045d207db20830b05631107dddfe20eec815c7e88bc819c443dffce0001ef0117d9023830042cf5b358770a54a867bd82621ba3ffdf901142bb5001cff4ce15c922b541d90f6f0b70003a0edff20023e000d87d961c80259e839981d83b8dfc397fff7c33fa1009d162b8c1c9fc4f94241b96ca865a2 (by decide +kernel)
theorem h14_78 : Good 17 9 P 8 14 t14_78 := growS level15 (certifyS [(101,0xdcba9875643210),(0xa987d410,0x4cb9a7865d3201),(0xcba89732,0xdbc87a96542310)] 1 b14_78_0)
abbrev t14_79 : Nat := 0x11132e081087107410742064087807830783268010870f0828682868
abbrev c14_79 := certify 9 P 8 14 t14_79 hosts15
def b14_79_0 := c14_79 75 0x81789a9127ca914a2c9128009116ec915b3c7140ec8f8df08f8dba9116b6918eea81571080df0a81886c71740a5c2bacbbb37c20767bef1a81235a8f883e51074ec461603142b103854a8558854c8539e30581382f3a277165389e031e818005362b2c2f86218e814a21222109a50aa538a55c4b06a51c854025561b5a171a850e85e1b34bbfe881d324a5098d202d0411045f0811061f048d581f460f0241025f0841064f028d022d08ad188d 0x10000000000000003e8000000000000001f4800077ffb800079edf46d2fd2528f69610a0000efffe000001e69da8a00816255f1efffffffff8000b4ea90f8ff5f06ef80b3fa6977c15f5968147915b232de097c533283160a0168004da007b4e9c2682a4b2f91283247f30fdeed8ffef42bdd20001f9e6c510fee4814aecce228793fb243c22e3115c2ec81a127ec4f03700089fc017fffffe800000fa0cf47b96e13c7bbd06ae60aa48b8106ef1070eaf4d1508d88e720461b3d3f34b8b9a860fca2a9ca88bc1ffec01f8006b8ac418e67ff073e1bc1380083f09f3cb7c4580000003b3fe9daac22b400d8d1380b5eb01090056fee00af77808007bfc03e58045b66d0c33b6afd0bfca49a987bfffd00c7efae09020d403240396991593883e666b83445350dbc21ebcf243e1d80000031e0a1fc0422eff01000f48000006bf84025462c199e22966ef910f488a785a28dde8622386d38bc5a2599e2e706e0ffee0c4abb050cfcc01f600ae04011f64488317496e4330004016eee41c31f3007d802b81004648200577e6d7e1b8f6fd05e0ae54992a3 (by decide +kernel)
theorem h14_79 : Good 17 9 P 8 14 t14_79 := growS level15 (certifyS [(169,0xdcb9a876543210),(179,0xdc3a987654b210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 1 b14_79_0)
abbrev t14_80 : Nat := 0x1181260a0087107410742074287807830783078310850f0818702878
abbrev c14_80 := certify 9 P 8 14 t14_80 hosts15
def b14_80_0 := c14_80 39 0x91498a81137c47df236f92253afe253ce42b2ef225354c8103065e1f810300b8c31851085904c1bc039c0b9a2758112005962b162f922f08e51c2b200908314c19e1837196b8619318c181d325e84008d10bc524716431e031 0x1df3682b0d79a2527b300331ad28640f67b1eff957d127b900102b3bfcf01510bdfd543c402dfcb3f4202b3dffdbae316b309746a1601e26d7e00017be7f7fffe8000000000f36f557b8566a0993b994314caf532dcee818dd6f48e91bf05af385f7d780860100f81683d4204949658c3c22bd6021bc361c03be4b6c0bc6d6102fdf241c004314c0c2b5286853a43dff3c4564ddac40fe008c54a7a1980530ab888f776bbfae23893a0294eed338721e9c6f4623a07deac1daef6005ea21500c401e05d0ec7b2c7c3847f0d1ca442293a9a104e49b96ca865a2 (by decide +kernel)
theorem h14_80 : Good 17 9 P 8 14 t14_80 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(112,0xdcba9806543217),(0xdbc281,0xb2da9176543c80)] 2 b14_80_0)
abbrev t14_81 : Nat := 0x294060b0387107438600878286807830783250311842c0818701870
abbrev c14_81 := certify 9 P 8 14 t14_81 hosts15
def b14_81_0 := c14_81 64 0x27a4969116c891273c2ed7f89016a09127dc29700827a49c9116c62ed7fe8f5ab091e3c891ef2c91f4de2ed24c6fd39127de91222c8bbffa8f5a9e9027a4296a5629700290279e209d3c811981942b24051485328530951195129510454c415e131e811441161b0d850cc50f810ec11385c1a3c1c305c12d812cc12a81121f004d940f0421061f842f0221048d0031128d228d038d118d 0x45b846269bbd859cfbc00003c03c0000e61ffffe1fa2000075aa659b5ce6028083e8ffffffff7000873da8bba3f75294dc11f4d28bff860e247b3ce482cf8790afd569f47fffffffb800349ef85a6181ea9445e3c8ffffffff7000003d94e90c69116eb19941ca17007f6e814f89418b939865dae135ea216060695d5729d19ce4d9a9cf6ade0255a0fe20dffe103e00007fffefc00100000227b1471c2b995e14def429fffc001f5ffe4079b018088d1a10f1e7b1ffef02b9101d623e83fa85c6f0fad801f73718c18ccff31277f90c6ca96229877376a219590cf0c41ffe20041ec0598034001da006100d500008dfa3c48370010300011c410ef2f88b3956c2076400002d000009d8832ef910c3fe0c883f00107f0461f0a08a00201397cacb2c414cd90d9022eb05fb41d80040159ddf301984b197b188e03881fb4c6025b44a6f0d66604586a8c9f617c480805e0857286610130a45f8214b2cfc294facfc0721dcfe90e5004e721f206a054ed30aa3 (by decide +kernel)
theorem h14_81 : Good 17 9 P 8 14 t14_81 := growS level15 (certifyS [(16,0xdcba9876543201),(101,0xdcba9875643210),(0x98c4d3,0x34ba89765cd210)] 1 b14_81_0)
abbrev t14_82 : Nat := 0x1195260a0187107410742868286807830783260a11952e0818702868
abbrev c14_82 := certify 9 P 8 14 t14_82 hosts15
def b14_82_0 := c14_82 40 0x90d3d491f60491e50091e3bc91f41e8d17668f8deaf9e328d63e91b07a3005d42e38822a9dde91b1be91e6d68ce4242e3e348c7ee099ab6fc1e647c309a518ad5e13561b465b5a4722050235061f00491a8518410a6502e52075038501f5018d3989 0xbb65edb3c3a21ca8215838004f7fc27fb9ec1c37777628d97a650a40400020fc0befd3fe74b662ddae490f9f4660223012e0e949efffe108f07100173cc701b996c380fedca1665f6890f4bfba6e7fc22f4a09712ca319fcb0c44f1170d1ab27fe003c44199ffc807b0dff5890e6bf8011028177ffffff57081e5c73f7c0084dc000fa373d1800b69e940f647973ffa4a09a07513ee17dee94655cdff3de6201cf8330e101160bc36a48248c087828415241d71c22d827097e04d9ff4996c478000006207fac0350da350bf8ecd85a9000000e5bfff00376790fb8736a25b038239000256088e2468067012605bbbc1caff7000d4a1b09cd647b752ca63a2 (by decide +kernel)
theorem h14_82 : Good 17 9 P 8 14 t14_82 := growS level15 (certifyS [(101,0xdcba9875643210),(196,0xd4ba98765c3210),(169,0xdcb9a876543210),(211,0x3cba987654d210),(135,0xdcba9786543210),(112,0xdcba9806543217),(0xcad6945321,0x6abc487d395120)] 2 b14_82_0)
abbrev t14_83 : Nat := 0x2b0060b0187107430440878284807832503250311840e0818701870
abbrev c14_83 := certify 9 P 8 14 t14_83 hosts15
def b14_83_0 := c14_83 45 0x19073890a08e906d5291f07091d3f65f4e1430a1c68ea002877c72f1e33aeb4adfe1f3a441750132417601982b200504c1854107410545161b941b07058445144500c54be362f32b5c182b018201182f0421842f050d0031821f920f030d0221804d044d 0x6900000000060000408c78b9c6effd8247a15fbfa31c883bbedc50bfffffffff1000003f8fffffffff700003dea7a9bf28f5896acffeb4ac8566199cef2072ef4f50d2aa6cccfb7028e69f6a0e828bc38162bc4c4107047808837059a343d110e6f2d89359edfa5045aa13418022f5feef90f6dffe19810fff980007b2e7b3666238a400b2021b3c04001de1c86f41dd4dcede1db409927bfed87f44c788076968c857e0854bd445ba67934e11d70f730cf8000000ed64a00188723fe08025c10527039ebbb540dedeae60ce89a814fec002966f8dc33e013fe2023380002b95db87872008046094f2506a3 (by decide +kernel)
theorem h14_83 : Good 17 9 P 8 14 t14_83 := growS level15 (certifyS [(16,0xdcba9876543201),(84,0xdcba9876453210),(0xcba89732,0xdbc87a96542310)] 1 b14_83_0)
abbrev t14_84 : Nat := 0x2b4060b0387107438400878284807832503250311842c0818701870
abbrev c14_84 := certify 9 P 8 14 t14_84 hosts15
def b14_84_0 := c14_84 64 0x906d30906d2e91f112809c74e7d391237091241288e3388bc1e09023d28e6d40f1e3e1f3211d982b942b2805190524051505321513150ecb0acf58010cdb3c114d011d110d051a1b10451441161b02df4e130f0140054c4104c1030d68f36bc34be32a01290168012451121f882f8201090d80118801004d221d940f0421061f842f0c2f0221050d0031 0x2e26d9d697d1599ca07c2bd9bc4c2f3af4a0e32a0b5096aaf7ccd0a4a1622e0daa702220702354487bc364ab40b71cdeaca2134000811ffbc00120000227bbfe400000000000f2a54b42aacb75b001071bc83430ef77cccf731e2950b89447963063cc44048870a00b60b125218cd334479fffe60df2f980d07a8000473f1fd01ba05cfdfe461da00000198e8187ef117c3804b443940c4acac3fc10d1ffc0189fffc0198011ffc802ba7edbfa1ec6f1d8a07e3a7a2f8c45620cbbe443e0812b0622c039805e0015ffb802be1de2063bfe5c035000000073b062c51a23f077f0310000ec000000396020150de3bbef0cc8f5c83f0478db154980928057a066804013802584ffab50a55aa0018ccbd6c3183935c1aaf6dd0b5193ec2f890100bc10ae50cfe183a00500a4bf0427e59f8521065af34a3 (by decide +kernel)
theorem h14_84 : Good 17 9 P 8 14 t14_84 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201)] 1 b14_84_0)
abbrev t14_85 : Nat := 0x1390240b0087107420642064286807830783240b10940f0818701870
abbrev c14_85 := certify 9 P 8 14 t14_85 hosts15
def b14_85_0 := c14_85 38 0x858c1c83bf0091279491c1548657aac3df6de34fc310618401b8231481b0271085200550413c2310494c4f3e03022122010e2b006540615a4b04110d81a1930ce105858c2f1a0f200d82010c8d0a2f122f 0x1f51043fffdfabc3adfc4ea0003671fb8810000003bffffffc5032bfd3bc3bf00d7bd06b556066a07556c88850895735ee80743c1e1ccafa69a6248577fe8008ee7dece08453fff3be043002f060dc0bebbc07a0100fbbffe80841dd2051fc43fedfc863ad82e178cac3c039304980638020057c5602067c0299f0e640000afc1da14a8f09700f7fe07b4808a1d8cfc90126609a00cc3bdcc4b04721b29489893fbd1242423a9d41819827e805f460b0f0e64001c0371952578727d084606f53bd0a3 (by decide +kernel)
theorem h14_85 : Good 17 9 P 8 14 t14_85 := growS level15 (certifyS [(152,0xdcba8976543210),(196,0xd4ba98765c3210),(101,0xdcba9875643210),(16,0xdcba9876543201)] 1 b14_85_0)
abbrev t14_86 : Nat := 0x2f0060b018710f431040a782c0825032503250311840e0818701870
abbrev c14_86 := certify 9 P 8 14 t14_86 hosts15
def b14_86_0 := c14_86 47 0x8b5a5e898d0c8ff3d489f3fef43f54173855e48a91e634524a8857b2768fee2288274e712960577fa8882718577f7287c05c88274c57b27c87c056bc2fb92fa441a845ac052c6114d104f12c250c45004d69832b8361b30af380c161c3220120110cc124c1022100c5163f8e2f65d9582c0d 0x1138b33e7c961e09502270394545b62c9b2850000ff020cf0003ae7d61d21f225efcd418e7d8e1ec8963c0041fff4800000b00173d9135dc41c3afb3f4a157077647bfff6b9f40ee0d1000000103f3d9689ad32c0014800813f0959a3ffd7000f2405cc0b04cbb2f8f7e0000c1ffff0003bc7fffb780003c00ef83409a77a89a7863f93916ab3888679d281c03a00400005fc07bfbe21e0200000207b07807f7ffffe11bc703d373966681477fced685cc43f7253f3811e0eead92624e61e4cc8418fbb86062291b7c2807e19df9e0761b685da105f92256d08b800047a340e39445080059072d22b060e438006d4047fc96016ace980b4159a02f3ec002b46a28863f48e139fecc85f8978f8661b97fa78096a0fb00c5c0bea90ed700bf86a1073af56a3 (by decide +kernel)
theorem h14_86 : Good 17 9 P 8 14 t14_86 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcba89732,0xdbc87a96542310)] 2 b14_86_0)
abbrev t14_87 : Nat := 0x1f00200b2087207420742074087807830783078310840f0818701870
abbrev c14_87 := certify 9 P 8 14 t14_87 hosts15
def b14_87_0 := c14_87 28 0xc3df8658ee3095b43096481c41382f1a2b6c0f5e033c230c11200940052201402104c5e0e3e0d360f3a0f304d102e10cc18c1f8401822f024d0031 0x24da2099b6166aa6685e30a159974da4ec4a1fc8b7fff7ffc3c40fae7bd63db51852e5bfaae7b38211567cc120ec22609f9847bf7ffc33ffe008620480817907140b4fc3b02f64d733873c000f00e54b0328704774e63f78893fbc42522bfe16f0055fff100cf78f885aad2e1a0e43bddc32612d59c0486bc4b7ec0e40241f01206f1b524a3 (by decide +kernel)
theorem h14_87 : Good 17 9 P 8 14 t14_87 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210)] 2 b14_87_0)
abbrev t14_88 : Nat := 0x9f009f0783087c087c087c38600783078337003700370038603860
abbrev c14_88 := certify 9 P 8 14 t14_88 hosts15
def b14_88_0 := c14_88 17 0xfd8381bef40f634076df080d95ee46380481be227c8a5246366ec1b340b5008d01850c3f403d3d81c071 0x689c9a1b728bffcd10a001c5f3641a22266227368d4f4cbfff353c8daabbd746444873d97334fffcb9accbc41c7e5e4638001ddb6817e800003fffff48f22783c96bcd698d2bfcb8d42740499b9111730937fd2006659dda8661c22e7291240000018ac1fef4a41110cc2bb96ca865a2 (by decide +kernel)
theorem h14_88 : Good 17 9 P 8 14 t14_88 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(113,0xdcba9816543270),(16,0xdcba9876543201),(67,0xdcba9876534210),(50,0xdcba9876542310),(220,0xcdba9876543210),(182,0xdc6a987b543210),(101,0xdcba9875643210),(0xba9685743120,0xdcab6549871032)] 2 b14_88_0)
abbrev t14_89 : Nat := 0xe81060b2106307430740878207807830783078311840e0918703074
abbrev c14_89 := certify 9 P 8 14 t14_89 hosts15
def b14_89_0 := c14_89 37 0x509fa4868a4876dd68871e5c91f3f48725f487240e8c8de491e328878d4887af74de1f8684968c7e3e87c054046940690546043a0704df8c282f2a0f084dc20d823181c46806c101c902e140c908d500f519c54265224d02cd2629 0x8410aa9eb209b0f94182bcc6223aa2886b41d73cec10fbdb8de4ffb45189fcc110face8530253fff707fc09042837ffffffc080001f6c43de8e3d3943c3cf8ac82172d2c763c41e4ccd44755eea3a441911f7fe8dde91801f6b95c0042463b9e07f80691f16caa99a07bca9b1662cd5381e1fda92cd22d4c9ca59ee357c914da56c26bcff0fb100116715a3a9c24db51015942021173abc01eff0021810023e9aaa5ca11c8bc8470ef1d0c71b0477324f0bd52c0c50ee10d4f0cdef1f10ceba5c241cb42e8291cac8de009341df441b802002400498000233283964e437530e621a2 (by decide +kernel)
theorem h14_89 : Good 17 9 P 8 14 t14_89 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(144,0xdcba0876543219),(0xdcb371,0xcd3a981654b270),(0xc7a69582d140,0x17b652ca9038d4)] 2 b14_89_0)
abbrev t14_90 : Nat := 0x891060b2106107410740878206807830783270211840e0918703064
abbrev c14_90 := certify 9 P 8 14 t14_90 hosts15
def b14_90_0 := c14_90 54 0x914a28912800300b862e38881e06c491f3f491f5d81da22691f49691f4ba2e3e3a67d363f3582148859c2302211c813a2304211a812401382b3a0b188982019c07a0013227320f098909859c0b181120098c2b08310a9908153a0780050a850841282f088d861b40090689c1a3208080498181e3018d007d 0x120001dffee000007b82b6e827e0184d964294ffd03c60bffbf82160100001f7800001ef9c34468003e4bd1ee0000000000000007f57de013fff07dec7b3d065d97fe5ada4d03fc0008803fbf78e77e3344beff4acc7a07a64bb0a622ba271f87de4693784307a80f7f0926523b42423eb85be7421fac075c04f770505af8b087b04ef8bff837524a053c0447e204b73357035a3df09df6a10899fcee81157a4fb80ee800f5c188b8007fc35654c7e40fc02c1ff516ec33d2a60a0dc02c1f621c0033c16a47c3b9830fe03b795ed03370e99907203af3a0021d90000974eebc0088a00008700008eee91b7944702c1b7f20eec20dae1dd26f89de44901f17e100920e655092a3 (by decide +kernel)
theorem h14_90 : Good 17 9 P 8 14 t14_90 := growS level15 (certifyS [(169,0xdcb9a876543210),(101,0xdcba9875643210)] 1 b14_90_0)
abbrev t14_91 : Nat := 0x26001d0783087c087c087c087c0783278117821782378028581860
abbrev c14_91 := certify 9 P 8 14 t14_91 hosts15
def b14_91_0 := c14_91 12 0x7c682061fb1b18e05bf86007018e0306810e0b0e07060f8077c00d 0x37f2caceeb6aad3a7d11eaea628ea9450f21e2000014ab01e3b9c57a31011738e23c197f624039f44a1c43b6bc30521fdfe01bfff001587bd5f1d425d58b57a7e49b9530e21a2 (by decide +kernel)
theorem h14_91 : Good 17 9 P 8 14 t14_91 := growS level15 (certifyS [(182,0xdc6a987b543210),(67,0xdcba9876534210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(0xb46352c0,0xd04a98732b651c)] 2 b14_91_0)
abbrev t14_92 : Nat := 0x2e001d0783087c087c087c087c0783278117823780378028501860
abbrev c14_92 := certify 9 P 8 14 t14_92 hosts15
def b14_92_0 := c14_92 8 0x61fb7c6820e1f30e0b0641060f0611c00d 0x2856aea6259d19ccf616691159d6db2b7506db6bd7360fce8e57d0c29790dde2fb85b0001de50612e264bb9530e21a2 (by decide +kernel)
theorem h14_92 : Good 17 9 P 8 14 t14_92 := growS level15 (certifyS [(182,0xdc6a987b543210),(50,0xdcba9876542310),(169,0xdcb9a876543210),(152,0xdcba8976543210),(135,0xdcba9786543210),(0xdc5410,0xcdba9876453201),(0xb362c1d0,0x13a987254b6cd)] 2 b14_92_0)
abbrev t14_93 : Nat := 0x1990260b2007107410742068206807830783260b11940e0818701870
abbrev c14_93 := certify 9 P 8 14 t14_93 hosts15
def b14_93_0 := c14_93 25 0x915a6a915c5090d3d691f42a91f610916d7240614253404540d309e102213a23962b88650ac50785018d0a0f084d0811082f0031028d804d 0xc0000000000000008188040b800007ac79fd78587a663e79a7610b074affb3830504ca04045e80264000dd9d0bacd428587008e4dac386e14e20f70003ba43c13f8f00b00115b22632808bf3ff02d051ac6882287cfff8008ff04460a623f150468808e0ca595858978dc3e60e50003a0006443ac0ac0020006aa1c4fc1b801e0fa55092a3 (by decide +kernel)
theorem h14_93 : Good 17 9 P 8 14 t14_93 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(196,0xd4ba98765c3210),(0xd3b2a190,0x3c21087654dba9)] 1 b14_93_0)
abbrev t14_94 : Nat := 0xa39060b2186107430440878087807832582258231840e0918703044
abbrev c14_94 := certify 9 P 8 14 t14_94 hosts15
def b14_94_0 := c14_94 59 0x90c24c90b1a890b1726148ba5f7c0a90239e5f7c1090129a8d176487c054e7d391570491462a8ce42269a3698711419031a02938ab18eb2e272c2f0546101049024938c72b0502c10b4500c9570117119e13172133111319960b0389ac123160f749c70c0ea82031003508152b4b044015403101793827069fc412611105014d210d0725032d2049 0x38a714ef61c4d3ff20580085009ff8071040a9a7f095e9026fa941bf786ffffdf29808217f822fd58a223d81ee00541010fff42d040e0451039055d6b01f4f0653daaaa861c1ec61e6fa58f34b73cfb9e558cc70cb84a4f64f50904df1ef159f43af8fe5fe92a5ac69f70b9a426e093ff80fac7ad24c7023d6d7bfbf40029e744ecc1e973ae1cf08f2ea76d8777fb7941845f2c0129804a66841ca3409e6e60586b018846b80acb076e48ff435ceb40c33f96009df006ee938b4370f312cbc22f2a060b414631707a18000035469b1ecc11c1186c183fd503f00df69bc14ee80c419e4e76e7708e82fd1c0e54ebc686a27d48563a65417b400d87a05c81dcffee001d85569b7908e989cb8352b5619ae11ca3a30ac4e2402fd11fe86225dbc2d7e44236667ae87200c0ffe787b4d08e1347096ea3 (by decide +kernel)
theorem h14_94 : Good 17 9 P 8 14 t14_94 := growS level15 (certifyS [(135,0xdcba9786543210),(144,0xdcba0876543219),(84,0xdcba9876453210),(0xd68574a3c2b1,0x6213954d87acb0)] 1 b14_94_0)
abbrev t14_95 : Nat := 0xab0060b2107107430440878204807832503250311840e0818701870
abbrev c14_95 := certify 9 P 8 14 t14_95 hosts15
def b14_95_0 := c14_95 48 0x799a9290c24e906d5291f02890a08e879e9c876b5c69a36b8363a33a231041f4011c2b3305a0052405161b941b861b4005070500c549e34ae322d32b5bac21d303d309018201182f200d1011901f121f882f08110421061f842f0031920f030d0221804d044d104d 0x177c97fd9c00282650388040b800007ac7a047bfdfa4003bc29c50ac717bf4bfac0fc01062fabcb6f14b2eb2906808ff877feef8f9206e051cd4c4fab51cf8799b7852ca600a5ed970a608b007087aff77c87b7cff0a108697e54861fdcf28186e257e057cf25478023b40993fff6c39ffe40001ec00011feb00f1e116f4de4d38478027c2b79c5a01a9609fca83e55701287620100a438e2212f12e0829381cc0113748a16c3d3ca19fa5074ef2450ce40200acab53c037a92550638c63c0c73fd40ad9beaf0cff8808ce0000ae576e1e1c802011f0f7085e0912e744a3 (by decide +kernel)
theorem h14_95 : Good 17 9 P 8 14 t14_95 := growS level15 (certifyS [(16,0xdcba9876543201),(84,0xdcba9876453210)] 1 b14_95_0)
abbrev t14_96 : Nat := 0xb90060b2007107430642068206807830783240b11940e0818701870
abbrev c14_96 := certify 9 P 8 14 t14_96 hosts15
def b14_96_0 := c14_96 45 0x7499209148d8915a6a90d324903a10c1bf068162435041480160c340d38041c79309e11a811061382ba801f2011981962b20052c4f02215011400d50053e030855004d10450e5320111051038102c5a1f386018c2f862f182f901f0031038d 0x8000000000000001f5b82da3eedf40bb2e877c13911120ab2da083400000000000003d03c4bc1ffad1f404d9c39fdfa3c6449e3c7b083b0001b0005f6c78270e000001e8002e8e000001fe4800a0011594a65a908a03afa6e5a1dffff100d5f8ae2f03ff7dd6dd8828f1918910797fe2007bce969c1887e9695d03dfbf0c7ae2281f6b50d43803ab398817a669bf0d463f9080ec7030806afd1e521bc011003c9daecb6c476bd04d073a613d7a445544d0c2fc4b576578072a6de0567fdf80675d22d0662fdb05756ee3707606eb5ad2a3 (by decide +kernel)
theorem h14_96 : Good 17 9 P 8 14 t14_96 := growS level15 (certifyS [(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 1 b14_96_0)
abbrev t14_97 : Nat := 0x180326082184107410740878087807830783078311840e0b20742074
abbrev c14_97 := certify 9 P 8 14 t14_97 hosts15
def b14_97_0 := c14_97 27 0x868a48868c2e91f6a08725ee915ce0b9e3c7d302219a23362b0ac5e0e3c0f3a0f325e87608750655007d09c500cd40210a0f4801081d082f084d201d 0x44f7e377fffba004a0ccbcecde4401171ee8768e7401dbfdd762502178530889008a29e43c616dcf5ff55729b61780100107b9953ab40127f7fd05a0a358598458391179989385a90fa223906e10b43bfc276bbc401a89bba0a988eef1e6d8764490c943d1a10770f11ff9ffe7e0477121a20def30d02f000328001d08f302b4000ef86df706e0f655192a3 (by decide +kernel)
theorem h14_97 : Good 17 9 P 8 14 t14_97 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdcb3a190,0xcd31087654b2a9)] 2 b14_97_0)
abbrev t14_98 : Nat := 0x181326082184107410740878087807830783278011840e0b20642064
abbrev c14_98 := certify 9 P 8 14 t14_98 hosts15
def b14_98_0 := c14_98 24 0x84bd9a91f55cdf93c7d360c3201120e309810185088502219a23a0011a0b80052401008d120f40214801082f08410241201d 0x2d82804c83513339e7fa8ceec4803844ca0f5da474f83953668387705033038930001d0dfe8001ea84b44b0f6afe01a0209b67ac439b74bbdf443fdff416a75a5983976cbc33411e0d0cb703ffd9671ffc4b145d3c3339dbac1ad433cc0d6f38d02f0b7302b4000ef4de0986f8fed8560f655192a3 (by decide +kernel)
theorem h14_98 : Good 17 9 P 8 14 t14_98 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 1 b14_98_0)
abbrev t14_99 : Nat := 0x1881260a2106107410740878207807830783078311840e0918702074
abbrev c14_99 := certify 9 P 8 14 t14_99 hosts15
def b14_99_0 := c14_99 29 0x91f3f491f5fe91f69ab9e39c2302212401382b3a0ba001942b142f302f0ec108c5181120090831081566070645201518c1e0e3e0d360f300d501cd403d 0xbe95d6265ffe45fb90f06b8eff62007c0a043c615ec2f3755632b61750a7767824fac0773539a837524a053c046f985a06bc5067f3087ed01d678ef560fc483cb7788a3edd329886ca7afbe1ffa8b7619e95b0a86faf180f8760818c5d712401010e3fb615de6dfac808e74ecc3077fbc42522bfe16e000000d4889c2ed424fd40fec808e0e655192a3 (by decide +kernel)
theorem h14_99 : Good 17 9 P 8 14 t14_99 := growS level15 (certifyS [(101,0xdcba9875643210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(0xdb87c210,0xb2da9786543c01)] 2 b14_99_0)
abbrev t14_100 : Nat := 0x1a90240b2107107420640878206807830783250311840e0818701870
abbrev c14_100 := certify 9 P 8 14 t14_100 hosts15
def b14_100_0 := c14_100 28 0x91d3f67900cc879e9c59e4da876b5c4bd36863f401328524054e130e810441161b861b9417e1b3a5818201182f200d1011901f882f0031920f028d0221 0x10ae7645fffdd759d0247eaeaca555627d1061829cc787556f85c8500380f871007a10042f33acc3c7e3a422e30e04f8550423c4689eca11422f85c308b7c5ffc1bc44951bd88e007084077bff80f44328001a8736bc00943dabdf2bba11e3bd3f61ca9b1a628a25c1052703980226e9142d87a794333c07a833a63fca0dd9beaf0cc7c404a68000560fa71344a3 (by decide +kernel)
theorem h14_100 : Good 17 9 P 8 14 t14_100 := growS level15 (certifyS [(16,0xdcba9876543201),(101,0xdcba9875643210),(0xcba89732,0xdbc87a96542310)] 1 b14_100_0)
abbrev t14_101 : Nat := 0x1ab0240b2107107420440878204807832503250311840e0818701870
abbrev c14_101 := certify 9 P 8 14 t14_101 hosts15
def b14_101_0 := c14_101 14 0x7900ccf4010441161b941b00c50301182f1011842f0031821f920f0221 0xdd7bc50b7ed6662e5890757ff83892f7ff01e886d02621ff1df223e144d3e088e1e02126e0966e9d42d27f5e28739fea056cdf1b867c026afc40560fa71344a3 (by decide +kernel)
theorem h14_101 : Good 17 9 P 8 14 t14_101 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcba89732,0xdbc87a96542310),(0xbac8d65140,0x68ab9c7d103254)] 1 b14_101_0)
abbrev t14_102 : Nat := 0x1b80240b2007107420742078207807830783078311840e0818701870
abbrev c14_102 := certify 9 P 8 14 t14_102 hosts15
def b14_102_0 := c14_102 39 0x7064a481246e70db9c4eb050c7df84bede808b4a507da04b9ec881ffc845d84156410e4150211a41382b18c10221c825400d360f760b501148150ac5e0e3c0f3a0f346581608d140c500cd8a01862f182f901f0031064d 0xa84059bcd0b556d341fd1f824dfffddcc08177f45e900079b993eab1b1bbddffff18941c000000004380000ff26e34ba43de5073a85fd297ffffe2d68e227fcc1d36888b3d085e4d1b68476a0ac1f030c07677623fe7ac02c1151c6fc81c8002f67ed42d42380383ebe9b96876befb2cb8870663fac045d9de4724430a45b17c22ad655e4392b7ea16b7a4eb0d7d42b82f6fe9708e11f08d21f444720dc216877f84fff8402d000400331de3e21af36bc08390d2b2a4b84b52f4e58727fdf80675d22d0662fdb056bddbaa076094fa506a3 (by decide +kernel)
theorem h14_102 : Good 17 9 P 8 14 t14_102 := growS level15 (certifyS [(135,0xdcba9786543210),(16,0xdcba9876543201),(101,0xdcba9875643210),(84,0xdcba9876453210),(0xdca9b38170,0xcd39a10654b287)] 2 b14_102_0)
abbrev t14_103 : Nat := 0x139820070783087c2864286428640783078324032403178018781878
abbrev c14_103 := certify 9 P 8 14 t14_103 hosts15
def b14_103_0 := c14_103 32 0x7172802ed2a62ed2a076de3046377446380481ac369e1f46381661534bbc405c0f066f5e0340051021006561c321d33b883ca19321854bbec8619307e303816273c261029106810611c071 0x6515471dcba7fde610ad751ccd6ea2a890f65d5a4433c773a21e4323cadde4c43912a0e8feffffff01881cf3eef1bdb0020132409f0f50d0ccd1532790f1ff000000d1003e945e1a742890653df43bfc27dad8ca9511c382f263447609300bcffa005ba59c6178d9d31d0f42b0ca8ce24fac83f7bc842d0f2750bc0341f0b11ada1ef00542bcb84f824dfdffe198e676619b05f095ff000ae61359f0ee01eea01cd583cdcd249b96ca865a2 (by decide +kernel)
theorem h14_103 : Good 17 9 P 8 14 t14_103 := growS level15 (certifyS [(152,0xdcba8976543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(182,0xdc6a987b543210),(16,0xdcba9876543201),(101,0xdcba9875643210)] 2 b14_103_0)
abbrev t14_104 : Nat := 0xae001d0783087c087c087c28500783270117823700370028501860
abbrev c14_104 := certify 9 P 8 14 t14_104 hosts15
def b14_104_0 := c14_104 27 0xe1f35c1a8c4be2ac5c09767c6820d8035a0398075c0376bbe435fe8c0c411c070c1144458289821904850c8103db4011233b010500f702490c3fc20d 0x1ef1e0000e1021d13ea276a9955a489933dc4000341fab1e35fe2ffffdfa311e33d8c74a1fb31cdde50c1b40d215b3a5f970f4130bfec0473d00d00dde560001ce1ab2c01dbd74029158ae16ba0a2ef488fc27f3c204568006001e800000b6d67f70cfb1cefcc447e06b00bff780000047c3f2a01a9000db2c66b0d438d2ebc824acface0641b9530e21a2 (by decide +kernel)
theorem h14_104 : Good 17 9 P 8 14 t14_104 := growS level15 (certifyS [(182,0xdc6a987b543210),(50,0xdcba9876542310),(113,0xdcba9816543270),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_104_0)
abbrev t14_105 : Nat := 0x1a1001f0783087c087c285c285c0783260217801780178018603840
abbrev c14_105 := certify 9 P 8 14 t14_105 hosts15
def b14_105_0 := c14_105 24 0x360250463a2056704040c6d89a6fe1832981565d40d80b8a8108b18781c291071180efa16ba06f216fa0b3403109310105008900f7 0x4ff7fffffff8010020cbfbcc43b53bbbb1ed79076778978867a40b4dcb235798f1692feab06636712400610d40ae361114b04c63d87fa047ddea188c43071bb1ba22d4034690849ee2f0703be63b6a8c2284a5615dbbb09400a108685ea5588e1e20001bd3ed5431801dd863c51542d0b2009e48a163cca4 (by decide +kernel)
theorem h14_105 : Good 17 9 P 8 14 t14_105 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(50,0xdcba9876542310),(182,0xdc6a987b543210),(0xa897d510,0x5cb87a96d43201)] 2 b14_105_0)
abbrev t14_106 : Nat := 0x1a5001f0783087c087c285828580783260217801780360018603840
abbrev c14_106 := certify 9 P 8 14 t14_106 hosts15
def b14_106_0 := c14_106 23 0x91f32c91dffe7c68267c67c4e18318811e1b1e9346874011408948854225008ac4026107010321000f24018900b70105003f02a9 0xbaa1e4ed0084f5bc4182f4fd779026aaac08908f8350fc976c00983e013785d5ad60921b43c3877c00673f9c02f80c8052bff9fda023833dfe40f5ff9800cfc6b302fae994d83bdb54bddc11c031cdfce24f7e5805e1ea530d223feff8000f40003bbff8000e7ce8757708a0f0546b2a3 (by decide +kernel)
theorem h14_106 : Good 17 9 P 8 14 t14_106 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(182,0xdc6a987b543210),(0xdcba9684735120,0xcdab6439187052)] 1 b14_106_0)
abbrev t14_107 : Nat := 0x1a7003f0783087c087c285828580783360017801780360038403840
abbrev c14_107 := certify 9 P 8 14 t14_107 hosts15
def b14_107_0 := c14_107 9 0xff0340914005070101d3017301050221003f 0x55ec26d60240600f6c4b454a25b88fcf6bb6b623fb2d629711403800000471f42986911fec8717708a978a8907604a71c8ea3 (by decide +kernel)
theorem h14_107 : Good 17 9 P 8 14 t14_107 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(82,0xdcba9876243510),(67,0xdcba9876534210),(182,0xdc6a987b543210),(0xdcba9684735120,0xcdab6439187052)] 1 b14_107_0)
abbrev t14_108 : Nat := 0xee001d0783087c087c087c28102701270117823700370028101860
abbrev c14_108 := certify 9 P 8 14 t14_108 hosts15
def b14_108_0 := c14_108 11 0x9807180f1c070c11821900f300bb008520490c3f8039 0x5d00485a1feebf4e239b813ada449f7f0df0dfd6d247b024b00f429c000e89069fdf08e16d86c48238000005e0fb07524a3 (by decide +kernel)
theorem h14_108 : Good 17 9 P 8 14 t14_108 := growS level15 (certifyS [(101,0xdcba9875643210),(50,0xdcba9876542310),(169,0xdcb9a876543210),(152,0xdcba8976543210),(113,0xdcba9816543270),(0xb46352c0,0xd04a98732b651c)] 2 b14_108_0)
abbrev t14_109 : Nat := 0x1ac001f0783087c087c285028500783260317803600360018601860
abbrev c14_109 := certify 9 P 8 14 t14_109 hosts15
def b14_109_0 := c14_109 13 0xf9c390d458e1f3da03400527a3401102f301050831021f02411811 0xa5a2601aa53102a9f4054aff10b1d609b50aadb6b928a920815d85c7dbd5bd093aa656fd623f2000000f7fd45b75c4708255e43b0b6521fa892078f390e50003a7f7fe0076050748f2a3 (by decide +kernel)
theorem h14_109 : Good 17 9 P 8 14 t14_109 := growS level15 (certifyS [(135,0xdcba9786543210),(50,0xdcba9876542310),(16,0xdcba9876543201),(182,0xdc6a987b543210),(169,0xdcb9a876543210),(0xdc548170,0xcdba9106453287)] 1 b14_109_0)
abbrev t14_110 : Nat := 0x1e4001f0783087c087c281828182603260317801780360018601860
abbrev c14_110 := certify 9 P 8 14 t14_110 hosts15
def b14_110_0 := c14_110 25 0x8a25c68bf4ea2aa5b081271c90d458f9e3d807380540154811c20507e34021200d20ef66b924a073215f01bf02212a151c6f964f08611811 0x89853615daed9fae90ec000b45679986fa043df03feb36ef31c34fe20904761b8f7a33906ffecfd106f380c8f61ce2685be3bdf08ec380103e14b52c82124b347bc87ae1c685ec23aee5475311400d201885e8c5e8849076acca1e931af0b679084bbd400c03dfe01f4a022e0000019915ee96688fcb77ffc045de1fe062bcfbb00772522d207605b28f46a3 (by decide +kernel)
theorem h14_110 : Good 17 9 P 8 14 t14_110 := growS level15 (certifyS [(135,0xdcba9786543210),(101,0xdcba9875643210),(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdc64538170,0xcdba9104365287)] 1 b14_110_0)
abbrev t14_111 : Nat := 0x13e0201f0783087c281c281c281c2403240317801780178018601860
abbrev c14_111 := certify 9 P 8 14 t14_111 hosts15
def b14_111_0 := c14_111 13 0x7c36c09e7f76dfe02ed9582ed9fa1081a1e3a16b81eb01efa0730231008d 0x56389c0872f8c99110acc62f44402ccdbc3f99b8a5de638903c9f7ff700800089ef7820c724faa89b7d3ad57f11aded82c4b75fbe16a00211f3c009438155cd447aaa32c33fafff0be48a17a2ca4 (by decide +kernel)
theorem h14_111 : Good 17 9 P 8 14 t14_111 := growS level15 (certifyS [(152,0xdcba8976543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(50,0xdcba9876542310),(101,0xdcba9875643210),(16,0xdcba9876543201),(0xdbca6150,0xbadc9871043265),(0xcbda948372,0xabcd4326598710)] 2 b14_111_0)
def hosts14 : List Nat := [t14_0,t14_1,t14_2,t14_3,t14_4,t14_5,t14_6,t14_7,t14_8,t14_9,t14_10,t14_11,t14_12,t14_13,t14_14,t14_15,t14_16,t14_17,t14_18,t14_19,t14_20,t14_21,t14_22,t14_23,t14_24,t14_25,t14_26,t14_27,t14_28,t14_29,t14_30,t14_31,t14_32,t14_33,t14_34,t14_35,t14_36,t14_37,t14_38,t14_39,t14_40,t14_41,t14_42,t14_43,t14_44,t14_45,t14_46,t14_47,t14_48,t14_49,t14_50,t14_51,t14_52,t14_53,t14_54,t14_55,t14_56,t14_57,t14_58,t14_59,t14_60,t14_61,t14_62,t14_63,t14_64,t14_65,t14_66,t14_67,t14_68,t14_69,t14_70,t14_71,t14_72,t14_73,t14_74,t14_75,t14_76,t14_77,t14_78,t14_79,t14_80,t14_81,t14_82,t14_83,t14_84,t14_85,t14_86,t14_87,t14_88,t14_89,t14_90,t14_91,t14_92,t14_93,t14_94,t14_95,t14_96,t14_97,t14_98,t14_99,t14_100,t14_101,t14_102,t14_103,t14_104,t14_105,t14_106,t14_107,t14_108,t14_109,t14_110,t14_111]
theorem level14 : ∀ h∈hosts14, Good 17 9 P 8 14 h := by
  intro h hh
  simp only [hosts14,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h14_0
  · exact h14_1
  · exact h14_2
  · exact h14_3
  · exact h14_4
  · exact h14_5
  · exact h14_6
  · exact h14_7
  · exact h14_8
  · exact h14_9
  · exact h14_10
  · exact h14_11
  · exact h14_12
  · exact h14_13
  · exact h14_14
  · exact h14_15
  · exact h14_16
  · exact h14_17
  · exact h14_18
  · exact h14_19
  · exact h14_20
  · exact h14_21
  · exact h14_22
  · exact h14_23
  · exact h14_24
  · exact h14_25
  · exact h14_26
  · exact h14_27
  · exact h14_28
  · exact h14_29
  · exact h14_30
  · exact h14_31
  · exact h14_32
  · exact h14_33
  · exact h14_34
  · exact h14_35
  · exact h14_36
  · exact h14_37
  · exact h14_38
  · exact h14_39
  · exact h14_40
  · exact h14_41
  · exact h14_42
  · exact h14_43
  · exact h14_44
  · exact h14_45
  · exact h14_46
  · exact h14_47
  · exact h14_48
  · exact h14_49
  · exact h14_50
  · exact h14_51
  · exact h14_52
  · exact h14_53
  · exact h14_54
  · exact h14_55
  · exact h14_56
  · exact h14_57
  · exact h14_58
  · exact h14_59
  · exact h14_60
  · exact h14_61
  · exact h14_62
  · exact h14_63
  · exact h14_64
  · exact h14_65
  · exact h14_66
  · exact h14_67
  · exact h14_68
  · exact h14_69
  · exact h14_70
  · exact h14_71
  · exact h14_72
  · exact h14_73
  · exact h14_74
  · exact h14_75
  · exact h14_76
  · exact h14_77
  · exact h14_78
  · exact h14_79
  · exact h14_80
  · exact h14_81
  · exact h14_82
  · exact h14_83
  · exact h14_84
  · exact h14_85
  · exact h14_86
  · exact h14_87
  · exact h14_88
  · exact h14_89
  · exact h14_90
  · exact h14_91
  · exact h14_92
  · exact h14_93
  · exact h14_94
  · exact h14_95
  · exact h14_96
  · exact h14_97
  · exact h14_98
  · exact h14_99
  · exact h14_100
  · exact h14_101
  · exact h14_102
  · exact h14_103
  · exact h14_104
  · exact h14_105
  · exact h14_106
  · exact h14_107
  · exact h14_108
  · exact h14_109
  · exact h14_110
  · exact h14_111

abbrev t13_0 : Nat := 0x7f0083007f007f007f087c178017801780178017801f001f00
abbrev c13_0 := certify 9 P 8 13 t13_0 hosts14
def b13_0_0 := c13_0 9 0x3f01d65d51783d0e1847101e601dc138a00d 0x60f0000000000003cf89fffe11110d59d5b8f51c4f77ac497710e80268092fd500568c13417c000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h13_0 : Good 17 9 P 8 13 t13_0 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(202,0xabc9876543210),(169,0xcb9a876543210),(152,0xcba8976543210)] 3 b13_0_0)
abbrev t13_1 : Nat := 0x7f007f007f007f007f007f1f801f801f801f801f801f801f80
abbrev c13_1 := certify 9 P 8 13 t13_1 hosts14
def b13_1_0 := c13_1 223 0xd14d331ec34c47cb30dad4ee22551286cd61b634b9d0d1d5e3252b8c8398314158f2f083bef18eeab03f2339496fe518ef1452a654c3116fe164056a0fe2663f4540f48a03cde28f044835ed38d6a3834dbd8c9d3055f67954a5c54e5194b096527e0146c3e5d2bc1717ae5c1a617e4b635ed5cd6a4134dbfcc9d393d22a4f37933c1144fe26f3f4565015b152c27d49f8951b11d54a6554e53d57da75c5edd706a15d2be57e4bf612d0d83a2d601bad76d25567f4d037dd5db2c18067660e6e184ace567d790376835ed68f48ac3f89c9015b452c28954a6855f6a9717ba5d2bf17e4c25c1a9153952527e3146c4a3f4570f37963c1150d6a4434dc08c9d3c612d1983a30601bb976d28567f59037e040d9d559e6b5daef58058360e315849db30dae0c47ce31ec40d14d63b88a144a1e7e0361716ab2e96ac31aaaa5e6a5c96aec93aba9c3ae408abff31afda9ac18d2a05eaa80f1f9fd5fa7a89b9b07ca775599df792797859f91a268eb09a5cee6b0dc99073664a5898a0b2a2954a8c77ea4b80aa618eb7f0c9ea2687f57d203c78817a91b07c4a5c952aa5e0ac3192b2e90b90212ea708bb24d2fda94bff303063447a8959fd5e280f19a05e926c1eca97242aa973ab0c52acb9fae4072ba9bdaec922bf6a0affcaec18ccb09674c1d12300dc4bb68e2b3f9481bea2eda02c0363b07412c258fab3f5e81bdcbc0ef41de43bb076e0ebc1dd43b6875d0ee61dac3ad87670eae1d3c3b80f681ec83d887b08f581ea83d487a88f4c1e943d247a30f451e863d03fff8360fea1fd23fa27f42fe83fd 0x780000000014f8000000009ad000000023e7798000000175a00000000000675fa2400000000007be000000004be000000022ef10000000157800000008ad0000000027df1100000001778000000012f800000008abf200000002bb34c000000000cfc0000000097c0000000455f9000000015f800000000005f3f34cc000000000f3c0000000097c000000045de200000002af0000000115a000000004fde89000000017f800000008ad000000002796000000000595a644000000063e000000004be000000022ef10000000157800000008ad0000000027ab8880000000bfc0000000097c000000045d79000000015dff6fa0000000001ef800000010f8000000009ad0000000002bd8888000000177800000010f8000000009ab1100000002bf000000021ec400000009eccf40000000033f000000021f00000000135622000000057e000000043d8800000013f788000000005fe000000043d8800000013cb0000000002cfcce440000000039f000000021f00000000135a000000000572c0000000000c2d000000000001a7422000a9bbbbc6fe00000000053e0000000026b400000008f7bcc0000000b7c00000000000657c24221564446273e00000000002eb4000000000afc0000000027b33d000000000ced0000000002bf0000000009fbc4000000002ff0000000009e5800000000164e6721fffffffb1cf80000000000bad0000000002bf0000000009eccf40000000033b4000000000afc0000000027ef1000000000bfc00000000279600000000059eef21fffffffd9bf800000010f8000000009ad0000000002bf00000000000be5800000000001a5a000005eeeeef38f0000000000031f0000000000175a00000000057e0000000013cb000000024e00000b422220871e000000043e0000000026b4000000000afc00000000002f96000000000006958888880000069be777776888888a38adde2225dddde14efc000000087c000000004d680000000015ec4440000000bbc000000087c000000004d588800000015f800000010f6200000004f9de80000000063e000000043e0000000026b4000000000aed0000000000184f598887fffffb1cf800000010f8000000009ad0000000002bd8888000000177800000010f8000000009ab1100000002bf000000021ec400000009f3bd000000000c7c000000087c000000004d680000000015da000000000030cf5900011110d31d780000000014f8000000009ad000000023def300000002de1000000000031f00000000029f00000000135a00000004766f9800000017f8000000009ad000000023ef4c0000000aed000000023960000000051fdbbc86222142273e00000000053e0000000026b400000008f7bcc0000000b7840000000000c7c000000000a7c000000004d6800000011d9be600000005fe0000000026b400000008fbd300000002bb400000008e580000000145f6f7a9e666a221cf800000010f8000000009ad0000000002b960000000000616800000000000d3a11000443cccd37f00000000029f00000000135a000000047bde600000005be0000000000032f7b928951ec22971fffe0001efffffff0f77fff80088bffc00035fe00016ef01fff0f7ff80006bfc0002dfde03ffe22fff0000d7f80005bc03ffc35fe00016fffff0b7776bfbc012c0701c0701ffe83a0380e03ffe0740701fff83a0380003ebe0544690555558007aaaaa8007600000001f800000007e00000001f800000007e00000001feca86421a1 (by decide +kernel)
theorem h13_1 : Good 17 9 P 8 13 t13_1 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(33,0xcba9876543120),(16,0xcba9876543201)] 6 b13_1_0)
abbrev t13_2 : Nat := 0x81007f007f007f007f107e0f800f800f800f800f800f801f00
abbrev c13_2 := certify 9 P 8 13 t13_2 hosts14
def b13_2_0 := c13_2 9 0x7e037c0f070c41c843900f600fc11cc005 0x100780000000003cf265ed46f4fddbf05e6659fa7a0248002fcd9d056915fc10e60006d29bcd4d2478ca86421a2 (by decide +kernel)
theorem h13_2 : Good 17 9 P 8 13 t13_2 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(33,0xcba9876543120),(186,0xcab9876543210),(169,0xcb9a876543210)] 3 b13_2_0)
abbrev t13_3 : Nat := 0x87c1083007f007f007f087c178017801780178017800f000f00
abbrev c13_3 := certify 9 P 8 13 t13_3 hosts14
def b13_3_0 := c13_3 9 0x2f07d65d51f80d0e1847101e601dc138a00d 0x8ce7343bffffd80ef6dd197691111259e59af51c4f77ac497710e80268092fd500568c13417c000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h13_3 : Good 17 9 P 8 13 t13_3 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(199,0x7ba98c6543210),(169,0xcb9a876543210),(152,0xcba8976543210)] 3 b13_3_0)
abbrev t13_4 : Nat := 0x87d1082007f007f007f087d178017801780178017800f001780
abbrev c13_4 := certify 9 P 8 13 t13_4 hosts14
def b13_4_0 := c13_4 9 0x5e0bfc06870c41a843500ee00fc11aa009 0xa0000000000000079372ea37a7f6e036f342cfd3c01240017aacac2ba14fd10de0006d2d7cd4d2476ca86421a2 (by decide +kernel)
theorem h13_4 : Good 17 9 P 8 13 t13_4 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(32,0xcba9876543012),(199,0x7ba98c6543210),(169,0xcb9a876543210)] 3 b13_4_0)
abbrev t13_5 : Nat := 0x7f0087007f007f007f087817801780178017801f001f001f00
abbrev c13_5 := certify 9 P 8 13 t13_5 hosts14
def b13_5_0 := c13_5 38 0x233aa0b7efdae0d0cbf697a507f2bf252307388c1ce0b07412c18c3a5a1b8acbb1b07424c1c68b09582acbb3309624bc3ff80ee1681db15e252e70a1e30bc20b842768af1b03195232866544ca09fc23e802bdc30f431ea01d 0x7fff8887b79a5fff80007778486673800000000000001dd8802efcbbbc000eafffd154debc2fb3b9e8877786288797f7ff3d0f78734e280800c2f0878cce7fc001e0001e006d80ffd097770801bdf80027e8888781cf87fffffffff881ccffffb02eef10e38b00004fd110ef239ffff08886f00bfff0000f7779100e7fffc3332bbc2fffc0003cccd44439dcba856f5e9c0db987acddffe258eff84e20edecf223ebd1bc3100184251b8b067fbf842d75c02314271243b2c4a691711c3c03c0cce60b401cffb37da008e80000565d3a217e70c0940041f2f81511a436ca86421a2 (by decide +kernel)
theorem h13_5 : Good 17 9 P 8 13 t13_5 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(202,0xabc9876543210),(169,0xcb9a876543210),(152,0xcba8976543210)] 3 b13_5_0)
abbrev t13_6 : Nat := 0x7f0187007f007f0878087817801780178017801e001e001e00
abbrev c13_6 := certify 9 P 8 13 t13_6 hosts14
def b13_6_0 := c13_6 29 0x2f0fc6dbc5720275ff915806d060163d29d9a601b1d59766565d8d84b127e034cd802c1681db15e2510f189e115e360c32a865345a19bcc1e886d04c228f4310a01d 0x422221ab3332bbc3cdddde54cccd444398a481778887fb56799b3ec6577822aa73fffe001f771069be13095dfa21d579cdfffa00221a0006f5f806297780aa47316ce8977fffaf11dfa0c3c4000012207704904274cccaef0f22221ffdfffcd59c618d4e1fbe7da6aeaaaffd8028963bfe138858f57408e002085a84680cc508c480ecb129e060470074426c092bc7cc83580058063ffd402d307448332d1de0bc0001f2f81511a436ca86421a2 (by decide +kernel)
theorem h13_6 : Good 17 9 P 8 13 t13_6 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(135,0xcba9786543210),(202,0xabc9876543210),(169,0xcb9a876543210)] 3 b13_6_0)
abbrev t13_7 : Nat := 0x8f0187007f007f0878187007800780078017001e001e001e00
abbrev c13_7 := certify 9 P 8 13 t13_7 hosts14
def b13_7_0 := c13_7 19 0x2feb74c0348b0738cfb87f80f0d5a1e303761e6cc268c4d305a2334436819f0482130441e8421 0x443fbbc551fbbc38bbc0443aae044439800000000000000ef878000780000001e5cdba8adcb0b199bc87dc3b880491107fd6a8927b53df0e4318b78b84700107f7f85f86bb8848835fc2012feb804318de2216f834029de21c1680003e04690caea3 (by decide +kernel)
theorem h13_7 : Good 17 9 P 8 13 t13_7 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(33,0xcba9876543120),(16,0xcba9876543201),(169,0xcb9a876543210),(0xc8b7625140,0x87a9cb2103654)] 2 b13_7_0)
abbrev t13_8 : Nat := 0x20b0187007f10740878087807800780078015800e001c001c00
abbrev c13_8 := certify 9 P 8 13 t13_8 hosts14
def b13_8_0 := c13_8 33 0x2ec8f2bb6822ed216c03541f17de1fc25893f01e1a3c326073c87090d1400a06bd0f1c02183a6804439dc00520ea60d4367872f219a210441f903d058209845188621 0xffffffe4000001ceeffd000000000f37b400bffffffffc4ee5dfc00000000007500f00f780007801def10f087fff8801cc03c03de0001e0077b97b4d9bd9d04f37b0effff0dc32c3d06c472015e38721de0001bbfcd029957cc2a1e8052048308e0000ffffeeff0f40041f0a469f5a093c3c04403d07f08062c015fd9e028022fef0095e02201887f0805f80270047838c8188000705e5a3bc1780003e04690caea3 (by decide +kernel)
theorem h13_8 : Good 17 9 P 8 13 t13_8 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(16,0xcba9876543201),(135,0xcba9786543210)] 2 b13_8_0)
abbrev t13_9 : Nat := 0x10b0087007f007f1074087807800780078016800f001e001e00
abbrev c13_9 := certify 9 P 8 13 t13_9 hosts14
def b13_9_0 := c13_9 32 0x2e4042c033cb00b54c03653005a2c0363affc7e1317d0f1fde1fc25893f0185f145863f0c988cd039e234500298c5033f074d00882c130aa68d4130983d04fe21f451e8631 0x1c21bc43fffde4073fffe000f780079be0001fff087ff89cffff800000001e6f33c017bbfffffc4f3fbfc040007f80d6007dff7fff0101c62a015e221fed59cc7277d8eef04554eb00483c40000000e64383fffffffc400f7b898fffff744637e48c3ef32cce64eee1cf1cf0e4308c38c4471bcbd41ad3c6f20397f99853dc3f9a1bd5ee29c07e0148122a2380083ed2375066206d640763c87f9e023ff9d1e2a08f0f0e3835b1eb106200000569a1bc1780003e04690caea3 (by decide +kernel)
theorem h13_9 : Good 17 9 P 8 13 t13_9 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(16,0xcba9876543201),(169,0xcb9a876543210),(0xcb8732,0xbca9786542310)] 2 b13_9_0)
abbrev t13_10 : Nat := 0x20f0387007f18700878087807800780078015801c001c001c00
abbrev c13_10 := certify 9 P 8 13 t13_10 hosts14
def b13_10_0 := c13_10 25 0xef87787f095b8fc0776ccb480f5186cc872a00543c700848f081bb0db638be006a00d249a43348168841033e19041608221 0x8d3777bd10f3334ee0f61fcb10e2eef3bbc003fc3bc80000ee4839e32d58a0000f677d88007170001c6712e28c44aabbb770e31ff0011e5953a0cc436967984700007c0041f1107ec6a0927c55ef0e43803fb0047e02801688d0905fb57342d02107ff6004bffd402dfd6008620a5de17cf2077718705a04692caea3 (by decide +kernel)
theorem h13_10 : Good 17 9 P 8 13 t13_10 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(33,0xcba9876543120),(16,0xcba9876543201),(135,0xcba9786543210)] 2 b13_10_0)
abbrev t13_11 : Nat := 0x1190087007f007f1066087807800780168016800f000f001e00
abbrev c13_11 := certify 9 P 8 13 t13_11 hosts14
def b13_11_0 := c13_11 27 0x300bbcc02eeb00ceec0191300bf0c02eab09474fc07864c4c4998503ae62a5004988d151a919d002826102f7066c1c088f9054260e440e827f 0x13bff3c07c387bce2c400c3f83c7844e7fffc00000000037b4c012c0877803cefe1fc5a0f62bb037fe01c3fffbe421e79b37483d74334cc8f366dd45e87648bbde400400c37e43a401a955fe37a88e47e77961f87701186fe239ba1b80103f803307fc452c4aa91711c3c03c0cf6f8c60888b541f203500507d4506618c07f043140dbda0de001a041c873c161908e049ace6aa3 (by decide +kernel)
theorem h13_11 : Good 17 9 P 8 13 t13_11 := growS level14 (certifyS [(101,0xcba9875643210),(67,0xcba9876534210),(33,0xcba9876543120),(169,0xcb9a876543210),(0xcb874231,0xbca9786521430)] 1 b13_11_0)
abbrev t13_12 : Nat := 0x28b0187007f10740878187007800780078015000e001c001c00
abbrev c13_12 := certify 9 P 8 13 t13_12 hosts14
def b13_12_0 := c13_12 21 0x175bee5da42df70ff01e193039e4345002c1d3402206ec39d907508821e3c8668c1f203a067c1208421 0x13bbbbdc0004274e2b0044423fffbd8cf64a81778887fb5675d50f3a0195127997b0cb0f41b11e9e378e1cbfcd0291d4fee1a11c0041f0907f5ea8927d52df0e797ff9007bf883c000455a23c01ac40040310aedf0be00010ff34c8318de2216970ef05e04690caea3 (by decide +kernel)
theorem h13_12 : Good 17 9 P 8 13 t13_12 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(16,0xcba9876543201),(0xcb9832,0xbca8976542310)] 2 b13_12_0)
abbrev t13_13 : Nat := 0x87c1183007f007f087c087c178017801780178017800e000e00
abbrev c13_13 := certify 9 P 8 13 t13_13 hosts14
def b13_13_0 := c13_13 9 0x2f07fe03acbaa10e1887101e601dc138a00d 0x8978086000000001f6d39d12efffff603c9b438ddf3bbf0df7910e801e8092fdd00568c13417c000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h13_13 : Good 17 9 P 8 13 t13_13 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(200,0x8ba9c76543210),(135,0xcba9786543210),(16,0xcba9876543201),(169,0xcb9a876543210)] 3 b13_13_0)
abbrev t13_14 : Nat := 0x60b0187107410740878087807830783078311840e0818701870
abbrev c13_14 := certify 9 P 8 13 t13_14 hosts14
def b13_14_0 := c13_14 168 0x68a6b9a5a68697139af6b46973c1a5cee6c1c89b07c42a2e4985c5ca983b9af612aa492aaa2f22a2bc2b2df4aa50c266066aa5302b2e84bfd23affa2ebfe9028d786bff052ffc24bff09affc1e9981a2a941eacb78a6711069737affc702af8830f9e0c5095526c1fe58559f4c60c4fd3388515170055f614cc0613303060c13d849e71515bd849f01578757e4695527f584ae05f91c880f364cc06584ae35f91c559e6e34b8791f7cff0dc6bd9fafc8d0409812b2dbeaf2062b3f64bff0490241ec27c8309f3ec258da62d24c293330a4d2c293c30a6b8c256d30a6d6b7ee4b0a6b2c29d3262d26aa9752b3f94c238bb095aeacfb0bcf1e13e3546ad0566e54d83703609f4d7b8860c4e946c425f915d463b7612dd154ea05f925d8313951b1058317a4c59e13168f157ec87f5955729ac55b44360f0559779385150aa8175318ba4129ebe0abf507062a91541aaa15bc3679157088ec1cc4299843389e510f8a2b1710aee0504ea989511a8e650dc2ab45360a2c5419aab855e08bd107ca58fd10ea81d509a297501e8356fc2a31a601d445b8834336a24d059a39370fa9e31 0x800000000000001d400000000000000ea000000000000007541322ffffeacce730efd96fffff20369cee1d200154f271000000000000003aa77fffffffd800de1e801dbffd7e24e673ffc4800553b9c544cc777fbab349cd766711008a99738800000000000001d400000000000000eb000000000000003ba89917fff7566739aecdd000115332715687969786f37873c000000020a254bbc4b43c863c3b800000000000000ee000000000000007581221c291a1bf03afdbbc7adcbc82071800000000000001dc00000000000000ea4003c3bfdc0000e6424a3e0021799ce66e016f3cebed54e70000000049477e0010009ae7738fe7f3bfffebf0071fbbf1ba0bc16d43aa8f6f2360292e0717831a5285e79a6bf0d002dbbc44333aafe8effff8fe0739a02e20000e03f271397fd9d08de001bd32d6c2ff9be6738ad42934816b122399f60000000000039a52019719864007100a001000022e073f10006fffee9036b94a8d1caad3a871d4d5622d78714673d6fffab3301b893a948002a667f23b9d4c2a21c74000a007797d137d2fb84c81dfbd5cc0007bc00daa02e1e400e04e07521e61bbfee1e00731ec47a2899d6ce737fcf8200000001bd7d86265de02cc9cc5ce378004123cdab1b8f313fcdffc7552a80b9dc9265e73ea488538e03a21bd6b1c967fd1d9cda550004b004f681c6013ed1111146938faca0afff3d980df344c517fd52cb9c4976752ef75a6938b4243aaf43f7c53981e75ea05a33991d4c068458fb50849cd7ffffaf0880001cc00000000000000ea000001e0000000751827cf00004a036ee7d821ffffb6039800000000000001d40000000000000077000000000000001ddbf913e7fc2f7b9cc80dd83007a109388bcc6f00082449b4f80010ffbf7ef1ccf867000070b99388c4c6f00002449b47b7c0000000401cffffffff8028dcfaae1eeedf510ef372a94e87ae55675b9e676989687153acacffc4bb842399d4878000000000001ee35943aaf43f75c3c866449996f1a219d45c80000cbe8398ebfbc220017e87fc75443ffffc65780c73ef954caef0b444733b78877b96c00d258a05e1064a911c499d62df36a0034fec877dfffabbc71b4e79e5956f7d4e3371b1d6eef8940e68200bddff61fd87526ad537cde400d2ac7ff348462c90e611110000dd59844c42efffe3954dbfc000000000001c4424480443fc1a9cf3843ffbbc3ccc1cdc044f3554599a38a0ffc93336e1e359d2ef30eef0c90713e31d4316b2385bc0241f000012f384b0487e324f390c455f4ac343bc003e01ab360000808e2e1d2631049000310ef7880006a12bff168451e000201eb3c7bc86ee0080179cf47fe008e0001d30e10e1af6e87790f7dbbb4b0ede9c1b043fbae2ec3306f8f062878f490779403c01bbf40015de3b4e19da8683ed88e1fdde01b80003ee0288570027bcf9640e561b7786a4d6500c7bc5c42f0e370a1fc4b071770873c3823e1b85b9815bb863c314461c433d41a2a1abff400199b6b64313ec6c16f737885f4088056753ec86700268d0fd60e72849ec5208778444041530e6421a2 (by decide +kernel)
theorem h13_14 : Good 17 9 P 8 13 t13_14 := growS level14 (certifyS [(169,0xcb9a876543210),(135,0xcba9786543210),(101,0xcba9875643210),(84,0xcba9876453210),(16,0xcba9876543201),(0xcba89732,0xbc87a96542310)] 2 b13_14_0)
abbrev t13_15 : Nat := 0x70b0087107410741074087807830783078310840f0818701870
abbrev c13_15 := certify 9 P 8 13 t13_15 hosts14
def b13_15_0 := c13_15 131 0x4c15f1f910280aad201a5280ef5a02ac680f121f808c80693201a40534a6206f848179d1db33c97e78a60a8c941ef2fb84ec18a5a509a2c18aa2fd98c7e021a1efbf00f8ab62f61f3966f414d1f66b514a5a182ac2d7307352968da2fc8d27e023b0740a97e7930734cbf23930521455a75b09ef6c293330a4a8c29acb073a6c29a3b0a74cc7a6ab5de613e35849e74a04153054360c4e90159a40566583139612b5d02f37612b4502f314bf3b92fcd6612b68fc8b75f915d8317a4bf35d84b1b2ac8495b0ca426580db3945c178c4d78467104abedc3c16704454610b80a54e8c153971b804715cc25186370847228e2718b904760cc455c231984370c465098bb01660aac4518aa11d621aac15486b9885330c6310ce298c666083e505ea9075226c41dc81a48fe2168312a41f850064d807a0b3413ea22d 0x1000000000000001de0000000000000077000000000000001dc00000000000000eae5e63f3fe1925ce646867030079b693bf01ef0000000f35f0fe10fffffff139805ec43e871e7871cfb60bbfffda00e25f18d785e3d221c5fffffa020effffa000006035f100000000000039d33c000d5dcddf279987ffe5446441ce3000000000000001e600000000000000775fd1ddfff1fb2073405c44001c09c0e24007bbffdc003ce71275ff8899575a75b892a700027559bd6767e3ffed000dba53178ffffd5537afe0029dde2a221d400000000000000eb63e2a11c71f786d2c34f1ee38caf6733b19c800002b24e2da26368422965ce692ece4bdeeb4d275000000000000003ab7f2eeeff85f0039e8a621b007c76739afb377afffeccc9d41250fffffe8ce6ff5ff9ea11132003a9006e9fff700003992890bc9f7358839ce3bbcb6669f9a7157f0014e7355110f20000000000000075000000000000003a800000000000001d583cc6fffc7a3c1ccf867200070b8838800000000000001d400000000000000ea1b1ce50de38fbc3baf3e31af21c70443dbc411116eefebc0ee8af5dcf10fdc8875de4a21c8927f547332d8002ccbb4844f3fffffdef00003396043dbfffa040710000020c000032affde100052ff139ffffff7bc0000cf7c00004243dc06d3fffff7b80000d381c44448417040e66bbbb80025440d7c400007fffbfc0e67817776f778081c4000008300000cabff443c0148000e611110000dd5987fdeeeeffff22a9cd9689d7887cf6738a697629778209939dcb63ba44d404fb9c00011d9679619d4f3d84108e1d20000023fdff80b400e10c7d0885fe1fc0a600508fcfc885a0b40f9acc11e01f04ec6a0d30e780833e1cff107500784bd041d5c2fc2bf6f38530606600008d7930e01c901884e91f1c19e23e00011dff1e001de000119c46564441afc38862005ff067e266217b4000b41dd987096fc8bfc376813920f155222800074c344386a0001dd800a003be47c0ed111dc2c7b60ed6235181c87635fbc625a06ee05f3c22a17bd21190d7f0fe10cf80f84b14e70a5d8404a1808857bbd7f70e6ffe08c0081f237f5e06437530e621a2 (by decide +kernel)
theorem h13_15 : Good 17 9 P 8 13 t13_15 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(16,0xcba9876543201),(101,0xcba9875643210),(84,0xcba9876453210)] 2 b13_15_0)
abbrev t13_16 : Nat := 0xe381187104710470878087807801187118711870e380e380e38
abbrev c13_16 := certify 9 P 8 13 t13_16 hosts14
def b13_16_0 := c13_16 70 0x5ff9216fdfe5ff9157e4a761279d5e3c361200984b285729cd598c557905155194611c3d87feb9444c26d3aff6fcaf1683090a6bfdc52ff716c26d8309bf0c18c530908cbfdc3afc948c189cb090a4c258fb09656c27022ff6dec18bf3095b4c2427b0630ec2700b09002c265a2a9d76bf0f3305d5cbf0eeb05d4a3fb68aa8c62ac98a238fd1abad6fb415e1f9976ab05d64bf0f52fc3d2c17589020e41e4239943b0a2e541da1b841f2826d165a28f5df0b9e5 0x776289aade69571ce521d71d021aa551effff3af88040509cc03f2b97aaaaef4ea936ce78eaaa6767581bffe80638000e27e40017f9c8000e702066769ef08893b9819aaef32d998dfa7e6550ccd2668e67c50733f32ccace617be26fe21cd5378ba0cba84778cccee821995aa400000e6f3002a5da22221c5b431a9717777787711a81316665c8873017fff00420000e25ac1b3da7858a6d6bdaa697a23bdce3bb99aadd111110e6000000000000001e54ffffffffb0821ced866566af26ae0ead62259c197ade1c54717d1110b98838a69a3255d9f1c539ffb19fcc92f2211d4aae32af1447ab53c8c0003bfff8210712ce801adde219e1df006f7e8ff9ff938efe4205bfed7d8de7d4ffe5226336a9e6b87999667038f83cda99a3eca202a21d4b7fffffffbb449cdaa9edfa5159e1af7a7fff0fe98ef73c81e2d2331ddd9e43d8dced21e4cd61f1d7fc000434000ba00f0efffef2d113b81000085800174e7088870030889ceacd491f6cccef077c11aff141100003af0f14dbeef1110716f30d14110eef473867987077888636fffffff00000035876b9e3c554778399615d426ef1554df0feeef00027881d755c00088071ff00010d0002e8c997cf288ecd6716307ab70591f4dbcfcfcdad212c225ce0cf69c69c1ca802e8fc10574db8e0c65c28c48c24da85310d413fcfa0ec7dc615490c444c27752ca861a2 (by decide +kernel)
theorem h13_16 : Good 17 9 P 8 13 t13_16 := growS level14 (certifyS [(181,0xc5a9876b43210),(84,0xcba9876453210),(67,0xcba9876534210),(169,0xcb9a876543210),(135,0xcba9786543210),(194,0x2ba9876543c10),(33,0xcba9876543120),(16,0xcba9876543201),(0xcba897524130,0xbc87a96210543)] 3 b13_16_0)
abbrev t13_17 : Nat := 0x7f0387007f08780878087817801780178017801c001c001c00
abbrev c13_17 := certify 9 P 8 13 t13_17 hosts14
def b13_17_0 := c13_17 23 0x7e03901ea2eda02bb6852ed792c25892b2ec64f3f1ab07a783342bc4a21e323c22bc6c30650cde48b483682610c4207fe80ea01d 0x306f117781996669e7ff800082140006f8007fff778846673ffe0001f771069bfe4c399a0aa155e77eb988ccaeefecd0f39e8c443e89a9103b9ec5aa2a1486eddd5efa8806b3300100712442c7aba047000842d4234866613606c0238065e9428497f867863cc41d7f7ff863f0ef10c57c0a88d20bbbc0000f511100003f6ca86421a2 (by decide +kernel)
theorem h13_17 : Good 17 9 P 8 13 t13_17 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(152,0xcba8976543210),(135,0xcba9786543210),(202,0xabc9876543210)] 3 b13_17_0)
abbrev t13_18 : Nat := 0x87c1383007f087c087c087c178017801780178017800c000c00
abbrev c13_18 := certify 9 P 8 13 t13_18 hosts14
def b13_18_0 := c13_18 11 0x5e0ffc0759754565d48870c83880f300f601dc138a00d 0x5978068000000001ecf8ac87bbffffcfcfad02632c1e7be777df72f621d002d0125fca00acd82a82fffe012c000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h13_18 : Good 17 9 P 8 13 t13_18 := growS level14 (certifyS [(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(201,0x9bac876543210),(152,0xcba8976543210),(135,0xcba9786543210)] 3 b13_18_0)
abbrev t13_19 : Nat := 0x50783087c087c087c087c07830783078307831782087c1878
abbrev c13_19 := certify 9 P 8 13 t13_19 hosts14
def b13_19_0 := c13_19 151 0xc29acb095a2c258fb06302c29b13095b4c2590306304bf24fb062fec24f3b0a4dec29d5309644c29d9b09646c29d5b096563630e901e5a3d661902f6ac24efb0a4cec18c3afc94e3fcd490268e4097c90370240de9102694b7eff308e0cbf252309f1cc2594306314c29ad3095a43d6630ff34c4090310351c4097b0ff2b0ffd7033a83b8880fc8c61b1868563ba156cc9853a4612cf1853c440da04fc8c94056a58535360c66d84b3940df5d037c540df5502f4d3f2321015a83f22d90159640d9e10367640b7b8787d0fbe13e1d7e4b55bf83d6fdfb566e4d5930b3b8874d7fad3b887cee20d3f2314fc8b340ac550339f40ce75783f0f9dbf830d8c6a2b1dc959b8c40ddd1015ac40bd29852605f92e18319840bba502f3140ddc50159140bcbd037b940df51037c240bd3102f3a40def1037ba40bcc9015ab40566502f4940bcdd02ee140ddad037690e619c6278c471a86650cd318e471c826d0c7b18d437082e985cb03b41f281ed05ea19c413c80fd84eb01f611ee3f1c3f387d6f16de1d 0x3c00017ffffe80d7ccb333488f8b61fffffc045e1e1978665bc84737ffffe8083ccb333488f8b61fffffc045b60d5bbffe864073ebbfffff80a2cd152e8bd6a984fffffb0208923ffff58882f4efcccf3348738b6fff0ccc332de323bf333ccd21ce2def0ccc332ed4135f334ccd21be2d90f0ccb3322f33399f329bbc61ce31b9e2be0442bbfcdfc0eef113ec1186951174ffff7ba38ffffff00f779566aa49b65f443ffffe40a2001c1e3ffe01c0e637ffffe4096cd332c2ebb52f9fffff60218d5dd11df3152e71e66799a439c5b3fe19986647c64733e653778c39c63f77af8110a00036d23bbc451ae4619a1800194445b24f387ffffc0125a5779a64ab65ffffffe01e8fdbbba32c4b45399eefffff8029b3a4e5ab353b31dfffff204156aa4213d222e527be58599bbb065b2ea72f7803b3cb1dd2f63baa3bd592d1ef117910ab0ee5f75f800001815fca44245e0ba71ae88bc743de2230dfffff2041212ee79177049c73a22e5d11f6c8c2fffffd01f82f63ba1db359c49f76ef8932af105ff5800001013d04a24c46444269ce889a7376cb330bbfffff808ef4bb9b44cd23c1c400008442800bac44daaaae53984843fffffb0aba9b553899958b379ddfffffa051f6224219c605b3bbfffff7ca28ceae9122a60c602219a43d20cfeef32c2ab48caae75556da71a2269d999a64c2bddd962664d70d7a269d998678b7be80040000050d6e74eec933408d275666699981be4c208887c0107d3330c4447439ad999a666618f30d4eeed3332700696800233bbbffd2f80b2d00046ce659996de60c7ffffffc1ffffffb41d8477759999ac935d1112eeeed1261214eeed33334ee737bffffbbbf800d348000000000001c4008887fff8819acef0000010bcf083cef08cef964da61effffff011fde1dedd59b6c4da199e22a6413cc77c0000080977e2a6d220d3e50e66e800a4ffb22b0208673588d63bc31f7fffff808e7ffffee9061b32aa2b366e59cc38004bffde3c03de001ba2261d999ea4c3c17fffffde3ddcdda944cc2c31be90008cefff2dc024fffd30e1da4459ba474ac31fffffff0f4374c4bb16dccec0da38dc40041f037478623747e083d2bff052aff013e023d40d415c7585831f21fe403b2a0282b004cfee1eb4beadf6c4900607dc03b0ae004dfeaeb0cd1006d36234a1c943c2100607f96161486fe1a7b08f0000461cfce0ce1278a3ccbf208888885e03ccd0100d400179530e421a2 (by decide +kernel)
theorem h13_19 : Good 17 9 P 8 13 t13_19 := growS level14 (certifyS [(182,0xc6a987b543210),(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210)] 4 b13_19_0)
abbrev t13_20 : Nat := 0x8781387007f08780878087817801780178017800c000c000c00
abbrev c13_20 := certify 9 P 8 13 t13_20 hosts14
def b13_20_0 := c13_20 12 0x184b125e038fe5510f18af1b019bd116922d0c42098670f81ff 0x117adc87be8ec10ebeb4a4790d443ab5b8612daa46a0ce646550d42480780831fa59a16fe7ff85e05e6217976c8cde4191100003baca86421a2 (by decide +kernel)
theorem h13_20 : Good 17 9 P 8 13 t13_20 := growS level14 (certifyS [(201,0x9bac876543210),(152,0xcba8976543210),(135,0xcba9786543210),(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201)] 3 b13_20_0)
abbrev t13_21 : Nat := 0x70783087c087c087c087c0783078307830783178018781878
abbrev c13_21 := certify 9 P 8 13 t13_21 hosts14
def b13_21_0 := c13_21 110 0x3d63ab06314c25673095aebf253b09656c18c38ff352c18c130963ec29a8309644c25940f598cc18c0b0a7423630eb062fcc29d21f916cb7eff206750c238330a4c0bf2521026948179d206ee881be2b09f0ec2568b0a6a640796b09646bf24fa02b3281b40b093be4097cb095b481774b093cec256910240c7e4641dc41a6bfd6bff19fe560fc8c94056ac55b32612cd959b8c40df5d02f4d3b8881015a84056590367840b7b9783db18e0bf2591dc43e7e4629f91668158aa0673eb7f049b18da563b930f9d64c2d015ac40bd3087ff0632a80ac8a05e6281bdcadfbf681bea206f8481bde205e64817a4a05e6e81770a06ed63c3e7984f188e359c62199631a86e185ca0f9407682f50ce301b613ac23dc7e387d6f16de1d 0x181e1e68799a617c7b787865e19967a11de8d2221d2a4ccae9ec8d93df0f14cf0c77001841fffefd6ce326d804bb7fc949c600718dfffa000388f8e0c000516635e807fd52225dc44ef318333596ea958e649f3329a455b937f000020000ee035c008aecfff400039bfe7aeffff41e35893a68bccce6c54ee7bfffffffdc000e6d176d0ccce5bc3790ba24bcccee510ee4423bbbffd4424e7bdc4440003c18d608ffffaef7fe53795688883c8708271e9cd32e1bbe6936c4f46f0d54465cde003083fffe0001c77ffff7ffe9881ad9a7a585d6a25f56bba23be665a8e3023fffebbb7fd0e654bc43fb0d52aa9e6c012acef265814eb7e2cd0c1bc5b237ffbfff1c420000dfc0bbbc0003c00d641a7bbfffda60d6ce9556acd2b4c66f771117387eef3b902fff78667000399ffe0000000021e795add80077913ca1dda55a7ff8b774361eef700087287ff138908fff78d7800039e356f056ccce8a7104a44245e02f29be88bc743ef1130fffffffffffff071da197bbfeade4473ee3ec5c401537de7bf5800000893ffe6b5ffffa779ac87fffb00000001cea023c4000164e6f4ff6f7fffffed1bc1fffffdc47acbba1c4ccf4c9bd054eeffff6de348000108670017519d652acbcb98f3fffffc88a922160e667a64d6833bc53b3334b9c6817b7ffffd340db0743109333535075c17ffffffd380d2000022162005d4732caab7512633fffffec82655ddd6aaaae34e6f7ffff777f001a6900000000000038c099e669dddd924efc822004221f7d8750fffbb000004336f800000348fc00013ffffec0d7fdd9bffffc8665de221de221660073f000000691cfffffb0209a765547782dcb39a3bffff7ba8000de000042214005d62269555b224c20000eef1fee6ee86265d954de00004219c005d288b53290f566300000068fca5776545aae7b38af590d258d3a3ede5a2d0a4e8af906b2d4c30877bfa43a1bb403503508ed2fc1e82125d0410adfeb4b0cf554f618981b0e8392878438038461bff400023873f5033849e28f32fc822222417ccd0100d400179530e421a2 (by decide +kernel)
theorem h13_21 : Good 17 9 P 8 13 t13_21 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(16,0xcba9876543201),(182,0xc6a987b543210),(101,0xcba9875643210),(84,0xcba9876453210),(67,0xcba9876534210)] 4 b13_21_0)
abbrev t13_22 : Nat := 0x1d0783087c087c087c087c07830783178217821782087c1860
abbrev c13_22 := certify 9 P 8 13 t13_22 hosts14
def b13_22_0 := c13_22 118 0xc23aa30614ec2516b08ede815bf309458c295c309ff4c2969b09fbec25668ab736c2969206dc4c252430a6b02b21330a75240c10ab37fec2933a06812c295b9b001cc29332067dcc27ef0f57d6bf25ab0a5b681beab0a00481bdd101f2cc258f2b37c8c27c71f918cbf1e630a78840d7d309ff281b638ff19cc18cc3094a0817a5202b52c1857b0967240937a067e0c27c69affe6c2523a05cae81a05a06d923cfffe2e06dda81beb9b002080a5f202b5081b3c15905ec278d9dc43ab7e91af07b5ffd4fc7db3f23150339f3631a8ac7de566c816fe0c1b1509036e440def1034142b2129851f440d045036e140dee5037d440dba959b9356701cd801940b97d02f4940ddad0376961f343ee1e2634c8e990c720e3611c869d473286760cee18d817b01f607c82f9853b87d6f46de1d 0x30f0f343d3bc1eb3bf0f0cbc2c43e1539c70000328ccf435f39f3329aa5dea39a900008e67ff635af560ccca46552c3dc05ffffaf10d4039fe8000143bcb00df017fffebc7b900e64ea000050e11c03bce000c6519a06690598e770d872b863ece00003f1bff469f30198c254a3f47348885e16166ac19ddfffffffffffa01cc000000001efc038c90000216ddf435b36ffffde7324c39c70000328ccf435c7fffdf1cc06ccef80001ec73fd0d6e4dffffe6f39fd3bc3000028cd6f435c0c3ffff5ca786ceefbfffe78587d0d766300602c00cb378700005e8a0f835878e1709875e983987000067897f835a9ffff79767d7358c00010d2f1f8696d678b1736b2c50f2a80001d9623d8d72efbdeaf0aeed6752600010f8efee6b1b423b9e2653e4e2640002519abdcd766f7106b99089379900009066ef735b3fffebd32030692c00013d2dfee6b3521671240a25c9dd700006d891fb348a938668976d7539ae0000ed111f6693a7b94a4bccc8563e9900009466af735d9ddc5dae64224de640002419bbdcd601c0024ac446ace6dd1178eeaaa206d4a0000211ffec6b63e7739daa28673a9700006f88ff735f71700092def29c3dfc300006e580000012c0000e6b3ffff44cbbd4d6f8000000000059c600005d9a2005fb1c44d22661cf1bc9cc548866b5f34c0000cb33400be0ceae4e66260c6d3bbb2b662b359c597fffddea1fa9aca6800021e6b151cce7fffeb194fb1ae3111129cd10a34ee3888944d948039d58ccb2cb34c069885800bd9ccd33335ca18cfa3bbb4cccd461ce900000000000038801110ffffff43593c40000437a21079cffffe231dfe329e200001221a047102c00063fffff3790bfcc7800000c738004d7dffffda63ffc65de22221c1fff66737086800dc0b00018c3eccccdef545339bbbc005e76889a73887ca37e01210fffff8435ff6f780000181949bba4887784e34886800b5222ddd223d518c843fffff38aab3b7bb34cccd8d618000196667e1a672dbc5f728240b8d809815c758d0310f1b061ae81a41a1dc00c214c04852d691585845c0133a6b0a4011e80df6483fe0f2101b11fdcc5b06b6b0a0a6fffe00cc3912abc824f18c5dc641999c201ac00199530e421a2 (by decide +kernel)
theorem h13_22 : Good 17 9 P 8 13 t13_22 := growS level14 (certifyS [(182,0xc6a987b543210),(101,0xcba9875643210),(67,0xcba9876534210),(50,0xcba9876542310),(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(113,0xcba9816543270)] 4 b13_22_0)
abbrev t13_23 : Nat := 0x1f0783087c087c087c087c0783078317801780178018601860
abbrev c13_23 := certify 9 P 8 13 t13_23 hosts14
def b13_23_0 := c13_23 100 0x7a91560b7458308f60c299830a960c2c984a30611dc880f9961277d84aca1507f455b9e6128bd84a4a564ddd84b1b611de9036e47f836bbc3206828b7e9330a3e881a05b0a3e2808f00febf07e3ef206fae81bde205702815c4b0966cc278d9f919081b76b062f4c2523a02982817a6205e64c23b8afc964bf1e7b094a68171fa02b5681731309e30c18caa05cb227a8d0f3fde0f80ad41dc43e7e462958fbc6c636ab26fe6c0081dc26ab7f049b00325642530f9d66c81037d440bd250376b40bb84d8c702b20bc7e047c88e310f0b18c435ac2354f228e541cec09d872b8e1415e81bf807b02d41d8c2f1003c9817ac6951d2a19c6f0ea18d 0x800000000000001d400000000000000ea000000000000003b800000000000001d400000000000000ea1e0000e01dff3e7580dffe75c41a0073fcf99d52ccf171bd047ffb03000001cf283066a52aaa999eeed99a265a42f06f4499946696f441bc28222212e9441e9eeb3ffffdeee224077000000000000003affffff001ef0035f000000ffe110039970a8cef5400c98ef9991888d66637d3b901f329de327de39f8e19ac86b48e2715fc000023fffca73fffffffe0001e6b8ffffbe3985899df9e000115bc08077cb7a2204ef2199be8fff999a6606638a8bcf6634eef068ee61b80017a25e08e7c0000000384b4d6a64f166a2234689e68ffff9896626f38dc650f4c9dcaccdee86957088009a8751b43ffde265618e24c780048335389c6faff43b2f15133895971c4daa7a2639b9fde1d5bd5aa61d43321e1d8dddbd9cf80001000f7701acaf4000ece07178777144a7be1ffcddcf2a529d4007779338f6003083fe0000f1c5b1dde421c19d69cd9a5e582c3d45f265dc22419a9a4e221623128999ab4e79d555dc419f99ce67d48715294e770e78ceb007f9af2033bd4c9ffece00174717804222221f80007bea087bbffff7bc73f5f5622000124473050600000104ef3aa07399c887798939d200000000000071960010effeeee53ac7f7ffff7800b8cef1787767b9a86037be311111def31c3983b3bc443b0c09b4f89887778987f38c1d9de221d9de4df00000000000141c48acaa88f77b466fe1a22017e65de1bf566b8888779308433ffffffcafbf7bcc000007cd7b5655447d9aad37af590d24f5c13ede12c92c358b84c2b0a1b4ba1ed80d815b457fe0008f2535538769a83b83c45000a9a7b4a7788e7002fe0e614d8a61cd01c1c607fc2e41a4223d7376c198000005e35050565cafb06650037df22017ad874158f9cb27988fc003000e7cea52a508bcea322890511100003f6ca86421a2 (by decide +kernel)
theorem h13_23 : Good 17 9 P 8 13 t13_23 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(16,0xcba9876543201),(67,0xcba9876534210),(50,0xcba9876542310),(182,0xc6a987b543210),(101,0xcba9875643210)] 3 b13_23_0)
abbrev t13_24 : Nat := 0x3f0783087c087c087c087c0783178017801780178018401840
abbrev c13_24 := certify 9 P 8 13 t13_24 hosts14
def b13_24_0 := c13_24 24 0x6121298317a40def1fc0f09c508162cb09636c2712af07d668b4aca154235439e0cd601ea33102e701c403b8271826a1cc4718a10d 0xf0ffff8e21e061398d99b9ddca66720cfe198462243cd82c4f70000000000000f3bc72de88845e664879d4fa7fbcbb3c131dda0c623102f1ddccfbe18854c77ab00378ca444cd4bbaa2e1f4b7c4c43bc4b4301ed9e4c4c152d54beeb7def0ef823872f0df184953c63a0dd000000cea5d982f0005d5f9a0ae0006f37eb801ca07ffe19878b49f4c492f8c9dce436ca86421a2 (by decide +kernel)
theorem h13_24 : Good 17 9 P 8 13 t13_24 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(182,0xc6a987b543210)] 3 b13_24_0)
abbrev t13_25 : Nat := 0x9f0783087c087c087c18600783078317001700170018601860
abbrev c13_25 := certify 9 P 8 13 t13_25 hosts14
def b13_25_0 := c13_25 15 0x1851f47d8381bea2f079b2bdc7b1a02b1f78416fc40ddacd9d8340b5011a061461fc03d 0xe5060ccca55552c3d9ea9110f152664d0ff38d62230cda23987d03ddfefc220019c2f03fffedeef003cb668ccf8cc000783d878ee79dd3322271c68eaac045ddaf0f3c00007fffffbcd73954933c1f097dc6ffa400ccb3bb50cc3865ce52248000005e0f852870a3 (by decide +kernel)
theorem h13_25 : Good 17 9 P 8 13 t13_25 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(113,0xcba9816543270),(16,0xcba9876543201),(67,0xcba9876534210),(50,0xcba9876542310),(182,0xc6a987b543210),(101,0xcba9875643210),(0xba9685743120,0xcab6549871032)] 2 b13_25_0)
def hosts13 : List Nat := [t13_0,t13_1,t13_2,t13_3,t13_4,t13_5,t13_6,t13_7,t13_8,t13_9,t13_10,t13_11,t13_12,t13_13,t13_14,t13_15,t13_16,t13_17,t13_18,t13_19,t13_20,t13_21,t13_22,t13_23,t13_24,t13_25]
theorem level13 : ∀ h∈hosts13, Good 17 9 P 8 13 h := by
  intro h hh
  simp only [hosts13,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h13_0
  · exact h13_1
  · exact h13_2
  · exact h13_3
  · exact h13_4
  · exact h13_5
  · exact h13_6
  · exact h13_7
  · exact h13_8
  · exact h13_9
  · exact h13_10
  · exact h13_11
  · exact h13_12
  · exact h13_13
  · exact h13_14
  · exact h13_15
  · exact h13_16
  · exact h13_17
  · exact h13_18
  · exact h13_19
  · exact h13_20
  · exact h13_21
  · exact h13_22
  · exact h13_23
  · exact h13_24
  · exact h13_25

abbrev t12_0 : Nat := 0x7f007f007f007f007f0f800f800f800f800f800f800f80
abbrev c12_0 := certify 9 P 8 12 t12_0 hosts13
def b12_0_0 := c12_0 125 0x27c6c917c4c857a241abb3631593e3888be3842bda20d621b18d0f59a87130e36fe61b3ad8a8b785127a280b211e2d08cf3c4345c2a2e2944a0ca02da478bd233d390d194e262e6dfd53675f9eb374ff36e7c6753daaf9cb2bce37326e8572afae95391ca360a4813f409ac200908f9e007353a2b3f41cd47cf9dca802274099e959f34abed254e5328d8892052ce597671ba5374319f1a04f6ad67f9c3367611b7f60e26347ace0280b8144a18a8b90467aa23c6010d1a0abecc54e5028d87120520e597071ba2374301f19f8f6ad07f9c0409b2200938f9e18735462b3fa159a24e67b67cda140071a047e48358e42bdd22f8f93e394d8c6ef80d048e48247881361401259f3c24e6a86567f139a671f3a51003ac812ec2b3be303da0f643d88f583d50f523d30f4a3d18f41fff8761fd47f49fd17f43fd 0x3c000000000a7c000000004d6800000011f3bcc0000000bbfc400000000006de00000000053e0000000026b400000008f9de600000005dfc400000000006be00000000053e0000000026b400000008ecdf300000002ff00000000135a000000047de9800000015da0000000472c00000000a3fcde43000000037f0000000025f00000001177880000000abc00000004568000000013ef8880000000bbc0000000097c0000000455f9000000015efdf300000000038f0000000025f00000001177880000000abc00000004568000000013f7a2400000005fe000000022b4000000009e5800000000167de99100000001af800000010f8000000009ad0000000002b96000000000061d8800221e66699f80000000014f8000000009ad000000023def300000002dbf2110bbc334235f000000021f00000000135a00000000057b11100000002ef000000021f00000000135622000000057e000000043d8800000013cef79fffffffb1af800000010f8000000009ad0000000002bd8888000000177800000010f8000000009ab1100000002bf000000021ec400000009eef79fffffffd9a7800000010f8000000009ad0000000002bd8888000000177800000010f8000000009ab1100000002bf000000021ec400000009fbbbd000000000d7c000000087c000000004d680000000015f800000000005f2c00017bbbbbcd3c0000000000b7c0000000005568000000013f8000000047c000128444414d3c000000087c000000004d680000000015f800000000005fe0888800000619d5555699999ef34d55552ccccc0a693c00000000030d3c000000087c000000004d680000000015cb000000000030ec40015377778cfc000000000a7c000000004d6800000011ef79800000016fbca77c9ce77db480e0380fff81d01c07ffe0e80e0000fef81511a4177780001e88880001d800000007e00000001f800000007e00000001feca86421a1 (by decide +kernel)
theorem h12_0 : Good 17 9 P 8 12 t12_0 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(33,0xba9876543120),(16,0xba9876543201)] 6 b12_0_0)
abbrev t12_1 : Nat := 0x81007f007f007f087e0780078007800780078007800f00
abbrev c12_1 := certify 9 P 8 12 t12_1 hosts13
def b12_1_0 := c12_1 8 0x781fe03870c43901ec03f08e6005 0x1077fffffffff89bd7951bd3fb73df6f9967e9e8093561d056a14fc10e50006d697cd4d2476ca86421a2 (by decide +kernel)
theorem h12_1 : Good 17 9 P 8 12 t12_1 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(33,0xba9876543120),(169,0xb9a876543210),(152,0xba8976543210)] 3 b12_1_0)
abbrev t12_2 : Nat := 0x83007f007f007f087c078007800780078007800f000f00
abbrev c12_2 := certify 9 P 8 12 t12_2 hosts13
def b12_2_0 := c12_2 9 0xabee4783fe03870c47103cc07709c600d 0x80000000000001b600000000000006f9751bd3bbf39f6b10e801e8092fdd00568c13417a000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h12_2 : Good 17 9 P 8 12 t12_2 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(169,0xb9a876543210),(152,0xba8976543210)] 3 b12_2_0)
abbrev t12_3 : Nat := 0x87007f007f007f087807800780078007800f000f000f00
abbrev c12_3 := certify 9 P 8 12 t12_3 hosts13
def b12_3_0 := c12_3 36 0x6cea4400f120077cf598424c17401182003bcf6a9a8022714c7d1fe694f0fc09983e036c6190b2b7157e04abf08812df03b657894878c5e10b844ed2bc6c18cb2328ccb13284fe23e8057b8c3d18f601d 0x4000000000000038ffff0087787bccf3c0537788b444d6fffd3331cbc2fedfef4cccd44435ffff00bbbc438cf3c053744477c8d7c3fc03fffc400d67ffd817778001a5fffa2a9bd785fd9be6777862886bfffe221e66697de1089dde19999ac044469aafaef34a88722a9f4f06174ef00a0017126b000000000001e36ffff15377340bfc7a8e24debe2db7877f84e2163f3d02380183e51b8b067fbf842d79c0231426d243b2c4a691711c3c03c0cce60b401cffb3fda008e00000565d5a217e60c0940041f2f81511a436ca86421a2 (by decide +kernel)
theorem h12_3 : Good 17 9 P 8 12 t12_3 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(169,0xb9a876543210),(152,0xba8976543210)] 3 b12_3_0)
abbrev t12_4 : Nat := 0x181007f007f087e087e0780078007800780078007800e00
abbrev c12_4 := certify 9 P 8 12 t12_4 hosts13
def b12_4_0 := c12_4 8 0xf80de07870c83901ec03f08e6005 0x9d12effffff6319438ddf3fb73d5719967e968093569d056a14fc10e50006d697cd4d2476ca86421a2 (by decide +kernel)
theorem h12_4 : Good 17 9 P 8 12 t12_4 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(33,0xba9876543120),(169,0xb9a876543210),(135,0xba9786543210)] 3 b12_4_0)
abbrev t12_5 : Nat := 0x183007f007f087c087c078007800780078007800e000e00
abbrev c12_5 := certify 9 P 8 12 t12_5 hosts13
def b12_5_0 := c12_5 9 0xf07aafb93e03870c87103cc07709c600d 0x494f0f77ffffb01cfb176880000501af57303d3bbf39f6f10e80168092fe500568c13417a000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h12_5 : Good 17 9 P 8 12 t12_5 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(135,0xba9786543210),(169,0xb9a876543210)] 3 b12_5_0)
abbrev t12_6 : Nat := 0x187007f007f0878087807800780078007800e000e000e00
abbrev c12_6 := certify 9 P 8 12 t12_6 hosts13
def b12_6_0 := c12_6 27 0x1e1f17f0f37422957e10f8cc67cee5132dc1f3bb8f9b5a813307c06abf02076caf1290f193c2578d8619686568b466f60f486d0984a3d188601d 0x1a0420000000006b00000000000001bc0000000000438dbffffffffffbc8d6000000000000037bff400bbbc000cfa005ffa2220006d7fe80177788719e8017fe8887791ac0000000000000da29e1eeffff6f0379438ddf4594a37710eff09c42c7e7a04700207da85680cc508b480ecb129e060470074426c092fc7cc83500058063ffd402d307448332d1de0bc0001f2f81511a436ca86421a2 (by decide +kernel)
theorem h12_6 : Good 17 9 P 8 12 t12_6 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(135,0xba9786543210),(169,0xb9a876543210)] 3 b12_6_0)
abbrev t12_7 : Nat := 0x383007f087c087c087c078007800780078007800c000c00
abbrev c12_7 := certify 9 P 8 12 t12_7 hosts13
def b12_7_0 := c12_7 9 0xf07fc06abee4870d07103cc07709c600d 0x290068000000001c57d90f77ffffa79cd60f3df3bbf5016f10e800e8092fed00568c13417a000d9b7f21416496ca86421a2 (by decide +kernel)
theorem h12_7 : Good 17 9 P 8 12 t12_7 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(152,0xba8976543210),(135,0xba9786543210),(16,0xba9876543201)] 3 b12_7_0)
abbrev t12_8 : Nat := 0x387007f08780878087807800780078007800c000c000c00
abbrev c12_8 := certify 9 P 8 12 t12_8 hosts13
def b12_8_0 := c12_8 21 0xf0faafc23e0373528399f3a04cc0e6a3e1cbf22afc08af1290f1a3c2578d8c19466f48b506d098462107fe01d 0x80000000000438dfffffffffffbc8d60f2eef0000f0037ff0000fbb8834ce58890f60887799c55346689aa7ccd38ff0000df200031adfdde15d96488deb079efa2ec41ab78858fcf408e0020fb50ad219984d813008e01a7a50a127fc33c2fe620ebfbffc31f8778863be0544690400000003f6ca86421a2 (by decide +kernel)
theorem h12_8 : Good 17 9 P 8 12 t12_8 := growS level13 (certifyS [(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(152,0xba8976543210),(135,0xba9786543210)] 3 b12_8_0)
abbrev t12_9 : Nat := 0x783087c087c087c087c07830783078307830783087c087c
abbrev c12_9 := certify 9 P 8 12 t12_9 hosts13
def b12_9_0 := c12_9 131 0x812ec400eb1fe538ff2987b4f63da7a1eb1b0d9c9c81a84408fe2047e9001cc800e43fc2e1ed010ff3387b5443d65e1eb2e8d9d3c6ce9c3630a206ddd025de812ed400eca0075cff29e7b4f74099ea0089cff33e7f99d3daa39ed514f597a6ce9f40dbd206de1025e0801da409ac200908ff3747f9b83dab11ed580f59b06ceba40df1a04d6d026b280245401219fe6ecf6ac681bcb40de4a04d05004566c62f3675b9b3ae4f59aa7acd73daaf9fe6dd001ce811fd40d42a06a1d037cc81be4409ae200918d8c586c62e3675b1eb350ffc1c80f2440bd6205eb8f59726ce9b363099b184502f5680f23407909ff834ffc167f5833d895a06f20f6a907f9a0401142008a90267c8134036315958eccac76255b292a5099e0f87cde7171e5c7539e4e7573c4ef133e46f933d46f513f42fd31f467db7c67f197e65f58fe63f587f5e3d 0xf000000021f334ccd21be2db41e0cfffffd327b41ffffffc01fe20e000000059fd3348665bcaa6b7ffffe808348468fffff9724d211fffffe008201c0000000a7aad33348954b61c00000004d7ffffe80ff80f841ffffff10b3c078fffff7021feaaab332dea635bfffff4041a42347ffffcb926908ffffff004100e000000053d56999a44aa5be000000043fffffe01eb41e0cfffffd327b41ffffffc01fe20e000000059fd3348665bcaa6be0bbffffe4083c0000000127959e66911f96f800000010ffffff807ad07833fffff4c9ed07ffffff007f8838000000167f4cd21996f2a9adfffffa020d211a3ffffe5c934847fffff8020807000000029eab4ccd22552df05ffffff00f5a0000000473e193c665a8666b7ffffe808348447747ffffcb96e908ffffff00413ce0000000532b3c8b556a8863a4000000093fffffc0104384d58333295554b0dbc177ffffc810780000000249fff80ffff66135f05dfffff20413dd000000005b43067d777c8019f80000000473ffffec0829426af9998ef19751a510900000002cffffff00410e133778665bc365b7ffffe808348468fffff9724d211fffffe008201c0000000a63f0bc6443aade37ecd0cccde992dbd60000000517ffffe808348468fffff9724d211ddeb9a93344dee73666699998240c3c044111107020960000000494ee4f111131063a2225dddda24c2cb95341dbd04d6d7ffe800043ffffffe1ef10fd001117ffffff87be439e99b124044027800002b1005ff7804a200bc0098002e1bbe12df1243ffff83737f1401a431000000dc444442f01ffffff86a0388888806f33400003d530e6421a2 (by decide +kernel)
theorem h12_9 : Good 17 9 P 8 12 t12_9 := growS level13 (certifyS [(182,0x6a987b543210),(101,0xba9875643210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(169,0xb9a876543210),(152,0xba8976543210)] 5 b12_9_0)
def hosts12 : List Nat := [t12_0,t12_1,t12_2,t12_3,t12_4,t12_5,t12_6,t12_7,t12_8,t12_9]
theorem level12 : ∀ h∈hosts12, Good 17 9 P 8 12 h := by
  intro h hh
  simp only [hosts12,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h12_0
  · exact h12_1
  · exact h12_2
  · exact h12_3
  · exact h12_4
  · exact h12_5
  · exact h12_6
  · exact h12_7
  · exact h12_8
  · exact h12_9

abbrev t11_0 : Nat := 0x7f007f007f007f0780078007800780078007800780
abbrev c11_0 := certify 9 P 8 11 t11_0 hosts12
def b11_0_0 := c11_0 69 0x2bc7c91378d58c177d62cd809139cd590977df2cd92a47052f3fa4d69389726ce8cc030a91ca4bd10935c8e2611b3ac300d4a47352f459c4c5300da6cebd26baaab625349899c28e6a21cd294cddea68c555a3aab6b534aa99c4ce6a69ccd84cd3ca6781557b2ab6e534b099c58e6a81cbe54cb56a63b55501966cc2efc46ac9122753c06af1a95e4160f687b23d61ea8f4c7a1ff8fea7f4bfa3fd 0x200000000000065e00000000053e0000000026b400000008ffbbcc0000000c7c000000000a7c000000004d6800000011ff779800000018f8000000012f800000008bbc4000000055e000000022b4000000009ff78880000000c7c0000000097c000000045de200000002af0000000115a000000004ffbc44000000063e000000004be0000000002aae10fffffff531f0000000025f000000000154e110000000b30f000000021f00000000135a00000000057e000221e66697f80000000014f8000000009ad000000023c0003bbc333331f000000021f00000000135a00000000057e0002a6eeef17f80000000014f8000000009ad000000023c0003ab2222231f000000021f00000000135a00000000057e0002f7777797f80000000014f8000000009ad000000023e0007422220c61e000000043e0000000026b4000000000ae688880000059844446aaaaeef30d7772aaaa20c6152ce3d5cad15b01c07ffe0e80e0000f97c0a88d21800000007e00000001f800000007e00000001feca86421a1 (by decide +kernel)
theorem h11_0 : Good 17 9 P 8 11 t11_0 := growS level12 (certifyS [(101,0xa9875643210),(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(33,0xa9876543120),(16,0xa9876543201)] 6 b11_0_0)
def hosts11 : List Nat := [t11_0]
theorem level11 : ∀ h∈hosts11, Good 17 9 P 8 11 h := by
  intro h hh
  simp only [hosts11,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h11_0


theorem table : ∀ i j : Fin 11, bit t11_0 i.val j.val=true ∨
    (i.val < 7 ∧ j.val < 7) ∨ (7 ≤ i.val ∧ 7 ≤ j.val) := by decide

end OMA.TriangleCover

open OMA.TriangleCover in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro C ht _ alpha ha hb
  rcases h11_0 C ht (Fin.castLEEmb (by decide : 11 ≤ 17)) (by
    intro i j adj
    rcases table i j with h | ⟨x,y⟩ | ⟨x,y⟩
    · exact h
    · exact absurd adj (ha _ _ x y)
    · exact absurd adj (hb _ _ x i.isLt y j.isLt)) with found | ⟨g,free⟩
  · exact found
  · exfalso
    apply alpha (Finset.univ.map g) (by simp)
    intro x hx y hy ne
    simp only [Finset.coe_map,Finset.coe_univ,Set.image_univ,Set.mem_range] at hx hy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have ij : i ≠ j := fun e => ne (congrArg g e)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ij) with lt | gt
    · exact free i j lt (by simp)
    · exact fun adj => free j i gt (by simp) adj.symm
