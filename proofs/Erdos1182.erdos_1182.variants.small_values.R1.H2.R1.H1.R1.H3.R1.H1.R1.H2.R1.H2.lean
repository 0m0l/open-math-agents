import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @joshuaburkhart
-- H2 := ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →     (∀ v, C.degree v ≤ 6) →     (∀ I : Finset (Fin 17), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 17))) →     (∀ i j : Fin 17, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →     (∀ i j : Fin 17, 6 ≤ i.val → i.val < 11 → 6 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →     ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →       (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-! A finite covering argument. A labelled part of a triangle-free graph on 17 vertices is extended
by one vertex with neighbourhood S; inside S all old edges must be absent. For every template and
every S a checked instruction either embeds the nine-vertex graph into the complement, or exhibits
7 pairwise non-adjacent vertices (excluded by hypothesis), or maps all remaining edges into a
template with one more label. A relabelling of a template that keeps its edges carries covered
neighbourhoods to covered neighbourhoods, so each template lists generators of such relabellings and
only one neighbourhood per orbit needs an instruction. The covering framework follows the merged proof
of `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2`. The search starts from the
11 labels the hypotheses describe (6 and 5, each independent). -/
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
theorem level17 : ∀ h∈hosts17, Good 17 9 P 7 17 h := by
  simp [hosts17]

abbrev t16_0 : Nat := 0xd090b05004f004fc0c28036403ac032083d383007c007c0b28074803f00f080
abbrev c16_0 := certify 9 P 7 16 t16_0 hosts17
def b16_0_0 := c16_0 11 0x1c07008140c17c016d0005008c40821024dc084101204209f 0xb010a47f11407fd6e0047fbfc2ee00a0b20fffe9a81c2bf7bdffabfb15403ff7dff09bdefea00e4301441882e6cde0f73dd800310c00ac70310aac (by decide +kernel)
theorem h16_0 : Good 17 9 P 7 16 t16_0 := growS level17 (certifyS [(220,0xfecdba9876543210),(84,0xfedcba9876453210),(0xfea932,0xefdcb9a876542310),(0xd5c4a3927180,0xfe54b32016dca978)] 1 b16_0_0)
abbrev t16_1 : Nat := 0x183c3930404fc0c3c0c3003f003f404f183c3930c6c0c6c0a780a7803f003f00
abbrev c16_1 := certify 9 P 7 16 t16_1 hosts17
def b16_1_0 := c16_1 6 0x48404013b0203402c100844005f 0x20eabc885c42b8391f882510ae1c5560f823fc8ddc41ddae8f05e010c8e814cab (by decide +kernel)
theorem h16_1 : Good 17 9 P 7 16 t16_1 := growS level17 (certifyS [(203,0xfedbca9876543210),(169,0xfedcb9a876543210),(230,0xf6dcba987e543210),(50,0xfedcba9876542310),(247,0x7edcba98f6543210),(84,0xfedcba9876453210),(216,0xfe8cba9d76543210),(16,0xfedcba9876543201),(0xcab9f574e362,0x53da9cb842f7e610),(0xfdec87b65140,0xdcfe6a978b103254)] 2 b16_1_0)
abbrev t16_2 : Nat := 0x1b0c024e014d80c380c3003fc031a032183c783007c007c0e480e4805d003e00
abbrev c16_2 := certify 9 P 7 16 t16_2 hosts17
def b16_2_0 := c16_2 8 0x4044070f28014207302106011f008446005 0x21083f44329167ffe880018057de9741f8442af89cacfa1141ee7980fc02c9000015fd87f180659562ca41881a4 (by decide +kernel)
theorem h16_2 : Good 17 9 P 7 16 t16_2 := growS level17 (certifyS [(203,0xfedbca9876543210),(84,0xfedcba9876453210),(50,0xfedcba9876542310),(0xed9810,0xfdecba8976543201),(0xfac5b49180,0xaed54f1076cb3298),(0xa6c3b2d1e0,0xf01326987a54cbde)] 2 b16_2_0)
abbrev t16_3 : Nat := 0x228a0b0c8145003f40c3003fc03160328834283817c017c0d44074809d003e00
abbrev c16_3 := certify 9 P 7 16 t16_3 hosts17
def b16_3_0 := c16_3 7 0x255038036e80010050420054047c0211 0xa2564e056da2d87e10aa8218fddf83de40affeffc30ffc2b8020febc010ae4000056013887194cab (by decide +kernel)
theorem h16_3 : Good 17 9 P 7 16 t16_3 := growS level17 (certifyS [(202,0xfedabc9876543210),(84,0xfedcba9876453210),(0xfedb8721,0xefbcda9786543120),(0xedfb9630,0xbdecfa6879540213),(0xfd98763210,0xdefcba8967542301),(0xc5a493827160,0xfed5b43210ca9876)] 1 b16_3_0)
abbrev t16_4 : Nat := 0x38503a40c40cc105c08320334033103a083cc02c07c0878021c130c20f041e08
abbrev c16_4 := certify 9 P 7 16 t16_4 hosts17
def b16_4_0 := c16_4 9 0x4412850c030f8027c0025022040409009040181 0x388f58d6c8855884e923ff485b00060fc5ef8b2058425eeef90234015c1bf0e6f10e2cc8fe3f7c88fdf00400086029ccf235cab (by decide +kernel)
theorem h16_4 : Good 17 9 P 7 16 t16_4 := growS level17 (certifyS [(0xdac8b796e5f42130,0x45a87d6cb9ef0123),(0xfde695a4b3c28170,0xd6f234510e9abc87)] 1 b16_4_0)
abbrev t16_5 : Nat := 0x4980454020e010d00d3c023203110328824482807c0cb00b04070802d001e00
abbrev c16_5 := certify 9 P 7 16 t16_5 hosts17
def b16_5_0 := c16_5 6 0x8036c801101104400500c7c0409 0x230f02007c4d41ff0401effb7f007e015507bc1007a0000056011c68290cab (by decide +kernel)
theorem h16_5 : Good 17 9 P 7 16 t16_5 := growS level17 (certifyS [(0xfe7632,0xefdcba9867542310),(0xdc9810,0xfecdba8976543201),(0xbae7f654,0x67dcab98ef453210),(0xb5a49180,0xfedc541076ba3298),(0xe9f8a5c3d27160,0x8923b5ef10a4cd76)] 1 b16_5_0)
abbrev t16_6 : Nat := 0x2d08045a8254014d80c3c025202b9032083c782007c06181d28034824b041e10
abbrev c16_6 := certify 9 P 7 16 t16_6 hosts17
def b16_6_0 := c16_6 3 0x281bf008c41831 0x47818e813cc0bbff01b277e816622216a2a4cac (by decide +kernel)
theorem h16_6 : Good 17 9 P 7 16 t16_6 := growS level17 (certifyS [(0xcae8f653,0x68dabc9e7f345210),(0xc9d85261,0xfe89bacd71243560),(0xcb87f231,0x2edbca9786541f30),(0xe5948371,0xf5dcba4316e98270),(0xeca84210,0xfcdeb89a76523401)] 3 b16_6_0)
abbrev t16_7 : Nat := 0x29a0e140246010d40c3402be02110328824283807c0c14194407080ad001e10
abbrev c16_7 := certify 9 P 7 16 t16_7 hosts17
def b16_7_0 := c16_7 9 0xe631232c021108014004500485011f004fd8627 0x28762f7f48d8b6110021f83e2bf400358021f5dffcc61150ff9f007bf997ddf0422bae0441a7c49f95ea5f34d2a839a838c1a5 (by decide +kernel)
theorem h16_7 : Good 17 9 P 7 16 t16_7 := growS level17 (certifyS [(0xb9d7f651,0x6e7c9ab8df143250),(0xf5a48361,0x5edcb49371fa8260),(0xbad8659473c2e0,0xf082ab4d35697c1e)] 1 b16_7_0)
abbrev t16_8 : Nat := 0xd0c045a0654014d80c3e021202b9032083c782007c06181d280b0824b041e10
abbrev c16_8 := certify 9 P 7 16 t16_8 hosts17
def b16_8_0 := c16_8 6 0x905808f24044401900114812f 0x412db5d173a2cbbe2747650c59801f13e70685b8647e7be128b3d17833f08606986f2c0eab (by decide +kernel)
theorem h16_8 : Good 17 9 P 7 16 t16_8 := growS level17 (certifyS [(0xe5948371,0xf5dcba4316e98270),(0xb8c76450,0xfed78a9bc4063215),(0xfdecb9758463a210,0xdcfe92b453786a01),(0xebfac98574d26130,0xab29efc541870d63)] 1 b16_8_0)
abbrev t16_9 : Nat := 0x38602b40c414810dc083202b402b5032083cc01c878021c116c030c20f041e10
abbrev c16_9 := certify 9 P 7 16 t16_9 hosts17
def b16_9_0 := c16_9 11 0x10073c023c011112c0c0805011040019404040221208bc0121 0x52e0d88a784f346c5ac545c5b077f1e8c4300fff03388358bb4e105b1effff2f426811b88fdea059cffcfee011fdaf93dc08b80030066019ccf2b5cab (by decide +kernel)
theorem h16_9 : Good 17 9 P 7 16 t16_9 := growS level17 (certifyS [(0xb8c7f450,0x4ed78a9bc60f3215),(0xdac8b796f5e32140,0x53a87d6cb9f0e124)] 1 b16_9_0)
abbrev t16_10 : Nat := 0x15a055405510b0c10c3602a1033f020083ce82007c0e280948150838e042a0c
abbrev c16_10 := certify 9 P 7 16 t16_10 hosts17
def b16_10_0 := c16_10 6 0x204040a2900054014f000640281 0x17f94875b3185b1736039ac26ba3fc723117db29127e145783e0d6b3fe0b20390a8730cab (by decide +kernel)
theorem h16_10 : Good 17 9 P 7 16 t16_10 := growS level17 (certifyS [(0xf5a49371,0x5edcb43816fa9270),(0xedcb97863120,0xfdebca7698541032),(0xfad8e654b2c0,0xa6802f9d7e453b1c),(0xdbf9c8a753e24160,0x92b8d7fca0315e46)] 1 b16_10_0)
def hosts16 : List Nat := [t16_0,t16_1,t16_2,t16_3,t16_4,t16_5,t16_6,t16_7,t16_8,t16_9,t16_10]
theorem level16 : ∀ h∈hosts16, Good 17 9 P 7 16 h := by
  intro h hh
  simp only [hosts16,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

abbrev t15_0 : Nat := 0x1c300c7005f00c7003f003f403c6838782007c0178017803f007e007e00
abbrev c15_0 := certify 9 P 7 15 t15_0 hosts16
def b15_0_0 := c15_0 17 0x19863024082207a806bb0310068841601e620110130a801405020461018f8037f41c60181 0x23adc030023b1641831156f530611c1fe436a424ccc8decac259600d872ff5a388e0060feda05431fc3a7db0fff7ea382047e9e96e873efffe17e7f0905fc96507c64533306661eca864219d (by decide +kernel)
theorem h15_0 : Good 17 9 P 7 15 t15_0 := growS level16 (certifyS [(219,0xebcda9876543210),(169,0xedcb9a876543210),(16,0xedcba9876543201),(67,0xedcba9876534210),(0x86e5d4b3c2a190,0x542310678edbca9)] 1 b15_0_0)
abbrev t15_1 : Nat := 0x3c300c7005f00c7003f403c403c6838782007c0178017803f007c007c00
abbrev c15_1 := certify 9 P 7 15 t15_1 hosts16
def b15_1_0 := c15_1 18 0x20c21421b64184284bc06101500bd8076c0cde200d011080a04039e04a1018f81044201a0181 0x696a3fb0efae65d2988a2066ad5a2388bf6f3b449c492a1c1892dd8c957212437141b48470f5d74ed11ffdffe1881fc2019da60a85e2877857cf82de0e7dfc3c2fc00023ef961e6d2288888001dca864219d (by decide +kernel)
theorem h15_1 : Good 17 9 P 7 15 t15_1 := growS level16 (certifyS [(219,0xebcda9876543210),(152,0xedcba8976543210),(67,0xedcba9876534210),(16,0xedcba9876543201),(0xcad9b8e7654130,0x79a8cdbe5610243)] 1 b15_1_0)
abbrev t15_2 : Nat := 0x35800c7005f00c7003f402740272838782007c0548054803f003f003f00
abbrev c15_2 := certify 9 P 7 15 t15_2 hosts16
def b15_2_0 := c15_2 12 0xad01a308c7806102110808301403b6040d804f80a0404820181 0xc70d026c449d97f870de4de22037b647c4073413c5945897bc025bd04512dd88ee11defdf01880383f9a0442df7e2984b22ca864219d (by decide +kernel)
theorem h15_2 : Good 17 9 P 7 15 t15_2 := growS level16 (certifyS [(219,0xebcda9876543210),(152,0xedcba8976543210),(67,0xedcba9876534210),(33,0xedcba9876543120),(16,0xedcba9876543201),(0xcad9b8e765,0x79a8cdbe5643210)] 2 b15_2_0)
abbrev t15_3 : Nat := 0x1b08003f404740c3003f40374037083c183827c027c064c037803f003f00
abbrev c15_3 := certify 9 P 7 15 t15_3 hosts16
def b15_3_0 := c15_3 14 0x20aada033611840840442040d062880706017601218057c047c042202c1 0xe102ddae849e1b80d7222f9a08006f0cf0000e43da15a0624cd892246049b634b641e81b8bd304490ffa9f2111ec1be14b4e02ef0f400004b7c80006604e9c6aca3 (by decide +kernel)
theorem h15_3 : Good 17 9 P 7 15 t15_3 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(218,0xeacbd9876543210),(152,0xedcba8976543210),(0xd9a8c7b6e35140,0x39768dacb10e254)] 1 b15_3_0)
abbrev t15_4 : Nat := 0x108700c7405800c7003f003f003f6838382007c0178017806f006f006f00
abbrev c15_4 := certify 9 P 7 15 t15_4 hosts16
def b15_4_0 := c15_4 13 0x481f04183204bc062101500290d6c401a409f01408088741c60181 0x772a3d0372f805701093a640eb3023aaacde9c025988785f808fcd744b10450e40fd2211dfcff90ce00a10f250085fc91f1c0a4533306661eca864219d (by decide +kernel)
theorem h15_4 : Good 17 9 P 7 15 t15_4 := growS level16 (certifyS [(169,0xedcb9a876543210),(152,0xedcba8976543210),(219,0xebcda9876543210),(67,0xedcba9876534210),(33,0xedcba9876543120),(16,0xedcba9876543201),(0xc6e5d4b3a29180,0x54632107cedba98)] 2 b15_4_0)
abbrev t15_5 : Nat := 0x11c300c7403c00c7003f003f403c6838683817c017c017c03f006e006e00
abbrev c15_5 := certify 9 P 7 15 t15_5 hosts16
def b15_5_0 := c15_5 10 0x100a4d032581a81be01e62011321280d8406de0461 0x1202db0db11fff8000008b36984d85127009005adecc6c3533765b8811fed07f88047bfa779073800000660506ea8ca3 (by decide +kernel)
theorem h15_5 : Good 17 9 P 7 15 t15_5 := growS level16 (certifyS [(219,0xebcda9876543210),(169,0xedcb9a876543210),(118,0xedcba9867543210),(16,0xedcba9876543201),(84,0xedcba9876453210),(67,0xedcba9876534210),(200,0xed8ba9c76543210),(0xa796e2d1b0,0x21c0768a9543edb)] 2 b15_5_0)
abbrev t15_6 : Nat := 0x182300c7405c40c4003f003f003f2838382047c0178017803f0067006700
abbrev c15_6 := certify 9 P 7 15 t15_6 hosts16
def b15_6_0 := c15_6 8 0xce01830171c06040d2010804bc007e2011 0x1c25be41a8af5eb4391111d82e11f7376585512e039305bffc00a7e041806a048d6e6aa3 (by decide +kernel)
theorem h15_6 : Good 17 9 P 7 15 t15_6 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201),(169,0xedcb9a876543210),(152,0xedcba8976543210),(0xdce74130,0x7cdba98e6510243),(0xedc7b652,0xde76a98cb243510)] 2 b15_6_0)
abbrev t15_7 : Nat := 0x3c1003f004f00c3003f403e403e483c583027c027c0378037803f007c00
abbrev c15_7 := certify 9 P 7 15 t15_7 hosts16
def b15_7_0 := c15_7 15 0x1304218300e300758039c8022207300a08801418622009009fc027c18a20649 0x76a37989a12c66128628478614a16fff00979f977007a030d40b623a39c50b6de5fac1cb493b4310d63ab0d11cbe7f50cc4210221cc82610d0f7fff880088a08c50a6ea3 (by decide +kernel)
theorem h15_7 : Good 17 9 P 7 15 t15_7 := growS level16 (certifyS [(218,0xeacbd9876543210),(152,0xedcba8976543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(0xecd5a493827160,0xc5eb43210da9876)] 1 b15_7_0)
abbrev t15_8 : Nat := 0x182900c7405640c6003f003f003f2838382847c0178047c03f003f006700
abbrev c15_8 := certify 9 P 7 15 t15_8 hosts16
def b15_8_0 := c15_8 12 0x8c8de680f38074001110083064180b025b011080f5c4212015f 0x1e81018e989219e1f4c223809608317688000721be135142385f100e808eaccb9b918978e01d27c71e00fff9f0e0988b7ffa8066048cafe6a3 (by decide +kernel)
theorem h15_8 : Good 17 9 P 7 15 t15_8 := growS level16 (certifyS [(83,0xedcba9876345210),(33,0xedcba9876543120),(169,0xedcb9a876543210),(152,0xedcba8976543210),(0xdce740,0x7cdba98e6503214),(0xedc7b65231,0xde76a98cb241530)] 2 b15_8_0)
abbrev t15_9 : Nat := 0xb05004f004f40c2003f403a403a083d383007c007c0378074803f007480
abbrev c15_9 := certify 9 P 7 15 t15_9 hosts16
def b15_9_0 := c15_9 13 0x1a9141c0220888059e065e030902c05ac19ae2101109b805041842209f 0x1fdb97503d6a5176f83ba19a68c11eab0ca0ce949b618c5c013c399cd3f85f84b086c61d611ef1d9206a31631e076c0157f7ff8072009b130e40367ec8aa4 (by decide +kernel)
theorem h15_9 : Good 17 9 P 7 15 t15_9 := growS level16 (certifyS [(220,0xecdba9876543210),(152,0xedcba8976543210),(84,0xedcba9876453210),(32,0xedcba9876543012),(0xd9c8e65240,0x698badc7e203514),(0xd5c4a3927180,0xe54b32016dca978)] 1 b15_9_0)
abbrev t15_10 : Nat := 0xb0c004f004f40c3003f40334033083c383007c007c0748074803f003f00
abbrev c15_10 := certify 9 P 7 15 t15_10 hosts16
def b15_10_0 := c15_10 18 0x22e0614056619884044402cf030818ab80c7a0641012206b03bc43f60c410602c047c042200ff 0x3c015d9d53c74228568260d7cb0505b560660664d2cd066f7df6f0e402fb6c37802214a2344423cb2212a1049106e33e5892a8f58e43dd601e00721dcf9e0212400004bce41051645ea864219e (by decide +kernel)
theorem h15_10 : Good 17 9 P 7 15 t15_10 := growS level16 (certifyS [(220,0xecdba9876543210),(152,0xedcba8976543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(16,0xedcba9876543201),(0xd9c8e65342,0x698badc7e325410)] 1 b15_10_0)
abbrev t15_11 : Nat := 0xb11004f004f40c2003f402e402e083d383007c044c0378037803f007480
abbrev c15_11 := certify 9 P 7 15 t15_11 hosts16
def b15_11_0 := c15_11 11 0x12040822210127019310d3886024100a0c06cc41e6209f 0x3ffd802d0478f7d043778ad59411e1fda14828beea0f400c10afbf27f1e25e1519d1a117bd84c2f238e07c611c0367ec8aa4 (by decide +kernel)
theorem h15_11 : Good 17 9 P 7 15 t15_11 := growS level16 (certifyS [(220,0xecdba9876543210),(152,0xedcba8976543210),(50,0xedcba9876542310),(0xd9c8e650,0x698badc7e043215)] 1 b15_11_0)
abbrev t15_12 : Nat := 0xb14004f004f40c3003f402b402b083c383007c044c0378074803f003f00
abbrev c15_12 := certify 9 P 7 15 t15_12 hosts16
def b15_12_0 := c15_12 13 0x42102409834c9c064101110080904881b00bb0602c02be023e0211 0xb0016c039669fca0736bdba8a8239000740c4f7437ca340003b3882b51711d3948294b12c39fd7cb447010e9eea11ef01f80cc00004a05c6e8aca3 (by decide +kernel)
theorem h15_12 : Good 17 9 P 7 15 t15_12 := growS level16 (certifyS [(220,0xecdba9876543210),(152,0xedcba8976543210),(16,0xedcba9876543201),(0xd9c8e652,0x698badc7e243510)] 1 b15_12_0)
abbrev t15_13 : Nat := 0x190c004f40c340c3003f003f4033183c383007c007c0668066803f003f00
abbrev c15_13 := certify 9 P 7 15 t15_13 hosts16
def b15_13_0 := c15_13 11 0x204442027b034f01881cc088224053002c0046023e0211 0x499ad56d847e6e2e06e228710033808f333e539d897800379667680e475cbac3447ea36de4e22b5163ce0f400004a05c8e6aca3 (by decide +kernel)
theorem h15_13 : Good 17 9 P 7 15 t15_13 := growS level16 (certifyS [(203,0xedbca9876543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xd8e65342,0x68cba9d7e325410)] 1 b15_13_0)
abbrev t15_14 : Nat := 0x1914004f40c340c3003f003f402b183c383007c046c0278066803f003f00
abbrev c15_14 := certify 9 P 7 15 t15_14 hosts16
def b15_14_0 := c15_14 22 0x3042081172218624442031d035b81a780c14820481006d8103440e60421809d88414c00a0141808f80844301a200d 0x2b847c43525fff05f11e74fff3010c40ddb8908a3d78a0877bc9fa803dfe476bb6229000200d5650cae1b12ca4da85b6213e01bff25a55b1170006c5e891a83f12b86140fff31d3fb88bf3cdfc6445bd296e072000025e873fc8b22d551000396a864219e (by decide +kernel)
theorem h15_14 : Good 17 9 P 7 15 t15_14 := growS level16 (certifyS [(203,0xedbca9876543210),(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xd8e652,0x68cba9d7e243510)] 1 b15_14_0)
abbrev t15_15 : Nat := 0x3930404f40c340c3003f003f404f183c393046c046c0278027803f003f00
abbrev c15_15 := certify 9 P 7 15 t15_15 hosts16
def b15_15_0 := c15_15 12 0xcf87a1014082261011039804dc301a012f80e78084400be08c1 0x7fb72ea37d3ba3e7f0a36ef70f023806d29d288ed2ad85642897fb823fc2f255211781b55c1cc5f238317d16e41ab44704fd1a55c0645b9730a99e (by decide +kernel)
theorem h15_15 : Good 17 9 P 7 15 t15_15 := growS level16 (certifyS [(203,0xedbca9876543210),(169,0xedcb9a876543210),(216,0xe8cba9d76543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(230,0x6dcba987e543210),(16,0xedcba9876543201),(0xea96c3b2d180,0xa132e607954cbd8)] 1 b15_15_0)
abbrev t15_16 : Nat := 0xcb0147005f01c3003f003f28384834782007c01780570036807e007e00
abbrev c15_16 := certify 9 P 7 15 t15_16 hosts16
def b15_16_0 := c15_16 25 0x48210c1086105ac06a0b3cd018519a880e36081540029013442020573481079a004402f6061f012080a040a3e0211006f88034301a0181 0x3ae7b0a4b8043007a0e77500423a82d7fd208f151815d845108f6b9e89264592b58127ffb00007afe82cbf445ffc40168eaae27588e000dfd00238994ca86e0000875b62a18886881a7849bc8823e00af8f0e0b700108f234482f000023ef5c84492288888001dca864219d (by decide +kernel)
theorem h15_16 : Good 17 9 P 7 15 t15_16 := growS level16 (certifyS [(169,0xedcb9a876543210),(16,0xedcba9876543201),(0xed8732,0xdecba9786542310)] 1 b15_16_0)
abbrev t15_17 : Nat := 0x1911004f404e40c2003f003f402e083d383007c046c0378037803f006680
abbrev c15_17 := certify 9 P 7 15 t15_17 hosts16
def b15_17_0 := c15_17 17 0x1a8ad88420ada0090408220a0560799139cc18e048180d9805044202207b8097900c4413e2009 0x1be62f6c58b4353ab02331ebb0e517cf36b447bdcffc6211c3bbe068e12cfffc37904790344703b80204381473468451ba0eeadf404391dfb02b0ce01fe0fc3644b82c479dd0060dfd97f10d2476a864219e (by decide +kernel)
theorem h15_17 : Good 17 9 P 7 15 t15_17 := growS level16 (certifyS [(169,0xedcb9a876543210),(50,0xedcba9876542310),(0xd8e650,0x68cba9d7e043215),(0xd5c4a3927180,0xe54b32016dca978)] 1 b15_17_0)
abbrev t15_18 : Nat := 0x20e010d00c300c3003f40312032183c183c07c007c064c064c05d003e00
abbrev c15_18 := certify 9 P 7 15 t15_18 hosts16
def b15_18_0 := c15_18 10 0x3220621113209840451e0600770220805c4400b8c01 0x888cfaf844980aa1018434001be1acb4f5892224710c709780036000671829861cc47a8638649db530ed9e (by decide +kernel)
theorem h15_18 : Good 17 9 P 7 15 t15_18 := growS level16 (certifyS [(203,0xedbca9876543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(118,0xedcba9867543210),(0xed9810,0xdecba8976543201),(0xd9e85342,0x89cbade76325410)] 1 b15_18_0)
abbrev t15_19 : Nat := 0x215010d00c300c3003f402a2032183c183c07c045c026c064c01f007c00
abbrev c15_19 := certify 9 P 7 15 t15_19 hosts16
def b15_19_0 := c15_19 11 0x4084780610113080e1c0c416600b70240801dc10426005 0x4aff4000ee8003a2003b21b12404373ff44710e3b43b84b4a14a16c00dc00d5fe48018e70f70c391cffd00011c076982b0a4 (by decide +kernel)
theorem h15_19 : Good 17 9 P 7 15 t15_19 := growS level16 (certifyS [(203,0xedbca9876543210),(118,0xedcba9867543210),(0xed9843,0xdecba8976534210),(0xd9e85210,0x89cbade76243501)] 1 b15_19_0)
abbrev t15_20 : Nat := 0x24e014d00c300c3003f40312032183c783007c007c0648064805d003e00
abbrev c15_20 := certify 9 P 7 15 t15_20 hosts16
def b15_20_0 := c15_20 12 0xc9e78748c1e0e10110073881cc08822005009f808c42182200d 0x2fedcba856f06ac19c38d4fc40488e2b03d2b887ee85f1801244316bd6c476d453d073bb8378351d7b5b7411c002be8733c3f23e222110396a864219e (by decide +kernel)
theorem h15_20 : Good 17 9 P 7 15 t15_20 := growS level16 (certifyS [(203,0xedbca9876543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(0xed9810,0xdecba8976543201),(0xa6c3b2d1e0,0x1326987a54cbde)] 1 b15_20_0)
abbrev t15_21 : Nat := 0x255010d00c300c3003f402a2032183c582807c0458026c064801f007c00
abbrev c15_21 := certify 9 P 7 15 t15_21 hosts16
def b15_21_0 := c15_21 24 0x9251990cd34062c1308088305c0422970f05878838c01ce00db0440a004442030011401881104c01220050240810240a6e0821 0x2537edd83d1d5a53da22ba9e2fd588e52da856fd500560001db8aff5e111d99f7650c47d3e7d88711d285285bfbc00403da10db00dd7e5c0a1cf010005fef4743ec451fe6a01a827804e200003c023fcd34850f6004ff080271f9fee0de00008c06c32a90a4 (by decide +kernel)
theorem h15_21 : Good 17 9 P 7 15 t15_21 := growS level16 (certifyS [(203,0xedbca9876543210)] 1 b15_21_0)
abbrev t15_22 : Nat := 0x24b0147005f03c3003f48342838083c782007c01780558036807c007c00
abbrev c15_22 := certify 9 P 7 15 t15_22 hosts16
def b15_22_0 := c15_22 26 0x11cc1e4dc035059e580c801a1f03049d84056419e21014008901c5020a01db061781205001a0841028f82044042200df100683c3c201a0181 0x840eaa3508ea0bffe6c23e4550575117f1bf60f8478000d007266d9286d1243b983f03f7d6360d8228ec2e27588e0234902a2380003e27c33c51075c1cd1108a259c079623c02611eeecc43166a7be1abe3ff83180002300107f234482f000023e55c844922a0000001d88888001dca864219d (by decide +kernel)
theorem h15_22 : Good 17 9 P 7 15 t15_22 := growS level16 (certifyS [(16,0xedcba9876543201),(0xed9832,0xdecba8976542310)] 1 b15_22_0)
abbrev t15_23 : Nat := 0x1a14010d40c340c3003f402b2032183c183c07c045c026c064c01f003e00
abbrev c15_23 := certify 9 P 7 15 t15_23 hosts16
def b15_23_0 := c15_23 17 0x1042f80088408420221d03438782016c00200e740088120440e60821821b9801407420311 0x806004e9bdf9fdc2386adcca084928d2c2b94eefabd0934043b8663bb00d6f127edffa8008a29e1d801fff50ff00114b433618c000d85e495a041fe5a660022802f397308f96d0e06605c6e8aca3 (by decide +kernel)
theorem h15_23 : Good 17 9 P 7 15 t15_23 := growS level16 (certifyS [(118,0xedcba9867543210),(203,0xedbca9876543210),(0xd8534210,0xe8cba9d76325401)] 1 b15_23_0)
abbrev t15_24 : Nat := 0x24e014d005f00c3003f40312032083c782007c01780748074805d003e00
abbrev c15_24 := certify 9 P 7 15 t15_24 hosts16
def b15_24_0 := c15_24 23 0x7280cb80796031e81904041e0e02110806c831d000a404500c0883cc1876044110808220502220409029b88014017e03cf 0x125c2062c11c5ffff15a24f21fbedc1160088ed97e6808e4875b6bb127c3b80003f819f65f22280083e03867f943904931cd1e872d001b20e5f2308e609f806a2fd000c432f3d00047cfec3833ffd40001ed9e9985efbfd00c7e5be08188a0cbe6e84a3 (by decide +kernel)
theorem h15_24 : Good 17 9 P 7 15 t15_24 := growS level16 (certifyS [(50,0xedcba9876542310),(0xed9810,0xdecba8976543201)] 1 b15_24_0)
abbrev t15_25 : Nat := 0x345014f005f01c3003f403a6830083c782007c01780368074803e007c00
abbrev c15_25 := certify 9 P 7 15 t15_25 hosts16
def b15_25_0 := c15_25 15 0x5c80f3e079ad1a408049003641a61065005d802dc090201810120808840422005f 0x227f11241125a000001c86da10dd8497ff77f00435f5869960923e604b151278be0af008bfc000003df97a904622ff7ff85f6bc3dc1b8ff7f786ffc00003577af886204691eaca3 (by decide +kernel)
theorem h15_25 : Good 17 9 P 7 15 t15_25 := growS level16 (certifyS [(0xeb9721,0xbdcea7896543120),(0xdab9e7856430,0x7ac9db5e4860213)] 1 b15_25_0)
abbrev t15_26 : Nat := 0x1b0c010d40c340c3003f40336032183c183c07c007c064c064c01f003e00
abbrev c15_26 := certify 9 P 7 15 t15_26 hosts16
def b15_26_0 := c15_26 15 0x6d5143b0217010f8027fcc0c208210110073a004403822073042082014062204c1 0xa6a0c979516fa58130f0c000003de01e09e13db0db10fd81fca088b10b4f54c23dee2f16f2258a7876007fb2e09e43de1563c4422c000de9a21a0390ee80f01093d8b07c8e45970a8659e (by decide +kernel)
theorem h15_26 : Good 17 9 P 7 15 t15_26 := growS level16 (certifyS [(203,0xedbca9876543210),(118,0xedcba9867543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(0xeac5b49180,0xad54e1076cb3298)] 1 b15_26_0)
abbrev t15_27 : Nat := 0x25c0147005f01c3003f40232838083c782007c05580558074803e003e00
abbrev c15_27 := certify 9 P 7 15 t15_27 hosts16
def b15_27_0 := c15_27 29 0x1e2030830ba20cb8079a034f01c20062e06410101ca820354e802a29e3408081084420220f3400882204400a080580308073c09020261028f8084401be0181 0x44aaf2b43f2de69643b0bb36f7811c5fffd15c248787e886ff4e194b823efe05601dc011f81f4401e90aa0b21c4903cd11cd11f6df284b08a000000c43953ee8047fdffd0bfdf7f05a0000840041093fa0819913999e788feac00bfc452114261aeaaa110d5e991ba1cf8ffe0b700108f234482ff7e58c4922ca864219d (by decide +kernel)
theorem h15_27 : Good 17 9 P 7 15 t15_27 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201)] 1 b15_27_0)
abbrev t15_28 : Nat := 0x34c014f005f01c3003f40336830083c782007c01780748074803e003e00
abbrev c15_28 := certify 9 P 7 15 t15_28 hosts16
def b15_28_0 := c15_28 12 0xb901e6b4690200b20d300c081204048300cf01088027c803a005f 0x8ab044904490e3322b30931db1ae1c1243ca89bf712ecba404377c76852f7ef80c7bdc3dc376fb0086300067e7804a04691eaca3 (by decide +kernel)
theorem h15_28 : Good 17 9 P 7 15 t15_28 := growS level16 (certifyS [(50,0xedcba9876542310),(16,0xedcba9876543201),(0xeb973120,0xbdcea7896541032),(0xdab9e78564,0x7ac9db5e4863210)] 1 b15_28_0)
abbrev t15_29 : Nat := 0x255014d005f00c3003f402a2032083c782007c05580368074801f007c00
abbrev c15_29 := certify 9 P 7 15 t15_29 hosts16
def b15_29_0 := c15_29 29 0xea03e80184204f006410160068c0a6780612110693840940442070f0806c82ad0042402900f5a044441e6017b108081204400a0809029b82084017f8015 0x23be06c60238436784399206110dc65f1d41ca8e0140c4169abff4011c4f675c788a35102f0e4841ff55412d00008c84344037dd40021aa00011cfcfb3e91140041f01fe27f2a588a922cf561ffc809d3b1175f62a18d85e6c0391c30f00011f76ff706b2c220a5f1ffc18c00011953a0619806188fc08e04a7cc9aa3 (by decide +kernel)
theorem h15_29 : Good 17 9 P 7 15 t15_29 := growS level16 (certifyS [(0xed9843,0xdecba8976534210)] 1 b15_29_0)
abbrev t15_30 : Nat := 0x256014d005f00c3003f40292032083c782007c05580368074805d003e00
abbrev c15_30 := certify 9 P 7 15 t15_30 hosts16
def b15_30_0 := c15_30 26 0x39407400908409d00da40641019e01848872c061031068b80844201b20a72012a0045024220f310808208403ce04810204814dc400a8105 0xa402d0b48c4f3f884750fb008723bfffe1ba11f61587743bf48491a17f1073b67406c3d155215a184b7fd680073800847e1dbe201fd0cfb2e91140081f0eff10f311f70200187bba0a68ec45ce3a628722fc100c68fa34c83fd553e61af0e7b8eb11447a7fb83fb3d330bfe74c06988a0cba6e84a3 (by decide +kernel)
theorem h15_30 : Good 17 9 P 7 15 t15_30 := growS level16 (certifyS [(0xed984310,0xdecba8976534201)] 1 b15_30_0)
abbrev t15_31 : Nat := 0x6580147005f01c3402740272838083c782007c05180518036803e003e00
abbrev c15_31 := certify 9 P 7 15 t15_31 hosts16
def b15_31_0 := c15_31 27 0x614dec3c407080120109e90d360641010402c826d41c621014008805ec03b620050337c0c3c0302800d01408088602020211804f8120600820441 0x29bdfb6b4105fdc3f06455775a1fa12391dcc492da1be4422e3af5881dc0112550f19f04bbfbf23f222e5de4d551166a85d90ec44691c1447d6d8a8621d69f9a4239d68bf787feb018ff84508ec00bf03008c0e9d120ede625f0ce7df827ffe4016c00211f8ef90b40181f9fc2616acff84e048b1c6ca3 (by decide +kernel)
theorem h15_31 : Good 17 9 P 7 15 t15_31 := growS level16 (certifyS [(169,0xedcb9a876543210),(67,0xedcba9876534210),(16,0xedcba9876543201)] 1 b15_31_0)
abbrev t15_32 : Nat := 0xa1c0147005f41c3003f40232838083c382007c05580558074803e003e00
abbrev c15_32 := certify 9 P 7 15 t15_32 hosts16
def b15_32_0 := c15_32 25 0x1d403c90184014b40640050789840462e0688e34080a001441e60805830f81086031e04810140c008404c2051f80088084401be0181 0x22eec6bb8126bf3a0acaa40b60ec0657dbda24f9fa3d00f500008ff1b4a1488b335729331257ac00e1c9beba15873fdd9f08e457ae1aa23faa0a1bf116fff500cc7fbfe43700607c073faff08737ff88067e3ff82d00007e00108f234482ff7e58c4922ca864219d (by decide +kernel)
theorem h15_32 : Good 17 9 P 7 15 t15_32 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201)] 1 b15_32_0)
abbrev t15_33 : Nat := 0x10a30147405c01c3003f003f2838481c382047401780178036806e006e00
abbrev c15_33 := certify 9 P 7 15 t15_33 hosts16
def b15_33_0 := c15_33 24 0xc08e680c9c0607070c0282054804242e74002e01cc03e621011079c0206000a0421024f80604071e41010240808840a3e0211 0x71da0986c2486dff7334496a1c21c3b6a5f099011f5bf0a2088bb08afcb44596687ea082000000c677ee8c488a1ae3a99c23819b6a86ffbc002d00007c89b5835447f8c1821e22800990057f3cc02f800042000046eeffe10e7c78705b80084604c70a8ea3 (by decide +kernel)
theorem h15_33 : Good 17 9 P 7 15 t15_33 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201),(169,0xedcb9a876543210)] 1 b15_33_0)
abbrev t15_34 : Nat := 0x11070147405801c3003f003f6838083c382007c01780178066806e006e00
abbrev c15_34 := certify 9 P 7 15 t15_34 hosts16
def b15_34_0 := c15_34 25 0x1e0839d019380c0e16180500f58840602e620f38008a004403b62005218782034030201cf800680a040442410101089027c09020421 0xc9c22ac6c490da9ec9f092d3b84b87780003f0087d15eac2812431cc149ebc594390e94fa9b11c0001f00007c3bbf679c473ad35ef0ffd78695f08b0000460600fafc39186e7d90000e6fe86e0cefd7827ffe4016800211f8efb0b600810f1d0105e046b188ca3 (by decide +kernel)
theorem h15_34 : Good 17 9 P 7 15 t15_34 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201),(169,0xedcb9a876543210)] 1 b15_34_0)
abbrev t15_35 : Nat := 0x22584107005f01c3003f40272838083c582007c05580558036803e003e00
abbrev c15_35 := certify 9 P 7 15 t15_35 hosts16
def b15_35_0 := c15_35 28 0x7441dc80d2e06d6039327ac10405125e0805200a8840502e608114002883cd002201db100284256061e100d00c0808840a3e0211804f8120600420421 0x88d1290a88e2edcfa48125fa008c03e34bea24df4109483f28f4e24cd753f4841c1bf41f622eb530f3111515c2ca1cc000119bea215873fdda508e0000843bbf5f9c473ad17ef0ff312f85beb0a417c45400023018042374f77877fbc802dc00423f1df21680303f9fc0617acff84e046b1c8ca3 (by decide +kernel)
theorem h15_35 : Good 17 9 P 7 15 t15_35 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201)] 1 b15_35_0)
abbrev t15_36 : Nat := 0x26584107005f01c3402740272838083c582007c05180518036803e003e00
abbrev c15_36 := certify 9 P 7 15 t15_36 hosts16
def b15_36_0 := c15_36 11 0x10404100a08111079a0044030201cf028fc027c09024061 0x6d2878cf824e75ef8c888e1d093536238000210eb72962092ff0a461bbfc23b039ffdf41680303fd220f41245b9752879e (by decide +kernel)
theorem h15_36 : Good 17 9 P 7 15 t15_36 := growS level16 (certifyS [(169,0xedcb9a876543210),(67,0xedcba9876534210),(16,0xedcba9876543201),(0xec87b5d2a190,0xc2e510786b43da9)] 1 b15_36_0)
abbrev t15_37 : Nat := 0x2b1014d00c300c3003f404e20b2590c3a3045404540268026801f007c00
abbrev c15_37 := certify 9 P 7 15 t15_37 hosts16
def b15_37_0 := c15_37 5 0x19f0f1039811040422031f 0x4f1d975a75b3be501876d1d3d0723c151a64238080b25f08e04e9e6aca3 (by decide +kernel)
theorem h15_37 : Good 17 9 P 7 15 t15_37 := growS level16 (certifyS [(203,0xedbca9876543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(0xd9e810,0x89cbade76543201),(0xa7c5b4e180,0x1d54790a6cb32e8),(0xed98765342,0xdecba8967325410)] 2 b15_37_0)
abbrev t15_38 : Nat := 0x190c014d40c340c3003f003f6032183c383007c007c0668066801f003e00
abbrev c15_38 := certify 9 P 7 15 t15_38 hosts16
def b15_38_0 := c15_38 15 0x6d4fd730617820f4f0182035419680110c188102440e605f3108080506023e0211 0xbbf72e9ee22c3c0770f2fd250288777ff8ff91249750886912dfea272a88a3bc25fc423fb2affc011425fb800ecb4ab618d9a79a839000000330d2b250a0937943ec0e400004a05c8e6aca3 (by decide +kernel)
theorem h15_38 : Good 17 9 P 7 15 t15_38 := growS level16 (certifyS [(84,0xedcba9876453210),(50,0xedcba9876542310),(203,0xedbca9876543210),(169,0xedcb9a876543210),(0xd8e6534210,0x68cba9d7e325401)] 1 b15_38_0)
abbrev t15_39 : Nat := 0x1b0c014d40c340c3003f40336032183c383007c007c0648064801f003e00
abbrev c15_39 := certify 9 P 7 15 t15_39 hosts16
def b15_39_0 := c15_39 15 0x6d4fc53041e10115065c800441c680110420801dc0882080500a080906023e0211 0x29a8325e55e1ca704c3bda612cb225b87cf41784900007c321f01f4471595f650fffbb534d88a92a942dc001bce1b618721a565a16127ed482c377df1e10dc00004a05c8e6aca3 (by decide +kernel)
theorem h15_39 : Good 17 9 P 7 15 t15_39 := growS level16 (certifyS [(203,0xedbca9876543210),(84,0xedcba9876453210),(50,0xedcba9876542310),(0xeac5b49180,0xad54e1076cb3298)] 1 b15_39_0)
abbrev t15_40 : Nat := 0x383840c740c740c7003f003f003f3838383847c047c047c03f003f003f00
abbrev c15_40 := certify 9 P 7 15 t15_40 hosts16
def b15_40_0 := c15_40 13 0xc21118086c6c362e0419020688064401a037b01b780c85f806e0e3 0xcca05f060490de29f29893fc0025bc040033fc2012ce33b47b449fc2012892f57358490e00000011de8b6906bc9668f6e455541bfb96a879e (by decide +kernel)
theorem h15_40 : Good 17 9 P 7 15 t15_40 := growS level16 (certifyS [(220,0xecdba9876543210),(203,0xedbca9876543210),(84,0xedcba9876453210),(67,0xedcba9876534210),(169,0xedcb9a876543210),(33,0xedcba9876543120),(231,0x7dcba98e6543210),(118,0xedcba9867543210),(152,0xedcba8976543210)] 2 b15_40_0)
abbrev t15_41 : Nat := 0x313008b004703c3003f482c482c2834183807c044c0274017807c007c00
abbrev c15_41 := certify 9 P 7 15 t15_41 hosts16
def b15_41_0 := c15_41 23 0x4b7be081903d20370418420441662005012093c0c20821b0f0f8185046000b80b38020900148022021100af80604184200ff 0x763201397339d1a5c08c15245188ea2a1596a23a000d969faf60f78003b95de7f0e238667e606e4db33a0e6e0001403ffeffff0022b28dac19d1100177c490be07d0dff4ce96f08a3778b88106e3c39cc08a20d88988124005002f400a8d1de306fcfd0960645ea864219e (by decide +kernel)
theorem h15_41 : Good 17 9 P 7 15 t15_41 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201),(0xdc7632,0xecdba9867542310)] 1 b15_41_0)
abbrev t15_42 : Nat := 0x894084c00c76023003f003f003f502830300fc04740278077001f001f00
abbrev c15_42 := certify 9 P 7 15 t15_42 hosts16
def b15_42_0 := c15_42 14 0x332067c0306028103408e3013b019d88014044202810197c047d0202025f 0x10c20fd1211fbe26e41c8f7767b508ea1c433440962ff81841fff6fff101146f600003ffbbd25a222bee866199e3f0291e01e01af81000b483e7f86a0487ecaea3 (by decide +kernel)
theorem h15_42 : Good 17 9 P 7 15 t15_42 := growS level16 (certifyS [(169,0xedcb9a876543210),(152,0xedcba8976543210),(16,0xedcba9876543201),(0xed7643,0xdecba9867534210),(0xcbd7e652,0x67bca98de243510)] 2 b15_42_0)
abbrev t15_43 : Nat := 0x2460145005f00c3003f4039203a083c782007c01780178074805d003e00
abbrev c15_43 := certify 9 P 7 15 t15_43 hosts16
def b15_43_0 := c15_43 22 0x3e3e10617601bc00c210250212b01a780ca01a42150a06a033c804b207340808075c054300e71002805dc08c20181 0x6b331407847f99aa87422908830887e8001d00033c4f3fb0e45dbe114224841189b0f7d0e080e04735e705510933f0302504500000a70ffef8787888a0f0ef60e56dbc8a62080790dd688ffd86e1780183ebe8150c700008dfba2b80b24ca864219d (by decide +kernel)
theorem h15_43 : Good 17 9 P 7 15 t15_43 := growS level16 (certifyS [(67,0xedcba9876534210),(0xdb8721,0xebcda9786543120),(0xed9810,0xdecba8976543201)] 2 b15_43_0)
abbrev t15_44 : Nat := 0x8b0084c00c36003003f003f003f500c303047404740278027801f001f00
abbrev c15_44 := certify 9 P 7 15 t15_44 hosts16
def b15_44_0 := c15_44 7 0x6640cf8060c151039810740442005f 0x10c20fd1211d080dff87b2e25e15e89621e69c6a12493c827f37870620469deaca3 (by decide +kernel)
theorem h15_44 : Good 17 9 P 7 15 t15_44 := growS level16 (certifyS [(84,0xedcba9876453210),(50,0xedcba9876542310),(16,0xedcba9876543201),(169,0xedcb9a876543210),(152,0xedcba8976543210),(0xcbd7e6,0x67bca98de543210),(0xdcb73120,0xecd7a98b6541032),(0xed765342,0xdecba9867325410)] 2 b15_44_0)
abbrev t15_45 : Nat := 0x2580145005f00c3003f4027203a083c782007c05580558036801f003e00
abbrev c15_45 := certify 9 P 7 15 t15_45 hosts16
def b15_45_0 := c15_45 28 0x211084186d806ec032450bc00c210250212b01848863c069e0311008502701364019014082024110b00214075805bc03b620091002c0406013e0181 0x223ff89c1ffbb5f3a41143bfffc37d4a8e887399ed1003d4000ec9090886e32e3ea0e4200a518a24ee577ee07e1de0001b800981fd30b565fdd69b12c0081ffffe050def9088f708a1fdf40c472bff100471fbff01a95f20e19fea4fef2114ad17ef0ef80000007bed567c884502943543bf7ff887b22ca864219d (by decide +kernel)
theorem h15_45 : Good 17 9 P 7 15 t15_45 := growS level16 (certifyS [(67,0xedcba9876534210),(0xdb8721,0xebcda9786543120)] 1 b15_45_0)
abbrev t15_46 : Nat := 0x1b14084c40c36083003f402b402b183c303007c044c0278064801f001f00
abbrev c15_46 := certify 9 P 7 15 t15_46 hosts16
def b15_46_0 := c15_46 13 0x18f0f0808d800448a620b30210c069c180b018f00a0808850043011f 0x44a88438512df967967812c1c61922047067d3fd311f5355406bdfd81d41f80802f7b08ffbfa83e845fc8764330ef00e0dc0fe0506b778fb86605c7e8aca3 (by decide +kernel)
theorem h15_46 : Good 17 9 P 7 15 t15_46 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201),(0xcbd65342,0xe6bca987d325410),(0xeac5b39180,0xad53e1076c4b298)] 1 b15_46_0)
abbrev t15_47 : Nat := 0x6460145005f00c340394039203a083c782007c017801780708059003e00
abbrev c15_47 := certify 9 P 7 15 t15_47 hosts16
def b15_47_0 := c15_47 18 0x3c8063e032004a5c2c42020211011080c7d416620778004805ec10c300e710028802430420181 0x44bab9dfa24c62d2741dbc748b087e2c229e0c0972fcd00c787ffa007a00277e7aceb845021f0e5611c7187ef204757493863000047f4e9b603d00307f6cf22f108b52fb000e41a18e67124ca864219d (by decide +kernel)
theorem h15_47 : Good 17 9 P 7 15 t15_47 := growS level16 (certifyS [(169,0xedcb9a876543210),(67,0xedcba9876534210),(0xdb8721,0xebcda9786543120)] 1 b15_47_0)
abbrev t15_48 : Nat := 0x6580145005f00c340274027203a083c782007c05180518036801f003e00
abbrev c15_48 := certify 9 P 7 15 t15_48 hosts16
def b15_48_0 := c15_48 20 0xaf8f822048042f8034d81904040443809b200c80a04420208090442c008501d601db1004a0016013e015f 0x86f7edb3665cb179c1cb2d4bf42198e959e61150500000ee0088c4cd4d542590ce58e588e0040fffff0286f7c8447884580687f7d0311caffc4011c7effc06bfbbfdfe4452b45fbc3b0de0000011ffeff70cefc0c05a048bfc6ca3 (by decide +kernel)
theorem h15_48 : Good 17 9 P 7 15 t15_48 := growS level16 (certifyS [(169,0xedcb9a876543210),(67,0xedcba9876534210),(0xdb8721,0xebcda9786543120)] 1 b15_48_0)
abbrev t15_49 : Nat := 0xb0c009b004740c3003f403340332824183807c02740644054803f003f00
abbrev c15_49 := certify 9 P 7 15 t15_49 hosts16
def b15_49_0 := c15_49 26 0x3a206044108109828cc0c6243340108801480225b034e81a0804820210119000c0084440204c120028301402be01810137c02bc0242031f 0x4407f619624a001e07e21aed3029ffe01295c3fc40f5849814867804fbbbee403d0ed931e22288c919ee08f1c01280e7ff78886bf020ef0e43ee9f4b812c39bf7ffc47000843026759bf8220ff524d0f117f83ac54447400ab394c031442ec833003e12b83e8806e04e7ea8ca3 (by decide +kernel)
theorem h15_49 : Good 17 9 P 7 15 t15_49 := growS level16 (certifyS [(152,0xedcba8976543210),(16,0xedcba9876543201)] 1 b15_49_0)
abbrev t15_50 : Nat := 0x1189009b404600c3003f003f40366824183807c02740664017803f006e00
abbrev c15_50 := certify 9 P 7 15 t15_50 hosts16
def b15_50_0 := c15_50 19 0x3824c100a9d032f0191c1c85c7002102208880440122141206780844090201a11002809bc0812031f 0x38cb504da23c9d9ea86fbc4002d0e67330211c46efb1dd12d006010cc6e2ac30ec07f46412efde6cf0f7fbfb7843ff4cf946822f532fc86e188c4e1b9da7b05fbcb040c4a2f3a01cffa8468888e04e7ea8ca3 (by decide +kernel)
theorem h15_50 : Good 17 9 P 7 15 t15_50 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xcbd8e75320,0x78bca9de6345012)] 1 b15_50_0)
abbrev t15_51 : Nat := 0x651014c005f00c3402e402e2033083c782007c05180368036801f005900
abbrev c15_51 := certify 9 P 7 15 t15_51 hosts16
def b15_51_0 := c15_51 31 0x5920c801ba0c32e838f80c8082ce07020280844069e0881c04780a060082024100c088014036f01010220805de4076040900f588025020201af8002a033c10328031 0x6a52a5a6447adf46a6711e32e37c508b7f66c0c678d6581c8cc5d27c08f766e259f1243f8402f80230efb4700457e7ee7e082006087fffff0108a844cef03d00228f661207771435fd445009bb61ad036ddaa106a510ab80e40181f8a3c4a81e81090bdc88e19e75e1223f83a1f0d41137706a3f7fe0356ac83863db45ac9645aa864219e (by decide +kernel)
theorem h15_51 : Good 17 9 P 7 15 t15_51 := growS level16 (certifyS [(169,0xedcb9a876543210),(50,0xedcba9876542310)] 1 b15_51_0)
abbrev t15_52 : Nat := 0x45a03c5005f00c74025203a203a2838782007c0538053803c005b003c00
abbrev c15_52 := certify 9 P 7 15 t15_52 hosts16
def b15_52_0 := c15_52 15 0x7c00c8202134b18718801501d60c7700eb80a0408c21005018f8102401be0181 0x88f88d67025989e0de5849decf024f11fe23d021c8eafee1688e1abac9ca23a19a140d75549086be3d8cd0e7f70000008bf7fff0c700008f238482ff7e58a4922ca864219d (by decide +kernel)
theorem h15_52 : Good 17 9 P 7 15 t15_52 := growS level16 (certifyS [(152,0xedcba8976543210),(32,0xedcba9876543012),(67,0xedcba9876534210),(0xdce5948371,0x5cdba4316e98270)] 1 b15_52_0)
abbrev t15_53 : Nat := 0x5460345005f01c34039203a6838083c782007c01780178070805a003c00
abbrev c15_53 := certify 9 P 7 15 t15_53 hosts16
def b15_53_0 := c15_53 17 0x1fe03f8318782c1e064105021080887019780674075880140902051f01088037f41c60181 0x2085d9dca1254641ddf312c7c2f7bc3fa1f9f603ba010425e2ffeef12604850fd88a221dffbe238e407e1888fffc40083dfdf99f0811fe8a3b61ce00211e468905fc9650bc64533306661eca864219d (by decide +kernel)
theorem h15_53 : Good 17 9 P 7 15 t15_53 := growS level16 (certifyS [(67,0xedcba9876534210),(0xdb9721,0xebcda7896543120),(0xeda910,0xdecb9a876543201)] 2 b15_53_0)
abbrev t15_54 : Nat := 0x2e184145003f40c340274027203a083c283817c051c051c036801f003e00
abbrev c15_54 := certify 9 P 7 15 t15_54 hosts16
def b15_54_0 := c15_54 17 0xdda47e940090284044220db9240863ac40122005403da81ac02c3016f804f80024400c330061 0x5b7bf6d8b451caa5e0d8bccd044473a19982c22aac0c0ba02583fbbeac41c57c6c5e2289023003968f2121a84b785b0f47b02603795aa549d0936a61dd0e4acf2986a55ef42de79b1a4b22ccc00031ca864219e (by decide +kernel)
theorem h15_54 : Good 17 9 P 7 15 t15_54 := growS level16 (certifyS [(169,0xedcb9a876543210),(67,0xedcba9876534210),(0xdb8721,0xebcda9786543120),(0xc5a493827160,0xed5b43210ca9876)] 1 b15_54_0)
abbrev t15_55 : Nat := 0x554034c005f00c3402b20336023083c782007c05280348070801f001f00
abbrev c15_55 := certify 9 P 7 15 t15_55 hosts16
def b15_55_0 := c15_55 21 0x1df0fe141e830c58c640211e818704c8062154f14998060411020805024081014400a81010110c02bd0042016f 0x37f9da9ec806ba1cf06ee61fe0023ea80106688ffe2869f023df23ce4395d6f788f11da5f3fa0ef82d0a144478e1dd9478930188461f0fa20e4cf4e0afff6a01896560419894a934441fdde03e011f01a07b0243500107e741385a068bfc4ca3 (by decide +kernel)
theorem h15_55 : Good 17 9 P 7 15 t15_55 := growS level16 (certifyS [(16,0xedcba9876543201),(0xeda943,0xdecb9a876534210)] 1 b15_55_0)
abbrev t15_56 : Nat := 0xb0c0145003f40c3003f40336032083c283817c017c054c074801f003e00
abbrev c15_56 := certify 9 P 7 15 t15_56 hosts16
def b15_56_0 := c15_56 13 0x153ea705419a0016400220dbc0638801501d62009012084556023e0211 0xffb72ea084286009f0ef2dc4d70896db777583de940ee0deb50d7eb61095d05a5b08e0020845cfbd40eef91f8087afffcb00012400004a05c8e6aca3 (by decide +kernel)
theorem h15_56 : Good 17 9 P 7 15 t15_56 := growS level16 (certifyS [(202,0xedabc9876543210),(84,0xedcba9876453210),(0xeb97863120,0xbdcea7698541032),(0xc5a493827160,0xed5b43210ca9876)] 1 b15_56_0)
abbrev t15_57 : Nat := 0xb180145003f40c3003f40276022083c283817c054c054c036801f003e00
abbrev c15_57 := certify 9 P 7 15 t15_57 hosts16
def b15_57_0 := c15_57 27 0x1421640023c0310809408536070707c06584264400a20091271812041022840150358102410120805121ba00440a3f040101088058404c3009f 0x2bd31c11a23876f4b6d08e4001d801610a44383f5b33c22c37bbbcf0492a0503498920d12e30e6be1841288bd2b4c2d602709c3b7cd08c33280657872038f5ffd86ffb00fb011003f010dc3ff68000470fd6ab0511fad288687a0000fe00011fb252e23117d4c3ba1cacf2985e04bc8de6a3 (by decide +kernel)
theorem h15_57 : Good 17 9 P 7 15 t15_57 := growS level16 (certifyS [(202,0xedabc9876543210),(67,0xedcba9876534210)] 1 b15_57_0)
abbrev t15_58 : Nat := 0x30b030b00c700c7003f603460341838183807c007c064c01f007c007c00
abbrev c15_58 := certify 9 P 7 15 t15_58 hosts16
def b15_58_0 := c15_58 10 0x37e078f13c785e1004024203cf0220810ffc186100d 0x41b85aa5a89a58a5857c3fc4007732572a5a897f108906787f080668027ca56a6864555555103b530ec219e (by decide +kernel)
theorem h15_58 : Good 17 9 P 7 15 t15_58 := growS level16 (certifyS [(237,0xdecba9876543210),(203,0xedbca9876543210),(84,0xedcba9876453210),(152,0xedcba8976543210),(118,0xedcba9867543210),(16,0xedcba9876543201),(0xecdb978632,0xcbeda7698542310),(0xc9b8e7d65140,0x7698acbed103254)] 1 b15_58_0)
abbrev t15_59 : Nat := 0x20d010b00c700c7003f403220341838183807c007c064c05d003e007c00
abbrev c15_59 := certify 9 P 7 15 t15_59 hosts16
def b15_59_0 := c15_59 17 0x191034010cd00c20421005308088c0508020f0b0804c03ad001300050220810fc1013e0c3 0xf112eae11145dd0c9a82496018001d966961587ffbff4049010de00011dc015106b44d78c87680261db66da5126661a9b4a2486f8000008f07f0806680270027ca56a50645fdb96a99e (by decide +kernel)
theorem h15_59 : Good 17 9 P 7 15 t15_59 := growS level16 (certifyS [(84,0xedcba9876453210),(203,0xedbca9876543210),(118,0xedcba9867543210),(0xed9821,0xdecba8976543120)] 1 b15_59_0)
abbrev t15_60 : Nat := 0x2611414c003f00c3402e402e2033083c283017c051c0368036801f005900
abbrev c15_60 := certify 9 P 7 15 t15_60 hosts16
def b15_60_0 := c15_60 17 0x62971c4127883ad0023828101c08801441e60181803d81104081204051004804fc04221811 0x3dcd4057e95f5a8a897ffc80003d0d0fcad0fe00108c1714eb9047cbb6768e22b44c143199d0886274159668000734d7008350d909e0b11cae8050cc4513e01cc81cf1d0f408c34a72a4 (by decide +kernel)
theorem h15_60 : Good 17 9 P 7 15 t15_60 := growS level16 (certifyS [(169,0xedcb9a876543210),(50,0xedcba9876542310),(0xedc584a3927160,0xde5b32410c8a976)] 1 b15_60_0)
abbrev t15_61 : Nat := 0x215010b00c700c7003f402a20341838183807c045c026c05d003e007c00
abbrev c15_61 := certify 9 P 7 15 t15_61 hosts16
def b15_61_0 := c15_61 10 0x22a061d031082a100416361009300481104087e0481 0x4b000000ec446bdbc224ff8f039111688e0070ee7b104a26267ff009612c7b97a125004d002a0506e8aca3 (by decide +kernel)
theorem h15_61 : Good 17 9 P 7 15 t15_61 := growS level16 (certifyS [(203,0xedbca9876543210),(118,0xedcba9867543210),(0xed984321,0xdecba8976534120),(0xe9d8c7b6324150,0x9876aedcb012345)] 1 b15_61_0)
abbrev t15_62 : Nat := 0x20e0145004700c3003f4031203a083c383807c007c045c074805d003e00
abbrev c15_62 := certify 9 P 7 15 t15_62 hosts16
def b15_62_0 := c15_62 23 0x886e006104108109d00e100316030f0186c0c20122201106de031d000aa073200482105107640191004904a6081200ff 0x9095bbce117d7884b2422221b87f1f806e112308ca1264801d843f2c000003bffe009f0003bf6a021c223cf38fbee049c1bd6a1a8580981188efed1c00e47c7ffc378123dbbc00023c0002100007c0800c2f07f00680093ce41451645ea864219e (by decide +kernel)
theorem h15_62 : Good 17 9 P 7 15 t15_62 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdb8721,0xebcda9786543120)] 1 b15_62_0)
abbrev t15_63 : Nat := 0x24e0145004f00c3003f4031203a083c783007c007c0558074805d003e00
abbrev c15_63 := certify 9 P 7 15 t15_63 hosts16
def b15_63_0 := c15_63 27 0x408484436c03a0109e00ce80656038f01860144402162180048836c801380c71002a81ac1082883b1004a040403be013f021481864144a10c1 0x4010098108bebb535788693f402d4a7c5510fc3fbfc03722fffa0dc5ba0314224800700b41bbf4037106c532ec4beaeb738822f4a075b82b8377f83500307c3c7bc778470020423dbbc00023800011800c21fdbc6ea422efff100d7004ce5aa3a1c86b6966988fd12674fe45db974a99e (by decide +kernel)
theorem h15_63 : Good 17 9 P 7 15 t15_63 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdb8721,0xebcda9786543120)] 1 b15_63_0)
abbrev t15_64 : Nat := 0x253010b00c700c7003f402c20341838582807c0458026c01f007c007c00
abbrev c15_64 := certify 9 P 7 15 t15_64 hosts16
def b15_64_0 := c15_64 29 0x154a3f011ae00c78061e0384008740c200a1041080882d2e01e681d310888841407768005100680a040482022140068104410be0881041081104087e0811 0x10c0baa220921652d92e124b000000ef60b6148002ffbc025e000e98caf43088ffc40000023a8efeff888f8978dcb8450f81cdde11c004108eb5031441f0c01e0011f8f808007bf5438280450ff600bcc39e30ce1ea1606a3847c435ff7f7863dc41d400afe10094000002f4013e8eb1862048caf26a3 (by decide +kernel)
theorem h15_64 : Good 17 9 P 7 15 t15_64 := growS level16 (certifyS [(203,0xedbca9876543210),(16,0xedcba9876543201)] 1 b15_64_0)
abbrev t15_65 : Nat := 0x255010b00c700c7003f402a20341838582807c0458026c05d003e007c00
abbrev c15_65 := certify 9 P 7 15 t15_65 hosts16
def b15_65_0 := c15_65 28 0x7251d818c780622050804a1005062609530583840140a1e011f00c080484c15f0005406b88054422221053004a001408220881041081104087e0809 0x282b83883d0e093cc689244555a782383678960849d324701aa06dfda008ed3ffc00e6d8741383f4001bdfbec403b700ac2b4000e8001999438258228000005e2816604a23800988018031e0000000ff6b4314b08a26ed76d423ffbfbc3101107ff0804bfc400000454013e8eb1862048caf26a3 (by decide +kernel)
theorem h15_65 : Good 17 9 P 7 15 t15_65 := growS level16 (certifyS [(203,0xedbca9876543210)] 1 b15_65_0)
abbrev t15_66 : Nat := 0x20d010b004701c3003f40322834083c183807c007c064c055803e007c00
abbrev c15_66 := certify 9 P 7 15 t15_66 hosts16
def b15_66_0 := c15_66 24 0x79f9e00c2042400d0828d480c4402170308048401410130b0f2080c008581a640059065821044282056da020088a0dc424200ff 0x257a6f66012578b814990450241165a0cfbd88b24d0114c454408ff0731dddee0e70003a000bc339c404c49cfcd121a8025543112fc0838893bbefc17c7e08290de0fd0dc70887c0c477ff100624d60b0c6fa804a090c58ce23c00611c45817d1649ea864219e (by decide +kernel)
theorem h15_66 : Good 17 9 P 7 15 t15_66 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdc8632,0xecdba9678542310)] 1 b15_66_0)
abbrev t15_67 : Nat := 0x213010b004703c3003f482c2834083c183807c045c026c017807c007c00
abbrev c15_67 := certify 9 P 7 15 t15_67 hosts16
def b15_67_0 := c15_67 14 0x3a806384170418880681c64005103fc80fc424220f32008843c40d2200ff 0x3a317200e536f6565047bf80075622a8f15f5b8258883dc4390662e1858928e8942d2000001aae29585f00440040271163552d093ccbd091645ea864219e (by decide +kernel)
theorem h15_67 : Good 17 9 P 7 15 t15_67 := growS level16 (certifyS [(16,0xedcba9876543201),(0xed9843,0xdecba8976534210),(0xdc8632,0xecdba9678542310),(0xba75948362,0xedcab4352798610)] 2 b15_67_0)
abbrev t15_68 : Nat := 0x215010b004701c3003f402a2834083c183807c045c026c055803e007c00
abbrev c15_68 := certify 9 P 7 15 t15_68 hosts16
def b15_68_0 := c15_68 17 0x10112e01b810c20829a038a87c3c0c4602410100e0903cc1102400904048208450ae00ff 0xfffde30011576edffa047013002ba47716d622847f3993849fc103040229e098777ff86ece8eb6ca23beceb44c114204c443c1b43f0c220d3111f80173737f883b0457efd224bea864219e (by decide +kernel)
theorem h15_68 : Good 17 9 P 7 15 t15_68 := growS level16 (certifyS [(0xdce986543210,0x9cdbae678452301)] 1 b15_68_0)
abbrev t15_69 : Nat := 0x20e010d004700c3003f40312032083c183807c007c064c074805d003e00
abbrev c15_69 := certify 9 P 7 15 t15_69 hosts16
def b15_69_0 := c15_69 24 0x82084084c0c680211002d500c78061e03498188805080387038073c0046418e4005022083304486e080510908258401fe10c1 0xb7aac50208fbb3c0a4000c9600d000f5214085108a587ff807622320b41f82fff5039f8372eed11fc7f0020ec37c0bec047127eef7f093401596e7f68720040f8599100888e2260122423e6f1b043980002300207c5f82018c44f54cd649dddef033db974a99e (by decide +kernel)
theorem h15_69 : Good 17 9 P 7 15 t15_69 := growS level16 (certifyS [(84,0xedcba9876453210),(0xed9810,0xdecba8976543201)] 1 b15_69_0)
abbrev t15_70 : Nat := 0x215010d004700c3003f402a2032083c183807c045c026c074801f007c00
abbrev c15_70 := certify 9 P 7 15 t15_70 hosts16
def b15_70_0 := c15_70 23 0x887a0061081100484084780610112b01a4c0c2e061005110093c0d080241010204c03ac09028021a008890de400a00ff 0x21de5161112421b3c21cacdd01a588f0ca1ba1c452bfd0003b2f52c2b109d2e50fc1dfffc1c9fff615f00077f3887fc8478e6fd887268261be000022383fc30b467dfbfdc24c1ffa019b3783783906688ff9092166781877ba67a001fbce36091e49ea864219e (by decide +kernel)
theorem h15_70 : Good 17 9 P 7 15 t15_70 := growS level16 (certifyS [(0xed9843,0xdecba8976534210)] 1 b15_70_0)
abbrev t15_71 : Nat := 0x216010d004700c3003f40292032083c183807c045c026c074805d003e00
abbrev c15_71 := certify 9 P 7 15 t15_71 hosts16
def b15_71_0 := c15_71 20 0x840cd00c20423c0308089580d260617030802888049e0641010204c039c090208214008890dcc00a00ff 0x10e7132e90930001d2bfd0003b2f52c2b109d2e50fc1dfffc1c9fff615f00077e0c87fc847f1f40083b0df0300011e700785a33f11e9f1242de0b30efd90908e88a7bbdfa41f807f6f8088fbe080001fbcdc1fd1e49ea864219e (by decide +kernel)
theorem h15_71 : Good 17 9 P 7 15 t15_71 := growS level16 (certifyS [(0xed984310,0xdecba8976534201)] 1 b15_71_0)
abbrev t15_72 : Nat := 0xa19014b00c740c6003f402620341838383007c045c064801f003e007400
abbrev c15_72 := certify 9 P 7 15 t15_72 hosts16
def b15_72_0 := c15_72 14 0x418e6423ae01c046c200a052700c0a00140282400510808187c08820481 0x9887fa80f590df1cf08a3baf1e43096d58537c3ddffd800734d34857ff3dc79e23ff50fef0114d115018a9a9dac39ff308def11ff2108f802a0506e8aca3 (by decide +kernel)
theorem h15_72 : Good 17 9 P 7 15 t15_72 := growS level16 (certifyS [(0xed98c7b6524130,0xde76a89cb210543)] 1 b15_72_0)
abbrev t15_73 : Nat := 0x217010d024702c3003f58282032083c183807c045c026c074805d007c00
abbrev c15_73 := certify 9 P 7 15 t15_73 hosts16
def b15_73_0 := c15_73 20 0x1409d28f24065603080288805a60684010808840240357e00e0f0410c002500220121021f8120410be0251 0x1063ffb5009241670d72124b1ffe00edbf4a0ac8041f06ea570721d639e3a23f57dc80d59a7f680edf0ede3f10faad7d06a00c42597a0d35e11d590d0d8212ea1870807a0df0500e5002bfce8f58c450030052048ead26a3 (by decide +kernel)
theorem h15_73 : Good 17 9 P 7 15 t15_73 := growS level16 (certifyS [(0xb9d8e7c6423150,0x7869abdec021435)] 1 b15_73_0)
abbrev t15_74 : Nat := 0x24d014b004f01c3003f40322834083c783007c007c0748055803e007c00
abbrev c15_74 := certify 9 P 7 15 t15_74 hosts16
def b15_74_0 := c15_74 17 0x241210884046a4062201078581cae801a0b0708028249c023e01411dbe7e083cd004a0809 0x3829e13f4e36410f436333b38471a57846009210d19bdb1277503bc37968a2cf843f8802f4111d0006f56b614f01ffe01db00077715d919c47e005c1219325c470ec73c62892064cb128a3 (by decide +kernel)
theorem h15_74 : Good 17 9 P 7 15 t15_74 := growS level16 (certifyS [(84,0xedcba9876453210),(0x87a6d3b2e1c0,0x13026978a54dbec)] 1 b15_74_0)
abbrev t15_75 : Nat := 0xa4c014b00c74183003f403328341838703007c007c0648055003e003e00
abbrev c15_75 := certify 9 P 7 15 t15_75 hosts16
def b15_75_0 := c15_75 15 0x75b3e3c1f17030791994042062213b0402880140442024101e78187e002200ff 0x165f6fd3443c959ffe1c3b4a1487bec3fc003d1787ff2009296002201fc0710ad2849005f000dc7bf8e88847fba3a9ba22e3fa2219fc23e019e0fdde1980003fccbec95a45ea864219e (by decide +kernel)
theorem h15_75 : Good 17 9 P 7 15 t15_75 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(0xdc8732,0xecdba9786542310),(0xc8d7b65140,0xe786a9cdb103254)] 1 b15_75_0)
abbrev t15_76 : Nat := 0x255010b005701c3003f402a2834083c582807c0558026c055803e007c00
abbrev c15_76 := certify 9 P 7 15 t15_76 hosts16
def b15_76_0 := c15_76 14 0x172061e03080482c1c200a030f008f806040242082104408840404a20221 0x31de058861261ba0148df7f243425a000defff6001d9807615a00074000cee00d90608effe220c4ad41c30ec393a6fc6248059ea1608e06c50a8ea3 (by decide +kernel)
theorem h15_76 : Good 17 9 P 7 15 t15_76 := growS level16 (certifyS [(66,0xedcba9876523410),(0xd9e8c7b63150,0x8976adecb041235)] 1 b15_76_0)
abbrev t15_77 : Nat := 0xb0c1107205840c3003f40336030083c182407c01780548064c02e002e00
abbrev c15_77 := certify 9 P 7 15 t15_77 hosts16
def b15_77_0 := c15_77 25 0xba0308029380c486780e302b5805ed080a0805100280f3e0a1e450f022081204808202214006900840223040100c0904040422409f 0x20ef094d107e98337804762780040436ff516b98922f5ffcf71243fff441c846399707ff84bb7f84506e609873caf92ffc4583ae13c3b0ef0000720600720e7aeac418c0e7d10d403f614ff580219f08ff05e0017986740dfcdc5433c6fb09c00108fc67d85a04a7f098a3 (by decide +kernel)
theorem h15_77 : Good 17 9 P 7 15 t15_77 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_77_0)
abbrev t15_78 : Nat := 0x10a31107605801c3003f003f2838481c182447401780178026c06e006e00
abbrev c15_78 := certify 9 P 7 15 t15_78 hosts16
def b15_78_0 := c15_78 11 0x1380d080207070c0288404400a011101108147c0422409f 0x5a002000ec374385ad4be132023b680301b84918524e64093fd1b123445bf6e09fe78805b8008479e2a05604b891e6a3 (by decide +kernel)
theorem h15_78 : Good 17 9 P 7 15 t15_78 := growS level16 (certifyS [(67,0xedcba9876534210),(16,0xedcba9876543201),(169,0xedcb9a876543210),(0xed8752,0xdecba9786243510),(0xcbe8d74130,0x87bca9ed6510243)] 1 b15_78_0)
abbrev t15_79 : Nat := 0xa54010f01474183003f402b3830083c502807c0458026c074803e003e00
abbrev c15_79 := certify 9 P 7 15 t15_79 hosts16
def b15_79_0 := c15_79 28 0x6c01a2c0c7286410134299e80c76061041080aa00850022088104108856e09560805100280cfc093e024100c0c02bc801a01210108c040402bf0011 0x5a2ffd00ec0441d9502491026b8c2195c46430f55892f0b88bfc00fef20280d52a49aada24b3308452c490f7fff0111c00410ffff0006f5989861b86197e1408e21febdf023b38b38839f17fd45c22dc264cc39006fbd0dc739bd037295f40bc0081f6ad03062104f7866039f8c000d788ff05a0469ccb0a3 (by decide +kernel)
theorem h15_79 : Good 17 9 P 7 15 t15_79 := growS level16 (certifyS [(16,0xedcba9876543201)] 1 b15_79_0)
abbrev t15_80 : Nat := 0xa4c014b004f4183003f40332834083c703007c007c0748055803e003e00
abbrev c15_80 := certify 9 P 7 15 t15_80 hosts16
def b15_80_0 := c15_80 22 0x11f1fd814415419840c476079a03cb01a10c50a020f23a010a833c02820805120881906085e02218080804fc006a280611 0x875261de88f135689e623a0098c227da811773788bc3f0effff0df5b95d1608a2cfa45a423fb0fee00f646cc746824e20da10d4392b73b624b4d0fd41d80003e1c51fc1f127d92df0cf00108c077c52c41ae4cf04e005ff86605c906aea3 (by decide +kernel)
theorem h15_80 : Good 17 9 P 7 15 t15_80 := growS level16 (certifyS [(84,0xedcba9876453210),(16,0xedcba9876543201),(0xd8c7b6325140,0xe876a9dcb102354)] 1 b15_80_0)
abbrev t15_81 : Nat := 0x215014d004f00c3003f402a2032083c383007c045c0368074801f007c00
abbrev c15_81 := certify 9 P 7 15 t15_81 hosts16
def b15_81_0 := c15_81 26 0x90278030820b480e6806102108088780c360610054200888048442a0cb2004c0044486e08211080c06ae000a0441043b822041012013f 0x27338ac41fb000745bc9de1c86489bf48492f12c2b2c004003bffbc61e1efff004fc001dffffffe011c0041f918fe10733510b0ac12400210883452f98496497f0630000460040fb538d280f49fdbf603ffcffde3c22cd13420d5002afc100a7b2c520cc062cb1e8a4 (by decide +kernel)
theorem h15_81 : Good 17 9 P 7 15 t15_81 := grow level16 b15_81_0
abbrev t15_82 : Nat := 0x2160145004f00c3003f4029203a083c383007c045c0178074805d003e00
abbrev c15_82 := certify 9 P 7 15 t15_82 hosts16
def b15_82_0 := c15_82 24 0x81081205e006104184009700f240716030f0184024440240090440882ec400a81812130881ec1042885b1004c069c12b600ff 0x1fd5e88e222903daa887f2436221b848cbb6e849b98ce2e1eb4eeff00f4b05a0acb000000ec1bc014fda8087088f3ce3f06f12604fffff450f70775486a817ed8440a845df00938727015edee0000fc00008c35c6f0ac47e201fdea22814330ca249ea864219e (by decide +kernel)
theorem h15_82 : Good 17 9 P 7 15 t15_82 := growS level16 (certifyS [(0xdb8721,0xebcda9786543120)] 1 b15_82_0)
abbrev t15_83 : Nat := 0x224c4111004f00c3003f4033202e083c583007c026c0558055801f003e00
abbrev c15_83 := certify 9 P 7 15 t15_83 hosts16
def b15_83_0 := c15_83 25 0x10813c0184106a40656036c01840463c064009200290046002280054020883cc03030031040488404100a80bb1004804fd023e0211 0x7eb80148d7784fb9f5600e5ffa00ac1458c06624b7a76159cf7dc007ea41a735f897fffc0035be121010fe3bbece1cfa39955f88fc4ac40c7c26e460eda440a18d80288439180ac09c678001a86c04f0488e002084ad9050cc6411e01c800009421a6e8aca4 (by decide +kernel)
theorem h15_83 : Good 17 9 P 7 15 t15_83 := growS level16 (certifyS [(50,0xedcba9876542310)] 1 b15_83_0)
abbrev t15_84 : Nat := 0x2170345004f02c3003f6828203a083c383007c045c0178074805d007c00
abbrev c15_84 := certify 9 P 7 15 t15_84 hosts16
def b15_84_0 := c15_84 12 0x70319740e8e061219043d88424126e018101108217c01fe0619 0x197e7ff6d89215a50acb124ac50ba6c2481a213c2825b72304439a44e81a1efd489e231156dc3ba1ca73f7686fcbbf11224573340003b30ec4219e (by decide +kernel)
theorem h15_84 : Good 17 9 P 7 15 t15_84 := growS level16 (certifyS [(0xdb8721,0xebcda9786543120),(0xec9643,0xcdeba6879534210),(0xd9e8c7b6324150,0x8976adecb012345)] 1 b15_84_0)
abbrev t15_85 : Nat := 0x2160111004f00c3003f4029202e083c183007c064c0178055805d003e00
abbrev c15_85 := certify 9 P 7 15 t15_85 hosts16
def b15_85_0 := c15_85 20 0x2144aa0cc20239203080485c0d08030f030204a03ac41e601811080c0044044301a7400280504100a0211 0x58cff02f10d0c1665e024ffbf98907f6276ee077c7c025fffa1ef411c33837c04471c110e0dc68005f502483e3ecf9c4969102863600ab00e71760006bffdc0003d6e100501e80083fc2394f5c45fffe0007200008421a6e8aca4 (by decide +kernel)
theorem h15_85 : Good 17 9 P 7 15 t15_85 := growS level16 (certifyS [(0xe9c7b6325140,0x9d76ae8cb102354)] 1 b15_85_0)
abbrev t15_86 : Nat := 0x215014c004f00c3003f402a2033083c383007c045c0368074801f005d00
abbrev c15_86 := certify 9 P 7 15 t15_86 hosts16
def b15_86_0 := c15_86 12 0x220bc00c208308011e018780c200a220120028801412ae00ff 0x240dec041fc90d8886e1232edba126e6b38387a00540b41f83b80290ce9d00dd3827158012cf784778c47fe6fbe2011fd4370ca247ea864219e (by decide +kernel)
theorem h15_86 : Good 17 9 P 7 15 t15_86 := growS level16 (certifyS [(0xe9543210,0x9dcbae876452301),(0xdb873120,0xebcda9786541032)] 1 b15_86_0)
abbrev t15_87 : Nat := 0x311014d004f00c3003f402e6022083c383007c044c0368036801f007c00
abbrev c15_87 := certify 9 P 7 15 t15_87 hosts16
def b15_87_0 := c15_87 24 0x3a01b280c800b608308408351d002240092008892ce00f6014100c0883cc0902210100cf88024081208111002c00140a3e0211 0x1be25ff21e9663dda1d9d44307288e80037580302e0125c92aaf4a24cd110110f77b1078088bffff3fc0453e80ac1a90057c25550cd24bd42f65c4ed87343b3a8350b539c6311c1ffd501c96b00a19ea3f90e0f47f7b80376670106321e6201b80000940306ea8ca4 (by decide +kernel)
theorem h15_87 : Good 17 9 P 7 15 t15_87 := growS level16 (certifyS [(50,0xedcba9876542310)] 1 b15_87_0)
abbrev t15_88 : Nat := 0xb14014d004f40c3003f402b6022083c383007c044c0368074801f003e00
abbrev c15_88 := certify 9 P 7 15 t15_88 hosts16
def b15_88_0 := c15_88 32 0x74019700c9c06840108208f80e36060727c06590024804224672008812dc02f60821107988406035601810240c100404420805208a8801600820141014081026023e0211 0x961dfa61dbff40295084e66811d7bd913c08a3dbf901bee8ff0007e3b3a730a097ba4402ac450008437d804444453373f4c3b664603a1e800007a388e3f78e61bc0d211f9cfd0b738ed8a1cb538d280f78fb2ee07a5e100807688fc0a700008fe90700708a744f88350595fc1af51b5f24117c810020efdb17d86a3d55f10e4199f00cc00004a05c6e8aca3 (by decide +kernel)
theorem h15_88 : Good 17 9 P 7 15 t15_88 := grow level16 b15_88_0
abbrev t15_89 : Nat := 0x22464111004f00c3003f4039202e083c583007c026c0178055805d003e00
abbrev c15_89 := certify 9 P 7 15 t15_89 hosts16
def b15_89_0 := c15_89 19 0x2a0ccb40610112b81888049e06a09b00db8208442022005405780884028208811004a047c100a0211 0xf7b00b2621828ccb5744908ef1c1083fb88753845ae3400c3b15468056c4bfc531b5c11f5809301cc09c637e21affec0000f400784be9d4ac9845f8e9ee1a83ff7b8393e70fa87300004600008421a6e8aca4 (by decide +kernel)
theorem h15_89 : Good 17 9 P 7 15 t15_89 := growS level16 (certifyS [(0xdbc987e65241,0x6b9dac78e213540)] 1 b15_89_0)
abbrev t15_90 : Nat := 0x391014d004f00c3003f402e6022482c383007c04440368036801f007c00
abbrev c15_90 := certify 9 P 7 15 t15_90 hosts16
def b15_90_0 := c15_90 16 0x2e01b280c11029a430383840140a2e045700a0805ee0803009f04088801404220409 0x8e881606ea468e30c23e870267a88edcc3627623a000d936b615f0000006e017015008977485fed445bfb8958721ffb1fe223c825f2d0f47f7b8037be41120dfe90780788a08c50a6ea3 (by decide +kernel)
theorem h15_90 : Good 17 9 P 7 15 t15_90 := growS level16 (certifyS [(50,0xedcba9876542310),(0xc9b8d7e650,0x6798acbde043215)] 1 b15_90_0)
abbrev t15_91 : Nat := 0x22224111004f00c3003f401d202e083c183045c026c0178017805d003e00
abbrev c15_91 := certify 9 P 7 15 t15_91 hosts16
def b15_91_0 := c15_91 11 0x1580c200a068127818303600f780011002c047c04220649 0x5a00f000efca1979188a0d6d623a239d39edc9c497003220f0921e221c1b8ec7fefd88ebbe22a1b8000097ec0780788a08c50a6ea3 (by decide +kernel)
theorem h15_91 : Good 17 9 P 7 15 t15_91 := growS level16 (certifyS [(50,0xedcba9876542310),(0xed985410,0xdecba8976453201),(0xc7b65140,0xed76a98cb103254),(0xdbc987e641,0x6b9dac78e513240)] 1 b15_91_0)
abbrev t15_92 : Nat := 0x2611414c004f00c3402e402e2033083c383007c041c0368036801f005900
abbrev c15_92 := certify 9 P 7 15 t15_92 hosts16
def b15_92_0 := c15_92 16 0x404a093c04824009044088016000b20730220881ee026e040580d5c02ec04221811 0x226f92110866cbce5211255601f09c12ffff8186a6b2b2fce23dcdc833d114af62dd07a0018472ccf630e69764f86b800046e0240a03d020ffde011cdb03f01cc81cf1d0f408c34a72a4 (by decide +kernel)
theorem h15_92 : Good 17 9 P 7 15 t15_92 := growS level16 (certifyS [(169,0xedcb9a876543210),(50,0xedcba9876542310),(0xe786d5a392c1b0,0x7510326e8d4a9cb)] 1 b15_92_0)
abbrev t15_93 : Nat := 0x1211010d404600c3003f402e2032083c183807c045c026c036801f006c00
abbrev c15_93 := certify 9 P 7 15 t15_93 hosts16
def b15_93_0 := c15_93 33 0xb80308208740c2013160308029680c940e220105838488410128f032080a03ad000a0881a000a008409028011c065c0104104220f30220c80ec06424437100281024042200ff 0x16000e9694a961dda806c907e53f94007615f1600e7d2f271c88a6c1182dc50f6f87215e1210e7e5ea06208a2043fbdc2383dfef06f00444a103f9e24c7bbefc3900307ef8eff707a1c01fc1b800f8286fbfb83ec3d9a1e0201edfc204221146e2ac20ec2dc30d38478136cc33965ffd0721a4f8101fe1d82fe0f400008f8f0968108a0000f8063d091649ea864219e (by decide +kernel)
theorem h15_93 : Good 17 9 P 7 15 t15_93 := grow level16 b15_93_0
abbrev t15_94 : Nat := 0x1191014d404e00c3003f003f6022482c383007c04640368036801f006e00
abbrev c15_94 := certify 9 P 7 15 t15_94 hosts16
def b15_94_0 := c15_94 19 0x76e3fc106c6431f01821148022028120048050410e20481023dc04de080224378057880240422034f 0xe3d9fb24884d828c30e8822080023f08de4fe88e93519a6a127c766f67424d98801087ffffc000e500108ee90f00f08adb26d80e478dc0acf808706b800046c92fe0c7e8fe7987bf6483868451cd71050ffe90400788a08c5ea6ea3 (by decide +kernel)
theorem h15_94 : Good 17 9 P 7 15 t15_94 := growS level16 (certifyS [(50,0xedcba9876542310),(169,0xedcb9a876543210),(0xb8d7e650,0x67c8a9bde043215)] 1 b15_94_0)
abbrev t15_95 : Nat := 0x2160115004f00c3003f4029202a083c183007c064c0178074805d003e00
abbrev c15_95 := certify 9 P 7 15 t15_95 hosts16
def b15_95_0 := c15_95 17 0x4819a018f00c208210112b018401444028f032080b00441842800503108155c181a00ff 0x8a8e8948c492c000003b6000e9649615884e97287e140ef90e7e0c87fc84715b7d00211e000109103401b84902201d7a89365f42321ff7dbb9c39fa41001c22810f2f7008fcbbd911e45ea864219e (by decide +kernel)
theorem h15_95 : Good 17 9 P 7 15 t15_95 := growS level16 (certifyS [(0xed9810,0xdecba8976543201),(0xd9e85432,0x89cbade76452310)] 1 b15_95_0)
abbrev t15_96 : Nat := 0x2190115004f00c3003f4026202a083c183007c064c0558036801f007c00
abbrev c15_96 := certify 9 P 7 15 t15_96 hosts16
def b15_96_0 := c15_96 9 0x1150308088740cac0610051100a10040aae00ff 0x34001d2bfcc003b109dfe50fc281df21cfe710ff908f1cdffe0e67267eb7512fd4370c9e47ea864219e (by decide +kernel)
theorem h15_96 : Good 17 9 P 7 15 t15_96 := growS level16 (certifyS [(0xed9832,0xdecba8976542310),(0xd9e85410,0x89cbade76453201),(0xc7b65140,0xed76a98cb103254)] 1 b15_96_0)
abbrev t15_97 : Nat := 0xe0c0145004f40c340334033203a083c383007c007c0518070801f003e00
abbrev c15_97 := certify 9 P 7 15 t15_97 hosts16
def b15_97_0 := c15_97 28 0xc107a818c506604211002900453c0639234080821168e060717029b82036c1972001106de031c1082c0054008c004600420141012080886023e0409 0xb4eca9e6c494969f6a1ee000d9709615d368f6a1d936191a91143d9fb01c800021733822b911d65909b888beb7c8003d21d006800921fdbe621059c88fd608b0fb8eb83de940ee0deb50d4380107944767fe70e8836075038c450fbf251a893fffc02df207fc83bfb520b0dfe72e10cffbf8006b80004605c906aca3 (by decide +kernel)
theorem h15_97 : Good 17 9 P 7 15 t15_97 := growS level16 (certifyS [(169,0xedcb9a876543210),(84,0xedcba9876453210)] 1 b15_97_0)
abbrev t15_98 : Nat := 0x32224191404d00c3003f401d202e282c183045c02640178017804d003e00
abbrev c15_98 := certify 9 P 7 15 t15_98 hosts16
def b15_98_0 := c15_98 16 0x802c015d510610099e01cd80cc196084100a0883ce02778001108081045000a0211 0x1e4ab4b0dd4a4a7ba88abeb06451124a037c183f1702ce872a3038349096ce030031044bc12c0c47bb22ee36229c02354390f10f00df40c002f1c52fc1e11d341b88373169100dc03c6ea8ca4 (by decide +kernel)
theorem h15_98 : Good 17 9 P 7 15 t15_98 := growS level16 (certifyS [(50,0xedcba9876542310),(0xed98c7b64150,0xde76a89cb013245)] 1 b15_98_0)
abbrev t15_99 : Nat := 0x54c0391004f00c34033202e6022282c583007c0244c529052901f003c00
abbrev c15_99 := certify 9 P 7 15 t15_99 hosts16
def b15_99_0 := c15_99 28 0xc065d0b0d008288012d01900160803010194218202411021703068382144161e0211038780504617680054200a90cc0812210140d981204400a1005 0xf55a50b0f7533ef8708afe653d7845dfff00072b8103f7886b90426ab12766fb7307aa5b4a441055f2285a7b35940e70ff262a88a57800803dbbc45840824037770823e5a34bde116d69cc583f8040052da228318127104f00cfb26540cc2e9a6b0ed40410ad01b09e1ce3bc2b0d440ef0ac9222ec0edf7408e41acb142a4 (by decide +kernel)
theorem h15_99 : Good 17 9 P 7 15 t15_99 := growS level16 (certifyS [(50,0xedcba9876542310)] 1 b15_99_0)
abbrev t15_100 : Nat := 0x54c0311004f00c34033202e6022083c583007c024c0528052801f003c00
abbrev c15_100 := certify 9 P 7 15 t15_100 hosts16
def b15_100_0 := c15_100 29 0x3c03704185c0c588e0d47c047a2224802230bb4299812dd00f6014100c08410441e604810802a10044202812f1004810260022081110028147c04228005 0xb3f3ff804179a28028093dfc05401f89800a0021bd5d90ed04900507f5a9117f08bde3c2b844546c15803baaff83072bc03fc35200ad84aaa199cbf015facfd0b59715b61cb3c8ea0d400010e818005ff8634003dfb043c162296920a198c6a384398e49e5a1e8fef7006f7b82241b8000097a20478888a1a85cc6aa3 (by decide +kernel)
theorem h15_100 : Good 17 9 P 7 15 t15_100 := growS level16 (certifyS [(50,0xedcba9876542310)] 1 b15_100_0)
abbrev t15_101 : Nat := 0x30a24311404d00c3003f202e202e481c1830474024c0178017804f003c00
abbrev c15_101 := certify 9 P 7 15 t15_101 hosts16
def b15_101_0 := c15_101 16 0x92218401600af000941c5c780c800a014140d9883cf00022101010881045000a0489 0x89800a0021f2cdad06e182013eefa56361171af9a004248ee2f51722584f8197f88f8606746c450ff6020defe338a1ce818005e1fc2da0023c718f1e0f7f7f888088a8000460ac5086ea3 (by decide +kernel)
theorem h15_101 : Good 17 9 P 7 15 t15_101 := growS level16 (certifyS [(152,0xedcba8976543210),(50,0xedcba9876542310),(0xc7b65140,0xed76a98cb103254)] 1 b15_101_0)
abbrev t15_102 : Nat := 0xd0c0345004f40c34033203a6032083c383007c007c0528070801f003c00
abbrev c15_102 := certify 9 P 7 15 t15_102 hosts16
def b15_102_0 := c15_102 29 0x4105f025d380e96061d030b8181c1c582640110a19810dc08820821820081025002220dbc0638801501d68411080288406002201410110c047c10120211 0xc62495891179a1593be248782578390cbfb13c11fff80272c000001eddaf3fc84102f009d9ffd000ecd82305ac001d0d3ee619893fffc0035a0016c03b691ff0ac22b501a3e0f706f5a86bf5b084ae82d2d847cef8b9aa22d0000000f400410849f8a8c849f607f883b3ce276073fdfc003580002300004205c8e6aca3 (by decide +kernel)
theorem h15_102 : Good 17 9 P 7 15 t15_102 := growS level16 (certifyS [(84,0xedcba9876453210)] 1 b15_102_0)
abbrev t15_103 : Nat := 0xd140345004f40c3402b203a602a083c383007c042c1178070801f003c10
abbrev c15_103 := certify 9 P 7 15 t15_103 hosts16
def b15_103_0 := c15_103 12 0x4540e08af041eb053012080844210201410822c047c033e6301 0x932c8e4821a73fc583966fcceb2092e65e48f0452196e38984b6b79f7c0228df153e4449110347e811fb1da6a288be3b060877e6917aee4597530ed9e (by decide +kernel)
theorem h15_103 : Good 17 9 P 7 15 t15_103 := growS level16 (certifyS [(0xeda9c7b65140,0xde769a8cb103254),(0xdce7a5b4839160,0x7cd4513e0ab8296)] 1 b15_103_0)
abbrev t15_104 : Nat := 0x10d8020d410701c3003f203218384824482407c04700650034c01e003c00
abbrev c15_104 := certify 9 P 7 15 t15_104 hosts16
def b15_104_0 := c15_104 16 0xfc49b810d8e06100d9069c826c02ce20091002821040882003f0210804441013009f 0x1b8c511c18927238c754896ce6c986a23dcb2b15d1165a059a1c87676437049e6b02e3e22f0000000f54c61618fe117002117febe018e000dcef3100d7f7ff05aa62a85604bc91e6a3 (by decide +kernel)
theorem h15_104 : Good 17 9 P 7 15 t15_104 := growS level16 (certifyS [(118,0xedcba9867543210),(0xebd9c8523140,0xb98eadc76201534)] 1 b15_104_0)
abbrev t15_105 : Nat := 0xb0c1189204640c3003f403360322834183807c007c0644054801f002e00
abbrev c15_105 := certify 9 P 7 15 t15_105 hosts16
def b15_105_0 := c15_105 27 0x1908c2042243310398f80c1e0e0c373069d032f018e802102208210501b62009012090044400a0805211781026002240090090c047c042200ff 0xa000d95ffb000f7807814d584ec3288e1d67f800238007fdf821bd9076af049fffdfa1aeeff100d42ec45c4c471b86b0c3b9c221fe1eeb0b21c0f4004109ae7df207f843c83fc45df010000fc00010ff9f010d700008f877cf8088a19e041fe23a00211ff7f000d400004bce41051645ea864219e (by decide +kernel)
theorem h15_105 : Good 17 9 P 7 15 t15_105 := growS level16 (certifyS [(84,0xedcba9876453210)] 1 b15_105_0)
abbrev t15_106 : Nat := 0x1452020e410500c3402d2031103a083c482c07c0438025c034c069001e00
abbrev c15_106 := certify 9 P 7 15 t15_106 hosts16
def b15_106_0 := c15_106 18 0x2482e0881243581104440204090840a0087018e20053035809041083083b04028108440120321 0x4237b436a24965635a1dd6a8e61708fd355f23a238ddf0bd088e202608d01243ff7bb43f5e7f808082002086997f06f88a0ef7e061075f1607e88affbd000e4b04c003701ef8187f87a003e030e62188e4aca4 (by decide +kernel)
theorem h15_106 : Good 17 9 P 7 15 t15_106 := growS level16 (certifyS [(0xdbe8a5c4637290,0x8b4d50e23ac6719)] 1 b15_106_0)
abbrev t15_107 : Nat := 0x4580246014500c340272039103a083c782007c04380438034802d001e00
abbrev c15_107 := certify 9 P 7 15 t15_107 hosts16
def b15_107_0 := c15_107 12 0x8f8788845818e04811080c008402ee02611002c027c02be0181 0x109d9d5d4226f3abfc9188fdee10f510691087f188a57a1f68023bbd90f0d41ffc02f026196e111ffaff7fb88b7e0602df7e3984b22ca864219d (by decide +kernel)
theorem h15_107 : Good 17 9 P 7 15 t15_107 := growS level16 (certifyS [(67,0xedcba9876534210),(0xcb8721,0xedbca9786543120),(0xdc9810,0xecdba8976543201),(0xa6b2c1d0,0xe0126987a543bcd)] 1 b15_107_0)
abbrev t15_108 : Nat := 0x14a21258610500c3401d2027103a481c282443402580258016c04b001e00
abbrev c15_108 := certify 9 P 7 15 t15_108 hosts16
def b15_108_0 := c15_108 28 0x9209a185cb20608092055900454136101160008060642c6088100bd9059c100a210110798044420420221c01b8801408420409800480e3d02024005 0x9447f87108e65783df8454b1a98b043dff4001ad00076f3afb1fa12c00610877ff0187f000847681a02a0455c2f850ddff98701ccf81c586f000047ac4002d0c61e33b11cb13050cf52946607a4e27fa07619e4fbf02380183f027b83c4037f7ed1c4a228954dc0d40001080003e0ac7848ea3 (by decide +kernel)
theorem h15_108 : Good 17 9 P 7 15 t15_108 := growS level16 (certifyS [(67,0xedcba9876534210)] 1 b15_108_0)
abbrev t15_109 : Nat := 0x124a0e0c410520c320336031103a083c483407c007c0618130c24d041e08
abbrev c15_109 := certify 9 P 7 15 t15_109 hosts16
def b15_109_0 := c15_109 16 0xc20bb042d021e804f8004807040812022138118840444021b238b8190014100a06c1 0x7890fc4008ad0000003de01e09c00173bff9fe1e9fa55a61dee10fd10116bd5fcf008a11e013a0c5d3dd114d0a2e75847e09fde022285351c0b88ea7d7d80e6c8a1d05e2480b0fc3a4a5 (by decide +kernel)
theorem h15_109 : Good 17 9 P 7 15 t15_109 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdba7963120,0xebcd768a9541032)] 1 b15_109_0)
abbrev t15_110 : Nat := 0x3840460c4105408320332033103a083c403c07c007c021c130c20f041e08
abbrev c15_110 := certify 9 P 7 15 t15_110 hosts16
def b15_110_0 := c15_110 29 0x18056105b042c40128021402780486400259330110c1c1d4e064401018880705002200f72002880141082024180398006450660421200881026320a18c1 0x8218fca008fffc025e41e09c0003acffd0003dd49b28b211ef7ff0007a491a41b8450d616a81e8729c3ba449e461a001ec011035094a443729ace6d09240079835e3bdfc1a81003efe00842a5370c04700ffef10839b20d1dc45c000eb2d06d439051009f5c7614877f5575449fe7b9e4722c00ccb839752a8659e (by decide +kernel)
theorem h15_110 : Good 17 9 P 7 15 t15_110 := growS level16 (certifyS [(169,0xedcb9a876543210),(84,0xedcba9876453210)] 1 b15_110_0)
abbrev t15_111 : Nat := 0x3850460c4105408320332033103a083c402c07c0478021c130c20f041e08
abbrev c15_111 := certify 9 P 7 15 t15_111 hosts16
def b15_111_0 := c15_111 31 0x5656151300204416105a0085041f800140279850c108240112002901ac024204211059881cc3a6602118e11808860e0ea7032200888050022200500c08006404822009 0x4efdcba7da6e2b0dbc4859fe1fc41524b45b882ec0e0a59e89f907bc23c13fef00962d70fc188a867d0a70006caf011007be1c01382c79c7e88e56d36d43dd4ad853ffc0252da24666228817b401d84da4b01d87e98158729c3ba449e461a001ec011fde000202286e6fbfdc491076f787256808003df84b8524b5ab8cc23d33402c1d82ad7a780a5 (by decide +kernel)
theorem h15_111 : Good 17 9 P 7 15 t15_111 := growS level16 (certifyS [(169,0xedcb9a876543210)] 1 b15_111_0)
abbrev t15_112 : Nat := 0x12510654490c10c3202b602a1033083c682807c0618016c030830f044d04
abbrev c15_112 := certify 9 P 7 15 t15_112 hosts16
def b15_112_0 := c15_112 19 0x412cc860e414700c0822054946044104108c54c080aa0e3000c880250202012160178088500de0241 0x739350a64476800000728001d8b6c9f4c43982510b22284d4da507e86e8161bf83be7041160b23de688a1a94b7eb8972632c30e51c445f43f03ff5dbb44b0f807e0df83a027003043abf002076cfc805609aead86a3 (by decide +kernel)
theorem h15_112 : Good 17 9 P 7 15 t15_112 := growS level16 (certifyS [(0xd8c6b352a190,0xe86310d7c24b5a9)] 1 b15_112_0)
abbrev t15_113 : Nat := 0x3a40440c4105408320334033103a083c403c07c007c021c130c20f041e08
abbrev c15_113 := certify 9 P 7 15 t15_113 hosts16
def b15_113_0 := c15_113 19 0x4a53e11821620094027e0004128201210d8183c0c100a440108048070401ee40051002d02bc04820409 0x13fb72e9f8f91dcc9f13c83c13b3ffc000f40017c768478411e99701707ba8dcee3023fff004fc001dfff6202422fa1c2fd211457db640424c0f07206e0400fbf80215a077ff883fdcfa84c4583cac6a60921bcead08a3 (by decide +kernel)
theorem h15_113 : Good 17 9 P 7 15 t15_113 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdba7963120,0xebcd768a9541032)] 1 b15_113_0)
abbrev t15_114 : Nat := 0x216010e00850043003f40292031103a083c07c045c026c074406c801f00
abbrev c15_114 := certify 9 P 7 15 t15_114 hosts16
def b15_114_0 := c15_114 22 0x210202210810c580c201210050b8180824180a8f03108098c0601cf00110240a8054c0d6443b04109801401ff8c01 0x125d2157883f15afd484528e242e0fc01377b43f0c00e40dcf0fb0af0039e9988a3bc1e1e023fc51d0d111400008cb4c3fe0ec67f255602487b86c0390f20030ddbbfbdfa20d21ff0ef1147bb8001047800023a055c1a1ebd9b6c0ea49e6666833db530ed9e (by decide +kernel)
theorem h15_114 : Good 17 9 P 7 15 t15_114 := growS level16 (certifyS [(0xed9843,0xdecba8976534210),(0xcb7621,0xedbca9867543120)] 1 b15_114_0)
abbrev t15_115 : Nat := 0xd30247010d02c3003f28381032482c682807c0470016c034806d007c00
abbrev c15_115 := certify 9 P 7 15 t15_115 hosts16
def b15_115_0 := c15_115 15 0x77c0cb41e440125a1841049216015b080680484819e0441050f8102405020211 0xc61f01d042582ba1f6244963a93a8730020853fd262a8472e581a43b3102a700fc1801ff0bd214111c1e83bb6024ff0ea1dd11600108c80f71cf1862048cb2e6a3 (by decide +kernel)
theorem h15_115 : Good 17 9 P 7 15 t15_115 := growS level16 (certifyS [(0xe9d7b65130,0x97c6ae8db140253),(0xedc897534210,0xde8ba7c96325401)] 1 b15_115_0)
abbrev t15_116 : Nat := 0x454020e010d00c3402b20311032083c482807c0438034c070802d001e00
abbrev c15_116 := certify 9 P 7 15 t15_116 hosts16
def b15_116_0 := c15_116 22 0x3680b29b404501839af00c201b8e031100811049e0701010128c4284090380c70890c0044400a0537081282014046200ff 0x726ef690facf46ef20d19fecd60396c7841c499cda37d11528adca820f17d49bc88e0060fb2067fea21bbc5b00d1140001f0561ec21e8b70874b84916e969072bd0ef0b1078185034c47e5e809073ba65a001fff7fbf1011500008c0001f00107fd0354cda47ea864219e (by decide +kernel)
theorem h15_116 : Good 17 9 P 7 15 t15_116 := growS level16 (certifyS [(0xdc9810,0xecdba8976543201),(0xc9d85342,0xe89bacd76325410)] 1 b15_116_0)
abbrev t15_117 : Nat := 0x455020e010d00c3402a20311032083c482807c0438034c070802d005a00
abbrev c15_117 := certify 9 P 7 15 t15_117 hosts16
def b15_117_0 := c15_117 20 0x8048d14d288f8e0369818060404224011022088404800a283b8008880140902040900af814dc204200ff 0x1c25458e08200001de1062ac019fc4712bdf7a211da0115ed047fb107f884b794447c03fc16809df1fe000ff086597e88a0000f8e989f5188f0027f84013d6948619b465ab0d500008fd035ccde47ea864219e (by decide +kernel)
theorem h15_117 : Good 17 9 P 7 15 t15_117 := growS level16 (certifyS [(0xc9d85342,0xe89bacd76325410)] 1 b15_117_0)
abbrev t15_118 : Nat := 0x454024e014d00c3402b20311032083c782007c04380348070802d001e00
abbrev c15_118 := certify 9 P 7 15 t15_118 hosts16
def b15_118_0 := c15_118 26 0x3dd07fa0be9618c34c7a063c2307858554c200a0211506390084800a018112398110442020c37011081204201a200580808073e015e0409 0x11e179f5883effdf4d023a28604d2449bee89c0a11e1d92001cdcc3a5d87f439208fd127de9a041c800421bfbd25f422f0010f10f59a21c2020ef16a0f208e339eed0e600b84a1ccc13f00d4519dc18f87880087e027ef0af8f88ad6698867f3a1c38c45f4921c1a8441f58396b404062064b1c8ca3 (by decide +kernel)
theorem h15_118 : Good 17 9 P 7 15 t15_118 := growS level16 (certifyS [(0xdc9810,0xecdba8976543201)] 1 b15_118_0)
abbrev t15_119 : Nat := 0x213010e00890047003f402c20311036083807c045c036402e806c805d00
abbrev c15_119 := certify 9 P 7 15 t15_119 hosts16
def b15_119_0 := c15_119 12 0x1084e440c20121b030802c20048402088100a09047c080a00ff 0x6b656e774472d3b7f43b0ff1ef0df8003bffefff9445fde0200011c5257dafe2497ff9fe988ffffb400023e00011805c1451649ea864219e (by decide +kernel)
theorem h15_119 : Good 17 9 P 7 15 t15_119 := growS level16 (certifyS [(0xb8d65241,0xe6c8a9b7d213540),(0xdbe986542130,0x9bcdae678450123)] 1 b15_119_0)
abbrev t15_120 : Nat := 0x28a0256010d00c3003f602110324834282807c02580544034806d001e00
abbrev c15_120 := certify 9 P 7 15 t15_120 hosts16
def b15_120_0 := c15_120 23 0x6d05aa3682b09df03059595c3e8296104906a9840548023080102208220481b602412002824ec0a6e0211804f80cbc100a0409 0xfffff00000000000fecfde76acac50ae94e2690a2ed6512e9a8d6d7c472daea7bc11e00410eb0eb9087fec43d10e7ff4b2b08477ff10063000046cc308343d4d9919872331bc00e757d8f007bdd039c1a23fff00010f700108df2478837fd03fc3c22c0001180003e06c50a8ea3 (by decide +kernel)
theorem h15_120 : Good 17 9 P 7 15 t15_120 := growS level16 (certifyS [(0xeb9630,0xbdcea6879540213),(0xb9d7e651,0x67c9ab8de143250)] 1 b15_120_0)
abbrev t15_121 : Nat := 0x2a80254010d00c3003f600310324814282845402580544034800f001e00
abbrev c15_121 := certify 9 P 7 15 t15_121 hosts16
def b15_121_0 := c15_121 9 0x1b41734ef8181c3c201a41cb0439800fc08120211 0x2f8476bd3a202e88ce24d2aa7a5289a800047d843637623f107d37c114442a60b424e000d8002e0487ceaca3 (by decide +kernel)
theorem h15_121 : Good 17 9 P 7 15 t15_121 := growS level16 (certifyS [(0xb9d7e6,0x67c9ab8de543210),(0xed765432,0xdecba9867452310),(0xc8534210,0xed8ba9c76325401),(0xdb974120,0xebcda7896513042)] 2 b15_121_0)
abbrev t15_122 : Nat := 0x4460215010d00c34039202a1032083c483807c025c016c070804b003c00
abbrev c15_122 := certify 9 P 7 15 t15_122 hosts16
def b15_122_0 := c15_122 10 0x3680b10100506049001501d604810970c10dc1042cc01 0x2d36e3f421c0953e8e244a6e80b712eb3ae5e688af8401043d07bfecc3b0da1077f092517c1e41fc00011bd467e38649b9530ed9e (by decide +kernel)
theorem h15_122 : Good 17 9 P 7 15 t15_122 := growS level16 (certifyS [(0xeba720,0xbdce798a6543012),(0xdc9843,0xecdba8976534210),(0xb9e865a473c2d0,0x80294be356a7c1d)] 1 b15_122_0)
abbrev t15_123 : Nat := 0x41a0254010d00c34025202b1032083c282807c0618152c034824b041e10
abbrev c15_123 := certify 9 P 7 15 t15_123 hosts16
def b15_123_0 := c15_123 23 0x6c4e26b6a6fb8f1cbf469e93cf417f84bf860bc381c86962101cb0188804880203210340816050e6e0a25020482865403a0a15 0x8807bb08cfb4feff50ee38f4fb344e8becfe260bf48c07ac908ea0e6220032b10ccce100510c1a6e9e308a3dc0250ca6b7a8892fe7e1bfa127512790508a002087cbe6db0efdb7fdb87accc05ae1fb00f50b40d012d610c5f72e887a798833b445517f200f11c135ceee212fd5356e5e47d30ec419e (by decide +kernel)
theorem h15_123 : Good 17 9 P 7 15 t15_123 := growS level16 (certifyS [(0xcae853,0x8dabc9e76345210),(0xeca84210,0xcdeb89a76523401),(0xdb974120,0xebcda7896513042)] 1 b15_123_0)
abbrev t15_124 : Nat := 0x215011300890047003f402a202c1036083807c064c017404d802e807c00
abbrev c15_124 := certify 9 P 7 15 t15_124 hosts16
def b15_124_0 := c15_124 19 0x35fc800a10810810e440c20121d030b8184015000a42011080814868156200902c09047c082200ff 0x17fffff00092a8a4fd70866220040023ddf141f0f4b1ede20ede43614887fef86fc001df4903c46228129b87384901e3fc20acaa2161362480183f005d050e5fffb1fe024e00011805c1451649ea864219e (by decide +kernel)
theorem h15_124 : Good 17 9 P 7 15 t15_124 := growS level16 (certifyS [(0xed9821,0xdecba8976543120),(0xdb8642,0xebcda9678523410)] 2 b15_124_0)
abbrev t15_125 : Nat := 0x4550246010d00c3402a20391032083c682807c0438016c070802d005a00
abbrev c15_125 := certify 9 P 7 15 t15_125 hosts16
def b15_125_0 := c15_125 25 0xb0530e0b84025288f4e03012080844063ec0cb0840c03ac80430005105b9072c088281012002880140902040900af814dc2042aa21 0x6646ff6c08a006793b10584a8cfa10c5e002bf88a1276296512525fc8f4447e1fff800fe050595e08a3c42041bbd1003f0f621dd5e1c8f007f86fd641d1b51dec811ca3547503f0123fc0017ff1f00d008f0027f84013d6948619b465ab0d500008fd218335247db730e79e (by decide +kernel)
theorem h15_125 : Good 17 9 P 7 15 t15_125 := growS level16 (certifyS [(0xdb9720,0xebcda7896543012)] 1 b15_125_0)
abbrev t15_126 : Nat := 0x45a0254014d00c34025202b1032083c782007c06181528034824b041e10
abbrev c15_126 := certify 9 P 7 15 t15_126 hosts16
def b15_126_0 := c15_126 11 0x6a3825297bf6cd35eb1a1ebc2902048901188291428a201dd 0x800000000000000010f7f6e5d3c886030c2e2798957087a88539ff445ab65fed1c4b0d2012e443bffa069e229611a07888fc1cfd7422383a8ee6eb25ca864219d (by decide +kernel)
theorem h15_126 : Good 17 9 P 7 15 t15_126 := growS level16 (certifyS [(0xc9d85261,0xe89bacd71243560),(0xeca84210,0xcdeb89a76523401),(0xdb974120,0xebcda7896513042),(0xe5948371,0x5dcba4316e98270)] 3 b15_126_0)
abbrev t15_127 : Nat := 0x3450e14010d20c3202b602a5032083c483807c021c116c070820f045c10
abbrev c15_127 := certify 9 P 7 15 t15_127 hosts16
def b15_127_0 := c15_127 23 0x5820c050300ab0924c04048042022100c090015085e014115568201c7a90322e1b132200b2c0c081210050490a8014058240eb 0x144eda1686ff8000f7dd4ca2220f6d1de8d11403fbc01c96530341df0016806e44c654877d8f83343d35655769093f1ce700e44140e6a84786ec2880fdbadf241cfd90d92f88e2fe0850e45d64cc37fdf20e03b5d51061011e433f7de88a3dc05f4106cdd7f81ca279be1c8a5 (by decide +kernel)
theorem h15_127 : Good 17 9 P 7 15 t15_127 := growS level16 (certifyS [(0xdba7964120,0xebcd768a9513042)] 1 b15_127_0)
abbrev t15_128 : Nat := 0xe140246010d40c3402b60291032083c283807c041c116c070802d001e10
abbrev c15_128 := certify 9 P 7 15 t15_128 hosts16
def b15_128_0 := c15_128 6 0x36a722830d3010880486023e0409 0x3ff6e5d40f587450be27c831cfb8248a6c8be1425ffff9a9188f80261c4caf06a3 (by decide +kernel)
theorem h15_128 : Good 17 9 P 7 15 t15_128 := growS level16 (certifyS [(0xa9b6e57482d130,0x51c69a24be708d3),(0xebc8a796532140,0xbd8e76ca9305124)] 3 b15_128_0)
abbrev t15_129 : Nat := 0x20e010d008b0047003f403120321034083807c007c074406c805d003e00
abbrev c15_129 := certify 9 P 7 15 t15_129 hosts16
def b15_129_0 := c15_129 11 0x41cfc208221053a01845042e0610050402884040e8200ff 0xd66e6a5e8493c8d1c282282ca66ed117bbc2bfc3f2d3d3ec3be000ebf7a03c4c490220e10deceb876e624fc8b90c9649ea864219e (by decide +kernel)
theorem h15_129 : Good 17 9 P 7 15 t15_129 := growS level16 (certifyS [(84,0xedcba9876453210),(0xdc8721,0xecdba9786543120),(0xcb7632,0xedbca9867542310),(0xed9810,0xdecba8976543201)] 2 b15_129_0)
abbrev t15_130 : Nat := 0x213010d008b0047003f402c20321034083807c045c036402e805d007c00
abbrev c15_130 := certify 9 P 7 15 t15_130 hosts16
def b15_130_0 := c15_130 14 0x208259032a818404626061b0308029001410228401c38188404081200ff 0x62ffea002087f7f806f4001d0e030e0dceffc0ac3bc027fb57fe0311d1c83a61c863006839fddfdffe2280183e000442dd65f6ba264bea864219e (by decide +kernel)
theorem h15_130 : Good 17 9 P 7 15 t15_130 := growS level16 (certifyS [(0xcb7632,0xedbca9867542310),(0xd9e8b7c64150,0x8967adebc013245)] 1 b15_130_0)
abbrev t15_131 : Nat := 0x25a0e14010d20c3202b60211032083c482407c06181548030c24d041e10
abbrev c15_131 := certify 9 P 7 15 t15_131 hosts16
def b15_131_0 := c15_131 17 0x1b4a01ae103b062c09028627430788404361640111004822041a56080501208088411d64021 0xfbfd974fb0b8c83a78969d8038843c76f20c1e947119c1df7000086ed9fa926a238cb86e1ac4957289160fe7544b86bcf2fb4877123b8dc1125ed843a43f4f73bb8736d4bbc0e769d767884722fcdd3211e2ca9b380a4 (by decide +kernel)
theorem h15_131 : Good 17 9 P 7 15 t15_131 := growS level16 (certifyS [(0xe5a48371,0x5dcb49316ea8270),(0xdba7964120,0xebcd768a9513042)] 1 b15_131_0)
abbrev t15_132 : Nat := 0x2190115008b0047003f4026202a1034083807c064c055402e801f007c00
abbrev c15_132 := certify 9 P 7 15 t15_132 hosts16
def b15_132_0 := c15_132 5 0x36030b8184014420200ff 0x444bffe43fe000ebfbbbffc849d6616ba6a4bea864219e (by decide +kernel)
theorem h15_132 : Good 17 9 P 7 15 t15_132 := growS level16 (certifyS [(0xdc874321,0xecdba9786534120),(0xeb964231,0xbdcea6879521430),(0xd9e85410,0x89cbade76453201),(0xedcb987632,0xdebca8967542310)] 2 b15_132_0)
abbrev t15_133 : Nat := 0x29404614010d4083202b202b5032083c403c07c021c116c030c20f041e10
abbrev c15_133 := certify 9 P 7 15 t15_133 hosts16
def b15_133_0 := c15_133 28 0x2c0e0005085e0809a1859008602025e0382008f80c048278130108804458e062201020482205008220051004c034e00e6004510699004440e7820f 0x115b1208843e83fbe01eceddf420218ccb37b441417065008365a1b22623c5b577c3900007c3b8ffc370df44169d14ba41d8602015d03009653f28f76248009bffe00b4341bbf6024d5872a407fc11dff0e71cf74b83fca3062f622fff004fc001d66f89007300067f380278efe2c330921bceade6a3 (by decide +kernel)
theorem h15_133 : Good 17 9 P 7 15 t15_133 := growS level16 (certifyS [(169,0xedcb9a876543210)] 1 b15_133_0)
abbrev t15_134 : Nat := 0x29484614010d4083202b202b5032083c403407c021c1568030c20f041e10
abbrev c15_134 := certify 9 P 7 15 t15_134 hosts16
def b15_134_0 := c15_134 30 0x2b2b0a95961d2daa25c4a539023e1e980160c5880250283800143078202686168841064082605ca065e030120d604c04220111100288804081218058c79c834c802303af 0x9d3b9ed1961262e7a163f37f04cc93f7b990b9c45943662a6a91a43e2537b2431d56d7ff0e0f27e77f125167c95e10e00210e05b16a69c1df417e7f0f676f798110c6659bda20dc0d2b33117bbca20cdfdde0ae30a489a20d001b1921145d8e84373a259e03b0fda82ba0601289d59136c4902a3032011dfff005bfbe41c07731142a68127a014801cc0118e0812c98921faafc6ca3 (by decide +kernel)
theorem h15_134 : Good 17 9 P 7 15 t15_134 := growS level16 (certifyS [(169,0xedcb9a876543210),(0xcb87e231,0x2dbca9786541e30)] 1 b15_134_0)
abbrev t15_135 : Nat := 0x2b404414010d4083202b402b5032083c403c07c021c116c030c20f041e10
abbrev c15_135 := certify 9 P 7 15 t15_135 hosts16
def b15_135_0 := c15_135 24 0x94a7204027c0b02c08fc000891cc048202112f019a40c13020141008892c0c1e0644010190803bc400a02811004904848443820f 0x13fdb974f7a814735f8bf5e68050228ad8902421801fd8839bda23890f2333116f9002753690f8725a9e257e23a000750889086a10f20c0e437cb4c37fffe053ffec7c484543f8216cddc6cb9c498080422dbf3b61fb05e3530f7df202f3847a23c0583b03cac6ee8921bceade6a3 (by decide +kernel)
theorem h15_135 : Good 17 9 P 7 15 t15_135 := growS level16 (certifyS [(0xdba7964120,0xebcd768a9513042)] 1 b15_135_0)
abbrev t15_136 : Nat := 0x4a90255010d00c3405620aa10324a142c2843442588525034a00f007800
abbrev c15_136 := certify 9 P 7 15 t15_136 hosts16
def b15_136_0 := c15_136 6 0x20236011f00908803420e20c89 0x348000003d8000e82b00000025dbc03441d8117858988e04a90d26a3 (by decide +kernel)
theorem h15_136 : Good 17 9 P 7 15 t15_136 := growS level16 (certifyS [(0xeda9765432,0xdecb9a867452310),(0xa796d5e4b180,0x45c1760a9de32b8),(0xdae9c8534210,0x9a8bdec76325401)] 3 b15_136_0)
abbrev t15_137 : Nat := 0x456024e014500c340292031103a083c782007c043802580708069001e00
abbrev c15_137 := certify 9 P 7 15 t15_137 hosts16
def b15_137_0 := c15_137 9 0x17f03f01180886814e016f04028210412760181 0x5c7b5197024d42db6b7625e1aeb1eb1143977ec5024ff7556f0115ffffa18ffaff00d41a19867124ca864219d (by decide +kernel)
theorem h15_137 : Good 17 9 P 7 15 t15_137 := growS level16 (certifyS [(0xeda943,0xdecb9a876534210),(0xcb8721,0xedbca9786543120),(0xcab9e8d7653241,0x87a9cbed5612340)] 1 b15_137_0)
abbrev t15_138 : Nat := 0x570651014c00c3202e202e1033083c782007c06180168156804f006908
abbrev c15_138 := certify 9 P 7 15 t15_138 hosts16
def b15_138_0 := c15_138 24 0xc25182206001b02853071c90cc080a200511009650c36865a438783a0104106200ef20089053c030204410204806ec04621809 0x9b320a731146079ff908b7dfca0076ce032c704506f771288268943974450fffb30dea1ebd0cfed0070cc95f9fc1c8f16094662dfe20470e4f870b04b1ead352611cb40b8903fe9e3e4872d001180768015c3dfd80222c738000390c51886811cbba1541c87475d5608e08ed8534a3 (by decide +kernel)
theorem h15_138 : Good 17 9 P 7 15 t15_138 := growS level16 (certifyS [(169,0xedcb9a876543210),(0x86b432d1e0,0x1c4a96785b23de)] 1 b15_138_0)
abbrev t15_139 : Nat := 0x128a0b0c414520c3003f603130324834183807c007c0644034804d001e00
abbrev c15_139 := certify 9 P 7 15 t15_139 hosts16
def b15_139_0 := c15_139 12 0xda0b647fc0f3e0e100d0864e034e80020141100280485023e00ff 0x119821798a6c576c5d135fedb41340f8e661c39980a059849cf63749a22daec754722583c4384393edf0ee711ff7f887f84700103f0211ffbf8006bce03051645ea864219e (by decide +kernel)
theorem h15_139 : Good 17 9 P 7 15 t15_139 := growS level16 (certifyS [(84,0xedcba9876453210),(0xedcb8721,0xdebca9786543120),(0xdceb9630,0xbcdea6879540213),(0xec98763210,0xcdeba8967542301)] 1 b15_139_0)
abbrev t15_140 : Nat := 0x2540651014c00c3202e602a1033083c782007c06180168154810f00290c
abbrev c15_140 := certify 9 P 7 15 t15_140 hosts16
def b15_140_0 := c15_140 28 0xc145b820f08468433306384204050300412080888062c0e13470804c828c41660481007590084030300114002a01044012002520a79005442020441 0x2e986103845cf3e0310fda0000007bc8caf6e045b505c51082d33afe0e5a010e01cb3302083987c42e9f11cab5d2d07b49e7eec086da9819076633cbf49096d82142d06274ea1e9662d586e01e10a6ff06cdc064743f028e6e0dc2e3df907a3dc0261bb00541d8cf05047a00ae14acce41164521ed0ee49a36cb0a4 (by decide +kernel)
theorem h15_140 : Good 17 9 P 7 15 t15_140 := grow level16 b15_140_0
abbrev t15_141 : Nat := 0x2560651014c02c3202e68281033083c782007c06180168154814d00290c
abbrev c15_141 := certify 9 P 7 15 t15_141 hosts16
def b15_141_0 := c15_141 24 0x524980a060012a00592198a8062c0e021105a58681c160e0405042782204002a130f107582084030200251080a80ec08121009 0x6b92538644768322083b48c94daa22a96927a841720a7c2022956ba5a0f4251d5178474b2f948043a57e71e1e83204d0d70006d22d8ad0ed0003b00067de1f0f4447ceff007211c87371d8847deb9b1072b69395077943b0fc4452c3c3d01e8014210e9c186109208f94b2ca3 (by decide +kernel)
theorem h15_141 : Good 17 9 P 7 15 t15_141 := growS level16 (certifyS [(0xdba741,0xebcd798a6513240)] 1 b15_141_0)
abbrev t15_142 : Nat := 0x5505450b0c10c3203a10333032083c682807c0478014c170820f046a08
abbrev c15_142 := certify 9 P 7 15 t15_142 hosts16
def b15_142_0 := c15_142 39 0x1ea1f8093c44025f7c701f020d21020881c045a830d019680054080809040502428f8020c0015080208410240a004421430011340088806ac061009098b8645c5e2601210110c30cc88130101238f9008601d62009 0x2b54c4cec4240cb332241a9b82dfec6c05fdc48ba8fa70114ea2bef8047e9c412800800b413dc14955f0920f507b705bc001d37dc327d11db497f90edbbbe85ba913a61bffff900d737fe2c1cd3af480f117a56bf61cf000f003956a7da87300461de205a6849d9a44519d73cb0ff313ad107bcad08c1bfc0f3d00f688a0760eead01f1008b035cdc35001d02bd1fc0103b0c0955ea11c23635ca0475e6147df11ed5ddf7888bffda3fc1f800011a29d961a6a5 (by decide +kernel)
theorem h15_142 : Good 17 9 P 7 15 t15_142 := grow level16 b15_142_0
abbrev t15_143 : Nat := 0x11505510b0c10c3202e10337022083c282c07c0628014c154c00f006a08
abbrev c15_143 := certify 9 P 7 15 t15_143 hosts16
def b15_143_0 := c15_143 13 0x804104028151c029e01810088882cd000b0041604d8135c10120841 0x72b98eab812d9ff4001ce3fb215a00076000cc95eb37b11773c84b43f0e1dbc81e837b4bc39da88823422fa6bd99a1163b7fa80ee49b2b162a4 (by decide +kernel)
theorem h15_143 : Good 17 9 P 7 15 t15_143 := growS level16 (certifyS [(0xba98c5e46372d0,0x405ab8923ce671d)] 1 b15_143_0)
abbrev t15_144 : Nat := 0x5d05450b0c10c3203a10333032083c682007c04780548070820f046a00
abbrev c15_144 := certify 9 P 7 15 t15_144 hosts16
def b15_144_0 := c15_144 25 0x1a08ba905c00140e0e04090e098505c18660533021b900450022c04b80208055c2082044101208033c09021021040288015000a0019 0x3801a39384583661e6443d81ed35a8939e7b0a6cb462ee208b0470b6874fb90ed614e14bff4015b7f7791a04911ad6f3111d75ff2003f0010016af14fcf87e800360006641bc27dff0001add1a86bd1179212ad0ec0001f1550f11011ff96670188aed50018760cb86e84a3 (by decide +kernel)
theorem h15_144 : Good 17 9 P 7 15 t15_144 := grow level16 b15_144_0
abbrev t15_145 : Nat := 0x5d0554034c00c3202b10333023083c782007c06280548070820f044f00
abbrev c15_145 := certify 9 P 7 15 t15_145 hosts16
def b15_145_0 := c15_145 25 0x1c283a145d083e00423d030ea18704e00220211023981204080aa0a7201088024400a040900c082204100a01af2080b00bc04424019 0x6c0349c484722c001c3b435786d60937caf390e475c0000047fffbc47882000ba445cbc398a73e58728001d4001b7977df9e09200108569fcba43f7480c280fe8d7a38a88a16c1f55c2387c3e883932d382bf2f67760ffe4a9dab4470e3c1d01e80182100090520785ac8aa3 (by decide +kernel)
theorem h15_145 : Good 17 9 P 7 15 t15_145 := growS level16 (certifyS [(0xdca943,0xecdb9a876534210)] 1 b15_145_0)
abbrev t15_146 : Nat := 0x55405510b0c10c3602a10337022083c682807c0628014c150830f042a0c
abbrev c15_146 := certify 9 P 7 15 t15_146 hosts16
def b15_146_0 := c15_146 21 0x1b5aa60daeec86228c0482c08f4080a0104a48e210110028402406420211098380c3c0a8e001500a78060440120125 0x1bbf9cb48968a2237112077ac6add87722a7e2479372e94479ec05583bc044231d1e12c62f0ed0f6fef27f208a778c39104511beaa0883f48863b42381dbb10821887efa0884923f7216b23809c39a000ee25b215a00077316ec0c08a09067335896186dce8aa3 (by decide +kernel)
theorem h15_146 : Good 17 9 P 7 15 t15_146 := growS level16 (certifyS [(0xedcb97863120,0xdebca7698541032)] 1 b15_146_0)
abbrev t15_147 : Nat := 0x30864611414800c3202e202e10334838183007c021c4168146114f00290c
abbrev c15_147 := certify 9 P 7 15 t15_147 hosts16
def b15_147_0 := c15_147 13 0xe0334319884044402428f0220c4d1c101218110468c00b6818e2005 0xa001e619dd971986f00de0a4310bc5944784ec580c11c348000008bff7ff88045e34aa62511c03dc1ee0248b0d12ec08fb802c01b8009819cb4372a5 (by decide +kernel)
theorem h15_147 : Good 17 9 P 7 15 t15_147 := growS level16 (certifyS [(169,0xedcb9a876543210),(210,0xe2cba9876543d10),(0xcb8731e0,0xdbca978654123e),(0xda54e39210,0x3acbd287645e901)] 1 b15_147_0)
abbrev t15_148 : Nat := 0x91505510b0c50c2202e10337022083c282c07c0628014c154c00f006208
abbrev c15_148 := certify 9 P 7 15 t15_148 hosts16
def b15_148_0 := c15_148 18 0x31146028122008f40ce102100904028151c029e011140028009408e600f34020840440812a03b 0x2405747bc2387ad43c07efb815c3e23f45903262180baa550f7fa60038024b3fe80039c7f642ba000ee72dd4a8114c175e987bc2e20a7045504c85200e0056c962a70e7a8fc0b608be0e80a65629f0baa4 (by decide +kernel)
theorem h15_148 : Good 17 9 P 7 15 t15_148 := growS level16 (certifyS [(0xedbac5736240,0xde5ab9832c07614)] 1 b15_148_0)
abbrev t15_149 : Nat := 0x2650095064c01c310335092083c2a28581045802740118371020e0c6c08
abbrev c15_149 := certify 9 P 7 15 t15_149 hosts16
def b15_149_0 := c15_149 33 0x153ec8caa430e20106809e4111082088404082228091c119208413460829049982104004a39131c498664e0c1e82812090880a411ae481120188c4cc236630b3400292024071e0019 0x387f103f6a17f0003f8ec4f9b0daa65dd15c5e717e1839f7c1b461ec6d19a2b1177f39c00ef400010c447848decc1ee2aa8d607e5801800767e7d8578001d6808e887215e0138000dc1fc0300f43bfffc37fa404214bde9ff124c0a302fd572efcc11cff2827220dddf0fe008c7835fa1dfbcf539608edd0002076fd00461946101f124004d0ebba30ee802a0ead9048a3 (by decide +kernel)
theorem h15_149 : Good 17 9 P 7 15 t15_149 := growS level16 (certifyS [(0xd5e4a280,0x45cb29076de3a18)] 1 b15_149_0)
abbrev t15_150 : Nat := 0x1a9002d4444c414310336023083c6028382007c06500118331030e0c0e0c
abbrev c15_150 := certify 9 P 7 15 t15_150 hosts16
def b15_150_0 := c15_150 30 0x36a3871b5b5ec31619834c7446323341089400452c608251c09810443067c50b080280074102a2353001a8420422e60221c187840340883048f00c08153c101a8041 0x10875e94f3a909426429d76b501fa10deab9c5824ac2fc88eae3a6f3045ceffe64043000042a4c059c04576f66040821b9fe08779ca7a581fe4f5bcc399e746f8722507cef023f4eeb7f0f5f739b2a08be39f400105b245990424fe6805c1df92b16b311599a9200ee02008c3767521224a0000019a60b4019b1fc7bc3987fc82bf3beec1ac00011fd003e0918ebaca3 (by decide +kernel)
theorem h15_150 : Good 17 9 P 7 15 t15_150 := growS level16 (certifyS [(16,0xedcba9876543201),(0xbac8e564,0x5d8ab9c74e63210)] 1 b15_150_0)
abbrev t15_151 : Nat := 0x1a9000d5444c414310334023083c6028382007c06500118331020e0c2e08
abbrev c15_151 := certify 9 P 7 15 t15_151 hosts16
def b15_151_0 := c15_151 27 0x7d2bf8d1e62c34020e608c084390330cb18e04c082209530c199783c08a20809000c82014200b011f08208009500a2022102409143c0302054f 0x4b3eda80d07092787e2d92fb9baa24fe0842b41143dbf6f3c47002843847255077e237e660450007df00ff27ade61c843a430392bffd30dd20d09a588bf1ddfd1886e08884544590855203bf1cfa00083f294765c45ae6b0d03bddac52b811d781685bfb147e4c4580130e330b58092f9ffa41bbc2b4291c4c688720919eaeca3 (by decide +kernel)
theorem h15_151 : Good 17 9 P 7 15 t15_151 := growS level16 (certifyS [(0xbac8e564,0x5d8ab9c74e63210)] 1 b15_151_0)
def hosts15 : List Nat := [t15_0,t15_1,t15_2,t15_3,t15_4,t15_5,t15_6,t15_7,t15_8,t15_9,t15_10,t15_11,t15_12,t15_13,t15_14,t15_15,t15_16,t15_17,t15_18,t15_19,t15_20,t15_21,t15_22,t15_23,t15_24,t15_25,t15_26,t15_27,t15_28,t15_29,t15_30,t15_31,t15_32,t15_33,t15_34,t15_35,t15_36,t15_37,t15_38,t15_39,t15_40,t15_41,t15_42,t15_43,t15_44,t15_45,t15_46,t15_47,t15_48,t15_49,t15_50,t15_51,t15_52,t15_53,t15_54,t15_55,t15_56,t15_57,t15_58,t15_59,t15_60,t15_61,t15_62,t15_63,t15_64,t15_65,t15_66,t15_67,t15_68,t15_69,t15_70,t15_71,t15_72,t15_73,t15_74,t15_75,t15_76,t15_77,t15_78,t15_79,t15_80,t15_81,t15_82,t15_83,t15_84,t15_85,t15_86,t15_87,t15_88,t15_89,t15_90,t15_91,t15_92,t15_93,t15_94,t15_95,t15_96,t15_97,t15_98,t15_99,t15_100,t15_101,t15_102,t15_103,t15_104,t15_105,t15_106,t15_107,t15_108,t15_109,t15_110,t15_111,t15_112,t15_113,t15_114,t15_115,t15_116,t15_117,t15_118,t15_119,t15_120,t15_121,t15_122,t15_123,t15_124,t15_125,t15_126,t15_127,t15_128,t15_129,t15_130,t15_131,t15_132,t15_133,t15_134,t15_135,t15_136,t15_137,t15_138,t15_139,t15_140,t15_141,t15_142,t15_143,t15_144,t15_145,t15_146,t15_147,t15_148,t15_149,t15_150,t15_151]
set_option maxRecDepth 8000 in
theorem level15 : ∀ h∈hosts15, Good 17 9 P 7 15 h := by
  intro h hh
  simp only [hosts15,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h15_125
  · exact h15_126
  · exact h15_127
  · exact h15_128
  · exact h15_129
  · exact h15_130
  · exact h15_131
  · exact h15_132
  · exact h15_133
  · exact h15_134
  · exact h15_135
  · exact h15_136
  · exact h15_137
  · exact h15_138
  · exact h15_139
  · exact h15_140
  · exact h15_141
  · exact h15_142
  · exact h15_143
  · exact h15_144
  · exact h15_145
  · exact h15_146
  · exact h15_147
  · exact h15_148
  · exact h15_149
  · exact h15_150
  · exact h15_151

abbrev t14_0 : Nat := 0x3f005f00c3003f003f003f083c182027c03780378037803f003f00
abbrev c14_0 := certify 9 P 7 14 t14_0 hosts15
def b14_0_0 := c14_0 19 0xd303f2034c915c031e031d031c051c810e810c310e150c0d01eb20ef05720820f3017b41010181 0x4b004fb0ec1afe8eca12f776470372c12c2bffe012e0007784d305b0cf0000e4023c0c370d500b0211c0001f1101cc73c4b411a760721afff0022387ebfc86fafb150c62c96a51f24eeccccc1dca864219d (by decide +kernel)
theorem h14_0 : Good 17 9 P 7 14 t14_0 := growS level15 (certifyS [(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(218,0xacbd9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_0_0)
abbrev t14_1 : Nat := 0x5f005f00c3003f003f003f083c382007c03780378037803f003f00
abbrev c14_1 := certify 9 P 7 14 t14_1 hosts15
def b14_1_0 := c14_1 27 0x91a6ec51046491a720910d5a8e08c64d05bc031c05ae03440d449520ef0e3125310572080c7120f302710c950c35063503cf0021ac0c1d061d2201200d 0x50ac956bac2b94aa7f885f9e2f0399e467b9f7a065c46a1e7e9ffa98cc04e6de6d8bc87da57c5425e774d806edbd7d866c185030e42d4724b447addaae2c093b74c2ccc450c7021fd11d5ef602ff4b4581a80147e06febbf42ddb58a8623d67cd9c23ffff7806e0020ffd034e05115a80705bef51ec0e40041fe92fb77f229dddddc396a864219e (by decide +kernel)
theorem h14_1 : Good 17 9 P 7 14 t14_1 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(220,0xcdba9876543210),(16,0xdcba9876543201),(67,0xdcba9876534210),(50,0xdcba9876542310),(0xb675a49382d1c0,0x1064325b7a98dc)] 2 b14_1_0)
abbrev t14_2 : Nat := 0xc7005f00c7003f003f003f2838382007c0178017803f003f003f00
abbrev c14_2 := certify 9 P 7 14 t14_2 hosts15
def b14_2_0 := c14_2 43 0x7c53147c53448163e6819cc8911dac90fc509196164461640d2561db03bb03fa034d052042348c6cd05e031c610c25a0db402d64a5a07b21f32105a101a005606501db037b001fb4428d0c8d068d062d031f041d00df201dfc031c0d02610181 0x8000000000000000fe0000000000000007d0000000000000003e8000000000000000fe0000000000000007d0000000000000003eedcba7efb4ce77dbdc82a1ea441fc1fa1fa22f47cd0cd1149f6b0ada006c3104194047db51a50df303214fd20750027c2fc3a12112092fe3f0ff445e41fc201efb0418c39f5e5e31a22e76a1619bb87c294b5cc1698877df808e0000fee00def71156d71ee0ec2a3bdc5047da641e1a96fd61580083ffffde01bfea0000d600008f278482f800043cda7f2724511112203b9a22000722000001bca864219d (by decide +kernel)
theorem h14_2 : Good 17 9 P 7 14 t14_2 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(219,0xbcda9876543210),(67,0xdcba9876534210),(33,0xdcba9876543120),(16,0xdcba9876543201)] 2 b14_2_0)
abbrev t14_3 : Nat := 0x3f004700c3003f003f003f083c183827c027c027c037803f003f00
abbrev c14_3 := certify 9 P 7 14 t14_3 hosts15
def b14_3_0 := c14_3 26 0x65ea02d303f2030c614c314c055c031e031d031c111c051c210e212d112d210e1520df606f056da420f3103d7400ff22014101401d200d 0x3edcba7d1d825ae1bf96009f61d835fd3d922580083e7de010671bfa341b9609615fff00960003a0006784d405b0cf0000e777a1606a0a820561abb21a623cd5fc42c0490e0a5a0511da6b0d06b3c842549d8a1684d993815258888890d44444277666660dc000000376a864219e (by decide +kernel)
theorem h14_3 : Good 17 9 P 7 14 t14_3 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(16,0xdcba9876543201),(218,0xacbd9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_3_0)
abbrev t14_4 : Nat := 0x47004700c3003f003f003f083c383807c007c007c037803f003f00
abbrev c14_4 := certify 9 P 7 14 t14_4 hosts15
def b14_4_0 := c14_4 22 0x5347cd86306210c2104616bad50ba03bc031594741f0320dfc06f20f3200502614011c005e0e3de0300ff2201c101 0x36df54077be03bede7000c00cc38ed27d4477bf8978883ebf771ba2394ff2158670800108e010c01795e52a1988d239f6c258705250208ee01300c7ff0027fff880622da2e0663c263207610eb0e0c496ef01d10eeee1a8888890d4444427b9530ed9e (by decide +kernel)
theorem h14_4 : Good 17 9 P 7 14 t14_4 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(220,0xcdba9876543210),(169,0xdcb9a876543210),(16,0xdcba9876543201),(152,0xdcba8976543210)] 2 b14_4_0)
abbrev t14_5 : Nat := 0x3f004f00c3003f003f003f083c183027c027c0378037803f003f00
abbrev c14_5 := certify 9 P 7 14 t14_5 hosts15
def b14_5_0 := c14_5 16 0x90fc56f2031e031d031c050e412d110c310e150c0d60ef21fb056f8a00221800ff2201 0xfdb974fa4dc4c9af810738460c44bffe012e0007637f34e1ceef42d0d466b542f0d500b0211c0001f959f80500922026b0df12627fe8087a1ece171c127a491291c8a22222435b97530f9e (by decide +kernel)
theorem h14_5 : Good 17 9 P 7 14 t14_5 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(218,0xacbd9876543210),(169,0xdcb9a876543210),(50,0xdcba9876542310),(152,0xdcba8976543210),(0xc7b65140,0xd76a98cb103254)] 2 b14_5_0)
abbrev t14_6 : Nat := 0x4f004f00c3003f003f003f083c383007c007c0378037803f003f00
abbrev c14_6 := certify 9 P 7 14 t14_6 hosts15
def b14_6_0 := c14_6 58 0x7c233276bb2c76bb988659488bc14e7c23c28659b48bc1de049a4a90fc50053410910d5ad8c3f243064102c1b8c34c1104c1c4512455db032acdc84c454d052d11bc031c411c311f031c05ae030ac4880e3146314615440dc0fb60efc005c25121bf21fb0572aa0adaac0c71c03144710579080c35603503ef00221800ff2201c101200d0e1d 0x5ea1a65835e18d9cfa8579669f2879c993f8000000000000001f4000000000000000fa201de17dde2260e7ddfe21e8221dda0f60000000000000007d680f9800ab46eef1fdbfca510b88b7888fbd957223eea336f07ddcd9331d39b10f03ef21a8fa68048c2fdf6ac3fc0ccf78f85bbc4af50e56780f807bff03f840457b781780820040fa41c3a3b08eb2515d58452fed000dc2b9fb87c476e81e0625ffb9e1b9eebe10d600e1093822031af53306200182560c2818721841d030641685a4c44c08e0040f80003f2db64c641243da8606b5e12bd03d1b41fe2011fb980e8388bc4ac40c451d69e87a001ffc350041fa1aaeeb015a000dddab5bc397ecfc8623ac5961a23f52b6f17115a0000007bd248948e451111121a888884e7666660e73340003730ec4219e (by decide +kernel)
theorem h14_6 : Good 17 9 P 7 14 t14_6 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(220,0xcdba9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_6_0)
abbrev t14_7 : Nat := 0xa3005f00c3003f003f003f281c182027401780178017803f003f00
abbrev c14_7 := certify 9 P 7 14 t14_7 hosts15
def b14_7_0 := c14_7 26 0x4319b03da039d032042345e030c15a0eb816f20ef02312101047120f380812009017b80050615001d08001570038f410d048dfc030181 0xbb7c1437049681312a2238111da48a85ba7eb0a6d3e88b4624f6f8e07688fed1425f0107c39ad2c5047495e60be04feefd0b40001fd0c8b06347fc2500ff00bc76ba4c0c470003c9d111f8000006a682c25000042000047da17267a4511111101eca864219d (by decide +kernel)
theorem h14_7 : Good 17 9 P 7 14 t14_7 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201)] 2 b14_7_0)
abbrev t14_8 : Nat := 0x3f00c300c3003f003f003f183c183c27c027c027c027c03f003f00
abbrev c14_8 := certify 9 P 7 14 t14_8 hosts15
def b14_8_0 := c14_8 12 0x65e9f03c031c111d032d1160cf2073047100770c356101200d 0x7beaa45c49ac9aace0e0003a5225856060b5487621f4fa5b8961e85a45b1260006d255285b9c3cc30e625d1cfa3249ddddd8396a864219e (by decide +kernel)
theorem h14_8 : Good 17 9 P 7 14 t14_8 := growS level15 (certifyS [(218,0xacbd9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(203,0xdbca9876543210),(118,0xdcba9867543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310)] 2 b14_8_0)
abbrev t14_9 : Nat := 0x4f00c300c3003f003f003f183c383007c007c0278027803f003f00
abbrev c14_9 := certify 9 P 7 14 t14_9 hosts15
def b14_9_0 := c14_9 37 0x5322a66834a6683b61f3f613baa264122c106c10c112531db037b03fa038c6cd09e0326310cc160cf800da00560af00e720d3801104d1603f0471007701410655600506350c4d064dfc036201200d 0x4000000000000000fa0000000000000007d19de0aaaab54d33483644c199510876561fcac863ea0b5f216f7f2b12bd43b629d71d8836280640445266b55b611f9be60e608a5735857480361c1fc03e23fe883e1edd129223cbe840040491cef4ee1e8000005e0df1e00e6f1069007bf6ffd80045fcb5eb61e8002e8003600b4a74a2385ac5b0d5255285a0001d1fef40e411c3efbb037db6eb863facf0cf04500107fac2e54f48a2222221b9dddddc396a864219e (by decide +kernel)
theorem h14_9 : Good 17 9 P 7 14 t14_9 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(203,0xdbca9876543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201)] 2 b14_9_0)
abbrev t14_10 : Nat := 0xa7005f00c7003f003f003f281818202740178017803f003f003f00
abbrev c14_10 := certify 9 P 7 14 t14_10 hosts15
def b14_10_0 := c14_10 16 0x46140bd5c9d032042345e03031b013b00bb040d400d200d009ffc03610102610181 0x10023737744b2db6c2b6922a16e9fac29dd1c223a04be7e1853c00000350f0c361d11f7fe0006bd0e10a4b33c27ed0b27b52288888906f3bbbbb0760000001bca864219d (by decide +kernel)
theorem h14_10 : Good 17 9 P 7 14 t14_10 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(67,0xdcba9876534210),(33,0xdcba9876543120),(16,0xdcba9876543201)] 2 b14_10_0)
abbrev t14_11 : Nat := 0x147005f01c3003f003f2838083c382007c01780178036803e003e00
abbrev c14_11 := certify 9 P 7 14 t14_11 hosts15
def b14_11_0 := c14_11 72 0x5ee1a860aefa81587081ac0a868c548f839c9150dc915b3c9150ee91518890eb2e868b106149cc91da3076eb0e8152c48c8958fe8391b7e0fae34961bf03fd0381b3ac5e0f1466a249111831076b075b0a25181508650835a0dba0cf402d403548b1c025210101ebc161800d810520f38011407108f1017b0461a005606501db2425066f048101cf0a8d0c2d062108ad026102a1051f411d081d021100df200d180d0181 0x10000000000000003e8000000000000001f4000000000000000fa0000000000000007d0000000000000003e8000000000000000813fffec000000000f3116fe507997e69c4a9dd2535f0cd03340ac45b5941e65fb8791ba424be1d7e4873401540f26cfc8b2d0282ac01192fbb8d4f68f6499641b689453fb26337a263e834aa817b37202b73000ac3eece2961f35112ee8fe317616d07359de0f6345fab3b613a8883fdbcea7e58a5a0c9bdfc07b90c08e5a55a867296a961b879fae7ac49e7bf8403bf4207a01e90ea1da9c4929d21d20fff8004b583bc803d0ff09e0def10a106bf840257b61681822fe1009790000007bc015ec10720dc43deda1cfb47b42c114190f85a18e50a520380e1c9600d873fe5a508e0000f80003e0040feb2c4c31800023fc3b4db0fc0001fdc01bbee22a4ec8d807feb3f50f4451676481aabdde15f053fd0d7fffbbc3700107e7807886bffe2017f0057cf8705a0000860001080083f93a2417c00021ef5c84492288888001dca864219d (by decide +kernel)
theorem h14_11 : Good 17 9 P 7 14 t14_11 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 1 b14_11_0)
abbrev t14_12 : Nat := 0xcf00cf00cf003f003f003f3830383007c007c03f003f003f003f00
abbrev c14_12 := certify 9 P 7 14 t14_12 hosts15
def b14_12_0 := c14_12 11 0x90fc507b0303f32d0d1c0d054d0c4d041d005ffc0301c1 0x52543ec677397b3bc0ef00e18e025869b0d710490005c0b6ab81cfeffe0b45879881ced0f04fcd5f0ef64511111101eca864219d (by decide +kernel)
theorem h14_12 : Good 17 9 P 7 14 t14_12 := growS level15 (certifyS [(220,0xcdba9876543210),(203,0xdbca9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(118,0xdcba9867543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(33,0xdcba9876543120),(16,0xdcba9876543201),(0xdac9b87564,0xa98dcb54763210)] 2 b14_12_0)
abbrev t14_13 : Nat := 0x14d005f00c3003f003f2032083c382007c01780368036801f003e00
abbrev c14_13 := certify 9 P 7 14 t14_13 hosts15
def b14_13_0 := c14_13 69 0x91510c915b30915112915110915b2c9151ae911e6c8bf336915178915122915aa07d33bc039e03ba033e034831481549511851491918190a19494518450a45070f080da0cb404908c988c548c58899489901eb81118015885902c101bb24730871048120f3803104412437210108b901e7a01928590c3928392409189508d502510291053708350231200500bf03cf810506190181 0xbdfff7e00021c1e79c877f643c7fff8e2677890dbc33c7ccf6f7ffdf800087001e721dfd90f2fffd38e677890dbc2fc848ff116fe50797ffe9c7cee901af867ffa1ed622daca0f3fffc3c8dd2125f0c001339c4765d5e2fc0dc5e617e522abae24ff003e3dc03c1bfe10742d58aed447802367e1e9ce12400010bff7400390000420040fe7ee97f07e0000840081f7fd680072800046ff3ecfe84500107e04ffff000d40001fefef0f00fc0001fd8a1aa90228c89d4e07fe940250e72de0731324d5c3de004a40222e409960d600410805bf2d283100007cb4b050cea1537c1cc004118bf40031a3e9c420ff90108ec88b43a6c17d623bd0d67710c2f49b140872d46c92c3dcd22e30dc5f82018f0057cf8705a8000460020fd669905efcfd00c7e5c588188a000013fe6c7ec39f81ea66d22ca864219d (by decide +kernel)
theorem h14_13 : Good 17 9 P 7 14 t14_13 := growS level15 (certifyS [(50,0xdcba9876542310),(169,0xdcb9a876543210)] 1 b14_13_0)
abbrev t14_14 : Nat := 0x10d00c300c3003f003f2032183c183c07c007c026c026c01f003e00
abbrev c14_14 := certify 9 P 7 14 t14_14 hosts15
def b14_14_0 := c14_14 24 0x65b6ae661cc69156c291572a915c74915cdc29513c0318111d030b152009a0cb60af085d040920730871007704410835213103316301 0x60000000000000007f0000000000000001fc000000000000000fa0000000000000007d0000000000000003e976e5d4116a68341e145d40b8008b0001d2912c2b16300e0011c40e3f04012ff7ff05bb4870883d0f4fff0011ff88000008a5a65b0c50006d25d285b000379c36c30e40081f1d9e28e211fd96efff64797530ed9e (by decide +kernel)
theorem h14_14 : Good 17 9 P 7 14 t14_14 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(118,0xdcba9867543210),(169,0xdcb9a876543210),(0xd8534210,0x8cba9d76325401)] 1 b14_14_0)
abbrev t14_15 : Nat := 0x14f005f01c3003f003f2830083c382007c01780368036803e003e00
abbrev c14_15 := certify 9 P 7 14 t14_15 hosts15
def b14_15_0 := c14_15 40 0x90eafa90eb2e614a268152c4815290614a32fe83fac3bf0381b3ac49111811c04521010573087120f38031044101eb056b013b00bb81150855083520054035070f080d048101cf810d0181024100af0211801d401d005f 0xc000000000000000fe17d53fee6d08bb2d0726980014f01ce213ffffffffffffe0f23d96721ddcc256ed58ffdcf5dd86f1300023f841e40015fff7c8481881729aff6c16c0dff800000371d3b89b9092000086437ba3ba248698864a049cfd2fe0dd00008df5df61880003fb4b150c6e2517107ba005fc1b80bd435108f40f8259676c241ee8217f06e3fffdc1bfee7185ec2c1f0c7e49540788a800046a4d140c55eef0ac0001fa81100bed787b8375ce6f00de1047f86bf59c417e4c1f0b7ef804a04691caca3 (by decide +kernel)
theorem h14_15 : Good 17 9 P 7 14 t14_15 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 1 b14_15_0)
abbrev t14_16 : Nat := 0x15c005f00c3003f003f2023083c382007c03680368036801f001f00
abbrev c14_16 := certify 9 P 7 14 t14_16 hosts15
def b14_16_0 := c14_16 36 0x9151ac90eafadb0f410dbc039e03ba033e0318150a1501eb25e3256b24eb20ef246f056f18318031413108b10835023105732101087120f3407104812009040903cf8111089d02910181 0x15c876b643c7bc00f370f5397dd520139f8503480200093bc0263aa23ff003e3dc03c1bfe1074773535a312c0081feb20a64611cfad4961cf413829003fd2184bf4158010421857c91a23f1f53a06ecd57c2d8000006267a705602c520c7cfff05b00008400010faefd0b40001080183f9fe130c4b3fc270edba9e2093c07c25e7f4001a8000029fe26362522ca864219d (by decide +kernel)
theorem h14_16 : Good 17 9 P 7 14 t14_16 := growS level15 (certifyS [(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 2 b14_16_0)
abbrev t14_17 : Nat := 0xc700c700c7003f003f003f3838383807c007c007c03f003f003f00
abbrev c14_17 := certify 9 P 7 14 t14_17 hosts15
def b14_17_0 := c14_17 20 0x1f1f8c88707c513078c3046165210c217b032b233660cf200d216561616005036ffc03e0e300ffe10101e1 0x908034000000000010ef717fffd0870001e46edba7f007a0b5dc0c1fc2019800300315a4fa862244cdcce12438bbfbc04711b6ef2ec4b0e2fefff11c5a61b0cd34f305aaca2d0673227b87b127a035d56c8aaa836220ccc351111141aeeeeeec1dca864219d (by decide +kernel)
theorem h14_17 : Good 17 9 P 7 14 t14_17 := growS level15 (certifyS [(220,0xcdba9876543210),(203,0xdbca9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(118,0xdcba9867543210),(33,0xdcba9876543120),(16,0xdcba9876543201)] 2 b14_17_0)
abbrev t14_18 : Nat := 0x14d00c300c3003f003f2032183c383007c007c0268026801f003e00
abbrev c14_18 := certify 9 P 7 14 t14_18 hosts15
def b14_18_0 := c14_18 35 0x65b6ae9bcf91498a915c74915c70915aa0915178f83318419e0380052009a0cb08c920e300e708d100db80111831040920730871007704410141200524370835210105af085d0251013f0231 0x20000000000000007d0000000000000003e8078000780007800214ffffb0001e1e003c874ca5ffdf02c119f6ffff90000000003ca0819337fea12854615034c3487a1baade4e125560703d012c37cb8037fdffc1680203e190f62f223a50a50b7f2da2d87a52ed42d600db00dfd957fe008a12fdc00765a65b0c50006d25d285b00036000671829861cfd0000b500008c0081fdd2fd000fffa7ff8808a000000c5b2c620cf004c062cb0e8a4 (by decide +kernel)
theorem h14_18 : Good 17 9 P 7 14 t14_18 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(169,0xdcb9a876543210)] 1 b14_18_0)
abbrev t14_19 : Nat := 0x8b004700c3003f003f003f2834183807c007c0274017803f003f00
abbrev c14_19 := certify 9 P 7 14 t14_19 hosts15
def b14_19_0 := c14_19 34 0x91293e049a4a05341005322a1f3f91ac3c05516cc30c2106c12c45da036ba1ec5b030cc12b12209d032042340d41c0e3a0cf400520bfa0bba09f214120f340112331fc0300ff61011c411c0d 0x31a9de5dd2011c3bc855401a1adc0c3c447bfc87998917959673ec0af0cd5fef1311081c98881ff9863893a850431fbd0f18445c1cd7c51951158000006b1c3ad3b1052a8868044746b34fd82287384290de2b40dc3e3a508c47bde4e4339416900dda48a85a12dbec35119cf9c7c4be41b421a80078031dd5b40b0fca67a85bf48025ff0000002296d4ec310022090d58d423c475edaf6491111101a88888a0d404ccccdd039530ec219e (by decide +kernel)
theorem h14_19 : Good 17 9 P 7 14 t14_19 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xdc7632,0xcdba9867542310)] 2 b14_19_0)
abbrev t14_20 : Nat := 0x4f00c700c7003f003f003f1838383007c007c027803f003f003f00
abbrev c14_20 := certify 9 P 7 14 t14_20 hosts15
def b14_20_0 := c14_20 29 0x360a5466832690fc5006c184610c2104e125617be5327b03fa030cc18c6cd060db60bb214564c582650665646503bb0c4d064d001ce4013ffc030c1d036101c1 0x2009788880e77777843f7e1e6693b96c600812543ec0b3270ee5becdf10710114b4ab50ccc18edcec47bfd88033ddf9bd5c2290002401dd200d858eb79388ef270f80e446f6269112f80000007bfdda50a84581801a0083f7a54a744578287e8732e33057cdded1ac450c80df1e11c0041f16136187348037cd66752e4555562203b1198000722000001bca864219d (by decide +kernel)
theorem h14_20 : Good 17 9 P 7 14 t14_20 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(203,0xdbca9876543210),(84,0xdcba9876453210),(33,0xdcba9876543120),(16,0xdcba9876543201),(0x76c5b4d3a29180,0x35421067cbda98)] 2 b14_20_0)
abbrev t14_21 : Nat := 0x84c00c32083003f003f003f183c303007c007c0278027801f001f00
abbrev c14_21 := certify 9 P 7 14 t14_21 hosts15
def b14_21_0 := c14_21 27 0x65e9848c7b5c8c7d306683b666834afcc39f0f2651ee03cf03ed031af10626c1c0c760af1c510c31200941010471207300770141043522310c5502d1 0x20000000000000003f8000000000000000fe0ab946539243ba8a857d78800027698801fde7441d444251ba8b0aa802002086ef157447127f36b7db847d6be12f0019bfe400330e9d881811e762ceace24de21d220f41c61a62047000003ff11e1f52186b51d39b0760060fb2cb015a50a50b40003b9c44c50e40001f1c52dc1e11fe9693f308a0e68daa4a3 (by decide +kernel)
theorem h14_21 : Good 17 9 P 7 14 t14_21 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210),(0xcbd65342,0x6bca987d325410)] 2 b14_21_0)
abbrev t14_22 : Nat := 0x145005f00c3003f003f203a083c382007c01780178036801f003e00
abbrev c14_22 := certify 9 P 7 14 t14_22 hosts15
def b14_22_0 := c14_22 62 0x8f839c8f845c9150ee9151ae811f7e915b0c915178915176253bd6915b2c9150ec253b349140989151ac5f1f236e84159bd41503f4159b3249611891bc033e031a1158194a19480da0cb402908a948a5489901e718e1a07321010869200508e5486501cf01db017702a180eb2009017b026118a5186518390a39039f089d04890629181d0a1d061958a148e10181 0x4000000000000000fa0000000000000003f8000000000000000fe6d6b12a615546687d9fadab08e08f173683ffffe00000f0001df35ba46abe17e2627f3fffec00003c000f3548b96a83c087f0f7ffffc0000000003be00002000010ef01f4201f223ffffc2277eff02ee00001ef3a9566444bf49bc3c0817985da9c3198b2cf2a19e8958f49ab353fb5d92ea7a4e4d313db746cb3c3a545090810bcce3ee2bb817298339adfc0011e228b2ec08a3e1fbe1bc00c015c5612541d8a93101d08e00443aaecccb12c0003fc43f81384380035dfe02000feeb8e99488a960e13a3b06f8391f0ff60de01bf46813800f00317e20181adb6ea9c87fc07f15e01ec117ca8c5887bfd8701780103eae9250c40dfc018ea3d8fd0f7fff8006bc403ff804500207c3409389047400002b000009deb83b81cfedffe0d40081f00007fa4bedf9c8a8200feeec6661dca864219d (by decide +kernel)
theorem h14_22 : Good 17 9 P 7 14 t14_22 := growS level15 (certifyS [(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xdb8721,0xbcda9786543120)] 1 b14_22_0)
abbrev t14_23 : Nat := 0x190c20c320c3003f003f2033183c183c07c007c026c026c01f001f00
abbrev c14_23 := certify 9 P 7 14 t14_23 hosts15
def b14_23_0 := c14_23 32 0x91572e91bdb2915ce0300b54915c74309f5a9bcf91f07a91f0e68c89581f0f60cf08cd60af01d1085d09c50955215521c5200d213520b3083d040d0441007724050c35017103c10311 0xffffff1000000003dc000000f00000000419ffff600000001e795800028000077f89ffffffff10020ee00409728004f0021de1d768d7ffb0ef67221efffffffffff88001ed5807aaab2bcccd4a0e5d78a686650ce4d7f15fc2ac289280000067ebffc003d0daffe0011e80040037e7a8b490fc894cf81c8e131206efd0086b2c929108a3d5f8066e4a6c8076e9669435000000bcb58b618a4aa50b71839861c8100005e1a575a161240df3a01cc0e50e06e05a8e6aca3 (by decide +kernel)
theorem h14_23 : Good 17 9 P 7 14 t14_23 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(169,0xdcb9a876543210),(16,0xdcba9876543201),(118,0xdcba9867543210),(0xd8a7965342c1b0,0x81076da93254cb)] 1 b14_23_0)
abbrev t14_24 : Nat := 0x14c005f00c3003f003f2033083c382007c01780368036801f001f00
abbrev c14_24 := certify 9 P 7 14 t14_24 hosts15
def b14_24_0 := c14_24 48 0x8f83d0915122868c5476b9b2915b30915110915176253b6a300bf091400c91511c159b68150388236e185f3fdb0fbc033e031a41480da0cb404508c5489501eb20052101048504491895185501af188d0a8d80bf403d089d184d0a4d80cf02c1016f085d181d0a1d061d58c10181 0xc1e0001e0003de0081405fa003c000659a834ef2fe91fffcd333ef4ccb87e83c04b3cffffffc000002d2d3bcd6e91aaf86e8821f4ffffb0000000003cd621e5b90f1ef003dbc07e7cbff8cbb4efffc07f8007ff80e76acc8897e98377bd06d764ba9e9137888f751108ffece0ef347d0ff8070768a1de1dda70b181b0542fcde0fc9226baa248f87ef86e080a05636a83380238755b99b62580078086f027bc21be020ed70d626114eb85bb83fb6af7bea22ed336d86f5932f8663d67cd9a23ffff000d7f7e5c0b08a48ea0a40081ffef8083300000063002d00c605c581880103febbe82d00607f3a4442f04ff00bf07dfb43700207c0001fe92fb7e522eeeee881dca864219d (by decide +kernel)
theorem h14_24 : Good 17 9 P 7 14 t14_24 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdb873120,0xbcda9786541032)] 1 b14_24_0)
abbrev t14_25 : Nat := 0x9b004700c3003f003f003f2824183807c02740274017803f003f00
abbrev c14_25 := certify 9 P 7 14 t14_25 hosts15
def b14_25_0 := c14_25 66 0x8169688659b450e23e51139a91077e156a9c919b92159bf891a72025810591046106a1458145110c912c852c259b03da035b03d9030ca14c0540bd5c9d031c112042341594745e038c210d210e114c11861520df60db60cf80250785400d4015207f607b606f42e3220120f3103d744285a121c031421160050c35053541250c8d058d00298c031f820d041dfc0361011c0d 0x4000000000000000fa226664fde6a9190f7742233609b444c4a04d7a97aaa2ec4b09a0c57f3c2a8f89528010b8ec4440ffcabbbc20662cf9a7ca4244447f0c7feaaa6d21655903b36e9f3e723b036f6b5ff660107ff62f4308ba06a0a4bbd5940ee0499f8c50788e04bb4b0e7ffbffc03f26974d2422b40987ffca86ed0261f6a28462392b71419c77e8506e5b6d8570015690aa16e81ac29e001b2000401a84a804fbc4402d149009c32f66cec479cbf084009256fd42dfc2012f1000f00f5b54f23020cb0590fe1171de285b13af9807656fd42dfc2012dfbffe198004211694ec3349d8a16f018205e1f43edf823adb2d85fe95a9435ffefff00ff80c78c3700207d6897806bf8a1c01c2380103eff9ce20e780f00007d00008f9cb6556c8a2222241bccccdd839530ec219e (by decide +kernel)
theorem h14_25 : Good 17 9 P 7 14 t14_25 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(67,0xdcba9876534210),(16,0xdcba9876543201)] 2 b14_25_0)
abbrev t14_26 : Nat := 0x94c00c32083003f003f2033183c303007c007c0268026801f001f00
abbrev c14_26 := certify 9 P 7 14 t14_26 hosts15
def b14_26_0 := c14_26 22 0x661af29bcf81472c9f0f18416c032d0322010851a001c0c700e720d3801108312009410104410077014104051831 0x1b190e0f77642ceee83ffe700018f78008902421dae9b374533e385c256736711ca0659a5c4768000003bc001b8cd2c770437830f0aac4b06f0ef0721744264423fe5af5b0f5980c0037f0198a5822c3ea430d6a3a7360ec00c1ffcdfa1680007738898a1cc542bec8e497530c659e (by decide +kernel)
theorem h14_26 : Good 17 9 P 7 14 t14_26 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 1 b14_26_0)
abbrev t14_27 : Nat := 0x1b0c20c320c3003f20332033183c183c07c007c024c024c01f001f00
abbrev c14_27 := certify 9 P 7 14 t14_27 hosts15
def b14_27_0 := c14_27 16 0x8c889491bdb291c31cff039f0f10c1101160cf61c120e301d1040d0441007701710311 0x37ffffffffff880020680000000000000020d83bb8e666a1ff9520d42554f832ccb56b20d52a9ec1de2da15fc0c3361c6208ef4abcbbc896000000350d35a45b11ffd2c5287a016002002396b16c314954a16877ce5b6449c461f607205a8e6aca3 (by decide +kernel)
theorem h14_27 : Good 17 9 P 7 14 t14_27 := growS level15 (certifyS [(203,0xdbca9876543210),(152,0xdcba8976543210),(118,0xdcba9867543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(50,0xdcba9876542310),(0xdac5b49180,0xa54d1076cb3298)] 1 b14_27_0)
abbrev t14_28 : Nat := 0x904003f20c3003f003f203b083c083c17c017c017c036c01f001f00
abbrev c14_28 := certify 9 P 7 14 t14_28 hosts15
def b14_28_0 := c14_28 23 0x3007f43007542e3fb4086577030c0580db3614dca86118e120f304e180eb00fb01e180f31871036f829f032103118011200d 0x300383c343c43cbc207fe3e1e5e1de1a20fa7ae9a5b7642c5b1f06bd65be70869e32fdef0962aacd69912459fc1482d3525988fad3b9b876bed3f8358018437482c2de5a0eda0547b7e4c1c8ed8e15c93b4bf4c496a5be61a959d4fd0f403f44037eafe866b228000000396a864219e (by decide +kernel)
theorem h14_28 : Good 17 9 P 7 14 t14_28 := growS level15 (certifyS [(202,0xdabc9876543210),(169,0xdcb9a876543210),(118,0xdcba9867543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(67,0xdcba9876534210),(0xc5a493827160,0xd5b43210ca9876)] 2 b14_28_0)
abbrev t14_29 : Nat := 0x345005f00c3003f203a203a083c382007c01780178034801f003c00
abbrev c14_29 := certify 9 P 7 14 t14_29 hosts15
def b14_29_0 := c14_29 58 0x8feae0901d62901e2281b94481ba6891b7e691b81cdf0f91da54fe83ff0351616f073e1740154211501145090d730d5b21011071103912190d6741651065102d01948c0221031f101da0d3a0cb403110b1402901e781018005a06b106901cf20f380110177046180eb2009017b016f200504a1029104890c0906190181 0x20f001ef00010e003ffffffffffffbc83cfeb1cab4c9855519a207f80000000000007705caa777cf555cbd42d948b6b283ccbf70fea6cc894c29378781067feac00152fbbcd107bd974f5beb20b9f7d1e25f8608201008f0912630230e3024882ae819800000039377d5181eb152ec311963410011c906732f024ff0004ee02000c4000002ffd1009e002bb7c04601f8000003100000063fa2013bec2bc313d4423401300137f3f66da228f7fff06fb847fc83d00107c7b7ff837f8a1c65822a40f2ec39f4a0128eeadc06e0060fe27719d07fc44c1c144500007caeb050ce00008fda527487a0040faba49431fffe00bc35496f78476d205c33011e09ffff807808bf4b1db0e40041ff81ea66d22ca864219d (by decide +kernel)
theorem h14_29 : Good 17 9 P 7 14 t14_29 := growS level15 (certifyS [(152,0xdcba8976543210),(67,0xdcba9876534210)] 1 b14_29_0)
abbrev t14_30 : Nat := 0x34c005f00c3003f20332033083c382007c01780348034801f001f00
abbrev c14_30 := certify 9 P 7 14 t14_30 hosts15
def b14_30_0 := c14_30 50 0x8fea44901d86901d9686f29086f14c901d90900c8085578491b7b291b718df0f91d9c4fe836f1340312ed4b40e43303d0341010d1f101d10550211a0d3a0cb404580112005217310710181210101bb14b10c81413504850c4104c100fb04450c05810101af80bf403d124d80cf02c1016f 0x2177f177780178ef205c003e001ffdfa447fa05f9c61c000659a83340bf6c7fff34ccf3b0001f4000000003ffff07ff8007ff81d60034001ffe00207758001887fff08801fd98876f243c7bc00fa33466486349e457885bfeac0015303751102decba7adf5717bfbfa79ada65a259105d10397be8bc0dc2bdb580ed7a084a0046c5b347542480000019b40197fe98063827ec3f4451e02de0dc003c04371ce21b2711c43bbfc020dafe454d114004d004d978180cfb169f86a23748560000f9fe2b30d4000000cc0389a18fdf000b76947018fe0ca0b4828fd73847fa08bc0c22f84a1f0d410b7706a000000c6030fe0cfdf7d05a00c0fe748885e086bda4ca3 (by decide +kernel)
theorem h14_30 : Good 17 9 P 7 14 t14_30 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(16,0xdcba9876543201)] 1 b14_30_0)
abbrev t14_31 : Nat := 0x10d003f00c3003f003f2032083c083c17c017c036c036c01f003e00
abbrev c14_31 := certify 9 P 7 14 t14_31 hosts15
def b14_31_0 := c14_31 11 0x74035c0318111d031805180d0c09243700ff84012301 0x107ff7ff009217e0139489615e000765e6bd0be24cf17820d4481cdf4212e24c15e8f2489999a0d44000003797530ed9e (by decide +kernel)
theorem h14_31 : Good 17 9 P 7 14 t14_31 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(118,0xdcba9867543210),(202,0xdabc9876543210),(169,0xdcb9a876543210),(0xd8534210,0x8cba9d76325401)] 2 b14_31_0)
abbrev t14_32 : Nat := 0x3c5005f00c7003f203a203a2838382007c0178017803c001f003c00
abbrev c14_32 := certify 9 P 7 14 t14_32 hosts15
def b14_32_0 := c14_32 38 0x901d5c91c1a091b7ecfce3fe8340155c171594741f030b5b5129410d21051065100da0dba0d7810101f380eb20090c770e1f20150221028101d70c810c21046104a1031f040900df80150f1710150181 0xa28ff00cf8000078214d8000028000000020d43407f84400000010a6e65b7921e659fa7d4f3199199195a857b22595183b0e76976a11f80172c444ccc8935c33c743d0af30b20ff011805a0200217f6e784efaff0d3445fe00128739d30d88ecf8382d211106d511c0081f0d6d44e311ff74027701180620fe880674984a17ac1be15f052fc0d7fffbc037de20020df802bfc7e3c3c45800023c9e120bc0001fe75cc2292280000001d88888201dca864219d (by decide +kernel)
theorem h14_32 : Good 17 9 P 7 14 t14_32 := growS level15 (certifyS [(152,0xdcba8976543210),(32,0xdcba9876543012),(67,0xdcba9876534210)] 1 b14_32_0)
abbrev t14_33 : Nat := 0x745005f00c3203a203a203a083c382007c11780178030801f003820
abbrev c14_33 := certify 9 P 7 14 t14_33 hosts15
def b14_33_0 := c14_33 25 0x8657f291b7ec7b037a131b135e0341011c814011192f04090221031fa0738005a06b81cf80110c77200504610c21017f02110185 0xe083a5dd8b65fd0cfe0dcb941d1fda05e9c3fff10299a756c43b0808089a11f0bb285a109d1067d325d28777f98c787127000b00cfa883a80279f3f671a23952304e3bab701bee906fc07fbf2d9a54451d31da8811e0000018bfbffc312d5ae033f7d4188091f9777e01c88888201dca864219d (by decide +kernel)
theorem h14_33 : Good 17 9 P 7 14 t14_33 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(96,0xdcba9870543216),(67,0xdcba9876534210)] 2 b14_33_0)
abbrev t14_34 : Nat := 0x74c005f00c3203320332033083c382007c01780308030801f001f00
abbrev c14_34 := certify 9 P 7 14 t14_34 hosts15
def b14_34_0 := c14_34 23 0x86f14c7b0339237c031f0340214101a0cb80112005044121730181040d023121010c8100fb810101af80cf02c1016f 0x491d9751089097c338716edac072180c01ce239ff60a19b0903031be47b48722283abc28963bc454502388777f8041b5fc6b5822fa1074802b3ec3f0c4040042f57bd80bfd421406a9650701b876e0d27849f0943e1a89037306e00c0fe748885e086bda4ca3 (by decide +kernel)
theorem h14_34 : Good 17 9 P 7 14 t14_34 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(50,0xdcba9876542310),(16,0xdcba9876543201)] 2 b14_34_0)
abbrev t14_35 : Nat := 0x1c300c700c7003f003f203c3838383807c007c007c01f003e003e00
abbrev c14_35 := certify 9 P 7 14 t14_35 hosts15
def b14_35_0 := c14_35 29 0x9156a0915c50915ce091572e8c897c7f0f915cda91f03218311b1f0965e0d3c0db60db606f80f3200d08712011216503610b350c35036f086d0461093de0e301e1 0x11df334f4250dcbba42bffff400021bfe27907e6694ef9979831fe0121d9b6a19b6a010a7ee0a97ab555c573fa84646e4caf0999a819d9987e5fb8a268f25430ec02a463f6bbb9948148025b6768fe908ef6c305b045e15e1280083e1c01fc2023e01300b43dd9e18f08a085f3d2058667a4b6b0e43a6d517c4720ff239211e0b93b837fd5ffe8022a00000198000005e68ed9067cd6689424511106661eca864219d (by decide +kernel)
theorem h14_35 : Good 17 9 P 7 14 t14_35 := growS level15 (certifyS [(203,0xdbca9876543210),(169,0xdcb9a876543210),(16,0xdcba9876543201),(118,0xdcba9867543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(0xa796d2c1b0,0x210768a9543dcb)] 2 b14_35_0)
abbrev t14_36 : Nat := 0x145003f00c3003f003f203a083c283817c017c017c036801f003e00
abbrev c14_36 := certify 9 P 7 14 t14_36 hosts15
def b14_36_0 := c14_36 30 0x8659248659b4236fc891b1bc91a718253dbc253d1a253b342aa5ac28150e612a1104e180eb056d7c807ba06b0569d8046908692261286518652a290361063900ff18e1a019200d 0x20000000000000007d0000000000000001fe1b92085451996eda0f3c0400083fffbc8fae5200029dddde9de85668f915b76772693eff3dfe05c2422220811cb2b4bc8b3c151503eb5c41e1378f941bfdd680670f4089e18a447106440e484bda3f61683388291f96a30723da1101b96019b000eb0110138477f83500007c53f4400847f3c54c43b08e71351093cf8c91ce4533399a1aaa444159844444396a864219e (by decide +kernel)
theorem h14_36 : Good 17 9 P 7 14 t14_36 := growS level15 (certifyS [(202,0xdabc9876543210),(169,0xdcb9a876543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(0xdb8721,0xbcda9786543120),(0xc5a493827160,0xd5b43210ca9876)] 2 b14_36_0)
abbrev t14_37 : Nat := 0x85d005f2082003f003f003f083d302007c03780378037801f003780
abbrev c14_37 := certify 9 P 7 14 t14_37 hosts15
def b14_37_0 := c14_37 8 0x6e032163041502158015003fde030181 0x15457efdac4b17fff2e809252787e877a80025fee009fcb5b133247110eeee1eca864219d (by decide +kernel)
theorem h14_37 : Good 17 9 P 7 14 t14_37 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(67,0xdcba9876534210),(50,0xdcba9876542310),(32,0xdcba9876543012),(0xc7b651,0xd76a98cb143250)] 2 b14_37_0)
abbrev t14_38 : Nat := 0xc1003f0043003f003f003f203e283c17c017c017c017c01f803f00
abbrev c14_38 := certify 9 P 7 14 t14_38 hosts15
def b14_38_0 := c14_38 5 0xc312073007b00772009 0x4acb94407a503142dffe012c5a6e6be649b6a86439e (by decide +kernel)
theorem h14_38 : Good 17 9 P 7 14 t14_38 := growS level15 (certifyS [(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(0xdbc5a493827160,0xb5d43210ca9876)] 2 b14_38_0)
abbrev t14_39 : Nat := 0x91c005f20c3003f003f2023083c182007c03680368036801f001f00
abbrev c14_39 := certify 9 P 7 14 t14_39 hosts15
def b14_39_0 := c14_39 31 0x90eafa9151acda0f9d03dc030a15083501eb25e3256b24eb20ef1831413108b1023105732101087120f3048120090405826f8011818f410d088d0281180d0181 0xb7c0bfbc7ff778ccfe0decba6e7981f8cfc3b9630c4a849be40231e163aa7c4bef0bd100ff30bfa4d8473eb525873d04e0a400ff4861286160ac608fde3fa61bc000003127dd0063e7ff82d800042000087d77e85b0030873fc26188967785e1d21b8cf1243459206be98b983500107e04809ef72bc4d22eaa88001dca864219d (by decide +kernel)
theorem h14_39 : Good 17 9 P 7 14 t14_39 := growS level15 (certifyS [(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 2 b14_39_0)
abbrev t14_40 : Nat := 0x10b00c700c7003f003f20341838183807c007c026c01f003e003e00
abbrev c14_40 := certify 9 P 7 14 t14_40 hosts15
def b14_40_0 := c14_40 45 0x9156c29156ce915c74915ce0915c8090f66891572e8b88c8915c6e912f86912f8090fc440b5199031d031805293129456921a5111811097109c5096560db60af09d1212503bb08750c350b4d092d032103cf08cd086d008ecc0441043f083d095d00ff63010c1d 0x4000000000000000fb0000000000000003f8000000000000000feaaa7d555a9875e1e555582aaa5678a21ec618cbf2a2d0fbbad0b05df7130166708aa06f98240ebb3be669ed698fa9679886863cebcbc0ab4c33bcbd217c7ddf88000001e07f9152e8dcf1cbeb97b7b8ffa000925800000778001d2d641ca311f3d38274a9861872025205dc238294c19c88e7c30950e238b71430841001009ded8e10e08bc03f8403d0f7fef0211c8eb1430c47e1a21c0022f4fff100f6002bf5b46c4c45678a161a9877e81983ca3c19a0000019fe10097c86f85b79084700268027d1d030c79f912c148b3333341bcccd9983930ec4219e (by decide +kernel)
theorem h14_40 : Good 17 9 P 7 14 t14_40 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(118,0xdcba9867543210),(169,0xdcb9a876543210),(0xd8c7b6325140,0x876a9dcb102354)] 1 b14_40_0)
abbrev t14_41 : Nat := 0x925005f20c2003f003f205a083d192026c01780178036801f003680
abbrev c14_41 := certify 9 P 7 14 t14_41 hosts15
def b14_41_0 := c14_41 24 0x9151ac91518891da3291da56fe83bf030a0d20eb20db816b0261182502a508ad1815089521010181042101370835003f02350409 0x18000000000000001fc7f850ff18f777afa0c8a9799b0e944a5b40a1bd1ba8a1e8785c81d412cc6364e87f270246fa1248897be45584423ffffff00f4354004204700607ed719ef07aa04c101bebf93f039f5fde9f82280080086e4248b867fc00017fcd8f486ebe0cc2d4001b3eac02bc001b8e31200dc03670c8aa4 (by decide +kernel)
theorem h14_41 : Good 17 9 P 7 14 t14_41 := growS level15 (certifyS [(67,0xdcba9876534210),(32,0xdcba9876543012),(169,0xdcb9a876543210),(0xd8c7b6425130,0x876a9dcb120453)] 1 b14_41_0)
abbrev t14_42 : Nat := 0x14c003f00c3003f003f2033083c283017c017c0368036801f001f00
abbrev c14_42 := certify 9 P 7 14 t14_42 hosts15
def b14_42_0 := c14_42 50 0x2e3fe886594891b01091b1f4865774253b6a236e18236ffe253d502a943013381cf4038ae9887c032b1d8458052ac26439110ac4883e031a4119452a110ec10e45080d056d38a0c708c522c12845044d04c505451855065581bf81ef8141615a0c181d0a1d061d5f0300ffa60158c12301200d01c1 0x32ffd021de0311cd3fcd0220eb21fcee3341a0813ff6a0c0876cfff38d8ab4973f75a90733b2b59f351001dd06d8a3b69e9137888f6d23cce0611ddab1e7ffff79000000001effbc9bc432617c887f68a2aa0705097883ecaf5d2e8f2ecebb3811a58050dc166b425624f0f000b6160cfe6a84e0017fe1bef7d08039e001b4023863810351b6cbafe11d206dfc1c9907a0b7dab628370d49cea404bfff9e61a80203e024d6565f9447c599067c22f12b103103b80e83b1fa3e5dd11dbc5fe61cf3409f111179a3882ff1cd8443b7a610d0dc1c65b81c80103e78ef4c35e6d77e1b22eccccc198888890d660888886f06ecccccc1ba0000001dca864219d (by decide +kernel)
theorem h14_42 : Good 17 9 P 7 14 t14_42 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(202,0xdabc9876543210),(169,0xdcb9a876543210),(84,0xdcba9876453210),(0xdb873120,0xbcda9786541032)] 2 b14_42_0)
abbrev t14_43 : Nat := 0x14b00c700c7003f003f20341838383007c007c026801f003e003e00
abbrev c14_43 := certify 9 P 7 14 t14_43 hosts15
def b14_43_0 := c14_43 71 0x8bef3a8bf45a915c74915c50915c80915c408bf2aa8bf44a91568e9156ce915aa091517c8b88c88c28028c2258912f86fad37bea767b50e66149e0a5217cc318212855fb0340b1f89e0368252b11182518150965095560cf60d7872c9480f308f1800560bb606f8871a0312151601168c505eb2835210508e503db03bb08d50875284d062f082d0241600d022103cf08cd061f081d0441201d041100ff18c1180d01c1 0x60000000000000007fc3c0003c0003c3c1027fffd8000f000f1e5800027fff0ff791ecffffb0001e00003c875425ffdf041a19f7898f87666801793cb7fe09b62e8c7c224181e0003bfffc61de8168844903e94737c102ffffd00000000f1e61abee3502cce02540ca2990486999e669f5f0a000efffd3003ca19c762107ff1de1f4bcbbeb2d891257790ab40000c03ef1e113ffffffd0030000003debde1a67aa222220fee76dd3eb4606164e063f82f7f88ac0000003d7115884b11d21e017708ad62752877b7db0a460c40dc0470c3ed465892c96ee50e23f000f00d77127906bfc00257b63825822f0056f03785bfa20fa009ffb804fbbc04003dfe01fc20229c028019cf481619fbfffa00f5ffee018ffff9ff87fd15a9dac45cc59bda1ecd32130d40000018f0b00f00117f8004bd3c04003dfc2012fdfef29011433c9c18a00011f22077efbec2f636eb8620f28f0668000006611dde17a00011f9083e40153474c833e7c44ae7228888bc0d66666881c88888001dca864219d (by decide +kernel)
theorem h14_43 : Good 17 9 P 7 14 t14_43 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 1 b14_43_0)
abbrev t14_44 : Nat := 0x145004700c3003f003f203a083c383807c007c007c036801f003e00
abbrev c14_44 := certify 9 P 7 14 t14_44 hosts15
def b14_44_0 := c14_44 40 0x91572a915cdc915c509156a05b47a691569e04cd5604cdf8915cda0300a69157281f1f0abe9e0a2978632a214961e12118313921bc030ac4883e03c0cf186180eb200920050261807ba06b21614009086948658321e0e300ffa60108e1 0x20000000000000007d3fffec0007bc000f21600009fffc2200085005ff9ff021c0007b4f3f2e09a8e031fc42eb330affc810bbe9f49c9eb00150a6633cc6c1fffdfff33a71ec436a81d1146c390261e7c01c002198e735f80f52f90db56a07a77a42dd9cda3ad4085430ebafb2b41abdfc61ec1c21ac4ab50d4cc023e220ad66942c412f58f63f11d056ece688a9eecc10e47c217c37e001b54f6013404b080b2f5311e03e1de0effc2fc2ffe0012fffc40314f909b8723da1101bff807481b0270870006a3ffaa00623c07def44a491106661a8888890d51101fb972a879e (by decide +kernel)
theorem h14_44 : Good 17 9 P 7 14 t14_44 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xdb8721,0xbcda9786543120)] 2 b14_44_0)
abbrev t14_45 : Nat := 0x15800c700c7003f003f20271838382007c0268026801f001f001f00
abbrev c14_45 := certify 9 P 7 14 t14_45 hosts15
def b14_45_0 := c14_45 32 0x912f929150ec91b6983f6378e323019e030c2560db05f3210508e5048501db839b835b827b037b180d200d088d082d040d031f8101081d809f02818021022118610181 0x1501ef000effdd04142aa32add7bed333bc215192a078ad259d21e0f20d689684737ba5da611f6f8c05c08a4ab31961896fe3f4ff4450d83a80b11f9760f86a01000a400002710039ee68923dbcaf07681bc25fc4012c00211850868e688e0f669a077cc4de17cfb784e0be4217fc7ff85e0000f800011faefa0b40181fcff020bd67fc27eaf5ca0522ccccc661dca864219d (by decide +kernel)
theorem h14_45 : Good 17 9 P 7 14 t14_45 := growS level15 (certifyS [(33,0xdcba9876543120),(16,0xdcba9876543201),(67,0xdcba9876534210),(203,0xdbca9876543210),(169,0xdcb9a876543210)] 2 b14_45_0)
abbrev t14_46 : Nat := 0x1023205c00c3003f003f003f083c182027c01780178017802f002f00
abbrev c14_46 := certify 9 P 7 14 t14_46 hosts15
def b14_46_0 := c14_46 22 0x431da03ba03bc035e03040d0c15061501eba06f816f20ef40310231210120f380812009017b800902910181 0x5d1e3017424c1da0361d86707d3108ed884286627677c8c23957d631604900107fadc2591847410af3072817e020f8710000008e7f07f867fffec2dfde001680003fa19160c68ff84a0000f87aba3b8c49fe26342522ca864219d (by decide +kernel)
theorem h14_46 : Good 17 9 P 7 14 t14_46 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(16,0xdcba9876543201),(67,0xdcba9876534210),(50,0xdcba9876542310)] 2 b14_46_0)
abbrev t14_47 : Nat := 0x15900c700c7003f003f20261838382007c0268026801f001f003e00
abbrev c14_47 := certify 9 P 7 14 t14_47 hosts15
def b14_47_0 := c14_47 38 0x9151789150e88c21148c26c490ea6afa9b3f63f86378e3fb039e0329611829074708250717080d60db60d78021186101f304e7018104816101057b2109022121056005201501db028108790409031f00df 0x2ffffffffffc13003febae2224ff132bef4181d7ff4bff9a66079f531dc2a0f000003eaaaaade6bed333bc215192a078ad259d21e0f20bfe800476a1682b0ffdebef092d80340076241afe7023dcd668e2849dfd82021e80278006fb6cb8435004f000dded0e90e08bfc0025e1e02001efc2aff90114abb1121cd026270d4002b12cd417ed1cc158fe79ea1dc00b40312c3ffd3011fe7ff05bfbbf42d5870b063b757438445d334621a9a7af7a1d8708000008ff1ffe17e7f0905e048dce6aa3 (by decide +kernel)
theorem h14_47 : Good 17 9 P 7 14 t14_47 := growS level15 (certifyS [(203,0xdbca9876543210),(169,0xdcb9a876543210),(67,0xdcba9876534210),(33,0xdcba9876543120)] 1 b14_47_0)
abbrev t14_48 : Nat := 0x10b004701c3003f003f2834083c183807c007c026c017803e003e00
abbrev c14_48 := certify 9 P 7 14 t14_48 hosts15
def b14_48_0 := c14_48 84 0x8bef3a1024429156c291572e9156ce253d3e915c74915c80868c54915ce0915aa0914bca84bfa4915cda04cba68bf4ea8bf2aa914b6a868cf6644ff2661d448bf4906b51f891238c04cd8c0a246c0abe3291bd4a1f3f03003a91ac3491bd38dac309c10a512a210ac165211851285538452a45dc036bc4185d0319213c210b4515948449219b0f0965c0e3a0cf08d1400508cd22c103c160af20bfa0bb085d0875214120f34011097105711835253121250d3505c1093d0a3d0651063100ff63013a4118c1200d180d 0x43fc00001e221a007fe01fffff0eef3003e8000000000000000ffa20a33b9c4225e1e51effae00ef2f003ca739d7d517111888810000000000000003e9ffff60001e000079600009fffe200007b3fffec00000003cf39ca844fceff74153ff1e63cde92234260fe6886c8800110908a07ffff8000000001cc5d638bc2db35cf1a0c0000000000000007fafea25120eeef503ea000eb433bbbc003dde2a4288ef10279a81f29cfd062cd10333eac514142a88c3afcfe4ebafaf55dcf1413f93601f164b997400817ffc1e768c59800f27f43ccda0bcacb3a0409a1a55be1ad664faac69905f8835673bfa5f0031909afef1f5ae23ee3cdf3b133409fffffffff60000794f8d3348b135880103120e5309dfacb4fbfc952b134412c794343bb4f6d76c2295f407004176f5a9e8824c2becbc23ee7004fe25a001b80103e8d185dc4456b5ac2b18e3030dd07f885b8867c10e4885b4bb847ffb7087022fb001e00f7c57fe9008ad9eb36b223bdc0a18b117906d086ba04c417bfdf8297ff10062000000c502ec8087d87bfd693ac3d299ea16ff50fd2011780177ff100625b53b0c4008b2c68506fff0016c045b074d6872003087bf8a4c83ffd3ffd4022fcde024211623fd5c1ca2c41e0d7cc01f307b0833e7c648e72288889a0d40480113bbba2072eef00035530ec219e (by decide +kernel)
theorem h14_48 : Good 17 9 P 7 14 t14_48 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdc8632,0xcdba9678542310)] 1 b14_48_0)
abbrev t14_49 : Nat := 0x3c300c700c7003f203c203c3838383807c007c007c01f003c003c00
abbrev c14_49 := certify 9 P 7 14 t14_49 hosts15
def b14_49_0 := c14_49 43 0x5bae2aff0391dfbe91f03291f0d491c3568c216f0b3e0f652135211f1b6301032e8e03952421651165113580dfe0d3c0db60dba0cf606f80f38005200d107120116005832103db0e9f0361036f04610531e0e300ff10e1100d0c1101e1 0xd5506189215e1819a15c97aeccd43bb483ce0da110ccaf112e0ffe4bdde5621e53c1e62cd3bcdc9a412a9ec654ba44b35980d5ee5d23323224f2982c312539545511c0041ff651191222adc1bc21dde1dc601dc103ef0d57cd2612447010010bf58784af6d5f060454b48a16f0af0940041fdc20128700080008f804c02dffc009ffbc3c2fc228216ef4816198b0b6ea1d87ff280288e1fdffc00238140eeef08ff800a00778f1ef20e6000000ccd1dc20cf9acd12048a220ccc3511199a1acccbccc391114000de6660001cca864219d (by decide +kernel)
theorem h14_49 : Good 17 9 P 7 14 t14_49 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(203,0xdbca9876543210),(16,0xdcba9876543201),(152,0xdcba8976543210),(118,0xdcba9867543210)] 2 b14_49_0)
abbrev t14_50 : Nat := 0x10d004700c3003f003f2032083c183807c007c026c036801f003e00
abbrev c14_50 := certify 9 P 7 14 t14_50 hosts15
def b14_50_0 := c14_50 115 0x8124a49156c29156be868c8a86267204cba691573a915c6e9156ce661ca2915c70915c50915c74915c4c915cdc915aa0915c80868c54915cec868aa4914b5a914b6a914b5e914bd69151ae915a6a8bf2aa91572a661abc9140989151ac91569a8bf4909156a02a9f9491569e75ee908bf4f87654a89156bc35759e911e6c91409635dc2283df07bf09c1862188610ac10a6149414a5129512855284928392825b8031841990356466c5c0318211e031d03181118058c210a312a414a452a210e190c0d0b490b450b2520df60d7872c8880eb8011800508d5a0cb400908c948c560bb60afa0290879086d0441056da020f308f1486548d1097148710c39243740150835212183216005240921450a5d00ff6301200d 0x303c0003c0003c001067fffd800877879c408a01f524443787753eabec153777911039152989e1db2a2a7dc0bfe3ff3ff8800f219b5f08a0054ee1e49c0055fa43bc1e7758ffc2817690f89dec00013fffc40000fa7fffd8000780001e5800027fff880001ecffffb0000f00003cb00004ffff100003d9ffff6000000000797e000be0001e0007b3fffec000780000f3600009fffc220007d3fffec000000000f284001043c0007bcf781a7e7d49817671e47e58182b67e8199ef534fcaa943eeeb3ccce582223de081a1f4ffffb0000000003c88a7af0d670890cfa1456810f0be3277ec40cfa84782e19a7912810003f1f9ffffc047b00dfd0300001fe3aca0db8500bbce374fef4501ea923febf3bdb736779f3b8938eefc10300c5b0fef3bd43a426c5641e08797fffffffffff8801fc6a6a03550443c167f9595fcaafbbc3ea7b0099f9fb67e5d9c7b1405e19c004a10e3ed0d434fbbffe2f0ee2f156969b6690a4a850a18d88ea3ffdea90210d439918cc1ff2f7d47f4803d9477277c434aae4b40ff51b10f608ae77baf877543825f6014c1ae46a83da218dbef2df115133cfac10f9a01a61ceff41010f7fffc00372672272422a00074a64b0ac778a9037c6369087215e013e956c29ffe012c00074000c858784ec08f0a783487689c85d03d2ad03c0df0a61881c9e15c0b4000c8347a48390005e82704a196c5a3509696bd42ddc0de16fe883f0015fc20128001e019eef07706e0020fc09000f000dde8808707bf84025fe5de3de2280400431fc20128007805ea6a8d8673cc02500180523b2dab876dde9e643d00ba685711cb2f5218a9a25a039ff5e001a8000218000420040ffe00f000f707e07f07bc8316c9045aad41d81e808d2f5a88fcfcc920a4599999a0dd999998376a864219e (by decide +kernel)
theorem h14_50 : Good 17 9 P 7 14 t14_50 := growS level15 (certifyS [(84,0xdcba9876453210),(169,0xdcb9a876543210)] 1 b14_50_0)
abbrev t14_51 : Nat := 0x10f014701c3003f003f3830083c183807c007c026c036803e003e00
abbrev c14_51 := certify 9 P 7 14 t14_51 hosts15
def b14_51_0 := c14_51 93 0x8bc1aa8beece915c8090f65c915c748c888281b8b890f668811ef28bef3a8bef6e8bc1e089f48e9128fe9129108bbc2e81b91481b924915c6e91293e90eb2e91b1e691f068917f1091c26c91f03291bd2690da1890eb28dac38c0b5c78e32a217f037bfbfa8c78342e112a154931a61119213d113c31182518150c650c551945492560db60bb60af2161097105614531252109654625452504fb095509354255415541352405214521250a55087501c10a4d094d03410a2d092d032104ef05cf08cd086d065102c10261006ca0043f083d023100ff180d0a1d04c1 0xff0fffe01fff1003daaaa290ce50aad7881108feeef8f43ad07b8b36088880bdee1dc15d73777654873350ad10dd7631a16b34f64cae7390deeef333f8483d99bfd9c636e817af812cd4420aab483518b6a24a5d986f1ffff7fd02ffffe113c827400cb5733fcccfeb87180127777a00205262db09cf32fcd3cf2fc0f3d07770cceffdc29f9f7779a29e606f000f8f121cf07fd97d85f18a33c867bde137b84c88006b6f31d573885b2f27b5615c55152f8961d02e69a6387e51599cf7ffe200101e428007d515106b2e12d2d3283def618ce7359de0f3bffffc03e98000e64964dea2a9196453f803413ebffffc40eea271bdb0da4d7eaf6d000000e43452d12c479d48c50dc3cc1243224a7fd0006ecd21528763903fe082397369501da299a880f7aea4e6488a683fd801ff786790d7e20000020e9bba3b87fc003c00e6f189186bfc0025f950cc1d11ccfe4a00edfc8012f08bc0000003dfc201283a40281c49d022fe0deb0a100cea213601c8000005f865d8601faf44b3c3901f86e161108b19b03f83d6b3bb20dd4b84c03700007ff803ac08c02d3b7802bfe00ef6a7705ff8c025f6b65c4422dae0f686e038000211fe0af0df876061880019f00a8063d2de0a5000000cff0804a0200017ef1f00b7f0804bb26e20c78006d004c004027e7c648e722eeef000391114000dcccc000370a864219e (by decide +kernel)
theorem h14_51 : Good 17 9 P 7 14 t14_51 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xb8d7c6325140,0x768a9bdc102354)] 1 b14_51_0)
abbrev t14_52 : Nat := 0x1087205800c3003f003f003f2838182407c01780178027402f002f00
abbrev c14_52 := certify 9 P 7 14 t14_52 hosts15
def b14_52_0 := c14_52 40 0x8c4a5a613c3c613dec8c7d8a668206919bbc91cef09f6fbd6386310c91af03ee03ed033b60ca0e810e210d110c618691a0cf609b04952281801521010c3520050261068d0c2d40ef42cf426f0381001e28031f041d0331e201 0x24124335e0c3d3c42040000000000000007fec2000101be4007303c340038cbfc7790207508000260878920778007ffc3ffffc410a994d888128677783f915f87cad97495c6fe9e0948d423b11dc54c88e9a903f25125a006c3bc027bfe40033ef8100bffe9802f10ef00bed90b501c8478789888f39e88487124459e39e20800f8206e03e3a155f7117b199350ec633e7b8624815341439f4d1022222f821fd86f41dbde1bd64d050d783fc0aff0804bf3c6a066cdfe13b41180002370480863d1a74afa45b97530f9e (by decide +kernel)
theorem h14_52 : Good 17 9 P 7 14 t14_52 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210),(0xcbd7524130,0x7bca98d6210543)] 2 b14_52_0)
abbrev t14_53 : Nat := 0x10a3205c00c3003f003f003f281c182027401780178017802f002f00
abbrev c14_53 := certify 9 P 7 14 t14_53 hosts15
def b14_53_0 := c14_53 24 0x3068b67e8f5f0faf03ee030c0d0c1501eb816f0c31403104b181732101047120f3808120098009426f0211038f41010181 0x1de11ffff00000000429af794f7f183b645813af80f8944b6801b076e56c3bb2fb4614093d6e14c8e23a0857ac390c2c443e11fcf6b0c37d72af8624eb990c40081f813fbbf42d00007f4322c18e1ff0943c64317e24f8ec48198cfd815800021fe1d244d22ca864219d (by decide +kernel)
theorem h14_53 : Good 17 9 P 7 14 t14_53 := growS level15 (certifyS [(67,0xdcba9876534210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_53_0)
abbrev t14_54 : Nat := 0x30b00c700c7003f203420341838183807c007c024c01f003c003c00
abbrev c14_54 := certify 9 P 7 14 t14_54 hosts15
def b14_54_0 := c14_54 20 0xf3d3ff037cc38c016f23100d10258f1b60db80f30ceb200580050121014103cf04110441043f0f0f 0xebb72e9ec929a7c670fd53cddce2380000006f2e8ce6ce1247aadab0ef52c542f0e086ef70922a20dced1277fa005a32ee2e9312798000007bff807c0845fcc3bddc22fff200b7e21f20cd0fed00cfffa005b0027cfabfb5645d30ec219e (by decide +kernel)
theorem h14_54 : Good 17 9 P 7 14 t14_54 := growS level15 (certifyS [(203,0xdbca9876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(118,0xdcba9867543210)] 1 b14_54_0)
abbrev t14_55 : Nat := 0x1107205801c3003f003f2838083c182407c01780178026c02e002e00
abbrev c14_55 := certify 9 P 7 14 t14_55 hosts15
def b14_55_0 := c14_55 44 0x7174208bc1aa90f0e091c344918a98bb633c11fd03080d4e0346078401070b18050c259b0fa0cf402160d3609b08952481c285800da07ba06f81e3210120f3447b2005046104a10381068140ef026102a10581004054051f410102110531 0x20000000000000007dfba7281bf03dcc6883266ce77b98949a6502d30264264377e6668516f65d3d6470d164e1ca880580624f1fe200d08e4f657c0c23fa60fee0114384385acbc83c877b7cb85753005c8086b3780483d2615498e228aaa12e1449e2b69f61e8051d0287f0d02cf0e4007c0c3701fb7ffc043f8966186422e7dcbd41dfe10097feffe0cc0081fada1d8622447589812793be7a87be5a2084445159ef0bd7ff11a1cf78bf85e7739f40e78830b0cf802b9df542d66ff09f8088000210004236fc80862046b188ca3 (by decide +kernel)
theorem h14_55 : Good 17 9 P 7 14 t14_55 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 1 b14_55_0)
abbrev t14_56 : Nat := 0x14d004f00c3003f003f2032083c383007c007c0368036801f003e00
abbrev c14_56 := certify 9 P 7 14 t14_56 hosts15
def b14_56_0 := c14_56 145 0x817a1291182e86594891294460afba915c74915c7060b4da862672868c54915c80914098868aa49151ac8f845c9151ae86f29091b1f2915aa09151787688568b8e9c8bf2aa7652c28459209156be9156c49156c255e550608da4912f929156d455e2fe2aa540567a3c90fc50919614911e6c564bd42b2df046425a567a065be22c2b3a987d33dac386418c112a0960edd8c8514c450ac18c41285940b1f8bc038c6cd09e031c4198111c099805610af4ba033e031a11380948314815840d3805495119518d05494519450b45890d180d094d60df8015a0053b7d2ca0cb400908c922c1c00588c548c54451815184518859044904c18871097118710c71c031054188392839183901fb05f305bb813124370835210108f1087901ef05e705af1859a0390c398311240918550c556015285508d5085d221502512445013f02310035200a1d81450a4d0c1d061918c1c501200d01c1 0x4000000000000000408000000000000000fe0000000000000007d208b7f43a088734102fba405e2fbbc6607d3fffec0003c3c00f31cc016fe0873c3cf770e7df71897fe79e7001005fa00023fa7f3fffec0003c0000f3b3520e8895a44447d372d0ffeffd109cf3ffffc000001e003ba0dad9bba0445465418912468e7786f0c79d613376f6d4b777903b09ddd2da225da4a0752ee5cafcac0073409ffff60000000003d91224511cef1995cff303501fa81110c03fb7c7ffbc0ccb77f8ff287e7fe1ff78d675fb5948de8ce86187bb374cd4deaa23967b588b6b283d03bf0f2a77494d7c2fc410f60ea5ff73687ff967ddffff4c00000000f21e63c4c70dd66bc3fdc360c8ca694cba9f75554677ad3e6e34fb66de7640ec86513bc86fd7a906f4669681b73a487137a22e4f343350ba9dc8888e685dc57a2b11d9bc7d3b83a91d4ee26447b5e75a2089e2220e10293c00c1665bdfa7541a04437fef8c84103ca9bc215421b253b90ed6a918220ea04ff5e1a9fadcf72782f6f2bf93f845a2590d873d312bd43d100000bff1700f808a066b3ed104ae04000ec7fcd7c374f58738611d94cd4c1cacb654661172ff614f037f441f02707cf00d0ac00f027000009c5f7e7c37e06fe107600600ac3ed0270b4f1ba111e008877cc73388fb57f27f087c470ecd223800021c6967670ff28f1321c80002100207df6a74a1cc00192996c2b668ef02e2280000006e1de01e0e4b52d9787a581500107e04809fffdf61ac0900007c6cc7fff847af10d60de81a1ddfff0e7cb18d2288bc4ac40c68575ee1ca1fde0198031403100107f640685a620fa86650babd0e6837e01880003e69315435d6be09dfa0014b2c420b42ed7818a0001180103e000000c5f82014ed5969907fad7c13bf40029dd01be3a2287e77706e53e6386631e62e0e4239a418c51b14b0f40041f39c7c01ac0be883180137e08053fa1bc17bc88217e777062b5d740c7004f28782790f9ef0dfd932e9288bf544161b8b0eecc3900033d1aab8be4510de09ceccccc1ca0000001dca864219d (by decide +kernel)
theorem h14_56 : Good 17 9 P 7 14 t14_56 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(169,0xdcb9a876543210)] 1 b14_56_0)
abbrev t14_57 : Nat := 0xb0c003f20c3003f20332033083c083c17c017c034c034c01f001f00
abbrev c14_57 := certify 9 P 7 14 t14_57 hosts15
def b14_57_0 := c14_57 44 0x90233849df98751f4891bd5891bde82ed3fc91bd4691bb748c55f27cf32ed2188abb428c55628ab96e5a177a8abb525a19608c5a8430902a8c5b262ed3f650c58c839815c15b0fa0fb36152e11d125c12551b04524c511c5115505c507450707a881bf615a0c03c1031100ff134d200d 0x10e3d16ecca053de1fef68700989a00663ca83e665bc48aa0079ffffffffffc22007b00000f78000f7801fc7023f1c9b3e3feb40bca9b1561970d72d2147962e821800005da0d1dae2219e4442547fd656a2248bb67b43e9ad24cce82277223d80383c433c43bcc1f7fc7c3bcc3bc4341ed00a4873844437877aff5b78c7bbbc887b402921ce0099de1dc8f8f99a883d98a27ff838102bced43c03ed963fa9216880089f411e8b3689baf0447fc2ea4c13f4d9f63bec657417e218f846074c497cfea00209220d73e8f125190e8f87a0035f81bdfdffc198f7fff0008f086f58c1fbd6fa541ddc12b05e44977c0e53197d037641605356779378450ecbad0309258000003d2df1c01ac0e50e06fd201051645599c001a94cc800396a864219e (by decide +kernel)
theorem h14_57 : Good 17 9 P 7 14 t14_57 := growS level15 (certifyS [(152,0xdcba8976543210),(118,0xdcba9867543210),(50,0xdcba9876542310),(16,0xdcba9876543201),(202,0xdabc9876543210),(84,0xdcba9876453210),(0xdb97863120,0xbcda7698541032),(0xc5a493827160,0xd5b43210ca9876)] 1 b14_57_0)
abbrev t14_58 : Nat := 0x35800c700c7003f202720271838382007c0248024801f001f001f00
abbrev c14_58 := certify 9 P 7 14 t14_58 hosts15
def b14_58_0 := c14_58 22 0x91b698fe83ecc3102121013d030d3b60db04850c05600501db839b200d040d031f809f0281024180216c630181 0x39539c486de1ffde485676dd3f7cf47bbfdfe67ddac1a24df1fe2039fffa016d4762deec49e1ff9ffa22873cca9508e620d2bb223fcefd0b77786c7b88a3dbcaf0761c633b2223c183fc31f8fff0bfff7d05a00c0fe59110b752f885bcdacfc06450eecc661eca864219d (by decide +kernel)
theorem h14_58 : Good 17 9 P 7 14 t14_58 := growS level15 (certifyS [(33,0xdcba9876543120),(16,0xdcba9876543201),(67,0xdcba9876534210),(203,0xdbca9876543210),(152,0xdcba8976543210)] 2 b14_58_0)
abbrev t14_59 : Nat := 0x94100c72086003f003f203e1838303807c007c007c01f001f003600
abbrev c14_59 := certify 9 P 7 14 t14_59 hosts15
def b14_59_0 := c14_59 37 0x300d9086f2e60f9d42fcc37f079f1b3f0f1829fb03611658e0d3c0db60dbe0c780d71861c0e3a00108e108690865846101614011200920e704e14005052903db0221821f081d8419810103d78005 0x7bbf487573afccc4fa0263b8529fffffe7d042dce5ea7b8bfdee1c05fec0410d2810ffc3fe510e301e9af5ff9808e933cd4ee125a000000ed55050c9012f85784a0020fee6f09619cd541c827f252488f01e04e87600108404fffd3831de3e128000005fe29381781c408199fe3415cf76b85f0030842c91670ecbc82a5ac47e1a01e0022d1d220b6e1da14a0001180003e0020feef01f00f7d241051647aa864219e (by decide +kernel)
theorem h14_59 : Good 17 9 P 7 14 t14_59 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(33,0xdcba9876543120),(169,0xdcb9a876543210)] 2 b14_59_0)
abbrev t14_60 : Nat := 0x94300c72084003f003f203c1838303807c007c007c01f0036003600
abbrev c14_60 := certify 9 P 7 14 t14_60 hosts15
def b14_60_0 := c14_60 23 0x86f37cfb03080d2d034101250b0f03070720db60e3a00180f38009400903db0621036f0121211f0411220104612011 0x876f9aa0e28ce28e70e261b62162390007ee008e000676e970af711ed21c870870b649f98230248681857288e0000f8fe6ff0d50f1b0ac877b85a242e59b51243606fb7847fcfcc83368f0906271ee0a600008c0001f80000063dcbd0cd6456a864219e (by decide +kernel)
theorem h14_60 : Good 17 9 P 7 14 t14_60 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210)] 2 b14_60_0)
abbrev t14_61 : Nat := 0x94900c72086003f003f20361838303007c007c026801f001f003600
abbrev c14_61 := certify 9 P 7 14 t14_61 hosts15
def b14_61_0 := c14_61 28 0x9151788c7d3edadb81473cfcc36523fb030c86ac0b532443210a292a05082560d7c0e30141213704092221026102c1183903db8101013f0012c400ff8025 0x34cfcd30aa54cceee855560ccd93ab36cd6834baf132cfcff4ff54290876ba678d108f16168a2b6f7624e83bd37e114661d1d9624890670b77a04601c8dc87e644494acc463883bffe200e5fcbb53308bb83fc2d1ebb5bf5893a646eb0e4017c003700007f531ce1108b8d1c817f0f239c394618898720000017874f0db908fb31c13f3e04c4591400000037aa864219e (by decide +kernel)
theorem h14_61 : Good 17 9 P 7 14 t14_61 := growS level15 (certifyS [(84,0xdcba9876453210),(33,0xdcba9876543120),(169,0xdcb9a876543210),(0xc7b6524130,0xd76a98cb210543)] 1 b14_61_0)
abbrev t14_62 : Nat := 0x145004f00c3003f003f203a083c383007c007c0178036801f003e00
abbrev c14_62 := certify 9 P 7 14 t14_62 hosts15
def b14_62_0 := c14_62 106 0x84bfa4868c8a865948915c6e253d1a868cf68bef3a915c70915c508659b4915178915aa086f11686f2c6915a6a9151ae86f2fc8f845c9156a05b47a69156be2aa5ac2aa5409156bc04cd8c91569e668176253b341505389151ac91409871404c5f1f03003a2b2df01f3f91517604cba62b2e5c159a900a246c0abe322b3a2c910d56914096dac3b8e32a212a090a618df8520cc14961e12118512a5118613921bc038c6cd01c210ac4883e031a411a113809181d2005a0d320db400908c922c148c542c580bb446180eb056d9c056d7ca06b2141086922614865285904e1252121092839183906610a59a0190a392449242903df0649062900ffa60118c148e10e1d01c1 0x408fe808700000f7a0dcccbee860bfec80fb7ad003507d002f13f9ffff60001e000079c06a0df502643787b3febec13ffef110f3fe801803ef11001e4ffffb0000f00003c8d53406b6cd37778fe0f56606a49784444853fffec000000000f31a97f1d7c088687a059981d817ee56a68fa90dad2372466b8c3f9ffff6000000000792ac0ef192788ed59ff92f9ffdf61dc6e47f1495fff15ef2bae3e802ffcff810e0003dff3f2e09a8e14ecf4191322210a51cf1c3dc000000000000000fe6ac05152f3c854e77f7fdfff0708001e7a99705517108fe1ed6ffd557d25f7704fadaae0d7b5d6c661e7c43fbc36bd83c0eb0777c879284f881e7bfbfbc800007bceb04a7475494513663fb59199996c86191cfea9866aaf4e8bbb3b9879800780388881f7993ffaad0ffb30ea5d937a7a44ed313b9feff7fff0000003dde8e836dbb8a019d5956d88382bb835540d9290f3ccccd4233d816000242000783c81c5e00a02f110ef3aa317668c83faa198fedff04affffffe23b9c8a6fa6569350abdff4b44b0f51a918a1ca72c73d0f6dff01a010c31e198988a4b4b34d107f58ad0375acd2858823cafeebe2380103e57fe5783d509d9e9a22a7bb30439e068400a158d742586fc0036804600380ac3ed027258bc8d044b6ccaeece2284b4bf50f47c3d60374e0ac090138437f835013800454c3dfaa1df7222dbac3c19d02077ff8027aefee7073fe01d806809c21bfc1aeff090007faafd142445d7fa7e83b6c050103b05f79f21e80003e2a456261fed21e00f1143efbb03729f35c33296990072fd008409f3fd80473a7a3da1e9e16d986fd34895ce451111121acc1141107c4433330ee6660001cca864219d (by decide +kernel)
theorem h14_62 : Good 17 9 P 7 14 t14_62 := growS level15 (certifyS [(84,0xdcba9876453210),(169,0xdcb9a876543210),(0xdb8721,0xbcda9786543120)] 1 b14_62_0)
abbrev t14_63 : Nat := 0x199004700c3003f003f20262824183807c02640264017801f003e00
abbrev c14_63 := certify 9 P 7 14 t14_63 hosts15
def b14_63_0 := c14_63 13 0x4e034101180518210409041104812005246722010121031f00ff 0x40003a0b780000097914a5da1040233deae12f802bffc4c2d2ad01843b2a05f0be00108cb143f0c04700f6cff0893d07eccd645ca864219e (by decide +kernel)
theorem h14_63 : Good 17 9 P 7 14 t14_63 := growS level15 (certifyS [(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xc8b7d62150,0x687a9cbd043125)] 1 b14_63_0)
abbrev t14_64 : Nat := 0x841003f2082003f003f003f083d203e17c017c017c017c01f403780
abbrev c14_64 := certify 9 P 7 14 t14_64 hosts15
def b14_64_0 := c14_64 4 0xc31207300772009 0x1de2c95c3b5fea016c63f2b282496a864219e (by decide +kernel)
theorem h14_64 : Good 17 9 P 7 14 t14_64 := growS level15 (certifyS [(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(0xdb7610,0xbcda9867543201),(0xc5a493827160,0xd5b43210ca9876)] 2 b14_64_0)
abbrev t14_65 : Nat := 0x84d003f2082003f003f003f083d203217c017c0378037801f403780
abbrev c14_65 := certify 9 P 7 14 t14_65 hosts15
def b14_65_0 := c14_65 20 0x864e96d3030c450cc19c033c031e031c051c090e050d090c153614de20bb21f3213700bf220101c12009 0x3834dc6097403e77e0689d9597c4778883e7411c32613837e00f09c1f910af70f84a7fa7b066bc6e010e6ff8ff86a3a40a80223ca01d2640490b50fbf58928b0d3bc3d1d2fd00011d8fb150cfda85372a475555560dc444402f6a864219e (by decide +kernel)
theorem h14_65 : Good 17 9 P 7 14 t14_65 := growS level15 (certifyS [(50,0xdcba9876542310),(32,0xdcba9876543012),(84,0xdcba9876453210),(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_65_0)
abbrev t14_66 : Nat := 0x14c004f00c3003f003f2033083c383007c007c0368036801f001f00
abbrev c14_66 := certify 9 P 7 14 t14_66 hosts15
def b14_66_0 := c14_66 64 0x2e3fe8914b60915c74300d3a915c6e300d342ffc2491b1f49156d48626729156c204cd8c8b88ec9145be9156ce66817671404c1f3f91517604cba68b88b603003a0abe32845920db0f8c0b5c2a418df85226413911bc038c6cd06bad503e031a4119450e4522312b110cc12005a0c7400508c522c1044d2141054518550a55065581bf81ef087d615a0c184d0a4d095d181d0a1d061d00ff18c101c1 0xa03fc001e00043bc81fc03ffe1fffbc447b8780007800000001fd2fcfb1e00f30de3cad4cc12c6086b488fe9609f695ffe87b67de66539cfe767775b42d19dd9f9c1a95728ffee6f17006febbef2078844aea92f2c81e4082b347d574734410ff2e7fdee9a766f1c6f6b6f772d61a879efff80ff000fff01cd6ffd557d25b77bcfa00feffe97fff788906259b66ad2dd90ef204bb26f4f489bc44771fdff00000000007befffd3e1da2400e35ddb514050192b1e498f67fc60745f2220e32ff7ed7f84b801ed59ca3e6f81214af7f62ff89f822848e3de41144e8dd8e08a5c95856220dd2ed1253dd7821cf034695fd8372df682b40233c6af40e46eae961847facf135022950c48bc849b75db7dc22d8038019a6a5ac50f40041f81202430c4364624faceea06e558d2a0e47e8f97744700207dbc3fe21cf3409f111179a3882f3465c7c3b1bffffc3b0061f81a80103fcf8010c543e7743700207cf1de986bcf8895ce451111781aeeeee881dca864219d (by decide +kernel)
theorem h14_66 : Good 17 9 P 7 14 t14_66 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdb873120,0xbcda9786541032)] 1 b14_66_0)
abbrev t14_67 : Nat := 0x90d003f20c2003f003f2032083d083d17c017c036c036c01f0036c0
abbrev c14_67 := certify 9 P 7 14 t14_67 hosts15
def b14_67_0 := c14_67 26 0x8626b88659588626a660af288459542945091565e48e82ecf00b49a0eb03c507450b050820bb24f30b03c80c552437083500bf0335051d181d04c12009 0x2a58ed5a11f806e9e756000a9ff8221a87f9f1c04ee698886e1fde0c1a2212ebf138f18bb514015f3ed797dc86d7611c325f11fe24bd150975f31d61c8a0706e44493cabb1fa11f200c001cd66de6e61174c1614a2c36ed0f457454b504797f34b03bfd60001aa00011b1522e198ed9d619ae129106e5875857ec5cc45123c44440316a864219e (by decide +kernel)
theorem h14_67 : Good 17 9 P 7 14 t14_67 := growS level15 (certifyS [(202,0xdabc9876543210),(169,0xdcb9a876543210),(118,0xdcba9867543210),(84,0xdcba9876453210),(50,0xdcba9876542310),(32,0xdcba9876543012),(0xb87564c3a2d190,0x13820b5476cad9)] 2 b14_67_0)
abbrev t14_68 : Nat := 0x111004f00c3003f003f202e083c183007c026c0178017801f003e00
abbrev c14_68 := certify 9 P 7 14 t14_68 hosts15
def b14_68_0 := c14_68 37 0x300bf23002622ffadc915c70300232911e3c915a9a18894a890ac18681990318111e031d03610af48c090c190c0d800581b301b720f3018101410839210181370835843181ab01af089980bb811f081d0211 0x10000000000000001fd0465fa13027ff7e7f7dcd02f67ec00413e8000000000000000fe7fffd800780079c4afffb4fff0fff13ca73b9759c9343859789e3f6201afb64c87021c3f33810f7b7bb5978478000e95de8201dfff0094779e7c371eac6b5684b52ccbf21ecccd7b86ee396827d127dfd1f80ef9e03bdcfac17b44814310caa84338e70060730271760006a8000460000fb70a0290f7a583a000001522383fb7b0393e80fb87280004600008421a6e8aca4 (by decide +kernel)
theorem h14_68 : Good 17 9 P 7 14 t14_68 := growS level15 (certifyS [(50,0xdcba9876542310),(169,0xdcb9a876543210),(0xc7b65140,0xd76a98cb103254)] 1 b14_68_0)
abbrev t14_69 : Nat := 0x8d00430043003f003f003f2032183c07c007c0274027401f803f00
abbrev c14_69 := certify 9 P 7 14 t14_69 hosts15
def b14_69_0 := c14_69 10 0x4313a030c111e030f032073007782016101200d 0xf49daedc1143fffb00047a8b612fff002998deebfac4b4a14a16c5a14924e491111110dd999998376a864219e (by decide +kernel)
theorem h14_69 : Good 17 9 P 7 14 t14_69 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(169,0xdcb9a876543210),(152,0xdcba8976543210),(203,0xdbca9876543210),(0xd7534210,0x7cba98d6325401)] 2 b14_69_0)
abbrev t14_70 : Nat := 0x345004700c3003f203a203a083c383807c007c007c034801f003c00
abbrev c14_70 := certify 9 P 7 14 t14_70 hosts15
def b14_70_0 := c14_70 35 0x90231490239e81b99091c34a91bd98df0f91dfd091e582fe43ff0312291431103d6f136f0725c10841651165c0cf60d7a0d380eb200920050461026120f31071a06b400910690c210639e0e301e1 0x7dc6afffa20c8283c914178994988d432419fd54c9aa34c8f17a17a9a63f98b4524644088be029e5e21b6ad41ca796675999120e3dfffffffff4004bc0fea487d7c2a2a804f7d1e25f06082d748568a23fff7feff88e736633e023e795a1da2180019b17f8443bc28e9891092000000c5f615f9608a1e20f87707806e1a003ea023ff85f85ffc002580800863fbc3c2d3b944433281e588723d9ffa1b80083e02443f8fc08470f3e9d6a093cd6a85024511106661eca864219d (by decide +kernel)
theorem h14_70 : Good 17 9 P 7 14 t14_70 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(152,0xdcba8976543210),(0xa6b2d1c0,0x1026987a543bdc)] 2 b14_70_0)
abbrev t14_71 : Nat := 0x115004f00c3003f003f202a083c183007c026c0178036801f003e00
abbrev c14_71 := certify 9 P 7 14 t14_71 hosts15
def b14_71_0 := c14_71 78 0x915c50915c70914b3c914b6c911e4c91294091517e915a9a8bef3a915c82915c3a911e6c911e3c9151ae915c4a91517c915c809151ac91409891409691569a9156a08b88ec91569e9156d091238e90fc529156be914068912f9291517660ee760ac11e031d0318111805610af48c118c094a492a412a110e850e190c0d4a194a310b49094d058109710361042905610c3525210a690c650a6506210c5900408405572105085500405402510a35069104890a4d0649840d00ffa601630101c1 0x4000000000000000fa0054fffab43efbd3fbf68081733fbd04efd4d0fdaf7fb30113ff5500eab34ffbc39beaac01552efc4d4fe7fffd8000000001e408001ff243bc00771f800800dbc441e7b53ffeac003c3bc4f2ac00153ffc3c43cf7d7fffb0003c0000f61400027ffe200007d8113f3ea54802b4f27eec0c15ab7fd10f6aaa7d555a987659e7bb8b07651ade13540ffeff0100001fe399c85c898999d22efd0fbdaed8c8c8c80523fae43b5b21dc43fc795e081a0619f5e11dfd1d21e62ddf2313cae43b5b21dc63fa79ccef121b788df891fc2297e4cda88fd69efbad03664ade1443c8031fffd5a17fde9f7f300817337bd0cea8167d7e998ffe71e4ef0cd61a31dde3310bc13b528df2f29c1bfff6e84f788fffc0258000e800191dd99f0dc28489184470005c514728c3fc30009072710d85643ca13f797029000321013420e4a681d77e24e2002e42117ffbffc020de01e1e3117ffffffd88a10f2c33106d10679108a25957f07750f9be0e40081f8a7d85e1effeffff0f4076f8ff0873b487803845ffd5f6a1e9609c00021000043d541d580aa595e186f23cc3c1bf94e1c32117a783da1c80003f1e01c21bf47f52459144444486a2222221bccccccc1dca864219d (by decide +kernel)
theorem h14_71 : Good 17 9 P 7 14 t14_71 := growS level15 (certifyS [(169,0xdcb9a876543210),(0xd8543210,0x8cba9d76452301),(0xc7b65140,0xd76a98cb103254)] 1 b14_71_0)
abbrev t14_72 : Nat := 0x8b00470047003f003f003f2034183807c007c027401f803f003f00
abbrev c14_72 := certify 9 P 7 14 t14_72 hosts15
def b14_72_0 := c14_72 14 0xb80399033a030c419c030c110c210f0380f38005606f00ff82016101 0x4c03b0ad9b3fc50ec297fa80047acb6128178015b363dca1d9aa3615888081b8025ffe004e1bdffe202384f192015258888890d44444443797530ed9e (by decide +kernel)
theorem h14_72 : Good 17 9 P 7 14 t14_72 := growS level15 (certifyS [(203,0xdbca9876543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210)] 2 b14_72_0)
abbrev t14_73 : Nat := 0x30b004703c3003f28342834083c183807c007c024c017803c003c00
abbrev c14_73 := certify 9 P 7 14 t14_73 hosts15
def b14_73_0 := c14_73 53 0x91c29091b1e691c32091e5286bdaa891e4f291c0aa6b51c29128ca91c27e91f0d41d0f5d0b4e232e0110211b0f5a0f5b071f034121941114c5141560cfc0e38005c0d304d1a0bba09f2441802140110cbb400521250cc10e410ccf02c102510172c00141013f02310661053106110c1100ff200d100d 0x2c000003bc400000106619d1e5aa62802ad0708968fcfc3c1ee650740296df65a16fe6a0503bc32d0b2fe8667fdfe1794e6a9200736f22ddca332c2cd3e9cf343bc85f6442281d4798228f608e911fd3c4c310c9aeef0010bb975c6085885c9f7d0b7ec16b0da4e0d40021080f91aa6e83d2ac8c169600dff76a48a1148c408803f841a60be57c65c410f7fbc275ee0e8a60937857c2d0fc885219c0dc1b81903fbc400a01ffd200977b0088008aad2a5867fbffc403d1458896811f8f010007b8e8d02df922e2de11c5b1db40ed3c53a0cf000000cff44027f617e169e8211c009e009d9d7b05e0fffe0c49727f06ad8ef9067cf90920e45800000072eef00035530ec219e (by decide +kernel)
theorem h14_73 : Good 17 9 P 7 14 t14_73 := growS level15 (certifyS [(152,0xdcba8976543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 1 b14_73_0)
abbrev t14_74 : Nat := 0x198c20432043003f003f20332033183c07c007c0264026401f801f80
abbrev c14_74 := certify 9 P 7 14 t14_74 hosts15
def b14_74_0 := c14_74 10 0x99cf210160cf00e720d308312005024100770605 0x1fcd975191f3fcd97839c7439c38921b7fea0023fe5af5b0f7cb9e29e08ad92d0a76968970ed24d285b9c4cc40e6416902aea4 (by decide +kernel)
theorem h14_74 : Good 17 9 P 7 14 t14_74 := growS level15 (certifyS [(203,0xdbca9876543210),(169,0xdcb9a876543210),(135,0xdcba9786543210),(50,0xdcba9876542310),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xd68574c3b2a190,0x6321054d87cba9)] 1 b14_74_0)
abbrev t14_75 : Nat := 0x18b00470047003f003f20342034183807c007c026401f803e003e00
abbrev c14_75 := certify 9 P 7 14 t14_75 hosts15
def b14_75_0 := c14_75 28 0x914bca8f8f2291409c99df6594949168487cc378e3e6c3a3019d031a11300830080d2121092118212a3160db60cf872c94024106bb0141013f06117e0300ff 0x7d99ab333ac4b5a87f5921e5a5d275e36902b4ddf5ad0a6767de855f77959a08807783eea04f42f21118374febb64542202ed07d604b54b0ad00b0106a8aafd38223e005dbab117fffe006a1df00780125afd4806a6d25620e639c03c1cf693ec313b3ffef011fd11d721447fc2012de15f0b439887a8447248e3dc411c1afffe2024c00995973186fcdaeb3f245dddddc33ca864219e (by decide +kernel)
theorem h14_75 : Good 17 9 P 7 14 t14_75 := growS level15 (certifyS [(203,0xdbca9876543210),(135,0xdcba9786543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xc8b7d65140,0x687a9cbd103254)] 1 b14_75_0)
abbrev t14_76 : Nat := 0x191004f00c3003f003f202e282c183007c02640178017801f003e00
abbrev c14_76 := certify 9 P 7 14 t14_76 hosts15
def b14_76_0 := c14_76 54 0x1fd410915c70915b30300262300bf260a282300232911e3c91b7fe206bf02e34e07ec37e471889189118190c91d90340bd5c9d031c11a0e320eb401108d1c2898005804101b720f30181a07301410871a03b08392101813720050835843181ab812f08990a59029180bb2009013f02318211034f084d0409 0x1448bc044204f7bbd027fffd800000f001e4d50405a901c050c408000000000fff001f4afffb4ffc3ffc43cf66040942038443881fbfe006f000ffe13ee352acb77bb33bbd216d7000e503ffffcebe9183ff23309547906192860ea2f00f8aac38780098021964db21388f5b591891076009801ce777696808ed96fa03045c6b65b8725b6d8570015590139c004b8f7fab87338482643d00207fff780107bcf24144423f12b1031e8e59c03bee7d60bda240a1885f55619bfd821806c733ff03900407e04e2ec000d5fe210803c2100007db8501487a46ffeb877edc8407445003f020df593fb86a486f30c40081f2ba41433c0002319047807218e11e3e23a0001180003e08c50a6ea3 (by decide +kernel)
theorem h14_76 : Good 17 9 P 7 14 t14_76 := growS level15 (certifyS [(50,0xdcba9876542310),(169,0xdcb9a876543210)] 1 b14_76_0)
abbrev t14_77 : Nat := 0x1b18204720c3003f20272027083c183807c024c024c017801f001f00
abbrev c14_77 := certify 9 P 7 14 t14_77 hosts15
def b14_77_0 := c14_77 47 0x91c1fc86f2005a181c59e6ae5a180a8abfae91c01676e9948ab9fedf0f66806850911481351110a1503130352ea88c278424518560db60cfa1814015207f2485040d041520f30491103d740c1180fb81db817b218501610381032180ef81cf816f02a1809f6c6310610c81 0x51d295e6a17eac22d0a36d6237b12ccd666858b0e9675897fe001ffb262f28fdbfe19cfa07ffa6665199adfa0471e3defe11fff71408c5e64a1cc623ecf215e8a07ff8d909e867f52c7bcd760681003e8258d5cd2f002aa9f4ab1dbfe6a2324aeaa484ca510400da6db44751f865f8437e8005200a00a69f96b7d0478e3f42bc3a175ae89306400abc45fc20128cb3c35441c80281dc22d8ee8701de96be0317ff86863c01556912c338018053a74a8565b3d630e443b094ca24872fd0b7f0804bcba1f8c3df6b00c80229b7fa806ea7a6fa1be52e030d4397e85bf84025c003c03368d730bf9c8d74fc8a1100000e44c00279730a879e (by decide +kernel)
theorem h14_77 : Good 17 9 P 7 14 t14_77 := growS level15 (certifyS [(152,0xdcba8976543210),(67,0xdcba9876534210),(16,0xdcba9876543201),(0xda76b5c29180,0xa25d1067b43c98)] 1 b14_77_0)
abbrev t14_78 : Nat := 0x19900470047003f003f20262026183807c0264026401f801f803e00
abbrev c14_78 := certify 9 P 7 14 t14_78 hosts15
def b14_78_0 := c14_78 14 0x999f659494b9032e0326230861182160db607b0281020920e7012100ff 0x97dde56682201de0fec7b71e513e136817061f9e9dea125a05a0afe59e58374105a5fa11fd38b8238470e00000011e0feb00cfffb005a5da01a07658a7f98023bd8354c5a49ca864219e (by decide +kernel)
theorem h14_78 : Good 17 9 P 7 14 t14_78 := growS level15 (certifyS [(203,0xdbca9876543210),(135,0xdcba9786543210),(67,0xdcba9876534210),(33,0xdcba9876543120),(169,0xdcb9a876543210),(0xc8b7d650,0x687a9cbd043215)] 1 b14_78_0)
abbrev t14_79 : Nat := 0x3c300470047003f203c203c203c383807c007c007c01f803c003c00
abbrev c14_79 := certify 9 P 7 14 t14_79 hosts15
def b14_79_0 := c14_79 9 0x91dfd01005e0d3a0db606f80f3200d0261e0e3 0x2a921f655ae779f8e066b7c012024f0b00943804384047c02601687bb3c310040043309a50335e4bdb96a879e (by decide +kernel)
theorem h14_79 : Good 17 9 P 7 14 t14_79 := growS level15 (certifyS [(152,0xdcba8976543210),(135,0xdcba9786543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(203,0xdbca9876543210),(16,0xdcba9876543201),(0xa6d2c1b0,0x2106987a543dcb),(0xda95847362,0xacbd5432987610)] 2 b14_79_0)
abbrev t14_80 : Nat := 0x83d01c120c2003f003f103e183c183c27c027c027c027c00f003600
abbrev c14_80 := certify 9 P 7 14 t14_80 hosts15
def b14_80_0 := c14_80 6 0x7b0431003f01319f032009 0x3a5d71035333f81680007623ce3b9d24e199998396a864219e (by decide +kernel)
theorem h14_80 : Good 17 9 P 7 14 t14_80 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(50,0xdcba9876542310),(0xcbd810,0x8bca9d76543201),(0xa796c1b0,0xd10768a95432cb)] 2 b14_80_0)
abbrev t14_81 : Nat := 0x8d003f0043003f003f003f2032083c17c017c0374037401f803f00
abbrev c14_81 := certify 9 P 7 14 t14_81 hosts15
def b14_81_0 := c14_81 8 0x3c030c110f030c05223700ff82012101 0x1780de807247c7f41be000766602ef5512e24c15e8d2489999a0d44000003797530ed9e (by decide +kernel)
theorem h14_81 : Good 17 9 P 7 14 t14_81 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(202,0xdabc9876543210),(169,0xdcb9a876543210),(152,0xdcba8976543210),(0xd7534210,0x7cba98d6325401)] 2 b14_81_0)
abbrev t14_82 : Nat := 0x345004f00c3003f203a203a083c383007c007c0178034801f003c00
abbrev c14_82 := certify 9 P 7 14 t14_82 hosts15
def b14_82_0 := c14_82 140 0x8525bc8526285f7c0a85596a8abbae91c2ae86f2c686f2fc91c2de91c0fe86f11686f36891b00c901dec8c88b891e34291e4f291e5169023145a141a81b9fc901e221024428feae081b9c6564bd4564b6891bd2c91b81c71404c2971b491b7e6df0f54b1c42972205679d08c89543b329691da1e91da5491a718911e56fe43ff032db7320912c15161e1211461941196416f137d075e172ed4b42b28ec15949c23113211142914c52141121911591c190f2f122501b7184165116500835c01948c001ce4031f101d034180052005a0d3401180db10d184c1a0cb20db400910c922c150c542c544c5a0b380bb20bb4461426120f330ad3880eb056d9c056d7c814110718461a06b1069506530598111046905610c212521210902e130398529832106611459a019845984398231244924290cbf04e1027102d10c410651063104c90649062900ff0e1901c1 0x4000000000000000fa977f17778000f872050046fffb92202ae409ff56009fff7888796fe0106037691079fd82a802559a7fd69ed7f7fcb300efd303ce62cc11092b40c50feee5bf7bd0443a187dd41281a5990f1581fe5f9fba3ffffd303cc504021e7fff8e91f6d610e66707feced20f8792244d9bc2ad07f452dddafa237520f2ef2ffeee341ae1f3fa7e66268019a9158feafab40064ae00433fe07f7fff241a00079a024210a22210be3eab818bbd3b33959cfe8f1e88909984dc9e75c385fbbd99ec8e7fa6e8514b3556c6a7bacce948caf10eae2838000000000000001ffad03164bcf03538e71dfaee310b6224fe474c8e6d28a2aaa7da665060043c84931fe528bd902f0e0bd27f090f6826add87ff9ff72e998b06738e077537c7de1d43cce03ecd829a65a59a17a4fe07f7df0ffffbc81e4835b5d9599d2ccea2c1f2278cbb5d403f81fc1fffa00025e0812b94ef58e690a4a7b7e8284fffff881bd4c637965f05df95ec7897c182087054044116eeef30110c284017fc47f8ab8a1aeceacfac4127b7f0d011dcf96e1088a18eff30e7c898a2488ac56bb0c4cfc802fc03512872fc56bb0e40cfc80370d346c3611fffff85b2025c681facf6754621f4b9632608e3fba017c011ffdff821ea03f13c39bf7f4803b1080b803be05f00bc0000018ad4adc3196c202b1544234a00e8009c009b54677181141be0001c84b4bf50f400010f58075482a0247b3fec37eb40ea705404c09c21bfa1ac09f00ff0bef0707687af670847b800037f8641f7222fef0f0b4ee5110cc3bc027be61c16d02077ff80271f96e3072c0d0123d9ff61b80183f84380035dfe12000ff2e7a28488a59da9e87625957f07750f9be0e40081f6c050103bf0000107227de7b076002e040e40001fea3fa201eed21d00e1143f3bb4373ea7fb872fd008400ffd0200bdfa01094705303992cf0103b6989f81aacf090316a616e0720020fa5966186feb80054045e9e8f6872785b661bf4d22573914ccd0000ee6660001cca864219d (by decide +kernel)
theorem h14_82 : Good 17 9 P 7 14 t14_82 := growS level15 (certifyS [(84,0xdcba9876453210),(152,0xdcba8976543210)] 1 b14_82_0)
abbrev t14_83 : Nat := 0x34c004f00c3003f20332033083c383007c007c0348034801f001f00
abbrev c14_83 := certify 9 P 7 14 t14_83 hosts15
def b14_83_0 := c14_83 81 0x8525bc8ff5b88fe4a291b1e48558fe611b6491c27a86f29091b1f490233890234860f9d466817686f0aad3cf2ec8989023429012328558c835dbb660f42891bcca71404c91b7b28aeea88921d4df0f91df7683bf5afe436cf30f3f944115516f1322012ed4b402313d034101140d12111155950512c1801114c12005a0d3401110d184c1a0cb4005864521bf21fb4131103d044d04c5117101c1214114710c4105450c051455065581bf03ef02d18141615a0c124d0351850d442d00ff3131 0xffd58002a5e00221f4000000000000000fae087e1772a039bc7d20223e5e3e7c5bc7bbff55c22a9780088833ffffec003c003cf3082ffcff812ddf13faec0c15a803d0ef0ff4199659aafa3a044857000f8007ff7e911fca8910a3cac3885e20efffff9000000003cdf9001090edff127957e7f6e5ffecf327b3619c26289aa1dd5029575cce9f30015a7dffe0fff000fff03a83d0b31feebfeee798704bba074b08cc9fe2fff9d34ffcb34f5cedc0f5adef353deb600ae6092e2178819d42fe1dffff7889025ec00dfe1da2400f6d210cee0ef02d347d1166655d5cc60663ef6f66088297c2244818f3443ffbb7fbc1dd59ca3e5bfc0348f7f8b901500fd054004010e3428b08c24bf1573a7117d50025808b3f85d90e403d1386b33fc410e7c472c06a0044989e5a2c471cad43538939789480e6e2559d83f753a3e2422fbfe8031b0de5e0ded01c00cc262c7387a0000840041f0123ba5b61b80078086e7e5ff80a23d3421f221178958818a60a5e86e503b040e42ecaf81cf12b10315fdaa80dd004d978180cfe9cca03700007db0a020cea1f37c1c8e29761008ede2ff20e79a04f8888b8fe0217de3d3c41dd736100d5e98434370061fc1af4a0043150f9e00dc4b3482fe8de48e722aaaaf78397530c659e (by decide +kernel)
theorem h14_83 : Good 17 9 P 7 14 t14_83 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(152,0xdcba8976543210)] 1 b14_83_0)
abbrev t14_84 : Nat := 0x88b00472044003f003f003f2034183807c007c027401f8037003700
abbrev c14_84 := certify 9 P 7 14 t14_84 hosts15
def b14_84_0 := c14_84 22 0x66619c65c7d69ddf622b04250c45da03dc038f03040d0241209f814d22cf222f2121214100bf016102111c212011 0x7ffffe8900000001ed0f786993f99688840cddb7504c77322c381005f000dd8a5d83e20d9315398218688825788eecfaf70e431c73c9847117e16a144b95266d6b0936898390777023e066fd0000c700108d1bd0f0cece050ad4c0742f1ec1e21af5fcbdc091599998c376a864219e (by decide +kernel)
theorem h14_84 : Good 17 9 P 7 14 t14_84 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(152,0xdcba8976543210),(0xc7d65140,0x67ba98cd103254)] 2 b14_84_0)
abbrev t14_85 : Nat := 0x311004f00c3003f202e202e083c183007c024c0178017801f003c00
abbrev c14_85 := certify 9 P 7 14 t14_85 hosts15
def b14_85_0 := c14_85 44 0x205cc08feab02ecea691c21e91c24e91b7fe611a1c91c07a91e342fe83ff036c776ce752896f435d472ed4a4124594091419140d428d800581b320f30181a0730141103921011035843181ab01af80bb0439811f841902110c11049906890c090649 0x4000000000000000fa03c007bc000000010681ffc36000000007d002a7ffd5a2075e1fefaabfd952efc510fa7ffffd800000001e7e20001e000000007f70f54de49b43ffbc42f239db23110541c0f0e3c4bf0c105cb09a0a10d40b4149acf2fcb08f86bbc7dc127560b818e280fbc394bf4001adb4e62fe44952ccdf01ecccd7406e0008e8d623f1c9071108fefe8fc077dee2417b44814310beaac337fb0431ce00b0e402f1960006a000085b8501487bd2c1d020fee9511cb59070cc6351e01cc0001180003f1c77c783df8567c2822b4f4bb439ffddfe1a80083e08c50a6ea3 (by decide +kernel)
theorem h14_85 : Good 17 9 P 7 14 t14_85 := growS level15 (certifyS [(50,0xdcba9876542310),(152,0xdcba8976543210),(0xc7b65140,0xd76a98cb103254)] 1 b14_85_0)
abbrev t14_86 : Nat := 0x98100472046003f003f203e203e183807c007c007c01f801f803600
abbrev c14_86 := certify 9 P 7 14 t14_86 hosts15
def b14_86_0 := c14_86 20 0xd90318250f986cc0db60db80d7c0e308650269200902e10161400503290a2d0a39000760811f7e038005 0xba0350a0f42abb94f224cde206f784900107e1baa321c8581057308e0873806600fa10c54e6190ce87b6c2f0b148543bfa88423ffda93a23f21c4cd0f7729deef08a8c66260e448684a02083bbe925dddddc37aa864219e (by decide +kernel)
theorem h14_86 : Good 17 9 P 7 14 t14_86 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(33,0xdcba9876543120),(0xcba897d0,0xbc87a9654321d)] 2 b14_86_0)
abbrev t14_87 : Nat := 0x98900472046003f003f20362036183807c007c026401f801f803600
abbrev c14_87 := certify 9 P 7 14 t14_87 hosts15
def b14_87_0 := c14_87 21 0x868c9a76660408c10a41082120671e275e231cc40c290501211805c0e31b0d4c06412341400d42456159a0811f6101 0x10cc0001dff896fff21ff365d420a61cdfde0d03b87f1047e20f09e082d0b2cb43d5a707127092d001da62290bf0f66c18b45d8431533eacc1ecb3df59dc490ec6b16b11c45ad0a0edac7992020f6ad33d01142caccb07bce19117045e06810692b7e4997530ed9e (by decide +kernel)
theorem h14_87 : Good 17 9 P 7 14 t14_87 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(84,0xdcba9876453210),(33,0xdcba9876543120),(0xd68574b3a291c0,0x6032154d87ba9c)] 1 b14_87_0)
abbrev t14_88 : Nat := 0x391004f00c3003f202e202e282c183007c02440178017801f003c00
abbrev c14_88 := certify 9 P 7 14 t14_88 hosts15
def b14_88_0 := c14_88 49 0x8feab091b7fe91c06e91c21e91e2a091e47481aac612c110054d475d073e032ec9e02e433c435b435a475b0704b102910231a0e320eb4011c2898005804181b301b720f30181a07301411071a03b210181372005843181ab812f125980bb2009013f82110c11034f0409 0x90f0000000000000419a0cbf3260c0bbecfe0000000003fa2007dae821e2202f3ffc142dc159d98769ed6acfea7d4aaac1c51b1dd06e7ecda7f5f68d5a1c3c84d35b34492cfe3b87302cd056be3a00c780ffc207e19c03e1cbc340050f7b4f814f002ee8fc5e66238000800788e000673e3ecbf4478f7fab87338482643dffe00081ef3c9051108fc4ac40c7a387340ef9e03bdcfac17b44814310beaac337fb042c0d8e67fe87200e0fe2ec000d5fe210c03c216e140521e91bffae1dfc723f1f1143efba83700207cae9050cc64f1e01cc71df1e0f7fff580088b00004608c50a6ea3 (by decide +kernel)
theorem h14_88 : Good 17 9 P 7 14 t14_88 := growS level15 (certifyS [(50,0xdcba9876542310),(152,0xdcba8976543210)] 1 b14_88_0)
abbrev t14_89 : Nat := 0x1238290410c3003f2007103b083c083c25c025c025c016c00f000f00
abbrev c14_89 := certify 9 P 7 14 t14_89 hosts15
def b14_89_0 := c14_89 36 0x6fb99c6e8576718134614ee0b71fbf13112543cb10650805d3034401855404040d68d328db20df40db48e3600110e110710465016120f320050811143503cf8061902dc0210321c03f01314011 0x1500ff01fef220fdd42f7c0b3c0c37780ccfe55f6af364754fa688594d1e212f1de8a6502db6ea5f7cea1ff6bf9741b454049fb02e000ffa07f0807a000001792972b6cc258010029eb49080dc5846fe1c89377b18049109009fa0b84a39a2221b8681847408f0000840001fde1600bc41f2018ff78805ffd5fe0c548be82f2356c88722420f4702384f40b808490fe100bd002a9879c8350d1c7bc1ef615220d4000005bd9c8ac8e458a864219e (by decide +kernel)
theorem h14_89 : Good 17 9 P 7 14 t14_89 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(16,0xdcba9876543201),(118,0xdcba9867543210)] 2 b14_89_0)
abbrev t14_90 : Nat := 0x1249290410c3003f2036103b083c283407c007c0258016c00f002d00
abbrev c14_90 := certify 9 P 7 14 t14_90 hosts15
def b14_90_0 := c14_90 35 0x91b80c6fb7526fae3a71805c7fbbf2bed3ff03bf13492b4b23442110c91069024143c710c54a0f100d44c51566f422042aa0e340d760012005a09b044901c180db20090111412f02210006f44011 0x64374edce2446eaa40e880e880fe690111f703c00000000000010ad97696f38213cec7df8578fa012260663ea75455d30ccd3cb0812ebaa2ef332c3507b0a758cd108e0522dc2ef679186e00a013ad274e7421fe1009698f00007b1a43e01b800000198477785e000047cc4442d2526d6ad84b7fe80033145b9f3a8921fe5f61b87962e86fc94213ffe7df287e00001fea23c8103520f4783242f00207e11f50a0e2486174de0f700008c0d20006bdbba7116458a864219e (by decide +kernel)
theorem h14_90 : Good 17 9 P 7 14 t14_90 := growS level15 (certifyS [(84,0xdcba9876453210),(0xdb9731,0xbcda7896541230)] 1 b14_90_0)
abbrev t14_91 : Nat := 0x1258290410c3003f2027103b083c282407c02580258016c00f000f00
abbrev c14_91 := certify 9 P 7 14 t14_91 hosts15
def b14_91_0 := c14_91 19 0xbe93bf13ff034b2310051f63a0b3048541e32005100d401102810181809f0221003f042d0111 0x42fed5df08e6674d10b800047c00000000f6cfad87a2371efea706dd42d20e5e398b14824895ecc91025c744b4c39d6a5de5822988795ad08fefdc22f623ea70a85f714a758760f5110c7b83a42f5f79f70dc0d20006b00037ead91066058ada68a3 (by decide +kernel)
theorem h14_91 : Good 17 9 P 7 14 t14_91 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201),(0xdb974130,0xbcda7896510243)] 1 b14_91_0)
abbrev t14_92 : Nat := 0x1609290410c320362036103b083c083c07c007c021c016c10f002904
abbrev c14_92 := certify 9 P 7 14 t14_92 hosts15
def b14_92_0 := c14_92 15 0xbf1391f15443ab01210141482fdb0b040da0cb18e720055b0740ef44054015 0x1700f998787786873ebaeb696fba6b18a7c1d71cfed0f7ff9005b9c60c61b927238e3a25a8001801d89c373370491a679f6a093000000c5fbd413f124aa8a01586eeec039555540338a864219e (by decide +kernel)
theorem h14_92 : Good 17 9 P 7 14 t14_92 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(192,0xd0ba987654321c),(84,0xdcba9876453210),(0xdba79631,0xbcd768a9541230)] 1 b14_92_0)
abbrev t14_93 : Nat := 0x1618290410c320272027103b083c083c07c021c021c016c00f000f00
abbrev c14_93 := certify 9 P 7 14 t14_93 hosts15
def b14_93_0 := c14_93 20 0x8689a8717f84bf13ff03012143cb9b0f040da0b3048520056001036fc08f4011807f038140cf405f0191 0x9fa059e061f9a066815c7ad55c45766d7842d00f770acf78c887935d6d2dee6e16e43831be18e18825111e31e89700000007644efc8fe1263a25a61cf7ffa8307f16230bc84597a3d205093805802d8048053774b8a076069fc0c40428506a7d00080e4fe884a058a9ac6a3 (by decide +kernel)
theorem h14_93 : Good 17 9 P 7 14 t14_93 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(67,0xdcba9876534210),(16,0xdcba9876543201),(0xdba7964130,0xbcd768a9510243)] 1 b14_93_0)
abbrev t14_94 : Nat := 0x90d004720c2003f003f2032083d183807c007c026c036801f003680
abbrev c14_94 := certify 9 P 7 14 t14_94 hosts15
def b14_94_0 := c14_94 34 0x845954868c888b88ea868c9a65b6c08626a663e96e6ba7669bdf6b0da0fac36433082518452a452acdc89d03dc03390522150441209f815524d72437212108d5214100bf0161033504093a212009 0xea7819584a83dbda819949e4c5b57c06268300000000000ff001fc67c1b344e1dc3e07f983e4cbb1de40207bd3d75fc0afdcbc9c83410f32c7ef012b47bc367fe020007f81de3c97f2fdfff8081edbf2a0814db5052fe0f35e8ee9824801380039620f68f8820040fd035acbe21e2b4d8839be402309d5978721b5fa41712445e86b7512c54d9b1cc24d8462e41dda0af619bf400031800823fcffe0be5f82018b9a0e15a981605f23cbf0c570948837f4fdbdc091d99998c376a864219e (by decide +kernel)
theorem h14_94 : Good 17 9 P 7 14 t14_94 := growS level15 (certifyS [(84,0xdcba9876453210),(32,0xdcba9876543012),(169,0xdcb9a876543210),(0xc8d65240,0x68ba9c7d203514)] 1 b14_94_0)
abbrev t14_95 : Nat := 0x919004720c2003f003f2026083d183807c026c026c017801f003680
abbrev c14_95 := certify 9 P 7 14 t14_95 hosts15
def b14_95_0 := c14_95 45 0x914a1a914a26915c4c868b44915b3c868c5491557e868cf665b6c0868b5665b61e91558a6b0da09b9f6ba7666ba6c463e96e2a05644718312a31082518859d03dc030a610b852181207b04810409041144670879205f24672121007f01618185219f089d3a2118612009 0x78fb6cf208488e4620c000001fe00000007f3fffec000000000f37e000bdfffffe027d3fffec000000000f2a70fc9176f8cb839072fe001ffcff01ff3f867c1b344e3d81e481965e4c9b44038207bfffffffffe21ffe3ec03fe8007800800ee88114dcca3223dda05fe6b4434dddb229ed6aaff904ecb3513cf4c3cce48abcb351f5f78669c087f7963ce1edba815e462ddbc19686d07621e433d0f0f40081fbc02ef0dd681e01e20d94d6da621df201188911a9188e1e94bd61f8aa1ea7aa25e6a564b111560272a0edffe1a18f0054badf730ee859201895f7335841066106fa11d12c300ceb99ae18a607815ff12dccf116ab29e61ca000015fa7f56efc8f00459998cc376a864219e (by decide +kernel)
theorem h14_95 : Good 17 9 P 7 14 t14_95 := growS level15 (certifyS [(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xc8d650,0x68ba9c7d043215)] 1 b14_95_0)
abbrev t14_96 : Nat := 0xb0c004720c3003f20332033083c183807c007c024c034801f001f00
abbrev c14_96 := certify 9 P 7 14 t14_96 hosts15
def b14_96_0 := c14_96 63 0x817a7e81adc0818b5e8abb4291c31691bda091c31c91b25a86f2908525bc8558fe8c888285571881b99091e4f291bd9ad3cf75549476e994ff03df0b1f1f7cc3642310212433212120732005501161116f132064cc4121400d20df60db60cfc0e3a00102e121c18461044582611b0d5c04c1c0250c41c01125414245401544510c05016103216159a0811f840d021100ff8031 0x108573fffe888b6fd034eb0ffbf4ffb34d3fbcdb12d44cc938b68177212d37d0f32332832173f23750f3b78f3aae8054ccce52df3fa68ffee7918eeff9f56f7105369495400fa03bff8800003c00107c17f3375caa8c887d0d6f26641facbd9d03e64eef122c1ed54f7c95e865e402a9da7dd403eaaa69d9995d02cd8b8adc562377790714f0a5ad3ffef001069f329a3d9dddd19d069e66975996aa5bc106af3b0f9756bead6606b3693de20fa577180f6a3befff047820ffc0011c0006caffe0007a0001ddc1e0538001da30d7103b0001b9d91941911efc2f60378b5fb843b0ea65eabc4b06b41e61e95bf50b7f0804bf7ffc2d0008420172d2fb8661bd096c82383e4429fde1e168b66b819c0840292a0ca0623d4a640e7783a7c07ba335406619ce2c1106a87a0ff88a165de603dd343b40721a575a161251189d81cff8ef10d781b0000460000ff480414591400000037aa864219e (by decide +kernel)
theorem h14_96 : Good 17 9 P 7 14 t14_96 := growS level15 (certifyS [(152,0xdcba8976543210),(16,0xdcba9876543201),(84,0xdcba9876453210)] 1 b14_96_0)
abbrev t14_97 : Nat := 0x20b010703c3003f28341838083c083c07c007c025c016c03c003c00
abbrev c14_97 := certify 9 P 7 14 t14_97 hosts15
def b14_97_0 := c14_97 34 0x91f07a91f08c91f0e669b7e891eea6101e9091bd3891f04491dd900e625408fc4491299018c131459e0b960f11111425134111c5c0e3a0cf01d1400520bf20f340112c3105610531033103510f0f100d 0x1a6ebae3225e6e511037aed70383441599d072eb0321a80115127d4f9e636a8755b620831330d290890f611502cce230065cfe6665079ea2ff424c0d2223f9554525d0e2112f0ff0939128679906ab3f8cc4e35a687d191141dbad3c2147688f40fe9aa712e5ad9598de05b30760004764f8695e093de0025f8000001ecafacd08219d0954d61158bcb10f0477ba8f19022f20da10d7409942f7fbd853bab68161fffafff501140088243463408e1d31fc12125c3bc20cc96a8e86a695fa067ceb7898a4500000003b530ec219e (by decide +kernel)
theorem h14_97 : Good 17 9 P 7 14 t14_97 := growS level15 (certifyS [(118,0xdcba9867543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(0xdc9832,0xcdba8976542310),(0xba75649382,0xdcab3254769810)] 1 b14_97_0)
abbrev t14_98 : Nat := 0x20d010701c3003f20321838083c083c07c007c025c034c01e003c00
abbrev c14_98 := certify 9 P 7 14 t14_98 hosts15
def b14_98_0 := c14_98 81 0x716f8c91f05691eea691bdb691f0e691f07a91bd4a91f08c91f0f891df7691dfe2918a9891bd3891df4091798235759e87cf86df0ebf0f3f0bbf0f5f11c1254190611161214921259821312131093105a9218e0f1e0f9e0b9e0725094511111104c10461100dcb03230108098b0f1b0f55dfe8c7034f030741400501e101d1017120df60d780eb80118005a0cb400960bb60afa02908418161056da020f3244903c1283724212131072105310351033100ff200d 0x2ee889f5556a40196852beac01552ff79110298d944deeed77153fbf4000bf4007800ee6cd822220117b87526ffd68190ef079dcff0fff0fff0010040fd80027fff717f89f54514026acc086f4fa09fff6000277e3c7de629421451cce64842aa883e3dde2e58ab41fa73fd6e80961069f432ff8df2e89973890bcb3155ccd3257783fe1671e921fcdbf2bdeb0e84fd07f4803da020ec0019600a977de82f1153faa803776625a0222db33b041db27b026f08e1fe80001f92fdd9e31167d66958208a6ebb839e07a12f9e91ff9117b6eef5108a0b3e02d8600ecf3f09797986087a3f4f4035000042b269d59887d07f8803d2e11306a22b0fb550d400210e004215e7e6890d4167c05af985e17b411f860ea602215f3cfc2957ec4e4311c0017e83fc401ebda768171152d7a85bc01002d800afe100943bc3bc1c80083f34440443dfc2012ff2ef1ef11421e0218bfbc3c31a73060633cc025faa49b50ffa95b90cfa28ae0c88a800846027c8873403ffcf83604228068008888fffffc2de7c44cc722c000000396a864219e (by decide +kernel)
theorem h14_98 : Good 17 9 P 7 14 t14_98 := growS level15 (certifyS [(84,0xdcba9876453210),(118,0xdcba9867543210)] 1 b14_98_0)
abbrev t14_99 : Nat := 0x206010500c3003f2039103a083c083c07c007c007c034c02d001e00
abbrev c14_99 := certify 9 P 7 14 t14_99 hosts15
def b14_99_0 := c14_99 24 0x91f0e60399ca039a6c0aca021f1f442140053121111d4f030409a0d380cf20d720f34011c0672005016104610321e0e300ff10e1 0x1680008040bbc800102a28cf88008775d1e7fdc63de59fffc227f3fff5556b99c69a3ea8bb714a7d5ca90a70e2f1ff980459656a1ae11d72a34307af7c9ac69126080785a25f0ef5f124007960371df1000dc2e479320472815e00720edefe0e40081f40be01fc16976f2f8108ef2f7bd129244419986a22333435b974a879e (by decide +kernel)
theorem h14_99 : Good 17 9 P 7 14 t14_99 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(118,0xdcba9867543210),(0xdc9810,0xcdba8976543201)] 2 b14_99_0)
abbrev t14_100 : Nat := 0x20e010500c3003f2031103a083c083c07c007c025c034c02d001e00
abbrev c14_100 := certify 9 P 7 14 t14_100 hosts15
def b14_100_0 := c14_100 62 0x6fb3807180cc8c889491bd2071809691f05691f07a03981a91f11c1f3f344212360a5491e0060ac9966ae5c20bbf83df882125419061444144213121a1211161400531413111111d8f03cb0308054f03c703040960d3801140db60cb8009c0c7200501c1a0c73b7d0060b360ab20f340eb084121618161846111590341283b4011483b20090131032100ff 0x1a49bff7e0043bc00836800f000016819db4004bfa1d1f3c3c97ff67ffe3c18871e678c0fc9740b4c102fffffffffffe2003f915cca5cd5a16d3c217519ad1952f0d620fb46173f2b790fb3790648bfe45eeccf5113fa2ca74a73135666881082952d8ceca7e5e832fa1f0233cf4e9f5027e0001fffe9e196a0616e6318ae435d69f0baf80b803d9523fac0439e36977882ecc4b00445ff800100ff8002001c9d8a322421de9f04f4173f60772bd4214106595e7af84759810e8720c915a43d7b5d55b5093fc0085f02f05a05c1c21bff00217a09e16897ffc17c4900007fd601f0ed0a70dc0001fe1dbfe1a80103e817bc3e42deb40edf0f1980f43bfffc37f921e88222f00ff0b6c055661cc09e1dc001af00fe0b77bcc4083f001700073bc3a47f445000043bbf80003d800042003084003c001cc09c1011649ca864219e (by decide +kernel)
theorem h14_100 : Good 17 9 P 7 14 t14_100 := growS level15 (certifyS [(84,0xdcba9876453210),(118,0xdcba9867543210)] 1 b14_100_0)
abbrev t14_101 : Nat := 0x1089204600c3003f003f003f2834183807c007c0274017801f002f00
abbrev c14_101 := certify 9 P 7 14 t14_101 hosts15
def b14_101_0 := c14_101 28 0x8659b48c55be8c88eefcc30c511c31cf03af03ee030d212005a0e3c00140d7a0cb400904c5a0b380bba09b025120f3401101c12331422f042d4121 0xd1e3ee64e5a64e1dd0f3dcdb360d4444d2a055cdaf4f6a2bf1a1987bd095eae093dda85481fcc75bf8f08e7f85856d0036c42540350fc97c5244bcfbf01c3b110ef00dfd601f0dd1a60dfda81fffff361ae70707687ef670843ba12e1ceef32ed8116c7623507a0000877c8142f045f69b011fbbe3bfc3f80002300107e0388e4aca4 (by decide +kernel)
theorem h14_101 : Good 17 9 P 7 14 t14_101 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(0xdc763210,0xcdba9867542301)] 2 b14_101_0)
abbrev t14_102 : Nat := 0x1189204600c3003f003f20362834183807c007c0264017801f002e00
abbrev c14_102 := certify 9 P 7 14 t14_102 hosts15
def b14_102_0 := c14_102 45 0x8659b486f344bf1b91e4bc8c7d66fcc366232a210a6108251831fb032231e84707232120052009a0e380eb60d3c00140d7a0cb400960c7800508c540b7a0b3802102c10441401101c10161a05b2141253102510611422f04094121811f8211 0x5b3867fd5790f08620cc1001be881bc40048767fc88443ffffbc902d1333282f76e8c87d8bb1907372730631e1c6a4b6f762499588eca21d0d48161df21779439e91dfde0229da28b29114443b1db62489ab70b59cf8e00ee57659dae24f0f0f0b72fecf80ede92108867d386e0000ffac03e1ba34c1bfb503fff7e5c35f6907cd02b7c83d543dddda3321eeeb10430117844102f14026fc3b701e89a1eef90285e8455421b87740203900707c03fd3c004795859150fc97a6ea0effcf8006b0000460020ff0ef8f0011700008c21a8e6aca4 (by decide +kernel)
theorem h14_102 : Good 17 9 P 7 14 t14_102 := growS level15 (certifyS [(84,0xdcba9876453210),(169,0xdcb9a876543210)] 1 b14_102_0)
abbrev t14_103 : Nat := 0x1191204e00c3003f003f202e282c183007c02640178017801f002e00
abbrev c14_103 := certify 9 P 7 14 t14_103 hosts15
def b14_103_0 := c14_103 28 0x60a28291b7fe91e2a091e47481aac47c476643fb039a81a0e3c289800581b3014121018137083581ab0a59029180bb2009013f02318211034f084d0409 0x3ffffff0fff0fff13f950d8b7c224cfbafd0e39c3ffc603c5c1c7d06ab4a9dda5e251021dea475d53ad71d4430b600510077d25ba6dc23d9bed6c1dac5cded34258ffc6fd041e3920e2211fdfd1f80ec799dc06b1ce00f0e71760006a800046dc2c0a43d01004ef611f593fb86a486f30c40081f2ba41433c0002319047807218e11e3e23a0001180003e08c50a6ea3 (by decide +kernel)
theorem h14_103 : Good 17 9 P 7 14 t14_103 := growS level15 (certifyS [(50,0xdcba9876542310),(169,0xdcb9a876543210),(0xc7b65140,0xd76a98cb103254)] 1 b14_103_0)
abbrev t14_104 : Nat := 0x1309204600c3003f20362036083c183807c007c024c017801f002c00
abbrev c14_104 := certify 9 P 7 14 t14_104 hosts15
def b14_104_0 := c14_104 33 0x71738a86f34491c326bf1b1021606344270221400910c53e2301215d032101200960d3c001a0cb60c720d7a09b20bb80210441401180db01c120050c110c09811f021100ff 0xb472cfcacffff40c41b0856031bb222db041b2fd5aac5da2c5f621723d7aa555573c47f87de1e052930ff103dc001be31e05267c39c4104faa96dba24ffeb6019b1e342980004220af732b896103afa03d00007c37c3f837fffe021afac83fdfdc32c1ff690776497a6488a370d61876e03d1343dde1fe0bc01c1f194f48ae11c80008007bfffc0035e1df5e0422e0001180a01051649ca864219e (by decide +kernel)
theorem h14_104 : Good 17 9 P 7 14 t14_104 := growS level15 (certifyS [(84,0xdcba9876453210),(152,0xdcba8976543210)] 1 b14_104_0)
abbrev t14_105 : Nat := 0x1391204e00c3003f202e202e282c183007c02440178017801f002c00
abbrev c14_105 := certify 9 P 7 14 t14_105 hosts15
def b14_105_0 := c14_105 15 0x81aac4100520ebc28981b30181a0730141207b210181ab80bb0c11034f0409 0x173f66d42d0e9419de1c588de5a712c1c0393a20f5b8f00d08e6048b86617d55866ff608639bf001c8f05629f61487a041ffbc023eef51150f7fff580088b00004608c50a6ea3 (by decide +kernel)
theorem h14_105 : Good 17 9 P 7 14 t14_105 := growS level15 (certifyS [(152,0xdcba8976543210),(50,0xdcba9876542310),(0xc7b65140,0xd76a98cb103254),(0xdac5938271,0xa5bd3216c49870)] 1 b14_105_0)
abbrev t14_106 : Nat := 0x24d014701c3003f20321838083c383007c007c0258034801e003c00
abbrev c14_106 := certify 9 P 7 14 t14_106 hosts15
def b14_106_0 := c14_106 35 0xfec391e528901dec91da308fb79e8b5adcfae3ff030d1b0f0b0b0710050917030f011f014120df60d780eb80118005a0cb400920f34015210105db044104210841200d021102c102610809 0x46220021201de5de7fce540803df839a19fde1102eeefffe0f2408fd08f56f708bf28a14c425d8172001e1da0eb1062959c6570f27f022995bfc3306de861e40bfdc8912df9104a5fffec5e1240006cac4b0af7b4fb50ecb04b0ad0003af69da05c454b5ea16f00400b6002bf840250ef0ef0720020f8643d9ae08e28ecb70e23c00c210fd00e0011eb1770807b59de106705a87c1b90054f04ff8f808888bf84025e9659062046cb128a3 (by decide +kernel)
theorem h14_106 : Good 17 9 P 7 14 t14_106 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_106_0)
abbrev t14_107 : Nat := 0x246014500c3003f2039103a083c383807c007c007c034802d001e00
abbrev c14_107 := certify 9 P 7 14 t14_107 hosts15
def b14_107_0 := c14_107 17 0x90231491f0d491f03290294edf0f91e58291dfd0ff03113d121dc0672005106502610629e0e301e1 0x368bbb21eca10d3354399334de135ef2ccb41d995c3fb821a66a7943347359799d3653e9e653cb22b4c91ef217b95a3f89b45244640e98da7c8c1599619c188e4ea6ea25e1e01f1c417dd5e640c4b00207c078125ddaa00023bcbdf344e4911106661eca864219d (by decide +kernel)
theorem h14_107 : Good 17 9 P 7 14 t14_107 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(0xdc9810,0xcdba8976543201),(0xcb8721,0xdbca9786543120),(0xa6b2c1d0,0x126987a543bcd)] 2 b14_107_0)
abbrev t14_108 : Nat := 0x1258210701c3003f20271838083c282407c02580258016c01e001e00
abbrev c14_108 := certify 9 P 7 14 t14_108 hosts15
def b14_108_0 := c14_108 39 0x8a8e1efe937fbc8291ef6c8fbd548558c84f4f7a63102d63b0c09703c40114855b0f1566f460cfa09b2481210111712c310c2520051135046104a10191128d0381068184cf846f0261051f101d0211809f0035c80531 0x12d6a31d329eb022242ae3808128717fdf790e73fbfcbd6e232447d76f3587735e212ec83b15a56723de249a1022a3af146fad20bff85c8dd1cd211c6e65c65c24f82aef8c08f3c84250023a9a53750864c7158d84568000003b12842d4289222ce1ce104003c1437d6a61e5a22a6c8594390e44eb9d11fffc7fcc3f02c44cd311e5cfac2ff29ffc4c228b47785edfd3f81ba7efc006f001087bc63c2f3f5777873f84025c0000033fe000168000118004218f1902b2d53616f288105e046b1a8ca3 (by decide +kernel)
theorem h14_108 : Good 17 9 P 7 14 t14_108 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201),(0xdbc897524130,0xb8da7c96210543)] 1 b14_108_0)
abbrev t14_109 : Nat := 0x259010701c3003f20261838083c282407c02580258016c01e003c00
abbrev c14_109 := certify 9 P 7 14 t14_109 hosts15
def b14_109_0 := c14_109 25 0xfe9391da30790310610d07100509274005030f012f0181011160d78021a09b080908e70811088120f320054009210104210261 0x3aafb05054c11c143f919b374ea919ceab589965b5dce09360eb3dd41240fc027de1e052000677c3dc40ef807814900076000cbdb2c11c11787808007a63bbfbc1fec231e32116008c0055ffe2418d694e4311962ca83bffb0053c04002d2c30fc3011eb3bb40ce082cb2e4a4 (by decide +kernel)
theorem h14_109 : Good 17 9 P 7 14 t14_109 := growS level15 (certifyS [(67,0xdcba9876534210)] 1 b14_109_0)
abbrev t14_110 : Nat := 0x12d8210701c3003f202718382824282407c02500250016c01e001e00
abbrev c14_110 := certify 9 P 7 14 t14_110 hosts15
def b14_110_0 := c14_110 15 0xfc93868b7ca0d3a0970881028120f320050441012f003f051f810102111061 0x2669c41d982668003f945fa99d7a4ebcc770e0e80e7077ad4c7cd0450135a5370c466dba91a24fe3ad30d11782da818f807029bd321c1a80003e800847d6e83c0e45952ec879e (by decide +kernel)
theorem h14_110 : Good 17 9 P 7 14 t14_110 := growS level15 (certifyS [(118,0xdcba9867543210),(67,0xdcba9876534210),(16,0xdcba9876543201),(0xdac5927160,0xa5bd2810c43976)] 1 b14_110_0)
abbrev t14_111 : Nat := 0x1258210500c3003f2027103a083c282407c02580258016c00f001e00
abbrev c14_111 := certify 9 P 7 14 t14_111 hosts15
def b14_111_0 := c14_111 44 0x6fa6d86fb7ee4f482afe93717424bf1785bf5e9f0f879f79034401239e384b0b237c7810a110291f6360b38021a0b3a09ba097c28129e3296b40054011146101e7088120f301810111081108092101080540eb2009016f412f022120050469 0x82f5e2ebde410d0c419f5f609ff8007887909fe220f21fffd3042c85de03d4004439a810de00df05ffdde33429eb1753703459bbb10ea031cf20f71903c785d5568f28436ac82df311c008014b683e40041e00339c9c0a68dc392220f71342962ed36630921e02b42c0961e3eee1bde1dcb90f43a079c1cffff000d7f8078307b4f79024445ee2685303fd5035e4ac40bd49aab70ed5ff6e437900afb583831e420a169446a843980687780006f0278970006a38e15854238004212b681433a084e80738000460b4e5406238164b90888e10a7ac84a3 (by decide +kernel)
theorem h14_111 : Good 17 9 P 7 14 t14_111 := growS level15 (certifyS [(67,0xdcba9876534210)] 1 b14_111_0)
abbrev t14_112 : Nat := 0x205090c10c3003f203a1033083c083c07c007c016c034c00f002d00
abbrev c14_112 := certify 9 P 7 14 t14_112 hosts15
def b14_112_0 := c14_112 32 0xe68066f1d8c30a1b091f0e63f3770eadac10b10090809404f4011402110c5930f4f0304098f038011c0e3a0d3600180e7c0c788c1200520bb20f304412009014180050321 0x4fffb000000f0f389da0823fdc21f0cf41fc40003ffc000000ff51ff0acd14cf3378855ffea000001e1e73c815f2dc84ded55061c0006e18008007bb63c13c00077e8804b5e8de90764e9ac02d096b84180660c0442d5260188721cda1577124a0f48a07bbc0788351f0fff0df076bc86a1c15001843dd81de3dc3be1efc90e3d9114a079661ced06a1687e2e8cea877030f4f0012500008007a0788e4aca3 (by decide +kernel)
theorem h14_112 : Good 17 9 P 7 14 t14_112 := growS level15 (certifyS [(84,0xdcba9876453210),(118,0xdcba9867543210)] 1 b14_112_0)
abbrev t14_113 : Nat := 0x606010500c320392039103a083c083c07c007c007c030c029001e00
abbrev c14_113 := certify 9 P 7 14 t14_113 hosts15
def b14_113_0 := c14_113 14 0xbf1791c34a20090915c70340ebc06720050161a06704610531e0e35b0b 0x1e761f000de000d7042dc8bd52b0d223373c1d89dfca388ff174163223ccef2cef44913c2b3c3b00207d02f787c85a00a0f96ef280108ef3f7cc12924877882fd952ec39e (by decide +kernel)
theorem h14_113 : Good 17 9 P 7 14 t14_113 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(0xb2c1d0,0x12a9876543bcd),(0xdba79620,0xbcd768a9543012)] 2 b14_113_0)
abbrev t14_114 : Nat := 0xa14090c30c3003f202b1033083c083c07c025c016c034c00f000f00
abbrev c14_114 := certify 9 P 7 14 t14_114 hosts15
def b14_114_0 := c14_114 33 0x91f11c3f7391ef3649e03a4ba7da6f1d8c1030380e3cfc3cf3da0b11811085930f1b0f44014f030405688140eb600514e1247f838f40214011806fc02f0121031100ff100d0381200d 0x125fefc0049c0002283f9647da8de66a007b40d3704ae4332c010300002000d0000003fe1b522098ba853004188f41c90bc41263341a45a740e43361ab881c3c34ffc4c432f49ff0c683e6ddc0f10c60fc3c38487b2da527d0864a5dad830965b2dc2d126f2169471ee19d3ed00b4537fdd8024bbff41144120d15b00fe645d93a08a0d9a04e023885d68da849200800bcb170206bb4c1b68761dc1101b80383fc5780035e8fe848b2289bc000d62200149cccc00396a864219e (by decide +kernel)
theorem h14_114 : Good 17 9 P 7 14 t14_114 := growS level15 (certifyS [(118,0xdcba9867543210),(16,0xdcba9876543201),(0xdc9843,0xcdba8976534210)] 1 b14_114_0)
abbrev t14_115 : Nat := 0x215090c10c3003f202a1033083c083c07c025c016c034c00f002d00
abbrev c14_115 := certify 9 P 7 14 t14_115 hosts15
def b14_115_0 := c14_115 54 0x9023d46f1d8c91573e91f0e691f05691f11c91572c7180c870ea38716fb27b1d388bef4abcf3717ee283bfda0745811141512380c08f18854011113131111925a9118b0f930f55dfe8c7030405100d8f032301080988c1688161c13b7d2ca0ab0c8109814857600501510961247f8831293103ef03c1031100ff200d 0x4a887d807e708f78a0c6f840f7ee18786f20fec0013fffc3ffc4fa027ffd800078007a04000000000003c00fb77f00c06d9fe2067d8008bfe48042f4c902195ba97a64efd70e8565694d6a33158936428a1217d06d1d5c24811b7887dc438cbbbd021fcaffe52efbf423fa03a005b600639c7977dcea6a79ac2b95c2ccf9505e08fe3fe2083de581e16acd69d2a21e98e097bffaa00ef8305000edeb62788c47ce1146c0fd4fcc3e1cf9a91ff6114013bc54224900e70b56f8400cda0890f130b6dbe66437d9eeb21ac0002161fc0168a3ff7a3c49f01000be04effe0620f4382b888bc143d0fef701083fb437fb445800042003084bb388037a66f59ec2298967e70f41d1f030ec23e03c0024a6e36e40f647247037e8e0828b22c000000396a864219e (by decide +kernel)
theorem h14_115 : Good 17 9 P 7 14 t14_115 := growS level15 (certifyS [(118,0xdcba9867543210),(0xd9543210,0x9cbad876452301)] 1 b14_115_0)
abbrev t14_116 : Nat := 0x170620c10047203920392039103e183807c007c007c0288028801f00
abbrev c14_116 := certify 9 P 7 14 t14_116 hosts15
def b14_116_0 := c14_116 16 0x71538420094201a0d7e0c740d760e380e720050c7b20190c21413f042540050219 0x34bd6a96fa8dbe774c3a1fc77c844911b8393f04bea00ec735324390b020ce711dff9ff06a1e5f3e07613e1986912480000037ffc13c03b7b1d12073000005604742423926eeefbc37530ec439e (by decide +kernel)
theorem h14_116 : Good 17 9 P 7 14 t14_116 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(33,0xdcba9876543120),(0xd7a5948360,0x7cb543d0a98216)] 2 b14_116_0)
abbrev t14_117 : Nat := 0x1658210500c320272027103a083c282407c02181218116c00f001e18
abbrev c14_117 := certify 9 P 7 14 t14_117 hosts15
def b14_117_0 := c14_117 34 0x46437abe979f1f879f4805434b4025022138d3c8217c03d8017843042144013d0322010f635b033b7d08a09b38e3401149630881081160e3200921010181207b806108092065 0xdbf4c08137165fd52163c0265e5d9994a47f03e1287941d7a8f6e1e61bbee5847287595c3bffffc01abbfffa8041e117f28022f0c51670f4c293ba388a0000fffb10031638801c3bfdc42316dec2b8004232bd0000011f10d902f12425a2bc4b3ea212e4d79f2a116600c018df7b785e206813e7d6ba19b826e0198012015ab48970d460b7f90ecf8bb770ec0001fbfc8052269c0e6f124163a90a6a4 (by decide +kernel)
theorem h14_117 : Good 17 9 P 7 14 t14_117 := growS level15 (certifyS [(169,0xdcb9a876543210),(67,0xdcba9876534210)] 1 b14_117_0)
abbrev t14_118 : Nat := 0x245090c10c3003f203a1033083c283807c007c016c034800f002d00
abbrev c14_118 := certify 9 P 7 14 t14_118 hosts15
def b14_118_0 := c14_118 62 0x2ec9006f1d8c9028c49028e43063100e69e60e680670eada91f068915c2a915a7a61495691f0d4bf333f37ff031629910910c91149c20f100d5120f84bc710c518615d171f0f22042a8509052d80058011c0e340e7a0d34011a0cb20db6001c0c788c1200520bbc0ab20f308e14021a0731071044180eb200901c110690241814101610321411f08090211 0x2000021fde21ffc07dffffff000f000103effff00000780000ef7404b88b78438f8f6510edfed01f01c13ffffffffffe100103de87448b88486fbc8fe4003bfc3c37c447d06664ff2192607db87dfffffffffe200007b40009fffffe1e273f880007ff8000001fe93f2d592f59ddf790b8b821f1759085cda0646dce245a82bac1987950282c311fb607f1808b01dd1e0e593a7ec0ef32fd0c1c8009ec2f04ebf24d20e40000000eeac9c1ed08b8c2465a423ffd3c51408e3ffa000e77dc70adabbb75484768e40ee822ef87105e507a4503de780eeef2a60d5ef0108f684306fd681d4e0ae0ee000d400610f760778f70ef87bbe3dd2e1fde9ef54211600410ee1fd0b481f5621cc00421013b4188561f80103ed0f050c50beb303776880187203c29de2c50494be276073fe3c00354000230000420588e6aca3 (by decide +kernel)
theorem h14_118 : Good 17 9 P 7 14 t14_118 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_118_0)
abbrev t14_119 : Nat := 0x24d0b0c10c3003f30321033083c283007c007c0348034800f002d00
abbrev c14_119 := certify 9 P 7 14 t14_119 hosts15
def b14_119_0 := c14_119 61 0x61497a60b56cfec3915bf48124a291b7b4901decbcf391512c60b4e0609350df0bc3cb910990453e333d0389010394f40f0718091851143958050b0f100d80158031c0f3c0e7a0cb6001c0bb40cfa005c84505f7200d084908c10c41240901fb283704052101044909e785190c0928092845013f40110141418f81050241411f48090211 0x4b0000000003bc43c8f9bf7f67610e087214dd802a825ea1f81ecddfff7ffc1c00207ff54ffeafd34bc003ed78544dddab3882ba145ced34bb7aa88e5a0c9178dac56237778fa250fde87ef2b121c85400208001c1ffe47b4e10d77d7aa337efc296351312c49fc45c41adb0f24f07e7341ca9f127a873550ec00feb2f9300ff800cd0935561df7787e044184d0dc3f8921d71aea1fefffbc01d8009b4668090115be1c218b1ffaf50f7f800276f8ff8620020fb340000041ffad24b4229ab808807e267960c69be3e9c08ab5c3ec0e41fbc081cf12b10312cf58e03b67f058072a96d50358bbdd8628008460265f82018ece81f807fbc404400459c4f841a94c080039ae340761ead71d431edc0058022bb43fc41df953060d4003c003700507e778784374000230000420588e6aca3 (by decide +kernel)
theorem h14_119 : Good 17 9 P 7 14 t14_119 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310)] 1 b14_119_0)
abbrev t14_120 : Nat := 0x1251290c10c3003f202e1033083c282c07c0258016c016c00f002d00
abbrev c14_120 := certify 9 P 7 14 t14_120 hosts15
def b14_120_0 := c14_120 63 0x7a873e91efd86fb74c7fefc449e03abf336fadce81b7f691edf27fbc8291e516beb381b9dcff03717e4049acf88c8954716a00239ed44b431189124950594a4742115095100d449525c1981f0f1566f468816181a0e320eb1099601105951195a049115960092189098141e74177200580bb056c5c807ba03b04092119419101310231029140cf02c1031100ff0a494031 0x23dfa5a1c639c0244852baf810e0e85fe3242a54361d3cfb803ac419f5f609ff6082007981a403c44039a447b71856a05b7e7fe6a8314354cea221bf0cb42fdffff020fff0039ae6da5c4cfcf8bb1f61e0ea1e9edba4e8fa9e23e1d2061a364f6cd25f7e00aad831a0487fe59db225b249edbcea0f352237ae0fb45bff7f74c8bc10a045ee089f63310539eee49806e8869570840ac2974f33529e12bdf0019a9e1a243bffffef00fdffe404220c308fdd0f504308d9e41a01cdceef0b48c4442f4cd0e7c7093f22f185023f0000006e2c36576712604be0e10b0f63dfeae1cfff108a0f7bb03b70469241fdbfa3f039db218e36229c0e354390236820737cf8056e7c0a803d993bb6073f48025ad8af9cc22c10ba861d8198415fcb598318e684407200a0f8358b18208edfd0270761dcf2b8823f4b90606fc00bb463a05e80100572586d81bf4704145916f33800370cc800338a864219e (by decide +kernel)
theorem h14_120 : Good 17 9 P 7 14 t14_120 := growS level15 (certifyS [(50,0xdcba9876542310),(0xdb9741,0xbcda7896513240)] 1 b14_120_0)
abbrev t14_121 : Nat := 0x1270290c10c3003f200f1073083c290c2580258016c016c00f000f00
abbrev c14_121 := certify 9 P 7 14 t14_121 hosts15
def b14_121_0 := c14_121 11 0x30966c91ec0cff03a07304050131413f02310241005f0311 0x2b15bb2b49c85ec8907c6a4518b6379d779076bb1a60646411877060e09e18761a589a16125e5c83037c0000033c8d740bed31814c72d7006e0588e6aca3 (by decide +kernel)
theorem h14_121 : Good 17 9 P 7 14 t14_121 := growS level15 (certifyS [(198,0xd6ba987c543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(50,0xdcba9876542310),(0xdb975140,0xbcda7896103254),(0xb9a8d7c362,0x7398bad254c610)] 1 b14_121_0)
abbrev t14_122 : Nat := 0x345090c10c3003f203a3032083c283807c007c016c034800f002c00
abbrev c14_122 := certify 9 P 7 14 t14_122 hosts15
def b14_122_0 := c14_122 50 0x70eada91f06891f0d491c278bf3391091149513f58c20f100d10c53e174d075907032e8414652204282404b85703032e78017260052980058011c0e340e7a0d34011a0cb6001c0c72005a0b320bbc0ab04c14021044980eb200901c102412437082101610321411f080944090211 0x87b97ffcfea87d7fa147f0fff87ff9700020f5c4e26b956165d650a77f58ff088781a640dce255d739afe58712b0a141ee65dc1839e001b0013b03f4c03b3dd9d7368925a208201040be03587aa77413ab40a39788e7674a3cc45079ee16f035eb898c87aaf2dfff423f0016001db47207741177c3882f283d2281ef3c0777795306af780847b42183700107f0770006af79086ffe93c07a3e1ece1bef8f74b87f7a7c951445dc3f816d802a1c39c81e4580fc0081f68782862180567877c07b83fc454000230d2c2d0b09297c4ec0e7fc78006a8000460000f80003e0588e6aca3 (by decide +kernel)
theorem h14_122 : Good 17 9 P 7 14 t14_122 := growS level15 (certifyS [(84,0xdcba9876453210)] 1 b14_122_0)
abbrev t14_123 : Nat := 0xe04010721c3203b203b1838083c083c07c007c007c030c01e001e00
abbrev c14_123 := certify 9 P 7 14 t14_123 hosts15
def b14_123_0 := c14_123 24 0x30a1ac7f1340051d0f9b0bc703e0d360db20df80dbc0e3a001886120f320054011036f016104210321841f880d01118011 0x3ba00221fffde4000852971e5d35e686edb024cf16416897fbfc3100453fff00bc49d5a05a24884884e06321386690886e1a0611ca23800421ef8af8638f1d0866a21f4178db0184399278d33d093ff7ff867b2f130c4a9f1ef07a011a1c1ba0001180103fd5fd4cd645aa864219e (by decide +kernel)
theorem h14_123 : Good 17 9 P 7 14 t14_123 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(16,0xdcba9876543201),(118,0xdcba9867543210),(169,0xdcb9a876543210)] 2 b14_123_0)
abbrev t14_124 : Nat := 0xe0c010520c320332033103a083c083c07c007c021c130c20f041e08
abbrev c14_124 := certify 9 P 7 14 t14_124 hosts15
def b14_124_0 := c14_124 35 0x3ad8183b713c3b71de70e7785ae1584b7c303b72805bb18a7180964b7b8e5bb370bf17894101c1a541c10b810f0409804f87c758ebe4c120090321e5014f0f4005080dc703a3012b051805a00503410969 0x8000000000000000fe0000000000000007d0000000000000003e9eabfe66fe90ea05215d5f84cc34443fc720cfb400000000bf0eb110ffc00001cb43bf56680829912e8d1f516a32268dde8d23cb3f8bb5440ebc743dc3f57002d148f6f010f473a2a4ff9eaa0eb859e5c0143ba768ff90fd494d34e20b4000000f60006f6878275712f10733d86dc6c45651fe80022a000180021a89de4e71145792375224f8e4d7c8114b04e501ca9f5f60390b29180de008803c8080f400f0adc8ae70925e169dfa23b63342c1d82ca7b380a5 (by decide +kernel)
theorem h14_124 : Good 17 9 P 7 14 t14_124 := growS level15 (certifyS [(118,0xdcba9867543210),(84,0xdcba9876453210),(169,0xdcb9a876543210),(0xdba7963120,0xbcd768a9541032)] 1 b14_124_0)
abbrev t14_125 : Nat := 0x10d8210701c3003f003f18382824282407c02700270016c01e001e00
abbrev c14_125 := certify 9 P 7 14 t14_125 hosts15
def b14_125_0 := c14_125 17 0x915ce0fc93868c54ff035b0f1805a0b3089541e321012005014f0481082d003f04210111 0x84cfd9fff567de3bc89198e921307fecce7b1e15ca80f783c799a1c4ebc1eecd7702af7fb8af6ae1e8f3caf4b8498e8969073ad4bbcb44500084233a379c8127ec374f088acfa87035e0d72063db1c0a60006e7798806a04e70a8ca3 (by decide +kernel)
theorem h14_125 : Good 17 9 P 7 14 t14_125 := growS level15 (certifyS [(118,0xdcba9867543210),(67,0xdcba9876534210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdbc8524130,0xb8da9c76210543)] 1 b14_125_0)
abbrev t14_126 : Nat := 0x654090c10c3202b202b1033083c282807c0218016c030830f040f04
abbrev c14_126 := certify 9 P 7 14 t14_126 hosts15
def b14_126_0 := c14_126 26 0x70e0bc91ea3491ea2e91b79444014307018129053cb30fd65c0b06e85a535e1339430c050815080da0e320150121c02f0221806f044d02412541 0xd314676ad0135079418f6ba2536cb77d0cfe2c930ccb221f2755a26fb1d43a6e10a09a30a1aa1c2d68048007244d4950c239e1591d07e58000003d7fe800331b41cc2422f001971bd28625960143623dd4004ec45ac387617cf7ff0097007502f107f139d6d824f87404e00c0feafe0081d8403c15b7b904fe4b74202457530c859e (by decide +kernel)
theorem h14_126 : Good 17 9 P 7 14 t14_126 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201),(0xd8c6b352a190,0x86310d7c24b5a9)] 1 b14_126_0)
abbrev t14_127 : Nat := 0x20e010d00c3003f20311032083c083c07c007c034c034c02d001e00
abbrev c14_127 := certify 9 P 7 14 t14_127 hosts15
def b14_127_0 := c14_127 47 0x90233690233891f07a8c889491bd4491f11c91e00683bf5a848c088ffc068658ca91f0e66ae5f291f0448aef2691df64fcf3691e526aeba4d3cb83ef2541441121151c5131113109111d113115514f032301135104c148510d5107410707a801f1040905710b0830243721316019033100ff 0x20000000000000007d51ef00000000f00042bfffffff43c3c007900ae806701000861fde7a8bfcc9703c3d10a83ffc000000007bd06ab350bff11b668753feea4a011e01b67bd636e043bc584258830244c2ac3a2cd041fc0459aa09ae801a0fb3da6fd3c3f7a2049078cbd1e663ddde543fca9ff55f443da1e793aad4152c4750af902bfec001530340ccf6887d197e6800002204eff4c10ecef32c27f68bce285315fc785839683ce3c22990fd29f116f74970888b0e0ddea023f200214021842a80ec4117f5e30df1a4f860efda52cf6c4715bce20443778b801a22c00021055bec21e87fc00040491eff10df11c88ec8c37f0f10000feacef26f08a9800000768000000773fb120c65d9e086ad04600208c33bf43f4470ae57e50ffd308998e47ca864219e (by decide +kernel)
theorem h14_127 : Good 17 9 P 7 14 t14_127 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(118,0xdcba9867543210),(0xdc9810,0xcdba8976543201),(0xc9d85342,0x89bacd76325410)] 1 b14_127_0)
abbrev t14_128 : Nat := 0x215010d00c3003f202a1032083c083c07c025c016c034c00f003c00
abbrev c14_128 := certify 9 P 7 14 t14_128 hosts15
def b14_128_0 := c14_128 64 0x9021f49023d49023129021f290231491f0568c87508c887091ef3691bc1291bc0091f0e691f0f891f11c91dfe291e00675ba407652208ffc0691ef002ad34291f0448c89308aef268aef36fcf391df4091de208af4c489279689278483ef07bf258144112125589150513121311131051585111d112d211511311591c7032301040913191361139105a149910c810781044124372131033100ff200d01f1 0x767ffa7fff880001ecee670d0c35088967ffd09f2eb1ee28213edddfdb45e3661311f4fbbcb400bff77cc90afffffffd0000001e58027ffda9110de1effffffff800000077b63afba550ccd533ec03a005b3e61ffa79733460864bb9e5e883409fff60001e1e0083f60009fffe1e2007b229fdf60001e5dde83202affd55a1eef69fcde8404019606a0120f680380a8796885440d6a9fb1e156584ceed53d3e38883c3eed06e2002cfd0168001e4f5fffb02f710801ed553eaabcc3c42cea875807a57f86021e409e2e46a1f224bb40b1fba3fec7bbbc6c814013ffead0006f8f3fffffffff0cb440f67cff1653106f3107d43c34ffc4c432fc9ffffce4f771b0c78eba63450daa75ddfdb07d43fc803d29f9a6fe22e2aa2f111161923b580479c403e40430005e76d423e20804702918f8ef0de000000cdb9abcc0edfd25686beacd6cf223b69ab986e23974de886f31b4af44500207c17e905b93b98c877da71e0353ffdffd011f7925ea908a17e81c01fe01fe0b7cc474483fc19dc5bc22fffeb00011600208c7678a38847f4c2266391e0000001ca0000001dca864219d (by decide +kernel)
theorem h14_128 : Good 17 9 P 7 14 t14_128 := growS level15 (certifyS [(118,0xdcba9867543210),(0xdc9843,0xcdba8976534210),(0xc9d85210,0x89bacd76243501)] 1 b14_128_0)
abbrev t14_129 : Nat := 0x10600850043003f003f2039103a083c07c007c007c036402e801f00
abbrev c14_129 := certify 9 P 7 14 t14_129 hosts15
def b14_129_0 := c14_129 18 0x4cd56915cda04cdf821211831780318211b03091580cfc067200508650161e0e300ff08e16301 0x5ffffa00010e0003c9f334dfe13000ccb41adbb6eacab9202b7f0f058f63f10505be76908ac001d2d3d3ec3b20050e0211c34e20da712c443b82184700207c04c0908794744a4b1106661a889ccd0d443f3343797530ed9e (by decide +kernel)
theorem h14_129 : Good 17 9 P 7 14 t14_129 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xdc8710,0xcdba9786543201),(0xcb7621,0xdbca9867543120)] 2 b14_129_0)
abbrev t14_130 : Nat := 0x10e00850043003f003f2031103a083c07c007c026c036402e801f00
abbrev c14_130 := certify 9 P 7 14 t14_130 hosts15
def b14_130_0 := c14_130 40 0x915c70915c50868c8a915c6e661ca204cba6915d10661abc35759e04cd8c65b6c08421096188610a51214121217803184118211d0318091b03091909150c0d60d3800920db08c9c0c7200508c5607308690441443b2009083900ff 0x13fffec0003c0000f3a5de003dde201c0085500002ffff0f1001fdffffa0001e00003c97fffffffff08800215000030000000001edffffa0000000003c98000000000870002170ba170ecd1e9767a0cfc00003ffd3c32d40c2dcc6466b2c8c72e155babb8b8472dfc214422b7e03de1dad1bf90041d0808087335bf1440454000ea4444443911727d0734001de5e01288028e8908ffffc3c03dbc41e201e84c1dc27e258787ff86fd641d540af0ddfc0d40081f0121bffe3bc2387900106e038f76f00008f00008400010c11c1791e49ca864219e (by decide +kernel)
theorem h14_130 : Good 17 9 P 7 14 t14_130 := growS level15 (certifyS [(84,0xdcba9876453210),(169,0xdcb9a876543210),(0xcb7621,0xdbca9867543120)] 1 b14_130_0)
abbrev t14_131 : Nat := 0x246010d00c3003f20391032083c283807c007c016c034802d001e00
abbrev c14_131 := certify 9 P 7 14 t14_131 hosts15
def b14_131_0 := c14_131 72 0x84bf389023369023149028e89028c0914b3090230e8abb428558fe8c888291e4f291f06891e51603981a91f0d4fee391c31413d24e81b9bc91da5491f03213d1ac3b713c91ee8291df6491b81c156c5e91bd98139f0c91409091a718ff031f1f4f1f0dbf43df62211261b141101daa0122115d1b25c110121501e1a0d3c0cb200910c902c120d721c1400510c5a0735069416142611065044122612941212184372005023103610a5500ff50e10e1d 0x18000000000000001fc2b7b07a83bb2bec7ff2851657c44d4147bfffe00000780001df0000c403bc43c00fa6522eb9a1f1f2cf3fb8dcc1653f0dff3f4180f87ef808783b8ef4003f8003ffffc4106fb2004afed20f23bacdf0fef6ff1ee11418e20f010dfff11ef41e93933de5dfee64a816a13afff88045761fc000000000000000fa0813f7ec00438001067d7ffc9fbffffe27d6ae4b4f2653566868300aab36738ca81c4831a39ee434f8ceb5d02b2b7ffc7ffd4d9c4a9a900025a05653c9617e027e9a783a88129e323f1a1d5efd3e9e4175eef824c659f5e9abf010100063640dffd27c45228f081f67bffef7ea77911240dcb9470d95df3f34fe069efe20000000f204e453a260b51b7e5ec0903c9b10da0fdff0ec00706cc10c2f08b803fab7fcbfe22d07adba1db240f8388493ea712c1ee500ca57115d410210ec208f6107b480000077fdbfed4023894ff6ef449e1de601afffeff0d40021080f02477c15037000a9c110121bc3dfbe23800f8086e1ddfea1be037807e85a02407dfe82021e807f878008fbbf3ffc1fc0002180084317e08866002a2eb31279f9924148a223334351110ccc3b30ec4219e (by decide +kernel)
theorem h14_131 : Good 17 9 P 7 14 t14_131 := growS level15 (certifyS [(84,0xdcba9876453210),(0xdb9720,0xbcda7896543012)] 1 b14_131_0)
abbrev t14_132 : Nat := 0x247010d02c3003f28381032083c283807c007c016c034802d003c00
abbrev c14_132 := certify 9 P 7 14 t14_132 hosts15
def b14_132_0 := c14_132 62 0x91df7691f0d491f06891e52891e59491dfe291e516f6e39156a28c27e490a6c891c314908490ff032249320544015d0b5d070f13891110110d1b100957078105231101c1016120dfa0d740eb60cb8009a0bb056da020f3294124372121a00509db4011240921492909092109d721450441043f200d02310b4109cf400502c102610629035105290619 0x14f55ca0f75ffba1221d8db04444022f70ea15553e6a394c376d07fffffffffc40000f6ed06888e17690927dca639e735978f79942d4cded34f3110cc7953307bc7bc5cb15683b303a663e581a520834d3e41c25de1317d02cd0d8e3bd436e433f9997397f95e48669f54c637a87a719265eecde62e4824c90cf1bc11442be976c47ac4fc0637cf8257dab041a80003f00008599c0060edfb104bef4cd62c238000005fc020017ac77171988fd07f8803d7b2eee2e22a4bf50b7c01002f0778578720000fcd100110f7fdaf18d88b3cc0254778c8a0fffff57ff08b001047bbf9ffc1ff1f01e021140000018c3d220b7f3c42761fe853674f2c83d31c53e0ddc742618cb0ff431801380220027f574f38c4541c43d0dc0000018a0000019fe10096002ad3b130c7fff785be2bbddce4530ec4219e (by decide +kernel)
theorem h14_132 : Good 17 9 P 7 14 t14_132 := growS level15 (certifyS [(84,0xdcba9876453210),(150,0xdcba6879543210)] 1 b14_132_0)
abbrev t14_133 : Nat := 0x24e014d00c3003f20311032083c383007c007c0348034802d001e00
abbrev c14_133 := certify 9 P 7 14 t14_133 hosts15
def b14_133_0 := c14_133 35 0x902338d3cf901e2083bf5a91df7691da54fec391effcfcf38ffc063e333d030394f40f070372ec12111155114da0c7400501c1117140310c3b044121012005103501ef411104090251013f023100ff 0x565ffa021c00043bc87a732cbf8affd4d15028b11aeed0956f22485ffc337004900c93ae22223fdf49ffbde8114cfc3c03feb2b4f2106b226ae778cccc850000000000000001027dd72ab0c2166873f928823ed26b6ba8d617a873550ec76cbe50047e0032465585641ca1436126a6f5c90efc3c00043f819f85f42280083e19fe40e412467bddc1cb2fc444399edf8062791847304fc035166770620000fed5a62a07fbc871ef8457c6da41af94d43e0f5b2c620cf004fd308998e47ca864219e (by decide +kernel)
theorem h14_133 : Good 17 9 P 7 14 t14_133 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(0xdc9810,0xcdba8976543201)] 1 b14_133_0)
abbrev t14_134 : Nat := 0x254010d00c3003f202b1032083c282807c0258016c034800f001e00
abbrev c14_134 := certify 9 P 7 14 t14_134 hosts15
def b14_134_0 := c14_134 50 0x90230e9028c09023b09149f8914bd890239e9029509017b08c7d0c91e4f2fea391c31491ef908b545491d9b2ff037b537d534f5769d7c3af12a144113221100d1a2914192251a0b310a5048122a1c0cb2a6125410a69064121211269126520050321053702310449062905290a1d00ff01a1 0xc000000000000000ff05eab6a0eeb47b1e67d0aa4af88a5c28fa0000000000000007d0f780f7800000079ffc03fc03ffffffc4fa156a3699f1acd31e5b765ea77194310d50bfb0004c00bf3e23bd61d601e8b81bc8681a224de0af012f0de42f01127c95870170f216dd9a2833e0ef2d240ba0df9f987a5bde7976ed7a7b7ba2551ac287f476d07fbfbc056dae3c23104c7df6e220c800738041b68984b8229ec869d81143bd9679824f9656a86ec14839b42382c8ec6008fb08887f845f1afcd4e11c3c25a21c80901ef87bc2c3fc4c05a46228de99e187e04218401ff1000000f7066f9f008af8f7bfc3dffe00001efff6ff86e9dbfe21bfe20ef1f11600108fd87578208a78287e077cf8010c6f9ad986bcfc8960a4500000001eca864219d (by decide +kernel)
theorem h14_134 : Good 17 9 P 7 14 t14_134 := growS level15 (certifyS [(0xc8534210,0xd8ba9c76325401),(0xdb974120,0xbcda7896513042)] 1 b14_134_0)
abbrev t14_135 : Nat := 0x10e00890047003f003f20311036083807c007c036402e802e801f00
abbrev c14_135 := certify 9 P 7 14 t14_135 hosts15
def b14_135_0 := c14_135 33 0x915c80914b6c915c4a70ecbe915cec70ecac70b3d0707b6675eea2707b780f97c6913ac670eac6094942214209480d210999031d0318091b0318050a190a0d01c110af0c05c10121207a18411f081d00ff 0x172efe01f0e02fe0e42f01000feffe1fe23dbffff40003c03c0799a00005fffe0ff2042cc07f37f461fbc0799ff00fff00fe110f42de35fbd4d4649959f6a76275503c406f120fe99e3b6bbbcbda67f229e22a42bc1303ab11a2464e1646002813fbff0000000000f24fd9b54075d59edf85dd8fe420fc45a3f81ce9c87e882198f7f0bf11690f698f88a77fe0574001de5e012e00074bbd7e18847e801b09bfff5904b91eea96809224ee8783d188bc41abfe73c439e06a00011809c1851649ca864219e (by decide +kernel)
theorem h14_135 : Good 17 9 P 7 14 t14_135 := growS level15 (certifyS [(84,0xdcba9876453210),(33,0xdcba9876543120),(169,0xdcb9a876543210),(0xdb8630,0xbcda9678540213),(0xb8d65241,0x6c8a9b7d213540)] 1 b14_135_0)
abbrev t14_136 : Nat := 0x255010d00c3003f202a1032083c282807c0258016c034800f003c00
abbrev c14_136 := certify 9 P 7 14 t14_136 hosts15
def b14_136_0 := c14_136 96 0x90166a84bdf49021f4901e229021f2914a2a9028c49027a09023149022049027a49028c09029509027148f8df061497a60b39c9159d8fea391d9c491da54912f908abfaa91ede091ef90915054fcf3ff037d53df0730299881911988095d474f531051180918c11a85570f810511c111691131121911990b0f100d11250381032160cb8041a0ab402110a990a5909981918a85098109f3097b4011285704412101088901ef09e7400510e5026102c190398131243780158311280918952005048104090291015f025105371035082102310a490a19cd0101a1 0x143cffff000c3783d02d5e987b149b26582053ecffdd698d5413ca2c37b9cb318aba8fe6632024d35bb3253f85f377c6186753c3dbfff40000000000eef573d2cdcb797067d27ace770a658971ddad8962279c70348fff700000000003da30be23b21e4e50effffc00000000003bf8674379bb9031be7f05545e432238215ff407f68fc3b40ea027fdd7ff9071e1e5d45181a12e7e97a20fffafff6001176ff20ffd80027fee11791ecac02cc0737fff9550be1e5a8257cd7b393fb6f4f285da44648241febfff5ffee21003dcaff9f9fb67e5d9c81a80303024c0d1323eae76dd3d9371426be1441839483fdebf7b00feca03fc8024ee72b90821d5a763f841e09ff82022860dc3e0f6c38630cc0000000ec41f40007b83bb23a1ffc408b0c4197c1e6bd11c000000372800006011ffffc001cf0010f107eef0cd00e4008bc7560887e000046c0037f8764219e01b8011817d67f82280003ffffbfbc3d00107c04ffff000d77f808007b38440503d33fecef0fee479c1888a1004e0077f8401380078031b63fa16a002118096a59c5a1e93d350b07ec7bd0a43fc0018f010005f1fc200c78017c17985f822e34c040d728bf82f00007c3f85740847f1dc30bda959a507b78464c358013fc2009c007802f6ce5cc33c01368e8561a80001180003e0020fff3b2db411780000037e8f77e3922eeccccc1dca864219d (by decide +kernel)
theorem h14_136 : Good 17 9 P 7 14 t14_136 := grow level15 b14_136_0
abbrev t14_137 : Nat := 0x257010d02c3003f28281032083c282807c0258016c034802d003c00
abbrev c14_137 := certify 9 P 7 14 t14_137 hosts15
def b14_137_0 := c14_137 24 0x613df6f4f3f6a391e594ff030f13891110110f0b8105070f100d60cb09f329018015015b20050121044102a10211003f0409 0x3ab00b2e2ddfff04543b53f8e67069f97c4a177d5ffeac04bbc34fab2f0d56132e8c27d8551957d58c4b00007e00010efbff10d7dec08a7447684ddcf311c00008dfe7e22d88a419e9dcc23c0000031fffd7ffc228657396288ffcb0cf43d042c201a837c00039fe2001e022b4f30c315c9e85300036048730aca3 (by decide +kernel)
theorem h14_137 : Good 17 9 P 7 14 t14_137 := growS level15 (certifyS [(150,0xdcba6879543210),(0xc8534210,0xd8ba9c76325401)] 1 b14_137_0)
abbrev t14_138 : Nat := 0x11300890047003f003f202c1036083807c026c017400f802e803e00
abbrev c14_138 := certify 9 P 7 14 t14_138 hosts15
def b14_138_0 := c14_138 59 0x915c74915b3c915cdc915cee915c3a915c3e70eb7a914b6070ecb2915b06914a2891559091573c70e1ea915ce070eb68915cec914bd870ecac0f92a481250c707b780f96829101d480b35e913ac670eac6093109910989421142094205481521092105990318111d0318091b0318050925480d0d290b850a150a190b290a0d0581242901414121411f081d418500ff4025 0xaa09f55f6845b7a792e7ec19012f7490d02880700807001777a05504faafb30eed13c8d57d8327a680108215ffffa0000000003caff00501001e1fe3dbffff403fc03c69ffffe0000000001dff7ff807f00ff11ccda50825991df70920db63ffea1f827e1e7f7503fbaf930fed03e99ffb06004ddf22141b807f4bf405fa00793df80be0bdc04207bfdffe02000003c735453eabacc43ac4f27fb00004fff0ff1043b55004ab00f012c3d9f5ff609fffff8879229e22a3bff42d3afb81c773f986f7c0febef8940f3c44b8e6c7e7118376f16f3204feffc0000000003c9bf66d4f1d764715e17fff0fd108a000bffbffa007e687f056000be86e76a82199a4f3af1144f43f437a216044422fbf1097e81614d0007797804b8001d20042fb411d2167a707b9d10100e438828837800005322b8252801b800322b7fa6a2097f3ff4bb845801681073ad86bce845149bf0c611d00008c31873ff847ec1d228f228000000398a864219e (by decide +kernel)
theorem h14_138 : Good 17 9 P 7 14 t14_138 := growS level15 (certifyS [(169,0xdcb9a876543210),(0xdb8642,0xbcda9678523410),(0xb8d65130,0x6c8a9b7d140253)] 1 b14_138_0)
abbrev t14_139 : Nat := 0x70600850043203920392039103a083c07c007c007c0304028801f00
abbrev c14_139 := certify 9 P 7 14 t14_139 hosts15
def b14_139_0 := c14_139 6 0x2009011160cbc0c70c2100ff 0x31ff9bc5c2388227adbc25f0fdff0d45bfaa3ca24c11c1791e49ca864219e (by decide +kernel)
theorem h14_139 : Good 17 9 P 7 14 t14_139 := growS level15 (certifyS [(169,0xdcb9a876543210),(152,0xdcba8976543210),(84,0xdcba9876453210),(67,0xdcba9876534210),(0xcb7621,0xdbca9867543120),(0xb2c1d0,0x12a9876543bcd),(0xd7a59483c260,0x72b543d0a98c16)] 2 b14_139_0)
abbrev t14_140 : Nat := 0x1630290c10c3200f200f1033083c083c21c021c016c016c00f000f00
abbrev c14_140 := certify 9 P 7 14 t14_140 hosts15
def b14_140_0 := c14_140 33 0x9157648c889491f07abf3390f0ac81b93a30a1d0ff0381b9dc30a19a873f4bcf01c16141a9111f0f38cf18ef6011295109552005a03704052131c0bfc0ef40310171718ccc0311415100ff 0x15be2fda1be221ffa833ffffffec3c3c00f273c12de2df8af0de43a9a4b28d42a1a2a22153fa1cfdf011792240b20698df0ff94673da42d31a37777d6bba14800443b2bbcacd1efec684384698e1bd408a9583a92cfad9bafffb7ff803d2e11e61e893e0f12f21f8e18626608fba6f3e341243ffffa0024878870b50b13f21c936d330388e3cdefc3106b3ab5a908a9a1da9c3d00507c04849c8108449df0e20bd49a074379fe9c083bb6f870872068fd0c40530006bcfbe6d1645ca864219e (by decide +kernel)
theorem h14_140 : Good 17 9 P 7 14 t14_140 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(50,0xdcba9876542310),(0xdba7965140,0xbcd768a9103254)] 1 b14_140_0)
abbrev t14_141 : Nat := 0x131620890047003f202920291036083807c024c017402c802c801f00
abbrev c14_141 := certify 9 P 7 14 t14_141 hosts15
def b14_141_0 := c14_141 32 0x91c204b3a7b2e783bf794349530241020910112f038c0110415b13171b8419c40960e30c77200940db402140050121015f018104810c21411fc019040500ff0141 0x1bdd8d2bd076d410242fe816665097b1981f41585364f9d858d7f876a7d337111f482bc2d10d2fda87a624bbd3029341d503359f25bc3b00007ca54bcc1cdc3c4fd07ffc03d68045000000bcb003b260fc29c12487852bcc47e5a09c01efef6ffb808e00900a5fa0014bffc4019a802e40150b3301693a9680d5ff5a041c80003e80004602705145926ef37bc37930c8439e (by decide +kernel)
theorem h14_141 : Good 17 9 P 7 14 t14_141 := growS level15 (certifyS [(152,0xdcba8976543210),(33,0xdcba9876543120)] 1 b14_141_0)
abbrev t14_142 : Nat := 0xe14010d20c3202b202b1032083c083c07c021c116c030c20f041e10
abbrev c14_142 := certify 9 P 7 14 t14_142 hosts15
def b14_142_0 := c14_142 59 0x5ae1585b7ae85b7b1e91569a91576090f0e08b88fc8c22c28c228c5b7b1c8c22b0918a6e5b80624b7c305bb1c091bc004b7bfa5b8064fbcb8c27e48c11ac91c134774ff471edb05b80505be3087c900c05a1a581c3ab61ddf46184f0842f2921e4a1201924852b13882b344c031128250939a125e501a11129154f0f9b0f080dc703a301040923252b0509350d95213503a16701 0x20000000000000007d0000000000000003e8000000000000000ff0f00000000000003ff100000000000003dcd8ee7349830d48791bcd3e101f312dd442a07300d75d30cf23de880017716e901b71786bff56cb44b810b6c721d6565f4e61e680d775ae2dd2e677bc11118ffed0fe03e9fe7ff80017fe01d482520114dcf647a7f5ef9950a8e29571dd9fc5daa205f63a1ec7fc180008a765bbc87d1ad12b30e60ae87b69745d977a2553d9fca2205dbbc1c3008a0cb6fda253b63eb4ea0d2c9ccd5131523367f06f29536627d67a903b4bbbfcd303c041e7e1544dbb4053bc9ec5325a8aaf494a4360da9e01407b82c3fd21072065b3c3f9c44230e00eb3a774e008f8437b343d2588280043a7e03000fc62d6d1a88b1ce3bd0e60529f30ec489112f84773f7c800437067bbba22ecc0c403950f14a43bd21e0e0df8e77a4888ac139406653ebec0761652301bc0117ffc016879d005ff36a44076baa20c4023fd45f910117ff800340477c6e42d0492eeea683597530ed9e (by decide +kernel)
theorem h14_142 : Good 17 9 P 7 14 t14_142 := growS level15 (certifyS [(169,0xdcb9a876543210),(118,0xdcba9867543210),(0xc8534210,0xd8ba9c76325401),(0xdba7964120,0xbcd768a9513042)] 1 b14_142_0)
abbrev t14_143 : Nat := 0x10d008b0047003f003f20321034083807c007c036402e801f003e00
abbrev c14_143 := certify 9 P 7 14 t14_143 hosts15
def b14_143_0 := c14_143 58 0x915c80915c70915cdc915aa0915c86915c3a9156d48bf490300d36915c6e9151ae915a9a8bf2aa04cba6915cda912f92915a8a9151ac300b502fe048915a544b15aa90c9149156a00f97c62ff6748bf51c8b6c827b56cc90ce921a6e0045f707bf2849094909c168452141210921212105280d780318411b031809180528292a452825092909250b4508dd087d0741221100ff 0x14437ec4383c7bc0f2bbc813bc7c38440f67fffd8000000001e4cef006ef000f000409ffff60003c000079bbfff04fffe3fef042aaa87d5579689859f62cbcc147a80ff0010bd11fbe111e20d03bbaaa04555ade2433d83ddf85dc0041a079c23fda21ffde5e73b55504aab43fdbe3efffff0000000000eeeaa811556efc4d4f6086fe08e800f781e6aef303ee2ffe11040a3dbf85dc0021c079c4623c102221ffa083ab000550000005a3e80003200000000279fffc3ffffffffe73b3ffe46001e439a8834013ebfecf00000f2dd3c3be5fd8260752799c8b2ef900bb5028757d87a7fff881e688f130480185f9cfcbc8767cc86f488fa1fdc43fc005f807565798c8fab871cb7c2fa1071007f310585e086569159877ffffd1bc45f487b19c22bfccbfc8412c00c003b337f82b80032b7a1ea1887ab3da680868001d2d3d7ec3ba000e8002e36ac596823cf4e09400172b408003b0005f7797d907ab781741087d47f8803d3fffffc004bc19be7be22c49813d1a49ca864219e (by decide +kernel)
theorem h14_143 : Good 17 9 P 7 14 t14_143 := growS level15 (certifyS [(84,0xdcba9876453210),(169,0xdcb9a876543210),(0xdc8721,0xcdba9786543120),(0xcb7632,0xdbca9867542310)] 2 b14_143_0)
abbrev t14_144 : Nat := 0x115008b0047003f003f202a1034083807c026c017402e801f003e00
abbrev c14_144 := certify 9 P 7 14 t14_144 hosts15
def b14_144_0 := c14_144 31 0x915c50915ce0915ce2915c3a9155909157309151ae915c4a912f92915cda9151ac9156a00f9682864700e0fba2fb09892109210559031b0318050e85092909250b31087d09a10341063100ff 0x43de003de00001e07f60000000000001fe835873eb0747c3044f2f7dc409dc63fc1e085bfffffffffa083fa833f600009ffe1a0428305cbf02e107c2bcf2be8d03f47be0e433f80e7f7f7287ff7879abe341011af0011103e1ffe00000065bbc854013ebfec000000f3fff87fffc00000e7cbdaf919c7b6c33785106ff7a0826bfcc2404517740017892687f057442fc84c453ffec2bc000e8ef117eb08e21fede0e40017de19a9c1ecc80c08821b304684b449197fa67189200ee0ff0127ccbd0cd647ca864219e (by decide +kernel)
theorem h14_144 : Good 17 9 P 7 14 t14_144 := growS level15 (certifyS [(169,0xdcb9a876543210),(0xdc874321,0xcdba9786534120),(0xb7c65140,0xd67a98bc103254),(0xcbd876543210,0x8bca9d67452301)] 2 b14_144_0)
abbrev t14_145 : Nat := 0x199014500c3003f003f30222824183807c02640264016800f003e00
abbrev c14_145 := certify 9 P 7 14 t14_145 hosts15
def b14_145_0 := c14_145 23 0x915cdc915b0cbd97fd93ff03614780fc631829182560d302810673047b086942670865440120d7082d01210211031f081d 0x3ffffc00001e0003bce341816bd278f76215b048b328fc932e7687a60d5e000da222a102e160043bd5e8a000853a1ed74c074a18ebc2f1609433425c003f00d7b80b1f7847104c552b11ca5f80af7ffd306a825846facb403540002300007c03683483f1f314c3e11c00210ffff0000117f87c80008a80004604e72a8ca3 (by decide +kernel)
theorem h14_145 : Good 17 9 P 7 14 t14_145 := growS level15 (certifyS [(67,0xdcba9876534210),(169,0xdcb9a876543210),(0xcb8721,0xdbca9786543120),(0xb8c7d650,0x678a9bcd043215)] 1 b14_145_0)
abbrev t14_146 : Nat := 0xcb014701c3003f003f18382834383007c007c0270016803e003e00
abbrev c14_146 := certify 9 P 7 14 t14_146 hosts15
def b14_146_0 := c14_146 28 0x915c748c88b88bef3a915c8091517c91568e9156ce91effcfec37c3fe47ba654ff035921393118150955a0bb2105087505cf08cd061f081d0241021100ff180d01c1 0x957ffffc3e83fc0010e820000005ef2f003fc5461496628547bc419666f699979ff683df0ef53b529e54fb8810077fff880011e69fc9559a44cbe1bbc66874cdbcc5074452339ff6dbe01087dda6227fffe1fa0420000007ba2f0f5c3912f4ee7b159b72f23e820dc1834000010011c22ee6ce20df24f20d6e58598608b232b78071245a5dc18feaf01f0115000000cc13ddc18a00011f22077a59a418f3e226639177778001c88888001dca864219d (by decide +kernel)
theorem h14_146 : Good 17 9 P 7 14 t14_146 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xdc8732,0xcdba9786542310),(0xd8c7b65140,0x876a9dcb103254)] 1 b14_146_0)
abbrev t14_147 : Nat := 0x24e014500c3003f2031103a083c383007c007c0258034802d001e00
abbrev c14_147 := certify 9 P 7 14 t14_147 hosts15
def b14_147_0 := c14_147 46 0x9023329028e49028c4902314902312fec3df0f64e730901e20614a0091da5491effc915128ff031f1f1211180d60d3800920db10c9c0c7200510c502c18161606b106908419065210109af483b20091039026101df099f105d0251013f023106190a1590e101c1 0xc1ef01ef0000f00f41ffff00000780000ef7c9b3e8837d4ac07d55811b217c51ae75036abae1545f0dfef443e385cfcaeb43ecde41fc1b27943b33a564fe7ffd80000000000f6ea9c8e536aaacfd3f9d6526657b88474e41a762bb7bd2c11134ffbf82d6c1ce53787907aa635bc449665fab060481e4d8860f8857e004d3c24b75082fb030d70450f0fff0dfac83aa415e1bbfa1a80103e03c090ef10fd211f788242f00104203f0edff0d43c35081047da7f8001edd9fe85f0000840001f502c4c33fd14788422b895c15fffc40318000006351db1067802672d50d0e43974b34c47e8d564a122eeee6661dca864219d (by decide +kernel)
theorem h14_147 : Good 17 9 P 7 14 t14_147 := growS level15 (certifyS [(84,0xdcba9876453210),(0xcb8721,0xdbca9786543120)] 1 b14_147_0)
abbrev t14_148 : Nat := 0x24f034502c3003f3830103a083c383007c007c0258034802d003c00
abbrev c14_148 := certify 9 P 7 14 t14_148 hosts15
def b14_148_0 := c14_148 13 0x91effcf6c3100960d360b3116509e7007701c1022102c10211005f 0xb245e36b1588eced41ea98d70b9dc9fed4c183d7d85d825ffffff00f45c60764a24ab44b4039fd9fe80022fcdb473211625ff201cb1c43e0d7c778418dc9f04e04693caca3 (by decide +kernel)
theorem h14_148 : Good 17 9 P 7 14 t14_148 := growS level15 (certifyS [(150,0xdcba6879543210),(84,0xdcba9876453210),(0xcb8721,0xdbca9786543120),(0xdab8c7956430,0xa78d5bc4960213)] 1 b14_148_0)
abbrev t14_149 : Nat := 0x258014500c3003f2027103a083c382007c02580258016800f001e00
abbrev c14_149 := certify 9 P 7 14 t14_149 hosts15
def b14_149_0 := c14_149 43 0x902780901dec901e226619e491da54fe83900d0c901e2064e7302eda38ff037d63d70f9f0f60d3a09710a9c09b1099108d028101e718e11069080910e508850177802140eb017b026101db20091215200581010619809f015f103d02310181 0x57ffa80000168001ef97618be5f113548a0da6b7273ff03dcc688741d3323951a68f9283b2e7494d7c37480d02c2ec8c333ffd54cf601bbfe600001c275447026099df1134242ffff000000000007984710c418bf17b61c2c552a540f780801003fa2649a03b2682c72ca268837fbb8419c63a461e8671ee86e0060fffff0006f026db0f31388a940e13eb786fc3901c7f7d02f000000bc362b5d3c47e6a49e21effbff219abe89831037f0063fa923bc8452b45bbc3b3c4659a1ea3b9a661dfb568f22117f383b81cf9efa0b6fc8b85a07fe017c00021f7c2966b22ca864219d (by decide +kernel)
theorem h14_149 : Good 17 9 P 7 14 t14_149 := growS level15 (certifyS [(67,0xdcba9876534210),(0xcb8721,0xdbca9786543120)] 1 b14_149_0)
abbrev t14_150 : Nat := 0x259014500c3003f2026103a083c382007c02580258016800f003c00
abbrev c14_150 := certify 9 P 7 14 t14_150 hosts15
def b14_150_0 := c14_150 28 0x902780901decfe83ff031f630d170211100d60d38021c09b109908e70181607310690881210101d72009080902a10967106502612005039f8105 0x3fffc000000f0003bbc00003fddffe2000898a798ca185f172dbc2a7363183225dadcda4ec49800423ffbe001abed1c20c11443c3fbc3feeeefff0fc00c1fba661cbe22800559dc2201c988ef886e81778c43c3552f5422083c80c8b9c452ca81433f2813a01efad2d0b400008c0081fd6e09063fb90e3e423800004e0cba8e46a3 (by decide +kernel)
theorem h14_150 : Good 17 9 P 7 14 t14_150 := growS level15 (certifyS [(67,0xdcba9876534210),(0xcb8721,0xdbca9786543120)] 1 b14_150_0)
abbrev t14_151 : Nat := 0x1b0014c00c3003f003f3003280c183026402640168016800f000f00
abbrev c14_151 := certify 9 P 7 14 t14_151 hosts15
def b14_151_0 := c14_151 9 0x915c74ff03db0f5fc3047318550141081d005f 0x1347ffc3f7fffc40011340a164551bfffe8a852a9d1743f6c18582c2b547137f41347fd9e5dc47000edf0211f78cb8437fda800620469bcaca3 (by decide +kernel)
theorem h14_151 : Good 17 9 P 7 14 t14_151 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xb8c7d6,0x678a9bcd543210),(0xcb873120,0xdbca9786541032),(0xdc765342,0xcdba9867325410)] 2 b14_151_0)
abbrev t14_152 : Nat := 0x30d008b0047003f203220321034083807c007c034402c801f003c00
abbrev c14_152 := certify 9 P 7 14 t14_152 hosts15
def b14_152_0 := c14_152 39 0x8ff5b891c27891c314f2eb919614f3cbd1df60ee72f0fb8e61fc91b81c8658ee9128b22aef83df6d038c0121011c410e3310113a275b135b078405140904c104490cf30c7b201120050189940cd70141013f02110c0900ff 0x19086832c21d5456021dfa5ffc03fe403a07f88ef80ff77ff7901fcdddd0c55aee14e4fb6424c23ef009cbc3f86d34dcd1b21bd2041b99f9dcc00456071fd0801887f7902d1fcb365a9952aa334140920639a334455c81f507e2c04113ec38cd0be1e1fffe1ffe2007d376edaaf36ac2053c2ff00f8087e450e48d50960000f8514a50d747e37437e9d7270dd7b184a65619983dffc2ae61eef2684ffc400000457c2ce61a909c316221f990f9007e7056f16f096fc100a5a07e018f00000007e15667867fa354cc44505f8201ac009e0098076fff908fd07d89d645ca864219e (by decide +kernel)
theorem h14_152 : Good 17 9 P 7 14 t14_152 := growS level15 (certifyS [(152,0xdcba8976543210),(84,0xdcba9876453210),(0xcb7632,0xdbca9867542310)] 1 b14_152_0)
abbrev t14_153 : Nat := 0x313008b0047003f202c202c1034083807c024c017400f803c003c00
abbrev c14_153 := certify 9 P 7 14 t14_153 hosts15
def b14_153_0 := c14_153 34 0x8ff47491c07491c24891b828f3b393bf91c212f0f365e70e9126ae6121b2e0fbc1bf100d6d03014110411b0f5b0b84058c0114111c8104910c7b200560310c9f0211015f01810c110f0f00ff 0x18b8875b311c4660021dffe1fffe23ffc007fa7bd03565aee0443eab085f9534a23f78816303fc445ff9e222832db7ffcf3e90800103d17843aee1b9e667d517cc465ecff4445428c08ad9bc4037664fe5fd133163106f127d1470511641643610c2b54bf8c04126c8034044bc472b78733fe50a475082e1cdc8002007e16fd82dfe21fe0022ad495419b2ab6c19fd5ac5a0f4ee962943f0d2b8b38c4be5e05c01edc68749811440d114d024dffc4019800a805e40150d1e62873cebf820a4511100033ca864219e (by decide +kernel)
theorem h14_153 : Good 17 9 P 7 14 t14_153 := growS level15 (certifyS [(152,0xdcba8976543210),(16,0xdcba9876543201),(0xcb7632,0xdbca9867542310)] 1 b14_153_0)
abbrev t14_154 : Nat := 0x315008b0047003f202a202a1034083807c024c017402c801f003c00
abbrev c14_154 := certify 9 P 7 14 t14_154 hosts15
def b14_154_0 := c14_154 32 0x8ff61491c20c91c23c91b81cf2ebf3ab910782912846e0fba2ef794378533c538c012f0301414d431c2110055b1384111409048904290c6f024102110121015f01810c0900ff 0x2e4802cdb0a3feb2f43bffc3fffc4047f7cfea80d03515bed3143fce03f95f26059fa79ce1e02a52f0da711fd0c809f55f680383887f0ab00054ecf1133e9bb76d577847d035e1441c01e820cc6816d088fd8d813c30000000498ab96783bf840ec808c29243a73872170f721ba697214397e3a6db0fff88000008affd300359e00db044300033feb0de0e127000000cff800000047000000bd4017200a810c9e6288fcfd0920a45ca864219e (by decide +kernel)
theorem h14_154 : Good 17 9 P 7 14 t14_154 := growS level15 (certifyS [(152,0xdcba8976543210),(0xb7c65140,0xd67a98bc103254)] 1 b14_154_0)
abbrev t14_155 : Nat := 0x31d008b0047003f202220221034083807c024c034402c801f003c00
abbrev c14_155 := certify 9 P 7 14 t14_155 hosts15
def b14_155_0 := c14_155 16 0xf2ebf38b6d038c01101110053b235b070467006f01410181003f040984150211 0x7c27000117b4004cfa6eddb571154b03538500007c472c760eeb803c037f7c0a403b002de3c0fe64b863e912ec0390ac0300244047e00affb0005f5c32241bfb0000b600008c0306ea8ca4 (by decide +kernel)
theorem h14_155 : Good 17 9 P 7 14 t14_155 := growS level15 (certifyS [(152,0xdcba8976543210),(0xcb7632,0xdbca9867542310),(0xb7c65140,0xd67a98bc103254)] 1 b14_155_0)
abbrev t14_156 : Nat := 0x333008b0047003f200c200c1034083824c024c017400f803c003c00
abbrev c14_156 := certify 9 P 7 14 t14_156 hosts15
def b14_156_0 := c14_156 13 0xf0f3f3335b0b1f038c012c43100528c3005f01410411840d0211 0x230aab666977dd223f93b76d5c6348479ee17fb3d1cd08a007807bf8404101131130435fc59dda092229c40440960001dbe12e20dfd80005b0000460508e6aca3 (by decide +kernel)
theorem h14_156 : Good 17 9 P 7 14 t14_156 := growS level15 (certifyS [(152,0xdcba8976543210),(84,0xdcba9876453210),(16,0xdcba9876543201),(0xcb7632,0xdbca9867542310),(0xb7c65140,0xd67a98bc103254)] 1 b14_156_0)
abbrev t14_157 : Nat := 0x1298214500c3003f2027103a2824183807c02540254016800f001e00
abbrev c14_157 := certify 9 P 7 14 t14_157 hosts15
def b14_157_0 := c14_157 46 0x4f482a7fea1efd93ff0381b76a7e63bf131f679f0f6aa310a1102960d38021a09ba097109504812181c1814005401102e702816073021110710811606b207b080922014267080540eb422f41212009817720050461016101a1031f82010409 0x2042ecf76a86687f2064a81d0b697d97f390ab9991fcccb99a62a8521eea9785a8bbf6621d643a1e268755670f0a1f3a94c1fdb38d1f0f44b8c38c3f197943f489200000067dc3e0a6f1dfd53e12c43c7d9c3fffdc10e1effff000d400c1f012027f7ff8007b528c6cc445e3bc40be91b8700eddf7da0cca1d5581cbf9821b03c070ecffd0dfddc1f180a809e1bc001aa000118e38559588f8c04d50e700108c001cb00c47db2e21a1e9a3bcc31cb886863ecbff81045159ef0bf9d301a1c80003e80004604e70a8ca3 (by decide +kernel)
theorem h14_157 : Good 17 9 P 7 14 t14_157 := growS level15 (certifyS [(67,0xdcba9876534210)] 1 b14_157_0)
abbrev t14_158 : Nat := 0x398014500c3003f202730222824183807c02440244016800f001e00
abbrev c14_158 := certify 9 P 7 14 t14_158 hosts15
def b14_158_0 := c14_158 22 0xfd936c535e030394f40f07a097c09b418126631061028108090805220104d740eb0121200920050211031f8201 0x4d9bc8a60655b7841c4e58c3f5308fff0fe10045e003358526996126f8008007a000e070e6c8588ae88a7826a19ac5077d3d7a4357e05a01af11000b598e7ba07a225f956e2396738f307fc314bbcc45e0000001ee7443431fe1f20002280003e04e7aa8ca3 (by decide +kernel)
theorem h14_158 : Good 17 9 P 7 14 t14_158 := growS level15 (certifyS [(67,0xdcba9876534210),(0xcb8721,0xdbca9786543120)] 1 b14_158_0)
abbrev t14_159 : Nat := 0x258014701c3003f20271838083c382007c02580258016801e001e00
abbrev c14_159 := certify 9 P 7 14 t14_159 hosts15
def b14_159_0 := c14_159 35 0x901d50fae38fb7a2915004fe837b6397031831076b073b10650805606f210101eb410520f3401101db84db20051035830f100d018184cf400d0281022181010211809f048180210421 0xf655e811416a96f0ff9617a792286e5de206ba44dbf51f99ccca0c00000000000000040dd4bc6674e4cd5da6162589916712ca6b2eb8e2494e90e907ff84025e7e03e01e8000005f9765805823eb4bf6198311f0b54473381c8737e5a508e0000843bbf639c471f067703be61fa261e800ee85feb43c38445000023018043edafff0e41fa26189ca4de19d7b704fffc802d400423f3df41680283f9fc0617a57f84e046b1a8ca3 (by decide +kernel)
theorem h14_159 : Good 17 9 P 7 14 t14_159 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201)] 1 b14_159_0)
abbrev t14_160 : Nat := 0x25c014701c3003f20231838083c382007c02580258034801e001e00
abbrev c14_160 := certify 9 P 7 14 t14_160 hosts15
def b14_160_0 := c14_160 32 0x8ee9d691da30901dfcf68ffe835f6397030f130d53103110151225106560cf802148e34101400528db0421210120f340110805066f01cf04810261051f021100df0181 0x22bc26cca569e510f68c43a7737f15db3507734457d4c0eeec0107da9d2535f0cd0333fde76dd3da462d064e161fed2ec312fd87f8007a42a837c712400fc0037768168873a23fa421fef10f006ef70b00b045e2000001eff3de15f1159aa00c1c9beba15edf01000f7fb08da188bfbffa17fcefe0b400010915ea06a88feac00bfc452134261aea9b110d5e98fba1cf9ffe0b600108f274482ff7e56c4922ca864219d (by decide +kernel)
theorem h14_160 : Good 17 9 P 7 14 t14_160 := growS level15 (certifyS [(67,0xdcba9876534210),(16,0xdcba9876543201)] 1 b14_160_0)
abbrev t14_161 : Nat := 0x255014c00c3003f202a1033083c382007c02580168034800f002d00
abbrev c14_161 := certify 9 P 7 14 t14_161 hosts15
def b14_161_0 := c14_161 33 0x9027a4901d5c901d92901d809027a0fe83ff035f470d33100d60e360d3804110c9c0ab9099200901e74857024108812101017b02311055200501af801502a1029140cf08090181 0x27ffd80000000001e5c2b4bee2f22fc6e7f28fcb09ef8a49c2902016601680018e71e57f5260c8d0f10d2e44f53cc650c2f82aede143c637f03f0e66cceb02687f8f804417ba3825822ffff000d4384b7c3700207dbe3bbda2080078186e041c1a2a23b50da120f54011941c978ff906e026d9bd59288a452d3a0e47e91574047fdffa16abb09031fda399e4229225ee0d5f03d00cff8004bfba5217b5281831fba2d44b22ca864219d (by decide +kernel)
theorem h14_161 : Good 17 9 P 7 14 t14_161 := growS level15 (certifyS [(0xcb873120,0xdbca9786541032)] 1 b14_161_0)
abbrev t14_162 : Nat := 0x294014c00c7003f202b10332828183007c0254016803c000f000f00
abbrev c14_162 := certify 9 P 7 14 t14_162 hosts15
def b14_162_0 := c14_162 25 0x9027a49028c4fec3ff037e531f0f07331031a0e310e104c1c0ab200580bb0405818f01410181032f102d101d41014021025f4011 0x4fffb000000001e1ef52c442eef0a5c0e10abe75ed3d1a62317de2444ccf4c3fca63220e04b46f000b011c004f9339bc288b00108404843f3f2c4120d10010ffbb8bb79c470f5f5f1f11ff07508488a3c876035b918cc33e52dd81a8000119f00f00d7988005bf40825fe3ff43300004204878caea3 (by decide +kernel)
theorem h14_162 : Good 17 9 P 7 14 t14_162 := growS level15 (certifyS [(16,0xdcba9876543201),(0xdc987643,0xcdba8967534210)] 1 b14_162_0)
abbrev t14_163 : Nat := 0x12b0214c00c3003f204f10b3290c1a3025402540168016800f000f00
abbrev c14_163 := certify 9 P 7 14 t14_163 hosts15
def b14_163_0 := c14_163 18 0xdf0f4f4a0eff03511758a52b10154ac31031a0730441013b04052005028f41010141005f4011 0x25a4bd73700098673fa95b438c8fff679941bee87e864f1331bc81481d978c7b07d183c2f40ff000f7d727958812c3e2200802489736850f60061088e52b2208ffc018003d6302000dfe360c0908b91e62c35ffe00168779f8439000320469b8aca3 (by decide +kernel)
theorem h14_163 : Good 17 9 P 7 14 t14_163 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(0xdc98765342,0xcdba8967325410)] 1 b14_163_0)
abbrev t14_164 : Nat := 0xa4401472183003f203b1838083c303807c007c007c034801e001e00
abbrev c14_164 := certify 9 P 7 14 t14_164 hosts15
def b14_164_0 := c14_164 20 0x91f0d4012e0c0395040f1302617ce0d3e0cb80db20f320054011092506cf180d01610421841f101d02118011 0x8dda3aaf332f145030f2d8425e00321b31c2d919eeeae8921fc21386eaed06e1b65fbcc23a887d05e36c0610e4488229a847096806ff892b6d85e87746a0a61bfecb04c391c3b02b000023000843d5fd4cda45aa864219e (by decide +kernel)
theorem h14_164 : Good 17 9 P 7 14 t14_164 := growS level15 (certifyS [(84,0xdcba9876453210),(67,0xdcba9876534210),(16,0xdcba9876543201),(0xcba976d2,0x2bc9a867543d10)] 2 b14_164_0)
abbrev t14_165 : Nat := 0x391014d00c3003f202e3022282c183007c02440168016800f003c00
abbrev c14_165 := certify 9 P 7 14 t14_165 hosts15
def b14_165_0 := c14_165 36 0xdb8ffb8bfec391e2a0ff0381aac07f431f33070710050c470457048160cba0e34011c0cb014124b30181017b0573107120f3053b80418137840181ab80bb081120058005021108090409 0xddfedffb8222437c81efe6c01552b400d50354013ffee84486f9078cfdf4aad32ceeee85b68c98da4a57cda942ad70eba5ec719f4ee1629b18bb812e7bffc0010c0006f77f08037a80ec2b2000eb0abed3ec499c200221e98f07ef87f383c0403d13506b0611ee00c9f588a36ac761b94b1e15d209800011fbcfd0b5a005aa1cac7cf50d507f614c00011b70a0290f4083ff78047ddea22a1e8fef7006ecde020c6458c4037fa41c01e2280003e08c50a6ea3 (by decide +kernel)
theorem h14_165 : Good 17 9 P 7 14 t14_165 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_165_0)
abbrev t14_166 : Nat := 0x1611214c00c3202e202e1033083c183007c021c0168116810f00290c
abbrev c14_166 := certify 9 P 7 14 t14_166 hosts15
def b14_166_0 := c14_166 116 0x5106344b9c7676220845abd0868a0251046091eb6c915b9c868bb291eb3646143a457a7481a82891da5676bbce6143c68c89d691f18a4b6b1a4612544baba44643b091ef382ac81446439e55e3106c0c3476ea005ad5f46b84268c89546c1a207c733cf3bf233f33bd335f0f8f3b873f9801c68185aba5a3a52bc111c41188510291221180556019581125dcd460c72249418121b7942285424f49094c81c81118913e477d075f4325a00cea01c809880d0889081dc285c4058245288508951b0d6860cbc04122c1056d80a045489144914015200de009819538092819203505bb25b3253b014166bce8a073807b0441803521010a3108b11831058101b5207b4031a03b0839040902358215a049 0x3d3ffffc7fbb0001e4aeb0016857e7ef94094949a498a8fa95641a6f4a3a897fdd43fa14c7c474b2fccafa27fffb23fd8c8307fcd0386491228896aef47d0000000000000003ed50244444381ffe8810de6ee4cb1110767b1f4e34f88b76eeee833b1d1addd3a44fe1ffb0843f88e8cdcc3c87d6800290dfff21f4987ffeb7883470ea3001ddfe5aa2a81a0705a2d5b23062341a0c0327ffd5a1ffd99ee8e772ba4488883897156f1f00e99a49f7d1d521c1fe2ccb740c70b88eaf7075a73d8acff31ef52d36f68111a3cd1c5f71dce3e9a5e3777788a6a7c418d53222db2ccd623df33e932d52dccce281049c0a2aed8845d90289ac6470442eb4cf66069fe7a362d788c855ef81866084087f9feab9540b101e4e1dee97690adb919b2c20a0010968a690aff4ca4c87bac77b383da4024003bb59bf26022ba99b1ac41296a0108825801de627053c6bf54c3d406f42b69a51063ded4017f56b82933b5e440fe29a5a6588a3efdd003d4ffd000de1803bfa900a74e0000020e4245c06fb3880a405300ad9a60a61ca961a85d1155fe09c020f8047001d86bbecd5114eeca40cf202ec0ce90000007a2c200fd223817d1141dea48151a2195eb82980033ea8599da23b3196901d99cb6e039b951731711c27435c87a09a5cc1baf4109400f400402bb151053905e0a5a6d8ffc3fd4c71ec3b0676428733901c9877334e3f07653aa46077d4bce574455cb7c643b4ed14bc1edd36ae3c114b003bcc4e0a4d7ea986a68b0056d026f76084682a0086138a97504393ae44e0ddefd00ae2fc65a1cebed210d5e6cb106b56f4b20e400010dee011e027c297f7109c439389f8473a39041a80a0452ca49b6a86439e (by decide +kernel)
theorem h14_166 : Good 17 9 P 7 14 t14_166 := growS level15 (certifyS [(169,0xdcb9a876543210),(50,0xdcba9876542310)] 1 b14_166_0)
abbrev t14_167 : Nat := 0x651014c00c3202e202e1033083c382007c02180168116810f00290c
abbrev c14_167 := certify 9 P 7 14 t14_167 hosts15
def b14_167_0 := c14_167 45 0x91506a91507091506e91ea288f831e91503afe87205e8e91da5691ee0491e9f2feb391ed7891507870ec183f33397760c78285424f59435a430889081d023508b1099142912009039108394819414f02410895019581012101a073044118310835a03b04091809 0x8000000000000001f6540078077baa001ecd5ffc3fc422b000fb2a000003bdd5000f67877e9830081a17a04daa21473e10800e2874a4c01cd410be6cf25e72fbb00ac1de748558897135e7f4f44283907f2436e429bcd4839a0e003fbf1fe487b530d10fa61822913e959ca1c0b1cf98fe814c170ae08df2115242c2038ed46efb61a2e14000070010c0c071d7224e5cfd240416803b8072db537bca2392df0903992d7a67911e000cbf4cc7cf84976bdaff222f000fa01dfeaf60e87f3829a443da5b54833f645193c22e9545f81db47dbba1de009d2b6d50392a93e607365eba9104517efe80732278f5077003084b04be0cc08b4206a50b4b90e40141f0e9c186109208f94b2ca3 (by decide +kernel)
theorem h14_167 : Good 17 9 P 7 14 t14_167 := growS level15 (certifyS [(169,0xdcb9a876543210),(50,0xdcba9876542310),(0xd7b6a392c150,0x716328db04a9c5)] 1 b14_167_0)
abbrev t14_168 : Nat := 0xb0c014520c3003f20333032083c183807c007c024c034800f001e00
abbrev c14_168 := certify 9 P 7 14 t14_168 hosts15
def b14_168_0 := c14_168 35 0x70dc149028e46fb99e6fa8887175d481b91a91f06891f0d4ff03bf1791bd9851091149100d718e341a29683345094005c0e360d3a00110c52005c0ab40eb200901c110690241462901610321811f0211 0x5945abff1539dce9a0cbdcaa7c3563154f10b2ee7d0737fd550cf73355ecf4100aaae3fe20dbff7c0441c188144fc3f9e121da0068303ff9fffc625e19e83817b369b8a45bbbc42c2eda61a1a4179d48175d8128745bd0eb48334c56be3945f4fa4e1f95950a0ef52dd8c1cb613829f9da496422e10e00c011793de7e4824872e572b44909fb5ee1e8780f086e1e1ffe1bf0fe020d7d9c1f6786843883fa7fd48045000842cf1050c4cc673037867801873fffd4000450533a58a89288c4ec0e7fc78006b80004605a8e6aca3 (by decide +kernel)
theorem h14_168 : Good 17 9 P 7 14 t14_168 := growS level15 (certifyS [(84,0xdcba9876453210),(0xdb97863120,0xbcda7698541032)] 1 b14_168_0)
abbrev t14_169 : Nat := 0xe0c014520c320332033103a083c183807c007c021c130820f041e08
abbrev c14_169 := certify 9 P 7 14 t14_169 hosts15
def b14_169_0 := c14_169 74 0x914bd691573c91572a8bf46c91f0f08f89ea70dc1460af8a915cda61495091f04091f05a91f0ee91f0e291f05891571c915c048c888060af9691ee7491f1906148b491e4f491f15c87491e76543cdf0b8171c3cbc20f718e3487c702e11a29485508c160631fdb8c04212121207320253cd321c15e337b134111023141210321204864092d221504c8a4290502d1180d2b452881e18019096980358861086581650a69017925454019403501e5192519392311 0x12ff2a085080271f5020010f07f7fefe01e52c31ef9303db164d0a0f3722a40095aad3f8002001fdffdf807954b0ec7475461dc3ed87573bc8c028334ff044d220bf002bec3fb367eef9610e28a9f48e10cba417181a27faaa2018e95f714a7be766221c1d67e5cf2ba800003bfd57c8f682159ddff9e09dd50609e75bbbe54eda7207b8bc4a2e558be9cfbc2613d7f63c90e3ba310b7b0584967308124f61cc3a51074be4297f43a68bc8fed1d78dafaa7a9765c6840ce152b32d8ecd520a166563393101f4769ece956eeb43e7119550bd52aa0f7b95c559e643b174ccda7f13b7f35a66c5111c63ddff420d3d25720f5b11c14ab8978839acc36e3622bf6936a1d8660cf40f4b44793e08ab52d4ed88650008003db53b50bc000c9509615e000748b47b50ec00000007a1e02460445885608620548ac0e4cfad330efcffb006b310ac10e5217d606a6480171e23e9f2d3fe117c7dfc787b3c9804076a7067878238285575788f10e0879445c087e01afeeffc31096ffa1111efdd7821cd864bc317e14e16be516c31e0d53100ffbff68037e2206de1ed99e3758114001780000003b7ed26d43bbe000001ec1c7f3d06497530ec59e (by decide +kernel)
theorem h14_169 : Good 17 9 P 7 14 t14_169 := growS level15 (certifyS [(169,0xdcb9a876543210),(84,0xdcba9876453210),(0xd6a594b3c28170,0x6235410da9bc87)] 1 b14_169_0)
abbrev t14_170 : Nat := 0xa4c014f2183003f20331830083c303007c007c0348034801e001e00
abbrev c14_170 := certify 9 P 7 14 t14_170 hosts15
def b14_170_0 := c14_170 16 0x81b948f8f3fac38197283d0345011005014124012005070f844f02410211005f401d 0xed4374cb78f7788e50faa17c4a3446f4c9e4722000dfe1da24010a9c03af2b2fc0b6db850022104f2d1623a7483d24625b386d7c1d8f80947908fe5306a0845f22c5287200c0fd728f006e7fd4043500032046918aca3 (by decide +kernel)
theorem h14_170 : Good 17 9 P 7 14 t14_170 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(16,0xdcba9876543201),(0xdb97863120,0xbcda7698541032)] 1 b14_170_0)
abbrev t14_171 : Nat := 0x1e10214c20c3202f202f1033083c183007c021c0168016800f000f00
abbrev c14_171 := certify 9 P 7 14 t14_171 hosts15
def b14_171_0 := c14_171 11 0xff037f4360d3088585330281018101410211005f081d 0xb3140eed5c99331081a8b3660fc365f367020e21e20e426a3b8422489ff84384496fc08862fb80186601f7cd0e4f4b0006a800360469b2aca3 (by decide +kernel)
theorem h14_171 : Good 17 9 P 7 14 t14_171 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xcb873120,0xdbca9786541032),(0xb8c7d564,0x578a9bc4d63210)] 1 b14_171_0)
abbrev t14_172 : Nat := 0x255014d00c3003f202a1032083c382007c02580168034800f003c00
abbrev c14_172 := certify 9 P 7 14 t14_172 hosts15
def b14_172_0 := c14_172 35 0x901e229027a4901d5c901d6291da54fe838c8954ff0330290d33103112190d2710250221070f100da0ab402110a9411120f3017b210101e70c57048104090441401520050291053741050181 0x386679bf4b52d2b6d067ffd80000000000f62bb7a09d15bf1f220471644adac0eeef3f448ec57112b786f0f9a164bfa4a428d352baa0c4db9c4cb54ef7d8b0b93f40442124f033f11212c00008dde1ba01ce87591807e000046421a201beeb0010d400008e7e7e1f508a0020f80910f13cf411fe38569d88bafb150c6c2d3601cd30cca107e039e0d5623a02611fe1004fffffc17959806198217cd0d465a2418f9f0e0b7e82d70308a00100a6323ca864219d (by decide +kernel)
theorem h14_172 : Good 17 9 P 7 14 t14_172 := growS level15 (certifyS [(0xdc9843,0xcdba8976534210)] 1 b14_172_0)
abbrev t14_173 : Nat := 0x256014d00c3003f20291032083c382007c02580168034802d001e00
abbrev c14_173 := certify 9 P 7 14 t14_173 hosts15
def b14_173_0 := c14_173 30 0x901d62901d60901dfe91da30fe83ff030d5310310d1b101502111229070f100d60cb40254011412120f30441210101e704810261040901d70537200541050181 0xdddc0001a3e22400fe555910c98f5436b2042df2ffe2f001df2e44a6ccf121b7860101217b3b6e9ec9b8a135f0a20cdfd58c4dde81e21a842f03c39de81e21a8004219fdc6001e907de0807e000046ff3f0fec450ef22a2711c433d6f03fde060061eee72aa3b114b5b050cea213801cd30cca107faa6bcc357b63ed873b7c3c04045c595a441ebc80b3039b2d330bfe75406988a00100a6323ca864219d (by decide +kernel)
theorem h14_173 : Good 17 9 P 7 14 t14_173 := growS level15 (certifyS [(0xdc984310,0xcdba8976534201)] 1 b14_173_0)
abbrev t14_174 : Nat := 0x2b1014d00c3003f204e10b2290c1a3025402540168016800f003c00
abbrev c14_174 := certify 9 P 7 14 t14_174 hosts15
def b14_174_0 := c14_174 18 0x9028e8ff03df0ffcf38ffc067ec30141a03b843b044105f32005103510f10409031f101d00ff 0xe84595f159e5d4cb90f14a7eb714bc33203f9727cc0fcffff78890e2fa0e56f9f11fef085451d47c36fd6810fc2a96131fb21371d92c5a88b3fbf00c79383a714fc0352ccee0bc0001f691890621b3c47a4238848bd1708e000047d081c51645ca864219e (by decide +kernel)
theorem h14_174 : Good 17 9 P 7 14 t14_174 := growS level15 (certifyS [(84,0xdcba9876453210),(50,0xdcba9876542310),(0xc9d810,0x89bacd76543201),(0xdc98765342,0xcdba8967325410)] 1 b14_174_0)
abbrev t14_175 : Nat := 0xb14014d20c3003f202b3022083c183007c024c0168034800f001e00
abbrev c14_175 := certify 9 P 7 14 t14_175 hosts15
def b14_175_0 := c14_175 30 0x9028c09027a4fec3ff0381b9bc7f4350290d530d331031100dc0cb24e324d320f32101200910a94121018101b702212005014102814025811f4015021100ff 0xffff00000000000eeabf10210fffe01f143989db42f3a907b4350f00045b443a4cbb9e648edc20fa41c7c87878556f13a11cef0cda6112e7852986a0000462210f38f127659657588b7d40044445fffffe01e8097fc9008f9c66c50e5f60414b50b22a0f49c01d40ed41a28207b7ea20035efb7c6073f902fbb845f9c8de4c22fa72fb0d41ffbd61cfde3ec19ff883e807847d1fd091645ca864219e (by decide +kernel)
theorem h14_175 : Good 17 9 P 7 14 t14_175 := growS level15 (certifyS [(0xdb97864120,0xbcda7698513042)] 1 b14_175_0)
abbrev t14_176 : Nat := 0x28d018b00c7003f203210343830083807c007c034402d001e003c00
abbrev c14_176 := certify 9 P 7 14 t14_176 hosts15
def b14_176_0 := c14_176 24 0x9007248ffbf6fdc3f8f38f95848ae368f0fbfce3ff030e3332210f130707100502410af322092205200d02fb01410121051f00ff 0x78021bfde04005dde87dccfa9bfb4456453e84840aaa09775556810000000000000003eda2753de3888b37481fffc00003cd432c3ebc7731ccc932ded141a65da2afdc27a4bf30e9748f6cc896097b9cc62385a0006008f0f83e6708600036530aee077e0adf2df1240c03c003fe0000001e87377c31e156bc882286c2687688fc2cd30c5139ff06bd0bec99645ca864219e (by decide +kernel)
theorem h14_176 : Good 17 9 P 7 14 t14_176 := growS level15 (certifyS [(84,0xdcba9876453210),(0xcb8632,0xdbca9678542310),(0xdc9821,0xcdba8976543120)] 2 b14_176_0)
abbrev t14_177 : Nat := 0x293018b0047003f202c10343024083807c0254016400f803c003c00
abbrev c14_177 := certify 9 P 7 14 t14_177 hosts15
def b14_177_0 := c14_177 31 0x9016a0fd93f9d3f0f391da5491e23491e408e0fb1d0f3d0b44051f031021066b121522e3420506bb20050481015f400d0441086f01210181031f041100ff100d0291 0x395cd19cfd326af2243d4d6022aad707221f49911214de1992f0fa001df2a9a4d75c2285ff0afe20560ea003e80013fffea801800feba879cbeb8f97daac3995936bd82586af60b41fe0018872b4ac508f965c60c583bf3e1c4769e532b0fd9863629a24ceb93b1041e1c01e0022f2e02000f7f4c3c0004707f3806200456748a18a2d69b0d7104e3fc3e18ee9f110d600008fa0fa99ac8bbbbc000e68888001cea864219d (by decide +kernel)
theorem h14_177 : Good 17 9 P 7 14 t14_177 := growS level15 (certifyS [(16,0xdcba9876543201),(0xdc9843,0xcdba8976534210)] 1 b14_177_0)
abbrev t14_178 : Nat := 0x299018b0047003f202610343024083807c0254034400f801e003c00
abbrev c14_178 := certify 9 P 7 14 t14_178 hosts15
def b14_178_0 := c14_178 27 0xf1dbf8f3fd93f9d3ff03e0fb7c633d2344210f0b100921010e23062b22631005022f02114221402542050481044101210141013f0411 0x1580897f8fd0886ffa1c455ffaab040c3ec40aa6b011556b87894fe0e75ed3d0d7237fbe25404084010d687e4a282485a442e0849000000621d5f6b6023800011b6a4158393deffc0011f60a70af6d3ef21cadd3503441e0af0f43b8000eb4343c3bc499ff2016b3cc01c041fe81fe0022d471aa19a0b5c3039fe31fd2f11e004f77fd086a04e70a8ca3 (by decide +kernel)
theorem h14_178 : Good 17 9 P 7 14 t14_178 := growS level15 (certifyS [(0xdc98b6524130,0xcd6a897b210543)] 1 b14_178_0)
abbrev t14_179 : Nat := 0x5450b0c10c3203a10333032083c283807c007c014c130820f042a08
abbrev c14_179 := certify 9 P 7 14 t14_179 hosts15
def b14_179_0 := c14_179 151 0x91f0405a084a91f07490232291b1be91bdc091b25a7a892449e17e9028d491bd328ac0e049e2207a873e8c5af09026ee5ed67a91f08091f0ee49d10a9146268c4a9a78119849df9878bc7478ab5e918a5e547e2891ee8e58d5608ac1a091f19078b6c28ff06e78838091ee9a8c590a7a891e91e4f4eaeb7a89c0887cba534b3e91df70904b82537e6e87491e8dd93840cdc051df55d78b298155724181d4a4c20f90095120f872097109650990453a412645ace33d173028192c0925293cd3941130c50e3cb828050abed8b60166011e130985bc1221340d3445fa01f1011b13230171411917055144210532451021980a259211823108c5e50107296541052d2d37053ac203310f76d0221502354f0f5f0b2404c08509a611223102e512c1065112510259551f11c105c1054903c1154160efe0dbc0f75bece0801d600530c92025a00583413149304d0a690361201d22490179116101e52519320d822510190619602982c531210a15 0x63087e0e704917a77ce7bc0f8c7db7433ea80f0924d761ad73dbb4e650e66d49a83db0a37a89bb1da418fe03909ee07fccc39e572d765738acffce7fff6e00000f10081dfbf393ffffe1e8fd4099000806f66f7f93dd2d9f35285487b39d5aab58c3e12c67f41ff430cb3400b7c8eebf5c00262860fdcf74f7efcc9a5e66333f9000705f6ff8fa39b6fe05214121cfee81ffffffffffe20007b964da974510e49a9fe86b9600fff61167742cd75342c02bfd5032076fe060ffad4d3fa0685bffeff6fa63dbf2d400000120c0798000000000000001fc40282618cff81ad40f40de4f53652dac1f7dee334e4139fe33cb67257ecb222bf61f6d00d599dd226e7020fbbdf7288690e6e420c91c3d0221127e53c953d6dbf77bbda18fea1f750da5ccaf7da066625d2003ffd80340b153203334d534def516f8296887ae72061f7cccf1a2d3b01ef5779c27e6e32a09ef4269c857bbbcc387f01f03ffddfffe007bc5fbc09b8cda2107b033f08800871334f28a5e6a1060037f5a0754e8d37e7bbb2907f9566698ec8cc9a6103fd0a13209fff1e83f95e64818b8079f39f455f1f08e5c9ddefe57922c83dddfffe6022d7511b20f5f8036d388b678f3d61047b084a0027b0bc13f13d105ffc00250023c4786b83db48322bc4320f0a1e0fc45005b110da0000007ad15102db4babc0dc0081f7619610720000001bc0f28f039930d7103bd800000725cc270c845de50b20df6ad190cc3954b70ed5bae14d49e429dcba1e0dc3cbc0ac0907060ed34274503f2fc8261ac0002199fd5943b06d51062d026fa60859732fcc10c21eea8988b9864e866ccdfa318863dc0001be00fffe1db8fd8608114d1f7c86b32e53f876725fd0c63d47aee208dfea001daf8dc293fff5833b61a5a1aff00015ba6319ae114be41386b2837d90e42b718e1c806810ac218020217ba5a600fec5fd7f0efa71c861cf002f7c80000e7a26c30008a320025076a040001b8009d0005f86eabdeb70e5ad388ef08a7fcfc43507507862f22000c607a5806a0fe9500e4f80b1007a67cf906688177c35232c490c11cff3fc03780b1c768003b79868533ff5401bd4614c317f6b00bf4ff9bbc08a5802a807617601a04238726965908ffffe80661fe601795fff300f7a7d822148a00108561dcdde0e444404837530ec419e (by decide +kernel)
theorem h14_179 : Good 17 9 P 7 14 t14_179 := growS level15 (certifyS [(84,0xdcba9876453210),(0xcb97863120,0xdbca7698541032)] 1 b14_179_0)
abbrev t14_180 : Nat := 0x5510b0c10c3202e10333022083c282c07c0228014c114c10f002a0c
abbrev c14_180 := certify 9 P 7 14 t14_180 hosts15
def b14_180_0 := c14_180 87 0x8c271e8fbc12918f148fc1c291efa6918ede8abe7c91c0708c588c888c8c7c5206bf3340cdc240d926c11182855247424f80454401520f9005504faca331112cd31091901122510ab9261251610157035343174323011009708503310351248e0c24279407070805030f05472105014f01810115e04140152495c0bf511c78718cc8c0cb60090295301583410271825181512119224502c102553485103584010cf38cb304093b7c9ca03b207b0809203504b5807b4031a073084111310235a049 0x40000000000000007f8000000000000001ff9ecddb4c356210cfbdef7eb6a52a601328511fd65550830aa648390539dd59b590a49fd739a4959c42179720c7eff07fff7ff99020c9b63fbbffc004477c2a7712778f88986830945d526947843d621cc185ebf7dc299bea0f80000007ad256d4df4324c3b185e1e53d81eb3f1fb039fc2042007dc09b3300043900007df8108e75f708708b947bd483d5c107c1a80000019c7bf09600000189cbb8719114453bfc1cde77bb707f792046fcc1a81bf9603f0045782ad6229a58874a83990c238810419a049d3e60a70826ff8fe0e59833b61ca000de35b215b23809c39800338e6c8564001d800330ad5c7d845cea800f0ff3fcdec372fbc0603b2c000001ebda1a15af4109600885d76ac39e518f0ac22ccb9fac396d4f0103bdd72f20dc000002f00236f047a03d1430003380033f1ae4e1bf1819ac39a8b4d70a22b15e3486e1c01d9977261afc1c029e013ef00e8c05400140adcf1b3d0ee5d4b70cc00010dee011800c0290a9c9c331011f62a093daf6085245b6a86439e (by decide +kernel)
theorem h14_180 : Good 17 9 P 7 14 t14_180 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_180_0)
abbrev t14_181 : Nat := 0x558030500c32027103a3022083c282407c02281228114c00f001c18
abbrev c14_181 := certify 9 P 7 14 t14_181 hosts15
def b14_181_0 := c14_181 36 0x90278091eaa6399928360b9868737c1b03fe781198be178f1f3281812102a12221fa0134d3902160250986dc300557030f670a21c09b200914f32101026125630181407b607301118061100910652065 0x877d8addde13a440a15e83d4bff284882d50af05f9284a89539d543905ffaaa8b4f155641f5a832a3ad7fad49f52be66e6940295cea643db4b86d5a805785236c465422d606de4888e63d203210610eff0cfeb581487ea67d71168a1a16b10f8971e707b27f8d4355aa857dc228ad4815ef47ed807ff44012a0238dd79dbc849247b88be11e008d6e7948b116971e906a4755b00e41d21fc1ce7fc015fa6e5dc391ee012941981584f0e186e7f900a7c5a3606a25adca111241627b08aa4 (by decide +kernel)
theorem h14_181 : Good 17 9 P 7 14 t14_181 := growS level15 (certifyS [(67,0xdcba9876534210),(0xcb978621,0xdbca7698543120)] 1 b14_181_0)
abbrev t14_182 : Nat := 0x554034c00c3202b10333023083c382007c02280148030830f040f04
abbrev c14_182 := certify 9 P 7 14 t14_182 hosts15
def b14_182_0 := c14_182 38 0x91e9c891b698731ff873532891ed8491e9c2fa8fdf0fdb8f481121013c432d233d0315631d230c051c130d1324534411047304810415a0e340212015040d01f32405315350910841019508154101c02f0221 0x8001e03de00043bc817ce2a7cfcda5e20021fffffffa000006007f84f2e275cc4b6ede42a335ddcea868a84441acdad21e0cf855cd41faac155592bc02acfe1aaec891528882cc8584107ec612410f1dc2ef30220d4d2ed71e88a0518001023af41094720142f8473e8412f8a0b00d7febd19e20a4440bc390effff073c74c25ebfbf41a9000750006ddd933b1224801188b20528832dd0702445774d190729e4d1507660ce160765cb1a81bd13ee601dfcf7052e11447b5e01c86167788c490e3e1d01e80303e0789acaea3 (by decide +kernel)
theorem h14_182 : Good 17 9 P 7 14 t14_182 := growS level15 (certifyS [(16,0xdcba9876543201),(0xdca943,0xcdb9a876534210)] 1 b14_182_0)
abbrev t14_183 : Nat := 0x591034c00c3202e10333022282c183007c0224c149114910f002a0c
abbrev c14_183 := certify 9 P 7 14 t14_183 hosts15
def b14_183_0 := c14_183 139 0x91da5891eb6c6132b26143c685571891da565417a4918f80915c706132c491eb365066da901e2291409891df6891f07e6099046132c291f07c91da225100948ae3c27c53388c8a7858d56090401e5f65785f768c5f768e828b748749305e42f63b73c288877e88881e8aeea88921d4875494e0ef60ffe0fb76c78045a1ab89aba8ab41114811c4119019861181518851a01572cb904990c12999a84231b005450118c190514c41115130155f436a015109253988d8412805101d3e332a410ac5180e43300ab9243d0394010941a6010a510855db012301b1018a05980518091851121118158a1902712151cb0983412281130f2432f89205080d4905c30510c78c034f025590150a1550d1405554cf24853c214521bb09bb28bb685794a43385338231048104098035200908890a392533103122310181087101714035203582150235a501 0x2006f417490a4cd5207f90be8b6f5b32b1ee1acd3d5629166e77e0e8558da29088b483281879b0073b997f42d9c616fb2cd9704ee32db9101c544714f7f8a00a028701bf47d193a10ef8cd380f9025fb7c68086422b93feedb9f9bc6c0018792fec8fc07377140283166e1bde7e213ecf2da45a9ec7e62a9cf684197ffe7f65409e4f8eb65851079bd840ce2e44a535f48638fe375d5f991ede7e8f7246a8fdef485943b8005fff792200de798bd57dd73b5aa5e9026069a9769cf773780efffefffff2e0141ffa7e5d5a21bce20ff4d9fd5dc58e327d3fbd2d3718d6cf26879bfbc6445a5bfffc7b71cc3a6ac0fc850103e0d2614f205e635d060003ffffffdfffe7d3d204778bc28d0b9030a673b232520844a05964b0f8f08dd859effff88caa003f887ccc00150a0de51af6cdd20e0f68566fc1694784873fd5c26f9dd80a232bda0010958e38270fa058f0ff7824b7188bd9aef5a1f8eff84fe4bd0a78d7ea207a815e056038003bc3181000862adc530c502bc0af5fa8818d5010dfe11769a7f81ced6d2c3125fa1721eadcd779c410a095d60ff011e20ceedef84410e7ff07a010d23f94e708a36e5aa077fefc100e521d5bc1ca8c26761d9dfb52039587fdf43b22ea5ea0822685b8e0871a2d11077990e09d886fb76950e484896b0ecf882818a8b10969006c00f800c02b8a6b09c0bf9c30ef004d47dd9883f0247b5872a875850e4fea005ad00674d8a6b0eec33b1282095ffa001de000dcffd508395a6c6462228d57c4707fee580b68451206a93883059b6c8776a0b902105a04fd303a000047cbcf250e71bd90af637c9c37c86e42b800ad6e11a851146fb9300efefdfed808a58028003d13432afb11e9000000ec67b6b837b1c1fe0a228eff84fe4bd0a5ad4a00cf80f7d904380263f8613f713429040009c3e37221cc56ee186f6ee52066aaf9d90e400008dd00f0ac7f6214ee1c9386ea09c0a7ffe0001c80003e1983f141125002be665000645b730c659e (by decide +kernel)
theorem h14_183 : Good 17 9 P 7 14 t14_183 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_183_0)
abbrev t14_184 : Nat := 0x253014b00c7003f202c10340838382007c0258016800f003c003c00
abbrev c14_184 := certify 9 P 7 14 t14_184 hosts15
def b14_184_0 := c14_184 23 0x901d50f0f3fce3fe838c896aff03e0fb071b101581f321116031210501db200d02810221061f031f00df0f0f100d0181 0x1b0ff78ff7800000021de0110000000000040800000000000000081a80a2b6db0b486874289373899729dee41e15505055010c2019768a89a1bca17e1fb70d1d8e049800005234ae4a1b8a710f1441d6c7364422895e1a6608e22e120c7ff8785b7a838035fff200bf3f8482fe75ce2492280000001d88888001dca864219d (by decide +kernel)
theorem h14_184 : Good 17 9 P 7 14 t14_184 := growS level15 (certifyS [(16,0xdcba9876543201),(0xdc9843,0xcdba8976534210),(0xcb8732,0xdbca9786542310)] 2 b14_184_0)
abbrev t14_185 : Nat := 0x25c014b00c7003f202310340838382007c0258034802d001e001e00
abbrev c14_185 := certify 9 P 7 14 t14_185 hosts15
def b14_185_0 := c14_185 29 0x901d96901d9060c0d8f8f3fce3f68ffe838f958297030f130d6321010d2b10311015097300fb21050805024102218141061f80110481031f00df910d0181 0x1037ab4f1b1dfba5342af680956ec5d4d3bd0e063767493a2a9d1107df2ffe2f001f2de3fbfbc7fb8c000bbbcff0000000000000003fc030323f0cdc00deda6870d037e8a782c387587f8008e6750718e23c0002176e8e8873888f0bc3d0777ff1082de20bf1e1249fc140cc4c4cd5e208010868808ff883c00045ffffe168e11f10d508eef0cc0001f804423f8f0f0bf3f8482fe93ce24922ea888001dca864219d (by decide +kernel)
theorem h14_185 : Good 17 9 P 7 14 t14_185 := growS level15 (certifyS [(16,0xdcba9876543201),(0xcb8732,0xdbca9786542310)] 1 b14_185_0)
abbrev t14_186 : Nat := 0x64c014b00c72033203310340838383007c007c0308029001e001e00
abbrev c14_186 := certify 9 P 7 14 t14_186 hosts15
def b14_186_0 := c14_186 19 0x915134fec3e6cf22019e0f0f0307072101093301370141c0d31805022102418101061f8011080d 0x143fbfe21dfffe1e283457887fce011320021c95041d66af3443eb0a18d20f4f12458de39e4470e10e1697fbc93c88e95ffa001f870870b50003b827f03f4459faf9f59893fe7488484587f444333c23e01aa11dde1980003e000046050728cea3 (by decide +kernel)
theorem h14_186 : Good 17 9 P 7 14 t14_186 := growS level15 (certifyS [(84,0xdcba9876453210),(16,0xdcba9876543201),(169,0xdcb9a876543210),(0xcb8732,0xdbca9786542310)] 1 b14_186_0)
abbrev t14_187 : Nat := 0x47064c01c310331033083c083c383007c007c0118331802e082e08
abbrev c14_187 := certify 9 P 7 14 t14_187 hosts15
def b14_187_0 := c14_187 32 0x91df508bf50e915c2c91f0409156468a27bc7bbd3e7654a891f1848bf508253ce4e6cbf8c3a063210120732025bb132211710a3c180d0a6108c1076102310965002d60d38011036507cf01c1 0x25020341dcefc3ca443ae0d4bf77170391e419d478aa10c24dd44a173177bc032357738d25e4ca25df5da59f6becddd59addc29950a877e88444033f941061198e71545f1994d075d0a89331312ef47d12819126594cf0010365cb90a6d9292529850edfdefe11d021ffc0024a4b57b50f4a84b0af0003a527724b845bfffc003ba8008007253a8a84823bf3eb14041da2000c3b780b6cf6228a25c64c88eb2ed20b223c551b12c117adf1d86a007a0cacbd508ef26e25a2124016a1687a0d8904aea3 (by decide +kernel)
theorem h14_187 : Good 17 9 P 7 14 t14_187 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(84,0xdcba9876453210),(0xc6a594b3d28170,0x2635410ca9bd87)] 1 b14_187_0)
abbrev t14_188 : Nat := 0x57064c01c310331033083c083c382007c02780118331802e082e08
abbrev c14_188 := certify 9 P 7 14 t14_188 hosts15
def b14_188_0 := c14_188 60 0x91d99e8bf3287bab9a915b1e91409c9151a091516a91519a91e9ec511364915b187654ba91a65c81a76e8f8dcc81b7e015042afea391f18491e9e691f17e5089061b5f48a16a816885b8e3c0614861bb130a1d5e0f58014661c105023108651b0d3860d3103d502a85c2a5084d08c10265217308a506df4011029120f374414f0181402d180d082d06812090e0288d0611 0x945d0bddcb2f37ce41e5f8338cbfda016cfe5bff9d9a03c06847d8c971f5cf5cb52cd0237de001c200008048564bd4a016479f2c7bc40ed78ffffe130c429b7f5e434ddb9893dfb80002bc4447cde28c9505e0911aac205a8025a1f557d5e1ed9c7f493bf45602f10a5da133803c27ecc7d805632db4e3dab29ff1f35ab9963258a840c32caf91422bafccfedb537fdbced449c65dcbdf764385a447f9157ceeddb4ffcef42d1feef340cf10f079f243e62aab4f5a29fdc2e70e770c820a8c0c5cd1e621149c69a79c471c454eb011ec787f5c3f0100f00dfa3a41a1c9b1c0321114eeb30eec47c852ceae22fbc73c86ed302300761be4eeee23c8f1c521dacbb482c88f191d945c454a00ea55cd0b6f5be99820ff6f70a1dd9c697af117db35061c90b67da841aba1ac7a22877af90390d721a5f0920000000e51bbd220ec0f2d686afc88464015001009c1fb60188003005e5bf0201bfb8a0419a2b4e619e8732d86e05890caea3 (by decide +kernel)
theorem h14_188 : Good 17 9 P 7 14 t14_188 := growS level15 (certifyS [(169,0xdcb9a876543210),(135,0xdcba9786543210),(16,0xdcba9876543201),(0xdcb543a190,0xcd510876b342a9)] 1 b14_188_0)
abbrev t14_189 : Nat := 0x94064c01c310331033083c2828183007c02740118331030e0c0e0c
abbrev c14_189 := certify 9 P 7 14 t14_189 hosts15
def b14_189_0 := c14_189 41 0x309c0291eb3c1fa0d42f9bf41f6f761f6f781da22662ff7af3c4cb46c7b8e3404b50a0b31e339e2339132401b813188182018d03042185070f0304110707410118050c858041430f210d01810141830f080dc20f0281022d801d 0x19254d54c10cd3caa83204aa0ea54a2494442c8d4fbcff09d0d52813fc43fffc3fffc0102e5a254fc3db519c3f8569938096295eaa81ad16922226cc756642b0e45dddde439b9a41b9ef2e5133a349e2e177fa50887b0eff7ff84568000001e8043005e6fc85f08454a00ec2abd031560af6fbff43980304215760b1c127f3c6bc87ac001d0cb0e16b2f1ef21dc00074324385a00065ffeffb010e3c2f930eef420f71012c32c37837741327da052bd7c2521fc3c83b400023f400ee00401581b5d021d80000006e058fac8aa3 (by decide +kernel)
theorem h14_189 : Good 17 9 P 7 14 t14_189 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201)] 1 b14_189_0)
abbrev t14_190 : Nat := 0x95064c01c310331033083c2828183007c02740118331020e0c2e08
abbrev c14_190 := certify 9 P 7 14 t14_190 hosts15
def b14_190_0 := c14_190 131 0x91556c913a38912f741fa0d4913486810268300640309fd06148ba91eefc8113fc2fd8b081030a309c046143a891f040913a3691291091eb3e91eb3c914b181fa2842fd8b69156468f6ce63068c2306cbe91da1a91df2c91ce48914a081f6f721f6f781da22691de1a8d0bec2b39c03005da9155026143988f622260dd5446439e55e3345c7538e0ef62df62f746dfc6cb51a538b8e358214861404b507056183b7c90a0b340312181a141c81182011e339e239e1322014051a4b90339132401b813581199130411188117330b810d818941290908290819180d0825880506210ca18c611a6108c15e0f1c418425326f48870b41014c8905a901c7b8071705411941023901595809481503c118450945214529414a91a02581e92039036501e58051819102a10b6107cf45cf8045818520f5fc0199005e5a801da111 0xb1a3ec8b85ac290e818298acb49296ac93e86bb1bf31497c60eeddc46275421b0f9e6c019990957920ceb8ee0ac619b1cef8a04cf3ee468b8a7fc1ec000000000780000fb1650013fb271e61e50e640ed667cb4714082a16ba1466c294799f121af4ee1e407300077aa59955176942e1432aa427634b99f761e0023fbb2c6277f1f06c15a85c248f29ad993020083da23fdf6c6e6d8bf8d97881226f446d5f176929fc7020430c34190c3a0ec0005a003f8f138959111f17287bb27948adf06ebe90e89dc5283a9bdd88578b40ebf8012e198ceecee502ffd7bfe04201e4f1a3bbd160c0a2c7f7fe90f0f68f17de93fffa1967bff1ee489556700cf6a507f46ae840e798e70e7b0ebeeac1404efd55036fb0f87f608778020463bd8061feedcb120cde7fffb0001821cd39e1ee7f916585590aabde1a49ba946c4204ba61f42d0db0f388da21a7647e22a24ff947cd263ee8e1a3b8d72eef7137ce6148121ff800aa93370cc83b834801b6457c77903ba94ba7dca443583fe4a0c3a75463cd4effd7b97083d56aba8873b742aee107a52eedec47a4000001ed2bfdffe1140000001cb4b4bf4399b4b40c3bf915e16d944212c00e80118013fc2012f0b4b850f4351513088b2195a60769401d5ebe12abed54313c1402b2c0af5a075582bdbeffd0e400010f58076004ce04d1e6541c20ff8bb50411500eb0ad7f8a85b005980c44fb40ad7af84a01000a6a2a885ae6bc257cffc0008200980178000005f8328817ea2317c1db474f89d11500000007b780480076cbc23c877bedb8560044ecc230310c8013ec1cae9c55301143e5b85a8015cfff98073fdfe201bfef009461fff9010fff880387ace89188763abfb00e6002014d9121f88116ccf2760ec003fff4047fc3ee120ff707277088a000010076dd0f3b83dde73610debdcb65e88a53b1cb0e7589c6a1cc378438390af20f890929685f0660000001b87807786e407f8887636f688351caf052465c40877d435004a45b752c659e (by decide +kernel)
theorem h14_190 : Good 17 9 P 7 14 t14_190 := growS level15 (certifyS [(169,0xdcb9a876543210)] 1 b14_190_0)
abbrev t14_191 : Nat := 0xd4064c01c310331033083c2828382007c02700118331030e0c0e0c
abbrev c14_191 := certify 9 P 7 14 t14_191 hosts15
def b14_191_0 := c14_191 128 0x7bab9a91ea0a2fda64300bc02aa4007c44ac30742a6c0cdc1fd5c41a6e04819b8c819b8a91d8fa1fa28491c8085be3746c0af681aabc91e29c30a3a030a39a91b7728c5564614b3481a6ccfcaf60b38a91a6fc2b3baa206bbe912ed491d8d88195da91956adf0b9f0f1f73e0dfe0ef03ff48a1c2cb46cbc68bc4cbc64b6025220524054905488548454225412544254115b8e35821404b50a0b34031629123019e33bd13bb133f23260124112421710a3c2941082d4e210c618431a81548510c5108c182014c1144510471046518051b1f06310661045518414721001d4c410e250c1548150a950855429528a520350235601519f32173222102a10a61883582cf06cf868f84cf018120d148450f8101414f402d280d0481054f8041022d202d042d4541 0x1814b8000781389f1fe3fac02cc100531e7f255c1092d76a85ac83797e2450d9f81f0342ed421a9fb0b578b1f410bcaa453cb5a6520e07890e6157bff91edd03c8a0b7f02fc0fad34225d4dd30a31e4956aedd77538b727fc43f844a5ef5865e8319ec6ec46ab14811fda90bbfde1943b41edc1a1fe1be9fe58ea9f89800010003e92044d04628e8d62b5950a9bfffe5877c001c48877ff3ff778cbcfa5cb775072af6b167d0bcbb7807bf8bf81033d21893eded2e663fac9733068248c556814ebd00b810e8bdc3e9afb966d10c7dbac41d403ffef21b8400ef95d2abddfaccb41e5ed8c21175363a607f15a8661bc493d787b0077fff78007ff9dfa7c8fe18fff1e8ea066f52f515e6d356855419ffeca1e04007b1346cf2f2fe8811083986ad9725cf807dbe807fd806ff2ebcee1f92f1af107e95ab42dd010a021ef4868eb108e62da0b58864afe0a43803ab5fc25e005e098f1287b19df0e0e601da14f017005e9f4213af5f095cfd330ce01c014d037ad0905b0bff3ff44500000007250000003d008600bc008ba0f8700f7800de01c85111842115969f8188018015c1ef80b58656981ccc2d6f039eb36a168814c961d94cd8fa408f1710110e58d1ab0e20fe2a5219fc5418c0f7ca85b0cd5f17180ec30fc0ad6c41f4e85933a22d3d23121da802fe35e45c3dff70052faf7d40086652250a44591be5c03bd78f70bffde014e5e3aa4397ff802b01375387376f23321ffa15247c41000009e04c47c375ffc000ded6cd886b5ffa4c0e7cf8bfa50470e00e001efd828bef1153bbafc0ee9b06ab688b5000700e7004f5ffe401cc24c30c39fb4f9e87213ccfe1412495fc148700756bf84bfa5088669f0025e0680003e7c8846014013a6ebaf0398258c50df7130a01cdf4011c79f610d680f813dcf5c91e4590ec8219e (by decide +kernel)
theorem h14_191 : Good 17 9 P 7 14 t14_191 := growS level15 (certifyS [(169,0xdcb9a876543210),(16,0xdcba9876543201)] 1 b14_191_0)
abbrev t14_192 : Nat := 0xd5064c01c310331033083c2828382007c02700118331020e0c2e08
abbrev c14_192 := certify 9 P 7 14 t14_192 hosts15
def b14_192_0 := c14_192 128 0x7bab9a915b1e912ed4912f748bf32891b81291ea0c6148ba8be41891edd87c44ac91e9ec6c0cdc6c0cd6915094819b8891d8d8fcab91edec91d8f68c87c85be37491bc0091e28881b7dc6c0af681a6cc8f8dcc614b3460b38a8f6222df0be0efc6cb44a951a53843294111b8e3c0613b7c90a0b34031a1419e33bd133f23bb238211830126012411a2010ac5184073d08941a815485108c15e0f1594849805084906310441184106290717001918090a2949416a0982c10c154805434703811065940a85084506810056d442916121210504ec4c016178002f300373230129410435098541810c2522892189826981e9002b3002d722050225412501a56015103d1400df200d002d19f30c0ba00ad958217381512221202508a50a613885450f8105414f054f444f80450041e0 0x41e1e43bc01e43bc7fdf84109f8b1bcaa5031ecfc0a27d5740e6af3462dfae848a0f6f025440cb4f39703ffa8a7ffb62094450fe8023ffff83bbfe07dbf29f7237bea21c3ea206b046e41136f2215feb003a146b4c93cbdb4aa804c33c5f1f484ffff7fe1ffcfe40b170621d0deb0bfb41bf140ad2d426b6d6814360ea7ab5f136e10242d8dd88d5638023fbd27fff432cf7fe3d81e002505ef9a0008126bf6c46ab14799df050002f0817871cfe987ff738e6fe89edd00e000ded0e82e40c693b8a28f96bd4641a3fd442ab0378226814449fef73c461f87b277d804038ed8919fe0158cb8f18f6aaa7f17a28cd9d9c233c50295dd2f122511585107019a43998bfbbf43fde76b87411831c90e165ffec0c208db308df0497083fdc3bd77c0243b5e69a61af1000000f6180559588a0201e01ba4efe100f4b003a0047f3804a51c464c84565a7e06203f7017ceaf42981e4fe1aef4b1031c32b4c0de616b781cfbff400d544cf40cffe1b021c944dd2c988e0208254086af8b8c0762356856990b267445e0000003bbc3c1540433d9e391022c071110d42efce18e7ffcc0397e18d80dc0f22c06b40155ffbd00dc0181f17ae361a88604c4021b8fd4b00f448fe7b87afc6e921bf37074802b33cf0a57ec90037b5b3621aafe804ff3ff0a6b54cfa1cb50616d21141581cd420e4000003956a8d21a9412e15d20076008a33c0983937084a0df07c401c3f3e0023cb79a0bde18e6db88a00799d8f64f08e2d8bcc35ee54ade1ee79f096000108000097fff8006b79d18435aea3cd873bff40035e005e008800569386aee88b4b47b50e4b04b0ac3803a007c0098006015867ad103926d11bc3b1b65fae011fe704a9f08a0000f9f2211faf40e21ddf2011801ed3b0856090d9ceaa3 (by decide +kernel)
theorem h14_192 : Good 17 9 P 7 14 t14_192 := growS level15 (certifyS [(169,0xdcb9a876543210)] 1 b14_192_0)
abbrev t14_193 : Nat := 0x290064c01c310333023083c282c183007c02540118311830e0c0e0c
abbrev c14_193 := certify 9 P 7 14 t14_193 hosts15
def b14_193_0 := c14_193 55 0x19073830a3c41ad478914abc3072682b3bce30a3be0a9ac26aff1905521f7f5808582e68680acc1c60439a5ca8f885bfc0ff46cbc4cb6015220524053085200dac01665ca035f8d42501a30106118a017e018c1197030c151415203518f304318231804184cf519a78c10f430f210d01810141830fc20f0281003d041d021d 0x40bee3f686d9bd8d6874858fad39de8d04d02dc694620116c668f69c004f826914196e85e8d5e8e2c76c1cd88301f0e657a000a598832762690d3973026502157ae993ebad966906dadf3b81f1d1980205b91452b550f110776c91c6a4977fdd9a83f23674506575972503dc0973be7b777943fb9d31d52011bb193dad8708a22f55e692216962874ed2569c25ec0bffe0008a43eaaecb125af784b04c80183d8cef8687300ed0a523a4e4b08a1bffac03d7c30088022b37d42bc41516212d800db58f615ffef4ed041ac760b6a11fbc83c86bbc024003d67be3003bcc921383b4cc43bc4438451fbb8093b1da3bd023828a28c3910d72e0721a4550841247d73706be79400665827e941d741327da052bd7c2521fc3c83b7e8023c00802b7ca6ba07213e07e0e404784a058fac8aa3 (by decide +kernel)
theorem h14_193 : Good 17 9 P 7 14 t14_193 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(0xcba8973120,0xdbc87a96541032)] 1 b14_193_0)
abbrev t14_194 : Nat := 0x295064c01c310333022083c2828183007c02540118331020e0c2c08
abbrev c14_194 := certify 9 P 7 14 t14_194 hosts15
def b14_194_0 := c14_194 39 0x8b282a91ef308b5a04f4ebf5ab9139b091e2888d0bec7c51f4e0efc6cb51a538c0151a170a291d132201210109735f0b8a011429171382110621820504110141044103810a4f0a8100190147f4200d02d728850f13748185 0x5d13ee22ae0a99ac3a29ee8a84d8bba40c491e5b196e40358ff88f7f7e0200002152185e1b0e1c88b1d0affec82279d9886f90744f352a8386aa18c853671ccf8c80326b953016ce0fb8c1f661c6d9846f824d2000000f7deda8107a9085535f12711ca40ced37a3107bb55d32a1078930306bbffda01ba65cb14f11400000037b734cf10ffcb94e0308a0000fc01c21de03f043b619bec4043dd6a188725260f0c6008b343db039200ac0116c21e6d9893bbe51621f83d97c21defff2806f6e38976c450ebf906f89218cb09aea3 (by decide +kernel)
theorem h14_194 : Good 17 9 P 7 14 t14_194 := growS level15 (certifyS [(0xcba8973120,0xdbc87a96541032)] 1 b14_194_0)
abbrev t14_195 : Nat := 0x2d1064c01c310333022083c282c382007c02500118311830e0c2c0c
abbrev c14_195 := certify 9 P 7 14 t14_195 hosts15
def b14_195_0 := c14_195 63 0x7baaf890a5948b5a1690b6a87bbc0c7c44ac8b5a289159ec8bf20891f1c67f35288ffb668b5476f4bb8ec7e0c0ffa209f601200db8a3481121156e0123010441041500353241061128950f0b0219074b41010f4312514607070710050a47220503470215024f0281688588f398b390f301810ddd60313381012173117380410231450f414f401d054f0809444f 0x400a8ef32bff5d7240839239889b786ac0fed800870eff80ef33fe6c2c774dc389a4ba14406d8d19bc396647f8189a17469a0ae1083506380fa000e5d02832001bc0003ffe5e083c835cfe216ad5d950296d621a58a2d943d060533ab049dac42f906824457f62998002285b2c7fd3691f40079024bee1b80beb1956a059e2988c82fc2bd230a3d8058771269b99bc910d8c60bc010c3d717d220f1bca940f621e7f86b557da676239cfccac87f0044651af41ce90f6886f3d6a72a1fe383c1787f9fff1707773dcdeca23b814015c8a03f0d400010af210978010801cb878e91421b9f0a158000def3f0c03980032fcd00a60003a91e58564001d7db60d0009374ae8604450d5b02b96fe12fe582219c7a009781a0000fbec421ae3014c3b3f00230200421846901e125f9108c014014fab3fa21da00011fc803e0918ebcca3 (by decide +kernel)
theorem h14_195 : Good 17 9 P 7 14 t14_195 := growS level15 (certifyS [(50,0xdcba9876542310)] 1 b14_195_0)
abbrev t14_196 : Nat := 0x1a90244c214310332023083c202c183007c02540118311830e0c0e0c
abbrev c14_196 := certify 9 P 7 14 t14_196 hosts15
def b14_196_0 := c14_196 49 0x91df7290abe8909ae48a9f7a91f08291f08891ce6070c9f48a9ed86b50488a9f742ea52a70c9ee66093a85bf2761f84e43268168c30c17dc228512c122150a74f006115e0f74011441340514850c450e810541035d0a150a85a9b302b1037145cf8221d8049d20f5fc304d01c103810581017d06c1 0x20000000000000007dbb5d62a8d6bc41f1fe4c9c5c71383006120e02a86ee425aa339ec91b80e5b08507ee7f2d76908e657ecf04a1f70966ee1a0210ee20ed050064520b784c7f0abd4e70daf4003142f532cfd469195688814c18360e3bfa6269022150587f08fb000043dbc66e92c13c6b1081551eb9d2dca1abaf0261c71962125a00c866c70b4ac91f4dc472d35616eee75d43919a2c2b669b98072b04c1340456f7bd59311d46b064588bef20f21b8086f870f793d4dc1cdde289aa21eaf620b5686d8da08a08001003d350cace1ee6b0cd4c41dffd9c03be9745b600938b97f0076e910400e42c6e1f6024b0f60a01daa0f1f0d5e40910cfff22018deff6f0d4f6e20437107420bd0b0b086be138604a4590ea8219e (by decide +kernel)
theorem h14_196 : Good 17 9 P 7 14 t14_196 := growS level15 (certifyS [(50,0xdcba9876542310),(16,0xdcba9876543201),(0xbac8d564,0x58ab9c74d63210),(0xcba8973120,0xdbc87a96541032)] 1 b14_196_0)
def hosts14 : List Nat := [t14_0,t14_1,t14_2,t14_3,t14_4,t14_5,t14_6,t14_7,t14_8,t14_9,t14_10,t14_11,t14_12,t14_13,t14_14,t14_15,t14_16,t14_17,t14_18,t14_19,t14_20,t14_21,t14_22,t14_23,t14_24,t14_25,t14_26,t14_27,t14_28,t14_29,t14_30,t14_31,t14_32,t14_33,t14_34,t14_35,t14_36,t14_37,t14_38,t14_39,t14_40,t14_41,t14_42,t14_43,t14_44,t14_45,t14_46,t14_47,t14_48,t14_49,t14_50,t14_51,t14_52,t14_53,t14_54,t14_55,t14_56,t14_57,t14_58,t14_59,t14_60,t14_61,t14_62,t14_63,t14_64,t14_65,t14_66,t14_67,t14_68,t14_69,t14_70,t14_71,t14_72,t14_73,t14_74,t14_75,t14_76,t14_77,t14_78,t14_79,t14_80,t14_81,t14_82,t14_83,t14_84,t14_85,t14_86,t14_87,t14_88,t14_89,t14_90,t14_91,t14_92,t14_93,t14_94,t14_95,t14_96,t14_97,t14_98,t14_99,t14_100,t14_101,t14_102,t14_103,t14_104,t14_105,t14_106,t14_107,t14_108,t14_109,t14_110,t14_111,t14_112,t14_113,t14_114,t14_115,t14_116,t14_117,t14_118,t14_119,t14_120,t14_121,t14_122,t14_123,t14_124,t14_125,t14_126,t14_127,t14_128,t14_129,t14_130,t14_131,t14_132,t14_133,t14_134,t14_135,t14_136,t14_137,t14_138,t14_139,t14_140,t14_141,t14_142,t14_143,t14_144,t14_145,t14_146,t14_147,t14_148,t14_149,t14_150,t14_151,t14_152,t14_153,t14_154,t14_155,t14_156,t14_157,t14_158,t14_159,t14_160,t14_161,t14_162,t14_163,t14_164,t14_165,t14_166,t14_167,t14_168,t14_169,t14_170,t14_171,t14_172,t14_173,t14_174,t14_175,t14_176,t14_177,t14_178,t14_179,t14_180,t14_181,t14_182,t14_183,t14_184,t14_185,t14_186,t14_187,t14_188,t14_189,t14_190,t14_191,t14_192,t14_193,t14_194,t14_195,t14_196]
set_option maxRecDepth 8000 in
theorem level14 : ∀ h∈hosts14, Good 17 9 P 7 14 h := by
  intro h hh
  simp only [hosts14,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h14_112
  · exact h14_113
  · exact h14_114
  · exact h14_115
  · exact h14_116
  · exact h14_117
  · exact h14_118
  · exact h14_119
  · exact h14_120
  · exact h14_121
  · exact h14_122
  · exact h14_123
  · exact h14_124
  · exact h14_125
  · exact h14_126
  · exact h14_127
  · exact h14_128
  · exact h14_129
  · exact h14_130
  · exact h14_131
  · exact h14_132
  · exact h14_133
  · exact h14_134
  · exact h14_135
  · exact h14_136
  · exact h14_137
  · exact h14_138
  · exact h14_139
  · exact h14_140
  · exact h14_141
  · exact h14_142
  · exact h14_143
  · exact h14_144
  · exact h14_145
  · exact h14_146
  · exact h14_147
  · exact h14_148
  · exact h14_149
  · exact h14_150
  · exact h14_151
  · exact h14_152
  · exact h14_153
  · exact h14_154
  · exact h14_155
  · exact h14_156
  · exact h14_157
  · exact h14_158
  · exact h14_159
  · exact h14_160
  · exact h14_161
  · exact h14_162
  · exact h14_163
  · exact h14_164
  · exact h14_165
  · exact h14_166
  · exact h14_167
  · exact h14_168
  · exact h14_169
  · exact h14_170
  · exact h14_171
  · exact h14_172
  · exact h14_173
  · exact h14_174
  · exact h14_175
  · exact h14_176
  · exact h14_177
  · exact h14_178
  · exact h14_179
  · exact h14_180
  · exact h14_181
  · exact h14_182
  · exact h14_183
  · exact h14_184
  · exact h14_185
  · exact h14_186
  · exact h14_187
  · exact h14_188
  · exact h14_189
  · exact h14_190
  · exact h14_191
  · exact h14_192
  · exact h14_193
  · exact h14_194
  · exact h14_195
  · exact h14_196

abbrev t13_0 : Nat := 0x3f00c3003f003f003f083c083c17c017c017c017c01f001f00
abbrev c13_0 := certify 9 P 7 13 t13_0 hosts14
def b13_0_0 := c13_0 96 0x2b0c22a9b38ab39b2a9b3ca89f90ac2e02b39fa9429a233d1694271b06dc6b834db06e68bf6a22b3910a27e8306e9cc1d062fd4d8969192b06a6c1cdc2df670c1b99afd4d6c1ba5b05d86c176025a1a64c15ab046cac242eb06e9ec1d13ae0786c1cddb06e60bf0f0305d52bf6a0be79df5a09848424b485d2854f60e8257e1e1560ce5539496143357d685567369539526143a182368567225452a93b9f49838c860bb1183a24467a992d1c65618b1583546141f16efdc5673d15835c5673d5586355c31381a7454698bc155a2a34752b88cf106e215d461aa5350e6b7c0c07fa301fa237c46e029c7149ea803427e81f1 0x3833c3144cccd1a7e3e61e75d99998eb833332c4cccd1a5f24cc9a4c46911cc088d87b7727834da9dcb78999b30df800000000000001e417caaa556f10bc1edff3332a0cccd34b71b20c8a0446ecee82adb2d5524d1a7d1f33334aab6cc77c199996266668d2346ccccadb33389e651def12bfffe838958108790000069d5000000000000003ce0ccccb133334697c7ccccd3b33331dff8003c00007bcdb01ffa102eed1137c7fbe7ffa20c00715f218e4da1fcf59dc84a4dab35b251ace706b64a8889873cfefff0ffffe2035bffffffffffffc4ee480802fff77a779e707777688888934b1f10512eeeeee71c1df5da220a24d208e883798888883b808879777786835becd90d110d306941324f2acdb0c6bb00ef2d174ccd273212b50ccd4af26bb9a922664e2a4d2424e6619b199cd64ed6eef1556eece6dacef777fffd14e602a7ccdd583333ad4d5577a265221d707778788887834e3e211e2655620de425661d9a99e0d75352ebbb9be61a707386c88c7933495f7bb9a555a6d39806666579999a35aff333295088cc7141088d6af77286b95f7bb9a86666c3a806666579999a35aff333296aaacc7160aaad69555286ba7d5554c32e361bc032e2b3cd1d49add9d579adcc9921cc0443cbbbbc341adf66c6888869834a099297566d683598077e6787788a39c0ccf153330ea69cd510fb6aaab987300ccccaf333346b09332932eee4c6b20eeeecd111126b1aa223525dcedce241dcdada23250d725988fdaad107dc465fd60ce541642fd449a2872f7e2860762e33571823800a2019a8a201a0425899880b42a08a0cff7f805b50f9be0e474004008473c51c41afaa5dffec8fb333306666666835403c444002f01200065c1b91044831888880630000000e40000001cca864219d (by decide +kernel)
theorem h13_0 : Good 17 9 P 7 13 t13_0 := growS level14 (certifyS [(202,0xabc9876543210),(169,0xcb9a876543210),(152,0xcba8976543210),(118,0xcba9867543210),(16,0xcba9876543201),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310)] 3 b13_0_0)
abbrev t13_1 : Nat := 0xc300c3003f003f003f183c183c07c007c007c007c01f001f00
abbrev c13_1 := certify 9 P 7 13 t13_1 hosts14
def b13_1_0 := c13_1 27 0x126a92b067214d1aab39b4c1b99b07418c24210f87e14335fc0eb3a0cc19e70c5698a135087b84c5039847100ee05c521a8c3546621cd7002a00d 0x20000000000000075800000000000001dc0000000000000077800000000000001dc000000000000003c800000000000000eea7ffd59110de1a5f56000a9bbbc8877000000000000003ab61eaaacaf333527995e29c459c89185dc2e10d10e248000db3ea440d693a7350ec0000018b4eb615a000da4ba50b70006f1829861c8100005e0020847678638847f661155391d844440376a864219e (by decide +kernel)
theorem h13_1 : Good 17 9 P 7 13 t13_1 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(203,0xbca9876543210),(16,0xcba9876543201),(118,0xcba9867543210),(169,0xcb9a876543210),(152,0xcba8976543210)] 2 b13_1_0)
abbrev t13_2 : Nat := 0x4700c3003f003f003f083c183807c007c007c017801f001f00
abbrev c13_2 := certify 9 P 7 13 t13_2 hosts14
def b13_2_0 := c13_2 190 0x1fa28280acca05e7481774a50a68ac2e4ab0c22a9b2faa729212685203c48bf697a89f6cbf3c91acea2abd5bab3a0cac19caa5ba868d37306272abec3aafb44942a7b06e669690b8ff2b040903233d4c4097cb07412c1b9c8533dac1d06307388bef83b07424968e32b2e84ace76289f90c1a3ab071a2c18c0b0630e81a4e2b39a2ac1a9a5a46481a76206a44c17570531f4c15f53068e4bf2522fd4aca96f309f196534a1a02b22c2569ab2e50acb98203696c1b762b0684c1b98156c4c81a72205e64c258db090963e3e166b2612c918458460af9d836e35618b15835454d9c582e6135a8a5836eb561868acd2461210829a3e09356d0351f56734102c1135ecfd849e05c03a559ceb565d0d530bf614310545ae7ee3bf3c7bf81c0d464d8127611fe984aca51285855f4f5651a97c3eb28b06c0792af592c2839a2b0c531b84b38966929c315a62b0953128d615a2af0547308e311e4a985506fe0db6c342a136e06f49ca11b423aa2610dc2858456da46c357107984f140f5f21728c710ce305962328c65826b88c7098c47184e305c41b8c331886a30d5198a5250ecb8496192a3250e6b08d511aa3150c7a03ff180be21fa427184670e015803afc450069e15381a387417881e1 0x2000000000000003b800000000000001d60efffa01ef1fe3893e2000bfc21c0479000000000000003a800000000000001d5f797786ffbf781cc63fd32db0082003cbdd0fde16ffff103db86ffdf790f0861d51e400821bc3de877af00000eff6f003aa87ffff88048801d6140ab0c5135134777fffe853fccd32eb643fd357e9a671e591078930878c734af303d6dda0f03ad7fff28880b30ce7b5a00cbbcfc8875000000078000f79dc0000000000000077a1e3ddffffe60073178708788005889dc8a001524461786fff4000c021f82273eb0fff05dde0333ae3bfff3ffffe00711c4000bfdde80073e1ffffe200000073e0003fc001e006b03ffe4087b8400e2c00013ff844000e67fffd800f78079c5800027ff088709cffffffffffff881ccffffb001ef00038e7a8027cf910601d4faffffffffc40388efffda7fff801b5fc800143bbd000ea7fffd800000079c580002878000709ce44ffbaa43fecc389fadf346bd0e4439dffffff241a00071582908d7f799601dcfaffb4ffffc4038a581565b1e26e68ee27c4ccd3b2bba9c7292a439c46a5f1cf700079771f7834801ff7e00000f03986fff0fffff881b4d32b04084471acea1f5ecc6b557480751016c01033726a8f293ffed54f0334d6911eab948aaa64e601e0001e00000075fe1fffe2000000737ffffe80438000e21c1584995b09988273687b66aaf56a4cb39e7fff7f241a000719c667558ce43787397ff42798dd8936d29e6a996f115d9d78000000eff8800000000001cf7ffff88007801ae4fff9b331fbc3490a221cd5696f0df1a1ddfc5dcae20e6000000000000003ba4466ccaeef99a715bb993351106667322800548888601bcfaffb4ffffc4038d2df2a5ffff00359eb21250f221de398dfff723ddfc469dbafff56def0403a914002a4847efcdf83fffc08000bf4e752000a9bb9e886d4f1ffbfe10e0003ab16f94e9977e69b4889087ff7ae801cc880009eef1f99ad3fbffff0f78078eaffffcf4bc0b8c73e0000dfde57e875e66615999ea032e69998a66661f359f5ffffffff682711de001fffff0036fe440061dde800719de658fddddde0e3310cd38111111075b727ddfbffec687323608810004e61bd802aab2bcccd49cc3bfffc00043f8da6fffd91b37f44d622555aa8cbac41c6588831aaad3534b34eeedccc6596717bfffb0893334d215888a577786837915dde2ecd12433995fff6a66037869d11980dfff6801be5dccfda2ef3003888320ca70404cadd40041f580374384380032000bfdeffc001140006c0788781c80083f48c1ae2023f2e8dd0d5a418203726bacf873c0448560602df876107b27b623cde384200492b7ea1683517d86e0d54cc3623c9fe9f41d8003cc317ff86863c015ffe2016c09697e02bfa00f862f90425e00ac00802993e942bf01f40bc7a74be1c80083e67a90560df00d0e600010824f130408fd1d31a8760000017b58b615a51a50b40017da58a8635109b00e7d7ff05b00008400410acf0c9907f5a697e87739a7a21b801f8006e3fa2017fe9c1cd21153c090037000000bfc1dc14ff7c1ec2117a719239c8a666668358120078011130009c42230ae111100cd5555706aaaaa9066eeefc035003c445000371998000720000001bca864219d (by decide +kernel)
theorem h13_2 : Good 17 9 P 7 13 t13_2 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(169,0xcb9a876543210),(152,0xcba8976543210)] 2 b13_2_0)
abbrev t13_3 : Nat := 0x4f00c3003f003f003f083c183007c007c0178017801f001f00
abbrev c13_3 := certify 9 P 7 13 t13_3 hosts14
def b13_3_0 := c13_3 140 0x7e440202ac681782205df6a9b38aa6cacbf238afd9f8a27e42fcef0bf3c92fbe0ec18aa306298c1ceb2e0ca6c1cefb07376abd64b068b6c1c74ab0672a96f33068eac1ce9ae019ec1a2d3073b8c1830a02b5681780a05e98817993068e4c15f52b2e84acb943093f6ace5b2fad0ab8074ab38c8acb7d2b2de4c2572b057cebf3c7afd436bf511a02b22c25772afaa2abeacb06dfcac1aa3068aec15e83046cac1b83204d8e81707308b0881615b06dc6c1b7d305ce6c11b40ff100c1b7eb08ad22af13306e06c173db093e4ace5abe79c04a2902c235f5a08544857ec3fe0654578157c6584aca612031848155bbf715946a6141604f8951d513c8a3b047288e311e8a7515318a6155c8a8b151a8a1fb08fa89c4adaac0ce20dc42ba8adf150cc461aa3314a2a315432a8635862b08d512aa315446a0fbc26e8c4d0c9a00fc8004431097407fe3017c82fc45e989e15381a387417881c1 0x800000000000000ee24f0000923ddef3b97dfff4c16803c71d384bbd7b43638cf3216aa969baf4ee75d82bde1e91474c9de0000000000000077aef0000efff7003aa21fffe200120071000000000000003aa0a9fff56881b7a79f56000a977e48673d0ffeee5407378e245e0022357f1911e57bd55596a266b8eb42155534aecca4753fffec003c003ce2ee15752b39a560e7d1ea9ed48a5a64e67fffd800000001c480001f243bc006f4af303d6de18f03a9043400c0002440eeaa7fd55a9875e1c7c01119ead1bf1277caa7785f4411bb3aaa9ff556a5ff7871600009ffe1de0473048009f6679191bdb43ffe2be21c20772effffd0778f81bcaffffb4ffff10389e20024eef200039fefff100000f0358e65deddd43ddde3d83b83e7ffffd80000001c7e40013fff7888da94e9ff859a67ae7551e3777799a98a3af764cced2aa35f9d42ed5552b7595e8ebde155ffffea01e78007310bbc5b1376ecc73667d0ed899af919dfbbcaab6d14d040ea0000000001fe0075807800077f08801dc3840000007bc00eb5b4ca8fbb4b3c1c618170b2cd5a310cef873d37fefad0bf378e2f94ceae9144b78e7fbfe97fffbc446db28009e1dc859ce2026691100f7dd9c47bbffffff84400ea077ffe00010ef1c5790001fffef111cda588830a7993538e5a9ddf3d619b2cee0000000001e00075fe000f00201de36aa9ff556821bda714cb3335a44de133af8734429e04888de01dffffffe2000757ffffe80000000e27c40018007bc00e7fc001e001ffe06dde3ffe3e1be2207304fffa00031bf36efb00050eeee4139b4b32c614f326a71799a5ea9e12a4d33b1779ee95fb39c516353a2b33d199ce1a59a745dea220ea0000000000000075a1a658fe215de0e368777e16aa0000753ffffec01e000073c20001df4c0006baa555a30d9bc41bdaa7ffd5a0ffd99cf25666c4339bc538a4afffab620ebc39a09e0020077c8871802a3e6dd2988373802c02b4337db873c83d056007c3016fc3962a5d86212225e3c2380103f70ccac1bcba662920492a63caac11f9d7830288a59da9e8760000001b9fffffc39c0c3f8332c284433fdfe016944771839dff7f41afdffe0b4004108acf0c9108f5a617e0760020fa5966186ea3ca3c1b8e7104ff80802d0e05fb481fe919fe80229e000201df4f07b03900107f6140986a8017c0352521ba1af4ef9446914ccccd06a024444448373005c44404837003c445000371998000720000001bca864219d (by decide +kernel)
theorem h13_3 : Good 17 9 P 7 13 t13_3 := growS level14 (certifyS [(84,0xcba9876453210),(16,0xcba9876543201),(169,0xcb9a876543210),(152,0xcba8976543210),(50,0xcba9876542310),(0xc7b65140,0x76a98cb103254)] 2 b13_3_0)
abbrev t13_4 : Nat := 0x5f00c3003f003f003f083c182007c01780178017801f001f00
abbrev c13_4 := certify 9 P 7 13 t13_4 hosts14
def b13_4_0 := c13_4 97 0x80f19a05cbe817a4a06bee80ea4a069c881af72b0a72968e32b382681a7f206bac55a99ae019eb8074afbe0ebf3bc2fcf248ced9af87c0d7c501b5d60d16cab54e60d1d4acde140b1cd8340a60e4e98345760af412d13f4a11718345a60e4d18347260afa92d12461290d59c142b37f1012d240b164a686b61293184569611610d81f67e83fe0759d064531982b12540f5a0ef1c6294c70988ae41032c601ec135096a0ac4638a0f380e213c40bd827108eb10d5198c295192a1a5461a8635c06a90d611aa295446a0f3e08e849d007bb8021ac191a1a3460e861db9228034f0a8181 0x2000000000000003b800000000000001d6000000000000003cafeffe780110e69d5483be41ffbbc66772c000000043800e2c40843fffbc800e6000000000000003b800000000000000ee140aaacb133334754a00000003de1e73391bc50cd6cb387368d9902812237673000000000000003a800000000000001d40000000000000077000000000000003aad52aa5d2662339d4ac4d2771154c9ad6484212442237c77882656d56a91dce21ed9aabd556b2ce786665b4b420b7875e66692d2f7d221bc4a9fff34a2217877102222596651e4e396a777cf555acb3b9ffff6000000007160000a0000000073fe000f00021de36c07fe84003b088df03cf3c1d21dde37bfe1889f166a111d4ffffb00010e0f38d800027fff78f89d7f8003c00003c0db01ffa1001ee1037b00004fffe11003980fffe80088734dfd43fffed3bbbbce6a04cb4aacca3c9c5e6697aa838a934c945ded2981000712c1d10eb611a223a9b54aa973d8aef0792ad55a309d4441bca9fff529fff7e6fb56000ad60008273000000000000003ac706666f86889839ada0c7cad9d19db5f4ad1936248d75dd37e25eb50e6471152449d81c863010fe88eaf7b017fa54250d70706d1f8109fde030d4b006c000000cda33205a9abd217fbefd0b40001f00307f5b62418c00011feff00b6a1937c1ca004118da692a188edbed8560020ffff77786e0020ffbefc0b5871b05b13bcf0c588180437fd107fdab0f9908bc07c25000002b327842b4c1c12f042fc0d40041f7f77778720020ff5a8ecf4915999908377777e01a88888201dca864219d (by decide +kernel)
theorem h13_4 : Good 17 9 P 7 13 t13_4 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(169,0xcb9a876543210),(152,0xcba8976543210)] 2 b13_4_0)
abbrev t13_5 : Nat := 0xc700c7003f003f003f1838183807c007c007c01f001f001f00
abbrev c13_5 := certify 9 P 7 13 t13_5 hosts14
def b13_5_0 := c13_5 44 0x560d0558359560d717ea095fb4bd59cfa5673f559ce25f5a09836eb60dbb18373960e84953679608d9583a0954b7b9850c47ce3c11ae309072fe0757ad16141cd44fd05651c8b4356928d65464a34b4396836f425a8c34236853d0061d807fbf05381a30741b081e1 0x1000000000000003a800000000000001d400000000000000ea000000000000001e47d3ffebc443400ea7d800258002059c7fffffffffe8019cd2200000bde3de477000000000000001dc0000000000000077000000000000001de0000000000000077812dee9f11110a3adfb484583bbbbd8ee9119b32c42e669c6ff451f00013dd63cf5d2f5534eccaba79800000000000001de6666ccaeef99a6f33333266a220cccf29de21ffddddde0e6df8887111996669e750ecd3bcaab77677962208aaa9170d2fcbbbbc4444bf9c4cf950b885996e977c400f867892ff1696691255a45a41cff20eef708e61dfa06697197067a3c2417b87b8298000006268ee1067b45c13f4e04b45916aaaac0371111500dc445000371198000722000001bca864219d (by decide +kernel)
theorem h13_5 : Good 17 9 P 7 13 t13_5 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(203,0xbca9876543210),(118,0xcba9867543210),(169,0xcb9a876543210),(152,0xcba8976543210),(0xc7b6524130,0x76a98cb210543)] 2 b13_5_0)
abbrev t13_6 : Nat := 0x3f0043003f003f003f003f083c17c017c017c017c01f801f80
abbrev c13_6 := certify 9 P 7 13 t13_6 hosts14
def b13_6_0 := c13_6 64 0x612c8982ec449f31159727611fe5530c761219582bf346586d5974b5be19d84594612779596d651287984b3d612b4557da160c66582ec060afc18486160c671845914b87a5848465f92e52c98c612c7d8484a4b8cb52c93b612ce9848644b8b718484960bb0d2c9a75f878584ace565d0957daa5f7c412e3485bece038c570a9e151c1a1cc478a86f106ea18d7f01df0301fe8406f08de0545ea803417e81f1 0x71018008491185e1ed281e667fffb001cceb30c8d777ad04ebffffc40ffbf2fd8cccd2910fbc69949998498972236b1712676ced1ae7131156ed26234a4e2d49088b6eeca99c527ef777fffffb1ce4ec88443fffffecfafffffd00000079c7f0000f9ffffe1ae51def30bfffe838a3098934aaa5a039fffffefdef3a635897d888f97668b63d842710aab332ccd3dc3fbffbc7fff844ee7ffffffff77a779e7077d7688828934f888860f8000001d69299aefd556eecea7f7ffe00000001c5fffeb43ddde3086052ad2b363339d41a9ad579dce6ecea73fbd57f788800e7fbfffc4008778d6807ffd790de111c40c042c00344400ea73fbd57f444400e7fbfffc40003c0d6807ffd79777081c7ffff829ddda5ff633292acd8cb07307a7766e6668bb3acfce43fffff00359002111feef40039827fff58888df9b483bbbb3443c51ac302dddffffffc38e96a97a5dceecce1f9de7ffffe006d72f6624f3ae22ee25c2602dffffe16daa9ac31586f8f0733e04056a92dd28d0968d03506750f9bf0e625d1af9f24888884fb33330666666683500b111120bcd1110037088880620000000760000001bca864219d (by decide +kernel)
theorem h13_6 : Good 17 9 P 7 13 t13_6 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(202,0xabc9876543210),(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210)] 4 b13_6_0)
abbrev t13_7 : Nat := 0x430043003f003f003f003f183c07c007c007c007c01f801f80
abbrev c13_7 := certify 9 P 7 13 t13_7 hosts14
def b13_7_0 := c13_7 22 0x148d5309644ace830556963e1f59cda6121248cc70678e31426a08f5039827100ee05c511a8635fc078407002a00d 0x5000000000000003cfb06ef7780000079f743c8842bc8777c4fbbff3bd43788800e6c04000000021de3bda12e6479e199a8ee5431f97a4b34a3bbc67eeeeee2585c25a65c4965da681ad474e6a1dad3ad85f0003692a942dc001bc60a620720600017c4ba35f3e491111110dd55560ad844440376a864219e (by decide +kernel)
theorem h13_7 : Good 17 9 P 7 13 t13_7 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(203,0xbca9876543210),(16,0xcba9876543201)] 3 b13_7_0)
abbrev t13_8 : Nat := 0x470047003f003f003f003f183807c007c007c01f801f801f80
abbrev c13_8 := certify 9 P 7 13 t13_8 hosts14
def b13_8_0 := c13_8 78 0x55f63d57daa565cb57df0d60c4e58318735867984b28612b698480155eadd594725673f559d1554b75182eae60afc15974809134159730612c7c2ab03565b7d8458860af9c2aa106121187c7c522c46bd9f9b024eacba5aa618e148d9ab28aeace71308b22c24f3ab39f4ace8c2b39bea250f2b28de155aa30909ec24012af5a2aca2c2b3924ace71aa5bdc46c2b89539286e14c1a1d847309e0d1c5b81bc136a16545caad2b12665c4ca8cb431efe0301ff8404f10e00d7e0a807470e81e1 0x20000000000000075000000000000001dd000000000000003c800000000000001d600000000000000770000000000010e3affffffffffff791d5fffffa01ef10e3894a9bde96443784798dd9dfe72625cd22f110e4d5fa9e1c75359dad26248b0ebfc000000003ed37b1ea000dba9c6871ee880910712abba7b10ffeef0ee3ef07331ce6887088c5d9dca58073784c93f34faaaae31c4cd84413b9400000ddde3de479bffffe407bc000e3c0000004000438e7400000bfc21de475488cd995ddf334e3333256a220cccd6508800200000001e6777776f77777838c00087780000000ee219a93ea9a650d7bff3bd4378c004e61e06217e21fffc751ddef3fffffff36e69ba66066666e39d666a5bcc677435800677a00000001d5501888a5e108a1cffffff8000021c6f8299de5ffffde473fe000000000871bd3bfffed0f7afcdbc000004bc213c37b58b9950aaa42c39887776e663acb35cc4442fb3d2bc1b4b33bbf8c554331cc7899550a7766738e666a5a99399935ab5cef44bf500039a95ffff6816000717e200079a66586b6f724a66ca2f7ee23007887887000656a07627624b5115219ae0ae15ccb2cb06e980980c7000000cc4360040012e000000cd961a0ae3ff500cd5f860ac3c4b740ecb1a967d84700535ab5892fa37a41bf46bacfc917777770ccccccd06b02555630ac2eeec03755554033ccd0000de6660001cca864219d (by decide +kernel)
theorem h13_8 : Good 17 9 P 7 13 t13_8 := growS level14 (certifyS [(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(203,0xbca9876543210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201)] 3 b13_8_0)
abbrev t13_9 : Nat := 0x1c100c3003f003f103e183c183c07c007c007c007c00f001e00
abbrev c13_9 := certify 9 P 7 13 t13_9 hosts14
def b13_9_0 := c13_9 16 0xace83307410c28669f83ff03977363065807b00ee11c40b88839887214e4198a009 0x394ffffb0021de003f81630009b2221cb3da39d55aca3599cf3df00088000000001d6b9684f1ac43c6b772d9c816875840cc449ffe012a000d800194e02e10720387581a0108e0000f8193ce4d24996a86439e (by decide +kernel)
theorem h13_9 : Good 17 9 P 7 13 t13_9 := growS level14 (certifyS [(169,0xcb9a876543210),(118,0xcba9867543210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(0xa796c1b0,0x10768a95432cb)] 2 b13_9_0)
abbrev t13_10 : Nat := 0x3f0047003f003f003f003f083817c017c017c01f801f801f80
abbrev c13_10 := certify 9 P 7 13 t13_10 hosts14
def b13_10_0 := c13_10 73 0x2fc94ec2595b095aec25943095b4c189cb0630ec189b2a618ebf0e7b057e6964caab2e5ac2400a5c66cc22ca30959cc24f22df64ca250f2b2db8c23ff30631496428b057cec22c425c3e4acaf630908cabec7b05d62c24292b2e60abe9f305d5cc22c8a5c5cac24f3b0963eacb6fb0909ec15f8259288abed5305d64bef8824f964c24012b2e90acba5b090a6b7c33a32c121cc2b894f128e0d0ec2983479286e50c7bf80ef8180ff42037886f02a2ed403a0df417e81e1 0x1297daef2556d56cf27ffffd81f69771c5b8b335335b3de1ccfffffafe7a0871cfaaeaa5f9b556653cbffff42a1d5e617fd00002fd79111de54956ad52aa328ea7fffd9502afcc68b11664d5fa9e1c4ffffb29dd6218e995db3908aae24ebffffc410be02ffcffffa5f89101b6ffff9220ddf30fe3fff1c730884df7fffc71a0e618648def36dd4e3438dffff2455baa61aaa9210d61ee4f73ebffff41bbe4461abe800552c4b848f3948042ac3ff8440f6fff76199666984f7177d767777783cffffff00000001b7ab4eef5cccd98c773fffeccb334cc212b10b03de032e3bfffff087f780beb2bbd552f10010e6ffffd10fef01854ac42ad43350f4ebffffc14eec02facaef554bc203339bffff466599a61fcfffe2e66a209bdffffa440bbf30faffff4eae44035fffff053bb00bfec6652559b15a0e7ffffb6f490cb60f2eecdf15332675ffffe19666997e5e7221e699961afffff86579a85f3f6422297ec000737fffe8377c88c27d7ffda8002059c7ffff86599a65f0bcef43cd332c36fffff0caf350bee3ecc4bcdeb55dc4c04485bffffc2db553d862b0cf1d0e600610ab80c15883592a3225ccb3f53f449e8d759f922888884fb33330666666683581222226179a222806e111000c7e000001c8000005e0000001bca864219d (by decide +kernel)
theorem h13_10 : Good 17 9 P 7 13 t13_10 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(202,0xabc9876543210),(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210)] 4 b13_10_0)
abbrev t13_11 : Nat := 0x90410c3003f003f103b083c083c07c007c007c016c00f000f00
abbrev c13_11 := certify 9 P 7 13 t13_11 hosts14
def b13_11_0 := c13_11 69 0x373fc0dd0903e5e40f98303e6d71fa2826c093a035f67e878ab3a0cc1ba5b06e7294271b0a1d0c0371253b343e777253d083e7508f9de2fe0701e2460e6c901b4b20628c818f44b46f4fc4e690c3cb324a21962329c613e1eab37a440854837e06dab4a30658743098e141e6138607581e15695e207988f130e38585232856542ca0dbe0cf883d885a04c6079ac125a0c8448e8311b80a6036008a00d 0x1000000000000003a800000000000001d400000000000000ea0000000000000075425622086aae514f3c78ccf21fff24f3ba9c0cb0bbf333d4ee917004af043fbc3ba978ccf33fef25f3d8dff55334aaaab8793d47fec38443400f32fefe8700ef1001e4f810178d710f001edd3f57f39999db03c9fff600000000039b7d68156cce48071fffe0001770001bf0000ffff4cbfb8ebfffffffff7c048e6b24c950ef0f95475742997e6905fd59dcffffaffcf400f38b60000a1e617fe279cf5332de3359dd9dc000000000000003ca09265915a23114ef390de5de3110ef3bc36c60f0c72a57779598e9ce843ac59dda1eef179186e0000017b45ffd0008f2afa62a61278000006a7fd8006628b8618e124338444370eff0520cc22fd423d62f24319a9dcdc3b3f8bfc1a800c21bc2181680303e4dad560e7801700131d9dc2b06f1e1872592209fc23ef4020b4bcd7e81cfa70738e08e98bbcc35f80f852000013ff8004e80ef0a42fa1f787a00008403744037000043d867b7964515007d544000cc000000376a864219e (by decide +kernel)
theorem h13_11 : Good 17 9 P 7 13 t13_11 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(118,0xcba9867543210),(169,0xcb9a876543210)] 2 b13_11_0)
abbrev t13_12 : Nat := 0xc10043003f003f003f103e183c07c007c007c007c00f801f00
abbrev c13_12 := certify 9 P 7 13 t13_12 hosts14
def b13_12_0 := c13_12 25 0xfc1ff81d67419850cd0a68d584b1e2b1cf07c3e067cbb9b1832c618c631826211c5039807b00ee09c40b8843984720ce5004c005 0xd447c43e5bb33369f4093fffe44446fcea577b7bbc8cb307cf72dbc846f7790fb4f6ece7ffb2eeef1a9e6fffff9021de0038ca00aab6caf7734798e5a9c446a7109ddd234f0887a5b3902d0a7f1f720920020fb016060d742baf90ee692980cca85a85bffc0258001b0005d380b861c80e1d608802238193ce4d249844444338a864219e (by decide +kernel)
theorem h13_12 : Good 17 9 P 7 13 t13_12 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(169,0xcb9a876543210),(152,0xcba8976543210)] 2 b13_12_0)
abbrev t13_13 : Nat := 0x10500c3003f003f103a083c083c07c007c007c016c00f001e00
abbrev c13_13 := certify 9 P 7 13 t13_13 hosts14
def b13_13_0 := c13_13 134 0x8dc160f982c3728fae407494f6aaa9fee3e5e42fd412c0205300d90c0341300dc6c02c7ae3ac29429a0dd08c28c0f25a41c3e777b00d8e13355a509d86c0939031ec40c52b06dd4132dc2fda84c037130a10aace6d1acea2ace831a34dcc2866b073febf6a0b074347e89fb0a1d0bfdbfafd4d2c02048300040c029ae0d327e2f839b1146bd18485d60dd28266fc4078887c7e5a37ac1b97956c4c2b2808862eac175f8ac9fc54172130546fe077c3d56c5e81a8e0aca6881a8a2fc3bcbfdbf2fd4d05669214d298ace820c94c86538627184c98981d36327465b0d04c1a7036e5dcd841b70595232b61ab883cd03d7c09c303ac56d9c03c22b6be017110e311870358ad3b011a4434a16150ca61944b28c65b06330c6098c839887230e5298b829525290a541ca139307224e6294832101fff484c70e019b81300550068f1d 0xc3fc03fc0003e1c79c03fc03fffc1e473000000000000000f21e001e0000000075fe03fde0043bc6bc21fa221ffbc4473fffe0017fe8799ff80007ffa005e277c00000000000000f3fffc0001ef00037c0003fffe1100039ffff0000000000dfdd9b7edfffa229c4c859e404005b32772454a61eed5830e2b5fb5f4caa0a4875d6fb41b8bbe4f48f250ffceef21cff03ba80017fff788080eefffd0000f78001c7fff8003ffc3c675c058a656bbc863a8a9f54956eee2f079cb801de0f7a581bcfffb000fff0f34baca92c655dc7127903ff19ffffffe273dffd30000000f369a2e0791008cd61d5ffffffa20d000389a05566b67ca9a39b9dd4679884c135aaebf8b3ffd5184ee4eacf262de7e443ba87fbd60043bc0079ef788db77788800f2eecc2fffffd114e64b723887aa65643bfb7d4ccd2ad32b9d5dda08667ffaa99cf7ff4c00003c0cb83f8bbffff844d6f78acdef99b199c4aaab00050a55538e1f778ba45c6e739e3378c00000b5cdf3ffea007bde1e6d3b3ae0ced8e838739d041cfff2fe1c0f3bffc3ffffe2065691328bc443b2acf3f979c2549978643bd8001800025789b4fffaffcef50f34dbecd33907b3341d65ffcca2637624da2699aa59de057675aff88888f74f779dfb308734801d558ead13999a244538c751033847887c274e2a0fcba5466aa9d3bab3bff443ffafc0eee00000110000003b950de4de0013ff3995fffffffff10039c4f21c21fffb0139f8800eeffff881b4596a1ef1554000ebddfa60000001e6ddffc400003c063538b4e68f3642273f9c8f0d1725310730a05c2542361dc1dc670eccf67ef42b8c0978578419d943944229a05dd5e1141568461ca6535661dcbff3ff40494a5fa00011ea2f37b808a533d42df6807c160e8c372d8ba1682c9055f08e1fdbe01bbcb54ca1d941b50b78003a2060fee0fc0b70083a05067f76c27278e6307300d01c3b7ff037ab8332001d6023027886fe86a0000f80183fc03f82d03fdefff11c0041f604c0e1aa4faaf80f407800042001e041b9dfbdfa1d80183f0018103507fb7f21ec09ffa0e80183e000e000e40001f81b82022c926666b43590032a911056eef002d555544330000000df3340003730ec4219e (by decide +kernel)
theorem h13_13 : Good 17 9 P 7 13 t13_13 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(118,0xcba9867543210),(169,0xcb9a876543210)] 2 b13_13_0)
abbrev t13_14 : Nat := 0x10701c3003f003f1838083c083c07c007c007c016c01e001e00
abbrev c13_14 := certify 9 P 7 13 t13_14 hosts14
def b13_14_0 := c13_14 195 0x2040811b8473fa0247c33d600ea47cbc8600fc5034ec40d26d806ca601a09806d04a7a1154ff75fb4a55365f5fa8257ecd954e529550113fab89586233f45055392f406bec266ab601b1d7ed2f3f43c5803f74a7b558058f5f4e8cd6751205ee15946a54e5255501260e7f1850852062ad59cda51a5a5850cd60dcd57d3a00996e1ef8f0a1aca3620a8a542be865309096b767d1a6dcea2947a37058c27c92b39eac17550300a6c0ed32ff6d894f782fd4ac1337e2b0c10bf6712a7270287c9afda4c80f12206a44aa967ab0684c1b962aa50ea29500862ea0c0011fd0027e89cb08ff4c0a8dab39e8aa9752b06a8a9b38b06dc86c078a069c8ace712aa5b061b4f1338767821cb0a0f83728f8aca0228c0f2dd442541720f8fab3491547871571d9839ab36049d7c83f5f431d0351934751dfc0eb3a0cabd64ac92bc31704aa494e30cd217a42f4462328c65b61eab37a23ff149c857889b217622e4c5c8aa0dfc1b6d8685416dc0dea394436887548c285844f083e115b691b0d5c41e623c503d7c83ca61c44b8c86530cb70c6c98c435c86384c6438c1710ae314c641a98354a62b0945b2e4258a4b0c95292a3251a6b04d509aa515462a1d8449e833101fe638700adc05803a8034d8a980d1e5a2c7427081f1 0x400000000000000771fe01fe0001ef03abe01fe01fffe1103d800000000000001d400000000000000ea000000000000003bc977fefbc887340ee960009f619a87a75c78fff8ae887799dffff80003de01e6f80007fffc21fe273fffe0000f78001be00028fe7088001cf4dfbae143dded389284cccb6ee840cee450cfbf4307e103bffffffffff79001d780077fe888801aff80ff78000781ad37be97bc878070eb41a4a1ddbc3e6475f9a67354aab9073ab4c39bde4c924c9d50208b7947399ab3caef7976b7bb54439ffff0000438000dfbffc3ffff4c00d72cf19086cfb0f075f4a76cdc5447bb3aa00ec423bbbc0039b32569ef110e114ee7ffd8000000079c498c2710f13688c77d5b6aae15d95d98f2807ffc140007bce63645fb9fffc9e6d7e7fa07dffe96273d9134a59bb72ab3aba4aaf4595a92239aab00554aeef4439bffffff421c0007108f088590016001ddfc7bc547bbd000ebbfff808003c00d601e021ddfff1003b9dff800000000071b2cd2fffffd114e21366911000d5d9c6a0bbbf9a663f5877fe21fddfffd21369eb20f20e664439d53d5ee5f2205b41cf8fccc4c22ca501cc0164a226a96004eab0ba886597054675de521de1b002ec9c42bbc670600717fffffe8000000e3c0233b6b77c7cd3ba039888b75f60071214ccd06f091e0e2699585e22238d6755f2daca93334007380623fc0448100e2fe93cddaa8b001c56d5e710f32191cea9d45a5e12e3539c54ffab0040b00038f3e44821ccbbc49d460ddbef19a21dcebeaf38ca8ccf6ce752c000000012c3ce27010b669dd3170e62a23a2cffed5037ce333bab6721bc398e955493db80f91d7fcbbacc3552801ced421dd6ef16e51cc2ca2a0728ebbc1cd365522f0958954ebddffe200455eb32b794445dce33b8ceee899b044e7c4731126664fcce6d0dc61dfffff0378a88e8b3fff140df4b81687fffc00d7f6900b0f801001c489ff162421f806fd0a6665dbbc30a7317acccd1222e7a3ab4371877ff0fc0dee3ef5152231e58e7e733178aacfde6db96ccaa95508547316cd99aaab5446b6d321df3fe8ce6b5259bc29c3ae64e2c5bf94465df9a6d1770d312cdb7a473f5998f70aac54c73ea599996aa5800e215a6666999a000e6ea55c5ddffff7675cd3702ecccdace7393776b79887f34e2e7c89c8744307ce66ad51334aa9e0275fdfd1200001e036d9c5a434aaae2039cde47a68882d7939cc2e165ddf4da0dfd899ed5b3363d1c6a3984cb33290a6f7640ecd136de93bafdeffe00114096c961c80183e51045c40451aa53043093bfff200e40000003782d6a568438000006250295698452c000003bffe0016af9ce159a86090d49ffe100ecf00004004700000003b087c7ff882fa79be04452b7ea1683517d86e0d54ce3623c9fe7f41d8003c831fff0e0bf802ad285856a5a050c404809a730b062f90425e00a8008029d3e942bf01f50bc7a54ba1c80183e12cf5d0e40001081fca45a88e00065265aa06bc9e31a876000000c5ab5b0ad29d285bb3b150c6a213601cfbffd0b400010800c2159c28320ff01ffb20ed46a06837002f020dc0001f1ed100bc0001ffd38378422a800a806e0000017b4bb82900007ff18800008a9839641b8011e9c44cc722999ccd0d552230addde005aaaaa80660000001bbbbbf00d400f1113000dc00173330000dc0000001cca864219d (by decide +kernel)
theorem h13_14 : Good 17 9 P 7 13 t13_14 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(118,0xcba9867543210),(169,0xcb9a876543210)] 2 b13_14_0)
abbrev t13_15 : Nat := 0xc10047003f003f003f103e183807c007c007c00f800f801f00
abbrev c13_15 := certify 9 P 7 13 t13_15 hosts14
def b13_15_0 := c13_15 94 0x1b3adc801e060e8488022860e7107b560612b64fc1ff81cb87c98313940bd29849e660c5fd8318760dbac29a3e60dcc501b5b56745582eae3f39e024d0a298305850c4612b5902f38612138ac6f4612c7984b2720090c54e3609356c802310a67b583739567461034d52ab54cd7b3d059ac9034f02ab690565341f1fc2566b09000563a2b0a0e6185318a4730c61981af2ee6c60db9774e307184e185c211e4236c26982c203dc0f082e90cd289950b2a46518cb14a5234a2690ad20da50b4e12986521d9419cc19f087b08e503f4281e6b218cde2138c28066e8cc005 0x2a01e0000000001e7d3fffec00438780e2c00013ffbc7880e67fffd800f78001c4cf3026e8e110ff3ca819fbb6e3de000791231778946aa9953ec6a443e24c49161d62a47ffe077721e1ee004ffbff3eeef03cbfb00440c1111039ffffff00000000de9a200054eef0033bcc5ff75487fd5c71eabfff46bc00533a810003e4cf7740df2a20076420221875ff000fdcd222036f58fffa8008dea1d443c66ef4ed4fdc77e6d21d3121d73c3aec3aab069781d2398aaf0aadf364f1879cacce833443b99d43442229784444777ffffe804383c0e25f78002ff797081e4798883f77687838ffffff00438000decbbbc003bd4441c64a8001522222167700000000110d003abc1bdbe44361c271a1f2120dde5f0f3a80000000043ff80ef00ffa0210c20037b00004ffef3e0039fd00001eef1981b506665a419999b4ea219a57ea9a560d687000306ec7101c593fffebc46886cea83332d20ccccda75ac45df8b0111891dc63aaa55b99351388c00063ccd22535feffff1021de035a01fff5e1d8440712bdb3335e2d4421dd81067e052136eda0020faa7a8ee90490b611b1211e60caa11e24877bc2905ff9f01e83e6493d08f21aec307600308407ff7fe063f84025000000bc970b0afea00018e00011a500705f624a3b0e752cbb06a5c4b02dfa0a80002114bb3d0411f43a7cc0ef1e92d0cd3fe4c18c014015b6038006fc0df24b100de30780f87bc5742344451b9b01872780f856000013ba384292e1c12c1fe1181023734a498022aa91056ef4002d555044338a864219e (by decide +kernel)
theorem h13_15 : Good 17 9 P 7 13 t13_15 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(169,0xcb9a876543210),(152,0xcba8976543210)] 2 b13_15_0)
abbrev t13_16 : Nat := 0x90c10c3003f003f1033083c083c07c007c016c016c00f000f00
abbrev c13_16 := certify 9 P 7 13 t13_16 hosts14
def b13_16_0 := c13_16 226 0x6e7205c744d7ea6b5fa88c7caf01f2f89803f1601031806944a7a7d80691601b95805a1600ef17ea1b5fb5118370660dd39836fd601b297203c1f3721552ea554a88d33d93c0fed29db53f9f2cfe81b3fa6c57ecfc60e7a0fd1533f442d54ed71f3725806c73c112cd35bf553f047cebb6019e571d6336055101b0d4a7a11284fe1f3ae0fd1033f40656f3f00dc494ed62fad046bc189ace36ace8330a19a374091f7528ace5230a12ec1b999f99e143a18374b60dbf8c4f1646dc30818be4a138d46bf93140251b7f65549f9539015c0f0951cd02040cc7cbdf3fabc47c35736057554fc93faa90d36b2554044feaf449ae4c7cdc560764d83730566ee901dee4078d9839975672b0d80bc3cf340be5aad330ace7a233caa80daeafd262be8582aa35e81a53309f48ac185aad3663dc22306c28c11b2aaa53261b342309d481a7bab06a6a9ca4aaa59eb834da5082894ec8a5a3443dc20aa396a803ba25a15efe066d19b5617b5035485616710077760e2916ea0746df6cd1d1150d89d3506688f94133826314ca2d91590ab1154e609c45702b714568a9f0f559bd22042ad682e544ea8e0efc1f623d6262a1d15695a9b0d6cc98263444e8a5c156946a5dd68c38233162e0d951d0a233460e885d14aa3854462aad45d08a931546a89c5c88a61544aaa155438b85151a285c58a8a1d1525fa1352c20d0b083c306a30d41f7c1bf883a237443e817181ea101e0855d123a0c4407fe701b80a60366068b4d8062e4c4e38a00d 0x7000000000000001ec000000000000003c8f806f808b77c0df707f907f748840e60000000000000075000000000000003a800000000000001d60000000000000077000000000000003affff00003c3c00df80007fffe1e20075fffe0000007879beff02ff001815f1ce00000000000000770000007f7f3fc4cf3ffff80440bbbc0e7fffffffff44440e6a7ffd7d9f7e969c59c0033f3c113d13c8695a43bb698035af2c8b78892d1e71bf85e1de221adc73000000000de2013ae6a0727df3992871e068279f398881beacdef48775e540eaa64216f1143581c400000000000000ea000000000000007574dfccde3ef10c3a9c003510c110d439be1e218caaa6594efde0025efef1116eb10ee73248059890de111bffff80000000006f8ab7c3bbd46819fea8578449b303490703fcf21ffde3992402cc402f0d0dffffc0001e001e37c2adf08f551406955522cbef041863aada842d43ef3954ee63deb5ad6a2d10e7bffc40003c000d687fd7801608001c661e2dd0df1e1e0ea0ee001783c3bce699cccc9d420bda4caee6888ea7ffd8000003c00e6035292de221a229e5074599deeef004ebbfff87e7e6aa1a5ceea33cb2a631acf2b35770011170eabcee378cccd006d01b1e0f00111693aa619ab56262205cee7fffffd8787801c5fc800236770121cc2e1def0fffef203c8929085491185e1d5a57fdaa7757a21ceffff810f7f801ac96553eac4f71e0ebfbc483b3c00441c4b5e43fbccc44007728efe8ef0688801dff9f837bc8886b0ebfc43fbbfa00426d0d33781da76a0ccf2b72a9f562c6ac075dffcb7fff917e1bd6574652a55384daffd341d44b8481c573f034c94a90003cb83a872f57ccc8ceeb4b3aeccd1c00d6a1a42a9a171806d864a3aeec921843a80313116cccd1471248059880e0101bcaffb4fffc40003890703fcf01ffe03992402cc3fefcc8dfd6000bffde81dc753bff0000000000e2c4007c48000000e6a7ffd7da1de001c580027f5e22001afb3ccaa4533bb39cc0b00149ffff5ff9dea1e719fd9b9f26599b0e27d800257e00201c50000002f880001cd8665d4c42cd786f3fffffec000000731073444bbeac0ce2304554fbd1bfa83b8be220cb63e96f1d4da4d0ce3b9c801ce49fdb97eec4cc9ce61ebaefc46eb40ea868884c3fef948e77fffc0843f800d6d4012bbc48700d6a57fda58776a01c42b9a3a64425506f7aacd41777ff3a73b3ffe3d0000000e292aaac014879a0e693eeed5169ee60e68299a7794af2ece6dfffdff08c5001c65400ec400c300db60dbd1e32fced37f001dffffe10135c4444c333bf019673334de1dddadcebd004aefde220037912c20eaf3340071bb4b7c54333001becbfb4fffd9e64da35da90d5e8c99ce7ffffc000000006da8f77f56a888773adf10352aaef3e693fffffffffbff0e390de5de332fdd37c6f21a21dbcf2439ef8801f77988769d4ffffb0000000f38b61ded99feaa4871376a6d948800c37c3d6002808aa9c6785fac1c566666f135cb9d5d993f7ddc0000018abbfbc0390ed0e16b6b8558621945a9da1d800040039be5e461a8000005ed17bf3e023a00983dbe940f4171104b04750cdc47883e5bf542e23f000000d4ffb000cc002f00cca5fffc404780033d6a1723445df0e20bfe000021c80000006fc41e3c1b9bffc0039e001fe1a8047d85fffc1d00307dfdffe0cd6f2f406b8007fc35004fd862ffe085fa004188a110e0e88e58bc90c702ffa00ec89d5418d757c306e3334056acf3c20e5ffc10a987e1107f32df2066f53e95077fffbc2d704ee1695219a839ffe0e80183e184e481bbf40213b96052800046d38d40c4ee5814a00011d4375ce61146980981cb1675881db004f00d42676f70ec0041f09780f01093c1e8206627c05c1b9cf8f3839a0f050337fff800730001e01b85f9e00d61607818b07c7006e000087ab820a2c8a66666835111160bc5401f100000bc4800270cc800335557bc1a80019554888336a864219e (by decide +kernel)
theorem h13_16 : Good 17 9 P 7 13 t13_16 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(118,0xcba9867543210),(169,0xcb9a876543210)] 1 b13_16_0)
abbrev t13_17 : Nat := 0x10d00c3003f003f1032083c083c07c007c016c016c00f001e00
abbrev c13_17 := certify 9 P 7 13 t13_17 hosts14
def b13_17_0 := c13_17 164 0x46dfd9803b85fecc5803bb600ef1803ef6010257fb7f60102980694601b217203a5fedf97ea695fa88d29e9f553f05806915fa86d806e36019dd71d61601b8929e8449ae4d536295bcfbe1f7ecfc5fb509284fe5fb5058370560dbf185097567291284e3359d8cd1a8060e791850cd60dd29850e83f45458399655a6ed53901612175184ea46797982ebf5fa9a17e1de7f03ac2f5a36fb694283a03c68968d1286c4eaa966ae0d32a1c84306e5e55b132871fec11b22aa532ac186253b22bf811a89f00ac185aa3f629420a2a39b0beb41be79e120318507c5673c9552e855a6cd51cd0260ad5569b2547ea17d682401dd0ab64155b1314362f60e64d5859c5c25e9838a3401ddd2d0af29a5796efda5584c156128567418fba945451355144543ef7032a464e289c4532a26076606a91518b26c64e8c9cc10b8233142ac8cd188a2615462aa55146a2a1e52248741986258419097131e215c621c98391872584182437106a2ce8b21315833906628ca51946322d550aa8331462a03ffe88dc057622ec15262a00d381a3c7426481f1 0x5000000000000003cff00ff00180e71b700ff00ffe7f191cc0000000000000077000000000000003a800000000000001d7f807f800007f8db807f807ffff808e7000000000000003b800000000000001d5be54d43dd85f738f90a7e3bc00a924eec3f0b5cd442dcf3b87f807f8003ff84eeeb1ff31fde12103bff01fef0201de35c03e8044707088dfb5002d0010d10f3bb0b0012ffd021003d87ff780061bbe2711cb04a5594fee6bb31ac1ad227a093a87ff780061bc1e71cce056ddcf43cf3acf896f16fc66891d760ed01e30721f03cafbc4321d54cb29d5043ccd5ac2ac59cdfffffffffa027c7753feac00fbf400e28000000002875f9e55801a885f79819cc46ff8bc4e1ffb38955600aa95fa06a797fffffe8787800e31a92578d7f8114e6d360c0880aab553badd36dcde623488efc1d56eb17fdba21e65810a7fef11001cd000000000000003c800000000000001d409056665aaa4a93c923ffca0039c80079e92abd25b19858e2c52c71dcd229d37be5d3e32feef9439c25552ab7881e0de11aa9954e6f298e640099db2b83f5f9e599f4417a66be4677fdff01000041a36de12b8cd443ff639bd376d21dd686339ca8009774371cc7143685b00bfcdc53afd5e71951aed518efffffbff9dea006dd4bbceccb9edd1bc6365ae088a55e1ccebd2768842fb34be69978977789a39b6002f619c8974df2ffe84f31bb126d3422a9888c95936a17bb4ceaab14e712b551a00a61ece73ea23e2cdbe06336bba396e3d1103639900f600000000039854f864b8637ae4ef4a5ef4a2fa21c23bd836f478c3ffb0debfc9bff788778d60d11ccf0000403781768187fffe01b7da32f32ddde7638a09fff567e5d9c715f6000a981a2647354ffaaf21f10b36b437187800fefcde2a23a2cffbc4537d2e05a2003ec035882b9585887e76398afb34c6b3333d9d6c1b7a3c65fbd86f38aa97086ee74c9dd05354b2abde001cf0ff78f78c443bceae790d10e66f919c7b6ef37154a9586f9598496deecc4d2efc89486b3bc90e7286bf34f331e26d1993e86f2f0166bbd000510fffff13a8bffec0000003cdfdf91f5a2e649e4e6d02e12a220a7e0e702fffffeeffc0378886f0b619ffdff7843ea6f0177c64404228473a3626d9e5e2140e281436dee36c3dd0fba5c7f7ff3ff44700307fa0020a010c000c82ea648394ca6ad03b050c111011c212b1ac20ad6f27a208ebc251a98454a5fa00011e73b763388b96321b8774eab28351861db2511da009b41cdf807086f0e0eff0e40041f00207c0001f64162361ef083615a04637507f53378f7845ca5d0603b0a6bd70dcf2b9218a72114199432af839fff07c0041fff7da61ab41100002301c1b7f60e82d6141108fa1d46e077002d020e43f8402f00007e4e8de987ad290ac352d73503362e32e0dfd17d0cd64733335c1a8888105ffffff835012444400c62222018bbbc000d4445000373330000dc0000001cca864219d (by decide +kernel)
theorem h13_17 : Good 17 9 P 7 13 t13_17 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(118,0xcba9867543210),(169,0xcb9a876543210),(0xc8534210,0x8ba9c76325401)] 1 b13_17_0)
abbrev t13_18 : Nat := 0x850043003f003f003f103a083c07c007c007c017400f801f00
abbrev c13_18 := certify 9 P 7 13 t13_18 hosts14
def b13_18_0 := c13_18 82 0x5c1a6583a0a60e71183a2560e34424d0a4a14d17ed4209356d2d217152d8159d0413f9f583a090a67b47ff0a60b9852c98c60dd3183a240a63e97ed4136049dfc0cf8fcb8b4d8480060bb058374b4b8c9029a3e059ac982ec061218054e3661211559cda5f0fc2842ab0672c28668ac9fcc28740aca682b280ab3a0c386238c4e0a8d611a6234665dcd844cb03ac56d9c03c22b6be407b02e381ac569d808d285852328c650aca8cc5614a529445290e509c8c390a7203ff180bd2138c2338700ca00d 0x2400000000000000f67fffd800f78001c5800027ff088001ccffffb0000000038ecef026de032dde3dfffffffffe7a001d67fffffffffef981eca502ccc2107c003cd558686a788b0791f4942ae3a33e63d1ccffa43ffbffe01277126e1cea5f8a24e2490d0252de82f43bbffff4003de000711800050800ef99e1fff443ffe1c677ff00000f4bb488f2e33c01183788f80f784007bbfff844d6ffffd000000001c6ba3f30efff45438c56b8216244715079200ef0eb10f12e73b1eced94aab4da73ac1d96d71e22a4e27fffd8800778c784376cc861ab30e7bfff87fffff88d655633487044b224f74ebffbe5ffbe423bd7fc01043ba7bbcef06666ccaeffbbc75b32a8ccfffd559be6f1de26aaa9a4ceafa9fff65dde1f53b91e22208aa95a10eefd00000004eb137817fffde778a79b580021c086180007754ccd3baab54d8737fffffe8877f80e32020000bbc404075c005557379999a3ab2d88859188cfd1d4faffffffff8081cc5ad06fac63614eeb00066a1466e4847e187dd8739434257001b113da51284b06ab660b11dfdec190ef0083a05067f76c27278e2b07380261dc0121bd5c1995a0e809e21bfc1a80002100207c40344400473bf7bf83b00207e0030206a0ff2fe83d013ffc0f80103f05704e45924ccccd06a6078011130009c42220ad844444376a864219e (by decide +kernel)
theorem h13_18 : Good 17 9 P 7 13 t13_18 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(169,0xcb9a876543210),(152,0xcba8976543210),(0xcb7621,0xbca9867543120)] 2 b13_18_0)
abbrev t13_19 : Nat := 0x890047003f003f003f1036083807c007c017400f800f801f00
abbrev c13_19 := certify 9 P 7 13 t13_19 hosts14
def b13_19_0 := c13_19 153 0x7b50f60e77183a0a5fb4bd83a1360e6e47b5185fb4c1706874077ac7b242407865015617f033d7d7309618c1ce0b062a4400fdbeede0dc1854b78404a2d029a140d50184ab2613e6cfc5a813fa558373a1ffc8982e791ff24582e7b60dce582eaf60e849831882007c98315160c5fc7ff194062357d94460c61c818ae61206182eae40bc08fc9f09576c240d9f73c0bce06c90e6098987ff255f70718484e1b2e647fe32406c55826273f2ea9828ff2003fd831364078887fc9a1ebedd84845562f310188a40d35559ce061423983fc6560cfd850c440b0ac565103b940558be740d278817bb40c859029a040a68d84b035bca6c5651940b0b1010024040018507354958d572463f0c74fc31f4c298c533034e249c251c9238a46a48d451a523496306a5251b820f042e2c47982c20da42e48569429231342a6c3498a5384a6194a3294a3303d25065919b20d6509c8c390a7303d0c411f083b086503f42849a03ff180bd09bc137814e0cc1c5804af41416c81e1 0x60000000000000077800000000000001de01e003fc003de07707f7ff880007ff9dd04ffafb30ede138ebeb025e3d1e13e3defffffffffd30f03d906299aeeefc1d1d78155555eabeb2a777d25de2789e22673043443c81bc8bce21d7e214d69e6528f64cfbbd6cac42cb9e41407a1ca5dd10d1eebf85e35a226fb1cc000007bc043bc0ebbfffc40078078d687ffd780e10e11c68000104383fc80ea1c2001c205a00075c52aaee70d93347303fffcea419ba6b35887fa6b7534ce2d9ffff653bb2d3797fffdfcfb8001b7a74001d4324c88ebe6b87706f966737c1fff9851e4d8691d7e8031ef26c99df03ffbf92effe038c3ffe887fc3f8cefe78002ee986811e61fff4459e43a6727280198ac40010f3bfffc40000078d7c40003bfffff88e7bfffc40000078d68a7fd759886e09c7ffff803fc7da67fffffffff2ec123aff00000ffacc444eeb50004b004b0003b9fb2ee04dca22c39b3fa24bfdf1dea712c6d5512b1ee1e4f243ffd087fc7b8d6c46f16c508db31c7e3556f34f4348277dfffffffe97f11bcffffb03ed2ee34b740422a18838047943ffe44374cb8d3bffffffffffe237bea000d20096dc7105d196ea7721439dd2a6670d97df7d1cd6acbcbdb410418eb2e96647a24564ce6716eeff52130ac75a9d8004b95610f1dfc000373c0010ca72ffd76987ffe1c7def981ef090f1ac67109376f16f31ccefffc0000000038a7fff581f69771b58a80275719e0e9ccafffb4fffffc438966f952ffe1f81b4d7908b06f07289cd5efffba21e10c38b10000f3eefef439ffffff0100310b39813110e732d05271807fffde77fa81bfa5777e186b66b3895666588aa92914ee69d9a7755696f0e7727ffd59f87fe1c680013b8bb790ca83800000007f99c4a0aaaaf2af178e775e1fffaeba1ddc73c0003d4602226311aaa9165c5ddce312c4448cce29a9c6e7776a8888a634e4a2215114e674df75ddeaf2bd98cd7833333d337ddc9c4c00049d20de434f3ccbf44b8f334dfc16f2e67ed175a181c4aef0056a0600638a9a85f61ff5ff67188469ac97a82b36b41176f2010f67f156e20020fa950f43b449a9fa560dcffb110cd6a0b721cb80190d11a30dc0017be9a128002e149549b423877ef8007f24b7ac78126b4ca4e1ca969f6c390b3fc2fb11d6546c2ff1b63de0ff8020506b3c85a41b87600006fe259fc1b80103e0000ff4bc1b32114a8cbe707be496201be02f00b7a77f78008b2c230b07616f3901b886e80b52c05a0cc0cbe00cfff81f00207dff59e21cf03500008c0001f80c1b0e50a80d11fa8fc99ac8a66666835503c444002f01cfc1711104433110000bd5555806a2aaaa80760000001bca864219d (by decide +kernel)
theorem h13_19 : Good 17 9 P 7 13 t13_19 := growS level14 (certifyS [(84,0xcba9876453210),(33,0xcba9876543120),(169,0xcb9a876543210),(152,0xcba8976543210),(0xb6524130,0xc6a987b210543)] 2 b13_19_0)
abbrev t13_20 : Nat := 0x41003f003f003f003f003f103e0fc00fc00fc00fc00fc01f80
abbrev c13_20 := certify 9 P 7 13 t13_20 hosts14
def b13_20_0 := c13_20 71 0x204cf8812f01eb3787acd8612c8984b3a60bb1182eca204d888135c61277984ace5bece16fb3e6121ad84865612d0d84b3d2047f4812ed1b18bc6c6351fe6e07f9a060bb0d82ec9612185848496121a9848646121898484a60c6898319c611fe5848475f92e57e4bf204d64813411fe7047f9bb612b4584b1f5f87857e1e70e311c327854f0687310e323c54786867107e20dd431a863906f2187419efe0381f6fc0c07fc1017c22f82417cc005 0x88e0097666658887da30f0056f89992a984286389d802131272acecf74632c032b59db32dd99b1ce7c027fffffbfffff1037fbbbc05f026f797e084001c43806e506c844400002bcfbc015e00000efffe1136f0099fffff5ffffe2071f77780be24def30c105ff38a500d94db2121e0001cf3d83403e0ac42133a43f65c7d2c0322777d545555bc37870076f2aef00110ef5077e01343c000000000078f20d00f8667737977bc31f009a8f3306f8aa908713bb4053291260d6de9cc7c00bac0d6eeda5ddf18ee1c01d2eeeecd0ef5263e013fb44424e332c39bfddc02794ab2c6b4f32636805f6103232462b57b880083e960860c400f6bc53c8720020fcf60e15800004ea900182189785d200678c6fa60e5a25414867e827808e0ee800353ea088072ed308405ef59d924ccccc15aaaab0b6666660ccccccd06a016038aaaa019844444318a864219e (by decide +kernel)
theorem h13_20 : Good 17 9 P 7 13 t13_20 := growS level14 (certifyS [(186,0xcab9876543210),(169,0xcb9a876543210),(152,0xcba8976543210),(135,0xcba9786543210),(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310)] 4 b13_20_0)
abbrev t13_21 : Nat := 0x8b0047003f003f003f1034083807c007c017400f801f001f00
abbrev c13_21 := certify 9 P 7 13 t13_21 hosts14
def b13_21_0 := c13_21 135 0xbf6032fd9b0bf679afd9f2bf694b073acc1d063073b8c1cefb07376c1d06b071d2bf67e2fda54bf3c7ae0d02b8329afcf24beb413046d0c1cdc306dd6c1b09afc3323fe4a3071c0c1b71aa617eac185aeefff03fdc744a1660dc1957ac955ea0558be7613e6d8507355f61d52de654b67957d5960b9ed5833960dcd07ff1c6098998347560e74d836fd60dc0d8236560e8258373355f4f982e78565c346c90860d1c96efdc565b118481560988d59cac61423958e8a56736959cf41b2e6557da21ebec582ea960b9f17d685611611f3cedf5e0c1739b06df4c1b760ffe4a3d9213090843ff19304c4ebeca22b280ec24062b2d82ac743ade536ac5f20aca26c28622b28d4aca112ae48c2a5b92a4ac627f47928a9c151b8235446a28d311a4a94346b085cd078217451a2a331424a15d43aa8735442a99350a6856d0a7a30f462e80ffc602f445e82a2cd381a13f41b881e1 0x400000000000000ea0000000000000075000000000000003a800000000000001d4000000000000001ec00000000000000eaaa7fd55a9875e1c4b9b00644ade1443c9ffff6003c001e715800027ff088f01dcffffb0000000038d7fe04bdc05da0279fffffffffa65dc730847c89d3760c88f2867d8414b332e68f6fa800057fe950a9e467f566442c33209effffffffffff881cc09ffbd8421c3de77daffe2518a56f1bff7ff807e61a01acffffafd231de349625e69e3015c4717e7448175b508ce2077fe0f000f001c7afff6e9f6f801acfb2f304c0f90038f60eb2d034f634a79b0777a9d58666b3a8c22cccad54953479e38266669569998f27fffffffffd800e77f80078017c781c7d92aada7b4f4ee77ffffdfc04005b1748827ab934f0e300ffffbff9ff7379ffff5ff312cd35e88883e1a5729939a57982366f0c781d7ffff7e41c00bab4ecfb9536040c3bfffff0807780be2f001192c43c4ce68f7800780000f79e504ffafb3efd0038961400a4581e22479fe1fffc3ffc40073157feea9487730e2bbffd43b43cc4d67fffd808f8e79a6aac01552bb8110ea2affdd522075e1c7f7ff807fe8181afff800007d6262277ffffe1016e817ffef7cc0f4af8ccea0000000001c006d8b021250de14003a8000aa8c95555607995fffea039c1ce733fffec405ba0639e378b62846d98e3dd0ab77c7a29233b801ffff6785fdc71703c8447747bc48f3fbffffffff01037807075f4ffff1180fbf38b4affba4f8c03339ffdf2ffffff0035ce253cc666f1de39910e681ae320f79d55ef9a9e0f89e9ac14f53220ee8cdc772aeef000ef5110736cbfff34721d7873a54800b9e4f1911dd3d7feb74f0f000eabec01413100000e6827fd7d9e00001c5677cb4bfb1000dbd9108a0e107111c48fc002810f7f34ea827fd7d8000001c64ef9b16678199acf41210bb2e21de3cd571553c69f1668ee0800031dfa8006d32d559b1d40c41be811108d55b06a6f88ffff0f742001bd33bbebb351e59acd511028cef0f06f203bbc0dfe0a0073ffffe09f6005bf61980716e9e69bfffff7e6969998c6591a7a6666648ebffffc032cbd433afb904f10e7f0b71965cb85411f663d561c990074000cde4d094000c8d9d51ed08e37088a881278f7e78108aa1c542d1d1578e911c75aa18420e0ff0100117bfffc003f8fe88063f443c040455b2cc20dd7c090037fa07a7ba22a8668806f00008785b8618b2c2fe0d567be618f4f42482914ccccd06a80788888106f444500c6e668006a4444000e78000006a2000001bca864219d (by decide +kernel)
theorem h13_21 : Good 17 9 P 7 13 t13_21 := growS level14 (certifyS [(84,0xcba9876453210),(16,0xcba9876543201),(169,0xcb9a876543210),(152,0xcba8976543210),(0xcb7632,0xbca9867542310),(0xb7c65140,0x67a98bc103254)] 2 b13_21_0)
abbrev t13_22 : Nat := 0x14400c3003f003f103b083c183807c007c007c016800f000f00
abbrev c13_22 := certify 9 P 7 13 t13_22 hosts14
def b13_22_0 := c13_22 18 0xace830aca6c3e3efc4ff81df0fc187032c430c0e304c281cc230807702c3067e008a00d 0xc00aa39a66657739824699b5199933a3da466af008f7bd554fe92e776a6b5326667d54cf2e3db1da8057b0553bf6e0269602d0b43fda8ecc477ee802b19a6c2b2ab338a1ea000da5b3b0b70006e5fe6df8424f6791442914000000376a864219e (by decide +kernel)
theorem h13_22 : Good 17 9 P 7 13 t13_22 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(169,0xcb9a876543210)] 2 b13_22_0)
abbrev t13_23 : Nat := 0x5f00c1003f003f003f083e182007c017801780178017801f00
abbrev c13_23 := certify 9 P 7 13 t13_23 hosts14
def b13_23_0 := c13_23 16 0xfe0783472567039845877e8315cca10738c19053204ec21c803f0472127430e8181 0x16c51994952aa5553eec00013fff748c0ee31fdffffffffff13fab1d9986b5a2210ee0c853f4259ecf6dcb7685219fe45dd125405420370e5f1d87280036fd50057000368d31200e4394003f847f81ea66d22ca864219d (by decide +kernel)
theorem h13_23 : Good 17 9 P 7 13 t13_23 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(33,0xcba9876543120),(169,0xcb9a876543210),(152,0xcba8976543210),(0xc7b650,0x76a98cb043215)] 2 b13_23_0)
abbrev t13_24 : Nat := 0x14500c3003f003f103a083c183807c007c007c016800f001e00
abbrev c13_24 := certify 9 P 7 13 t13_24 hosts14
def b13_24_0 := c13_24 101 0x8dc16250a68bf22b8f8c2cc01d4b00754c01f73007de0c029b06270b8e80b00d90c034104cd56c0363a53daaaa7fbb00b1ec0098aa948a968dea5a41cb8d441a681e1337e1b024ec2569ab39a2acb9430a18836fb6b096360c0013f718996e17f8a66004c1fc0f08b08ace831a2978be1f84842157d31850733603c842bc31f1f626b33057cc28d7a0abe9e289362e23fa6b0cfab3a08bef82aff14a2b29a0e18b931303a68c65dcd848ca79860758adb380b8456d7c80f609c70358ad3b08584434a26150ca6194532a6314a428cc5c14aa2942520d8541c9839147290a511c863901fff884c70e019401a786470e81e1 0x400000000000000ea800000000000000f60000000000000075c00000000000000f20000000000000075000000000000003a800000000000001d610ffee6d0f3bb0ebde002325e188a1c63652a5cd7884431ee896b0d943bde24ebfffc0001ef00037ac0003fffe21df13dffff0000834000df80007fffbc440075fe01fe00043bc6b69988a1d7ffa4ce7b3ffec000000000e2453bf104000daa3b87f7f8878087709d7fffffffff80081cf55a65bd9ffc6ca77020ff2cc0422324f2258689f9f7c8f91e528f7f5f80881059ef5c200a3ddff9ea7704fffa02113bc369f5fffffff788871b400000a1bc44007b9bf440b7c7fbac1dfba077f807009983cd26663c7a7b9118efc4766ff1611aca3bae9243b3ffd150de043e3b80000384e7ddfa23ffffe3e6de9189d5e2269518f2975992ceecb73675eb1913c444d2aa9dd75a617aaa775ba779cd0998ae6a76f1debae6549379629ceb120046f31b1b26d64b9a4c5bc5476737fffffe8438000e3d31324a8efee6e752cd003f321cd0e3a932ef594a9b55471ecc21cd20075563ad5dcd7e7a20bc99d409732300ccd5183c9aefd0e99767e9b4564344533715e1cc587331f9ccc6cf3c9f67ff011996de9d455aa2a31553c40ebddfa60000001e6d574b46e95561c273ab3876df0b6dc95dc000ca141eaa2116d6ad87d224f23a3d7488e0d56ca1623d601e2c3952f2c70738041d02033fbb81393c71583980130ee0190deae0cca007601a027886ff06a0000f80103e201a22002380e0000f9df9dfa1d80103f00981435bfbc0b03b40cbcd0dc0001f00207c0830e88c47000009c39fffec047e9c648e72299999d0d6600caa44415b0888886eeeefbc351114110de6660001cca864219d (by decide +kernel)
theorem h13_24 : Good 17 9 P 7 13 t13_24 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(169,0xcb9a876543210),(0xcb8721,0xbca9786543120)] 2 b13_24_0)
abbrev t13_25 : Nat := 0x14701c3003f003f1838083c183807c007c007c016801e001e00
abbrev c13_25 := certify 9 P 7 13 t13_25 hosts14
def b13_25_0 := c13_25 130 0xaa8092aa022c01d0b00754c2425b00d94c03411fd012aa7fbaaa000c01fb9fcf72c01f8a069d8bff22aaa5d4a9b38b00da094f42206a3eace7628d2d2aca352b28b0ace75ae3a0281a4e2b39a2c28622b2e84ac1a5b00b1ebe6f8b09648a34abaa8eeaf5c784b1b55297d54787601b1c266ab554b3d5528734ae1183723313599fc0e06a447f400b0248481a7230a0e6780881b01e469a07adce90be1eacd2435e19d59d060996e157ac95f15997cdee36049d03519060008747c2fb4a7a22bc45d90bb1172626495c8a896541bf836db0d0ac0dea3950b08adb48d86ae20f311e281ebe187182cb2194c32d931c26321c60b885618a6320d5290c525864a176c69ac235826a88d5092a505462a21d451a8b2d1a5a1c842b7886d04c224f419880ff31c3805600ea00d342a603450e81e1 0x8c898670000201b7dcdd9e63ffff8077000000000000003ad000000000000003de0f000f000000003dffff00007bc03cde74381437f84bb84f6ff0fff100002ee3b81535d192aa8fbcef2ed1c1fc329f333bba1a18d1eab8f9a79dc1fe41fccd3333adc38003a8878430eea42c7bfd7787d10f73fffcff00000003bdf205f9fffeb6071ebbbc7cbc0032007b7ffe8000bb8000e28cb38886f76a8a756d50cdd5aaab7767b1e20001dffee0073443ffbc8002bbce2a7fd7d99956f1a6a40180f334d08db4bd549abf109583ba34ab4650ef69939bffffff421c00071c8800101f790001de054ff9ed332dbd3cdf1ffffffffe2071cf6904239992ec73bffe3fffffffc4e222efb679106220e6cd803315db0221c7a07bf5a088bdbc77c8d10210de19111dc1433665885ccd3886ed07f01128f09d7ffffffe8000811ce0081e780886201ccfffb0000f78001ce7d43eaada50af8ebfffffffff04c00e7f529f98a754ee4e66b456cba55d52a9e64c8cb4dbffa95677734008b8873f78e3fc40000000003ce6ba4cd4e2ab4f89c49a40221dddba20ead96ff7788882783bc097348880002eceeda643be7fd19cd6a4b37853875cc9c58b7f288cbbf34da2ee1aa259b6f44e72ac65857fff14e7595a66a3199a000e25cb66474666b333bf78003fcccb370df2a95f758aaa3c07558282925558001bd51a8aab554e203886fe8180000f01b5cdad2aa55578f9cde1ffdbffffe026ff5a6a1e05def58731646d1bc4ca8eedde4ef5100eca891690efd28007808a4fff88076780000002380000001ddabba3b87edc0dc4077982568357b70cc4e2295bf50b41a8bec370cfa5b1511c001e4188b4a1219fd007c317c8212f0054004014e9f4a15970b148393bd502b06f8060720000840fe52ad4470b123121eb56b615a53a50b76762a18d4426c039f7ffa16800611f77ff8007e0000ff0efef00116df14e907a9e06a01bfe00097810005bf8002569770520000fff80005f4015fc21e01e22b875c619800194b48f8330000003300000063d2cb20c4008f4e22663914cce6686aa911857088880660000001bbbbbf00d400f1114000de6660001cca864219d (by decide +kernel)
theorem h13_25 : Good 17 9 P 7 13 t13_25 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(134,0xcba9678543210),(169,0xcb9a876543210)] 2 b13_25_0)
abbrev t13_26 : Nat := 0x14c00c3003f003f1033083c183007c007c0168016800f000f00
abbrev c13_26 := certify 9 P 7 13 t13_26 hosts14
def b13_26_0 := c13_26 89 0x3003ab8e8d8dd024bf2388f8a7cbff05300776c01e0aff6723e3182fc6fec1831300788c18aa300d28c008a84cba63e75db00d223e75c04cd8caa50782fe543e7f596f2612b945656c7ec3409860dbf0ec240abf819448d959d065bcfc282c308ad2ab4ba24d7262af8caa39a04090caac7cca8e5aa86c4e6b0b4aac2508c27508571a68a432f879a5156226b065dcd815b4e306388c5458299454229b45448aa8c50a0a33130aa2955222e0150cab0afe0f7887d04e20b46085e8309a29344ae8351303a287430e80fffc82e4c500681c1 0x80000000000000079000000000000003a800000000000001d40000000000000077000000000000003a800000000000001d41e001e0003de0077fe01fe001ffe06bf00ff01eff00103ad0a670d9dd195e1d44fb30f3d43de443c83c003c0007bc00effffff10f0000003bb00000ef0ff01003dd24424bc38d31bc3ddfff2000000000712d77c4878e79a887b077f0780b50734e2be203e1fd2be333b8800000000000001f5ee7ff9b683ddbc7746c50de639911567b4bc03456690ef0e2edcee791326732753ffffec03c3c00e21804ccdb343cac1e588b66aae4499ca3cb41f000a02f21cd3dbad9969eacdde04ef6954d2728faad91e5fffffffffc220077b4f2facff8eef03a9bd447d6491cc463d93d511176eacd5079ef1fff0fffde223a9a8995b2c46eef1d4410019b4c446f1cd0eafc071de00223ca57f446803eec00ee65cce0e34a80037a4f6609cdd9cde398fffff7000000039a1d5f8089bc0044792d4b53823c0acd1dcc7fffcf4436c00ebfddffe06661d7c7593fde7597b108473411111a0fc44aa734ac4636ae646ab3ac105094de4a957b9ca100000025ff10fef0116d5f7f0808aaf37a783d2dfa416fffbf40d400c1f0123a84183e23c2a3de307e2d4b6c876876ea1077692aa69c450d03500dda6a6ea0ec714b30744700207c7f7b7c378df0130de0a1fe18f4373df4114f95fe18f46987c39000000073cb3c417960d40039e648643300207f9f2021880002160d8dd0dc0081f1c77a61af4e22573914cccce06a2224841baaa84419a0000001dca864219d (by decide +kernel)
theorem h13_26 : Good 17 9 P 7 13 t13_26 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(169,0xcb9a876543210),(0xcb873120,0xbca9786541032)] 1 b13_26_0)
abbrev t13_27 : Nat := 0x14d00c3003f003f1032083c183007c007c0168016800f001e00
abbrev c13_27 := certify 9 P 7 13 t13_27 hosts14
def b13_27_0 := c13_27 157 0x4a13f97fd1f600ee5803bb5c6a217e4715fb3f1803bc600f117e7906004c583153601a5180692600459805aa49ae4cfe819547ea1551af601a6929e843faaa5801305fe29929dac4b46891b7033f442d7c3eb3a0c80ef72069f2c1ccb203c68beb411b02bac25772de7d5b131fb0e05dfcc24fd8a246621a0ab0902a8c275150376c22c20abe2c28d5f206a92aa94bb046c8bf811bf81c0d529834322ad899023eb2b3569f3cd505c87eb87205c168069330a0b0ace82206a5e2b2b52014a05669f9b02a4778329f99d81938a33065c029c4532a26864e0ccd05328a2d16486980d129ad86af361ad1832c464a2c1918a63160a8c45190b32156322cc31b0621124260c87112e261c463885419072a0e4c1c81fb0be616ee098a437106a8404478887903de179c2d79859c07230e628cc31188729024c2a8c5550aa235442ea21504a2911409f823100d48300a8a1d981b0514526c50d183a186407fba49b1a300d500681c1 0x400000000000000ea0000000000000075000000000000003aa07fff80c43bb5e79fc0003f9de22513ac03c003c0008778ee1c201c20019c447560000000001fe007bfffffffffe110f3a800000000000001d7ffffc43c07bbc4ea400003bc3fc0400f7fffc0001e1e0037ac400c3ff83c800ee77fe7800000079c6e0001ffffffff89ec43804380000438ea883aa72954d93e754172ccb002029ce3ad52f42fab80561e7fff80005a00006f80007fffa6000073fffffffffe11003aff00ff00001fe35c03ec040003408de0b7016f520e7869e402d44990dec4151ed99c77e9f4499853cbd043cc3b355449d5bacca53c4197c1cce74ef16888913f9ec11ff887bbc2a06f7b7ff5e188f5f9bee40050f3c7414da4ed3f3efdde2753be34ad2b95db3789d4445b355ea344651ec21c001c1fc43c0772a7ffd7d9966969dd344008299a43e67741f000a02f21cd3ae5fff19e1fff135b4de0184245787e79a4774bcbf10f70e33f444263a39a4e7583443ffc37fb41bdf8580ffb0f1b9877a6d6e005df097873148266deaf1b8ba7b562553ec641a3e9dc92a65699a50f40ebb6acd4b32db46075302aa7ffdf67bd9dffffe1880000001cf68e19bd43efa638c011136acef294719ce9a253dd97873aa1ffccde637624df48000000000001c7814cd6cb32f40077134cd37c89517673acae6dee21ffd41dd9ffe2000000006f6dacc2f9bace2873e1fffe0001da24e252669136f115d9c797499450aa55853cff1001dfcf43c039e0effe2231bc3039e11001e01001d039f0000000000001b77ff1000069018ec3fff7fef0d3dceb4ae1d62cd452df757a2036208926e1520581247cb9e803f76f178e1ee0000019f0e44b3488efffa000e78801d807a965a71c3dca4c448720040fbed52943900032532d856f6dddc5c450c262e8721c1500307c04fffefe0d4000108e78786a08f40d06f7ff873fffc0035f30fc220fea6719ef88bace2d035bc5148073c4ac40c6a575ee1c81fde0198031403100107db0a020cca1957a1cd02fc03100007d5262a86bad7c13bf4002965884168c35e05e0000460040f800000317e08053b765a641feb5f04efd000a77386f8e88a1fbddc1b94d98e1990758b83900007c734827000000be28d8a587a0020fcd13820d6004df82014fe86f05ef22085f9ddc18ad7610318013cb1e09d831c4437818ef063e4715f54450582a8073f344161bcf08f086e38a7483500033d38895ce4533359e1aff82f331990660000001ba0000001dca864219d (by decide +kernel)
theorem h13_27 : Good 17 9 P 7 13 t13_27 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(169,0xcb9a876543210)] 1 b13_27_0)
abbrev t13_28 : Nat := 0x14f01c3003f003f1830083c183007c007c0168016801e001e00
abbrev c13_28 := certify 9 P 7 13 t13_28 hosts14
def b13_28_0 := c13_28 62 0x553fdd8069a4a7a117cdf1601a5102f015f375cfeaa940d3f9035555f0fbde70bc79d672d9eb0e06a9e7f400b095dcc282c2069c8811f73f81ab34fc604648ac855428225c7098c87182e215042f9c5314a0223c42f5813b00f705544aa8835806a801628a88d5921a60360a681c1129a0d04526812f0b9f143446682c1103a084402fc01d 0x1c8888d28e337800f27ffd8002580001c74e6f152e1411001ed800000000078001edfffff8f8007f801ec3341c3d38c32bc3cb0e9e0c1ca100113ddaa00561de57e06799a978883388c9753ee1a1ddf6264ce64ef4e9f9f1de10b39c5d04fe8d8d1200ee7f32acc644bade223aaf94ce6ed148778ee41132e4e192bcc1e57499a9c44a7f13891599b7aa600ee715cd802325680221dd32ccb764877514eb47ffe818000001c4709de0bf2222773cd6622242dddd89398d10759d3510e98bd97ffb7e4049e1be023011fd3184a288ba045fc1bfe7fd85ed5ad85694e942dd9d8a8634109b00e4000002f000000bc0000018fbfff000f7ee7126908ba05c13cb2c5220f740cbf8376b3bb20df34b8270005d4020003780000063ec351b1045000334725e0c69c4402fb5c1ee0dc00010fefff85e786f661ba3b45c198000005f000000c40000018f8a7483100033945c138002e046918aca3 (by decide +kernel)
theorem h13_28 : Good 17 9 P 7 13 t13_28 := growS level14 (certifyS [(134,0xcba9678543210),(50,0xcba9876542310),(16,0xcba9876543201),(84,0xcba9876453210),(169,0xcb9a876543210)] 1 b13_28_0)
abbrev t13_29 : Nat := 0x15c00c3003f003f1023083c182007c01680168016800f000f00
abbrev c13_29 := certify 9 P 7 13 t13_29 hosts14
def b13_29_0 := c13_29 34 0x6004c17cdd75b8fc22c23f81fa8ffd06fd8ef879815142a07ad2f1a56b49d683bc2b79831806222c441a82310ae68404438a0f309028024204c111839e22741488181 0x110e010e00221cd3ac6a9ffb816599a6681934400829a225de7b21010afffffe113ae0def5f00221cd39e7f0fff87feef199f4336e9f5a3868b26fbfc0bc0c3dd5915dd5c4b00207fac82d9184746ad25873d04e0a400ff48612c3fc210c1be48d11fcfa9d03759aaf86267a705602c520c7d7ff05a00008400010fbefd0b400610e7f84c312cff09c3b7287c624ef0ae10d7e03e148000029fe26342522ca864219d (by decide +kernel)
theorem h13_29 : Good 17 9 P 7 13 t13_29 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(16,0xcba9876543201),(169,0xcb9a876543210)] 2 b13_29_0)
abbrev t13_30 : Nat := 0x90210c1003f003f103d083e083e07c007c007c007c016c00f00
abbrev c13_30 := certify 9 P 7 13 t13_30 hosts14
def b13_30_0 := c13_30 26 0x6c08b2f83a063c47cee84a7b492d2113f0bfe07033d067ab49f060c5039887100f601dc0b88471027220f421a8c39126a0cc6004a005 0x3f40000047ffffc4f6f6a35494754aa4a7d9ce5e1ed3ee330b3effff0000877800de48faeddd8ce22ecf6721bcbbc04221e75352bfed0ffffed4f23598d46aa71335c43ffbfc370f0e09c29da579424ed1a8921d8000d9fb600b43fbc27c001bffd348624c51080e43f3bfc3700007c33ffefe447fdffe041e800021f7703f4591c000000376a864219e (by decide +kernel)
theorem h13_30 : Good 17 9 P 7 13 t13_30 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(169,0xcb9a876543210),(118,0xcba9867543210)] 2 b13_30_0)
abbrev t13_31 : Nat := 0x1c400c7003f003f103b1838183807c007c007c01e000f000f00
abbrev c13_31 := certify 9 P 7 13 t13_31 hosts14
def b13_31_0 := c13_31 73 0xc1b6d1fd042c1b9525a1b8c01fbafd9b2bf694b00742c01f88f9e12ace87ab3a2081a800dd0c05347d830004c1cd9a03c78c1c60307406c2839b0740055aef1e02f07e8ac84cd56c033d0f9ddcc03650f9d40c28621f899f1f2b29b3f81982581b72ee7460cfc1c6238627080fb03c22b6c0247150e261c50b88d7150ca25950b283db1a6a21d4232832106df067c41ec42d824303cd6450d860221b4616852db8c280360089c0d 0x3645811a63e69911e47c7bf83c800477cfae923ff7ffffc6427d7f129fd42a9c734f2f676ee75eab1e667d000000000000003a800007800000001d400000000000000ea7fff80000000007520ddc7a002236167b0a8d336433326747b8f32cd3daaabb547b47edddcf3329de3a89e7230cd0001003de31b9e65f99c6671df621ccd2221cd3ad800027ff088001d4ffffb000000003880000000043803cef75e00be97c47e275903ccd71618b000f2ffffcfff790001c64265abc332a113895477288000a007102f84cbc4aa8091df0000ffff4cbfb8ebfffc00030c00037c0003fffcd301239ffff0000bb8078de3fea43b7a08217e7d4fca66a199a659cf3c0000022000000750000000000000f3ab0e7756888868a39a99e5d1e6df0a42ef7248632c0961dfe0a4287d7407a1c1fe0002380082101d1eb8b06b80004753bae178dad36c394c66e1680003e0de3b40e43148b13447f9ee2bf0fd5749a06a6206c00e7870278788b58b7bb83dde1f220dc000002ffcbdf1e022a20e2019c5de615fc07c29000009ffc0027407785287f8460000fc0000031800aba3a0419f57bbf4091555330ae111000ceeef00037530ec219e (by decide +kernel)
theorem h13_31 : Good 17 9 P 7 13 t13_31 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(118,0xcba9867543210),(169,0xcb9a876543210)] 2 b13_31_0)
abbrev t13_32 : Nat := 0x1c701c7003f003f18381838183807c007c007c01e001e001e00
abbrev c13_32 := certify 9 P 7 13 t13_32 hosts14
def b13_32_0 := c13_32 20 0x601b4180682554bc1850c4554b555528778e3c02c7af79c20bece9d82e07b51ca0dbc496886d02c21c7cc06881d 0x4fffaffff796019ce6d945aab3324ec3ca264e0132b10cdbc810d3aa66abb8f113afffffffffc103039fd3d558873780bf3dd388137788877783d9fff60000003de7108419af21438626f2c0f1031023e8dbb5bb08f224de835991adbb5893ff0df0c79083afefff0c7a6e119b48aeeec000e44450003730ec4219e (by decide +kernel)
theorem h13_32 : Good 17 9 P 7 13 t13_32 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(203,0xbca9876543210),(135,0xcba9786543210),(118,0xcba9867543210),(169,0xcb9a876543210),(33,0xcba9876543120),(16,0xcba9876543201),(0xcab9857463,0xa9cb543876210)] 2 b13_32_0)
abbrev t13_33 : Nat := 0x90610c1003f003f1039083e083e07c007c007c016c016c00f00
abbrev c13_33 := certify 9 P 7 13 t13_33 hosts14
def b13_33_0 := c13_33 105 0x305d80c01f7a53db694f46b00812c1d0c1b024abe0f8374b1f36b98373146df918486046e0c929e814a13b1034e81f3bc48101e467a45469065fedf94695454d9707cbc760e7f4d8128553ebd54ffd1b95bd59c926143408106f56738185088601b89850eb4a7669582f13fab7c818fa1f3061806d061436529e8a560cfc7cea02062a52853a4a7b487c38d1ba120fc6e5a41081a8f25a36efe07037ce30ad61d0c263840bca0f309c223a607381e1c8c225a503b886d08ca85a4472ab43318584c32a36130d231a6434c1690ad311a4296c42d185a60b44968329493e20f509c9609b4583b218391872607460e9b2516cb0065e94a005 0xc68da8ce954d9ae795fba57b5866740b3e800000000707101d4d2ef5902e110ff3cbb5379c7bfffbf0eee002aaaa4555b49e6e8000008ff779f9ef6ffaa99a7665583c9fa3c1b9ffffe6714b86878cb77b4d2ff9f77b88748868f7f5e449bbc65bc2750286ed910868f79dec1153ffef8b82cebbff96fffdd23037aba745867d9b469ea2ced3fff0f636baae0cb30960f1079a6aaa67c4fa6d369cd225e0cd3141399d6a95bccceef9b762956a43331109cc00000000000000ea06fe10188e679a71a1d41d66ce678ea8004ffd619981a60d572d30eecc66f000000000000003aad529e52e6233a1d786b564b86baed877900007d0761101bded7ffab6f16f29cc413ffebc44046ceb20000fa1ee1f037ba61c3447c21e1e79678f2ee0000009bcc37688ffffffcdaebc89388087784e6870d8f07778f9a59e3cbb7ffa6026fa0e760210eeee9be7bc4b87f797c48eacf1e5dbffc40137986ed12178f679b6ebc89387003d04ea870d8f1106e79a59e3cbb7f9a6626f036f0904fbb3cd3c007800007800d65b551710bb610b3ba9dd2021de0229cefdc0040066597a6d210eeee6721e19fedef1110106821cc843bbc19e5f867036f78488906f10f28d6635120bef0d75085025f711c00c1fd5af543356a24a03b3f54243303bc1433001843fffbc2ddc1fa1680303f4118ce0e400410855b2206fff108403c1fff107ff2010d7db029ffc1bffd07e006108dff6a6688e0020fad8e7019b125e0b6000d418ae2d6c06e0c055c0e793a414fb8504fbb7cbbc3d00307c00010e6b72a03117e03e14c000029cae109da8704ba79bf60760020fc03ac3c3900107c08143e2f249090005e19910066aaaf7c35555084336a864219e (by decide +kernel)
theorem h13_33 : Good 17 9 P 7 13 t13_33 := growS level14 (certifyS [(169,0xcb9a876543210),(118,0xcba9867543210),(33,0xcba9876543120),(84,0xcba9876453210),(67,0xcba9876534210)] 2 b13_33_0)
abbrev t13_34 : Nat := 0x30500c3003f103a103a083c083c07c007c007c014c00f001c00
abbrev c13_34 := certify 9 P 7 13 t13_34 hosts14
def b13_34_0 := c13_34 67 0xba821a3d6dc39901306dd4c1b97aea146bb65e2eda04bb68eaed792969072ed488a5b18a40a1e6b3a8839a6c968deb0a10aace6d0f8fe14334d81276143a176d01073394565346121757c3f06e9423f2c2eda38fe061cbf2159404c80a81593f84812e60bafd59d06567410c19488e931981b72ee6c246581d62b6ce01e115b5f00b8e06b15a760834a16122ca94c5894a429607284e489c832101ff80650068f19 0xc1fe311cd0021de3dbbc7b74cc03b088ee07f708f8010fef1e6f0880707fe69111eceeed03bb3ffd114fad06c4cad59a274755fea000061800073a7645557844f5207bffe00000000001bc60f1196f0008689edb9d1fffdffe3743ca574d9716ee2c58effb80080000bf43791da9af5aa78d81d4961e61e5df23e47715b77777903f830f2a9203321c000f43bbffffff441a000713058882788cc453ab7d3bbef2aaadd9d497d9de00220e16775014e21f7ddde527bccd0b334d538041dfff7fffef98001ac685446f0845424ebdbeda1f795556acf781f58843aaa94a3b926ba56a5552868eeaa32babd0f6a60e7bc52ee9d1715c0e6b0378880014f8d69f10eefffd611a6755dbbdb43a5d21ed2ff90f09774f779ef30f5a13c8919d27723b4eef746735487b2ac7dbbc4426ec1dd6ae67c00cce960ea5b97cb65777b8e3b9789f45ac4ba8b713703f28022bf47fff8049139ff5aa8920b07461b8355b28588efef68c8778041d02833fbb61393c7318390ee0090deae0ccab07402f88f0006a201a4200239dfbe001dc016040d41fedfc07a0160000f800b8003981b82022c927bbbbc356111110df3340003730ec4219e (by decide +kernel)
theorem h13_34 : Good 17 9 P 7 13 t13_34 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(84,0xcba9876453210),(67,0xcba9876534210),(0xcb978621,0xbca7698543120)] 2 b13_34_0)
abbrev t13_35 : Nat := 0x30703c3003f18381838083c083c07c007c007c014c01c001c00
abbrev c13_35 := certify 9 P 7 13 t13_35 hosts14
def b13_35_0 := c13_35 78 0x560d09837354078917531361212d5367160e7f1850d640d47d53941514a85cf8e93ed2a4e4c9e6ef6ac311a06a32b4e9f2b06a8a4fc22b39e8c1cd5b0a19aace832fda326b3a8ad402efe07783e03cddcc7c6c372e60e5492a90b511682b1194a329435b61eab37a20dfc1b6d8685606f48c22b6d2361ab883cd03d7cc86341c6618ac21984b149466dc435826a909509aac054a2a2e7c63087211a4231bc0b085311e1e03ff00ac01d401a403418884e1 0xc7f482ff4ca40ccee38741f62d131b40f6e657a310f1df480f684a789562cccc075d7c7ffe77ffad81ddda5ed5a1220b669ef5240664378046677301659886aa6d14f2a96199af2220a20f6980cb33fffc00d62468088cb3350ccf66e4370768889cd3b85fbb3b4eedca6679a7481459aae65d3afd8a6b3bb35da99d46956cc43ffee8cebcd066a16666964e6c147eec20005323ba95ff87ffff6007156a0037e000a2473e1459972aaaa0073e5a668d7776006b184accc37377d24f3929d12aee90a94e603e9c217dffe3de7def1eaa559b6b84e38aa97821fff32e7541926aae95547bcf36abf06cef14732752d63897b67a1b05ddaffe8087b400bfc3519a5615711cb6ad8a0ed8679ffa10c2784a807a000000c7c8804a50617298452c000003b127f803809256fd42d06a2fb0dc33e96c54471697ec337d007c337c8212f0054a7e285a21420fe02396a96c31cb44b40720000017f77ff8007e0040ff0efeefe117861d1207a01000a6ff8005a01000a585d81480103fd0c43ec0453c005803b3fffec03ba877c83353053033c000003369de2063d2778dce45111000333ddde01ac222201980000006eeef000351114000dcccc000370a864219e (by decide +kernel)
theorem h13_35 : Good 17 9 P 7 13 t13_35 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(152,0xcba8976543210),(118,0xcba9867543210)] 2 b13_35_0)
abbrev t13_36 : Nat := 0x18b0047003f003f10341034083807c007c016400f801e001e00
abbrev c13_36 := certify 9 P 7 13 t13_36 hosts14
def b13_36_0 := c13_36 156 0xbfefbaffc1ebff1fae3fd693e30b00d28c0341300d34c033d300d94c02d50f9d66c033fafc8e2bff092ffc80be13db00b42be13c0f9b80aa522aff15294b012ff1507f4dc9fd5467f544b0955ec24e29fbefe81aa32f8ffee3bde70b00b0eaa93fbf81c0bc112e2ca5651a95970d40bcc9712006004c129d9a612ae1850c42a06a584b004b875d0299b59dfc22c23c79f9d3c063f2f7f44bdfd18a357092d430dd014bde722dac7677b0b9fd5b2816311fb9707f5489fd5527f4d8259252c188ba05e747f5712053467ee602053407f2a4158e8a53d31159a90ace881b02748190c8a338aaac458dce2e6bc3ca02004556d2206a5681aa19f863e944ae146c2298c594632916506be0f3c5f1c867109821c642a485588da1114e26914d0a8ac514ab0b161308ae10d8323c5128a8f18c8b88c743886eb0d763996092c625400a239443a8935842a3934367865f8c1a233442e810718050409fc02d107a29b4198c81d143b093430880ffbc0a603449682d1 0x800000000000001d400000000000000ea44077335a66b9f3bafe4a52153cba1d3d8ccae59a51dcb343d9fff60003c003c7160009fffc3fde4733ffec000780000e2c0013fff8443c0e67ffd80000000f1c5580028000078709ecfffb0001e000038effc140778ff404ee00000000000000757ffffffffe99771dfffffffffffe891cffff800000003c6f1a7feca6bba75e47b3ffec000000000e39c012aca22d6de3b95566a056a8d7bcefd5732bf34463001e5ff80000799a84677063df63fe003e3a7bffffe1886f717f7e7f8027759029cc49e0756044039a77004ffffaf21eef3ab3660c2996fc6871f181609deabada0f3c4b3bddac4613a9e5ff60000999a6667707f80f780000001dffff80000000006f00fefff2ffd0036c7413cca1402bc399d4f7a7a6d90281d7ae6fff4c140cc13cf97ffef0ffed400ee34d801f86f15999e78003fbff4c00cb87fed0400b000d640008c03bbd000e67f7e0000000001c407401cc95200bc3cdc033bba36d41139b2f29deddcacccdfdd0073290ffef0e6e4401143bcb444e67ffffd08000001c59ffc12ffb50034e688011433478ccef317fdd521ffde1c537600aa9781e88774894cd996231734f2fcca0cd13335e33b9e015554a98c8071043bd5472be000e37e621554d009dc752c32664340d2236ecfcd99f99360a39edd2e9552a94d44ee27ddf615572228e69a733054cb0b20e69488b2b77b94cd675bf84a441bbc6de1ffe10ffd05d03a9ffff621be3e61a96b422d5b3d20739c7e3e671fc1409dfe20000000000007780a00075c677c273866e0f2ffe1f81be8c90b2800f130da59bf44bff87fe6da1e2012eeeee063ac5770774cbbf34df34485a59a20666d35dfa1d32efcd368046e6a19ded1e0ee0effde1efd40037ccb33554cd0c0071446333b8b2cd911de9caba67e640b34eaa05144399fd0037bcef32aa2650c00ef50cd15ccf2910d7000c790ffaf4c7ffffaefd0c8b6cf00001440bec37ffffebbf4142de994788f99989339bb78e46bb3f6cf7195520d9011d555f2187b8000462867679c23bb93029dfff28073ed5e69e8450f10e16d5a04a01dd2a1424390022154af5ce238a86090d4000002f67ff8403b7043543882c3f0be0105c000000ef6917186a00100a6f747487c470e4fef0c11c0081f01c796580cfd6ffc807a0ffc00663769959106ea8df1e08ab56b6179c34bb487ffc0013cbb2ad50f4a204bc1cf477429c05e01680000031fd1009f002bff38444445fb1a33a822c5ae5619fe8804e0000017b80bc031fd1009df619e189e6211e009801f0046cb0142f0800f0630e28f06607f70067f3cc02de3761063d38c91ce455555601a8444540391113000dc6662001cea864219d (by decide +kernel)
theorem h13_36 : Good 17 9 P 7 13 t13_36 := growS level14 (certifyS [(135,0xcba9786543210),(16,0xcba9876543201),(84,0xcba9876453210),(169,0xcb9a876543210)] 1 b13_36_0)
abbrev t13_37 : Nat := 0x14200c1003f003f103d083e183c07c007c007c007c016800f00
abbrev c13_37 := certify 9 P 7 13 t13_37 hosts14
def b13_37_0 := c13_37 10 0x1f859f0ffe07830c418a073046200fc098a005 0x60f552453b33331cd5aa22221222237e7f2d35cc0f39553075fc3fffc7c024d6118621de7dd73c39513f816e000dc557650d2496a864219e (by decide +kernel)
theorem h13_37 : Good 17 9 P 7 13 t13_37 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(50,0xcba9876542310),(169,0xcb9a876543210),(0xcb8710,0xbca9786543201)] 2 b13_37_0)
abbrev t13_38 : Nat := 0xb0c10c3003f10331033083c083c07c007c014c014c00f000f00
abbrev c13_38 := certify 9 P 7 13 t13_38 hosts14
def b13_38_0 := c13_38 110 0x2ea0baba852b06dfaa4f9db06e60bb523306e9cbb4fb306c28c1b832ed99c64dfca96a22bb68faed7b6a4fc1b06e96ba7b5b0a1d06b38da96c0664e762b0616ac1a9b0a19aa5b25ab3948c284b9b02a83989510317c6c0af1b02baa5afdbf81ddb404734032040cd7c3ce6438bb515a971b864d09a96fd2bb665a9724839a7aab0b38bb68e0e6804a5c84ab39586c05e2b39e879e6734f2566ee9783cd613e914cfed1ccffcc91881c79ed585ed205f2d4cfd24fa51169d241cc86559d061ca644d783175414e82c155a8ae0ef43a247452e0ab4ac52eeb461c14aa38545aa2f045498a47148aaa155438b85151a285c50e8a33ed09ac1bf21ba41f40b8c0f5080f0488e831101fe4d35898a00d 0x800000000000001d40f00000000f0003c803c4439a00639c79fc3bc061fdbc64730001ed020000003afffe11000000003983fcbbbc00bc778eefffd120040ec003bbffffffff7e222479de023dc1ffc02207b000000001077001df84157fe210eee69efbea801dde22199cfff80000001e1e6f1832fc43bb324a7309762d32c89e6a8f254a7a837443fef0f76edc4f4d7bb7998f6b4f2be0d18ddf03bf3f98f7b9d0ff4df843345007344cd7e3dc65d9fc65da75000000000000003aebcbfbb7c87bb9e793587f677cfa932beca780d67425739fffffff0787800df44c44443c1d9207568d5aa9f33691e9df74511e8f200ee6f482c4410d45da29de0d1f78882178a2776be4486bf2c5744f24a63401400c74ccf68390dd455487de3b9ff6000000000039979857800a200aa7955e66c3d73c199bca5d6eb6ee90cd8ea7f3f7787888991c51f255cdca004638bf4fff3bec0104dfa0580061ebff7e75b4ba005499ab523a96abff56ccc55c713881db76a49360e2e22afc442d99b075eb0816a9b337447332cced12012f0c732cb3e2489973460f264799970e788911e4fb0004afc004038b04fffb50211bf39f7d800287777209d6fb36cd21dd89003c946b087cc877778ef7fffffc8000001c496b3ff68888a0077ffffffe0007800e2a1cb1145bb8c223bfc1112a4f991a1b4905ff8961990038c2cd9aef43cd7a39ebc2a1a3ddbc181d47fff77c8000001ccd32eee0cf02b3477ee7710f580b9001dfcd3523649a8834d93ffddb332d71b69700549dab01349231ff56d8aa80712bd661678b05f05ded98f09708b2d2d2950870cf0c20e5d372e87312ef000010eee031f81cbfdffc19ace5f80d7080f786a009fb0c475483078475679e1072a6238401fccd5c819bd4fc541ddc0b305e54976c0e430dc90377e8042772c0a500008da71a818b1cb029a79bc7bc22a78e550390ee510d909287c3fc0e683c140cffffe001cc0007806e17e7803591991c0de00010f57041459156670006bf7777835555088336a864219e (by decide +kernel)
theorem h13_38 : Good 17 9 P 7 13 t13_38 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(50,0xcba9876542310),(16,0xcba9876543201),(84,0xcba9876453210),(0xcb97863120,0xbca7698541032)] 1 b13_38_0)
abbrev t13_39 : Nat := 0x19b0047003f003f10241024083807c0164016400f801e001e00
abbrev c13_39 := certify 9 P 7 13 t13_39 hosts14
def b13_39_0 := c13_39 27 0x17bce16019e9806ca5f09ecfead93faa25035cd40bce9fc0fc79f9937c1e6016512a2e30db7189445a824f030220b401fc02d02420846106881d 0xe39fc1341200a007960009fffc221e07320ff0001e001e003e9cc8bec7eccf7c2cffbf3fc013abc814e6d13e30cde626960f7a7fdddee19e55e0f610010fc11fd20e3bccfd3bbfe8487b78fff0b00004ede1223be76da8bbd4308f1bdcb57a570f5b54773004766f8793709249e4ec41043c3ffc004780000063fab64daa23d4d92b0d6cab542f330ac2b0005e0006df888886bec0002d80004204e72a8ca3 (by decide +kernel)
theorem h13_39 : Good 17 9 P 7 13 t13_39 := growS level14 (certifyS [(135,0xcba9786543210),(67,0xcba9876534210),(16,0xcba9876543201),(169,0xcb9a876543210),(0xb6524130,0xc6a987b210543)] 1 b13_39_0)
abbrev t13_40 : Nat := 0xb1c10c3003f10231023083c083c07c014c014c014c00f000f00
abbrev c13_40 := certify 9 P 7 13 t13_40 hosts14
def b13_40_0 := c13_40 31 0x1769535f0fc1ca33f81c4e088f51143d40ed84ff55db41176c2c3d40e13e94444e01d76c295035223ab38d4758ceb18de83cc858903d081a04c42409435a32a0e456399071 0x3a0175538e802324f64731323b93ffd14f69ffdfe4000000007dcbb77cdb43c8836ebf677800d73001d58eacbff2814d26fdf9d600220020847ba1d711219cf5d13a9ff60000081696711e979892284504a3eb6645dc51bffe68ef7d9d7743334a001e4ffb0000040b003897028af60b4b0aeef3503b23c23c689616c025f817c29000843ed00250e1b044011c000802f3ee802bfdfff0bc040021887b680b746f0b01c8dcf2b4a88fffbff94045eed990812284000003975308659e (by decide +kernel)
theorem h13_40 : Good 17 9 P 7 13 t13_40 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(152,0xcba8976543210),(16,0xcba9876543201),(118,0xcba9867543210),(0xcab59180,0xa5c1076b43298)] 2 b13_40_0)
abbrev t13_41 : Nat := 0x99c1043003f003f10231023083c07c01640164016400f800f80
abbrev c13_41 := certify 9 P 7 13 t13_41 hosts14
def b13_41_0 := c13_41 53 0x1806ca6017c8feada34b9bcfea013586c5035cf5f0fc252e2cc7e00c6525a7d496a61805ef40bcc8d7b523fab65173ef3fa7f9fc0eab13a78c78c44c48ca313cc7b845488fa1141de9b8d27586eb0cde60c7018c2358c6283cd00288b1107a08340988281146a18164ca899d4ce603fe0388871 0x13ffec0000834b4e2eac434eea16f3af3fa8bfccf705d53439a7745ec2c5a20dc9f55686834be460f13c9600000003de00398d1c6f07c61c3559f5136cc431b000ca3c8dd933bce4fff363d8adea9e0e3d06e0ef463d95273f85ece67505558320d2a9c57c153e7ffeaccbc2b183da166a441e690003c0020d0038af82dde2a3cf2fc3df392eddd8a5f1f0ef34f4d04800331a4fa1d8bbf2772223cc1a22651dddde0de3b287691834382de7887f7007a8b77d900875d21fa2623fcef08ed11552bc306b00300a53e73f7c0477c571aa9892cb4c857d05f0a600210fb400941d2f7e7847ae638a43b671002b3d7e42b60880169ff0015d805005e7dd0057f9ffe178180085e5b19c2dd143ac8720000f8dcf1bca08fffbff4c045eedbb0c122c884441980000006eeef77835730e8659e (by decide +kernel)
theorem h13_41 : Good 17 9 P 7 13 t13_41 := growS level14 (certifyS [(67,0xcba9876534210),(50,0xcba9876542310),(135,0xcba9786543210),(169,0xcb9a876543210),(16,0xcba9876543201)] 2 b13_41_0)
abbrev t13_42 : Nat := 0x14e00c1003f003f1031083e183007c007c01680168016800f00
abbrev c13_42 := certify 9 P 7 13 t13_42 hosts14
def b13_42_0 := c13_42 38 0x126bab4a76c97c1d59ac0b78f849fe61161dfb0ff81bf333093831c462a2c1909309252d9a4f30be607dd29b85b7303290ec41ca10110b2207510c82590282110409f8239413f0064202a005 0x282e59960040359c7a8617556a1fbe6cfb8c1a6655a22220cf73ba599a65ddddf4f7ea7003cede440b3bbbfa00045eedf233d880bfff5687dbba79fd6010b000000003ef4ed2e57b3ba7c179391b4934892e9e869068960060f80925a589d511d28010007bbb9ada7045a0bc12c0082150607f6dd014c048210b1ce3cd11dfda0621c80001180103ffff4017f31382900000062f2208539a8218c035a15ef6c08318000232852888720000fdf82118157c91ce496a864219e (by decide +kernel)
theorem h13_42 : Good 17 9 P 7 13 t13_42 := growS level14 (certifyS [(50,0xcba9876542310),(33,0xcba9876543120),(84,0xcba9876453210),(169,0xcb9a876543210)] 2 b13_42_0)
abbrev t13_43 : Nat := 0x34500c3003f103a103a083c183807c007c007c014800f001c00
abbrev c13_43 := certify 9 P 7 13 t13_43 hosts14
def b13_43_0 := c13_43 129 0x5d2a451eb2647adb8f37793d390576a295da7918313860dc989cf865d37292d20e4b46f5839ff407889839b1204bcd76cbc5db40976bc95d9dacab62f612b4d59cd1565ca17c3f0a188a5b18a40a1e6c093b09636ace833f71d67410acd241cb1418458460d1a0c9a491594d0478a6157d3d85073612109fc0d8f5ec55b132960fe6b0cfaebdc0bb3b5206a380e5f90abe982409713d23cc15f32fcf0a81a8a0f8fadd71f3ec194a0e903d7c2e562581c192c3251950b0916506c2d868260d381b72ee6c0ada70836e132a4656c3571079a07af813860758adb380b8456d7c04e30584838c461c0d611a4834a26124cb4196a18c1310ac340e4a1c8c214c629485198b2294252c0e491cc6298a530c8621cc231485288e5092c1250c7203ff00cc015401a485470c81e1 0xbffffffc4000000effffffffffbc800e67c7bcbbc00003c0f7c05a000003c3c6d1805800b10df761df654769527bf5138a4d6cd39dbb85a9d43c4003bc3fbc800fa9440be9b43ceeb3b893b9a828de12ad1f6534be213000bbb3c83c037c03de1e071fe1fe02002ed103ae0f011efef11781d7ffff8003de0006f97c3fc85dc43a207b453a9110eaeddfcf2bfd40000c30000e61b67762489bb54e77fc80000000001c42226ef12000d561ec0000001e01fe007704fffa02113bc369f5fffffff78887104162220e233114f31f4eef9aaaab7675ae50e8aef3d94d2fcd002fffedd24e6c57487fbbc7e18e7d90599589967893bacd308970cd2fb0794917bb8d555a6b3aae092cc6b55568a792cfef0ffffd301be96b208359805549ec7965569c4aa144777325037b7ffd510f2a672fa7d0f62e0e64bb99130e69ae49e70d21320aef0f0e7765e5bbd5c429e21dd400000a1de400077301fffd5a1ef671dcae14ab4acd8cce77248ff843778c808f287e94b375d9bb89e739fb1126cd413a77fb8da1ea647aa0e3de3cbbd3371569c7f8bff3fffec14daeab552711007a6de28555b1ddff0ce2e61ccf42aad1b1c61dc1ffe000025c779f026515de8164e2476f959a884cf83befe8900000f019786e2eecf555ccc7732d45d09656156e2337e1fe087c8d82581fffe7001008e00a8a91c45000faf3222ea1dd0c221d2000001d8b07fee1dacaff7d808fde8679a1ff4b95b2588fc2000001fc7f440317f4cee102294cf50b7da01f0583a30dcb01685b0c01d059209be11c3fbbc037796a9943b2836a16f0007440c1fdc1f816e01074080cfeee04e4f1cb60e400f6068090edffc0dfeb83ab04604f11e000d7707e85a07fc400423b036070d7fee03b0eca195781c800821000f000dc0041f01c0001f3bf3bfc3b806c0a1a83fbbf80f400c1f000f000720380003ffff0708845000009f800005a000013b41fc001dfef00100114f7805807bd38c91ce453dddde1ac222221980000006eeeefc0351114100de6660001cca864219d (by decide +kernel)
theorem h13_43 : Good 17 9 P 7 13 t13_43 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(152,0xcba8976543210)] 2 b13_43_0)
abbrev t13_44 : Nat := 0x34703c3003f18381838083c183807c007c007c014801c001c00
abbrev c13_44 := certify 9 P 7 13 t13_44 hosts14
def b13_44_0 := c13_44 31 0x1536685a69955834b612c9159ceb614311cb8c70d8713587c0c68d872a08d445b0d0ac0de2b6d2361ab883cd03d7c826a8495282856f064209840b0852101fe80348068211 0x9d1fe4eeaf55617a8160a3f8600002991dff904bec3339e91cefb3134cc62018ffe800000888001cf2b21a676510e910fa08134b350343ecde52cfb0ac76c36bb04763e06033eebc620dcaf02100ee3f5dfcc024867d2d8a88e939868357c8212f0054a7e285a335b74d7124000002f6977053fb800000457fc37833e440efeffe0b5a778818f4e227739140000001cbbbc000d44450003730ec4219e (by decide +kernel)
theorem h13_44 : Good 17 9 P 7 13 t13_44 := growS level14 (certifyS [(152,0xcba8976543210),(134,0xcba9678543210),(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201)] 2 b13_44_0)
abbrev t13_45 : Nat := 0x34c00c3003f10331033083c183007c007c0148014800f000f00
abbrev c13_45 := certify 9 P 7 13 t13_45 hosts14
def b13_45_0 := c13_45 106 0x174aab5d41557533647ace09cf505da7d8f374560c531836bf60c551830625da7f9204d960d0cc734f55db2cd01dee60e65d1ea4e4b4689749b92ad7e5fb0ef87d674185656c1cb1a9848155da7ed761733585a5850584fa511023ea6115a52d0af4034994f3e014a079ea2a4097c39a79299f5c89c038f978f3fec82f8cce43302ae491e818e3d485034908915546235415b0d5cc1a64346260cbb9b1832c56d38218a8b06828c4514ca2c1163228df319f6b0fd0fda00d207a1134262a23122e207050a096107851c46208545180a51552228635c02a19560df83ef822209c4168c141249a0d44022188a1a03fe018b131 0x800000000000001d43c03c00007bc00ea1fe403bc0205bc751c21c3843fa1c447b1d6715fad1fb19cf2298ea052e04e64e63ddde61c05e3bc757c7c07b47fcbfbcf3f87f80bbff34cce60b4cf12c41aabc3bbdda8a92fd3b2e51f69edf445f3dece13c97d887b90ca6aaa79ede0149eb9e6a21dfff800005a001e6f7000843ff4bffc4f3ffffc002d000f37b28fefd0577ff89d5730110fc90cb34ead23fb3173f668ccf6da9089e18119801e7fffffffffe11003c870588832aaaa453dd1a3ef10042f144eec06221eeffffa03b9fc9910b3ce88223d8c1c88ea7800a839adab90e6ba8419ceffbc003ff80080d7bb955e8d43bbda4f692c3508801c4440f605b854c0dd60673bfa47ab4e229f9939c07fff3887ff7871180c6706577ff127b3fffec000000007367f825ffecf326b5d3cf667224c651de18688c1f784318777daecc06f19a66733fec0000780000e21b7f671e6878773bcc90b31e2f30f34795628fad435873bddcc787780ef776559d847f734916b11ea7d4140eccd884ad0037c54d8564c401800238e56a1a9c49cbc4a4072875b80c6d8383383f88983b442285250286e00108404823b0b06e5b3182d860320017ec1bc091477a6e711c3d329c07a800000670a8f58c1f999751b0f69e5375188bc53c0a4c75c80ce3b03f0ce8f5ce437f0f1101a85d95f039e2562062b13f00356715d01aa009b2f03019bffff806fd399c0660000fb6140419d43e6f8391c52ec2011c7fbb80375aef2062c5245e1bc143fc31e8815e2222e378085fc000403538e43c03be59e20bec1a8806bf324161bf4a404314f25020dc74f782feae0a28b2280000006eaaaf78357530c659e (by decide +kernel)
theorem h13_45 : Good 17 9 P 7 13 t13_45 := growS level14 (certifyS [(84,0xcba9876453210),(50,0xcba9876542310),(16,0xcba9876543201),(152,0xcba8976543210)] 1 b13_45_0)
abbrev t13_46 : Nat := 0x3cc00cf003f103310331830183007c007c01c001c000f000f00
abbrev c13_46 := certify 9 P 7 13 t13_46 hosts14
def b13_46_0 := c13_46 15 0x307330ac2e0ab39e8fe07f30c80690110282130403da035079e8c3402fa01d 0x6a57dc7379439a887f341400ebbcc0afcf3e200221f8441bfa7d797ff77800000001fedf5aa28173c308efa76d0f11023c031e19e0497b08b083b0d7ff40011ff8010007a008010002380000031ffd80033000320468f6aca3 (by decide +kernel)
theorem h13_46 : Good 17 9 P 7 13 t13_46 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(50,0xcba9876542310),(16,0xcba9876543201),(84,0xcba9876453210),(0xca95847160,0xabc5410983276)] 1 b13_46_0)
abbrev t13_47 : Nat := 0x3c30047003f103c103c103c183807c007c007c00f801c001c00
abbrev c13_47 := certify 9 P 7 13 t13_47 hosts14
def b13_47_0 := c13_47 54 0x3062647a72b259288acb98309648fdc784b1b612b4cf4e55614310f4e3b52c21cf4889278271769e43d3911849e0612b29848425da76d1fc3c5d7b897676d6141cd4b07f52250e5400729f02c4258451329265246a44d48b2c0dfc1b72ee7b606f25c32eea440f324e388c6198a331a24a88d437083611e1e403417881e1 0x176e0094d0388b779fe102d121a332ade3ca9f9ffd49dd687e79e47c088bb787bd0f241c1fbc440000007d2827ffdd2206669df453e89132d3e66774050eaaab3665af3e815feaaa95554a2791c398ccaf333734f3d27600c121cb903baec2e5c1199a519d4d0554450aafacd3c9bbe66ec7aa91139a095fff681600071218eccd2cd99a4730efaaaba5556403aac07fff3887b9dc7962184ab486b7a447b40100cb0fffef34f3fe166a11889f11c60000000000000077eb5177729777429dea5accb6a7c0264ea5ca708ff725394bbedd271d584923bee16c41bc031a6ae82b7771d4cd11c7f4402fd9a5853ffed72d845db9d852f71d9c9c454b5ea168ad17d86e19d6b62a23c02002198928d419f002e767b090e439136eb047d629e28720000017a4f0b9907e14be07e023fa33c0ee114400bf837f1b6386f22c00000039a222000720000001bca864219d (by decide +kernel)
theorem h13_47 : Good 17 9 P 7 13 t13_47 := growS level14 (certifyS [(152,0xcba8976543210),(135,0xcba9786543210),(84,0xcba9876453210),(67,0xcba9876534210),(16,0xcba9876543201),(0xca95847362,0xabc5432987610)] 2 b13_47_0)
abbrev t13_48 : Nat := 0x3890047003f103610361036083807c007c014400f800f801c00
abbrev c13_48 := certify 9 P 7 13 t13_48 hosts14
def b13_48_0 := c13_48 103 0x306234c18b5aec2e2bf244309576bb6812ed9a8c240c2ec900bb685aed962c2586309606c240dbf81dd85cd8484e5da7f984f9b6143118508e3d444502c2b3d160c7321a52fb7cf50e31cc87582ead40c859848453d4468f42fa3d0bddc76de970423f38205346808001923ac814d02069aa2b2881e970abb95f0e6422b47778aca32c28399e9c1a6bc3f8e6254b460ba0693c5dceb3de914922d7a0e9c9db13c6052b12283952a9c121c7bd16092472493412c93290782471683cc161239285248a6c64986921d06194a32906d2c46607a4a002a2a07a18823e407610ca07e843926126861901ff0716012b105424a449479481e1 0xa0000000000000079a8bcda286670230f28f0bbc94437a843b81df0dd6941c5d03d98c748a622d2b7ceea80580000000001e6d66f76cb298a3c77cabc2247cf73d39dc00000000000000eabd14002b6d4cece6e716ed3a35a209c49cdfbb9a87dbba77efe800116fb888cf296f94445a77aa53bd7c0000000c3be4eead2b5db2cb3b979e7665d448ea618c83c953b844693ee00a79f2507bbaa65444c7bd75c08838ed6e99df4c52f126d44cce77e828418379224473663e332917acc23aff2e338461fdac39a60b00070f4e093996893bb918ac790ef0eaeaab252a3773b857eaab2fa79a4712caebffd8853310f2aa1eedc19a9568e75807de7b9a602e75007800080827f51dd3b19939893c8f3896ff59af552d61cee78000000008149c5d76eaaa955d50e772851d52b4cb2ab9dc597f9e87bc458677a938c906ab2a1073fd47987198924a735f8000a79a825c7305a50000ee5ddb3af40000000100a35b06ffff921edd639fa06332fdc5de29d7a676669c9521fcebe55aaaad574459c5007fffa977f781cd8ceaaad4a41570ead8d66f71849e69c7516ea2e23cab8dbe954ef0acaf95e754dbb32ddc33bc9bf014a3282eda12dac72c0a7f7ff80088b7c990d8e23eb97682611437e7e59c4780f242b002d00be760a0ace01742f17e7a433802d8063a24c8179f85bfba88efd69549106d002200ee96000d808bb4e99ddc4552c3ed872163fc5f623d6546c31005b3f3082ad02d40e7c4740037fff07c0041fac1dc5e1ef29f0fe1117017805a90b80383dd559dde422cb0cc2c1db700c0b49bf9cf0ef81b00008600010c060d86be89e888f4e50f035e3761063d38c91ce45dde0001a8880005eaaaac035111300bc000000371113200de6662001cca864219d (by decide +kernel)
theorem h13_48 : Good 17 9 P 7 13 t13_48 := growS level14 (certifyS [(84,0xcba9876453210),(33,0xcba9876543120),(152,0xcba8976543210),(135,0xcba9786543210),(0xb6524130,0xc6a987b210543)] 2 b13_48_0)
abbrev t13_49 : Nat := 0x3850043003f103a103a103a083c07c007c007c014400f801c00
abbrev c13_49 := certify 9 P 7 13 t13_49 hosts14
def b13_49_0 := c13_49 96 0x2eda3abb5e4aec2b28fe1e30958e97169b09000bb65e2eda04bb24925c648c258aa3f908c2874240a1ec25982b3a08c243030a19abe1f8508560c63c9e09c2b1cf01cce51cc808d81270734d98484511f960c91be1593f81cbf27f03240970aca02ace83305d7ebf25613d23c6bc33959a485dae4875e89a7172e2ed85db83872a0c5624d071eac58248f1aa26320b8413492656c3413069c0db97736056d3841b70595079a07ae903ac56d9c03c22b6be017120e30987035906942c24596832d231826340e491c86214662c4a5114b0398652899407fe019802a803488a8f19 0x9ff60000000000719806a0034465f5a7b0a41313e0cdb3e73b59193407eaa72a7b03c3fbc041ffc207bffffe08017697cb4aa44986dd3923c9f05000030bf1139f85bb1244df88694a93bbc5a445ad07b7bec00053777910f35ca214dde7b29a5f28d778e8863167738bda8889770b7c7ba9aee2911be18d251dab35144daa09e7c7db4cc73b2abd9ecbb5110eeeff00db9e181111eee3ea3baffff52ef6e93186b7ae250996ac4eea672fba90f62e0e7ac4443a1e05d92753a6e335b52cec51ddffff9400ab65f969e999ba88b623a81000000bdd6808798010842f0cbfb38f265d6912659b5adcf6a8ffef0ee690e91e56811991b103d1c77599e3330555add9dd7afffffff8a5348c53333caac57e710d922aab5556c01dcfaffffffff8081ccabdaa6554fc034efe8018000f0194fafbffec44e604ebcdd66fa10cf2c1c475ef30eeefad1a77cb528df3ada6db6ab93cf7d049d52af5b42286fdf35a08e077e057e9b813f00194fab4063c8f520c4970460cf093205bff5402d4efa422511caa6b2487a00036d16956a1fe3ae94b188e533d42df6807c160e8c372c05a16c3007416482af847bfb68283b0ef009ef90785b8041d02833fbb61393c731839606c090edffb0dc0081f00be23c001aee0fc0b40ff8800c47606c0c1aa4faaf70f400610800f8006e0020f9df9e001dc026040d41fe5fc07a003e040e41543743847fe1f633791cf777786b088888660000001bbbbbf00d44450403730ec4219e (by decide +kernel)
theorem h13_49 : Good 17 9 P 7 13 t13_49 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(152,0xcba8976543210),(135,0xcba9786543210)] 2 b13_49_0)
abbrev t13_50 : Nat := 0x38b0047003f103410341034083807c007c014400f801c001c00
abbrev c13_50 := certify 9 P 7 13 t13_50 hosts14
def b13_50_0 := c13_50 25 0x184ab871d3a3bfc3ce053407a46f42ce87c6218c0a7c0d711900520421bad00282c10422050409fc02d0c823c3c07f8121 0x474fbd124ef9a044faca6275553b339ef207fe00001e6a1691cd760fffeb0cafc74fae15f25b2da4835af7e0981386aa04e1c1a04c023bbd30297f7940337fe7f862d2b050c59a8f760ed6294994912f90000007bfc7fdffe238fef005fcc41dc013003ecad142feb5dc6e32288880019f333c003930ec6219e (by decide +kernel)
theorem h13_50 : Good 17 9 P 7 13 t13_50 := growS level14 (certifyS [(152,0xcba8976543210),(135,0xcba9786543210),(16,0xcba9876543201),(84,0xcba9876453210)] 2 b13_50_0)
abbrev t13_51 : Nat := 0x34600c1003f10391039083e183807c007c007c0148014800f00
abbrev c13_51 := certify 9 P 7 13 t13_51 hosts14
def b13_51_0 := c13_51 18 0x566952f839f1f2ae491e81e0c34197031c830a0e308c2039c0378161427e109600ca005 0x123ffdfffdfffe207b700080008000001dc536d140f53531d4c0b400d8775bf54025a600e0b522cff907a0b6005c023df92015d96702949934c81ed8270290cff1e6e892fb1d0a076800005604642423924000000376a864219e (by decide +kernel)
theorem h13_51 : Good 17 9 P 7 13 t13_51 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(152,0xcba8976543210)] 2 b13_51_0)
abbrev t13_52 : Nat := 0x14b00c7003f003f10340838183007c007c016800f001e001e00
abbrev c13_52 := certify 9 P 7 13 t13_52 hosts14
def b13_52_0 := c13_52 77 0x5c69c1803a1600f0580694601a698067a600461805aa600f11e3cee3e02c008caa9feea8fd72fe03cbde70b00b0eaa943afe03aaa8d7b0a0b0a35832f79c8ace8c2b3a2aaa93fab28d4ab62dab397eb84babf61d5a618d35be7ce3a8e5f2aa532fe076d63b36057559d103604e959d0f360550d7879392156226514c0a895542a2a3c70989871d0e217ad41aa10503f60eef42ae03511aa21d5426a20d048208841e7e00d119a187c40ea01d01ffe314c0681c1 0x20000000000000075000000000000003ac3de05dde03e1c079fffffffffffc40733ffec000b40000e24440847f444400e7777ef700008869c76000800205bbc677a00efe10ffd20103eb49d54abc32ba743dda9d6a19e6ac351d7000000000007801ec8a1aa9095475de7704c53dbfffb0036afb96b780cbbccceffffc0000000001c49bd0d9cf519b0d3cb3fc13fbf443f8cef00fb01000101d37b105030ab421bc03d861aa5f878bf541d4437ca363cc558f3ca9b7833eccbc35cef8348837bff8bc8e74e136c88ff4a0ccf765940b3b40b9334f77c800000000001c7f440081dbc566677ffff807fffe006bb953ffab4cc0af0f22120047ddda622756b5a4988e649401de1b5b8020045d99ceb81ef75f21e6ef1ef00ff807feafe81cceaf995ee8170871ec45cb3ba34f96cffffffffffffb38a20effd100001ef3dcad33518cd0c00714d4b32b9c446071ddc000020221fc0077e14ffdeebc1f253aba907ab6f53a2bdd7da8007808ac76eef0e23f7fdf806fbc8fc835dc27671711e3ff0018806c2bca88e0020858b590ace1a5da83fca59bda1ecd32130d786f159108ae2de0a60fd97e87ac3f61c1bdea97a86ff84025fbfde5202287393831791042616690668f28f0660ad110c7d4bbc2f09eef0bc00008fec41fea5e854b22999cd00d4443e601c88888001dca864219d (by decide +kernel)
theorem h13_52 : Good 17 9 P 7 13 t13_52 := growS level14 (certifyS [(84,0xcba9876453210),(16,0xcba9876543201),(169,0xcb9a876543210),(0xcb8732,0xbca9786542310)] 1 b13_52_0)
abbrev t13_53 : Nat := 0x15900c7003f003f10260838182007c0168016800f000f001e00
abbrev c13_53 := certify 9 P 7 13 t13_53 hosts14
def b13_53_0 := c13_53 31 0x6004598011f78fbbf80dbf41dc25c97bce47f03b6b1daa38daab5de3e71d5a39159d0d3f6330521c5c406a1090442841500a81db050380e41bd8879063e037dcb08181 0x181fe01fe0003c007b2aa7ee68c187ee9dd555811973e69119ec2405fe0bb422bbf40b954c8fa7733b35d10728b145983f0ef402790d59995e49e6000777768888903c9dfef2f16eeeee079aab1fb87bf788807b934400829a21de67b1977ff3a8bbc434f25416997567777783fc4ce1d25076748979dcd228de84b0ecd2e20fc00fc0037d0d20ff111cb0fff4c047f9ffc16ebf44c31dbabc1c222e98b310d42d0b701c9f5441439000000330e2f9fff11f3f8482fed3aa1e322aaaa8661dca864219d (by decide +kernel)
theorem h13_53 : Good 17 9 P 7 13 t13_53 := growS level14 (certifyS [(67,0xcba9876534210),(33,0xcba9876543120),(169,0xcb9a876543210),(0xcb874231,0xbca9786521430)] 1 b13_53_0)
abbrev t13_54 : Nat := 0x30b00c7003f103410340838083807c007c014c00f001c001c00
abbrev c13_54 := certify 9 P 7 13 t13_54 hosts14
def b13_54_0 := c13_54 14 0x1c3ced12b0fe07f38e78d9015400a0f6c0908141087e3c3c07f900d 0x3c02b4c90ddda869e5fff888897777703cbefd777aa6669999f6d9b7513389df3bf7f780008072342f04d8097c3807c08450d61deee11fff9005b7c81c835e9d5fd8b2288880019aeef00039530ec219e (by decide +kernel)
theorem h13_54 : Good 17 9 P 7 13 t13_54 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(16,0xcba9876543201),(84,0xcba9876453210),(0xcb978632,0xbca7698542310)] 1 b13_54_0)
abbrev t13_55 : Nat := 0x31900c7003f102610260838083807c014c014c00f000f001c00
abbrev c13_55 := certify 9 P 7 13 t13_55 hosts14
def b13_55_0 := c13_55 34 0xc1b31aeda14bb60c2ed2b2398bc1aced6e1f7fc0ed12b0c27f63e71d347d88180c533fd4d667975813ec68c04396a4620a4064ac28c7b41ce8024090a48507020eee099bc07ae0dbc85680ff 0xaa47255b8d02daff500000694b0399b49f7766912fc94fe8fff7342f8ccc013ff272310d005481b7587987970887f9cc6013c86acccaf24fbbbbb4444481645feeef12eeeee0773000000000000003ea0d1f9a65f9a87c79f92bc65c61c59a67b4ffffffb03fffc3a804ffbe00b101123dc2c3e60f73855f0df5b0e3c25c2480000003946000001ebb90016808e7ed2adec4562a9728711f5a1a51e447c03500bfff00149627fe9808e5addc2ddea3ba7c22865b03a1dda0ef0b778b00887bfc03f8404580078063d53d091645aa864219e (by decide +kernel)
theorem h13_55 : Good 17 9 P 7 13 t13_55 := growS level14 (certifyS [(152,0xcba8976543210),(118,0xcba9867543210),(67,0xcba9876534210),(33,0xcba9876543120),(0xcb97864231,0xbca7698521430)] 1 b13_55_0)
abbrev t13_56 : Nat := 0xb3810c7003f10c710c70b380b3814c014c014c00f000f000f00
abbrev c13_56 := certify 9 P 7 13 t13_56 hosts14
def b13_56_0 := c13_56 11 0x7f03c28622eda1406de44b483681610642b38c07f901d 0x6808000070000001ed79ffffa000806677b4a6962d358a83babec37c313c8423fd7ff862d68d30c7a3e6b9848b2a999866b340003594ec4219e (by decide +kernel)
theorem h13_56 : Good 17 9 P 7 13 t13_56 := growS level14 (certifyS [(185,0xc9ab876543210),(152,0xcba8976543210),(84,0xcba9876453210),(67,0xcba9876534210),(33,0xcba9876543120),(16,0xcba9876543201),(199,0x7ba98c6543210),(118,0xcba9867543210),(0xcb9786524130,0xbca7698210543)] 2 b13_56_0)
abbrev t13_57 : Nat := 0x34900c7003f103610360838183007c007c014800f000f001c00
abbrev c13_57 := certify 9 P 7 13 t13_57 hosts14
def b13_57_0 := c13_57 61 0xbb3a82e9b70bb3acb062a6c1c5ab07350ac2d7306888c256e3f61d673155972e7f03a5b1baef0e0ace8aa04d64c22b0396dd612ed0354015724c7c6d19092210e0e4014293a105025e05065dd60c1c713065dcf615b679322a509403a88941308c41058207ec1ed83bb843f0406110a11944723024314e00d881a11261228039c8106407fc025 0x3f13e10c443cbbf3bf1ef2eef1de002f3dffde892bf090fa1d5c63e035a3fa60007f38000080003fde07b000000000000003affffffffff00881d49cdfbfb4841bba77fffffffc4078000f3e0000001ef10179e4fafffffffc3c438a374a261c43c6a9d45fcfff30119e103c81d94447f10edb93da4a6af143b9d41cee0a0f5aa4b8863793fbf87210ed002ef03db64977b15db90b9d763c048d00086793cb079ac7db43d8803df4af90b5f37d2a3790cd9096f8926bfffe00238002efcffd00106000cefff400390003347348564001d7f5f86ec22870540061082b98c06e1c03c2d3f4217d911f95e996908aa97717077f968970e697690adfffe001ced2d28d81165e151c0ef8f7827fe0012ea0ff0b600108c7388279fe8016c0300290d40c20c11cc3bf40cf2922f0ce003bc189e4211febbbc31ad1c616be00df4e22573914000000378a864219e (by decide +kernel)
theorem h13_57 : Good 17 9 P 7 13 t13_57 := growS level14 (certifyS [(84,0xcba9876453210),(33,0xcba9876543120),(152,0xcba8976543210)] 1 b13_57_0)
abbrev t13_58 : Nat := 0x35800c7003f102710270838182007c0148014800f000f000f00
abbrev c13_58 := certify 9 P 7 13 t13_58 hosts14
def b13_58_0 := c13_58 32 0xc19d32ece14fd0759d187ce3bab2e9f31bd031ab6509463d85f3420a43942428c0503b70e6e16dc0fb401a4234816840d063f040480ec09f050301041108181 0x107d31c8f2bbbe66902a59c6f17a082aa9e7173c332c4444449ec23e9ddf35112aa8fac69d43aaf109673be01c7506c26f486aff54b1ba07742e8b7ab12405fec0010f3280500047d1e02033f01f09f87e8006a00000a4c41a576447de0171e822916d0dc1db06f097e8904a1c40000023e527f0b6bd7c2702790863f3ffe1780003e000087e77d85a00a0fcff120b452bbc2ff7c2946b22ca864219d (by decide +kernel)
theorem h13_58 : Good 17 9 P 7 13 t13_58 := growS level14 (certifyS [(33,0xcba9876543120),(16,0xcba9876543201),(67,0xcba9876534210),(152,0xcba8976543210)] 2 b13_58_0)
abbrev t13_59 : Nat := 0x2c501c3003f103a083c1838183807c007c007c015000e001c00
abbrev c13_59 := certify 9 P 7 13 t13_59 hosts14
def b13_59_0 := c13_59 47 0x1769e45da8a54b6316120e4c9a495d595559cd1614310d80f26141cd59d047ce3bab2a2e7968c1d02bf81e08d601973c072a083c4c9949165225b2ee6c40eb15b5f203de06b15a7610b0906952428c841b0a829487284a5092836f08c214c407fe019401a505460c81e1 0x3ffc000440affc37ac0480866f08898efde1fe3fa40000007d4a205cee21e7759dc51d455c42f09d60fb19b6efa08004de9e47ffffff843bc0077dc0000003de31003efffffff0bb8000df26092c696f7788a7d55c4aac77554aef3ec52c66d115560f0796bb8f800001ab8e26103e0ee88892b1e6d1b696f777724a9ef82acd45e2aa8079ec12066bc632e36bbce78f880d5a00cf0f11301daf7f07f888e1bd9e17bfd6764811432a548904706f08524f1c560e43b81e437ab8332801d606887f178208e000086477aa807a06d84ba423800004ffe0013f0000000f7f7170f708a8000006668ee1067d38895ce453dddde1ab0888886eeeefc0351114100de6660001cca864219d (by decide +kernel)
theorem h13_59 : Good 17 9 P 7 13 t13_59 := growS level14 (certifyS [(84,0xcba9876453210),(67,0xcba9876534210),(118,0xcba9867543210),(0xcb9821,0xbca8976543120)] 2 b13_59_0)
abbrev t13_60 : Nat := 0x2cc01c3003f1033083c1830183007c007c0150015000e000e00
abbrev c13_60 := certify 9 P 7 13 t13_60 hosts14
def b13_60_0 := c13_60 19 0x3e61a007d9850587f03a817807899005c1a68505180a005038215041a083cf09824074208805f 0x15b77c8578e79a887b34000010a2d00003ed605992287bbb453df0ae25bae552f264fe403af0f8aa649ff7dee31e10dc3ba39c3a24871c0701c4967116f83b1d9ff60011fe6e919908b89a5dc1bf42440316108d00dd000000cce18e20cc000ced8f04e0468faaca3 (by decide +kernel)
theorem h13_60 : Good 17 9 P 7 13 t13_60 := growS level14 (certifyS [(118,0xcba9867543210),(50,0xcba9876542310),(16,0xcba9876543201),(84,0xcba9876453210),(0xcb983120,0xbca8976541032)] 1 b13_60_0)
abbrev t13_61 : Nat := 0x64c01c310331033083c083c183007c007c0118311830e0c0e0c
abbrev c13_61 := certify 9 P 7 13 t13_61 hosts14
def b13_61_0 := c13_61 191 0xd2e275fece5596f15ff8257fe135fece98481355297d54a1761205159742612bb184aed565bc98509b34b9dcd2e7861384cd7b5234535d7fe1255283d552995fe2a1552a2554ba98458b5528618514061427954a686137e184ae9554bcd84e1654c31d84fab61162146c4135ec0584ad160c52d7fd20612b4855f1961420146bf9611fe58457035ed457fe0f5524958512260c5313168a518dbd7e471565084d81541578995de595f91c9849f9157c618481554c1dd5501736040d5942260afa9551af554b3d595ff5779d159d456127e93302b5651a554fc935e1e559cf1554b9cd7831551e3d59ca334ae7d54a6551b129330346144f5549f45673d15501a554bc1316936127d946971567364d7b3760ffc17399a5a683e7fe3ccacad8996adab3a54ae269afc8dc989dd0acad299acf2fc332aa93f2aa34cbef83ab2dae409860ff2d62af12b05ce8996a92a9f04acea10abe2a99808102432dc0b89570aae305dc829d05c2ae2d145aa8d4548aba512b1460a864e740abc155a08f45143a3946f07fe014c1a9854f20ef010eaa0d7411eea15d48a0f545aa8ac543aa8f05722aa5506ea520bc2175446a80f417887cfd41b06f49214d561aa1340ee8b4d443a1875166e01d0d829c45198b9415382a3d43189e15 0x1000000000000003ab57732acc885035f4a88cd53377b039800000000000001d48007877fb80001cefff0f10090000389599329aaaa5e35fef00090eef9197a54466a99bbd81ccacc994d5552f1afb53366b2aaad11cc00000000000000eafffffd00787801c5000002ff878801cc959b5033484dcdaec83b717fb3e49c480c8dee19bb801cea5554acc716734fea088e776c2235812a3a0497e448e797096b29b5c5e071dc00000000000000ea2526edd0ed600d681631111b785e88f7fc40039a65bc6545af88e000739673359c9dde91499a9dd2529b104373b32cfb64bdd66b55ebb53bd9309d17749ec4de0010abe64454f13bdffffffa5fd30003de017b9415f3d801d539dd5590ec2f1aee94aaaf56b51e6f744fba8a984a46b5dd55a6aaddd6ce2ceeb1caa975d1a7dc0232ca211a0da14790ae5d12b6f1e5581deaf3d486413c85f7e6af0521af09f7c62a004cd32de1ccfffffb00780001cd3a3568ae839b1077422cedbcaa264ca7b82235408bc1332dff1bc66439a6149e026a1f3fdcd3de4dae25132a00e68d75a9ecc400221e46ab3902734208a77658bc44002d5333ad22dda234b24221d59c643fe1b037ab3c80d30ef1ffd130c794cef112fd70f167305ff78ca4853f94f26a55e1a111cd19c7fffff80000000db50ff60ab43bb78e7a88fc4c3378c0d6b93b7dbbc3b449c75bb16ae843a06704f73312d62598e3ee55a6979d52ace6255887552b1e0d66778778dfa97883b925efcb2d25d3039cd03334caf78195dee7fff00001638ac11132ddbc291b5fffffa0001e006f7caaec75621126b2a3552e3cca2199dcfffffaffff8801cd828847b4533bc38f36ab154c800bf864aa7559bde659bbd5454eeb319c3ff8000000aa3e6bc2d566911a7ecb55ba556a91277cbaae5534002ed1bd56354ee88694dda9776de443294c88ccd55ff5c7153eaaa2d540148e2b4c89a55b1229a6c47ee034792088ea88f0020c540044e67f8f7ff8007fd9c6f97ffa659a4934bf3e7ffa0000007176c005d4000088e21f02ad223355681e78866699880030a000185ffffd8697c11138e63c331bd3a222ac2e4479a77529f09cfe7e5aacf2da0a584bb788837f817feaa9999668ee2776de59a21ed379828d1542aaefc4eec9731978ca24b8e635522344298b1a45d933bb45bcf223cbae95669ba55268ee723fc884cb7734e6b1e375d0eaeecd6e8983315110e69c54f8b37af4c381adfa3ff4877aba675866699a7bc0c25c2146de7386e9c4fffffb01e000038915a68656b956ee790f953d550887747329dd8d57221e036cf35119a23b7c00ef7735eca86005d3eabfed966954d2e1164dbc9b3333afbc029bc4bbc1b40007fb80000001cc58a1df2159211f77e2d0a10720002001b936bd9c1dda1e37e421ad92c92c414866f07083201ffa01fc000777ff5e01cdc95aa198bcfa27011642ced0cfbf8402faa5a85256120fe023affbe806ed004180761d1d120e708d197220ace2da9e117bc83c86a10df0e1b96015e01d93fd440390b97916911d43cb386acffe98076000bac3c2f1021d37ff2c392804ba8723dbfc00e5e46c761cd65febfd117234c6f488a776691d623f13ff503992ef09edbbf00f08bc58ad86740158013d3a6ba87219f200201243ff7c0373bec8033ebde8535fc50435c4ddf20de06685a1c8dfb38439c53ec20de008f6100273914240014b7b80031bb995c1a89803e4000f9880005e222413fcccee0d480f530ec419e (by decide +kernel)
theorem h13_61 : Good 17 9 P 7 13 t13_61 := growS level14 (certifyS [(169,0xcb9a876543210),(50,0xcba9876542310),(84,0xcba9876453210),(135,0xcba9786543210),(16,0xcba9876543201),(0xcba8973120,0xbc87a96541032)] 1 b13_61_0)
def hosts13 : List Nat := [t13_0,t13_1,t13_2,t13_3,t13_4,t13_5,t13_6,t13_7,t13_8,t13_9,t13_10,t13_11,t13_12,t13_13,t13_14,t13_15,t13_16,t13_17,t13_18,t13_19,t13_20,t13_21,t13_22,t13_23,t13_24,t13_25,t13_26,t13_27,t13_28,t13_29,t13_30,t13_31,t13_32,t13_33,t13_34,t13_35,t13_36,t13_37,t13_38,t13_39,t13_40,t13_41,t13_42,t13_43,t13_44,t13_45,t13_46,t13_47,t13_48,t13_49,t13_50,t13_51,t13_52,t13_53,t13_54,t13_55,t13_56,t13_57,t13_58,t13_59,t13_60,t13_61]
theorem level13 : ∀ h∈hosts13, Good 17 9 P 7 13 h := by
  intro h hh
  simp only [hosts13,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h13_26
  · exact h13_27
  · exact h13_28
  · exact h13_29
  · exact h13_30
  · exact h13_31
  · exact h13_32
  · exact h13_33
  · exact h13_34
  · exact h13_35
  · exact h13_36
  · exact h13_37
  · exact h13_38
  · exact h13_39
  · exact h13_40
  · exact h13_41
  · exact h13_42
  · exact h13_43
  · exact h13_44
  · exact h13_45
  · exact h13_46
  · exact h13_47
  · exact h13_48
  · exact h13_49
  · exact h13_50
  · exact h13_51
  · exact h13_52
  · exact h13_53
  · exact h13_54
  · exact h13_55
  · exact h13_56
  · exact h13_57
  · exact h13_58
  · exact h13_59
  · exact h13_60
  · exact h13_61

abbrev t12_0 : Nat := 0x3f003f003f003f003f003f0fc00fc00fc00fc00fc00fc0
abbrev c12_0 := certify 9 P 7 12 t12_0 hosts13
def b12_0_0 := c12_0 123 0x7f6de3fb661fdb18fed887f67e3fb3e1fd9d8feb188191640c8a206439031f8817ac40bd7205ed10313c6c344361ab1b0d70d86bc8190a40c7c2063c9031e0818aa40c5420628902f707f6ea3fb741fdb88feda080f2d4080ba040750203e8106540833a041b5020fe7f67f3fb639fdb34fed9e7f6df3fb709fdb9d01e4880f2a407962040510202c8101c408321ea670f53c87a9ea3d4f61ea7f0f53fc7aa0440c89a0643503216818fb40c7ca063cd031568108b40844a0420d020e2817af40bdaa05edd0313e818a140c53a063bcf53da7a9ff3d5029ea81d0211081082408402041c1020dc81068408100fe13dc4f693ce4f653cd4f2d3c747f11fa47e51de47751db473dfc0c0fffc87f11fc27f057d85f317ca5f257c65f157c343f90fd43ed0df41fd 0xf0003e58065a08a134c29682348065082000cc7bfdd99999b4cc77e0be00ab4003efffffcffe8889a782f802a776800c64eeef4b08000348700119600da50994a1111100000c39f000df0055a0f066989da0fe005e216002fd9999559b334c3c17c01568007c955548aec6eee6f777800bf802ad07fb34c4ed07f002e58008444143ba25de18ddc00276805f80fde207f80f2c033dddf5e15556ecd7c027c0df76f10bf81ad00b9d80029326730c7355663770009da017e03f7881fe03cb00ca45bbbc5555bb35f009f0377883bc0d6805e180027d9999619aef0c3c17c01568007c89999576377734f009f037ddbc42fe06b402e76000a5d222422cd5598f8003ad00bf01ed22ddde3b33359c7804f81bbc41de06b402f0c0013bca89a529999db5808804e0000138802ffbc0251005c00f0005c443a99aa12ffff80007bffffffc3de21fa00222fffffff0f7fffffff88a1ffffc1bf57bbffd916666660cd5555686a0380e0388888e86e20780e03f03407003e6665de1c80e007888004e2000001bca864219d (by decide +kernel)
theorem h12_0 : Good 17 9 P 7 12 t12_0 := growS level13 (certifyS [(186,0xab9876543210),(169,0xb9a876543210),(152,0xba8976543210),(135,0xba9786543210),(118,0xba9867543210),(84,0xba9876453210),(67,0xba9876534210)] 5 b12_0_0)
abbrev t12_1 : Nat := 0x41003f003f003f003f083e07c007c007c007c007c00f80
abbrev c12_1 := certify 9 P 7 12 t12_1 hosts13
def b12_1_0 := c12_1 57 0xf53f8244df148e59fdba1025d82ab6c3d5029b0d70d8c684f60a7e07026b02ab483fb6fa04225026c22aaf7122741eb3745238455c8e3fce0206424ac9ea55c8540c89159290a85c815e3f3d502159464a85da7c1e06275020fe2ab634099ea04201020ca810883fb73959441031dc18e63390de461d0cf60fb03fff097866f190be60057c341f9 0xca3d10e6ef3fecdf7982f35110bc18e6c0cb33ffffd40d720669188000509c5ffffa01110c034fdef3ffffff031b7e1ddda222428de1ddde022212a6594442fbbbbe8c2300010000144c64fcccd4b333331c4ffffb032dde034b00014ecd232e35f87ff78ffff809b7800077ffff898cffffb03eeef034c25de618220be6941fffdffffec63130487c000724d214aa8cd1331366deb55732ecccae6be1ffde40000006b7bfffeccb7780d3c44233be3bc984cbbbdf2aad539adeffffb3eeef034f32aacd76cd261219aab955681cd367ddddffffca65405999a266990d2621ffdffffd81a49bc00400004134cffffaaef7779944aaab51877773482ffffd0888859b7ffff8065bbc067ba00045bc122336a9fff5687b9a06938000a97844446b7665bbbfffe8a6b7c89dde266d8cd2bffffd54f3340d6a7e081b93d35d00107f3b9ff0cd1a62201cbb4c2101ff09a949308888866aaaabc350013111000bc6660018844444317778001a88888001dca864219d (by decide +kernel)
theorem h12_1 : Good 17 9 P 7 12 t12_1 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(33,0xba9876543120),(169,0xb9a876543210),(152,0xba8976543210),(135,0xba9786543210)] 4 b12_1_0)
abbrev t12_2 : Nat := 0x43003f003f003f003f083c07c007c007c007c00f800f80
abbrev c12_2 := certify 9 P 7 12 t12_2 hosts13
def b12_2_0 := c12_2 98 0x1eb35cf53fc7acd427c6e0a4564f53c8244c7148e29fdb88fedbc545c83fa089fe6dcabed27a72e27b0213d831026808135b409778a46a8fed8e810832afa2a0405c489c47f6e13fcdd2036c9023f86c62e2af7a13e394a8b7e55c902ae44206418ac94e564f72ae3695721c2bc72fbcd59298a8598542e63d395bf036c0852b28d95944ca85ce542ef2b2921048f1031348107f40976157d80556cc7a9ff4099ea041a05569681358408410aabe9020ce80daf15503a04190fe81c565122b27c1b0d58f87c0c75a3711dc46f10dd46358cd40fffc47f0578c7e15bcc6f1539c62f58035f157834f1d0bf41f1 0x400000000001e06f80000077fff881bd1e885577a140676b85de32217b01be1ef4443de2178389ffff5de002231f305e6a21f02a9b5819667fffa801ac0cd2220009113483c00438000000dec0cb33fffffd4d620669188000059c429fffd62221806f605dddfffffea6b50bbbbbc4426a1bc0b0ca8599ad66774c35f0ffff0ffef20359ffff605dde1e69bf0015dd132cf36fffff087ff78bfb3ffbd77780ccd6f7ffdf996e0f1a4ffffb1c10e230b85de6b620e00693b44878002c04d200000000000006de1ffde3fffe206b3fffec000003cd2aad2d552d016755534ca24af98e12ef30c110e6349da243c0001f8690a554668998aa36f78579aaaa2dd991dcdaf7fffd9777801a7de1a27e22119de21f0c3f0c0fe1ddef95545accf0800000004801a5effffb3eef0e34f32aacd6eef661f8607e3a59ac5559b034d7044080002ecceaaaad555579667fffff7bbbaccbde15310ffefffec00d30c0b937800800002869f55554eccc96634aaa95cf112a6312aaad461dddcd3c40003c000000d69fffd6222180652bffed3fff100d3f7bcfffffc00c6408447fbbd000d7bfffc4008778c687ffd790de111a500002fef11001af7fff880007818d0fffaf2eee1034fffff053bbb4be7000152f0884cd677ffe00000001a5fffeb43ddde30ea65c657842ce694089dde266d14d20ee0f97fffffff9488cfe26669d97d98c75bb32d6eb3bc1a414f38ad581a6cb000084b4cb85a8d03506750f9bf0e47400400447f7603f4591d5555706a025c08901e221dc17901fdc0b8cc4483108888062eeefc035003c445000371998000720000001bca864219d (by decide +kernel)
theorem h12_2 : Good 17 9 P 7 12 t12_2 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(169,0xb9a876543210),(152,0xba8976543210),(135,0xba9786543210)] 3 b12_2_0)
abbrev t12_3 : Nat := 0x47003f003f003f003f083807c007c007c00f800f800f80
abbrev c12_3 := certify 9 P 7 12 t12_3 hosts13
def b12_3_0 := c12_3 66 0x3d6611eb314f4e567a99c3fb661fe550ff34a7a9ec3fb681fd044fe80a8134627b06204d25025ea7f9a83fb67a036c9025d88101f3d4f69fd039020387f67f7e06ab9206c61c7dc6ac9fa55c752ae469b0d10ac958542d42a17615946ca85de81891406d3204081020e27a72e408382036bd0267a8106d408321b0214aca305650040c7107658cb4e6d18f40fffc16f25bc35f257834f2d387437d0bf41e1 0x200000000000003780000000000001b63de8887c651146f7305ddbb0622a1bfec00012f04c88db0000000000000378f7a221ef0c481b7d02f3195450f4dab0cb34f334ca0d67e69980000059a5787ff790000001cd9a99986666650da65666799999b0d67fffd80f78f79a6fc0057784b404da07ffff843fbc06dd9ffdebbbc6606b53ffead487334d3c0003bf34cc0c709779871be681a49d1222cd933334953ffab13bc378debc0053f90efbcd7b3ffbd7334cccd72aaae91333346526fffe120d11536bfaaaaa55955135bdffff665c39a69e22119de1f20c2058085e777b987c288349a000000c851135f32aacd6ef6e6102c042cef000f7bbd54d6621ffdfffffd9a54bbff95deef434895556a30eeee690f00000032dde36a9fff56816000697bde879a6658633e42221de1bcc6bfffffffffc2206b17ffee9103334d3bfffc3ff4c00c7ffffffffff844d671556a99b3344d73fffffbdddd665ef00ea0ffff553aeee35829e9159e024d94015a25a224da31a81988017f06fd78c91ce455555601a8889805e0047ffff006a0044444c00370005c4660001c8000005e0000001bca864219d (by decide +kernel)
theorem h12_3 : Good 17 9 P 7 12 t12_3 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(169,0xb9a876543210),(152,0xba8976543210),(135,0xba9786543210),(0xb6524130,0x6a987b210543)] 3 b12_3_0)
abbrev t12_4 : Nat := 0xc1003f003f003f083e083e07c007c007c007c007c00f00
abbrev c12_4 := certify 9 P 7 12 t12_4 hosts13
def b12_4_0 := c12_4 69 0x3d9439b2f789fd187ff4f3ffb99eca40f53f829a4d4012120089c534647f6de0b3609ffda449ad429a5640125952de0f6ad0801d614cf09ea814fedbe8189d2b28c9ffda8d97cc4f60a40c849593d503224564a4365f393fa54f651e54b6f2ae471f077f6e83ffb90935cc82fd87aa04361ae1b3afca85dafc0e041f8aca20818ee40843859b28fedce30e653915e4339307631914f60fb03fff09f4644f98015f197c341f9 0x1c644473c000410e3f8c78eef4014c7ae1789a885dee6d40000000000000e2c07bc3bfffd40d6bdc659e00037c6df0fde21fffef236b32fccfffff531d3330cccb77acceccbf33ffffd4c6d3350cb3488acd724439a00020865ebbbe460000146b4441b9ffffec63cdbbc65fffdf86b665f99ffffea63e691100000d17d90feefffffa98cbbb4667dddd867665f99ffffea6393b0ccb0441acd22f708f80000df1c7c3ffc3ffffbc8dafffffd0888601a578007af778271aca2ccb0955527a6f9042f7bbbbf8c2542c466b3335b9c4fffffb32dde034ac000013348880de7ffffd9f77781a5000013c1107034897ffe7ffff799507778fffffb18c4c12f10001c934abc4321c4cc259b7399a66000082677eaaa69d999d4d3c003bfffffc4c6c47b83ffffd3cd7ffc221e0000006d47ddbfffffec630c4eeed1334ea6be0000042214263ccbf337bbbf8c27340cc000104c67a66669d99998d60bfff5e2222166dfffffe196ef019d56000a978222a6f5dffffffffec06b865bbbffffca631076670eb121ab680103f9e4ff067c3b020c4a1cc1c1c800821ec207c07fc26c524c2222219aaaaaf0d5001722180063111110c5dddf786a20788888001dca864219d (by decide +kernel)
theorem h12_4 : Good 17 9 P 7 12 t12_4 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(33,0xba9876543120),(118,0xba9867543210),(169,0xb9a876543210),(152,0xba8976543210)] 4 b12_4_0)
abbrev t12_5 : Nat := 0xc3003f003f003f083c083c07c007c007c007c00f000f00
abbrev c12_5 := certify 9 P 7 12 t12_5 hosts13
def b12_5_0 := c12_5 110 0xf53c87b26f3d94313fa38f651224d01126a91ed57cf53fc4fe743dab1153928a96e454e2f3fb6f1fdb88a02ce6cbc6126b695394ca96f454dde3cf519ffc04ffe9c7f6c73ffa89ffd48ffed27f6e13ffb615946cffeda7b28a27b0213d8310045429a352a5aba0089cd97c0564f727f47a00908533c880245400ec9592989fd2e29a502a5b8a00758f53fe6b7fa2ae44157240aca487eb86400731405c0f87a0bf31e7a80a85ce542ef20bf72041ec2cd52166c440c4d159448aca26818eb2b27c206418d9d72564a7365f0bcf3298f140830106af8fd706fc0db0d588358e7cc657135c4cf10dc457530d633194d47358c540fffc47f05f4c7d1571c64f58035f157034f1d13f41f1 0x80000000000001b40000000000000da8f43b2bbd0a033d70bc4d442f6035c0000000000000de000000000000037c0000000000000dfc087780003c0c73e43a978415465ae1789a87bccc6b000000000010e36f001ef0000e131f0ca778cbb1b0ced3350cb344694d600000000000006d9221cd00005032c0ccbb378845cceb64d2310ea4c9a5fe1100000a0f34f001eefffff131f0ca778fffd6ccf2761996000549a4fe10fffffffc3480000000000001b7800780010ef18f87ff87ffef111ac0000000000000da00000000000006de001e00001e063e1ffe1ffffe206b14fffaf1110c036eb00050eeef4035a01ef0efff60035e344411cccfc49b40b0ca65623359999b0de00000000000006de003de0043bc6387fd0890de1119c41565ce231ebcdbaaaa1e20e178c7098008668bf11a7f9ffe800142267fffe0017778019e0001ffe888801affff8005dde1e671f003fb0fffff36c2600218221cc69fe7ffa00000619f800f780007818e1ff4225ddc2067807cbff441c00d32b4c99555a2d9a60fffffdeec2e34c302fbfffffffff10c629ddf35d99a9cd7fffc0000000f33801f2ffffffe535b569932aaaa5135aa22365552eecce365bbc600128a6d56b4e87132e886b8605d977ad976665f34ffbbbd0000030ce4aaa556f10b39a56aab5521d49934c000000001400694fffaf1110c0329600095fff88069400000bdde6006b7ffffe8877800d28000017788800d67aaab2d553571a42aaa52112148ca00000a6883801a5fffff1000a0034accdb77fffd14ce9cc8cd43de9933b666ba66c7bd31b598ef0aab3546913348880002ecd2033332c4ce4d1a7fffffffff404cb5a15e1ed31aa5a42ecaf01c8000210f3101685411419feff00b6a1f37c1c8008211cfff00011cf147106ac5c65c1bfaafa19ac8eaaaab8350125c0b901fdc0b9104483188888062eeefc035003c445000373330000dc0000001cca864219d (by decide +kernel)
theorem h12_5 : Good 17 9 P 7 12 t12_5 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(118,0xba9867543210),(169,0xb9a876543210),(152,0xba8976543210)] 3 b12_5_0)
abbrev t12_6 : Nat := 0xc7003f003f003f0838083807c007c007c00f000f000f00
abbrev c12_6 := certify 9 P 7 12 t12_6 hosts13
def b12_6_0 := c12_6 88 0x3d9139ec9dc4982e7c7ded3fcf6a9a7ff093ffab93f8b0f53d84fe943ffad9ec9e0533da802272808209342900460801e23cf50153940a96f454e352a5b01fade8531f47eb86280b69ffc28fed9e7ff5a3f5c1a003bc9ec1854b5f2b280a06244d96fc4fe972a58795379ca96ee79ea32ae481594cdf81b5bfd059984aca6c417ee2a177bce3565182b28d93f9f4aca00564b040c711592bcd979e54cf44082b905f50e32da4ae9299cb2b29acb192d85a6968e5a1b7c25b18688da29e8061d80fffc17d61738601d7034c1d0d841e1 0x200000000000006d000000000000036e1e006519a000691e1ff9ae660006b00000000000003680000000000001b40000000000000da828085e9996669c7d7f7a1666a209ac51e87657793e46fe60bd3d4463ef36b02ee1dff5000359fa25c2075dde693ffec0102c000d28400c42f08cc0d7c087780cb340c7fffe010fce122379fff6005dc41a6960049dda21de66bf0fde220001ef36f001eefffe1131f0ca778cb5b34cfc0016f7fd3001a799a2a79b066667fffe0000000019e0002000000871ae488733ffd3c8cbebbbe46066fbc6dffffffff9e2246b000000000000036ffffffffff0881b7fff80000021c6745e9e90a666218e3a858abc66855c37f5ffdd0330ddd359fffff63de000699553fe7feaacc326d5a906f43e1a52d01a3332cd934b3fe943ef1100cecf005eed10ef337911ed1100010435c66993289989135effffffffcf431d7c443c54cb221b7778788888e2cb998f06cc65c6128cce1f267334d254446ca2254f1a69a2149a266684da659a735d999acd629fff5e221a006d2c0012c00102cd27bff846579a665d84007bbc265c6b69fff6a2297826bfffffe08700019d8002775722018c4fffc014cbc034a633712bc3891359cc8de43e88031b6666159a399a35c041fa16f240bb5e1a2d3ed4490005f39bffc004730a6766911c00010ab48b4839fdffdffe11c1fdf00ccc3bf40ce2e32e0ce8f0905ae1ee0a600000189a3b8419ed9704fd7812916455555601a8e82e000baaa66619bbbc000d4445000371198000722000001bca864219d (by decide +kernel)
theorem h12_6 : Good 17 9 P 7 12 t12_6 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(33,0xba9876543120),(16,0xba9876543201),(118,0xba9867543210),(169,0xb9a876543210),(152,0xba8976543210)] 2 b12_6_0)
abbrev t12_7 : Nat := 0xcf003f003f003f0830083007c007c00f000f000f000f00
abbrev c12_7 := certify 9 P 7 12 t12_7 hosts13
def b12_7_0 := c12_7 24 0x79ea0400fd1fae0ca96ee54dff40c3b1595a5f81ab28c3cc30fced0d703614d1534c4d8c344cd047c41d017e01d0d041c1 0x387800f780e6911c57ffff807f08801ce000007f8000001cc61ff4225e439a6f0a801dd11de089bc208887879888938af8887877777735fbfbbc0f780088de3fffffc21ffde37bb54944c3b8c2db434986b88248002e5835e0c780c7f837fdffc16d710f106f000000c4e16e20cc0006f7078270005fd6824a2c8a2000001bca864219d (by decide +kernel)
theorem h12_7 : Good 17 9 P 7 12 t12_7 := growS level13 (certifyS [(50,0xba9876542310),(33,0xba9876543120),(16,0xba9876543201),(169,0xb9a876543210),(152,0xba8976543210),(118,0xba9867543210),(84,0xba9876453210)] 2 b12_7_0)
abbrev t12_8 : Nat := 0x1c3003f003f083c083c083c07c007c007c007c00e000e00
abbrev c12_8 := certify 9 P 7 12 t12_8 hosts13
def b12_8_0 := c12_8 99 0xdcace7c3853e1cf9f2efcf981e7cc2b3e1d01f3c0cf9d2e7cee83e780099a88f98187cc103e1ce1f3a50f53fc7a9ff133871f30a8a302a7cc273e772899bccaca2455c882b27b9fdb68300ca5182f28c1815946cab920564a6408302041ecdcb0451a9c27b061593e1031d651b08287d2a06418ac94e6dcf728d889f3690f0a0450fad2b289a06268a3070fc0c5ffe44cb5e6c3563e1ef09fe69e592a173950bbcaca4842904218b610d17c8630e1804a36e7b146bb4dcb026e85a21a3410c619c79a18c7af11ec45b3125d697165c58f10dc58358cc69352cd63151cc40fffc168f58035f156034f1d23f41f1 0x40000000000000da00000000000006d0f01ef00221cd36ffffffffdef1335bfffffffffe21e71605a5dbffea006b4fd3d11000a01369ff60007ddc3c696009fff8243a46bfffffffffde406b3fec000bbbc00d2c01000344cb78d600000000000006de1fc3ffffbc446bee485b558005bc1577a4aa9e063077110aef3c40d28077fffffd801a6e14bbd4435f0349e1fe439fffe20717fff8008000001bfb9126ecd0016cffafffef11001ad7c4b76d11103cdbbffbc8000780c7c32dda32ec6c33b4cd225cd11a5359fffffffff60035f245bbe0014a0690dfa659ffeb606b7f8000800283cd3bffbc7ffffc4c7c32dda3fff5b33da6698ae000529b600000000000006f3fffe3dffec006bb5dddcf511aac36c43299952223a0df9957cca66666c37ffffff0877800cf6ccb34f788938d693f8fbbffd684d7fcef41000a1133ffffff0bbbc00ceffff7ae883801a5eccb77800253cda00a8000000029a5ff9ffffffff1349de7de00015e61fe77a080000619ffffff85dde0067db21cd5d1104f36c53baa955557b1b6d140010002a8cb534dde0aaa2b1a54a2887556000670000887ffd8019c5a5aab5555003494b4aa955562c6983fffff7bb0b8d30c0befffffffffc4319511b12eccd366912653ebbc42e66bc8921b550c3632e8cccb733218ccecd226dd93002fc3760219a44b8694512a6a655140d2baed5519aaec8d600000000000006d1699aab5553f1368a89327554c98696aed9b15566a8d2951264e266958d759891a3c318a5a59fff100ec3c4385ac1dc3dc423b74c73c784900007f89790ac3a09a0cec1b35a1cc00c211cffe00011cf1bf106ac5c85c1bff7d1cd2117af11331c8aaaaac035444400bc111100cddddf806a007888a0006f330000c60000001cca864219d (by decide +kernel)
theorem h12_8 : Good 17 9 P 7 12 t12_8 := growS level13 (certifyS [(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(135,0xba9786543210),(118,0xba9867543210),(169,0xb9a876543210)] 3 b12_8_0)
abbrev t12_9 : Nat := 0x1c7003f003f08380838083807c007c007c00e000e000e00
abbrev c12_9 := certify 9 P 7 12 t12_9 hosts13
def b12_9_0 := c12_9 35 0xfc0df3bb8f9d4051aa53c27f9f36b4f0a04818e22b28c157241c71a8c1a946c38a1f5a69e5928cd9150bbcaca6651af336377828becebb050dbe12d8c3492d21b41610c8471f03fe01d603481d 0x17f7c6ef1ccfc00e27fd8001771069a60000000021ffc6f580200067ff7a9bfff800000021c67e0442bbd0002ec3887322203340dfd0800895e12089c77ff78ffff0898f8800000000001ac648b77bffd800da0041fffdffffde7549fc7de00140a6bd95a09daeed59ce2d7555aaa800184ed45551e250e8dbbffffffff3d0c7c08933574ea886d1d72af1a3397c2e2e1d5e035dfa202b6078808811d04c5b65b12e8f0905ae1ee0a7fc37c2fe420ebfbffc3169669863d6bbd98e45998000620000001bbbbc000d44450003730ec4219e (by decide +kernel)
theorem h12_9 : Good 17 9 P 7 12 t12_9 := growS level13 (certifyS [(135,0xba9786543210),(118,0xba9867543210),(33,0xba9876543120),(16,0xba9876543201),(84,0xba9876453210),(67,0xba9876534210),(169,0xb9a876543210)] 2 b12_9_0)
abbrev t12_10 : Nat := 0x3c3003f083c083c083c083c07c007c007c007c00c000c00
abbrev c12_10 := certify 9 P 7 12 t12_10 hosts13
def b12_10_0 := c12_10 33 0x206418e20728106040c4d1cc995031d6729da23f351cc928e207065176399ef1cc990e63f27353d39a689cd48890296fc0d203588fcd247e4f394ec9205089024e4cc5135c5c437103ff0f540341f1 0x2400bbbbffdc00d77fe88880156f1a7c7d110f6a2888da7c2ef2c952800d6183d10d3769000e67c2eef0897000d7001110c000000378171996eec9801b7ac6511acd1dac38b192bbbc000e8cdead5555b333029a4a955554999afb38af4fff63eeea035942c0027044580debd40000fbba94d64faffffc1215b37807fffffffbc00de7ffffffffffd8d61ca00007ddf5e6d43d554e9327526be8aaa7552db199d632204e68ed61ad8a978000009466f5ca000065bb4a6b08b45713186abb6af7dabdb08edd4684681243bdc41c424fa1e62279157777806a199a201b88888001dca864219d (by decide +kernel)
theorem h12_10 : Good 17 9 P 7 12 t12_10 := growS level13 (certifyS [(152,0xba8976543210),(135,0xba9786543210),(118,0xba9867543210),(84,0xba9876453210),(67,0xba9876534210),(50,0xba9876542310),(16,0xba9876543201),(0xba95847362,0xab5432987610)] 3 b12_10_0)
def hosts12 : List Nat := [t12_0,t12_1,t12_2,t12_3,t12_4,t12_5,t12_6,t12_7,t12_8,t12_9,t12_10]
theorem level12 : ∀ h∈hosts12, Good 17 9 P 7 12 h := by
  intro h hh
  simp only [hosts12,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h12_10

abbrev t11_0 : Nat := 0x3f003f003f003f003f07c007c007c007c007c007c0
abbrev c11_0 := certify 9 P 7 11 t11_0 hosts12
def b11_0_0 := c11_0 67 0x4841c58fc0af1f28ee84952091378b36028ef1495329139cb364aa86e52eb0a469926a72a88952ee6a470526b4aa89252ef8a472926b92a89552efea473526ba966cc489d492a71477a2b114556c4a6931588eaab6b534aaa68c555a3ab0f956240aadb94d2c299e0555ecac2a0af20963f348422f81ab6d0e1eb8f5a7a73d07ffc37c3bd1d78eb1f4cfa57d27e8df45fa1fd 0x221a000000055e0000000fff777a00000018c3800000009ad0000001f84300000000aff778cc000000c61c00000004d68000000fc218000000057fbbc6600000063e000000043e0000001e83400000009fff7888000000c7c000000087c0000003d06800000013ffef1100000018f800000010f80000007a0d000000027ffde2200000031f000000021f0000000f41a00000004f5fbc43ffffea63777800000015f80000007bed00000002799a44400001661e0000003be000000022fffe1100000031f0000001df0000000114ffb0043ddde30b400000008fc0000001fb00004bc222231f0000001df0000000114ffb004eeeef30b400000008fc0000001fc0000962220c61e0000003bf77000000015cc111100000b30accccb3333366190c031278d32c2022013800004e200bf6e22663915dde0006a000360000f88800006f30000a440000037000000bc000002fe000001a8000005e0000001bca864219d (by decide +kernel)
theorem h11_0 : Good 17 9 P 7 11 t11_0 := growS level12 (certifyS [(84,0xa9876453210),(67,0xa9876534210),(50,0xa9876542310),(33,0xa9876543120),(16,0xa9876543201),(169,0x9a876543210),(152,0xa8976543210)] 5 b11_0_0)
def hosts11 : List Nat := [t11_0]
theorem level11 : ∀ h∈hosts11, Good 17 9 P 7 11 h := by
  intro h hh
  simp only [hosts11,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h11_0


theorem table : ∀ i j : Fin 11, bit t11_0 i.val j.val=true ∨
    (i.val < 6 ∧ j.val < 6) ∨ (6 ≤ i.val ∧ 6 ≤ j.val) := by decide

end OMA.TriangleCover

open OMA.TriangleCover in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
