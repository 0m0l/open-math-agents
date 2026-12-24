-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1
import Mathlib


/-! n=6 certificate -/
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

abbrev P : Nat := 541065248

def hosts11 : List Nat := []
theorem level11 : ∀ h∈hosts11, Good 11 6 P 12 11 h := by
  simp [hosts11]

abbrev t10_0 : Nat := 0x1e0019001900070007038003800260026001e0
abbrev c10_0 := certify 6 P 12 10 t10_0 hosts11
def b10_0 := c10_0 29 0x58303b03702f05b05704f06b0670734214253a33c324111911510d10910511109909508d08908509101f205 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402f0e05fc55785bfffc25911023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_0 : Good 11 6 P 12 10 t10_0 := grow level11 b10_0

abbrev t10_1 : Nat := 0x1f0019001900070007038003800260026003e0
abbrev c10_1 := certify 6 P 12 10 t10_1 hosts11
def b10_1 := c10_1 29 0x58303b03702f05b05704f06b0670734214253a33c324111911510d10910511109909508d08908509101f205 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402f0e05fc55785bfffc25911023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_1 : Good 11 6 P 12 10 t10_1 := grow level11 b10_1

abbrev t10_2 : Nat := 0x1c001a001900070007038003800260016000e0
abbrev c10_2 := certify 6 P 12 10 t10_2 hosts11
def b10_2 := c10_2 28 0x58303b03702f05b05704f06b0670734213a33c311911510d10910511109909508d08908509101f409205 0x554470af81bfc15dde412f037f82bf7c825e06ffe10974447c2ff175c16ffff097ba2205bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_2 : Good 11 6 P 12 10 t10_2 := grow level11 b10_2

abbrev t10_3 : Nat := 0x1d001a001900070007038003800260016002e0
abbrev c10_3 := certify 6 P 12 10 t10_3 hosts11
def b10_3 := c10_3 28 0x58303b03702f05b05704f06b0670734213a33c311911510d10910511109909508d08908509101f409205 0x554470af81bfc15dde412f037f82bf7c825e06ffe10974447c2ff175c16ffff097ba2205bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_3 : Good 11 6 P 12 10 t10_3 := grow level11 b10_3

abbrev t10_4 : Nat := 0x1f001a001900070007038003800260036002e0
abbrev c10_4 := certify 6 P 12 10 t10_4 hosts11
def b10_4 := c10_4 28 0x58303b03702f05b05704f06b0670734213a33c311911510d10910511109909508d08908509101f409205 0x554470af81bfc15dde412f037f82bf7c825e06ffe10974447c2ff175c16ffff097ba2205bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_4 : Good 11 6 P 12 10 t10_4 := grow level11 b10_4

abbrev t10_5 : Nat := 0x1e001b001900070007038003800260036001e0
abbrev c10_5 := certify 6 P 12 10 t10_5 hosts11
def b10_5 := c10_5 30 0x58303b03702f05b05704f06b0670734294254613a33c324111911510d10910511109909508d08908509101f205 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bf81aeee10a64e6685bfffc25911023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_5 : Good 11 6 P 12 10 t10_5 := grow level11 b10_5

abbrev t10_6 : Nat := 0x1f001b001900070007038003800260036003e0
abbrev c10_6 := certify 6 P 12 10 t10_6 hosts11
def b10_6 := c10_6 30 0x58303b03702f05b05704f06b0670734294254613a33c324111911510d10910511109909508d08908509101f205 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bf81aeee10a64e6685bfffc25911023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_6 : Good 11 6 P 12 10 t10_6 := grow level11 b10_6

abbrev t10_7 : Nat := 0x1e001e001900070007038003800360036000e0
abbrev c10_7 := certify 6 P 12 10 t10_7 hosts11
def b10_7 := c10_7 29 0x58303b03702f05b05704f06b0670734294613a33c311911510d10910511109909508d08908509101f419205 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d121e0bfb80427b395c16ffff097ba2205bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_7 : Good 11 6 P 12 10 t10_7 := grow level11 b10_7

abbrev t10_8 : Nat := 0x1f001e001900070007038003800360036002e0
abbrev c10_8 := certify 6 P 12 10 t10_8 hosts11
def b10_8 := c10_8 29 0x58303b03702f05b05704f06b0670734294613a33c311911510d10910511109909508d08908509101f419205 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d121e0bfb80427b395c16ffff097ba2205bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_8 : Good 11 6 P 12 10 t10_8 := grow level11 b10_8

abbrev t10_9 : Nat := 0x1f001f001900070007038003800360036003e0
abbrev c10_9 := certify 6 P 12 10 t10_9 hosts11
def b10_9 := c10_9 31 0x58303b03702f05b05704f06b0670734694654713a32213c324111911510d10910511109909508d08908509101f205 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097c00402fe06ffe10964e6685ba218462ef025911023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_9 : Good 11 6 P 12 10 t10_9 := grow level11 b10_9

abbrev t10_10 : Nat := 0x1e001d001b0007000703800380036002e001e0
abbrev c10_10 := certify 6 P 12 10 t10_10 hosts11
def b10_10 := c10_10 31 0x58303b03702f05b05704f06b0670734254613a32293c324911911510d10910511109909508d08908509101f41520d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d121e0bfb7c827b397a16e886118bbc09644408f880005bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_10 : Good 11 6 P 12 10 t10_10 := grow level11 b10_10

abbrev t10_11 : Nat := 0x1f001d001b0007000703800380036002e003e0
abbrev c10_11 := certify 6 P 12 10 t10_11 hosts11
def b10_11 := c10_11 31 0x58303b03702f05b05704f06b0670734254613a32293c324911911510d10910511109909508d08908509101f41520d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d121e0bfb7c827b397a16e886118bbc09644408f880005bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425c48782b00000520000138e620499 (by decide +kernel)
theorem h10_11 : Good 11 6 P 12 10 t10_11 := grow level11 b10_11

abbrev t10_12 : Nat := 0x1f001f001b0007000703800380036003e003e0
abbrev c10_12 := certify 6 P 12 10 t10_12 hosts11
def b10_12 := c10_12 33 0x58303b03702f05b05704f06b0670734694654713a32292253c324924511911510d10910511109909508d08908509101f20d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425f00100bf81bff84259399a16e88611f0345d684b222047c0de1fe216f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_12 : Good 11 6 P 12 10 t10_12 := grow level11 b10_12

abbrev t10_13 : Nat := 0x1f001f001f000700070380038003e003e003e0
abbrev c10_13 := certify 6 P 12 10 t10_13 hosts11
def b10_13 := c10_13 35 0x58303b03702f05b05704f06b0670734694654713a323923522d3c325925524d11911510d10910511109909508d08908509101f21d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097c00402fe06ffe10964e6685ba21847c0dfe0a8aae09644408f81bfc15e1de416f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1097121e0ae0000148e620499 (by decide +kernel)
theorem h10_13 : Good 11 6 P 12 10 t10_13 := grow level11 b10_13

abbrev t10_14 : Nat := 0x1d001c0013000b000703800340032000e002e0
abbrev c10_14 := certify 6 P 12 10 t10_14 hosts11
def b10_14 := c10_14 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f41110d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097448782fe00012f877905fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_14 : Good 11 6 P 12 10 t10_14 := grow level11 b10_14

abbrev t10_15 : Nat := 0x1f001c0013000b000703800340032002e002e0
abbrev c10_15 := certify 6 P 12 10 t10_15 hosts11
def b10_15 := c10_15 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f41110d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097448782fe00012f877905fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_15 : Good 11 6 P 12 10 t10_15 := grow level11 b10_15

abbrev t10_16 : Nat := 0x1e001d0013000b000703800340032002e001e0
abbrev c10_16 := certify 6 P 12 10 t10_16 hosts11
def b10_16 := c10_16 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_16 : Good 11 6 P 12 10 t10_16 := grow level11 b10_16

abbrev t10_17 : Nat := 0x1f001d0013000b000703800340032002e003e0
abbrev c10_17 := certify 6 P 12 10 t10_17 hosts11
def b10_17 := c10_17 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_17 : Good 11 6 P 12 10 t10_17 := grow level11 b10_17

abbrev t10_18 : Nat := 0x1f001f0013000b000703800340032003e003e0
abbrev c10_18 := certify 6 P 12 10 t10_18 hosts11
def b10_18 := c10_18 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_18 : Good 11 6 P 12 10 t10_18 := grow level11 b10_18

abbrev t10_19 : Nat := 0x1e00190015000b00070380034002a0026001e0
abbrev c10_19 := certify 6 P 12 10 t10_19 hosts11
def b10_19 := c10_19 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f40510d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097444402fe00012f880005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_19 : Good 11 6 P 12 10 t10_19 := grow level11 b10_19

abbrev t10_20 : Nat := 0x1f00190015000b00070380034002a0026003e0
abbrev c10_20 := certify 6 P 12 10 t10_20 hosts11
def b10_20 := c10_20 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f40510d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097444402fe00012f880005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_20 : Good 11 6 P 12 10 t10_20 := grow level11 b10_20

abbrev t10_21 : Nat := 0x1c001a0015000b00070380034002a0016000e0
abbrev c10_21 := certify 6 P 12 10 t10_21 hosts11
def b10_21 := c10_21 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f40910d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe10974447c2fe00012f87f885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_21 : Good 11 6 P 12 10 t10_21 := grow level11 b10_21

abbrev t10_22 : Nat := 0x1d001a0015000b00070380034002a0016002e0
abbrev c10_22 := certify 6 P 12 10 t10_22 hosts11
def b10_22 := c10_22 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f40910d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe10974447c2fe00012f87f885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_22 : Good 11 6 P 12 10 t10_22 := grow level11 b10_22

abbrev t10_23 : Nat := 0x1f001a0015000b00070380034002a0036002e0
abbrev c10_23 := certify 6 P 12 10 t10_23 hosts11
def b10_23 := c10_23 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f40910d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe10974447c2fe00012f87f885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_23 : Good 11 6 P 12 10 t10_23 := grow level11 b10_23

abbrev t10_24 : Nat := 0x1e001b0015000b00070380034002a0036001e0
abbrev c10_24 := certify 6 P 12 10 t10_24 hosts11
def b10_24 := c10_24 27 0x58303b03702f05704f06b06707342942544944546112912510910512109908d08908509101f40d10d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097444402fe06eff109781bfdc213e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_24 : Good 11 6 P 12 10 t10_24 := grow level11 b10_24

abbrev t10_25 : Nat := 0x1f001b0015000b00070380034002a0036003e0
abbrev c10_25 := certify 6 P 12 10 t10_25 hosts11
def b10_25 := c10_25 27 0x58303b03702f05704f06b06707342942544944546112912510910512109908d08908509101f40d10d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097444402fe06eff109781bfdc213e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_25 : Good 11 6 P 12 10 t10_25 := grow level11 b10_25

abbrev t10_26 : Nat := 0x1e001e0015000b00070380034003a0036000e0
abbrev c10_26 := certify 6 P 12 10 t10_26 hosts11
def b10_26 := c10_26 28 0x58303b03702f05b05704f06b06707343142945144946112912510910512109908d08908509101f41910d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba223e17ff05778084bfc15fc0212f087885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_26 : Good 11 6 P 12 10 t10_26 := grow level11 b10_26

abbrev t10_27 : Nat := 0x1f001e0015000b00070380034003a0036002e0
abbrev c10_27 := certify 6 P 12 10 t10_27 hosts11
def b10_27 := c10_27 28 0x58303b03702f05b05704f06b06707343142945144946112912510910512109908d08908509101f41910d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba223e17ff05778084bfc15fc0212f087885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_27 : Good 11 6 P 12 10 t10_27 := grow level11 b10_27

abbrev t10_28 : Nat := 0x1f001f0015000b00070380034003a0036003e0
abbrev c10_28 := certify 6 P 12 10 t10_28 hosts11
def b10_28 := c10_28 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_28 : Good 11 6 P 12 10 t10_28 := grow level11 b10_28

abbrev t10_29 : Nat := 0x1d001c0017000b00070380034003a000e002e0
abbrev c10_29 := certify 6 P 12 10 t10_29 hosts11
def b10_29 := c10_29 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f41110d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097448782fe00012f877905fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_29 : Good 11 6 P 12 10 t10_29 := grow level11 b10_29

abbrev t10_30 : Nat := 0x1f001c0017000b00070380034003a002e002e0
abbrev c10_30 := certify 6 P 12 10 t10_30 hosts11
def b10_30 := c10_30 24 0x58303b03702f05704f06b06707342144112912510910512109908d08908509101f41110d 0x2aa23857c0dfe0aef01097f82bf7c825e06ffe1097448782fe00012f877905fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_30 : Good 11 6 P 12 10 t10_30 := grow level11 b10_30

abbrev t10_31 : Nat := 0x1e001d0017000b00070380034003a002e001e0
abbrev c10_31 := certify 6 P 12 10 t10_31 hosts11
def b10_31 := c10_31 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_31 : Good 11 6 P 12 10 t10_31 := grow level11 b10_31

abbrev t10_32 : Nat := 0x1f001d0017000b00070380034003a002e003e0
abbrev c10_32 := certify 6 P 12 10 t10_32 hosts11
def b10_32 := c10_32 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_32 : Good 11 6 P 12 10 t10_32 := grow level11 b10_32

abbrev t10_33 : Nat := 0x1f001f0017000b00070380034003a003e003e0
abbrev c10_33 := certify 6 P 12 10 t10_33 hosts11
def b10_33 := c10_33 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_33 : Good 11 6 P 12 10 t10_33 := grow level11 b10_33

abbrev t10_34 : Nat := 0x1e001d001c000b0007038003c003a002600160
abbrev c10_34 := certify 6 P 12 10 t10_34 hosts11
def b10_34 := c10_34 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_34 : Good 11 6 P 12 10 t10_34 := grow level11 b10_34

abbrev t10_35 : Nat := 0x1f001d001c000b0007038003c003a002600360
abbrev c10_35 := certify 6 P 12 10 t10_35 hosts11
def b10_35 := c10_35 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_35 : Good 11 6 P 12 10 t10_35 := grow level11 b10_35

abbrev t10_36 : Nat := 0x1f001f001c000b0007038003c003a003600360
abbrev c10_36 := certify 6 P 12 10 t10_36 hosts11
def b10_36 := c10_36 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_36 : Good 11 6 P 12 10 t10_36 := grow level11 b10_36

abbrev t10_37 : Nat := 0x1e001d001d000b0007038003c003a0026001e0
abbrev c10_37 := certify 6 P 12 10 t10_37 hosts11
def b10_37 := c10_37 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_37 : Good 11 6 P 12 10 t10_37 := grow level11 b10_37

abbrev t10_38 : Nat := 0x1f001d001d000b0007038003c003a0026003e0
abbrev c10_38 := certify 6 P 12 10 t10_38 hosts11
def b10_38 := c10_38 27 0x58303b03702f05704f06b06707343142545144546112912510910512109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_38 : Good 11 6 P 12 10 t10_38 := grow level11 b10_38

abbrev t10_39 : Nat := 0x1f001e001d000b0007038003c003a0036002e0
abbrev c10_39 := certify 6 P 12 10 t10_39 hosts11
def b10_39 := c10_39 28 0x58303b03702f05b05704f06b06707343142945144946112912510910512109908d08908509101f41910d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba223e17ff05778084bfc15fc0212f087885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_39 : Good 11 6 P 12 10 t10_39 := grow level11 b10_39

abbrev t10_40 : Nat := 0x1f001f001d000b0007038003c003a0036003e0
abbrev c10_40 := certify 6 P 12 10 t10_40 hosts11
def b10_40 := c10_40 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_40 : Good 11 6 P 12 10 t10_40 := grow level11 b10_40

abbrev t10_41 : Nat := 0x1f001f001f000b0007038003c003a003e003e0
abbrev c10_41 := certify 6 P 12 10 t10_41 hosts11
def b10_41 := c10_41 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912510910512109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_41 : Good 11 6 P 12 10 t10_41 := grow level11 b10_41

abbrev t10_42 : Nat := 0x1e001b0019000f0007038003c00260036001e0
abbrev c10_42 := certify 6 P 12 10 t10_42 hosts11
def b10_42 := c10_42 29 0x58303b03702f05704f06b06707342942544944546113911911510d12912513109908d08908509101f40d11d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427d11100bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_42 : Good 11 6 P 12 10 t10_42 := grow level11 b10_42

abbrev t10_43 : Nat := 0x1f001b0019000f0007038003c00260036003e0
abbrev c10_43 := certify 6 P 12 10 t10_43 hosts11
def b10_43 := c10_43 29 0x58303b03702f05704f06b06707342942544944546113911911510d12912513109908d08908509101f40d11d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427d11100bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_43 : Good 11 6 P 12 10 t10_43 := grow level11 b10_43

abbrev t10_44 : Nat := 0x1e001e0019000f0007038003c00360036000e0
abbrev c10_44 := certify 6 P 12 10 t10_44 hosts11
def b10_44 := c10_44 30 0x58303b03702f05b05704f06b06707343142945144946113911911510d12912513109908d08908509101f41911d 0x554470af81bfc15dde412f037f82bf7c825e06ffe10974447c2ffe0aef01097f82bf80425e10f10bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_44 : Good 11 6 P 12 10 t10_44 := grow level11 b10_44

abbrev t10_45 : Nat := 0x1f001e0019000f0007038003c00360036002e0
abbrev c10_45 := certify 6 P 12 10 t10_45 hosts11
def b10_45 := c10_45 30 0x58303b03702f05b05704f06b06707343142945144946113911911510d12912513109908d08908509101f41911d 0x554470af81bfc15dde412f037f82bf7c825e06ffe10974447c2ffe0aef01097f82bf80425e10f10bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_45 : Good 11 6 P 12 10 t10_45 := grow level11 b10_45

abbrev t10_46 : Nat := 0x1f001f0019000f0007038003c00360036003e0
abbrev c10_46 := certify 6 P 12 10 t10_46 hosts11
def b10_46 := c10_46 34 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113911911510d12912513109908d08908509101f41d11d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_46 : Good 11 6 P 12 10 t10_46 := grow level11 b10_46

abbrev t10_47 : Nat := 0x1e001d001b000f0007038003c0036002e001e0
abbrev c10_47 := certify 6 P 12 10 t10_47 hosts11
def b10_47 := c10_47 29 0x58303b03702f05704f06b06707343142545144546113911911510d12912513109908d08908509101f41511d 0xaa88e15f037f82bbc0425fe0afdf209781bff8425d11100bc3817dde4128702ff7c825e11000bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_47 : Good 11 6 P 12 10 t10_47 := grow level11 b10_47

abbrev t10_48 : Nat := 0x1f001d001b000f0007038003c0036002e003e0
abbrev c10_48 := certify 6 P 12 10 t10_48 hosts11
def b10_48 := c10_48 29 0x58303b03702f05704f06b06707343142545144546113911911510d12912513109908d08908509101f41511d 0xaa88e15f037f82bbc0425fe0afdf209781bff8425d11100bc3817dde4128702ff7c825e11000bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_48 : Good 11 6 P 12 10 t10_48 := grow level11 b10_48

abbrev t10_49 : Nat := 0x1f001f001b000f0007038003c0036003e003e0
abbrev c10_49 := certify 6 P 12 10 t10_49 hosts11
def b10_49 := c10_49 34 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113911911510d12912513109908d08908509101f41d11d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_49 : Good 11 6 P 12 10 t10_49 := grow level11 b10_49

abbrev t10_50 : Nat := 0x1f001f001f000f0007038003c003e003e003e0
abbrev c10_50 := certify 6 P 12 10 t10_50 hosts11
def b10_50 := c10_50 34 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113911911510d12912513109908d08908509101f41d11d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_50 : Good 11 6 P 12 10 t10_50 := grow level11 b10_50

abbrev t10_51 : Nat := 0x1f001e001e0019000703c003c003a003a00260
abbrev c10_51 := certify 6 P 12 10 t10_51 hosts11
def b10_51 := c10_51 25 0x58303b03702f05b05704f06b06707343142945144946112114109908d08908509101f419105 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba223e17ff05778084bfc15fc0212f087885fc00025e2000168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_51 : Good 11 6 P 12 10 t10_51 := grow level11 b10_51

abbrev t10_52 : Nat := 0x1f001f001e0019000703c003c003a003a00360
abbrev c10_52 := certify 6 P 12 10 t10_52 hosts11
def b10_52 := c10_52 29 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112114109908d08908509101f41d105 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc00025e2000168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_52 : Good 11 6 P 12 10 t10_52 := grow level11 b10_52

abbrev t10_53 : Nat := 0x1f001f001f0019000703c003c003a003a003e0
abbrev c10_53 := certify 6 P 12 10 t10_53 hosts11
def b10_53 := c10_53 29 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112114109908d08908509101f41d105 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc00025e2000168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_53 : Good 11 6 P 12 10 t10_53 := grow level11 b10_53

abbrev t10_54 : Nat := 0x1e001d001b001b000703c003c0032002e001e0
abbrev c10_54 := certify 6 P 12 10 t10_54 hosts11
def b10_54 := c10_54 27 0x58303b03702f05704f06b06707343142545144546112912514914516109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_54 : Good 11 6 P 12 10 t10_54 := grow level11 b10_54

abbrev t10_55 : Nat := 0x1f001d001b001b000703c003c0032002e003e0
abbrev c10_55 := certify 6 P 12 10 t10_55 hosts11
def b10_55 := c10_55 27 0x58303b03702f05704f06b06707343142545144546112912514914516109908d08908509101f41510d 0x554470af81bfc15de0212ff057ef904bc0dffc212e888805e1c0beef20943817fbe412f088005fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_55 : Good 11 6 P 12 10 t10_55 := grow level11 b10_55

abbrev t10_56 : Nat := 0x1f001f001b001b000703c003c0032003e003e0
abbrev c10_56 := certify 6 P 12 10 t10_56 hosts11
def b10_56 := c10_56 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912514914516109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_56 : Good 11 6 P 12 10 t10_56 := grow level11 b10_56

abbrev t10_57 : Nat := 0x1f001e001d001b000703c003c003a0036002e0
abbrev c10_57 := certify 6 P 12 10 t10_57 hosts11
def b10_57 := c10_57 28 0x58303b03702f05b05704f06b06707343142945144946112912514914516109908d08908509101f41910d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba223e17ff05778084bfc15fc0212f087885fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_57 : Good 11 6 P 12 10 t10_57 := grow level11 b10_57

abbrev t10_58 : Nat := 0x1f001f001d001b000703c003c003a0036003e0
abbrev c10_58 := certify 6 P 12 10 t10_58 hosts11
def b10_58 := c10_58 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912514914516109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_58 : Good 11 6 P 12 10 t10_58 := grow level11 b10_58

abbrev t10_59 : Nat := 0x1f001f001f001b000703c003c003a003e003e0
abbrev c10_59 := certify 6 P 12 10 t10_59 hosts11
def b10_59 := c10_59 32 0x58303b03702f05b05704f06b06707343943542d45945544d46946547112912514914516109908d08908509101f41d10d 0x2aa23857c0dfe0aeef209781bfc15fbe412f037ff084ba222017f037f82bbbc825e06ff057ef904bc0dffc212e888805fc0ddfe212f037fb8427a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_59 : Good 11 6 P 12 10 t10_59 := grow level11 b10_59

abbrev t10_60 : Nat := 0x1f001f001f001f000703c003c003e003e003e0
abbrev c10_60 := certify 6 P 12 10 t10_60 hosts11
def b10_60 := c10_60 36 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113913512d15915514d16916517109908d08908509101f41d11d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bf81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084b890f05600000a40000148c620499 (by decide +kernel)
theorem h10_60 : Good 11 6 P 12 10 t10_60 := grow level11 b10_60

abbrev t10_61 : Nat := 0x1e001d001b0017000f03c003a0036002e001e0
abbrev c10_61 := certify 6 P 12 10 t10_61 hosts11
def b10_61 := c10_61 31 0x58303b03702f05b05704f06b06707343142545144546111911510d1491451510b909909508d0a90a50b101f41509d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bc3817dde4128702ff7c825e11000bf81bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b890f05600000a60000148a620499 (by decide +kernel)
theorem h10_61 : Good 11 6 P 12 10 t10_61 := grow level11 b10_61

abbrev t10_62 : Nat := 0x1f001d001b0017000f03c003a0036002e003e0
abbrev c10_62 := certify 6 P 12 10 t10_62 hosts11
def b10_62 := c10_62 31 0x58303b03702f05b05704f06b06707343142545144546111911510d1491451510b909909508d0a90a50b101f41509d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bc3817dde4128702ff7c825e11000bf81bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b890f05600000a60000148a620499 (by decide +kernel)
theorem h10_62 : Good 11 6 P 12 10 t10_62 := grow level11 b10_62

abbrev t10_63 : Nat := 0x1f001f001b0017000f03c003a0036003e003e0
abbrev c10_63 := certify 6 P 12 10 t10_63 hosts11
def b10_63 := c10_63 35 0x58303b03702f05b05704f06b06707343943542d45945544d46946547111911510d1491451510b909909508d0a90a50b101f41d09d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf81bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b890f05600000a60000148a620499 (by decide +kernel)
theorem h10_63 : Good 11 6 P 12 10 t10_63 := grow level11 b10_63

abbrev t10_64 : Nat := 0x1f001f001f0017000f03c003a003e003e003e0
abbrev c10_64 := certify 6 P 12 10 t10_64 hosts11
def b10_64 := c10_64 35 0x58303b03702f05b05704f06b06707343943542d45945544d46946547111911510d1491451510b909909508d0a90a50b101f41d09d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf81bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b890f05600000a60000148a620499 (by decide +kernel)
theorem h10_64 : Good 11 6 P 12 10 t10_64 := grow level11 b10_64

abbrev t10_65 : Nat := 0x1f001f001f001f000f03c003e003e003e003e0
abbrev c10_65 := certify 6 P 12 10 t10_65 hosts11
def b10_65 := c10_65 39 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113913512d15915514d1691651710b909909508d0a90a50b101f41d11d09d 0x554470af81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425d11100bf81bfc15dde412f037f82bf7c825e06ffe1096888805bc00025e06ff057ef904bc0dffc212e243c15800002900000520000138a620499 (by decide +kernel)
theorem h10_65 : Good 11 6 P 12 10 t10_65 := grow level11 b10_65

abbrev t10_66 : Nat := 0x1f001f001f001f001f03e003e003e003e003e0
abbrev c10_66 := certify 6 P 12 10 t10_66 hosts11
def b10_66 := c10_66 41 0x58303b03702f05b05704f06b06707343943542d45945544d46946547113913512d15915514d1691651710b90b50ad0d90d50cd0e90e50f101f41d11d09d 0x15511c2be06ff05777904bc0dfe0afdf209781bff8425d11100bf81bfc15dde412f037f82bf7c825e06ffe1097444402fe06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212e243c15800002900000520000138a620499 (by decide +kernel)
theorem h10_66 : Good 11 6 P 12 10 t10_66 := grow level11 b10_66

abbrev t10_67 : Nat := 0x3c003c000f000f0303030303c003c000f000f0
abbrev c10_67 := certify 6 P 12 10 t10_67 hosts11
def b10_67 := c10_67 34 0x2d00028198261b03e65264a822842e86f0683f02291a85f0425a622251a54a52a3a631a3c7a0e34a35216e08a092013c07723507b 0x4444414b9dda0b44006cd0040aebac1f003d0506ffff84b3667c2dfffe12833184e0000f800011afff0940001fdd78216800011a2003ffc0013ff056d66085aa20046aefc25f78612acfc11fff009757f905b000047fffc258c0042b0e00016c000219ffe1281464299 (by decide +kernel)
theorem h10_67 : Good 11 6 P 12 10 t10_67 := grow level11 b10_67

abbrev t10_68 : Nat := 0x49002a001c020601050083038000e001500230
abbrev c10_68 := certify 6 P 12 10 t10_68 hosts11
def b10_68 := c10_68 30 0x23491c7387076122092d8242209a86e22208a118021f80540909522f10908512f0af8210772ab47332789b51730f 0x422efc2f7ffe85303330a500008c0001f9999a16d14198000433ffc13800011800021c44042ba40002b00007c0001f800042bffc2500002300007fd70105bfffc42d07ff053bbfc82dff8242bde0afe210943f3c82f0f05f808005b14e0c97 (by decide +kernel)
theorem h10_68 : Good 11 6 P 12 10 t10_68 := grow level11 b10_68

def hosts10 : List Nat := [t10_0,t10_1,t10_2,t10_3,t10_4,t10_5,t10_6,t10_7,t10_8,t10_9,t10_10,t10_11,t10_12,t10_13,t10_14,t10_15,t10_16,t10_17,t10_18,t10_19,t10_20,t10_21,t10_22,t10_23,t10_24,t10_25,t10_26,t10_27,t10_28,t10_29,t10_30,t10_31,t10_32,t10_33,t10_34,t10_35,t10_36,t10_37,t10_38,t10_39,t10_40,t10_41,t10_42,t10_43,t10_44,t10_45,t10_46,t10_47,t10_48,t10_49,t10_50,t10_51,t10_52,t10_53,t10_54,t10_55,t10_56,t10_57,t10_58,t10_59,t10_60,t10_61,t10_62,t10_63,t10_64,t10_65,t10_66,t10_67,t10_68]
theorem level10 : ∀ h∈hosts10, Good 11 6 P 12 10 h := by
  intro h hh
  simp only [hosts10,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h10_0
  · exact h10_1
  · exact h10_2
  · exact h10_3
  · exact h10_4
  · exact h10_5
  · exact h10_6
  · exact h10_7
  · exact h10_8
  · exact h10_9
  · exact h10_10
  · exact h10_11
  · exact h10_12
  · exact h10_13
  · exact h10_14
  · exact h10_15
  · exact h10_16
  · exact h10_17
  · exact h10_18
  · exact h10_19
  · exact h10_20
  · exact h10_21
  · exact h10_22
  · exact h10_23
  · exact h10_24
  · exact h10_25
  · exact h10_26
  · exact h10_27
  · exact h10_28
  · exact h10_29
  · exact h10_30
  · exact h10_31
  · exact h10_32
  · exact h10_33
  · exact h10_34
  · exact h10_35
  · exact h10_36
  · exact h10_37
  · exact h10_38
  · exact h10_39
  · exact h10_40
  · exact h10_41
  · exact h10_42
  · exact h10_43
  · exact h10_44
  · exact h10_45
  · exact h10_46
  · exact h10_47
  · exact h10_48
  · exact h10_49
  · exact h10_50
  · exact h10_51
  · exact h10_52
  · exact h10_53
  · exact h10_54
  · exact h10_55
  · exact h10_56
  · exact h10_57
  · exact h10_58
  · exact h10_59
  · exact h10_60
  · exact h10_61
  · exact h10_62
  · exact h10_63
  · exact h10_64
  · exact h10_65
  · exact h10_66
  · exact h10_67
  · exact h10_68

abbrev t9_0 : Nat := 0x19001900070007018001800060006001e0
abbrev c9_0 := certify 6 P 12 9 t9_0 hosts10
def b9_0 := c9_0 30 0x3c1f870760dc1785b0ae13c358670e708612ba3442f0d2091921a2644a88dd1622442e9312207e02a05 0x100000000002a98752bccffa9f037f82bbbc825e06ff057ef904bc0dffc212d11100b43817f355e16c886119bbc09544408f880005a1c0bffef20b781bfc15989109d56108f81aaa3c255548230243c16800004e0000138e620499 (by decide +kernel)
theorem h9_0 : Good 11 6 P 12 9 t9_0 := grow level10 b9_0

abbrev t9_1 : Nat := 0x1a001900070007018001800060016000e0
abbrev c9_1 := certify 6 P 12 9 t9_1 hosts10
def b9_1 := c9_1 31 0x1e0fc5f87f1e0ec1b82f0b615c2786b0ce1ce10ba3442f0d2091922a4348889912a2344488512207d02e93 0xff0ffffff129f000000f21ff0ffffff129a61d4af37beafc0dfe0aeef209781bfc15fbe412f037ff084b4447c2df375c16c886119bbc09544408f880005bc0dfe0abb78829a222016f037f82bdbe413f037ff084a048782d00000520988d0c4d30ea98 (by decide +kernel)
theorem h9_1 : Good 11 6 P 12 9 t9_1 := grow level10 b9_1

abbrev t9_2 : Nat := 0x1b001900070007018001800060016001e0
abbrev c9_2 := certify 6 P 12 9 t9_2 hosts10
def b9_2 := c9_2 33 0x783f0fe2fc783b06e0bc2d85709e1ac3387385309630ba3442f0d2091922a4348889912a2344488512207d02e93 0x200000000005588521ce9972a86ade2275929e25d4af33feafc0dfe0aeef209781bfc15fbe412f037ff084b444402de06bbb84299599a16c886119bbc09544408f880005bc0dfe0abb78829a222016f037f82bdbe413f037ff084a048782d00000520988d0c4d30ea98 (by decide +kernel)
theorem h9_2 : Good 11 6 P 12 9 t9_2 := grow level10 b9_2

abbrev t9_3 : Nat := 0x1e001900070007018001800160016000e0
abbrev c9_3 := certify 6 P 12 9 t9_3 hosts10
def b9_3 := c9_3 35 0x1e0fc3f93f17e5fc7f9b0760dc1785b0ae13c358670e7185d1a217869048c91521a424829111322544688910a2440fa05 0x1000000f0002a83c00000000afc0260fefff0f1f2bf0055e01ffffe025712ea5799ff53e06ff05777904bc0dfe0afdf209781bff8425e003e16dacae0b644308cdde04aa22047c40002de06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_3 : Good 11 6 P 12 9 t9_3 := grow level10 b9_3

abbrev t9_4 : Nat := 0x1f001900070007018001800160016001e0
abbrev c9_4 := certify 6 P 12 9 t9_4 hosts10
def b9_4 := c9_4 37 0x783f0fe4fc5f97f1fe6c1d83705e16c2b84f0d619c39c698cb1c5d1a217869048c91521a424829111322544688910a2440fa05 0x8780000000154000001e00057e01307f7ff878f95f802af00fffff012bc4ba95e67fd5781bfc15dde412f037f82bf7c825e06ffe1097800805bc0dffc212caccd0b644308cdde04aa22047c40002de06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_4 : Good 11 6 P 12 9 t9_4 := grow level10 b9_4

abbrev t9_5 : Nat := 0x1b001b0007000701800180006001e001e0
abbrev c9_5 := certify 6 P 12 9 t9_5 hosts10
def b9_5 := c9_5 36 0xf07e1fc5f8f0760dc1785b0ae13c358670e70a612c617468a512bc34929153091922a4348889912a2344488512207d06e93 0x1fe2000000053e0b111bc62ed053de614ab7002b3c0dfe0aeef209781bfc15fbe412f037ff084b444402de06bbb84299599a16c88611f034dd684aa22047c0dfee109e888805bc0dfe0abb78829a222016f037f82bdbe413f037ff084a048782d00000520988d0c4d30ea98 (by decide +kernel)
theorem h9_5 : Good 11 6 P 12 9 t9_5 := grow level10 b9_5

abbrev t9_6 : Nat := 0x1d001b0007000701800180016000e001e0
abbrev c9_6 := certify 6 P 12 9 t9_6 hosts10
def b9_6 := c9_6 39 0x1e0fc3f8bf27e5fc7f9b0760dc1785b0ae13c358670e709630ba3452895e1a4948a9848c91521a424829111322544688910a2440fa0d 0x7f87ffff8814ceee25bb32e57e00001e0435346f18ac415f80000f010d5e48739ea0aa108186fa2c56781bfc15dde412f037f82bf7c825e06ffe1096890f05bdbe413dacbd0b644308f81a6eb425511023e06ff7084f444402de06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_6 : Good 11 6 P 12 9 t9_6 := grow level10 b9_6

abbrev t9_7 : Nat := 0x1f001b0007000701800180016001e001e0
abbrev c9_7 := certify 6 P 12 9 t9_7 hosts10
def b9_7 := c9_7 40 0xf07e2fc3f93f1fe6fcb83b06e0bc2d85709e1ac338738d319638ba3452895e1a4948a9848c91521a424829111322544688910a2440fa0d 0x8f7800007815781a59712dd96a2ba68de22786298000003b808afc173cc2956ef056781bfc15dde412f037f82bf7c825e06ffe1097800805bc0dffc212caccd0b644308f81a6eb425511023e06ff7084f444402de06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_7 : Good 11 6 P 12 9 t9_7 := grow level10 b9_7

abbrev t9_8 : Nat := 0x1f001f000700070180018001e001e001e0
abbrev c9_8 := certify 6 P 12 9 t9_8 hosts10
def b9_8 := c9_8 44 0xf07e4fc5f87f37e5fc783b06e0bc2d85709e1ac338738d319638ba34728d516bc34b295526a694ca9c48c91521a424829111322544688910a2440fa1d 0x47bc0000000abc027c0d7fff87ff7915f82fbc2a5e614af2fc6b7c0dfe0aeef209781bfc15fbe412f037ff084bc00402de06ffe1096566685b221847c0dfe0a9aae09544408f81bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_8 : Good 11 6 P 12 9 t9_8 := grow level10 b9_8

abbrev t9_9 : Nat := 0xe000d000b0007000001c001a0016000e0
abbrev c9_9 := certify 6 P 12 9 t9_9 hosts10
def b9_9 := c9_9 26 0x1c1ac30760dc1785709e1ac3387346289508a05442424829211322344488512207d0a90d 0x21c0b8866c15f037f82bbc0425fe0afdf209781bff8425d11100bc3817dde4128702ff7c825e020016f037fb8427a2220168702fdbe413f037ff084a048782d00000520000138c620499 (by decide +kernel)
theorem h9_9 : Good 11 6 P 12 9 t9_9 := grow level10 b9_9

abbrev t9_10 : Nat := 0xf000d000b0007000001c001a0016001e0
abbrev c9_10 := certify 6 P 12 9 t9_10 hosts10
def b9_10 := c9_10 26 0x1c1ac30760dc1785709e1ac3387346289508a05442424829211322344488512207d0a90d 0x21c0b8866c15f037f82bbc0425fe0afdf209781bff8425d11100bc3817dde4128702ff7c825e020016f037fb8427a2220168702fdbe413f037ff084a048782d00000520000138c620499 (by decide +kernel)
theorem h9_10 : Good 11 6 P 12 9 t9_10 := grow level10 b9_10

abbrev t9_11 : Nat := 0x13000d000b0007010000c000a0016001e0
abbrev c9_11 := certify 6 P 12 9 t9_11 hosts10
def b9_11 := c9_11 30 0x2c183b06e0bc2d85709e1ac3387338702602c0d8824a4849052422644a88d1122144881f21a78ce9acb 0xa88e11f037f82bbbc825e06ff057ef904bc0dffc212f999815a888815f037f82aede20a7444402fe00012f037fb8427a222016f037f82bdbe413f037ff084a048782d8000053a6ef02dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_11 : Good 11 6 P 12 9 t9_11 := grow level10 b9_11

abbrev t9_12 : Nat := 0x16000d000b0007010000c001a0016000e0
abbrev c9_12 := certify 6 P 12 9 t9_12 hosts10
def b9_12 := c9_12 29 0x5830760dc1785b0ae13c358670e670e08c098824a4849052422644a88d1122144881f21a78ce9acb 0x2a23847c0dfe0aeef209781bfc15fbe412f037ff084be666056a229857fc15ee0109f843c42fe00012f037fb8427a222016f037f82bdbe413f037ff084a048782d8000053a6ef02dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_12 : Good 11 6 P 12 9 t9_12 := grow level10 b9_12

abbrev t9_13 : Nat := 0x17000d000b0007010000c001a0016001e0
abbrev c9_13 := certify 6 P 12 9 t9_13 hosts10
def b9_13 := c9_13 32 0xb060ec1b82f0b615c2786b0ce1cce1c1982b03624c458a24a4849052422644a88d1122144881f21a78ce9acb 0x1511c23e06ff05777904bc0dfe0afdf209781bff8425f33302b511102be06ff057b7c827e06ffe1097444402fe00012f037fb8427a222016f037f82bdbe413f037ff084a048782d8000053a6ef02dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_13 : Good 11 6 P 12 9 t9_13 := grow level10 b9_13

abbrev t9_14 : Nat := 0x1e000d000b0007010001c001a0016000e0
abbrev c9_14 := certify 6 P 12 9 t9_14 hosts10
def b9_14 := c9_14 29 0x5830760dc1785b0ae13c358670e670e28c498c24a4849052422644a88d1122144881f21a78ce9acb 0x1511c23e06ff05777904bc0dfe0afdf209781bff8425f33302b8d14c2bfe0afe01097843c42fe00012f037fb8427a222016f037f82bdbe413f037ff084a048782d8000053a6ef02dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_14 : Good 11 6 P 12 9 t9_14 := grow level10 b9_14

abbrev t9_15 : Nat := 0x1f000d000b0007010001c001a0016001e0
abbrev c9_15 := certify 6 P 12 9 t9_15 hosts10
def b9_15 := c9_15 32 0xb060ec1b82f0b615c2786b0ce1cce1c598ab13634c658e24a4849052422644a88d1122144881f21a78ce9acb 0xa88e11f037f82bbbc825e06ff057ef904bc0dffc212f999815c688815f037f82bf7c825e06ffe1097444402fe00012f037fb8427a222016f037f82bdbe413f037ff084a048782d8000053a6ef02dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_15 : Good 11 6 P 12 9 t9_15 := grow level10 b9_15

abbrev t9_16 : Nat := 0xf000f000b0007000001c001a001e001e0
abbrev c9_16 := certify 6 P 12 9 t9_16 hosts10
def b9_16 := c9_16 28 0x706b0c1d83705e15c2786b0ce1cd1ca1942a83514a25462424829211322344488512207d0e90d 0x21c0b8866c15f037f82bbc0425fe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425c022016f037fb8427a2220168702fdbe413f037ff084a048782d00000520000138c620499 (by decide +kernel)
theorem h9_16 : Good 11 6 P 12 9 t9_16 := grow level10 b9_16

abbrev t9_17 : Nat := 0x13000f000b0007010000c000a001e001e0
abbrev c9_17 := certify 6 P 12 9 t9_17 hosts10
def b9_17 := c9_17 30 0x2c183b06e0bc2d85709e1ac3387338702602c0d8824a49290920a4844c89511a2244289103e434f19d3 0xa88e11f037f82bbbc825e06ff057ef904bc0dffc212f999815a888815f037f82aede20a7444402fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_17 : Good 11 6 P 12 9 t9_17 := grow level10 b9_17

abbrev t9_18 : Nat := 0x15000f000b0007010000c001a000e001e0
abbrev c9_18 := certify 6 P 12 9 t9_18 hosts10
def b9_18 := c9_18 29 0x5830760dc1785b0ae13c358670e670e08c058824a49290920a4844c89511a2244289103e434f19d3 0x544708f81bfc15dde412f037f82bf7c825e06ffe1097cccc0ad44440ac3817edf209f844002fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_18 : Good 11 6 P 12 9 t9_18 := grow level10 b9_18

abbrev t9_19 : Nat := 0x17000f000b0007010000c001a001e001e0
abbrev c9_19 := certify 6 P 12 9 t9_19 hosts10
def b9_19 := c9_19 32 0xb060ec1b82f0b615c2786b0ce1cce1c1982b03624c458a24a49290920a4844c89511a2244289103e434f19d3 0x1511c23e06ff05777904bc0dfe0afdf209781bff8425f33302b511102be06ff057b7c827e06ffe1097444402fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_19 : Good 11 6 P 12 9 t9_19 := grow level10 b9_19

abbrev t9_20 : Nat := 0x1c000f000b0007010001c001a000e000e0
abbrev c9_20 := certify 6 P 12 9 t9_20 hosts10
def b9_20 := c9_20 27 0x160c1d83705e16c2b84f0d619c399c38824a49290920a4844c89511a2244289103e434f19d3 0x544708f81bfc15dde412f037f82bf7c825e06ffe1097cccc0ae35520afc3bc82fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_20 : Good 11 6 P 12 9 t9_20 := grow level10 b9_20

abbrev t9_21 : Nat := 0x1d000f000b0007010001c001a000e001e0
abbrev c9_21 := certify 6 P 12 9 t9_21 hosts10
def b9_21 := c9_21 29 0x5830760dc1785b0ae13c358670e670e28c458c24a49290920a4844c89511a2244289103e434f19d3 0x2a23847c0dfe0aeef209781bfc15fbe412f037ff084be6660571a220561c0bfdf2097844002fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_21 : Good 11 6 P 12 9 t9_21 := grow level10 b9_21

abbrev t9_22 : Nat := 0x1f000f000b0007010001c001a001e001e0
abbrev c9_22 := certify 6 P 12 9 t9_22 hosts10
def b9_22 := c9_22 32 0xb060ec1b82f0b615c2786b0ce1cce1c598ab13634c658e24a49290920a4844c89511a2244289103e434f19d3 0xa88e11f037f82bbbc825e06ff057ef904bc0dffc212f999815c688815f037f82bf7c825e06ffe1097444402fe06eff109781bfdc213d11100b781bfc15edf209f81bff84250243c16c000029d377816fff010b4f2c8a98 (by decide +kernel)
theorem h9_22 : Good 11 6 P 12 9 t9_22 := grow level10 b9_22

abbrev t9_23 : Nat := 0x1c0013000b000701800140012000e000e0
abbrev c9_23 := certify 6 P 12 9 t9_23 hosts10
def b9_23 := c9_23 32 0xf07e2fc3f8f0760dc1785709e1ac3387384282502a0d4824a49290920a4844c88d1122144881f786435d1b93 0x7ff78f78f894f82e196ef110df16ccb2e93584557e06ff05778084bfc15fbe412f037ff084b448782dffde416f037f82aede20a6888805bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d3556129955429b335816ffff10b512eca98 (by decide +kernel)
theorem h9_23 : Good 11 6 P 12 9 t9_23 := grow level10 b9_23

abbrev t9_24 : Nat := 0x1d0013000b000701800140012000e001e0
abbrev c9_24 := certify 6 P 12 9 t9_24 hosts10
def b9_24 := c9_24 32 0xf07e1fc5f8f0760dc1785709e1ac3387386282502a0d4824a49290920a4844c88d1122144881f786435d1b93 0x800000000015620946fae1caa1aefc895e4a7a25d4af37beb7c0dfe0aef01097f82bf7c825e06ffe1096888805a0000017f037f82aede20a6888805bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d3556129955429b335816ffff10b512eca98 (by decide +kernel)
theorem h9_24 : Good 11 6 P 12 9 t9_24 := grow level10 b9_24

abbrev t9_25 : Nat := 0x1f0013000b000701800140012001e001e0
abbrev c9_25 := certify 6 P 12 9 t9_25 hosts10
def b9_25 := c9_25 32 0xf07e2fc3f8f0760dc1785709e1ac338738e282502a0d4824a49290920a4844c88d1122144881f786435d1b93 0x878000000015782fffc7bc7c00abe25912aff82b7c0dfe0aef01097f82bf7c825e06ffe1094000002fa222016f037f82aede20a6888805bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d3556129955429b335816ffff10b512eca98 (by decide +kernel)
theorem h9_25 : Good 11 6 P 12 9 t9_25 := grow level10 b9_25

abbrev t9_26 : Nat := 0x190015000b00070180014000a0006001e0
abbrev c9_26 := certify 6 P 12 9 t9_26 hosts10
def b9_26 := c9_26 28 0xf07e1c1d83705e15c2786b0ce1ce10c25422814949091322344488512207de1c0521ae8ec9e8b 0x8000000000154e5d5ce7743ebbc0dfe0aef01097f82bf7c825e06ffe1096888805a1c0bffef20b43817ffde416f000097880005a1c0bf6f904fc0dffc2128121e0b4d5584b2aa84600000a6ccd605a1fde21787ff805ed30ea97 (by decide +kernel)
theorem h9_26 : Good 11 6 P 12 9 t9_26 := grow level10 b9_26

abbrev t9_27 : Nat := 0x1a0015000b00070180014000a0016000e0
abbrev c9_27 := certify 6 P 12 9 t9_27 hosts10
def b9_27 := c9_27 30 0x3c1f8bf0fe3c1d83705e15c2786b0ce1ce10a1140a4a49290920a4844c88d1122144881f786435d1d93 0xff0f0ff0f129f0f00f0f21ff0f0ff0f129acc3a95e6f7d7781bfc15de0212ff057ef904bc0dffc212d111f0b7fff885a1c0bffef20b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a6aac2532aa853666b02d0fef10bcf30ca98 (by decide +kernel)
theorem h9_27 : Good 11 6 P 12 9 t9_27 := grow level10 b9_27

abbrev t9_28 : Nat := 0x1b0015000b00070180014000a0016001e0
abbrev c9_28 := certify 6 P 12 9 t9_28 hosts10
def b9_28 := c9_28 32 0xf07e1fc5f8f0760dc1785709e1ac3387385309630a1140a4a49290920a4844c88d1122144881f786435d1d93 0x200000000005588440dd9972a86caf3175929b44b3156e7fd7781bfc15de0212ff057ef904bc0dffc212d11100b781aeee10a6888805a1c0bffef20b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a6aac2532aa853666b02d0fef10bcf30ca98 (by decide +kernel)
theorem h9_28 : Good 11 6 P 12 9 t9_28 := grow level10 b9_28

abbrev t9_29 : Nat := 0x1e0015000b00070180014001a0016000e0
abbrev c9_29 := certify 6 P 12 9 t9_29 hosts10
def b9_29 := c9_29 33 0x783f0fe4fc5f97f1fe6c1d83705e15c2786b0ce1ce30a1140a904949252124149089911a2244289103ef0c86ba3 0x100000000002a83c00000000afc03c3c0760fe1ef1e1f2bb4078b407effffffff012b9bcab9cee87d7781bfc15de0212ff057ef904bc0dffc212f001f0b7087885a1c0bf6f904f844002de06eff109781bfdc213d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_29 : Good 11 6 P 12 9 t9_29 := grow level10 b9_29

abbrev t9_30 : Nat := 0x1f0015000b00070180014001a0016001e0
abbrev c9_30 := certify 6 P 12 9 t9_30 hosts10
def b9_30 := c9_30 35 0x1e0fc3f93f17e5fc7f9b0760dc1785709e1ac338738d319638a1140a904949252124149089911a2244289103ef0c86ba3 0x43c00000000aa00000000002bf00f0f01d83f87bc787caed01e2d01fbfffffffc04ae8f2ae73ba1f5de06ff05778084bfc15fbe412f037ff084bc00402de06ffe1096888805a1c0bf6f904f844002de06eff109781bfdc213d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_30 : Good 11 6 P 12 9 t9_30 := grow level10 b9_30

abbrev t9_31 : Nat := 0x170017000b00070180004001a001e001e0
abbrev c9_31 := certify 6 P 12 9 t9_31 hosts10
def b9_31 := c9_31 30 0x1d83705e16c2b84f0d619c39a1942a83524a454a2a8c9492525a4844c89511a2244289103ef0d71b83 0xf037f82bbbc825e06ff057ef904bc0dffc212e888805fc0dfe0af6f904fc0dffc212f779a15aaa8615f037f82aede20a6888805bc0dfe0af6f904fc0dffc2128121e0b4d5584a400bf0de10b730eac98 (by decide +kernel)
theorem h9_31 : Good 11 6 P 12 9 t9_31 := grow level10 b9_31

abbrev t9_32 : Nat := 0x1b0017000b00070180014000a001e001e0
abbrev c9_32 := certify 6 P 12 9 t9_32 hosts10
def b9_32 := c9_32 34 0x3c1f87f17e3c1d83705e15c2786b0ce1ce14c258c28650aa0d4a24a49290920a4844c88d1122144881f786435d1d93 0x7f8787f88014f82fffffffff894e8084c3449debbc0dfe0aef01097f82bf7c825e06ffe1096888805bc0d7770853444402de06ff055dbc414d11100b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a6aac2532aa853666b02d0fef10bcf30ca98 (by decide +kernel)
theorem h9_32 : Good 11 6 P 12 9 t9_32 := grow level10 b9_32

abbrev t9_33 : Nat := 0x1c0017000b00070180014001a000e000e0
abbrev c9_33 := certify 6 P 12 9 t9_33 hosts10
def b9_33 := c9_33 37 0x783f17e1fc9f9bf2fe3c1d83705e16c2b84f0d619c39c2143285506a4948a944949252124149089911a2244289103ef0c86ba3 0x3ffffffffc4a7c1778621ebb692beddfb0989e0afc0d302fd0103bf2ed965d26b08aafc0dfe0aeef209781bfc15fbe412f037ff084b448782dffde416f037f82bdbe413f037ff084b444402de06eff109781bfdc213d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_33 : Good 11 6 P 12 9 t9_33 := grow level10 b9_33

abbrev t9_34 : Nat := 0x1d0017000b00070180014001a000e001e0
abbrev c9_34 := certify 6 P 12 9 t9_34 hosts10
def b9_34 := c9_34 38 0x3c1f87f17e3fc9f97f360ec1b82f0b615c2786b0ce1ce12c6143285506a4948a944949252124149089911a2244289103ef0c86ba3 0x8000000000156214c3b2a1caa1ab3c4d5e4a669621ebb872ba9a3b454e20ae91027b3b105573102fe2158aef037f82bbbc825e06ff057ef904bc0dffc212d121e0b7b7c827c220016f037f82bdbe413f037ff084b444402de06eff109781bfdc213d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_34 : Good 11 6 P 12 9 t9_34 := grow level10 b9_34

abbrev t9_35 : Nat := 0x1f0017000b00070180014001a001e001e0
abbrev c9_35 := certify 6 P 12 9 t9_35 hosts10
def b9_35 := c9_35 39 0x1e0fc5f87f1fe4fcdf970760dc1785b0ae13c358670e71a632c7143285506a4948a944949252124149089911a2244289103ef0c86ba3 0x878000000015782c00000000005734b10f5db495d4d1da2a71057e0b979843bbee0aef037f82bbbc825e06ff057ef904bc0dffc212f00100b781bff8425a222016f037f82bdbe413f037ff084b444402de06eff109781bfdc213d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_35 : Good 11 6 P 12 9 t9_35 := grow level10 b9_35

abbrev t9_36 : Nat := 0x1d001c000b0007018001c001a000600160
abbrev c9_36 := certify 6 P 12 9 t9_36 hosts10
def b9_36 := c9_36 33 0x783f0fe8fc9fa7f2fecc1d83705e15c2786b0ce1ce12c5188b18510a412524244c88d1122144881f78684486e8b 0x100000000002aa3de000000059e01e0033c8034078bf4b3c0780035f7fc0b7480cb39e614af37beb7c0dfe0aef01097f82bf7c825e06ffe1096890f05bbbc8250e05fef904b848382de00012f0ef20b780004bc40002d0e05fb7c827e06ffe1094090f05a6aac25655509c0000277cc46862d30ea97 (by decide +kernel)
theorem h9_36 : Good 11 6 P 12 9 t9_36 := grow level10 b9_36

abbrev t9_37 : Nat := 0x1f001c000b0007018001c001a001600160
abbrev c9_37 := certify 6 P 12 9 t9_37 hosts10
def b9_37 := c9_37 41 0x783f17e1fd1f93f57e9fcdf97f67e3c1d83705e15c2786b0ce1ce2cc5589b1a632c71442904949252124149089911a2244289103ef0d0890d 0x21e0000000055e0b43fc0000000b3c03c0067900680f16816781bc077c435e06fdfe21dc024596005be2459a5b1a55966744eb3c0dfe0aef01097f82bf7c825e06ffe1097008805bc0dfe0afdf209781bff8425a243c16f000097877905bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_37 : Good 11 6 P 12 9 t9_37 := grow level10 b9_37

abbrev t9_38 : Nat := 0x1d001d000b0007018001c001a0006001e0
abbrev c9_38 := certify 6 P 12 9 t9_38 hosts10
def b9_38 := c9_38 36 0xf07e1fc9fa3f4fe5fd983b06e0bc2b84f0d619c39c258a311630a3144a94522a612524244c88d1122144881f78685486e8b 0xffff0ff10029eeee43d770e59e01e0033d3be789ac415f807800cda4418ee5bc16f98808ef9b456f81bfc15de0212ff057ef904bc0dffc212d121e0b777904a1c0bfdf2097088005a1c0beef20943817fbe412e11000b780004bc40002d0e05fb7c827e06ffe1094090f05a6aac25655509c0000277cc46862d30ea97 (by decide +kernel)
theorem h9_38 : Good 11 6 P 12 9 t9_38 := grow level10 b9_38

abbrev t9_39 : Nat := 0x1e001d000b0007018001c001a0016000e0
abbrev c9_39 := certify 6 P 12 9 t9_39 hosts10
def b9_39 := c9_39 41 0x783f17e1fc7fa3f27eafcdfa7f2fecc1d83705e15c2786b0ce1ce28c498c28c512a5148a984949252124149089911a2244289103ef0d0a90d 0x10707fffff895f8000003c8b0e0ffffff12bc0000000000afc03c006787ff0870f816780b4006bb87f4c7887c05a003501e1c21a1e45b0598639deefaef037f82bbc0425fe0afdf209781bff8425c023e16ff057f0084b843c42d0e05f77904a1c0bfdf2097088005bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_39 : Good 11 6 P 12 9 t9_39 := grow level10 b9_39

abbrev t9_40 : Nat := 0x1f001d000b0007018001c001a0016001e0
abbrev c9_40 := certify 6 P 12 9 t9_40 hosts10
def b9_40 := c9_40 44 0xf07e1fc5f8ff47e4fd3f97f57e6fd983b06e0bc2b84f0d619c39c598ab13634c658e28c512a5148a984949252124149089911a2244289103ef0d0a90d 0x47bbc3fc43cabc043c03bc4a70fef0ff1002bc0000000000afc03c006687ff08710716780b4006bfffc3fa5c455e02d001a80ffe10d1102d8acc31cef77d7781bfc15de0212ff057ef904bc0dffc212e01100b781bfc15fbe412f037ff084b444402d0e05f77904a1c0bfdf2097088005bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_40 : Good 11 6 P 12 9 t9_40 := grow level10 b9_40

abbrev t9_41 : Nat := 0x1f001f000b0007018001c001a001e001e0
abbrev c9_41 := certify 6 P 12 9 t9_41 hosts10
def b9_41 := c9_41 49 0x783f17e1fc7fa3f27eafd3f9bf2fecc1d83705e16c2b84f0d619c39c598ab13634c658e28e51aa2d4b295526a694ca9c4949252124149089911a2244289103ef0d0e90d 0x47bc0000000abc17ffff0ff0f12bc0000000000afc03c00667fff87f88016782f807788cf82d0fff00eff896c96618e77bbebbc0dfe0aeef209781bfc15fbe412f037ff084b804402de06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0ddfe212f037fb8427a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_41 : Good 11 6 P 12 9 t9_41 := grow level10 b9_41

abbrev t9_42 : Nat := 0xf000f000f0007000001c001e001e001e0
abbrev c9_42 := certify 6 P 12 9 t9_42 hosts10
def b9_42 := c9_42 30 0x1c1ac30760dc1785709e1ac338734728650aa0d4528951891922a434949252622644688910a2440fa1d 0x21c0b8866c15f037f82bbc0425fe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425c022016f037f82bf7c825e06ffe1096888805a1c0bf6f904fc0dffc2128121e0b40000148e620499 (by decide +kernel)
theorem h9_42 : Good 11 6 P 12 9 t9_42 := grow level10 b9_42

abbrev t9_43 : Nat := 0x17000f000f0007010000c001e001e001e0
abbrev c9_43 := certify 6 P 12 9 t9_43 hosts10
def b9_43 := c9_43 35 0x160c1d83705e16c2b84f0d619c399c383305606c4988b1449c93525a4648a90d2524949889912a2344488512207c8e9e3 0x544708f81bfc15dde412f037f82bf7c825e06ffe1097cccc0ad44440af81bfc15edf209f81bff8425d11100bf81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b6000014e9bbc0b6f2a8c98 (by decide +kernel)
theorem h9_43 : Good 11 6 P 12 9 t9_43 := grow level10 b9_43

abbrev t9_44 : Nat := 0x19000f000f0007010001c000e000e001e0
abbrev c9_44 := certify 6 P 12 9 t9_44 hosts10
def b9_44 := c9_44 31 0x160c1d83705e16c2b84f0d619c399c38824e49a92d2324548692924a4c44c89511a2244289103f0148e9e3 0x544708f81bfc15dde412f037f82bf7c825e06ffe1097cccc0ae34440afc40002fe06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bdbe413f037ff084a048782d000009c000014e9bbc0b6f2a8c98 (by decide +kernel)
theorem h9_44 : Good 11 6 P 12 9 t9_44 := grow level10 b9_44

abbrev t9_45 : Nat := 0x1b000f000f0007010001c000e001e001e0
abbrev c9_45 := certify 6 P 12 9 t9_45 hosts10
def b9_45 := c9_45 33 0x5830760dc1785b0ae13c358670e670e24c458c24e49a92d2324548692924a4c44c89511a2244289103f0348e9e3 0x2a23847c0dfe0aeef209781bfc15fbe412f037ff084be6660571a22057c0dfee109f444402fe06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bdbe413f037ff084a048782d000009c000014e9bbc0b6f2a8c98 (by decide +kernel)
theorem h9_45 : Good 11 6 P 12 9 t9_45 := grow level10 b9_45

abbrev t9_46 : Nat := 0x1f000f000f0007010001c001e001e001e0
abbrev c9_46 := certify 6 P 12 9 t9_46 hosts10
def b9_46 := c9_46 35 0x160c1d83705e16c2b84f0d619c399c38b315626c698cb1c49c93525a4648a90d2524949889912a2344488512207c8e9e3 0x2a23847c0dfe0aeef209781bfc15fbe412f037ff084be6660571a22057c0dfe0afdf209781bff8425d11100bf81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc2128121e0b6000014e9bbc0b6f2a8c98 (by decide +kernel)
theorem h9_46 : Good 11 6 P 12 9 t9_46 := grow level10 b9_46

abbrev t9_47 : Nat := 0x190017000f00070180014000e000e001e0
abbrev c9_47 := certify 6 P 12 9 t9_47 hosts10
def b9_47 := c9_47 40 0xf07e1fc5f93f2fe3fcd83b06e0bc2d85709e1ac338738430950ca1541a92522a512724648a90d2524949889911a2244289103ef0c8eba3 0x7fffffff8814c000000000057e0133733aaa6ae53e013e2288488ce92e8861e00247159e06ff05777904bc0dfe0afdf209781bff8425a2220168702fffbc82de06ff057b7c827e06ffe1096888805bc00025e06ff057ef904bc0dffc212d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_47 : Good 11 6 P 12 9 t9_47 := grow level10 b9_47

abbrev t9_48 : Nat := 0x1b0017000f00070180014000e001e001e0
abbrev c9_48 := certify 6 P 12 9 t9_48 hosts10
def b9_48 := c9_48 41 0x783f0fe2fc7f93f2fe6c1d83705e16c2b84f0d619c39c2984b1850ca1541a92522a512724648a90d2524949889911a2244289103ef0c8eba3 0x1e1fffffe0253e06ffffffff7915400000007bcaa000000000055e0b188188ef9b457f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0d7770853444402de06ff057b7c827e06ffe1096888805bc00025e06ff057ef904bc0dffc212d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_48 : Good 11 6 P 12 9 t9_48 := grow level10 b9_48

abbrev t9_49 : Nat := 0x1f0017000f00070180014001e001e001e0
abbrev c9_49 := certify 6 P 12 9 t9_49 hosts10
def b9_49 := c9_49 41 0x783f0fe2fc9f8ff2fe6c1d83705e16c2b84f0d619c39c698cb1c50ca1541a92522a512724648a90d2524949889911a2244289103ef0c8eba3 0x40000000000abc17c015fffffffe112af785782cc20623be6d15fe06ff05777904bc0dfe0afdf209781bff8425e002016f037ff084b444402de06ff057b7c827e06ffe1096888805bc00025e06ff057ef904bc0dffc212d11100b43817edf209f81bff84250243c169aab094caaa14d99ac0b712eac98 (by decide +kernel)
theorem h9_49 : Good 11 6 P 12 9 t9_49 := grow level10 b9_49

abbrev t9_50 : Nat := 0x1b0019000f0007018001c00060016001e0
abbrev c9_50 := certify 6 P 12 9 t9_50 hosts10
def b9_50 := c9_50 37 0x783f0fe2fd1fa7f1feac1d83705e15c2786b0ce1ce12c4988b18510a412724d48c9152622644688910a2440fbc381a8148ee93 0xfde21de22029ecc6c79576e5916e8976811dc68af316872c8b748f7008f1314ac4df4965d04bc000ce2bbc0dfe0aef01097f82bf7c825e06ffe1096888f85bbfc425e06ff7084f444402de00012f10000b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a6aac25955423000009c000027f988d0bcd30ea98 (by decide +kernel)
theorem h9_50 : Good 11 6 P 12 9 t9_50 := grow level10 b9_50

abbrev t9_51 : Nat := 0x1e0019000f0007018001c00160016000e0
abbrev c9_51 := certify 6 P 12 9 t9_51 hosts10
def b9_51 := c9_51 40 0xf07e1fc9f8bf47e5fc7fa7f67eafcd83b06e0bc2b84f0d619c39c5189318510a412724648a90d2524949889911a2244289103ef0d0291d 0x2000000000055078000000015f804d59640dd8a72cfb1518aa8ac59e00ac55a126a2f4afd111aa2cec55e00a9780ff816f8175695749af1facf037f82bbc0425fe0afdf209781bff8425c023e16ff057f0084b843c42de00012f10000b780004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_51 : Good 11 6 P 12 9 t9_51 := grow level10 b9_51

abbrev t9_52 : Nat := 0x1f0019000f0007018001c00160016001e0
abbrev c9_52 := certify 6 P 12 9 t9_52 hosts10
def b9_52 := c9_52 43 0x1e0fc3f93f17e8fcbf8ff4fecfd5f9b0760dc1785709e1ac338738b315626c698cb1c510a412724648a90d2524949889911a2244289103ef0d0291d 0x43c00000000aa201de21de02bf009a728c57776e596b54eaa9b315f802a77f08ee0a0965100ef0fdf22cf0054bc07fc0b7c0bb34aba4d78fd6781bfc15de0212ff057ef904bc0dffc212e01100b781bfc15fbe412f037ff084b444402de00012f10000b780004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_52 : Good 11 6 P 12 9 t9_52 := grow level10 b9_52

abbrev t9_53 : Nat := 0x1b001b000f0007018001c0006001e001e0
abbrev c9_53 := certify 6 P 12 9 t9_53 hosts10
def b9_53 := c9_53 40 0xf07e1fc5f8ff47e9fd583b06e0bc2b84f0d619c39c2589311630a2944a92522a612724d48c9152622644688910a2440fbc381a8348ee93 0x800000000015782c446789bb414c244206ec4496dffffffff012cf0378c40477d162bbc0dfe0aef01097f82bf7c825e06ffe1096888f85bbfc425e06ff7084f444402de06eff109781bfdc213d11100b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a6aac25955423000009c000027f988d0bcd30ea98 (by decide +kernel)
theorem h9_53 : Good 11 6 P 12 9 t9_53 := grow level10 b9_53

abbrev t9_54 : Nat := 0x1d001b000f0007018001c0016000e001e0
abbrev c9_54 := certify 6 P 12 9 t9_54 hosts10
def b9_54 := c9_54 43 0x1e0fc3f8bf27e5fc7fa3f37e9fd5fb30760dc1785709e1ac338738a311630a2944a92522a612724648a90d2524949889911a2244289103ef0d0691d 0xff0fffff10299ddcc3b265cafc00003c086a68cf135882bf00001e021d1e50375ea0afede22ed2202bf666311155cae13c30df44c967800007808b680401de4d15de06ff05778084bfc15fbe412f037ff084b804402d0e05fef904b844002de06eff109781bfdc213d11100b780004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_54 : Good 11 6 P 12 9 t9_54 := grow level10 b9_54

abbrev t9_55 : Nat := 0x1f001b000f0007018001c0016001e001e0
abbrev c9_55 := certify 6 P 12 9 t9_55 hosts10
def b9_55 := c9_55 46 0x3c1f8bf0fe4fc7f9bf2fe8fd5fa7f660ec1b82f0ae13c358670e71662ac4d8d319638a2944a92522a612724648a90d2524949889911a2244289103ef0d0691d 0x11ef00000f02af034b2e61d92d4574d19e26f0c53100ef10df115da0f94ab15de3595fc68af316782cf03439750ce96a2ce18088ef9bbd7781bfc15de0212ff057ef904bc0dffc212e01100b781bfc15fbe412f037ff084b444402de06eff109781bfdc213d11100b780004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_55 : Good 11 6 P 12 9 t9_55 := grow level10 b9_55

abbrev t9_56 : Nat := 0x1f001f000f0007018001c001e001e001e0
abbrev c9_56 := certify 6 P 12 9 t9_56 hosts10
def b9_56 := c9_56 51 0x1e0fc9f8bf0fe6fcbf8ff47ecfd5fa70760dc1785b0ae13c358670e71662ac4d8d319638a3946a8b52ca5549a9a532a712724648a90d2524949889911a2244289103ef0d0e91d 0x11ef00000002af009f035fffffffde457e0bef0aa91081bad1659f1debcc5ddcb3c027c0d0b4c3156e70d7f81bfc15dde412f037f82bf7c825e06ffe1097008805bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b780004bc0dfe0afdf209781bff8425a2220168702fdbe413f037ff084a048782d355612b2aa84e0000138c620499 (by decide +kernel)
theorem h9_56 : Good 11 6 P 12 9 t9_56 := grow level10 b9_56

abbrev t9_57 : Nat := 0x1e001e0019000701c001c001a001a00060
abbrev c9_57 := certify 6 P 12 9 t9_57 hosts10
def b9_57 := c9_57 41 0x783f87e8fc9f8bfa7f2fd9fabfc7e6c1d83705e16c2b84f0d619c39c3185314624c614628a528a494c22644a88d1122144881f83286482e87 0x1cbbbbfffc40b3c00047c25bc035e01320ffe0df0302ef005778804bc0152f0000eff202ef096f00d7698449b00facf037f82bbbc825e06ff057ef904bc0dffc212d111f0b7f82bbc0425fe0afe01097088005bfc15de0212ff057f0084bc21e217f037f82bdbe413f037ff084a048782d000009c000027000009ff311a18d30ea95 (by decide +kernel)
theorem h9_57 : Good 11 6 P 12 9 t9_57 := grow level10 b9_57

abbrev t9_58 : Nat := 0x1f001e0019000701c001c001a001a00160
abbrev c9_58 := certify 6 P 12 9 t9_58 hosts10
def b9_58 := c9_58 51 0x1e0fc3fc3f47e4fc5fc7f4fe5fc7fd3f97ecfd5fe3f360ec1b82f0b615c2786b0ce1ce1cc3585b1662ac4d8d319638a3145294524a612425044c89511a2244289103f0750c905 0x10f000000002ac3fddfffe2059e00023e12de01af009f100d0df32d2df00009784efc06bc0157ff78e6f9995f802bbc4025e00a978000707901778877806a1a61126c03eb7c0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a223e16ff05778084bfc15fc0212e10f10b780004bc40002de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_58 : Good 11 6 P 12 9 t9_58 := grow level10 b9_58

abbrev t9_59 : Nat := 0x1f001f0019000701c001c001a001a001e0
abbrev c9_59 := certify 6 P 12 9 t9_59 hosts10
def b9_59 := c9_59 55 0x1e0fc3fc3f47e4fc5f97f1ff1fd3fd3f97ecfd5fe3f360ec1b82f0b615c2786b0ce1ce1cc3585b1662ac4d8d319638a3946a8b52ca5549a9a532a712425044c89511a2244289103f0750e905 0x8f778679881560ffeffff102cf00011f10ef00d7804d0000000f8716f804fff06719792f80004bffffff0e81967802bbc4025e00a978000707901778877806a5a61126c03eb7c0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b780004bc40002de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_59 : Good 11 6 P 12 9 t9_59 := grow level10 b9_59

abbrev t9_60 : Nat := 0x1b001b001b000701c001c0002001e001e0
abbrev c9_60 := certify 6 P 12 9 t9_60 hosts10
def b9_60 := c9_60 27 0xec1b82f0ae13c358670e68a512a4948a98494925292514b089911a2244289103e83486b83 0x3c0dfe0aef01097f82bf7c825e06ffe1097444402fe06eff109781bfdc213d11100b781bbfc425e06ff7084f444402d0e05fb7c827e06ffe1094090f05a00000a4000027ca99d0bd30eca98 (by decide +kernel)
theorem h9_60 : Good 11 6 P 12 9 t9_60 := grow level10 b9_60

abbrev t9_61 : Nat := 0x1d001b001b000701c001c0012000e001e0
abbrev c9_61 := certify 6 P 12 9 t9_61 hosts10
def b9_61 := c9_61 43 0x1e0fc3f8bf47f0fc7fc7f4feafe5fe30760dc1785b0ae13c358670e70c628a2944a92522a61252494a49452c22644a88d1122144881f82a83486b93 0x40000000000ab55554bbbb72bc25ff843da059e00023b311a6ae8c53bb444777d04b3c0004793bb8df44c96780004ac03ddfe41c05d080401be6d15be06ff05777904bc0dfe0afdf209781bff8425a222016f000097880005bc0ddfe212f037fb8427a222016f0377f884bc0dfee109e888805bc0dfe0af6f904fc0dffc2128121e0b4000027000009c000027d999d0bd12eca98 (by decide +kernel)
theorem h9_61 : Good 11 6 P 12 9 t9_61 := grow level10 b9_61

abbrev t9_62 : Nat := 0x1f001b001b000701c001c0012001e001e0
abbrev c9_62 := certify 6 P 12 9 t9_62 hosts10
def b9_62 := c9_62 46 0x3c1f8bf0fe3fd1fc3f97f1fd5fa7fc60ec1b82f0b615c2786b0ce1ce1cc358b315638a2944a92522a61252494a49452c22644a88d1122144881f83a83486b93 0x10f000000002af0583fde0003de594e5983761e8b3c00047eb4cf0a334165a0fdfd312b41fa32ea57d2d65d280221be6ef5be06ff05777904bc0dfe0afdf209781bff8425a222016f0377f884bc0dfee109e888805bc0ddfe212f037fb8427a222016f0377f884bc0dfee109e888805bc0dfe0af6f904fc0dffc2128121e0b4000027000009c000027d999d0bd12eca98 (by decide +kernel)
theorem h9_62 : Good 11 6 P 12 9 t9_62 := grow level10 b9_62

abbrev t9_63 : Nat := 0x1e001d001b000701c001c001a0016000e0
abbrev c9_63 := certify 6 P 12 9 t9_63 hosts10
def b9_63 := c9_63 50 0x3c1f93f17e1fe1fa3f1fe5fcdfd3f67f2fd5fc7f4ff8c1d83705e16c2b84f0d619c39c3185314624c6146289528a454c24a49294928a5844c89511a2244289103f0650a90d 0x63a01fffde457e0000f01eb400000788f86887fff7916780008d13339d645596f8000b407ad000003c23bcd5568a69259e00012efe21e01df0000977ff880b48bc000254ee110e0ef32ea69862bcdefadf037f82bbbc825e06ff057ef904bc0dffc212d111f0b7f82bbc0425fe0afe01097087885a1c0beef20943817fbe412e11000b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_63 : Good 11 6 P 12 9 t9_63 := grow level10 b9_63

abbrev t9_64 : Nat := 0x1f001d001b000701c001c001a0016001e0
abbrev c9_64 := certify 6 P 12 9 t9_64 hosts10
def b9_64 := c9_64 54 0x3c1f87f27e2fe1fa3f2fe3fe3fa7f37f4fd9fcbf57f8c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c7146289528a454c24a49294928a5844c89511a2244289103f0750a90d 0x9777800087157c003fffbc8abc0001e03dc3fc0000000b3c000470ff1e12d1d2bf0001e00f5ffe10def402cf00009465552aeaa8aaf35559b1a496780004bbf8878077c000254f0000e10102eb69772bccffadf037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805a1c0beef20943817fbe412e11000b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_64 : Good 11 6 P 12 9 t9_64 := grow level10 b9_64

abbrev t9_65 : Nat := 0x1f001f001b000701c001c001a001e001e0
abbrev c9_65 := certify 6 P 12 9 t9_65 hosts10
def b9_65 := c9_65 58 0x3c1f8bf0fe4fc7fc3f47e6fcbfcbf8feafd3fd3f67f8c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c714728d516a594aa93534a654e24a49294928a5844c89511a2244289103f0750e90d 0x23de000000055e0bfffffffff12a83ffde4439a59780006ef1995f80008e2001c43bc057683dffff0d02d32cb41fbfa625683efffffe1df32cf0000953c000384400bb1a618af37beb7c0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_65 : Good 11 6 P 12 9 t9_65 := grow level10 b9_65

abbrev t9_66 : Nat := 0x1f001f001f000701c001c001e001e001e0
abbrev c9_66 := certify 6 P 12 9 t9_66 hosts10
def b9_66 := c9_66 62 0x3c1f93f17e1fcdf97f1ff0fd1fd3f97f1fd9fabf4ff8c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c714728d516a594aa93534a654e24e49a92d2b2554a69692ca5c44c89511a2244289103f0750e91d 0x9777800000157804f81b07fff98669165a0fe785de00019dc4857e0002321fffde3e005be00ab41fbbe625e00ab41f7e0001c1de65dad30c579bdf5be06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1094090f05a000013800004e0000138c620499 (by decide +kernel)
theorem h9_66 : Good 11 6 P 12 9 t9_66 := grow level10 b9_66

abbrev t9_67 : Nat := 0xf000f000f000f000001e001e001e001e0
abbrev c9_67 := certify 6 P 12 9 t9_67 hosts10
def b9_67 := c9_67 33 0x3835860ec1b82f0ae13c358670e68e50ca1541a8a512a312324548692924a4c45c89912a234548a516207d0e89d 0x10e05c43360af81bfc15de0212ff057ef904bc0dffc212e888805fc00025e06ff057ef904bc0dffc212e01100b781bfc15fbe412f037ff084b444402de00012f037f82bf7c825e06ffe1094090f05a00000a40000148a620499 (by decide +kernel)
theorem h9_67 : Good 11 6 P 12 9 t9_67 := grow level10 b9_67

abbrev t9_68 : Nat := 0x17000f000f000f010000e001e001e001e0
abbrev c9_68 := certify 6 P 12 9 t9_68 hosts10
def b9_68 := c9_68 33 0x5830760dc1785709e1ac338733870660ac0d893116289392324548692924a4c45c89912a234548a516207c8e89d 0x2a23847c0dfe0aef01097f82bf7c825e06ffe1097cccc0ad44440af81bfc15edf209f81bff8425d11100bf80004bc0dfe0afdf209781bff8425a222016f00009781bfc15fbe412f037ff084a048782d80000520000138a620499 (by decide +kernel)
theorem h9_68 : Good 11 6 P 12 9 t9_68 := grow level10 b9_68

abbrev t9_69 : Nat := 0x1f000f000f000f010001e001e001e001e0
abbrev c9_69 := certify 6 P 12 9 t9_69 hosts10
def b9_69 := c9_69 33 0x5830760dc1785709e1ac338733871662ac4d8d3196389392324548692924a4c45c89912a234548a516207c8e89d 0x1511c23e06ff05778084bfc15fbe412f037ff084be6660571a22057c0dfe0afdf209781bff8425d11100bf80004bc0dfe0afdf209781bff8425a222016f00009781bfc15fbe412f037ff084a048782d80000520000138a620499 (by decide +kernel)
theorem h9_69 : Good 11 6 P 12 9 t9_69 := grow level10 b9_69

abbrev t9_70 : Nat := 0x170017000f000f0180006001e001e001e0
abbrev c9_70 := certify 6 P 12 9 t9_70 hosts10
def b9_70 := c9_70 43 0x1e0fc3f8bf27e3fcbf9b0760dc1785b0ae13c358670e70660ac0d89311628a1942a83524a454a24e4949252622e44c89511a2a4528b103ef0c4eea3 0x7fff88000014f82f802bfffffff880a78427c0d9821876fa2c57f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff8425a222016f78004fc0dffc212d11100b780004bc0dfe0afdf209781bff84250243c169aab096caaa14e988d0b6d30ea98 (by decide +kernel)
theorem h9_70 : Good 11 6 P 12 9 t9_70 := grow level10 b9_70

abbrev t9_71 : Nat := 0x1b0017000f000f0180016000e001e001e0
abbrev c9_71 := certify 6 P 12 9 t9_71 hosts10
def b9_71 := c9_71 48 0xf07e1fc5f8ff27e8fcbf9bf4feafd983b06e0bc2d85709e1ac3387389311630a1942a83524a454a24e48c91521a4a4929311722644a88d1522945881f7870348e89d 0x700ffff00114da0f63be69bb9315c2d0a9735565768000f0011efd2ffed2022cb41ed0002cd323b41e3f4443fcb44b64431fdf0177aff037f82bbbc825e06ff057ef904bc0dffc212e01100b781bfdc213d11100b781bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b444402de00012f037f82bf7c825e06ffe1094090f05a6aac2595542300000520000138a620499 (by decide +kernel)
theorem h9_71 : Good 11 6 P 12 9 t9_71 := grow level10 b9_71

abbrev t9_72 : Nat := 0x1f0017000f000f0180016001e001e001e0
abbrev c9_72 := certify 6 P 12 9 t9_72 hosts10
def b9_72 := c9_72 50 0x3c1f87f17e4fcdf97f1fe8fd3fabf660ec1b82f0b615c2786b0ce1ce2cc5589b1a632c7143285506a4948a9449c91922a434949252622e44c89511a2a4528b103ef0c8e89d 0x7fff88000014f82f802ab69cd354582bf01ec10b86558eedaf0af7fff87800096781ad00bb900c3bbc9debfc0dfe0aeef209781bfc15fbe412f037ff084b804402de06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff8425a222016f00009781bfc15fbe412f037ff084b444402de00012f037f82bf7c825e06ffe1094090f05a6aac2532aa8520000138a620499 (by decide +kernel)
theorem h9_72 : Good 11 6 P 12 9 t9_72 := grow level10 b9_72

abbrev t9_73 : Nat := 0x1f001f000f000f018001e001e001e001e0
abbrev c9_73 := certify 6 P 12 9 t9_73 hosts10
def b9_73 := c9_73 54 0x3c1f87f17e4fd1fb3f57e9fcdf97f1e0ec1b82f0b615c2786b0ce1ce2cc5589b1a632c714728d516a594aa93534a654e24e48c91521a4a4929311722644a88d1522945881f7868748e89d 0x2000000000055e0be00ab4003ec77be326772bf0055a0f6e187f80f6085f0b30c7358455fe06ff05777904bc0dfe0afdf209781bff8425c022016f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de00012f037f82bf7c825e06ffe1096888805bc00025e06ff057ef904bc0dffc2128121e0b4d5584acaaa13800004e0000138a620499 (by decide +kernel)
theorem h9_73 : Good 11 6 P 12 9 t9_73 := grow level10 b9_73

abbrev t9_74 : Nat := 0x1d001b0017000f01c001a0016000e001e0
abbrev c9_74 := certify 6 P 12 9 t9_74 hosts10
def b9_74 := c9_74 54 0x3c1f87f17e4fd1fc3f8fe9fcbf8ff37eafe5fb3fa7f8c1d83705e16c2b84f0d619c39c3184b14622c6145289524a454c24648a90d292514a88b916a2b44c89511a2a4528b103f0550689d 0x1fa221dde6053155552eeedcb3c00003c087c003c003d6968000dcf44468b33316f8f0000cf800b4007ad00003c023813776999ea2df000f001df0f0000d7787887808bc3c0003568016800fce8203fbe8b15fe06ff05777904bc0dfe0afdf209781bff8425a2220168702fbbc8250e05fef904b844002de06eff109781bfdc213d11100b781bfc15edf209f81bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc2128121e0b4000027000009c0000148a620499 (by decide +kernel)
theorem h9_74 : Good 11 6 P 12 9 t9_74 := grow level10 b9_74

abbrev t9_75 : Nat := 0x1f001b0017000f01c001a0016001e001e0
abbrev c9_75 := certify 6 P 12 9 t9_75 hosts10
def b9_75 := c9_75 58 0x3c1f8bf0fe4fd1fc3f1ff2fe3fabf4fe6fcbfb3fa7f8c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c7145289524a454c24648a90d292514a88b916a2b44c89511a2a4528b103f0750689d 0x9f6f0790e815780f06558f2adb0b3c003c003de1e00033cd15a6aec8531fffffbde085b683f8efe98cda0fe002cd31eb41e064d96ab9acb7c3c00067c003c003d42008fef9bbd7f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06eff109781bfdc213d11100b781bfc15edf209f81bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc2128121e0b4000027000009c0000148a620499 (by decide +kernel)
theorem h9_75 : Good 11 6 P 12 9 t9_75 := grow level10 b9_75

abbrev t9_76 : Nat := 0x1f001f0017000f01c001a001e001e001e0
abbrev c9_76 := certify 6 P 12 9 t9_76 hosts10
def b9_76 := c9_76 62 0x3c1f93f17e1fd1fc3f37e5fc7fd3f97f1fd9fabf4ff8c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c714728d516a594aa93534a654e24648a90d292514a88b916a2b44c89511a2a4528b103f0750e89d 0x12eeff0ff002af0055a0f0a2092f9df0b3c3c000679deb4d555ca6d07f3c2e3fffff7b490b7c015683f8eef98cf802ad07818834be77c2da50407f7d59abfc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc2128121e0b4000027000009c0000148a620499 (by decide +kernel)
theorem h9_76 : Good 11 6 P 12 9 t9_76 := grow level10 b9_76

abbrev t9_77 : Nat := 0x1f001f001f000f01c001e001e001e001e0
abbrev c9_77 := certify 6 P 12 9 t9_77 hosts10
def b9_77 := c9_77 66 0x3c1fa3f27e2fc3fc3f67eafd3f9bf2fe3ff1fd3f97f1c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c714728d516a594aa93534a654e24e49a92d2b2554a69692ca5c45c8b515a2644a88d1522945881f83a8748e89d 0x25dde00000055e001be00ab41e13bb8f444696744469aab314f802ad07b70c3fc07b042e3fffff778ccb7c0037c015683e4b30c7779c55fe06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff84250243c16800004e000013800004e0000138a620499 (by decide +kernel)
theorem h9_77 : Good 11 6 P 12 9 t9_77 := grow level10 b9_77

abbrev t9_78 : Nat := 0x1f001f001f001f01e001e001e001e001e0
abbrev c9_78 := certify 6 P 12 9 t9_78 hosts10
def b9_78 := c9_78 66 0x3c1fc3f47e4fc5f87fc7f4fe5fc7f67eafd3f9bf2fe3c1d83705e16c2b84f0d619c39c3986b0b62cc5589b1a632c714728d516a594aa93534a654e24e49a92d2b2554a69692ca5c45c8b515a3646a8cd1d23947881f83a8748e89d 0x13eeef000002af00011f00075a017e03cfffffeeef42cf000df0055a0fecf312b402fc07e6a075a0fe785f8b30c7358275fe06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff84250243c16800004e000013800004e0000138a620499 (by decide +kernel)
theorem h9_78 : Good 11 6 P 12 9 t9_78 := grow level10 b9_78

abbrev t9_79 : Nat := 0x1c001a0007000601810180016000e00050
abbrev c9_79 := certify 6 P 12 9 t9_79 hosts10
def b9_79 := c9_79 24 0x1cc3585b33ac83e8248e89985e43444ba37868dc8a89150e2bc22a2103ea9d4bc8f 0xf037f82b8888856d0000560000840001f00007dfff84b0000840001fb756016ffff09408a214c0002100007fcab30adbd13c2f4000239ffe12840f20b4274242fffc041687f8005ef300a97 (by decide +kernel)
theorem h9_79 : Good 11 6 P 12 9 t9_79 := grow level10 b9_79

abbrev t9_80 : Nat := 0x1e001a0007000601810180016001e00050
abbrev c9_80 := certify 6 P 12 9 t9_80 hosts10
def b9_80 := c9_80 23 0x1cc3585b746f0d0f91d1328dc8a89150e2bc8684544207d0488954f29d4be17 0x3c0dfe0add5e005ffffc2514c1b8000420000fdfff04f0000840001ff2acc2b6f44f0be000108000219ffe12840f20b400001483c002991c1216ffff0977f0185afffd0a4b2e1098 (by decide +kernel)
theorem h9_80 : Good 11 6 P 12 9 t9_80 := grow level10 b9_80

abbrev t9_81 : Nat := 0x1e001e000700060181018001e001e00050
abbrev c9_81 := certify 6 P 12 9 t9_81 hosts10
def b9_81 := c9_81 20 0xe61ac2dba3786a1c57a2921a1145ba3122a07d0c89911224553ca7 0xf037f82b7578017ffff095078205ade89e1780002100007c00010afff0940001080003e0c3c82d000005200000a78003bfc01d8fc3216ffff096f2a1098 (by decide +kernel)
theorem h9_81 : Good 11 6 P 12 9 t9_81 := grow level10 b9_81

abbrev t9_82 : Nat := 0x1a000d000b0006010101c000a0016000d0
abbrev c9_82 := certify 6 P 12 9 t9_82 hosts10
def b9_82 := c9_82 23 0x19ee5830e61ac2d9c333ac83e2661b8912424245784584207e048893c674d65d57 0x3abaa0a443360af81bfc15b2efc2b114c23680002b000023bffe09c00008c21dc4188702f6bc482d4000237ffe12850f20b40000278780053637282dffe021687f8005e41c3e179124c95 (by decide +kernel)
theorem h9_82 : Good 11 6 P 12 9 t9_82 := grow level10 b9_82

abbrev t9_83 : Nat := 0x1e000d000b0006010101c001a0016000d0
abbrev c9_83 := certify 6 P 12 9 t9_83 hosts10
def b9_83 := c9_83 20 0xb061cc3585b386484848af8521145bc3103f0644c88912278ce9acb 0x443360af81bfc15b2efc2b499998621c0bdaf120b40001f0000235ffe1280003e143c82d000009e000014f00077f803b5f7682dffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_83 : Good 11 6 P 12 9 t9_83 := grow level10 b9_83

abbrev t9_84 : Nat := 0x1a000f000b0006010101c000a001e000d0
abbrev c9_84 := certify 6 P 12 9 t9_84 hosts10
def b9_84 := c9_84 22 0x33dcb061cc3585b386675907c4cc37122484848af08b0840fc0911278ce9d57 0x1d5d5052219b057c0dfe0ad977e1588a611b400015800011dfff04e00004610ee20c43817b5e2416a00011bfff094287905a000013c3c0029b1b9416fff010b461a3e189124c95 (by decide +kernel)
theorem h9_84 : Good 11 6 P 12 9 t9_84 := grow level10 b9_84

abbrev t9_85 : Nat := 0x1c000f000b0006010101c001a000e000d0
abbrev c9_85 := certify 6 P 12 9 t9_85 hosts10
def b9_85 := c9_85 21 0x67a160c3986b0b670cceb20f89985e224909098421145b81f822244f19d3 0xeaaac2910cd82be06ff056cbbf0ac55208da0000ac00008dfff84a00004620de20c43817b7e2416800011afff094307905a000013c7bc029afbb416fff010b4f2c8a98 (by decide +kernel)
theorem h9_85 : Good 11 6 P 12 9 t9_85 := grow level10 b9_85

abbrev t9_86 : Nat := 0x1e000f000b0006010101c001a001e000d0
abbrev c9_86 := certify 6 P 12 9 t9_86 hosts10
def b9_86 := c9_86 19 0x160c3986b0b670c9090915f0a4228b786207e0c899112244f19d3 0x2219b057c0dfe0ad977e15a4cccc310e05ed78905a0000f800011afff0940001f0a1e416800004f00000a78003bfc01dafbb416fff010b4f2c8a98 (by decide +kernel)
theorem h9_86 : Good 11 6 P 12 9 t9_86 := grow level10 b9_86

abbrev t9_87 : Nat := 0x1e001e000b0006018101c001a001e00050
abbrev c9_87 := certify 6 P 12 9 t9_87 hosts10
def b9_87 := c9_87 19 0x1cc3585b50e2bd1484516e8c49281f7868648689911224553ca7 0x3c0dfe0a9aeb0c316f44f0bc00010c000215ffe1280002100007c187905a6ee425644709c000027000009f8003bfc01d8fc3216ffff096f2a1098 (by decide +kernel)
theorem h9_87 : Good 11 6 P 12 9 t9_87 := grow level10 b9_87

abbrev t9_88 : Nat := 0x1e000f000f0006010101c001e001e000d0
abbrev c9_88 := certify 6 P 12 9 t9_88 hosts10
def b9_88 := c9_88 19 0x160c3986b0b670c989292322be1484516f0c40fc19132224489e3 0x110cd82be06ff056cbbf0ad2666618f037f82b6bc482d00007c00008d7ff84a0000f850f20b40000278000053c001dfe00ed7dda0b6f2a8c98 (by decide +kernel)
theorem h9_88 : Good 11 6 P 12 9 t9_88 := grow level10 b9_88

abbrev t9_89 : Nat := 0x1a001a0007000701810180006001e00070
abbrev c9_89 := certify 6 P 12 9 t9_89 hosts10
def b9_89 := c9_89 25 0x1310931201cc3585b8ca82622a21746f0d0fc0923a9151bc2122ba1c62e931222244c82f 0x100000000002a987533aabfa9f037f82b040482d800012c00021cffe09e6dd805bfffc2514c1b00007c00010800021affe09c0001f000043d932617aade11d54784eaa8847c0dfe0ae3e061592462099 (by decide +kernel)
theorem h9_89 : Good 11 6 P 12 9 t9_89 := grow level10 b9_89

abbrev t9_90 : Nat := 0x1c001a0007000701810180016000e00070
abbrev c9_90 := certify 6 P 12 9 t9_90 hosts10
def b9_90 := c9_90 29 0x988498a8989098b40e61ac2d99d646583e8248ec2f21ae8de1c1148a8dc8a94518a2444489903f08510e87 0x7f87ffff8814f800007810c77fffff808aa798533abcdabf037f82b888885680000568000250000420000fcfff09600010dcab00b7fff84a8a60f800011d7ff04f0000878f8105a0000017fff004fc0dfe0ae200615878004e1fe01380f55619d30ea95 (by decide +kernel)
theorem h9_90 : Good 11 6 P 12 9 t9_90 := grow level10 b9_90

abbrev t9_91 : Nat := 0x1e001a0007000701810180016001e00070
abbrev c9_91 := certify 6 P 12 9 t9_91 hosts10
def b9_91 := c9_91 28 0x9884989098a898b40e61ac2dc65746f0d0fc1923a9151bc3122a5146289111226417c2941288486e87 0x8000000000156214873a5a8aa1ab788965ca7897533abbeabf037f82b7fc482db595c16ffff0945306c0001f000042000086bff82700007c00010f1f020b4000002fffe009f81bfc15c7c0c2b000009f88004bde00ff010097f153618d30ea95 (by decide +kernel)
theorem h9_91 : Good 11 6 P 12 9 t9_91 := grow level10 b9_91

abbrev t9_92 : Nat := 0x1e001e000700070181018001e001e00070
abbrev c9_92 := certify 6 P 12 9 t9_92 hosts10
def b9_92 := c9_92 32 0x1310931213151316802801cc3585b8cae8de1a5549a994a28c51222244c81f05e0de0cc2986286514a3123a4348ae87 0x7f8800000014f804c446f18b4394f79852addefacfbbbc29e06ff056ff8905b6b2b82dfffe12a8a611ff057f0084a00000178000005fffc013f037f82b8801857c001dfe00ee1100978003bfc01dc22012f00077f803b844025e000eff0077ef55618d30ea95 (by decide +kernel)
theorem h9_92 : Good 11 6 P 12 9 t9_92 := grow level10 b9_92

abbrev t9_93 : Nat := 0x1e000d000b0007010101c001a0016000f0
abbrev c9_93 := certify 6 P 12 9 t9_93 hosts10
def b9_93 := c9_93 25 0xb0602801cc3585b38715626c6528a484848c51222244c81f05e0de0cc2986278ce9acb 0x544708fddde14f037f82b65df8571a29857fc15fc0212f808005efee00a43817bfe2416fff004fc0dfe0ae200615f00077f803b844025e000eff00741f7682fffe021687f8005ed2e8a97 (by decide +kernel)
theorem h9_93 : Good 11 6 P 12 9 t9_93 := grow level10 b9_93

abbrev t9_94 : Nat := 0x1c000e000b0007010101c001a000e00070
abbrev c9_94 := certify 6 P 12 9 t9_94 hosts10
def b9_94 := c9_94 23 0x33d0b0602801cc3585b386675907e22c2f28a484848c51222244c837823084f19d3 0x1d555852a23847eeef0a781bfc15b2efc2b154823680002b4000235ffe12fa78105efee00a43817bfe2416fff004fc0dfe0ae5de615e1100978003a11b9417fff010b4f2c8a98 (by decide +kernel)
theorem h9_94 : Good 11 6 P 12 9 t9_94 := grow level10 b9_94

abbrev t9_95 : Nat := 0x1e000e000b0007010101c001a001e00070
abbrev c9_95 := certify 6 P 12 9 t9_95 hosts10
def b9_95 := c9_95 24 0x160c05003986b0b670e2ac4d8ca5149090918a2444489903e0bc1bc198530c4f19d3 0x2a23847eeef0a781bfc15b2efc2b8d14c2bfe0afe01097c04002f7f700521c0bdff120b7ff8027e06ff05710030af8003bfc01dc22012f00077f803a0fbb417fff010b4f2c8a98 (by decide +kernel)
theorem h9_95 : Good 11 6 P 12 9 t9_95 := grow level10 b9_95

abbrev t9_96 : Nat := 0x1e000f000b0007010101c001a001e000f0
abbrev c9_96 := certify 6 P 12 9 t9_96 hosts10
def b9_96 := c9_96 24 0x160c05003986b0b670e2ac4d8ca5149090918a2444489903e0bc1bc198530c4f19d3 0x2a23847eeef0a781bfc15b2efc2b8d14c2bfe0afe01097c04002f7f700521c0bdff120b7ff8027e06ff05710030af8003bfc01dc22012f00077f803a0fbb417fff010b4f2c8a98 (by decide +kernel)
theorem h9_96 : Good 11 6 P 12 9 t9_96 := grow level10 b9_96

abbrev t9_97 : Nat := 0x1a0016000b00070181014000a001e00070
abbrev c9_97 := certify 6 P 12 9 t9_97 hosts10
def b9_97 := c9_97 30 0x26212624005003986b0b667591960fa1921b0dd08925c128be14c2128a424628911122640fbc374764f43ae7 0x40000000000aa72eae73b9c55df777853c0dfe0ae202415a000015a0000940001080003f9ffc1380002100007c988085acf008560000fffff097208085affee0a6ff8905bffc013f037f82b88018566ee425ffe021687f7885e0fff00c43e80148f26a95 (by decide +kernel)
theorem h9_97 : Good 11 6 P 12 9 t9_97 := grow level10 b9_97

abbrev t9_98 : Nat := 0x1c0016000b00070181014001a000e00070
abbrev c9_98 := certify 6 P 12 9 t9_98 hosts10
def b9_98 := c9_98 32 0x4c424c544c484c5a19e800a00730d616cceb232c1f43243617a098429151b92528a3144888913207de1c11422e8f43ae7 0x7f78877f8894c3bc403bc8a3ba5fc3a06555798433c10baeffbc829f777853c0dfe0ae222215a000015a0000940001080003f3ffc25000043fb8082d0000235ffe12c00021c42021687f8005fffc013f037f82b88018566ee425911c231ef009f3de505b1fee10c43e80148f26a95 (by decide +kernel)
theorem h9_98 : Good 11 6 P 12 9 t9_98 := grow level10 b9_98

abbrev t9_99 : Nat := 0x1e0016000b00070181014001a001e00070
abbrev c9_99 := certify 6 P 12 9 t9_99 hosts10
def b9_99 := c9_99 30 0x4c424c484c544c5a00a00730d616e32a2f8529151bc3124a514628911122640fbc383286504a1121ae8f43ae7 0x200000000005588440dd96a2a86acf1359729b44ba95e6f0577ddde14f037f82b7fc482df60001680003e000046bffc2500007c00010e21010b43fc002fffe009f81bfc15c400c2b377212c88e11800004fc001dfe00ee110096cd5d05b1fee10c43e80148f26a95 (by decide +kernel)
theorem h9_99 : Good 11 6 P 12 9 t9_99 := grow level10 b9_99

abbrev t9_100 : Nat := 0x1e001c000b0007018101c001a001600070
abbrev c9_100 := certify 6 P 12 9 t9_100 hosts10
def b9_100 := c9_100 32 0x9884989098f098a898fc98b4991401400e61ac2dc5589b1950fc1921a91517c2928a314488891320dde1c3142288492e87 0x200000000005547bc0000000b3c03c0067900680f16816780f0006beff816e9181673cc295e6f056fddde14f037f82b400482dfe0afe0109758ff85a0000f800021000042bffc2500007f9f8105a1fe0017fff004fc0dfe0ae5de615f99211833709708804bc001d0ff009fef55618d30ea95 (by decide +kernel)
theorem h9_100 : Good 11 6 P 12 9 t9_100 := grow level10 b9_100

abbrev t9_101 : Nat := 0x1e001e000b0007018101c001a001e00070
abbrev c9_101 := certify 6 P 12 9 t9_101 hosts10
def b9_101 := c9_101 35 0x131093121315131e131f93169322802801cc3585b8ab13632a5549a994a28c51222244c81f05e0dde1c198530c50ca2946243492e87 0xffff0ff10029eeee43d76d259e01e0033d3be789ac415f807800cda4418ee5bc16f98808ef9bbd6fddde14f037f82b400482dfe0afe01097808005bfc15fc0212f01000b43fc002fffe009f81bfc15c400c2be000eff0077cc908e44708f8003bfc01dc22012f00077f803b844025ef007fef55618d30ea95 (by decide +kernel)
theorem h9_101 : Good 11 6 P 12 9 t9_101 := grow level10 b9_101

abbrev t9_102 : Nat := 0x1a000f000e0007010101c000e001e000b0
abbrev c9_102 := certify 6 P 12 9 t9_102 hosts10
def b9_102 := c9_102 26 0x67b960c05003986b0b670cceb20f91988b0dc9895529a5946289111226417c0989b084949e3 0xeaea829511c23f777853c0dfe0ad977e1588a611b400015c000210000435ffc13c00021e20020bff82bf80425000000bfff8027e06ff0571f030af88004a1c0bef103fe02013e8dca0b6f2a8c98 (by decide +kernel)
theorem h9_102 : Good 11 6 P 12 9 t9_102 := grow level10 b9_102

abbrev t9_103 : Nat := 0x1e000f000e0007010101c001e001e000b0
abbrev c9_103 := certify 6 P 12 9 t9_103 hosts10
def b9_103 := c9_103 26 0x58301400e61ac2d9c38ab1363295529a594628911122640f82f06f06614c312324a4989e3 0x2a23847eeef0a781bfc15b2efc2b8d14c2bfe0afe01097c04002ffe0afe01094000002fffe009f81bfc15c400c2be000eff007708804bc001dfe00ef08804fc001dfe00ee7dda0b6f2a8c98 (by decide +kernel)
theorem h9_103 : Good 11 6 P 12 9 t9_103 := grow level10 b9_103

abbrev t9_104 : Nat := 0x1e001e000e0007018101c001e001e00030
abbrev c9_104 := certify 6 P 12 9 t9_104 hosts10
def b9_104 := c9_104 25 0x1400e61ac2da5549a994aa94d2ca3144888913207c1783778686514a312324a498b83 0x7ddde14f037f82ba002417ff057f0084bc04002dfe0afe01094000002fffe009f81bfc15c400c2be000eff0077cc908d911c27e000eff007708804bc001dfe00ef22eec3130eca96 (by decide +kernel)
theorem h9_104 : Good 11 6 P 12 9 t9_104 := grow level10 b9_104

abbrev t9_105 : Nat := 0x1e000f000f0007010101c001e001e000f0
abbrev c9_105 := certify 6 P 12 9 t9_105 hosts10
def b9_105 := c9_105 26 0x58301400e61ac2d9c38ab1363295529a594989292323144888913207c178378330a6189e3 0x2a23847eeef0a781bfc15b2efc2b8d14c2bfe0afe01097c04002ffe0afe01097ff8027e06ff056ff8905bffc013f037f82b8801857c001dfe00ee1100978003bfc01d07dda0bef2a8c98 (by decide +kernel)
theorem h9_105 : Good 11 6 P 12 9 t9_105 := grow level10 b9_105

abbrev t9_106 : Nat := 0x1e0016000f00070181014001e001e00070
abbrev c9_106 := certify 6 P 12 9 t9_106 hosts10
def b9_106 := c9_106 33 0x9884989098a898b401400e61ac2dc6545f0a496a4546f0c49a95529a594628911122640fbc383286504a1123ae8f43ae7 0xfef10f000129f009ffffffff1029d0120077ab2d77ddde14f037f82b7fc482df60001680003e00008400010afff0940001f000043884042dfe0afe01094000002fffe009f81bfc15c400c2b377212c88e11800004fc001dfe00ee110096cd5d05b1fee10c43e80148f26a95 (by decide +kernel)
theorem h9_106 : Good 11 6 P 12 9 t9_106 := grow level10 b9_106

abbrev t9_107 : Nat := 0x1e001a000f0007018101c0016001e00070
abbrev c9_107 := certify 6 P 12 9 t9_107 hosts10
def b9_107 := c9_107 35 0x131093121315131e131f93169322802801cc3585b8ab13632a1f83247522a378624d4aa94d2ca314488891320bde1c2941288496e87 0x7ef10ef10114f66363cab6c2c8b744b3fc8ee345798c3b1645ba477fc47898a5627a30b2e825e0002ed5df777853c0dfe0ad00120b7f82bf80425d62001680003e00008400010d7ff04e0000f800021c400416ff057f0084a0000017fff004fc0dfe0ae3e06158cb909734708f88004bde00ff010097f153618d30ea95 (by decide +kernel)
theorem h9_107 : Good 11 6 P 12 9 t9_107 := grow level10 b9_107

abbrev t9_108 : Nat := 0x1e001e000f0007018101c001e001e00070
abbrev c9_108 := certify 6 P 12 9 t9_108 hosts10
def b9_108 := c9_108 38 0x26212624262a262d263c263f2645005003986b0b715626c654aa9353295529a594628911122640f82f06ef0e0cc2986286514a3123a4b49ae87 0x40000000000abc0262233c4da1ca612210376224b70000000007967802bc62023be6ef5df777853c0dfe0ad00120b7f82bf80425e020016ff057f0084bc04002dfe0afe01094000002fffe009f81bfc15c400c2be000eff0077cc908e44708f8003bfc01dc22012f00077f803b844025e000eff0077ef55618d30ea95 (by decide +kernel)
theorem h9_108 : Good 11 6 P 12 9 t9_108 := grow level10 b9_108

abbrev t9_109 : Nat := 0x1e001e001e000701c101c001e001e00030
abbrev c9_109 := certify 6 P 12 9 t9_109 hosts10
def b9_109 := c9_109 25 0x1400e61ac2da5549a994aa94d2cac1c6281f05e0dd0ca294624649493113a2344ab83 0x3eeef0a781bfc15d00120bff82bf80425e020016ff057f0084a2ee842dd117c2b221e216f00077f803bc22013f00077f803b844025e000eff007708804bc001dfe00eee2eec3130eca96 (by decide +kernel)
theorem h9_109 : Good 11 6 P 12 9 t9_109 := grow level10 b9_109

abbrev t9_110 : Nat := 0x1e000f000f000f010101e001e001e000f0
abbrev c9_110 := certify 6 P 12 9 t9_110 hosts10
def b9_110 := c9_110 27 0x2c180a00730d616ce1c5589b194aa94d2ca4c4949191aa334728b11522640f82f06f06614c31 0x544708fddde14f037f82b65df8571a29857fc15fc0212f808005ffc15fc0212fff004fc0dfe0ad00120b7f82bf80425ffe009f81bfc15c400c2be000eff007708804bc001dfe00e90264099 (by decide +kernel)
theorem h9_110 : Good 11 6 P 12 9 t9_110 := grow level10 b9_110

abbrev t9_111 : Nat := 0x1e001e000f000f018101e001e001e00070
abbrev c9_111 := certify 6 P 12 9 t9_111 hosts10
def b9_111 := c9_111 40 0x9884989098a898f098b498fc991401400e61ac2dc5589b1952aa4d4ca554a69651aa334728b11522640f82f06ef0e0cc2986286514a3123a4b49ae87 0x3fffc400000a7c027c001dffffffc40053c201be00acc10c3b88dd2bfeeef0a781bfc15a002416ff057f0084bc04002dfe0afe01097808005bfc15fc0212f01000b7f82bf80425ffe009f81bfc15c400c2be000eff0077cc908e44708f8003bfc01dc22012f00077f803b844025e000eff0077ef55618d30ea95 (by decide +kernel)
theorem h9_111 : Good 11 6 P 12 9 t9_111 := grow level10 b9_111

abbrev t9_112 : Nat := 0x3c000f000c0103010301c001c000b000b0
abbrev c9_112 := certify 6 P 12 9 t9_112 hosts10
def b9_112 := c9_112 30 0x6cd42d7cb12cfa840c800281d0fc1c1f22248569f0754aaa4e991f8228444684d3c64be108b708a12404f03b87b 0x1dfbc004422fe2043ffbc29efde00221148102d819f54c3bc414e7bbc0b7fff84a0cc613c00021fffe12ecbc10b7f38827157823ffe012cbdd00b44006c0001f7800e91002100007d5df84a200360000f876f185e800047fffc25cc0042be00002bfffe1281264299 (by decide +kernel)
theorem h9_112 : Good 11 6 P 12 9 t9_112 := grow level10 b9_112

abbrev t9_113 : Nat := 0x3c000e000d0103010301c001c000b00070
abbrev c9_113 := certify 6 P 12 9 t9_113 hosts10
def b9_113 := c9_113 47 0x662a366a6636662e589641ce663a63fa1c7082f433d00b40014033ace87e0e0fa1922b23617a2924ab4d46aa552bc3ce998d3c66a4ccc9992b2a6528b796211424809e0778e28c43d931 0x7721dd8920ff79de136829f00000f1dd043baf441e00001e3bfef3bc44d053a400000000a26597777734a60000000000552040ae067d53fbc009c444414ae21e0b7333c14ffff094198c270000420000f80003efffc250000420000fecbc10b444008ff80027fe0aa38830b7087c14888011bbbf094846214ff054100185bc0dde20ef0368fe10ac0001f000023fffe12e600215f00001580003e0000fdfff0960001080c64299 (by decide +kernel)
theorem h9_113 : Good 11 6 P 12 9 t9_113 := grow level10 b9_113

abbrev t9_114 : Nat := 0x3c000f000d0103010301c001c000b000f0
abbrev c9_114 := certify 6 P 12 9 t9_114 hosts10
def b9_114 := c9_114 46 0xcc546cd4cc5cb12c839ccc6ccc74c7f438e105e867a0168002806759d0fc1c1f22b236179255a6a3590aa5e1eaa4e9a1131a78cd499993325654ca516f2c422849013c0ef1c43d931 0x21887766087fde77889a0a62bbbffffbca7bc04003c04a65487769c8659ab784d64a748000000014621d7777774aa0000000000552040ae067d53fbc009c444414ae21e0b7333c14ffff094198c278000420000fbfff09600010ecbc10b444008f66684a226613e9810959bc1f97ba016800021220042eefc252118853fc150400616f0377883bc0da3f842b00007c00008ffff84b9800857c0000560000fefff0960001080c64299 (by decide +kernel)
theorem h9_114 : Good 11 6 P 12 9 t9_114 := grow level10 b9_114

abbrev t9_115 : Nat := 0x3c000f000f0103010301c001c000f000f0
abbrev c9_115 := certify 6 P 12 9 t9_115 hosts10
def b9_115 := c9_115 44 0x70f366a662a41ce5896662e6636663a63fa1c7082f433d00b40014033ace87e0e0fc8d85eb4c88a8d642a95549d3422634f19a53532664aca994a2de5884509202781de3887b 0xea4377f7bbf8be188775e887fde7788a18a7c00000077410eebd10782cb4467913414e90000000028aeeedbbbbbc5900000000002a902057033ea9fde004e22220a5710f05b999e0a7fff84a0cc613800011bfff0977de085b0000851001fd99a12889984fffc02597ba016800021220042eefc25424109fff804a084082de06ef107781b47f08560000f800011ffff09730010af80000ac0001fdffe1281264299 (by decide +kernel)
theorem h9_115 : Good 11 6 P 12 9 t9_115 := grow level10 b9_115

abbrev t9_116 : Nat := 0x2a001c000601050083018000e001500030
abbrev c9_116 := certify 6 P 12 9 t9_116 hosts10
def b9_116 := c9_116 29 0x1b6c4692b1dc3d8284426c3722211446010fc092328bc8488525e886108bb0921dc48b27a2e3cd878eb 0x8930ea4ba0176119abf0bffff82707f8434506600010d7ff04f00008400010811010b5a0000ac0001f0000433ffc258000420000ffbe020b400010efff0943bfc02f400023d5fe4169fff84fde8d0561fc021781e884f7f4bc2d00e9052d2a6897 (by decide +kernel)
theorem h9_116 : Good 11 6 P 12 9 t9_116 := grow level10 b9_116

abbrev t9_117 : Nat := 0x2a001c000701050083018000e001500070
abbrev c9_117 := certify 6 P 12 9 t9_117 hosts10
def b9_117 := c9_117 27 0x93a411a4ac770f60a1109b0dc8a845118043f0251790d10ba3d108bb2321272b877842244798eb 0x11261d497402ec23357e17ffff04e0ff0868a0cc00021affe09e000108000210220216b40001580003fbffc258000420000fd1bc985ed330057bffc13c00021000042466482d659802b00007cbffc279beec0bfff8085ad2a6897 (by decide +kernel)
theorem h9_117 : Good 11 6 P 12 9 t9_117 := grow level10 b9_117

abbrev t9_118 : Nat := 0x2a001c000f0105008301c000e001500070
abbrev c9_118 := certify 6 P 12 9 t9_118 hosts10
def b9_118 := c9_118 31 0x24f6a4fe91e014b9108de309b0dc9a8451180f8687e0491d45e4b442cf3d1e8845d939092baf2b877842246e9bcb 0x5ffa0000004f7eab497e64497c0000000000aa7261e3b03095d1780e9d1021affe09e000108000210220216d79e094c8620ac0001f0000433ffc258000420000fd0be085ffa40fb4cc015efff04f00008400010909c10b7e883acb300560000f97ff84f593b617887f805e8f2ac97 (by decide +kernel)
theorem h9_118 : Good 11 6 P 12 9 t9_118 := grow level10 b9_118

def hosts9 : List Nat := [t9_0,t9_1,t9_2,t9_3,t9_4,t9_5,t9_6,t9_7,t9_8,t9_9,t9_10,t9_11,t9_12,t9_13,t9_14,t9_15,t9_16,t9_17,t9_18,t9_19,t9_20,t9_21,t9_22,t9_23,t9_24,t9_25,t9_26,t9_27,t9_28,t9_29,t9_30,t9_31,t9_32,t9_33,t9_34,t9_35,t9_36,t9_37,t9_38,t9_39,t9_40,t9_41,t9_42,t9_43,t9_44,t9_45,t9_46,t9_47,t9_48,t9_49,t9_50,t9_51,t9_52,t9_53,t9_54,t9_55,t9_56,t9_57,t9_58,t9_59,t9_60,t9_61,t9_62,t9_63,t9_64,t9_65,t9_66,t9_67,t9_68,t9_69,t9_70,t9_71,t9_72,t9_73,t9_74,t9_75,t9_76,t9_77,t9_78,t9_79,t9_80,t9_81,t9_82,t9_83,t9_84,t9_85,t9_86,t9_87,t9_88,t9_89,t9_90,t9_91,t9_92,t9_93,t9_94,t9_95,t9_96,t9_97,t9_98,t9_99,t9_100,t9_101,t9_102,t9_103,t9_104,t9_105,t9_106,t9_107,t9_108,t9_109,t9_110,t9_111,t9_112,t9_113,t9_114,t9_115,t9_116,t9_117,t9_118]
theorem level9 : ∀ h∈hosts9, Good 11 6 P 12 9 h := by
  intro h hh
  simp only [hosts9,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h9_0
  · exact h9_1
  · exact h9_2
  · exact h9_3
  · exact h9_4
  · exact h9_5
  · exact h9_6
  · exact h9_7
  · exact h9_8
  · exact h9_9
  · exact h9_10
  · exact h9_11
  · exact h9_12
  · exact h9_13
  · exact h9_14
  · exact h9_15
  · exact h9_16
  · exact h9_17
  · exact h9_18
  · exact h9_19
  · exact h9_20
  · exact h9_21
  · exact h9_22
  · exact h9_23
  · exact h9_24
  · exact h9_25
  · exact h9_26
  · exact h9_27
  · exact h9_28
  · exact h9_29
  · exact h9_30
  · exact h9_31
  · exact h9_32
  · exact h9_33
  · exact h9_34
  · exact h9_35
  · exact h9_36
  · exact h9_37
  · exact h9_38
  · exact h9_39
  · exact h9_40
  · exact h9_41
  · exact h9_42
  · exact h9_43
  · exact h9_44
  · exact h9_45
  · exact h9_46
  · exact h9_47
  · exact h9_48
  · exact h9_49
  · exact h9_50
  · exact h9_51
  · exact h9_52
  · exact h9_53
  · exact h9_54
  · exact h9_55
  · exact h9_56
  · exact h9_57
  · exact h9_58
  · exact h9_59
  · exact h9_60
  · exact h9_61
  · exact h9_62
  · exact h9_63
  · exact h9_64
  · exact h9_65
  · exact h9_66
  · exact h9_67
  · exact h9_68
  · exact h9_69
  · exact h9_70
  · exact h9_71
  · exact h9_72
  · exact h9_73
  · exact h9_74
  · exact h9_75
  · exact h9_76
  · exact h9_77
  · exact h9_78
  · exact h9_79
  · exact h9_80
  · exact h9_81
  · exact h9_82
  · exact h9_83
  · exact h9_84
  · exact h9_85
  · exact h9_86
  · exact h9_87
  · exact h9_88
  · exact h9_89
  · exact h9_90
  · exact h9_91
  · exact h9_92
  · exact h9_93
  · exact h9_94
  · exact h9_95
  · exact h9_96
  · exact h9_97
  · exact h9_98
  · exact h9_99
  · exact h9_100
  · exact h9_101
  · exact h9_102
  · exact h9_103
  · exact h9_104
  · exact h9_105
  · exact h9_106
  · exact h9_107
  · exact h9_108
  · exact h9_109
  · exact h9_110
  · exact h9_111
  · exact h9_112
  · exact h9_113
  · exact h9_114
  · exact h9_115
  · exact h9_116
  · exact h9_117
  · exact h9_118

abbrev t8_0 : Nat := 0x7000700070000000000e000e000e0
abbrev c8_0 := certify 6 P 12 8 t8_0 hosts9
def b8_0 := c8_0 29 0x1c368d63e0c3b0dc2f16c5713c6b19c7382605845194550d42505444992548d224852441f 0x781bfc1576f1052221847c0dfe0aeef209781bfc15fbe412f037ff084bc00402de06ffe1096888805bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff84252243c1690620499 (by decide +kernel)
theorem h8_0 : Good 11 6 P 12 8 t8_0 := grow level9 b8_0

abbrev t8_1 : Nat := 0xb0007000700000080006000e000e0
abbrev c8_1 := certify 6 P 12 8 t8_1 hosts9
def b8_1 := c8_1 30 0xec370bf83b0c5b15c4f1ac671cce368e298962d885194550d42505444992548d224852441f 0xf037f82aeab8250e05e66c10f037f82bf7c825e06ffe10946eee85bde00f8288615f037f82aede20a6888805bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff84252243c1690620499 (by decide +kernel)
theorem h8_1 : Good 11 6 P 12 8 t8_1 := grow level9 b8_1

abbrev t8_2 : Nat := 0xf000700070000008000e000e000e0
abbrev c8_2 := certify 6 P 12 8 t8_2 hosts9
def b8_2 := c8_2 32 0xec370bf83b0c5b15c4f1ac671cce368e398d62d8a6258c5194550d42505444992548d224852441f 0x1e06ff055d5704a1c0bccd821e06ff057ef904bc0dffc2128dddd0b7bc01f0510c2be06ff057b7c827e06ffe1096888805bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff84252243c1690620499 (by decide +kernel)
theorem h8_2 : Good 11 6 P 12 8 t8_2 := grow level9 b8_2

abbrev t8_3 : Nat := 0x1900070007008000800060006000e0
abbrev c8_3 := certify 6 P 12 8 t8_3 hosts9
def b8_3 := c8_3 34 0xe0f87e4f8be5f8fe6c3b0dc2f16c5713c6b19c73e8e21f0e4146515435094151126495234892149107e05 0xfffffff1025800000000137804fffffff8812f804fffffff8812c3aa5e6f7d2f81bfc15dde412f037f82bf7c825e06ffe10965e6685aa21846aef025111023e200016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1094890f05a0000138e620499 (by decide +kernel)
theorem h8_3 : Good 11 6 P 12 8 t8_3 := grow level9 b8_3

abbrev t8_4 : Nat := 0x1b0007000700800080006000e000e0
abbrev c8_4 := certify 6 P 12 8 t8_4 hosts9
def b8_4 := c8_4 37 0x383e2f87e4f8fe6f970ec370bc5b15c4f1ac671cfa38a625f0e499166146515435094151126495234892149107e0d 0x7ff87fff892f82ffffffff892c1e00003fc4fffffffc044be0b3c2a5e6f053f81bfc15dde412f037f82bf7c825e06ffe10965e6685aa21847c0d575a12888811f037fb8427a222016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1094890f05a0000138e620499 (by decide +kernel)
theorem h8_4 : Good 11 6 P 12 8 t8_4 := grow level9 b8_4

abbrev t8_5 : Nat := 0x1f000700070080008000e000e000e0
abbrev c8_5 := certify 6 P 12 8 t8_5 hosts9
def b8_5 := c8_5 41 0x383e4f8be1f9be5f8f0ec370bc5b15c4f1ac671cfa38e6358b7c396655936699967146515435094151126495234892149107e1d 0x21e1dffc404de00af05bffc3ffbc89fc0dc2131e152f3002a3c0dfe0aeef209781bfc15fbe412f037ff084b2f3342d510c23e06ff05555704a222047c0dfe0afdf209781bff8425a222016f037f82bdbe413f037ff084b444402de06ff057b7c827e06ffe1094890f05a0000138e620499 (by decide +kernel)
theorem h8_5 : Good 11 6 P 12 8 t8_5 := grow level9 b8_5

abbrev t8_6 : Nat := 0xd000b0007000000c000a0006000e0
abbrev c8_6 := certify 6 P 12 8 t8_6 hosts9
def b8_6 := c8_6 42 0xe0f87e8f93e2fa7e5f8fecfabe6fc3f1c3b0dc2f16c5713c6b19c738c625846058852942505484992548d224852441f435e374ecb 0x3f843fbc809601e0001e04de01e001af0000f01dfe01fe02025f00f0019f0000f00f7f087f79012f8000780ef8078006a01c1fe3e04dfc21fde404b30ea979bdf53e06ff05777904bc0dfe0afdf209781bff8425a2220168702fbbc8250e05fef904b844002de00012f037fb8427a222016f037f82bdbe413f037ff084a448782d0000053aaef02dffe021687f8005ed0e8a97 (by decide +kernel)
theorem h8_6 : Good 11 6 P 12 8 t8_6 := grow level9 b8_6

abbrev t8_7 : Nat := 0xf000b0007000000c000a000e000e0
abbrev c8_7 := certify 6 P 12 8 t8_7 hosts9
def b8_7 := c8_7 46 0xe0f8be1f8fe8f93eafa7e6f97ecfc3f2fc70ec370bc5b15c4f1ac671ce398d6198560d8a6258c529495094152126495234892149107d0d78dd3 0x80078077893782fff87f88012ffffffff892f807800cfff87f88012f82f807788cf82ffffffff892fff87f88012e2eef010e028b41e96196ef38aa7c0dfe0aeef209781bfc15fbe412f037ff084b444402de06eff109781bfc15fbe412f037ff084b444402de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c168000029d577816fff010b4f0c8a98 (by decide +kernel)
theorem h8_7 : Good 11 6 P 12 8 t8_7 := grow level9 b8_7

abbrev t8_8 : Nat := 0x13000b000700800040002000e000e0
abbrev c8_8 := certify 6 P 12 8 t8_8 hosts9
def b8_8 := c8_8 42 0xe0f8be1f8ff0f93e8fcbf1fabe9f9be5c3b0dc2f16c5713c6b19c738260583641f8d294950941521f4fb326495234892149107d0d 0x1fde3de3e24be0bfffffffe24b83c3c03c00a3fc1fe003da41c2003b7f48384400a3c17c01dfe23de0b680ef88df82dbb23d5ff054f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0abb788293f59a16c590c29e06eff109781bfdc2139fabe0b43fc0270331053c0dfe0af6f904fc0dffc2129121e0b40000148c620499 (by decide +kernel)
theorem h8_8 : Good 11 6 P 12 8 t8_8 := grow level9 b8_8

abbrev t8_9 : Nat := 0x15000b00070080004000a0006000e0
abbrev c8_9 := certify 6 P 12 8 t8_9 hosts9
def b8_9 := c8_9 41 0x383e1f93e2f97e3f9bf0fa3f1fa7f2fb30ec370bc5b15c4f1ac671ce11817d3907e34a52542505ead2126495234892149107d0d 0xff0ff0f10258000000001378078780eff87f878812f8078780eff87f878812c07800000014f803c3c07aff0ff878f947803c7807a1c1fe1e024de01de203b6cee95bbdf53e06ff05777904bc0dfe0afdf209781bff8425a2220168702fb13c13aaa03ebeaf42d8b21853c0ddfe212f037a6382755307e888805bc0dfe0af6f904fc0dffc2129121e0b40000148c620499 (by decide +kernel)
theorem h8_9 : Good 11 6 P 12 8 t8_9 := grow level9 b8_9

abbrev t8_10 : Nat := 0x17000b00070080004000a000e000e0
abbrev c8_10 := certify 6 P 12 8 t8_10 hosts9
def b8_10 := c8_10 44 0xe0f8be1f8fe4fa3e6f97f0fabe9fb3f2fc70ec370bc5b15c4f1ac671ce198560df4e4991651f8d29495094152126495234892149107d0d 0x3fffffffc497c160000000004dfffffffe24b00000000026c3c3c03c009fc163ffc3fc3c4a621c01e1e04de06ffffffef225ffc3fc43c09fc0dad0c9799c353e06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bb13c13aaa03fc0dffc2129facd0b62c8614f0377f884bc0dfee109e888805bc0dfe0af6f904fc0dffc2129121e0b40000148c620499 (by decide +kernel)
theorem h8_10 : Good 11 6 P 12 8 t8_10 := grow level9 b8_10

abbrev t8_11 : Nat := 0x1c000b0007008000c000a000600060
abbrev c8_11 := certify 6 P 12 8 t8_11 hosts9
def b8_11 := c8_11 41 0x383e2f87e8f93eafa7e6f97ecfc3f2fc7e3c3b0dc2f16c5713c6b19c73887e3907d34a52542505484992548d224852441f8450d 0x7fffffff892f82e1e00000004fe01e003383f8438784a3c0de02ce21af037dfe3dc3e44f80000000793c0ff78086894da0f5e5de4219e5365769ac13a6f037f82bbbc825e06ff057ef904bc0dffc212d121e0b645704a75208744f04b899502de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_11 : Good 11 6 P 12 8 t8_11 := grow level9 b8_11

abbrev t8_12 : Nat := 0x1d000b0007008000c000a0006000e0
abbrev c8_12 := certify 6 P 12 8 t8_12 hosts9
def b8_12 := c8_12 44 0xe0f87e2f8fe8f93e9f97eaf9becfc3f1fcb0ec370bc5b15c4f1ac671ce31897e394645f4e614a52542505484992548d224852441f8550d 0xfff0ff100258000000001341e00000004f00000000013f807800cd0fe10e20e28f016800d7ff0fe97112f80b4006beff1ee21027c003c03c009f8ff000106944003c03b4c9b5615aeb83ea7c0dfe0aeef209781bfc15fbe412f037ff084b444402d0e05e45704a6440843817d13c12aaa03f844002de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_12 : Good 11 6 P 12 8 t8_12 := grow level9 b8_12

abbrev t8_13 : Nat := 0x1f000b0007008000c000a000e000e0
abbrev c8_13 := certify 6 P 12 8 t8_13 hosts9
def b8_13 := c8_13 48 0xe0f8be1f8fe8f93eafa7e6f97ecfc3f2fc70ec370bc5b15c4f1ac671ce398d62df8e599564df4e69996714a52542505484992548d224852441f8750d 0x10f0f00f0026f05bffc3fc4009e00000000027f00f0019a1fc21c3c251e06f016710d781a780077880945ffe1fe2004fc7fbc04344a2d07f5865bbce2a9f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15915c12991021e06ff05744f04aaa80ff037ff084b444402de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_13 : Good 11 6 P 12 8 t8_13 := grow level9 b8_13

abbrev t8_14 : Nat := 0xf000f0007000000c000e000e000e0
abbrev c8_14 := certify 6 P 12 8 t8_14 hosts9
def b8_14 := c8_14 51 0x383e4f8be1f9be5f8fe8fc3ecfabe9fd3f2fc70ec370bc5b15c4f1ac671ce398d62d8661583629896314e5354b5194550d4a5254c4992548d224852441f475e3 0x7ffffff7912f804f81bffffffbc897c17de15ffffffc044b00000000026b1ef00f00029f009f0377ffff877914f804f81a0d0c9799c355e06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc2129121e0b4000014eabbc0b6f0a8c98 (by decide +kernel)
theorem h8_14 : Good 11 6 P 12 8 t8_14 := grow level9 b8_14

abbrev t8_15 : Nat := 0x17000f00070080004000e000e000e0
abbrev c8_15 := certify 6 P 12 8 t8_15 hosts9
def b8_15 := c8_15 48 0xe0f93e2f87e6f97e3fc3e8fd3f2fc7ecfabe9c3b0dc2f16c5713c6b19c73866158364991651f8d394d52d46515435294953126495234892149107d1d 0xffffffef225f009f037ffffff7912f82fbc2a077ffff01147803c0007b01c1fe200055e013e06f00eef21df009f034d9dd2b7386abc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1094fd6685b16430a781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc2129121e0b40000148c620499 (by decide +kernel)
theorem h8_15 : Good 11 6 P 12 8 t8_15 := grow level9 b8_15

abbrev t8_16 : Nat := 0x19000f0007008000c00060006000e0
abbrev c8_16 := certify 6 P 12 8 t8_16 hosts9
def b8_16 := c8_16 45 0x383e1f93e2fa3f0f97e3fa7ecfabf1fd3f2f9b0ec370bc5b15c4f1ac671ce21f8e414e5354b5194550d4a5254c4992548d224852441f8151d 0x10000000f026fffffff1025f009c3bffffc409f00000000027821de32ded29f0055dc23b82824f443bc3f7c8a3c015ffc3f880b4a3ffffffbe64de00aff2ef20d0029995da6c03e9fc0dfe0aeef209781bfc15fbe412f037ff084b444402d937812991021e200016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_16 : Good 11 6 P 12 8 t8_16 := grow level9 b8_16

abbrev t8_17 : Nat := 0x1b000f0007008000c0006000e000e0
abbrev c8_17 := certify 6 P 12 8 t8_17 hosts9
def b8_17 := c8_17 48 0xe0f8be1f93e3f9be5fa3f0fabe9fb3f2fc7f4c3b0dc2f16c5713c6b19c738a625f8e49916614e5354b5194550d4a5254c4992548d224852441f8351d 0x1fffffffe24be0bfffffffe24b0780000f793fffffff0892f82ffffffffc49b00000000027b0ff00f0f029f037ffffffbc89ac3ffbc8380a6d07ffffffef9934d6196efbbeabc0dfe0aeef209781bfc15fbe412f037ff084b444402de06c9ad094c8810f037fb8427a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_17 : Good 11 6 P 12 8 t8_17 := grow level9 b8_17

abbrev t8_18 : Nat := 0x1f000f0007008000c000e000e000e0
abbrev c8_18 := certify 6 P 12 8 t8_18 hosts9
def b8_18 := c8_18 52 0xe0f93e2f87e6f97e3fa3f0fb3eafa7f4fcbf1c3b0dc2f16c5713c6b19c738e6358b7e39665593669996714e5354b5194550d4a5254c4992548d224852441f8751d 0x10effffe2026f005782dffffffc044fe0bef0abffffffc409f00000000027b0ff00ef0129f005782e7ffff870894f802bc16cd0c9797e355e06ff05777904bc0dfe0afdf209781bff8425a222016f037f82b22b825322043c0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_18 : Good 11 6 P 12 8 t8_18 := grow level9 b8_18

abbrev t8_19 : Nat := 0x1e0019000700c000c000a000a00060
abbrev c8_19 := certify 6 P 12 8 t8_19 hosts9
def b8_19 := c8_19 41 0x383e1fc3e8f93e2fc7e9f97e3fd3f2fb3eafe3e6c3b0dc2f16c5713c6b19c738c6299464998521504992548d224852441f86505 0x1000f21cf026c3dc1bc62051e00023e12cf01af009908686f99695780004bc277e035e00affbc737ccc9fc015de2012f00567c00383c80abc43bc035b4234d807d3f81bfc15dde412f037f82bf7c825e06ffe1096888f85bfc15de0212ff057f0084b843c42de00012f10000b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_19 : Good 11 6 P 12 8 t8_19 := grow level9 b8_19

abbrev t8_20 : Nat := 0x1f0019000700c000c000a000a000e0
abbrev c8_20 := certify 6 P 12 8 t8_20 hosts9
def b8_20 := c8_20 45 0x383e1fc3e8f93e2fc7e9f97e3fd3f2fb3eafe3e6c3b0dc2f16c5713c6b19c738e6358b6599564d9a6659c521504992548d224852441f87505 0x10ef0de31026c1fdfffe2051e00023e21de01af009f0fe0d023d29f00009789e700cf802b7fffef711947802bbc4025e00acf7f8e80901578c33c06a342346007d4781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de00012f10000b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_20 : Good 11 6 P 12 8 t8_20 := grow level9 b8_20

abbrev t8_21 : Nat := 0x1b001b000700c000c0002000e000e0
abbrev c8_21 := certify 6 P 12 8 t8_21 hosts9
def b8_21 := c8_21 44 0xe0f8be1f93e3fc3e8f9be5fcbf1fabe9fd3ecfe30ec370bc5b15c4f1ac671ce2989649916614a52552545584992548d224852441f8350d 0x7fffffff892f82ffffffff892e5dde4439a4ff8006ef1993f80008c888690ef014da0f7bbcb3cb8ca3c0ddfc423e06e1ffde3be451e00012cf800708801556864bcdefa8f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bbfc425e06ff7084f444402de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_21 : Good 11 6 P 12 8 t8_21 := grow level9 b8_21

abbrev t8_22 : Nat := 0x1d001b000700c000c000a0006000e0
abbrev c8_22 := certify 6 P 12 8 t8_22 hosts9
def b8_22 := c8_22 44 0xe0f87e4f8bf0fa3e5f8fe6fc7e9fd3ecfcbeafe30ec370bc5b15c4f1ac671ce3189651916614a52552545584992548d224852441f8550d 0x1ffffe20004b07800000013f80003c07b8707fff8814780008e201c25c1a4fe0003c01effc7bff04c9fff78ef99694780004a7ffff0ef994780004bbf8878077c00025bef10e0f202acd0c979bdf51e06ff05777904bc0dfe0afdf209781bff8425a2220168702fbbc8250e05fef904b844002de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_22 : Good 11 6 P 12 8 t8_22 := grow level9 b8_22

abbrev t8_23 : Nat := 0x1f001b000700c000c000a000e000e0
abbrev c8_23 := certify 6 P 12 8 t8_23 hosts9
def b8_23 := c8_23 48 0xe0f8be1f93e3fc3e8f9be5fcbf1fabe9fd3ecfe30ec370bc5b15c4f1ac671ce398d62d9665593669996714a52552545584992548d224852441f8750d 0x43c003c0009bc17ffffe20004d07fbc886f8a2f000dde4227f00011c4038877449ed07bfff0d02d329b41fbfa625683cffffe1e0228f000096fc00384400abb4325e6f054781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06eff109781bfdc213d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_23 : Good 11 6 P 12 8 t8_23 := grow level9 b8_23

abbrev t8_24 : Nat := 0x1f001f000700c000c000e000e000e0
abbrev c8_24 := certify 6 P 12 8 t8_24 hosts9
def b8_24 := c8_24 52 0xe0f93e2f87e6f97e3fc3e8fd3f2fc7ecfabe9fe30ec370bc5b15c4f1ac671ce398d62d9665593669996714e5354b5595554d5a5655c4992548d224852441f8751d 0x11ef00000026f009f0360fff21cd228b41fcf0bbc0037804c9fc00047bffffc3844a7c027c0ddde423e013e0683ffffc4384ae1a192f3002a7c0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff84252243c16800004e0000138c620499 (by decide +kernel)
theorem h8_24 : Good 11 6 P 12 8 t8_24 := grow level9 b8_24

abbrev t8_25 : Nat := 0xf000f000f000000e000e000e000e0
abbrev c8_25 := certify 6 P 12 8 t8_25 hosts9
def b8_25 := c8_25 56 0xe0fa3e4f8be1fc3ecfabe9f9be5f8ff8fd3f2fc70ec370bc5b15c4f1ac671ce398d62d8661583629896314e5354b5194550d4a5254c4b92d4ad26495234a9294b107e1d4749d 0x7fffff77992f8006f802ad07fffffeef325e5dde3fc00516805f80fcd40eb41fcf0b8ffffeef121578006f802ad07a96196ef38aafc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1094890f05a000013800004e0000138a620499 (by decide +kernel)
theorem h8_25 : Good 11 6 P 12 8 t8_25 := grow level9 b8_25

abbrev t8_26 : Nat := 0x17000f000f0080006000e000e000e0
abbrev c8_26 := certify 6 P 12 8 t8_26 hosts9
def b8_26 := c8_26 52 0xe0f93e2f87e8fc3e6f97e3fb3eafa7f4fcbf1fe30ec370bc5b15c4f1ac671ce198560d92645945394d52d4651543529495312e4b52b4992548d2a4a52c41f4749d 0x1ffffffde44be013e06ffffffef22583c00000009f8ff790ef0145a0fe785c00f77e69214f802ad07ffc21c3be651e00ab41ffffffdde64d5ac32de6f7d5f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084a448782d00000520000138a620499 (by decide +kernel)
theorem h8_26 : Good 11 6 P 12 8 t8_26 := grow level9 b8_26

abbrev t8_27 : Nat := 0x1f000f000f008000e000e000e000e0
abbrev c8_27 := certify 6 P 12 8 t8_27 hosts9
def b8_27 := c8_27 56 0xe0fa3e4f8be1fc3ecfabe9f9be5f8ff8fd3f2fc70ec370bc5b15c4f1ac671ce398d62d9665593669996714e5354b5194550d4a5254c4b92d4ad26495234a9294b107e1d4749d 0x10efffdf3026f00075a017e0b7fffff79013f1fef1ed0228f002ed07af8c3fc0d6f85fffffee81914f8003ad00bf05b96196eb00aafc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1094890f05a000013800004e0000138a620499 (by decide +kernel)
theorem h8_27 : Good 11 6 P 12 8 t8_27 := grow level9 b8_27

abbrev t8_28 : Nat := 0x1b0017000f00c000a0006000e000e0
abbrev c8_28 := certify 6 P 12 8 t8_28 hosts9
def b8_28 := c8_28 48 0xe0f8be1fc3e8f93e3fcbf1fabe9f9be5fe3f4fb30ec370bc5b15c4f1ac671ce2989649916614651543549515512e4b52b4992548d2a4a52c41f8349d 0x3fffffffc497c171eefffff127f078000d5a003c003f01a222279a531ffffbde2653683f8efe98cda0fe002cd31eb41eff086f0f99478007800ef8780006b057579deefabf037f82bbbc825e06ff057ef904bc0dffc212d11100b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084a448782d000009c0000148a620499 (by decide +kernel)
theorem h8_28 : Good 11 6 P 12 8 t8_28 := grow level9 b8_28

abbrev t8_29 : Nat := 0x1f0017000f00c000a000e000e000e0
abbrev c8_29 := certify 6 P 12 8 t8_29 hosts9
def b8_29 := c8_29 52 0xe0f93e2f87f0fa3e6f97e3fd3f2fc7ecfabe9fe30ec370bc5b15c4f1ac671ce398d62d9665593669996714651543549515512e4b52b4992548d2a4a52c41f8749d 0x43bffff8809bc015e0b87f7fff8813f83c0006a03f844b348a6d07f3c2e3ffff7b4cca6d00bf0378ee890cda017e06bffe1c1e22518ac32de670d5f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084a448782d000009c0000148a620499 (by decide +kernel)
theorem h8_29 : Good 11 6 P 12 8 t8_29 := grow level9 b8_29

abbrev t8_30 : Nat := 0x1f001f000f00c000e000e000e000e0
abbrev c8_30 := certify 6 P 12 8 t8_30 hosts9
def b8_30 := c8_30 56 0xe0fa3e4f8be1fc3ecfabe9f9be5f8ff8fd3f2fc70ec370bc5b15c4f1ac671ce398d62d9665593669996714e5354b5595554d5a5655c4b92d4ad26495234a9294b107e1d4749d 0x23ddffa6004d68007f804f81affffff1e12780fff1cd2229f0055a0f6e187f80f6085c7fffef01114da001fe013e06e16196e77caafc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1094890f05a000013800004e0000138a620499 (by decide +kernel)
theorem h8_30 : Good 11 6 P 12 8 t8_30 := grow level9 b8_30

abbrev t8_31 : Nat := 0x1f001f001f00e000e000e000e000e0
abbrev c8_31 := certify 6 P 12 8 t8_31 hosts9
def b8_31 := c8_31 56 0xe0fc3e8f93e2f87f8fd3f2fc7ecfabe9f9be5f8f0ec370bc5b15c4f1ac671ce398d62d9665593669996714e5354b5595554d5a5655c4b92d4ad364d5334e9394f107e1d4749d 0x12eeec400026f00004fc0037c015683d7fffe780214f8003ad00bf01f77d047c015683db861fe03d82170961966b08ab3c0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1094890f05a000013800004e0000138a620499 (by decide +kernel)
theorem h8_31 : Good 11 6 P 12 8 t8_31 := grow level9 b8_31

abbrev t8_32 : Nat := 0xa0007000600010080006000e00050
abbrev c8_32 := certify 6 P 12 8 t8_32 hosts9
def b8_32 := c8_32 21 0x383b0c731ac5b38e1f264458dc9144509464af8a62107c8939da7 0x21c0bcc89429e06ff057dcd00ace3420ae0001080003f7ffc13c0002110ee20bf81bfc15b7e241680003ffffc25281e416c3c0029f4eee063fffc1390a6c95 (by decide +kernel)
theorem h8_32 : Good 11 6 P 12 8 t8_32 := grow level9 b8_32

abbrev t8_33 : Nat := 0xb0007000600010080006000e000d0
abbrev c8_33 := certify 6 P 12 8 t8_33 hosts9
def b8_33 := c8_33 20 0xe0ec31cc6b16ce38860944509464af114b707c992249139da7 0x21c0bcc89429e06ff057dcd00ac111105a1c0bffef20b781bfc15b7e2416800011bfff094a87905b00000a78003bfc01df46f6063fffc1390a6c95 (by decide +kernel)
theorem h8_33 : Good 11 6 P 12 8 t8_33 := grow level9 b8_33

abbrev t8_34 : Nat := 0xe000700060001008000e000e00050
abbrev c8_34 := certify 6 P 12 8 t8_34 hosts9
def b8_34 := c8_34 20 0xe0ec31cc6b16ce344509464af8a4452de3107c992249139da7 0x438179912853c0dfe0afb9a015c111105fc0dfe0adbf120b40001f800042fffc2500007ca07905b00000a78003bfc01df46f6063fffc1390a6c95 (by decide +kernel)
theorem h8_34 : Good 11 6 P 12 8 t8_34 := grow level9 b8_34

abbrev t8_35 : Nat := 0xf000700060001008000e000e000d0
abbrev c8_35 := certify 6 P 12 8 t8_35 hosts9
def b8_35 := c8_35 20 0xe0ec31cc6b16ce38c62944509464af114b707c992249139da7 0x10e05e644a14f037f82bee68056088882de06ffff10b781bfc15b7e2416800011bfff094a87905b00000a78003bfc01df46f6063fffc1390a6c95 (by decide +kernel)
theorem h8_35 : Good 11 6 P 12 8 t8_35 := grow level9 b8_35

abbrev t8_36 : Nat := 0x1a0007000600810080006000e00050
abbrev c8_36 := certify 6 P 12 8 t8_36 hosts9
def b8_36 := c8_36 22 0xe1f8f1cc6b16fa3f0e1f474998dc91e5d11424af1162107e09224e7 0x20000000004d3e1d54eaf36b3c0dfe0abbbc00b7fff84a298360000840001fcffe09e00010ef9930b42a9e14f036e00885a0000473ffc25281e416800004e0f000a7d3bb818d0a6895 (by decide +kernel)
theorem h8_36 : Good 11 6 P 12 8 t8_36 := grow level9 b8_36

abbrev t8_37 : Nat := 0x1e000700060081008000e000e00050
abbrev c8_37 := certify 6 P 12 8 t8_37 hosts9
def b8_37 := c8_37 22 0xe1f97e3c731ac5be8fc3445092be29434452de3107e1926489244e7 0x10f000000026f009a0f0aa755bb59e06ff055dde005bfffc25343330bf81b700442d00007c0001f000042fffc2500007ca07905a0000138000029e000eff0077d1bd818d0a6895 (by decide +kernel)
theorem h8_37 : Good 11 6 P 12 8 t8_37 := grow level9 b8_37

abbrev t8_38 : Nat := 0xc000a0006000100c000a000600010
abbrev c8_38 := certify 6 P 12 8 t8_38 hosts9
def b8_38 := c8_38 23 0x731ac5b46021f424991162f227314dc912bd8707de369dd365ecba3dc3 0x781bfc150222216960001580002100007c0001f7ffe12c0002163e0416b5ffc15c00021d9e0416a0cb10b444008c2b3282f0013ffd8216800987f6005e0027842c42d0eca896 (by decide +kernel)
theorem h8_38 : Good 11 6 P 12 8 t8_38 := grow level9 b8_38

abbrev t8_39 : Nat := 0xd000a0006000100c000a000600090
abbrev c8_39 := certify 6 P 12 8 t8_39 hosts9
def b8_39 := c8_39 23 0x3c31cc6b16e2184461c47e15264454dc912bd2107d09225e374ecb71f87 0x2c0488f7cd6a7c0dfe0afff010b7f82a040482d2c0002b00007c0001080003f7ffc13c00021d9e04168fff84e4c3c82d00000521e0013d9dca0b7ff8085a1fe0017f00f10b5fffa1490cae95 (by decide +kernel)
theorem h8_39 : Good 11 6 P 12 8 t8_39 := grow level9 b8_39

abbrev t8_40 : Nat := 0xe000a0006000100c000a000e00010
abbrev c8_40 := certify 6 P 12 8 t8_40 hosts9
def b8_40 := c8_40 21 0x731ac5b47c9911537244af4858707d09225e369ea774d97c5dc3 0x781bfc15cc0120be0001080003f7ffc13c00021d9e04168fff84e3b2c82d11002300000521e0013d9dca0b4004ffff84bbfb082d0013fffe09f43ecc2f0eca896 (by decide +kernel)
theorem h8_40 : Good 11 6 P 12 8 t8_40 := grow level9 b8_40

abbrev t8_41 : Nat := 0xf000a0006000100c000a000e00090
abbrev c8_41 := certify 6 P 12 8 t8_41 hosts9
def b8_41 := c8_41 23 0x3c3f2c731ac5b8c6298651f264454de35244af4841f4248978dd371f87 0x17ffc3fc400a2c4088f7cd6a7c0dfe0affef20b781bfc159802416c0002100007efff82700007c00010ecf020b47ffc27261e41680000290f0009ecee505bffc042dffff10bdfffa1490cae95 (by decide +kernel)
theorem h8_41 : Good 11 6 P 12 8 t8_41 := grow level9 b8_41

abbrev t8_42 : Nat := 0xd000b0006000100c000a0006000d0
abbrev c8_42 := certify 6 P 12 8 t8_42 hosts9
def b8_42 := c8_42 23 0x387e5f8fe9fc3f1c731ac5b88611485092bc452dc1f26489245e374ecb 0x40000000009bc0003c0771e003ff0c2784cea37b73859fe1fffe204b804067a24b53e06ff057ff8085bfc15ffde4168702f6fc482d0000237ffe12950f20b6000014f00077f803b637682dffe021687f8005ed0e8a97 (by decide +kernel)
theorem h8_42 : Good 11 6 P 12 8 t8_42 := grow level9 b8_42

abbrev t8_43 : Nat := 0xe000b0006000100c000a000e00050
abbrev c8_43 := certify 6 P 12 8 t8_43 hosts9
def b8_43 := c8_43 23 0x3c3f2c731ac5b485092be29114b78c52507e19434992249178dd3b1f87 0xbc21fffe2051840067a24b53e06ff057ffbc82f0e05edf8905a0000fc000217ffe1280003e0000f930f20b4000027000009c000027e000eff0076c6ed05bffc042d07f78863fffc1390eac95 (by decide +kernel)
theorem h8_43 : Good 11 6 P 12 8 t8_43 := grow level9 b8_43

abbrev t8_44 : Nat := 0xf000b0006000100c000a000e000d0
abbrev c8_44 := certify 6 P 12 8 t8_44 hosts9
def b8_44 := c8_44 25 0x387e3f97e9fc3f1fcbf3c731ac5b8c62986521424af114b707c992249178dd3 0x1000000000268000000001341ef03fffc28f56146f6e70ae0000000004d4000000000a3c021fde404d660047c22b53e06ff057ff7905bc0dfe0affef20b43817b7e2416800011bfff094a87905b00000a78003bfc01db1bb416fff010b4f0c8a98 (by decide +kernel)
theorem h8_44 : Good 11 6 P 12 8 t8_44 := grow level9 b8_44

abbrev t8_45 : Nat := 0x1a000b0006008100c0002000e00050
abbrev c8_45 := certify 6 P 12 8 t8_45 hosts9
def b8_45 := c8_45 27 0x3c3e1fcbe3c731ac5b87fe3434998dc91e5fa748509f4caf1162107ee782489f1f57 0xf01fffe0f7f87f000109bc07fff83d49d9d3eaf46b3c0dfe0acc0120b66b41f94c1b00007f3ff8278000430a64c2db02009e6a5e148702e3e6c42d315842b0000239ffe12940f20b7ce004b200360f000a40aaba0ce0088f04c95 (by decide +kernel)
theorem h8_45 : Good 11 6 P 12 8 t8_45 := grow level9 b8_45

abbrev t8_46 : Nat := 0x1c000b0006008100c000a000600050
abbrev c8_46 := certify 6 P 12 8 t8_46 hosts9
def b8_46 := c8_46 26 0xf0f87f2f971cc6b16e1ff8d0d2662ff4c89e9f8f48509884452dc1fb9e11247c7 0x781003b07b0e0fc000427f03ff0c1da4cee9f57a359e06ff056608885b15c0fea40d80003f3ffc2544f843b0837b62cc2d0ff00522a9e138702f73c482d800042fffc252a1e416f9c00964006c3de014813594198f0ac95 (by decide +kernel)
theorem h8_46 : Good 11 6 P 12 8 t8_46 := grow level9 b8_46

abbrev t8_47 : Nat := 0x1e000b0006008100c000a000e00050
abbrev c8_47 := certify 6 P 12 8 t8_47 hosts9
def b8_47 := c8_47 26 0xe1fc3e3f97f2c731ac5bf8fd3e9d21424af8a4452de3107ee78650d26489247c7 0x10f000000026887020076137ffffff8812f78fe000212d378553abcdacf037f82b366fc2d0ff009f700a05b352f0a43817b7e241680003f000085fff84a0000f940f20b7ce004b20036000013800004fc001dfe00e813594198f0ac95 (by decide +kernel)
theorem h8_47 : Good 11 6 P 12 8 t8_47 := grow level9 b8_47

abbrev t8_48 : Nat := 0xe000e0006000100c000e000e00010
abbrev c8_48 := certify 6 P 12 8 t8_48 hosts9
def b8_48 := c8_48 18 0x1cc6b16caf4a4452dd3161c1f464992249178da7a9dc3 0x1e06ff055b7e2418800021000042fffc250000423b2c82d1100230000052000013f00077f803b637682d0013fffe12b83acc310eca896 (by decide +kernel)
theorem h8_48 : Good 11 6 P 12 8 t8_48 := grow level9 b8_48

abbrev t8_49 : Nat := 0xf000e0006000100c000e000e00090
abbrev c8_49 := certify 6 P 12 8 t8_49 hosts9
def b8_49 := c8_49 24 0xf0fcbf4c731ac5b8c629864af8b529114b78d53107d1926489245e371f87 0x678087808714f804c8800cf40d6abc0dfe0affef20b781bfc15dbf120bc0001f00007c00010bfff0940001f00007c987905a00000a4000027e000eff0076c6ed05affef20c5fffa1490cae95 (by decide +kernel)
theorem h8_49 : Good 11 6 P 12 8 t8_49 := grow level9 b8_49

abbrev t8_50 : Nat := 0xf000f0006000100c000e000e000d0
abbrev c8_50 := certify 6 P 12 8 t8_50 hosts9
def b8_50 := c8_50 27 0x387e5f8fe9fc3f1fcbf4fcff5c731ac5b8c629865314a5192bc452dc1f26489245e3 0x8f781fffe137804dfffffff1028991dc6f6ab0aeffffc3fbc8a700003c0438a7c027ffffffe204de013120f33d035aaf037f82bffbc82de06ff057ff7905bc0dfe0adbf120b400008dfff84a543c82d8000053c001dfe00ed8dda0b6f0a8c98 (by decide +kernel)
theorem h8_50 : Good 11 6 P 12 8 t8_50 := grow level9 b8_50

abbrev t8_51 : Nat := 0x1e000f0006008100c000e000e00050
abbrev c8_51 := certify 6 P 12 8 t8_51 hosts9
def b8_51 := c8_51 27 0x3c3e1fd3f2f97e3c731ac5bf8fa74c529464af8a4452de3107ee78651d26489247c7 0xf01fffe0f41c1f800084fe013e07fe183be013599dd3eab86b3c0dfe0acd9bf0b7f80205b352f0a781bfc15b7e241680003f000085fff84a0000f940f20b7ce004b20036000013800004fc001dfe00e813594198f0ac95 (by decide +kernel)
theorem h8_51 : Good 11 6 P 12 8 t8_51 := grow level9 b8_51

abbrev t8_52 : Nat := 0xe000700070001008000e000e00070
abbrev c8_52 := certify 6 P 12 8 t8_52 hosts9
def b8_52 := c8_52 24 0x50383b0c731ac5b38da3995555354544509464c5244892641f0bc378a631 0xbbbc09438179912853c0dfe0afb9a015f7803f01a9057844002dfe0af70084fffc013f037f82b7fc482dffe009f81bfc150200616f00077f803bc04025fe00e8e264099 (by decide +kernel)
theorem h8_52 : Good 11 6 P 12 8 t8_52 := grow level9 b8_52

abbrev t8_53 : Nat := 0xf000700070001008000e000e000f0
abbrev c8_53 := certify 6 P 12 8 t8_53 hosts9
def b8_53 := c8_53 24 0x50383b0c731ac5b38da3996318a5555354544509464c5244892641f0bc37 0x17778128702f32250a781bfc15f73402bef007e03520afff8027e06c11110b7f82bdc0213fff004fc0dfe0adff120b7ff8027e06ff054080185bc001dfe00e90264099 (by decide +kernel)
theorem h8_53 : Good 11 6 P 12 8 t8_53 := grow level9 b8_53

abbrev t8_54 : Nat := 0x16000700070081000000e000e00070
abbrev c8_54 := certify 6 P 12 8 t8_54 hosts9
def b8_54 := c8_54 26 0x70d1b0e0ea30500731ac5b38d1a49564d8be458dd4544509314912249907e1982611 0x2352085595c148e82e193047eeef0a781bfc15f737c2b08cc23f880053fc15ae0109c00008dfff84bd00042dffe009f81b800442dffe009f81bfc150200616800004fc001dfe00e8e264099 (by decide +kernel)
theorem h8_54 : Good 11 6 P 12 8 t8_54 := grow level9 b8_54

abbrev t8_55 : Nat := 0x1a0007000700810080006000e00070
abbrev c8_55 := certify 6 P 12 8 t8_55 hosts9
def b8_55 := c8_55 26 0xe1f8fe5f200c833224c8c0731ac5be8fc387e458dd4544509464c5244892642f82621 0x8000000001340000000009aa8000000871640000000009bffffffc04961dfffffe24d78553abcda6f037f82aeef002dfffe128a60d800011dfff04fcfc082dffe009f81bfc15bfe2416fff004fc0dfe0a81f030b788004bde00f8e264099 (by decide +kernel)
theorem h8_55 : Good 11 6 P 12 8 t8_55 := grow level9 b8_55

abbrev t8_56 : Nat := 0x1e000700070081008000e000e00070
abbrev c8_56 := certify 6 P 12 8 t8_56 hosts9
def b8_56 := c8_56 30 0xe1f97e3f200c89320cc8c01401cc6b16fa3f0e55936655151142519314912249907c2f0de198a631 0x21e00000004de0134fc43c00438b3ffc3ffc4097c0270effffe0227de152f37be9feeef0a781bfc157778016ffff09445308ff82bf80425000000bfff8027e06ff056ff8905bffc013f037f82a0400c2de000eff007708804bc001dfe00e8e264099 (by decide +kernel)
theorem h8_56 : Good 11 6 P 12 8 t8_56 := grow level9 b8_56

abbrev t8_57 : Nat := 0xd000b0007000100c000a0006000f0
abbrev c8_57 := certify 6 P 12 8 t8_57 hosts9
def b8_57 := c8_57 33 0x387e3f97e9f200f0fc7c9b3224c833290c9e32300500731ac5b916218454548509314912249907c2f0dde374ecb 0x1504a9f55b053e0001e03be01e001a86f93a06c70590887f77704bfc21fde404bf2b0114e093c03c0035e0001e03bfe01fe02026f0000f01df00f000d5c3235d77fd4fddde14f037f82b404442d7ef8053fc15a002416bfb80290e05eff8905bffc013f037f82a0400c2de000eff0074237682fffe021687f8005ed0e8a97 (by decide +kernel)
theorem h8_57 : Good 11 6 P 12 8 t8_57 := grow level9 b8_57

abbrev t8_58 : Nat := 0xe000b0007000100c000a000e00070
abbrev c8_58 := certify 6 P 12 8 t8_58 hosts9
def b8_58 := c8_58 37 0x387e3f97e9fc3f1f200c833cbc9b3224c9e3230f3f2900500731ac5b9564d9954548509314912249907c2f0de198a63178dd3 0x10000000002698632fcc9829f00f00198000000000059e1e1fe2004b22af0111d4a20000000004d5553eaaac92a6b01155897c03c0035fde3fc2024be01e00335cd3eb2a492a2f01115c96e1d52f3782a7eeef0a781bfc15a002416ff057f0084bc04002d7f700521c0bdff120b7ff8027e06ff054080185bc001dfe00ee1100978003bfc01df1bb416fff010b4f0c8a98 (by decide +kernel)
theorem h8_58 : Good 11 6 P 12 8 t8_58 := grow level9 b8_58

abbrev t8_59 : Nat := 0xf000b0007000100c000a000e000f0
abbrev c8_59 := certify 6 P 12 8 t8_59 hosts9
def b8_59 := c8_59 37 0x387e3f97e9f200f0f20cf1f26cc893278c8c3290f2fcf0500731ac5b9564d996318a61951521424c5244892641f0bc3778dd3 0x30c65f99304d200000000053e01e0033fbcdf0123b95f732fcc892488dc0426825ee65f99304988be0246826f00f0019fff0ff10025f00f0019800000000134ee47f7b304fe010fef2026d3010c1237a9fbbbc29e06ff056800905bfc15fc0212fff004fc0dfe0ad00120b5fdc0148702f7fc482dffe009f81bfc150200616f00077f803a11bb417fff010b4f0c8a98 (by decide +kernel)
theorem h8_59 : Good 11 6 P 12 8 t8_59 := grow level9 b8_59

abbrev t8_60 : Nat := 0x16000b00070081004000a000e00070
abbrev c8_60 := certify 6 P 12 8 t8_60 hosts9
def b8_60 := c8_60 37 0x387e3f97f0fc7f2fcfc80320cc893230c9b3278ca401401cc6b16e2ff4e458dfe3517a748509314912249907e1982611436e7 0x20000000004d00000000026b7741fdb9829800000000137c03fffc409b1e740d8e0973d2010e02e2b800000000137f87f878092c3c3c03bc49a4074438838a7078000070947ffffff1012db3ba56ef054fddde14f037f82b6fc482d54e842ac60fbfff0951d5785a0329056e98e0a55481f0e05eff8905bffc013f037f82a0400c2d000009f8003bfc01dc220128373b6198f06a95 (by decide +kernel)
theorem h8_60 : Good 11 6 P 12 8 t8_60 := grow level9 b8_60

abbrev t8_61 : Nat := 0x1c000b0007008100c000a000600070
abbrev c8_61 := certify 6 P 12 8 t8_61 hosts9
def b8_61 := c8_61 34 0xe1fa7e5fc3f1f8ff2fcfc80320cc9b3224c9e3230ca401401cc6b16e1ff8e458bfd351521424c5244892643784621 0x83c00000009fc03c00676823fbd982797cd0336825825bc821b851cd596eab70a3d99a4552427a73c86fbcccaffffffffc4970f000000f27f00f0019c1fc21c3c251e02d001afbfc7b88409eef0a979bdf55f777853c0dfe0acc1110b62b81f3a9042fffc2544f843c598c2d7f700521c0bdff120b7ff8027e06ff054177985b844025e000e8e462099 (by decide +kernel)
theorem h8_61 : Good 11 6 P 12 8 t8_61 := grow level9 b8_61

abbrev t8_62 : Nat := 0x1e000b0007008100c000a000e00070
abbrev c8_62 := certify 6 P 12 8 t8_62 hosts9
def b8_62 := c8_62 37 0x387e3fa7e5fc3f1fcbf3f200c83326cc893278c8c32900500731ac5bf8e55937d39954548509314912249907c2f0de198a631 0x10ef0ff10026800000000137807800cdffe1fe2004f0000000002687fbc043809e8000000000a6ad11fffe2f2bfff0ff10025a1e000000051e01e00333ffc3fc3c4a3c03c00667ff87f8879461e152f3782abeeef0a781bfc159b37e16994c21fe0ae89e09558c1fe020016bfb80290e05eff8905bffc013f037f82a0400c2de000eff007708804bc001dfe00e8e264099 (by decide +kernel)
theorem h8_62 : Good 11 6 P 12 8 t8_62 := grow level9 b8_62

abbrev t8_63 : Nat := 0xe000e0007000100c000e000e00030
abbrev c8_63 := certify 6 P 12 8 t8_63 hosts9
def b8_63 := c8_63 33 0x3c3f2fd305032001cc6b16e55936655554d594c5244892641f0bc37866298c5194a5312748d255e3d1f87 0x5f4443fc040abc015430f1c0157aaf6ab02944307f81bfc15a002416ff057f0084bc04002dfe0afe01094000002fffe009f81bfc150200616f00077f803b844025e000eff007708804bc001dfe00ee1100978003bfc01db1bb416c7f78831fffe1290eca95 (by decide +kernel)
theorem h8_63 : Good 11 6 P 12 8 t8_63 := grow level9 b8_63

abbrev t8_64 : Nat := 0xf000e0007000100c000e000e000b0
abbrev c8_64 := certify 6 P 12 8 t8_64 hosts9
def b8_64 := c8_64 41 0x387e5f8fe9fc3f1f200c89320cf2fd3c8c326cca43278f3fd70500731ac5b9564d996318a6195554d594c5244892641f0bc37465294c5e3 0x20000000004de013e8c847b154535187fe008715f8080000012d662b809d58aa001e01e1e4de0139d0bf22ac93c02662f40d5d497ffc3fc004960000000004de0135d4bf22e893c01523001c0157aafbbbc29e06ff056800905bfc15fc0212fff004fc0dfe0ad00120b7f82bf80425000000bfff8027e06ff054080185bc001dfe00ef08804fc001dfe00ee8dda0b6f0a8c98 (by decide +kernel)
theorem h8_64 : Good 11 6 P 12 8 t8_64 := grow level9 b8_64

abbrev t8_65 : Nat := 0x16000e00070081004000e000e00030
abbrev c8_65 := certify 6 P 12 8 t8_65 hosts9
def b8_65 := c8_65 38 0xf0f87e3f97f2fd3c803224c833230c9b3290c9e01401cc6b16e2f4a6458dd31f8d5553565e9cc5244892641f8660984519f1ee7 0x7f500030efc04f804309bc026fd3ff0c1ff009ee66f04d990affbc7bbc4897c027ffffffc409708ef8f7ff945ff00f000128f009b7674adbf1a9fbbbc29e06ff056df8905a00008400010bfff09400010a1aaf0b406520aff82bf804258152216fd5bc29ffe009f81bfc150200616800004fc001dfe00ee1100941b9ab0ce0088f06a95 (by decide +kernel)
theorem h8_65 : Good 11 6 P 12 8 t8_65 := grow level9 b8_65

abbrev t8_66 : Nat := 0x1a000e0007008100c0006000e00030
abbrev c8_66 := certify 6 P 12 8 t8_66 hosts9
def b8_66 := c8_66 36 0xf0f87f2f8fe9fd3c80320cc9b3224c9e3230ca401401cc6b16e1ff8d19916374c55553565e5cc5244892642f826214a7c7 0x2fd40efc1f80cf2bf1f429bf5077f07e4cd9def2c0a7fc7e1f83db54dd8a9ba15ff807788092c0000000009bfc43bfc77fc03bc40497fc43bfc761be3dc2044da7854bcce1aafbbbc29e06ff056600905b35a0fca60d800021bffe09c00010e20020b7f82bf80425fb5221695bc21ffe009f81bfc1503e0616f100097bc01fe02012835556198f0ca95 (by decide +kernel)
theorem h8_66 : Good 11 6 P 12 8 t8_66 := grow level9 b8_66

abbrev t8_67 : Nat := 0x1e000e0007008100c000e000e00030
abbrev c8_67 := certify 6 P 12 8 t8_67 hosts9
def b8_67 := c8_67 39 0x387f0f97e3fd3f2fa7c803224c833230c9b3290c9e01401cc6b16fe39564d9955553565314912249907c2f0de198a631465294c7c7 0x21e00000004d20fd40efc26f0056eef2bef2428fff010e02182751dc8c029cea7388e174afffffffc4097c0260000000004dffffffe204b03bc3fc004a3c0278f0a9797e355f777853c0dfe0acd9bf0b4ca610ff057f0084bc04002dfe0afe01094000002fffe009f81bfc150200616f00077f803b844025e000eff007708804bc001dfe00e833576198f0ca95 (by decide +kernel)
theorem h8_67 : Good 11 6 P 12 8 t8_67 := grow level9 b8_67

abbrev t8_68 : Nat := 0xf000f0007000100c000e000e000f0
abbrev c8_68 := certify 6 P 12 8 t8_68 hosts9
def b8_68 := c8_68 41 0x387e3f97e9f200f0f224c833c7c8c326cca43278f2fd3f3fd70500731ac5b9564d996318a6195554d595314a519314912249907c2f0dde3 0xa1547f6aa09fc027bffffffc40a697aae026662bccc3fb33449333c04ab04be0139987f66e092667809560960000000004d83de01e00053e01326ee5db39053e00abffffff8809fc015330f1c0157aafbbbc29e06ff056800905bfc15fc0212fff004fc0dfe0ad00120b7f82bf80425ffe009f81bfc15bfe2416fff004fc0dfe0a810030b78003bfc01d08dda0bef0a8c98 (by decide +kernel)
theorem h8_68 : Good 11 6 P 12 8 t8_68 := grow level9 b8_68

abbrev t8_69 : Nat := 0x16000f00070081004000e000e00070
abbrev c8_69 := certify 6 P 12 8 t8_69 hosts9
def b8_69 := c8_69 41 0x387e5f8ff0fc7f2fd3f5fcfc803224c833230c9b3290c9e01401cc6b16e2f91637f8d5553565e9d314a519314912249907e1982611476e7 0x390ef1fffe147804da2b9decde14fe001ff7912c0fff004389bc0278f3a066d04de00ac3480438478afffffffc4097c027ffffffc409783fc000000a7000000000147800007090eb3ba56e0054fddde14f037f82b6fc482d0000237ffe12a3aaf0b406520aff82bf80425ea8e09d5481fe06ff056ff8905bffc013f037f82a0400c2d000009f8003bfc01dc220128373b6198f06a95 (by decide +kernel)
theorem h8_69 : Good 11 6 P 12 8 t8_69 := grow level9 b8_69

abbrev t8_70 : Nat := 0x1a000f0007008100c0006000e00070
abbrev c8_70 := certify 6 P 12 8 t8_70 hosts9
def b8_70 := c8_70 38 0xe1fc3f1f8fe9fcbe5fd3f3fd7c80320cc89326cc8c3278ca401401cc6b16e1ff8e458dd55535654c529464c5244892642f82621 0x8cea3fb730516f3c048d04b017720f7613c3bfff84409a1b39ded561477518868a84f4d5d2ef670a35e70111209680f79ff0e146f3c86fc44caa0000001fe4dffffffe024b87800000013d896f196ef14dfa23b88044f443bc3f480a38aeeb3bdc155f777853c0dfe0acc0120b66b41f3298437ffc13e40020b7f82bf80425ffe009f81bfc15bfe2416fff004fc0dfe0a81f030b788004bde00f8e264099 (by decide +kernel)
theorem h8_70 : Good 11 6 P 12 8 t8_70 := grow level9 b8_70

abbrev t8_71 : Nat := 0x1e000f0007008100c000e000e00070
abbrev c8_71 := certify 6 P 12 8 t8_71 hosts9
def b8_71 := c8_71 41 0x387e5f8fe9fc3f1fd3f2fd7f3f200c89320cc8c326cca432780500731ac5bf8e55936655554d595314a519314912249907c2f0de198a631 0x10f000000026f009fffffff10258000000001341fe0000004fc000000000a3c02683ffc03840a7c015ed110ff11e2afffffff1025f009c3bffffbc89f00000001e27e0ff00ef0129f00544d0c95b80157f777853c0dfe0acd9bf0b4ca610ff057f0084bc04002dfe0afe01097ff8027e06ff056ff8905bffc013f037f82a0400c2de000eff007708804bc001dfe00e8e264099 (by decide +kernel)
theorem h8_71 : Good 11 6 P 12 8 t8_71 := grow level9 b8_71

abbrev t8_72 : Nat := 0x1e001e000700c100c000e000e00030
abbrev c8_72 := certify 6 P 12 8 t8_72 hosts9
def b8_72 := c8_72 42 0xe1fc3f1f8fe5fd3f2fe3e9fd7f3fe7c803224c833230c9b3290c9e01401cc6b16e55936655554d594c5244892641f0bc37866298c5194a531 0x23de0000004d0000000000a26cc9795784de00aeccd22132137802a3c003fbc80a61b325ed56146ccd21a2a12f802affffff790144b4444007f8abffffffc4097c026177790df1147e001da65c4fdffffffe0253e00a99a192b7002afeeef0a781bfc15a002416ff057f0084bc04002dfe0afe01094000002fffe009f81bfc150200616f00077f803b844025e000eff007708804bc001dfe00e8c264099 (by decide +kernel)
theorem h8_72 : Good 11 6 P 12 8 t8_72 := grow level9 b8_72

abbrev t8_73 : Nat := 0xe000e000e000100e000e000e00010
abbrev c8_73 := certify 6 P 12 8 t8_73 hosts9
def b8_73 := c8_73 25 0x32000500731ac5b9564d9955553565354cd3958707c2f0dd194a531264a92c5c3 0x888011fbbbc29e06ff056800905bfc15fc0212f01000b7f82bf80425e020016ff057f0084a732c42d110023e000eff0077844027e000eff007708804bc001dfe00ef27330310eca896 (by decide +kernel)
theorem h8_73 : Good 11 6 P 12 8 t8_73 := grow level9 b8_73

abbrev t8_74 : Nat := 0xf000e000e000100e000e000e00090
abbrev c8_74 := certify 6 P 12 8 t8_74 hosts9
def b8_74 := c8_74 35 0x3c3f2fd3f8c140c800731ac5b9564d996318a6195554d594d5334e507c2f0de1d8b635465294c4992a4b171f87 0x3f804b84434a7c027c001d618085f9a3d5f777814cccc21e06ff056800905bfc15fc0212fff004fc0dfe0ad00120b7f82bf80425e020016ff057f0084a843c42de000eff007708804bc001dfe00ee1100978003bfc01dc22012f00077f803bd8ccc0c5fffa1490cae95 (by decide +kernel)
theorem h8_74 : Good 11 6 P 12 8 t8_74 := grow level9 b8_74

abbrev t8_75 : Nat := 0xf000f000e000100e000e000e000d0
abbrev c8_75 := certify 6 P 12 8 t8_75 hosts9
def b8_75 := c8_75 44 0xe1fa7e5f8ff0fc7c80326cc89320cf2fd3f8f290c9e3230f3fd7f9c1401cc6b16e55936658c62986555535654c529464d5334e507c2f0dc992a4b1 0x13a67415544a3c0037c01521bb95d56e15fe0001eef328db99de774229fffffef2025f000df0055662f99cb24f009f000754ce822b292f802b840375198c1eaf4a7c01568007fd03c6bd156abeeef0a781bfc15a002416ff057f0084bffc013f037f82b400482dfe0afe01097ff8027e06ff056800905bfc15fc0212a10f10b78003bfc01d7088053c001dfe00e8a264099 (by decide +kernel)
theorem h8_75 : Good 11 6 P 12 8 t8_75 := grow level9 b8_75

abbrev t8_76 : Nat := 0x1e000f000e008100e000e000e00050
abbrev c8_76 := certify 6 P 12 8 t8_76 hosts9
def b8_76 := c8_76 41 0x3c3e1fe3f4fcbe9f97e3f200c9b3224c833290c9e32300500731ac5b9564d99555535654c529464d5334e507c2f0de198a631264a92c7c7 0x167d80028fdc8cd1555028f000df005781f78e0ef8006f802b5d020c11112bfffffef2025f000df0057fffff79012f804fbc03af8754b9d02abfbbbc29e06ff056800905bfc15fc0212f01000b7f82bf80425ffe009f81bfc15a002416ff057f0084a843c42de000eff007708804bc001dfe00ef08804fc001dfe00e813594198f0ac95 (by decide +kernel)
theorem h8_76 : Good 11 6 P 12 8 t8_76 := grow level9 b8_76

abbrev t8_77 : Nat := 0xf000f000f000100e000e000e000f0
abbrev c8_77 := certify 6 P 12 8 t8_77 hosts9
def b8_77 := c8_77 44 0xe1fa7e5f8fc803c3c9b3224c833c7ca43278c8c3cbf4fe3f3fd7f9c1401cc6b16e55936658c62986555535654c529464d5334e52c4a92641f0bc37 0x97779fffe1378006f802a7d110c00312baaa9f5556495556088904be001be00aaaa9f55b049f666890920a2d00be880771332eceec14f804f8003afffffe11027f009f00075663ff7e68f57f777853c0dfe0ad00120b7f82bf80425ffe009f81bfc15a002416ff057f0084bffc013f037f82b400482dfe0afe01097ff8027e06ff054080185bc001dfe00e90264099 (by decide +kernel)
theorem h8_77 : Good 11 6 P 12 8 t8_77 := grow level9 b8_77

abbrev t8_78 : Nat := 0x1e000f000f008100e000e000e00070
abbrev c8_78 := certify 6 P 12 8 t8_78 hosts9
def b8_78 := c8_78 44 0xe1fc3f1fa7e5f8ff8fd3f2fe7f5fcfc80326cc89320cca43278c8c01401cc6b16e55936655554d595314a519354cd394b12a49907c2f0de198a631 0x43c00000009a8888755564dbb340aaa24be001be00abf842fbc909fc0037c0150fffffef202af000df0057e8888088694ffffff79012f8006f802a8bbbc73488a6d00bf0003fd58659a010abfbbbc29e06ff056800905bfc15fc0212f01000b7f82bf80425ffe009f81bfc15a002416ff057f0084bffc013f037f82a0400c2de000eff007708804bc001dfe00e8e264099 (by decide +kernel)
theorem h8_78 : Good 11 6 P 12 8 t8_78 := grow level9 b8_78

abbrev t8_79 : Nat := 0xc000c0003000300c000c000300030
abbrev c8_79 := certify 6 P 12 8 t8_79 hosts9
def b8_79 := c8_79 27 0x3f3cfc3c3c6400502d387d11485d347e112344d78d2f887872dc4512413cd1c77d2c7b 0x43ffbc1887ff7800410c598910fc0f5e85f3f0ef105211bbc178800d800021fffe12edbc10b44006c0001f0000420000fbbbf0944006c0001f0e9a30bc4006c00008ffff84a0c0042da2f002b1001bf77e128800d81064299 (by decide +kernel)
theorem h8_79 : Good 11 6 P 12 8 t8_79 := grow level9 b8_79

abbrev t8_80 : Nat := 0xd000c0003000300c000c0003000b0
abbrev c8_80 := certify 6 P 12 8 t8_80 hosts9
def b8_80 := c8_80 33 0x30f0ffc38ffc75ae0b401900140b4f211871d347e152344d78d2f89595694b71144904f0774c47b8c489d2f8b 0x5707b3131132cea259d5241d33bc62b04bd8873a64820f66244624d0c0bb1a3431001b0ef105211bbc17911904e8c8382d2af002b1001b00007c0001080003eeefc251001b00007e1f8105bc001d27f842b000023fffe12830010b690000ac00010dfff0940001f000042acbbd0c7fff84a90eca97 (by decide +kernel)
theorem h8_80 : Good 11 6 P 12 8 t8_80 := grow level9 b8_80

abbrev t8_81 : Nat := 0xf000c0003000300c000c000b000b0
abbrev c8_81 := certify 6 P 12 8 t8_81 hosts9
def b8_81 := c8_81 33 0x30fe3f4ff0c3f8ffc7f2fcf5af8b401900140b4f29c9461c74d1f8448d135e34bcb71144904f0774c4851ec89 0x5d18cceaae8abc00002d50c42fc873cb20f5bc62cc4d00000000f26f8521ce8b25f05e7f986f11136f8008800470c0bb1a3431001b0ef105211bbc17911904fc0d463fe1695780158800dbc00748801080003eeefc251001b0fde30bc00008ffff84a0c0042da40002b0000420000fcfff0960001080a64299 (by decide +kernel)
theorem h8_81 : Good 11 6 P 12 8 t8_81 := grow level9 b8_81

abbrev t8_82 : Nat := 0xe000d0003000300c000c000b00070
abbrev c8_82 := certify 6 P 12 8 t8_82 hosts9
def b8_82 := c8_82 36 0xc3f1fcbf4fe3f5fdbf9febc3ff0d3f8ffc7f2f3ff3dc702d00140b4d11485d3845e3884b7114491de312147b4c489 0x2efbfddddc055e001b98873a6883c000056be673c8998a7c0037bc40057c00364800000000166621dd9a20b6673c89dc9fc00003c77418673d1078000078efde73c89a09bb90eec4904624c488c49a181763468622220a4237782f000043fffc25dc0021680003fbffc2500007c3c88c2f000023fffe12ec0010b40001f0000433ffc250000420000f80a64299 (by decide +kernel)
theorem h8_82 : Good 11 6 P 12 8 t8_82 := grow level9 b8_82

abbrev t8_83 : Nat := 0xf000d0003000300c000c000b000f0
abbrev c8_83 := certify 6 P 12 8 t8_83 hosts9
def b8_83 := c8_83 35 0x30fc7f2fd3f8fd7f6fe7faf0ffc3f1e3f4ffcbcffcf71c0b400502d34452174e1178e212dc45124772147b4c489 0x2efddddbfde55e001bd4873aa483c000056be2b3c895ca7c0037bc40057c0036477ff88000964298675410f8080077892f9de226720f7ff88008134318674c10fde73c89a09a188776608617a312222278605d8d1a1888882908dde0bc00010ffff097700085a0000fefff0940001f0f2230bc00008ffff84bb00042d8000433ffc250000420000f80a64299 (by decide +kernel)
theorem h8_83 : Good 11 6 P 12 8 t8_83 := grow level9 b8_83

abbrev t8_84 : Nat := 0x1c000d0003008300c000c000300070
abbrev c8_84 := certify 6 P 12 8 t8_84 hosts9
def b8_84 := c8_84 32 0xc3fc3d3fc72d5125876f2d804690b40050118087d152362f494b1c74de32de311178f12413c1dc851ed31227cb 0x790fc2f07bbc6b4011097d4bfeb476c0bd0998911676580220ef7878800092fa27fdd8ec5dc4749829bef00251111052f88782d2c0002b0000420000fcfff09400010a2bc10b4b0000affff84a204461780003f000086d5784a550084180085b48000570000867ff84a0000840001f5ed5e0628f0ca97 (by decide +kernel)
theorem h8_84 : Good 11 6 P 12 8 t8_84 := grow level9 b8_84

abbrev t8_85 : Nat := 0x3c000d0083008300c000c000300070
abbrev c8_85 := certify 6 P 12 8 t8_85 hosts9
def b8_85 := c8_85 37 0x3c3f1fcbc3f4fe3fcf8748b54875ad80877943e8789fa24690b40050118087d158bd252c71d378cb7ac44512413c1de712147b4c489 0x43fbffc43c9aa0e43d9344d3f6faae0332a80000078013780000affffc3c4009aa4fc91188a1679043ffbb2485fbc005525f4087ff74490df96006c4be7bfffffc92183c4000497480000001246195b486e9bef00251111052f88782d2c0002b0000437ffc250000428af042d2c0002bfffe128811185e0000fc00021fffe12830010b690000ac0001f0000433ffc250000420000f80a64299 (by decide +kernel)
theorem h8_85 : Good 11 6 P 12 8 t8_85 := grow level9 b8_85

abbrev t8_86 : Nat := 0xf000f0003000300c000c000f000f0
abbrev c8_86 := certify 6 P 12 8 t8_86 hosts9
def b8_86 := c8_86 34 0xc3f1fcbf4fe3f5fdbf9febc3ff0d3f8ffc7f2f3ff3dc702d00140b4d11485d3845e3884b7114491dc851ec89 0x2efddddddde55e001b984b3a6883c000056be673c8998a7c0037bc40057c00364700000008967721dd8920f88cf228625f0000001dd0619cf441e0bf88cf226826ee43bb12414624c488c4a2181763468622220a4237782f000043fffc25dc0021680003fbffc2500007c3c88c2f000023fffe12ec0010b600010cfff0960001080a64299 (by decide +kernel)
theorem h8_86 : Good 11 6 P 12 8 t8_86 := grow level9 b8_86

abbrev t8_87 : Nat := 0x3c000f0083008300c000c000700070
abbrev c8_87 := certify 6 P 12 8 t8_87 hosts9
def b8_87 := c8_87 41 0x3c3c3fcbf1f8fd3fcfa0da1d2b00a97a877a1d62d6943eb51a1e2b619fa24690b40050118087e2f2c71d378f312deb11144904f0779c5352147b4e489 0xf1a7fe58f4382f03cd49bc17d0ffeb477c000057fe159e2884da38554bf6acb254e0032107daaa7fd592f7ff88acaab005520f059e80d3fe709faf00110763e10fff2c97bde00221068143ffbc24ebc00441dc1dd5b48369fef00251111052f88782d2c0002bfffe12a4bc10b4b0000affff84a244613ff0000b40001f800043fffc250600216d20001580003e0000f80003f3ffc250000420000f80a64299 (by decide +kernel)
theorem h8_87 : Good 11 6 P 12 8 t8_87 := grow level9 b8_87

abbrev t8_88 : Nat := 0x1c000600050083008000e000500030
abbrev c8_88 := certify 6 P 12 8 t8_88 hosts9
def b8_88 := c8_88 25 0x357b6d25888211a44603a3f0e1f4662f42485885371178f2ec491dd11244f33ad67 0x3c0003c674bf786786796425f9dc1cb08122e551a9f00000b7555e14ffff0955206c00010dfff0940001080003ff78082ddffe12800011b2a920b5955e0ac00008f5ff905a0000843ffc279ceec0bfff8085a1fe0017b0c6895 (by decide +kernel)
theorem h8_88 : Good 11 6 P 12 8 t8_88 := grow level9 b8_88

abbrev t8_89 : Nat := 0x1c000700050083008000e000500070
abbrev c8_89 := certify 6 P 12 8 t8_89 hosts9
def b8_89 := c8_89 30 0xd5ed20c832bccc8c2d10496220876f220c4691180e8fc387e2f21545e3e212ed191250995477454913cceb 0x1000f0000f268fffc4003fcae297e560e43aeb409549ab7266de6927a3216228065788fef6872efd6d829394625f9da1cc27f22e551a9f00000b7555e14ffff0955206ffff84b000084438042fd52212de5610b7bff827000042000084866085a28036d7708560000843ffc279ceec0bfff8085ad0a6897 (by decide +kernel)
theorem h8_89 : Good 11 6 P 12 8 t8_89 := grow level9 b8_89

abbrev t8_90 : Nat := 0xe00090005000300c000a000900070
abbrev c8_90 := certify 6 P 12 8 t8_90 hosts9
def b8_90 := c8_90 32 0xffc38ffc7194315c36a5a366595461c47e194ec91125852be2949521514c51de3178ee374f5372f8b 0x3999666490745df912c12c199666410dc40c9848deaa5a01e17ff054380427fe05c380427fe0a90ff30b4b0000ac0001f77fe8530000840001f4222216eb7c82900007c0001ffffe09d188885a1e0013e7f842900007cf6ed05bfffc25dfe0416ffff04f7ffcc2d7ffe85290cae97 (by decide +kernel)
theorem h8_90 : Good 11 6 P 12 8 t8_90 := grow level9 b8_90

abbrev t8_91 : Nat := 0xf00090005000300c000a0009000f0
abbrev c8_91 := certify 6 P 12 8 t8_91 hosts9
def b8_91 := c8_91 33 0x3ff0e3ff1c650c570da968d9965518711f4ee39244498c5852bd2548629516193147778ee374f5372f8b 0x8332ccc821f7bec2528258332ccc821c0810c00abd54b403c2ffe0a870084ffc0b870084ffc1521fe6169600015bfff42900007c0001080003e82b442d9001bd6f9052000087fff8274578216aa00d855004e300379fe10a4feed05bfffc25dfe0416ffff04f7ffcc2d7ffe85290cae97 (by decide +kernel)
theorem h8_91 : Good 11 6 P 12 8 t8_91 := grow level9 b8_91

abbrev t8_92 : Nat := 0xc000a0005000300c000a000500030
abbrev c8_92 := certify 6 P 12 8 t8_92 hosts9
def b8_92 := c8_92 22 0xffc346021f4244d8bc8584537116212ec491dd21245e374ecbe2f47 0xdc5323ac7f4060a40ca5552c0002b000042000085fff84b0000876f8105bdffc13800011ecef30b7bff827000023d7fe4168000210fff09c66ed85bffc042d0fef10bffff827dffe416b0ec895 (by decide +kernel)
theorem h8_92 : Good 11 6 P 12 8 t8_92 := grow level9 b8_92

abbrev t8_93 : Nat := 0xd000a0005000300c000a0005000b0
abbrev c8_93 := certify 6 P 12 8 t8_93 hosts9
def b8_93 := c8_93 33 0x3ff0e3ff1c64c0a1319c368518711f85495135378844509d18d2bd292ee31124774849178ee374f53b2f8b 0xea61d95241d33bc28904bd4c772a4836204300309550ef109c704002f0e05c3ffc2743e0416960001580003e0000840001fbffe09f56010aa00d91ef30b7c83827d6f90520000877ff82700007e00010ebff20b40001087ff84e3376c2dfffe12eff020b7fff827dfde616ffff04e90eac97 (by decide +kernel)
theorem h8_93 : Good 11 6 P 12 8 t8_93 := grow level9 b8_93

abbrev t8_94 : Nat := 0xf000a0005000300c000a000d000b0
abbrev c8_94 := certify 6 P 12 8 t8_94 hosts9
def b8_94 := c8_94 35 0x38ff0c3f8ffc7f2fcf1930284c670da968d18711f2544d4de291142748c58d2bcbb854491dd212461c078ee374f53 0x209878609679640f77e44cc4f000f00f0f26f8350ce8b25f00f0f19f0078f7109368c00d81152aa1de2138e08005e1c0b870084ffc0ba1f020b4b0000ae0001080003f7ffc13eac0215401b23de616f5e704f20037adf20a7fff827dd804228037affc82d0000421ffe13fbbb615f000097fff84bbfc082dfffe09cb0c8e98 (by decide +kernel)
theorem h8_94 : Good 11 6 P 12 8 t8_94 := grow level9 b8_94

abbrev t8_95 : Nat := 0x1c000a0005008300c000a000500030
abbrev c8_95 := certify 6 P 12 8 t8_95 hosts9
def b8_95 := c8_95 26 0xf0d258469118087fe34262ff4c858444d4dc457cf8f884bb126ebd5c7748491f2fc7 0x8e1b3b28e2859a06748cf3daaf00000b4b0000ae2b81fd481bbffe12a27c21d841bdbe0416c00021bffe09c00008d84e085bfa40fe958029effe09c00008c856085bfc41d695002b0000421ffe13af6b2c31fffe2168f0ca95 (by decide +kernel)
theorem h8_95 : Good 11 6 P 12 8 t8_95 := grow level9 b8_95

abbrev t8_96 : Nat := 0xe000b0005000300c000a000d00070
abbrev c8_96 := certify 6 P 12 8 t8_96 hosts9
def b8_96 := c8_96 43 0x38fc7f20c7393230e7e0b0c9e1e280ffc38ffc74ffcbf3f3f0a12d24c3521a968d99655c654509d18d2be292ef15124c51de312549178ee374f53 0x733966a6a47d04022243e535cc3ae6c83e673c4d9897fffc2fd023ff80700008e9f1060ff0278036cbc808ed3ff0fc0002bea61d95241d159e26b04b0a61d95043f3ddf913413c298ee5410fbc403bc449a2734d11c87650ad5dbdf55adca09c051102f0abf09e840cff02e1c0213ff056e7f985a300d0a48f7985be41c13eb7c82900007fbff827dd804228036c80442dcff08520000f800021fffe128cddb0b7fff84bbfc082dfffe09cb0c8e98 (by decide +kernel)
theorem h8_96 : Good 11 6 P 12 8 t8_96 := grow level9 b8_96

abbrev t8_97 : Nat := 0xf000b0005000300c000a000d000f0
abbrev c8_97 := certify 6 P 12 8 t8_97 hosts9
def b8_97 := c8_97 44 0xc7f8fc831ce4c8c39f82c327878a03ff0e3ff1d3ff2f3ff3c284b4930d486a5a3665956295142748c58d2bcbbc5449c64c51dc952461c078ee374f53 0x7530eca920c79be0247729cc61d93441f99cf136626ffff0bf408ffe01c00023e7c4183fc09e00db2f2023b4bfc3f0004ae14c3b2a087deb3c4d609614c3b2a087f7acf1358278530eca821f3ddf9134134298ee5410f0800e4451eab5b941380a2205e157e13d0819fe05c380427fe0affab00b55006c8f7985bd79c13c800deb7c829fffe09f760108a00db1bb10b46006f3fc214c00021fffe12fbbb615f000097fff84bbfc082dfffe09cb0c8e98 (by decide +kernel)
theorem h8_97 : Good 11 6 P 12 8 t8_97 := grow level9 b8_97

abbrev t8_98 : Nat := 0x1c000b0005008300c000a000500070
abbrev c8_98 := certify 6 P 12 8 t8_98 hosts9
def b8_98 := c8_98 37 0x357b593c3f1f20c882220cc8c2bf0b4d125876f11a446021ff8d0d8bfd3217abc67157ad45e3df3884bb4a449bae551dd25247cb 0x1ffc3fe2004b14762fdb892aec103de2225cad8e047142982ffcf7889340000000004f200c1fe043e064efdeb26b2cfcef11136633f62280657de1e1fe224bb18656e11baaf00000b4b0000ae2b81fd481bbffe12a27c21d841bdb16416c820df034535c14ca00de992095101785bc5320a7bff827000042000084856085b28036d7708560000843ffc275ed658628f0ac97 (by decide +kernel)
theorem h8_98 : Good 11 6 P 12 8 t8_98 := grow level9 b8_98

abbrev t8_99 : Nat := 0xe000e0005000300c000e000d00030
abbrev c8_99 := certify 6 P 12 8 t8_99 hosts9
def b8_99 := c8_99 47 0x31f7392848a632c1478a20b0f0c3f4fe3ff2fd3f6f3f0a12d24c802a5a3665955a5635655542742be294a4bbc4449354c51de314c7092461c078ee3c2f347c8787 0x361aba5dcf145a0000003f77c9d036326f00f00b7787f8807bc03c02d182389f4e515c7ccf68a9b94c0000000004fe0000003b73409756493f80780acf0000f01014d7eaaad5554aa8c8f9b5c54dadca09e3bc414e04630b7f8170e0109ff82bbbc082dfe05c380427fe0a91ef30b5a0000ac0001f00007f7ff827dd804228036c44442de000ee7f842900007c0001f0bbf09c4006fdddb0af80004bfffc25716f1862d0000a44c01fdd9e1290eca95 (by decide +kernel)
theorem h8_99 : Good 11 6 P 12 8 t8_99 := grow level9 b8_99

abbrev t8_100 : Nat := 0xf000e0005000300c000e000d000b0
abbrev c8_100 := certify 6 P 12 8 t8_100 hosts9
def b8_100 := c8_100 62 0xc7f8fd5dce4a12320cc383230c3b35fe7de2882c298cb053278c533c3f1c3f8fd3fcffcbf4fcff5fdb5cc98766bf9c42f7c284b49319a968d996558c5a5636295955509d0af4a4bbc5449314774c495c34918701e3b8f25 0x18ea6995964b681680bf803c0603e4f00707fff893ef8bbf147428f00f015ffff0ff1025f00f015fff00b4008ed01e017ff7caf8448fc03c057fe3c1fe3e4de01e016a7fc1c3fc09e57e980c40b0983b95457e020000004bc5e778511ca20001e01e04defff0ff1126800000000137e1887aee09bc03c056f7ff8f71094780b405a00000000794457f88900114c0000000004fc1fe3e3300000000013fffff800047680050806d53adca09c04cd82f0f0f09ff8170e0109ff82bbab002d1081bfe05c26c0271441bfe0a91ef30b5a0000ac00010efff04fbb00845006d900885b9fe10a40001080003feefc251001bf776c2be00012ffff09621e2618aec6895 (by decide +kernel)
theorem h8_100 : Good 11 6 P 12 8 t8_100 := grow level9 b8_100

abbrev t8_101 : Nat := 0xf000f0005000300c000e000d000f0
abbrev c8_101 := certify 6 P 12 8 t8_101 hosts9
def b8_101 := c8_101 62 0xe3f57c7e848739320cc383230c3b35fe7e98cb051e2882c3278c533c3f1c3f4fe3fcffcbf4fcff5fdb5cc9afe61d9c42f7c284b49131a968d4a665956316958d8a5655542742bcbbc5449c64c51dc95c34918701e3b8f25 0x5a05a02f4e6678c994a28000780781478000000ef80202103028f01e0158f77a7ef0134afe2018bff3fe20049e01e02bfffe1fe204be01e02bde1fe203be01e02b27c4183fc0a257f100c408ed83b9725700000000026e111da2a7051fffe1fe204be0000003bff100000026bddc87aee09fc03c056efff1ee2127f01680b70ffe10e1f28a8008048049effff0ff1027f00f015ffff87f88137ffff800047140f284036aad6e504e23e0617d0819fe05c2ac027a8833fc15dd580168840dff02e1360138a20dff0548f7985ad000057fffc13eec0211401b63762168c00de7f8429800043eefc251001bf776c2be00012ffff09621e2618aec6895 (by decide +kernel)
theorem h8_101 : Good 11 6 P 12 8 t8_101 := grow level9 b8_101

abbrev t8_102 : Nat := 0x1c000f0005008300c000e000500070
abbrev c8_102 := certify 6 P 12 8 t8_102 hosts9
def b8_102 := c8_102 42 0xd5ed56b5dbc3f1fd3f5f20c88232308832c022d6ad86b51925876f11a446021ff8d1d8bc85eaf19c55f37ad655578f884bb126eb4a6551dd35247cb 0xe08887080935fa00000047466e67735653c000000000a3ffc21de1ffe001ef1113556c70238a14dff9ef1120be801843bc9ebff1e020456cb2b066e13dff9de2220800000000135fa00000024c467ec4500cae01ffe21de4dd06748cf3daaf00000b4b0000ae2b81fd481bbffe12c00021db16416c820df03466f8270ff009d5106ff82ba64825bcac216f7ff04e00004642b042d0003228036d7708560000843ffc275ed658628f0ac97 (by decide +kernel)
theorem h8_102 : Good 11 6 P 12 8 t8_102 := grow level9 b8_102

abbrev t8_103 : Nat := 0x2a001c0085004300c0006000900030
abbrev c8_103 := certify 6 P 12 8 t8_103 hosts9
def b8_103 := c8_103 28 0xf0fe3f2fd3f1fe7f6d9f01901111363711461c47e094bc85bcf8f484bb125ebd5c7788491 0x3f048383c89641823be3ddc3fd301e90610770f7df11e80192dfa01e1e3f69744b3c6fcb3410a959e7b552cf010bc00010dfff04e000046444042d2c0002b00007f7ff84b0000858c6085bfc40f96aa015efff04e00004682b042dfc20e94aa01580003e3ffe1380a64299 (by decide +kernel)
theorem h8_103 : Good 11 6 P 12 8 t8_103 := grow level9 b8_103

abbrev t8_104 : Nat := 0x1c000700070083008000e000700070
abbrev c8_104 := certify 6 P 12 8 t8_104 hosts9
def b8_104 := c8_104 55 0x30e8c3b2d1cb4838fc82320caf32f98b4430dcc8b323049622085891dbc8832214c81a9e6c8aab2a87011a48551180e8fc387e2f4348dca725cc545526a9a96b1314c9625859a6651de71454951ed19264f3 0x1e0bdfffe233e0b55516f2ab4a29555686c6855e068a5f93a39e000001affe20000025f000000d74e6812a90f82dcdfdddddc057547f6ac72f9f57a06ea55e000001a8e7f71839e06fb0aae163629887f77839ff77808a64b10feef07387101a7afa7aa883fbaabc2d55107f555e14ffff0955206ffff84a0000840001ffbbe616f037ff084b01e087ff804b740082de06ffe109603c10fff0094866085a039a003fc0d67f842b00007c0001f00007e7ff84a0000840001f9ceec0bcd086a98 (by decide +kernel)
theorem h8_104 : Good 11 6 P 12 8 t8_104 := grow level9 b8_104

abbrev t8_105 : Nat := 0x1c000b0007008300c000a000700070
abbrev c8_105 := certify 6 P 12 8 t8_105 hosts9
def b8_105 := c8_105 72 0xb5a2d64c3b30e8e3fc3c82320cf1fcbc9d3278c8b3230afc2f98b4d30dcf3e20887921e887c220c8851258c81b272c8a962476f21d2877a1d6878b2968622a1cad811a4050118087fe34364d8bfd323719c5731515497cea9a96b1314c904f25995669994779c5252547b4a499 0x782f803bc46bc160178e096f14622299dcce14c45f0123b92f82f732fcc7a24f05cbe6819b413782f807788cf82ef1362ee9c28eff8800d7ff10078012f7fc4006a97085e001263bbdb03bc4fdfb5001af709ffe0893782f807788cf82cc3f15c048c5730222222405303c0000000a3c03c00667eff7000127807800cfa401e02002880f78f77893782ffffffff892d088888010cfeeeef0024950aaa875595400000003c9b87101d251a7c7788297c43c169600015c5703fa9036000085fff84a89f0876106f6f7985bc0dfee109e23a10fff009504e885bc5320a781bff842580f043ffc02505fe416e11009781bbc41de06b3fc21580003e0000f80003f3ffc250000420000f80a64299 (by decide +kernel)
theorem h8_105 : Good 11 6 P 12 8 t8_105 := grow level9 b8_105

abbrev t8_106 : Nat := 0xd000c0007000300c000e0003000b0
abbrev c8_106 := certify 6 P 12 8 t8_106 hosts9
def b8_106 := c8_106 48 0x5ae2f980ffc32fe3ff4fc7affd71900140b493204c47219a65918711f8544d4be25235956a5a5314d532413caa55955569594774c47b8c4998701e3b8f0c0d2f8b 0x108f59e4443383d91110995d352cacb20dcacbc364629c33cc7387eab15565106691769110c6e5d5239b14d554aaab20da08fb12385543bc4149dda0943bc414df5540b7f8004a1ffe0a7f82a044442d2c0002b00007e00010bfff0940001f00004307c082de778853c0d1fff09ff82bfbc42505fe416ede784ea0837c0dde20ef0349fe10ac00010dfff0940001f000043eeed857c00025fffe12f16f185ed0000a7fff84a90eca97 (by decide +kernel)
theorem h8_106 : Good 11 6 P 12 8 t8_106 := grow level9 b8_106

abbrev t8_107 : Nat := 0xf000c0007000300c000e000b000b0
abbrev c8_107 := certify 6 P 12 8 t8_107 hosts9
def b8_107 := c8_107 59 0x2f98c3b30e8e3f0dc5afb208c83322cc8c3274c9e3c30fe3ff1fcbf4cbfaffd7f6fcf1900140b49319c5729c96659566996461c47c4d4be31235a9694c532413caa6a5565555a5651dd312547b2661c078ee3 0xf46351abb929fff0078008ee0010f7f91440003be21e4f4600298011d2233c264c4f683fffffffe992da0ffffffffa64b683fddccbf29f0aa0f59e26cc4d00000000026d8352cabc25f05c102de21cf29e79de148625801e000000513dd90b31eca3c0d9fff00fd032a90081859829e1de20a4eed04a0266c17f037f7884bc0d1fff09ff82bfbc425fe0a811110b4b0000ac00008dfff84a9c00864006ff6f985bc0d1fff09fff804a0bfc82ddbcf09c075001be06ef107781a4ff08560000840001f9ffe12c00021f776c2be00012ffff096d0a8e98 (by decide +kernel)
theorem h8_107 : Good 11 6 P 12 8 t8_107 := grow level9 b8_107

abbrev t8_108 : Nat := 0xe000d0007000300c000e000b00070
abbrev c8_108 := certify 6 P 12 8 t8_108 hosts9
def b8_108 := c8_108 91 0x2f98c7f8f83530e8b0e30ecc82320c7392848c8b3230e7ec1482c3004c371c70a631e28c9e3274c399b22d7fafc549c66c5203ff0d3f8ffc7f2cbff4f3ff3ebff5fdb6ff2065ccb22a6bfb27261db296710bbff7c140b49191c564dc968d6a66595691c654dca58da9569564cdaa5a5314c904f2599a555594778c4951ed312661c078ee3 0x3504334c378a737688cd1ffce5ca41a936553ba9b20e6a3905948f298ee4d904f57be6cac4fc1fe05c3b1d03ae3083c00001e3df177e288e4be00003c3b00770bf4093df02be1123f0000078f7fc2201de24f98873a6883a6904c4c49608046789a947800003c7a3a075c610780000f0edeabbc9d589aaa0edd590754fca2aa475552aaac83d8b2b244627ffd00200117fffff800478ffffff1002acc61d934416cce789bb93f8000078ee830ec7a20f00000f1dbe79de146829ee63b9124175cceaab213e70b2f9a3fbeeaa91d50a2421ddbe10780000787bd5e99ac106d88f910ef94d460dabb20fc99f25632588c3b37841f395c2c6c4b5543aaac83eaabc555496aa8755590755562aaa475552aaac83107fed7cd6a6776825010040be820c83fc21bc02128ff03e156013d4419fe0adccc10b6640cc438219be41288342104d805220837fc158222216def904e01e0f8fff84fffc02505fe416e1100978003bc43c25e000e93fc21580003e0000867ff84a0000840001ff776c2be00012ffff096d0a8e98 (by decide +kernel)
theorem h8_108 : Good 11 6 P 12 8 t8_108 := grow level9 b8_108

abbrev t8_109 : Nat := 0xf000d0007000300c000e000b000f0
abbrev c8_109 := certify 6 P 12 8 t8_109 hosts9
def b8_109 := c8_109 91 0x2f98e3f1fc831ce4c8c39f82c20d4c3b2c38c3a3208a122c14c8b3004c371c7078a3278c399b22d7fafa633274c549c66c5203ff0fc78fd3ff2fcfcfcbff4ebff5dbff6f2065ccb22a6bfb27261db296710bbff7c140b49191c564dc968d6a665956699669153631636a55a559335a5c64c532413caa555594772547b4c4998701e3b8f29 0xe8c667557451c5dd9a9a91f0222222404f5903b26883ea6fc4d9896007617e8127fa057e20475f907098013f453bab920e2e39051c8fa18ee5c904f37de4c904ffbf7bb7fc92001fe01e04dcd07ab2483f8acf234727ea439d5241e8b41312226e8046989a937444aaba20b9beb284625c883b77441cdbf28a311e454aaba20e2eec55188fa2075dc90598b2f234728ffd00200117fffff800478efffff1012a8530eca821f00fffff125f39e26ce41f00000010268630ec9821eff10ef11135eeb4d5188a8000000000a618c3b26086f446f0a34147731dc8920f9eb34d19c9f0a65975045ea2b40d55ca31a8f4e5107cecf129392f251dad920fc65f0a9b936450ebb920f9baf144725e881d77241c5dd8a2391f444abb920920085af93554eed04a0200817d041907f8437804251fe07c2ac027a8833fc15fde212ff056666885b4400874df84b2003609b00a44106ff82b044442dce0109c6e7c271801bffe01282ff20b76f3c275401be000e93fc215c000219ffe1280002100007fdddb0af80004bfffc2508789862aec6897 (by decide +kernel)
theorem h8_109 : Good 11 6 P 12 8 t8_109 := grow level9 b8_109

abbrev t8_110 : Nat := 0x1c000d0007008300c000e000300070
abbrev c8_110 := certify 6 P 12 8 t8_110 hosts9
def b8_110 := c8_110 71 0x2d4cc3a2d70c3b3c3c832208f4fc7c8221e4c8b21e8f5e1f0c9d220cc8c0b54be62d80c372214c9e12585891dbcc81a1d2c8aa1d6c9ca1de878b29686211a4050118087fe34564d8bd2523711537217cd69566a9a96b13178f32413c6a65995669994779c4951ed31267cb 0x23e3823be45dde3ee302290f617e8115189abc4ed94c9eca05713289c35bc4441203a06ed493df09f69110ce6d62b9312de19e21e3ffa1e61de24b78678878fd0446a8bc24afbb9574425c002ff0121c5f77bb8389e83d4bf40873e07ddedd27cd13bc6241d50ee439e4b9de73cc4827483a8f6e945f09ef11208caa28c5094af74003c0444a659e639c3d6c00500000a3e37be443dfc1c841bc4b70e67190ffe0f910ef92de19de223f00000000026c003000021bfff400008f690a919e37558ef1052f88782d2c0002b8ae07f5206c00010bfff0940001080003fb7bcc2d88704337c825acd07c2a6214ff056e78185bc0dffc212c07821b52212957c2105fe416dccf0944106f81bbc41de06b3fc21580003e0000867ff84a0000840001f5ed5e0628f0ca97 (by decide +kernel)
theorem h8_110 : Good 11 6 P 12 8 t8_110 := grow level9 b8_110

abbrev t8_111 : Nat := 0xf000f0007000300c000e000f000f0
abbrev c8_111 := certify 6 P 12 8 t8_111 hosts9
def b8_111 := c8_111 91 0x2f98c7f8f83530e8b0e30ecc82320ca121ce4e7ec1482c3230c8b3004c371c70c399b22d7fafa631e28c9e3274c549c66c5203ff0d3f8ffc7f2f3ff3f2065ccb22a6bfb27261d8bff4dbfaffd7f6f296710bbff7c140b4919193531a35a999655696699669153631636a959555a9569564cdc64c5c54c904f0772547b2661c078ee3ca725 0xefddbfddde5198c3b26883735ba4ccc4d954eea6c839a8e416523ca63b93641eabbc95d893c17f77777701278000000eff880000012c0000000009bc00000076b98764d10782d7ccef112b94e612ce9a20ba6904c4c49e442f410d496aa0edd590754fca2aa475552aaac8399cb155523f0000001dae61d73641e06d3345e468e51ffa0040022ffffff0008f1bffffe22255dcc3b22483e233c4e1897c00000077418763d10782fe233c4da09bb987644906999e0258528aaa1d73641f555e26ae4b98c3b26883f339e26cc4d5543b26882499ad036627ee63b912417e23388e18a3c00000077418ee3d10782f911a246d04fdcbc32248288cdf37723ee63b91241f30f1c3f46aa9dda094040102f220043aafc255001b0ab009ea20cff057dd804b41067f82b333442da20043a6fc259001b09b009c5106ff82beac0251041bfe0ac11110b5d340148c00dfba00945006c17f905b48000570000867ff84b000087dddb0af80004bfffc25087898620000017aec6895 (by decide +kernel)
theorem h8_111 : Good 11 6 P 12 8 t8_111 := grow level9 b8_111

abbrev t8_112 : Nat := 0x1c000f0007008300c000e000700070
abbrev c8_112 := certify 6 P 12 8 t8_112 hosts9
def b8_112 := c8_112 86 0xc3b30e8b54ad56b5ead76be638fc373c3c82320cf1fcb8792208f4f230c8b21f087a3278c9d3d7f6e2148832c02f3cb5ab51ad86c819258c8a9dbcc9c9624874a1de875a1e2ca5a188a872b60469014046021ff8d1d9362f4b48dc671553729c95f3cc56555569566a9a96b1314c904f1a96965995669994779c5352547b4e499 0x5ffa03c004782221c1e44be0b7e7ffff891f82dc20a81d5a4f1054099891d0fbc6f0009a783a0fece144c57012b392f81a9a99dc4e92782d7d64a41a92e27be3da004f28398764d13dd462222212f7ffff8f90faffd6f8192f82d002816810f81a674bcb9d23f05f7e2b88d1c9fc0de4b3a86d713d30e0bc0024dd0f22001148a80800012dfa0000002496806b4114caffef776789240108898012ffdeeed0024e3c8444c3c9e9037f7b844a76820000004dfffffffe24be0b00000000026d8018000115fffa000047cb15460d9c2a8000000079370e203a4a34f8ef1052f88782d2c0002b8ae07f5206c00010bfff0940001080003fb7bcc2de06c3fc219be412f036af81fca4612c07821fe0afef1097f82b73c0c2de06ffe109603c10fff009417f905b733c2501c4006f81bbc41de06b3fc21580003e0000f80003f3ffc250000420000f80a64299 (by decide +kernel)
theorem h8_112 : Good 11 6 P 12 8 t8_112 := grow level9 b8_112

abbrev t8_113 : Nat := 0xf000f000c000300e000e000d000d0
abbrev c8_113 := certify 6 P 12 8 t8_113 hosts9
def b8_113 := c8_113 89 0x2c02a6ea09e795ad56b5ea1f2885a21287bad76b54b8fdced46878a222b61b208c833114c4e3278c9d3230c8b3144c4f3120c463c30fd3f8ff3ff1fcbf4fe3f5fdbf9febf3ff309d0140a6695aa6a5996559a659665956a5a5595555a55909409fcc61d4744d2be2d4b413cca725364d5c67153a4e51df0d8d5352c47b8e539 0x1e21de16ef0ef110f7887785bd11c4e276ca7c001ddffc4003be000eeffff88008fc001d67ff1000ff8003a5f980f079145a43bc2f808686f1893f8000000ef800000004768000000ff9dde662624b41fbc38856d000f8f77a70ef13782f7886f82cacf1318f05ef10df058a3b60d6569558c476ba9114ffffff88012f8000000eff880000012faee2733bc4fe0be21cf16f000da77ff8e80915781bbc41de06d7fffff07915790ef0ad40f190382a88ef104e1822017f037f7884bc0d0fff09ff82bfbc425fe0acf0030b781bfbc425e0687ff84ffc15fde212ff054088885a5800056b001d5001b00007c00010bfff0940001f00007d26f185adbbf0a4075401be06aa0074071401be06e7f84299a00ecc01900007c0001f9ffe1280003e0000f80c64299 (by decide +kernel)
theorem h8_113 : Good 11 6 P 12 8 t8_113 := grow level9 b8_113

abbrev t8_114 : Nat := 0xe000d000d000300e000e000900070
abbrev c8_114 := certify 6 P 12 8 t8_114 hosts9
def b8_114 := c8_114 85 0x3118c4f2d4cb5c2fe0c012c14b0e20d482c314cb603116c4ead4ab5b9b226bf9eee7b2b122c51ad56b5ead7cb563148c49200e80c9c4271983ff0e3ff1cbf4ffd3f8ebfcffd7f9dbffcc140c81315a564dc96a56859199655c654dca56956699336a93a4d904f2599a555594d539477616311ee8d4c70d2c619072f8b 0x1e000eefe20019f00077317a2aaa47e000eeff1000d78003bdff8f82001478003b2a9ce55107800000cebb8ce357528b4003ecfd3001bb4003e8b94f5d9078003acfe2001bf00077ccf68b1b12da001fdfd3001ab4003ffbffd30023b4003fbfa6003568007ffc3f800047e001bdff1001af000da7f78ff880157332ccc920eeeef191549e6658a9e1fc15772ea4a51e000003306a5599043e001b1e9abc46462af000000d44749aac20f000777e6ab0d958aa110eeee0874010b3f37a7a733029c28a61680003e1fe0fde010940001f0cae09c07a8033fc15b9fe616c438219be4128bff829fe0acd0030b621c10cdf20945ffc14ff054177985b844025e000ef10f0978003bc40025e000ee7f84299a00ecc019dffe12de803e18036f001d1001b3ee66863c000257ffe85290cae97 (by decide +kernel)
theorem h8_114 : Good 11 6 P 12 8 t8_114 := grow level9 b8_114

abbrev t8_115 : Nat := 0xf000d000d000300e000e0009000f0
abbrev c8_115 := certify 6 P 12 8 t8_115 hosts9
def b8_115 := c8_115 85 0x2b9a827afe0c012c14b0e2d70b53313cc4620d482c314cb603116c4ead4ab5b9b226bf9eee7b2b122c51ad56b5ead7cb563148c49200e80c9c4271983ff0e3ff1cbf4ffd3f8fd7f9ebfcfdbffcc140c81315a564dc96a568591996559a65953569564cd3a4d904f2a9556995972935719394771ee8d4c70d2c619072f8b 0x2221e565906bd4d6019b14f8003bbfc40035e000ee2a55d9241e000eeff1000d78003bdc5f61b9b9478003ba29ce5c9078000006a5ccef1aab945a001fdfd3001ab4003f0b14f651078003acfe2001bf00077e67b458d89ad000fefe9800d5a001ffdffe98011da001fdfd3001ab4003ffe1fc00023f000deff8800d78006d7bbc800004aa108af72087def74cce0960ccb33208635f76d5460a7c00000660d4aef2087c00367800070791478003a2eecd91887c0000066aeef110f102b8443acb8218802167e6f514e660538514c2d00007c3fc1fbc021280003e195c1380f50067f82bfbc425fe0ad01110b5fbe014ff056808885afdf00a7f82a0bbcc2ddbcf09d5006d5803a28037ae80255801b5400e8c00de7f8429fffe12de803e18036f001d1001b3ee66863c000257ffe85290cae97 (by decide +kernel)
theorem h8_115 : Good 11 6 P 12 8 t8_115 := grow level9 b8_115

abbrev t8_116 : Nat := 0xf000e000d000300e000e000d000b0
abbrev c8_116 := certify 6 P 12 8 t8_116 hosts9
def b8_116 := c8_116 123 0x209eae83208c833274c8b3278c8c38f83520b0bf83004b052c38c46313cb552d7887ba212885a1f26c89afe7bb9ecae7fafa94aa2ec532d84888a1e2c45b13ab53ad72c48b146b54ad76b5f2d58c523124803a0327109c6687b221088621f4adcab96f0c3f8ffc7f2cbf4ffd3f8ebfcffcf6ffd7f9fdbfaf206c9cb22aca5bbf64f19186a01a5cf7feffcc140c669593729a96659566996595535a5aa69959555664cd6a725c54e936413c56569354e51de35a35311ee39c34b1 0x7f09710e792c7ff78f78114f800168cfff87ffe992f8006f7f8968cf8006d18cce2ab49be3325dccc97c0037fe01be0223f000df779070d78003b1cdcaba3497c001ddfe21e1af000740383f87889bc001ddffff10011f8003a83010031027f000deff8878d78006ffa057c0447e001bc110d23ef26f000d8fc03f7fbc9fc0001e3500e0ffff126f000000008f7cbce357527b4003fbfa5e23568007fff0fe98792da001fdfd2f11ab4003ffbffd30023b4003fbfa61e3568007ffc3f7fe247e001bdff10f1af000dc18080200135a001fdfffe98011da001fffffe00011f8006dfc1a8674594f07caf227528fff100ef125e42295ece1378000b46af79dc552827f000168d418361bb7c28f000dba66f4d55c9ed0002d1bd0635599ad29f7cca773325c20d4e6a749fc001ddfc43c33e000ebb8acf563629ffffff10025f000d80077f887937fff800004731cd52eeb4a3c0037fffffe2004de001bffffe00011da001fc0000007bca32008598235442c4402f00f07c3fc1fbbe41280783e1ffe13ff057f7884bfc159e0241687f83fb804250bae09c071401bfe0addff30b421c10ddf2094375a1480e28037fc1505de616f08804fc001de21e12f000773fc21480003ef401d0c01bbffe1280003f7800f8800d80a64299 (by decide +kernel)
theorem h8_116 : Good 11 6 P 12 8 t8_116 := grow level9 b8_116

abbrev t8_117 : Nat := 0xf000f000d000300e000e000d000f0
abbrev c8_117 := certify 6 P 12 8 t8_117 hosts9
def b8_117 := c8_117 127 0x2c02827aba080f320ce3e0d482c2c14b0e3118c4f3208c9e32306c89afee7fafc8b3274bf83004b55ad7a87ca216884a1eeb5dad52a8baa527b29eeec532d86888a1e2b51b116c4eb146c489c66710b124c522d50b5d21ec884221887d2d7cb562b72ae5a00e80cbc3f1c3f4fe3ff2f3f2ffd3f8fcf6febff5fe7c81b272c8ab296effdbfad93c6461a806973dffbff3050295936a56a599996559a6596554d696a9a6565555695673133725c54e936413cca4d5c64e51de354d47b8e539c34b1 0x1e0000001eff10f096f13780000007b4361588dc27800000000137cd6cb39292f8003bffe1bf1023f000dc6571be9b25f00075d5579b2b12cbbbcfbbbc9bc0037599733b6897c0037ffd2bf1023f00077fff7e3fe47e001bf99cf243726f1ef015e3b9957649378003bbff880077c001ddffff10011f8003acffe2001ff00075f199a2a6e4fe000eeffe2001df000778aea57d544f010e0000f26f0000001df000000008ed0000001f9e7778d55c9ed000f8f79fe0001378006ffe8010008ad000ffffff00008fc003604c00100096d000fb3ff4c007ed000feffff4c008ed000feffd3001db4003ff0ffc00023f000defff1001df000dde6830cea929f000ffff125c3117e44ce5100000000026f0000001deb4196664134666b4cd209bbde5e61c04d05dcc6b2e0a3c0037dffe39e444df13b6ea4c4be0000001e80b067395451e000edcce7a3aa137fffff78112f8006c0000000009bfffc0000239066349cc829f0007660000018094f8006dfffffe2004fe001bffffe00011da001f7fffffe5de53d03c6cfcdea21823e1787f83fb804250cae09c07a8033fc15fde212ff056780905a1fe0fee010942eb82701c5006ff82bfbc425fe0accbd10b6a8010be67c2901c5006ff82a0bbcc2d6ddf852b0036a801d1801bcff08520000f80003f7ffc2500007c0001f7800e8800d80a64299 (by decide +kernel)
theorem h8_117 : Good 11 6 P 12 8 t8_117 := grow level9 b8_117

abbrev t8_118 : Nat := 0xf000f000f000300e000e000f000f0
abbrev c8_118 := certify 6 P 12 8 t8_118 hosts9
def b8_118 := c8_118 133 0x2fceb00a09eae8203c71c38fc82320cc9e3274c8c322ce7fafbf83004b052c3882c20d4c47b142b54ad7687ba212885a1f2b5ead56c51b122a8baa527b29eee6bf9b22c54ad86888a1e2b51b112c473140b542d7487b221088621f4b5f2d58c523124adcab96803a0327109c66f0fc7f2fcfc81b272c8a83f2fd3f8fdbfaff3fca5bbff4fe3f5fdbf9feb64f19186a01a5cf7feffcc1406c64d6a59999655695959a659ac54daa69959555a96955a559cc4cdca719394d5c97153a4d904f077e36354d4b51ee394e4b9 0xf000000d5a0000003f7e90f90ef13f80000007ad000001ba1132c466935ddde2aaa92f82cbbbcfff009ad07ed30db41e7ffd6ff99278006ffffff88012f8006f7f8800cf8006f7ffc4007bc003788ee37d364de000eefe20019f000777ff88007bc001ddffff10011f8003bbffc4003de000eb3f88006fc001df33bc28ca4be001bdffe2003be001bdff1001af000dcc5581ce9a29f0000019f0000000f78000000047e0000001eb4000006f7aafe356627b4003fbfa6003568007d9ffa6003f68007f7fffa6004768007f7fe9800eda001fdfd3001ab4003fef1fc00023f000defff1001df000deff8800d78006f6aac0674d14c0000000009bc17e0001bc264d7555eccc44bfffffdde64be001b2f777778793ffffff87892f800000cf80000007afe110000f27f0000001df000000d73bc8c3bc49afffcf10023fd998376249fc003778000708094781bbc41de06b000000c049fc0036ffffff0f127f000dfffff00008ed000f8c0000007bcae107fecc11aa615bbc17910021faaf09c07a8033fc15f7601280f40067f82b333442da20043f35e1380e28037fc15f5601280e20037fc15997a216d50021f99f09c071801bfe0afaa0094071401bfe0a82ef30b690000ae6803b300640001f00007e7ff84a0000f80003e0000f80a64299 (by decide +kernel)
theorem h8_118 : Good 11 6 P 12 8 t8_118 := grow level9 b8_118

abbrev t8_119 : Nat := 0x1c000f000f008300e000e000700070
abbrev c8_119 := certify 6 P 12 8 t8_119 hosts9
def b8_119 := c8_119 103 0x3122c51ad56b5ead76b54b142c479f3e3efceb008f262d6b152b61b112b51bc3c83320888221e4f1fcbf4fe3f5fdbf9febc9e3274885220cc8c322c87c21e8f3ff3c81a1d2c9cb22a877a1d6496162476f3296878a188a870974ad82ba0469014046021f4749d9362f4b4adc671553729c9731595555a559a6695336a9a96b1394d53a4d904f1a9696599559965669994779c5352d47b4e4b9 0xf000777f88006bc001d7e7ff10011f8003bbf880067c001d77f88707913fff843da3fbbeafd99e4ba40000072cb4ef111069000001cff96ff10f25d200000397e440000093c0000067b8aeb997c4d674d0331113f82cffade1320f000db1992b2f08fc17ffc21cf1ff000dfe001e79113782f7886f82cce9a0571328f059ff5bc2641e0b400a5fa043e06bff3dde641e0691c6659cae29fff087787fb55564c8a6557fe5f198ffe801996692f8006dff97c483fe0b3e777985f13ffffff88012f800000ccff8b000012d3fe800008a580000001268fcccbd9bc57bfe33cc483e401cc378977fc6f1110700211e85f4f8ef1052f88782d2c0002b0000420000f80003efffc250000420000fedef30b781b0ff0866f904bc0dffc212c07821fe0afef1097f82b3400c2de06c3fc219be412f037ff084b01e087f82bfbc425fe0a82ef30b6e6784a038800df035d803a03d0019e06b3fc21580003e0000f80003f3ffc250000420000f80a64299 (by decide +kernel)
theorem h8_119 : Good 11 6 P 12 8 t8_119 := grow level9 b8_119

abbrev t8_120 : Nat := 0xe000d000b000700e000d000b00070
abbrev c8_120 := certify 6 P 12 8 t8_120 hosts9
def b8_120 := c8_120 171 0x3070b2c2b90854203071c0b603cb10705b01e4c82c25f09cd29b0b052ec0bf83130b532d70c883100c8b3230c4d2d8087c2214888321ac3ead3ac3fb22ac4bb21eb52ad6e877a1ea883989a6bf94da5879eca76a897a2af8e8aa8ba90e953b286c47ad46ca2b122ca5b152b55ad7a878a1ee884a22488621f4b633158ca72d7cb563154ca63124ca330b2b36ab72c2daceaae9a176803a18280f9c427199fbdbf9fbdc3ff0c7f2fd3f8ffc7f2fd3f8cff5fdbfcfe7faffcff9fd7fafdbfcf0f8c862d3887619185fe14382363284c472d448771a5c6f11f9cac11ffbff7fefff7fbfdffefffc568dc964da9655cc71963729535a9566a969699656b1355b136659554cd9a5659c4e55c4e9 0x1e001e01ab4b4005f78b887877c1e002d6800f00de9e6886f0994f800780cf878005b7c7847c77c003c035696800bf78788787bc3c005783c7c067c3c002dc1e3e033e1e002b2bacc570ff078f80cf87800ae80f0178ef87800af43cb806b83ffc7c77c3c002d6801680de8877978ef87800af8007806a5c5e729a41477c4005b83bc8067480043877a241a035687800bef177978eddbe3e037e3c002ba03a0243bef11d01af1e00159ab46e60f796800af068900cc0747bfc7b48474067be2002d9e5bc443b1d1ef01af000780d6f908868ef7c4005bbff88067e2b3d0c9c97b880057bffe2035a223e1c3bdc4002bd120d01ab43c005f47448067c5a002dcf1d1111ef001e019f16800b77de3a24047e003c033e2d0016df1d1111df000780d5a3c002fbc5c61c3be2d0016d1d21019b478005fa223a035de2002bef096ef891f7ff100cf7c4005b7c8443477c001e03568f000bef16f890ef7c4005b48474066d1e0017e869080d796800adf000f98112ff8007f8ec0387bfc7b40780bc7667a221bbc455110eeef082aeeef15554a7c3c0057c003c03568000168fcccb333c3fe00001e3be001e01ab4b4005eff333c4ccc55ef10e01af0f0015ff000ff0f68877978ef87800accad153c3f0e1ef01afd1e2ff1de2e1d1f1dd1e2f019ff0ff00d5ee6bb11558abf487bfc761fbc05e3ddffffa63b222eddd0fd9e2002fdffa6033dffffe21efaaaf555125ef1000b59ffe2037a21dde63ba2275dc8ff788005acfff101beffffd31dde734cd908eeef110d1ff000f019f0f000b4e8d171c3fa3ffc5e3bfc1e3fe3bffe1ffe3b3deef11120a25219f9b836a61fe0fee010943fc10ee010943fc1f45dc616e84402908704377c825906843dbe21387f83e47c0c2d000f09d61e21480783fddc213c47421bdc4128438212200616800784e01fe13af7c82900f07f7f084a01e0877f084a01e0f80a62499 (by decide +kernel)
theorem h8_120 : Good 11 6 P 12 8 t8_120 := grow level9 b8_120

abbrev t8_121 : Nat := 0xf000d000b000700e000d000b000f0
abbrev c8_121 := certify 6 P 12 8 t8_121 hosts9
def b8_121 := c8_121 171 0x3070b2c2b90854203071c3220c40322cc4c2d4cb5c2ec0bf8273497c2c14a6c321ec3fb22ac4bad4ab5b989a6bf94da5879eca76ab28ac48b296c54ad56b5ead7cb563154ca63124ca32176803a18280f9c4271996c082c1e4cc8c3134b601c76810a18687ca216888b0b6b3aaba6884a1ee878b21ac3ead3abdf6fe7e54ea43aa2e87821ec8841a906f51fa0889221887d329cc562d8cc2cacdaadcad46c47b2868772b0488a03ff0fc78fc7f2fd3ff2fd3f8e7faff3ff3fd7f9cff6fd7ff6febfcf218c3e2d3864617f850e3284c472d446971bc47e72ffeff7ff7feffde1da67b9fffefffc568dc964da9655cc6a996671636b1535a9565a59a595ca4d56c4d9554cda6565c64e55c4e9 0xf001e019f07080b407787c8749bc1e002d6800f00de4415588cd28f07800b68f9700cda5a002fd0e2f01af1e0015e22f88d948fbc4005784438067c1e002dc1c22033e3c002bc0789809813f78800af088e80cf878005b83484067cb400568a2cf651078f000af4384406ad0f0017d210e019ef8800b7d4df98b312f78800af088e80cf878005b83484067cb40057fbf0d30023f2d0015e868900d5a1e002fa441a033de20016ff40bb0408fbc40057a221c035687800be8f0880cf878005afb84804c097fc7f8067838bc06792acced10474b7c06bc003c035f117c48ee4be001e033e1e001683359cc821f0f0015f000f00d6f39a66c847e001e033e1e0016866b399841e1e002be001e01adf2b7949609fb880057bffe2035fe00000791f8007806a3a5be035f708ef7811f077900cf7c4005a0fbc8448097de23a035e3c002b92345ee8fc747bc06bc001e035c45f123991fbc47406bc78005799b4664905a3c002fd0f1f01ae237108dc8fbffe2035dc4002bc4d372e483de1c2035dc4002b7ccbe54382686c5939841be4e9b1a11c8bf8437840aa0ccb33208740443bbcc967bbc4445239d0000111029f0f0015f000f00d412a556c10f800780cf878005a7e66789560a7c1e002d6800f00de26599da20f001e019f16800b6fbd5e9ab314ff87f80cf078f80cc12a556c10c387bc06bc003c06637159ea6ae55da6002bdffe201ac289d75441de20016b7c38406fe673d0c9c961be3e035dffc4033c4d372e483b880057bffe2035c46e211b91ff83fc06b47c7c0679324d6c90438b7c06bc0078066dddd69aab944362c9cc20df274d8d08e110eeee0867bdde222414524247ae96d4c3fc1fdc021287f821dc021287f83f7b882500f07c3fc1f9d5a216c800d84d784f28037dbe21387f83e87c482d5de0052a00361a9e0a56006ef7104a10e085080905a01fe13b26c4291401b0b9f09c6006f7f084a01e0f80a62499 (by decide +kernel)
theorem h8_121 : Good 11 6 P 12 8 t8_121 := grow level9 b8_121

abbrev t8_122 : Nat := 0xf000f000b000700e000d000f000f0
abbrev c8_122 := certify 6 P 12 8 t8_122 hosts9
def b8_122 := c8_122 171 0x3070b2c2cb4ae42b94853215080b203071c189a6bfb22ac4b9e4c82c29b0b05322cc8c3130c4d2ec0bf83100c88204280fa186860ad52b5da1ee884ace6b3aaba2ae9a21687cad7ab55b21ac87b0fac3fb6fe7e90ea8b9daa7b2b296c549c66710b28cc492d50b5d21ec8841a906a31bd46f4221887d2d7cb563298ca73154c562cdaadca176803b122c47b28aca19c7671cad86888b0b2c2da1e2b51ad40b5121dc87822288892d8cb622b00ac11f9c7e803ff0fc7f2d3f8ff3ff3c7f2ffd3f8d7f6fe7faffd7f6fe7faf218c3e19185fe3284c471a5c6f137feffdffbcfffced3e87699ee67a9ffbfff7fefff5c68d6c64da9655aa6599c58dac54d695556a559ca4d5c94d9cc4cdc64e5c54e9 0x2001c221c04d683f8378c5bc0dde1f1d21eb41fc1bc62de0680168016f9343cd10e00228f2d0015cc4afb5641696800bfcd47142a92f8b4005bbc3a6003de2d00168e4cfb5641e0b696788bf82f333c488c47de2002b984bb26883bc40056e6afccddc97c17c1de22de0bd892b5ec83c780057bc3880077c7800577aae254523b41fc1da62d683c524ad8e20f1e0015b3c388007fc780056f3b9e68ec4de0bde1e22be0bffe000f011da5a002ff779678011f78800af7887800ef78800ad787b078012d9f10018ffa1130021f2d0015fffc33c008fbc4005604bc44c0097cb40056cf0d3001ff2d0015989676b47ed07b43b4c5ed07e667898988fcb40057bc34c0077cb40056b92cecd10782da1de22fe0bcccf112b91f78800af7887800ef78800ad712ec9a20f05ef0f115f05dccef213413782f732cc7a20f0000001dde734cd188ed078c65991a4168000000fc79fbe247728f05b3ffffc47fc17bffffff123f05efffff11df05fc43c3b008ed07effffd31db41e7be1e1c00855dc8776248380043bc0896d07c46699ab9178000000efc25bc21e24f5552aaac82fc466aaaa94787800af723bd8920f0f00159f89ae248629f07800b7787c4007bc1e002d6092b5ec83c0de3bc42be068b99cf446629ee20015aa29d73641678800bfd55798ab92f78800ae612ec9a20ef10015e667889988ed0f0017cc4b3b3441e5a002bfc45f133313f732cc892095cde699c3155a0000003fba0edc68fda0fc45f122311f8000000ee832cc7a20f05bf119a66d05104867e858baaa800d855784ea8037b804250ff07f77884a1fe0fcead10b64006c26bc279401bdc021287f83fbbc4250ff07f7d5805ab0037ea80255401b6156216cc00df6680291801bf740128a00d80a62499 (by decide +kernel)
theorem h8_122 : Good 11 6 P 12 8 t8_122 := grow level9 b8_122

abbrev t8_123 : Nat := 0xf000f000f000700e000f000f000f0
abbrev c8_123 := certify 6 P 12 8 t8_123 hosts9
def b8_123 := c8_123 177 0x3070c1f3080b292cb0b2d21408532150ae42b94ae8202c80c203c7181c6471c3220c8b2fe0b0520b0c8c321ac87b22ae7ea2e7b29afeca5b28aca1ab728039c426a41a8c6a03140b5d2210ca33298ca721f4b56312471d9c72719a04280fa032ae9aba2ae5b142c51b152b5dad7ab61a212885a222c29b0b2c2dacdab39acea85da182861a1f287ba1e2b55ad52b51b122c47b112c433110c472d40b512d5087721e087b22288892218b632d88b5f3158c553148abd2b00ac11f907e71fa06f11bd06f503ff0fc7f2fd32fd3f8fdbfaff3ff3fd7f6f21864632846973bff7c7ff8cff5fe7ff9febfcf10ab4fa1da67b99ea6779ffbff7ffbff7fefffc769d6c64d6a65569659676b1536a9556a556731337293572536799e578d 0x7804f81bbffde435e013e06b3fffbc87fc027c0dfa43e3bc44be06b7c2fbfffa063de06b7c2ecffd031bf035be17a1132c45f13f804f555686a847e0000033e0000001ed9836ab07fdde01b3292782f802bfffc2d0023fbbcb00008fc00000077c00000355de4a1e004be00ab41e2a694cf10780000007ad000001b99ddd66621f05f0056661d7ab20f0000019f0000000f6f55c48aa47e00ab41e2a8eccf10780000007ad000001bb99de266625f05f00577ff088cf82f802bbfffc223de0be00a8ee3af5641e0be00aeffe1119f05f00577fff8447bc17c015bd57113311f802ad07effdf319f0055a0fdfffdf31ef0055a0f330eccf0ff82f802bbfffc223de0be00ab3ff8446fc17c0153d57f123b93f82f802bbffc2235e0be00ab3fff8447fc17c015dfffff0891f82f802bbfff84477c17c015dffe111af05f0057de3ff80047e00ab41fbfff7cc77c015683f7ff7cc6bc015683ef3bc7fc010ab33074cd1078000780092f81ad00b999e256621f0000019f0000000f7dc43c1e3e4fe0000001eb4000006e241dc56107442ad07aeaabd55549e221ed56107ddde0a2392d550eaab20eaaac55548eaaa5555907e667955549b330eccd104fcccf142a94f800000cf80000007a3b8ebd590782f802a6eaaf89614a7c000003568000000fccc3b51c3f683f802b999e236523f0000001df000000d5581d89b20e109f037f333c4ab04f52433f3805d5c0001f0aaf09d5006fd5804a28037eec0251001b9e2221684d784f28037e6c0255401bf56012a800ddfab00b66006fcd004ab0037ea80255401bb97841680e00001382eca099 (by decide +kernel)
theorem h8_123 : Good 11 6 P 12 8 t8_123 := grow level9 b8_123

abbrev t8_124 : Nat := 0xf000f000f000f00f000f000f000f0
abbrev c8_124 := certify 6 P 12 8 t8_124 hosts9
def b8_124 := c8_124 219 0x3070c1f3080c2830a4c2c2b60adb2b70ae42b94ae82ca4b2c2cb4b352cd8b391ffc802200c80b203080f1c3070f1c407181c6471c2140853215085c21748601c7671c9c66710a04280fa032803aba6ae8ab96adcb256c98b286c44b11ec50ad46b54ad76878a1ee884b082c29b0b2c2dacb6b36ace6b3aa15285da182861a222885a1f2b61ad7ab55b152c51b122ca5b28ac99b250c953260ca1310cc44311cc502d40b512d50b5d21dc87821ec8842228889221887d2d8cb622d7cb563158c553148c49329cca6328cc9a2ad0abd2b00ac11f6c7e41f9c7e81ba06f11bd06f51a5c6a01a8c6a403ff0c7f2fd3f8ffc7f2fd3f8cff5fdbf9febfcffcff5fdbf9febfcf24ec42ad3e87699ee67a99de66e9ffbff7feffdffbff7fefff7c5e97971da765d765d5cb6ad9b5cdcd6b59d739ae679bc6e9b959d576d9b55ad5b6cd6d5756e579dc769d94ddd67553b74d3d4f9ec7a9e9799e578d 0x1e013e06f69075a0fd10afeed2219f0055a0fbc61be06b7c2f83784c67c027c0ded20eb41fa215d1eed221ef0055a0fbc61be06b7c2ecfed131bf0055a0fbc61be06b7c2f443784c77c027c0ded20eb41fa2150effff7888a3c17c01568007f7e8888cf82f802ad000feffe8888f782f802ad000fd991eef07fc027c001ddc2202be013e000eeff0880d7804f8003acffe1101ff009f00076f7784aa847e001be00ab41fbfbbcc67c0037c015683f7ffbbcc7bc0037c015683caa7555e3fe013e000eeffe1101df009f000777f84406bc027c001d670880bf804f8003bdde01b3292782f802ad000fed11115f05f0055a001fdfd1111af05f0055a001f67fe8888ff82f802ad000feffff44448fc17c01568007f7fe8888ef82f802ad000fefe8888d782f802ad000fb344445fc17c01568007fdde5800047e001be00ab41fbffbbcc77c0037c015683f7fbbcc6bc0037c015683d9dde62fe001be00ab41ff7dde60008555552aaac83eaaae111097c000057c000003568000000fcccaf7783fe0be00ab4003ffaaab484427f0000019f00000b778800007bc00002d6800000de6ed119a3fef0af05e7907781ad00beeeef112109fc000057c000003568000000fd552ee3c7ad07f009f0007755564aa847e0000003be000001ab400005e223cd561070086f442ad07fd555a22413434867e678bac80e0387c0d80003e0000fdbc1094070f41b00007c0001fb78612cf41900007c0001fbfe01280003e0000fcccd10b40701c87c1080003f2f042501c87a1080003f2f0c2519e8420000feff00940001f997a21680e03d4f82195821280f53d08656184b43d087ff804b32f042d01c07fffe1280e00001382eca099 (by decide +kernel)
theorem h8_124 : Good 11 6 P 12 8 t8_124 := grow level9 b8_124

abbrev t8_125 : Nat := 0x1c000e0005008200c100e000500028
abbrev c8_125 := certify 6 P 12 8 t8_125 hosts9
def b8_125 := c8_125 58 0x8821e1ca122c34cb630d0c682f9858812582d60790cbf313cc7130048612d84a6f1dbcf8f57aefabc7df37ad5f94525f1f8fa7dd73dcbf8c531126eb97d19894fb8fd771ffcbd3f2121711abd29a45e798591 0x17bdabac3b6f747140828077d8c64c0e90a1a94e03bfa2fdd3e1c31ec077f45f6ddaaf51fff87f05fb7a3c683dff0fe0bfe32c554889b01dfd17ee9f0e18f603bfa2fb6ed57a8ff7f400c07ace61b2661277e80180ed21669e327bac802804ffc41ddbf8416802804ff7c0f87f804e8826000b8000d9faa20b4bfc027d030053f401d17ff05300440017a00a8c0191f7821682803e00066000cfd6804f800842dffa0128408029f9fca0bd004da00cc011800321f3e217800190001b3a00e8002f20066c84a94 (by decide +kernel)
theorem h8_125 : Good 11 6 P 12 8 t8_125 := grow level9 b8_125

abbrev t8_126 : Nat := 0x15000e00070082004100e0007000a8
abbrev c8_126 := certify 6 P 12 8 t8_126 hosts9
def b8_126 := c8_126 88 0xbe638fc7f9fc373004c549c66c5231a0c821d50a120ebc8682c3492c322cb0531c484730e8b0e21acc051c701d81258c9c32d8a631dbcc9d32e4b5ca20a25d94de2cb1624ca532fcb5da216cc23298b562188810aba2c8f17d4c981ba0bcd31327c78fe49f8df3ead5f496bb75cfb944a53de7b266255dc955247f63719bad29a3691c55e791591 0x33608ac03239ca2154221f3efdf0e225b0c906ac08ecfe982d107e615cdc624ffb0040021ffffff0008e1598586c9e55e01dfc43b1cffeee483bfe1fe23da0683845093c5ff9c43ddff103c0ff7400b887a28487cc189729f85d5106a6900cd48a226955e1075f9f2e08473130ecec82d70f771886ce711ad107c8397fe812d7f8c6f0aa14f7fc3f887a41ffddc107803bf887bdef00121097bfe1fc43d20ffeee083c01dfc43d2ffa0090a4b67fc3fc48305ff9d03de01df4c3b479d0038126eff0ff11dac17fdd4117803bf887a5ff40121496cff87f89068404803c8bc077fc476f0fdf00f23eff0ff11df101200b21f01dfb51dce4443c0cbcaeaa78555907cdd802b212d550eaab20ec100f4a7f554000cc8019fab009c0a4108000d8ebbf0b4f0100affe804a0e20fa000decad10b7f883a401c138002e18036158013910110b6000c8c0190fac10be000c9802e0bf00a7461414c0019bf9e10bc000c9782fc20b8f82e21382178002f20066c84a94 (by decide +kernel)
theorem h8_126 : Good 11 6 P 12 8 t8_126 := grow level9 b8_126

abbrev t8_127 : Nat := 0x1c000e0007008300c100e000700038
abbrev c8_127 := certify 6 P 12 8 t8_127 hosts9
def b8_127 := c8_127 146 0xb36200878a21e8b5e2738b0e3278c3a0f28b55a182b54b146c48a17680cace687d329cb5f31542d603c84962208cb63208be628483cb16248851dbc88325f4b612c14cb930dcc9d298ccbf0b5cc8b3004c90ac02c9caa52c35b04687998768759d86718962225d8f26b5ca552c99ad46ae5b142710a1e2719aba2b5db296c2cb0b6854b152861a1f28622d888863158cc23148ca62d58c8f2a1cc0d21d45f51c5c50f0974ad83260c2821e06e81c607e82ba0f8f913554d4b6c9334adb471f2764dc95f372695955659a6a55a78f3ece5d25a5997514d4b51fe718fd39ca731ac7c76a6999659566559 0x169db59d8fd3f9f4c0c4731fdcf0dfd80200f10de021f8cd0feaa062087e0178391080210222b93632fb21fe3da008e49f2111ea1ecbf3241c7e111f19f1fabec455e21838e78487f478bbc4765c1eddf1fe347f8cc08fe38c3d43d700e4838fcb83e33e3f42f7046236535c049e33bddddce3b2199dcd0fc4463c847a231e4223d18f21111ec7908888f6d8222332b28d0ddef71d843fbb81da8b45341db2fccf8d5d87a9f8ec5c039c37fd340cc3b11fdef073b55e2aa3d21f2e911eac0f44f1dcc1fd3439e88cc4c482afcd70110411e42223f3362888804b317e4f0dec711a08ed47f6bc6b3c3c4bc77b8083c67fab809476237c5e0e55cfaa30ef43fbb91cbacd3561dd87f6746faf478d0760f00ee1bcc1f2211d943fab86fe2f0111c09662fc9e1bee020f01dcf0f12f1da8fed780f55cfaa30ecbc33c3c7a43e37a23dda1e61e3b7c22221122f521ddb1dd7c273887f7bdfb7877fae41d0763e441023d39c46be3b408f790891faa8ed58ecf806fc07b283d8bc76adf15e03ddab0f551e90f90408f4e879af8ec3aa30253fd2ca97e578d67788978ec36745107aaa9d5563dd8ce2371ed43fab46f778390877e3cd8cb3097674510477cc43bb477fab40d476aa9d5563d939a68e3b4410d9d1eeed0f311dec002842ccd56600c801004e0003603cf00761e0c80fb6f042dfa8212c00190005c0017abe07c3006fe8884a0000f8000deced10b4c017da00efbc109407c10a600dfba1094888885a69e0fb77c2158000d80003e35fe138002e43c442d000322afdb0c61e0c80ffeb002d025009c0006c079e00ec3c1901ec42894 (by decide +kernel)
theorem h8_127 : Good 11 6 P 12 8 t8_127 := grow level9 b8_127

def hosts8 : List Nat := [t8_0,t8_1,t8_2,t8_3,t8_4,t8_5,t8_6,t8_7,t8_8,t8_9,t8_10,t8_11,t8_12,t8_13,t8_14,t8_15,t8_16,t8_17,t8_18,t8_19,t8_20,t8_21,t8_22,t8_23,t8_24,t8_25,t8_26,t8_27,t8_28,t8_29,t8_30,t8_31,t8_32,t8_33,t8_34,t8_35,t8_36,t8_37,t8_38,t8_39,t8_40,t8_41,t8_42,t8_43,t8_44,t8_45,t8_46,t8_47,t8_48,t8_49,t8_50,t8_51,t8_52,t8_53,t8_54,t8_55,t8_56,t8_57,t8_58,t8_59,t8_60,t8_61,t8_62,t8_63,t8_64,t8_65,t8_66,t8_67,t8_68,t8_69,t8_70,t8_71,t8_72,t8_73,t8_74,t8_75,t8_76,t8_77,t8_78,t8_79,t8_80,t8_81,t8_82,t8_83,t8_84,t8_85,t8_86,t8_87,t8_88,t8_89,t8_90,t8_91,t8_92,t8_93,t8_94,t8_95,t8_96,t8_97,t8_98,t8_99,t8_100,t8_101,t8_102,t8_103,t8_104,t8_105,t8_106,t8_107,t8_108,t8_109,t8_110,t8_111,t8_112,t8_113,t8_114,t8_115,t8_116,t8_117,t8_118,t8_119,t8_120,t8_121,t8_122,t8_123,t8_124,t8_125,t8_126,t8_127]
theorem level8 : ∀ h∈hosts8, Good 11 6 P 12 8 h := by
  intro h hh
  simp only [hosts8,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h8_0
  · exact h8_1
  · exact h8_2
  · exact h8_3
  · exact h8_4
  · exact h8_5
  · exact h8_6
  · exact h8_7
  · exact h8_8
  · exact h8_9
  · exact h8_10
  · exact h8_11
  · exact h8_12
  · exact h8_13
  · exact h8_14
  · exact h8_15
  · exact h8_16
  · exact h8_17
  · exact h8_18
  · exact h8_19
  · exact h8_20
  · exact h8_21
  · exact h8_22
  · exact h8_23
  · exact h8_24
  · exact h8_25
  · exact h8_26
  · exact h8_27
  · exact h8_28
  · exact h8_29
  · exact h8_30
  · exact h8_31
  · exact h8_32
  · exact h8_33
  · exact h8_34
  · exact h8_35
  · exact h8_36
  · exact h8_37
  · exact h8_38
  · exact h8_39
  · exact h8_40
  · exact h8_41
  · exact h8_42
  · exact h8_43
  · exact h8_44
  · exact h8_45
  · exact h8_46
  · exact h8_47
  · exact h8_48
  · exact h8_49
  · exact h8_50
  · exact h8_51
  · exact h8_52
  · exact h8_53
  · exact h8_54
  · exact h8_55
  · exact h8_56
  · exact h8_57
  · exact h8_58
  · exact h8_59
  · exact h8_60
  · exact h8_61
  · exact h8_62
  · exact h8_63
  · exact h8_64
  · exact h8_65
  · exact h8_66
  · exact h8_67
  · exact h8_68
  · exact h8_69
  · exact h8_70
  · exact h8_71
  · exact h8_72
  · exact h8_73
  · exact h8_74
  · exact h8_75
  · exact h8_76
  · exact h8_77
  · exact h8_78
  · exact h8_79
  · exact h8_80
  · exact h8_81
  · exact h8_82
  · exact h8_83
  · exact h8_84
  · exact h8_85
  · exact h8_86
  · exact h8_87
  · exact h8_88
  · exact h8_89
  · exact h8_90
  · exact h8_91
  · exact h8_92
  · exact h8_93
  · exact h8_94
  · exact h8_95
  · exact h8_96
  · exact h8_97
  · exact h8_98
  · exact h8_99
  · exact h8_100
  · exact h8_101
  · exact h8_102
  · exact h8_103
  · exact h8_104
  · exact h8_105
  · exact h8_106
  · exact h8_107
  · exact h8_108
  · exact h8_109
  · exact h8_110
  · exact h8_111
  · exact h8_112
  · exact h8_113
  · exact h8_114
  · exact h8_115
  · exact h8_116
  · exact h8_117
  · exact h8_118
  · exact h8_119
  · exact h8_120
  · exact h8_121
  · exact h8_122
  · exact h8_123
  · exact h8_124
  · exact h8_125
  · exact h8_126
  · exact h8_127

abbrev t7_0 : Nat := 0x7000700000000006000600060
abbrev c7_0 := certify 6 P 12 7 t7_0 hosts8
def b7_0 := c7_0 38 0x30793c5e1f3797c7f0f47d3e5f1f67abd3f8c76371796cae4f3599ce7198ac36130588a652a8d44a15221f 0x3fffffc0487c015e0bfffffde443e06e109ffff0f1f21f00011ffff0ef221f009f03777908f804f81bfffffbc887ab56ef7d0781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0af6f904fc0dffc212d11100b781bfc15edf209f81bff84254243c168e620499 (by decide +kernel)
theorem h7_0 : Good 11 6 P 12 7 t7_0 := grow level8 b7_0

abbrev t7_1 : Nat := 0xb000700000040002000600060
abbrev c7_1 := certify 6 P 12 7 t7_1 hosts8
def b7_1 := c7_1 38 0x3078bc3e3f4793d5e9f3797d9f0f97c7f1f4c76371796cae4f3599ce72992c260b214ca551a8942a443f0d 0x7ffffff890f82fffffff890c0000003c8bc03c0067fc3fc3c487c17c03bc467c17fc3fc3c4860000001e45ffffffe243e0b43bffffc493c01e0035648bbeefa2f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1095090f05a0000138c620499 (by decide +kernel)
theorem h7_1 : Good 11 6 P 12 7 t7_1 := grow level8 b7_1

abbrev t7_2 : Nat := 0xf000700000040006000600060
abbrev c7_2 := certify 6 P 12 7 t7_2 hosts8
def b7_2 := c7_2 42 0x30793c5e1f3797c7e8f87b3d5e9fa7cbe3f8c76371796cae4f3599ce7399acb6331586ca64b314ca551a8942a443f1d 0x3fffff84487c027c0dfffffde443e0bef0afffffff121800000001140f00ee2024f005782dfffe1c2247e00af059fffffe20493335e670d1f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1095090f05a0000138c620499 (by decide +kernel)
theorem h7_2 : Good 11 6 P 12 7 t7_2 := grow level8 b7_2

abbrev t7_3 : Nat := 0x19000700400040002000200060
abbrev c7_3 := certify 6 P 12 7 t7_3 hosts8
def b7_3 := c7_3 35 0x60f0fc3d1e4f17c7d3e5f1fd3e5ecf57e3cd8ec6e2f2d95c9e6b339ce43414ca551a8942a443f05 0x403c4b7808b0e0de22023f00011f096f00d7804cfe1de23e24f00011f196680d7804c1c17e06447e00aef10097802af80780081278877806b6488bf1fa3f037f82bbbc825e06ff057ef904bc0dffc212d11100b780004bc40002de06ff057b7c827e06ffe1095090f05a0000138c620499 (by decide +kernel)
theorem h7_3 : Good 11 6 P 12 7 t7_3 := grow level8 b7_3

abbrev t7_4 : Nat := 0x1b000700400040002000600060
abbrev c7_4 := certify 6 P 12 7 t7_4 hosts8
def b7_4 := c7_4 38 0x3078bc3e4f1fc3d1e6f2fcbe3eaf4fd3d9f8c76371796cae4f3599ce72992d268b614ca551a8942a443f0d 0x8000780011782fffffff890c1dfe23de47fffffe1122f00011887096f0115a0ff78ef17191f81bbf8847c0d07f78f0091f80004af8078080124666adde0a4f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bbfc425e06ff7084f444402de06ff057b7c827e06ffe1095090f05a0000138c620499 (by decide +kernel)
theorem h7_4 : Good 11 6 P 12 7 t7_4 := grow level8 b7_4

abbrev t7_5 : Nat := 0x1f000700400040006000600060
abbrev c7_5 := certify 6 P 12 7 t7_5 hosts8
def b7_5 := c7_5 42 0x30793c5e1f3797c7f0f47d3e5f1f67abd3f8c76371796cae4f3599ce7399acb6b355a6da6cb714ca551a8942a443f1d 0x877f8708917804f81b0000eef223f05f7857fffc3fc48bc000467fff8710127802bc17b84447c015e0bffffffc4092b3356e70d2781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff057b7c827e06ffe1095090f05a0000138c620499 (by decide +kernel)
theorem h7_5 : Good 11 6 P 12 7 t7_5 := grow level8 b7_5

abbrev t7_6 : Nat := 0xf000f00000060006000600060
abbrev c7_6 := certify 6 P 12 7 t7_6 hosts8
def b7_6 := c7_6 46 0x307a3c9e2f0fc3d9eaf4f9bcbe3fc7d3e5f1c76371796cae4f3599ce7399acb6331586ca64b315cad55a994aa3552a55887e3a9d 0x1fe1fa22243e001be00ab41e00003bc44507bc73c4492d00bf01f9a81d683f9e17bfff7804c92d000ff009f0372b3dcef952f81bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff84254243c16800004e0000138a620499 (by decide +kernel)
theorem h7_6 : Good 11 6 P 12 7 t7_6 := grow level8 b7_6

abbrev t7_7 : Nat := 0x17000f00400020006000600060
abbrev c7_7 := certify 6 P 12 7 t7_7 hosts8
def b7_7 := c7_7 42 0x30793c5e1f87a3cde5f1fd3e5f1f67abd3f8c76371796cae4f3599ce7198ac369345a8ae56aad4ca551aa952ac43e9d 0x1fe1e201e43e00af0583bfff8088fc1e0003503844b78092d07f3c2e7ffef692127802ad07f1ddf319f0055a0fff0e10e222f567bcc00a5f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff8425a222016f037f82bbbc825e06ff057ef904bc0dffc212a121e0b40000148a620499 (by decide +kernel)
theorem h7_7 : Good 11 6 P 12 7 t7_7 := grow level8 b7_7

abbrev t7_8 : Nat := 0x1f000f00400060006000600060
abbrev c7_8 := certify 6 P 12 7 t7_8 hosts8
def b7_8 := c7_8 46 0x307a3c9e2f0fc3d9eaf4f9bcbe3fc7d3e5f1c76371796cae4f3599ce7399acb6b355a6da6cb715cad55a994aa3552a55887e3a9d 0x877fe8889178006f802ad078000077888e07f8e008927802ad07b70c3fc07b042e7ffef011125a001fe013e0692b3dcef953781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff84254243c16800004e0000138a620499 (by decide +kernel)
theorem h7_8 : Good 11 6 P 12 7 t7_8 := grow level8 b7_8

abbrev t7_9 : Nat := 0x1f001f00600060006000600060
abbrev c7_9 := certify 6 P 12 7 t7_9 hosts8
def b7_9 := c7_9 46 0x307c3d1e4f1787f1f4f97c7d9eaf4f9bcbe3c76371796cae4f3599ce7399acb6b355a6da6cb715cad55ad96ab35d2e57887e3a9d 0x11eed011122f00004fc0037c015683dfffcf1f324f0003fc015683d7de627e013e06f69075a0fd10ac2b3bde9153781bfc15dde412f037f82bf7c825e06ffe1096888805bc0dfe0aeef209781bfc15fbe412f037ff084b444402de06ff05777904bc0dfe0afdf209781bff84254243c16800004e0000138a620499 (by decide +kernel)
theorem h7_9 : Good 11 6 P 12 7 t7_9 := grow level8 b7_9

abbrev t7_10 : Nat := 0x6000600010000006000600010
abbrev c7_10 := certify 6 P 12 7 t7_10 hosts8
def b7_10 := c7_10 16 0xe19ccd65b97a2522af849156f1153e1c3ee3 0x33206781bfc15b9e2416800021fffe12ee0010b40001f0000433ffc2500007cfee905aee00844006ff99b818eca6895 (by decide +kernel)
theorem h7_10 : Good 11 6 P 12 7 t7_10 := grow level8 b7_10

abbrev t7_11 : Nat := 0x7000600010000006000600050
abbrev c7_11 := certify 6 P 12 7 t7_11 hosts8
def b7_11 := c7_11 25 0x187cbe3f87c7e9f2fafcff19ccd65b88c255f0d22adc3e9944a45cfa7 0x3fffffc4087c027fffffc408600000000450000000022f009ffffff1021f009fb31875649343d0b00528bc0dfe0affef20b781b740442d00007c00010cfff095207905a00000a78003bfc01df4ef6063fffc138ea6c95 (by decide +kernel)
theorem h7_11 : Good 11 6 P 12 7 t7_11 := grow level8 b7_11

abbrev t7_12 : Nat := 0xa000600010040002000600010
abbrev c7_12 := certify 6 P 12 7 t7_12 hosts8
def b7_12 := c7_12 25 0x1c3c3f1f978fe7f8f4fd3cb9ccd65b8fa648b3748abe421ff3c27ae89 0x3d03bf0660000000045fe17e20843fffe09c000000008b077e0002127fff827dc0f041affff04e0648f9cd1a7f037f82b340482d0000420000fe7ff04e0000876f8105a1ffe13a30f20b7d6004aa00361560138a00d8a462099 (by decide +kernel)
theorem h7_12 : Good 11 6 P 12 7 t7_12 := grow level8 b7_12

abbrev t7_13 : Nat := 0xb000600010040002000600050
abbrev c7_13 := certify 6 P 12 7 t7_13 hosts8
def b7_13 := c7_13 24 0xc3e3f2fc3e3f2f9fa7e9f8fae733596fcf2184abc8ab70fa651291 0x20000000045000000002280000000114000000008a00000000458780007811e0007fe184723266ed691dcd7912b90c43803c008a055939ccda7f037f82bfeb002d0c81b0e05ee78905b0000867ff84a903c82d0000053c001dfe00e8a264099 (by decide +kernel)
theorem h7_13 : Good 11 6 P 12 7 t7_13 := grow level8 b7_13

abbrev t7_14 : Nat := 0xe000600010040006000600010
abbrev c7_14 := certify 6 P 12 7 t7_14 hosts8
def b7_14 := c7_14 25 0x1c3c3f1fa7cbcbe3fafcff1e9ce66b2dabe52455bcc43fe78ca651291 0x7fff827fffffe204343bf0001093c027ff0c13f009c3fc038408fc0157c02fbc9093fffc138999beaf469fc0dfe0aee78905e0000f8000219ffe1280003e8c3c82df58012a800d800004fc001dfe00e8a264099 (by decide +kernel)
theorem h7_14 : Good 11 6 P 12 7 t7_14 := grow level8 b7_14

abbrev t7_15 : Nat := 0xf000600010040006000600050
abbrev c7_15 := certify 6 P 12 7 t7_15 hosts8
def b7_15 := c7_15 25 0x187e1f1f2f8fe9f2fafcfd3f8ce66b2df9e63298cabc8ab70fa651291 0x1000000f022878000001140007fe1847e0137ffdff8a11f804dfffffe2047fe021c03bf809f80611fffeffc508a36673abcda7f037f82bfeb002d0c81be06ff056e78905b0000867ff84a903c82d0000053c001dfe00e8a264099 (by decide +kernel)
theorem h7_15 : Good 11 6 P 12 7 t7_15 := grow level8 b7_15

abbrev t7_16 : Nat := 0x7000700010000006000600070
abbrev c7_16 := certify 6 P 12 7 t7_16 hosts8
def b7_16 := c7_16 34 0x30f97c7e9f87c7e5f4f9fd77ea3fe1fc100482078e0c904cf38500e66b2dd1623098cb1522894c87c5e37 0x4000000008bc027fffffc4086000001e045fffffe204317440ebb926f009ffffff1021f009e45e00232937fffff8090f802bfffffc04860000003c45553feaac82aac0111c87c026aa7fd64904806b88da8beeef0a781bfc15bfe2416fff004fc0dfe0adff120b7ff8027e06ff054880185bc001dfe00e8e264099 (by decide +kernel)
theorem h7_16 : Good 11 6 P 12 7 t7_16 := grow level8 b7_16

abbrev t7_17 : Nat := 0xb000700010040002000600070
abbrev c7_17 := certify 6 P 12 7 t7_17 hosts8
def b7_17 := c7_17 33 0x187c7e9f2fc3e3f2f9fd3f1f9faefd47f04101ff104c8024190280733596e8b2184b1522894c87c5e37 0x200000000450000000022f00f0019ff0ff1002180000000114000000008bc7bc04380979b306664927807800cf22bc4d5c8bc03c00667c03fe21e4dffffffe2430000000791f807800cff87f87890f807800cff87f88010c3ab5e6f7d2fddde14f037f82b400482d7f700521c0bdff120b7ff8027e06ff054880185bc001dfe00e8e264099 (by decide +kernel)
theorem h7_17 : Good 11 6 P 12 7 t7_17 := grow level8 b7_17

abbrev t7_18 : Nat := 0xe000700010040006000600030
abbrev c7_18 := certify 6 P 12 7 t7_18 hosts8
def b7_18 := c7_18 36 0xc3e5f1fa7e1f1fa7cbf1f5f9fe77ea3fe1fc10048204192098140399acb755a6d958a9144a643e2f1bc665331 0x7fffff8810f804ffffff8810c000000008a000000004543c00000093c026ffffff8812487f8078012f802a3ffffbc80969c22003fc4dfffffe2043e013fffffe2043000000f022ffffff1021f0099756bcbf1a5fbbbc29e06ff056800905bfc15fc02128000005fffc013f037f82a4400c2de000eff007708804bc001dfe00e8c264099 (by decide +kernel)
theorem h7_18 : Good 11 6 P 12 7 t7_18 := grow level8 b7_18

abbrev t7_19 : Nat := 0xf000700010040006000600070
abbrev c7_19 := certify 6 P 12 7 t7_19 hosts8
def b7_19 := c7_19 36 0xc3e5f1fa7e1f1fa7cbf1f5f9fe77ea3fe1fc10048204192098140399acb755a6d9663298cb1522894c87c5e37 0x1fffffe2043e013fffffe2043000000002281e0000004940000000093c0270000000012487f8070812f802a3ffffbc80961c22003de4dfffffc2243e013fffffe2043000001ef22a1e01dc4049e00aa666adc00a5fbbbc29e06ff056800905bfc15fc0212fff004fc0dfe0adff120b7ff8027e06ff054880185bc001dfe00e8e264099 (by decide +kernel)
theorem h7_19 : Good 11 6 P 12 7 t7_19 := grow level8 b7_19

abbrev t7_20 : Nat := 0x16000700410000006000600030
abbrev c7_20 := certify 6 P 12 7 t7_20 hosts8
def b7_20 := c7_20 34 0x38787e3f4f9797c7f8f4fd7e7bf51ff0fe080241020c904c0a01ccd65b97d166ec548a25321f8cc2623e7 0x79003b06bfe1bff1423a0000000049e013e3ff0c1af009bfc37fe2849e3fffc1a90e0c0f0425f0057f844384789bfffffc4087c027fffffc408600000078127fffff8810f804e756adbf1a4fbbbc29e06ff056e78905b0000867ff84bcc0042dffe009f81bfc152200616800004fc001dfe00e8357d6198ce6a95 (by decide +kernel)
theorem h7_20 : Good 11 6 P 12 7 t7_20 := grow level8 b7_20

abbrev t7_21 : Nat := 0x1a000700410040002000600030
abbrev c7_21 := certify 6 P 12 7 t7_21 hosts8
def b7_21 := c7_21 33 0x1c3c3f1f978fe9e9fc797e7f9faefd47f04101ff104c8024190280733596e3f459bb1522894c8be1321 0x3c81df835ff0df88211d000000f024f20efe0d4382fc0508bcfc3f066778e0002127903bf06a438300790967ffffbc8097d03bf067f8073844c9601e25bfc458707690111f84b7f86a7f0f69719278cb3f46a0e0dd1222395679dee0a5fbbbc29e06ff056680905b0000873ff827e5e0416fff004fc0dfe0a91f030b788004bde00f8c264099 (by decide +kernel)
theorem h7_21 : Good 11 6 P 12 7 t7_21 := grow level8 b7_21

abbrev t7_22 : Nat := 0x1e000700410040006000600030
abbrev c7_22 := certify 6 P 12 7 t7_22 hosts8
def b7_22 := c7_22 36 0xc3f0f2f8fd3f1fa7cbf1f5f9fe77ea3fe1fc10048204192098140399acb755a6d958a9144a643e2f1bc665331 0x87800078114439038308bc015ffffe02043ef1c0004229fffffe2049e0137fffffc409243fc03c0097c0153ffffe0204bbc220003c4b0000f00022f009c3bfc38088e0000f10e239fffffe0249e00ac666adc00a5fbbbc29e06ff056800905bfc15fc02128000005fffc013f037f82a4400c2de000eff007708804bc001dfe00e8c264099 (by decide +kernel)
theorem h7_22 : Good 11 6 P 12 7 t7_22 := grow level8 b7_22

abbrev t7_23 : Nat := 0xe000e00010060006000600010
abbrev c7_23 := certify 6 P 12 7 t7_23 hosts8
def b7_23 := c7_23 38 0x38787e3f8fa7cbd3e5f1fe7ebf3dfa90407fc3f820c904c8020500e66b2dd569b656ab35ca1f178de332998a6552b1 0x1fffe09fffff79010d0f76000212f8006f802bef1c13f000df00577ffff79012f8006f802aae10d111027fffff01021f00077804fffff79010f802b84037756a9df3a3fbbbc29e06ff056800905bfc15fc0212f01000b7f82bf80425621e216f00077f803b844025e000eff007708804bc001dfe00e8a264099 (by decide +kernel)
theorem h7_23 : Good 11 6 P 12 7 t7_23 := grow level8 b7_23

abbrev t7_24 : Nat := 0xf000e00010060006000600050
abbrev c7_24 := certify 6 P 12 7 t7_24 hosts8
def b7_24 := c7_24 38 0x30fc3e3e9f2f8ff1f4f97e7ebf3dfa90407fc3f820c904c8020500e66b2dd569b6598ca632d566b943e2f1ba6552b1 0x7ffff8f810c3c0000008b87f9f8061278003bc026fffbe02423f000df00577ffff80812f8003bc027dc220203a4dffffc22043e001be00affffef2021f009f000741d5ae77ca9beeef0a781bfc15a002416ff057f0084bffc013f037f82b400482dfe0afe01095887885bc001dfe00ef08804fc001dfe00e8a264099 (by decide +kernel)
theorem h7_24 : Good 11 6 P 12 7 t7_24 := grow level8 b7_24

abbrev t7_25 : Nat := 0xf000f00010060006000600070
abbrev c7_25 := certify 6 P 12 7 t7_25 hosts8
def b7_25 := c7_25 38 0x30fc3e3e9f2f8ff1f4f97e7ebf3dfa90407fc3f820c904c8020500e66b2dd569b6598ca632d566b9562a94c87c5e37 0x1ffffc220430f78087011e0007e01847e000ef009fffef80908fc0037c0151fffff01026f00077804db88003c3c9bfc3f444487c0037c01547bc7b48092d00be88075559e6c03e9beeef0a781bfc15a002416ff057f0084bffc013f037f82b400482dfe0afe01097ff8027e06ff054880185bc001dfe00e8e264099 (by decide +kernel)
theorem h7_25 : Good 11 6 P 12 7 t7_25 := grow level8 b7_25

abbrev t7_26 : Nat := 0x1e000f00410060006000600030
abbrev c7_26 := certify 6 P 12 7 t7_26 hosts8
def b7_26 := c7_26 38 0x38787e3f8fa7cbd3e5f1fe7ebf3dfa90407fc3f820c904c8020500e66b2dd569b656ab35cab154a643e2f1bc665331 0x1e3e10c1a838307bd08e7ffff1001278003bc027cf807067c0037c0153ff0bef2426f000df00557880400b09bfc3c03c487c001de01387bc6f88892d00bf0003ecacf340214df777853c0dfe0ad00120b7f82bf80425e020016ff057f0084bffc013f037f82a4400c2de000eff007708804bc001dfe00e8c264099 (by decide +kernel)
theorem h7_26 : Good 11 6 P 12 7 t7_26 := grow level8 b7_26

abbrev t7_27 : Nat := 0xc000300030040004000300030
abbrev c7_27 := certify 6 P 12 7 t7_27 hosts8
def b7_27 := c7_27 29 0x1c387f2f8f8fa7f3c7ef35a01900280b1c30e74e3e8d26f8e5eb7229242787798a14f689 0x297fd68c7fd678a210f82c3ffad18f000015ffad00442198ddddddde510ffef0630634d8e0a38800d87788299bbbc168800deef00291001b0000420000fcbbf0944006c3f78c2f800043fffc252600216b40001580003e0000fdfff0940001080a64299 (by decide +kernel)
theorem h7_27 : Good 11 6 P 12 7 t7_27 := grow level8 b7_27

abbrev t7_28 : Nat := 0xd000300030040004000300070
abbrev c7_28 := certify 6 P 12 7 t7_28 hosts8
def b7_28 := c7_28 35 0x43f1f4fe1f1f97cf8fcbebf6fcfebcc8061c3b01e113d0a0c1fcfd6a8b400a02c73a7e35b9149277429ee6289 0x4000000008bc000057ffc400008600000000456621eca922a8de135721caff777779378006cbffffc4009bc0037bc40057c00365cd3c32c87c003668bbf13523f000def10015f000de77f87880937800000810c087ff563f831a6c7051c444414cddde0b7800014ffff0944088c2f800043fffc25da00216800021bffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_28 : Good 11 6 P 12 7 t7_28 := grow level8 b7_28

abbrev t7_29 : Nat := 0xf000300030040004000700070
abbrev c7_29 := certify 6 P 12 7 t7_29 hosts8
def b7_29 := c7_29 40 0x87f0f1f4fe5f1f9f1f979900c395fb7e7f5e7603c227a141860a1fa758e9d3f58d2d6968014058e74fc6b722924ef35429ee7289 0x4000000008a1e881d9645de2002bffad003522f05800003c008f2bfddbfde4de001b4ba1f85691f8006c1a2efc54c9bc0037bc40057c0037ffe1e20045e001bde2002be001bd9545f0bc26955600aa416c89ff5643e000016933a00aa416e87ff3843a4000000830634d8e0a388888299bbbc16f000029fffe128811185f000087fff84bb40042d00007c0001fbffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_29 : Good 11 6 P 12 7 t7_29 := grow level8 b7_29

abbrev t7_30 : Nat := 0x6000500030000006000500030
abbrev c7_30 := certify 6 P 12 7 t7_30 hosts8
def b7_30 := c7_30 34 0x2af8f6d87f865f4fc7f8fcbe9b7ebf9febf3fb7df1ff8e5e8526cdc8b095d924ef1148bcdd767 0x383fc7c67fc03fc67edc1bdfa04d493eb6c73be7340cd897c03c057c0003c352a7d570df800078cf807805afaae025523f780870d780780aca9f55c37c1fe3e33fe01fe33739a866c4301fffe00013c43fbbc1cc04b8c2c5490000420000fcfff09600010edff20b7bff827800043b3fc82d00007c3ffc279deec0bfff8085a1fe0017aec6895 (by decide +kernel)
theorem h7_30 : Good 11 6 P 12 7 t7_30 := grow level8 b7_30

abbrev t7_31 : Nat := 0x7000500030000006000500070
abbrev c7_31 := certify 6 P 12 7 t7_31 hosts8
def b7_31 := c7_31 48 0xc7d5d5e81fe1c7f8e5f4ff2fa75fcff3faedfedf7dfc0eb43922682008ec05782b907fe3f3cfc50985a289d15f0d5dc6492c53bc552a9179dcdd7ab 0x3c03c05603c0003c45d6d0eeed126c65f99439f37c048c438cbf328737e7340cd897c03c05711fded0e780780afcdf012310f80780ae23fbda1cf00f015fce6819b11632fcca1cb9cd433621b440744bc8fc03c0561a7d660e780780afdd6812a90f80f00ad24fadb1cf00780b756673c4d89b997e648e70087f7910e2f011147b0b3d7e7fd24b403c2f0fff09d0ff905a58000560000ff7ff04e0000f8000216402216ebf842900007c0001ffffe12cef7605ffffc25dfe0416ffff04e8ea6c97 (by decide +kernel)
theorem h7_31 : Good 11 6 P 12 7 t7_31 := grow level8 b7_31

abbrev t7_32 : Nat := 0x9000500030040002000100070
abbrev c7_32 := certify 6 P 12 7 t7_32 hosts8
def b7_32 := c7_32 37 0x1c3e3b9eaf8f7f03ad1661cbe9f8f9fd7f3c131e410047602d516783f32818723f3b48927e78557c9643eba2f6d8a77 0x4000000008a2de0f02e23f01e0019f01680b5da1edd9e24f67fc406257f1000e5e25ebea20b407805fc01e0035fd02e02022f00780b5a03c0037aa38850589257f100c65443806b47f880c491e1101cf00780b6123c7fc449a059e37bfe97c00002de000052fffd0a40001080003e82b442d9001bdef90520000fffff04e8af042d5401b0aa009c6006f5fc21482e64099 (by decide +kernel)
theorem h7_32 : Good 11 6 P 12 7 t7_32 := grow level8 b7_32

abbrev t7_33 : Nat := 0xa000500030040002000500030
abbrev c7_33 := certify 6 P 12 7 t7_33 hosts8
def b7_33 := c7_33 37 0x18fe1f2f8fcfe9f8dd68b347602ce3b7e775d5de40b581f993050861c8fa549b37f59144e9f3c6abd77d7249de4291 0x80780787917f87f87890f807878cff87f87890e2c8a1bb344fe00f0f1acd8e90aa114afe1e21cfda80f0f114a0e0f21cfd8b7b287fc077886718f2112f2395fc3c439d5b58fa911e8ff0f11cbac880000134833c6f8f52c3bc427be21e16f0000290000420000fe7ff04eab00855006d0f7985baf38259001bdef9053fffc13aec0211401bd9fe41680003e1ffe1380a64299 (by decide +kernel)
theorem h7_33 : Good 11 6 P 12 7 t7_33 := grow level8 b7_33

abbrev t7_34 : Nat := 0xb000500030040002000500070
abbrev c7_34 := certify 6 P 12 7 t7_34 hosts8
def b7_34 := c7_34 48 0xc7f0f8fcbe7d5d6711f75a74dfc1004cff8dd81d7f3acdbb69c45844132beb3c30e27a1e407605ad77d6583f9f8a13d74513a7cf1aaf5dca492c53bc952a91 0x1000000002280000000114cc43d7724751da2a6e4308340787893fc3f88008787fffdbc24d522c01e1e4b54077eac83555e44cc450000000011eefdefd020f732fcca21a91e1146218c03bf564100f00f0022afbd0345219ea5db9441d781100891c03fc00008a6c80854760db2f201fbd53376c7e947c03c08600000000455f8006a3b608ff10022a600000021d0020000f7fff80003f5ef10000126800000001148b3d7e7fd2cf6ef42f5401b43de616ebce0964006f7be414ffff04e0000f8000216402216ebf842900007c0001ffffe1280a64299 (by decide +kernel)
theorem h7_34 : Good 11 6 P 12 7 t7_34 := grow level8 b7_34

abbrev t7_35 : Nat := 0xe000500030040006000500030
abbrev c7_35 := certify 6 P 12 7 t7_35 hosts8
def b7_35 := c7_35 49 0x1c3e3d5f1fd3e5f5f9fdb59447fc661c7f03ad2008ec0afe7fce7604f42d19695df5964131e40b4c5ac0fe7e284f9e971bebb2d544e8af94aec92c53bcc52a91 0x80000000114bf7c7c388bc05a02ddf02de2222f00f015c3f84387c8fc05a02d7fffff8091f8b83c0b88b6d9ffdbc24d7b997e6511c276c14948a6400c40c097c03c057ffc3fc4087c03c05776ff67890780780afae69f5984745e02220ff80780acb80000010fffc3fc408a90040001fffff00007ea01511df2395fa60313f93fb3083c01e02d80fabf22526eff0ff1121b167afcffa5965e685e21037fc0b84d804e28837fc1543de616960001580003fdffc13c000216402216ebf842900007c0001ffffe1280a64299 (by decide +kernel)
theorem h7_35 : Good 11 6 P 12 7 t7_35 := grow level8 b7_35

abbrev t7_36 : Nat := 0xf000500030040006000500070
abbrev c7_36 := certify 6 P 12 7 t7_36 hosts8
def b7_36 := c7_36 54 0x2af8fe1f1fa7cbebf3fb6b2a5a547fc661cf3bf81d6900476057f3e7604f42d23beb2c3ad275a098f205932c6969cb5a1fcfc509f3d2e37d765aa89d15f2d5dce492c53bcd52a91 0x780b405b400b7888861e000000458000000011f80780ae1fc21c3e47e02d016bfffffc048ee2e0f02e23b40000007f47fffdbc24d7ba0fedd11c66819b0efdc8fef688accef0a2b12780f00ac0ef4fde02495fc40317e7fc40083c03c056fff0ff1023f00f015a5c0000008e90040001fffff00007f95460ceb23f00f015ab103141d95fa6031ebc9fd9843e00f016b3c3fe2041e00f016b7fce789b134000000008b059ebf3fe965979a178840dff02e1360138a20dff0550f7985a58000560000ff7ff04e0000f8000216402216ebf842900007c0001ffffe1280a64299 (by decide +kernel)
theorem h7_36 : Good 11 6 P 12 7 t7_36 := grow level8 b7_36

abbrev t7_37 : Nat := 0x1c000500430040006000100030
abbrev c7_37 := certify 6 P 12 7 t7_37 hosts8
def b7_37 := c7_37 32 0xabf0fa7c7ebf8f97dbf3bf816810045a23cf1ff3e7c1316986f432018723f2f42c857649f5d54ee91 0x223fa43bc45fe816f1111dfa43bc377e816f1111e0000000024bf487786e00000000459e5bc623b5f08a005f93df9ef111cfd030877915f9ef111ca92aa1bb6497e7788873e818877886fcef110e5736e49e447be3bc44730b20200004d20cd3c0594be000016f000029fffe12800021fdbe616f7ff04f00008505e085aa80365f708563ffe1380a64299 (by decide +kernel)
theorem h7_37 : Good 11 6 P 12 7 t7_37 := grow level8 b7_37

abbrev t7_38 : Nat := 0x7000700030000006000700070
abbrev c7_38 := certify 6 P 12 7 t7_38 hosts8
def b7_38 := c7_38 72 0xc7baf1d80af057a07f869f8ff1f979fe7bf71fc09a06b64002008ae47584122099af6ec2830bfd36fd7fafdbefbae95dc90e4850ffc7e7f5afe7efda3dd3ff91fd04641341a92d5bff78501e194dc6d1692cd62b24278778aa54f7194cad01e773 0xf000f00f025f0377fff886bc0d56cffede126aa3fb5639fd57013211f800000cc61fd9c1cf05faae024621aa3fb5639a2efc4d98921c1514bf2b073c0000035f39a048c43e0b547f67073c0000067e6f8095487c16ffd01e01ffbc7f0007fc0000067ff0ff10023aa3fb5639f55c04c843e0000033187f67073c16eab9091886b447f4c3c97c00000352a7d570df81ae9555e46c4d987f6687378007f8092781a6740d5877c0000067604403fe4510bf6b073eef4055486a87f558e7eabc09508a217ed60e7dde80a310d50feab1ceaac05547eaa7d558e4c06884928b5dd613e33330b77ffc270e0109fff804b048402d7700053ffc02525fe416b40001580003e0000fdfff0940001f00007e3bbb02fe00012ffff094ae86c98 (by decide +kernel)
theorem h7_38 : Good 11 6 P 12 7 t7_38 := grow level8 b7_38

abbrev t7_39 : Nat := 0xb000700030040002000700070
abbrev c7_39 := certify 6 P 12 7 t7_39 hosts8
def b7_39 := c7_39 71 0x63f87c7e5f3d678b387603af23eafcfebdfb8fe082441320010044e235b1610eb030e09d1bb09e8e9f8dd74b36ebf6fcfeb77d7c7707607932d6bdfdf78e2cb07efda8233ff97f3f8356fcfe09340a051693f3c6b358ac909e534ef254a9ee5299 0x47530ec9a24ff0ff10021f05fffffff1219baae235625f03780ef10cf81a87e1f9fe04de01e0033ff87f87891f807800cd2042042247e0bfffffff122f05f00ef119f05806c5dd5649dff1001aff1f0ef121eff10019ff0887801177fc4006ad1781e8845dfe20033e571eeab22f00f0019aa0e116421b3fe2003953d87ba7093c17c03bc467c176c570aaa927816800cc7e1f9e0047dfe200333ee01de243a3fc4007322026003de05a0033f87e7800ff7f8800ccb7c4000449b6222221e458000000011f807800ccdfee00020f00f0019d81080f8914eeeef0020ad553fee88e021c0000451c0687456925a23a17fff0095056885b2003600000a5dc0014fff009497f905b8878252f7882b00007c0001fbffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_39 : Good 11 6 P 12 7 t7_39 := grow level8 b7_39

abbrev t7_40 : Nat := 0xc000700030040006000300030
abbrev c7_40 := certify 6 P 12 7 t7_40 hosts8
def b7_40 := c7_40 52 0xe1f2f8fd375e3b03b7d7c7b5b1d61cff1bcd680fdc7f040020090488262d31689e7f5ac71650b201fafcc8014030e47c9b2ff9a3753a562b2427959aada6ca7798a54f699 0x7ffffff890f82f5640dd8b24eab34d1148fc0d1768867991f81a404380b7c96cf65eccf23fffff10021862c88887e268c595784d0122222224b69a73c54c93f60243c445683ffffffe990da0fffffffa643683c29ddbbc447e0b8317e4e8ff81addd68b22927ffffff890f82d1b3ffb4009a70000001125933c7085d2c3bc414ce21e0b7800014c000219ffe12ce003f20037fb7cc2de068fff84fffc02525fe416e11009781bbc41de0695fc21580003e0000fdfff0940001080a64299 (by decide +kernel)
theorem h7_40 : Good 11 6 P 12 7 t7_40 := grow level8 b7_40

abbrev t7_41 : Nat := 0xd000700030040006000300070
abbrev c7_41 := certify 6 P 12 7 t7_41 hosts8
def b7_41 := c7_41 73 0x18fe1f1f97cfe9baf1d81d7edac81688d6c75847dfc1004cfc133c6fdc80041235ea0c30e79d3d0b546ec2d09d755ff59d8169ddf5962c79280b2a7932d41e38826f7a5a87f3f7ed3ff97f0468356fc2814df9e36d35966e958ac909e556ca774a9ee6299 0x4000000008a00000000456630eca922a8cf135721c8e81bb5249a9ce234722bf4078007fde21e03e451330df5511cbc9d333724b40000787fd110fef22380078000117376ff77792d2222243e47fffffe0243bbbbbb80824444448086ac81d93445a9bf14472280000000114000000008affd00ff1fff87f0007e01fde3e045aac7f778434ce81aa0fddee61d7847f3a00883b65bffc43c93f44025e2457e816800fe2cc57994474ce819b0fd300000010e80100007bfffc0001fb2420261e492a7d660dfed5829290eaffe000efe8010007bffffc001f9743f0cb218a2f04cd48fffffc001ffeffff10125f000001021ac4444bbc8ffffffc04867777708106c4444bbc8bfffffc0487efdef101f9366e1bcfa58690f05fa6fc259001b06f8853fc158222216e70084e3ffe13fff009497f905b847c25e000e95fc215800021bffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_41 : Good 11 6 P 12 7 t7_41 := grow level8 b7_41

abbrev t7_42 : Nat := 0xf000700030040006000700070
abbrev c7_42 := certify 6 P 12 7 t7_42 hosts8
def b7_42 := c7_42 78 0x31fc3e5f1f9eec075e74fb7d75932ca969cb4a6b63ac1fb8fe08fc0020090488266bd419e330e67d3d1e7f5a759bb0b1a5ad2099d755f3b02d23beb2c5922511280f265a83c73de96a7ed0fdffd3f8232fe0d5bf3f824d02814df9e36cb55b4d659ac56484f0ef354a9ee7299 0x1ffffffe2430780000011f82c00000000473c43c03fc92fd01e001f9330df46117915e62cc47e0bf8bfbc78493c0d67ffff10ff81ba221fde44507a97fe591ef856809292f81b77776f0904888888890f82fffffff890c382affd00f01fff87f0007f9987ba708715c04aa3d0000000f22c000000008e73a8fece12782d5c24222247aa70011082598bfeb486d0000001069b83c4008bf3b8268845bb7fb4008200000000452e00001e4348020000fffff80003f7260026004b2a7d570df81ac2c04d077f4008003dffffe000ff000010008bffffc001f8488881f8934eeeed1120b1111100219dddde0041b11112ef2293bbbb4808ec012010023bff400007e62a2ff55924043800008a380d0e8ad24348782fd37e12c800d870084ffc15fde212ff056088885aee000a7ff804a4bfc82d680002b00007c0001fbffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_42 : Good 11 6 P 12 7 t7_42 := grow level8 b7_42

abbrev t7_43 : Nat := 0x1c000700430040006000300030
abbrev c7_43 := certify 6 P 12 7 t7_43 hosts8
def b7_43 := c7_43 61 0x1c3e5f1fa7e375e3b03b7d7f5f9f1fcf6b63ac1fc0fdc58e2d020090005942c820990485a62d11e7f37ed3ffa08c6f45852c5961cb1a8352b00c8014030e47e9b2f46ea74bb162b2427959aada6ca77b8a54f699 0x3ffffffe245e0b3ffffffc4920000000045e200000043e0b47bc03bc493c163ffffc3c497c16017e90e79240000003c8b795b773c8600000000458214022224be0b04faed22229e01fe20049857a986791f82c13eb784c8bc168140b4077c0df5faee0322f058e5d03af08fffffffc4862b0adf45327807897e79161c1da062477fb7f400829500001123fffffff121f05fffffff121b1201001dffb7fc007ec99e3842e961de20a6710f05bc0000a600010cfff09400010fedf30b781bff842500f043ffc02525fe416e11009781bbc41de0695fc21580003e0000fdfff0940001080a64299 (by decide +kernel)
theorem h7_43 : Good 11 6 P 12 7 t7_43 := grow level8 b7_43

abbrev t7_44 : Nat := 0xf000c00030060006000500050
abbrev c7_44 := certify 6 P 12 7 t7_44 hosts8
def b7_44 := c7_44 61 0x1c3f1f4f97c75932ca9694b4ef5f9fb7d7b9e3d3ac78ef9f3d634b5a7ee3f81dd0f0c826412200900078c3c41de8eec1fcfc4e8140cce5753a5b2d56d35912827e3a4d57cb4278d96aba5ca779aac4f739 0x30f706f189278006f84b3c5bc16f8bbfbfc897c0dde20ef034b3ff87888bc0dde20ef0349ffa67e712caed2218e5ad4873c8e56f110c62c888c47bc43bc2dcdc99d9e432b7888639f38466044d683f78710ada001f03bd3877893c17bc437c16567898c782f7886f82ed7ebc4b3c9a00001e00453066bb03ea68ef104e1822017f037f7884bc0d0fff09ff82bfbc425fe0a911110b780001480003e0000867ff84a0000fb4de30b7844027e06ef107781bafe10a40001f00007efff84a0000f80c64299 (by decide +kernel)
theorem h7_44 : Good 11 6 P 12 7 t7_44 := grow level8 b7_44

abbrev t7_45 : Nat := 0xd000d00030060006000100070
abbrev c7_45 := certify 6 P 12 7 t7_45 hosts8
def b7_45 := c7_45 77 0x1c3e3f4fc78ff3f5ddd8f105902d116a8f204b77cdfc1cb82640139edb46ec27a1418fdc82440035f9fedfaddd4f0e58f2d09decf1a5952d396a0b2c77c3c712bc93a41320092d4946effbc7ebf9fbf6a08cffe8356fc28195a6e96d35966ba5b213caad95aae53b9ee62b1 0xfffff10021eaaa1bb5249e001b6d561a9a91ceef2de3124f000de11ef1e121f000777f88006bc001dc59ffc2204be00000336b2f766f11fe27ff963faeac890909221fddfe1056d58198312f8006ca9f59f83f955d1a0a11f8003bbfc40035e000ee3c880c048e0000000045e001b7fe78ff8ff8003b0a234e751278006eef2c98988ad000fefe9800d5a001ffe1fd30022b4003fbfa6003568007d9ffa6003f68007ffff80003fe001be5553836c93c001dffffe20022f00077ffff10010f8003bfffc0001ff000768d558a1312ce10e30e024f0000019abf1401fe25fffff00121f00077ffff80090dff800203fa2b775f7d1c308782f00007f7ff84a0df10a7f82b404442d7ef8053fc1525de616e11f0978003bc40025e000eebf8429fffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_45 : Good 11 6 P 12 7 t7_45 := grow level8 b7_45

abbrev t7_46 : Nat := 0xe000d00030060006000500030
abbrev c7_46 := certify 6 P 12 7 t7_46 hosts8
def b7_46 := c7_46 77 0x1c3e5f1fc7d3c7f3d698b287883bb3d7dbf3f5d6b0f20f9a5d1fb8fe08244002099004d7e7db68dd84f428310048267753c39644b4677b3c6964cb4a5a82cb1df0f1cf7f7d28c96a1fafe7efda8233ffa0d5bf0a06569ba5b2d5732cdd4ba5b213cacda5aae53bcc4f6b1 0x41c1fffe247e0000f1ac1c1fffe249e001b8886896f11e144699de24eaab453421f000777f10f0cf8003bfe1fc3c445e000eefe21e19f00075ff87f07912f800078cfbc43ffc48b9d37b378877e708cc0897c000b467fc3fc34c87c0037bfc4b467c0036978680e89278006fde37c223fe001bdfe21e33e001b00077cb8092d000f99011e42025b4003fbfa5e23568007ff0fe98790da001fdfd2f11ab4003ecffd3001fb4003ffffc0001ff000df000010008ed000fffff00007fc00367ffffe2004d6007987891c1c1bc5e3f6c084cb3c93ffffc40087c003600000000457fe80000fda2b76d78d2c3047c2f0ff07f70084a1ffe13ff056eff985a10e086ef904a1ffe0a7f82a4bbcc2dc22012f0007788784bc001dd7f08520000fefff0940001080a64299 (by decide +kernel)
theorem h7_46 : Good 11 6 P 12 7 t7_46 := grow level8 b7_46

abbrev t7_47 : Nat := 0xf000d00030060006000500070
abbrev c7_47 := certify 6 P 12 7 t7_47 hosts8
def b7_47 := c7_47 80 0xe1f1f978ff1f4f9ef1077679faeb265a52d39655ebeda759e40b1a5ad7cd2e8fe07ee4122001afcfa7a141904c80236d1bb08024133ba9e1cb245a43c69decb505963be1e39efefa5192d49644a00fe7ebf7ed4119ffd06adf85032b4dd2d96ab69acb35d2d909e355ca779a9ee72b1 0x11eeff10f22f0100ef121c83f44b788eeef2de2223f000d840384b788e80706f981278003bfe1fc40045e000ee97ff0f11178003acffe2001ff00077ffff10010f8003af48038440977017fe590497e001a90da0000003fe002000043e74decde229f38464604940000034893ffffc40087c0036ffcf1ff1ff00077fc37e203fe001b578a816f91f8003aa7fd68109278006e001de3e047e000ef2221e8204968007c01dfd30024b4003f57f000077c0037f4008003d68007ffff80003fe001b6000020011da001ffffe0000ff8006e9554e0db24f000772d55791312c000000008be000002045b11140df22ffffe10121f000dfffff10021bff400007e08addf5df4d0c11f0bc3fc1fdc021287ff84ffc15fde212ff056808885afdf00a7f82a4bbcc2de11f09f8003bafe10a40001fdffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_47 : Good 11 6 P 12 7 t7_47 := grow level8 b7_47

abbrev t7_48 : Nat := 0xf000f00030060006000700070
abbrev c7_48 := certify 6 P 12 7 t7_48 hosts8
def b7_48 := c7_48 87 0x63f87cbe3f3fc7d377b3c69654b4e5a52c99e2cef2f5f9fb7d76d1275be6ee658d3c996b49747ee3f8209904880240033faf6da37613d0a0c4012099de0f145922d216a0b2c77c3c73dfdf4a325a92d09644a22501fb50467ff0fd7f3f8356fcfe09340a06769badb2d56d35966b95aae96c84f0ef355a9ee72b9 0x3400bb488863de0000045e0b03ffc4b3c93e001bc4445e001b1c23de41c4be000eeff1000d78003acffe2001ff000777f1000cf8003bbc4383c887c17bc437c177843fc3c497c00000663c00000045e0c5ff9643a40000072c880000107800000cf2cb5da26477ce1190911f81b0f79f0e012781bbc41de069ff5a00641e001bffffe20043e001bdfe20033e001b7f87f88011f8006c2448010009ad000fefe9800d5a001f67fe9800fda001ffffe0000ff8006e000020010da001ffffe0000ff8006e4aaa705e92f81bbc41de069fcac322525ff0fd11121f000d93bbb80008e00001e0045e0000033cf13000022bff400007fed553c2e896021c0000451c0687456921843c1780003fbffc250e0109ff82bfbc425fe0ad01110b7f80027fe0afef1097f82a4bbcc2d680002b00007c0001fbffe1280003e0000f80a64299 (by decide +kernel)
theorem h7_48 : Good 11 6 P 12 7 t7_48 := grow level8 b7_48

abbrev t7_49 : Nat := 0x1c000f00430060006000300030
abbrev c7_49 := certify 6 P 12 7 t7_49 hosts8
def b7_49 := c7_49 71 0x70fc7d3e5f1dde4ef678b3c6bd7e7edf5de78ff9f3db443c27733c99fc0fdc5a02c720990488024001698b445942c81fb4b0a8233ff962cb0e37a41a9634ac03200500c391f4ed365eadcce559ba9d2ec5cad574b6427959aada6ca77b8ad4f6b9 0xe19e5bc6249e001b7e89678df82c6f096f0992f82f7886f82c87b44b3c8bc17bc437c17bf40b3c4c96376eeef107e818c3b48afcef110e669984b3c8afcef110e7d0310ef10dfa0000020ab100111125f059f5bc2639e001b1f60a25bc4be0bde21be0b3eb3c4c73c17bc437c166eb1323cf27bf370cc6ff40c8f7087c0036fcbe241bf059afbfff808e8414c378867d6f110e5a00000020982c4690e5343bc414ce21e0b780001480002100007e7ff84a000087777985bc0d07f84377c825e06ffe109403c10ff057f7884bfc1525de616e11009781bbc41de0695fc21580003e0000fdfff0940001080a64299 (by decide +kernel)
theorem h7_49 : Good 11 6 P 12 7 t7_49 := grow level8 b7_49

abbrev t7_50 : Nat := 0x7000700070000007000700070
abbrev c7_50 := certify 6 P 12 7 t7_50 hosts8
def b7_50 := c7_50 105 0xff48004011d60ebc7602b915e0af40ff0cbe9f8ff1f97d36fd7f3fcfebf6fbefee7f93ff9d54eae75d2b795c4aee48724291fca525272909c3ce1a707416a0bd06a78b3c69e4cb4a5a72d696c0b5c5a83cb1e50f1c83841b20c0e7a7433a2955caba55f25a92ec97a1ff8cfebf9ff9fd7f37f63aa15b886c43421720b0f145a423611a88c87fdff7feffbfefff8da6e56ab99acb35aad9 0xf009f0377f790af804f81bbffde435e013e06db67ff77793551faae1cfd57031991780000af8000006a54f9cd1bf05f0057dde01b190f800000cf800005b35fabd1be109f035dde219b10c3444344449a1c15e013dfc042b0e0af009efff010d4382bc02654faae1bf037804f7f790af81bc027bffde435e06f009fce6812311782f802bbf84457c17c015dffe111af05f00559fffc223fe0be00aeffe1119f05f00577f8445bc17c015f78fe000ff802ad07effdf319f0055a0fdfdf316f0055a0fccef1f00426aa9f556395f5560e884be00002be000001ad97e2f06fc17c0151777a08e84bc20002b6ff8000dd53ee7c6ad07f0055f77a04a847e000016b4000006ea9f73e35683f802baab02541ff0000019f00000b446f9ac1ce109f037aaac511c8a3504804d040001fde001280003fbfc02500007f008805bfc0025ffe012a0842699 (by decide +kernel)
theorem h7_50 : Good 11 6 P 12 7 t7_50 := grow level8 b7_50

abbrev t7_51 : Nat := 0xb000700070040003000700070
abbrev c7_51 := certify 6 P 12 7 t7_51 hosts8
def b7_51 := c7_51 103 0x70f8fcbe7f4e000ebc7604013afdb7fa3ac1610b3c59c3869c3de359b47c9f83b830e3ff9d755fcfc1a9e4cf1c83079fd67604f42d6bbeb2c7f73fc9d54eae82d4179e2cf1a7963ca20e106c55d2af92ec97a5812c19268a787073bd64cb2a5b02d71d0ce8a18b7bdcf5f346c2353effb1fcfcfebf7f63aa20b0f14bfefd6008925923ffff95aae66b38d66e95aba96cd36cb69 0x787fff8090f81b919a6c4a451554bbbc22aeef08d588fc0000570cf1e001ff000015c4d5abaac8fc0dbbbc324722f00001580f00000115a0001e03fe069688887e9135a0f48c65b71a4b7f7806c64315779f7911e7e019e1e47e00001680707880114791098010f80000ae19e5a003fe00002bcf12d2f122f000015bf4000007fffffc001fd653edac21f035556068a3fe00002b69e1ffe24360080003bfffe0000fc791088890f82f7ff88af82fffc3ffc48bc17bffc457c16fcffff11ff05efff88b782ffc3ff803f683f7ff4c5ad07e47c800108e1c152a7e560df80000af7fc4006a8bc13441fd2fffe0221f05b3ffffc47fc17fffffc01fb41f2e87dd5e4528bc134422fffff0007fae87dd5645d800000264b683ffffff803fe0b2117804cc4b387bc7fc4920708708012780000af8204201e47e00002b7ff8800011f80000adfa000003fe0000169a5e3e1fe4954fdac1afeab015521b00040007efffffff123a3514704d140001fdfe01280003e844442df7ff85378042507f8437bc42507f842844442d338002bffe01280c62499 (by decide +kernel)
theorem h7_51 : Good 11 6 P 12 7 t7_51 := grow level8 b7_51

abbrev t7_52 : Nat := 0xf000700070040007000700070
abbrev c7_52 := certify 6 P 12 7 t7_52 hosts8
def b7_52 := c7_52 105 0x1c3e3f2fa7dbebf3dfe90048003ac1d80ebc58d2c99654b5a5a72d29c1ce1a70f47fc661cafe7cec09e85a477d658fee7f93ff9d54eae75d416a0bd06a78b3c69e4cf2c7943c720e106c8302ab9574abe4b525d92f5e7f5fcd628b1859225112809345442a114f0b605ae2d41cf4e8674523611a88c8fdfdfde3f9fbfb1d507f5fc161e297fdfac4914489e4493ffff8da6e56ab99acb35aad9 0x4000000008bc17c015c8cd334622b41fa21568886f1891ff84f084f7f100aff84f084c00efff0892f804f81acfffef21ff009f03434443fbc89bc027c0d2dddddbc24baea5f7784345682a90fc000003848bc000057ffc4000087c0000565bc3fc7c8690040001fffff00007e911110f323f037084f7f808af81b8427ffe1fc22450e0af009efe021587057804df9ffc043f0e0af009eff010b4382bc027fe1fc001fb402fc0ddfd1216b402fc0dac6bd37e43e0be00abbbbc13662587057804ca9f55c37e06f009efef215f037804d538048c3f0e0af009fffff0007ed00bf0352e87d5a247e06b402e8bc12451ff037084e8403bb8449bffc4000087e08888f792780000afdbfe0003fe00002b6081080011f80000afdbfe0003fe00002b387e1fe3e4b54fb9f1ab41fc015555892a0fe00000000472350477dd1c0001fde001280003fbfc02500007f008805bfc0025ffe012a0842699 (by decide +kernel)
theorem h7_52 : Good 11 6 P 12 7 t7_52 := grow level8 b7_52

abbrev t7_53 : Nat := 0xd000b00070060005000300070
abbrev c7_53 := certify 6 P 12 7 t7_53 hosts8
def b7_53 := c7_53 102 0x387c7e5f4fc6ff476a4001e08b205a279fafcf5aa3c22009dbf5fcdc88a844b23251b685081e227a0f08ff27693ff9e04b1e5a14179ded06a7932ca969cb505963ca20c0ef88363fb9d9cb0e7bdbf3f05a7792c696c0f2c8383a2957c97a1912008dc5f7f7f7dd0caae4a37ed1b03f3fafe7efec7662c320b0ef058c3feffbfffe369ba9ace972ad5d8b66aacdb2b96e2e9 0x1fc21de40431110f332493c003c067c3c002d6eab88d1c93bc4005784438067c1e002dc1c22033e3c002b1678710f11f8f000af800b406afe10de2223f000f019f0f000b51446add924f0f0015f000f00d75ce6912b92f808700cf83c005bdb783783c97bc4005784438067c1e002dc1c22033e3c002b4789889791f71000af090680cf83c005b83448067cb40057f807804487bc4005784474067c3c002dc1a42033e5a002b67869800ff96800af068900cfe1ffbc03fde2002bc221c033c8108f9091f71000af7ffc406ad00000f1ff001e019f16800b6801780090f71000af7ffc406ad0000001ff000f019f0f000b7de3c2183fe001e033e1e0016ff8077f1917f70100cf08f780cdf08791810f800f00cf8b4005bef1d0e01feffe2019ef8800b5f79088890c10e1eec20e7778e802135d000111024f0f0015f000f00d467910f0792f69800af7ff8806bf8447b8487b880057bffe203568000000ff800780cf878005aff78f088126469e900ba487ff84fdbe21387f83e87c482d60800521ffe0a6f7104a10e085080905a01fe13b3804290fff09f7f084a01e0f80a62499 (by decide +kernel)
theorem h7_53 : Good 11 6 P 12 7 t7_53 := grow level8 b7_53

abbrev t7_54 : Nat := 0xf000b00070060005000700070
abbrev c7_54 := certify 6 P 12 7 t7_54 hosts8
def b7_54 := c7_54 103 0x70f97c7e9f8f9eff476a3c11e110008022c99694b4e5957afcfdbebac696b5f37222a115109644b43ff9e047844f43fb9fe4ece7695bf3ec946da416a0bcef277b3cb1e510708362ae957c9764bd1b89004b245a441a9e4cb505964181df1efefaab928cb1458c2d816b8e867457efee8d446c24d14f03f9f9fd7efec7664161de17fdfac49ffff4496369ba5aaea6b2d56cb35cae9 0x12eef10e022b41e0ba1e64692787800af4569aa990fa221da4447de2002b7e8007f8ff084f8747c5bf8437a3e3a40245e3c002b67871000ff8f000afff8710010f81bc778857c0de978707911da0000003f05d4bb268936e6f84d989600f010e023b41fc1da62d683c7f7900e892f87800ac2edfd11124f2d0015d101f00121f03770f10af81afd000e11ff16800b7de39e003fde2002b2204402243e0bde1e22be0b7e7fff88ff82f83bc45bc17fe1f0c01fb41fc1da62d683ffbc7bbcc8bbc43c564bc44c0087cb400579eb9e003d67c40063e844c0077cb40057ff0cf001fef10015affc44c008fcb40057ff0cf001fef10015c978888111782d9ffffe23fe0bfffffe00fda0f6000000211f82c00f0ec020b41e9545eebe23ef10015da55587aa937ff8788010ce00010f124f0f00159a2043fde49da6002bffe21a2243de2002b7e800000ff83c005bd1f1f10f23b40000007f000000001275553baac8ab8a4d0a8d243ffc27dc021287f83fbbc4250ff07f800805bffc0256222216f780029ffe01280a62499 (by decide +kernel)
theorem h7_54 : Good 11 6 P 12 7 t7_54 := grow level8 b7_54

abbrev t7_55 : Nat := 0xf000f00070060007000700070
abbrev c7_55 := certify 6 P 12 7 t7_55 hosts8
def b7_55 := c7_55 109 0x1c3e9f2f8f0008023fd3c7dbebf3ddccef67792c69654b265ad2d2969cf2678b3c6be7ebf3b911ca0e5453c2a115109644b425d1fdcff27ff67db689e84013c51690b2c77c77d28d06a82f41692f49764b541820d90707703b91de0b1458c2c916c0b5c5a83cb1e50f1c73d3a19d14aae55d2afbf7f7f7a3211a88d84a225012683f5fcfdfd9058df9fddbcb127fdfffe8a244f224b3bada6ed6abb9acb35aad9 0x23de0000045e013e06b844043448fc0d7fe87f08fc555323348ba674d11487c0d6f85cd11fde2224ff09e109efff100d7f84f084d9fffc403ffe13c213dffc4033fe13c213fe1ffc2243e013e06be8887f79137804f81bbffbc867c027c0d000f0f6911da0fd10adfde3fa2449e06b402effd0d111ffbc700007fc0000067fc400438864481038487c000003568000000fffff80003f8000800043fffe0000fd600a1a22476f85f81bfebfc5077c17c015ffffe000fdbe17e069120000421f037084f7ffc046bc0dc21367fff808ff81b8427bffc0467c0dc213f87fe000ff802ad07effdf319f0055a0f5f88000211f82fbc2bffffbf11ff0055a0f72aa9f9604be06f009d1d557923137807880010c383c0007b82227dde45fe1fa222437fe80000fffbc807bc8ae89000001278000006ad0000001ff0000019ffc4000008e35553aaf896d07f00557149a151a4ffff0940001fde001280003fbfc02500007f008805bfc0025ffe012a0842699 (by decide +kernel)
theorem h7_55 : Good 11 6 P 12 7 t7_55 := grow level8 b7_55

abbrev t7_56 : Nat := 0xf000f000f0070007000700070
abbrev c7_56 := certify 6 P 12 7 t7_56 hosts8
def b7_56 := c7_56 120 0xe1f8fa7cbe3c0da07506a7793bd9e4cb265952d6969cb4a58d3c69e2cee682f416a055f3f5f9fb7d7e7b911ca0e5473a39e1d08a785422a21550aac55c24d12809444b225a12e902481440d20b0ee07723bc1e28b1458c2c91690b605ae2d41658f2c7943c71df10708364182078e5673d3a19d14a8a5572ae957c9464b525d92f5fbfbfbfbe8a446423511b03f3fafe7f02276f2c49ff7fdfffd1a48c6461228913c892ced775b6ddadd773796ebb5eaf9 0x12eef000022f000df0055a0fe888806911f81bf8437bc00457c0dfc21bdff0011af037f086d9ffe0023fe06fe10deff00119f037f086f7c0045bc0dfc21bfde3da4443e00ab41f78c37c0d6f85fb4443784c9bc027c0ded20eb41fa215dfbc4433e013e06f69075a0fd10aeef110b7804f81bda41d683f442a3fbc7f44897c0d6805e8886f78008af81ad00bd110deff8008d781ad00bd110db3ffc0047fc0d6805e8886f7f8008cf81ad00bd110def8008b781ad00bd110dfbc700007fc0037c015683f7f7798cf8006f802ad07ef7798b78006f802ad07bef2000421f05f7855bfe1ffffe0000ff8003ad00bf05b70000784c9e0000000045e00002be000001ab404800008fc00002de000003368000000ff080000cf800005bfde40000453d554acde26b7c2fc0dbc61b683f802ab8a4d0a8d240001fdffe1280003fbc002500007f7f804a0000fd01110b7fff84bfc0025ffe012a0842699 (by decide +kernel)
theorem h7_56 : Good 11 6 P 12 7 t7_56 := grow level8 b7_56

abbrev t7_57 : Nat := 0xc000500020041006000100028
abbrev c7_57 := certify 6 P 12 7 t7_57 hosts8
def b7_57 := c7_57 61 0x3f3baede7abf1e3f8f1fabc2b1ad8f747522d00c38a083aa0a10778eb085c1d816983c88683e61e20dd85a228316409e879037a16a10dc7962cb1e39f3dda979fd7cfbdd7f31f5d7d2b257ddde7e493ff9f5f91 0xbff404ee87950c5ffa0276696980ddffa0272c91321abff404e8d12311bbff404f9a1e335123d076f45effc80866c0f3d17efd8028d443bbc18afd30419983c7631c7bd88337e27e2bf608a37c437fe4043327fd7f0dd7e9820ccbff3fc6bef30d4fc87ffc013b03cf45fffc013edd8228d7ff80273c2d3b1afff004faf410c67ffc013fdd0030221c0030001da3fb6003956ffa800fcf00b001c98c66ea2ea9f00461006f1cd185b604013c01117e7053004400173fd821682803e00064000cfbd00977ff885b0046000c833c029857ed86300450006ec42a94 (by decide +kernel)
theorem h7_57 : Good 11 6 P 12 7 t7_57 := grow level8 b7_57

abbrev t7_58 : Nat := 0xe000500020041006000500028
abbrev c7_58 := certify 6 P 12 7 t7_58 hosts8
def b7_58 := c7_58 61 0x18f8feaf3faf50418714189e814237a1e41c7abf8dee8d6c1faedf30dd89feef9e7905ac42b1d490b87581d816990d07882d18eb49741e42d2964d0dc78e2cb16a0f2cf9faebe9592f5deebf98925f6a5bb9ffcf91 0x6dbbbbbbbc9a8077d8c5df7de3ec474077ec629a8f8390868077d8c7fd7f88290d00efb18ffff6ffa114000000008a2dfffdf223b9087f0861351090210224a01df6319339e28ca4b80efe8bdebecfe520c01df431416206484380efe8bdebecfe520c01df431cc057ba4439a033041ec01df431415c06a84380efe8bffe7f10190e03bfa2f7ebf000c8280efd8c4fe8020290e03bfa2f02cfb10422a0167d8d77e8018cd9d032fd20d1ffe80291500b3ec6ab000c147607ffff63dfbfd0051e820167d8f7e001800ece2d1f06ff4f0ff009d104c000c80019db784168bff8298023401518032c33842d0c01bdf782168408029857ed86320066c84a94 (by decide +kernel)
theorem h7_58 : Good 11 6 P 12 7 t7_58 := grow level8 b7_58

abbrev t7_59 : Nat := 0xe000700020041006000700028
abbrev c7_59 := certify 6 P 12 7 t7_59 hosts8
def b7_59 := c7_59 71 0x6af1faf6b62821771f6ec2833779f30e0a11bd09e87582d31e38f265932d42088fdce3f8e090f747cc41a2001cff5ad61d790ac85c43407ebf9fc1b37e9767552d1879076078b2d2a1b8b2c79625012e901081a7cebf25ebbed4af798b26ee95a49ffcf91 0x438480307abc1b9dc6456a34241ac26ec6b8cc6fa2c223b1ff6ff6f30f740c83fb847a3f400c73a2c223b1fefe0020d59b1264f10f7e8018cda2bcc5348bbf400c675128a8ce9277ec0146bf8813fec8620fab051ff04ffb19b40000007e5599f88ca4de040ec1a88df178041e05ffa33dc6001ab91de1fe221c4700000000228780777911780fff06a237c658107817fe8cc8810810ee8fd0031c9a1f23602180000000114000000008b277776f91240000000024f03ffc19e7896002115ffa00003f002ffc01ea13e304b21eff00106ed8017fe1077e8018ce8140fff48bbfc0041bd8018000f5fffa0003f0002ffc1ea54fedff21efd00319dfd681a78937fffff8810e3ac7c13dd2c4104270001bdb78416900704e180361780138002e30066833482f00032600b833c029857ed86320066c84a94 (by decide +kernel)
theorem h7_59 : Good 11 6 P 12 7 t7_59 := grow level8 b7_59

abbrev t7_60 : Nat := 0x1c000700420041006000300028
abbrev c7_60 := certify 6 P 12 7 t7_60 hosts8
def b7_60 := c7_60 79 0x71f57e3c7eefaed6c5a079fd7afe7b7a1d78abc5903ac1bb0b4c5a225011b06be1e12a29e4cf1c5a825abdf0ac8223f71ee90b88243ce3f0d08344001f31f3cfb759d54b0e5550f207886f43b03c69e2cb1a55743720d8ac05963cb1e5101081a3ed4af764d7d3b259fd24ff71d8e57a399 0xefe20954fdb8376c9b4668198e41222821c47dff109d22c05ffa4767340cc7259612ead23f00f11d17c04839e01e23222821c3bdfc412ed302d19eff884f3ede7fdc45e01e23a2f809073c03c47e0be3dd845dfc412bfc40bff48fb340cc67fc4cbf3487b340cc6691332cd1fbffff4007f45c6221e45fff85f88fc73333598c9bbf8847c27fd835dff112ff86fc1048fbf8846282886651268cd0331ca921322221eff111f11fee0d77f888ce6cedde20d19a06639b34aaa1bc4be01e23dd681a8df80788db002ffc20efda8976a0160ccafe214a04f4fee21f00f11eeb40d46fc03c4760060003ddff112bff400007fc03c460005ff83ddfb512cd087819f13403c4bf3c8a6e97f03bd4d0c01b0bc009e600ca0d110b4000c80019ff7e216c00190678052000bfd97d85e400b87ef005e10066c42a94 (by decide +kernel)
theorem h7_60 : Good 11 6 P 12 7 t7_60 := grow level8 b7_60

abbrev t7_61 : Nat := 0xc000600030041006000300018
abbrev c7_61 := certify 6 P 12 7 t7_61 hosts8
def b7_61 := c7_61 70 0x1a20f182842831640ebc82635b2158fdc5a018707801408683762170eb080041216889e85a61d81e48ca41e214316a0f2886e41c1e38b2c8360fde67bf1f1f1f1f5fbdef7ebebebebff364ab73f6926c95f75532f3d6a7fd4cc67ed54cf9f2359 0x2a3b5e2dbbe47c33fd5c4a33532cbb1aed780a8d4bc33c5be7cd04388767cd0467907b78661b3e6835532cbb1aed780a8d4bc33c5be7388d808651dae17d9f34119a8ed78b6780978cf78878aff57128cc43bbc18abd33519c63b943197de4c33970e68bee0f910ccbc33c5bf6bc05488605ff8003d5a068003b532cbb01efcd00501db0004001da97fdd80f67eb3c51009b187650c4908888cc7c37c0371191111a8c88888d64444446a7b24024444d5476ac6322243e354f0af01a84247c86e123e443523e44233717d85acd53e600cc4019fd40416b40198022000b8de784e600bc0019fd744168800d8dff84f4015802283c442dd005e008caf6f0311803310066c42894 (by decide +kernel)
theorem h7_61 : Good 11 6 P 12 7 t7_61 := grow level8 b7_61

abbrev t7_62 : Nat := 0xe000600030041006000700018
abbrev c7_62 := certify 6 P 12 7 t7_62 hosts8
def b7_62 := c7_62 82 0x1d78a0c8fe3dfb861c80027a1e30d6c3b04121a2104c6ec3ac2bfaf7922d3215814085c3291574b2678e2d41e50b464b914321a0b4a4bb43720d8b2c83867cf7e31ff1f9f3f5ac7aef6ef070d2759558bfebba19634b5c8231d7a0d4b2adff7fe7c966da69b2d9abeccab53fea672996af9f2359 0xfbbbc3fc7fc4bff3c78961f85e00e555a88a5a47103af0073eefc4d40867fde0019057c4e9b5e4702ee11df22cf336b9948f1785d80e55780b2f10e31dca01c903311d1db7887406efcc90731f89c35803946311fe0fe5c39a0371bbbc8e8438c7728073e7388d808777086f6904988897790ca3b5c037b0003001ebffff4007ff6006003d27f9a08a43970e680dd8d2132b20e61d92039399dc6ea43970e680dc6909980ec005fff63fff9a00a3b00017fd8fc717ee08212f0f011f7d92e30eca01cba2f8095c8f1876500e7809f00e10cdd99a20ec18c3ae87a7377f6ff924df0aa80eed807807a92e3fba27a075e80dff7400c6b9ad12521fc63b9403975c4aa7643a075e80df80000003f1815c46824b10b2f0073eef4cd40869966580e759266a03f4da32c0724305bc6dda7cc019203ff7e805b00440017fffe12de803e18037fbf882d1bff09e802b0044001741fc216caf7b0311803310066c42894 (by decide +kernel)
theorem h7_62 : Good 11 6 P 12 7 t7_62 := grow level8 b7_62

abbrev t7_63 : Nat := 0xe000700030041006000700038
abbrev c7_63 := certify 6 P 12 7 t7_63 hosts8
def b7_63 := c7_63 98 0x31f04cd7baf1418d6c7ee47f8eeb080073f3f0ac30e42e13d0dd88242ae9e34f2855657faeb4c2861d821a0ef65933c720d8b508383c992ecb461932d2a1b8b2c74525d1655df1ff8dc34eaa9ff9d6b03c8823209a02c9d6f5afe074b1a7433c596b8f2c83525ab7fef778250164894470439d20207f081a24d3e7c966eb6cb697db966ab53fce53ad5a6e573359 0x4000000008affd00f01f938f73007ebf88100776bd94436c979a047c353777779c83a0fedc8e6a48888888a12040423d237c6680fea70ccd07a8444447c86a8fed58e426b809188a7f7777810560aa3fb647cd023e1af7f10f699172077700eff8000003f8ddd802443605f1200fcc7f73c37600803c3b78087e33ffd0ddf722cc1fd3439a9ce237422887f77839b0003001ebf013f19bd03ef047ef010fc67de7fd823d0f00ef1a93ddde4721943fab86ff6bc05488760060003d7ffe8000fc0005ff63f973ddde4229f782285e49fffe0000fc83400b7c89ba8fed48e5c88989910f3808b86bdcecef71fea3fb523922222223b5c049e335e01dfee43cc7fae47374e6892a92452fcac1c83dddbfe4115a068e3b6222241c43a9864e8de0000180ef340cb86ae32fca21f85679af0f5f80777b90f40feb91ca2f0051c7fa1fddc8e65ce68b2292c34facc1c9fdab053425953eab86e1f99a687c4dfffffe20437fbbb48109221fdde0e7dde01aa10c52fcac1cc713c85cfa5cc019203dfc0c870084fb7b442d1cff09c3006feff105a0000f8dff84e000b8002e83f842d3005e57dd818c3c1901ec42894 (by decide +kernel)
theorem h7_63 : Good 11 6 P 12 7 t7_63 := grow level8 b7_63

abbrev t7_64 : Nat := 0xe000e00030061006000700018
abbrev c7_64 := certify 6 P 12 7 t7_64 hosts8
def b7_64 := c7_64 98 0x1698f186ec2831de4b265a83c72158fdc85c41231fe34f436d1e48b584b9200a0010d08267af5ef126d12d193ac14028632921b906c4a325da0e0ef67432ca9574f167732d29634b2c5ae3be1e519ff9f1c7e7b5fbee7f7b4b3209bcfcf4b57bd558e7880b411a07506adffefaeef07282c915088d44a27dfbe8c680840d19b65a6b9733355a9ff53395cec6b2d9 0x1e0000033673540f483c00000353e61a60643e000001ab40000007effffd001f9a111111f25c7f744ffff3448c872edd139552677848e0fee0a7eef351908bc00000679ea9b7c3de00000334ab5678991c1fdc149ff78006418fee89ec003c08c8a0000efe107fd708a0ed79a3e88247b7c689f648398cedf1a275bdcee512280000000117800000cd788780a10c00fffec7bff7a00a3d0fef053ff7e07e3d223de4264397e689f7340cc6b2fcd1381648198f6df1a27d920e633b7c689d9f920e63fb7c689f7241cc6b6f8d13cff1b9073258df18292066318244b02aacc9509297e58a7c42444c48af00d13ed0ff319bc0344f4d3efa5c87e01c138bff073908fe01c13e8000180115ffffa003f608690f911f800000cdf9bf335f248fef897fff779090c3fbc4bffc00001fbc0344e0221ce5192777968aa4478fee89f73808c6b1fdd13a024dab052585f9829ffde7fa0ffe018277c10d210226ff560887c4900000e10228eb1cb4234910ff09f6f8085a41fe13fdde20b4000c80003e37fe13d00560088002fbcffe0c40c3c2700007ea42894 (by decide +kernel)
theorem h7_64 : Good 11 6 P 12 7 t7_64 := grow level8 b7_64

abbrev t7_65 : Nat := 0xe000700070041007000700038
abbrev c7_65 := certify 6 P 12 7 t7_65 hosts8
def b7_65 := c7_65 110 0x1fe90007583af20bd06a78d3c99e50f1c836418155caba4b525da3fc730e42b0ec09e885c434168c3265a54371658e8a70d3839fdceaaafe7f9fd75a62d6079050c81d3bd964cb1a74339ea0b4f165a82d71e5907059577d570aac4ba25a1f63ff1cffce7f5ffafe705878a23511917fdffbfef02881a3b91de094049a2a114f0b185922c51288a8872a3fff7ff70439d2044ede44f22496248a2d6db76b756ab373359 0x3c027bfc4057c027ffc3fc4087c027bfc4057c026fcfff101ff009eff880b7804dfc3fa003fe00aeff100b7802b70f8e117124a9f37c37164d199991c43fbbc1ceabd044521f00000b624fbca1cf0000e11d8fcd044521997def8d7f66819890d40060003f7ffe8000fc000bff07b40a9ddde45e013cd023e1af000015c33ac0147fc00005645faae1bf009b00401e1df009bc034f19f000015d5fe2000a49e00002b9a855e8df802b00000c077c0279a047c35e00002b711fd610ff802a177e6bc3de00002b63c0000a43fffe0000ff4fd073408bc026cff880c7804f9483977612c7fd5712312f43fbb91cbf5568a664954f9bf1afcbbc64521f000015e69f59239e013c8ce035722f00000b713fcd91cf0055178028e3fe00002bcd3eee473c0275ce68a32927804f7f880af804c34facc1cf009eff1015f009bfb3806a849e013ffdc0433550cac1af000015eff8008d717806a63fd0feee473f178088e450e111207513ffffff8810dfeeed20424f000015869f59839e013ffaabcd5092a9f73e355c52e8d72920000fef000940001f58e618620000fcaccac3101ec42894 (by decide +kernel)
theorem h7_65 : Good 11 6 P 12 7 t7_65 := grow level8 b7_65

def hosts7 : List Nat := [t7_0,t7_1,t7_2,t7_3,t7_4,t7_5,t7_6,t7_7,t7_8,t7_9,t7_10,t7_11,t7_12,t7_13,t7_14,t7_15,t7_16,t7_17,t7_18,t7_19,t7_20,t7_21,t7_22,t7_23,t7_24,t7_25,t7_26,t7_27,t7_28,t7_29,t7_30,t7_31,t7_32,t7_33,t7_34,t7_35,t7_36,t7_37,t7_38,t7_39,t7_40,t7_41,t7_42,t7_43,t7_44,t7_45,t7_46,t7_47,t7_48,t7_49,t7_50,t7_51,t7_52,t7_53,t7_54,t7_55,t7_56,t7_57,t7_58,t7_59,t7_60,t7_61,t7_62,t7_63,t7_64,t7_65]
theorem level7 : ∀ h∈hosts7, Good 11 6 P 12 7 h := by
  intro h hh
  simp only [hosts7,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h7_0
  · exact h7_1
  · exact h7_2
  · exact h7_3
  · exact h7_4
  · exact h7_5
  · exact h7_6
  · exact h7_7
  · exact h7_8
  · exact h7_9
  · exact h7_10
  · exact h7_11
  · exact h7_12
  · exact h7_13
  · exact h7_14
  · exact h7_15
  · exact h7_16
  · exact h7_17
  · exact h7_18
  · exact h7_19
  · exact h7_20
  · exact h7_21
  · exact h7_22
  · exact h7_23
  · exact h7_24
  · exact h7_25
  · exact h7_26
  · exact h7_27
  · exact h7_28
  · exact h7_29
  · exact h7_30
  · exact h7_31
  · exact h7_32
  · exact h7_33
  · exact h7_34
  · exact h7_35
  · exact h7_36
  · exact h7_37
  · exact h7_38
  · exact h7_39
  · exact h7_40
  · exact h7_41
  · exact h7_42
  · exact h7_43
  · exact h7_44
  · exact h7_45
  · exact h7_46
  · exact h7_47
  · exact h7_48
  · exact h7_49
  · exact h7_50
  · exact h7_51
  · exact h7_52
  · exact h7_53
  · exact h7_54
  · exact h7_55
  · exact h7_56
  · exact h7_57
  · exact h7_58
  · exact h7_59
  · exact h7_60
  · exact h7_61
  · exact h7_62
  · exact h7_63
  · exact h7_64
  · exact h7_65

abbrev t6_0 : Nat := 0x700000000002000200020
abbrev c6_0 := certify 6 P 12 6 t6_0 hosts7
def b6_0 := c6_0 32 0x83938b879b978fc3a3d3cbc7b3aba7e33b372f5b574f6b677399958d8985911f 0x80077088f7804f81bffc3bc877c17de15fffffe23be00023ffe1c223be013e06eef211f009f037ff88708ed8bcc009cf037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15edf209f81bff84256243c168c620499 (by decide +kernel)
theorem h6_0 : Good 11 6 P 12 6 t6_0 := grow level7 b6_0

abbrev t6_1 : Nat := 0xf00000020002000200020
abbrev c6_1 := certify 6 P 12 6 t6_1 hosts7
def b6_1 := c6_1 36 0x83a3938b87c3b3aba79b978fe3d3cbc73b372f5b574f6b6773b9b5ad99958da9a5b11f9d 0xfffe0111db4003fc027c0dfffe3c23b078e6910ff802ad07b70c3fc07b042fffbc0443d68007f804f81a49b9df29ff037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1095890f05a0000138a620499 (by decide +kernel)
theorem h6_1 : Good 11 6 P 12 6 t6_1 := grow level7 b6_1

abbrev t6_2 : Nat := 0x1f00200020002000200020
abbrev c6_2 := certify 6 P 12 6 t6_2 hosts7
def b6_2 := c6_2 36 0x83c3a3938b87e3d3cbc7b3aba79b978f3b372f5b574f6b6773b9b5add9d5cde9e5f11f9d 0x21dc00223d680009f8001fe013e06bff34c0c7ed000ff009f0379be427e00ab41f78c37c0d6f85d497bd13a0f037f82bbbc825e06ff057ef904bc0dffc212d11100b781bfc15dde412f037f82bf7c825e06ffe1095890f05a0000138a620499 (by decide +kernel)
theorem h6_2 : Good 11 6 P 12 6 t6_2 := grow level7 b6_2

abbrev t6_3 : Nat := 0x600010000002000200010
abbrev c6_3 := certify 6 P 12 6 t6_3 hosts7
def b6_3 := c6_3 22 0xc387c7d3cb978fd7cfe3a7e7736b5baf45b71f998991 0x1003b05200000003dff7fe283be013ff8609f804fffff880ef804ffdff8a0ec00ec14ffbff141da593abcda1f037f82b77c482d0000437ffc25661e416800004fc001dfe00e8a264099 (by decide +kernel)
theorem h6_3 : Good 11 6 P 12 6 t6_3 := grow level7 b6_3

abbrev t6_4 : Nat := 0x700010000002000200030
abbrev c6_4 := certify 6 P 12 6 t6_4 hosts7
def b6_4 := c6_4 30 0x87978fa7c3c7d3cbe3d7cfe78e12523e4a09b940274140736b5bc59189991f2f37 0x1ffffe203be01300000001efffff101d80000780f7ffff880ef804fffff880ee1e01e003fe00affff7900f5f1001ef2080077088f7804fff87880ec003c7bc7bffff84477c026b15b9ff3df777853c0dfe0adff120b7ff8027e06ff055080185bc001dfe00e8c264099 (by decide +kernel)
theorem h6_4 : Good 11 6 P 12 6 t6_4 := grow level7 b6_4

abbrev t6_5 : Nat := 0xe00010020002000200010
abbrev c6_5 := certify 6 P 12 6 t6_5 hosts7
def b6_5 := c6_5 32 0xc387c7e3d3cba7978fe7d7cf8e13724a47c94140274140736b5bd5cde51f2f3799a9b1 0x81c1829ff800083b43bf880083c001de013f00e09f8006f802bffff0101ff00077804c786081090c003843c7bc0037c015ffe1c223be01e23e00ad62ab00e7feeef0a781bfc15a002416ff057f0084b043c42de000eff007708804bc001dfe00e8a264099 (by decide +kernel)
theorem h6_5 : Good 11 6 P 12 6 t6_5 := grow level7 b6_5

abbrev t6_6 : Nat := 0xf00010020002000200030
abbrev c6_6 := certify 6 P 12 6 t6_6 hosts7
def b6_6 := c6_6 32 0x87c3c7a7978fe3d3cbe7d7cf8e13724a47ca013a250140736b5bd5cde5b1a9991f2f37 0x400038407a1dfe3e03d001f8060ff8003bc026ffbe0241ff000df0057fffde403fe001be00ade2021fc41fffc0223b68007f804e1e37e423fe00ab7c03e24cd78fd07ddde14f037f82b400482dfe0afe01097ff8027e06ff055080185bc001dfe00e8c264099 (by decide +kernel)
theorem h6_6 : Good 11 6 P 12 6 t6_6 := grow level7 b6_6

abbrev t6_7 : Nat := 0x300030000000000300030
abbrev c6_7 := certify 6 P 12 6 t6_7 hosts7
def b6_7 := c6_7 31 0x6187e5e3c7a7e78f97e9f1afb7cfd7ebedf3f5f7ef9ff9940b7454977857b89 0x87ff7831f5a006a3be0b0ffeb463c000057eb4011076d7bb7ff887c0036978568c78006cfacf15320f000def10015f000dd3c2b45fc17bc437c16ef010d476d000fa1ffcf1121a9ff5631480e249a9580005e000087fff84bb80042d00007f7ff84a0000f80a64299 (by decide +kernel)
theorem h6_7 : Good 11 6 P 12 6 t6_7 := grow level7 b6_7

abbrev t6_8 : Nat := 0x500030000002000100030
abbrev c6_8 := certify 6 P 12 6 t6_8 hosts7
def b6_8 := c6_8 33 0x8f57c3c7d3cbd7cfdbe3e71f8f8d425035c5f9fdf9d0ef3afccfd42274afbb49c5779591 0xf00f01580000000f7f87f880ec00000007bc03c057fc3fc4077c03c057fc3fc407601e01e03dfe1fe203babddddde43a1511df1e95fa6031fb501d11e95fc403167fc40073c03c056fc4fc4077853477c7657e980c7e9fd9837e01e02b4137e26c4309afcff9ef00000b7800014ffff04e000085900885bbfe10a40001ffffe1280a64299 (by decide +kernel)
theorem h6_8 : Good 11 6 P 12 6 t6_8 := grow level7 b6_8

abbrev t6_9 : Nat := 0x700030000002000300030
abbrev c6_9 := certify 6 P 12 6 t6_9 hosts7
def b6_9 := c6_9 47 0x8fc3cbc7cfd3e36b0d736f5faf9d0434c8f11f24e4a09c93a2bc7e7fcd3a3565fdf785deee23b49a9c47f41afca066e2e493c77957b99 0x80000078f7fffff88ef82c00000007bfffffc47600000003d00f00f01ef0361c21be43fe0b87f78f08ff81bcc81b7a3dfffffe23b7eb3c8d083c0dffffde43be0b00000e11ef035eefce11cffff10f1dffffff11df32075e0f670014c6a980000076cff8800e60020000edcbf9e003fa004001affff0006ed0881f8904003b8447a00001ef1ffb7f4446f048040077edff001b8ce8e67cf7f10f05aee000a7ff804a8bfc82d2c0002b00007f7ff84a0000f80a64299 (by decide +kernel)
theorem h6_9 : Good 11 6 P 12 6 t6_9 := grow level7 b6_9

abbrev t6_10 : Nat := 0xc00030020002000100010
abbrev c6_10 := certify 6 P 12 6 t6_10 hosts7
def b6_10 := c6_10 40 0xc3e3d3cbc7ebe7dbd7738ff3cf8f91e1d43849d13925049c768eb1c83883f4e8501284fa6d793cd9d5e9e577b17b 0x40f0000020f000df09678b782f0e0df0320f0377883bc0d500fbeb882567988c55918898ef84bb45afbd7f78087c16567910c78006fed44b3c7bc17bc437c16567898c782f7886f82d2cffff890df35a4393f1de209ef10f05ad0000a400010dfff09626f185b844025e06ef107781bbfe10a40001fdffe1280c64299 (by decide +kernel)
theorem h6_10 : Good 11 6 P 12 6 t6_10 := grow level7 b6_10

abbrev t6_11 : Nat := 0xd00030020002000100030
abbrev c6_11 := certify 6 P 12 6 t6_11 hosts7
def b6_11 := c6_11 49 0x1878f971fc7a79ee21d673ebf5edf9bbc8f91e27249c9faf9d128128274754e19db392efdf728ee23b4e29347f41afca066f4ec93cd5e5777bb1 0xffff1001d80000000f43fc43bc3fef1de221ef000d887096f0f5c21be243fe000e877f88787fc001dfffc3c43be000ebe01e0204140bfef073a1110121fffe00890f7fff8800ef8006deecf0f1cf000dac1407807fc00369f5c0403de001ba5ff10f1ef000dffff8788f78006e8010006ad000ffff00006fc0037d0898f810400383c47bc003676e7900e58918700efdbbc60378ce86e7cfc348782f7ef8053fc1545de616e11f0978003bbfe10a7fff84a0000f80a64299 (by decide +kernel)
theorem h6_11 : Good 11 6 P 12 6 t6_11 := grow level7 b6_11

abbrev t6_12 : Nat := 0xf00030020002000300030
abbrev c6_12 := certify 6 P 12 6 t6_12 hosts7
def b6_12 := c6_12 52 0x47e1e5e3e7f1e9b8e724ec9db75f3edeba3ef3704f0a3c47c9d13925049c9faf4a09d1d838cefdf728ee23b4e29347f41afca066f2eaf4ec93c77b57bb9 0x7fff8800ec3c03c007bc16ffff1001f800000007fc003678f78f090781bbc41de068eff0f10f781bbc41de06dcc7df7a413a008833ec5ff5a3b68000007341a04483d683c0f3efc120f0377883bc0d3eb400c73c0036ffff10f1ff000de97fc4007fc00374008003568007fff800037e001ba8448f8083fff804476d000f8fbb3c447f40bc40076fd00001b833a399f410d21e0bff80027fe0afef1097f82a8bbcc2d2c0002b00007f7ff84a0000f80a64299 (by decide +kernel)
theorem h6_12 : Good 11 6 P 12 6 t6_12 := grow level7 b6_12

abbrev t6_13 : Nat := 0x1c00230020002000100010
abbrev c6_13 := certify 6 P 12 6 t6_13 hosts7
def b6_13 := c6_13 48 0x61f1e9e5e3f5f3edebb9c7f9e7c7c8f0ea1c24e89c92824e3b4758e41c44766e538a4d37e6ed419c13284e8501284fe6d793cd9d5e9e577f17b 0x5fe1cf2220f000df096f0b782dfe1de1320f05ef10df058403ffbc21b3bc4431f4c439e3b673cc4622ad9078087c16567910c78006fed44b3c7bc17bc437c16567898c782f7886f82dfda896f10f5da282ff8827d83be000e977e2631e0bf6a619e3b2b788862d000000e5f35a4393f1de209ef10f05ad0000a400010dfff09626f185b844025e06ef107781bbfe10a40001fdffe1280c64299 (by decide +kernel)
theorem h6_13 : Good 11 6 P 12 6 t6_13 := grow level7 b6_13

abbrev t6_14 : Nat := 0x700070000003000300030
abbrev c6_14 := certify 6 P 12 6 t6_14 hosts7
def b6_14 := c6_14 59 0x30f4f2f1f8f6f5f3e4849c940d31ac35cf3ebe7574ad9550fafcfefc8a91d269a334a6ad3da7d506764ed9e13c8788ee27e508a19f7efdec59913263f910d127a3b07fbfffcdd5d9 0x3ffffbc877c027c0dffffde43b47bc7bc083c0d6f85f843784c7bc027c0ddfde42be013e06a3bffde441e013e068e640caf21f037804c59be0242080000f78f780000adf8a0000ef0868090ef81b8427bfc0457c0dc213ff0ff011ef037084f7f808af81b8427bffe0235e06e109ffff0006edf0bf0377fffe283fe0bef0affff0006ed00bf034e7ff88190e8888000efbc0005afe200001ff00000b5a0000037e00002bef110001ef02b86a6ffc0025ffe012a0842699 (by decide +kernel)
theorem h6_14 : Good 11 6 P 12 6 t6_14 := grow level7 b6_14

abbrev t6_15 : Nat := 0xb00070020001000300030
abbrev c6_15 := certify 6 P 12 6 t6_15 hosts7
def b6_15 := c6_15 59 0x61e5e3f1e9e7c906e0e91d04a0939d7cfb7afe6b824d39e915239b536e6f9f9ed3e9c7392790f128450c260942833c2efdf9f8e53efdd913263f910da27a38c7fbfffd5d9cde5e9 0x1fffffe23be0b077fff88ff83c005a870896f105c21da443fde2002be000f01af0378ef10af81bfe1c3c43de06f1de215f037fc383c87a79903b2c867d88789904ad30018fd897090f781bb878857c0de000e11af2d0015e01e0111df05ef0f115f05effff88d782fffff8037683fffff8087bbc40056bd83bc476cf8800c5089800cf96800afe19e0037de2002b7e222223be0bffffe00dda0f3bffde0843c113fef1ef61800b7f10e088ef788005ba0200035e1e002b7f878800fcf0ab8267bffc0256222216f780029ffe01280a62499 (by decide +kernel)
theorem h6_15 : Good 11 6 P 12 6 t6_15 := grow level7 b6_15

abbrev t6_16 : Nat := 0xf00070020003000300030
abbrev c6_16 := certify 6 P 12 6 t6_16 hosts7
def b6_16 := c6_16 59 0xc3d3cbc7e3921272506debe7b8271ce49e13b6765e7d7cebc1762e091523a4d4fa50761bee51be38071941a7d4f6790f11dc4fca11433efdfbd8b32264d220fe7a5fb7a7fffcdd5d9 0x21dffc403de00af05fffff880f5e201be43fe00ab41e1ef0de31ff035be17f0fef098ff804f81bbffde435e013e06fffff011df005782e73205df90f81bc026fad02151fb41e1a21d7bb3c0073ffff8447698007bc7740800035ffe0000de88040487bc0dc213c9f800336f85f81bec001067c0dc213fffe000ddbe17e06affffc507fc17de15fffe000dda017e06aa1120f221bbb40446f444400076eef0001be9800000f74040006b00000001f8f02b86a7ffc0025ffe012a0842699 (by decide +kernel)
theorem h6_16 : Good 11 6 P 12 6 t6_16 := grow level7 b6_16

abbrev t6_17 : Nat := 0xf000f0030003000300030
abbrev c6_17 := certify 6 P 12 6 t6_17 hosts7
def b6_17 := c6_17 63 0xc3e3d3cbc798d34a6b4f69f5419c138e724ec9db3c2f3ebe7dbd7cf640c51882f05d8b82604c49a13d1be380718ec1e43c4770e526c508a193f3efdfbf7d79316644c98fe5f37a7fbfffddedf5f9 0x8f769800f5a001fe013e06bc21be0641e00ab41fbc41de0be00aede2215f0055a0fde20ef05f005477f3c887bc027c0ded20eb41fa2152e63cb0f22e8855a0fed20ef037804df5a042a3f683c3443bc0037b800856d078688778006f7f80086ad078688778006fff800037fef0ef05d020dc0001121df035be17a041bffe0000df8006f802ad07fc0021e221e1100001df000015f000000d780000affc400007b1df4716d07fff84bfc0025ffe012a0842699 (by decide +kernel)
theorem h6_17 : Good 11 6 P 12 6 t6_17 := grow level7 b6_17

abbrev t6_18 : Nat := 0x400020001002000100008
abbrev c6_18 := certify 6 P 12 6 t6_18 hosts7
def b6_18 := c6_18 29 0x1f3b57738fe3abc73f775f7be7ebafcf9fbbf3d7fbdf25f7bf49ef7f91 0x17fe87f7da88c203627bec2516a086d8b600900af7f104a7d5ca27c457fe809ec0484affd0fb873c45fc01e25442222ba03112f08688b5ffa1f7fe809e00908e03c0bf850e008c0019ff98216c011000321b8013c0110005e82a4098 (by decide +kernel)
theorem h6_18 : Good 11 6 P 12 6 t6_18 := grow level7 b6_18

abbrev t6_19 : Nat := 0x500020001002000100028
abbrev c6_19 := certify 6 P 12 6 t6_19 hosts7
def b6_19 := c6_19 41 0x18f1f9e3eaf57c73faf5fcea11de548820d0104554698bfd75b21a3ac4e87eef77e75e1dc77efbc8f7bf49fba57f95 0x17fe809ffe80180edd7bbbbbc8affd0139a1e56317fe809f5df9130edffa0273478ac62ffd01385779278f5ffa02709fd014422fff004ec1e3d17fff004ff3f880c7701dfd17eff00106e80efd8c5de01a28efff8027e079e0bfff80272ab809472ffd013ba1e54317fe809d59010a8ec00efc18bfff4006eaf4d1066085f7835817f6d814380220006586f085b30064433842f0005e82a4098 (by decide +kernel)
theorem h6_19 : Good 11 6 P 12 6 t6_19 := grow level7 b6_19

abbrev t6_20 : Nat := 0x700020001002000300028
abbrev c6_20 := certify 6 P 12 6 t6_20 hosts7
def b6_20 := c6_20 51 0x11f8f579f5fc777ae8207e7da6274e7eb508d61dc77bc28211e21a49ca91382aa4e4ad9413cda32723f5f764edabc508bfdf790f12564d0fba5f7c97f9d 0x80000000f780788c3bcffb87a7f5f790e4bd887af08a09e11411feff884e97cffb876ce68198e4003c03c7a988fef877c03c467eff700e780788cf08a08cf7f104b4c240183dfff6ff8dec00c006a67f4051087bf8847ffc3c7c77bfc447ffe201e3ddfe223ffe221c3bdfc423ffe1e3e3bdfe22354076ac735be22c03d67da89f78008037e01e23c502ffc1eefda895710278cf7fc44afd00001bf00f118017fe0d77ed44bd870997904003b8447a2d85ad5d06600c866004e30067077c82f0005e82a4098 (by decide +kernel)
theorem h6_20 : Good 11 6 P 12 6 t6_20 := grow level7 b6_20

abbrev t6_21 : Nat := 0x600030001002000300018
abbrev c6_21 := certify 6 P 12 6 t6_21 hosts7
def b6_21 := c6_21 50 0x31e3f3e74358afd78f03fc7272724ff39ac76952104554698bfd75b13a140780ee2bc508efdf789431ecffce71314718ada83322bff7fb65b57f99cd 0x14c3b2c63eb3c4d477000f00f1ff837845ebef3ff1ba175e08d6de819ad90ebbbbbc83f4c3b2c62ac4c4c877da43c2dee76f30de30eca18aaf40d507e51dae17fdae2521d9476b85ff6b89487750dbd17eaf40d46f18ee50c5d681a28ec40ebc18b580060392f0cf16a410f011dac00351981fffd8d53ff3406aaf4cd466085f9635f80060337e07ffa04377d701a8fe40eba18aeb7c9187f1fec017e079f0b63fba27faed2251ea43bb6315571128dd51dab18d25e9800a1cc019fdfc4168e7f84e000bb11110b6a482098 (by decide +kernel)
theorem h6_21 : Good 11 6 P 12 6 t6_21 := grow level7 b6_21

abbrev t6_22 : Nat := 0x700030001002000300038
abbrev c6_22 := certify 6 P 12 6 t6_22 hosts7
def b6_22 := c6_22 58 0x18f1f9f3a1ac6bd7c78939392a42081fe3aa8d327f9eb6274724eda843c4a18bfd75e1dc6ff7b267852c9a34d6764f22712b63ff3a0cc8bdefd8a38c958a9268310fbe5b57f9dcd 0x17bbbbbc7200000003d50900900fc31dcc18bf87f406eacc1441b9b22221b21bfc61bc441de21e16eedff051d881d78312ab809473187650c55701230ed30ecb18937c04a398c3b286355c048c3d103b2c63f95e4863d28ed70be000180cdffffa037fb00301aeffd0041dc61d9431b9e11461ec5e194314e6f9b0de31dca18ce89188d4bc33c5ae7f405108741dbd17fcbe1441d881d78312c0000073619c26a3d44b76c639cd1251bc81d7431badf2461ea43bb6317fffe80dcdf0aa8cf10fff007b81e7c2d3f6207e243102fb063ef388947690eed8c455e97d0a0cc019fdfc4168e7f84e000bb11110b6a482098 (by decide +kernel)
theorem h6_22 : Good 11 6 P 12 6 t6_22 := grow level7 b6_22

abbrev t6_23 : Nat := 0xa00030021000000300018
abbrev c6_23 := certify 6 P 12 6 t6_23 hosts7
def b6_23 := c6_23 46 0x2f6be3c78f6fafebcfe7ef8f15211639c239552723a06e13a24e56c4a0f00a03c4af1431ca5083f7bf3d79ffb65dfa57fa9bf4df7c9 0x143fac52e1fd0178d0090b6840845be84804877cbff456e01d13ee0020b483e885b2f88d00769c285bf8457e0442b27fd70bd681a0acbff3c5bef4c13c770fed13ed8028b50bf2c5bb400c57fb0501e1fbf0221593feb85eb40d0565ff9e2dfbbe0823b80600033477ec062adf0501b9e1f60313f6000a0434bf2c53e1fc02d850088bd08098ad058f1bea8a10037faf8c2d8003239fe138002ec7c042d000331bdfc0c41006ea42894 (by decide +kernel)
theorem h6_23 : Good 11 6 P 12 6 t6_23 := grow level7 b6_23

abbrev t6_24 : Nat := 0xe00030021002000300018
abbrev c6_24 := certify 6 P 12 6 t6_24 hosts7
def b6_24 := c6_24 57 0x31f8e3f9f3e7457f5eba74768e3bbddc5488f1552724ff9d6c938941e0392645bfee8f9d7314280ec9c1578a10e51e250c965388fdee6b506bffb718bb2564d0e5b57fb9cdd9 0x10f000001e83fb829ff7c0483b07f7053e1820423d7bafbc8720fee0a7285f790ed598198cd0feb14b4af0151dd801800d5fffa00375622223e438fee89ffe68918ee5f9a27a75df8a0fd1fdb14dfe00220f63fba273ef000c720fee0a7437e4863f97e689cdcbe151ca3fb6296801fe23b5a0682b2ffcf16b3a605a3948180283b42fcb16ac00351981fffd8d7ef40146a085f9635f8006033942022244310df12fb6f8506e97e58a60600a10ec3fbc4bedbf041ba5f9629716b7ccc831fdd139fae12222180078078f45b08bffa0fefe20b473fc270005d888885b1d1fc0c6a42894 (by decide +kernel)
theorem h6_24 : Good 11 6 P 12 6 t6_24 := grow level7 b6_24

abbrev t6_25 : Nat := 0x600060001003000300008
abbrev c6_25 := certify 6 P 12 6 t6_25 hosts7
def b6_25 := c6_25 57 0x13e282490938ed1e034c6b13f1dc3c4a103e778fc6bef73f779fafd7e75203456caa90d0d6578dffb3fe79e5229d734663cc495b2aa9ecec9913167fbfeff7ff6d75adb5d9 0x7802ae1d0ff00577388c5bc01570e87f802bf87f88077c00002d6800000df80000ae178677190dffa1f966698bdffa1f3776d90482f0d0fed0f315bc343f4cbc317f009bc343fc026af2c510c861fde00c7d681a80ef804c3fad018f000015fad04401dbff00046fffc0fffbc7bc87e1fde00c7ccdc4442081d821dbf141681d8213bbf416f0057c381fe00afcdc2341df00000b4fefc05bc0155e01180df80000ae9f5a02fe013fde01a80fd1605e06d0ffff84bbc0042dfffe12c10f20b6a842098 (by decide +kernel)
theorem h6_25 : Good 11 6 P 12 6 t6_25 := grow level7 b6_25

abbrev t6_26 : Nat := 0x700060001003000300028
abbrev c6_26 := certify 6 P 12 6 t6_26 hosts7
def b6_26 := c6_26 58 0xc76b0d335f3e4849c9f1411db3c2a10f11dc4fce31f9fe7508d197e1a5dd48ad9553afcebc3b2df790ad95532262ddfee939c97d9fcc49a122a794f6bf760c818a3fffcbeadb5d9 0x3a03c43e3de013ab21321af009f0867898f78f788fffff100ef802a03bfc403de00ad4fd0019fd80900d7802afffd001bdec61bb6410273c8948200001e03dac657ba3b4e81980dd18790f8ed9fa00637a2040003b03bfff072fc403d077ffffc4077c026297d660e7804dd681aa0ecbffff06b9fa00835002ffc1af1486f487fc015000778f8ff804dfffa0037e00a9a00002441ffffe203b8000768dff37c66c3fd11101e1ee109ef0111bffffc407e00001e03d7e80000dda41fe203f3fce016f0055780280370000000082e8888f79055cf8a1ea0ffff097821de18a842695 (by decide +kernel)
theorem h6_26 : Good 11 6 P 12 6 t6_26 := grow level7 b6_26

abbrev t6_27 : Nat := 0x700070001003000300038
abbrev c6_27 := certify 6 P 12 6 t6_27 hosts7
def b6_27 := c6_27 63 0x31f3f5e4849c698d627d50676cf09e23b89f9422a471d6caa9cf229a30fafcfd78df64d359c94f6764f22862b6555d7e6c898b77fbaf0fb3f989341c038c9e8ec1fefffd9031497cde952310edf5dd 0x2bddddde3de013ffffe203be013dfe202be013d0180180ff802bbfc402de00ab3ff8806fc0157ffe800df804ea11112f20887f77839778066c3be01310fef687399a28803de00002b3cedde61e80000000f780000af3c4c0007affd0001b8017fe0d684388887bc00005605fff835e000016b4000006fc0000570d4334477c027ffedff1bf009b00040847fc026fffd001bf0054e87800910de1fe1a37fd5719b0fda22221c3fc213dfe3e2bc2137f8f7088ff800005ad000001bf000015bfc400007f50ff38077c0153f9a265e43ef00016946fb05e01e00003d157288ba83fc0025bfff30bea842098 (by decide +kernel)
theorem h6_27 : Good 11 6 P 12 6 t6_27 := grow level7 b6_27

abbrev t6_28 : Nat := 0xe00070021003000300018
abbrev c6_28 := certify 6 P 12 6 t6_28 hosts7
def b6_28 := c6_28 61 0x71e3f3c9c920f01da79f5ebe7cfaa0ce09c73c47714227e7bf7b16645522b65547b9f914eb8a02509ececabc394a19359c97defaec5c0c818a2f03f9893427a380718df1fefffe5f37aedf5d9 0x3c5ffa2d314fbbf1ecd0f3301df009b39e2631e01342204233e013e5e1a2be013700ff880ff8f788eef0a0aff8f78af4038446bffc7bc66000de11bffef1f19c0011111df009bfff4006fc0152c4408b883ffffc4077c0261800786107bb77986b6287ff83dde0020bdb02ffc1ced00315a0540ed1def00105f606000357fe8000dc00bff06aa10f1311fef00115bc43ff06fb001057692a5e7107802bb9c462de00ae0023dfc4194df1998ffa225e3a3fe00a877f896e8110af084ff7808ada0000037e7ff82bff0c0041eed113f0d21f60f90b5590be1aa0ff00094defef0cea42894 (by decide +kernel)
theorem h6_28 : Good 11 6 P 12 6 t6_28 := grow level7 b6_28

abbrev t6_29 : Nat := 0x600050003003000280018
abbrev c6_29 := certify 6 P 12 6 t6_29 hosts7
def b6_29 := c6_29 57 0x5509e1552803b4780a01a6140359242185749f8f1286578770f79f6e3fc67ebf3fcfd7e730190380a9d3b9d72aa49442ab94fa764c59c74d67fbfdff7effbff6d75adb9d5d9 0xef1011e110e15f07809707088af8f008cd2bb45bc780478384457c1e025c221c2bde2023f59e62a3bde20232ffc001ae682000d783c04a02362035fe665963b3eb80862947bc578d068199066599a2fb333511083c3c047c003c2d2a5570bf80078af87804b99a06c03d0dc0416ea15f0b7fc0d2222086f8f8b77ff10acd37305bb88047bffe22df79ca623bdf1012e0ef2158cfb2c5fbe2025dffc42b4df1218dfbc4385bc3c04654aae17e0f1f15ff0ff159f39a66c41e2c0bc0da2877f84fb83c82d0eff053b83c82d0eff09e08a4298 (by decide +kernel)
theorem h6_29 : Good 11 6 P 12 6 t6_29 := grow level7 b6_29

abbrev t6_30 : Nat := 0x700050003003000280038
abbrev c6_30 := certify 6 P 12 6 t6_30 hosts7
def b6_30 := c6_30 59 0x500d32aa500aa13c2df3e1849076cf0993392af1431e23b8ae93f26b3b27903fc7cf3f300fd7fafcd90380a9d3b95524aae53e98b38ebfdfeff7760bc1ffeffe684c4620df25f2daadd5 0x1e3c02349277063c3c025977e68a3bde20237e80078df87804aef1df01bef1011a2f11201df1e011892b785fc1e025ab22221a95e2029f6224033e3c0237f86f80df78808e8444c3c7b32ccd17f0000006f07d681290621dda18e010ef21dce699a0d784444343f0eeef7b0ff87808e23bda18f0f011b33b7d547fa857c2dfc0d2221eee2011827d7831df1012fbbf3151def1011a25d9631de20235571128df83c04a9256d8c78f008ccccd34520c8ef745e9dc4231bc65994313e734cd882344083fc87bc7c4723dbd17ef101187e5f20a11440bec18ab16fc29410fef00be2a84098 (by decide +kernel)
theorem h6_30 : Good 11 6 P 12 6 t6_30 := grow level7 b6_30

abbrev t6_31 : Nat := 0x700070003003000380038
abbrev c6_31 := certify 6 P 12 6 t6_31 hosts7
def b6_31 := c6_31 63 0x550aa99f241a65789f8c99915067855d1dc4f69f4ec9db3c8789432844d29ace39c90ff1f3f5afcfd4e5555c98b6ff7cc4980e01be1ff9b209e8ec1782ec7fbff7fbff9a0e318a31097cde96f2daeddd 0x782dffa3c037778e800df80000adf8a0780ee7c3982f97bcaa33e0b54767063c0000569be2341bd077305e777895477c17bffe22de0b67fff88df82f7ff88af82de1ffa037e06effe215f037df0ff0320aa1d5631e001e023be06aae24519f000015e0108ff8f665b7a2ff99a26a3b103af062bbc1441b88777831dcd04f41eb411dff4c2b682239dbdec3d5476ac63cdddf641ffef81800f7800005a51dae17f03555c46837e00002b18767063c17faae2461ffd1111ef21f00001590b3345fc161f99a64845ef00016946f385fc0d55ae88ba820ece30c62a84098 (by decide +kernel)
theorem h6_31 : Good 11 6 P 12 6 t6_31 := grow level7 b6_31

abbrev t6_32 : Nat := 0x700070007003800380038
abbrev c6_32 := certify 6 P 12 6 t6_32 hosts7
def b6_32 := c6_32 64 0xac559ab94f69f5419d93b6784f21e23b8a194227e578ae95a2634d29ace09c739262cc89930ff19fafcff3f5f9d609e8ec1782ec5c0ff7fbfdfeff7ff342624c0718e01be320628c425f37a61cba96f2dafd 0x782f802bb84447c17c015dfe1116f05f00559ffc2237e0be00aefe1115f05f005778444bc17c015778e800df804f81bbfbc857c027c0ddef212f009f034677900190c43bbc18fbbc6331df00011f00000b4a939a2fe0be00ab3334d8c7fc00047c00002d43caf16f037804d77848637e00002be00012cd6af45f8427c0dfbbc3361ee221c0f1d942196823bec145650865a08ed82894a10cb4115f6f087291fbc0005bc0004642aed17e109f035567c230a0a8620499 (by decide +kernel)
theorem h6_32 : Good 11 6 P 12 6 t6_32 := grow level7 b6_32

def hosts6 : List Nat := [t6_0,t6_1,t6_2,t6_3,t6_4,t6_5,t6_6,t6_7,t6_8,t6_9,t6_10,t6_11,t6_12,t6_13,t6_14,t6_15,t6_16,t6_17,t6_18,t6_19,t6_20,t6_21,t6_22,t6_23,t6_24,t6_25,t6_26,t6_27,t6_28,t6_29,t6_30,t6_31,t6_32]
theorem level6 : ∀ h∈hosts6, Good 11 6 P 12 6 h := by
  intro h hh
  simp only [hosts6,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h6_0
  · exact h6_1
  · exact h6_2
  · exact h6_3
  · exact h6_4
  · exact h6_5
  · exact h6_6
  · exact h6_7
  · exact h6_8
  · exact h6_9
  · exact h6_10
  · exact h6_11
  · exact h6_12
  · exact h6_13
  · exact h6_14
  · exact h6_15
  · exact h6_16
  · exact h6_17
  · exact h6_18
  · exact h6_19
  · exact h6_20
  · exact h6_21
  · exact h6_22
  · exact h6_23
  · exact h6_24
  · exact h6_25
  · exact h6_26
  · exact h6_27
  · exact h6_28
  · exact h6_29
  · exact h6_30
  · exact h6_31
  · exact h6_32

abbrev t5_0 : Nat := 0x0
abbrev c5_0 := certify 6 P 12 5 t5_0 hosts6
def b5_0 := c5_0 26 0xc3464c58776dd7dbaf3f5e7e67f1d3971d9ab4e6cb8f 0x3fc000467c0002568007f8017e0b53582733e06ff05777904bc0dfe0afdf209781bff84258243c16dc840a5ed000ff002fc0dcd2212b402fc17ce10ff037084d1024318 (by decide +kernel)
theorem h5_0 : Good 11 6 P 12 5 t5_0 := grow level6 b5_0

abbrev t5_1 : Nat := 0x10000000000000010
abbrev c5_1 := certify 6 P 12 5 t5_1 hosts6
def b5_1 := c5_1 26 0x861e3e3a72d3971f9ebcf8b10642c281cf5db3ebdbcd238d4 0x1fffe09fff7900cfe007a0cf8003bc027e10c13f00077804fff0100cf8006f802bf400c06601c0023568007f801753584533f777853c0dfe0ab10030b78003bfc01dc719f4bda017e7807d1034218 (by decide +kernel)
theorem h5_1 : Good 11 6 P 12 5 t5_1 := grow level6 b5_1

abbrev t5_2 : Nat := 0x30000000000100010
abbrev c5_2 := certify 6 P 12 5 t5_2 hosts6
def b5_2 := c5_2 31 0xf872e3cfc74f5e7b75f9ac1591c8c351a07d7efbf362ccea04f3bfb9d3f 0x400003c6a001de235e0bffe1e23300000f1af000dfff0f119f05ef10df05fff0f1198208668d782fffbfc86bc0dde20ef034ad00318f000dc0040f19b4003fc788386601c0023568007d4f6e14cf800005bc0000a7fff84af634097b000045e5430117 (by decide +kernel)
theorem h5_2 : Good 11 6 P 12 5 t5_2 := grow level6 b5_2

abbrev t5_3 : Nat := 0x70000001000100010
abbrev c5_3 := certify 6 P 12 5 t5_3 hosts6
def b5_3 := c5_3 32 0x21d3971f1b11a0d4b75e7f3d79d84be671fbf3a974abdf7df309e502eca1fff 0x7fff088cf804f81a0001c235fffc22331df0ef0341e19e637e06b7c2fffbc4435e00af05bd43b3c6fc1740836569800c601f8f8cfa66f90cdbe17e06b000415f037084fff8002f6f85f81b6420403500e0011ae80008b7808000cc5310218 (by decide +kernel)
theorem h5_3 : Good 11 6 P 12 5 t5_3 := grow level6 b5_3

abbrev t5_4 : Nat := 0xf0010001000100010
abbrev c5_4 := certify 6 P 12 5 t5_4 hosts6
def b5_4 := c5_4 32 0x878e9cb8efa8342a752a9773d79edd79f287c3d209efbefbf0c9e50261f5fff 0x8770088d5a001fe013e06bc3400c6e3be1de06fe10de010df0343b40486bc015e0b6f087f81b8426fa60000e7fbc3bc1740836bcc0856d07d209f7f877f80002ffef0ef05d020dec7ccb86f8000456000000354521031a (by decide +kernel)
theorem h5_4 : Good 11 6 P 12 5 t5_4 := grow level6 b5_4

abbrev t5_5 : Nat := 0x20001000000100008
abbrev c5_5 := certify 6 P 12 5 t5_5 hosts6
def b5_5 := c5_5 32 0x23e3563f3eb9ebf79f77cebdf228ac2262231a09c340d1ac9e3fbfefbed827f 0x18024237fe809dffa1ffa006033dfc412bff43fc03c47ef80906693bbbbc76ffd0fbff404f0048475a647e35dfd312fff03fbfe225f80080331eef12feef1219b3f884fffc0fefe211fc00401983fb84ed000017b01311fff03ecfb513ce224c198086808d74f4e14ce82a4098 (by decide +kernel)
theorem h5_5 : Good 11 6 P 12 5 t5_5 := grow level6 b5_5

abbrev t5_6 : Nat := 0x30001000000100018
abbrev c5_6 := certify 6 P 12 5 t5_6 hosts6
def b5_6 := c5_6 32 0x23d7c63f3cf8e2fd7bef8acc446340d03fcf593cef7e8116734ea14ffded827f 0x40000006a0000003507f7053ef809066777778c5a80780cf61c222f43fac532bcc5467787f8f8e65f9a27f9be483303fb053f7e046358fee89f780082f47f6c52f000d46607f60a5fffa02f5a0682b02ffc16d968fa0d43fda27fede231a97ef0955a0642f4bf2c5399e48235010d011ad1a9c099806a4299 (by decide +kernel)
theorem h5_6 : Good 11 6 P 12 5 t5_6 := grow level6 b5_6

abbrev t5_7 : Nat := 0x60001001000100008
abbrev c5_7 := certify 6 P 12 5 t5_7 hosts6
def b5_7 := c5_7 32 0xc71f3f3d75e7ce258d0624f261bfb9a2f9a0c41f77acbfee4cbe7c41254ffffd 0x61da1fff9e263303c000073c026f0d0ff009f4be0219f009bc343fc027fffc4067c0275a4262d70e87de0f1f11cfff001198007878d7804cedcf218bff43ec3cc4467edde317fff03fc2c1041bfff03fbfe225a221bfa243c33e00001680000006f878440665321041b (by decide +kernel)
theorem h5_7 : Good 11 6 P 12 5 t5_7 := grow level6 b5_7

abbrev t5_8 : Nat := 0x70001001000100018
abbrev c5_8 := certify 6 P 12 5 t5_8 hosts6
def b5_8 := c5_8 32 0x23e3cf5e7b4189cf5cea5ddf7cc2797cd062215ed7c7e55acbf40943e208ffffd 0xffff10198780000d4005ffa37e013f4edff1af009ae02415f009fa76ff8d7804ec00c05bc015006008bf802bc1021f1bfffe1119f00980044346ff1ddf17c4000019ef00105f14bc3066c001056fd00017817fe0b4b2d1f41c87fb44f444375a6242d0000000df8880706a5321041b (by decide +kernel)
theorem h5_8 : Good 11 6 P 12 5 t5_8 := grow level6 b5_8

abbrev t5_9 : Nat := 0x30003000000180018
abbrev c5_9 := certify 6 P 12 5 t5_9 hosts6
def b5_9 := c5_9 32 0x7e35f3f3ebdf84c446239a89e503587f9e0a2ce67169a750a833fbfdfdffdb04 0x41fbe14fbe04219f000118fef84fc17334c906784384467c17bfc447c17fc3fc467c00047c00002de0002321e1e003b0fef05399a2a635ef0012a05f09782df9be6637e000129fdf89781abc02317f00011d3eb44fc17d7826a35388843072021a02355214031a (by decide +kernel)
theorem h5_9 : Good 11 6 P 12 5 t5_9 := grow level6 b5_9

abbrev t5_10 : Nat := 0x50003001000080018
abbrev c5_10 := certify 6 P 12 5 t5_10 hosts6
def b5_10 := c5_10 32 0xc79f1134d7cf09246f3d8864d6503befd44c215ecfe0a44f4d34b9fdffef8827d 0x7f87880ce0061bc37df1009de7dba2fe1e023cbe2251aef1011f00078b78f008f8d37b46bbc40461621e6352bc4052c448057c78046f0df017ef1011b43fdf19bc3c345e85e08a8e58225fe37ed2012a066897e70820cf78804ba02002de1e0237f87880df8903386aed1013ff3ccb86e5321041b (by decide +kernel)
theorem h5_10 : Good 11 6 P 12 5 t5_10 := grow level6 b5_10

abbrev t5_11 : Nat := 0x70003001000180018
abbrev c5_11 := certify 6 P 12 5 t5_11 hosts6
def b5_11 := c5_11 32 0x31ebcf84c44fe6c49d6f984aa5da8a04f3590a837bef823fa6bf287c3d1fff827d 0x8f78780d781bc21fc435e069ddbc231ca5f9a33ad04216b5000019d81800b5ffa002fb201021af05e3fee15fc00315f05bfffb85f6a5da235e06d688a0b782de111e01cbbb4445f44440066eef0017b4c003c6e817c25e0bbc03316c0000006ee52dcf1bff3ccb86e5321041b (by decide +kernel)
theorem h5_11 : Good 11 6 P 12 5 t5_11 := grow level6 b5_11

abbrev t5_12 : Nat := 0x70007001800180018
abbrev c5_12 := certify 6 P 12 5 t5_12 hosts6
def b5_12 := c5_12 32 0xc7cf5e7cb66b4d2a974ea813c9867351acf7df7bea0d0a3f94943fbffe08f87a7d 0x11ef0001af009f035c21fc437e06e109ef0111f037084f7fc045bc0dc2137fe800bfbc2bc173ffc4c67c17de157fe800bf802bc1674004087784400067c00047c00002de00023ff10001af21df78d7bc2bc167f784c0765321041b (by decide +kernel)
theorem h5_12 : Good 11 6 P 12 5 t5_12 := grow level6 b5_12

abbrev t5_13 : Nat := 0x6000300110018000c
abbrev c5_13 := certify 6 P 12 5 t5_13 hosts6
def b5_13 := c5_13 32 0xc27118938344f3a1ac986a0fbbe79e7e6b4d2e834a9fdff7bfbffca4a1e8f8827d 0x33c84467f7e257c46231fdf12fdef3119d02001581d8029bef4016fc3004ff00100660ee087c3804a0b1113b11211f308cbc6e1de1dbc24238ee87e68a08da00002fe5fa23f0e0eec0411842c44fefc50066b444bf877da222596687c37c44b3888467f44c74765321041b (by decide +kernel)
theorem h5_13 : Good 11 6 P 12 5 t5_13 := grow level6 b5_13

def hosts5 : List Nat := [t5_0,t5_1,t5_2,t5_3,t5_4,t5_5,t5_6,t5_7,t5_8,t5_9,t5_10,t5_11,t5_12,t5_13]
theorem level5 : ∀ h∈hosts5, Good 11 6 P 12 5 h := by
  intro h hh
  simp only [hosts5,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5_0
  · exact h5_1
  · exact h5_2
  · exact h5_3
  · exact h5_4
  · exact h5_5
  · exact h5_6
  · exact h5_7
  · exact h5_8
  · exact h5_9
  · exact h5_10
  · exact h5_11
  · exact h5_12
  · exact h5_13

abbrev t4_0 : Nat := 0x0
abbrev c4_0 := certify 6 P 12 4 t4_0 hosts5
def b4_0 := c4_0 16 0x634cb1f3ae76d73fbdef7ff 0x3fc00457c001d6805f82ff6910ada017e06e7907782fbc2bf7fcc56d07d209f7f877e7910ac321014 (by decide +kernel)
theorem h4_0 : Good 11 6 P 12 4 t4_0 := grow level5 b4_0

abbrev t4_1 : Nat := 0x1000000000008
abbrev c4_1 := certify 6 P 12 4 t4_1 hosts5
def b4_1 := c4_1 16 0x231e7ceb5cfdef957111a1feff 0x2ffd0ffff1015fd00315f009bc343fc027f3c4c57c0260203a2d00e0116b402e01a222d600089fff81fb84082b3412016 (by decide +kernel)
theorem h4_1 : Good 11 6 P 12 4 t4_1 := grow level5 b4_1

abbrev t4_2 : Nat := 0x3000000080008
abbrev c4_2 := certify 6 P 12 4 t4_2 hosts5
def b4_2 := c4_2 16 0x23ae7cd1100fbda193bded627ff 0x1fffe22be0bfffe22b030de16f05ef8084f40c3c57cf78457c0d800623e0bf20fe16807008b740044bc0400563420117 (by decide +kernel)
theorem h4_2 : Good 11 6 P 12 4 t4_2 := grow level5 b4_2

abbrev t4_3 : Nat := 0x7000800080008
abbrev c4_3 := certify 6 P 12 4 t4_3 hosts5
def b4_3 := c4_3 16 0x8f3ae7625652ef7bd6191a3d7ff 0x21dc402de00af05bcf3c45fde15e0b800623e06e109bf4004fde15e0be10100bf00088c000005b3410217 (by decide +kernel)
theorem h4_3 : Good 11 6 P 12 4 t4_3 := grow level5 b4_3

abbrev t4_4 : Nat := 0x2000100080004
abbrev c4_4 := certify 6 P 12 4 t4_4 hosts5
def b4_4 := c4_4 16 0x3dbce7806040208c647efef7ffd 0x7f82bfc01da221bbe33016ef1075fa17de21bfa0602b0ef0ef0000960906dfa17dc40efe8180b711068ac4210318 (by decide +kernel)
theorem h4_4 : Good 11 6 P 12 4 t4_4 := grow level5 b4_4

abbrev t4_5 : Nat := 0x300010008000c
abbrev c4_5 := certify 6 P 12 4 t4_5 hosts5
def b4_5 := c4_5 16 0x2780403f38c64def6862567fbffd 0x80003c5e1de0fb340c4e07608668120ae1da1fffe012be231180fe8970b80c5a3dc1dbe221283b821fbe2416f11068b44210318 (by decide +kernel)
theorem h4_5 : Good 11 6 P 12 4 t4_5 := grow level5 b4_5

abbrev t4_6 : Nat := 0x30003000c000c
abbrev c4_6 := certify 6 P 12 4 t4_6 hosts5
def b4_6 := c4_6 16 0x8864688c3f3866256527efdfbffd 0x3c0037c00025e001bfe2002b96687eef210af8006cb3c3bc179a4425e001b1df07f82ff34905a711068c44210318 (by decide +kernel)
theorem h4_6 : Good 11 6 P 12 4 t4_6 := grow level5 b4_6

def hosts4 : List Nat := [t4_0,t4_1,t4_2,t4_3,t4_4,t4_5,t4_6]
theorem level4 : ∀ h∈hosts4, Good 11 6 P 12 4 h := by
  intro h hh
  simp only [hosts4,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4_0
  · exact h4_1
  · exact h4_2
  · exact h4_3
  · exact h4_4
  · exact h4_5
  · exact h4_6

abbrev t3_0 : Nat := 0x0
abbrev c3_0 := certify 6 P 12 3 t3_0 hosts4
def b3_0 := c3_0 8 0xcd67dddff 0xff0111f005782ff7908f81b8427f844472100f (by decide +kernel)
theorem h3_0 : Good 11 6 P 12 3 t3_0 := grow level4 b3_0

abbrev t3_1 : Nat := 0x100000004
abbrev c3_1 := certify 6 P 12 3 t3_1 hosts4
def b3_1 := c3_1 8 0x133deb03f7f 0x7f82bf80846021c2500e112e80875fa17da2623231012 (by decide +kernel)
theorem h3_1 : Good 11 6 P 12 3 t3_1 := grow level4 b3_1

abbrev t3_2 : Nat := 0x300040004
abbrev c3_2 := certify 6 P 12 3 t3_2 hosts4
def b3_2 := c3_2 8 0x27039bbf5ff 0x101ef12f05d020df05f8ff8970086c00004a230113 (by decide +kernel)
theorem h3_2 : Good 11 6 P 12 3 t3_2 := grow level4 b3_2

def hosts3 : List Nat := [t3_0,t3_1,t3_2]
theorem level3 : ∀ h∈hosts3, Good 11 6 P 12 3 h := by
  intro h hh
  simp only [hosts3,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact h3_0
  · exact h3_1
  · exact h3_2

abbrev t2_0 : Nat := 0x0
abbrev c2_0 := certify 6 P 12 2 t2_0 hosts3
def b2_0 := c2_0 4 0x1b7f 0x3fc437c17fc436100b (by decide +kernel)
theorem h2_0 : Good 11 6 P 12 2 t2_0 := grow level3 b2_0

abbrev t2_1 : Nat := 0x10002
abbrev c2_1 := certify 6 P 12 2 t2_1 hosts3
def b2_1 := c2_1 4 0xd7bf 0x38427c0dfc41b1200e (by decide +kernel)
theorem h2_1 : Good 11 6 P 12 2 t2_1 := grow level3 b2_1

def hosts2 : List Nat := [t2_0,t2_1]
theorem level2 : ∀ h∈hosts2, Good 11 6 P 12 2 h := by
  intro h hh
  simp only [hosts2,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl
  · exact h2_0
  · exact h2_1

abbrev t1_0 : Nat := 0x0
abbrev c1_0 := certify 6 P 12 1 t1_0 hosts2
def b1_0 := c1_0 2 0xf 0x20015006 (by decide +kernel)
theorem h1_0 : Good 11 6 P 12 1 t1_0 := grow level2 b1_0

def hosts1 : List Nat := [t1_0]
theorem level1 : ∀ h∈hosts1, Good 11 6 P 12 1 h := by
  intro h hh
  simp only [hosts1,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h1_0

abbrev t0_0 : Nat := 0x0
abbrev c0_0 := certify 6 P 12 0 t0_0 hosts1
def b0_0 := c0_0 1 0x1 0x1 (by decide +kernel)
theorem h0_0 : Good 11 6 P 12 0 t0_0 := grow level1 b0_0

def hosts0 : List Nat := [t0_0]
theorem level0 : ∀ h∈hosts0, Good 11 6 P 12 0 h := by
  intro h hh
  simp only [hosts0,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl
  · exact h0_0

end OMA.TriangleCover

def emptyEmb (N : Nat) : Fin 0 ↪ Fin N := ⟨Fin.elim0, fun a => Fin.elim0 a⟩

open OMA.TriangleCover in
theorem n6_case (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3) :
    ∃ e : Fin 6 ↪ Fin 11, ∀ i j, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j) := by
  classical
  have h0 := h0_0 C ht (emptyEmb 11) (by intro i; exact Fin.elim0 i)
  rcases h0 with found | ⟨g, free⟩
  · obtain ⟨e, he⟩ := found
    refine ⟨e, ?_⟩
    intro i j hij hbit
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact he i j hlt (by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hbit)
    · have := he j i hgt (by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hbit)
      exact fun a => this a.symm
  · exfalso
    have hc := Fintype.card_le_of_injective g g.injective
    simp at hc



theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H1 :=
  n6_case
